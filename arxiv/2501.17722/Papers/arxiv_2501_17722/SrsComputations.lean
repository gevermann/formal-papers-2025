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

public import Papers.arxiv_2501_17722.LayerIdentities
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Simple Random Sample Empirical Quantiles, Layer Integrals, and Vervaat Process Formulas

Finite-sample simple random sample (SRS) empirical cumulative distribution functions, their
bridges to `ProbabilityTheory.empiricalCdf` and `ProbabilityTheory.empiricalCdfOfFintype`,
moment-class membership for all positive exponents, unbiasedness, linearized layer excess sums,
order-statistic quantile formulas, Serfling's floor-ceiling representation, computational
trimmed-mean formulas for upper-, lower-, and middle-layer empirical quantile integrals, and
exact finite-sample computational identities for the uniform Vervaat process.

## Main declarations

* `Papers.«arxiv-2501.17722».srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».srsEmpiricalCdf_eq_empiricalCdfOfFintype`,
  `Papers.«arxiv-2501.17722».srsEmpiricalCdf_eq_empiricalCdf`,
  `Papers.«arxiv-2501.17722».isCdf_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».isUpperMomentCdf_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».isLowerMomentCdf_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».isMomentCdf_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».measurable_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».unbiased_srsEmpiricalCdf`: SRS empirical cumulative distribution
  function, bridges, moment classes, measurability, and unbiasedness.
* `Papers.«arxiv-2501.17722».setIntegral_one_sub_srsEmpiricalCdf_Ioi`,
  `Papers.«arxiv-2501.17722».setIntegral_srsEmpiricalCdf_Iic`,
  `Papers.«arxiv-2501.17722».intervalIntegral_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».cdfMean_srsEmpiricalCdf`: linearized layer excess sums and
  empirical sample mean identity.
* `Papers.«arxiv-2501.17722».sampleOrderStat`,
  `Papers.«arxiv-2501.17722».sampleOrderStat_zero`,
  `Papers.«arxiv-2501.17722».genInvCdf_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».tendsto_genInvCdf_srsEmpiricalCdf_nhdsGT_zero`,
  `Papers.«arxiv-2501.17722».genInvCdf_srsEmpiricalCdf_eq_serfling`: order-statistic empirical
  quantile representation, right-hand limit at zero, and Serfling floor-ceiling formula.
* `Papers.«arxiv-2501.17722».upperLayerInt_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».upperLayerInt_srsEmpiricalCdf_trimmed`,
  `Papers.«arxiv-2501.17722».lowerLayerInt_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».lowerLayerInt_srsEmpiricalCdf_trimmed`,
  `Papers.«arxiv-2501.17722».middleLayerInt_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».middleLayerInt_srsEmpiricalCdf_trimmed`: computational order-statistic
  and trimmed-mean formulas for upper, lower, and middle empirical layer integrals.
* `Papers.«arxiv-2501.17722».uniformSrsVervaatProcess`,
  `Papers.«arxiv-2501.17722».uniformSrsVervaatProcess_nonneg`,
  `Papers.«arxiv-2501.17722».uniformSrsVervaatProcess_zero`,
  `Papers.«arxiv-2501.17722».uniformSrsVervaatProcess_one`,
  `Papers.«arxiv-2501.17722».uniformSrsVervaatProcess_eq_setIntegral_bahadurKiefer`,
  `Papers.«arxiv-2501.17722».uniformSrsVervaatProcess_eq_lowerLayerInt_add`,
  `Papers.«arxiv-2501.17722».uniformSrsVervaatProcess_eq_orderStat`: uniform SRS Vervaat process
  nonnegativity, endpoint vanishing, Bahadur–Kiefer representation, and exact order-statistic
  computational formulas.

## Source correspondence

Formalizes Nadezhda Gribkova, Mengqi Wang, and Ričardas Zitikis, *Fundamentals of non-parametric
statistical inference for integrated quantiles*, `arXiv:2501.17722v3`
(`IntegratedQ-21.tex`):
* `\label{example-upper1}`, `\label{qq-0srs}`, `\label{quantile-upper-2}`, `\eqref{qq-00}`,
  `\eqref{rv-upper}`, Serfling Note: `srsEmpiricalCdf`,
  `srsEmpiricalCdf_eq_empiricalCdfOfFintype`, `srsEmpiricalCdf_eq_empiricalCdf`,
  `isCdf_srsEmpiricalCdf`, `isUpperMomentCdf_srsEmpiricalCdf`,
  `isLowerMomentCdf_srsEmpiricalCdf`, `isMomentCdf_srsEmpiricalCdf`,
  `measurable_srsEmpiricalCdf`, `unbiased_srsEmpiricalCdf`,
  `setIntegral_one_sub_srsEmpiricalCdf_Ioi`, `sampleOrderStat`, `sampleOrderStat_zero`,
  `genInvCdf_srsEmpiricalCdf`, `tendsto_genInvCdf_srsEmpiricalCdf_nhdsGT_zero`,
  `genInvCdf_srsEmpiricalCdf_eq_serfling`.
* `\label{computation-upper}`, `\eqref{quantile-upper-3i}`, `\eqref{quantile-upper-3ii}`:
  `upperLayerInt_srsEmpiricalCdf`, `upperLayerInt_srsEmpiricalCdf_trimmed`.
* `\label{example-lower1}`, `\eqref{rv-lower}`, `\eqref{mean-1}`, `\label{computation-lower}`,
  `\eqref{quantile-lower-3xyz}`, `\eqref{quantile-lower-3ii}`:
  `setIntegral_srsEmpiricalCdf_Iic`, `cdfMean_srsEmpiricalCdf`, `lowerLayerInt_srsEmpiricalCdf`,
  `lowerLayerInt_srsEmpiricalCdf_trimmed`.
* `\label{note-vervaat}`, `\label{computation-vervaat}`: `uniformSrsVervaatProcess`,
  `uniformSrsVervaatProcess_nonneg`, `uniformSrsVervaatProcess_zero`,
  `uniformSrsVervaatProcess_one`, `uniformSrsVervaatProcess_eq_setIntegral_bahadurKiefer`,
  `uniformSrsVervaatProcess_eq_lowerLayerInt_add`, `uniformSrsVervaatProcess_eq_orderStat`.
* `\label{example-middle1}`, `\eqref{rv-middle}`, `\label{computation-middle}`,
  `\eqref{quantile-middle-3}`: `intervalIntegral_srsEmpiricalCdf`,
  `middleLayerInt_srsEmpiricalCdf_eq_sub`, `middleLayerInt_srsEmpiricalCdf`,
  `middleLayerInt_srsEmpiricalCdf_trimmed`.
-/

public section

namespace Papers.arxiv_2501_17722

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Private interval, ceiling, and uniform-CDF helpers -/

private lemma ioo_ae_eq_union_srs {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    Set.Ioo a c =ᵐ[volume] Set.Ioo a b ∪ Set.Ioo b c := by
  rw [(Set.Ioc_union_Ioo_eq_Ioo hab.le hbc).symm]
  exact (Ioo_ae_eq_Ioc.symm).union .rfl

private lemma setIntegral_ioo_split_srs {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hf : IntegrableOn f (Set.Ioo a c)) :
    ∫ u in Set.Ioo a c, f u = (∫ u in Set.Ioo a b, f u) + ∫ u in Set.Ioo b c, f u :=
  (setIntegral_congr_set (ioo_ae_eq_union_srs hab hbc)).trans <|
    setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1) measurableSet_Ioo
      (hf.mono_set (Set.Ioo_subset_Ioo le_rfl hbc.le))
      (hf.mono_set (Set.Ioo_subset_Ioo hab.le le_rfl))

private lemma integrableOn_indicator_Ioi_srs (q z : ℝ) :
    IntegrableOn (fun y ↦ (Set.Ioi y).indicator (1 : ℝ → ℝ) z) (Set.Ioi q) := by
  have hfun : (fun y : ℝ ↦ (Set.Ioi y).indicator (1 : ℝ → ℝ) z) =
      (Set.Iio z).indicator (fun _ ↦ (1 : ℝ)) := by ext y; simp [Set.indicator_apply]
  rw [hfun, IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iio, Set.Iio_inter_Ioi]
  exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

private lemma integrableOn_indicator_Iic_srs (q z : ℝ) :
    IntegrableOn (fun y ↦ (Set.Iic y).indicator (1 : ℝ → ℝ) z) (Set.Iic q) := by
  have hfun : (fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ) z) =
      (Set.Ici z).indicator (fun _ ↦ (1 : ℝ)) := by ext y; simp [Set.indicator_apply]
  rw [hfun, IntegrableOn, integrable_indicator_iff measurableSet_Ici, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ici, Set.Ici_inter_Iic]
  exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

private lemma nat_ceil_mul_bounds {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 ≤ Nat.ceil ((n : ℝ) * u) ∧ Nat.ceil ((n : ℝ) * u) ≤ n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact ⟨Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hn_pos hu0)).ne',
    Nat.ceil_le.mpr (mul_le_of_le_one_right hn_pos.le hu1)⟩

private lemma cdf_uniform_zero_one (x : ℝ) :
    cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) x = if x < 0 then 0 else if x ≤ 1 then x else 1 := by
  set μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  rw [cdf_eq_real, Measure.real]
  simp only [μ, Measure.restrict_apply measurableSet_Iic]
  split_ifs with h0 h1
  · have hinter : Set.Iic x ∩ Set.Icc 0 1 = ∅ :=
      Set.eq_empty_of_forall_notMem fun y hy ↦ (hy.2.1.trans hy.1).not_gt h0
    simp [hinter]
  · push Not at h0
    have hinter : Set.Iic x ∩ Set.Icc 0 1 = Set.Icc 0 x := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans h1⟩⟩
    rw [hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal h0]
  · push Not at h1
    have hinter : Set.Iic x ∩ Set.Icc 0 1 = Set.Icc 0 1 := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.trans h1.le, h⟩⟩
    rw [hinter, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]

private lemma genInvCdf_uniform_zero_one {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    genInvCdf (cdf (volume.restrict (Set.Icc (0 : ℝ) 1))) u = u := by
  have hF : IsCdf (cdf (volume.restrict (Set.Icc (0 : ℝ) 1))) := isCdf_cdf _
  refine eq_of_forall_ge_iff fun x ↦ ?_
  rw [hF.genInvCdf_le_iff hu.1 hu.2, cdf_uniform_zero_one x]
  split_ifs with h0 h1
  · exact ⟨fun h ↦ absurd h (not_le.mpr hu.1), fun h ↦ absurd h (not_le.mpr (h0.trans hu.1))⟩
  · exact Iff.rfl
  · push Not at h1
    exact ⟨fun _ ↦ hu.2.le.trans h1.le, fun _ ↦ hu.2.le⟩

private lemma lowerLayerInt_cdf_uniform_zero_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    lowerLayerInt (cdf (volume.restrict (Set.Icc (0 : ℝ) 1))) p = p ^ 2 / 2 := by
  rw [lowerLayerInt_apply,
    setIntegral_congr_fun measurableSet_Ioo
      (fun _ hu ↦ genInvCdf_uniform_zero_one ⟨hu.1, hu.2.trans_le hp1⟩),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp0, integral_id]
  ring

private lemma setIntegral_Iic_cdf_uniform_zero_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ x in Set.Iic p, (cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) : ℝ → ℝ) x = p ^ 2 / 2 := by
  have hiic : Set.Iic p = Set.Iio 0 ∪ Set.Icc 0 p := by
    ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Icc]
    exact ⟨fun h ↦ (lt_or_ge x 0).imp id fun h0 ↦ ⟨h0, h⟩,
      fun h ↦ h.elim (fun h0 ↦ h0.le.trans hp0) And.right⟩
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Icc 0 p) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (Set.mem_Iio.mp h1).not_ge h2.1
  have hcongr : ∀ x ∈ Set.uIcc 0 p,
      (cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) : ℝ → ℝ) x = x := fun x hx ↦ by
    rw [Set.uIcc_of_le hp0] at hx
    rw [cdf_uniform_zero_one x, ite_eq_right (not_lt.mpr hx.1), ite_eq_left (hx.2.trans hp1)]
  have hint_icc : IntegrableOn (cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) : ℝ → ℝ)
      (Set.Icc 0 p) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le hp0]
    exact (continuous_id.intervalIntegrable 0 p).congr
      fun x hx ↦ (hcongr x (Set.uIoc_subset_uIcc hx)).symm
  rw [hiic, setIntegral_union hdisj measurableSet_Icc
      ((integrableOn_zero (s := Set.Iio (0 : ℝ))).congr_fun
        (fun x hx ↦ ((cdf_uniform_zero_one x).trans (ite_eq_left (Set.mem_Iio.mp hx))).symm)
        measurableSet_Iio) hint_icc,
    setIntegral_eq_zero_of_forall_eq_zero (fun x hx ↦ by
      rw [cdf_uniform_zero_one x, ite_eq_left (Set.mem_Iio.mp hx)]),
    zero_add, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hp0,
    intervalIntegral.integral_congr hcongr, integral_id]
  ring

private lemma integrableOn_Iic_one_of_isCdf_of_neg {g : ℝ → ℝ} (hg : IsCdf g)
    (hneg : ∀ x < 0, g x = 0) : IntegrableOn g (Set.Iic 1) := by
  have hiic : Set.Iic (1 : ℝ) = Set.Iio 0 ∪ Set.Icc 0 1 := by
    ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Icc]
    exact ⟨fun h ↦ (lt_or_ge x 0).imp id fun h0 ↦ ⟨h0, h⟩,
      fun h ↦ h.elim (fun h0 ↦ h0.le.trans zero_le_one) And.right⟩
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Icc 0 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (Set.mem_Iio.mp h1).not_ge h2.1
  rw [hiic]
  refine ((integrableOn_zero (s := Set.Iio (0 : ℝ))).congr_fun
      (fun x hx ↦ (hneg x hx).symm) measurableSet_Iio).union
    ((integrableOn_const (C := (1 : ℝ))
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).mono'
      hg.monotone.measurable.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun x _ ↦ ?_)))
  rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg x)]
  exact hg.le_one x

/-! ### SRS empirical CDF, moment classes, unbiasedness, and linearized excess sums -/

section SrsEmpiricalCdf

/-- Simple random sample (SRS) empirical cumulative distribution function
$F_{n,\mathrm{srs}}(x) = n^{-1} \sum_{i=0}^{n-1} \mathbf{1}_{(-\infty, x]}(X_i(\omega))$. -/
noncomputable def srsEmpiricalCdf {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (x : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Set.Iic x).indicator (1 : ℝ → ℝ) (X i ω)

theorem srsEmpiricalCdf_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    srsEmpiricalCdf X n ω = fun x ↦
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Set.Iic x).indicator (1 : ℝ → ℝ) (X i ω) :=
  (rfl)

@[simp, grind =]
theorem srsEmpiricalCdf_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (x : ℝ) :
    srsEmpiricalCdf X n ω x =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Set.Iic x).indicator (1 : ℝ → ℝ) (X i ω) :=
  (rfl)

/-- Pointwise bridge expressing `srsEmpiricalCdf X n ω` via
`ProbabilityTheory.empiricalCdfOfFintype` on nonempty `Fin n`. -/
theorem srsEmpiricalCdf_eq_empiricalCdfOfFintype {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ)
    [Nonempty (Fin n)] (ω : Ω) (x : ℝ) :
    srsEmpiricalCdf X n ω x = empiricalCdfOfFintype (fun i : Fin n ↦ X i.1 ω) x := by
  rw [srsEmpiricalCdf_apply, empiricalCdfOfFintype_apply, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i ↦ (Set.Iic x).indicator (1 : ℝ → ℝ) (X i ω))]

/-- Pointwise bridge expressing `srsEmpiricalCdf X n ω` for `1 ≤ n` via
`ProbabilityTheory.empiricalCdf (fun i ↦ X i ω) (n - 1)`. -/
theorem srsEmpiricalCdf_eq_empiricalCdf {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω)
    (x : ℝ) :
    srsEmpiricalCdf X n ω x = ProbabilityTheory.empiricalCdf (fun i ↦ X i ω) (n - 1) x := by
  rw [srsEmpiricalCdf_apply, empiricalCdf_apply, Nat.sub_add_cancel hn]

/-- For `1 ≤ n`, the sample path `srsEmpiricalCdf X n ω` is a cumulative distribution function. -/
theorem isCdf_srsEmpiricalCdf {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    IsCdf (srsEmpiricalCdf X n ω) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hfun : srsEmpiricalCdf X n ω =
      (cdf (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin n ↦ X i.1 ω) :
        Measure ℝ) : ℝ → ℝ) := by
    ext x
    rw [srsEmpiricalCdf_eq_empiricalCdfOfFintype, empiricalCdfOfFintype_def]
  rw [hfun]
  exact isCdf_cdf _

private lemma genInvCdf_srsEmpiricalCdf_mem_Icc {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n)
    [Nonempty (Fin n)] (ω : Ω) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    let x : Fin n → ℝ := fun i ↦ X i.1 ω
    genInvCdf (srsEmpiricalCdf X n ω) u ∈
      Set.Icc (Finset.univ.inf' Finset.univ_nonempty x)
        (Finset.univ.sup' Finset.univ_nonempty x) := by
  intro x
  have hF : IsCdf (srsEmpiricalCdf X n ω) := isCdf_srsEmpiricalCdf X hn ω
  set xmin := Finset.univ.inf' Finset.univ_nonempty x
  set xmax := Finset.univ.sup' Finset.univ_nonempty x
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    have hzero : srsEmpiricalCdf X n ω (genInvCdf (srsEmpiricalCdf X n ω) u) = 0 := by
      rw [srsEmpiricalCdf_apply]
      have hsum : ∑ i ∈ Finset.range n,
          (Set.Iic (genInvCdf (srsEmpiricalCdf X n ω) u)).indicator (1 : ℝ → ℝ) (X i ω) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (not_le.mpr (hlt.trans_le
          (Finset.inf'_le (f := x) (Finset.mem_univ ⟨i, Finset.mem_range.mp hi⟩)))) _
      rw [hsum, mul_zero]
    linarith [hu.1, hF.le_apply_genInvCdf hu.2]
  · refine hF.genInvCdf_le_of_le hu.1 (hu.2.le.trans_eq ?_)
    rw [srsEmpiricalCdf_apply]
    have hsum : ∑ i ∈ Finset.range n,
        (Set.Iic xmax).indicator (1 : ℝ → ℝ) (X i ω) = (n : ℝ) := by
      have h1 : ∀ i ∈ Finset.range n,
          (Set.Iic xmax).indicator (1 : ℝ → ℝ) (X i ω) = 1 := fun i hi ↦
        Set.indicator_of_mem
          (Finset.le_sup' (f := x) (Finset.mem_univ ⟨i, Finset.mem_range.mp hi⟩)) _
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- For `1 ≤ n` and every `r > 0`, `srsEmpiricalCdf X n ω` belongs to `IsUpperMomentCdf r`. -/
theorem isUpperMomentCdf_srsEmpiricalCdf {Ω : Type*} (X : ℕ → Ω → ℝ) {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    IsUpperMomentCdf r (srsEmpiricalCdf X n ω) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hF := isCdf_srsEmpiricalCdf X hn ω
  set xmax := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ X i.1 ω)
  refine isUpperMomentCdf_iff.mpr ⟨hF, (integrableOn_const (C := (max xmax 0) ^ r)
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono'
    (((measurable_genInvCdf hF).max measurable_const).pow_const r).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦ ?_))⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) r)]
  exact Real.rpow_le_rpow (le_max_right _ _)
    (max_le_max_right 0 (genInvCdf_srsEmpiricalCdf_mem_Icc X hn ω hu).2) hr.le

/-- For `1 ≤ n` and every `r > 0`, `srsEmpiricalCdf X n ω` belongs to `IsLowerMomentCdf r`. -/
theorem isLowerMomentCdf_srsEmpiricalCdf {Ω : Type*} (X : ℕ → Ω → ℝ) {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    IsLowerMomentCdf r (srsEmpiricalCdf X n ω) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hF := isCdf_srsEmpiricalCdf X hn ω
  set xmin := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ X i.1 ω)
  refine isLowerMomentCdf_iff.mpr ⟨hF, (integrableOn_const (C := (max (-xmin) 0) ^ r)
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono'
    (((measurable_genInvCdf hF).neg.max measurable_const).pow_const r).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦ ?_))⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) r)]
  exact Real.rpow_le_rpow (le_max_right _ _)
    (max_le_max_right 0 (neg_le_neg (genInvCdf_srsEmpiricalCdf_mem_Icc X hn ω hu).1)) hr.le

/-- For `1 ≤ n` and every `r > 0`, `srsEmpiricalCdf X n ω` belongs to `IsMomentCdf r`. -/
theorem isMomentCdf_srsEmpiricalCdf {Ω : Type*} (X : ℕ → Ω → ℝ) {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    IsMomentCdf r (srsEmpiricalCdf X n ω) :=
  isMomentCdf_iff.mpr
    ⟨isUpperMomentCdf_srsEmpiricalCdf X hr hn ω, isLowerMomentCdf_srsEmpiricalCdf X hr hn ω⟩

/-- Measurability of `ω ↦ srsEmpiricalCdf X n ω x` when `X i` is measurable for all `i < n`. -/
theorem measurable_srsEmpiricalCdf {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {n : ℕ}
    (hX : ∀ i < n, Measurable (X i)) (x : ℝ) :
    Measurable (fun ω ↦ srsEmpiricalCdf X n ω x) := by
  simp_rw [srsEmpiricalCdf_apply]
  exact measurable_const.mul (Finset.measurable_sum (Finset.range n) fun i hi ↦
    (measurable_const.indicator measurableSet_Iic).comp (hX i (Finset.mem_range.mp hi)))

/-- Unbiasedness of `srsEmpiricalCdf X n`: for `1 ≤ n` and identically distributed measurable
observations with common marginal `Q`, `∫ ω, srsEmpiricalCdf X n ω x ∂P = cdf Q x`. -/
theorem unbiased_srsEmpiricalCdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : Measure ℝ} [IsProbabilityMeasure Q] {X : ℕ → Ω → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hX : ∀ i < n, Measurable (X i)) (hmap : ∀ i < n, P.map (X i) = Q) (x : ℝ) :
    ∫ ω, srsEmpiricalCdf X n ω x ∂P = cdf Q x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp_rw [srsEmpiricalCdf_eq_empiricalCdfOfFintype]
  exact integral_empiricalCdfOfFintype (fun i : Fin n ↦ hX i.1 i.2)
    (fun i : Fin n ↦ hmap i.1 i.2) x

/-- Linearized empirical upper-layer survival integral identity: for `1 ≤ n`,
`∫ x in Set.Ioi (genInvCdf F p), (1 - srsEmpiricalCdf X n ω x)` equals the sample average of
`upperExcessRV F p (X i ω)`. -/
theorem setIntegral_one_sub_srsEmpiricalCdf_Ioi {Ω : Type*} (X : ℕ → Ω → ℝ) (F : ℝ → ℝ) (p : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    ∫ x in Set.Ioi (genInvCdf F p), (1 - srsEmpiricalCdf X n ω x) =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, upperExcessRV F p (X i ω) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfun (x : ℝ) : 1 - srsEmpiricalCdf X n ω x =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Set.Ioi x).indicator (1 : ℝ → ℝ) (X i ω) := by
    have h1 : (1 : ℝ) = (n : ℝ)⁻¹ * ∑ _i ∈ Finset.range n, (1 : ℝ) := by
      simp [inv_mul_cancel₀ hn_ne]
    rw [h1, srsEmpiricalCdf_apply, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hxi : X i ω ≤ x
    · simp [hxi, not_lt.mpr hxi]
    · simp [hxi, lt_of_not_ge hxi]
  simp_rw [hfun]
  rw [integral_const_mul,
    integral_finsetSum _ fun i _ ↦ integrableOn_indicator_Ioi_srs (genInvCdf F p) (X i ω)]
  simp_rw [← upperExcessRV_eq_setIntegral_indicator]

/-- Linearized empirical lower-layer CDF integral identity:
`∫ x in Set.Iic (genInvCdf F p), srsEmpiricalCdf X n ω x` equals the sample average of
`lowerExcessRV F p (X i ω)`. -/
theorem setIntegral_srsEmpiricalCdf_Iic {Ω : Type*} (X : ℕ → Ω → ℝ) (F : ℝ → ℝ) (p : ℝ)
    (n : ℕ) (ω : Ω) :
    ∫ x in Set.Iic (genInvCdf F p), srsEmpiricalCdf X n ω x =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, lowerExcessRV F p (X i ω) := by
  simp_rw [srsEmpiricalCdf_apply]
  rw [integral_const_mul,
    integral_finsetSum _ fun i _ ↦ integrableOn_indicator_Iic_srs (genInvCdf F p) (X i ω)]
  simp_rw [← lowerExcessRV_eq_setIntegral_indicator]

/-- Linearized empirical middle-layer interval integral identity: for `IsCdf F` and
`0 < p₁ < p₂ < 1`, `∫ x in genInvCdf F p₁..genInvCdf F p₂, srsEmpiricalCdf X n ω x` equals the
sample average of `middleExcessRV F p₁ p₂ (X i ω)`. -/
theorem intervalIntegral_srsEmpiricalCdf {Ω : Type*} (X : ℕ → Ω → ℝ) {F : ℝ → ℝ} (hF : IsCdf F)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1) (n : ℕ) (ω : Ω) :
    ∫ x in genInvCdf F p₁..genInvCdf F p₂, srsEmpiricalCdf X n ω x =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, middleExcessRV F p₁ p₂ (X i ω) := by
  have hq : genInvCdf F p₁ ≤ genInvCdf F p₂ := hF.genInvCdf_mono hp₁ hp₁₂.le hp₂
  have hint (i : ℕ) : IntegrableOn
      (fun x ↦ (Set.Iic x).indicator (1 : ℝ → ℝ) (X i ω))
      (Set.Ioc (genInvCdf F p₁) (genInvCdf F p₂)) :=
    (integrableOn_indicator_Iic_srs (genInvCdf F p₂) (X i ω)).mono_set Set.Ioc_subset_Iic_self
  simp_rw [srsEmpiricalCdf_apply, intervalIntegral.integral_of_le hq]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint i]
  simp_rw [← intervalIntegral.integral_of_le hq,
    ← middleExcessRV_eq_intervalIntegral_indicator F hq]

/-- Empirical mean identity: for `1 ≤ n`, `cdfMean (srsEmpiricalCdf X n ω)` equals the sample
arithmetic mean `n⁻¹ ∑_{i=0}^{n-1} X i ω`. -/
theorem cdfMean_srsEmpiricalCdf {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    cdfMean (srsEmpiricalCdf X n ω) = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hF : IsCdf (srsEmpiricalCdf X n ω) := isCdf_srsEmpiricalCdf X hn ω
  set μ_emp : Measure ℝ :=
    (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin n ↦ X i.1 ω) : Measure ℝ)
  have hmeas_eq : hF.toStieltjesFunction.measure = μ_emp := by
    have : IsProbabilityMeasure hF.toStieltjesFunction.measure := hF.isProbabilityMeasure_measure
    refine Measure.ext_of_Iic _ _ fun x ↦ ?_
    rw [← ofReal_cdf, ← ofReal_cdf, hF.cdf_measure]
    exact congrArg ENNReal.ofReal (srsEmpiricalCdf_eq_empiricalCdfOfFintype X n ω x)
  rw [cdfMean_eq_integral_stieltjes hF, hmeas_eq,
    TauCeti.Probability.integral_empiricalMeasureOfFintype (f := fun x : ℝ ↦ x)
      stronglyMeasurable_id,
    Fintype.card_fin, smul_eq_mul, Fin.sum_univ_eq_sum_range (fun i ↦ X i ω)]

end SrsEmpiricalCdf

/-! ### Order-statistic empirical quantile formula and Serfling representation -/

section OrderStatQuantile

/-- Zero-indexed `k`-th sample order statistic $X_{(k+1):n}$ of `(X 0 ω, ..., X (n - 1) ω)`. -/
noncomputable def sampleOrderStat {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (k : Fin n) : ℝ :=
  TauCeti.orderStatistic k (fun i : Fin n ↦ X i.1 ω)

theorem sampleOrderStat_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleOrderStat X n ω =
      fun k : Fin n ↦ TauCeti.orderStatistic k (fun i : Fin n ↦ X i.1 ω) :=
  (rfl)

@[simp, grind =]
theorem sampleOrderStat_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (k : Fin n) :
    sampleOrderStat X n ω k = TauCeti.orderStatistic k (fun i : Fin n ↦ X i.1 ω) :=
  (rfl)

/-- The minimum sample order statistic $X_{1:n}$ equals the sample minimum over `Fin n`. -/
theorem sampleOrderStat_zero {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n)
    [Nonempty (Fin n)] (ω : Ω) :
    sampleOrderStat X n ω ⟨0, hn⟩ =
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ X i.1 ω) := by
  have : NeZero n := ⟨by omega⟩
  exact TauCeti.orderStatistic_zero (fun i : Fin n ↦ X i.1 ω)

/-- Order-statistic representation of the empirical quantile function: for `1 ≤ n` and
`u ∈ Set.Ioc 0 1`, `genInvCdf (srsEmpiricalCdf X n ω) u` equals the `(⌈n u⌉ - 1)`-th
(zero-indexed) order statistic. -/
theorem genInvCdf_srsEmpiricalCdf {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω)
    {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    genInvCdf (srsEmpiricalCdf X n ω) u =
      sampleOrderStat X n ω ⟨Nat.ceil ((n : ℝ) * u) - 1, by
        have := Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg n) hu.2); omega⟩ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hceil := nat_ceil_mul_bounds hn hu.1 hu.2
  set k : Fin n := ⟨Nat.ceil ((n : ℝ) * u) - 1, by omega⟩
  rw [genInvCdf_apply, sampleOrderStat_apply]
  have hset : {t : ℝ | u ≤ srsEmpiricalCdf X n ω t} =
      Set.Ici (TauCeti.orderStatistic k (fun i : Fin n ↦ X i.1 ω)) := by
    ext t
    rw [Set.mem_ofPred_eq, Set.mem_Ici, TauCeti.orderStatistic_le_iff, srsEmpiricalCdf_apply,
      ← Fin.sum_univ_eq_sum_range (fun i ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω))]
    have hsum_card : (∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (X i.1 ω)) =
        ((Finset.univ.filter fun i : Fin n ↦ X i.1 ω ≤ t).card : ℝ) := by
      simp [Set.indicator_apply, Finset.sum_boole]
    rw [hsum_card, inv_mul_eq_div, le_div_iff₀' hn_pos, ← Nat.ceil_le]
    change Nat.ceil ((n : ℝ) * u) ≤ (Finset.univ.filter fun i : Fin n ↦ X i.1 ω ≤ t).card ↔
      Nat.ceil ((n : ℝ) * u) - 1 < (Finset.univ.filter fun i : Fin n ↦ X i.1 ω ≤ t).card
    omega
  rw [hset, csInf_Ici]

/-- Right-hand limit of the empirical quantile function at `0`: for `1 ≤ n`,
`genInvCdf (srsEmpiricalCdf X n ω) u` tends to the minimum order statistic as `u → 0⁺`. -/
theorem tendsto_genInvCdf_srsEmpiricalCdf_nhdsGT_zero {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (ω : Ω) :
    Tendsto (genInvCdf (srsEmpiricalCdf X n ω)) (𝓝[>] 0)
      (𝓝 (sampleOrderStat X n ω ⟨0, hn⟩)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hn_pos)] with u hu
  have hnu_lt : (n : ℝ) * u < 1 := by
    have h := mul_lt_mul_of_pos_left hu.2 hn_pos
    rwa [mul_inv_cancel₀ hn_pos.ne'] at h
  have hceil1 : Nat.ceil ((n : ℝ) * u) = 1 :=
    (Nat.ceil_eq_iff one_ne_zero).mpr
      ⟨by simpa using mul_pos hn_pos hu.1, by exact_mod_cast hnu_lt.le⟩
  have hu1 : u ≤ 1 := hu.2.le.trans (inv_le_one_of_one_le₀ (by exact_mod_cast hn))
  rw [genInvCdf_srsEmpiricalCdf X hn ω ⟨hu.1, hu1⟩]
  congr 1; ext; simp [hceil1]

private lemma nat_ceil_mul_eq_floor_of_mem_range_intCast {n : ℕ} {u : ℝ}
    (hu0 : 0 ≤ u) (hm : (n : ℝ) * u ∈ Set.range (Int.cast : ℤ → ℝ)) :
    Nat.ceil ((n : ℝ) * u) = Nat.floor ((n : ℝ) * u) := by
  rcases hm with ⟨k, hk⟩
  have hk0 : 0 ≤ k := by
    have hnn : (0 : ℝ) ≤ k := hk ▸ mul_nonneg (Nat.cast_nonneg n) hu0
    exact_mod_cast hnn
  lift k to ℕ using hk0
  rw [← hk, Int.cast_natCast, Nat.ceil_natCast, Nat.floor_natCast]

private lemma nat_ceil_mul_eq_floor_add_one_of_notMem_range_intCast {n : ℕ} {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hnot : (n : ℝ) * u ∉ Set.range (Int.cast : ℤ → ℝ)) :
    Nat.ceil ((n : ℝ) * u) = Nat.floor ((n : ℝ) * u) + 1 := by
  have hnn : 0 ≤ (n : ℝ) * u := mul_nonneg (Nat.cast_nonneg n) hu.1.le
  have hlt : (Nat.floor ((n : ℝ) * u) : ℝ) < (n : ℝ) * u :=
    lt_of_le_of_ne (Nat.floor_le hnn) fun heq ↦
      hnot ⟨(Nat.floor ((n : ℝ) * u) : ℤ), by simpa using heq⟩
  refine (Nat.ceil_eq_iff (Nat.succ_ne_zero _)).mpr ⟨by push_cast; linarith, ?_⟩
  push_cast
  exact (Nat.lt_floor_add_one ((n : ℝ) * u)).le

/-- Serfling's floor-ceiling convex combination formula for the empirical quantile function on
`Set.Ioo 0 1`, with weight `c = 1` if `n * u` is an integer and `c = 0` otherwise. -/
theorem genInvCdf_srsEmpiricalCdf_eq_serfling {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    let c : ℝ := (Set.range (Int.cast : ℤ → ℝ)).indicator (1 : ℝ → ℝ) ((n : ℝ) * u)
    genInvCdf (srsEmpiricalCdf X n ω) u =
      c * sampleOrderStat X n ω ⟨Nat.floor ((n : ℝ) * u) - 1, by
          have := (Nat.floor_lt' (by omega)).mpr
            (mul_lt_of_lt_one_right (Nat.cast_pos.mpr hn) hu.2)
          omega⟩ +
        (1 - c) * sampleOrderStat X n ω ⟨Nat.floor ((n : ℝ) * u),
          (Nat.floor_lt' (by omega)).mpr
            (mul_lt_of_lt_one_right (Nat.cast_pos.mpr hn) hu.2)⟩ := by
  intro c
  rw [genInvCdf_srsEmpiricalCdf X hn ω ⟨hu.1, hu.2.le⟩]
  by_cases hm : (n : ℝ) * u ∈ Set.range (Int.cast : ℤ → ℝ)
  · have hc : c = 1 := Set.indicator_of_mem hm _
    have hceil := nat_ceil_mul_eq_floor_of_mem_range_intCast hu.1.le hm
    rw [hc, one_mul, sub_self, zero_mul, add_zero]
    congr 1; ext; simp [hceil]
  · have hc : c = 0 := Set.indicator_of_notMem hm _
    have hceil := nat_ceil_mul_eq_floor_add_one_of_notMem_range_intCast hu hm
    rw [hc, zero_mul, zero_add, sub_zero, one_mul]
    congr 1; ext; simp [hceil]

end OrderStatQuantile

/-! ### Computational formulas for upper-, lower-, and middle-layer empirical integrals -/

section LayerComputations

private lemma genInvCdf_srsEmpiricalCdf_eq_of_mem_grid {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (ω : Ω) (j : Fin n) {u : ℝ}
    (hu : u ∈ Set.Ioo ((j.1 : ℝ) / n) (((j.1 + 1 : ℕ) : ℝ) / n)) :
    genInvCdf (srsEmpiricalCdf X n ω) u = sampleOrderStat X n ω j := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hu0 : 0 < u := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hn_pos.le) hu.1
  have hu1 : u ≤ 1 := hu.2.le.trans ((div_le_one hn_pos).mpr (by exact_mod_cast j.2))
  have hceil : Nat.ceil ((n : ℝ) * u) = j.1 + 1 := by
    refine (Nat.ceil_eq_iff (by omega)).mpr ⟨?_, ((lt_div_iff₀' hn_pos).mp hu.2).le⟩
    have h1 := (div_lt_iff₀' hn_pos).mp hu.1
    push_cast; linarith
  rw [genInvCdf_srsEmpiricalCdf X hn ω ⟨hu0, hu1⟩]
  congr 1; ext; simp [hceil]

private lemma setIntegral_genInvCdf_srsEmpiricalCdf_grid {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (ω : Ω) (j : Fin n) :
    ∫ u in Set.Ioo ((j.1 : ℝ) / n) (((j.1 + 1 : ℕ) : ℝ) / n),
        genInvCdf (srsEmpiricalCdf X n ω) u =
      (n : ℝ)⁻¹ * sampleOrderStat X n ω j := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlen : ((j.1 + 1 : ℕ) : ℝ) / n - (j.1 : ℝ) / n = (n : ℝ)⁻¹ := by
    push_cast; field_simp [hn_pos.ne']; ring
  rw [setIntegral_congr_fun measurableSet_Ioo
      (fun _ hu ↦ genInvCdf_srsEmpiricalCdf_eq_of_mem_grid X hn ω j hu),
    setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [inv_pos.mpr hn_pos]), hlen]

private lemma integrableOn_genInvCdf_srsEmpiricalCdf_Ioo_of_le_one {Ω : Type*} (X : ℕ → Ω → ℝ)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) {b : ℝ} (hb : b ≤ 1) :
    IntegrableOn (genInvCdf (srsEmpiricalCdf X n ω)) (Set.Ioo 0 b) :=
  ((isMomentCdf_one_iff_integrableOn_Ioo (isCdf_srsEmpiricalCdf X hn ω)).mp
    (isMomentCdf_srsEmpiricalCdf X zero_lt_one hn ω)).mono_set (Set.Ioo_subset_Ioo le_rfl hb)

private lemma setIntegral_genInvCdf_srsEmpiricalCdf_Ioo_div {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (ω : Ω) :
    ∀ {m : ℕ} (_ : m ≤ n),
      ∫ u in Set.Ioo (0 : ℝ) ((m : ℝ) / n), genInvCdf (srsEmpiricalCdf X n ω) u =
        (n : ℝ)⁻¹ * ∑ j : Fin n with j.1 < m, sampleOrderStat X n ω j
  | 0, _ => by simp
  | m + 1, hm => by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      let j₀ : Fin n := ⟨m, hm⟩
      have hfilt : (Finset.univ.filter fun j : Fin n ↦ j.1 < m + 1) =
          insert j₀ (Finset.univ.filter fun j : Fin n ↦ j.1 < m) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, j₀]; omega
      have hnot : j₀ ∉ (Finset.univ.filter fun j : Fin n ↦ j.1 < m) := by simp [j₀]
      rcases eq_or_ne m 0 with rfl | hm0
      · have hgrid := setIntegral_genInvCdf_srsEmpiricalCdf_grid X hn ω j₀
        simp only [Nat.cast_zero, zero_div, zero_add, Nat.cast_one, j₀] at hgrid
        rw [Nat.cast_one, hgrid, hfilt, Finset.sum_insert hnot]
        simp [j₀]
      · have ha : (0 : ℝ) < (m : ℝ) / n :=
          div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)) hn_pos
        have hb : (m : ℝ) / n < ((m + 1 : ℕ) : ℝ) / n :=
          div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self m) hn_pos
        have hc : ((m + 1 : ℕ) : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hm)
        have hint := integrableOn_genInvCdf_srsEmpiricalCdf_Ioo_of_le_one X hn ω hc
        rw [setIntegral_ioo_split_srs ha hb hint,
          setIntegral_genInvCdf_srsEmpiricalCdf_Ioo_div X hn ω (Nat.le_of_succ_le hm),
          setIntegral_genInvCdf_srsEmpiricalCdf_grid X hn ω j₀, hfilt, Finset.sum_insert hnot,
          mul_add, add_comm]

private lemma setIntegral_genInvCdf_srsEmpiricalCdf_Ioo_ceil_sub {Ω : Type*} (X : ℕ → Ω → ℝ)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ u in Set.Ioo p ((Nat.ceil ((n : ℝ) * p) : ℝ) / n),
        genInvCdf (srsEmpiricalCdf X n ω) u =
      ((Nat.ceil ((n : ℝ) * p) : ℝ) / n - p) *
        sampleOrderStat X n ω ⟨Nat.ceil ((n : ℝ) * p) - 1, by
          have := Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg n) hp.2.le)
          omega⟩ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set m := Nat.ceil ((n : ℝ) * p)
  have hceil : 1 ≤ m ∧ m ≤ n := nat_ceil_mul_bounds hn hp.1 hp.2.le
  have hm_ne : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hceil.1
  have hp_le : p ≤ (m : ℝ) / n := (le_div_iff₀' hn_pos).mpr (Nat.le_ceil _)
  rcases eq_or_lt_of_le hp_le with heq | hlt
  · rw [← heq, Set.Ioo_self, setIntegral_empty, sub_self, zero_mul]
  · have hcongr : ∀ u ∈ Set.Ioo p ((m : ℝ) / n),
        genInvCdf (srsEmpiricalCdf X n ω) u = sampleOrderStat X n ω ⟨m - 1, by omega⟩ := by
      intro u hu
      have hu_grid : u ∈ Set.Ioo (((m - 1 : ℕ) : ℝ) / n) (((m - 1 + 1 : ℕ) : ℝ) / n) := by
        rw [Nat.sub_add_cancel hceil.1]
        have hlt_np : ((m - 1 : ℕ) : ℝ) < (n : ℝ) * p := ((Nat.ceil_eq_iff hm_ne).mp rfl).1
        exact ⟨((div_lt_iff₀' hn_pos).mpr hlt_np).trans hu.1, hu.2⟩
      simpa using genInvCdf_srsEmpiricalCdf_eq_of_mem_grid X hn ω ⟨m - 1, by omega⟩ hu_grid
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hp_le)]

/-- Computational order-statistic formula for the empirical lower-layer quantile integral at
`p ∈ Set.Ioo 0 1` when `1 ≤ n`. -/
theorem lowerLayerInt_srsEmpiricalCdf {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    lowerLayerInt (srsEmpiricalCdf X n ω) p =
      (n : ℝ)⁻¹ * (∑ j : Fin n with j.1 < Nat.ceil ((n : ℝ) * p), sampleOrderStat X n ω j) -
        ((Nat.ceil ((n : ℝ) * p) : ℝ) / n - p) *
          sampleOrderStat X n ω ⟨Nat.ceil ((n : ℝ) * p) - 1, by
            have := Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg n) hp.2.le)
            omega⟩ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hceil := nat_ceil_mul_bounds hn hp.1 hp.2.le
  set m := Nat.ceil ((n : ℝ) * p)
  have hp_le : p ≤ (m : ℝ) / n := (le_div_iff₀' hn_pos).mpr (Nat.le_ceil _)
  have hm_div_le : (m : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hceil.2)
  have hprefix := setIntegral_genInvCdf_srsEmpiricalCdf_Ioo_div X hn ω hceil.2
  have htail := setIntegral_genInvCdf_srsEmpiricalCdf_Ioo_ceil_sub X hn ω hp
  rcases eq_or_lt_of_le hp_le with heq | hlt
  · rw [← heq] at hprefix
    rw [lowerLayerInt_apply, hprefix, sub_eq_zero.mpr heq.symm, zero_mul, sub_zero]
  · have hint := integrableOn_genInvCdf_srsEmpiricalCdf_Ioo_of_le_one X hn ω hm_div_le
    have hsplit := setIntegral_ioo_split_srs hp.1 hlt hint
    rw [lowerLayerInt_apply]
    linarith [hsplit, hprefix, htail]

/-- Right-trimmed mean representation of the empirical lower-layer quantile integral at
`p ∈ Set.Ioo 0 1` when `1 ≤ n`. -/
theorem lowerLayerInt_srsEmpiricalCdf_trimmed {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    lowerLayerInt (srsEmpiricalCdf X n ω) p =
      ((Nat.ceil ((n : ℝ) * p) : ℝ) / n) *
          ((Nat.ceil ((n : ℝ) * p) : ℝ)⁻¹ *
            ∑ j : Fin n with j.1 < Nat.ceil ((n : ℝ) * p), sampleOrderStat X n ω j) -
        ((Nat.ceil ((n : ℝ) * p) : ℝ) / n - p) *
          sampleOrderStat X n ω ⟨Nat.ceil ((n : ℝ) * p) - 1, by
            have := Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg n) hp.2.le)
            omega⟩ := by
  have hceil := nat_ceil_mul_bounds hn hp.1 hp.2.le
  have hm_ne : (Nat.ceil ((n : ℝ) * p) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [lowerLayerInt_srsEmpiricalCdf X hn ω hp]
  congr 1
  field_simp [hm_ne]

/-- Computational order-statistic formula for the empirical upper-layer quantile integral at
`p ∈ Set.Ioo 0 1` when `1 ≤ n`. -/
theorem upperLayerInt_srsEmpiricalCdf {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    upperLayerInt (srsEmpiricalCdf X n ω) p =
      (n : ℝ)⁻¹ * (∑ j : Fin n with Nat.ceil ((n : ℝ) * p) ≤ j.1, sampleOrderStat X n ω j) +
        ((Nat.ceil ((n : ℝ) * p) : ℝ) / n - p) *
          sampleOrderStat X n ω ⟨Nat.ceil ((n : ℝ) * p) - 1, by
            have := Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg n) hp.2.le)
            omega⟩ := by
  have hpart := lowerLayerInt_add_upperLayerInt_eq_cdfMean
    (isMomentCdf_srsEmpiricalCdf X zero_lt_one hn ω) hp
  have hmean : cdfMean (srsEmpiricalCdf X n ω) =
      (n : ℝ)⁻¹ * ∑ j : Fin n, sampleOrderStat X n ω j := by
    have h1 := setIntegral_genInvCdf_srsEmpiricalCdf_Ioo_div X hn ω le_rfl
    rw [div_self (Nat.cast_ne_zero.mpr (by omega))] at h1
    simpa [cdfMean_apply] using h1
  have hsum_split : (∑ j : Fin n, sampleOrderStat X n ω j) =
      (∑ j : Fin n with j.1 < Nat.ceil ((n : ℝ) * p), sampleOrderStat X n ω j) +
        ∑ j : Fin n with Nat.ceil ((n : ℝ) * p) ≤ j.1, sampleOrderStat X n ω j := by
    simpa only [not_lt] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin n ↦ j.1 < Nat.ceil ((n : ℝ) * p)) (sampleOrderStat X n ω)).symm
  rw [hsum_split, mul_add] at hmean
  have hlow := lowerLayerInt_srsEmpiricalCdf X hn ω hp
  linarith [hpart, hmean, hlow]

/-- Left-trimmed mean representation of the empirical upper-layer quantile integral when
`Nat.ceil (n * p) < n`. -/
theorem upperLayerInt_srsEmpiricalCdf_trimmed {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hmn : Nat.ceil ((n : ℝ) * p) < n) :
    upperLayerInt (srsEmpiricalCdf X n ω) p =
      (1 - (Nat.ceil ((n : ℝ) * p) : ℝ) / n) *
          (((n - Nat.ceil ((n : ℝ) * p) : ℕ) : ℝ)⁻¹ *
            ∑ j : Fin n with Nat.ceil ((n : ℝ) * p) ≤ j.1, sampleOrderStat X n ω j) +
        ((Nat.ceil ((n : ℝ) * p) : ℝ) / n - p) *
          sampleOrderStat X n ω ⟨Nat.ceil ((n : ℝ) * p) - 1, by omega⟩ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnm_ne : ((n - Nat.ceil ((n : ℝ) * p) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [upperLayerInt_srsEmpiricalCdf X hn ω hp]
  congr 1
  rw [Nat.cast_sub hmn.le] at hnm_ne ⊢
  field_simp [hn_ne, hnm_ne]

/-- Decomposition of the empirical middle-layer quantile integral into the difference of two
empirical lower-layer quantile integrals for `1 ≤ n` and `0 < p₁ < p₂ < 1`. -/
theorem middleLayerInt_srsEmpiricalCdf_eq_sub {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1) :
    middleLayerInt (srsEmpiricalCdf X n ω) p₁ p₂ =
      lowerLayerInt (srsEmpiricalCdf X n ω) p₂ - lowerLayerInt (srsEmpiricalCdf X n ω) p₁ :=
  middleLayerInt_eq_lowerLayerInt_sub (isLowerMomentCdf_srsEmpiricalCdf X zero_lt_one hn ω)
    hp₁ hp₁₂.le hp₂

/-- Computational order-statistic formula for the empirical middle-layer quantile integral for
`1 ≤ n` and `0 < p₁ < p₂ < 1`. -/
theorem middleLayerInt_srsEmpiricalCdf {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1) :
    middleLayerInt (srsEmpiricalCdf X n ω) p₁ p₂ =
      (n : ℝ)⁻¹ * (∑ j : Fin n with Nat.ceil ((n : ℝ) * p₁) ≤ j.1 ∧
          j.1 < Nat.ceil ((n : ℝ) * p₂), sampleOrderStat X n ω j) -
        ((Nat.ceil ((n : ℝ) * p₂) : ℝ) / n - p₂) *
          sampleOrderStat X n ω ⟨Nat.ceil ((n : ℝ) * p₂) - 1, by
            have := Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg n) hp₂.le)
            omega⟩ +
        ((Nat.ceil ((n : ℝ) * p₁) : ℝ) / n - p₁) *
          sampleOrderStat X n ω ⟨Nat.ceil ((n : ℝ) * p₁) - 1, by
            have := Nat.ceil_le.mpr
              (mul_le_of_le_one_right (Nat.cast_nonneg n) (hp₁₂.trans hp₂).le)
            omega⟩ := by
  have hm₁₂ : Nat.ceil ((n : ℝ) * p₁) ≤ Nat.ceil ((n : ℝ) * p₂) :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left hp₁₂.le (Nat.cast_nonneg n))
  have hsum_split : (∑ j : Fin n with j.1 < Nat.ceil ((n : ℝ) * p₂), sampleOrderStat X n ω j) =
      (∑ j : Fin n with j.1 < Nat.ceil ((n : ℝ) * p₁), sampleOrderStat X n ω j) +
        ∑ j : Fin n with Nat.ceil ((n : ℝ) * p₁) ≤ j.1 ∧ j.1 < Nat.ceil ((n : ℝ) * p₂),
          sampleOrderStat X n ω j := by
    have h1 := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun j : Fin n ↦ j.1 < Nat.ceil ((n : ℝ) * p₂))
      (fun j : Fin n ↦ j.1 < Nat.ceil ((n : ℝ) * p₁)) (sampleOrderStat X n ω)).symm
    have hf1 : (Finset.univ.filter fun j : Fin n ↦ j.1 < Nat.ceil ((n : ℝ) * p₂)).filter
        (fun j : Fin n ↦ j.1 < Nat.ceil ((n : ℝ) * p₁)) =
        Finset.univ.filter fun j : Fin n ↦ j.1 < Nat.ceil ((n : ℝ) * p₁) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hf2 : (Finset.univ.filter fun j : Fin n ↦ j.1 < Nat.ceil ((n : ℝ) * p₂)).filter
        (fun j : Fin n ↦ ¬ j.1 < Nat.ceil ((n : ℝ) * p₁)) =
        Finset.univ.filter fun j : Fin n ↦
          Nat.ceil ((n : ℝ) * p₁) ≤ j.1 ∧ j.1 < Nat.ceil ((n : ℝ) * p₂) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; omega
    rwa [hf1, hf2] at h1
  have hlow₁ := lowerLayerInt_srsEmpiricalCdf X hn ω ⟨hp₁, hp₁₂.trans hp₂⟩
  have hlow₂ := lowerLayerInt_srsEmpiricalCdf X hn ω ⟨hp₁.trans hp₁₂, hp₂⟩
  rw [middleLayerInt_srsEmpiricalCdf_eq_sub X hn ω hp₁ hp₁₂ hp₂, hlow₂, hlow₁, hsum_split, mul_add]
  ring

/-- Two-sided trimmed-mean formula for the empirical middle-layer quantile integral when
`Nat.ceil (n * p₁) < Nat.ceil (n * p₂)`. -/
theorem middleLayerInt_srsEmpiricalCdf_trimmed {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1)
    (hm₁₂ : Nat.ceil ((n : ℝ) * p₁) < Nat.ceil ((n : ℝ) * p₂)) :
    middleLayerInt (srsEmpiricalCdf X n ω) p₁ p₂ =
      (((Nat.ceil ((n : ℝ) * p₂) - Nat.ceil ((n : ℝ) * p₁) : ℕ) : ℝ) / n) *
          (((Nat.ceil ((n : ℝ) * p₂) - Nat.ceil ((n : ℝ) * p₁) : ℕ) : ℝ)⁻¹ *
            ∑ j : Fin n with Nat.ceil ((n : ℝ) * p₁) ≤ j.1 ∧ j.1 < Nat.ceil ((n : ℝ) * p₂),
              sampleOrderStat X n ω j) -
        ((Nat.ceil ((n : ℝ) * p₂) : ℝ) / n - p₂) *
          sampleOrderStat X n ω ⟨Nat.ceil ((n : ℝ) * p₂) - 1, by
            have := Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg n) hp₂.le)
            omega⟩ +
        ((Nat.ceil ((n : ℝ) * p₁) : ℝ) / n - p₁) *
          sampleOrderStat X n ω ⟨Nat.ceil ((n : ℝ) * p₁) - 1, by
            have := Nat.ceil_le.mpr
              (mul_le_of_le_one_right (Nat.cast_nonneg n) (hp₁₂.trans hp₂).le)
            omega⟩ := by
  have hdiff_ne : ((Nat.ceil ((n : ℝ) * p₂) - Nat.ceil ((n : ℝ) * p₁) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  rw [middleLayerInt_srsEmpiricalCdf X hn ω hp₁ hp₁₂ hp₂]
  congr 2
  field_simp [hdiff_ne]

end LayerComputations

/-! ### Uniform SRS Vervaat process and computational formulas -/

section UniformVervaat

/-- Uniform SRS Vervaat process $V_{n,\mathrm{srs}}^U(p)$ defined by specializing
`vervaatProcess` to the $U[0,1]$ cumulative distribution function and `srsEmpiricalCdf U n ω`. -/
noncomputable def uniformSrsVervaatProcess {Ω : Type*} (U : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (p : ℝ) : ℝ :=
  vervaatProcess (cdf (volume.restrict (Set.Icc (0 : ℝ) 1))) (srsEmpiricalCdf U n ω) p

theorem uniformSrsVervaatProcess_def {Ω : Type*} (U : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    uniformSrsVervaatProcess U n ω = fun p ↦
      vervaatProcess (cdf (volume.restrict (Set.Icc (0 : ℝ) 1))) (srsEmpiricalCdf U n ω) p :=
  (rfl)

@[simp, grind =]
theorem uniformSrsVervaatProcess_apply {Ω : Type*} (U : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (p : ℝ) :
    uniformSrsVervaatProcess U n ω p =
      vervaatProcess (cdf (volume.restrict (Set.Icc (0 : ℝ) 1))) (srsEmpiricalCdf U n ω) p :=
  (rfl)

private lemma srsEmpiricalCdf_eq_zero_of_neg {Ω : Type*} (U : ℕ → Ω → ℝ) {n : ℕ} (ω : Ω)
    (hU : ∀ i < n, U i ω ∈ Set.Icc (0 : ℝ) 1) {x : ℝ} (hx : x < 0) :
    srsEmpiricalCdf U n ω x = 0 := by
  rw [srsEmpiricalCdf_apply]
  have hsum : ∑ i ∈ Finset.range n,
      (Set.Iic x).indicator (1 : ℝ → ℝ) (U i ω) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem
      (not_le.mpr (hx.trans_le (hU i (Finset.mem_range.mp hi)).1)) _
  rw [hsum, mul_zero]

/-- At `p = 0`, the uniform SRS Vervaat process vanishes when all observations lie in `[0, 1]`. -/
theorem uniformSrsVervaatProcess_zero {Ω : Type*} (U : ℕ → Ω → ℝ) {n : ℕ} (ω : Ω)
    (hU : ∀ i < n, U i ω ∈ Set.Icc (0 : ℝ) 1) :
    uniformSrsVervaatProcess U n ω 0 = 0 :=
  vervaatProcess_uniform_zero fun _ hx ↦ srsEmpiricalCdf_eq_zero_of_neg U ω hU hx

/-- At `p = 1`, the uniform SRS Vervaat process vanishes when `1 ≤ n` and all observations lie in
`[0, 1]`. -/
theorem uniformSrsVervaatProcess_one {Ω : Type*} (U : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω)
    (hU : ∀ i < n, U i ω ∈ Set.Icc (0 : ℝ) 1) :
    uniformSrsVervaatProcess U n ω 1 = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hF1 : genInvCdf (cdf (volume.restrict (Set.Icc (0 : ℝ) 1))) 1 = 1 := by
    rw [genInvCdf_apply]
    have hset : {x : ℝ | 1 ≤ (cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) : ℝ → ℝ) x} =
        Set.Ici 1 := by
      ext x; rw [Set.mem_ofPred_eq, Set.mem_Ici, cdf_uniform_zero_one x]
      split_ifs with h0 h1
      · exact ⟨fun h ↦ absurd h (by norm_num), fun h ↦ absurd (h.trans_lt h0) (by norm_num)⟩
      · exact ⟨fun h ↦ h, fun h ↦ h⟩
      · push Not at h1; exact ⟨fun _ ↦ h1.le, fun _ ↦ le_rfl⟩
    rw [hset, csInf_Ici]
  have hint_G := integrableOn_Iic_one_of_isCdf_of_neg (isCdf_srsEmpiricalCdf U hn ω)
    fun _ hx ↦ srsEmpiricalCdf_eq_zero_of_neg U ω hU hx
  have hint_F := integrableOn_Iic_one_of_isCdf_of_neg (isCdf_cdf _)
    fun x hx ↦ (cdf_uniform_zero_one x).trans (ite_eq_left hx)
  have hG_iic : ∫ x in Set.Iic 1, srsEmpiricalCdf U n ω x =
      1 - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, U i ω := by
    have h0 := setIntegral_srsEmpiricalCdf_Iic U (cdf (volume.restrict (Set.Icc (0 : ℝ) 1))) 1 n ω
    rw [hF1] at h0
    have hsum : ∑ i ∈ Finset.range n,
        lowerExcessRV (cdf (volume.restrict (Set.Icc (0 : ℝ) 1))) 1 (U i ω) =
        (n : ℝ) - ∑ i ∈ Finset.range n, U i ω := by
      have hterm : ∀ i ∈ Finset.range n,
          lowerExcessRV (cdf (volume.restrict (Set.Icc (0 : ℝ) 1))) 1 (U i ω) = 1 - U i ω :=
        fun i hi ↦ by
          rw [lowerExcessRV_apply, hF1,
            max_eq_left (sub_nonneg.mpr (hU i (Finset.mem_range.mp hi)).2)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
    rw [h0, hsum, mul_sub, inv_mul_cancel₀ hn_ne]
  rw [uniformSrsVervaatProcess_apply, vervaatProcess_apply, hF1, integral_sub hint_G hint_F,
    lowerLayerInt_one, cdfMean_srsEmpiricalCdf U hn ω,
    lowerLayerInt_cdf_uniform_zero_one zero_le_one le_rfl, hG_iic,
    setIntegral_Iic_cdf_uniform_zero_one zero_le_one le_rfl]
  ring

/-- Nonnegativity of `uniformSrsVervaatProcess U n ω p` across `p ∈ Set.Icc 0 1` for `1 ≤ n`
and `[0, 1]`-valued observations. -/
theorem uniformSrsVervaatProcess_nonneg {Ω : Type*} (U : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω)
    (hU : ∀ i < n, U i ω ∈ Set.Icc (0 : ℝ) 1) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ uniformSrsVervaatProcess U n ω p := by
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · rw [uniformSrsVervaatProcess_zero U ω hU]
  · rcases eq_or_lt_of_le hp.2 with rfl | hp1
    · rw [uniformSrsVervaatProcess_one U hn ω hU]
    · have hF_low : IsLowerMomentCdf 1 (cdf (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
        isLowerMomentCdf_of_eq_zero_of_neg zero_lt_one (isCdf_cdf _)
          fun x hx ↦ (cdf_uniform_zero_one x).trans (ite_eq_left hx)
      exact hF_low.vervaatProcess_nonneg (isLowerMomentCdf_srsEmpiricalCdf U zero_lt_one hn ω)
        ⟨hp0, hp1⟩

/-- Bahadur–Kiefer integral representation of `uniformSrsVervaatProcess U n ω p` for
`p ∈ Set.Ioo 0 1` when observations lie in `[0, 1]`. -/
theorem uniformSrsVervaatProcess_eq_setIntegral_bahadurKiefer {Ω : Type*} (U : ℕ → Ω → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (ω : Ω) (hU : ∀ i < n, U i ω ∈ Set.Icc (0 : ℝ) 1) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    uniformSrsVervaatProcess U n ω p =
      ∫ u in Set.Ioo 0 p,
        ((genInvCdf (srsEmpiricalCdf U n ω) u - u) + (srsEmpiricalCdf U n ω u - u)) :=
  vervaatProcess_uniform_Icc (isCdf_srsEmpiricalCdf U hn ω)
    (fun _ hx ↦ srsEmpiricalCdf_eq_zero_of_neg U ω hU hx) hp

/-- Computational decomposition of `uniformSrsVervaatProcess U n ω p` into `lowerLayerInt`, the
sample lower-excess average, and `- p ^ 2` for `1 ≤ n` and `p ∈ Set.Ioo 0 1`. -/
theorem uniformSrsVervaatProcess_eq_lowerLayerInt_add {Ω : Type*} (U : ℕ → Ω → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (ω : Ω) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    uniformSrsVervaatProcess U n ω p =
      lowerLayerInt (srsEmpiricalCdf U n ω) p +
        (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, max (p - U i ω) 0) - p ^ 2 := by
  set F : ℝ → ℝ := (cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) : ℝ → ℝ)
  have hFp : genInvCdf F p = p := genInvCdf_uniform_zero_one hp
  have hF_low : IsLowerMomentCdf 1 F :=
    isLowerMomentCdf_of_eq_zero_of_neg zero_lt_one (isCdf_cdf _)
      fun x hx ↦ (cdf_uniform_zero_one x).trans (ite_eq_left hx)
  have hG_low := isLowerMomentCdf_srsEmpiricalCdf U zero_lt_one hn ω
  have hG_iic : ∫ x in Set.Iic (genInvCdf F p),
      srsEmpiricalCdf U n ω x = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, max (p - U i ω) 0 := by
    rw [setIntegral_srsEmpiricalCdf_Iic U F p n ω]
    simp_rw [lowerExcessRV_apply, hFp]
  have hneg : (fun x ↦ srsEmpiricalCdf U n ω x - F x) =
      fun x ↦ -(F x - srsEmpiricalCdf U n ω x) := by ext x; ring
  rw [uniformSrsVervaatProcess_apply, vervaatProcess_apply]
  change (lowerLayerInt (srsEmpiricalCdf U n ω) p - lowerLayerInt F p) +
      (∫ x in Set.Iic (genInvCdf F p), (srsEmpiricalCdf U n ω x - F x)) = _
  rw [hneg, integral_neg, hF_low.setIntegral_Iic_sub_eq hG_low hp,
    lowerLayerInt_cdf_uniform_zero_one hp.1.le hp.2.le, hG_iic, hFp,
    setIntegral_Iic_cdf_uniform_zero_one hp.1.le hp.2.le]
  ring

/-- Complete order-statistic computational formula for `uniformSrsVervaatProcess U n ω p` at
`p ∈ Set.Ioo 0 1` when `1 ≤ n`. -/
theorem uniformSrsVervaatProcess_eq_orderStat {Ω : Type*} (U : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    uniformSrsVervaatProcess U n ω p =
      (n : ℝ)⁻¹ * (∑ j : Fin n with j.1 < Nat.ceil ((n : ℝ) * p), sampleOrderStat U n ω j) -
        ((Nat.ceil ((n : ℝ) * p) : ℝ) / n - p) *
          sampleOrderStat U n ω ⟨Nat.ceil ((n : ℝ) * p) - 1, by
            have := Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg n) hp.2.le)
            omega⟩ +
        (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, max (p - U i ω) 0) - p ^ 2 := by
  rw [uniformSrsVervaatProcess_eq_lowerLayerInt_add U hn ω hp,
    lowerLayerInt_srsEmpiricalCdf U hn ω hp]

end UniformVervaat

end Papers.arxiv_2501_17722
