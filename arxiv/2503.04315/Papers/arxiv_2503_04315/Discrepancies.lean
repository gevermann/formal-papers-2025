module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuang Liu, Yihan Wang, Yifan Zhu, Yibo
   Miao, Xiao-Shan Gao, "Provable Robust Overfitting Mitigation in Wasserstein Distributionally
   Robust Optimization", arXiv:2503.04315 (v1), https://arxiv.org/abs/2503.04315v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Papers.arxiv_2503_04315.Defs

import PaperLib.MeasureTheory.OptimalTransport.Concentration.Representation
import PaperLib.MeasureTheory.OptimalTransport.UnbalancedTransport
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Discrepancy Comparisons and Equivalence Bridges (`arXiv:2503.04315v1`)

This module proves the equivalence between the paper's one-sided discrepancy definitions
(`paperLPEDist`, `paperTVEDist`) and canonical `Mathlib` metrics (`levyProkhorovEDist`, `etvDist`,
`tvDist`), characterizes zero $\mathrm{LP}_\varepsilon$ discrepancy via couplings on compact
metric spaces, and proves Propositions 15 (`prop: metric`) and 16 (`prop: wp-KL`) together with
the Wasserstein-ball inclusion for `ambiguitySet` used in Proposition 9 (`prop: compact`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_04315.paperLPEDist_eq_levyProkhorovEDist`: equivalence between the paper's
  one-sided Lévy–Prokhorov discrepancy and Mathlib's `MeasureTheory.levyProkhorovEDist`.
- `Papers.arxiv_2503_04315.two_mul_paperTVEDist_eq_etvDist` and
  `Papers.arxiv_2503_04315.two_mul_toReal_paperTVEDist_eq_tvDist`: factor-of-two bridges
  relating `paperTVEDist` to Mathlib's `etvDist` and `tvDist`.
- `Papers.arxiv_2503_04315.lpShiftDiscrepancy_eq_zero_iff_exists_coupling`: attainment
  characterization of vanishing $\mathrm{LP}_\varepsilon$ discrepancy via transport couplings.
- `Papers.arxiv_2503_04315.wassersteinEDist_le_diam`: compact-space diameter bound on
  `TauCeti.wassersteinEDist`.
- `Papers.arxiv_2503_04315.levyProkhorovDist_rpow_le_wassersteinDist` and
  `Papers.arxiv_2503_04315.wassersteinDist_le_diam_add_one_mul_levyProkhorovDist_rpow`:
  Proposition 15.
- `Papers.arxiv_2503_04315.wassersteinEDist_le_diam_mul_paperTVEDist_rpow`,
  `Papers.arxiv_2503_04315.paperTVEDist_le_sqrt_half_klDiv`, and
  `Papers.arxiv_2503_04315.wassersteinDist_le_diam_mul_tv_le_kl`: Proposition 16.
- `Papers.arxiv_2503_04315.ambiguitySet_subset_wassersteinBall`: outer Wasserstein ball
  containment for the composite SR-WDRO ambiguity set.
-/

public section

namespace Papers.arxiv_2503_04315

open MeasureTheory InformationTheory Metric Set Filter
open scoped ENNReal NNReal Topology

section MetricEquivalences

/-- On a pseudo-extended-metric space with open sets measurable, the paper's one-sided
closed-thickening Lévy–Prokhorov discrepancy equals Mathlib's `levyProkhorovEDist`. -/
theorem paperLPEDist_eq_levyProkhorovEDist {Z : Type*} [PseudoEMetricSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] (μ ν : ProbabilityMeasure Z) :
    paperLPEDist μ.toMeasure ν.toMeasure = levyProkhorovEDist μ.toMeasure ν.toMeasure := by
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hlt : levyProkhorovEDist μ.toMeasure ν.toMeasure <
        levyProkhorovEDist μ.toMeasure ν.toMeasure + (ε : ℝ≥0∞) :=
      ENNReal.lt_add_right (levyProkhorovEDist_ne_top μ.toMeasure ν.toMeasure)
        (ENNReal.coe_ne_zero.mpr hε.ne')
    have hpos : 0 < levyProkhorovEDist μ.toMeasure ν.toMeasure + (ε : ℝ≥0∞) :=
      lt_of_le_of_lt bot_le hlt
    have htop : levyProkhorovEDist μ.toMeasure ν.toMeasure + (ε : ℝ≥0∞) < ⊤ :=
      ENNReal.add_lt_top.mpr
        ⟨levyProkhorovEDist_lt_top μ.toMeasure ν.toMeasure, ENNReal.coe_lt_top⟩
    refine paperLPEDist_le hpos htop fun A hA ↦ ?_
    exact (left_measure_le_of_levyProkhorovEDist_lt hlt hA).trans
      (add_le_add (measure_mono (thickening_subset_cthickening _ A)) le_rfl)
  · refine levyProkhorovEDist_le_of_forall_le μ.toMeasure ν.toMeasure
      (paperLPEDist μ.toMeasure ν.toMeasure) fun ε B hε hε_top hB ↦ ?_
    rw [paperLPEDist_def] at hε
    obtain ⟨τ, ⟨hτ_pos, -, hτ⟩, hτε⟩ := sInf_lt_iff.mp hε
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos (hτ_pos.trans hτε).ne' hε_top.ne
    have hτ_lt : τ.toReal < ε.toReal := ENNReal.toReal_strict_mono hε_top.ne hτε
    exact (hτ B hB).trans (add_le_add
      (measure_mono (cthickening_subset_thickening' hε_pos hτ_lt B)) hτε.le)

/-- Real-valued equivalence between `paperLPEDist` and `levyProkhorovDist`. -/
theorem toReal_paperLPEDist_eq_levyProkhorovDist {Z : Type*} [PseudoEMetricSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] (μ ν : ProbabilityMeasure Z) :
    (paperLPEDist μ.toMeasure ν.toMeasure).toReal =
      levyProkhorovDist μ.toMeasure ν.toMeasure := by
  rw [paperLPEDist_eq_levyProkhorovEDist, levyProkhorovDist]

/-- Twice the paper's one-sided total variation discrepancy equals Mathlib's `etvDist` on
probability measures. -/
theorem two_mul_paperTVEDist_eq_etvDist {Z : Type*} [MeasurableSpace Z]
    (μ ν : ProbabilityMeasure Z) :
    2 * paperTVEDist μ.toMeasure ν.toMeasure = etvDist μ.toMeasure ν.toMeasure := by
  have huniv : μ.toMeasure univ = ν.toMeasure univ := by simp
  rw [etvDist_eq_two_mul_iSup_sub huniv]
  congr 1
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    set S : ℝ≥0∞ := ⨆ (A : Set Z) (_ : MeasurableSet A), μ.toMeasure A - ν.toMeasure A
    have hS_le : S ≤ 1 := iSup₂_le fun A _ ↦
      tsub_le_self.trans (prob_le_one (μ := μ.toMeasure))
    have hS_top : S ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hS_le
    have hpos : 0 < S + (ε : ℝ≥0∞) :=
      lt_of_lt_of_le (ENNReal.coe_pos.mpr hε) le_add_self
    have htop : S + (ε : ℝ≥0∞) < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨hS_top.lt_top, ENNReal.coe_lt_top⟩
    refine paperTVEDist_le hpos htop fun A hA ↦ ?_
    exact tsub_le_iff_left.mp ((le_iSup₂ (f := fun (A : Set Z) (_ : MeasurableSet A) ↦
      μ.toMeasure A - ν.toMeasure A) A hA).trans le_self_add)
  · refine le_paperTVEDist fun τ _ _ hτ ↦ ?_
    exact iSup₂_le fun A hA ↦ tsub_le_iff_left.mpr (hτ A hA)

/-- Real-valued factor-of-two bridge between `paperTVEDist` and Mathlib's `tvDist`. -/
theorem two_mul_toReal_paperTVEDist_eq_tvDist {Z : Type*} [MeasurableSpace Z]
    (μ ν : ProbabilityMeasure Z) :
    2 * (paperTVEDist μ.toMeasure ν.toMeasure).toReal = tvDist μ.toMeasure ν.toMeasure := by
  rw [tvDist, ← two_mul_paperTVEDist_eq_etvDist μ ν, ENNReal.toReal_mul, ENNReal.toReal_ofNat]

/-- On probability measures, `paperTVEDist` is bounded above by `1`. -/
theorem paperTVEDist_le_one {Z : Type*} [MeasurableSpace Z] (μ ν : ProbabilityMeasure Z) :
    paperTVEDist μ.toMeasure ν.toMeasure ≤ 1 := by
  have hle : 2 * paperTVEDist μ.toMeasure ν.toMeasure ≤ 2 * (1 : ℝ≥0∞) := by
    rw [two_mul_paperTVEDist_eq_etvDist, mul_one]
    exact (etvDist_le_add (μ := μ.toMeasure) (ν := ν.toMeasure)).trans_eq (by simp; norm_num)
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp hle

/-- On probability measures, `paperTVEDist` is finite. -/
theorem paperTVEDist_ne_top {Z : Type*} [MeasurableSpace Z] (μ ν : ProbabilityMeasure Z) :
    paperTVEDist μ.toMeasure ν.toMeasure ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (paperTVEDist_le_one μ ν)

/-- On a compact Borel metric space, vanishing $\mathrm{LP}_\varepsilon$ discrepancy is equivalent
to the existence of a coupling supported within distance $\varepsilon$. -/
theorem lpShiftDiscrepancy_eq_zero_iff_exists_coupling {Z : Type*} [MetricSpace Z]
    [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (ε : ℝ≥0) (μ ν : ProbabilityMeasure Z) :
    lpShiftDiscrepancy ε μ.toMeasure ν.toMeasure = 0 ↔
      ∃ π, TauCeti.IsCoupling π μ.toMeasure ν.toMeasure ∧ ∀ᵐ z ∂π, dist z.1 z.2 ≤ ε := by
  have : PolishSpace Z := inferInstance
  let c : Z × Z → ℝ≥0∞ :=
    fun z ↦ Set.indicator {w : Z × Z | (ε : ℝ≥0∞) < edist w.1 w.2} (fun _ ↦ 1) z
  have hU_eq :
      {w : Z × Z | (ε : ℝ≥0∞) < edist w.1 w.2} = {w : Z × Z | (ε : ℝ) < dist w.1 w.2} := by
    ext w
    simp only [mem_ofPred_eq, edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ε.coe_nonneg
  have hU_open : IsOpen {w : Z × Z | (ε : ℝ≥0∞) < edist w.1 w.2} := by
    rw [hU_eq]
    exact isOpen_lt continuous_const continuous_dist
  have hc_lsc : LowerSemicontinuous c := hU_open.lowerSemicontinuous_indicator zero_le_one
  have hc_meas : Measurable c := measurable_const.indicator hU_open.measurableSet
  constructor
  · intro hzero
    obtain ⟨π, hπopt⟩ := TauCeti.exists_isOptimalCoupling μ.toMeasure ν.toMeasure hc_lsc
    refine ⟨π, hπopt.toIsCoupling, ?_⟩
    have hint : ∫⁻ z, c z ∂π = 0 := by
      simpa only [lpShiftDiscrepancy_def] using hπopt.lintegral_eq.trans
        (by simpa only [lpShiftDiscrepancy_def] using hzero)
    have hae : c =ᵐ[π] 0 := (lintegral_eq_zero_iff hc_meas).mp hint
    filter_upwards [hae] with z hz
    by_contra hgt
    push Not at hgt
    have hmem : z ∈ {w : Z × Z | (ε : ℝ≥0∞) < edist w.1 w.2} := by
      rw [hU_eq]
      exact hgt
    simp [c, hmem] at hz
  · rintro ⟨π, hπ, hae⟩
    refine le_antisymm ?_ bot_le
    have hzero : π {w : Z × Z | (ε : ℝ≥0∞) < edist w.1 w.2} = 0 := by
      rw [hU_eq]
      exact measure_mono_null (fun w hw ↦ not_le.mpr hw) (ae_iff.mp hae)
    exact (lpShiftDiscrepancy_le_of_isCoupling hπ measurable_edist).trans_eq hzero

/-- On a compact Borel metric space, the $p$-Wasserstein distance between probability measures is
bounded above by the diameter of the space. -/
theorem wassersteinEDist_le_diam {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (p : ℝ≥0) (hp : 1 ≤ p)
    (μ ν : ProbabilityMeasure Z) :
    TauCeti.wassersteinEDist (p : ℝ≥0∞) μ.toMeasure ν.toMeasure ≤
      ENNReal.ofReal (Metric.diam (Set.univ : Set Z)) := by
  let π : Measure (Z × Z) := μ.toMeasure.prod ν.toMeasure
  have hπ : TauCeti.IsCoupling π μ.toMeasure ν.toMeasure :=
    TauCeti.isCoupling_prod μ.toMeasure ν.toMeasure
  have hp0 : (p : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (zero_lt_one.trans_le hp).ne'
  refine (TauCeti.wassersteinEDist_le hπ (p : ℝ≥0∞)).trans ?_
  have hbound : ∀ z : Z × Z,
      ‖edist z.1 z.2‖ₑ ≤ ENNReal.ofReal (Metric.diam (Set.univ : Set Z)) := fun z ↦ by
    rw [eNorm_eq_self, edist_dist]
    exact ENNReal.ofReal_le_ofReal
      (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ z.1) (mem_univ z.2))
  calc eLpNorm (fun z : Z × Z ↦ edist z.1 z.2) (p : ℝ≥0∞) π
      ≤ eLpNorm (fun _ : Z × Z ↦ ENNReal.ofReal (Metric.diam (Set.univ : Set Z)))
          (p : ℝ≥0∞) π := eLpNorm_mono_eNorm measurable_edist.aestronglyMeasurable hbound
    _ = ENNReal.ofReal (Metric.diam (Set.univ : Set Z)) := by
        rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero π), eNorm_eq_self,
          measure_univ, ENNReal.one_rpow, mul_one]

/-- On a compact Borel metric space, the $p$-Wasserstein extended distance between probability
measures is finite. -/
theorem wassersteinEDist_ne_top {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (p : ℝ≥0) (hp : 1 ≤ p)
    (μ ν : ProbabilityMeasure Z) :
    TauCeti.wassersteinEDist (p : ℝ≥0∞) μ.toMeasure ν.toMeasure ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (wassersteinEDist_le_diam p hp μ ν)

end MetricEquivalences

section LevyProkhorovWasserstein

/-- Lower bound of the Wasserstein-versus-Lévy–Prokhorov comparison in extended nonnegative reals:
$\mathrm{LP}(\mu, \nu)^{(p+1)/p} \le W_p(\mu, \nu)$. -/
theorem levyProkhorovEDist_rpow_le_wassersteinEDist {Z : Type*} [PseudoMetricSpace Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] (p : ℝ≥0) (hp : 1 ≤ p)
    (μ ν : ProbabilityMeasure Z) :
    levyProkhorovEDist μ.toMeasure ν.toMeasure ^ (((p : ℝ) + 1) / (p : ℝ)) ≤
      TauCeti.wassersteinEDist (p : ℝ≥0∞) μ.toMeasure ν.toMeasure := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hp0 : (p : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (zero_lt_one.trans_le hp).ne'
  have hp_top : (p : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  set W : ℝ≥0∞ := TauCeti.wassersteinEDist (p : ℝ≥0∞) μ.toMeasure ν.toMeasure
  have hLP : levyProkhorovEDist μ.toMeasure ν.toMeasure ≤
      W ^ ((p : ℝ) / ((p : ℝ) + 1)) := by
    refine levyProkhorovEDist_le_of_forall_le μ.toMeasure ν.toMeasure _ fun δ B hδ hδ_top hB ↦ ?_
    have hδ0 : δ ≠ 0 := (lt_of_le_of_lt bot_le hδ).ne'
    have hδ_top' : δ ≠ ∞ := hδ_top.ne
    have hW_lt : W < δ ^ (((p : ℝ) + 1) / (p : ℝ)) := by
      have hr := ENNReal.rpow_lt_rpow hδ hp1_pos
      rw [← ENNReal.rpow_mul,
        show ((p : ℝ) / ((p : ℝ) + 1)) * ((p : ℝ) + 1) = (p : ℝ) by field_simp] at hr
      have hr' := ENNReal.rpow_lt_rpow hr (one_div_pos.mpr hp_pos)
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
        ← ENNReal.rpow_mul, mul_one_div] at hr'
    obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.mp hW_lt
    have hint_lt : ∫⁻ z, edist z.1 z.2 ^ (p : ℝ) ∂π < δ ^ ((p : ℝ) + 1) := by
      have hp_toReal : (p : ℝ≥0∞).toReal = (p : ℝ) := ENNReal.coe_toReal p
      have he := TauCeti.eLpNorm_rpow_eq_lintegral (μ := π) hp0 hp_top
        measurable_edist.aemeasurable
      rw [hp_toReal] at he
      rw [← he]
      calc eLpNorm (fun z : Z × Z ↦ edist z.1 z.2) (p : ℝ≥0∞) π ^ (p : ℝ)
          < (δ ^ (((p : ℝ) + 1) / (p : ℝ))) ^ (p : ℝ) := ENNReal.rpow_lt_rpow hπ_lt hp_pos
        _ = δ ^ ((p : ℝ) + 1) := by
            rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hp_pos.ne']
    have hδp0 : δ ^ (p : ℝ) ≠ 0 := (ENNReal.rpow_pos hδ.bot_lt hδ_top').ne'
    have hδp_top : δ ^ (p : ℝ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp_pos.le hδ_top'
    have hbad : π {z : Z × Z | δ ≤ edist z.1 z.2} ≤ δ := by
      have hset : {z : Z × Z | δ ≤ edist z.1 z.2} =
          {z : Z × Z | δ ^ (p : ℝ) ≤ edist z.1 z.2 ^ (p : ℝ)} := by
        ext z
        exact (ENNReal.rpow_le_rpow_iff hp_pos).symm
      rw [hset]
      refine (meas_ge_le_lintegral_div
        ((measurable_edist.pow_const (p : ℝ)).aemeasurable) hδp0 hδp_top).trans ?_
      rw [ENNReal.div_le_iff_le_mul (Or.inl hδp0) (Or.inl hδp_top)]
      calc ∫⁻ z, edist z.1 z.2 ^ (p : ℝ) ∂π
          ≤ δ ^ ((p : ℝ) + 1) := hint_lt.le
        _ = δ * δ ^ (p : ℝ) := by
            rw [ENNReal.rpow_add _ _ hδ0 hδ_top', ENNReal.rpow_one, mul_comm]
    refine (hπ.measure_le_of_measure_setOf_le hbad hB).trans (add_le_add (measure_mono ?_) le_rfl)
    rintro y ⟨x, hx, hxy⟩
    rw [Metric.mem_thickening_iff_exists_edist_lt]
    exact ⟨x, hx, by rwa [edist_comm, ENNReal.ofReal_toReal hδ_top']⟩
  calc levyProkhorovEDist μ.toMeasure ν.toMeasure ^ (((p : ℝ) + 1) / (p : ℝ))
      ≤ (W ^ ((p : ℝ) / ((p : ℝ) + 1))) ^ (((p : ℝ) + 1) / (p : ℝ)) :=
        ENNReal.rpow_le_rpow hLP (by positivity)
    _ = W := by
        rw [← ENNReal.rpow_mul,
          show ((p : ℝ) / ((p : ℝ) + 1)) * (((p : ℝ) + 1) / (p : ℝ)) = 1 by field_simp,
          ENNReal.rpow_one]

/-- Extended-real lower bound using the paper's one-sided discrepancy `paperLPEDist`. -/
theorem paperLPEDist_rpow_le_wassersteinEDist {Z : Type*} [PseudoMetricSpace Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] (p : ℝ≥0) (hp : 1 ≤ p)
    (μ ν : ProbabilityMeasure Z) :
    paperLPEDist μ.toMeasure ν.toMeasure ^ (((p : ℝ) + 1) / (p : ℝ)) ≤
      TauCeti.wassersteinEDist (p : ℝ≥0∞) μ.toMeasure ν.toMeasure := by
  rw [paperLPEDist_eq_levyProkhorovEDist]
  exact levyProkhorovEDist_rpow_le_wassersteinEDist p hp μ ν

/-- Lower bound of the Wasserstein-versus-Lévy–Prokhorov comparison in real numbers on a compact
metric space: $\mathrm{LP}(\mu, \nu)^{(p+1)/p} \le W_p(\mu, \nu)$. -/
theorem levyProkhorovDist_rpow_le_wassersteinDist {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (p : ℝ≥0) (hp : 1 ≤ p)
    (μ ν : ProbabilityMeasure Z) :
    levyProkhorovDist μ.toMeasure ν.toMeasure ^ (((p : ℝ) + 1) / (p : ℝ)) ≤
      (TauCeti.wassersteinEDist (p : ℝ≥0∞) μ.toMeasure ν.toMeasure).toReal := by
  have hmono := ENNReal.toReal_mono (wassersteinEDist_ne_top p hp μ ν)
    (levyProkhorovEDist_rpow_le_wassersteinEDist p hp μ ν)
  rwa [← ENNReal.toReal_rpow, ← levyProkhorovDist] at hmono

/-- Real-valued lower bound using the paper's one-sided discrepancy `paperLPEDist`. -/
theorem toReal_paperLPEDist_rpow_le_wassersteinDist {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (p : ℝ≥0) (hp : 1 ≤ p)
    (μ ν : ProbabilityMeasure Z) :
    (paperLPEDist μ.toMeasure ν.toMeasure).toReal ^ (((p : ℝ) + 1) / (p : ℝ)) ≤
      (TauCeti.wassersteinEDist (p : ℝ≥0∞) μ.toMeasure ν.toMeasure).toReal := by
  rw [toReal_paperLPEDist_eq_levyProkhorovDist]
  exact levyProkhorovDist_rpow_le_wassersteinDist p hp μ ν

/-- Upper bound of the Wasserstein-versus-Lévy–Prokhorov comparison in extended nonnegative reals:
$W_p(\mu, \nu) \le (\mathrm{diam}(\mathcal{Z}) + 1)\,\mathrm{LP}(\mu, \nu)^{1/p}$. -/
theorem wassersteinEDist_le_diam_add_one_mul_levyProkhorovEDist_rpow {Z : Type*} [MetricSpace Z]
    [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] (p : ℝ≥0) (hp : 1 ≤ p)
    (μ ν : ProbabilityMeasure Z) :
    TauCeti.wassersteinEDist (p : ℝ≥0∞) μ.toMeasure ν.toMeasure ≤
      ENNReal.ofReal (Metric.diam (Set.univ : Set Z) + 1) *
        levyProkhorovEDist μ.toMeasure ν.toMeasure ^ (1 / (p : ℝ)) := by
  have : CompleteSpace Z := inferInstance
  have : SecondCountableTopology Z := inferInstance
  have hp_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp0 : (p : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (zero_lt_one.trans_le hp).ne'
  have hp_top : (p : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  set lp : ℝ≥0∞ := levyProkhorovEDist μ.toMeasure ν.toMeasure
  set D : ℝ := Metric.diam (Set.univ : Set Z)
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  have hdiam_le : TauCeti.wassersteinEDist (p : ℝ≥0∞) μ.toMeasure ν.toMeasure ≤
      ENNReal.ofReal (D + 1) :=
    (wassersteinEDist_le_diam p hp μ ν).trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hstep : ∀ τ : ℝ≥0∞, lp < τ →
      TauCeti.wassersteinEDist (p : ℝ≥0∞) μ.toMeasure ν.toMeasure ≤
        ENNReal.ofReal (D + 1) * τ ^ (1 / (p : ℝ)) := by
    intro τ hτ
    rcases le_or_gt τ 1 with hτ1 | hτ1
    · have hτ_top : τ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hτ1
      have hτr_nn : 0 ≤ τ.toReal := ENNReal.toReal_nonneg
      have hstr : ∀ A : Set Z, MeasurableSet A → μ.toMeasure A ≤
          ν.toMeasure (Metric.thickening τ.toReal A) + ENNReal.ofReal τ.toReal := by
        intro A hA
        rw [ENNReal.ofReal_toReal hτ_top]
        exact left_measure_le_of_levyProkhorovEDist_lt hτ hA
      obtain ⟨π, hπ, hπ_tail⟩ :=
        exists_isCoupling_dist_gt_le_of_thickening hτr_nn hstr
      have hW_pow : TauCeti.wassersteinEDist (p : ℝ≥0∞) μ.toMeasure ν.toMeasure ^ (p : ℝ) ≤
          τ * (ENNReal.ofReal D ^ (p : ℝ) + 1) := by
        calc TauCeti.wassersteinEDist (p : ℝ≥0∞) μ.toMeasure ν.toMeasure ^ (p : ℝ)
            ≤ ∫⁻ z, edist z.1 z.2 ^ (p : ℝ) ∂π := by
              simpa [ENNReal.coe_toReal] using
                TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist hp0 hp_top hπ
          _ ≤ ∫⁻ z, (τ ^ (p : ℝ) + {w : Z × Z | τ.toReal < dist w.1 w.2}.indicator
                (fun _ ↦ ENNReal.ofReal D ^ (p : ℝ)) z) ∂π := by
              refine lintegral_mono fun z ↦ ?_
              by_cases hgt : τ.toReal < dist z.1 z.2
              · simp only [mem_ofPred_eq, hgt, indicator_of_mem]
                refine le_add_left (ENNReal.rpow_le_rpow ?_ hp_pos.le)
                rw [edist_dist]
                exact ENNReal.ofReal_le_ofReal
                  (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ z.1)
                    (mem_univ z.2))
              · have hle : dist z.1 z.2 ≤ τ.toReal := not_lt.mp hgt
                simp only [mem_ofPred_eq, hgt, not_false_eq_true, indicator_of_notMem, add_zero]
                refine ENNReal.rpow_le_rpow ?_ hp_pos.le
                rw [edist_dist, ← ENNReal.ofReal_toReal hτ_top]
                exact ENNReal.ofReal_le_ofReal hle
          _ = τ ^ (p : ℝ) * π univ +
                ENNReal.ofReal D ^ (p : ℝ) * π {w : Z × Z | τ.toReal < dist w.1 w.2} := by
              have hU_mble : MeasurableSet {w : Z × Z | τ.toReal < dist w.1 w.2} :=
                (isOpen_lt continuous_const continuous_dist).measurableSet
              rw [lintegral_add_right _ (measurable_const.indicator hU_mble),
                lintegral_const, lintegral_indicator hU_mble, setLIntegral_const]
          _ ≤ τ ^ (p : ℝ) * 1 + ENNReal.ofReal D ^ (p : ℝ) * ENNReal.ofReal τ.toReal := by
              have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
              rw [measure_univ]
              exact add_le_add le_rfl (mul_le_mul_right hπ_tail _)
          _ ≤ τ + ENNReal.ofReal D ^ (p : ℝ) * τ := by
              rw [mul_one, ENNReal.ofReal_toReal hτ_top]
              exact add_le_add
                ((ENNReal.rpow_le_rpow_of_exponent_ge hτ1 hp_real).trans_eq (ENNReal.rpow_one τ))
                le_rfl
          _ = τ * (ENNReal.ofReal D ^ (p : ℝ) + 1) := by ring
      have hroot := ENNReal.rpow_le_rpow hW_pow (one_div_nonneg.mpr hp_pos.le)
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le)] at hroot
      refine hroot.trans ?_
      have hsum_le : (ENNReal.ofReal D ^ (p : ℝ) + 1) ^ (1 / (p : ℝ)) ≤
          ENNReal.ofReal (D + 1) := by
        calc (ENNReal.ofReal D ^ (p : ℝ) + 1) ^ (1 / (p : ℝ))
            = (ENNReal.ofReal D ^ (p : ℝ) + (1 : ℝ≥0∞) ^ (p : ℝ)) ^ (1 / (p : ℝ)) := by
              rw [ENNReal.one_rpow]
          _ ≤ ENNReal.ofReal D + 1 := ENNReal.rpow_add_rpow_le_add _ _ hp_real
          _ = ENNReal.ofReal (D + 1) := by
              rw [ENNReal.ofReal_add hD0 zero_le_one, ENNReal.ofReal_one]
      rw [mul_comm (ENNReal.ofReal (D + 1))]
      exact mul_le_mul_right hsum_le _
    · have h1_le : (1 : ℝ≥0∞) ≤ τ ^ (1 / (p : ℝ)) := by
        simpa only [ENNReal.one_rpow] using
          ENNReal.rpow_le_rpow hτ1.le (one_div_nonneg.mpr hp_pos.le)
      calc TauCeti.wassersteinEDist (p : ℝ≥0∞) μ.toMeasure ν.toMeasure
          ≤ ENNReal.ofReal (D + 1) * 1 := by simpa using hdiam_le
        _ ≤ ENNReal.ofReal (D + 1) * τ ^ (1 / (p : ℝ)) := mul_le_mul_right h1_le _
  have hlp_ne_top : lp ≠ ∞ := levyProkhorovEDist_ne_top μ.toMeasure ν.toMeasure
  have htend_inv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have htend_arg : Tendsto (fun n : ℕ ↦ lp + (n + 1 : ℝ≥0∞)⁻¹) atTop (𝓝 lp) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_zero] using tendsto_const_nhds.add htend_inv
  have htend : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (D + 1) * (lp + (n + 1 : ℝ≥0∞)⁻¹) ^ (1 / (p : ℝ)))
      atTop (𝓝 (ENNReal.ofReal (D + 1) * lp ^ (1 / (p : ℝ)))) :=
    ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_rpow_const (y := 1 / (p : ℝ))).tendsto lp |>.comp htend_arg)
      (Or.inr ENNReal.ofReal_ne_top)
  refine ge_of_tendsto htend (Eventually.of_forall fun n ↦ hstep _ ?_)
  exact ENNReal.lt_add_right hlp_ne_top (ENNReal.inv_ne_zero.mpr (by simp))

/-- Extended-real upper bound using the paper's one-sided discrepancy `paperLPEDist`. -/
theorem wassersteinEDist_le_diam_add_one_mul_paperLPEDist_rpow {Z : Type*} [MetricSpace Z]
    [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] (p : ℝ≥0) (hp : 1 ≤ p)
    (μ ν : ProbabilityMeasure Z) :
    TauCeti.wassersteinEDist (p : ℝ≥0∞) μ.toMeasure ν.toMeasure ≤
      ENNReal.ofReal (Metric.diam (Set.univ : Set Z) + 1) *
        paperLPEDist μ.toMeasure ν.toMeasure ^ (1 / (p : ℝ)) := by
  rw [paperLPEDist_eq_levyProkhorovEDist]
  exact wassersteinEDist_le_diam_add_one_mul_levyProkhorovEDist_rpow p hp μ ν

/-- Upper bound of the Wasserstein-versus-Lévy–Prokhorov comparison in real numbers on a compact
metric space:
$W_p(\mu, \nu) \le (\mathrm{diam}(\mathcal{Z}) + 1)\,\mathrm{LP}(\mu, \nu)^{1/p}$. -/
theorem wassersteinDist_le_diam_add_one_mul_levyProkhorovDist_rpow {Z : Type*} [MetricSpace Z]
    [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] (p : ℝ≥0) (hp : 1 ≤ p)
    (μ ν : ProbabilityMeasure Z) :
    (TauCeti.wassersteinEDist (p : ℝ≥0∞) μ.toMeasure ν.toMeasure).toReal ≤
      (Metric.diam (Set.univ : Set Z) + 1) *
        levyProkhorovDist μ.toMeasure ν.toMeasure ^ (1 / (p : ℝ)) := by
  have hrhs_top : ENNReal.ofReal (Metric.diam (Set.univ : Set Z) + 1) *
      levyProkhorovEDist μ.toMeasure ν.toMeasure ^ (1 / (p : ℝ)) ≠ ∞ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (levyProkhorovEDist_ne_top μ.toMeasure ν.toMeasure)
  have hmono := ENNReal.toReal_mono hrhs_top
    (wassersteinEDist_le_diam_add_one_mul_levyProkhorovEDist_rpow p hp μ ν)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (add_nonneg Metric.diam_nonneg zero_le_one),
    ← ENNReal.toReal_rpow, ← levyProkhorovDist] at hmono

/-- Real-valued upper bound using the paper's one-sided discrepancy `paperLPEDist`. -/
theorem wassersteinDist_le_diam_add_one_mul_toReal_paperLPEDist_rpow {Z : Type*} [MetricSpace Z]
    [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] (p : ℝ≥0) (hp : 1 ≤ p)
    (μ ν : ProbabilityMeasure Z) :
    (TauCeti.wassersteinEDist (p : ℝ≥0∞) μ.toMeasure ν.toMeasure).toReal ≤
      (Metric.diam (Set.univ : Set Z) + 1) *
        (paperLPEDist μ.toMeasure ν.toMeasure).toReal ^ (1 / (p : ℝ)) := by
  rw [toReal_paperLPEDist_eq_levyProkhorovDist]
  exact wassersteinDist_le_diam_add_one_mul_levyProkhorovDist_rpow p hp μ ν

end LevyProkhorovWasserstein

section TotalVariationKlWasserstein

/-- Diameter-weighted total variation upper bound on the $p$-Wasserstein distance in extended
nonnegative reals: $W_p(\mu, \nu) \le \mathrm{diam}(\mathcal{Z})\,\mathrm{TV}(\mu, \nu)^{1/p}$.
-/
theorem wassersteinEDist_le_diam_mul_paperTVEDist_rpow {Z : Type*} [MetricSpace Z]
    [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] (p : ℝ≥0) (hp : 1 ≤ p)
    (μ ν : ProbabilityMeasure Z) :
    TauCeti.wassersteinEDist (p : ℝ≥0∞) μ.toMeasure ν.toMeasure ≤
      ENNReal.ofReal (Metric.diam (Set.univ : Set Z)) *
        paperTVEDist μ.toMeasure ν.toMeasure ^ (1 / (p : ℝ)) := by
  have : SecondCountableTopology Z := inferInstance
  have : MeasurableEq Z := inferInstance
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp0 : (p : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (zero_lt_one.trans_le hp).ne'
  have hp_top : (p : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  set D : ℝ := Metric.diam (Set.univ : Set Z)
  set M : ℝ≥0∞ := ENNReal.ofReal D ^ (p : ℝ)
  have hdiag : ∀ x : Z, edist x x ^ (p : ℝ) = 0 := fun x ↦ by
    simp [ENNReal.zero_rpow_of_pos hp_pos]
  have hbound : ∀ z : Z × Z, edist z.1 z.2 ^ (p : ℝ) ≤ M := fun z ↦ by
    refine ENNReal.rpow_le_rpow ?_ hp_pos.le
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal
      (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ z.1) (mem_univ z.2))
  have hM : M ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top
  have htc := MeasureTheory.two_mul_transportCost_le_mul_etvDist hdiag hbound hM
    (μ := μ.toMeasure) (ν := ν.toMeasure) (by simp)
  have hW_pow : TauCeti.wassersteinEDist (p : ℝ≥0∞) μ.toMeasure ν.toMeasure ^ (p : ℝ) ≤
      M * paperTVEDist μ.toMeasure ν.toMeasure := by
    rw [← ENNReal.coe_toReal p,
      TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp_top,
      ENNReal.coe_toReal p]
    rw [← ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top]
    refine htc.trans_eq ?_
    rw [← two_mul_paperTVEDist_eq_etvDist μ ν]
    ring
  have hroot := ENNReal.rpow_le_rpow hW_pow (one_div_nonneg.mpr hp_pos.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at hroot

/-- Pinsker's inequality for the paper's one-sided total variation discrepancy:
$\mathrm{TV}(\mu, \nu)^2 \le \mathrm{KL}(\mu, \nu) / 2$. -/
theorem paperTVEDist_le_sqrt_half_klDiv {Z : Type*} [MeasurableSpace Z]
    (μ ν : ProbabilityMeasure Z) :
    paperTVEDist μ.toMeasure ν.toMeasure ^ 2 ≤ klDiv μ.toMeasure ν.toMeasure / 2 := by
  have hp := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ.toMeasure) (ν := ν.toMeasure)
  rw [← two_mul_paperTVEDist_eq_etvDist μ ν] at hp
  rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
  rw [← ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top]
  calc 2 * (2 * paperTVEDist μ.toMeasure ν.toMeasure ^ 2)
      = (2 * paperTVEDist μ.toMeasure ν.toMeasure) ^ 2 := by ring
    _ ≤ 2 * klDiv μ.toMeasure ν.toMeasure := hp

/-- Chained Wasserstein–total variation–KL divergence bound under finite KL divergence:
$W_p(\mu, \nu) \le \mathrm{diam}(\mathcal{Z})\,\mathrm{TV}(\mu, \nu)^{1/p} \le
\mathrm{diam}(\mathcal{Z})\,(\mathrm{KL}(\mu, \nu) / 2)^{1/(2p)}$. -/
theorem wassersteinDist_le_diam_mul_tv_le_kl {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (p : ℝ≥0) (hp : 1 ≤ p)
    (μ ν : ProbabilityMeasure Z) (hkl : klDiv μ.toMeasure ν.toMeasure ≠ ∞) :
    (TauCeti.wassersteinEDist (p : ℝ≥0∞) μ.toMeasure ν.toMeasure).toReal ≤
        Metric.diam (Set.univ : Set Z) *
          (paperTVEDist μ.toMeasure ν.toMeasure).toReal ^ (1 / (p : ℝ)) ∧
      Metric.diam (Set.univ : Set Z) *
          (paperTVEDist μ.toMeasure ν.toMeasure).toReal ^ (1 / (p : ℝ)) ≤
        Metric.diam (Set.univ : Set Z) *
          ((klDiv μ.toMeasure ν.toMeasure).toReal / 2) ^ (1 / (2 * (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hrhs_top : ENNReal.ofReal (Metric.diam (Set.univ : Set Z)) *
      paperTVEDist μ.toMeasure ν.toMeasure ^ (1 / (p : ℝ)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (paperTVEDist_ne_top μ ν))
  have h1 := ENNReal.toReal_mono hrhs_top
    (wassersteinEDist_le_diam_mul_paperTVEDist_rpow p hp μ ν)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal Metric.diam_nonneg, ← ENNReal.toReal_rpow] at h1
  refine ⟨h1, ?_⟩
  have htv_kl := ENNReal.toReal_mono (ENNReal.div_ne_top hkl two_ne_zero)
    (paperTVEDist_le_sqrt_half_klDiv μ ν)
  rw [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_ofNat] at htv_kl
  have hpow : (paperTVEDist μ.toMeasure ν.toMeasure).toReal ^ (1 / (p : ℝ)) ≤
      ((klDiv μ.toMeasure ν.toMeasure).toReal / 2) ^ (1 / (2 * (p : ℝ))) := by
    have hpow_le := Real.rpow_le_rpow (sq_nonneg _) htv_kl
      (by positivity : 0 ≤ 1 / (2 * (p : ℝ)))
    rwa [← Real.rpow_two, ← Real.rpow_mul ENNReal.toReal_nonneg,
      show (2 : ℝ) * (1 / (2 * (p : ℝ))) = 1 / (p : ℝ) by field_simp] at hpow_le
  exact mul_le_mul_of_nonneg_left hpow Metric.diam_nonneg

/-- The composite SR-WDRO ambiguity set `ambiguitySet p ε γ D₀` is contained in a Wasserstein
ball around `D₀` of radius $\varepsilon + \mathrm{diam}(\mathcal{Z})\,(\gamma / 2)^{1/(2p)}$. -/
theorem ambiguitySet_subset_wassersteinBall {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (p : ℝ≥0) (hp : 1 ≤ p) (ε γ : ℝ≥0)
    (D₀ : ProbabilityMeasure Z) :
    ambiguitySet p ε γ D₀ ⊆
      wassersteinBall p
        ⟨(ε : ℝ) + Metric.diam (Set.univ : Set Z) * ((γ : ℝ) / 2) ^ (1 / (2 * (p : ℝ))),
          by positivity⟩
        D₀ := by
  have : CompleteSpace Z := inferInstance
  have : SecondCountableTopology Z := inferInstance
  have : StandardBorelSpace Z := inferInstance
  have hp_ge1 : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  intro D' hD'
  rw [mem_ambiguitySet_iff] at hD'
  obtain ⟨D'', hW, hK⟩ := hD'
  refine (mem_wassersteinBall_iff (Z := Z)).mpr ?_
  have hK_ne_top : klDiv D''.toMeasure D'.toMeasure ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top hK
  have hK_real : (klDiv D''.toMeasure D'.toMeasure).toReal ≤ (γ : ℝ) := by
    have hr := ENNReal.toReal_mono ENNReal.coe_ne_top hK
    simpa only [ENNReal.coe_toReal] using hr
  have h12 := wassersteinDist_le_diam_mul_tv_le_kl p hp D'' D' hK_ne_top
  have hW''_real :
      (TauCeti.wassersteinEDist (p : ℝ≥0∞) D''.toMeasure D'.toMeasure).toReal ≤
        Metric.diam (Set.univ : Set Z) * ((γ : ℝ) / 2) ^ (1 / (2 * (p : ℝ))) := by
    refine (h12.1.trans h12.2).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ Metric.diam_nonneg
    exact Real.rpow_le_rpow (div_nonneg ENNReal.toReal_nonneg zero_le_two)
      (div_le_div_of_nonneg_right hK_real zero_le_two) (by positivity)
  have hW'' : TauCeti.wassersteinEDist (p : ℝ≥0∞) D''.toMeasure D'.toMeasure ≤
      ENNReal.ofReal (Metric.diam (Set.univ : Set Z) * ((γ : ℝ) / 2) ^ (1 / (2 * (p : ℝ)))) := by
    rw [← ENNReal.ofReal_toReal (wassersteinEDist_ne_top p hp D'' D')]
    exact ENNReal.ofReal_le_ofReal hW''_real
  refine (TauCeti.wassersteinEDist_triangle measurable_edist hp_ge1
    D₀.toMeasure D''.toMeasure D'.toMeasure).trans ?_
  refine (add_le_add hW hW'').trans_eq ?_
  rw [← ENNReal.ofReal_coe_nnreal (p := ε), ← ENNReal.ofReal_add ε.coe_nonneg
    (mul_nonneg Metric.diam_nonneg (Real.rpow_nonneg (by positivity) _))]
  exact ENNReal.ofReal_eq_coe_nnreal _

end TotalVariationKlWasserstein

end Papers.arxiv_2503_04315
