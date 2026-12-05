module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Devraj Duggal, "Weighted
   CKP Inequalities Involving Rényi Divergence Powers", arXiv:2510.26002 (v1),
   https://arxiv.org/abs/2510.26002. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2510_26002.TransportEntropyDuality

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Corollary 3.2 Refutations and Joint Intended-Domain Non-Vacuity Witness

Concrete counterexamples refuting the uncorrected constants printed in Corollary 3.2 of
`arXiv:2510.26002v1` for both $\alpha \ge 2$ and $1 < \alpha < 2$, together with a continuous
atomless intended-domain non-vacuity witness on `ℝ` jointly instantiating Theorems 2.1, 2.2, 2.3,
Corollary 3.1, Repaired Corollary 3.2, and the Section 3 $W_1$ characterization `(3.2)`.

## Main declarations

* `Papers.arxiv_2510_26002.counterexample_cor32_printed_two_le`: refutation of printed
  Corollary 3.2 ($2^{1/p}$) at $\alpha = 2$, $p = 3$ on $\mu = \frac{1}{2}\delta_{-1} +
  \frac{1}{2}\delta_1$ and $\nu = \delta_1$.
* `Papers.arxiv_2510_26002.counterexample_cor32_printed_lt_two`: refutation of printed
  Corollary 3.2 ($(16\beta^\beta)^{1/p}$) at $\alpha = 3/2$ ($\beta = 3$), $p = 10$ on the same
  two-point distributions.
* `Papers.arxiv_2510_26002.joint_nonvacuity_witness_CKP_transport`: continuous atomless
  intended-domain witness on `ℝ` (`volume.restrict (Icc 0 1)` with density $1/2 + x$) with
  strictly positive finite divergences, Wasserstein distances, weighted total variation distances,
  and metric moments.

## Source correspondence

* `Weighted_CKP_inequalities.tex` (`arXiv:2510.26002v1`),
  Section 3 (Corollary 3.2, lines `440`–`446`).

## Formalization Notes

* `counterexample_cor32_printed_two_le` and `counterexample_cor32_printed_lt_two` certify that
  printed Corollary 3.2 omits the $2^{p-1}$ Bolley–Villani factor from `(3.5)` (giving $2^{1/p}$
  instead of $2$ for $\alpha \ge 2$, and $(16\beta^\beta)^{1/p}$ instead of
  $(2^{p+1}\beta^\beta)^{1/p}$ for $1 < \alpha < 2$).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_26002

/-! ### Counterexamples to printed Corollary 3.2 -/

section Corollary32Counterexamples

private noncomputable def twoPointSymmMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)

private lemma isProbabilityMeasure_twoPointSymm : IsProbabilityMeasure twoPointSymmMeasure :=
  ⟨by
    simp only [twoPointSymmMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ,
      Pi.one_apply, mul_one]
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
    exact ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top⟩

private lemma lintegral_twoPointSymm {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, h x ∂twoPointSymmMeasure = (1 / 2 : ℝ≥0∞) * h (-1) + (1 / 2 : ℝ≥0∞) * h 1 := by
  rw [twoPointSymmMeasure, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hh, lintegral_dirac' _ hh, smul_eq_mul, smul_eq_mul]

private lemma integral_twoPointSymm {h : ℝ → ℝ} (hh : Measurable h) :
    ∫ x, h x ∂twoPointSymmMeasure = (h (-1) + h 1) / 2 := by
  have hi1 : Integrable h ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (by simp : ‖h (-1)‖ₑ < ∞)).smul_measure (by norm_num)
  have hi2 : Integrable h ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp : ‖h 1‖ₑ < ∞)).smul_measure (by norm_num)
  rw [twoPointSymmMeasure, integral_add_measure hi1 hi2, integral_smul_measure,
    integral_smul_measure, integral_dirac' _ _ hh.stronglyMeasurable,
    integral_dirac' _ _ hh.stronglyMeasurable]
  simp only [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  ring

private lemma twoPointSymm_withDensity_eq_dirac :
    let f : ℝ → ℝ := fun x ↦ if x = 1 then 2 else 0
    IsProbDensity twoPointSymmMeasure f ∧
      twoPointSymmMeasure.withDensity (fun x ↦ ENNReal.ofReal (f x)) = Measure.dirac (1 : ℝ) := by
  intro f
  have : IsProbabilityMeasure twoPointSymmMeasure := isProbabilityMeasure_twoPointSymm
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_singleton (1 : ℝ)) measurable_const measurable_const
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x ↦ by dsimp only [f]; split_ifs <;> norm_num
  have hf_int : Integrable f twoPointSymmMeasure :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 2
      (.of_forall fun x ↦ by dsimp only [f]; rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
  have hf_mean : ∫ x, f x ∂twoPointSymmMeasure = 1 := by
    rw [integral_twoPointSymm hf_meas]
    simp only [f]
    norm_num
  have hf_prob : IsProbDensity twoPointSymmMeasure f :=
    isProbDensity_iff.mpr ⟨hf_meas.aemeasurable, .of_forall hf_nn, hf_int, hf_mean⟩
  refine ⟨hf_prob, Measure.ext fun s hs ↦ ?_⟩
  rw [withDensity_apply _ hs, ← lintegral_indicator₀ hs.nullMeasurableSet,
    lintegral_twoPointSymm (hf_meas.ennreal_ofReal.indicator hs)]
  have hfm1 : f (-1) = 0 := by dsimp only [f]; norm_num
  have hm1 : s.indicator (fun x ↦ ENNReal.ofReal (f x)) (-1) = 0 := by
    by_cases hm : (-1 : ℝ) ∈ s
    · rw [Set.indicator_of_mem hm, hfm1, ENNReal.ofReal_zero]
    · rw [Set.indicator_of_notMem hm]
  by_cases h1 : (1 : ℝ) ∈ s
  · rw [hm1, Set.indicator_of_mem h1, mul_zero, zero_add]
    have hf1 : ENNReal.ofReal (f 1) = 2 := by simp [f]
    rw [hf1, Measure.dirac_apply' _ hs, Set.indicator_of_mem h1, Pi.one_apply,
      show (1 / 2 : ℝ≥0∞) * 2 = 1 by
        rw [one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]]
  · rw [hm1, Set.indicator_of_notMem h1, mul_zero, add_zero,
      Measure.dirac_apply' _ hs, Set.indicator_of_notMem h1]

private lemma metricMoment_twoPointSymm {q : ℝ} (hq : 0 < q) :
    eMetricMoment q twoPointSymmMeasure 0 = 1 ∧ metricMoment q twoPointSymmMeasure 0 = 1 := by
  have he : eMetricMoment q twoPointSymmMeasure 0 = 1 := by
    have hed0_meas : Measurable (fun x : ℝ ↦ edist x (0 : ℝ)) :=
      (continuous_id.edist continuous_const).measurable
    rw [eMetricMoment_eq_lintegral_rpow hq,
      lintegral_twoPointSymm (hed0_meas.pow_const q)]
    have hed1 : edist (-1 : ℝ) 0 = 1 := by
      rw [edist_dist, Real.dist_eq, sub_zero, abs_neg, abs_one, ENNReal.ofReal_one]
    have hed2 : edist (1 : ℝ) 0 = 1 := by
      rw [edist_dist, Real.dist_eq, sub_zero, abs_one, ENNReal.ofReal_one]
    rw [hed1, hed2, ENNReal.one_rpow, mul_one, ← two_mul, one_div,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, ENNReal.one_rpow]
  exact ⟨he, by rw [metricMoment_def, he, ENNReal.toReal_one]⟩

private lemma tsallisDiv_dirac_twoPointSymm {α : ℝ} (hα : 1 < α) :
    tsallisDiv α (Measure.dirac (1 : ℝ)) twoPointSymmMeasure =
      ENNReal.ofReal ((α - 1)⁻¹ * (2 ^ (α - 1) - 1)) := by
  have : IsProbabilityMeasure twoPointSymmMeasure := isProbabilityMeasure_twoPointSymm
  obtain ⟨hf_prob, hwd⟩ := twoPointSymm_withDensity_eq_dirac
  let f : ℝ → ℝ := fun x ↦ if x = 1 then 2 else 0
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_singleton (1 : ℝ)) measurable_const measurable_const
  have hf_lp : MemLp f (ENNReal.ofReal α) twoPointSymmMeasure :=
    MemLp.of_bound hf_meas.aestronglyMeasurable 2
      (.of_forall fun x ↦ by dsimp only [f]; rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
  have hts := tsallisDiv_withDensity_of_memLp hα hf_prob hf_lp
  change tsallisDiv α (twoPointSymmMeasure.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    twoPointSymmMeasure = _ at hts
  rw [hwd] at hts
  have hint : ∫ x, f x ^ α ∂twoPointSymmMeasure = 2 ^ (α - 1) := by
    rw [integral_twoPointSymm (hf_meas.pow_const α)]
    have hα0 : 0 < α := zero_lt_one.trans hα
    have h0 : f (-1) ^ α = 0 := by
      have : f (-1) = 0 := by dsimp only [f]; norm_num
      rw [this, Real.zero_rpow hα0.ne']
    have h1 : f 1 ^ α = 2 ^ α := by simp [f]
    rw [h0, h1, zero_add, div_eq_mul_inv, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_add two_pos, ← sub_eq_add_neg]
  rwa [hint] at hts

private lemma wassersteinEDist_twoPointSymm_dirac {p : ℝ} (hp : 1 ≤ p) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) twoPointSymmMeasure (Measure.dirac (1 : ℝ))).toReal
      = (2 ^ (p - 1)) ^ (1 / p) := by
  have : IsProbabilityMeasure twoPointSymmMeasure := isProbabilityMeasure_twoPointSymm
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hed_meas : Measurable (fun x : ℝ ↦ edist x (1 : ℝ)) :=
    (continuous_id.edist continuous_const).measurable
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ edist x 1) twoPointSymmMeasure :=
    hed_meas.aestronglyMeasurable
  rw [TauCeti.wassersteinEDist_dirac_right measurable_edist (ENNReal.ofReal p)
    twoPointSymmMeasure 1,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hp0.le]
  have hcongr : ∫⁻ x, ‖edist x (1 : ℝ)‖ₑ ^ p ∂twoPointSymmMeasure =
      ∫⁻ x, edist x (1 : ℝ) ^ p ∂twoPointSymmMeasure :=
    lintegral_congr fun x ↦ by rw [eNorm_eq_self]
  rw [hcongr, lintegral_twoPointSymm (hed_meas.pow_const p)]
  have hed1 : edist (-1 : ℝ) 1 = 2 := by
    rw [edist_dist, Real.dist_eq]
    norm_num
  have hed2 : edist (1 : ℝ) 1 = 0 := edist_self 1
  rw [hed1, hed2, ENNReal.zero_rpow_of_pos hp0, mul_zero, add_zero]
  have h2p : (1 / 2 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ p = ENNReal.ofReal (2 ^ (p - 1)) := by
    have hrw : (2 : ℝ≥0∞) ^ p = ENNReal.ofReal (2 ^ p) := by
      rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_nonneg zero_le_two hp0.le]
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (2 ^ (-1 : ℝ)) := by
      rw [one_div, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos]
      norm_num
    rw [hrw, hhalf, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos,
      neg_add_eq_sub]
  rw [h2p, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.toReal_ofReal (by positivity)]

/-- Concrete counterexample refuting the unscaled $2^{1/p}$ prefactor in the $\alpha \ge 2$
$W_p$ transport–entropy bound: for $\mu = \frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_1$,
$\nu = \delta_1$, $x_0 = 0$, $\alpha = 2$, and $p = 3$, we have $M_6(\mu, 0) = 1$ and
$T_2(\nu \Vert \mu) = 1$, while $W_3(\mu, \nu) = 4^{1/3} > 2^{1/3}$. -/
theorem counterexample_cor32_printed_two_le :
    let μ : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)
    let ν : Measure ℝ := Measure.dirac (1 : ℝ)
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      eMetricMoment (2 * 3) μ 0 ≠ ∞ ∧ tsallisDiv 2 ν μ ≠ ∞ ∧
      (2 : ℝ) ^ (1 / 3 : ℝ) * metricMoment (2 * 3) μ 0 *
          (tsallisDiv 2 ν μ).toReal ^ (1 / (2 * 3 : ℝ)) <
        (TauCeti.wassersteinEDist (ENNReal.ofReal 3) μ ν).toReal := by
  change IsProbabilityMeasure twoPointSymmMeasure ∧
    IsProbabilityMeasure (Measure.dirac (1 : ℝ)) ∧
    eMetricMoment (2 * 3) twoPointSymmMeasure 0 ≠ ∞ ∧
    tsallisDiv 2 (Measure.dirac (1 : ℝ)) twoPointSymmMeasure ≠ ∞ ∧
    (2 : ℝ) ^ (1 / 3 : ℝ) * metricMoment (2 * 3) twoPointSymmMeasure 0 *
        (tsallisDiv 2 (Measure.dirac (1 : ℝ)) twoPointSymmMeasure).toReal ^ (1 / (2 * 3 : ℝ)) <
      (TauCeti.wassersteinEDist (ENNReal.ofReal 3) twoPointSymmMeasure
        (Measure.dirac (1 : ℝ))).toReal
  have hprob : IsProbabilityMeasure twoPointSymmMeasure := isProbabilityMeasure_twoPointSymm
  obtain ⟨hmom_eq, hmom_val⟩ := metricMoment_twoPointSymm (q := 2 * 3) (by norm_num)
  have hmom_fin : eMetricMoment (2 * 3) twoPointSymmMeasure 0 ≠ ∞ := by
    rw [hmom_eq]; exact ENNReal.one_ne_top
  have hT_eq : tsallisDiv 2 (Measure.dirac (1 : ℝ)) twoPointSymmMeasure = 1 := by
    rw [tsallisDiv_dirac_twoPointSymm one_lt_two]
    norm_num
  have hT_fin : tsallisDiv 2 (Measure.dirac (1 : ℝ)) twoPointSymmMeasure ≠ ∞ := by
    rw [hT_eq]; exact ENNReal.one_ne_top
  have hW_val : (TauCeti.wassersteinEDist (ENNReal.ofReal 3) twoPointSymmMeasure
      (Measure.dirac (1 : ℝ))).toReal = (4 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [wassersteinEDist_twoPointSymm_dirac (by norm_num)]
    norm_num
  refine ⟨hprob, inferInstance, hmom_fin, hT_fin, ?_⟩
  rw [hmom_val, hT_eq, ENNReal.toReal_one, Real.one_rpow, mul_one, mul_one, hW_val]
  exact Real.rpow_lt_rpow zero_le_two (by norm_num) (by norm_num)

/-- Concrete counterexample refuting the $(16 \beta^\beta)^{1/p}$ prefactor in the $1 < \alpha < 2$
$W_p$ transport–entropy bound when $p > 3$: for
$\mu = \frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_1$, $\nu = \delta_1$, $x_0 = 0$,
$\alpha = 3/2$ ($\beta = 3$), and $p = 10$, we have $M_{40}(\mu, 0) = 1$ and
$T_{3/2}(\nu \Vert \mu) = 2(\sqrt{2} - 1) < 1$, while
$W_{10}(\mu, \nu) = 512^{1/10} > (16 \cdot 3^3)^{1/10} T_{3/2}^{1/20}$. -/
theorem counterexample_cor32_printed_lt_two :
    let μ : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)
    let ν : Measure ℝ := Measure.dirac (1 : ℝ)
    let α : ℝ := 3 / 2
    let p : ℝ := 10
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      eMetricMoment ((2 * renyiConj α - 2) * p) μ 0 ≠ ∞ ∧ tsallisDiv α ν μ ≠ ∞ ∧
      (16 * renyiConj α ^ renyiConj α) ^ (1 / p) *
          metricMoment ((2 * renyiConj α - 2) * p) μ 0 *
          (tsallisDiv α ν μ).toReal ^ (1 / (2 * p)) <
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal := by
  let α : ℝ := 3 / 2
  let p : ℝ := 10
  change IsProbabilityMeasure twoPointSymmMeasure ∧
    IsProbabilityMeasure (Measure.dirac (1 : ℝ)) ∧
    eMetricMoment ((2 * renyiConj α - 2) * p) twoPointSymmMeasure 0 ≠ ∞ ∧
    tsallisDiv α (Measure.dirac (1 : ℝ)) twoPointSymmMeasure ≠ ∞ ∧
    (16 * renyiConj α ^ renyiConj α) ^ (1 / p) *
        metricMoment ((2 * renyiConj α - 2) * p) twoPointSymmMeasure 0 *
        (tsallisDiv α (Measure.dirac (1 : ℝ)) twoPointSymmMeasure).toReal ^ (1 / (2 * p)) <
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) twoPointSymmMeasure
        (Measure.dirac (1 : ℝ))).toReal
  have hprob : IsProbabilityMeasure twoPointSymmMeasure := isProbabilityMeasure_twoPointSymm
  have hα : 1 < α := by dsimp only [α]; norm_num
  have hβ_eq : renyiConj α = 3 := by
    rw [renyiConj_def]; dsimp only [α]; norm_num
  have hq_pos : 0 < (2 * renyiConj α - 2) * p := by rw [hβ_eq]; dsimp only [p]; norm_num
  obtain ⟨hmom_eq, hmom_val⟩ := metricMoment_twoPointSymm hq_pos
  have hmom_fin : eMetricMoment ((2 * renyiConj α - 2) * p) twoPointSymmMeasure 0 ≠ ∞ := by
    rw [hmom_eq]; exact ENNReal.one_ne_top
  have hT_eq : tsallisDiv α (Measure.dirac (1 : ℝ)) twoPointSymmMeasure =
      ENNReal.ofReal (2 * (Real.sqrt 2 - 1)) := by
    rw [tsallisDiv_dirac_twoPointSymm hα, Real.sqrt_eq_rpow]
    dsimp only [α]
    norm_num
  have hT_fin : tsallisDiv α (Measure.dirac (1 : ℝ)) twoPointSymmMeasure ≠ ∞ := by
    rw [hT_eq]; exact ENNReal.ofReal_ne_top
  have hT_lt1 : (tsallisDiv α (Measure.dirac (1 : ℝ)) twoPointSymmMeasure).toReal < 1 := by
    rw [hT_eq, ENNReal.toReal_ofReal (by
      have : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      linarith)]
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    linarith
  have hT_pow_le :
      (tsallisDiv α (Measure.dirac (1 : ℝ)) twoPointSymmMeasure).toReal ^ (1 / (2 * p)) ≤ 1 :=
    Real.rpow_le_one ENNReal.toReal_nonneg hT_lt1.le (by dsimp only [p]; positivity)
  have hW_val : (TauCeti.wassersteinEDist (ENNReal.ofReal p) twoPointSymmMeasure
      (Measure.dirac (1 : ℝ))).toReal = (512 : ℝ) ^ (1 / 10 : ℝ) := by
    rw [wassersteinEDist_twoPointSymm_dirac (p := p) (by dsimp only [p]; norm_num)]
    dsimp only [p]; norm_num
  refine ⟨hprob, inferInstance, hmom_fin, hT_fin, ?_⟩
  rw [hmom_val, mul_one]
  have hconst_eq : (16 * renyiConj α ^ renyiConj α) ^ (1 / p) = (432 : ℝ) ^ (1 / 10 : ℝ) := by
    rw [hβ_eq]; dsimp only [p]; norm_num
  calc (16 * renyiConj α ^ renyiConj α) ^ (1 / p) *
        (tsallisDiv α (Measure.dirac (1 : ℝ)) twoPointSymmMeasure).toReal ^ (1 / (2 * p))
      ≤ (16 * renyiConj α ^ renyiConj α) ^ (1 / p) * 1 :=
        mul_le_mul_of_nonneg_left hT_pow_le (by positivity)
    _ = (432 : ℝ) ^ (1 / 10 : ℝ) := by rw [mul_one, hconst_eq]
    _ < (512 : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    _ = (TauCeti.wassersteinEDist (ENNReal.ofReal p) twoPointSymmMeasure
          (Measure.dirac (1 : ℝ))).toReal := hW_val.symm

end Corollary32Counterexamples

/-! ### Continuous atomless intended-domain non-vacuity witness -/

section NonVacuityWitness

/-- Joint intended-domain non-vacuity witness on `ℝ`: for the continuous atomless probability
measure $\mu = \mathrm{volume}|_{[0,1]}$ and density $d\nu/d\mu(x) = \frac{1}{2} + x$, we have
$\mu \ne \nu$, `NullSingletonClass μ`, `NullSingletonClass ν`, strictly positive finite divergences
$T_\alpha(\nu \Vert \mu) \in (0, \infty)$ for all $\alpha > 1$, strictly positive finite moments
$M_q(\mu, 0) \in (0, \infty)$ for all $q > 0$, strictly positive finite Wasserstein distances
$W_p(\mu, \nu) \in (0, \infty)$ and weighted variation distances for all $p \ge 1$, and all main
weighted CKP, Lorentz-tail, and Wasserstein–Rényi inequalities hold simultaneously. -/
theorem joint_nonvacuity_witness_CKP_transport :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let f : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun x ↦ 1 / 2 + x)
    let ν : Measure ℝ := μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
    let u : ℝ → ℝ := fun x ↦ x - 1 / 2
    IsProbabilityMeasure μ ∧ ∃ (_ : IsProbabilityMeasure ν),
      NullSingletonClass μ ∧ NullSingletonClass ν ∧ μ ≠ ν ∧
      (∀ α : ℝ, 1 < α → 0 < tsallisDiv α ν μ ∧ tsallisDiv α ν μ ≠ ∞) ∧
      (∀ q : ℝ, 0 < q → 0 < eMetricMoment q μ 0 ∧ eMetricMoment q μ 0 ≠ ∞) ∧
      (∀ p : ℝ, 1 ≤ p →
        0 < TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ∧
          TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≠ ∞ ∧
          0 < fVariationDist (fun x ↦ dist x 0 ^ p) ν μ) ∧
      fVariationDist (fun x ↦ dist x 0 ^ (2 : ℝ)) ν μ ≤
        (16 / 3 : ℝ) *
          (eLpNorm (fun x ↦ dist x 0 ^ (2 : ℝ)) (ENNReal.ofReal (renyiConj (3 / 2))) μ).toReal *
          max (Real.sqrt (tsallisDiv (3 / 2) ν μ).toReal)
            ((tsallisDiv (3 / 2) ν μ).toReal ^ (1 / (3 / 2 : ℝ))) ∧
      fVariationDist (fun x ↦ dist x 0 ^ (2 : ℝ)) ν μ ≤
        (3 : ℝ) ^ (2 : ℝ) *
          (eLpNorm (fun x ↦ dist x 0 ^ (2 : ℝ)) (ENNReal.ofReal (renyiConj 2)) μ).toReal *
          (tsallisDiv 2 ν μ).toReal ^ (1 / (2 : ℝ)) ∧
      fVariationDist (fun x ↦ dist x 0 ^ (2 : ℝ)) ν μ ≤
        ckpLpConst (3 / 2) *
          (eLpNorm (fun x ↦ dist x 0 ^ (2 : ℝ))
            (ENNReal.ofReal (2 * renyiConjStar (3 / 2) - 2)) μ).toReal *
          Real.sqrt (tsallisDiv (3 / 2) ν μ).toReal ∧
      ({K : ℝ | IsRenyiLinearConst (3 / 2) μ u K}.Nonempty ∧
        (1 / 4 : ℝ) * renyiConj (3 / 2) ^ (-renyiConj (3 / 2)) *
            lorentzTail (renyiConj (3 / 2)) μ u ≤
          sInf {K : ℝ | IsRenyiLinearConst (3 / 2) μ u K} ∧
        sInf {K : ℝ | IsRenyiLinearConst (3 / 2) μ u K} ≤
          2 * renyiConj (3 / 2) ^ renyiConj (3 / 2) * lorentzTail (renyiConj (3 / 2)) μ u) ∧
      (TauCeti.wassersteinEDist (ENNReal.ofReal 2) μ ν).toReal ≤
        (16 / 3 : ℝ) * metricMoment (renyiConj (3 / 2) * 2) μ 0 *
          max ((tsallisDiv (3 / 2) ν μ).toReal ^ (1 / (2 * 2 : ℝ)))
            ((tsallisDiv (3 / 2) ν μ).toReal ^ (1 / ((3 / 2 : ℝ) * 2))) ∧
      (TauCeti.wassersteinEDist (ENNReal.ofReal 2) μ ν).toReal ≤
        transportCkpLpConst (3 / 2) 2 *
          metricMoment ((2 * renyiConjStar (3 / 2) - 2) * 2) μ 0 *
          (tsallisDiv (3 / 2) ν μ).toReal ^ (1 / (2 * 2 : ℝ)) ∧
      (∃ K : ℝ, IsW1TsallisBound (3 / 2) μ K) := by
  intro μ f ν u
  have hIcc : MeasurableSet (Set.Icc (0 : ℝ) 1) := measurableSet_Icc
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hμ_noAtoms : NullSingletonClass μ :=
    ⟨fun x ↦ by
      rw [Measure.restrict_apply (measurableSet_singleton x)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton x)⟩
  have hν_noAtoms : NullSingletonClass ν :=
    ⟨fun x ↦ withDensity_absolutelyContinuous μ _ (hμ_noAtoms.measure_singleton x)⟩
  have hf_meas : Measurable f := (measurable_const.add measurable_id).indicator hIcc
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x ↦ by
    dsimp only [f]
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]; linarith [hx.1]
    · rw [Set.indicator_of_notMem hx]
  have hf_bdd : ∀ x : ℝ, |f x| ≤ 3 / 2 := fun x ↦ by
    rw [abs_of_nonneg (hf_nn x)]
    dsimp only [f]
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]; linarith [hx.2]
    · rw [Set.indicator_of_notMem hx]; norm_num
  have hf_int : Integrable f μ := Integrable.of_bound hf_meas.aestronglyMeasurable (3 / 2)
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bdd x)
  have hid_iv : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  have hid_val : ∫ x in (0 : ℝ)..1, x = 1 / 2 := by
    have hp := integral_pow (a := (0 : ℝ)) (b := 1) 1
    simp only [pow_one] at hp
    linarith
  have hf_mean : ∫ x, f x ∂μ = 1 := by
    have h1 : ∫ x, f x ∂μ = ∫ x in Set.Icc (0 : ℝ) 1, (1 / 2 + x) := by
      dsimp only [μ, f]
      exact setIntegral_congr_fun hIcc fun x hx ↦ Set.indicator_of_mem hx _
    rw [h1, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
      zero_le_one, intervalIntegral.integral_add intervalIntegrable_const hid_iv,
      intervalIntegral.integral_const, hid_val]
    norm_num
  have hf_prob : IsProbDensity μ f :=
    isProbDensity_iff.mpr ⟨hf_meas.aemeasurable, .of_forall hf_nn, hf_int, hf_mean⟩
  have hν_prob : IsProbabilityMeasure ν := hf_prob.isProbabilityMeasure_withDensity
  have hνμ : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have hid_mean_μ : ∫ x, x ∂μ = 1 / 2 := by
    change ∫ x in Set.Icc (0 : ℝ) 1, x = 1 / 2
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
      zero_le_one, hid_val]
  have hid_mean_ν : ∫ x, x ∂ν = 7 / 12 := by
    have hwd : ∫ x, x ∂ν = ∫ x, f x * x ∂μ := by
      dsimp only [ν]
      rw [integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (.of_forall fun x ↦ by
        simp only [ENNReal.toReal_ofReal (hf_nn x), smul_eq_mul])
    have hIcc_eq : ∫ x, f x * x ∂μ = ∫ x in Set.Icc (0 : ℝ) 1, (1 / 2 * x + x ^ 2) := by
      dsimp only [μ, f]
      refine setIntegral_congr_fun hIcc fun x hx ↦ ?_
      rw [Set.indicator_of_mem hx]; ring
    rw [hwd, hIcc_eq, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_add (hid_iv.const_mul _)
        (intervalIntegral.intervalIntegrable_pow (n := 2)),
      intervalIntegral.integral_const_mul, hid_val, integral_pow]
    norm_num
  have hμ_ne_ν : μ ≠ ν := fun h ↦ by
    have h1 := congrArg (fun m : Measure ℝ ↦ ∫ x, x ∂m) h
    linarith
  have hT_all : ∀ α : ℝ, 1 < α → 0 < tsallisDiv α ν μ ∧ tsallisDiv α ν μ ≠ ∞ := fun α hα ↦ by
    have hfin : tsallisDiv α ν μ ≠ ∞ := by
      have hf_lp : MemLp f (ENNReal.ofReal α) μ :=
        MemLp.of_bound hf_meas.aestronglyMeasurable (3 / 2)
          (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bdd x)
      have heq := tsallisDiv_withDensity_of_memLp hα hf_prob hf_lp
      change tsallisDiv α ν μ = _ at heq
      rw [heq]
      exact ENNReal.ofReal_ne_top
    have hpos : 0 < tsallisDiv α ν μ := by
      refine pos_iff_ne_zero.mpr fun h0 ↦ hμ_ne_ν ?_
      exact ((tsallisDiv_eq_zero_iff hα).mp h0).symm
    exact ⟨hpos, hfin⟩
  have hM_all : ∀ q : ℝ, 0 < q → 0 < eMetricMoment q μ 0 ∧ eMetricMoment q μ 0 ≠ ∞ :=
    fun q hq ↦ by
      have hfin : eMetricMoment q μ 0 ≠ ∞ := by
        have hmem : MemLp (fun x : ℝ ↦ dist x 0) (ENNReal.ofReal q) μ := by
          refine MemLp.of_bound (continuous_id.dist continuous_const).aestronglyMeasurable 1 ?_
          rw [ae_restrict_iff' hIcc]
          exact .of_forall fun x hx ↦ by
            rw [Real.norm_of_nonneg dist_nonneg, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
            exact hx.2
        rw [eMetricMoment_def]
        exact hmem.eLpNorm_ne_top
      have hpos : 0 < eMetricMoment q μ 0 := by
        refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
        have hl0 : ∫⁻ x, edist x (0 : ℝ) ^ q ∂μ = 0 := by
          rw [← eMetricMoment_rpow_eq_lintegral hq, h0, ENNReal.zero_rpow_of_pos hq]
        have hed0_meas : Measurable (fun x : ℝ ↦ edist x (0 : ℝ)) :=
          (continuous_id.edist continuous_const).measurable
        have hae : (fun x : ℝ ↦ edist x (0 : ℝ) ^ q) =ᵐ[μ] 0 :=
          (lintegral_eq_zero_iff (hed0_meas.pow_const q)).mp hl0
        have hae_id : (fun x : ℝ ↦ x) =ᵐ[μ] 0 := hae.mono fun x hx ↦ by
          simp only [Pi.zero_apply] at hx ⊢
          rcases (ENNReal.rpow_eq_zero_iff).mp hx with ⟨hed, _⟩ | ⟨_, hneg⟩
          · exact edist_eq_zero.mp hed
          · linarith
        have hz : ∫ x, x ∂μ = 0 := by rw [integral_congr_ae hae_id, Pi.zero_def, integral_zero]
        linarith
      exact ⟨hpos, hfin⟩
  refine ⟨hμ_prob, hν_prob, ?_⟩
  have hW_all : ∀ p : ℝ, 1 ≤ p →
      0 < TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ∧
        TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≠ ∞ ∧
        0 < fVariationDist (fun x ↦ dist x 0 ^ p) ν μ := fun p hp ↦ by
    have hp0 : 0 < p := zero_lt_one.trans_le hp
    have hw_meas : Measurable (fun x : ℝ ↦ dist x 0 ^ p) :=
      (continuous_id.dist continuous_const).measurable.pow_const p
    have hw_nn : ∀ x : ℝ, 0 ≤ dist x 0 ^ p := fun _ ↦ Real.rpow_nonneg dist_nonneg p
    have hw_lp : MemLp (fun x ↦ dist x 0 ^ p) (ENNReal.ofReal (2 * renyiConjStar 2 - 2)) μ :=
      (memLp_dist_rpow_iff_eMetricMoment_ne_top hp0 (by
        rw [renyiConjStar_of_two_le le_rfl]; norm_num) μ 0).mpr (hM_all _ (by
          rw [renyiConjStar_of_two_le le_rfl]; positivity)).2
    have hfv_fin : efVariationDist (fun x ↦ dist x 0 ^ p) ν μ ≠ ∞ := by
      have hckp := efVariationDist_le_ckpLpConst_mul_sqrt_tsallisDiv one_lt_two hνμ hw_meas hw_nn
      refine (hckp.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        hw_lp.eLpNorm_lt_top) ?_)).ne
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (hT_all 2 one_lt_two).2
    have hW_pos : 0 < TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν :=
      pos_iff_ne_zero.mpr fun h0 ↦ hμ_ne_ν
        ((TauCeti.wassersteinEDist_eq_zero_iff (ENNReal.ofReal_pos.mpr hp0).ne'
          ENNReal.ofReal_ne_top μ ν).mp h0)
    have hW_fin : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≠ ∞ := by
      have hmom_ne : eMetricMoment ((2 * renyiConjStar 2 - 2) * p) μ 0 ≠ ∞ :=
        (hM_all _ (by rw [renyiConjStar_of_two_le le_rfl]; positivity)).2
      have hbd := wassersteinEDist_le_transportCkpLpConst_mul_tsallisDiv one_lt_two hp
        measurable_edist hνμ 0
      refine (hbd.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        hmom_ne.lt_top) ?_)).ne
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (hT_all 2 one_lt_two).2
    have hW_toReal_pos : 0 < (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal :=
      ENNReal.toReal_pos hW_pos.ne' hW_fin
    have hbv := wassersteinDist_rpow_le_fVariationDist hp measurable_edist (μ := μ) (ν := ν) 0
      hfv_fin
    have hfv_pos : 0 < fVariationDist (fun x ↦ dist x 0 ^ p) ν μ := by
      have hpow_pos : 0 < (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ^ p :=
        Real.rpow_pos_of_pos hW_toReal_pos p
      have : 0 < 2 ^ (p - 1) * fVariationDist (fun x ↦ dist x 0 ^ p) ν μ :=
        hpow_pos.trans_le hbv
      exact pos_of_mul_pos_right this (by positivity)
    exact ⟨hW_pos, hW_fin, hfv_pos⟩
  have hw2_meas : Measurable (fun x : ℝ ↦ dist x 0 ^ (2 : ℝ)) :=
    (continuous_id.dist continuous_const).measurable.pow_const 2
  have hw2_nn : ∀ x : ℝ, 0 ≤ dist x 0 ^ (2 : ℝ) := fun _ ↦ Real.rpow_nonneg dist_nonneg 2
  have hw2_lp_32 : MemLp (fun x ↦ dist x 0 ^ (2 : ℝ)) (ENNReal.ofReal (renyiConj (3 / 2))) μ :=
    (memLp_dist_rpow_iff_eMetricMoment_ne_top zero_lt_two (renyiConj_pos (by norm_num)) μ 0).mpr
      (hM_all _ (mul_pos (renyiConj_pos (by norm_num)) zero_lt_two)).2
  have hw2_lp_2 : MemLp (fun x ↦ dist x 0 ^ (2 : ℝ)) (ENNReal.ofReal (renyiConj 2)) μ :=
    (memLp_dist_rpow_iff_eMetricMoment_ne_top zero_lt_two (renyiConj_pos one_lt_two) μ 0).mpr
      (hM_all _ (mul_pos (renyiConj_pos one_lt_two) zero_lt_two)).2
  have hw2_lp_star : MemLp (fun x ↦ dist x 0 ^ (2 : ℝ))
      (ENNReal.ofReal (2 * renyiConjStar (3 / 2) - 2)) μ :=
    (memLp_dist_rpow_iff_eMetricMoment_ne_top zero_lt_two
      (by linarith [two_le_renyiConjStar (by norm_num : (1 : ℝ) < 3 / 2)]) μ 0).mpr
      (hM_all _ (mul_pos (by linarith [two_le_renyiConjStar (by norm_num : (1 : ℝ) < 3 / 2)])
        zero_lt_two)).2
  have hid_int_μ : Integrable (fun x : ℝ ↦ x) μ :=
    Integrable.of_bound continuous_id.aestronglyMeasurable 1 (by
      rw [ae_restrict_iff' hIcc]
      exact .of_forall fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
  have hu_int : Integrable u μ := hid_int_μ.sub (integrable_const _)
  have hu_mean : ∫ x, u x ∂μ = 0 := by
    rw [show u = fun x ↦ x - 1 / 2 from rfl, integral_sub hid_int_μ (integrable_const _),
      hid_mean_μ, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hu_tail_fin : eLorentzTail (renyiConj (3 / 2)) μ u ≠ ∞ := by
    have hu_lp : MemLp u (ENNReal.ofReal (2 * renyiConj (3 / 2) - 2)) μ := by
      refine MemLp.of_bound (continuous_id.sub continuous_const).aestronglyMeasurable (1 / 2) ?_
      rw [ae_restrict_iff' hIcc]
      exact .of_forall fun x hx ↦ by
        rw [Real.norm_eq_abs]; dsimp only [u]; rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    exact ((eLorentzTail_le_eLpNorm ((two_le_renyiConj_iff (by norm_num)).mpr (by norm_num))
      hu_int.aemeasurable).trans_lt hu_lp.eLpNorm_lt_top).ne
  have hthm23 := sInf_isRenyiLinearConst_bounds_of_le_two (by norm_num : (1 : ℝ) < 3 / 2)
    (by norm_num) hu_int hu_mean hu_tail_fin
  have hthm21_a := fVariationDist_le_tsallisDiv_of_le_two (by norm_num : (1 : ℝ) < 3 / 2)
    (by norm_num) hw2_meas hw2_nn hw2_lp_32 (hT_all (3 / 2) (by norm_num)).2
  have hthm21_b := fVariationDist_le_tsallisDiv_of_two_le (le_rfl : (2 : ℝ) ≤ 2)
    hw2_meas hw2_nn hw2_lp_2 (hT_all 2 one_lt_two).2
  have hthm22 := fVariationDist_le_ckpLpConst_mul_sqrt_tsallisDiv (by norm_num : (1 : ℝ) < 3 / 2)
    hw2_meas hw2_nn hw2_lp_star (hT_all (3 / 2) (by norm_num)).2
  have hcor31 := toReal_wassersteinEDist_le_tsallisDiv_of_le_two (by norm_num : (1 : ℝ) < 3 / 2)
    (by norm_num) one_le_two measurable_edist 0
    (hM_all _ (mul_pos (renyiConj_pos (by norm_num)) zero_lt_two)).2
    (hT_all (3 / 2) (by norm_num)).2
  have hcor32 := toReal_wassersteinEDist_le_transportCkpLpConst_mul_tsallisDiv
    (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num : (1 : ℝ) ≤ 2) measurable_edist 0
    (hM_all _ (mul_pos (by linarith [two_le_renyiConjStar (by norm_num : (1 : ℝ) < 3 / 2)])
      zero_lt_two)).2
    (hT_all (3 / 2) (by norm_num)).2
  have hw1 := exists_isW1TsallisBound_of_eMetricMoment_ne_top (by norm_num : (1 : ℝ) < 3 / 2) 0
    (hM_all _ (by linarith [two_le_renyiConjStar (by norm_num : (1 : ℝ) < 3 / 2)])).2
  exact ⟨hμ_noAtoms, hν_noAtoms, hμ_ne_ν, hT_all, hM_all, hW_all,
    hthm21_a, hthm21_b, hthm22, ⟨hthm23.1, hthm23.2.2.1, hthm23.2.2.2⟩, hcor31, hcor32, hw1⟩

end NonVacuityWitness

end Papers.arxiv_2510_26002
