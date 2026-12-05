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
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Gapped Distribution Family, Quantile Jump, and Upper-Layer Variance Formulas

Parametric gapped transformation $g_a : \mathbb{R} \to \mathbb{R}$ pushing the uniform measure on
$[0, 2]$ forward to a cumulative distribution function $H_a$ with flat plateau $[1 - a, 1 + a]$,
explicit piecewise cumulative distribution and quantile formulas, median quantile discontinuity for
$a \in (0, 1]$, moment-class membership, population upper-layer quantile integrals, and exact
variance formulas (quantile positive-part, excess observable, and covariance double-integral forms)
together with the Appendix A.6.3 indicator-shift counterexample.

## Main declarations

* `Papers.«arxiv-2501.17722».gappedTransform`, `Papers.«arxiv-2501.17722».gappedCdf`,
  `Papers.«arxiv-2501.17722».isCdf_gappedCdf`, `Papers.«arxiv-2501.17722».gappedCdf_eq`:
  gapped transformation, induced cumulative distribution function, and piecewise closed form.
* `Papers.«arxiv-2501.17722».genInvCdf_gappedCdf_of_mem_Ioc`,
  `Papers.«arxiv-2501.17722».genInvCdf_gappedCdf_half`,
  `Papers.«arxiv-2501.17722».genInvCdf_gappedCdf_of_mem_Ioo_upper`,
  `Papers.«arxiv-2501.17722».genInvCdf_gappedCdf_of_mem_Icc`,
  `Papers.«arxiv-2501.17722».not_continuousAt_genInvCdf_gappedCdf_half`: quantile formulas and
  discontinuity at $p = 1/2$ for $a \in (0, 1]$.
* `Papers.«arxiv-2501.17722».isMomentCdf_gappedCdf`,
  `Papers.«arxiv-2501.17722».upperLayerInt_gappedCdf_half`,
  `Papers.«arxiv-2501.17722».upperLayerInt_gappedCdf_half_half`: moment-class membership and
  population upper-layer quantile integral $(3 + a) / 4$ (specializing to $7 / 8$ at $a = 1 / 2$).
* `Papers.«arxiv-2501.17722».max_genInvCdf_gappedCdf_sub_eq_indicator`,
  `Papers.«arxiv-2501.17722».gapped_eq_variance_spec1_counterexample`,
  `Papers.«arxiv-2501.17722».variance_max_genInvCdf_gappedCdf_half`,
  `Papers.«arxiv-2501.17722».variance_upperExcessRV_gappedCdf_half`,
  `Papers.«arxiv-2501.17722».double_integral_gappedCdf_cov_eq_variance`: corrected positive-part
  indicator identity, statement-discrepancy counterexample for `\eqref{eq-variance-spec1}`, and
  exact variance formula $(29 a^2 + 14 a + 5) / 48$ with specializations at $a = 0, 1/2, 1$.

## Source correspondence

Formalizes Nadezhda Gribkova, Mengqi Wang, and Ričardas Zitikis, *Fundamentals of non-parametric
statistical inference for integrated quantiles*, `arXiv:2501.17722v3`
(`IntegratedQ-21.tex`):
* `\label{simul-a}`, `\eqref{p05}`, `\eqref{h-fail-2var}`, `\eqref{eq-variance}`:
  `gappedTransform`, `gappedTransform_zero`, `gappedTransform_one`, `gappedTransform_apply_zero`,
  `gappedTransform_apply_one`, `tendsto_gappedTransform_nhdsGT_one`, `gappedTransform_apply_two`,
  `gappedTransform_mem_Icc`, `gappedTransform_notMem_Ioc`, `gappedCdf`, `gappedCdf_eq`,
  `gappedCdf_of_mem_gap`, `strictMonoOn_gappedCdf_left`, `strictMonoOn_gappedCdf_right`,
  `genInvCdf_gappedCdf_of_mem_Ioc`, `genInvCdf_gappedCdf_half`,
  `genInvCdf_gappedCdf_of_mem_Ioo_upper`, `not_continuousAt_genInvCdf_gappedCdf_half`,
  `upperLayerInt_gappedCdf_half`, `upperLayerInt_gappedCdf_half_half`,
  `double_integral_gappedCdf_cov_eq_variance`.
* Section 4 Note (`\eqref{eq-variance-spec0}`, `\eqref{eq-variance-spec}`) and Appendix A.6.3
  (`\label{proof-eq-variance-spec}`, `\eqref{eq-variance-spec1}`):
  `max_genInvCdf_gappedCdf_sub_eq_indicator`, `gapped_eq_variance_spec1_counterexample`,
  `variance_max_genInvCdf_gappedCdf_half`, `variance_upperExcessRV_gappedCdf_half`,
  `variance_max_genInvCdf_gappedCdf_zero_half`, `variance_max_genInvCdf_gappedCdf_half_half`,
  `variance_max_genInvCdf_gappedCdf_one_half`.
-/

public section

namespace Papers.arxiv_2501_17722

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

private lemma ioo_ae_eq_union_gap {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    Set.Ioo a c =ᵐ[volume] Set.Ioo a b ∪ Set.Ioo b c := by
  rw [(Set.Ioc_union_Ioo_eq_Ioo hab.le hbc).symm]
  exact (Ioo_ae_eq_Ioc.symm).union .rfl

private lemma setIntegral_ioo_split_gap {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hf : IntegrableOn f (Set.Ioo a c)) :
    ∫ u in Set.Ioo a c, f u = (∫ u in Set.Ioo a b, f u) + ∫ u in Set.Ioo b c, f u :=
  (setIntegral_congr_set (ioo_ae_eq_union_gap hab hbc)).trans <|
    setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1) measurableSet_Ioo
      (hf.mono_set (Set.Ioo_subset_Ioo le_rfl hbc.le))
      (hf.mono_set (Set.Ioo_subset_Ioo hab.le le_rfl))

/-! ### Gapped transformation and structural properties -/

section GappedTransform

/-- Parametric gapped map $g_a(v) = (1 - a)v\,\mathbf{1}_{(-\infty, 1]}(v) +
(2a + (1 - a)v)\,\mathbf{1}_{(1, \infty)}(v)$ opening a gap of radius $a$ around $1$. -/
noncomputable def gappedTransform (a v : ℝ) : ℝ :=
  if v ≤ 1 then (1 - a) * v else 2 * a + (1 - a) * v

theorem gappedTransform_def (a : ℝ) :
    gappedTransform a = fun v ↦ if v ≤ 1 then (1 - a) * v else 2 * a + (1 - a) * v := (rfl)

@[simp, grind =]
theorem gappedTransform_apply (a v : ℝ) :
    gappedTransform a v = if v ≤ 1 then (1 - a) * v else 2 * a + (1 - a) * v := (rfl)

/-- Borel measurability of `gappedTransform a`. -/
@[fun_prop]
theorem measurable_gappedTransform (a : ℝ) : Measurable (gappedTransform a) := by
  rw [gappedTransform_def]
  exact Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

/-- At gap radius `a = 0`, `gappedTransform 0` is the identity map on `ℝ`. -/
theorem gappedTransform_zero (v : ℝ) : gappedTransform 0 v = v := by
  rw [gappedTransform_apply]; split_ifs <;> ring

/-- At gap radius `a = 1`, `gappedTransform 1` collapses `(-∞, 1]` to `0` and `(1, ∞)` to `2`. -/
theorem gappedTransform_one (v : ℝ) : gappedTransform 1 v = if v ≤ 1 then 0 else 2 := by
  rw [gappedTransform_apply]; split_ifs <;> ring

/-- At `v = 0`, `gappedTransform a 0 = 0`. -/
theorem gappedTransform_apply_zero (a : ℝ) : gappedTransform a 0 = 0 := by
  rw [gappedTransform_apply, ite_eq_left zero_le_one, mul_zero]

/-- At `v = 1`, `gappedTransform a 1 = 1 - a`. -/
theorem gappedTransform_apply_one (a : ℝ) : gappedTransform a 1 = 1 - a := by
  rw [gappedTransform_apply, ite_eq_left le_rfl, mul_one]

/-- Right-hand limit `gappedTransform a v → 1 + a` as `v → 1⁺`. -/
theorem tendsto_gappedTransform_nhdsGT_one (a : ℝ) :
    Tendsto (gappedTransform a) (𝓝[>] 1) (𝓝 (1 + a)) := by
  have hlim : Tendsto (fun v : ℝ ↦ 2 * a + (1 - a) * v) (𝓝[>] 1) (𝓝 (1 + a)) := by
    have hc : ContinuousAt (fun v : ℝ ↦ 2 * a + (1 - a) * v) 1 := by fun_prop
    have h0 : Tendsto (fun v : ℝ ↦ 2 * a + (1 - a) * v) (𝓝[>] 1) (𝓝 (2 * a + (1 - a) * 1)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    rwa [show 2 * a + (1 - a) * (1 : ℝ) = 1 + a by ring] at h0
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v (hv : 1 < v)
  rw [gappedTransform_apply, ite_eq_right (not_le.mpr hv)]

/-- At `v = 2`, `gappedTransform a 2 = 2`. -/
theorem gappedTransform_apply_two (a : ℝ) : gappedTransform a 2 = 2 := by
  rw [gappedTransform_apply, ite_eq_right (by norm_num)]; ring

/-- Monotonicity of `gappedTransform a` on `ℝ` for `a ∈ Set.Icc 0 1`. -/
theorem monotone_gappedTransform {a : ℝ} (ha : a ∈ Set.Icc 0 1) :
    Monotone (gappedTransform a) := by
  intro x y hxy
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha.2
  simp only [gappedTransform_apply]
  split_ifs with hx hy hy
  · exact mul_le_mul_of_nonneg_left hxy h1a
  · push Not at hy
    nlinarith [ha.1, mul_le_mul_of_nonneg_left hx h1a, mul_le_mul_of_nonneg_left hy.le h1a]
  · linarith
  · linarith [mul_le_mul_of_nonneg_left hxy h1a]

/-- For `a ∈ Set.Icc 0 1` and `v ∈ Set.Icc 0 2`, `gappedTransform a v ∈ Set.Icc 0 2`. -/
theorem gappedTransform_mem_Icc {a v : ℝ} (ha : a ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 2) :
    gappedTransform a v ∈ Set.Icc 0 2 := by
  refine ⟨?_, ?_⟩
  · simpa only [gappedTransform_apply_zero] using monotone_gappedTransform ha hv.1
  · simpa only [gappedTransform_apply_two] using monotone_gappedTransform ha hv.2

/-- For `a ∈ Set.Ico 0 1` and every `v : ℝ`, `gappedTransform a v` avoids the half-open gap
`Set.Ioc (1 - a) (1 + a)`. -/
theorem gappedTransform_notMem_Ioc {a : ℝ} (ha : a ∈ Set.Ico 0 1) (v : ℝ) :
    gappedTransform a v ∉ Set.Ioc (1 - a) (1 + a) := by
  rw [gappedTransform_apply]
  have h1a : 0 < 1 - a := sub_pos.mpr ha.2
  split_ifs with hv <;> intro hmem
  · linarith [hmem.1, mul_le_mul_of_nonneg_left hv h1a.le]
  · push Not at hv
    linarith [hmem.2, mul_lt_mul_of_pos_left hv h1a]

/-- For `a ∈ Set.Icc 0 1` and every `v : ℝ`, `gappedTransform a v` avoids the open gap
`Set.Ioo (1 - a) (1 + a)`. -/
theorem gappedTransform_notMem_Ioo {a : ℝ} (ha : a ∈ Set.Icc 0 1) (v : ℝ) :
    gappedTransform a v ∉ Set.Ioo (1 - a) (1 + a) := by
  rw [gappedTransform_apply]
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha.2
  split_ifs with hv <;> intro hmem
  · linarith [hmem.1, mul_le_mul_of_nonneg_left hv h1a]
  · push Not at hv
    linarith [hmem.2, mul_le_mul_of_nonneg_left hv.le h1a]

end GappedTransform

/-! ### Gapped cumulative distribution function, quantile jump, and moments -/

section GappedCdfAndQuantile

/-- Cumulative distribution function $H_a$ of `(uniformMeasure 0 2).map (gappedTransform a)`. -/
noncomputable def gappedCdf (a : ℝ) : ℝ → ℝ :=
  cdf ((TauCeti.Probability.uniformMeasure 0 2).map (gappedTransform a))

theorem gappedCdf_def (a : ℝ) :
    gappedCdf a = cdf ((TauCeti.Probability.uniformMeasure 0 2).map (gappedTransform a)) := (rfl)

@[simp, grind =]
theorem gappedCdf_apply (a z : ℝ) :
    gappedCdf a z = cdf ((TauCeti.Probability.uniformMeasure 0 2).map (gappedTransform a)) z :=
  (rfl)

/-- For every `a : ℝ`, `gappedCdf a` is a cumulative distribution function. -/
theorem isCdf_gappedCdf (a : ℝ) : IsCdf (gappedCdf a) := isCdf_cdf _

/-- Pushforward of `uniformMeasure 0 2` under `gappedTransform a` is a probability measure. -/
theorem isProbabilityMeasure_map_gappedTransform (a : ℝ) :
    IsProbabilityMeasure ((TauCeti.Probability.uniformMeasure 0 2).map (gappedTransform a)) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 2) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  exact (Measure.isProbabilityMeasure_map_iff (measurable_gappedTransform a).aemeasurable).mpr
    inferInstance

/-- Explicit piecewise formula for `gappedCdf a z` across all `a ∈ Set.Icc 0 1` and `z : ℝ`. -/
theorem gappedCdf_eq {a : ℝ} (ha : a ∈ Set.Icc 0 1) (z : ℝ) :
    gappedCdf a z =
      if z < 0 then 0
      else if 2 ≤ z then 1
      else if z < 1 - a then z / (2 * (1 - a))
      else if z ≤ 1 + a then 1 / 2
      else (z - 2 * a) / (2 * (1 - a)) := by
  have : IsProbabilityMeasure ((TauCeti.Probability.uniformMeasure 0 2).map (gappedTransform a)) :=
    isProbabilityMeasure_map_gappedTransform a
  rw [gappedCdf_apply, cdf_eq_real, Measure.real_def,
    Measure.map_apply (measurable_gappedTransform a) measurableSet_Iic,
    TauCeti.Probability.uniformMeasure_apply, show (2 : ℝ) - 0 = 2 by ring]
  split_ifs with hz0 hz2 hza1 hza2
  · have hempty : gappedTransform a ⁻¹' Set.Iic z ∩ Set.Ioc 0 2 = ∅ := by
      ext v; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hle hv1 hv2
      have h0 := (gappedTransform_mem_Icc ha ⟨hv1.le, hv2⟩).1
      linarith
    rw [hempty, measure_empty, mul_zero, ENNReal.toReal_zero]
  · have hfull : gappedTransform a ⁻¹' Set.Iic z ∩ Set.Ioc 0 2 = Set.Ioc 0 2 := by
      ext v; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc,
        and_iff_right_iff_imp]
      rintro ⟨hv1, hv2⟩
      exact (gappedTransform_mem_Icc ha ⟨hv1.le, hv2⟩).2.trans hz2
    rw [hfull, Real.volume_Ioc, sub_zero, ENNReal.inv_mul_cancel (by simp) ENNReal.ofReal_ne_top,
      ENNReal.toReal_one]
  · push Not at hz0 hz2
    have h1a : 0 < 1 - a := by linarith
    have hinter : gappedTransform a ⁻¹' Set.Iic z ∩ Set.Ioc 0 2 = Set.Ioc 0 (z / (1 - a)) := by
      ext v; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc,
        gappedTransform_apply]
      constructor
      · rintro ⟨hg, hv0, _⟩
        split_ifs at hg with hv1
        · exact ⟨hv0, (le_div_iff₀' h1a).mpr hg⟩
        · push Not at hv1
          linarith [mul_lt_mul_of_pos_left hv1 h1a, ha.1]
      · rintro ⟨hv0, hvz⟩
        have hv1 : v ≤ 1 := hvz.trans ((div_le_one h1a).mpr hza1.le)
        exact ⟨by rw [ite_eq_left hv1]; exact (le_div_iff₀' h1a).mp hvz,
          hv0, hv1.trans (by norm_num)⟩
    rw [hinter, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by positivity)]
    field_simp [h1a.ne']
  · push Not at hz0 hz2 hza1
    have hinter : gappedTransform a ⁻¹' Set.Iic z ∩ Set.Ioc 0 2 = Set.Ioc 0 1 := by
      ext v; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc,
        gappedTransform_apply]
      constructor
      · rintro ⟨hg, hv0, _⟩
        refine ⟨hv0, ?_⟩
        by_contra! hv1
        rw [ite_eq_right (not_le.mpr hv1)] at hg
        rcases eq_or_lt_of_le ha.2 with rfl | ha1
        · linarith
        · linarith [mul_lt_mul_of_pos_left hv1 (sub_pos.mpr ha1)]
      · rintro ⟨hv0, hv1⟩
        refine ⟨by rw [ite_eq_left hv1]; nlinarith [sub_nonneg.mpr ha.2],
          hv0, hv1.trans (by norm_num)⟩
    rw [hinter, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one,
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  · push Not at hz0 hz2 hza1 hza2
    have h1a : 0 < 1 - a := by linarith
    have hinter :
        gappedTransform a ⁻¹' Set.Iic z ∩ Set.Ioc 0 2 = Set.Ioc 0 ((z - 2 * a) / (1 - a)) := by
      ext v; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc,
        gappedTransform_apply]
      constructor
      · rintro ⟨hg, hv0, _⟩
        refine ⟨hv0, ?_⟩
        split_ifs at hg with hv1
        · exact hv1.trans ((one_le_div h1a).mpr (by linarith))
        · exact (le_div_iff₀' h1a).mpr (by linarith)
      · rintro ⟨hv0, hvz⟩
        have hv2 : v ≤ 2 := hvz.trans ((div_le_iff₀ h1a).mpr (by linarith))
        refine ⟨?_, hv0, hv2⟩
        split_ifs with hv1
        · nlinarith [h1a.le]
        · linarith [(le_div_iff₀' h1a).mp hvz]
    have hnn : 0 ≤ (z - 2 * a) / (1 - a) := div_nonneg (by linarith) h1a.le
    rw [hinter, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by positivity)]
    field_simp [h1a.ne']

/-- `gappedCdf a z = 0` for `z < 0` and `a ∈ Set.Icc 0 1`. -/
theorem gappedCdf_of_lt_zero {a z : ℝ} (ha : a ∈ Set.Icc 0 1) (hz : z < 0) :
    gappedCdf a z = 0 := by
  rw [gappedCdf_eq ha z, ite_eq_left hz]

/-- `gappedCdf a z = 0` for `z ≤ 0` when `a ∈ Set.Ico 0 1`. -/
theorem gappedCdf_of_nonpos {a z : ℝ} (ha : a ∈ Set.Ico 0 1) (hz : z ≤ 0) :
    gappedCdf a z = 0 := by
  rw [gappedCdf_eq ⟨ha.1, ha.2.le⟩ z]
  rcases lt_or_eq_of_le hz with hlt | rfl
  · rw [ite_eq_left hlt]
  · rw [ite_eq_right (lt_irrefl 0), ite_eq_right (by norm_num),
      ite_eq_left (sub_pos.mpr ha.2), zero_div]

/-- Lower linear branch `gappedCdf a z = z / (2 * (1 - a))` on `Set.Icc 0 (1 - a)` for
`a ∈ Set.Ico 0 1`. -/
theorem gappedCdf_of_mem_Icc_left {a z : ℝ} (ha : a ∈ Set.Ico 0 1) (hz : z ∈ Set.Icc 0 (1 - a)) :
    gappedCdf a z = z / (2 * (1 - a)) := by
  rw [gappedCdf_eq ⟨ha.1, ha.2.le⟩ z, ite_eq_right (not_lt.mpr hz.1),
    ite_eq_right (by linarith [ha.1, hz.2])]
  rcases lt_or_eq_of_le hz.2 with hlt | rfl
  · rw [ite_eq_left hlt]
  · rw [ite_eq_right (lt_irrefl _), ite_eq_left (by linarith [ha.1])]
    have h1a : 1 - a ≠ 0 := (sub_pos.mpr ha.2).ne'
    field_simp [h1a]

/-- Constant plateau `gappedCdf a z = 1 / 2` across `Set.Icc (1 - a) (1 + a)` for
`a ∈ Set.Ico 0 1`. -/
theorem gappedCdf_of_mem_gap {a z : ℝ} (ha : a ∈ Set.Ico 0 1)
    (hz : z ∈ Set.Icc (1 - a) (1 + a)) :
    gappedCdf a z = 1 / 2 := by
  rw [gappedCdf_eq ⟨ha.1, ha.2.le⟩ z, ite_eq_right (by linarith [ha.2, hz.1]),
    ite_eq_right (by linarith [ha.2, hz.2]), ite_eq_right (not_lt.mpr hz.1), ite_eq_left hz.2]

/-- Upper linear branch `gappedCdf a z = (z - 2 * a) / (2 * (1 - a))` on `Set.Icc (1 + a) 2` for
`a ∈ Set.Ico 0 1`. -/
theorem gappedCdf_of_mem_Icc_right {a z : ℝ} (ha : a ∈ Set.Ico 0 1)
    (hz : z ∈ Set.Icc (1 + a) 2) :
    gappedCdf a z = (z - 2 * a) / (2 * (1 - a)) := by
  have h1a : 1 - a ≠ 0 := (sub_pos.mpr ha.2).ne'
  rw [gappedCdf_eq ⟨ha.1, ha.2.le⟩ z, ite_eq_right (by linarith [ha.1, hz.1])]
  rcases eq_or_lt_of_le hz.2 with rfl | hlt2
  · rw [ite_eq_left le_rfl]; field_simp [h1a]
  · rw [ite_eq_right (not_le.mpr hlt2), ite_eq_right (by linarith [ha.1, hz.1])]
    rcases eq_or_lt_of_le hz.1 with rfl | hlt1
    · rw [ite_eq_left le_rfl]; field_simp [h1a]; ring
    · rw [ite_eq_right (not_le.mpr hlt1)]

/-- `gappedCdf a z = 1` for `2 ≤ z` and `a ∈ Set.Icc 0 1`. -/
theorem gappedCdf_of_two_le {a z : ℝ} (ha : a ∈ Set.Icc 0 1) (hz : 2 ≤ z) :
    gappedCdf a z = 1 := by
  rw [gappedCdf_eq ha z, ite_eq_right (by linarith), ite_eq_left hz]

/-- Strict monotonicity of `gappedCdf a` on the lower support interval `Set.Ioo 0 (1 - a)` when
`a ∈ Set.Ico 0 1`. -/
theorem strictMonoOn_gappedCdf_left {a : ℝ} (ha : a ∈ Set.Ico 0 1) :
    StrictMonoOn (gappedCdf a) (Set.Ioo 0 (1 - a)) := by
  intro x hx y hy hxy
  rw [gappedCdf_of_mem_Icc_left ha ⟨hx.1.le, hx.2.le⟩,
    gappedCdf_of_mem_Icc_left ha ⟨hy.1.le, hy.2.le⟩]
  exact div_lt_div_of_pos_right hxy (by linarith [ha.2])

/-- Strict monotonicity of `gappedCdf a` on the upper support interval `Set.Ioo (1 + a) 2` when
`a ∈ Set.Ico 0 1`. -/
theorem strictMonoOn_gappedCdf_right {a : ℝ} (ha : a ∈ Set.Ico 0 1) :
    StrictMonoOn (gappedCdf a) (Set.Ioo (1 + a) 2) := by
  intro x hx y hy hxy
  rw [gappedCdf_of_mem_Icc_right ha ⟨hx.1.le, hx.2.le⟩,
    gappedCdf_of_mem_Icc_right ha ⟨hy.1.le, hy.2.le⟩]
  exact div_lt_div_of_pos_right (by linarith) (by linarith [ha.2])

/-- Lower quantile branch `genInvCdf (gappedCdf a) u = 2 * (1 - a) * u` for `a ∈ Set.Icc 0 1` and
`u ∈ Set.Ioc 0 (1 / 2)`. -/
theorem genInvCdf_gappedCdf_of_mem_Ioc {a u : ℝ} (ha : a ∈ Set.Icc 0 1)
    (hu : u ∈ Set.Ioc 0 (1 / 2)) :
    genInvCdf (gappedCdf a) u = 2 * (1 - a) * u := by
  have hu1 : u < 1 := hu.2.trans_lt (by norm_num)
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha.2
  refine eq_of_forall_ge_iff fun z ↦ ?_
  rw [(isCdf_gappedCdf a).genInvCdf_le_iff hu.1 hu1, gappedCdf_eq ha z]
  split_ifs with hz0 hz2 hza1 hza2
  · exact ⟨fun h ↦ absurd h (not_le.mpr hu.1),
      fun h ↦ absurd (h.trans_lt hz0) (not_lt.mpr (mul_nonneg (by positivity) hu.1.le))⟩
  · exact ⟨fun _ ↦ (by nlinarith [ha.1, ha.2, hu.1, hu.2] : 2 * (1 - a) * u ≤ 2).trans hz2,
      fun _ ↦ hu1.le⟩
  · push Not at hz0
    have hpos : 0 < 2 * (1 - a) := by linarith
    rw [le_div_iff₀' hpos]
  · push Not at hz0 hza1
    exact ⟨fun _ ↦ (by nlinarith [hu.2] : 2 * (1 - a) * u ≤ 1 - a).trans hza1, fun _ ↦ hu.2⟩
  · push Not at hz0 hz2 hza1 hza2
    have hpos : 0 < 2 * (1 - a) := by linarith
    refine ⟨fun _ ↦ by nlinarith [hu.2], fun _ ↦ hu.2.trans ?_⟩
    rw [le_div_iff₀' hpos]; linarith

/-- Median quantile identity `genInvCdf (gappedCdf a) (1 / 2) = 1 - a` for `a ∈ Set.Icc 0 1`. -/
theorem genInvCdf_gappedCdf_half {a : ℝ} (ha : a ∈ Set.Icc 0 1) :
    genInvCdf (gappedCdf a) (1 / 2) = 1 - a := by
  rw [genInvCdf_gappedCdf_of_mem_Ioc ha ⟨by norm_num, le_rfl⟩]; ring

/-- Upper quantile branch `genInvCdf (gappedCdf a) u = 2 * a + 2 * (1 - a) * u` for
`a ∈ Set.Icc 0 1` and `u ∈ Set.Ioo (1 / 2) 1`. -/
theorem genInvCdf_gappedCdf_of_mem_Ioo_upper {a u : ℝ} (ha : a ∈ Set.Icc 0 1)
    (hu : u ∈ Set.Ioo (1 / 2) 1) :
    genInvCdf (gappedCdf a) u = 2 * a + 2 * (1 - a) * u := by
  have hu0 : 0 < u := (by norm_num : (0 : ℝ) < 1 / 2).trans hu.1
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha.2
  refine eq_of_forall_ge_iff fun z ↦ ?_
  rw [(isCdf_gappedCdf a).genInvCdf_le_iff hu0 hu.2, gappedCdf_eq ha z]
  split_ifs with hz0 hz2 hza1 hza2
  · exact ⟨fun h ↦ absurd h (not_le.mpr hu0),
      fun h ↦ absurd (h.trans_lt hz0) (not_lt.mpr (by nlinarith [ha.1, hu0]))⟩
  · exact ⟨fun _ ↦ (by nlinarith [ha.1, ha.2, hu.1, hu.2] : 2 * a + 2 * (1 - a) * u ≤ 2).trans hz2,
      fun _ ↦ hu.2.le⟩
  · push Not at hz0
    have hpos : 0 < 2 * (1 - a) := by linarith
    exact ⟨fun h ↦ absurd ((le_div_iff₀' hpos).mp h) (by nlinarith [hu.1]),
      fun h ↦ absurd (h.trans_lt hza1) (by nlinarith [hu.1, ha.1])⟩
  · push Not at hz2
    refine ⟨fun h ↦ absurd h (not_le.mpr hu.1), fun h ↦ ?_⟩
    rcases eq_or_lt_of_le ha.2 with rfl | ha1
    · linarith
    · nlinarith [hu.1, ha1, hza2]
  · push Not at hz0 hz2 hza1 hza2
    have hpos : 0 < 2 * (1 - a) := by linarith
    rw [le_div_iff₀' hpos]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Upper endpoint quantile identity `genInvCdf (gappedCdf a) 1 = 2` for `a ∈ Set.Icc 0 1`. -/
theorem genInvCdf_gappedCdf_one {a : ℝ} (ha : a ∈ Set.Icc 0 1) :
    genInvCdf (gappedCdf a) 1 = 2 := by
  rw [genInvCdf_apply]
  have hset : {z : ℝ | 1 ≤ gappedCdf a z} = Set.Ici 2 := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_Ici, gappedCdf_eq ha z]
    split_ifs with hz0 hz2 hza1 hza2
    · exact ⟨fun h ↦ absurd h (by norm_num), fun h ↦ absurd (hz0.trans_le' h) (by norm_num)⟩
    · exact ⟨fun _ ↦ hz2, fun _ ↦ le_rfl⟩
    · push Not at hz0 hz2
      have hpos : 0 < 2 * (1 - a) := by linarith
      exact ⟨fun h ↦ absurd ((le_div_iff₀' hpos).mp h) (by linarith [ha.1]),
        fun h ↦ absurd h (not_le.mpr hz2)⟩
    · push Not at hz2
      exact ⟨fun h ↦ absurd h (by norm_num), fun h ↦ absurd h (not_le.mpr hz2)⟩
    · push Not at hz0 hz2 hza1 hza2
      have hpos : 0 < 2 * (1 - a) := by linarith
      exact ⟨fun h ↦ absurd ((le_div_iff₀' hpos).mp h) (by linarith),
        fun h ↦ absurd h (not_le.mpr hz2)⟩
  rw [hset, csInf_Ici]

/-- Unified quantile formula for `gappedCdf a` across all `a ∈ Set.Icc 0 1` and
`u ∈ Set.Icc 0 1`. -/
theorem genInvCdf_gappedCdf_of_mem_Icc {a u : ℝ} (ha : a ∈ Set.Icc 0 1) (hu : u ∈ Set.Icc 0 1) :
    genInvCdf (gappedCdf a) u =
      if u ≤ 1 / 2 then 2 * (1 - a) * u else 2 * a + 2 * (1 - a) * u := by
  split_ifs with hu_half
  · rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · rw [(isCdf_gappedCdf a).genInvCdf_of_nonpos le_rfl, mul_zero]
    · exact genInvCdf_gappedCdf_of_mem_Ioc ha ⟨hu0, hu_half⟩
  · push Not at hu_half
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · rw [genInvCdf_gappedCdf_one ha]; ring
    · exact genInvCdf_gappedCdf_of_mem_Ioo_upper ha ⟨hu_half, hu1⟩

/-- Discontinuity of `genInvCdf (gappedCdf a)` at `p = 1 / 2` for every positive gap radius
`a ∈ Set.Ioc 0 1`. -/
theorem not_continuousAt_genInvCdf_gappedCdf_half {a : ℝ} (ha : a ∈ Set.Ioc 0 1) :
    ¬ ContinuousAt (genInvCdf (gappedCdf a)) (1 / 2) := by
  intro hcont
  have ha_icc : a ∈ Set.Icc 0 1 := ⟨ha.1.le, ha.2⟩
  have hright : Tendsto (genInvCdf (gappedCdf a)) (𝓝[>] (1 / 2)) (𝓝 (1 + a)) := by
    have hlin : Tendsto (fun u : ℝ ↦ 2 * a + 2 * (1 - a) * u) (𝓝[>] (1 / 2)) (𝓝 (1 + a)) := by
      have hc : ContinuousAt (fun u : ℝ ↦ 2 * a + 2 * (1 - a) * u) (1 / 2) := by fun_prop
      have h0 : Tendsto (fun u : ℝ ↦ 2 * a + 2 * (1 - a) * u) (𝓝[>] (1 / 2))
          (𝓝 (2 * a + 2 * (1 - a) * (1 / 2))) := hc.tendsto.mono_left nhdsWithin_le_nhds
      rwa [show 2 * a + 2 * (1 - a) * (1 / 2 : ℝ) = 1 + a by ring] at h0
    refine hlin.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)] with u hu
    exact (genInvCdf_gappedCdf_of_mem_Ioo_upper ha_icc hu).symm
  have hleft : Tendsto (genInvCdf (gappedCdf a)) (𝓝[>] (1 / 2)) (𝓝 (1 - a)) := by
    simpa only [genInvCdf_gappedCdf_half ha_icc] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq : 1 + a = 1 - a := tendsto_nhds_unique hright hleft
  linarith [ha.1]

/-- For `a ∈ Set.Icc 0 1` and every `r > 0`, `gappedCdf a` belongs to `IsUpperMomentCdf r`. -/
theorem isUpperMomentCdf_gappedCdf {a : ℝ} (ha : a ∈ Set.Icc 0 1) {r : ℝ} (hr : 0 < r) :
    IsUpperMomentCdf r (gappedCdf a) := by
  have hF := isCdf_gappedCdf a
  refine isUpperMomentCdf_iff.mpr ⟨hF, (integrableOn_const (C := (2 : ℝ) ^ r)
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono'
    (((measurable_genInvCdf hF).max measurable_const).pow_const r).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦ ?_))⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) r)]
  have hle2 : genInvCdf (gappedCdf a) u ≤ 2 := by
    rw [genInvCdf_gappedCdf_of_mem_Icc ha ⟨hu.1.le, hu.2.le⟩]
    split_ifs <;> nlinarith [ha.1, ha.2, hu.1.le, hu.2.le]
  exact Real.rpow_le_rpow (le_max_right _ _) (max_le hle2 (by norm_num)) hr.le

/-- For `a ∈ Set.Icc 0 1` and every `r > 0`, `gappedCdf a` belongs to `IsLowerMomentCdf r`. -/
theorem isLowerMomentCdf_gappedCdf {a : ℝ} (ha : a ∈ Set.Icc 0 1) {r : ℝ} (hr : 0 < r) :
    IsLowerMomentCdf r (gappedCdf a) := by
  have hF := isCdf_gappedCdf a
  refine isLowerMomentCdf_iff.mpr ⟨hF, (integrableOn_zero (s := Set.Ioo (0 : ℝ) 1)).congr_fun
    (fun u hu ↦ ?_) measurableSet_Ioo⟩
  have hnn : 0 ≤ genInvCdf (gappedCdf a) u := by
    rw [genInvCdf_gappedCdf_of_mem_Icc ha ⟨hu.1.le, hu.2.le⟩]
    split_ifs <;> nlinarith [ha.1, ha.2, hu.1.le, hu.2.le]
  simp [max_eq_right (neg_nonpos.mpr hnn), Real.zero_rpow hr.ne']

/-- For `a ∈ Set.Icc 0 1` and every `r > 0`, `gappedCdf a` belongs to `IsMomentCdf r`. -/
theorem isMomentCdf_gappedCdf {a : ℝ} (ha : a ∈ Set.Icc 0 1) {r : ℝ} (hr : 0 < r) :
    IsMomentCdf r (gappedCdf a) :=
  isMomentCdf_iff.mpr ⟨isUpperMomentCdf_gappedCdf ha hr, isLowerMomentCdf_gappedCdf ha hr⟩

/-- Population upper-layer quantile integral `upperLayerInt (gappedCdf a) (1 / 2) = (3 + a) / 4`
for `a ∈ Set.Icc 0 1`. -/
theorem upperLayerInt_gappedCdf_half {a : ℝ} (ha : a ∈ Set.Icc 0 1) :
    upperLayerInt (gappedCdf a) (1 / 2) = (3 + a) / 4 := by
  rw [upperLayerInt_apply, setIntegral_congr_fun measurableSet_Ioo
      (fun u hu ↦ genInvCdf_gappedCdf_of_mem_Ioo_upper ha hu),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_id'.intervalIntegrable _ _).const_mul (2 * (1 - a))),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
    smul_eq_mul]
  ring

/-- At `a = 1 / 2` and `p = 1 / 2`, `upperLayerInt (gappedCdf (1 / 2)) (1 / 2) = 7 / 8`. -/
theorem upperLayerInt_gappedCdf_half_half :
    upperLayerInt (gappedCdf (1 / 2)) (1 / 2) = 7 / 8 := by
  rw [upperLayerInt_gappedCdf_half ⟨by norm_num, by norm_num⟩]; norm_num

end GappedCdfAndQuantile

/-! ### Positive-part quantile identity, errata counterexample, and variance formulas -/

section GappedVarianceAndErrata

/-- Corrected positive-part quantile identity on `Set.Ioo 0 1`: for `a ∈ Set.Icc 0 1`,
`max (genInvCdf (gappedCdf a) u - (1 - a)) 0` equals `(2 * (1 - a) * u + 3 * a - 1)` on
`Set.Ioi (1 / 2)` and `0` elsewhere. -/
theorem max_genInvCdf_gappedCdf_sub_eq_indicator {a u : ℝ} (ha : a ∈ Set.Icc 0 1)
    (hu : u ∈ Set.Ioo 0 1) :
    max (genInvCdf (gappedCdf a) u - (1 - a)) 0 =
      (Set.Ioi (1 / 2 : ℝ)).indicator (fun u ↦ 2 * (1 - a) * u + 3 * a - 1) u := by
  rw [genInvCdf_gappedCdf_of_mem_Icc ha ⟨hu.1.le, hu.2.le⟩]
  by_cases h : u ≤ 1 / 2
  · rw [ite_eq_left h, Set.indicator_of_notMem (not_lt.mpr h),
      max_eq_right (by nlinarith [sub_nonneg.mpr ha.2])]
  · push Not at h
    rw [ite_eq_right (not_le.mpr h), Set.indicator_of_mem h,
      max_eq_left (by nlinarith [sub_nonneg.mpr ha.2, ha.1])]
    ring

/-- Counterexample to the printed indicator formula `\eqref{eq-variance-spec1}` in Appendix A.6.3:
for every `a ∈ Set.Ico 0 1` and `u ∈ Set.Ioo (1 / 2) 1`, the printed right-hand side differs from
`max (genInvCdf (gappedCdf a) u - (1 - a)) 0` by `-(1 - a) ≠ 0`, and at `a = 0` its variance under
`volume.restrict (Set.Ioo 0 1)` is `29 / 48` rather than `5 / 48`. -/
theorem gapped_eq_variance_spec1_counterexample :
    (∀ a ∈ Set.Ico (0 : ℝ) 1, ∀ u ∈ Set.Ioo (1 / 2 : ℝ) 1,
      max (genInvCdf (gappedCdf a) u - (1 - a)) 0 -
          (Set.Ioi (1 / 2 : ℝ)).indicator (fun u ↦ 2 * (1 - a) * u + 2 * a) u = -(1 - a) ∧
        max (genInvCdf (gappedCdf a) u - (1 - a)) 0 ≠
          (Set.Ioi (1 / 2 : ℝ)).indicator (fun u ↦ 2 * (1 - a) * u + 2 * a) u) ∧
      Var[fun u ↦ (Set.Ioi (1 / 2 : ℝ)).indicator (fun u ↦ 2 * (1 - (0 : ℝ)) * u + 2 * 0) u;
        volume.restrict (Set.Ioo (0 : ℝ) 1)] = 29 / 48 := by
  refine ⟨fun a ha u hu ↦ ?_, ?_⟩
  · have hdiff : max (genInvCdf (gappedCdf a) u - (1 - a)) 0 -
        (Set.Ioi (1 / 2 : ℝ)).indicator (fun u ↦ 2 * (1 - a) * u + 2 * a) u = -(1 - a) := by
      rw [max_genInvCdf_gappedCdf_sub_eq_indicator ⟨ha.1, ha.2.le⟩
          ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hu.1, hu.2⟩,
        Set.indicator_of_mem hu.1, Set.indicator_of_mem hu.1]
      ring
    exact ⟨hdiff, fun heq ↦ by linarith [ha.2, sub_eq_zero.mpr heq]⟩
  · set ν₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    have : IsProbabilityMeasure ν₀ := ⟨by simp [ν₀, Real.volume_Ioo]⟩
    let g : ℝ → ℝ := (Set.Ioi (1 / 2 : ℝ)).indicator (fun u ↦ 2 * (1 - (0 : ℝ)) * u + 2 * 0)
    have hg_meas : Measurable g := (by fun_prop : Measurable (fun u : ℝ ↦ _)).indicator
      measurableSet_Ioi
    have hg_lp : MemLp g 2 ν₀ := by
      refine MemLp.of_bound hg_meas.aestronglyMeasurable 2
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u ⟨hu0, hu1⟩ ↦ ?_))
      rw [Real.norm_eq_abs]
      by_cases h : (1 / 2 : ℝ) < u
      · dsimp only [g]; rw [Set.indicator_of_mem h, abs_of_nonneg (by linarith)]; linarith
      · dsimp only [g]; rw [Set.indicator_of_notMem h, abs_zero]; norm_num
    have hmean : ∫ u, g u ∂ν₀ = 3 / 4 := by
      have hint : IntegrableOn g (Set.Ioo 0 1) := hg_lp.integrable one_le_two
      have h0 : ∫ u in Set.Ioo (0 : ℝ) (1 / 2), g u = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
          Set.indicator_of_notMem (not_lt.mpr hu.2.le) _
      have h1 : ∫ u in Set.Ioo (1 / 2 : ℝ) 1, g u = ∫ u in Set.Ioo (1 / 2 : ℝ) 1, 2 * u :=
        setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
          dsimp only [g]; rw [Set.indicator_of_mem hu.1]; ring
      rw [show ∫ u, g u ∂ν₀ = ∫ u in Set.Ioo 0 1, g u from rfl,
        setIntegral_ioo_split_gap (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
          hint,
        h0, zero_add, h1, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_const_mul, integral_id]
      norm_num
    have hsq : ∫ u, (g u) ^ 2 ∂ν₀ = 7 / 6 := by
      have hint : IntegrableOn (fun u ↦ (g u) ^ 2) (Set.Ioo 0 1) := hg_lp.integrable_sq
      have h0 : ∫ u in Set.Ioo (0 : ℝ) (1 / 2), (g u) ^ 2 = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
          dsimp only [g]; rw [Set.indicator_of_notMem (not_lt.mpr hu.2.le)]; norm_num
      have h1 : ∫ u in Set.Ioo (1 / 2 : ℝ) 1, (g u) ^ 2 =
          ∫ u in Set.Ioo (1 / 2 : ℝ) 1, 4 * u ^ 2 :=
        setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
          dsimp only [g]; rw [Set.indicator_of_mem hu.1]; ring
      rw [show ∫ u, (g u) ^ 2 ∂ν₀ = ∫ u in Set.Ioo 0 1, (g u) ^ 2 from rfl,
        setIntegral_ioo_split_gap (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
          hint,
        h0, zero_add, h1, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_const_mul, integral_pow]
      norm_num
    change Var[g; ν₀] = 29 / 48
    rw [variance_eq_sub hg_lp, Pi.pow_def, hsq, hmean]
    norm_num

/-- Exact quantile positive-part variance formula `\eqref{eq-variance-spec}`: for all
`a ∈ Set.Icc 0 1`, the variance of `u ↦ max (genInvCdf (gappedCdf a) u - genInvCdf (gappedCdf a)
(1 / 2)) 0` under `volume.restrict (Set.Ioo 0 1)` equals `(29 * a ^ 2 + 14 * a + 5) / 48`. -/
theorem variance_max_genInvCdf_gappedCdf_half {a : ℝ} (ha : a ∈ Set.Icc 0 1) :
    Var[fun u ↦ max (genInvCdf (gappedCdf a) u - genInvCdf (gappedCdf a) (1 / 2)) 0;
      volume.restrict (Set.Ioo (0 : ℝ) 1)] = (29 * a ^ 2 + 14 * a + 5) / 48 := by
  set ν₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have : IsProbabilityMeasure ν₀ := ⟨by simp [ν₀, Real.volume_Ioo]⟩
  rw [genInvCdf_gappedCdf_half ha]
  let w : ℝ → ℝ := fun u ↦ max (genInvCdf (gappedCdf a) u - (1 - a)) 0
  have hw_meas : Measurable w :=
    ((measurable_genInvCdf (isCdf_gappedCdf a)).sub measurable_const).max measurable_const
  have hw_lp : MemLp w 2 ν₀ := by
    refine MemLp.of_bound hw_meas.aestronglyMeasurable 2
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦ ?_))
    dsimp only [w]
    rw [Real.norm_eq_abs, max_genInvCdf_gappedCdf_sub_eq_indicator ha hu]
    by_cases h : (1 / 2 : ℝ) < u
    · rw [Set.indicator_of_mem h, abs_of_nonneg (by nlinarith [sub_nonneg.mpr ha.2, ha.1])]
      nlinarith [ha.1, ha.2, hu.2]
    · rw [Set.indicator_of_notMem h, abs_zero]; norm_num
  have hmean : ∫ u, w u ∂ν₀ = (3 * a + 1) / 4 := by
    have hint : IntegrableOn w (Set.Ioo 0 1) := hw_lp.integrable one_le_two
    have h0 : ∫ u in Set.Ioo (0 : ℝ) (1 / 2), w u = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
        dsimp only [w]
        rw [max_genInvCdf_gappedCdf_sub_eq_indicator ha ⟨hu.1, hu.2.trans (by norm_num)⟩,
          Set.indicator_of_notMem (not_lt.mpr hu.2.le)]
    have h1 : ∫ u in Set.Ioo (1 / 2 : ℝ) 1, w u =
        ∫ u in Set.Ioo (1 / 2 : ℝ) 1, ((2 * (1 - a)) * u + (3 * a - 1)) :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        dsimp only [w]
        rw [max_genInvCdf_gappedCdf_sub_eq_indicator ha
            ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hu.1, hu.2⟩,
          Set.indicator_of_mem hu.1]; ring
    rw [show ∫ u, w u ∂ν₀ = ∫ u in Set.Ioo 0 1, w u from rfl,
      setIntegral_ioo_split_gap (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        hint,
      h0, zero_add, h1, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_add
        ((continuous_id'.intervalIntegrable _ _).const_mul (2 * (1 - a)))
        intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  have hsq : ∫ u, (w u) ^ 2 ∂ν₀ = (7 * a ^ 2 + 4 * a + 1) / 6 := by
    have hint : IntegrableOn (fun u ↦ (w u) ^ 2) (Set.Ioo 0 1) := hw_lp.integrable_sq
    have h0 : ∫ u in Set.Ioo (0 : ℝ) (1 / 2), (w u) ^ 2 = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
        dsimp only [w]
        rw [max_genInvCdf_gappedCdf_sub_eq_indicator ha ⟨hu.1, hu.2.trans (by norm_num)⟩,
          Set.indicator_of_notMem (not_lt.mpr hu.2.le), sq, mul_zero]
    have h1 : ∫ u in Set.Ioo (1 / 2 : ℝ) 1, (w u) ^ 2 =
        ∫ u in Set.Ioo (1 / 2 : ℝ) 1,
          ((4 * (1 - a) ^ 2) * u ^ 2 + (4 * (1 - a) * (3 * a - 1)) * u + (3 * a - 1) ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        dsimp only [w]
        rw [max_genInvCdf_gappedCdf_sub_eq_indicator ha
            ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hu.1, hu.2⟩,
          Set.indicator_of_mem hu.1]; ring
    rw [show ∫ u, (w u) ^ 2 ∂ν₀ = ∫ u in Set.Ioo 0 1, (w u) ^ 2 from rfl,
      setIntegral_ioo_split_gap (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        hint,
      h0, zero_add, h1, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_add
        (((continuous_pow 2).intervalIntegrable _ _).const_mul (4 * (1 - a) ^ 2) |>.add
          ((continuous_id'.intervalIntegrable _ _).const_mul (4 * (1 - a) * (3 * a - 1))))
        intervalIntegrable_const,
      intervalIntegral.integral_add
        (((continuous_pow 2).intervalIntegrable _ _).const_mul (4 * (1 - a) ^ 2))
        ((continuous_id'.intervalIntegrable _ _).const_mul (4 * (1 - a) * (3 * a - 1))),
      intervalIntegral.integral_const_mul, integral_pow,
      intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  change Var[w; ν₀] = (29 * a ^ 2 + 14 * a + 5) / 48
  rw [variance_eq_sub hw_lp, Pi.pow_def, hsq, hmean]
  ring

/-- Excess-observable variance formula: for `a ∈ Set.Icc 0 1` and any random variable `Z` on a
probability space `(Ω, P)` with cumulative distribution function `gappedCdf a`,
`Var[fun ω ↦ upperExcessRV (gappedCdf a) (1 / 2) (Z ω); P] = (29 * a ^ 2 + 14 * a + 5) / 48`. -/
theorem variance_upperExcessRV_gappedCdf_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℝ} (ha : a ∈ Set.Icc 0 1) {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    (hFZ : ∀ z, P.real {ω | Z ω ≤ z} = gappedCdf a z) :
    Var[fun ω ↦ upperExcessRV (gappedCdf a) (1 / 2) (Z ω); P] =
      (29 * a ^ 2 + 14 * a + 5) / 48 := by
  rw [(isUpperMomentCdf_gappedCdf ha (by norm_num)).variance_upperExcessRV_eq_variance_genInvCdf
    hZ hFZ, variance_max_genInvCdf_gappedCdf_half ha]

private lemma gappedCdf_cov_eq_zero_of_two_le_left {a x y : ℝ} (ha : a ∈ Set.Icc 0 1)
    (hx : 2 ≤ x) :
    gappedCdf a (min x y) - gappedCdf a x * gappedCdf a y = 0 := by
  rw [gappedCdf_of_two_le ha hx, one_mul]
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, gappedCdf_of_two_le ha hx, gappedCdf_of_two_le ha (hx.trans hxy), sub_self]
  · rw [min_eq_right hyx, sub_self]

private lemma gappedCdf_cov_eq_zero_of_two_le_right {a x y : ℝ} (ha : a ∈ Set.Icc 0 1)
    (hy : 2 ≤ y) :
    gappedCdf a (min x y) - gappedCdf a x * gappedCdf a y = 0 := by
  rw [min_comm, mul_comm]
  exact gappedCdf_cov_eq_zero_of_two_le_left ha hy

/-- Double-integral covariance representation `\eqref{h-fail-2var}` of the gapped upper-layer
variance over `Set.Icc (1 - a) 2`: for every `a ∈ Set.Icc 0 1`,
`∫ x in Set.Icc (1 - a) 2, ∫ y in Set.Icc (1 - a) 2, (H_a(min x y) - H_a x * H_a y) =
(29 * a ^ 2 + 14 * a + 5) / 48`. -/
theorem double_integral_gappedCdf_cov_eq_variance {a : ℝ} (ha : a ∈ Set.Icc 0 1) :
    (∫ x in Set.Icc (1 - a) 2, ∫ y in Set.Icc (1 - a) 2,
        (gappedCdf a (min x y) - gappedCdf a x * gappedCdf a y)) =
      (29 * a ^ 2 + 14 * a + 5) / 48 := by
  let Q : Measure ℝ := (TauCeti.Probability.uniformMeasure 0 2).map (gappedTransform a)
  have : IsProbabilityMeasure Q := isProbabilityMeasure_map_gappedTransform a
  have hQ_cdf (z : ℝ) : Q.real {x | id x ≤ z} = gappedCdf a z := by
    rw [gappedCdf_apply, cdf_eq_real]; rfl
  have hdbl :=
    (isUpperMomentCdf_gappedCdf ha (by norm_num)).variance_upperExcessRV_eq_double_integral
      (P := Q) (X := id) aemeasurable_id hQ_cdf (p := 1 / 2)
  rw [variance_upperExcessRV_gappedCdf_half ha aemeasurable_id hQ_cdf,
    genInvCdf_gappedCdf_half ha] at hdbl
  have hsplit : Set.Ioi (1 - a) = Set.Ioc (1 - a) 2 ∪ Set.Ioi 2 := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun h ↦ (le_or_gt t 2).imp (fun h2 ↦ ⟨h, h2⟩) id,
      fun h ↦ h.elim And.left (fun h2 ↦ (by linarith [ha.1] : 1 - a < 2).trans h2)⟩
  have hdisj : Disjoint (Set.Ioc (1 - a) 2) (Set.Ioi (2 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2
  let K : ℝ → ℝ → ℝ := fun x y ↦ gappedCdf a (min x y) - gappedCdf a x * gappedCdf a y
  have hK_bdd (x : ℝ) : IntegrableOn (K x) (Set.Ioc (1 - a) 2) := by
    have hF := isCdf_gappedCdf a
    refine (integrableOn_const (C := (1 : ℝ))
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
      ((hF.monotone.measurable.comp (measurable_const.min measurable_id)).sub
        (measurable_const.mul hF.monotone.measurable)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun y _ ↦ ?_))
    dsimp only [K]
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by nlinarith [hF.nonneg (min x y), hF.nonneg x, hF.le_one x, hF.nonneg y, hF.le_one y],
      by nlinarith [hF.le_one (min x y), hF.nonneg x, hF.nonneg y]⟩
  have hinner (x : ℝ) : ∫ y in Set.Ioi (1 - a), K x y = ∫ y in Set.Icc (1 - a) 2, K x y := by
    have hzero : IntegrableOn (K x) (Set.Ioi 2) :=
      (integrableOn_zero (s := Set.Ioi (2 : ℝ))).congr_fun
        (fun y hy ↦ (gappedCdf_cov_eq_zero_of_two_le_right ha (Set.mem_Ioi.mp hy).le).symm)
        measurableSet_Ioi
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi (hK_bdd x) hzero,
      setIntegral_eq_zero_of_forall_eq_zero
        (fun y hy ↦ gappedCdf_cov_eq_zero_of_two_le_right ha (Set.mem_Ioi.mp hy).le),
      add_zero, integral_Icc_eq_integral_Ioc]
  let G : ℝ → ℝ := fun x ↦ ∫ y in Set.Icc (1 - a) 2, K x y
  have hG_zero : ∀ x ∈ Set.Ioi (2 : ℝ), G x = 0 := fun x hx ↦
    setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦
      gappedCdf_cov_eq_zero_of_two_le_left ha (Set.mem_Ioi.mp hx).le
  have hG_meas : Measurable G := by
    have hF := isCdf_gappedCdf a
    have hK_meas : Measurable (Function.uncurry K) :=
      (hF.monotone.measurable.comp (measurable_fst.min measurable_snd)).sub
        ((hF.monotone.measurable.comp measurable_fst).mul
          (hF.monotone.measurable.comp measurable_snd))
    exact hK_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hG_int_ioc : IntegrableOn G (Set.Ioc (1 - a) 2) := by
    refine (integrableOn_const (C := 2 - (1 - a))
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
      hG_meas.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x _ ↦ ?_))
    have hF := isCdf_gappedCdf a
    dsimp only [G]
    rw [integral_Icc_eq_integral_Ioc]
    refine (norm_setIntegral_le_of_norm_le_const (C := 1)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) fun y _ ↦ ?_).trans ?_
    · dsimp only [K]
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by nlinarith [hF.nonneg (min x y), hF.nonneg x, hF.le_one x, hF.nonneg y, hF.le_one y],
        by nlinarith [hF.le_one (min x y), hF.nonneg x, hF.nonneg y]⟩
    · rw [one_mul, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith [ha.1])]
  have houter : ∫ x in Set.Ioi (1 - a), G x = ∫ x in Set.Icc (1 - a) 2, G x := by
    have hzero : IntegrableOn G (Set.Ioi 2) :=
      (integrableOn_zero (s := Set.Ioi (2 : ℝ))).congr_fun
        (fun x hx ↦ (hG_zero x hx).symm) measurableSet_Ioi
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hG_int_ioc hzero,
      setIntegral_eq_zero_of_forall_eq_zero hG_zero, add_zero, integral_Icc_eq_integral_Ioc]
  calc (∫ x in Set.Icc (1 - a) 2, ∫ y in Set.Icc (1 - a) 2, K x y)
      = ∫ x in Set.Ioi (1 - a), G x := houter.symm
    _ = ∫ x in Set.Ioi (1 - a), ∫ y in Set.Ioi (1 - a), K x y :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ (hinner x).symm
    _ = (29 * a ^ 2 + 14 * a + 5) / 48 := hdbl.symm

/-- At `a = 0`, the quantile positive-part variance at `p = 1 / 2` equals `5 / 48`
(`\eqref{eq-variance-0}`). -/
theorem variance_max_genInvCdf_gappedCdf_zero_half :
    Var[fun u ↦ max (genInvCdf (gappedCdf 0) u - genInvCdf (gappedCdf 0) (1 / 2)) 0;
      volume.restrict (Set.Ioo (0 : ℝ) 1)] = 5 / 48 := by
  rw [variance_max_genInvCdf_gappedCdf_half ⟨le_rfl, zero_le_one⟩]; norm_num

/-- At `a = 1 / 2`, the quantile positive-part variance at `p = 1 / 2` equals `77 / 192`
(`\eqref{eq-variance}`). -/
theorem variance_max_genInvCdf_gappedCdf_half_half :
    Var[fun u ↦ max (genInvCdf (gappedCdf (1 / 2)) u - genInvCdf (gappedCdf (1 / 2)) (1 / 2)) 0;
      volume.restrict (Set.Ioo (0 : ℝ) 1)] = 77 / 192 := by
  rw [variance_max_genInvCdf_gappedCdf_half ⟨by norm_num, by norm_num⟩]; norm_num

/-- At `a = 1`, the quantile positive-part variance at `p = 1 / 2` equals `1`. -/
theorem variance_max_genInvCdf_gappedCdf_one_half :
    Var[fun u ↦ max (genInvCdf (gappedCdf 1) u - genInvCdf (gappedCdf 1) (1 / 2)) 0;
      volume.restrict (Set.Ioo (0 : ℝ) 1)] = 1 := by
  rw [variance_max_genInvCdf_gappedCdf_half ⟨zero_le_one, le_rfl⟩]; norm_num

end GappedVarianceAndErrata

end Papers.arxiv_2501_17722
