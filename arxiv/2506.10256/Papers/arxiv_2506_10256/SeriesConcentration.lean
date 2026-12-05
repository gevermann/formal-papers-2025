module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Wang, Gennady Samorodnitsky,
   "Clustering of large deviations events in heavy-tailed moving average processes: The
   catastrophe principle in the short-memory case", arXiv:2506.10256,
   https://arxiv.org/abs/2506.10256, DOI: https://doi.org/10.1016/j.spa.2025.104850. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RegularVariation.WeightedSeries

import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.Basic

/-!
# Heavy-Tailed Truncated Variance, Prokhorov Concentration, and Weighted Series Bounds

Univariate truncated-variance estimates, Prokhorov concentration inequalities, symmetric Pareto
counterexample to unguarded $\alpha > 2$ weighted-series bounds, and repaired real- and
`ℝ≥0∞`-valued concentration bounds for weighted $\mathbb{Z}$-series of regularly varying innovations
from Section 3 and Appendix A of `arXiv:2506.10256v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.10256».integral_sq_pos_of_isRegularlyVaryingRV`, `varbound_of_gt_two`,
  `varbound_isRegularlyVarying_of_le_two`, `truncated_variance_bound_and_rv`: truncated variance.
* `Papers.«arxiv-2506.10256».summable_variance_of_ae_summable`, `prokhorov_concentration_finset`,
  `prokhorov_concentration_tsum`: Prokhorov concentration inequalities.
* `Papers.«arxiv-2506.10256».counterexample_wlln_bounded_unbounded_beta_gt_two`: counterexample.
* `Papers.«arxiv-2506.10256».wlln_bounded_trunc_of_gt_two`, `wlln_bounded_full_of_gt_two`,
  `wlln_bounded_of_le_two`, `wlln_bounded_of_le_two_of_le_sub_one`,
  `ennreal_rpow_div_eq_rpow_neg_div`, `wlln_bounded_part_a_ennreal`,
  `wlln_bounded_part_b_ennreal`: real- and unconditional `ℝ≥0∞`-valued weighted-series tail bounds.

## Source correspondence & errata (`arXiv:2506.10256v1`)

* `\label{sec:general_lemma}`, `\label{lemma:Varbound}`, `\label{appn}`,
  `\label{lemma:Concentration}`, `\label{lemma:WLLN_bounded}`.
* **Errata**: (1) `ClusteringLDPheavy0609.tex` lines 617–619 states $|\beta_{in}| \le B$ only for
  $\alpha \le 2$, whereas part (a) fails for $\alpha > 2$ without $|\beta_{in}| \le B$; (2) line
  657 writes $1 < \alpha < 2$ instead of $1 < \alpha \le 2$ (used on line 879).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise ProbabilityTheory Topology

namespace Papers.arxiv_2506_10256

/-! ### 1. Truncated Variance Bounds and Prokhorov Concentration -/

section TruncatedVarianceAndProkhorov

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- On a probability space, any regularly varying random variable with index $\alpha > 2$ has a
strictly positive second raw moment $\int Z^2\,\mathrm{d}P > 0$. -/
theorem integral_sq_pos_of_isRegularlyVaryingRV [IsProbabilityMeasure P] {Z : Ω → ℝ} {α : ℝ}
    (hrv : IsRegularlyVaryingRV Z P α) (hZ : AEMeasurable Z P) (hα : 2 < α) :
    0 < ∫ ω, (Z ω) ^ 2 ∂P := by
  have hL2 : MemLp Z 2 P := hrv.memLp_two hZ hα
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun h0 ↦ ?_
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hL2.integrable_sq).mp h0.symm
  refine not_isRegularlyVaryingRV_of_ae_abs_le hZ (M := 0) ?_ α hrv
  filter_upwards [hae0] with ω hω; simp [sq_eq_zero_iff.mp hω]

/-- Truncated variance bound for $\alpha > 2$: $Z \in \mathcal{L}^2(P)$,
$\int Z^2\,\mathrm{d}P > 0$, and $\mathrm{Var}(Z_x^*) \le \int Z^2\,\mathrm{d}P$ for $x > 0$. -/
theorem varbound_of_gt_two [IsProbabilityMeasure P] {Z : Ω → ℝ} {α : ℝ}
    (hZ : AEMeasurable Z P) (hrv : IsRegularlyVaryingRV Z P α) (hα : 2 < α) :
    MemLp Z 2 P ∧ 0 < ∫ ω, (Z ω) ^ 2 ∂P ∧
      ∀ x > 0, variance (truncAbs Z x) P ≤ ∫ ω, (Z ω) ^ 2 ∂P :=
  ⟨hrv.memLp_two hZ hα, integral_sq_pos_of_isRegularlyVaryingRV hrv hZ hα,
    (hrv.variance_truncAbs_le_integral_sq hZ hα).2⟩

/-- Truncated variance regular variation for $0 < \alpha \le 2$: $\alpha > 0$ and
$x \mapsto \mathrm{Var}(Z_x^*)$ is regularly varying at $+\infty$ of index $2 - \alpha$. -/
theorem varbound_isRegularlyVarying_of_le_two [IsProbabilityMeasure P] {Z : Ω → ℝ} {α : ℝ}
    (hZ : AEMeasurable Z P) (hrv : IsRegularlyVaryingRV Z P α) (hα : α ≤ 2) :
    0 < α ∧ Asymptotics.IsRegularlyVarying (fun x ↦ variance (truncAbs Z x) P) (2 - α) :=
  ⟨hrv.pos, hrv.isRegularlyVarying_variance_truncAbs hZ hα⟩

/-- Unified Karamata truncated variance dichotomy across $\alpha > 2$ and $\alpha \le 2$. -/
theorem truncated_variance_bound_and_rv [IsProbabilityMeasure P] {Z : Ω → ℝ} {α : ℝ}
    (hZ : AEMeasurable Z P) (hrv : IsRegularlyVaryingRV Z P α) :
    (2 < α → MemLp Z 2 P ∧ 0 < ∫ ω, (Z ω) ^ 2 ∂P ∧
      ∀ x > 0, variance (truncAbs Z x) P ≤ ∫ ω, (Z ω) ^ 2 ∂P) ∧
    (α ≤ 2 → Asymptotics.IsRegularlyVarying (fun x ↦ variance (truncAbs Z x) P) (2 - α)) :=
  ⟨varbound_of_gt_two hZ hrv, fun hα ↦ (varbound_isRegularlyVarying_of_le_two hZ hrv hα).2⟩

private lemma exp_neg_le_one_sub_half {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Real.exp (-z) ≤ 1 - z / 2 := by
  have h2 : 1 ≤ Real.exp z * (1 - z / 2) := (by nlinarith : 1 ≤ (z + 1) * (1 - z / 2)).trans
    (mul_le_mul_of_nonneg_right (Real.add_one_le_exp z) (by linarith))
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-z)).le
  rwa [mul_one, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h3

private lemma integrable_exp_neg_of_nonneg [IsProbabilityMeasure P] {g : Ω → ℝ}
    (hg : AEMeasurable g P) (hnn : ∀ ω, 0 ≤ g ω) : Integrable (fun ω ↦ Real.exp (-g ω)) P :=
  Integrable.of_bound (Real.measurable_exp.comp_aemeasurable hg.neg).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
      exact hnn ω)

/-- For mutually independent uniformly a.s.-bounded random variables on a countable index set,
almost-sure summability of $\sum_i Y_i$ implies $\sum_i \mathrm{Var}(Y_i) < \infty$. -/
theorem summable_variance_of_ae_summable {ι : Type*} [Countable ι] [IsProbabilityMeasure P]
    {Y : ι → Ω → ℝ} (h_indep : iIndepFun Y P) {c : ℝ} (hc : 0 < c)
    (hY : ∀ i, AEMeasurable (Y i) P) (hbdd : ∀ i, ∀ᵐ ω ∂P, |Y i ω| ≤ c)
    (hsum_Y : ∀ᵐ ω ∂P, Summable fun i ↦ Y i ω) : Summable fun i ↦ variance (Y i) P := by
  let Z : ι → Ω → ℝ := fun i ω ↦ (Y i ω / c) ^ 2
  have hZ_indep : iIndepFun Z P :=
    h_indep.comp (fun _ y ↦ (y / c) ^ 2) fun _ ↦ (measurable_id.div_const c).pow_const 2
  have hZ_meas : ∀ i, AEMeasurable (Z i) P := fun i ↦ ((hY i).div_const c).pow_const 2
  have hZ_ae_bdd : ∀ i, ∀ᵐ ω ∂P, Z i ω ≤ 1 := fun i ↦ (hbdd i).mono fun ω hω ↦ by
    dsimp only [Z]; rw [← sq_abs, abs_div, abs_of_pos hc]
    exact pow_le_one₀ (div_nonneg (abs_nonneg _) hc.le) ((div_le_one hc).mpr hω)
  have hZ_int : ∀ i, Integrable (Z i) P := fun i ↦
    Integrable.of_bound (hZ_meas i).aestronglyMeasurable 1 ((hZ_ae_bdd i).mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω)
  have hsum_Z : ∀ᵐ ω ∂P, Summable fun i ↦ Z i ω := by
    filter_upwards [ae_all_iff.mpr hbdd, hsum_Y] with ω hω_bdd hω_sum
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) (hω_sum.abs.div_const c)
    dsimp only [Z]; rw [← sq_abs, abs_div, abs_of_pos hc, sq]
    exact mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hc.le) ((div_le_one hc).mpr (hω_bdd i))
  let F : Ω → ℝ := fun ω ↦ Real.exp (-(∑' i, Z i ω))
  have hF_int : Integrable F P :=
    integrable_exp_neg_of_nonneg (AEMeasurable.tsum hZ_meas) fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _
  have hμ₀_pos : 0 < ∫ ω, F ω ∂P := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hF_int,
      show Function.support F = Set.univ from
        Set.eq_univ_iff_forall.mpr fun _ ↦ (Real.exp_pos _).ne']; simp
  have hsum_Z_mean : Summable fun i ↦ ∫ ω, Z i ω ∂P := by
    refine summable_of_sum_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (c := -2 * Real.log (∫ ω, F ω ∂P)) fun s ↦ ?_
    have hmono_s : ∫ ω, F ω ∂P ≤ mgf (fun ω ↦ ∑ i ∈ s, Z i ω) P (-1) := by
      refine integral_mono_ae hF_int ?_ ?_
      · simpa [neg_one_mul] using integrable_exp_neg_of_nonneg
          (Finset.aemeasurable_fun_sum s fun i _ ↦ hZ_meas i)
          fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      · filter_upwards [hsum_Z] with ω hω
        dsimp only [F]; rw [neg_one_mul]
        exact Real.exp_le_exp.mpr (neg_le_neg (hω.sum_le_tsum s fun _ _ ↦ sq_nonneg _))
    have hterm_le : ∀ i ∈ s, mgf (Z i) P (-1) ≤ Real.exp (-(∫ ω, Z i ω ∂P) / 2) := fun i _ ↦ by
      have hint_exp : Integrable (fun ω ↦ Real.exp (-1 * Z i ω)) P := by
        simpa [neg_one_mul] using integrable_exp_neg_of_nonneg (hZ_meas i) fun _ ↦ sq_nonneg _
      have h1 : mgf (Z i) P (-1) ≤ ∫ ω, (1 - Z i ω / 2) ∂P :=
        integral_mono_ae hint_exp ((integrable_const 1).sub ((hZ_int i).div_const 2))
          ((hZ_ae_bdd i).mono fun ω hω ↦ by
            dsimp only; rw [neg_one_mul]; exact exp_neg_le_one_sub_half (sq_nonneg _) hω)
      rw [integral_sub (integrable_const 1) ((hZ_int i).div_const 2), integral_const,
        probReal_univ, smul_eq_mul, one_mul, integral_div] at h1
      linarith [Real.add_one_le_exp (-(∫ ω, Z i ω ∂P) / 2)]
    have hprod_le : mgf (fun ω ↦ ∑ i ∈ s, Z i ω) P (-1) ≤
        Real.exp (-(∑ i ∈ s, ∫ ω, Z i ω ∂P) / 2) := by
      rw [hZ_indep.mgf_sum_of_aemeasurable fun i _ ↦ hZ_meas i]
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) hterm_le).trans_eq ?_
      rw [← Real.exp_sum]; congr 1; rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
    have hlog := Real.log_le_log hμ₀_pos (hmono_s.trans hprod_le)
    rw [Real.log_exp] at hlog; linarith
  refine Summable.of_nonneg_of_le (fun i ↦ variance_nonneg (Y i) P) (fun i ↦ ?_)
    (hsum_Z_mean.mul_left (c ^ 2))
  have hvar := variance_le_expectation_sq (hY i).aestronglyMeasurable
  simp only [Pi.pow_apply] at hvar
  refine hvar.trans_eq ?_; rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only [Z]; field_simp [hc.ne'])

/-- **Prokhorov finite-sum concentration inequality**: for mutually independent centered random
variables $(Y_i)_{i \in s}$ with $|Y_i| \le c$ a.s. ($c > 0$) and $t > 0$, both bounds hold. -/
theorem prokhorov_concentration_finset {ι : Type*} [IsProbabilityMeasure P] {Y : ι → Ω → ℝ}
    (h_indep : iIndepFun Y P) {s : Finset ι} {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hY : ∀ i ∈ s, AEMeasurable (Y i) P) (hmean : ∀ i ∈ s, P[Y i] = 0)
    (hbdd : ∀ i ∈ s, ∀ᵐ ω ∂P, |Y i ω| ≤ c) :
    P.real {ω | t < ∑ i ∈ s, Y i ω} ≤ ((∑ i ∈ s, variance (Y i) P) / (c * t)) ^ (t / (2 * c)) ∧
      (0 < ∑ i ∈ s, variance (Y i) P → P.real {ω | t < ∑ i ∈ s, Y i ω} ≤
        (c * t / ∑ i ∈ s, variance (Y i) P) ^ (-t / (2 * c))) := by
  have hbase := h_indep.measureReal_sum_gt_le_rpow hc ht hY hmean hbdd
  exact ⟨hbase, fun hV ↦ hbase.trans_eq (by rw [rpow_div_eq_rpow_neg hc ht hV, neg_div])⟩

/-- **Prokhorov countable-series concentration inequality**: for mutually independent centered
$(Y_i)_{i \in \iota}$ with $|Y_i| \le c$ a.s. ($c > 0$) and $\sum_i Y_i$ a.s. summable, both bounds
hold with $\sum_i \mathrm{Var}(Y_i) < \infty$. -/
theorem prokhorov_concentration_tsum {ι : Type*} [Countable ι] [IsProbabilityMeasure P]
    {Y : ι → Ω → ℝ} (h_indep : iIndepFun Y P) {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hY : ∀ i, AEMeasurable (Y i) P) (hmean : ∀ i, P[Y i] = 0)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, |Y i ω| ≤ c) (hsum_Y : ∀ᵐ ω ∂P, Summable fun i ↦ Y i ω) :
    Summable (fun i ↦ variance (Y i) P) ∧
      P.real {ω | t < ∑' i, Y i ω} ≤ ((∑' i, variance (Y i) P) / (c * t)) ^ (t / (2 * c)) ∧
      (0 < ∑' i, variance (Y i) P →
        P.real {ω | t < ∑' i, Y i ω} ≤ (c * t / ∑' i, variance (Y i) P) ^ (-t / (2 * c))) := by
  have hsum_var := summable_variance_of_ae_summable h_indep hc hY hbdd hsum_Y
  have hbase := h_indep.measureReal_tsum_gt_le_rpow hc ht hY hmean hbdd hsum_var hsum_Y
  exact ⟨hsum_var, hbase, fun hV ↦ hbase.trans_eq (by rw [rpow_div_eq_rpow_neg hc ht hV, neg_div])⟩

end TruncatedVarianceAndProkhorov

/-! ### 2. Counterexample to Unguarded Weighted-Series Concentration for $\alpha > 2$ -/

section ErrataCounterexample

private local instance instIsProbParetoOneThree : IsProbabilityMeasure (paretoMeasure 1 3) :=
  isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)

private def symParetoThreeMeasure : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • paretoMeasure 1 3 + (2⁻¹ : ℝ≥0∞) • (paretoMeasure 1 3).map Neg.neg

private instance instIsProbabilityMeasureSymParetoThree :
    IsProbabilityMeasure symParetoThreeMeasure :=
  ⟨by rw [symParetoThreeMeasure, add_apply, smul_apply, smul_apply,
    Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ, measure_univ,
    smul_eq_mul, mul_one, ← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

private lemma symParetoThreeMeasure_real_apply {s : Set ℝ} (hs : MeasurableSet s) :
    symParetoThreeMeasure.real s =
      ((paretoMeasure 1 3).real s + (paretoMeasure 1 3).real (Neg.neg ⁻¹' s)) / 2 := by
  have h1 : ((2⁻¹ : ℝ≥0∞) • paretoMeasure 1 3) s ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
  have h2 : ((2⁻¹ : ℝ≥0∞) • (paretoMeasure 1 3).map Neg.neg) s ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
  rw [measureReal_def, symParetoThreeMeasure, add_apply, ENNReal.toReal_add h1 h2, smul_apply,
    smul_apply, Measure.map_apply measurable_neg hs, smul_eq_mul, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← measureReal_def,
    ← measureReal_def]; ring

private lemma paretoThree_real_Ioi {z : ℝ} (hz : 1 ≤ z) :
    (paretoMeasure 1 3).real (Ioi z) = z ^ (-3 : ℝ) := by
  have hz_pos : 0 < z := zero_lt_one.trans_le hz
  have hcdf := TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one (by norm_num : (0 : ℝ) < 3) z
  rw [ite_eq_right (not_lt.mpr hz), cdf_eq_real] at hcdf
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, hcdf, sub_sub_cancel,
    one_div, Real.inv_rpow hz_pos.le, ← Real.rpow_neg hz_pos.le]

private lemma paretoThree_real_Iio_of_lt_one {z : ℝ} (hz : z < 1) :
    (paretoMeasure 1 3).real (Iio z) = 0 := by
  have hcdf := TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one (by norm_num : (0 : ℝ) < 3) z
  rw [ite_eq_left hz, cdf_eq_real] at hcdf
  exact le_antisymm ((measureReal_mono Iio_subset_Iic_self).trans_eq hcdf) measureReal_nonneg

private lemma hasTailBalancedRV_id_symParetoThree :
    HasTailBalancedRegularVariation id symParetoThreeMeasure 3 (1 / 2) (fun _ ↦ 1) := by
  rw [hasTailBalancedRegularVariation_iff]
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, Asymptotics.isSlowlyVarying_const zero_lt_one,
    measurable_const, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun z hz ↦ ?_)
    change (1 / 2 : ℝ) = symParetoThreeMeasure.real (Ioi z) / (z ^ (-3 : ℝ) * 1)
    rw [symParetoThreeMeasure_real_apply measurableSet_Ioi,
      show Neg.neg ⁻¹' (Ioi z) = Iio (-z) by ext x; simp, paretoThree_real_Ioi hz,
      paretoThree_real_Iio_of_lt_one (by linarith), add_zero, mul_one]
    field_simp [(Real.rpow_pos_of_pos (zero_lt_one.trans_le hz) (-3 : ℝ)).ne']
  · refine tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun z hz ↦ ?_)
    change 1 - (1 / 2 : ℝ) = symParetoThreeMeasure.real (Iio (-z)) / (z ^ (-3 : ℝ) * 1)
    rw [symParetoThreeMeasure_real_apply measurableSet_Iio,
      show Neg.neg ⁻¹' (Iio (-z)) = Ioi z by ext x; simp,
      paretoThree_real_Iio_of_lt_one (by linarith), paretoThree_real_Ioi hz, zero_add, mul_one]
    field_simp [(Real.rpow_pos_of_pos (zero_lt_one.trans_le hz) (-3 : ℝ)).ne']; norm_num

private lemma integral_symParetoThree_eq {f : ℝ → ℝ} (hf : Measurable f)
    (hp : Integrable f (paretoMeasure 1 3)) (hn : Integrable (fun x ↦ f (-x)) (paretoMeasure 1 3)) :
    Integrable f symParetoThreeMeasure ∧ ∫ x, f x ∂symParetoThreeMeasure =
      ((∫ x, f x ∂paretoMeasure 1 3) + ∫ x, f (-x) ∂paretoMeasure 1 3) / 2 := by
  have hneg : Integrable f ((paretoMeasure 1 3).map Neg.neg) :=
    (integrable_map_measure hf.aestronglyMeasurable measurable_neg.aemeasurable).mpr hn
  refine ⟨(hp.smul_measure (by norm_num)).add_measure (hneg.smul_measure (by norm_num)), ?_⟩
  rw [symParetoThreeMeasure, integral_add_measure (hp.smul_measure (by norm_num))
    (hneg.smul_measure (by norm_num)), integral_smul_measure, integral_smul_measure,
    integral_map measurable_neg.aemeasurable hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]; ring

private lemma integral_id_symParetoThree :
    Integrable id symParetoThreeMeasure ∧ ∫ x, x ∂symParetoThreeMeasure = 0 := by
  have hp := (TauCeti.Probability.integrable_id_paretoMeasure_iff zero_lt_one (by norm_num)).mpr
    (by norm_num : (1 : ℝ) < 3)
  obtain ⟨hi, heq⟩ := integral_symParetoThree_eq measurable_id hp hp.neg
  exact ⟨hi, heq.trans (by simp only [id_eq]; rw [integral_neg]; ring)⟩

private lemma integral_sq_symParetoThree : ∫ x, x ^ 2 ∂symParetoThreeMeasure = 3 := by
  have hp := (TauCeti.Probability.integrable_sq_paretoMeasure_iff zero_lt_one (by norm_num)).mpr
    (by norm_num : (2 : ℝ) < 3)
  refine (integral_symParetoThree_eq (f := fun x : ℝ ↦ x ^ 2) (measurable_id.pow_const 2) hp
    (by simpa only [neg_sq] using hp)).2.trans ?_
  simp only [neg_sq]
  rw [TauCeti.Probability.integral_sq_paretoMeasure zero_lt_one (by norm_num)]; norm_num

private lemma symParetoThree_real_annulus :
    symParetoThreeMeasure.real {x : ℝ | 1 < |x| ∧ |x| ≤ 6} = 215 / 216 := by
  let S : Set ℝ := {x : ℝ | 1 < |x| ∧ |x| ≤ 6}
  have hS_meas : MeasurableSet S := (measurableSet_lt measurable_const continuous_abs.measurable)
    |>.inter (measurableSet_le continuous_abs.measurable measurable_const)
  have hS_ae : (S : Set ℝ) =ᵐ[paretoMeasure 1 3] Ioc 1 6 :=
    (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 3).mono fun x hx ↦ by
      simp [S, abs_of_nonneg (zero_le_one.trans hx)]
  have hadd : (paretoMeasure 1 3).real (Ioi 1) =
      (paretoMeasure 1 3).real (Ioc 1 6) + (paretoMeasure 1 3).real (Ioi 6) := by
    rw [show Ioi (1 : ℝ) = Ioc 1 6 ∪ Ioi 6 from Set.ext fun x ↦ ⟨fun hx ↦
      (le_or_gt x 6).imp (⟨hx, ·⟩) id, fun h ↦ h.elim And.left ((by norm_num : (1 : ℝ) < 6).trans)⟩]
    exact measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2) measurableSet_Ioi
  rw [paretoThree_real_Ioi le_rfl, paretoThree_real_Ioi (by norm_num), Real.one_rpow,
    show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
    Real.rpow_natCast] at hadd
  rw [symParetoThreeMeasure_real_apply hS_meas, show Neg.neg ⁻¹' S = S by ext x; simp [S],
    measureReal_congr hS_ae, show (paretoMeasure 1 3).real (Ioc 1 6) = 215 / 216 by linarith]; ring

private lemma two_rpow_neg_inv_fortyeight_lt : (2 : ℝ) ^ (-(1 : ℝ) / (8 * 6)) < 215 / 216 := by
  by_contra hge; push Not at hge
  have h79 : (7 / 9 : ℝ) ≤ (215 / 216 : ℝ) ^ 48 :=
    (by norm_num : (7 / 9 : ℝ) = 1 + (48 : ℕ) * (-(1 / 216 : ℝ))).trans_le
      ((one_add_mul_le_pow (a := -(1 / 216 : ℝ)) (by norm_num) 48).trans_eq (by norm_num))
  have hrhs : ((2 : ℝ) ^ (-(1 : ℝ) / (8 * 6))) ^ 48 = (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast _ 48, ← Real.rpow_mul two_pos.le,
      show -(1 : ℝ) / (8 * 6) * (48 : ℕ) = -1 by norm_num, Real.rpow_neg_one]; norm_num
  linarith [pow_le_pow_left₀ (by norm_num) hge 48]

/-- **Counterexample to unguarded weighted-series concentration in the $\alpha > 2$ regime**:
i.i.d. centered symmetric Pareto innovations ($\alpha = 3$) and weights $\beta_{0, n} = n$,
$\beta_{i, n} = 0$ ($i \ne 0$) satisfy $\sum_i |\beta_{i, n}| \le n \cdot 1$ while violating the
truncated finite-variance Prokhorov bound at $\delta = 1, \tau = 6$ for every $n \ge 1$. -/
theorem counterexample_wlln_bounded_unbounded_beta_gt_two :
    ∃ (P : Measure (ℤ → ℝ)) (_ : IsProbabilityMeasure P)
      (Z : ℤ → (ℤ → ℝ) → ℝ) (β : ℤ → ℕ → ℝ),
      iIndepFun Z P ∧ (∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) ∧ Integrable (Z 0) P ∧
      P[Z 0] = 0 ∧ IsRegularlyVaryingRV (Z 0) P 3 ∧ (2 : ℝ) < 3 ∧
      (∀ n : ℕ, 1 ≤ n → Summable (fun i : ℤ ↦ |β i n|) ∧ (∑' i : ℤ, |β i n|) ≤ (n : ℝ) * 1) ∧
      (∀ n : ℕ, 1 ≤ n → Summable (fun i : ℤ ↦ (β i n) ^ 2)) ∧
      (∀ n : ℕ, 1 ≤ n →
        (((n : ℝ) ^ 2 * 6 * 1) / ((∫ ω, (Z 0 ω) ^ 2 ∂P) * ∑' i : ℤ, (β i n) ^ 2)) ^
            (-(1 : ℝ) / (8 * 6)) <
          P.real {ω | (n : ℝ) * 1 < |∑' i : ℤ,
            Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * 6} (fun ω' ↦ β i n * Z i ω') ω|}) ∧
      ¬ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        P.real {ω | (n : ℝ) * 1 < |∑' i : ℤ,
          Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * 6} (fun ω' ↦ β i n * Z i ω') ω|} ≤
          (((n : ℝ) ^ 2 * 6 * 1) / ((∫ ω, (Z 0 ω) ^ 2 ∂P) * ∑' i : ℤ, (β i n) ^ 2)) ^
            (-(1 : ℝ) / (8 * 6)) := by
  let P : Measure (ℤ → ℝ) := Measure.infinitePi fun _ : ℤ ↦ symParetoThreeMeasure
  let Z : ℤ → (ℤ → ℝ) → ℝ := fun i ω ↦ ω i
  let β : ℤ → ℕ → ℝ := fun i n ↦ if i = 0 then (n : ℝ) else 0
  have hmap0 := Measure.infinitePi_map_eval (fun _ : ℤ ↦ symParetoThreeMeasure) 0
  have hZ0_meas : Measurable (Z 0) := measurable_pi_apply 0
  obtain ⟨hint_id, hmean_id⟩ := integral_id_symParetoThree
  have hint_Z0 : Integrable (Z 0) P := (integrable_map_measure measurable_id.aestronglyMeasurable
    hZ0_meas.aemeasurable).mp (hmap0.symm ▸ hint_id)
  have hmean_Z0 : P[Z 0] = 0 := (hmap0 ▸ integral_map hZ0_meas.aemeasurable
    measurable_id.aestronglyMeasurable (μ := P)).symm.trans hmean_id
  have hsq_Z0 : ∫ ω, (Z 0 ω) ^ 2 ∂P = 3 := (hmap0 ▸ integral_map (φ := Z 0) hZ0_meas.aemeasurable
    (f := fun x : ℝ ↦ x ^ 2) (measurable_id.pow_const 2).aestronglyMeasurable (μ := P)).symm.trans
    integral_sq_symParetoThree
  have hrv_Z0 : IsRegularlyVaryingRV (Z 0) P 3 := by
    rw [isRegularlyVaryingRV_iff]; refine ⟨1 / 2, fun _ ↦ 1, ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      hasTailBalancedRegularVariation_iff.mp hasTailBalancedRV_id_symParetoThree
    refine hasTailBalancedRegularVariation_iff.mpr
      ⟨h1, h2, h3, h4, h5.congr fun z ↦ ?_, h6.congr fun z ↦ ?_⟩
    · congr 1; change symParetoThreeMeasure.real (Ioi z) = P.real (Z 0 ⁻¹' Ioi z)
      rw [measureReal_def, ← hmap0, Measure.map_apply hZ0_meas measurableSet_Ioi, ← measureReal_def]
    · congr 1; change symParetoThreeMeasure.real (Iio (-z)) = P.real (Z 0 ⁻¹' Iio (-z))
      rw [measureReal_def, ← hmap0, Measure.map_apply hZ0_meas measurableSet_Iio, ← measureReal_def]
  have hβ_l1 : ∀ n : ℕ, 1 ≤ n →
      Summable (fun i : ℤ ↦ |β i n|) ∧ (∑' i : ℤ, |β i n|) ≤ (n : ℝ) * 1 := fun n _ ↦ by
    have hfn : (fun i : ℤ ↦ |β i n|) = fun i : ℤ ↦ if i = 0 then (n : ℝ) else 0 := by
      ext i; dsimp only [β]; split_ifs <;> simp
    rw [hfn]; exact ⟨summable_of_ne_finset_zero (s := {0}) fun i hi ↦
      ite_eq_right (Finset.notMem_singleton.mp hi), by rw [tsum_ite_eq]; linarith⟩
  have hβ_l2 : ∀ n : ℕ, 1 ≤ n → Summable (fun i : ℤ ↦ (β i n) ^ 2) := fun n _ ↦
    summable_of_ne_finset_zero (s := {0}) fun i hi ↦ by simp [β, Finset.notMem_singleton.mp hi]
  have hstrict : ∀ n : ℕ, 1 ≤ n →
      (((n : ℝ) ^ 2 * 6 * 1) / ((∫ ω, (Z 0 ω) ^ 2 ∂P) * ∑' i : ℤ, (β i n) ^ 2)) ^
          (-(1 : ℝ) / (8 * 6)) < P.real {ω | (n : ℝ) * 1 < |∑' i : ℤ,
            Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * 6} (fun ω' ↦ β i n * Z i ω') ω|} := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
    have htsum_sq : (∑' i : ℤ, (β i n) ^ 2) = (n : ℝ) ^ 2 := by
      rw [tsum_eq_single 0]; · simp [β]
      intro i hi; simp [β, hi]
    have hrhs_eq : (((n : ℝ) ^ 2 * 6 * 1) / ((∫ ω, (Z 0 ω) ^ 2 ∂P) * ∑' i : ℤ, (β i n) ^ 2)) ^
        (-(1 : ℝ) / (8 * 6)) = (2 : ℝ) ^ (-(1 : ℝ) / (8 * 6)) := by
      rw [hsq_Z0, htsum_sq]; congr 1; field_simp [hn_pos.ne']; norm_num
    have hset_eq : {ω : ℤ → ℝ | (n : ℝ) * 1 < |∑' i : ℤ,
        Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * 6} (fun ω' ↦ β i n * Z i ω') ω|} =
        Z 0 ⁻¹' {x : ℝ | 1 < |x| ∧ |x| ≤ 6} := by
      ext ω
      have htsum_ind : (∑' i : ℤ, Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * 6}
          (fun ω' ↦ β i n * Z i ω') ω) = Set.indicator {ω' | |(n : ℝ) * Z 0 ω'| ≤ (n : ℝ) * 6}
            (fun ω' ↦ (n : ℝ) * Z 0 ω') ω := by
        rw [tsum_eq_single 0]; · simp [β]
        intro i hi; simp [β, hi]
      change (n : ℝ) * 1 < |∑' i : ℤ, Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * 6}
        (fun ω' ↦ β i n * Z i ω') ω| ↔ 1 < |Z 0 ω| ∧ |Z 0 ω| ≤ 6
      rw [htsum_ind, Set.indicator_apply]; split_ifs with hle
      · rw [abs_mul, abs_of_pos hn_pos, mul_lt_mul_iff_right₀ hn_pos]
        exact ⟨fun h1 ↦ ⟨h1, by simpa [abs_mul, abs_of_pos hn_pos, mul_le_mul_iff_right₀ hn_pos]
          using hle⟩, And.left⟩
      · rw [abs_zero]; exact ⟨fun h ↦ ((mul_pos hn_pos zero_lt_one).not_gt h).elim, fun h ↦
          (hle (by
            simpa [abs_mul, abs_of_pos hn_pos, mul_le_mul_iff_right₀ hn_pos] using h.2)).elim⟩
    have hmeas_S : MeasurableSet {x : ℝ | 1 < |x| ∧ |x| ≤ 6} :=
      (measurableSet_lt measurable_const continuous_abs.measurable).inter
        (measurableSet_le continuous_abs.measurable measurable_const)
    rw [hrhs_eq, hset_eq, measureReal_def, ← Measure.map_apply hZ0_meas hmeas_S, hmap0,
      ← measureReal_def, symParetoThree_real_annulus]
    exact two_rpow_neg_inv_fortyeight_lt
  refine ⟨P, inferInstance, Z, β,
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℤ ↦ symParetoThreeMeasure),
    fun i ↦ Measure.identDistrib_eval_infinitePi symParetoThreeMeasure i 0, hint_Z0, hmean_Z0,
    hrv_Z0, by norm_num, hβ_l1, hβ_l2, hstrict, fun ⟨n₀, hn₀⟩ ↦
      not_le_of_gt (hstrict (max n₀ 1) (le_max_right n₀ 1)) (hn₀ (max n₀ 1) (le_max_left n₀ 1))⟩

end ErrataCounterexample

/-! ### 3. Repaired Real- and `[0, ∞]`-Valued Weighted $\mathbb{Z}$-Series Tail Bounds -/

section RepairedWeightedSeries

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma rpow_div_eq_rpow_neg_div {A V δ τ : ℝ} (hA : 0 < A) (hV : 0 < V) :
    (V / A) ^ (δ / (8 * τ)) = (A / V) ^ (-δ / (8 * τ)) := by
  have hpos : 0 < A / V := div_pos hA hV
  rw [show V / A = (A / V)⁻¹ by rw [inv_div], Real.inv_rpow hpos.le, neg_div, Real.rpow_neg hpos.le]

private lemma tsum_rpow_abs_pos_of_exists_ne_zero {w : ℤ → ℝ} {p : ℝ}
    (hs : Summable fun i : ℤ ↦ |w i| ^ p) (hne : ∃ i : ℤ, w i ≠ 0) : 0 < ∑' i : ℤ, |w i| ^ p := by
  obtain ⟨i₀, hi₀⟩ := hne
  have hle := hs.sum_le_tsum ({i₀} : Finset ℤ) fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  rw [Finset.sum_singleton] at hle; exact (Real.rpow_pos_of_pos (abs_pos.mpr hi₀) p).trans_le hle

private lemma tsum_sq_pos_of_exists_ne_zero {w : ℤ → ℝ}
    (hs : Summable fun i : ℤ ↦ (w i) ^ 2) (hne : ∃ i : ℤ, w i ≠ 0) : 0 < ∑' i : ℤ, (w i) ^ 2 := by
  obtain ⟨i₀, hi₀⟩ := hne
  have hle := hs.sum_le_tsum ({i₀} : Finset ℤ) fun _ _ ↦ sq_nonneg _
  rw [Finset.sum_singleton] at hle; exact (sq_pos_of_ne_zero hi₀).trans_le hle

/-- **Repaired truncated weighted $\mathbb{Z}$-series concentration ($\alpha > 2$)**: under i.i.d.
centered innovations regularly varying of index $\alpha > 2$ and $|\beta_{i, n}| \le B$ with
$\sum_i |\beta_{i, n}| \le n L$, both the division-safe and negative-exponent bounds hold. -/
theorem wlln_bounded_trunc_of_gt_two [IsProbabilityMeasure P] {Z : ℤ → Ω → ℝ}
    (h_indep : iIndepFun Z P) (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    (hmean0 : P[Z 0] = 0) {α : ℝ} (hrv : IsRegularlyVaryingRV (Z 0) P α) (hα : 2 < α)
    {β : ℤ → ℕ → ℝ} {L B δ τ : ℝ} (hL : 0 < L) (hB : 0 < B) (hδ : 0 < δ) (hτ : 0 < τ)
    (hβ_sum : ∀ n : ℕ, 1 ≤ n →
      Summable (fun i : ℤ ↦ |β i n|) ∧ (∑' i : ℤ, |β i n|) ≤ (n : ℝ) * L)
    (hβ_bdd : ∀ i n, |β i n| ≤ B) :
    ∀ᶠ n : ℕ in atTop,
      P.real {ω | (n : ℝ) * δ < |∑' i : ℤ, Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * τ}
          (fun ω' ↦ β i n * Z i ω') ω|} ≤
        ((∫ ω, (Z 0 ω) ^ 2 ∂P) * (∑' i : ℤ, (β i n) ^ 2) / ((n : ℝ) ^ 2 * τ * δ)) ^
          (δ / (8 * τ)) ∧
      ((∃ i : ℤ, β i n ≠ 0) →
        P.real {ω | (n : ℝ) * δ < |∑' i : ℤ, Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * τ}
            (fun ω' ↦ β i n * Z i ω') ω|} ≤
          (((n : ℝ) ^ 2 * τ * δ) / ((∫ ω, (Z 0 ω) ^ 2 ∂P) * ∑' i : ℤ, (β i n) ^ 2)) ^
            (-δ / (8 * τ))) := by
  have hσ2_pos := integral_sq_pos_of_isRegularlyVaryingRV hrv (h_ident 0).aemeasurable_snd hα
  filter_upwards [eventually_ge_atTop 1,
    hrv.measureReal_tsum_trunc_gt_le_of_two_lt h_indep h_ident hmean0 hα hL hB hδ hτ hβ_sum
      hβ_bdd] with n hn htr
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  refine ⟨htr, fun hne ↦ htr.trans_eq ?_⟩
  have hsum_sq : Summable fun i : ℤ ↦ (β i n) ^ 2 :=
    (summable_abs_rpow_bound one_le_two (fun i ↦ hβ_bdd i n) (hβ_sum n hn).1).1.congr
      fun i ↦ by rw [Real.rpow_two, sq_abs]
  exact rpow_div_eq_rpow_neg_div (by positivity)
    (mul_pos hσ2_pos (tsum_sq_pos_of_exists_ne_zero hsum_sq hne))

/-- **Repaired full weighted $\mathbb{Z}$-series concentration ($\alpha > 2$)**: under i.i.d.
centered innovations regularly varying of index $\alpha > 2$ and $|\beta_{i, n}| \le B$ with
$\sum_i |\beta_{i, n}| \le n L$, $\sum_i \beta_{i, n} Z_i$ converges a.s. and both bounds hold. -/
theorem wlln_bounded_full_of_gt_two [IsProbabilityMeasure P] {Z : ℤ → Ω → ℝ}
    (h_indep : iIndepFun Z P) (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    (hmean0 : P[Z 0] = 0) {α : ℝ} (hrv : IsRegularlyVaryingRV (Z 0) P α) (hα : 2 < α)
    {β : ℤ → ℕ → ℝ} {L B δ τ ε : ℝ} (hL : 0 < L) (hB : 0 < B) (hδ : 0 < δ) (hτ : 0 < τ)
    (hε : ε ∈ Set.Ioc 0 1)
    (hβ_sum : ∀ n : ℕ, 1 ≤ n →
      Summable (fun i : ℤ ↦ |β i n|) ∧ (∑' i : ℤ, |β i n|) ≤ (n : ℝ) * L)
    (hβ_bdd : ∀ i n, |β i n| ≤ B) :
    (∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, Summable fun i : ℤ ↦ β i n * Z i ω) ∧
      (∀ n : ℕ, 1 ≤ n → Summable fun i : ℤ ↦ |β i n| ^ (α - ε)) ∧ ∀ᶠ n : ℕ in atTop,
        P.real {ω | (n : ℝ) * δ < |∑' i : ℤ, β i n * Z i ω|} ≤
          ((∫ ω, (Z 0 ω) ^ 2 ∂P) * (∑' i : ℤ, (β i n) ^ 2) / ((n : ℝ) ^ 2 * τ * δ)) ^
              (δ / (8 * τ)) +
            2 * B ^ (-α + ε) * P.real {ω | (n : ℝ) * τ / B < |Z 0 ω|} *
              ∑' i : ℤ, |β i n| ^ (α - ε) ∧
        ((∃ i : ℤ, β i n ≠ 0) →
          P.real {ω | (n : ℝ) * δ < |∑' i : ℤ, β i n * Z i ω|} ≤
            (((n : ℝ) ^ 2 * τ * δ) / ((∫ ω, (Z 0 ω) ^ 2 ∂P) * ∑' i : ℤ, (β i n) ^ 2)) ^
                (-δ / (8 * τ)) +
              2 * B ^ (-α + ε) * P.real {ω | (n : ℝ) * τ / B < |Z 0 ω|} *
                ∑' i : ℤ, |β i n| ^ (α - ε)) := by
  have hint0 := hrv.integrable (h_ident 0).aemeasurable_snd (one_lt_two.trans hα)
  have hae_sum : ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, Summable fun i : ℤ ↦ β i n * Z i ω := fun n hn ↦
    (ae_summable_abs_mul_of_identDistrib h_ident hint0 (hβ_sum n hn).1).mono fun _ hω ↦ hω.of_abs
  have hβ_ε : ∀ n : ℕ, 1 ≤ n → Summable fun i : ℤ ↦ |β i n| ^ (α - ε) := fun n hn ↦
    (summable_abs_rpow_bound (p := α - ε) (by linarith [hε.2]) (fun i ↦ hβ_bdd i n)
      (hβ_sum n hn).1).1
  have hσ2_pos := integral_sq_pos_of_isRegularlyVaryingRV hrv (h_ident 0).aemeasurable_snd hα
  refine ⟨hae_sum, hβ_ε, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    hrv.measureReal_tsum_gt_le_of_two_lt h_indep h_ident hmean0 hα hL hB hδ hτ hε.1
      (by linarith [hε.2]) hβ_sum hβ_bdd] with n hn hfull
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  refine ⟨hfull, fun hne ↦ hfull.trans_eq ?_⟩
  have hsum_sq : Summable fun i : ℤ ↦ (β i n) ^ 2 :=
    (summable_abs_rpow_bound one_le_two (fun i ↦ hβ_bdd i n) (hβ_sum n hn).1).1.congr
      fun i ↦ by rw [Real.rpow_two, sq_abs]
  rw [rpow_div_eq_rpow_neg_div (by positivity)
    (mul_pos hσ2_pos (tsum_sq_pos_of_exists_ne_zero hsum_sq hne))]

/-- **Repaired truncated and full weighted $\mathbb{Z}$-series concentration ($1 < \alpha \le 2$)**:
there exists a Borel measurable $g : \mathbb{R} \to \mathbb{R}$ regularly varying of index
$2 - \alpha$ such that whenever $\sum_i |\beta_{i, n}|^{\alpha - \varepsilon} < \infty$, both the
truncated and full weighted-series tail bounds hold simultaneously eventually in $n$. -/
theorem wlln_bounded_of_le_two [IsProbabilityMeasure P] {Z : ℤ → Ω → ℝ}
    (h_indep : iIndepFun Z P) (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    (hmean0 : P[Z 0] = 0) {α : ℝ} (hrv : IsRegularlyVaryingRV (Z 0) P α)
    (hα1 : 1 < α) (hα2 : α ≤ 2) :
    ∃ g : ℝ → ℝ, Measurable g ∧ Asymptotics.IsRegularlyVarying g (2 - α) ∧
      ∀ {β : ℤ → ℕ → ℝ} {L B δ τ ε : ℝ}, 0 < L → 0 < B → 0 < δ → 0 < τ → ε ∈ Set.Ioc 0 1 →
        (∀ n : ℕ, 1 ≤ n → Summable (fun i : ℤ ↦ |β i n|) ∧ (∑' i : ℤ, |β i n|) ≤ (n : ℝ) * L) →
        (∀ i n, |β i n| ≤ B) → (∀ n : ℕ, 1 ≤ n → Summable fun i : ℤ ↦ |β i n| ^ (α - ε)) →
        (∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, Summable fun i : ℤ ↦ β i n * Z i ω) ∧ ∀ᶠ n : ℕ in atTop,
          P.real {ω | (n : ℝ) * δ < |∑' i : ℤ,
              Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * τ} (fun ω' ↦ β i n * Z i ω') ω|} ≤
            (g ((n : ℝ) * τ / B) * (∑' i : ℤ, |β i n| ^ (α - ε)) /
              ((n : ℝ) ^ 2 * τ * δ * B ^ (α - 2 - ε))) ^ (δ / (8 * τ)) ∧
          ((∃ i : ℤ, β i n ≠ 0) →
            P.real {ω | (n : ℝ) * δ < |∑' i : ℤ, Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * τ}
                (fun ω' ↦ β i n * Z i ω') ω|} ≤
              (((n : ℝ) ^ 2 * τ * δ * B ^ (α - 2 - ε)) /
                (g ((n : ℝ) * τ / B) * ∑' i : ℤ, |β i n| ^ (α - ε))) ^ (-δ / (8 * τ))) ∧
          P.real {ω | (n : ℝ) * δ < |∑' i : ℤ, β i n * Z i ω|} ≤
            (g ((n : ℝ) * τ / B) * (∑' i : ℤ, |β i n| ^ (α - ε)) /
                ((n : ℝ) ^ 2 * τ * δ * B ^ (α - 2 - ε))) ^ (δ / (8 * τ)) +
              2 * B ^ (-α + ε) * P.real {ω | (n : ℝ) * τ / B < |Z 0 ω|} *
                ∑' i : ℤ, |β i n| ^ (α - ε) ∧
          ((∃ i : ℤ, β i n ≠ 0) → P.real {ω | (n : ℝ) * δ < |∑' i : ℤ, β i n * Z i ω|} ≤
            (((n : ℝ) ^ 2 * τ * δ * B ^ (α - 2 - ε)) /
                (g ((n : ℝ) * τ / B) * ∑' i : ℤ, |β i n| ^ (α - ε))) ^ (-δ / (8 * τ)) +
              2 * B ^ (-α + ε) * P.real {ω | (n : ℝ) * τ / B < |Z 0 ω|} *
                ∑' i : ℤ, |β i n| ^ (α - ε)) := by
  have hint0 : Integrable (Z 0) P := hrv.integrable (h_ident 0).aemeasurable_snd hα1
  obtain ⟨g₁, hg₁_meas, hg₁_rv, hg₁_tr⟩ :=
    hrv.exists_measureReal_tsum_trunc_gt_le_of_le_two h_indep h_ident hmean0 hα1 hα2
  obtain ⟨g₂, hg₂_meas, hg₂_rv, hg₂_full⟩ :=
    hrv.exists_measureReal_tsum_gt_le_of_le_two h_indep h_ident hmean0 hα1 hα2
  let g : ℝ → ℝ := fun u ↦ g₁ u + g₂ u
  refine ⟨g, hg₁_meas.add hg₂_meas, hg₁_rv.add hg₂_rv, ?_⟩
  intro β L B δ τ ε hL hB hδ hτ hε hβ_sum hβ_bdd hβ_ε
  have hu_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * τ / B) atTop atTop :=
    ((tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop).atTop_mul_const hτ)
      |>.atTop_div_const hB
  refine ⟨fun n hn ↦ (ae_summable_abs_mul_of_identDistrib h_ident hint0 (hβ_sum n hn).1).mono
    fun _ hω ↦ hω.of_abs, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hu_top.eventually hg₁_rv.eventually_pos,
    hu_top.eventually hg₂_rv.eventually_pos, hg₁_tr hL hB hδ hτ hε hβ_sum hβ_bdd hβ_ε,
    hg₂_full hL hB hδ hτ hε hβ_sum hβ_bdd hβ_ε] with n hn hg₁_pos hg₂_pos htr hfull
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hS_nn : 0 ≤ ∑' i : ℤ, |β i n| ^ (α - ε) :=
    tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hA_pos : 0 < (n : ℝ) ^ 2 * τ * δ * B ^ (α - 2 - ε) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos hB _)
  have hg_pos : 0 < g ((n : ℝ) * τ / B) := add_pos hg₁_pos hg₂_pos
  have hrpow_mono : ∀ {v : ℝ}, 0 ≤ v → v ≤ g ((n : ℝ) * τ / B) →
      (v * (∑' i : ℤ, |β i n| ^ (α - ε)) / ((n : ℝ) ^ 2 * τ * δ * B ^ (α - 2 - ε))) ^
          (δ / (8 * τ)) ≤
        (g ((n : ℝ) * τ / B) * (∑' i : ℤ, |β i n| ^ (α - ε)) /
          ((n : ℝ) ^ 2 * τ * δ * B ^ (α - 2 - ε))) ^ (δ / (8 * τ)) :=
    fun hv hvg ↦ Real.rpow_le_rpow (div_nonneg (mul_nonneg hv hS_nn) hA_pos.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hvg hS_nn) hA_pos.le) (by positivity)
  have htr_g := htr.trans (hrpow_mono hg₁_pos.le (by dsimp only [g]; linarith))
  have hfull_g := hfull.trans (add_le_add (hrpow_mono hg₂_pos.le (by dsimp only [g]; linarith))
    le_rfl)
  have hpos_v : (∃ i : ℤ, β i n ≠ 0) → 0 < g ((n : ℝ) * τ / B) * ∑' i : ℤ, |β i n| ^ (α - ε) :=
    fun hne ↦ mul_pos hg_pos (tsum_rpow_abs_pos_of_exists_ne_zero (hβ_ε n hn) hne)
  exact ⟨htr_g, fun hne ↦ htr_g.trans_eq (rpow_div_eq_rpow_neg_div hA_pos (hpos_v hne)),
    hfull_g, fun hne ↦ hfull_g.trans_eq (by rw [rpow_div_eq_rpow_neg_div hA_pos (hpos_v hne)])⟩

/-- **Unconditional real weighted $\mathbb{Z}$-series concentration ($1 < \alpha \le 2$,
$\varepsilon \in (0, \min(1, \alpha - 1)]$)**: when $\varepsilon \le \alpha - 1$,
$\sum_i |\beta_{i, n}|^{\alpha - \varepsilon} < \infty$ follows from $|\beta_{i, n}| \le B$ and
$\sum_i |\beta_{i, n}| < \infty$. -/
theorem wlln_bounded_of_le_two_of_le_sub_one [IsProbabilityMeasure P] {Z : ℤ → Ω → ℝ}
    (h_indep : iIndepFun Z P) (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    (hmean0 : P[Z 0] = 0) {α : ℝ} (hrv : IsRegularlyVaryingRV (Z 0) P α)
    (hα1 : 1 < α) (hα2 : α ≤ 2) :
    ∃ g : ℝ → ℝ, Measurable g ∧ Asymptotics.IsRegularlyVarying g (2 - α) ∧
      ∀ {β : ℤ → ℕ → ℝ} {L B δ τ ε : ℝ}, 0 < L → 0 < B → 0 < δ → 0 < τ →
        ε ∈ Set.Ioc 0 (min 1 (α - 1)) →
        (∀ n : ℕ, 1 ≤ n → Summable (fun i : ℤ ↦ |β i n|) ∧ (∑' i : ℤ, |β i n|) ≤ (n : ℝ) * L) →
        (∀ i n, |β i n| ≤ B) →
        (∀ n : ℕ, 1 ≤ n → Summable fun i : ℤ ↦ |β i n| ^ (α - ε)) ∧
          (∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, Summable fun i : ℤ ↦ β i n * Z i ω) ∧ ∀ᶠ n : ℕ in atTop,
            P.real {ω | (n : ℝ) * δ < |∑' i : ℤ,
                Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * τ}
                  (fun ω' ↦ β i n * Z i ω') ω|} ≤
              (g ((n : ℝ) * τ / B) * (∑' i : ℤ, |β i n| ^ (α - ε)) /
                ((n : ℝ) ^ 2 * τ * δ * B ^ (α - 2 - ε))) ^ (δ / (8 * τ)) ∧
            ((∃ i : ℤ, β i n ≠ 0) → P.real {ω | (n : ℝ) * δ < |∑' i : ℤ,
                Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * τ}
                  (fun ω' ↦ β i n * Z i ω') ω|} ≤
              (((n : ℝ) ^ 2 * τ * δ * B ^ (α - 2 - ε)) /
                (g ((n : ℝ) * τ / B) * ∑' i : ℤ, |β i n| ^ (α - ε))) ^ (-δ / (8 * τ))) ∧
            P.real {ω | (n : ℝ) * δ < |∑' i : ℤ, β i n * Z i ω|} ≤
              (g ((n : ℝ) * τ / B) * (∑' i : ℤ, |β i n| ^ (α - ε)) /
                  ((n : ℝ) ^ 2 * τ * δ * B ^ (α - 2 - ε))) ^ (δ / (8 * τ)) +
                2 * B ^ (-α + ε) * P.real {ω | (n : ℝ) * τ / B < |Z 0 ω|} *
                  ∑' i : ℤ, |β i n| ^ (α - ε) ∧
            ((∃ i : ℤ, β i n ≠ 0) → P.real {ω | (n : ℝ) * δ < |∑' i : ℤ, β i n * Z i ω|} ≤
              (((n : ℝ) ^ 2 * τ * δ * B ^ (α - 2 - ε)) /
                  (g ((n : ℝ) * τ / B) * ∑' i : ℤ, |β i n| ^ (α - ε))) ^ (-δ / (8 * τ)) +
                2 * B ^ (-α + ε) * P.real {ω | (n : ℝ) * τ / B < |Z 0 ω|} *
                  ∑' i : ℤ, |β i n| ^ (α - ε)) := by
  obtain ⟨g, hg_meas, hg_rv, hg_spec⟩ := wlln_bounded_of_le_two h_indep h_ident hmean0 hrv hα1 hα2
  refine ⟨g, hg_meas, hg_rv, fun {β L B δ τ ε} hL hB hδ hτ hε hβ_sum hβ_bdd ↦ ?_⟩
  have hε_sub : ε ≤ α - 1 := hε.2.trans (min_le_right 1 (α - 1))
  have hβ_ε : ∀ n : ℕ, 1 ≤ n → Summable fun i : ℤ ↦ |β i n| ^ (α - ε) := fun n hn ↦
    (summable_abs_rpow_bound (p := α - ε) (by linarith) (fun i ↦ hβ_bdd i n) (hβ_sum n hn).1).1
  exact ⟨hβ_ε, hg_spec hL hB hδ hτ ⟨hε.1, hε.2.trans (min_le_left 1 (α - 1))⟩ hβ_sum hβ_bdd hβ_ε⟩

/-- In `ℝ≥0∞`, whenever $0 < A < \infty$, $(V / A)^{\delta / (8 \tau)}$ equals
$(A / V)^{-\delta / (8 \tau)}$ unconditionally for every $V \in [0, \infty]$. -/
theorem ennreal_rpow_div_eq_rpow_neg_div {A V : ℝ≥0∞} {δ τ : ℝ} (hA0 : A ≠ 0) (hAtop : A ≠ ⊤) :
    (V / A) ^ (δ / (8 * τ)) = (A / V) ^ (-δ / (8 * τ)) := by
  rw [neg_div, ENNReal.rpow_neg, ← ENNReal.inv_rpow, ENNReal.inv_div (Or.inr hAtop) (Or.inr hA0)]

private lemma tsum_ofReal_eq_top_of_not_summable {ι : Type*} {f : ι → ℝ}
    (hf_nn : ∀ i, 0 ≤ f i) (hf : ¬ Summable f) : (∑' i : ι, ENNReal.ofReal (f i)) = ⊤ := by
  by_contra hne
  exact hf ((NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne)).congr
    fun i ↦ Real.coe_toNNReal (f i) (hf_nn i))

private lemma ofReal_rpow_tsum_eq {v A δ τ : ℝ} {f : ℤ → ℝ}
    (hv : 0 ≤ v) (hf_nn : ∀ i, 0 ≤ f i) (hf : Summable f) (hA : 0 < A) (hδ : 0 < δ) (hτ : 0 < τ) :
    ENNReal.ofReal ((v * (∑' i : ℤ, f i) / A) ^ (δ / (8 * τ))) =
      (ENNReal.ofReal A /
        (ENNReal.ofReal v * ∑' i : ℤ, ENNReal.ofReal (f i))) ^ (-δ / (8 * τ)) := by
  rw [← ennreal_rpow_div_eq_rpow_neg_div (ENNReal.ofReal_pos.mpr hA).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_rpow_of_nonneg (div_nonneg (mul_nonneg hv (tsum_nonneg hf_nn)) hA.le)
      (by positivity), ENNReal.ofReal_div_of_pos hA, ENNReal.ofReal_mul hv,
    ENNReal.ofReal_tsum_of_nonneg hf_nn hf]

private lemma measure_le_ennreal_rpow [IsFiniteMeasure P] {s : Set Ω} {v A δ τ : ℝ} {f : ℤ → ℝ}
    (hv : 0 ≤ v) (hf_nn : ∀ i, 0 ≤ f i) (hf : Summable f) (hA : 0 < A) (hδ : 0 < δ) (hτ : 0 < τ)
    (hle : P.real s ≤ (v * (∑' i : ℤ, f i) / A) ^ (δ / (8 * τ))) :
    P s ≤ (ENNReal.ofReal A /
      (ENNReal.ofReal v * ∑' i : ℤ, ENNReal.ofReal (f i))) ^ (-δ / (8 * τ)) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top P s), ← measureReal_def]
  exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ofReal_rpow_tsum_eq hv hf_nn hf hA hδ hτ)

private lemma measure_le_ennreal_rpow_add_tail [IsFiniteMeasure P] {s t : Set Ω}
    {v A δ τ B α ε : ℝ} {f f' : ℤ → ℝ} (hv : 0 ≤ v) (hf_nn : ∀ i, 0 ≤ f i) (hf : Summable f)
    (hf'_nn : ∀ i, 0 ≤ f' i) (hf' : Summable f') (hA : 0 < A) (hB : 0 < B) (hδ : 0 < δ)
    (hτ : 0 < τ) (hle : P.real s ≤ (v * (∑' i : ℤ, f i) / A) ^ (δ / (8 * τ)) +
      2 * B ^ (-α + ε) * P.real t * ∑' i : ℤ, f' i) :
    P s ≤ (ENNReal.ofReal A /
        (ENNReal.ofReal v * ∑' i : ℤ, ENNReal.ofReal (f i))) ^ (-δ / (8 * τ)) +
      2 * ENNReal.ofReal (B ^ (-α + ε)) * P t * ∑' i : ℤ, ENNReal.ofReal (f' i) := by
  have hB_nn : 0 ≤ B ^ (-α + ε) := Real.rpow_nonneg hB.le _
  rw [← ENNReal.ofReal_toReal (measure_ne_top P s), ← measureReal_def]
  refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
  rw [ENNReal.ofReal_add (Real.rpow_nonneg (div_nonneg (mul_nonneg hv (tsum_nonneg hf_nn))
      hA.le) _) (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hB_nn) measureReal_nonneg)
      (tsum_nonneg hf'_nn)), ofReal_rpow_tsum_eq hv hf_nn hf hA hδ hτ,
    ENNReal.ofReal_mul (mul_nonneg (mul_nonneg zero_le_two hB_nn) measureReal_nonneg),
    ENNReal.ofReal_mul (mul_nonneg zero_le_two hB_nn), ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P t),
    ENNReal.ofReal_tsum_of_nonneg hf'_nn hf']

private lemma wlln_le_two_ennreal_both [IsProbabilityMeasure P] {Z : ℤ → Ω → ℝ}
    (h_indep : iIndepFun Z P) (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    (hmean0 : P[Z 0] = 0) {α : ℝ} (hrv : IsRegularlyVaryingRV (Z 0) P α)
    (hα1 : 1 < α) (hα2 : α ≤ 2) :
    ∃ g : ℝ → ℝ, Measurable g ∧ Asymptotics.IsRegularlyVarying g (2 - α) ∧
      ∀ {β : ℤ → ℕ → ℝ} {L B δ τ ε : ℝ}, 0 < L → 0 < B → 0 < δ → 0 < τ → ε ∈ Set.Ioc 0 1 →
        (∀ n : ℕ, 1 ≤ n → Summable (fun i : ℤ ↦ |β i n|) ∧ (∑' i : ℤ, |β i n|) ≤ (n : ℝ) * L) →
        (∀ i n, |β i n| ≤ B) →
        (∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, Summable fun i : ℤ ↦ β i n * Z i ω) ∧ ∀ᶠ n : ℕ in atTop,
          P {ω | (n : ℝ) * δ < |∑' i : ℤ, Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * τ}
              (fun ω' ↦ β i n * Z i ω') ω|} ≤
            (ENNReal.ofReal ((n : ℝ) ^ 2 * τ * δ * B ^ (α - 2 - ε)) /
              (ENNReal.ofReal (g ((n : ℝ) * τ / B)) *
                ∑' i : ℤ, ENNReal.ofReal (|β i n| ^ (α - ε)))) ^ (-δ / (8 * τ)) ∧
          P {ω | (n : ℝ) * δ < |∑' i : ℤ, β i n * Z i ω|} ≤
            (ENNReal.ofReal ((n : ℝ) ^ 2 * τ * δ * B ^ (α - 2 - ε)) /
                (ENNReal.ofReal (g ((n : ℝ) * τ / B)) *
                  ∑' i : ℤ, ENNReal.ofReal (|β i n| ^ (α - ε)))) ^ (-δ / (8 * τ)) +
              2 * ENNReal.ofReal (B ^ (-α + ε)) * P {ω | (n : ℝ) * τ / B < |Z 0 ω|} *
                ∑' i : ℤ, ENNReal.ofReal (|β i n| ^ (α - ε)) := by
  classical
  have hint0 : Integrable (Z 0) P := hrv.integrable (h_ident 0).aemeasurable_snd hα1
  obtain ⟨g, hg_m, hg_rv, hg⟩ := wlln_bounded_of_le_two h_indep h_ident hmean0 hrv hα1 hα2
  refine ⟨g, hg_m, hg_rv, fun {β L B δ τ ε} hL hB hδ hτ hε hβ_sum hβ_bdd ↦ ?_⟩
  let β' : ℤ → ℕ → ℝ := fun i n ↦ if Summable (fun j : ℤ ↦ |β j n| ^ (α - ε)) then β i n else 0
  have hβ'_sum : ∀ n : ℕ, 1 ≤ n →
      Summable (fun i : ℤ ↦ |β' i n|) ∧ (∑' i : ℤ, |β' i n|) ≤ (n : ℝ) * L := fun n hn ↦ by
    dsimp only [β']; split_ifs; · exact hβ_sum n hn
    exact ⟨summable_zero.congr fun _ ↦ abs_zero.symm,
      by rw [tsum_congr fun _ ↦ abs_zero, tsum_zero]; positivity⟩
  have hβ'_bdd : ∀ i n, |β' i n| ≤ B := fun i n ↦ by
    dsimp only [β']; split_ifs; · exact hβ_bdd i n
    rw [abs_zero]; exact hB.le
  have hβ'_ε : ∀ n : ℕ, 1 ≤ n → Summable fun i : ℤ ↦ |β' i n| ^ (α - ε) := fun n _ ↦ by
    dsimp only [β']; split_ifs with hs; · exact hs
    exact summable_zero.congr fun _ ↦ by rw [abs_zero, Real.zero_rpow (by linarith [hε.2])]
  have hu_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * τ / B) atTop atTop :=
    ((tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop).atTop_mul_const hτ)
      |>.atTop_div_const hB
  refine ⟨fun n hn ↦ (ae_summable_abs_mul_of_identDistrib h_ident hint0 (hβ_sum n hn).1).mono
    fun _ hω ↦ hω.of_abs, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hu_top.eventually hg_rv.eventually_pos,
    (hg hL hB hδ hτ hε hβ'_sum hβ'_bdd hβ'_ε).2] with n hn hg_pos ⟨htr', _, hfull', _⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hA_pos : 0 < (n : ℝ) ^ 2 * τ * δ * B ^ (α - 2 - ε) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos hB _)
  by_cases hs : Summable fun i : ℤ ↦ |β i n| ^ (α - ε)
  · have hβ'_eq : ∀ i, β' i n = β i n := fun i ↦ by dsimp only [β']; split_ifs; rfl
    simp only [hβ'_eq] at htr' hfull'
    have hf_nn : ∀ i : ℤ, 0 ≤ |β i n| ^ (α - ε) := fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    exact ⟨measure_le_ennreal_rpow hg_pos.le hf_nn hs hA_pos hδ hτ htr',
      measure_le_ennreal_rpow_add_tail hg_pos.le hf_nn hs hf_nn hs hA_pos hB hδ hτ hfull'⟩
  · have hrpow_top : (ENNReal.ofReal ((n : ℝ) ^ 2 * τ * δ * B ^ (α - 2 - ε)) /
        (ENNReal.ofReal (g ((n : ℝ) * τ / B)) *
          ∑' i : ℤ, ENNReal.ofReal (|β i n| ^ (α - ε)))) ^ (-δ / (8 * τ)) = ⊤ := by
      rw [← ennreal_rpow_div_eq_rpow_neg_div (ENNReal.ofReal_pos.mpr hA_pos).ne'
        ENNReal.ofReal_ne_top, tsum_ofReal_eq_top_of_not_summable
        (fun _ : ℤ ↦ Real.rpow_nonneg (abs_nonneg _) _) hs,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hg_pos).ne',
        ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, ENNReal.top_rpow_of_pos (by positivity)]
    exact ⟨hrpow_top ▸ le_top, by rw [hrpow_top, top_add]; exact le_top⟩

/-- **Unconditional `ℝ≥0∞`-valued truncated weighted $\mathbb{Z}$-series concentration**: for i.i.d.
centered innovations regularly varying of index $\alpha > 1$ and uniformly bounded $\ell^1$ weight
arrays $(\beta_{i, n})$, the truncated tail bound holds across $\alpha > 2$ and $1 < \alpha \le 2$
without extra summability or nonvanishing-weight hypotheses. -/
theorem wlln_bounded_part_a_ennreal [IsProbabilityMeasure P] {Z : ℤ → Ω → ℝ}
    (h_indep : iIndepFun Z P) (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    (hmean0 : P[Z 0] = 0) {α : ℝ} (hrv : IsRegularlyVaryingRV (Z 0) P α) (hα : 1 < α) :
    (2 < α → ∀ {β : ℤ → ℕ → ℝ} {L B δ τ : ℝ}, 0 < L → 0 < B → 0 < δ → 0 < τ →
      (∀ n : ℕ, 1 ≤ n → Summable (fun i : ℤ ↦ |β i n|) ∧ (∑' i : ℤ, |β i n|) ≤ (n : ℝ) * L) →
      (∀ i n, |β i n| ≤ B) → ∀ᶠ n : ℕ in atTop,
        P {ω | (n : ℝ) * δ < |∑' i : ℤ, Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * τ}
            (fun ω' ↦ β i n * Z i ω') ω|} ≤
          (ENNReal.ofReal ((n : ℝ) ^ 2 * τ * δ) / (ENNReal.ofReal (∫ ω, (Z 0 ω) ^ 2 ∂P) *
            ∑' i : ℤ, ENNReal.ofReal ((β i n) ^ 2))) ^ (-δ / (8 * τ))) ∧
    (α ≤ 2 → ∃ g : ℝ → ℝ, Measurable g ∧ Asymptotics.IsRegularlyVarying g (2 - α) ∧
      ∀ {β : ℤ → ℕ → ℝ} {L B δ τ ε : ℝ}, 0 < L → 0 < B → 0 < δ → 0 < τ → ε ∈ Set.Ioc 0 1 →
        (∀ n : ℕ, 1 ≤ n → Summable (fun i : ℤ ↦ |β i n|) ∧ (∑' i : ℤ, |β i n|) ≤ (n : ℝ) * L) →
        (∀ i n, |β i n| ≤ B) → ∀ᶠ n : ℕ in atTop,
          P {ω | (n : ℝ) * δ < |∑' i : ℤ, Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * τ}
              (fun ω' ↦ β i n * Z i ω') ω|} ≤
            (ENNReal.ofReal ((n : ℝ) ^ 2 * τ * δ * B ^ (α - 2 - ε)) /
              (ENNReal.ofReal (g ((n : ℝ) * τ / B)) *
                ∑' i : ℤ, ENNReal.ofReal (|β i n| ^ (α - ε)))) ^ (-δ / (8 * τ))) := by
  refine ⟨fun hα2 {β L B δ τ} hL hB hδ hτ hβ_sum hβ_bdd ↦ ?_, fun hα2 ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop 1,
      wlln_bounded_trunc_of_gt_two h_indep h_ident hmean0 hrv hα2 hL hB hδ hτ hβ_sum hβ_bdd]
      with n hn ⟨htr, _⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
    have hsum_sq := (summable_abs_rpow_bound one_le_two (fun i ↦ hβ_bdd i n)
      (hβ_sum n hn).1).1.congr fun i ↦ by rw [Real.rpow_two, sq_abs]
    exact measure_le_ennreal_rpow (integral_nonneg fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
      hsum_sq (by positivity) hδ hτ htr
  · obtain ⟨g, hg_m, hg_rv, hg⟩ := wlln_le_two_ennreal_both h_indep h_ident hmean0 hrv hα hα2
    exact ⟨g, hg_m, hg_rv, fun hL hB hδ hτ hε hβ_sum hβ_bdd ↦
      (hg hL hB hδ hτ hε hβ_sum hβ_bdd).2.mono fun _ h ↦ h.1⟩

/-- **Unconditional `ℝ≥0∞`-valued full weighted $\mathbb{Z}$-series concentration**: for i.i.d.
centered innovations regularly varying of index $\alpha > 1$ and uniformly bounded $\ell^1$ weight
arrays $(\beta_{i, n})$, $\sum_i \beta_{i, n} Z_i$ converges a.s. for $n \ge 1$ and the full tail
bound holds across $\alpha > 2$ and $1 < \alpha \le 2$ without extra summability hypotheses. -/
theorem wlln_bounded_part_b_ennreal [IsProbabilityMeasure P] {Z : ℤ → Ω → ℝ}
    (h_indep : iIndepFun Z P) (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    (hmean0 : P[Z 0] = 0) {α : ℝ} (hrv : IsRegularlyVaryingRV (Z 0) P α) (hα : 1 < α) :
    (2 < α → ∀ {β : ℤ → ℕ → ℝ} {L B δ τ ε : ℝ}, 0 < L → 0 < B → 0 < δ → 0 < τ → ε ∈ Set.Ioc 0 1 →
      (∀ n : ℕ, 1 ≤ n → Summable (fun i : ℤ ↦ |β i n|) ∧ (∑' i : ℤ, |β i n|) ≤ (n : ℝ) * L) →
      (∀ i n, |β i n| ≤ B) →
      (∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, Summable fun i : ℤ ↦ β i n * Z i ω) ∧ ∀ᶠ n : ℕ in atTop,
        P {ω | (n : ℝ) * δ < |∑' i : ℤ, β i n * Z i ω|} ≤
          (ENNReal.ofReal ((n : ℝ) ^ 2 * τ * δ) / (ENNReal.ofReal (∫ ω, (Z 0 ω) ^ 2 ∂P) *
            ∑' i : ℤ, ENNReal.ofReal ((β i n) ^ 2))) ^ (-δ / (8 * τ)) +
            2 * ENNReal.ofReal (B ^ (-α + ε)) * P {ω | (n : ℝ) * τ / B < |Z 0 ω|} *
              ∑' i : ℤ, ENNReal.ofReal (|β i n| ^ (α - ε))) ∧
    (α ≤ 2 → ∃ g : ℝ → ℝ, Measurable g ∧ Asymptotics.IsRegularlyVarying g (2 - α) ∧
      ∀ {β : ℤ → ℕ → ℝ} {L B δ τ ε : ℝ}, 0 < L → 0 < B → 0 < δ → 0 < τ → ε ∈ Set.Ioc 0 1 →
        (∀ n : ℕ, 1 ≤ n → Summable (fun i : ℤ ↦ |β i n|) ∧ (∑' i : ℤ, |β i n|) ≤ (n : ℝ) * L) →
        (∀ i n, |β i n| ≤ B) →
        (∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, Summable fun i : ℤ ↦ β i n * Z i ω) ∧ ∀ᶠ n : ℕ in atTop,
          P {ω | (n : ℝ) * δ < |∑' i : ℤ, β i n * Z i ω|} ≤
            (ENNReal.ofReal ((n : ℝ) ^ 2 * τ * δ * B ^ (α - 2 - ε)) /
                (ENNReal.ofReal (g ((n : ℝ) * τ / B)) *
                  ∑' i : ℤ, ENNReal.ofReal (|β i n| ^ (α - ε)))) ^ (-δ / (8 * τ)) +
              2 * ENNReal.ofReal (B ^ (-α + ε)) * P {ω | (n : ℝ) * τ / B < |Z 0 ω|} *
                ∑' i : ℤ, ENNReal.ofReal (|β i n| ^ (α - ε))) := by
  refine ⟨fun hα2 {β L B δ τ ε} hL hB hδ hτ hε hβ_sum hβ_bdd ↦ ?_, fun hα2 ↦ ?_⟩
  · obtain ⟨hae, hβ_ε, hev⟩ :=
      wlln_bounded_full_of_gt_two h_indep h_ident hmean0 hrv hα2 hL hB hδ hτ hε hβ_sum hβ_bdd
    refine ⟨hae, ?_⟩
    filter_upwards [eventually_ge_atTop 1, hev] with n hn ⟨hfull, _⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
    have hsum_sq := (summable_abs_rpow_bound one_le_two (fun i ↦ hβ_bdd i n)
      (hβ_sum n hn).1).1.congr fun i ↦ by rw [Real.rpow_two, sq_abs]
    exact measure_le_ennreal_rpow_add_tail (integral_nonneg fun _ ↦ sq_nonneg _)
      (fun _ ↦ sq_nonneg _) hsum_sq (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (hβ_ε n hn)
      (by positivity) hB hδ hτ hfull
  · obtain ⟨g, hg_m, hg_rv, hg⟩ := wlln_le_two_ennreal_both h_indep h_ident hmean0 hrv hα hα2
    exact ⟨g, hg_m, hg_rv, fun hL hB hδ hτ hε hβ_sum hβ_bdd ↦
      ⟨(hg hL hB hδ hτ hε hβ_sum hβ_bdd).1, (hg hL hB hδ hτ hε hβ_sum hβ_bdd).2.mono fun _ h ↦ h.2⟩⟩

end RepairedWeightedSeries

end Papers.arxiv_2506_10256
