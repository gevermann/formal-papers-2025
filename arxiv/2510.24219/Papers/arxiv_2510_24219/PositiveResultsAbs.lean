module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Khartov, "Denseness in total
   variation and the class of rational-infinitely divisible distributions", arXiv:2510.24219,
   https://arxiv.org/abs/2510.24219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_24219.MainTools

import PaperLib.Probability.LevyProcess.QuasiInfinitelyDivisibleExt
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Group.Convolution.MeasureSupport
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Denseness in Total Variation for Absolutely Continuous Laws

Formalizes the first positive denseness theorem of Khartov (`arXiv:2510.24219`) and its global
corollary under standard Lean axioms:

1. `th_AbsTV`: for any subset `S ⊆ ℝ` with `(DFabsOn S).Nonempty` and any `τ > 0`, both
   `RIDabsOn (posTauNbh S τ)` and `RIDabsOn (negTauNbh S τ)` are dense in variation in `DFabsOn S`.
2. `co_th_AbsTV`: `RIDabs` is dense in variation in `DFabs`.

## Source correspondence

- `arXiv:2510.24219v2`, `\label{th_AbsTV}` (`DensenessQ_Arxiv_v2.tex`): `th_AbsTV`.
- `arXiv:2510.24219v2`, `\label{co_th_AbsTV}` (`DensenessQ_Arxiv_v2.tex`): `co_th_AbsTV`.
-/

public section

namespace Papers.arxiv_2510_24219

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory NNReal Pointwise

/-! ### Continuous Bernoulli mollifiers and $L^1$ convolution smoothing -/

private lemma conv_withDensity_left_real {F : ℝ → ℝ≥0∞} (hF : Measurable F) (ν : Measure ℝ)
    [SFinite ν] :
    (volume.withDensity F) ∗ ν = volume.withDensity fun z ↦ ∫⁻ y, F (z - y) ∂ν := by
  have hG_meas : Measurable fun z : ℝ ↦ ∫⁻ y, F (z - y) ∂ν :=
    (hF.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  have hinner_meas : Measurable fun x : ℝ ↦ ∫⁻ y, φ (x + y) ∂ν :=
    (hφ.comp (measurable_fst.add measurable_snd)).lintegral_prod_right'
  rw [Measure.lintegral_conv hφ, lintegral_withDensity_eq_lintegral_mul volume hF hinner_meas,
    lintegral_withDensity_eq_lintegral_mul volume hG_meas hφ]
  dsimp only [Pi.mul_apply]
  have hpull : ∀ x : ℝ, F x * ∫⁻ y, φ (x + y) ∂ν = ∫⁻ y, F x * φ (x + y) ∂ν := fun x ↦
    (lintegral_const_mul (F x) (hφ.comp (measurable_const.add measurable_id))).symm
  simp_rw [hpull]
  have hprod1 : Measurable fun p : ℝ × ℝ ↦ F p.1 * φ (p.1 + p.2) :=
    (hF.comp measurable_fst).mul (hφ.comp (measurable_fst.add measurable_snd))
  rw [lintegral_lintegral_swap hprod1.aemeasurable]
  have htrans : ∀ y : ℝ, ∫⁻ x : ℝ, F x * φ (x + y) = ∫⁻ z : ℝ, F (z - y) * φ z := fun y ↦ by
    rw [← lintegral_add_right_eq_self (fun z : ℝ ↦ F (z - y) * φ z) y]
    congr 1; ext x; simp
  simp_rw [htrans]
  have hprod2 : Measurable fun p : ℝ × ℝ ↦ F (p.2 - p.1) * φ p.2 :=
    (hF.comp (measurable_snd.sub measurable_fst)).mul (hφ.comp measurable_snd)
  rw [lintegral_lintegral_swap hprod2.aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  exact lintegral_mul_const (φ z) (hF.comp (measurable_const.sub measurable_id))

private noncomputable def scaledContBernoulli (s σ : ℝ) : ℝ → ℝ :=
  cdf ((continuousBernoulliMeasure (1 / 4 : ℝ)).map (fun x : ℝ ↦ s + σ * x))

private lemma scaledContBernoulli_mem_RID (s : ℝ) {σ : ℝ} (_hσ : 0 < σ) :
    scaledContBernoulli s σ ∈ RID := by
  have hq : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hq_ne : (1 / 4 : ℝ) ≠ 1 / 2 := by norm_num
  have hqid : IsConvQuasiInfinitelyDivisible
      ((continuousBernoulliMeasure (1 / 4 : ℝ)).map (fun x : ℝ ↦ s + σ * x)) :=
    (isQuasiInfinitelyDivisible_continuousBernoulliMeasure hq hq_ne).affineMap s σ
  let : IsProbabilityMeasure
      ((continuousBernoulliMeasure (1 / 4 : ℝ)).map (fun x : ℝ ↦ s + σ * x)) :=
    hqid.isProbabilityMeasure
  refine mem_RID_iff.mpr ⟨cdf_mem_DF _, ?_⟩
  rw [scaledContBernoulli, cdfMeasure_cdf]
  exact hqid

private lemma cdfMeasure_scaledContBernoulli (s : ℝ) {σ : ℝ} (_hσ : 0 < σ) :
    cdfMeasure (scaledContBernoulli s σ) =
      (continuousBernoulliMeasure (1 / 4 : ℝ)).map (fun x : ℝ ↦ s + σ * x) := by
  have hq : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hq_ne : (1 / 4 : ℝ) ≠ 1 / 2 := by norm_num
  let : IsProbabilityMeasure
      ((continuousBernoulliMeasure (1 / 4 : ℝ)).map (fun x : ℝ ↦ s + σ * x)) :=
    ((isQuasiInfinitelyDivisible_continuousBernoulliMeasure hq hq_ne).affineMap
      s σ).isProbabilityMeasure
  exact cdfMeasure_cdf _

private lemma support_continuousBernoulli_quarter :
    (continuousBernoulliMeasure (1 / 4 : ℝ)).support = Icc (0 : ℝ) 1 := by
  have hq : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hq_ne : (1 / 4 : ℝ) ≠ 1 / 2 := by norm_num
  have hmeas := measurable_continuousBernoulliPDFReal (1 / 4 : ℝ)
  have hnn := continuousBernoulliPDFReal_nonneg hq
  rw [continuousBernoulliMeasure_def (1 / 4 : ℝ)]
  refine Subset.antisymm ?_ ?_
  · refine Measure.support_subset_of_isClosed isClosed_Icc ?_
    rw [mem_ae_iff, withDensity_apply _ isClosed_Icc.measurableSet.compl,
      setLIntegral_eq_zero_iff isClosed_Icc.measurableSet.compl (hmeas.ennreal_ofReal)]
    refine ae_of_all _ fun x hx ↦ ?_
    rw [continuousBernoulliPDFReal_of_notMem_Icc (1 / 4 : ℝ) hx, ENNReal.ofReal_zero]
  · intro x hx
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
    have hinter_open : (Ioo (0 : ℝ) 1 ∩ Metric.ball x δ).Nonempty := by
      rcases eq_or_lt_of_le hx.1 with rfl | hx1
      · refine ⟨min (1 / 2) (δ / 2), ⟨by positivity, ?_⟩, ?_⟩
        · exact (min_le_left _ _).trans_lt (by norm_num)
        · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
          exact (min_le_right _ _).trans_lt (half_lt_self hδ)
      · rcases eq_or_lt_of_le hx.2 with rfl | hx2
        · refine ⟨max (1 / 2) (1 - δ / 2), ⟨?_, ?_⟩, ?_⟩
          · exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _)
          · exact max_lt (by norm_num) (by linarith)
          · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            refine ⟨?_, ?_⟩
            · have : 1 - δ / 2 ≤ max (1 / 2) (1 - δ / 2) := le_max_right _ _
              linarith
            · have : max (1 / 2) (1 - δ / 2) ≤ 1 := max_le (by norm_num) (by linarith)
              linarith
        · exact ⟨x, ⟨hx1, hx2⟩, Metric.mem_ball_self hδ⟩
    have hpos_vol : 0 < volume (Icc (0 : ℝ) 1 ∩ Metric.ball x δ) := by
      refine lt_of_lt_of_le ?_ (measure_mono (inter_subset_inter_left _ Ioo_subset_Icc_self))
      exact (isOpen_Ioo.inter Metric.isOpen_ball).measure_pos volume hinter_open
    refine lt_of_lt_of_le ?_ (measure_mono hball)
    rw [withDensity_apply _ Metric.isOpen_ball.measurableSet]
    refine (setLIntegral_pos_iff (hmeas.ennreal_ofReal)).mpr ?_
    refine lt_of_lt_of_le hpos_vol (measure_mono fun y ⟨hy1, hy2⟩ ↦ ⟨?_, hy2⟩)
    rw [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le,
      continuousBernoulliPDFReal_of_mem_Icc_of_ne_half hy1 hq_ne]
    have hlog : Real.log ((1 / 4 : ℝ) / (1 - 1 / 4)) < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    have hden : 2 * (1 / 4 : ℝ) - 1 < 0 := by norm_num
    have hcoef : 0 < Real.log ((1 / 4 : ℝ) / (1 - 1 / 4)) / (2 * (1 / 4 : ℝ) - 1) :=
      div_pos_of_neg_of_neg hlog hden
    exact mul_pos (mul_pos hcoef (Real.rpow_pos_of_pos (by norm_num) y))
      (Real.rpow_pos_of_pos (by norm_num) (1 - y))

private lemma cdfSupp_scaledContBernoulli (s : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    cdfSupp (scaledContBernoulli s σ) = Icc s (s + σ) := by
  have hq : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hq_ne : (1 / 4 : ℝ) ≠ 1 / 2 := by norm_num
  let : IsProbabilityMeasure
      ((continuousBernoulliMeasure (1 / 4 : ℝ)).map (fun x : ℝ ↦ s + σ * x)) :=
    ((isQuasiInfinitelyDivisible_continuousBernoulliMeasure hq hq_ne).affineMap
      s σ).isProbabilityMeasure
  let hhomeo : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ σ hσ.ne').trans (Homeomorph.addLeft s)
  have hfun : (fun x : ℝ ↦ s + σ * x) = (hhomeo : ℝ → ℝ) := funext fun x ↦ by
    simp [hhomeo]
  have hmem : scaledContBernoulli s σ ∈ DF := cdf_mem_DF _
  rw [cdfSupp_eq_support_cdfMeasure hmem, cdfMeasure_scaledContBernoulli s hσ, hfun,
    Measure.support_map_homeomorph, support_continuousBernoulli_quarter]
  ext y
  simp only [mem_image, mem_Icc, ← hfun]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hy0, hy1⟩
    refine ⟨(y - s) / σ, ⟨div_nonneg (sub_nonneg.mpr hy0) hσ.le, ?_⟩, ?_⟩
    · rw [div_le_one hσ]; linarith
    · field_simp [hσ.ne']; ring

private lemma cdfConv_density_and_totalVar_le {F G p : ℝ → ℝ} (_hF : F ∈ DF) (_hG : G ∈ DF)
    (hp_meas : Measurable p) (hp_nn : ∀ x, 0 ≤ p x) (hp_int : Integrable p volume)
    (hp_one : ∫ x, p x = 1) (hF_eq : ∀ x, F x = ∫ u in Iic x, p u) :
    cdfConv F G ∈ DFabs ∧
      totalVar (F - cdfConv F G) ≤ ∫ u, (∫ z, |p z - p (z - u)|) ∂(cdfMeasure G) := by
  let ν := cdfMeasure G
  have hμF : cdfMeasure F = volume.withDensity fun x ↦ ENNReal.ofReal (p x) :=
    (mem_DFabs_of_density hp_nn hp_int hp_one hF_eq).2
  let q_enn : ℝ → ℝ≥0∞ := fun z ↦ ∫⁻ u, ENNReal.ofReal (p (z - u)) ∂ν
  have hmeas_sub : Measurable fun a : ℝ × ℝ ↦ ENNReal.ofReal (p (a.1 - a.2)) :=
    (hp_meas.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  have hq_enn_meas : Measurable q_enn := hmeas_sub.lintegral_prod_right'
  have hconv_meas : cdfMeasure (cdfConv F G) = volume.withDensity q_enn := by
    rw [cdfMeasure_cdfConv, hμF, conv_withDensity_left_real hp_meas.ennreal_ofReal ν]
  have hlint_q : ∫⁻ z, q_enn z ∂volume = 1 := by
    dsimp only [q_enn]
    rw [lintegral_lintegral_swap hmeas_sub.aemeasurable]
    have htrans (u : ℝ) :
        ∫⁻ z, ENNReal.ofReal (p (z - u)) ∂volume = ENNReal.ofReal 1 := by
      rw [lintegral_sub_right_eq_self (fun z ↦ ENNReal.ofReal (p z)) u,
        ← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp_nn), hp_one]
    simp_rw [htrans, lintegral_const, measure_univ, mul_one, ENNReal.ofReal_one]
  have hq_lt_top : ∀ᵐ z ∂volume, q_enn z < ⊤ :=
    ae_lt_top hq_enn_meas (hlint_q ▸ ENNReal.one_ne_top)
  let q : ℝ → ℝ := fun z ↦ (q_enn z).toReal
  have hq_meas : Measurable q := hq_enn_meas.ennreal_toReal
  have hq_nn : ∀ z, 0 ≤ q z := fun _ ↦ ENNReal.toReal_nonneg
  have hq_int : Integrable q volume :=
    integrable_toReal_of_lintegral_ne_top hq_enn_meas.aemeasurable
      (hlint_q ▸ ENNReal.one_ne_top)
  have hq_one : ∫ z, q z = 1 := by
    rw [integral_toReal hq_enn_meas.aemeasurable hq_lt_top, hlint_q, ENNReal.toReal_one]
  have hwd_q : volume.withDensity (fun z ↦ ENNReal.ofReal (q z)) = cdfMeasure (cdfConv F G) := by
    rw [hconv_meas]
    refine withDensity_congr_ae ?_
    filter_upwards [hq_lt_top] with z hz
    exact ENNReal.ofReal_toReal hz.ne
  have hFG_eq : ∀ x, cdfConv F G x = ∫ z in Iic x, q z := fun x ↦ by
    rw [apply_eq_cdfMeasure_real_Iic (cdfConv_mem_DF F G), ← hwd_q, measureReal_def,
      withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hq_int.integrableOn (ae_of_all _ hq_nn),
      ENNReal.toReal_ofReal (integral_nonneg hq_nn)]
  have hFG_abs : cdfConv F G ∈ DFabs := (mem_DFabs_of_density hq_nn hq_int hq_one hFG_eq).1
  refine ⟨hFG_abs, ?_⟩
  rw [totalVar_sub_of_density hp_nn hq_nn hp_int hq_int hF_eq hFG_eq]
  have hae_bound : ∀ᵐ z ∂volume,
      ENNReal.ofReal |p z - q z| ≤ ∫⁻ u, ENNReal.ofReal |p z - p (z - u)| ∂ν := by
    filter_upwards [hq_lt_top] with z hz
    have hpu_int : Integrable (fun u ↦ p (z - u)) ν :=
      ⟨(hp_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable,
        by simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (hp_nn _)] using hz⟩
    have hqz_eq : q z = ∫ u, p (z - u) ∂ν := by
      dsimp only [q, q_enn]
      have hmeas_u : Measurable fun u ↦ ENNReal.ofReal (p (z - u)) :=
        (hp_meas.comp (measurable_const.sub measurable_id)).ennreal_ofReal
      rw [← integral_toReal hmeas_u.aemeasurable (ae_lt_top hmeas_u hz.ne)]
      exact integral_congr_ae (ae_of_all _ fun u ↦ ENNReal.toReal_ofReal (hp_nn (z - u)))
    have hpz_eq : p z = ∫ u, p z ∂ν := by simp
    have hdiff : p z - q z = ∫ u, (p z - p (z - u)) ∂ν := by
      rw [integral_sub (integrable_const (p z)) hpu_int, ← hpz_eq, ← hqz_eq]
    rw [hdiff]
    refine (ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs).trans_eq ?_
    exact ofReal_integral_eq_lintegral_ofReal ((integrable_const (p z)).sub hpu_int).norm
      (ae_of_all _ fun _ ↦ abs_nonneg _)
  have hmeas_diff : Measurable fun a : ℝ × ℝ ↦ ENNReal.ofReal |p a.1 - p (a.1 - a.2)| :=
    (continuous_abs.measurable.comp ((hp_meas.comp measurable_fst).sub
      (hp_meas.comp (measurable_fst.sub measurable_snd)))).ennreal_ofReal
  have hlint_le : ∫⁻ z, ENNReal.ofReal |p z - q z| ∂volume ≤
      ∫⁻ u, ENNReal.ofReal (∫ z, |p z - p (z - u)|) ∂ν := by
    calc ∫⁻ z, ENNReal.ofReal |p z - q z| ∂volume
        ≤ ∫⁻ z, (∫⁻ u, ENNReal.ofReal |p z - p (z - u)| ∂ν) ∂volume :=
          lintegral_mono_ae hae_bound
      _ = ∫⁻ u, (∫⁻ z, ENNReal.ofReal |p z - p (z - u)| ∂volume) ∂ν :=
          lintegral_lintegral_swap hmeas_diff.aemeasurable
      _ = ∫⁻ u, ENNReal.ofReal (∫ z, |p z - p (z - u)|) ∂ν := by
          refine lintegral_congr fun u ↦ ?_
          have hint_u : Integrable (fun z ↦ |p z - p (z - u)|) volume :=
            (hp_int.sub (hp_int.comp_sub_right u)).norm
          exact (ofReal_integral_eq_lintegral_ofReal hint_u
            (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
  have hΔ_int : Integrable (fun u ↦ ∫ z, |p z - p (z - u)|) ν := by
    refine Integrable.of_bound ?_ 2 (ae_of_all _ fun u ↦ ?_)
    · have hmeas_prod : Measurable fun a : ℝ × ℝ ↦ |p a.2 - p (a.2 - a.1)| :=
        continuous_abs.measurable.comp ((hp_meas.comp measurable_snd).sub
          (hp_meas.comp (measurable_snd.sub measurable_fst)))
      exact hmeas_prod.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
      have hint_u : Integrable (fun z ↦ |p z - p (z - u)|) volume :=
        (hp_int.sub (hp_int.comp_sub_right u)).norm
      calc ∫ z, |p z - p (z - u)|
          ≤ ∫ z, (p z + p (z - u)) := by
            refine integral_mono hint_u (hp_int.add (hp_int.comp_sub_right u)) fun z ↦ ?_
            calc |p z - p (z - u)| ≤ |p z| + |p (z - u)| := abs_sub _ _
              _ = p z + p (z - u) := by
                rw [abs_of_nonneg (hp_nn z), abs_of_nonneg (hp_nn (z - u))]
        _ = (∫ z, p z) + ∫ z, p (z - u) := integral_add hp_int (hp_int.comp_sub_right u)
        _ = 2 := by
            rw [integral_sub_right_eq_self p u, hp_one]; norm_num
  have hleft_eq : ENNReal.ofReal (∫ z, |p z - q z|) =
      ∫⁻ z, ENNReal.ofReal |p z - q z| ∂volume :=
    ofReal_integral_eq_lintegral_ofReal (hp_int.sub hq_int).norm
      (ae_of_all _ fun _ ↦ abs_nonneg _)
  have hright_eq : ENNReal.ofReal (∫ u, (∫ z, |p z - p (z - u)|) ∂ν) =
      ∫⁻ u, ENNReal.ofReal (∫ z, |p z - p (z - u)|) ∂ν :=
    ofReal_integral_eq_lintegral_ofReal hΔ_int
      (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff (p := ∫ z, |p z - q z|)
    (q := ∫ u, (∫ z, |p z - p (z - u)|) ∂ν)
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)).mp
    (hleft_eq ▸ hright_eq ▸ hlint_le)

private lemma exists_scaledContBernoulli_approx {F p : ℝ → ℝ} (hF : F ∈ DF)
    (hp_meas : Measurable p) (hp_nn : ∀ x, 0 ≤ p x) (hp_int : Integrable p volume)
    (hp_one : ∫ x, p x = 1) (hF_eq : ∀ x, F x = ∫ u in Iic x, p u)
    {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) (dir : Bool) :
    ∃ σ ∈ Ioo (0 : ℝ) τ,
      let s := if dir then (0 : ℝ) else -σ
      cdfConv F (scaledContBernoulli s σ) ∈ DFabs ∧
        totalVar (F - cdfConv F (scaledContBernoulli s σ)) < ε := by
  have htend_plus : Tendsto (fun u : ℝ ↦ ∫ z, ‖p (z - u) - p (z - 0)‖) (nhds 0) (nhds 0) :=
    hp_int.tendsto_integral_norm_translate_sub tendsto_id
  have htend : Tendsto (fun u : ℝ ↦ ∫ z, |p z - p (z - u)|) (nhds 0) (nhds 0) := by
    refine htend_plus.congr fun u ↦ ?_
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [sub_zero, Real.norm_eq_abs, abs_sub_comm]
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.tendsto_nhds_nhds.mp htend (ε / 2) (half_pos hε)
  let σ := min (τ / 2) (δ / 2)
  have hσ_pos : 0 < σ := lt_min (half_pos hτ) (half_pos hδ)
  have hσ_lt_τ : σ < τ := (min_le_left _ _).trans_lt (half_lt_self hτ)
  let s := if dir then (0 : ℝ) else -σ
  let B := scaledContBernoulli s σ
  have hB_df : B ∈ DF := cdf_mem_DF _
  obtain ⟨hFB_abs, hFB_le⟩ :=
    cdfConv_density_and_totalVar_le hF hB_df hp_meas hp_nn hp_int hp_one hF_eq
  refine ⟨σ, ⟨hσ_pos, hσ_lt_τ⟩, hFB_abs, ?_⟩
  have hae_supp : ∀ᵐ u ∂(cdfMeasure B), u ∈ Icc s (s + σ) := by
    rw [← cdfSupp_scaledContBernoulli s hσ_pos, cdfSupp_eq_support_cdfMeasure hB_df]
    exact Measure.support_mem_ae (μ := cdfMeasure B)
  have hae_le : ∀ᵐ u ∂(cdfMeasure B), (∫ z, |p z - p (z - u)|) ≤ ε / 2 := by
    filter_upwards [hae_supp] with u hu
    have hσ_half : σ < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    have hu_abs : |u| < δ := by
      cases dir <;> simp only [s, Bool.false_eq_true, ↓reduceIte, neg_add_cancel, mem_Icc] at hu
      · rw [abs_lt]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      · rw [abs_lt]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hdist := hδ_bound (by simpa [Real.dist_eq] using hu_abs)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hdist
    exact hdist.le
  have hint_Δ : Integrable (fun u ↦ ∫ z, |p z - p (z - u)|) (cdfMeasure B) := by
    refine Integrable.of_bound ?_ (ε / 2) (hae_le.mono fun u hu ↦ ?_)
    · have hmeas_prod : Measurable fun a : ℝ × ℝ ↦ |p a.2 - p (a.2 - a.1)| :=
        continuous_abs.measurable.comp ((hp_meas.comp measurable_snd).sub
          (hp_meas.comp (measurable_snd.sub measurable_fst)))
      exact hmeas_prod.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · rwa [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  calc totalVar (F - cdfConv F B)
      ≤ ∫ u, (∫ z, |p z - p (z - u)|) ∂(cdfMeasure B) := hFB_le
    _ ≤ ∫ _, (ε / 2) ∂(cdfMeasure B) :=
        integral_mono_ae hint_Δ (integrable_const _) hae_le
    _ = ε / 2 := by simp
    _ < ε := half_lt_self hε

/-! ### Truncated density approximation and support-neighborhood containment -/

private lemma exists_trunc_density_approx {F p : ℝ → ℝ} (hF : F ∈ DF)
    (hp_meas : Measurable p) (hp_nn : ∀ x, 0 ≤ p x) (hp_int : Integrable p volume)
    (hp_one : ∫ x, p x = 1) (hF_eq : ∀ x, F x = ∫ u in Iic x, p u)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (r c : ℝ) (F_ε : ℝ → ℝ),
      0 < r ∧ c ∈ Ioc (1 - ε) 1 ∧
      F_ε ∈ DFabs ∧
      (∀ x, F_ε x = ∫ u in Iic x, (c⁻¹ * (Icc (-r) r).indicator p u)) ∧
      cdfSupp F_ε ⊆ cdfSupp F ∩ Icc (-r) r ∧
      Bornology.IsBounded (cdfSupp F_ε) ∧
      (∃ γ ∈ cdfSupp F_ε, γ ≠ cext F_ε) ∧
      totalVar (F - c • F_ε) < ε := by
  let fn : ℕ → ℝ → ℝ := fun n ↦ (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator p
  have htend_n : Tendsto (fun n : ℕ ↦ ∫ x, fn n x) atTop (nhds (∫ x, p x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := p)
      (Eventually.of_forall fun n ↦ (hp_int.indicator measurableSet_Icc).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ ae_of_all _ fun x ↦ ?_) hp_int (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun y _ ↦ hp_nn y) x)]
      exact indicator_le_self' (fun y _ ↦ hp_nn y) x
    · obtain ⟨N, hN⟩ := exists_nat_gt |x|
      refine tendsto_atTop_nhds.mpr fun U hxU hU ↦ ⟨N, fun n hn ↦ ?_⟩
      have hx_mem : x ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
        have h1 : |x| ≤ (n : ℝ) + 1 :=
          hN.le.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))
        rw [abs_le] at h1
        exact h1
      dsimp only [fn]
      rw [indicator_of_mem hx_mem]
      exact hxU
  rw [hp_one] at htend_n
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (htend_n.eventually (Ioi_mem_nhds (by linarith : 1 - ε < 1)))
  let r : ℝ := (N : ℝ) + 1
  have hr : 0 < r := by positivity
  let c : ℝ := ∫ x, (Icc (-r) r).indicator p x
  have hc_gt : 1 - ε < c := hN N le_rfl
  have hc_le : c ≤ 1 := by
    rw [← hp_one]
    exact integral_mono (hp_int.indicator measurableSet_Icc) hp_int
      (indicator_le_self' fun y _ ↦ hp_nn y)
  have hc_pos : 0 < c := by linarith
  let p_ε : ℝ → ℝ := fun x ↦ c⁻¹ * (Icc (-r) r).indicator p x
  have hp_ε_meas : Measurable p_ε :=
    (hp_meas.indicator measurableSet_Icc).const_mul c⁻¹
  have hp_ε_nn : ∀ x, 0 ≤ p_ε x := fun x ↦
    mul_nonneg (inv_nonneg.mpr hc_pos.le) (indicator_nonneg (fun y _ ↦ hp_nn y) x)
  have hp_ε_int : Integrable p_ε volume := (hp_int.indicator measurableSet_Icc).const_mul c⁻¹
  have hp_ε_one : ∫ x, p_ε x = 1 := by
    rw [integral_const_mul, inv_mul_cancel₀ hc_pos.ne']
  let F_ε : ℝ → ℝ := fun x ↦ ∫ u in Iic x, p_ε u
  obtain ⟨hF_ε_abs, hμF_ε⟩ := mem_DFabs_of_density hp_ε_nn hp_ε_int hp_ε_one (fun _ ↦ rfl)
  have hF_ε_df : F_ε ∈ DF := (mem_DFabs_iff.mp hF_ε_abs).1
  have hsupp_sub : cdfSupp F_ε ⊆ cdfSupp F ∩ Icc (-r) r := by
    refine subset_inter ?_ ?_
    · rw [cdfSupp_subset_iff_cdfMeasure_compl_eq_zero hF_ε_df (isClosed_cdfSupp hF),
        hμF_ε, withDensity_apply _ (isClosed_cdfSupp hF).measurableSet.compl,
        setLIntegral_eq_zero_iff (isClosed_cdfSupp hF).measurableSet.compl
          (hp_ε_meas.ennreal_ofReal)]
      have hμF := (mem_DFabs_of_density hp_nn hp_int hp_one hF_eq).2
      have hF_null : (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) (cdfSupp F)ᶜ = 0 := by
        rw [← hμF, cdfMeasure_compl_cdfSupp hF]
      rw [withDensity_apply _ (isClosed_cdfSupp hF).measurableSet.compl,
        setLIntegral_eq_zero_iff (isClosed_cdfSupp hF).measurableSet.compl
          (hp_meas.ennreal_ofReal)] at hF_null
      filter_upwards [hF_null] with x hx hx_compl
      have hpx0 : p x = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp (hx hx_compl)) (hp_nn x)
      simp [p_ε, indicator_apply, hpx0]
    · rw [cdfSupp_subset_iff_cdfMeasure_compl_eq_zero hF_ε_df isClosed_Icc,
        hμF_ε, withDensity_apply _ isClosed_Icc.measurableSet.compl,
        setLIntegral_eq_zero_iff isClosed_Icc.measurableSet.compl (hp_ε_meas.ennreal_ofReal)]
      exact ae_of_all _ fun x hx ↦ by simp [p_ε, indicator_of_notMem hx]
  have hsupp_bdd : Bornology.IsBounded (cdfSupp F_ε) :=
    (Metric.isBounded_Icc (-r) r).subset (hsupp_sub.trans inter_subset_right)
  have hnot_subsing : ¬ (cdfSupp F_ε).Subsingleton := by
    intro hsub
    obtain ⟨x₀, hx₀⟩ := cdfSupp_nonempty hF_ε_df
    have heq_sing : cdfSupp F_ε = {x₀} := hsub.eq_singleton_of_mem hx₀
    have hcont : F_ε ∈ DFcont := DFabs_subset_DFcont hF_ε_abs
    have hns : NullSingletonClass (cdfMeasure F_ε) :=
      (mem_DFcont_iff_nullSingletonClass hF_ε_df).mp hcont
    have h1 : cdfMeasure F_ε univ = 1 := measure_univ
    rw [← union_compl_self (cdfSupp F_ε),
      measure_union disjoint_compl_right (isClosed_cdfSupp hF_ε_df).measurableSet.compl,
      cdfMeasure_compl_cdfSupp hF_ε_df, add_zero, heq_sing, measure_singleton] at h1
    exact zero_ne_one h1
  have hex_γ : ∃ γ ∈ cdfSupp F_ε, γ ≠ cext F_ε := by
    rw [Set.not_subsingleton_iff] at hnot_subsing
    obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hne⟩ := hnot_subsing
    by_cases h1 : γ₁ = cext F_ε
    · exact ⟨γ₂, hγ₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
    · exact ⟨γ₁, hγ₁, h1⟩
  have hvar : totalVar (F - c • F_ε) < ε := by
    have hfun : F - c • F_ε = fun x ↦ F x - c * F_ε x := rfl
    rw [hfun, totalVar_sub_smul_of_density hc_pos.le hp_nn hp_ε_nn hp_int hp_ε_int hF_eq
      (fun _ ↦ rfl)]
    have hdiff_eq : ∀ x, |p x - c * p_ε x| = p x - (Icc (-r) r).indicator p x := fun x ↦ by
      have hc_mul : c * p_ε x = (Icc (-r) r).indicator p x := by
        dsimp only [p_ε]
        rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
      rw [hc_mul, abs_of_nonneg (sub_nonneg.mpr (indicator_le_self' (fun y _ ↦ hp_nn y) x))]
    simp_rw [hdiff_eq]
    rw [integral_sub hp_int (hp_int.indicator measurableSet_Icc), hp_one]
    change 1 - c < ε
    linarith
  exact ⟨r, c, F_ε, hr, ⟨hc_gt, hc_le⟩, hF_ε_abs, fun _ ↦ rfl, hsupp_sub, hsupp_bdd, hex_γ, hvar⟩

private lemma closure_add_Icc_subset_tauNbh (S : Set ℝ) {σ τ : ℝ} (hσ0 : 0 < σ) (hστ : σ < τ)
    (dir : Bool) :
    let s := if dir then (0 : ℝ) else -σ
    closure (S + Icc s (s + σ)) ⊆ if dir then posTauNbh S τ else negTauNbh S τ := by
  have hτ : 0 < τ := hσ0.trans hστ
  cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_add_cancel]
  · rw [negTauNbh_def]
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨x, hx, u, ⟨huσ, hu0⟩, rfl⟩
    dsimp only
    rcases eq_or_lt_of_le hu0 with rfl | hu_neg
    · rw [add_zero, Metric.mem_closure_iff]
      intro δ hδ
      let η := min (τ / 2) (δ / 2)
      have hη_pos : 0 < η := lt_min (half_pos hτ) (half_pos hδ)
      have hη_lt_τ : η < τ := (min_le_left (τ / 2) (δ / 2)).trans_lt (half_lt_self hτ)
      refine ⟨x - η, ⟨x, hx, -η, ⟨by linarith, neg_lt_zero.mpr hη_pos⟩, sub_eq_add_neg x η⟩, ?_⟩
      rw [Real.dist_eq, sub_sub_cancel, abs_of_pos hη_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    · exact subset_closure ⟨x, hx, u, ⟨by linarith, hu_neg⟩, rfl⟩
  · rw [posTauNbh_def]
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨x, hx, u, ⟨hu0, huσ⟩, rfl⟩
    dsimp only
    rcases eq_or_lt_of_le hu0 with rfl | hu_pos
    · rw [add_zero, Metric.mem_closure_iff]
      intro δ hδ
      let η := min (τ / 2) (δ / 2)
      have hη_pos : 0 < η := lt_min (half_pos hτ) (half_pos hδ)
      have hη_lt_τ : η < τ := (min_le_left (τ / 2) (δ / 2)).trans_lt (half_lt_self hτ)
      refine ⟨x + η, ⟨x, hx, η, ⟨hη_pos, hη_lt_τ⟩, rfl⟩, ?_⟩
      rw [Real.dist_eq, sub_add_cancel_left, abs_neg, abs_of_pos hη_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    · exact subset_closure ⟨x, hx, u, ⟨hu_pos, by linarith⟩, rfl⟩

private lemma denseInVariation_abs_tauNbh (S : Set ℝ) {τ : ℝ} (hτ : 0 < τ) (dir : Bool) :
    DenseInVariation (RIDabsOn (if dir then posTauNbh S τ else negTauNbh S τ)) (DFabsOn S) := by
  rw [denseInVariation_def]
  intro F hF ε hε
  obtain ⟨hF_abs, hF_supp⟩ := mem_DFabsOn_iff.mp hF
  have hF_df : F ∈ DF := (mem_DFabs_iff.mp hF_abs).1
  obtain ⟨p, hp_meas, hp_nn, hp_int, hp_one, hF_eq⟩ := mem_DFabs_iff_exists_density.mp hF_abs
  let ε' := min (ε / 4) (1 / 4)
  have hε'_pos : 0 < ε' := lt_min (by linarith) (by norm_num)
  have hε'_lt_one : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨σ, ⟨hσ_pos, hσ_lt_τ⟩, hFB_abs, hFB_var⟩ :=
    exists_scaledContBernoulli_approx hF_df hp_meas hp_nn hp_int hp_one hF_eq hτ hε'_pos dir
  let s := if dir then (0 : ℝ) else -σ
  let B := scaledContBernoulli s σ
  have hB_rid : B ∈ RID := scaledContBernoulli_mem_RID s hσ_pos
  have hB_df : B ∈ DF := (mem_RID_iff.mp hB_rid).1
  obtain ⟨r, c, F_ε, hr, hc, hF_ε_abs, hF_ε_eq, hsupp_sub, hsupp_bdd, ⟨γ, hγ_supp, hγ_ne⟩,
    hFc_var⟩ := exists_trunc_density_approx hF_df hp_meas hp_nn hp_int hp_one hF_eq
      hε'_pos hε'_lt_one
  have hF_ε_df : F_ε ∈ DF := (mem_DFabs_iff.mp hF_ε_abs).1
  obtain ⟨_, hδ_choice⟩ := lm_key hF_ε_df hsupp_bdd (fun _ ↦ hγ_ne)
  obtain ⟨δ, hδ_Ioo, hδ_nz⟩ := hδ_choice ⟨hε'_pos, hε'_lt_one.le⟩
  let F_ε_circ : ℝ → ℝ := fun x ↦ δ * diracCdf γ x + (1 - δ) * F_ε x
  have hδ_Ioc : δ ∈ Ioc (0 : ℝ) 1 := ⟨hδ_Ioo.1, hδ_Ioo.2.le.trans hε'_lt_one.le⟩
  have hδ_Icc : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ_Ioc.1.le, hδ_Ioc.2⟩
  have hF_ε_circ_df : F_ε_circ ∈ DF :=
    convexComb_mem_DF (diracCdf_mem_DF γ) hF_ε_df hδ_Icc
  have hγ_lat : diracCdf γ ∈ DFdiscLat :=
    mem_DFdiscLat_iff.mpr ⟨diracCdf_mem_DFdisc γ, γ, 1, zero_lt_one, by
      rw [cdfSupp_eq_support_cdfMeasure (diracCdf_mem_DF γ), cdfMeasure_diracCdf,
        Measure.support_dirac, closure_singleton]
      rintro _ rfl
      exact ⟨0, by simp⟩⟩
  have hF_ε_circ_rid : F_ε_circ ∈ RID := by
    rw [fact_discLabs hγ_lat hF_ε_abs hδ_Ioc (fun _ ↦ rfl)]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [cdfCharFun_diracCdf]
      exact Complex.exp_ne_zero _
    · rw [cdfCharFun_convexComb (diracCdf_mem_DF γ) hF_ε_df hδ_Icc, cdfCharFun_diracCdf]
      have hcomm : Complex.I * (γ : ℂ) * (t : ℂ) = Complex.I * (t : ℂ) * (γ : ℂ) := by ring
      rw [hcomm]
      exact hδ_nz t
  let G : ℝ → ℝ := cdfConv F_ε_circ B
  have hG_rid : G ∈ RID := cdfConv_mem_RID hF_ε_circ_rid hB_rid
  have hG_abs : G ∈ DFabs := by
    rw [mem_DFabs_iff]
    refine ⟨cdfConv_mem_DF _ _, ?_⟩
    rw [cdfMeasure_cdfConv, Measure.conv_comm]
    have hB_ac : cdfMeasure B ≪ volume := by
      rw [cdfMeasure_scaledContBernoulli s hσ_pos, continuousBernoulliMeasure_def]
      refine Measure.AbsolutelyContinuous.mk fun E hE hvol ↦ ?_
      rw [Measure.map_apply (by fun_prop) hE,
        withDensity_apply _ ((by fun_prop : Continuous fun x : ℝ ↦ s + σ * x).measurable hE),
        setLIntegral_eq_zero_iff' ((by fun_prop : Continuous fun x : ℝ ↦ s + σ * x).measurable hE)
          (measurable_continuousBernoulliPDFReal (1 / 4 : ℝ)).ennreal_ofReal.aemeasurable]
      have hpre_vol : volume ((fun x : ℝ ↦ s + σ * x) ⁻¹' E) = 0 := by
        have hpre_eq : (fun x : ℝ ↦ s + σ * x) ⁻¹' E =
            σ⁻¹ • ((fun y : ℝ ↦ s + y) ⁻¹' E) := by
          ext x
          simp only [mem_preimage, mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hσ_pos.ne'),
            inv_inv, smul_eq_mul]
        rw [hpre_eq, Measure.addHaar_smul, measure_preimage_add, hvol, mul_zero]
      exact measure_mono_null (fun x hx ↦ (not_imp.mp hx).1) hpre_vol
    rw [← Measure.withDensity_rnDeriv_eq (cdfMeasure B) volume hB_ac,
      conv_withDensity_left_real (Measure.measurable_rnDeriv _ _) _]
    exact withDensity_absolutelyContinuous _ _
  have hF_ε_circ_supp : cdfSupp F_ε_circ ⊆ S := by
    rw [cdfSupp_convexComb (diracCdf_mem_DF γ) hF_ε_df hδ_Ioo.1
      (hδ_Ioo.2.trans hε'_lt_one),
      cdfSupp_eq_support_cdfMeasure (diracCdf_mem_DF γ), cdfMeasure_diracCdf,
      Measure.support_dirac, closure_singleton]
    rintro x (rfl | hx)
    · exact hF_supp (hsupp_sub hγ_supp).1
    · exact hF_supp (hsupp_sub hx).1
  have hG_supp : cdfSupp G ⊆ if dir then posTauNbh S τ else negTauNbh S τ := by
    rw [cdfSupp_eq_support_cdfMeasure (cdfConv_mem_DF _ _), cdfMeasure_cdfConv,
      Measure.support_conv (Measure.support_mem_ae (μ := cdfMeasure F_ε_circ))
        (Measure.support_mem_ae (μ := cdfMeasure B)),
      ← cdfSupp_eq_support_cdfMeasure hF_ε_circ_df,
      ← cdfSupp_eq_support_cdfMeasure hB_df, cdfSupp_scaledContBernoulli s hσ_pos]
    exact (closure_mono (add_subset_add_right hF_ε_circ_supp)).trans
      (closure_add_Icc_subset_tauNbh S hσ_pos hσ_lt_τ dir)
  refine ⟨G, mem_RIDabsOn_iff.mpr ⟨hG_rid, mem_DFabsOn_iff.mpr ⟨hG_abs, hG_supp⟩⟩, ?_⟩
  have hvar1 : totalVar (F - F_ε_circ) < 3 * ε' := by
    have hsplit := totalVar_sub_convexComb_disc_cont (DFabs_subset_DFcont hF_abs)
      (diracCdf_mem_DFdisc γ) (DFabs_subset_DFcont hF_ε_abs) hδ_Icc
    have htri : totalVar (fun x ↦ F x - (1 - δ) * F_ε x) ≤
        totalVar (F - c • F_ε) + totalVar (c • F_ε - (1 - δ) • F_ε) := by
      have hbv1 : BoundedVariationOn (F - c • F_ε) univ :=
        BoundedVariationOn.sub (boundedVariationOn_of_mem_DF hF_df)
          (boundedVariationOn_smul c (boundedVariationOn_of_mem_DF hF_ε_df))
      have hbv2 : BoundedVariationOn (c • F_ε - (1 - δ) • F_ε) univ :=
        BoundedVariationOn.sub
          (boundedVariationOn_smul c (boundedVariationOn_of_mem_DF hF_ε_df))
          (boundedVariationOn_smul (1 - δ) (boundedVariationOn_of_mem_DF hF_ε_df))
      exact totalVar_triangle hbv1 hbv2
    have hsmul_diff : totalVar (c • F_ε - (1 - δ) • F_ε) < ε' := by
      have heq : c • F_ε - (1 - δ) • F_ε = (c - (1 - δ)) • F_ε := by ext x; simp; ring
      rw [heq, totalVar_smul, totalVar_of_mem_DF hF_ε_df, mul_one, abs_lt]
      refine ⟨by linarith [hc.1, hδ_Ioo.1], by linarith [hc.2, hδ_Ioo.2]⟩
    change totalVar (fun x ↦ F x - (δ * diracCdf γ x + (1 - δ) * F_ε x)) < 3 * ε'
    linarith [hsplit, htri, hFc_var, hsmul_diff, hδ_Ioo.2]
  have hbv_FG : BoundedVariationOn (F - cdfConv F B) univ :=
    BoundedVariationOn.sub (boundedVariationOn_of_mem_DF hF_df)
      (boundedVariationOn_of_mem_DF (cdfConv_mem_DF F B))
  have hbv_BG : BoundedVariationOn (cdfConv F B - G) univ :=
    BoundedVariationOn.sub (boundedVariationOn_of_mem_DF (cdfConv_mem_DF F B))
      (boundedVariationOn_of_mem_DF (cdfConv_mem_DF F_ε_circ B))
  rw [totalVar_sub_comm]
  calc totalVar (F - G)
      ≤ totalVar (F - cdfConv F B) + totalVar (cdfConv F B - G) :=
        totalVar_triangle hbv_FG hbv_BG
    _ ≤ totalVar (F - cdfConv F B) + totalVar (F - F_ε_circ) :=
        add_le_add_right (totalVar_conv_sub_le hF_df hF_ε_circ_df hB_df) _
    _ < ε' + 3 * ε' := add_lt_add hFB_var hvar1
    _ ≤ ε := by
        have : ε' ≤ ε / 4 := min_le_left _ _
        linarith

/-! ### Main results for absolutely continuous distributions -/

/-- **Denseness in total variation for absolutely continuous distributions on neighborhoods**:
if `DFabsOn S` is nonempty and `τ > 0`, then both `RIDabsOn (posTauNbh S τ)` and
`RIDabsOn (negTauNbh S τ)` are dense in total variation in `DFabsOn S`. -/
theorem th_AbsTV {S : Set ℝ} (_hS : (DFabsOn S).Nonempty) {τ : ℝ} (hτ : 0 < τ) :
    DenseInVariation (RIDabsOn (posTauNbh S τ)) (DFabsOn S) ∧
      DenseInVariation (RIDabsOn (negTauNbh S τ)) (DFabsOn S) :=
  ⟨by simpa using denseInVariation_abs_tauNbh S hτ true,
    by simpa using denseInVariation_abs_tauNbh S hτ false⟩

/-- **Global denseness in total variation for absolutely continuous distributions**:
`RIDabs` is dense in total variation in `DFabs`. -/
theorem co_th_AbsTV : DenseInVariation RIDabs DFabs := by
  have hq : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hne : (DFabsOn (univ : Set ℝ)).Nonempty := by
    rw [DFabsOn_univ]
    let B := cdf (continuousBernoulliMeasure (1 / 4 : ℝ))
    let : IsProbabilityMeasure (continuousBernoulliMeasure (1 / 4 : ℝ)) :=
      isProbabilityMeasure_continuousBernoulliMeasure hq
    refine ⟨B, mem_DFabs_iff.mpr ⟨cdf_mem_DF _, ?_⟩⟩
    rw [cdfMeasure_cdf, continuousBernoulliMeasure_def]
    exact withDensity_absolutelyContinuous _ _
  have h := (th_AbsTV hne zero_lt_one).1
  rw [DFabsOn_univ] at h
  exact h.mono_left fun _ hG ↦
    mem_RIDabs_iff.mpr
      ⟨(mem_RIDabsOn_iff.mp hG).1, (mem_DFabsOn_iff.mp (mem_RIDabsOn_iff.mp hG).2).1⟩

end Papers.arxiv_2510_24219
