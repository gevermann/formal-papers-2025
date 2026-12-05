module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xin Chen, Jiameng Lyu, Shilin Yuan, Yuan Zhou, "Learning When to Restart: Nonstationary Newsvendor
from Uncensored to Censored Demand", arXiv:2509.18709 (v1), https://arxiv.org/abs/2509.18709.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_18709.LowerBoundGeneral
public import Papers.arxiv_2509_18709.LowerBoundStrong

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Scaled Global-MinSep Lower Bounds and Minimax Lower Bound Errata

Formalizes the scaling extension of `\label{thm:lb-str}` (`main.tex`
lines 658–669, `arXiv:2509.18709v1`) to arbitrary `0 < xBar`, `0 < α` with `α * xBar ≤ 1 / 2`,
together with sharpness results at `α * xBar = 1` and explicit counterexamples documenting the
boundary hypotheses omitted in the printed statements of `\label{thm:lb_cxv}` and
`\label{thm:lb-str}`.

## Main declarations

* `scaleMeasure`, `isProbabilityMeasure_scaleMeasure`, `scaleMeasure_compl_Icc_eq_zero`,
  `cdf_scaleMeasure`, `isGlobalMinSep_scaleMeasure`, `probTvDist_map_le_self`:
  scaling of `[0, 1]` demand distributions to `[0, xBar]` and preservation of global minimal
  separation when `α * xBar ≤ 1 / 2`.
* `pullbackCausalPolicy`, `pullbackRandCausalPolicy`, `expectedDynamicRegret_scaleMeasure`,
  `expectedDynamicRegretRand_scaleMeasure`: exact `xBar`-homogeneity of newsvendor cost,
  optimal cost, and deterministic/randomized expected dynamic regret.
* `thm_lb_str_switch_scaled`, `thm_lb_str_switch_scaled_mem_Icc`, `thm_lb_str_switch_scaled_rand`,
  `thm_lb_str_tv_scaled`, `thm_lb_str_tv_scaled_mem_Icc`, `thm_lb_str_tv_scaled_rand`:
  scaled `Ω(xBar * S * log(T / (8S)))` and `Ω(xBar * V^(2/3) * T^(1/3))` minimax regret lower
  bounds for all `0 < xBar`, `0 < α` with `α * xBar ≤ 1 / 2`.
* `cdf_eq_uniform_of_alpha_mul_xBar_eq_one`, `minimax_regret_eq_zero_of_alpha_mul_xBar_eq_one`:
  at `α * xBar = 1`, `IsGlobalMinSep α xBar` forces `Uniform[0, xBar]`, giving `0` minimax regret.
* `not_thm_lb_cxv_switch_small_xBar`, `not_thm_lb_cxv_switch_S_gt_T`,
  `not_thm_lb_cxv_tv_V_gt_T`, `not_thm_lb_str_switch_alpha_xBar_eq_one`,
  `not_thm_lb_str_tv_V_gt_T`, `not_thm_lb_str_tv_small_xBar`:
  compiling counterexamples to the unscaled / unguarded printed lower-bound statements.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_18709

/-! ### 1. Scaling of Measures, Policies, Costs, and `\label{thm:lb-str}` -/

section ScaledMinSepLowerBounds

/-- Pushforward of a demand measure `μ` under spatial scaling `u ↦ xBar * u`. -/
def scaleMeasure (xBar : ℝ) (μ : Measure ℝ) : Measure ℝ := μ.map (fun u ↦ xBar * u)

/-- Definitional unfolding lemma for `scaleMeasure`. -/
theorem scaleMeasure_def (xBar : ℝ) (μ : Measure ℝ) :
    scaleMeasure xBar μ = μ.map (fun u ↦ xBar * u) := rfl

private lemma measurable_scale (xBar : ℝ) : Measurable (fun u : ℝ ↦ xBar * u) :=
  measurable_id.const_mul xBar

/-- Spatial scaling by `xBar` preserves the probability measure property. -/
theorem isProbabilityMeasure_scaleMeasure (xBar : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (scaleMeasure xBar μ) := by
  rw [scaleMeasure_def]
  exact ⟨by
    rw [Measure.map_apply (measurable_scale xBar) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- If `0 < xBar` and `μ` is supported on `[0, 1]`, `scaleMeasure xBar μ` is supported on
`[0, xBar]`. -/
theorem scaleMeasure_compl_Icc_eq_zero {xBar : ℝ} (hxBar : 0 < xBar) {μ : Measure ℝ}
    (hsupp : μ (Set.Icc 0 1)ᶜ = 0) :
    scaleMeasure xBar μ (Set.Icc 0 xBar)ᶜ = 0 := by
  rw [scaleMeasure_def,
    Measure.map_apply (measurable_scale xBar) measurableSet_Icc.compl]
  refine measure_mono_null (fun u hu ↦ ?_) hsupp
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hu ⊢
  rcases hu with h0 | h1
  · exact Or.inl (by nlinarith)
  · exact Or.inr (by nlinarith)

/-- Cumulative distribution function of `scaleMeasure xBar μ`:
`cdf (scaleMeasure xBar μ) y = cdf μ (y / xBar)` for `0 < xBar`. -/
theorem cdf_scaleMeasure {xBar : ℝ} (hxBar : 0 < xBar) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (y : ℝ) :
    cdf (scaleMeasure xBar μ) y = cdf μ (y / xBar) := by
  have _ := isProbabilityMeasure_scaleMeasure xBar μ
  rw [cdf_eq_real, cdf_eq_real, scaleMeasure_def,
    map_measureReal_apply (measurable_scale xBar) measurableSet_Iic]
  congr 1; ext u
  simp only [Set.mem_preimage, Set.mem_Iic]
  exact ⟨fun h ↦ (le_div_iff₀ hxBar).mpr (by linarith),
    fun h ↦ by have := (le_div_iff₀ hxBar).mp h; linarith⟩

/-- Scaling a `(1 / 2, 1)`-global-min-sep probability measure by `xBar > 0` yields an
`(α, xBar)`-global-min-sep measure whenever `0 < α` and `α * xBar ≤ 1 / 2`. -/
theorem isGlobalMinSep_scaleMeasure {xBar α : ℝ} (hxBar : 0 < xBar) (hα : 0 < α)
    (hαx : α * xBar ≤ 1 / 2) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsep : IsGlobalMinSep (1 / 2) 1 μ) :
    IsGlobalMinSep α xBar (scaleMeasure xBar μ) := by
  refine ⟨hα, hxBar, scaleMeasure_compl_Icc_eq_zero hxBar hsep.2.2.1, ?_, fun x hx ↦ ?_⟩
  · rw [show cdf (scaleMeasure xBar μ) = fun y ↦ cdf μ (y / xBar) from
      funext (cdf_scaleMeasure hxBar μ)]
    exact hsep.2.2.2.1.comp (continuous_id.div_const xBar)
  · let u : ℝ := x / xBar
    have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hx.1 hxBar.le, (div_le_one hxBar).mpr hx.2⟩
    obtain ⟨hd_u, hderiv_u⟩ := hsep.2.2.2.2 u hu
    have hdu : HasDerivWithinAt (cdf μ) (derivWithin (cdf μ) (Set.Icc 0 1) u)
        (Set.Icc 0 1) u := hd_u.hasDerivWithinAt
    have hdiv : HasDerivWithinAt (fun z : ℝ ↦ z / xBar) xBar⁻¹ (Set.Icc 0 xBar) x := by
      simpa only [one_div] using ((hasDerivAt_id' x).div_const xBar).hasDerivWithinAt
    have hmaps : Set.MapsTo (fun z : ℝ ↦ z / xBar) (Set.Icc 0 xBar) (Set.Icc 0 1) :=
      fun z hz ↦ ⟨div_nonneg hz.1 hxBar.le, (div_le_one hxBar).mpr hz.2⟩
    have hcomp : HasDerivWithinAt (cdf (scaleMeasure xBar μ))
        (derivWithin (cdf μ) (Set.Icc 0 1) u * xBar⁻¹) (Set.Icc 0 xBar) x :=
      (hdu.comp x hdiv hmaps).congr (fun z _ ↦ cdf_scaleMeasure hxBar μ z)
        (cdf_scaleMeasure hxBar μ x)
    refine ⟨hcomp.differentiableWithinAt, ?_⟩
    rw [hcomp.derivWithin (uniqueDiffOn_Icc hxBar x hx)]
    have hα_le : α ≤ (1 / 2 : ℝ) * xBar⁻¹ := (le_mul_inv_iff₀ hxBar).mpr hαx
    exact hα_le.trans (mul_le_mul_of_nonneg_right hderiv_u (inv_nonneg.mpr hxBar.le))

/-- Data-processing inequality for total variation distance under measurable pushforwards. -/
theorem probTvDist_map_le_self {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {f : E → F} (hf : Measurable f) (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist (μ.map f) (ν.map f) ≤ probTvDist μ ν := by
  have _ : IsProbabilityMeasure (μ.map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure (ν.map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun B ↦ ?_
  by_cases hB : MeasurableSet B
  · rw [ciSup_pos hB, map_measureReal_apply hf hB, map_measureReal_apply hf hB]
    exact abs_measureReal_sub_le_probTvDist μ ν (hf hB)
  · simp [hB, probTvDist_nonneg]

private lemma newsvendorLoss_scale {xBar : ℝ} (hxBar : 0 ≤ xBar) (x d : ℝ) :
    newsvendorLoss 1 1 (xBar * x) (xBar * d) = xBar * newsvendorLoss 1 1 x d := by
  rw [newsvendorLoss_def, newsvendorLoss_def, one_mul, one_mul, one_mul, one_mul]
  rcases le_total x d with hxd | hdx
  · rw [max_eq_right (sub_nonpos.mpr hxd), max_eq_left (sub_nonneg.mpr hxd),
      max_eq_right (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hxd hxBar)),
      max_eq_left (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hxd hxBar))]
    ring
  · rw [max_eq_left (sub_nonneg.mpr hdx), max_eq_right (sub_nonpos.mpr hdx),
      max_eq_left (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hdx hxBar)),
      max_eq_right (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hdx hxBar))]
    ring

/-- Positive `xBar`-homogeneity of single-period newsvendor cost under demand scaling. -/
theorem newsvendorCost_scaleMeasure {xBar : ℝ} (hxBar : 0 ≤ xBar) (μ : Measure ℝ) (x : ℝ) :
    newsvendorCost 1 1 (scaleMeasure xBar μ) (xBar * x) =
      xBar * newsvendorCost 1 1 μ x := by
  rw [newsvendorCost_def, scaleMeasure_def, newsvendorCost_def]
  have hc : Continuous (newsvendorLoss 1 1 (xBar * x)) := by
    rw [show newsvendorLoss 1 1 (xBar * x) =
        fun d ↦ 1 * max (xBar * x - d) 0 + 1 * max (d - xBar * x) 0 from
      funext (newsvendorLoss_def 1 1 (xBar * x))]
    fun_prop
  rw [integral_map (measurable_scale xBar).aemeasurable hc.aestronglyMeasurable]
  simp_rw [newsvendorLoss_scale hxBar]
  exact integral_const_mul xBar _

private lemma newsvendorCost_nonneg' (μ : Measure ℝ) (x : ℝ) :
    0 ≤ newsvendorCost 1 1 μ x :=
  integral_nonneg fun d ↦ newsvendorLoss_nonneg zero_le_one zero_le_one x d

/-- Positive `xBar`-homogeneity of optimal single-period newsvendor cost under demand scaling. -/
theorem optNewsvendorCost_scaleMeasure {xBar : ℝ} (hxBar : 0 < xBar) (μ : Measure ℝ) :
    optNewsvendorCost 1 1 xBar (scaleMeasure xBar μ) =
      xBar * optNewsvendorCost 1 1 1 μ := by
  rw [optNewsvendorCost_def, optNewsvendorCost_def]
  have himg : newsvendorCost 1 1 (scaleMeasure xBar μ) '' Set.Icc 0 xBar =
      (fun u ↦ xBar * newsvendorCost 1 1 μ u) '' Set.Icc 0 1 := by
    ext y; simp only [Set.mem_image, Set.mem_Icc]
    refine ⟨fun ⟨z, hz, hy⟩ ↦ ⟨z / xBar,
        ⟨div_nonneg hz.1 hxBar.le, (div_le_one hxBar).mpr hz.2⟩, ?_⟩,
      fun ⟨u, hu, hy⟩ ↦ ⟨xBar * u,
        ⟨mul_nonneg hxBar.le hu.1, (mul_le_iff_le_one_right hxBar).mpr hu.2⟩, ?_⟩⟩
    · rw [← newsvendorCost_scaleMeasure hxBar.le μ (z / xBar),
        mul_div_cancel₀ z hxBar.ne', hy]
    · rw [newsvendorCost_scaleMeasure hxBar.le μ u, hy]
  rw [himg]
  have hne : (newsvendorCost 1 1 μ '' Set.Icc 0 1).Nonempty :=
    ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  have hne' : ((fun u ↦ xBar * newsvendorCost 1 1 μ u) '' Set.Icc 0 1).Nonempty :=
    ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  have hbdd : BddBelow (newsvendorCost 1 1 μ '' Set.Icc 0 1) :=
    ⟨0, fun _ ⟨z, _, hz⟩ ↦ hz ▸ newsvendorCost_nonneg' μ z⟩
  have hbdd' : BddBelow ((fun u ↦ xBar * newsvendorCost 1 1 μ u) '' Set.Icc 0 1) :=
    ⟨0, fun _ ⟨z, _, hz⟩ ↦ hz ▸ mul_nonneg hxBar.le (newsvendorCost_nonneg' μ z)⟩
  refine le_antisymm ?_ ?_
  · refine (div_le_iff₀' hxBar).mp (le_csInf hne ?_)
    rintro _ ⟨u, hu, rfl⟩
    exact (div_le_iff₀' hxBar).mpr (csInf_le hbdd' ⟨u, hu, rfl⟩)
  · refine (le_csInf hne' ?_)
    rintro _ ⟨u, hu, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨u, hu, rfl⟩) hxBar.le

/-- Pullback of a deterministic causal policy on `[0, xBar]` to `[0, 1]` via spatial rescaling. -/
def pullbackCausalPolicy (xBar : ℝ) {T : ℕ} (π : CausalPolicy T) : CausalPolicy T where
  decide t hist := π.decide t (fun k ↦ xBar * hist k) / xBar
  measurable_decide t :=
    ((π.measurable_decide t).comp
      (measurable_pi_iff.mpr fun k ↦ measurable_const.mul (measurable_pi_apply k))).div_const xBar

/-- Evaluation lemma for `pullbackCausalPolicy`. -/
@[simp]
theorem pullbackCausalPolicy_decide (xBar : ℝ) {T : ℕ} (π : CausalPolicy T) (t : Fin T)
    (hist : Fin t.val → ℝ) :
    (pullbackCausalPolicy xBar π).decide t hist = π.decide t (fun k ↦ xBar * hist k) / xBar :=
  rfl

/-- Pullback of a randomized causal policy on `[0, xBar]` to `[0, 1]` via spatial rescaling. -/
def pullbackRandCausalPolicy (xBar : ℝ) {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    (ρ : RandCausalPolicy Ω T) : RandCausalPolicy Ω T where
  seed := ρ.seed
  isProb_seed := ρ.isProb_seed
  decide t u hist := ρ.decide t u (fun k ↦ xBar * hist k) / xBar
  measurable_decide t := by
    have hmap : Measurable (fun p : Ω × (Fin t.val → ℝ) ↦ (p.1, fun k ↦ xBar * p.2 k)) :=
      measurable_fst.prodMk
        (measurable_pi_iff.mpr fun k ↦
          measurable_const.mul ((measurable_pi_apply k).comp measurable_snd))
    exact ((ρ.measurable_decide t).comp hmap).div_const xBar

/-- Evaluation lemma for `pullbackRandCausalPolicy`. -/
@[simp]
theorem pullbackRandCausalPolicy_decide (xBar : ℝ) {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    (ρ : RandCausalPolicy Ω T) (t : Fin T) (u : Ω) (hist : Fin t.val → ℝ) :
    (pullbackRandCausalPolicy xBar ρ).decide t u hist =
      ρ.decide t u (fun k ↦ xBar * hist k) / xBar :=
  rfl

private lemma clampOrder_scale_div {xBar : ℝ} (hxBar : 0 < xBar) (z : ℝ) :
    clampOrder xBar z = xBar * clampOrder 1 (z / xBar) := by
  rw [clampOrder_def, clampOrder_def, mul_max_of_nonneg _ _ hxBar.le,
    mul_min_of_nonneg _ _ hxBar.le, mul_zero, mul_one, mul_div_cancel₀ z hxBar.ne']

private lemma pi_scaleMeasure {T : ℕ} (xBar : ℝ) (G₀ : Fin T → Measure ℝ)
    [∀ i, IsProbabilityMeasure (G₀ i)] :
    (Measure.pi fun i : Fin T ↦ scaleMeasure xBar (G₀ i)) =
      (Measure.pi G₀).map (fun u i ↦ xBar * u i) := by
  have _ : ∀ i : Fin T, IsProbabilityMeasure (scaleMeasure xBar (G₀ i)) :=
    fun i ↦ isProbabilityMeasure_scaleMeasure xBar (G₀ i)
  have hm : Measurable (fun u : Fin T → ℝ ↦ fun i ↦ xBar * u i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun u : Fin T → ℝ ↦ fun i ↦ xBar * u i) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i ↦ (fun z ↦ xBar * z) ⁻¹' s i) := by
    ext u; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [scaleMeasure_def, Measure.map_apply (measurable_scale xBar) (hs i)]

private lemma stronglyMeasurable_newsvendorCost (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    StronglyMeasurable (newsvendorCost 1 1 ν) := by
  have hc : Continuous (Function.uncurry (newsvendorLoss 1 1)) := by
    rw [show Function.uncurry (newsvendorLoss 1 1) =
        fun p : ℝ × ℝ ↦ 1 * max (p.1 - p.2) 0 + 1 * max (p.2 - p.1) 0 from
      funext fun p ↦ newsvendorLoss_def 1 1 p.1 p.2]
    fun_prop
  exact hc.stronglyMeasurable.integral_prod_right'

/-- Exact `xBar`-scaling of expected dynamic regret for deterministic causal policies. -/
theorem expectedDynamicRegret_scaleMeasure {xBar : ℝ} (hxBar : 0 < xBar) {T : ℕ}
    (π : CausalPolicy T) {G₀ : ℕ → Measure ℝ}
    (hprob : ∀ t < T, IsProbabilityMeasure (G₀ t)) :
    expectedDynamicRegret 1 1 xBar T π (fun t ↦ scaleMeasure xBar (G₀ t)) =
      xBar * expectedDynamicRegret 1 1 1 T (pullbackCausalPolicy xBar π) G₀ := by
  have _ : ∀ i : Fin T, IsProbabilityMeasure (G₀ i.val) := fun i ↦ hprob i.val i.isLt
  have hm_scale : Measurable (fun u : Fin T → ℝ ↦ fun i ↦ xBar * u i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)
  rw [expectedDynamicRegret_def, expectedDynamicRegret_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have _ := isProbabilityMeasure_scaleMeasure xBar (G₀ t.val)
  have hsm : StronglyMeasurable (fun ω : Fin T → ℝ ↦
      newsvendorCost 1 1 (scaleMeasure xBar (G₀ t.val))
          (clampOrder xBar (π.decide t (historyPrefix t ω))) -
        optNewsvendorCost 1 1 xBar (scaleMeasure xBar (G₀ t.val))) :=
    (((stronglyMeasurable_newsvendorCost _).measurable.comp
      ((measurable_clampOrder xBar).comp
        ((π.measurable_decide t).comp (measurable_historyPrefix t)))).sub
      measurable_const).stronglyMeasurable
  rw [pi_scaleMeasure xBar (fun i : Fin T ↦ G₀ i.val),
    integral_map hm_scale.aemeasurable hsm.aestronglyMeasurable, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  have hpref : historyPrefix t (fun i ↦ xBar * u i) =
      fun k ↦ xBar * historyPrefix t u k := rfl
  dsimp only
  rw [hpref, clampOrder_scale_div hxBar,
    ← pullbackCausalPolicy_decide xBar π t (historyPrefix t u),
    newsvendorCost_scaleMeasure hxBar.le (G₀ t.val),
    optNewsvendorCost_scaleMeasure hxBar (G₀ t.val)]
  ring

/-- Exact `xBar`-scaling of expected dynamic regret for randomized causal policies. -/
theorem expectedDynamicRegretRand_scaleMeasure {xBar : ℝ} (hxBar : 0 < xBar) {T : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (ρ : RandCausalPolicy Ω T) {G₀ : ℕ → Measure ℝ}
    (hprob : ∀ t < T, IsProbabilityMeasure (G₀ t)) :
    expectedDynamicRegretRand 1 1 xBar T ρ (fun t ↦ scaleMeasure xBar (G₀ t)) =
      xBar * expectedDynamicRegretRand 1 1 1 T (pullbackRandCausalPolicy xBar ρ) G₀ := by
  have _ := ρ.isProb_seed
  have _ : ∀ i : Fin T, IsProbabilityMeasure (G₀ i.val) := fun i ↦ hprob i.val i.isLt
  let fMap : Ω × (Fin T → ℝ) → Ω × (Fin T → ℝ) := fun p ↦ (p.1, fun i ↦ xBar * p.2 i)
  have hfMap : Measurable fMap := measurable_fst.prodMk
    (measurable_pi_iff.mpr fun i ↦
      measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
  have hprod : ρ.seed.prod (Measure.pi fun i : Fin T ↦ scaleMeasure xBar (G₀ i.val)) =
      (ρ.seed.prod (Measure.pi fun i : Fin T ↦ G₀ i.val)).map fMap := by
    have _ : ∀ i : Fin T, IsProbabilityMeasure (scaleMeasure xBar (G₀ i.val)) :=
      fun i ↦ isProbabilityMeasure_scaleMeasure xBar (G₀ i.val)
    apply Measure.prod_eq
    intro s t hs ht
    rw [Measure.map_apply hfMap (hs.prod ht), pi_scaleMeasure xBar (fun i : Fin T ↦ G₀ i.val)]
    have hpre : fMap ⁻¹' (s ×ˢ t) =
        s ×ˢ ((fun u : Fin T → ℝ ↦ fun i ↦ xBar * u i) ⁻¹' t) := by
      ext ⟨a, b⟩; simp [fMap]
    have hm_pi : Measurable (fun u : Fin T → ℝ ↦ fun i ↦ xBar * u i) :=
      measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)
    rw [hpre, Measure.prod_prod, Measure.map_apply hm_pi ht]
  rw [expectedDynamicRegretRand_def, expectedDynamicRegretRand_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have _ := isProbabilityMeasure_scaleMeasure xBar (G₀ t.val)
  have hsm : StronglyMeasurable (fun p : Ω × (Fin T → ℝ) ↦
      newsvendorCost 1 1 (scaleMeasure xBar (G₀ t.val))
          (clampOrder xBar (ρ.decide t p.1 (historyPrefix t p.2))) -
        optNewsvendorCost 1 1 xBar (scaleMeasure xBar (G₀ t.val))) :=
    (((stronglyMeasurable_newsvendorCost _).measurable.comp
      ((measurable_clampOrder xBar).comp ((ρ.measurable_decide t).comp
        (measurable_fst.prodMk ((measurable_historyPrefix t).comp measurable_snd))))).sub
      measurable_const).stronglyMeasurable
  rw [hprod, integral_map hfMap.aemeasurable hsm.aestronglyMeasurable, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  have hpref : historyPrefix t (fun i ↦ xBar * p.2 i) =
      fun k ↦ xBar * historyPrefix t p.2 k := rfl
  dsimp only [fMap]
  rw [hpref, clampOrder_scale_div hxBar,
    ← pullbackRandCausalPolicy_decide xBar ρ t p.1 (historyPrefix t p.2),
    newsvendorCost_scaleMeasure hxBar.le (G₀ t.val),
    optNewsvendorCost_scaleMeasure hxBar (G₀ t.val)]
  ring

private lemma scale_minSepInstanceS {T S : ℕ} {xBar α : ℝ} (hxBar : 0 < xBar) (hα : 0 < α)
    (hαx : α * xBar ≤ 1 / 2) {G₀ : ℕ → Measure ℝ}
    (hG₀ : IsMinSepInstanceS T 1 (1 / 2) S G₀) :
    IsMinSepInstanceS T xBar α S (fun t ↦ scaleMeasure xBar (G₀ t)) := by
  classical
  refine ⟨⟨fun t ht ↦ ?_, ?_⟩, fun t ht ↦ ?_⟩
  · have _ := (hG₀.1.1 t ht).1
    refine ⟨isProbabilityMeasure_scaleMeasure xBar (G₀ t),
      scaleMeasure_compl_Icc_eq_zero hxBar (hG₀.1.1 t ht).2.1, ?_⟩
    rw [show cdf (scaleMeasure xBar (G₀ t)) = fun y ↦ cdf (G₀ t) (y / xBar) from
      funext (cdf_scaleMeasure hxBar (G₀ t))]
    exact (hG₀.1.1 t ht).2.2.comp (continuous_id.div_const xBar)
  · refine le_trans ?_ hG₀.1.2
    rw [switchCount_def, switchCount_def]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    by_cases heq : G₀ t = G₀ (t - 1)
    · simp [heq]
    · simp [heq]; split_ifs <;> norm_num
  · have _ := (hG₀.1.1 t ht).1
    exact isGlobalMinSep_scaleMeasure hxBar hα hαx (hG₀.2 t ht)

private lemma scale_minSepInstanceV {T : ℕ} {V xBar α : ℝ} (hxBar : 0 < xBar)
    (hα : 0 < α) (hαx : α * xBar ≤ 1 / 2) {G₀ : ℕ → Measure ℝ}
    (hG₀ : IsMinSepInstanceV T 1 (1 / 2) V G₀) :
    IsMinSepInstanceV T xBar α V (fun t ↦ scaleMeasure xBar (G₀ t)) := by
  refine ⟨⟨fun t ht ↦ ?_, ?_⟩, fun t ht ↦ ?_⟩
  · have _ := (hG₀.1.1 t ht).1
    refine ⟨isProbabilityMeasure_scaleMeasure xBar (G₀ t),
      scaleMeasure_compl_Icc_eq_zero hxBar (hG₀.1.1 t ht).2.1, ?_⟩
    rw [show cdf (scaleMeasure xBar (G₀ t)) = fun y ↦ cdf (G₀ t) (y / xBar) from
      funext (cdf_scaleMeasure hxBar (G₀ t))]
    exact (hG₀.1.1 t ht).2.2.comp (continuous_id.div_const xBar)
  · refine le_trans ?_ hG₀.1.2
    rw [tvVariation_def, tvVariation_def]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [Finset.mem_Ioc] at ht
    have htT : t < T := by omega
    have ht1T : t - 1 < T := by omega
    have _ := (hG₀.1.1 t htT).1
    have _ := (hG₀.1.1 (t - 1) ht1T).1
    exact probTvDist_map_le_self (measurable_scale xBar) (G₀ t) (G₀ (t - 1))
  · have _ := (hG₀.1.1 t ht).1
    exact isGlobalMinSep_scaleMeasure hxBar hα hαx (hG₀.2 t ht)

private def uniformSeq (xBar : ℝ) (_ : ℕ) : Measure ℝ :=
  (ENNReal.ofReal xBar)⁻¹ • volume.restrict (Set.Icc 0 xBar)

private lemma uniformSeq_mem_contS (T S : ℕ) {xBar : ℝ} (hxBar : 0 < xBar) :
    IsContinuousInstanceS T xBar S (uniformSeq xBar) := by
  have h := isGlobalMinSep_uniformOn_Icc hxBar
  refine ⟨fun _ _ ↦ ⟨h.1, h.2.2.2.1, h.2.2.2.2.1⟩, ?_⟩
  rw [switchCount_def, Finset.sum_eq_zero fun _ _ ↦ by simp [uniformSeq]]
  exact Nat.zero_le S

private lemma uniformSeq_mem_contV (T : ℕ) {V xBar : ℝ} (hV : 0 ≤ V) (hxBar : 0 < xBar) :
    IsContinuousInstanceV T xBar V (uniformSeq xBar) := by
  have h := isGlobalMinSep_uniformOn_Icc hxBar
  refine ⟨fun _ _ ↦ ⟨h.1, h.2.2.2.1, h.2.2.2.2.1⟩, ?_⟩
  rw [tvVariation_def, Finset.sum_eq_zero fun _ _ ↦ by simp [uniformSeq]]
  exact hV

private lemma isGlobalMinSep_weaken {α₁ α₂ xBar : ℝ} {μ : Measure ℝ} (hα : 0 < α₁)
    (hle : α₁ ≤ α₂) (hsep : IsGlobalMinSep α₂ xBar μ) : IsGlobalMinSep α₁ xBar μ :=
  ⟨hα, hsep.2.1, hsep.2.2.1, hsep.2.2.2.1, fun x hx ↦
    ⟨(hsep.2.2.2.2 x hx).1, hle.trans (hsep.2.2.2.2 x hx).2⟩⟩

private lemma uniformSeq_mem_minSepS (T S : ℕ) {xBar α : ℝ} (hxBar : 0 < xBar) (hα : 0 < α)
    (hαx : α * xBar ≤ 1) : IsMinSepInstanceS T xBar α S (uniformSeq xBar) :=
  ⟨uniformSeq_mem_contS T S hxBar, fun _ _ ↦
    isGlobalMinSep_weaken hα (by rw [← one_div]; exact (le_div_iff₀ hxBar).mpr hαx)
      (isGlobalMinSep_uniformOn_Icc hxBar).2⟩

private lemma uniformSeq_mem_minSepV (T : ℕ) {V xBar α : ℝ} (hV : 0 ≤ V) (hxBar : 0 < xBar)
    (hα : 0 < α) (hαx : α * xBar ≤ 1) : IsMinSepInstanceV T xBar α V (uniformSeq xBar) :=
  ⟨uniformSeq_mem_contV T hV hxBar, fun _ _ ↦
    isGlobalMinSep_weaken hα (by rw [← one_div]; exact (le_div_iff₀ hxBar).mpr hαx)
      (isGlobalMinSep_uniformOn_Icc hxBar).2⟩

private lemma expectedDynamicRegret_le_two_mul {T : ℕ} {xBar : ℝ} (hxBar : 0 ≤ xBar)
    (π : CausalPolicy T) {G : ℕ → Measure ℝ}
    (hprob : ∀ t < T, IsProbabilityMeasure (G t))
    (hsupp : ∀ t < T, G t (Set.Icc 0 xBar)ᶜ = 0) :
    expectedDynamicRegret 1 1 xBar T π G ≤ (T : ℝ) * (2 * xBar) := by
  have _ : ∀ i : Fin T, IsProbabilityMeasure (G i.val) := fun i ↦ hprob i.val i.isLt
  rw [expectedDynamicRegret_def]
  refine (Finset.sum_le_sum (g := fun _ ↦ 2 * xBar) fun t _ ↦ ?_).trans_eq (by simp)
  have hcost_le : ∀ x ∈ Set.Icc 0 xBar, newsvendorCost 1 1 (G t.val) x ≤ 2 * xBar := fun x hx ↦ by
    refine (integral_mono_ae (integrable_newsvendorLoss (hsupp t.val t.isLt) x)
      (integrable_const ((1 + 1 : ℝ) * xBar))
      ((ae_iff.mpr (hsupp t.val t.isLt)).mono fun _ hd ↦
        newsvendorLoss_le_of_mem_Icc zero_le_one zero_le_one hx hd)).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]; ring
  have hint : Integrable (fun ω : Fin T → ℝ ↦
      newsvendorCost 1 1 (G t.val) (clampOrder xBar (π.decide t (historyPrefix t ω))) -
        optNewsvendorCost 1 1 xBar (G t.val))
      (Measure.pi fun i : Fin T ↦ G i.val) := by
    have hmeas : Measurable (fun ω : Fin T → ℝ ↦
        newsvendorCost 1 1 (G t.val) (clampOrder xBar (π.decide t (historyPrefix t ω))) -
          optNewsvendorCost 1 1 xBar (G t.val)) :=
      ((stronglyMeasurable_newsvendorCost _).measurable.comp
        ((measurable_clampOrder xBar).comp
          ((π.measurable_decide t).comp (measurable_historyPrefix t)))).sub measurable_const
    refine Integrable.of_bound hmeas.aestronglyMeasurable (2 * xBar) (ae_of_all _ fun ω ↦ ?_)
    have h0 := optNewsvendorCost_nonneg zero_le_one zero_le_one hxBar (G t.val)
    have h1 := optNewsvendorCost_le zero_le_one zero_le_one (G t.val)
      (clampOrder_mem_Icc hxBar (π.decide t (historyPrefix t ω)))
    have h2 := hcost_le _ (clampOrder_mem_Icc hxBar (π.decide t (historyPrefix t ω)))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1)]; linarith
  refine (integral_mono hint (integrable_const (2 * xBar)) fun ω ↦ ?_).trans_eq
    (by simp [integral_const, probReal_univ])
  have h0 := optNewsvendorCost_nonneg zero_le_one zero_le_one hxBar (G t.val)
  have h2 := hcost_le _ (clampOrder_mem_Icc hxBar (π.decide t (historyPrefix t ω)))
  dsimp only
  linarith

private lemma expectedDynamicRegret_nonneg {T : ℕ} {xBar : ℝ} (hxBar : 0 ≤ xBar)
    (π : CausalPolicy T) (G : ℕ → Measure ℝ) :
    0 ≤ expectedDynamicRegret 1 1 xBar T π G := by
  rw [expectedDynamicRegret_def]
  exact Finset.sum_nonneg fun t _ ↦ integral_nonneg fun ω ↦
    sub_nonneg.mpr (optNewsvendorCost_le zero_le_one zero_le_one _ (clampOrder_mem_Icc hxBar _))

private lemma bddAbove_expectedDynamicRegret' {T : ℕ} {xBar : ℝ} (hxBar : 0 ≤ xBar)
    (P : (ℕ → Measure ℝ) → Prop)
    (hP : ∀ G, P G → ∀ t < T, IsProbabilityMeasure (G t) ∧ G t (Set.Icc 0 xBar)ᶜ = 0)
    (π : CausalPolicy T) :
    BddAbove (Set.range fun G : {G // P G} ↦ expectedDynamicRegret 1 1 xBar T π G.1) :=
  ⟨(T : ℝ) * (2 * xBar), by
    rintro _ ⟨G, rfl⟩
    exact expectedDynamicRegret_le_two_mul hxBar π
      (fun t ht ↦ (hP G.1 G.2 t ht).1) (fun t ht ↦ (hP G.1 G.2 t ht).2)⟩

private lemma bddAbove_expectedDynamicRegretRand' {T : ℕ} {xBar : ℝ} (hxBar : 0 ≤ xBar)
    (P : (ℕ → Measure ℝ) → Prop)
    (hP : ∀ G, P G → ∀ t < T, IsProbabilityMeasure (G t) ∧ G t (Set.Icc 0 xBar)ᶜ = 0)
    {Ω : Type*} [MeasurableSpace Ω] (ρ : RandCausalPolicy Ω T) :
    BddAbove (Set.range fun G : {G // P G} ↦ expectedDynamicRegretRand 1 1 xBar T ρ G.1) := by
  have _ := ρ.isProb_seed
  refine ⟨(T : ℝ) * (2 * xBar), ?_⟩
  rintro _ ⟨G, rfl⟩
  dsimp only
  rw [expectedDynamicRegret_randCausal_eq zero_le_one zero_le_one hxBar ρ
    (fun t ht ↦ (hP G.1 G.2 t ht).1) (fun t ht ↦ (hP G.1 G.2 t ht).2)]
  exact (integral_mono_of_nonneg (ae_of_all _ fun u ↦ expectedDynamicRegret_nonneg hxBar _ _)
    (integrable_const _) (ae_of_all _ fun u ↦ expectedDynamicRegret_le_two_mul hxBar
      (ρ.fixSeed u) (fun t ht ↦ (hP G.1 G.2 t ht).1)
      (fun t ht ↦ (hP G.1 G.2 t ht).2))).trans_eq (by simp [integral_const, probReal_univ])

private lemma mem_Icc_minimax_scaled {T : ℕ} {xBar L : ℝ} (hxBar : 0 ≤ xBar)
    (P : (ℕ → Measure ℝ) → Prop)
    (hP : ∀ G, P G → ∀ t < T, IsProbabilityMeasure (G t) ∧ G t (Set.Icc 0 xBar)ᶜ = 0)
    {G₀ : ℕ → Measure ℝ} (hG₀ : P G₀)
    (hLB : L ≤ ⨅ π : CausalPolicy T, ⨆ G : {G // P G}, expectedDynamicRegret 1 1 xBar T π G.1) :
    L ≤ ⨅ π : {π : CausalPolicy T // ∀ t hist, π.decide t hist ∈ Set.Icc 0 xBar},
      ⨆ G : {G // P G}, ∑ t : Fin T, ∫ ω,
        (newsvendorCost 1 1 (G.1 t.val) (π.1.decide t (historyPrefix t ω)) -
          optNewsvendorCost 1 1 xBar (G.1 t.val)) ∂(Measure.pi fun i : Fin T ↦ G.1 i.val) := by
  have _ : Nonempty {π : CausalPolicy T // ∀ t hist, π.decide t hist ∈ Set.Icc 0 xBar} :=
    ⟨⟨{ decide := fun _ _ ↦ 0, measurable_decide := fun _ ↦ measurable_const },
      fun _ _ ↦ ⟨le_rfl, hxBar⟩⟩⟩
  refine le_ciInf fun π ↦ ?_
  rw [show (fun G : {G // P G} ↦ ∑ t : Fin T, ∫ ω,
      (newsvendorCost 1 1 (G.1 t.val) (π.1.decide t (historyPrefix t ω)) -
        optNewsvendorCost 1 1 xBar (G.1 t.val)) ∂(Measure.pi fun i : Fin T ↦ G.1 i.val)) =
      fun G : {G // P G} ↦ expectedDynamicRegret 1 1 xBar T π.1 G.1 from
    funext fun G ↦ (expectedDynamicRegret_eq_of_mem_Icc π.2 G.1).symm]
  exact hLB.trans (ciInf_le ⟨0, by
    rintro _ ⟨π', rfl⟩
    exact le_ciSup_of_le (bddAbove_expectedDynamicRegret' hxBar P hP π') ⟨G₀, hG₀⟩
      (expectedDynamicRegret_nonneg hxBar π' G₀)⟩ π.1)

/-- Scaled `\label{thm:lb-str}` (part 1): `Ω(xBar * S * log(T / (8S)))` deterministic minimax
dynamic regret lower bound for arbitrary `0 < xBar`, `0 < α` with `α * xBar ≤ 1 / 2`. -/
theorem thm_lb_str_switch_scaled {T S : ℕ} {xBar α : ℝ} (hT : 1 ≤ T) (hxBar : 0 < xBar)
    (hα : 0 < α) (hαx : α * xBar ≤ 1 / 2) :
    xBar * ((1 / (400 * Real.pi ^ 2)) * (S : ℝ) * Real.log ((T : ℝ) / (8 * (S : ℝ)))) ≤
      ⨅ π : CausalPolicy T, ⨆ G : {G // IsMinSepInstanceS T xBar α S G},
        expectedDynamicRegret 1 1 xBar T π G.1 := by
  have _ : Nonempty {G // IsMinSepInstanceS T 1 (1 / 2) S G} :=
    ⟨⟨uniformSeq 1, uniformSeq_mem_minSepS T S one_pos (by norm_num) (by norm_num)⟩⟩
  refine le_ciInf fun π ↦ ?_
  have hunit := (thm_lb_str_switch (S := S) hT).trans (ciInf_le ⟨0, by
    rintro _ ⟨π', rfl⟩
    exact le_ciSup_of_le (bddAbove_expectedDynamicRegret' zero_le_one _
        (fun _ hG t ht ↦ ⟨(hG.1.1 t ht).1, (hG.1.1 t ht).2.1⟩) π')
      ⟨uniformSeq 1, uniformSeq_mem_minSepS T S one_pos (by norm_num) (by norm_num)⟩
      (expectedDynamicRegret_nonneg zero_le_one π' _)⟩ (pullbackCausalPolicy xBar π))
  have hsup : ⨆ G₀ : {G₀ // IsMinSepInstanceS T 1 (1 / 2) S G₀},
        expectedDynamicRegret 1 1 1 T (pullbackCausalPolicy xBar π) G₀.1 ≤
      xBar⁻¹ * ⨆ G : {G // IsMinSepInstanceS T xBar α S G},
        expectedDynamicRegret 1 1 xBar T π G.1 := by
    refine ciSup_le fun G₀ ↦ ?_
    have hmem := scale_minSepInstanceS hxBar hα hαx G₀.2
    have heq := expectedDynamicRegret_scaleMeasure hxBar π (fun t ht ↦ (G₀.2.1.1 t ht).1)
    have hle := le_ciSup (bddAbove_expectedDynamicRegret' hxBar.le _
      (fun _ hG t ht ↦ ⟨(hG.1.1 t ht).1, (hG.1.1 t ht).2.1⟩) π) ⟨_, hmem⟩
    rw [heq] at hle
    exact (le_inv_mul_iff₀ hxBar).mpr (by linarith)
  exact (le_inv_mul_iff₀ hxBar).mp (hunit.trans hsup)

/-- Feasible `[0, xBar]`-valued causal-policy variant of `thm_lb_str_switch_scaled`. -/
theorem thm_lb_str_switch_scaled_mem_Icc {T S : ℕ} {xBar α : ℝ} (hT : 1 ≤ T) (hxBar : 0 < xBar)
    (hα : 0 < α) (hαx : α * xBar ≤ 1 / 2) :
    xBar * ((1 / (400 * Real.pi ^ 2)) * (S : ℝ) * Real.log ((T : ℝ) / (8 * (S : ℝ)))) ≤
      ⨅ π : {π : CausalPolicy T // ∀ t hist, π.decide t hist ∈ Set.Icc 0 xBar},
        ⨆ G : {G // IsMinSepInstanceS T xBar α S G},
          ∑ t : Fin T, ∫ ω, (newsvendorCost 1 1 (G.1 t.val) (π.1.decide t (historyPrefix t ω)) -
            optNewsvendorCost 1 1 xBar (G.1 t.val)) ∂(Measure.pi fun i : Fin T ↦ G.1 i.val) :=
  mem_Icc_minimax_scaled hxBar.le (IsMinSepInstanceS T xBar α S)
    (fun _ hG t ht ↦ ⟨(hG.1.1 t ht).1, (hG.1.1 t ht).2.1⟩)
    (uniformSeq_mem_minSepS T S hxBar hα (hαx.trans (by norm_num)))
    (thm_lb_str_switch_scaled hT hxBar hα hαx)

/-- Randomized-policy corollary of `thm_lb_str_switch_scaled`. -/
theorem thm_lb_str_switch_scaled_rand {T S : ℕ} {xBar α : ℝ} (hT : 1 ≤ T) (hxBar : 0 < xBar)
    (hα : 0 < α) (hαx : α * xBar ≤ 1 / 2) {Ω : Type*} [MeasurableSpace Ω]
    (ρ : RandCausalPolicy Ω T) :
    xBar * ((1 / (400 * Real.pi ^ 2)) * (S : ℝ) * Real.log ((T : ℝ) / (8 * (S : ℝ)))) ≤
      ⨆ G : {G // IsMinSepInstanceS T xBar α S G},
        expectedDynamicRegretRand 1 1 xBar T ρ G.1 := by
  have _ : Nonempty {G // IsMinSepInstanceS T 1 (1 / 2) S G} :=
    ⟨⟨uniformSeq 1, uniformSeq_mem_minSepS T S one_pos (by norm_num) (by norm_num)⟩⟩
  have hunit := thm_lb_str_switch_rand (S := S) hT (pullbackRandCausalPolicy xBar ρ)
  have hsup : ⨆ G₀ : {G₀ // IsMinSepInstanceS T 1 (1 / 2) S G₀},
        expectedDynamicRegretRand 1 1 1 T (pullbackRandCausalPolicy xBar ρ) G₀.1 ≤
      xBar⁻¹ * ⨆ G : {G // IsMinSepInstanceS T xBar α S G},
        expectedDynamicRegretRand 1 1 xBar T ρ G.1 := by
    refine ciSup_le fun G₀ ↦ ?_
    have hmem := scale_minSepInstanceS hxBar hα hαx G₀.2
    have heq := expectedDynamicRegretRand_scaleMeasure hxBar ρ (fun t ht ↦ (G₀.2.1.1 t ht).1)
    have hle := le_ciSup (bddAbove_expectedDynamicRegretRand' hxBar.le _
      (fun _ hG t ht ↦ ⟨(hG.1.1 t ht).1, (hG.1.1 t ht).2.1⟩) ρ) ⟨_, hmem⟩
    rw [heq] at hle
    exact (le_inv_mul_iff₀ hxBar).mpr (by linarith)
  exact (le_inv_mul_iff₀ hxBar).mp (hunit.trans hsup)

/-- Scaled `\label{thm:lb-str}` (part 2): `Ω(xBar * V^(2/3) * T^(1/3))` deterministic minimax
dynamic regret lower bound for arbitrary `0 < xBar`, `0 < α` with `α * xBar ≤ 1 / 2`. -/
theorem thm_lb_str_tv_scaled {T : ℕ} {V xBar α : ℝ} (hT : 1 ≤ T) (hV0 : 0 ≤ V)
    (hVT : V ≤ (T : ℝ)) (hxBar : 0 < xBar) (hα : 0 < α) (hαx : α * xBar ≤ 1 / 2) :
    xBar * ((Real.exp (-16) / 128) * V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3)) ≤
      ⨅ π : CausalPolicy T, ⨆ G : {G // IsMinSepInstanceV T xBar α V G},
        expectedDynamicRegret 1 1 xBar T π G.1 := by
  have _ : Nonempty {G // IsMinSepInstanceV T 1 (1 / 2) V G} :=
    ⟨⟨uniformSeq 1, uniformSeq_mem_minSepV T hV0 one_pos (by norm_num) (by norm_num)⟩⟩
  refine le_ciInf fun π ↦ ?_
  have hunit := (thm_lb_str_tv hT hV0 hVT).trans (ciInf_le ⟨0, by
    rintro _ ⟨π', rfl⟩
    exact le_ciSup_of_le (bddAbove_expectedDynamicRegret' zero_le_one _
        (fun _ hG t ht ↦ ⟨(hG.1.1 t ht).1, (hG.1.1 t ht).2.1⟩) π')
      ⟨uniformSeq 1, uniformSeq_mem_minSepV T hV0 one_pos (by norm_num) (by norm_num)⟩
      (expectedDynamicRegret_nonneg zero_le_one π' _)⟩ (pullbackCausalPolicy xBar π))
  have hsup : ⨆ G₀ : {G₀ // IsMinSepInstanceV T 1 (1 / 2) V G₀},
        expectedDynamicRegret 1 1 1 T (pullbackCausalPolicy xBar π) G₀.1 ≤
      xBar⁻¹ * ⨆ G : {G // IsMinSepInstanceV T xBar α V G},
        expectedDynamicRegret 1 1 xBar T π G.1 := by
    refine ciSup_le fun G₀ ↦ ?_
    have hmem := scale_minSepInstanceV hxBar hα hαx G₀.2
    have heq := expectedDynamicRegret_scaleMeasure hxBar π (fun t ht ↦ (G₀.2.1.1 t ht).1)
    have hle := le_ciSup (bddAbove_expectedDynamicRegret' hxBar.le _
      (fun _ hG t ht ↦ ⟨(hG.1.1 t ht).1, (hG.1.1 t ht).2.1⟩) π) ⟨_, hmem⟩
    rw [heq] at hle
    exact (le_inv_mul_iff₀ hxBar).mpr (by linarith)
  exact (le_inv_mul_iff₀ hxBar).mp (hunit.trans hsup)

/-- Feasible `[0, xBar]`-valued causal-policy variant of `thm_lb_str_tv_scaled`. -/
theorem thm_lb_str_tv_scaled_mem_Icc {T : ℕ} {V xBar α : ℝ} (hT : 1 ≤ T) (hV0 : 0 ≤ V)
    (hVT : V ≤ (T : ℝ)) (hxBar : 0 < xBar) (hα : 0 < α) (hαx : α * xBar ≤ 1 / 2) :
    xBar * ((Real.exp (-16) / 128) * V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3)) ≤
      ⨅ π : {π : CausalPolicy T // ∀ t hist, π.decide t hist ∈ Set.Icc 0 xBar},
        ⨆ G : {G // IsMinSepInstanceV T xBar α V G},
          ∑ t : Fin T, ∫ ω, (newsvendorCost 1 1 (G.1 t.val) (π.1.decide t (historyPrefix t ω)) -
            optNewsvendorCost 1 1 xBar (G.1 t.val)) ∂(Measure.pi fun i : Fin T ↦ G.1 i.val) :=
  mem_Icc_minimax_scaled hxBar.le (IsMinSepInstanceV T xBar α V)
    (fun _ hG t ht ↦ ⟨(hG.1.1 t ht).1, (hG.1.1 t ht).2.1⟩)
    (uniformSeq_mem_minSepV T hV0 hxBar hα (hαx.trans (by norm_num)))
    (thm_lb_str_tv_scaled hT hV0 hVT hxBar hα hαx)

/-- Randomized-policy corollary of `thm_lb_str_tv_scaled`. -/
theorem thm_lb_str_tv_scaled_rand {T : ℕ} {V xBar α : ℝ} (hT : 1 ≤ T) (hV0 : 0 ≤ V)
    (hVT : V ≤ (T : ℝ)) (hxBar : 0 < xBar) (hα : 0 < α) (hαx : α * xBar ≤ 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] (ρ : RandCausalPolicy Ω T) :
    xBar * ((Real.exp (-16) / 128) * V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3)) ≤
      ⨆ G : {G // IsMinSepInstanceV T xBar α V G},
        expectedDynamicRegretRand 1 1 xBar T ρ G.1 := by
  have _ : Nonempty {G // IsMinSepInstanceV T 1 (1 / 2) V G} :=
    ⟨⟨uniformSeq 1, uniformSeq_mem_minSepV T hV0 one_pos (by norm_num) (by norm_num)⟩⟩
  have hunit := thm_lb_str_tv_rand hT hV0 hVT (pullbackRandCausalPolicy xBar ρ)
  have hsup : ⨆ G₀ : {G₀ // IsMinSepInstanceV T 1 (1 / 2) V G₀},
        expectedDynamicRegretRand 1 1 1 T (pullbackRandCausalPolicy xBar ρ) G₀.1 ≤
      xBar⁻¹ * ⨆ G : {G // IsMinSepInstanceV T xBar α V G},
        expectedDynamicRegretRand 1 1 xBar T ρ G.1 := by
    refine ciSup_le fun G₀ ↦ ?_
    have hmem := scale_minSepInstanceV hxBar hα hαx G₀.2
    have heq := expectedDynamicRegretRand_scaleMeasure hxBar ρ (fun t ht ↦ (G₀.2.1.1 t ht).1)
    have hle := le_ciSup (bddAbove_expectedDynamicRegretRand' hxBar.le _
      (fun _ hG t ht ↦ ⟨(hG.1.1 t ht).1, (hG.1.1 t ht).2.1⟩) ρ) ⟨_, hmem⟩
    rw [heq] at hle
    exact (le_inv_mul_iff₀ hxBar).mpr (by linarith)
  exact (le_inv_mul_iff₀ hxBar).mp (hunit.trans hsup)

end ScaledMinSepLowerBounds

/-! ### 2. Sharpness at `α * xBar = 1` and Compiling Errata Counterexamples -/

section SharpnessAndCounterexamples

private lemma monotoneOn_cdf_sub {α xBar : ℝ} {μ : Measure ℝ}
    (hsep : IsGlobalMinSep α xBar μ) :
    MonotoneOn (fun x ↦ cdf μ x - α * x) (Set.Icc 0 xBar) := by
  have hcont : ContinuousOn (fun x ↦ cdf μ x - α * x) (Set.Icc 0 xBar) :=
    hsep.2.2.2.1.continuousOn.sub (continuous_const.mul continuous_id).continuousOn
  have hdiff : DifferentiableOn ℝ (fun x ↦ cdf μ x - α * x) (interior (Set.Icc 0 xBar)) := by
    intro x hx; rw [interior_Icc] at hx
    have hd := (hsep.2.2.2.2 x (Set.Ioo_subset_Icc_self hx)).1.differentiableAt
      (Icc_mem_nhds hx.1 hx.2)
    exact (hd.fun_sub (differentiableAt_id.const_mul α)).differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 xBar) hcont hdiff fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hmem : Set.Icc 0 xBar ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hd := (hsep.2.2.2.2 x (Set.Ioo_subset_Icc_self hx)).1.differentiableAt hmem
  have hlin : HasDerivAt (fun y : ℝ ↦ α * y) α x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul α
  rw [(hd.hasDerivAt.fun_sub hlin).deriv, ← derivWithin_of_mem_nhds hmem]
  exact sub_nonneg.mpr (hsep.2.2.2.2 x (Set.Ioo_subset_Icc_self hx)).2

/-- When `α * xBar = 1`, any measure satisfying `IsGlobalMinSep α xBar μ` must agree with
`Uniform[0, xBar]` on `[0, xBar]`: `cdf μ y = y / xBar`. -/
theorem cdf_eq_uniform_of_alpha_mul_xBar_eq_one {α xBar : ℝ} {μ : Measure ℝ}
    (hsep : IsGlobalMinSep α xBar μ) (hαx : α * xBar = 1) {y : ℝ}
    (hy : y ∈ Set.Icc 0 xBar) :
    cdf μ y = y / xBar := by
  have hmono := monotoneOn_cdf_sub hsep
  have h0 : 0 ≤ cdf μ y - α * y :=
    (by linarith [cdf_nonneg μ 0] : 0 ≤ cdf μ 0 - α * 0).trans
      (hmono (Set.left_mem_Icc.mpr hsep.2.1.le) hy hy.1)
  have h1 : cdf μ y - α * y ≤ 0 :=
    (hmono hy (Set.right_mem_Icc.mpr hsep.2.1.le) hy.2).trans
      (by linarith [cdf_le_one μ xBar])
  have hα_eq : α = 1 / xBar := eq_one_div_of_mul_eq_one_left hαx
  have heq : cdf μ y = α * y := by linarith
  rw [heq, hα_eq]; ring

/-- Under `α * xBar = 1`, `xBar / 2` attains `optNewsvendorCost 1 1 xBar μ` for every
`IsGlobalMinSep α xBar μ` probability measure. -/
theorem newsvendorCost_half_eq_opt_of_alpha_mul_xBar_eq_one {α xBar : ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsep : IsGlobalMinSep α xBar μ) (hαx : α * xBar = 1) :
    newsvendorCost 1 1 μ (xBar / 2) = optNewsvendorCost 1 1 xBar μ := by
  have hx : xBar / 2 ∈ Set.Icc 0 xBar := ⟨by linarith [hsep.2.1], by linarith [hsep.2.1]⟩
  have hgrad : newsvendorGrad 1 1 μ (xBar / 2) = 0 := by
    rw [newsvendorGrad_def, cdf_eq_uniform_of_alpha_mul_xBar_eq_one hsep hαx hx]
    field_simp [hsep.2.1.ne']; ring
  have hmin := (hsep.isMinOn_iff_newsvendorGrad_eq_zero zero_le_one zero_le_one
    (by norm_num) hx).mpr hgrad
  refine le_antisymm ?_ (optNewsvendorCost_le zero_le_one zero_le_one μ hx)
  rw [optNewsvendorCost_def]
  refine le_csInf ((Set.nonempty_Icc.mpr hsep.2.1.le).image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hmin hz

/-- Sharpness at `α * xBar = 1`: the constant policy `xBar / 2` achieves `0` regret on every
`IsMinSepInstanceS T xBar α S` and `IsMinSepInstanceV T xBar α V`, so both minimax values
collapse to `0`. -/
theorem minimax_regret_eq_zero_of_alpha_mul_xBar_eq_one {T S : ℕ} {V xBar α : ℝ}
    (hV : 0 ≤ V) (hα : 0 < α) (hxBar : 0 < xBar) (hαx : α * xBar = 1) :
    (⨅ π : CausalPolicy T, ⨆ G : {G // IsMinSepInstanceS T xBar α S G},
      expectedDynamicRegret 1 1 xBar T π G.1) = 0 ∧
    (⨅ π : CausalPolicy T, ⨆ G : {G // IsMinSepInstanceV T xBar α V G},
      expectedDynamicRegret 1 1 xBar T π G.1) = 0 := by
  let π₀ : CausalPolicy T :=
    { decide := fun _ _ ↦ xBar / 2, measurable_decide := fun _ ↦ measurable_const }
  have hmem : ∀ (t : Fin T) (hist : Fin t.val → ℝ), π₀.decide t hist ∈ Set.Icc 0 xBar :=
    fun _ _ ↦ by dsimp only [π₀]; exact ⟨by linarith, by linarith⟩
  have hzero : ∀ {G : ℕ → Measure ℝ},
      (∀ t < T, IsProbabilityMeasure (G t)) →
      (∀ t < T, IsGlobalMinSep α xBar (G t)) →
      expectedDynamicRegret 1 1 xBar T π₀ G = 0 := fun {G} hprob hsep ↦ by
    rw [expectedDynamicRegret_eq_of_mem_Icc hmem]
    refine Finset.sum_eq_zero fun t _ ↦ integral_eq_zero_of_ae (ae_of_all _ fun ω ↦ ?_)
    have _ := hprob t.val t.isLt
    change newsvendorCost 1 1 (G t.val) (π₀.decide t (historyPrefix t ω)) -
        optNewsvendorCost 1 1 xBar (G t.val) = 0
    rw [show π₀.decide t (historyPrefix t ω) = xBar / 2 from rfl,
      newsvendorCost_half_eq_opt_of_alpha_mul_xBar_eq_one (hsep t.val t.isLt) hαx, sub_self]
  have hS0 := uniformSeq_mem_minSepS T S hxBar hα (le_of_eq hαx)
  have hV0 := uniformSeq_mem_minSepV T hV hxBar hα (le_of_eq hαx)
  have _ : Nonempty {G // IsMinSepInstanceS T xBar α S G} := ⟨_, hS0⟩
  have _ : Nonempty {G // IsMinSepInstanceV T xBar α V G} := ⟨_, hV0⟩
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · refine (ciInf_le ⟨0, by
      rintro _ ⟨π, rfl⟩
      exact le_ciSup_of_le (bddAbove_expectedDynamicRegret' hxBar.le _
          (fun _ hG t ht ↦ ⟨(hG.1.1 t ht).1, (hG.1.1 t ht).2.1⟩) π) ⟨_, hS0⟩
        (expectedDynamicRegret_nonneg hxBar.le π _)⟩ π₀).trans ?_
    refine ciSup_le fun G ↦ le_of_eq (hzero (fun t ht ↦ (G.2.1.1 t ht).1) G.2.2)
  · exact le_ciInf fun π ↦ le_ciSup_of_le (bddAbove_expectedDynamicRegret' hxBar.le _
      (fun _ hG t ht ↦ ⟨(hG.1.1 t ht).1, (hG.1.1 t ht).2.1⟩) π) ⟨_, hS0⟩
      (expectedDynamicRegret_nonneg hxBar.le π _)
  · refine (ciInf_le ⟨0, by
      rintro _ ⟨π, rfl⟩
      exact le_ciSup_of_le (bddAbove_expectedDynamicRegret' hxBar.le _
          (fun _ hG t ht ↦ ⟨(hG.1.1 t ht).1, (hG.1.1 t ht).2.1⟩) π) ⟨_, hV0⟩
        (expectedDynamicRegret_nonneg hxBar.le π _)⟩ π₀).trans ?_
    refine ciSup_le fun G ↦ le_of_eq (hzero (fun t ht ↦ (G.2.1.1 t ht).1) G.2.2)
  · exact le_ciInf fun π ↦ le_ciSup_of_le (bddAbove_expectedDynamicRegret' hxBar.le _
      (fun _ hG t ht ↦ ⟨(hG.1.1 t ht).1, (hG.1.1 t ht).2.1⟩) π) ⟨_, hV0⟩
      (expectedDynamicRegret_nonneg hxBar.le π _)

private lemma exp_neg_16_gt : (4 / 11 : ℝ) ^ 16 < Real.exp (-16) := by
  have h1 : Real.exp 1 < 11 / 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have h16 : Real.exp 16 < (11 / 4 : ℝ) ^ 16 := by
    rw [show (16 : ℝ) = (16 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
  rw [Real.exp_neg, show (4 / 11 : ℝ) ^ 16 = ((11 / 4 : ℝ) ^ 16)⁻¹ by norm_num]
  exact inv_strictAnti₀ (Real.exp_pos 16) h16

private lemma minimax_le_two_mul_xBar {T : ℕ} {xBar : ℝ} (hxBar : 0 ≤ xBar)
    (P : (ℕ → Measure ℝ) → Prop)
    (hP : ∀ G, P G → ∀ t < T, IsProbabilityMeasure (G t) ∧ G t (Set.Icc 0 xBar)ᶜ = 0)
    {G₀ : ℕ → Measure ℝ} (hG₀ : P G₀) :
    (⨅ π : CausalPolicy T, ⨆ G : {G // P G}, expectedDynamicRegret 1 1 xBar T π G.1) ≤
      (T : ℝ) * (2 * xBar) := by
  have _ : Nonempty {G // P G} := ⟨_, hG₀⟩
  let π₀ : CausalPolicy T :=
    { decide := fun _ _ ↦ 0, measurable_decide := fun _ ↦ measurable_const }
  refine (ciInf_le ⟨0, by
    rintro _ ⟨π, rfl⟩
    exact le_ciSup_of_le (bddAbove_expectedDynamicRegret' hxBar P hP π) ⟨G₀, hG₀⟩
      (expectedDynamicRegret_nonneg hxBar π G₀)⟩ π₀).trans ?_
  refine ciSup_le fun G ↦ expectedDynamicRegret_le_two_mul hxBar π₀
    (fun t ht ↦ (hP G.1 G.2 t ht).1) (fun t ht ↦ (hP G.1 G.2 t ht).2)

/-- Refutes the printed unscaled lower bound of `\label{thm:lb_cxv}` (1) when `xBar < 4`
(`T = 1, S = 1, xBar = 1 / 10 ^ 10`). -/
theorem not_thm_lb_cxv_switch_small_xBar :
    (∃ G, IsContinuousInstanceS 1 (1 / 10 ^ 10) 1 G) ∧
      ¬ ((Real.exp (-16) / 4) * Real.sqrt ((1 : ℝ) * 1) ≤
        ⨅ π : CausalPolicy 1, ⨆ G : {G // IsContinuousInstanceS 1 (1 / 10 ^ 10) 1 G},
          expectedDynamicRegret 1 1 (1 / 10 ^ 10) 1 π G.1) := by
  have hG₀ : IsContinuousInstanceS 1 (1 / 10 ^ 10) 1 (uniformSeq (1 / 10 ^ 10)) :=
    uniformSeq_mem_contS 1 1 (by norm_num)
  refine ⟨⟨_, hG₀⟩, not_le.mpr ?_⟩
  have hmax := minimax_le_two_mul_xBar (T := 1) (xBar := 1 / 10 ^ 10) (by norm_num)
    (IsContinuousInstanceS 1 (1 / 10 ^ 10) 1)
    (fun _ hG t ht ↦ ⟨(hG.1 t ht).1, (hG.1 t ht).2.1⟩) hG₀
  have hnum : ((1 : ℕ) : ℝ) * (2 * (1 / 10 ^ 10 : ℝ)) < (4 / 11 : ℝ) ^ 16 / 4 := by
    norm_num
  have hrhs : (4 / 11 : ℝ) ^ 16 / 4 < (Real.exp (-16) / 4) * Real.sqrt ((1 : ℝ) * 1) := by
    rw [show Real.sqrt ((1 : ℝ) * 1) = 1 by norm_num, mul_one]; gcongr; exact exp_neg_16_gt
  exact hmax.trans_lt (hnum.trans hrhs)

/-- Refutes the printed lower bound of `\label{thm:lb_cxv}` (1) when `S > T`
(`T = 1, xBar = 4, S = 10 ^ 20`). -/
theorem not_thm_lb_cxv_switch_S_gt_T :
    (∃ G, IsContinuousInstanceS 1 4 (10 ^ 20) G) ∧
      (⨅ π : CausalPolicy 1, ⨆ G : {G // IsContinuousInstanceS 1 4 (10 ^ 20) G},
        expectedDynamicRegret 1 1 4 1 π G.1) <
        (Real.exp (-16) / 4) * Real.sqrt ((10 ^ 20 : ℝ) * (1 : ℝ)) := by
  have hG₀ : IsContinuousInstanceS 1 4 (10 ^ 20) (uniformSeq 4) :=
    uniformSeq_mem_contS 1 (10 ^ 20) (by norm_num)
  refine ⟨⟨_, hG₀⟩, ?_⟩
  have hmax := minimax_le_two_mul_xBar (T := 1) (xBar := 4) (by norm_num)
    (IsContinuousInstanceS 1 4 (10 ^ 20))
    (fun _ hG t ht ↦ ⟨(hG.1 t ht).1, (hG.1 t ht).2.1⟩) hG₀
  have hsq : Real.sqrt ((10 ^ 20 : ℝ) * (1 : ℝ)) = (10 : ℝ) ^ 10 := by
    rw [mul_one, show (10 ^ 20 : ℝ) = ((10 : ℝ) ^ 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnum : ((1 : ℕ) : ℝ) * (2 * (4 : ℝ)) < ((4 / 11 : ℝ) ^ 16 / 4) * (10 : ℝ) ^ 10 := by
    norm_num
  have hrhs : ((4 / 11 : ℝ) ^ 16 / 4) * (10 : ℝ) ^ 10 <
      (Real.exp (-16) / 4) * Real.sqrt ((10 ^ 20 : ℝ) * (1 : ℝ)) := by
    rw [hsq]; gcongr; exact exp_neg_16_gt
  exact hmax.trans_lt (hnum.trans hrhs)

/-- Refutes the printed lower bound of `\label{thm:lb_cxv}` (2) when `V > T`
(`T = 1, xBar = 4, V = 10 ^ 36`). -/
theorem not_thm_lb_cxv_tv_V_gt_T :
    (∃ G, IsContinuousInstanceV 1 4 (10 ^ 36) G) ∧
      (⨅ π : CausalPolicy 1, ⨆ G : {G // IsContinuousInstanceV 1 4 (10 ^ 36) G},
        expectedDynamicRegret 1 1 4 1 π G.1) <
        (Real.exp (-16) / 16) * ((10 ^ 36 : ℝ)) ^ ((1 : ℝ) / 3) * (1 : ℝ) ^ ((2 : ℝ) / 3) := by
  have hG₀ : IsContinuousInstanceV 1 4 (10 ^ 36) (uniformSeq 4) :=
    uniformSeq_mem_contV 1 (by norm_num) (by norm_num)
  refine ⟨⟨_, hG₀⟩, ?_⟩
  have hmax := minimax_le_two_mul_xBar (T := 1) (xBar := 4) (by norm_num)
    (IsContinuousInstanceV 1 4 (10 ^ 36))
    (fun _ hG t ht ↦ ⟨(hG.1 t ht).1, (hG.1 t ht).2.1⟩) hG₀
  have hrp : ((10 ^ 36 : ℝ)) ^ ((1 : ℝ) / 3) = (10 : ℝ) ^ 12 := by
    rw [show (10 ^ 36 : ℝ) = ((10 : ℝ) ^ 12) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hnum : ((1 : ℕ) : ℝ) * (2 * (4 : ℝ)) < ((4 / 11 : ℝ) ^ 16 / 16) * (10 : ℝ) ^ 12 := by
    norm_num
  have hrhs : ((4 / 11 : ℝ) ^ 16 / 16) * (10 : ℝ) ^ 12 <
      (Real.exp (-16) / 16) * ((10 ^ 36 : ℝ)) ^ ((1 : ℝ) / 3) * (1 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [hrp, Real.one_rpow, mul_one]; gcongr; exact exp_neg_16_gt
  exact hmax.trans_lt (hnum.trans hrhs)

/-- Refutes `\label{thm:lb-str}` (1) when `α * xBar = 1` (`T = 16, S = 1, xBar = 1, α = 1`):
the minimax regret equals `0`, strictly below `(1 / (400 * π^2)) * S * log(T / (8S))`. -/
theorem not_thm_lb_str_switch_alpha_xBar_eq_one :
    (∃ G, IsMinSepInstanceS 16 1 1 1 G) ∧
      (⨅ π : CausalPolicy 16, ⨆ G : {G // IsMinSepInstanceS 16 1 1 1 G},
        expectedDynamicRegret 1 1 1 16 π G.1) = 0 ∧
      (0 : ℝ) < (1 / (400 * Real.pi ^ 2)) * (1 : ℝ) * Real.log ((16 : ℝ) / (8 * 1)) := by
  have hG₀ : IsMinSepInstanceS 16 1 1 1 (uniformSeq 1) :=
    uniformSeq_mem_minSepS 16 1 one_pos one_pos (by norm_num)
  have hzero := (minimax_regret_eq_zero_of_alpha_mul_xBar_eq_one (T := 16) (S := 1) (V := 0)
    le_rfl one_pos one_pos (by norm_num)).1
  refine ⟨⟨_, hG₀⟩, hzero, ?_⟩
  rw [show (16 : ℝ) / (8 * 1) = 2 by norm_num]
  exact mul_pos (by positivity) (Real.log_pos one_lt_two)

/-- Refutes the printed lower bound of `\label{thm:lb-str}` (2) when `V > T`
(`T = 1, xBar = 1, α = 1 / 2, V = 10 ^ 36`). -/
theorem not_thm_lb_str_tv_V_gt_T :
    (∃ G, IsMinSepInstanceV 1 1 (1 / 2) (10 ^ 36) G) ∧
      (⨅ π : CausalPolicy 1, ⨆ G : {G // IsMinSepInstanceV 1 1 (1 / 2) (10 ^ 36) G},
        expectedDynamicRegret 1 1 1 1 π G.1) <
        (Real.exp (-16) / 128) * ((10 ^ 36 : ℝ)) ^ ((2 : ℝ) / 3) * (1 : ℝ) ^ ((1 : ℝ) / 3) := by
  have hG₀ : IsMinSepInstanceV 1 1 (1 / 2) (10 ^ 36) (uniformSeq 1) :=
    uniformSeq_mem_minSepV 1 (by norm_num) one_pos (by norm_num) (by norm_num)
  refine ⟨⟨_, hG₀⟩, ?_⟩
  have hmax := minimax_le_two_mul_xBar (T := 1) (xBar := 1) zero_le_one
    (IsMinSepInstanceV 1 1 (1 / 2) (10 ^ 36))
    (fun _ hG t ht ↦ ⟨(hG.1.1 t ht).1, (hG.1.1 t ht).2.1⟩) hG₀
  have hrp : ((10 ^ 36 : ℝ)) ^ ((2 : ℝ) / 3) = (10 : ℝ) ^ 24 := by
    rw [show (10 ^ 36 : ℝ) = ((10 : ℝ) ^ 12) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hnum : ((1 : ℕ) : ℝ) * (2 * (1 : ℝ)) < ((4 / 11 : ℝ) ^ 16 / 128) * (10 : ℝ) ^ 24 := by
    norm_num
  have hrhs : ((4 / 11 : ℝ) ^ 16 / 128) * (10 : ℝ) ^ 24 <
      (Real.exp (-16) / 128) * ((10 ^ 36 : ℝ)) ^ ((2 : ℝ) / 3) * (1 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [hrp, Real.one_rpow, mul_one]; gcongr; exact exp_neg_16_gt
  exact hmax.trans_lt (hnum.trans hrhs)

/-- Refutes the printed unscaled lower bound of `\label{thm:lb-str}` (2) when `xBar < 1`
(`T = 1, xBar = 1 / 10 ^ 10, α = 1, V = 1`, where `α * xBar ≤ 1 / 2` and `V ≤ T` hold). -/
theorem not_thm_lb_str_tv_small_xBar :
    (∃ G, IsMinSepInstanceV 1 (1 / 10 ^ 10) 1 1 G) ∧
      (⨅ π : CausalPolicy 1, ⨆ G : {G // IsMinSepInstanceV 1 (1 / 10 ^ 10) 1 1 G},
        expectedDynamicRegret 1 1 (1 / 10 ^ 10) 1 π G.1) <
        (Real.exp (-16) / 128) * (1 : ℝ) ^ ((2 : ℝ) / 3) * (1 : ℝ) ^ ((1 : ℝ) / 3) := by
  have hG₀ : IsMinSepInstanceV 1 (1 / 10 ^ 10) 1 1 (uniformSeq (1 / 10 ^ 10)) :=
    uniformSeq_mem_minSepV 1 zero_le_one (by norm_num) one_pos (by norm_num)
  refine ⟨⟨_, hG₀⟩, ?_⟩
  have hmax := minimax_le_two_mul_xBar (T := 1) (xBar := 1 / 10 ^ 10) (by norm_num)
    (IsMinSepInstanceV 1 (1 / 10 ^ 10) 1 1)
    (fun _ hG t ht ↦ ⟨(hG.1.1 t ht).1, (hG.1.1 t ht).2.1⟩) hG₀
  have hnum : ((1 : ℕ) : ℝ) * (2 * (1 / 10 ^ 10 : ℝ)) < (4 / 11 : ℝ) ^ 16 / 128 := by
    norm_num
  have hrhs : (4 / 11 : ℝ) ^ 16 / 128 <
      (Real.exp (-16) / 128) * (1 : ℝ) ^ ((2 : ℝ) / 3) * (1 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [Real.one_rpow, Real.one_rpow, mul_one, mul_one]; gcongr; exact exp_neg_16_gt
  exact hmax.trans_lt (hnum.trans hrhs)

end SharpnessAndCounterexamples

end Papers.arxiv_2509_18709

end
