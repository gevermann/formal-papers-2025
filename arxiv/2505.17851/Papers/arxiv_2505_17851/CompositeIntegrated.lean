module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanglei Song, Berkan Dulek, Sinan Gezici,
   "Optimal Decision Rules for Composite Binary Hypothesis Testing under Neyman-Pearson
   Framework", arXiv:2505.17851, https://arxiv.org/abs/2505.17851. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17851.Defs
public import Papers.arxiv_2505_17851.ExponentialFamily
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2505_17851.ExponentialTilting
import Papers.arxiv_2505_17851.SimpleNull
import Papers.arxiv_2505_17851.StructuralResults

/-!
# Composite Null and Alternative Testing under Integrated False-Alarm Control

This module formalizes Section V and Appendix E of the paper under standard Lean axioms:

1. **Integrated null density Fubini identity**: `integral_powerFun_eq_integratedNullDensity`.
2. **General composite-null structural optimality (Theorem 8)**: reduced to simple-null results on
   `Θ ⊕ Unit` (`exists_isOptimalCompositeAvg`, `compositeAvg_not_optimal_alwaysAccept_and_size_eq`,
   `compositeAvg_eq_ae_thresholdDensityRule`, `compositeAvg_exists_thresholdDensityRule`, and their
   `HasPosDerivOnOpenUnit` refinements with `0 < κ`).
3. **Exponential family two-sided reduction (Theorem 9 and Remark 10)**: sharp randomized interval
   optimality `ℓ ≤ u` (`compositeAvg_exponentialFamily`) and deterministic strict-interval
   optimality `ℓ < u` under atomlessness (`compositeAvg_exponentialFamily_det`).
4. **Normal integrated-null model (Section V-A)**: closed-form deterministic Gaussian two-sided
   power (`normalDetRulePower`) and existence of an optimal deterministic two-sided rule
   (`normalCompositeAvg_exists_detTwoSided`, `normalCompositeAvg_lebesgue_exists_detTwoSided`).

## Source correspondence

Corresponds to `arXiv_SongDulekGezici.tex` (`arXiv:2505.17851v1`):
- Section V, `\label{app:proof_composite_null}` —
  `integral_powerFun_eq_integratedNullDensity`, `exists_isOptimalCompositeAvg`,
  `compositeAvg_not_optimal_alwaysAccept_and_size_eq`, `compositeAvg_eq_ae_thresholdDensityRule`,
  `compositeAvg_eq_ae_thresholdDensityRule_of_hasPosDeriv`,
  `compositeAvg_exists_thresholdDensityRule`,
  `compositeAvg_exists_thresholdDensityRule_of_hasPosDeriv`
- `\label{theorem:composiste_null_exponential}`, `\label{remark:composite_avg}` —
  `compositeAvg_exponentialFamily`, `compositeAvg_exponentialFamily_det`
- Section V-A (`arXiv_SongDulekGezici.tex:700-713`) — `normalDetRulePower`,
  `normalCompositeAvg_exists_detTwoSided`, `normalCompositeAvg_lebesgue_exists_detTwoSided`

## Formalization Notes

In Theorem 9 (`arXiv:2505.17851v1`, line 690), the general randomized interval rule claims
strict inequality $\ell < u$ without excluding atoms of $T$. Without atomlessness of $T$, an
optimal interval can collapse to $\ell = u$ (`compositeAvg_exponentialFamily` gives the sharp
bound `ℓ ≤ u`), while strict `ℓ < u` and deterministic rejection hold under atomlessness
`∀ c, μ {y | T y = c} = 0` (`compositeAvg_exponentialFamily_det`). In Section V-A (lines
703–706), the integral constraint $\int_{-0.2}^{0.4} p(\theta; \delta)\,d\theta \le 0.1$ uses
unnormalized Lebesgue measure on $[-0.2, 0.4]$ (mass $3/5$), corresponding to level
$\alpha = (1/10)/(3/5) = 1/6$ under the normalized uniform probability prior on $[-0.2, 0.4]$
(`normalCompositeAvg_lebesgue_exists_detTwoSided`).
-/

public section

namespace Papers.arxiv_2505_17851

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

/-! ### 1. Fubini Identity for Integrated Null Density -/

private lemma integrable_powerFun_sub {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) {Θ₀ : Set Θ} (Λ₀ : Measure Θ₀)
    [IsFiniteMeasure Λ₀] {δ : Y → ℝ} (hδ : IsRandomizedTest δ) :
    Integrable (fun θ : Θ₀ ↦ powerFun μ f δ θ.1) Λ₀ :=
  Integrable.of_bound
    ((hf.measurable_powerFun hδ.measurable).comp measurable_subtype_coe).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun θ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf.powerFun_nonneg hδ θ.1)]
      exact hf.powerFun_le_one hδ θ.1)

/-- Fubini identity equating the `Λ₀`-averaged power of a randomized test `δ` to the integral
against `integratedNullDensity f Θ₀ Λ₀`. -/
theorem integral_powerFun_eq_integratedNullDensity {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (Θ₀ : Set Θ) (Λ₀ : Measure Θ₀)
    [IsFiniteMeasure Λ₀] {δ : Y → ℝ} (hδ : IsRandomizedTest δ) :
    Integrable (fun y ↦ δ y * integratedNullDensity f Θ₀ Λ₀ y) μ ∧
      ∫ θ : Θ₀, powerFun μ f δ θ ∂Λ₀ =
        ∫ y, δ y * integratedNullDensity f Θ₀ Λ₀ y ∂μ := by
  have hm : AEStronglyMeasurable (fun q : Θ₀ × Y ↦ δ q.2 * f q.1.1 q.2) (Λ₀.prod μ) :=
    ((hδ.measurable.comp measurable_snd).mul
      (hf.measurable_uncurry.comp (measurable_subtype_coe.prodMap measurable_id)))
      |>.aestronglyMeasurable
  have hint_prod : Integrable (fun q : Θ₀ × Y ↦ δ q.2 * f q.1.1 q.2) (Λ₀.prod μ) := by
    rw [integrable_prod_iff hm]
    refine ⟨Filter.Eventually.of_forall fun θ ↦ hf.integrable_mul_of_isRandomizedTest hδ θ.1, ?_⟩
    refine (integrable_const (1 : ℝ)).mono' hm.norm.integral_prod_right'
      (Filter.Eventually.of_forall fun θ ↦ ?_)
    have hnorm : ∫ y, ‖δ y * f θ.1 y‖ ∂μ = powerFun μ f δ θ.1 := by
      rw [powerFun_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hδ.nonneg y) (hf.nonneg θ.1 y))]
    rw [Real.norm_eq_abs, hnorm, abs_of_nonneg (hf.powerFun_nonneg hδ θ.1)]
    exact hf.powerFun_le_one hδ θ.1
  have heq : (fun y ↦ ∫ θ : Θ₀, δ y * f θ.1 y ∂Λ₀) =
      fun y ↦ δ y * integratedNullDensity f Θ₀ Λ₀ y := by
    ext y; rw [integratedNullDensity_apply, integral_const_mul]
  refine ⟨heq ▸ hint_prod.integral_prod_right, ?_⟩
  calc ∫ θ : Θ₀, powerFun μ f δ θ ∂Λ₀
    _ = ∫ θ : Θ₀, ∫ y, δ y * f θ.1 y ∂μ ∂Λ₀ := by simp_rw [powerFun_apply]
    _ = ∫ y, ∫ θ : Θ₀, δ y * f θ.1 y ∂Λ₀ ∂μ := integral_integral_swap hint_prod
    _ = ∫ y, δ y * integratedNullDensity f Θ₀ Λ₀ y ∂μ := by rw [heq]

private lemma integrable_and_integral_integratedNullDensity {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (Θ₀ : Set Θ) (Λ₀ : Measure Θ₀)
    [IsProbabilityMeasure Λ₀] :
    Integrable (integratedNullDensity f Θ₀ Λ₀) μ ∧
      ∫ y, integratedNullDensity f Θ₀ Λ₀ y ∂μ = 1 := by
  have h := integral_powerFun_eq_integratedNullDensity hf Θ₀ Λ₀ isRandomizedTest_alwaysRejectRule
  simp only [alwaysRejectRule_apply, one_mul, hf.powerFun_alwaysRejectRule, integral_const,
    probReal_univ, smul_eq_mul, mul_one] at h
  exact ⟨h.1, h.2.symm⟩

/-! ### 2. Composite-Null Structural Optimality via Simple-Null Reduction (Theorem 8) -/

private noncomputable def augDensity {Θ Y : Type*} [MeasurableSpace Θ]
    (f : Θ → Y → ℝ) (Θ₀ : Set Θ) (Λ₀ : Measure Θ₀) : Θ ⊕ Unit → Y → ℝ :=
  Sum.elim f (fun _ ↦ integratedNullDensity f Θ₀ Λ₀)

private lemma isDensityFamily_augDensity {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (Θ₀ : Set Θ) (Λ₀ : Measure Θ₀)
    [IsProbabilityMeasure Λ₀] :
    IsDensityFamily μ (augDensity f Θ₀ Λ₀) := by
  rw [isDensityFamily_iff]
  refine ⟨?_, ?_, ?_⟩
  · let e : (Θ ⊕ Unit) × Y ≃ᵐ (Θ × Y) ⊕ (Unit × Y) := MeasurableEquiv.sumProdDistrib Θ Unit Y
    have heq : Function.uncurry (augDensity f Θ₀ Λ₀) =
        (Sum.elim (Function.uncurry f)
          (fun q : Unit × Y ↦ integratedNullDensity f Θ₀ Λ₀ q.2)) ∘ e := by
      ext ⟨θ, y⟩; cases θ <;> rfl
    rw [heq]
    exact (hf.measurable_uncurry.sumElim
      ((hf.measurable_integratedNullDensity Θ₀ Λ₀).comp measurable_snd)).comp e.measurable
  · rintro (θ | _) y
    · exact hf.nonneg θ y
    · exact hf.integratedNullDensity_nonneg Θ₀ Λ₀ y
  · rintro (θ | _)
    · exact hf.integral_eq_one θ
    · exact (integrable_and_integral_integratedNullDensity hf Θ₀ Λ₀).2

private lemma obsMeasure_indicator_eq_zero {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y}
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) {t : Set Y} (ht : MeasurableSet t) (θ : Θ) :
    obsMeasure μ f θ t = 0 ↔ powerFun μ f (t.indicator (1 : Y → ℝ)) θ = 0 := by
  have : IsProbabilityMeasure (obsMeasure μ f θ) := hf.isProbabilityMeasure_obsMeasure θ
  rw [hf.powerFun_eq_testPower (t.indicator (1 : Y → ℝ)) θ, testPower_indicator_one ht,
    measureReal_eq_zero_iff]

private lemma hasTVContinuous_augDensity {Θ Y : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    (Θ₀ : Set Θ) (Λ₀ : Measure Θ₀) [IsProbabilityMeasure Λ₀] :
    HasTVContinuousMutuallyAbsCont μ (augDensity f Θ₀ Λ₀) := by
  have hf_aug := isDensityFamily_augDensity hf Θ₀ Λ₀
  rw [hasTVContinuousMutuallyAbsCont_iff]
  refine ⟨fun θs θ hθs ↦ ?_, fun θ θ' ↦ ?_⟩
  · rcases θ with θ | u
    · have hev_inl : ∀ᶠ n in atTop, ∃ η : Θ, θs n = Sum.inl η := by
        filter_upwards [hθs (isOpen_range_inl.mem_nhds ⟨θ, rfl⟩)] with n hn
        obtain ⟨η, hη⟩ := mem_range.mp hn
        exact ⟨η, hη.symm⟩
      let η : ℕ → Θ := fun n ↦ match θs n with | Sum.inl t => t | Sum.inr _ => θ
      have hη_tend : Tendsto η atTop (𝓝 θ) := by
        rw [tendsto_nhds]
        intro s hs hθs_mem
        filter_upwards [hθs ((isOpenMap_inl s hs).mem_nhds ⟨θ, hθs_mem, rfl⟩)] with n
          ⟨t, ht, hnt⟩
        change (match θs n with | Sum.inl t => t | Sum.inr _ => θ) ∈ s
        rw [← hnt]; exact ht
      refine (hcont.tendsto_l1 hη_tend).congr' ?_
      filter_upwards [hev_inl] with n ⟨t, hnt⟩
      simp [η, augDensity, hnt]
    · have hev_inr : ∀ᶠ n in atTop, θs n = Sum.inr u := by
        filter_upwards [hθs (isOpen_range_inr.mem_nhds ⟨u, rfl⟩)] with n ⟨v, hnv⟩
        cases v; exact hnv.symm
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_inr] with n hnu
      simp [hnu]
  · have h_inl_eq : ∀ η : Θ,
        obsMeasure μ (augDensity f Θ₀ Λ₀) (Sum.inl η) = obsMeasure μ f η := fun η ↦ by
      rw [obsMeasure_apply, obsMeasure_apply]; rfl
    have h_abs_avg : ∀ η : Θ,
        obsMeasure μ f η ≪ obsMeasure μ (augDensity f Θ₀ Λ₀) (Sum.inr ()) := by
      intro η
      refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
      set P₀ : Measure Y := obsMeasure μ (augDensity f Θ₀ Λ₀) (Sum.inr ())
      let t : Set Y := toMeasurable P₀ s
      have ht_meas : MeasurableSet t := measurableSet_toMeasurable P₀ s
      let δ : Y → ℝ := t.indicator (1 : Y → ℝ)
      have hδ : IsRandomizedTest δ := isRandomizedTest_indicator_one ht_meas
      have hpow_avg : powerFun μ (augDensity f Θ₀ Λ₀) δ (Sum.inr ()) = 0 :=
        (obsMeasure_indicator_eq_zero hf_aug ht_meas (Sum.inr ())).mp
          (by rw [measure_toMeasurable]; exact hs0)
      have hint0 : ∫ θ' : Θ₀, powerFun μ f δ θ'.1 ∂Λ₀ = 0 := by
        rw [(integral_powerFun_eq_integratedNullDensity hf Θ₀ Λ₀ hδ).2]
        simpa [powerFun_apply, augDensity] using hpow_avg
      obtain ⟨θ', hθ'⟩ := ((integral_eq_zero_iff_of_nonneg
        (fun θ' : Θ₀ ↦ hf.powerFun_nonneg hδ θ'.1) (integrable_powerFun_sub hf Λ₀ hδ)).mp
        hint0).exists
      exact measure_mono_null (subset_toMeasurable P₀ s)
        (hcont.absCont η θ'.1 ((obsMeasure_indicator_eq_zero hf ht_meas θ'.1).mpr hθ'))
    have h_avg_abs : ∀ η : Θ,
        obsMeasure μ (augDensity f Θ₀ Λ₀) (Sum.inr ()) ≪ obsMeasure μ f η := by
      intro η
      refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
      let t : Set Y := toMeasurable (obsMeasure μ f η) s
      have ht_meas : MeasurableSet t := measurableSet_toMeasurable (obsMeasure μ f η) s
      have ht0 : obsMeasure μ f η t = 0 := by rw [measure_toMeasurable]; exact hs0
      let δ : Y → ℝ := t.indicator (1 : Y → ℝ)
      have hδ : IsRandomizedTest δ := isRandomizedTest_indicator_one ht_meas
      have hall0 : ∀ θ' : Θ₀, powerFun μ f δ θ'.1 = 0 := fun θ' ↦
        (obsMeasure_indicator_eq_zero hf ht_meas θ'.1).mp (hcont.absCont θ'.1 η ht0)
      have hint0 : ∫ θ' : Θ₀, powerFun μ f δ θ'.1 ∂Λ₀ = 0 := by simp_rw [hall0]; simp
      rw [(integral_powerFun_eq_integratedNullDensity hf Θ₀ Λ₀ hδ).2] at hint0
      have hp_avg0 : powerFun μ (augDensity f Θ₀ Λ₀) δ (Sum.inr ()) = 0 := by
        simpa [powerFun_apply, augDensity] using hint0
      exact measure_mono_null (subset_toMeasurable (obsMeasure μ f η) s)
        ((obsMeasure_indicator_eq_zero hf_aug ht_meas (Sum.inr ())).mpr hp_avg0)
    rcases θ with θ | ⟨⟩ <;> rcases θ' with θ' | ⟨⟩
    · rw [h_inl_eq, h_inl_eq]; exact hcont.absCont θ θ'
    · rw [h_inl_eq]; exact h_abs_avg θ
    · rw [h_inl_eq]; exact h_avg_abs θ'
    · exact Measure.AbsolutelyContinuous.rfl

private lemma aug_bridge_eq {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (Θ₀ Θ₁ : Set Θ)
    (Λ₀ : Measure Θ₀) (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₀] [IsProbabilityMeasure Λ₁] :
    let Θ₁' : Set (Θ ⊕ Unit) := Sum.inl '' Θ₁
    let emb : Θ₁ → Θ₁' := fun θ ↦ ⟨Sum.inl θ.1, mem_image_of_mem _ θ.2⟩
    let Λ₁' : Measure Θ₁' := Λ₁.map emb
    IsProbabilityMeasure Λ₁' ∧
      (∀ {δ : Y → ℝ}, IsRandomizedTest δ →
        powerFun μ (augDensity f Θ₀ Λ₀) δ (Sum.inr ()) = ∫ θ : Θ₀, powerFun μ f δ θ ∂Λ₀) ∧
      (∀ {g : ℝ → ℝ}, IsRegularUtility g → ∀ {δ : Y → ℝ}, IsRandomizedTest δ →
        ∫ θ' : Θ₁', g (powerFun μ (augDensity f Θ₀ Λ₀) δ θ') ∂Λ₁' =
          ∫ θ : Θ₁, g (powerFun μ f δ θ) ∂Λ₁) ∧
      (∀ {g : ℝ → ℝ} {δ : Y → ℝ}, IsRandomizedTest δ →
        weightedAltDensity μ (augDensity f Θ₀ Λ₀) Θ₁' g Λ₁' δ =
          weightedAltDensity μ f Θ₁ g Λ₁ δ) := by
  intro Θ₁' emb Λ₁'
  have hemb_meas : Measurable emb := (measurable_inl.comp measurable_subtype_coe).subtype_mk
  have hΛ₁'_prob : IsProbabilityMeasure Λ₁' :=
    (Measure.isProbabilityMeasure_map_iff hemb_meas.aemeasurable).mpr inferInstance
  refine ⟨hΛ₁'_prob, fun {δ} hδ ↦ ?_, fun {g} hg {δ} hδ ↦ ?_, fun {g δ} hδ ↦ ?_⟩
  · rw [(integral_powerFun_eq_integratedNullDensity hf Θ₀ Λ₀ hδ).2, powerFun_apply]; rfl
  · let F : Θ₁' → ℝ := fun θ' ↦ g (powerFun μ (augDensity f Θ₀ Λ₀) δ θ'.1)
    have hF_meas : Measurable F := by
      let gtilde : ℝ → ℝ := fun t ↦ g (max 0 (min 1 t))
      have hgtilde_cont : Continuous gtilde :=
        hg.continuousOn.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
          fun t ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hf_aug := isDensityFamily_augDensity hf Θ₀ Λ₀
      have heq : F = fun θ' : Θ₁' ↦ gtilde (powerFun μ (augDensity f Θ₀ Λ₀) δ θ'.1) := by
        ext θ'; have hmem := hf_aug.powerFun_mem_Icc hδ θ'.1
        dsimp only [F, gtilde]; rw [min_eq_right hmem.2, max_eq_right hmem.1]
      rw [heq]
      exact hgtilde_cont.measurable.comp
        ((hf_aug.measurable_powerFun hδ.measurable).comp measurable_subtype_coe)
    rw [show (∫ θ' : Θ₁', g (powerFun μ (augDensity f Θ₀ Λ₀) δ θ') ∂Λ₁') = ∫ θ' : Θ₁', F θ' ∂Λ₁'
      from rfl, integral_map hemb_meas.aemeasurable hF_meas.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only [F, emb, augDensity]
    simp only [powerFun_apply, Sum.elim_inl]
  · ext y
    rw [weightedAltDensity_apply, weightedAltDensity_apply]
    let F : Θ₁' → ℝ := fun θ' ↦ deriv g (powerFun μ (augDensity f Θ₀ Λ₀) δ θ'.1) *
      augDensity f Θ₀ Λ₀ θ'.1 y
    have hf_aug := isDensityFamily_augDensity hf Θ₀ Λ₀
    have hF_meas : Measurable F :=
      ((measurable_deriv g).comp
        ((hf_aug.measurable_powerFun hδ.measurable).comp measurable_subtype_coe)).mul
        (hf_aug.measurable_uncurry.comp (Measurable.prodMk measurable_subtype_coe measurable_const))
    rw [show (∫ θ' : Θ₁', deriv g (powerFun μ (augDensity f Θ₀ Λ₀) δ θ') *
        augDensity f Θ₀ Λ₀ θ' y ∂Λ₁') = ∫ θ' : Θ₁', F θ' ∂Λ₁' from rfl,
      integral_map hemb_meas.aemeasurable hF_meas.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only [F, emb, augDensity]
    simp only [powerFun_apply, Sum.elim_inl]

private lemma isOptimalSimpleNull_aug_iff {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (Θ₀ Θ₁ : Set Θ)
    (Λ₀ : Measure Θ₀) (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₀] [IsProbabilityMeasure Λ₁]
    {α : ℝ} {g : ℝ → ℝ} (hg : IsRegularUtility g) (δ : Y → ℝ) :
    let Θ₁' : Set (Θ ⊕ Unit) := Sum.inl '' Θ₁
    let emb : Θ₁ → Θ₁' := fun θ ↦ ⟨Sum.inl θ.1, mem_image_of_mem _ θ.2⟩
    let Λ₁' : Measure Θ₁' := Λ₁.map emb
    IsOptimalSimpleNull μ (augDensity f Θ₀ Λ₀) (Sum.inr ()) Θ₁' g Λ₁' α δ ↔
      IsOptimalCompositeAvg μ f Θ₀ Θ₁ g Λ₀ Λ₁ α δ := by
  intro Θ₁' emb Λ₁'
  obtain ⟨_, hnull, halt, _⟩ := aug_bridge_eq hf Θ₀ Θ₁ Λ₀ Λ₁
  rw [isOptimalSimpleNull_iff, isOptimalCompositeAvg_iff]
  constructor
  · rintro ⟨hδ, hδ_null, hδ_opt⟩
    refine ⟨hδ, hnull hδ ▸ hδ_null, fun δ' hδ' hδ'_null ↦ ?_⟩
    have hle := hδ_opt δ' hδ' ((hnull hδ').symm ▸ hδ'_null)
    rwa [halt hg hδ', halt hg hδ] at hle
  · rintro ⟨hδ, hδ_null, hδ_opt⟩
    refine ⟨hδ, (hnull hδ).symm ▸ hδ_null, fun δ' hδ' hδ'_null ↦ ?_⟩
    have hle := hδ_opt δ' hδ' (hnull hδ' ▸ hδ'_null)
    rwa [← halt hg hδ', ← halt hg hδ] at hle

/-- Existence of an optimal randomized decision rule for the composite-null integrated
false-alarm control problem under total-variation continuity and utility regularity. -/
theorem exists_isOptimalCompositeAvg {Θ Y : Type*}
    [TopologicalSpace Θ] [SequentialSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    (Θ₀ Θ₁ : Set Θ) (Λ₀ : Measure Θ₀) (Λ₁ : Measure Θ₁)
    [IsProbabilityMeasure Λ₀] [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IsRegularUtility g) :
    ∃ δStar : Y → ℝ, IsOptimalCompositeAvg μ f Θ₀ Θ₁ g Λ₀ Λ₁ α δStar := by
  let Θ₁' : Set (Θ ⊕ Unit) := Sum.inl '' Θ₁
  let Λ₁' : Measure Θ₁' := Λ₁.map fun θ ↦ ⟨Sum.inl θ.1, mem_image_of_mem _ θ.2⟩
  have hprob : IsProbabilityMeasure Λ₁' := (aug_bridge_eq hf Θ₀ Θ₁ Λ₀ Λ₁).1
  obtain ⟨δStar, hopt⟩ := exists_isOptimalSimpleNull (isDensityFamily_augDensity hf Θ₀ Λ₀)
    (hasTVContinuous_augDensity hf hcont Θ₀ Λ₀) (Sum.inr ()) Θ₁' Λ₁' hα hg
  exact ⟨δStar, (isOptimalSimpleNull_aug_iff hf Θ₀ Θ₁ Λ₀ Λ₁ hg δStar).mp hopt⟩

/-- When the regular utility `g` has strictly positive derivative on `(0, 1)`, `alwaysAcceptRule`
is never optimal for `IsOptimalCompositeAvg` and every optimal rule attains the exact integrated
size constraint `∫_{Θ₀} p(θ; δ*) dΛ₀(θ) = α`. -/
theorem compositeAvg_not_optimal_alwaysAccept_and_size_eq {Θ Y : Type*}
    [TopologicalSpace Θ] [SequentialSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    (Θ₀ Θ₁ : Set Θ) (Λ₀ : Measure Θ₀) (Λ₁ : Measure Θ₁)
    [IsProbabilityMeasure Λ₀] [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IsRegularUtility g)
    (hg_pos : HasPosDerivOnOpenUnit g) :
    ¬ IsOptimalCompositeAvg μ f Θ₀ Θ₁ g Λ₀ Λ₁ α alwaysAcceptRule ∧
      ∀ δStar : Y → ℝ, IsOptimalCompositeAvg μ f Θ₀ Θ₁ g Λ₀ Λ₁ α δStar →
        (∫ θ : Θ₀, powerFun μ f δStar θ ∂Λ₀) = α := by
  let Θ₁' : Set (Θ ⊕ Unit) := Sum.inl '' Θ₁
  let Λ₁' : Measure Θ₁' := Λ₁.map fun θ ↦ ⟨Sum.inl θ.1, mem_image_of_mem _ θ.2⟩
  obtain ⟨_, hnull, _, _⟩ := aug_bridge_eq hf Θ₀ Θ₁ Λ₀ Λ₁
  obtain ⟨hnot, hsize⟩ := simpleNull_not_optimal_alwaysAccept_and_size_eq
    (isDensityFamily_augDensity hf Θ₀ Λ₀) (hasTVContinuous_augDensity hf hcont Θ₀ Λ₀)
    (Sum.inr ()) Θ₁' Λ₁' hα hg hg_pos
  refine ⟨fun hacc ↦ hnot ((isOptimalSimpleNull_aug_iff hf Θ₀ Θ₁ Λ₀ Λ₁ hg _).mpr hacc),
    fun δStar hopt ↦ ?_⟩
  rw [← hnull (isOptimalCompositeAvg_iff.mp hopt).1]
  exact hsize δStar ((isOptimalSimpleNull_aug_iff hf Θ₀ Θ₁ Λ₀ Λ₁ hg δStar).mpr hopt)

/-- Necessary condition for composite-null integrated optimality: when `alwaysAcceptRule` is not
optimal, any optimal rule agrees `μ`-a.e. with a `thresholdDensityRule` against
`integratedNullDensity f Θ₀ Λ₀` at some threshold `κ ≥ 0`. -/
theorem compositeAvg_eq_ae_thresholdDensityRule {Θ Y : Type*}
    [TopologicalSpace Θ] [SequentialSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    {Θ₀ Θ₁ : Set Θ} {Λ₀ : Measure Θ₀} {Λ₁ : Measure Θ₁}
    [IsProbabilityMeasure Λ₀] [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IsRegularUtility g)
    (hnot : ¬ IsOptimalCompositeAvg μ f Θ₀ Θ₁ g Λ₀ Λ₁ α alwaysAcceptRule)
    {δStar : Y → ℝ} (hopt : IsOptimalCompositeAvg μ f Θ₀ Θ₁ g Λ₀ Λ₁ α δStar) :
    ∃ (κ : ℝ) (γ : Y → ℝ), 0 ≤ κ ∧ IsRandomizedTest γ ∧
      δStar =ᵐ[μ] thresholdDensityRule (weightedAltDensity μ f Θ₁ g Λ₁ δStar)
        (integratedNullDensity f Θ₀ Λ₀) κ γ := by
  let Θ₁' : Set (Θ ⊕ Unit) := Sum.inl '' Θ₁
  let Λ₁' : Measure Θ₁' := Λ₁.map fun θ ↦ ⟨Sum.inl θ.1, mem_image_of_mem _ θ.2⟩
  obtain ⟨_, _, _, hW⟩ := aug_bridge_eq hf Θ₀ Θ₁ Λ₀ Λ₁
  have hnot' : ¬ IsOptimalSimpleNull μ (augDensity f Θ₀ Λ₀) (Sum.inr ()) Θ₁' g Λ₁' α
      alwaysAcceptRule := fun h ↦ hnot ((isOptimalSimpleNull_aug_iff hf Θ₀ Θ₁ Λ₀ Λ₁ hg _).mp h)
  obtain ⟨κ, γ, hκ, hγ, h_ae⟩ := simpleNull_eq_ae_thresholdDensityRule
    (isDensityFamily_augDensity hf Θ₀ Λ₀) (hasTVContinuous_augDensity hf hcont Θ₀ Λ₀)
    hα hg hnot' ((isOptimalSimpleNull_aug_iff hf Θ₀ Θ₁ Λ₀ Λ₁ hg δStar).mpr hopt)
  rw [hW (isOptimalCompositeAvg_iff.mp hopt).1] at h_ae
  exact ⟨κ, γ, hκ, hγ, h_ae⟩

/-- Existence of an everywhere-characterized optimal threshold rule for the composite-null
integrated problem when `alwaysAcceptRule` is suboptimal. -/
theorem compositeAvg_exists_thresholdDensityRule {Θ Y : Type*}
    [TopologicalSpace Θ] [SequentialSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    (Θ₀ Θ₁ : Set Θ) (Λ₀ : Measure Θ₀) (Λ₁ : Measure Θ₁)
    [IsProbabilityMeasure Λ₀] [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IsRegularUtility g)
    (hnot : ¬ IsOptimalCompositeAvg μ f Θ₀ Θ₁ g Λ₀ Λ₁ α alwaysAcceptRule) :
    ∃ (δStar : Y → ℝ) (κ : ℝ) (γ : Y → ℝ),
      0 ≤ κ ∧ IsRandomizedTest γ ∧ IsOptimalCompositeAvg μ f Θ₀ Θ₁ g Λ₀ Λ₁ α δStar ∧
        ∀ y : Y, δStar y = thresholdDensityRule (weightedAltDensity μ f Θ₁ g Λ₁ δStar)
          (integratedNullDensity f Θ₀ Λ₀) κ γ y := by
  let Θ₁' : Set (Θ ⊕ Unit) := Sum.inl '' Θ₁
  let Λ₁' : Measure Θ₁' := Λ₁.map fun θ ↦ ⟨Sum.inl θ.1, mem_image_of_mem _ θ.2⟩
  obtain ⟨_, _, _, hW⟩ := aug_bridge_eq hf Θ₀ Θ₁ Λ₀ Λ₁
  have hnot' : ¬ IsOptimalSimpleNull μ (augDensity f Θ₀ Λ₀) (Sum.inr ()) Θ₁' g Λ₁' α
      alwaysAcceptRule := fun h ↦ hnot ((isOptimalSimpleNull_aug_iff hf Θ₀ Θ₁ Λ₀ Λ₁ hg _).mp h)
  obtain ⟨δStar, κ, γ, hκ, hγ, hopt', heq⟩ := simpleNull_exists_thresholdDensityRule
    (isDensityFamily_augDensity hf Θ₀ Λ₀) (hasTVContinuous_augDensity hf hcont Θ₀ Λ₀)
    (Sum.inr ()) Θ₁' Λ₁' hα hg hnot'
  have hopt := (isOptimalSimpleNull_aug_iff hf Θ₀ Θ₁ Λ₀ Λ₁ hg δStar).mp hopt'
  rw [hW (isOptimalCompositeAvg_iff.mp hopt).1] at heq
  exact ⟨δStar, κ, γ, hκ, hγ, hopt, heq⟩

private lemma interior_bounds_of_size_eq {Θ Y : Type*}
    [TopologicalSpace Θ] [SequentialSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    {Θ₀ : Set Θ} {Λ₀ : Measure Θ₀} [IsProbabilityMeasure Λ₀]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {δ : Y → ℝ} (hδ : IsRandomizedTest δ)
    (hsize : ∫ θ : Θ₀, powerFun μ f δ θ ∂Λ₀ = α) :
    (∀ θ : Θ, powerFun μ f δ θ ∈ Ioo (0 : ℝ) 1) ∧
      0 < sInf (range (powerFun μ f δ)) ∧
      sInf (range (powerFun μ f δ)) ≤ sSup (range (powerFun μ f δ)) ∧
      sSup (range (powerFun μ f δ)) < 1 := by
  have hex_lt : ∃ θ' : Θ₀, powerFun μ f δ θ'.1 < 1 := by
    by_contra hge; push Not at hge
    have h1 : (1 : ℝ) ≤ ∫ θ : Θ₀, powerFun μ f δ θ.1 ∂Λ₀ := by
      rw [show (1 : ℝ) = ∫ _ : Θ₀, (1 : ℝ) ∂Λ₀ by simp]
      exact integral_mono (integrable_const 1) (integrable_powerFun_sub hf Λ₀ hδ) hge
    linarith [hα.2]
  obtain ⟨θ', hθ'_lt⟩ := hex_lt
  have hθ'_pos : 0 < powerFun μ f δ θ'.1 := by
    refine lt_of_le_of_ne (hf.powerFun_nonneg hδ θ'.1) fun h0 ↦ ?_
    have hall0 := eq_zero_of_exists_eq_zero hf hcont (mem_powerSet_iff.mpr ⟨δ, hδ, rfl⟩) h0.symm
    have : ∫ θ : Θ₀, powerFun μ f δ θ.1 ∂Λ₀ = 0 := by simp_rw [hall0]; simp
    linarith [hα.1]
  exact sInf_pos_and_sSup_lt_one_of_mem_Ioo hf hcont (mem_powerSet_iff.mpr ⟨δ, hδ, rfl⟩)
    ⟨hθ'_pos, hθ'_lt⟩

private lemma exists_deriv_bound_of_mem_Ioo {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y}
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) {g : ℝ → ℝ} (hg : IsRegularUtility g)
    {δ : Y → ℝ} (hδ : IsRandomizedTest δ)
    (hm_pos : 0 < sInf (range (powerFun μ f δ)))
    (hm_le_M : sInf (range (powerFun μ f δ)) ≤ sSup (range (powerFun μ f δ)))
    (hM_lt : sSup (range (powerFun μ f δ)) < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : Θ, |deriv g (powerFun μ f δ θ)| ≤ C := by
  set m : ℝ := sInf (range (powerFun μ f δ))
  set M : ℝ := sSup (range (powerFun μ f δ))
  have hsub : Icc (m / 2) M ⊆ Ioo (0 : ℝ) 1 := fun _ ht ↦
    ⟨(half_pos hm_pos).trans_le ht.1, ht.2.trans_lt hM_lt⟩
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by dsimp only [m, M]; linarith)) (hg.continuousOn_deriv.mono hsub).abs
  have hb_below : BddBelow (range (powerFun μ f δ)) :=
    ⟨0, by rintro _ ⟨θ, rfl⟩; exact hf.powerFun_nonneg hδ θ⟩
  have hb_above : BddAbove (range (powerFun μ f δ)) :=
    ⟨1, by rintro _ ⟨θ, rfl⟩; exact hf.powerFun_le_one hδ θ⟩
  exact ⟨|deriv g t₀|, abs_nonneg _, fun θ ↦
    ht₀ ⟨by dsimp only [m]; linarith [csInf_le hb_below (mem_range_self θ)],
      by dsimp only [M]; exact le_csSup hb_above (mem_range_self θ)⟩⟩

private lemma kappa_pos_of_compositeAvg_ae_thresholdDensityRule {Θ Y : Type*}
    [TopologicalSpace Θ] [SequentialSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    {Θ₀ Θ₁ : Set Θ} {Λ₀ : Measure Θ₀} {Λ₁ : Measure Θ₁}
    [IsProbabilityMeasure Λ₀] [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IsRegularUtility g)
    (hg_pos : HasPosDerivOnOpenUnit g) {δStar : Y → ℝ}
    (hopt : IsOptimalCompositeAvg μ f Θ₀ Θ₁ g Λ₀ Λ₁ α δStar)
    {κ : ℝ} {γ : Y → ℝ}
    (h_ae : δStar =ᵐ[μ] thresholdDensityRule (weightedAltDensity μ f Θ₁ g Λ₁ δStar)
      (integratedNullDensity f Θ₀ Λ₀) κ γ) :
    0 < κ := by
  obtain ⟨_, hsize⟩ :=
    compositeAvg_not_optimal_alwaysAccept_and_size_eq hf hcont Θ₀ Θ₁ Λ₀ Λ₁ hα hg hg_pos
  have hδStar : IsRandomizedTest δStar := (isOptimalCompositeAvg_iff.mp hopt).1
  have hδStar_eq : ∫ θ : Θ₀, powerFun μ f δStar θ ∂Λ₀ = α := hsize δStar hopt
  obtain ⟨hIoo, hm_pos, hm_le_M, hM_lt⟩ :=
    interior_bounds_of_size_eq hf hcont hα hδStar hδStar_eq
  obtain ⟨C, hC_nn, hC_bound⟩ :=
    exists_deriv_bound_of_mem_Ioo hf hg hδStar hm_pos hm_le_M hM_lt
  by_contra hκ_le; push Not at hκ_le
  set H : Y → ℝ := weightedAltDensity μ f Θ₁ g Λ₁ δStar
  set f₀ : Y → ℝ := integratedNullDensity f Θ₀ Λ₀
  have hH_nn : ∀ y : Y, 0 ≤ H y := fun y ↦ by
    dsimp only [H]; rw [weightedAltDensity_apply]
    exact integral_nonneg fun θ : Θ₁ ↦
      mul_nonneg (hasPosDerivOnOpenUnit_iff.mp hg_pos _ (hIoo θ)).le (hf.nonneg θ y)
  let Z : Set Y := {y | H y = 0}
  have hZ_meas : MeasurableSet Z :=
    (hf.measurable_weightedAltDensity Θ₁ g Λ₁ hδStar.measurable) (measurableSet_singleton 0)
  let δZ : Y → ℝ := Z.indicator (1 : Y → ℝ)
  have hδZ : IsRandomizedTest δZ := isRandomizedTest_indicator_one hZ_meas
  let F : Θ₁ × Y → ℝ := fun q ↦ δZ q.2 * (deriv g (powerFun μ f δStar q.1.1) * f q.1.1 q.2)
  have hF_meas : Measurable F := (hδZ.measurable.comp measurable_snd).mul
    ((((measurable_deriv g).comp ((hf.measurable_powerFun hδStar.measurable).comp
      measurable_subtype_coe)).comp measurable_fst).mul
      (hf.measurable_uncurry.comp (measurable_subtype_coe.prodMap measurable_id)))
  have hF_y : ∀ θ : Θ₁, Integrable (fun y ↦ F (θ, y)) μ := fun θ ↦ by
    have heq : (fun y ↦ F (θ, y)) =
        fun y ↦ deriv g (powerFun μ f δStar θ.1) * (δZ y * f θ.1 y) := by
      ext y; dsimp only [F]; ring
    rw [heq]; exact (hf.integrable_mul_of_isRandomizedTest hδZ θ.1).const_mul _
  have hF_prod : Integrable F (Λ₁.prod μ) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall hF_y,
      (integrable_const C).mono' hF_meas.aestronglyMeasurable.norm.integral_prod_right'
        (Filter.Eventually.of_forall fun θ ↦ ?_)⟩
    have hnorm_le : ∫ y, ‖F (θ, y)‖ ∂μ ≤ ∫ y, C * f θ.1 y ∂μ := by
      refine integral_mono (hF_y θ).norm ((hf.integrable θ.1).const_mul C) fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hδZ.nonneg y),
        abs_of_nonneg (hf.nonneg θ.1 y)]
      calc δZ y * (|deriv g (powerFun μ f δStar θ.1)| * f θ.1 y)
        _ ≤ 1 * (C * f θ.1 y) := mul_le_mul (hδZ.le_one y)
            (mul_le_mul_of_nonneg_right (hC_bound θ.1) (hf.nonneg θ.1 y))
            (mul_nonneg (abs_nonneg _) (hf.nonneg θ.1 y)) zero_le_one
        _ = C * f θ.1 y := one_mul _
    rw [integral_const_mul, hf.integral_eq_one θ.1, mul_one] at hnorm_le
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hnorm_le
  have hZ_int : ∫ θ : Θ₁, deriv g (powerFun μ f δStar θ.1) * powerFun μ f δZ θ.1 ∂Λ₁ = 0 := by
    have hL : (∫ θ : Θ₁, deriv g (powerFun μ f δStar θ.1) * powerFun μ f δZ θ.1 ∂Λ₁) =
        ∫ θ : Θ₁, ∫ y, F (θ, y) ∂μ ∂Λ₁ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
      have heq : (fun y ↦ F (θ, y)) =
          fun y ↦ deriv g (powerFun μ f δStar θ.1) * (δZ y * f θ.1 y) := by
        ext y; dsimp only [F]; ring
      dsimp only; rw [heq, integral_const_mul, ← powerFun_apply]
    have hR : (fun y ↦ ∫ θ : Θ₁, F (θ, y) ∂Λ₁) = 0 := by
      ext y
      have heq : (fun θ : Θ₁ ↦ F (θ, y)) =
          fun θ : Θ₁ ↦ δZ y * (deriv g (powerFun μ f δStar θ.1) * f θ.1 y) := rfl
      rw [heq, integral_const_mul]; by_cases hy : y ∈ Z
      · have hHy : H y = 0 := hy
        dsimp only [H] at hHy; rw [weightedAltDensity_apply] at hHy
        rw [hHy, mul_zero, Pi.zero_apply]
      · simp [δZ, hy]
    rw [hL, integral_integral_swap hF_prod, hR]; simp
  have hint_nn : ∀ θ : Θ₁, 0 ≤ deriv g (powerFun μ f δStar θ.1) * powerFun μ f δZ θ.1 := fun θ ↦
    mul_nonneg (hasPosDerivOnOpenUnit_iff.mp hg_pos _ (hIoo θ)).le (hf.powerFun_nonneg hδZ θ)
  have hint_int : Integrable
      (fun θ : Θ₁ ↦ deriv g (powerFun μ f δStar θ.1) * powerFun μ f δZ θ.1) Λ₁ := by
    have heq : (fun θ : Θ₁ ↦ deriv g (powerFun μ f δStar θ.1) * powerFun μ f δZ θ.1) =
        fun θ : Θ₁ ↦ ∫ y, F (θ, y) ∂μ := by
      ext θ
      have h2 : (fun y ↦ F (θ, y)) =
          fun y ↦ deriv g (powerFun μ f δStar θ.1) * (δZ y * f θ.1 y) := by
        ext y; dsimp only [F]; ring
      rw [h2, integral_const_mul, ← powerFun_apply]
    exact heq ▸ hF_prod.integral_prod_left
  obtain ⟨θ₁, hθ₁⟩ := ((integral_eq_zero_iff_of_nonneg hint_nn hint_int).mp hZ_int).exists
  have hpZ0 : powerFun μ f δZ θ₁.1 = 0 :=
    (mul_eq_zero.mp hθ₁).resolve_left (hasPosDerivOnOpenUnit_iff.mp hg_pos _ (hIoo θ₁.1)).ne'
  have hobs₁_Z0 : obsMeasure μ f θ₁.1 Z = 0 :=
    (obsMeasure_indicator_eq_zero hf hZ_meas θ₁.1).mpr hpZ0
  have hpow1 : ∀ θ : Θ, powerFun μ f δStar θ = 1 := fun θ ↦ by
    have : IsProbabilityMeasure (obsMeasure μ f θ) := hf.isProbabilityMeasure_obsMeasure θ
    have hae_H : ∀ᵐ y ∂(obsMeasure μ f θ), 0 < H y := by
      have hnotZ : ∀ᵐ y ∂(obsMeasure μ f θ), y ∉ Z :=
        ae_iff.mpr (by simpa [Z] using hcont.absCont θ θ₁.1 hobs₁_Z0)
      filter_upwards [hnotZ] with y hy; exact lt_of_le_of_ne (hH_nn y) (Ne.symm hy)
    have h_abs_mu : obsMeasure μ f θ ≪ μ := by
      rw [obsMeasure_apply]; exact withDensity_absolutelyContinuous _ _
    have hae_one : δStar =ᵐ[obsMeasure μ f θ] 1 := by
      filter_upwards [h_abs_mu.ae_le h_ae, hae_H] with y hy hHy
      have hκf : κ * f₀ y ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hκ_le (hf.integratedNullDensity_nonneg Θ₀ Λ₀ y)
      rw [hy, thresholdDensityRule_apply, ite_eq_left (hκf.trans_lt hHy)]; rfl
    rw [hf.powerFun_eq_testPower δStar θ, testPower_def, integral_congr_ae hae_one, Pi.one_def,
      integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hnull_one : ∫ θ : Θ₀, powerFun μ f δStar θ ∂Λ₀ = 1 := by
    simp only [hpow1, integral_const, probReal_univ, smul_eq_mul, mul_one]
  linarith [hδStar_eq, hα.2]

/-- Characterization of any optimal composite-null rule under strictly increasing regular utility as
an almost-everywhere `thresholdDensityRule` with strictly positive multiplier `0 < κ`. -/
theorem compositeAvg_eq_ae_thresholdDensityRule_of_hasPosDeriv {Θ Y : Type*}
    [TopologicalSpace Θ] [SequentialSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    {Θ₀ Θ₁ : Set Θ} {Λ₀ : Measure Θ₀} {Λ₁ : Measure Θ₁}
    [IsProbabilityMeasure Λ₀] [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IsRegularUtility g)
    (hg_pos : HasPosDerivOnOpenUnit g)
    {δStar : Y → ℝ} (hopt : IsOptimalCompositeAvg μ f Θ₀ Θ₁ g Λ₀ Λ₁ α δStar) :
    ∃ (κ : ℝ) (γ : Y → ℝ), 0 < κ ∧ IsRandomizedTest γ ∧
      δStar =ᵐ[μ] thresholdDensityRule (weightedAltDensity μ f Θ₁ g Λ₁ δStar)
        (integratedNullDensity f Θ₀ Λ₀) κ γ := by
  obtain ⟨hnot, _⟩ :=
    compositeAvg_not_optimal_alwaysAccept_and_size_eq hf hcont Θ₀ Θ₁ Λ₀ Λ₁ hα hg hg_pos
  obtain ⟨κ, γ, _, hγ, h_ae⟩ :=
    compositeAvg_eq_ae_thresholdDensityRule hf hcont hα hg hnot hopt
  exact ⟨κ, γ, kappa_pos_of_compositeAvg_ae_thresholdDensityRule hf hcont hα hg hg_pos hopt h_ae,
    hγ, h_ae⟩

/-- Existence of an everywhere-characterized optimal threshold rule with strictly positive
multiplier `0 < κ` and exact size `= α` under `HasPosDerivOnOpenUnit g`. -/
theorem compositeAvg_exists_thresholdDensityRule_of_hasPosDeriv {Θ Y : Type*}
    [TopologicalSpace Θ] [SequentialSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    (Θ₀ Θ₁ : Set Θ) (Λ₀ : Measure Θ₀) (Λ₁ : Measure Θ₁)
    [IsProbabilityMeasure Λ₀] [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IsRegularUtility g)
    (hg_pos : HasPosDerivOnOpenUnit g) :
    ∃ (δStar : Y → ℝ) (κ : ℝ) (γ : Y → ℝ),
      0 < κ ∧ IsRandomizedTest γ ∧ IsOptimalCompositeAvg μ f Θ₀ Θ₁ g Λ₀ Λ₁ α δStar ∧
        (∫ θ : Θ₀, powerFun μ f δStar θ ∂Λ₀) = α ∧
        ∀ y : Y, δStar y = thresholdDensityRule (weightedAltDensity μ f Θ₁ g Λ₁ δStar)
          (integratedNullDensity f Θ₀ Λ₀) κ γ y := by
  obtain ⟨hnot, hsize⟩ :=
    compositeAvg_not_optimal_alwaysAccept_and_size_eq hf hcont Θ₀ Θ₁ Λ₀ Λ₁ hα hg hg_pos
  obtain ⟨δStar, κ, γ, _, hγ, hopt, h_eq⟩ :=
    compositeAvg_exists_thresholdDensityRule hf hcont Θ₀ Θ₁ Λ₀ Λ₁ hα hg hnot
  have hκ_pos := kappa_pos_of_compositeAvg_ae_thresholdDensityRule hf hcont hα hg hg_pos hopt
    (Filter.Eventually.of_forall h_eq)
  exact ⟨δStar, κ, γ, hκ_pos, hγ, hopt, hsize δStar hopt, h_eq⟩

/-! ### 3. Exponential Family Two-Sided Reduction (Theorem 9 & Remark 10) -/

private lemma expFamily_pushforward_tilt_props {K : ℝ} {S : Set (Icc (-K) K)}
    (Λ : Measure S) [IsProbabilityMeasure Λ] {w : S → ℝ}
    (hw_meas : Measurable w) (hw_pos : ∀ θ : S, 0 < w θ) (hw_int : Integrable w Λ) :
    0 < (∫ θ : S, w θ ∂Λ) ∧
      IsProbabilityMeasure
        ((Λ.withDensity (fun θ ↦ ENNReal.ofReal ((∫ η : S, w η ∂Λ)⁻¹ * w θ))).map
          (fun θ : S ↦ (θ.1 : ℝ))) ∧
      ((Λ.withDensity (fun θ ↦ ENNReal.ofReal ((∫ η : S, w η ∂Λ)⁻¹ * w θ))).map
          (fun θ : S ↦ (θ.1 : ℝ))) (Icc (-K) K)ᶜ = 0 ∧
      (∀ x : ℝ, 0 < ∫ u, Real.exp (x * u) ∂
          ((Λ.withDensity (fun θ ↦ ENNReal.ofReal ((∫ η : S, w η ∂Λ)⁻¹ * w θ))).map
            (fun θ : S ↦ (θ.1 : ℝ))) ∧
        ∫ u, Real.exp (x * u) ∂
          ((Λ.withDensity (fun θ ↦ ENNReal.ofReal ((∫ η : S, w η ∂Λ)⁻¹ * w θ))).map
            (fun θ : S ↦ (θ.1 : ℝ))) =
          (∫ η : S, w η ∂Λ)⁻¹ * ∫ θ : S, w θ * Real.exp (x * (θ.1 : ℝ)) ∂Λ) := by
  set K_w : ℝ := ∫ θ : S, w θ ∂Λ
  let coeS : S → ℝ := fun θ ↦ (θ.1 : ℝ)
  have hcoe_meas : Measurable coeS := measurable_subtype_coe.comp measurable_subtype_coe
  have hK_pos : 0 < K_w := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun θ ↦ (hw_pos θ).le) hw_int]
    have hsupp : Function.support w = univ := by
      ext θ; simp only [Function.mem_support, mem_univ, iff_true]; exact (hw_pos θ).ne'
    rw [hsupp, measure_univ]; exact zero_lt_one
  let ν : Measure S := Λ.withDensity (fun θ ↦ ENNReal.ofReal (K_w⁻¹ * w θ))
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hw_int.const_mul K_w⁻¹)
        (Filter.Eventually.of_forall fun θ ↦ mul_nonneg (inv_nonneg.mpr hK_pos.le) (hw_pos θ).le),
      integral_const_mul, inv_mul_cancel₀ hK_pos.ne', ENNReal.ofReal_one]⟩
  let F : Measure ℝ := ν.map coeS
  have hF_prob : IsProbabilityMeasure F :=
    (Measure.isProbabilityMeasure_map_iff hcoe_meas.aemeasurable).mpr hν_prob
  have hF_bdd : F (Icc (-K) K)ᶜ = 0 := by
    rw [Measure.map_apply hcoe_meas measurableSet_Icc.compl]
    have hempty : coeS ⁻¹' (Icc (-K) K)ᶜ = ∅ := by
      ext θ; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not, coeS]
      exact θ.1.2
    rw [hempty, measure_empty]
  have htilt := tilted_bounded_same_support_and_cgf_derivs (F := F) ⟨K, hF_bdd⟩
  refine ⟨hK_pos, hF_prob, hF_bdd, fun x ↦ ⟨?_, ?_⟩⟩
  · have hint : Integrable (fun u : ℝ ↦ Real.exp (x * u)) F := by
      have hx : x ∈ integrableExpSet (id : ℝ → ℝ) F := htilt.1 ▸ mem_univ x
      simpa [integrableExpSet] using hx
    rw [integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun u ↦ (Real.exp_pos _).le) hint]
    have hsupp : Function.support (fun u : ℝ ↦ Real.exp (x * u)) = univ := by
      ext u; simp
    rw [hsupp, measure_univ]; exact zero_lt_one
  · rw [integral_map hcoe_meas.aemeasurable
        (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (x * u)).aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (hw_meas.const_mul K_w⁻¹).ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have heq : (fun θ : S ↦ (ENNReal.ofReal (K_w⁻¹ * w θ)).toReal • Real.exp (x * coeS θ)) =
        fun θ : S ↦ K_w⁻¹ * (w θ * Real.exp (x * coeS θ)) := by
      ext θ; rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hK_pos.le) (hw_pos θ).le),
        smul_eq_mul, mul_assoc]
    rw [heq, integral_const_mul]

/-- Repaired two-sided sufficient-statistic optimality for single-parameter exponential families
under composite-null integrated false-alarm control: there exist extended-real thresholds `ℓ ≤ u`
and a boundary tie-breaker `γ` such that `twoSidedStatRule T ℓ u γ` is optimal with exact
average size `α`. -/
theorem compositeAvg_exponentialFamily {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {h T : Y → ℝ}
    (hh_meas : Measurable h) (hh_nonneg : ∀ y, 0 ≤ h y) (hT_meas : Measurable T)
    (hh_pos : μ {y | 0 < h y} ≠ 0) {K a b : ℝ} (hK : max |a| |b| < K) (hab : a ≤ b)
    (hΘ_sub : Icc (-K) K ⊆ expFamilyDomain μ h T)
    (Λ₀ : Measure {θ : Icc (-K) K | (θ : ℝ) ∈ Icc a b})
    (Λ₁ : Measure ({θ : Icc (-K) K | (θ : ℝ) ∈ Icc a b}ᶜ : Set (Icc (-K) K)))
    [IsProbabilityMeasure Λ₀] [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IsRegularUtility g)
    (hg_pos : HasPosDerivOnOpenUnit g) :
    let Θ₀ : Set (Icc (-K) K) := {θ : Icc (-K) K | (θ : ℝ) ∈ Icc a b}
    let f : Icc (-K) K → Y → ℝ := fun θ ↦ expFamilyDensity μ h T θ
    ∃ (ℓ u : EReal) (γ : Y → ℝ), IsRandomizedTest γ ∧ ℓ ≤ u ∧
      IsOptimalCompositeAvg μ f Θ₀ Θ₀ᶜ g Λ₀ Λ₁ α (twoSidedStatRule T ℓ u γ) ∧
      (∫ θ : Θ₀, powerFun μ f (twoSidedStatRule T ℓ u γ) θ ∂Λ₀) = α := by
  intro Θ₀ f
  have hK_pos : 0 < K := (abs_nonneg a).trans_lt ((le_max_left _ _).trans_lt hK)
  have : Nonempty (Icc (-K) K) := ⟨⟨0, ⟨by linarith, by linarith⟩⟩⟩
  have hf : IsDensityFamily μ f :=
    isDensityFamily_expFamilyDensity hh_meas hh_nonneg hT_meas hh_pos hΘ_sub
  have hcont : HasTVContinuousMutuallyAbsCont μ f :=
    hasTVContinuousMutuallyAbsCont_expFamilyDensity hh_nonneg hh_pos isCompact_Icc hΘ_sub
  have : CompactSpace (Icc (-K) K) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨δStar, κ, γ, hκ_pos, hγ, hopt, hδStar_size, hδStar_eq⟩ :=
    compositeAvg_exists_thresholdDensityRule_of_hasPosDeriv hf hcont Θ₀ Θ₀ᶜ Λ₀ Λ₁ hα hg hg_pos
  have hδStar : IsRandomizedTest δStar := (isOptimalCompositeAvg_iff.mp hopt).1
  have hopt_ineq := (isOptimalCompositeAvg_iff.mp hopt).2.2
  obtain ⟨hIoo, hm_pos, hm_le_M, hM_lt⟩ :=
    interior_bounds_of_size_eq hf hcont hα hδStar hδStar_size
  obtain ⟨C₁, hC₁_nn, hC₁_theta⟩ :=
    exists_deriv_bound_of_mem_Ioo hf hg hδStar hm_pos hm_le_M hM_lt
  set c : ℝ → ℝ := expFamilyNormConst μ h T
  have hc_cont : Continuous (fun θ : Icc (-K) K ↦ c θ) :=
    continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_expFamilyNormConst hh_nonneg hh_pos isCompact_Icc hΘ_sub)
  have hc_pos : ∀ θ : Icc (-K) K, 0 < c θ := fun θ ↦
    expFamilyNormConst_pos hh_nonneg hh_pos (hΘ_sub θ.2)
  obtain ⟨θc, _, hθc_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc_cont.continuousOn
  set C₂ : ℝ := c θc
  have hC₂_bound : ∀ θ : Icc (-K) K, c θ ≤ C₂ := fun θ ↦ hθc_max (mem_univ θ)
  let w₁ : (Θ₀ᶜ : Set (Icc (-K) K)) → ℝ := fun θ ↦ deriv g (powerFun μ f δStar θ.1) * c θ.1
  let w₀ : Θ₀ → ℝ := fun θ ↦ c θ.1
  have hw₁_pos : ∀ θ : (Θ₀ᶜ : Set (Icc (-K) K)), 0 < w₁ θ := fun θ ↦
    mul_pos (hasPosDerivOnOpenUnit_iff.mp hg_pos _ (hIoo θ.1)) (hc_pos θ.1)
  have hw₀_pos : ∀ θ : Θ₀, 0 < w₀ θ := fun θ ↦ hc_pos θ.1
  have hw₁_meas : Measurable w₁ :=
    ((measurable_deriv g).comp ((hf.measurable_powerFun hδStar.measurable).comp
      measurable_subtype_coe)).mul (hc_cont.measurable.comp measurable_subtype_coe)
  have hw₀_meas : Measurable w₀ := hc_cont.measurable.comp measurable_subtype_coe
  have hw₁_int : Integrable w₁ Λ₁ := by
    refine Integrable.of_bound hw₁_meas.aestronglyMeasurable (C₁ * C₂)
      (Filter.Eventually.of_forall fun θ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hc_pos θ.1)]
    exact mul_le_mul (hC₁_theta θ.1) (hC₂_bound θ.1) (hc_pos θ.1).le hC₁_nn
  have hw₀_int : Integrable w₀ Λ₀ := by
    refine Integrable.of_bound hw₀_meas.aestronglyMeasurable C₂
      (Filter.Eventually.of_forall fun θ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hc_pos θ.1)]; exact hC₂_bound θ.1
  obtain ⟨hK₁_pos, hF_U_prob, hF_U_bdd, hmgf_U_props⟩ :=
    expFamily_pushforward_tilt_props Λ₁ hw₁_meas hw₁_pos hw₁_int
  obtain ⟨hK₂_pos, hF_V_prob, hF_V_bdd, hmgf_V_props⟩ :=
    expFamily_pushforward_tilt_props Λ₀ hw₀_meas hw₀_pos hw₀_int
  set K₁ : ℝ := ∫ θ : (Θ₀ᶜ : Set (Icc (-K) K)), w₁ θ ∂Λ₁
  set K₂ : ℝ := ∫ θ : Θ₀, w₀ θ ∂Λ₀
  set coe₁ : (Θ₀ᶜ : Set (Icc (-K) K)) → ℝ := fun θ ↦ (θ.1 : ℝ)
  set coe₀ : Θ₀ → ℝ := fun θ ↦ (θ.1 : ℝ)
  set F_U : Measure ℝ := (Λ₁.withDensity (fun θ ↦ ENNReal.ofReal (K₁⁻¹ * w₁ θ))).map coe₁
  set F_V : Measure ℝ := (Λ₀.withDensity (fun θ ↦ ENNReal.ofReal (K₂⁻¹ * w₀ θ))).map coe₀
  have hcoe₁_meas : Measurable coe₁ := measurable_subtype_coe.comp measurable_subtype_coe
  have hcoe₀_meas : Measurable coe₀ := measurable_subtype_coe.comp measurable_subtype_coe
  have hF_V_supp : F_V (Icc a b)ᶜ = 0 := by
    rw [Measure.map_apply hcoe₀_meas measurableSet_Icc.compl]
    have hempty : coe₀ ⁻¹' (Icc a b)ᶜ = ∅ := by
      ext θ; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not, coe₀]
      exact θ.2
    rw [hempty, measure_empty]
  have hF_U_supp : F_U (Icc a b) = 0 := by
    rw [Measure.map_apply hcoe₁_meas measurableSet_Icc]
    have hempty : coe₁ ⁻¹' Icc a b = ∅ := by
      ext θ; simp only [mem_preimage, mem_empty_iff_false, iff_false, coe₁]; exact θ.2
    rw [hempty, measure_empty]
  have hU_tilt := tilted_bounded_same_support_and_cgf_derivs (F := F_U) ⟨K, hF_U_bdd⟩
  have hV_tilt := tilted_bounded_same_support_and_cgf_derivs (F := F_V) ⟨K, hF_V_bdd⟩
  let ψ : ℝ → ℝ := fun x ↦ cgf (id : ℝ → ℝ) F_U x - cgf (id : ℝ → ℝ) F_V x - Real.log (κ * K₂ / K₁)
  have hψ_an : AnalyticOnNhd ℝ ψ univ := (hU_tilt.2.1.sub hV_tilt.2.1).sub analyticOnNhd_const
  have hψ_deriv_eq : deriv ψ = fun x ↦
      deriv (cgf (id : ℝ → ℝ) F_U) x - deriv (cgf (id : ℝ → ℝ) F_V) x := by
    ext x
    exact (((hU_tilt.2.1 x (mem_univ x)).differentiableAt.hasDerivAt.sub
      (hV_tilt.2.1 x (mem_univ x)).differentiableAt.hasDerivAt).sub_const _).deriv
  have hψ_snd_pos : ∀ x : ℝ, deriv ψ x = 0 → 0 < deriv (deriv ψ) x := fun x hx ↦ by
    have hx' : deriv (cgf (id : ℝ → ℝ) F_U) x = deriv (cgf (id : ℝ → ℝ) F_V) x := by
      rw [hψ_deriv_eq] at hx; exact sub_eq_zero.mp hx
    have hUx := hU_tilt.2.2.2 x; have hVx := hV_tilt.2.2.2 x
    have : IsProbabilityMeasure (F_U.tilted (fun u : ℝ ↦ x * u)) := hUx.1
    have : IsProbabilityMeasure (F_V.tilted (fun u : ℝ ↦ x * u)) := hVx.1
    have hmean : ∫ u, u ∂(F_U.tilted (fun u : ℝ ↦ x * u)) =
        ∫ v, v ∂(F_V.tilted (fun v : ℝ ↦ x * v)) := by
      change _ = ∫ v, v ∂(F_V.tilted (fun u : ℝ ↦ x * u))
      rw [hUx.2.2.2.2.2.1, hVx.2.2.2.2.2.1]; exact hx'
    have hvar_lt := variance_lt_of_supported_Icc_and_outside hab (hVx.2.1 hF_V_supp)
      (hUx.2.1 hF_U_supp) hUx.2.2.2.2.1 hmean
    have hd2 : deriv (deriv ψ) x =
        deriv (deriv (cgf (id : ℝ → ℝ) F_U)) x - deriv (deriv (cgf (id : ℝ → ℝ) F_V)) x := by
      rw [hψ_deriv_eq]
      exact ((hU_tilt.2.1.deriv x (mem_univ x)).differentiableAt.hasDerivAt.sub
        (hV_tilt.2.1.deriv x (mem_univ x)).differentiableAt.hasDerivAt).deriv
    have hcgf_U : cgf (id : ℝ → ℝ) F_U = fun t ↦ Real.log (∫ u, Real.exp (t * u) ∂F_U) := rfl
    have hcgf_V : cgf (id : ℝ → ℝ) F_V = fun t ↦ Real.log (∫ u, Real.exp (t * u) ∂F_V) := rfl
    rw [hd2, hcgf_U, hcgf_V, ← hUx.2.2.2.2.2.2, ← hVx.2.2.2.2.2.2]; linarith
  have hψ_sqc := strictQuasiconvex_of_analytic_deriv_snd_pos hψ_an hψ_snd_pos
  have hH_rep : ∀ y : Y,
      weightedAltDensity μ f Θ₀ᶜ g Λ₁ δStar y =
        K₁ * h y * ∫ u, Real.exp (T y * u) ∂F_U := fun y ↦ by
    rw [weightedAltDensity_apply, (hmgf_U_props (T y)).2,
      show K₁ * h y * (K₁⁻¹ * ∫ θ : (Θ₀ᶜ : Set (Icc (-K) K)), w₁ θ * Real.exp (T y * θ.1.1) ∂Λ₁) =
        h y * (K₁ * K₁⁻¹ *
          ∫ θ : (Θ₀ᶜ : Set (Icc (-K) K)), w₁ θ * Real.exp (T y * θ.1.1) ∂Λ₁) by ring,
      mul_inv_cancel₀ hK₁_pos.ne', one_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only [f, w₁, c]; rw [expFamilyDensity_apply, mul_comm (T y)]; ring
  have hf₀_rep : ∀ y : Y,
      integratedNullDensity f Θ₀ Λ₀ y = K₂ * h y * ∫ v, Real.exp (T y * v) ∂F_V := fun y ↦ by
    rw [integratedNullDensity_apply, (hmgf_V_props (T y)).2,
      show K₂ * h y * (K₂⁻¹ * ∫ θ : Θ₀, w₀ θ * Real.exp (T y * θ.1.1) ∂Λ₀) =
        h y * (K₂ * K₂⁻¹ * ∫ θ : Θ₀, w₀ θ * Real.exp (T y * θ.1.1) ∂Λ₀) by ring,
      mul_inv_cancel₀ hK₂_pos.ne', one_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only [f, w₀, c]; rw [expFamilyDensity_apply, mul_comm (T y)]; ring
  have hdiff_eq : ∀ y : Y,
      weightedAltDensity μ f Θ₀ᶜ g Λ₁ δStar y - κ * integratedNullDensity f Θ₀ Λ₀ y =
        (κ * K₂ * h y * ∫ v, Real.exp (T y * v) ∂F_V) * (Real.exp (ψ (T y)) - 1) := fun y ↦ by
    rw [hH_rep y, hf₀_rep y]
    have hexp : Real.exp (ψ (T y)) =
        (∫ u, Real.exp (T y * u) ∂F_U) / (∫ v, Real.exp (T y * v) ∂F_V) / (κ * K₂ / K₁) := by
      dsimp only [ψ]
      change Real.exp (Real.log (∫ u, Real.exp (T y * u) ∂F_U) -
        Real.log (∫ v, Real.exp (T y * v) ∂F_V) - Real.log (κ * K₂ / K₁)) = _
      rw [Real.exp_sub, Real.exp_sub, Real.exp_log (hmgf_U_props (T y)).1,
        Real.exp_log (hmgf_V_props (T y)).1,
        Real.exp_log (div_pos (mul_pos hκ_pos hK₂_pos) hK₁_pos)]
    rw [hexp]
    have hV0 := (hmgf_V_props (T y)).1.ne'
    field_simp [hV0, hκ_pos.ne', hK₁_pos.ne', hK₂_pos.ne']
  have hψ_ne : ∃ x : ℝ, ψ x ≤ 0 := by
    by_contra hpos; push Not at hpos
    have hmul_eq : ∀ (θ : Icc (-K) K) (y : Y), δStar y * f θ y = f θ y := fun θ y ↦ by
      rcases eq_or_lt_of_le (hh_nonneg y) with hy0 | hy_pos
      · simp [f, expFamilyDensity_apply, ← hy0]
      · have hpos_fac : 0 < κ * K₂ * h y * ∫ v, Real.exp (T y * v) ∂F_V :=
          mul_pos (mul_pos (mul_pos hκ_pos hK₂_pos) hy_pos) (hmgf_V_props (T y)).1
        have hlt : κ * integratedNullDensity f Θ₀ Λ₀ y <
            weightedAltDensity μ f Θ₀ᶜ g Λ₁ δStar y := by
          rw [← sub_pos, hdiff_eq y]
          exact mul_pos hpos_fac (sub_pos.mpr (Real.one_lt_exp_iff.mpr (hpos (T y))))
        rw [hδStar_eq y, thresholdDensityRule_apply, ite_eq_left hlt, one_mul]
    have hpow1 : ∀ θ : Icc (-K) K, powerFun μ f δStar θ = 1 := fun θ ↦ by
      rw [powerFun_apply]; simp_rw [hmul_eq θ]; exact hf.integral_eq_one θ
    have hnull1 : ∫ θ : Θ₀, powerFun μ f δStar θ ∂Λ₀ = 1 := by
      simp_rw [hpow1]
      rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
    linarith [hα.2, hδStar_size]
  let J : Set ℝ := {x : ℝ | ψ x ≤ 0}
  let ℓ : EReal := sInf ((fun x : ℝ ↦ (x : EReal)) '' J)
  let u : EReal := sSup ((fun x : ℝ ↦ (x : EReal)) '' J)
  have hbounds := exists_ereal_bounds_of_strictQuasiconvex hψ_an.continuous hψ_sqc hψ_ne
  dsimp only at hbounds
  obtain ⟨hℓu, h_out, h_in, h_bd, _⟩ := hbounds
  have hmatch_pos : ∀ y : Y, 0 < h y → twoSidedStatRule T ℓ u γ y = δStar y := fun y hy ↦ by
    have hpos_fac : 0 < κ * K₂ * h y * ∫ v, Real.exp (T y * v) ∂F_V :=
      mul_pos (mul_pos (mul_pos hκ_pos hK₂_pos) hy) (hmgf_V_props (T y)).1
    rw [hδStar_eq y, thresholdDensityRule_apply, twoSidedStatRule_apply]
    by_cases hout : u < (T y : EReal) ∨ (T y : EReal) < ℓ
    · have hlt : κ * integratedNullDensity f Θ₀ Λ₀ y <
          weightedAltDensity μ f Θ₀ᶜ g Λ₁ δStar y := by
        rw [← sub_pos, hdiff_eq y]
        exact mul_pos hpos_fac (sub_pos.mpr (Real.one_lt_exp_iff.mpr (h_out (T y) hout)))
      rw [ite_eq_left hout, ite_eq_left hlt]
    · rw [ite_eq_right hout]
      by_cases hbd : (T y : EReal) = ℓ ∨ (T y : EReal) = u
      · have heq : weightedAltDensity μ f Θ₀ᶜ g Λ₁ δStar y =
            κ * integratedNullDensity f Θ₀ Λ₀ y := by
          rw [← sub_eq_zero, hdiff_eq y, h_bd (T y) hbd, Real.exp_zero, sub_self, mul_zero]
        rw [ite_eq_left hbd, ite_eq_right (not_lt_of_ge heq.le), ite_eq_left heq]
      · have hℓ_lt : ℓ < (T y : EReal) := lt_of_le_of_ne
          (not_lt.mp fun h ↦ hout (Or.inr h)) fun h ↦ hbd (Or.inl h.symm)
        have hlt_u : (T y : EReal) < u := lt_of_le_of_ne
          (not_lt.mp fun h ↦ hout (Or.inl h)) fun h ↦ hbd (Or.inr h)
        have hlt : weightedAltDensity μ f Θ₀ᶜ g Λ₁ δStar y <
            κ * integratedNullDensity f Θ₀ Λ₀ y := by
          rw [← sub_neg, hdiff_eq y]
          exact mul_neg_of_pos_of_neg hpos_fac
            (sub_neg.mpr (Real.exp_lt_one_iff.mpr (h_in (T y) hℓ_lt hlt_u)))
        rw [ite_eq_right hbd, ite_eq_right (not_lt_of_gt hlt), ite_eq_right hlt.ne]
  have hpow_eq : powerFun μ f (twoSidedStatRule T ℓ u γ) = powerFun μ f δStar := by
    ext θ; rw [powerFun_apply, powerFun_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rcases eq_or_lt_of_le (hh_nonneg y) with hy0 | hy_pos
    · simp [f, expFamilyDensity_apply, ← hy0]
    · rw [hmatch_pos y hy_pos]
  refine ⟨ℓ, u, γ, hγ, hℓu, ?_, by rw [hpow_eq, hδStar_size]⟩
  rw [isOptimalCompositeAvg_iff]
  refine ⟨isRandomizedTest_twoSidedStatRule hT_meas ℓ u hγ, by rw [hpow_eq, hδStar_size],
    fun δ hδ hδ_null ↦ ?_⟩
  have hle := hopt_ineq δ hδ hδ_null
  have hrhs : (∫ θ : (Θ₀ᶜ : Set (Icc (-K) K)),
      g (powerFun μ f (twoSidedStatRule T ℓ u γ) θ) ∂Λ₁) =
      ∫ θ : (Θ₀ᶜ : Set (Icc (-K) K)), g (powerFun μ f δStar θ) ∂Λ₁ :=
    integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by dsimp only; rw [hpow_eq])
  exact hle.trans_eq hrhs.symm

/-- Deterministic strict-interval sufficient-statistic optimality for exponential families under
composite-null integrated false-alarm control: when `T` has no point masses under `μ`, the optimal
rule simplifies to `detTwoSidedStatRule T ℓ u` with strict bounds `ℓ < u`. -/
theorem compositeAvg_exponentialFamily_det {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {h T : Y → ℝ}
    (hh_meas : Measurable h) (hh_nonneg : ∀ y, 0 ≤ h y) (hT_meas : Measurable T)
    (hT_atomless : ∀ c : ℝ, μ {y | T y = c} = 0)
    (hh_pos : μ {y | 0 < h y} ≠ 0) {K a b : ℝ} (hK : max |a| |b| < K) (hab : a ≤ b)
    (hΘ_sub : Icc (-K) K ⊆ expFamilyDomain μ h T)
    (Λ₀ : Measure {θ : Icc (-K) K | (θ : ℝ) ∈ Icc a b})
    (Λ₁ : Measure ({θ : Icc (-K) K | (θ : ℝ) ∈ Icc a b}ᶜ : Set (Icc (-K) K)))
    [IsProbabilityMeasure Λ₀] [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IsRegularUtility g)
    (hg_pos : HasPosDerivOnOpenUnit g) :
    let Θ₀ : Set (Icc (-K) K) := {θ : Icc (-K) K | (θ : ℝ) ∈ Icc a b}
    let f : Icc (-K) K → Y → ℝ := fun θ ↦ expFamilyDensity μ h T θ
    ∃ ℓ u : EReal, ℓ < u ∧
      IsOptimalCompositeAvg μ f Θ₀ Θ₀ᶜ g Λ₀ Λ₁ α (detTwoSidedStatRule T ℓ u) ∧
      (∫ θ : Θ₀, powerFun μ f (detTwoSidedStatRule T ℓ u) θ ∂Λ₀) = α := by
  intro Θ₀ f
  obtain ⟨ℓ, u, γ, _, hℓu, hopt, hsize⟩ :=
    compositeAvg_exponentialFamily hh_meas hh_nonneg hT_meas hh_pos hK hab hΘ_sub Λ₀ Λ₁ hα hg
      hg_pos
  have hf : IsDensityFamily μ f :=
    isDensityFamily_expFamilyDensity hh_meas hh_nonneg hT_meas hh_pos hΘ_sub
  have hT_null : ∀ e : EReal, μ {y | (T y : EReal) = e} = 0 := fun e ↦ by
    induction e using EReal.rec with
    | bot => simp
    | coe c => simpa using hT_atomless c
    | top => simp
  have hℓ_ne_u : ℓ ≠ u := by
    rintro rfl
    have hae_ne : ∀ᵐ y ∂μ, (T y : EReal) ≠ ℓ := ae_iff.mpr (by simpa using hT_null ℓ)
    have hae_one : twoSidedStatRule T ℓ ℓ γ =ᵐ[μ] alwaysRejectRule := by
      filter_upwards [hae_ne] with y hy
      rw [twoSidedStatRule_apply, alwaysRejectRule_apply]
      rcases lt_trichotomy (T y : EReal) ℓ with h1 | h1 | h1
      · exact ite_eq_left (Or.inr h1)
      · exact absurd h1 hy
      · exact ite_eq_left (Or.inl h1)
    have hpow1 : ∀ θ : Icc (-K) K, powerFun μ f (twoSidedStatRule T ℓ ℓ γ) θ = 1 := fun θ ↦ by
      rw [powerFun_congr_ae hae_one, hf.powerFun_alwaysRejectRule]
    have hnull1 : ∫ θ : Θ₀, powerFun μ f (twoSidedStatRule T ℓ ℓ γ) θ ∂Λ₀ = 1 := by
      simp_rw [hpow1]
      rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
    linarith [hα.2]
  have hbd_null : μ {y | (T y : EReal) = ℓ ∨ (T y : EReal) = u} = 0 :=
    measure_union_null (hT_null ℓ) (hT_null u)
  have hae_det : detTwoSidedStatRule T ℓ u =ᵐ[μ] twoSidedStatRule T ℓ u γ := by
    have hae_not : ∀ᵐ y ∂μ, ¬ ((T y : EReal) = ℓ ∨ (T y : EReal) = u) := by
      rw [ae_iff]; convert hbd_null using 2; ext y; simp only [mem_ofPred_eq, not_not]
    filter_upwards [hae_not] with y hy
    rw [detTwoSidedStatRule_eq_twoSidedStatRule, twoSidedStatRule_apply, twoSidedStatRule_apply]
    by_cases h1 : u < (T y : EReal) ∨ (T y : EReal) < ℓ <;> simp [h1, hy]
  have hpow_eq : powerFun μ f (detTwoSidedStatRule T ℓ u) =
      powerFun μ f (twoSidedStatRule T ℓ u γ) := powerFun_congr_ae hae_det
  refine ⟨ℓ, u, lt_of_le_of_ne hℓu hℓ_ne_u, ?_, by rw [hpow_eq, hsize]⟩
  rw [isOptimalCompositeAvg_iff] at hopt ⊢
  refine ⟨isRandomizedTest_detTwoSidedStatRule hT_meas ℓ u, by rw [hpow_eq]; exact hopt.2.1,
    fun δ hδ hδle ↦ ?_⟩
  have hle := hopt.2.2 δ hδ hδle
  have hrhs : (∫ θ : (Θ₀ᶜ : Set (Icc (-K) K)),
      g (powerFun μ f (detTwoSidedStatRule T ℓ u) θ) ∂Λ₁) =
      ∫ θ : (Θ₀ᶜ : Set (Icc (-K) K)),
        g (powerFun μ f (twoSidedStatRule T ℓ u γ) θ) ∂Λ₁ :=
    integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by dsimp only; rw [hpow_eq])
  exact hle.trans_eq hrhs.symm

/-! ### 4. Normal Integrated-Null Model (Section V-A) -/

/-- Closed-form power of the deterministic two-sided rule `detTwoSidedStatRule id ℓ u` under
`gaussianLocationDensity 1 θ` for any extended-real bounds `ℓ ≤ u`. -/
theorem normalDetRulePower {ℓ u : EReal} (hℓu : ℓ ≤ u) (θ : ℝ) :
    powerFun volume (gaussianLocationDensity 1) (detTwoSidedStatRule id ℓ u) θ =
      (match ℓ with
      | (⊥ : EReal) => (0 : ℝ)
      | (a : ℝ) => cdf (gaussianReal 0 1) (a - θ)
      | (⊤ : EReal) => 1) +
      (match u with
      | (⊥ : EReal) => (1 : ℝ)
      | (b : ℝ) => 1 - cdf (gaussianReal 0 1) (b - θ)
      | (⊤ : EReal) => 0) := by
  classical
  let S : Set ℝ := (Real.toEReal ⁻¹' Ioo ℓ u)ᶜ
  have hS_meas : MeasurableSet S :=
    (measurableSet_Ioo.preimage measurable_coe_real_ereal).compl
  have hdet_eq : detTwoSidedStatRule id ℓ u = S.indicator (1 : ℝ → ℝ) := by
    ext y
    rw [detTwoSidedStatRule_apply, indicator_apply]
    by_cases hy : y ∈ S
    · have hy' : u ≤ (y : EReal) ∨ (y : EReal) ≤ ℓ := by
        simp only [S, mem_compl_iff, mem_preimage, mem_Ioo, not_and, not_lt] at hy
        rcases le_or_gt u (y : EReal) with h | h
        · exact Or.inl h
        · exact Or.inr (not_lt.mp fun hlt ↦ not_le_of_gt h (hy hlt))
      simp [hy, hy']
    · have hy' : ¬ (u ≤ (y : EReal) ∨ (y : EReal) ≤ ℓ) := by
        simp only [S, mem_compl_iff, mem_preimage, mem_Ioo, not_not] at hy
        rintro (h | h) <;> [exact not_le_of_gt hy.2 h; exact not_le_of_gt hy.1 h]
      simp [hy, hy']
  have hpow_real : powerFun volume (gaussianLocationDensity 1) (detTwoSidedStatRule id ℓ u) θ =
      1 - (gaussianReal θ 1).real (Real.toEReal ⁻¹' Ioo ℓ u) := by
    have hgauss : gaussianReal θ 1 =
        volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianLocationDensity 1 θ y)) := by
      rw [gaussianReal_of_var_ne_zero θ one_ne_zero, gaussianPDF_def]
      congr 1; ext y; rw [gaussianLocationDensity_one_eq_gaussianPDFReal]
    rw [powerFun_apply, hdet_eq]
    have heq : ∫ y, S.indicator (1 : ℝ → ℝ) y * gaussianLocationDensity 1 θ y ∂volume =
        testPower (S.indicator (1 : ℝ → ℝ)) (gaussianReal θ 1) := by
      rw [hgauss, testPower_withDensity_ofReal volume
        ((isDensityFamily_gaussianLocationDensity zero_lt_one).measurable θ)
        ((isDensityFamily_gaussianLocationDensity zero_lt_one).nonneg θ)]
    rw [heq, testPower_indicator_one hS_meas,
      probReal_compl_eq_one_sub (measurableSet_Ioo.preimage measurable_coe_real_ereal)]
  rw [hpow_real]
  induction ℓ using EReal.rec with
  | bot =>
    induction u using EReal.rec with
    | bot =>
      have : Real.toEReal ⁻¹' Ioo (⊥ : EReal) ⊥ = ∅ := by ext y; simp
      rw [this, measureReal_empty]
      change (1 : ℝ) - 0 = 0 + 1; norm_num
    | coe b =>
      have hpre : Real.toEReal ⁻¹' Ioo (⊥ : EReal) (b : EReal) = Iio b := by ext y; simp
      have hcompl : 1 - (gaussianReal θ 1).real (Iio b) = (gaussianReal θ 1).real (Ici b) := by
        rw [← Set.compl_Iio]; exact (probReal_compl_eq_one_sub measurableSet_Iio).symm
      have hsing : (gaussianReal θ 1) {b} = 0 := by
        rw [gaussianReal_of_var_ne_zero θ one_ne_zero, gaussianPDF_def,
          withDensity_apply _ (measurableSet_singleton b)]
        exact setLIntegral_measure_zero _ _ Real.volume_singleton
      have hci_oi_meas : (gaussianReal θ 1) (Ici b) = (gaussianReal θ 1) (Ioi b) := by
        refine le_antisymm ?_ (measure_mono Ioi_subset_Ici_self)
        rw [← Ioi_union_left]
        exact (measure_union_le _ _).trans_eq (by rw [hsing, add_zero])
      have hci_oi : (gaussianReal θ 1).real (Ici b) = (gaussianReal θ 1).real (Ioi b) := by
        simp only [measureReal_def, hci_oi_meas]
      rw [hpre, hcompl, hci_oi, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf θ
        one_ne_zero b]
      have hc : (θ - b) / √((1 : NNReal) : ℝ) = -(b - θ) := by norm_num
      rw [hc, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
      change 1 - cdf (gaussianReal 0 1) (b - θ) = 0 + (1 - cdf (gaussianReal 0 1) (b - θ)); ring
    | top =>
      have hpre : Real.toEReal ⁻¹' Ioo (⊥ : EReal) ⊤ = univ := by ext y; simp
      rw [hpre, probReal_univ]; change (1 : ℝ) - 1 = 0 + 0; norm_num
  | coe a =>
    induction u using EReal.rec with
    | bot => exact absurd hℓu (not_le_of_gt (EReal.bot_lt_coe a))
    | coe b =>
      have hab : a ≤ b := EReal.coe_le_coe_iff.mp hℓu
      rw [EReal.preimage_coe_Ioo a b,
        TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one θ one_ne_zero hab
          subset_rfl Ioo_subset_Icc_self]
      simp only [NNReal.coe_one, Real.sqrt_one, div_one]
      change 1 - (cdf (gaussianReal 0 1) (b - θ) - cdf (gaussianReal 0 1) (a - θ)) =
        cdf (gaussianReal 0 1) (a - θ) + (1 - cdf (gaussianReal 0 1) (b - θ)); ring
    | top =>
      have hpre : Real.toEReal ⁻¹' Ioo (a : EReal) ⊤ = Ioi a := by ext y; simp
      have hcompl : 1 - (gaussianReal θ 1).real (Ioi a) = (gaussianReal θ 1).real (Iic a) := by
        rw [← Set.compl_Ioi]; exact (probReal_compl_eq_one_sub measurableSet_Ioi).symm
      rw [hpre, hcompl, ← cdf_eq_real,
        TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one θ one_ne_zero a]
      simp only [NNReal.coe_one, Real.sqrt_one, div_one]
      change cdf (gaussianReal 0 1) (a - θ) = cdf (gaussianReal 0 1) (a - θ) + 0; ring
  | top =>
    induction u using EReal.rec with
    | bot => exact absurd hℓu (not_le_of_gt bot_lt_top)
    | coe b => exact absurd hℓu (not_le_of_gt (EReal.coe_lt_top b))
    | top =>
      have : Real.toEReal ⁻¹' Ioo (⊤ : EReal) ⊤ = ∅ := by ext y; simp
      rw [this, measureReal_empty]; change (1 : ℝ) - 0 = 1 + 0; norm_num

/-- Existence of an optimal deterministic two-sided rule `detTwoSidedStatRule id ℓ u` with
`ℓ < u` and exact average null size `α` for the Section V-A normal model (`Θ = [-1, 1]`,
`Θ₀ = [-1/5, 2/5]`, `g = Real.sqrt`) under any probability priors `Λ₀, Λ₁`. -/
theorem normalCompositeAvg_exists_detTwoSided
    (Λ₀ : Measure {θ : Icc (-1 : ℝ) 1 | (θ : ℝ) ∈ Icc (-1 / 5 : ℝ) (2 / 5)})
    (Λ₁ : Measure ({θ : Icc (-1 : ℝ) 1 | (θ : ℝ) ∈ Icc (-1 / 5 : ℝ) (2 / 5)}ᶜ :
      Set (Icc (-1 : ℝ) 1)))
    [IsProbabilityMeasure Λ₀] [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    let Θ₀ : Set (Icc (-1 : ℝ) 1) := {θ : Icc (-1 : ℝ) 1 | (θ : ℝ) ∈ Icc (-1 / 5 : ℝ) (2 / 5)}
    let f : Icc (-1 : ℝ) 1 → ℝ → ℝ := fun θ ↦ gaussianLocationDensity 1 θ
    ∃ ℓ u : EReal, ℓ < u ∧
      IsOptimalCompositeAvg volume f Θ₀ Θ₀ᶜ Real.sqrt Λ₀ Λ₁ α (detTwoSidedStatRule id ℓ u) ∧
      (∫ θ : Θ₀, powerFun volume f (detTwoSidedStatRule id ℓ u) θ ∂Λ₀) = α := by
  intro Θ₀ f
  let h : ℝ → ℝ := gaussianBaseMeasureDensity 1
  have hh_meas : Measurable h := by dsimp only [h]; rw [gaussianBaseMeasureDensity_def]; fun_prop
  have hh_nonneg : ∀ y, 0 ≤ h y := fun y ↦ by
    dsimp only [h]; rw [gaussianBaseMeasureDensity_apply]; positivity
  have hh_pos : volume {y | 0 < h y} ≠ 0 := by
    have huniv : {y : ℝ | 0 < h y} = univ := by
      ext y; simp only [mem_ofPred_eq, mem_univ, iff_true, h, gaussianBaseMeasureDensity_apply]
      positivity
    rw [huniv]; simp
  have hT_atomless : ∀ c : ℝ, volume {y : ℝ | id y = c} = 0 := fun c ↦ by
    have : {y : ℝ | id y = c} = {c} := rfl
    rw [this, Real.volume_singleton]
  have hΘ_sub : Icc (-1 : ℝ) 1 ⊆ expFamilyDomain volume h id := by
    have hstat : gaussianSuffStat 1 = (id : ℝ → ℝ) := by ext y; simp [gaussianSuffStat_apply]
    intro θ _
    dsimp only [h]
    rw [← hstat, expFamilyDomain_gaussian_eq_univ zero_lt_one]; exact mem_univ θ
  have hg_reg : IsRegularUtility Real.sqrt := by
    have hpow := isRegularUtility_rpow (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [isRegularUtility_iff] at hpow ⊢
    exact ⟨hpow.1.congr fun t _ ↦ Real.sqrt_eq_rpow t,
      hpow.2.congr fun t _ ↦ Real.sqrt_eq_rpow t⟩
  have hg_pos : HasPosDerivOnOpenUnit Real.sqrt := by
    rw [hasPosDerivOnOpenUnit_iff]; intro t ht
    have hpow := hasPosDerivOnOpenUnit_iff.mp
      (hasPosDerivOnOpenUnit_rpow (show (0 : ℝ) < 1 / 2 by norm_num)) t ht
    have hev : Real.sqrt =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ (1 / 2 : ℝ) :=
      Filter.Eventually.of_forall fun s ↦ Real.sqrt_eq_rpow s
    rwa [hev.deriv_eq]
  have hf_eq : f = fun θ : Icc (-1 : ℝ) 1 ↦ expFamilyDensity volume h id θ := by
    ext θ y
    have h1 := gaussianLocationDensity_eq_expFamilyDensity zero_lt_one (θ : ℝ) y
    have hstat : gaussianSuffStat 1 = (id : ℝ → ℝ) := by ext z; simp [gaussianSuffStat_apply]
    simpa [f, h, hstat] using h1
  rw [hf_eq]
  exact compositeAvg_exponentialFamily_det hh_meas hh_nonneg measurable_id hT_atomless hh_pos
    (by norm_num) (by norm_num) hΘ_sub Λ₀ Λ₁ hα hg_reg hg_pos

/-- Concrete Lebesgue formulation of the Section V-A normal model (`Θ = [-1, 1]`,
`Θ₀ = [-1/5, 2/5]`, unnormalized false-alarm bound `1/10` matching `α = 1/6` under the normalized
prior on `Θ₀`, and optimal deterministic rule `detTwoSidedStatRule id ℓ u` with `ℓ < u`). -/
theorem normalCompositeAvg_lebesgue_exists_detTwoSided :
    let Θ₀ : Set (Icc (-1 : ℝ) 1) := {θ : Icc (-1 : ℝ) 1 | (θ : ℝ) ∈ Icc (-1 / 5 : ℝ) (2 / 5)}
    let coe₀ : Θ₀ → ℝ := fun θ ↦ (θ.1 : ℝ)
    let coe₁ : (Θ₀ᶜ : Set (Icc (-1 : ℝ) 1)) → ℝ := fun θ ↦ (θ.1 : ℝ)
    let μ₀ : Measure Θ₀ := volume.comap coe₀
    let μ₁ : Measure (Θ₀ᶜ : Set (Icc (-1 : ℝ) 1)) := volume.comap coe₁
    let Λ₀ : Measure Θ₀ := (μ₀ univ)⁻¹ • μ₀
    let Λ₁ : Measure (Θ₀ᶜ : Set (Icc (-1 : ℝ) 1)) := (μ₁ univ)⁻¹ • μ₁
    let f : Icc (-1 : ℝ) 1 → ℝ → ℝ := fun θ ↦ gaussianLocationDensity 1 θ
    IsProbabilityMeasure Λ₀ ∧ IsProbabilityMeasure Λ₁ ∧
      ∃ ℓ u : EReal, ℓ < u ∧
        IsOptimalCompositeAvg volume f Θ₀ Θ₀ᶜ Real.sqrt Λ₀ Λ₁ (1 / 6)
          (detTwoSidedStatRule id ℓ u) ∧
        IsOptimalCompositeAvg volume f Θ₀ Θ₀ᶜ Real.sqrt μ₀ μ₁ (1 / 10)
          (detTwoSidedStatRule id ℓ u) ∧
        (∫ θ : Θ₀, powerFun volume f (detTwoSidedStatRule id ℓ u) θ ∂Λ₀) = 1 / 6 ∧
        (∫ θ : Θ₀, powerFun volume f (detTwoSidedStatRule id ℓ u) θ ∂μ₀) = 1 / 10 := by
  intro Θ₀ coe₀ coe₁ μ₀ μ₁ Λ₀ Λ₁ f
  have hcoe₀_inj : Function.Injective coe₀ := Subtype.coe_injective.comp Subtype.coe_injective
  have hcoe₁_inj : Function.Injective coe₁ := Subtype.coe_injective.comp Subtype.coe_injective
  have hΘ₀_img : coe₀ '' univ = Icc (-1 / 5 : ℝ) (2 / 5) := by
    ext x; simp only [mem_image, mem_univ, true_and, coe₀]
    refine ⟨?_, fun hx ↦ ⟨⟨⟨x, by linarith [hx.1], by linarith [hx.2]⟩, hx⟩, rfl⟩⟩
    rintro ⟨⟨⟨θ, _⟩, hθ0⟩, rfl⟩; exact hθ0
  have hΘ₁_img : coe₁ '' univ = Icc (-1 : ℝ) 1 \ Icc (-1 / 5 : ℝ) (2 / 5) := by
    ext x; simp only [mem_image, mem_univ, true_and, Set.mem_sdiff, coe₁]
    refine ⟨?_, fun ⟨h1, h0⟩ ↦ ⟨⟨⟨x, h1⟩, h0⟩, rfl⟩⟩
    rintro ⟨⟨⟨θ, h1⟩, h0⟩, rfl⟩; exact ⟨h1, h0⟩
  have hcoe₀_emb : MeasurableEmbedding coe₀ :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).comp
      (MeasurableEmbedding.subtype_coe (measurableSet_Icc.preimage measurable_subtype_coe))
  have hcoe₁_emb : MeasurableEmbedding coe₁ :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).comp
      (MeasurableEmbedding.subtype_coe (measurableSet_Icc.preimage measurable_subtype_coe).compl)
  have hμ₀_univ : μ₀ univ = ENNReal.ofReal (3 / 5 : ℝ) := by
    rw [Measure.comap_apply coe₀ hcoe₀_inj (fun _ hs ↦ hcoe₀_emb.measurableSet_image.mpr hs) _
      MeasurableSet.univ, hΘ₀_img, Real.volume_Icc]
    norm_num
  have hμ₁_univ : μ₁ univ = ENNReal.ofReal (7 / 5 : ℝ) := by
    rw [Measure.comap_apply coe₁ hcoe₁_inj (fun _ hs ↦ hcoe₁_emb.measurableSet_image.mpr hs) _
      MeasurableSet.univ, hΘ₁_img,
      measure_sdiff (Icc_subset_Icc (by norm_num) (by norm_num))
        measurableSet_Icc.nullMeasurableSet
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne),
      Real.volume_Icc, Real.volume_Icc]
    rw [show (1 : ℝ) - (-1) = 2 by norm_num, show (2 / 5 : ℝ) - (-1 / 5) = 3 / 5 by norm_num,
      ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  have hμ₀_fin : IsFiniteMeasure μ₀ := ⟨by rw [hμ₀_univ]; exact ENNReal.ofReal_lt_top⟩
  have hμ₁_fin : IsFiniteMeasure μ₁ := ⟨by rw [hμ₁_univ]; exact ENNReal.ofReal_lt_top⟩
  have hΛ₀_prob : IsProbabilityMeasure Λ₀ := isProbabilityMeasure_smul_inv_univ μ₀ fun h0 ↦ by
    rw [h0, FunLike.coe_zero, Pi.zero_apply] at hμ₀_univ
    exact absurd hμ₀_univ.symm (by rw [ENNReal.ofReal_eq_zero]; norm_num)
  have hΛ₁_prob : IsProbabilityMeasure Λ₁ := isProbabilityMeasure_smul_inv_univ μ₁ fun h0 ↦ by
    rw [h0, FunLike.coe_zero, Pi.zero_apply] at hμ₁_univ
    exact absurd hμ₁_univ.symm (by rw [ENNReal.ofReal_eq_zero]; norm_num)
  obtain ⟨ℓ, u, hℓu, hopt, hsize⟩ :=
    normalCompositeAvg_exists_detTwoSided Λ₀ Λ₁ (show (1 / 6 : ℝ) ∈ Ioo 0 1 by norm_num)
  have hμ₀_real : μ₀.real univ = 3 / 5 := by rw [measureReal_def, hμ₀_univ]; norm_num
  have hμ₁_real : μ₁.real univ = 7 / 5 := by rw [measureReal_def, hμ₁_univ]; norm_num
  have hscale₀ : ∀ δ : ℝ → ℝ,
      ∫ θ : Θ₀, powerFun volume f δ θ ∂Λ₀ =
        (3 / 5 : ℝ)⁻¹ * ∫ θ : Θ₀, powerFun volume f δ θ ∂μ₀ := fun δ ↦ by
    simp [Λ₀, integral_smul_measure, smul_eq_mul, ← measureReal_def, hμ₀_real]
  have hscale₁ : ∀ δ : ℝ → ℝ,
      ∫ θ : (Θ₀ᶜ : Set (Icc (-1 : ℝ) 1)), Real.sqrt (powerFun volume f δ θ) ∂Λ₁ =
        (7 / 5 : ℝ)⁻¹ *
          ∫ θ : (Θ₀ᶜ : Set (Icc (-1 : ℝ) 1)), Real.sqrt (powerFun volume f δ θ) ∂μ₁ := fun δ ↦ by
    simp [Λ₁, integral_smul_measure, smul_eq_mul, ← measureReal_def, hμ₁_real]
  have hopt_unnorm : IsOptimalCompositeAvg volume f Θ₀ Θ₀ᶜ Real.sqrt μ₀ μ₁ (1 / 10)
      (detTwoSidedStatRule id ℓ u) := by
    rw [isOptimalCompositeAvg_iff] at hopt ⊢
    refine ⟨hopt.1, by rw [hscale₀] at hopt; linarith [hopt.2.1], fun δ hδ hδle ↦ ?_⟩
    have hle := hopt.2.2 δ hδ (by rw [hscale₀]; linarith)
    rw [hscale₁, hscale₁] at hle
    linarith
  have hsize_unnorm :
      (∫ θ : Θ₀, powerFun volume f (detTwoSidedStatRule id ℓ u) θ ∂μ₀) = 1 / 10 := by
    rw [hscale₀] at hsize; linarith
  exact ⟨hΛ₀_prob, hΛ₁_prob, ℓ, u, hℓu, hopt, hopt_unnorm, hsize, hsize_unnorm⟩

end Papers.arxiv_2505_17851
