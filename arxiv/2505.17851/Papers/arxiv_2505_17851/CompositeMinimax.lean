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

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2505_17851.Defs

import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2505_17851.ExponentialFamily
import Papers.arxiv_2505_17851.StructuralResults

/-!
# Composite Minimax Neyman–Pearson Structure

This module formalizes Section VI and Appendix F of the paper (Theorem 10 and the
least-favorable distribution remark) under standard Lean axioms:

1. **Supremum false-alarm control (Theorem 10 & least-favorable remark)**:
   - Existence of an optimal decision rule `compositeSup_exists_optimal` on compact `Θ` with closed
     nonempty null hypothesis `Θ₀` and regular utility `g`.
   - Exact level saturation `sSup (powerFun μ f δStar '' Θ₀) = α` and uniform separation from
     `{0, 1}` (`compositeSup_sSup_eq_alpha_of_optimal`).
   - Hahn–Banach separation on `C(Θ₀, ℝ) × ℝ` (`geometric_hahn_banach_open`) and signed
     Riesz–Markov representation (`signedRieszMarkovEquiv`) producing a least-favorable probability
     distribution `Λ₀` on `Θ₀`, threshold `κ ≥ 0`, and tie-breaking randomization `γ` satisfying
     `∫ θ : Θ₀, (α - powerFun μ f δStar θ) ∂Λ₀ = 0`, least-favorable Neyman–Pearson optimality,
     and the threshold rule representation (`compositeSup_eq_ae_thresholdDensityRule_of_optimal`,
     `compositeSup_exists_thresholdDensityRule`).

## Source correspondence

Corresponds to `arXiv_SongDulekGezici.tex` (`arXiv:2505.17851v1`):
- `\label{theorem:composiste_supremum}`, `\label{app:composite_supremum}` —
  `compositeSup_exists_optimal`, `compositeSup_sSup_eq_alpha_of_optimal`,
  `compositeSup_eq_ae_thresholdDensityRule_of_optimal`, `compositeSup_exists_thresholdDensityRule`
- Section VI remark (least-favorable distribution) — least-favorable integral identity and
  averaged-null optimality in `compositeSup_eq_ae_thresholdDensityRule_of_optimal` and
  `compositeSup_exists_thresholdDensityRule`
-/

public section

namespace Papers.arxiv_2505_17851

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

/-! ### 1. Composite Supremum False-Alarm Control (Theorem 10) -/

section CompositeSupremum

private lemma continuousOn_compositeObj {Θ Y : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    {Θ₁ : Set Θ} {g : ℝ → ℝ} (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁]
    (hg : IsRegularUtility g) :
    ContinuousOn (fun p : C(Θ, ℝ) ↦ ∫ θ : Θ₁, g (p θ) ∂Λ₁) (powerSetContinuous μ f) := by
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  have huc : UniformContinuousOn g (Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun q hq hdist ↦ ?_⟩
  have hp_mem : ∀ θ : Θ, p θ ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨δp, hδp, hp_eq⟩ := mem_powerSetContinuous_iff.mp hp
    intro θ; exact (congrFun hp_eq θ) ▸ hf.powerFun_mem_Icc hδp θ
  have hq_mem : ∀ θ : Θ, q θ ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨δq, hδq, hq_eq⟩ := mem_powerSetContinuous_iff.mp hq
    intro θ; exact (congrFun hq_eq θ) ▸ hf.powerFun_mem_Icc hδq θ
  have hcont_gp : Continuous (fun θ : Θ₁ ↦ g (p θ)) :=
    hg.continuousOn.comp_continuous (p.continuous.comp continuous_subtype_val)
      (fun θ ↦ hp_mem θ.1)
  have hcont_gq : Continuous (fun θ : Θ₁ ↦ g (q θ)) :=
    hg.continuousOn.comp_continuous (q.continuous.comp continuous_subtype_val)
      (fun θ ↦ hq_mem θ.1)
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    hg.continuousOn.abs
  have hp_int : Integrable (fun θ : Θ₁ ↦ g (p θ)) Λ₁ :=
    Integrable.of_mem_Icc (-|g t₀|) |g t₀| hcont_gp.measurable.aemeasurable
      (Filter.Eventually.of_forall fun θ ↦ abs_le.mp (ht₀ (hp_mem θ.1)))
  have hq_int : Integrable (fun θ : Θ₁ ↦ g (q θ)) Λ₁ :=
    Integrable.of_mem_Icc (-|g t₀|) |g t₀| hcont_gq.measurable.aemeasurable
      (Filter.Eventually.of_forall fun θ ↦ abs_le.mp (ht₀ (hq_mem θ.1)))
  have hsub_int : Integrable (fun θ : Θ₁ ↦ g (q θ) - g (p θ)) Λ₁ := hq_int.sub hp_int
  have hpt : ∀ θ : Θ₁, ‖g (q θ) - g (p θ)‖ ≤ ε / 2 := fun θ ↦ by
    have hd_val : dist (q θ) (p θ) < δ := by
      rw [Real.dist_eq]
      rw [dist_eq_norm] at hdist
      exact (ContinuousMap.norm_coe_le_norm (q - p) θ.1).trans_lt hdist
    exact (hδ (q θ) (hq_mem θ.1) (p θ) (hp_mem θ.1) hd_val).le
  rw [Real.dist_eq, ← integral_sub hq_int hp_int]
  have hnorm : ‖∫ θ : Θ₁, (g (q θ) - g (p θ)) ∂Λ₁‖ ≤ ε / 2 := by
    calc ‖∫ θ : Θ₁, (g (q θ) - g (p θ)) ∂Λ₁‖
      _ ≤ ∫ θ : Θ₁, ‖g (q θ) - g (p θ)‖ ∂Λ₁ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Θ₁, (ε / 2) ∂Λ₁ := integral_mono hsub_int.norm (integrable_const _) hpt
      _ = ε / 2 := by simp [integral_const, probReal_univ]
  rw [Real.norm_eq_abs] at hnorm
  linarith

private lemma integrable_utility_comp {Θ Y : Type*}
    [TopologicalSpace Θ] [SequentialSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    (hcont : HasTVContinuousMutuallyAbsCont μ f) {Θ₁ : Set Θ}
    {g : ℝ → ℝ} (Λ₁ : Measure Θ₁) [IsFiniteMeasure Λ₁]
    (hg : IsRegularUtility g) {δ : Y → ℝ} (hδ : IsRandomizedTest δ) :
    Integrable (fun θ : Θ₁ ↦ g (powerFun μ f δ θ)) Λ₁ := by
  have hp_cont : Continuous (powerFun μ f δ) := hf.continuous_powerFun hcont hδ
  have hcomp_cont : Continuous (fun θ : Θ₁ ↦ g (powerFun μ f δ θ)) :=
    hg.continuousOn.comp_continuous (hp_cont.comp continuous_subtype_val)
      (fun θ ↦ hf.powerFun_mem_Icc hδ θ.1)
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    hg.continuousOn.abs
  refine Integrable.of_mem_Icc (-|g t₀|) |g t₀| hcomp_cont.measurable.aemeasurable ?_
  exact Filter.Eventually.of_forall fun θ ↦ abs_le.mp (ht₀ (hf.powerFun_mem_Icc hδ θ.1))

/-- Existence of an optimal randomized decision rule for composite hypothesis testing under
supremum false-alarm control. -/
theorem compositeSup_exists_optimal {Θ Y : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ] {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    (Θ₀ Θ₁ : Set Θ) {g : ℝ → ℝ} (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hg : IsRegularUtility g) :
    ∃ δStar : Y → ℝ, IsOptimalCompositeSup μ f Θ₀ Θ₁ g Λ₁ α δStar := by
  let F : Set C(Θ, ℝ) := powerSetContinuous μ f ∩ {p : C(Θ, ℝ) | ∀ θ ∈ Θ₀, p θ ≤ α}
  have hF_closed : IsClosed F := by
    refine (hf.isClosed_powerSetContinuous hcont).inter ?_
    have h_eq : {p : C(Θ, ℝ) | ∀ θ ∈ Θ₀, p θ ≤ α} =
        ⋂ θ ∈ Θ₀, {p : C(Θ, ℝ) | p θ ≤ α} := by ext p; simp
    rw [h_eq]
    exact isClosed_biInter fun θ _ ↦ isClosed_le (ContinuousMap.evalCLM ℝ θ).continuous
      continuous_const
  have hF_compact : IsCompact F :=
    (hf.isCompact_powerSetContinuous hcont).of_isClosed_subset hF_closed inter_subset_left
  have hF_ne : F.Nonempty := by
    refine ⟨0, mem_powerSetContinuous_iff.mpr ⟨alwaysAcceptRule,
      isRandomizedTest_alwaysAcceptRule, by ext θ; simp⟩, fun θ _ ↦ ?_⟩
    simp [hα.1.le]
  have hJ_cont : ContinuousOn (fun p : C(Θ, ℝ) ↦ ∫ θ : Θ₁, g (p θ) ∂Λ₁) F :=
    (continuousOn_compositeObj hf Λ₁ hg).mono inter_subset_left
  obtain ⟨pStar, hpStar_mem, hpStar_max⟩ := hF_compact.exists_isMaxOn hF_ne hJ_cont
  obtain ⟨δStar, hδStar, hpStar_eq⟩ := mem_powerSetContinuous_iff.mp hpStar_mem.1
  refine ⟨δStar, ?_⟩
  rw [isOptimalCompositeSup_iff]
  refine ⟨hδStar, fun θ hθ ↦ ?_, fun δ hδ hδ_feas ↦ ?_⟩
  · exact (congrFun hpStar_eq θ) ▸ hpStar_mem.2 θ hθ
  · let q : C(Θ, ℝ) := ⟨powerFun μ f δ, hf.continuous_powerFun hcont hδ⟩
    have hq_mem : q ∈ F :=
      ⟨mem_powerSetContinuous_iff.mpr ⟨δ, hδ, rfl⟩, fun θ hθ ↦ hδ_feas θ hθ⟩
    have hmax := hpStar_max hq_mem
    have heq_p : (fun θ : Θ₁ ↦ g (pStar θ)) = fun θ : Θ₁ ↦ g (powerFun μ f δStar θ) := by
      ext θ; rw [congrFun hpStar_eq θ.1]
    simpa [q, heq_p] using hmax

/-- Every optimal rule for the composite supremum false-alarm problem saturates the level
`sSup (powerFun μ f δStar '' Θ₀) = α` and keeps all power values bounded away from `{0, 1}`. -/
theorem compositeSup_sSup_eq_alpha_of_optimal {Θ Y : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    {Θ₀ Θ₁ : Set Θ} (hΘ₀_ne : Θ₀.Nonempty)
    {g : ℝ → ℝ} (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hg : IsRegularUtility g) (hg_pos : HasPosDerivOnOpenUnit g)
    {δStar : Y → ℝ} (hopt : IsOptimalCompositeSup μ f Θ₀ Θ₁ g Λ₁ α δStar) :
    sSup (powerFun μ f δStar '' Θ₀) = α ∧
      (∀ θ : Θ, powerFun μ f δStar θ ∈ Ioo (0 : ℝ) 1) ∧
      0 < sInf (range (powerFun μ f δStar)) ∧
      sInf (range (powerFun μ f δStar)) ≤ sSup (range (powerFun μ f δStar)) ∧
      sSup (range (powerFun μ f δStar)) < 1 := by
  obtain ⟨hδStar, hδStar_feas, hδStar_opt⟩ := isOptimalCompositeSup_iff.mp hopt
  have hg_mono : StrictMonoOn g (Icc 0 1) := hg.strictMonoOn_of_hasPosDeriv hg_pos
  have hconst_feas : ∀ θ ∈ Θ₀, powerFun μ f (constDecisionRule α) θ ≤ α := fun θ _ ↦ by
    rw [hf.powerFun_constDecisionRule]
  have hconst_le := hδStar_opt (constDecisionRule α)
    (isRandomizedTest_constDecisionRule (Ioo_subset_Icc_self hα)) hconst_feas
  simp_rw [hf.powerFun_constDecisionRule, integral_const, probReal_univ, smul_eq_mul,
    one_mul] at hconst_le
  have hg0_lt : g 0 < ∫ θ : Θ₁, g (powerFun μ f δStar θ) ∂Λ₁ :=
    (hg_mono (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hα) hα.1).trans_le hconst_le
  have h_not_zero : ∀ θ : Θ, powerFun μ f δStar θ ≠ 0 := by
    intro θ h0
    have hall0 := eq_zero_of_exists_eq_zero hf hcont
      (mem_powerSet_iff.mpr ⟨δStar, hδStar, rfl⟩) h0
    have hint0 : ∫ η : Θ₁, g (powerFun μ f δStar η) ∂Λ₁ = g 0 := by
      simp_rw [hall0, integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  have h_not_one : ∀ θ : Θ, powerFun μ f δStar θ ≠ 1 := by
    intro θ h1
    have hall1 := eq_one_of_exists_eq_one hf hcont
      (mem_powerSet_iff.mpr ⟨δStar, hδStar, rfl⟩) h1
    have ⟨θ₀, hθ₀⟩ := hΘ₀_ne
    have hle := hδStar_feas θ₀ hθ₀
    rw [hall1 θ₀] at hle
    linarith [hα.2]
  have hIoo : ∀ θ : Θ, powerFun μ f δStar θ ∈ Ioo (0 : ℝ) 1 := fun θ ↦
    ⟨lt_of_le_of_ne (hf.powerFun_nonneg hδStar θ) (h_not_zero θ).symm,
      lt_of_le_of_ne (hf.powerFun_le_one hδStar θ) (h_not_one θ)⟩
  have ⟨θ₀, hθ₀⟩ := hΘ₀_ne
  obtain ⟨_, hm₀, hle, hM₀⟩ := sInf_pos_and_sSup_lt_one_of_mem_Ioo hf hcont
    (mem_powerSet_iff.mpr ⟨δStar, hδStar, rfl⟩) (hIoo θ₀)
  have hc_le : sSup (powerFun μ f δStar '' Θ₀) ≤ α :=
    (hf.csSup_powerFun_image_le_iff hδStar hΘ₀_ne α).mpr hδStar_feas
  refine ⟨le_antisymm hc_le ?_, hIoo, hm₀, hle, hM₀⟩
  by_contra hlt
  push Not at hlt
  set cStar : ℝ := sSup (powerFun μ f δStar '' Θ₀)
  have hc_lt_one : cStar < 1 := hlt.trans hα.2
  set t : ℝ := (α - cStar) / (1 - cStar)
  have ht_pos : 0 < t := div_pos (sub_pos.mpr hlt) (sub_pos.mpr hc_lt_one)
  have ht_lt : t < 1 := (div_lt_one (sub_pos.mpr hc_lt_one)).mpr (by linarith [hα.2])
  let δTilde : Y → ℝ := fun y ↦ (1 - t) * δStar y + t * alwaysRejectRule y
  have hδTilde : IsRandomizedTest δTilde := by
    have h := isRandomizedTest_affine_comb ⟨sub_nonneg.mpr ht_lt.le, sub_le_self 1 ht_pos.le⟩
      hδStar isRandomizedTest_alwaysRejectRule
    simp only [sub_sub_cancel] at h
    exact h
  have hp_tilde : ∀ θ : Θ, powerFun μ f δTilde θ =
      (1 - t) * powerFun μ f δStar θ + t := fun θ ↦ by
    have h1 := hf.powerFun_affine_comb (1 - t) hδStar isRandomizedTest_alwaysRejectRule θ
    simp only [sub_sub_cancel, hf.powerFun_alwaysRejectRule, mul_one] at h1
    simpa [δTilde] using h1
  have hfeas : ∀ θ ∈ Θ₀, powerFun μ f δTilde θ ≤ α := by
    intro θ hθ
    rw [hp_tilde θ]
    have hbdd : BddAbove (powerFun μ f δStar '' Θ₀) :=
      ⟨1, by rintro _ ⟨η, _, rfl⟩; exact hf.powerFun_le_one hδStar η⟩
    have hp_le : powerFun μ f δStar θ ≤ cStar := le_csSup hbdd (mem_image_of_mem _ hθ)
    calc (1 - t) * powerFun μ f δStar θ + t
      _ ≤ (1 - t) * cStar + t :=
          add_le_add (mul_le_mul_of_nonneg_left hp_le (sub_nonneg.mpr ht_lt.le)) le_rfl
      _ = α := by dsimp [t]; field_simp [(sub_pos.mpr hc_lt_one).ne']; ring
  have h_strict_pt : ∀ θ : Θ₁,
      g (powerFun μ f δStar θ) < g (powerFun μ f δTilde θ) := fun θ ↦ by
    have hlt_p : powerFun μ f δStar θ.1 < powerFun μ f δTilde θ.1 := by
      rw [hp_tilde θ.1]
      linarith [mul_pos ht_pos (sub_pos.mpr (hIoo θ.1).2)]
    exact hg_mono (hf.powerFun_mem_Icc hδStar θ.1) (hf.powerFun_mem_Icc hδTilde θ.1) hlt_p
  have hi_star := integrable_utility_comp hf hcont Λ₁ hg hδStar
  have hi_tilde := integrable_utility_comp hf hcont Λ₁ hg hδTilde
  have hdiff_pos : 0 < ∫ θ : Θ₁, (g (powerFun μ f δTilde θ) - g (powerFun μ f δStar θ)) ∂Λ₁ := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun θ ↦ sub_nonneg.mpr (h_strict_pt θ).le)
      (hi_tilde.sub hi_star)]
    have hsupp : Function.support
        (fun θ : Θ₁ ↦ g (powerFun μ f δTilde θ) - g (powerFun μ f δStar θ)) = univ := by
      ext θ; simp only [Function.mem_support, mem_univ, iff_true]
      exact (sub_pos.mpr (h_strict_pt θ)).ne'
    rw [hsupp, measure_univ]
    exact zero_lt_one
  rw [integral_sub hi_tilde hi_star] at hdiff_pos
  linarith [hδStar_opt δTilde hδTilde hfeas]

private lemma max_abs_deriv_on_Icc {g : ℝ → ℝ} (hg : IsRegularUtility g)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 < a) (hb : b < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, |deriv g t| ≤ K := by
  have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦ ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩
    ((hg.continuousOn_deriv.mono hsub).abs)
  exact ⟨|deriv g t₀|, abs_nonneg _, fun t ht ↦ ht₀ ht⟩

private lemma prod_integrable_weightedAltDensity {Θ Y : Type*}
    [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ] {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    {Θ₁ : Set Θ} {g : ℝ → ℝ} (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁]
    (hg : IsRegularUtility g) {δStar : Y → ℝ} (hδStar : IsRandomizedTest δStar)
    (hm₀ : 0 < sInf (range (powerFun μ f δStar)))
    (hmM : sInf (range (powerFun μ f δStar)) ≤ sSup (range (powerFun μ f δStar)))
    (hM₀ : sSup (range (powerFun μ f δStar)) < 1) :
    Integrable (fun q : Θ₁ × Y ↦ deriv g (powerFun μ f δStar q.1) * f q.1 q.2) (Λ₁.prod μ) := by
  have hm_prod : AEStronglyMeasurable
      (fun q : Θ₁ × Y ↦ deriv g (powerFun μ f δStar q.1) * f q.1 q.2) (Λ₁.prod μ) := by
    have hp_meas : Measurable (fun θ : Θ₁ ↦ powerFun μ f δStar θ.1) :=
      (hf.continuous_powerFun hcont hδStar).measurable.comp measurable_subtype_coe
    exact (((measurable_deriv g).comp (hp_meas.comp measurable_fst)).mul
      (hf.measurable_uncurry.comp
        (measurable_subtype_coe.prodMap measurable_id))).aestronglyMeasurable
  obtain ⟨K, _, hK⟩ := max_abs_deriv_on_Icc hg hmM hm₀ hM₀
  have hbdd_b : BddBelow (range (powerFun μ f δStar)) :=
    ⟨0, by rintro _ ⟨θ, rfl⟩; exact hf.powerFun_nonneg hδStar θ⟩
  have hbdd_a : BddAbove (range (powerFun μ f δStar)) :=
    ⟨1, by rintro _ ⟨θ, rfl⟩; exact hf.powerFun_le_one hδStar θ⟩
  rw [integrable_prod_iff hm_prod]
  refine ⟨Filter.Eventually.of_forall fun θ ↦ by
    dsimp only; exact (hf.integrable θ.1).const_mul _, ?_⟩
  refine (integrable_const K).mono' hm_prod.norm.integral_prod_right'
    (Filter.Eventually.of_forall fun θ ↦ ?_)
  have hp_mem : powerFun μ f δStar θ.1 ∈
      Icc (sInf (range (powerFun μ f δStar))) (sSup (range (powerFun μ f δStar))) :=
    ⟨csInf_le hbdd_b (mem_range_self _), le_csSup hbdd_a (mem_range_self _)⟩
  have hint_abs : ∫ y, ‖deriv g (powerFun μ f δStar θ.1) * f θ.1 y‖ ∂μ =
      |deriv g (powerFun μ f δStar θ.1)| := by
    have heq : (fun y ↦ ‖deriv g (powerFun μ f δStar θ.1) * f θ.1 y‖) =
        fun y ↦ |deriv g (powerFun μ f δStar θ.1)| * f θ.1 y := by
      ext y; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg θ.1 y)]
    rw [heq, integral_const_mul, hf.integral_eq_one θ.1, mul_one]
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hint_abs]
  exact hK _ hp_mem

private lemma fubini_weightedAltDensity {Θ Y : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ] {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    {Θ₁ : Set Θ} {g : ℝ → ℝ} (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁]
    (hg : IsRegularUtility g) {δStar : Y → ℝ} (hδStar : IsRandomizedTest δStar)
    (hm₀ : 0 < sInf (range (powerFun μ f δStar)))
    (hmM : sInf (range (powerFun μ f δStar)) ≤ sSup (range (powerFun μ f δStar)))
    (hM₀ : sSup (range (powerFun μ f δStar)) < 1)
    {δ : Y → ℝ} (hδ : IsRandomizedTest δ) :
    Integrable (fun y ↦ δ y * weightedAltDensity μ f Θ₁ g Λ₁ δStar y) μ ∧
      ∫ y, δ y * weightedAltDensity μ f Θ₁ g Λ₁ δStar y ∂μ =
        ∫ θ : Θ₁, deriv g (powerFun μ f δStar θ) * powerFun μ f δ θ ∂Λ₁ := by
  have hint_prod := prod_integrable_weightedAltDensity hf hcont Λ₁ hg hδStar hm₀ hmM hM₀
  have hH_int : Integrable (weightedAltDensity μ f Θ₁ g Λ₁ δStar) μ := by
    simpa only [weightedAltDensity_def] using hint_prod.integral_prod_right
  have hmul_int : Integrable (fun y ↦ δ y * weightedAltDensity μ f Θ₁ g Λ₁ δStar y) μ :=
    hH_int.bdd_mul hδ.measurable.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (hδ.nonneg y)]; exact hδ.le_one y)
  have hprod_mul : Integrable
      (fun q : Θ₁ × Y ↦ δ q.2 * (deriv g (powerFun μ f δStar q.1) * f q.1 q.2)) (Λ₁.prod μ) :=
    hint_prod.bdd_mul (hδ.measurable.comp measurable_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ by
        rw [Real.norm_of_nonneg (hδ.nonneg q.2)]; exact hδ.le_one q.2)
  refine ⟨hmul_int, ?_⟩
  calc ∫ y, δ y * weightedAltDensity μ f Θ₁ g Λ₁ δStar y ∂μ
    _ = ∫ y, ∫ θ : Θ₁, δ y * (deriv g (powerFun μ f δStar θ) * f θ y) ∂Λ₁ ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only; rw [weightedAltDensity_apply, ← integral_const_mul]
    _ = ∫ θ : Θ₁, ∫ y, δ y * (deriv g (powerFun μ f δStar θ) * f θ y) ∂μ ∂Λ₁ :=
        (integral_integral_swap hprod_mul).symm
    _ = ∫ θ : Θ₁, deriv g (powerFun μ f δStar θ) * powerFun μ f δ θ ∂Λ₁ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
        dsimp only
        have heq : (fun y ↦ δ y * (deriv g (powerFun μ f δStar θ) * f θ y)) =
            fun y ↦ deriv g (powerFun μ f δStar θ) * (δ y * f θ y) := by ext y; ring
        rw [heq, integral_const_mul, ← powerFun_apply]

private lemma compositeSup_linearized_optimal {Θ Y : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ] {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    {Θ₀ Θ₁ : Set Θ} {g : ℝ → ℝ} (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hg : IsRegularUtility g)
    {δStar : Y → ℝ} (hopt : IsOptimalCompositeSup μ f Θ₀ Θ₁ g Λ₁ α δStar)
    (hm₀ : 0 < sInf (range (powerFun μ f δStar)))
    (hmM : sInf (range (powerFun μ f δStar)) ≤ sSup (range (powerFun μ f δStar)))
    (hM₀ : sSup (range (powerFun μ f δStar)) < 1)
    (hIoo : ∀ θ : Θ, powerFun μ f δStar θ ∈ Ioo (0 : ℝ) 1)
    {δ : Y → ℝ} (hδ : IsRandomizedTest δ) (hfeas : ∀ θ ∈ Θ₀, powerFun μ f δ θ ≤ α) :
    ∫ y, δ y * weightedAltDensity μ f Θ₁ g Λ₁ δStar y ∂μ ≤
      ∫ y, δStar y * weightedAltDensity μ f Θ₁ g Λ₁ δStar y ∂μ := by
  obtain ⟨hδStar, hδStar_feas, hδStar_opt⟩ := isOptimalCompositeSup_iff.mp hopt
  set m₀ : ℝ := sInf (range (powerFun μ f δStar))
  set M₀ : ℝ := sSup (range (powerFun μ f δStar))
  set η : ℝ := min m₀ (1 - M₀) / 2
  have hη_pos : 0 < η := half_pos (lt_min hm₀ (sub_pos.mpr hM₀))
  have hη_le_half : η ≤ 1 / 2 := by
    have hmin_le : min m₀ (1 - M₀) ≤ 1 := by
      linarith [min_le_left m₀ (1 - M₀), min_le_right m₀ (1 - M₀), hmM]
    dsimp [η]; linarith
  have hbdd_b : BddBelow (range (powerFun μ f δStar)) :=
    ⟨0, by rintro _ ⟨θ, rfl⟩; exact hf.powerFun_nonneg hδStar θ⟩
  have hbdd_a : BddAbove (range (powerFun μ f δStar)) :=
    ⟨1, by rintro _ ⟨θ, rfl⟩; exact hf.powerFun_le_one hδStar θ⟩
  let u : ℝ → Θ₁ → ℝ := fun ε θ ↦ (1 - ε) * powerFun μ f δStar θ + ε * powerFun μ f δ θ
  have hu_mem : ∀ ε ∈ Metric.ball (0 : ℝ) η, ∀ θ : Θ₁,
      u ε θ ∈ Icc (m₀ / 2) ((M₀ + 1) / 2) := by
    intro ε hε θ
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hε
    have hp_lo : m₀ ≤ powerFun μ f δStar θ := csInf_le hbdd_b (mem_range_self _)
    have hp_hi : powerFun μ f δStar θ ≤ M₀ := le_csSup hbdd_a (mem_range_self _)
    have hq_mem := hf.powerFun_mem_Icc hδ θ.1
    have hdiff_le : |powerFun μ f δ θ - powerFun μ f δStar θ| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hq_mem.1, hq_mem.2, (hIoo θ.1).1, (hIoo θ.1).2]
    have hprod_abs : |ε * (powerFun μ f δ θ - powerFun μ f δStar θ)| ≤ η := by
      rw [abs_mul]
      simpa using mul_le_mul (abs_lt.mpr hε).le hdiff_le (abs_nonneg _) hη_pos.le
    have hη_m₀ : η ≤ m₀ / 2 := by dsimp [η]; linarith [min_le_left m₀ (1 - M₀)]
    have hη_M₀ : η ≤ (1 - M₀) / 2 := by dsimp [η]; linarith [min_le_right m₀ (1 - M₀)]
    have hu_eq : u ε θ =
        powerFun μ f δStar θ + ε * (powerFun μ f δ θ - powerFun μ f δStar θ) := by
      dsimp [u]; ring
    rw [hu_eq]
    exact ⟨by linarith [(abs_le.mp hprod_abs).1], by linarith [(abs_le.mp hprod_abs).2]⟩
  have hsub_Ioo : Icc (m₀ / 2) ((M₀ + 1) / 2) ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨K, hK_nn, hK⟩ := max_abs_deriv_on_Icc hg (by linarith : m₀ / 2 ≤ (M₀ + 1) / 2)
    (half_pos hm₀) (by linarith)
  let F : ℝ → Θ₁ → ℝ := fun ε θ ↦ g (u ε θ)
  let F' : ℝ → Θ₁ → ℝ := fun ε θ ↦
    deriv g (u ε θ) * (powerFun μ f δ θ - powerFun μ f δStar θ)
  have hp_cont : Continuous (powerFun μ f δStar) := hf.continuous_powerFun hcont hδStar
  have hq_cont : Continuous (powerFun μ f δ) := hf.continuous_powerFun hcont hδ
  have hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable (F ε) Λ₁ := by
    filter_upwards [Metric.ball_mem_nhds 0 hη_pos] with ε hε
    have hu_cont : Continuous (fun θ : Θ₁ ↦ u ε θ) :=
      ((continuous_const.mul (hp_cont.comp continuous_subtype_val)).add
        (continuous_const.mul (hq_cont.comp continuous_subtype_val)))
    exact (hg.continuousOn.comp_continuous hu_cont
      (fun θ ↦ Ioo_subset_Icc_self (hsub_Ioo (hu_mem ε hε θ)))).measurable.aestronglyMeasurable
  have hF_int : Integrable (F 0) Λ₁ := by
    have heq : F 0 = fun θ : Θ₁ ↦ g (powerFun μ f δStar θ) := by ext θ; simp [F, u]
    exact heq ▸ integrable_utility_comp hf hcont Λ₁ hg hδStar
  have hF'_meas : AEStronglyMeasurable (F' 0) Λ₁ := by
    have hm1 : Measurable (fun θ : Θ₁ ↦ deriv g (u 0 θ)) := by
      have hu0' : (fun θ : Θ₁ ↦ deriv g (u 0 θ)) =
          fun θ : Θ₁ ↦ deriv g (powerFun μ f δStar θ) := by
        ext θ; simp [u]
      rw [hu0']
      exact (measurable_deriv g).comp (hp_cont.measurable.comp measurable_subtype_coe)
    have hm2 : Measurable (fun θ : Θ₁ ↦ powerFun μ f δ θ - powerFun μ f δStar θ) :=
      (hq_cont.measurable.comp measurable_subtype_coe).sub
        (hp_cont.measurable.comp measurable_subtype_coe)
    exact (hm1.mul hm2).aestronglyMeasurable
  have hF'_bound : ∀ᵐ θ ∂Λ₁, ∀ ε ∈ Metric.ball (0 : ℝ) η, ‖F' ε θ‖ ≤ K := by
    refine Filter.Eventually.of_forall fun θ ε hε ↦ ?_
    have hq_mem := hf.powerFun_mem_Icc hδ θ.1
    have h2 : |powerFun μ f δ θ - powerFun μ f δStar θ| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hq_mem.1, hq_mem.2, (hIoo θ.1).1, (hIoo θ.1).2]
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hK _ (hu_mem ε hε θ)) h2 (abs_nonneg _) hK_nn).trans_eq (mul_one _)
  have hF'_deriv : ∀ᵐ θ ∂Λ₁, ∀ ε ∈ Metric.ball (0 : ℝ) η,
      HasDerivAt (fun t ↦ F t θ) (F' ε θ) ε := by
    refine Filter.Eventually.of_forall fun θ ε hε ↦ ?_
    have hu_deriv : HasDerivAt (fun t : ℝ ↦ u t θ)
        (powerFun μ f δ θ - powerFun μ f δStar θ) ε := by
      have heq : (fun t : ℝ ↦ u t θ) =
          fun t ↦ powerFun μ f δStar θ + t * (powerFun μ f δ θ - powerFun μ f δStar θ) := by
        ext t; dsimp [u]; ring
      rw [heq]
      simpa using ((hasDerivAt_id ε).mul_const
        (powerFun μ f δ θ - powerFun μ f δStar θ)).const_add (powerFun μ f δStar θ)
    exact (hg.hasDerivAt (hsub_Ioo (hu_mem ε hε θ))).comp ε hu_deriv
  have hJ_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 hη_pos) hF_meas hF_int hF'_meas hF'_bound
    (integrable_const K) hF'_deriv).2
  have hJ_nonpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ((∫ θ : Θ₁, F ε θ ∂Λ₁) - (∫ θ : Θ₁, F 0 θ ∂Λ₁)) / ε ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hη_pos] with ε hε
    have hε_Icc : ε ∈ Icc (0 : ℝ) 1 := ⟨hε.1.le, (hε.2.le.trans hη_le_half).trans (by norm_num)⟩
    let δε : Y → ℝ := fun y ↦ (1 - ε) * δStar y + ε * δ y
    have hδε : IsRandomizedTest δε := by
      have h := isRandomizedTest_affine_comb ⟨sub_nonneg.mpr hε_Icc.2, sub_le_self 1 hε_Icc.1⟩
        hδStar hδ
      simp only [sub_sub_cancel] at h
      exact h
    have hδε_feas : ∀ θ ∈ Θ₀, powerFun μ f δε θ ≤ α := by
      intro θ hθ
      have haff := hf.powerFun_affine_comb (1 - ε) hδStar hδ θ
      simp only [sub_sub_cancel] at haff
      have h1e : 0 ≤ 1 - ε := sub_nonneg.mpr hε_Icc.2
      calc powerFun μ f δε θ
        _ = (1 - ε) * powerFun μ f δStar θ + ε * powerFun μ f δ θ := haff
        _ ≤ (1 - ε) * α + ε * α := add_le_add
            (mul_le_mul_of_nonneg_left (hδStar_feas θ hθ) h1e)
            (mul_le_mul_of_nonneg_left (hfeas θ hθ) hε_Icc.1)
        _ = α := by ring
    have h_opt_ε := hδStar_opt δε hδε hδε_feas
    have hFε_eq : (fun θ : Θ₁ ↦ g (powerFun μ f δε θ)) = fun θ : Θ₁ ↦ F ε θ := by
      ext θ
      have haff := hf.powerFun_affine_comb (1 - ε) hδStar hδ θ.1
      simp only [sub_sub_cancel] at haff
      dsimp only [F, u, δε]
      rw [haff]
    have hF0_eq : (fun θ : Θ₁ ↦ g (powerFun μ f δStar θ)) = fun θ : Θ₁ ↦ F 0 θ := by
      ext θ; simp [F, u]
    rw [hFε_eq, hF0_eq] at h_opt_ε
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h_opt_ε) hε.1.le
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp (hJ_deriv.hasDerivWithinAt (s := Ioi 0))
  have hset : Ioi (0 : ℝ) \ {0} = Ioi (0 : ℝ) := by ext x; simp
  rw [hset] at hslope
  have hslope' : Tendsto
      (fun ε : ℝ ↦ ((∫ θ : Θ₁, F ε θ ∂Λ₁) - (∫ θ : Θ₁, F 0 θ ∂Λ₁)) / ε)
      (𝓝[>] 0) (𝓝 (∫ θ : Θ₁, F' 0 θ ∂Λ₁)) := by
    convert hslope using 1; ext ε; simp [slope_def_field]
  have hderiv_le : ∫ θ : Θ₁, F' 0 θ ∂Λ₁ ≤ 0 := le_of_tendsto hslope' hJ_nonpos
  have hint_prod : ∀ {δ' : Y → ℝ} (hδ' : IsRandomizedTest δ'),
      Integrable (fun θ : Θ₁ ↦ deriv g (powerFun μ f δStar θ) * powerFun μ f δ' θ) Λ₁ := by
    intro δ' hδ'
    have hm1 : Measurable (fun θ : Θ₁ ↦ deriv g (powerFun μ f δStar θ.1)) :=
      (measurable_deriv g).comp (hp_cont.measurable.comp measurable_subtype_coe)
    have hm2 : Measurable (fun θ : Θ₁ ↦ powerFun μ f δ' θ.1) :=
      (hf.continuous_powerFun hcont hδ').measurable.comp measurable_subtype_coe
    refine Integrable.of_mem_Icc (-K) K (hm1.mul hm2).aemeasurable
      (Filter.Eventually.of_forall fun θ ↦ abs_le.mp ?_)
    have hmem : powerFun μ f δStar θ.1 ∈ Icc (m₀ / 2) ((M₀ + 1) / 2) := by
      simpa [u] using hu_mem 0 (Metric.mem_ball_self hη_pos) θ
    have hbd := hf.powerFun_mem_Icc hδ' θ.1
    rw [abs_mul, abs_of_nonneg hbd.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hbd.2).trans (hK _ hmem)
  have hF'0_eq : (fun θ : Θ₁ ↦ F' 0 θ) = fun θ : Θ₁ ↦
      deriv g (powerFun μ f δStar θ) * powerFun μ f δ θ -
        deriv g (powerFun μ f δStar θ) * powerFun μ f δStar θ := by
    ext θ; simp [F', u]; ring
  rw [hF'0_eq, integral_sub (hint_prod hδ) (hint_prod hδStar)] at hderiv_le
  have hfub1 := (fubini_weightedAltDensity hf hcont Λ₁ hg hδStar hm₀ hmM hM₀ hδ).2
  have hfub2 := (fubini_weightedAltDensity hf hcont Λ₁ hg hδStar hm₀ hmM hM₀ hδStar).2
  linarith

private lemma integrable_powerFun_null {Θ Y : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ]
    [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ] {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) (Θ₀ : Set Θ) (Λ₀ : Measure Θ₀) [IsFiniteMeasure Λ₀]
    {δ : Y → ℝ} (hδ : IsRandomizedTest δ) :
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

private lemma compositeSup_hahn_banach_least_favorable {Θ Y : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ] {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    {Θ₀ Θ₁ : Set Θ} (hΘ₀_closed : IsClosed Θ₀) (hΘ₀_ne : Θ₀.Nonempty)
    {g : ℝ → ℝ} (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hg : IsRegularUtility g) (hg_pos : HasPosDerivOnOpenUnit g)
    {δStar : Y → ℝ} (hopt : IsOptimalCompositeSup μ f Θ₀ Θ₁ g Λ₁ α δStar)
    (hm₀ : 0 < sInf (range (powerFun μ f δStar)))
    (hmM : sInf (range (powerFun μ f δStar)) ≤ sSup (range (powerFun μ f δStar)))
    (hM₀ : sSup (range (powerFun μ f δStar)) < 1)
    (hIoo : ∀ θ : Θ, powerFun μ f δStar θ ∈ Ioo (0 : ℝ) 1) :
    ∃ (Λ₀ : Measure Θ₀) (κ : ℝ),
      IsProbabilityMeasure Λ₀ ∧ 0 ≤ κ ∧
      (∫ θ : Θ₀, (α - powerFun μ f δStar θ) ∂Λ₀ = 0) ∧
      ∀ δ : Y → ℝ, IsRandomizedTest δ →
        ∫ y, δ y * (weightedAltDensity μ f Θ₁ g Λ₁ δStar y -
            κ * integratedNullDensity f Θ₀ Λ₀ y) ∂μ ≤
          ∫ y, δStar y * (weightedAltDensity μ f Θ₁ g Λ₁ δStar y -
            κ * integratedNullDensity f Θ₀ Λ₀ y) ∂μ := by
  obtain ⟨hδStar, hδStar_feas, _⟩ := isOptimalCompositeSup_iff.mp hopt
  have : CompactSpace Θ₀ := isCompact_iff_compactSpace.mp hΘ₀_closed.isCompact
  have : Nonempty Θ₀ := hΘ₀_ne.to_subtype
  set H : Y → ℝ := weightedAltDensity μ f Θ₁ g Λ₁ δStar
  have hH_fub : ∀ {δ : Y → ℝ} (hδ : IsRandomizedTest δ),
      Integrable (fun y ↦ δ y * H y) μ ∧
        ∫ y, δ y * H y ∂μ = ∫ θ : Θ₁, deriv g (powerFun μ f δStar θ) * powerFun μ f δ θ ∂Λ₁ :=
    fun {δ} hδ ↦ fubini_weightedAltDensity hf hcont Λ₁ hg hδStar hm₀ hmM hM₀ hδ
  let toPair : ∀ δ : Y → ℝ, IsRandomizedTest δ → C(Θ₀, ℝ) × ℝ := fun δ hδ ↦
    (⟨fun θ : Θ₀ ↦ α - powerFun μ f δ θ,
        continuous_const.sub ((hf.continuous_powerFun hcont hδ).comp continuous_subtype_val)⟩,
      (∫ y, δ y * H y ∂μ) - (∫ y, δStar y * H y ∂μ))
  let A : Set (C(Θ₀, ℝ) × ℝ) := {p | ∃ δ, ∃ hδ : IsRandomizedTest δ, p = toPair δ hδ}
  let B : Set (C(Θ₀, ℝ) × ℝ) := {p | (∀ θ : Θ₀, 0 < p.1 θ) ∧ 0 < p.2}
  have hA_conv : Convex ℝ A := by
    rintro _ ⟨δ₁, hδ₁, rfl⟩ _ ⟨δ₂, hδ₂, rfl⟩ a b ha hb hab
    have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
    let δ : Y → ℝ := fun y ↦ a * δ₁ y + (1 - a) * δ₂ y
    have hδ : IsRandomizedTest δ :=
      isRandomizedTest_affine_comb ⟨ha, hab ▸ le_add_of_nonneg_right hb⟩ hδ₁ hδ₂
    refine ⟨δ, hδ, Prod.ext ?_ ?_⟩
    · ext θ
      simp only [toPair, Prod.fst_add, Prod.smul_fst, ContinuousMap.add_apply,
        ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul]
      rw [hf.powerFun_affine_comb a hδ₁ hδ₂ θ.1, hb_eq]
      ring
    · simp only [toPair, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have heq : (fun y ↦ δ y * H y) = fun y ↦ a * (δ₁ y * H y) + b * (δ₂ y * H y) := by
        ext y; dsimp [δ]; rw [hb_eq]; ring
      rw [heq, integral_add ((hH_fub hδ₁).1.const_mul a) ((hH_fub hδ₂).1.const_mul b),
        integral_const_mul, integral_const_mul]
      calc a * ((∫ y, δ₁ y * H y ∂μ) - ∫ y, δStar y * H y ∂μ) +
            b * ((∫ y, δ₂ y * H y ∂μ) - ∫ y, δStar y * H y ∂μ)
        _ = a * (∫ y, δ₁ y * H y ∂μ) + b * (∫ y, δ₂ y * H y ∂μ) -
              (a + b) * ∫ y, δStar y * H y ∂μ := by ring
        _ = a * (∫ y, δ₁ y * H y ∂μ) + b * (∫ y, δ₂ y * H y ∂μ) -
              ∫ y, δStar y * H y ∂μ := by rw [hab, one_mul]
  have hB_conv : Convex ℝ B := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    refine ⟨fun θ ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_add] at hab; simpa [hab] using hp₂.1 θ
      · change 0 < a * p₁.1 θ + b * p₂.1 θ
        linarith [mul_pos ha_pos (hp₁.1 θ), mul_nonneg hb (hp₂.1 θ).le]
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_add] at hab; simpa [hab] using hp₂.2
      · change 0 < a * p₁.2 + b * p₂.2
        linarith [mul_pos ha_pos hp₁.2, mul_nonneg hb hp₂.2.le]
  have hB_open : IsOpen B := by
    have hB1 : IsOpen {q : C(Θ₀, ℝ) | ∀ θ : Θ₀, 0 < q θ} := by
      rw [Metric.isOpen_iff]
      intro q₀ hq₀
      obtain ⟨θmin, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
        q₀.continuous.continuousOn
      refine ⟨q₀ θmin, hq₀ θmin, fun q hdist θ ↦ ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hdist
      have hdiff := (ContinuousMap.norm_coe_le_norm (q - q₀) θ).trans_lt hdist
      rw [ContinuousMap.sub_apply, Real.norm_eq_abs, abs_lt] at hdiff
      have hθmin := hmin (mem_univ θ)
      dsimp at hθmin
      linarith [hdiff.1, hθmin]
    exact hB1.prod isOpen_Ioi
  have hBA_disj : Disjoint B A := by
    rw [Set.disjoint_left]
    rintro p hpB ⟨δ, hδ, rfl⟩
    have hfeas : ∀ θ ∈ Θ₀, powerFun μ f δ θ ≤ α := fun θ hθ ↦
      sub_nonneg.mp (hpB.1 ⟨θ, hθ⟩).le
    have hlin := compositeSup_linearized_optimal hf hcont Λ₁ hg hopt hm₀ hmM hM₀ hIoo hδ hfeas
    exact (not_le_of_gt (sub_pos.mp hpB.2 : ∫ y, δStar y * H y ∂μ < ∫ y, δ y * H y ∂μ)) hlin
  obtain ⟨Ψ, u, hΨ_lt, hu_le⟩ := geometric_hahn_banach_open hB_conv hB_open hA_conv hBA_disj
  let Φ : StrongDual ℝ (C(Θ₀, ℝ) × ℝ) := -Ψ
  let r : ℝ := -u
  have hΦ_A : ∀ a ∈ A, Φ a ≤ r := fun a ha ↦ neg_le_neg (hu_le a ha)
  have hΦ_B : ∀ b ∈ B, r < Φ b := fun b hb ↦ neg_lt_neg (hΨ_lt b hb)
  let φ : StrongDual ℝ C(Θ₀, ℝ) := Φ.comp (ContinuousLinearMap.inl ℝ C(Θ₀, ℝ) ℝ)
  let lam : ℝ := Φ (0, 1)
  have hΦ_split : ∀ (q : C(Θ₀, ℝ)) (t : ℝ), Φ (q, t) = φ q + lam * t := fun q t ↦ by
    have hdecomp : (q, t) = ContinuousLinearMap.inl ℝ C(Θ₀, ℝ) ℝ q + t • (0, (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, smul_eq_mul, mul_comm t]
    rfl
  have hr_nonpos : r ≤ 0 := by
    by_contra hr_pos
    push Not at hr_pos
    let ε : ℝ := r / (|φ 1 + lam| + 1)
    have hε_pos : 0 < ε := div_pos hr_pos (by positivity)
    have hlt := hΦ_B (ε • (1 : C(Θ₀, ℝ)), ε) ⟨fun _ ↦ by simp [hε_pos], hε_pos⟩
    rw [hΦ_split, map_smul, smul_eq_mul] at hlt
    have hle : ε * (φ 1 + lam) ≤ ε * |φ 1 + lam| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
    have hlt2 : ε * |φ 1 + lam| < r := by
      dsimp [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith
    linarith
  have hlam_nonneg : 0 ≤ lam := by
    by_contra hlam_neg
    push Not at hlam_neg
    let t : ℝ := (|φ 1| + |r| + 1) / (-lam)
    have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.mpr hlam_neg)
    have hlt := hΦ_B ((1 : C(Θ₀, ℝ)), t) ⟨fun _ ↦ by simp, ht_pos⟩
    rw [hΦ_split] at hlt
    have hprod : lam * t = -(|φ 1| + |r| + 1) := by dsimp [t]; field_simp [hlam_neg.ne]
    rw [hprod] at hlt
    linarith [le_abs_self (φ 1), neg_abs_le r]
  have hφ_nonneg : ∀ q : C(Θ₀, ℝ), 0 ≤ q → 0 ≤ φ q := by
    intro q hq
    by_contra hq_neg
    push Not at hq_neg
    let c : ℝ := (|φ 1| + |lam| + |r| + 1) / (-φ q)
    have hc_pos : 0 < c := div_pos (by positivity) (neg_pos.mpr hq_neg)
    have hlt := hΦ_B (c • q + 1, (1 : ℝ)) ⟨fun θ ↦ by
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
        smul_eq_mul]
      have hqθ : 0 ≤ q θ := hq θ
      linarith [mul_nonneg hc_pos.le hqθ], zero_lt_one⟩
    rw [hΦ_split, map_add, map_smul, smul_eq_mul, mul_one] at hlt
    have hprod : c * φ q = -(|φ 1| + |lam| + |r| + 1) := by dsimp [c]; field_simp [hq_neg.ne]
    rw [hprod] at hlt
    linarith [le_abs_self (φ 1), le_abs_self lam, neg_abs_le r]
  have hlam_pos : 0 < lam := by
    refine lt_of_le_of_ne hlam_nonneg ?_
    intro hlam0
    have hlam0' : lam = 0 := hlam0.symm
    let a₀ := toPair alwaysAcceptRule isRandomizedTest_alwaysAcceptRule
    have ha₀_le := hΦ_A a₀ ⟨alwaysAcceptRule, isRandomizedTest_alwaysAcceptRule, rfl⟩
    have ha₀_1 : a₀.1 = α • (1 : C(Θ₀, ℝ)) := by
      ext θ; simp [a₀, toPair]
    change Φ (a₀.1, a₀.2) ≤ r at ha₀_le
    rw [hΦ_split, ha₀_1, map_smul, smul_eq_mul, hlam0', zero_mul, add_zero] at ha₀_le
    have hφ1 : φ 1 = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right (ha₀_le.trans hr_nonpos) hα.1)
      (hφ_nonneg 1 (fun _ ↦ zero_le_one))
    have hφ0 : φ = 0 := by
      ext q
      rw [zero_apply]
      have h1 : 0 ≤ q + ‖q‖ • (1 : C(Θ₀, ℝ)) := fun θ ↦ by
        change 0 ≤ q θ + ‖q‖ * 1
        linarith [(abs_le.mp (ContinuousMap.norm_coe_le_norm q θ)).1]
      have h2 : 0 ≤ ‖q‖ • (1 : C(Θ₀, ℝ)) - q := fun θ ↦ by
        change 0 ≤ ‖q‖ * 1 - q θ
        linarith [(abs_le.mp (ContinuousMap.norm_coe_le_norm q θ)).2]
      have hle1 := hφ_nonneg _ h1
      have hle2 := hφ_nonneg _ h2
      simp only [map_add, map_sub, map_smul, smul_eq_mul, hφ1, mul_zero, add_zero, zero_sub]
        at hle1 hle2
      exact le_antisymm (by linarith) hle1
    have hle_a := hΦ_A a₀ ⟨alwaysAcceptRule, isRandomizedTest_alwaysAcceptRule, rfl⟩
    have hlt_b := hΦ_B ((1 : C(Θ₀, ℝ)), 1) ⟨fun _ ↦ zero_lt_one, zero_lt_one⟩
    change Φ (a₀.1, a₀.2) ≤ r at hle_a
    rw [hΦ_split, hφ0, hlam0'] at hle_a hlt_b
    simp only [zero_apply, zero_mul, add_zero] at hle_a hlt_b
    linarith
  let aStar := toPair δStar hδStar
  have haStar_nn : 0 ≤ aStar.1 := fun θ ↦ sub_nonneg.mpr (hδStar_feas θ.1 θ.2)
  have haStar_le : Φ aStar ≤ r := hΦ_A aStar ⟨δStar, hδStar, rfl⟩
  change Φ (aStar.1, aStar.2) ≤ r at haStar_le
  have ha2 : aStar.2 = 0 := sub_self _
  rw [hΦ_split, ha2, mul_zero, add_zero] at haStar_le
  have hφ_aStar_nn : 0 ≤ φ aStar.1 := hφ_nonneg aStar.1 haStar_nn
  have hr_eq : r = 0 := le_antisymm hr_nonpos (hφ_aStar_nn.trans haStar_le)
  have hφ_aStar : φ aStar.1 = 0 := le_antisymm (haStar_le.trans hr_nonpos) hφ_aStar_nn
  have hφ_ne : φ ≠ 0 := by
    intro hφ0
    let a₁ := toPair alwaysRejectRule isRandomizedTest_alwaysRejectRule
    have ha₁_le := hΦ_A a₁ ⟨alwaysRejectRule, isRandomizedTest_alwaysRejectRule, rfl⟩
    change Φ (a₁.1, a₁.2) ≤ r at ha₁_le
    rw [hΦ_split, hφ0, hr_eq] at ha₁_le
    simp only [zero_apply, zero_add] at ha₁_le
    have ha₁_2 := nonpos_of_mul_nonpos_right ha₁_le hlam_pos
    dsimp only [a₁, toPair] at ha₁_2
    rw [(hH_fub isRandomizedTest_alwaysRejectRule).2, (hH_fub hδStar).2] at ha₁_2
    have hcont_pStar : Continuous (powerFun μ f δStar) := hf.continuous_powerFun hcont hδStar
    obtain ⟨K, _, hK⟩ := max_abs_deriv_on_Icc hg hmM hm₀ hM₀
    have hbdd_b : BddBelow (range (powerFun μ f δStar)) :=
      ⟨0, by rintro _ ⟨θ, rfl⟩; exact hf.powerFun_nonneg hδStar θ⟩
    have hbdd_a : BddAbove (range (powerFun μ f δStar)) :=
      ⟨1, by rintro _ ⟨θ, rfl⟩; exact hf.powerFun_le_one hδStar θ⟩
    have hm1 : Integrable (fun θ : Θ₁ ↦ deriv g (powerFun μ f δStar θ) *
        powerFun μ f alwaysRejectRule θ) Λ₁ := by
      have heq : (fun θ : Θ₁ ↦ deriv g (powerFun μ f δStar θ) *
          powerFun μ f alwaysRejectRule θ) = fun θ : Θ₁ ↦ deriv g (powerFun μ f δStar θ) := by
        ext θ; rw [hf.powerFun_alwaysRejectRule, mul_one]
      rw [heq]
      have h_meas : Measurable (fun θ : Θ₁ ↦ deriv g (powerFun μ f δStar θ.1)) :=
        (measurable_deriv g).comp (hcont_pStar.measurable.comp measurable_subtype_coe)
      exact Integrable.of_mem_Icc (-K) K h_meas.aemeasurable (Filter.Eventually.of_forall fun θ ↦
        abs_le.mp (hK _ ⟨csInf_le hbdd_b (mem_range_self _), le_csSup hbdd_a (mem_range_self _)⟩))
    have hm2 : Integrable (fun θ : Θ₁ ↦ deriv g (powerFun μ f δStar θ) *
        powerFun μ f δStar θ) Λ₁ := by
      have h_meas : Measurable (fun θ : Θ₁ ↦
          deriv g (powerFun μ f δStar θ.1) * powerFun μ f δStar θ.1) :=
        ((measurable_deriv g).comp (hcont_pStar.measurable.comp measurable_subtype_coe)).mul
          (hcont_pStar.measurable.comp measurable_subtype_coe)
      refine Integrable.of_mem_Icc (-K) K h_meas.aemeasurable
        (Filter.Eventually.of_forall fun θ ↦ abs_le.mp ?_)
      have h_pos : 0 < deriv g (powerFun μ f δStar θ.1) :=
        (hasPosDerivOnOpenUnit_iff.mp hg_pos) _ (hIoo θ.1)
      have hp_mem := hf.powerFun_mem_Icc hδStar θ.1
      rw [abs_mul, abs_of_pos h_pos, abs_of_nonneg hp_mem.1]
      exact (mul_le_of_le_one_right h_pos.le hp_mem.2).trans ((le_abs_self _).trans
        (hK _ ⟨csInf_le hbdd_b (mem_range_self _), le_csSup hbdd_a (mem_range_self _)⟩))
    have hdiff_le : ∫ θ : Θ₁, deriv g (powerFun μ f δStar θ) *
        (1 - powerFun μ f δStar θ) ∂Λ₁ ≤ 0 := by
      have heq : (fun θ : Θ₁ ↦ deriv g (powerFun μ f δStar θ) *
          (1 - powerFun μ f δStar θ)) =
          fun θ : Θ₁ ↦ deriv g (powerFun μ f δStar θ) * powerFun μ f alwaysRejectRule θ -
            deriv g (powerFun μ f δStar θ) * powerFun μ f δStar θ := by
        ext θ; rw [hf.powerFun_alwaysRejectRule]; ring
      rw [heq, integral_sub hm1 hm2]; linarith
    have hdiff_pos : 0 < ∫ θ : Θ₁, deriv g (powerFun μ f δStar θ) *
        (1 - powerFun μ f δStar θ) ∂Λ₁ := by
      have hpos_pt : ∀ θ : Θ₁, 0 < deriv g (powerFun μ f δStar θ) *
          (1 - powerFun μ f δStar θ) := fun θ ↦
        mul_pos ((hasPosDerivOnOpenUnit_iff.mp hg_pos) _ (hIoo θ.1))
          (sub_pos.mpr (hIoo θ.1).2)
      rw [integral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun θ ↦ (hpos_pt θ).le) (hm1.sub hm2 |>.congr
          (Filter.Eventually.of_forall fun θ ↦ by
            dsimp only [Pi.sub_apply]; rw [hf.powerFun_alwaysRejectRule]; ring))]
      have hsupp : Function.support
          (fun θ : Θ₁ ↦ deriv g (powerFun μ f δStar θ) * (1 - powerFun μ f δStar θ)) = univ := by
        ext θ; simp only [Function.mem_support, mem_univ, iff_true]; exact (hpos_pt θ).ne'
      rw [hsupp, measure_univ]; exact zero_lt_one
    linarith
  let ν : RadonSignedMeasure Θ₀ := signedRieszMarkovEquiv φ
  have hν_nn : 0 ≤ ν := (signedRieszMarkovEquiv_nonneg_iff φ).mpr hφ_nonneg
  have hneg_zero : ν.toSignedMeasure.toJordanDecomposition.negPart = 0 :=
    RadonSignedMeasure.negPart_eq_zero_of_nonneg hν_nn
  let ρ : Measure Θ₀ := ν.toSignedMeasure.toJordanDecomposition.posPart
  have hρ_ne : ρ ≠ 0 := by
    intro hρ0
    have hν0 : ν = 0 := by
      refine RadonSignedMeasure.ext ?_
      rw [← ν.toSignedMeasure.toSignedMeasure_toJordanDecomposition]
      simp [JordanDecomposition.toSignedMeasure, hρ0, hneg_zero, ρ]
    exact hφ_ne ((signedRieszMarkovEquiv (K := Θ₀)).injective (by
      change ν = signedRieszMarkovEquiv 0; rw [hν0, map_zero]))
  have hφ_eq : ∀ q : C(Θ₀, ℝ), φ q = ∫ θ : Θ₀, q θ ∂ρ := fun q ↦ by
    rw [signedRieszMarkovEquiv_apply_integral φ q]
    dsimp [ρ, ν]; rw [hneg_zero, integral_zero_measure, sub_zero]
  let Λ₀ : Measure Θ₀ := (ρ univ)⁻¹ • ρ
  have : IsProbabilityMeasure Λ₀ := isProbabilityMeasure_smul_inv_univ ρ hρ_ne
  let mρ : ℝ := ρ.real univ
  have hmρ_pos : 0 < mρ :=
    ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hρ_ne).ne' (measure_lt_top ρ univ).ne
  have hφ_Λ₀ : ∀ q : C(Θ₀, ℝ), φ q = mρ * ∫ θ : Θ₀, q θ ∂Λ₀ := fun q ↦ by
    rw [hφ_eq q]
    have h_int : ∫ θ : Θ₀, q θ ∂Λ₀ = mρ⁻¹ * ∫ θ : Θ₀, q θ ∂ρ := by
      simp [Λ₀, integral_smul_measure, smul_eq_mul, mρ, Measure.real]
    rw [h_int, ← mul_assoc, mul_inv_cancel₀ hmρ_pos.ne', one_mul]
  let κ : ℝ := mρ / lam
  have hκ_pos : 0 < κ := div_pos hmρ_pos hlam_pos
  have h_lf : ∫ θ : Θ₀, (α - powerFun μ f δStar θ) ∂Λ₀ = 0 := by
    have h1 := hφ_Λ₀ aStar.1
    rw [hφ_aStar] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hmρ_pos.ne'
  refine ⟨Λ₀, κ, inferInstance, hκ_pos.le, h_lf, fun δ hδ ↦ ?_⟩
  let a := toPair δ hδ
  have ha_le : Φ a ≤ r := hΦ_A a ⟨δ, hδ, rfl⟩
  change Φ (a.1, a.2) ≤ r at ha_le
  rw [hΦ_split, hr_eq, hφ_Λ₀ a.1] at ha_le
  have h_int_p : Integrable (fun θ : Θ₀ ↦ powerFun μ f δ θ) Λ₀ :=
    ((hf.continuous_powerFun hcont hδ).comp
      continuous_subtype_val).continuousOn.integrableOn_compact isCompact_univ |>
        integrableOn_univ.mp
  have h_int_pStar : Integrable (fun θ : Θ₀ ↦ powerFun μ f δStar θ) Λ₀ :=
    ((hf.continuous_powerFun hcont hδStar).comp
      continuous_subtype_val).continuousOn.integrableOn_compact isCompact_univ |>
        integrableOn_univ.mp
  have hα_star : α = ∫ θ : Θ₀, powerFun μ f δStar θ ∂Λ₀ := by
    have h0 := h_lf
    rw [integral_sub (integrable_const α) h_int_pStar, integral_const,
      probReal_univ, smul_eq_mul, one_mul] at h0
    linarith
  have h_diff_null : ∫ θ : Θ₀, (a.1 : Θ₀ → ℝ) θ ∂Λ₀ =
      (∫ θ : Θ₀, powerFun μ f δStar θ ∂Λ₀) - (∫ θ : Θ₀, powerFun μ f δ θ ∂Λ₀) := by
    have ha1_eq : (fun θ : Θ₀ ↦ (a.1 : Θ₀ → ℝ) θ) = fun θ : Θ₀ ↦ α - powerFun μ f δ θ := rfl
    rw [ha1_eq, integral_sub (integrable_const α) h_int_p, integral_const,
      probReal_univ, smul_eq_mul, one_mul, hα_star]
  rw [h_diff_null] at ha_le
  have ha_le' : κ * ((∫ θ : Θ₀, powerFun μ f δStar θ ∂Λ₀) -
      (∫ θ : Θ₀, powerFun μ f δ θ ∂Λ₀)) +
      ((∫ y, δ y * H y ∂μ) - (∫ y, δStar y * H y ∂μ)) ≤ 0 := by
    have hdiv := div_nonpos_of_nonpos_of_nonneg ha_le hlam_pos.le
    calc κ * ((∫ θ : Θ₀, powerFun μ f δStar θ ∂Λ₀) - (∫ θ : Θ₀, powerFun μ f δ θ ∂Λ₀)) +
          ((∫ y, δ y * H y ∂μ) - (∫ y, δStar y * H y ∂μ))
      _ = (mρ * ((∫ θ : Θ₀, powerFun μ f δStar θ ∂Λ₀) -
            (∫ θ : Θ₀, powerFun μ f δ θ ∂Λ₀)) + lam * a.2) / lam := by
          dsimp [κ, a, toPair]; field_simp [hlam_pos.ne']
      _ ≤ 0 := hdiv
  have h_fub_δ := integrable_powerFun_null hf Θ₀ Λ₀ hδ
  have h_fub_star := integrable_powerFun_null hf Θ₀ Λ₀ hδStar
  have heq_δ : ∫ y, δ y * (H y - κ * integratedNullDensity f Θ₀ Λ₀ y) ∂μ =
      (∫ y, δ y * H y ∂μ) - κ * ∫ θ : Θ₀, powerFun μ f δ θ ∂Λ₀ := by
    have heq_fun : (fun y ↦ δ y * (H y - κ * integratedNullDensity f Θ₀ Λ₀ y)) =
        fun y ↦ δ y * H y - κ * (δ y * integratedNullDensity f Θ₀ Λ₀ y) := by ext y; ring
    rw [heq_fun, integral_sub (hH_fub hδ).1 (h_fub_δ.1.const_mul κ), integral_const_mul,
      h_fub_δ.2]
  have heq_star : ∫ y, δStar y * (H y - κ * integratedNullDensity f Θ₀ Λ₀ y) ∂μ =
      (∫ y, δStar y * H y ∂μ) - κ * ∫ θ : Θ₀, powerFun μ f δStar θ ∂Λ₀ := by
    have heq_fun : (fun y ↦ δStar y * (H y - κ * integratedNullDensity f Θ₀ Λ₀ y)) =
        fun y ↦ δStar y * H y - κ * (δStar y * integratedNullDensity f Θ₀ Λ₀ y) := by ext y; ring
    rw [heq_fun, integral_sub (hH_fub hδStar).1 (h_fub_star.1.const_mul κ), integral_const_mul,
      h_fub_star.2]
  rw [heq_δ, heq_star]
  linarith

/-- Characterization of any optimal rule `δStar` for composite supremum false-alarm control as an
almost-everywhere threshold density rule against a least-favorable null distribution `Λ₀`. -/
theorem compositeSup_eq_ae_thresholdDensityRule_of_optimal {Θ Y : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ] {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    {Θ₀ Θ₁ : Set Θ} (hΘ₀_closed : IsClosed Θ₀) (hΘ₀_ne : Θ₀.Nonempty)
    {g : ℝ → ℝ} (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hg : IsRegularUtility g) (hg_pos : HasPosDerivOnOpenUnit g)
    {δStar : Y → ℝ} (hopt : IsOptimalCompositeSup μ f Θ₀ Θ₁ g Λ₁ α δStar) :
    sSup (powerFun μ f δStar '' Θ₀) = α ∧
      ∃ (Λ₀ : Measure Θ₀) (κ : ℝ) (γ : Y → ℝ),
        IsProbabilityMeasure Λ₀ ∧ 0 ≤ κ ∧ IsRandomizedTest γ ∧
        (∫ θ : Θ₀, (α - powerFun μ f δStar θ) ∂Λ₀ = 0) ∧
        (∀ δ, IsRandomizedTest δ → (∫ θ : Θ₀, powerFun μ f δ θ ∂Λ₀) ≤ α →
          ∫ y, δ y * weightedAltDensity μ f Θ₁ g Λ₁ δStar y ∂μ ≤
            ∫ y, δStar y * weightedAltDensity μ f Θ₁ g Λ₁ δStar y ∂μ) ∧
        δStar =ᵐ[μ] thresholdDensityRule
          (weightedAltDensity μ f Θ₁ g Λ₁ δStar) (integratedNullDensity f Θ₀ Λ₀) κ γ := by
  have : CompactSpace Θ₀ := isCompact_iff_compactSpace.mp hΘ₀_closed.isCompact
  obtain ⟨hδStar, _, _⟩ := isOptimalCompositeSup_iff.mp hopt
  obtain ⟨hsSup, hIoo, hm₀, hmM, hM₀⟩ :=
    compositeSup_sSup_eq_alpha_of_optimal hf hcont hΘ₀_ne Λ₁ hα hg hg_pos hopt
  obtain ⟨Λ₀, κ, hΛ₀, hκ, h_lf, h_opt_diff⟩ :=
    compositeSup_hahn_banach_least_favorable hf hcont hΘ₀_closed hΘ₀_ne Λ₁ hα hg hg_pos hopt
      hm₀ hmM hM₀ hIoo
  set H : Y → ℝ := weightedAltDensity μ f Θ₁ g Λ₁ δStar
  set f₀ : Y → ℝ := integratedNullDensity f Θ₀ Λ₀
  set D : Y → ℝ := fun y ↦ H y - κ * f₀ y
  have hH_meas : Measurable H := hf.measurable_weightedAltDensity Θ₁ g Λ₁ hδStar.measurable
  have hf₀_meas : Measurable f₀ := hf.measurable_integratedNullDensity Θ₀ Λ₀
  let δ₀ : Y → ℝ := thresholdDensityRule H f₀ κ δStar
  have hδ₀ : IsRandomizedTest δ₀ := isRandomizedTest_thresholdDensityRule hH_meas hf₀_meas κ hδStar
  have hδ₀_val : ∀ y : Y, δ₀ y * D y = max 0 (D y) := fun y ↦ by
    simp only [δ₀, thresholdDensityRule_apply]
    rcases lt_trichotomy (D y) 0 with hlt | heq | hgt
    · have h1 : ¬ κ * f₀ y < H y := by dsimp [D] at hlt; linarith
      have h2 : ¬ H y = κ * f₀ y := by dsimp [D] at hlt; linarith
      rw [ite_eq_right h1, ite_eq_right h2, zero_mul, max_eq_left hlt.le]
    · have h1 : ¬ κ * f₀ y < H y := by dsimp [D] at heq; linarith
      have h2 : H y = κ * f₀ y := by dsimp [D] at heq; linarith
      rw [ite_eq_right h1, ite_eq_left h2, heq, mul_zero, max_self]
    · have h1 : κ * f₀ y < H y := by dsimp [D] at hgt; linarith
      rw [ite_eq_left h1, one_mul, max_eq_right hgt.le]
  have h_le_max : ∀ (δ : Y → ℝ), IsRandomizedTest δ → ∀ y : Y, δ y * D y ≤ max 0 (D y) := by
    intro δ hδ y
    rcases le_total (D y) 0 with hD | hD
    · rw [max_eq_left hD]; exact mul_nonpos_of_nonneg_of_nonpos (hδ.nonneg y) hD
    · rw [max_eq_right hD]; exact mul_le_of_le_one_left hD (hδ.le_one y)
  have h_int_D : ∀ {δ : Y → ℝ} (hδ : IsRandomizedTest δ), Integrable (fun y ↦ δ y * D y) μ := by
    intro δ hδ
    have hi1 := (fubini_weightedAltDensity hf hcont Λ₁ hg hδStar hm₀ hmM hM₀ hδ).1
    have hi2 := (integrable_powerFun_null hf Θ₀ Λ₀ hδ).1
    have heq : (fun y ↦ δ y * D y) = fun y ↦ δ y * H y - κ * (δ y * f₀ y) := by
      ext y; dsimp [D]; ring
    rw [heq]
    exact hi1.sub (hi2.const_mul κ)
  have hmax_int : Integrable (fun y ↦ max 0 (D y)) μ := by
    have heq : (fun y ↦ max 0 (D y)) = fun y ↦ δ₀ y * D y := funext fun y ↦ (hδ₀_val y).symm
    exact heq ▸ h_int_D hδ₀
  have hint_zero : ∫ y, (max 0 (D y) - δStar y * D y) ∂μ = 0 := by
    have h1 : ∫ y, δ₀ y * D y ∂μ ≤ ∫ y, δStar y * D y ∂μ := h_opt_diff δ₀ hδ₀
    have h2 : ∫ y, δStar y * D y ∂μ ≤ ∫ y, max 0 (D y) ∂μ :=
      integral_mono (h_int_D hδStar) hmax_int (h_le_max δStar hδStar)
    have h_eq : ∫ y, max 0 (D y) ∂μ = ∫ y, δ₀ y * D y ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun y ↦ (hδ₀_val y).symm)
    rw [integral_sub hmax_int (h_int_D hδStar)]
    linarith
  have h_ae_eq : (fun y ↦ max 0 (D y) - δStar y * D y) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y ↦ sub_nonneg.mpr (h_le_max δStar hδStar y))
      (hmax_int.sub (h_int_D hδStar))).mp hint_zero
  have hδ_ae : δStar =ᵐ[μ] thresholdDensityRule H f₀ κ δStar := by
    filter_upwards [h_ae_eq] with y hy
    dsimp only [Pi.zero_apply] at hy
    have hmul_eq : δStar y * D y = max 0 (D y) := by linarith
    rw [thresholdDensityRule_apply]
    rcases lt_trichotomy (D y) 0 with hDlt | hDeq | hDgt
    · have h1 : ¬ κ * f₀ y < H y := by dsimp [D] at hDlt; linarith
      have h2 : ¬ H y = κ * f₀ y := by dsimp [D] at hDlt; linarith
      rw [ite_eq_right h1, ite_eq_right h2]
      rw [max_eq_left hDlt.le] at hmul_eq
      exact (mul_eq_zero.mp hmul_eq).resolve_right hDlt.ne
    · have h1 : ¬ κ * f₀ y < H y := by dsimp [D] at hDeq; linarith
      have h2 : H y = κ * f₀ y := by dsimp [D] at hDeq; linarith
      rw [ite_eq_right h1, ite_eq_left h2]
    · have h1 : κ * f₀ y < H y := by dsimp [D] at hDgt; linarith
      rw [ite_eq_left h1]
      rw [max_eq_right hDgt.le] at hmul_eq
      exact mul_right_cancel₀ hDgt.ne' (by rw [hmul_eq, one_mul])
  have h_np : ∀ δ, IsRandomizedTest δ → (∫ θ : Θ₀, powerFun μ f δ θ ∂Λ₀) ≤ α →
      ∫ y, δ y * H y ∂μ ≤ ∫ y, δStar y * H y ∂μ := by
    intro δ hδ hδ_null
    have hdiff := h_opt_diff δ hδ
    have h_fub_δ := integrable_powerFun_null hf Θ₀ Λ₀ hδ
    have h_fub_star := integrable_powerFun_null hf Θ₀ Λ₀ hδStar
    have hH_δ := (fubini_weightedAltDensity hf hcont Λ₁ hg hδStar hm₀ hmM hM₀ hδ).1
    have hH_star := (fubini_weightedAltDensity hf hcont Λ₁ hg hδStar hm₀ hmM hM₀ hδStar).1
    have heq_δ : ∫ y, δ y * D y ∂μ =
        (∫ y, δ y * H y ∂μ) - κ * ∫ θ : Θ₀, powerFun μ f δ θ ∂Λ₀ := by
      have heq_fun : (fun y ↦ δ y * D y) = fun y ↦ δ y * H y - κ * (δ y * f₀ y) := by
        ext y; dsimp [D]; ring
      rw [heq_fun, integral_sub hH_δ (h_fub_δ.1.const_mul κ), integral_const_mul, h_fub_δ.2]
    have heq_star : ∫ y, δStar y * D y ∂μ =
        (∫ y, δStar y * H y ∂μ) - κ * ∫ θ : Θ₀, powerFun μ f δStar θ ∂Λ₀ := by
      have heq_fun : (fun y ↦ δStar y * D y) = fun y ↦ δStar y * H y - κ * (δStar y * f₀ y) := by
        ext y; dsimp [D]; ring
      rw [heq_fun, integral_sub hH_star (h_fub_star.1.const_mul κ), integral_const_mul,
        h_fub_star.2]
    have h_int_pStar : Integrable (fun θ : Θ₀ ↦ powerFun μ f δStar θ) Λ₀ :=
      ((hf.continuous_powerFun hcont hδStar).comp
        continuous_subtype_val).continuousOn.integrableOn_compact isCompact_univ |>
          integrableOn_univ.mp
    have hα_star : ∫ θ : Θ₀, powerFun μ f δStar θ ∂Λ₀ = α := by
      have h0 := h_lf
      rw [integral_sub (integrable_const α) h_int_pStar, integral_const,
        probReal_univ, smul_eq_mul, one_mul] at h0
      linarith
    rw [heq_δ, heq_star, hα_star] at hdiff
    have hκ_le : κ * ∫ θ : Θ₀, powerFun μ f δ θ ∂Λ₀ ≤ κ * α :=
      mul_le_mul_of_nonneg_left hδ_null hκ
    linarith
  exact ⟨hsSup, Λ₀, κ, δStar, hΛ₀, hκ, hδStar, h_lf, h_np, hδ_ae⟩

/-- **Theorem 10** and **Least-Favorable Distribution Remark**: under total-variation continuity,
compactness of `Θ`, closedness and nonemptiness of `Θ₀`, and regular utility `g` with strictly
positive derivative on `(0, 1)`, there exists an optimal randomized rule `δStar` for supremum
false-alarm control satisfying `sSup (powerFun μ f δStar '' Θ₀) = α`, together with a
least-favorable probability distribution `Λ₀` on `Θ₀`, threshold `κ ≥ 0`, and tie-breaking
randomization `γ` such that `∫ θ : Θ₀, (α - powerFun μ f δStar θ) ∂Λ₀ = 0`, `δStar` is optimal
against the `Λ₀`-averaged null constraint, and `δStar` equals the threshold density rule
everywhere. -/
theorem compositeSup_exists_thresholdDensityRule {Θ Y : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ] {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    {Θ₀ Θ₁ : Set Θ} (hΘ₀_closed : IsClosed Θ₀) (hΘ₀_ne : Θ₀.Nonempty)
    {g : ℝ → ℝ} (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hg : IsRegularUtility g) (hg_pos : HasPosDerivOnOpenUnit g) :
    ∃ (δStar : Y → ℝ) (Λ₀ : Measure Θ₀) (κ : ℝ) (γ : Y → ℝ),
      IsOptimalCompositeSup μ f Θ₀ Θ₁ g Λ₁ α δStar ∧
      sSup (powerFun μ f δStar '' Θ₀) = α ∧
      IsProbabilityMeasure Λ₀ ∧ 0 ≤ κ ∧ IsRandomizedTest γ ∧
      (∫ θ : Θ₀, (α - powerFun μ f δStar θ) ∂Λ₀ = 0) ∧
      (∀ δ, IsRandomizedTest δ → (∫ θ : Θ₀, powerFun μ f δ θ ∂Λ₀) ≤ α →
        ∫ y, δ y * weightedAltDensity μ f Θ₁ g Λ₁ δStar y ∂μ ≤
          ∫ y, δStar y * weightedAltDensity μ f Θ₁ g Λ₁ δStar y ∂μ) ∧
      (∀ y : Y, δStar y = thresholdDensityRule
        (weightedAltDensity μ f Θ₁ g Λ₁ δStar) (integratedNullDensity f Θ₀ Λ₀) κ γ y) := by
  obtain ⟨δ₀, hopt₀⟩ := compositeSup_exists_optimal hf hcont Θ₀ Θ₁ Λ₁ hα hg
  obtain ⟨hδ₀, hδ₀_feas, hδ₀_opt⟩ := isOptimalCompositeSup_iff.mp hopt₀
  obtain ⟨hsSup₀, Λ₀, κ, γ, hΛ₀, hκ, hγ, h_lf, h_np, h_ae⟩ :=
    compositeSup_eq_ae_thresholdDensityRule_of_optimal hf hcont hΘ₀_closed hΘ₀_ne Λ₁ hα hg hg_pos
      hopt₀
  set H₀ : Y → ℝ := weightedAltDensity μ f Θ₁ g Λ₁ δ₀
  set f₀ : Y → ℝ := integratedNullDensity f Θ₀ Λ₀
  let δStar : Y → ℝ := thresholdDensityRule H₀ f₀ κ γ
  have hH₀_meas : Measurable H₀ := hf.measurable_weightedAltDensity Θ₁ g Λ₁ hδ₀.measurable
  have hf₀_meas : Measurable f₀ := hf.measurable_integratedNullDensity Θ₀ Λ₀
  have hδStar : IsRandomizedTest δStar :=
    isRandomizedTest_thresholdDensityRule hH₀_meas hf₀_meas κ hγ
  have hp_eq : powerFun μ f δStar = powerFun μ f δ₀ := powerFun_congr_ae h_ae.symm
  have hH_eq : weightedAltDensity μ f Θ₁ g Λ₁ δStar = H₀ := by
    ext y; simp only [weightedAltDensity_apply, H₀, hp_eq]
  have hopt : IsOptimalCompositeSup μ f Θ₀ Θ₁ g Λ₁ α δStar := by
    rw [isOptimalCompositeSup_iff]
    refine ⟨hδStar, fun θ hθ ↦ ?_, fun δ hδ hfeas ↦ ?_⟩
    · rw [hp_eq]; exact hδ₀_feas θ hθ
    · simp only [hp_eq]; exact hδ₀_opt δ hδ hfeas
  refine ⟨δStar, Λ₀, κ, γ, hopt, ?_, hΛ₀, hκ, hγ, ?_, ?_, fun y ↦ ?_⟩
  · simp only [hp_eq]; exact hsSup₀
  · simp only [hp_eq]; exact h_lf
  · intro δ hδ hnull
    rw [hH_eq]
    have hle := h_np δ hδ hnull
    have hcongr : ∫ y, δStar y * H₀ y ∂μ = ∫ y, δ₀ y * H₀ y ∂μ :=
      integral_congr_ae (h_ae.symm.mono fun y hy ↦ by dsimp only [δStar]; rw [hy])
    linarith
  · rw [hH_eq]

end CompositeSupremum

end Papers.arxiv_2505_17851
