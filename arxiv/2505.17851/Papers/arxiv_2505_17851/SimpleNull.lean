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

public import PaperLib.Probability.Decision.NeymanPearson
public import Papers.arxiv_2505_17851.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Papers.arxiv_2505_17851.StructuralResults

/-!
# Simple Null versus Composite Alternative Hypothesis Testing

This module formalizes Section IV (Theorem 5 and Corollary 6) and Appendices C–D of the paper
under standard Lean axioms:

1. **Simple-null structural optimality**: existence of an optimal rule
   (`exists_isOptimalSimpleNull`), linearized weighted-density threshold optimality
   (`simpleNull_exists_thresholdDensityRule`, `simpleNull_eq_ae_thresholdDensityRule`), and
   exact size attainment with suboptimality of `alwaysAcceptRule` for strictly increasing regular
   utilities (`simpleNull_not_optimal_alwaysAccept_and_size_eq`).
2. **Convex sufficient-statistic interval reduction**: repaired two-sided threshold form with
   `ℓ ≤ u` (`simpleNull_convex_suffStat`, `simpleNull_convex_suffStat_of_div`) and deterministic
   strict-interval reduction `ℓ < u` under atomlessness (`simpleNull_convex_suffStat_det`).

## Source correspondence

Corresponds to `arXiv_SongDulekGezici.tex` (`arXiv:2505.17851v1`):
- `\label{theorem:simple_null_structrual}`, `\label{app:proof_two_sided_theorem}` —
  `exists_isOptimalSimpleNull`, `simpleNull_exists_thresholdDensityRule`,
  `simpleNull_eq_ae_thresholdDensityRule`, `simpleNull_not_optimal_alwaysAccept_and_size_eq`
- `\label{cor:convexity}`, `\label{app:proof_corollaries}` — `simpleNull_convex_suffStat`,
  `simpleNull_convex_suffStat_of_div`, `simpleNull_convex_suffStat_det`

## Formalization Notes

In Corollary 6 (`arXiv:2505.17851v1`, line 421), the general randomized interval rule claims
strict inequality `ℓ < u` without excluding atoms of `T`. Without atomlessness of `T`, an
optimal interval can collapse to a single threshold `ℓ = u` (`simpleNull_convex_suffStat` gives
the repaired bound `ℓ ≤ u`), while strict `ℓ < u` and deterministic rejection hold under
atomlessness `∀ c, μ {y | T y = c} = 0` (`simpleNull_convex_suffStat_det`).
-/

public section

namespace Papers.arxiv_2505_17851

open MeasureTheory ProbabilityTheory Set Filter Topology

/-! ### 1. Simple-Null Structural Optimality -/

private lemma regularUtility_bdd_on_unit {g : ℝ → ℝ} (hg : IsRegularUtility g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ M := by
  have hcont_abs : ContinuousOn (fun t : ℝ ↦ |g t|) (Icc 0 1) := hg.continuousOn.abs
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hcont_abs
  exact ⟨|g t₀|, abs_nonneg _, fun t ht ↦ ht₀ ht⟩

private lemma measurable_regularUtility_comp_powerFun {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SFinite μ] {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) {g : ℝ → ℝ} (hg : IsRegularUtility g) {δ : Y → ℝ}
    (hδ : IsRandomizedTest δ) :
    Measurable (fun θ : Θ ↦ g (powerFun μ f δ θ)) := by
  let gtilde : ℝ → ℝ := fun t ↦ g (max 0 (min 1 t))
  have hgtilde_cont : Continuous gtilde :=
    hg.continuousOn.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun t ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have heq : (fun θ : Θ ↦ g (powerFun μ f δ θ)) = fun θ : Θ ↦ gtilde (powerFun μ f δ θ) := by
    ext θ
    have hmem := hf.powerFun_mem_Icc hδ θ
    dsimp only [gtilde]
    rw [min_eq_right hmem.2, max_eq_right hmem.1]
  rw [heq]
  exact hgtilde_cont.measurable.comp (hf.measurable_powerFun hδ.measurable)

private lemma integrable_regularUtility_comp_powerFun {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SFinite μ] {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) {Θ₁ : Set Θ} {g : ℝ → ℝ} (hg : IsRegularUtility g)
    (Λ₁ : Measure Θ₁) [IsFiniteMeasure Λ₁] {δ : Y → ℝ} (hδ : IsRandomizedTest δ) :
    Integrable (fun θ : Θ₁ ↦ g (powerFun μ f δ θ)) Λ₁ := by
  obtain ⟨M, _, hM⟩ := regularUtility_bdd_on_unit hg
  refine Integrable.of_bound
    ((measurable_regularUtility_comp_powerFun hf hg hδ).comp
      measurable_subtype_coe).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hM _ (hf.powerFun_mem_Icc hδ θ)

private lemma continuousOn_integral_regularUtility {Θ Y : Type*}
    [TopologicalSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) {Θ₁ : Set Θ} {g : ℝ → ℝ}
    (hg : IsRegularUtility g) (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁] :
    ContinuousOn (fun p : C(Θ, ℝ) ↦ ∫ θ : Θ₁, g (p θ) ∂Λ₁) (powerSetContinuous μ f) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro p p₀ hp
  let gtilde : ℝ → ℝ := fun t ↦ g (max 0 (min 1 t))
  have hgtilde_cont : Continuous gtilde :=
    hg.continuousOn.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun t ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  obtain ⟨M, _, hM⟩ := regularUtility_bdd_on_unit hg
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun θ : Θ₁ ↦ g ((p n : C(Θ, ℝ)) θ)) Λ₁ := by
    intro n
    obtain ⟨δn, hδn, hpn⟩ := mem_powerSetContinuous_iff.mp (p n).2
    have heq : (fun θ : Θ₁ ↦ g ((p n : C(Θ, ℝ)) θ)) =
        fun θ : Θ₁ ↦ g (powerFun μ f δn θ) := by
      ext θ; exact congrArg g (congrFun hpn θ)
    rw [heq]
    exact ((measurable_regularUtility_comp_powerFun hf hg hδn).comp
      measurable_subtype_coe).aestronglyMeasurable
  have hlim : ∀ᵐ θ : Θ₁ ∂Λ₁,
      Tendsto (fun n ↦ g ((p n : C(Θ, ℝ)) θ)) atTop (𝓝 (g ((p₀ : C(Θ, ℝ)) θ))) := by
    refine Filter.Eventually.of_forall fun θ ↦ ?_
    have heval : Continuous (fun q : C(Θ, ℝ) ↦ q (θ : Θ)) :=
      (ContinuousMap.evalCLM ℝ (θ : Θ)).continuous
    have hpt : Tendsto (fun n ↦ (p n : C(Θ, ℝ)) θ) atTop (𝓝 ((p₀ : C(Θ, ℝ)) θ)) :=
      (heval.comp continuous_subtype_val).tendsto p₀ |>.comp hp
    have hconv : Tendsto (fun n ↦ gtilde ((p n : C(Θ, ℝ)) θ)) atTop
        (𝓝 (gtilde ((p₀ : C(Θ, ℝ)) θ))) :=
      (hgtilde_cont.tendsto _).comp hpt
    have hpt₀ : gtilde ((p₀ : C(Θ, ℝ)) θ) = g ((p₀ : C(Θ, ℝ)) θ) := by
      obtain ⟨δ₀, hδ₀, hp₀⟩ := mem_powerSetContinuous_iff.mp p₀.2
      dsimp only [gtilde]
      have hmem := hf.powerFun_mem_Icc hδ₀ θ
      rw [← congrFun hp₀ θ] at hmem
      rw [min_eq_right hmem.2, max_eq_right hmem.1]
    rw [← hpt₀]
    refine hconv.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    obtain ⟨δn, hδn, hpn⟩ := mem_powerSetContinuous_iff.mp (p n).2
    dsimp only [gtilde]
    have hmem := hf.powerFun_mem_Icc hδn θ
    rw [← congrFun hpn θ] at hmem
    rw [min_eq_right hmem.2, max_eq_right hmem.1]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ M) hmeas (integrable_const M)
    (fun n ↦ Filter.Eventually.of_forall fun θ ↦ ?_) hlim
  obtain ⟨δn, hδn, hpn⟩ := mem_powerSetContinuous_iff.mp (p n).2
  rw [Real.norm_eq_abs, congrFun hpn θ]
  exact hM _ (hf.powerFun_mem_Icc hδn θ)

/-- Existence of an optimal randomized decision rule for the simple-null optimization problem
under total-variation continuity and utility regularity. -/
theorem exists_isOptimalSimpleNull {Θ Y : Type*}
    [TopologicalSpace Θ] [SequentialSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    (θ₀ : Θ) (Θ₁ : Set Θ) (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IsRegularUtility g) :
    ∃ δStar : Y → ℝ, IsOptimalSimpleNull μ f θ₀ Θ₁ g Λ₁ α δStar := by
  let S : Set C(Θ, ℝ) := powerSetContinuous μ f ∩ {p : C(Θ, ℝ) | p θ₀ ≤ α}
  have heval : Continuous (fun q : C(Θ, ℝ) ↦ q θ₀) :=
    (ContinuousMap.evalCLM ℝ θ₀).continuous
  have hS_compact : IsCompact S :=
    (hf.isCompact_powerSetContinuous hcont).inter_right (isClosed_Iic.preimage heval)
  have h0_mem : (0 : C(Θ, ℝ)) ∈ S := by
    refine ⟨mem_powerSetContinuous_iff.mpr ⟨alwaysAcceptRule, isRandomizedTest_alwaysAcceptRule,
      ?_⟩, ?_⟩
    · ext θ; simp
    · simpa using hα.1.le
  have hΦ_cont : ContinuousOn (fun p : C(Θ, ℝ) ↦ ∫ θ : Θ₁, g (p θ) ∂Λ₁) S :=
    (continuousOn_integral_regularUtility hf hg Λ₁).mono inter_subset_left
  obtain ⟨pStar, hpStar_mem, hpStar_max⟩ := hS_compact.exists_isMaxOn ⟨0, h0_mem⟩ hΦ_cont
  obtain ⟨δStar, hδStar, hpStar_eq⟩ := mem_powerSetContinuous_iff.mp hpStar_mem.1
  refine ⟨δStar, ?_⟩
  rw [isOptimalSimpleNull_iff]
  refine ⟨hδStar, ?_, fun δ hδ hδθ₀ ↦ ?_⟩
  · have hle : pStar θ₀ ≤ α := hpStar_mem.2
    simpa [congrFun hpStar_eq θ₀] using hle
  · let q : C(Θ, ℝ) := ⟨powerFun μ f δ, hf.continuous_powerFun hcont hδ⟩
    have hq_mem : q ∈ S := ⟨mem_powerSetContinuous_iff.mpr ⟨δ, hδ, rfl⟩, hδθ₀⟩
    have hmax := hpStar_max hq_mem
    change ∫ θ : Θ₁, g (q θ) ∂Λ₁ ≤ ∫ θ : Θ₁, g (pStar θ) ∂Λ₁ at hmax
    have hq_int : ∫ θ : Θ₁, g (q θ) ∂Λ₁ = ∫ θ : Θ₁, g (powerFun μ f δ θ) ∂Λ₁ := rfl
    have hp_int : ∫ θ : Θ₁, g (pStar θ) ∂Λ₁ = ∫ θ : Θ₁, g (powerFun μ f δStar θ) ∂Λ₁ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
      dsimp only
      rw [congrFun hpStar_eq θ]
    rwa [← hq_int, ← hp_int]

private lemma interior_bounds_of_not_alwaysAccept {Θ Y : Type*}
    [TopologicalSpace Θ] [SequentialSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y}
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    {θ₀ : Θ} {Θ₁ : Set Θ} {Λ₁ : Measure Θ₁} {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ}
    {δStar : Y → ℝ} (hopt : IsOptimalSimpleNull μ f θ₀ Θ₁ g Λ₁ α δStar)
    (hnot : ¬ IsOptimalSimpleNull μ f θ₀ Θ₁ g Λ₁ α alwaysAcceptRule) :
    (∀ θ : Θ, powerFun μ f δStar θ ∈ Ioo (0 : ℝ) 1) ∧
      0 < sInf (range (powerFun μ f δStar)) ∧
      sInf (range (powerFun μ f δStar)) ≤ sSup (range (powerFun μ f δStar)) ∧
      sSup (range (powerFun μ f δStar)) < 1 := by
  have hδStar : IsRandomizedTest δStar := (isOptimalSimpleNull_iff.mp hopt).1
  have hδStar_θ₀ : powerFun μ f δStar θ₀ ≤ α := (isOptimalSimpleNull_iff.mp hopt).2.1
  have hδStar_opt := (isOptimalSimpleNull_iff.mp hopt).2.2
  have hpStar_mem : powerFun μ f δStar ∈ powerSet μ f :=
    mem_powerSet_iff.mpr ⟨δStar, hδStar, rfl⟩
  have hθ₀_pos : 0 < powerFun μ f δStar θ₀ := by
    refine lt_of_le_of_ne (hf.powerFun_nonneg hδStar θ₀) fun h0 ↦ hnot ?_
    have hall0 : ∀ θ, powerFun μ f δStar θ = 0 :=
      eq_zero_of_exists_eq_zero hf hcont hpStar_mem h0.symm
    rw [isOptimalSimpleNull_iff]
    refine ⟨isRandomizedTest_alwaysAcceptRule, by simpa using hα.1.le, fun δ hδ hδle ↦ ?_⟩
    have hle := hδStar_opt δ hδ hδle
    have hrhs : (∫ θ : Θ₁, g (powerFun μ f δStar θ) ∂Λ₁) =
        ∫ θ : Θ₁, g (powerFun μ f alwaysAcceptRule θ) ∂Λ₁ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
      dsimp only
      rw [hall0 θ, powerFun_alwaysAcceptRule]
    exact hle.trans_eq hrhs
  have hθ₀_lt_one : powerFun μ f δStar θ₀ < 1 := hδStar_θ₀.trans_lt hα.2
  exact sInf_pos_and_sSup_lt_one_of_mem_Ioo hf hcont hpStar_mem ⟨hθ₀_pos, hθ₀_lt_one⟩

private lemma deriv_regularUtility_bdd_on_Icc {g : ℝ → ℝ} (hg : IsRegularUtility g)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 < a) (hb : b < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, |deriv g t| ≤ C := by
  have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun _ ht ↦ ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hcont : ContinuousOn (fun t : ℝ ↦ |deriv g t|) (Icc a b) :=
    (hg.continuousOn_deriv.mono hsub).abs
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hcont
  exact ⟨|deriv g t₀|, abs_nonneg _, fun t ht ↦ ht₀ ht⟩

private lemma deriv_regularUtility_integral_le {Θ Y : Type*}
    [TopologicalSpace Θ] [SequentialSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    {θ₀ : Θ} {Θ₁ : Set Θ} {Λ₁ : Measure Θ₁} [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IsRegularUtility g)
    {δStar : Y → ℝ} (hopt : IsOptimalSimpleNull μ f θ₀ Θ₁ g Λ₁ α δStar)
    (hnot : ¬ IsOptimalSimpleNull μ f θ₀ Θ₁ g Λ₁ α alwaysAcceptRule)
    {δ : Y → ℝ} (hδ : IsRandomizedTest δ) (hδθ₀ : powerFun μ f δ θ₀ ≤ α) :
    ∫ θ : Θ₁, deriv g (powerFun μ f δStar θ) * powerFun μ f δ θ ∂Λ₁ ≤
      ∫ θ : Θ₁, deriv g (powerFun μ f δStar θ) * powerFun μ f δStar θ ∂Λ₁ := by
  have hδStar : IsRandomizedTest δStar := (isOptimalSimpleNull_iff.mp hopt).1
  have hδStar_θ₀ : powerFun μ f δStar θ₀ ≤ α := (isOptimalSimpleNull_iff.mp hopt).2.1
  have hδStar_opt := (isOptimalSimpleNull_iff.mp hopt).2.2
  obtain ⟨hIoo, hm_pos, hm_le_M, hM_lt⟩ :=
    interior_bounds_of_not_alwaysAccept hf hcont hα hopt hnot
  set m : ℝ := sInf (range (powerFun μ f δStar))
  set M : ℝ := sSup (range (powerFun μ f δStar))
  set a : ℝ := m / 2
  set b : ℝ := (1 + M) / 2
  have ha_pos : 0 < a := half_pos hm_pos
  have hb_lt : b < 1 := by dsimp only [b]; linarith
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  obtain ⟨C, hC_nn, hC_bound⟩ := deriv_regularUtility_bdd_on_Icc hg hab ha_pos hb_lt
  have hb_below : BddBelow (range (powerFun μ f δStar)) :=
    ⟨0, by rintro _ ⟨θ, rfl⟩; exact hf.powerFun_nonneg hδStar θ⟩
  have hb_above : BddAbove (range (powerFun μ f δStar)) :=
    ⟨1, by rintro _ ⟨θ, rfl⟩; exact hf.powerFun_le_one hδStar θ⟩
  have hp_mem_mM : ∀ θ : Θ, powerFun μ f δStar θ ∈ Icc m M := fun θ ↦
    ⟨csInf_le hb_below (mem_range_self θ), le_csSup hb_above (mem_range_self θ)⟩
  have hp_mem_ab : ∀ θ : Θ, powerFun μ f δStar θ ∈ Icc a b := fun θ ↦
    ⟨by dsimp only [a]; linarith [(hp_mem_mM θ).1], by dsimp only [b]; linarith [(hp_mem_mM θ).2]⟩
  have hconv_ab : ∀ (ε : ℝ), ε ∈ Icc (0 : ℝ) (1 / 2) → ∀ θ : Θ,
      (1 - ε) * powerFun μ f δStar θ + ε * powerFun μ f δ θ ∈ Icc a b := by
    intro ε hε θ
    have hm1 := (hp_mem_mM θ).1
    have hM1 := (hp_mem_mM θ).2
    have hδ0 := hf.powerFun_nonneg hδ θ
    have hδ1 := hf.powerFun_le_one hδ θ
    refine ⟨?_, ?_⟩
    · have h1 : (1 / 2 : ℝ) * m ≤ (1 - ε) * powerFun μ f δStar θ :=
        mul_le_mul (by linarith [hε.2]) hm1 hm_pos.le (by linarith [hε.2])
      have h2 : 0 ≤ ε * powerFun μ f δ θ := mul_nonneg hε.1 hδ0
      dsimp only [a]; linarith
    · have h1 : (1 - ε) * powerFun μ f δStar θ + ε * powerFun μ f δ θ ≤
          (1 - ε) * M + ε * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hM1 (by linarith [hε.2]))
          (mul_le_mul_of_nonneg_left hδ1 hε.1)
      have h2 : (1 - ε) * M + ε * 1 = M + ε * (1 - M) := by ring
      have h3 : ε * (1 - M) ≤ (1 / 2 : ℝ) * (1 - M) :=
        mul_le_mul_of_nonneg_right hε.2 (by linarith)
      dsimp only [b]
      linarith
  let eps : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) / ((n : ℝ) + 1)
  have heps_pos : ∀ n : ℕ, 0 < eps n := fun n ↦ by dsimp [eps]; positivity
  have heps_half : ∀ n : ℕ, eps n ≤ 1 / 2 := fun n ↦ by
    dsimp [eps]
    exact div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have heps_lim : Tendsto eps atTop (𝓝 (0 : ℝ)) := by
    have h_at : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [eps] using tendsto_const_nhds.div_atTop h_at
  let q : ℕ → Θ₁ → ℝ := fun n θ ↦
    (g ((1 - eps n) * powerFun μ f δStar θ + eps n * powerFun μ f δ θ) -
      g (powerFun μ f δStar θ)) / eps n
  have hq_nonpos : ∀ n : ℕ, ∫ θ : Θ₁, q n θ ∂Λ₁ ≤ 0 := by
    intro n
    have hε01 : 1 - eps n ∈ Icc (0 : ℝ) 1 := ⟨by linarith [heps_half n], by linarith [heps_pos n]⟩
    let δn : Y → ℝ := fun y ↦ (1 - eps n) * δStar y + (1 - (1 - eps n)) * δ y
    have hδn : IsRandomizedTest δn := isRandomizedTest_affine_comb hε01 hδStar hδ
    have hδn_eq : ∀ θ : Θ, powerFun μ f δn θ =
        (1 - eps n) * powerFun μ f δStar θ + eps n * powerFun μ f δ θ := fun θ ↦ by
      have h := hf.powerFun_affine_comb (1 - eps n) hδStar hδ θ
      simpa [δn, sub_sub_cancel] using h
    have hδn_feas : powerFun μ f δn θ₀ ≤ α := by
      rw [hδn_eq θ₀]
      nlinarith [hδStar_θ₀, hδθ₀, heps_pos n, heps_half n]
    have hopt_n := hδStar_opt δn hδn hδn_feas
    have h1 := integrable_regularUtility_comp_powerFun hf hg Λ₁ hδn
    have h2 := integrable_regularUtility_comp_powerFun hf hg Λ₁ hδStar
    have hq_eq : (fun θ : Θ₁ ↦ q n θ) =
        fun θ : Θ₁ ↦ (eps n)⁻¹ * (g (powerFun μ f δn θ) - g (powerFun μ f δStar θ)) := by
      ext θ; dsimp only [q]; rw [hδn_eq θ]; ring
    rw [hq_eq, integral_const_mul, integral_sub h1 h2]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (heps_pos n).le) (sub_nonpos.mpr hopt_n)
  have hq_meas : ∀ n : ℕ, AEStronglyMeasurable (q n) Λ₁ := fun n ↦ by
    let gtilde : ℝ → ℝ := fun t ↦ g (max 0 (min 1 t))
    have hgtilde_cont : Continuous gtilde :=
      hg.continuousOn.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        fun t ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hm_star : Measurable (fun θ : Θ₁ ↦ powerFun μ f δStar θ) :=
      (hf.measurable_powerFun hδStar.measurable).comp measurable_subtype_coe
    have hm_δ : Measurable (fun θ : Θ₁ ↦ powerFun μ f δ θ) :=
      (hf.measurable_powerFun hδ.measurable).comp measurable_subtype_coe
    have hm_mix : Measurable (fun θ : Θ₁ ↦
        (1 - eps n) * powerFun μ f δStar θ + eps n * powerFun μ f δ θ) :=
      (hm_star.const_mul (1 - eps n)).add (hm_δ.const_mul (eps n))
    have heq : q n = fun θ : Θ₁ ↦
        (gtilde ((1 - eps n) * powerFun μ f δStar θ + eps n * powerFun μ f δ θ) -
          gtilde (powerFun μ f δStar θ)) / eps n := by
      ext θ
      have hmem1 :
          (1 - eps n) * powerFun μ f δStar θ + eps n * powerFun μ f δ θ ∈ Icc (0 : ℝ) 1 :=
        have hab1 := hconv_ab (eps n) ⟨(heps_pos n).le, heps_half n⟩ θ
        ⟨ha_pos.le.trans hab1.1, hab1.2.trans hb_lt.le⟩
      have hmem2 : powerFun μ f δStar θ ∈ Icc (0 : ℝ) 1 := hf.powerFun_mem_Icc hδStar θ
      dsimp only [q, gtilde]
      rw [min_eq_right hmem1.2, max_eq_right hmem1.1, min_eq_right hmem2.2, max_eq_right hmem2.1]
    rw [heq]
    exact (((hgtilde_cont.measurable.comp hm_mix).sub
      (hgtilde_cont.measurable.comp hm_star)).div_const _).aestronglyMeasurable
  have hq_bound : ∀ n : ℕ, ∀ᵐ θ : Θ₁ ∂Λ₁, ‖q n θ‖ ≤ C := fun n ↦
    Filter.Eventually.of_forall fun θ ↦ by
      rw [Real.norm_eq_abs]
      set u : ℝ := powerFun μ f δStar θ
      set w : ℝ := powerFun μ f δ θ
      set v : ℝ := (1 - eps n) * u + eps n * w
      have hu_ab : u ∈ Icc a b := hp_mem_ab θ
      have hv_ab : v ∈ Icc a b := hconv_ab (eps n) ⟨(heps_pos n).le, heps_half n⟩ θ
      rcases eq_or_ne u v with huv | huv
      · have hq0 : q n θ = 0 := by
          change (g v - g u) / eps n = 0; rw [huv, sub_self, zero_div]
        rw [hq0, abs_zero]; exact hC_nn
      · have hmvt : ∃ c ∈ Ioo (min u v) (max u v),
            deriv g c = (g v - g u) / (v - u) := by
          rcases lt_or_gt_of_ne huv with hlt | hlt
          · have hsub : Icc u v ⊆ Ioo 0 1 := fun z hz ↦
              ⟨ha_pos.trans_le (hu_ab.1.trans hz.1), (hz.2.trans hv_ab.2).trans_lt hb_lt⟩
            obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope g hlt (hg.continuousOn.mono
              (fun _ hz ↦ Ioo_subset_Icc_self (hsub hz))) (fun _ hz ↦
              (hg.differentiableAt (hsub (Ioo_subset_Icc_self hz))).differentiableWithinAt)
            exact ⟨c, by simpa [min_eq_left hlt.le, max_eq_right hlt.le] using hc, hce⟩
          · have hsub : Icc v u ⊆ Ioo 0 1 := fun z hz ↦
              ⟨ha_pos.trans_le (hv_ab.1.trans hz.1), (hz.2.trans hu_ab.2).trans_lt hb_lt⟩
            obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope g hlt (hg.continuousOn.mono
              (fun _ hz ↦ Ioo_subset_Icc_self (hsub hz))) (fun _ hz ↦
              (hg.differentiableAt (hsub (Ioo_subset_Icc_self hz))).differentiableWithinAt)
            refine ⟨c, by simpa [min_eq_right hlt.le, max_eq_left hlt.le] using hc, ?_⟩
            rw [hce, ← neg_div_neg_eq]; ring
        obtain ⟨c, hc_mem, hc_eq⟩ := hmvt
        have hc_ab : c ∈ Icc a b :=
          ⟨(le_min hu_ab.1 hv_ab.1).trans hc_mem.1.le, hc_mem.2.le.trans (max_le hu_ab.2 hv_ab.2)⟩
        have hvu : v - u = eps n * (w - u) := by dsimp [v]; ring
        have hq_slope : q n θ = deriv g c * (w - u) := by
          have hvu_ne : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
          change (g v - g u) / eps n = deriv g c * (w - u)
          calc (g v - g u) / eps n
            _ = (deriv g c * (v - u)) / eps n := by rw [hc_eq, div_mul_cancel₀ _ hvu_ne]
            _ = deriv g c * (eps n * (w - u)) / eps n := by rw [hvu]
            _ = deriv g c * (w - u) := by field_simp [(heps_pos n).ne']
        rw [hq_slope, abs_mul]
        have hwu : |w - u| ≤ 1 := by
          rw [abs_le]
          have hw0 := hf.powerFun_nonneg hδ θ
          have hw1 := hf.powerFun_le_one hδ θ
          have hu0 := (hIoo θ).1.le
          have hu1 := (hIoo θ).2.le
          constructor <;> linarith
        exact (mul_le_mul (hC_bound c hc_ab) hwu (abs_nonneg _) hC_nn).trans_eq (mul_one C)
  have hq_tendsto : ∀ᵐ θ : Θ₁ ∂Λ₁, Tendsto (fun n ↦ q n θ) atTop
      (𝓝 (deriv g (powerFun μ f δStar θ) * (powerFun μ f δ θ - powerFun μ f δStar θ))) := by
    refine Filter.Eventually.of_forall fun θ ↦ ?_
    set u : ℝ := powerFun μ f δStar θ
    set w : ℝ := powerFun μ f δ θ
    have hd : HasDerivAt (fun t : ℝ ↦ g ((1 - t) * u + t * w))
        (deriv g u * (w - u)) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ (1 - t) * u + t * w) (w - u) 0 := by
        have h1 : (fun t : ℝ ↦ (1 - t) * u + t * w) = fun t ↦ u + t * (w - u) := by
          ext t; ring
        rw [h1]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w - u)).const_add u
      have hd₀ : HasDerivAt g (deriv g u) ((1 - (0 : ℝ)) * u + 0 * w) := by
        simpa [u] using hg.hasDerivAt (hIoo θ)
      exact hd₀.comp (0 : ℝ) hline
    have hslope := hd.tendsto_slope_zero_right
    have heps_nhds : Tendsto eps atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ heps_lim
        (Filter.Eventually.of_forall heps_pos)
    refine (hslope.comp heps_nhds).congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_def, slope, q, vsub_eq_sub]
    change (eps n)⁻¹ • (g ((1 - (0 + eps n)) * u + (0 + eps n) * w) -
      g ((1 - 0) * u + 0 * w)) = (g ((1 - eps n) * u + eps n * w) - g u) / eps n
    simp [div_eq_inv_mul]
  have hlim_int : Tendsto (fun n ↦ ∫ θ : Θ₁, q n θ ∂Λ₁) atTop
      (𝓝 (∫ θ : Θ₁, deriv g (powerFun μ f δStar θ) *
        (powerFun μ f δ θ - powerFun μ f δStar θ) ∂Λ₁)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ C) hq_meas (integrable_const C) hq_bound
      hq_tendsto
  have hlim_le : ∫ θ : Θ₁, deriv g (powerFun μ f δStar θ) *
      (powerFun μ f δ θ - powerFun μ f δStar θ) ∂Λ₁ ≤ 0 :=
    le_of_tendsto hlim_int (Filter.Eventually.of_forall hq_nonpos)
  have hint_prod : ∀ δ' : Y → ℝ, IsRandomizedTest δ' →
      Integrable (fun θ : Θ₁ ↦ deriv g (powerFun μ f δStar θ) * powerFun μ f δ' θ) Λ₁ := by
    intro δ' hδ'
    have hm_d : Measurable (fun θ : Θ₁ ↦ deriv g (powerFun μ f δStar θ)) :=
      (measurable_deriv g).comp ((hf.measurable_powerFun hδStar.measurable).comp
        measurable_subtype_coe)
    have hm_p : Measurable (fun θ : Θ₁ ↦ powerFun μ f δ' θ) :=
      (hf.measurable_powerFun hδ'.measurable).comp measurable_subtype_coe
    refine Integrable.of_bound (hm_d.mul hm_p).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun θ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |deriv g (powerFun μ f δStar θ)| ≤ C := hC_bound _ (hp_mem_ab θ)
    have h2 : |powerFun μ f δ' θ| ≤ 1 := by
      rw [abs_of_nonneg (hf.powerFun_nonneg hδ' θ)]
      exact hf.powerFun_le_one hδ' θ
    exact (mul_le_mul h1 h2 (abs_nonneg _) hC_nn).trans_eq (mul_one C)
  have heq_sub : (fun θ : Θ₁ ↦ deriv g (powerFun μ f δStar θ) *
      (powerFun μ f δ θ - powerFun μ f δStar θ)) = fun θ : Θ₁ ↦
      deriv g (powerFun μ f δStar θ) * powerFun μ f δ θ -
        deriv g (powerFun μ f δStar θ) * powerFun μ f δStar θ := by
    ext θ; ring
  rw [heq_sub, integral_sub (hint_prod δ hδ) (hint_prod δStar hδStar)] at hlim_le
  linarith

private lemma integrable_and_fubini_weightedAltDensity {Θ Y : Type*}
    [TopologicalSpace Θ] [SequentialSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    {θ₀ : Θ} {Θ₁ : Set Θ} {Λ₁ : Measure Θ₁} [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IsRegularUtility g)
    {δStar : Y → ℝ} (hopt : IsOptimalSimpleNull μ f θ₀ Θ₁ g Λ₁ α δStar)
    (hnot : ¬ IsOptimalSimpleNull μ f θ₀ Θ₁ g Λ₁ α alwaysAcceptRule) :
    Integrable (weightedAltDensity μ f Θ₁ g Λ₁ δStar) μ ∧
      ∀ δ : Y → ℝ, IsRandomizedTest δ →
        Integrable (fun y ↦ δ y * weightedAltDensity μ f Θ₁ g Λ₁ δStar y) μ ∧
        ∫ θ : Θ₁, deriv g (powerFun μ f δStar θ) * powerFun μ f δ θ ∂Λ₁ =
          ∫ y, δ y * weightedAltDensity μ f Θ₁ g Λ₁ δStar y ∂μ := by
  have hδStar : IsRandomizedTest δStar := (isOptimalSimpleNull_iff.mp hopt).1
  obtain ⟨_, hm_pos, hm_le_M, hM_lt⟩ := interior_bounds_of_not_alwaysAccept hf hcont hα hopt hnot
  set m : ℝ := sInf (range (powerFun μ f δStar))
  set M : ℝ := sSup (range (powerFun μ f δStar))
  have hb_below : BddBelow (range (powerFun μ f δStar)) :=
    ⟨0, by rintro _ ⟨θ, rfl⟩; exact hf.powerFun_nonneg hδStar θ⟩
  have hb_above : BddAbove (range (powerFun μ f δStar)) :=
    ⟨1, by rintro _ ⟨θ, rfl⟩; exact hf.powerFun_le_one hδStar θ⟩
  obtain ⟨C, hC_nn, hC_bound⟩ := deriv_regularUtility_bdd_on_Icc hg
    (show m / 2 ≤ M by dsimp only [m, M]; linarith) (half_pos hm_pos) hM_lt
  have hC_theta : ∀ θ : Θ, |deriv g (powerFun μ f δStar θ)| ≤ C := fun θ ↦
    hC_bound _ ⟨by dsimp only [m]; linarith [csInf_le hb_below (mem_range_self θ)],
      by dsimp only [M]; exact le_csSup hb_above (mem_range_self θ)⟩
  let F : Θ₁ × Y → ℝ := fun q ↦ deriv g (powerFun μ f δStar q.1) * f q.1 q.2
  have hF_meas : Measurable F :=
    (((measurable_deriv g).comp ((hf.measurable_powerFun hδStar.measurable).comp
      measurable_subtype_coe)).comp measurable_fst).mul
      (hf.measurable_uncurry.comp (measurable_subtype_coe.prodMap measurable_id))
  have hF_prod : Integrable F (Λ₁.prod μ) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun θ ↦ ?_, ?_⟩
    · change Integrable (fun y ↦ deriv g (powerFun μ f δStar θ) * f θ y) μ
      exact (hf.integrable θ).const_mul _
    · refine (integrable_const C).mono' hF_meas.aestronglyMeasurable.norm.integral_prod_right'
        (Filter.Eventually.of_forall fun θ ↦ ?_)
      have hnorm : ∫ y, ‖F (θ, y)‖ ∂μ = |deriv g (powerFun μ f δStar θ)| := by
        have heq : (fun y ↦ ‖F (θ, y)‖) = fun y ↦ |deriv g (powerFun μ f δStar θ)| * f θ y := by
          ext y
          simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg θ y)]
        rw [heq, integral_const_mul, hf.integral_eq_one θ, mul_one]
      rw [Real.norm_eq_abs, hnorm, abs_abs]
      exact hC_theta θ
  have heq_W : (fun y ↦ ∫ θ : Θ₁, F (θ, y) ∂Λ₁) = weightedAltDensity μ f Θ₁ g Λ₁ δStar := by
    ext y; rw [weightedAltDensity_apply]
  refine ⟨heq_W ▸ hF_prod.integral_prod_right, fun δ hδ ↦ ?_⟩
  let G : Θ₁ → Y → ℝ := fun θ y ↦ δ y * F (θ, y)
  have hG_meas : Measurable (Function.uncurry G) :=
    (hδ.measurable.comp measurable_snd).mul hF_meas
  have hG_prod : Integrable (Function.uncurry G) (Λ₁.prod μ) := by
    refine hF_prod.norm.mono' hG_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (hδ.nonneg q.2)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hδ.le_one q.2)
  have hG_y : Integrable (fun y ↦ ∫ θ : Θ₁, G θ y ∂Λ₁) μ := hG_prod.integral_prod_right
  have heq_y : (fun y ↦ ∫ θ : Θ₁, G θ y ∂Λ₁) =
      fun y ↦ δ y * weightedAltDensity μ f Θ₁ g Λ₁ δStar y := by
    ext y
    dsimp only [G, F]
    rw [weightedAltDensity_apply]
    exact integral_const_mul (δ y) (fun θ : Θ₁ ↦ deriv g (powerFun μ f δStar θ) * f θ y)
  refine ⟨heq_y ▸ hG_y, ?_⟩
  have hswap : (∫ θ : Θ₁, ∫ y, G θ y ∂μ ∂Λ₁) = ∫ y, ∫ θ : Θ₁, G θ y ∂Λ₁ ∂μ :=
    integral_integral_swap hG_prod
  have hlhs : (∫ θ : Θ₁, ∫ y, G θ y ∂μ ∂Λ₁) =
      ∫ θ : Θ₁, deriv g (powerFun μ f δStar θ) * powerFun μ f δ θ ∂Λ₁ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    have heq : (fun y ↦ G θ y) =
        fun y ↦ deriv g (powerFun μ f δStar θ) * (δ y * f θ y) := by
      ext y; dsimp only [G, F]; ring
    change (∫ y, G θ y ∂μ) = deriv g (powerFun μ f δStar θ) * powerFun μ f δ θ
    rw [heq, integral_const_mul, ← powerFun_apply]
  rw [← hlhs, hswap, heq_y]

private lemma exists_kappa_ge_zero_simpleNull {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y}
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) {θ₀ : Θ} {H : Y → ℝ}
    (hH_int : Integrable H μ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {δStar : Y → ℝ} (hδStar : IsRandomizedTest δStar)
    (hcStar_pos : 0 < powerFun μ f δStar θ₀) (hcStar_le : powerFun μ f δStar θ₀ ≤ α)
    (hmax : ∀ δ : Y → ℝ, IsRandomizedTest δ → powerFun μ f δ θ₀ ≤ α →
      ∫ y, δ y * H y ∂μ ≤ ∫ y, δStar y * H y ∂μ) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ δ : Y → ℝ, IsRandomizedTest δ →
      ∫ y, δ y * (H y - κ * f θ₀ y) ∂μ ≤ ∫ y, δStar y * (H y - κ * f θ₀ y) ∂μ := by
  let S_V : ℝ → Set ℝ := fun u ↦
    {v : ℝ | ∃ δ : Y → ℝ, IsRandomizedTest δ ∧ powerFun μ f δ θ₀ = u ∧ v = ∫ y, δ y * H y ∂μ}
  let V : ℝ → ℝ := fun u ↦ sSup (S_V u)
  have hint_δH : ∀ δ : Y → ℝ, IsRandomizedTest δ → Integrable (fun y ↦ δ y * H y) μ := by
    intro δ hδ
    exact hH_int.bdd_mul hδ.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (hδ.nonneg y)]; exact hδ.le_one y)
  have hV_bdd : ∀ u : ℝ, BddAbove (S_V u) := fun u ↦ by
    refine ⟨∫ y, ‖H y‖ ∂μ, ?_⟩
    rintro v ⟨δ, hδ, _, rfl⟩
    refine integral_mono (hint_δH δ hδ) hH_int.norm fun y ↦ ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg (hδ.nonneg y), ← Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hδ.le_one y)
  have hV_ne : ∀ u ∈ Icc (0 : ℝ) 1, (S_V u).Nonempty := fun u hu ↦
    ⟨∫ y, constDecisionRule u y * H y ∂μ, constDecisionRule u,
      isRandomizedTest_constDecisionRule hu, hf.powerFun_constDecisionRule u θ₀, rfl⟩
  set cStar : ℝ := powerFun μ f δStar θ₀
  have hcStar_mem : cStar ∈ Icc (0 : ℝ) 1 := ⟨hcStar_pos.le, hcStar_le.trans hα.2.le⟩
  have hV_cStar : V cStar = ∫ y, δStar y * H y ∂μ := by
    refine le_antisymm ?_ (le_csSup (hV_bdd cStar) ⟨δStar, hδStar, rfl, rfl⟩)
    refine csSup_le (hV_ne cStar hcStar_mem) ?_
    rintro v ⟨δ, hδ, hdu, rfl⟩
    exact hmax δ hδ (hdu ▸ hcStar_le)
  have hV_le_cStar : ∀ u ∈ Ico (0 : ℝ) cStar, V u ≤ V cStar := by
    intro u hu
    rw [hV_cStar]
    refine csSup_le (hV_ne u ⟨hu.1, hu.2.le.trans hcStar_mem.2⟩) ?_
    rintro v ⟨δ, hδ, hdu, rfl⟩
    exact hmax δ hδ (hdu ▸ hu.2.le.trans hcStar_le)
  have hV_concave_secant : ∀ w ∈ Ico (0 : ℝ) cStar, ∀ u ∈ Ioc cStar 1,
      (V u - V cStar) / (u - cStar) ≤ (V cStar - V w) / (cStar - w) := by
    intro w hw u hu
    set a : ℝ := (u - cStar) / (u - w)
    set b : ℝ := (cStar - w) / (u - w)
    have huw : 0 < u - w := by linarith [hw.2, hu.1]
    have ha_pos : 0 < a := div_pos (sub_pos.mpr hu.1) huw
    have hb_pos : 0 < b := div_pos (sub_pos.mpr hw.2) huw
    have hab : a + b = 1 := by dsimp [a, b]; field_simp [huw.ne']; ring
    have ha01 : a ∈ Icc (0 : ℝ) 1 := ⟨ha_pos.le, by linarith⟩
    have hc_eq : a * w + b * u = cStar := by dsimp [a, b]; field_simp [huw.ne']; ring
    have hpair : ∀ v₁ ∈ S_V w, ∀ v₂ ∈ S_V u, a * v₁ + b * v₂ ≤ V cStar := by
      rintro v₁ ⟨δ₁, hδ₁, hd₁, rfl⟩ v₂ ⟨δ₂, hδ₂, hd₂, rfl⟩
      let δ : Y → ℝ := fun y ↦ a * δ₁ y + (1 - a) * δ₂ y
      have hδ : IsRandomizedTest δ := isRandomizedTest_affine_comb ha01 hδ₁ hδ₂
      have hδ_pow : powerFun μ f δ θ₀ = cStar := by
        have h1 : 1 - a = b := by linarith
        rw [hf.powerFun_affine_comb a hδ₁ hδ₂ θ₀, h1, hd₁, hd₂, hc_eq]
      have hδ_int : ∫ y, δ y * H y ∂μ = a * (∫ y, δ₁ y * H y ∂μ) + b * (∫ y, δ₂ y * H y ∂μ) := by
        have h1 : 1 - a = b := by linarith
        have heq : (fun y ↦ δ y * H y) =
            fun y ↦ a * (δ₁ y * H y) + b * (δ₂ y * H y) := by
          ext y; dsimp [δ]; rw [← h1]; ring
        rw [heq, integral_add ((hint_δH δ₁ hδ₁).const_mul a) ((hint_δH δ₂ hδ₂).const_mul b),
          integral_const_mul, integral_const_mul]
      rw [← hδ_int]
      exact le_csSup (hV_bdd cStar) ⟨δ, hδ, hδ_pow, rfl⟩
    have hV_comb : a * V w + b * V u ≤ V cStar := by
      have h_step1 : ∀ v₂ ∈ S_V u, a * V w + b * v₂ ≤ V cStar := by
        intro v₂ hv₂
        have hbd : V w ≤ (V cStar - b * v₂) / a := by
          refine csSup_le (hV_ne w ⟨hw.1, hw.2.le.trans hcStar_mem.2⟩) ?_
          intro v₁ hv₁
          exact (le_div_iff₀ ha_pos).mpr (by linarith [hpair v₁ hv₁ v₂ hv₂])
        linarith [(le_div_iff₀ ha_pos).mp hbd]
      have hbd2 : V u ≤ (V cStar - a * V w) / b := by
        refine csSup_le (hV_ne u ⟨hcStar_pos.le.trans hu.1.le, hu.2⟩) ?_
        intro v₂ hv₂
        exact (le_div_iff₀ hb_pos).mpr (by linarith [h_step1 v₂ hv₂])
      linarith [(le_div_iff₀ hb_pos).mp hbd2]
    have hmul : (cStar - w) * (V u - V cStar) ≤ (u - cStar) * (V cStar - V w) := by
      have h1 : (u - cStar) * V w + (cStar - w) * V u ≤ (u - w) * V cStar := by
        have h2 := mul_le_mul_of_nonneg_left hV_comb huw.le
        dsimp [a, b] at h2
        field_simp [huw.ne'] at h2
        linarith
      linarith
    rw [div_le_div_iff₀ (sub_pos.mpr hu.1) (sub_pos.mpr hw.2)]
    linarith
  let S_κ : Set ℝ := (fun w ↦ (V cStar - V w) / (cStar - w)) '' Ico (0 : ℝ) cStar
  set κ : ℝ := sInf S_κ
  have hS_ne : S_κ.Nonempty := ⟨(V cStar - V 0) / (cStar - 0), 0, ⟨le_rfl, hcStar_pos⟩, rfl⟩
  have hκ_nonneg : 0 ≤ κ := by
    refine le_csInf hS_ne ?_
    rintro _ ⟨w, hw, rfl⟩
    exact div_nonneg (sub_nonneg.mpr (hV_le_cStar w hw)) (sub_pos.mpr hw.2).le
  have hV_supergrad : ∀ u ∈ Icc (0 : ℝ) 1, V u - V cStar ≤ κ * (u - cStar) := by
    intro u hu
    rcases lt_trichotomy u cStar with hlt | rfl | hgt
    · have hκ_le : κ ≤ (V cStar - V u) / (cStar - u) :=
        csInf_le ⟨0, by rintro _ ⟨w, hw, rfl⟩; exact div_nonneg (sub_nonneg.mpr
          (hV_le_cStar w hw)) (sub_pos.mpr hw.2).le⟩ ⟨u, ⟨hu.1, hlt⟩, rfl⟩
      have h1 := (le_div_iff₀ (sub_pos.mpr hlt)).mp hκ_le
      linarith
    · simp
    · have hle_κ : (V u - V cStar) / (u - cStar) ≤ κ := by
        refine le_csInf hS_ne ?_
        rintro _ ⟨w, hw, rfl⟩
        exact hV_concave_secant w hw u ⟨hgt, hu.2⟩
      have h1 := (div_le_iff₀ (sub_pos.mpr hgt)).mp hle_κ
      linarith
  refine ⟨κ, hκ_nonneg, fun δ hδ ↦ ?_⟩
  set u : ℝ := powerFun μ f δ θ₀
  have hu_mem : u ∈ Icc (0 : ℝ) 1 := hf.powerFun_mem_Icc hδ θ₀
  have h_sup : ∫ y, δ y * H y ∂μ ≤ V u := le_csSup (hV_bdd u) ⟨δ, hδ, rfl, rfl⟩
  have h_diff : ∫ y, δ y * H y ∂μ - ∫ y, δStar y * H y ∂μ ≤ κ * (u - cStar) := by
    linarith [hV_supergrad u hu_mem]
  have hint_f0 : ∀ δ' : Y → ℝ, IsRandomizedTest δ' →
      Integrable (fun y ↦ δ' y * (κ * f θ₀ y)) μ := fun δ' hδ' ↦ by
    have heq : (fun y ↦ δ' y * (κ * f θ₀ y)) = fun y ↦ κ * (δ' y * f θ₀ y) := by ext y; ring
    rw [heq]
    exact (hf.integrable_mul_of_isRandomizedTest hδ' θ₀).const_mul κ
  have heq_sub : ∀ δ' : Y → ℝ, (fun y ↦ δ' y * (H y - κ * f θ₀ y)) =
      fun y ↦ δ' y * H y - δ' y * (κ * f θ₀ y) := fun δ' ↦ by ext y; ring
  rw [heq_sub δ, heq_sub δStar, integral_sub (hint_δH δ hδ) (hint_f0 δ hδ),
    integral_sub (hint_δH δStar hδStar) (hint_f0 δStar hδStar)]
  have hf_eq : ∀ δ' : Y → ℝ, ∫ y, δ' y * (κ * f θ₀ y) ∂μ = κ * powerFun μ f δ' θ₀ := fun δ' ↦ by
    have heq : (fun y ↦ δ' y * (κ * f θ₀ y)) = fun y ↦ κ * (δ' y * f θ₀ y) := by ext y; ring
    rw [heq, integral_const_mul, powerFun_apply]
  rw [hf_eq δ, hf_eq δStar]
  change ∫ y, δ y * H y ∂μ - κ * u ≤ ∫ y, δStar y * H y ∂μ - κ * cStar
  linarith

/-- Necessary condition for simple-null optimality: when `alwaysAcceptRule` is not optimal, any
optimal rule agrees `μ`-a.e. with a `thresholdDensityRule` at some threshold `κ ≥ 0`. -/
theorem simpleNull_eq_ae_thresholdDensityRule {Θ Y : Type*}
    [TopologicalSpace Θ] [SequentialSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    {θ₀ : Θ} {Θ₁ : Set Θ} {Λ₁ : Measure Θ₁} [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IsRegularUtility g)
    (hnot : ¬ IsOptimalSimpleNull μ f θ₀ Θ₁ g Λ₁ α alwaysAcceptRule)
    {δStar : Y → ℝ} (hopt : IsOptimalSimpleNull μ f θ₀ Θ₁ g Λ₁ α δStar) :
    ∃ (κ : ℝ) (γ : Y → ℝ), 0 ≤ κ ∧ IsRandomizedTest γ ∧
      δStar =ᵐ[μ] thresholdDensityRule (weightedAltDensity μ f Θ₁ g Λ₁ δStar) (f θ₀) κ γ := by
  have hδStar : IsRandomizedTest δStar := (isOptimalSimpleNull_iff.mp hopt).1
  have hδStar_θ₀ : powerFun μ f δStar θ₀ ≤ α := (isOptimalSimpleNull_iff.mp hopt).2.1
  obtain ⟨hIoo, _⟩ := interior_bounds_of_not_alwaysAccept hf hcont hα hopt hnot
  obtain ⟨hH_int, hfubini⟩ :=
    integrable_and_fubini_weightedAltDensity hf hcont hα hg hopt hnot
  set H : Y → ℝ := weightedAltDensity μ f Θ₁ g Λ₁ δStar
  have hmax_H : ∀ δ : Y → ℝ, IsRandomizedTest δ → powerFun μ f δ θ₀ ≤ α →
      ∫ y, δ y * H y ∂μ ≤ ∫ y, δStar y * H y ∂μ := by
    intro δ hδ hδθ₀
    have hlin := deriv_regularUtility_integral_le hf hcont hα hg hopt hnot hδ hδθ₀
    rw [(hfubini δ hδ).2, (hfubini δStar hδStar).2] at hlin
    exact hlin
  obtain ⟨κ, hκ_nn, hmax_D⟩ :=
    exists_kappa_ge_zero_simpleNull hf hH_int hα hδStar (hIoo θ₀).1 hδStar_θ₀ hmax_H
  have hH_meas : Measurable H := hf.measurable_weightedAltDensity Θ₁ g Λ₁ hδStar.measurable
  let δSharp : Y → ℝ := thresholdDensityRule H (f θ₀) κ δStar
  have hδSharp : IsRandomizedTest δSharp :=
    isRandomizedTest_thresholdDensityRule hH_meas (hf.measurable θ₀) κ hδStar
  let D : Y → ℝ := fun y ↦ H y - κ * f θ₀ y
  have h_nonneg : ∀ y : Y, 0 ≤ (δSharp y - δStar y) * D y := fun y ↦ by
    dsimp only [δSharp, D]
    rw [thresholdDensityRule_apply]
    split_ifs with hgt heq
    · exact mul_nonneg (sub_nonneg.mpr (hδStar.le_one y)) (sub_nonneg.mpr hgt.le)
    · simp [heq]
    · have hlt : H y < κ * f θ₀ y :=
        lt_of_le_of_ne (not_lt.mp hgt) heq
      exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hδStar.nonneg y)) (sub_nonpos.mpr hlt.le)
  have hD_int : Integrable D μ := hH_int.sub ((hf.integrable θ₀).const_mul κ)
  have hint_prod : ∀ δ' : Y → ℝ, IsRandomizedTest δ' →
      Integrable (fun y ↦ δ' y * D y) μ := fun δ' hδ' ↦
    hD_int.bdd_mul hδ'.measurable.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (hδ'.nonneg y)]; exact hδ'.le_one y)
  have hint_diff : Integrable (fun y ↦ (δSharp y - δStar y) * D y) μ := by
    have heq : (fun y ↦ (δSharp y - δStar y) * D y) =
        fun y ↦ δSharp y * D y - δStar y * D y := by ext y; ring
    rw [heq]
    exact (hint_prod δSharp hδSharp).sub (hint_prod δStar hδStar)
  have hint_le : ∫ y, (δSharp y - δStar y) * D y ∂μ ≤ 0 := by
    have heq : (fun y ↦ (δSharp y - δStar y) * D y) =
        fun y ↦ δSharp y * D y - δStar y * D y := by ext y; ring
    rw [heq, integral_sub (hint_prod δSharp hδSharp) (hint_prod δStar hδStar)]
    exact sub_nonpos.mpr (hmax_D δSharp hδSharp)
  have hint_zero : ∫ y, (δSharp y - δStar y) * D y ∂μ = 0 :=
    le_antisymm hint_le (integral_nonneg h_nonneg)
  have h_ae_zero : (fun y ↦ (δSharp y - δStar y) * D y) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg h_nonneg hint_diff).mp hint_zero
  refine ⟨κ, δStar, hκ_nn, hδStar, ?_⟩
  filter_upwards [h_ae_zero] with y hy
  dsimp only [Pi.zero_apply] at hy
  rcases mul_eq_zero.mp hy with hdiff | hD0
  · linarith
  · have heq : H y = κ * f θ₀ y := sub_eq_zero.mp hD0
    change δStar y = thresholdDensityRule H (f θ₀) κ δStar y
    rw [thresholdDensityRule_apply, ite_eq_right heq.not_gt, ite_eq_left heq]

/-- Existence of an everywhere-characterized optimal threshold rule for the simple-null problem
when `alwaysAcceptRule` is suboptimal. -/
theorem simpleNull_exists_thresholdDensityRule {Θ Y : Type*}
    [TopologicalSpace Θ] [SequentialSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    (θ₀ : Θ) (Θ₁ : Set Θ) (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IsRegularUtility g)
    (hnot : ¬ IsOptimalSimpleNull μ f θ₀ Θ₁ g Λ₁ α alwaysAcceptRule) :
    ∃ (δStar : Y → ℝ) (κ : ℝ) (γ : Y → ℝ),
      0 ≤ κ ∧ IsRandomizedTest γ ∧ IsOptimalSimpleNull μ f θ₀ Θ₁ g Λ₁ α δStar ∧
        ∀ y : Y, δStar y =
          thresholdDensityRule (weightedAltDensity μ f Θ₁ g Λ₁ δStar) (f θ₀) κ γ y := by
  obtain ⟨δ₀, hopt₀⟩ := exists_isOptimalSimpleNull hf hcont θ₀ Θ₁ Λ₁ hα hg
  obtain ⟨κ, γ, hκ, hγ, h_ae⟩ :=
    simpleNull_eq_ae_thresholdDensityRule hf hcont hα hg hnot hopt₀
  have hδ₀ : IsRandomizedTest δ₀ := (isOptimalSimpleNull_iff.mp hopt₀).1
  have hH_meas : Measurable (weightedAltDensity μ f Θ₁ g Λ₁ δ₀) :=
    hf.measurable_weightedAltDensity Θ₁ g Λ₁ hδ₀.measurable
  let δStar : Y → ℝ := thresholdDensityRule (weightedAltDensity μ f Θ₁ g Λ₁ δ₀) (f θ₀) κ γ
  have hδStar : IsRandomizedTest δStar :=
    isRandomizedTest_thresholdDensityRule hH_meas (hf.measurable θ₀) κ hγ
  have hpow : powerFun μ f δStar = powerFun μ f δ₀ := powerFun_congr_ae h_ae.symm
  have hopt_star : IsOptimalSimpleNull μ f θ₀ Θ₁ g Λ₁ α δStar := by
    rw [isOptimalSimpleNull_iff] at hopt₀ ⊢
    refine ⟨hδStar, ?_, fun δ hδ hδle ↦ ?_⟩
    · rw [hpow]; exact hopt₀.2.1
    · have hle := hopt₀.2.2 δ hδ hδle
      have hint_eq : (∫ θ : Θ₁, g (powerFun μ f δStar θ) ∂Λ₁) =
          ∫ θ : Θ₁, g (powerFun μ f δ₀ θ) ∂Λ₁ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
        rw [hpow]
      rwa [hint_eq]
  have hW_eq : weightedAltDensity μ f Θ₁ g Λ₁ δStar = weightedAltDensity μ f Θ₁ g Λ₁ δ₀ := by
    ext y
    simp only [weightedAltDensity_apply, hpow]
  refine ⟨δStar, κ, γ, hκ, hγ, hopt_star, fun y ↦ ?_⟩
  rw [hW_eq]

/-- When the regular utility `g` has strictly positive derivative on `(0, 1)`, `alwaysAcceptRule`
is never optimal and every optimal rule attains the exact size constraint `p(θ₀; δ*) = α`. -/
theorem simpleNull_not_optimal_alwaysAccept_and_size_eq {Θ Y : Type*}
    [TopologicalSpace Θ] [SequentialSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    (θ₀ : Θ) (Θ₁ : Set Θ) (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IsRegularUtility g)
    (hg_pos : HasPosDerivOnOpenUnit g) :
    ¬ IsOptimalSimpleNull μ f θ₀ Θ₁ g Λ₁ α alwaysAcceptRule ∧
      ∀ δStar : Y → ℝ, IsOptimalSimpleNull μ f θ₀ Θ₁ g Λ₁ α δStar →
        powerFun μ f δStar θ₀ = α := by
  have hg_mono : StrictMonoOn g (Icc 0 1) := hg.strictMonoOn_of_hasPosDeriv hg_pos
  have hnot : ¬ IsOptimalSimpleNull μ f θ₀ Θ₁ g Λ₁ α alwaysAcceptRule := by
    intro hacc
    have hopt := (isOptimalSimpleNull_iff.mp hacc).2.2
    have hle := hopt (constDecisionRule α)
      (isRandomizedTest_constDecisionRule (Ioo_subset_Icc_self hα))
      (by rw [hf.powerFun_constDecisionRule])
    simp only [powerFun_alwaysAcceptRule, hf.powerFun_constDecisionRule, integral_const,
      probReal_univ, smul_eq_mul, one_mul] at hle
    have hlt : g 0 < g α := hg_mono ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hα) hα.1
    linarith
  refine ⟨hnot, fun δStar hopt ↦ ?_⟩
  have hδStar : IsRandomizedTest δStar := (isOptimalSimpleNull_iff.mp hopt).1
  have hδStar_θ₀ : powerFun μ f δStar θ₀ ≤ α := (isOptimalSimpleNull_iff.mp hopt).2.1
  have hδStar_opt := (isOptimalSimpleNull_iff.mp hopt).2.2
  refine le_antisymm hδStar_θ₀ (le_of_not_gt fun hlt_α ↦ ?_)
  obtain ⟨hIoo, _⟩ := interior_bounds_of_not_alwaysAccept hf hcont hα hopt hnot
  set cStar : ℝ := powerFun μ f δStar θ₀
  have hcStar_lt1 : cStar < 1 := hlt_α.trans hα.2
  have h1c_pos : 0 < 1 - cStar := sub_pos.mpr hcStar_lt1
  set t : ℝ := (α - cStar) / (1 - cStar)
  have ht_pos : 0 < t := div_pos (sub_pos.mpr hlt_α) h1c_pos
  have ht_lt1 : t < 1 := (div_lt_one h1c_pos).mpr (by linarith [hα.2])
  let δTilde : Y → ℝ := fun y ↦ (1 - t) * δStar y + (1 - (1 - t)) * alwaysRejectRule y
  have hδTilde : IsRandomizedTest δTilde :=
    isRandomizedTest_affine_comb ⟨by linarith, by linarith⟩
      hδStar isRandomizedTest_alwaysRejectRule
  have hpow_eq : ∀ θ : Θ, powerFun μ f δTilde θ = (1 - t) * powerFun μ f δStar θ + t := by
    intro θ
    have h := hf.powerFun_affine_comb (1 - t) hδStar isRandomizedTest_alwaysRejectRule θ
    have hsub : 1 - (1 - t) = t := by ring
    change powerFun μ f (fun y ↦ (1 - t) * δStar y + (1 - (1 - t)) * alwaysRejectRule y) θ =
      (1 - t) * powerFun μ f δStar θ + t
    rw [h, hf.powerFun_alwaysRejectRule, hsub, mul_one]
  have hfeas : powerFun μ f δTilde θ₀ ≤ α := by
    rw [hpow_eq θ₀]
    change (1 - t) * cStar + t ≤ α
    have h1 : (1 - t) * cStar + t = α := by dsimp [t]; field_simp [h1c_pos.ne']; ring
    linarith
  have hpt_lt : ∀ θ : Θ, g (powerFun μ f δStar θ) < g (powerFun μ f δTilde θ) := fun θ ↦ by
    have h_lt : powerFun μ f δStar θ < powerFun μ f δTilde θ := by
      rw [hpow_eq θ]
      have h1 : 0 < t * (1 - powerFun μ f δStar θ) := mul_pos ht_pos (sub_pos.mpr (hIoo θ).2)
      linarith
    exact hg_mono (hf.powerFun_mem_Icc hδStar θ) (hf.powerFun_mem_Icc hδTilde θ) h_lt
  have hi1 := integrable_regularUtility_comp_powerFun hf hg Λ₁ hδStar
  have hi2 := integrable_regularUtility_comp_powerFun hf hg Λ₁ hδTilde
  have hidiff : Integrable
      (fun θ : Θ₁ ↦ g (powerFun μ f δTilde θ) - g (powerFun μ f δStar θ)) Λ₁ := hi2.sub hi1
  have hpos_int : 0 < ∫ θ : Θ₁, (g (powerFun μ f δTilde θ) - g (powerFun μ f δStar θ)) ∂Λ₁ := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun θ : Θ₁ ↦ sub_nonneg.mpr (hpt_lt θ).le) hidiff]
    have hsupp : Function.support
        (fun θ : Θ₁ ↦ g (powerFun μ f δTilde θ) - g (powerFun μ f δStar θ)) = univ := by
      ext θ
      simp only [Function.mem_support, mem_univ, iff_true]
      exact sub_ne_zero.mpr (hpt_lt θ).ne'
    rw [hsupp, measure_univ]
    exact zero_lt_one
  rw [integral_sub hi2 hi1] at hpos_int
  linarith [hδStar_opt δTilde hδTilde hfeas]

/-! ### 2. Convex Sufficient-Statistic Interval Reduction -/

/-- Repaired two-sided sufficient-statistic optimality: when every alternative density factors
through a measurable statistic `T` via a strictly convex `φ θ`, and `g` has strictly positive
derivative on `(0, 1)`, there exist `ℓ ≤ u` in `EReal` and a randomized boundary tie-breaker `γ`
such that `twoSidedStatRule T ℓ u γ` is optimal and attains exact size `α`. -/
theorem simpleNull_convex_suffStat {Θ Y : Type*}
    [TopologicalSpace Θ] [SequentialSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    (θ₀ : Θ) (Θ₁ : Set Θ) (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IsRegularUtility g)
    (hg_pos : HasPosDerivOnOpenUnit g) {T : Y → ℝ} (hT : Measurable T)
    (φ : Θ → ℝ → ℝ) (hφ_conv : ∀ θ ∈ Θ₁, StrictConvexOn ℝ univ (φ θ))
    (hφ_fac : ∀ θ ∈ Θ₁, ∀ y : Y, f θ y = φ θ (T y) * f θ₀ y) :
    ∃ (ℓ u : EReal) (γ : Y → ℝ), IsRandomizedTest γ ∧ ℓ ≤ u ∧
      IsOptimalSimpleNull μ f θ₀ Θ₁ g Λ₁ α (twoSidedStatRule T ℓ u γ) ∧
      powerFun μ f (twoSidedStatRule T ℓ u γ) θ₀ = α := by
  obtain ⟨hnot, hsize⟩ :=
    simpleNull_not_optimal_alwaysAccept_and_size_eq hf hcont θ₀ Θ₁ Λ₁ hα hg hg_pos
  obtain ⟨δStar, κ, _, _, _, hopt, hδStar_eq⟩ :=
    simpleNull_exists_thresholdDensityRule hf hcont θ₀ Θ₁ Λ₁ hα hg hnot
  have hδStar : IsRandomizedTest δStar := (isOptimalSimpleNull_iff.mp hopt).1
  have hδStar_size : powerFun μ f δStar θ₀ = α := hsize δStar hopt
  have hopt_ineq := (isOptimalSimpleNull_iff.mp hopt).2.2
  obtain ⟨hIoo, hm_pos, hm_le_M, hM_lt⟩ :=
    interior_bounds_of_not_alwaysAccept hf hcont hα hopt hnot
  set m : ℝ := sInf (range (powerFun μ f δStar))
  set M : ℝ := sSup (range (powerFun μ f δStar))
  have hb_below : BddBelow (range (powerFun μ f δStar)) :=
    ⟨0, by rintro _ ⟨θ, rfl⟩; exact hf.powerFun_nonneg hδStar θ⟩
  have hb_above : BddAbove (range (powerFun μ f δStar)) :=
    ⟨1, by rintro _ ⟨θ, rfl⟩; exact hf.powerFun_le_one hδStar θ⟩
  obtain ⟨C, _, hC_bound⟩ := deriv_regularUtility_bdd_on_Icc hg
    (show m / 2 ≤ M by dsimp only [m, M]; linarith) (half_pos hm_pos) hM_lt
  have hC_theta : ∀ θ : Θ, |deriv g (powerFun μ f δStar θ)| ≤ C := fun θ ↦
    hC_bound _ ⟨by dsimp only [m]; linarith [csInf_le hb_below (mem_range_self θ)],
      by dsimp only [M]; exact le_csSup hb_above (mem_range_self θ)⟩
  have hF_meas : Measurable (Function.uncurry fun (θ : Θ₁) (y : Y) ↦ f θ.1 y) :=
    hf.measurable_uncurry.comp (measurable_subtype_coe.prodMap measurable_id)
  have hae_int : ∀ᵐ y ∂μ, Integrable (fun θ : Θ₁ ↦ f θ.1 y) Λ₁ := by
    have hswap : (∫⁻ y, ∫⁻ θ : Θ₁, ENNReal.ofReal (f θ.1 y) ∂Λ₁ ∂μ) =
        ∫⁻ θ : Θ₁, ∫⁻ y, ENNReal.ofReal (f θ.1 y) ∂μ ∂Λ₁ :=
      (lintegral_lintegral_swap hF_meas.ennreal_ofReal.aemeasurable).symm
    have hinner : ∀ θ : Θ₁, ∫⁻ y, ENNReal.ofReal (f θ.1 y) ∂μ = 1 := fun θ ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hf.integrable θ.1)
          (Filter.Eventually.of_forall (hf.nonneg θ.1)),
        hf.integral_eq_one θ.1, ENNReal.ofReal_one]
    have hlt_top : ∫⁻ y, ∫⁻ θ : Θ₁, ENNReal.ofReal (f θ.1 y) ∂Λ₁ ∂μ ≠ ⊤ := by
      rw [hswap]
      simp_rw [hinner]
      rw [lintegral_const, measure_univ, one_mul]
      exact ENNReal.one_ne_top
    have hae_lt : ∀ᵐ y ∂μ, ∫⁻ θ : Θ₁, ENNReal.ofReal (f θ.1 y) ∂Λ₁ < ⊤ :=
      ae_lt_top hF_meas.ennreal_ofReal.lintegral_prod_left hlt_top
    filter_upwards [hae_lt] with y hy
    refine ⟨hF_meas.of_uncurry_right.aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun θ : Θ₁ ↦ hf.nonneg θ.1 y)).mpr hy
  let Y₀ : Set Y := {y : Y | 0 < f θ₀ y ∧ Integrable (fun θ : Θ₁ ↦ f θ.1 y) Λ₁}
  let S : Set ℝ := T '' Y₀
  have hΨ_int : ∀ z ∈ S,
      Integrable (fun θ : Θ₁ ↦ deriv g (powerFun μ f δStar θ) * φ θ z) Λ₁ := by
    rintro z ⟨y, hy, rfl⟩
    have hφ_int_z : Integrable (fun θ : Θ₁ ↦ φ θ (T y)) Λ₁ := by
      have heq : (fun θ : Θ₁ ↦ φ θ (T y)) = fun θ : Θ₁ ↦ f θ.1 y / f θ₀ y := by
        ext θ; rw [hφ_fac θ θ.2 y, mul_div_cancel_right₀ _ hy.1.ne']
      rw [heq]
      exact hy.2.div_const (f θ₀ y)
    have hm_d : Measurable (fun θ : Θ₁ ↦ deriv g (powerFun μ f δStar θ)) :=
      (measurable_deriv g).comp ((hf.measurable_powerFun hδStar.measurable).comp
        measurable_subtype_coe)
    have hbdd : ∀ᵐ θ : Θ₁ ∂Λ₁, ‖deriv g (powerFun μ f δStar θ)‖ ≤ C :=
      Filter.Eventually.of_forall fun θ ↦ by rw [Real.norm_eq_abs]; exact hC_theta θ
    exact hφ_int_z.bdd_mul hm_d.aestronglyMeasurable hbdd
  let Ψ : ℝ → ℝ := fun z ↦ ∫ θ : Θ₁, deriv g (powerFun μ f δStar θ) * φ θ z ∂Λ₁
  let ψ : ℝ → ℝ := fun z ↦ Ψ z - κ
  have hψ_sqc : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ x₃ ∈ S,
      x₁ < x₂ → x₂ < x₃ → ψ x₂ < max (ψ x₁) (ψ x₃) := by
    intro x₁ hx₁ x₂ hx₂ x₃ hx₃ h₁₂ h₂₃
    have h₁₃ : 0 < x₃ - x₁ := sub_pos.mpr (h₁₂.trans h₂₃)
    set a : ℝ := (x₃ - x₂) / (x₃ - x₁)
    set b : ℝ := (x₂ - x₁) / (x₃ - x₁)
    have ha : 0 < a := div_pos (sub_pos.mpr h₂₃) h₁₃
    have hb : 0 < b := div_pos (sub_pos.mpr h₁₂) h₁₃
    have hab : a + b = 1 := by dsimp [a, b]; field_simp [h₁₃.ne']; ring
    have hmid : a * x₁ + b * x₃ = x₂ := by dsimp [a, b]; field_simp [h₁₃.ne']; ring
    let Δ : Θ₁ → ℝ := fun θ ↦
      a * (deriv g (powerFun μ f δStar θ) * φ θ x₁) +
        b * (deriv g (powerFun μ f δStar θ) * φ θ x₃) -
        deriv g (powerFun μ f δStar θ) * φ θ x₂
    have h1 := ((hΨ_int x₁ hx₁).const_mul a).add ((hΨ_int x₃ hx₃).const_mul b)
    have hΔ_pos : ∀ θ : Θ₁, 0 < Δ θ := fun θ ↦ by
      have hdg : 0 < deriv g (powerFun μ f δStar θ) :=
        hasPosDerivOnOpenUnit_iff.mp hg_pos _ (hIoo θ)
      have hlt : φ θ x₂ < a * φ θ x₁ + b * φ θ x₃ := by
        rw [← hmid]
        simpa [smul_eq_mul] using
          (hφ_conv θ θ.2).2 (mem_univ x₁) (mem_univ x₃) (h₁₂.trans h₂₃).ne ha hb hab
      have hfac : Δ θ = deriv g (powerFun μ f δStar θ) *
          (a * φ θ x₁ + b * φ θ x₃ - φ θ x₂) := by dsimp only [Δ]; ring
      rw [hfac]
      exact mul_pos hdg (sub_pos.mpr hlt)
    have hpos_int : 0 < ∫ θ : Θ₁, Δ θ ∂Λ₁ := by
      rw [integral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun θ : Θ₁ ↦ (hΔ_pos θ).le) (h1.sub (hΨ_int x₂ hx₂))]
      have hsupp : Function.support Δ = univ := by
        ext θ
        simp only [Function.mem_support, mem_univ, iff_true]
        exact (hΔ_pos θ).ne'
      rw [hsupp, measure_univ]
      exact zero_lt_one
    have hsub := integral_sub h1 (hΨ_int x₂ hx₂)
    have hadd := integral_add ((hΨ_int x₁ hx₁).const_mul a) ((hΨ_int x₃ hx₃).const_mul b)
    dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
    have heq : ∫ θ : Θ₁, Δ θ ∂Λ₁ = a * Ψ x₁ + b * Ψ x₃ - Ψ x₂ := by
      change (∫ θ : Θ₁, (a * (deriv g (powerFun μ f δStar θ) * φ θ x₁) +
          b * (deriv g (powerFun μ f δStar θ) * φ θ x₃)) -
          deriv g (powerFun μ f δStar θ) * φ θ x₂ ∂Λ₁) = _
      rw [hsub, hadd, integral_const_mul, integral_const_mul]
    rw [heq, sub_pos] at hpos_int
    have hle : a * Ψ x₁ + b * Ψ x₃ ≤ max (Ψ x₁) (Ψ x₃) := by
      have h_add := add_le_add (mul_le_mul_of_nonneg_left (le_max_left (Ψ x₁) (Ψ x₃)) ha.le)
        (mul_le_mul_of_nonneg_left (le_max_right (Ψ x₁) (Ψ x₃)) hb.le)
      linarith [show a * max (Ψ x₁) (Ψ x₃) + b * max (Ψ x₁) (Ψ x₃) =
        (a + b) * max (Ψ x₁) (Ψ x₃) by ring, show (a + b) * max (Ψ x₁) (Ψ x₃) =
        max (Ψ x₁) (Ψ x₃) by rw [hab, one_mul]]
    have hlt' : Ψ x₂ < max (Ψ x₁) (Ψ x₃) := hpos_int.trans_le hle
    dsimp only [ψ]
    rcases le_total (Ψ x₁) (Ψ x₃) with h13 | h31
    · rw [max_eq_right h13] at hlt'
      exact (sub_lt_sub_right hlt' κ).trans_le (le_max_right _ _)
    · rw [max_eq_left h31] at hlt'
      exact (sub_lt_sub_right hlt' κ).trans_le (le_max_left _ _)
  have hH_eq : ∀ y : Y,
      weightedAltDensity μ f Θ₁ g Λ₁ δStar y = Ψ (T y) * f θ₀ y := fun y ↦ by
    rw [weightedAltDensity_apply]
    have heq : (fun θ : Θ₁ ↦ deriv g (powerFun μ f δStar θ) * f θ y) =
        fun θ : Θ₁ ↦ (deriv g (powerFun μ f δStar θ) * φ θ (T y)) * f θ₀ y := by
      ext θ; rw [hφ_fac θ θ.2 y, mul_assoc]
    rw [heq, integral_mul_const]
  let J : Set ℝ := {z ∈ S | ψ z ≤ 0}
  have hJ_ne : J.Nonempty := by
    by_contra h_empty
    rw [not_nonempty_iff_eq_empty] at h_empty
    have hpos_S : ∀ z ∈ S, 0 < ψ z := fun z hz ↦ by
      by_contra hle
      push Not at hle
      have : z ∈ J := ⟨hz, hle⟩
      rw [h_empty] at this
      exact this
    have hae_mul : ∀ᵐ y ∂μ, δStar y * f θ₀ y = f θ₀ y := by
      filter_upwards [hae_int] with y hy_int
      rcases le_or_gt (f θ₀ y) 0 with hle | hpos_y
      · simp [le_antisymm hle (hf.nonneg θ₀ y)]
      · have hκ_lt : κ * f θ₀ y < weightedAltDensity μ f Θ₁ g Λ₁ δStar y := by
          rw [hH_eq y]
          exact mul_lt_mul_of_pos_right (sub_pos.mp (hpos_S (T y) ⟨y, ⟨hpos_y, hy_int⟩, rfl⟩))
            hpos_y
        rw [hδStar_eq y, thresholdDensityRule_apply, ite_eq_left hκ_lt, one_mul]
    have hpow1 : powerFun μ f δStar θ₀ = 1 := by
      rw [powerFun_apply, integral_congr_ae hae_mul]
      exact hf.integral_eq_one θ₀
    linarith [hα.2, hδStar_size]
  let ℓ : EReal := sInf ((fun x : ℝ ↦ (x : EReal)) '' J)
  let u : EReal := sSup ((fun x : ℝ ↦ (x : EReal)) '' J)
  have hℓu : ℓ ≤ u := by
    obtain ⟨x₀, hx₀⟩ := hJ_ne
    exact le_trans (sInf_le ⟨x₀, hx₀, rfl⟩) (le_sSup ⟨x₀, hx₀, rfl⟩)
  have hmatch_Y₀ : ∀ y ∈ Y₀, twoSidedStatRule T ℓ u δStar y = δStar y := fun y hy ↦ by
    have hTy_S : T y ∈ S := ⟨y, hy, rfl⟩
    rw [twoSidedStatRule_apply]
    by_cases hout : u < (T y : EReal) ∨ (T y : EReal) < ℓ
    · rw [ite_eq_left hout]
      have hTy_not_J : T y ∉ J := fun hJ ↦ by
        have hmem : (T y : EReal) ∈ (fun x : ℝ ↦ (x : EReal)) '' J := ⟨T y, hJ, rfl⟩
        rcases hout with hu | hℓ
        · exact (not_le_of_gt hu) (le_sSup hmem)
        · exact (not_le_of_gt hℓ) (sInf_le hmem)
      have hψ_pos : 0 < ψ (T y) := by
        by_contra hle
        push Not at hle
        exact hTy_not_J ⟨hTy_S, hle⟩
      have hκ_lt : κ * f θ₀ y < weightedAltDensity μ f Θ₁ g Λ₁ δStar y := by
        rw [hH_eq y]
        exact mul_lt_mul_of_pos_right (sub_pos.mp hψ_pos) hy.1
      rw [hδStar_eq y, thresholdDensityRule_apply, ite_eq_left hκ_lt]
    · rw [ite_eq_right hout]
      by_cases hbd : (T y : EReal) = ℓ ∨ (T y : EReal) = u
      · rw [ite_eq_left hbd]
      · rw [ite_eq_right hbd]
        have hℓ_lt : ℓ < (T y : EReal) := lt_of_le_of_ne
          (not_lt.mp fun h ↦ hout (Or.inr h)) fun h ↦ hbd (Or.inl h.symm)
        have hlt_u : (T y : EReal) < u := lt_of_le_of_ne
          (not_lt.mp fun h ↦ hout (Or.inl h)) fun h ↦ hbd (Or.inr h)
        obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hx₁_lt⟩ := sInf_lt_iff.mp hℓ_lt
        obtain ⟨_, ⟨x₃, hx₃, rfl⟩, hlt_x₃⟩ := lt_sSup_iff.mp hlt_u
        have hψ_neg : ψ (T y) < 0 :=
          (hψ_sqc x₁ hx₁.1 (T y) hTy_S x₃ hx₃.1
            (EReal.coe_lt_coe_iff.mp hx₁_lt) (EReal.coe_lt_coe_iff.mp hlt_x₃)).trans_le
            (max_le hx₁.2 hx₃.2)
        have hH_lt : weightedAltDensity μ f Θ₁ g Λ₁ δStar y < κ * f θ₀ y := by
          rw [hH_eq y]
          exact mul_lt_mul_of_pos_right (sub_neg.mp hψ_neg) hy.1
        rw [hδStar_eq y, thresholdDensityRule_apply,
          ite_eq_right (not_lt_of_gt hH_lt), ite_eq_right hH_lt.ne]
  have hae_zero : ∀ θ : Θ, ∀ᵐ y ∂μ, f θ₀ y = 0 → f θ y = 0 := fun θ ↦ by
    let Z : Set Y := {y | f θ₀ y = 0}
    have hZ_meas : MeasurableSet Z := (hf.measurable θ₀) (measurableSet_singleton 0)
    have hZ0 : obsMeasure μ f θ₀ Z = 0 := by
      rw [obsMeasure_apply, withDensity_apply _ hZ_meas,
        lintegral_eq_zero_iff' ((hf.measurable θ₀).ennreal_ofReal.aemeasurable.restrict)]
      exact (ae_restrict_iff' hZ_meas).mpr (Filter.Eventually.of_forall fun y hy ↦ by
        simp [mem_ofPred_eq.mp hy])
    have hZθ : obsMeasure μ f θ Z = 0 := hcont.absCont θ θ₀ hZ0
    rw [obsMeasure_apply, withDensity_apply _ hZ_meas,
      lintegral_eq_zero_iff' ((hf.measurable θ).ennreal_ofReal.aemeasurable.restrict)] at hZθ
    have hZθ' := (ae_restrict_iff' hZ_meas).mp hZθ
    filter_upwards [hZθ'] with y hy hy0
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (hy hy0)) (hf.nonneg θ y)
  have hpow_eq : powerFun μ f (twoSidedStatRule T ℓ u δStar) = powerFun μ f δStar := by
    ext θ; rw [powerFun_apply, powerFun_apply]; refine integral_congr_ae ?_
    filter_upwards [hae_zero θ, hae_int] with y hy hy_int
    rcases le_or_gt (f θ₀ y) 0 with hle | hpos_y
    · simp [hy (le_antisymm hle (hf.nonneg θ₀ y))]
    · rw [hmatch_Y₀ y ⟨hpos_y, hy_int⟩]
  refine ⟨ℓ, u, δStar, hδStar, hℓu, ?_, by rw [hpow_eq, hδStar_size]⟩
  rw [isOptimalSimpleNull_iff]
  refine ⟨isRandomizedTest_twoSidedStatRule hT ℓ u hδStar, by rw [hpow_eq, hδStar_size],
    fun δ hδ hδθ₀ ↦ ?_⟩
  have hle := hopt_ineq δ hδ hδθ₀
  have hrhs : (∫ θ : Θ₁, g (powerFun μ f (twoSidedStatRule T ℓ u δStar) θ) ∂Λ₁) =
      ∫ θ : Θ₁, g (powerFun μ f δStar θ) ∂Λ₁ :=
    integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by dsimp only; rw [hpow_eq])
  exact hle.trans_eq hrhs.symm

/-- Two-sided sufficient-statistic optimality derived from explicit likelihood ratios
`f θ y / f θ₀ y = φ θ (T y)` when `f θ₀` is strictly positive everywhere. -/
theorem simpleNull_convex_suffStat_of_div {Θ Y : Type*}
    [TopologicalSpace Θ] [SequentialSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    (θ₀ : Θ) (Θ₁ : Set Θ) (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IsRegularUtility g)
    (hg_pos : HasPosDerivOnOpenUnit g) {T : Y → ℝ} (hT : Measurable T)
    (φ : Θ → ℝ → ℝ) (hφ_conv : ∀ θ ∈ Θ₁, StrictConvexOn ℝ univ (φ θ))
    (hf₀_pos : ∀ y : Y, 0 < f θ₀ y)
    (hφ_div : ∀ θ ∈ Θ₁, ∀ y : Y, f θ y / f θ₀ y = φ θ (T y)) :
    ∃ (ℓ u : EReal) (γ : Y → ℝ), IsRandomizedTest γ ∧ ℓ ≤ u ∧
      IsOptimalSimpleNull μ f θ₀ Θ₁ g Λ₁ α (twoSidedStatRule T ℓ u γ) ∧
      powerFun μ f (twoSidedStatRule T ℓ u γ) θ₀ = α :=
  simpleNull_convex_suffStat hf hcont θ₀ Θ₁ Λ₁ hα hg hg_pos hT φ hφ_conv
    (fun θ hθ y ↦ by rw [← hφ_div θ hθ y, div_mul_cancel₀ _ (hf₀_pos y).ne'])

/-- Deterministic strict-interval sufficient-statistic optimality: when `T` has no point masses
under `μ`, the optimal rule simplifies to the deterministic test `detTwoSidedStatRule T ℓ u`
with strict inequalities `ℓ < u`. -/
theorem simpleNull_convex_suffStat_det {Θ Y : Type*}
    [TopologicalSpace Θ] [SequentialSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (hcont : HasTVContinuousMutuallyAbsCont μ f)
    (θ₀ : Θ) (Θ₁ : Set Θ) (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IsRegularUtility g)
    (hg_pos : HasPosDerivOnOpenUnit g) {T : Y → ℝ} (hT : Measurable T)
    (hT_atomless : ∀ c : ℝ, μ {y | T y = c} = 0)
    (φ : Θ → ℝ → ℝ) (hφ_conv : ∀ θ ∈ Θ₁, StrictConvexOn ℝ univ (φ θ))
    (hφ_fac : ∀ θ ∈ Θ₁, ∀ y : Y, f θ y = φ θ (T y) * f θ₀ y) :
    ∃ ℓ u : EReal, ℓ < u ∧
      IsOptimalSimpleNull μ f θ₀ Θ₁ g Λ₁ α (detTwoSidedStatRule T ℓ u) ∧
      powerFun μ f (detTwoSidedStatRule T ℓ u) θ₀ = α := by
  obtain ⟨ℓ, u, γ, hγ, hℓu, hopt, hsize⟩ :=
    simpleNull_convex_suffStat hf hcont θ₀ Θ₁ Λ₁ hα hg hg_pos hT φ hφ_conv hφ_fac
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
    have hpow1 : powerFun μ f (twoSidedStatRule T ℓ ℓ γ) θ₀ = 1 := by
      rw [powerFun_congr_ae hae_one, hf.powerFun_alwaysRejectRule]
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
  rw [isOptimalSimpleNull_iff] at hopt ⊢
  refine ⟨isRandomizedTest_detTwoSidedStatRule hT ℓ u, by rw [hpow_eq]; exact hopt.2.1,
    fun δ hδ hδθ₀ ↦ ?_⟩
  have hle := hopt.2.2 δ hδ hδθ₀
  have hrhs : (∫ θ : Θ₁, g (powerFun μ f (detTwoSidedStatRule T ℓ u) θ) ∂Λ₁) =
      ∫ θ : Θ₁, g (powerFun μ f (twoSidedStatRule T ℓ u γ) θ) ∂Λ₁ :=
    integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by dsimp only; rw [hpow_eq])
  exact hle.trans_eq hrhs.symm

end Papers.arxiv_2505_17851
