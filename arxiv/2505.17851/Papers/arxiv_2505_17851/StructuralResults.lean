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

public import PaperLib.Analysis.LocallyConvex.BishopPhelps
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Topology.Sequences
public import Papers.arxiv_2505_17851.Defs

import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
import PaperLib.Probability.Decision.WeakCompactness
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Structural Properties of Power Functions and Generalized Bayes Realization

This module formalizes Section III and Appendices A–B of the paper under standard Lean axioms:

1. **Dominated Continuity Sufficient Condition**: `hasTVContinuousMutuallyAbsCont_of_dominated`
   derives `HasTVContinuousMutuallyAbsCont` from a.e. parameter continuity, an integrable
   envelope, and a.e. common support.
2. **Structural Properties of the Power Set `𝒫`**:
   - Continuity of every power function `powerFun μ f δ` (`IsDensityFamily.continuous_powerFun`)
     and identification `(↑) '' powerSetContinuous μ f = powerSet μ f`
     (`IsDensityFamily.image_coe_powerSetContinuous`).
   - Convexity (`IsDensityFamily.convex_powerSet`, `IsDensityFamily.convex_powerSetContinuous`)
     and compactness/closedness in `C(Θ, ℝ)` (`IsDensityFamily.isCompact_powerSetContinuous`,
     `IsDensityFamily.isClosed_powerSetContinuous`).
   - Empty interior when `Θ ⊆ ℝ^{d₁}` contains a nonempty open set `U` on which `f_θ(y)` is
     smoothly dominated (`interior_powerSetContinuous_eq_empty`).
   - Strict interior bounds `0 < inf p ≤ sup p < 1` whenever `p(θ') ∈ (0, 1)` at some `θ'`
     (`sInf_pos_and_sSup_lt_one_of_mem_Ioo`), plus boundary constants
     `eq_zero_of_exists_eq_zero` and `eq_one_of_exists_eq_one`.
3. **Generalized Bayes Rules**: Fubini identity `integral_powerFun_signedMeasure`, necessary and
   sufficient characterization of optimizers for nonzero `ν⁺, ν⁻`
   (`isOptimal_signedMeasure_iff_ae_eq_genBayesRule`), and degenerate zero-part cases
   (`isOptimal_signedMeasure_of_negPart_eq_zero`, `isOptimal_signedMeasure_of_posPart_eq_zero`).
4. **Support Points and Repaired General Realization**: equivalence with `Convex.IsSupportPoint`
   via the signed Riesz–Markov isomorphism (`isSupportPointSignedMeasure_iff_isSupportPoint`),
   Bishop–Phelps uniform density of signed-measure support points
   (`dense_isSupportPointSignedMeasure_of_interior_eq_empty`) and exact finite-space realization
   (`isSupportPointSignedMeasure_of_finite`), plus the sharp repaired realization and uniform
   density theorems for generalized Bayes rules
   (`realized_by_genBayesRule_of_isSupportPointSignedMeasure`, `realized_by_genBayesRule_of_finite`,
   `dense_genBayesRule_powerSetContinuous`) and their deterministic counterparts under
   zero-probability boundaries.

## Source correspondence

Corresponds to `arXiv_SongDulekGezici.tex` (`arXiv:2505.17851v1`):
- `\label{remark:1_2}` — `hasTVContinuousMutuallyAbsCont_of_dominated`
- `\label{lemma:structural}` (parts 1–4) — `IsDensityFamily.continuous_powerFun`,
  `IsDensityFamily.image_coe_powerSetContinuous`, `IsDensityFamily.convex_powerSetContinuous`,
  `IsDensityFamily.isCompact_powerSetContinuous`, `interior_powerSetContinuous_eq_empty`,
  `sInf_pos_and_sSup_lt_one_of_mem_Ioo`, `eq_zero_of_exists_eq_zero`, `eq_one_of_exists_eq_one`
- `\label{lemma:Bayes_rule}` — `integral_powerFun_signedMeasure`,
  `isOptimal_signedMeasure_iff_ae_eq_genBayesRule`
- `\label{remark:zero}` — `isOptimal_signedMeasure_of_negPart_eq_zero`,
  `isOptimal_signedMeasure_of_posPart_eq_zero`
- `\label{lemma:C_support}`, `\label{cor:general_case}` —
  `isSupportPointSignedMeasure_iff_isSupportPoint`,
  `dense_isSupportPointSignedMeasure_of_interior_eq_empty`, `isSupportPointSignedMeasure_of_finite`,
  `realized_by_genBayesRule_of_isSupportPointSignedMeasure`, `realized_by_genBayesRule_of_finite`,
  `dense_genBayesRule_powerSetContinuous`,
  `realized_by_detGenBayesRule_of_isSupportPointSignedMeasure`,
  `realized_by_detGenBayesRule_of_finite`, `dense_detGenBayesRule_powerSetContinuous`
-/

public section

namespace Papers.arxiv_2505_17851

open MeasureTheory ProbabilityTheory Set Filter Topology

/-! ### 1. Dominated Continuity Sufficient Condition -/

private lemma absCont_obsMeasure_of_ae_zero_iff {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f)
    (hzero : ∀ θ θ' : Θ, ∀ᵐ y ∂μ, f θ y = 0 ↔ f θ' y = 0) (θ θ' : Θ) :
    obsMeasure μ f θ ≪ obsMeasure μ f θ' := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
  have hmeas : obsMeasure μ f θ' (toMeasurable (obsMeasure μ f θ') s) = 0 := by
    rw [measure_toMeasurable, hs0]
  set t := toMeasurable (obsMeasure μ f θ') s
  have ht_meas : MeasurableSet t := measurableSet_toMeasurable _ _
  rw [obsMeasure_apply, withDensity_apply _ ht_meas] at hmeas
  have h_ae_zero : ∀ᵐ y ∂(μ.restrict t), ENNReal.ofReal (f θ' y) = 0 :=
    (lintegral_eq_zero_iff' ((ENNReal.measurable_ofReal.comp (hf.measurable θ')).aemeasurable)).mp
      hmeas
  rw [ae_restrict_iff' ht_meas] at h_ae_zero
  have h_ae_θ : ∀ᵐ y ∂(μ.restrict t), ENNReal.ofReal (f θ y) = 0 := by
    rw [ae_restrict_iff' ht_meas]
    filter_upwards [h_ae_zero, hzero θ θ'] with y hy hiff hyt
    have hle : f θ' y ≤ 0 := ENNReal.ofReal_eq_zero.mp (hy hyt)
    have heq' : f θ' y = 0 := le_antisymm hle (hf.nonneg θ' y)
    have heq : f θ y = 0 := hiff.mpr heq'
    simp [heq]
  have ht0 : obsMeasure μ f θ t = 0 := by
    rw [obsMeasure_apply, withDensity_apply _ ht_meas]
    exact lintegral_eq_zero_of_ae_eq_zero h_ae_θ
  exact measure_mono_null (subset_toMeasurable (obsMeasure μ f θ') s) ht0

/-- Sufficient dominated-convergence criterion for `HasTVContinuousMutuallyAbsCont`. -/
theorem hasTVContinuousMutuallyAbsCont_of_dominated {Θ Y : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    (hcont : ∀ᵐ y ∂μ, Continuous (fun θ ↦ f θ y))
    {F : Y → ℝ} (hF_int : Integrable F μ)
    (hF_bound : ∀ᵐ y ∂μ, ∀ θ : Θ, |f θ y| ≤ F y)
    (hzero : ∀ θ θ' : Θ, ∀ᵐ y ∂μ, f θ y = 0 ↔ f θ' y = 0) :
    HasTVContinuousMutuallyAbsCont μ f := by
  rw [hasTVContinuousMutuallyAbsCont_iff]
  refine ⟨fun θs θ hθ ↦ ?_, fun θ θ' ↦ absCont_obsMeasure_of_ae_zero_iff hf hzero θ θ'⟩
  have hlim : (0 : ℝ) = ∫ y, (0 : ℝ) ∂μ := (integral_zero _ _).symm
  rw [hlim]
  refine tendsto_integral_of_dominated_convergence (fun y ↦ 2 * F y)
    (fun n ↦ continuous_abs.comp_aestronglyMeasurable
      ((hf.measurable (θs n)).sub (hf.measurable θ)).aestronglyMeasurable)
    (hF_int.const_mul 2) (fun n ↦ ?_) ?_
  · filter_upwards [hF_bound] with y hy
    rw [Real.norm_eq_abs, abs_abs]
    calc |f (θs n) y - f θ y|
      _ ≤ |f (θs n) y| + |f θ y| := abs_sub _ _
      _ ≤ F y + F y := add_le_add (hy (θs n)) (hy θ)
      _ = 2 * F y := by ring
  · filter_upwards [hcont] with y hy
    have htend : Tendsto (fun n ↦ f (θs n) y) atTop (𝓝 (f θ y)) := (hy.tendsto θ).comp hθ
    simpa [sub_self, abs_zero] using (htend.sub (tendsto_const_nhds (x := f θ y))).abs

/-! ### 2. Structural Properties of the Power Set `𝒫` -/

private lemma abs_powerFun_sub_le {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    {δ : Y → ℝ} (hδ : IsRandomizedTest δ) (θ₁ θ₂ : Θ) :
    |powerFun μ f δ θ₁ - powerFun μ f δ θ₂| ≤ ∫ y, |f θ₁ y - f θ₂ y| ∂μ := by
  rw [powerFun_apply, powerFun_apply,
    ← integral_sub (hf.integrable_mul_of_isRandomizedTest hδ θ₁)
      (hf.integrable_mul_of_isRandomizedTest hδ θ₂)]
  have hsub : (fun y ↦ δ y * f θ₁ y - δ y * f θ₂ y) =
      fun y ↦ δ y * (f θ₁ y - f θ₂ y) := funext fun y ↦ (mul_sub _ _ _).symm
  rw [hsub]
  have hint_l : Integrable (fun y ↦ |δ y * (f θ₁ y - f θ₂ y)|) μ :=
    (((hf.integrable_mul_of_isRandomizedTest hδ θ₁).sub
      (hf.integrable_mul_of_isRandomizedTest hδ θ₂)).congr
      (Filter.Eventually.of_forall fun y ↦ by
        dsimp only [Pi.sub_apply]; exact (mul_sub _ _ _).symm)).abs
  have hint_r : Integrable (fun y ↦ |f θ₁ y - f θ₂ y|) μ :=
    ((hf.integrable θ₁).sub (hf.integrable θ₂)).abs.congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply])
  refine abs_integral_le_integral_abs.trans (integral_mono hint_l hint_r fun y ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hδ.nonneg y)]
  exact mul_le_of_le_one_left (abs_nonneg _) (hδ.le_one y)

/-- Under total-variation continuity, every randomized test has a continuous power function. -/
theorem IsDensityFamily.continuous_powerFun {Θ Y : Type*}
    [TopologicalSpace Θ] [SequentialSpace Θ] [MeasurableSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    (hcont : HasTVContinuousMutuallyAbsCont μ f) {δ : Y → ℝ} (hδ : IsRandomizedTest δ) :
    Continuous (powerFun μ f δ) := by
  refine SeqContinuous.continuous fun θs θ hθ ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hcont.tendsto_l1 hθ)
  simpa [Real.norm_eq_abs] using abs_powerFun_sub_le hf hδ (θs n) θ

/-- Under total-variation continuity, coercing `powerSetContinuous μ f` to `Θ → ℝ` recovers
`powerSet μ f`. -/
theorem IsDensityFamily.image_coe_powerSetContinuous {Θ Y : Type*}
    [TopologicalSpace Θ] [SequentialSpace Θ] [MeasurableSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    (hcont : HasTVContinuousMutuallyAbsCont μ f) :
    ((↑) : C(Θ, ℝ) → (Θ → ℝ)) '' powerSetContinuous μ f = powerSet μ f := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩; exact mem_powerSetContinuous_iff_coe.mp hq
  · intro hp
    rw [mem_powerSet_iff] at hp
    rcases hp with ⟨δ, hδ, rfl⟩
    exact ⟨⟨powerFun μ f δ, hf.continuous_powerFun hcont hδ⟩,
      mem_powerSetContinuous_iff.mpr ⟨δ, hδ, rfl⟩, rfl⟩

/-- The set `powerSet μ f` of all realizable power functions is convex. -/
theorem IsDensityFamily.convex_powerSet {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) :
    Convex ℝ (powerSet μ f) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rcases mem_powerSet_iff.mp hp₁ with ⟨δ₁, hδ₁, rfl⟩
  rcases mem_powerSet_iff.mp hp₂ with ⟨δ₂, hδ₂, rfl⟩
  have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
  have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab ▸ le_add_of_nonneg_right hb⟩
  refine mem_powerSet_iff.mpr ⟨fun y ↦ a * δ₁ y + (1 - a) * δ₂ y,
    isRandomizedTest_affine_comb ha_mem hδ₁ hδ₂, ?_⟩
  ext θ
  dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hb_eq, hf.powerFun_affine_comb a hδ₁ hδ₂ θ]

/-- The set `powerSetContinuous μ f` of realizable continuous power functions is convex in
`C(Θ, ℝ)`. -/
theorem IsDensityFamily.convex_powerSetContinuous {Θ Y : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) :
    Convex ℝ (powerSetContinuous μ f) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [mem_powerSetContinuous_iff_coe] at hp₁ hp₂ ⊢
  exact hf.convex_powerSet hp₁ hp₂ ha hb hab

private lemma continuous_l1_dist_density {Θ Y : Type*}
    [TopologicalSpace Θ] [SequentialSpace Θ] [MeasurableSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    (hcont : HasTVContinuousMutuallyAbsCont μ f) (θ : Θ) :
    Continuous (fun θ' : Θ ↦ ∫ y, |f θ' y - f θ y| ∂μ) := by
  refine SeqContinuous.continuous fun θs θ₀ hθ ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hcont.tendsto_l1 hθ)
  have h1 : Integrable (fun y ↦ |f (θs n) y - f θ y|) μ :=
    ((hf.integrable (θs n)).sub (hf.integrable θ)).abs.congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply])
  have h2 : Integrable (fun y ↦ |f θ₀ y - f θ y|) μ :=
    ((hf.integrable θ₀).sub (hf.integrable θ)).abs.congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply])
  have h3 : Integrable (fun y ↦ |f (θs n) y - f θ₀ y|) μ :=
    ((hf.integrable (θs n)).sub (hf.integrable θ₀)).abs.congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply])
  have h12 : Integrable (fun y ↦ |(|f (θs n) y - f θ y| - |f θ₀ y - f θ y|)|) μ :=
    (h1.sub h2).abs.congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply])
  rw [Real.norm_eq_abs, Function.comp_apply, ← integral_sub h1 h2]
  refine abs_integral_le_integral_abs.trans (integral_mono h12 h3 fun y ↦ ?_)
  calc |(|f (θs n) y - f θ y| - |f θ₀ y - f θ y|)|
    _ ≤ |(f (θs n) y - f θ y) - (f θ₀ y - f θ y)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |f (θs n) y - f θ₀ y| := by ring_nf

private lemma tendsto_uniform_powerFun_of_pointwise {Θ Y : Type*}
    [TopologicalSpace Θ] [SequentialSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    (hcont : HasTVContinuousMutuallyAbsCont μ f)
    {δs : ℕ → Y → ℝ} (hδs : ∀ n, IsRandomizedTest (δs n))
    {p₀ : Θ → ℝ} (hp₀ : Continuous p₀)
    (hpt : ∀ θ : Θ, Tendsto (fun n ↦ powerFun μ f (δs n) θ) atTop (𝓝 (p₀ θ))) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ θ : Θ, |powerFun μ f (δs n) θ - p₀ θ| < ε := by
  intro ε hε
  let V : Θ → Set Θ := fun θ₀ ↦
    {θ : Θ | ∫ y, |f θ y - f θ₀ y| ∂μ < ε / 4 ∧ |p₀ θ - p₀ θ₀| < ε / 4}
  have hV_open : ∀ θ₀ : Θ, IsOpen (V θ₀) := fun θ₀ ↦
    ((continuous_l1_dist_density hf hcont θ₀).isOpen_preimage _ isOpen_Iio).inter
      (((hp₀.sub continuous_const).abs).isOpen_preimage _ isOpen_Iio)
  have hV_cover : univ ⊆ ⋃ θ₀ : Θ, V θ₀ := fun θ _ ↦ mem_iUnion.mpr ⟨θ, by
    refine ⟨?_, ?_⟩
    · simp [sub_self, abs_zero, integral_zero]; linarith
    · simp [sub_self, abs_zero]; linarith⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hV_open hV_cover
  have hev : ∀ θ₀ ∈ s, ∀ᶠ n in atTop, |powerFun μ f (δs n) θ₀ - p₀ θ₀| < ε / 4 := fun θ₀ _ ↦
    (tendsto_iff_norm_sub_tendsto_zero.mp (hpt θ₀)).eventually (Iio_mem_nhds (by linarith))
  have hall : ∀ᶠ n in atTop, ∀ θ₀ ∈ s, |powerFun μ f (δs n) θ₀ - p₀ θ₀| < ε / 4 :=
    s.eventually_all.mpr hev
  rw [eventually_atTop] at hall
  obtain ⟨N, hN⟩ := hall
  refine ⟨N, fun n hn θ ↦ ?_⟩
  have hθ_mem : θ ∈ ⋃ θ₀ ∈ s, V θ₀ := hs (mem_univ θ)
  simp only [mem_iUnion, exists_prop] at hθ_mem
  obtain ⟨θ₀, hθ₀s, hθ₀V⟩ := hθ_mem
  have h1 : |powerFun μ f (δs n) θ - powerFun μ f (δs n) θ₀| < ε / 4 :=
    (abs_powerFun_sub_le hf (hδs n) θ θ₀).trans_lt hθ₀V.1
  have h2 : |powerFun μ f (δs n) θ₀ - p₀ θ₀| < ε / 4 := hN n hn θ₀ hθ₀s
  have h3 : |p₀ θ₀ - p₀ θ| < ε / 4 := by simpa [abs_sub_comm] using hθ₀V.2
  calc |powerFun μ f (δs n) θ - p₀ θ|
    _ ≤ |powerFun μ f (δs n) θ - powerFun μ f (δs n) θ₀| +
        |powerFun μ f (δs n) θ₀ - p₀ θ| := abs_sub_le _ _ _
    _ ≤ |powerFun μ f (δs n) θ - powerFun μ f (δs n) θ₀| +
        (|powerFun μ f (δs n) θ₀ - p₀ θ₀| + |p₀ θ₀ - p₀ θ|) :=
        add_le_add le_rfl (abs_sub_le _ _ _)
    _ < ε / 4 + (ε / 4 + ε / 4) := add_lt_add h1 (add_lt_add h2 h3)
    _ < ε := by linarith

/-- On a compact sequential parameter space with total-variation continuity and a `σ`-finite
reference measure, `powerSetContinuous μ f` is compact in `C(Θ, ℝ)`. -/
theorem IsDensityFamily.isCompact_powerSetContinuous {Θ Y : Type*}
    [TopologicalSpace Θ] [SequentialSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    (hcont : HasTVContinuousMutuallyAbsCont μ f) :
    IsCompact (powerSetContinuous μ f) := by
  rw [isCompact_iff_isSeqCompact]
  intro p hp
  choose δ hδ hp_eq using fun n ↦ (mem_powerSetContinuous_iff.mp (hp n))
  obtain ⟨σ, δStar, hσ, hδStar, hconv⟩ :=
    ProbabilityTheory.exists_subseq_isRandomizedTest_tendsto_integral_mul μ hδ
  let pStar : C(Θ, ℝ) := ⟨powerFun μ f δStar, hf.continuous_powerFun hcont hδStar⟩
  refine ⟨pStar, mem_powerSetContinuous_iff.mpr ⟨δStar, hδStar, rfl⟩, σ, hσ, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpt : ∀ θ : Θ,
      Tendsto (fun j ↦ powerFun μ f (δ (σ j)) θ) atTop (𝓝 (pStar θ)) := fun θ ↦ by
    simpa [pStar, powerFun_apply] using hconv (hf.integrable θ)
  obtain ⟨N, hN⟩ := tendsto_uniform_powerFun_of_pointwise hf hcont (fun j ↦ hδ (σ j))
    pStar.continuous hpt (ε / 2) (by linarith)
  refine ⟨N, fun j hj ↦ ?_⟩
  change dist (p (σ j)) pStar < ε
  rw [dist_eq_norm]
  have hle : ‖p (σ j) - pStar‖ ≤ ε / 2 := by
    rw [ContinuousMap.norm_le _ (by linarith)]
    intro θ
    have heq : (p (σ j) - pStar) θ = powerFun μ f (δ (σ j)) θ - pStar θ := by
      simp [ContinuousMap.sub_apply, hp_eq (σ j)]
    rw [heq, Real.norm_eq_abs]
    exact (hN j hj θ).le
  linarith

/-- On a compact sequential parameter space with total-variation continuity and a `σ`-finite
reference measure, `powerSetContinuous μ f` is closed in `C(Θ, ℝ)`. -/
theorem IsDensityFamily.isClosed_powerSetContinuous {Θ Y : Type*}
    [TopologicalSpace Θ] [SequentialSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    (hcont : HasTVContinuousMutuallyAbsCont μ f) :
    IsClosed (powerSetContinuous μ f) :=
  (hf.isCompact_powerSetContinuous hcont).isClosed

/-- If `Θ ⊆ ℝ^{d₁}` contains a nonempty open set `U` on which `f_θ(y)` is a.e. differentiable
with `‖fderiv ℝ (f · y) θ‖` dominated by an integrable function `F y`, then
`powerSetContinuous μ (fun θ : Θ ↦ f θ)` has empty interior in `C(Θ, ℝ)`. -/
theorem interior_powerSetContinuous_eq_empty {d₁ : ℕ} [NeZero d₁]
    {Θ : Set (EuclideanSpace ℝ (Fin d₁))} {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {f : EuclideanSpace ℝ (Fin d₁) → Y → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d₁))} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_sub : U ⊆ interior Θ) {F : Y → ℝ} (hF_int : Integrable F μ)
    (hf : IsDensityFamily μ (fun θ : Θ ↦ f θ))
    (hdiff : ∀ᵐ y ∂μ, ∀ θ ∈ U,
      DifferentiableAt ℝ (fun z ↦ f z y) θ ∧ ‖fderiv ℝ (fun z ↦ f z y) θ‖ ≤ F y) :
    interior (powerSetContinuous μ (fun θ : Θ ↦ f θ)) = ∅ := by
  classical
  rw [eq_empty_iff_forall_notMem]
  intro p hp_int
  obtain ⟨x₀, hx₀U⟩ := hU_ne
  have hx₀Θ : x₀ ∈ Θ := interior_subset (hU_sub hx₀U)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀U
  let e₀ : EuclideanSpace ℝ (Fin d₁) := EuclideanSpace.single (0 : Fin d₁) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let γ : ℝ → Θ := fun t ↦
    if h : x₀ + t • e₀ ∈ Θ then ⟨x₀ + t • e₀, h⟩ else ⟨x₀, hx₀Θ⟩
  have hγ_ball : ∀ t ∈ Metric.ball (0 : ℝ) r, x₀ + t • e₀ ∈ U := fun t ht ↦ by
    apply hr_ball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he₀,
      mul_one]
    simpa [Metric.mem_ball, dist_eq_norm] using ht
  have hγ_val : ∀ t ∈ Metric.ball (0 : ℝ) r, (γ t : EuclideanSpace ℝ (Fin d₁)) = x₀ + t • e₀ :=
    fun t ht ↦ by
      have hmem : x₀ + t • e₀ ∈ Θ := interior_subset (hU_sub (hγ_ball t ht))
      simp [γ, hmem]
  have h_diff_power : ∀ q ∈ powerSetContinuous μ (fun θ : Θ ↦ f θ),
      DifferentiableAt ℝ (fun t ↦ q (γ t)) 0 := by
    intro q hq
    obtain ⟨δ, hδ, hq_eq⟩ := mem_powerSetContinuous_iff.mp hq
    let G : ℝ → Y → ℝ := fun t y ↦ δ y * f (x₀ + t • e₀) y
    let G' : ℝ → Y → ℝ := fun t y ↦ δ y * fderiv ℝ (fun z ↦ f z y) (x₀ + t • e₀) e₀
    have hG_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (G t) μ := by
      filter_upwards [Metric.ball_mem_nhds 0 hr_pos] with t ht
      have hmem : x₀ + t • e₀ ∈ Θ := interior_subset (hU_sub (hγ_ball t ht))
      have hfm : Measurable (fun y ↦ f (x₀ + t • e₀) y) := hf.measurable ⟨x₀ + t • e₀, hmem⟩
      exact (hδ.measurable.mul hfm).aestronglyMeasurable
    have hG_int : Integrable (G 0) μ := by
      simpa [G] using hf.integrable_mul_of_isRandomizedTest hδ ⟨x₀, hx₀Θ⟩
    obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hr_pos
    have hG'_meas : AEStronglyMeasurable (G' 0) μ := by
      let q_fun : ℕ → Y → ℝ := fun n y ↦
        δ y * (((n + n₀ : ℕ) + 1 : ℝ) *
          (f (x₀ + (((n + n₀ : ℕ) + 1 : ℝ)⁻¹) • e₀) y - f x₀ y))
      have hq_meas : ∀ n : ℕ, AEStronglyMeasurable (q_fun n) μ := fun n ↦ by
        have ht_pos : (0 : ℝ) < ((n + n₀ : ℕ) + 1 : ℝ)⁻¹ := by positivity
        have ht_lt : ((n + n₀ : ℕ) + 1 : ℝ)⁻¹ < r := by
          have h1 : (((n + n₀ : ℕ) + 1 : ℝ)⁻¹) ≤ 1 / ((n₀ : ℝ) + 1) := by
            rw [one_div]
            exact inv_anti₀ (by positivity) (by norm_cast; omega)
          exact h1.trans_lt hn₀
        have ht_ball : (((n + n₀ : ℕ) + 1 : ℝ)⁻¹) ∈ Metric.ball (0 : ℝ) r := by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht_pos.le]
          exact ht_lt
        have hmem : x₀ + (((n + n₀ : ℕ) + 1 : ℝ)⁻¹) • e₀ ∈ Θ :=
          interior_subset (hU_sub (hγ_ball _ ht_ball))
        have hm1 := hf.measurable ⟨x₀ + (((n + n₀ : ℕ) + 1 : ℝ)⁻¹) • e₀, hmem⟩
        have hm0 := hf.measurable ⟨x₀, hx₀Θ⟩
        exact (hδ.measurable.mul (measurable_const.mul (hm1.sub hm0))).aestronglyMeasurable
      refine aestronglyMeasurable_of_tendsto_ae atTop hq_meas ?_
      filter_upwards [hdiff] with y hy
      have hderiv_line : HasDerivAt (fun t : ℝ ↦ f (x₀ + t • e₀) y)
          (fderiv ℝ (fun z ↦ f z y) x₀ e₀) 0 := by
        have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • e₀) e₀ 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add x₀
        have hfd : HasFDerivAt (fun z ↦ f z y) (fderiv ℝ (fun z ↦ f z y) x₀)
            (x₀ + (0 : ℝ) • e₀) := by
          rw [zero_smul, add_zero]
          exact (hy x₀ hx₀U).1.hasFDerivAt
        change HasDerivAt ((fun z ↦ f z y) ∘ fun t ↦ x₀ + t • e₀) _ 0
        exact hfd.comp_hasDerivAt 0 hline
      have hslope := hderiv_line.tendsto_slope_zero_right
      have hsub : Tendsto (fun n : ℕ ↦ ((n + n₀ : ℕ) + 1 : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Filter.Eventually.of_forall fun n ↦ by rw [mem_Ioi]; positivity)
        have h_at : Tendsto (fun n : ℕ ↦ ((n + n₀ : ℕ) + 1 : ℝ)) atTop atTop := by
          have : Tendsto (fun n : ℕ ↦ (n : ℝ) + (n₀ : ℝ) + 1) atTop atTop :=
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add
              tendsto_const_nhds
          simpa [Nat.cast_add, add_assoc] using this
        exact tendsto_inv_atTop_zero.comp h_at
      have hlim := (hslope.comp hsub).const_mul (δ y)
      have hG'0 : G' 0 y = δ y * fderiv ℝ (fun z ↦ f z y) x₀ e₀ := by
        dsimp only [G']
        rw [zero_smul, add_zero]
      rw [hG'0]
      refine hlim.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
      dsimp only [q_fun, Function.comp_def, slope, vsub_eq_sub]
      rw [zero_smul, add_zero, zero_add, inv_inv, smul_eq_mul]
    have h_bound : ∀ᵐ y ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) r, ‖G' t y‖ ≤ F y := by
      filter_upwards [hdiff] with y hy
      intro t ht
      have hnt := (hy (x₀ + t • e₀) (hγ_ball t ht)).2
      dsimp only [G']
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hδ.nonneg y)]
      have h1 : ‖fderiv ℝ (fun z ↦ f z y) (x₀ + t • e₀) e₀‖ ≤ F y := by
        calc ‖fderiv ℝ (fun z ↦ f z y) (x₀ + t • e₀) e₀‖
          _ ≤ ‖fderiv ℝ (fun z ↦ f z y) (x₀ + t • e₀)‖ * ‖e₀‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ (fun z ↦ f z y) (x₀ + t • e₀)‖ := by rw [he₀, mul_one]
          _ ≤ F y := hnt
      have hF_nn : 0 ≤ F y := (norm_nonneg _).trans hnt
      exact (mul_le_mul_of_nonneg_left h1 (hδ.nonneg y)).trans
        (mul_le_of_le_one_left hF_nn (hδ.le_one y))
    have h_deriv : ∀ᵐ y ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) r,
        HasDerivAt (fun s ↦ G s y) (G' t y) t := by
      filter_upwards [hdiff] with y hy
      intro t ht
      have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • e₀) e₀ t := by
        simpa using ((hasDerivAt_id t).smul_const e₀).const_add x₀
      exact ((hy (x₀ + t • e₀) (hγ_ball t ht)).1.hasFDerivAt.comp_hasDerivAt t hline).const_mul
        (δ y)
    have h_int_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds 0 hr_pos) hG_meas hG_int hG'_meas h_bound hF_int h_deriv).2
    have hev_eq : (fun t ↦ q (γ t)) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ ∫ y, G t y ∂μ := by
      filter_upwards [Metric.ball_mem_nhds 0 hr_pos] with t ht
      have hmem : x₀ + t • e₀ ∈ Θ := interior_subset (hU_sub (hγ_ball t ht))
      have h_coe : q (γ t) = powerFun μ (fun θ : Θ ↦ f θ) δ (γ t) :=
        congrFun hq_eq (γ t)
      rw [h_coe, powerFun_apply]
      have hγt : γ t = ⟨x₀ + t • e₀, hmem⟩ := by simp [γ, hmem]
      simp [G, hγt]
    exact h_int_deriv.differentiableAt.congr_of_eventuallyEq hev_eq
  let g : C(Θ, ℝ) :=
    ⟨fun θ : Θ ↦ ‖(θ : EuclideanSpace ℝ (Fin d₁)) - x₀‖,
      (continuous_subtype_val.sub continuous_const).norm⟩
  have hcont_line : Continuous (fun ε : ℝ ↦ p + ε • g) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmem_nhds : (fun ε : ℝ ↦ p + ε • g) ⁻¹' powerSetContinuous μ (fun θ : Θ ↦ f θ) ∈ 𝓝 (0 : ℝ) :=
    hcont_line.continuousAt.preimage_mem_nhds (by simpa using mem_interior_iff_mem_nhds.mp hp_int)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp hmem_nhds
  let ε : ℝ := δ₀ / 2
  have hε_pos : 0 < ε := half_pos hδ₀_pos
  have hp_mem : p ∈ powerSetContinuous μ (fun θ : Θ ↦ f θ) := interior_subset hp_int
  have hpe_mem : p + ε • g ∈ powerSetContinuous μ (fun θ : Θ ↦ f θ) := by
    apply hδ₀_sub
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hε_pos.le]
    exact half_lt_self hδ₀_pos
  have hd1 := h_diff_power p hp_mem
  have hd2 := h_diff_power (p + ε • g) hpe_mem
  have hd_g : DifferentiableAt ℝ (fun t ↦ g (γ t)) 0 := by
    have hdiff_sub : DifferentiableAt ℝ (fun t ↦ ((p + ε • g) (γ t) - p (γ t)) / ε) 0 :=
      (hd2.sub hd1).div_const ε
    refine hdiff_sub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, hε_pos.ne']
  have h_abs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    refine hd_g.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds 0 hr_pos] with t ht
    simp [g, hγ_val t ht, norm_smul, Real.norm_eq_abs, he₀]
  exact not_differentiableAt_abs_zero h_abs

private lemma ae_eq_zero_of_powerFun_eq_zero {Θ Y : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    (hcont : HasTVContinuousMutuallyAbsCont μ f) {δ : Y → ℝ} (hδ : IsRandomizedTest δ)
    {θ' : Θ} (h0 : powerFun μ f δ θ' = 0) (θ : Θ) :
    δ =ᵐ[obsMeasure μ f θ] 0 := by
  have hi : ∫ y, δ y ∂(obsMeasure μ f θ') = 0 := by
    rw [← testPower_def, ← hf.powerFun_eq_testPower δ θ']
    exact h0
  have : IsProbabilityMeasure (obsMeasure μ f θ') := hf.isProbabilityMeasure_obsMeasure θ'
  have h_ae : δ =ᵐ[obsMeasure μ f θ'] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y ↦ hδ.nonneg y)
      (hδ.integrable (obsMeasure μ f θ'))).mp hi
  exact (hcont.absCont θ θ').ae_eq h_ae

private lemma ae_eq_one_of_powerFun_eq_one {Θ Y : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    (hcont : HasTVContinuousMutuallyAbsCont μ f) {δ : Y → ℝ} (hδ : IsRandomizedTest δ)
    {θ' : Θ} (h1 : powerFun μ f δ θ' = 1) (θ : Θ) :
    δ =ᵐ[obsMeasure μ f θ] 1 := by
  have : IsProbabilityMeasure (obsMeasure μ f θ') := hf.isProbabilityMeasure_obsMeasure θ'
  have hi : ∫ y, (1 - δ y) ∂(obsMeasure μ f θ') = 0 := by
    have hsub : ∫ y, (1 - δ y) ∂(obsMeasure μ f θ') =
        (∫ y, (1 : ℝ) ∂(obsMeasure μ f θ')) - ∫ y, δ y ∂(obsMeasure μ f θ') :=
      integral_sub (integrable_const 1) (hδ.integrable (obsMeasure μ f θ'))
    have hpow : ∫ y, δ y ∂(obsMeasure μ f θ') = 1 := by
      rw [← testPower_def, ← hf.powerFun_eq_testPower δ θ']
      exact h1
    rw [hsub, integral_const, smul_eq_mul, probReal_univ, one_mul, hpow, sub_self]
  have h_ae : (fun y ↦ 1 - δ y) =ᵐ[obsMeasure μ f θ'] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y ↦ sub_nonneg.mpr (hδ.le_one y))
      ((integrable_const 1).sub (hδ.integrable (obsMeasure μ f θ')))).mp hi
  have h_ae1 : δ =ᵐ[obsMeasure μ f θ'] 1 := h_ae.mono fun y hy ↦ by
    dsimp only [Pi.zero_apply, Pi.one_apply] at hy ⊢; linarith
  exact (hcont.absCont θ θ').ae_eq h_ae1

/-- If a realizable power function vanishes at one parameter `θ'`, then under mutual absolute
continuity it vanishes everywhere. -/
theorem eq_zero_of_exists_eq_zero {Θ Y : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    (hcont : HasTVContinuousMutuallyAbsCont μ f) {p : Θ → ℝ} (hp : p ∈ powerSet μ f)
    {θ' : Θ} (h0 : p θ' = 0) :
    ∀ θ : Θ, p θ = 0 := by
  obtain ⟨δ, hδ, rfl⟩ := mem_powerSet_iff.mp hp
  intro θ
  have h_ae := ae_eq_zero_of_powerFun_eq_zero hf hcont hδ h0 θ
  rw [hf.powerFun_eq_testPower δ θ, testPower_def, integral_congr_ae h_ae]
  simp

/-- If a realizable power function equals `1` at one parameter `θ'`, then under mutual absolute
continuity it equals `1` everywhere. -/
theorem eq_one_of_exists_eq_one {Θ Y : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    (hcont : HasTVContinuousMutuallyAbsCont μ f) {p : Θ → ℝ} (hp : p ∈ powerSet μ f)
    {θ' : Θ} (h1 : p θ' = 1) :
    ∀ θ : Θ, p θ = 1 := by
  obtain ⟨δ, hδ, rfl⟩ := mem_powerSet_iff.mp hp
  intro θ
  have h_ae := ae_eq_one_of_powerFun_eq_one hf hcont hδ h1 θ
  have : IsProbabilityMeasure (obsMeasure μ f θ) := hf.isProbabilityMeasure_obsMeasure θ
  rw [hf.powerFun_eq_testPower δ θ, testPower_def, integral_congr_ae h_ae]
  dsimp only [Pi.one_apply]
  rw [integral_const, smul_eq_mul, probReal_univ, mul_one]

/-- If a realizable power function takes a value strictly inside `(0, 1)` at some parameter,
then all its values lie in `(0, 1)` and its infimum and supremum over compact `Θ` are bounded
away from `0` and `1`. -/
theorem sInf_pos_and_sSup_lt_one_of_mem_Ioo {Θ Y : Type*}
    [TopologicalSpace Θ] [SequentialSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    (hcont : HasTVContinuousMutuallyAbsCont μ f) {p : Θ → ℝ} (hp : p ∈ powerSet μ f)
    {θ' : Θ} (hpθ' : p θ' ∈ Ioo (0 : ℝ) 1) :
    (∀ θ : Θ, p θ ∈ Ioo (0 : ℝ) 1) ∧
      0 < sInf (range p) ∧ sInf (range p) ≤ sSup (range p) ∧ sSup (range p) < 1 := by
  obtain ⟨δ, hδ, rfl⟩ := mem_powerSet_iff.mp hp
  have hp_mem : powerFun μ f δ ∈ powerSet μ f := mem_powerSet_iff.mpr ⟨δ, hδ, rfl⟩
  have hIoo : ∀ θ : Θ, powerFun μ f δ θ ∈ Ioo (0 : ℝ) 1 := by
    intro θ
    have hIcc := hf.powerFun_mem_Icc hδ θ
    refine ⟨lt_of_le_of_ne hIcc.1 ?_, lt_of_le_of_ne hIcc.2 ?_⟩
    · intro h0
      have h0' := eq_zero_of_exists_eq_zero hf hcont hp_mem h0.symm θ'
      linarith [hpθ'.1]
    · intro h1
      have h1' := eq_one_of_exists_eq_one hf hcont hp_mem h1 θ'
      linarith [hpθ'.2]
  have hp_cont : Continuous (powerFun μ f δ) := hf.continuous_powerFun hcont hδ
  have : Nonempty Θ := ⟨θ'⟩
  obtain ⟨θmin, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hp_cont.continuousOn
  obtain ⟨θmax, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hp_cont.continuousOn
  have h_bdd_below : BddBelow (range (powerFun μ f δ)) :=
    ⟨0, by rintro _ ⟨θ, rfl⟩; exact hf.powerFun_nonneg hδ θ⟩
  have h_bdd_above : BddAbove (range (powerFun μ f δ)) :=
    ⟨1, by rintro _ ⟨θ, rfl⟩; exact hf.powerFun_le_one hδ θ⟩
  have hsInf_ge : powerFun μ f δ θmin ≤ sInf (range (powerFun μ f δ)) :=
    le_csInf (range_nonempty _) (by rintro _ ⟨θ, rfl⟩; exact hmin (mem_univ θ))
  have hsSup_le : sSup (range (powerFun μ f δ)) ≤ powerFun μ f δ θmax :=
    csSup_le (range_nonempty _) (by rintro _ ⟨θ, rfl⟩; exact hmax (mem_univ θ))
  have hsInf_le_sSup : sInf (range (powerFun μ f δ)) ≤ sSup (range (powerFun μ f δ)) :=
    (csInf_le h_bdd_below (mem_range_self θ')).trans (le_csSup h_bdd_above (mem_range_self θ'))
  exact ⟨hIoo, (hIoo θmin).1.trans_le hsInf_ge, hsInf_le_sSup, hsSup_le.trans_lt (hIoo θmax).2⟩

/-! ### 3. Generalized Bayes Rules -/

private lemma integrable_uncurry_mul_of_isRandomizedTest {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (π : Measure Θ) [IsFiniteMeasure π]
    {δ : Y → ℝ} (hδ : IsRandomizedTest δ) :
    Integrable (fun p : Θ × Y ↦ δ p.2 * f p.1 p.2) (π.prod μ) := by
  have hm : AEStronglyMeasurable (fun p : Θ × Y ↦ δ p.2 * f p.1 p.2) (π.prod μ) :=
    ((hδ.measurable.comp measurable_snd).mul hf.measurable_uncurry).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  refine ⟨Filter.Eventually.of_forall fun θ ↦ hf.integrable_mul_of_isRandomizedTest hδ θ, ?_⟩
  refine (integrable_const (1 : ℝ)).mono' hm.norm.integral_prod_right'
    (Filter.Eventually.of_forall fun θ ↦ ?_)
  have hnn : ∀ y, 0 ≤ δ y * f θ y := fun y ↦ mul_nonneg (hδ.nonneg y) (hf.nonneg θ y)
  have hnorm : ∫ y, ‖δ y * f θ y‖ ∂μ = powerFun μ f δ θ := by
    rw [powerFun_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn y)]
  rw [Real.norm_eq_abs, hnorm, abs_of_nonneg (hf.powerFun_nonneg hδ θ)]
  exact hf.powerFun_le_one hδ θ

private lemma integral_powerFun_finite {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (π : Measure Θ) [IsFiniteMeasure π]
    {δ : Y → ℝ} (hδ : IsRandomizedTest δ) :
    Integrable (fun y ↦ δ y * ∫ θ, f θ y ∂π) μ ∧
      ∫ θ, powerFun μ f δ θ ∂π = ∫ y, δ y * ∫ θ, f θ y ∂π ∂μ := by
  have hint_prod := integrable_uncurry_mul_of_isRandomizedTest hf π hδ
  have hint_y : Integrable (fun y ↦ ∫ θ, δ y * f θ y ∂π) μ := hint_prod.integral_prod_right
  have heq : (fun y ↦ ∫ θ, δ y * f θ y ∂π) = fun y ↦ δ y * ∫ θ, f θ y ∂π := by
    ext y; exact integral_const_mul (δ y) (fun θ ↦ f θ y)
  refine ⟨heq ▸ hint_y, ?_⟩
  calc ∫ θ, powerFun μ f δ θ ∂π
    _ = ∫ θ, ∫ y, δ y * f θ y ∂μ ∂π := by simp_rw [powerFun_apply]
    _ = ∫ y, ∫ θ, δ y * f θ y ∂π ∂μ := integral_integral_swap hint_prod
    _ = ∫ y, δ y * ∫ θ, f θ y ∂π ∂μ := by rw [heq]

/-- Fubini exchange identity expressing the signed-measure average power in terms of the signed
integrated likelihood. -/
theorem integral_powerFun_signedMeasure {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (ν : SignedMeasure Θ)
    {δ : Y → ℝ} (hδ : IsRandomizedTest δ) :
    ∫ θ, powerFun μ f δ θ ∂ν.toJordanDecomposition.posPart -
        ∫ θ, powerFun μ f δ θ ∂ν.toJordanDecomposition.negPart =
      ∫ y, δ y *
        (∫ θ, f θ y ∂ν.toJordanDecomposition.posPart -
          ∫ θ, f θ y ∂ν.toJordanDecomposition.negPart) ∂μ := by
  obtain ⟨hpos_int, hpos_eq⟩ := integral_powerFun_finite hf ν.toJordanDecomposition.posPart hδ
  obtain ⟨hneg_int, hneg_eq⟩ := integral_powerFun_finite hf ν.toJordanDecomposition.negPart hδ
  rw [hpos_eq, hneg_eq, ← integral_sub hpos_int hneg_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  ring

/-- Normalizing a nonzero finite measure yields a probability measure. -/
theorem isProbabilityMeasure_smul_inv_univ {Θ : Type*} [MeasurableSpace Θ]
    (ρ : Measure Θ) [IsFiniteMeasure ρ] (hρ : ρ ≠ 0) :
    IsProbabilityMeasure ((ρ univ)⁻¹ • ρ) :=
  ⟨by rw [smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel (Measure.measure_univ_pos.mpr hρ).ne' (measure_lt_top ρ univ).ne]⟩

/-- Normalized positive and negative Jordan parts of a signed measure remain mutually singular. -/
theorem mutuallySingular_jordanDecomposition_norm {Θ : Type*} [MeasurableSpace Θ]
    (ν : SignedMeasure Θ) :
    ((ν.toJordanDecomposition.posPart univ)⁻¹ • ν.toJordanDecomposition.posPart) ⟂ₘ
      ((ν.toJordanDecomposition.negPart univ)⁻¹ • ν.toJordanDecomposition.negPart) :=
  ((ν.toJordanDecomposition.mutuallySingular.smul
    (ν.toJordanDecomposition.posPart univ)⁻¹).symm.smul
    (ν.toJordanDecomposition.negPart univ)⁻¹).symm

/-- When both Jordan parts of a signed measure are nonzero, their mass ratio `c` is strictly
positive. -/
theorem jordanDecomposition_ratio_pos {Θ : Type*} [MeasurableSpace Θ] (ν : SignedMeasure Θ)
    (hpos : ν.toJordanDecomposition.posPart ≠ 0)
    (hneg : ν.toJordanDecomposition.negPart ≠ 0) :
    0 < ν.toJordanDecomposition.negPart.real univ /
      ν.toJordanDecomposition.posPart.real univ := by
  have hp : 0 < ν.toJordanDecomposition.posPart.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hpos).ne' (measure_lt_top _ _).ne
  have hn : 0 < ν.toJordanDecomposition.negPart.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hneg).ne' (measure_lt_top _ _).ne
  exact div_pos hn hp

/-- Characterization of randomized tests maximizing the average power against a finite signed
measure whose positive and negative parts are both nonzero. -/
theorem isOptimal_signedMeasure_iff_ae_eq_genBayesRule {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (ν : SignedMeasure Θ)
    (hpos : ν.toJordanDecomposition.posPart ≠ 0)
    (hneg : ν.toJordanDecomposition.negPart ≠ 0)
    {δ : Y → ℝ} (hδ : IsRandomizedTest δ) :
    (∀ δ', IsRandomizedTest δ' →
        ∫ θ, powerFun μ f δ' θ ∂ν.toJordanDecomposition.posPart -
          ∫ θ, powerFun μ f δ' θ ∂ν.toJordanDecomposition.negPart ≤
        ∫ θ, powerFun μ f δ θ ∂ν.toJordanDecomposition.posPart -
          ∫ θ, powerFun μ f δ θ ∂ν.toJordanDecomposition.negPart) ↔
      ∃ γ, IsRandomizedTest γ ∧
        δ =ᵐ[μ] genBayesRule f
          ((ν.toJordanDecomposition.posPart univ)⁻¹ • ν.toJordanDecomposition.posPart)
          ((ν.toJordanDecomposition.negPart univ)⁻¹ • ν.toJordanDecomposition.negPart)
          (ν.toJordanDecomposition.negPart.real univ /
            ν.toJordanDecomposition.posPart.real univ) γ := by
  let νPos := ν.toJordanDecomposition.posPart
  let νNeg := ν.toJordanDecomposition.negPart
  let πPos : Measure Θ := (νPos univ)⁻¹ • νPos
  let πNeg : Measure Θ := (νNeg univ)⁻¹ • νNeg
  let c : ℝ := νNeg.real univ / νPos.real univ
  have : IsProbabilityMeasure πPos := isProbabilityMeasure_smul_inv_univ νPos hpos
  have : IsProbabilityMeasure πNeg := isProbabilityMeasure_smul_inv_univ νNeg hneg
  have hmPos : 0 < νPos.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hpos).ne' (measure_lt_top _ _).ne
  have hmNeg : 0 < νNeg.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hneg).ne' (measure_lt_top _ _).ne
  let D : Y → ℝ := fun y ↦ ∫ θ, f θ y ∂νPos - ∫ θ, f θ y ∂νNeg
  have hD_rel : ∀ y : Y,
      D y = νPos.real univ * ((∫ θ, f θ y ∂πPos) - c * ∫ θ, f θ y ∂πNeg) := by
    intro y
    have h1 : ∫ θ, f θ y ∂πPos = (νPos.real univ)⁻¹ * ∫ θ, f θ y ∂νPos := by
      simp [πPos, integral_smul_measure, smul_eq_mul, Measure.real]
    have h2 : ∫ θ, f θ y ∂πNeg = (νNeg.real univ)⁻¹ * ∫ θ, f θ y ∂νNeg := by
      simp [πNeg, integral_smul_measure, smul_eq_mul, Measure.real]
    rw [h1, h2]
    dsimp [D, c]
    field_simp [hmPos.ne', hmNeg.ne']
  have hlt_iff : ∀ y, 0 < D y ↔ c * ∫ θ, f θ y ∂πNeg < ∫ θ, f θ y ∂πPos := fun y ↦ by
    rw [hD_rel y, mul_pos_iff_of_pos_left hmPos, sub_pos]
  have heq_iff : ∀ y, D y = 0 ↔ ∫ θ, f θ y ∂πPos = c * ∫ θ, f θ y ∂πNeg := fun y ↦ by
    rw [hD_rel y, mul_eq_zero, or_iff_right hmPos.ne', sub_eq_zero]
  let δ₀ : Y → ℝ := genBayesRule f πPos πNeg c alwaysAcceptRule
  have hδ₀ : IsRandomizedTest δ₀ :=
    hf.isRandomizedTest_genBayesRule πPos πNeg c isRandomizedTest_alwaysAcceptRule
  have hδ₀_val : ∀ y, δ₀ y * D y = max 0 (D y) := fun y ↦ by
    simp only [δ₀, genBayesRule_apply, alwaysAcceptRule_apply]
    rcases lt_trichotomy (D y) 0 with hDlt | hDeq | hDgt
    · have h1 : ¬ c * ∫ θ, f θ y ∂πNeg < ∫ θ, f θ y ∂πPos := (hlt_iff y).not.mp hDlt.not_gt
      have h2 : ¬ ∫ θ, f θ y ∂πPos = c * ∫ θ, f θ y ∂πNeg := (heq_iff y).not.mp hDlt.ne
      simp [h1, h2, max_eq_left hDlt.le]
    · have h2 : ∫ θ, f θ y ∂πPos = c * ∫ θ, f θ y ∂πNeg := (heq_iff y).mp hDeq
      simp [hDeq, h2]
    · have h1 : c * ∫ θ, f θ y ∂πNeg < ∫ θ, f θ y ∂πPos := (hlt_iff y).mp hDgt
      simp [h1, max_eq_right hDgt.le]
  have h_le_max : ∀ (δ' : Y → ℝ), IsRandomizedTest δ' → ∀ y, δ' y * D y ≤ max 0 (D y) := by
    intro δ' hδ' y
    rcases le_total (D y) 0 with hD | hD
    · rw [max_eq_left hD]
      exact mul_nonpos_of_nonneg_of_nonpos (hδ'.nonneg y) hD
    · rw [max_eq_right hD]
      exact mul_le_of_le_one_left hD (hδ'.le_one y)
  have hmax_int : Integrable (fun y ↦ max 0 (D y)) μ := by
    have heq : (fun y ↦ max 0 (D y)) = fun y ↦ δ₀ y * D y := funext fun y ↦ (hδ₀_val y).symm
    rw [heq]
    have hp := (integral_powerFun_finite hf νPos hδ₀).1
    have hn := (integral_powerFun_finite hf νNeg hδ₀).1
    exact (hp.sub hn).congr (Filter.Eventually.of_forall fun y ↦ by
      dsimp only [Pi.sub_apply, D]; exact (mul_sub _ _ _).symm)
  have hδ_int : Integrable (fun y ↦ δ y * D y) μ := by
    have hp := (integral_powerFun_finite hf νPos hδ).1
    have hn := (integral_powerFun_finite hf νNeg hδ).1
    exact (hp.sub hn).congr (Filter.Eventually.of_forall fun y ↦ by
      dsimp only [Pi.sub_apply, D]; exact (mul_sub _ _ _).symm)
  constructor
  · intro hmax_opt
    refine ⟨δ, hδ, ?_⟩
    have hdiff_nonneg : ∀ y, 0 ≤ max 0 (D y) - δ y * D y := fun y ↦ sub_nonneg.mpr (h_le_max δ hδ y)
    have hint_le : ∫ y, δ₀ y * D y ∂μ ≤ ∫ y, δ y * D y ∂μ := by
      dsimp only [D, νPos, νNeg]
      rw [← integral_powerFun_signedMeasure hf ν hδ₀, ← integral_powerFun_signedMeasure hf ν hδ]
      exact hmax_opt δ₀ hδ₀
    have hint_zero : ∫ y, (max 0 (D y) - δ y * D y) ∂μ = 0 := by
      rw [integral_sub hmax_int hδ_int]
      have h_eq : ∫ y, max 0 (D y) ∂μ = ∫ y, δ₀ y * D y ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun y ↦ (hδ₀_val y).symm)
      have h_ge : ∫ y, δ y * D y ∂μ ≤ ∫ y, max 0 (D y) ∂μ :=
        integral_mono hδ_int hmax_int (h_le_max δ hδ)
      linarith
    have h_ae_eq : (fun y ↦ max 0 (D y) - δ y * D y) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg hdiff_nonneg (hmax_int.sub hδ_int)).mp hint_zero
    filter_upwards [h_ae_eq] with y hy
    dsimp only [Pi.zero_apply] at hy
    have hmul_eq : δ y * D y = max 0 (D y) := by linarith
    simp only [genBayesRule_apply]
    rcases lt_trichotomy (D y) 0 with hDlt | hDeq | hDgt
    · have h1 : ¬ c * ∫ θ, f θ y ∂πNeg < ∫ θ, f θ y ∂πPos := (hlt_iff y).not.mp hDlt.not_gt
      have h2 : ¬ ∫ θ, f θ y ∂πPos = c * ∫ θ, f θ y ∂πNeg := (heq_iff y).not.mp hDlt.ne
      rw [ite_eq_right h1, ite_eq_right h2]
      rw [max_eq_left hDlt.le] at hmul_eq
      exact (mul_eq_zero.mp hmul_eq).resolve_right hDlt.ne
    · have h1 : ¬ c * ∫ θ, f θ y ∂πNeg < ∫ θ, f θ y ∂πPos := by
        rw [← hlt_iff y, hDeq]; exact lt_irrefl 0
      have h2 : ∫ θ, f θ y ∂πPos = c * ∫ θ, f θ y ∂πNeg := (heq_iff y).mp hDeq
      rw [ite_eq_right h1, ite_eq_left h2]
    · have h1 : c * ∫ θ, f θ y ∂πNeg < ∫ θ, f θ y ∂πPos := (hlt_iff y).mp hDgt
      rw [ite_eq_left h1]
      rw [max_eq_right hDgt.le] at hmul_eq
      exact mul_right_cancel₀ hDgt.ne' (by rw [hmul_eq, one_mul])
  · rintro ⟨γ, _, hγ_ae⟩ δ' hδ'
    rw [integral_powerFun_signedMeasure hf ν hδ', integral_powerFun_signedMeasure hf ν hδ]
    have h_eq : ∀ᵐ y ∂μ, δ y * D y = max 0 (D y) := by
      filter_upwards [hγ_ae] with y hy
      rw [hy, genBayesRule_apply]
      rcases lt_trichotomy (D y) 0 with hDlt | hDeq | hDgt
      · have h1 : ¬ c * ∫ θ, f θ y ∂πNeg < ∫ θ, f θ y ∂πPos := (hlt_iff y).not.mp hDlt.not_gt
        have h2 : ¬ ∫ θ, f θ y ∂πPos = c * ∫ θ, f θ y ∂πNeg := (heq_iff y).not.mp hDlt.ne
        rw [ite_eq_right h1, ite_eq_right h2, zero_mul, max_eq_left hDlt.le]
      · rw [hDeq, mul_zero, max_self]
      · have h1 : c * ∫ θ, f θ y ∂πNeg < ∫ θ, f θ y ∂πPos := (hlt_iff y).mp hDgt
        rw [ite_eq_left h1, one_mul, max_eq_right hDgt.le]
    rw [integral_congr_ae h_eq]
    have hδ'_int : Integrable (fun y ↦ δ' y * D y) μ := by
      have hp := (integral_powerFun_finite hf νPos hδ').1
      have hn := (integral_powerFun_finite hf νNeg hδ').1
      exact (hp.sub hn).congr (Filter.Eventually.of_forall fun y ↦ by
        dsimp only [Pi.sub_apply, D]; exact (mul_sub _ _ _).symm)
    exact integral_mono hδ'_int hmax_int (h_le_max δ' hδ')

/-- When the negative Jordan part `ν⁻` vanishes, `alwaysRejectRule` maximizes the signed-measure
average power. -/
theorem isOptimal_signedMeasure_of_negPart_eq_zero {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y}
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (ν : SignedMeasure Θ)
    (hneg : ν.toJordanDecomposition.negPart = 0) :
    ∀ δ', IsRandomizedTest δ' →
      ∫ θ, powerFun μ f δ' θ ∂ν.toJordanDecomposition.posPart -
          ∫ θ, powerFun μ f δ' θ ∂ν.toJordanDecomposition.negPart ≤
        ∫ θ, powerFun μ f alwaysRejectRule θ ∂ν.toJordanDecomposition.posPart -
          ∫ θ, powerFun μ f alwaysRejectRule θ ∂ν.toJordanDecomposition.negPart := by
  intro δ' hδ'
  simp only [hneg, integral_zero_measure, sub_zero]
  simp_rw [hf.powerFun_alwaysRejectRule]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun θ ↦ hf.powerFun_nonneg hδ' θ)
    (integrable_const (1 : ℝ)) (Filter.Eventually.of_forall fun θ ↦ hf.powerFun_le_one hδ' θ)

/-- When the positive Jordan part `ν⁺` vanishes, `alwaysAcceptRule` maximizes the signed-measure
average power. -/
theorem isOptimal_signedMeasure_of_posPart_eq_zero {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y}
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (ν : SignedMeasure Θ)
    (hpos : ν.toJordanDecomposition.posPart = 0) :
    ∀ δ', IsRandomizedTest δ' →
      ∫ θ, powerFun μ f δ' θ ∂ν.toJordanDecomposition.posPart -
          ∫ θ, powerFun μ f δ' θ ∂ν.toJordanDecomposition.negPart ≤
        ∫ θ, powerFun μ f alwaysAcceptRule θ ∂ν.toJordanDecomposition.posPart -
          ∫ θ, powerFun μ f alwaysAcceptRule θ ∂ν.toJordanDecomposition.negPart := by
  intro δ' hδ'
  simp only [hpos, integral_zero_measure, zero_sub, powerFun_alwaysAcceptRule, integral_zero,
    neg_zero, neg_nonpos]
  exact integral_nonneg fun θ ↦ hf.powerFun_nonneg hδ' θ

/-! ### 4. Support Points and Repaired General Realization -/

/-- Equivalence between signed-measure support points and Banach-space support points in
`C(Θ, ℝ)` via the signed Riesz–Markov representation theorem. -/
theorem isSupportPointSignedMeasure_iff_isSupportPoint {Θ : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {ℱ : Set C(Θ, ℝ)} {f : C(Θ, ℝ)} :
    IsSupportPointSignedMeasure ℱ f ↔ Convex.IsSupportPoint ℱ f := by
  rw [isSupportPointSignedMeasure_iff, Convex.isSupportPoint_iff]
  constructor
  · rintro ⟨hf, ν, hν, hmax⟩
    refine ⟨hf, signedRieszMarkovEquiv.symm (RadonSignedMeasure.ofSignedMeasure ν), ?_, ?_⟩
    · intro h0
      have h1 : RadonSignedMeasure.ofSignedMeasure ν = 0 :=
        (signedRieszMarkovEquiv (K := Θ)).symm.injective (by rw [h0, map_zero])
      have h2 := congrArg RadonSignedMeasure.toSignedMeasure h1
      rw [RadonSignedMeasure.toSignedMeasure_ofSignedMeasure,
        RadonSignedMeasure.toSignedMeasure_zero] at h2
      exact hν h2
    · intro h hh
      simpa [signedRieszMarkovEquiv_symm_apply_apply,
        RadonSignedMeasure.toSignedMeasure_ofSignedMeasure] using hmax h hh
  · rintro ⟨hf, φ, hφ, hmax⟩
    refine ⟨hf, (signedRieszMarkovEquiv φ).toSignedMeasure, ?_, ?_⟩
    · intro h0
      have h1 : signedRieszMarkovEquiv φ = 0 := by
        rw [← RadonSignedMeasure.ofSignedMeasure_toSignedMeasure (signedRieszMarkovEquiv φ), h0]
        exact RadonSignedMeasure.ext (by
          rw [RadonSignedMeasure.toSignedMeasure_ofSignedMeasure,
            RadonSignedMeasure.toSignedMeasure_zero])
      exact hφ ((signedRieszMarkovEquiv (K := Θ)).injective (by rw [h1, map_zero]))
    · intro h hh
      simpa [← signedRieszMarkovEquiv_apply_integral] using hmax h hh

/-- Repaired Bishop–Phelps density lemma: in a closed convex subset `ℱ ⊆ C(Θ, ℝ)` with empty
interior, signed-measure support points are uniformly dense in `ℱ`. -/
theorem dense_isSupportPointSignedMeasure_of_interior_eq_empty {Θ : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {ℱ : Set C(Θ, ℝ)} (hℱ_conv : Convex ℝ ℱ) (hℱ_closed : IsClosed ℱ)
    (hℱ_int : interior ℱ = ∅) {f : C(Θ, ℝ)} (hf : f ∈ ℱ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(Θ, ℝ), IsSupportPointSignedMeasure ℱ g ∧ ‖g - f‖ < ε := by
  obtain ⟨g, hg, hdist⟩ :=
    Convex.dense_isSupportPoint_of_interior_eq_empty hℱ_conv hℱ_closed hℱ_int hf hε
  exact ⟨g, isSupportPointSignedMeasure_iff_isSupportPoint.mpr hg, dist_eq_norm g f ▸ hdist⟩

/-- Finite-parameter exactness: when `Θ` is finite, every point of a convex set `ℱ ⊆ C(Θ, ℝ)`
with empty interior is an exact signed-measure support point. -/
theorem isSupportPointSignedMeasure_of_finite {Θ : Type*}
    [MetricSpace Θ] [Finite Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {ℱ : Set C(Θ, ℝ)} (hℱ_conv : Convex ℝ ℱ) (hℱ_int : interior ℱ = ∅)
    {f : C(Θ, ℝ)} (hf : f ∈ ℱ) :
    IsSupportPointSignedMeasure ℱ f := by
  have : FiniteDimensional ℝ C(Θ, ℝ) :=
    Module.Finite.of_injective (ContinuousMap.coeFnLinearMap ℝ) DFunLike.coe_injective
  exact isSupportPointSignedMeasure_iff_isSupportPoint.mpr
    (Convex.isSupportPoint_of_interior_eq_empty_of_finiteDimensional hℱ_conv hℱ_int hf)

/-- Every signed-measure support point of `powerSetContinuous μ f` is either identically zero
(realized by `alwaysAcceptRule`) or exactly realized by a generalized Bayes rule with mutually
singular probability priors. -/
theorem realized_by_genBayesRule_of_isSupportPointSignedMeasure {Θ Y : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [Nontrivial Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    (hcont : HasTVContinuousMutuallyAbsCont μ f) {p : C(Θ, ℝ)}
    (hp : IsSupportPointSignedMeasure (powerSetContinuous μ f) p) :
    (p : Θ → ℝ) = 0 ∨
      ∃ (πPos πNeg : Measure Θ) (c : ℝ) (γ : Y → ℝ),
        IsProbabilityMeasure πPos ∧ IsProbabilityMeasure πNeg ∧ πPos ⟂ₘ πNeg ∧
          0 ≤ c ∧ IsRandomizedTest γ ∧
          (p : Θ → ℝ) = powerFun μ f (genBayesRule f πPos πNeg c γ) := by
  obtain ⟨hp_mem, ν, hν_ne, hν_max⟩ := isSupportPointSignedMeasure_iff.mp hp
  obtain ⟨δ, hδ, hp_eq⟩ := mem_powerSetContinuous_iff.mp hp_mem
  have hopt : ∀ δ', IsRandomizedTest δ' →
      ∫ θ, powerFun μ f δ' θ ∂ν.toJordanDecomposition.posPart -
        ∫ θ, powerFun μ f δ' θ ∂ν.toJordanDecomposition.negPart ≤
      ∫ θ, powerFun μ f δ θ ∂ν.toJordanDecomposition.posPart -
        ∫ θ, powerFun μ f δ θ ∂ν.toJordanDecomposition.negPart := by
    intro δ' hδ'
    let q : C(Θ, ℝ) := ⟨powerFun μ f δ', hf.continuous_powerFun hcont hδ'⟩
    have hq_mem : q ∈ powerSetContinuous μ f := mem_powerSetContinuous_iff.mpr ⟨δ', hδ', rfl⟩
    simpa [q, hp_eq] using hν_max q hq_mem
  by_cases hpos : ν.toJordanDecomposition.posPart = 0
  · by_cases hneg : ν.toJordanDecomposition.negPart = 0
    · exfalso
      have hν0 : ν = 0 := by
        rw [← ν.toSignedMeasure_toJordanDecomposition]
        simp [JordanDecomposition.toSignedMeasure, hpos, hneg]
      exact hν_ne hν0
    · left
      have hle := hopt alwaysAcceptRule isRandomizedTest_alwaysAcceptRule
      simp only [hpos, integral_zero_measure, zero_sub, powerFun_alwaysAcceptRule,
        integral_zero, neg_zero, neg_nonneg] at hle
      have h_int : Integrable (powerFun μ f δ) ν.toJordanDecomposition.negPart :=
        integrableOn_univ.mp
          ((hf.continuous_powerFun hcont hδ).continuousOn.integrableOn_compact isCompact_univ)
      have h_ae : powerFun μ f δ =ᵐ[ν.toJordanDecomposition.negPart] 0 :=
        (integral_eq_zero_iff_of_nonneg (hf.powerFun_nonneg hδ) h_int).mp
          (le_antisymm hle (integral_nonneg fun θ ↦ hf.powerFun_nonneg hδ θ))
      have : NeZero ν.toJordanDecomposition.negPart := ⟨hneg⟩
      obtain ⟨θ', hθ'⟩ := h_ae.exists
      have hp_zero := eq_zero_of_exists_eq_zero hf hcont
        (mem_powerSet_iff.mpr ⟨δ, hδ, rfl⟩) hθ'
      ext θ
      rw [hp_eq]
      exact hp_zero θ
  · by_cases hneg : ν.toJordanDecomposition.negPart = 0
    · right
      have hge := hopt alwaysRejectRule isRandomizedTest_alwaysRejectRule
      simp only [hneg, integral_zero_measure, sub_zero, hf.powerFun_alwaysRejectRule] at hge
      have h_int1 : Integrable (fun _ : Θ ↦ (1 : ℝ)) ν.toJordanDecomposition.posPart :=
        integrable_const 1
      have h_intp : Integrable (powerFun μ f δ) ν.toJordanDecomposition.posPart :=
        integrableOn_univ.mp
          ((hf.continuous_powerFun hcont hδ).continuousOn.integrableOn_compact isCompact_univ)
      have hsub_zero : ∫ θ, (1 - powerFun μ f δ θ) ∂ν.toJordanDecomposition.posPart = 0 := by
        have hle : ∫ θ, powerFun μ f δ θ ∂ν.toJordanDecomposition.posPart ≤
            ∫ θ, (1 : ℝ) ∂ν.toJordanDecomposition.posPart :=
          integral_mono h_intp h_int1 (hf.powerFun_le_one hδ)
        rw [integral_sub h_int1 h_intp]
        linarith
      have h_ae : (fun θ ↦ 1 - powerFun μ f δ θ) =ᵐ[ν.toJordanDecomposition.posPart] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun θ ↦ sub_nonneg.mpr (hf.powerFun_le_one hδ θ))
          (h_int1.sub h_intp)).mp hsub_zero
      have : NeZero ν.toJordanDecomposition.posPart := ⟨hpos⟩
      obtain ⟨θ', hθ'⟩ := h_ae.exists
      have hθ'_one : powerFun μ f δ θ' = 1 := by dsimp only [Pi.zero_apply] at hθ'; linarith
      have hp_one := eq_one_of_exists_eq_one hf hcont
        (mem_powerSet_iff.mpr ⟨δ, hδ, rfl⟩) hθ'_one
      obtain ⟨θ₁, θ₂, hne⟩ := exists_pair_ne Θ
      refine ⟨Measure.dirac θ₁, Measure.dirac θ₂, 0, alwaysRejectRule, inferInstance, inferInstance,
        ⟨{θ₁}ᶜ, (measurableSet_singleton θ₁).compl, by simp, by simp [hne.symm]⟩,
        le_rfl, isRandomizedTest_alwaysRejectRule, ?_⟩
      have hrule : genBayesRule f (Measure.dirac θ₁) (Measure.dirac θ₂) 0 alwaysRejectRule =
          alwaysRejectRule := by
        ext y
        simp only [genBayesRule_apply, alwaysRejectRule_apply, zero_mul,
          integral_dirac (fun θ ↦ f θ y) θ₁]
        rcases eq_or_lt_of_le (hf.nonneg θ₁ y) with h0 | hpos_f
        · rw [ite_eq_right (by linarith), ite_eq_left h0.symm]
        · rw [ite_eq_left hpos_f]
      ext θ
      rw [hp_eq, hp_one θ, hrule, hf.powerFun_alwaysRejectRule]
    · right
      obtain ⟨γ, hγ, hδ_ae⟩ :=
        (isOptimal_signedMeasure_iff_ae_eq_genBayesRule hf ν hpos hneg hδ).mp hopt
      refine ⟨_, _, _, γ,
        isProbabilityMeasure_smul_inv_univ _ hpos,
        isProbabilityMeasure_smul_inv_univ _ hneg,
        mutuallySingular_jordanDecomposition_norm ν,
        (jordanDecomposition_ratio_pos ν hpos hneg).le, hγ, ?_⟩
      rw [hp_eq]
      exact powerFun_congr_ae hδ_ae

/-- On a finite nontrivial parameter space, if `powerSetContinuous μ f` has empty interior, every
power function is either `0` or exactly realized by a generalized Bayes rule. -/
theorem realized_by_genBayesRule_of_finite {Θ Y : Type*}
    [MetricSpace Θ] [Finite Θ] [Nontrivial Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    (hcont : HasTVContinuousMutuallyAbsCont μ f)
    (hint : interior (powerSetContinuous μ f) = ∅)
    {p : C(Θ, ℝ)} (hp : p ∈ powerSetContinuous μ f) :
    (p : Θ → ℝ) = 0 ∨
      ∃ (πPos πNeg : Measure Θ) (c : ℝ) (γ : Y → ℝ),
        IsProbabilityMeasure πPos ∧ IsProbabilityMeasure πNeg ∧ πPos ⟂ₘ πNeg ∧
          0 ≤ c ∧ IsRandomizedTest γ ∧
          (p : Θ → ℝ) = powerFun μ f (genBayesRule f πPos πNeg c γ) :=
  realized_by_genBayesRule_of_isSupportPointSignedMeasure hf hcont
    (isSupportPointSignedMeasure_of_finite hf.convex_powerSetContinuous hint hp)

/-- Repaired general structural theorem: when `powerSetContinuous μ f` has empty interior,
generalized Bayes rules with mutually singular probability priors are uniformly dense in
`powerSetContinuous μ f`. -/
theorem dense_genBayesRule_powerSetContinuous {Θ Y : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [Nontrivial Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    (hcont : HasTVContinuousMutuallyAbsCont μ f)
    (hint : interior (powerSetContinuous μ f) = ∅)
    {p : C(Θ, ℝ)} (hp : p ∈ powerSetContinuous μ f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (πPos πNeg : Measure Θ) (c : ℝ) (γ : Y → ℝ),
      IsProbabilityMeasure πPos ∧ IsProbabilityMeasure πNeg ∧ πPos ⟂ₘ πNeg ∧
        0 ≤ c ∧ IsRandomizedTest γ ∧
        ∀ θ : Θ, |powerFun μ f (genBayesRule f πPos πNeg c γ) θ - p θ| < ε := by
  obtain ⟨z, hz_supp, hz_dist⟩ := dense_isSupportPointSignedMeasure_of_interior_eq_empty
    hf.convex_powerSetContinuous (hf.isClosed_powerSetContinuous hcont) hint hp (half_pos hε)
  rcases realized_by_genBayesRule_of_isSupportPointSignedMeasure hf hcont hz_supp with
    hz_zero | ⟨πPos, πNeg, c, γ, hπPos, hπNeg, hsing, hc, hγ, hz_eq⟩
  · obtain ⟨θ₁, θ₂, hne⟩ := exists_pair_ne Θ
    let πPos : Measure Θ := Measure.dirac θ₁
    let πNeg : Measure Θ := Measure.dirac θ₂
    let δn : ℕ → Y → ℝ := fun n ↦ genBayesRule f πPos πNeg (n : ℝ) alwaysRejectRule
    have hδn : ∀ n : ℕ, IsRandomizedTest (δn n) := fun n ↦
      hf.isRandomizedTest_genBayesRule πPos πNeg n isRandomizedTest_alwaysRejectRule
    have hpt : ∀ θ : Θ, Tendsto (fun n ↦ powerFun μ f (δn n) θ) atTop (𝓝 (0 : ℝ)) := by
      intro θ
      have hfθ₂_pos : ∀ᵐ y ∂(obsMeasure μ f θ₂), 0 < f θ₂ y := by
        have hnull : obsMeasure μ f θ₂ {y | f θ₂ y = 0} = 0 := by
          have hm : MeasurableSet {y | f θ₂ y = 0} :=
            measurableSet_eq_fun (hf.measurable θ₂) measurable_const
          rw [obsMeasure_apply, withDensity_apply _ hm]
          refine (lintegral_eq_zero_iff'
            (ENNReal.measurable_ofReal.comp (hf.measurable θ₂)).aemeasurable).mpr ?_
          filter_upwards [ae_restrict_mem hm] with y hy
          have hy' : f θ₂ y = 0 := hy
          simp [hy']
        rw [ae_iff]
        convert hnull using 2
        ext y
        simp [lt_iff_le_and_ne, hf.nonneg θ₂ y, eq_comm]
      have hfθ_pos : ∀ᵐ y ∂(obsMeasure μ f θ), 0 < f θ₂ y := (hcont.absCont θ θ₂).ae_le hfθ₂_pos
      have h_ae_lim : ∀ᵐ y ∂(obsMeasure μ f θ), Tendsto (fun n : ℕ ↦ δn n y) atTop (𝓝 (0 : ℝ)) := by
        filter_upwards [hfθ_pos] with y hy_pos
        obtain ⟨N, hN⟩ := exists_nat_gt (f θ₁ y / f θ₂ y)
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have hlt : f θ₁ y < (n : ℝ) * f θ₂ y := by
          have h1 : f θ₁ y / f θ₂ y < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
          exact (div_lt_iff₀ hy_pos).mp h1
        have hint1 : ∫ t, f t y ∂πPos = f θ₁ y := integral_dirac (fun t ↦ f t y) θ₁
        have hint2 : ∫ t, f t y ∂πNeg = f θ₂ y := integral_dirac (fun t ↦ f t y) θ₂
        have h1' : ¬ (n : ℝ) * ∫ t, f t y ∂πNeg < ∫ t, f t y ∂πPos := by
          rw [hint1, hint2]; exact hlt.not_gt
        have h2' : ¬ ∫ t, f t y ∂πPos = (n : ℝ) * ∫ t, f t y ∂πNeg := by
          rw [hint1, hint2]; exact hlt.ne
        dsimp only [δn]
        rw [genBayesRule_apply, ite_eq_right h1', ite_eq_right h2']
      let _ := hf.isProbabilityMeasure_obsMeasure θ
      have hint0 : (0 : ℝ) = ∫ _ : Y, (0 : ℝ) ∂(obsMeasure μ f θ) := by simp
      simp_rw [hf.powerFun_eq_testPower _ θ, testPower_def]
      rw [hint0]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (hδn n).measurable.aestronglyMeasurable) (integrable_const 1)
        (fun n ↦ Filter.Eventually.of_forall fun y ↦ ?_) h_ae_lim
      rw [Real.norm_eq_abs, abs_of_nonneg ((hδn n).nonneg y)]
      exact (hδn n).le_one y
    obtain ⟨N, hN⟩ := tendsto_uniform_powerFun_of_pointwise hf hcont hδn continuous_const hpt
      (ε / 2) (half_pos hε)
    refine ⟨πPos, πNeg, (N : ℝ), alwaysRejectRule, inferInstance, inferInstance,
      ⟨{θ₁}ᶜ, (measurableSet_singleton θ₁).compl,
        by dsimp only [πPos]; simp, by dsimp only [πNeg]; simp [hne.symm]⟩,
      Nat.cast_nonneg N, isRandomizedTest_alwaysRejectRule, fun θ ↦ ?_⟩
    have h1 : |powerFun μ f (δn N) θ| < ε / 2 := by simpa using hN N le_rfl θ
    have h2 : |p θ| < ε / 2 := by
      have hpz : |z θ - p θ| ≤ ‖z - p‖ := ContinuousMap.norm_coe_le_norm (z - p) θ
      have h0 : z θ = 0 := congrFun hz_zero θ
      simpa [h0] using hpz.trans_lt hz_dist
    calc |powerFun μ f (δn N) θ - p θ|
      _ ≤ |powerFun μ f (δn N) θ| + |p θ| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  · refine ⟨πPos, πNeg, c, γ, hπPos, hπNeg, hsing, hc, hγ, fun θ ↦ ?_⟩
    have hpz : |z θ - p θ| ≤ ‖z - p‖ := ContinuousMap.norm_coe_le_norm (z - p) θ
    have hzeq : z θ = powerFun μ f (genBayesRule f πPos πNeg c γ) θ := congrFun hz_eq θ
    rw [← hzeq]
    exact (hpz.trans_lt hz_dist).trans (half_lt_self hε)

/-- Deterministic specialization of `realized_by_genBayesRule_of_isSupportPointSignedMeasure`
when every generalized Bayes boundary has `μ`-measure zero. -/
theorem realized_by_detGenBayesRule_of_isSupportPointSignedMeasure {Θ Y : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [Nontrivial Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    (hcont : HasTVContinuousMutuallyAbsCont μ f)
    (hzero : ∀ (πPos πNeg : Measure Θ) [IsProbabilityMeasure πPos] [IsProbabilityMeasure πNeg]
      (c : ℝ), πPos ⟂ₘ πNeg → 0 ≤ c → μ (genBayesBoundary f πPos πNeg c) = 0)
    {p : C(Θ, ℝ)} (hp : IsSupportPointSignedMeasure (powerSetContinuous μ f) p) :
    (p : Θ → ℝ) = 0 ∨
      ∃ (πPos πNeg : Measure Θ) (c : ℝ),
        IsProbabilityMeasure πPos ∧ IsProbabilityMeasure πNeg ∧ πPos ⟂ₘ πNeg ∧
          0 ≤ c ∧ (p : Θ → ℝ) = powerFun μ f (genBayesRule f πPos πNeg c alwaysRejectRule) := by
  rcases realized_by_genBayesRule_of_isSupportPointSignedMeasure hf hcont hp with
    hp0 | ⟨πPos, πNeg, c, γ, hπPos, hπNeg, hsing, hc, _, hpeq⟩
  · exact Or.inl hp0
  · refine Or.inr ⟨πPos, πNeg, c, hπPos, hπNeg, hsing, hc, ?_⟩
    have h_ae : genBayesRule f πPos πNeg c γ =ᵐ[μ]
        genBayesRule f πPos πNeg c alwaysRejectRule := by
      have hsub : {y | genBayesRule f πPos πNeg c γ y ≠
          genBayesRule f πPos πNeg c alwaysRejectRule y} ⊆ genBayesBoundary f πPos πNeg c := by
        intro y hy
        by_contra hnot
        exact hy (genBayesRule_eq_of_notMem_boundary γ alwaysRejectRule hnot)
      exact measure_mono_null hsub (hzero πPos πNeg c hsing hc)
    rw [hpeq, powerFun_congr_ae h_ae]

/-- Deterministic specialization of `realized_by_genBayesRule_of_finite` when every generalized
Bayes boundary has `μ`-measure zero. -/
theorem realized_by_detGenBayesRule_of_finite {Θ Y : Type*}
    [MetricSpace Θ] [Finite Θ] [Nontrivial Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    (hcont : HasTVContinuousMutuallyAbsCont μ f)
    (hint : interior (powerSetContinuous μ f) = ∅)
    (hzero : ∀ (πPos πNeg : Measure Θ) [IsProbabilityMeasure πPos] [IsProbabilityMeasure πNeg]
      (c : ℝ), πPos ⟂ₘ πNeg → 0 ≤ c → μ (genBayesBoundary f πPos πNeg c) = 0)
    {p : C(Θ, ℝ)} (hp : p ∈ powerSetContinuous μ f) :
    (p : Θ → ℝ) = 0 ∨
      ∃ (πPos πNeg : Measure Θ) (c : ℝ),
        IsProbabilityMeasure πPos ∧ IsProbabilityMeasure πNeg ∧ πPos ⟂ₘ πNeg ∧
          0 ≤ c ∧ (p : Θ → ℝ) = powerFun μ f (genBayesRule f πPos πNeg c alwaysRejectRule) :=
  realized_by_detGenBayesRule_of_isSupportPointSignedMeasure hf hcont hzero
    (isSupportPointSignedMeasure_of_finite hf.convex_powerSetContinuous hint hp)

/-- Deterministic uniform density theorem: when `powerSetContinuous μ f` has empty interior and
every generalized Bayes boundary has `μ`-measure zero, deterministic generalized Bayes rules
with `γ = alwaysRejectRule` are uniformly dense in `powerSetContinuous μ f`. -/
theorem dense_detGenBayesRule_powerSetContinuous {Θ Y : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [Nontrivial Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    (hcont : HasTVContinuousMutuallyAbsCont μ f)
    (hint : interior (powerSetContinuous μ f) = ∅)
    (hzero : ∀ (πPos πNeg : Measure Θ) [IsProbabilityMeasure πPos] [IsProbabilityMeasure πNeg]
      (c : ℝ), πPos ⟂ₘ πNeg → 0 ≤ c → μ (genBayesBoundary f πPos πNeg c) = 0)
    {p : C(Θ, ℝ)} (hp : p ∈ powerSetContinuous μ f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (πPos πNeg : Measure Θ) (c : ℝ),
      IsProbabilityMeasure πPos ∧ IsProbabilityMeasure πNeg ∧ πPos ⟂ₘ πNeg ∧
        0 ≤ c ∧ ∀ θ : Θ,
          |powerFun μ f (genBayesRule f πPos πNeg c alwaysRejectRule) θ - p θ| < ε := by
  obtain ⟨πPos, πNeg, c, γ, hπPos, hπNeg, hsing, hc, _, happrox⟩ :=
    dense_genBayesRule_powerSetContinuous hf hcont hint hp hε
  have h_ae : genBayesRule f πPos πNeg c γ =ᵐ[μ]
      genBayesRule f πPos πNeg c alwaysRejectRule := by
    have hsub : {y | genBayesRule f πPos πNeg c γ y ≠
        genBayesRule f πPos πNeg c alwaysRejectRule y} ⊆ genBayesBoundary f πPos πNeg c := by
      intro y hy
      by_contra hnot
      exact hy (genBayesRule_eq_of_notMem_boundary γ alwaysRejectRule hnot)
    exact measure_mono_null hsub (hzero πPos πNeg c hsing hc)
  refine ⟨πPos, πNeg, c, hπPos, hπNeg, hsing, hc, fun θ ↦ ?_⟩
  rw [← powerFun_congr_ae h_ae]
  exact happrox θ

end Papers.arxiv_2505_17851
