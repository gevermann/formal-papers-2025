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

public import PaperLib.Probability.Cdf.QuantileConvergence
public import Papers.arxiv_2505_17851.Defs
public import Papers.arxiv_2505_17851.ExponentialFamily
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Papers.arxiv_2505_17851.CompositeIntegrated
import Papers.arxiv_2505_17851.ProspectConcavity
import Papers.arxiv_2505_17851.SimpleNullModels
import Papers.arxiv_2505_17851.StructuralResults
import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Normal Two-Sided Example and `β = 1` Symmetry (Section IV-B)

This module formalizes Section IV-B of the paper (`arXiv:2505.17851v1`) under standard Lean axioms:

1. **Level-`α` normal two-sided rule family**: `normalTwoSidedUpper`, `normalTwoSidedRule`, strict
   ordering `lt_normalTwoSidedUpper`, closed-form CDF power formula `powerFun_normalTwoSidedRule`,
   size identity `powerFun_normalTwoSidedRule_zero`, exact reduction
   `simpleNull_normal_detTwoSided_reduction`, and existence of an optimal level-`α` two-sided rule
   (`simpleNull_normal_exists_optimal_normalTwoSidedRule`).
2. **Weighted Lebesgue prospect objective**: `normalSimpleAltPrior` and
   `normalSimple_lebesgue_exists_normalTwoSidedRule` reducing the `β`-weighted Lebesgue problem over
   `Θ = [-1, 1]` to a grid search over `ℓ ≤ stdNormalQuantile α`.
3. **Power bound and `β = 1` symmetry (`α = 1/10, v = 69/100`)**:
   `normal_powerFun_le_two_fifths_of_size_one_tenth` proves `p(θ; δ) ≤ 2 / 5` on `[-1, 1]` for all
   size-`1/10` randomized rules; combined with `strictConcaveOn_prospectWeight_69_100` from
   `ProspectConcavity.lean`, `normalSimple_beta_one_symm_optimal` deduces symmetry
   `p(θ; δ*) = p(-θ; δ*)` for every optimal rule and uniqueness/optimality of
   `ℓ* = stdNormalQuantile (1 / 20)`.

## Source correspondence

Corresponds to `arXiv_SongDulekGezici.tex` (`arXiv:2505.17851v1`):
- Section IV-B (`lines 495–553`) — `normalTwoSidedUpper`, `normalTwoSidedRule`,
  `powerFun_normalTwoSidedRule`, `normalSimpleAltPrior`,
  `normalSimple_lebesgue_exists_normalTwoSidedRule`,
  `normal_powerFun_le_two_fifths_of_size_one_tenth`, `normalSimple_beta_one_symm_optimal`
-/

public section

namespace Papers.arxiv_2505_17851

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

/-! ### 1. Normal Two-Sided Threshold Family and Section IV-B Reduction -/

section NormalTwoSided

/-- Upper rejection threshold `u_ℓ(α) = Φ⁻¹(1 - (α - Φ(ℓ)))` in `EReal` for a level-`α`
deterministic two-sided normal test with lower threshold `ℓ ≤ Φ⁻¹(α)`. -/
noncomputable def normalTwoSidedUpper (α : ℝ) (ℓ : EReal) : EReal :=
  if ℓ = ⊥ then (stdNormalQuantile (1 - α) : EReal)
  else if ℓ = ⊤ then (⊤ : EReal)
  else if ℓ.toReal < stdNormalQuantile α then
    (stdNormalQuantile (1 - (α - cdf (gaussianReal 0 1) ℓ.toReal)) : EReal)
  else (⊤ : EReal)

/-- Unapplied definitional equality for `normalTwoSidedUpper`. -/
theorem normalTwoSidedUpper_def (α : ℝ) :
    normalTwoSidedUpper α = fun ℓ ↦
      if ℓ = ⊥ then (stdNormalQuantile (1 - α) : EReal)
      else if ℓ = ⊤ then (⊤ : EReal)
      else if ℓ.toReal < stdNormalQuantile α then
        (stdNormalQuantile (1 - (α - cdf (gaussianReal 0 1) ℓ.toReal)) : EReal)
      else (⊤ : EReal) := (rfl)

/-- Lower infinite threshold case of `normalTwoSidedUpper`. -/
@[simp] theorem normalTwoSidedUpper_bot (α : ℝ) :
    normalTwoSidedUpper α ⊥ = (stdNormalQuantile (1 - α) : EReal) := by
  simp [normalTwoSidedUpper]

/-- Upper infinite threshold case of `normalTwoSidedUpper`. -/
@[simp] theorem normalTwoSidedUpper_top (α : ℝ) :
    normalTwoSidedUpper α ⊤ = (⊤ : EReal) := by
  simp [normalTwoSidedUpper]

/-- Finite lower threshold case of `normalTwoSidedUpper`. -/
@[simp] theorem normalTwoSidedUpper_coe (α ℓ₀ : ℝ) :
    normalTwoSidedUpper α (ℓ₀ : EReal) =
      if ℓ₀ < stdNormalQuantile α then
        (stdNormalQuantile (1 - (α - cdf (gaussianReal 0 1) ℓ₀)) : EReal)
      else (⊤ : EReal) := by
  simp [normalTwoSidedUpper]

/-- Deterministic level-`α` two-sided normal decision rule `δ̃_ℓ` from Section IV-B. -/
noncomputable def normalTwoSidedRule (α : ℝ) (ℓ : EReal) : ℝ → ℝ :=
  detTwoSidedStatRule id ℓ (normalTwoSidedUpper α ℓ)

/-- Unapplied definitional equality for `normalTwoSidedRule`. -/
theorem normalTwoSidedRule_def (α : ℝ) (ℓ : EReal) :
    normalTwoSidedRule α ℓ = detTwoSidedStatRule id ℓ (normalTwoSidedUpper α ℓ) := (rfl)

/-- Pointwise evaluation of `normalTwoSidedRule`. -/
@[simp, grind =] theorem normalTwoSidedRule_apply (α : ℝ) (ℓ : EReal) (y : ℝ) :
    normalTwoSidedRule α ℓ y = detTwoSidedStatRule id ℓ (normalTwoSidedUpper α ℓ) y := (rfl)

/-- Measurability and `[0, 1]`-boundedness of `normalTwoSidedRule`. -/
theorem isRandomizedTest_normalTwoSidedRule (α : ℝ) (ℓ : EReal) :
    IsRandomizedTest (normalTwoSidedRule α ℓ) :=
  isRandomizedTest_detTwoSidedStatRule measurable_id ℓ (normalTwoSidedUpper α ℓ)

private lemma cdf_lt_of_lt_stdNormalQuantile {α ℓ₀ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hℓ : ℓ₀ < stdNormalQuantile α) : cdf (gaussianReal 0 1) ℓ₀ < α := by
  have h1 := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero) hℓ
  rwa [cdf_gaussianReal_stdNormalQuantile hα.1 hα.2] at h1

private lemma cdf_eq_of_eq_stdNormalQuantile {α ℓ₀ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hℓ : ℓ₀ = stdNormalQuantile α) : cdf (gaussianReal 0 1) ℓ₀ = α := by
  rw [hℓ, cdf_gaussianReal_stdNormalQuantile hα.1 hα.2]

private lemma setIntegral_Ioi_gaussianLocationDensity (θ a : ℝ) :
    ∫ y in Ioi a, gaussianLocationDensity 1 θ y ∂volume =
      1 - cdf (gaussianReal 0 1) (a - θ) := by
  have hgauss : ∫ y in Ioi a, gaussianLocationDensity 1 θ y ∂volume =
      ∫ y in Ioi a, gaussianPDFReal θ 1 y ∂volume := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    exact gaussianLocationDensity_one_eq_gaussianPDFReal θ y
  rw [hgauss, TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf θ one_ne_zero a]
  simp only [NNReal.coe_one, Real.sqrt_one, div_one]
  rw [← TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  congr 1; ring

private lemma setIntegral_Ici_gaussianLocationDensity (θ a : ℝ) :
    ∫ y in Ici a, gaussianLocationDensity 1 θ y ∂volume =
      1 - cdf (gaussianReal 0 1) (a - θ) := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi, setIntegral_Ioi_gaussianLocationDensity]

private lemma setIntegral_Iic_gaussianLocationDensity (θ a : ℝ) :
    ∫ y in Iic a, gaussianLocationDensity 1 θ y ∂volume =
      cdf (gaussianReal 0 1) (a - θ) := by
  have hf := isDensityFamily_gaussianLocationDensity zero_lt_one
  have hadd := MeasureTheory.integral_add_compl (s := Iic a) measurableSet_Iic (hf.integrable θ)
  rw [Set.compl_Iic, setIntegral_Ioi_gaussianLocationDensity, hf.integral_eq_one θ] at hadd
  linarith

private lemma powerFun_indicator_gaussianLocationDensity {S : Set ℝ} (hS : MeasurableSet S)
    (θ : ℝ) :
    powerFun volume (gaussianLocationDensity 1) (S.indicator fun _ ↦ (1 : ℝ)) θ =
      ∫ y in S, gaussianLocationDensity 1 θ y ∂volume := by
  rw [powerFun_apply, ← integral_indicator hS]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ S <;> simp [hy]

private lemma normalDetRulePower_bot_coe (b θ : ℝ) :
    powerFun volume (gaussianLocationDensity 1)
        (detTwoSidedStatRule id (⊥ : EReal) (b : EReal)) θ =
      1 - cdf (gaussianReal 0 1) (b - θ) := by
  have heq : detTwoSidedStatRule id (⊥ : EReal) (b : EReal) =
      (Ici b).indicator (fun _ ↦ (1 : ℝ)) := by
    ext y; by_cases hy : b ≤ y <;> simp [detTwoSidedStatRule_apply, hy]
  rw [heq, powerFun_indicator_gaussianLocationDensity measurableSet_Ici θ,
    setIntegral_Ici_gaussianLocationDensity]

private lemma normalDetRulePower_bot_top (θ : ℝ) :
    powerFun volume (gaussianLocationDensity 1)
        (detTwoSidedStatRule id (⊥ : EReal) (⊤ : EReal)) θ = 0 := by
  have heq : detTwoSidedStatRule id (⊥ : EReal) (⊤ : EReal) = alwaysAcceptRule := by
    ext y; simp [detTwoSidedStatRule_apply]
  rw [heq]
  exact powerFun_alwaysAcceptRule volume (gaussianLocationDensity 1) θ

private lemma normalDetRulePower_coe_top (a θ : ℝ) :
    powerFun volume (gaussianLocationDensity 1)
        (detTwoSidedStatRule id (a : EReal) (⊤ : EReal)) θ =
      cdf (gaussianReal 0 1) (a - θ) := by
  have heq : detTwoSidedStatRule id (a : EReal) (⊤ : EReal) =
      (Iic a).indicator (fun _ ↦ (1 : ℝ)) := by
    ext y; by_cases hy : y ≤ a <;> simp [detTwoSidedStatRule_apply, hy]
  rw [heq, powerFun_indicator_gaussianLocationDensity measurableSet_Iic θ,
    setIntegral_Iic_gaussianLocationDensity]

private lemma normalDetRulePower_coe_coe {a b : ℝ} (hab : a ≤ b) (θ : ℝ) :
    powerFun volume (gaussianLocationDensity 1)
        (detTwoSidedStatRule id (a : EReal) (b : EReal)) θ =
      cdf (gaussianReal 0 1) (a - θ) + (1 - cdf (gaussianReal 0 1) (b - θ)) := by
  have hf := isDensityFamily_gaussianLocationDensity zero_lt_one
  have hae : detTwoSidedStatRule id (a : EReal) (b : EReal) =ᵐ[volume]
      fun y ↦ (Iic a).indicator (fun _ ↦ (1 : ℝ)) y + (Ici b).indicator (fun _ ↦ (1 : ℝ)) y := by
    have hne : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ a := by
      rw [ae_iff, show {y : ℝ | ¬ y ≠ a} = {a} by ext y; simp, Real.volume_singleton]
    filter_upwards [hne] with y hy
    rw [detTwoSidedStatRule_apply]
    simp only [EReal.coe_le_coe_iff, indicator_apply, mem_Iic, mem_Ici]
    by_cases h1 : y ≤ a
    · have h2 : ¬ b ≤ y := fun hb ↦ hy (le_antisymm h1 (hab.trans hb))
      simp [h1, h2]
    · by_cases h2 : b ≤ y <;> simp [h1, h2]
  rw [powerFun_congr_ae hae, powerFun_apply]
  have heq1 : (fun y ↦ (Iic a).indicator (fun _ ↦ (1 : ℝ)) y *
      gaussianLocationDensity 1 θ y) = (Iic a).indicator (gaussianLocationDensity 1 θ) := by
    ext y; by_cases hy : y ∈ Iic a <;> simp [hy]
  have heq2 : (fun y ↦ (Ici b).indicator (fun _ ↦ (1 : ℝ)) y *
      gaussianLocationDensity 1 θ y) = (Ici b).indicator (gaussianLocationDensity 1 θ) := by
    ext y; by_cases hy : y ∈ Ici b <;> simp [hy]
  have hint1 : Integrable (fun y ↦ (Iic a).indicator (fun _ ↦ (1 : ℝ)) y *
      gaussianLocationDensity 1 θ y) volume := by
    rw [heq1]; exact (hf.integrable θ).indicator measurableSet_Iic
  have hint2 : Integrable (fun y ↦ (Ici b).indicator (fun _ ↦ (1 : ℝ)) y *
      gaussianLocationDensity 1 θ y) volume := by
    rw [heq2]; exact (hf.integrable θ).indicator measurableSet_Ici
  have hsplit : (fun y ↦ ((Iic a).indicator (fun _ ↦ (1 : ℝ)) y +
      (Ici b).indicator (fun _ ↦ (1 : ℝ)) y) * gaussianLocationDensity 1 θ y) =
      fun y ↦ (Iic a).indicator (fun _ ↦ (1 : ℝ)) y * gaussianLocationDensity 1 θ y +
        (Ici b).indicator (fun _ ↦ (1 : ℝ)) y * gaussianLocationDensity 1 θ y := by
    ext y; ring
  rw [hsplit, integral_add hint1 hint2, heq1, heq2,
    integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ici,
    setIntegral_Iic_gaussianLocationDensity, setIntegral_Ici_gaussianLocationDensity]

private lemma normalDetRulePower_bot_bot (θ : ℝ) :
    powerFun volume (gaussianLocationDensity 1)
        (detTwoSidedStatRule id (⊥ : EReal) (⊥ : EReal)) θ = 1 := by
  have heq : detTwoSidedStatRule id (⊥ : EReal) (⊥ : EReal) = alwaysRejectRule := by
    ext y; simp [detTwoSidedStatRule_apply]
  rw [heq]
  exact (isDensityFamily_gaussianLocationDensity zero_lt_one).powerFun_alwaysRejectRule θ

private lemma normalDetRulePower_top_top (θ : ℝ) :
    powerFun volume (gaussianLocationDensity 1)
        (detTwoSidedStatRule id (⊤ : EReal) (⊤ : EReal)) θ = 1 := by
  have heq : detTwoSidedStatRule id (⊤ : EReal) (⊤ : EReal) = alwaysRejectRule := by
    ext y; simp [detTwoSidedStatRule_apply]
  rw [heq]
  exact (isDensityFamily_gaussianLocationDensity zero_lt_one).powerFun_alwaysRejectRule θ

/-- Strict separation `ℓ < normalTwoSidedUpper α ℓ` for all `α ∈ (0, 1)` and `ℓ ≤ Φ⁻¹(α)`. -/
theorem lt_normalTwoSidedUpper {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {ℓ : EReal}
    (hℓ : ℓ ≤ (stdNormalQuantile α : EReal)) : ℓ < normalTwoSidedUpper α ℓ := by
  induction ℓ using EReal.rec with
  | bot =>
    rw [normalTwoSidedUpper_bot]
    exact EReal.bot_lt_coe _
  | top => exact absurd hℓ (not_le_of_gt (EReal.coe_lt_top _))
  | coe ℓ₀ =>
    rw [normalTwoSidedUpper_coe]
    split_ifs with hlt
    · have hcdf_pos : 0 < cdf (gaussianReal 0 1) ℓ₀ :=
        TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero ℓ₀
      have hcdf_lt : cdf (gaussianReal 0 1) ℓ₀ < α := cdf_lt_of_lt_stdNormalQuantile hα hlt
      have hmem1 : cdf (gaussianReal 0 1) ℓ₀ ∈ Ioo (0 : ℝ) 1 :=
        ⟨hcdf_pos, hcdf_lt.trans hα.2⟩
      have hmem2 : 1 - (α - cdf (gaussianReal 0 1) ℓ₀) ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hα.2, hcdf_pos], by linarith⟩
      have hlt_q : cdf (gaussianReal 0 1) ℓ₀ < 1 - (α - cdf (gaussianReal 0 1) ℓ₀) := by
        linarith [hα.2]
      have hq := strictMonoOn_stdNormalQuantile hmem1 hmem2 hlt_q
      rw [stdNormalQuantile_cdf_gaussianReal ℓ₀] at hq
      exact EReal.coe_lt_coe_iff.mpr hq
    · exact EReal.coe_lt_top ℓ₀

/-- Closed-form power of `normalTwoSidedRule α ℓ` under `N(θ, 1)` matching Section IV-B
(`line 504`). -/
theorem powerFun_normalTwoSidedRule {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {ℓ : EReal}
    (hℓ : ℓ ≤ (stdNormalQuantile α : EReal)) (θ : ℝ) :
    powerFun volume (gaussianLocationDensity 1) (normalTwoSidedRule α ℓ) θ =
      if ℓ = ⊥ then 1 - cdf (gaussianReal 0 1) (stdNormalQuantile (1 - α) - θ)
      else if ℓ = ⊤ then 1
      else if ℓ.toReal < stdNormalQuantile α then
        cdf (gaussianReal 0 1) (ℓ.toReal - θ) +
          (1 - cdf (gaussianReal 0 1)
            (stdNormalQuantile (1 - (α - cdf (gaussianReal 0 1) ℓ.toReal)) - θ))
      else cdf (gaussianReal 0 1) (ℓ.toReal - θ) := by
  have hlt := (lt_normalTwoSidedUpper hα hℓ).le
  rw [normalTwoSidedRule_def]
  induction ℓ using EReal.rec with
  | bot =>
    rw [normalTwoSidedUpper_bot, normalDetRulePower_bot_coe]
    simp
  | top => exact absurd hℓ (not_le_of_gt (EReal.coe_lt_top _))
  | coe ℓ₀ =>
    rw [normalTwoSidedUpper_coe]
    simp only [EReal.coe_ne_bot, ↓reduceIte, EReal.coe_ne_top, EReal.toReal_coe]
    by_cases hlt' : ℓ₀ < stdNormalQuantile α
    · simp only [hlt', ↓reduceIte]
      have hle' : (ℓ₀ : EReal) ≤
          (stdNormalQuantile (1 - (α - cdf (gaussianReal 0 1) ℓ₀)) : EReal) := by
        rw [normalTwoSidedUpper_coe, ite_eq_left hlt'] at hlt
        exact hlt
      exact normalDetRulePower_coe_coe (EReal.coe_le_coe_iff.mp hle') θ
    · simp only [hlt', ↓reduceIte]
      exact normalDetRulePower_coe_top ℓ₀ θ

/-- Lower-infinite specialization of `powerFun_normalTwoSidedRule`. -/
theorem powerFun_normalTwoSidedRule_bot {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    powerFun volume (gaussianLocationDensity 1) (normalTwoSidedRule α ⊥) θ =
      1 - cdf (gaussianReal 0 1) (stdNormalQuantile (1 - α) - θ) := by
  rw [powerFun_normalTwoSidedRule hα bot_le θ]; simp

/-- Finite-threshold specialization of `powerFun_normalTwoSidedRule`. -/
theorem powerFun_normalTwoSidedRule_coe {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {ℓ₀ : ℝ}
    (hℓ : ℓ₀ ≤ stdNormalQuantile α) (θ : ℝ) :
    powerFun volume (gaussianLocationDensity 1) (normalTwoSidedRule α (ℓ₀ : EReal)) θ =
      if ℓ₀ < stdNormalQuantile α then
        cdf (gaussianReal 0 1) (ℓ₀ - θ) +
          (1 - cdf (gaussianReal 0 1)
            (stdNormalQuantile (1 - (α - cdf (gaussianReal 0 1) ℓ₀)) - θ))
      else cdf (gaussianReal 0 1) (ℓ₀ - θ) := by
  rw [powerFun_normalTwoSidedRule hα (EReal.coe_le_coe_iff.mpr hℓ) θ]; simp

/-- Every `normalTwoSidedRule α ℓ` with `ℓ ≤ Φ⁻¹(α)` has exact Type I error `p(0; δ̃_ℓ) = α`. -/
theorem powerFun_normalTwoSidedRule_zero {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {ℓ : EReal}
    (hℓ : ℓ ≤ (stdNormalQuantile α : EReal)) :
    powerFun volume (gaussianLocationDensity 1) (normalTwoSidedRule α ℓ) 0 = α := by
  induction ℓ using EReal.rec with
  | bot =>
    rw [powerFun_normalTwoSidedRule_bot hα 0, sub_zero,
      cdf_gaussianReal_stdNormalQuantile (sub_pos.mpr hα.2) (sub_lt_self 1 hα.1)]
    ring
  | top => exact absurd hℓ (not_le_of_gt (EReal.coe_lt_top _))
  | coe ℓ₀ =>
    have hℓ_le : ℓ₀ ≤ stdNormalQuantile α := EReal.coe_le_coe_iff.mp hℓ
    rw [powerFun_normalTwoSidedRule_coe hα hℓ_le 0]
    split_ifs with hlt
    · have hcdf_pos := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero ℓ₀
      have hcdf_lt := cdf_lt_of_lt_stdNormalQuantile hα hlt
      rw [sub_zero, sub_zero, cdf_gaussianReal_stdNormalQuantile
        (by linarith [hα.2, hcdf_pos]) (by linarith)]
      ring
    · have heq : ℓ₀ = stdNormalQuantile α := le_antisymm hℓ_le (not_lt.mp hlt)
      rw [sub_zero, cdf_eq_of_eq_stdNormalQuantile hα heq]

/-- Any deterministic two-sided rule `detTwoSidedStatRule id ℓ u` (`ℓ < u`) with size `α` at
`θ₀ = 0` equals `normalTwoSidedRule α ℓ` with `ℓ ≤ Φ⁻¹(α)`. -/
theorem simpleNull_normal_detTwoSided_reduction {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {ℓ u : EReal} (hℓu : ℓ < u)
    (hsize : powerFun volume (gaussianLocationDensity 1) (detTwoSidedStatRule id ℓ u) 0 = α) :
    ℓ ≤ (stdNormalQuantile α : EReal) ∧ u = normalTwoSidedUpper α ℓ ∧
      detTwoSidedStatRule id ℓ u = normalTwoSidedRule α ℓ := by
  induction ℓ using EReal.rec with
  | top => exact absurd hℓu (not_lt_of_ge le_top)
  | bot =>
    have hu_eq : u = normalTwoSidedUpper α (⊥ : EReal) := by
      induction u using EReal.rec with
      | bot => exact absurd hℓu (lt_irrefl ⊥)
      | top =>
        rw [normalDetRulePower_bot_top] at hsize
        linarith [hα.1]
      | coe u₀ =>
        rw [normalDetRulePower_bot_coe, sub_zero] at hsize
        have hcdf : cdf (gaussianReal 0 1) u₀ = 1 - α := by linarith
        have hq : u₀ = stdNormalQuantile (1 - α) := by
          rw [← hcdf, stdNormalQuantile_cdf_gaussianReal]
        rw [normalTwoSidedUpper_bot, hq]
    exact ⟨bot_le, hu_eq, by rw [normalTwoSidedRule_def, hu_eq]⟩
  | coe ℓ₀ =>
    have hmatch : (ℓ₀ : EReal) ≤ (stdNormalQuantile α : EReal) ∧
        u = normalTwoSidedUpper α (ℓ₀ : EReal) := by
      induction u using EReal.rec with
      | bot => exact absurd hℓu (not_lt_of_ge (EReal.bot_lt_coe ℓ₀).le)
      | top =>
        rw [normalDetRulePower_coe_top, sub_zero] at hsize
        have hq : ℓ₀ = stdNormalQuantile α := by
          rw [← hsize, stdNormalQuantile_cdf_gaussianReal]
        refine ⟨EReal.coe_le_coe_iff.mpr hq.le, ?_⟩
        rw [normalTwoSidedUpper_coe, hq, ite_eq_right (lt_irrefl _)]
      | coe u₀ =>
        rw [normalDetRulePower_coe_coe (EReal.coe_le_coe_iff.mp hℓu.le), sub_zero, sub_zero]
          at hsize
        have hpos : 0 < 1 - cdf (gaussianReal 0 1) u₀ :=
          sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero u₀)
        have hcdf_lt : cdf (gaussianReal 0 1) ℓ₀ < α := by linarith
        have hmem_l : cdf (gaussianReal 0 1) ℓ₀ ∈ Ioo (0 : ℝ) 1 :=
          ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero ℓ₀, hcdf_lt.trans hα.2⟩
        have hlt_q : ℓ₀ < stdNormalQuantile α := by
          have := strictMonoOn_stdNormalQuantile hmem_l hα hcdf_lt
          rwa [stdNormalQuantile_cdf_gaussianReal] at this
        have hcdf_u : cdf (gaussianReal 0 1) u₀ = 1 - (α - cdf (gaussianReal 0 1) ℓ₀) := by
          linarith
        have hu_eq : u₀ = stdNormalQuantile (1 - (α - cdf (gaussianReal 0 1) ℓ₀)) := by
          rw [← hcdf_u, stdNormalQuantile_cdf_gaussianReal]
        refine ⟨EReal.coe_le_coe_iff.mpr hlt_q.le, ?_⟩
        rw [normalTwoSidedUpper_coe, ite_eq_left hlt_q, hu_eq]
    exact ⟨hmatch.1, hmatch.2, by rw [normalTwoSidedRule_def, hmatch.2]⟩

private lemma powerFun_gaussian_coe (δ : ℝ → ℝ) (θ : Icc (-1 : ℝ) 1) :
    powerFun volume (fun η : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 η) δ θ =
      powerFun volume (gaussianLocationDensity 1) δ (θ : ℝ) := by
  rw [powerFun_apply, powerFun_apply]

/-- Existence of an optimal `normalTwoSidedRule α ℓ*` (`ℓ* ≤ Φ⁻¹(α)`) for any simple-null
normal testing problem on `Θ = [-1, 1]` with `θ₀ = 0`, regular utility `g` having positive
derivative on `(0, 1)`, and any probability prior `Λ₁` on `Θ₁ = [-1, 1] \ {0}`. -/
theorem simpleNull_normal_exists_optimal_normalTwoSidedRule
    (Λ₁ : Measure ({θ : Icc (-1 : ℝ) 1 | θ ≠ ⟨0, by norm_num, by norm_num⟩} : Set (Icc (-1 : ℝ) 1)))
    [IsProbabilityMeasure Λ₁] {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {g : ℝ → ℝ} (hg : IsRegularUtility g) (hg_pos : HasPosDerivOnOpenUnit g) :
    let θ₀ : Icc (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
    let Θ₁ : Set (Icc (-1 : ℝ) 1) := {θ : Icc (-1 : ℝ) 1 | θ ≠ θ₀}
    let f : Icc (-1 : ℝ) 1 → ℝ → ℝ := fun θ ↦ gaussianLocationDensity 1 θ
    ∃ ℓ : EReal, ℓ ≤ (stdNormalQuantile α : EReal) ∧
      IsOptimalSimpleNull volume f θ₀ Θ₁ g Λ₁ α (normalTwoSidedRule α ℓ) ∧
      powerFun volume f (normalTwoSidedRule α ℓ) θ₀ = α := by
  intro θ₀ Θ₁ f
  let θ₀' : (Icc (-1 : ℝ) 1) := θ₀
  let Θ₁' : Set (Icc (-1 : ℝ) 1) := Θ₁
  have h1 : IsCompact (Icc (-1 : ℝ) 1) := isCompact_Icc
  let Λ₁' : Measure ({θ : Icc (-1 : ℝ) 1 | θ ≠ θ₀'} : Set (Icc (-1 : ℝ) 1)) := Λ₁
  obtain ⟨ℓ, u, hℓu, hopt, hsize⟩ := simpleNull_gaussianLocation_det zero_lt_one h1 θ₀' Θ₁' Λ₁'
    (fun θ hθ ↦ hθ) hα hg hg_pos
  have hstat : gaussianSuffStat 1 = (id : ℝ → ℝ) := by ext y; simp [gaussianSuffStat_apply]
  have hp0 : powerFun volume (gaussianLocationDensity 1) (detTwoSidedStatRule id ℓ u) 0 = α := by
    rw [← hstat]
    have hcoe := powerFun_gaussian_coe (detTwoSidedStatRule (gaussianSuffStat 1) ℓ u) θ₀'
    dsimp only [θ₀', θ₀] at hcoe
    rw [← hcoe]
    exact hsize
  obtain ⟨hℓ_le, _, hrule⟩ := simpleNull_normal_detTwoSided_reduction hα hℓu hp0
  rw [hstat, hrule] at hopt hsize
  exact ⟨ℓ, hℓ_le, hopt, hsize⟩

/-- Measurable embedding into `Θ₁ = [-1, 1] \ {0}` for the Section IV-B weighted Lebesgue prior. -/
noncomputable def normalSimpleAltEmbed (x : ℝ) :
    ({θ : Icc (-1 : ℝ) 1 | θ ≠ ⟨0, by norm_num, by norm_num⟩} : Set (Icc (-1 : ℝ) 1)) :=
  if hx : x ∈ Ico (-1 : ℝ) 0 ∪ Ioc (0 : ℝ) 1 then
    ⟨⟨x, hx.elim (fun h ↦ ⟨h.1, by linarith [h.2]⟩) (fun h ↦ ⟨by linarith [h.1], h.2⟩)⟩,
      fun hc ↦ hx.elim (fun h ↦ h.2.ne (congrArg Subtype.val hc))
        (fun h ↦ h.1.ne' (congrArg Subtype.val hc))⟩
  else
    ⟨⟨1, by norm_num, le_rfl⟩, fun hc ↦ by
      have := congrArg Subtype.val hc; norm_num at this⟩

/-- On `[-1, 0) ∪ (0, 1]`, `normalSimpleAltEmbed` preserves real coordinates. -/
@[simp] theorem normalSimpleAltEmbed_coe_of_mem {x : ℝ}
    (hx : x ∈ Ico (-1 : ℝ) 0 ∪ Ioc (0 : ℝ) 1) :
    ((normalSimpleAltEmbed x : Icc (-1 : ℝ) 1) : ℝ) = x := by
  simp [normalSimpleAltEmbed, hx]

private lemma measurable_normalSimpleAltEmbed : Measurable normalSimpleAltEmbed := by
  have hmem : MeasurableSet (Ico (-1 : ℝ) 0 ∪ Ioc (0 : ℝ) 1) :=
    measurableSet_Ico.union measurableSet_Ioc
  have heq : (fun x : ℝ ↦ ((normalSimpleAltEmbed x : Icc (-1 : ℝ) 1) : ℝ)) =
      fun x ↦ if x ∈ Ico (-1 : ℝ) 0 ∪ Ioc (0 : ℝ) 1 then x else 1 := by
    ext x; dsimp [normalSimpleAltEmbed]; split_ifs <;> rfl
  have hcoe : Measurable (fun x : ℝ ↦ ((normalSimpleAltEmbed x : Icc (-1 : ℝ) 1) : ℝ)) := by
    rw [heq]; exact Measurable.ite hmem measurable_id measurable_const
  exact (hcoe.subtype_mk).subtype_mk

/-- Normalized `β`-weighted Lebesgue prior on `Θ₁ = [-1, 0) ∪ (0, 1]` appearing in Section IV-B
(`lines 515–516`). -/
noncomputable def normalSimpleAltPrior (β : ℝ) :
    Measure ({θ : Icc (-1 : ℝ) 1 | θ ≠ ⟨0, by norm_num, by norm_num⟩} : Set (Icc (-1 : ℝ) 1)) :=
  (ENNReal.ofReal (1 / (β + 1)) •
    (ENNReal.ofReal β • volume.restrict (Ico (-1 : ℝ) 0) +
      volume.restrict (Ioc (0 : ℝ) 1))).map normalSimpleAltEmbed

/-- For every `β > 0`, `normalSimpleAltPrior β` is a probability measure on `[-1, 1] \ {0}`. -/
theorem isProbabilityMeasure_normalSimpleAltPrior {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (normalSimpleAltPrior β) := by
  rw [normalSimpleAltPrior]
  have hprob : IsProbabilityMeasure
      (ENNReal.ofReal (1 / (β + 1)) •
        (ENNReal.ofReal β • volume.restrict (Ico (-1 : ℝ) 0) +
          volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [isProbabilityMeasure_iff, smul_apply, smul_eq_mul, add_apply, smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, univ_inter, Real.volume_Ico, Real.volume_Ioc]
    norm_num
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hβ.le zero_le_one,
      ← ENNReal.ofReal_mul (by positivity)]
    have hval : (β + 1)⁻¹ * (β + 1) = 1 := inv_mul_cancel₀ (by linarith)
    rw [hval, ENNReal.ofReal_one]
  exact (Measure.isProbabilityMeasure_map_iff
    measurable_normalSimpleAltEmbed.aemeasurable).mpr hprob

/-- Integration formula for `normalSimpleAltPrior β`. -/
theorem integral_normalSimpleAltPrior {β : ℝ} (hβ : 0 < β)
    {ψ : ({θ : Icc (-1 : ℝ) 1 | θ ≠ ⟨0, by norm_num, by norm_num⟩} : Set (Icc (-1 : ℝ) 1)) → ℝ}
    (hψ_cont : Continuous ψ) (hψ_bdd : ∃ M : ℝ, ∀ θ, |ψ θ| ≤ M) :
    ∫ θ, ψ θ ∂normalSimpleAltPrior β =
      (1 / (β + 1)) *
        (β * (∫ x in Ico (-1 : ℝ) 0, ψ (normalSimpleAltEmbed x) ∂volume) +
          ∫ x in Ioc (0 : ℝ) 1, ψ (normalSimpleAltEmbed x) ∂volume) := by
  rw [normalSimpleAltPrior]
  obtain ⟨M, hM⟩ := hψ_bdd
  let μL : Measure ℝ := volume.restrict (Ico (-1 : ℝ) 0)
  let μR : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hμL_fin : IsFiniteMeasure μL :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico]
        exact ENNReal.ofReal_lt_top⟩
  have hμR_fin : IsFiniteMeasure μR :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]
        exact ENNReal.ofReal_lt_top⟩
  have hμLβ_fin : IsFiniteMeasure (ENNReal.ofReal β • μL) :=
    ⟨by rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμL_fin.measure_univ_lt_top⟩
  have hint_fn : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
      Integrable (fun x ↦ ψ (normalSimpleAltEmbed x)) ν := fun ν _ ↦
    Integrable.of_bound
      (hψ_cont.measurable.comp measurable_normalSimpleAltEmbed).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hM _)
  rw [integral_map measurable_normalSimpleAltEmbed.aemeasurable hψ_cont.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_add_measure (hint_fn (ENNReal.ofReal β • μL)) (hint_fn μR),
    integral_smul_measure, ENNReal.toReal_ofReal hβ.le, smul_eq_mul]

private lemma gaussian_exp_density_eq :
    (fun θ : Icc (-1 : ℝ) 1 ↦
      expFamilyDensity volume (gaussianBaseMeasureDensity 1) id θ) =
      fun θ : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 θ := by
  ext θ y
  have h1 := (gaussianLocationDensity_one_eq_expFamilyDensity_id (θ : ℝ) y).symm
  have hbase : (fun z : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2)) =
      gaussianBaseMeasureDensity 1 := by
    ext z; simp [gaussianBaseMeasureDensity_apply]
  rwa [hbase] at h1

private lemma gaussian_cont_tv_Icc :
    IsDensityFamily volume (fun θ : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 θ) ∧
      HasTVContinuousMutuallyAbsCont volume
        (fun θ : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 θ) := by
  have hh_meas : Measurable (gaussianBaseMeasureDensity 1) := by
    simp_rw [gaussianBaseMeasureDensity_def]; fun_prop
  have hh_nn : ∀ y, 0 ≤ gaussianBaseMeasureDensity 1 y := fun y ↦ by
    rw [gaussianBaseMeasureDensity_apply]; positivity
  have hh_pos : volume {y : ℝ | 0 < gaussianBaseMeasureDensity 1 y} ≠ 0 := by
    have huniv : {y : ℝ | 0 < gaussianBaseMeasureDensity 1 y} = univ := eq_univ_of_forall fun y ↦ by
      simp only [mem_ofPred_eq, gaussianBaseMeasureDensity_apply]; positivity
    rw [huniv, Real.volume_univ]; exact ENNReal.top_ne_zero
  have hDom : Icc (-1 : ℝ) 1 ⊆ expFamilyDomain volume (gaussianBaseMeasureDensity 1) id := by
    have hdom' := expFamilyDomain_gaussian_eq_univ zero_lt_one
    rw [show gaussianSuffStat 1 = (id : ℝ → ℝ) from
      funext fun z ↦ by simp [gaussianSuffStat_apply]] at hdom'
    rw [hdom']; exact subset_univ _
  rw [← gaussian_exp_density_eq]
  exact ⟨isDensityFamily_expFamilyDensity hh_meas hh_nn measurable_id hh_pos hDom,
    hasTVContinuousMutuallyAbsCont_expFamilyDensity hh_nn hh_pos isCompact_Icc hDom⟩

private lemma continuous_powerFun_gaussian_Icc {δ : ℝ → ℝ} (hδ : IsRandomizedTest δ) :
    Continuous (fun θ : Icc (-1 : ℝ) 1 ↦
      powerFun volume (gaussianLocationDensity 1) δ (θ : ℝ)) := by
  obtain ⟨hf, hcont⟩ := gaussian_cont_tv_Icc
  have heq : (fun θ : Icc (-1 : ℝ) 1 ↦
      powerFun volume (gaussianLocationDensity 1) δ (θ : ℝ)) =
      powerFun volume (fun η : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 η) δ :=
    funext fun θ ↦ (powerFun_gaussian_coe δ θ).symm
  rw [heq]
  exact hf.continuous_powerFun hcont hδ

/-- Reduction of the Section IV-B `β`-weighted Lebesgue prospect optimization problem
(`lines 513–520`) to deterministic two-sided rules `normalTwoSidedRule α ℓ` (`ℓ ≤ Φ⁻¹(α)`). -/
theorem normalSimple_lebesgue_exists_normalTwoSidedRule {β v α : ℝ} (hβ : 0 < β)
    (hv : 0 < v) (hv' : 1 ≤ v ∨ (1 - v) ^ (2 - v) < v ^ (1 - 2 * v))
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    let obj : (ℝ → ℝ) → ℝ := fun δ ↦
      β * (∫ θ in Ico (-1 : ℝ) 0,
        prospectWeight v (powerFun volume (gaussianLocationDensity 1) δ θ) ∂volume) +
      ∫ θ in Ioc (0 : ℝ) 1,
        prospectWeight v (powerFun volume (gaussianLocationDensity 1) δ θ) ∂volume
    ∃ ℓ : EReal, ℓ ≤ (stdNormalQuantile α : EReal) ∧
      IsOptimalSimpleNull volume (fun θ : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 θ)
        ⟨0, by norm_num, by norm_num⟩ {θ : Icc (-1 : ℝ) 1 | θ ≠ ⟨0, by norm_num, by norm_num⟩}
        (prospectWeight v) (normalSimpleAltPrior β) α (normalTwoSidedRule α ℓ) ∧
      powerFun volume (gaussianLocationDensity 1) (normalTwoSidedRule α ℓ) 0 = α ∧
      (∀ δ : ℝ → ℝ, IsRandomizedTest δ →
        powerFun volume (gaussianLocationDensity 1) δ 0 ≤ α →
        obj δ ≤ obj (normalTwoSidedRule α ℓ)) := by
  intro obj
  have : IsProbabilityMeasure (normalSimpleAltPrior β) :=
    isProbabilityMeasure_normalSimpleAltPrior hβ
  have hg_reg := isRegularUtility_prospectWeight hv
  have hg_pos := hasPosDerivOnOpenUnit_prospectWeight hv hv'
  obtain ⟨ℓ, hℓ_le, hopt, hsize⟩ :=
    simpleNull_normal_exists_optimal_normalTwoSidedRule (normalSimpleAltPrior β) hα hg_reg hg_pos
  obtain ⟨hf, _⟩ := gaussian_cont_tv_Icc
  have hobj_eq : ∀ ψ_δ : ℝ → ℝ, IsRandomizedTest ψ_δ →
      ∫ θ : ({θ : Icc (-1 : ℝ) 1 | θ ≠ ⟨0, by norm_num, by norm_num⟩} : Set (Icc (-1 : ℝ) 1)),
          prospectWeight v (powerFun volume (gaussianLocationDensity 1) ψ_δ θ.1)
        ∂normalSimpleAltPrior β = (1 / (β + 1)) * obj ψ_δ := fun ψ_δ hψ_δ ↦ by
    have hp_cont : Continuous (fun θ : Icc (-1 : ℝ) 1 ↦
        powerFun volume (gaussianLocationDensity 1) ψ_δ (θ : ℝ)) :=
      continuous_powerFun_gaussian_Icc hψ_δ
    have hω_cont : Continuous (fun θ :
        ({θ : Icc (-1 : ℝ) 1 | θ ≠ ⟨0, by norm_num, by norm_num⟩} : Set (Icc (-1 : ℝ) 1)) ↦
        prospectWeight v (powerFun volume (gaussianLocationDensity 1) ψ_δ θ.1)) :=
      hg_reg.continuousOn.comp_continuous (hp_cont.comp continuous_subtype_val) fun θ ↦ by
        rw [← powerFun_gaussian_coe]; exact hf.powerFun_mem_Icc hψ_δ θ.1
    have hω_bdd : ∃ M : ℝ, ∀ θ :
        ({θ : Icc (-1 : ℝ) 1 | θ ≠ ⟨0, by norm_num, by norm_num⟩} : Set (Icc (-1 : ℝ) 1)),
        |prospectWeight v (powerFun volume (gaussianLocationDensity 1) ψ_δ θ.1)| ≤ M := by
      obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
        hg_reg.continuousOn.abs
      exact ⟨|prospectWeight v t₀|, fun θ ↦
        ht₀ (by rw [← powerFun_gaussian_coe]; exact hf.powerFun_mem_Icc hψ_δ θ.1)⟩
    rw [integral_normalSimpleAltPrior hβ hω_cont hω_bdd]
    congr 1
    have hL : (∫ x in Ico (-1 : ℝ) 0,
        prospectWeight v (powerFun volume (gaussianLocationDensity 1) ψ_δ
          ((normalSimpleAltEmbed x : Icc (-1 : ℝ) 1) : ℝ)) ∂volume) =
        ∫ θ in Ico (-1 : ℝ) 0,
          prospectWeight v (powerFun volume (gaussianLocationDensity 1) ψ_δ θ) ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
      rw [normalSimpleAltEmbed_coe_of_mem (Or.inl hx)]
    have hR : (∫ x in Ioc (0 : ℝ) 1,
        prospectWeight v (powerFun volume (gaussianLocationDensity 1) ψ_δ
          ((normalSimpleAltEmbed x : Icc (-1 : ℝ) 1) : ℝ)) ∂volume) =
        ∫ θ in Ioc (0 : ℝ) 1,
          prospectWeight v (powerFun volume (gaussianLocationDensity 1) ψ_δ θ) ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [normalSimpleAltEmbed_coe_of_mem (Or.inr hx)]
    rw [hL, hR]
  have hsize' : powerFun volume (gaussianLocationDensity 1) (normalTwoSidedRule α ℓ) 0 = α := by
    simpa only [powerFun_gaussian_coe] using hsize
  refine ⟨ℓ, hℓ_le, hopt, hsize', fun δ hδ hfeas ↦ ?_⟩
  have hfeas' : powerFun volume (fun η : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 η)
      δ ⟨0, by norm_num, by norm_num⟩ ≤ α := by
    rwa [powerFun_gaussian_coe]
  have hle := (isOptimalSimpleNull_iff.mp hopt).2.2 δ hδ hfeas'
  simp_rw [powerFun_gaussian_coe] at hle
  rw [hobj_eq δ hδ,
    hobj_eq (normalTwoSidedRule α ℓ) (isRandomizedTest_normalTwoSidedRule α ℓ)] at hle
  exact le_of_mul_le_mul_left hle (by positivity)

end NormalTwoSided

/-! ### 2. Gaussian Size-`1/10` Power Bound and `β = 1` Symmetry (Section IV-B) -/

section NormalBetaOne

private lemma exp_neg_sq_bounds (t : ℝ) :
    1 - t ^ 2 ≤ Real.exp (-t ^ 2) ∧ Real.exp (-t ^ 2) ≤ 1 - t ^ 2 + t ^ 4 / 2 := by
  refine ⟨by linarith [Real.add_one_le_exp (-t ^ 2)], ?_⟩
  let h : ℝ → ℝ := fun u ↦ Real.exp (-u) - (1 - u + u ^ 2 / 2)
  have hderiv : ∀ u ∈ interior (Ici (0 : ℝ)), deriv h u ≤ 0 := fun u _ ↦ by
    have hd : HasDerivAt h (-Real.exp (-u) + (1 - u)) u := by
      have h1 : HasDerivAt (fun x ↦ Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
        ((hasDerivAt_id u).neg).exp
      have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) ((0 - 1 : ℝ) + 2 * u ^ 1 / 2) u :=
        ((hasDerivAt_const u 1).sub (hasDerivAt_id u)).add
          ((hasDerivAt_pow 2 u).div_const 2)
      convert h1.sub h2 using 1; ring
    rw [hd.deriv]; linarith [Real.add_one_le_exp (-u)]
  have hant : AntitoneOn h (Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (by dsimp [h]; fun_prop)
    (fun u _ ↦
      ((by dsimp [h]; fun_prop : Differentiable ℝ h).differentiableAt).differentiableWithinAt)
    hderiv
  have hle := hant (le_rfl : (0 : ℝ) ∈ Ici 0) (sq_nonneg t) (sq_nonneg t)
  have h0 : h 0 = 0 := by dsimp [h]; norm_num
  rw [h0] at hle
  dsimp [h] at hle
  linarith [show (t ^ 2) ^ 2 = t ^ 4 by ring]

private lemma erf_div_sqrt_two_bounds {a : ℝ} (ha : 0 ≤ a) :
    (2 / √(2 * Real.pi)) * (a - a ^ 3 / 6) ≤ TauCeti.Real.erf (a / √2) ∧
      TauCeti.Real.erf (a / √2) ≤
        (2 / √(2 * Real.pi)) * (a - a ^ 3 / 6 + a ^ 5 / 40) := by
  set z : ℝ := a / √2
  have hz : 0 ≤ z := div_nonneg ha (Real.sqrt_nonneg 2)
  have hpi : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h2pi : √(2 * Real.pi) = √2 * √Real.pi := Real.sqrt_mul zero_le_two Real.pi
  have hint_lo : z - z ^ 3 / 3 ≤ ∫ t in (0 : ℝ)..z, Real.exp (-t ^ 2) := by
    have heq : z - z ^ 3 / 3 = ∫ t in (0 : ℝ)..z, (1 - t ^ 2 : ℝ) := by
      rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ t ^ 2)
        intervalIntegrable_const ((continuous_pow 2).intervalIntegrable 0 z)]
      simp [integral_pow]; ring
    rw [heq]
    exact intervalIntegral.integral_mono_on hz
      ((continuous_const.sub (continuous_pow 2)).intervalIntegrable 0 z)
      ((Real.continuous_exp.comp (continuous_pow 2).neg).intervalIntegrable 0 z)
      fun t _ ↦ (exp_neg_sq_bounds t).1
  have hint_hi : ∫ t in (0 : ℝ)..z, Real.exp (-t ^ 2) ≤ z - z ^ 3 / 3 + z ^ 5 / 10 := by
    have heq : z - z ^ 3 / 3 + z ^ 5 / 10 =
        ∫ t in (0 : ℝ)..z, (1 - t ^ 2 + t ^ 4 / 2 : ℝ) := by
      rw [intervalIntegral.integral_add (f := fun t : ℝ ↦ (1 : ℝ) - t ^ 2)
        (g := fun t : ℝ ↦ t ^ 4 / 2)
        ((continuous_const.sub (continuous_pow 2)).intervalIntegrable 0 z)
        (((continuous_pow 4).div_const 2).intervalIntegrable 0 z),
        intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ t ^ 2)
          intervalIntegrable_const ((continuous_pow 2).intervalIntegrable 0 z),
        intervalIntegral.integral_div]
      simp [integral_pow]; ring
    rw [heq]
    exact intervalIntegral.integral_mono_on hz
      ((Real.continuous_exp.comp (continuous_pow 2).neg).intervalIntegrable 0 z)
      (((continuous_const.sub (continuous_pow 2)).add
        ((continuous_pow 4).div_const 2)).intervalIntegrable 0 z)
      fun t _ ↦ (exp_neg_sq_bounds t).2
  have hpow2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hpow3 : (√2 : ℝ) ^ 3 = 2 * √2 := by rw [pow_succ', hpow2, mul_comm]
  have hpow5 : (√2 : ℝ) ^ 5 = 4 * √2 := by
    rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, pow_succ', pow_mul, hpow2]; ring
  have hz3 : z ^ 3 = a ^ 3 / (2 * √2) := by dsimp [z]; rw [div_pow, hpow3]
  have hz5 : z ^ 5 = a ^ 5 / (4 * √2) := by dsimp [z]; rw [div_pow, hpow5]
  have halg1 : (2 / √Real.pi) * (z - z ^ 3 / 3) = (2 / √(2 * Real.pi)) * (a - a ^ 3 / 6) := by
    rw [hz3]; dsimp [z]; rw [h2pi]
    field_simp [hpi.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
    ring
  have halg2 : (2 / √Real.pi) * (z - z ^ 3 / 3 + z ^ 5 / 10) =
      (2 / √(2 * Real.pi)) * (a - a ^ 3 / 6 + a ^ 5 / 40) := by
    rw [hz3, hz5]; dsimp [z]; rw [h2pi]
    field_simp [hpi.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
    ring
  rw [TauCeti.Real.erf_def]
  constructor
  · rw [← halg1]; exact mul_le_mul_of_nonneg_left hint_lo (by positivity)
  · rw [← halg2]; exact mul_le_mul_of_nonneg_left hint_hi (by positivity)

private lemma sqrt_two_pi_bounds : (25065 / 10000 : ℝ) < √(2 * Real.pi) ∧
    √(2 * Real.pi) < (25067 / 10000 : ℝ) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by linarith)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith)

private lemma gaussian_upper_np_num_bound :
    (1 - cdf (gaussianReal 0 1) (1 / 4)) +
      Real.exp (3 / 4) * (cdf (gaussianReal 0 1) (5 / 4) - 9 / 10) ≤ 2 / 5 := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_two_pi_bounds
  have hs0 : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have h_cdf1 : (1 + (2 / (25067 / 10000 : ℝ)) *
      (1 / 4 - (1 / 4 : ℝ) ^ 3 / 6)) / 2 ≤ cdf (gaussianReal 0 1) (1 / 4) := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one]
    have h1 := (erf_div_sqrt_two_bounds (a := 1 / 4) (by norm_num)).1
    have h2 : (2 / (25067 / 10000 : ℝ)) * (1 / 4 - (1 / 4 : ℝ) ^ 3 / 6) ≤
        (2 / √(2 * Real.pi)) * (1 / 4 - (1 / 4 : ℝ) ^ 3 / 6) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left zero_le_two hs0 hs_hi.le) (by norm_num)
    linarith
  have h_cdf2 : cdf (gaussianReal 0 1) (5 / 4) ≤
      (1 + (2 / (25065 / 10000 : ℝ)) *
        (5 / 4 - (5 / 4 : ℝ) ^ 3 / 6 + (5 / 4 : ℝ) ^ 5 / 40)) / 2 := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one]
    have h1 := (erf_div_sqrt_two_bounds (a := 5 / 4) (by norm_num)).2
    have h2 : (2 / √(2 * Real.pi)) * (5 / 4 - (5 / 4 : ℝ) ^ 3 / 6 + (5 / 4 : ℝ) ^ 5 / 40) ≤
        (2 / (25065 / 10000 : ℝ)) * (5 / 4 - (5 / 4 : ℝ) ^ 3 / 6 + (5 / 4 : ℝ) ^ 5 / 40) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left zero_le_two (by norm_num) hs_lo.le) (by norm_num)
    linarith
  have hc_lo : (21 / 10 : ℝ) ≤ Real.exp (3 / 4) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 4
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hcdf2_neg : cdf (gaussianReal 0 1) (5 / 4) - 9 / 10 ≤ 0 := by linarith
  have hmul : Real.exp (3 / 4) * (cdf (gaussianReal 0 1) (5 / 4) - 9 / 10) ≤
      (21 / 10 : ℝ) * (cdf (gaussianReal 0 1) (5 / 4) - 9 / 10) :=
    mul_le_mul_of_nonpos_right hc_lo hcdf2_neg
  linarith

private lemma gaussianLocationDensity_ratio_bound {θ y : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    gaussianLocationDensity 1 θ y ≤
      Real.exp (3 / 4) * gaussianLocationDensity 1 0 y +
        if 5 / 4 ≤ y then gaussianLocationDensity 1 1 y -
          Real.exp (3 / 4) * gaussianLocationDensity 1 0 y else 0 := by
  have h_fac : ∀ η : ℝ, gaussianLocationDensity 1 η y =
      gaussianLocationDensity 1 0 y * Real.exp (η * y - η ^ 2 / 2) := fun η ↦ by
    simp only [gaussianLocationDensity_apply, sub_zero, one_pow, mul_one]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hf0_nn : 0 ≤ gaussianLocationDensity 1 0 y :=
    (isDensityFamily_gaussianLocationDensity zero_lt_one).nonneg 0 y
  by_cases hy : 5 / 4 ≤ y
  · rw [ite_eq_left hy, add_sub_cancel]
    rw [h_fac θ, h_fac 1]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hf0_nn
    nlinarith [hθ.1, hθ.2]
  · rw [ite_eq_right hy, add_zero, h_fac θ]
    rw [mul_comm (Real.exp (3 / 4))]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hf0_nn
    have hy' : y ≤ 5 / 4 := le_of_not_ge hy
    nlinarith [hθ.1, hθ.2]

private lemma powerFun_gaussian_symm_arg {δ : ℝ → ℝ} (θ : ℝ) :
    powerFun volume (gaussianLocationDensity 1) (fun y ↦ δ (-y)) θ =
      powerFun volume (gaussianLocationDensity 1) δ (-θ) := by
  rw [powerFun_apply, powerFun_apply]
  rw [← integral_neg_eq_self (fun y ↦ δ (-y) * gaussianLocationDensity 1 θ y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [neg_neg, gaussianLocationDensity_apply]
  congr 2; ring

/-- Every randomized rule `δ` with `p(0; δ) ≤ 1/10` satisfies `p(θ; δ) ≤ 2/5` for all
`θ ∈ [-1, 1]` under `gaussianLocationDensity 1`. -/
theorem normal_powerFun_le_two_fifths_of_size_one_tenth {δ : ℝ → ℝ} (hδ : IsRandomizedTest δ)
    (hsize : powerFun volume (gaussianLocationDensity 1) δ 0 ≤ 1 / 10)
    {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1) :
    powerFun volume (gaussianLocationDensity 1) δ θ ≤ 2 / 5 := by
  have hpos_half : ∀ {φ : ℝ → ℝ}, IsRandomizedTest φ →
      powerFun volume (gaussianLocationDensity 1) φ 0 ≤ 1 / 10 →
      ∀ {η : ℝ}, η ∈ Icc (0 : ℝ) 1 →
      powerFun volume (gaussianLocationDensity 1) φ η ≤ 2 / 5 := fun {φ} hφ hφ0 {η} hη ↦ by
    have hf := isDensityFamily_gaussianLocationDensity zero_lt_one
    let rem : ℝ → ℝ := fun y ↦ gaussianLocationDensity 1 1 y -
      Real.exp (3 / 4) * gaussianLocationDensity 1 0 y
    have hrem_nn : ∀ y ∈ Ici (5 / 4 : ℝ), 0 ≤ rem y := fun y hy ↦ by
      dsimp [rem]
      have hy' : 5 / 4 ≤ y := hy
      have h_fac : ∀ z : ℝ, gaussianLocationDensity 1 z y =
          gaussianLocationDensity 1 0 y * Real.exp (z * y - z ^ 2 / 2) := fun z ↦ by
        simp only [gaussianLocationDensity_apply, sub_zero, one_pow, mul_one]
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [h_fac 1, mul_comm (Real.exp (3 / 4)), ← mul_sub]
      exact mul_nonneg (hf.nonneg 0 y) (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [hy'])))
    have hpt : ∀ y : ℝ, φ y * gaussianLocationDensity 1 η y ≤
        Real.exp (3 / 4) * (φ y * gaussianLocationDensity 1 0 y) +
          (Ici (5 / 4 : ℝ)).indicator rem y := fun y ↦ by
      have h1 := mul_le_mul_of_nonneg_left
        (gaussianLocationDensity_ratio_bound hη (y := y)) (hφ.nonneg y)
      by_cases hy : y ∈ Ici (5 / 4 : ℝ)
      · rw [ite_eq_left (by exact hy : (5 / 4 : ℝ) ≤ y)] at h1
        rw [indicator_of_mem hy]
        have h2 : φ y * rem y ≤ rem y := mul_le_of_le_one_left (hrem_nn y hy) (hφ.le_one y)
        dsimp [rem] at h2 ⊢; linarith
      · rw [ite_eq_right (by exact hy : ¬ (5 / 4 : ℝ) ≤ y), add_zero] at h1
        rw [indicator_of_notMem hy, add_zero]
        linarith
    have hint1 : Integrable (fun y ↦ φ y * gaussianLocationDensity 1 η y) volume :=
      (hf.integrable η).bdd_mul hφ.measurable.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (hφ.nonneg y)]; exact hφ.le_one y)
    have hint0 : Integrable (fun y ↦ Real.exp (3 / 4) * (φ y * gaussianLocationDensity 1 0 y))
        volume :=
      ((hf.integrable 0).bdd_mul hφ.measurable.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (hφ.nonneg y)]; exact hφ.le_one y)).const_mul _
    have hint_ind : Integrable ((Ici (5 / 4 : ℝ)).indicator rem) volume :=
      ((hf.integrable 1).sub ((hf.integrable 0).const_mul _)).indicator measurableSet_Ici
    have hint_le := integral_mono hint1 (hint0.add hint_ind) hpt
    simp only [Pi.add_apply] at hint_le
    rw [integral_add hint0 hint_ind, integral_const_mul,
      integral_indicator measurableSet_Ici,
      integral_sub (hf.integrable 1).integrableOn ((hf.integrable 0).const_mul _).integrableOn,
      integral_const_mul, setIntegral_Ici_gaussianLocationDensity 1 (5 / 4),
      setIntegral_Ici_gaussianLocationDensity 0 (5 / 4)] at hint_le
    simp only [sub_zero] at hint_le
    rw [powerFun_apply] at hφ0 ⊢
    have hmul0 : Real.exp (3 / 4) * (∫ y, φ y * gaussianLocationDensity 1 0 y ∂volume) ≤
        Real.exp (3 / 4) * (1 / 10) :=
      mul_le_mul_of_nonneg_left hφ0 (Real.exp_pos _).le
    have hcombine : Real.exp (3 / 4) * (1 / 10) +
        ((1 - cdf (gaussianReal 0 1) (5 / 4 - 1)) -
          Real.exp (3 / 4) * (1 - cdf (gaussianReal 0 1) (5 / 4))) =
        (1 - cdf (gaussianReal 0 1) (1 / 4)) +
          Real.exp (3 / 4) * (cdf (gaussianReal 0 1) (5 / 4) - 9 / 10) := by ring
    linarith [gaussian_upper_np_num_bound]
  rcases le_or_gt 0 θ with h0 | h0
  · exact hpos_half hδ hsize ⟨h0, hθ.2⟩
  · have hδ_sym : IsRandomizedTest (fun y ↦ δ (-y)) := by
      rw [isRandomizedTest_iff]
      exact ⟨hδ.measurable.comp measurable_neg, fun y ↦ hδ.mem_Icc (-y)⟩
    have h0_sym : powerFun volume (gaussianLocationDensity 1) (fun y ↦ δ (-y)) 0 ≤ 1 / 10 := by
      rwa [powerFun_gaussian_symm_arg 0, neg_zero]
    have hη_neg : -θ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hθ.1]⟩
    have hres := hpos_half hδ_sym h0_sym hη_neg
    rwa [powerFun_gaussian_symm_arg (-θ), neg_neg] at hres

private lemma hasDerivAt_cdf_stdNormal (x : ℝ) :
    HasDerivAt (fun t ↦ cdf (gaussianReal 0 1) t)
      ((√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) x := by
  have hcdf_eq : (fun t ↦ cdf (gaussianReal 0 1) t) =
      fun t ↦ (1 + (2 / √Real.pi) * (∫ s in (0 : ℝ)..t / √2, Real.exp (-s ^ 2))) / 2 := by
    ext t
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one, TauCeti.Real.erf_def]
  rw [hcdf_eq]
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-s ^ 2)) :=
    Real.continuous_exp.comp (continuous_pow 2).neg
  have hF : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, Real.exp (-s ^ 2))
      (Real.exp (-(x / √2) ^ 2)) (x / √2) :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 (x / √2))
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hu : HasDerivAt (fun t : ℝ ↦ t / √2) (1 / √2) x := by
    simpa [one_div] using (hasDerivAt_id' x).div_const (√2)
  have hcomp := ((hF.comp x hu).const_mul (2 / √Real.pi)).const_add 1 |>.div_const 2
  change HasDerivAt
    (fun t ↦ (1 + (2 / √Real.pi) * (∫ s in (0 : ℝ)..t / √2, Real.exp (-s ^ 2))) / 2)
    ((2 / √Real.pi * (Real.exp (-(x / √2) ^ 2) * (1 / √2))) / 2) x at hcomp
  have hpow2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h2pi : √(2 * Real.pi) = √2 * √Real.pi := Real.sqrt_mul zero_le_two Real.pi
  have hpi0 : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs20 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hexp : -(x / √2) ^ 2 = -x ^ 2 / 2 := by rw [div_pow, hpow2]; ring
  have hderiv_eq : (2 / √Real.pi * (Real.exp (-(x / √2) ^ 2) * (1 / √2))) / 2 =
      (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    rw [hexp, h2pi]; field_simp [hpi0, hs20]
  rwa [hderiv_eq] at hcomp

private lemma strictAntiOn_cdf_window_two :
    StrictAntiOn (fun x : ℝ ↦ cdf (gaussianReal 0 1) (x + 1) - cdf (gaussianReal 0 1) (x - 1))
      (Ici 0) := by
  have hcont_cdf : Continuous (fun t ↦ cdf (gaussianReal 0 1) t) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_cdf_stdNormal t).continuousAt
  have hcont : ContinuousOn
      (fun x : ℝ ↦ cdf (gaussianReal 0 1) (x + 1) - cdf (gaussianReal 0 1) (x - 1)) (Ici 0) :=
    ((hcont_cdf.comp (continuous_id.add continuous_const)).sub
      (hcont_cdf.comp (continuous_id.sub continuous_const))).continuousOn
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) hcont fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have h1 : HasDerivAt (fun t ↦ cdf (gaussianReal 0 1) (t + 1))
      ((√(2 * Real.pi))⁻¹ * Real.exp (-(x + 1) ^ 2 / 2)) x := by
    have h := (hasDerivAt_cdf_stdNormal (x + 1)).comp x ((hasDerivAt_id' x).add_const 1)
    change HasDerivAt (fun t ↦ cdf (gaussianReal 0 1) (t + 1))
      (((√(2 * Real.pi))⁻¹ * Real.exp (-(x + 1) ^ 2 / 2)) * 1) x at h
    simpa only [mul_one] using h
  have h2 : HasDerivAt (fun t ↦ cdf (gaussianReal 0 1) (t - 1))
      ((√(2 * Real.pi))⁻¹ * Real.exp (-(x - 1) ^ 2 / 2)) x := by
    have h := (hasDerivAt_cdf_stdNormal (x - 1)).comp x ((hasDerivAt_id' x).sub_const 1)
    change HasDerivAt (fun t ↦ cdf (gaussianReal 0 1) (t - 1))
      (((√(2 * Real.pi))⁻¹ * Real.exp (-(x - 1) ^ 2 / 2)) * 1) x at h
    simpa only [mul_one] using h
  have hsub := h1.sub h2
  change HasDerivAt (fun t ↦ cdf (gaussianReal 0 1) (t + 1) - cdf (gaussianReal 0 1) (t - 1))
    (((√(2 * Real.pi))⁻¹ * Real.exp (-(x + 1) ^ 2 / 2)) -
      ((√(2 * Real.pi))⁻¹ * Real.exp (-(x - 1) ^ 2 / 2))) x at hsub
  rw [hsub.deriv, ← mul_sub]
  have hpref : 0 < (√(2 * Real.pi))⁻¹ := by positivity
  have hexp : Real.exp (-(x + 1) ^ 2 / 2) < Real.exp (-(x - 1) ^ 2 / 2) :=
    Real.exp_lt_exp.mpr (by
      have hx0 : 0 < x := hx
      linarith [show (x + 1) ^ 2 - (x - 1) ^ 2 = 4 * x by ring])
  exact mul_neg_of_pos_of_neg hpref (sub_neg.mpr hexp)

private lemma powerFun_gaussian_detTwoSided_neg (a b : EReal) (hab : a ≤ b) (θ : ℝ) :
    powerFun volume (gaussianLocationDensity 1) (detTwoSidedStatRule id (-b) (-a)) θ =
      powerFun volume (gaussianLocationDensity 1) (detTwoSidedStatRule id a b) (-θ) := by
  induction a using EReal.rec with
  | bot =>
    induction b using EReal.rec with
    | bot =>
      rw [EReal.neg_bot, normalDetRulePower_top_top, normalDetRulePower_bot_bot]
    | top =>
      rw [EReal.neg_bot, EReal.neg_top, normalDetRulePower_bot_top, normalDetRulePower_bot_top]
    | coe b₀ =>
      rw [EReal.neg_bot, ← EReal.coe_neg, normalDetRulePower_coe_top,
        normalDetRulePower_bot_coe, ← TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
      congr 1; ring
  | top =>
    induction b using EReal.rec with
    | bot => exact absurd hab (not_le_of_gt bot_lt_top)
    | coe b₀ => exact absurd hab (not_le_of_gt (EReal.coe_lt_top _))
    | top => rw [EReal.neg_top, normalDetRulePower_bot_bot, normalDetRulePower_top_top]
  | coe a₀ =>
    induction b using EReal.rec with
    | bot => exact absurd hab (not_le_of_gt (EReal.bot_lt_coe _))
    | top =>
      rw [EReal.neg_top, ← EReal.coe_neg, normalDetRulePower_bot_coe,
        normalDetRulePower_coe_top, ← TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
      congr 1; ring
    | coe b₀ =>
      have hab₀ : a₀ ≤ b₀ := EReal.coe_le_coe_iff.mp hab
      rw [← EReal.coe_neg, ← EReal.coe_neg,
        normalDetRulePower_coe_coe (neg_le_neg hab₀), normalDetRulePower_coe_coe hab₀]
      have h1 := TauCeti.Probability.cdf_gaussianReal_zero_one_neg (b₀ + θ)
      have h2 := TauCeti.Probability.cdf_gaussianReal_zero_one_neg (a₀ + θ)
      have hb_eq : -b₀ - θ = -(b₀ + θ) := by ring
      have ha_eq : -a₀ - θ = -(a₀ + θ) := by ring
      have hb_eq' : b₀ - (-θ) = b₀ + θ := by ring
      have ha_eq' : a₀ - (-θ) = a₀ + θ := by ring
      rw [hb_eq, ha_eq, hb_eq', ha_eq', h1, h2]
      ring

private lemma normal_twoSided_asym_lt_of_lt_half {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) (1 / 2))
    {ℓ : EReal} (hℓ : ℓ < (stdNormalQuantile (α / 2) : EReal)) :
    powerFun volume (gaussianLocationDensity 1) (normalTwoSidedRule α ℓ) (-1) <
      powerFun volume (gaussianLocationDensity 1) (normalTwoSidedRule α ℓ) 1 := by
  have hα01 : α ∈ Ioo (0 : ℝ) 1 := ⟨hα.1, hα.2.trans (by norm_num)⟩
  have hα2 : α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hα.1, by linarith [hα.2]⟩
  have hℓ_le : ℓ ≤ (stdNormalQuantile α : EReal) :=
    hℓ.le.trans (EReal.coe_le_coe_iff.mpr
      (strictMonoOn_stdNormalQuantile hα2 hα01 (by linarith [hα.1])).le)
  induction ℓ using EReal.rec with
  | top => exact absurd hℓ (not_lt_of_ge le_top)
  | bot =>
    rw [powerFun_normalTwoSidedRule_bot hα01 (-1), powerFun_normalTwoSidedRule_bot hα01 1]
    have hcdf_lt : cdf (gaussianReal 0 1) (stdNormalQuantile (1 - α) - 1) <
        cdf (gaussianReal 0 1) (stdNormalQuantile (1 - α) - (-1)) :=
      (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero) (by linarith)
    linarith
  | coe ℓ₀ =>
    have hℓ₀_lt : ℓ₀ < stdNormalQuantile (α / 2) := EReal.coe_lt_coe_iff.mp hℓ
    have hℓ₀_lt_α : ℓ₀ < stdNormalQuantile α :=
      hℓ₀_lt.trans (strictMonoOn_stdNormalQuantile hα2 hα01 (by linarith [hα.1]))
    let u₀ : ℝ := stdNormalQuantile (1 - (α - cdf (gaussianReal 0 1) ℓ₀))
    have hcdf_pos : 0 < cdf (gaussianReal 0 1) ℓ₀ :=
      TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero ℓ₀
    have hcdf_lt : cdf (gaussianReal 0 1) ℓ₀ < α / 2 := by
      have h1 := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero) hℓ₀_lt
      rwa [cdf_gaussianReal_stdNormalQuantile hα2.1 hα2.2] at h1
    have hmem_half : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have hmem_u : 1 - (α - cdf (gaussianReal 0 1) ℓ₀) ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hα.2, hcdf_pos], by linarith⟩
    have hmem_one_sub : 1 - α / 2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hα.2], by linarith [hα.1]⟩
    have hu₀_pos : 0 < u₀ := by
      have h1 := strictMonoOn_stdNormalQuantile hmem_half hmem_u (by linarith [hα.2, hcdf_pos])
      rwa [stdNormalQuantile_one_half] at h1
    have hu₀_lt : u₀ < -ℓ₀ := by
      have h1 := strictMonoOn_stdNormalQuantile hmem_u hmem_one_sub (by linarith)
      rw [stdNormalQuantile_one_sub hα2.1 hα2.2] at h1
      linarith
    have hwin := strictAntiOn_cdf_window_two hu₀_pos.le (by linarith : 0 ≤ -ℓ₀) hu₀_lt
    have hneg1 : cdf (gaussianReal 0 1) (ℓ₀ - (-1)) =
        1 - cdf (gaussianReal 0 1) (-ℓ₀ - 1) := by
      rw [show ℓ₀ - (-1) = -(-ℓ₀ - 1) by ring,
        TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    have hpos1 : cdf (gaussianReal 0 1) (ℓ₀ - 1) =
        1 - cdf (gaussianReal 0 1) (-ℓ₀ + 1) := by
      rw [show ℓ₀ - 1 = -(-ℓ₀ + 1) by ring,
        TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    rw [powerFun_normalTwoSidedRule_coe hα01 hℓ₀_lt_α.le (-1),
      powerFun_normalTwoSidedRule_coe hα01 hℓ₀_lt_α.le 1,
      ite_eq_left hℓ₀_lt_α, ite_eq_left hℓ₀_lt_α, hneg1, hpos1]
    have hsub_eq : stdNormalQuantile (1 - (α - cdf (gaussianReal 0 1) ℓ₀)) - (-1) =
        u₀ + 1 := by
      dsimp only [u₀]; ring
    rw [hsub_eq]
    change (1 - cdf (gaussianReal 0 1) (-ℓ₀ - 1)) + (1 - cdf (gaussianReal 0 1) (u₀ + 1)) <
      (1 - cdf (gaussianReal 0 1) (-ℓ₀ + 1)) + (1 - cdf (gaussianReal 0 1) (u₀ - 1))
    linarith

private lemma normal_twoSided_asym_gt_of_gt_half {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) (1 / 2))
    {ℓ : EReal} (hℓ_gt : (stdNormalQuantile (α / 2) : EReal) < ℓ)
    (hℓ_le : ℓ ≤ (stdNormalQuantile α : EReal)) :
    powerFun volume (gaussianLocationDensity 1) (normalTwoSidedRule α ℓ) 1 <
      powerFun volume (gaussianLocationDensity 1) (normalTwoSidedRule α ℓ) (-1) := by
  have hα01 : α ∈ Ioo (0 : ℝ) 1 := ⟨hα.1, hα.2.trans (by norm_num)⟩
  have hα2 : α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hα.1, by linarith [hα.2]⟩
  let u := normalTwoSidedUpper α ℓ
  have hℓu : ℓ < u := lt_normalTwoSidedUpper hα01 hℓ_le
  have hℓ'u' : -u < -ℓ := EReal.neg_lt_neg_iff.mpr hℓu
  have hp0 : powerFun volume (gaussianLocationDensity 1) (detTwoSidedStatRule id (-u) (-ℓ)) 0 =
      α := by
    rw [powerFun_gaussian_detTwoSided_neg ℓ u hℓu.le 0, neg_zero, ← normalTwoSidedRule_def]
    exact powerFun_normalTwoSidedRule_zero hα01 hℓ_le
  have hred := (simpleNull_normal_detTwoSided_reduction hα01 hℓ'u' hp0).2.2
  have hℓ'_lt : -u < (stdNormalQuantile (α / 2) : EReal) := by
    induction ℓ using EReal.rec with
    | bot => exact absurd hℓ_gt (not_lt_of_ge bot_le)
    | top => exact absurd hℓ_le (not_le_of_gt (EReal.coe_lt_top _))
    | coe ℓ₀ =>
      have hℓ₀_gt : stdNormalQuantile (α / 2) < ℓ₀ := EReal.coe_lt_coe_iff.mp hℓ_gt
      dsimp only [u]
      rw [normalTwoSidedUpper_coe]
      by_cases hlt : ℓ₀ < stdNormalQuantile α
      · rw [ite_eq_left hlt, ← EReal.coe_neg, EReal.coe_lt_coe_iff]
        have hcdf_gt : α / 2 < cdf (gaussianReal 0 1) ℓ₀ := by
          have h1 := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero) hℓ₀_gt
          rwa [cdf_gaussianReal_stdNormalQuantile hα2.1 hα2.2] at h1
        have hcdf_lt : cdf (gaussianReal 0 1) ℓ₀ < α := cdf_lt_of_lt_stdNormalQuantile hα01 hlt
        have hmem_one_sub : 1 - α / 2 ∈ Ioo (0 : ℝ) 1 :=
          ⟨by linarith [hα.2], by linarith [hα.1]⟩
        have hmem_u : 1 - (α - cdf (gaussianReal 0 1) ℓ₀) ∈ Ioo (0 : ℝ) 1 :=
          ⟨by linarith [hα.2, hcdf_gt, hα.1], by linarith⟩
        have hq := strictMonoOn_stdNormalQuantile hmem_one_sub hmem_u (by linarith)
        rw [stdNormalQuantile_one_sub hα2.1 hα2.2] at hq
        linarith
      · rw [ite_eq_right hlt, EReal.neg_top]
        exact EReal.bot_lt_coe _
  have hasym := normal_twoSided_asym_lt_of_lt_half hα hℓ'_lt
  rw [← hred, powerFun_gaussian_detTwoSided_neg ℓ u hℓu.le (-1), neg_neg,
    powerFun_gaussian_detTwoSided_neg ℓ u hℓu.le 1, ← normalTwoSidedRule_def] at hasym
  exact hasym

/-- **Section IV-B `β = 1` Symmetry and Uniqueness (`arXiv_SongDulekGezici.tex`, lines 513–545)**:
for `α = 1 / 10`, `v = 69 / 100`, and `β = 1`:
1. Every optimal randomized rule `δStar` satisfies `p(θ; δStar) = p(-θ; δStar)` on `[-1, 1]`.
2. Setting `ℓStar = (stdNormalQuantile (1 / 20) : EReal)`, `normalTwoSidedUpper (1 / 10) ℓStar =
   (-stdNormalQuantile (1 / 20) : EReal)`, `normalTwoSidedRule (1 / 10) ℓStar` is optimal of exact
   size `1 / 10`, and is the unique optimal rule in the `normalTwoSidedRule (1 / 10) ℓ` family. -/
theorem normalSimple_beta_one_symm_optimal :
    let θ₀ : Icc (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
    let Θ₁ : Set (Icc (-1 : ℝ) 1) := {θ : Icc (-1 : ℝ) 1 | θ ≠ θ₀}
    let f : Icc (-1 : ℝ) 1 → ℝ → ℝ := fun θ ↦ gaussianLocationDensity 1 θ
    let obj : (ℝ → ℝ) → ℝ := fun δ ↦
      (∫ θ in Ico (-1 : ℝ) 0,
        prospectWeight (69 / 100) (powerFun volume (gaussianLocationDensity 1) δ θ) ∂volume) +
      ∫ θ in Ioc (0 : ℝ) 1,
        prospectWeight (69 / 100) (powerFun volume (gaussianLocationDensity 1) δ θ) ∂volume
    let ℓStar : EReal := (stdNormalQuantile (1 / 20) : EReal)
    normalTwoSidedUpper (1 / 10) ℓStar = (-stdNormalQuantile (1 / 20) : EReal) ∧
      ℓStar ≤ (stdNormalQuantile (1 / 10) : EReal) ∧
      IsOptimalSimpleNull volume f θ₀ Θ₁ (prospectWeight (69 / 100))
        (normalSimpleAltPrior 1) (1 / 10) (normalTwoSidedRule (1 / 10) ℓStar) ∧
      powerFun volume (gaussianLocationDensity 1) (normalTwoSidedRule (1 / 10) ℓStar) 0 = 1 / 10 ∧
      (∀ δ : ℝ → ℝ, IsRandomizedTest δ →
        powerFun volume (gaussianLocationDensity 1) δ 0 ≤ 1 / 10 →
        obj δ ≤ obj (normalTwoSidedRule (1 / 10) ℓStar)) ∧
      (∀ δStar : ℝ → ℝ, IsOptimalSimpleNull volume f θ₀ Θ₁ (prospectWeight (69 / 100))
          (normalSimpleAltPrior 1) (1 / 10) δStar →
        ∀ θ ∈ Icc (-1 : ℝ) 1,
          powerFun volume (gaussianLocationDensity 1) δStar θ =
            powerFun volume (gaussianLocationDensity 1) δStar (-θ)) ∧
      (∀ ℓ : EReal, ℓ ≤ (stdNormalQuantile (1 / 10) : EReal) →
        IsOptimalSimpleNull volume f θ₀ Θ₁ (prospectWeight (69 / 100))
          (normalSimpleAltPrior 1) (1 / 10) (normalTwoSidedRule (1 / 10) ℓ) →
        ℓ = ℓStar) := by
  intro θ₀ Θ₁ f obj ℓStar
  have hα : (1 / 10 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := by norm_num
  have hα01 : (1 / 10 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hα2 : (1 / 20 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hℓStar_le : ℓStar ≤ (stdNormalQuantile (1 / 10) : EReal) :=
    EReal.coe_le_coe_iff.mpr (strictMonoOn_stdNormalQuantile hα2 hα01 (by norm_num)).le
  have huStar : normalTwoSidedUpper (1 / 10) ℓStar = (-stdNormalQuantile (1 / 20) : EReal) := by
    have hlt : stdNormalQuantile (1 / 20) < stdNormalQuantile (1 / 10) :=
      strictMonoOn_stdNormalQuantile hα2 hα01 (by norm_num)
    dsimp only [ℓStar]
    rw [normalTwoSidedUpper_coe, ite_eq_left hlt, cdf_gaussianReal_stdNormalQuantile hα2.1 hα2.2,
      show (1 : ℝ) - (1 / 10 - 1 / 20) = 1 - 1 / 20 by norm_num,
      stdNormalQuantile_one_sub hα2.1 hα2.2, EReal.coe_neg]
  have hv_pos : (0 : ℝ) < 69 / 100 := by norm_num
  have hg_reg := isRegularUtility_prospectWeight hv_pos
  obtain ⟨hf, _⟩ := gaussian_cont_tv_Icc
  have hobj_eq : ∀ ψ_δ : ℝ → ℝ, IsRandomizedTest ψ_δ →
      ∫ θ : Θ₁, prospectWeight (69 / 100) (powerFun volume f ψ_δ θ.1)
        ∂normalSimpleAltPrior 1 = (1 / 2 : ℝ) * obj ψ_δ := fun ψ_δ hψ_δ ↦ by
    have hp_cont : Continuous (fun θ : Icc (-1 : ℝ) 1 ↦
        powerFun volume (gaussianLocationDensity 1) ψ_δ (θ : ℝ)) :=
      continuous_powerFun_gaussian_Icc hψ_δ
    have hp_cont' : Continuous (fun θ : Θ₁ ↦ powerFun volume f ψ_δ θ.1) := by
      have heq : (fun θ : Θ₁ ↦ powerFun volume f ψ_δ θ.1) =
          fun θ : Θ₁ ↦ powerFun volume (gaussianLocationDensity 1) ψ_δ (θ.1 : ℝ) := by
        ext θ; exact powerFun_gaussian_coe ψ_δ θ.1
      rw [heq]; exact hp_cont.comp continuous_subtype_val
    have hω_cont : Continuous (fun θ : Θ₁ ↦
        prospectWeight (69 / 100) (powerFun volume f ψ_δ θ.1)) :=
      hg_reg.continuousOn.comp_continuous hp_cont' fun θ ↦ hf.powerFun_mem_Icc hψ_δ θ.1
    have hω_bdd : ∃ M : ℝ, ∀ θ : Θ₁,
        |prospectWeight (69 / 100) (powerFun volume f ψ_δ θ.1)| ≤ M := by
      obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
        hg_reg.continuousOn.abs
      exact ⟨|prospectWeight (69 / 100) t₀|, fun θ ↦ ht₀ (hf.powerFun_mem_Icc hψ_δ θ.1)⟩
    rw [integral_normalSimpleAltPrior one_pos hω_cont hω_bdd]
    rw [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num, one_mul]
    congr 1
    have hL : (∫ x in Ico (-1 : ℝ) 0,
        prospectWeight (69 / 100) (powerFun volume f ψ_δ (normalSimpleAltEmbed x)) ∂volume) =
        ∫ θ in Ico (-1 : ℝ) 0,
          prospectWeight (69 / 100) (powerFun volume (gaussianLocationDensity 1) ψ_δ θ)
          ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
      rw [powerFun_gaussian_coe, normalSimpleAltEmbed_coe_of_mem (Or.inl hx)]
    have hR : (∫ x in Ioc (0 : ℝ) 1,
        prospectWeight (69 / 100) (powerFun volume f ψ_δ (normalSimpleAltEmbed x)) ∂volume) =
        ∫ θ in Ioc (0 : ℝ) 1,
          prospectWeight (69 / 100) (powerFun volume (gaussianLocationDensity 1) ψ_δ θ)
          ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [powerFun_gaussian_coe, normalSimpleAltEmbed_coe_of_mem (Or.inr hx)]
    rw [hL, hR]
  have hsymm_all : ∀ δStar : ℝ → ℝ,
      IsOptimalSimpleNull volume f θ₀ Θ₁ (prospectWeight (69 / 100))
        (normalSimpleAltPrior 1) (1 / 10) δStar →
      ∀ θ ∈ Icc (-1 : ℝ) 1,
        powerFun volume (gaussianLocationDensity 1) δStar θ =
          powerFun volume (gaussianLocationDensity 1) δStar (-θ) := by
    intro δStar hopt θ hθ
    obtain ⟨hδ, hfeas0, hmax⟩ := isOptimalSimpleNull_iff.mp hopt
    have hfeas0' : powerFun volume (gaussianLocationDensity 1) δStar 0 ≤ 1 / 10 := by
      dsimp only [f, θ₀] at hfeas0
      rwa [powerFun_gaussian_coe] at hfeas0
    let δSym : ℝ → ℝ := fun y ↦ (δStar y + δStar (-y)) / 2
    have hδSym : IsRandomizedTest δSym := by
      rw [isRandomizedTest_iff]
      refine ⟨(hδ.measurable.add (hδ.measurable.comp measurable_neg)).div_const 2, fun y ↦ ?_⟩
      have h1 := hδ.mem_Icc y; have h2 := hδ.mem_Icc (-y)
      dsimp only [δSym]
      exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
    have hpSym : ∀ η : ℝ,
        powerFun volume (gaussianLocationDensity 1) δSym η =
          (powerFun volume (gaussianLocationDensity 1) δStar η +
            powerFun volume (gaussianLocationDensity 1) δStar (-η)) / 2 := fun η ↦ by
      have hf1 := isDensityFamily_gaussianLocationDensity zero_lt_one
      have h1 := hf1.integrable_mul_of_isRandomizedTest hδ η
      have hδn : IsRandomizedTest (fun y ↦ δStar (-y)) := by
        rw [isRandomizedTest_iff]
        exact ⟨hδ.measurable.comp measurable_neg, fun y ↦ hδ.mem_Icc (-y)⟩
      have h2 := hf1.integrable_mul_of_isRandomizedTest hδn η
      rw [← powerFun_gaussian_symm_arg η, powerFun_apply, powerFun_apply, powerFun_apply]
      have hsplit : (fun y ↦ δSym y * gaussianLocationDensity 1 η y) =
          fun y ↦ (δStar y * gaussianLocationDensity 1 η y +
            δStar (-y) * gaussianLocationDensity 1 η y) / 2 := by
        ext y; dsimp only [δSym]; ring
      rw [hsplit, integral_div, integral_add h1 h2]
    have hfeas_sym : powerFun volume f δSym θ₀ ≤ 1 / 10 := by
      rw [powerFun_gaussian_coe, show (θ₀ : ℝ) = 0 from rfl, hpSym 0, neg_zero]
      linarith
    have hle_opt := hmax δSym hδSym hfeas_sym
    rw [hobj_eq δSym hδSym, hobj_eq δStar hδ] at hle_opt
    have hle_obj : obj δSym ≤ obj δStar := le_of_mul_le_mul_left hle_opt (by positivity)
    let pPos : ℝ → ℝ := fun η ↦ powerFun volume (gaussianLocationDensity 1) δStar η
    let pNeg : ℝ → ℝ := fun η ↦ powerFun volume (gaussianLocationDensity 1) δStar (-η)
    have hc_base : Continuous (fun η : Icc (-1 : ℝ) 1 ↦
        powerFun volume (gaussianLocationDensity 1) δStar (η : ℝ)) :=
      continuous_powerFun_gaussian_Icc hδ
    have hpPos_cont : ContinuousOn pPos (Icc 0 1) := by
      refine continuousOn_iff_continuous_domRestrict.mpr ?_
      exact hc_base.comp (Continuous.subtype_mk continuous_subtype_val
        fun η ↦ ⟨by linarith [η.2.1], η.2.2⟩)
    have hpNeg_cont : ContinuousOn pNeg (Icc 0 1) := by
      refine continuousOn_iff_continuous_domRestrict.mpr ?_
      exact hc_base.comp (Continuous.subtype_mk continuous_subtype_val.neg
        fun η ↦ by dsimp; exact ⟨by linarith [η.2.2], by linarith [η.2.1]⟩)
    have hpPos_mem : ∀ η ∈ Icc (0 : ℝ) 1, pPos η ∈ Icc (0 : ℝ) (2 / 5) := fun η hη ↦ by
      have hη1 : η ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hη.1], hη.2⟩
      have h0 : 0 ≤ pPos η := by
        dsimp only [pPos]
        rw [← powerFun_gaussian_coe δStar ⟨η, hη1⟩]
        exact (hf.powerFun_mem_Icc hδ ⟨η, hη1⟩).1
      exact ⟨h0, normal_powerFun_le_two_fifths_of_size_one_tenth hδ hfeas0' hη1⟩
    have hpNeg_mem : ∀ η ∈ Icc (0 : ℝ) 1, pNeg η ∈ Icc (0 : ℝ) (2 / 5) := fun η hη ↦ by
      have hη1 : -η ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hη.2], by linarith [hη.1]⟩
      have h0 : 0 ≤ pNeg η := by
        dsimp only [pNeg]
        rw [← powerFun_gaussian_coe δStar ⟨-η, hη1⟩]
        exact (hf.powerFun_mem_Icc hδ ⟨-η, hη1⟩).1
      exact ⟨h0, normal_powerFun_le_two_fifths_of_size_one_tenth hδ hfeas0' hη1⟩
    have hcomp_neg : ∀ (ψ_δ : ℝ → ℝ),
        (∫ η in Ico (-1 : ℝ) 0,
          prospectWeight (69 / 100)
            (powerFun volume (gaussianLocationDensity 1) ψ_δ η) ∂volume) =
        ∫ η in Ioc (0 : ℝ) 1,
          prospectWeight (69 / 100)
            (powerFun volume (gaussianLocationDensity 1) ψ_δ (-η)) ∂volume := fun ψ_δ ↦ by
      rw [integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      simpa only [neg_zero] using (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
        (fun η ↦ prospectWeight (69 / 100)
          (powerFun volume (gaussianLocationDensity 1) ψ_δ η))).symm
    have hω_cont : ContinuousOn (prospectWeight (69 / 100)) (Icc 0 (2 / 5)) :=
      (isRegularUtility_prospectWeight hv_pos).continuousOn.mono
        (Icc_subset_Icc_right (by norm_num))
    have hint_neg : IntegrableOn (fun η ↦ prospectWeight (69 / 100) (pNeg η)) (Ioc 0 1) volume :=
      (hω_cont.comp hpNeg_cont hpNeg_mem).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_pos : IntegrableOn (fun η ↦ prospectWeight (69 / 100) (pPos η)) (Ioc 0 1) volume :=
      (hω_cont.comp hpPos_cont hpPos_mem).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hobj_star : obj δStar = ∫ η in Ioc (0 : ℝ) 1,
        (prospectWeight (69 / 100) (pNeg η) + prospectWeight (69 / 100) (pPos η)) ∂volume := by
      dsimp only [obj]
      rw [hcomp_neg δStar, integral_add hint_neg hint_pos]
    have hobj_sym : obj δSym = ∫ η in Ioc (0 : ℝ) 1,
        (2 * prospectWeight (69 / 100) ((pNeg η + pPos η) / 2)) ∂volume := by
      dsimp only [obj]
      rw [hcomp_neg δSym]
      have heq1 : (fun η ↦ prospectWeight (69 / 100)
          (powerFun volume (gaussianLocationDensity 1) δSym (-η))) =
          fun η ↦ prospectWeight (69 / 100) ((pNeg η + pPos η) / 2) := by
        ext η; rw [hpSym (-η), neg_neg]
      have heq2 : (fun η ↦ prospectWeight (69 / 100)
          (powerFun volume (gaussianLocationDensity 1) δSym η)) =
          fun η ↦ prospectWeight (69 / 100) ((pNeg η + pPos η) / 2) := by
        ext η; rw [hpSym η]; congr 2; dsimp only [pNeg, pPos]; ring
      rw [heq1, heq2, ← two_mul]
      exact (integral_const_mul (2 : ℝ) _).symm
    have hstrict :=
      (strict_symm_improvement_integral_Ioc hpNeg_cont hpPos_cont hpNeg_mem hpPos_mem).2
    have h_all_eq : ∀ η ∈ Icc (0 : ℝ) 1, pNeg η = pPos η := fun η hη ↦ by
      by_contra hne
      have hlt := hstrict ⟨η, hη, hne⟩
      rw [← hobj_star, ← hobj_sym] at hlt
      linarith
    rcases le_or_gt 0 θ with h0 | h0
    · exact (h_all_eq θ ⟨h0, hθ.2⟩).symm
    · have heq := h_all_eq (-θ) ⟨by linarith, by linarith [hθ.1]⟩
      dsimp only [pNeg, pPos] at heq
      rwa [neg_neg] at heq
  have huniq : ∀ ℓ : EReal, ℓ ≤ (stdNormalQuantile (1 / 10) : EReal) →
      IsOptimalSimpleNull volume f θ₀ Θ₁ (prospectWeight (69 / 100))
        (normalSimpleAltPrior 1) (1 / 10) (normalTwoSidedRule (1 / 10) ℓ) →
      ℓ = ℓStar := by
    intro ℓ hℓ_le hopt
    have hsym := hsymm_all (normalTwoSidedRule (1 / 10) ℓ) hopt 1 (by constructor <;> norm_num)
    rcases lt_trichotomy ℓ ℓStar with hlt | rfl | hgt
    · have hlt' : ℓ < (stdNormalQuantile ((1 / 10 : ℝ) / 2) : EReal) := by
        rw [show (1 / 10 : ℝ) / 2 = 1 / 20 by norm_num]; exact hlt
      exact absurd hsym (normal_twoSided_asym_lt_of_lt_half hα hlt').ne'
    · rfl
    · have hgt' : (stdNormalQuantile ((1 / 10 : ℝ) / 2) : EReal) < ℓ := by
        rw [show (1 / 10 : ℝ) / 2 = 1 / 20 by norm_num]; exact hgt
      exact absurd hsym (normal_twoSided_asym_gt_of_gt_half hα hgt' hℓ_le).ne
  obtain ⟨ℓ₀, hℓ₀_le, hopt₀, _, hmax₀⟩ :=
    normalSimple_lebesgue_exists_normalTwoSidedRule (β := 1) (v := 69 / 100) (α := 1 / 10)
      one_pos (by norm_num)
      ((hasPosDerivOnOpenUnit_prospectWeight_iff (by norm_num)).mp
        (hasPosDerivOnOpenUnit_prospectWeight_of_half_le (by norm_num)))
      hα01
  have hℓ₀_eq : ℓ₀ = ℓStar := huniq ℓ₀ hℓ₀_le hopt₀
  subst hℓ₀_eq
  refine ⟨huStar, hℓStar_le, hopt₀, powerFun_normalTwoSidedRule_zero hα01 hℓStar_le,
    fun δ hδ hfeas ↦ ?_, hsymm_all, huniq⟩
  simpa only [one_mul] using hmax₀ δ hδ hfeas

end NormalBetaOne

end Papers.arxiv_2505_17851
