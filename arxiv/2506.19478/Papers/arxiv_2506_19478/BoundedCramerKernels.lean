module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leif Döring, Benedikt Wille, Maximilian
   Birr, Mihail Bîrsan, Martin Slowik, "ADDQ: Adaptive Distributional Double Q-Learning",
   arXiv:2506.19478 (v1), https://arxiv.org/abs/2506.19478. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19478.CategoricalPolicyEval

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.ConditionalExpectation

/-!
# Bounded-Support Cramér Integrability, Giry Measurability, and Transition Identities

This module provides bounded-support Cramér bounds and mean transport, Cramér inner-product and
projection linearity identities, Giry measurability of `bootstrapPushforward`, `cramerInner`, and
`cramerDistSq`, the conditional transition-expectation formula over `(R_t, S_{t+1}, A_{t+1})`,
and the categorical Cramér-inner and weight decompositions used in Lemma F.4 and Theorems 3.1/F.2
of `arXiv:2506.19478v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_19478.bootstrapPushforward_compl_Icc_eq_zero`,
  `Papers.arxiv_2506_19478.cramerDistSq_le_of_compl_Icc`,
  `Papers.arxiv_2506_19478.integrable_id_of_compl_Icc`,
  `Papers.arxiv_2506_19478.abs_integral_id_le_of_compl_Icc`,
  `Papers.arxiv_2506_19478.integral_id_bootstrapPushforward`,
  `Papers.arxiv_2506_19478.cramerDistSq_bootstrapPushforward_le`,
  `Papers.arxiv_2506_19478.cramerDistSq_addqTargetMixture_le`:
  support invariance, uniform Cramér bounds, mean transport, and contractions for `γ ∈ [0, 1)`.
* `Papers.arxiv_2506_19478.measurable_integral_id_of_support_Icc`,
  `Papers.arxiv_2506_19478.measurable_bootstrapPushforward`,
  `Papers.arxiv_2506_19478.measurable_cramerInner_of_support_Icc`,
  `Papers.arxiv_2506_19478.measurable_cramerDistSq_of_support_Icc`:
  Giry measurability on bounded-support probability kernels.
* `Papers.arxiv_2506_19478.condExp_comp_rsa_eq`,
  `Papers.arxiv_2506_19478.cramerInner_categoricalCramerProj_right`,
  `Papers.arxiv_2506_19478.categoricalCramerCumWeight_distBellmanOp`:
  conditional transition formula and categorical Cramér decompositions.

## Source correspondence

* Appendix F (Remark F.1, Proof of Lemma F.4, Step 1 of Theorem F.2,
  `main.tex`, lines 1668–1680, 1737–1750, 1913–1964).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Appendix A).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19478

open Convexity MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Bounded-Support Preservation, Cramér Bounds, Mean Transport, and Linearity -/

section BoundedSupport

/-- Affine bootstrap `b_{r,γ}#ν` preserves support in `[a, b]` whenever `0 ≤ γ < 1`,
`r ∈ [Rmin, Rmax]`, and `[Rmin/(1-γ), Rmax/(1-γ)] ⊆ [a, b]`. -/
theorem bootstrapPushforward_compl_Icc_eq_zero {a b Rmin Rmax r γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ha : a ≤ Rmin / (1 - γ)) (hb : Rmax / (1 - γ) ≤ b)
    (hr : r ∈ Set.Icc Rmin Rmax) {ν : Measure ℝ} (hν : ν (Set.Icc a b)ᶜ = 0) :
    bootstrapPushforward r γ ν (Set.Icc a b)ᶜ = 0 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have ha' : (1 - γ) * a ≤ Rmin := by rw [mul_comm]; exact (le_div_iff₀ h1γ).mp ha
  have hb' : Rmax ≤ (1 - γ) * b := by rw [mul_comm]; exact (div_le_iff₀ h1γ).mp hb
  rw [bootstrapPushforward_def, Measure.map_apply (by fun_prop) measurableSet_Icc.compl]
  refine measure_mono_null (fun z hz ↦ ?_) hν
  intro hzab
  apply hz
  exact ⟨by nlinarith [hr.1, hzab.1], by nlinarith [hr.2, hzab.2]⟩

/-- Squared Cramér distance between probability measures supported on `[a, b]` is bounded by
`b - a`. -/
theorem cramerDistSq_le_of_compl_Icc {a b : ℝ} (hab : a ≤ b) {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Set.Icc a b)ᶜ = 0) (hν : ν (Set.Icc a b)ᶜ = 0) :
    cramerDistSq μ ν ≤ b - a := by
  have hnorm_μ := hasFiniteCramerNorm_of_measure_compl_Icc_eq_zero hμ
  have hnorm_ν := hasFiniteCramerNorm_of_measure_compl_Icc_eq_zero hν
  have hint : Integrable (fun x ↦ (cdf μ x - cdf ν x) ^ 2) volume :=
    hnorm_μ.integrable_cdf_sub_sq hnorm_ν
  have hd1 : Disjoint (Set.Iio a) (Set.Ici a) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1 h2
  have hd2 : Disjoint (Set.Ico a b) (Set.Ici b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1.2 h2
  have hsplit : cramerDistSq μ ν =
      (∫ x in Set.Iio a, (cdf μ x - cdf ν x) ^ 2) +
        ((∫ x in Set.Ico a b, (cdf μ x - cdf ν x) ^ 2) +
          ∫ x in Set.Ici b, (cdf μ x - cdf ν x) ^ 2) := by
    rw [cramerDistSq_apply, ← setIntegral_univ, ← Set.Iio_union_Ici (a := a),
      setIntegral_union hd1 measurableSet_Ici hint.integrableOn hint.integrableOn,
      ← Set.Ico_union_Ici_eq_Ici hab,
      setIntegral_union hd2 measurableSet_Ici hint.integrableOn hint.integrableOn]
  have hz_l : (∫ x in Set.Iio a, (cdf μ x - cdf ν x) ^ 2) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      have h1 : cdf μ x = 0 := Measure.cdf_eq_zero_of_ae_lt μ
        ((ae_iff.mpr hμ).mono fun _ hy ↦ (Set.mem_Iio.mp hx).trans_le hy.1)
      have h2 : cdf ν x = 0 := Measure.cdf_eq_zero_of_ae_lt ν
        ((ae_iff.mpr hν).mono fun _ hy ↦ (Set.mem_Iio.mp hx).trans_le hy.1)
      simp [h1, h2]
  have hz_r : (∫ x in Set.Ici b, (cdf μ x - cdf ν x) ^ 2) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      have h1 : cdf μ x = 1 :=
        Measure.cdf_eq_one_of_ae_le μ ((ae_iff.mpr hμ).mono fun _ hy ↦ hy.2.trans hx)
      have h2 : cdf ν x = 1 :=
        Measure.cdf_eq_one_of_ae_le ν ((ae_iff.mpr hν).mono fun _ hy ↦ hy.2.trans hx)
      simp [h1, h2]
  rw [hsplit, hz_l, hz_r, zero_add, add_zero]
  let _ : IsFiniteMeasure (volume.restrict (Set.Ico a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  refine (setIntegral_mono_on hint.integrableOn
    (integrable_const (μ := volume.restrict (Set.Ico a b)) (1 : ℝ))
    measurableSet_Ico fun x _ ↦ ?_).trans_eq ?_
  · have h1 := cdf_nonneg μ x; have h2 := cdf_le_one μ x
    have h3 := cdf_nonneg ν x; have h4 := cdf_le_one ν x
    have habs : |cdf μ x - cdf ν x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [habs]
  · rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ico,
      max_eq_left (sub_nonneg.mpr hab)]

/-- Integrability of `id` on a finite measure supported on `[a, b]`. -/
theorem integrable_id_of_compl_Icc {a b : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Set.Icc a b)ᶜ = 0) : Integrable (fun z : ℝ ↦ z) μ :=
  (integrable_const (max |a| |b|)).mono' measurable_id.aestronglyMeasurable
    ((ae_iff.mpr hμ).mono fun z hz ↦ by
      rw [Real.norm_eq_abs]
      rcases le_or_gt 0 z with h0 | h0
      · rw [abs_of_nonneg h0]; exact (hz.2.trans (le_abs_self b)).trans (le_max_right _ _)
      · rw [abs_of_neg h0]; exact ((neg_le_neg hz.1).trans (neg_le_abs a)).trans (le_max_left _ _))

/-- Expectation of `id` under a probability measure supported on `[a, b]` lies in `[a, b]` and
has absolute value at most `max |a| |b|`. -/
theorem abs_integral_id_le_of_compl_Icc {a b : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc a b)ᶜ = 0) :
    (∫ z, z ∂μ) ∈ Set.Icc a b ∧ |∫ z, z ∂μ| ≤ max |a| |b| := by
  have hint : Integrable (fun z : ℝ ↦ z) μ := integrable_id_of_compl_Icc hμ
  have hae : ∀ᵐ z ∂μ, z ∈ Set.Icc a b := ae_iff.mpr hμ
  have hlo : a ≤ ∫ z, z ∂μ := by
    simpa using integral_mono_ae (integrable_const a) hint (hae.mono fun _ hz ↦ hz.1)
  have hhi : ∫ z, z ∂μ ≤ b := by
    simpa using integral_mono_ae hint (integrable_const b) (hae.mono fun _ hz ↦ hz.2)
  refine ⟨⟨hlo, hhi⟩, ?_⟩
  rcases le_or_gt 0 (∫ z, z ∂μ) with h0 | h0
  · rw [abs_of_nonneg h0]; exact (hhi.trans (le_abs_self b)).trans (le_max_right _ _)
  · rw [abs_of_neg h0]; exact ((neg_le_neg hlo).trans (neg_le_abs a)).trans (le_max_left _ _)

/-- Mean transport under `bootstrapPushforward r γ ν` for probability measures supported on
`[a, b]`. -/
theorem integral_id_bootstrapPushforward {a b : ℝ} (r γ : ℝ) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ν (Set.Icc a b)ᶜ = 0) :
    ∫ z, z ∂(bootstrapPushforward r γ ν) = r + γ * ∫ z, z ∂ν := by
  have hintν : Integrable (fun z : ℝ ↦ z) ν := integrable_id_of_compl_Icc hν
  rw [bootstrapPushforward_def, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_const r) (hintν.const_mul γ), integral_const, smul_eq_mul,
    probReal_univ, one_mul, integral_const_mul]

/-- Mean preservation under `addqTargetMixture β μ₁ μ₂` for `[a, b]`-supported probability
measures with `0 ≤ β ≤ 1`. -/
theorem integral_id_addqTargetMixture {a b β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : μ₁ (Set.Icc a b)ᶜ = 0) (hμ₂ : μ₂ (Set.Icc a b)ᶜ = 0) :
    ∫ z, z ∂(addqTargetMixture β μ₁ μ₂) = β * (∫ z, z ∂μ₁) + (1 - β) * ∫ z, z ∂μ₂ := by
  have h1 := integrable_id_of_compl_Icc hμ₁
  have h2 := integrable_id_of_compl_Icc hμ₂
  rw [addqTargetMixture_eq, integral_add_measure (h1.smul_measure ENNReal.ofReal_ne_top)
      (h2.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hβ₀, ENNReal.toReal_ofReal (sub_nonneg.mpr hβ₁)]

/-- Uniform `γ`-contraction of `cramerDistSq` under `bootstrapPushforward` for all `γ ≥ 0`. -/
theorem cramerDistSq_bootstrapPushforward_le (r : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    cramerDistSq (bootstrapPushforward r γ μ) (bootstrapPushforward r γ ν) ≤
      γ * cramerDistSq μ ν := by
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · have hm : bootstrapPushforward r 0 μ = Measure.dirac r := by
      simp [bootstrapPushforward_def]
    have hn : bootstrapPushforward r 0 ν = Measure.dirac r := by
      simp [bootstrapPushforward_def]
    rw [hm, hn, cramerDistSq_self, zero_mul]
  · rw [bootstrapPushforward_def, bootstrapPushforward_def]
    exact (cramerDistSq_map_affine r hγ_pos).le

/-- Uniform convexity bound for `cramerDistSq` under `addqTargetMixture`. -/
theorem cramerDistSq_addqTargetMixture_le {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {μ₁ μ₂ ν₁ ν₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] (hμ₁ : HasFiniteCramerNorm μ₁)
    (hμ₂ : HasFiniteCramerNorm μ₂) (hν₁ : HasFiniteCramerNorm ν₁)
    (hν₂ : HasFiniteCramerNorm ν₂) :
    cramerDistSq (addqTargetMixture β μ₁ μ₂) (addqTargetMixture β ν₁ ν₂) ≤
      β * cramerDistSq μ₁ ν₁ + (1 - β) * cramerDistSq μ₂ ν₂ := by
  simpa [addqTargetMixture_def] using
    cramerDistSq_convexComb_le hμ₁ hμ₂ hν₁ hν₂ (sub_nonneg.mpr hβ₁) (by linarith)

/-- `addqTargetMixture β` preserves support in `[a, b]`. -/
theorem addqTargetMixture_compl_Icc_eq_zero {a b β : ℝ} {μ₁ μ₂ : Measure ℝ}
    (hμ₁ : μ₁ (Set.Icc a b)ᶜ = 0) (hμ₂ : μ₂ (Set.Icc a b)ᶜ = 0) :
    addqTargetMixture β μ₁ μ₂ (Set.Icc a b)ᶜ = 0 := by
  simp [addqTargetMixture_eq, hμ₁, hμ₂]

/-- `bootstrapPushforward r γ` commutes with `addqTargetMixture β`. -/
theorem bootstrapPushforward_addqTargetMixture (r γ β : ℝ) (μ₁ μ₂ : Measure ℝ) :
    bootstrapPushforward r γ (addqTargetMixture β μ₁ μ₂) =
      addqTargetMixture β (bootstrapPushforward r γ μ₁) (bootstrapPushforward r γ μ₂) := by
  refine Measure.ext fun s hs ↦ ?_
  have hm : Measurable (fun z : ℝ ↦ r + γ * z) := by fun_prop
  simp [bootstrapPushforward_def, addqTargetMixture_eq, Measure.map_apply hm hs]

/-- `categoricalCramerProj θ hθ` commutes with `addqTargetMixture β` for `0 ≤ β ≤ 1`. -/
theorem categoricalCramerProj_addqTargetMixture {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] :
    categoricalCramerProj θ hθ (addqTargetMixture β μ₁ μ₂) =
      addqTargetMixture β (categoricalCramerProj θ hθ μ₁) (categoricalCramerProj θ hθ μ₂) := by
  rw [addqTargetMixture_def, addqTargetMixture_def]
  exact categoricalCramerProj_convexComb θ hθ μ₁ μ₂ (sub_nonneg.mpr hβ₁) (by linarith)

/-- Telescoping split of `cramerInner ρ₁ ρ₂ μ ν` at an intermediate measure `τ`. -/
theorem cramerInner_split_right {ρ₁ ρ₂ μ τ ν : Measure ℝ}
    (hρ₁ : HasFiniteCramerNorm ρ₁) (hρ₂ : HasFiniteCramerNorm ρ₂)
    (hμ : HasFiniteCramerNorm μ) (hτ : HasFiniteCramerNorm τ) (hν : HasFiniteCramerNorm ν) :
    cramerInner ρ₁ ρ₂ μ ν = cramerInner ρ₁ ρ₂ μ τ + cramerInner ρ₁ ρ₂ τ ν := by
  have heq : (fun x ↦ (cdf ρ₁ x - cdf ρ₂ x) * (cdf μ x - cdf ν x)) =
      fun x ↦ (cdf ρ₁ x - cdf ρ₂ x) * (cdf μ x - cdf τ x) +
        (cdf ρ₁ x - cdf ρ₂ x) * (cdf τ x - cdf ν x) := by ext x; ring
  rw [cramerInner_apply, heq, integral_add (hρ₁.integrable_cdf_sub_mul hρ₂ hμ hτ)
    (hρ₁.integrable_cdf_sub_mul hρ₂ hτ hν), ← cramerInner_apply, ← cramerInner_apply]

/-- Convex-combination linearity of `cramerInner` in the right pair. -/
theorem cramerInner_addqTargetMixture_right {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {ρ₁ ρ₂ μ₁ μ₂ ν : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hρ₁ : HasFiniteCramerNorm ρ₁) (hρ₂ : HasFiniteCramerNorm ρ₂)
    (hμ₁ : HasFiniteCramerNorm μ₁) (hμ₂ : HasFiniteCramerNorm μ₂) (hν : HasFiniteCramerNorm ν) :
    cramerInner ρ₁ ρ₂ (addqTargetMixture β μ₁ μ₂) ν =
      β * cramerInner ρ₁ ρ₂ μ₁ ν + (1 - β) * cramerInner ρ₁ ρ₂ μ₂ ν := by
  have heq : (fun x ↦ (cdf ρ₁ x - cdf ρ₂ x) * (cdf (addqTargetMixture β μ₁ μ₂) x - cdf ν x)) =
      fun x ↦ β * ((cdf ρ₁ x - cdf ρ₂ x) * (cdf μ₁ x - cdf ν x)) +
        (1 - β) * ((cdf ρ₁ x - cdf ρ₂ x) * (cdf μ₂ x - cdf ν x)) := by
    ext x
    rw [addqTargetMixture_def, cdf_convexComb (sub_nonneg.mpr hβ₁) (by linarith), sub_sub_cancel]
    ring
  rw [cramerInner_apply, heq,
    integral_add ((hρ₁.integrable_cdf_sub_mul hρ₂ hμ₁ hν).const_mul β)
      ((hρ₁.integrable_cdf_sub_mul hρ₂ hμ₂ hν).const_mul (1 - β)),
    integral_const_mul, integral_const_mul, ← cramerInner_apply, ← cramerInner_apply]

end BoundedSupport

/-! ### 2. Giry Measurability on Bounded-Support Kernels -/

section GiryMeasurability

/-- Measurability of the return expectation `ω ↦ ∫ z, z ∂(μ ω)` for measurable kernels supported
on `[a, b]`. -/
theorem measurable_integral_id_of_support_Icc {Ω : Type*} {m : MeasurableSpace Ω}
    {a b : ℝ} (hab : a ≤ b) {μ : Ω → Measure ℝ} [∀ ω, IsProbabilityMeasure (μ ω)]
    (hμ_supp : ∀ ω, μ ω (Set.Icc a b)ᶜ = 0) (hμ : Measurable[m] μ) :
    Measurable[m] fun ω ↦ ∫ z, z ∂(μ ω) := by
  let φ : ℝ → ℝ := fun z ↦ min b (max a z) - a
  have hφ_nn : ∀ z, 0 ≤ φ z := fun z ↦ sub_nonneg.mpr (le_min hab (le_max_left a z))
  have hφ_meas : Measurable φ := by fun_prop
  have heq : (fun ω ↦ ∫ z, z ∂(μ ω)) =
      fun ω ↦ a + (∫⁻ z, ENNReal.ofReal (φ z) ∂(μ ω)).toReal := by
    ext ω
    have h_ae : ∀ᵐ z ∂(μ ω), z = a + φ z := (ae_iff.mpr (hμ_supp ω)).mono fun z hz ↦ by
      dsimp only [φ]
      rw [max_eq_right hz.1, min_eq_right hz.2]; ring
    have hint_φ : Integrable φ (μ ω) :=
      Integrable.of_bound hφ_meas.aestronglyMeasurable (b - a) (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (hφ_nn z)]; exact sub_le_sub_right (min_le_left _ _) a)
    rw [integral_congr_ae h_ae, integral_add (integrable_const a) hint_φ, integral_const,
      smul_eq_mul, probReal_univ, one_mul,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hφ_nn) hφ_meas.aestronglyMeasurable]
  rw [heq]
  exact measurable_const.add (ENNReal.measurable_toReal.comp
    ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hφ_meas)).comp hμ))

/-- Measurability of `ω ↦ bootstrapPushforward (r ω) γ (μ ω)` for `γ ≥ 0`. -/
theorem measurable_bootstrapPushforward {Ω : Type*} {m : MeasurableSpace Ω}
    {r : Ω → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) {μ : Ω → Measure ℝ}
    [∀ ω, IsProbabilityMeasure (μ ω)] (hr : Measurable[m] r) (hμ : Measurable[m] μ) :
    Measurable[m] fun ω ↦ bootstrapPushforward (r ω) γ (μ ω) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (mα := m)
    (S := Set.range Set.Iic) (borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic ?_
  rintro _ ⟨x, rfl⟩
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · have heq : (fun ω ↦ bootstrapPushforward (r ω) 0 (μ ω) (Set.Iic x)) =
        fun ω ↦ if r ω ≤ x then (1 : ℝ≥0∞) else 0 := by
      ext ω; simp [bootstrapPushforward_def, Set.indicator_apply]
    rw [heq]
    exact Measurable.ite (hr measurableSet_Iic) measurable_const measurable_const
  · have hmeas_eq : ∀ ω, bootstrapPushforward (r ω) γ (μ ω) (Set.Iic x) =
        μ ω (Set.Iic ((x - r ω) / γ)) := fun ω ↦ by
      rw [bootstrapPushforward_def, Measure.map_apply (by fun_prop) measurableSet_Iic]
      congr 1; ext z
      simp only [Set.mem_preimage, Set.mem_Iic, le_div_iff₀ hγ_pos]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    simp_rw [hmeas_eq]
    let k : ℕ → Ω → ℤ := fun n ω ↦ Int.ceil (((x - r ω) / γ) * (2 : ℝ) ^ n)
    let q : ℕ → Ω → ℝ := fun n ω ↦ (k n ω : ℝ) / (2 : ℝ) ^ n
    have hk_meas : ∀ n, Measurable[m] (k n) := fun n s _ ↦ by
      have hf : Measurable[m] fun ω ↦ ((x - r ω) / γ) * (2 : ℝ) ^ n :=
        ((measurable_const.sub hr).div_const γ).mul_const ((2 : ℝ) ^ n)
      have hpre : k n ⁻¹' s = ⋃ j ∈ s, {ω | (j : ℝ) - 1 < ((x - r ω) / γ) * (2 : ℝ) ^ n ∧
          ((x - r ω) / γ) * (2 : ℝ) ^ n ≤ (j : ℝ)} := by
        ext ω
        constructor
        · intro h
          refine Set.mem_iUnion.mpr ⟨k n ω, Set.mem_iUnion.mpr ⟨h, ?_⟩⟩
          exact Int.ceil_eq_iff.mp rfl
        · intro h
          rcases Set.mem_iUnion.mp h with ⟨j, hj⟩
          rcases Set.mem_iUnion.mp hj with ⟨hjs, h1, h2⟩
          change k n ω ∈ s
          rwa [show k n ω = j from Int.ceil_eq_iff.mpr ⟨h1, h2⟩]
      rw [hpre]
      exact MeasurableSet.biUnion s.to_countable fun j _ ↦
        (hf measurableSet_Ioi).inter (hf measurableSet_Iic)
    have hq_anti : ∀ ω, Antitone (fun n ↦ Set.Iic (q n ω)) := fun ω ↦ by
      refine antitone_nat_of_succ_le fun n ↦ Set.Iic_subset_Iic.mpr ?_
      dsimp only [q, k]
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hceil_le : Int.ceil (((x - r ω) / γ) * (2 : ℝ) ^ (n + 1)) ≤
          2 * Int.ceil (((x - r ω) / γ) * (2 : ℝ) ^ n) := by
        rw [Int.ceil_le, Int.cast_mul, Int.cast_ofNat, pow_succ]
        have h1 := Int.le_ceil (((x - r ω) / γ) * (2 : ℝ) ^ n)
        linarith [h1]
      have hcast : (Int.ceil (((x - r ω) / γ) * (2 : ℝ) ^ (n + 1)) : ℝ) ≤
          2 * (Int.ceil (((x - r ω) / γ) * (2 : ℝ) ^ n) : ℝ) := by
        exact_mod_cast hceil_le
      rw [pow_succ'] at hcast
      rw [pow_succ', div_le_div_iff₀ (by positivity) h2n]
      nlinarith
    have hiInter : ∀ ω, (⋂ n : ℕ, Set.Iic (q n ω)) = Set.Iic ((x - r ω) / γ) := fun ω ↦ by
      ext z; simp only [Set.mem_iInter, Set.mem_Iic]; refine ⟨fun hz ↦ ?_, fun hz n ↦ ?_⟩
      · have hlt : ∀ n : ℕ, z < (x - r ω) / γ + (1 : ℝ) / (2 : ℝ) ^ n := fun n ↦ by
          have hc := Int.ceil_lt_add_one (((x - r ω) / γ) * (2 : ℝ) ^ n)
          have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have hq_lt : q n ω < (x - r ω) / γ + 1 / (2 : ℝ) ^ n := by
            dsimp only [q, k]; rw [div_lt_iff₀ h2n]
            nlinarith [div_mul_cancel₀ (1 : ℝ) h2n.ne']
          exact (hz n).trans_lt hq_lt
        refine le_of_tendsto_of_tendsto (tendsto_const_nhds (f := atTop)) ?_
          (Eventually.of_forall fun n ↦ (hlt n).le)
        simpa using (tendsto_const_nhds (x := (x - r ω) / γ)).add
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
      · have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        exact hz.trans ((le_div_iff₀ h2n).mpr (Int.le_ceil _))
    have hn_meas : ∀ n : ℕ, Measurable[m] fun ω ↦ μ ω (Set.Iic (q n ω)) := fun n ↦ by
      have hsum : (fun ω ↦ μ ω (Set.Iic (q n ω))) = fun ω ↦
          ∑' j : ℤ, if j = k n ω then μ ω (Set.Iic ((j : ℝ) / (2 : ℝ) ^ n)) else 0 := by
        ext ω; exact (tsum_ite_eq (k n ω) fun j ↦ μ ω (Set.Iic ((j : ℝ) / (2 : ℝ) ^ n))).symm
      rw [hsum]
      refine Measurable.tsum fun j ↦ ?_
      have hset : MeasurableSet[m] {ω | j = k n ω} := by
        have heq : {ω | j = k n ω} = k n ⁻¹' {j} := by ext ω; exact eq_comm
        rw [heq]; exact (hk_meas n) (measurableSet_singleton j)
      exact Measurable.ite hset
        ((Measure.measurable_coe measurableSet_Iic).comp hμ) measurable_const
    have htend : ∀ ω, Tendsto (fun n ↦ μ ω (Set.Iic (q n ω))) atTop
        (𝓝 (μ ω (Set.Iic ((x - r ω) / γ)))) := fun ω ↦ by
      rw [← hiInter ω]
      exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
        (hq_anti ω) ⟨0, measure_ne_top _ _⟩
    exact measurable_of_tendsto_metrizable hn_meas (tendsto_pi_nhds.mpr htend)

private lemma measurable_cdf_eval {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Ω → Measure ℝ} [∀ ω, IsProbabilityMeasure (μ ω)] (hμ : Measurable[m] μ) (c : ℝ) :
    Measurable[m] fun ω ↦ cdf (μ ω) c := by
  simp_rw [cdf_eq_real, measureReal_def]
  exact ENNReal.measurable_toReal.comp ((Measure.measurable_coe measurableSet_Iic).comp hμ)

/-- Measurability of `ω ↦ cramerInner (μ₁ ω) (ν₁ ω) (μ₂ ω) (ν₂ ω)` on `[a, b]`-supported
kernels via right-endpoint Riemann sums and right-continuity of CDFs. -/
theorem measurable_cramerInner_of_support_Icc {Ω : Type*} {m : MeasurableSpace Ω}
    {a b : ℝ} (hab : a ≤ b) {μ₁ ν₁ μ₂ ν₂ : Ω → Measure ℝ}
    [∀ ω, IsProbabilityMeasure (μ₁ ω)] [∀ ω, IsProbabilityMeasure (ν₁ ω)]
    [∀ ω, IsProbabilityMeasure (μ₂ ω)] [∀ ω, IsProbabilityMeasure (ν₂ ω)]
    (hμ₁_s : ∀ ω, μ₁ ω (Set.Icc a b)ᶜ = 0) (hν₁_s : ∀ ω, ν₁ ω (Set.Icc a b)ᶜ = 0)
    (hμ₂_s : ∀ ω, μ₂ ω (Set.Icc a b)ᶜ = 0) (hν₂_s : ∀ ω, ν₂ ω (Set.Icc a b)ᶜ = 0)
    (hμ₁ : Measurable[m] μ₁) (hν₁ : Measurable[m] ν₁)
    (hμ₂ : Measurable[m] μ₂) (hν₂ : Measurable[m] ν₂) :
    Measurable[m] fun ω ↦ cramerInner (μ₁ ω) (ν₁ ω) (μ₂ ω) (ν₂ ω) := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · have hzero : (fun ω ↦ cramerInner (μ₁ ω) (ν₁ ω) (μ₂ ω) (ν₂ ω)) = fun _ ↦ 0 := by
      ext ω
      have hsq : cramerDistSq (μ₁ ω) (ν₁ ω) = 0 := le_antisymm
        ((cramerDistSq_le_of_compl_Icc le_rfl (hμ₁_s ω) (hν₁_s ω)).trans_eq (sub_self _))
        (cramerDistSq_nonneg _ _)
      have h0 := abs_cramerInner_le_mul_cramerDist
        (hasFiniteCramerNorm_of_measure_compl_Icc_eq_zero (hμ₁_s ω))
        (hasFiniteCramerNorm_of_measure_compl_Icc_eq_zero (hν₁_s ω))
        (hasFiniteCramerNorm_of_measure_compl_Icc_eq_zero (hμ₂_s ω))
        (hasFiniteCramerNorm_of_measure_compl_Icc_eq_zero (hν₂_s ω))
      rw [cramerDist_apply, hsq, Real.sqrt_zero, zero_mul, abs_nonpos_iff] at h0
      exact h0
    rw [hzero]; exact measurable_const
  · let g : Ω → ℝ → ℝ := fun ω x ↦
      (cdf (μ₁ ω) x - cdf (ν₁ ω) x) * (cdf (μ₂ ω) x - cdf (ν₂ ω) x)
    have hg_bdd : ∀ ω x, |g ω x| ≤ 4 := fun ω x ↦ by
      have h1 : |cdf (μ₁ ω) x - cdf (ν₁ ω) x| ≤ 2 := abs_le.mpr
        ⟨by linarith [cdf_nonneg (μ₁ ω) x, cdf_le_one (ν₁ ω) x],
          by linarith [cdf_le_one (μ₁ ω) x, cdf_nonneg (ν₁ ω) x]⟩
      have h2 : |cdf (μ₂ ω) x - cdf (ν₂ ω) x| ≤ 2 := abs_le.mpr
        ⟨by linarith [cdf_nonneg (μ₂ ω) x, cdf_le_one (ν₂ ω) x],
          by linarith [cdf_le_one (μ₂ ω) x, cdf_nonneg (ν₂ ω) x]⟩
      rw [abs_mul]; exact (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have heq_int : ∀ ω, cramerInner (μ₁ ω) (ν₁ ω) (μ₂ ω) (ν₂ ω) =
        ∫ x in Set.Ico a b, g ω x := fun ω ↦ by
      rw [cramerInner_apply, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      rw [Set.mem_Ico, not_and_or, not_le, not_lt] at hx
      rcases hx with hx | hx
      · have h1 : cdf (μ₁ ω) x = 0 :=
          Measure.cdf_eq_zero_of_ae_lt _ ((ae_iff.mpr (hμ₁_s ω)).mono fun _ h ↦ hx.trans_le h.1)
        have h2 : cdf (ν₁ ω) x = 0 :=
          Measure.cdf_eq_zero_of_ae_lt _ ((ae_iff.mpr (hν₁_s ω)).mono fun _ h ↦ hx.trans_le h.1)
        simp [h1, h2]
      · have h1 : cdf (μ₁ ω) x = 1 :=
          Measure.cdf_eq_one_of_ae_le _ ((ae_iff.mpr (hμ₁_s ω)).mono fun _ h ↦ h.2.trans hx)
        have h2 : cdf (ν₁ ω) x = 1 :=
          Measure.cdf_eq_one_of_ae_le _ ((ae_iff.mpr (hν₁_s ω)).mono fun _ h ↦ h.2.trans hx)
        simp [h1, h2]
    let R : ℕ → Ω → ℝ := fun n ω ↦ ((b - a) / ((n : ℝ) + 1)) *
      ∑ k : Fin (n + 1), g ω (a + ((k : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1)))
    have hR_meas : ∀ n, Measurable[m] (R n) := fun n ↦ by
      refine measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ ?_)
      exact ((measurable_cdf_eval hμ₁ _).sub (measurable_cdf_eval hν₁ _)).mul
        ((measurable_cdf_eval hμ₂ _).sub (measurable_cdf_eval hν₂ _))
    have htend : ∀ ω, Tendsto (fun n ↦ R n ω) atTop
        (𝓝 (cramerInner (μ₁ ω) (ν₁ ω) (μ₂ ω) (ν₂ ω))) := fun ω ↦ by
      rw [heq_int ω]
      let νIco : Measure ℝ := volume.restrict (Set.Ico a b)
      have _ : IsFiniteMeasure νIco :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
      let step : ℕ → ℝ → ℝ := fun n x ↦ ∑ k : Fin (n + 1),
        (Set.Ico (a + (k : ℝ) * ((b - a) / ((n : ℝ) + 1)))
          (a + ((k : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1)))).indicator
            (fun _ ↦ g ω (a + ((k : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1)))) x
      have hstep_meas : ∀ n, AEStronglyMeasurable (step n) νIco := fun n ↦
        (Finset.measurable_sum _ fun k _ ↦
          measurable_const.indicator measurableSet_Ico).aestronglyMeasurable
      have hstep_bdd : ∀ n, ∀ᵐ x ∂νIco, ‖step n x‖ ≤ 4 := fun n ↦
        Eventually.of_forall fun x ↦ by
          dsimp only [step]
          by_cases hx : ∃ k : Fin (n + 1), x ∈ Set.Ico
              (a + (k : ℝ) * ((b - a) / ((n : ℝ) + 1)))
              (a + ((k : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1)))
          · obtain ⟨k₀, hk₀⟩ := hx
            rw [Finset.sum_eq_single k₀]
            · rw [Set.indicator_of_mem hk₀, Real.norm_eq_abs]; exact hg_bdd ω _
            · intro k _ hkne
              rw [Set.indicator_of_notMem]
              intro hmem
              have hpos : (0 : ℝ) < (b - a) / ((n : ℝ) + 1) :=
                div_pos (sub_pos.mpr hab_lt) (by positivity)
              have hlt : (k : ℕ) < k₀ ∨ (k₀ : ℕ) < k := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hkne)
              rcases hlt with hlt | hlt
              · have h1 : ((k : ℕ) + 1 : ℝ) ≤ (k₀ : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hlt
                nlinarith [hmem.2, hk₀.1]
              · have h1 : ((k₀ : ℕ) + 1 : ℝ) ≤ (k : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hlt
                nlinarith [hk₀.2, hmem.1]
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
          · push Not at hx
            rw [Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (hx k) _, norm_zero]
            norm_num
      have hstep_int : ∀ n, ∫ x, step n x ∂νIco = R n ω := fun n ↦ by
        have hpos : (0 : ℝ) < (b - a) / ((n : ℝ) + 1) :=
          div_pos (sub_pos.mpr hab_lt) (by positivity)
        rw [integral_finsetSum Finset.univ fun k _ ↦
          (integrable_const _ : Integrable _ νIco).indicator measurableSet_Ico]
        have hterm : ∀ k : Fin (n + 1),
            ∫ x, (Set.Ico (a + (k : ℝ) * ((b - a) / ((n : ℝ) + 1)))
              (a + ((k : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1)))).indicator
                (fun _ ↦ g ω (a + ((k : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1)))) x ∂νIco =
            ((b - a) / ((n : ℝ) + 1)) *
              g ω (a + ((k : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1))) := fun k ↦ by
          rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul]
          dsimp only [νIco]
          rw [measureReal_restrict_apply measurableSet_Ico]
          have hinter : Set.Ico (a + (k : ℝ) * ((b - a) / ((n : ℝ) + 1)))
              (a + ((k : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1))) ∩ Set.Ico a b =
              Set.Ico (a + (k : ℝ) * ((b - a) / ((n : ℝ) + 1)))
                (a + ((k : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1))) := by
            refine Set.inter_eq_left.mpr fun z hz ↦ ⟨?_, ?_⟩
            · have : 0 ≤ (k : ℝ) * ((b - a) / ((n : ℝ) + 1)) :=
                mul_nonneg (Nat.cast_nonneg _) hpos.le
              linarith [hz.1]
            · have hk1 : ((k : ℝ) + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast k.isLt
              have hle : ((k : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1)) ≤ b - a :=
                calc ((k : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1))
                    ≤ ((n : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1)) :=
                      mul_le_mul_of_nonneg_right hk1 hpos.le
                  _ = b - a := mul_div_cancel₀ _ (by positivity)
              linarith [hz.2]
          rw [hinter, Real.volume_real_Ico, max_eq_left (by nlinarith [hpos])]
          congr 1; ring
        simp_rw [hterm, ← Finset.mul_sum]; rfl
      have hstep_lim : ∀ᵐ x ∂νIco, Tendsto (fun n ↦ step n x) atTop (𝓝 (g ω x)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
        have hpos : ∀ n : ℕ, (0 : ℝ) < (b - a) / ((n : ℝ) + 1) := fun n ↦
          div_pos (sub_pos.mpr hab_lt) (by positivity)
        let idx (n : ℕ) : Fin (n + 1) := ⟨Nat.floor ((x - a) / ((b - a) / ((n : ℝ) + 1))), by
          have hlt_real : (x - a) / ((b - a) / ((n : ℝ) + 1)) < (n : ℝ) + 1 := by
            rw [div_lt_iff₀ (hpos n)]
            calc x - a < b - a := sub_lt_sub_right hx.2 a
              _ = ((n : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1)) :=
                  (mul_div_cancel₀ _ (by positivity)).symm
          exact (Nat.floor_lt (div_nonneg (sub_nonneg.mpr hx.1) (hpos n).le)).mpr
            (by exact_mod_cast hlt_real)⟩
        have hidx : ∀ n : ℕ, ((idx n : ℕ) : ℝ) =
            Nat.floor ((x - a) / ((b - a) / ((n : ℝ) + 1))) := fun _ ↦ rfl
        have hstep_eq : ∀ n, step n x =
            g ω (a + (((idx n : ℕ) : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1))) := fun n ↦ by
          dsimp only [step]
          have hmem : x ∈ Set.Ico (a + ((idx n : ℕ) : ℝ) * ((b - a) / ((n : ℝ) + 1)))
              (a + (((idx n : ℕ) : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1))) := by
            have hnn : 0 ≤ (x - a) / ((b - a) / ((n : ℝ) + 1)) :=
              div_nonneg (sub_nonneg.mpr hx.1) (hpos n).le
            have hfl := Nat.floor_le hnn
            have hlt := Nat.lt_floor_add_one ((x - a) / ((b - a) / ((n : ℝ) + 1)))
            rw [le_div_iff₀ (hpos n)] at hfl
            rw [div_lt_iff₀ (hpos n)] at hlt
            rw [hidx n]
            exact ⟨by linarith, by linarith⟩
          rw [Finset.sum_eq_single (idx n)]
          · exact Set.indicator_of_mem hmem _
          · intro k _ hkne
            rw [Set.indicator_of_notMem]
            intro hmem'
            have hlt : (k : ℕ) < idx n ∨ (idx n : ℕ) < k := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hkne)
            rcases hlt with hlt | hlt
            · have h1 : ((k : ℕ) + 1 : ℝ) ≤ (idx n : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hlt
              nlinarith [hmem'.2, hmem.1, hpos n]
            · have h1 : ((idx n : ℕ) + 1 : ℝ) ≤ (k : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hlt
              nlinarith [hmem.2, hmem'.1, hpos n]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        simp_rw [hstep_eq]
        let y : ℕ → ℝ := fun n ↦ a + (((idx n : ℕ) : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1))
        have hy_ge : ∀ n, x ≤ y n := fun n ↦ by
          have hlt := Nat.lt_floor_add_one ((x - a) / ((b - a) / ((n : ℝ) + 1)))
          rw [div_lt_iff₀ (hpos n)] at hlt
          dsimp only [y]; rw [hidx n]; linarith
        have hy_le : ∀ n, y n ≤ x + (b - a) / ((n : ℝ) + 1) := fun n ↦ by
          have hnn : 0 ≤ (x - a) / ((b - a) / ((n : ℝ) + 1)) :=
            div_nonneg (sub_nonneg.mpr hx.1) (hpos n).le
          have hfl := Nat.floor_le hnn
          rw [le_div_iff₀ (hpos n)] at hfl
          dsimp only [y]; rw [hidx n]; nlinarith
        have hy_rhs : Tendsto (fun n : ℕ ↦ x + (b - a) / ((n : ℝ) + 1)) atTop (𝓝 x) := by
          have h0 : Tendsto (fun n : ℕ ↦ (b - a) * (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
            simpa using
              (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ b - a) atTop (𝓝 (b - a))).mul
                tendsto_one_div_add_atTop_nhds_zero_nat
          simpa [div_eq_mul_inv] using
            (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ x) atTop (𝓝 x)).add h0
        have hy_tend : Tendsto y atTop (𝓝 x) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hy_rhs hy_ge hy_le
        have hy_within : Tendsto y atTop (nhdsWithin x (Set.Ici x)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y hy_tend
            (Eventually.of_forall hy_ge)
        have hcont : ContinuousWithinAt (g ω) (Set.Ici x) x :=
          (((isCdf_cdf (μ₁ ω)).continuousWithinAt_Ici x).sub
            ((isCdf_cdf (ν₁ ω)).continuousWithinAt_Ici x)).mul
            (((isCdf_cdf (μ₂ ω)).continuousWithinAt_Ici x).sub
              ((isCdf_cdf (ν₂ ω)).continuousWithinAt_Ici x))
        exact hcont.tendsto.comp hy_within
      simpa only [hstep_int] using tendsto_integral_of_dominated_convergence (fun _ ↦ (4 : ℝ))
        hstep_meas (integrable_const _) hstep_bdd hstep_lim
    exact measurable_of_tendsto_metrizable hR_meas (tendsto_pi_nhds.mpr htend)

/-- Measurability of `ω ↦ cramerDistSq (μ ω) (ν ω)` on `[a, b]`-supported kernels. -/
theorem measurable_cramerDistSq_of_support_Icc {Ω : Type*} {m : MeasurableSpace Ω}
    {a b : ℝ} (hab : a ≤ b) {μ ν : Ω → Measure ℝ}
    [∀ ω, IsProbabilityMeasure (μ ω)] [∀ ω, IsProbabilityMeasure (ν ω)]
    (hμ_s : ∀ ω, μ ω (Set.Icc a b)ᶜ = 0) (hν_s : ∀ ω, ν ω (Set.Icc a b)ᶜ = 0)
    (hμ : Measurable[m] μ) (hν : Measurable[m] ν) :
    Measurable[m] fun ω ↦ cramerDistSq (μ ω) (ν ω) := by
  simpa only [cramerInner_self] using
    measurable_cramerInner_of_support_Icc hab hμ_s hν_s hμ_s hν_s hμ hν hμ hν

end GiryMeasurability

/-! ### 3. Conditional Transition Expectation and Categorical Cramér Decompositions -/

section ConditionalExpectationAndCramerInner

/-- Conditional expectation formula over `(R, S_next, A_next)` given sub-σ-algebra `m` under the
Markov rollout law `P(R ∈ B, S_next = s', A_next = a' | m) = κ(s, a)(B × {s'}) π(s', a')`. -/
theorem condExp_comp_rsa_eq {S A : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [Fintype A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (κ : S → A → Measure (ℝ × S)) [∀ s a, IsProbabilityMeasure (κ s a)] (π : S → PMF A)
    {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ mΩ)
    {s : Ω → S} {a : Ω → A} {R : Ω → ℝ} {S_next : Ω → S} {A_next : Ω → A}
    (hs : Measurable[m] s) (ha : Measurable[m] a)
    (hR : Measurable R) (hSn : Measurable S_next) (hAn : Measurable A_next)
    (hlaw : ∀ (B : Set ℝ) s' a', MeasurableSet B →
      P[Set.indicator {ω | R ω ∈ B ∧ S_next ω = s' ∧ A_next ω = a'} 1 | m] =ᵐ[P]
        fun ω ↦ (κ (s ω) (a ω)).real (B ×ˢ {s'}) * (π s' a').toReal)
    {φ : ℝ → S → A → ℝ} (hφ_meas : ∀ s' a', Measurable (fun r ↦ φ r s' a'))
    {C : ℝ} (hφ_bdd : ∀ r s' a', |φ r s' a'| ≤ C) :
    P[fun ω ↦ φ (R ω) (S_next ω) (A_next ω) | m] =ᵐ[P]
      fun ω ↦ ∑ s' : S, ∑ a' : A, (π s' a').toReal *
        ∫ r, φ r s' a' ∂rewardSubmeasure κ (s ω) (a ω) s' := by
  let lhs : Ω → ℝ := fun ω ↦ φ (R ω) (S_next ω) (A_next ω)
  let rhs : Ω → ℝ := fun ω ↦ ∑ s' : S, ∑ a' : A, (π s' a').toReal *
    ∫ r, φ r s' a' ∂rewardSubmeasure κ (s ω) (a ω) s'
  have hlhs_meas : Measurable[mΩ] lhs := by
    classical
    have heq : lhs = fun ω ↦ ∑ s' : S, ∑ a' : A,
        if S_next ω = s' ∧ A_next ω = a' then φ (R ω) s' a' else 0 := by
      ext ω
      rw [Finset.sum_eq_single (S_next ω) (fun s' _ hs' ↦
          Finset.sum_eq_zero fun a' _ ↦ by simp [hs'.symm])
          (fun hmem ↦ False.elim (hmem (Finset.mem_univ _))),
        Finset.sum_eq_single (A_next ω) (fun a' _ ha' ↦ by simp [ha'.symm])
          (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))]
      simp [lhs]
    rw [heq]
    refine Finset.measurable_sum _ fun s' _ ↦ Finset.measurable_sum _ fun a' _ ↦ ?_
    exact Measurable.ite
      ((hSn (measurableSet_singleton s')).inter (hAn (measurableSet_singleton a')))
      ((hφ_meas s' a').comp hR) measurable_const
  have hlhs_int : Integrable lhs P :=
    Integrable.of_bound hlhs_meas.aestronglyMeasurable C
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hφ_bdd _ _ _)
  have hrhs_meas : StronglyMeasurable[m] rhs :=
    ((measurable_of_finite (f := fun p : S × A ↦ ∑ s' : S, ∑ a' : A, (π s' a').toReal *
      ∫ r, φ r s' a' ∂rewardSubmeasure κ p.1 p.2 s')).comp (hs.prodMk ha)).stronglyMeasurable
  have hrhs_int : Integrable rhs P :=
    Integrable.of_bound (hrhs_meas.mono hm).aestronglyMeasurable
      (∑ _s' : S, ∑ _a' : A, |C|) (Eventually.of_forall fun ω ↦ by
        dsimp only [rhs]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s' _ ↦ ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a' _ ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        have hπ1 : (π s' a').toReal ≤ 1 :=
          (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans_eq ENNReal.toReal_one
        have hrew1 : (rewardSubmeasure κ (s ω) (a ω) s').real Set.univ ≤ 1 := by
          rw [rewardSubmeasure_real_univ, stateTransProb_def]
          exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        have hint_bd : |∫ r, φ r s' a' ∂rewardSubmeasure κ (s ω) (a ω) s'| ≤ |C| := by
          calc |∫ r, φ r s' a' ∂rewardSubmeasure κ (s ω) (a ω) s'|
              ≤ ∫ r, ‖φ r s' a'‖ ∂rewardSubmeasure κ (s ω) (a ω) s' := by
                simpa only [Real.norm_eq_abs] using
                  norm_integral_le_integral_norm (fun r ↦ φ r s' a')
            _ ≤ ∫ _r, |C| ∂rewardSubmeasure κ (s ω) (a ω) s' := by
                refine integral_mono ?_ (integrable_const _) fun r ↦ ?_
                · exact Integrable.of_bound (hφ_meas s' a').norm.aestronglyMeasurable C
                    (Eventually.of_forall fun y ↦ by
                      rw [norm_norm, Real.norm_eq_abs]; exact hφ_bdd _ _ _)
                · rw [Real.norm_eq_abs]; exact (hφ_bdd r s' a').trans (le_abs_self C)
            _ = (rewardSubmeasure κ (s ω) (a ω) s').real Set.univ * |C| := by
                rw [integral_const, smul_eq_mul]
            _ ≤ |C| := by nlinarith [abs_nonneg C]
        nlinarith [abs_nonneg C, ENNReal.toReal_nonneg (a := π s' a')])
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hlhs_int
    (fun _ _ _ ↦ hrhs_int.integrableOn) ?_ hrhs_meas.aestronglyMeasurable).symm
  intro E hE _
  let Ep : S × A → Set Ω := fun p ↦ E ∩ {ω | s ω = p.1 ∧ a ω = p.2}
  have hEp_m : ∀ p, MeasurableSet[m] (Ep p) := fun p ↦
    hE.inter ((hs (measurableSet_singleton p.1)).inter (ha (measurableSet_singleton p.2)))
  have hEp_mΩ : ∀ p, MeasurableSet (Ep p) := fun p ↦ hm _ (hEp_m p)
  have hEp_disj : Pairwise fun p q : S × A ↦ Disjoint (Ep p) (Ep q) :=
    fun _ _ hpq ↦ Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦
      hpq (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  have hE_eq : E = ⋃ p : S × A, Ep p := by ext ω; simp [Ep]
  have hsum_L : ∫ ω in E, lhs ω ∂P = ∑ p : S × A, ∫ ω in Ep p, lhs ω ∂P := by
    rw [hE_eq, integral_iUnion hEp_mΩ hEp_disj hlhs_int.integrableOn, tsum_fintype]
  have hsum_R : ∫ ω in E, rhs ω ∂P = ∑ p : S × A, ∫ ω in Ep p, rhs ω ∂P := by
    rw [hE_eq, integral_iUnion hEp_mΩ hEp_disj hrhs_int.integrableOn, tsum_fintype]
  rw [hsum_L, hsum_R]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  let D : S → A → Set Ω := fun s' a' ↦ Ep p ∩ {ω | S_next ω = s' ∧ A_next ω = a'}
  have hD_mΩ : ∀ sa' : S × A, MeasurableSet (D sa'.1 sa'.2) := fun sa' ↦
    (hEp_mΩ p).inter ((hSn (measurableSet_singleton sa'.1)).inter
      (hAn (measurableSet_singleton sa'.2)))
  have hD_disj : Pairwise fun x y : S × A ↦ Disjoint (D x.1 x.2) (D y.1 y.2) :=
    fun _ _ hxy ↦ Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦
      hxy (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  have hEp_eq : Ep p = ⋃ sa' : S × A, D sa'.1 sa'.2 := by ext ω; simp [D]
  have hD_int : ∑ sa' : S × A, ∫ ω in D sa'.1 sa'.2, lhs ω ∂P = ∫ ω in Ep p, lhs ω ∂P := by
    rw [hEp_eq, integral_iUnion hD_mΩ hD_disj hlhs_int.integrableOn, tsum_fintype]
  rw [← hD_int, Fintype.sum_prod_type]
  have hrhs_p : ∫ ω in Ep p, rhs ω ∂P =
      P.real (Ep p) * ∑ s' : S, ∑ a' : A, (π s' a').toReal *
        ∫ r, φ r s' a' ∂rewardSubmeasure κ p.1 p.2 s' := by
    have hcongr : Set.EqOn rhs (fun _ ↦ ∑ s' : S, ∑ a' : A, (π s' a').toReal *
        ∫ r, φ r s' a' ∂rewardSubmeasure κ p.1 p.2 s') (Ep p) := fun ω hω ↦ by
      obtain ⟨_, hsω, haω⟩ := hω
      simp only [rhs, hsω, haω]
    rw [setIntegral_congr_fun (hEp_mΩ p) hcongr, setIntegral_const, smul_eq_mul]
  rw [hrhs_p, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  have hmap_eq : (P.restrict (D s' a')).map R =
      ENNReal.ofReal (P.real (Ep p) * (π s' a').toReal) • rewardSubmeasure κ p.1 p.2 s' := by
    refine Measure.ext fun B hB ↦ ?_
    rw [Measure.map_apply hR hB, Measure.restrict_apply (hR hB), smul_apply, smul_eq_mul]
    have hset : R ⁻¹' B ∩ D s' a' =
        Ep p ∩ {ω | R ω ∈ B ∧ S_next ω = s' ∧ A_next ω = a'} := by
      ext ω; simp [D, and_comm, and_assoc, and_left_comm]
    have hind_int : Integrable (Set.indicator {ω | R ω ∈ B ∧ S_next ω = s' ∧ A_next ω = a'}
        (1 : Ω → ℝ)) P :=
      (integrable_const 1).indicator ((hR hB).inter ((hSn (measurableSet_singleton s')).inter
        (hAn (measurableSet_singleton a'))))
    have hsc := setIntegral_condExp (m₀ := mΩ) hm hind_int (hEp_m p)
    have hl_int := setIntegral_congr_ae (hEp_mΩ p) ((hlaw B s' a' hB).mono fun ω hω _ ↦ hω)
    have hind_eq : ∫ ω in Ep p, Set.indicator {ω | R ω ∈ B ∧ S_next ω = s' ∧ A_next ω = a'}
        (1 : Ω → ℝ) ω ∂P = P.real (R ⁻¹' B ∩ D s' a') := by
      have hm_ind : MeasurableSet {ω | R ω ∈ B ∧ S_next ω = s' ∧ A_next ω = a'} :=
        (hR hB).inter ((hSn (measurableSet_singleton s')).inter (hAn (measurableSet_singleton a')))
      rw [setIntegral_indicator hm_ind]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, ← hset]
    have hr_int : ∫ ω in Ep p, ((κ (s ω) (a ω)).real (B ×ˢ {s'}) * (π s' a').toReal) ∂P =
        P.real (Ep p) * ((κ p.1 p.2).real (B ×ˢ {s'}) * (π s' a').toReal) := by
      rw [setIntegral_congr_fun (hEp_mΩ p) (fun ω hω ↦ by
        obtain ⟨_, hsω, haω⟩ := hω
        rw [hsω, haω]), setIntegral_const, smul_eq_mul]
    have hrew_B : rewardSubmeasure κ p.1 p.2 s' B = (κ p.1 p.2) (B ×ˢ {s'}) := by
      rw [rewardSubmeasure_def, Measure.map_apply measurable_fst hB,
        Measure.restrict_apply (measurable_fst hB)]
      congr 1; ext ⟨r, t⟩; simp [and_comm]
    have hP_real : P.real (R ⁻¹' B ∩ D s' a') = (P (R ⁻¹' B ∩ D s' a')).toReal :=
      measureReal_def _ _
    have heq_real : (P (R ⁻¹' B ∩ D s' a')).toReal =
        P.real (Ep p) * (π s' a').toReal * (κ p.1 p.2).real (B ×ˢ {s'}) := by
      rw [← hP_real, ← hind_eq, ← hsc, hl_int, hr_int]; ring
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _), heq_real,
      ENNReal.ofReal_mul (mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg),
      hrew_B, measureReal_def (κ p.1 p.2), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hcongr_D : Set.EqOn lhs (fun ω ↦ φ (R ω) s' a') (D s' a') := fun ω hω ↦ by
    obtain ⟨_, hsnω, hanω⟩ := hω
    simp only [lhs, hsnω, hanω]
  rw [setIntegral_congr_fun (hD_mΩ (s', a')) hcongr_D]
  symm
  have hint_map : ∫ ω in D s' a', φ (R ω) s' a' ∂P =
      ∫ ω, φ (R ω) s' a' ∂(P.restrict (D s' a')) := rfl
  change (∫ ω in D s' a', φ (R ω) s' a' ∂P) = _
  rw [hint_map, ← integral_map hR.aemeasurable (hφ_meas s' a').aestronglyMeasurable, hmap_eq,
    integral_smul_measure, ENNReal.toReal_ofReal
      (mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg), smul_eq_mul]
  ring

private lemma intervalIntegral_grid_split {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (g : ℝ → ℝ) (hg : Integrable g volume) :
    (∫ z in θ 0..θ (Fin.last m), g z) =
      ∑ i : Fin m, ∫ z in θ i.castSucc..θ i.succ, g z := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun k ↦ θ k.castSucc)
    simp only [Fin.castSucc_zero] at hprev
    simp_rw [← Fin.succ_castSucc] at hprev
    rw [← Fin.succ_last,
      ← intervalIntegral.integral_add_adjacent_intervals
        (b := θ (Fin.last n).castSucc) hg.intervalIntegrable hg.intervalIntegrable,
      hprev]

/-- Expansion of `cramerInner ρ₁ ρ₂ (Π_C μ₁) (Π_C μ₂)` against categorical projections via
interval-averaged CDF increments and `categoricalCramerCumWeight`. -/
theorem cramerInner_categoricalCramerProj_right {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (hθ : StrictMono θ) (ρ₁ ρ₂ μ₁ μ₂ : Measure ℝ) :
    cramerInner ρ₁ ρ₂ (categoricalCramerProj θ hθ μ₁) (categoricalCramerProj θ hθ μ₂) =
      ∑ i : Fin m, (∫ z in θ i.castSucc..θ i.succ, (cdf ρ₁ z - cdf ρ₂ z)) *
        (categoricalCramerCumWeight θ i μ₁ - categoricalCramerCumWeight θ i μ₂) := by
  let σ₁ := categoricalCramerProj θ hθ μ₁
  let σ₂ := categoricalCramerProj θ hθ μ₂
  have hg_int : Integrable (fun z ↦ (cdf ρ₁ z - cdf ρ₂ z) * (cdf σ₁ z - cdf σ₂ z)) volume := by
    let g : ℝ → ℝ := fun z ↦ (cdf ρ₁ z - cdf ρ₂ z) * (cdf σ₁ z - cdf σ₂ z)
    have hm : Measurable g := ((monotone_cdf _).measurable.sub (monotone_cdf _).measurable).mul
      ((monotone_cdf _).measurable.sub (monotone_cdf _).measurable)
    let _ : IsFiniteMeasure (volume.restrict (Set.Icc (θ 0) (θ (Fin.last m)))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    refine ((integrable_indicator_iff
      (measurableSet_Icc : MeasurableSet (Set.Icc (θ 0) (θ (Fin.last m))))).mpr
      (integrable_const (4 : ℝ))).mono' hm.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hz : z ∈ Set.Icc (θ 0) (θ (Fin.last m))
    · rw [Set.indicator_of_mem hz]
      have ha1 : |cdf ρ₁ z - cdf ρ₂ z| ≤ 2 := abs_le.mpr
        ⟨by linarith [cdf_nonneg ρ₁ z, cdf_le_one ρ₂ z],
          by linarith [cdf_le_one ρ₁ z, cdf_nonneg ρ₂ z]⟩
      have ha2 : |cdf σ₁ z - cdf σ₂ z| ≤ 2 := abs_le.mpr
        ⟨by linarith [cdf_nonneg σ₁ z, cdf_le_one σ₂ z],
          by linarith [cdf_le_one σ₁ z, cdf_nonneg σ₂ z]⟩
      rw [abs_mul]; exact (mul_le_mul ha1 ha2 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz
      have h0 : (cdf ρ₁ z - cdf ρ₂ z) * (cdf σ₁ z - cdf σ₂ z) = 0 := by
        rcases hz with hlt | hgt
        · simp [σ₁, σ₂, cdf_categoricalCramerProj_of_lt_first θ hθ _ hlt]
        · simp [σ₁, σ₂, cdf_categoricalCramerProj_of_last_le θ hθ _ hgt.le]
      rw [h0, abs_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ by norm_num) _
  have hab : θ 0 ≤ θ (Fin.last m) := hθ.monotone (Fin.zero_le _)
  have hd1 : Disjoint (Set.Iio (θ 0)) (Set.Ici (θ 0)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1 h2
  have hd2 : Disjoint (Set.Ico (θ 0) (θ (Fin.last m))) (Set.Ici (θ (Fin.last m))) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1.2 h2
  have hsplit : cramerInner ρ₁ ρ₂ σ₁ σ₂ =
      (∫ z in Set.Iio (θ 0), (cdf ρ₁ z - cdf ρ₂ z) * (cdf σ₁ z - cdf σ₂ z)) +
        ((∫ z in θ 0..θ (Fin.last m), (cdf ρ₁ z - cdf ρ₂ z) * (cdf σ₁ z - cdf σ₂ z)) +
          ∫ z in Set.Ici (θ (Fin.last m)), (cdf ρ₁ z - cdf ρ₂ z) * (cdf σ₁ z - cdf σ₂ z)) := by
    rw [cramerInner_apply, ← setIntegral_univ, ← Set.Iio_union_Ici (a := θ 0),
      setIntegral_union hd1 measurableSet_Ici hg_int.integrableOn hg_int.integrableOn,
      ← Set.Ico_union_Ici_eq_Ici hab,
      setIntegral_union hd2 measurableSet_Ici hg_int.integrableOn hg_int.integrableOn,
      intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ico_ae_eq_Ioc.symm]
  have hz_l : (∫ z in Set.Iio (θ 0), (cdf ρ₁ z - cdf ρ₂ z) * (cdf σ₁ z - cdf σ₂ z)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
      simp [σ₁, σ₂, cdf_categoricalCramerProj_of_lt_first θ hθ _ (Set.mem_Iio.mp hz)]
  have hz_r : (∫ z in Set.Ici (θ (Fin.last m)),
      (cdf ρ₁ z - cdf ρ₂ z) * (cdf σ₁ z - cdf σ₂ z)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
      simp [σ₁, σ₂, cdf_categoricalCramerProj_of_last_le θ hθ _ (Set.mem_Ici.mp hz)]
  rw [hsplit, hz_l, hz_r, zero_add, add_zero, intervalIntegral_grid_split θ _ hg_int]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hle : θ i.castSucc ≤ θ i.succ := (hθ i.castSucc_lt_succ).le
  rw [intervalIntegral.integral_of_le hle, Measure.restrict_congr_set Ico_ae_eq_Ioc.symm,
    setIntegral_congr_fun measurableSet_Ico fun z hz ↦ by
      rw [cdf_categoricalCramerProj_of_mem_Ico θ hθ μ₁ i hz,
        cdf_categoricalCramerProj_of_mem_Ico θ hθ μ₂ i hz,
        ← categoricalCramerCumWeight_apply, ← categoricalCramerCumWeight_apply],
    ← Measure.restrict_congr_set Ico_ae_eq_Ioc.symm, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_mul_const]

/-- Projection invariance of `categoricalCramerCumWeight`. -/
theorem categoricalCramerCumWeight_categoricalCramerProj {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (hθ : StrictMono θ) (i : Fin m) (μ : Measure ℝ) :
    categoricalCramerCumWeight θ i (categoricalCramerProj θ hθ μ) =
      categoricalCramerCumWeight θ i μ := by
  rw [← sum_Iic_categoricalCramerWeights θ hθ (categoricalCramerProj θ hθ μ) i,
    categoricalCramerProj_def, categoricalCramerWeights_categoricalSupportMeasure,
    sum_Iic_categoricalCramerWeights]

private lemma integrable_finset_sum_smul_measure {κ : Type*} (s : Finset κ) (w : κ → ℝ≥0∞)
    (hw : ∀ k ∈ s, w k ≠ ⊤) (μ : κ → Measure ℝ) (f : ℝ → ℝ) (hf : ∀ k ∈ s, Integrable f (μ k)) :
    Integrable f (∑ k ∈ s, w k • μ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact ((hf k (Finset.mem_insert_self _ _)).smul_measure
      (hw k (Finset.mem_insert_self _ _))).add_measure
      (ih (fun x hx ↦ hw x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)))

private lemma integral_finset_sum_smul_measure {κ : Type*} (s : Finset κ) (w : κ → ℝ≥0∞)
    (hw : ∀ k ∈ s, w k ≠ ⊤) (μ : κ → Measure ℝ) (f : ℝ → ℝ) (hf : ∀ k ∈ s, Integrable f (μ k)) :
    ∫ z, f z ∂(∑ k ∈ s, w k • μ k) = ∑ k ∈ s, (w k).toReal * ∫ z, f z ∂(μ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have hsm : Integrable f (w k • μ k) := (hf k (Finset.mem_insert_self _ _)).smul_measure
      (hw k (Finset.mem_insert_self _ _))
    have hsum : Integrable f (∑ j ∈ s, w j • μ j) :=
      integrable_finset_sum_smul_measure s w
        (fun x hx ↦ hw x (Finset.mem_insert_of_mem hx)) μ f
        (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
    rw [Finset.sum_insert hk, Finset.sum_insert hk, integral_add_measure hsm hsum,
      integral_smul_measure, smul_eq_mul,
      ih (fun x hx ↦ hw x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))]

/-- Integral of a bounded measurable function against `distBellmanOp κ π γ η sa` equals the
transition-averaged integral against `bootstrapPushforward r γ (η (s', a'))`. -/
theorem integral_distBellmanOp {S A : Type*} [Fintype S] [MeasurableSpace S]
    [Fintype A] (κ : S → A → Measure (ℝ × S))
    [∀ s a, IsProbabilityMeasure (κ s a)] (π : S → PMF A) (γ : ℝ)
    (η : S × A → Measure ℝ) [∀ sa, IsProbabilityMeasure (η sa)] (sa : S × A)
    {g : ℝ → ℝ} (hg_meas : Measurable g) {C : ℝ} (hg_bdd : ∀ z, |g z| ≤ C) :
    ∫ z, g z ∂(distBellmanOp κ π γ η sa) = ∑ s' : S, ∑ a' : A, (π s' a').toReal *
      ∫ r, (∫ z, g z ∂(bootstrapPushforward r γ (η (s', a'))))
        ∂rewardSubmeasure κ sa.1 sa.2 s' := by
  have hint_prod : ∀ s' : S, ∀ a' : A, Integrable (fun rz : ℝ × ℝ ↦ g (rz.1 + γ * rz.2))
      ((rewardSubmeasure κ sa.1 sa.2 s').prod (η (s', a'))) := fun s' a' ↦
    Integrable.of_bound ((hg_meas.comp (by fun_prop)).aestronglyMeasurable) C
      (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hg_bdd _)
  have hint_map : ∀ s' : S, ∀ a' : A, Integrable g
      (((rewardSubmeasure κ sa.1 sa.2 s').prod (η (s', a'))).map
        fun rz : ℝ × ℝ ↦ rz.1 + γ * rz.2) := fun s' a' ↦
    (integrable_map_measure hg_meas.aestronglyMeasurable (by fun_prop)).mpr (hint_prod s' a')
  have hsum_meas : ∀ s' : S, Integrable g (∑ a' : A, (π s' a') •
      (((rewardSubmeasure κ sa.1 sa.2 s').prod (η (s', a'))).map
        fun rz : ℝ × ℝ ↦ rz.1 + γ * rz.2)) := fun s' ↦
    integrable_finset_sum_smul_measure Finset.univ (fun a' ↦ π s' a')
      (fun a' _ ↦ PMF.apply_ne_top _ _) _ g (fun a' _ ↦ hint_map s' a')
  have hrewrite : distBellmanOp κ π γ η sa = ∑ s' : S, (1 : ℝ≥0∞) • ∑ a' : A, (π s' a') •
      (((rewardSubmeasure κ sa.1 sa.2 s').prod (η (s', a'))).map
        fun rz : ℝ × ℝ ↦ rz.1 + γ * rz.2) := by simp [distBellmanOp_def]
  rw [hrewrite,
    integral_finset_sum_smul_measure Finset.univ (fun _ ↦ 1) (fun _ _ ↦ ENNReal.one_ne_top) _ g
      (fun s' _ ↦ hsum_meas s')]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [ENNReal.toReal_one, one_mul,
    integral_finset_sum_smul_measure Finset.univ (fun a' ↦ π s' a')
      (fun a' _ ↦ PMF.apply_ne_top _ _) _ g (fun a' _ ↦ hint_map s' a')]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  congr 1
  rw [integral_map (by fun_prop) hg_meas.aestronglyMeasurable, integral_prod _ (hint_prod s' a')]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  change (∫ y, g (r + γ * y) ∂η (s', a')) = ∫ z, g z ∂bootstrapPushforward r γ (η (s', a'))
  rw [bootstrapPushforward_def, integral_map (by fun_prop) hg_meas.aestronglyMeasurable]

/-- Transition-expectation representation of `categoricalCramerCumWeight` for `distBellmanOp`,
matching `categoricalCramerCumWeight θ i (ηC sa)` at any fixed point `ηC` of
`projDistBellmanOp`. -/
theorem categoricalCramerCumWeight_distBellmanOp {S A : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [Fintype A] {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ)
    (κ : S → A → Measure (ℝ × S)) [∀ s a, IsProbabilityMeasure (κ s a)] (π : S → PMF A)
    (γ : ℝ) (η : S × A → Measure ℝ) [∀ sa, IsProbabilityMeasure (η sa)]
    (sa : S × A) (i : Fin m) :
    categoricalCramerCumWeight θ i (distBellmanOp κ π γ η sa) =
      ∑ s' : S, ∑ a' : A, (π s' a').toReal *
        ∫ r, categoricalCramerCumWeight θ i (bootstrapPushforward r γ (η (s', a')))
          ∂rewardSubmeasure κ sa.1 sa.2 s' := by
  let _ := isProbabilityMeasure_distBellmanOp κ π γ η sa
  let g : ℝ → ℝ := fun y ↦ (θ i.succ - θ i.castSucc)⁻¹ * max 0 (θ i.succ - max (θ i.castSucc) y)
  have hg_meas : Measurable g := by fun_prop
  have hg_bdd : ∀ z, |g z| ≤ 1 := fun z ↦ by
    have hpos : 0 < θ i.succ - θ i.castSucc := sub_pos.mpr (hθ i.castSucc_lt_succ)
    have hle : max 0 (θ i.succ - max (θ i.castSucc) z) ≤ θ i.succ - θ i.castSucc :=
      max_le hpos.le (sub_le_sub_left (le_max_left _ _) _)
    have hnn : 0 ≤ g z := mul_nonneg (inv_nonneg.mpr hpos.le) (le_max_left _ _)
    rw [abs_of_nonneg hnn, ← inv_mul_cancel₀ hpos.ne']
    exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
  have heq : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      categoricalCramerCumWeight θ i μ = ∫ z, g z ∂μ := fun μ _ ↦ by
    rw [categoricalCramerCumWeight_eq_integral_clamp hθ i μ, ← integral_const_mul]
  rw [heq (distBellmanOp κ π γ η sa), integral_distBellmanOp κ π γ η sa hg_meas hg_bdd]
  refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
  congr 1; refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  exact (heq (bootstrapPushforward r γ (η (s', a')))).symm

end ConditionalExpectationAndCramerInner

end Papers.arxiv_2506_19478

end
