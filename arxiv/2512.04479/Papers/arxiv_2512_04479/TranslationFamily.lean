module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gupta, "Irreversibility condition and
   stability of equilibria in the inverse-deformation approach to fracture", arXiv:2512.04479 (v2),
   https://arxiv.org/abs/2512.04479. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04479.CrackRegularity
public import Papers.arxiv_2512_04479.RescaledVariational
public import Papers.arxiv_2512_04479.SecondOrderTaylor
public import Papers.arxiv_2512_04479.StabilityGluing

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.Wkp.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Support

/-!
# Translation Mode, Fourth-Order Operator `A`, and `T(θ)` Family Construction

Formalization of the translational zero-mode $\xi_G$, second-variation shift identity
`\eqref{svExi}`, fourth-order stability operator $A$ (`fourthOrderStabOp`) and its zero-mode
property $A \xi_G = 0$, and the one-parameter translated family $T(\theta)$ together with its
admissibility, crack-set preservation, injectivity, and energy-invariance properties (Section
4.3, Theorem 4.3 `\label{thfam}`), under standard Lean axioms. The equilibrium, differentiability,
`\eqref{famEL2}` erratum, and non-isolation of broken equilibria are proved downstream in
`TranslationEquilibrium.lean`.

## Main declarations

* `Papers.arxiv_2512_04479.exists_barH2_glue_five_with_shift`.
* `Papers.arxiv_2512_04479.unbrokenTranslationMode`,
  `Papers.arxiv_2512_04479.unbrokenTranslationMode_mem_reducedVariations`,
  `Papers.arxiv_2512_04479.secondVariationBilin_unbrokenTranslationMode_eq_zero`,
  `Papers.arxiv_2512_04479.secondVariation_add_unbrokenTranslationMode`.
* `Papers.arxiv_2512_04479.fourthOrderStabOp`,
  `Papers.arxiv_2512_04479.secondVariationBilin_eq_inner_fourthOrderStabOp`,
  `Papers.arxiv_2512_04479.fourthOrderStabOp_unbrokenTranslationMode_eq_zero`.
* `Papers.arxiv_2512_04479.translationFamily`,
  `Papers.arxiv_2512_04479.invDefVal_translationFamily`,
  `Papers.arxiv_2512_04479.invDefStrain_translationFamily`,
  `Papers.arxiv_2512_04479.invDefCurv_translationFamily_ae`,
  `Papers.arxiv_2512_04479.translationFamily_zero`,
  `Papers.arxiv_2512_04479.translationFamily_mem_admissibleSet`,
  `Papers.arxiv_2512_04479.brokenSet_translationFamily_eq`,
  `Papers.arxiv_2512_04479.crackSet_translationFamily_eq`,
  `Papers.arxiv_2512_04479.translationFamily_injective`,
  `Papers.arxiv_2512_04479.invEnergy_translationFamily_eq`.

## Source correspondence

* `1D_Dissipation.tex` (Section 4.3, lines 684–792):
  `\eqref{svExi}`, Theorem 4.3 family construction and energy invariance, and
  operator $A$ in Theorem 4.4.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_04479

section TranslationFamily

variable {lam : ℝ}

/-! ### 1. Shared Weak-Derivative, Translation & Interval Helpers -/

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) : (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 h, Measure.ae_ne volume b] with x hx hb hI
  rw [uIoc_of_le hab] at hI; exact hx ⟨hI.1, lt_of_le_of_ne hI.2 hb⟩

private lemma hasWeakLineDerivOn_invDefStrain (hlam : 0 < lam) (v : BarH2 lam) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩
      (invDefStrain hlam v) (invDefCurv v) 1 := by
  have h0 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩
      (TauCeti.W1p.value (TauCeti.Wkp.derivW1pL 0 lam 2 v))
      (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 lam 2 v)) 1 := by
    simpa using (TauCeti.W1p.hasWeakFDerivOn
      (TauCeti.Wkp.derivW1pL 0 lam 2 v)).hasWeakLineDerivOn (1 : ℝ)
  exact (h0.congr_ae (by
    rw [TauCeti.Wkp.value_derivW1pL]
    exact gradient_lowerOrder_ae_eq_invDefStrain hlam v)).congr_ae_deriv
    (by rw [funext (invDefCurv_def v)]; exact TauCeti.Wkp.gradient_derivW1pL_ae v)

private lemma hasWeakLineDerivOn_of_c1 {l u : ℝ} {f df : ℝ → ℝ}
    (hf : ContinuousOn f (Icc l u)) (hdf : ContinuousOn df (Icc l u))
    (hd : ∀ y ∈ Ioo l u, HasDerivAt f (df y) y) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo l u, isOpen_Ioo⟩ f df 1 :=
  TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    ((hf.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
    ((hdf.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo) fun y hy ↦ by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hd y hy).hasFDerivAt.hasLineDerivAt (1 : ℝ)

private lemma intervalIntegral_add_split {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) :
    ∫ y in a..b, f y = (∫ y in a..c, f y) + ∫ y in c..b, f y :=
  (intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le (hac.trans hcb) ▸ ⟨hac, hcb⟩)))
    (hf.mono_set (uIcc_subset_uIcc (uIcc_of_le (hac.trans hcb) ▸ ⟨hac, hcb⟩)
      right_mem_uIcc))).symm

private lemma intervalIntegral_split5 (x₁ x₂ x₃ x₄ : ℝ) (h0 : 0 ≤ x₁) (h1 : x₁ ≤ x₂)
    (h2 : x₂ ≤ x₃) (h3 : x₃ ≤ x₄) (h4 : x₄ ≤ lam) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 lam) :
    ∫ y in (0 : ℝ)..lam, f y = (∫ y in (0 : ℝ)..x₁, f y) + (∫ y in x₁..x₂, f y) +
      (∫ y in x₂..x₃, f y) + (∫ y in x₃..x₄, f y) + ∫ y in x₄..lam, f y := by
  have hl : (0 : ℝ) ≤ lam := by linarith
  have s : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ lam → IntervalIntegrable f volume u v := fun hu huv hv ↦
    hf.mono_set (uIcc_subset_uIcc (uIcc_of_le hl ▸ ⟨hu, huv.trans hv⟩)
      (uIcc_of_le hl ▸ ⟨hu.trans huv, hv⟩))
  have h51 := intervalIntegral_add_split h0 (by linarith) hf
  have h52 := intervalIntegral_add_split h1 (by linarith) (s h0 (by linarith) le_rfl)
  have h53 := intervalIntegral_add_split h2 (by linarith) (s (h0.trans h1) (by linarith) le_rfl)
  have h54 := intervalIntegral_add_split h3 h4 (s (by linarith) (h3.trans h4) le_rfl)
  linarith

private lemma ibp_barH2_interval (hlam : 0 < lam) (v : BarH2 lam) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ lam) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    (∫ y in a..b, deriv φ y * invDefStrain hlam v y) + (∫ y in a..b, φ y * invDefCurv v y) =
      φ b * invDefStrain hlam v b - φ a * invDefStrain hlam v a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hsub : Ioo a b ⊆ Ioo 0 lam := fun y hy ↦ ⟨ha.trans_lt hy.1, hy.2.trans_le hb⟩
  have hibp := ((hasWeakLineDerivOn_invDefStrain hlam v).mono
    (show (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo 0 lam, isOpen_Ioo⟩ from
      hsub)).integral_deriv_smul_eq_sub
    (((memLp_invDefCurv v).integrable one_le_two).mono_measure (Measure.restrict_mono hsub le_rfl))
    (continuous_invDefStrain hlam v).continuousOn EventuallyEq.rfl hlt.le hφ
  simp only [smul_eq_mul] at hibp; linarith

private lemma ibp_c1_interval {a b : ℝ} (hab : a ≤ b) {φ u₁ u₂ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hu₁ : ContinuousOn u₁ (Icc a b)) (hu₂ : ContinuousOn u₂ (Icc a b))
    (hd : ∀ y ∈ Ioo a b, HasDerivAt u₁ (u₂ y) y) :
    (∫ y in a..b, deriv φ y * u₁ y) + (∫ y in a..b, φ y * u₂ y) = φ b * u₁ b - φ a * u₁ a := by
  have hi1 : IntervalIntegrable (fun y ↦ deriv φ y * u₁ y) volume a b :=
    ((hφ.continuous_deriv le_rfl).continuousOn.mul hu₁).intervalIntegrable_of_Icc hab
  have hi2 : IntervalIntegrable (fun y ↦ φ y * u₂ y) volume a b :=
    (hφ.continuous.continuousOn.mul hu₂).intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hφ.continuous.continuousOn.mul hu₁)
    (fun y hy ↦ (hφ.differentiable one_ne_zero y).hasDerivAt.mul (hd y hy)) (hi1.add hi2)
  simp only [Pi.mul_apply] at hftc; linarith [hftc, intervalIntegral.integral_add hi1 hi2]

private lemma contDiff_one_extend_of_contDiffOn {f : ℝ → ℝ} {r s : ℝ} (hrs : r < s)
    (hf : ContDiffOn ℝ 1 f (Icc r s)) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ (∀ y ∈ Icc r s, F y = f y) ∧
      (∀ y ∈ Icc r s, deriv F y = derivWithin f (Icc r s) y) := by
  let df := derivWithin f (Icc r s)
  have hdf_cont : ContinuousOn df (Icc r s) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hrs) le_rfl
  let df_ext : ℝ → ℝ := fun y ↦ df (projIcc r s hrs.le y)
  have hdf_ext : Continuous df_ext :=
    hdf_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun _ ↦ Subtype.coe_prop _
  let F : ℝ → ℝ := fun y ↦ f r + ∫ t in r..y, df_ext t
  have hF_d : ∀ y, HasDerivAt F (df_ext y) y := fun y ↦ by
    simpa [F] using (intervalIntegral.integral_hasDerivAt_right (hdf_ext.intervalIntegrable r y)
      (hdf_ext.stronglyMeasurableAtFilter volume (𝓝 y)) hdf_ext.continuousAt).const_add (f r)
  refine ⟨F, contDiff_one_iff_deriv.2 ⟨fun y ↦ (hF_d y).differentiableAt,
    (funext fun y ↦ (hF_d y).deriv) ▸ hdf_ext⟩, fun y hy ↦ ?_, fun y hy ↦ by
      rw [(hF_d y).deriv]; dsimp [df_ext]; rw [projIcc_of_mem hrs.le hy]⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1
    (hf.continuousOn.mono (Icc_subset_Icc_right hy.2)) (fun t ht ↦ by
      have hda := ((hf t ⟨ht.1.le, ht.2.le.trans hy.2⟩).contDiffAt
        (Icc_mem_nhds ht.1 (ht.2.trans_le hy.2))).differentiableAt one_ne_zero |>.hasDerivAt
      rwa [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (ht.2.trans_le hy.2))] at hda)
    ((hdf_cont.mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc hy.1)
  have hc : ∫ t in r..y, df_ext t = ∫ t in r..y, df t :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hy.1] at ht; dsimp [df_ext]
      rw [projIcc_of_mem hrs.le ⟨ht.1, ht.2.trans hy.2⟩]
  dsimp [F]; linarith

private lemma hasDerivAt_ite_le_at {f₁ f₂ : ℝ → ℝ} {df₁ df₂ c : ℝ}
    (hf₁ : HasDerivAt f₁ df₁ c) (hf₂ : HasDerivAt f₂ df₂ c)
    (hval : f₁ c = f₂ c) (hder : df₁ = df₂) :
    HasDerivAt (fun t ↦ if t ≤ c then f₁ t else f₂ t) df₁ c := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  refine ⟨(hf₁.tendsto_slope.mono_left
    (nhdsWithin_mono c (s := Iio c) fun t ht ↦ by simp [ht.ne])).congr' ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t < c); simp [slope_def_field, ht.le]
  · rw [hder]
    refine (hf₂.tendsto_slope.mono_left
      (nhdsWithin_mono c (s := Ioi c) fun t ht ↦ by simp [ht.ne'])).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : c < t)
    simp [slope_def_field, not_le.2 ht, hval]

private lemma hasDerivAt_ite_le {f₁ f₂ df₁ df₂ : ℝ → ℝ} (c : ℝ)
    (hf₁ : ∀ x, HasDerivAt f₁ (df₁ x) x) (hf₂ : ∀ x, HasDerivAt f₂ (df₂ x) x)
    (hval : f₁ c = f₂ c) (hder : df₁ c = df₂ c) (x : ℝ) :
    HasDerivAt (fun t ↦ if t ≤ c then f₁ t else f₂ t) (if x ≤ c then df₁ x else df₂ x) x := by
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    exact (hf₁ x).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt)
      fun t (ht : t < c) ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht.le h)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    exact hasDerivAt_ite_le_at (hf₁ x) (hf₂ x) hval hder
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 hgt)]
    exact (hf₂ x).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt)
      fun t (ht : c < t) ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 ht))

private lemma measurePreserving_sub_right_Ioo (a b c : ℝ) :
    MeasurePreserving (fun y : ℝ ↦ y - c) (volume.restrict (Ioo a b))
      (volume.restrict (Ioo (a - c) (b - c))) :=
  have hm : Measurable (fun y : ℝ ↦ y - c) := measurable_id.sub_const c
  ⟨hm, Measure.ext fun S hS ↦ by
    have hpre : (fun y : ℝ ↦ y - c) ⁻¹' S ∩ Ioo a b =
        (fun y : ℝ ↦ y - c) ⁻¹' (S ∩ Ioo (a - c) (b - c)) := by
      ext y; simp only [mem_inter_iff, mem_preimage, mem_Ioo]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
    rw [Measure.map_apply hm hS, Measure.restrict_apply hS, Measure.restrict_apply (hm hS), hpre,
      ← Measure.map_apply hm (hS.inter measurableSet_Ioo),
      (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ) c).map_eq]⟩

private lemma memLp_shift_sub (v : BarH2 lam) {a b c : ℝ} (ha : 0 ≤ a - c) (hb : b - c ≤ lam) :
    MemLp (fun y ↦ invDefCurv v (y - c)) 2 (volume.restrict (Ioo a b)) :=
  ((memLp_invDefCurv v).mono_measure (Measure.restrict_mono (s := Ioo (a - c) (b - c))
    (s' := Ioo 0 lam) (fun _ hy ↦ ⟨ha.trans_lt hy.1, hy.2.trans_le hb⟩)
    le_rfl)).comp_measurePreserving (measurePreserving_sub_right_Ioo a b c)

private lemma hasWeakLineDerivOn_shift_sub (hlam : 0 < lam) (v : BarH2 lam) {a b c : ℝ}
    (ha : 0 ≤ a - c) (hb : b - c ≤ lam) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun y ↦ invDefStrain hlam v (y - c)) (fun y ↦ invDefCurv v (y - c)) 1 := by
  have hcont : Continuous fun y ↦ invDefStrain hlam v (y - c) :=
    (continuous_invDefStrain hlam v).comp (continuous_sub_right c)
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    hcont.continuousOn.locallyIntegrableOn measurableSet_Ioo,
    IntegrableOn.locallyIntegrableOn ((memLp_shift_sub v ha hb).integrable one_le_two), fun φ ↦ ?_⟩
  have hpre : (fun z : ℝ ↦ z + c) ⁻¹' Ioo a b ⊆ Ioo 0 lam := fun z (hz : z + c ∈ Ioo a b) ↦
    ⟨by linarith [ha, hz.1], by linarith [hb, hz.2]⟩
  have hts : tsupport (fun z : ℝ ↦ (φ : ℝ → ℝ) (z + c)) ⊆ Ioo 0 lam := by
    refine Subset.trans (((isClosed_tsupport (f := (φ : ℝ → ℝ))).preimage
      (continuous_id.add_const c)).closure_subset_iff.2 fun z hz ↦ ?_)
      fun z (hz : z + c ∈ tsupport (φ : ℝ → ℝ)) ↦ hpre (φ.tsupport_subset hz)
    exact subset_tsupport (φ : ℝ → ℝ) hz
  let φ_c : TestFunction ⟨Ioo 0 lam, isOpen_Ioo⟩ ℝ ⊤ :=
    { toFun := fun z ↦ (φ : ℝ → ℝ) (z + c)
      contDiff' := φ.contDiff.comp (contDiff_id.add contDiff_const)
      hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        ((subset_tsupport _).trans (hts.trans Ioo_subset_Icc_self)), tsupport_subset' := hts }
  have hw := (TauCeti.hasWeakLineDerivOn_iff_testFunction.1
    (hasWeakLineDerivOn_invDefStrain hlam v)).2.2.2 φ_c
  have hmp : ∀ g : ℝ → ℝ, ∫ x, g (x + c) = ∫ y, g y := fun g ↦
    (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) c).integral_comp
      (Homeomorph.addRight c).measurableEmbedding g
  have hld : ∀ z, lineDeriv ℝ (φ_c : ℝ → ℝ) z 1 = lineDeriv ℝ (φ : ℝ → ℝ) (z + c) 1 := fun z ↦ by
    have hc1 : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have hc1' : ContDiff ℝ 1 (φ_c : ℝ → ℝ) := φ_c.contDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    rw [(hc1'.differentiable one_ne_zero z).lineDeriv_eq_fderiv,
      (hc1.differentiable one_ne_zero (z + c)).lineDeriv_eq_fderiv]
    change deriv (φ_c : ℝ → ℝ) z = deriv (φ : ℝ → ℝ) (z + c)
    exact (((hc1.differentiable one_ne_zero (z + c)).hasDerivAt.comp z
      ((hasDerivAt_id' z).add_const c)).congr_deriv (mul_one _)).deriv
  have h1 := hmp fun y ↦ lineDeriv ℝ (φ : ℝ → ℝ) y 1 • invDefStrain hlam v (y - c)
  have h2 := hmp fun y ↦ (φ : ℝ → ℝ) y • invDefCurv v (y - c)
  simp only [add_sub_cancel_right] at h1 h2; rw [← h1, ← h2]
  have hφc : ∀ z, (φ_c : ℝ → ℝ) z = (φ : ℝ → ℝ) (z + c) := fun _ ↦ rfl
  simpa only [hld, hφc] using hw

/-- Glues `g ∈ BarH2 lam` outside `[x₁, x₄]` with `g(· - c)` on `[x₂, x₃]` and two `C¹` weak-`H²`
transition pieces `(v₂, p₂, dp₂)` on `[x₁, x₂]` and `(v₄, p₄, dp₄)` on `[x₃, x₄]` satisfying value
and strain continuity at the four interior nodes `x₁ < x₂ < x₃ < x₄`. -/
theorem exists_barH2_glue_five_with_shift (hlam : 0 < lam) (g : BarH2 lam)
    {x₁ x₂ x₃ x₄ c : ℝ} (hx0 : 0 ≤ x₁) (hx1 : x₁ < x₂) (hx2 : x₂ < x₃) (hx3 : x₃ < x₄)
    (hx4 : x₄ ≤ lam) (hc_lo : 0 ≤ x₂ - c) (hc_hi : x₃ - c ≤ lam)
    {v₂ p₂ dp₂ v₄ p₄ dp₄ : ℝ → ℝ}
    (hv₂ : ContinuousOn v₂ (Icc x₁ x₂)) (hp₂ : ContinuousOn p₂ (Icc x₁ x₂))
    (hdp₂ : ContinuousOn dp₂ (Icc x₁ x₂)) (hd_v₂ : ∀ y ∈ Ioo x₁ x₂, HasDerivAt v₂ (p₂ y) y)
    (hd_p₂ : ∀ y ∈ Ioo x₁ x₂, HasDerivAt p₂ (dp₂ y) y)
    (hv₄ : ContinuousOn v₄ (Icc x₃ x₄)) (hp₄ : ContinuousOn p₄ (Icc x₃ x₄))
    (hdp₄ : ContinuousOn dp₄ (Icc x₃ x₄)) (hd_v₄ : ∀ y ∈ Ioo x₃ x₄, HasDerivAt v₄ (p₄ y) y)
    (hd_p₄ : ∀ y ∈ Ioo x₃ x₄, HasDerivAt p₄ (dp₄ y) y)
    (hval2 : v₂ x₁ = invDefVal hlam g x₁ ∧ v₂ x₂ = invDefVal hlam g (x₂ - c))
    (hval4 : v₄ x₃ = invDefVal hlam g (x₃ - c) ∧ v₄ x₄ = invDefVal hlam g x₄)
    (hstr2 : p₂ x₁ = invDefStrain hlam g x₁ ∧ p₂ x₂ = invDefStrain hlam g (x₂ - c))
    (hstr4 : p₄ x₃ = invDefStrain hlam g (x₃ - c) ∧ p₄ x₄ = invDefStrain hlam g x₄) :
    ∃ v : BarH2 lam,
      (∀ y ∈ Icc 0 lam, invDefVal hlam v y =
        if y ≤ x₁ then invDefVal hlam g y else if y ≤ x₂ then v₂ y
        else if y ≤ x₃ then invDefVal hlam g (y - c) else if y ≤ x₄ then v₄ y
        else invDefVal hlam g y) ∧
      (∀ y ∈ Icc 0 lam, invDefStrain hlam v y =
        if y ≤ x₁ then invDefStrain hlam g y else if y ≤ x₂ then p₂ y
        else if y ≤ x₃ then invDefStrain hlam g (y - c) else if y ≤ x₄ then p₄ y
        else invDefStrain hlam g y) ∧
      invDefCurv v =ᵐ[volume.restrict (Ioo 0 lam)]
        fun y ↦ if y ≤ x₁ then invDefCurv g y else if y ≤ x₂ then dp₂ y
          else if y ≤ x₃ then invDefCurv g (y - c) else if y ≤ x₄ then dp₄ y
          else invDefCurv g y := by
  let a : Fin 3 → ℝ := ![x₁, x₂, x₃]; let b : Fin 3 → ℝ := ![x₂, x₃, x₄]
  let w₀ : Fin 3 → ℝ → ℝ := ![fun y ↦ v₂ y - invDefVal hlam g y,
    fun y ↦ invDefVal hlam g (y - c) - invDefVal hlam g y, fun y ↦ v₄ y - invDefVal hlam g y]
  let w₁ : Fin 3 → ℝ → ℝ := ![fun y ↦ p₂ y - invDefStrain hlam g y,
    fun y ↦ invDefStrain hlam g (y - c) - invDefStrain hlam g y,
    fun y ↦ p₄ y - invDefStrain hlam g y]
  let w₂ : Fin 3 → ℝ → ℝ := ![fun y ↦ dp₂ y - invDefCurv g y,
    fun y ↦ invDefCurv g (y - c) - invDefCurv g y, fun y ↦ dp₄ y - invDefCurv g y]
  have hsub : ∀ i : Fin 3, Ioo (a i) (b i) ⊆ Ioo 0 lam := fun i y hy ↦ by
    fin_cases i <;> dsimp [a, b] at hy ⊢ <;> exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hcurv_loc : ∀ i : Fin 3, MemLp (invDefCurv g) 2 (volume.restrict (Ioo (a i) (b i))) :=
    fun i ↦ (memLp_invDefCurv g).mono_measure (Measure.restrict_mono (hsub i) le_rfl)
  have hweak_g : ∀ i : Fin 3, TauCeti.HasWeakLineDerivOn volume ⟨Ioo (a i) (b i), isOpen_Ioo⟩
      (invDefStrain hlam g) (invDefCurv g) 1 := fun i ↦
    (hasWeakLineDerivOn_invDefStrain hlam g).mono
      (show (⟨Ioo (a i) (b i), isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo 0 lam, isOpen_Ioo⟩ from hsub i)
  obtain ⟨w, hw_in, hw_out, hw_curv⟩ := exists_barH2_piecewise_glue hlam a b
    (fun i ↦ by fin_cases i <;> assumption) hsub
    (fun i j hij ↦ Set.disjoint_left.2 fun y h1 h2 ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [a, b] at h1 h2 <;>
        first | exact hij rfl | linarith [h1.1, h1.2, h2.1, h2.2]) w₀ w₁ w₂
    (fun i ↦ by
      fin_cases i
      · exact hv₂.sub (continuous_invDefVal hlam g).continuousOn
      · exact ((continuous_invDefVal hlam g).comp (continuous_sub_right c)).continuousOn.sub
          (continuous_invDefVal hlam g).continuousOn
      · exact hv₄.sub (continuous_invDefVal hlam g).continuousOn)
    (fun i ↦ by
      fin_cases i
      · exact hp₂.sub (continuous_invDefStrain hlam g).continuousOn
      · exact ((continuous_invDefStrain hlam g).comp (continuous_sub_right c)).continuousOn.sub
          (continuous_invDefStrain hlam g).continuousOn
      · exact hp₄.sub (continuous_invDefStrain hlam g).continuousOn)
    (fun i y hy ↦ by
      fin_cases i
      · exact (hd_v₂ y hy).sub (hasDerivAt_invDefVal hlam g (hsub 0 hy))
      · change y ∈ Ioo x₂ x₃ at hy
        exact (((hasDerivAt_invDefVal hlam g ⟨by linarith [hy.1], by linarith [hy.2]⟩).comp y
          ((hasDerivAt_id' y).sub_const c)).congr_deriv (mul_one _)).sub
          (hasDerivAt_invDefVal hlam g (hsub 1 hy))
      · exact (hd_v₄ y hy).sub (hasDerivAt_invDefVal hlam g (hsub 2 hy)))
    (fun i ↦ by
      fin_cases i
      · exact (hdp₂.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
          Ioo_subset_Icc_self 2).sub (hcurv_loc 0)
      · exact (memLp_shift_sub g hc_lo hc_hi).sub (hcurv_loc 1)
      · exact (hdp₄.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
          Ioo_subset_Icc_self 2).sub (hcurv_loc 2))
    (fun i ↦ by
      fin_cases i
      · exact (hasWeakLineDerivOn_of_c1 hp₂ hdp₂ hd_p₂).sub (hweak_g 0)
      · exact (hasWeakLineDerivOn_shift_sub hlam g hc_lo hc_hi).sub (hweak_g 1)
      · exact (hasWeakLineDerivOn_of_c1 hp₄ hdp₄ hd_p₄).sub (hweak_g 2))
    (fun θ _ _ ↦ by
      simp only [Fin.sum_univ_three, a, b, w₀]; dsimp
      rw [hval2.1, hval2.2, hval4.1, hval4.2]; ring)
    (fun θ _ _ ↦ by
      simp only [Fin.sum_univ_three, a, b, w₁]; dsimp
      rw [hstr2.1, hstr2.2, hstr4.1, hstr4.2]; ring)
  have h5 : ∀ (F : BarH2 lam → ℝ → ℝ) (q₂ q₄ : ℝ → ℝ) (k : Fin 3 → ℝ → ℝ),
      (∀ y, F (g + w) y = F g y + F w y) →
      (∀ i : Fin 3, ∀ y ∈ Icc (a i) (b i), F w y = k i y) →
      (∀ y ∈ Icc 0 lam, (∀ i : Fin 3, y ∉ Icc (a i) (b i)) → F w y = 0) →
      k 0 x₁ = 0 → (∀ y, k 0 y = q₂ y - F g y) →
      (∀ y, k 1 y = F g (y - c) - F g y) → (∀ y, k 2 y = q₄ y - F g y) →
      ∀ y ∈ Icc 0 lam, F (g + w) y = if y ≤ x₁ then F g y else if y ≤ x₂ then q₂ y
        else if y ≤ x₃ then F g (y - c) else if y ≤ x₄ then q₄ y else F g y := by
    intro F q₂ q₄ k hadd hin hout hk0 h0 h1 h2 y hy; rw [hadd]; split_ifs with h₁ h₂ h₃ h₄
    · rcases h₁.eq_or_lt with rfl | hlt
      · rw [hin 0 y (left_mem_Icc.2 hx1.le), hk0, add_zero]
      · rw [hout y hy fun i ⟨hl, _⟩ ↦ by fin_cases i <;> dsimp [a] at hl <;> linarith, add_zero]
    · rw [hin 0 y ⟨by dsimp [a]; linarith, h₂⟩, h0]; ring
    · rw [hin 1 y ⟨by dsimp [a]; linarith, h₃⟩, h1]; ring
    · rw [hin 2 y ⟨by dsimp [a]; linarith, h₄⟩, h2]; ring
    · rw [hout y hy fun i ⟨_, hr⟩ ↦ by fin_cases i <;> dsimp [b] at hr <;> linarith, add_zero]
  refine ⟨g + w,
    h5 (invDefVal hlam) v₂ v₄ w₀ (invDefVal_add hlam g w) (fun i y hy ↦ (hw_in i y hy).1)
      (fun y hy hn ↦ (hw_out y hy hn).1) (by dsimp [w₀]; rw [hval2.1, sub_self])
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl),
    h5 (invDefStrain hlam) p₂ p₄ w₁ (invDefStrain_add hlam g w) (fun i y hy ↦ (hw_in i y hy).2)
      (fun y hy hn ↦ (hw_out y hy hn).2) (by dsimp [w₁]; rw [hstr2.1, sub_self])
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl), ?_⟩
  filter_upwards [invDefCurv_add_ae g w, hw_curv, ae_restrict_of_ae (Measure.ae_ne volume x₁),
    ae_restrict_of_ae (Measure.ae_ne volume x₂), ae_restrict_of_ae (Measure.ae_ne volume x₃),
    ae_restrict_of_ae (Measure.ae_ne volume x₄)] with y hadd hwc hn1 hn2 hn3 hn4
  have hno : ∀ i : Fin 3, y ∉ Ioo (a i) (b i) →
      (if y ∈ Ioo (a i) (b i) then w₂ i y else 0) = 0 :=
    fun _ hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn
  have hyes : ∀ i : Fin 3, y ∈ Ioo (a i) (b i) →
      (if y ∈ Ioo (a i) (b i) then w₂ i y else 0) = w₂ i y :=
    fun _ hy ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hy hn
  split_ifs with h₁ h₂ h₃ h₄ <;> rw [hadd, hwc, Fin.sum_univ_three]
  · rw [hno 0 (fun h ↦ by dsimp [a] at h; linarith [h.1]),
      hno 1 (fun h ↦ by dsimp [a] at h; linarith [h.1]),
      hno 2 (fun h ↦ by dsimp [a] at h; linarith [h.1])]; ring
  · rw [hyes 0 ⟨lt_of_not_ge h₁, lt_of_le_of_ne h₂ hn2⟩,
      hno 1 (fun h ↦ by dsimp [a] at h; linarith [h.1]),
      hno 2 (fun h ↦ by dsimp [a] at h; linarith [h.1])]; dsimp [w₂]; ring
  · rw [hno 0 (fun h ↦ by dsimp [b] at h; linarith [h.2]),
      hyes 1 ⟨lt_of_not_ge h₂, lt_of_le_of_ne h₃ hn3⟩,
      hno 2 (fun h ↦ by dsimp [a] at h; linarith [h.1])]; dsimp [w₂]; ring
  · rw [hno 0 (fun h ↦ by dsimp [b] at h; linarith [h.2]),
      hno 1 (fun h ↦ by dsimp [b] at h; linarith [h.2]),
      hyes 2 ⟨lt_of_not_ge h₃, lt_of_le_of_ne h₄ hn4⟩]; dsimp [w₂]; ring
  · rw [hno 0 (fun h ↦ by dsimp [b] at h; linarith [h.2]),
      hno 1 (fun h ↦ by dsimp [b] at h; linarith [h.2]),
      hno 2 (fun h ↦ by dsimp [b] at h; linarith [h.2])]; ring

/-! ### 2. Unbroken Translation Mode `ξ_G` and Second-Variation Identity `\eqref{svExi}` -/

private lemma exists_unbrokenTranslationMode {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) {r s : ℝ} (hrs : r < s)
    (hG : Ioo r s ⊆ goodSet hlam h) (hr : r ∈ crackFaces hlam h)
    (hs : s ∈ crackFaces hlam h) :
    ∃ ξ : BarH2 lam,
      (∀ y ∈ Icc r s, invDefVal hlam ξ y = invDefStrain hlam h y ∧
        invDefStrain hlam ξ y = iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam) y) ∧
      (∀ y ∈ Icc 0 lam, y ∉ Ioo r s → invDefVal hlam ξ y = 0) ∧
      (∀ y ∈ Icc 0 lam, y ∉ Icc r s → invDefStrain hlam ξ y = 0) ∧
      invDefCurv ξ =ᵐ[volume.restrict (Ioo 0 lam)]
        fun y ↦ if y ∈ Ioo r s then iteratedDeriv 3 (invDefVal hlam h) y else 0 := by
  obtain ⟨μ, hm⟩ := (isEquilibrium_iff_exists_measureEquilibrium ε hWs hlam h).1 heq
  have hrB := crackFaces_subset_brokenSet hlam h hr
  have hsB := crackFaces_subset_brokenSet hlam h hs
  obtain ⟨hrIcc, hvr0⟩ := (mem_brokenSet_iff hlam h r).1 hrB
  obtain ⟨hsIcc, hvs0⟩ := (mem_brokenSet_iff hlam h s).1 hsB
  have hsub : Ioo r s ⊆ Ioo 0 lam := fun y hy ↦ ⟨hrIcc.1.trans_lt hy.1, hy.2.trans_le hsIcc.2⟩
  let v := invDefStrain hlam h; let v' := iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam)
  let F₃ : ℝ → ℝ := fun y ↦
    (ε ^ 2)⁻¹ * (invStress W_star (invDefStrain hlam h y) - duBoisReymondConst W_star hlam h μ)
  have hc2 := contDiffOn_two_Icc_of_isMeasureEquilibrium hε hWs hlam hm
  have hc4 := contDiffOn_four_goodSet_of_isMeasureEquilibrium hε hWs hlam hm hG isOpen_Ioo
    isPreconnected_Ioo
  have hv'_cont : ContinuousOn v' (Icc 0 lam) :=
    ((hc2.derivWithin (uniqueDiffOn_Icc hlam) (m := 1) le_rfl).continuousOn_derivWithin
      (uniqueDiffOn_Icc hlam) le_rfl).congr fun _ _ ↦ by
        dsimp [v']; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hF3_cont : Continuous F₃ := continuous_const.mul
    (((continuous_invStress hWs).comp (continuous_invDefStrain hlam h)).sub continuous_const)
  have hF3_eq : ∀ y ∈ Ioo r s, F₃ y = iteratedDeriv 3 (invDefVal hlam h) y := fun y hy ↦ by
    dsimp [F₃]
    rw [← iteratedDeriv_three_eq_on_goodSet hε hWs hlam hm hG isOpen_Ioo isPreconnected_Ioo hy,
      inv_mul_cancel_left₀ (sq_pos_of_pos hε).ne']
  have hv_deriv : ∀ y ∈ Ioo r s, HasDerivAt v (v' y) y := fun y hy ↦ by
    have hd := (((hc4.deriv_of_isOpen isOpen_Ioo (m := 3) (by norm_num)).contDiffAt
      (Ioo_mem_nhds hy.1 hy.2)).differentiableAt (by norm_num)).hasDerivAt
    rw [← iteratedDeriv_one (f := invDefVal hlam h), ← iteratedDeriv_succ,
      iteratedDeriv_two_eq_iteratedDerivWithin_Icc hlam h (hsub hy)] at hd
    exact hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (Ioo_mem_nhds (hsub hy).1 (hsub hy).2) fun t ht ↦ by
        rw [iteratedDeriv_one, (hasDerivAt_invDefVal hlam h ht).deriv]).symm
  have hv'_deriv : ∀ y ∈ Ioo r s, HasDerivAt v' (F₃ y) y := fun y hy ↦ by
    have hd2 := (((hc4.deriv_of_isOpen isOpen_Ioo (m := 3) le_rfl).deriv_of_isOpen isOpen_Ioo
      (m := 2) le_rfl |>.contDiffAt (Ioo_mem_nhds hy.1 hy.2)).differentiableAt
        (by norm_num)).hasDerivAt
    rw [← iteratedDeriv_one (f := invDefVal hlam h), ← iteratedDeriv_succ,
      ← iteratedDeriv_succ, ← hF3_eq y hy] at hd2
    exact hd2.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (Ioo_mem_nhds (hsub hy).1 (hsub hy).2) fun t ht ↦
        iteratedDeriv_two_eq_iteratedDerivWithin_Icc hlam h ht).symm
  obtain ⟨ξ, hIcc, hout, hcurv⟩ := exists_barH2_piecewise_glue hlam (m := 1) (fun _ ↦ r)
    (fun _ ↦ s) (fun _ ↦ hrs) (fun _ ↦ hsub) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    (fun _ ↦ v) (fun _ ↦ v') (fun _ ↦ F₃) (fun _ ↦ (continuous_invDefStrain hlam h).continuousOn)
    (fun _ ↦ hv'_cont.mono (Icc_subset_Icc hrIcc.1 hsIcc.2)) (fun _ ↦ hv_deriv)
    (fun _ ↦ hF3_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2)
    (fun _ ↦ hasWeakLineDerivOn_of_c1 (hv'_cont.mono (Icc_subset_Icc hrIcc.1 hsIcc.2))
      hF3_cont.continuousOn hv'_deriv) (fun _ _ _ ↦ by simp [v, hvr0, hvs0])
    (fun _ _ _ ↦ by simp [iteratedDerivWithin_two_eq_zero_of_mem_brokenSet hε hWs hlam heq hrB,
      iteratedDerivWithin_two_eq_zero_of_mem_brokenSet hε hWs hlam heq hsB, v'])
  refine ⟨ξ, hIcc 0, fun y hy hy_not ↦ ?_, fun y hy hy_not ↦ (hout y hy fun _ ↦ hy_not).2, ?_⟩
  · by_cases hy_rs : y ∈ Icc r s
    · rcases eq_or_lt_of_le hy_rs.1 with rfl | hgt
      · exact (hIcc 0 r hy_rs).1.trans hvr0
      · rw [eq_or_lt_of_le hy_rs.2 |>.resolve_right fun hlt ↦ hy_not ⟨hgt, hlt⟩]
        exact (hIcc 0 s (right_mem_Icc.2 hrs.le)).1.trans hvs0
    · exact (hout y hy fun _ ↦ hy_rs).1
  · refine hcurv.trans (ae_restrict_of_ae (Eventually.of_forall fun y ↦ ?_))
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    split_ifs with hy <;> [exact hF3_eq y hy; rfl]

/-- **Translational zero mode `ξ_G`** on an unbroken interval `(r, s) ⊆ goodSet hlam h` bounded
by crack faces `r, s ∈ crackFaces hlam h`: `ξ_G(y) = h'(y)` on `[r, s]` and `ξ_G(y) = 0` outside
`(r, s)`. -/
def unbrokenTranslationMode {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star)
    (hlam : 0 < lam) {h : BarH2 lam} (heq : IsEquilibrium ε W_star hlam h) {r s : ℝ}
    (hrs : r < s) (hG : Ioo r s ⊆ goodSet hlam h) (hr : r ∈ crackFaces hlam h)
    (hs : s ∈ crackFaces hlam h) : BarH2 lam :=
  (exists_unbrokenTranslationMode hε hWs hlam heq hrs hG hr hs).choose

theorem unbrokenTranslationMode_eq_on_Icc {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) {r s : ℝ} (hrs : r < s)
    (hG : Ioo r s ⊆ goodSet hlam h) (hr : r ∈ crackFaces hlam h) (hs : s ∈ crackFaces hlam h)
    {y : ℝ} (hy : y ∈ Icc r s) :
    invDefVal hlam (unbrokenTranslationMode hε hWs hlam heq hrs hG hr hs) y =
        invDefStrain hlam h y ∧
      invDefStrain hlam (unbrokenTranslationMode hε hWs hlam heq hrs hG hr hs) y =
        iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam) y :=
  (exists_unbrokenTranslationMode hε hWs hlam heq hrs hG hr hs).choose_spec.1 y hy

theorem unbrokenTranslationMode_eq_zero_outside {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) {r s : ℝ} (hrs : r < s)
    (hG : Ioo r s ⊆ goodSet hlam h) (hr : r ∈ crackFaces hlam h) (hs : s ∈ crackFaces hlam h) :
    (∀ y ∈ Icc 0 lam, y ∉ Ioo r s →
      invDefVal hlam (unbrokenTranslationMode hε hWs hlam heq hrs hG hr hs) y = 0) ∧
    (∀ y ∈ Icc 0 lam, y ∉ Icc r s →
      invDefStrain hlam (unbrokenTranslationMode hε hWs hlam heq hrs hG hr hs) y = 0) :=
  ⟨(exists_unbrokenTranslationMode hε hWs hlam heq hrs hG hr hs).choose_spec.2.1,
   (exists_unbrokenTranslationMode hε hWs hlam heq hrs hG hr hs).choose_spec.2.2.1⟩

theorem invDefCurv_unbrokenTranslationMode_ae {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) {r s : ℝ} (hrs : r < s)
    (hG : Ioo r s ⊆ goodSet hlam h) (hr : r ∈ crackFaces hlam h) (hs : s ∈ crackFaces hlam h) :
    invDefCurv (unbrokenTranslationMode hε hWs hlam heq hrs hG hr hs) =ᵐ[
        volume.restrict (Ioo 0 lam)]
      fun y ↦ if y ∈ Ioo r s then iteratedDeriv 3 (invDefVal hlam h) y else 0 :=
  (exists_unbrokenTranslationMode hε hWs hlam heq hrs hG hr hs).choose_spec.2.2.2

theorem invDefStrain_unbrokenTranslationMode_eq_zero_of_notMem_Ioo {ε : ℝ} (hε : 0 < ε)
    {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) {r s : ℝ} (hrs : r < s)
    (hG : Ioo r s ⊆ goodSet hlam h) (hr : r ∈ crackFaces hlam h) (hs : s ∈ crackFaces hlam h)
    {y : ℝ} (hy : y ∈ Icc 0 lam) (hy_not : y ∉ Ioo r s) :
    invDefStrain hlam (unbrokenTranslationMode hε hWs hlam heq hrs hG hr hs) y = 0 := by
  by_cases hy_rs : y ∈ Icc r s
  · rw [(unbrokenTranslationMode_eq_on_Icc hε hWs hlam heq hrs hG hr hs hy_rs).2]
    rcases eq_or_lt_of_le hy_rs.1 with rfl | hgt
    · exact iteratedDerivWithin_two_eq_zero_of_mem_brokenSet hε hWs hlam heq
        (crackFaces_subset_brokenSet hlam h hr)
    · rw [eq_or_lt_of_le hy_rs.2 |>.resolve_right fun hlt ↦ hy_not ⟨hgt, hlt⟩]
      exact iteratedDerivWithin_two_eq_zero_of_mem_brokenSet hε hWs hlam heq
        (crackFaces_subset_brokenSet hlam h hs)
  · exact (unbrokenTranslationMode_eq_zero_outside hε hWs hlam heq hrs hG hr hs).2 y hy hy_rs

theorem unbrokenTranslationMode_mem_reducedVariations {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) {r s : ℝ} (hrs : r < s)
    (hG : Ioo r s ⊆ goodSet hlam h) (hr : r ∈ crackFaces hlam h) (hs : s ∈ crackFaces hlam h) :
    unbrokenTranslationMode hε hWs hlam heq hrs hG hr hs ∈ reducedVariations hlam h := by
  let ξ := unbrokenTranslationMode hε hWs hlam heq hrs hG hr hs
  have hrIcc := ((mem_brokenSet_iff hlam h r).1 (crackFaces_subset_brokenSet hlam h hr)).1
  have hsIcc := ((mem_brokenSet_iff hlam h s).1 (crackFaces_subset_brokenSet hlam h hs)).1
  have hnotB : ∀ y ∈ brokenSet hlam h, y ∉ Ioo r s := fun y hyB hyIoo ↦
    (disjoint_left.mp (disjoint_brokenSet_goodSet hlam h) hyB) (hG hyIoo)
  have hout := unbrokenTranslationMode_eq_zero_outside hε hWs hlam heq hrs hG hr hs
  have hBs : ∀ y ∈ brokenSet hlam h, invDefStrain hlam ξ y = 0 := fun y hyB ↦
    invDefStrain_unbrokenTranslationMode_eq_zero_of_notMem_Ioo hε hWs hlam heq hrs hG hr hs
      ((mem_brokenSet_iff hlam h y).1 hyB).1 (hnotB y hyB)
  have hBv : ∀ y ∈ brokenSet hlam h, invDefVal hlam ξ y = 0 := fun y hyB ↦
    hout.1 y ((mem_brokenSet_iff hlam h y).1 hyB).1 (hnotB y hyB)
  exact (mem_reducedVariations_iff hlam h ξ).2 ⟨(mem_admissibleVariations_iff hlam h ξ).2
    ⟨(mem_testSubmodule_iff hlam ξ).2
      ⟨hout.1 0 (left_mem_Icc.2 hlam.le) fun h0 ↦ hrIcc.1.not_gt h0.1,
       hout.1 lam (right_mem_Icc.2 hlam.le) fun hl ↦ hsIcc.2.not_gt hl.2⟩,
     fun y hyB ↦ (hBs y hyB).ge, fun y hy ↦ hBv y (crackFaces_subset_brokenSet hlam h hy)⟩,
    hBs, hBv⟩

theorem unbrokenTranslationMode_ne_zero {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) {r s : ℝ} (hrs : r < s)
    (hG : Ioo r s ⊆ goodSet hlam h) (hr : r ∈ crackFaces hlam h) (hs : s ∈ crackFaces hlam h) :
    unbrokenTranslationMode hε hWs hlam heq hrs hG hr hs ≠ 0 := fun h0 ↦ by
  have hm : (r + s) / 2 ∈ Ioo r s := ⟨by linarith, by linarith⟩
  have heq_m := (unbrokenTranslationMode_eq_on_Icc hε hWs hlam heq hrs hG hr hs
    (Ioo_subset_Icc_self hm)).1
  rw [h0, invDefVal_zero] at heq_m
  exact ((mem_goodSet_iff hlam h _).1 (hG hm)).2 heq_m.symm

private lemma secondVariationBilin_eq_integral_Ioo {ε : ℝ} {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h φ ψ : BarH2 lam} {r s : ℝ}
    (hr0 : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ lam)
    (hφ_out : ∀ y ∈ Icc 0 lam, y ∉ Ioo r s → invDefVal hlam φ y = 0 ∧ invDefStrain hlam φ y = 0) :
    secondVariationBilin ε W_star hlam h φ ψ =
      ∫ y in r..s, (ε ^ 2 * invDefCurv φ y * invDefCurv ψ y +
        invModulus W_star (invDefStrain hlam h y) *
          invDefStrain hlam φ y * invDefStrain hlam ψ y) := by
  let F : ℝ → ℝ := fun y ↦ ε ^ 2 * invDefCurv φ y * invDefCurv ψ y +
    invModulus W_star (invDefStrain hlam h y) * invDefStrain hlam φ y * invDefStrain hlam ψ y
  have hF_int : IntervalIntegrable F volume 0 lam :=
    ((intervalIntegrable_invDefCurv_mul hlam φ ψ).const_mul (ε ^ 2) |>.congr
      fun _ _ ↦ by ring).add ((((continuous_invModulus hWs).comp
        (continuous_invDefStrain hlam h)).mul (continuous_invDefStrain hlam φ)).mul
        (continuous_invDefStrain hlam ψ) |>.intervalIntegrable 0 lam)
  have hz : ∀ (a b : ℝ), a ≤ b → Ioo a b ⊆ Ioo 0 lam →
      (∀ y ∈ Icc a b, invDefStrain hlam φ y = 0) → ∫ y in a..b, F y = 0 := fun a b hab hsub hBc ↦ by
    simpa using intervalIntegral_congr_Ioo hab (f := F) (g := fun _ ↦ 0) (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (s := Ioo a b) (t := Ioo 0 lam ∩ Icc a b)
          (fun y hy ↦ ⟨hsub hy, Ioo_subset_Icc_self hy⟩)
          (ae_eq_zero_invDefCurv_of_eq_zero_on_closed hlam φ isClosed_Icc hBc),
        ae_restrict_mem measurableSet_Ioo] with y hcy hy
      dsimp [F]; rw [hcy, Pi.zero_apply, hBc y (Ioo_subset_Icc_self hy)]; ring)
  have h0r := hz 0 r hr0 (fun y hy ↦ ⟨hy.1, hy.2.trans_le (hrs.trans hs)⟩)
    fun y hy ↦ (hφ_out y ⟨hy.1, hy.2.trans (hrs.trans hs)⟩ fun h' ↦ hy.2.not_gt h'.1).2
  have hsl := hz s lam hs (fun y hy ↦ ⟨(hr0.trans hrs).trans_lt hy.1, hy.2⟩)
    fun y hy ↦ (hφ_out y ⟨(hr0.trans hrs).trans hy.1, hy.2⟩ fun h' ↦ hy.1.not_gt h'.2).2
  have hsp1 := intervalIntegral_add_split hr0 (hrs.trans hs) hF_int
  have hsp2 := intervalIntegral_add_split hrs hs (hF_int.mono_set
    (uIcc_subset_uIcc (uIcc_of_le hlam.le ▸ ⟨hr0, hrs.trans hs⟩) right_mem_uIcc))
  rw [secondVariationBilin_def]; change ∫ y in (0 : ℝ)..lam, F y = ∫ y in r..s, F y; linarith

/-- For every reduced variation `ψ ∈ reducedVariations hlam h`, the bilinear second variation
against `ξ_G` vanishes: `δ²E*_ε[lam, h; ξ_G, ψ] = 0`. -/
theorem secondVariationBilin_unbrokenTranslationMode_eq_zero {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) {r s : ℝ} (hrs : r < s)
    (hG : Ioo r s ⊆ goodSet hlam h) (hr : r ∈ crackFaces hlam h) (hs : s ∈ crackFaces hlam h)
    {ψ : BarH2 lam} (hψ : ψ ∈ reducedVariations hlam h) :
    secondVariationBilin ε W_star hlam h
      (unbrokenTranslationMode hε hWs hlam heq hrs hG hr hs) ψ = 0 := by
  let ξ := unbrokenTranslationMode hε hWs hlam heq hrs hG hr hs
  obtain ⟨μ, hm⟩ := (isEquilibrium_iff_exists_measureEquilibrium ε hWs hlam h).1 heq
  have hrB := crackFaces_subset_brokenSet hlam h hr
  have hsB := crackFaces_subset_brokenSet hlam h hs
  obtain ⟨hrIcc, -⟩ := (mem_brokenSet_iff hlam h r).1 hrB
  obtain ⟨hsIcc, -⟩ := (mem_brokenSet_iff hlam h s).1 hsB
  have hsub : Ioo r s ⊆ Ioo 0 lam := fun y hy ↦ ⟨hrIcc.1.trans_lt hy.1, hy.2.trans_le hsIcc.2⟩
  obtain ⟨H_ext, hH_c1, hH_eq, hH_d⟩ := contDiff_one_extend_of_contDiffOn hlam
    (((contDiffOn_two_Icc_of_isMeasureEquilibrium hε hWs hlam hm).derivWithin
      (uniqueDiffOn_Icc hlam) (m := 1) le_rfl).congr fun y hy ↦
        (derivWithin_invDefVal_Icc hlam h hy).symm)
  let G_ext : ℝ → ℝ := fun y ↦ invStress W_star (H_ext y) - duBoisReymondConst W_star hlam h μ
  have hG_c1 : ContDiff ℝ 1 G_ext := (((by rw [invStress_def]; exact ContDiff.deriv' (n := 1) hWs :
    ContDiff ℝ 1 (invStress W_star)).comp hH_c1).sub contDiff_const)
  have hG_deriv : ∀ y ∈ Icc 0 lam, deriv G_ext y = invModulus W_star (invDefStrain hlam h y) *
      iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam) y := fun y hy ↦ by
    have hd_g : HasDerivAt G_ext (invModulus W_star (H_ext y) * deriv H_ext y) y := by
      simpa only [Function.comp_def] using ((hasDerivAt_invStress_invModulus hWs (H_ext y)).comp y
        (hH_c1.differentiable one_ne_zero y).hasDerivAt).sub_const _
    rw [hd_g.deriv, hH_eq y hy, hH_d y hy, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact congrArg _ (derivWithin_congr (fun z hz ↦ (derivWithin_invDefVal_Icc hlam h hz).symm)
      (derivWithin_invDefVal_Icc hlam h hy).symm)
  have hibp := ibp_barH2_interval hlam ψ hrIcc.1 hrs.le hsIcc.2 hG_c1
  rw [((mem_reducedVariations_iff hlam h ψ).1 hψ).2.1 r hrB,
    ((mem_reducedVariations_iff hlam h ψ).1 hψ).2.1 s hsB, mul_zero, mul_zero, sub_self] at hibp
  rw [secondVariationBilin_eq_integral_Ioo hWs hlam hrIcc.1 hrs.le hsIcc.2 fun y hy hy_not ↦
    ⟨(unbrokenTranslationMode_eq_zero_outside hε hWs hlam heq hrs hG hr hs).1 y hy hy_not,
     invDefStrain_unbrokenTranslationMode_eq_zero_of_notMem_Ioo hε hWs hlam heq hrs hG hr hs
       hy hy_not⟩]
  have hc1 : ∫ y in r..s, ε ^ 2 * invDefCurv ξ y * invDefCurv ψ y =
      ∫ y in r..s, G_ext y * invDefCurv ψ y := by
    refine intervalIntegral_congr_Ioo hrs.le ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
        (invDefCurv_unbrokenTranslationMode_ae hε hWs hlam heq hrs hG hr hs),
      ae_restrict_mem measurableSet_Ioo] with y hcy hy
    rw [hcy, ite_eq_left_iff.mpr fun hnot ↦ absurd hy hnot,
      iteratedDeriv_three_eq_on_goodSet hε hWs hlam hm hG isOpen_Ioo isPreconnected_Ioo hy]
    dsimp [G_ext]; rw [hH_eq y (Ioo_subset_Icc_self (hsub hy))]
  have hc2 : ∫ y in r..s, invModulus W_star (invDefStrain hlam h y) *
        invDefStrain hlam ξ y * invDefStrain hlam ψ y =
      ∫ y in r..s, deriv G_ext y * invDefStrain hlam ψ y :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hrs.le] at hy; rw [hG_deriv y ⟨hrIcc.1.trans hy.1, hy.2.trans hsIcc.2⟩,
        (unbrokenTranslationMode_eq_on_Icc hε hWs hlam heq hrs hG hr hs hy).2]
  have hi1 : IntervalIntegrable (fun y ↦ ε ^ 2 * invDefCurv ξ y * invDefCurv ψ y) volume r s :=
    ((intervalIntegrable_invDefCurv_mul hlam ξ ψ).const_mul (ε ^ 2) |>.congr
      fun _ _ ↦ by ring).mono_set
      (uIcc_subset_uIcc (uIcc_of_le hlam.le ▸ hrIcc) (uIcc_of_le hlam.le ▸ hsIcc))
  have hi2 : IntervalIntegrable (fun y ↦ invModulus W_star (invDefStrain hlam h y) *
      invDefStrain hlam ξ y * invDefStrain hlam ψ y) volume r s :=
    ((((continuous_invModulus hWs).comp (continuous_invDefStrain hlam h)).mul
      (continuous_invDefStrain hlam ξ)).mul (continuous_invDefStrain hlam ψ)).intervalIntegrable r s
  rw [intervalIntegral.integral_add hi1 hi2, hc1, hc2]; linarith

theorem secondVariation_unbrokenTranslationMode_eq_zero {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) {r s : ℝ} (hrs : r < s)
    (hG : Ioo r s ⊆ goodSet hlam h) (hr : r ∈ crackFaces hlam h) (hs : s ∈ crackFaces hlam h) :
    secondVariation ε W_star hlam h (unbrokenTranslationMode hε hWs hlam heq hrs hG hr hs) = 0 := by
  rw [← secondVariationBilin_self]
  exact secondVariationBilin_unbrokenTranslationMode_eq_zero hε hWs hlam heq hrs hG hr hs
    (unbrokenTranslationMode_mem_reducedVariations hε hWs hlam heq hrs hG hr hs)

/-- **Second-variation translation-mode identity `\eqref{svExi}`**: for every `τ : ℝ` and
`ψ ∈ reducedVariations hlam h`, `δ²E*_ε[lam, h; ξ_G + τ ψ, ξ_G + τ ψ] = τ² δ²E*_ε[lam, h; ψ, ψ]`. -/
theorem secondVariation_add_unbrokenTranslationMode {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) {r s : ℝ} (hrs : r < s)
    (hG : Ioo r s ⊆ goodSet hlam h) (hr : r ∈ crackFaces hlam h) (hs : s ∈ crackFaces hlam h)
    (τ : ℝ) {ψ : BarH2 lam} (hψ : ψ ∈ reducedVariations hlam h) :
    secondVariation ε W_star hlam h
        (unbrokenTranslationMode hε hWs hlam heq hrs hG hr hs + τ • ψ) =
      τ ^ 2 * secondVariation ε W_star hlam h ψ := by
  have hψm := (mem_reducedVariations_iff hlam h ψ).1 hψ
  have hψa := (mem_admissibleVariations_iff hlam h ψ).1 hψm.1
  have hτψ : τ • ψ ∈ reducedVariations hlam h :=
    (mem_reducedVariations_iff hlam h (τ • ψ)).2 ⟨(mem_admissibleVariations_iff hlam h _).2
      ⟨Submodule.smul_mem _ τ hψa.1, fun y hy ↦ by rw [invDefStrain_smul, hψm.2.1 y hy, mul_zero],
       fun y hy ↦ by rw [invDefVal_smul, hψa.2.2 y hy, mul_zero]⟩,
      fun y hy ↦ by rw [invDefStrain_smul, hψm.2.1 y hy, mul_zero],
      fun y hy ↦ by rw [invDefVal_smul, hψm.2.2 y hy, mul_zero]⟩
  rw [secondVariation_add ε hWs hlam,
    secondVariation_unbrokenTranslationMode_eq_zero hε hWs hlam heq hrs hG hr hs,
    secondVariationBilin_unbrokenTranslationMode_eq_zero hε hWs hlam heq hrs hG hr hs hτψ,
    secondVariation_smul_right]; ring

/-! ### 3. Fourth-Order Stability Operator `A` and Self-Adjoint Integration by Parts -/

/-- Fourth-order linearized stability operator
`A φ(y) = ε^2 φ^{(4)}(y) - (M*(h'(y)) φ'(y))'` used in Theorem 4.4. -/
def fourthOrderStabOp (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam) (h : BarH2 lam)
    (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ε ^ 2 * iteratedDeriv 4 φ y -
    deriv (fun t ↦ invModulus W_star (invDefStrain hlam h t) * deriv φ t) y

theorem fourthOrderStabOp_def (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam) (h : BarH2 lam)
    (φ : ℝ → ℝ) (y : ℝ) :
    fourthOrderStabOp ε W_star hlam h φ y =
      ε ^ 2 * iteratedDeriv 4 φ y -
        deriv (fun t ↦ invModulus W_star (invDefStrain hlam h t) * deriv φ t) y := by rfl

private lemma iteratedDeriv_eq_iteratedDerivWithin_Icc_of_mem_Ioo {f : ℝ → ℝ} {r s : ℝ}
    {y : ℝ} (hy : y ∈ Ioo r s) (k : ℕ) :
    iteratedDeriv k f y = iteratedDerivWithin k f (Icc r s) y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDerivWithin_succ,
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) fun _ ht ↦ ih ht).deriv_eq,
      derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)]

private lemma secondVariationBilin_eq_inner_fourthOrderStabOp_right {ε : ℝ} {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h φ ψ : BarH2 lam} {r s : ℝ}
    (hr0 : 0 ≤ r) (hrs : r < s) (hs : s ≤ lam)
    (hMod_c1 : ContDiffOn ℝ 1 (fun t ↦ invModulus W_star (invDefStrain hlam h t)) (Icc r s))
    (hφ_out : ∀ y ∈ Icc 0 lam, y ∉ Ioo r s → invDefVal hlam φ y = 0 ∧ invDefStrain hlam φ y = 0)
    (hψ_c4 : ContDiffOn ℝ 4 (invDefVal hlam ψ) (Icc r s)) :
    secondVariationBilin ε W_star hlam h φ ψ =
      ∫ y in r..s, invDefVal hlam φ y * fourthOrderStabOp ε W_star hlam h (invDefVal hlam ψ) y := by
  have hrIcc : r ∈ Icc 0 lam := ⟨hr0, hrs.le.trans hs⟩
  have hsIcc : s ∈ Icc 0 lam := ⟨hr0.trans hrs.le, hs⟩
  have hsub : Ioo r s ⊆ Ioo 0 lam := fun y hy ↦ ⟨hr0.trans_lt hy.1, hy.2.trans_le hs⟩
  let w₁ := derivWithin (invDefVal hlam ψ) (Icc r s)
  let w₂ := iteratedDerivWithin 2 (invDefVal hlam ψ) (Icc r s)
  let w₃ := iteratedDerivWithin 3 (invDefVal hlam ψ) (Icc r s)
  have hw₁_c3 : ContDiffOn ℝ 3 w₁ (Icc r s) :=
    hψ_c4.derivWithin (uniqueDiffOn_Icc hrs) (m := 3) (by norm_num)
  have hw₂_c2 : ContDiffOn ℝ 2 w₂ (Icc r s) :=
    (hw₁_c3.derivWithin (uniqueDiffOn_Icc hrs) (m := 2) (by norm_num)).congr fun t _ ↦ by
      dsimp [w₂, w₁]; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hw₃_c1 : ContDiffOn ℝ 1 w₃ (Icc r s) :=
    (hw₂_c2.derivWithin (uniqueDiffOn_Icc hrs) (m := 1) (by norm_num)).congr fun t _ ↦ by
      dsimp [w₃, w₂]; rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDerivWithin_succ]
  obtain ⟨W₂, hW₂_c1, hW₂_eq, hW₂_d⟩ := contDiff_one_extend_of_contDiffOn hrs
    (hw₂_c2.of_le (by norm_num))
  let K : ℝ → ℝ := fun t ↦ -(ε ^ 2) * w₃ t + invModulus W_star (invDefStrain hlam h t) * w₁ t
  have hK_c1_on : ContDiffOn ℝ 1 K (Icc r s) :=
    (contDiffOn_const.mul hw₃_c1).add (hMod_c1.mul (hw₁_c3.of_le (by norm_num)))
  obtain ⟨K_ext, hK_c1, hK_eq, hK_d⟩ := contDiff_one_extend_of_contDiffOn hrs hK_c1_on
  have hibp1 := ibp_barH2_interval hlam φ hr0 hrs.le hs hW₂_c1
  rw [(hφ_out r hrIcc (fun h' ↦ lt_irrefl r h'.1)).2,
    (hφ_out s hsIcc (fun h' ↦ lt_irrefl s h'.2)).2, mul_zero, mul_zero, sub_self] at hibp1
  have hibp2 := ibp_c1_interval hrs.le hK_c1 (continuous_invDefVal hlam φ).continuousOn
    (continuous_invDefStrain hlam φ).continuousOn fun y hy ↦ hasDerivAt_invDefVal hlam φ (hsub hy)
  rw [(hφ_out r hrIcc (fun h' ↦ lt_irrefl r h'.1)).1,
    (hφ_out s hsIcc (fun h' ↦ lt_irrefl s h'.2)).1, mul_zero, mul_zero, sub_self] at hibp2
  have h1 : ∫ y in r..s, ε ^ 2 * invDefCurv φ y * invDefCurv ψ y =
      ε ^ 2 * ∫ y in r..s, W₂ y * invDefCurv φ y := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral_congr_Ioo hrs.le ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
        (invDefCurv_ae_eq_iteratedDeriv_two hlam ψ), ae_restrict_mem measurableSet_Ioo]
      with y hy hyrs
    rw [hy, iteratedDeriv_eq_iteratedDerivWithin_Icc_of_mem_Ioo hyrs 2,
      hW₂_eq y (Ioo_subset_Icc_self hyrs)]; ring
  have h2 : ∫ y in r..s, deriv W₂ y * invDefStrain hlam φ y =
      ∫ y in r..s, w₃ y * invDefStrain hlam φ y :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hrs.le] at hy; rw [hW₂_d y hy]
      dsimp [w₃]; rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDerivWithin_succ]
  have hterm2 : ∫ y in r..s,
      invModulus W_star (invDefStrain hlam h y) * invDefStrain hlam φ y * invDefStrain hlam ψ y =
      ∫ y in r..s, (invModulus W_star (invDefStrain hlam h y) * w₁ y) * invDefStrain hlam φ y :=
    intervalIntegral_congr_Ioo hrs.le (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ by
      dsimp [w₁]; rw [derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2),
        (hasDerivAt_invDefVal hlam ψ (hsub hy)).deriv]; ring)
  have hi_k : ∫ y in r..s, K_ext y * invDefStrain hlam φ y =
      (-(ε ^ 2) * ∫ y in r..s, w₃ y * invDefStrain hlam φ y) + ∫ y in r..s,
        (invModulus W_star (invDefStrain hlam h y) * w₁ y) * invDefStrain hlam φ y := by
    have hi1 : IntervalIntegrable (fun y ↦ w₃ y * invDefStrain hlam φ y) volume r s :=
      (hw₃_c1.continuousOn.mul
        (continuous_invDefStrain hlam φ).continuousOn).intervalIntegrable_of_Icc hrs.le
    have hi2 : IntervalIntegrable (fun y ↦ invModulus W_star (invDefStrain hlam h y) *
        w₁ y * invDefStrain hlam φ y) volume r s :=
      ((hMod_c1.continuousOn.mul hw₁_c3.continuousOn).mul
        (continuous_invDefStrain hlam φ).continuousOn).intervalIntegrable_of_Icc hrs.le
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hi1.const_mul (-(ε ^ 2))) hi2]
    exact intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hrs.le] at hy; rw [hK_eq y hy]; ring
  have hfourth : ∀ y ∈ Ioo r s,
      -deriv K_ext y = fourthOrderStabOp ε W_star hlam h (invDefVal hlam ψ) y := fun y hy ↦ by
    have hnhds : K =ᶠ[𝓝 y] fun t ↦ -(ε ^ 2) * iteratedDeriv 3 (invDefVal hlam ψ) t +
        invModulus W_star (invDefStrain hlam h t) * deriv (invDefVal hlam ψ) t := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht
      dsimp [K, w₃, w₁]
      rw [← iteratedDeriv_eq_iteratedDerivWithin_Icc_of_mem_Ioo ht 3,
        derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    rw [hK_d y (Ioo_subset_Icc_self hy), derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2),
      hnhds.deriv_eq]
    have hd_w3 : DifferentiableAt ℝ (iteratedDeriv 3 (invDefVal hlam ψ)) y :=
      (((hw₃_c1.mono Ioo_subset_Icc_self).congr fun t ht ↦
        iteratedDeriv_eq_iteratedDerivWithin_Icc_of_mem_Ioo ht 3).contDiffAt
        (Ioo_mem_nhds hy.1 hy.2)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ
        (fun t ↦ invModulus W_star (invDefStrain hlam h t) * deriv (invDefVal hlam ψ) t) y :=
      (((hMod_c1.mono Ioo_subset_Icc_self).contDiffAt
        (Ioo_mem_nhds hy.1 hy.2)).differentiableAt one_ne_zero).mul
        ((((hw₁_c3.mono Ioo_subset_Icc_self).congr fun t ht ↦
          (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm).contDiffAt
          (Ioo_mem_nhds hy.1 hy.2)).differentiableAt (by norm_num))
    rw [deriv_fun_add (hd_w3.const_mul _) hd2, deriv_const_mul _ hd_w3,
      show deriv (iteratedDeriv 3 (invDefVal hlam ψ)) y = iteratedDeriv 4 (invDefVal hlam ψ) y from
        congrFun (iteratedDeriv_succ (n := 3)).symm y, fourthOrderStabOp_def]; ring
  have hi_sv1 : IntervalIntegrable (fun y ↦ ε ^ 2 * invDefCurv φ y * invDefCurv ψ y) volume r s :=
    ((intervalIntegrable_invDefCurv_mul hlam φ ψ).const_mul (ε ^ 2) |>.congr
      fun _ _ ↦ by ring).mono_set
      (uIcc_subset_uIcc (uIcc_of_le hlam.le ▸ hrIcc) (uIcc_of_le hlam.le ▸ hsIcc))
  have hi_sv2 : IntervalIntegrable (fun y ↦ invModulus W_star (invDefStrain hlam h y) *
      invDefStrain hlam φ y * invDefStrain hlam ψ y) volume r s :=
    ((((continuous_invModulus hWs).comp (continuous_invDefStrain hlam h)).mul
      (continuous_invDefStrain hlam φ)).mul (continuous_invDefStrain hlam ψ)).intervalIntegrable r s
  have hswap : ∫ y in r..s, K_ext y * invDefStrain hlam φ y =
      ∫ y in r..s, invDefVal hlam φ y * (-deriv K_ext y) := by
    rw [show (∫ y in r..s, invDefVal hlam φ y * (-deriv K_ext y)) =
        -∫ y in r..s, deriv K_ext y * invDefVal hlam φ y from by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring]
    linarith
  rw [secondVariationBilin_eq_integral_Ioo hWs hlam hr0 hrs.le hs hφ_out,
    intervalIntegral.integral_add hi_sv1 hi_sv2, hterm2,
    show ∫ y in r..s, ε ^ 2 * invDefCurv φ y * invDefCurv ψ y =
      -(ε ^ 2) * ∫ y in r..s, w₃ y * invDefStrain hlam φ y by
      rw [h1, show ∫ y in r..s, W₂ y * invDefCurv φ y =
        -∫ y in r..s, deriv W₂ y * invDefStrain hlam φ y from by linarith, h2]; ring,
    ← hi_k, hswap]
  exact intervalIntegral_congr_Ioo hrs.le (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ by
    dsimp only; rw [hfourth y hy])

/-- **Self-adjointness integration by parts for `fourthOrderStabOp`**: for `C⁴` variations `φ, ψ`
vanishing outside `(r, s)` when `y ↦ M*(h'(y))` is `C¹` on `[r, s]`,
`δ²E*_ε[lam, h; φ, ψ] = ∫_r^s φ (A ψ) dy = ∫_r^s (A φ) ψ dy`. -/
theorem secondVariationBilin_eq_inner_fourthOrderStabOp {ε : ℝ} {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h φ ψ : BarH2 lam} {r s : ℝ}
    (hr0 : 0 ≤ r) (hrs : r < s) (hs : s ≤ lam)
    (hMod_c1 : ContDiffOn ℝ 1 (fun t ↦ invModulus W_star (invDefStrain hlam h t)) (Icc r s))
    (hφ_out : ∀ y ∈ Icc 0 lam, y ∉ Ioo r s → invDefVal hlam φ y = 0 ∧ invDefStrain hlam φ y = 0)
    (hψ_out : ∀ y ∈ Icc 0 lam, y ∉ Ioo r s → invDefVal hlam ψ y = 0 ∧ invDefStrain hlam ψ y = 0)
    (hφ_c4 : ContDiffOn ℝ 4 (invDefVal hlam φ) (Icc r s))
    (hψ_c4 : ContDiffOn ℝ 4 (invDefVal hlam ψ) (Icc r s)) :
    secondVariationBilin ε W_star hlam h φ ψ =
        ∫ y in r..s, invDefVal hlam φ y * fourthOrderStabOp ε W_star hlam h (invDefVal hlam ψ) y ∧
      secondVariationBilin ε W_star hlam h φ ψ =
        ∫ y in r..s,
          fourthOrderStabOp ε W_star hlam h (invDefVal hlam φ) y * invDefVal hlam ψ y :=
  ⟨secondVariationBilin_eq_inner_fourthOrderStabOp_right hWs hlam hr0 hrs hs hMod_c1 hφ_out hψ_c4,
   by rw [secondVariationBilin_symm, secondVariationBilin_eq_inner_fourthOrderStabOp_right hWs hlam
        hr0 hrs hs hMod_c1 hψ_out hφ_c4]
      exact intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _⟩

/-- `ContDiff ℝ 3 W_star` specialization of `secondVariationBilin_eq_inner_fourthOrderStabOp` for
any equilibrium `h`. -/
theorem secondVariationBilin_eq_inner_fourthOrderStabOp_of_contDiff_three {ε : ℝ} (hε : 0 < ε)
    {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 3 W_star) (hlam : 0 < lam) {h φ ψ : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) {r s : ℝ} (hr0 : 0 ≤ r) (hrs : r < s) (hs : s ≤ lam)
    (hφ_out : ∀ y ∈ Icc 0 lam, y ∉ Ioo r s → invDefVal hlam φ y = 0 ∧ invDefStrain hlam φ y = 0)
    (hψ_out : ∀ y ∈ Icc 0 lam, y ∉ Ioo r s → invDefVal hlam ψ y = 0 ∧ invDefStrain hlam ψ y = 0)
    (hφ_c4 : ContDiffOn ℝ 4 (invDefVal hlam φ) (Icc r s))
    (hψ_c4 : ContDiffOn ℝ 4 (invDefVal hlam ψ) (Icc r s)) :
    secondVariationBilin ε W_star hlam h φ ψ =
        ∫ y in r..s, invDefVal hlam φ y * fourthOrderStabOp ε W_star hlam h (invDefVal hlam ψ) y ∧
      secondVariationBilin ε W_star hlam h φ ψ =
        ∫ y in r..s,
          fourthOrderStabOp ε W_star hlam h (invDefVal hlam φ) y * invDefVal hlam ψ y := by
  have hWs2 : ContDiff ℝ 2 W_star := hWs.of_le (by norm_num)
  have hMod_c1 : ContDiff ℝ 1 (invModulus W_star) := by
    rw [show invModulus W_star = deriv (deriv W_star) from
      funext fun H ↦ by rw [invModulus_def, iteratedDeriv_succ, iteratedDeriv_one] ]
    exact (ContDiff.deriv' (n := 2) hWs).deriv' (n := 1)
  exact secondVariationBilin_eq_inner_fourthOrderStabOp hWs2 hlam hr0 hrs hs
    (hMod_c1.comp_contDiffOn ((((contDiffOn_two_Icc_of_isEquilibrium hε hWs2 hlam heq).derivWithin
      (uniqueDiffOn_Icc hlam) (m := 1) le_rfl).congr fun y hy ↦
        (derivWithin_invDefVal_Icc hlam h hy).symm).mono (Icc_subset_Icc hr0 hs)))
    hφ_out hψ_out hφ_c4 hψ_c4

/-- **Zero-eigenfunction property `A ξ_G = 0`**: when `W_star ∈ C³`, `unbrokenTranslationMode`
solves the fourth-order eigenvalue equation `fourthOrderStabOp ... (invDefVal hlam ξ_G) y = 0` at
every `y ∈ (r, s)`. -/
theorem fourthOrderStabOp_unbrokenTranslationMode_eq_zero {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 3 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) {r s : ℝ} (hrs : r < s)
    (hG : Ioo r s ⊆ goodSet hlam h) (hr : r ∈ crackFaces hlam h) (hs : s ∈ crackFaces hlam h)
    {y : ℝ} (hy : y ∈ Ioo r s) :
    fourthOrderStabOp ε W_star hlam h
      (invDefVal hlam
        (unbrokenTranslationMode hε (hWs.of_le (by norm_num)) hlam heq hrs hG hr hs)) y = 0 := by
  have hWs2 : ContDiff ℝ 2 W_star := hWs.of_le (by norm_num)
  let ξ := unbrokenTranslationMode hε hWs2 hlam heq hrs hG hr hs
  obtain ⟨μ, hm⟩ := (isEquilibrium_iff_exists_measureEquilibrium ε hWs2 hlam h).1 heq
  have hrIcc := ((mem_brokenSet_iff hlam h r).1 (crackFaces_subset_brokenSet hlam h hr)).1
  have hsIcc := ((mem_brokenSet_iff hlam h s).1 (crackFaces_subset_brokenSet hlam h hs)).1
  have hsub : Ioo r s ⊆ Ioo 0 lam := fun z hz ↦ ⟨hrIcc.1.trans_lt hz.1, hz.2.trans_le hsIcc.2⟩
  have hstr_c3 : ContDiffOn ℝ 3 (invDefStrain hlam h) (Ioo r s) :=
    ((contDiffOn_four_goodSet_of_isMeasureEquilibrium hε hWs2 hlam hm hG isOpen_Ioo
      isPreconnected_Ioo).deriv_of_isOpen isOpen_Ioo (m := 3) (by norm_num)).congr fun t ht ↦
        (hasDerivAt_invDefVal hlam h (hsub ht)).deriv.symm
  have hd3_c2 : ContDiffOn ℝ 2 (iteratedDeriv 3 (invDefVal hlam h)) (Ioo r s) :=
    (contDiffOn_const.mul (((by rw [invStress_def]; exact ContDiff.deriv' (n := 2) hWs :
      ContDiff ℝ 2 (invStress W_star)).comp_contDiffOn (hstr_c3.of_le (by norm_num))).sub
      contDiffOn_const)).congr fun t ht ↦ by
      dsimp only [Function.comp_def]
      rw [← iteratedDeriv_three_eq_on_goodSet hε hWs2 hlam hm hG isOpen_Ioo isPreconnected_Ioo ht,
        inv_mul_cancel_left₀ (sq_pos_of_pos hε).ne']
  have hd4_c1 : ContDiffOn ℝ 1 (iteratedDeriv 4 (invDefVal hlam h)) (Ioo r s) :=
    (hd3_c2.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).congr fun t _ ↦
      congrFun (iteratedDeriv_succ (n := 3)) t
  have hnhds_ξ : ∀ {t : ℝ}, t ∈ Ioo r s → invDefVal hlam ξ =ᶠ[𝓝 t] invDefStrain hlam h :=
    fun ht ↦ Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun z hz ↦
      (unbrokenTranslationMode_eq_on_Icc hε hWs2 hlam heq hrs hG hr hs (Ioo_subset_Icc_self hz)).1
  have hnhds_h' : ∀ {t : ℝ}, t ∈ Ioo r s → deriv (invDefVal hlam h) =ᶠ[𝓝 t] invDefStrain hlam h :=
    fun ht ↦ Filter.eventuallyEq_of_mem (Ioo_mem_nhds (hsub ht).1 (hsub ht).2) fun z hz ↦
      (hasDerivAt_invDefVal hlam h hz).deriv
  have h5_eq : iteratedDeriv 4 (invDefVal hlam ξ) y =
      deriv (iteratedDeriv 4 (invDefVal hlam h)) y := by
    rw [(hnhds_ξ hy).iteratedDeriv_eq 4, ← (hnhds_h' hy).iteratedDeriv_eq 4,
      ← iteratedDeriv_succ' (n := 4), iteratedDeriv_succ (n := 4)]
  have hev_ode : (fun t ↦ ε ^ 2 * iteratedDeriv 4 (invDefVal hlam h) t) =ᶠ[𝓝 y]
      fun t ↦ invModulus W_star (invDefStrain hlam h t) * deriv (invDefVal hlam ξ) t := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht
    have hode := iteratedDeriv_four_ode_on_goodSet hε hWs2 hlam hm hG isOpen_Ioo
      isPreconnected_Ioo ht
    rw [(hnhds_ξ ht).deriv_eq, ← (hnhds_h' ht).deriv_eq, ← iteratedDeriv_one,
      ← iteratedDeriv_succ']; linarith
  have hd_lhs := ((hd4_c1.contDiffAt (Ioo_mem_nhds hy.1 hy.2)).differentiableAt
    one_ne_zero).hasDerivAt.const_mul (ε ^ 2)
  rw [fourthOrderStabOp_def, h5_eq, ← hd_lhs.deriv, hev_ode.deriv_eq, sub_self]

/-! ### 4. One-Parameter Equilibrium Family `T(θ)` and Theorem 4.3 -/

private lemma brokenSet_Icc_of_Ioc {a b : ℝ} (hab : a < b) {h : BarH2 lam} (hlam : 0 < lam)
    (hB : Ioc a b ⊆ brokenSet hlam h) : Icc a b ⊆ brokenSet hlam h :=
  closure_Ioc hab.ne ▸ (closure_mono hB).trans (isClosed_brokenSet hlam h).closure_eq.subset

private lemma brokenSet_Icc_of_Ico {a b : ℝ} (hab : a < b) {h : BarH2 lam} (hlam : 0 < lam)
    (hB : Ico a b ⊆ brokenSet hlam h) : Icc a b ⊆ brokenSet hlam h :=
  closure_Ico hab.ne ▸ (closure_mono hB).trans (isClosed_brokenSet hlam h).closure_eq.subset

private lemma val_const_on_broken_Icc (hlam : 0 < lam) {h : BarH2 lam} {a b : ℝ} (hab : a ≤ b)
    (hB : Icc a b ⊆ brokenSet hlam h) {y : ℝ} (hy : y ∈ Icc a b) :
    invDefVal hlam h y = invDefVal hlam h a ∧ invDefVal hlam h y = invDefVal hlam h b := by
  have hi : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      invDefVal hlam h v - invDefVal hlam h u = 0 := fun hu hv huv ↦ by
    rw [← integral_invDefStrain_eq_sub hlam h
      ((mem_brokenSet_iff hlam h _).1 (hB hu)).1 ((mem_brokenSet_iff hlam h _).1 (hB hv)).1]
    exact (intervalIntegral.integral_congr fun z hz ↦ ((mem_brokenSet_iff hlam h z).1
      (hB ⟨hu.1.trans (uIcc_of_le huv ▸ hz).1, (uIcc_of_le huv ▸ hz).2.trans hv.2⟩)).2).trans
      intervalIntegral.integral_zero
  exact ⟨by linarith [hi (left_mem_Icc.2 hab) hy hy.1],
    by linarith [hi hy (right_mem_Icc.2 hab) hy.2]⟩

/-- Classical piecewise formula `T(θ)(y)` for the translated deformation. -/
def translationFun (hlam : 0 < lam) (h : BarH2 lam) (q r s t θ y : ℝ) : ℝ :=
  if y ≤ q then invDefVal hlam h y
  else if y ≤ r + θ then invDefVal hlam h r
  else if y ≤ s + θ then invDefVal hlam h (y - θ)
  else if y ≤ t then invDefVal hlam h s
  else invDefVal hlam h y

theorem translationFun_def (hlam : 0 < lam) (h : BarH2 lam) (q r s t θ y : ℝ) :
    translationFun hlam h q r s t θ y =
      if y ≤ q then invDefVal hlam h y
      else if y ≤ r + θ then invDefVal hlam h r
      else if y ≤ s + θ then invDefVal hlam h (y - θ)
      else if y ≤ t then invDefVal hlam h s
      else invDefVal hlam h y := by rfl

/-- Classical piecewise formula `T(θ)'(y)` for the translated strain. -/
def translationStrainFun (hlam : 0 < lam) (h : BarH2 lam) (q r s t θ y : ℝ) : ℝ :=
  if y ≤ q then invDefStrain hlam h y
  else if y ≤ r + θ then 0
  else if y ≤ s + θ then invDefStrain hlam h (y - θ)
  else if y ≤ t then 0
  else invDefStrain hlam h y

theorem translationStrainFun_def (hlam : 0 < lam) (h : BarH2 lam) (q r s t θ y : ℝ) :
    translationStrainFun hlam h q r s t θ y =
      if y ≤ q then invDefStrain hlam h y
      else if y ≤ r + θ then 0
      else if y ≤ s + θ then invDefStrain hlam h (y - θ)
      else if y ≤ t then 0
      else invDefStrain hlam h y := by rfl

private lemma exists_translationFamily (hlam : 0 < lam) (h : BarH2 lam) (q r s t : ℝ)
    (hq0 : 0 ≤ q) (hqr : q < r) (hrs : r < s) (hst : s < t) (htl : t ≤ lam)
    (hB1 : Ioc q r ⊆ brokenSet hlam h) (hB2 : Ico s t ⊆ brokenSet hlam h)
    {θ : ℝ} (hθ : θ ∈ Ioo (q - r) (t - s)) :
    ∃ v : BarH2 lam,
      (∀ y ∈ Icc 0 lam, invDefVal hlam v y = translationFun hlam h q r s t θ y) ∧
      (∀ y ∈ Icc 0 lam, invDefStrain hlam v y = translationStrainFun hlam h q r s t θ y) ∧
      invDefCurv v =ᵐ[volume.restrict (Ioo 0 lam)]
        fun y ↦ if y ≤ q then invDefCurv h y
          else if y ≤ r + θ then 0
          else if y ≤ s + θ then invDefCurv h (y - θ)
          else if y ≤ t then 0
          else invDefCurv h y := by
  have hB1' := brokenSet_Icc_of_Ioc hqr hlam hB1; have hB2' := brokenSet_Icc_of_Ico hst hlam hB2
  have hq_val := (val_const_on_broken_Icc hlam hqr.le hB1' (left_mem_Icc.2 hqr.le)).2
  have ht_val := (val_const_on_broken_Icc hlam hst.le hB2' (right_mem_Icc.2 hst.le)).1
  have hq_str := ((mem_brokenSet_iff hlam h q).1 (hB1' (left_mem_Icc.2 hqr.le))).2
  have hr_str := ((mem_brokenSet_iff hlam h r).1 (hB1' (right_mem_Icc.2 hqr.le))).2
  have hs_str := ((mem_brokenSet_iff hlam h s).1 (hB2' (left_mem_Icc.2 hst.le))).2
  have ht_str := ((mem_brokenSet_iff hlam h t).1 (hB2' (right_mem_Icc.2 hst.le))).2
  exact exists_barH2_glue_five_with_shift hlam h hq0 (by linarith [hθ.1]) (by linarith)
    (by linarith [hθ.2]) htl (by linarith) (by linarith)
    continuousOn_const continuousOn_const continuousOn_const
    (fun y _ ↦ hasDerivAt_const y (invDefVal hlam h r)) (fun y _ ↦ hasDerivAt_const y 0)
    continuousOn_const continuousOn_const continuousOn_const
    (fun y _ ↦ hasDerivAt_const y (invDefVal hlam h s)) (fun y _ ↦ hasDerivAt_const y 0)
    ⟨hq_val.symm, by simp⟩ ⟨by simp, ht_val.symm⟩ ⟨hq_str.symm, by simp [hr_str]⟩
    ⟨by simp [hs_str], ht_str.symm⟩

/-- **One-parameter translated equilibrium family `T(θ)`** (`Theorem 4.3`): shifts the middle
region `[r, s]` by `θ ∈ (q - r, t - s)` while extending the adjacent broken intervals `[q, r + θ]`
and `[s + θ, t]` constantly (`h` outside `(q - r, t - s)`). -/
def translationFamily (hlam : 0 < lam) (h : BarH2 lam) (q r s t : ℝ) (hq0 : 0 ≤ q)
    (hqr : q < r) (hrs : r < s) (hst : s < t) (htl : t ≤ lam)
    (hB1 : Ioc q r ⊆ brokenSet hlam h) (hB2 : Ico s t ⊆ brokenSet hlam h) (θ : ℝ) :
    BarH2 lam := by
  classical
  exact if hθ : θ ∈ Ioo (q - r) (t - s) then
    (exists_translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 hθ).choose else h

theorem invDefVal_translationFamily (hlam : 0 < lam) {h : BarH2 lam} {q r s t : ℝ} (hq0 : 0 ≤ q)
    (hqr : q < r) (hrs : r < s) (hst : s < t) (htl : t ≤ lam) (hB1 : Ioc q r ⊆ brokenSet hlam h)
    (hB2 : Ico s t ⊆ brokenSet hlam h) {θ : ℝ} (hθ : θ ∈ Ioo (q - r) (t - s)) {y : ℝ}
    (hy : y ∈ Icc 0 lam) :
    invDefVal hlam (translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 θ) y =
      translationFun hlam h q r s t θ y := by
  classical
  rw [translationFamily, dite_eq_left hθ]
  exact (exists_translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 hθ).choose_spec.1 y hy

theorem invDefStrain_translationFamily (hlam : 0 < lam) {h : BarH2 lam} {q r s t : ℝ}
    (hq0 : 0 ≤ q) (hqr : q < r) (hrs : r < s) (hst : s < t) (htl : t ≤ lam)
    (hB1 : Ioc q r ⊆ brokenSet hlam h) (hB2 : Ico s t ⊆ brokenSet hlam h) {θ : ℝ}
    (hθ : θ ∈ Ioo (q - r) (t - s)) {y : ℝ} (hy : y ∈ Icc 0 lam) :
    invDefStrain hlam (translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 θ) y =
      translationStrainFun hlam h q r s t θ y := by
  classical
  rw [translationFamily, dite_eq_left hθ]
  exact (exists_translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 hθ).choose_spec.2.1 y
    hy

theorem invDefCurv_translationFamily_ae (hlam : 0 < lam) {h : BarH2 lam} {q r s t : ℝ}
    (hq0 : 0 ≤ q) (hqr : q < r) (hrs : r < s) (hst : s < t) (htl : t ≤ lam)
    (hB1 : Ioc q r ⊆ brokenSet hlam h) (hB2 : Ico s t ⊆ brokenSet hlam h) {θ : ℝ}
    (hθ : θ ∈ Ioo (q - r) (t - s)) :
    invDefCurv (translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 θ) =ᵐ[
        volume.restrict (Ioo 0 lam)]
      fun y ↦ if y ≤ q then invDefCurv h y else if y ≤ r + θ then 0
        else if y ≤ s + θ then invDefCurv h (y - θ) else if y ≤ t then 0 else invDefCurv h y := by
  classical
  rw [translationFamily, dite_eq_left hθ]
  exact (exists_translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 hθ).choose_spec.2.2

theorem translationFamily_zero (hlam : 0 < lam) (h : BarH2 lam) {q r s t : ℝ} (hq0 : 0 ≤ q)
    (hqr : q < r) (hrs : r < s) (hst : s < t) (htl : t ≤ lam) (hB1 : Ioc q r ⊆ brokenSet hlam h)
    (hB2 : Ico s t ⊆ brokenSet hlam h) :
    translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 0 = h := by
  have hB1' := brokenSet_Icc_of_Ioc hqr hlam hB1; have hB2' := brokenSet_Icc_of_Ico hst hlam hB2
  refine invDefVal_injective hlam fun y hy ↦ ?_
  rw [invDefVal_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2
    ⟨sub_neg.2 hqr, sub_pos.2 hst⟩ hy, translationFun_def]
  split_ifs with h₁ h₂ h₃ h₄ <;> try rfl
  · rw [add_zero] at h₂
    exact (val_const_on_broken_Icc hlam hqr.le hB1' ⟨lt_of_not_ge h₁ |>.le, h₂⟩).2.symm
  · rw [sub_zero]
  · rw [add_zero] at h₃
    exact (val_const_on_broken_Icc hlam hst.le hB2' ⟨lt_of_not_ge h₃ |>.le, h₄⟩).1.symm

theorem translationFamily_mem_admissibleSet (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) {q r s t : ℝ} (hq0 : 0 ≤ q) (hqr : q < r) (hrs : r < s)
    (hst : s < t) (htl : t ≤ lam) (hB1 : Ioc q r ⊆ brokenSet hlam h)
    (hB2 : Ico s t ⊆ brokenSet hlam h) {θ : ℝ} (hθ : θ ∈ Ioo (q - r) (t - s)) :
    translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 θ ∈ admissibleSet hlam := by
  have hB2' := brokenSet_Icc_of_Ico hst hlam hB2
  obtain ⟨hh0, hhl, hh_str⟩ := (mem_admissibleSet_iff hlam h).1 hh
  rw [mem_admissibleSet_iff]
  refine ⟨?_, ?_, fun y hy ↦ ?_⟩
  · rw [invDefVal_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ (left_mem_Icc.2 hlam.le),
      translationFun_def, ite_eq_left hq0, hh0]
  · rw [invDefVal_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ (right_mem_Icc.2 hlam.le),
      translationFun_def]
    split_ifs with h₁ h₂ h₃ h₄
    · linarith
    · linarith [hθ.2]
    · linarith [hθ.2]
    · rw [(val_const_on_broken_Icc hlam hst.le hB2' (left_mem_Icc.2 hst.le)).2,
        show t = lam by linarith, hhl]
    · exact hhl
  · rw [invDefStrain_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ hy,
      translationStrainFun_def]
    split_ifs with h₁ h₂ h₃ h₄
    · exact hh_str y hy
    · exact le_rfl
    · exact hh_str (y - θ) ⟨by linarith, by linarith⟩
    · exact le_rfl
    · exact hh_str y hy

theorem brokenSet_translationFamily_eq (hlam : 0 < lam) {h : BarH2 lam} {q r s t : ℝ}
    (hq0 : 0 ≤ q) (hqr : q < r) (hrs : r < s) (hst : s < t) (htl : t ≤ lam)
    (hB1 : Ioc q r ⊆ brokenSet hlam h) (hB2 : Ico s t ⊆ brokenSet hlam h)
    (hG : Ioo r s ⊆ goodSet hlam h) {θ : ℝ} (hθ : θ ∈ Ioo (q - r) (t - s)) :
    brokenSet hlam (translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 θ) =
      (brokenSet hlam h \ Ioo q t) ∪ (Icc q t \ Ioo (r + θ) (s + θ)) := by
  have hB1' := brokenSet_Icc_of_Ioc hqr hlam hB1; have hB2' := brokenSet_Icc_of_Ico hst hlam hB2
  ext y; simp only [mem_brokenSet_iff, Set.mem_union, Set.mem_sdiff, mem_Ioo, mem_Icc,
    not_and, not_lt]
  constructor
  · rintro ⟨hy, hstr⟩
    rw [invDefStrain_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ hy,
      translationStrainFun_def] at hstr
    split_ifs at hstr with h₁ h₂ h₃ h₄
    · rcases eq_or_lt_of_le h₁ with rfl | hlt
      · right; exact ⟨⟨le_rfl, by linarith⟩, fun _ ↦ False.elim (by linarith [hθ.1])⟩
      · left; exact ⟨⟨hy, hstr⟩, fun hq ↦ absurd hlt hq.not_gt⟩
    · right; exact ⟨⟨by linarith, by linarith [hθ.2]⟩, fun h1 ↦ absurd h₂ h1.not_ge⟩
    · rcases eq_or_lt_of_le h₃ with heq | hlt
      · right; exact ⟨⟨by linarith [hθ.1], by linarith [hθ.2]⟩, fun _ ↦ le_of_eq heq.symm⟩
      · exact False.elim (((mem_goodSet_iff hlam h (y - θ)).1
          (hG ⟨by linarith, by linarith⟩)).2 hstr)
    · right; exact ⟨⟨by linarith [hθ.1], h₄⟩, fun _ ↦ (not_le.1 h₃).le⟩
    · left; exact ⟨⟨hy, hstr⟩, fun _ ↦ (not_le.1 h₄).le⟩
  · rintro (⟨⟨hy, hstr⟩, hnot⟩ | ⟨⟨hqy, hyt⟩, hnot⟩)
    · refine ⟨hy, ?_⟩
      rw [invDefStrain_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ hy,
        translationStrainFun_def]
      rcases le_or_gt y q with hq | hq
      · rw [ite_eq_left hq, hstr]
      · rcases eq_or_lt_of_le (hnot hq) with rfl | ht
        · rw [ite_eq_right hq.not_ge, ite_eq_right (by linarith [hθ.2]),
            ite_eq_right (by linarith [hθ.2]), ite_eq_left le_rfl]
        · rw [ite_eq_right hq.not_ge, ite_eq_right (by linarith [hθ.2]),
            ite_eq_right (by linarith [hθ.2]), ite_eq_right ht.not_ge, hstr]
    · have hy : y ∈ Icc 0 lam := ⟨hq0.trans hqy, hyt.trans htl⟩
      refine ⟨hy, ?_⟩
      rw [invDefStrain_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ hy,
        translationStrainFun_def]
      by_cases h₁ : y ≤ q
      · rw [ite_eq_left h₁]
        exact ((mem_brokenSet_iff hlam h y).1 (hB1' ⟨hqy, by linarith⟩)).2
      · rw [ite_eq_right h₁]
        by_cases h₂ : y ≤ r + θ
        · rw [ite_eq_left h₂]
        · rw [ite_eq_right h₂]
          by_cases h₃ : y ≤ s + θ
          · rw [ite_eq_left h₃]
            have hys : y = s + θ := le_antisymm h₃ (hnot (not_le.1 h₂))
            rw [hys, add_sub_cancel_right]
            exact ((mem_brokenSet_iff hlam h s).1 (hB2' (left_mem_Icc.2 hst.le))).2
          · rw [ite_eq_right h₃, ite_eq_left hyt]

theorem crackSet_translationFamily_eq (hlam : 0 < lam) {h : BarH2 lam} {q r s t : ℝ} (hq0 : 0 ≤ q)
    (hqr : q < r) (hrs : r < s) (hst : s < t) (htl : t ≤ lam) (hB1 : Ioc q r ⊆ brokenSet hlam h)
    (hB2 : Ico s t ⊆ brokenSet hlam h) {θ : ℝ} (hθ : θ ∈ Ioo (q - r) (t - s)) :
    crackSet hlam (translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 θ) =
      crackSet hlam h := by
  have hB1' := brokenSet_Icc_of_Ioc hqr hlam hB1; have hB2' := brokenSet_Icc_of_Ico hst hlam hB2
  ext x; simp only [mem_crackSet_iff, mem_brokenSet_iff]
  constructor
  · rintro ⟨y, ⟨hy, hstr⟩, hval⟩
    rw [invDefVal_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ hy,
      translationFun_def] at hval
    rw [invDefStrain_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ hy,
      translationStrainFun_def] at hstr
    split_ifs at hval hstr with h₁ h₂ h₃ h₄
    · exact ⟨y, ⟨hy, hstr⟩, hval⟩
    · exact ⟨r, ⟨⟨by linarith, by linarith⟩,
        ((mem_brokenSet_iff hlam h r).1 (hB1' (right_mem_Icc.2 hqr.le))).2⟩, hval⟩
    · exact ⟨y - θ, ⟨⟨by linarith, by linarith⟩, hstr⟩, hval⟩
    · exact ⟨s, ⟨⟨by linarith, by linarith⟩,
        ((mem_brokenSet_iff hlam h s).1 (hB2' (left_mem_Icc.2 hst.le))).2⟩, hval⟩
    · exact ⟨y, ⟨hy, hstr⟩, hval⟩
  · rintro ⟨y, ⟨hy, hstr⟩, hval⟩
    by_cases h₁ : y ≤ q
    · refine ⟨y, ⟨hy, ?_⟩, ?_⟩
      · rw [invDefStrain_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ hy,
          translationStrainFun_def, ite_eq_left h₁, hstr]
      · rw [invDefVal_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ hy,
          translationFun_def, ite_eq_left h₁, hval]
    · by_cases h₂ : y ≤ r
      · have hrθ : r + θ ∈ Icc 0 lam := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        refine ⟨r + θ, ⟨hrθ, ?_⟩, ?_⟩
        · rw [invDefStrain_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ hrθ,
            translationStrainFun_def, ite_eq_right (by linarith [hθ.1]), ite_eq_left le_rfl]
        · rw [invDefVal_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ hrθ,
            translationFun_def, ite_eq_right (by linarith [hθ.1]), ite_eq_left le_rfl]
          exact (val_const_on_broken_Icc hlam hqr.le hB1' ⟨(not_le.1 h₁).le, h₂⟩).2.symm.trans hval
      · by_cases h₃ : y ≤ s
        · have hyθ : y + θ ∈ Icc 0 lam := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
          refine ⟨y + θ, ⟨hyθ, ?_⟩, ?_⟩
          · rw [invDefStrain_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ hyθ,
              translationStrainFun_def, ite_eq_right (by linarith [hθ.1]),
              ite_eq_right (by linarith [not_le.1 h₂]), ite_eq_left (by linarith),
              add_sub_cancel_right, hstr]
          · rw [invDefVal_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ hyθ,
              translationFun_def, ite_eq_right (by linarith [hθ.1]),
              ite_eq_right (by linarith [not_le.1 h₂]), ite_eq_left (by linarith),
              add_sub_cancel_right, hval]
        · by_cases h₄ : y ≤ t
          · have hsθ : s + θ ∈ Icc 0 lam := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
            refine ⟨s + θ, ⟨hsθ, ?_⟩, ?_⟩
            · rw [invDefStrain_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ hsθ,
                translationStrainFun_def, ite_eq_right (by linarith [hθ.1]),
                ite_eq_right (by linarith), ite_eq_left le_rfl, add_sub_cancel_right]
              exact ((mem_brokenSet_iff hlam h s).1 (hB2' (left_mem_Icc.2 hst.le))).2
            · rw [invDefVal_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ hsθ,
                translationFun_def, ite_eq_right (by linarith [hθ.1]),
                ite_eq_right (by linarith), ite_eq_left le_rfl, add_sub_cancel_right]
              exact (val_const_on_broken_Icc hlam hst.le hB2' ⟨(not_le.1 h₃).le, h₄⟩).1.symm.trans
                hval
          · refine ⟨y, ⟨hy, ?_⟩, ?_⟩
            · rw [invDefStrain_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ hy,
                translationStrainFun_def, ite_eq_right (by linarith),
                ite_eq_right (by linarith [hθ.2]), ite_eq_right (by linarith [hθ.2]),
                ite_eq_right h₄, hstr]
            · rw [invDefVal_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ hy,
                translationFun_def, ite_eq_right (by linarith),
                ite_eq_right (by linarith [hθ.2]), ite_eq_right (by linarith [hθ.2]),
                ite_eq_right h₄, hval]

theorem translationFamily_injective (hlam : 0 < lam) {h : BarH2 lam} {q r s t : ℝ} (hq0 : 0 ≤ q)
    (hqr : q < r) (hrs : r < s) (hst : s < t) (htl : t ≤ lam) (hB1 : Ioc q r ⊆ brokenSet hlam h)
    (hB2 : Ico s t ⊆ brokenSet hlam h) (hG : Ioo r s ⊆ goodSet hlam h) {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Ioo (q - r) (t - s)) (hθ₂ : θ₂ ∈ Ioo (q - r) (t - s))
    (heq : translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 θ₁ =
      translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 θ₂) : θ₁ = θ₂ := by
  have hlt_absurd : ∀ {a b : ℝ}, a ∈ Ioo (q - r) (t - s) → b ∈ Ioo (q - r) (t - s) → a < b →
      translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 a =
        translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 b → False := by
    intro a b ha hb hab heq'
    let m : ℝ := (r + a + min (r + b) (s + a)) / 2
    have hm1 : r + a < m := by
      dsimp [m]
      linarith [lt_min (show r + a < r + b by linarith) (show r + a < s + a by linarith)]
    have hm2 : m < r + b := by dsimp [m]; linarith [min_le_left (r + b) (s + a)]
    have hm3 : m < s + a := by dsimp [m]; linarith [min_le_right (r + b) (s + a)]
    have hmIcc : m ∈ Icc 0 lam := ⟨by linarith [ha.1], by linarith [hb.2]⟩
    have h1 : invDefStrain hlam (translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 a) m =
        invDefStrain hlam h (m - a) := by
      rw [invDefStrain_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 ha hmIcc,
        translationStrainFun_def, ite_eq_right (by linarith [ha.1]), ite_eq_right hm1.not_ge,
        ite_eq_left hm3.le]
    have h2 : invDefStrain hlam (translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 b) m =
        0 := by
      rw [invDefStrain_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hb hmIcc,
        translationStrainFun_def, ite_eq_right (by linarith [ha.1]), ite_eq_left hm2.le]
    rw [heq', h2] at h1
    exact ((mem_goodSet_iff hlam h (m - a)).1 (hG ⟨by linarith, by linarith⟩)).2 h1.symm
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_absurd hθ₁ hθ₂ hlt heq
  · exact hlt_absurd hθ₂ hθ₁ hgt heq.symm

/-- **Energy invariance along `T(θ)`** (`Theorem 4.3`): `E*_ε[lam, T(θ)] = E*_ε[lam, h]`. -/
theorem invEnergy_translationFamily_eq (ε : ℝ) {W_star : ℝ → ℝ} (hWs : Continuous W_star)
    (hlam : 0 < lam) {h : BarH2 lam} {q r s t : ℝ} (hq0 : 0 ≤ q) (hqr : q < r) (hrs : r < s)
    (hst : s < t) (htl : t ≤ lam) (hB1 : Ioc q r ⊆ brokenSet hlam h)
    (hB2 : Ico s t ⊆ brokenSet hlam h) {θ : ℝ} (hθ : θ ∈ Ioo (q - r) (t - s)) :
    invEnergy ε W_star hlam (translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 θ) =
      invEnergy ε W_star hlam h := by
  let Tθ := translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 θ
  let F : BarH2 lam → ℝ → ℝ := fun v y ↦ ε ^ 2 / 2 * invDefCurv v y ^ 2 +
    W_star (invDefStrain hlam v y)
  have hF_int : ∀ v : BarH2 lam, IntervalIntegrable (F v) volume 0 lam := fun v ↦
    ((intervalIntegrable_invDefCurv_sq hlam v).const_mul (ε ^ 2 / 2)).add
      ((hWs.comp (continuous_invDefStrain hlam v)).intervalIntegrable 0 lam)
  have hB1' := brokenSet_Icc_of_Ioc hqr hlam hB1; have hB2' := brokenSet_Icc_of_Ico hst hlam hB2
  have hz_h : ∀ {a b : ℝ}, a ≤ b → Icc a b ⊆ brokenSet hlam h →
      ∫ y in a..b, F h y = (b - a) * W_star 0 := fun {a b} hab hBc ↦ by
    have ha0 : 0 ≤ a := ((mem_brokenSet_iff hlam h a).1 (hBc (left_mem_Icc.2 hab))).1.1
    have hbl : b ≤ lam := ((mem_brokenSet_iff hlam h b).1 (hBc (right_mem_Icc.2 hab))).1.2
    have hc : ∫ y in a..b, F h y = ∫ y in a..b, W_star 0 := by
      refine intervalIntegral_congr_Ioo hab ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (s := Ioo a b) (t := Ioo 0 lam ∩ Icc a b)
          (fun y hy ↦ ⟨⟨ha0.trans_lt hy.1, hy.2.trans_le hbl⟩, Ioo_subset_Icc_self hy⟩)
          (ae_eq_zero_invDefCurv_of_eq_zero_on_closed hlam h isClosed_Icc
            fun y hy ↦ ((mem_brokenSet_iff hlam h y).1 (hBc hy)).2),
        ae_restrict_mem measurableSet_Ioo] with y hcy hy
      dsimp [F]; rw [hcy, Pi.zero_apply, ((mem_brokenSet_iff hlam h y).1
        (hBc (Ioo_subset_Icc_self hy))).2]; ring
    rw [hc, intervalIntegral.integral_const, smul_eq_mul]
  have hT_c := invDefCurv_translationFamily_ae hlam hq0 hqr hrs hst htl hB1 hB2 hθ
  have hT_s := fun {y : ℝ} hy ↦
    (invDefStrain_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ hy).trans
      (translationStrainFun_def hlam h q r s t θ y)
  have h_0q : ∫ y in (0 : ℝ)..q, F Tθ y = ∫ y in (0 : ℝ)..q, F h y := by
    refine intervalIntegral_congr_Ioo hq0 ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (show Ioo 0 q ⊆ Ioo 0 lam from fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩) hT_c,
      ae_restrict_mem measurableSet_Ioo] with y hcy hy
    have hyIcc : y ∈ Icc 0 lam := ⟨hy.1.le, by linarith [hy.2]⟩
    dsimp [F]; rw [hcy, ite_eq_left hy.2.le, hT_s hyIcc, ite_eq_left hy.2.le]
  have h_qr : ∫ y in q..(r + θ), F Tθ y = (r + θ - q) * W_star 0 := by
    have hc : ∫ y in q..(r + θ), F Tθ y = ∫ y in q..(r + θ), W_star 0 := by
      refine intervalIntegral_congr_Ioo (by linarith [hθ.1]) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (show Ioo q (r + θ) ⊆ Ioo 0 lam from
            fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2, hθ.2]⟩) hT_c,
        ae_restrict_mem measurableSet_Ioo] with y hcy hy
      have hyIcc : y ∈ Icc 0 lam := ⟨by linarith [hy.1], by linarith [hy.2, hθ.2]⟩
      dsimp [F]
      rw [hcy, ite_eq_right hy.1.not_ge, ite_eq_left hy.2.le,
        hT_s hyIcc, ite_eq_right hy.1.not_ge, ite_eq_left hy.2.le]
      ring
    rw [hc, intervalIntegral.integral_const, smul_eq_mul]
  have h_rs : ∫ y in (r + θ)..(s + θ), F Tθ y = ∫ y in r..s, F h y := by
    have hc : ∫ y in (r + θ)..(s + θ), F Tθ y = ∫ y in (r + θ)..(s + θ), F h (y - θ) := by
      refine intervalIntegral_congr_Ioo (by linarith [hrs]) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (show Ioo (r + θ) (s + θ) ⊆ Ioo 0 lam from
            fun y hy ↦ ⟨by linarith [hy.1, hθ.1], by linarith [hy.2, hθ.2]⟩) hT_c,
        ae_restrict_mem measurableSet_Ioo] with y hcy hy
      have hyIcc : y ∈ Icc 0 lam := ⟨by linarith [hy.1, hθ.1], by linarith [hy.2, hθ.2]⟩
      dsimp [F]
      rw [hcy, ite_eq_right (by linarith [hy.1, hθ.1]), ite_eq_right hy.1.not_ge,
        ite_eq_left hy.2.le, hT_s hyIcc, ite_eq_right (by linarith [hy.1, hθ.1]),
        ite_eq_right hy.1.not_ge, ite_eq_left hy.2.le]
    rw [hc, intervalIntegral.integral_comp_sub_right (F h) θ]
    simp only [add_sub_cancel_right]
  have h_st : ∫ y in (s + θ)..t, F Tθ y = (t - (s + θ)) * W_star 0 := by
    have hc : ∫ y in (s + θ)..t, F Tθ y = ∫ y in (s + θ)..t, W_star 0 := by
      refine intervalIntegral_congr_Ioo (by linarith [hθ.2]) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (show Ioo (s + θ) t ⊆ Ioo 0 lam from
            fun y hy ↦ ⟨by linarith [hy.1, hθ.1], by linarith [hy.2]⟩) hT_c,
        ae_restrict_mem measurableSet_Ioo] with y hcy hy
      have hyIcc : y ∈ Icc 0 lam := ⟨by linarith [hy.1, hθ.1], by linarith [hy.2]⟩
      dsimp [F]
      rw [hcy, ite_eq_right (by linarith [hy.1, hθ.1]), ite_eq_right (by linarith [hy.1]),
        ite_eq_right hy.1.not_ge, ite_eq_left hy.2.le,
        hT_s hyIcc, ite_eq_right (by linarith [hy.1, hθ.1]), ite_eq_right (by linarith [hy.1]),
        ite_eq_right hy.1.not_ge, ite_eq_left hy.2.le]
      ring
    rw [hc, intervalIntegral.integral_const, smul_eq_mul]
  have h_tl : ∫ y in t..lam, F Tθ y = ∫ y in t..lam, F h y := by
    refine intervalIntegral_congr_Ioo htl ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (show Ioo t lam ⊆ Ioo 0 lam from fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩) hT_c,
      ae_restrict_mem measurableSet_Ioo] with y hcy hy
    have hyIcc : y ∈ Icc 0 lam := ⟨by linarith [hy.1], hy.2.le⟩
    dsimp [F]
    rw [hcy, ite_eq_right (by linarith [hy.1]), ite_eq_right (by linarith [hy.1, hθ.2]),
      ite_eq_right (by linarith [hy.1, hθ.2]), ite_eq_right hy.1.not_ge,
      hT_s hyIcc, ite_eq_right (by linarith [hy.1]), ite_eq_right (by linarith [hy.1, hθ.2]),
      ite_eq_right (by linarith [hy.1, hθ.2]), ite_eq_right hy.1.not_ge]
  have hspT := intervalIntegral_split5 q (r + θ) (s + θ) t hq0 (by linarith [hθ.1])
    (by linarith [hrs]) (by linarith [hθ.2]) htl (hF_int Tθ)
  have hsph := intervalIntegral_split5 q r s t hq0 hqr.le hrs.le hst.le htl (hF_int h)
  have h_qr_h := hz_h hqr.le hB1'
  have h_st_h := hz_h hst.le hB2'
  rw [invEnergy_def, invEnergy_def]
  change ∫ y in (0 : ℝ)..lam, F Tθ y = ∫ y in (0 : ℝ)..lam, F h y
  linarith

end TranslationFamily

end Papers.arxiv_2512_04479

end
