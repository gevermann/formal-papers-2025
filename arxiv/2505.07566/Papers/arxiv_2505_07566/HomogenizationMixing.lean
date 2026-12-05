module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josselin Garnier, Laure Giovangigli,
   Quentin Goepfert, Pierre Millien, "Probing the speckle to estimate the effective speed of
   sound, a first step towards quantitative ultrasound imaging", arXiv:2505.07566,
   https://arxiv.org/abs/2505.07566. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SpatialMixing

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Weighted Spatial-Mixing Second-Moment Estimate

Proves the $L^\infty \times L^p \times L^2$ weighted multiscale double-integral second-moment bound
for spatially $\alpha$-mixing random media used in the 3D large-domain homogenization estimate of
Garnier--Giovangigli--Goepfert--Millien (`arXiv:2505.07566`, Appendix B, under standard Lean
axioms).

## Main declarations

* `isSpatialAlphaMixing_sub_const`: subtracting a deterministic constant preserves spatial
  $\alpha$-mixing.
* `integral_sq_double_integral_mul_bdd_le`: weighted multiscale double-integral variance bound on
  $D \times D$ extending `ProbabilityTheory.integral_sq_double_integral_le_of_spatialMixing` to a
  bounded weight $v_1 \in L^\infty(D)$ in the outer spatial variable.

## Source correspondence

Corresponds to the $L^{p'}$--$L^p$ pairing step in Appendix B (`\label{prop:homolargedomain}`,
L1329--1354) of `article_amsart.tex`.
-/

public section
noncomputable section
namespace Papers.arxiv_2505_07566
open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Pointwise

private lemma fieldSigma_sub_const {E Ω : Type*} (X : E → Ω → ℝ) (c : ℝ) (S : Set E) :
    fieldSigma (fun x ω ↦ X x ω - c) S = fieldSigma X S := by
  rw [fieldSigma_def, fieldSigma_def]
  refine iSup_congr fun x ↦ iSup_congr fun _ ↦ ?_
  have h1 : (fun ω ↦ X x ω - c) = (fun r : ℝ ↦ r - c) ∘ X x := rfl
  have h2 : X x = (fun r : ℝ ↦ r + c) ∘ (fun ω ↦ X x ω - c) := by ext ω; simp
  refine le_antisymm ?_ ?_
  · rw [h1, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_id.sub_const c).comap_le
  · conv_lhs => rw [h2, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_id.add_const c).comap_le

/-- Subtracting a deterministic constant preserves spatial $\alpha$-mixing. -/
theorem isSpatialAlphaMixing_sub_const {E Ω : Type*} [PseudoMetricSpace E] [MeasurableSpace Ω]
    {X : E → Ω → ℝ} {P : Measure Ω} {φ : ℝ → ℝ} (c : ℝ) (hmix : IsSpatialAlphaMixing X P φ) :
    IsSpatialAlphaMixing (fun x ω ↦ X x ω - c) P φ := by
  rw [isSpatialAlphaMixing_iff] at hmix ⊢
  intro A B r hr
  rw [fieldSigma_sub_const, fieldSigma_sub_const]
  exact hmix A B r hr

private lemma lintegral_mul_le_eLpNorm_mul_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p p' : ℝ} (hpp' : p.HolderConjugate p') {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, f x * g x ∂μ ≤ eLpNorm f (ENNReal.ofReal p) μ * eLpNorm g (ENNReal.ofReal p') μ := by
  have _ : (ENNReal.ofReal p).HolderTriple (ENNReal.ofReal p') 1 := hpp'.ennrealOfReal
  have heq : ∫⁻ x, f x * g x ∂μ = eLpNorm (f * g) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hf.mul hg).aestronglyMeasurable]
    exact lintegral_congr fun x ↦ (eNorm_eq_self _).symm
  rw [heq]
  exact eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal hf.aestronglyMeasurable hg.aestronglyMeasurable

private lemma measurePreserving_sub_left_vol {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ y - x) volume volume := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ y - x) = (fun x ↦ y + x) ∘ Neg.neg := by
    ext x; simp [sub_eq_add_neg]
  rw [heq]
  exact (measurePreserving_add_left volume y).comp (Measure.measurePreserving_neg volume)

private lemma lintegral_sub_holder_aux {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_meas : MeasurableSet D)
    (hD_bdd : Bornology.IsBounded D) {p p' : ℝ} (hpp' : p.HolderConjugate p')
    {K : EuclideanSpace ℝ (Fin d) → ℂ} (hK : AEStronglyMeasurable K (volume.restrict (D - D)))
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hΨ : Measurable Ψ)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ₁ : MeasurePreserving φ₁ volume volume) (hφ₂ : MeasurePreserving φ₂ volume volume)
    (hmap : ∀ x ∈ D, φ₁ x ∈ D - D) :
    (∫⁻ x in D, ‖K (φ₁ x)‖ₑ * Ψ (φ₂ x)) ≤
      eLpNorm K (ENNReal.ofReal p) (volume.restrict (D - D)) *
        eLpNorm Ψ (ENNReal.ofReal p') volume := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let T : Set E := toMeasurable μ (D - D)
  have hT_meas : MeasurableSet T := measurableSet_toMeasurable μ (D - D)
  have hT_res : μ.restrict T = μ.restrict (D - D) :=
    Measure.restrict_toMeasurable (hD_bdd.sub hD_bdd).measure_lt_top.ne
  let kT : E → ℝ≥0∞ := T.indicator fun z ↦ ‖K z‖ₑ
  have hkT_aem : AEMeasurable kT μ := by
    rw [aemeasurable_indicator_iff hT_meas, hT_res]; exact hK.eNorm
  have hdom : (∫⁻ x in D, ‖K (φ₁ x)‖ₑ * Ψ (φ₂ x)) ≤
      ∫⁻ x : E, (kT ∘ φ₁) x * (Ψ ∘ φ₂) x ∂μ := by
    rw [← lintegral_indicator hD_meas]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ D
    · dsimp only [Function.comp_apply, kT]
      rw [indicator_of_mem hx, indicator_of_mem (subset_toMeasurable μ (D - D) (hmap x hx))]
    · simp [hx]
  have heq_f : eLpNorm (kT ∘ φ₁) (ENNReal.ofReal p) μ =
      eLpNorm K (ENNReal.ofReal p) (μ.restrict (D - D)) := by
    rw [eLpNorm_comp_measurePreserving hkT_aem.aestronglyMeasurable hφ₁,
      eLpNorm_indicator_eq_eLpNorm_restrict hT_meas.nullMeasurableSet, hT_res, eLpNorm_eNorm K hK]
  exact hdom.trans
    ((lintegral_mul_le_eLpNorm_mul_eLpNorm hpp'
      (hkT_aem.comp_quasiMeasurePreserving hφ₁.quasiMeasurePreserving)
      (hΨ.comp hφ₂.measurable).aemeasurable).trans_eq
      (by rw [heq_f, eLpNorm_comp_measurePreserving hΨ.aestronglyMeasurable hφ₂]))

private lemma lintegral_enorm_sq_le_vol_mul_lintegral_sq {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : AEStronglyMeasurable u (volume.restrict D)) :
    (∫⁻ x in D, ‖u x‖ₑ) ^ 2 ≤ volume D * ∫⁻ x in D, ‖u x‖ₑ ^ (2 : ℝ) := by
  let μD := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict D
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hu
  rw [show (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num,
    Measure.restrict_apply_univ] at hle
  have h2 : eLpNorm u 2 μD ^ (2 : ℝ) = ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μD := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hu,
      show (2 : ℝ≥0∞).toReal = 2 by norm_num, ← ENNReal.rpow_mul,
      one_div_mul_cancel (by positivity), ENNReal.rpow_one]
  calc (∫⁻ x, ‖u x‖ₑ ∂μD) ^ 2
      = (eLpNorm u 1 μD) ^ (2 : ℝ) := by rw [← eLpNorm_one_eq_lintegral_eNorm hu, ENNReal.rpow_two]
    _ ≤ (eLpNorm u 2 μD * volume D ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow hle (by positivity)
    _ = volume D * ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μD := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), h2, ← ENNReal.rpow_mul,
          one_div_mul_cancel (by positivity), ENNReal.rpow_one, mul_comm]

private lemma ennreal_two_mul_le_sq_add_sq (a b : ℝ≥0∞) :
    2 * (a * b) ≤ a ^ (2 : ℝ) + b ^ (2 : ℝ) := by
  rw [ENNReal.rpow_two, ENNReal.rpow_two]
  rcases le_total a b with hle | hle <;> obtain ⟨d, rfl⟩ := exists_add_of_le hle
  · calc 2 * (a * (a + d)) = a ^ 2 + (a ^ 2 + 2 * a * d) := by ring
      _ ≤ a ^ 2 + (a ^ 2 + 2 * a * d + d ^ 2) := add_le_add_right le_self_add _
      _ = a ^ 2 + (a + d) ^ 2 := by ring
  · calc 2 * ((b + d) * b) = (b ^ 2 + 2 * b * d) + b ^ 2 := by ring
      _ ≤ (b ^ 2 + 2 * b * d + d ^ 2) + b ^ 2 := add_le_add_left le_self_add _
      _ = (b + d) ^ 2 + b ^ 2 := by ring

private lemma lintegral_pairing_bounds {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_meas : MeasurableSet D)
    (hD_bdd : Bornology.IsBounded D) {p p' : ℝ} (hpp' : p.HolderConjugate p')
    {K : EuclideanSpace ℝ (Fin d) → ℂ}
    (hK_lp : MemLp K (ENNReal.ofReal p) (volume.restrict (D - D)))
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu_l2 : MemLp u 2 (volume.restrict D))
    {Ψε : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hΨε_meas : Measurable Ψε)
    (hΨε_symm : ∀ z, Ψε (-z) = Ψε z)
    (hΨε_lt : eLpNorm Ψε (ENNReal.ofReal p') volume < ∞) :
    let μD : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict D
    let ν := μD.prod μD
    let A : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ := fun z ↦ K (z.1 - z.2) * u z.2
    let Cε := eLpNorm K (ENNReal.ofReal p) (volume.restrict (D - D)) *
      eLpNorm Ψε (ENNReal.ofReal p') volume
    let B := volume D * (∫⁻ x in D, ‖u x‖ₑ ^ (2 : ℝ)) * Cε ^ 2
    (∫⁻ w, ‖A w.1‖ₑ * ‖A w.2‖ₑ * (Ψε (w.1.1 - w.1.2) * Ψε (w.2.1 - w.2.2)) ∂(ν.prod ν) ≤ B) ∧
    (∫⁻ w, ‖A w.1‖ₑ * ‖A w.2‖ₑ * (Ψε (w.1.1 - w.2.1) * Ψε (w.1.2 - w.2.2)) ∂(ν.prod ν) ≤ B) ∧
    (∫⁻ w, ‖A w.1‖ₑ * ‖A w.2‖ₑ * (Ψε (w.1.1 - w.2.2) * Ψε (w.1.2 - w.2.1)) ∂(ν.prod ν) ≤ B) := by
  intro μD ν A Cε B
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  have hν_eq : (μ.prod μ).restrict (D ×ˢ D) = ν := (Measure.prod_restrict D D).symm
  have _ : IsFiniteMeasure μD := isFiniteMeasure_restrict.mpr hD_bdd.measure_lt_top.ne
  let T : Set E := toMeasurable μ (D - D)
  have hT_meas : MeasurableSet T := measurableSet_toMeasurable μ (D - D)
  have hDD_sub : D - D ⊆ T := subset_toMeasurable μ (D - D)
  have hT_res : μ.restrict T = μ.restrict (D - D) :=
    Measure.restrict_toMeasurable (hD_bdd.sub hD_bdd).measure_lt_top.ne
  let KT : E → ℂ := T.indicator K
  have hKT_aesm : AEStronglyMeasurable KT μ := by
    rw [aestronglyMeasurable_indicator_iff hT_meas, hT_res]; exact hK_lp.aestronglyMeasurable
  have hae_ν : ∀ᵐ z ∂ν, z ∈ D ×ˢ D := by
    rw [← hν_eq]; exact ae_restrict_mem (hD_meas.prod hD_meas)
  have hKT_aem_ν : AEMeasurable (fun z : E × E ↦ ‖K (z.1 - z.2)‖ₑ) ν := by
    have hsub : AEStronglyMeasurable (fun z : E × E ↦ KT (z.1 - z.2)) ν :=
      (hKT_aesm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ)).mono_measure
        (by rw [← hν_eq]; exact Measure.restrict_le_self)
    refine hsub.eNorm.congr ?_
    filter_upwards [hae_ν] with z hz
    simp only [KT, indicator_of_mem (hDD_sub (sub_mem_sub hz.1 hz.2))]
  have hA_enorm_aem : AEMeasurable (fun z : E × E ↦ ‖A z‖ₑ) ν := by
    rw [show (fun z : E × E ↦ ‖A z‖ₑ) = fun z ↦ ‖K (z.1 - z.2)‖ₑ * ‖u z.2‖ₑ from
      funext fun z ↦ by simp [A]]
    exact hKT_aem_ν.mul hu_l2.aestronglyMeasurable.eNorm.comp_snd
  have hk_right_aem : ∀ y ∈ D, AEMeasurable (fun x : E ↦ ‖K (x - y)‖ₑ) μD := fun y hy ↦
    ((hKT_aesm.comp_quasiMeasurePreserving
      (measurePreserving_sub_right μ y).quasiMeasurePreserving).mono_measure
        Measure.restrict_le_self).eNorm.congr (by
          filter_upwards [ae_restrict_mem hD_meas] with x hx
          simp [KT, indicator_of_mem (hDD_sub (sub_mem_sub hx hy))])
  have hk_left_aem : ∀ y ∈ D, AEMeasurable (fun x : E ↦ ‖K (y - x)‖ₑ) μD := fun y hy ↦
    ((hKT_aesm.comp_quasiMeasurePreserving
      (measurePreserving_sub_left_vol y).quasiMeasurePreserving).mono_measure
        Measure.restrict_le_self).eNorm.congr (by
          filter_upwards [ae_restrict_mem hD_meas] with x hx
          simp [KT, indicator_of_mem (hDD_sub (sub_mem_sub hy hx))])
  have hCε_lt : Cε < ∞ := ENNReal.mul_lt_top hK_lp.eLpNorm_lt_top hΨε_lt
  have hIU_sq : (∫⁻ x in D, ‖u x‖ₑ) ^ 2 ≤ μ D * ∫⁻ x in D, ‖u x‖ₑ ^ (2 : ℝ) :=
    lintegral_enorm_sq_le_vol_mul_lintegral_sq hu_l2.aestronglyMeasurable
  have hright_holder : ∀ {y : E} (hy : y ∈ D) (w : E),
      (∫⁻ x in D, ‖K (x - y)‖ₑ * Ψε (x - w)) ≤ Cε := fun {y} hy w ↦
    lintegral_sub_holder_aux hD_meas hD_bdd hpp' hK_lp.aestronglyMeasurable hΨε_meas
      (measurePreserving_sub_right μ y) (measurePreserving_sub_right μ w)
      fun _ hx ↦ sub_mem_sub hx hy
  have hleft_holder : ∀ {y : E} (hy : y ∈ D) (w : E),
      (∫⁻ x in D, ‖K (y - x)‖ₑ * Ψε (w - x)) ≤ Cε := fun {y} hy w ↦
    lintegral_sub_holder_aux hD_meas hD_bdd hpp' hK_lp.aestronglyMeasurable hΨε_meas
      (measurePreserving_sub_left_vol y) (measurePreserving_sub_left_vol w)
      fun _ hx ↦ sub_mem_sub hy hx
  have hS₁ : ∫⁻ w, ‖A w.1‖ₑ * ‖A w.2‖ₑ *
      (Ψε (w.1.1 - w.1.2) * Ψε (w.2.1 - w.2.2)) ∂(ν.prod ν) ≤ B := by
    have hf1 : AEMeasurable (fun z : E × E ↦ ‖A z‖ₑ * Ψε (z.1 - z.2)) ν :=
      hA_enorm_aem.mul (hΨε_meas.comp (measurable_fst.sub measurable_snd)).aemeasurable
    rw [show (fun w : (E × E) × (E × E) ↦ ‖A w.1‖ₑ * ‖A w.2‖ₑ *
        (Ψε (w.1.1 - w.1.2) * Ψε (w.2.1 - w.2.2))) =
        fun w ↦ (‖A w.1‖ₑ * Ψε (w.1.1 - w.1.2)) * (‖A w.2‖ₑ * Ψε (w.2.1 - w.2.2)) from
      funext fun _ ↦ by ring, lintegral_prod_mul hf1 hf1, ← sq]
    have h1 : ∫⁻ z, ‖A z‖ₑ * Ψε (z.1 - z.2) ∂ν ≤ (∫⁻ x in D, ‖u x‖ₑ) * Cε := by
      rw [lintegral_prod_symm _ hf1]
      refine (lintegral_mono_ae ?_).trans_eq (lintegral_mul_const' _ _ hCε_lt.ne)
      filter_upwards [ae_restrict_mem hD_meas] with x₂ hx₂
      rw [show (fun x₁ : E ↦ ‖A (x₁, x₂)‖ₑ * Ψε (x₁ - x₂)) =
          fun x₁ ↦ ‖u x₂‖ₑ * (‖K (x₁ - x₂)‖ₑ * Ψε (x₁ - x₂)) from
        funext fun _ ↦ by simp only [A, eNorm_mul]; ring, lintegral_const_mul' _ _ eNorm_ne_top]
      exact mul_le_mul_of_nonneg_left (hright_holder hx₂ x₂) zero_le
    exact (pow_le_pow_left' h1 2).trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hIU_sq zero_le)
  have hS₂ : ∫⁻ w, ‖A w.1‖ₑ * ‖A w.2‖ₑ *
      (Ψε (w.1.1 - w.2.1) * Ψε (w.1.2 - w.2.2)) ∂(ν.prod ν) ≤ B := by
    let Q₁ : (E × E) × (E × E) → ℝ≥0∞ := fun w ↦
      ‖K (w.1.1 - w.1.2)‖ₑ * ‖K (w.2.1 - w.2.2)‖ₑ * (‖u w.1.2‖ₑ ^ (2 : ℝ)) *
        (Ψε (w.1.1 - w.2.1) * Ψε (w.1.2 - w.2.2))
    let Q₂ : (E × E) × (E × E) → ℝ≥0∞ := fun w ↦
      ‖K (w.1.1 - w.1.2)‖ₑ * ‖K (w.2.1 - w.2.2)‖ₑ * (‖u w.2.2‖ₑ ^ (2 : ℝ)) *
        (Ψε (w.1.1 - w.2.1) * Ψε (w.1.2 - w.2.2))
    have hQ₁_aem : AEMeasurable Q₁ (ν.prod ν) :=
      (((hKT_aem_ν.comp_fst.mul hKT_aem_ν.comp_snd).mul
        ((hu_l2.aestronglyMeasurable.eNorm.pow_const 2).comp_snd.comp_fst)).mul
        (((hΨε_meas.comp ((measurable_fst.comp measurable_fst).sub
          (measurable_fst.comp measurable_snd))).mul
          (hΨε_meas.comp ((measurable_snd.comp measurable_fst).sub
            (measurable_snd.comp measurable_snd)))).aemeasurable))
    have hQ₁_le : ∫⁻ w, Q₁ w ∂(ν.prod ν) ≤ B := by
      rw [lintegral_prod _ hQ₁_aem]
      have hinner : ∀ᵐ z₁ ∂ν, (∫⁻ z₂, Q₁ (z₁, z₂) ∂ν) ≤
          ‖u z₁.2‖ₑ ^ (2 : ℝ) * ‖K (z₁.1 - z₁.2)‖ₑ * Cε * ∫⁻ x₃ in D, Ψε (z₁.1 - x₃) ∂μ := by
        filter_upwards [hae_ν] with z₁ _
        have hz₂ : AEMeasurable (fun z₂ : E × E ↦ Q₁ (z₁, z₂)) ν := by
          dsimp only [Q₁]
          refine ((aemeasurable_const.mul hKT_aem_ν).mul aemeasurable_const).mul ?_
          exact ((hΨε_meas.comp ((measurable_const_sub z₁.1).comp measurable_fst)).mul
            (hΨε_meas.comp ((measurable_const_sub z₁.2).comp measurable_snd))).aemeasurable
        rw [lintegral_prod _ hz₂]
        refine (lintegral_mono_ae ?_).trans_eq
          (lintegral_const_mul'' _ (hΨε_meas.comp (measurable_const_sub z₁.1)).aemeasurable)
        filter_upwards [ae_restrict_mem hD_meas] with x₃ hx₃
        have hx₄_aem : AEMeasurable (fun x₄ : E ↦ ‖K (x₃ - x₄)‖ₑ * Ψε (z₁.2 - x₄)) μD :=
          (hk_left_aem x₃ hx₃).mul (hΨε_meas.comp (measurable_const_sub z₁.2)).aemeasurable
        rw [show (fun x₄ : E ↦ Q₁ (z₁, (x₃, x₄))) = fun x₄ ↦
            (‖u z₁.2‖ₑ ^ (2 : ℝ) * ‖K (z₁.1 - z₁.2)‖ₑ * Ψε (z₁.1 - x₃)) *
              (‖K (x₃ - x₄)‖ₑ * Ψε (z₁.2 - x₄)) from funext fun _ ↦ by simp only [Q₁]; ring,
          lintegral_const_mul'' _ hx₄_aem]
        exact (mul_le_mul_of_nonneg_left (hleft_holder hx₃ z₁.2) zero_le).trans_eq (by ring)
      have houter : AEMeasurable (fun z₁ : E × E ↦
          ‖u z₁.2‖ₑ ^ (2 : ℝ) * ‖K (z₁.1 - z₁.2)‖ₑ * Cε * ∫⁻ x₃ in D, Ψε (z₁.1 - x₃) ∂μ) ν :=
        (((hu_l2.aestronglyMeasurable.eNorm.pow_const 2).comp_snd.mul hKT_aem_ν).mul
          aemeasurable_const).mul
          ((hΨε_meas.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'.comp
            measurable_fst).aemeasurable
      refine (lintegral_mono_ae hinner).trans ?_
      rw [lintegral_prod_symm _ houter]
      have hx₂_le : ∀ᵐ x₂ ∂μD, (∫⁻ x₁, ‖u x₂‖ₑ ^ (2 : ℝ) * ‖K (x₁ - x₂)‖ₑ * Cε *
          (∫⁻ x₃ in D, Ψε (x₁ - x₃) ∂μ) ∂μD) ≤ ‖u x₂‖ₑ ^ (2 : ℝ) * (μ D * Cε ^ 2) := by
        filter_upwards [ae_restrict_mem hD_meas] with x₂ hx₂
        have hjoint : AEMeasurable (fun q : E × E ↦ ‖K (q.1 - x₂)‖ₑ * Ψε (q.1 - q.2))
            (μD.prod μD) :=
          (hk_right_aem x₂ hx₂).comp_fst.mul
            (hΨε_meas.comp (measurable_fst.sub measurable_snd)).aemeasurable
        have hton : (∫⁻ x₁, ‖u x₂‖ₑ ^ (2 : ℝ) * ‖K (x₁ - x₂)‖ₑ * Cε *
              (∫⁻ x₃ in D, Ψε (x₁ - x₃) ∂μ) ∂μD) =
            (‖u x₂‖ₑ ^ (2 : ℝ) * Cε) *
              ∫⁻ x₃ in D, (∫⁻ x₁ in D, ‖K (x₁ - x₂)‖ₑ * Ψε (x₁ - x₃) ∂μ) ∂μ := by
          rw [show (fun x₁ : E ↦ ‖u x₂‖ₑ ^ (2 : ℝ) * ‖K (x₁ - x₂)‖ₑ * Cε *
                (∫⁻ x₃ in D, Ψε (x₁ - x₃) ∂μ)) =
              fun x₁ ↦ (‖u x₂‖ₑ ^ (2 : ℝ) * Cε) * ∫⁻ x₃, ‖K (x₁ - x₂)‖ₑ * Ψε (x₁ - x₃) ∂μD from
            funext fun x₁ ↦ by rw [lintegral_const_mul' _ _ eNorm_ne_top]; ring,
            lintegral_const_mul'' _ hjoint.lintegral_prod_right',
            ← lintegral_prod _ hjoint, lintegral_prod_symm _ hjoint]
        rw [hton]
        have hx₃_b : (∫⁻ x₃ in D, (∫⁻ x₁ in D, ‖K (x₁ - x₂)‖ₑ * Ψε (x₁ - x₃) ∂μ) ∂μ) ≤
            μ D * Cε :=
          (lintegral_mono fun x₃ ↦ hright_holder hx₂ x₃).trans_eq
            (by rw [lintegral_const, Measure.restrict_apply_univ, mul_comm])
        exact (mul_le_mul_of_nonneg_left hx₃_b zero_le).trans_eq (by ring)
      refine (lintegral_mono_ae hx₂_le).trans_eq ?_
      rw [lintegral_mul_const'' _ (hu_l2.aestronglyMeasurable.eNorm.pow_const 2)]
      dsimp only [B]; ring
    have hQ₂_eq : ∫⁻ w, Q₂ w ∂(ν.prod ν) = ∫⁻ w, Q₁ w ∂(ν.prod ν) := by
      rw [← (Measure.measurePreserving_swap (μ := ν) (ν := ν)).lintegral_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding]
      refine lintegral_congr fun w ↦ ?_
      simp only [Prod.swap, Q₂, Q₁,
        show Ψε (w.2.1 - w.1.1) = Ψε (w.1.1 - w.2.1) by rw [← neg_sub w.1.1, hΨε_symm],
        show Ψε (w.2.2 - w.1.2) = Ψε (w.1.2 - w.2.2) by rw [← neg_sub w.1.2, hΨε_symm]]; ring
    have h2le : ∀ w, 2 * (‖A w.1‖ₑ * ‖A w.2‖ₑ * (Ψε (w.1.1 - w.2.1) * Ψε (w.1.2 - w.2.2))) ≤
        Q₁ w + Q₂ w := fun w ↦ by
      rw [show 2 * (‖A w.1‖ₑ * ‖A w.2‖ₑ * (Ψε (w.1.1 - w.2.1) * Ψε (w.1.2 - w.2.2))) =
          (‖K (w.1.1 - w.1.2)‖ₑ * ‖K (w.2.1 - w.2.2)‖ₑ *
            (Ψε (w.1.1 - w.2.1) * Ψε (w.1.2 - w.2.2))) * (2 * (‖u w.1.2‖ₑ * ‖u w.2.2‖ₑ)) by
          simp only [A, eNorm_mul]; ring,
        show Q₁ w + Q₂ w = (‖K (w.1.1 - w.1.2)‖ₑ * ‖K (w.2.1 - w.2.2)‖ₑ *
          (Ψε (w.1.1 - w.2.1) * Ψε (w.1.2 - w.2.2))) *
          (‖u w.1.2‖ₑ ^ (2 : ℝ) + ‖u w.2.2‖ₑ ^ (2 : ℝ)) by simp only [Q₁, Q₂]; ring]
      exact mul_le_mul_of_nonneg_left (ennreal_two_mul_le_sq_add_sq _ _) zero_le
    refine (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp ?_
    rw [← lintegral_const_mul' 2 _ (by simp)]
    calc _ ≤ ∫⁻ w, Q₁ w + Q₂ w ∂(ν.prod ν) := lintegral_mono h2le
      _ = 2 * ∫⁻ w, Q₁ w ∂(ν.prod ν) := by rw [lintegral_add_left' hQ₁_aem, hQ₂_eq, two_mul]
      _ ≤ 2 * B := mul_le_mul_of_nonneg_left hQ₁_le zero_le
  have hS₃ : ∫⁻ w, ‖A w.1‖ₑ * ‖A w.2‖ₑ *
      (Ψε (w.1.1 - w.2.2) * Ψε (w.1.2 - w.2.1)) ∂(ν.prod ν) ≤ B := by
    have hS₃_aem : AEMeasurable (fun w : (E × E) × (E × E) ↦
        ‖A w.1‖ₑ * ‖A w.2‖ₑ * (Ψε (w.1.1 - w.2.2) * Ψε (w.1.2 - w.2.1))) (ν.prod ν) :=
      (hA_enorm_aem.comp_fst.mul hA_enorm_aem.comp_snd).mul
        (((hΨε_meas.comp ((measurable_fst.comp measurable_fst).sub
          (measurable_snd.comp measurable_snd))).mul
          (hΨε_meas.comp ((measurable_snd.comp measurable_fst).sub
            (measurable_fst.comp measurable_snd)))).aemeasurable)
    rw [lintegral_prod_symm _ hS₃_aem]
    have hz₂_le : ∀ᵐ z₂ ∂ν, (∫⁻ z₁, ‖A z₁‖ₑ * ‖A z₂‖ₑ *
        (Ψε (z₁.1 - z₂.2) * Ψε (z₁.2 - z₂.1)) ∂ν) ≤
        ‖A z₂‖ₑ * Cε * ∫⁻ x₂ in D, ‖u x₂‖ₑ * Ψε (x₂ - z₂.1) ∂μ := by
      filter_upwards [hae_ν] with z₂ _
      have hz₁ : AEMeasurable (fun z₁ : E × E ↦
          ‖A z₁‖ₑ * ‖A z₂‖ₑ * (Ψε (z₁.1 - z₂.2) * Ψε (z₁.2 - z₂.1))) ν :=
        (hA_enorm_aem.mul aemeasurable_const).mul
          (((hΨε_meas.comp ((measurable_sub_const z₂.2).comp measurable_fst)).mul
            (hΨε_meas.comp ((measurable_sub_const z₂.1).comp measurable_snd))).aemeasurable)
      rw [lintegral_prod_symm _ hz₁]
      refine (lintegral_mono_ae ?_).trans_eq (lintegral_const_mul'' _
        (hu_l2.aestronglyMeasurable.eNorm.mul
          (hΨε_meas.comp (measurable_sub_const z₂.1)).aemeasurable))
      filter_upwards [ae_restrict_mem hD_meas] with x₂ hx₂
      have hx₁_aem : AEMeasurable (fun x₁ : E ↦ ‖K (x₁ - x₂)‖ₑ * Ψε (x₁ - z₂.2)) μD :=
        (hk_right_aem x₂ hx₂).mul (hΨε_meas.comp (measurable_sub_const z₂.2)).aemeasurable
      rw [show (fun x₁ : E ↦ ‖A (x₁, x₂)‖ₑ * ‖A z₂‖ₑ * (Ψε (x₁ - z₂.2) * Ψε (x₂ - z₂.1))) =
          fun x₁ ↦ (‖A z₂‖ₑ * ‖u x₂‖ₑ * Ψε (x₂ - z₂.1)) * (‖K (x₁ - x₂)‖ₑ * Ψε (x₁ - z₂.2)) from
        funext fun _ ↦ by simp only [A, eNorm_mul]; ring, lintegral_const_mul'' _ hx₁_aem]
      exact (mul_le_mul_of_nonneg_left (hright_holder hx₂ z₂.2) zero_le).trans_eq (by ring)
    refine (lintegral_mono_ae hz₂_le).trans ?_
    have houter : AEMeasurable (fun z₂ : E × E ↦
        ‖A z₂‖ₑ * Cε * ∫⁻ x₂ in D, ‖u x₂‖ₑ * Ψε (x₂ - z₂.1) ∂μ) ν := by
      have hint : AEMeasurable (fun x₃ : E ↦ ∫⁻ x₂, ‖u x₂‖ₑ * Ψε (x₂ - x₃) ∂μD) μD :=
        (hu_l2.aestronglyMeasurable.eNorm.comp_fst.mul
          (hΨε_meas.comp (measurable_fst.sub measurable_snd)).aemeasurable).lintegral_prod_left'
      exact (hA_enorm_aem.mul aemeasurable_const).mul hint.comp_fst
    rw [lintegral_prod_symm _ houter]
    have hx₄_le : ∀ᵐ x₄ ∂μD, (∫⁻ x₃, ‖A (x₃, x₄)‖ₑ * Cε *
        (∫⁻ x₂ in D, ‖u x₂‖ₑ * Ψε (x₂ - x₃) ∂μ) ∂μD) ≤
        ‖u x₄‖ₑ * ((∫⁻ x₂ in D, ‖u x₂‖ₑ) * Cε ^ 2) := by
      filter_upwards [ae_restrict_mem hD_meas] with x₄ hx₄
      have hjoint : AEMeasurable (fun q : E × E ↦
          ‖u q.2‖ₑ * (‖K (q.1 - x₄)‖ₑ * Ψε (q.2 - q.1))) (μD.prod μD) :=
        hu_l2.aestronglyMeasurable.eNorm.comp_snd.mul
          ((hk_right_aem x₄ hx₄).comp_fst.mul
            (hΨε_meas.comp (measurable_snd.sub measurable_fst)).aemeasurable)
      have hton : (∫⁻ x₃, ‖A (x₃, x₄)‖ₑ * Cε * (∫⁻ x₂ in D, ‖u x₂‖ₑ * Ψε (x₂ - x₃) ∂μ) ∂μD) =
          (‖u x₄‖ₑ * Cε) *
            ∫⁻ x₂ in D, ‖u x₂‖ₑ * (∫⁻ x₃ in D, ‖K (x₃ - x₄)‖ₑ * Ψε (x₂ - x₃) ∂μ) ∂μ := by
        rw [show (fun x₃ : E ↦ ‖A (x₃, x₄)‖ₑ * Cε * (∫⁻ x₂ in D, ‖u x₂‖ₑ * Ψε (x₂ - x₃) ∂μ)) =
            fun x₃ ↦ (‖u x₄‖ₑ * Cε) * ∫⁻ x₂, ‖u x₂‖ₑ * (‖K (x₃ - x₄)‖ₑ * Ψε (x₂ - x₃)) ∂μD from
          funext fun x₃ ↦ by
            rw [show (fun x₂ : E ↦ ‖u x₂‖ₑ * (‖K (x₃ - x₄)‖ₑ * Ψε (x₂ - x₃))) =
                fun x₂ ↦ ‖K (x₃ - x₄)‖ₑ * (‖u x₂‖ₑ * Ψε (x₂ - x₃)) from funext fun _ ↦ by ring,
              lintegral_const_mul' _ _ eNorm_ne_top]
            simp only [A, eNorm_mul]; ring,
          lintegral_const_mul'' _ hjoint.lintegral_prod_right',
          ← lintegral_prod _ hjoint, lintegral_prod_symm _ hjoint]
        congr 1
        exact lintegral_congr fun _ ↦ by dsimp only; exact lintegral_const_mul' _ _ eNorm_ne_top
      rw [hton]
      have hx₂_b : (∫⁻ x₂ in D, ‖u x₂‖ₑ * (∫⁻ x₃ in D, ‖K (x₃ - x₄)‖ₑ * Ψε (x₂ - x₃) ∂μ) ∂μ) ≤
          (∫⁻ x₂ in D, ‖u x₂‖ₑ) * Cε := by
        refine (lintegral_mono fun x₂ ↦ mul_le_mul_of_nonneg_left ?_ zero_le).trans_eq
          (lintegral_mul_const' _ _ hCε_lt.ne)
        rw [show (fun x₃ : E ↦ ‖K (x₃ - x₄)‖ₑ * Ψε (x₂ - x₃)) =
            fun x₃ ↦ ‖K (x₃ - x₄)‖ₑ * Ψε (x₃ - x₂) from
          funext fun x₃ ↦ by rw [← neg_sub x₃ x₂, hΨε_symm]]
        exact hright_holder hx₄ x₂
      exact (mul_le_mul_of_nonneg_left hx₂_b zero_le).trans_eq (by ring)
    have hconst_lt : (∫⁻ x₂ in D, ‖u x₂‖ₑ) * Cε ^ 2 < ∞ :=
      ENNReal.mul_lt_top (hu_l2.integrable one_le_two).2 (ENNReal.pow_lt_top hCε_lt)
    refine (lintegral_mono_ae hx₄_le).trans ?_
    rw [lintegral_mul_const' _ _ hconst_lt.ne,
      show (∫⁻ x₄ in D, ‖u x₄‖ₑ) * ((∫⁻ x₂ in D, ‖u x₂‖ₑ) * Cε ^ 2) =
        (∫⁻ x in D, ‖u x‖ₑ) ^ 2 * Cε ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hIU_sq zero_le
  exact ⟨hS₁, hS₂, hS₃⟩

/-- **Weighted multiscale double-integral second-moment bound**: extends
`ProbabilityTheory.integral_sq_double_integral_le_of_spatialMixing` to integrands weighted on the
first variable by $v_1 \in L^\infty(D)$ with $\lVert v_1 \rVert_{L^\infty(D)} \le C_1$. -/
theorem integral_sq_double_integral_mul_bdd_le {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_meas : MeasurableSet D)
    (hD_bdd : Bornology.IsBounded D) {p p' : ℝ} (hpp' : p.HolderConjugate p')
    {v₁ : EuclideanSpace ℝ (Fin d) → ℂ} {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hv₁_meas : AEStronglyMeasurable v₁ (volume.restrict D))
    (hv₁_bdd : ∀ x ∈ D, ‖v₁ x‖ ≤ C₁)
    {K : EuclideanSpace ℝ (Fin d) → ℂ}
    (hK_lp : MemLp K (ENNReal.ofReal p) (volume.restrict (D - D)))
    {v₂ : EuclideanSpace ℝ (Fin d) → ℂ} (hv₂_l2 : MemLp v₂ 2 (volume.restrict D))
    {q : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {M : ℝ} {φ : ℝ → ℝ}
    (hq_joint : Measurable (Function.uncurry q))
    (hq_mean : ∀ z, ∫ ω, q z ω ∂P = 0) (hq_bdd : ∀ z ω, |q z ω| ≤ M)
    (hφ_nn : ∀ r, 0 ≤ φ r) (hφ_anti : Antitone φ) (hmix : IsSpatialAlphaMixing q P φ)
    (hφ_lp' : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (φ (‖z‖ / 2)))
      (ENNReal.ofReal p') volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ ω, ‖∫ z in D ×ˢ D, v₁ z.1 * K (z.1 - z.2) * v₂ z.2 *
        (q (ε⁻¹ • z.1) ω : ℂ) * (q (ε⁻¹ • z.2) ω : ℂ)‖ ^ 2 ∂P ≤
      24 * M ^ 4 * C₁ ^ 2 * volume.real D * (∫ x in D, ‖v₂ x‖ ^ 2) *
        lpNorm K (ENNReal.ofReal p) (volume.restrict (D - D)) ^ 2 *
        lpNorm (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (φ (‖z‖ / 2)))
          (ENNReal.ofReal p') volume ^ 2 *
        ε ^ (2 * (d : ℝ) / p') := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let μD : Measure E := μ.restrict D
  let ν : Measure (E × E) := μD.prod μD
  have hν_eq : (μ.prod μ).restrict (D ×ˢ D) = ν := (Measure.prod_restrict D D).symm
  have _ : Nonempty Ω := Measure.nonempty_of_neZero P
  have hM : 0 ≤ M := (abs_nonneg _).trans (hq_bdd 0 (Classical.arbitrary Ω))
  have hq_meas : ∀ z : E, Measurable (q z) :=
    fun z ↦ hq_joint.comp (measurable_const.prodMk measurable_id)
  have hD_fin : μ D < ∞ := hD_bdd.measure_lt_top
  have hDD_fin : μ (D - D) < ∞ := (hD_bdd.sub hD_bdd).measure_lt_top
  have _ : IsFiniteMeasure μD := isFiniteMeasure_restrict.mpr hD_fin.ne
  have _ : IsFiniteMeasure (μ.restrict (D - D)) := isFiniteMeasure_restrict.mpr hDD_fin.ne
  let T : Set E := toMeasurable μ (D - D)
  have hT_meas : MeasurableSet T := measurableSet_toMeasurable μ (D - D)
  have hDD_sub : D - D ⊆ T := subset_toMeasurable μ (D - D)
  have hT_res : μ.restrict T = μ.restrict (D - D) := Measure.restrict_toMeasurable hDD_fin.ne
  let KT : E → ℂ := T.indicator K
  have hKT_aesm : AEStronglyMeasurable KT μ := by
    rw [aestronglyMeasurable_indicator_iff hT_meas, hT_res]; exact hK_lp.aestronglyMeasurable
  let A₀ : E × E → ℂ := fun z ↦ K (z.1 - z.2) * v₂ z.2
  let A : E × E → ℂ := fun z ↦ v₁ z.1 * K (z.1 - z.2) * v₂ z.2
  have hae_ν : ∀ᵐ z ∂ν, z ∈ D ×ˢ D := by
    rw [← hν_eq]; exact ae_restrict_mem (hD_meas.prod hD_meas)
  have hA₀_aesm : AEStronglyMeasurable A₀ ν := by
    have hsub : AEStronglyMeasurable (fun z : E × E ↦ KT (z.1 - z.2)) ν :=
      (hKT_aesm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ)).mono_measure
        (by rw [← hν_eq]; exact Measure.restrict_le_self)
    refine (hsub.mul hv₂_l2.aestronglyMeasurable.comp_snd).congr ?_
    filter_upwards [hae_ν] with z hz
    simp only [Pi.mul_apply, KT, indicator_of_mem (hDD_sub (sub_mem_sub hz.1 hz.2)), A₀]
  have hA₀_int : Integrable A₀ ν := by
    refine ⟨hA₀_aesm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hA₀_aesm.eNorm]
    have hslice : ∀ᵐ x₂ ∂μD, (∫⁻ x₁ : E, ‖A₀ (x₁, x₂)‖ₑ ∂μD) ≤
        (∫⁻ w in D - D, ‖K w‖ₑ ∂μ) * ‖v₂ x₂‖ₑ := by
      filter_upwards [ae_restrict_mem hD_meas] with x₂ hx₂
      rw [show (fun x₁ : E ↦ ‖A₀ (x₁, x₂)‖ₑ) = fun x₁ ↦ ‖K (x₁ - x₂)‖ₑ * ‖v₂ x₂‖ₑ from
        funext fun _ ↦ by simp [A₀], lintegral_mul_const' _ _ eNorm_ne_top]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      have h2 : (∫⁻ x₁ in D, ‖K (x₁ - x₂)‖ₑ ∂μ) ≤ ∫⁻ x₁ : E, ‖KT (x₁ - x₂)‖ₑ ∂μ := by
        rw [← lintegral_indicator hD_meas]
        refine lintegral_mono fun x₁ ↦ ?_
        by_cases hx₁ : x₁ ∈ D
        · simp [hx₁, KT, indicator_of_mem (hDD_sub (sub_mem_sub hx₁ hx₂))]
        · simp [hx₁]
      refine h2.trans_eq ?_
      rw [lintegral_sub_right_eq_self (fun w : E ↦ ‖KT w‖ₑ) x₂,
        show (fun w : E ↦ ‖KT w‖ₑ) = T.indicator fun w ↦ ‖K w‖ₑ from
          funext fun w ↦ by by_cases hw : w ∈ T <;> simp [KT, hw],
        lintegral_indicator hT_meas, hT_res]
    refine (lintegral_mono_ae hslice).trans_lt ?_
    rw [lintegral_const_mul'' _ hv₂_l2.aestronglyMeasurable.eNorm]
    exact ENNReal.mul_lt_top (hK_lp.integrable (ENNReal.one_le_ofReal.mpr hpp'.lt.le)).2
      (hv₂_l2.integrable one_le_two).2
  have hv₁_bdd_ν : ∀ᵐ z ∂ν, ‖v₁ z.1‖ ≤ C₁ := by
    filter_upwards [hae_ν] with z hz; exact hv₁_bdd z.1 hz.1
  have hA_int : Integrable A ν := by
    refine (hA₀_int.bdd_mul hv₁_meas.comp_fst hv₁_bdd_ν).congr (.of_forall fun z ↦ ?_)
    dsimp only [A, A₀]; ring
  let Q : E × E → Ω → ℂ := fun z ω ↦ (q (ε⁻¹ • z.1) ω : ℂ) * (q (ε⁻¹ • z.2) ω : ℂ)
  have hQ_meas : Measurable (Function.uncurry Q) :=
    (Complex.continuous_ofReal.measurable.comp (hq_joint.comp
      (((measurable_const_smul ε⁻¹).comp (measurable_fst.comp measurable_fst)).prodMk
        measurable_snd))).mul
    (Complex.continuous_ofReal.measurable.comp (hq_joint.comp
      (((measurable_const_smul ε⁻¹).comp (measurable_snd.comp measurable_fst)).prodMk
        measurable_snd)))
  let H : ((E × E) × (E × E)) × Ω → ℂ :=
    fun p ↦ (A p.1.1 * starRingEnd ℂ (A p.1.2)) * (Q p.1.1 p.2 * starRingEnd ℂ (Q p.1.2 p.2))
  have hAA_int : Integrable (fun w : (E × E) × (E × E) ↦ A w.1 * starRingEnd ℂ (A w.2))
      (ν.prod ν) :=
    hA_int.mul_prod (Complex.conjCLE.integrable_comp_iff.mpr hA_int)
  have hH_int : Integrable H ((ν.prod ν).prod P) := by
    have hH_aesm : AEStronglyMeasurable H ((ν.prod ν).prod P) := by
      have h2 : Measurable (fun p : ((E × E) × (E × E)) × Ω ↦
          Q p.1.1 p.2 * starRingEnd ℂ (Q p.1.2 p.2)) :=
        (hQ_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
          (Complex.continuous_conj.measurable.comp
            (hQ_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
      exact hAA_int.aestronglyMeasurable.comp_fst.mul h2.aestronglyMeasurable
    refine (hAA_int.norm.mul_prod (integrable_const (M ^ 4 : ℝ))).mono' hH_aesm
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have hQb : ∀ z ω, ‖Q z ω‖ ≤ M ^ 2 := fun z ω ↦ by
      simp only [Q, norm_mul, Complex.norm_real, Real.norm_eq_abs, sq]
      exact mul_le_mul (hq_bdd _ ω) (hq_bdd _ ω) (abs_nonneg _) hM
    simp only [H, norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul (hQb _ _) (hQb _ _) (norm_nonneg _) (sq_nonneg M)).trans_eq (by ring))
      (by positivity)
  have hH_w_eq : ∀ w : (E × E) × (E × E),
      ‖∫ ω, H (w, ω) ∂P‖ = ‖A w.1‖ * ‖A w.2‖ *
        |∫ ω, q (ε⁻¹ • w.1.1) ω * q (ε⁻¹ • w.1.2) ω *
            q (ε⁻¹ • w.2.1) ω * q (ε⁻¹ • w.2.2) ω ∂P| := fun w ↦ by
    let g : Ω → ℝ := fun ω ↦ q (ε⁻¹ • w.1.1) ω * q (ε⁻¹ • w.1.2) ω *
      q (ε⁻¹ • w.2.1) ω * q (ε⁻¹ • w.2.2) ω
    have hg_coe : (∫ ω, (g ω : ℂ) ∂P) = ((∫ ω, g ω ∂P : ℝ) : ℂ) := by
      simpa only [RCLike.ofReal_eq_complex_ofReal] using
        (integral_ofReal (𝕜 := ℂ) (f := g) (μ := P))
    rw [show (fun ω : Ω ↦ H (w, ω)) = fun ω ↦ (A w.1 * starRingEnd ℂ (A w.2)) * (g ω : ℂ) from
        funext fun _ ↦ by simp only [H, Q, g, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
                          ring,
      integral_const_mul, hg_coe, norm_mul, norm_mul, RCLike.norm_conj,
      Complex.norm_real, Real.norm_eq_abs]
  let J : (E × E) × (E × E) → ℝ := fun w ↦
    ‖A w.1‖ * ‖A w.2‖ *
      |∫ ω, q (ε⁻¹ • w.1.1) ω * q (ε⁻¹ • w.1.2) ω *
          q (ε⁻¹ • w.2.1) ω * q (ε⁻¹ • w.2.2) ω ∂P|
  have hLHS_le :
      (∫ ω, ‖∫ z in D ×ˢ D, v₁ z.1 * K (z.1 - z.2) * v₂ z.2 *
          (q (ε⁻¹ • z.1) ω : ℂ) * (q (ε⁻¹ • z.2) ω : ℂ)‖ ^ 2 ∂P) ≤
      ∫ w, J w ∂(ν.prod ν) := by
    have hI_omega : ∀ ω : Ω,
        ((‖∫ z in D ×ˢ D, v₁ z.1 * K (z.1 - z.2) * v₂ z.2 * (q (ε⁻¹ • z.1) ω : ℂ) *
            (q (ε⁻¹ • z.2) ω : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        ∫ w : (E × E) × (E × E), H (w, ω) ∂(ν.prod ν) := fun ω ↦ by
      let fω : E × E → ℂ := fun z ↦ A z * Q z ω
      have h_res : (∫ z in D ×ˢ D, v₁ z.1 * K (z.1 - z.2) * v₂ z.2 * (q (ε⁻¹ • z.1) ω : ℂ) *
            (q (ε⁻¹ • z.2) ω : ℂ)) = ∫ z, fω z ∂ν := by
        rw [← hν_eq, Measure.volume_eq_prod]
        exact setIntegral_congr_fun (hD_meas.prod hD_meas) fun z _ ↦ by
          simp only [fω, A, Q]; ring
      rw [Complex.ofReal_pow, h_res, ← Complex.mul_conj', ← integral_conj,
        ← integral_prod_mul fω (fun z ↦ starRingEnd ℂ (fω z))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        simp only [fω, H, map_mul]; ring)
    have h_ofReal : ((∫ ω, ‖∫ z in D ×ˢ D, v₁ z.1 * K (z.1 - z.2) * v₂ z.2 *
          (q (ε⁻¹ • z.1) ω : ℂ) * (q (ε⁻¹ • z.2) ω : ℂ)‖ ^ 2 ∂P : ℝ) : ℂ) =
        ∫ w : (E × E) × (E × E), ∫ ω, H (w, ω) ∂P ∂(ν.prod ν) := by
      have hcoe : ((∫ ω, ‖∫ z in D ×ˢ D, v₁ z.1 * K (z.1 - z.2) * v₂ z.2 * (q (ε⁻¹ • z.1) ω : ℂ) *
            (q (ε⁻¹ • z.2) ω : ℂ)‖ ^ 2 ∂P : ℝ) : ℂ) =
          ∫ ω, ((‖∫ z in D ×ˢ D, v₁ z.1 * K (z.1 - z.2) * v₂ z.2 * (q (ε⁻¹ • z.1) ω : ℂ) *
            (q (ε⁻¹ • z.2) ω : ℂ)‖ ^ 2 : ℝ) : ℂ) ∂P := by
        simpa only [RCLike.ofReal_eq_complex_ofReal] using
          (integral_ofReal (𝕜 := ℂ) (μ := P) (f := fun ω ↦ ‖∫ z in D ×ˢ D,
            v₁ z.1 * K (z.1 - z.2) * v₂ z.2 * (q (ε⁻¹ • z.1) ω : ℂ) *
            (q (ε⁻¹ • z.2) ω : ℂ)‖ ^ 2)).symm
      rw [hcoe, integral_congr_ae (Filter.Eventually.of_forall hI_omega),
        ← integral_prod_symm H hH_int, integral_prod H hH_int]
    rw [← Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), ← Complex.norm_real, h_ofReal]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (Filter.Eventually.of_forall hH_w_eq))
  have hJ_int : Integrable J (ν.prod ν) :=
    hH_int.integral_prod_left.norm.congr (Filter.Eventually.of_forall hH_w_eq)
  let Ψ : E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Real.sqrt (φ (‖z‖ / 2)))
  let Ψε : E → ℝ≥0∞ := fun z ↦ Ψ (ε⁻¹ • z)
  have hΨ_meas : Measurable Ψ :=
    (Real.continuous_sqrt.measurable.comp
      (hφ_anti.measurable.comp (continuous_norm.measurable.div_const 2))).ennreal_ofReal
  have hΨε_meas : Measurable Ψε := hΨ_meas.comp (measurable_const_smul ε⁻¹)
  have hΨε_symm : ∀ z : E, Ψε (-z) = Ψε z := fun z ↦ by simp only [Ψε, Ψ, smul_neg, norm_neg]
  have hΨε_apply : ∀ x y : E,
      ENNReal.ofReal (Real.sqrt (φ (dist (ε⁻¹ • x) (ε⁻¹ • y) / 2))) = Ψε (x - y) := fun x y ↦ by
    simp only [Ψε, Ψ, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
  have hΨ_eLp : eLpNorm Ψ (ENNReal.ofReal p') μ =
      eLpNorm (fun z : E ↦ Real.sqrt (φ (‖z‖ / 2))) (ENNReal.ofReal p') μ := by
    rw [show Ψ = fun z : E ↦ ‖Real.sqrt (φ (‖z‖ / 2))‖ₑ from
      funext fun _ ↦ (Real.eNorm_eq_ofReal (Real.sqrt_nonneg _)).symm,
      eLpNorm_eNorm _ hφ_lp'.aestronglyMeasurable]
  have hΨε_eLp : eLpNorm Ψε (ENNReal.ofReal p') μ =
      ENNReal.ofReal (ε ^ ((d : ℝ) / p')) * eLpNorm Ψ (ENNReal.ofReal p') μ := by
    have hdil := Measure.eLpNorm_comp_inv_smul μ Ψ hε.ne' (ENNReal.ofReal p')
    have hdim : (Module.finrank ℝ E : ℝ) = (d : ℝ) := by exact_mod_cast finrank_euclideanSpace_fin
    rwa [abs_of_pos hε, hdim, ENNReal.toReal_ofReal hpp'.symm.pos.le] at hdil
  have hΨε_lt : eLpNorm Ψε (ENNReal.ofReal p') μ < ∞ := by
    rw [hΨε_eLp, hΨ_eLp]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ_lp'.eLpNorm_lt_top
  obtain ⟨hS₁, hS₂, hS₃⟩ := lintegral_pairing_bounds hD_meas hD_bdd hpp' hK_lp hv₂_l2
    hΨε_meas hΨε_symm hΨε_lt
  set Cε := eLpNorm K (ENNReal.ofReal p) (μ.restrict (D - D)) * eLpNorm Ψε (ENNReal.ofReal p') μ
  set B := μ D * (∫⁻ x in D, ‖v₂ x‖ₑ ^ (2 : ℝ)) * Cε ^ 2
  let S₁ : (E × E) × (E × E) → ℝ≥0∞ :=
    fun w ↦ ‖A₀ w.1‖ₑ * ‖A₀ w.2‖ₑ * (Ψε (w.1.1 - w.1.2) * Ψε (w.2.1 - w.2.2))
  let S₂ : (E × E) × (E × E) → ℝ≥0∞ :=
    fun w ↦ ‖A₀ w.1‖ₑ * ‖A₀ w.2‖ₑ * (Ψε (w.1.1 - w.2.1) * Ψε (w.1.2 - w.2.2))
  let S₃ : (E × E) × (E × E) → ℝ≥0∞ :=
    fun w ↦ ‖A₀ w.1‖ₑ * ‖A₀ w.2‖ₑ * (Ψε (w.1.1 - w.2.2) * Ψε (w.1.2 - w.2.1))
  have hAA₀_aem : AEMeasurable (fun w : (E × E) × (E × E) ↦ ‖A₀ w.1‖ₑ * ‖A₀ w.2‖ₑ) (ν.prod ν) :=
    hA₀_aesm.eNorm.comp_fst.mul hA₀_aesm.eNorm.comp_snd
  have hS₁_aem : AEMeasurable S₁ (ν.prod ν) := hAA₀_aem.mul
    (((hΨε_meas.comp ((measurable_fst.comp measurable_fst).sub
      (measurable_snd.comp measurable_fst))).mul
      (hΨε_meas.comp ((measurable_fst.comp measurable_snd).sub
        (measurable_snd.comp measurable_snd)))).aemeasurable)
  have hS₂_aem : AEMeasurable S₂ (ν.prod ν) := hAA₀_aem.mul
    (((hΨε_meas.comp ((measurable_fst.comp measurable_fst).sub
      (measurable_fst.comp measurable_snd))).mul
      (hΨε_meas.comp ((measurable_snd.comp measurable_fst).sub
        (measurable_snd.comp measurable_snd)))).aemeasurable)
  have hae_w : ∀ᵐ w ∂(ν.prod ν), w.1 ∈ D ×ˢ D ∧ w.2 ∈ D ×ˢ D :=
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae hae_ν |>.and
      ((Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae hae_ν)
  have hJ_ae_le : ∀ᵐ w ∂(ν.prod ν),
      ENNReal.ofReal (J w) ≤ ENNReal.ofReal (8 * M ^ 4 * C₁ ^ 2) * (S₁ w + S₂ w + S₃ w) := by
    filter_upwards [hae_w] with w ⟨hw1, hw2⟩
    have hA_le : ∀ z ∈ D ×ˢ D, ‖A z‖ ≤ C₁ * ‖A₀ z‖ := fun z hz ↦ by
      rw [show A z = v₁ z.1 * A₀ z from by simp only [A, A₀]; ring, norm_mul]
      exact mul_le_mul_of_nonneg_right (hv₁_bdd z.1 hz.1) (norm_nonneg _)
    have hAA_le : ‖A w.1‖ * ‖A w.2‖ ≤ C₁ ^ 2 * (‖A₀ w.1‖ * ‖A₀ w.2‖) := by
      calc ‖A w.1‖ * ‖A w.2‖
          ≤ (C₁ * ‖A₀ w.1‖) * (C₁ * ‖A₀ w.2‖) :=
            mul_le_mul (hA_le w.1 hw1) (hA_le w.2 hw2) (norm_nonneg _) (by positivity)
        _ = C₁ ^ 2 * (‖A₀ w.1‖ * ‖A₀ w.2‖) := by ring
    have h4pt := spatialMixing_four_point_moment_le hq_meas hq_mean hq_bdd hφ_nn hφ_anti hmix
      (ε⁻¹ • w.1.1) (ε⁻¹ • w.1.2) (ε⁻¹ • w.2.1) (ε⁻¹ • w.2.2)
    have hJ_le : J w ≤ (8 * M ^ 4 * C₁ ^ 2) * ((‖A₀ w.1‖ * ‖A₀ w.2‖) *
        (Real.sqrt (φ (dist (ε⁻¹ • w.1.1) (ε⁻¹ • w.1.2) / 2)) *
          Real.sqrt (φ (dist (ε⁻¹ • w.2.1) (ε⁻¹ • w.2.2) / 2)) +
          Real.sqrt (φ (dist (ε⁻¹ • w.1.1) (ε⁻¹ • w.2.1) / 2)) *
          Real.sqrt (φ (dist (ε⁻¹ • w.1.2) (ε⁻¹ • w.2.2) / 2)) +
          Real.sqrt (φ (dist (ε⁻¹ • w.1.1) (ε⁻¹ • w.2.2) / 2)) *
          Real.sqrt (φ (dist (ε⁻¹ • w.1.2) (ε⁻¹ • w.2.1) / 2)))) := by
      have h1 := mul_le_mul hAA_le h4pt (abs_nonneg _) (by positivity)
      exact h1.trans_eq (by ring)
    refine (ENNReal.ofReal_le_ofReal hJ_le).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * M ^ 4 * C₁ ^ 2),
      ENNReal.ofReal_mul (by positivity : 0 ≤ ‖A₀ w.1‖ * ‖A₀ w.2‖),
      ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      hΨε_apply, hΨε_apply, hΨε_apply, hΨε_apply, hΨε_apply, hΨε_apply]
    simp only [S₁, S₂, S₃]; ring
  have hJ_lint_le :
      ∫⁻ w, ENNReal.ofReal (J w) ∂(ν.prod ν) ≤ ENNReal.ofReal (24 * M ^ 4 * C₁ ^ 2) * B := by
    calc ∫⁻ w, ENNReal.ofReal (J w) ∂(ν.prod ν)
        ≤ ∫⁻ w, ENNReal.ofReal (8 * M ^ 4 * C₁ ^ 2) * (S₁ w + S₂ w + S₃ w) ∂(ν.prod ν) :=
          lintegral_mono_ae hJ_ae_le
      _ = ENNReal.ofReal (8 * M ^ 4 * C₁ ^ 2) *
            ((∫⁻ w, S₁ w ∂(ν.prod ν)) + (∫⁻ w, S₂ w ∂(ν.prod ν)) + ∫⁻ w, S₃ w ∂(ν.prod ν)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left' (f := fun w ↦ S₁ w + S₂ w) (hS₁_aem.add hS₂_aem),
            lintegral_add_left' hS₁_aem]
      _ ≤ ENNReal.ofReal (8 * M ^ 4 * C₁ ^ 2) * (B + B + B) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add hS₁ hS₂) hS₃) zero_le
      _ = ENNReal.ofReal (24 * M ^ 4 * C₁ ^ 2) * B := by
          rw [show B + B + B = 3 * B by ring,
            show (24 : ℝ) * M ^ 4 * C₁ ^ 2 = (8 * M ^ 4 * C₁ ^ 2) * 3 by ring,
            ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * M ^ 4 * C₁ ^ 2),
            ENNReal.ofReal_ofNat]; ring
  have hIU2_eq : (∫⁻ x in D, ‖v₂ x‖ₑ ^ (2 : ℝ)) = ENNReal.ofReal (∫ x in D, ‖v₂ x‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm hv₂_l2.aestronglyMeasurable).mp hv₂_l2)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun x ↦ by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
  have hCε_sq_eq : Cε ^ 2 = ENNReal.ofReal
      (lpNorm K (ENNReal.ofReal p) (μ.restrict (D - D)) ^ 2 *
        lpNorm (fun z : E ↦ Real.sqrt (φ (‖z‖ / 2))) (ENNReal.ofReal p') μ ^ 2 *
        ε ^ (2 * (d : ℝ) / p')) := by
    dsimp only [Cε]
    rw [hΨε_eLp, hΨ_eLp, ← ofReal_lpNorm hK_lp, ← ofReal_lpNorm hφ_lp']
    have h1 := lpNorm_nonneg (f := K) (p := ENNReal.ofReal p) (μ := μ.restrict (D - D))
    have h2 := lpNorm_nonneg (f := fun z : E ↦ Real.sqrt (φ (‖z‖ / 2)))
      (p := ENNReal.ofReal p') (μ := μ)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hε.le _), ← ENNReal.ofReal_mul h1,
      ← ENNReal.ofReal_pow (mul_nonneg h1 (mul_nonneg (Real.rpow_nonneg hε.le _) h2)),
      mul_pow, mul_pow, ← Real.rpow_natCast (ε ^ _), ← Real.rpow_mul hε.le]
    congr 1
    rw [show (d : ℝ) / p' * (2 : ℕ) = 2 * (d : ℝ) / p' by push_cast; ring]
    ring
  have h_u_nn : 0 ≤ ∫ x in D, ‖v₂ x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hRHS_ofReal : ENNReal.ofReal (24 * M ^ 4 * C₁ ^ 2) * B = ENNReal.ofReal
      (24 * M ^ 4 * C₁ ^ 2 * volume.real D * (∫ x in D, ‖v₂ x‖ ^ 2) *
        lpNorm K (ENNReal.ofReal p) (μ.restrict (D - D)) ^ 2 *
        lpNorm (fun z : E ↦ Real.sqrt (φ (‖z‖ / 2))) (ENNReal.ofReal p') μ ^ 2 *
        ε ^ (2 * (d : ℝ) / p')) := by
    dsimp only [B]
    rw [← ENNReal.ofReal_toReal hD_fin.ne, show (μ D).toReal = volume.real D from rfl, hIU2_eq,
      hCε_sq_eq]
    rw [← ENNReal.ofReal_mul measureReal_nonneg, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hofReal_J : ENNReal.ofReal (∫ w, J w ∂(ν.prod ν)) =
      ∫⁻ w, ENNReal.ofReal (J w) ∂(ν.prod ν) :=
    ofReal_integral_eq_lintegral_ofReal hJ_int (Filter.Eventually.of_forall fun _ ↦ by positivity)
  rw [← hofReal_J, hRHS_ofReal] at hJ_lint_le
  exact hLHS_le.trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hJ_lint_le)

end Papers.arxiv_2505_07566
