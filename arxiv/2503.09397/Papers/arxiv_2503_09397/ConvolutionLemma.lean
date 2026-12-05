module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Simonov, "Smoothness of solutions to
   the initial-boundary value problem for the telegraph equation on the half-line with a locally
   summable potential", arXiv:2503.09397, https://arxiv.org/abs/2503.09397. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09397.GoursatSecondDeriv

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Quadratic Potential Convolutions and $L^1$ Estimates for $\tilde w_{tt}$ and $\tilde w_{xx}$

Local integrability of the three quadratic potential convolution integrals (`convInt1`,
`convInt2`, `convInt3`), spatial and temporal integrability of $\tilde w_{tt}$ and
$\tilde w_{xx}$, and the uniform temporal $L^1$ bound on $\tilde w_{tt}$:
* Quadratic potential convolutions (`lemma_convolution`).
* Spatial and temporal integrability (`integrableOn_wtTT_x`, `integrableOn_wtXX_x`,
  `integrableOn_wtTT_t`, `integrableOn_wtXX_t`, `locallyIntegrableOn_wtTT_t`).
* Uniform temporal $L^1$ estimate `integral_norm_wtTT_le`.

## Main declarations

* Convolutions: `convInt1`, `convInt2`, `convInt3`, `lemma_convolution`.
* Spatial and temporal integrability: `integrableOn_wtTT_x`, `integrableOn_wtXX_x`,
  `integrableOn_wtTT_t`, `integrableOn_wtXX_t`, `locallyIntegrableOn_wtTT_t`.
* Uniform $L^1$ bound: `integral_norm_wtTT_le`.

## Source correspondence

* `main.tex` (`arXiv:2503.09397`): Section 3 (lines 445--531) and
  Section 5 (lines 758--782).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_09397

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BigOperators ENNReal Interval Topology

/-! ### 1. Quadratic Potential Convolutions -/

/-- First quadratic potential convolution
$\int_0^{(t-x)/2} q(\tau) q((t-x)/2 - \tau)\,d\tau$. -/
@[expose] def convInt1 {n : ℕ} (q : ℝ → Mat n) (x t : ℝ) : OpMat n :=
  ∫ τ in (0 : ℝ)..((t - x) / 2), (qCLM q τ).comp (qCLM q ((t - x) / 2 - τ))

theorem convInt1_def {n : ℕ} (q : ℝ → Mat n) (x t : ℝ) :
    convInt1 q x t =
      ∫ τ in (0 : ℝ)..((t - x) / 2), (qCLM q τ).comp (qCLM q ((t - x) / 2 - τ)) := rfl

/-- Second quadratic potential convolution
$\int_x^{(t+x)/2} q(\tau) q((t+x)/2 - \tau)\,d\tau$. -/
@[expose] def convInt2 {n : ℕ} (q : ℝ → Mat n) (x t : ℝ) : OpMat n :=
  ∫ τ in x..((t + x) / 2), (qCLM q τ).comp (qCLM q ((t + x) / 2 - τ))

theorem convInt2_def {n : ℕ} (q : ℝ → Mat n) (x t : ℝ) :
    convInt2 q x t = ∫ τ in x..((t + x) / 2), (qCLM q τ).comp (qCLM q ((t + x) / 2 - τ)) := rfl

/-- Third quadratic potential convolution
$\int_0^x q(\tau) q((t-x)/2 + \tau)\,d\tau$. -/
@[expose] def convInt3 {n : ℕ} (q : ℝ → Mat n) (x t : ℝ) : OpMat n :=
  ∫ τ in (0 : ℝ)..x, (qCLM q τ).comp (qCLM q ((t - x) / 2 + τ))

theorem convInt3_def {n : ℕ} (q : ℝ → Mat n) (x t : ℝ) :
    convInt3 q x t = ∫ τ in (0 : ℝ)..x, (qCLM q τ).comp (qCLM q ((t - x) / 2 + τ)) := rfl

private lemma integral_norm_qCLM_subinterval_le {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {R a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbR : b ≤ R) :
    ∫ s in a..b, ‖qCLM q s‖ ≤ ∫ s in (0 : ℝ)..R, ‖qCLM q s‖ := by
  have h0R : 0 ≤ R := ha.trans (hab.trans hbR)
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le h0R]
  exact setIntegral_mono_set (((hq R h0R).mono_set Ioc_subset_Icc_self).norm)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.Eventually.of_forall (Ioc_subset_Ioc ha hbR))

private lemma integral_norm_qCLM_affine_le {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {R e f α c : ℝ} (hef : e ≤ f) (hα : α ≠ 0)
    (he_mem : α * e + c ∈ Icc 0 R) (hf_mem : α * f + c ∈ Icc 0 R) :
    ∫ y in e..f, ‖qCLM q (α * y + c)‖ ≤ |α|⁻¹ * ∫ s in (0 : ℝ)..R, ‖qCLM q s‖ := by
  have hcomp := intervalIntegral.integral_comp_mul_add (f := fun s ↦ ‖qCLM q s‖)
    (a := e) (b := f) hα c
  rw [smul_eq_mul] at hcomp; rw [hcomp]
  rcases lt_trichotomy α 0 with hneg | rfl | hpos
  · have hle : α * f + c ≤ α * e + c := by nlinarith
    have habs : |α|⁻¹ = -α⁻¹ := by rw [abs_of_neg hneg, neg_inv]
    rw [intervalIntegral.integral_symm (α * f + c) (α * e + c), habs]
    have hsub := integral_norm_qCLM_subinterval_le hq hf_mem.1 hle he_mem.2
    have hnn : 0 ≤ ∫ s in (α * f + c)..(α * e + c), ‖qCLM q s‖ :=
      intervalIntegral.integral_nonneg hle fun s _ ↦ norm_nonneg (qCLM q s)
    nlinarith [inv_lt_zero.mpr hneg]
  · exact absurd rfl hα
  · rw [abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_left
      (integral_norm_qCLM_subinterval_le hq he_mem.1 (by nlinarith) hf_mem.2)
      (inv_nonneg.mpr hpos.le)

private lemma intervalIntegrable_qCLM_affine_op {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {a b α c : ℝ} (hα : α ≠ 0)
    (ha : 0 ≤ α * a + c) (hb : 0 ≤ α * b + c) :
    IntervalIntegrable (fun y ↦ qCLM q (α * y + c)) volume a b := by
  have h1 := ((hq.intervalIntegrable ha hb).comp_add_right c).comp_mul_left (c := α)
  rwa [show (α * a + c - c) / α = a by field_simp; ring,
    show (α * b + c - c) / α = b by field_simp; ring] at h1

private lemma affine_shear_conv_package {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {R a b u v α β γ : ℝ} (hR : 0 ≤ R) (hα : α ≠ 0)
    (hab : a ≤ b) (hu : 0 ≤ u) (huv : u ≤ v) (hvR : v ≤ R)
    {c d e f : ℝ → ℝ} (hc : Continuous c) (hd : Continuous d)
    (hc_u : ∀ y ∈ Ioo a b, u ≤ c y) (hd_v : ∀ y ∈ Ioo a b, d y ≤ v)
    (hc_le : ∀ y ∈ Ioo a b, c y ≤ d y) (he_le : ∀ τ ∈ Ioo u v, e τ ≤ f τ)
    (hslice_τ : ∀ τ ∈ Ioo u v, ∀ y,
      (a < y ∧ y < b ∧ c y < τ ∧ τ < d y) ↔ (e τ < y ∧ y < f τ))
    (he_mem : ∀ τ ∈ Ioo u v, α * e τ + β * τ + γ ∈ Icc 0 R)
    (hf_mem : ∀ τ ∈ Ioo u v, α * f τ + β * τ + γ ∈ Icc 0 R)
    {φ : ℝ → ℝ → ℝ} (hφ : ∀ y τ, φ y τ = α * y + β * τ + γ) :
    (∀ᵐ y ∂volume.restrict (Ioo a b),
      IntervalIntegrable (fun τ ↦ (qCLM q τ).comp (qCLM q (φ y τ))) volume (c y) (d y)) ∧
    IntegrableOn (fun y ↦ ∫ τ in (c y)..(d y), (qCLM q τ).comp (qCLM q (φ y τ)))
      (Icc a b) volume ∧
    (∫ y in a..b, ‖∫ τ in (c y)..(d y), (qCLM q τ).comp (qCLM q (φ y τ))‖) ≤
      |α|⁻¹ * (∫ s in (0 : ℝ)..R, ‖qCLM q s‖) ^ 2 := by
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | a < p.1 ∧ p.1 < b ∧ c p.1 < p.2 ∧ p.2 < d p.1}
  have hD_meas : MeasurableSet D := measurableSet_Ioo_region hc hd
  have hD_sub : D ⊆ Ioo a b ×ˢ Ioo u v := fun p hp ↦
    ⟨⟨hp.1, hp.2.1⟩, ⟨(hc_u p.1 ⟨hp.1, hp.2.1⟩).trans_lt hp.2.2.1,
      hp.2.2.2.trans_le (hd_v p.1 ⟨hp.1, hp.2.1⟩)⟩⟩
  have hslice_y : ∀ y ∈ Ioo a b, ∀ τ, (y, τ) ∈ D ↔ τ ∈ Ioo (c y) (d y) := fun _ hy _ ↦
    ⟨fun h ↦ ⟨h.2.2.1, h.2.2.2⟩, fun h ↦ ⟨hy.1, hy.2, h.1, h.2⟩⟩
  let F : ℝ × ℝ → OpMat n := fun p ↦ (qCLM q p.2).comp (qCLM q (φ p.1 p.2))
  have hF_int : IntegrableOn F D volume := by
    refine (integrableOn_qCLM_affine_shear hq hR (a := α) (b := β) (c := γ) hα hD_meas
      fun p hp ↦ ?_).congr_fun (fun p _ ↦ by dsimp only [F]; rw [hφ]) hD_meas
    have hp_uv : p.2 ∈ Ioo u v := (hD_sub hp).2
    have hp_ef : p.1 ∈ Ioo (e p.2) (f p.2) := (hslice_τ p.2 hp_uv p.1).mp hp
    have h1 := he_mem p.2 hp_uv; have h2 := hf_mem p.2 hp_uv
    refine ⟨⟨hu.trans hp_uv.1.le, hp_uv.2.le.trans hvR⟩, ?_⟩
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · exact ⟨by nlinarith [hp_ef.2, h2.1], by nlinarith [hp_ef.1, h1.2]⟩
    · exact ⟨by nlinarith [hp_ef.1, h1.1], by nlinarith [hp_ef.2, h2.2]⟩
  have hFi : Integrable (D.indicator F) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact (integrable_indicator_iff hD_meas).mpr hF_int
  have hae_inner : ∀ᵐ y ∂volume.restrict (Ioo a b),
      IntervalIntegrable (fun τ ↦ F (y, τ)) volume (c y) (d y) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hFi.prod_right_ae] with y hy hy_mem
    have hfun : (fun τ ↦ D.indicator F (y, τ)) =
        (Ioo (c y) (d y)).indicator (fun τ ↦ F (y, τ)) := funext fun τ ↦ by
      by_cases hτ : τ ∈ Ioo (c y) (d y)
      · rw [indicator_of_mem ((hslice_y y hy_mem τ).mpr hτ), indicator_of_mem hτ]
      · rw [indicator_of_notMem (fun h ↦ hτ ((hslice_y y hy_mem τ).mp h)), indicator_of_notMem hτ]
    rw [hfun, integrable_indicator_iff measurableSet_Ioo] at hy
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (hc_le y hy_mem)).mpr
      (hy.congr_set_ae Ioo_ae_eq_Ioc.symm)
  obtain ⟨hFy, _, _⟩ := fubini_intervalIntegral_region hab huv hc_le he_le hD_meas hD_sub
    hslice_y hslice_τ hF_int
  obtain ⟨hFny, hFnτ, hFnfub⟩ := fubini_intervalIntegral_region hab huv hc_le he_le hD_meas hD_sub
    hslice_y hslice_τ hF_int.norm
  refine ⟨hae_inner, (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hFy, ?_⟩
  have hle1 : (∫ y in a..b, ‖∫ τ in (c y)..(d y), F (y, τ)‖) ≤
      ∫ y in a..b, ∫ τ in (c y)..(d y), ‖F (y, τ)‖ := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_mono_on
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hFy.norm).mono_set
        Ioo_subset_Icc_self)
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hFny).mono_set Ioo_subset_Icc_self)
      measurableSet_Ioo fun y hy ↦ intervalIntegral.norm_integral_le_integral_norm (hc_le y hy)
  let I : ℝ := ∫ s in (0 : ℝ)..R, ‖qCLM q s‖
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg hR fun s _ ↦ norm_nonneg (qCLM q s)
  have hle2 : (∫ τ in u..v, ∫ y in (e τ)..(f τ), ‖F (y, τ)‖) ≤
      ∫ τ in u..v, ‖qCLM q τ‖ * (|α|⁻¹ * I) := by
    rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_mono_on
      (((intervalIntegrable_iff_integrableOn_Icc_of_le huv).mp hFnτ).mono_set Ioo_subset_Icc_self)
      ((((hq.integrableOn_Icc hu huv).mono_set Ioo_subset_Icc_self).norm).mul_const (|α|⁻¹ * I))
      measurableSet_Ioo fun τ hτ ↦ ?_
    have hq_aff := intervalIntegrable_qCLM_affine_op hq (a := e τ) (b := f τ)
      (α := α) (c := β * τ + γ) hα (by linarith [(he_mem τ hτ).1]) (by linarith [(hf_mem τ hτ).1])
    let L := (ContinuousLinearMap.compL ℂ (Vec n) (Vec n) (Vec n)) (qCLM q τ)
    have hF_aff0 :
        IntervalIntegrable (fun y ↦ L (qCLM q (α * y + (β * τ + γ)))) volume (e τ) (f τ) :=
      ⟨L.integrable_comp hq_aff.1, L.integrable_comp hq_aff.2⟩
    have hF_aff : IntervalIntegrable (fun y ↦ F (y, τ)) volume (e τ) (f τ) :=
      hF_aff0.congr fun y _ ↦ by dsimp [F, L]; rw [hφ, add_assoc]
    have hpt : (∫ y in (e τ)..(f τ), ‖F (y, τ)‖) ≤
        ∫ y in (e τ)..(f τ), ‖qCLM q τ‖ * ‖qCLM q (α * y + (β * τ + γ))‖ :=
      intervalIntegral.integral_mono_on (he_le τ hτ) hF_aff.norm (hq_aff.norm.const_mul _)
        fun y _ ↦ by
          dsimp only [F]; rw [hφ, show α * y + β * τ + γ = α * y + (β * τ + γ) by ring]
          exact ContinuousLinearMap.opNorm_comp_le _ _
    rw [intervalIntegral.integral_const_mul] at hpt
    exact hpt.trans (mul_le_mul_of_nonneg_left (integral_norm_qCLM_affine_le hq (he_le τ hτ) hα
      (by simpa only [← add_assoc] using he_mem τ hτ)
      (by simpa only [← add_assoc] using hf_mem τ hτ)) (norm_nonneg _))
  have hle3 : (∫ τ in u..v, ‖qCLM q τ‖ * (|α|⁻¹ * I)) ≤ |α|⁻¹ * I ^ 2 := by
    rw [intervalIntegral.integral_mul_const]
    exact (mul_le_mul_of_nonneg_right (integral_norm_qCLM_subinterval_le hq hu huv hvR)
      (mul_nonneg (inv_nonneg.mpr (abs_nonneg α)) hI_nn)).trans_eq (by ring)
  exact hle1.trans (hFnfub.le.trans (hle2.trans hle3))

private lemma affine_shear_conv_two {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {R a b u v α β γ : ℝ} (hR : 0 ≤ R) (hα : |α| = 1 / 2)
    (hab : a ≤ b) (hu : 0 ≤ u) (huv : u ≤ v) (hvR : v ≤ R)
    {c d e f : ℝ → ℝ} (hc : Continuous c) (hd : Continuous d)
    (hc_u : ∀ y ∈ Ioo a b, u ≤ c y) (hd_v : ∀ y ∈ Ioo a b, d y ≤ v)
    (hc_le : ∀ y ∈ Ioo a b, c y ≤ d y) (he_le : ∀ τ ∈ Ioo u v, e τ ≤ f τ)
    (hslice_τ : ∀ τ ∈ Ioo u v, ∀ y,
      (a < y ∧ y < b ∧ c y < τ ∧ τ < d y) ↔ (e τ < y ∧ y < f τ))
    (he_mem : ∀ τ ∈ Ioo u v, α * e τ + β * τ + γ ∈ Icc 0 R)
    (hf_mem : ∀ τ ∈ Ioo u v, α * f τ + β * τ + γ ∈ Icc 0 R)
    {φ : ℝ → ℝ → ℝ} (hφ : ∀ y τ, φ y τ = α * y + β * τ + γ) :
    (∀ᵐ y ∂volume.restrict (Ioo a b),
      IntervalIntegrable (fun τ ↦ (qCLM q τ).comp (qCLM q (φ y τ))) volume (c y) (d y)) ∧
    IntegrableOn (fun y ↦ ∫ τ in (c y)..(d y), (qCLM q τ).comp (qCLM q (φ y τ)))
      (Icc a b) volume ∧
    (∫ y in a..b, ‖∫ τ in (c y)..(d y), (qCLM q τ).comp (qCLM q (φ y τ))‖) ≤
      2 * (∫ s in (0 : ℝ)..R, ‖qCLM q s‖) ^ 2 := by
  have hp := affine_shear_conv_package hq hR (fun h ↦ by simp [h] at hα) hab hu huv hvR hc hd
    hc_u hd_v hc_le he_le hslice_τ he_mem hf_mem hφ
  rwa [hα, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at hp

private lemma locallyIntegrableOn_Ici_of_Icc {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {x : ℝ} (h : ∀ T : ℝ, x ≤ T → IntegrableOn f (Icc x T) volume) :
    LocallyIntegrableOn f (Ici x) volume := fun t₀ ht₀ ↦
  ⟨Icc x (t₀ + 1), mem_nhdsWithin.mpr ⟨Iio (t₀ + 1), isOpen_Iio, by simp,
    fun _ hy ↦ ⟨hy.2, hy.1.le⟩⟩, h (t₀ + 1) (by linarith [show x ≤ t₀ from ht₀])⟩

private lemma convInt1_spatial_package {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {t : ℝ} (ht : 0 ≤ t) :
    (∀ᵐ x ∂volume.restrict (Ioo 0 t), IntervalIntegrable
      (fun τ ↦ (qCLM q τ).comp (qCLM q ((t - x) / 2 - τ))) volume 0 ((t - x) / 2)) ∧
    IntegrableOn (fun x ↦ convInt1 q x t) (Icc 0 t) volume ∧
    (∫ x in (0 : ℝ)..t, ‖convInt1 q x t‖) ≤ 2 * (∫ s in (0 : ℝ)..t, ‖qCLM q s‖) ^ 2 :=
  affine_shear_conv_two hq (R := t) (a := 0) (b := t) (u := 0) (v := t / 2)
    (α := -(1 / 2)) (β := -1) (γ := t / 2) ht (by norm_num) ht le_rfl (by linarith) (by linarith)
    (c := fun _ ↦ 0) (d := fun x ↦ (t - x) / 2) (e := fun _ ↦ 0) (f := fun τ ↦ t - 2 * τ)
    continuous_const (by fun_prop) (fun _ _ ↦ le_rfl) (fun _ hx ↦ by linarith [hx.1])
    (fun _ hx ↦ by linarith [hx.2]) (fun _ hτ ↦ by linarith [hτ.2])
    (fun τ hτ _ ↦ ⟨fun ⟨h1, _, _, h4⟩ ↦ ⟨h1, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith [hτ.1], hτ.1, by linarith⟩⟩)
    (fun _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩) (fun _ _ ↦ ⟨by linarith, by linarith⟩)
    (φ := fun x τ ↦ (t - x) / 2 - τ) (fun _ _ ↦ by ring)

private lemma convInt2_spatial_package {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {t : ℝ} (ht : 0 ≤ t) :
    (∀ᵐ x ∂volume.restrict (Ioo 0 t), IntervalIntegrable
      (fun τ ↦ (qCLM q τ).comp (qCLM q ((t + x) / 2 - τ))) volume x ((t + x) / 2)) ∧
    IntegrableOn (fun x ↦ convInt2 q x t) (Icc 0 t) volume ∧
    (∫ x in (0 : ℝ)..t, ‖convInt2 q x t‖) ≤ 2 * (∫ s in (0 : ℝ)..t, ‖qCLM q s‖) ^ 2 :=
  affine_shear_conv_two hq (R := t) (a := 0) (b := t) (u := 0) (v := t)
    (α := 1 / 2) (β := -1) (γ := t / 2) ht (by norm_num) ht le_rfl ht le_rfl
    (c := fun x ↦ x) (d := fun x ↦ (t + x) / 2) (e := fun τ ↦ max 0 (2 * τ - t))
    (f := fun τ ↦ τ) continuous_id (by fun_prop) (fun _ hx ↦ hx.1.le)
    (fun _ hx ↦ by linarith [hx.2]) (fun _ hx ↦ by linarith [hx.2])
    (fun _ hτ ↦ max_le hτ.1.le (by linarith [hτ.2]))
    (fun τ hτ _ ↦ by
      simp only [max_lt_iff]
      exact ⟨fun ⟨h1, _, h3, h4⟩ ↦ ⟨⟨h1, by linarith⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h3.trans hτ.2, h3, by linarith⟩⟩)
    (fun τ hτ ↦ by
      rcases le_total 0 (2 * τ - t) with hle | hle
      · rw [max_eq_right hle]; exact ⟨by linarith, by linarith⟩
      · rw [max_eq_left hle]; exact ⟨by linarith, by linarith [hτ.1]⟩)
    (fun _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
    (φ := fun x τ ↦ (t + x) / 2 - τ) (fun _ _ ↦ by ring)

private lemma convInt3_spatial_package {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {t : ℝ} (ht : 0 ≤ t) :
    (∀ᵐ x ∂volume.restrict (Ioo 0 t), IntervalIntegrable
      (fun τ ↦ (qCLM q τ).comp (qCLM q ((t - x) / 2 + τ))) volume 0 x) ∧
    IntegrableOn (fun x ↦ convInt3 q x t) (Icc 0 t) volume ∧
    (∫ x in (0 : ℝ)..t, ‖convInt3 q x t‖) ≤ 2 * (∫ s in (0 : ℝ)..t, ‖qCLM q s‖) ^ 2 :=
  affine_shear_conv_two hq (R := t) (a := 0) (b := t) (u := 0) (v := t)
    (α := -(1 / 2)) (β := 1) (γ := t / 2) ht (by norm_num) ht le_rfl ht le_rfl
    (c := fun _ ↦ 0) (d := id) (e := id) (f := fun _ ↦ t)
    continuous_const continuous_id (fun _ _ ↦ le_rfl) (fun _ hx ↦ hx.2.le) (fun _ hx ↦ hx.1.le)
    (fun _ hτ ↦ hτ.2.le)
    (fun τ hτ _ ↦ ⟨fun ⟨_, h2, _, h4⟩ ↦ ⟨h4, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hτ.1.trans h1, h2, hτ.1, h1⟩⟩)
    (fun _ hτ ↦ ⟨by dsimp; linarith [hτ.1, hτ.2], by dsimp; linarith [hτ.2]⟩)
    (fun _ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    (φ := fun x τ ↦ (t - x) / 2 + τ) (fun _ _ ↦ by ring)

private lemma convInt1_temporal_package {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {x T : ℝ} (hx : 0 ≤ x) (hxT : x ≤ T) :
    (∀ᵐ t ∂volume.restrict (Ioo x T), IntervalIntegrable
      (fun τ ↦ (qCLM q τ).comp (qCLM q ((t - x) / 2 - τ))) volume 0 ((t - x) / 2)) ∧
    IntegrableOn (fun t ↦ convInt1 q x t) (Icc x T) volume ∧
    (∫ t in x..T, ‖convInt1 q x t‖) ≤ 2 * (∫ s in (0 : ℝ)..T, ‖qCLM q s‖) ^ 2 :=
  affine_shear_conv_two hq (R := T) (a := x) (b := T) (u := 0) (v := (T - x) / 2)
    (α := 1 / 2) (β := -1) (γ := -(x / 2)) (hx.trans hxT) (by norm_num) hxT le_rfl
    (by linarith) (by linarith)
    (c := fun _ ↦ 0) (d := fun t ↦ (t - x) / 2) (e := fun τ ↦ x + 2 * τ) (f := fun _ ↦ T)
    continuous_const (by fun_prop) (fun _ _ ↦ le_rfl) (fun _ ht ↦ by linarith [ht.2])
    (fun _ ht ↦ by linarith [ht.1]) (fun _ hτ ↦ by linarith [hτ.2])
    (fun τ hτ _ ↦ ⟨fun ⟨_, h2, _, h4⟩ ↦ ⟨by linarith, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith [hτ.1], h2, hτ.1, by linarith⟩⟩)
    (fun _ _ ↦ ⟨by linarith, by linarith⟩) (fun _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
    (φ := fun t τ ↦ (t - x) / 2 - τ) (fun _ _ ↦ by ring)

private lemma convInt2_temporal_package {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {x T : ℝ} (hx : 0 ≤ x) (hxT : x ≤ T) :
    (∀ᵐ t ∂volume.restrict (Ioo x T), IntervalIntegrable
      (fun τ ↦ (qCLM q τ).comp (qCLM q ((t + x) / 2 - τ))) volume x ((t + x) / 2)) ∧
    IntegrableOn (fun t ↦ convInt2 q x t) (Icc x T) volume ∧
    (∫ t in x..T, ‖convInt2 q x t‖) ≤ 2 * (∫ s in (0 : ℝ)..T, ‖qCLM q s‖) ^ 2 :=
  affine_shear_conv_two hq (R := T) (a := x) (b := T) (u := x) (v := (T + x) / 2)
    (α := 1 / 2) (β := -1) (γ := x / 2) (hx.trans hxT) (by norm_num) hxT hx
    (by linarith) (by linarith)
    (c := fun _ ↦ x) (d := fun t ↦ (t + x) / 2) (e := fun τ ↦ 2 * τ - x) (f := fun _ ↦ T)
    continuous_const (by fun_prop) (fun _ _ ↦ le_rfl) (fun _ ht ↦ by linarith [ht.2])
    (fun _ ht ↦ by linarith [ht.1]) (fun _ hτ ↦ by linarith [hτ.2])
    (fun τ hτ _ ↦ ⟨fun ⟨_, h2, _, h4⟩ ↦ ⟨by linarith, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith [hτ.1], h2, hτ.1, by linarith⟩⟩)
    (fun _ _ ↦ ⟨by linarith, by linarith⟩) (fun _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
    (φ := fun t τ ↦ (t + x) / 2 - τ) (fun _ _ ↦ by ring)

private lemma convInt3_temporal_package {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {x T : ℝ} (hx : 0 ≤ x) (hxT : x ≤ T) :
    (∀ᵐ t ∂volume.restrict (Ioo x T), IntervalIntegrable
      (fun τ ↦ (qCLM q τ).comp (qCLM q ((t - x) / 2 + τ))) volume 0 x) ∧
    IntegrableOn (fun t ↦ convInt3 q x t) (Icc x T) volume ∧
    (∫ t in x..T, ‖convInt3 q x t‖) ≤ 2 * (∫ s in (0 : ℝ)..T, ‖qCLM q s‖) ^ 2 :=
  affine_shear_conv_two hq (R := T) (a := x) (b := T) (u := 0) (v := x)
    (α := 1 / 2) (β := 1) (γ := -(x / 2)) (hx.trans hxT) (by norm_num) hxT le_rfl hx hxT
    (c := fun _ ↦ 0) (d := fun _ ↦ x) (e := fun _ ↦ x) (f := fun _ ↦ T)
    continuous_const continuous_const (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ _ ↦ hx)
    (fun _ _ ↦ hxT)
    (fun _ hτ _ ↦ ⟨fun ⟨h1, h2, _, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hτ.1, hτ.2⟩⟩)
    (fun _ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2, hxT]⟩)
    (fun _ hτ ↦ ⟨by linarith [hτ.1, hxT], by linarith [hτ.2, hxT]⟩)
    (φ := fun t τ ↦ (t - x) / 2 + τ) (fun _ _ ↦ by ring)

/-- Spatial and temporal local summability of the three quadratic potential convolution integrals
for $q \in L_{1,\mathrm{loc}}([0,\infty); \mathbb{M}^n_{\mathbb{C}})$. -/
theorem lemma_convolution {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    (∀ t : ℝ, 0 ≤ t →
      IntegrableOn (fun x ↦ convInt1 q x t) (Icc 0 t) volume ∧
      IntegrableOn (fun x ↦ convInt2 q x t) (Icc 0 t) volume ∧
      IntegrableOn (fun x ↦ convInt3 q x t) (Icc 0 t) volume) ∧
    (∀ x : ℝ, 0 ≤ x →
      LocallyIntegrableOn (fun t ↦ convInt1 q x t) (Ici x) volume ∧
      LocallyIntegrableOn (fun t ↦ convInt2 q x t) (Ici x) volume ∧
      LocallyIntegrableOn (fun t ↦ convInt3 q x t) (Ici x) volume) :=
  ⟨fun _ ht ↦ ⟨(convInt1_spatial_package hq ht).2.1,
      (convInt2_spatial_package hq ht).2.1, (convInt3_spatial_package hq ht).2.1⟩,
    fun _ hx ↦
      ⟨locallyIntegrableOn_Ici_of_Icc fun _ hxT ↦ (convInt1_temporal_package hq hx hxT).2.1,
      locallyIntegrableOn_Ici_of_Icc fun _ hxT ↦ (convInt2_temporal_package hq hx hxT).2.1,
      locallyIntegrableOn_Ici_of_Icc fun _ hxT ↦ (convInt3_temporal_package hq hx hxT).2.1⟩⟩

/-! ### 2. Spatial and Temporal Integrability of $\tilde w_{tt}$ and $\tilde w_{xx}$ -/

private lemma integrableOn_qCLM_affine_Icc {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {a b α c : ℝ} (hab : a ≤ b) (hα : α ≠ 0)
    (hnonneg : ∀ y ∈ Icc a b, 0 ≤ α * y + c) {φ : ℝ → ℝ} (hφ : ∀ y, φ y = α * y + c) :
    IntegrableOn (fun y ↦ qCLM q (φ y)) (Icc a b) volume :=
  ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
    (intervalIntegrable_qCLM_affine_op hq hα (hnonneg a (left_mem_Icc.mpr hab))
      (hnonneg b (right_mem_Icc.mpr hab)))).congr_fun
    (fun y _ ↦ (congrArg (qCLM q) (hφ y)).symm) measurableSet_Icc

private lemma integrableOn_qCLM_affine_comp_cont {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {a b α c : ℝ} (hab : a ≤ b) (hα : α ≠ 0)
    (hnonneg : ∀ y ∈ Icc a b, 0 ≤ α * y + c) {φ : ℝ → ℝ} (hφ : ∀ y, φ y = α * y + c)
    {u : ℝ → OpMat n} (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun y ↦ (qCLM q (φ y)).comp (u y)) (Icc a b) volume ∧
    IntegrableOn (fun y ↦ (u y).comp (qCLM q (φ y))) (Icc a b) volume := by
  have hq_on := integrableOn_qCLM_affine_Icc hq hab hα hnonneg hφ
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  have hdom : IntegrableOn (fun y ↦ ‖qCLM q (φ y)‖ * max M 0) (Icc a b) volume :=
    hq_on.norm.mul_const (max M 0)
  have hbound : ∀ᵐ y ∂volume.restrict (Icc a b),
      ‖(qCLM q (φ y)).comp (u y)‖ ≤ ‖qCLM q (φ y)‖ * max M 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left ((hM y hy).trans (le_max_left M 0)) (norm_nonneg _))
  refine ⟨hdom.mono' (continuous_comp_opMat_left.comp_aestronglyMeasurable
      (hq_on.aestronglyMeasurable.prodMk (hu.aestronglyMeasurable measurableSet_Icc))) hbound,
    hdom.mono' (continuous_comp_opMat_left.comp_aestronglyMeasurable
      ((hu.aestronglyMeasurable measurableSet_Icc).prodMk hq_on.aestronglyMeasurable)) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_right ((hM y hy).trans (le_max_left M 0)) (norm_nonneg _)).trans_eq
      (mul_comm _ _))

private lemma continuousOn_intervalIntegral_qCLM {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {R a b : ℝ} (hR : 0 ≤ R)
    (c d : ℝ → ℝ) (hc : ContinuousOn c (Icc a b)) (hd : ContinuousOn d (Icc a b))
    (hc_mem : ∀ y ∈ Icc a b, c y ∈ Icc 0 R) (hd_mem : ∀ y ∈ Icc a b, d y ∈ Icc 0 R) :
    ContinuousOn (fun y ↦ ∫ τ in (c y)..(d y), qCLM q τ) (Icc a b) := by
  have hint := hq.intervalIntegrable le_rfl hR
  have hP : ContinuousOn (fun z : ℝ ↦ ∫ τ in (0 : ℝ)..z, qCLM q τ) (Icc 0 R) := by
    have hp := intervalIntegral.continuousOn_primitive_interval'
      (b₁ := (0 : ℝ)) (b₂ := R) hint left_mem_uIcc
    rwa [uIcc_of_le hR] at hp
  refine ((hP.comp hd hd_mem).sub (hP.comp hc hc_mem)).congr fun y hy ↦ ?_
  have hc_u : c y ∈ uIcc 0 R := by rw [uIcc_of_le hR]; exact hc_mem y hy
  have hd_u : d y ∈ uIcc 0 R := by rw [uIcc_of_le hR]; exact hd_mem y hy
  exact (intervalIntegral.integral_interval_sub_left
    (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc hd_u))
    (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc hc_u))).symm

private lemma integrableOn_wtTT_slice {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {a b R α₁ c₁ α₂ c₂ : ℝ} (hab : a ≤ b) (hR : 0 ≤ R)
    (xFn tFn : ℝ → ℝ)
    (hx_cont : ContinuousOn xFn (Icc a b)) (ht_cont : ContinuousOn tFn (Icc a b))
    (hxt_tri : ∀ y ∈ Icc a b, (xFn y, tFn y) ∈ spacetimeTri R)
    (hφ₁ : ∀ y, (tFn y - xFn y) / 2 = α₁ * y + c₁)
    (hφ₂ : ∀ y, (tFn y + xFn y) / 2 = α₂ * y + c₂)
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (hae1 : ∀ᵐ y ∂volume.restrict (Ioo a b), IntervalIntegrable
      (fun τ ↦ (qCLM q τ).comp (qCLM q ((tFn y - xFn y) / 2 - τ)))
      volume 0 ((tFn y - xFn y) / 2))
    (hae2 : ∀ᵐ y ∂volume.restrict (Ioo a b), IntervalIntegrable
      (fun τ ↦ (qCLM q τ).comp (qCLM q ((tFn y + xFn y) / 2 - τ)))
      volume (xFn y) ((tFn y + xFn y) / 2))
    (hae3 : ∀ᵐ y ∂volume.restrict (Ioo a b), IntervalIntegrable
      (fun τ ↦ (qCLM q τ).comp (qCLM q ((tFn y - xFn y) / 2 + τ))) volume 0 (xFn y))
    (hi_c1 : IntegrableOn (fun y ↦ convInt1 q (xFn y) (tFn y)) (Icc a b) volume)
    (hi_c2 : IntegrableOn (fun y ↦ convInt2 q (xFn y) (tFn y)) (Icc a b) volume)
    (hi_c3 : IntegrableOn (fun y ↦ convInt3 q (xFn y) (tFn y)) (Icc a b) volume) :
    IntegrableOn (fun y ↦ wtTT q (xFn y) (tFn y)) (Icc a b) volume := by
  have hm_cont : ContinuousOn (fun y ↦ (tFn y - xFn y) / 2) (Icc a b) :=
    (ht_cont.sub hx_cont).div_const 2
  have hp_cont : ContinuousOn (fun y ↦ (tFn y + xFn y) / 2) (Icc a b) :=
    (ht_cont.add hx_cont).div_const 2
  have hm_nn : ∀ y ∈ Icc a b, 0 ≤ α₁ * y + c₁ := fun y hy ↦ by
    rw [← hφ₁ y]; linarith [(hxt_tri y hy).2.1]
  have hp_nn : ∀ y ∈ Icc a b, 0 ≤ α₂ * y + c₂ := fun y hy ↦ by
    rw [← hφ₂ y]; linarith [(hxt_tri y hy).1, (hxt_tri y hy).2.1]
  have hm_mem : ∀ y ∈ Icc a b, (tFn y - xFn y) / 2 ∈ Icc 0 R := fun y hy ↦
    ⟨by linarith [(hxt_tri y hy).2.1], by linarith [(hxt_tri y hy).1, (hxt_tri y hy).2.2]⟩
  have hp_mem : ∀ y ∈ Icc a b, (tFn y + xFn y) / 2 ∈ Icc 0 R := fun y hy ↦
    ⟨by linarith [(hxt_tri y hy).1, (hxt_tri y hy).2.1],
      by linarith [(hxt_tri y hy).2.1, (hxt_tri y hy).2.2]⟩
  have hx_mem : ∀ y ∈ Icc a b, xFn y ∈ Icc 0 R := fun y hy ↦
    ⟨(hxt_tri y hy).1, (hxt_tri y hy).2.1.trans (hxt_tri y hy).2.2⟩
  have hi_w1 := (integrableOn_qCLM_affine_comp_cont hq hab hα₁ hm_nn hφ₁
    ((continuousOn_wOp hq R).comp (hm_cont.prodMk hm_cont)
      fun y hy ↦ ⟨(hm_mem y hy).1, le_rfl, (hm_mem y hy).2⟩)).1
  have hi_w2 := (integrableOn_qCLM_affine_comp_cont hq hab hα₂ hp_nn hφ₂
    ((continuousOn_wOp hq R).comp (hp_cont.prodMk hp_cont)
      fun y hy ↦ ⟨(hp_mem y hy).1, le_rfl, (hp_mem y hy).2⟩)).1
  have hi_f1 := (integrableOn_qCLM_affine_comp_cont hq hab hα₂ hp_nn hφ₂
    (continuousOn_intervalIntegral_qCLM hq hR xFn _ hx_cont hp_cont hx_mem hp_mem)).2
  have hi_f2 := (integrableOn_qCLM_affine_comp_cont hq hab hα₁ hm_nn hφ₁
    (continuousOn_intervalIntegral_qCLM hq hR (fun _ ↦ 0) xFn continuousOn_const hx_cont
      (fun _ _ ↦ ⟨le_rfl, hR⟩) hx_mem)).2
  have hi_f3 := (integrableOn_qCLM_affine_comp_cont hq hab hα₁ hm_nn hφ₁
    (continuousOn_intervalIntegral_qCLM hq hR (fun _ ↦ 0) _ continuousOn_const hm_cont
      (fun _ _ ↦ ⟨le_rfl, hR⟩) hm_mem)).2
  have hi_hat : IntegrableOn (fun y ↦ wHatOp q (xFn y) (tFn y)) (Icc a b) volume :=
    ((continuousOn_wHatOp hq R).comp (hx_cont.prodMk ht_cont) hxt_tri).integrableOn_Icc
  have hi_rhs : IntegrableOn _ (Icc a b) volume :=
    (((hi_w1.smul (1 / 4 : ℂ)).sub (hi_w2.smul (1 / 4 : ℂ))).add
      (((((hi_f1.sub hi_f2).sub hi_f3).add hi_c3).add hi_c1).sub hi_c2 |>.smul
        (1 / 8 : ℂ))).add hi_hat
  refine IntegrableOn.congr_set_ae ((hi_rhs.mono_set Ioo_subset_Icc_self).congr ?_)
    Ioo_ae_eq_Icc.symm
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae3, hae1, hae2] with y hy h3 h1 h2
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  have hy_cc := Ioo_subset_Icc_self hy
  have heq := wtTT_eq hq (hxt_tri y hy_cc).1 (hxt_tri y hy_cc).2.1 h3 h1 h2
  rw [← convInt3_def, ← convInt1_def, ← convInt2_def] at heq; exact heq.symm

/-- Spatial integrability of $\tilde w_{tt}(\cdot, t)$ on $[0, t]$ for every $t \ge 0$. -/
theorem integrableOn_wtTT_x {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun x ↦ wtTT q x t) (Icc 0 t) volume := by
  obtain ⟨hae1, hi_c1, _⟩ := convInt1_spatial_package hq ht
  obtain ⟨hae2, hi_c2, _⟩ := convInt2_spatial_package hq ht
  obtain ⟨hae3, hi_c3, _⟩ := convInt3_spatial_package hq ht
  exact integrableOn_wtTT_slice hq ht ht id (fun _ ↦ t)
    continuousOn_id continuousOn_const (fun _ hx ↦ ⟨hx.1, hx.2, le_rfl⟩)
    (α₁ := -(1 / 2)) (c₁ := t / 2) (α₂ := 1 / 2) (c₂ := t / 2)
    (fun y ↦ by dsimp [id]; ring) (fun y ↦ by dsimp [id]; ring)
    (by norm_num) (by norm_num) hae1 hae2 hae3 hi_c1 hi_c2 hi_c3

/-- Spatial integrability of $\tilde w_{xx}(\cdot, t)$ on $[0, t]$ for every $t \ge 0$. -/
theorem integrableOn_wtXX_x {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun x ↦ wtXX q x t) (Icc 0 t) volume := by
  have hw_xt : ContinuousOn (fun x ↦ wOp q x t) (Icc 0 t) :=
    (continuousOn_wOp hq t).comp (f := fun x : ℝ ↦ (x, t)) (by fun_prop)
      fun _ hx ↦ ⟨hx.1, hx.2, le_rfl⟩
  have hi_qw := (integrableOn_qCLM_affine_comp_cont hq ht (α := 1) (c := 0) one_ne_zero
    (fun _ hx ↦ by linarith [hx.1]) (φ := id) (fun _ ↦ by dsimp; ring) hw_xt).1
  exact ((integrableOn_wtTT_x hq ht).add hi_qw).congr_fun
    (fun x _ ↦ (wtXX_def q x t).symm) measurableSet_Icc

private lemma norm_wtTT_sum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A₁ A₂ F₁ F₂ F₃ C₃ C₁ C₂ H : E) :
    ‖A₁ - A₂ + (1 / 8 : ℂ) • (F₁ - F₂ - F₃ + C₃ + C₁ - C₂) + H‖ ≤
      ‖A₁‖ + ‖A₂‖ + (1 / 8 : ℝ) * (‖F₁‖ + ‖F₂‖ + ‖F₃‖ + ‖C₃‖ + ‖C₁‖ + ‖C₂‖) + ‖H‖ := by
  have h1 : ‖A₁ - A₂ + (1 / 8 : ℂ) • (F₁ - F₂ - F₃ + C₃ + C₁ - C₂) + H‖ ≤
      ‖A₁ - A₂ + (1 / 8 : ℂ) • (F₁ - F₂ - F₃ + C₃ + C₁ - C₂)‖ + ‖H‖ := norm_add_le _ _
  have h1' : ‖A₁ - A₂ + (1 / 8 : ℂ) • (F₁ - F₂ - F₃ + C₃ + C₁ - C₂)‖ ≤
      ‖A₁ - A₂‖ + ‖(1 / 8 : ℂ) • (F₁ - F₂ - F₃ + C₃ + C₁ - C₂)‖ := norm_add_le _ _
  rw [norm_smul, show ‖(1 / 8 : ℂ)‖ = (1 / 8 : ℝ) by norm_num] at h1'
  have h2 : ‖F₁ - F₂ - F₃ + C₃ + C₁ - C₂‖ ≤ ‖F₁‖ + ‖F₂‖ + ‖F₃‖ + ‖C₃‖ + ‖C₁‖ + ‖C₂‖ := by
    linarith [norm_sub_le (F₁ - F₂ - F₃ + C₃ + C₁) C₂, norm_add_le (F₁ - F₂ - F₃ + C₃) C₁,
      norm_add_le (F₁ - F₂ - F₃) C₃, norm_sub_le (F₁ - F₂) F₃, norm_sub_le F₁ F₂]
  linarith [norm_sub_le A₁ A₂]

private lemma wtTT_temporal_package {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {x T : ℝ} (hT : 0 ≤ T) (hx : 0 ≤ x) (hxT : x ≤ T) :
    IntegrableOn (fun t ↦ wtTT q x t) (Icc x T) volume ∧
    ∫ t in x..T, ‖wtTT q x t‖ ≤
      2 * ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..T, ‖qCLM q s‖) *
        sSup ((fun p : ℝ × ℝ ↦ ‖wOp q p.1 p.2‖) '' spacetimeTri T) +
      6 * ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..T, ‖qCLM q s‖) ^ 2 +
      9 * T * ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..T, ‖qCLM q s‖) ^ 2 *
        sSup ((fun p : ℝ × ℝ ↦ ‖wOp q p.1 p.2‖) '' spacetimeTri T) := by
  obtain ⟨hae1, hi_c1, hb_c1⟩ := convInt1_temporal_package hq hx hxT
  obtain ⟨hae2, hi_c2, hb_c2⟩ := convInt2_temporal_package hq hx hxT
  obtain ⟨hae3, hi_c3, hb_c3⟩ := convInt3_temporal_package hq hx hxT
  have hi_cc : IntegrableOn (fun t ↦ wtTT q x t) (Icc x T) volume :=
    integrableOn_wtTT_slice hq hxT hT (fun _ ↦ x) id
      continuousOn_const continuousOn_id (fun _ ht ↦ ⟨hx, ht.1, ht.2⟩)
      (α₁ := 1 / 2) (c₁ := -(x / 2)) (α₂ := 1 / 2) (c₂ := x / 2)
      (fun y ↦ by dsimp [id]; ring) (fun y ↦ by dsimp [id]; ring)
      (by norm_num) (by norm_num) hae1 hae2 hae3 hi_c1 hi_c2 hi_c3
  refine ⟨hi_cc, ?_⟩
  let I : ℝ := ∫ s in (0 : ℝ)..T, ‖qCLM q s‖
  let a₁ : ℝ := (1 / 2 : ℝ) * I
  let b₄ : ℝ := sSup ((fun p : ℝ × ℝ ↦ ‖wOp q p.1 p.2‖) '' spacetimeTri T)
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg hT fun s _ ↦ norm_nonneg (qCLM q s)
  have hbdd : BddAbove ((fun p : ℝ × ℝ ↦ ‖wOp q p.1 p.2‖) '' spacetimeTri T) :=
    ((isCompact_spacetimeTri T).image_of_continuousOn ((continuousOn_wOp hq T).norm)).bddAbove
  have hw_le : ∀ y s, (y, s) ∈ spacetimeTri T → ‖wOp q y s‖ ≤ b₄ :=
    fun y s h ↦ le_csSup hbdd ⟨(y, s), h, rfl⟩
  have hb₄_nn : 0 ≤ b₄ := (norm_nonneg (wOp q 0 0)).trans (hw_le 0 0 ⟨le_rfl, le_rfl, hT⟩)
  let qm (t : ℝ) : ℝ := ‖qCLM q ((t - x) / 2)‖
  let qp (t : ℝ) : ℝ := ‖qCLM q ((t + x) / 2)‖
  have hqm_ii : IntervalIntegrable qm volume x T :=
    ((intervalIntegrable_qCLM_affine_op hq (a := x) (b := T) (α := 1 / 2) (c := -(x / 2))
      (by norm_num) (by linarith) (by linarith)).norm).congr fun t _ ↦ by
        dsimp only [qm]; rw [show (1 / 2 : ℝ) * t + -(x / 2) = (t - x) / 2 by ring]
  have hqp_ii : IntervalIntegrable qp volume x T :=
    ((intervalIntegrable_qCLM_affine_op hq (a := x) (b := T) (α := 1 / 2) (c := x / 2)
      (by norm_num) (by linarith) (by linarith)).norm).congr fun t _ ↦ by
        dsimp only [qp]; rw [show (1 / 2 : ℝ) * t + x / 2 = (t + x) / 2 by ring]
  have hc1_ii := (intervalIntegrable_iff_integrableOn_Icc_of_le hxT).mpr hi_c1.norm
  have hc2_ii := (intervalIntegrable_iff_integrableOn_Icc_of_le hxT).mpr hi_c2.norm
  have hc3_ii := (intervalIntegrable_iff_integrableOn_Icc_of_le hxT).mpr hi_c3.norm
  have hcs_ii := (hc3_ii.add hc1_ii).add hc2_ii
  let c_m : ℝ := (1 / 4 : ℝ) * b₄ + (1 / 4 : ℝ) * I
  let c_p : ℝ := (1 / 4 : ℝ) * b₄ + (1 / 8 : ℝ) * I
  let c_h : ℝ := (9 / 4 : ℝ) * I ^ 2 * b₄
  let maj (t : ℝ) : ℝ := (c_m * qm t + c_p * qp t) +
    (1 / 8 : ℝ) * (‖convInt3 q x t‖ + ‖convInt1 q x t‖ + ‖convInt2 q x t‖) + c_h
  have hmaj_ii : IntervalIntegrable maj volume x T :=
    (((hqm_ii.const_mul c_m).add (hqp_ii.const_mul c_p)).add
      (hcs_ii.const_mul (1 / 8))).add intervalIntegrable_const
  have hmono : (∫ t in x..T, ‖wtTT q x t‖) ≤ ∫ t in x..T, maj t := by
    rw [intervalIntegral.integral_of_le hxT, intervalIntegral.integral_of_le hxT,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_mono_ae_restrict (hi_cc.mono_set Ioo_subset_Icc_self).norm
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hxT).mp hmaj_ii).mono_set
        Ioo_subset_Icc_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae3, hae1, hae2] with t ht h3 h1 h2
    have heq := wtTT_eq hq hx ht.1.le h3 h1 h2
    rw [← convInt3_def, ← convInt1_def, ← convInt2_def] at heq; rw [heq]
    have htri := norm_wtTT_sum_le
      ((1 / 4 : ℂ) • (qCLM q ((t - x) / 2)).comp (wOp q ((t - x) / 2) ((t - x) / 2)))
      ((1 / 4 : ℂ) • (qCLM q ((t + x) / 2)).comp (wOp q ((t + x) / 2) ((t + x) / 2)))
      ((∫ τ in x..((t + x) / 2), qCLM q τ).comp (qCLM q ((t + x) / 2)))
      ((∫ τ in (0 : ℝ)..x, qCLM q τ).comp (qCLM q ((t - x) / 2)))
      ((∫ τ in (0 : ℝ)..((t - x) / 2), qCLM q τ).comp (qCLM q ((t - x) / 2)))
      (convInt3 q x t) (convInt1 q x t) (convInt2 q x t) (wHatOp q x t)
    have hA : ∀ (s : ℝ), s ∈ Icc 0 T →
        ‖(1 / 4 : ℂ) • (qCLM q s).comp (wOp q s s)‖ ≤ (1 / 4 : ℝ) * b₄ * ‖qCLM q s‖ :=
      fun s hs ↦ by
        rw [norm_smul, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
        have h := (ContinuousLinearMap.opNorm_comp_le (qCLM q s) (wOp q s s)).trans
          (mul_le_mul_of_nonneg_left (hw_le s s ⟨hs.1, le_rfl, hs.2⟩) (norm_nonneg (qCLM q s)))
        linarith
    have hfac : ∀ {u v s : ℝ}, 0 ≤ u → u ≤ v → v ≤ T →
        ‖(∫ τ in u..v, qCLM q τ).comp (qCLM q s)‖ ≤ I * ‖qCLM q s‖ := fun hu huv hvT ↦
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
        ((intervalIntegral.norm_integral_le_integral_norm huv).trans
          (integral_norm_qCLM_subinterval_le hq hu huv hvT)) (norm_nonneg _))
    have hA1 := hA ((t - x) / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hA2 := hA ((t + x) / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hF1 := hfac (u := x) (v := (t + x) / 2) (s := (t + x) / 2)
      hx (by linarith [ht.1]) (by linarith [ht.2])
    have hF2 := hfac (u := 0) (v := x) (s := (t - x) / 2) le_rfl hx hxT
    have hF3 := hfac (u := 0) (v := (t - x) / 2) (s := (t - x) / 2)
      le_rfl (by linarith [ht.1]) (by linarith [ht.2])
    have hH : ‖wHatOp q x t‖ ≤ c_h := norm_wHatOp_le_sSup hq ⟨hx, ht.1.le, ht.2.le⟩
    dsimp only [maj, c_m, c_p, qm, qp] at *; linarith
  have hmaj_eval : (∫ t in x..T, maj t) = c_m * (∫ t in x..T, qm t) + c_p * (∫ t in x..T, qp t) +
      (1 / 8 : ℝ) * ((∫ t in x..T, ‖convInt3 q x t‖) + (∫ t in x..T, ‖convInt1 q x t‖) +
        (∫ t in x..T, ‖convInt2 q x t‖)) + (T - x) * c_h := by
    dsimp only [maj]
    rw [intervalIntegral.integral_add (((hqm_ii.const_mul c_m).add (hqp_ii.const_mul c_p)).add
        (hcs_ii.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_add ((hqm_ii.const_mul c_m).add (hqp_ii.const_mul c_p))
        (hcs_ii.const_mul _),
      intervalIntegral.integral_add (hqm_ii.const_mul c_m) (hqp_ii.const_mul c_p),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hc3_ii.add hc1_ii) hc2_ii,
      intervalIntegral.integral_add hc3_ii hc1_ii, intervalIntegral.integral_const, smul_eq_mul]
  have hq_aff_le : ∀ c : ℝ, (1 / 2 : ℝ) * x + c ∈ Icc 0 T → (1 / 2 : ℝ) * T + c ∈ Icc 0 T →
      (∫ t in x..T, ‖qCLM q ((1 / 2 : ℝ) * t + c)‖) ≤ 2 * I := fun c h1 h2 ↦ by
    simpa [show |(1 / 2 : ℝ)|⁻¹ = 2 by norm_num] using
      integral_norm_qCLM_affine_le hq hxT (R := T) (α := 1 / 2) (c := c) (by norm_num) h1 h2
  have hqm_le : (∫ t in x..T, qm t) ≤ 2 * I :=
    (le_of_eq (intervalIntegral.integral_congr fun t _ ↦ by
      dsimp only [qm]; rw [show (t - x) / 2 = (1 / 2 : ℝ) * t + -(x / 2) by ring])).trans
      (hq_aff_le (-(x / 2)) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  have hqp_le : (∫ t in x..T, qp t) ≤ 2 * I :=
    (le_of_eq (intervalIntegral.integral_congr fun t _ ↦ by
      dsimp only [qp]; rw [show (t + x) / 2 = (1 / 2 : ℝ) * t + x / 2 by ring])).trans
      (hq_aff_le (x / 2) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  have hcm_nn : 0 ≤ c_m := by positivity
  have hcp_nn : 0 ≤ c_p := by positivity
  have hch_le : (T - x) * c_h ≤ T * c_h :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  calc (∫ t in x..T, ‖wtTT q x t‖) ≤ ∫ t in x..T, maj t := hmono
    _ ≤ c_m * (2 * I) + c_p * (2 * I) + (1 / 8 : ℝ) * (6 * I ^ 2) + T * c_h := by
        rw [hmaj_eval]
        have hm1 := mul_le_mul_of_nonneg_left hqm_le hcm_nn
        have hm2 := mul_le_mul_of_nonneg_left hqp_le hcp_nn
        linarith
    _ = 2 * a₁ * b₄ + 6 * a₁ ^ 2 + 9 * T * a₁ ^ 2 * b₄ := by
        dsimp only [c_m, c_p, c_h, a₁]; ring

/-- Temporal integrability of $\tilde w_{tt}(x, \cdot)$ on $[x, T]$ for $0 \le x \le T$. -/
theorem integrableOn_wtTT_t {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {x T : ℝ} (hx : 0 ≤ x) (hxT : x ≤ T) :
    IntegrableOn (fun t ↦ wtTT q x t) (Icc x T) volume :=
  (wtTT_temporal_package hq (hx.trans hxT) hx hxT).1

/-- Temporal integrability of $\tilde w_{xx}(x, \cdot)$ on $[x, T]$ for $0 \le x \le T$. -/
theorem integrableOn_wtXX_t {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {x T : ℝ} (hx : 0 ≤ x) (hxT : x ≤ T) :
    IntegrableOn (fun t ↦ wtXX q x t) (Icc x T) volume := by
  let L := (ContinuousLinearMap.compL ℂ (Vec n) (Vec n) (Vec n)) (qCLM q x)
  have hcont : ContinuousOn (fun t ↦ (qCLM q x).comp (wOp q x t)) (Icc x T) :=
    L.continuous.comp_continuousOn ((continuousOn_wOp hq T).comp
      (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦ ⟨hx, ht.1, ht.2⟩)
  exact ((integrableOn_wtTT_t hq hx hxT).add hcont.integrableOn_Icc).congr_fun
    (fun t _ ↦ (wtXX_def q x t).symm) measurableSet_Icc

/-- Local temporal integrability of $\tilde w_{tt}(x, \cdot)$ on $[x, \infty)$ for $x \ge 0$. -/
theorem locallyIntegrableOn_wtTT_t {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {x : ℝ} (hx : 0 ≤ x) :
    LocallyIntegrableOn (fun t ↦ wtTT q x t) (Ici x) volume :=
  locallyIntegrableOn_Ici_of_Icc fun _ hxT ↦ integrableOn_wtTT_t hq hx hxT

/-- Uniform temporal $L^1$ bound on $\tilde w_{tt}(x, \cdot)$ for $x \in [0, T]$ in terms of
$a_1 = \frac{1}{2}\|q\|_{L^1([0,T])}$ and $b_4 = \|w\|_{C(\Delta_T)}$. -/
theorem integral_norm_wtTT_le {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {T x : ℝ} (hT : 0 ≤ T) (hx : x ∈ Icc 0 T) :
    let a₁ := (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..T, ‖qCLM q s‖
    let b₄ := sSup ((fun p : ℝ × ℝ ↦ ‖wOp q p.1 p.2‖) '' spacetimeTri T)
    ∫ t in x..T, ‖wtTT q x t‖ ≤ 2 * a₁ * b₄ + 6 * a₁ ^ 2 + 9 * T * a₁ ^ 2 * b₄ :=
  (wtTT_temporal_package hq hT hx.1 hx.2).2

end Papers.arxiv_2503_09397
