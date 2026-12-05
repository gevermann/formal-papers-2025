module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, "On Approximate
   Representation of Fractional Brownian Motion", arXiv:2503.04575,
   https://arxiv.org/abs/2503.04575, DOI: https://doi.org/10.1007/s11009-025-10219-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04575.FractionalKernel

import PaperLib.Analysis.RadonTransform.AbelFunkInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Fractional Brownian Motion Kernel Covariance Representation

Formalization under standard Lean axioms of the covariance kernel representation
`R_H(t, τ) = ∫ k_H(t, θ) k_H(τ, θ) dθ` on `ℝ` and `[0, T]` for the Decreusefond–Üstünel kernel
`k_H` across `H ∈ (0, 1)` (`H < 1 / 2`, `H = 1 / 2`, and `H > 1 / 2`), from Konstantin A.
Rybakov, *On Approximate Representation of Fractional Brownian Motion* (`arXiv:2503.04575v3`,
`Rybakov_arXiv_v3.tex`).

## Main declarations

- `lintegral_fbmKernel_mul_eq_of_le`: Lebesgue integral representation for `0 ≤ τ ≤ t`.
- `integrable_fbmKernel_mul`: integrability of `θ ↦ k_H(t, θ) * k_H(τ, θ)` on `ℝ`.
- `integral_fbmKernel_mul_eq`, `integral_fbmKernel_mul_eq_fbmCov`: covariance identity on `ℝ`.
- `integral_Icc_fbmKernel_mul_eq`, `integral_Icc_fbmKernel_mul_eq_fbmCov`: covariance identity on
  `[0, T]`.

## Source correspondence

Read against `Rybakov_arXiv_v3.tex` (`arXiv:2503.04575v3`):
Section 2 (unlabelled covariance integral representation, lines 123–126).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_04575

open Filter MeasureTheory Set
open ProbabilityTheory (beta beta_pos fbmCov fbmCov_apply)
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Integral Helpers, Beta Kernel Representations, and Tonelli Splitting -/

section CovarianceHelpers

private lemma measurable_fbmKernel_right {H : ℝ} (hH : 0 < H) (t : ℝ) :
    Measurable (fbmKernel H t) :=
  (measurable_fbmKernel hH).comp (measurable_const.prodMk measurable_id)

private lemma fbmKernelConst_sq {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    fbmKernelConst H ^ 2 =
      2 * H * Real.Gamma (H + 1 / 2) * Real.Gamma (3 / 2 - H) / Real.Gamma (2 - 2 * H) := by
  rw [fbmKernelConst_def]
  refine Real.sq_sqrt ?_
  have p1 : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have p2 : 0 < Real.Gamma (3 / 2 - H) := Real.Gamma_pos_of_pos (by linarith)
  have p3 : 0 < Real.Gamma (2 - 2 * H) := Real.Gamma_pos_of_pos (by linarith)
  positivity

private lemma integral_Ioo_comp_mul_add {a b c d : ℝ} (hc : 0 < c) (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in Set.Ioo a b, f (c * x + d) =
      c⁻¹ * ∫ y in Set.Ioo (c * a + d) (c * b + d), f y := by
  have hle : c * a + d ≤ c * b + d := by nlinarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_mul_add f hc.ne' d, smul_eq_mul,
    intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]

private lemma setLIntegral_mul_setLIntegral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {s : Set α} {t : Set β}
    {f : α → ℝ≥0∞} {g : β → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x in s, f x ∂μ) * (∫⁻ y in t, g y ∂ν) =
      ∫⁻ p in s ×ˢ t, f p.1 * g p.2 ∂(μ.prod ν) := by
  rw [← Measure.prod_restrict]
  exact (lintegral_prod_mul hf.aemeasurable hg.aemeasurable).symm

private lemma setLIntegral_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {s : Set α} {t : Set β}
    {f : α → β → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    (∫⁻ x in s, ∫⁻ y in t, f x y ∂ν ∂μ) = ∫⁻ y in t, ∫⁻ x in s, f x y ∂μ ∂ν :=
  (setLIntegral_prod (Function.uncurry f) hf.aemeasurable).symm.trans
    (setLIntegral_prod_symm (Function.uncurry f) hf.aemeasurable)

private lemma setLIntegral_Ioo_prod_split {t τ : ℝ} (hτt : τ ≤ t)
    {G : ℝ → ℝ → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) :
    (∫⁻ p in Set.Ioo 0 t ×ˢ Set.Ioo 0 τ, G p.1 p.2) =
      (∫⁻ u in Set.Ioo 0 τ, ∫⁻ s in Set.Ioo u t, G s u) +
        (∫⁻ s in Set.Ioo 0 τ, ∫⁻ u in Set.Ioo s τ, G s u) := by
  let S : Set (ℝ × ℝ) := Set.Ioo 0 t ×ˢ Set.Ioo 0 τ
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = p.2}
  let U₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  let U₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hD : MeasurableSet D := (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hU₁ : MeasurableSet U₁ := measurableSet_lt measurable_snd measurable_fst
  have hU₂ : MeasurableSet U₂ := measurableSet_lt measurable_fst measurable_snd
  have hD_zero : ((volume : Measure ℝ).prod (volume : Measure ℝ)) D = 0 := by
    rw [Measure.prod_apply hD]
    have hpre : ∀ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' D) = 0 := fun x ↦ by
      have hset : Prod.mk x ⁻¹' D = {x} := by ext y; simp [D, eq_comm]
      rw [hset, measure_singleton]
    rw [show (fun x : ℝ ↦ (volume : Measure ℝ) (Prod.mk x ⁻¹' D)) = fun _ ↦ 0 from funext hpre]
    exact lintegral_zero
  have hae : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), p.1 ≠ p.2 := by
    rw [ae_iff]
    exact measure_mono_null (fun p hp ↦ by simpa [D] using hp) hD_zero
  have hsplit_ae : S.indicator (Function.uncurry G) =ᵐ[volume.prod volume]
      (S ∩ U₁).indicator (Function.uncurry G) + (S ∩ U₂).indicator (Function.uncurry G) := by
    filter_upwards [hae] with p hp
    dsimp only [Pi.add_apply]
    by_cases hpS : p ∈ S
    · rcases lt_or_gt_of_ne hp with h12 | h21
      · have hp1 : p ∉ S ∩ U₁ := fun h ↦ h12.not_gt h.2
        rw [Set.indicator_of_mem hpS, Set.indicator_of_notMem hp1,
          Set.indicator_of_mem (⟨hpS, h12⟩ : p ∈ S ∩ U₂), zero_add]
      · have hp2 : p ∉ S ∩ U₂ := fun h ↦ h21.not_gt h.2
        rw [Set.indicator_of_mem hpS, Set.indicator_of_mem (⟨hpS, h21⟩ : p ∈ S ∩ U₁),
          Set.indicator_of_notMem hp2, add_zero]
    · have hp1 : p ∉ S ∩ U₁ := fun h ↦ hpS h.1
      have hp2 : p ∉ S ∩ U₂ := fun h ↦ hpS h.1
      rw [Set.indicator_of_notMem hpS, Set.indicator_of_notMem hp1, Set.indicator_of_notMem hp2,
        add_zero]
  have hm1 : Measurable ((S ∩ U₁).indicator (Function.uncurry G)) := hG.indicator (hS.inter hU₁)
  have hm2 : Measurable ((S ∩ U₂).indicator (Function.uncurry G)) := hG.indicator (hS.inter hU₂)
  rw [← lintegral_indicator hS, Measure.volume_eq_prod]
  change (∫⁻ p, S.indicator (Function.uncurry G) p ∂volume.prod volume) = _
  rw [lintegral_congr_ae hsplit_ae]
  simp only [Pi.add_apply]
  rw [lintegral_add_left hm1]
  congr 1
  · rw [lintegral_prod_symm _ hm1.aemeasurable]
    have hcongr : (fun u : ℝ ↦ ∫⁻ s : ℝ, (S ∩ U₁).indicator (Function.uncurry G) (s, u)) =
        (Set.Ioo 0 τ).indicator (fun u : ℝ ↦ ∫⁻ s in Set.Ioo u t, G s u) := by
      ext u
      by_cases hu : u ∈ Set.Ioo 0 τ
      · rw [Set.indicator_of_mem hu, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun s ↦ ?_
        by_cases hs : s ∈ Set.Ioo u t
        · rw [Set.indicator_of_mem (⟨⟨⟨hu.1.trans hs.1, hs.2⟩, hu⟩, hs.1⟩ : (s, u) ∈ S ∩ U₁),
            Set.indicator_of_mem hs]; rfl
        · have hnmem : (s, u) ∉ S ∩ U₁ := fun h ↦ hs ⟨h.2, h.1.1.2⟩
          rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hs]
      · rw [Set.indicator_of_notMem hu]
        have hzero : (fun s : ℝ ↦ (S ∩ U₁).indicator (Function.uncurry G) (s, u)) = 0 := by
          ext s
          have hn : (s, u) ∉ S ∩ U₁ := fun h ↦ hu h.1.2
          rw [Set.indicator_of_notMem hn, Pi.zero_apply]
        rw [hzero]
        exact lintegral_zero
    rw [hcongr, lintegral_indicator measurableSet_Ioo]
  · rw [lintegral_prod _ hm2.aemeasurable]
    have hcongr : (fun s : ℝ ↦ ∫⁻ u : ℝ, (S ∩ U₂).indicator (Function.uncurry G) (s, u)) =
        (Set.Ioo 0 τ).indicator (fun s : ℝ ↦ ∫⁻ u in Set.Ioo s τ, G s u) := by
      ext s
      by_cases hs : s ∈ Set.Ioo 0 τ
      · rw [Set.indicator_of_mem hs, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : u ∈ Set.Ioo s τ
        · have hmem : (s, u) ∈ S ∩ U₂ :=
            ⟨⟨⟨hs.1, hs.2.trans_le hτt⟩, ⟨hs.1.trans hu.1, hu.2⟩⟩, hu.1⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hu]; rfl
        · have hnmem : (s, u) ∉ S ∩ U₂ := fun h ↦ hu ⟨h.2, h.1.2.2⟩
          rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hu]
      · rw [Set.indicator_of_notMem hs]
        have hzero : (fun u : ℝ ↦ (S ∩ U₂).indicator (Function.uncurry G) (s, u)) = 0 := by
          ext u
          have hn : (s, u) ∉ S ∩ U₂ := fun h ↦ hs ⟨h.1.1.1, h.2.trans h.1.2.2⟩
          rw [Set.indicator_of_notMem hn, Pi.zero_apply]
        rw [hzero]
        exact lintegral_zero
    rw [hcongr, lintegral_indicator measurableSet_Ioo]

private lemma lintegral_Ioo_sub_rpow_eq {H a b : ℝ} (hH0 : 0 < H) (hb0 : 0 ≤ b) (hba : b ≤ a) :
    (∫⁻ x in Set.Ioo 0 b, ENNReal.ofReal ((a - x) ^ (2 * H - 1))) =
      ENNReal.ofReal ((a ^ (2 * H) - (a - b) ^ (2 * H)) / (2 * H)) := by
  have hpow_int : IntervalIntegrable (fun x : ℝ ↦ (a - x) ^ (2 * H - 1)) volume 0 b := by
    have h0 : IntervalIntegrable (fun v : ℝ ↦ v ^ (2 * H - 1)) volume (a - b) a :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    simpa [sub_sub_cancel] using (h0.comp_sub_left a).symm
  have hpow_val : ∫ x in Set.Ioo 0 b, (a - x) ^ (2 * H - 1) =
      (a ^ (2 * H) - (a - b) ^ (2 * H)) / (2 * H) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb0,
      intervalIntegral.integral_comp_sub_left (fun v ↦ v ^ (2 * H - 1)) a, sub_zero,
      integral_rpow (Or.inl (by linarith)), show (2 * H - 1 : ℝ) + 1 = 2 * H by ring]
  rw [← hpow_val]
  refine (ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb0).mp hpow_int) ?_).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact Real.rpow_nonneg (sub_nonneg.mpr (hx.2.le.trans hba)) _

private lemma lintegral_Ioo_sub_left_rpow_eq {p a b : ℝ} (hp : -1 < p) (hab : a < b) :
    (∫⁻ x in Set.Ioo a b, ENNReal.ofReal ((x - a) ^ p)) =
      ENNReal.ofReal ((b - a) ^ (p + 1) / (p + 1)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hint : IntervalIntegrable (fun x : ℝ ↦ (x - a) ^ p) volume a b := by
    have h0 : IntervalIntegrable (fun v : ℝ ↦ v ^ p) volume 0 (b - a) :=
      intervalIntegral.intervalIntegrable_rpow' hp
    simpa [sub_self] using h0.comp_sub_right a
  have hval : ∫ x in Set.Ioo a b, (x - a) ^ p = (b - a) ^ (p + 1) / (p + 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_comp_sub_right (fun v ↦ v ^ p) a, sub_self,
      integral_rpow (Or.inl hp), Real.zero_rpow (by linarith), sub_zero]
  rw [← hval]
  refine (ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hint) ?_).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact Real.rpow_nonneg (sub_nonneg.mpr hx.1.le) _

private lemma lintegral_Ioo_rl_beta {H a b : ℝ} (hH0 : 0 < H) (hlt : H < 1 / 2) (hab : a < b) :
    (∫⁻ x in Set.Ioo a b, ENNReal.ofReal ((b - x) ^ (2 * H - 1) * (x - a) ^ (-2 * H))) =
      ENNReal.ofReal (Real.Gamma (2 * H) * Real.Gamma (1 - 2 * H)) := by
  have hint := MeasureTheory.integrableOn_Ioo_sub_rpow_mul_sub_rpow
    (α := 2 * H) (γ := 1 - 2 * H) (by linarith) (by linarith) hab
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo a b)]
      fun x : ℝ ↦ (b - x) ^ (2 * H - 1) * (x - a) ^ (-2 * H) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
      (Real.rpow_nonneg (sub_nonneg.mpr hx.1.le) _)
  have hval := MeasureTheory.riemannLiouvilleIntegral_sub_rpow (α := 2 * H) (β := -2 * H)
    (a := a) (x := b) (by linarith) (by linarith) hab
  rw [MeasureTheory.riemannLiouvilleIntegral_def, show (-2 * H : ℝ) + 1 = 1 - 2 * H by ring,
    show 2 * H + -2 * H + 1 = 1 by ring, show 2 * H + -2 * H = 0 by ring, Real.Gamma_one,
    div_one, Real.rpow_zero, mul_one] at hval
  have hG2H : Real.Gamma (2 * H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hval' : (∫ x in Set.Ioo a b, (b - x) ^ (2 * H - 1) * (x - a) ^ (-2 * H)) =
      Real.Gamma (2 * H) * Real.Gamma (1 - 2 * H) := by
    have hpull : (∫ x in Set.Ioo a b, ((b - x) ^ (2 * H - 1) / Real.Gamma (2 * H)) •
        (x - a) ^ (-2 * H)) =
        (Real.Gamma (2 * H))⁻¹ *
          ∫ x in Set.Ioo a b, (b - x) ^ (2 * H - 1) * (x - a) ^ (-2 * H) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      simp only [smul_eq_mul]; ring
    rw [hpull] at hval
    calc (∫ x in Set.Ioo a b, (b - x) ^ (2 * H - 1) * (x - a) ^ (-2 * H))
        = Real.Gamma (2 * H) * ((Real.Gamma (2 * H))⁻¹ *
            ∫ x in Set.Ioo a b, (b - x) ^ (2 * H - 1) * (x - a) ^ (-2 * H)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hG2H, one_mul]
      _ = _ := by rw [hval]
  rw [← hval']
  refine (ofReal_integral_eq_lintegral_ofReal ?_ hnn).symm
  refine hint.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
  rw [show 1 - 2 * H - 1 = -2 * H by ring]

private lemma lintegral_Ioo_indicator_kernel_inner {a θ : ℝ} (hθ0 : 0 < θ)
    {f : ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    (hF_eq : ∀ s : ℝ, F a θ s = if 0 < θ ∧ θ < s ∧ s < a then f s else 0) :
    (∫⁻ s in Set.Ioo θ a, ENNReal.ofReal (f s)) =
      ∫⁻ s in Set.Ioo 0 a, ENNReal.ofReal (F a θ s) := by
  have hsub : Set.Ioo θ a ⊆ Set.Ioo 0 a := Set.Ioo_subset_Ioo_left hθ0.le
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun s ↦ ?_
  by_cases hs : s ∈ Set.Ioo θ a
  · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hsub hs), hF_eq s]
    simp only [hθ0, hs.1, hs.2, and_self, ↓reduceIte]
  · rw [Set.indicator_of_notMem hs]
    by_cases hs' : s ∈ Set.Ioo 0 a
    · rw [Set.indicator_of_mem hs', hF_eq s]
      have hnot : ¬ (0 < θ ∧ θ < s ∧ s < a) := fun h ↦ hs ⟨h.2.1, h.2.2⟩
      simp [hnot]
    · rw [Set.indicator_of_notMem hs']

private lemma lintegral_fbmKernel_mul_split {H t τ c₀ p : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hc₀ : 0 ≤ c₀) (hτt : τ ≤ t)
    {F : ℝ → ℝ → ℝ → ℝ}
    (hF_meas : ∀ a, Measurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal (F a q.1 q.2)))
    (hpow : ∀ θ ∈ Set.Ioo 0 τ, θ ^ p * θ ^ p = θ ^ (2 * p))
    (hkern_lint : ∀ a θ : ℝ, θ ∈ Set.Ioo 0 a →
      ENNReal.ofReal (fbmKernel H a θ) =
        ENNReal.ofReal (c₀ * θ ^ p) * ∫⁻ s in Set.Ioo 0 a, ENNReal.ofReal (F a θ s)) :
    (∫⁻ θ : ℝ, ENNReal.ofReal (fbmKernel H t θ * fbmKernel H τ θ)) =
      ENNReal.ofReal (c₀ ^ 2) *
        ((∫⁻ u in Set.Ioo 0 τ, ∫⁻ s in Set.Ioo u t,
            ∫⁻ θ in Set.Ioo 0 τ,
              ENNReal.ofReal (θ ^ (2 * p)) *
                (ENNReal.ofReal (F t θ s) * ENNReal.ofReal (F τ θ u))) +
         (∫⁻ s in Set.Ioo 0 τ, ∫⁻ u in Set.Ioo s τ,
            ∫⁻ θ in Set.Ioo 0 τ,
              ENNReal.ofReal (θ ^ (2 * p)) *
                (ENNReal.ofReal (F t θ s) * ENNReal.ofReal (F τ θ u)))) := by
  have h1 : (fun θ : ℝ ↦ ENNReal.ofReal (fbmKernel H t θ * fbmKernel H τ θ)) =
      (Set.Ioo 0 τ).indicator (fun θ ↦ ENNReal.ofReal (fbmKernel H t θ * fbmKernel H τ θ)) := by
    ext θ
    by_cases hθ : θ ∈ Set.Ioo 0 τ
    · rw [Set.indicator_of_mem hθ]
    · rw [Set.indicator_of_notMem hθ]
      have hker0 : fbmKernel H τ θ = 0 := by
        simp only [fbmKernel_def]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hθ
      rw [hker0, mul_zero, ENNReal.ofReal_zero]
  rw [h1, lintegral_indicator measurableSet_Ioo]
  let G : ℝ → ℝ × ℝ → ℝ≥0∞ := fun θ q ↦
    ENNReal.ofReal (θ ^ (2 * p)) * (ENNReal.ofReal (F t θ q.1) * ENNReal.ofReal (F τ θ q.2))
  have hG_meas : Measurable (Function.uncurry G) := by
    have h1' : Measurable (fun r : ℝ × ℝ × ℝ ↦ ENNReal.ofReal (r.1 ^ (2 * p))) :=
      ENNReal.continuous_ofReal.measurable.comp (by fun_prop)
    have h2' : Measurable (fun r : ℝ × ℝ × ℝ ↦ ENNReal.ofReal (F t r.1 r.2.1)) :=
      (hF_meas t).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have h3' : Measurable (fun r : ℝ × ℝ × ℝ ↦ ENNReal.ofReal (F τ r.1 r.2.2)) :=
      (hF_meas τ).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact h1'.mul (h2'.mul h3')
  have houter : Measurable (fun θ : ℝ ↦ ∫⁻ q in Set.Ioo 0 t ×ˢ Set.Ioo 0 τ, G θ q) :=
    Measurable.lintegral_prod_right' hG_meas
  have hrewrite : (∫⁻ θ in Set.Ioo 0 τ, ENNReal.ofReal (fbmKernel H t θ * fbmKernel H τ θ)) =
      ENNReal.ofReal (c₀ ^ 2) *
        ∫⁻ θ in Set.Ioo 0 τ, ∫⁻ q in Set.Ioo 0 t ×ˢ Set.Ioo 0 τ, G θ q := by
    rw [← lintegral_const_mul _ houter]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hθ_t : θ ∈ Set.Ioo 0 t := ⟨hθ.1, hθ.2.trans_le hτt⟩
    rw [ENNReal.ofReal_mul (fbmKernel_nonneg hH0 hH1 t θ), hkern_lint t θ hθ_t, hkern_lint τ θ hθ]
    have hm_t : Measurable (fun s ↦ ENNReal.ofReal (F t θ s)) :=
      (hF_meas t).comp (measurable_const.prodMk measurable_id)
    have hm_τ : Measurable (fun u ↦ ENNReal.ofReal (F τ θ u)) :=
      (hF_meas τ).comp (measurable_const.prodMk measurable_id)
    have hnn_c : 0 ≤ c₀ * θ ^ p := mul_nonneg hc₀ (Real.rpow_nonneg hθ.1.le _)
    have hc_mul : ENNReal.ofReal (c₀ * θ ^ p) * ENNReal.ofReal (c₀ * θ ^ p) =
        ENNReal.ofReal (c₀ ^ 2) * ENNReal.ofReal (θ ^ (2 * p)) := by
      rw [← ENNReal.ofReal_mul hnn_c, ← ENNReal.ofReal_mul (sq_nonneg c₀)]
      congr 1
      calc (c₀ * θ ^ p) * (c₀ * θ ^ p) = c₀ ^ 2 * (θ ^ p * θ ^ p) := by ring
        _ = c₀ ^ 2 * θ ^ (2 * p) := by rw [hpow θ hθ]
    have hpull : (∫⁻ q in Set.Ioo 0 t ×ˢ Set.Ioo 0 τ, G θ q) =
        ENNReal.ofReal (θ ^ (2 * p)) *
          ∫⁻ q in Set.Ioo 0 t ×ˢ Set.Ioo 0 τ,
            ENNReal.ofReal (F t θ q.1) * ENNReal.ofReal (F τ θ q.2) :=
      lintegral_const_mul _ ((hm_t.comp measurable_fst).mul (hm_τ.comp measurable_snd))
    rw [hpull]
    calc (ENNReal.ofReal (c₀ * θ ^ p) *
            ∫⁻ s in Set.Ioo 0 t, ENNReal.ofReal (F t θ s)) *
          (ENNReal.ofReal (c₀ * θ ^ p) *
            ∫⁻ u in Set.Ioo 0 τ, ENNReal.ofReal (F τ θ u))
        = (ENNReal.ofReal (c₀ * θ ^ p) * ENNReal.ofReal (c₀ * θ ^ p)) *
            ((∫⁻ s in Set.Ioo 0 t, ENNReal.ofReal (F t θ s)) *
              ∫⁻ u in Set.Ioo 0 τ, ENNReal.ofReal (F τ θ u)) := by ring
      _ = ENNReal.ofReal (c₀ ^ 2) *
            (ENNReal.ofReal (θ ^ (2 * p)) *
              ∫⁻ q in Set.Ioo 0 t ×ˢ Set.Ioo 0 τ,
                ENNReal.ofReal (F t θ q.1) * ENNReal.ofReal (F τ θ q.2)) := by
          rw [hc_mul, setLIntegral_mul_setLIntegral hm_t hm_τ, ← Measure.volume_eq_prod, mul_assoc]
  have hswap := setLIntegral_swap (μ := volume) (ν := volume)
    (s := Set.Ioo 0 τ) (t := Set.Ioo 0 t ×ˢ Set.Ioo 0 τ) hG_meas
  have hK_meas : Measurable (Function.uncurry fun s u ↦ ∫⁻ θ in Set.Ioo 0 τ, G θ (s, u)) :=
    Measurable.lintegral_prod_left' (μ := volume.restrict (Set.Ioo 0 τ)) hG_meas
  rw [hrewrite, hswap, setLIntegral_Ioo_prod_split hτt hK_meas]

private lemma integrableOn_Ioo_sub_rpow_mul_rpow_right {a b c s t : ℝ} (ha : -1 < a) (hb : -1 < b)
    (hc : 0 ≤ c) (hst : s < t) (hs0 : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ (t - x) ^ a * (x - s) ^ b * x ^ c) (Set.Ioo s t) := by
  have hdom : IntegrableOn (fun x : ℝ ↦ t ^ c * ((t - x) ^ a * (x - s) ^ b)) (Set.Ioo s t) :=
    ((MeasureTheory.integrableOn_Ioo_sub_rpow_mul_sub_rpow (α := a + 1) (γ := b + 1)
      (by linarith) (by linarith) hst).congr_fun
      (fun x _ ↦ by rw [show a + 1 - 1 = a by ring, show b + 1 - 1 = b by ring])
      measurableSet_Ioo).const_mul _
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have htx : 0 ≤ t - x := sub_nonneg.mpr hx.2.le
  have hxs : 0 ≤ x - s := sub_nonneg.mpr hx.1.le
  have hx0 : 0 ≤ x := (hs0.trans hx.1).le
  rw [Real.norm_of_nonneg (by positivity)]
  calc (t - x) ^ a * (x - s) ^ b * x ^ c
      ≤ (t - x) ^ a * (x - s) ^ b * t ^ c :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0 hx.2.le hc) (by positivity)
    _ = t ^ c * ((t - x) ^ a * (x - s) ^ b) := by ring

private lemma fbmKernel_eq_integral_lt_half {H t θ : ℝ} (hH0 : 0 < H) (hlt : H < 1 / 2)
    (hθ0 : 0 < θ) (hθt : θ < t) :
    fbmKernel H t θ =
      (fbmKernelConst H / (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H))) * θ ^ (H - 1 / 2) *
        ∫ s in Set.Ioo θ t,
          (t - s) ^ (2 * H - 1) * (s - θ) ^ (1 / 2 - H - 1) * s ^ (1 / 2 - H) := by
  have hdt : 0 < t - θ := sub_pos.mpr hθt
  have hchg := integral_Ioo_comp_mul_add (a := 0) (b := 1) (c := t - θ) (d := θ) hdt zero_le_one
    (fun s : ℝ ↦ (t - s) ^ (2 * H - 1) * (s - θ) ^ (1 / 2 - H - 1) * s ^ (1 / 2 - H))
  rw [mul_zero, zero_add, mul_one, sub_add_cancel] at hchg
  have hmul : ∫ s in Set.Ioo θ t,
        (t - s) ^ (2 * H - 1) * (s - θ) ^ (1 / 2 - H - 1) * s ^ (1 / 2 - H) =
      (t - θ) * ∫ u in Set.Ioo (0 : ℝ) 1,
        (t - ((t - θ) * u + θ)) ^ (2 * H - 1) *
          (((t - θ) * u + θ) - θ) ^ (1 / 2 - H - 1) * ((t - θ) * u + θ) ^ (1 / 2 - H) := by
    rw [hchg, ← mul_assoc, mul_inv_cancel₀ hdt.ne', one_mul]
  have heul := Real.gaussHypergeometric_eq_euler_integral_left (b := H - 1 / 2)
    (a := 1 / 2 - H) (c := H + 1 / 2) (x := 1 - t / θ) (by linarith) (by linarith)
    (by rw [sub_lt_self_iff]; exact div_pos (hθ0.trans hθt) hθ0)
  rw [show H + 1 / 2 - (1 / 2 - H) = 2 * H by ring, neg_sub] at heul
  have hG1 : Real.Gamma (1 / 2 - H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (2 * H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG3 : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hcongr :
      (∫ u in Set.Ioo (0 : ℝ) 1,
        (t - ((t - θ) * u + θ)) ^ (2 * H - 1) *
          (((t - θ) * u + θ) - θ) ^ (1 / 2 - H - 1) * ((t - θ) * u + θ) ^ (1 / 2 - H)) =
      (t - θ) ^ (2 * H - 1 + (1 / 2 - H - 1)) * θ ^ (1 / 2 - H) *
        ∫ u in Set.Ioo (0 : ℝ) 1,
          u ^ (1 / 2 - H - 1) * (1 - u) ^ (2 * H - 1) * (1 - (1 - t / θ) * u) ^ (1 / 2 - H) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hpos3 : 0 < 1 - (1 - t / θ) * u := by
      rw [show 1 - (1 - t / θ) * u = (1 - u) + (t / θ) * u by ring]
      exact add_pos (sub_pos.mpr hu.2) (mul_pos (div_pos (hθ0.trans hθt) hθ0) hu.1)
    rw [show t - ((t - θ) * u + θ) = (t - θ) * (1 - u) by ring,
      show ((t - θ) * u + θ) - θ = (t - θ) * u by ring,
      show (t - θ) * u + θ = θ * (1 - (1 - t / θ) * u) by field_simp [hθ0.ne']; ring,
      Real.mul_rpow hdt.le (sub_pos.mpr hu.2).le, Real.mul_rpow hdt.le hu.1.le,
      Real.mul_rpow hθ0.le hpos3.le, Real.rpow_add hdt]
    ring
  have heul_int :
      (∫ u in Set.Ioo (0 : ℝ) 1,
        u ^ (1 / 2 - H - 1) * (1 - u) ^ (2 * H - 1) * (1 - (1 - t / θ) * u) ^ (1 / 2 - H)) =
      (Real.Gamma (1 / 2 - H) * Real.Gamma (2 * H) / Real.Gamma (H + 1 / 2)) *
        Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / θ) := by
    rw [heul, ← mul_assoc, div_mul_div_cancel₀ hG3, div_self (mul_ne_zero hG1 hG2), one_mul]
  have hpow : (t - θ) * ((t - θ) ^ (2 * H - 1 + (1 / 2 - H - 1)) * θ ^ (1 / 2 - H)) =
      (t - θ) ^ (H - 1 / 2) * θ ^ (1 / 2 - H) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (t - θ)]
    rw [← mul_assoc, ← Real.rpow_add hdt]; congr 2; ring
  have hθ_inv : θ ^ (H - 1 / 2) * θ ^ (1 / 2 - H) = 1 := by
    rw [← Real.rpow_add hθ0, show H - 1 / 2 + (1 / 2 - H) = 0 by ring, Real.rpow_zero]
  have hG_cancel : (fbmKernelConst H / (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H))) *
      (Real.Gamma (1 / 2 - H) * Real.Gamma (2 * H) / Real.Gamma (H + 1 / 2)) =
      fbmKernelConst H / Real.Gamma (H + 1 / 2) := by
    rw [mul_comm (Real.Gamma (1 / 2 - H)) (Real.Gamma (2 * H))]
    exact div_mul_div_cancel₀ (mul_ne_zero hG2 hG1)
  rw [hmul, hcongr, heul_int, fbmKernel_def]
  simp only [hθ0, hθt, and_self, ↓reduceIte]
  calc (fbmKernelConst H / Real.Gamma (H + 1 / 2)) * (t - θ) ^ (H - 1 / 2) *
        Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / θ)
      = ((fbmKernelConst H / (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H))) *
            (Real.Gamma (1 / 2 - H) * Real.Gamma (2 * H) / Real.Gamma (H + 1 / 2))) *
          (θ ^ (H - 1 / 2) * θ ^ (1 / 2 - H)) * (t - θ) ^ (H - 1 / 2) *
          Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / θ) := by
          rw [hG_cancel, hθ_inv, mul_one]
    _ = _ := by
          calc _ = (fbmKernelConst H / (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H))) *
                  θ ^ (H - 1 / 2) * ((t - θ) ^ (H - 1 / 2) * θ ^ (1 / 2 - H)) *
                  (Real.Gamma (1 / 2 - H) * Real.Gamma (2 * H) / Real.Gamma (H + 1 / 2) *
                    Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / θ)) := by
                  ring
            _ = _ := by rw [← hpow]; ring

private lemma fbmKernel_eq_integral_gt_half {H t θ : ℝ} (hgt : 1 / 2 < H) (hH1 : H < 1)
    (hθ0 : 0 < θ) (hθt : θ < t) :
    fbmKernel H t θ =
      (fbmKernelConst H / Real.Gamma (H - 1 / 2)) * θ ^ (1 / 2 - H) *
        ∫ s in Set.Ioo θ t, s ^ (H - 1 / 2) * (s - θ) ^ (H - 1 / 2 - 1) := by
  have hdt : 0 < t - θ := sub_pos.mpr hθt
  have hchg := integral_Ioo_comp_mul_add (a := 0) (b := 1) (c := t - θ) (d := θ) hdt zero_le_one
    (fun s : ℝ ↦ s ^ (H - 1 / 2) * (s - θ) ^ (H - 1 / 2 - 1))
  rw [mul_zero, zero_add, mul_one, sub_add_cancel] at hchg
  have hmul : ∫ s in Set.Ioo θ t, s ^ (H - 1 / 2) * (s - θ) ^ (H - 1 / 2 - 1) =
      (t - θ) * ∫ u in Set.Ioo (0 : ℝ) 1,
        ((t - θ) * u + θ) ^ (H - 1 / 2) * (((t - θ) * u + θ) - θ) ^ (H - 1 / 2 - 1) := by
    rw [hchg, ← mul_assoc, mul_inv_cancel₀ hdt.ne', one_mul]
  have heul := Real.gaussHypergeometric_eq_euler_integral_right (1 / 2 - H)
    (b := H - 1 / 2) (c := H + 1 / 2) (x := 1 - t / θ) (by linarith) (by linarith)
    (by rw [sub_lt_self_iff]; exact div_pos (hθ0.trans hθt) hθ0)
  rw [show H + 1 / 2 - (H - 1 / 2) - 1 = 0 by ring, show H + 1 / 2 - (H - 1 / 2) = 1 by ring,
    Real.Gamma_one, mul_one, neg_sub] at heul
  have hG1 : Real.Gamma (H - 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have heul_int :
      (∫ u in Set.Ioo (0 : ℝ) 1,
        u ^ (H - 1 / 2 - 1) * (1 - (1 - t / θ) * u) ^ (H - 1 / 2)) =
      (Real.Gamma (H - 1 / 2) / Real.Gamma (H + 1 / 2)) *
        Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / θ) := by
    rw [heul, ← mul_assoc, div_mul_div_cancel₀ hG2, div_self hG1, one_mul]
    simp only [Real.rpow_zero, mul_one]
  have hcongr :
      (∫ u in Set.Ioo (0 : ℝ) 1,
        ((t - θ) * u + θ) ^ (H - 1 / 2) * (((t - θ) * u + θ) - θ) ^ (H - 1 / 2 - 1)) =
      (t - θ) ^ (H - 1 / 2 - 1) * θ ^ (H - 1 / 2) *
        ∫ u in Set.Ioo (0 : ℝ) 1,
          u ^ (H - 1 / 2 - 1) * (1 - (1 - t / θ) * u) ^ (H - 1 / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hpos3 : 0 < 1 - (1 - t / θ) * u := by
      rw [show 1 - (1 - t / θ) * u = (1 - u) + (t / θ) * u by ring]
      exact add_pos (sub_pos.mpr hu.2) (mul_pos (div_pos (hθ0.trans hθt) hθ0) hu.1)
    rw [show ((t - θ) * u + θ) - θ = (t - θ) * u by ring,
      show (t - θ) * u + θ = θ * (1 - (1 - t / θ) * u) by field_simp [hθ0.ne']; ring,
      Real.mul_rpow hdt.le hu.1.le, Real.mul_rpow hθ0.le hpos3.le]
    ring
  have hpow : (t - θ) * ((t - θ) ^ (H - 1 / 2 - 1) * θ ^ (H - 1 / 2)) =
      (t - θ) ^ (H - 1 / 2) * θ ^ (H - 1 / 2) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (t - θ)]
    rw [← mul_assoc, ← Real.rpow_add hdt]; congr 2; ring
  have hθ_inv : θ ^ (1 / 2 - H) * θ ^ (H - 1 / 2) = 1 := by
    rw [← Real.rpow_add hθ0, show 1 / 2 - H + (H - 1 / 2) = 0 by ring, Real.rpow_zero]
  rw [hmul, hcongr, heul_int, fbmKernel_def]
  simp only [hθ0, hθt, and_self, ↓reduceIte]
  calc (fbmKernelConst H / Real.Gamma (H + 1 / 2)) * (t - θ) ^ (H - 1 / 2) *
        Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / θ)
      = ((fbmKernelConst H / Real.Gamma (H - 1 / 2)) *
            (Real.Gamma (H - 1 / 2) / Real.Gamma (H + 1 / 2))) *
          (θ ^ (1 / 2 - H) * θ ^ (H - 1 / 2)) * (t - θ) ^ (H - 1 / 2) *
          Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / θ) := by
          rw [div_mul_div_cancel₀ hG1, hθ_inv, mul_one]
    _ = _ := by
          calc _ = (fbmKernelConst H / Real.Gamma (H - 1 / 2)) * θ ^ (1 / 2 - H) *
                  ((t - θ) ^ (H - 1 / 2) * θ ^ (H - 1 / 2)) *
                  (Real.Gamma (H - 1 / 2) / Real.Gamma (H + 1 / 2) *
                    Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / θ)) := by
                  ring
            _ = _ := by rw [← hpow]; ring

private lemma lintegral_Ioo_rpow_mul_sub_rpow_mul_sub_rpow {α β u s : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hsum : α + 2 * β + 2 = 0) (hu0 : 0 < u) (hus : u < s) :
    (∫⁻ θ in Set.Ioo 0 u,
        ENNReal.ofReal (θ ^ α * (s - θ) ^ β * (u - θ) ^ β)) =
      ENNReal.ofReal (u ^ (-(β + 1)) * s ^ (-(β + 1)) * (s - u) ^ (-(α + 1)) *
        ProbabilityTheory.beta (α + 1) (β + 1)) := by
  let c : ℝ := (s - u) / s
  have hs0 : 0 < s := hu0.trans hus
  have hsu : 0 < s - u := sub_pos.mpr hus
  have hc : 0 < c := div_pos hsu hs0
  let φ : ℝ → ℝ := fun y ↦ u * y / (1 + y)
  have hφ_deriv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (u / (1 + y) ^ 2) (Set.Ioi 0) y := by
    intro y hy
    have h1y : 1 + y ≠ 0 := by linarith [mem_Ioi.mp hy]
    refine (((hasDerivAt_id' y).const_mul u).div ((hasDerivAt_id' y).const_add 1)
      h1y |>.congr_deriv ?_).hasDerivWithinAt
    field_simp [h1y]; ring
  have hφ_inj : InjOn φ (Set.Ioi 0) := by
    intro y₁ hy₁ y₂ hy₂ heq
    have h1 : 1 + y₁ ≠ 0 := by linarith [mem_Ioi.mp hy₁]
    have h2 : 1 + y₂ ≠ 0 := by linarith [mem_Ioi.mp hy₂]
    dsimp only [φ] at heq; rw [div_eq_div_iff h1 h2] at heq; nlinarith [hu0]
  have hφ_img : φ '' Set.Ioi 0 = Set.Ioo 0 u := by
    ext θ; constructor
    · rintro ⟨y, hy, rfl⟩
      have hy0 : 0 < y := mem_Ioi.mp hy
      have h1y : 0 < 1 + y := by linarith
      refine ⟨div_pos (mul_pos hu0 hy0) h1y, ?_⟩
      rw [div_lt_iff₀ h1y]; nlinarith [hu0]
    · intro hθ
      have hθu : 0 < u - θ := sub_pos.mpr hθ.2
      refine ⟨θ / (u - θ), div_pos hθ.1 hθu, ?_⟩
      dsimp only [φ]; field_simp [hθu.ne', hu0.ne']; ring
  have hident : ∀ y ∈ Set.Ioi (0 : ℝ),
      |u / (1 + y) ^ 2| • ((φ y) ^ α * (s - φ y) ^ β * (u - φ y) ^ β) =
        (u ^ (-(β + 1)) * s ^ β) * (y ^ α * (1 + c * y) ^ β) := by
    intro y hy
    have hy0 : 0 < y := mem_Ioi.mp hy
    have h1y : 0 < 1 + y := by linarith
    have h1cy : 0 < 1 + c * y := by positivity
    have hu_sub : u - φ y = u / (1 + y) := by dsimp only [φ]; field_simp [h1y.ne']; ring
    have hs_sub : s - φ y = (s * (1 + c * y)) / (1 + y) := by
      dsimp only [φ, c]; field_simp [hs0.ne', h1y.ne']; ring
    rw [smul_eq_mul, abs_of_pos (div_pos hu0 (sq_pos_of_pos h1y)),
      show φ y = (u * y) / (1 + y) from rfl,
      hu_sub, hs_sub, Real.div_rpow (mul_pos hu0 hy0).le h1y.le,
      Real.div_rpow (mul_pos hs0 h1cy).le h1y.le, Real.div_rpow hu0.le h1y.le,
      Real.mul_rpow hu0.le hy0.le, Real.mul_rpow hs0.le h1cy.le]
    have h1y_sq : ((1 + y) ^ (2 : ℕ))⁻¹ = (1 + y) ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast (1 + y) 2, ← Real.rpow_neg h1y.le, Nat.cast_ofNat]
    have h1y_pow :
        (1 + y) ^ (-2 : ℝ) * (((1 + y) ^ α)⁻¹ * ((1 + y) ^ β)⁻¹ * ((1 + y) ^ β)⁻¹) = 1 := by
      rw [← Real.rpow_neg h1y.le, ← Real.rpow_neg h1y.le, ← Real.rpow_add h1y,
        ← Real.rpow_add h1y, ← Real.rpow_add h1y,
        show (-2 : ℝ) + (-α + -β + -β) = -(α + 2 * β + 2) by ring,
        hsum, neg_zero, Real.rpow_zero]
    have hu_pow : u * (u ^ α * u ^ β) = u ^ (-(β + 1)) := by
      calc u * (u ^ α * u ^ β) = u ^ (1 : ℝ) * u ^ α * u ^ β := by rw [Real.rpow_one, mul_assoc]
        _ = u ^ (1 + α + β) := by rw [Real.rpow_add hu0, Real.rpow_add hu0]
        _ = u ^ (-(β + 1)) := by congr 1; linarith
    calc (u / (1 + y) ^ 2) *
          ((u ^ α * y ^ α / (1 + y) ^ α) * (s ^ β * (1 + c * y) ^ β / (1 + y) ^ β) *
            (u ^ β / (1 + y) ^ β))
        = (u * (u ^ α * u ^ β)) * s ^ β * (y ^ α * (1 + c * y) ^ β) *
            ((1 + y) ^ (-2 : ℝ) * (((1 + y) ^ α)⁻¹ * ((1 + y) ^ β)⁻¹ * ((1 + y) ^ β)⁻¹)) := by
          rw [← h1y_sq]; simp only [div_eq_mul_inv]; ring
      _ = (u ^ (-(β + 1)) * s ^ β) * (y ^ α * (1 + c * y) ^ β) := by
          rw [hu_pow, h1y_pow, mul_one]
  have hbeta_int : IntegrableOn (fun x : ℝ ↦ x ^ α * (1 + x) ^ β) (Set.Ioi 0) := by
    refine (TauCeti.integrableOn_rpow_mul_one_add_rpow (a := α + 1) (b := β + 1)
      (by linarith) (by linarith)).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    rw [add_sub_cancel_right, show -((α + 1) + (β + 1)) = β by linarith]
  have hc_img : (fun y : ℝ ↦ c * y) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact mul_pos hc hy
    · intro hx; exact ⟨c⁻¹ * x, mul_pos (inv_pos.mpr hc) hx, mul_inv_cancel_left₀ hc.ne' x⟩
  have hc_int : IntegrableOn (fun y : ℝ ↦ y ^ α * (1 + c * y) ^ β) (Set.Ioi 0) := by
    have hmap : IntegrableOn (fun y : ℝ ↦ |c| • ((c * y) ^ α * (1 + c * y) ^ β)) (Set.Ioi 0) :=
      (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        (fun y _ ↦ (((hasDerivAt_id' y).const_mul c).congr_deriv (mul_one c)).hasDerivWithinAt)
        (fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h)
        (fun x : ℝ ↦ x ^ α * (1 + x) ^ β)).1 (hc_img.symm ▸ hbeta_int)
    have hunit : IsUnit (c ^ (α + 1)) := isUnit_iff_ne_zero.mpr (Real.rpow_pos_of_pos hc _).ne'
    change Integrable (fun y : ℝ ↦ y ^ α * (1 + c * y) ^ β) (volume.restrict (Set.Ioi 0))
    rw [← integrable_const_mul_iff hunit]
    refine hmap.congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [smul_eq_mul, abs_of_pos hc, Real.mul_rpow hc.le hy.le, Real.rpow_add hc, Real.rpow_one]
    ring
  have hθ_int : IntegrableOn (fun θ : ℝ ↦ θ ^ α * (s - θ) ^ β * (u - θ) ^ β) (Set.Ioo 0 u) := by
    rw [← hφ_img, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hφ_deriv hφ_inj]
    exact IntegrableOn.congr_fun (hc_int.const_mul (u ^ (-(β + 1)) * s ^ β))
      (fun y hy ↦ (hident y hy).symm) measurableSet_Ioi
  have hval_c : (∫ y in Set.Ioi (0 : ℝ), y ^ α * (1 + c * y) ^ β) =
      c ^ (-(α + 1)) * ProbabilityTheory.beta (α + 1) (β + 1) := by
    have hscale : Set.EqOn (fun y : ℝ ↦ y ^ α * (1 + c * y) ^ β)
        (fun y : ℝ ↦ c ^ (-α) * ((c * y) ^ α * (1 + c * y) ^ β)) (Set.Ioi 0) := by
      intro y hy
      dsimp only
      rw [Real.mul_rpow hc.le hy.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hc,
        neg_add_cancel, Real.rpow_zero, one_mul]
    have hchg := MeasureTheory.integral_comp_mul_left_Ioi
      (fun x : ℝ ↦ x ^ α * (1 + x) ^ β) 0 hc
    rw [mul_zero, smul_eq_mul] at hchg
    have hbeta_val' : ∫ x in Set.Ioi (0 : ℝ), x ^ α * (1 + x) ^ β =
        ProbabilityTheory.beta (α + 1) (β + 1) := by
      refine (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_).trans
        (TauCeti.integral_rpow_mul_one_add_rpow (a := α + 1) (b := β + 1)
          (by linarith) (by linarith))
      rw [add_sub_cancel_right, show -((α + 1) + (β + 1)) = β by linarith]
    rw [setIntegral_congr_fun measurableSet_Ioi hscale,
      integral_const_mul, hchg, hbeta_val', ← mul_assoc, ← Real.rpow_neg_one c,
      ← Real.rpow_add hc, show -α + (-1 : ℝ) = -(α + 1) by ring]
  have hval_bochner : (∫ θ in Set.Ioo 0 u, θ ^ α * (s - θ) ^ β * (u - θ) ^ β) =
      u ^ (-(β + 1)) * s ^ (-(β + 1)) * (s - u) ^ (-(α + 1)) *
        ProbabilityTheory.beta (α + 1) (β + 1) := by
    rw [← hφ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj,
      setIntegral_congr_fun measurableSet_Ioi hident, integral_const_mul, hval_c]
    have hc_pow : s ^ β * c ^ (-(α + 1)) = s ^ (-(β + 1)) * (s - u) ^ (-(α + 1)) := by
      dsimp only [c]
      rw [Real.div_rpow hsu.le hs0.le, div_eq_mul_inv, Real.rpow_neg hs0.le, inv_inv,
        mul_left_comm, mul_comm (s ^ (-(β + 1)))]
      congr 1; rw [← Real.rpow_add hs0]; congr 1; linarith
    calc (u ^ (-(β + 1)) * s ^ β) * (c ^ (-(α + 1)) * ProbabilityTheory.beta (α + 1) (β + 1))
        = (s ^ β * c ^ (-(α + 1))) * u ^ (-(β + 1)) * ProbabilityTheory.beta (α + 1) (β + 1) := by
          ring
      _ = _ := by rw [hc_pow]; ring
  rw [← hval_bochner]
  refine (ofReal_integral_eq_lintegral_ofReal hθ_int ?_).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hθ.1.le _)
    (Real.rpow_nonneg (sub_nonneg.mpr (hθ.2.trans hus).le) _))
    (Real.rpow_nonneg (sub_nonneg.mpr hθ.2.le) _)

end CovarianceHelpers

/-! ### 2. Covariance Identity for `H < 1 / 2`, `H = 1 / 2`, and `H > 1 / 2` -/

section CovarianceProofs

private lemma lintegral_fbmKernel_mul_lt_half {H t τ : ℝ} (hH0 : 0 < H) (hlt : H < 1 / 2)
    (hτ0 : 0 < τ) (hτt : τ ≤ t) :
    (∫⁻ θ : ℝ, ENNReal.ofReal (fbmKernel H t θ * fbmKernel H τ θ)) =
      ENNReal.ofReal ((t ^ (2 * H) + τ ^ (2 * H) - (t - τ) ^ (2 * H)) / 2) := by
  have ht0 : 0 < t := hτ0.trans_le hτt
  let c₀ : ℝ := fbmKernelConst H / (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H))
  have hc₀_pos : 0 < c₀ := div_pos (fbmKernelConst_pos hH0 (by linarith))
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
  let F : ℝ → ℝ → ℝ → ℝ := fun a θ s ↦
    if 0 < θ ∧ θ < s ∧ s < a then
      (a - s) ^ (2 * H - 1) * (s - θ) ^ (1 / 2 - H - 1) * s ^ (1 / 2 - H)
    else 0
  have hF_meas : ∀ a, Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (F a p.1 p.2)) := fun a ↦
    ENNReal.continuous_ofReal.measurable.comp
      (Measurable.ite
        ((measurableSet_lt measurable_const measurable_fst).inter
          ((measurableSet_lt measurable_fst measurable_snd).inter
            (measurableSet_lt measurable_snd measurable_const)))
        (by fun_prop) measurable_const)
  have hkern_lint : ∀ a θ : ℝ, θ ∈ Set.Ioo 0 a →
      ENNReal.ofReal (fbmKernel H a θ) =
        ENNReal.ofReal (c₀ * θ ^ (H - 1 / 2)) *
          ∫⁻ s in Set.Ioo 0 a, ENNReal.ofReal (F a θ s) := by
    intro a θ hθ
    rw [fbmKernel_eq_integral_lt_half hH0 hlt hθ.1 hθ.2]
    have hint : IntegrableOn
        (fun s : ℝ ↦ (a - s) ^ (2 * H - 1) * (s - θ) ^ (1 / 2 - H - 1) * s ^ (1 / 2 - H))
        (Set.Ioo θ a) :=
      integrableOn_Ioo_sub_rpow_mul_rpow_right (by linarith) (by linarith) (by linarith) hθ.2 hθ.1
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo θ a)]
        fun s : ℝ ↦ (a - s) ^ (2 * H - 1) * (s - θ) ^ (1 / 2 - H - 1) * s ^ (1 / 2 - H) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
        (Real.rpow_nonneg (sub_nonneg.mpr hs.1.le) _))
        (Real.rpow_nonneg (hθ.1.trans hs.1).le _)
    change ENNReal.ofReal (c₀ * θ ^ (H - 1 / 2) *
        ∫ s in Set.Ioo θ a,
          (a - s) ^ (2 * H - 1) * (s - θ) ^ (1 / 2 - H - 1) * s ^ (1 / 2 - H)) = _
    rw [ENNReal.ofReal_mul (mul_nonneg hc₀_pos.le (Real.rpow_nonneg hθ.1.le _)),
      ofReal_integral_eq_lintegral_ofReal hint hnn,
      lintegral_Ioo_indicator_kernel_inner (F := F) hθ.1 (fun _ ↦ rfl)]
  have hsplit := lintegral_fbmKernel_mul_split hH0 (by linarith) hc₀_pos.le hτt hF_meas
    (fun θ hθ ↦ by rw [← Real.rpow_add hθ.1]; congr 1; ring) hkern_lint
  rw [show (2 : ℝ) * (H - 1 / 2) = 2 * H - 1 by ring] at hsplit
  let B : ℝ := ProbabilityTheory.beta (2 * H) (1 / 2 - H)
  have hB_pos : 0 < B := ProbabilityTheory.beta_pos (by linarith) (by linarith)
  have hK_val : ∀ a b s u : ℝ, 0 < u → u ≤ τ → u < b → u < s → s < a →
      (∫⁻ θ in Set.Ioo 0 τ,
        ENNReal.ofReal (θ ^ (2 * H - 1)) *
          (ENNReal.ofReal (F a θ s) * ENNReal.ofReal (F b θ u))) =
      ENNReal.ofReal (B * ((a - s) ^ (2 * H - 1) * (b - u) ^ (2 * H - 1) *
        (s - u) ^ (-2 * H))) := by
    intro a b s u hu0 huτ hub hus hsa
    have hcongr : (∫⁻ θ in Set.Ioo 0 τ,
          ENNReal.ofReal (θ ^ (2 * H - 1)) *
            (ENNReal.ofReal (F a θ s) * ENNReal.ofReal (F b θ u))) =
        ENNReal.ofReal ((a - s) ^ (2 * H - 1) * (b - u) ^ (2 * H - 1) *
          s ^ (1 / 2 - H) * u ^ (1 / 2 - H)) *
          ∫⁻ θ in Set.Ioo 0 u,
            ENNReal.ofReal (θ ^ (2 * H - 1) * (s - θ) ^ (-1 / 2 - H) * (u - θ) ^ (-1 / 2 - H)) := by
      rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_indicator measurableSet_Ioo,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun θ ↦ ?_
      by_cases hθu : θ ∈ Set.Ioo 0 u
      · rw [Set.indicator_of_mem (Set.Ioo_subset_Ioo_right huτ hθu), Set.indicator_of_mem hθu]
        have hθs : θ < s := hθu.2.trans hus
        dsimp only [F]
        simp only [hθu.1, hθs, hsa, hθu.2, hub, and_self, ↓reduceIte]
        have hf_nn : 0 ≤ (a - s) ^ (2 * H - 1) * (s - θ) ^ (1 / 2 - H - 1) * s ^ (1 / 2 - H) :=
          mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hsa.le) _)
            (Real.rpow_nonneg (sub_nonneg.mpr hθs.le) _))
            (Real.rpow_nonneg (hu0.trans hus).le _)
        have h2_nn : 0 ≤ (a - s) ^ (2 * H - 1) * (b - u) ^ (2 * H - 1) *
            s ^ (1 / 2 - H) * u ^ (1 / 2 - H) :=
          mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hsa.le) _)
            (Real.rpow_nonneg (sub_nonneg.mpr hub.le) _))
            (Real.rpow_nonneg (hu0.trans hus).le _)) (Real.rpow_nonneg hu0.le _)
        rw [← ENNReal.ofReal_mul hf_nn, ← ENNReal.ofReal_mul (Real.rpow_nonneg hθu.1.le _),
          ← ENNReal.ofReal_mul h2_nn]
        congr 1; rw [show (1 / 2 - H - 1 : ℝ) = -1 / 2 - H by ring]; ring
      · rw [Set.indicator_of_notMem hθu]
        by_cases hθτ : θ ∈ Set.Ioo 0 τ
        · rw [Set.indicator_of_mem hθτ]
          have hnot : ¬ (0 < θ ∧ θ < u ∧ u < b) := fun h ↦ hθu ⟨h.1, h.2.1⟩
          simp [F, hnot]
        · rw [Set.indicator_of_notMem hθτ]
    have hinner := lintegral_Ioo_rpow_mul_sub_rpow_mul_sub_rpow
      (α := 2 * H - 1) (β := -1 / 2 - H) (by linarith) (by linarith) (by ring) hu0 hus
    rw [show -(-1 / 2 - H + 1) = H - 1 / 2 by ring,
      show -(2 * H - 1 + 1) = -2 * H by ring, show 2 * H - 1 + 1 = 2 * H by ring,
      show -1 / 2 - H + 1 = 1 / 2 - H by ring] at hinner
    have hnn_lhs : 0 ≤ (a - s) ^ (2 * H - 1) * (b - u) ^ (2 * H - 1) *
        s ^ (1 / 2 - H) * u ^ (1 / 2 - H) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hsa.le) _)
        (Real.rpow_nonneg (sub_nonneg.mpr hub.le) _))
        (Real.rpow_nonneg (hu0.trans hus).le _)) (Real.rpow_nonneg hu0.le _)
    rw [hcongr, hinner, ← ENNReal.ofReal_mul hnn_lhs]
    congr 1
    have hs_inv : s ^ (1 / 2 - H) * s ^ (H - 1 / 2) = 1 := by
      rw [← Real.rpow_add (hu0.trans hus), show 1 / 2 - H + (H - 1 / 2) = 0 by ring, Real.rpow_zero]
    have hu_inv : u ^ (1 / 2 - H) * u ^ (H - 1 / 2) = 1 := by
      rw [← Real.rpow_add hu0, show 1 / 2 - H + (H - 1 / 2) = 0 by ring, Real.rpow_zero]
    calc (a - s) ^ (2 * H - 1) * (b - u) ^ (2 * H - 1) * s ^ (1 / 2 - H) * u ^ (1 / 2 - H) *
          (u ^ (H - 1 / 2) * s ^ (H - 1 / 2) * (s - u) ^ (-2 * H) * B)
        = B * ((a - s) ^ (2 * H - 1) * (b - u) ^ (2 * H - 1) * (s - u) ^ (-2 * H)) *
            ((s ^ (1 / 2 - H) * s ^ (H - 1 / 2)) * (u ^ (1 / 2 - H) * u ^ (H - 1 / 2))) := by
          ring
      _ = _ := by rw [hs_inv, hu_inv, mul_one, mul_one]
  let B₂ : ℝ := Real.Gamma (2 * H) * Real.Gamma (1 - 2 * H)
  have hB₂_pos : 0 < B₂ :=
    mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  have hpiece_outer : ∀ x y : ℝ, 0 ≤ y → y ≤ x →
      (∫⁻ z in Set.Ioo 0 y, ENNReal.ofReal (B * (x - z) ^ (2 * H - 1)) * ENNReal.ofReal B₂) =
        ENNReal.ofReal (B * B₂ * ((x ^ (2 * H) - (x - y) ^ (2 * H)) / (2 * H))) := by
    intro x y hy0 hyx
    have hpull : (∫⁻ z in Set.Ioo 0 y,
          ENNReal.ofReal (B * (x - z) ^ (2 * H - 1)) * ENNReal.ofReal B₂) =
        ENNReal.ofReal (B * B₂) * ∫⁻ z in Set.Ioo 0 y, ENNReal.ofReal ((x - z) ^ (2 * H - 1)) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ?_
      rw [ENNReal.ofReal_mul hB_pos.le, ENNReal.ofReal_mul hB_pos.le]; ring
    rw [hpull, lintegral_Ioo_sub_rpow_eq hH0 hy0 hyx, ← ENNReal.ofReal_mul (by positivity)]
  have hpiece1 : (∫⁻ u in Set.Ioo 0 τ, ∫⁻ s in Set.Ioo u t,
        ∫⁻ θ in Set.Ioo 0 τ,
          ENNReal.ofReal (θ ^ (2 * H - 1)) *
            (ENNReal.ofReal (F t θ s) * ENNReal.ofReal (F τ θ u))) =
      ENNReal.ofReal (B * B₂ * (τ ^ (2 * H) / (2 * H))) := by
    have hinner_u : ∀ u ∈ Set.Ioo 0 τ,
        (∫⁻ s in Set.Ioo u t, ∫⁻ θ in Set.Ioo 0 τ,
          ENNReal.ofReal (θ ^ (2 * H - 1)) *
            (ENNReal.ofReal (F t θ s) * ENNReal.ofReal (F τ θ u))) =
          ENNReal.ofReal (B * (τ - u) ^ (2 * H - 1)) * ENNReal.ofReal B₂ := by
      intro u hu
      have hcongr : (∫⁻ s in Set.Ioo u t, ∫⁻ θ in Set.Ioo 0 τ,
            ENNReal.ofReal (θ ^ (2 * H - 1)) *
              (ENNReal.ofReal (F t θ s) * ENNReal.ofReal (F τ θ u))) =
          ∫⁻ s in Set.Ioo u t, ENNReal.ofReal (B * (τ - u) ^ (2 * H - 1)) *
            ENNReal.ofReal ((t - s) ^ (2 * H - 1) * (s - u) ^ (-2 * H)) :=
        setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          rw [hK_val t τ s u hu.1 hu.2.le hu.2 hs.1 hs.2,
            ← ENNReal.ofReal_mul (mul_nonneg hB_pos.le
              (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _))]
          congr 1; ring
      rw [hcongr, lintegral_const_mul _ (by fun_prop),
        lintegral_Ioo_rl_beta hH0 hlt (hu.2.trans_le hτt)]
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner_u, hpiece_outer τ τ hτ0.le le_rfl,
      sub_self, Real.zero_rpow (by linarith), sub_zero]
  have hpiece2 : (∫⁻ s in Set.Ioo 0 τ, ∫⁻ u in Set.Ioo s τ,
        ∫⁻ θ in Set.Ioo 0 τ,
          ENNReal.ofReal (θ ^ (2 * H - 1)) *
            (ENNReal.ofReal (F t θ s) * ENNReal.ofReal (F τ θ u))) =
      ENNReal.ofReal (B * B₂ * ((t ^ (2 * H) - (t - τ) ^ (2 * H)) / (2 * H))) := by
    have hinner_s : ∀ s ∈ Set.Ioo 0 τ,
        (∫⁻ u in Set.Ioo s τ, ∫⁻ θ in Set.Ioo 0 τ,
          ENNReal.ofReal (θ ^ (2 * H - 1)) *
            (ENNReal.ofReal (F t θ s) * ENNReal.ofReal (F τ θ u))) =
          ENNReal.ofReal (B * (t - s) ^ (2 * H - 1)) * ENNReal.ofReal B₂ := by
      intro s hs
      have hcongr : (∫⁻ u in Set.Ioo s τ, ∫⁻ θ in Set.Ioo 0 τ,
            ENNReal.ofReal (θ ^ (2 * H - 1)) *
              (ENNReal.ofReal (F t θ s) * ENNReal.ofReal (F τ θ u))) =
          ∫⁻ u in Set.Ioo s τ, ENNReal.ofReal (B * (t - s) ^ (2 * H - 1)) *
            ENNReal.ofReal ((τ - u) ^ (2 * H - 1) * (u - s) ^ (-2 * H)) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        have hcomm : (∫⁻ θ in Set.Ioo 0 τ,
              ENNReal.ofReal (θ ^ (2 * H - 1)) *
                (ENNReal.ofReal (F t θ s) * ENNReal.ofReal (F τ θ u))) =
            ∫⁻ θ in Set.Ioo 0 τ,
              ENNReal.ofReal (θ ^ (2 * H - 1)) *
                (ENNReal.ofReal (F τ θ u) * ENNReal.ofReal (F t θ s)) :=
          setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
            rw [mul_comm (ENNReal.ofReal (F t _ _))]
        rw [hcomm, hK_val τ t u s hs.1 hs.2.le (hs.2.trans_le hτt) hu.1 hu.2,
          ← ENNReal.ofReal_mul (mul_nonneg hB_pos.le
            (Real.rpow_nonneg (sub_nonneg.mpr (hs.2.le.trans hτt)) _))]
        congr 1; ring
      rw [hcongr, lintegral_const_mul _ (by fun_prop), lintegral_Ioo_rl_beta hH0 hlt hs.2]
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner_s, hpiece_outer t τ hτ0.le hτt]
  have hconst : c₀ ^ 2 * (B * B₂ * ((τ ^ (2 * H) + (t ^ (2 * H) - (t - τ) ^ (2 * H))) / (2 * H))) =
      (t ^ (2 * H) + τ ^ (2 * H) - (t - τ) ^ (2 * H)) / 2 := by
    have hG1 : Real.Gamma (2 * H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG2 : Real.Gamma (1 / 2 - H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG3 : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG4 : Real.Gamma (1 - 2 * H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG32 : Real.Gamma (3 / 2 - H) = (1 / 2 - H) * Real.Gamma (1 / 2 - H) := by
      rw [show (3 / 2 - H : ℝ) = (1 / 2 - H) + 1 by ring, Real.Gamma_add_one (by linarith)]
    have hG22 : Real.Gamma (2 - 2 * H) = (1 - 2 * H) * Real.Gamma (1 - 2 * H) := by
      rw [show (2 - 2 * H : ℝ) = (1 - 2 * H) + 1 by ring, Real.Gamma_add_one (by linarith)]
    have hB_eq : B = Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H) / Real.Gamma (H + 1 / 2) := by
      dsimp only [B, ProbabilityTheory.beta]; rw [show 2 * H + (1 / 2 - H) = H + 1 / 2 by ring]
    dsimp only [c₀, B₂]
    rw [div_pow, fbmKernelConst_sq hH0 (by linarith), hB_eq, hG32, hG22]
    have hG2' : Real.Gamma ((1 - 2 * H) / 2) ≠ 0 := by convert hG2 using 2; ring
    field_simp [hH0.ne', hG1, hG2, hG2', hG3, hG4, (by linarith : 1 - 2 * H ≠ 0)]
    ring
  have hdiff_nn : 0 ≤ t ^ (2 * H) - (t - τ) ^ (2 * H) :=
    sub_nonneg.mpr (Real.rpow_le_rpow (sub_nonneg.mpr hτt) (by linarith) (by positivity))
  rw [hsplit, hpiece1, hpiece2, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [← hconst]; ring

private lemma lintegral_fbmKernel_mul_gt_half {H t τ : ℝ} (hgt : 1 / 2 < H) (hH1 : H < 1)
    (hτ0 : 0 < τ) (hτt : τ ≤ t) :
    (∫⁻ θ : ℝ, ENNReal.ofReal (fbmKernel H t θ * fbmKernel H τ θ)) =
      ENNReal.ofReal ((t ^ (2 * H) + τ ^ (2 * H) - (t - τ) ^ (2 * H)) / 2) := by
  have ht0 : 0 < t := hτ0.trans_le hτt
  let c₀ : ℝ := fbmKernelConst H / Real.Gamma (H - 1 / 2)
  have hc₀_pos : 0 < c₀ := div_pos (fbmKernelConst_pos (by linarith) hH1)
    (Real.Gamma_pos_of_pos (by linarith))
  let F : ℝ → ℝ → ℝ → ℝ := fun a θ s ↦
    if 0 < θ ∧ θ < s ∧ s < a then s ^ (H - 1 / 2) * (s - θ) ^ (H - 1 / 2 - 1) else 0
  have hF_meas : ∀ a, Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (F a p.1 p.2)) := fun a ↦
    ENNReal.continuous_ofReal.measurable.comp
      (Measurable.ite
        ((measurableSet_lt measurable_const measurable_fst).inter
          ((measurableSet_lt measurable_fst measurable_snd).inter
            (measurableSet_lt measurable_snd measurable_const)))
        (by fun_prop) measurable_const)
  have hkern_lint : ∀ a θ : ℝ, θ ∈ Set.Ioo 0 a →
      ENNReal.ofReal (fbmKernel H a θ) =
        ENNReal.ofReal (c₀ * θ ^ (1 / 2 - H)) *
          ∫⁻ s in Set.Ioo 0 a, ENNReal.ofReal (F a θ s) := by
    intro a θ hθ
    rw [fbmKernel_eq_integral_gt_half hgt hH1 hθ.1 hθ.2]
    have hint : IntegrableOn (fun s : ℝ ↦ s ^ (H - 1 / 2) * (s - θ) ^ (H - 1 / 2 - 1))
        (Set.Ioo θ a) := by
      refine (integrableOn_Ioo_sub_rpow_mul_rpow_right (a := 0) (b := H - 1 / 2 - 1)
        (c := H - 1 / 2) (by norm_num) (by linarith) (by linarith) hθ.2 hθ.1).congr_fun
        (fun s _ ↦ ?_) measurableSet_Ioo
      dsimp only; rw [Real.rpow_zero, one_mul, mul_comm]
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo θ a)]
        fun s : ℝ ↦ s ^ (H - 1 / 2) * (s - θ) ^ (H - 1 / 2 - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact mul_nonneg (Real.rpow_nonneg (hθ.1.trans hs.1).le _)
        (Real.rpow_nonneg (sub_nonneg.mpr hs.1.le) _)
    change ENNReal.ofReal (c₀ * θ ^ (1 / 2 - H) *
        ∫ s in Set.Ioo θ a, s ^ (H - 1 / 2) * (s - θ) ^ (H - 1 / 2 - 1)) = _
    rw [ENNReal.ofReal_mul (mul_nonneg hc₀_pos.le (Real.rpow_nonneg hθ.1.le _)),
      ofReal_integral_eq_lintegral_ofReal hint hnn,
      lintegral_Ioo_indicator_kernel_inner (F := F) hθ.1 (fun _ ↦ rfl)]
  have hsplit := lintegral_fbmKernel_mul_split (by linarith) hH1 hc₀_pos.le hτt hF_meas
    (fun θ hθ ↦ by rw [← Real.rpow_add hθ.1]; congr 1; ring) hkern_lint
  rw [show (2 : ℝ) * (1 / 2 - H) = 1 - 2 * H by ring] at hsplit
  let B : ℝ := ProbabilityTheory.beta (2 - 2 * H) (H - 1 / 2)
  have hB_pos : 0 < B := ProbabilityTheory.beta_pos (by linarith) (by linarith)
  have hK_val : ∀ a b s u : ℝ, 0 < u → u ≤ τ → u < b → u < s → s < a →
      (∫⁻ θ in Set.Ioo 0 τ,
        ENNReal.ofReal (θ ^ (1 - 2 * H)) *
          (ENNReal.ofReal (F a θ s) * ENNReal.ofReal (F b θ u))) =
      ENNReal.ofReal (B * (s - u) ^ (2 * H - 2)) := by
    intro a b s u hu0 huτ hub hus hsa
    have hcongr : (∫⁻ θ in Set.Ioo 0 τ,
          ENNReal.ofReal (θ ^ (1 - 2 * H)) *
            (ENNReal.ofReal (F a θ s) * ENNReal.ofReal (F b θ u))) =
        ENNReal.ofReal (s ^ (H - 1 / 2) * u ^ (H - 1 / 2)) *
          ∫⁻ θ in Set.Ioo 0 u,
            ENNReal.ofReal (θ ^ (1 - 2 * H) * (s - θ) ^ (H - 3 / 2) * (u - θ) ^ (H - 3 / 2)) := by
      rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_indicator measurableSet_Ioo,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun θ ↦ ?_
      by_cases hθu : θ ∈ Set.Ioo 0 u
      · rw [Set.indicator_of_mem (Set.Ioo_subset_Ioo_right huτ hθu), Set.indicator_of_mem hθu]
        have hθs : θ < s := hθu.2.trans hus
        dsimp only [F]
        simp only [hθu.1, hθs, hsa, hθu.2, hub, and_self, ↓reduceIte]
        have hf_nn : 0 ≤ s ^ (H - 1 / 2) * (s - θ) ^ (H - 1 / 2 - 1) :=
          mul_nonneg (Real.rpow_nonneg (hu0.trans hus).le _)
            (Real.rpow_nonneg (sub_nonneg.mpr hθs.le) _)
        have h2_nn : 0 ≤ s ^ (H - 1 / 2) * u ^ (H - 1 / 2) :=
          mul_nonneg (Real.rpow_nonneg (hu0.trans hus).le _) (Real.rpow_nonneg hu0.le _)
        rw [← ENNReal.ofReal_mul hf_nn, ← ENNReal.ofReal_mul (Real.rpow_nonneg hθu.1.le _),
          ← ENNReal.ofReal_mul h2_nn]
        congr 1; rw [show (H - 1 / 2 - 1 : ℝ) = H - 3 / 2 by ring]; ring
      · rw [Set.indicator_of_notMem hθu]
        by_cases hθτ : θ ∈ Set.Ioo 0 τ
        · rw [Set.indicator_of_mem hθτ]
          have hnot : ¬ (0 < θ ∧ θ < u ∧ u < b) := fun h ↦ hθu ⟨h.1, h.2.1⟩
          simp [F, hnot]
        · rw [Set.indicator_of_notMem hθτ]
    have hinner := lintegral_Ioo_rpow_mul_sub_rpow_mul_sub_rpow
      (α := 1 - 2 * H) (β := H - 3 / 2) (by linarith) (by linarith) (by ring) hu0 hus
    rw [show -(H - 3 / 2 + 1) = 1 / 2 - H by ring,
      show -(1 - 2 * H + 1) = 2 * H - 2 by ring, show 1 - 2 * H + 1 = 2 - 2 * H by ring,
      show H - 3 / 2 + 1 = H - 1 / 2 by ring] at hinner
    have hnn_lhs : 0 ≤ s ^ (H - 1 / 2) * u ^ (H - 1 / 2) :=
      mul_nonneg (Real.rpow_nonneg (hu0.trans hus).le _) (Real.rpow_nonneg hu0.le _)
    rw [hcongr, hinner, ← ENNReal.ofReal_mul hnn_lhs]
    congr 1
    have hs_inv : s ^ (H - 1 / 2) * s ^ (1 / 2 - H) = 1 := by
      rw [← Real.rpow_add (hu0.trans hus), show H - 1 / 2 + (1 / 2 - H) = 0 by ring, Real.rpow_zero]
    have hu_inv : u ^ (H - 1 / 2) * u ^ (1 / 2 - H) = 1 := by
      rw [← Real.rpow_add hu0, show H - 1 / 2 + (1 / 2 - H) = 0 by ring, Real.rpow_zero]
    calc s ^ (H - 1 / 2) * u ^ (H - 1 / 2) *
          (u ^ (1 / 2 - H) * s ^ (1 / 2 - H) * (s - u) ^ (2 * H - 2) * B)
        = B * (s - u) ^ (2 * H - 2) *
            ((s ^ (H - 1 / 2) * s ^ (1 / 2 - H)) * (u ^ (H - 1 / 2) * u ^ (1 / 2 - H))) := by
          ring
      _ = _ := by rw [hs_inv, hu_inv, mul_one, mul_one]
  have hB_div_nn : 0 ≤ B / (2 * H - 1) := div_nonneg hB_pos.le (by linarith)
  have hpiece_outer : ∀ x y : ℝ, 0 ≤ y → y ≤ x →
      (∫⁻ z in Set.Ioo 0 y,
          ENNReal.ofReal (B / (2 * H - 1)) * ENNReal.ofReal ((x - z) ^ (2 * H - 1))) =
        ENNReal.ofReal (B * ((x ^ (2 * H) - (x - y) ^ (2 * H)) / (2 * H * (2 * H - 1)))) := by
    intro x y hy0 hyx
    rw [lintegral_const_mul _ (by fun_prop), lintegral_Ioo_sub_rpow_eq (by linarith) hy0 hyx,
      ← ENNReal.ofReal_mul hB_div_nn]
    congr 1; rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv (2 * H) (2 * H - 1)]; ring
  have hpiece1 : (∫⁻ u in Set.Ioo 0 τ, ∫⁻ s in Set.Ioo u t,
        ∫⁻ θ in Set.Ioo 0 τ,
          ENNReal.ofReal (θ ^ (1 - 2 * H)) *
            (ENNReal.ofReal (F t θ s) * ENNReal.ofReal (F τ θ u))) =
      ENNReal.ofReal (B * ((t ^ (2 * H) - (t - τ) ^ (2 * H)) / (2 * H * (2 * H - 1)))) := by
    have hinner_u : ∀ u ∈ Set.Ioo 0 τ,
        (∫⁻ s in Set.Ioo u t, ∫⁻ θ in Set.Ioo 0 τ,
          ENNReal.ofReal (θ ^ (1 - 2 * H)) *
            (ENNReal.ofReal (F t θ s) * ENNReal.ofReal (F τ θ u))) =
          ENNReal.ofReal (B / (2 * H - 1)) * ENNReal.ofReal ((t - u) ^ (2 * H - 1)) := by
      intro u hu
      have hcongr : (∫⁻ s in Set.Ioo u t, ∫⁻ θ in Set.Ioo 0 τ,
            ENNReal.ofReal (θ ^ (1 - 2 * H)) *
              (ENNReal.ofReal (F t θ s) * ENNReal.ofReal (F τ θ u))) =
          ∫⁻ s in Set.Ioo u t, ENNReal.ofReal B * ENNReal.ofReal ((s - u) ^ (2 * H - 2)) :=
        setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          rw [hK_val t τ s u hu.1 hu.2.le hu.2 hs.1 hs.2, ENNReal.ofReal_mul hB_pos.le]
      rw [hcongr, lintegral_const_mul _ (by fun_prop),
        lintegral_Ioo_sub_left_rpow_eq (by linarith) (hu.2.trans_le hτt),
        show 2 * H - 2 + 1 = 2 * H - 1 by ring,
        ← ENNReal.ofReal_mul hB_pos.le, ← ENNReal.ofReal_mul hB_div_nn]
      congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner_u, hpiece_outer t τ hτ0.le hτt]
  have hpiece2 : (∫⁻ s in Set.Ioo 0 τ, ∫⁻ u in Set.Ioo s τ,
        ∫⁻ θ in Set.Ioo 0 τ,
          ENNReal.ofReal (θ ^ (1 - 2 * H)) *
            (ENNReal.ofReal (F t θ s) * ENNReal.ofReal (F τ θ u))) =
      ENNReal.ofReal (B * (τ ^ (2 * H) / (2 * H * (2 * H - 1)))) := by
    have hinner_s : ∀ s ∈ Set.Ioo 0 τ,
        (∫⁻ u in Set.Ioo s τ, ∫⁻ θ in Set.Ioo 0 τ,
          ENNReal.ofReal (θ ^ (1 - 2 * H)) *
            (ENNReal.ofReal (F t θ s) * ENNReal.ofReal (F τ θ u))) =
          ENNReal.ofReal (B / (2 * H - 1)) * ENNReal.ofReal ((τ - s) ^ (2 * H - 1)) := by
      intro s hs
      have hcongr : (∫⁻ u in Set.Ioo s τ, ∫⁻ θ in Set.Ioo 0 τ,
            ENNReal.ofReal (θ ^ (1 - 2 * H)) *
              (ENNReal.ofReal (F t θ s) * ENNReal.ofReal (F τ θ u))) =
          ∫⁻ u in Set.Ioo s τ, ENNReal.ofReal B * ENNReal.ofReal ((u - s) ^ (2 * H - 2)) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        have hcomm : (∫⁻ θ in Set.Ioo 0 τ,
              ENNReal.ofReal (θ ^ (1 - 2 * H)) *
                (ENNReal.ofReal (F t θ s) * ENNReal.ofReal (F τ θ u))) =
            ∫⁻ θ in Set.Ioo 0 τ,
              ENNReal.ofReal (θ ^ (1 - 2 * H)) *
                (ENNReal.ofReal (F τ θ u) * ENNReal.ofReal (F t θ s)) :=
          setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
            rw [mul_comm (ENNReal.ofReal (F t _ _))]
        rw [hcomm, hK_val τ t u s hs.1 hs.2.le (hs.2.trans_le hτt) hu.1 hu.2,
          ENNReal.ofReal_mul hB_pos.le]
      rw [hcongr, lintegral_const_mul _ (by fun_prop),
        lintegral_Ioo_sub_left_rpow_eq (by linarith) hs.2,
        show 2 * H - 2 + 1 = 2 * H - 1 by ring,
        ← ENNReal.ofReal_mul hB_pos.le, ← ENNReal.ofReal_mul hB_div_nn]
      congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner_s, hpiece_outer τ τ hτ0.le le_rfl,
      sub_self, Real.zero_rpow (by linarith), sub_zero]
  have hconst : c₀ ^ 2 * (B * ((t ^ (2 * H) - (t - τ) ^ (2 * H) + τ ^ (2 * H)) /
        (2 * H * (2 * H - 1)))) =
      (t ^ (2 * H) + τ ^ (2 * H) - (t - τ) ^ (2 * H)) / 2 := by
    have hG1 : Real.Gamma (H - 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG2 : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG3 : Real.Gamma (3 / 2 - H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG4 : Real.Gamma (2 - 2 * H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGH : Real.Gamma (H + 1 / 2) = (H - 1 / 2) * Real.Gamma (H - 1 / 2) := by
      rw [show (H + 1 / 2 : ℝ) = (H - 1 / 2) + 1 by ring, Real.Gamma_add_one (by linarith)]
    have hB_eq : B =
        Real.Gamma (2 - 2 * H) * Real.Gamma (H - 1 / 2) / Real.Gamma (3 / 2 - H) := by
      dsimp only [B, ProbabilityTheory.beta]
      rw [show (2 - 2 * H) + (H - 1 / 2) = 3 / 2 - H by ring]
    dsimp only [c₀]
    rw [div_pow, fbmKernelConst_sq (by linarith) hH1, hB_eq, hGH]
    have hG1' : Real.Gamma ((2 * H - 1) / 2) ≠ 0 := by convert hG1 using 2; ring
    have hG3' : Real.Gamma ((3 - 2 * H) / 2) ≠ 0 := by convert hG3 using 2; ring
    field_simp [(by linarith : H ≠ 0), hG1, hG1', hG2, hG3, hG3', hG4,
      (by linarith : 2 * H - 1 ≠ 0)]
    ring
  have hdiff_nn : 0 ≤ t ^ (2 * H) - (t - τ) ^ (2 * H) :=
    sub_nonneg.mpr (Real.rpow_le_rpow (sub_nonneg.mpr hτt) (by linarith) (by positivity))
  have hden_pos : 0 < 2 * H * (2 * H - 1) := mul_pos (by linarith) (by linarith)
  have hp1_nn : 0 ≤ B * ((t ^ (2 * H) - (t - τ) ^ (2 * H)) / (2 * H * (2 * H - 1))) :=
    mul_nonneg hB_pos.le (div_nonneg hdiff_nn hden_pos.le)
  have hp2_nn : 0 ≤ B * (τ ^ (2 * H) / (2 * H * (2 * H - 1))) :=
    mul_nonneg hB_pos.le (div_nonneg (Real.rpow_nonneg hτ0.le _) hden_pos.le)
  rw [hsplit, hpiece1, hpiece2, ← ENNReal.ofReal_add hp1_nn hp2_nn,
    ← ENNReal.ofReal_mul (sq_nonneg c₀)]
  congr 1; rw [← hconst]; ring

/-- Lebesgue integral representation of `k_H(t, θ) * k_H(τ, θ)` for `0 ≤ τ ≤ t` and `0 < H < 1`. -/
theorem lintegral_fbmKernel_mul_eq_of_le {H t τ : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (_ht : 0 ≤ t) (hτ : 0 ≤ τ) (hτt : τ ≤ t) :
    (∫⁻ θ : ℝ, ENNReal.ofReal (fbmKernel H t θ * fbmKernel H τ θ)) =
      ENNReal.ofReal ((t ^ (2 * H) + τ ^ (2 * H) - (t - τ) ^ (2 * H)) / 2) := by
  rcases eq_or_lt_of_le hτ with rfl | hτ0
  · have hzero : (fun θ : ℝ ↦ ENNReal.ofReal (fbmKernel H t θ * fbmKernel H 0 θ)) = 0 := by
      ext θ
      have hker0 : fbmKernel H 0 θ = 0 := by
        simp only [fbmKernel_def]
        exact ite_eq_right_iff.mpr fun h ↦ absurd (h.1.trans h.2) (lt_irrefl 0)
      rw [hker0, mul_zero, ENNReal.ofReal_zero, Pi.zero_apply]
    have h0 : (t ^ (2 * H) + (0 : ℝ) ^ (2 * H) - (t - 0) ^ (2 * H)) / 2 = 0 := by
      rw [Real.zero_rpow (by linarith), sub_zero, add_zero, sub_self, zero_div]
    rw [hzero, h0, ENNReal.ofReal_zero]
    exact lintegral_zero
  · rcases lt_trichotomy H (1 / 2) with hlt | rfl | hgt
    · exact lintegral_fbmKernel_mul_lt_half hH0 hlt hτ0 hτt
    · have h1 : (fun θ : ℝ ↦ ENNReal.ofReal (fbmKernel (1 / 2) t θ * fbmKernel (1 / 2) τ θ)) =
          (Set.Ioo 0 τ).indicator 1 := by
        ext θ
        by_cases hθ : θ ∈ Set.Ioo 0 τ
        · simp only [Set.mem_Ioo] at hθ
          have hθ_t : 0 < θ ∧ θ < t := ⟨hθ.1, hθ.2.trans_le hτt⟩
          rw [Set.indicator_of_mem hθ, Pi.one_apply, fbmKernel_half, fbmKernel_half]
          simp [hθ, hθ_t]
        · rw [Set.indicator_of_notMem hθ, fbmKernel_half t θ, fbmKernel_half τ θ]
          simp only [Set.mem_Ioo] at hθ
          simp [hθ]
      rw [h1, lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo, sub_zero,
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one, Real.rpow_one, Real.rpow_one,
        show (t + τ - (t - τ)) / 2 = τ by ring]
    · exact lintegral_fbmKernel_mul_gt_half hgt hH1 hτ0 hτt

end CovarianceProofs

/-! ### 3. Public Kernel Covariance Theorems -/

section PublicTheorems

/-- Integrability of `θ ↦ fbmKernel H t θ * fbmKernel H τ θ` on `ℝ` for `0 < H < 1`. -/
theorem integrable_fbmKernel_mul {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (t τ : ℝ) :
    Integrable (fun θ : ℝ ↦ fbmKernel H t θ * fbmKernel H τ θ) := by
  have hmeas : AEStronglyMeasurable (fun θ : ℝ ↦ fbmKernel H t θ * fbmKernel H τ θ) volume :=
    ((measurable_fbmKernel_right hH0 t).mul (measurable_fbmKernel_right hH0 τ)).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume] fun θ : ℝ ↦ fbmKernel H t θ * fbmKernel H τ θ :=
    Eventually.of_forall fun θ ↦
      mul_nonneg (fbmKernel_nonneg hH0 hH1 t θ) (fbmKernel_nonneg hH0 hH1 τ θ)
  refine ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).mpr ?_⟩
  have hnonpos : ∀ {a b : ℝ}, a ≤ 0 → fbmKernel H a b = 0 := fun ha ↦ by
    simp only [fbmKernel_def]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (h.1.trans h.2) (not_lt_of_ge ha)
  by_cases ht : 0 ≤ t
  · by_cases hτ : 0 ≤ τ
    · rcases le_total τ t with hτt | htτ
      · rw [lintegral_fbmKernel_mul_eq_of_le hH0 hH1 ht hτ hτt]; exact ENNReal.ofReal_lt_top
      · rw [show (fun θ : ℝ ↦ ENNReal.ofReal (fbmKernel H t θ * fbmKernel H τ θ)) =
            fun θ ↦ ENNReal.ofReal (fbmKernel H τ θ * fbmKernel H t θ) by
              ext θ; rw [mul_comm],
          lintegral_fbmKernel_mul_eq_of_le hH0 hH1 hτ ht htτ]
        exact ENNReal.ofReal_lt_top
    · have hzero : (fun θ : ℝ ↦ ENNReal.ofReal (fbmKernel H t θ * fbmKernel H τ θ)) = 0 := by
        ext θ; rw [hnonpos (le_of_not_ge hτ), mul_zero, ENNReal.ofReal_zero, Pi.zero_apply]
      rw [hzero]
      change (∫⁻ _ : ℝ, (0 : ℝ≥0∞)) < ∞
      rw [lintegral_zero]; exact ENNReal.zero_lt_top
  · have hzero : (fun θ : ℝ ↦ ENNReal.ofReal (fbmKernel H t θ * fbmKernel H τ θ)) = 0 := by
      ext θ; rw [hnonpos (le_of_not_ge ht), zero_mul, ENNReal.ofReal_zero, Pi.zero_apply]
    rw [hzero]
    change (∫⁻ _ : ℝ, (0 : ℝ≥0∞)) < ∞
    rw [lintegral_zero]; exact ENNReal.zero_lt_top

/-- **Kernel covariance integral identity (real times)**: for `0 < H < 1` and `0 ≤ t, τ`,
`∫ θ, k_H(t, θ) k_H(τ, θ) dθ = (t^{2H} + τ^{2H} - |t - τ|^{2H}) / 2`. -/
theorem integral_fbmKernel_mul_eq {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) :
    ∫ θ : ℝ, fbmKernel H t θ * fbmKernel H τ θ =
      (t ^ (2 * H) + τ ^ (2 * H) - |t - τ| ^ (2 * H)) / 2 := by
  have hmeas : AEStronglyMeasurable (fun θ : ℝ ↦ fbmKernel H t θ * fbmKernel H τ θ) volume :=
    ((measurable_fbmKernel_right hH0 t).mul (measurable_fbmKernel_right hH0 τ)).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume] fun θ : ℝ ↦ fbmKernel H t θ * fbmKernel H τ θ :=
    Eventually.of_forall fun θ ↦
      mul_nonneg (fbmKernel_nonneg hH0 hH1 t θ) (fbmKernel_nonneg hH0 hH1 τ θ)
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
  rcases le_total τ t with hτt | htτ
  · have hval : 0 ≤ (t ^ (2 * H) + τ ^ (2 * H) - (t - τ) ^ (2 * H)) / 2 := by
      have hle : (t - τ) ^ (2 * H) ≤ t ^ (2 * H) :=
        Real.rpow_le_rpow (sub_nonneg.mpr hτt) (by linarith) (by positivity)
      have hτ_nn : 0 ≤ τ ^ (2 * H) := Real.rpow_nonneg hτ _
      linarith
    rw [lintegral_fbmKernel_mul_eq_of_le hH0 hH1 ht hτ hτt, ENNReal.toReal_ofReal hval,
      abs_of_nonneg (sub_nonneg.mpr hτt)]
  · have hval : 0 ≤ (τ ^ (2 * H) + t ^ (2 * H) - (τ - t) ^ (2 * H)) / 2 := by
      have hle : (τ - t) ^ (2 * H) ≤ τ ^ (2 * H) :=
        Real.rpow_le_rpow (sub_nonneg.mpr htτ) (by linarith) (by positivity)
      have ht_nn : 0 ≤ t ^ (2 * H) := Real.rpow_nonneg ht _
      linarith
    rw [show (fun θ : ℝ ↦ ENNReal.ofReal (fbmKernel H t θ * fbmKernel H τ θ)) =
        fun θ ↦ ENNReal.ofReal (fbmKernel H τ θ * fbmKernel H t θ) by
          ext θ; rw [mul_comm],
      lintegral_fbmKernel_mul_eq_of_le hH0 hH1 hτ ht htτ, ENNReal.toReal_ofReal hval,
      abs_of_nonpos (sub_nonpos.mpr htτ), neg_sub]
    ring

/-- **Kernel covariance integral identity (`fbmCov`)**: for `0 < H < 1` and `t τ : ℝ≥0`,
`∫ θ, k_H(t, θ) k_H(τ, θ) dθ = ProbabilityTheory.fbmCov H t τ`. -/
theorem integral_fbmKernel_mul_eq_fbmCov {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (t τ : ℝ≥0) :
    ∫ θ : ℝ, fbmKernel H t θ * fbmKernel H τ θ = ProbabilityTheory.fbmCov H t τ := by
  rw [integral_fbmKernel_mul_eq hH0 hH1 t.coe_nonneg τ.coe_nonneg, fbmCov_apply, abs_sub_comm]
  ring

/-- **Kernel covariance integral on `[0, T]` (real times)**: for `0 < H < 1` and `0 ≤ t, τ ≤ T`,
`∫ θ in Set.Icc 0 T, k_H(t, θ) k_H(τ, θ) dθ = (t^{2H} + τ^{2H} - |t - τ|^{2H}) / 2`. -/
theorem integral_Icc_fbmKernel_mul_eq {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {T t τ : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hτ0 : 0 ≤ τ) (_hτT : τ ≤ T) :
    ∫ θ in Set.Icc 0 T, fbmKernel H t θ * fbmKernel H τ θ =
      (t ^ (2 * H) + τ ^ (2 * H) - |t - τ| ^ (2 * H)) / 2 := by
  have hind : (Set.Icc 0 T).indicator (fun θ ↦ fbmKernel H t θ * fbmKernel H τ θ) =
      fun θ ↦ fbmKernel H t θ * fbmKernel H τ θ := by
    ext θ
    by_cases hθ : θ ∈ Set.Icc 0 T
    · rw [Set.indicator_of_mem hθ]
    · rw [Set.indicator_of_notMem hθ]
      have hnot : ¬ (0 < θ ∧ θ < t) := fun h ↦
        hθ ⟨h.1.le, h.2.le.trans htT⟩
      have hker0 : fbmKernel H t θ = 0 := by
        simp only [fbmKernel_def]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      rw [hker0, zero_mul]
  rw [← integral_indicator measurableSet_Icc, hind]
  exact integral_fbmKernel_mul_eq hH0 hH1 ht0 hτ0

/-- **Kernel covariance integral on `[0, T]` (`fbmCov`)**: for `0 < H < 1` and `t, τ ≤ T`,
`∫ θ in Set.Icc 0 T, k_H(t, θ) k_H(τ, θ) dθ = ProbabilityTheory.fbmCov H t τ`. -/
theorem integral_Icc_fbmKernel_mul_eq_fbmCov {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {T t τ : ℝ≥0} (htT : t ≤ T) (hτT : τ ≤ T) :
    ∫ θ in Set.Icc (0 : ℝ) T, fbmKernel H t θ * fbmKernel H τ θ =
      ProbabilityTheory.fbmCov H t τ := by
  rw [integral_Icc_fbmKernel_mul_eq hH0 hH1 t.coe_nonneg (NNReal.coe_le_coe.mpr htT)
    τ.coe_nonneg (NNReal.coe_le_coe.mpr hτT), fbmCov_apply, abs_sub_comm]
  ring

end PublicTheorems

end Papers.arxiv_2503_04575
