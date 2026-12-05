module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rafael Abreu, Stephanie Durand, Jochen Kamm, Christine Thomas, Monika Pandey,
"The Complex-Step Integral Transform", arXiv:2512.09459 (v1), https://arxiv.org/abs/2512.09459.
Original paper copyright (c) 2025 Rafael Abreu, Stephanie Durand, Jochen Kamm, Christine Thomas,
Monika Pandey, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2512_09459.Core

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Single-Step and One-Sided Complex-Step Integral Transforms

This module proves vertical and horizontal Taylor remainder bounds, parametric rectangular integral
continuity and convergence theorems, and the existence, sharp second-order error bounds, and
polynomial witnesses for the single-step ($H = 0$) and one-sided ($\eta \in [0, H]$) Complex-Step
Integral Transforms of Abreu, Durand, Kamm, Thomas, and Pandey,
*The Complex-Step Integral Transform* (`arXiv:2512.09459v1`).

## Main declarations

* **Single-step ($H = 0$) CSIT**:
  - `Papers.arxiv_2512_09459.intervalIntegrable_csitSingle_integrand`,
    `Papers.arxiv_2512_09459.tendsto_csitSingleTrunc`,
    `Papers.arxiv_2512_09459.abs_csitSingle_sub_deriv_le`,
    `Papers.arxiv_2512_09459.csitSingle_cube`.
* **One-sided ($\eta \in [0, H]$) CSIT**:
  - `Papers.arxiv_2512_09459.tendsto_csitOneSidedTrunc`,
    `Papers.arxiv_2512_09459.abs_csitOneSided_sub_deriv_sub_bias_le`,
    `Papers.arxiv_2512_09459.csitOneSided_sq`.

## Source correspondence

* `CSHT_V0.tex` (`arXiv:2512.09459v1`):
  - Proof of Theorem 2.1 and Table 4
    (`\label{tb:derivative_comparison_clean}`, column 3): single-step existence and
    $\frac{M}{18}Z^2$ bound.
  - Section 4.3 item 4 and Table 4 (`\label{tb:derivative_comparison_clean}`, column 4): one-sided
    averaging and $\frac{H}{2}\,\mathrm{Re}\,f''(x)$ linear bias.

## Formalization Notes

* Existence of the improper $\varepsilon \to 0^+$ limit requires $\mathrm{Im}\,f = 0$ on the real
  evaluation locus (`h0` / `hreal`); see `README.md#formalization-notes` Item 1.
-/

public section

namespace Papers.arxiv_2512_09459

open Filter MeasureTheory Set Topology intervalIntegral
open scoped Real ComplexConjugate

/-! ### Parametric integral continuity and vertical Taylor estimates -/

private lemma continuousOn_intervalIntegral_of_isCompact {α : Type*} [PseudoMetricSpace α]
    {K : Set α} (hK : IsCompact K) {c d : ℝ} (hcd : c ≤ d) {F : α → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (K ×ˢ Icc c d)) :
    ContinuousOn (fun a ↦ ∫ t in c..d, F a t) K := by
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · simp only [intervalIntegral.integral_same]
    exact continuousOn_const
  · have hunif := (hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
    rw [Metric.uniformContinuousOn_iff] at hunif
    intro a ha
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hdc : 0 < d - c := sub_pos.mpr hlt
    obtain ⟨δ, hδ, hFδ⟩ := hunif (ε / (2 * (d - c))) (by positivity)
    refine ⟨δ, hδ, fun a' ha' hdist ↦ ?_⟩
    rw [Real.dist_eq]
    have hi : ∀ b ∈ K, IntervalIntegrable (F b) volume c d := fun b hb ↦ by
      have hc : ContinuousOn (F b) (uIcc c d) := by
        rw [uIcc_of_le hcd]
        exact hF.comp (Continuous.prodMk_right b).continuousOn fun t ht ↦ ⟨hb, ht⟩
      exact hc.intervalIntegrable
    rw [← intervalIntegral.integral_sub (hi a' ha') (hi a ha), ← Real.norm_eq_abs]
    have hle : ‖∫ t in c..d, (F a' t - F a t)‖ ≤ (ε / (2 * (d - c))) * |d - c| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [uIoc_of_le hcd] at ht
      have ht' : t ∈ Icc c d := ⟨ht.1.le, ht.2⟩
      have hd_pair : dist (a', t) (a, t) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hdist
      have hlt_pt := hFδ (a', t) ⟨ha', ht'⟩ (a, t) ⟨ha, ht'⟩ hd_pair
      rw [Real.dist_eq] at hlt_pt
      rw [Real.norm_eq_abs]
      exact hlt_pt.le
    rw [abs_of_pos hdc] at hle
    have hmul : ε / (2 * (d - c)) * (d - c) = ε / 2 := by field_simp [hdc.ne']
    linarith

private lemma vertical_quotient_eq_integral {f : ℂ → ℂ} {U : Set ℂ} {u τ : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hτ0 : τ ≠ 0)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, ((u : ℂ) + ((s * τ : ℝ) : ℂ) * Complex.I) ∈ U)
    (h0 : (f (u : ℂ)).im = 0) :
    (f ((u : ℂ) + (τ : ℂ) * Complex.I)).im / τ =
      ∫ s in (0 : ℝ)..1, (deriv f ((u : ℂ) + ((s * τ : ℝ) : ℂ) * Complex.I)).re := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (f ((u : ℂ) + ((t * τ : ℝ) : ℂ) * Complex.I)).im)
        (τ * (deriv f ((u : ℂ) + ((s * τ : ℝ) : ℂ) * Complex.I)).re) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hv := hasDerivAt_im_vertical hU hf (hseg s hs)
    have hlin : HasDerivAt (fun t : ℝ ↦ t * τ) τ s := by
      simpa using (hasDerivAt_id s).mul_const τ
    exact ((hv.comp s hlin).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [Function.comp_apply])).congr_deriv (mul_comm _ _)
  have hf1 : DifferentiableOn ℂ (deriv f) U := by
    simpa only [iteratedDeriv_one] using differentiableOn_iteratedDeriv_of_isOpen hU hf 1
  have hcont_s : ContinuousOn
      (fun s : ℝ ↦ τ * (deriv f ((u : ℂ) + ((s * τ : ℝ) : ℂ) * Complex.I)).re) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine continuousOn_const.mul (Complex.continuous_re.comp_continuousOn ?_)
    exact hf1.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun s hs ↦ hseg s hs
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_s.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hftc
  simp only [one_mul, zero_mul, Complex.ofReal_zero, add_zero, h0, sub_zero] at hftc
  rw [← hftc, mul_div_cancel_left₀ _ hτ0]

private lemma vertical_taylor_bound {f : ℂ → ℂ} {U : Set ℂ} {u Z M : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hseg : ∀ τ ∈ Icc 0 Z, ((u : ℂ) + (τ : ℂ) * Complex.I) ∈ U)
    (h0 : (f (u : ℂ)).im = 0) (h2 : (iteratedDeriv 2 f (u : ℂ)).im = 0)
    (hM : ∀ τ ∈ Icc 0 Z, ‖iteratedDeriv 3 f ((u : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ M) :
    ∀ τ ∈ Ioc 0 Z,
      |(f ((u : ℂ) + (τ : ℂ) * Complex.I)).im / τ - (deriv f (u : ℂ)).re| ≤
        (M / 6) * τ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ (f ((u : ℂ) + (t : ℂ) * Complex.I)).im
  let g₁ : ℝ → ℝ := fun t ↦ (deriv f ((u : ℂ) + (t : ℂ) * Complex.I)).re
  let g₂ : ℝ → ℝ := fun t ↦ -(iteratedDeriv 2 f ((u : ℂ) + (t : ℂ) * Complex.I)).im
  let g₃ : ℝ → ℝ := fun t ↦ -(iteratedDeriv 3 f ((u : ℂ) + (t : ℂ) * Complex.I)).re
  have hf1 : DifferentiableOn ℂ (deriv f) U := by
    simpa only [iteratedDeriv_one] using differentiableOn_iteratedDeriv_of_isOpen hU hf 1
  have hf2 := differentiableOn_iteratedDeriv_of_isOpen hU hf 2
  have hf3 := differentiableOn_iteratedDeriv_of_isOpen hU hf 3
  have hd0 : ∀ t ∈ Icc 0 Z, HasDerivAt g (g₁ t) t := fun t ht ↦
    hasDerivAt_im_vertical hU hf (hseg t ht)
  have hd1 : ∀ t ∈ Icc 0 Z, HasDerivAt g₁ (g₂ t) t := fun t ht ↦ by
    have h := hasDerivAt_re_vertical hU hf1 (hseg t ht)
    change HasDerivAt g₁ (-(deriv (deriv f) ((u : ℂ) + (t : ℂ) * Complex.I)).im) t at h
    rwa [show deriv (deriv f) = iteratedDeriv 2 f by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      at h
  have hd2 : ∀ t ∈ Icc 0 Z, HasDerivAt g₂ (g₃ t) t := fun t ht ↦ by
    have h := (hasDerivAt_im_vertical hU hf2 (hseg t ht)).neg
    change HasDerivAt (fun t : ℝ ↦ -(iteratedDeriv 2 f ((u : ℂ) + (t : ℂ) * Complex.I)).im)
      (-(deriv (iteratedDeriv 2 f) ((u : ℂ) + (t : ℂ) * Complex.I)).re) t at h
    rwa [← iteratedDeriv_succ] at h
  have hcont3 : ContinuousOn g₃ (Icc 0 Z) :=
    (Complex.continuous_re.comp_continuousOn
      (hf3.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun t ht ↦ hseg t ht)).neg
  intro τ ⟨hτ_pos, hτ_le⟩
  have hsubIcc : Icc 0 τ ⊆ Icc 0 Z := Icc_subset_Icc_right hτ_le
  let F : ℝ → ℝ := fun s ↦ g s + (τ - s) * g₁ s + ((τ - s) ^ 2 / 2) * g₂ s
  have hF_deriv : ∀ s ∈ uIcc (0 : ℝ) τ, HasDerivAt F (((τ - s) ^ 2 / 2) * g₃ s) s := by
    intro s hs
    rw [uIcc_of_le hτ_pos.le] at hs
    have hsZ : s ∈ Icc 0 Z := hsubIcc hs
    have h2 := ((hasDerivAt_const s τ).sub (hasDerivAt_id s)).mul (hd1 s hsZ)
    have h3 : HasDerivAt (fun t : ℝ ↦ (τ - t) ^ 2 / 2) (-(τ - s)) s :=
      ((((hasDerivAt_const s τ).sub (hasDerivAt_id s)).pow 2).div_const 2).congr_deriv
        (by dsimp; ring)
    exact (((hd0 s hsZ).add h2).add (h3.mul (hd2 s hsZ))).congr_deriv (by dsimp; ring)
  have hF_int : IntervalIntegrable (fun s : ℝ ↦ ((τ - s) ^ 2 / 2) * g₃ s) volume 0 τ := by
    have hcont : ContinuousOn (fun s : ℝ ↦ ((τ - s) ^ 2 / 2) * g₃ s) (uIcc 0 τ) := by
      rw [uIcc_of_le hτ_pos.le]
      exact (Continuous.continuousOn (by fun_prop)).mul (hcont3.mono hsubIcc)
    exact hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF_int
  have hF0 : F 0 = τ * g₁ 0 := by
    simp only [F, g, g₂, Complex.ofReal_zero, zero_mul, add_zero, sub_zero, h0, h2, neg_zero,
      mul_zero, zero_add]
  rw [show F τ = g τ by simp [F], hF0] at hftc
  have hdiff : g τ / τ - g₁ 0 = (1 / τ) * ∫ s in (0 : ℝ)..τ, ((τ - s) ^ 2 / 2) * g₃ s := by
    calc g τ / τ - g₁ 0 = (1 / τ) * (g τ - τ * g₁ 0) := by field_simp [hτ_pos.ne']
      _ = (1 / τ) * ∫ s in (0 : ℝ)..τ, ((τ - s) ^ 2 / 2) * g₃ s := by rw [← hftc]
  rw [show (f ((u : ℂ) + (τ : ℂ) * Complex.I)).im / τ - (deriv f (u : ℂ)).re =
    g τ / τ - g₁ 0 by simp [g, g₁], hdiff, abs_mul, abs_of_pos (one_div_pos.mpr hτ_pos)]
  have hbound_int : |∫ s in (0 : ℝ)..τ, ((τ - s) ^ 2 / 2) * g₃ s| ≤ (M / 6) * τ ^ 3 := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hτ_pos.le).trans <|
      (intervalIntegral.integral_mono_on hτ_pos.le hF_int.norm
        ((by fun_prop : Continuous fun s : ℝ ↦ ((τ - s) ^ 2 / 2) * M).intervalIntegrable 0 τ)
        fun s hs ↦ ?_).trans_eq ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (τ - s) ^ 2 / 2)]
      have hg3 : |g₃ s| ≤ M := by
        dsimp only [g₃]; rw [abs_neg]
        exact (Complex.abs_re_le_norm _).trans (hM s (hsubIcc hs))
      exact mul_le_mul_of_nonneg_left hg3 (by positivity)
    · have hprim : ∀ s ∈ uIcc (0 : ℝ) τ,
          HasDerivAt (fun t : ℝ ↦ -((τ - t) ^ 3 / 6) * M) (((τ - s) ^ 2 / 2) * M) s :=
        fun s _ ↦ ((((hasDerivAt_const s τ).sub (hasDerivAt_id s)).pow 3).div_const 6
          |>.neg.mul_const M).congr_deriv (by dsimp; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
        ((by fun_prop : Continuous fun s : ℝ ↦ ((τ - s) ^ 2 / 2) * M).intervalIntegrable 0 τ)]
      ring
  exact (mul_le_mul_of_nonneg_left hbound_int (one_div_nonneg.mpr hτ_pos.le)).trans_eq
    (by field_simp [hτ_pos.ne'])

private lemma continuousOn_vertical_quotient_ext {f : ℂ → ℂ} {U : Set ℂ} {u Z : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hseg : ∀ τ ∈ Icc 0 Z, ((u : ℂ) + (τ : ℂ) * Complex.I) ∈ U) :
    ContinuousOn
      (fun τ : ℝ ↦ ∫ s in (0 : ℝ)..1,
        (deriv f ((u : ℂ) + ((s * τ : ℝ) : ℂ) * Complex.I)).re) (Icc 0 Z) := by
  have hf1 : DifferentiableOn ℂ (deriv f) U := by
    simpa only [iteratedDeriv_one] using differentiableOn_iteratedDeriv_of_isOpen hU hf 1
  have hF : ContinuousOn
      (Function.uncurry fun τ s : ℝ ↦
        (deriv f ((u : ℂ) + ((s * τ : ℝ) : ℂ) * Complex.I)).re)
      (Icc 0 Z ×ˢ Icc 0 1) := by
    refine Complex.continuous_re.comp_continuousOn ?_
    exact hf1.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun p hp ↦
      hseg (p.2 * p.1)
        ⟨mul_nonneg hp.2.1 hp.1.1, (mul_le_of_le_one_left hp.1.1 hp.2.2).trans hp.1.2⟩
  exact continuousOn_intervalIntegral_of_isCompact isCompact_Icc zero_le_one hF

private lemma vertical_integral_bound {f : ℂ → ℂ} {U : Set ℂ} {u Z M : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hZ : 0 < Z)
    (hseg : ∀ τ ∈ Icc 0 Z, ((u : ℂ) + (τ : ℂ) * Complex.I) ∈ U)
    (h0 : (f (u : ℂ)).im = 0) (h2 : (iteratedDeriv 2 f (u : ℂ)).im = 0)
    (hM : ∀ τ ∈ Icc 0 Z, ‖iteratedDeriv 3 f ((u : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ M) :
    |(1 / Z) * (∫ τ in (0 : ℝ)..Z, (f ((u : ℂ) + (τ : ℂ) * Complex.I)).im / τ) -
      (deriv f (u : ℂ)).re| ≤ (M / 18) * Z ^ 2 := by
  let q : ℝ → ℝ := fun τ ↦
    ∫ s in (0 : ℝ)..1, (deriv f ((u : ℂ) + ((s * τ : ℝ) : ℂ) * Complex.I)).re
  have hq_cont := continuousOn_vertical_quotient_ext hU hf hseg
  have hq_int : IntervalIntegrable q volume 0 Z := by
    rw [← uIcc_of_le hZ.le] at hq_cont; exact hq_cont.intervalIntegrable
  have hq_eq : ∀ τ ∈ Ioc 0 Z,
      q τ = (f ((u : ℂ) + (τ : ℂ) * Complex.I)).im / τ := fun τ hτ ↦
    (vertical_quotient_eq_integral hU hf hτ.1.ne'
      (fun s hs ↦ hseg (s * τ)
        ⟨mul_nonneg hs.1 hτ.1.le, (mul_le_of_le_one_left hτ.1.le hs.2).trans hτ.2⟩) h0).symm
  have hint_eq : ∫ τ in (0 : ℝ)..Z, (f ((u : ℂ) + (τ : ℂ) * Complex.I)).im / τ =
      ∫ τ in (0 : ℝ)..Z, q τ :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ by
      rw [uIoc_of_le hZ.le] at hτ; exact (hq_eq τ hτ).symm)
  have hsub : (1 / Z) * (∫ τ in (0 : ℝ)..Z, q τ) - (deriv f (u : ℂ)).re =
      (1 / Z) * ∫ τ in (0 : ℝ)..Z, (q τ - (deriv f (u : ℂ)).re) := by
    rw [intervalIntegral.integral_sub hq_int intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    set I := ∫ τ in (0 : ℝ)..Z, q τ; field_simp [hZ.ne']
  rw [hint_eq, hsub, abs_mul, abs_of_pos (one_div_pos.mpr hZ)]
  have hpt := vertical_taylor_bound hU hf hseg h0 h2 hM
  have hbound_int : |∫ τ in (0 : ℝ)..Z, (q τ - (deriv f (u : ℂ)).re)| ≤ (M / 18) * Z ^ 3 := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hZ.le).trans <|
      (intervalIntegral.integral_mono_on hZ.le (hq_int.sub intervalIntegrable_const).norm
        ((by fun_prop : Continuous fun τ : ℝ ↦ (M / 6) * τ ^ 2).intervalIntegrable 0 Z)
        fun τ hτ ↦ ?_).trans_eq
          (by rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by norm_num)]; ring)
    rw [Real.norm_eq_abs]
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
    · simp [q]
    · rw [hq_eq τ ⟨hτ0, hτ.2⟩]; exact hpt τ ⟨hτ0, hτ.2⟩
  exact (mul_le_mul_of_nonneg_left hbound_int (one_div_nonneg.mpr hZ.le)).trans_eq
    (by field_simp [hZ.ne'])

/-! ### Single-step (H = 0) CSIT: existence, O(Z²) error bound, and cubic witness -/

/-- If `f` is analytic in a neighborhood of `csitSingleSeg x Z` (`0 < Z`) and real-valued at `x`,
then `τ ↦ (f (x + i τ)).im / τ` is interval-integrable on `[0, Z]`. -/
theorem intervalIntegrable_csitSingle_integrand {f : ℂ → ℂ} {x Z : ℝ}
    (hf : AnalyticOnNhd ℂ f (csitSingleSeg x Z)) (hZ : 0 < Z)
    (h0 : (f (x : ℂ)).im = 0) :
    IntervalIntegrable
      (fun τ : ℝ ↦ (f ((x : ℂ) + (τ : ℂ) * Complex.I)).im / τ) volume 0 Z := by
  obtain ⟨U, hU, hsegU, hfU⟩ := exists_isOpen_differentiableOn_of_analyticOnNhd hf
  have hseg : ∀ τ ∈ Icc 0 Z, ((x : ℂ) + (τ : ℂ) * Complex.I) ∈ U :=
    fun _ hτ ↦ hsegU (add_mul_I_mem_csitSingleSeg hτ)
  have hcont := continuousOn_vertical_quotient_ext hU hfU hseg
  rw [← uIcc_of_le hZ.le] at hcont
  refine hcont.intervalIntegrable.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  exact Eventually.of_forall fun τ hτ ↦ by
    rw [uIoc_of_le hZ.le] at hτ
    exact (vertical_quotient_eq_integral hU hfU hτ.1.ne'
      (fun s hs ↦ hseg (s * τ)
        ⟨mul_nonneg hs.1 hτ.1.le, (mul_le_of_le_one_left hτ.1.le hs.2).trans hτ.2⟩) h0).symm

/-- Existence of the improper limit defining the single-step (`H = 0`) CSIT when `f` is analytic
in a neighborhood of `csitSingleSeg x Z` (`0 < Z`) and real-valued at `x`. -/
theorem tendsto_csitSingleTrunc {f : ℂ → ℂ} {x Z : ℝ}
    (hf : AnalyticOnNhd ℂ f (csitSingleSeg x Z)) (hZ : 0 < Z)
    (h0 : (f (x : ℂ)).im = 0) :
    Tendsto (csitSingleTrunc Z f x) (𝓝[>] 0)
      (𝓝 ((1 / Z) * ∫ τ in (0 : ℝ)..Z, (f ((x : ℂ) + (τ : ℂ) * Complex.I)).im / τ)) := by
  obtain ⟨U, hU, hsegU, hfU⟩ := exists_isOpen_differentiableOn_of_analyticOnNhd hf
  have hseg : ∀ τ ∈ Icc 0 Z, ((x : ℂ) + (τ : ℂ) * Complex.I) ∈ U :=
    fun _ hτ ↦ hsegU (add_mul_I_mem_csitSingleSeg hτ)
  let q : ℝ → ℝ := fun τ ↦
    ∫ s in (0 : ℝ)..1, (deriv f ((x : ℂ) + ((s * τ : ℝ) : ℂ) * Complex.I)).re
  have hcont := continuousOn_vertical_quotient_ext hU hfU hseg
  have hint_q : IntervalIntegrable q volume 0 Z := by
    rw [← uIcc_of_le hZ.le] at hcont; exact hcont.intervalIntegrable
  have hq_eq : ∀ τ ∈ Ioc 0 Z,
      q τ = (f ((x : ℂ) + (τ : ℂ) * Complex.I)).im / τ := fun τ hτ ↦
    (vertical_quotient_eq_integral hU hfU hτ.1.ne'
      (fun s hs ↦ hseg (s * τ)
        ⟨mul_nonneg hs.1 hτ.1.le, (mul_le_of_le_one_left hτ.1.le hs.2).trans hτ.2⟩) h0).symm
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have h0_lim : Tendsto (fun ε : ℝ ↦ ∫ τ in (0 : ℝ)..ε, q τ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (g := fun ε : ℝ ↦ (max C 0) * |ε|)
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (by
          filter_upwards [Ioo_mem_nhdsGT hZ] with ε hε
          simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
            (a := (0 : ℝ)) (b := ε) (C := max C 0) fun τ hτ ↦ by
              rw [uIoc_of_le hε.1.le] at hτ
              exact (hC τ ⟨hτ.1.le, hτ.2.trans hε.2.le⟩).trans (le_max_left C 0))
        (by
          have hc : Continuous (fun ε : ℝ ↦ (max C 0) * |ε|) := by fun_prop
          simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
  have hint_eq : ∫ τ in (0 : ℝ)..Z, q τ =
      ∫ τ in (0 : ℝ)..Z, (f ((x : ℂ) + (τ : ℂ) * Complex.I)).im / τ :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ by
      rw [uIoc_of_le hZ.le] at hτ; exact hq_eq τ hτ)
  have hlim_q : Tendsto
      (fun ε : ℝ ↦ (1 / Z) * ((∫ τ in (0 : ℝ)..Z, q τ) - ∫ τ in (0 : ℝ)..ε, q τ))
      (𝓝[>] 0) (𝓝 ((1 / Z) * ∫ τ in (0 : ℝ)..Z, q τ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub h0_lim).const_mul (1 / Z)
  rw [← hint_eq]
  refine hlim_q.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hZ] with ε hε
  rw [csitSingleTrunc_def]; congr 1
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hint_q.mono_set (by
      rw [uIcc_of_le hε.1.le, uIcc_of_le hZ.le]; exact Icc_subset_Icc_right hε.2.le))
    (hint_q.mono_set (by
      rw [uIcc_of_le hε.2.le, uIcc_of_le hZ.le]; exact Icc_subset_Icc_left hε.1.le))
  have heq_sub : ∫ τ in ε..Z, q τ =
      ∫ τ in ε..Z, (f ((x : ℂ) + (τ : ℂ) * Complex.I)).im / τ := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hε.2.le] at hτ; exact hq_eq τ ⟨hε.1.trans_le hτ.1, hτ.2⟩
  linarith

/-- Sharp second-order error bound for the single-step (`H = 0`) CSIT: if `f` is analytic in a
neighborhood of `csitSingleSeg x Z` (`0 < Z`), real-valued on a real neighborhood of `x`, and
satisfies `‖f^{(3)}(z)‖ ≤ M` on `csitSingleSeg x Z`, then
$|(\mathcal{C}_{0,Z} f)(x) - \mathrm{Re}\,f'(x)| \le \frac{M}{18} Z^2$. -/
theorem abs_csitSingle_sub_deriv_le {f : ℂ → ℂ} {x Z M : ℝ}
    (hf : AnalyticOnNhd ℂ f (csitSingleSeg x Z)) (hZ : 0 < Z)
    (hreal : ∀ᶠ y : ℝ in 𝓝 x, (f (y : ℂ)).im = 0)
    (hM : ∀ z ∈ csitSingleSeg x Z, ‖iteratedDeriv 3 f z‖ ≤ M) :
    |csitSingle Z f x - (deriv f (x : ℂ)).re| ≤ (M / 18) * Z ^ 2 := by
  obtain ⟨U, hU, hsegU, hfU⟩ := exists_isOpen_differentiableOn_of_analyticOnNhd hf
  have hseg : ∀ τ ∈ Icc 0 Z, ((x : ℂ) + (τ : ℂ) * Complex.I) ∈ U :=
    fun _ hτ ↦ hsegU (add_mul_I_mem_csitSingleSeg hτ)
  have hxU : (x : ℂ) ∈ U := by simpa using hseg 0 ⟨le_rfl, hZ.le⟩
  have h0 : (f (x : ℂ)).im = 0 := by
    simpa using im_iteratedDeriv_eq_zero_of_eventuallyEq hU hfU hxU hreal 0
  have h2 : (iteratedDeriv 2 f (x : ℂ)).im = 0 :=
    im_iteratedDeriv_eq_zero_of_eventuallyEq hU hfU hxU hreal 2
  have hlim := tendsto_csitSingleTrunc hf hZ h0
  rw [csitSingle_def, hlim.limUnder_eq]
  exact vertical_integral_bound hU hfU hZ hseg h0 h2
    fun _ hτ ↦ hM _ (add_mul_I_mem_csitSingleSeg hτ)

/-- Sharpness witness for the single-step CSIT error bound: for $f(z) = z^3$ (where
$f^{(3)} \equiv 6$), $(\mathcal{C}_{0,Z} f)(x) = 3 x^2 - \frac{1}{3} Z^2$, attaining the exact
coefficient $\frac{M}{18} = \frac{1}{3}$. -/
theorem csitSingle_cube {Z : ℝ} (hZ : 0 < Z) (x : ℝ) :
    csitSingle Z (fun z : ℂ ↦ z ^ 3) x = 3 * x ^ 2 - Z ^ 2 / 3 := by
  have hf : AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ 3) (csitSingleSeg x Z) :=
    analyticOnNhd_of_differentiable (differentiable_pow 3) _
  have hlim := tendsto_csitSingleTrunc hf hZ (by norm_cast)
  rw [csitSingle_def, hlim.limUnder_eq]
  have hcongr : ∫ τ in (0 : ℝ)..Z, ((((x : ℂ) + (τ : ℂ) * Complex.I) ^ 3)).im / τ =
      ∫ τ in (0 : ℝ)..Z, (3 * x ^ 2 - τ ^ 2) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
    rw [uIoc_of_le hZ.le] at hτ
    have hpow : (((x : ℂ) + (τ : ℂ) * Complex.I) ^ 3).im = 3 * x ^ 2 * τ - τ ^ 3 := by
      simp [pow_three, Complex.mul_im, Complex.mul_re]; ring
    rw [hpow]; field_simp [hτ.1.ne']
  rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_pow 2).intervalIntegrable 0 Z),
    intervalIntegral.integral_const, integral_pow]
  simp only [smul_eq_mul, zero_pow (by norm_num : 2 + 1 ≠ 0), sub_zero]
  field_simp [hZ.ne']
  ring

/-! ### Horizontal Taylor estimates and parametric rectangular double integrals -/

private lemma abs_re_deriv_sub_taylor_le {f : ℂ → ℂ} {x a b M : ℝ}
    (hf : AnalyticOnNhd ℂ f ((fun η : ℝ ↦ ((x + η : ℝ) : ℂ)) '' Icc a b))
    (ha : a ≤ 0) (hb : 0 ≤ b)
    (hM : ∀ η ∈ Icc a b, ‖iteratedDeriv 3 f ((x + η : ℝ) : ℂ)‖ ≤ M)
    {η : ℝ} (hη : η ∈ Icc a b) :
    |(deriv f ((x + η : ℝ) : ℂ)).re - (deriv f (x : ℂ)).re -
      η * (iteratedDeriv 2 f (x : ℂ)).re| ≤ (M / 2) * η ^ 2 := by
  obtain ⟨U, hU, hsegU, hfU⟩ := exists_isOpen_differentiableOn_of_analyticOnNhd hf
  have hseg : ∀ t ∈ Icc a b, ((x + t : ℝ) : ℂ) ∈ U := fun t ht ↦ hsegU ⟨t, ht, rfl⟩
  let h : ℝ → ℝ := fun t ↦ (deriv f ((x + t : ℝ) : ℂ)).re
  let h₁ : ℝ → ℝ := fun t ↦ (iteratedDeriv 2 f ((x + t : ℝ) : ℂ)).re
  let h₂ : ℝ → ℝ := fun t ↦ (iteratedDeriv 3 f ((x + t : ℝ) : ℂ)).re
  have hf1 : DifferentiableOn ℂ (deriv f) U := by
    simpa only [iteratedDeriv_one] using differentiableOn_iteratedDeriv_of_isOpen hU hfU 1
  have hf2 := differentiableOn_iteratedDeriv_of_isOpen hU hfU 2
  have hf3 := differentiableOn_iteratedDeriv_of_isOpen hU hfU 3
  have hd0 : ∀ t ∈ Icc a b, HasDerivAt h (h₁ t) t := fun t ht ↦ by
    have hd_real := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (x + t)
      (hasDerivAt_comp_ofReal hU hf1 (hseg t ht))
    change HasDerivAt (fun s : ℝ ↦ (deriv f (s : ℂ)).re)
      (deriv (deriv f) ((x + t : ℝ) : ℂ)).re (x + t) at hd_real
    rw [show deriv (deriv f) = iteratedDeriv 2 f by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      at hd_real
    exact (hd_real.comp t ((hasDerivAt_id t).const_add x)).congr_deriv (mul_one _)
  have hd1 : ∀ t ∈ Icc a b, HasDerivAt h₁ (h₂ t) t := fun t ht ↦ by
    have hd_real := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (x + t)
      (hasDerivAt_comp_ofReal hU hf2 (hseg t ht))
    change HasDerivAt (fun s : ℝ ↦ (iteratedDeriv 2 f (s : ℂ)).re)
      (deriv (iteratedDeriv 2 f) ((x + t : ℝ) : ℂ)).re (x + t) at hd_real
    rw [← iteratedDeriv_succ] at hd_real
    exact (hd_real.comp t ((hasDerivAt_id t).const_add x)).congr_deriv (mul_one _)
  have htη_mem : ∀ t ∈ Icc (0 : ℝ) 1, t * η ∈ Icc a b := fun t ht ↦ by
    have hsub := uIcc_subset_Icc ⟨ha, hb⟩ hη
    refine hsub ?_
    rcases le_total 0 η with hη0 | hη0
    · rw [uIcc_of_le hη0]; exact ⟨mul_nonneg ht.1 hη0, mul_le_of_le_one_left hη0 ht.2⟩
    · rw [uIcc_of_ge hη0]
      exact ⟨by nlinarith [ht.1, ht.2], mul_nonpos_of_nonneg_of_nonpos ht.1 hη0⟩
  let G : ℝ → ℝ := fun t ↦ h (t * η) + (1 - t) * η * h₁ (t * η)
  have hG_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt G ((1 - t) * η ^ 2 * h₂ (t * η)) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have hlin : HasDerivAt (fun s : ℝ ↦ s * η) η t := by
      simpa using (hasDerivAt_id t).mul_const η
    have h1 := (hd0 (t * η) (htη_mem t ht)).comp t hlin
    have h2a := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const η)
    have h2b := (hd1 (t * η) (htη_mem t ht)).comp t hlin
    exact (h1.add (h2a.mul h2b)).congr_deriv (by dsimp [Function.comp_apply]; ring)
  have hG_cont : ContinuousOn (fun t : ℝ ↦ (1 - t) * η ^ 2 * h₂ (t * η)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine (Continuous.continuousOn (by fun_prop)).mul (Complex.continuous_re.comp_continuousOn ?_)
    exact hf3.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun t ht ↦
      hseg (t * η) (htη_mem t ht)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hG_cont.intervalIntegrable
  rw [show G 1 = (deriv f ((x + η : ℝ) : ℂ)).re by simp [G, h],
    show G 0 = (deriv f (x : ℂ)).re + η * (iteratedDeriv 2 f (x : ℂ)).re by simp [G, h, h₁]] at hftc
  rw [show (deriv f ((x + η : ℝ) : ℂ)).re - (deriv f (x : ℂ)).re -
      η * (iteratedDeriv 2 f (x : ℂ)).re = ∫ t in (0 : ℝ)..1, (1 - t) * η ^ 2 * h₂ (t * η)
    by linarith, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans <|
    (intervalIntegral.integral_mono_on zero_le_one hG_cont.intervalIntegrable.norm
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * η ^ 2 * M).intervalIntegrable 0 1)
      fun t ht ↦ ?_).trans_eq ?_
  · have hw : 0 ≤ (1 - t) * η ^ 2 := mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg η)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hM _ (htη_mem t ht))) hw
  · have hprim : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -((1 - s) ^ 2 / 2) * η ^ 2 * M) ((1 - t) * η ^ 2 * M) t :=
      fun t _ ↦ ((((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 2).div_const 2
        |>.neg.mul_const (η ^ 2)).mul_const M)).congr_deriv (by dsimp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * η ^ 2 * M).intervalIntegrable 0 1)]; ring

private lemma continuousOn_rect_quotient_ext {f : ℂ → ℂ} {U : Set ℂ} {x a b Z : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hrect : ∀ η ∈ Icc a b, ∀ τ ∈ Icc 0 Z, ((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I ∈ U) :
    ContinuousOn
      (Function.uncurry fun η τ : ℝ ↦
        ∫ s in (0 : ℝ)..1, (deriv f (((x + η : ℝ) : ℂ) + ((s * τ : ℝ) : ℂ) * Complex.I)).re)
      (Icc a b ×ˢ Icc 0 Z) := by
  have hf1 : DifferentiableOn ℂ (deriv f) U := by
    simpa only [iteratedDeriv_one] using differentiableOn_iteratedDeriv_of_isOpen hU hf 1
  have hG_cont : ContinuousOn
      (Function.uncurry fun (p : ℝ × ℝ) (s : ℝ) ↦
        (deriv f (((x + p.1 : ℝ) : ℂ) + ((s * p.2 : ℝ) : ℂ) * Complex.I)).re)
      ((Icc a b ×ˢ Icc 0 Z) ×ˢ Icc (0 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn <|
      hf1.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun p hp ↦
        hrect p.1.1 hp.1.1 (p.2 * p.1.2)
          ⟨mul_nonneg hp.2.1 hp.1.2.1, (mul_le_of_le_one_left hp.1.2.1 hp.2.2).trans hp.1.2.2⟩
  exact continuousOn_intervalIntegral_of_isCompact
    (isCompact_Icc.prod isCompact_Icc) zero_le_one hG_cont

private lemma continuousOn_integral_im_div_rect {f : ℂ → ℂ} {x a b Z : ℝ}
    (hf : AnalyticOnNhd ℂ f
      ((fun p : ℝ × ℝ ↦ ((x + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) '' (Icc a b ×ˢ Icc 0 Z)))
    (hZ : 0 < Z) (hreal : ∀ η ∈ Icc a b, (f ((x + η : ℝ) : ℂ)).im = 0) :
    ContinuousOn (fun η : ℝ ↦
      ∫ τ in (0 : ℝ)..Z, (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ) (Icc a b) := by
  obtain ⟨U, hU, hrectU, hfU⟩ := exists_isOpen_differentiableOn_of_analyticOnNhd hf
  have hrect : ∀ η ∈ Icc a b, ∀ τ ∈ Icc 0 Z, ((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I ∈ U :=
    fun η hη τ hτ ↦ hrectU ⟨(η, τ), ⟨hη, hτ⟩, rfl⟩
  let Q : ℝ → ℝ → ℝ := fun η τ ↦
    ∫ s in (0 : ℝ)..1, (deriv f (((x + η : ℝ) : ℂ) + ((s * τ : ℝ) : ℂ) * Complex.I)).re
  refine (continuousOn_intervalIntegral_of_isCompact isCompact_Icc hZ.le
    (continuousOn_rect_quotient_ext hU hfU hrect)).congr fun η hη ↦ ?_
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
  rw [uIoc_of_le hZ.le] at hτ
  exact vertical_quotient_eq_integral hU hfU hτ.1.ne'
    (fun s hs ↦ hrect η hη (s * τ)
      ⟨mul_nonneg hs.1 hτ.1.le, (mul_le_of_le_one_left hτ.1.le hs.2).trans hτ.2⟩) (hreal η hη)

private lemma tendsto_integral_im_div_rect {f : ℂ → ℂ} {x a b Z : ℝ}
    (hf : AnalyticOnNhd ℂ f
      ((fun p : ℝ × ℝ ↦ ((x + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) '' (Icc a b ×ˢ Icc 0 Z)))
    (hab : a ≤ b) (hZ : 0 < Z) (hreal : ∀ η ∈ Icc a b, (f ((x + η : ℝ) : ℂ)).im = 0) :
    Tendsto (fun ε : ℝ ↦ ∫ η in a..b, ∫ τ in ε..Z,
        (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ)
      (𝓝[>] 0)
      (𝓝 (∫ η in a..b, ∫ τ in (0 : ℝ)..Z,
        (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ)) := by
  obtain ⟨U, hU, hrectU, hfU⟩ := exists_isOpen_differentiableOn_of_analyticOnNhd hf
  have hrect : ∀ η ∈ Icc a b, ∀ τ ∈ Icc 0 Z, ((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I ∈ U :=
    fun η hη τ hτ ↦ hrectU ⟨(η, τ), ⟨hη, hτ⟩, rfl⟩
  let Q : ℝ → ℝ → ℝ := fun η τ ↦
    ∫ s in (0 : ℝ)..1, (deriv f (((x + η : ℝ) : ℂ) + ((s * τ : ℝ) : ℂ) * Complex.I)).re
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_rect_quotient_ext hU hfU hrect)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero' (g := fun ε : ℝ ↦ (max C 0) * |ε| * |b - a|)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hZ] with ε ⟨hε0, hεZ⟩
    have hcont_full := continuousOn_integral_im_div_rect hf hZ hreal
    have hnum : ContinuousOn (fun p : ℝ × ℝ ↦
        (f (((x + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)).im) (Icc a b ×ˢ Icc ε Z) :=
      Complex.continuous_im.comp_continuousOn
        (hfU.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun p hp ↦
          hrect p.1 hp.1 p.2 ⟨hε0.le.trans hp.2.1, hp.2.2⟩)
    have hcont_eps := continuousOn_intervalIntegral_of_isCompact isCompact_Icc hεZ.le
      (F := fun η τ : ℝ ↦ (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ)
      (hnum.div continuousOn_snd fun p hp ↦ (hε0.trans_le hp.2.1).ne')
    have hi_full : IntervalIntegrable (fun η : ℝ ↦
        ∫ τ in (0 : ℝ)..Z, (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ) volume a b := by
      rw [← uIcc_of_le hab] at hcont_full; exact hcont_full.intervalIntegrable
    have hi_eps : IntervalIntegrable (fun η : ℝ ↦
        ∫ τ in ε..Z, (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ) volume a b := by
      rw [← uIcc_of_le hab] at hcont_eps; exact hcont_eps.intervalIntegrable
    rw [← intervalIntegral.integral_sub hi_eps hi_full]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun η hη ↦ ?_
    rw [uIoc_of_le hab] at hη
    have hη' : η ∈ Icc a b := ⟨hη.1.le, hη.2⟩
    have hcont_q := continuousOn_vertical_quotient_ext hU hfU (hrect η hη')
    have hint_q : IntervalIntegrable (Q η) volume 0 Z := by
      rw [← uIcc_of_le hZ.le] at hcont_q; exact hcont_q.intervalIntegrable
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint_q.mono_set (by
        rw [uIcc_of_le hε0.le, uIcc_of_le hZ.le]; exact Icc_subset_Icc_right hεZ.le))
      (hint_q.mono_set (by
        rw [uIcc_of_le hεZ.le, uIcc_of_le hZ.le]; exact Icc_subset_Icc_left hε0.le))
    have hq_eq : ∀ τ ∈ Ioc 0 Z,
        Q η τ = (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ := fun τ hτ ↦
      (vertical_quotient_eq_integral hU hfU hτ.1.ne'
        (fun s hs ↦ hrect η hη' (s * τ)
          ⟨mul_nonneg hs.1 hτ.1.le, (mul_le_of_le_one_left hτ.1.le hs.2).trans hτ.2⟩)
        (hreal η hη')).symm
    have heq0Z : ∫ τ in (0 : ℝ)..Z, Q η τ =
        ∫ τ in (0 : ℝ)..Z, (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ by
        rw [uIoc_of_le hZ.le] at hτ; exact hq_eq τ hτ)
    have heqεZ : ∫ τ in ε..Z, Q η τ =
        ∫ τ in ε..Z, (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le hεZ.le] at hτ; exact hq_eq τ ⟨hε0.trans_le hτ.1, hτ.2⟩
    rw [show (∫ τ in ε..Z, (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ) -
        (∫ τ in (0 : ℝ)..Z, (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ) =
        -(∫ τ in (0 : ℝ)..ε, Q η τ) by linarith, norm_neg]
    simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := ε) (C := max C 0) fun τ hτ ↦ by
        rw [uIoc_of_le hε0.le] at hτ
        exact (hC (η, τ) ⟨hη', ⟨hτ.1.le, hτ.2.trans hεZ.le⟩⟩).trans (le_max_left C 0)
  · have hc : Continuous (fun ε : ℝ ↦ (max C 0) * |ε| * |b - a|) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

/-! ### One-sided averaging (η ∈ [0, H]): existence, linear-bias bound, and quadratic witness -/

/-- Existence of the improper limit defining the one-sided (`η ∈ [0, H]`) CSIT when `f` is
analytic in a neighborhood of `csitOneSidedRect x H Z` (`0 < H`, `0 < Z`) and real-valued on
`[x, x + H]`. -/
theorem tendsto_csitOneSidedTrunc {f : ℂ → ℂ} {x H Z : ℝ}
    (hf : AnalyticOnNhd ℂ f (csitOneSidedRect x H Z)) (hH : 0 < H) (hZ : 0 < Z)
    (hreal : ∀ η ∈ Icc 0 H, (f ((x + η : ℝ) : ℂ)).im = 0) :
    Tendsto (csitOneSidedTrunc H Z f x) (𝓝[>] 0)
      (𝓝 ((1 / (H * Z)) *
        ∫ η in (0 : ℝ)..H, ∫ τ in (0 : ℝ)..Z,
          (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ)) := by
  have hf_img : AnalyticOnNhd ℂ f
      ((fun p : ℝ × ℝ ↦ ((x + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) ''
        (Icc 0 H ×ˢ Icc 0 Z)) := by
    rwa [← csitOneSidedRect_eq_image]
  have hlim := tendsto_integral_im_div_rect hf_img hH.le hZ hreal
  exact (hlim.const_mul (1 / (H * Z))).congr fun ε ↦ (csitOneSidedTrunc_def H Z f x ε).symm

/-- Error expansion for the one-sided (`η ∈ [0, H]`) CSIT displaying the linear bias
$\frac{H}{2}\,\mathrm{Re}\,f''(x)$: for `f` analytic in a neighborhood of
`csitOneSidedRect x H Z` (`0 < H`, `0 < Z`), real-valued on `[x, x + H]`, and satisfying
`‖f^{(3)}(z)‖ ≤ M` on `csitOneSidedRect x H Z`,
$$\bigl|\mathcal{C}^{\mathrm{one}}_{H,Z} f(x) - \mathrm{Re}\,f'(x) -
\tfrac{H}{2}\,\mathrm{Re}\,f''(x)\bigr| \le \frac{M}{6} H^2 + \frac{M}{18} Z^2.$$ -/
theorem abs_csitOneSided_sub_deriv_sub_bias_le {f : ℂ → ℂ} {x H Z M : ℝ}
    (hf : AnalyticOnNhd ℂ f (csitOneSidedRect x H Z)) (hH : 0 < H) (hZ : 0 < Z)
    (hreal : ∀ η ∈ Icc 0 H, (f ((x + η : ℝ) : ℂ)).im = 0)
    (hM : ∀ z ∈ csitOneSidedRect x H Z, ‖iteratedDeriv 3 f z‖ ≤ M) :
    |csitOneSided H Z f x - (deriv f (x : ℂ)).re -
        (H / 2) * (iteratedDeriv 2 f (x : ℂ)).re| ≤
      (M / 6) * H ^ 2 + (M / 18) * Z ^ 2 := by
  rw [csitOneSided_def, (tendsto_csitOneSidedTrunc hf hH hZ hreal).limUnder_eq]
  obtain ⟨U, hU, hrectU, hfU⟩ := exists_isOpen_differentiableOn_of_analyticOnNhd hf
  have hrect : ∀ η ∈ Icc 0 H, ∀ τ ∈ Icc 0 Z, ((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I ∈ U :=
    fun _ hη _ hτ ↦ hrectU (add_add_mul_I_mem_csitOneSidedRect hη hτ)
  have h2_im : ∀ η ∈ Icc 0 H, (iteratedDeriv 2 f ((x + η : ℝ) : ℂ)).im = 0 := fun η hη ↦
    im_iteratedDeriv_ofReal_eq_zero hU hfU (by linarith : x < x + H)
      (fun t ht ↦ by
        simpa [add_sub_cancel] using hrect (t - x) ⟨by linarith [ht.1], by linarith [ht.2]⟩ 0
          ⟨le_rfl, hZ.le⟩)
      (fun t ht ↦ by
        simpa [add_sub_cancel] using hreal (t - x) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      2 (x + η) ⟨by linarith [hη.1], by linarith [hη.2]⟩
  let V : ℝ → ℝ := fun η ↦
    (1 / Z) * ∫ τ in (0 : ℝ)..Z, (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ
  let D : ℝ → ℝ := fun η ↦ (deriv f ((x + η : ℝ) : ℂ)).re
  have hf_img : AnalyticOnNhd ℂ f
      ((fun p : ℝ × ℝ ↦ ((x + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) ''
        (Icc 0 H ×ˢ Icc 0 Z)) := by rwa [← csitOneSidedRect_eq_image]
  have hV_cont : ContinuousOn V (Icc 0 H) :=
    continuousOn_const.mul (continuousOn_integral_im_div_rect hf_img hZ hreal)
  have hf1 : DifferentiableOn ℂ (deriv f) U := by
    simpa only [iteratedDeriv_one] using differentiableOn_iteratedDeriv_of_isOpen hU hfU 1
  have hD_cont : ContinuousOn D (Icc 0 H) :=
    Complex.continuous_re.comp_continuousOn
      (hf1.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun η hη ↦
        by simpa using hrect η hη 0 ⟨le_rfl, hZ.le⟩)
  have hV_int : IntervalIntegrable V volume 0 H := by
    rw [← uIcc_of_le hH.le] at hV_cont; exact hV_cont.intervalIntegrable
  have hD_int : IntervalIntegrable D volume 0 H := by
    rw [← uIcc_of_le hH.le] at hD_cont; exact hD_cont.intervalIntegrable
  have hrewrite :
      (1 / (H * Z)) *
        (∫ η in (0 : ℝ)..H, ∫ τ in (0 : ℝ)..Z,
          (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ) -
        (deriv f (x : ℂ)).re - (H / 2) * (iteratedDeriv 2 f (x : ℂ)).re =
      (1 / H) * (∫ η in (0 : ℝ)..H, (V η - D η)) +
      (1 / H) * (∫ η in (0 : ℝ)..H,
        (D η - (deriv f (x : ℂ)).re - η * (iteratedDeriv 2 f (x : ℂ)).re)) := by
    have hV_eq : (1 / (H * Z)) *
        (∫ η in (0 : ℝ)..H, ∫ τ in (0 : ℝ)..Z,
          (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ) =
        (1 / H) * ∫ η in (0 : ℝ)..H, V η := by
      simp only [V, intervalIntegral.integral_const_mul]
      set I := ∫ η in (0 : ℝ)..H, ∫ τ in (0 : ℝ)..Z,
        (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ
      field_simp [hH.ne', hZ.ne']
    have hlin : ∫ η in (0 : ℝ)..H, η * (iteratedDeriv 2 f (x : ℂ)).re =
        (H ^ 2 / 2) * (iteratedDeriv 2 f (x : ℂ)).re := by
      rw [intervalIntegral.integral_mul_const, integral_id]; ring
    have hconst : ∫ _ in (0 : ℝ)..H, (deriv f (x : ℂ)).re = H * (deriv f (x : ℂ)).re := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hlin_int : IntervalIntegrable (fun η ↦ η * (iteratedDeriv 2 f (x : ℂ)).re)
        volume 0 H := (continuous_id.mul continuous_const).intervalIntegrable 0 H
    rw [hV_eq, intervalIntegral.integral_sub hV_int hD_int,
      intervalIntegral.integral_sub (hD_int.sub intervalIntegrable_const) hlin_int,
      intervalIntegral.integral_sub hD_int intervalIntegrable_const, hlin, hconst]
    set IV := ∫ η in (0 : ℝ)..H, V η
    set ID := ∫ η in (0 : ℝ)..H, D η
    field_simp [hH.ne']; ring
  rw [hrewrite]
  have hterm1 : |(1 / H) * ∫ η in (0 : ℝ)..H, (V η - D η)| ≤ (M / 18) * Z ^ 2 := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hH), ← Real.norm_eq_abs]
    have hbd : ‖∫ η in (0 : ℝ)..H, (V η - D η)‖ ≤ ((M / 18) * Z ^ 2) * |H - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun η hη ↦ by
        rw [uIoc_of_le hH.le] at hη
        have hη' : η ∈ Icc 0 H := ⟨hη.1.le, hη.2⟩
        simpa [V, D, Real.norm_eq_abs] using vertical_integral_bound hU hfU hZ (hrect η hη')
          (hreal η hη') (h2_im η hη') fun _ hτ ↦ hM _ (add_add_mul_I_mem_csitOneSidedRect hη' hτ)
    rw [sub_zero, abs_of_pos hH] at hbd
    exact (mul_le_mul_of_nonneg_left hbd (one_div_nonneg.mpr hH.le)).trans_eq
      (by field_simp [hH.ne'])
  have hterm2 : |(1 / H) * ∫ η in (0 : ℝ)..H,
      (D η - (deriv f (x : ℂ)).re - η * (iteratedDeriv 2 f (x : ℂ)).re)| ≤ (M / 6) * H ^ 2 := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hH), ← Real.norm_eq_abs]
    have hmem0 : ∀ η ∈ Icc 0 H, ((x + η : ℝ) : ℂ) ∈ csitOneSidedRect x H Z := fun η hη ↦ by
      simpa using add_add_mul_I_mem_csitOneSidedRect (x := x) (H := H) (Z := Z) hη ⟨le_rfl, hZ.le⟩
    have hf_horiz : AnalyticOnNhd ℂ f ((fun η : ℝ ↦ ((x + η : ℝ) : ℂ)) '' Icc 0 H) :=
      hf.mono (by rintro _ ⟨η, hη, rfl⟩; exact hmem0 η hη)
    have hint_diff : IntervalIntegrable
        (fun η : ℝ ↦ D η - (deriv f (x : ℂ)).re - η * (iteratedDeriv 2 f (x : ℂ)).re)
        volume 0 H :=
      (hD_int.sub intervalIntegrable_const).sub
        ((continuous_id.mul continuous_const).intervalIntegrable 0 H)
    have hbd : ‖∫ η in (0 : ℝ)..H,
        (D η - (deriv f (x : ℂ)).re - η * (iteratedDeriv 2 f (x : ℂ)).re)‖ ≤ (M / 6) * H ^ 3 :=
      (intervalIntegral.norm_integral_le_integral_norm hH.le).trans <|
        (intervalIntegral.integral_mono_on hH.le hint_diff.norm
          ((by fun_prop : Continuous fun η : ℝ ↦ (M / 2) * η ^ 2).intervalIntegrable 0 H)
          fun η hη ↦ by
            simpa [D, Real.norm_eq_abs] using abs_re_deriv_sub_taylor_le hf_horiz le_rfl hH.le
              (fun t ht ↦ hM _ (hmem0 t ht)) hη).trans_eq
          (by rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by norm_num)]; ring)
    exact (mul_le_mul_of_nonneg_left hbd (one_div_nonneg.mpr hH.le)).trans_eq
      (by field_simp [hH.ne'])
  exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (add_comm _ _))

/-- Linear-bias witness for one-sided averaging: for $f(z) = z^2$,
$\mathcal{C}^{\mathrm{one}}_{H,Z}(z^2)(x) = 2 x + H = f'(x) + \frac{H}{2} f''(x)$. -/
theorem csitOneSided_sq {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z) (x : ℝ) :
    csitOneSided H Z (fun z : ℂ ↦ z ^ 2) x = 2 * x + H := by
  have hf : AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ 2) (csitOneSidedRect x H Z) :=
    analyticOnNhd_of_differentiable (differentiable_pow 2) _
  have hlim := tendsto_csitOneSidedTrunc hf hH hZ (fun _ _ ↦ by norm_cast)
  rw [csitOneSided_def, hlim.limUnder_eq]
  have hinner : ∀ η : ℝ,
      ∫ τ in (0 : ℝ)..Z, ((((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ 2).im / τ =
        2 * (x + η) * Z := fun η ↦ by
    have hcongr : ∫ τ in (0 : ℝ)..Z, ((((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ 2).im / τ =
        ∫ _ in (0 : ℝ)..Z, (2 * (x + η)) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
      rw [uIoc_of_le hZ.le] at hτ
      have him : ((((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ 2).im = 2 * (x + η) * τ := by
        simp [sq, Complex.mul_im, Complex.mul_re]; ring
      rw [him, mul_div_cancel_right₀ _ hτ.1.ne']
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  simp_rw [hinner]
  have hprim : ∀ η ∈ uIcc (0 : ℝ) H,
      HasDerivAt (fun t : ℝ ↦ (x + t) ^ 2 * Z) (2 * (x + η) * Z) η := fun η _ ↦
    ((((hasDerivAt_id η).const_add x).pow 2).mul_const Z).congr_deriv (by dsimp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    ((by fun_prop : Continuous fun η : ℝ ↦ 2 * (x + η) * Z).intervalIntegrable 0 H)]
  field_simp [hH.ne', hZ.ne']
  ring

end Papers.arxiv_2512_09459
