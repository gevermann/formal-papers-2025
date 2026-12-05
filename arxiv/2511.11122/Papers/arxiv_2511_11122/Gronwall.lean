module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Huang, Dante Kalise, Hicham
   Kouhkouh, "Non-Convex Global Optimization as an Optimal Stabilization Problem: Convergence
   Rates", arXiv:2511.11122, https://arxiv.org/abs/2511.11122. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Exponential Helpers and Differential Grönwall Inequalities

Real-analytic exponential integral bounds and differential Grönwall inequalities for absolutely
continuous functions used throughout the convergence analysis of `arXiv:2511.11122`.

## Source correspondence
- Used in `main.tex`, Sections 3 and 4.

## Formalization notes
None in this module.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2511_11122

/-! ### 1. Exponential Integral and Elementary Scalar Bounds -/

section ExponentialHelpers

/-- For any positive real `z`, `(1 - Real.exp (-z))⁻¹ ≤ 1 + z⁻¹`. -/
theorem inv_one_sub_exp_neg_le {z : ℝ} (hz : 0 < z) :
    (1 - Real.exp (-z))⁻¹ ≤ 1 + z⁻¹ := by
  have hexp_lt : Real.exp (-z) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)
  have hden_pos : 0 < 1 - Real.exp (-z) := sub_pos.mpr hexp_lt
  rw [inv_le_iff_one_le_mul₀' hden_pos]
  have hadd : z + 1 ≤ Real.exp z := Real.add_one_le_exp z
  have hmul : (z + 1) * Real.exp (-z) ≤ 1 := by
    calc
      (z + 1) * Real.exp (-z) ≤ Real.exp z * Real.exp (-z) :=
        mul_le_mul_of_nonneg_right hadd (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have halg : (1 - Real.exp (-z)) * (1 + z⁻¹) = 1 + (1 - (z + 1) * Real.exp (-z)) / z := by
    field_simp [hz.ne']
    ring
  rw [halg]
  linarith [div_nonneg (sub_nonneg.mpr hmul) hz.le]

/-- Exact evaluation of `∫ s in a..t, Real.exp (-δ * (t - s))` for `δ ≠ 0`. -/
theorem integral_exp_neg_mul_sub {δ : ℝ} (hδ : δ ≠ 0) (a t : ℝ) :
    ∫ s in a..t, Real.exp (-δ * (t - s)) = (1 - Real.exp (-δ * (t - a))) / δ := by
  have hderiv : ∀ s ∈ uIcc a t,
      HasDerivAt (fun r ↦ Real.exp (-δ * (t - r)) / δ) (Real.exp (-δ * (t - s))) s := by
    intro s _
    have hinner : HasDerivAt (fun r ↦ -δ * (t - r)) δ s := by
      have hsub : HasDerivAt (fun r ↦ t - r) (-1) s := (hasDerivAt_id s).const_sub t
      convert hsub.const_mul (-δ) using 1
      ring
    convert (hinner.exp).div_const δ using 1
    field_simp [hδ]
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-δ * (t - s))) volume a t :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [sub_self, mul_zero, Real.exp_zero]
  ring

/-- For `0 < δ`, `∫ s in a..t, Real.exp (-δ * (t - s)) ≤ δ⁻¹`. -/
theorem integral_exp_neg_mul_sub_le {δ a t : ℝ} (hδ : 0 < δ) :
    ∫ s in a..t, Real.exp (-δ * (t - s)) ≤ δ⁻¹ := by
  rw [integral_exp_neg_mul_sub hδ.ne' a t, inv_eq_one_div]
  refine div_le_div_of_nonneg_right ?_ hδ.le
  linarith [(Real.exp_pos (-δ * (t - a))).le]

/-- Exact improper integral of `r ↦ Real.exp (-lam * r)` on `(t, ∞)` for `0 < lam`. -/
theorem setIntegral_Ioi_exp_neg_mul {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    ∫ r in Ioi t, Real.exp (-lam * r) = Real.exp (-lam * t) / lam := by
  have hderiv : ∀ r ∈ Ici t,
      HasDerivAt (fun s ↦ -Real.exp (-lam * s) / lam) (Real.exp (-lam * r)) r := by
    intro r _
    have hinner : HasDerivAt (fun s ↦ -lam * s) (-lam) r := by
      simpa using (hasDerivAt_id r).const_mul (-lam)
    convert (hinner.exp.neg).div_const lam using 1
    field_simp [hlam.ne']
  have htend : Tendsto (fun s ↦ -Real.exp (-lam * s) / lam) atTop (𝓝 0) := by
    have hexp : Tendsto (fun s ↦ Real.exp (-lam * s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))
    simpa [zero_div] using (hexp.neg).div_const lam
  have hint : IntegrableOn (fun r ↦ Real.exp (-lam * r)) (Ioi t) :=
    exp_neg_integrableOn_Ioi t hlam
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa [neg_div, sub_neg_eq_add, zero_add] using h

end ExponentialHelpers

/-! ### 2. Differential Grönwall Inequalities for Absolutely Continuous Functions -/

section Gronwall

private lemma absolutelyContinuousOnInterval_exp_comp {C : ℝ → ℝ} {a b : ℝ}
    (hC : AbsolutelyContinuousOnInterval C a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (C t)) a b := by
  obtain ⟨M, hM⟩ := hC.exists_bound
  have hLip : LipschitzOnWith (Real.exp M).toNNReal Real.exp (Icc (-M) M) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.dist_eq, ← Real.norm_eq_abs, Real.coe_toNNReal _ (Real.exp_pos M).le]
    have hbound : ∀ z ∈ Icc (-M) M, ‖Real.exp z‖ ≤ Real.exp M := fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]
      exact Real.exp_le_exp.mpr hz.2
    have hmvt := (convex_Icc (-M) M).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (Real.hasDerivAt_exp z).hasDerivWithinAt) hbound hy hx
    simpa [Real.dist_eq, Real.norm_eq_abs] using hmvt
  have hmaps : MapsTo C (uIcc a b) (Icc (-M) M) := fun t ht ↦ by
    have h := hM t ht
    rw [Real.norm_eq_abs, abs_le] at h
    exact h
  exact hLip.comp_absolutelyContinuousOnInterval hmaps hC

private lemma le_of_absolutelyContinuousOnInterval_ae_deriv_nonpos {h : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hh : AbsolutelyContinuousOnInterval h a b)
    (hle : ∀ᵐ t ∂volume.restrict (Ioc a b), deriv h t ≤ 0) :
    ∀ t ∈ Icc a b, h t ≤ h a := by
  intro t ht
  have hsub_uIcc : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]
    exact Icc_subset_Icc_right ht.2
  have hh_at : AbsolutelyContinuousOnInterval h a t := hh.mono hsub_uIcc
  have hftc : ∫ s in a..t, deriv h s = h t - h a := hh_at.integral_deriv_eq_sub
  have hle_at : ∀ᵐ s ∂volume.restrict (Icc a t), deriv h s ≤ (0 : ℝ) := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) hle
  have hint_le : ∫ s in a..t, deriv h s ≤ 0 := by
    have hmono := intervalIntegral.integral_mono_ae_restrict ht.1
      hh_at.intervalIntegrable_deriv intervalIntegrable_const hle_at
    simpa using hmono
  linarith [hftc, hint_le]

/-- **Time-dependent $L^1$ differential Grönwall inequality for absolutely continuous functions**:
if `g` is absolutely continuous on `[a, b]` (`a ≤ b`), `c` is interval integrable on `a..b`, and
`deriv g t ≤ -(c t) * g t + b₀` a.e. on `Ioc a b`, then for every `t ∈ Icc a b`,
`g t ≤ Real.exp (-∫ s in a..t, c s) * g a + b₀ * ∫ s in a..t, Real.exp (-∫ r in s..t, c r)`. -/
theorem le_exp_neg_integral_add_integral_of_ae_deriv_le
    {g c : ℝ → ℝ} {a b b₀ : ℝ} (hab : a ≤ b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hc : IntervalIntegrable c volume a b)
    (hle : ∀ᵐ t ∂volume.restrict (Ioc a b), deriv g t ≤ -(c t) * g t + b₀) :
    ∀ t ∈ Icc a b,
      g t ≤ Real.exp (-∫ s in a..t, c s) * g a +
        b₀ * ∫ s in a..t, Real.exp (-∫ r in s..t, c r) := by
  intro t ht
  let C : ℝ → ℝ := fun r ↦ ∫ s in a..r, c s
  let E : ℝ → ℝ := fun r ↦ Real.exp (C r)
  let h : ℝ → ℝ := fun r ↦ E r * g r - b₀ * ∫ s in a..r, E s
  have hC_ac : AbsolutelyContinuousOnInterval C a b :=
    hc.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc)
  have hE_ac : AbsolutelyContinuousOnInterval E a b :=
    absolutelyContinuousOnInterval_exp_comp hC_ac
  have hE_int : IntervalIntegrable E volume a b :=
    (hE_ac.continuousOn).intervalIntegrable
  have hI_ac : AbsolutelyContinuousOnInterval (fun r ↦ b₀ * ∫ s in a..r, E s) a b :=
    (hE_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).const_mul b₀
  have hh_ac : AbsolutelyContinuousOnInterval h a b := (hE_ac.mul hg).sub hI_ac
  have hC_deriv : ∀ᵐ r, r ∈ uIcc a b → HasDerivAt C (c r) r := by
    filter_upwards [hc.ae_hasDerivAt_integral] with r hr hmem
    exact hr hmem a left_mem_uIcc
  have hI_deriv : ∀ᵐ r, r ∈ uIcc a b → HasDerivAt (fun s ↦ ∫ u in a..s, E u) (E r) r := by
    filter_upwards [hE_int.ae_hasDerivAt_integral] with r hr hmem
    exact hr hmem a left_mem_uIcc
  have hh_deriv_le : ∀ᵐ r ∂volume.restrict (Ioc a b), deriv h r ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hg_diff : ∀ᵐ r, r ∈ uIcc a b → DifferentiableAt ℝ g r := hg.ae_differentiableAt
    rw [ae_restrict_iff' measurableSet_Ioc] at hle
    filter_upwards [hC_deriv, hI_deriv, hg_diff, hle] with r hCr hIr hgr hler hr_Ioc
    have hr_uIcc : r ∈ uIcc a b := uIoc_subset_uIcc (uIoc_of_le hab ▸ hr_Ioc)
    have hE_pos : 0 < E r := Real.exp_pos (C r)
    have hEr_deriv : HasDerivAt E (c r * E r) r := by
      convert (hCr hr_uIcc).exp using 1
      simp only [E, mul_comm]
    have hmul_deriv : HasDerivAt (fun s ↦ E s * g s) (c r * E r * g r + E r * deriv g r) r :=
      hEr_deriv.mul (hgr hr_uIcc).hasDerivAt
    have hI_deriv_mul : HasDerivAt (fun s ↦ b₀ * ∫ u in a..s, E u) (b₀ * E r) r :=
      (hIr hr_uIcc).const_mul b₀
    have hh_deriv : HasDerivAt h (c r * E r * g r + E r * deriv g r - b₀ * E r) r :=
      hmul_deriv.sub hI_deriv_mul
    rw [hh_deriv.deriv]
    have hlin : c r * E r * g r + E r * deriv g r - b₀ * E r =
        E r * (deriv g r - (-(c r) * g r + b₀)) := by ring
    rw [hlin]
    exact mul_nonpos_of_nonneg_of_nonpos hE_pos.le (sub_nonpos.mpr (hler hr_Ioc))
  have hht_le := le_of_absolutelyContinuousOnInterval_ae_deriv_nonpos hab hh_ac hh_deriv_le t ht
  have hha : h a = g a := by
    simp [h, E, C]
  rw [hha] at hht_le
  have hEt_pos : 0 < E t := Real.exp_pos (C t)
  have hmul : E t * g t ≤ g a + b₀ * ∫ s in a..t, E s := by
    dsimp only [h] at hht_le
    linarith
  have hinv_le : g t ≤ (E t)⁻¹ * (g a + b₀ * ∫ s in a..t, E s) := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀' hEt_pos).mpr hmul
  have hEt_inv : (E t)⁻¹ = Real.exp (-C t) := by simp [E, Real.exp_neg]
  have hsplit : (E t)⁻¹ * ∫ s in a..t, E s = ∫ s in a..t, Real.exp (-∫ r in s..t, c r) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_uIcc : s ∈ uIcc a b :=
      uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact ht) hs
    have ht_uIcc : t ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ht
    have hsub_int : C t - C s = ∫ r in s..t, c r :=
      intervalIntegral.integral_interval_sub_left
        (hc.mono_set (uIcc_subset_uIcc_left ht_uIcc))
        (hc.mono_set (uIcc_subset_uIcc_left hs_uIcc))
    rw [hEt_inv, ← Real.exp_add]
    congr 1
    linarith [hsub_int]
  calc
    g t ≤ (E t)⁻¹ * (g a + b₀ * ∫ s in a..t, E s) := hinv_le
    _ = Real.exp (-C t) * g a + b₀ * ((E t)⁻¹ * ∫ s in a..t, E s) := by
      rw [mul_add, hEt_inv]; ring
    _ = Real.exp (-∫ s in a..t, c s) * g a + b₀ * ∫ s in a..t, Real.exp (-∫ r in s..t, c r) := by
      rw [hsplit]

/-- **Time-dependent $L^1$ differential Grönwall inequality (`HasDerivAt` version)**:
if `g` is absolutely continuous on `[a, b]` (`a ≤ b`), `c` is interval integrable on `a..b`,
`HasDerivAt g (g' t) t` and `g' t ≤ -(c t) * g t + b₀` a.e. on `Ioc a b`, then for every
`t ∈ Icc a b`,
`g t ≤ Real.exp (-∫ s in a..t, c s) * g a + b₀ * ∫ s in a..t, Real.exp (-∫ r in s..t, c r)`. -/
theorem le_exp_neg_integral_add_integral_of_ae_hasDerivAt_le
    {g g' c : ℝ → ℝ} {a b b₀ : ℝ} (hab : a ≤ b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hc : IntervalIntegrable c volume a b)
    (hg' : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt g (g' t) t)
    (hle : ∀ᵐ t ∂volume.restrict (Ioc a b), g' t ≤ -(c t) * g t + b₀) :
    ∀ t ∈ Icc a b,
      g t ≤ Real.exp (-∫ s in a..t, c s) * g a +
        b₀ * ∫ s in a..t, Real.exp (-∫ r in s..t, c r) := by
  refine le_exp_neg_integral_add_integral_of_ae_deriv_le hab hg hc ?_
  filter_upwards [hg', hle] with t ht hlet
  rwa [ht.deriv]

private lemma exp_neg_integral_le_of_le {c : ℝ → ℝ} {a b δ s t : ℝ}
    (hab : a ≤ b) (hs : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (hc : IntervalIntegrable c volume a b)
    (hδc : ∀ᵐ r ∂volume.restrict (Ioc a b), δ ≤ c r) :
    Real.exp (-∫ r in s..t, c r) ≤ Real.exp (-δ * (t - s)) := by
  refine Real.exp_le_exp.mpr ?_
  have hsub_uIcc : uIcc s t ⊆ uIcc a b := by
    rw [uIcc_of_le hst, uIcc_of_le hab]
    exact Icc_subset_Icc hs htb
  have hle_st : ∀ᵐ r ∂volume.restrict (Icc s t), δ ≤ c r := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact ae_mono (Measure.restrict_mono (Ioc_subset_Ioc hs htb) le_rfl) hδc
  have hint_mono := intervalIntegral.integral_mono_ae_restrict hst
    intervalIntegrable_const (hc.mono_set hsub_uIcc) hle_st
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hint_mono
  linarith

private lemma integral_exp_neg_integral_le_inv {c : ℝ → ℝ} {a b δ t : ℝ}
    (hab : a ≤ b) (hδ : 0 < δ) (ht : t ∈ Icc a b)
    (hc : IntervalIntegrable c volume a b)
    (hδc : ∀ᵐ r ∂volume.restrict (Ioc a b), δ ≤ c r) :
    ∫ s in a..t, Real.exp (-∫ r in s..t, c r) ≤ δ⁻¹ := by
  have hC_ac : AbsolutelyContinuousOnInterval (fun s ↦ ∫ r in a..s, c r) a b :=
    hc.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hE_int : IntervalIntegrable (fun s ↦ Real.exp (-∫ r in s..t, c r)) volume a t := by
    have hcont : ContinuousOn (fun s ↦ Real.exp (-((∫ r in a..t, c r) - ∫ r in a..s, c r)))
        (Icc a t) := by
      refine Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.sub (hC_ac.continuousOn.mono ?_)).neg)
      rw [uIcc_of_le hab]
      exact Icc_subset_Icc_right ht.2
    have hcont' : ContinuousOn (fun s ↦ Real.exp (-∫ r in s..t, c r)) (uIcc a t) := by
      rw [uIcc_of_le ht.1]
      refine hcont.congr fun s hs ↦ ?_
      dsimp only
      have hsub : (∫ r in a..t, c r) - ∫ r in a..s, c r = ∫ r in s..t, c r :=
        intervalIntegral.integral_interval_sub_left
          (hc.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2))
          (hc.mono_set (by
            rw [uIcc_of_le hs.1, uIcc_of_le hab]
            exact Icc_subset_Icc_right (hs.2.trans ht.2)))
      rw [hsub]
    exact hcont'.intervalIntegrable
  have hint_exp :
      ∫ s in a..t, Real.exp (-∫ r in s..t, c r) ≤ ∫ s in a..t, Real.exp (-δ * (t - s)) := by
    refine intervalIntegral.integral_mono_on ht.1 hE_int
      ((Continuous.continuousOn (by fun_prop)).intervalIntegrable) fun s hs ↦ ?_
    exact exp_neg_integral_le_of_le hab hs.1 hs.2 ht.2 hc hδc
  exact hint_exp.trans (integral_exp_neg_mul_sub_le hδ)

/-- **Time-dependent $L^1$ differential Grönwall inequality with positive lower rate bound**:
if `g` is absolutely continuous on `[a, b]` (`a ≤ b`), `0 ≤ g a`, `0 ≤ b₀`, `c` is interval
integrable on `a..b` with `δ ≤ c t` (`0 < δ`) a.e. on `Ioc a b`, and
`deriv g t ≤ -(c t) * g t + b₀` a.e. on `Ioc a b`, then for all `t ∈ Icc a b`,
`g t ≤ Real.exp (-δ * (t - a)) * g a + b₀ / δ`. -/
theorem le_exp_neg_mul_add_div_of_ae_deriv_le_of_le
    {g c : ℝ → ℝ} {a b b₀ δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hga : 0 ≤ g a) (hb₀ : 0 ≤ b₀)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hc : IntervalIntegrable c volume a b)
    (hδc : ∀ᵐ t ∂volume.restrict (Ioc a b), δ ≤ c t)
    (hle : ∀ᵐ t ∂volume.restrict (Ioc a b), deriv g t ≤ -(c t) * g t + b₀) :
    ∀ t ∈ Icc a b, g t ≤ Real.exp (-δ * (t - a)) * g a + b₀ / δ := by
  intro t ht
  have hbase := le_exp_neg_integral_add_integral_of_ae_deriv_le hab hg hc hle t ht
  have hexp_init : Real.exp (-∫ s in a..t, c s) ≤ Real.exp (-δ * (t - a)) :=
    exp_neg_integral_le_of_le hab le_rfl ht.1 ht.2 hc hδc
  have hint_le : ∫ s in a..t, Real.exp (-∫ r in s..t, c r) ≤ δ⁻¹ :=
    integral_exp_neg_integral_le_inv hab hδ ht hc hδc
  calc
    g t ≤ Real.exp (-∫ s in a..t, c s) * g a + b₀ * ∫ s in a..t, Real.exp (-∫ r in s..t, c r) :=
      hbase
    _ ≤ Real.exp (-δ * (t - a)) * g a + b₀ * δ⁻¹ := by gcongr
    _ = Real.exp (-δ * (t - a)) * g a + b₀ / δ := by rw [div_eq_mul_inv]

/-- **`HasDerivAt` version of `le_exp_neg_mul_add_div_of_ae_deriv_le_of_le`**. -/
theorem le_exp_neg_mul_add_div_of_ae_hasDerivAt_le_of_le
    {g g' c : ℝ → ℝ} {a b b₀ δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hga : 0 ≤ g a) (hb₀ : 0 ≤ b₀)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hc : IntervalIntegrable c volume a b)
    (hδc : ∀ᵐ t ∂volume.restrict (Ioc a b), δ ≤ c t)
    (hg' : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt g (g' t) t)
    (hle : ∀ᵐ t ∂volume.restrict (Ioc a b), g' t ≤ -(c t) * g t + b₀) :
    ∀ t ∈ Icc a b, g t ≤ Real.exp (-δ * (t - a)) * g a + b₀ / δ := by
  refine le_exp_neg_mul_add_div_of_ae_deriv_le_of_le hab hδ hga hb₀ hg hc hδc ?_
  filter_upwards [hg', hle] with t ht hlet
  rwa [ht.deriv]

/-- Specialization of `le_exp_neg_mul_add_div_of_ae_deriv_le_of_le` when `g a ≤ M₀` (`0 ≤ M₀`). -/
theorem le_exp_neg_mul_add_const_bound_of_ae_deriv_le
    {g c : ℝ → ℝ} {a b M₀ b₀ δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hM₀ : 0 ≤ M₀) (hb₀ : 0 ≤ b₀) (hinit : g a ≤ M₀)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hc : IntervalIntegrable c volume a b)
    (hδc : ∀ᵐ t ∂volume.restrict (Ioc a b), δ ≤ c t)
    (hle : ∀ᵐ t ∂volume.restrict (Ioc a b), deriv g t ≤ -(c t) * g t + b₀) :
    ∀ t ∈ Icc a b, g t ≤ Real.exp (-δ * (t - a)) * M₀ + b₀ / δ := by
  intro t ht
  have hbase := le_exp_neg_integral_add_integral_of_ae_deriv_le hab hg hc hle t ht
  have hexp_init : Real.exp (-∫ s in a..t, c s) ≤ Real.exp (-δ * (t - a)) :=
    exp_neg_integral_le_of_le hab le_rfl ht.1 ht.2 hc hδc
  have h1 : Real.exp (-∫ s in a..t, c s) * g a ≤ Real.exp (-δ * (t - a)) * M₀ := by
    calc
      Real.exp (-∫ s in a..t, c s) * g a ≤ Real.exp (-∫ s in a..t, c s) * M₀ :=
        mul_le_mul_of_nonneg_left hinit (Real.exp_pos _).le
      _ ≤ Real.exp (-δ * (t - a)) * M₀ := mul_le_mul_of_nonneg_right hexp_init hM₀
  have hint_le : b₀ * ∫ s in a..t, Real.exp (-∫ r in s..t, c r) ≤ b₀ / δ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (integral_exp_neg_integral_le_inv hab hδ ht hc hδc) hb₀
  exact hbase.trans (add_le_add h1 hint_le)

/-- Quasi-optimal Grönwall specialization with `g a ≤ (1 + η₀) * u₀ + ε₀` and `b₀ = K * ε₀`. -/
theorem le_exp_neg_mul_add_mul_eps_of_ae_deriv_le
    {g c : ℝ → ℝ} {a b η₀ u₀ ε₀ K δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hK : 0 ≤ K) (hε₀ : 0 ≤ ε₀) (hinit_nonneg : 0 ≤ (1 + η₀) * u₀ + ε₀)
    (hinit : g a ≤ (1 + η₀) * u₀ + ε₀)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hc : IntervalIntegrable c volume a b)
    (hδc : ∀ᵐ t ∂volume.restrict (Ioc a b), δ ≤ c t)
    (hle : ∀ᵐ t ∂volume.restrict (Ioc a b), deriv g t ≤ -(c t) * g t + K * ε₀) :
    ∀ t ∈ Icc a b,
      g t ≤ (1 + η₀) * Real.exp (-δ * (t - a)) * u₀ +
        ε₀ * (Real.exp (-δ * (t - a)) + K * δ⁻¹) := by
  intro t ht
  have h := le_exp_neg_mul_add_const_bound_of_ae_deriv_le hab hδ hinit_nonneg
    (mul_nonneg hK hε₀) hinit hg hc hδc hle t ht
  calc
    g t ≤ Real.exp (-δ * (t - a)) * ((1 + η₀) * u₀ + ε₀) + K * ε₀ / δ := h
    _ = (1 + η₀) * Real.exp (-δ * (t - a)) * u₀ +
        ε₀ * (Real.exp (-δ * (t - a)) + K * δ⁻¹) := by ring

/-- Quasi-optimal Grönwall specialization with `g a ≤ (1 + η₀) * u₀ + ε₀` and `b₀ = ε₀`. -/
theorem le_exp_neg_mul_add_eps_of_ae_deriv_le
    {g c : ℝ → ℝ} {a b η₀ u₀ ε₀ δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hε₀ : 0 ≤ ε₀) (hinit_nonneg : 0 ≤ (1 + η₀) * u₀ + ε₀)
    (hinit : g a ≤ (1 + η₀) * u₀ + ε₀)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hc : IntervalIntegrable c volume a b)
    (hδc : ∀ᵐ t ∂volume.restrict (Ioc a b), δ ≤ c t)
    (hle : ∀ᵐ t ∂volume.restrict (Ioc a b), deriv g t ≤ -(c t) * g t + ε₀) :
    ∀ t ∈ Icc a b,
      g t ≤ (1 + η₀) * Real.exp (-δ * (t - a)) * u₀ +
        ε₀ * (Real.exp (-δ * (t - a)) + δ⁻¹) := by
  intro t ht
  have h := le_exp_neg_mul_add_const_bound_of_ae_deriv_le hab hδ hinit_nonneg hε₀
    hinit hg hc hδc hle t ht
  calc
    g t ≤ Real.exp (-δ * (t - a)) * ((1 + η₀) * u₀ + ε₀) + ε₀ / δ := h
    _ = (1 + η₀) * Real.exp (-δ * (t - a)) * u₀ +
        ε₀ * (Real.exp (-δ * (t - a)) + δ⁻¹) := by ring

/-- **Constant-rate differential Grönwall inequality (integral form, `deriv` version)**:
if `g` is absolutely continuous on `[a, b]` (`a ≤ b`) and `deriv g t ≤ -δ * g t + b₀` a.e. on
`Ioc a b`, then for all `t ∈ Icc a b`,
`g t ≤ Real.exp (-δ * (t - a)) * g a + b₀ * ∫ s in a..t, Real.exp (-δ * (t - s))`. -/
theorem le_exp_neg_mul_add_integral_of_ae_deriv_le
    {g : ℝ → ℝ} {a b δ b₀ : ℝ} (hab : a ≤ b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hle : ∀ᵐ t ∂volume.restrict (Ioc a b), deriv g t ≤ -δ * g t + b₀) :
    ∀ t ∈ Icc a b,
      g t ≤ Real.exp (-δ * (t - a)) * g a + b₀ * ∫ s in a..t, Real.exp (-δ * (t - s)) := by
  intro t ht
  have h := le_exp_neg_integral_add_integral_of_ae_deriv_le (c := fun _ ↦ δ) hab hg
    intervalIntegrable_const hle t ht
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h

/-- **Constant-rate differential Grönwall inequality (integral form, `HasDerivAt` version)**. -/
theorem le_exp_neg_mul_add_integral_of_ae_hasDerivAt_le
    {g g' : ℝ → ℝ} {a b δ b₀ : ℝ} (hab : a ≤ b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hg' : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt g (g' t) t)
    (hle : ∀ᵐ t ∂volume.restrict (Ioc a b), g' t ≤ -δ * g t + b₀) :
    ∀ t ∈ Icc a b,
      g t ≤ Real.exp (-δ * (t - a)) * g a + b₀ * ∫ s in a..t, Real.exp (-δ * (t - s)) := by
  refine le_exp_neg_mul_add_integral_of_ae_deriv_le hab hg ?_
  filter_upwards [hg', hle] with t ht hlet
  rwa [ht.deriv]

/-- **Constant-rate differential Grönwall inequality (`0 < δ`, `0 ≤ b₀`, `deriv` version)**:
for `0 < δ`, `0 ≤ b₀`, and `deriv g t ≤ -δ * g t + b₀` a.e. on `Ioc a b`,
`g t ≤ Real.exp (-δ * (t - a)) * g a + b₀ / δ` for all `t ∈ Icc a b`. -/
theorem le_exp_neg_mul_add_div_of_ae_deriv_le
    {g : ℝ → ℝ} {a b δ b₀ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (hb₀ : 0 ≤ b₀)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hle : ∀ᵐ t ∂volume.restrict (Ioc a b), deriv g t ≤ -δ * g t + b₀) :
    ∀ t ∈ Icc a b, g t ≤ Real.exp (-δ * (t - a)) * g a + b₀ / δ := by
  intro t ht
  have h := le_exp_neg_mul_add_integral_of_ae_deriv_le hab hg hle t ht
  have hint := integral_exp_neg_mul_sub_le (a := a) (t := t) hδ
  calc
    g t ≤ Real.exp (-δ * (t - a)) * g a + b₀ * ∫ s in a..t, Real.exp (-δ * (t - s)) := h
    _ ≤ Real.exp (-δ * (t - a)) * g a + b₀ * δ⁻¹ := by gcongr
    _ = Real.exp (-δ * (t - a)) * g a + b₀ / δ := by rw [div_eq_mul_inv]

/-- **Constant-rate differential Grönwall inequality (`0 < δ`, `0 ≤ b₀`, `HasDerivAt` version)**. -/
theorem le_exp_neg_mul_add_div_of_ae_hasDerivAt_le
    {g g' : ℝ → ℝ} {a b δ b₀ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (hb₀ : 0 ≤ b₀)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hg' : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt g (g' t) t)
    (hle : ∀ᵐ t ∂volume.restrict (Ioc a b), g' t ≤ -δ * g t + b₀) :
    ∀ t ∈ Icc a b, g t ≤ Real.exp (-δ * (t - a)) * g a + b₀ / δ := by
  refine le_exp_neg_mul_add_div_of_ae_deriv_le hab hδ hb₀ hg ?_
  filter_upwards [hg', hle] with t ht hlet
  rwa [ht.deriv]

/-- **Homogeneous constant-rate differential Grönwall inequality (`deriv` version)**:
if `deriv g t ≤ -δ * g t` a.e. on `Ioc a b`, then `g t ≤ Real.exp (-δ * (t - a)) * g a` on
`Icc a b`. -/
theorem le_exp_neg_mul_of_ae_deriv_le
    {g : ℝ → ℝ} {a b δ : ℝ} (hab : a ≤ b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hle : ∀ᵐ t ∂volume.restrict (Ioc a b), deriv g t ≤ -δ * g t) :
    ∀ t ∈ Icc a b, g t ≤ Real.exp (-δ * (t - a)) * g a := by
  intro t ht
  have h := le_exp_neg_mul_add_integral_of_ae_deriv_le (b₀ := 0) hab hg
    (by simpa only [add_zero] using hle) t ht
  simpa only [zero_mul, add_zero] using h

/-- **Homogeneous constant-rate differential Grönwall inequality (`HasDerivAt` version)**. -/
theorem le_exp_neg_mul_of_ae_hasDerivAt_le
    {g g' : ℝ → ℝ} {a b δ : ℝ} (hab : a ≤ b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hg' : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt g (g' t) t)
    (hle : ∀ᵐ t ∂volume.restrict (Ioc a b), g' t ≤ -δ * g t) :
    ∀ t ∈ Icc a b, g t ≤ Real.exp (-δ * (t - a)) * g a := by
  refine le_exp_neg_mul_of_ae_deriv_le hab hg ?_
  filter_upwards [hg', hle] with t ht hlet
  rwa [ht.deriv]

end Gronwall

end Papers.arxiv_2511_11122
