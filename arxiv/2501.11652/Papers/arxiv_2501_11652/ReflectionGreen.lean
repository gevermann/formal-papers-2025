module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alberto Cabada and Paula Cambeses-Franco, "Reflection equation with piecewise constant
   arguments", arXiv:2501.11652 (v2), https://arxiv.org/abs/2501.11652. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2501_11652.Comparison
public import Papers.arxiv_2501_11652.Defs
public import Papers.arxiv_2501_11652.SecondOrderGreen

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Existence, Uniqueness, and Properties of `\overline{G}_m`

This module formalizes Proposition 5.3 on existence and uniqueness of
solutions to the periodic reflection problem `v'(t) + m v(-t) = h(t)`, `v(T) = v(-T)`, the
constant-forcing integral identity `∫_{-T}^T \overline{G}_m(t, s) ds = 1 / m`, and Proposition
5.4 on continuity, lateral limits, diagonal jumps, derivatives, and
regularity of `\overline{G}_m`.

## Main declarations

- `Papers.arxiv_2501_11652.IsReflSolution`, `isReflSolution_def`,
  `isReflSolution_integral`, `eqOn_of_isReflSolution`, `existsUnique_isReflSolution`,
  `integral_reflGreen_eq_inv`.
- `Papers.arxiv_2501_11652.continuousOn_reflGreen_off_diag`,
  `continuousOn_reflGreen_fst_off_pt`, `continuousOn_reflGreen_snd_off_pt`,
  `tendsto_reflGreen_snd_left`, `tendsto_reflGreen_snd_right`,
  `tendsto_reflGreen_fst_right`, `tendsto_reflGreen_fst_left`,
  `reflGreenLower_sub_reflGreenUpper_diag`, `hasDerivAt_reflGreen_fst`,
  `hasDerivAt_reflGreen_snd`, `continuousOn_deriv_fst_reflGreen_off_diag`.

## Source correspondence

Formalized from `arXiv:2501.11652v2` (`Artigo-reflection-piecewise-periodico-v2.tex`),
Section 5.1 (compiled lines 1139–1167: Proposition 5.3 `\label{formamim}`, Proposition 5.4
`\label{caragbarra}`) and Remark 5.16's constant-forcing identity (lines 1547–1554).

## Formalization Notes

None in the statements of Proposition 5.3 and Proposition 5.4.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2501_11652

/-! ### Existence, uniqueness, and integral representation for the periodic reflection ODE -/

/-- A function `v` is a solution of the periodic reflection boundary value problem
`v'(t) + m * v(-t) = h(t)` a.e. on `[-T, T]`, `v(T) = v(-T)`, if `v` is absolutely continuous
on `[-T, T]`, satisfies `HasDerivAt v (h t - m * v (-t)) t` a.e. on `[-T, T]`, and satisfies
`v T = v (-T)`. -/
def IsReflSolution (T m : ℝ) (h v : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval v (-T) T ∧
    (∀ᵐ t ∂volume.restrict (Icc (-T) T), HasDerivAt v (h t - m * v (-t)) t) ∧
    v T = v (-T)

/-- Definitional unfolding of `IsReflSolution`. -/
theorem isReflSolution_def (T m : ℝ) (h v : ℝ → ℝ) :
    IsReflSolution T m h v ↔
      AbsolutelyContinuousOnInterval v (-T) T ∧
        (∀ᵐ t ∂volume.restrict (Icc (-T) T), HasDerivAt v (h t - m * v (-t)) t) ∧
        v T = v (-T) := Iff.rfl

private lemma intervalIntegrable_mul_cont {h : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hh : IntegrableOn h (Icc (-T) T)) (g : ℝ → ℝ) (hg : Continuous g) :
    IntervalIntegrable (fun s ↦ g s * h s) volume (-T) T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  refine (hh.norm.mul_const (max M 0)).mono'
    ((hg.aestronglyMeasurable.restrict).mul hh.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma intervalIntegrable_sin_branch {h : ℝ → ℝ} {T m t : ℝ} (hT : 0 < T)
    (hh : IntegrableOn h (Icc (-T) T)) :
    IntervalIntegrable (fun s ↦
      (if s < t then Real.sin (m * (T + s - t)) else -Real.sin (m * (T - s + t))) * h s)
      volume (-T) T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
  have hm : Measurable (fun s ↦ if s < t then Real.sin (m * (T + s - t))
      else -Real.sin (m * (T - s + t))) :=
    Measurable.piecewise isOpen_Iio.measurableSet (by fun_prop) (by fun_prop)
  refine (hh.norm.mul_const 1).mono' (hm.aestronglyMeasurable.mul hh.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
  rw [norm_mul, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  split_ifs <;> simp [Real.abs_sin_le_one]

private lemma integral_linear_trig {T m x y : ℝ} {f h : ℝ → ℝ} (hT : 0 < T)
    (hh : IntegrableOn h (Icc (-T) T)) (_hf : IntervalIntegrable (fun s ↦ f s * h s) volume (-T) T)
    (hx : x ∈ Icc (-T) T) (hy : y ∈ Icc (-T) T) (a b : ℝ)
    (hcongr : ∀ᵐ s, s ∈ uIoc x y →
      f s * h s = a * (Real.cos (m * s) * h s) + b * (Real.sin (m * s) * h s)) :
    (∫ s in x..y, f s * h s) =
      a * (∫ s in x..y, Real.cos (m * s) * h s) + b * (∫ s in x..y, Real.sin (m * s) * h s) := by
  have sub_i : ∀ {p : ℝ → ℝ}, IntervalIntegrable p volume (-T) T →
      IntervalIntegrable p volume x y := fun hp ↦
    hp.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (hx.1.trans hx.2)]; exact hx)
      (by rw [uIcc_of_le (hy.1.trans hy.2)]; exact hy))
  have hc := sub_i (intervalIntegrable_mul_cont hT hh (fun s ↦ Real.cos (m * s)) (by fun_prop))
  have hs := sub_i (intervalIntegrable_mul_cont hT hh (fun s ↦ Real.sin (m * s)) (by fun_prop))
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_add
    (hc.const_mul a) (hs.const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma reflGreen_integral_decomp {T m : ℝ} {h : ℝ → ℝ} (hT : 0 < T)
    (hh : IntegrableOn h (Icc (-T) T)) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    let Ic (x : ℝ) := ∫ s in (-T)..x, Real.cos (m * s) * h s
    let Is (x : ℝ) := ∫ s in (-T)..x, Real.sin (m * s) * h s
    let Cc := ∫ s in (-T)..T, Real.cos (m * s) * h s
    let Cs := ∫ s in (-T)..T, Real.sin (m * s) * h s
    (∫ s in (-T)..T, reflGreen T m t s * h s) =
      (Real.cos (m * (T + t)) * Ic (-t) - Real.sin (m * (T + t)) * Is (-t) +
        Real.cos (m * (T - t)) * (Cc - Ic (-t)) + Real.sin (m * (T - t)) * (Cs - Is (-t)) +
        Real.sin (m * (T - t)) * Ic t + Real.cos (m * (T - t)) * Is t -
        Real.sin (m * (T + t)) * (Cc - Ic t) + Real.cos (m * (T + t)) * (Cs - Is t)) /
        (2 * Real.sin (m * T)) := by
  intro Ic Is Cc Cs
  have hT_mem : (-T ∈ Icc (-T) T) ∧ (T ∈ Icc (-T) T) :=
    ⟨left_mem_Icc.mpr (by linarith), right_mem_Icc.mpr (by linarith)⟩
  have hnt : -t ∈ Icc (-T) T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcos_i := intervalIntegrable_mul_cont hT hh (fun s ↦ Real.cos (m * s)) (by fun_prop)
  have hsin_i := intervalIntegrable_mul_cont hT hh (fun s ↦ Real.sin (m * s)) (by fun_prop)
  have habs_i := intervalIntegrable_mul_cont hT hh (fun s ↦ Real.cos (m * (T - |t + s|)))
    (by fun_prop)
  let F : ℝ → ℝ := fun s ↦
    if s < t then Real.sin (m * (T + s - t)) else -Real.sin (m * (T - s + t))
  have hF_i : IntervalIntegrable (fun s ↦ F s * h s) volume (-T) T :=
    intervalIntegrable_sin_branch hT hh
  have sub_i : ∀ {p : ℝ → ℝ} {x y : ℝ}, IntervalIntegrable p volume (-T) T →
      x ∈ Icc (-T) T → y ∈ Icc (-T) T → IntervalIntegrable p volume x y := fun hp hx hy ↦
    hp.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (hx.1.trans hx.2)]; exact hx)
      (by rw [uIcc_of_le (hy.1.trans hy.2)]; exact hy))
  have hsub_c : ∀ x ∈ Icc (-T) T, (∫ s in x..T, Real.cos (m * s) * h s) = Cc - Ic x := fun x hx ↦ by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (sub_i hcos_i hT_mem.1 hx) (sub_i hcos_i hx hT_mem.2)
    dsimp only [Cc, Ic]; linarith
  have hsub_s : ∀ x ∈ Icc (-T) T, (∫ s in x..T, Real.sin (m * s) * h s) = Cs - Is x := fun x hx ↦ by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (sub_i hsin_i hT_mem.1 hx) (sub_i hsin_i hx hT_mem.2)
    dsimp only [Cs, Is]; linarith
  have hcos_split : (∫ s in (-T)..T, Real.cos (m * (T - |t + s|)) * h s) =
      (∫ s in (-T)..(-t), Real.cos (m * (T - |t + s|)) * h s) +
      (∫ s in (-t)..T, Real.cos (m * (T - |t + s|)) * h s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (sub_i habs_i hT_mem.1 hnt) (sub_i habs_i hnt hT_mem.2)).symm
  have hcos_L := integral_linear_trig (f := fun s ↦ Real.cos (m * (T - |t + s|))) hT hh habs_i
    hT_mem.1 hnt (Real.cos (m * (T + t))) (-Real.sin (m * (T + t)))
    (Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le hnt.1] at hs
      rw [abs_of_nonpos (by linarith [hs.2]),
        show m * (T - -(t + s)) = m * (T + t) + m * s by ring, Real.cos_add]; ring)
  have hcos_R := integral_linear_trig (f := fun s ↦ Real.cos (m * (T - |t + s|))) hT hh habs_i
    hnt hT_mem.2 (Real.cos (m * (T - t))) (Real.sin (m * (T - t)))
    (Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le hnt.2] at hs
      rw [abs_of_nonneg (by linarith [hs.1]),
        show m * (T - (t + s)) = m * (T - t) - m * s by ring, Real.cos_sub]; ring)
  have hsin_split : (∫ s in (-T)..T, F s * h s) =
      (∫ s in (-T)..t, F s * h s) + (∫ s in t..T, F s * h s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (sub_i hF_i hT_mem.1 ht) (sub_i hF_i ht hT_mem.2)).symm
  have hsin_L := integral_linear_trig (f := F) hT hh hF_i hT_mem.1 ht
    (Real.sin (m * (T - t))) (Real.cos (m * (T - t))) (by
      filter_upwards [show ∀ᵐ s : ℝ, s ≠ t by simp [ae_iff, measure_singleton]] with s hne hs
      rw [uIoc_of_le ht.1] at hs
      simp only [F, ite_eq_left (lt_of_le_of_ne hs.2 hne),
        show m * (T + s - t) = m * (T - t) + m * s by ring, Real.sin_add]; ring)
  have hsin_R := integral_linear_trig (f := F) hT hh hF_i ht hT_mem.2
    (-Real.sin (m * (T + t))) (Real.cos (m * (T + t)))
    (Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le ht.2] at hs
      simp only [F, ite_eq_right (not_lt.mpr hs.1.le),
        show m * (T - s + t) = m * (T + t) - m * s by ring, Real.sin_sub]; ring)
  have hsplit : (fun s ↦ reflGreen T m t s * h s) =
      fun s ↦ (Real.cos (m * (T - |t + s|)) * h s + F s * h s) / (2 * Real.sin (m * T)) := by
    ext s; rw [reflGreen_def]; split_ifs with hst <;>
      simp only [F, hst, ↓reduceIte, reflGreenLower_def, reflGreenUpper_def] <;> ring
  rw [hsplit, intervalIntegral.integral_div, intervalIntegral.integral_add habs_i hF_i,
    hcos_split, hcos_L, hcos_R, hsin_split, hsin_L, hsin_R,
    hsub_c (-t) hnt, hsub_s (-t) hnt, hsub_c t ht, hsub_s t ht]
  dsimp only [Ic, Is, Cc, Cs]; ring

private lemma ac_comp_neg {f : ℝ → ℝ} {T : ℝ} (hf : AbsolutelyContinuousOnInterval f (-T) T) :
    AbsolutelyContinuousOnInterval (fun t ↦ f (-t)) (-T) T := by
  have hmap : MapsTo (fun t : ℝ ↦ (-1 : ℝ) * t + 0) (uIcc (-T) T) (uIcc (-T) T) := by
    intro t ht
    rcases le_total (-T) T with hle | hle
    · rw [uIcc_of_le hle] at ht ⊢; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · rw [uIcc_of_ge hle] at ht ⊢; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa only [Function.comp_def, neg_one_mul, add_zero] using hf.comp_affine (-1) 0 hmap

private lemma ac_contDiff {f : ℝ → ℝ} {T : ℝ} (hf : ContDiff ℝ 1 f) :
    AbsolutelyContinuousOnInterval f (-T) T :=
  (hf.contDiffOn).absolutelyContinuousOnInterval

private lemma measurePreserving_neg_volume :
    MeasurePreserving (fun t : ℝ ↦ -t) (volume : Measure ℝ) volume :=
  Measure.measurePreserving_neg volume

/-- **Existence and integral representation** for the periodic reflection problem: for `0 < T`,
`∀ k : ℤ, m ≠ k * π / T`, and `h ∈ L¹([-T, T])`, the integral
`v(t) = ∫ s in (-T)..T, reflGreen T m t s * h s` is a solution of `v'(t) + m * v(-t) = h(t)` a.e.
with `v(T) = v(-T)`. -/
theorem isReflSolution_integral {T m : ℝ} {h : ℝ → ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hh : IntegrableOn h (Icc (-T) T)) :
    IsReflSolution T m h (fun t ↦ ∫ s in (-T)..T, reflGreen T m t s * h s) := by
  have ⟨_, hsin_ne⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have hcos_i := intervalIntegrable_mul_cont hT hh (fun s ↦ Real.cos (m * s)) (by fun_prop)
  have hsin_i := intervalIntegrable_mul_cont hT hh (fun s ↦ Real.sin (m * s)) (by fun_prop)
  let Ic : ℝ → ℝ := fun x ↦ ∫ s in (-T)..x, Real.cos (m * s) * h s
  let Is : ℝ → ℝ := fun x ↦ ∫ s in (-T)..x, Real.sin (m * s) * h s
  let Cc : ℝ := ∫ s in (-T)..T, Real.cos (m * s) * h s
  let Cs : ℝ := ∫ s in (-T)..T, Real.sin (m * s) * h s
  let W : ℝ → ℝ := fun t ↦
    (Real.cos (m * (T + t)) * Ic (-t) - Real.sin (m * (T + t)) * Is (-t) +
      Real.cos (m * (T - t)) * (Cc - Ic (-t)) + Real.sin (m * (T - t)) * (Cs - Is (-t)) +
      Real.sin (m * (T - t)) * Ic t + Real.cos (m * (T - t)) * Is t -
      Real.sin (m * (T + t)) * (Cc - Ic t) + Real.cos (m * (T + t)) * (Cs - Is t)) /
      (2 * Real.sin (m * T))
  have hv_eq : ∀ t ∈ Icc (-T) T, (∫ s in (-T)..T, reflGreen T m t s * h s) = W t :=
    fun t ht ↦ reflGreen_integral_decomp hT hh ht
  have hIc_ac : AbsolutelyContinuousOnInterval Ic (-T) T :=
    hcos_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hIs_ac : AbsolutelyContinuousOnInterval Is (-T) T :=
    hsin_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hconst_ac : ∀ c : ℝ, AbsolutelyContinuousOnInterval (fun _ ↦ c) (-T) T :=
    fun c ↦ (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  have hW_ac : AbsolutelyContinuousOnInterval W (-T) T := by
    have cP : AbsolutelyContinuousOnInterval (fun t ↦ Real.cos (m * (T + t))) (-T) T :=
      ac_contDiff (by fun_prop)
    have sP : AbsolutelyContinuousOnInterval (fun t ↦ Real.sin (m * (T + t))) (-T) T :=
      ac_contDiff (by fun_prop)
    have cM : AbsolutelyContinuousOnInterval (fun t ↦ Real.cos (m * (T - t))) (-T) T :=
      ac_contDiff (by fun_prop)
    have sM : AbsolutelyContinuousOnInterval (fun t ↦ Real.sin (m * (T - t))) (-T) T :=
      ac_contDiff (by fun_prop)
    have hnum := ((((((cP.mul (ac_comp_neg hIc_ac)).sub (sP.mul (ac_comp_neg hIs_ac))).add
      (cM.mul ((hconst_ac Cc).sub (ac_comp_neg hIc_ac)))).add
      (sM.mul ((hconst_ac Cs).sub (ac_comp_neg hIs_ac)))).add (sM.mul hIc_ac)).add
      (cM.mul hIs_ac)).sub (sP.mul ((hconst_ac Cc).sub hIc_ac)) |>.add
      (cP.mul ((hconst_ac Cs).sub hIs_ac))
    exact (hnum.mul (hconst_ac (2 * Real.sin (m * T))⁻¹)).congr fun t _ ↦ by
      simp [W, div_eq_mul_inv]
  refine ⟨hW_ac.congr fun t ht ↦ ?_, ?_, ?_⟩
  · rw [uIcc_of_le (by linarith)] at ht; exact (hv_eq t ht).symm
  · rw [ae_restrict_iff' measurableSet_Icc]
    have hne_negT : ∀ᵐ t : ℝ, t ≠ -T := by simp [ae_iff, measure_singleton]
    have hne_T : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
    have hIc_neg_d := measurePreserving_neg_volume.quasiMeasurePreserving.ae
      hcos_i.ae_hasDerivAt_integral
    have hIs_neg_d := measurePreserving_neg_volume.quasiMeasurePreserving.ae
      hsin_i.ae_hasDerivAt_integral
    filter_upwards [hcos_i.ae_hasDerivAt_integral, hsin_i.ae_hasDerivAt_integral,
      hIc_neg_d, hIs_neg_d, hne_negT, hne_T] with t hdIc hdIs hdIcN hdIsN ht1 ht2 ht
    have htu : t ∈ uIcc (-T) T := by rw [uIcc_of_le (by linarith)]; exact ht
    have hnt : -t ∈ Icc (-T) T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hntu : -t ∈ uIcc (-T) T := by rw [uIcc_of_le (by linarith)]; exact hnt
    have dIc : HasDerivAt Ic (Real.cos (m * t) * h t) t := hdIc htu (-T) left_mem_uIcc
    have dIs : HasDerivAt Is (Real.sin (m * t) * h t) t := hdIs htu (-T) left_mem_uIcc
    have dIcN : HasDerivAt (fun x ↦ Ic (-x)) (-(Real.cos (m * (-t)) * h (-t))) t :=
      ((hdIcN hntu (-T) left_mem_uIcc).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    have dIsN : HasDerivAt (fun x ↦ Is (-x)) (-(Real.sin (m * (-t)) * h (-t))) t :=
      ((hdIsN hntu (-T) left_mem_uIcc).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    have dc1 : HasDerivAt (fun x ↦ Real.cos (m * (T + x))) (-m * Real.sin (m * (T + t))) t :=
      ((Real.hasDerivAt_cos _).comp t (by
        simpa using ((hasDerivAt_id t).const_add T).const_mul m)).congr_deriv (by ring)
    have ds1 : HasDerivAt (fun x ↦ Real.sin (m * (T + x))) (m * Real.cos (m * (T + t))) t :=
      ((Real.hasDerivAt_sin _).comp t (by
        simpa using ((hasDerivAt_id t).const_add T).const_mul m)).congr_deriv (by ring)
    have dc2 : HasDerivAt (fun x ↦ Real.cos (m * (T - x))) (m * Real.sin (m * (T - t))) t :=
      ((Real.hasDerivAt_cos _).comp t (by
        simpa using ((hasDerivAt_id t).const_sub T).const_mul m)).congr_deriv (by ring)
    have ds2 : HasDerivAt (fun x ↦ Real.sin (m * (T - x))) (-m * Real.cos (m * (T - t))) t :=
      ((Real.hasDerivAt_sin _).comp t (by
        simpa using ((hasDerivAt_id t).const_sub T).const_mul m)).congr_deriv (by ring)
    have dW := ((((((((dc1.mul dIcN).sub (ds1.mul dIsN)).add
      (dc2.mul (dIcN.const_sub Cc))).add (ds2.mul (dIsN.const_sub Cs))).add
      (ds2.mul dIc)).add (dc2.mul dIs)).sub (ds1.mul (dIc.const_sub Cc))).add
      (dc1.mul (dIs.const_sub Cs))).div_const (2 * Real.sin (m * T))
    have hcongr : (fun x ↦ ∫ s in (-T)..T, reflGreen T m x s * h s) =ᶠ[𝓝 t] W := by
      filter_upwards [Ioo_mem_nhds (ht.1.lt_of_ne' ht1) (ht.2.lt_of_ne ht2)] with x hx
      exact hv_eq x (Ioo_subset_Icc_self hx)
    refine (dW.congr_of_eventuallyEq hcongr).congr_deriv ?_
    rw [hv_eq (-t) hnt]
    simp only [W, neg_neg, sub_neg_eq_add, show T + -t = T - t by ring]
    have htrig_pos : Real.sin (m * (T - t)) * Real.cos (m * t) +
        Real.cos (m * (T - t)) * Real.sin (m * t) +
        Real.sin (m * (T + t)) * Real.cos (m * t) -
        Real.cos (m * (T + t)) * Real.sin (m * t) = 2 * Real.sin (m * T) := by
      have h1 : Real.sin (m * (T - t) + m * t) = Real.sin (m * T) := by congr 1; ring
      have h2 : Real.sin (m * (T + t) - m * t) = Real.sin (m * T) := by congr 1; ring
      rw [Real.sin_add] at h1; rw [Real.sin_sub] at h2; linarith
    have htrig_neg : Real.cos (m * (T + t)) * Real.cos (m * t) +
        Real.sin (m * (T + t)) * Real.sin (m * t) -
        (Real.cos (m * (T - t)) * Real.cos (m * t) -
        Real.sin (m * (T - t)) * Real.sin (m * t)) = 0 := by
      have h1 : Real.cos (m * (T + t) - m * t) = Real.cos (m * T) := by congr 1; ring
      have h2 : Real.cos (m * (T - t) + m * t) = Real.cos (m * T) := by congr 1; ring
      rw [Real.cos_sub] at h1; rw [Real.cos_add] at h2; linarith
    field_simp [hsin_ne]; rw [Real.cos_neg, Real.sin_neg]
    linear_combination -h (-t) * htrig_neg + h t * htrig_pos
  · refine intervalIntegral.integral_congr_ae ?_
    have hne1 : ∀ᵐ s : ℝ, s ≠ -T := by simp [ae_iff, measure_singleton]
    have hne2 : ∀ᵐ s : ℝ, s ≠ T := by simp [ae_iff, measure_singleton]
    filter_upwards [hne1, hne2] with s _ h2 hs
    rw [uIoc_of_le (by linarith)] at hs
    rw [reflGreen_period_fst ⟨hs.1, hs.2.lt_of_ne h2⟩]

/-- **Uniqueness** for the periodic reflection problem: if `0 < T` and `∀ k : ℤ, m ≠ k * π / T`,
then any two solutions `v₁, v₂` agree on `[-T, T]`. -/
theorem eqOn_of_isReflSolution {T m : ℝ} {h v₁ v₂ : ℝ → ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T)
    (hv₁ : IsReflSolution T m h v₁) (hv₂ : IsReflSolution T m h v₂) :
    EqOn v₁ v₂ (Icc (-T) T) := by
  have ⟨_, hsin_ne⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  let w : ℝ → ℝ := fun t ↦ v₁ t - v₂ t
  have hw_ac : AbsolutelyContinuousOnInterval w (-T) T := hv₁.1.sub hv₂.1
  have hw_deriv : ∀ᵐ t ∂volume.restrict (Icc (-T) T), HasDerivAt w (-m * w (-t)) t := by
    filter_upwards [hv₁.2.1, hv₂.2.1] with t h1 h2
    exact (h1.sub h2).congr_deriv (by simp only [w]; ring)
  have hw_per : w T = w (-T) := by simp only [w, hv₁.2.2, hv₂.2.2]
  let A : ℝ → ℝ := fun t ↦ w t * Real.cos (m * t) + w (-t) * Real.sin (m * t)
  let B : ℝ → ℝ := fun t ↦ w t * Real.sin (m * t) - w (-t) * Real.cos (m * t)
  have hA_ac : AbsolutelyContinuousOnInterval A (-T) T :=
    (hw_ac.mul (ac_contDiff (f := fun t ↦ Real.cos (m * t)) (by fun_prop))).add
      ((ac_comp_neg hw_ac).mul (ac_contDiff (f := fun t ↦ Real.sin (m * t)) (by fun_prop)))
  have hmp_neg : MeasurePreserving (fun t : ℝ ↦ -t)
      (volume.restrict (Icc (-T) T)) (volume.restrict (Icc (-T) T)) := by
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' Icc (-T) T = Icc (-T) T := by
      ext t; simp only [mem_preimage, mem_Icc]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have h1 := measurePreserving_neg_volume.restrict_preimage (s := Icc (-T) T) measurableSet_Icc
    rw [hpre] at h1; exact h1
  have hw_neg_deriv : ∀ᵐ t ∂volume.restrict (Icc (-T) T),
      HasDerivAt (fun x ↦ w (-x)) (m * w t) t := by
    filter_upwards [hmp_neg.quasiMeasurePreserving.ae hw_deriv] with t ht
    simpa only [Function.comp_def] using
      (ht.comp t (hasDerivAt_neg t)).congr_deriv (by simp only [neg_neg]; ring)
  have hA_deriv : ∀ᵐ t, t ∈ uIcc (-T) T → HasDerivAt A 0 t := by
    rw [uIcc_of_le (by linarith), ← ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hw_deriv, hw_neg_deriv] with t hdw hdwN
    have dcos : HasDerivAt (fun x ↦ Real.cos (m * x)) (-m * Real.sin (m * t)) t :=
      ((Real.hasDerivAt_cos _).comp t (by simpa using (hasDerivAt_id t).const_mul m)).congr_deriv
        (by ring)
    have dsin : HasDerivAt (fun x ↦ Real.sin (m * x)) (m * Real.cos (m * t)) t :=
      ((Real.hasDerivAt_sin _).comp t (by simpa using (hasDerivAt_id t).const_mul m)).congr_deriv
        (by ring)
    exact ((hdw.mul dcos).add (hdwN.mul dsin)).congr_deriv (by ring)
  obtain ⟨c, hc⟩ := hA_ac.const_of_ae_hasDerivAt_zero hA_deriv
  have hw_negT : w (-T) = 0 := by
    have hsub : A T - A (-T) = 0 := by
      rw [hc T right_mem_uIcc, hc (-T) left_mem_uIcc, sub_self]
    simp only [A, neg_neg, mul_neg, Real.cos_neg, Real.sin_neg, hw_per] at hsub
    rcases mul_eq_zero.mp (by linarith : 2 * w (-T) * Real.sin (m * T) = 0) with h2w | hsin
    · rcases mul_eq_zero.mp h2w with h2 | hw0
      · norm_num at h2
      · exact hw0
    · exact absurd hsin hsin_ne
  have hc0 : c = 0 := by
    rw [← hc (-T) left_mem_uIcc]; simp only [A, neg_neg, hw_per, hw_negT, zero_mul, add_zero]
  intro t ht
  have htu : t ∈ uIcc (-T) T := by rw [uIcc_of_le (by linarith)]; exact ht
  have hntu : -t ∈ uIcc (-T) T := by
    rw [uIcc_of_le (by linarith)]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hAt : A t = 0 := by rw [hc t htu, hc0]
  have hBt : B t = 0 := by
    have h1 : B t = -A (-t) := by
      simp only [A, B, neg_neg, mul_neg, Real.cos_neg, Real.sin_neg]; ring
    rw [h1, hc (-t) hntu, hc0, neg_zero]
  have hcomb : w t * (Real.sin (m * t) ^ 2 + Real.cos (m * t) ^ 2) =
      A t * Real.cos (m * t) + B t * Real.sin (m * t) := by simp only [A, B]; ring
  rw [Real.sin_sq_add_cos_sq, mul_one, hAt, hBt] at hcomb
  exact sub_eq_zero.mp (by linarith)

/-- **Existence and uniqueness** of solutions to the periodic reflection boundary value problem
on `[-T, T]`, with unique representation `v(t) = ∫ s in (-T)..T, reflGreen T m t s * h s`. -/
theorem existsUnique_isReflSolution {T m : ℝ} {h : ℝ → ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hh : IntegrableOn h (Icc (-T) T)) :
    ∃ v : ℝ → ℝ, IsReflSolution T m h v ∧
      (∀ t ∈ Icc (-T) T, v t = ∫ s in (-T)..T, reflGreen T m t s * h s) ∧
      ∀ w : ℝ → ℝ, IsReflSolution T m h w → EqOn w v (Icc (-T) T) :=
  ⟨fun t ↦ ∫ s in (-T)..T, reflGreen T m t s * h s,
    isReflSolution_integral hT hm hh,
    fun _ _ ↦ rfl,
    fun _ hw ↦ eqOn_of_isReflSolution hT hm hw (isReflSolution_integral hT hm hh)⟩

/-- Constant-forcing integral identity: for `0 < T`, `∀ k : ℤ, m ≠ k * π / T`, and
`t ∈ [-T, T]`, `∫ s in (-T)..T, reflGreen T m t s = 1 / m`. -/
theorem integral_reflGreen_eq_inv {T m t : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (ht : t ∈ Icc (-T) T) :
    ∫ s in (-T)..T, reflGreen T m t s = 1 / m := by
  have ⟨hm_ne, _⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have h1_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc (-T) T) :=
    integrableOn_const (measure_Icc_lt_top.ne)
  have hsol_const : IsReflSolution T m (fun _ ↦ 1) (fun _ ↦ 1 / m) := by
    refine ⟨(LipschitzWith.const (1 / m)).lipschitzOnWith.absolutelyContinuousOnInterval, ?_, rfl⟩
    filter_upwards with x
    rw [show 1 - m * (1 / m) = 0 by field_simp [hm_ne]; ring]
    exact hasDerivAt_const x (1 / m)
  simpa only [mul_one] using eqOn_of_isReflSolution hT hm (isReflSolution_integral hT hm h1_int)
    hsol_const ht

/-! ### Regularity, lateral limits, jump, and differential identities -/

/-- Continuity of `(t, s) ↦ reflGreen T m t s` away from the diagonal `s = t` and
antidiagonal `s = -t`. -/
theorem continuousOn_reflGreen_off_diag (T m : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ reflGreen T m p.1 p.2)
      {p : ℝ × ℝ | p.2 ≠ p.1 ∧ p.2 ≠ -p.1} := by
  intro p hp
  rcases lt_or_gt_of_ne hp.1 with hlt | hgt
  · refine ((continuous_reflGreenLower T m).continuousAt.congr ?_).continuousWithinAt
    filter_upwards [(isOpen_lt continuous_snd continuous_fst).mem_nhds hlt] with q hq
    exact (reflGreen_of_lt hq).symm
  · refine ((continuous_reflGreenUpper T m).continuousAt.congr ?_).continuousWithinAt
    filter_upwards [(isOpen_lt continuous_fst continuous_snd).mem_nhds hgt] with q hq
    exact (reflGreen_of_le hq.le).symm

private lemma continuous_reflGreenLower_fst (T m s : ℝ) :
    Continuous (fun x ↦ reflGreenLower T m x s) := by
  simp only [reflGreenLower_def]; fun_prop

private lemma continuous_reflGreenUpper_fst (T m s : ℝ) :
    Continuous (fun x ↦ reflGreenUpper T m x s) := by
  simp only [reflGreenUpper_def]; fun_prop

private lemma continuous_reflGreenLower_snd (T m t : ℝ) :
    Continuous (fun y ↦ reflGreenLower T m t y) := by
  simp only [reflGreenLower_def]; fun_prop

private lemma continuous_reflGreenUpper_snd (T m t : ℝ) :
    Continuous (fun y ↦ reflGreenUpper T m t y) := by
  simp only [reflGreenUpper_def]; fun_prop

/-- Continuity of `t ↦ reflGreen T m t s` on `[-T, T] \ {s}`. -/
theorem continuousOn_reflGreen_fst_off_pt (T m s : ℝ) :
    ContinuousOn (fun t ↦ reflGreen T m t s) (Icc (-T) T \ {s}) := by
  intro t ht
  have hfL := continuous_reflGreenLower_fst T m s
  have hfU := continuous_reflGreenUpper_fst T m s
  rcases lt_or_gt_of_ne ht.2 with hts | hst
  · refine (hfU.continuousAt.congr ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds hts] with x hx; exact (reflGreen_of_le hx.le).symm
  · refine (hfL.continuousAt.congr ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds hst] with x hx; exact (reflGreen_of_lt hx).symm

/-- Continuity of `s ↦ reflGreen T m t s` on `[-T, T] \ {t}`. -/
theorem continuousOn_reflGreen_snd_off_pt (T m t : ℝ) :
    ContinuousOn (fun s ↦ reflGreen T m t s) (Icc (-T) T \ {t}) := by
  intro s hs
  have hfL := continuous_reflGreenLower_snd T m t
  have hfU := continuous_reflGreenUpper_snd T m t
  rcases lt_or_gt_of_ne hs.2 with hst | hts
  · refine (hfL.continuousAt.congr ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds hst] with y hy; exact (reflGreen_of_lt hy).symm
  · refine (hfU.continuousAt.congr ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds hts] with y hy; exact (reflGreen_of_le hy.le).symm

/-- Left lateral limit in `s`: `\overline{G}_m(t, t⁻) = reflGreenLower T m t t`. -/
theorem tendsto_reflGreen_snd_left (T m t : ℝ) :
    Tendsto (reflGreen T m t) (𝓝[<] t) (𝓝 (reflGreenLower T m t t)) := by
  have hcont := continuous_reflGreenLower_snd T m t
  refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s < t); exact (reflGreen_of_lt hs).symm

/-- Right lateral limit in `s`: `\overline{G}_m(t, t⁺) = reflGreenUpper T m t t`. -/
theorem tendsto_reflGreen_snd_right (T m t : ℝ) :
    Tendsto (reflGreen T m t) (𝓝[>] t) (𝓝 (reflGreenUpper T m t t)) := by
  have hcont := continuous_reflGreenUpper_snd T m t
  refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : t < s); exact (reflGreen_of_le hs.le).symm

/-- Right lateral limit in `t`: `\overline{G}_m(t⁺, t) = reflGreenLower T m t t`. -/
theorem tendsto_reflGreen_fst_right (T m t : ℝ) :
    Tendsto (fun x ↦ reflGreen T m x t) (𝓝[>] t) (𝓝 (reflGreenLower T m t t)) := by
  have hcont := continuous_reflGreenLower_fst T m t
  refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : t < x); exact (reflGreen_of_lt hx).symm

/-- Left lateral limit in `t`: `\overline{G}_m(t⁻, t) = reflGreenUpper T m t t`. -/
theorem tendsto_reflGreen_fst_left (T m t : ℝ) :
    Tendsto (fun x ↦ reflGreen T m x t) (𝓝[<] t) (𝓝 (reflGreenUpper T m t t)) := by
  have hcont := continuous_reflGreenUpper_fst T m t
  refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x < t); exact (reflGreen_of_le hx.le).symm

/-- Diagonal jump of the reflection Green's function:
`\overline{G}_m(t, t⁻) - \overline{G}_m(t, t⁺) = 1` whenever `Real.sin (m * T) ≠ 0`. -/
theorem reflGreenLower_sub_reflGreenUpper_diag {T m : ℝ} (hsin : Real.sin (m * T) ≠ 0) (t : ℝ) :
    reflGreenLower T m t t - reflGreenUpper T m t t = 1 := by
  simp only [reflGreenLower_def, reflGreenUpper_def, add_sub_cancel_right, sub_add_cancel]
  field_simp [hsin]; ring

private lemma hasDerivAt_reflGreen_fst_branch {T m t s : ℝ} (hne1 : s ≠ t) (hne2 : s ≠ -t) :
    let a : ℝ := if 0 < t + s then -1 else 1
    let p : ℝ × ℝ × ℝ := if s < t then (1, -1, 1) else (-1, 1, -1)
    HasDerivAt (fun x ↦ reflGreen T m x s)
      ((-m * a * Real.sin (m * (T + a * (t + s))) +
        p.2.2 * m * p.2.1 * Real.cos (m * (T + p.1 * s + p.2.1 * t))) /
        (2 * Real.sin (m * T))) t := by
  intro a p
  have hsum_ne : t + s ≠ 0 := fun h ↦ hne2 (by linarith)
  have h1 : HasDerivAt (fun x ↦ m * (T + a * (x + s))) (m * a) t := by
    simpa [mul_add] using (((hasDerivAt_id t).add_const s).const_mul a |>.const_add T).const_mul m
  have h2 : HasDerivAt (fun x ↦ m * (T + p.1 * s + p.2.1 * x)) (m * p.2.1) t := by
    simpa [mul_add] using (((hasDerivAt_id t).const_mul p.2.1).const_add (T + p.1 * s)).const_mul m
  have hd := (((Real.hasDerivAt_cos _).comp t h1).add
    (((Real.hasDerivAt_sin _).comp t h2).const_mul p.2.2)).div_const (2 * Real.sin (m * T))
  refine (hd.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  rcases lt_or_gt_of_ne hne1 with hst | hts <;> rcases lt_or_gt_of_ne hsum_ne with hneg | hpos
  · filter_upwards [Ioi_mem_nhds hst, Iio_mem_nhds (show t < -s by linarith)] with x hx1 hx2
    simp only [a, p, not_lt.mpr hneg.le, ↓reduceIte, hst, Pi.add_apply, Function.comp_apply,
      one_mul, neg_one_mul]
    rw [reflGreen_of_lt hx1, reflGreenLower_def, abs_of_nonpos (by linarith [hx2.out])]
    rw [show m * (T + (x + s)) = m * (T - -(x + s)) by ring,
      show m * (T + s + -x) = m * (T + s - x) by ring]
  · filter_upwards [Ioi_mem_nhds hst, Ioi_mem_nhds (show -s < t by linarith)] with x hx1 hx2
    simp only [a, p, hpos, ↓reduceIte, hst, Pi.add_apply, Function.comp_apply, one_mul, neg_one_mul]
    rw [reflGreen_of_lt hx1, reflGreenLower_def, abs_of_nonneg (by linarith [hx2.out])]
    rw [show m * (T + -(x + s)) = m * (T - (x + s)) by ring,
      show m * (T + s + -x) = m * (T + s - x) by ring]
  · filter_upwards [Iio_mem_nhds hts, Iio_mem_nhds (show t < -s by linarith)] with x hx1 hx2
    simp only [a, p, not_lt.mpr hneg.le, not_lt.mpr hts.le, ↓reduceIte, Pi.add_apply,
      Function.comp_apply, one_mul, neg_one_mul]
    rw [reflGreen_of_le hx1.le, reflGreenUpper_def, abs_of_nonpos (by linarith [hx2.out])]
    rw [show m * (T + (x + s)) = m * (T - -(x + s)) by ring,
      show m * (T + -s + x) = m * (T - s + x) by ring, sub_eq_add_neg]
  · filter_upwards [Iio_mem_nhds hts, Ioi_mem_nhds (show -s < t by linarith)] with x hx1 hx2
    simp only [a, p, hpos, not_lt.mpr hts.le, ↓reduceIte, Pi.add_apply, Function.comp_apply,
      one_mul, neg_one_mul]
    rw [reflGreen_of_le hx1.le, reflGreenUpper_def, abs_of_nonneg (by linarith [hx2.out])]
    rw [show m * (T + -(x + s)) = m * (T - (x + s)) by ring,
      show m * (T + -s + x) = m * (T - s + x) by ring, sub_eq_add_neg]

/-- Differential equation in `t` off the diagonal and antidiagonal:
`∂_t \overline{G}_m(t, s) = -m * \overline{G}_m(-t, s)` for `s ≠ t` and `s ≠ -t`. -/
theorem hasDerivAt_reflGreen_fst {T m t s : ℝ} (hne1 : s ≠ t) (hne2 : s ≠ -t) :
    HasDerivAt (fun x ↦ reflGreen T m x s) (-m * reflGreen T m (-t) s) t := by
  have hsum_ne : t + s ≠ 0 := fun h ↦ hne2 (by linarith)
  refine (hasDerivAt_reflGreen_fst_branch (T := T) (m := m) hne1 hne2).congr_deriv ?_
  rcases lt_or_gt_of_ne hne1 with hst | hts <;> rcases lt_or_gt_of_ne hsum_ne with hneg | hpos
  · simp only [not_lt.mpr hneg.le, ↓reduceIte, hst, reflGreen_of_lt (show s < -t by linarith),
      reflGreenLower_def, abs_of_nonpos (show -t + s ≤ 0 by linarith)]
    rw [show m * (T - -(-t + s)) = m * (T + 1 * s + -1 * t) by ring,
      show m * (T + s - -t) = m * (T + 1 * (t + s)) by ring]; ring
  · simp only [hpos, ↓reduceIte, hst, reflGreen_of_le (show -t ≤ s by linarith), reflGreenUpper_def,
      abs_of_nonpos (show -t + s ≤ 0 by linarith)]
    rw [show m * (T - -(-t + s)) = m * (T + 1 * s + -1 * t) by ring,
      show m * (T - s + -t) = m * (T + -1 * (t + s)) by ring]; ring
  · simp only [not_lt.mpr hneg.le, not_lt.mpr hts.le, ↓reduceIte,
      reflGreen_of_lt (show s < -t by linarith), reflGreenLower_def,
      abs_of_nonneg (show 0 ≤ -t + s by linarith)]
    rw [show m * (T - (-t + s)) = m * (T + -1 * s + 1 * t) by ring,
      show m * (T + s - -t) = m * (T + 1 * (t + s)) by ring]; ring
  · simp only [hpos, not_lt.mpr hts.le, ↓reduceIte, reflGreen_of_le (show -t ≤ s by linarith),
      reflGreenUpper_def, abs_of_nonneg (show 0 ≤ -t + s by linarith)]
    rw [show m * (T - (-t + s)) = m * (T + -1 * s + 1 * t) by ring,
      show m * (T - s + -t) = m * (T + -1 * (t + s)) by ring]; ring

/-- Continuity of `(t, s) ↦ ∂_t \overline{G}_m(t, s)` away from `s = t` and `s = -t`. -/
theorem continuousOn_deriv_fst_reflGreen_off_diag (T m : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun x ↦ reflGreen T m x p.2) p.1)
      {p : ℝ × ℝ | p.2 ≠ p.1 ∧ p.2 ≠ -p.1} := by
  refine ContinuousOn.congr ?_ fun p hp ↦ (hasDerivAt_reflGreen_fst hp.1 hp.2).deriv
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (-p.1, p.2))
      {p : ℝ × ℝ | p.2 ≠ p.1 ∧ p.2 ≠ -p.1} {p : ℝ × ℝ | p.2 ≠ p.1 ∧ p.2 ≠ -p.1} := by
    rintro ⟨t, s⟩ ⟨h1, h2⟩; exact ⟨h2, by simpa using h1⟩
  exact continuousOn_const.mul ((continuousOn_reflGreen_off_diag T m).comp
    (continuous_fst.neg.prodMk continuous_snd).continuousOn hmaps)

/-- Adjoint differential equation in `s` off the diagonal and antidiagonal:
`∂_s \overline{G}_m(t, s) = m * \overline{G}_m(t, -s)` for `s ≠ t` and `s ≠ -t`. -/
theorem hasDerivAt_reflGreen_snd {T m t s : ℝ} (hne1 : s ≠ t) (hne2 : s ≠ -t) :
    HasDerivAt (fun y ↦ reflGreen T m t y) (m * reflGreen T m t (-s)) s := by
  have hne1' : -t ≠ -s := fun h ↦ hne1 (neg_inj.mp h).symm
  have hne2' : -t ≠ -(-s) := by simpa using hne2.symm
  have hd := (hasDerivAt_reflGreen_fst (T := T) (m := m) hne1' hne2').comp s (hasDerivAt_neg s)
  have hd' : HasDerivAt ((fun x ↦ reflGreen T m x (-t)) ∘ Neg.neg)
      (m * reflGreen T m t (-s)) s := by
    refine hd.congr_deriv ?_
    rw [neg_neg, reflGreen_swap_neg (show -s ≠ t from fun h ↦ hne2 (by linarith)), neg_neg]; ring
  refine hd'.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hne1] with y hy; exact reflGreen_swap_neg hy

/-! ### Green's kernel certification for `secondOrderGreen` and `IsReflSolution` bridges -/

private lemma ae_ne_RG (c : ℝ) : ∀ᵐ x : ℝ, x ≠ c := by simp [ae_iff, measure_singleton]

private lemma secondOrderGreen_integral_decomp {T m : ℝ} {f : ℝ → ℝ} (hT : 0 < T)
    (hf : IntegrableOn f (Icc (-T) T)) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    let Ic (x : ℝ) := ∫ s in (-T)..x, Real.cos (m * s) * f s
    let Is (x : ℝ) := ∫ s in (-T)..x, Real.sin (m * s) * f s
    let Cc := ∫ s in (-T)..T, Real.cos (m * s) * f s
    let Cs := ∫ s in (-T)..T, Real.sin (m * s) * f s
    (∫ s in (-T)..T, secondOrderGreen T m t s * f s) =
      (Real.cos (m * (T - t)) * Ic t - Real.sin (m * (T - t)) * Is t +
        Real.cos (m * (T + t)) * (Cc - Ic t) + Real.sin (m * (T + t)) * (Cs - Is t)) /
        (2 * m * Real.sin (m * T)) := by
  intro Ic Is Cc Cs
  have hT_mem : (-T ∈ Icc (-T) T) ∧ (T ∈ Icc (-T) T) :=
    ⟨left_mem_Icc.mpr (by linarith), right_mem_Icc.mpr (by linarith)⟩
  have hcos_i := intervalIntegrable_mul_cont hT hf (fun s ↦ Real.cos (m * s)) (by fun_prop)
  have hsin_i := intervalIntegrable_mul_cont hT hf (fun s ↦ Real.sin (m * s)) (by fun_prop)
  let g : ℝ → ℝ := fun s ↦ Real.cos (m * (T - |t - s|))
  have hg_i : IntervalIntegrable (fun s ↦ g s * f s) volume (-T) T :=
    intervalIntegrable_mul_cont hT hf g (by dsimp only [g]; fun_prop)
  have sub_i : ∀ {p : ℝ → ℝ} {x y : ℝ}, IntervalIntegrable p volume (-T) T →
      x ∈ Icc (-T) T → y ∈ Icc (-T) T → IntervalIntegrable p volume x y := fun hp hx hy ↦
    hp.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (hx.1.trans hx.2)]; exact hx)
      (by rw [uIcc_of_le (hy.1.trans hy.2)]; exact hy))
  have hsub_c : (∫ s in t..T, Real.cos (m * s) * f s) = Cc - Ic t := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (sub_i hcos_i hT_mem.1 ht) (sub_i hcos_i ht hT_mem.2)
    dsimp only [Cc, Ic]; linarith
  have hsub_s : (∫ s in t..T, Real.sin (m * s) * f s) = Cs - Is t := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (sub_i hsin_i hT_mem.1 ht) (sub_i hsin_i ht hT_mem.2)
    dsimp only [Cs, Is]; linarith
  have hg_split : (∫ s in (-T)..T, g s * f s) =
      (∫ s in (-T)..t, g s * f s) + (∫ s in t..T, g s * f s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (sub_i hg_i hT_mem.1 ht) (sub_i hg_i ht hT_mem.2)).symm
  have hg_L := integral_linear_trig (f := g) hT hf hg_i hT_mem.1 ht
    (Real.cos (m * (T - t))) (-Real.sin (m * (T - t)))
    (Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le ht.1] at hs
      dsimp only [g]
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2),
        show m * (T - (t - s)) = m * (T - t) + m * s by ring, Real.cos_add]; ring)
  have hg_R := integral_linear_trig (f := g) hT hf hg_i ht hT_mem.2
    (Real.cos (m * (T + t))) (Real.sin (m * (T + t)))
    (Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le ht.2] at hs
      dsimp only [g]
      rw [abs_of_nonpos (sub_nonpos.mpr hs.1.le),
        show m * (T - -(t - s)) = m * (T + t) - m * s by ring, Real.cos_sub]; ring)
  have hfun : (fun s ↦ secondOrderGreen T m t s * f s) =
      fun s ↦ (g s * f s) / (2 * m * Real.sin (m * T)) := by
    ext s; simp only [secondOrderGreen_def, g]; ring
  rw [hfun, intervalIntegral.integral_div, hg_split, hg_L, hg_R, hsub_c, hsub_s]
  dsimp only [Ic, Is, Cc, Cs]; ring

private noncomputable def secondOrderGreenW (T m : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  let Ic (x : ℝ) := ∫ s in (-T)..x, Real.cos (m * s) * f s
  let Is (x : ℝ) := ∫ s in (-T)..x, Real.sin (m * s) * f s
  let Cc := ∫ s in (-T)..T, Real.cos (m * s) * f s
  let Cs := ∫ s in (-T)..T, Real.sin (m * s) * f s
  (Real.cos (m * (T - t)) * Ic t - Real.sin (m * (T - t)) * Is t +
    Real.cos (m * (T + t)) * (Cc - Ic t) + Real.sin (m * (T + t)) * (Cs - Is t)) /
    (2 * m * Real.sin (m * T))

private noncomputable def secondOrderGreenW1 (T m : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  let Ic (x : ℝ) := ∫ s in (-T)..x, Real.cos (m * s) * f s
  let Is (x : ℝ) := ∫ s in (-T)..x, Real.sin (m * s) * f s
  let Cc := ∫ s in (-T)..T, Real.cos (m * s) * f s
  let Cs := ∫ s in (-T)..T, Real.sin (m * s) * f s
  (Real.sin (m * (T - t)) * Ic t + Real.cos (m * (T - t)) * Is t -
    Real.sin (m * (T + t)) * (Cc - Ic t) + Real.cos (m * (T + t)) * (Cs - Is t)) /
    (2 * Real.sin (m * T))

private lemma secondOrderGreen_derivWithin_aux {T m : ℝ} {f : ℝ → ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hf : IntegrableOn f (Icc (-T) T)) :
    let V : ℝ → ℝ := fun t ↦ ∫ s in (-T)..T, secondOrderGreen T m t s * f s
    let W := secondOrderGreenW T m f
    let W₁ := secondOrderGreenW1 T m f
    (∀ t ∈ Icc (-T) T, V t = W t) ∧
    AbsolutelyContinuousOnInterval W₁ (-T) T ∧
    ContDiffOn ℝ 1 V (Icc (-T) T) ∧
    (∀ t ∈ Icc (-T) T, derivWithin V (Icc (-T) T) t = W₁ t) := by
  obtain ⟨hm_ne, hsin_ne⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have hab : -T < T := by linarith
  have hcos_i := intervalIntegrable_mul_cont hT hf (fun s ↦ Real.cos (m * s)) (by fun_prop)
  have hsin_i := intervalIntegrable_mul_cont hT hf (fun s ↦ Real.sin (m * s)) (by fun_prop)
  let Ic : ℝ → ℝ := fun x ↦ ∫ s in (-T)..x, Real.cos (m * s) * f s
  let Is : ℝ → ℝ := fun x ↦ ∫ s in (-T)..x, Real.sin (m * s) * f s
  let Cc : ℝ := ∫ s in (-T)..T, Real.cos (m * s) * f s
  let Cs : ℝ := ∫ s in (-T)..T, Real.sin (m * s) * f s
  let W := secondOrderGreenW T m f
  let W₁ := secondOrderGreenW1 T m f
  let V : ℝ → ℝ := fun t ↦ ∫ s in (-T)..T, secondOrderGreen T m t s * f s
  have hV_eq : ∀ t ∈ Icc (-T) T, V t = W t := fun t ht ↦
    secondOrderGreen_integral_decomp hT hf ht
  have hIc_ac : AbsolutelyContinuousOnInterval Ic (-T) T :=
    hcos_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hIs_ac : AbsolutelyContinuousOnInterval Is (-T) T :=
    hsin_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hconst_ac : ∀ c : ℝ, AbsolutelyContinuousOnInterval (fun _ ↦ c) (-T) T :=
    fun c ↦ (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  have cM_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.cos (m * (T - t))) (-T) T :=
    ac_contDiff (by fun_prop)
  have sM_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.sin (m * (T - t))) (-T) T :=
    ac_contDiff (by fun_prop)
  have cP_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.cos (m * (T + t))) (-T) T :=
    ac_contDiff (by fun_prop)
  have sP_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.sin (m * (T + t))) (-T) T :=
    ac_contDiff (by fun_prop)
  have hW_ac : AbsolutelyContinuousOnInterval W (-T) T := by
    have hnum := (((cM_ac.mul hIc_ac).sub (sM_ac.mul hIs_ac)).add
      (cP_ac.mul ((hconst_ac Cc).sub hIc_ac))).add
      (sP_ac.mul ((hconst_ac Cs).sub hIs_ac))
    exact (hnum.mul (hconst_ac (2 * m * Real.sin (m * T))⁻¹)).congr fun t _ ↦ by
      dsimp only [W, secondOrderGreenW, Ic, Is, Cc, Cs]; rw [div_eq_mul_inv]; rfl
  have hW₁_ac : AbsolutelyContinuousOnInterval W₁ (-T) T := by
    have hnum := (((sM_ac.mul hIc_ac).add (cM_ac.mul hIs_ac)).sub
      (sP_ac.mul ((hconst_ac Cc).sub hIc_ac))).add
      (cP_ac.mul ((hconst_ac Cs).sub hIs_ac))
    exact (hnum.mul (hconst_ac (2 * Real.sin (m * T))⁻¹)).congr fun t _ ↦ by
      dsimp only [W₁, secondOrderGreenW1, Ic, Is, Cc, Cs]; rw [div_eq_mul_inv]; rfl
  have hW₁_cont : ContinuousOn W₁ (Icc (-T) T) := by
    have h1 := hW₁_ac.continuousOn; rwa [uIcc_of_le hab.le] at h1
  have hW₁_int : IntegrableOn W₁ (Icc (-T) T) := hW₁_cont.integrableOn_Icc
  have hW_deriv : ∀ᵐ t ∂volume.restrict (Icc (-T) T), HasDerivAt W (W₁ t) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hcos_i.ae_hasDerivAt_integral, hsin_i.ae_hasDerivAt_integral] with
        t hdIc hdIs ht
    have htu : t ∈ uIcc (-T) T := by rw [uIcc_of_le hab.le]; exact ht
    have dIc : HasDerivAt Ic (Real.cos (m * t) * f t) t := hdIc htu (-T) left_mem_uIcc
    have dIs : HasDerivAt Is (Real.sin (m * t) * f t) t := hdIs htu (-T) left_mem_uIcc
    have dcM : HasDerivAt (fun x ↦ Real.cos (m * (T - x))) (m * Real.sin (m * (T - t))) t :=
      ((Real.hasDerivAt_cos _).comp t (by
        simpa using ((hasDerivAt_id t).const_sub T).const_mul m)).congr_deriv (by ring)
    have dsM : HasDerivAt (fun x ↦ Real.sin (m * (T - x))) (-m * Real.cos (m * (T - t))) t :=
      ((Real.hasDerivAt_sin _).comp t (by
        simpa using ((hasDerivAt_id t).const_sub T).const_mul m)).congr_deriv (by ring)
    have dcP : HasDerivAt (fun x ↦ Real.cos (m * (T + x))) (-m * Real.sin (m * (T + t))) t :=
      ((Real.hasDerivAt_cos _).comp t (by
        simpa using ((hasDerivAt_id t).const_add T).const_mul m)).congr_deriv (by ring)
    have dsP : HasDerivAt (fun x ↦ Real.sin (m * (T + x))) (m * Real.cos (m * (T + t))) t :=
      ((Real.hasDerivAt_sin _).comp t (by
        simpa using ((hasDerivAt_id t).const_add T).const_mul m)).congr_deriv (by ring)
    have dW := ((((dcM.mul dIc).sub (dsM.mul dIs)).add (dcP.mul (dIc.const_sub Cc))).add
      (dsP.mul (dIs.const_sub Cs))).div_const (2 * m * Real.sin (m * T))
    refine dW.congr_deriv ?_
    have ht1 : Real.cos (m * (T - t)) * Real.cos (m * t) -
        Real.sin (m * (T - t)) * Real.sin (m * t) = Real.cos (m * T) := by
      have h1 : Real.cos (m * (T - t) + m * t) = Real.cos (m * T) := by congr 1; ring
      rwa [Real.cos_add] at h1
    have ht2 : Real.cos (m * (T + t)) * Real.cos (m * t) +
        Real.sin (m * (T + t)) * Real.sin (m * t) = Real.cos (m * T) := by
      have h1 : Real.cos (m * (T + t) - m * t) = Real.cos (m * T) := by congr 1; ring
      rwa [Real.cos_sub] at h1
    dsimp only [W₁, secondOrderGreenW1]; field_simp [hm_ne, hsin_ne]
    linear_combination f t * (ht1 - ht2)
  have hW_int_eq : ∀ t ∈ Icc (-T) T, W t = W (-T) + ∫ s in (-T)..t, W₁ s :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab.le hW₁_int).mp ⟨hW_ac, hW_deriv⟩
  have hV_d : ∀ t ∈ Icc (-T) T, HasDerivWithinAt V (W₁ t) (Icc (-T) T) t := fun t ht ↦ by
    have h_int : IntervalIntegrable W₁ volume (-T) t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hW₁_int.mono_set (Icc_subset_Icc_right ht.2))
    have hs : StronglyMeasurableAtFilter W₁ (𝓝[Icc (-T) T] t) :=
      AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hW₁_int.1 self_mem_nhdsWithin
    have hd := @intervalIntegral.integral_hasDerivWithinAt_right ℝ _ _ _ W₁ (-T) t h_int
      (Icc (-T) T) (Icc (-T) T) (@intervalIntegral.FTCFilter.nhdsIcc t (-T) T ⟨ht⟩) hs
      (hW₁_cont t ht)
    exact (hd.const_add (W (-T))).congr
      (fun x hx ↦ (hV_eq x hx).trans (hW_int_eq x hx)) ((hV_eq t ht).trans (hW_int_eq t ht))
  have hV_derivWithin : ∀ t ∈ Icc (-T) T, derivWithin V (Icc (-T) T) t = W₁ t := fun t ht ↦
    (hV_d t ht).derivWithin (uniqueDiffOn_Icc hab t ht)
  have hV_cd : ContDiffOn ℝ 1 V (Icc (-T) T) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)]
    exact ⟨fun t ht ↦ (hV_d t ht).differentiableWithinAt,
      ContinuousOn.congr hW₁_cont fun t ht ↦ hV_derivWithin t ht⟩
  exact ⟨hV_eq, hW₁_ac, hV_cd, hV_derivWithin⟩

/-- Differentiation under the integral sign on `[-T, T]` for `secondOrderGreen T m`:
for any `f ∈ L¹([-T, T])` and `u ∈ [-T, T]`, `derivWithin (∫ G_m(·, s) f(s) ds) [-T, T] u`
equals the integral of the piecewise-smooth derivative kernel against `f`. -/
theorem derivWithin_integral_secondOrderGreen {T m : ℝ} {f : ℝ → ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hf : IntegrableOn f (Icc (-T) T))
    {u : ℝ} (hu : u ∈ Icc (-T) T) :
    derivWithin (fun τ ↦ ∫ s in (-T)..T, secondOrderGreen T m τ s * f s) (Icc (-T) T) u =
      ∫ s in (-T)..T,
        (if s < u then Real.sin (m * (T + s - u)) / (2 * Real.sin (m * T))
          else -Real.sin (m * (T - s + u)) / (2 * Real.sin (m * T))) * f s := by
  obtain ⟨_, _, _, hV_derivWithin⟩ := secondOrderGreen_derivWithin_aux hT hm hf
  rw [hV_derivWithin u hu]
  have hT_mem : (-T ∈ Icc (-T) T) ∧ (T ∈ Icc (-T) T) :=
    ⟨left_mem_Icc.mpr (by linarith), right_mem_Icc.mpr (by linarith)⟩
  have hcos_i := intervalIntegrable_mul_cont hT hf (fun s ↦ Real.cos (m * s)) (by fun_prop)
  have hsin_i := intervalIntegrable_mul_cont hT hf (fun s ↦ Real.sin (m * s)) (by fun_prop)
  let F : ℝ → ℝ := fun s ↦
    if s < u then Real.sin (m * (T + s - u)) else -Real.sin (m * (T - s + u))
  have hF_i : IntervalIntegrable (fun s ↦ F s * f s) volume (-T) T :=
    intervalIntegrable_sin_branch hT hf
  have sub_i : ∀ {p : ℝ → ℝ} {x y : ℝ}, IntervalIntegrable p volume (-T) T →
      x ∈ Icc (-T) T → y ∈ Icc (-T) T → IntervalIntegrable p volume x y := fun hp hx hy ↦
    hp.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (hx.1.trans hx.2)]; exact hx)
      (by rw [uIcc_of_le (hy.1.trans hy.2)]; exact hy))
  have hsub_c : (∫ s in u..T, Real.cos (m * s) * f s) =
      (∫ s in (-T)..T, Real.cos (m * s) * f s) - ∫ s in (-T)..u, Real.cos (m * s) * f s := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (sub_i hcos_i hT_mem.1 hu) (sub_i hcos_i hu hT_mem.2)
    linarith
  have hsub_s : (∫ s in u..T, Real.sin (m * s) * f s) =
      (∫ s in (-T)..T, Real.sin (m * s) * f s) - ∫ s in (-T)..u, Real.sin (m * s) * f s := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (sub_i hsin_i hT_mem.1 hu) (sub_i hsin_i hu hT_mem.2)
    linarith
  have hF_split : (∫ s in (-T)..T, F s * f s) =
      (∫ s in (-T)..u, F s * f s) + (∫ s in u..T, F s * f s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (sub_i hF_i hT_mem.1 hu) (sub_i hF_i hu hT_mem.2)).symm
  have hsin_L := integral_linear_trig (f := F) hT hf hF_i hT_mem.1 hu
    (Real.sin (m * (T - u))) (Real.cos (m * (T - u))) (by
      filter_upwards [ae_ne_RG u] with s hne hs
      rw [uIoc_of_le hu.1] at hs
      simp only [F, ite_eq_left (lt_of_le_of_ne hs.2 hne),
        show m * (T + s - u) = m * (T - u) + m * s by ring, Real.sin_add]; ring)
  have hsin_R := integral_linear_trig (f := F) hT hf hF_i hu hT_mem.2
    (-Real.sin (m * (T + u))) (Real.cos (m * (T + u)))
    (Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le hu.2] at hs
      simp only [F, ite_eq_right (not_lt.mpr hs.1.le),
        show m * (T - s + u) = m * (T + u) - m * s by ring, Real.sin_sub]; ring)
  have hfun : (fun s ↦ (if s < u then Real.sin (m * (T + s - u)) / (2 * Real.sin (m * T))
        else -Real.sin (m * (T - s + u)) / (2 * Real.sin (m * T))) * f s) =
      fun s ↦ (F s * f s) / (2 * Real.sin (m * T)) := by
    ext s; dsimp only [F]; split_ifs <;> ring
  rw [hfun, intervalIntegral.integral_div, hF_split, hsin_L, hsin_R, hsub_c, hsub_s]
  dsimp only [secondOrderGreenW1]; ring

/-- Green's kernel certification for `secondOrderGreen T m` on `[-T, T]` (`n = 2`,
`v'' + m^2 v = f`, periodic boundary conditions `v(-T) - v(T) = 0`, `v'(-T) - v'(T) = 0`). -/
theorem isGreenKernelFor_secondOrderGreen {T m : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) :
    IsGreenKernelFor 2 ![fun _ ↦ 0, fun _ ↦ m ^ 2]
      ![![1, 0], ![0, 1]] ![![-1, 0], ![0, -1]] (-T) T (secondOrderGreen T m) := by
  obtain ⟨hm_ne, hsin_ne⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have hab : -T < T := by linarith
  intro f hf
  have hcos_i := intervalIntegrable_mul_cont hT hf (fun s ↦ Real.cos (m * s)) (by fun_prop)
  have hsin_i := intervalIntegrable_mul_cont hT hf (fun s ↦ Real.sin (m * s)) (by fun_prop)
  let Ic : ℝ → ℝ := fun x ↦ ∫ s in (-T)..x, Real.cos (m * s) * f s
  let Is : ℝ → ℝ := fun x ↦ ∫ s in (-T)..x, Real.sin (m * s) * f s
  let Cc : ℝ := ∫ s in (-T)..T, Real.cos (m * s) * f s
  let Cs : ℝ := ∫ s in (-T)..T, Real.sin (m * s) * f s
  let W := secondOrderGreenW T m f
  let W₁ := secondOrderGreenW1 T m f
  let V : ℝ → ℝ := fun t ↦ ∫ s in (-T)..T, secondOrderGreen T m t s * f s
  let hconst_ac : ∀ c : ℝ, AbsolutelyContinuousOnInterval (fun _ ↦ c) (-T) T :=
    fun c ↦ (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  obtain ⟨hV_eq, hW₁_ac, hV_cd, hV_derivWithin⟩ := secondOrderGreen_derivWithin_aux hT hm hf
  change ∀ t ∈ Icc (-T) T, V t = W t at hV_eq
  have hV₁_eq : EqOn (iteratedDerivWithin 1 V (Icc (-T) T)) W₁ (Icc (-T) T) := fun t ht ↦ by
    rw [iteratedDerivWithin_one]; exact hV_derivWithin t ht
  have hW₁_deriv : ∀ᵐ t ∂volume.restrict (Icc (-T) T), HasDerivAt W₁ (f t - m ^ 2 * W t) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hcos_i.ae_hasDerivAt_integral, hsin_i.ae_hasDerivAt_integral] with
        t hdIc hdIs ht
    have htu : t ∈ uIcc (-T) T := by rw [uIcc_of_le hab.le]; exact ht
    have dIc : HasDerivAt Ic (Real.cos (m * t) * f t) t := hdIc htu (-T) left_mem_uIcc
    have dIs : HasDerivAt Is (Real.sin (m * t) * f t) t := hdIs htu (-T) left_mem_uIcc
    have dcM : HasDerivAt (fun x ↦ Real.cos (m * (T - x))) (m * Real.sin (m * (T - t))) t :=
      ((Real.hasDerivAt_cos _).comp t (by
        simpa using ((hasDerivAt_id t).const_sub T).const_mul m)).congr_deriv (by ring)
    have dsM : HasDerivAt (fun x ↦ Real.sin (m * (T - x))) (-m * Real.cos (m * (T - t))) t :=
      ((Real.hasDerivAt_sin _).comp t (by
        simpa using ((hasDerivAt_id t).const_sub T).const_mul m)).congr_deriv (by ring)
    have dcP : HasDerivAt (fun x ↦ Real.cos (m * (T + x))) (-m * Real.sin (m * (T + t))) t :=
      ((Real.hasDerivAt_cos _).comp t (by
        simpa using ((hasDerivAt_id t).const_add T).const_mul m)).congr_deriv (by ring)
    have dsP : HasDerivAt (fun x ↦ Real.sin (m * (T + x))) (m * Real.cos (m * (T + t))) t :=
      ((Real.hasDerivAt_sin _).comp t (by
        simpa using ((hasDerivAt_id t).const_add T).const_mul m)).congr_deriv (by ring)
    have dW₁ := ((((dsM.mul dIc).add (dcM.mul dIs)).sub (dsP.mul (dIc.const_sub Cc))).add
      (dcP.mul (dIs.const_sub Cs))).div_const (2 * Real.sin (m * T))
    refine dW₁.congr_deriv ?_
    have ht1 : Real.sin (m * (T - t)) * Real.cos (m * t) +
        Real.cos (m * (T - t)) * Real.sin (m * t) = Real.sin (m * T) := by
      have h1 : Real.sin (m * (T - t) + m * t) = Real.sin (m * T) := by congr 1; ring
      rwa [Real.sin_add] at h1
    have ht2 : Real.sin (m * (T + t)) * Real.cos (m * t) -
        Real.cos (m * (T + t)) * Real.sin (m * t) = Real.sin (m * T) := by
      have h1 : Real.sin (m * (T + t) - m * t) = Real.sin (m * T) := by congr 1; ring
      rwa [Real.sin_sub] at h1
    dsimp only [W, secondOrderGreenW]; field_simp [hm_ne, hsin_ne]
    linear_combination f t * (ht1 + ht2)
  have hV_sol : IsLinearBVPSolution 2 ![fun _ ↦ 0, fun _ ↦ m ^ 2]
      ![![1, 0], ![0, 1]] ![![-1, 0], ![0, -1]] (-T) T f 0 V := by
    refine ⟨⟨by decide, fun _ ↦ hab, hV_cd, hW₁_ac.congr fun t ht ↦ by
        rw [uIcc_of_le hab.le] at ht; exact (hV₁_eq ht).symm⟩, ?_, fun i ↦ ?_⟩
    · rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hW₁_deriv, ae_ne_RG (-T),
        ae_ne_RG T] with t htW _ _ ht
      have hd1 : HasDerivWithinAt (iteratedDerivWithin 1 V (Icc (-T) T)) (f t - m ^ 2 * V t)
          (Icc (-T) T) t := by
        have hd := ((htW ht).hasDerivWithinAt (s := Icc (-T) T)).congr hV₁_eq (hV₁_eq ht)
        rwa [← hV_eq t ht] at hd
      have h2 : iteratedDerivWithin 2 V (Icc (-T) T) t = f t - m ^ 2 * V t := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ]
        exact hd1.derivWithin (uniqueDiffOn_Icc hab t ht)
      rw [linearDiffOp_def, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add,
        Nat.sub_self, Fin.val_one, Fin.val_zero, Nat.reduceSub, iteratedDerivWithin_zero]
      rw [h2]; ring
    · have ha_mem : -T ∈ Icc (-T) T := left_mem_Icc.mpr hab.le
      have hb_mem : T ∈ Icc (-T) T := right_mem_Icc.mpr hab.le
      have hV_per : V (-T) = V T := by
        rw [hV_eq (-T) ha_mem, hV_eq T hb_mem]
        dsimp only [W, secondOrderGreenW]
        simp only [intervalIntegral.integral_same, sub_self, mul_zero, zero_mul, add_neg_cancel,
          Real.cos_zero, Real.sin_zero, one_mul, sub_zero, add_zero, zero_add]
      have hV₁_per : iteratedDerivWithin 1 V (Icc (-T) T) (-T) =
          iteratedDerivWithin 1 V (Icc (-T) T) T := by
        rw [hV₁_eq ha_mem, hV₁_eq hb_mem]
        dsimp only [W₁, secondOrderGreenW1]
        simp only [intervalIntegral.integral_same, sub_self, mul_zero, zero_mul, add_neg_cancel,
          Real.cos_zero, Real.sin_zero, one_mul, sub_zero, add_zero, zero_add]
      rw [twoPointBC_def, Fin.sum_univ_two]
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Pi.zero_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.val_zero, Fin.val_one, iteratedDerivWithin_zero, zero_mul,
          add_zero, one_mul, neg_one_mul]
        linarith [hV_per]
      · simp only [Fin.mk_one, Fin.isValue, Pi.zero_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.val_zero, Fin.val_one, iteratedDerivWithin_zero, zero_mul,
          zero_add, one_mul, neg_one_mul]
        linarith [hV₁_per]
  refine ⟨hV_sol, fun v hv t ht ↦ ?_⟩
  let u : ℝ → ℝ := fun x ↦ v x - V x
  let v₁ : ℝ → ℝ := iteratedDerivWithin 1 v (Icc (-T) T)
  let V₁ : ℝ → ℝ := iteratedDerivWithin 1 V (Icc (-T) T)
  let u₁ : ℝ → ℝ := fun x ↦ v₁ x - V₁ x
  have hv_cd : ContDiffOn ℝ 1 v (Icc (-T) T) := hv.1.2.2.1
  have hV_cd' : ContDiffOn ℝ 1 V (Icc (-T) T) := hV_sol.1.2.2.1
  have hu_cont : ContinuousOn u (uIcc (-T) T) := by
    rw [uIcc_of_le hab.le]
    exact hv_cd.continuousOn.sub hV_cd'.continuousOn
  have hu₁_cont : ContinuousOn u₁ (Icc (-T) T) := by
    have hv₁_c : ContinuousOn v₁ (Icc (-T) T) := by
      have h1 := hv.1.2.2.2.continuousOn; rwa [uIcc_of_le hab.le] at h1
    have hV₁_c : ContinuousOn V₁ (Icc (-T) T) := by
      have h1 := hV_sol.1.2.2.2.continuousOn; rwa [uIcc_of_le hab.le] at h1
    exact hv₁_c.sub hV₁_c
  have hv_d : ∀ x ∈ Icc (-T) T, HasDerivWithinAt v (v₁ x) (Icc (-T) T) x := fun x hx ↦ by
    dsimp only [v₁]; rw [iteratedDerivWithin_one]
    exact (hv_cd.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have hV_d' : ∀ x ∈ Icc (-T) T, HasDerivWithinAt V (V₁ x) (Icc (-T) T) x := fun x hx ↦ by
    dsimp only [V₁]; rw [iteratedDerivWithin_one]
    exact (hV_cd'.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have hu_deriv : ∀ x ∈ Ioo (min (-T) T) (max (-T) T) \ ∅, HasDerivAt u (u₁ x) x := fun x hx ↦ by
    rw [min_eq_left hab.le, max_eq_right hab.le] at hx
    have hnhds : Icc (-T) T ∈ 𝓝 x := Icc_mem_nhds hx.1.1 hx.1.2
    exact ((hv_d x (Ioo_subset_Icc_self hx.1)).sub
      (hV_d' x (Ioo_subset_Icc_self hx.1))).hasDerivAt hnhds
  have hu_ac : AbsolutelyContinuousOnInterval u (-T) T :=
    hu_cont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      countable_empty hu_deriv (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le |>.mpr
        hu₁_cont.integrableOn_Icc)
  have hu₁_ac : AbsolutelyContinuousOnInterval u₁ (-T) T := hv.1.2.2.2.sub hV_sol.1.2.2.2
  have hv_diff : ∀ᵐ x, x ∈ Icc (-T) T → DifferentiableAt ℝ v₁ x := by
    have h1 := hv.1.2.2.2.ae_differentiableAt
    rwa [uIcc_of_le hab.le] at h1
  have hV_diff : ∀ᵐ x, x ∈ Icc (-T) T → DifferentiableAt ℝ V₁ x := by
    have h1 := hV_sol.1.2.2.2.ae_differentiableAt
    rwa [uIcc_of_le hab.le] at h1
  have hu₁_deriv : ∀ᵐ x ∂volume.restrict (Icc (-T) T), HasDerivAt u₁ (-m ^ 2 * u x) x := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hv.2.1,
      (ae_restrict_iff' measurableSet_Icc).mp hV_sol.2.1, hv_diff, hV_diff,
      ae_ne_RG (-T), ae_ne_RG T] with x hxv hxV hdv hdV _ _ hx
    have hxv' := hxv hx; have hxV' := hxV hx
    have hd1 : HasDerivAt v₁ (deriv v₁ x) x := (hdv hx).hasDerivAt
    have hd2 : HasDerivAt V₁ (deriv V₁ x) x := (hdV hx).hasDerivAt
    have hv₂ : iteratedDerivWithin 2 v (Icc (-T) T) x = deriv v₁ x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ]
      exact hd1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)
    have hV₂ : iteratedDerivWithin 2 V (Icc (-T) T) x = deriv V₁ x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ]
      exact hd2.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)
    rw [linearDiffOp_def, Fin.sum_univ_two] at hxv' hxV'
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add,
      Nat.sub_self, Fin.val_one, Fin.val_zero, Nat.reduceSub, iteratedDerivWithin_zero]
      at hxv' hxV'
    rw [hv₂] at hxv'; rw [hV₂] at hxV'
    exact (hd1.sub hd2).congr_deriv (by dsimp only [u]; linarith)
  have hu_ae_deriv : ∀ᵐ x ∂volume.restrict (Icc (-T) T), HasDerivAt u (u₁ x) x := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_ne_RG (-T), ae_ne_RG T] with x hx1 hx2 hx
    have hmem : x ∈ Ioo (min (-T) T) (max (-T) T) \ ∅ := by
      rw [min_eq_left hab.le, max_eq_right hab.le]
      exact ⟨⟨hx.1.lt_of_ne' hx1, hx.2.lt_of_ne hx2⟩, id⟩
    exact hu_deriv x hmem
  let A : ℝ → ℝ := fun x ↦ m * u x * Real.cos (m * x) - u₁ x * Real.sin (m * x)
  let B : ℝ → ℝ := fun x ↦ m * u x * Real.sin (m * x) + u₁ x * Real.cos (m * x)
  have hA_ac : AbsolutelyContinuousOnInterval A (-T) T :=
    (((hconst_ac m).mul hu_ac).mul (ac_contDiff (f := fun x ↦ Real.cos (m * x)) (by fun_prop))).sub
      (hu₁_ac.mul (ac_contDiff (f := fun x ↦ Real.sin (m * x)) (by fun_prop)))
  have hB_ac : AbsolutelyContinuousOnInterval B (-T) T :=
    (((hconst_ac m).mul hu_ac).mul (ac_contDiff (f := fun x ↦ Real.sin (m * x)) (by fun_prop))).add
      (hu₁_ac.mul (ac_contDiff (f := fun x ↦ Real.cos (m * x)) (by fun_prop)))
  have hA_deriv : ∀ᵐ x, x ∈ uIcc (-T) T → HasDerivAt A 0 x := by
    rw [uIcc_of_le hab.le, ← ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hu_ae_deriv, hu₁_deriv] with x hdu hdu₁
    have dcos : HasDerivAt (fun y ↦ Real.cos (m * y)) (-m * Real.sin (m * x)) x :=
      ((Real.hasDerivAt_cos _).comp x (by simpa using (hasDerivAt_id x).const_mul m)).congr_deriv
        (by ring)
    have dsin : HasDerivAt (fun y ↦ Real.sin (m * y)) (m * Real.cos (m * x)) x :=
      ((Real.hasDerivAt_sin _).comp x (by simpa using (hasDerivAt_id x).const_mul m)).congr_deriv
        (by ring)
    exact (((hdu.const_mul m).mul dcos).sub (hdu₁.mul dsin)).congr_deriv (by ring)
  have hB_deriv : ∀ᵐ x, x ∈ uIcc (-T) T → HasDerivAt B 0 x := by
    rw [uIcc_of_le hab.le, ← ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hu_ae_deriv, hu₁_deriv] with x hdu hdu₁
    have dcos : HasDerivAt (fun y ↦ Real.cos (m * y)) (-m * Real.sin (m * x)) x :=
      ((Real.hasDerivAt_cos _).comp x (by simpa using (hasDerivAt_id x).const_mul m)).congr_deriv
        (by ring)
    have dsin : HasDerivAt (fun y ↦ Real.sin (m * y)) (m * Real.cos (m * x)) x :=
      ((Real.hasDerivAt_sin _).comp x (by simpa using (hasDerivAt_id x).const_mul m)).congr_deriv
        (by ring)
    exact (((hdu.const_mul m).mul dsin).add (hdu₁.mul dcos)).congr_deriv (by ring)
  obtain ⟨cA, hcA⟩ := hA_ac.const_of_ae_hasDerivAt_zero hA_deriv
  obtain ⟨cB, hcB⟩ := hB_ac.const_of_ae_hasDerivAt_zero hB_deriv
  have hu_per : u (-T) = u T := by
    have h0 := hv.2.2 0; have h0' := hV_sol.2.2 0
    rw [twoPointBC_def, Fin.sum_univ_two] at h0 h0'
    simp only [Fin.isValue, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.val_zero, Fin.val_one, iteratedDerivWithin_zero, zero_mul, add_zero, one_mul,
      neg_one_mul] at h0 h0'
    dsimp only [u]; linarith
  have hu₁_per : u₁ (-T) = u₁ T := by
    have h1 := hv.2.2 1; have h1' := hV_sol.2.2 1
    rw [twoPointBC_def, Fin.sum_univ_two] at h1 h1'
    simp only [Fin.isValue, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.val_zero, Fin.val_one, iteratedDerivWithin_zero, zero_mul, zero_add, one_mul,
      neg_one_mul] at h1 h1'
    dsimp only [u₁, v₁, V₁]; linarith
  have hu₁_T : u₁ T = 0 := by
    have hdiff : A T - A (-T) = 0 := by
      rw [hcA T right_mem_uIcc, hcA (-T) left_mem_uIcc, sub_self]
    simp only [A, mul_neg, Real.cos_neg, Real.sin_neg, hu_per, hu₁_per] at hdiff
    rcases mul_eq_zero.mp (by linarith : 2 * u₁ T * Real.sin (m * T) = 0) with h2u | hsin
    · exact (mul_eq_zero.mp h2u).resolve_left two_ne_zero
    · exact absurd hsin hsin_ne
  have hu_T : u T = 0 := by
    have hdiff : B T - B (-T) = 0 := by
      rw [hcB T right_mem_uIcc, hcB (-T) left_mem_uIcc, sub_self]
    simp only [B, mul_neg, Real.cos_neg, Real.sin_neg, hu_per, hu₁_per] at hdiff
    rcases mul_eq_zero.mp (by linarith : 2 * m * u T * Real.sin (m * T) = 0) with h2mu | hsin
    · exact (mul_eq_zero.mp h2mu).resolve_left (mul_ne_zero two_ne_zero hm_ne)
    · exact absurd hsin hsin_ne
  have hcA0 : cA = 0 := by
    rw [← hcA T right_mem_uIcc]; simp only [A, hu_T, hu₁_T, mul_zero, zero_mul, sub_self]
  have hcB0 : cB = 0 := by
    rw [← hcB T right_mem_uIcc]; simp only [B, hu_T, hu₁_T, mul_zero, zero_mul, add_zero]
  have htu : t ∈ uIcc (-T) T := by rw [uIcc_of_le hab.le]; exact ht
  have hAt : A t = 0 := (hcA t htu).trans hcA0
  have hBt : B t = 0 := (hcB t htu).trans hcB0
  have hcomb : m * u t * (Real.cos (m * t) ^ 2 + Real.sin (m * t) ^ 2) =
      A t * Real.cos (m * t) + B t * Real.sin (m * t) := by simp only [A, B]; ring
  rw [Real.cos_sq_add_sin_sq, mul_one, hAt, hBt] at hcomb
  have hmu : m * u t = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmu).resolve_left hm_ne)

/-- Equivalence between `IsReflSolution T m h v` and the general `n = 1` nonlocal BVP predicate
`IsGeneralNonlocalBVPSol` on `[-T, T]`. -/
theorem isReflSolution_iff_isGeneralNonlocalBVPSol {T m : ℝ} (hT : 0 < T) {h v : ℝ → ℝ} :
    IsReflSolution T m h v ↔
      IsGeneralNonlocalBVPSol 1 (fun _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ -1) T
        (fun _ ↦ m) 0 h v := by
  constructor
  · rintro ⟨hac, hode, hper⟩
    refine ⟨(inSobolevW1_one_iff (by linarith : -T ≤ T)).mpr hac, ?_, fun _ ↦ ?_⟩
    · rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hode] with t ht ht_mem
      rw [linearDiffOp_def, Fin.sum_univ_one]
      simp only [Fin.isValue, Fin.val_zero, Nat.sub_self, iteratedDerivWithin_one,
        iteratedDerivWithin_zero, Pi.zero_apply, zero_mul, add_zero, Fin.sum_univ_one]
      rw [(ht ht_mem).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by linarith : -T < T) t
        ht_mem)]
      ring
    · rw [twoPointBC_def, Fin.sum_univ_one]
      simp only [Fin.isValue, Fin.val_zero, iteratedDerivWithin_zero, one_mul, neg_one_mul]
      linarith
  · rintro ⟨hw1, hode, hbc⟩
    have hac := (inSobolevW1_one_iff (by linarith : -T ≤ T)).mp hw1
    refine ⟨hac, ?_, ?_⟩
    · have hdiff := hac.ae_differentiableAt; rw [uIcc_of_le (by linarith : -T ≤ T)] at hdiff
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hode, hdiff,
        ae_ne_RG (-T), ae_ne_RG T] with t ht hd ht1 ht2 ht_mem
      have hd1 := (hd (Ioo_subset_Icc_self ⟨ht_mem.1.lt_of_ne' ht1,
        ht_mem.2.lt_of_ne ht2⟩)).hasDerivAt
      have ht1' := ht ht_mem
      rw [linearDiffOp_def, Fin.sum_univ_one] at ht1'
      simp only [Fin.isValue, Fin.val_zero, Nat.sub_self, iteratedDerivWithin_one,
        iteratedDerivWithin_zero, Pi.zero_apply, zero_mul, add_zero, Fin.sum_univ_one] at ht1'
      rw [hd1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by linarith : -T < T) t ht_mem)]
        at ht1'
      exact hd1.congr_deriv (by linarith)
    · have hbc0 := hbc 0
      rw [twoPointBC_def, Fin.sum_univ_one] at hbc0
      simp only [Fin.isValue, Fin.val_zero, iteratedDerivWithin_zero, one_mul, neg_one_mul]
        at hbc0
      linarith

/-- Any `IsReflSolution T m h v` with piecewise right-continuous forcing `h ∈ Λ` belongs to
`Ω^1([-T, T])`. -/
theorem inOmega_of_isReflSolution {T m : ℝ} (hT : 0 < T) {h v : ℝ → ℝ}
    (hh : IsPiecewiseRightCont T h) (hv : IsReflSolution T m h v) : InOmega 1 T v := by
  have hv_cont : ContinuousOn v (Icc (-T) T) := by
    have h1 := hv.1.continuousOn; rwa [uIcc_of_le (by linarith : -T ≤ T)] at h1
  have hneg_cont : ContinuousOn (fun t ↦ v (-t)) (Icc (-T) T) :=
    hv_cont.comp continuous_neg.continuousOn fun _ hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hw : IsPiecewiseRightCont T (fun t ↦ h t - m * v (-t)) :=
    hh.sub ((IsPiecewiseRightCont.of_continuousOn hneg_cont).const_mul m)
  exact inOmega_one_of_absolutelyContinuous_ae_hasDerivAt hT hv.1 hw hv.2.1

/-- When forcing `h ∈ Λ` is piecewise right-continuous on `[-T, T]`, `IsReflSolution` is
equivalent to `IsReflPieceBVPSolution` with `M = 0` in `Ω^1([-T, T])`. -/
theorem isReflPieceBVPSolution_zero_iff_of_isPiecewiseRightCont {T m : ℝ} (hT : 0 < T)
    {h v : ℝ → ℝ} (hh : IsPiecewiseRightCont T h) :
    IsReflSolution T m h v ↔
      IsReflPieceBVPSolution 1 (fun _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ -1) T m 0 h 0 v := by
  constructor
  · intro hv
    refine ⟨inOmega_of_isReflSolution hT hh hv, ?_, fun _ ↦ ?_⟩
    · rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hv.2.1] with t ht ht_mem
      rw [linearDiffOp_def, Fin.sum_univ_one]
      simp only [Fin.isValue, Fin.val_zero, Nat.sub_self, iteratedDerivWithin_one,
        iteratedDerivWithin_zero, Pi.zero_apply, zero_mul, add_zero]
      rw [(ht ht_mem).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by linarith : -T < T) t
        ht_mem)]
      ring
    · rw [twoPointBC_def, Fin.sum_univ_one]
      simp only [Fin.isValue, Fin.val_zero, Pi.zero_apply, iteratedDerivWithin_zero, one_mul,
        neg_one_mul]
      linarith [hv.2.2]
  · rintro ⟨hv_om, hode, hbc⟩
    have hac := (inSobolevW1_one_iff (by linarith : -T ≤ T)).mp hv_om.1
    refine ⟨hac, ?_, ?_⟩
    · have hdiff := hac.ae_differentiableAt; rw [uIcc_of_le (by linarith : -T ≤ T)] at hdiff
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hode, hdiff,
        ae_ne_RG (-T), ae_ne_RG T] with t ht hd ht1 ht2 ht_mem
      have hd1 := (hd (Ioo_subset_Icc_self ⟨ht_mem.1.lt_of_ne' ht1,
        ht_mem.2.lt_of_ne ht2⟩)).hasDerivAt
      have ht1' := ht ht_mem
      rw [linearDiffOp_def, Fin.sum_univ_one] at ht1'
      simp only [Fin.isValue, Fin.val_zero, Nat.sub_self, iteratedDerivWithin_one,
        iteratedDerivWithin_zero, Pi.zero_apply, zero_mul, add_zero] at ht1'
      rw [hd1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by linarith : -T < T) t ht_mem)]
        at ht1'
      exact hd1.congr_deriv (by linarith)
    · have hbc0 := hbc 0
      rw [twoPointBC_def, Fin.sum_univ_one] at hbc0
      simp only [Fin.isValue, Fin.val_zero, Pi.zero_apply, iteratedDerivWithin_zero, one_mul,
        neg_one_mul] at hbc0
      linarith

end Papers.arxiv_2501_11652
