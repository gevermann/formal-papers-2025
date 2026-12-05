module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "On the Orthorecursive
   Expansion of Unity", arXiv:2505.09645, https://arxiv.org/abs/2505.09645. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09645.VolterraIdentity

import PaperLib.Analysis.MellinTransform.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Iterated Volterra Kernels, Resolvent Series, and Mellin Transform `R̃(s)`

This module formalizes Lemma 2.4 of Benoit Cloitre's *On the
Orthorecursive Expansion of Unity* (`arXiv:2505.09645`), entirely within
`namespace Papers.arxiv_2505_09645`:
1. The iterated Volterra kernels `k^{\star(n+1)}`, global factorial growth bounds, Neumann-series
   Volterra resolvent `R` with `‖R(y)‖ ≤ 2y`, and resolvent equations `R + R ⋆ k = R + k ⋆ R = k`.
2. Resolvent inversion `A = A_g - A_g ⋆ R`, almost-everywhere uniqueness of any locally bounded
   measurable Volterra resolvent `R'`, and pointwise uniqueness for continuous `R'`.
3. Half-line Mellin transforms `\widetilde{k}(s) = g^*(-s) - 1` (`Re(s) > 0`) and
   `\widetilde{R}(s) = 1 - 1 / g^*(-s)` (`Re(s) > 1`, globally meromorphic on `ℂ`).

## Main declarations

- `Papers.arxiv_2505_09645.iteratedVolterraKernel`, `norm_iteratedVolterraKernel_le`,
  `continuousOn_iteratedVolterraKernel`, `volterraResolvent`,
  `norm_volterraResolvent_le_two_mul`, `volterraResolvent_add_multConv_right`,
  `volterraResolvent_add_multConv_left`, `partialSumStep_eq_weightedSumStep_sub_multConv`,
  `volterraResolvent_ae_eq`, `volterraResolvent_unique`, `halfLineMellin_volterraKernel_eq`,
  `halfLineMellin_volterraResolvent_eq`, `meromorphicOn_one_sub_inv_orthorecursiveMellin_neg`:
  Volterra resolvent.

## Source correspondence

- Section 2.3:
  `iteratedVolterraKernel`, `norm_iteratedVolterraKernel_le`,
  `continuousOn_iteratedVolterraKernel`, `volterraResolvent`, `continuousOn_volterraResolvent`,
  `measurable_volterraResolvent`, `norm_volterraResolvent_le_two_mul`,
  `volterraResolvent_add_multConv_right`, `volterraResolvent_add_multConv_left`,
  `partialSumStep_eq_weightedSumStep_sub_multConv`, `volterraResolvent_ae_eq`,
  `volterraResolvent_unique`, `halfLineMellin_volterraKernel_eq`,
  `halfLineMellin_volterraResolvent_eq`, `meromorphicOn_one_sub_inv_orthorecursiveMellin_neg`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2505_09645

/-! ### 3. Iterated kernels and Volterra resolvent -/

private theorem add_ofReal_ne_zero_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a : ℂ) + (b : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre
  linarith

private theorem integrableOn_Ioo_rpow_of_pos {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t : ℝ ↦ t ^ (α - 1)) (Set.Ioo (0 : ℝ) 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)) |>.mono_set Set.Ioo_subset_Ioc_self

private theorem integral_Ioo_cpow_sub_one {w : ℂ} (hw : 0 < w.re) :
    ∫ t in Set.Ioo (0 : ℝ) 1, (t : ℂ) ^ (w - 1) = 1 / w := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  simpa [sub_add_cancel, hw0] using
    integral_cpow (a := (0 : ℝ)) (b := (1 : ℝ)) (r := w - 1) (Or.inl (by simpa using hw))

private theorem multConv_eq_exp_integral (F H : ℝ → ℂ) {v : ℝ} (hv : 0 ≤ v) :
    multConv F H (Real.exp v) = ∫ u in (0 : ℝ)..v, F (Real.exp (v - u)) * H (Real.exp u) := by
  rw [multConv_of_one_le (Real.one_le_exp hv), intervalIntegral.integral_of_le (Real.one_le_exp hv),
    ← integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hv,
    ← integral_Icc_eq_integral_Ioc]
  have himg : Real.exp '' Set.Icc 0 v = Set.Icc 1 (Real.exp v) :=
    Set.Subset.antisymm (fun _ ⟨_, hu, he⟩ ↦ he ▸ ⟨Real.one_le_exp hu.1, Real.exp_le_exp.mpr hu.2⟩)
      (fun y hy ↦ ⟨Real.log y, ⟨Real.log_nonneg hy.1,
        (Real.log_le_iff_le_exp (by linarith [hy.1])).mpr hy.2⟩, Real.exp_log (by linarith [hy.1])⟩)
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
  refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
  rw [abs_of_pos (Real.exp_pos u), Complex.real_smul, Real.exp_sub]
  have hexp_ne : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero u)
  push_cast; field_simp [hexp_ne]

private theorem continuousOn_multConv_of_measurable {F H : ℝ → ℂ}
    (hF : ContinuousOn F (Set.Ici 1)) (hH_meas : Measurable H)
    (hH_bdd : ∀ X : ℝ, ∃ M : ℝ, ∀ y ∈ Set.Icc 1 X, ‖H y‖ ≤ M) :
    ContinuousOn (multConv F H) (Set.Ici 1) := by
  let f : ℝ → ℂ := fun u ↦ F (Real.exp u)
  let h : ℝ → ℂ := fun u ↦ H (Real.exp u)
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    hF.comp Real.continuous_exp.continuousOn fun _ hu ↦ Real.one_le_exp hu
  have hh_meas : Measurable h := hH_meas.comp Real.measurable_exp
  have hexp_cont : ContinuousOn (fun v : ℝ ↦ multConv F H (Real.exp v)) (Set.Ici 0) := by
    intro v₀ hv₀
    have hv₀' : 0 ≤ v₀ := Set.mem_Ici.mp hv₀
    let V : ℝ := v₀ + 1
    have hV_ge : v₀ ≤ V := le_add_of_nonneg_right zero_le_one
    refine ContinuousWithinAt.mono_of_mem_nhdsWithin (t := Set.Icc 0 V) ?_ (by
      rw [mem_nhdsWithin]
      exact ⟨Set.Iio V, isOpen_Iio, Set.mem_Iio.mpr (by dsimp [V]; linarith),
        fun _ hu ↦ ⟨Set.mem_Ici.mp hu.2, (Set.mem_Iio.mp hu.1).le⟩⟩)
    have hf_Icc : ContinuousOn f (Set.Icc 0 V) := hf_cont.mono Set.Icc_subset_Ici_self
    obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_Icc
    obtain ⟨Mh, hMh₀⟩ := hH_bdd (Real.exp V)
    have hMh (u : ℝ) (hu : u ∈ Set.Icc 0 V) : ‖h u‖ ≤ Mh :=
      hMh₀ (Real.exp u) ⟨Real.one_le_exp hu.1, Real.exp_le_exp.mpr hu.2⟩
    have hunif := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hf_Icc)
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    let ε₁ : ℝ := ε / (2 * (V + 1) * (|Mh| + 1))
    let ε₂ : ℝ := ε / (2 * (|Mf| + 1) * (|Mh| + 1))
    have hε₁ : 0 < ε₁ := by dsimp [ε₁]; positivity
    have hε₂ : 0 < ε₂ := by dsimp [ε₂]; positivity
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hunif ε₁ hε₁
    refine ⟨min δ₁ ε₂, lt_min hδ₁_pos hε₂, fun v hv hdist ↦ ?_⟩
    have hv' := Set.mem_Icc.mp hv
    rw [dist_eq_norm, multConv_eq_exp_integral F H hv'.1, multConv_eq_exp_integral F H hv₀']
    have h1_lt : ε₁ * (|Mh| + 1) * v₀ < ε / 2 := by
      dsimp only [ε₁]
      have hV1 : V + 1 ≠ 0 := by dsimp [V]; linarith
      have hM1 : |Mh| + 1 ≠ 0 := by positivity
      calc ε / (2 * (V + 1) * (|Mh| + 1)) * (|Mh| + 1) * v₀
          < ε / (2 * (V + 1) * (|Mh| + 1)) * (|Mh| + 1) * (V + 1) := by gcongr; dsimp [V]; linarith
        _ = ε / 2 := by field_simp [hV1, hM1]
    have h2_lt : (|Mf| + 1) * (|Mh| + 1) * |v - v₀| < ε / 2 := by
      have hlt_d : |v - v₀| < ε₂ := lt_of_lt_of_le (dist_eq_norm v v₀ ▸ hdist) (min_le_right _ _)
      dsimp only [ε₂] at hlt_d
      have hpos : 0 < 2 * (|Mf| + 1) * (|Mh| + 1) := by positivity
      calc (|Mf| + 1) * (|Mh| + 1) * |v - v₀|
          < (|Mf| + 1) * (|Mh| + 1) * (ε / (2 * (|Mf| + 1) * (|Mh| + 1))) := by gcongr
        _ = ε / 2 := by field_simp [hpos.ne']
    have hint_diff {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbv : b ≤ v) (hbv₀ : b ≤ v₀) :
        ‖∫ u in a..b, (f (v - u) - f (v₀ - u)) * h u‖ ≤ ε₁ * (|Mh| + 1) * v₀ := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := ε₁ * (|Mh| + 1)) ?_).trans ?_
      · intro u hu; rw [Set.uIoc_of_le hab] at hu
        have hu' := Set.mem_Ioc.mp hu
        have hdiff_lt := hδ₁ (v - u)
          ⟨by linarith [hu'.2, hbv], by linarith [hu'.1, ha, hv'.2]⟩
          (v₀ - u) ⟨by linarith [hu'.2, hbv₀], by linarith [hu'.1, ha, hV_ge]⟩
          (by rw [dist_eq_norm, show v - u - (v₀ - u) = v - v₀ by ring]
              exact lt_of_lt_of_le (dist_eq_norm v v₀ ▸ hdist) (min_le_left _ _))
        rw [norm_mul, ← dist_eq_norm]
        exact mul_le_mul hdiff_lt.le
          ((hMh u ⟨by linarith [hu'.1, ha], by linarith [hu'.2, hbv₀, hV_ge]⟩).trans
            ((le_abs_self _).trans (by linarith))) (norm_nonneg _) hε₁.le
      · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
        exact mul_le_mul_of_nonneg_left (by linarith [hbv₀, ha]) (by positivity)
    have hint_tail {w a b : ℝ} (hw : w ≤ V) (ha : 0 ≤ a) (hab : a ≤ b) (hbw : b ≤ w) :
        ‖∫ u in a..b, f (w - u) * h u‖ ≤ (|Mf| + 1) * (|Mh| + 1) * |b - a| := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := (|Mf| + 1) * (|Mh| + 1)) ?_).trans_eq (by ring)
      intro u hu; rw [Set.uIoc_of_le hab] at hu
      have hu' := Set.mem_Ioc.mp hu
      rw [norm_mul]
      exact mul_le_mul
        ((hMf (w - u) ⟨by linarith [hu'.2, hbw], by linarith [hu'.1, ha, hw]⟩).trans
          ((le_abs_self _).trans (by linarith)))
        ((hMh u ⟨by linarith [hu'.1, ha], by linarith [hu'.2, hbw, hw]⟩).trans
          ((le_abs_self _).trans (by linarith))) (norm_nonneg _) (by positivity)
    have hint_seg {w a b : ℝ} (hw : w ≤ V) (ha : 0 ≤ a) (hab : a ≤ b) (hbw : b ≤ w) :
        IntervalIntegrable (fun u : ℝ ↦ f (w - u) * h u) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      have hfin : volume (Set.Ioc a b) < ⊤ := measure_Ioc_lt_top
      have hf_meas :
          AEStronglyMeasurable (fun u : ℝ ↦ f (w - u)) (volume.restrict (Set.Ioc a b)) :=
        ((hf_Icc.comp (continuousOn_const.sub continuousOn_id) fun _ hu ↦ by
            simp only [Pi.sub_apply, id_eq]
            exact ⟨by linarith [(Set.mem_Icc.mp hu).2, hbw],
              by linarith [(Set.mem_Icc.mp hu).1, ha, hw]⟩).mono
          Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      refine (MeasureTheory.integrableOn_const (C := (|Mf| + 1) * (|Mh| + 1)) hfin.ne).mono'
        (hf_meas.mul hh_meas.aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
      have hu' := Set.mem_Ioc.mp hu
      rw [norm_mul]
      exact mul_le_mul
        ((hMf (w - u) ⟨by linarith [hu'.2, hbw], by linarith [hu'.1, ha, hw]⟩).trans
          ((le_abs_self _).trans (by linarith)))
        ((hMh u ⟨by linarith [hu'.1, ha], by linarith [hu'.2, hbw, hw]⟩).trans
          ((le_abs_self _).trans (by linarith))) (norm_nonneg _) (by positivity)
    rcases le_total v₀ v with hv₀v | hvv₀
    · have hsplit :
          (∫ u in (0 : ℝ)..v, f (v - u) * h u) - (∫ u in (0 : ℝ)..v₀, f (v₀ - u) * h u) =
            (∫ u in (0 : ℝ)..v₀, (f (v - u) - f (v₀ - u)) * h u) +
              ∫ u in v₀..v, f (v - u) * h u := by
        calc (∫ u in (0 : ℝ)..v, f (v - u) * h u) - (∫ u in (0 : ℝ)..v₀, f (v₀ - u) * h u)
            = ((∫ u in (0 : ℝ)..v₀, f (v - u) * h u) + ∫ u in v₀..v, f (v - u) * h u) -
                (∫ u in (0 : ℝ)..v₀, f (v₀ - u) * h u) := by
              rw [intervalIntegral.integral_add_adjacent_intervals
                (hint_seg hv'.2 le_rfl hv₀' hv₀v) (hint_seg hv'.2 hv₀' hv₀v le_rfl)]
          _ = ((∫ u in (0 : ℝ)..v₀, f (v - u) * h u) -
                (∫ u in (0 : ℝ)..v₀, f (v₀ - u) * h u)) + ∫ u in v₀..v, f (v - u) * h u := by ring
          _ = (∫ u in (0 : ℝ)..v₀, (f (v - u) - f (v₀ - u)) * h u) +
                ∫ u in v₀..v, f (v - u) * h u := by
              rw [← intervalIntegral.integral_sub
                (hint_seg hv'.2 le_rfl hv₀' hv₀v) (hint_seg hV_ge le_rfl hv₀' le_rfl)]
              congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hsplit]
      have hb1 := hint_diff le_rfl hv₀' hv₀v le_rfl
      have hb2 := hint_tail hv'.2 hv₀' hv₀v le_rfl
      exact (norm_add_le _ _).trans_lt (by linarith)
    · have hsplit :
          (∫ u in (0 : ℝ)..v, f (v - u) * h u) - (∫ u in (0 : ℝ)..v₀, f (v₀ - u) * h u) =
            (∫ u in (0 : ℝ)..v, (f (v - u) - f (v₀ - u)) * h u) -
              ∫ u in v..v₀, f (v₀ - u) * h u := by
        calc (∫ u in (0 : ℝ)..v, f (v - u) * h u) - (∫ u in (0 : ℝ)..v₀, f (v₀ - u) * h u)
            = (∫ u in (0 : ℝ)..v, f (v - u) * h u) -
                ((∫ u in (0 : ℝ)..v, f (v₀ - u) * h u) + ∫ u in v..v₀, f (v₀ - u) * h u) := by
              rw [intervalIntegral.integral_add_adjacent_intervals
                (hint_seg hV_ge le_rfl hv'.1 hvv₀) (hint_seg hV_ge hv'.1 hvv₀ le_rfl)]
          _ = ((∫ u in (0 : ℝ)..v, f (v - u) * h u) -
                (∫ u in (0 : ℝ)..v, f (v₀ - u) * h u)) - ∫ u in v..v₀, f (v₀ - u) * h u := by ring
          _ = (∫ u in (0 : ℝ)..v, (f (v - u) - f (v₀ - u)) * h u) -
                ∫ u in v..v₀, f (v₀ - u) * h u := by
              rw [← intervalIntegral.integral_sub
                (hint_seg hv'.2 le_rfl hv'.1 le_rfl) (hint_seg hV_ge le_rfl hv'.1 hvv₀)]
              congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [abs_sub_comm] at h2_lt
      rw [hsplit]
      have hb1 := hint_diff le_rfl hv'.1 le_rfl hvv₀
      have hb2 := hint_tail hV_ge hv'.1 hvv₀ le_rfl
      exact (norm_sub_le _ _).trans_lt (by linarith)
  refine (hexp_cont.comp (Real.continuousOn_log.mono fun _ hx ↦
    ne_of_gt (by linarith [Set.mem_Ici.mp hx]))
    (fun _ hx ↦ Real.log_nonneg (Set.mem_Ici.mp hx))).congr fun x hx ↦ ?_
  dsimp only [Function.comp_apply]; rw [Real.exp_log (by linarith [Set.mem_Ici.mp hx])]

private theorem continuousOn_multConv {F H : ℝ → ℂ}
    (hF : ContinuousOn F (Set.Ici 1)) (hH : ContinuousOn H (Set.Ici 1)) :
    ContinuousOn (multConv F H) (Set.Ici 1) := by
  let H' : ℝ → ℂ := fun y ↦ if y < 1 then 0 else H y
  have heq : multConv F H = multConv F H' := by
    ext x; by_cases hx : x < 1
    · simp [multConv_of_lt_one _ _ hx]
    · push Not at hx
      rw [multConv_of_one_le hx, multConv_of_one_le hx]
      exact intervalIntegral.integral_congr fun y hy ↦ by
        rw [Set.uIcc_of_le hx] at hy
        simp [H', not_lt.mpr hy.1]
  rw [heq]
  have hH'_cont : ContinuousOn H' (Set.Ici 1) :=
    hH.congr fun y hy ↦ by simp [H', not_lt.mpr (Set.mem_Ici.mp hy)]
  have hH'_max : Continuous (fun y : ℝ ↦ H' (max 1 y)) :=
    hH'_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left 1 _
  have hH'_meas : Measurable H' := by
    have : H' = fun y : ℝ ↦ if y < 1 then 0 else H' (max 1 y) := by
      ext y; split_ifs with hy
      · simp [H', hy]
      · rw [max_eq_right (not_lt.mp hy)]
    rw [this]; exact Measurable.ite measurableSet_Iio measurable_const hH'_max.measurable
  refine continuousOn_multConv_of_measurable hF hH'_meas fun X ↦ ?_
  by_cases hX : 1 ≤ X
  · exact isCompact_Icc.exists_bound_of_continuousOn (hH'_cont.mono Set.Icc_subset_Ici_self)
  · exact ⟨0, fun _ hy ↦ absurd (hy.1.trans hy.2) hX⟩

private theorem measurable_of_zero_of_lt_one_of_continuousOn {F : ℝ → ℂ}
    (hlt : ∀ y < 1, F y = 0) (hcont : ContinuousOn F (Set.Ici 1)) : Measurable F := by
  have hmax : Continuous (fun y : ℝ ↦ F (max 1 y)) :=
    hcont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left 1 _
  have heq : F = fun y : ℝ ↦ if y < 1 then 0 else F (max 1 y) := by
    ext y; split_ifs with hy
    · exact hlt y hy
    · rw [max_eq_right (not_lt.mp hy)]
  rw [heq]; exact Measurable.ite measurableSet_Iio measurable_const hmax.measurable

private theorem multConv_comm (F H : ℝ → ℂ) (x : ℝ) : multConv F H x = multConv H F x := by
  by_cases hx : x < 1
  · rw [multConv_of_lt_one _ _ hx, multConv_of_lt_one _ _ hx]
  · push Not at hx
    have hv : 0 ≤ Real.log x := Real.log_nonneg hx
    rw [← Real.exp_log (by linarith : 0 < x), multConv_eq_exp_integral F H hv,
      multConv_eq_exp_integral H F hv]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ F (Real.exp u) * H (Real.exp (Real.log x - u)))
      (d := Real.log x) (a := 0) (b := Real.log x)
    simp only [sub_self, sub_zero, sub_sub_cancel] at hsub
    rw [hsub]; exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _

private theorem multConv_add_left {F₁ F₂ H : ℝ → ℂ}
    (hF₁ : ∀ x : ℝ, 1 ≤ x → IntervalIntegrable (fun y : ℝ ↦ F₁ (x / y) * H y / (y : ℂ)) volume 1 x)
    (hF₂ : ∀ x : ℝ, 1 ≤ x → IntervalIntegrable (fun y : ℝ ↦ F₂ (x / y) * H y / (y : ℂ)) volume 1 x)
    (x : ℝ) : multConv (F₁ + F₂) H x = multConv F₁ H x + multConv F₂ H x := by
  by_cases hx : x < 1
  · simp [multConv_of_lt_one _ _ hx]
  · push Not at hx
    rw [multConv_of_one_le hx, multConv_of_one_le hx, multConv_of_one_le hx,
      ← intervalIntegral.integral_add (hF₁ x hx) (hF₂ x hx)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by simp only [Pi.add_apply]; ring

private theorem multConv_assoc_of_measurable {F G H : ℝ → ℂ}
    (hF_meas : Measurable F) (hF_bdd : ∀ X : ℝ, ∃ M : ℝ, ∀ y ∈ Set.Icc 1 X, ‖F y‖ ≤ M)
    (hG_meas : Measurable G) (hG_bdd : ∀ X : ℝ, ∃ M : ℝ, ∀ y ∈ Set.Icc 1 X, ‖G y‖ ≤ M)
    (hH_meas : Measurable H) (hH_bdd : ∀ X : ℝ, ∃ M : ℝ, ∀ y ∈ Set.Icc 1 X, ‖H y‖ ≤ M)
    (x : ℝ) :
    multConv (multConv F G) H x = multConv F (multConv G H) x := by
  by_cases hx : x < 1
  · simp [multConv_of_lt_one _ _ hx]
  · push Not at hx
    let v : ℝ := Real.log x
    have hv : 0 ≤ v := Real.log_nonneg hx
    rw [← Real.exp_log (by linarith : 0 < x), multConv_eq_exp_integral (multConv F G) H hv,
      multConv_eq_exp_integral F (multConv G H) hv]
    let f : ℝ → ℂ := fun u ↦ F (Real.exp u)
    let g : ℝ → ℂ := fun u ↦ G (Real.exp u)
    let h : ℝ → ℂ := fun u ↦ H (Real.exp u)
    obtain ⟨Mf, hMf⟩ := hF_bdd (Real.exp v)
    obtain ⟨Mg, hMg⟩ := hG_bdd (Real.exp v)
    obtain ⟨Mh, hMh⟩ := hH_bdd (Real.exp v)
    let Φ : ℝ × ℝ → ℂ := fun p ↦ if p.2 ≤ p.1 then f (v - p.1) * g (p.1 - p.2) * h p.2 else 0
    have hΦ_meas : Measurable Φ :=
      Measurable.ite (measurableSet_le measurable_snd measurable_fst)
        ((((hF_meas.comp Real.measurable_exp).comp (measurable_const.sub measurable_fst)).mul
          ((hG_meas.comp Real.measurable_exp).comp (measurable_fst.sub measurable_snd))).mul
          ((hH_meas.comp Real.measurable_exp).comp measurable_snd)) measurable_const
    have hΦ_int : IntegrableOn Φ (Set.Ioc 0 v ×ˢ Set.Ioc 0 v) := by
      have hfin : (volume.prod volume) (Set.Ioc 0 v ×ˢ Set.Ioc 0 v) < ⊤ := by
        rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
      refine (MeasureTheory.integrableOn_const (C := (|Mf| + 1) * (|Mg| + 1) * (|Mh| + 1))
        hfin.ne).mono' hΦ_meas.aestronglyMeasurable ?_
      refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ ?_
      have hp1 := Set.mem_Ioc.mp hp.1
      have hp2 := Set.mem_Ioc.mp hp.2
      dsimp only [Φ]; split_ifs with hwu
      · rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul
          ((hMf _ ⟨Real.one_le_exp (sub_nonneg.mpr hp1.2),
            Real.exp_le_exp.mpr (by linarith [hp1.1])⟩).trans ((le_abs_self _).trans (by linarith)))
          ((hMg _ ⟨Real.one_le_exp (sub_nonneg.mpr hwu),
            Real.exp_le_exp.mpr (by linarith [hp1.2, hp2.1])⟩).trans
            ((le_abs_self _).trans (by linarith)))
          (norm_nonneg _) (by positivity))
          ((hMh _ ⟨Real.one_le_exp hp2.1.le, Real.exp_le_exp.mpr hp2.2⟩).trans
            ((le_abs_self _).trans (by linarith)))
          (norm_nonneg _) (by positivity)
      · rw [norm_zero]; positivity
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hΦ_int
    have hlhs : (∫ w in (0 : ℝ)..v, multConv F G (Real.exp (v - w)) * h w) =
        ∫ w in Set.Ioc (0 : ℝ) v, ∫ u in Set.Ioc (0 : ℝ) v, Φ (u, w) := by
      rw [intervalIntegral.integral_of_le hv]
      refine setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ ?_
      have hw' := Set.mem_Ioc.mp hw
      rw [multConv_eq_exp_integral F G (sub_nonneg.mpr hw'.2)]
      have hsub := intervalIntegral.integral_comp_add_right
        (fun u : ℝ ↦ f (v - u) * g (u - w)) w (a := 0) (b := v - w)
      simp only [zero_add, sub_add_cancel, add_sub_cancel_right] at hsub
      have hsub' : (∫ u in (0 : ℝ)..v - w, F (Real.exp (v - w - u)) * G (Real.exp u)) =
          ∫ u in w..v, f (v - u) * g (u - w) := by
        refine (intervalIntegral.integral_congr fun u _ ↦ ?_).trans hsub
        dsimp only [f, g]; congr 1; congr 2; ring
      rw [hsub', intervalIntegral.integral_of_le hw'.2, ← integral_mul_const]
      have hae : (fun u : ℝ ↦ Φ (u, w)) =ᶠ[ae (volume.restrict (Set.Ioc (0 : ℝ) v))]
          (Set.Ioc w v).indicator (fun u : ℝ ↦ f (v - u) * g (u - w) * h w) := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton w)] with u hne hu
        have hu' := Set.mem_Ioc.mp hu
        dsimp only [Φ]; by_cases hwu : w ≤ u
        · have hmem : u ∈ Set.Ioc w v :=
            ⟨lt_of_le_of_ne hwu (Set.mem_compl_singleton_iff.mp hne).symm, hu'.2⟩
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hwu h), Set.indicator_of_mem hmem]
        · have hnmem : u ∉ Set.Ioc w v := fun hm ↦ hwu hm.1.le
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hwu), Set.indicator_of_notMem hnmem]
      rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc_left hw'.1.le)]
    have hrhs : (∫ u in (0 : ℝ)..v, f (v - u) * multConv G H (Real.exp u)) =
        ∫ u in Set.Ioc (0 : ℝ) v, ∫ w in Set.Ioc (0 : ℝ) v, Φ (u, w) := by
      rw [intervalIntegral.integral_of_le hv]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have hu' := Set.mem_Ioc.mp hu
      rw [multConv_eq_exp_integral G H hu'.1.le, intervalIntegral.integral_of_le hu'.1.le,
        ← integral_const_mul]
      have heq : Set.EqOn (fun w : ℝ ↦ Φ (u, w))
          ((Set.Ioc 0 u).indicator (fun w : ℝ ↦ f (v - u) * (g (u - w) * h w)))
          (Set.Ioc 0 v) := by
        intro w hw; dsimp only [Φ]; by_cases hw0 : 0 < w
        · by_cases hwu : w ≤ u
          · have hmem : w ∈ Set.Ioc 0 u := ⟨hw0, hwu⟩
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hwu h), Set.indicator_of_mem hmem, mul_assoc]
          · have hnmem : w ∉ Set.Ioc 0 u := fun hm ↦ hwu hm.2
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hwu), Set.indicator_of_notMem hnmem]
        · exact False.elim (hw0 (Set.mem_Ioc.mp hw).1)
      rw [setIntegral_congr_fun measurableSet_Ioc heq, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc_right hu'.2)]
    rw [hlhs, hrhs, ← MeasureTheory.integral_integral_swap hΦ_int]

/-- Iterated multiplicative Volterra kernels `k^{\star(n+1)}`, indexed from `0 ↦ k` and
`n + 1 ↦ k^{\star(n+1)} ⋆ k`. -/
def iteratedVolterraKernel : ℕ → ℝ → ℂ
  | 0 => volterraKernel
  | n + 1 => multConv (iteratedVolterraKernel n) volterraKernel

/-- Base case `iteratedVolterraKernel 0 = volterraKernel`. -/
@[simp, grind =]
theorem iteratedVolterraKernel_zero : iteratedVolterraKernel 0 = volterraKernel := by
  simp [iteratedVolterraKernel]

/-- Recursive step
`iteratedVolterraKernel (n + 1) = multConv (iteratedVolterraKernel n) volterraKernel`. -/
@[simp, grind =]
theorem iteratedVolterraKernel_succ (n : ℕ) :
    iteratedVolterraKernel (n + 1) = multConv (iteratedVolterraKernel n) volterraKernel := by
  simp [iteratedVolterraKernel]

/-- Vanishing of `iteratedVolterraKernel n` on `(-∞, 1)`. -/
@[simp, grind =]
theorem iteratedVolterraKernel_of_lt_one (n : ℕ) {y : ℝ} (hy : y < 1) :
    iteratedVolterraKernel n y = 0 := by
  cases n with
  | zero => exact volterraKernel_of_lt_one hy
  | succ n => exact multConv_of_lt_one _ _ hy

/-- Continuity of `iteratedVolterraKernel n` on `[1, ∞)`. -/
theorem continuousOn_iteratedVolterraKernel (n : ℕ) :
    ContinuousOn (iteratedVolterraKernel n) (Set.Ici 1) := by
  induction n with
  | zero => exact continuousOn_volterraKernel
  | succ n ih => exact continuousOn_multConv ih continuousOn_volterraKernel

/-- Global factorial bound `‖k^{\star(n+1)}(y)‖ ≤ 2^{n+1} (log y)^n / (n! y)` for `y ≥ 1`. -/
theorem norm_iteratedVolterraKernel_le (n : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    ‖iteratedVolterraKernel n y‖ ≤
      2 ^ (n + 1) * Real.log y ^ n / ((n.factorial : ℝ) * y) := by
  have hexp_bound (m : ℕ) : ∀ {v : ℝ}, 0 ≤ v →
      ‖iteratedVolterraKernel m (Real.exp v)‖ ≤
        2 ^ (m + 1) * Real.exp (-v) * v ^ m / (m.factorial : ℝ) := by
    induction m with
    | zero =>
      intro v hv
      simpa [Real.exp_neg, div_eq_mul_inv] using norm_volterraKernel_le_two_div (Real.one_le_exp hv)
    | succ m ih =>
      intro v hv
      rw [iteratedVolterraKernel_succ, multConv_eq_exp_integral _ _ hv]
      have hdom_cont : ContinuousOn
          (fun u : ℝ ↦ (2 ^ (m + 2) * Real.exp (-v) / (m.factorial : ℝ)) * (v - u) ^ m)
          (Set.Icc 0 v) :=
        continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow m)
      refine (intervalIntegral.norm_integral_le_of_norm_le hv (Eventually.of_forall fun u hu ↦ ?_)
        (hdom_cont.intervalIntegrable_of_Icc hv)).trans_eq ?_
      · have hu' := Set.mem_Ioc.mp hu
        have hvu_nn : 0 ≤ v - u := sub_nonneg.mpr hu'.2
        rw [norm_mul]
        refine (mul_le_mul (ih hvu_nn)
          (norm_volterraKernel_le_two_div (Real.one_le_exp hu'.1.le))
          (norm_nonneg _) (by positivity)).trans_eq ?_
        rw [Real.exp_neg, Real.exp_neg, Real.exp_sub]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
          Real.exp_ne_zero v, Real.exp_ne_zero u]; ring
      · rw [intervalIntegral.integral_const_mul]
        have hint_pow : ∫ u : ℝ in (0 : ℝ)..v, (v - u) ^ m = v ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
          have hd (u : ℝ) (_ : u ∈ Set.uIcc 0 v) :
              HasDerivAt (fun s : ℝ ↦ -(v - s) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) ((v - u) ^ m) u := by
            have h0 : HasDerivAt (fun s : ℝ ↦ v - s) (-1) u := by
              simpa using (hasDerivAt_id u).const_sub v
            refine (((h0.pow (m + 1)).neg).div_const ((m + 1 : ℕ) : ℝ)).congr_deriv ?_
            simp only [Nat.add_sub_cancel]
            field_simp [(by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0)]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            (((continuousOn_const.sub continuousOn_id).pow m).intervalIntegrable_of_Icc hv)]
          simp [zero_pow (Nat.succ_ne_zero m)]; ring
        rw [hint_pow, Nat.factorial_succ]; push_cast
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
          (by positivity : (m : ℝ) + 1 ≠ 0)]
  have h := hexp_bound n (Real.log_nonneg hy)
  rw [Real.exp_log (by linarith), Real.exp_neg, Real.exp_log (by linarith)] at h
  refine h.trans_eq ?_
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), (by linarith : y ≠ 0)]

private theorem norm_iteratedVolterraKernel_le_log_bound (n : ℕ) {y X : ℝ}
    (hy : 1 ≤ y) (hyX : y ≤ X) :
    ‖iteratedVolterraKernel n y‖ ≤ 2 * ((2 * Real.log X) ^ n / (n.factorial : ℝ)) := by
  refine (norm_iteratedVolterraKernel_le n hy).trans ?_
  have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (hy.trans hyX)
  have hlog_le : Real.log y ≤ Real.log X := Real.log_le_log (by linarith) hyX
  have hnf_pos : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hnum : 0 ≤ 2 ^ (n + 1) * Real.log X ^ n := by positivity
  calc 2 ^ (n + 1) * Real.log y ^ n / ((n.factorial : ℝ) * y)
      ≤ 2 ^ (n + 1) * Real.log X ^ n / ((n.factorial : ℝ) * 1) := by gcongr
    _ = 2 * ((2 * Real.log X) ^ n / (n.factorial : ℝ)) := by rw [pow_succ', mul_pow]; ring

/-- Neumann-series Volterra resolvent `R(y) = ∑_{n=0}^∞ (-1)^n k^{\star(n+1)}(y)` for `y ≥ 1`,
vanishing on `(-∞, 1)`. -/
def volterraResolvent (y : ℝ) : ℂ :=
  if y < 1 then 0 else ∑' n : ℕ, (-1 : ℂ) ^ n * iteratedVolterraKernel n y

/-- Definitional unfolding of `volterraResolvent`. -/
theorem volterraResolvent_def (y : ℝ) :
    volterraResolvent y =
      if y < 1 then 0 else ∑' n : ℕ, (-1 : ℂ) ^ n * iteratedVolterraKernel n y := (rfl)

/-- Vanishing of `volterraResolvent` on `(-∞, 1)`. -/
@[simp, grind =]
theorem volterraResolvent_of_lt_one {y : ℝ} (hy : y < 1) : volterraResolvent y = 0 := by
  simp [volterraResolvent_def, hy]

/-- Series evaluation of `volterraResolvent` on `[1, ∞)`. -/
theorem volterraResolvent_of_one_le {y : ℝ} (hy : 1 ≤ y) :
    volterraResolvent y = ∑' n : ℕ, (-1 : ℂ) ^ n * iteratedVolterraKernel n y := by
  have hnot : ¬ y < 1 := not_lt.mpr hy; simp [volterraResolvent_def, hnot]

/-- Continuity of `volterraResolvent` on `[1, ∞)`. -/
theorem continuousOn_volterraResolvent : ContinuousOn volterraResolvent (Set.Ici 1) := by
  intro y₀ hy₀
  have hy₀' : 1 ≤ y₀ := Set.mem_Ici.mp hy₀
  let X : ℝ := y₀ + 1
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin (t := Set.Icc 1 X) ?_ (by
    rw [mem_nhdsWithin]
    exact ⟨Set.Iio X, isOpen_Iio, Set.mem_Iio.mpr (by dsimp [X]; linarith),
      fun _ hy ↦ ⟨Set.mem_Ici.mp hy.2, (Set.mem_Iio.mp hy.1).le⟩⟩)
  have htsum_cont := continuousOn_tsum
    (fun n ↦ (continuousOn_const (c := (-1 : ℂ) ^ n)).mul
      ((continuousOn_iteratedVolterraKernel n).mono Set.Icc_subset_Ici_self))
    ((Real.summable_pow_div_factorial (2 * Real.log X)).mul_left 2) fun n _ hy ↦ by
      have hy' := Set.mem_Icc.mp hy
      simp only [Pi.mul_apply]
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact norm_iteratedVolterraKernel_le_log_bound n hy'.1 hy'.2
  exact (htsum_cont.congr fun _ hy ↦ volterraResolvent_of_one_le (Set.mem_Icc.mp hy).1) y₀
    ⟨hy₀', by dsimp [X]; linarith⟩

/-- Borel measurability of `volterraResolvent`. -/
@[fun_prop]
theorem measurable_volterraResolvent : Measurable volterraResolvent :=
  measurable_of_zero_of_lt_one_of_continuousOn
    (fun _ hy ↦ volterraResolvent_of_lt_one hy) continuousOn_volterraResolvent

/-- Global linear growth bound `‖R(y)‖ ≤ 2y` for `y ≥ 1`. -/
theorem norm_volterraResolvent_le_two_mul {y : ℝ} (hy : 1 ≤ y) :
    ‖volterraResolvent y‖ ≤ 2 * y := by
  rw [volterraResolvent_of_one_le hy]
  have hterm (n : ℕ) : ‖(-1 : ℂ) ^ n * iteratedVolterraKernel n y‖ ≤
      (2 / y) * ((2 * Real.log y) ^ n / (n.factorial : ℝ)) := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine (norm_iteratedVolterraKernel_le n hy).trans_eq ?_; rw [pow_succ', mul_pow]; ring
  have hsum := (Real.summable_pow_div_factorial (2 * Real.log y)).mul_left (2 / y)
  have hsum_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum
  refine (norm_tsum_le_tsum_norm hsum_norm).trans ((hsum_norm.tsum_le_tsum hterm hsum).trans_eq ?_)
  have hexp : ∑' n : ℕ, (2 * Real.log y) ^ n / (n.factorial : ℝ) = Real.exp (2 * Real.log y) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [tsum_mul_left, hexp, show 2 * Real.log y = (2 : ℕ) * Real.log y by norm_num,
    Real.exp_nat_mul, Real.exp_log (by linarith)]
  field_simp [(by linarith : y ≠ 0)]

/-- Right resolvent identity `R(x) + (R ⋆ k)(x) = k(x)` for `x ≥ 1`. -/
theorem volterraResolvent_add_multConv_right {x : ℝ} (hx : 1 ≤ x) :
    volterraResolvent x + multConv volterraResolvent volterraKernel x = volterraKernel x := by
  let u : ℕ → ℝ → ℂ := fun n y ↦
    (-1 : ℂ) ^ n * iteratedVolterraKernel n (x / y) * volterraKernel y / (y : ℂ)
  have hu_meas (n : ℕ) : AEStronglyMeasurable (u n) (volume.restrict (Set.uIoc 1 x)) := by
    have hcont : ContinuousOn (u n) (Set.Icc 1 x) :=
      ((continuousOn_const.mul ((continuousOn_iteratedVolterraKernel n).comp
        (continuousOn_const.div continuousOn_id fun _ hy ↦
          lt_of_lt_of_le zero_lt_one (Set.mem_Icc.mp hy).1 |>.ne')
        fun _ hy ↦ (one_le_div (lt_of_lt_of_le zero_lt_one (Set.mem_Icc.mp hy).1)).mpr
          (Set.mem_Icc.mp hy).2)).mul
        (continuousOn_volterraKernel.mono Set.Icc_subset_Ici_self)).div
        Complex.continuous_ofReal.continuousOn fun _ hy ↦
          Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (Set.mem_Icc.mp hy).1 |>.ne')
    rw [Set.uIoc_of_le hx]
    exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hu_bd (n : ℕ) : ∀ y ∈ Set.uIoc 1 x,
      ‖u n y‖ ≤ 4 * ((2 * Real.log x) ^ n / (n.factorial : ℝ)) := by
    intro y hy; rw [Set.uIoc_of_le hx] at hy
    have hy' := Set.mem_Ioc.mp hy
    dsimp only [u]
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (by linarith [hy'.1])]
    have hk_bd : ‖volterraKernel y‖ ≤ 2 :=
      (norm_volterraKernel_le_two_div hy'.1.le).trans (div_le_self (by norm_num) hy'.1.le)
    have h1 := norm_iteratedVolterraKernel_le_log_bound n
      ((one_le_div (by linarith [hy'.1])).mpr hy'.2) (div_le_self (by linarith) hy'.1.le)
    have h1_nn : 0 ≤ 2 * ((2 * Real.log x) ^ n / (n.factorial : ℝ)) := by
      have : 0 ≤ Real.log x := Real.log_nonneg hx; positivity
    calc ‖iteratedVolterraKernel n (x / y)‖ * ‖volterraKernel y‖ / y
        ≤ (2 * ((2 * Real.log x) ^ n / (n.factorial : ℝ))) * 2 / 1 := by gcongr; exact hy'.1.le
      _ = 4 * ((2 * Real.log x) ^ n / (n.factorial : ℝ)) := by ring
  have hu_sum : ∀ y ∈ Set.uIoc 1 x,
      HasSum (fun n : ℕ ↦ u n y) (volterraResolvent (x / y) * volterraKernel y / (y : ℂ)) := by
    intro y hy; rw [Set.uIoc_of_le hx] at hy
    have hy' := Set.mem_Ioc.mp hy
    have hxy1 : 1 ≤ x / y := (one_le_div (by linarith [hy'.1])).mpr hy'.2
    rw [volterraResolvent_of_one_le hxy1]
    have hsumm : Summable (fun n : ℕ ↦ (-1 : ℂ) ^ n * iteratedVolterraKernel n (x / y)) :=
      Summable.of_norm_bounded (g := fun n : ℕ ↦ 2 * ((2 * Real.log x) ^ n / (n.factorial : ℝ)))
        ((Real.summable_pow_div_factorial (2 * Real.log x)).mul_left 2) fun n ↦ by
          simpa using norm_iteratedVolterraKernel_le_log_bound n hxy1
            (div_le_self (by linarith) hy'.1.le)
    exact (hsumm.hasSum.mul_right (volterraKernel y)).div_const (y : ℂ)
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n : ℕ ↦ fun _ : ℝ ↦ 4 * ((2 * Real.log x) ^ n / (n.factorial : ℝ)))
    hu_meas (fun n ↦ Eventually.of_forall (hu_bd n))
    (Eventually.of_forall fun _ _ ↦ (Real.summable_pow_div_factorial (2 * Real.log x)).mul_left 4)
    intervalIntegrable_const (Eventually.of_forall hu_sum)
  rw [← multConv_of_one_le hx] at hdom
  have hdom_shift : HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * iteratedVolterraKernel (n + 1) x)
      (multConv volterraResolvent volterraKernel x) := by
    refine hdom.congr_fun fun n ↦ ?_; dsimp only [u]
    rw [iteratedVolterraKernel_succ, multConv_of_one_le hx, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hR_sum : HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * iteratedVolterraKernel n x)
      (volterraResolvent x) := by
    rw [volterraResolvent_of_one_le hx]
    exact (Summable.of_norm_bounded
      (g := fun n : ℕ ↦ 2 * ((2 * Real.log x) ^ n / (n.factorial : ℝ)))
      ((Real.summable_pow_div_factorial (2 * Real.log x)).mul_left 2) fun n ↦ by
        simpa using norm_iteratedVolterraKernel_le_log_bound n hx le_rfl).hasSum
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, pow_zero, one_mul,
    iteratedVolterraKernel_zero] at hR_sum
  have heq := hR_sum.neg.unique (hdom_shift.congr_fun fun n ↦ by rw [pow_succ]; ring)
  linear_combination -heq

/-- Left resolvent identity `R(x) + (k ⋆ R)(x) = k(x)` for `x ≥ 1`. -/
theorem volterraResolvent_add_multConv_left {x : ℝ} (hx : 1 ≤ x) :
    volterraResolvent x + multConv volterraKernel volterraResolvent x = volterraKernel x := by
  rw [multConv_comm]; exact volterraResolvent_add_multConv_right hx

private theorem volterraKernel_bdd (X : ℝ) :
    ∃ M : ℝ, ∀ y ∈ Set.Icc 1 X, ‖volterraKernel y‖ ≤ M :=
  ⟨2, fun _ hy ↦ (norm_volterraKernel_le_two_div hy.1).trans (div_le_self (by norm_num) hy.1)⟩

private theorem intervalIntegrable_div_of_bdd {H : ℝ → ℂ}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Set.Ici 1)))
    (hH_bdd : ∀ X : ℝ, ∃ M : ℝ, ∀ y ∈ Set.Icc 1 X, ‖H y‖ ≤ M) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ H y / (y : ℂ)) (Set.Ioc 1 x) := by
  obtain ⟨M, hM⟩ := hH_bdd x
  have hfin : volume (Set.Ioc (1 : ℝ) x) < ⊤ := measure_Ioc_lt_top
  have hinv_meas : AEStronglyMeasurable (fun y : ℝ ↦ ((y : ℂ)⁻¹))
      (volume.restrict (Set.Ioc 1 x)) :=
    ((Complex.continuous_ofReal.continuousOn.inv₀ fun y hy ↦
      Complex.ofReal_ne_zero.mpr (by linarith [(Set.mem_Ioc.mp hy).1])).aestronglyMeasurable
      measurableSet_Ioc)
  have hH_loc : AEStronglyMeasurable (fun y : ℝ ↦ H y / (y : ℂ))
      (volume.restrict (Set.Ioc 1 x)) :=
    ((hH_meas.mono_measure (Measure.restrict_mono
      (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self) le_rfl)).mul hinv_meas).congr
      (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
  refine (MeasureTheory.integrableOn_const (C := |M|) hfin.ne).mono' hH_loc
    (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_)
  have hy' := Set.mem_Ioc.mp hy
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith [hy'.1])]
  exact (div_le_self (norm_nonneg _) hy'.1.le).trans
    ((hM y ⟨hy'.1.le, hy'.2⟩).trans (le_abs_self _))

private theorem intervalIntegrable_partialSumStep_mul (a : ℕ → ℂ) {H : ℝ → ℂ}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Set.Ici 1)))
    (hH_bdd : ∀ X : ℝ, ∃ M : ℝ, ∀ y ∈ Set.Icc 1 X, ‖H y‖ ≤ M) {x : ℝ} (hx : 1 ≤ x) :
    IntervalIntegrable (fun y : ℝ ↦ partialSumStep a (x / y) * H y / (y : ℂ)) volume 1 x := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
  have hint_H : IntegrableOn (fun y : ℝ ↦ H y / (y : ℂ)) (Set.Ioc 1 x) :=
    intervalIntegrable_div_of_bdd hH_meas hH_bdd x
  rw [show (fun y : ℝ ↦ partialSumStep a (x / y) * H y / (y : ℂ)) =
      fun y : ℝ ↦ partialSumStep a (x / y) * (H y / (y : ℂ)) by ext; ring]
  refine hint_H.bdd_mul (c := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖a n‖)
    ((measurable_partialSumStep a).comp
      (measurable_const.div measurable_id)).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
  rw [partialSumStep_eq_sum_ite a (div_le_self (by linarith) (Set.mem_Ioc.mp hy).1.le)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp)

private theorem intervalIntegrable_weightedSumStep_mul (a : ℕ → ℂ) {H : ℝ → ℂ}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Set.Ici 1)))
    (hH_bdd : ∀ X : ℝ, ∃ M : ℝ, ∀ y ∈ Set.Icc 1 X, ‖H y‖ ≤ M) {x : ℝ} (hx : 1 ≤ x) :
    IntervalIntegrable
      (fun y : ℝ ↦ weightedSumStep orthorecursiveKernel a (x / y) * H y / (y : ℂ))
      volume 1 x := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
  have hint_H : IntegrableOn (fun y : ℝ ↦ H y / (y : ℂ)) (Set.Ioc 1 x) :=
    intervalIntegrable_div_of_bdd hH_meas hH_bdd x
  let S : ℝ → ℂ := fun y ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    if (n : ℝ) ≤ x / y then a n * orthorecursiveKernel ((n : ℝ) / (x / y)) else 0
  have hS_meas : Measurable S := Finset.measurable_sum _ fun n _ ↦ Measurable.ite
    (measurableSet_le measurable_const (measurable_const.div measurable_id))
    (measurable_const.mul (by
      simp_rw [orthorecursiveKernel_def]
      exact Complex.continuous_ofReal.measurable.comp (measurable_const.div
        (measurable_const.add (measurable_const.div (measurable_const.div measurable_id))))))
    measurable_const
  have hS_eq :
      Set.EqOn (fun y : ℝ ↦ weightedSumStep orthorecursiveKernel a (x / y) * H y / (y : ℂ))
        (fun y : ℝ ↦ S y * (H y / (y : ℂ))) (Set.Ioc 1 x) := by
    intro y hy
    have hy' := Set.mem_Ioc.mp hy
    have hxy1 : 1 ≤ x / y := (one_le_div (by linarith [hy'.1])).mpr hy'.2
    have hfl : ⌊x / y⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (div_le_self (by linarith) hy'.1.le)
    have hsum_eq : ∑ n ∈ Finset.Icc 1 ⌊x / y⌋₊, a n * orthorecursiveKernel ((n : ℝ) / (x / y)) =
        S y := by
      dsimp only [S]
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hfl) fun n hn hnot ↦ by
        rcases Finset.mem_Icc.mp hn with ⟨hn1, _⟩
        rw [Finset.mem_Icc, not_and_or, not_le] at hnot
        have hgt : ⌊x / y⌋₊ < n := lt_of_not_ge (hnot.resolve_left (not_lt.mpr hn1))
        simp [not_le.mpr ((Nat.floor_lt (by positivity)).mp hgt)]]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [ite_eq_left_iff.mpr fun hnot ↦
        absurd ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hn).2) hnot]
    dsimp only; rw [weightedSumStep_of_one_le hxy1, hsum_eq]; ring
  rw [integrableOn_congr_fun hS_eq measurableSet_Ioc]
  refine hint_H.bdd_mul (c := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖a n‖ * 2) hS_meas.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
  have hy' := Set.mem_Ioc.mp hy
  dsimp only [S]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  split_ifs with hnt
  · have hq : 0 ≤ (n : ℝ) / (x / y) := div_nonneg (Nat.cast_nonneg n) (by linarith)
    rw [norm_mul, norm_orthorecursiveKernel_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (div_le_self (by norm_num) (by linarith)) (norm_nonneg _)
  · simp

private theorem partialSumStep_bdd (a : ℕ → ℂ) (X : ℝ) :
    ∃ M : ℝ, ∀ y ∈ Set.Icc 1 X, ‖partialSumStep a y‖ ≤ M := by
  refine ⟨∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖a n‖, fun y hy ↦ ?_⟩
  rw [partialSumStep_eq_sum_ite a hy.2]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp)

private theorem multConv_weightedSumStep_eq (a : ℕ → ℂ) {H : ℝ → ℂ}
    (hH_meas : Measurable H) (hH_bdd : ∀ X : ℝ, ∃ M : ℝ, ∀ y ∈ Set.Icc 1 X, ‖H y‖ ≤ M)
    (x : ℝ) :
    multConv (weightedSumStep orthorecursiveKernel a) H x =
      multConv (partialSumStep a) (H + multConv volterraKernel H) x := by
  have hAg : weightedSumStep orthorecursiveKernel a =
      partialSumStep a + multConv (partialSumStep a) volterraKernel := by
    ext t; by_cases ht : t < 1
    · simp [ht]
    · push Not at ht; exact weightedSumStep_eq_partialSumStep_add_multConv a ht
  have hAk : multConv (partialSumStep a) volterraKernel =
      weightedSumStep orthorecursiveKernel a - partialSumStep a := by
    rw [hAg]; ext; simp
  have hconv_cont : ContinuousOn (multConv volterraKernel H) (Set.Ici 1) :=
    continuousOn_multConv_of_measurable continuousOn_volterraKernel hH_meas hH_bdd
  have hconv_bdd (X : ℝ) : ∃ M : ℝ, ∀ y ∈ Set.Icc 1 X, ‖multConv volterraKernel H y‖ ≤ M := by
    by_cases hX : 1 ≤ X
    · exact isCompact_Icc.exists_bound_of_continuousOn (hconv_cont.mono Set.Icc_subset_Ici_self)
    · exact ⟨0, fun _ hy ↦ absurd (hy.1.trans hy.2) hX⟩
  rw [hAg, multConv_add_left
      (fun _ hy ↦ intervalIntegrable_partialSumStep_mul a hH_meas.aestronglyMeasurable hH_bdd hy)
      (fun _ hy ↦ by
        rw [hAk]
        exact ((intervalIntegrable_weightedSumStep_mul a hH_meas.aestronglyMeasurable hH_bdd hy).sub
          (intervalIntegrable_partialSumStep_mul a
            hH_meas.aestronglyMeasurable hH_bdd hy)).congr fun _ _ ↦ by simp; ring) x,
    multConv_assoc_of_measurable (measurable_partialSumStep a) (partialSumStep_bdd a)
      measurable_volterraKernel volterraKernel_bdd hH_meas hH_bdd x]
  by_cases hx : x < 1
  · simp [multConv_of_lt_one _ _ hx]
  · push Not at hx
    rw [multConv_of_one_le hx, multConv_of_one_le hx, multConv_of_one_le hx,
      ← intervalIntegral.integral_add
        (intervalIntegrable_partialSumStep_mul a hH_meas.aestronglyMeasurable hH_bdd hx)
        (intervalIntegrable_partialSumStep_mul a
          (hconv_cont.aestronglyMeasurable measurableSet_Ici) hconv_bdd hx)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by simp only [Pi.add_apply]; ring

/-- Resolvent inversion formula `A(x) = A_g(x) - (A_g ⋆ R)(x)` for `x ≥ 1`. -/
theorem partialSumStep_eq_weightedSumStep_sub_multConv (a : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) :
    partialSumStep a x =
      weightedSumStep orthorecursiveKernel a x -
        multConv (weightedSumStep orthorecursiveKernel a) volterraResolvent x := by
  have hR_bdd (X : ℝ) : ∃ M : ℝ, ∀ y ∈ Set.Icc 1 X, ‖volterraResolvent y‖ ≤ M :=
    ⟨2 * X, fun _ hy ↦ (norm_volterraResolvent_le_two_mul hy.1).trans (by linarith [hy.2])⟩
  rw [multConv_weightedSumStep_eq a measurable_volterraResolvent hR_bdd x,
    show multConv (partialSumStep a)
        (volterraResolvent + multConv volterraKernel volterraResolvent) x =
        multConv (partialSumStep a) volterraKernel x by
      by_cases hx1 : x < 1
      · simp [multConv_of_lt_one _ _ hx1]
      · push Not at hx1
        rw [multConv_of_one_le hx1, multConv_of_one_le hx1, intervalIntegral.integral_of_le hx1,
          intervalIntegral.integral_of_le hx1]
        exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by
          simp only [Pi.add_apply]; rw [volterraResolvent_add_multConv_left hy.1.le],
    weightedSumStep_eq_partialSumStep_add_multConv a hx]
  ring

private theorem eq_zero_of_neg_multConv_on_Icc {F : ℝ → ℂ} {X : ℝ}
    (hF_bdd : ∃ M : ℝ, ∀ z ∈ Set.Icc 1 X, ‖F z‖ ≤ M)
    (hF_eq : ∀ z ∈ Set.Icc 1 X, F z = -multConv volterraKernel F z) :
    ∀ z ∈ Set.Icc 1 X, F z = 0 := by
  obtain ⟨M, hM⟩ := hF_bdd
  let M' : ℝ := |M| + 1
  have hiter (n : ℕ) : ∀ z ∈ Set.Icc (1 : ℝ) X,
      ‖F z‖ ≤ M' * (2 * Real.log z) ^ n / (n.factorial : ℝ) := by
    induction n with
    | zero => intro z hz; simpa [M'] using (hM z hz).trans ((le_abs_self _).trans (by linarith))
    | succ n ih =>
      intro z hz
      rw [hF_eq z hz, norm_neg, multConv_of_one_le hz.1]
      have hlog_cont : ContinuousOn (fun t : ℝ ↦ (2 * Real.log t) ^ n * t⁻¹) (Set.Icc 1 z) :=
        ((continuousOn_const.mul (Real.continuousOn_log.mono fun _ ht ↦
          (lt_of_lt_of_le zero_lt_one (Set.mem_Icc.mp ht).1).ne')).pow n).mul
          (continuousOn_id.inv₀ fun _ ht ↦
            (lt_of_lt_of_le zero_lt_one (Set.mem_Icc.mp ht).1).ne')
      refine (intervalIntegral.norm_integral_le_of_norm_le hz.1
        (Eventually.of_forall fun t ht ↦ ?_)
        (((continuousOn_const (c := 2 * M' / (n.factorial : ℝ))).mul
          hlog_cont).intervalIntegrable_of_Icc hz.1)).trans ?_
      · have ht' := Set.mem_Ioc.mp ht
        simp only [Pi.mul_apply]
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht'.1])]
        have hk_bd : ‖volterraKernel (z / t)‖ ≤ 2 :=
          (norm_volterraKernel_le_two_div ((one_le_div (by linarith [ht'.1])).mpr ht'.2)).trans
            (div_le_self (by norm_num) ((one_le_div (by linarith [ht'.1])).mpr ht'.2))
        have hFt := ih t ⟨ht'.1.le, ht'.2.trans hz.2⟩
        have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht'.1.le
        have hnf_pos : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
        have ht_nn : 0 ≤ t := by linarith [ht'.1]
        calc ‖volterraKernel (z / t)‖ * ‖F t‖ / t
            ≤ 2 * (M' * (2 * Real.log t) ^ n / (n.factorial : ℝ)) / t := by gcongr
          _ = (2 * M' / (n.factorial : ℝ)) * ((2 * Real.log t) ^ n * t⁻¹) := by ring
      · simp only [Pi.mul_apply]
        rw [intervalIntegral.integral_const_mul]
        have hd (t : ℝ) (ht : t ∈ Set.uIcc 1 z) :
            HasDerivAt (fun s : ℝ ↦ (2 * Real.log s) ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℝ)))
              ((2 * Real.log t) ^ n * t⁻¹) t := by
          rw [Set.uIcc_of_le hz.1] at ht
          have ht1 : 1 ≤ t := (Set.mem_Icc.mp ht).1
          refine (((Real.hasDerivAt_log (by linarith : t ≠ 0)).const_mul 2).pow (n + 1)
            |>.div_const (2 * ((n + 1 : ℕ) : ℝ))).congr_deriv ?_
          push_cast; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (hlog_cont.intervalIntegrable_of_Icc hz.1)]
        simp [zero_pow (Nat.succ_ne_zero n), Nat.factorial_succ]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
          (by positivity : (n : ℝ) + 1 ≠ 0)]
        exact le_rfl
  intro z hz
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa [mul_div_assoc] using
      ((Real.summable_pow_div_factorial (2 * Real.log z)).tendsto_atTop_zero).const_mul M')
    (fun n ↦ hiter n z hz))

/-- Almost-everywhere uniqueness of any locally bounded measurable Volterra resolvent `R'` on
`[1, ∞)` satisfying `A(x) = A_g(x) - (A_g ⋆ R')(x)` for all sequences `a : ℕ → ℂ` and `x ≥ 1`. -/
theorem volterraResolvent_ae_eq {R' : ℝ → ℂ}
    (hR'_meas : AEStronglyMeasurable R' (volume.restrict (Set.Ici 1)))
    (hR'_bdd : ∀ X : ℝ, ∃ M : ℝ, ∀ y ∈ Set.Icc 1 X, ‖R' y‖ ≤ M)
    (hR'_eq : ∀ (a : ℕ → ℂ) {x : ℝ}, 1 ≤ x →
      partialSumStep a x =
        weightedSumStep orthorecursiveKernel a x -
          multConv (weightedSumStep orthorecursiveKernel a) R' x) :
    R' =ᵐ[volume.restrict (Set.Ici 1)] volterraResolvent := by
  let a₀ : ℕ → ℂ := fun n ↦ if n = 1 then 1 else 0
  have ha₀_one {x : ℝ} (hx : 1 ≤ x) : partialSumStep a₀ x = 1 := by
    rw [partialSumStep_of_one_le hx, Finset.sum_eq_single 1 (fun _ _ hb ↦ by simp [a₀, hb])
      (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.floor_pos.mpr hx⟩) h)]
    simp [a₀]
  have hR_bdd (X : ℝ) : ∃ M : ℝ, ∀ y ∈ Set.Icc 1 X, ‖volterraResolvent y‖ ≤ M :=
    ⟨2 * X, fun _ hy ↦ (norm_volterraResolvent_le_two_mul hy.1).trans (by linarith [hy.2])⟩
  let D : ℝ → ℂ := fun y ↦ R' y - volterraResolvent y
  have hD_meas : AEStronglyMeasurable D (volume.restrict (Set.Ici 1)) :=
    hR'_meas.sub measurable_volterraResolvent.aestronglyMeasurable
  have hD_bdd (X : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Set.Icc 1 X, ‖D y‖ ≤ M := by
    obtain ⟨MR, hMR⟩ := hR'_bdd X
    refine ⟨|MR| + 2 * max X 1, by positivity, fun y hy ↦ ?_⟩
    have hnorm_R : ‖volterraResolvent y‖ ≤ 2 * max X 1 :=
      (norm_volterraResolvent_le_two_mul hy.1).trans
        (by linarith [hy.2, le_max_left X 1])
    exact (norm_sub_le _ _).trans (add_le_add ((hMR y hy).trans (le_abs_self _)) hnorm_R)
  let D₀ : ℝ → ℂ := hD_meas.mk D
  have hD₀_meas : Measurable D₀ := hD_meas.stronglyMeasurable_mk.measurable
  have hD₀_ae : D =ᵐ[volume.restrict (Set.Ici 1)] D₀ := hD_meas.ae_eq_mk
  have hIci_eq : Set.Ici (1 : ℝ) = ⋃ N : ℕ, Set.Icc (1 : ℝ) ((N + 1 : ℕ) : ℝ) := by
    ext y; simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_Icc]
    refine ⟨fun hy ↦ ?_, fun ⟨_, h1, _⟩ ↦ h1⟩
    obtain ⟨N, hN⟩ := exists_nat_ge y
    exact ⟨N, hy, hN.trans (by exact_mod_cast Nat.le_succ N)⟩
  change ∀ᵐ y ∂volume.restrict (Set.Ici 1), R' y = volterraResolvent y
  have hsub_ae : ∀ᵐ y ∂volume.restrict (Set.Ici 1), D y = 0 := by
    rw [hIci_eq, MeasureTheory.ae_restrict_iUnion_iff]
    intro N
    let X : ℝ := ((N + 1 : ℕ) : ℝ)
    have hX : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
    obtain ⟨M₀, hM₀_nn, hM₀⟩ := hD_bdd X
    let D_X : ℝ → ℂ := fun y ↦ if y ∈ Set.Icc 1 X ∧ ‖D₀ y‖ ≤ M₀ then D₀ y else 0
    have hDX_meas : Measurable D_X := Measurable.ite
      (measurableSet_Icc.inter (measurableSet_le hD₀_meas.norm measurable_const))
      hD₀_meas measurable_const
    have hDX_glob (y : ℝ) : ‖D_X y‖ ≤ M₀ := by
      dsimp only [D_X]; split_ifs with h
      · exact h.2
      · simpa using hM₀_nn
    have hDX_bdd (Y : ℝ) : ∃ M : ℝ, ∀ y ∈ Set.Icc 1 Y, ‖D_X y‖ ≤ M :=
      ⟨M₀, fun y _ ↦ hDX_glob y⟩
    have hDX_ae : D_X =ᵐ[volume.restrict (Set.Icc 1 X)] D := by
      have hsub := ae_restrict_of_ae_restrict_of_subset
        (Set.Icc_subset_Ici_self : Set.Icc 1 X ⊆ Set.Ici 1) hD₀_ae
      filter_upwards [hsub, ae_restrict_mem measurableSet_Icc] with y hy_eq hy_mem
      dsimp only [D_X]
      split_ifs with hcond
      · exact hy_eq.symm
      · exact absurd ⟨hy_mem, by rw [← hy_eq]; exact hM₀ y hy_mem⟩ hcond
    let H_X : ℝ → ℂ := fun y ↦ (D_X y + multConv volterraKernel D_X y) / (y : ℂ)
    have hconv_cont : ContinuousOn (multConv volterraKernel D_X) (Set.Ici 1) :=
      continuousOn_multConv_of_measurable continuousOn_volterraKernel hDX_meas hDX_bdd
    have hconv_meas : Measurable (multConv volterraKernel D_X) :=
      measurable_of_zero_of_lt_one_of_continuousOn (fun _ hy ↦ multConv_of_lt_one _ _ hy)
        hconv_cont
    have hHX_int_zero {x : ℝ} (hx : x ∈ Set.Icc 1 X) : ∫ y in (1 : ℝ)..x, H_X y = 0 := by
      have hdiff : multConv (weightedSumStep orthorecursiveKernel a₀) R' x -
          multConv (weightedSumStep orthorecursiveKernel a₀) volterraResolvent x = 0 := by
        have h1 := hR'_eq a₀ hx.1
        have h2 := partialSumStep_eq_weightedSumStep_sub_multConv a₀ hx.1
        linear_combination h1 - h2
      have hsub_D : multConv (weightedSumStep orthorecursiveKernel a₀) D x = 0 := by
        rw [multConv_of_one_le hx.1, multConv_of_one_le hx.1] at hdiff
        rw [multConv_of_one_le hx.1, ← hdiff, ← intervalIntegral.integral_sub
          (intervalIntegrable_weightedSumStep_mul a₀ hR'_meas hR'_bdd hx.1)
          (intervalIntegrable_weightedSumStep_mul a₀
            measurable_volterraResolvent.aestronglyMeasurable hR_bdd hx.1)]
        exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [D]; ring
      have hsub_DX : multConv (weightedSumStep orthorecursiveKernel a₀) D_X x = 0 := by
        rw [← hsub_D, multConv_of_one_le hx.1, multConv_of_one_le hx.1]
        refine intervalIntegral.integral_congr_ae ?_
        rw [Set.uIoc_of_le hx.1]
        have hloc := (ae_restrict_iff' measurableSet_Ioc).mp
          (ae_restrict_of_ae_restrict_of_subset
            (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hx.2)) hDX_ae)
        filter_upwards [hloc] with y hy; intro hy_mem; rw [hy hy_mem]
      rw [multConv_weightedSumStep_eq a₀ hDX_meas hDX_bdd x, multConv_of_one_le hx.1] at hsub_DX
      rw [← hsub_DX]; refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le hx.1]; refine Filter.Eventually.of_forall fun y hy ↦ ?_
      rw [ha₀_one ((one_le_div (by linarith [hy.1])).mpr hy.2)]
      dsimp only [H_X, Pi.add_apply]; ring
    have hHX_int : IntervalIntegrable H_X volume 1 X := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hX]
      obtain ⟨Mc, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hconv_cont.mono (Set.Icc_subset_Ici_self : Set.Icc 1 X ⊆ Set.Ici 1))
      have hfin : volume (Set.Ioc (1 : ℝ) X) < ⊤ := measure_Ioc_lt_top
      have hHX_meas : Measurable H_X :=
        (hDX_meas.add hconv_meas).div Complex.continuous_ofReal.measurable
      refine (MeasureTheory.integrableOn_const (C := M₀ + |Mc|) hfin.ne).mono'
        hHX_meas.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_)
      have hy' := Set.mem_Ioc.mp hy
      dsimp only [H_X]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith [hy'.1])]
      exact (div_le_self (norm_nonneg _) hy'.1.le).trans
        ((norm_add_le _ _).trans (add_le_add (hDX_glob y)
          ((hMc y ⟨hy'.1.le, hy'.2⟩).trans (le_abs_self _))))
    have hHX_ae_zero : ∀ᵐ x ∂volume.restrict (Set.Icc 1 X), H_X x = 0 := by
      have hd_ae := hHX_int.ae_hasDerivAt_integral
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hd_ae, compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ)),
        compl_mem_ae_iff.mpr (measure_singleton X)] with x hx_der hx1 hxX hx_mem
      have hx_Ioo : x ∈ Set.Ioo 1 X :=
        ⟨lt_of_le_of_ne hx_mem.1 (Ne.symm (Set.mem_compl_singleton_iff.mp hx1)),
         lt_of_le_of_ne hx_mem.2 (Set.mem_compl_singleton_iff.mp hxX)⟩
      have hd1 := hx_der (Set.uIcc_of_le hX ▸ hx_mem) 1 (Set.uIcc_of_le hX ▸ ⟨le_rfl, hX⟩)
      have hd0 : HasDerivAt (fun t : ℝ ↦ ∫ y in (1 : ℝ)..t, H_X y) 0 x :=
        (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq (by
          filter_upwards [isOpen_Ioo.mem_nhds hx_Ioo] with t ht
          exact hHX_int_zero ⟨ht.1.le, ht.2.le⟩)
      exact hd1.unique hd0
    let Dtilde : ℝ → ℂ := fun y ↦ -multConv volterraKernel D_X y
    have hDtilde_cont : ContinuousOn Dtilde (Set.Ici 1) := hconv_cont.neg
    have hDX_Dtilde_ae : D_X =ᵐ[volume.restrict (Set.Icc 1 X)] Dtilde := by
      filter_upwards [hHX_ae_zero, ae_restrict_mem measurableSet_Icc] with x hx0 hx_mem
      have hsum0 : D_X x + multConv volterraKernel D_X x = 0 := by
        dsimp only [H_X] at hx0
        exact (div_eq_zero_iff.mp hx0).resolve_right
          (Complex.ofReal_ne_zero.mpr (by linarith [hx_mem.1]))
      dsimp only [Dtilde]; linear_combination hsum0
    have hDtilde_eq : ∀ z ∈ Set.Icc 1 X, Dtilde z = -multConv volterraKernel Dtilde z := by
      intro z hz
      have hconv_eq : multConv volterraKernel D_X z = multConv volterraKernel Dtilde z := by
        rw [multConv_of_one_le hz.1, multConv_of_one_le hz.1]
        refine intervalIntegral.integral_congr_ae ?_
        rw [Set.uIoc_of_le hz.1]
        have hloc := (ae_restrict_iff' measurableSet_Ioc).mp
          (ae_restrict_of_ae_restrict_of_subset
            (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hz.2)) hDX_Dtilde_ae)
        filter_upwards [hloc] with t ht; intro ht_mem; rw [ht ht_mem]
      dsimp only [Dtilde]; rw [hconv_eq]
    have hDtilde_zero := eq_zero_of_neg_multConv_on_Icc
      (isCompact_Icc.exists_bound_of_continuousOn
        (hDtilde_cont.mono (Set.Icc_subset_Ici_self : Set.Icc 1 X ⊆ Set.Ici 1))) hDtilde_eq
    filter_upwards [hDX_ae, hDX_Dtilde_ae, ae_restrict_mem measurableSet_Icc] with y hy1 hy2 hy_mem
    rw [← hy1, hy2, hDtilde_zero y hy_mem]
  filter_upwards [hsub_ae] with y hy
  exact sub_eq_zero.mp hy

/-- Uniqueness of the continuous Volterra resolvent `R'` vanishing on `(-∞, 1)` and satisfying
`A(x) = A_g(x) - (A_g ⋆ R')(x)` for all sequences `a : ℕ → ℂ` and `x ≥ 1`. -/
theorem volterraResolvent_unique {R' : ℝ → ℂ} (hR'_lt : ∀ y < 1, R' y = 0)
    (hR'_cont : ContinuousOn R' (Set.Ici 1))
    (hR'_eq : ∀ (a : ℕ → ℂ) {x : ℝ}, 1 ≤ x →
      partialSumStep a x =
        weightedSumStep orthorecursiveKernel a x -
          multConv (weightedSumStep orthorecursiveKernel a) R' x) :
    R' = volterraResolvent := by
  have hae : R' =ᵐ[volume.restrict (Set.Ici 1)] volterraResolvent :=
    volterraResolvent_ae_eq (hR'_cont.aestronglyMeasurable measurableSet_Ici) (fun X ↦ by
      by_cases hX : 1 ≤ X
      · exact isCompact_Icc.exists_bound_of_continuousOn (hR'_cont.mono Set.Icc_subset_Ici_self)
      · exact ⟨0, fun _ hy ↦ absurd (hy.1.trans hy.2) hX⟩) hR'_eq
  have heqOn := MeasureTheory.Measure.eqOn_of_ae_eq hae hR'_cont continuousOn_volterraResolvent
    (by rw [interior_Ici, closure_Ioi])
  ext y; by_cases hy : y < 1
  · rw [hR'_lt y hy, volterraResolvent_of_lt_one hy]
  · exact heqOn (Set.mem_Ici.mpr (not_lt.mp hy))

/-- Half-line Mellin transform `\widetilde{k}(s) = g^*(-s) - 1` of the Volterra kernel for
`Re(s) > 0`. -/
theorem halfLineMellin_volterraKernel_eq {s : ℂ} (hs : 0 < s.re) :
    halfLineMellin volterraKernel s = orthorecursiveMellin (-s) - 1 := by
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  let F : ℝ → ℂ := fun y ↦ -2 * (y : ℂ) ^ (-s) / (1 + (y : ℂ))
  let f₁ : ℝ → ℂ := fun y ↦ s * ((2 / (1 + (y : ℂ))) * (y : ℂ) ^ (-s - 1))
  let f₂ : ℝ → ℂ := fun y ↦ volterraKernel y * (y : ℂ) ^ (-s - 1)
  have hf₁_int : IntegrableOn f₁ (Set.Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) zero_lt_one).const_mul
      (2 * ‖s‖)).mono'
      (((continuousOn_const.mul ((continuousOn_const.div
        (continuousOn_const.add Complex.continuous_ofReal.continuousOn) fun _ hy ↦
          add_ofReal_ne_zero_of_pos zero_lt_one (by linarith [Set.mem_Ioi.mp hy])).mul
        (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ hy ↦
          Complex.ofReal_mem_slitPlane.mpr
            (by linarith [Set.mem_Ioi.mp hy]))))).aestronglyMeasurable
        measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_)
    have hy1 : 1 ≤ y := (Set.mem_Ioi.mp hy).le
    dsimp only [f₁]; rw [norm_mul, norm_mul, norm_div, Complex.norm_ofNat,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    have hden : 1 ≤ ‖1 + (y : ℂ)‖ :=
      (by simp; linarith : 1 ≤ (1 + (y : ℂ)).re).trans (Complex.re_le_norm _)
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]; calc ‖s‖ * (2 / ‖1 + (y : ℂ)‖ * y ^ (-s.re - 1))
        ≤ ‖s‖ * (2 / 1 * y ^ (-s.re - 1)) := by gcongr
      _ = 2 * ‖s‖ * y ^ (-s.re - 1) := by ring
  have hf₂_int : IntegrableOn f₂ (Set.Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) zero_lt_one).const_mul
      2).mono'
      (((continuousOn_volterraKernel.mono Set.Ioi_subset_Ici_self).mul
        (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ hy ↦
          Complex.ofReal_mem_slitPlane.mpr
            (by linarith [Set.mem_Ioi.mp hy]))).aestronglyMeasurable
        measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_)
    have hy1 : 1 ≤ y := (Set.mem_Ioi.mp hy).le
    dsimp only [f₂]; rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]; exact mul_le_mul_of_nonneg_right
      ((norm_volterraKernel_le_two_div hy1).trans (div_le_self (by norm_num) hy1))
      (Real.rpow_nonneg (by linarith) _)
  have hd (y : ℝ) (hy : y ∈ Set.Ici (1 : ℝ)) : HasDerivAt F (f₁ y + f₂ y) y := by
    have hy1 : 1 ≤ y := Set.mem_Ici.mp hy
    have h1y : (1 : ℂ) + (y : ℂ) ≠ 0 := add_ofReal_ne_zero_of_pos zero_lt_one (by linarith)
    have h0 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
    have hcp : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (-s)) (-s * (y : ℂ) ^ (-s - 1)) y :=
      (((hasDerivAt_id (y : ℂ)).cpow_const
        (Complex.ofReal_mem_slitPlane.mpr (by linarith))).comp y h0).congr_deriv
        (by dsimp only [id_eq]; ring)
    refine ((hcp.const_mul (-2 : ℂ)).div (by simpa using h0.const_add (1 : ℂ)) h1y).congr_deriv ?_
    dsimp only [f₁, f₂]; rw [volterraKernel_of_one_le_eq_div hy1]
    have hpow : (y : ℂ) ^ (-s) = (y : ℂ) * (y : ℂ) ^ (-s - 1) := by
      conv_lhs => rw [show (-s : ℂ) = 1 + (-s - 1) by ring,
        Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (by linarith)), Complex.cpow_one]
    rw [hpow]; field_simp [h1y]; ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun y : ℝ ↦ 2 * y ^ (-s.re)) ?_
      (by simpa using (tendsto_rpow_neg_atTop hs).const_mul 2)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    dsimp only [F]; rw [norm_div, norm_mul, norm_neg, Complex.norm_ofNat,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re,
      Real.norm_of_nonneg (by positivity)]
    exact div_le_self (by positivity : 0 ≤ 2 * y ^ (-s.re))
      ((by simp; linarith : 1 ≤ (1 + (y : ℂ)).re).trans (Complex.re_le_norm _))
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd (hf₁_int.add hf₂_int) hlim
  have hF1 : F 1 = -1 := by dsimp [F]; norm_num
  rw [hF1, zero_sub, neg_neg, integral_add hf₁_int hf₂_int] at hftc
  have hinv_int : ∫ y in Set.Ioi (1 : ℝ), (2 / (1 + (y : ℂ))) * (y : ℂ) ^ (-s - 1) =
      ∫ t in Set.Ioo (0 : ℝ) 1, (2 - orthorecursiveKernel t) * (t : ℂ) ^ (s - 1) := by
    have himg : Inv.inv '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (1 : ℝ) :=
      Set.Subset.antisymm (fun _ ⟨_, ht, he⟩ ↦ he ▸ (one_lt_inv₀ ht.1).mpr ht.2)
        (fun y hy ↦ ⟨y⁻¹, ⟨inv_pos.mpr (by linarith [Set.mem_Ioi.mp hy]),
          inv_lt_one_of_one_lt₀ (Set.mem_Ioi.mp hy)⟩, inv_inv y⟩)
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun _ ht ↦ (hasDerivAt_inv ht.1.ne').hasDerivWithinAt) inv_injective.injOn]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have h1t : (1 : ℂ) + (t : ℂ) ≠ 0 := add_ofReal_ne_zero_of_pos zero_lt_one ht.1
    have h1t' : (t : ℂ) + 1 ≠ 0 := by rw [add_comm]; exact h1t
    rw [abs_neg, abs_inv, abs_of_pos (sq_pos_of_ne_zero ht.1.ne'), Complex.real_smul,
      orthorecursiveKernel_apply]
    have hcpow : ((t⁻¹ : ℝ) : ℂ) ^ (-s - 1) * ((t ^ 2)⁻¹ : ℝ) = (t : ℂ) ^ (s - 1) := by
      rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite]
      split_ifs with harg
      · exfalso; rw [Complex.arg_ofReal_of_nonneg ht.1.le] at harg; linarith [Real.pi_pos]
      · push_cast
        have ht2 : ((t : ℂ) ^ 2)⁻¹ = (t : ℂ) ^ (-2 : ℂ) := by
          rw [show (-2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast,
            zpow_neg, zpow_ofNat]
        rw [ht2, ← Complex.cpow_neg, ← Complex.cpow_add _ _ htc]; congr 1; ring
    have h1ti : (1 : ℂ) + (t : ℂ)⁻¹ = ((t : ℂ) + 1) * (t : ℂ)⁻¹ := by field_simp [htc]
    have hrat : (2 / (1 + ((t⁻¹ : ℝ) : ℂ))) = 2 - 2 / (1 + (t : ℂ)) := by
      push_cast; rw [h1ti]; field_simp [htc, h1t']; ring
    calc ((t ^ 2)⁻¹ : ℝ) * ((2 / (1 + ((t⁻¹ : ℝ) : ℂ))) * ((t⁻¹ : ℝ) : ℂ) ^ (-s - 1))
        = (2 / (1 + ((t⁻¹ : ℝ) : ℂ))) * (((t⁻¹ : ℝ) : ℂ) ^ (-s - 1) * ((t ^ 2)⁻¹ : ℝ)) := by ring
      _ = (2 - 2 / (1 + (t : ℂ))) * (t : ℂ) ^ (s - 1) := by rw [hrat, hcpow]
  have hf₁_val : ∫ y in Set.Ioi (1 : ℝ), f₁ y = 2 - orthorecursiveMellin (-s) := by
    dsimp only [f₁]; rw [integral_const_mul, hinv_int]
    have hint_two : IntegrableOn (fun t : ℝ ↦ (2 : ℂ) * (t : ℂ) ^ (s - 1)) (Set.Ioo (0 : ℝ) 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        ((intervalIntegral.intervalIntegrable_cpow' (by simpa using hs)).const_mul 2)).mono_set
        Set.Ioo_subset_Ioc_self
    have hint_g : IntegrableOn (fun t : ℝ ↦ orthorecursiveKernel t * (t : ℂ) ^ (s - 1))
        (Set.Ioo (0 : ℝ) 1) := by
      refine ((integrableOn_Ioo_rpow_of_pos hs).const_mul 2).mono'
        (((continuousOn_orthorecursiveKernel.mono fun _ ht ↦ (Set.mem_Ioo.mp ht).1.le).mul
          (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ ht ↦
            Complex.ofReal_mem_slitPlane.mpr (Set.mem_Ioo.mp ht).1)).aestronglyMeasurable
          measurableSet_Ioo)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
      rw [norm_mul, norm_orthorecursiveKernel_of_nonneg ht.1.le,
        Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
      simp only [Complex.sub_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_right
        (div_le_self (by norm_num) (by linarith [ht.1])) (Real.rpow_nonneg ht.1.le _)
    rw [show (fun t : ℝ ↦ (2 - orthorecursiveKernel t) * (t : ℂ) ^ (s - 1)) =
        fun t : ℝ ↦ (2 : ℂ) * (t : ℂ) ^ (s - 1) - orthorecursiveKernel t * (t : ℂ) ^ (s - 1) by
          ext; ring,
      integral_sub hint_two hint_g, integral_const_mul, integral_Ioo_cpow_sub_one hs,
      ← modifiedMellin_orthorecursiveKernel_eq_orthorecursiveMellin (by simp [hs]),
      modifiedMellin_def]
    have heq : (fun t : ℝ ↦ orthorecursiveKernel t * (t : ℂ) ^ (-(-s) - 1)) =
        fun t : ℝ ↦ orthorecursiveKernel t * (t : ℂ) ^ (s - 1) := by ext; ring_nf
    rw [heq]; field_simp [hs_ne]
  have hf₂_val : ∫ y in Set.Ioi (1 : ℝ), f₂ y = halfLineMellin volterraKernel s := by
    rw [halfLineMellin_def, integral_Ici_eq_integral_Ioi]
  rw [hf₁_val, hf₂_val] at hftc; linear_combination hftc

/-- Half-line Mellin transform `\widetilde{R}(s) = 1 - 1 / g^*(-s)` of the Volterra resolvent
for `Re(s) > 1`. -/
theorem halfLineMellin_volterraResolvent_eq {s : ℂ} (hs : 1 < s.re) :
    halfLineMellin volterraResolvent s = 1 - 1 / orthorecursiveMellin (-s) := by
  have hs0 : 0 < s.re := by linarith
  have hint_log_Ioi (m : ℕ) :
      IntegrableOn (fun y : ℝ ↦ Real.log y ^ m * y ^ (-s.re - 2)) (Set.Ioi 1) := by
    let ε : ℝ := 1 / (2 * ((m : ℝ) + 1))
    have hε : 0 < ε := by dsimp [ε]; positivity
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 3 / 2 < -1) zero_lt_one).const_mul
      (ε⁻¹ ^ m)).mono'
      ((((continuousOn_id.log fun _ hy ↦
          ne_of_gt (lt_trans zero_lt_one (Set.mem_Ioi.mp hy))).pow m).mul
        (continuousOn_id.rpow_const fun _ hy ↦
          Or.inl (ne_of_gt (lt_trans zero_lt_one (Set.mem_Ioi.mp hy))))).aestronglyMeasurable
        measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_)
    have hy1 : 1 ≤ y := (Set.mem_Ioi.mp hy).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (Real.log_nonneg hy1) _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    have hlog := Real.log_le_rpow_div (by linarith : 0 ≤ y) hε
    rw [div_eq_mul_inv, mul_comm] at hlog
    have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
    have h1 : ε * (m : ℝ) ≤ 1 / 2 := by
      dsimp [ε]; rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hexp : ε * (m : ℝ) + (-s.re - 2) ≤ -s.re - 3 / 2 := by linarith
    calc Real.log y ^ m * y ^ (-s.re - 2)
        ≤ (ε⁻¹ * y ^ ε) ^ m * y ^ (-s.re - 2) := by gcongr
      _ = ε⁻¹ ^ m * y ^ (ε * (m : ℝ) + (-s.re - 2)) := by
          rw [mul_pow, ← Real.rpow_mul_natCast (by linarith), mul_assoc,
            ← Real.rpow_add (by linarith : 0 < y)]
      _ ≤ ε⁻¹ ^ m * y ^ (-s.re - 3 / 2) := by gcongr
  have hlog_pow (n : ℕ) :
      ∫ y in Set.Ioi (1 : ℝ), Real.log y ^ n * y ^ (-s.re - 2) =
        (n.factorial : ℝ) / (s.re + 1) ^ (n + 1) := by
    induction n with
    | zero =>
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one]
      rw [integral_Ioi_rpow_of_lt (by linarith : -s.re - 2 < -1) zero_lt_one, Real.one_rpow,
        show -s.re - 2 + 1 = -(s.re + 1) by ring]
      field_simp [(by linarith : s.re + 1 ≠ 0)]; ring
    | succ n ih =>
      let G : ℝ → ℝ := fun y ↦ -(Real.log y ^ (n + 1) * y ^ (-s.re - 1)) / (s.re + 1)
      let g₁ : ℝ → ℝ := fun y ↦ Real.log y ^ (n + 1) * y ^ (-s.re - 2)
      let g₂ : ℝ → ℝ :=
        fun y ↦ -(((n + 1 : ℕ) : ℝ) / (s.re + 1)) * (Real.log y ^ n * y ^ (-s.re - 2))
      have hd (y : ℝ) (hy : y ∈ Set.Ici (1 : ℝ)) : HasDerivAt G (g₁ y + g₂ y) y := by
        have hy1 : 1 ≤ y := Set.mem_Ici.mp hy
        have hlog : HasDerivAt (fun t : ℝ ↦ Real.log t ^ (n + 1))
            (((n + 1 : ℕ) : ℝ) * Real.log y ^ n * y⁻¹) y :=
          ((Real.hasDerivAt_log (by linarith : y ≠ 0)).pow (n + 1)).congr_deriv (by simp)
        push_cast at hlog
        have hrp : HasDerivAt (fun t : ℝ ↦ t ^ (-s.re - 1))
            ((-s.re - 1) * y ^ (-s.re - 1 - 1)) y := by
          simpa using (hasDerivAt_id y).rpow_const (Or.inl (by linarith : y ≠ 0)) (p := -s.re - 1)
        refine ((hlog.mul hrp).neg.div_const (s.re + 1)).congr_deriv ?_
        dsimp only [G, g₁, g₂]; push_cast
        have hpow_eq : y ^ (-s.re - 1 - 1) = y ^ (-s.re - 2) := by congr 1; ring
        have hpow_mul : y⁻¹ * y ^ (-s.re - 1) = y ^ (-s.re - 2) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add (by linarith)]; congr 1; ring
        have hpow_y : y * y ^ (-s.re - 2) = y ^ (-s.re - 1) := by
          conv_lhs => arg 1; rw [← Real.rpow_one y]
          rw [← Real.rpow_add (by linarith)]; congr 1; ring
        rw [hpow_eq]; field_simp [(by linarith : s.re + 1 ≠ 0)]
        rw [← hpow_y]; ring
      have hlim : Tendsto G atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        let ε : ℝ := (s.re + 1) / (2 * ((n : ℝ) + 1))
        have hε : 0 < ε := by dsimp [ε]; positivity
        refine squeeze_zero_norm'
          (a := fun y : ℝ ↦ (ε⁻¹ ^ (n + 1) / (s.re + 1)) * y ^ (-(s.re + 1) / 2)) ?_
          (by simpa using ((tendsto_rpow_neg_atTop (by positivity : 0 < (s.re + 1) / 2)).congr
            fun _ ↦ by congr 1; ring).const_mul (ε⁻¹ ^ (n + 1) / (s.re + 1)))
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
        simp only [G, Real.norm_eq_abs, abs_div, abs_neg, abs_mul,
          abs_of_nonneg (pow_nonneg (Real.log_nonneg hy) _),
          abs_of_nonneg (Real.rpow_nonneg (by linarith) _), abs_of_pos (by linarith : 0 < s.re + 1)]
        have hlog := Real.log_le_rpow_div (by linarith : 0 ≤ y) hε
        rw [div_eq_mul_inv, mul_comm] at hlog
        have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy
        calc Real.log y ^ (n + 1) * y ^ (-s.re - 1) / (s.re + 1)
            ≤ (ε⁻¹ * y ^ ε) ^ (n + 1) * y ^ (-s.re - 1) / (s.re + 1) := by gcongr
          _ = (ε⁻¹ ^ (n + 1) / (s.re + 1)) * y ^ (-(s.re + 1) / 2) := by
              rw [mul_pow, ← Real.rpow_mul_natCast (by linarith), mul_assoc (ε⁻¹ ^ (n + 1)),
                ← Real.rpow_add (by linarith : 0 < y)]
              have hexp : ε * ((n + 1 : ℕ) : ℝ) + (-s.re - 1) = -(s.re + 1) / 2 := by
                dsimp [ε]; push_cast; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring
              rw [hexp]; ring
      have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd
        ((hint_log_Ioi (n + 1)).add ((hint_log_Ioi n).const_mul _)) hlim
      have hG1 : G 1 = 0 := by simp [G]
      rw [hG1, zero_sub, neg_zero,
        integral_add (hint_log_Ioi (n + 1)) ((hint_log_Ioi n).const_mul _),
        integral_const_mul, ih] at hftc
      rw [Nat.factorial_succ]; push_cast at hftc ⊢
      field_simp [(by linarith : s.re + 1 ≠ 0)] at hftc ⊢
      ring_nf at hftc ⊢; linarith
  have hiter_bd (n : ℕ) {y : ℝ} (hy : 1 ≤ y) :
      ‖iteratedVolterraKernel n y * (y : ℂ) ^ (-s - 1)‖ ≤
        (2 ^ (n + 1) / (n.factorial : ℝ)) * (Real.log y ^ n * y ^ (-s.re - 2)) := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
      show (-s - 1).re = -s.re - 1 by simp]
    refine (mul_le_mul_of_nonneg_right (norm_iteratedVolterraKernel_le n hy)
      (Real.rpow_nonneg (by linarith) _)).trans_eq ?_
    have hpow : y⁻¹ * y ^ (-s.re - 1) = y ^ (-s.re - 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add (by linarith)]; congr 1; ring
    calc 2 ^ (n + 1) * Real.log y ^ n / ((n.factorial : ℝ) * y) * y ^ (-s.re - 1)
        = (2 ^ (n + 1) / (n.factorial : ℝ)) * (Real.log y ^ n * (y⁻¹ * y ^ (-s.re - 1))) := by
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), (by linarith : y ≠ 0)]
      _ = (2 ^ (n + 1) / (n.factorial : ℝ)) * (Real.log y ^ n * y ^ (-s.re - 2)) := by rw [hpow]
  have hiter_int (n : ℕ) :
      IntegrableOn (fun y : ℝ ↦ iteratedVolterraKernel n y * (y : ℂ) ^ (-s - 1)) (Set.Ici 1) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact ((hint_log_Ioi n).const_mul (2 ^ (n + 1) / (n.factorial : ℝ))).mono'
      (((continuousOn_iteratedVolterraKernel n |>.mono Set.Ioi_subset_Ici_self).mul
        (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ hy ↦
          Complex.ofReal_mem_slitPlane.mpr (by linarith [Set.mem_Ioi.mp hy]))).aestronglyMeasurable
        measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hy ↦ hiter_bd n (Set.mem_Ioi.mp hy).le)
  have hmc (n : ℕ) : MellinConvergent (iteratedVolterraKernel n) (-s) := by
    have hsupp : Set.EqOn (fun y : ℝ ↦ (y : ℂ) ^ (-s - 1) • iteratedVolterraKernel n y)
        ((Set.Ici (1 : ℝ)).indicator (fun y : ℝ ↦ iteratedVolterraKernel n y * (y : ℂ) ^ (-s - 1)))
        (Set.Ioi 0) := fun y _ ↦ by
      by_cases hy1 : 1 ≤ y
      · simp [Set.mem_Ici.mpr hy1, smul_eq_mul, mul_comm]
      · push Not at hy1; simp [Set.notMem_Ici.mpr hy1, iteratedVolterraKernel_of_lt_one n hy1]
    rw [MellinConvergent, integrableOn_congr_fun hsupp measurableSet_Ioi,
      integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet,
      Set.inter_eq_left.mpr (fun _ hy ↦ Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hy]))]
    exact hiter_int n
  have hmc0 : MellinConvergent volterraKernel (-s) := by
    simpa [iteratedVolterraKernel_zero] using hmc 0
  have hiter_mellin (n : ℕ) :
      halfLineMellin (iteratedVolterraKernel n) s =
        (halfLineMellin volterraKernel s) ^ (n + 1) := by
    induction n with
    | zero => simp [iteratedVolterraKernel_zero]
    | succ n ih =>
      rw [iteratedVolterraKernel_succ,
        halfLineMellin_eq_mellin_neg (fun _ hy ↦ multConv_of_lt_one _ _ hy.2), pow_succ, ← ih]
      have hm_eq : mellin (multConv (iteratedVolterraKernel n) volterraKernel) (-s) =
          mellin (mellinMulConv (iteratedVolterraKernel n) volterraKernel) (-s) := by
        simp only [mellin]; refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_; congr 1
        have hx0 : 0 < x := Set.mem_Ioi.mp hx
        by_cases hx1 : x < 1
        · rw [multConv_of_lt_one _ _ hx1, mellinMulConv_eq_integral]
          refine (integral_eq_zero_of_ae
            (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)).symm
          have ht0 : 0 < t := Set.mem_Ioi.mp ht
          by_cases ht1 : t < 1
          · simp [volterraKernel_of_lt_one ht1]
          · push Not at ht1
            have hxt : x < t := by linarith
            simp [iteratedVolterraKernel_of_lt_one n ((div_lt_one ht0).mpr hxt)]
        · push Not at hx1
          have hsub : Set.Icc (1 : ℝ) x ⊆ Set.Ioi 0 := fun _ ht ↦
            Set.mem_Ioi.mpr (by linarith [(Set.mem_Icc.mp ht).1])
          rw [multConv_eq_setIntegral_Icc hx1, mellinMulConv_eq_integral,
            ← Set.inter_eq_right.mpr hsub]
          rw [← MeasureTheory.setIntegral_indicator measurableSet_Icc]
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          by_cases ht_mem : t ∈ Set.Icc (1 : ℝ) x
          · simp [Set.indicator_of_mem ht_mem, div_eq_mul_inv, mul_comm]
          · simp only [Set.indicator_of_notMem ht_mem, Set.mem_Icc, not_and_or, not_le] at ht_mem ⊢
            rcases ht_mem with ht1 | htx
            · simp [volterraKernel_of_lt_one ht1]
            · simp [iteratedVolterraKernel_of_lt_one n ((div_lt_one (lt_trans hx0 htx)).mpr htx)]
      rw [hm_eq, MeasureTheory.mellin_mellinMulConv (hmc n) hmc0,
        ← halfLineMellin_eq_mellin_neg (fun _ hy ↦ iteratedVolterraKernel_of_lt_one n hy.2),
        ← halfLineMellin_eq_mellin_neg (fun _ hy ↦ volterraKernel_of_lt_one hy.2)]
  let q : ℝ := 2 / (s.re + 1)
  have hq_nn : 0 ≤ q := by dsimp [q]; positivity
  have hq_lt : q < 1 := by dsimp [q]; rw [div_lt_one (by linarith)]; linarith
  have hlint_bd (n : ℕ) : (∫⁻ y in Set.Ici (1 : ℝ),
      ‖(-1 : ℂ) ^ n * iteratedVolterraKernel n y * (y : ℂ) ^ (-s - 1)‖ₑ) ≤
        ENNReal.ofReal (q ^ (n + 1)) := by
    have hint_n : IntegrableOn
        (fun y : ℝ ↦ (-1 : ℂ) ^ n * iteratedVolterraKernel n y * (y : ℂ) ^ (-s - 1))
        (Set.Ici 1) :=
      IntegrableOn.congr_fun ((hiter_int n).const_mul ((-1 : ℂ) ^ n))
        (fun _ _ ↦ by ring) measurableSet_Ici
    have heq_norm (y : ℝ) : ‖(-1 : ℂ) ^ n * iteratedVolterraKernel n y * (y : ℂ) ^ (-s - 1)‖ =
        ‖iteratedVolterraKernel n y * (y : ℂ) ^ (-s - 1)‖ := by
      rw [mul_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hint_n, integral_Ici_eq_integral_Ioi]
    have hle_int : (∫ y in Set.Ioi (1 : ℝ),
        ‖(-1 : ℂ) ^ n * iteratedVolterraKernel n y * (y : ℂ) ^ (-s - 1)‖) ≤
        (2 ^ (n + 1) / (n.factorial : ℝ)) *
          ∫ y in Set.Ioi (1 : ℝ), Real.log y ^ n * y ^ (-s.re - 2) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (IntegrableOn.mono_set hint_n.norm Set.Ioi_subset_Ici_self)
        ((hint_log_Ioi n).const_mul _) measurableSet_Ioi fun y hy ↦ ?_
      rw [heq_norm]; exact hiter_bd n (Set.mem_Ioi.mp hy).le
    refine ENNReal.ofReal_le_ofReal (hle_int.trans_eq ?_)
    rw [hlog_pow n]; simp only [q, div_pow]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), (by linarith : s.re + 1 ≠ 0)]
  have hq_summ := (summable_geometric_of_lt_one hq_nn hq_lt).comp_injective (add_left_injective 1)
  have hsum_top : (∑' n : ℕ, ∫⁻ y in Set.Ici (1 : ℝ),
      ‖(-1 : ℂ) ^ n * iteratedVolterraKernel n y * (y : ℂ) ^ (-s - 1)‖ₑ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((tsum_le_tsum hlint_bd).trans_eq
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg hq_nn _) hq_summ).symm)
  have hmeas_term (n : ℕ) : AEStronglyMeasurable
      (fun y : ℝ ↦ (-1 : ℂ) ^ n * iteratedVolterraKernel n y * (y : ℂ) ^ (-s - 1))
      (volume.restrict (Set.Ici 1)) :=
    (((continuousOn_iteratedVolterraKernel n).const_mul ((-1 : ℂ) ^ n)).mul
      (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ hy ↦
        Complex.ofReal_mem_slitPlane.mpr (by linarith [Set.mem_Ici.mp hy]))).aestronglyMeasurable
      measurableSet_Ici
  have hcongr_R : Set.EqOn (fun y : ℝ ↦ volterraResolvent y * (y : ℂ) ^ (-s - 1))
      (fun y : ℝ ↦ ∑' n : ℕ, (-1 : ℂ) ^ n * iteratedVolterraKernel n y * (y : ℂ) ^ (-s - 1))
      (Set.Ici 1) := fun y hy ↦ by dsimp only; rw [volterraResolvent_of_one_le hy, ← tsum_mul_right]
  rw [halfLineMellin_def, setIntegral_congr_fun measurableSet_Ici hcongr_R,
    MeasureTheory.integral_tsum hmeas_term hsum_top]
  have hterm_val (n : ℕ) :
      (∫ y in Set.Ici (1 : ℝ), (-1 : ℂ) ^ n * iteratedVolterraKernel n y * (y : ℂ) ^ (-s - 1)) =
        (-1 : ℂ) ^ n * (halfLineMellin volterraKernel s) ^ (n + 1) := by
    rw [show (fun y : ℝ ↦ (-1 : ℂ) ^ n * iteratedVolterraKernel n y * (y : ℂ) ^ (-s - 1)) =
        fun y : ℝ ↦ (-1 : ℂ) ^ n * (iteratedVolterraKernel n y * (y : ℂ) ^ (-s - 1)) by ext; ring,
      integral_const_mul, ← halfLineMellin_def, hiter_mellin n]
  simp_rw [hterm_val]
  let w : ℂ := halfLineMellin volterraKernel s
  have hw_norm : ‖w‖ < 1 := by
    have h0 := hlint_bd 0
    simp only [pow_zero, one_mul] at h0
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hiter_int 0),
      ENNReal.ofReal_le_ofReal_iff (pow_nonneg hq_nn 1)] at h0
    dsimp only [w]; rw [halfLineMellin_def, ← iteratedVolterraKernel_zero]
    exact ((norm_integral_le_integral_norm _).trans (h0.trans_eq (by simp))).trans_lt hq_lt
  have hgeom : ∑' n : ℕ, (-1 : ℂ) ^ n * w ^ (n + 1) = w / (1 + w) := by
    rw [show (fun n : ℕ ↦ (-1 : ℂ) ^ n * w ^ (n + 1)) = fun n : ℕ ↦ w * (-w) ^ n by
        ext n; rw [neg_pow, pow_succ]; ring,
      tsum_mul_left, tsum_geometric_of_norm_lt_one (by simpa using hw_norm)]; ring
  rw [hgeom]; dsimp only [w]; rw [halfLineMellin_volterraKernel_eq hs0]
  have h1w : 1 + (orthorecursiveMellin (-s) - 1) ≠ 0 := fun h ↦ by
    have : ‖w‖ = 1 := by
      have hw1 : w = -1 := by
        rw [show w = orthorecursiveMellin (-s) - 1 from halfLineMellin_volterraKernel_eq hs0]
        linear_combination h
      rw [hw1, norm_neg, norm_one]
    linarith
  have hg_ne : orthorecursiveMellin (-s) ≠ 0 := fun h ↦ by
    rw [h, add_sub_cancel] at h1w; exact h1w rfl
  field_simp [hg_ne]; ring

/-- Global meromorphicity of `\widetilde{R}(s) = 1 - 1 / g^*(-s)` on all of `ℂ`. -/
theorem meromorphicOn_one_sub_inv_orthorecursiveMellin_neg :
    MeromorphicOn (fun s : ℂ ↦ 1 - 1 / orthorecursiveMellin (-s)) Set.univ := fun s _ ↦
  analyticAt_const.meromorphicAt.sub
    (analyticAt_const.meromorphicAt.div
      ((meromorphicNFOn_orthorecursiveMellin
        (Set.mem_univ (-s))).meromorphicAt.comp_analyticAt analyticAt_id.neg))

end Papers.arxiv_2505_09645
