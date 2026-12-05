module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinxiang Wang, "Existence, uniqueness, and
   approximability of solutions to the classical Melan equation in suspension bridges",
   arXiv:2512.24915, https://arxiv.org/abs/2512.24915. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24915.MonotoneIteration

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Lipschitz Stability, Compactness, and Schauder Fixed-Point Existence in `[α, β]`

This module establishes under standard Lean axioms spatial Lipschitz continuity and `L¹[0, L]`
stability bounds for the Green integral operators and the linearized analytical solution operator
`lessStiffAnalyticSol`, proves relative compactness via the Arzelà–Ascoli theorem on
`C([0, L], ℝ) × C([0, L], ℝ)`, and applies the Schauder fixed-point theorem to deduce existence of
strong solutions to the normalized classical Melan boundary value problem inside `[α, β]`.

## Main declarations

* `Papers.arxiv_2512_24915.abs_greenMOp_sub_le`: spatial Lipschitz estimate on `[0, L]` for
  `greenMOp M L f`.
* `Papers.arxiv_2512_24915.abs_lessStiffAnalyticSol_sub_le`,
  `Papers.arxiv_2512_24915.abs_deriv2_lessStiffAnalyticSol_sub_le`: uniform stability of
  `lessStiffAnalyticSol` and its second derivative with respect to the `L¹[0, L]` norm of the load.
* `Papers.arxiv_2512_24915.abs_lessStiffAnalyticSol_lip_step`,
  `Papers.arxiv_2512_24915.abs_deriv2_lessStiffAnalyticSol_lip_step`: spatial Lipschitz bounds
  on `[0, L]` for `lessStiffAnalyticSol M N L f` and its second derivative.
* `Papers.arxiv_2512_24915.exists_sol_inOrderSector_schauder`: Schauder fixed-point existence of
  a strong `W^{4,1}[0, L]` solution to `(4.1), (1.2)` in the order sector `[α, β]`.

## Source correspondence

* Jinxiang Wang, *Existence, uniqueness, and approximability of solutions to the classical Melan
  equation in suspension bridges*, `arXiv:2512.24915v1`, Section 4, first half of the proof of
  Theorem 4.1 (`(4.9)`–`(4.13)` and Schauder fixed-point step, lines 835–868).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff ENNReal Interval NNReal Topology

namespace Papers.arxiv_2512_24915

/-! ### Section 5: Lipschitz Bounds, Stability Estimates, and Schauder Existence -/

section LipschitzStabilityAndSchauder

private lemma one_add_mul_melanZeta_pos_of_nonneg {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hN0 : 0 ≤ N) :
    0 < 1 + N * melanZeta M L := by
  linarith [mul_nonneg hN0 (melanZeta_pos hM hL).le]

private lemma abs_green0_sub_le {L s : ℝ} (hL : 0 < L) (x y : ℝ) (hs : s ∈ Icc 0 L) :
    |green0 L x s - green0 L y s| ≤ |x - y| := by
  let g : ℝ → ℝ := fun t ↦ green0 L t s
  have hg_cont : Continuous g :=
    (continuous_uncurry_green0 L).comp (Continuous.prodMk_left s)
  have hseg : ∀ {a b : ℝ}, a ≤ b →
      (b ≤ s ∨ s ≤ a) → |g b - g a| ≤ b - a := by
    intro a b hab hside
    have hdiff : ∀ t ∈ Ico a b, HasDerivWithinAt g (if t < s then (L - s) / L else -s / L)
        (Ici t) t := fun t ht ↦ by
      rcases hside with hbs | hsa
      · have hts : t < s := ht.2.trans_le hbs
        have hloc : g =ᶠ[𝓝 t] fun u ↦ u * (L - s) / L := by
          filter_upwards [Iio_mem_nhds hts] with u hu
          simp only [g, green0_def, ite_eq_right_iff.mpr fun h ↦ absurd hu (not_lt.mpr h)]
        have hd : HasDerivAt (fun u ↦ u * (L - s) / L) ((L - s) / L) t := by
          simpa using ((hasDerivAt_id t).mul_const (L - s)).div_const L
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hts h]
        exact (hd.congr_of_eventuallyEq hloc).hasDerivWithinAt
      · have hst : s ≤ t := hsa.trans ht.1
        have hloc_r : g =ᶠ[𝓝[Ici t] t] fun u ↦ s * (L - u) / L := by
          filter_upwards [self_mem_nhdsWithin] with u hu
          have hsu : s ≤ u := hst.trans hu
          simp only [g, green0_def, ite_eq_left_iff.mpr fun h ↦ absurd hsu h]
        have hd : HasDerivAt (fun u ↦ s * (L - u) / L) (-s / L) t := by
          have hd0 := (((hasDerivAt_id t).const_sub L).const_mul s).div_const L
          exact hd0.congr_deriv (by ring)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hst)]
        exact hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hloc_r (le_refl t)
    have hbd : ∀ t ∈ Ico a b, ‖if t < s then (L - s) / L else -s / L‖ ≤ (1 : ℝ) := fun t _ ↦ by
      split_ifs
      · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_pos hL]
        exact div_le_one_of_le₀ (by linarith [hs.1]) hL.le
      · rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hs.1, abs_of_pos hL]
        exact div_le_one_of_le₀ hs.2 hL.le
    have hres := norm_image_sub_le_of_norm_deriv_right_le_segment hg_cont.continuousOn hdiff hbd
      b (right_mem_Icc.mpr hab)
    simpa only [Real.norm_eq_abs, one_mul] using hres
  have hxy_le : ∀ {a b : ℝ}, a ≤ b → |g b - g a| ≤ b - a := by
    intro a b hab
    rcases le_total s a with hsa | has
    · exact hseg hab (Or.inr hsa)
    · rcases le_total b s with hbs | hsb
      · exact hseg hab (Or.inl hbs)
      · have h1 := hseg has (Or.inl le_rfl)
        have h2 := hseg hsb (Or.inr le_rfl)
        have htri : |g b - g a| ≤ |g b - g s| + |g s - g a| := by
          simpa [sub_eq_add_neg, add_assoc] using abs_sub_le (g b) (g s) (g a)
        linarith
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (green0 L x s), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hxy_le hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hxy_le hyx

private lemma abs_greenM_sub_le {M L x y s : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) (hs : s ∈ Icc 0 L) :
    |greenM M L x s - greenM M L y s| ≤ Real.cosh (√M * L) * |x - y| := by
  have hμ : 0 < √M := Real.sqrt_pos.mpr hM
  have hshL : 0 < Real.sinh (√M * L) := Real.sinh_pos_iff.mpr (mul_pos hμ hL)
  let g : ℝ → ℝ := fun t ↦ greenM M L t s
  have hg_cont : Continuous g :=
    (continuous_uncurry_greenM M L).comp (Continuous.prodMk_left s)
  have hbd_val : ∀ t ∈ Icc 0 L,
      ‖if t < s then Real.cosh (√M * t) * Real.sinh (√M * (L - s)) / Real.sinh (√M * L)
        else -(Real.sinh (√M * s) * Real.cosh (√M * (L - t))) / Real.sinh (√M * L)‖ ≤
        Real.cosh (√M * L) := fun t ht ↦ by
    split_ifs
    · have hch_le : Real.cosh (√M * t) ≤ Real.cosh (√M * L) := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hμ.le ht.1),
          abs_of_nonneg (mul_nonneg hμ.le hL.le)]
        exact mul_le_mul_of_nonneg_left ht.2 hμ.le
      have hsh_le : Real.sinh (√M * (L - s)) ≤ Real.sinh (√M * L) :=
        Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hμ.le)
      have hsh_nn : 0 ≤ Real.sinh (√M * (L - s)) :=
        Real.sinh_nonneg_iff.mpr (mul_nonneg hμ.le (sub_nonneg.mpr hs.2))
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ hshL]
      exact mul_le_mul hch_le hsh_le hsh_nn (Real.cosh_pos _).le
    · have hch_le : Real.cosh (√M * (L - t)) ≤ Real.cosh (√M * L) := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hμ.le (sub_nonneg.mpr ht.2)),
          abs_of_nonneg (mul_nonneg hμ.le hL.le)]
        exact mul_le_mul_of_nonneg_left (by linarith [ht.1]) hμ.le
      have hsh_le : Real.sinh (√M * s) ≤ Real.sinh (√M * L) :=
        Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hs.2 hμ.le)
      have hsh_nn : 0 ≤ Real.sinh (√M * s) :=
        Real.sinh_nonneg_iff.mpr (mul_nonneg hμ.le hs.1)
      have hnum_nn : 0 ≤ Real.sinh (√M * s) * Real.cosh (√M * (L - t)) :=
        mul_nonneg hsh_nn (Real.cosh_pos _).le
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hnum_nn,
        abs_of_pos hshL, div_le_iff₀ hshL]
      calc Real.sinh (√M * s) * Real.cosh (√M * (L - t))
          ≤ Real.sinh (√M * L) * Real.cosh (√M * L) :=
            mul_le_mul hsh_le hch_le (Real.cosh_pos _).le hshL.le
        _ = Real.cosh (√M * L) * Real.sinh (√M * L) := mul_comm _ _
  have hseg : ∀ {a b : ℝ}, a ≤ b → a ∈ Icc 0 L → b ∈ Icc 0 L →
      (b ≤ s ∨ s ≤ a) → |g b - g a| ≤ Real.cosh (√M * L) * (b - a) := by
    intro a b hab ha hb hside
    have hdiff : ∀ t ∈ Ico a b, HasDerivWithinAt g
        (if t < s then Real.cosh (√M * t) * Real.sinh (√M * (L - s)) / Real.sinh (√M * L)
          else -(Real.sinh (√M * s) * Real.cosh (√M * (L - t))) / Real.sinh (√M * L))
        (Ici t) t := fun t ht ↦ by
      rcases hside with hbs | hsa
      · have hts : t < s := ht.2.trans_le hbs
        have hloc : g =ᶠ[𝓝 t] fun u ↦ Real.sinh (√M * u) * Real.sinh (√M * (L - s)) /
            (√M * Real.sinh (√M * L)) := by
          filter_upwards [Iio_mem_nhds hts] with u hu
          have hus : u ≤ s := hu.le
          simp only [g, greenM_def, ite_eq_left_iff.mpr fun h ↦ absurd hus h]
        have hd : HasDerivAt (fun u ↦ Real.sinh (√M * u) * Real.sinh (√M * (L - s)) /
            (√M * Real.sinh (√M * L)))
            (Real.cosh (√M * t) * Real.sinh (√M * (L - s)) / Real.sinh (√M * L)) t := by
          have hd0 := ((((hasDerivAt_id t).const_mul (√M)).sinh).mul_const
            (Real.sinh (√M * (L - s)))).div_const (√M * Real.sinh (√M * L))
          refine hd0.congr_deriv ?_
          simp only [id_eq]
          field_simp [hμ.ne', hshL.ne']
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hts h]
        exact (hd.congr_of_eventuallyEq hloc).hasDerivWithinAt
      · have hst : s ≤ t := hsa.trans ht.1
        have hloc_r : g =ᶠ[𝓝[Ici t] t] fun u ↦ Real.sinh (√M * s) * Real.sinh (√M * (L - u)) /
            (√M * Real.sinh (√M * L)) := by
          filter_upwards [self_mem_nhdsWithin] with u hu
          rcases eq_or_lt_of_le (hst.trans hu) with rfl | hsu
          · simp only [g, greenM_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
          · simp only [g, greenM_def, ite_eq_right_iff.mpr fun h ↦ absurd hsu (not_lt.mpr h)]
        have hd : HasDerivAt (fun u ↦ Real.sinh (√M * s) * Real.sinh (√M * (L - u)) /
            (√M * Real.sinh (√M * L)))
            (-(Real.sinh (√M * s) * Real.cosh (√M * (L - t))) / Real.sinh (√M * L)) t := by
          have hd0 := (((((hasDerivAt_id t).const_sub L).const_mul (√M)).sinh).const_mul
            (Real.sinh (√M * s))).div_const (√M * Real.sinh (√M * L))
          refine hd0.congr_deriv ?_
          simp only [id_eq]
          field_simp [hμ.ne', hshL.ne']
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hst)]
        exact hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hloc_r (le_refl t)
    have hbd : ∀ t ∈ Ico a b,
        ‖if t < s then Real.cosh (√M * t) * Real.sinh (√M * (L - s)) / Real.sinh (√M * L)
          else -(Real.sinh (√M * s) * Real.cosh (√M * (L - t))) / Real.sinh (√M * L)‖ ≤
          Real.cosh (√M * L) := fun t ht ↦ hbd_val t ⟨ha.1.trans ht.1, ht.2.le.trans hb.2⟩
    have hres := norm_image_sub_le_of_norm_deriv_right_le_segment hg_cont.continuousOn hdiff hbd
      b (right_mem_Icc.mpr hab)
    simpa only [Real.norm_eq_abs] using hres
  have hxy_le : ∀ {a b : ℝ}, a ≤ b → a ∈ Icc 0 L → b ∈ Icc 0 L →
      |g b - g a| ≤ Real.cosh (√M * L) * (b - a) := by
    intro a b hab ha hb
    rcases le_total s a with hsa | has
    · exact hseg hab ha hb (Or.inr hsa)
    · rcases le_total b s with hbs | hsb
      · exact hseg hab ha hb (Or.inl hbs)
      · have h1 := hseg has ha hs (Or.inl le_rfl)
        have h2 := hseg hsb hs hb (Or.inr le_rfl)
        have htri : |g b - g a| ≤ |g b - g s| + |g s - g a| := by
          simpa [sub_eq_add_neg, add_assoc] using abs_sub_le (g b) (g s) (g a)
        linarith
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (greenM M L x s), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hxy_le hxy hx hy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hxy_le hyx hy hx

private lemma abs_greenK_sub_le {M L x y s : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) (hs : s ∈ Icc 0 L) :
    |greenK M L x s - greenK M L y s| ≤
      ((1 + Real.cosh (√M * L)) / M) * |x - y| := by
  have h1 := abs_green0_sub_le hL x y hs
  have h2 := abs_greenM_sub_le hM hL hx hy hs
  rw [greenK_eq_sub_div, greenK_eq_sub_div, ← sub_div, abs_div, abs_of_pos hM]
  have htri : |(green0 L x s - green0 L y s) - (greenM M L x s - greenM M L y s)| ≤
      |green0 L x s - green0 L y s| + |greenM M L x s - greenM M L y s| :=
    abs_sub _ _
  have heq : (green0 L x s - greenM M L x s) - (green0 L y s - greenM M L y s) =
      (green0 L x s - green0 L y s) - (greenM M L x s - greenM M L y s) := by ring
  rw [heq]
  calc |green0 L x s - green0 L y s - (greenM M L x s - greenM M L y s)| / M
      ≤ (|green0 L x s - green0 L y s| + |greenM M L x s - greenM M L y s|) / M :=
        div_le_div_of_nonneg_right htri hM.le
    _ ≤ (|x - y| + Real.cosh (√M * L) * |x - y|) / M :=
        div_le_div_of_nonneg_right (add_le_add h1 h2) hM.le
    _ = ((1 + Real.cosh (√M * L)) / M) * |x - y| := by ring

private lemma abs_integral_greenK_right_sub_le {M L x y : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) :
    |(∫ s in 0..L, greenK M L x s) - (∫ s in 0..L, greenK M L y s)| ≤
      (L * (1 + Real.cosh (√M * L)) / M) * |x - y| := by
  have hcx : IntervalIntegrable (greenK M L x) volume 0 L :=
    ((continuous_uncurry_greenK M L).comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
  have hcy : IntervalIntegrable (greenK M L y) volume 0 L :=
    ((continuous_uncurry_greenK M L).comp (Continuous.prodMk_right y)).intervalIntegrable 0 L
  rw [← intervalIntegral.integral_sub hcx hcy]
  calc |∫ s in 0..L, (greenK M L x s - greenK M L y s)|
      ≤ ∫ s in 0..L, |greenK M L x s - greenK M L y s| :=
        intervalIntegral.abs_integral_le_integral_abs hL.le
    _ ≤ ∫ _s in 0..L, ((1 + Real.cosh (√M * L)) / M) * |x - y| := by
        refine intervalIntegral.integral_mono_on hL.le (hcx.sub hcy).abs
          intervalIntegrable_const fun s hs ↦ abs_greenK_sub_le hM hL hx hy hs
    _ = (L * (1 + Real.cosh (√M * L)) / M) * |x - y| := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

private lemma abs_integral_greenM_right_sub_le {M L x y : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) :
    |(∫ s in 0..L, greenM M L x s) - (∫ s in 0..L, greenM M L y s)| ≤
      (L * Real.cosh (√M * L)) * |x - y| := by
  have hcx : IntervalIntegrable (greenM M L x) volume 0 L :=
    ((continuous_uncurry_greenM M L).comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
  have hcy : IntervalIntegrable (greenM M L y) volume 0 L :=
    ((continuous_uncurry_greenM M L).comp (Continuous.prodMk_right y)).intervalIntegrable 0 L
  rw [← intervalIntegral.integral_sub hcx hcy]
  calc |∫ s in 0..L, (greenM M L x s - greenM M L y s)|
      ≤ ∫ s in 0..L, |greenM M L x s - greenM M L y s| :=
        intervalIntegral.abs_integral_le_integral_abs hL.le
    _ ≤ ∫ _s in 0..L, Real.cosh (√M * L) * |x - y| := by
        refine intervalIntegral.integral_mono_on hL.le (hcx.sub hcy).abs
          intervalIntegrable_const fun s hs ↦ abs_greenM_sub_le hM hL hx hy hs
    _ = (L * Real.cosh (√M * L)) * |x - y| := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

/-- Uniform Lipschitz bound on `greenMOp M L f`: for `0 < M`, `0 < L`, `f ∈ L¹[0, L]`, and
`x, y ∈ [0, L]`, `|(G_M f)(x) - (G_M f)(y)| ≤ cosh(√M L) (∫₀^L |f(s)| ds) |x - y|`. -/
theorem abs_greenMOp_sub_le {M L : ℝ} (hM : 0 < M) (hL : 0 < L) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc 0 L)) {x y : ℝ} (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) :
    |greenMOp M L f x - greenMOp M L f y| ≤
      Real.cosh (√M * L) * (∫ s in 0..L, |f s|) * |x - y| := by
  have hfx : IntervalIntegrable (fun s ↦ greenM M L x s * f s) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr
      (hf.continuousOn_mul
        ((continuous_uncurry_greenM M L).comp (Continuous.prodMk_right x)).continuousOn
        isCompact_Icc)
  have hfy : IntervalIntegrable (fun s ↦ greenM M L y s * f s) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr
      (hf.continuousOn_mul
        ((continuous_uncurry_greenM M L).comp (Continuous.prodMk_right y)).continuousOn
        isCompact_Icc)
  have hfa : IntervalIntegrable (fun s ↦ |f s|) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr hf.abs
  rw [greenMOp_apply, greenMOp_apply, ← intervalIntegral.integral_sub hfx hfy]
  calc |∫ s in 0..L, (greenM M L x s * f s - greenM M L y s * f s)|
      ≤ ∫ s in 0..L, |greenM M L x s * f s - greenM M L y s * f s| :=
        intervalIntegral.abs_integral_le_integral_abs hL.le
    _ ≤ ∫ s in 0..L, (Real.cosh (√M * L) * |x - y|) * |f s| := by
        refine intervalIntegral.integral_mono_on hL.le (hfx.sub hfy).abs
          (hfa.const_mul _) fun s hs ↦ ?_
        rw [← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_greenM_sub_le hM hL hx hy hs) (abs_nonneg _)
    _ = Real.cosh (√M * L) * (∫ s in 0..L, |f s|) * |x - y| := by
        rw [intervalIntegral.integral_const_mul]; ring

private lemma abs_greenKOp_sub_le {M L : ℝ} (hM : 0 < M) (hL : 0 < L) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc 0 L)) {x y : ℝ} (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) :
    |greenKOp M L f x - greenKOp M L f y| ≤
      ((1 + Real.cosh (√M * L)) / M) * (∫ s in 0..L, |f s|) * |x - y| := by
  have hfx : IntervalIntegrable (fun s ↦ greenK M L x s * f s) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr
      (hf.continuousOn_mul
        ((continuous_uncurry_greenK M L).comp (Continuous.prodMk_right x)).continuousOn
        isCompact_Icc)
  have hfy : IntervalIntegrable (fun s ↦ greenK M L y s * f s) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr
      (hf.continuousOn_mul
        ((continuous_uncurry_greenK M L).comp (Continuous.prodMk_right y)).continuousOn
        isCompact_Icc)
  have hfa : IntervalIntegrable (fun s ↦ |f s|) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr hf.abs
  rw [greenKOp_apply, greenKOp_apply, ← intervalIntegral.integral_sub hfx hfy]
  calc |∫ s in 0..L, (greenK M L x s * f s - greenK M L y s * f s)|
      ≤ ∫ s in 0..L, |greenK M L x s * f s - greenK M L y s * f s| :=
        intervalIntegral.abs_integral_le_integral_abs hL.le
    _ ≤ ∫ s in 0..L, (((1 + Real.cosh (√M * L)) / M) * |x - y|) * |f s| := by
        refine intervalIntegral.integral_mono_on hL.le (hfx.sub hfy).abs
          (hfa.const_mul _) fun s hs ↦ ?_
        rw [← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_greenK_sub_le hM hL hx hy hs) (abs_nonneg _)
    _ = ((1 + Real.cosh (√M * L)) / M) * (∫ s in 0..L, |f s|) * |x - y| := by
        rw [intervalIntegral.integral_const_mul]; ring

private lemma abs_greenMOp_le {M L : ℝ} (hM : 0 < M) (hL : 0 < L) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc 0 L)) {x : ℝ} (hx : x ∈ Icc 0 L) :
    |greenMOp M L f x| ≤ greenM M L (L / 2) (L / 2) * ∫ s in 0..L, |f s| := by
  have hfx : IntervalIntegrable (fun s ↦ greenM M L x s * f s) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr
      (hf.continuousOn_mul
        ((continuous_uncurry_greenM M L).comp (Continuous.prodMk_right x)).continuousOn
        isCompact_Icc)
  have hfa : IntervalIntegrable (fun s ↦ |f s|) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr hf.abs
  rw [greenMOp_apply]
  calc |∫ s in 0..L, greenM M L x s * f s|
      ≤ ∫ s in 0..L, |greenM M L x s * f s| :=
        intervalIntegral.abs_integral_le_integral_abs hL.le
    _ ≤ ∫ s in 0..L, greenM M L (L / 2) (L / 2) * |f s| := by
        refine intervalIntegral.integral_mono_on hL.le hfx.abs (hfa.const_mul _) fun s hs ↦ ?_
        rw [abs_mul, abs_of_nonneg (greenM_nonneg hL hM hx hs)]
        exact mul_le_mul_of_nonneg_right
          ((greenM_le_diag hL hM hx s).trans (greenM_diag_le_mid hL hM x)) (abs_nonneg _)
    _ = greenM M L (L / 2) (L / 2) * ∫ s in 0..L, |f s| :=
        intervalIntegral.integral_const_mul _ _

private lemma greenK_le_bound {M L x s : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hx : x ∈ Icc 0 L) (hs : s ∈ Icc 0 L) :
    greenK M L x s ≤ L / (4 * M) := by
  have h0 := (green0_le_diag hL hx s).trans (green0_diag_le_mid hL x)
  rw [green0_mid hL] at h0
  have hm := greenM_nonneg hL hM hx hs
  have hnum : green0 L x s - greenM M L x s ≤ L / 4 := by linarith
  rw [greenK_eq_sub_div]
  calc (green0 L x s - greenM M L x s) / M
      ≤ (L / 4) / M := div_le_div_of_nonneg_right hnum hM.le
    _ = L / (4 * M) := by ring

private lemma abs_greenKOp_le_bound {M L : ℝ} (hM : 0 < M) (hL : 0 < L) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc 0 L)) {x : ℝ} (hx : x ∈ Icc 0 L) :
    |greenKOp M L f x| ≤ (L / (4 * M)) * ∫ s in 0..L, |f s| := by
  have hfx : IntervalIntegrable (fun s ↦ greenK M L x s * f s) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr
      (hf.continuousOn_mul
        ((continuous_uncurry_greenK M L).comp (Continuous.prodMk_right x)).continuousOn
        isCompact_Icc)
  have hfa : IntervalIntegrable (fun s ↦ |f s|) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr hf.abs
  rw [greenKOp_apply]
  calc |∫ s in 0..L, greenK M L x s * f s|
      ≤ ∫ s in 0..L, |greenK M L x s * f s| :=
        intervalIntegral.abs_integral_le_integral_abs hL.le
    _ ≤ ∫ s in 0..L, (L / (4 * M)) * |f s| := by
        refine intervalIntegral.integral_mono_on hL.le hfx.abs (hfa.const_mul _) fun s hs ↦ ?_
        rw [abs_mul, abs_of_nonneg (greenK_nonneg hM hL hx hs)]
        exact mul_le_mul_of_nonneg_right (greenK_le_bound hM hL hx hs) (abs_nonneg _)
    _ = (L / (4 * M)) * ∫ s in 0..L, |f s| := intervalIntegral.integral_const_mul _ _

private lemma abs_integral_greenKOp_le {M L : ℝ} (hM : 0 < M) (hL : 0 < L) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc 0 L)) :
    |∫ u in 0..L, greenKOp M L f u| ≤ (L ^ 2 / (4 * M)) * ∫ s in 0..L, |f s| := by
  have hgk_cont : ContinuousOn (greenKOp M L f) (Icc 0 L) :=
    (memW41Icc_iff.mp (inDomainDK_iff.mp (greenKOp_inDomainDK hM hL hf)).1).1.continuousOn
  calc |∫ u in 0..L, greenKOp M L f u|
      ≤ ∫ u in 0..L, |greenKOp M L f u| :=
        intervalIntegral.abs_integral_le_integral_abs hL.le
    _ ≤ ∫ _u in 0..L, (L / (4 * M)) * ∫ s in 0..L, |f s| := by
        refine intervalIntegral.integral_mono_on hL.le
          (hgk_cont.intervalIntegrable_of_Icc hL.le).abs intervalIntegrable_const fun u hu ↦
          abs_greenKOp_le_bound hM hL hf hu
    _ = (L ^ 2 / (4 * M)) * ∫ s in 0..L, |f s| := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

private lemma lessStiffAnalyticSol_sub_eq {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IntegrableOn f₁ (Icc 0 L)) (hf₂ : IntegrableOn f₂ (Icc 0 L)) (x : ℝ) :
    lessStiffAnalyticSol M N L f₁ x - lessStiffAnalyticSol M N L f₂ x =
      lessStiffAnalyticSol M N L (fun s ↦ f₁ s - f₂ s) x := by
  have hgk_sub : ∀ z, greenKOp M L f₁ z - greenKOp M L f₂ z =
      greenKOp M L (fun s ↦ f₁ s - f₂ s) z := fun z ↦ by
    have hg1 : ContinuousOn (fun s ↦ greenK M L z s) (Icc 0 L) :=
      ((continuous_uncurry_greenK M L).comp (Continuous.prodMk_right z)).continuousOn
    have hi1 : IntervalIntegrable (fun s ↦ greenK M L z s * f₁ s) volume 0 L :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr
        (hf₁.continuousOn_mul hg1 isCompact_Icc)
    have hi2 : IntervalIntegrable (fun s ↦ greenK M L z s * f₂ s) volume 0 L :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr
        (hf₂.continuousOn_mul hg1 isCompact_Icc)
    rw [greenKOp_apply, greenKOp_apply, greenKOp_apply, ← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have hgk_int1 : IntervalIntegrable (greenKOp M L f₁) volume 0 L :=
    ((memW41Icc_iff.mp (inDomainDK_iff.mp
      (greenKOp_inDomainDK hM hL hf₁)).1).1.continuousOn).intervalIntegrable_of_Icc hL.le
  have hgk_int2 : IntervalIntegrable (greenKOp M L f₂) volume 0 L :=
    ((memW41Icc_iff.mp (inDomainDK_iff.mp
      (greenKOp_inDomainDK hM hL hf₂)).1).1.continuousOn).intervalIntegrable_of_Icc hL.le
  have hint_sub : (∫ u in 0..L, greenKOp M L f₁ u) - (∫ u in 0..L, greenKOp M L f₂ u) =
      ∫ u in 0..L, greenKOp M L (fun s ↦ f₁ s - f₂ s) u := by
    rw [← intervalIntegral.integral_sub hgk_int1 hgk_int2]
    exact intervalIntegral.integral_congr fun u _ ↦ hgk_sub u
  rw [lessStiffAnalyticSol_apply, lessStiffAnalyticSol_apply, lessStiffAnalyticSol_apply,
    ← hgk_sub x, ← hint_sub]
  ring

/-- Linear stability of `lessStiffAnalyticSol`: for `0 < M`, `0 ≤ N`, `0 < L`, and
`f₁, f₂ ∈ L¹[0, L]`,
`|lessStiffAnalyticSol M N L f₁ x - lessStiffAnalyticSol M N L f₂ x| ≤ C * ∫₀^L |f₁ - f₂|`. -/
theorem abs_lessStiffAnalyticSol_sub_le {M N L : ℝ} (hM : 0 < M) (hN0 : 0 ≤ N) (hL : 0 < L)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IntegrableOn f₁ (Icc 0 L)) (hf₂ : IntegrableOn f₂ (Icc 0 L))
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    |lessStiffAnalyticSol M N L f₁ x - lessStiffAnalyticSol M N L f₂ x| ≤
      (L / (4 * M) + N * (L ^ 2 / (4 * M)) ^ 2) * ∫ s in 0..L, |f₁ s - f₂ s| := by
  have hden_ge : 1 ≤ 1 + N * melanZeta M L := by
    linarith [mul_nonneg hN0 (melanZeta_pos hM hL).le]
  have hf_sub : IntegrableOn (fun s ↦ f₁ s - f₂ s) (Icc 0 L) := hf₁.sub hf₂
  rw [lessStiffAnalyticSol_sub_eq hM hL hf₁ hf₂ x, lessStiffAnalyticSol_apply,
    double_integral_greenK hM hL]
  set I_abs : ℝ := ∫ s in 0..L, |f₁ s - f₂ s|
  have h1 : |greenKOp M L (fun s ↦ f₁ s - f₂ s) x| ≤ (L / (4 * M)) * I_abs :=
    abs_greenKOp_le_bound hM hL hf_sub hx
  have h2 : |∫ u in 0..L, greenKOp M L (fun s ↦ f₁ s - f₂ s) u| ≤ (L ^ 2 / (4 * M)) * I_abs :=
    abs_integral_greenKOp_le hM hL hf_sub
  have h3_nn : 0 ≤ ∫ s in 0..L, greenK M L x s :=
    intervalIntegral.integral_nonneg hL.le fun s hs ↦ greenK_nonneg hM hL hx hs
  have h3_ub : ∫ s in 0..L, greenK M L x s ≤ L ^ 2 / (4 * M) := by
    calc ∫ s in 0..L, greenK M L x s
        ≤ ∫ _s in 0..L, L / (4 * M) := by
          refine intervalIntegral.integral_mono_on hL.le
            (((continuous_uncurry_greenK M L).comp (Continuous.prodMk_right x)).intervalIntegrable
              0 L) intervalIntegrable_const fun s hs ↦ greenK_le_bound hM hL hx hs
      _ = L ^ 2 / (4 * M) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hterm2 : |(N * ∫ s in 0..L, greenK M L x s) / (1 + N * melanZeta M L) *
      ∫ u in 0..L, greenKOp M L (fun s ↦ f₁ s - f₂ s) u| ≤
      N * (L ^ 2 / (4 * M)) ^ 2 * I_abs := by
    rw [abs_mul, abs_div, abs_of_nonneg (mul_nonneg hN0 h3_nn), abs_of_pos (by linarith)]
    calc (N * ∫ s in 0..L, greenK M L x s) / (1 + N * melanZeta M L) *
          |∫ u in 0..L, greenKOp M L (fun s ↦ f₁ s - f₂ s) u|
        ≤ (N * (L ^ 2 / (4 * M))) * ((L ^ 2 / (4 * M)) * I_abs) := by
          refine mul_le_mul ?_ h2 (abs_nonneg _) (by positivity)
          exact (div_le_self (mul_nonneg hN0 h3_nn) hden_ge).trans
            (mul_le_mul_of_nonneg_left h3_ub hN0)
      _ = N * (L ^ 2 / (4 * M)) ^ 2 * I_abs := by ring
  calc |greenKOp M L (fun s ↦ f₁ s - f₂ s) x -
          (N * ∫ s in 0..L, greenK M L x s) / (1 + N * melanZeta M L) *
            ∫ u in 0..L, greenKOp M L (fun s ↦ f₁ s - f₂ s) u|
      ≤ |greenKOp M L (fun s ↦ f₁ s - f₂ s) x| +
          |(N * ∫ s in 0..L, greenK M L x s) / (1 + N * melanZeta M L) *
            ∫ u in 0..L, greenKOp M L (fun s ↦ f₁ s - f₂ s) u| := abs_sub _ _
    _ ≤ (L / (4 * M)) * I_abs + N * (L ^ 2 / (4 * M)) ^ 2 * I_abs := add_le_add h1 hterm2
    _ = (L / (4 * M) + N * (L ^ 2 / (4 * M)) ^ 2) * I_abs := by ring

/-- Second-derivative linear stability of `lessStiffAnalyticSol`: for `0 < M`, `0 ≤ N`, `0 < L`,
and `f₁, f₂ ∈ L¹[0, L]`,
`|(lessStiffAnalyticSol M N L f₁)'' x - (lessStiffAnalyticSol M N L f₂)'' x|`
is bounded by `C₂ * ∫₀^L |f₁ - f₂|`. -/
theorem abs_deriv2_lessStiffAnalyticSol_sub_le {M N L : ℝ} (hM : 0 < M) (hN0 : 0 ≤ N) (hL : 0 < L)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IntegrableOn f₁ (Icc 0 L)) (hf₂ : IntegrableOn f₂ (Icc 0 L))
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    |iteratedDerivWithin 2 (lessStiffAnalyticSol M N L f₁) (Icc 0 L) x -
        iteratedDerivWithin 2 (lessStiffAnalyticSol M N L f₂) (Icc 0 L) x| ≤
      (greenM M L (L / 2) (L / 2) * (1 + N * L * (L ^ 2 / (4 * M)))) *
        ∫ s in 0..L, |f₁ s - f₂ s| := by
  have hden_ge : 1 ≤ 1 + N * melanZeta M L := by
    linarith [mul_nonneg hN0 (melanZeta_pos hM hL).le]
  have hf_sub : IntegrableOn (fun s ↦ f₁ s - f₂ s) (Icc 0 L) := hf₁.sub hf₂
  have hc2_1 : ContDiffOn ℝ 2 (lessStiffAnalyticSol M N L f₁) (Icc 0 L) :=
    (inDomainDK_iff.mp (lessStiffAnalyticSol_inDomainDK hM hL hf₁)).1.contDiffOn_two
  have hc2_2 : ContDiffOn ℝ 2 (lessStiffAnalyticSol M N L f₂) (Icc 0 L) :=
    (inDomainDK_iff.mp (lessStiffAnalyticSol_inDomainDK hM hL hf₂)).1.contDiffOn_two
  have heq : EqOn (fun t ↦ lessStiffAnalyticSol M N L f₁ t - lessStiffAnalyticSol M N L f₂ t)
      (lessStiffAnalyticSol M N L (fun s ↦ f₁ s - f₂ s)) (Icc 0 L) :=
    fun t _ ↦ lessStiffAnalyticSol_sub_eq hM hL hf₁ hf₂ t
  rw [← iteratedDerivWithin_sub_Icc hL hc2_1 hc2_2 hx, iteratedDerivWithin_congr heq hx,
    iteratedDerivWithin_two_lessStiffAnalyticSol hM hL hf_sub hx, double_integral_greenK hM hL]
  set I_abs : ℝ := ∫ s in 0..L, |f₁ s - f₂ s|
  have hgm_mid_nn : 0 ≤ greenM M L (L / 2) (L / 2) :=
    greenM_nonneg hL hM ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have h1 : |-greenMOp M L (fun s ↦ f₁ s - f₂ s) x| ≤ greenM M L (L / 2) (L / 2) * I_abs := by
    rw [abs_neg]; exact abs_greenMOp_le hM hL hf_sub hx
  have h2 : |∫ u in 0..L, greenKOp M L (fun s ↦ f₁ s - f₂ s) u| ≤ (L ^ 2 / (4 * M)) * I_abs :=
    abs_integral_greenKOp_le hM hL hf_sub
  have h3_nn : 0 ≤ ∫ s in 0..L, greenM M L x s :=
    intervalIntegral.integral_nonneg hL.le fun s hs ↦ greenM_nonneg hL hM hx hs
  have h3_ub : ∫ s in 0..L, greenM M L x s ≤ L * greenM M L (L / 2) (L / 2) := by
    calc ∫ s in 0..L, greenM M L x s
        ≤ ∫ _s in 0..L, greenM M L (L / 2) (L / 2) := by
          refine intervalIntegral.integral_mono hL.le
            (((continuous_uncurry_greenM M L).comp (Continuous.prodMk_right x)).intervalIntegrable
              0 L) intervalIntegrable_const fun s ↦
            (greenM_le_diag hL hM hx s).trans (greenM_diag_le_mid hL hM x)
      _ = L * greenM M L (L / 2) (L / 2) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hterm2 : |(N * ∫ u in 0..L, greenKOp M L (fun s ↦ f₁ s - f₂ s) u) /
      (1 + N * melanZeta M L) * (∫ s in 0..L, greenM M L x s)| ≤
      N * L * (L ^ 2 / (4 * M)) * greenM M L (L / 2) (L / 2) * I_abs := by
    rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hN0,
      abs_of_pos (one_add_mul_melanZeta_pos_of_nonneg hM hL hN0), abs_of_nonneg h3_nn]
    calc N * |∫ u in 0..L, greenKOp M L (fun s ↦ f₁ s - f₂ s) u| / (1 + N * melanZeta M L) *
          ∫ s in 0..L, greenM M L x s
        ≤ (N * ((L ^ 2 / (4 * M)) * I_abs)) * (L * greenM M L (L / 2) (L / 2)) := by
          refine mul_le_mul ?_ h3_ub h3_nn ?_
          · exact (div_le_self (mul_nonneg hN0 (abs_nonneg _)) hden_ge).trans
              (mul_le_mul_of_nonneg_left h2 hN0)
          · have hI_nn : 0 ≤ I_abs :=
              intervalIntegral.integral_nonneg hL.le fun _ _ ↦ abs_nonneg _
            positivity
      _ = N * L * (L ^ 2 / (4 * M)) * greenM M L (L / 2) (L / 2) * I_abs := by ring
  calc |-greenMOp M L (fun s ↦ f₁ s - f₂ s) x +
          (N * ∫ u in 0..L, greenKOp M L (fun s ↦ f₁ s - f₂ s) u) /
            (1 + N * melanZeta M L) * (∫ s in 0..L, greenM M L x s)|
      ≤ |-greenMOp M L (fun s ↦ f₁ s - f₂ s) x| +
          |(N * ∫ u in 0..L, greenKOp M L (fun s ↦ f₁ s - f₂ s) u) /
            (1 + N * melanZeta M L) * (∫ s in 0..L, greenM M L x s)| := abs_add_le _ _
    _ ≤ greenM M L (L / 2) (L / 2) * I_abs +
          N * L * (L ^ 2 / (4 * M)) * greenM M L (L / 2) (L / 2) * I_abs := add_le_add h1 hterm2
    _ = (greenM M L (L / 2) (L / 2) * (1 + N * L * (L ^ 2 / (4 * M)))) * I_abs := by ring

/-- Spatial Lipschitz bound on `[0, L]` for `lessStiffAnalyticSol M N L f` in terms of
`∫₀^L |f(s)| ds` (`0 < M`, `0 ≤ N`, `0 < L`). -/
theorem abs_lessStiffAnalyticSol_lip_step {M N L : ℝ} (hM : 0 < M) (hN0 : 0 ≤ N) (hL : 0 < L)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 L)) {x y : ℝ} (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) :
    |lessStiffAnalyticSol M N L f x - lessStiffAnalyticSol M N L f y| ≤
      (((1 + Real.cosh (√M * L)) / M) * (1 + N * L * (L ^ 2 / (4 * M)))) *
        (∫ s in 0..L, |f s|) * |x - y| := by
  have hden_ge : 1 ≤ 1 + N * melanZeta M L := by
    linarith [mul_nonneg hN0 (melanZeta_pos hM hL).le]
  set I_abs : ℝ := ∫ s in 0..L, |f s|
  have hI_nn : 0 ≤ I_abs := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ abs_nonneg _
  rw [lessStiffAnalyticSol_apply, lessStiffAnalyticSol_apply, double_integral_greenK hM hL]
  set c : ℝ := (N * ∫ u in 0..L, greenKOp M L f u) / (1 + N * melanZeta M L)
  have hc_le : |c| ≤ N * (L ^ 2 / (4 * M)) * I_abs := by
    dsimp only [c]
    rw [abs_div, abs_mul, abs_of_nonneg hN0,
      abs_of_pos (one_add_mul_melanZeta_pos_of_nonneg hM hL hN0)]
    calc N * |∫ u in 0..L, greenKOp M L f u| / (1 + N * melanZeta M L)
        ≤ N * ((L ^ 2 / (4 * M)) * I_abs) :=
          (div_le_self (mul_nonneg hN0 (abs_nonneg _)) hden_ge).trans
            (mul_le_mul_of_nonneg_left (abs_integral_greenKOp_le hM hL hf) hN0)
      _ = N * (L ^ 2 / (4 * M)) * I_abs := by ring
  have heq : (greenKOp M L f x - (N * ∫ s in 0..L, greenK M L x s) / (1 + N * melanZeta M L) *
        ∫ u in 0..L, greenKOp M L f u) -
      (greenKOp M L f y - (N * ∫ s in 0..L, greenK M L y s) / (1 + N * melanZeta M L) *
        ∫ u in 0..L, greenKOp M L f u) =
      (greenKOp M L f x - greenKOp M L f y) -
        c * ((∫ s in 0..L, greenK M L x s) - (∫ s in 0..L, greenK M L y s)) := by
    dsimp only [c]; ring
  rw [heq]
  have h1 := abs_greenKOp_sub_le hM hL hf hx hy
  have h2 := abs_integral_greenK_right_sub_le hM hL hx hy
  calc |(greenKOp M L f x - greenKOp M L f y) -
          c * ((∫ s in 0..L, greenK M L x s) - (∫ s in 0..L, greenK M L y s))|
      ≤ |greenKOp M L f x - greenKOp M L f y| +
          |c * ((∫ s in 0..L, greenK M L x s) - (∫ s in 0..L, greenK M L y s))| := abs_sub _ _
    _ ≤ ((1 + Real.cosh (√M * L)) / M) * I_abs * |x - y| +
          (N * (L ^ 2 / (4 * M)) * I_abs) * ((L * (1 + Real.cosh (√M * L)) / M) * |x - y|) := by
        refine add_le_add h1 ?_
        rw [abs_mul]
        exact mul_le_mul hc_le h2 (abs_nonneg _) (by positivity)
    _ = (((1 + Real.cosh (√M * L)) / M) * (1 + N * L * (L ^ 2 / (4 * M)))) * I_abs * |x - y| := by
        ring

/-- Spatial Lipschitz bound on `[0, L]` for `(lessStiffAnalyticSol M N L f)''` in terms of
`∫₀^L |f(s)| ds` (`0 < M`, `0 ≤ N`, `0 < L`). -/
theorem abs_deriv2_lessStiffAnalyticSol_lip_step {M N L : ℝ} (hM : 0 < M) (hN0 : 0 ≤ N)
    (hL : 0 < L) {f : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 L))
    {x y : ℝ} (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) :
    |iteratedDerivWithin 2 (lessStiffAnalyticSol M N L f) (Icc 0 L) x -
        iteratedDerivWithin 2 (lessStiffAnalyticSol M N L f) (Icc 0 L) y| ≤
      (Real.cosh (√M * L) * (1 + N * L * (L ^ 2 / (4 * M)))) *
        (∫ s in 0..L, |f s|) * |x - y| := by
  have hden_ge : 1 ≤ 1 + N * melanZeta M L := by
    linarith [mul_nonneg hN0 (melanZeta_pos hM hL).le]
  set I_abs : ℝ := ∫ s in 0..L, |f s|
  have hI_nn : 0 ≤ I_abs := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ abs_nonneg _
  rw [iteratedDerivWithin_two_lessStiffAnalyticSol hM hL hf hx,
    iteratedDerivWithin_two_lessStiffAnalyticSol hM hL hf hy, double_integral_greenK hM hL]
  set c : ℝ := (N * ∫ u in 0..L, greenKOp M L f u) / (1 + N * melanZeta M L)
  have hc_le : |c| ≤ N * (L ^ 2 / (4 * M)) * I_abs := by
    dsimp only [c]
    rw [abs_div, abs_mul, abs_of_nonneg hN0,
      abs_of_pos (one_add_mul_melanZeta_pos_of_nonneg hM hL hN0)]
    calc N * |∫ u in 0..L, greenKOp M L f u| / (1 + N * melanZeta M L)
        ≤ N * ((L ^ 2 / (4 * M)) * I_abs) :=
          (div_le_self (mul_nonneg hN0 (abs_nonneg _)) hden_ge).trans
            (mul_le_mul_of_nonneg_left (abs_integral_greenKOp_le hM hL hf) hN0)
      _ = N * (L ^ 2 / (4 * M)) * I_abs := by ring
  have heq : (-greenMOp M L f x + c * ∫ s in 0..L, greenM M L x s) -
      (-greenMOp M L f y + c * ∫ s in 0..L, greenM M L y s) =
      -(greenMOp M L f x - greenMOp M L f y) +
        c * ((∫ s in 0..L, greenM M L x s) - (∫ s in 0..L, greenM M L y s)) := by ring
  rw [heq]
  have h1 := abs_greenMOp_sub_le hM hL hf hx hy
  have h2 := abs_integral_greenM_right_sub_le hM hL hx hy
  calc |-(greenMOp M L f x - greenMOp M L f y) +
          c * ((∫ s in 0..L, greenM M L x s) - (∫ s in 0..L, greenM M L y s))|
      ≤ |-(greenMOp M L f x - greenMOp M L f y)| +
          |c * ((∫ s in 0..L, greenM M L x s) - (∫ s in 0..L, greenM M L y s))| := abs_add_le _ _
    _ ≤ Real.cosh (√M * L) * I_abs * |x - y| +
          (N * (L ^ 2 / (4 * M)) * I_abs) * ((L * Real.cosh (√M * L)) * |x - y|) := by
        rw [abs_neg]
        refine add_le_add h1 ?_
        rw [abs_mul]
        exact mul_le_mul hc_le h2 (abs_nonneg _) (by positivity)
    _ = (Real.cosh (√M * L) * (1 + N * L * (L ^ 2 / (4 * M)))) * I_abs * |x - y| := by ring

private lemma isCompact_closure_of_bounded_lipschitz {L B K : ℝ}
    {S : Set C(Icc (0 : ℝ) L, ℝ)}
    (hbdd : ∀ g ∈ S, ∀ z : Icc (0 : ℝ) L, |g z| ≤ B)
    (hlip : ∀ g ∈ S, ∀ z₁ z₂ : Icc (0 : ℝ) L, |g z₁ - g z₂| ≤ K * |(z₁ : ℝ) - z₂|) :
    IsCompact (closure S) := by
  let e : C(Icc (0 : ℝ) L, ℝ) ≃ᵢ BoundedContinuousFunction (Icc (0 : ℝ) L) ℝ :=
    ContinuousMap.isometryEquivBoundedOfCompact (Icc (0 : ℝ) L) ℝ
  let A : Set (BoundedContinuousFunction (Icc (0 : ℝ) L) ℝ) := e '' S
  have hin : ∀ (f : BoundedContinuousFunction (Icc (0 : ℝ) L) ℝ) (z : Icc (0 : ℝ) L),
      f ∈ A → f z ∈ Icc (-B) B := by
    rintro f z ⟨g, hgS, rfl⟩
    exact abs_le.mp (by simpa [e] using hbdd g hgS z)
  have hequi : Equicontinuous ((↑) : A → Icc (0 : ℝ) L → ℝ) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun r ↦ K * r) ?_ _ fun z₁ z₂ f ↦ ?_
    · have hc : Continuous (fun r : ℝ ↦ K * r) := continuous_const.mul continuous_id
      simpa only [mul_zero] using hc.tendsto (0 : ℝ)
    · obtain ⟨g, hgS, hfg⟩ := f.2
      have hfval : ∀ z, (f.1 : Icc (0 : ℝ) L → ℝ) z = g z := fun z ↦ by rw [← hfg]; rfl
      rw [hfval z₁, hfval z₂, Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
      exact hlip g hgS z₁ z₂
  have hcompA : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-B) B) (isCompact_Icc (a := -B) (b := B))
      A hin hequi
  have h_eq : closure S = e.symm '' closure A := by
    have himg : (e.symm.toHomeomorph '' A) = S := by
      ext g; simp [A]
    rw [← himg, ← e.symm.toHomeomorph.image_closure]
    rfl
  rw [h_eq]
  exact hcompA.image e.symm.continuous

/-- **Schauder fixed-point existence in `[α, β]`**: under `(4.6)` and the maximum-principle
bound `0 < N ≤ (4 M / L³) σ(√M L)`, if `(α, β)` is an ordered pair of lower and upper solutions,
then the normalized Melan BVP `(4.1), (1.2)` admits at least one strong solution `w` in `[α, β]`. -/
theorem exists_sol_inOrderSector_schauder {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hM : 0 < M) (hN0 : 0 < N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p α β : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hord : ∀ x ∈ Icc 0 L, α x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 α (Icc 0 L) x) :
    ∃ w, IsMelanNormalizedSol a b c L p w ∧ InOrderSector L α β w := by
  obtain ⟨hα_dk, hα_ae⟩ := isLowerSol_iff.mp hα
  obtain ⟨hβ_dk, hβ_ae⟩ := isUpperSol_iff.mp hβ
  have hα_c2 : ContDiffOn ℝ 2 α (Icc 0 L) := (inDomainDK_iff.mp hα_dk).1.contDiffOn_two
  have hβ_c2 : ContDiffOn ℝ 2 β (Icc 0 L) := (inDomainDK_iff.mp hβ_dk).1.contDiffOn_two
  have hα_d2_cont : ContinuousOn (iteratedDerivWithin 2 α (Icc 0 L)) (Icc 0 L) :=
    hα_c2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)
  have hβ_d2_cont : ContinuousOn (iteratedDerivWithin 2 β (Icc 0 L)) (Icc 0 L) :=
    hβ_c2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)
  let X := Icc (0 : ℝ) L
  have : Nonempty X := ⟨⟨0, left_mem_Icc.mpr hL.le⟩⟩
  let E := C(X, ℝ) × C(X, ℝ)
  let Cset : Set E := {q | ∀ z : X, α z ≤ q.1 z ∧ q.1 z ≤ β z ∧
    iteratedDerivWithin 2 β (Icc 0 L) z ≤ q.2 z ∧ q.2 z ≤ iteratedDerivWithin 2 α (Icc 0 L) z}
  have hev_c : ∀ z : X, Continuous (fun f : C(X, ℝ) ↦ f z) := fun z ↦
    Metric.continuous_iff.mpr fun f ε hε ↦ ⟨ε, hε, fun g hgf ↦
      (ContinuousMap.dist_apply_le_dist z).trans_lt hgf⟩
  have hC_closed : IsClosed Cset := by
    have h_eq : Cset = ⋂ z : X,
        ({q : E | α z ≤ q.1 z} ∩ {q : E | q.1 z ≤ β z}) ∩
          ({q : E | iteratedDerivWithin 2 β (Icc 0 L) z ≤ q.2 z} ∩
            {q : E | q.2 z ≤ iteratedDerivWithin 2 α (Icc 0 L) z}) := by
      ext q; simp [Cset, and_assoc]
    rw [h_eq]
    exact isClosed_iInter fun z ↦
      ((isClosed_le continuous_const ((hev_c z).comp continuous_fst)).inter
        (isClosed_le ((hev_c z).comp continuous_fst) continuous_const)).inter
      ((isClosed_le continuous_const ((hev_c z).comp continuous_snd)).inter
        (isClosed_le ((hev_c z).comp continuous_snd) continuous_const))
  have hC_conv : Convex ℝ Cset := by
    intro q₁ hq₁ q₂ hq₂ θ₁ θ₂ hθ₁ hθ₂ hθ z
    have h1 := hq₁ z; have h2 := hq₂ z
    change α z ≤ θ₁ * q₁.1 z + θ₂ * q₂.1 z ∧ θ₁ * q₁.1 z + θ₂ * q₂.1 z ≤ β z ∧
      iteratedDerivWithin 2 β (Icc 0 L) z ≤ θ₁ * q₁.2 z + θ₂ * q₂.2 z ∧
      θ₁ * q₁.2 z + θ₂ * q₂.2 z ≤ iteratedDerivWithin 2 α (Icc 0 L) z
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc α z = (θ₁ + θ₂) * α z := by rw [hθ, one_mul]
        _ = θ₁ * α z + θ₂ * α z := add_mul _ _ _
        _ ≤ θ₁ * q₁.1 z + θ₂ * q₂.1 z :=
          add_le_add (mul_le_mul_of_nonneg_left h1.1 hθ₁) (mul_le_mul_of_nonneg_left h2.1 hθ₂)
    · calc θ₁ * q₁.1 z + θ₂ * q₂.1 z
          ≤ θ₁ * β z + θ₂ * β z :=
            add_le_add (mul_le_mul_of_nonneg_left h1.2.1 hθ₁) (mul_le_mul_of_nonneg_left h2.2.1 hθ₂)
        _ = (θ₁ + θ₂) * β z := (add_mul _ _ _).symm
        _ = β z := by rw [hθ, one_mul]
    · calc iteratedDerivWithin 2 β (Icc 0 L) z
          = (θ₁ + θ₂) * iteratedDerivWithin 2 β (Icc 0 L) z := by rw [hθ, one_mul]
        _ = θ₁ * iteratedDerivWithin 2 β (Icc 0 L) z +
              θ₂ * iteratedDerivWithin 2 β (Icc 0 L) z := add_mul _ _ _
        _ ≤ θ₁ * q₁.2 z + θ₂ * q₂.2 z :=
          add_le_add (mul_le_mul_of_nonneg_left h1.2.2.1 hθ₁)
            (mul_le_mul_of_nonneg_left h2.2.2.1 hθ₂)
    · calc θ₁ * q₁.2 z + θ₂ * q₂.2 z
          ≤ θ₁ * iteratedDerivWithin 2 α (Icc 0 L) z +
              θ₂ * iteratedDerivWithin 2 α (Icc 0 L) z :=
            add_le_add (mul_le_mul_of_nonneg_left h1.2.2.2 hθ₁)
              (mul_le_mul_of_nonneg_left h2.2.2.2 hθ₂)
        _ = (θ₁ + θ₂) * iteratedDerivWithin 2 α (Icc 0 L) z := (add_mul _ _ _).symm
        _ = iteratedDerivWithin 2 α (Icc 0 L) z := by rw [hθ, one_mul]
  have hC_ne : Cset.Nonempty := ⟨(⟨_, hα_c2.continuousOn.domRestrict⟩,
    ⟨_, hα_d2_cont.domRestrict⟩), fun z ↦ ⟨le_rfl, (hord z z.2).1, (hord z z.2).2, le_rfl⟩⟩
  let uExt (q : E) : ℝ → ℝ := fun x ↦ q.1 (projIcc 0 L hL.le x)
  let vExt (q : E) : ℝ → ℝ := fun x ↦ q.2 (projIcc 0 L hL.le x)
  let Fpair (q : E) : ℝ → ℝ := fun x ↦
    p x + (a + b * (∫ t in 0..L, uExt q t) - M) * vExt q x + (N - c) * (∫ t in 0..L, uExt q t)
  have huExt_cont : ∀ q : E, Continuous (uExt q) := fun q ↦ q.1.continuous.comp continuous_projIcc
  have hvExt_cont : ∀ q : E, Continuous (vExt q) := fun q ↦ q.2.continuous.comp continuous_projIcc
  have hF_int : ∀ q : E, IntegrableOn (Fpair q) (Icc 0 L) := fun q ↦
    Integrable.add
      (Integrable.add hp (continuous_const.mul (hvExt_cont q)).continuousOn.integrableOn_Icc)
      continuousOn_const.integrableOn_Icc
  let sol (q : E) : ℝ → ℝ := lessStiffAnalyticSol M N L (Fpair q)
  have hsol_c2 : ∀ q : E, ContDiffOn ℝ 2 (sol q) (Icc 0 L) := fun q ↦
    (inDomainDK_iff.mp (lessStiffAnalyticSol_inDomainDK hM hL (hF_int q))).1.contDiffOn_two
  let Tmap (q : E) : E :=
    (⟨_, (hsol_c2 q).continuousOn.domRestrict⟩,
     ⟨_, ((hsol_c2 q).continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)).domRestrict⟩)
  have hT_maps : MapsTo Tmap Cset Cset := by
    intro q hq
    have hsol_dk : InDomainDK L (sol q) := lessStiffAnalyticSol_inDomainDK hM hL (hF_int q)
    have hu_eq : ∀ (t : ℝ) (ht : t ∈ Icc 0 L), uExt q t = q.1 ⟨t, ht⟩ := fun t ht ↦ by
      simp only [uExt, projIcc_of_mem hL.le ht]
    have hv_eq : ∀ (t : ℝ) (ht : t ∈ Icc 0 L), vExt q t = q.2 ⟨t, ht⟩ := fun t ht ↦ by
      simp only [vExt, projIcc_of_mem hL.le ht]
    have hIu_ge_α : ∫ t in 0..L, α t ≤ ∫ t in 0..L, uExt q t :=
      intervalIntegral.integral_mono_on hL.le (hα_c2.continuousOn.intervalIntegrable_of_Icc hL.le)
        ((huExt_cont q).intervalIntegrable 0 L) fun t ht ↦ by rw [hu_eq t ht]; exact (hq ⟨t, ht⟩).1
    have hIu_le_β : ∫ t in 0..L, uExt q t ≤ ∫ t in 0..L, β t :=
      intervalIntegral.integral_mono_on hL.le ((huExt_cont q).intervalIntegrable 0 L)
        (hβ_c2.continuousOn.intervalIntegrable_of_Icc hL.le)
        fun t ht ↦ by rw [hu_eq t ht]; exact (hq ⟨t, ht⟩).2.1
    have hFq_ge_α : ∀ x ∈ Icc 0 L, melanShiftedF a b c M N L p α x ≤ Fpair q x := fun x hx ↦ by
      have hqz := hq ⟨x, hx⟩
      have hM_nn : 0 ≤ M - (a + b * ∫ t in 0..L, uExt q t) := by
        linarith [mul_le_mul_of_nonneg_left hIu_le_β hb]
      have hsinf := (sInf_deriv2_le hL hβ_c2 hx).trans (hqz.2.2.1.trans hqz.2.2.2)
      have hN_nn : 0 ≤ N - (c - b * iteratedDerivWithin 2 α (Icc 0 L) x) := by
        nlinarith [mul_le_mul_of_nonneg_left hsinf hb]
      have h1 : 0 ≤ (M - (a + b * ∫ t in 0..L, uExt q t)) *
          (iteratedDerivWithin 2 α (Icc 0 L) x - vExt q x) := by
        rw [hv_eq x hx]; exact mul_nonneg hM_nn (sub_nonneg.mpr hqz.2.2.2)
      have h2 := mul_nonneg hN_nn (sub_nonneg.mpr hIu_ge_α)
      have hid : Fpair q x - melanShiftedF a b c M N L p α x =
          (M - (a + b * ∫ t in 0..L, uExt q t)) *
              (iteratedDerivWithin 2 α (Icc 0 L) x - vExt q x) +
            (N - (c - b * iteratedDerivWithin 2 α (Icc 0 L) x)) *
              ((∫ t in 0..L, uExt q t) - ∫ t in 0..L, α t) := by
        dsimp only [Fpair]; rw [melanShiftedF_apply, melanRhsF_apply]; ring
      linarith
    have hFq_le_β : ∀ x ∈ Icc 0 L, Fpair q x ≤ melanShiftedF a b c M N L p β x := fun x hx ↦ by
      have hqz := hq ⟨x, hx⟩
      have hsinf : sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ vExt q x := by
        rw [hv_eq x hx]; exact (sInf_deriv2_le hL hβ_c2 hx).trans hqz.2.2.1
      have hN_nn : 0 ≤ N - (c - b * vExt q x) := by
        nlinarith [mul_le_mul_of_nonneg_left hsinf hb]
      have h1 : 0 ≤ (M - (a + b * ∫ t in 0..L, β t)) *
          (vExt q x - iteratedDerivWithin 2 β (Icc 0 L) x) := by
        rw [hv_eq x hx]; exact mul_nonneg (by linarith) (sub_nonneg.mpr hqz.2.2.1)
      have h2 := mul_nonneg hN_nn (sub_nonneg.mpr hIu_le_β)
      have hid : melanShiftedF a b c M N L p β x - Fpair q x =
          (M - (a + b * ∫ t in 0..L, β t)) * (vExt q x - iteratedDerivWithin 2 β (Icc 0 L) x) +
            (N - (c - b * vExt q x)) * ((∫ t in 0..L, β t) - ∫ t in 0..L, uExt q t) := by
        dsimp only [Fpair]; rw [melanShiftedF_apply, melanRhsF_apply]; ring
      linarith
    have hg_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 ≤ opG M N L (fun t ↦ sol q t - α t) x := by
      filter_upwards [opG_sol_sub_eq_ae hM hN0.le hL (hF_int q) hα_dk, hα_ae,
        ae_restrict_mem measurableSet_Ioo] with x hx hxα hxIoo
      have hfa := hFq_ge_α x (Ioo_subset_Icc_self hxIoo)
      rw [hx.1, opG_apply]; rw [melanShiftedF_apply, melanRhsF_apply] at hfa
      have hr : (a + b * ∫ t in 0..L, α t) * iteratedDerivWithin 2 α (Icc 0 L) x =
          a * iteratedDerivWithin 2 α (Icc 0 L) x +
            b * iteratedDerivWithin 2 α (Icc 0 L) x * ∫ t in 0..L, α t := by ring
      linarith [hxα, hr, hfa]
    have hh_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 ≤ opG M N L (fun t ↦ β t - sol q t) x := by
      filter_upwards [opG_sol_sub_eq_ae hM hN0.le hL (hF_int q) hβ_dk, hβ_ae,
        ae_restrict_mem measurableSet_Ioo] with x hx hxβ hxIoo
      have hfb := hFq_le_β x (Ioo_subset_Icc_self hxIoo)
      rw [hx.2, opG_apply]; rw [melanShiftedF_apply, melanRhsF_apply] at hfb
      have hr : (a + b * ∫ t in 0..L, β t) * iteratedDerivWithin 2 β (Icc 0 L) x =
          a * iteratedDerivWithin 2 β (Icc 0 L) x +
            b * iteratedDerivWithin 2 β (Icc 0 L) x * ∫ t in 0..L, β t := by ring
      linarith [hxβ, hr, hfb]
    intro z
    obtain ⟨hg1, hg2⟩ := opG_maximum_principle_nonneg hM hL hN0.le hN_sigma
      (hsol_dk.sub hL hα_dk) hg_nn z.2
    obtain ⟨hh1, hh2⟩ := opG_maximum_principle_nonneg hM hL hN0.le hN_sigma
      (hβ_dk.sub hL hsol_dk) hh_nn z.2
    rw [iteratedDerivWithin_sub_Icc hL (hsol_c2 q) hα_c2 z.2] at hg2
    rw [iteratedDerivWithin_sub_Icc hL hβ_c2 (hsol_c2 q) z.2] at hh2
    change α z ≤ sol q z ∧ sol q z ≤ β z ∧
      iteratedDerivWithin 2 β (Icc 0 L) z ≤ iteratedDerivWithin 2 (sol q) (Icc 0 L) z ∧
      iteratedDerivWithin 2 (sol q) (Icc 0 L) z ≤ iteratedDerivWithin 2 α (Icc 0 L) z
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  set B₁ : ℝ := max (supNormIcc L α) (supNormIcc L β)
  set B₂ : ℝ := max (supNormIcc L (iteratedDerivWithin 2 α (Icc 0 L)))
    (supNormIcc L (iteratedDerivWithin 2 β (Icc 0 L)))
  have hB₁_nn : 0 ≤ B₁ := le_max_of_le_left (supNormIcc_nonneg hL.le hα_c2.continuousOn)
  have hB₂_nn : 0 ≤ B₂ := le_max_of_le_left (supNormIcc_nonneg hL.le hα_d2_cont)
  have hC_bd1 : ∀ q ∈ Cset, ∀ z : X, |q.1 z| ≤ B₁ := fun q hq z ↦ by
    have hz := hq z
    have hαz : |α z| ≤ B₁ :=
      (abs_le_supNormIcc hα_c2.continuousOn z.2).trans (le_max_left _ _)
    have hβz : |β z| ≤ B₁ :=
      (abs_le_supNormIcc hβ_c2.continuousOn z.2).trans (le_max_right _ _)
    exact abs_le.mpr ⟨by linarith [neg_abs_le (α z)], by linarith [le_abs_self (β z)]⟩
  have hC_bd2 : ∀ q ∈ Cset, ∀ z : X, |q.2 z| ≤ B₂ := fun q hq z ↦ by
    have hz := hq z
    have hβz : |iteratedDerivWithin 2 β (Icc 0 L) z| ≤ B₂ :=
      (abs_le_supNormIcc hβ_d2_cont z.2).trans (le_max_right _ _)
    have hαz : |iteratedDerivWithin 2 α (Icc 0 L) z| ≤ B₂ :=
      (abs_le_supNormIcc hα_d2_cont z.2).trans (le_max_left _ _)
    exact abs_le.mpr ⟨by linarith [neg_abs_le (iteratedDerivWithin 2 β (Icc 0 L) z)],
      by linarith [le_abs_self (iteratedDerivWithin 2 α (Icc 0 L) z)]⟩
  have hIu_bd_of : ∀ q ∈ Cset, |∫ t in 0..L, uExt q t| ≤ L * B₁ := fun q hq ↦ by
    calc |∫ t in 0..L, uExt q t|
        ≤ ∫ t in 0..L, |uExt q t| := intervalIntegral.abs_integral_le_integral_abs hL.le
      _ ≤ ∫ _t in 0..L, B₁ := intervalIntegral.integral_mono_on hL.le
          ((huExt_cont q).intervalIntegrable 0 L).abs intervalIntegrable_const fun t ht ↦ by
          simpa only [uExt, projIcc_of_mem hL.le ht] using hC_bd1 q hq ⟨t, ht⟩
      _ = L * B₁ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hT_cont : ContinuousOn Tmap Cset := by
    rw [Metric.continuousOn_iff]
    intro q₁ hq₁ ε hε
    set C_lip : ℝ := max (L / (4 * M) + N * (L ^ 2 / (4 * M)) ^ 2)
      (greenM M L (L / 2) (L / 2) * (1 + N * L * (L ^ 2 / (4 * M))))
    have hC_lip_pos : 0 < C_lip + 1 := by
      have : 0 ≤ L / (4 * M) + N * (L ^ 2 / (4 * M)) ^ 2 := by positivity
      linarith [le_max_left (L / (4 * M) + N * (L ^ 2 / (4 * M)) ^ 2)
        (greenM M L (L / 2) (L / 2) * (1 + N * L * (L ^ 2 / (4 * M))))]
    set L_F : ℝ := L * (|a - M| + b * L * B₁ + (b * B₂ + |N - c|) * L) + 1
    have hL_F_pos : 0 < L_F := by positivity
    refine ⟨ε / (2 * (C_lip + 1) * L_F), by positivity, fun q₂ hq₂ hdist ↦ ?_⟩
    have hd1 : ∀ z : X, |q₂.1 z - q₁.1 z| ≤ dist q₂ q₁ := fun z ↦ by
      rw [Prod.dist_eq, ← Real.dist_eq]
      exact (ContinuousMap.dist_apply_le_dist z).trans (le_max_left _ _)
    have hd2 : ∀ z : X, |q₂.2 z - q₁.2 z| ≤ dist q₂ q₁ := fun z ↦ by
      rw [Prod.dist_eq, ← Real.dist_eq]
      exact (ContinuousMap.dist_apply_le_dist z).trans (le_max_right _ _)
    have hIu_diff : |(∫ t in 0..L, uExt q₂ t) - (∫ t in 0..L, uExt q₁ t)| ≤ L * dist q₂ q₁ := by
      rw [← intervalIntegral.integral_sub ((huExt_cont q₂).intervalIntegrable 0 L)
        ((huExt_cont q₁).intervalIntegrable 0 L)]
      calc |∫ t in 0..L, (uExt q₂ t - uExt q₁ t)|
          ≤ ∫ t in 0..L, |uExt q₂ t - uExt q₁ t| :=
            intervalIntegral.abs_integral_le_integral_abs hL.le
        _ ≤ ∫ _t in 0..L, dist q₂ q₁ := intervalIntegral.integral_mono_on hL.le
            (((huExt_cont q₂).sub (huExt_cont q₁)).intervalIntegrable 0 L).abs
            intervalIntegrable_const fun t ht ↦ by
              simpa only [uExt, projIcc_of_mem hL.le ht] using hd1 ⟨t, ht⟩
        _ = L * dist q₂ q₁ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hF_diff_pt : ∀ s ∈ Icc 0 L, |Fpair q₂ s - Fpair q₁ s| ≤
        (|a - M| + b * L * B₁ + (b * B₂ + |N - c|) * L) * dist q₂ q₁ := fun s hs ↦ by
      have hid : Fpair q₂ s - Fpair q₁ s =
          (a - M + b * ∫ t in 0..L, uExt q₂ t) * (vExt q₂ s - vExt q₁ s) +
            (b * vExt q₁ s + (N - c)) * ((∫ t in 0..L, uExt q₂ t) - ∫ t in 0..L, uExt q₁ t) := by
        dsimp only [Fpair]; ring
      rw [hid]
      have hv_diff : |vExt q₂ s - vExt q₁ s| ≤ dist q₂ q₁ := by
        simpa only [vExt, projIcc_of_mem hL.le hs] using hd2 ⟨s, hs⟩
      have hv_bd : |vExt q₁ s| ≤ B₂ := by
        simpa only [vExt, projIcc_of_mem hL.le hs] using hC_bd2 q₁ hq₁ ⟨s, hs⟩
      have hc1 : |a - M + b * ∫ t in 0..L, uExt q₂ t| ≤ |a - M| + b * L * B₁ := by
        calc |a - M + b * ∫ t in 0..L, uExt q₂ t|
            ≤ |a - M| + |b * ∫ t in 0..L, uExt q₂ t| := abs_add_le _ _
          _ = |a - M| + b * |∫ t in 0..L, uExt q₂ t| := by rw [abs_mul, abs_of_nonneg hb]
          _ ≤ |a - M| + b * (L * B₁) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left (hIu_bd_of q₂ hq₂) hb)
          _ = |a - M| + b * L * B₁ := by ring
      have hc2 : |b * vExt q₁ s + (N - c)| ≤ b * B₂ + |N - c| := by
        calc |b * vExt q₁ s + (N - c)| ≤ |b * vExt q₁ s| + |N - c| := abs_add_le _ _
          _ = b * |vExt q₁ s| + |N - c| := by rw [abs_mul, abs_of_nonneg hb]
          _ ≤ b * B₂ + |N - c| := add_le_add (mul_le_mul_of_nonneg_left hv_bd hb) le_rfl
      calc |(a - M + b * ∫ t in 0..L, uExt q₂ t) * (vExt q₂ s - vExt q₁ s) +
              (b * vExt q₁ s + (N - c)) * ((∫ t in 0..L, uExt q₂ t) - ∫ t in 0..L, uExt q₁ t)|
          ≤ |(a - M + b * ∫ t in 0..L, uExt q₂ t) * (vExt q₂ s - vExt q₁ s)| +
              |(b * vExt q₁ s + (N - c)) *
                ((∫ t in 0..L, uExt q₂ t) - ∫ t in 0..L, uExt q₁ t)| := abs_add_le _ _
        _ ≤ (|a - M| + b * L * B₁) * dist q₂ q₁ + (b * B₂ + |N - c|) * (L * dist q₂ q₁) := by
            rw [abs_mul, abs_mul]
            exact add_le_add (mul_le_mul hc1 hv_diff (abs_nonneg _) (by positivity))
              (mul_le_mul hc2 hIu_diff (abs_nonneg _) (by positivity))
        _ = (|a - M| + b * L * B₁ + (b * B₂ + |N - c|) * L) * dist q₂ q₁ := by ring
    have hF_L1 : ∫ s in 0..L, |Fpair q₂ s - Fpair q₁ s| ≤ L_F * dist q₂ q₁ := by
      have hf12 : IntervalIntegrable (fun s ↦ |Fpair q₂ s - Fpair q₁ s|) volume 0 L :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr ((hF_int q₂).sub (hF_int q₁)).abs
      calc ∫ s in 0..L, |Fpair q₂ s - Fpair q₁ s|
          ≤ ∫ _s in 0..L, (|a - M| + b * L * B₁ + (b * B₂ + |N - c|) * L) * dist q₂ q₁ :=
            intervalIntegral.integral_mono_on hL.le hf12 intervalIntegrable_const hF_diff_pt
        _ = L * (|a - M| + b * L * B₁ + (b * B₂ + |N - c|) * L) * dist q₂ q₁ := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
        _ ≤ L_F * dist q₂ q₁ :=
            mul_le_mul_of_nonneg_right (by dsimp only [L_F]; linarith) dist_nonneg
    have hI_nn : 0 ≤ ∫ s in 0..L, |Fpair q₂ s - Fpair q₁ s| :=
      intervalIntegral.integral_nonneg hL.le fun _ _ ↦ abs_nonneg _
    have hc_l : L / (4 * M) + N * (L ^ 2 / (4 * M)) ^ 2 ≤ C_lip + 1 := by
      have hle : L / (4 * M) + N * (L ^ 2 / (4 * M)) ^ 2 ≤ C_lip := le_max_left _ _
      linarith
    have hc_r : greenM M L (L / 2) (L / 2) * (1 + N * L * (L ^ 2 / (4 * M))) ≤ C_lip + 1 := by
      have hle : greenM M L (L / 2) (L / 2) * (1 + N * L * (L ^ 2 / (4 * M))) ≤ C_lip :=
        le_max_right _ _
      linarith
    have hT_le : dist (Tmap q₂) (Tmap q₁) ≤ (C_lip + 1) * (L_F * dist q₂ q₁) := by
      rw [Prod.dist_eq]
      refine max_le ((ContinuousMap.dist_le (by positivity)).mpr fun z ↦ ?_)
        ((ContinuousMap.dist_le (by positivity)).mpr fun z ↦ ?_)
      · rw [Real.dist_eq]
        exact (abs_lessStiffAnalyticSol_sub_le hM hN0.le hL (hF_int q₂) (hF_int q₁) z.2).trans
          ((mul_le_mul_of_nonneg_right hc_l hI_nn).trans
            (mul_le_mul_of_nonneg_left hF_L1 hC_lip_pos.le))
      · rw [Real.dist_eq]
        exact (abs_deriv2_lessStiffAnalyticSol_sub_le hM hN0.le hL (hF_int q₂) (hF_int q₁)
          z.2).trans ((mul_le_mul_of_nonneg_right hc_r hI_nn).trans
            (mul_le_mul_of_nonneg_left hF_L1 hC_lip_pos.le))
    calc dist (Tmap q₂) (Tmap q₁)
        ≤ (C_lip + 1) * L_F * dist q₂ q₁ := by linarith [hT_le]
      _ < (C_lip + 1) * L_F * (ε / (2 * (C_lip + 1) * L_F)) :=
          mul_lt_mul_of_pos_left hdist (mul_pos hC_lip_pos hL_F_pos)
      _ = ε / 2 := by
          have hne : (C_lip + 1) * L_F ≠ 0 := (mul_pos hC_lip_pos hL_F_pos).ne'
          rw [show 2 * (C_lip + 1) * L_F = 2 * ((C_lip + 1) * L_F) by ring, ← div_div,
            mul_div_cancel₀ _ hne]
      _ < ε := half_lt_self hε
  have hT_comp : IsCompact (closure (Tmap '' Cset)) := by
    set Kf : ℝ := (∫ s in 0..L, |p s|) +
      L * ((|a - M| + b * L * B₁) * B₂ + |N - c| * (L * B₁))
    have hF_unif : ∀ q ∈ Cset, ∫ s in 0..L, |Fpair q s| ≤ Kf := fun q hq ↦ by
      have hpt : ∀ s ∈ Icc 0 L, |Fpair q s| ≤
          |p s| + ((|a - M| + b * L * B₁) * B₂ + |N - c| * (L * B₁)) := fun s hs ↦ by
        have hv_bd : |vExt q s| ≤ B₂ := by
          simpa only [vExt, projIcc_of_mem hL.le hs] using hC_bd2 q hq ⟨s, hs⟩
        have hc1 : |a + b * (∫ t in 0..L, uExt q t) - M| ≤ |a - M| + b * L * B₁ := by
          rw [show a + b * (∫ t in 0..L, uExt q t) - M = (a - M) + b * ∫ t in 0..L, uExt q t
            by ring]
          calc |a - M + b * ∫ t in 0..L, uExt q t|
              ≤ |a - M| + |b * ∫ t in 0..L, uExt q t| := abs_add_le _ _
            _ = |a - M| + b * |∫ t in 0..L, uExt q t| := by rw [abs_mul, abs_of_nonneg hb]
            _ ≤ |a - M| + b * (L * B₁) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left (hIu_bd_of q hq) hb)
            _ = |a - M| + b * L * B₁ := by ring
        calc |Fpair q s|
            ≤ |p s + (a + b * (∫ t in 0..L, uExt q t) - M) * vExt q s| +
                |(N - c) * (∫ t in 0..L, uExt q t)| := abs_add_le _ _
          _ ≤ |p s| + |(a + b * (∫ t in 0..L, uExt q t) - M) * vExt q s| +
                |(N - c) * (∫ t in 0..L, uExt q t)| := add_le_add (abs_add_le _ _) le_rfl
          _ ≤ |p s| + (|a - M| + b * L * B₁) * B₂ + |N - c| * (L * B₁) := by
              rw [abs_mul, abs_mul]
              exact add_le_add (add_le_add le_rfl (mul_le_mul hc1 hv_bd (abs_nonneg _)
                (by positivity))) (mul_le_mul_of_nonneg_left (hIu_bd_of q hq) (abs_nonneg _))
          _ = |p s| + ((|a - M| + b * L * B₁) * B₂ + |N - c| * (L * B₁)) := by ring
      have hf_ii : IntervalIntegrable (fun s ↦ |Fpair q s|) volume 0 L :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr (hF_int q).abs
      have hp_ii : IntervalIntegrable (fun s ↦ |p s|) volume 0 L :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr hp.abs
      calc ∫ s in 0..L, |Fpair q s|
          ≤ ∫ s in 0..L, (|p s| + ((|a - M| + b * L * B₁) * B₂ + |N - c| * (L * B₁))) :=
            intervalIntegral.integral_mono_on hL.le hf_ii (hp_ii.add intervalIntegrable_const) hpt
        _ = Kf := by
            rw [intervalIntegral.integral_add hp_ii intervalIntegrable_const,
              intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hcomp1 : IsCompact (closure (Prod.fst '' (Tmap '' Cset))) := by
      refine isCompact_closure_of_bounded_lipschitz (B := B₁)
        (K := (((1 + Real.cosh (√M * L)) / M) * (1 + N * L * (L ^ 2 / (4 * M)))) * Kf) ?_ ?_
      · rintro g ⟨_, ⟨q, hq, rfl⟩, rfl⟩ z; exact hC_bd1 (Tmap q) (hT_maps hq) z
      · rintro g ⟨_, ⟨q, hq, rfl⟩, rfl⟩ z₁ z₂
        exact (abs_lessStiffAnalyticSol_lip_step hM hN0.le hL (hF_int q) z₁.2 z₂.2).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hF_unif q hq) (by positivity)) (abs_nonneg _))
    have hcomp2 : IsCompact (closure (Prod.snd '' (Tmap '' Cset))) := by
      refine isCompact_closure_of_bounded_lipschitz (B := B₂)
        (K := (Real.cosh (√M * L) * (1 + N * L * (L ^ 2 / (4 * M)))) * Kf) ?_ ?_
      · rintro g ⟨_, ⟨q, hq, rfl⟩, rfl⟩ z; exact hC_bd2 (Tmap q) (hT_maps hq) z
      · rintro g ⟨_, ⟨q, hq, rfl⟩, rfl⟩ z₁ z₂
        exact (abs_deriv2_lessStiffAnalyticSol_lip_step hM hN0.le hL (hF_int q) z₁.2 z₂.2).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hF_unif q hq) (by positivity)) (abs_nonneg _))
    refine (hcomp1.prod hcomp2).of_isClosed_subset isClosed_closure ?_
    rw [← closure_prod_eq]
    exact closure_mono fun r hr ↦ ⟨⟨r, hr, rfl⟩, ⟨r, hr, rfl⟩⟩
  obtain ⟨q_fix, hq_mem, hq_fix⟩ :=
    TauCeti.schauderFixedPoint_closedConvex_continuousOn hC_closed hC_conv hC_ne
      hT_cont hT_maps hT_comp
  have hsol_eq_u : ∀ (x : ℝ) (hx : x ∈ Icc 0 L), sol q_fix x = q_fix.1 ⟨x, hx⟩ := fun x hx ↦
    congrArg (fun q : E ↦ q.1 ⟨x, hx⟩) hq_fix
  have hd2_eq_v : ∀ (x : ℝ) (hx : x ∈ Icc 0 L),
      iteratedDerivWithin 2 (sol q_fix) (Icc 0 L) x = q_fix.2 ⟨x, hx⟩ := fun x hx ↦
    congrArg (fun q : E ↦ q.2 ⟨x, hx⟩) hq_fix
  have hF_eq : EqOn (Fpair q_fix) (melanShiftedF a b c M N L p (sol q_fix)) (Icc 0 L) := by
    have hint_eq : ∫ t in 0..L, uExt q_fix t = ∫ t in 0..L, sol q_fix t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hL.le] at ht
        simp only [uExt, projIcc_of_mem hL.le ht, hsol_eq_u t ht]
    intro x hx
    dsimp only [Fpair]
    rw [melanShiftedF_apply, melanRhsF_apply, hint_eq]
    have hvx : vExt q_fix x = iteratedDerivWithin 2 (sol q_fix) (Icc 0 L) x := by
      simp only [vExt, projIcc_of_mem hL.le hx, hd2_eq_v x hx]
    rw [hvx]; ring
  have hiter_eq : EqOn (melanIterOp a b c M N L p (sol q_fix)) (sol q_fix) (Icc 0 L) :=
    fun x _ ↦ (melanIterOp_apply a b c M N L p (sol q_fix) x).trans
      (lessStiffAnalyticSol_congr_ae hL (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact (hF_eq (Ioo_subset_Icc_self hs)).symm) x)
  refine ⟨sol q_fix,
    (isMelanNormalizedSol_iff_fixedPt_melanIterOp hM hN0.le hL hp).mpr
      ⟨hsol_c2 q_fix, hiter_eq⟩,
    inOrderSector_iff.mpr ⟨hsol_c2 q_fix, fun x hx ↦ ?_⟩⟩
  rw [hsol_eq_u x hx, hd2_eq_v x hx]
  exact hq_mem ⟨x, hx⟩

end LipschitzStabilityAndSchauder

end Papers.arxiv_2512_24915

end
