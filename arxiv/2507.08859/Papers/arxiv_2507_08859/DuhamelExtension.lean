/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor I. Korzyuk, Jan V. Rudzko,
   Vladislav V. Kolyachko, "A Mixed Problem for the Wave Equation in a Curvilinear Half-Strip with
   Discontinuous Initial Data", arXiv:2507.08859 (v1), https://arxiv.org/abs/2507.08859, DOI:
   10.29235/1561-2430-2025-61-3-183-194. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Classical Duhamel Wave Particular Solution and Hestenes $C^1$ Strip Extension

This module constructs the classical Duhamel particular solution `waveDuhamel` for the
inhomogeneous one-dimensional wave equation $(\partial_t^2 - a^2 \partial_x^2) w = f$ with
homogeneous initial data $w(0, x) = \partial_t w(0, x) = 0$, together with an explicit Hestenes
$C^1$ extension operator `extendC1CurvilinearStrip` from the closed curvilinear half-strip
$\overline{Q} = \{ (t, x) \in \mathbb{R}^2 \mid 0 \le t \wedge \gamma(t) \le x \le l \}$ to
$\mathbb{R}^2$. Composing the two yields the curvilinear particular solution
`curvilinearParticularSol` used in Section 3 of Korzyuk, Rudzko, and Kolyachko
(`arXiv:2507.08859v1`).

## Main declarations

* `Papers.arxiv_2507_08859.waveDuhamel`, `Papers.arxiv_2507_08859.contDiff_two_waveDuhamel`,
  `Papers.arxiv_2507_08859.waveDuhamel_pde`: classical Duhamel double integral, global $C^2$
  regularity,
  and inhomogeneous wave PDE identity; partial derivatives in `partialFst_waveDuhamel`,
  `partialSnd_waveDuhamel`, `partialFst_partialFst_waveDuhamel`,
  `partialSnd_partialSnd_waveDuhamel`, `partialSnd_partialFst_waveDuhamel`, and
  `partialFst_partialSnd_waveDuhamel`.
* `Papers.arxiv_2507_08859.extendC1CurvilinearStrip`,
  `Papers.arxiv_2507_08859.contDiff_one_extendC1CurvilinearStrip`,
  `Papers.arxiv_2507_08859.extendC1CurvilinearStrip_eq_of_mem`: explicit global $C^1$ extension
  from
  $\overline{Q}$ via curve extension, strip flattening, and rational-squashed Hestenes reflection.
* `Papers.arxiv_2507_08859.curvilinearParticularSol`,
  `Papers.arxiv_2507_08859.contDiff_two_curvilinearParticularSol`,
  `Papers.arxiv_2507_08859.curvilinearParticularSol_zero_left`,
  `Papers.arxiv_2507_08859.partialFst_curvilinearParticularSol_zero_left`,
  `Papers.arxiv_2507_08859.partialSnd_curvilinearParticularSol_zero_left`,
  `Papers.arxiv_2507_08859.partialFst_partialFst_curvilinearParticularSol_zero_left`,
  `Papers.arxiv_2507_08859.curvilinearParticularSol_pde`: the $C^2$ particular solution $w$ on
  $\overline{Q}$ with homogeneous Cauchy data at $t = 0$.

## Source correspondence

* `KRK_preprint_vesti.tex`, Section 3 (lines 152–159, Eq. (9)):
  $C^2(\overline{Q})$ particular solution $w$ to Eq. (1) with homogeneous Cauchy data at $t = 0$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_08859

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 1. Planar $C^1$ Glue from Continuous Partial Derivatives -/

private lemma hasFDerivAt_of_continuousAt_partials {F df₁ df₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h1 : ∀ q : ℝ × ℝ, HasDerivAt (fun s ↦ F (s, q.2)) (df₁ q) q.1)
    (h2 : ∀ q : ℝ × ℝ, HasDerivAt (fun y ↦ F (q.1, y)) (df₂ q) q.2)
    (hc1 : ContinuousAt df₁ p) (hc2 : ContinuousAt df₂ p) :
    HasFDerivAt F
      (df₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + df₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  rcases p with ⟨t, x⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.mp hc1 (c / 2) (half_pos hc)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.mp hc2 (c / 2) (half_pos hc)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) (lt_min hδ₁ hδ₂)] with v hv
  have hv_norm : ‖v‖ < min δ₁ δ₂ := by simpa [Metric.mem_ball, dist_zero_right] using hv
  have hv1 : |v.1| < min δ₁ δ₂ := by simpa [Real.norm_eq_abs] using (norm_fst_le v).trans_lt hv_norm
  have hv2 : |v.2| < min δ₁ δ₂ := by simpa [Real.norm_eq_abs] using (norm_snd_le v).trans_lt hv_norm
  set g₁ : ℝ → ℝ := fun s ↦ F (s, x + v.2) - s * df₁ (t, x)
  have hg₁_deriv : ∀ s ∈ uIcc t (t + v.1),
      HasDerivWithinAt g₁ (df₁ (s, x + v.2) - df₁ (t, x)) (uIcc t (t + v.1)) s := fun s _ ↦
    ((h1 (s, x + v.2)).sub (((hasDerivAt_id s).mul_const (df₁ (t, x))).congr_deriv
      (one_mul _))).hasDerivWithinAt
  have hg₁_bd : ∀ s ∈ uIcc t (t + v.1), ‖df₁ (s, x + v.2) - df₁ (t, x)‖ ≤ c / 2 := fun s hs ↦ by
    have hds : dist s t < δ₁ := Real.dist_eq s t ▸ (abs_sub_left_of_mem_uIcc hs).trans_lt
      (by simpa [add_sub_cancel_left] using hv1.trans_le (min_le_left _ _))
    have hdx : dist (x + v.2) x < δ₁ := by simpa [Real.dist_eq] using hv2.trans_le (min_le_left _ _)
    exact (Real.dist_eq _ _ ▸ hb₁ (max_lt hds hdx)).le
  have hmvt₁ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg₁_deriv hg₁_bd
    (convex_uIcc t (t + v.1)) left_mem_uIcc right_mem_uIcc
  set g₂ : ℝ → ℝ := fun y ↦ F (t, y) - y * df₂ (t, x)
  have hg₂_deriv : ∀ y ∈ uIcc x (x + v.2),
      HasDerivWithinAt g₂ (df₂ (t, y) - df₂ (t, x)) (uIcc x (x + v.2)) y := fun y _ ↦
    ((h2 (t, y)).sub (((hasDerivAt_id y).mul_const (df₂ (t, x))).congr_deriv
      (one_mul _))).hasDerivWithinAt
  have hg₂_bd : ∀ y ∈ uIcc x (x + v.2), ‖df₂ (t, y) - df₂ (t, x)‖ ≤ c / 2 := fun y hy ↦ by
    have hdy : dist y x < δ₂ := Real.dist_eq y x ▸ (abs_sub_left_of_mem_uIcc hy).trans_lt
      (by simpa [add_sub_cancel_left] using hv2.trans_le (min_le_right _ _))
    have hdist : dist (t, y) (t, x) < δ₂ := by rw [Prod.dist_eq, dist_self]; exact max_lt hδ₂ hdy
    exact (Real.dist_eq _ _ ▸ hb₂ hdist).le
  have hmvt₂ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg₂_deriv hg₂_bd
    (convex_uIcc x (x + v.2)) left_mem_uIcc right_mem_uIcc
  have hsplit : F ((t, x) + v) - F (t, x) -
      (df₁ (t, x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        df₂ (t, x) • ContinuousLinearMap.snd ℝ ℝ ℝ) v =
      (g₁ (t + v.1) - g₁ t) + (g₂ (x + v.2) - g₂ x) := by
    rcases v with ⟨v₁, v₂⟩
    simp only [Prod.mk_add_mk, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, g₁, g₂]; ring
  rw [hsplit]
  have h1le : ‖t + v.1 - t‖ ≤ ‖v‖ := by simpa using norm_fst_le v
  have h2le : ‖x + v.2 - x‖ ≤ ‖v‖ := by simpa using norm_snd_le v
  linarith [norm_add_le (g₁ (t + v.1) - g₁ t) (g₂ (x + v.2) - g₂ x),
    mul_le_mul_of_nonneg_left h1le (half_pos hc).le,
    mul_le_mul_of_nonneg_left h2le (half_pos hc).le]

private lemma contDiff_one_of_continuous_partials {F : ℝ × ℝ → ℝ}
    (hd1 : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun s ↦ F (s, p.2)) p.1)
    (hd2 : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun y ↦ F (p.1, y)) p.2)
    (hc1 : Continuous (partialFst F)) (hc2 : Continuous (partialSnd F)) :
    ContDiff ℝ 1 F := by
  have hfderiv : ∀ p : ℝ × ℝ, HasFDerivAt F
      (partialFst F p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialSnd F p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := fun p ↦
    hasFDerivAt_of_continuousAt_partials
      (fun q ↦ (hd1 q).hasDerivAt) (fun q ↦ (hd2 q).hasDerivAt)
      hc1.continuousAt hc2.continuousAt
  rw [← contDiffOn_univ, show (1 : ℕ∞ω) = 0 + 1 from rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen isOpen_univ]
  refine ⟨fun p _ ↦ (hfderiv p).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by simp), ?_⟩
  rw [contDiffOn_univ, contDiff_zero]
  exact ((hc1.smul continuous_const).add (hc2.smul continuous_const)).congr
    fun p ↦ ((hfderiv p).fderiv).symm

/-! ### 2. Classical Duhamel Particular Solution -/

/-- Classical Duhamel particular solution for the one-dimensional wave equation
$(\partial_t^2 - a^2 \partial_x^2) w = f$ with homogeneous initial conditions at $t = 0$. -/
noncomputable def waveDuhamel (a : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / (2 * a)) * ∫ τ in (0 : ℝ)..p.1,
    ∫ ξ in (p.2 - a * (p.1 - τ))..(p.2 + a * (p.1 - τ)), f (τ, ξ)

/-- Definitional unfolding of `waveDuhamel`. -/
theorem waveDuhamel_def (a : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    waveDuhamel a f p = (1 / (2 * a)) * ∫ τ in (0 : ℝ)..p.1,
      ∫ ξ in (p.2 - a * (p.1 - τ))..(p.2 + a * (p.1 - τ)), f (τ, ξ) := rfl

@[simp, grind =]
theorem waveDuhamel_zero_left (a : ℝ) (f : ℝ × ℝ → ℝ) (x : ℝ) :
    waveDuhamel a f (0, x) = 0 := by simp [waveDuhamel_def]

private lemma continuous_inner_integral (a : ℝ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦
      ∫ ξ in (q.2.2 - a * (q.2.1 - q.1))..(q.2.2 + a * (q.2.1 - q.1)), f (q.1, ξ)) := by
  let g : (ℝ × ℝ × ℝ) → ℝ → ℝ := fun q ξ ↦ f (q.1, ξ)
  have hg : Continuous (Function.uncurry g) :=
    hf.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have h1 : Continuous (fun q : ℝ × ℝ × ℝ ↦ ∫ ξ in (0 : ℝ)..(q.2.2 + a * (q.2.1 - q.1)), g q ξ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hg (by fun_prop)
  have h2 : Continuous (fun q : ℝ × ℝ × ℝ ↦ ∫ ξ in (0 : ℝ)..(q.2.2 - a * (q.2.1 - q.1)), g q ξ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hg (by fun_prop)
  refine (h1.sub h2).congr fun q ↦ ?_
  have hint : ∀ u v : ℝ, IntervalIntegrable (g q) volume u v := fun u v ↦
    (hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable u v
  exact (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
    (hint 0 _) (hint _ _))).symm

private lemma hasDerivAt_inner_fst (a : ℝ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) (x t τ : ℝ) :
    HasDerivAt (fun s ↦ ∫ ξ in (x - a * (s - τ))..(x + a * (s - τ)), f (τ, ξ))
      (a * (f (τ, x + a * (t - τ)) + f (τ, x - a * (t - τ)))) t := by
  set A : ℝ := min (x - |a| * (|t - τ| + 1)) (x - 1)
  set B : ℝ := max (x + |a| * (|t - τ| + 1)) (x + 1)
  have hbound : ∀ s ∈ Ioo (t - 1) (t + 1), |a * (s - τ)| ≤ |a| * (|t - τ| + 1) := fun s hs ↦ by
    rw [abs_mul]
    have h1 : |s - t| < 1 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact mul_le_mul_of_nonneg_left
      (by simpa [sub_add_sub_cancel] using (abs_add_le (s - t) (t - τ)).trans (by linarith))
      (abs_nonneg a)
  have hr_mem : ∀ᶠ s in 𝓝 t, x - a * (s - τ) ∈ Icc A B := by
    filter_upwards [Ioo_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1)] with s hs
    have hb := abs_le.mp (hbound s hs)
    exact ⟨(min_le_left _ _).trans (by linarith), (le_max_left _ _).trans' (by linarith)⟩
  have hu_mem : ∀ᶠ s in 𝓝 t, x + a * (s - τ) ∈ Icc A B := by
    filter_upwards [Ioo_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1)] with s hs
    have hb := abs_le.mp (hbound s hs)
    exact ⟨(min_le_left _ _).trans (by linarith), (le_max_left _ _).trans' (by linarith)⟩
  have hF : ContinuousOn (Function.uncurry fun ξ (_ : ℝ) ↦ f (τ, ξ))
      (Icc A B ×ˢ Icc (t - 1) (t + 1)) :=
    (hf.comp (continuous_const.prodMk continuous_fst)).continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_continuousOn
    (F := fun ξ _ ↦ f (τ, ξ)) (Ft := fun _ _ ↦ 0)
    one_pos hF continuousOn_const (fun _ _ s _ ↦ hasDerivAt_const s _) hr_mem hu_mem
    (by simpa using (((hasDerivAt_id t).sub_const τ).const_mul a).const_sub x)
    (by simpa using (((hasDerivAt_id t).sub_const τ).const_mul a).const_add x)).congr_deriv
    (by simp; ring)

private lemma hasDerivAt_inner_snd (a : ℝ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) (t x τ : ℝ) :
    HasDerivAt (fun y ↦ ∫ ξ in (y - a * (t - τ))..(y + a * (t - τ)), f (τ, ξ))
      (f (τ, x + a * (t - τ)) - f (τ, x - a * (t - τ))) x := by
  set d : ℝ := |a * (t - τ)| + 1
  have habs := abs_le.mp (le_refl |a * (t - τ)|)
  have hr_mem : ∀ᶠ y in 𝓝 x, y - a * (t - τ) ∈ Icc (x - d) (x + d) := by
    filter_upwards [Ioo_mem_nhds (by linarith : x - 1 / 2 < x) (by linarith : x < x + 1 / 2)]
      with y hy
    exact ⟨by dsimp [d]; linarith [hy.1, habs.2], by dsimp [d]; linarith [hy.2, habs.1]⟩
  have hu_mem : ∀ᶠ y in 𝓝 x, y + a * (t - τ) ∈ Icc (x - d) (x + d) := by
    filter_upwards [Ioo_mem_nhds (by linarith : x - 1 / 2 < x) (by linarith : x < x + 1 / 2)]
      with y hy
    exact ⟨by dsimp [d]; linarith [hy.1, habs.1], by dsimp [d]; linarith [hy.2, habs.2]⟩
  have hF : ContinuousOn (Function.uncurry fun ξ (_ : ℝ) ↦ f (τ, ξ))
      (Icc (x - d) (x + d) ×ˢ Icc (x - 1) (x + 1)) :=
    (hf.comp (continuous_const.prodMk continuous_fst)).continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_continuousOn
    (F := fun ξ _ ↦ f (τ, ξ)) (Ft := fun _ _ ↦ 0)
    one_pos hF continuousOn_const (fun _ _ s _ ↦ hasDerivAt_const s _)
    hr_mem hu_mem ((hasDerivAt_id x).sub_const _) ((hasDerivAt_id x).add_const _)).congr_deriv
    (by simp)

private lemma hasDerivAt_waveDuhamel_fst {a : ℝ} (ha : 0 < a) {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) (t x : ℝ) :
    HasDerivAt (fun s ↦ waveDuhamel a f (s, x))
      ((1 / 2) * ∫ τ in (0 : ℝ)..t, (f (τ, x + a * (t - τ)) + f (τ, x - a * (t - τ)))) t := by
  set A : ℝ := min 0 (t - 1); set B : ℝ := max 0 (t + 1)
  set F : ℝ → ℝ → ℝ := fun τ s ↦ ∫ ξ in (x - a * (s - τ))..(x + a * (s - τ)), f (τ, ξ)
  set Ft : ℝ → ℝ → ℝ := fun τ s ↦ a * (f (τ, x + a * (s - τ)) + f (τ, x - a * (s - τ)))
  have ht_mem : ∀ᶠ s in 𝓝 t, s ∈ Icc A B :=
    Icc_mem_nhds (lt_of_le_of_lt (min_le_right 0 (t - 1)) (by linarith))
      (lt_of_lt_of_le (by linarith) (le_max_right 0 (t + 1)))
  have hF_cont : Continuous (Function.uncurry F) :=
    (continuous_inner_integral a hf).comp (continuous_fst.prodMk (continuous_snd.prodMk
      continuous_const))
  have hFt_cont : Continuous (Function.uncurry Ft) := by dsimp [Function.uncurry, Ft]; fun_prop
  have hd := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    one_pos hF_cont.continuousOn hFt_cont.continuousOn
    (fun τ _ s _ ↦ hasDerivAt_inner_fst a hf x s τ) ⟨min_le_left _ _, le_max_left _ _⟩ ht_mem
    (hasDerivAt_id t)
  refine (hd.const_mul (1 / (2 * a))).congr_deriv ?_
  have hFz : F t t = 0 := by simp [F]
  rw [hFz, zero_mul, zero_add]; dsimp [Ft]; rw [intervalIntegral.integral_const_mul]
  field_simp [ha.ne']

private lemma hasDerivAt_waveDuhamel_snd (a : ℝ) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (t x : ℝ) :
    HasDerivAt (fun y ↦ waveDuhamel a f (t, y))
      ((1 / (2 * a)) * ∫ τ in (0 : ℝ)..t,
        (f (τ, x + a * (t - τ)) - f (τ, x - a * (t - τ)))) x := by
  set A : ℝ := min 0 t; set B : ℝ := max 0 t
  set F : ℝ → ℝ → ℝ := fun τ y ↦ ∫ ξ in (y - a * (t - τ))..(y + a * (t - τ)), f (τ, ξ)
  set Fx : ℝ → ℝ → ℝ := fun τ y ↦ f (τ, y + a * (t - τ)) - f (τ, y - a * (t - τ))
  have h0 : (0 : ℝ) ∈ Icc A B := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht : t ∈ Icc A B := ⟨min_le_right _ _, le_max_right _ _⟩
  have hF_cont : Continuous (Function.uncurry F) :=
    (continuous_inner_integral a hf).comp (continuous_fst.prodMk (continuous_const.prodMk
      continuous_snd))
  have hFx_cont : Continuous (Function.uncurry Fx) := by dsimp [Function.uncurry, Fx]; fun_prop
  have hd := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    one_pos hF_cont.continuousOn hFx_cont.continuousOn
    (fun τ _ y _ ↦ hasDerivAt_inner_snd a hf t y τ) h0
    (Eventually.of_forall fun _ ↦ ht) (hasDerivAt_const x t)
  exact (hd.const_mul (1 / (2 * a))).congr_deriv (by simp [Fx])

/-- First partial derivative $\partial_t w$ of `waveDuhamel a f` for $a > 0$ and continuous $f$. -/
theorem partialFst_waveDuhamel {a : ℝ} (ha : 0 < a) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (p : ℝ × ℝ) :
    partialFst (waveDuhamel a f) p = (1 / 2) * ∫ τ in (0 : ℝ)..p.1,
      (f (τ, p.2 + a * (p.1 - τ)) + f (τ, p.2 - a * (p.1 - τ))) :=
  (hasDerivAt_waveDuhamel_fst ha hf p.1 p.2).deriv

/-- At $t = 0$, $\partial_t w(0, x) = 0$ for `waveDuhamel a f`. -/
theorem partialFst_waveDuhamel_zero_left {a : ℝ} (ha : 0 < a) {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) (x : ℝ) :
    partialFst (waveDuhamel a f) (0, x) = 0 := by simp [partialFst_waveDuhamel ha hf]

/-- Second partial derivative $\partial_x w$ of `waveDuhamel a f` for continuous $f$. -/
theorem partialSnd_waveDuhamel (a : ℝ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) (p : ℝ × ℝ) :
    partialSnd (waveDuhamel a f) p = (1 / (2 * a)) * ∫ τ in (0 : ℝ)..p.1,
      (f (τ, p.2 + a * (p.1 - τ)) - f (τ, p.2 - a * (p.1 - τ))) :=
  (hasDerivAt_waveDuhamel_snd a hf p.1 p.2).deriv

/-- At $t = 0$, $\partial_x w(0, x) = 0$ for `waveDuhamel a f`. -/
theorem partialSnd_waveDuhamel_zero_left (a : ℝ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    partialSnd (waveDuhamel a f) (0, x) = 0 := by simp [partialSnd_waveDuhamel a hf]

private lemma continuous_partialSnd_of_contDiff_one {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (partialSnd f) := by
  have hf_on : ContDiffOn ℝ ((0 : ℕ∞ω) + 1) f univ := by simpa using contDiffOn_univ.mpr hf
  exact (contDiffOn_univ.mp (hf_on.partialSnd isOpen_univ)).continuous

private lemma hasDerivAt_char_integral_fst (a σ : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (t x : ℝ) :
    HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s,
        (f (τ, x + a * (s - τ)) + σ * f (τ, x - a * (s - τ))))
      ((f (t, x) + σ * f (t, x)) + ∫ τ in (0 : ℝ)..t,
        a * (partialSnd f (τ, x + a * (t - τ)) - σ * partialSnd f (τ, x - a * (t - τ)))) t := by
  set A : ℝ := min 0 (t - 1); set B : ℝ := max 0 (t + 1)
  set G : ℝ → ℝ → ℝ := fun τ s ↦ f (τ, x + a * (s - τ)) + σ * f (τ, x - a * (s - τ))
  set Gt : ℝ → ℝ → ℝ := fun τ s ↦
    a * (partialSnd f (τ, x + a * (s - τ)) - σ * partialSnd f (τ, x - a * (s - τ)))
  have hf_on : ContDiffOn ℝ 1 f univ := contDiffOn_univ.mpr hf
  have hSnd_cont := continuous_partialSnd_of_contDiff_one hf; have hc := hf.continuous
  have hG_cont : Continuous (Function.uncurry G) := by dsimp [Function.uncurry, G]; fun_prop
  have hGt_cont : Continuous (Function.uncurry Gt) := by dsimp [Function.uncurry, Gt]; fun_prop
  have hderiv : ∀ τ ∈ Icc A B, ∀ s ∈ Icc (t - 1) (t + 1),
      HasDerivAt (fun u ↦ G τ u) (Gt τ s) s := fun τ _ s _ ↦ by
    have hd1 : HasDerivAt (fun u ↦ f (τ, x + a * (u - τ)))
        (a * partialSnd f (τ, x + a * (s - τ))) s :=
      (hasDerivAt_comp_curve isOpen_univ hf_on (mem_univ _)
        (hasDerivAt_const s τ) ((((hasDerivAt_id s).sub_const τ).const_mul a).const_add x)
        ).congr_deriv (by simp)
    have hd2 : HasDerivAt (fun u ↦ f (τ, x - a * (u - τ)))
        ((-a) * partialSnd f (τ, x - a * (s - τ))) s :=
      (hasDerivAt_comp_curve isOpen_univ hf_on (mem_univ _)
        (hasDerivAt_const s τ) ((((hasDerivAt_id s).sub_const τ).const_mul a).const_sub x)
        ).congr_deriv (by simp)
    exact (hd1.add (hd2.const_mul σ)).congr_deriv (by dsimp [Gt]; ring)
  have ht_mem : ∀ᶠ s in 𝓝 t, s ∈ Icc A B :=
    Icc_mem_nhds (lt_of_le_of_lt (min_le_right 0 (t - 1)) (by linarith))
      (lt_of_lt_of_le (by linarith) (le_max_right 0 (t + 1)))
  exact (intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    one_pos hG_cont.continuousOn hGt_cont.continuousOn hderiv ⟨min_le_left _ _, le_max_left _ _⟩
    ht_mem (hasDerivAt_id t)).congr_deriv (by simp [G, Gt])

private lemma hasDerivAt_char_integral_snd (a σ : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (t x : ℝ) :
    HasDerivAt (fun y ↦ ∫ τ in (0 : ℝ)..t,
        (f (τ, y + a * (t - τ)) + σ * f (τ, y - a * (t - τ))))
      (∫ τ in (0 : ℝ)..t,
        (partialSnd f (τ, x + a * (t - τ)) + σ * partialSnd f (τ, x - a * (t - τ)))) x := by
  set A : ℝ := min 0 t; set B : ℝ := max 0 t
  set G : ℝ → ℝ → ℝ := fun τ y ↦ f (τ, y + a * (t - τ)) + σ * f (τ, y - a * (t - τ))
  set Gx : ℝ → ℝ → ℝ := fun τ y ↦
    partialSnd f (τ, y + a * (t - τ)) + σ * partialSnd f (τ, y - a * (t - τ))
  have hf_on : ContDiffOn ℝ 1 f univ := contDiffOn_univ.mpr hf
  have hSnd_cont := continuous_partialSnd_of_contDiff_one hf; have hc := hf.continuous
  have hG_cont : Continuous (Function.uncurry G) := by dsimp [Function.uncurry, G]; fun_prop
  have hGx_cont : Continuous (Function.uncurry Gx) := by dsimp [Function.uncurry, Gx]; fun_prop
  have hderiv : ∀ τ ∈ Icc A B, ∀ y ∈ Icc (x - 1) (x + 1),
      HasDerivAt (fun u ↦ G τ u) (Gx τ y) y := fun τ _ y _ ↦ by
    have hd1 : HasDerivAt (fun u ↦ f (τ, u + a * (t - τ)))
        (partialSnd f (τ, y + a * (t - τ))) y :=
      (hasDerivAt_comp_curve isOpen_univ hf_on (mem_univ _)
        (hasDerivAt_const y τ) ((hasDerivAt_id y).add_const (a * (t - τ)))).congr_deriv (by simp)
    have hd2 : HasDerivAt (fun u ↦ f (τ, u - a * (t - τ)))
        (partialSnd f (τ, y - a * (t - τ))) y :=
      (hasDerivAt_comp_curve isOpen_univ hf_on (mem_univ _)
        (hasDerivAt_const y τ) ((hasDerivAt_id y).sub_const (a * (t - τ)))).congr_deriv (by simp)
    exact (hd1.add (hd2.const_mul σ)).congr_deriv (by dsimp [Gx])
  have h0 : (0 : ℝ) ∈ Icc A B := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht : t ∈ Icc A B := ⟨min_le_right _ _, le_max_right _ _⟩
  exact (intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    one_pos hG_cont.continuousOn hGx_cont.continuousOn hderiv h0
    (Eventually.of_forall fun _ ↦ ht) (hasDerivAt_const x t)).congr_deriv (by simp [Gx])

private lemma hasDerivAt_partialFst_waveDuhamel_fst {a : ℝ} (ha : 0 < a) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (t x : ℝ) :
    HasDerivAt (fun s ↦ partialFst (waveDuhamel a f) (s, x))
      (f (t, x) + (a / 2) * ∫ τ in (0 : ℝ)..t,
        (partialSnd f (τ, x + a * (t - τ)) - partialSnd f (τ, x - a * (t - τ)))) t := by
  have hcongr : (fun s ↦ partialFst (waveDuhamel a f) (s, x)) = fun s ↦ (1 / 2) *
      ∫ τ in (0 : ℝ)..s, (f (τ, x + a * (s - τ)) + 1 * f (τ, x - a * (s - τ))) := by
    ext s; simpa using partialFst_waveDuhamel ha hf.continuous (s, x)
  rw [hcongr]
  refine ((hasDerivAt_char_integral_fst a 1 hf t x).const_mul (1 / 2)).congr_deriv ?_
  simp only [one_mul, intervalIntegral.integral_const_mul]; ring

private lemma hasDerivAt_partialFst_waveDuhamel_snd {a : ℝ} (ha : 0 < a) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (t x : ℝ) :
    HasDerivAt (fun y ↦ partialFst (waveDuhamel a f) (t, y))
      ((1 / 2) * ∫ τ in (0 : ℝ)..t,
        (partialSnd f (τ, x + a * (t - τ)) + partialSnd f (τ, x - a * (t - τ)))) x := by
  have hcongr : (fun y ↦ partialFst (waveDuhamel a f) (t, y)) = fun y ↦ (1 / 2) *
      ∫ τ in (0 : ℝ)..t, (f (τ, y + a * (t - τ)) + 1 * f (τ, y - a * (t - τ))) := by
    ext y; simpa using partialFst_waveDuhamel ha hf.continuous (t, y)
  rw [hcongr]
  exact ((hasDerivAt_char_integral_snd a 1 hf t x).const_mul (1 / 2)).congr_deriv (by simp)

private lemma hasDerivAt_partialSnd_waveDuhamel_snd (a : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (t x : ℝ) :
    HasDerivAt (fun y ↦ partialSnd (waveDuhamel a f) (t, y))
      ((1 / (2 * a)) * ∫ τ in (0 : ℝ)..t,
        (partialSnd f (τ, x + a * (t - τ)) - partialSnd f (τ, x - a * (t - τ)))) x := by
  have hcongr : (fun y ↦ partialSnd (waveDuhamel a f) (t, y)) = fun y ↦ (1 / (2 * a)) *
      ∫ τ in (0 : ℝ)..t, (f (τ, y + a * (t - τ)) + (-1) * f (τ, y - a * (t - τ))) := by
    ext y; rw [partialSnd_waveDuhamel a hf.continuous (t, y)]; congr 2; ext τ; ring
  rw [hcongr]
  refine ((hasDerivAt_char_integral_snd a (-1) hf t x).const_mul (1 / (2 * a))).congr_deriv ?_
  congr 2; ext τ; ring

private lemma hasDerivAt_partialSnd_waveDuhamel_fst {a : ℝ} (ha : 0 < a) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (t x : ℝ) :
    HasDerivAt (fun s ↦ partialSnd (waveDuhamel a f) (s, x))
      ((1 / 2) * ∫ τ in (0 : ℝ)..t,
        (partialSnd f (τ, x + a * (t - τ)) + partialSnd f (τ, x - a * (t - τ)))) t := by
  have hcongr : (fun s ↦ partialSnd (waveDuhamel a f) (s, x)) = fun s ↦ (1 / (2 * a)) *
      ∫ τ in (0 : ℝ)..s, (f (τ, x + a * (s - τ)) + (-1) * f (τ, x - a * (s - τ))) := by
    ext s; rw [partialSnd_waveDuhamel a hf.continuous (s, x)]; congr 2; ext τ; ring
  rw [hcongr]
  refine ((hasDerivAt_char_integral_fst a (-1) hf t x).const_mul (1 / (2 * a))).congr_deriv ?_
  have hint_eq : (∫ τ in (0 : ℝ)..t,
      a * (partialSnd f (τ, x + a * (t - τ)) - (-1) * partialSnd f (τ, x - a * (t - τ)))) =
      a * ∫ τ in (0 : ℝ)..t,
        (partialSnd f (τ, x + a * (t - τ)) + partialSnd f (τ, x - a * (t - τ))) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext τ; ring
  rw [hint_eq]; field_simp [ha.ne']; ring

/-- Second time partial derivative $\partial_t^2 w$ of `waveDuhamel a f`. -/
theorem partialFst_partialFst_waveDuhamel {a : ℝ} (ha : 0 < a) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (p : ℝ × ℝ) :
    partialFst (partialFst (waveDuhamel a f)) p = f p + (a / 2) * ∫ τ in (0 : ℝ)..p.1,
      (partialSnd f (τ, p.2 + a * (p.1 - τ)) - partialSnd f (τ, p.2 - a * (p.1 - τ))) :=
  (hasDerivAt_partialFst_waveDuhamel_fst ha hf p.1 p.2).deriv

/-- At $t = 0$, $\partial_t^2 w(0, x) = f(0, x)$ for `waveDuhamel a f`. -/
theorem partialFst_partialFst_waveDuhamel_zero_left {a : ℝ} (ha : 0 < a) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (x : ℝ) :
    partialFst (partialFst (waveDuhamel a f)) (0, x) = f (0, x) := by
  simp [partialFst_partialFst_waveDuhamel ha hf]

/-- Second spatial partial derivative $\partial_x^2 w$ of `waveDuhamel a f`. -/
theorem partialSnd_partialSnd_waveDuhamel (a : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (p : ℝ × ℝ) :
    partialSnd (partialSnd (waveDuhamel a f)) p = (1 / (2 * a)) * ∫ τ in (0 : ℝ)..p.1,
      (partialSnd f (τ, p.2 + a * (p.1 - τ)) - partialSnd f (τ, p.2 - a * (p.1 - τ))) :=
  (hasDerivAt_partialSnd_waveDuhamel_snd a hf p.1 p.2).deriv

/-- Mixed partial derivative $\partial_x (\partial_t w)$ of `waveDuhamel a f`. -/
theorem partialSnd_partialFst_waveDuhamel {a : ℝ} (ha : 0 < a) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (p : ℝ × ℝ) :
    partialSnd (partialFst (waveDuhamel a f)) p = (1 / 2) * ∫ τ in (0 : ℝ)..p.1,
      (partialSnd f (τ, p.2 + a * (p.1 - τ)) + partialSnd f (τ, p.2 - a * (p.1 - τ))) :=
  (hasDerivAt_partialFst_waveDuhamel_snd ha hf p.1 p.2).deriv

/-- Mixed partial derivative $\partial_t (\partial_x w)$ of `waveDuhamel a f`. -/
theorem partialFst_partialSnd_waveDuhamel {a : ℝ} (ha : 0 < a) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (p : ℝ × ℝ) :
    partialFst (partialSnd (waveDuhamel a f)) p = (1 / 2) * ∫ τ in (0 : ℝ)..p.1,
      (partialSnd f (τ, p.2 + a * (p.1 - τ)) + partialSnd f (τ, p.2 - a * (p.1 - τ))) :=
  (hasDerivAt_partialSnd_waveDuhamel_fst ha hf p.1 p.2).deriv

/-- Global $C^2(\mathbb{R}^2)$ regularity of `waveDuhamel a f` when $a > 0$ and
$f \in C^1(\mathbb{R}^2)$. -/
theorem contDiff_two_waveDuhamel {a : ℝ} (ha : 0 < a) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 2 (waveDuhamel a f) := by
  have hSnd_cont := continuous_partialSnd_of_contDiff_one hf
  have hcont_char : ∀ (b : ℝ),
      Continuous (fun p : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..p.1, partialSnd f (τ, p.2 + b * (p.1 - τ))) := by
    intro b
    let G : (ℝ × ℝ) → ℝ → ℝ := fun p τ ↦ partialSnd f (τ, p.2 + b * (p.1 - τ))
    have hG : Continuous (Function.uncurry G) := by dsimp [Function.uncurry, G]; fun_prop
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG continuous_fst
  have hint_char : ∀ (b : ℝ) (p : ℝ × ℝ),
      IntervalIntegrable (fun τ ↦ partialSnd f (τ, p.2 + b * (p.1 - τ))) volume 0 p.1 := fun b p ↦
    (hSnd_cont.comp (continuous_id.prodMk (by fun_prop))).intervalIntegrable _ _
  have hc_plus := hcont_char a
  have hc_minus : Continuous (fun p : ℝ × ℝ ↦
      ∫ τ in (0 : ℝ)..p.1, partialSnd f (τ, p.2 - a * (p.1 - τ))) :=
    (hcont_char (-a)).congr fun p ↦ intervalIntegral.integral_congr fun τ _ ↦ by
      congr 1; ext <;> simp [sub_eq_add_neg, neg_mul]
  have hint_minus : ∀ p : ℝ × ℝ,
      IntervalIntegrable (fun τ ↦ partialSnd f (τ, p.2 - a * (p.1 - τ))) volume 0 p.1 := fun p ↦
    (hint_char (-a) p).congr fun τ _ ↦ by congr 1; ext <;> simp [sub_eq_add_neg, neg_mul]
  have hc_fst_fst : Continuous (partialFst (partialFst (waveDuhamel a f))) := by
    have heq : partialFst (partialFst (waveDuhamel a f)) = fun p ↦ f p + (a / 2) *
        ((∫ τ in (0 : ℝ)..p.1, partialSnd f (τ, p.2 + a * (p.1 - τ))) -
          ∫ τ in (0 : ℝ)..p.1, partialSnd f (τ, p.2 - a * (p.1 - τ))) := funext fun p ↦ by
      rw [partialFst_partialFst_waveDuhamel ha hf p,
        intervalIntegral.integral_sub (hint_char a p) (hint_minus p)]
    rw [heq]; exact hf.continuous.add (continuous_const.mul (hc_plus.sub hc_minus))
  have hc_snd_fst : Continuous (partialSnd (partialFst (waveDuhamel a f))) := by
    have heq : partialSnd (partialFst (waveDuhamel a f)) = fun p ↦ (1 / 2) *
        ((∫ τ in (0 : ℝ)..p.1, partialSnd f (τ, p.2 + a * (p.1 - τ))) +
          ∫ τ in (0 : ℝ)..p.1, partialSnd f (τ, p.2 - a * (p.1 - τ))) := funext fun p ↦ by
      rw [partialSnd_partialFst_waveDuhamel ha hf p,
        intervalIntegral.integral_add (hint_char a p) (hint_minus p)]
    rw [heq]; exact continuous_const.mul (hc_plus.add hc_minus)
  have hc_fst_snd : Continuous (partialFst (partialSnd (waveDuhamel a f))) :=
    hc_snd_fst.congr fun p ↦ by
      rw [partialFst_partialSnd_waveDuhamel ha hf p, partialSnd_partialFst_waveDuhamel ha hf p]
  have hc_snd_snd : Continuous (partialSnd (partialSnd (waveDuhamel a f))) := by
    have heq : partialSnd (partialSnd (waveDuhamel a f)) = fun p ↦ (1 / (2 * a)) *
        ((∫ τ in (0 : ℝ)..p.1, partialSnd f (τ, p.2 + a * (p.1 - τ))) -
          ∫ τ in (0 : ℝ)..p.1, partialSnd f (τ, p.2 - a * (p.1 - τ))) := funext fun p ↦ by
      rw [partialSnd_partialSnd_waveDuhamel a hf p,
        intervalIntegral.integral_sub (hint_char a p) (hint_minus p)]
    rw [heq]; exact continuous_const.mul (hc_plus.sub hc_minus)
  have hcd_fst : ContDiff ℝ 1 (partialFst (waveDuhamel a f)) :=
    contDiff_one_of_continuous_partials
      (fun p ↦ (hasDerivAt_partialFst_waveDuhamel_fst ha hf p.1 p.2).differentiableAt)
      (fun p ↦ (hasDerivAt_partialFst_waveDuhamel_snd ha hf p.1 p.2).differentiableAt)
      hc_fst_fst hc_snd_fst
  have hcd_snd : ContDiff ℝ 1 (partialSnd (waveDuhamel a f)) :=
    contDiff_one_of_continuous_partials
      (fun p ↦ (hasDerivAt_partialSnd_waveDuhamel_fst ha hf p.1 p.2).differentiableAt)
      (fun p ↦ (hasDerivAt_partialSnd_waveDuhamel_snd a hf p.1 p.2).differentiableAt)
      hc_fst_snd hc_snd_snd
  have hfderiv : ∀ p : ℝ × ℝ, HasFDerivAt (waveDuhamel a f)
      (partialFst (waveDuhamel a f) p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialSnd (waveDuhamel a f) p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := fun p ↦
    hasFDerivAt_of_continuousAt_partials
      (fun q ↦ (hasDerivAt_waveDuhamel_fst ha hf.continuous q.1 q.2).congr_deriv
        (partialFst_waveDuhamel ha hf.continuous q).symm)
      (fun q ↦ (hasDerivAt_waveDuhamel_snd a hf.continuous q.1 q.2).congr_deriv
        (partialSnd_waveDuhamel a hf.continuous q).symm)
      hcd_fst.continuous.continuousAt hcd_snd.continuous.continuousAt
  rw [← contDiffOn_univ, show (2 : ℕ∞ω) = 1 + 1 from rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen isOpen_univ]
  refine ⟨fun p _ ↦ (hfderiv p).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by simp), ?_⟩
  rw [contDiffOn_univ, show fderiv ℝ (waveDuhamel a f) = _ from funext fun p ↦ (hfderiv p).fderiv]
  exact (hcd_fst.smul contDiff_const).add (hcd_snd.smul contDiff_const)

/-- Inhomogeneous wave PDE identity for `waveDuhamel`: if $a > 0$ and $f \in C^1(\mathbb{R}^2)$,
then $(\partial_t^2 - a^2 \partial_x^2)(\mathrm{waveDuhamel}\;a\;f) = f$ on $\mathbb{R}^2$. -/
theorem waveDuhamel_pde {a : ℝ} (ha : 0 < a) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ∀ p : ℝ × ℝ,
      partialFst (partialFst (waveDuhamel a f)) p -
        a ^ 2 * partialSnd (partialSnd (waveDuhamel a f)) p = f p := fun p ↦ by
  rw [partialFst_partialFst_waveDuhamel ha hf p, partialSnd_partialSnd_waveDuhamel a hf p]
  field_simp [ha.ne']; ring

/-! ### 3. Explicit Hestenes $C^1$ Extension from the Closed Curvilinear Half-Strip -/

private lemma extendCurveLeft_lt_aux {l g0 : ℝ} {γ : ℝ → ℝ}
    (hγl : ∀ t ∈ Ici 0, γ t < l) (t : ℝ) :
    (if 0 ≤ t then γ t else γ 0 + (g0 * t) / (1 - (2 * (|g0| + 1) / (l - γ 0)) * t)) < l := by
  by_cases ht : 0 ≤ t
  · simp only [ht, ↓reduceIte]; exact hγl t ht
  · simp only [ht, ↓reduceIte]; push Not at ht
    have h0lt : 0 < l - γ 0 := sub_pos.mpr (hγl 0 self_mem_Ici)
    set K := 2 * (|g0| + 1) / (l - γ 0)
    have hK_pos : 0 < K := div_pos (by positivity) h0lt
    have hden0 : 0 < 1 - K * t := by nlinarith
    have hnum_le : g0 * t ≤ |g0| * (-t) := by
      have h1 : g0 * t ≤ |g0 * t| := le_abs_self _; rwa [abs_mul, abs_of_neg ht] at h1
    have hfrac_le : (g0 * t) / (1 - K * t) ≤ (|g0| + 1) * (-t) / (1 - K * t) :=
      div_le_div_of_nonneg_right (by nlinarith [abs_nonneg g0]) hden0.le
    have hfrac_lt : (|g0| + 1) * (-t) / (1 - K * t) < (l - γ 0) / 2 := by
      rw [div_lt_div_iff₀ hden0 two_pos]
      have hK_def : K * (l - γ 0) = 2 * (|g0| + 1) := div_mul_cancel₀ _ h0lt.ne'
      nlinarith
    linarith

private lemma contDiff_one_extendCurveLeft_aux {l : ℝ} {γ : ℝ → ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Ici 0)) (hγl : ∀ t ∈ Ici 0, γ t < l) :
    ContDiff ℝ 1 (fun t ↦
      let g0 := derivWithin γ (Ici 0) 0; let K := 2 * (|g0| + 1) / (l - γ 0)
      if 0 ≤ t then γ t else γ 0 + (g0 * t) / (1 - K * t)) := by
  have h0lt : 0 < l - γ 0 := sub_pos.mpr (hγl 0 self_mem_Ici)
  set g0 := derivWithin γ (Ici 0) 0; set K := 2 * (|g0| + 1) / (l - γ 0)
  have hK_pos : 0 < K := div_pos (by positivity) h0lt
  set γExt : ℝ → ℝ := fun t ↦ if 0 ≤ t then γ t else γ 0 + (g0 * t) / (1 - K * t)
  set φ : ℝ → ℝ := fun t ↦ γ 0 + (g0 * t) / (1 - K * t)
  set dφ : ℝ → ℝ := fun t ↦ g0 / (1 - K * t) ^ 2
  set D : ℝ → ℝ := fun t ↦ if 0 ≤ t then derivWithin γ (Ici 0) t else dφ t
  have hden_pos : ∀ t ≤ 0, 0 < 1 - K * t := fun t ht ↦ by nlinarith
  have hφ_deriv : ∀ t ≤ 0, HasDerivAt φ (dφ t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s ↦ g0 * s) g0 t := by simpa using (hasDerivAt_id t).const_mul g0
    have h2 : HasDerivAt (fun s ↦ 1 - K * s) (-K) t := by
      simpa using ((hasDerivAt_id t).const_mul K).const_sub 1
    exact ((h1.div h2 (hden_pos t ht).ne').const_add (γ 0)).congr_deriv (by dsimp [dφ]; ring)
  have h_right : ∀ t ≥ 0, HasDerivWithinAt γExt (D t) (Ici 0) t := fun t ht ↦
    ((hγ.differentiableOn one_ne_zero t ht).hasDerivWithinAt.congr
      (fun s (hs : 0 ≤ s) ↦ by simp [γExt, hs]) (by simp [γExt, ht])).congr_deriv (by simp [D, ht])
  have h_left : ∀ t ≤ 0, HasDerivWithinAt γExt (D t) (Iic 0) t := fun t ht ↦ by
    have heq_on : ∀ s ∈ Iic 0, γExt s = φ s := fun s (hs : s ≤ 0) ↦ by
      rcases lt_or_eq_of_le hs with hlt | rfl <;> simp [γExt, φ, not_le.mpr, *]
    refine ((hφ_deriv t ht).hasDerivWithinAt.congr heq_on (heq_on t ht)).congr_deriv ?_
    rcases lt_or_eq_of_le ht with hlt | rfl <;> simp [D, dφ, g0, not_le.mpr, *]
  have h_all : ∀ t : ℝ, HasDerivAt γExt (D t) t := fun t ↦ by
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exact (h_left t hlt.le).hasDerivAt (Iic_mem_nhds hlt)
    · have hu := (h_left 0 le_rfl).union (h_right 0 le_rfl)
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
    · exact (h_right t hgt.le).hasDerivAt (Ici_mem_nhds hgt)
  have hD_cont : Continuous D :=
    continuous_if_le continuous_const continuous_id
      (hγ.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl)
      (continuousOn_const.div
        ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 2)
        fun t ht ↦ pow_ne_zero 2 (hden_pos t ht).ne')
      (fun t ht ↦ by subst ht; simp [dφ, g0])
  rw [contDiff_one_iff_deriv]
  exact ⟨fun t ↦ (h_all t).differentiableAt, hD_cont.congr fun t ↦ ((h_all t).deriv).symm⟩

private lemma contDiffOn_one_of_piecewise_le {S : Set (ℝ × ℝ)} (hSu : UniqueDiffOn ℝ S)
    {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) (c : ℝ)
    (hSle : UniqueDiffOn ℝ {p ∈ S | φ p ≤ c}) (hSge : UniqueDiffOn ℝ {p ∈ S | c ≤ φ p})
    {G G_le G_ge : ℝ × ℝ → ℝ}
    (hcd_le : ContDiffOn ℝ 1 G_le {p ∈ S | φ p ≤ c})
    (hcd_ge : ContDiffOn ℝ 1 G_ge {p ∈ S | c ≤ φ p})
    (heq_le : ∀ p ∈ S, φ p ≤ c → G p = G_le p)
    (heq_ge : ∀ p ∈ S, c ≤ φ p → G p = G_ge p)
    (hderiv_eq : ∀ p ∈ S, φ p = c →
      fderivWithin ℝ G_le {q ∈ S | φ q ≤ c} p = fderivWithin ℝ G_ge {q ∈ S | c ≤ φ q} p) :
    ContDiffOn ℝ 1 G S := by
  classical
  set L : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ := fun p ↦
    if φ p ≤ c then fderivWithin ℝ G_le {q ∈ S | φ q ≤ c} p
    else fderivWithin ℝ G_ge {q ∈ S | c ≤ φ q} p
  have hunion : S = {p ∈ S | φ p ≤ c} ∪ {p ∈ S | c ≤ φ p} := by
    ext p; exact ⟨fun hp ↦ (le_total (φ p) c).imp (fun h ↦ ⟨hp, h⟩) (fun h ↦ ⟨hp, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hnhds_le : ∀ p, φ p < c → {q ∈ S | φ q ≤ c} ∈ 𝓝[S] p := fun p hlt ↦
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨{q | φ q < c}, (isOpen_lt hφ continuous_const).mem_nhds hlt, fun _ hq ↦ ⟨hq.2, hq.1.le⟩⟩
  have hnhds_ge : ∀ p, c < φ p → {q ∈ S | c ≤ φ q} ∈ 𝓝[S] p := fun p hgt ↦
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨{q | c < φ q}, (isOpen_lt continuous_const hφ).mem_nhds hgt, fun _ hq ↦ ⟨hq.2, hq.1.le⟩⟩
  have hhas_le : ∀ p ∈ S, φ p ≤ c → HasFDerivWithinAt G (L p) {q ∈ S | φ q ≤ c} p :=
    fun p hp hle ↦ by
      simpa [L, hle] using ((hcd_le.differentiableOn one_ne_zero p ⟨hp, hle⟩).hasFDerivWithinAt
        ).congr (fun q hq ↦ heq_le q hq.1 hq.2) (heq_le p hp hle)
  have hhas_ge : ∀ p ∈ S, c ≤ φ p → HasFDerivWithinAt G (L p) {q ∈ S | c ≤ φ q} p :=
    fun p hp hge ↦ by
      have hd := ((hcd_ge.differentiableOn one_ne_zero p ⟨hp, hge⟩).hasFDerivWithinAt).congr
        (fun q hq ↦ heq_ge q hq.1 hq.2) (heq_ge p hp hge)
      by_cases hle : φ p ≤ c
      · simpa [L, hle, hderiv_eq p hp (le_antisymm hle hge)] using hd
      · simpa [L, hle] using hd
  have hhas : ∀ p ∈ S, HasFDerivWithinAt G (L p) S p := fun p hp ↦ by
    rcases lt_trichotomy (φ p) c with hlt | heq_c | hgt
    · exact (hhas_le p hp hlt.le).mono_of_mem_nhdsWithin (hnhds_le p hlt)
    · exact hunion ▸ (hhas_le p hp heq_c.le).union (hhas_ge p hp heq_c.ge)
    · exact (hhas_ge p hp hgt.le).mono_of_mem_nhdsWithin (hnhds_ge p hgt)
  have hL_cont_le : ContinuousOn L {p ∈ S | φ p ≤ c} :=
    (hcd_le.continuousOn_fderivWithin hSle le_rfl).congr fun p hp ↦ by simp [L, hp.2]
  have hL_cont_ge : ContinuousOn L {p ∈ S | c ≤ φ p} :=
    (hcd_ge.continuousOn_fderivWithin hSge le_rfl).congr fun p hp ↦ by
      by_cases hle : φ p ≤ c
      · simp [L, hle, hderiv_eq p hp.1 (le_antisymm hle hp.2)]
      · simp [L, hle]
  have hL_cont : ContinuousOn L S := fun p hp ↦ by
    rcases lt_trichotomy (φ p) c with hlt | heq_c | hgt
    · exact (hL_cont_le p ⟨hp, hlt.le⟩).mono_of_mem_nhdsWithin (hnhds_le p hlt)
    · rw [ContinuousWithinAt, hunion, nhdsWithin_union, tendsto_sup]
      exact ⟨hL_cont_le p ⟨hp, heq_c.le⟩, hL_cont_ge p ⟨hp, heq_c.ge⟩⟩
    · exact (hL_cont_ge p ⟨hp, hgt.le⟩).mono_of_mem_nhdsWithin (hnhds_ge p hgt)
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hSu]
  exact ⟨fun h ↦ absurd h (by simp), L, contDiffOn_zero.mpr hL_cont, hhas⟩

private lemma hasFDerivWithinAt_hestenes_snd {S T : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    {L : (ℝ × ℝ) →L[ℝ] ℝ} {u₁ u₂ : ℝ → ℝ} {t y₀ : ℝ} (hF : HasFDerivWithinAt F L T (t, y₀))
    (hu₁ : HasDerivAt u₁ (-1) y₀) (hu₂ : HasDerivAt u₂ (-2) y₀)
    (hu₁_eq : u₁ y₀ = y₀) (hu₂_eq : u₂ y₀ = y₀)
    (hm₁ : MapsTo (fun q : ℝ × ℝ ↦ (q.1, u₁ q.2)) S T)
    (hm₂ : MapsTo (fun q : ℝ × ℝ ↦ (q.1, u₂ q.2)) S T) :
    HasFDerivWithinAt (fun q : ℝ × ℝ ↦ 3 * F (q.1, u₁ q.2) - 2 * F (q.1, u₂ q.2)) L S (t, y₀) := by
  have hfst_d : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (.fst ℝ ℝ ℝ) (t, y₀) := hasFDerivAt_fst
  have hsnd_d : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (.snd ℝ ℝ ℝ) (t, y₀) := hasFDerivAt_snd
  have hΦ₁ : HasFDerivWithinAt (fun q : ℝ × ℝ ↦ (q.1, u₁ q.2))
      (ContinuousLinearMap.prod (.fst ℝ ℝ ℝ) ((-1 : ℝ) • .snd ℝ ℝ ℝ)) S (t, y₀) :=
    (hfst_d.prodMk (hu₁.hasFDerivAt.comp (t, y₀) hsnd_d)).hasFDerivWithinAt.congr_fderiv
      (by ext <;> simp)
  have hΦ₂ : HasFDerivWithinAt (fun q : ℝ × ℝ ↦ (q.1, u₂ q.2))
      (ContinuousLinearMap.prod (.fst ℝ ℝ ℝ) ((-2 : ℝ) • .snd ℝ ℝ ℝ)) S (t, y₀) :=
    (hfst_d.prodMk (hu₂.hasFDerivAt.comp (t, y₀) hsnd_d)).hasFDerivWithinAt.congr_fderiv
      (by ext <;> simp)
  refine (((congrArg (Prod.mk t) hu₁_eq ▸ hF).comp (t, y₀) hΦ₁ hm₁).const_smul (3 : ℝ) |>.sub
    (((congrArg (Prod.mk t) hu₂_eq ▸ hF).comp (t, y₀) hΦ₂ hm₂).const_smul (2 : ℝ))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨v1, v2⟩ ↦ ?_
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  have h1 : ((v1, -1 * v2) : ℝ × ℝ) = (v1, 0) - (0, v2) := by ext <;> simp
  have h2 : ((v1, -2 * v2) : ℝ × ℝ) = (v1, 0) - (2 : ℝ) • ((0, v2) : ℝ × ℝ) := by ext <;> simp
  have h0 : ((v1, v2) : ℝ × ℝ) = (v1, 0) + (0, v2) := by ext <;> simp
  rw [h1, h2, h0, map_sub, map_sub, map_smul, map_add, smul_eq_mul]; ring

private lemma hasFDerivWithinAt_hestenes_fst {S T : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    {L : (ℝ × ℝ) →L[ℝ] ℝ} {u₁ u₂ : ℝ → ℝ} {t₀ y : ℝ} (hF : HasFDerivWithinAt F L T (t₀, y))
    (hu₁ : HasDerivAt u₁ (-1) t₀) (hu₂ : HasDerivAt u₂ (-2) t₀)
    (hu₁_eq : u₁ t₀ = t₀) (hu₂_eq : u₂ t₀ = t₀)
    (hm₁ : MapsTo (fun q : ℝ × ℝ ↦ (u₁ q.1, q.2)) S T)
    (hm₂ : MapsTo (fun q : ℝ × ℝ ↦ (u₂ q.1, q.2)) S T) :
    HasFDerivWithinAt (fun q : ℝ × ℝ ↦ 3 * F (u₁ q.1, q.2) - 2 * F (u₂ q.1, q.2)) L S (t₀, y) := by
  have hfst_d : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (.fst ℝ ℝ ℝ) (t₀, y) := hasFDerivAt_fst
  have hsnd_d : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (.snd ℝ ℝ ℝ) (t₀, y) := hasFDerivAt_snd
  have hΨ₁ : HasFDerivWithinAt (fun q : ℝ × ℝ ↦ (u₁ q.1, q.2))
      (ContinuousLinearMap.prod ((-1 : ℝ) • .fst ℝ ℝ ℝ) (.snd ℝ ℝ ℝ)) S (t₀, y) :=
    ((hu₁.hasFDerivAt.comp (t₀, y) hfst_d).prodMk hsnd_d).hasFDerivWithinAt.congr_fderiv
      (by ext <;> simp)
  have hΨ₂ : HasFDerivWithinAt (fun q : ℝ × ℝ ↦ (u₂ q.1, q.2))
      (ContinuousLinearMap.prod ((-2 : ℝ) • .fst ℝ ℝ ℝ) (.snd ℝ ℝ ℝ)) S (t₀, y) :=
    ((hu₂.hasFDerivAt.comp (t₀, y) hfst_d).prodMk hsnd_d).hasFDerivWithinAt.congr_fderiv
      (by ext <;> simp)
  refine (((congrArg (fun s ↦ (s, y)) hu₁_eq ▸ hF).comp (t₀, y) hΨ₁ hm₁).const_smul (3 : ℝ) |>.sub
    (((congrArg (fun s ↦ (s, y)) hu₂_eq ▸ hF).comp (t₀, y) hΨ₂ hm₂).const_smul
      (2 : ℝ))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨v1, v2⟩ ↦ ?_
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  have h1 : ((-1 * v1, v2) : ℝ × ℝ) = (0, v2) - (v1, 0) := by ext <;> simp
  have h2 : ((-2 * v1, v2) : ℝ × ℝ) = (0, v2) - (2 : ℝ) • ((v1, 0) : ℝ × ℝ) := by ext <;> simp
  have h0 : ((v1, v2) : ℝ × ℝ) = (v1, 0) + (0, v2) := by ext <;> simp
  rw [h1, h2, h0, map_sub, map_sub, map_smul, map_add, smul_eq_mul]; ring

/-- Explicit Hestenes $C^1$ extension of $f$ from the closed curvilinear half-strip
$\overline{Q} = \{ (t, x) \in \mathbb{R}^2 \mid 0 \le t \wedge \gamma(t) \le x \le l \}$ to
$\mathbb{R}^2$ via curve extension, strip flattening, and rational-squashed Hestenes reflection. -/
noncomputable def extendC1CurvilinearStrip (l : ℝ) (γ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  let g0 := derivWithin γ (Ici 0) 0; let K := 2 * (|g0| + 1) / (l - γ 0)
  let γExt : ℝ → ℝ := fun t ↦ if 0 ≤ t then γ t else γ 0 + (g0 * t) / (1 - K * t)
  let F₀ : ℝ × ℝ → ℝ := fun q ↦ f (q.1, γ q.1 + q.2 * (l - γ q.1))
  let F₁ : ℝ × ℝ → ℝ := fun q ↦
    if q.2 < 0 then 3 * F₀ (q.1, (-q.2) / (1 - 2 * q.2)) - 2 * F₀ (q.1, (-2 * q.2) / (1 - 4 * q.2))
    else if q.2 ≤ 1 then F₀ q
    else 3 * F₀ (q.1, 1 - (q.2 - 1) / (1 + 2 * (q.2 - 1))) -
      2 * F₀ (q.1, 1 - 2 * (q.2 - 1) / (1 + 4 * (q.2 - 1)))
  let F₂ : ℝ × ℝ → ℝ := fun q ↦
    if 0 ≤ q.1 then F₁ q else 3 * F₁ (-q.1, q.2) - 2 * F₁ (-2 * q.1, q.2)
  F₂ (p.1, (p.2 - γExt p.1) / (l - γExt p.1))

/-- Definitional unfolding of `extendC1CurvilinearStrip`. -/
theorem extendC1CurvilinearStrip_def (l : ℝ) (γ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    extendC1CurvilinearStrip l γ f p =
      let g0 := derivWithin γ (Ici 0) 0; let K := 2 * (|g0| + 1) / (l - γ 0)
      let γExt : ℝ → ℝ := fun t ↦ if 0 ≤ t then γ t else γ 0 + (g0 * t) / (1 - K * t)
      let F₀ : ℝ × ℝ → ℝ := fun q ↦ f (q.1, γ q.1 + q.2 * (l - γ q.1))
      let F₁ : ℝ × ℝ → ℝ := fun q ↦
        if q.2 < 0 then
          3 * F₀ (q.1, (-q.2) / (1 - 2 * q.2)) - 2 * F₀ (q.1, (-2 * q.2) / (1 - 4 * q.2))
        else if q.2 ≤ 1 then F₀ q
        else 3 * F₀ (q.1, 1 - (q.2 - 1) / (1 + 2 * (q.2 - 1))) -
          2 * F₀ (q.1, 1 - 2 * (q.2 - 1) / (1 + 4 * (q.2 - 1)))
      let F₂ : ℝ × ℝ → ℝ := fun q ↦
        if 0 ≤ q.1 then F₁ q else 3 * F₁ (-q.1, q.2) - 2 * F₁ (-2 * q.1, q.2)
      F₂ (p.1, (p.2 - γExt p.1) / (l - γExt p.1)) := rfl

/-- On the closed curvilinear half-strip $\{ p \in \mathbb{R}^2 \mid 0 \le p.1 \wedge
\gamma(p.1) \le p.2 \wedge p.2 \le l \}$, `extendC1CurvilinearStrip l γ f` agrees pointwise with
`f` whenever $\gamma(t) < l$ on $[0, \infty)$. -/
theorem extendC1CurvilinearStrip_eq_of_mem {l : ℝ} {γ : ℝ → ℝ}
    (hγl : ∀ t ∈ Ici 0, γ t < l) (f : ℝ × ℝ → ℝ) :
    ∀ p ∈ { q : ℝ × ℝ | 0 ≤ q.1 ∧ γ q.1 ≤ q.2 ∧ q.2 ≤ l },
      extendC1CurvilinearStrip l γ f p = f p := by
  rintro ⟨t, x⟩ ⟨ht, hγx, hxl⟩
  have hpos : 0 < l - γ t := sub_pos.mpr (hγl t ht)
  set y : ℝ := (x - γ t) / (l - γ t)
  have hy0 : 0 ≤ y := div_nonneg (by linarith) hpos.le
  have hy1 : y ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have hnot_lt : ¬ y < 0 := not_lt.mpr hy0
  have hx_eq : γ t + y * (l - γ t) = x := by dsimp [y]; rw [div_mul_cancel₀ _ hpos.ne']; ring
  dsimp only [extendC1CurvilinearStrip]; simp only [ht, ↓reduceIte]
  change (if y < 0 then _ else if y ≤ 1 then f (t, γ t + y * (l - γ t)) else _) = f (t, x)
  simp only [hnot_lt, hy1, ↓reduceIte, hx_eq]

/-- Global $C^1(\mathbb{R}^2)$ regularity of `extendC1CurvilinearStrip l γ f` when $\gamma \in
C^1([0, \infty))$, $\gamma(t) < l$ on $[0, \infty)$, and $f \in C^1(\overline{Q})$. -/
theorem contDiff_one_extendC1CurvilinearStrip {l : ℝ} {γ : ℝ → ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Ici 0)) (hγl : ∀ t ∈ Ici 0, γ t < l) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f { p : ℝ × ℝ | 0 ≤ p.1 ∧ γ p.1 ≤ p.2 ∧ p.2 ≤ l }) :
    ContDiff ℝ 1 (extendC1CurvilinearStrip l γ f) := by
  set Qbar : Set (ℝ × ℝ) := { p : ℝ × ℝ | 0 ≤ p.1 ∧ γ p.1 ≤ p.2 ∧ p.2 ≤ l }
  set S₀ : Set (ℝ × ℝ) := Ici 0 ×ˢ Icc 0 1
  have hS₀_ud : UniqueDiffOn ℝ S₀ := (uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Icc zero_lt_one)
  set ψ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, γ q.1 + q.2 * (l - γ q.1))
  have hγ_fst : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ γ q.1) S₀ := hγ.comp contDiffOn_fst fun _ hq ↦ hq.1
  have hψ_cd : ContDiffOn ℝ 1 ψ S₀ :=
    contDiffOn_fst.prodMk (hγ_fst.add (contDiffOn_snd.mul (contDiffOn_const.sub hγ_fst)))
  have hψ_maps : MapsTo ψ S₀ Qbar := by
    rintro ⟨t, y⟩ ⟨(ht : 0 ≤ t), hy0, hy1⟩
    have hpos : 0 ≤ l - γ t := (sub_pos.mpr (hγl t ht)).le
    refine ⟨ht, ?_, ?_⟩ <;> dsimp [ψ] <;> nlinarith
  set F₀ : ℝ × ℝ → ℝ := fun q ↦ f (ψ q)
  have hF₀_cd : ContDiffOn ℝ 1 F₀ S₀ := hf.comp hψ_cd hψ_maps
  have hF₀_diff : ∀ q ∈ S₀, HasFDerivWithinAt F₀ (fderivWithin ℝ F₀ S₀ q) S₀ q := fun q hq ↦
    (hF₀_cd.differentiableOn one_ne_zero q hq).hasFDerivWithinAt
  set b₁ : ℝ → ℝ := fun y ↦ 1 - (y - 1) / (1 + 2 * (y - 1))
  set b₂ : ℝ → ℝ := fun y ↦ 1 - 2 * (y - 1) / (1 + 4 * (y - 1))
  set S_mid : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici 0; set S_up : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici 1
  have hS_mid_ud : UniqueDiffOn ℝ S_mid := (uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Ici 0)
  have hS_up_ud : UniqueDiffOn ℝ S_up := (uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Ici 1)
  have hb₁_cd : ContDiffOn ℝ 1 b₁ (Ici 1) :=
    contDiffOn_const.sub <| (contDiffOn_id.sub contDiffOn_const).div
      (contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const)))
      fun y (hy : 1 ≤ y) ↦ by linarith
  have hb₂_cd : ContDiffOn ℝ 1 b₂ (Ici 1) :=
    contDiffOn_const.sub <| (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const)).div
      (contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const)))
      fun y (hy : 1 ≤ y) ↦ by linarith
  have hΦ_u1_maps : MapsTo (fun q : ℝ × ℝ ↦ (q.1, b₁ q.2)) S_up S₀ :=
    fun ⟨_, y⟩ ⟨ht, (hy : 1 ≤ y)⟩ ↦
      have hden : 0 < 1 + 2 * (y - 1) := by linarith
      ⟨ht, sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)),
        sub_le_self 1 (div_nonneg (by linarith) hden.le)⟩
  have hΦ_u2_maps : MapsTo (fun q : ℝ × ℝ ↦ (q.1, b₂ q.2)) S_up S₀ :=
    fun ⟨_, y⟩ ⟨ht, (hy : 1 ≤ y)⟩ ↦
      have hden : 0 < 1 + 4 * (y - 1) := by linarith
      ⟨ht, sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)),
        sub_le_self 1 (div_nonneg (by linarith) hden.le)⟩
  set G_up : ℝ × ℝ → ℝ := fun q ↦ 3 * F₀ (q.1, b₁ q.2) - 2 * F₀ (q.1, b₂ q.2)
  have hG_up_cd : ContDiffOn ℝ 1 G_up S_up :=
    (contDiffOn_const.mul (hF₀_cd.comp
      (contDiffOn_fst.prodMk (hb₁_cd.comp contDiffOn_snd fun _ (hq : _ ∈ S_up) ↦ hq.2))
      hΦ_u1_maps)).sub
    (contDiffOn_const.mul (hF₀_cd.comp
      (contDiffOn_fst.prodMk (hb₂_cd.comp contDiffOn_snd fun _ (hq : _ ∈ S_up) ↦ hq.2))
      hΦ_u2_maps))
  set F_mid : ℝ × ℝ → ℝ := fun q ↦ if q.2 ≤ 1 then F₀ q else G_up q
  have hset_mid_le : {p ∈ S_mid | p.2 ≤ 1} = S₀ := by
    ext ⟨t, y⟩; exact ⟨fun ⟨⟨ht, hy0⟩, hy1⟩ ↦ ⟨ht, hy0, hy1⟩, fun ⟨ht, hy0, hy1⟩ ↦ ⟨⟨ht, hy0⟩, hy1⟩⟩
  have hset_mid_ge : {p ∈ S_mid | 1 ≤ p.2} = S_up := by
    ext ⟨t, y⟩
    exact ⟨fun ⟨⟨ht, _⟩, hy1⟩ ↦ ⟨ht, hy1⟩, fun ⟨ht, hy1⟩ ↦ ⟨⟨ht, zero_le_one.trans hy1⟩, hy1⟩⟩
  have hF_mid_cd : ContDiffOn ℝ 1 F_mid S_mid := by
    refine contDiffOn_one_of_piecewise_le hS_mid_ud continuous_snd 1
      (hset_mid_le ▸ hS₀_ud) (hset_mid_ge ▸ hS_up_ud)
      (hset_mid_le ▸ hF₀_cd) (hset_mid_ge ▸ hG_up_cd) (fun p _ hle ↦ by simp [F_mid, hle])
      (fun p _ hge ↦ by
        rcases lt_or_eq_of_le hge with hlt | heq
        · simp [F_mid, not_le.mpr hlt]
        · rw [show p = (p.1, 1) from Prod.ext rfl heq.symm]; simp [F_mid, G_up, b₁, b₂]; ring) ?_
    rintro ⟨t, y⟩ hp (hy1 : y = 1); subst hy1; rw [hset_mid_le, hset_mid_ge]
    have hb₁_d : HasDerivAt b₁ (-1) 1 :=
      ((((hasDerivAt_id 1).sub_const 1).div
        (by simpa using (((hasDerivAt_id 1).sub_const 1).const_mul (2 : ℝ)).const_add 1)
        (by norm_num)).const_sub 1).congr_deriv (by norm_num)
    have hb₂_d : HasDerivAt b₂ (-2) 1 :=
      (((((hasDerivAt_id 1).sub_const 1).const_mul (2 : ℝ)).div
        (by simpa using (((hasDerivAt_id 1).sub_const 1).const_mul (4 : ℝ)).const_add 1)
        (by norm_num)).const_sub 1).congr_deriv (by norm_num)
    exact ((hasFDerivWithinAt_hestenes_snd (hF₀_diff (t, 1) ⟨hp.1, zero_le_one, le_rfl⟩)
      hb₁_d hb₂_d (by simp [b₁]) (by simp [b₂]) hΦ_u1_maps hΦ_u2_maps).fderivWithin
      (hS_up_ud (t, 1) ⟨hp.1, le_rfl⟩)).symm
  set a₁ : ℝ → ℝ := fun y ↦ (-y) / (1 - 2 * y); set a₂ : ℝ → ℝ := fun y ↦ (-2 * y) / (1 - 4 * y)
  set S_half : Set (ℝ × ℝ) := Ici 0 ×ˢ univ; set S_low : Set (ℝ × ℝ) := Ici 0 ×ˢ Iic 0
  have hS_half_ud : UniqueDiffOn ℝ S_half := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hS_low_ud : UniqueDiffOn ℝ S_low := (uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Iic 0)
  have ha₁_cd : ContDiffOn ℝ 1 a₁ (Iic 0) :=
    contDiffOn_id.neg.div (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id))
      fun y (hy : y ≤ 0) ↦ by linarith
  have ha₂_cd : ContDiffOn ℝ 1 a₂ (Iic 0) :=
    (contDiffOn_const.mul contDiffOn_id).div
      (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)) fun y (hy : y ≤ 0) ↦ by linarith
  have hΦ_l1_maps : MapsTo (fun q : ℝ × ℝ ↦ (q.1, a₁ q.2)) S_low S₀ :=
    fun ⟨_, y⟩ ⟨ht, (hy : y ≤ 0)⟩ ↦
      have hden : 0 < 1 - 2 * y := by linarith
      ⟨ht, div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩
  have hΦ_l2_maps : MapsTo (fun q : ℝ × ℝ ↦ (q.1, a₂ q.2)) S_low S₀ :=
    fun ⟨_, y⟩ ⟨ht, (hy : y ≤ 0)⟩ ↦
      have hden : 0 < 1 - 4 * y := by linarith
      ⟨ht, div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩
  set G_low : ℝ × ℝ → ℝ := fun q ↦ 3 * F₀ (q.1, a₁ q.2) - 2 * F₀ (q.1, a₂ q.2)
  have hG_low_cd : ContDiffOn ℝ 1 G_low S_low :=
    (contDiffOn_const.mul (hF₀_cd.comp
      (contDiffOn_fst.prodMk (ha₁_cd.comp contDiffOn_snd fun _ (hq : _ ∈ S_low) ↦ hq.2))
      hΦ_l1_maps)).sub
    (contDiffOn_const.mul (hF₀_cd.comp
      (contDiffOn_fst.prodMk (ha₂_cd.comp contDiffOn_snd fun _ (hq : _ ∈ S_low) ↦ hq.2))
      hΦ_l2_maps))
  set F₁ : ℝ × ℝ → ℝ := fun q ↦ if q.2 < 0 then G_low q else F_mid q
  have hset_half_le : {p ∈ S_half | p.2 ≤ 0} = S_low := by ext ⟨t, y⟩; simp [S_half, S_low]
  have hset_half_ge : {p ∈ S_half | 0 ≤ p.2} = S_mid := by ext ⟨t, y⟩; simp [S_half, S_mid]
  have hF₁_cd : ContDiffOn ℝ 1 F₁ S_half := by
    refine contDiffOn_one_of_piecewise_le hS_half_ud continuous_snd 0
      (hset_half_le ▸ hS_low_ud) (hset_half_ge ▸ hS_mid_ud)
      (hset_half_le ▸ hG_low_cd) (hset_half_ge ▸ hF_mid_cd)
      (fun p _ hle ↦ by
        rcases lt_or_eq_of_le hle with hlt | heq
        · simp [F₁, hlt]
        · rw [show p = (p.1, 0) from Prod.ext rfl heq]; simp [F₁, F_mid, G_low, a₁, a₂]; ring)
      (fun p _ hge ↦ by simp [F₁, not_lt.mpr hge]) ?_
    rintro ⟨t, y⟩ hp (hy0 : y = 0); subst hy0; rw [hset_half_le, hset_half_ge]
    have hp0 : (t, (0 : ℝ)) ∈ S₀ := ⟨hp.1, le_rfl, zero_le_one⟩
    have hF_mid_d : HasFDerivWithinAt F_mid (fderivWithin ℝ F₀ S₀ (t, 0)) S_mid (t, 0) :=
      ((hF₀_diff (t, 0) hp0).congr (fun q hq ↦ by simp [F_mid, hq.2.2])
        (by simp [F_mid])).mono_of_mem_nhdsWithin <|
        mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨{q : ℝ × ℝ | q.2 < 1}, (isOpen_lt continuous_snd continuous_const).mem_nhds zero_lt_one,
            fun ⟨_, _⟩ ⟨hy1, ht', hy0'⟩ ↦ ⟨ht', hy0', hy1.le⟩⟩
    have ha₁_d : HasDerivAt a₁ (-1) 0 :=
      (((hasDerivAt_id 0).neg).div
        (by simpa using ((hasDerivAt_id 0).const_mul (2 : ℝ)).const_sub 1)
        (by norm_num)).congr_deriv (by norm_num)
    have ha₂_d : HasDerivAt a₂ (-2) 0 :=
      ((by simpa using (hasDerivAt_id 0).const_mul (-2 : ℝ) : HasDerivAt (fun y : ℝ ↦ -2 * y)
        (-2) 0).div
        (by simpa using ((hasDerivAt_id 0).const_mul (4 : ℝ)).const_sub 1)
        (by norm_num)).congr_deriv (by norm_num)
    rw [(hasFDerivWithinAt_hestenes_snd (hF₀_diff (t, 0) hp0) ha₁_d ha₂_d
        (by simp [a₁]) (by simp [a₂]) hΦ_l1_maps hΦ_l2_maps).fderivWithin
        (hS_low_ud (t, 0) ⟨hp.1, le_rfl⟩),
      hF_mid_d.fderivWithin (hS_mid_ud (t, 0) ⟨hp.1, le_rfl⟩)]
  set S_neg : Set (ℝ × ℝ) := Iic 0 ×ˢ univ
  have hS_neg_ud : UniqueDiffOn ℝ S_neg := (uniqueDiffOn_Iic 0).prod uniqueDiffOn_univ
  have hΨ₁_maps : MapsTo (fun q : ℝ × ℝ ↦ (-q.1, q.2)) S_neg S_half := by
    rintro ⟨t, _⟩ ⟨(ht : t ≤ 0), _⟩; exact ⟨neg_nonneg.mpr ht, trivial⟩
  have hΨ₂_maps : MapsTo (fun q : ℝ × ℝ ↦ (-2 * q.1, q.2)) S_neg S_half := by
    rintro ⟨t, _⟩ ⟨(ht : t ≤ 0), _⟩; have h0 : 0 ≤ -2 * t := by linarith
    exact ⟨h0, trivial⟩
  set G_neg : ℝ × ℝ → ℝ := fun q ↦ 3 * F₁ (-q.1, q.2) - 2 * F₁ (-2 * q.1, q.2)
  have hG_neg_cd : ContDiffOn ℝ 1 G_neg S_neg :=
    (contDiffOn_const.mul (hF₁_cd.comp (contDiffOn_fst.neg.prodMk contDiffOn_snd) hΨ₁_maps)).sub
      (contDiffOn_const.mul (hF₁_cd.comp
        ((contDiffOn_const.mul contDiffOn_fst).prodMk contDiffOn_snd) hΨ₂_maps))
  set F₂ : ℝ × ℝ → ℝ := fun q ↦ if 0 ≤ q.1 then F₁ q else G_neg q
  have hset_univ_le : {p ∈ (univ : Set (ℝ × ℝ)) | p.1 ≤ 0} = S_neg := by ext ⟨t, y⟩; simp [S_neg]
  have hset_univ_ge : {p ∈ (univ : Set (ℝ × ℝ)) | 0 ≤ p.1} = S_half := by ext ⟨t, y⟩; simp [S_half]
  have hF₂_cd : ContDiffOn ℝ 1 F₂ univ := by
    refine contDiffOn_one_of_piecewise_le uniqueDiffOn_univ continuous_fst 0
      (hset_univ_le ▸ hS_neg_ud) (hset_univ_ge ▸ hS_half_ud)
      (hset_univ_le ▸ hG_neg_cd) (hset_univ_ge ▸ hF₁_cd)
      (fun p _ hle ↦ by
        rcases lt_or_eq_of_le hle with hlt | heq
        · simp [F₂, not_le.mpr hlt]
        · rw [show p = (0, p.2) from Prod.ext heq rfl]; simp [F₂, G_neg]; ring)
      (fun p _ hge ↦ by simp [F₂, hge]) ?_
    rintro ⟨t, y⟩ _ (ht0 : t = 0); subst ht0; rw [hset_univ_le, hset_univ_ge]
    have hu₂_d : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) 0 := by
      simpa using (hasDerivAt_id 0).const_mul (-2 : ℝ)
    exact (hasFDerivWithinAt_hestenes_fst
      (hF₁_cd.differentiableOn one_ne_zero (0, y) ⟨le_rfl, trivial⟩).hasFDerivWithinAt
      (hasDerivAt_id 0).neg hu₂_d (by simp) (by simp) hΨ₁_maps hΨ₂_maps).fderivWithin
      (hS_neg_ud (0, y) ⟨le_rfl, trivial⟩)
  have hγExt_fst : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
      let g0 := derivWithin γ (Ici 0) 0; let K := 2 * (|g0| + 1) / (l - γ 0)
      if 0 ≤ p.1 then γ p.1 else γ 0 + (g0 * p.1) / (1 - K * p.1)) :=
    (contDiff_one_extendCurveLeft_aux hγ hγl).comp contDiff_fst
  exact (contDiffOn_univ.mp hF₂_cd).fun_comp <|
    contDiff_fst.prodMk <| (contDiff_snd.sub hγExt_fst).div (contDiff_const.sub hγExt_fst)
      fun p ↦ (sub_pos.mpr (extendCurveLeft_lt_aux hγl p.1)).ne'

/-! ### 4. Curvilinear Particular Solution on $\overline{Q}$ -/

/-- Particular solution `waveDuhamel a (extendC1CurvilinearStrip l γ f)` for the inhomogeneous
wave equation $(\partial_t^2 - a^2 \partial_x^2) w = f$ on the curvilinear half-strip. -/
noncomputable def curvilinearParticularSol (a l : ℝ) (γ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  waveDuhamel a (extendC1CurvilinearStrip l γ f)

/-- Definitional unfolding of `curvilinearParticularSol`. -/
theorem curvilinearParticularSol_def (a l : ℝ) (γ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) :
    curvilinearParticularSol a l γ f = waveDuhamel a (extendC1CurvilinearStrip l γ f) := rfl

/-- Global $C^2(\mathbb{R}^2)$ regularity of `curvilinearParticularSol a l γ f`. -/
theorem contDiff_two_curvilinearParticularSol {a l : ℝ} (ha : 0 < a) {γ : ℝ → ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Ici 0)) (hγl : ∀ t ∈ Ici 0, γ t < l) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f { p : ℝ × ℝ | 0 ≤ p.1 ∧ γ p.1 ≤ p.2 ∧ p.2 ≤ l }) :
    ContDiff ℝ 2 (curvilinearParticularSol a l γ f) :=
  contDiff_two_waveDuhamel ha (contDiff_one_extendC1CurvilinearStrip hγ hγl hf)

@[simp, grind =]
theorem curvilinearParticularSol_zero_left (a l : ℝ) (γ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (x : ℝ) :
    curvilinearParticularSol a l γ f (0, x) = 0 :=
  waveDuhamel_zero_left a (extendC1CurvilinearStrip l γ f) x

/-- Homogeneous initial velocity $\partial_t w(0, x) = 0$ for `curvilinearParticularSol`. -/
theorem partialFst_curvilinearParticularSol_zero_left {a l : ℝ} (ha : 0 < a) {γ : ℝ → ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Ici 0)) (hγl : ∀ t ∈ Ici 0, γ t < l) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f { p : ℝ × ℝ | 0 ≤ p.1 ∧ γ p.1 ≤ p.2 ∧ p.2 ≤ l }) :
    ∀ x : ℝ, partialFst (curvilinearParticularSol a l γ f) (0, x) = 0 := fun x ↦
  partialFst_waveDuhamel_zero_left ha (contDiff_one_extendC1CurvilinearStrip hγ hγl hf).continuous x

/-- Zero initial spatial slope $\partial_x w(0, x) = 0$ for `curvilinearParticularSol`. -/
theorem partialSnd_curvilinearParticularSol_zero_left (a : ℝ) {l : ℝ} {γ : ℝ → ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Ici 0)) (hγl : ∀ t ∈ Ici 0, γ t < l) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f { p : ℝ × ℝ | 0 ≤ p.1 ∧ γ p.1 ≤ p.2 ∧ p.2 ≤ l }) :
    ∀ x : ℝ, partialSnd (curvilinearParticularSol a l γ f) (0, x) = 0 := fun x ↦
  partialSnd_waveDuhamel_zero_left a (contDiff_one_extendC1CurvilinearStrip hγ hγl hf).continuous x

/-- Initial acceleration identity $\partial_t^2 w(0, x) = f(0, x)$ for $x \in [\gamma(0), l]$. -/
theorem partialFst_partialFst_curvilinearParticularSol_zero_left {a l : ℝ} (ha : 0 < a)
    {γ : ℝ → ℝ} (hγ : ContDiffOn ℝ 1 γ (Ici 0)) (hγl : ∀ t ∈ Ici 0, γ t < l) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f { p : ℝ × ℝ | 0 ≤ p.1 ∧ γ p.1 ≤ p.2 ∧ p.2 ≤ l }) :
    ∀ x ∈ Icc (γ 0) l,
      partialFst (partialFst (curvilinearParticularSol a l γ f)) (0, x) = f (0, x) := fun x hx ↦ by
  rw [curvilinearParticularSol_def, partialFst_partialFst_waveDuhamel_zero_left ha
    (contDiff_one_extendC1CurvilinearStrip hγ hγl hf) x]
  exact extendC1CurvilinearStrip_eq_of_mem hγl f (0, x) ⟨le_rfl, hx.1, hx.2⟩

/-- Inhomogeneous wave PDE $(\partial_t^2 - a^2 \partial_x^2) w = f$ on $\overline{Q}$. -/
theorem curvilinearParticularSol_pde {a l : ℝ} (ha : 0 < a) {γ : ℝ → ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Ici 0)) (hγl : ∀ t ∈ Ici 0, γ t < l) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f { p : ℝ × ℝ | 0 ≤ p.1 ∧ γ p.1 ≤ p.2 ∧ p.2 ≤ l }) :
    ∀ p ∈ { q : ℝ × ℝ | 0 ≤ q.1 ∧ γ q.1 ≤ q.2 ∧ q.2 ≤ l },
      partialFst (partialFst (curvilinearParticularSol a l γ f)) p -
        a ^ 2 * partialSnd (partialSnd (curvilinearParticularSol a l γ f)) p = f p := fun p hp ↦ by
  rw [curvilinearParticularSol_def,
    waveDuhamel_pde ha (contDiff_one_extendC1CurvilinearStrip hγ hγl hf) p]
  exact extendC1CurvilinearStrip_eq_of_mem hγl f p hp

end Papers.arxiv_2507_08859
