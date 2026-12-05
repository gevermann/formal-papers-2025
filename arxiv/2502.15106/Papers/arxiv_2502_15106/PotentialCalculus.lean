/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2502_15106.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Higher-Order Boussinesq System: Pointwise Potential Estimates and Quadratic `I_ω` Calculus

Pointwise estimates for the variational nonlinearity `F : ℝ⁴ → ℝ` and its Euler radial derivative
`G(w) = w · ∇F(w)` (Lemma 2.1 i–iii of Esfahani–Levandosky / Capistrano-Filho, Muñoz, and
Quintero, `arXiv:2502.15106`, `5-KdV-existence-numerics-R2.tex`), together with the `C^∞` Fréchet
calculus for the quadratic form `I_ω` and bilinear form `B_ω` on `EnergySpace = H²(ℝ) × H²(ℝ)`.

## Main declarations

* `Papers.arxiv_2502_15106.contDiff_one_radialDeriv`,
  `Papers.arxiv_2502_15106.fderiv_radialDeriv_apply`,
  `Papers.arxiv_2502_15106.radialDeriv_radialDeriv_eq`,
  `Papers.arxiv_2502_15106.fderiv_zero_eq_zero_of_assumptions`: pointwise regularity and
  vanishing gradient at `0` for `G(w) = w · ∇F(w)`.
* `Papers.arxiv_2502_15106.lemma_2_1_i`, `Papers.arxiv_2502_15106.lemma_2_1_ii_G_ge`,
  `Papers.arxiv_2502_15106.lemma_2_1_ii_G_le`, `Papers.arxiv_2502_15106.lemma_2_1_ii_F_ge`,
  `Papers.arxiv_2502_15106.lemma_2_1_ii_F_le`, `Papers.arxiv_2502_15106.lemma_2_1_iii`,
  `monotoneOn_div_radialDeriv_sub_F`: pointwise Lemma 2.1 items (i)–(iii) and radial monotonicity.
* `Papers.arxiv_2502_15106.BωCLM`, `Papers.arxiv_2502_15106.hasFDerivAt_Iω`,
  `Papers.arxiv_2502_15106.contDiff_Iω`, `Papers.arxiv_2502_15106.fderiv_Iω_apply`,
  `Papers.arxiv_2502_15106.fderiv_Iω_apply_self`: continuous bilinear form `BωCLM` and `C^∞`
  Fréchet derivatives of `I_ω` on `EnergySpace`.

## Source correspondence

* `5-KdV-existence-numerics-R2.tex` (`arXiv:2502.15106`,
  2025-11-15), Lemma 2.1 (`\label{esf-lev-2021}` i–iii, lines 370–378) and `I_ω` variational
  calculus (lines 298–316).

## Formalization Notes

None in this module (in Lemma 2.1 (iii), line 377 prints `⟨(w, w̃), G(w, w̃)⟩` for
`⟨(w, w̃), ∇G(w, w̃)⟩ = radialDeriv (radialDeriv F)`, matching Esfahani–Levandosky Lemma 2.5).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2502_15106

private lemma rpow_add_one_of_pos {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) :
    x ^ (q + 1) = x ^ q * x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [Real.zero_rpow (by linarith), mul_zero]
  · rw [Real.rpow_add hxpos, Real.rpow_one]

private lemma rpow_add_two_of_pos {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) :
    x ^ (q + 2) = x ^ q * x ^ 2 := by
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [Real.zero_rpow (by linarith), zero_pow (by norm_num), mul_zero]
  · rw [Real.rpow_add hxpos, Real.rpow_two]

private lemma rpow_add_one_shift {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) :
    x ^ (q + 2) = x ^ (q + 1) * x := by
  rw [show q + 2 = (q + 1) + 1 by ring]
  exact rpow_add_one_of_pos hx (by linarith)

/-! ### Pointwise Properties of `F` and `G = radialDeriv F` (Lemma 2.1 i–iii) -/

/-- If `F : ℝ⁴ → ℝ` is `C²`, then `G(w) = fderiv ℝ F w w` is `C¹`. -/
theorem contDiff_one_radialDeriv {F : R4 → ℝ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (radialDeriv F) := by
  have heq : radialDeriv F = fun w : R4 ↦ fderiv ℝ F w w := funext (radialDeriv_def F)
  rw [heq]
  exact (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_id

/-- Fréchet derivative formula `DG(w)(h) = DF(w)(h) + D²F(w)(h)(w)`. -/
theorem fderiv_radialDeriv_apply {F : R4 → ℝ} (hF : ContDiff ℝ 2 F) (w h : R4) :
    fderiv ℝ (radialDeriv F) w h = fderiv ℝ F w h + fderiv ℝ (fderiv ℝ F) w h w := by
  have heq : radialDeriv F = fun y : R4 ↦ fderiv ℝ F y y := funext (radialDeriv_def F)
  rw [heq]
  have h1 := (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) w
  have hf : HasFDerivAt (fun y : R4 ↦ fderiv ℝ F y y)
      ((fderiv ℝ F w).comp (ContinuousLinearMap.id ℝ R4) +
        (fderiv ℝ (fderiv ℝ F) w).flip w) w := h1.hasFDerivAt.clm_apply (hasFDerivAt_id w)
  rw [hf.fderiv]
  simp only [add_apply, flip_apply, comp_apply, id_apply]

/-- Second radial derivative formula `w · ∇G(w) = G(w) + D²F(w)(w, w)`. -/
theorem radialDeriv_radialDeriv_eq {F : R4 → ℝ} (hF : ContDiff ℝ 2 F) (w : R4) :
    radialDeriv (radialDeriv F) w = radialDeriv F w + fderiv ℝ (fderiv ℝ F) w w w := by
  rw [radialDeriv_def, fderiv_radialDeriv_apply hF w w, radialDeriv_def]

/-- Under assumptions (a) and (b), the gradient of `F` vanishes at the origin. -/
theorem fderiv_zero_eq_zero_of_assumptions {F : R4 → ℝ} {p q₁ q₂ C : ℝ}
    (hF : ContDiff ℝ 2 F) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂)) :
    fderiv ℝ F 0 = 0 := by
  have hle : ∀ v : R4, fderiv ℝ F 0 v ≤ 0 := fun v ↦ by
    have hcontF' := (hF.fderiv_right (m := 1) (by norm_num)).continuous
    have h_small : ∀ᶠ t : ℝ in 𝓝[>] 0, t * ‖v‖ ≤ 1 := by
      have hc : Continuous (fun t : ℝ ↦ t * ‖v‖) := continuous_id.mul continuous_const
      have h0 : Tendsto (fun t : ℝ ↦ t * ‖v‖) (𝓝[>] 0) (𝓝 0) := by
        simpa only [zero_mul] using
          (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      exact (h0.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ ht ↦ le_of_lt ht
    have h_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        (p + 1) * fderiv ℝ F (t • v) v ≤ 2 * C * (t * ‖v‖) ^ q₁ * t * ‖v‖ ^ 2 := by
      filter_upwards [self_mem_nhdsWithin, h_small] with t (ht : 0 < t) htv
      have ha := hFa (t • v)
      rw [radialDeriv_radialDeriv_eq hF] at ha
      have h2 : fderiv ℝ (fderiv ℝ F) (t • v) (t • v) (t • v) ≤
          ‖fderiv ℝ (fderiv ℝ F) (t • v)‖ * ‖t • v‖ * ‖t • v‖ :=
        (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
          ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
            (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))))
      have hnorm : ‖t • v‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      have hqle : (t * ‖v‖) ^ q₂ ≤ (t * ‖v‖) ^ q₁ :=
        Real.rpow_le_rpow_of_exponent_ge' (mul_nonneg ht.le (norm_nonneg v)) htv hq₁.le hq₁₂
      have hFb' : ‖fderiv ℝ (fderiv ℝ F) (t • v)‖ ≤ 2 * C * (t * ‖v‖) ^ q₁ := by
        have hfb := hFb (t • v)
        rw [hnorm] at hfb
        have := mul_le_mul_of_nonneg_left (add_le_add (le_refl ((t * ‖v‖) ^ q₁)) hqle) hC.le
        linarith
      have hnn : 0 ≤ t * ‖v‖ := mul_nonneg ht.le (norm_nonneg v)
      have h3 : ‖fderiv ℝ (fderiv ℝ F) (t • v)‖ * ‖t • v‖ * ‖t • v‖ ≤
          2 * C * (t * ‖v‖) ^ q₁ * (t * ‖v‖) * (t * ‖v‖) := by
        rw [hnorm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFb' hnn) hnn
      have hrad : radialDeriv F (t • v) = t * fderiv ℝ F (t • v) v := by
        rw [radialDeriv_def, map_smul, smul_eq_mul]
      have h13 : (p + 1) * radialDeriv F (t • v) ≤
          2 * C * (t * ‖v‖) ^ q₁ * (t * ‖v‖) * (t * ‖v‖) :=
        (by linarith : _ ≤ _).trans (h2.trans h3)
      rw [hrad] at h13
      exact le_of_mul_le_mul_left (by linarith [h13]) ht
    have htendL : Tendsto (fun t : ℝ ↦ (p + 1) * fderiv ℝ F (t • v) v)
        (𝓝[>] 0) (𝓝 ((p + 1) * fderiv ℝ F 0 v)) := by
      have hc : Continuous (fun t : ℝ ↦ (p + 1) * fderiv ℝ F (t • v) v) := continuous_const.mul
          ((hcontF'.comp (continuous_id.smul continuous_const)).clm_apply continuous_const)
      simpa only [zero_smul] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have htendR : Tendsto (fun t : ℝ ↦ 2 * C * (t * ‖v‖) ^ q₁ * t * ‖v‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ 2 * C * (t * ‖v‖) ^ q₁ * t * ‖v‖ ^ 2) :=
        ((continuous_const.mul ((continuous_id.mul continuous_const).rpow_const fun _ ↦
          Or.inr hq₁.le)).mul continuous_id).mul continuous_const
      simpa only [zero_mul, mul_zero] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have h0 := le_of_tendsto_of_tendsto htendL htendR h_ev
    nlinarith
  ext v
  simp only [zero_apply]
  have hpos := hle v
  have hneg := hle (-v)
  rw [map_neg] at hneg
  linarith

/-- First-derivative growth bound from the Hessian bound (b) and `DF(0) = 0`. -/
theorem norm_fderiv_le_of_hessian_bound {F : R4 → ℝ} {q₁ q₂ C : ℝ} (hF : ContDiff ℝ 2 F)
    (hF'0 : fderiv ℝ F 0 = 0)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂)) (w : R4) :
    ‖fderiv ℝ F w‖ ≤ C * (‖w‖ ^ (q₁ + 1) + ‖w‖ ^ (q₂ + 1)) := by
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq₁₂
  have hmvt := (convex_closedBall (0 : R4) ‖w‖).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) y)
    (fun y hy ↦ (hFb y).trans (mul_le_mul_of_nonneg_left (add_le_add
      (Real.rpow_le_rpow (norm_nonneg y) (by simpa [Metric.mem_closedBall] using hy) hq₁.le)
      (Real.rpow_le_rpow (norm_nonneg y) (by simpa [Metric.mem_closedBall] using hy) hq₂.le))
      hC.le)) (Metric.mem_closedBall_self (norm_nonneg w))
    (show w ∈ Metric.closedBall (0 : R4) ‖w‖ by simp [Metric.mem_closedBall])
  rw [hF'0, sub_zero, sub_zero] at hmvt
  refine hmvt.trans_eq ?_
  rw [rpow_add_one_of_pos (norm_nonneg w) hq₁, rpow_add_one_of_pos (norm_nonneg w) hq₂]
  ring

/-- Pointwise growth bound on `|F(w)|` from `F(0) = 0`, `DF(0) = 0`, and (b). -/
theorem abs_F_le_of_hessian_bound {F : R4 → ℝ} {q₁ q₂ C : ℝ} (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0)
    (hF'0 : fderiv ℝ F 0 = 0) (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂)) (w : R4) :
    |F w| ≤ C * (‖w‖ ^ (q₁ + 2) + ‖w‖ ^ (q₂ + 2)) := by
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq₁₂
  have hmvt := (convex_closedBall (0 : R4) ‖w‖).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ hF.differentiable (by norm_num) y)
    (fun y hy ↦ (norm_fderiv_le_of_hessian_bound hF hF'0 hq₁ hq₁₂ hC hFb y).trans
      (mul_le_mul_of_nonneg_left (add_le_add
        (Real.rpow_le_rpow (norm_nonneg y) (by simpa [Metric.mem_closedBall] using hy)
          (by linarith))
        (Real.rpow_le_rpow (norm_nonneg y) (by simpa [Metric.mem_closedBall] using hy)
          (by linarith))) hC.le)) (Metric.mem_closedBall_self (norm_nonneg w))
    (show w ∈ Metric.closedBall (0 : R4) ‖w‖ by simp [Metric.mem_closedBall])
  rw [hF0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
  refine hmvt.trans_eq ?_
  rw [rpow_add_one_shift (norm_nonneg w) hq₁, rpow_add_one_shift (norm_nonneg w) hq₂]
  ring

/-- Pointwise growth bound on `|G(w)|` from `DF(0) = 0` and (b). -/
theorem abs_radialDeriv_le_of_hessian_bound {F : R4 → ℝ} {q₁ q₂ C : ℝ} (hF : ContDiff ℝ 2 F)
    (hF'0 : fderiv ℝ F 0 = 0)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂)) (w : R4) :
    |radialDeriv F w| ≤ C * (‖w‖ ^ (q₁ + 2) + ‖w‖ ^ (q₂ + 2)) := by
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq₁₂
  rw [radialDeriv_def, ← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm (fderiv ℝ F w) w).trans ((mul_le_mul_of_nonneg_right
    (norm_fderiv_le_of_hessian_bound hF hF'0 hq₁ hq₁₂ hC hFb w) (norm_nonneg w)).trans_eq ?_)
  rw [rpow_add_one_shift (norm_nonneg w) hq₁, rpow_add_one_shift (norm_nonneg w) hq₂]
  ring

/-- First-derivative growth bound `‖DG(w)‖ ≤ 2 C (‖w‖^{q₁ + 1} + ‖w‖^{q₂ + 1})`. -/
theorem norm_fderiv_radialDeriv_le_of_hessian_bound {F : R4 → ℝ} {q₁ q₂ C : ℝ}
    (hF : ContDiff ℝ 2 F) (hF'0 : fderiv ℝ F 0 = 0)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂)) (w : R4) :
    ‖fderiv ℝ (radialDeriv F) w‖ ≤ 2 * C * (‖w‖ ^ (q₁ + 1) + ‖w‖ ^ (q₂ + 1)) := by
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq₁₂
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  rw [fderiv_radialDeriv_apply hF w h]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖fderiv ℝ F w h‖ ≤ C * (‖w‖ ^ (q₁ + 1) + ‖w‖ ^ (q₂ + 1)) * ‖h‖ :=
    (ContinuousLinearMap.le_opNorm _ h).trans (mul_le_mul_of_nonneg_right
      (norm_fderiv_le_of_hessian_bound hF hF'0 hq₁ hq₁₂ hC hFb w) (norm_nonneg h))
  have h2 : ‖fderiv ℝ (fderiv ℝ F) w h w‖ ≤ C * (‖w‖ ^ (q₁ + 1) + ‖w‖ ^ (q₂ + 1)) * ‖h‖ := by
    calc ‖fderiv ℝ (fderiv ℝ F) w h w‖ ≤ ‖fderiv ℝ (fderiv ℝ F) w‖ * ‖h‖ * ‖w‖ :=
          (ContinuousLinearMap.le_opNorm _ w).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ h) (norm_nonneg w))
      _ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂) * ‖h‖ * ‖w‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hFb w) (norm_nonneg h))
            (norm_nonneg w)
      _ = C * (‖w‖ ^ (q₁ + 1) + ‖w‖ ^ (q₂ + 1)) * ‖h‖ := by
        rw [rpow_add_one_of_pos (norm_nonneg w) hq₁, rpow_add_one_of_pos (norm_nonneg w) hq₂]
        ring
  linarith

/-- **Lemma 2.1 (iii)**:
`|F(w)| + |G(w)| + |w · ∇G(w)| ≤ 4 C (‖w‖^{q₁ + 2} + ‖w‖^{q₂ + 2})`. -/
theorem lemma_2_1_iii {F : R4 → ℝ} {p q₁ q₂ C : ℝ} (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0)
    (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂)) (w : R4) :
    |F w| + |radialDeriv F w| + |radialDeriv (radialDeriv F) w| ≤
      4 * C * (‖w‖ ^ (q₁ + 2) + ‖w‖ ^ (q₂ + 2)) := by
  have hF'0 := fderiv_zero_eq_zero_of_assumptions hF hp hFa hq₁ hq₁₂ hC hFb
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq₁₂
  have h1 := abs_F_le_of_hessian_bound hF hF0 hF'0 hq₁ hq₁₂ hC hFb w
  have h2 := abs_radialDeriv_le_of_hessian_bound hF hF'0 hq₁ hq₁₂ hC hFb w
  have h3 : |radialDeriv (radialDeriv F) w| ≤ 2 * C * (‖w‖ ^ (q₁ + 2) + ‖w‖ ^ (q₂ + 2)) := by
    rw [radialDeriv_def, ← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ w).trans ((mul_le_mul_of_nonneg_right
      (norm_fderiv_radialDeriv_le_of_hessian_bound hF hF'0 hq₁ hq₁₂ hC hFb w)
      (norm_nonneg w)).trans_eq ?_)
    rw [rpow_add_one_shift (norm_nonneg w) hq₁, rpow_add_one_shift (norm_nonneg w) hq₂]
    ring
  linarith

private lemma hasDerivAt_comp_smul {H : R4 → ℝ} (hH : Differentiable ℝ H) (w : R4) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ H (s • w)) (fderiv ℝ H (t • w) w) t :=
  (hH (t • w)).hasFDerivAt.comp_hasDerivAt t
    (by simpa only [one_smul] using (hasDerivAt_id' t).smul_const w)

private lemma rpow_radial_bounds {H : R4 → ℝ} {p : ℝ} (hH : Differentiable ℝ H)
    (hHrad : ∀ w : R4, (p + 2) * H w ≤ radialDeriv H w) (w : R4) :
    (∀ {α : ℝ}, 1 ≤ α → α ^ (p + 2) * H w ≤ H (α • w)) ∧
      (∀ {α : ℝ}, 0 < α → α ≤ 1 → H (α • w) ≤ α ^ (p + 2) * H w) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-(p + 2)) * H (t • w)) (Ioi 0) :=
    (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl (ne_of_gt ht)).mul
      (hH.continuous.comp (continuous_id.smul continuous_const)).continuousOn
  have hmono : MonotoneOn (fun t : ℝ ↦ t ^ (-(p + 2)) * H (t • w)) (Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0) hcont
      (f' := fun t ↦ t ^ (-(p + 2) - 1) * (radialDeriv H (t • w) - (p + 2) * H (t • w)))
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ioi] at ht
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (-(p + 2))) (-(p + 2) * t ^ (-(p + 2) - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht.ne')
      have hrad : t * fderiv ℝ H (t • w) w = radialDeriv H (t • w) := by
        rw [radialDeriv_def, map_smul, smul_eq_mul]
      have hpow : t ^ (-(p + 2)) * t⁻¹ = t ^ (-(p + 2) - 1) := by
        rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one]
      have hdiv : fderiv ℝ H (t • w) w = t⁻¹ * radialDeriv H (t • w) := by
        rw [← hrad, inv_mul_cancel_left₀ ht.ne']
      convert (h1.mul (hasDerivAt_comp_smul hH w t)).hasDerivWithinAt
        (s := interior (Ioi (0 : ℝ))) using 1
      rw [hdiv, ← mul_assoc, hpow]
      ring
    · rw [interior_Ioi] at ht
      exact mul_nonneg (Real.rpow_nonneg ht.le _) (sub_nonneg.mpr (hHrad (t • w)))
  refine ⟨fun {α} hα ↦ ?_, fun {α} hα₀ hα₁ ↦ ?_⟩
  · have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα
    have hle := hmono (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one) (show α ∈ Ioi 0 from hαpos) hα
    simp only [Real.one_rpow, one_mul, one_smul] at hle
    have hm := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hαpos.le (p + 2))
    rwa [← mul_assoc, ← Real.rpow_add hαpos, add_neg_cancel, Real.rpow_zero, one_mul] at hm
  · have hle := hmono (show α ∈ Ioi 0 from hα₀) (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one) hα₁
    simp only [Real.one_rpow, one_mul, one_smul] at hle
    have hm := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hα₀.le (p + 2))
    rwa [← mul_assoc, ← Real.rpow_add hα₀, add_neg_cancel, Real.rpow_zero, one_mul] at hm

/-- **Lemma 2.1 (ii)** for `G`, `α ≥ 1`: `α^{p + 2} G(w) ≤ G(α w)`. -/
theorem lemma_2_1_ii_G_ge {F : R4 → ℝ} {p α : ℝ} (hF : ContDiff ℝ 2 F)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hα : 1 ≤ α) (w : R4) : α ^ (p + 2) * radialDeriv F w ≤ radialDeriv F (α • w) :=
  (rpow_radial_bounds ((contDiff_one_radialDeriv hF).differentiable (by norm_num)) hFa w).1 hα

/-- **Lemma 2.1 (ii)** for `G`, `0 < α ≤ 1`: `G(α w) ≤ α^{p + 2} G(w)`. -/
theorem lemma_2_1_ii_G_le {F : R4 → ℝ} {p α : ℝ} (hF : ContDiff ℝ 2 F)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (w : R4) : radialDeriv F (α • w) ≤ α ^ (p + 2) * radialDeriv F w :=
  (rpow_radial_bounds ((contDiff_one_radialDeriv hF).differentiable (by norm_num)) hFa w).2 hα₀ hα₁

/-- **Lemma 2.1 (i)**: `(p + 2) F(w) ≤ G(w)`. -/
theorem lemma_2_1_i {F : R4 → ℝ} {p : ℝ} (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w) (w : R4) :
    (p + 2) * F w ≤ radialDeriv F w := by
  let ψ : ℝ → ℝ := fun t ↦ F (t • w) - (t ^ (p + 2) / (p + 2)) * radialDeriv F w
  have hp2 : 0 < p + 2 := by linarith
  have hcont : ContinuousOn ψ (Icc 0 1) :=
    ((hF.continuous.comp (continuous_id.smul continuous_const)).sub
      (((continuous_id.rpow_const fun _ ↦ Or.inr hp2.le).div_const _).mul
        continuous_const)).continuousOn
  have hanti : AntitoneOn ψ (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hcont
      (f' := fun t ↦ fderiv ℝ F (t • w) w - t ^ (p + 1) * radialDeriv F w)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (p + 2)) ((p + 2) * t ^ (p + 2 - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')
      have h2 : HasDerivAt (fun s : ℝ ↦ (s ^ (p + 2) / (p + 2)) * radialDeriv F w)
          (t ^ (p + 1) * radialDeriv F w) t := by
        convert (hpow.div_const (p + 2)).mul_const (radialDeriv F w) using 1
        rw [show p + 2 - 1 = p + 1 by ring, mul_div_cancel_left₀ _ hp2.ne']
      exact ((hasDerivAt_comp_smul (hF.differentiable (by norm_num)) w t).sub h2).hasDerivWithinAt
    · rw [interior_Icc] at ht
      have hle := lemma_2_1_ii_G_le hF hFa ht.1 ht.2.le w
      have hrad : t * fderiv ℝ F (t • w) w = radialDeriv F (t • w) := by
        rw [radialDeriv_def, map_smul, smul_eq_mul]
      have hpow : t ^ (p + 2) = t * t ^ (p + 1) := by
        rw [show p + 2 = (p + 1) + 1 by ring, rpow_add_one_of_pos ht.1.le (by linarith), mul_comm]
      rw [← hrad, hpow, mul_assoc] at hle
      linarith [le_of_mul_le_mul_left hle ht.1]
  have h10 := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [ψ, zero_smul, hF0, Real.zero_rpow hp2.ne', zero_div, zero_mul, sub_zero,
    one_smul, Real.one_rpow] at h10
  have hm := mul_le_mul_of_nonneg_left h10 hp2.le
  rw [mul_sub, mul_zero, ← mul_assoc, mul_one_div_cancel hp2.ne', one_mul] at hm
  linarith

/-- **Lemma 2.1 (ii)** for `F`, `α ≥ 1`: `α^{p + 2} F(w) ≤ F(α w)`. -/
theorem lemma_2_1_ii_F_ge {F : R4 → ℝ} {p α : ℝ} (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hα : 1 ≤ α) (w : R4) : α ^ (p + 2) * F w ≤ F (α • w) :=
  (rpow_radial_bounds (hF.differentiable (by norm_num)) (lemma_2_1_i hF hF0 hp hFa) w).1 hα

/-- **Lemma 2.1 (ii)** for `F`, `0 < α ≤ 1`: `F(α w) ≤ α^{p + 2} F(w)`. -/
theorem lemma_2_1_ii_F_le {F : R4 → ℝ} {p α : ℝ} (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (w : R4) : F (α • w) ≤ α ^ (p + 2) * F w :=
  (rpow_radial_bounds (hF.differentiable (by norm_num)) (lemma_2_1_i hF hF0 hp hFa) w).2 hα₀ hα₁

/-- Pointwise radial monotonicity of `α ↦ (1 / (p + 2)) G(α w) - F(α w)` on `[0, ∞)`. -/
theorem monotoneOn_div_radialDeriv_sub_F {F : R4 → ℝ} {p : ℝ} (hF : ContDiff ℝ 2 F) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w) (w : R4) :
    MonotoneOn (fun α : ℝ ↦ (1 / (p + 2)) * radialDeriv F (α • w) - F (α • w)) (Ici 0) := by
  have hp2 : 0 < p + 2 := by linarith
  have hGdiff := (contDiff_one_radialDeriv hF).differentiable (by norm_num)
  have hFdiff := hF.differentiable (by norm_num)
  have hcont : ContinuousOn
      (fun α : ℝ ↦ (1 / (p + 2)) * radialDeriv F (α • w) - F (α • w)) (Ici 0) :=
    ((continuous_const.mul (hGdiff.continuous.comp (continuous_id.smul continuous_const))).sub
      (hFdiff.continuous.comp (continuous_id.smul continuous_const))).continuousOn
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont
    (f' := fun α ↦ (1 / (p + 2)) * fderiv ℝ (radialDeriv F) (α • w) w - fderiv ℝ F (α • w) w)
    (fun α _ ↦ (((hasDerivAt_comp_smul hGdiff w α).const_mul (1 / (p + 2))).sub
      (hasDerivAt_comp_smul hFdiff w α)).hasDerivWithinAt) (fun α hα ↦ ?_)
  rw [interior_Ici] at hα
  have h1 : α * fderiv ℝ (radialDeriv F) (α • w) w = radialDeriv (radialDeriv F) (α • w) := by
    rw [radialDeriv_def, map_smul, smul_eq_mul]
  have h2 : α * fderiv ℝ F (α • w) w = radialDeriv F (α • w) := by
    rw [radialDeriv_def, map_smul, smul_eq_mul]
  have ha := hFa (α • w)
  have heq : α * (p + 2) *
      ((1 / (p + 2)) * fderiv ℝ (radialDeriv F) (α • w) w - fderiv ℝ F (α • w) w) =
      radialDeriv (radialDeriv F) (α • w) - (p + 2) * radialDeriv F (α • w) := by
    rw [← h1, ← h2]
    field_simp [hp2.ne']
  exact nonneg_of_mul_nonneg_right (by linarith) (mul_pos hα hp2)

/-! ### Fréchet `C^∞` Calculus for `I_ω` -/

private lemma abs_Bω_le (a b c a₂ b₂ c₂ ω : ℝ) (u w : EnergySpace) :
    |Bω a b c a₂ b₂ c₂ ω u w| ≤
      (2 + |a| + |c| + |a₂| + |c₂| + 2 * |ω| * (1 + |b| + |b₂|)) * ‖u‖ * ‖w‖ := by
  have hfst : ∀ v : EnergySpace, ‖v.fst‖ ≤ ‖v‖ := fun v ↦ by
    have hsq : ‖v.fst‖ ^ 2 ≤ ‖v‖ ^ 2 := by rw [norm_sq_energySpace]; nlinarith [sq_nonneg ‖v.snd‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hsnd : ∀ v : EnergySpace, ‖v.snd‖ ≤ ‖v‖ := fun v ↦ by
    have hsq : ‖v.snd‖ ^ 2 ≤ ‖v‖ ^ 2 := by rw [norm_sq_energySpace]; nlinarith [sq_nonneg ‖v.fst‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hin : ∀ {L₁ L₂ : EnergySpace → H2R} {T₁ T₂ : H2R → Lp ℝ 2 (volume : Measure ℝ)},
      (∀ v, ‖L₁ v‖ ≤ ‖v‖) → (∀ v, ‖L₂ v‖ ≤ ‖v‖) → (∀ x, ‖T₁ x‖ ≤ ‖x‖) → (∀ x, ‖T₂ x‖ ≤ ‖x‖) →
      |⟪T₁ (L₁ u), T₂ (L₂ w)⟫_ℝ| ≤ ‖u‖ * ‖w‖ := fun hL₁ hL₂ hT₁ hT₂ ↦
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul ((hT₁ _).trans (hL₁ u)) ((hT₂ _).trans (hL₂ w)) (norm_nonneg _) (norm_nonneg _))
  have hv1 := hin hfst hfst norm_h2ValueL_le norm_h2ValueL_le
  have hd1 := hin hfst hfst norm_h2DerivL_le norm_h2DerivL_le
  have hs1 := hin hfst hfst norm_h2SecondDerivL_le norm_h2SecondDerivL_le
  have hv2 := hin hsnd hsnd norm_h2ValueL_le norm_h2ValueL_le
  have hd2 := hin hsnd hsnd norm_h2DerivL_le norm_h2DerivL_le
  have hs2 := hin hsnd hsnd norm_h2SecondDerivL_le norm_h2SecondDerivL_le
  have hv12 := hin hfst hsnd norm_h2ValueL_le norm_h2ValueL_le
  have hv21 := hin hsnd hfst norm_h2ValueL_le norm_h2ValueL_le
  have hd12 := hin hfst hsnd norm_h2DerivL_le norm_h2DerivL_le
  have hd21 := hin hsnd hfst norm_h2DerivL_le norm_h2DerivL_le
  have hs12 := hin hfst hsnd norm_h2SecondDerivL_le norm_h2SecondDerivL_le
  have hs21 := hin hsnd hfst norm_h2SecondDerivL_le norm_h2SecondDerivL_le
  have hmul : ∀ (r t : ℝ), |t| ≤ ‖u‖ * ‖w‖ → |r * t| ≤ |r| * (‖u‖ * ‖w‖) := fun r t ht ↦
    (abs_mul r t).le.trans (mul_le_mul_of_nonneg_left ht (abs_nonneg r))
  have hmul2 : ∀ (r t₁ t₂ : ℝ), |t₁| ≤ ‖u‖ * ‖w‖ → |t₂| ≤ ‖u‖ * ‖w‖ →
      |r * (t₁ + t₂)| ≤ 2 * |r| * (‖u‖ * ‖w‖) := fun r t₁ t₂ h1 h2 ↦ by
    calc |r * (t₁ + t₂)| = |r| * |t₁ + t₂| := abs_mul r (t₁ + t₂)
      _ ≤ |r| * (2 * (‖u‖ * ‖w‖)) :=
          mul_le_mul_of_nonneg_left ((abs_add_le t₁ t₂).trans (by linarith)) (abs_nonneg r)
      _ = 2 * |r| * (‖u‖ * ‖w‖) := by ring
  have hc_term := hmul (-c) _ hd1; rw [abs_neg] at hc_term
  have ha_term := hmul (-a) _ hd2; rw [abs_neg] at ha_term
  have hc2_term := hmul c₂ _ hs1; have ha2_term := hmul a₂ _ hs2
  have hb_term := hmul2 b _ _ hd12 hd21; have hb2_term := hmul2 b₂ _ _ hs12 hs21
  rw [Bω_def]
  have hcross : |ω * (⟪h2ValueL u.fst, h2ValueL w.snd⟫_ℝ + ⟪h2ValueL u.snd, h2ValueL w.fst⟫_ℝ +
      b * (⟪h2DerivL u.fst, h2DerivL w.snd⟫_ℝ + ⟪h2DerivL u.snd, h2DerivL w.fst⟫_ℝ) +
      b₂ * (⟪h2SecondDerivL u.fst, h2SecondDerivL w.snd⟫_ℝ +
        ⟪h2SecondDerivL u.snd, h2SecondDerivL w.fst⟫_ℝ))| ≤
      2 * |ω| * (1 + |b| + |b₂|) * (‖u‖ * ‖w‖) := by
    rw [abs_mul]
    calc |ω| * _ ≤ |ω| * (2 * (1 + |b| + |b₂|) * (‖u‖ * ‖w‖)) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ω)
          exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
            (add_le_add ((abs_add_le _ _).trans (add_le_add hv12 hv21)) hb_term)) hb2_term).trans
            (by linarith))
      _ = 2 * |ω| * (1 + |b| + |b₂|) * (‖u‖ * ‖w‖) := by ring
  have hdiag : |⟪h2ValueL u.fst, h2ValueL w.fst⟫_ℝ - c * ⟪h2DerivL u.fst, h2DerivL w.fst⟫_ℝ +
      c₂ * ⟪h2SecondDerivL u.fst, h2SecondDerivL w.fst⟫_ℝ +
      ⟪h2ValueL u.snd, h2ValueL w.snd⟫_ℝ - a * ⟪h2DerivL u.snd, h2DerivL w.snd⟫_ℝ +
      a₂ * ⟪h2SecondDerivL u.snd, h2SecondDerivL w.snd⟫_ℝ| ≤
      (2 + |a| + |c| + |a₂| + |c₂|) * (‖u‖ * ‖w‖) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_mul_eq_neg_mul, neg_mul_eq_neg_mul]
    exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add hv1 hc_term)) hc2_term)) hv2)) ha_term)) ha2_term).trans
      (by linarith))
  exact (abs_sub _ _).trans ((add_le_add hdiag hcross).trans (le_of_eq (by ring)))

/-- Continuous bilinear form associated to `Bω`. -/
def BωCLM (a b c a₂ b₂ c₂ ω : ℝ) : EnergySpace →L[ℝ] EnergySpace →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (Bω a b c a₂ b₂ c₂ ω) (Bω_add_left a b c a₂ b₂ c₂ ω)
      (fun t u w ↦ by simpa only [smul_eq_mul] using Bω_smul_left a b c a₂ b₂ c₂ ω t u w)
      (Bω_add_right a b c a₂ b₂ c₂ ω)
      (fun t u w ↦ by simpa only [smul_eq_mul] using Bω_smul_right a b c a₂ b₂ c₂ ω t u w))
    (2 + |a| + |c| + |a₂| + |c₂| + 2 * |ω| * (1 + |b| + |b₂|)) fun u w ↦ by
      simpa only [LinearMap.mk₂_apply, Real.norm_eq_abs] using abs_Bω_le a b c a₂ b₂ c₂ ω u w

/-- Evaluation formula for `BωCLM`. -/
theorem BωCLM_apply (a b c a₂ b₂ c₂ ω : ℝ) (u w : EnergySpace) :
    BωCLM a b c a₂ b₂ c₂ ω u w = Bω a b c a₂ b₂ c₂ ω u w := by simp [BωCLM]

/-- Fréchet derivative of the quadratic energy `I_ω` at `u`: `DI_ω(u)(h) = 2 B_ω(u, h)`. -/
theorem hasFDerivAt_Iω (a b c a₂ b₂ c₂ ω : ℝ) (u : EnergySpace) :
    HasFDerivAt (Iω a b c a₂ b₂ c₂ ω) ((2 : ℝ) • BωCLM a b c a₂ b₂ c₂ ω u) u := by
  have heq : Iω a b c a₂ b₂ c₂ ω = fun x ↦ BωCLM a b c a₂ b₂ c₂ ω x x :=
    funext fun x ↦ (Bω_self a b c a₂ b₂ c₂ ω x).symm.trans (BωCLM_apply a b c a₂ b₂ c₂ ω x x).symm
  rw [heq]
  refine ((BωCLM a b c a₂ b₂ c₂ ω).hasFDerivAt.clm_apply (hasFDerivAt_id u)).congr_fderiv ?_
  ext h
  simp only [add_apply, smul_apply, smul_eq_mul, comp_apply, id_apply, flip_apply]
  dsimp only [id]
  rw [BωCLM_apply, BωCLM_apply, Bω_symm _ _ _ _ _ _ _ h u]
  ring

/-- `I_ω` is smooth (`C^∞`) on `EnergySpace`. -/
theorem contDiff_Iω (a b c a₂ b₂ c₂ ω : ℝ) : ContDiff ℝ ⊤ (Iω a b c a₂ b₂ c₂ ω) := by
  have heq : Iω a b c a₂ b₂ c₂ ω = fun x ↦ BωCLM a b c a₂ b₂ c₂ ω x x :=
    funext fun x ↦ (Bω_self a b c a₂ b₂ c₂ ω x).symm.trans (BωCLM_apply a b c a₂ b₂ c₂ ω x x).symm
  rw [heq]
  exact (BωCLM a b c a₂ b₂ c₂ ω).contDiff.clm_apply contDiff_id

/-- Evaluation of `fderiv ℝ (Iω ...) u h = 2 B_ω(u, h)`. -/
theorem fderiv_Iω_apply (a b c a₂ b₂ c₂ ω : ℝ) (u h : EnergySpace) :
    fderiv ℝ (Iω a b c a₂ b₂ c₂ ω) u h = 2 * Bω a b c a₂ b₂ c₂ ω u h := by
  rw [(hasFDerivAt_Iω a b c a₂ b₂ c₂ ω u).fderiv, smul_apply, smul_eq_mul, BωCLM_apply]

/-- Self-evaluation `fderiv ℝ (Iω ...) u u = 2 I_ω(u)`. -/
theorem fderiv_Iω_apply_self (a b c a₂ b₂ c₂ ω : ℝ) (u : EnergySpace) :
    fderiv ℝ (Iω a b c a₂ b₂ c₂ ω) u u = 2 * Iω a b c a₂ b₂ c₂ ω u := by
  rw [fderiv_Iω_apply, Bω_self]

end Papers.arxiv_2502_15106
