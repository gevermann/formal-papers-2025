module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Nicodeme, "Bounded Discrete
   Bridges", arXiv:2506.02982 (v3), https://arxiv.org/abs/2506.02982v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02982.Defs
public import Papers.arxiv_2506_02982.StructuralAndDomination

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Strip Domination (Remark 4) and Example 3 Critical Points

This module formalizes two v3 results from Pierre Nicodème, *Bounded Discrete Bridges*
(`arXiv:2506.02982v3`, `rhbridge.tex`), using only standard Lean axioms:

1. **Remark 4** (`rem:domi`, `rhbridge.tex:1013-1020`): On any compact subinterval `[a, b]`
   strictly inside `(0, ρ)`, there exist `s₀ > 0` and `δ > 0` such that on the compact
   horizontal strip `z.re ∈ [a, b]`, `|z.im| ≤ s₀`, the kernel `K(z, u)` stays inside
   `‖z‖ < ρ`, admits unique roots `u₁z` and `v₁z` near the real dominant
   roots `u₁(z.re)` and `v₁(z.re)`, and retains strict domination over all other nonzero roots;
   moreover, any fixed-width strip `|Im z| = s > 0` exits the disk `‖z‖ < ρ` before `Re z = ρ`.
2. **Example 3** (`ex:Hj`, `rhbridge.tex:1421-1443`): Factorization of `P'(u)` for
   `exampleNegCoeffWalk`, verification of the display typo at `u = 2`, exact Cardano roots
   `τ₀, τ₁, τ₂, τ₃`, and strict separation `1 = ρ < ‖P(τᵢ)⁻¹‖` for `i = 1, 2, 3`.
-/

namespace Papers.arxiv_2506_02982

public section

open scoped BigOperators Topology
open Finset Filter

/-! ### Section 1: Remark 4 (`rem:domi`) — Domination on Compact Strips -/

private lemma annulus_zpow_bound {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) {w : ℂ} (hw₁ : R₁ ≤ ‖w‖)
    (hw₂ : ‖w‖ ≤ R₂) (k : ℤ) : ‖w ^ k‖ ≤ R₁ ^ k + R₂ ^ k := by
  rw [norm_zpow]; have hR₂ : 0 < R₂ := lt_of_lt_of_le hR₁ (hw₁.trans hw₂)
  rcases le_or_gt 0 k with hk | hk
  · set n : ℕ := k.toNat; have hn : k = (n : ℤ) := by omega
    rw [hn, zpow_natCast, zpow_natCast, zpow_natCast]
    have := pow_le_pow_left₀ (norm_nonneg w) hw₂ n; linarith [pow_pos hR₁ n]
  · set n : ℕ := (-k).toNat; have hn : k = -(n : ℤ) := by omega
    rw [hn, zpow_neg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast]
    have := inv_anti₀ (pow_pos hR₁ n) (pow_le_pow_left₀ (le_of_lt hR₁) hw₁ n)
    linarith [inv_pos.mpr (pow_pos hR₂ n)]

private lemma derivP_bound_on_annulus (W : DirectedWalk) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR₁₂ : R₁ ≤ R₂) :
    ∃ M₁ : ℝ, 0 < M₁ ∧ ∀ w : ℂ, R₁ ≤ ‖w‖ → ‖w‖ ≤ R₂ → ‖W.derivP w‖ ≤ M₁ := by
  have hR₂ : 0 < R₂ := lt_of_lt_of_le hR₁ hR₁₂
  set B₁ : ℝ := ∑ j ∈ W.jumpRange,
    |(W.weight j : ℝ)| * |(j : ℝ)| * (R₁ ^ (j - 1) + R₂ ^ (j - 1))
  refine ⟨B₁ + 1, by linarith [Finset.sum_nonneg (s := W.jumpRange) fun j _ =>
      show 0 ≤ |(W.weight j : ℝ)| * |(j : ℝ)| * (R₁ ^ (j - 1) + R₂ ^ (j - 1)) by positivity],
    fun w hw₁ hw₂ => ?_⟩
  rw [W.derivP_def]
  refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun j _ => ?_) (by linarith))
  rw [norm_mul, norm_mul, Complex.norm_ratCast, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left (annulus_zpow_bound hR₁ hw₁ hw₂ (j - 1)) (by positivity)

private lemma deriv2P_bound_on_annulus (W : DirectedWalk) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR₁₂ : R₁ ≤ R₂) :
    ∃ M₂ : ℝ, 0 < M₂ ∧ ∀ w : ℂ, R₁ ≤ ‖w‖ → ‖w‖ ≤ R₂ → ‖W.deriv2P w‖ ≤ M₂ := by
  have hR₂ : 0 < R₂ := lt_of_lt_of_le hR₁ hR₁₂
  set B₂ : ℝ := ∑ j ∈ W.jumpRange,
    |(W.weight j : ℝ)| * |(j : ℝ)| * |(j : ℝ) - 1| * (R₁ ^ (j - 2) + R₂ ^ (j - 2))
  refine ⟨B₂ + 1, by linarith [Finset.sum_nonneg (s := W.jumpRange) fun j _ =>
      show 0 ≤ |(W.weight j : ℝ)| * |(j : ℝ)| * |(j : ℝ) - 1| *
        (R₁ ^ (j - 2) + R₂ ^ (j - 2)) by positivity],
    fun w hw₁ hw₂ => ?_⟩
  rw [W.deriv2P_def]
  refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun j _ => ?_) (by linarith))
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ratCast, Complex.norm_intCast,
    show ‖(j : ℂ) - 1‖ = |(j : ℝ) - 1| by
      rw [show (j : ℂ) - 1 = (((j : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]]
  exact mul_le_mul_of_nonneg_left (annulus_zpow_bound hR₁ hw₁ hw₂ (j - 2)) (by positivity)

private lemma closedBall_real_annulus {r₀ r_min r_max δ : ℝ} (hrm : 0 < r_min)
    (hr₀_min : r_min ≤ r₀) (hr₀_max : r₀ ≤ r_max) (hδ1 : δ ≤ r_min / 2)
    {w : ℂ} (hw : w ∈ Metric.closedBall (r₀ : ℂ) δ) :
    r_min / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ r_max + r_min / 2 := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have h1 := norm_sub_norm_le (r₀ : ℂ) w
  have h2 : ‖w‖ ≤ ‖w - (r₀ : ℂ)‖ + ‖(r₀ : ℂ)‖ := by
    simpa [add_comm] using norm_le_insert' w (r₀ : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1 h2
  rw [norm_sub_rev] at h1; exact ⟨by linarith, by linarith⟩

private lemma contraction_root_in_closedBall (W : DirectedWalk)
    {a b r_min r_max m M₁ M₂ δ s₁ : ℝ}
    (ha : 0 < a) (hrm : 0 < r_min) (hm : 0 < m)
    (hM₁ : ∀ w : ℂ, r_min / 2 ≤ ‖w‖ → ‖w‖ ≤ r_max + r_min / 2 → ‖W.derivP w‖ ≤ M₁)
    (hM₂ : ∀ w : ℂ, r_min / 2 ≤ ‖w‖ → ‖w‖ ≤ r_max + r_min / 2 → ‖W.deriv2P w‖ ≤ M₂)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ r_min / 2) (hδM₂ : b * M₂ * δ ≤ (a * m) / 4)
    (hs₁0 : 0 < s₁) (hs₁M₁ : s₁ * M₁ ≤ (a * m) / 4) (hs₁δ : s₁ ≤ (a ^ 2 * m * δ) / 2)
    {z : ℂ} (hz_re : z.re ∈ Set.Icc a b) (hz_im : |z.im| ≤ s₁)
    {r₀ : ℝ} (hr₀_min : r_min ≤ r₀) (hr₀_max : r₀ ≤ r_max)
    (hroot₀ : 1 - z.re * W.evalPReal r₀ = 0) (hder₀ : m ≤ |W.derivPReal r₀|) :
    ∃! w : ℂ, w ∈ Metric.closedBall (r₀ : ℂ) δ ∧ (W.kernelPoly z).eval w = 0 := by
  set x : ℝ := z.re
  have hx_pos : 0 < x := lt_of_lt_of_le ha hz_re.1
  have hder₀_ne : W.derivPReal r₀ ≠ 0 := fun h0 => by rw [h0, abs_zero] at hder₀; linarith
  set D : ℂ := -(x : ℂ) * W.derivP (r₀ : ℂ)
  have hD_norm : a * m ≤ ‖D‖ := by
    rw [norm_mul, norm_neg, Complex.norm_real, W.derivP_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hx_pos), Real.norm_eq_abs]
    exact mul_le_mul hz_re.1 hder₀ (le_of_lt hm) (le_of_lt hx_pos)
  have hD_ne : D ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (mul_pos ha hm) hD_norm))
  have hzx : ‖z - (x : ℂ)‖ = |z.im| := by
    have h : z - (x : ℂ) = (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [x]
    rw [h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  let T : ℂ → ℂ := fun w => w - (1 - z * W.evalP w) / D
  have hball_ann : ∀ w ∈ Metric.closedBall (r₀ : ℂ) δ,
      r_min / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ r_max + r_min / 2 := fun _ hw =>
    closedBall_real_annulus hrm hr₀_min hr₀_max hδ1 hw
  have hw_ne_ball : ∀ w ∈ Metric.closedBall (r₀ : ℂ) δ, w ≠ 0 := fun w hw =>
    norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (half_pos hrm) (hball_ann w hw).1))
  have hT_deriv : ∀ w ∈ Metric.closedBall (r₀ : ℂ) δ,
      HasDerivAt T (1 + (z * W.derivP w) / D) w := fun w hw =>
    ((hasDerivAt_id w).sub (((hasDerivAt_const w (1 : ℂ)).sub
      ((W.hasDerivAt_evalP (hw_ne_ball w hw)).const_mul z)).div_const D)).congr_deriv (by ring)
  have hT_lip : ∀ u ∈ Metric.closedBall (r₀ : ℂ) δ, ∀ v ∈ Metric.closedBall (r₀ : ℂ) δ,
      ‖T u - T v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
    have hT_bd : ∀ w ∈ Metric.closedBall (r₀ : ℂ) δ, ‖deriv T w‖ ≤ 1 / 2 := by
      intro w hw; rw [(hT_deriv w hw).deriv]
      have hr₀_in := Metric.mem_closedBall_self (le_of_lt hδ0) (x := (r₀ : ℂ))
      have hM₂_nn : 0 ≤ M₂ := le_trans (norm_nonneg _)
        (hM₂ (r₀ : ℂ) (hball_ann _ hr₀_in).1 (hball_ann _ hr₀_in).2)
      have hdiff_dP : ‖W.derivP w - W.derivP (r₀ : ℂ)‖ ≤ M₂ * δ := by
        have hmv := (convex_closedBall (r₀ : ℂ) δ).norm_image_sub_le_of_norm_deriv_le
          (fun t ht => (W.hasDerivAt_derivP (hw_ne_ball t ht)).differentiableAt)
          (fun t ht => by
            rw [(W.hasDerivAt_derivP (hw_ne_ball t ht)).deriv]
            exact hM₂ t (hball_ann t ht).1 (hball_ann t ht).2) hr₀_in hw
        rw [Metric.mem_closedBall, dist_eq_norm] at hw
        exact hmv.trans (mul_le_mul_of_nonneg_left hw hM₂_nn)
      have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx_pos)
      have hd_ne : W.derivP (r₀ : ℂ) ≠ 0 := by
        rw [W.derivP_ofReal]; exact Complex.ofReal_ne_zero.mpr hder₀_ne
      have hnum_eq : 1 + (z * W.derivP w) / D =
          ((x : ℂ) * (W.derivP (r₀ : ℂ) - W.derivP w) - (z - (x : ℂ)) * W.derivP w) /
            ((x : ℂ) * W.derivP (r₀ : ℂ)) := by
        rw [show D = -((x : ℂ) * W.derivP (r₀ : ℂ)) by simp [D]]; field_simp [hx_ne, hd_ne]; ring
      have h1 : ‖(x : ℂ) * (W.derivP (r₀ : ℂ) - W.derivP w)‖ ≤ b * M₂ * δ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hx_pos), norm_sub_rev,
          mul_assoc]
        exact (mul_le_mul_of_nonneg_left hdiff_dP (le_of_lt hx_pos)).trans
          (mul_le_mul_of_nonneg_right hz_re.2 (mul_nonneg hM₂_nn (le_of_lt hδ0)))
      have h2 : ‖(z - (x : ℂ)) * W.derivP w‖ ≤ s₁ * M₁ := by
        rw [norm_mul, hzx]
        exact mul_le_mul hz_im (hM₁ w (hball_ann w hw).1 (hball_ann w hw).2)
          (norm_nonneg _) (le_of_lt hs₁0)
      rw [hnum_eq, norm_div, show ‖(x : ℂ) * W.derivP (r₀ : ℂ)‖ = ‖D‖ by simp [D]]
      calc _ ≤ ((a * m) / 2) / (a * m) :=
            div_le_div₀ (by positivity) (le_trans (norm_sub_le _ _) (by linarith))
              (mul_pos ha hm) hD_norm
        _ = 1 / 2 := by field_simp [ne_of_gt ha, ne_of_gt hm]
    intro u hu v hv
    simpa [mul_comm] using (convex_closedBall (r₀ : ℂ) δ).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hT_deriv t ht).differentiableAt) hT_bd hv hu
  have hTr₀ : ‖T (r₀ : ℂ) - (r₀ : ℂ)‖ ≤ δ / 2 := by
    have hP₀ : 1 - z * W.evalP (r₀ : ℂ) = -(z - (x : ℂ)) * (W.evalPReal r₀ : ℂ) := by
      rw [W.evalP_ofReal]
      have hrx : ((1 - x * W.evalPReal r₀ : ℝ) : ℂ) = 0 := by rw [hroot₀, Complex.ofReal_zero]
      push_cast at hrx; linear_combination hrx
    have hP_pos := W.evalPReal_pos (lt_of_lt_of_le hrm hr₀_min)
    have hP_le : W.evalPReal r₀ ≤ a⁻¹ := by
      rw [eq_inv_of_mul_eq_one_right (by linarith : x * W.evalPReal r₀ = 1)]
      exact inv_anti₀ ha hz_re.1
    simp only [T, sub_sub_cancel_left, norm_neg, norm_div, hP₀, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hP_pos), hzx]
    calc (|z.im| * W.evalPReal r₀) / ‖D‖
        ≤ (s₁ * a⁻¹) / (a * m) := div_le_div₀ (by positivity)
            (mul_le_mul hz_im hP_le (le_of_lt hP_pos) (le_of_lt hs₁0)) (mul_pos ha hm) hD_norm
      _ = s₁ / (a ^ 2 * m) := by field_simp [ne_of_gt ha, ne_of_gt hm]
      _ ≤ ((a ^ 2 * m * δ) / 2) / (a ^ 2 * m) := div_le_div_of_nonneg_right hs₁δ (by positivity)
      _ = δ / 2 := by field_simp [ne_of_gt ha, ne_of_gt hm]
  have hmaps : Set.MapsTo T (Metric.closedBall (r₀ : ℂ) δ) (Metric.closedBall (r₀ : ℂ) δ) :=
    fun w hw => by
      have hw_n := hw; rw [Metric.mem_closedBall, dist_eq_norm] at hw_n ⊢
      have := hT_lip w hw (r₀ : ℂ) (Metric.mem_closedBall_self (le_of_lt hδ0))
      linarith [norm_sub_le_norm_sub_add_norm_sub (T w) (T (r₀ : ℂ)) (r₀ : ℂ)]
  have hcontract : ContractingWith (1 / 2 : NNReal)
      (hmaps.restrict T (Metric.closedBall (r₀ : ℂ) δ) (Metric.closedBall (r₀ : ℂ) δ)) :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => by
      simpa [Subtype.dist_eq, dist_eq_norm] using hT_lip u.1 u.2 v.1 v.2⟩
  obtain ⟨w, hw_mem, hw_fp, _⟩ := hcontract.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps (Metric.mem_closedBall_self (le_of_lt hδ0))
    (edist_ne_top _ _)
  have hroot_iff : ∀ u ∈ Metric.closedBall (r₀ : ℂ) δ,
      (W.kernelPoly z).eval u = 0 ↔ T u = u := fun u hu => by
    rw [W.kernelPoly_eval_eq z (hw_ne_ball u hu), mul_eq_zero,
      or_iff_right (pow_ne_zero _ (hw_ne_ball u hu))]
    refine ⟨fun h0 => by simp [T, h0], fun hfp => ?_⟩
    have hsub : T u - u = -((1 - z * W.evalP u) / D) := by simp [T]
    rw [hfp, sub_self, eq_comm, neg_eq_zero, div_eq_zero_iff] at hsub
    exact hsub.resolve_right hD_ne
  refine ⟨w, ⟨hw_mem, (hroot_iff w hw_mem).mpr hw_fp⟩, fun u ⟨hu_mem, hu_root⟩ => ?_⟩
  have := hT_lip u hu_mem w hw_mem
  rw [(hroot_iff u hu_mem).mp hu_root, hw_fp] at this
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (u - w)]))

private lemma smallRoot_bounds_of_Icc (W : DirectedWalk) {a b x u_a u_b u₁ : ℝ}
    (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b)
    (hu_a : 0 < u_a ∧ u_a < W.structuralConst ∧ 1 - a * W.evalPReal u_a = 0)
    (hu_b : 0 < u_b ∧ u_b < W.structuralConst ∧ 1 - b * W.evalPReal u_b = 0)
    (hu₁ : 0 < u₁ ∧ u₁ < W.structuralConst ∧ 1 - x * W.evalPReal u₁ = 0) :
    u_a ≤ u₁ ∧ u₁ ≤ u_b := by
  have hx : 0 < x := lt_of_lt_of_le ha hax
  have hPa : W.evalPReal u_a = a⁻¹ := eq_inv_of_mul_eq_one_right (by linarith [hu_a.2.2])
  have hPx : W.evalPReal u₁ = x⁻¹ := eq_inv_of_mul_eq_one_right (by linarith [hu₁.2.2])
  have hPb : W.evalPReal u_b = b⁻¹ := eq_inv_of_mul_eq_one_right (by linarith [hu_b.2.2])
  refine ⟨?_, ?_⟩ <;> by_contra hlt <;> push Not at hlt
  · have := W.strictAntiOn_evalPReal ⟨hu₁.1, le_of_lt hu₁.2.1⟩ ⟨hu_a.1, le_of_lt hu_a.2.1⟩ hlt
    linarith [inv_anti₀ ha hax]
  · have := W.strictAntiOn_evalPReal ⟨hu_b.1, le_of_lt hu_b.2.1⟩ ⟨hu₁.1, le_of_lt hu₁.2.1⟩ hlt
    linarith [inv_anti₀ hx hxb]

private lemma largeRoot_bounds_of_Icc (W : DirectedWalk) {a b x v_a v_b v₁ : ℝ}
    (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b)
    (hv_a : W.structuralConst < v_a ∧ 1 - a * W.evalPReal v_a = 0)
    (hv_b : W.structuralConst < v_b ∧ 1 - b * W.evalPReal v_b = 0)
    (hv₁ : W.structuralConst < v₁ ∧ 1 - x * W.evalPReal v₁ = 0) :
    v_b ≤ v₁ ∧ v₁ ≤ v_a := by
  have hx : 0 < x := lt_of_lt_of_le ha hax
  have hPa : W.evalPReal v_a = a⁻¹ := eq_inv_of_mul_eq_one_right (by linarith [hv_a.2])
  have hPx : W.evalPReal v₁ = x⁻¹ := eq_inv_of_mul_eq_one_right (by linarith [hv₁.2])
  have hPb : W.evalPReal v_b = b⁻¹ := eq_inv_of_mul_eq_one_right (by linarith [hv_b.2])
  refine ⟨?_, ?_⟩ <;> by_contra hlt <;> push Not at hlt
  · have := W.strictMonoOn_evalPReal (le_of_lt hv₁.1) (le_of_lt hv_b.1) hlt
    linarith [inv_anti₀ hx hxb]
  · have := W.strictMonoOn_evalPReal (le_of_lt hv_a.1) (le_of_lt hv₁.1) hlt
    linarith [inv_anti₀ ha hax]

private lemma evalPReal_eq_zero_of_tendsto (W : DirectedWalk) {zn : ℕ → ℂ} {rn : ℕ → ℝ}
    {x₀ r₀ : ℝ} (hr₀ : 0 < r₀) (hzero : ∀ n, 1 - (zn n).re * W.evalPReal (rn n) = 0)
    (hz : Tendsto (fun n => (zn n).re) atTop (𝓝 x₀)) (hr : Tendsto rn atTop (𝓝 r₀)) :
    1 - x₀ * W.evalPReal r₀ = 0 := by
  have hlim : Tendsto (fun n => 1 - (zn n).re * W.evalPReal (rn n)) atTop
      (𝓝 (1 - x₀ * W.evalPReal r₀)) :=
    tendsto_const_nhds.sub
      (hz.mul ((W.hasDerivAt_evalPReal (ne_of_gt hr₀)).continuousAt.tendsto.comp hr))
  have h0 : (fun n => 1 - (zn n).re * W.evalPReal (rn n)) = fun _ => (0 : ℝ) := funext hzero
  rw [h0] at hlim; exact tendsto_nhds_unique hlim tendsto_const_nhds

private lemma kernelPoly_eval_eq_zero_of_tendsto (W : DirectedWalk) {zn wn : ℕ → ℂ}
    {x₀ : ℝ} {w₀ : ℂ} (hw₀ : w₀ ≠ 0) (hne : ∀ n, wn n ≠ 0)
    (hkr : ∀ n, (W.kernelPoly (zn n)).eval (wn n) = 0)
    (hz : Tendsto zn atTop (𝓝 (x₀ : ℂ))) (hw : Tendsto wn atTop (𝓝 w₀)) :
    1 - (x₀ : ℂ) * W.evalP w₀ = 0 := by
  have hlim : Tendsto (fun n => 1 - zn n * W.evalP (wn n)) atTop
      (𝓝 (1 - (x₀ : ℂ) * W.evalP w₀)) :=
    tendsto_const_nhds.sub (hz.mul ((W.hasDerivAt_evalP hw₀).continuousAt.tendsto.comp hw))
  have h0 : (fun n => 1 - zn n * W.evalP (wn n)) = fun _ => (0 : ℂ) := funext fun n => by
    have hk := hkr n
    rw [W.kernelPoly_eval_eq _ (hne n), mul_eq_zero] at hk
    exact hk.resolve_left (pow_ne_zero _ (hne n))
  rw [h0] at hlim; exact tendsto_nhds_unique hlim tendsto_const_nhds

private lemma strip_domi_subseq (W : DirectedWalk) {a b δ s₁ r_min r_max M_w : ℝ}
    (ha : 0 < a) (hδ0 : 0 < δ) (hrm : 2 * δ ≤ r_min)
    {sn : ℕ → ℝ} (hsn_le : ∀ n, sn n ≤ s₁) (hsn_lim : Tendsto sn atTop (𝓝 0))
    {zn wn rzn : ℕ → ℂ} {rn : ℕ → ℝ}
    (hzn_re : ∀ n, (zn n).re ∈ Set.Icc a b) (hzn_im : ∀ n, |(zn n).im| ≤ sn n)
    (hrn_mem : ∀ n, rn n ∈ Set.Icc r_min r_max)
    (hrn_root : ∀ n, 1 - (zn n).re * W.evalPReal (rn n) = 0)
    (hrzn_mem : ∀ n, rzn n ∈ Metric.closedBall (rn n : ℂ) δ)
    (hrzn_root : ∀ n, (W.kernelPoly (zn n)).eval (rzn n) = 0)
    (hwn_ne : ∀ n, wn n ≠ 0) (hwn_root : ∀ n, (W.kernelPoly (zn n)).eval (wn n) = 0)
    (huniq : ∀ x ∈ Set.Icc a b, ∀ r ∈ Set.Icc r_min r_max, 1 - x * W.evalPReal r = 0 →
      ∃! u ∈ Metric.closedBall (r : ℂ) δ, (W.kernelPoly (x : ℂ)).eval u = 0)
    {P : ℕ → Prop} (hP : ∃ᶠ n in atTop, P n)
    (hwn_lb : ∀ n, P n → δ ≤ ‖wn n‖) (hwn_ub : ∀ n, P n → ‖wn n‖ ≤ M_w) :
    ∃ (χ : ℕ → ℕ) (x₀ : ℝ) (w₀ : ℂ) (r₀ : ℝ),
      (∀ k, P (χ k)) ∧ x₀ ∈ Set.Icc a b ∧ r₀ ∈ Set.Icc r_min r_max ∧
      1 - x₀ * W.evalPReal r₀ = 0 ∧ w₀ ≠ 0 ∧ 1 - (x₀ : ℂ) * W.evalP w₀ = 0 ∧
      Tendsto (fun k => wn (χ k)) atTop (𝓝 w₀) ∧
      Tendsto (fun k => rzn (χ k)) atTop (𝓝 (r₀ : ℂ)) ∧
      Tendsto (fun k => rn (χ k)) atTop (𝓝 r₀) := by
  obtain ⟨ψ, hψ_mono, hψ_P⟩ := Filter.extraction_of_frequently_atTop hP
  let K : Set ((ℂ × ℂ) × (ℂ × ℝ)) :=
    (Metric.closedBall 0 (b + s₁) ×ˢ Metric.closedBall 0 M_w) ×ˢ
      (Metric.closedBall 0 (r_max + δ) ×ˢ Set.Icc r_min r_max)
  have hK_compact : IsCompact K :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod
      ((isCompact_closedBall _ _).prod isCompact_Icc)
  have hseq_mem : ∀ k, ((zn (ψ k), wn (ψ k)), (rzn (ψ k), rn (ψ k))) ∈ K := fun k => by
    set n := ψ k
    have hzn_norm : ‖zn n‖ ≤ b + s₁ := by
      have htri := Complex.norm_le_abs_re_add_abs_im (zn n)
      rw [abs_of_nonneg (le_of_lt (lt_of_lt_of_le ha (hzn_re n).1))] at htri
      linarith [(hzn_re n).2, hzn_im n, hsn_le n]
    have hrzn_norm : ‖rzn n‖ ≤ r_max + δ := by
      have hm := hrzn_mem n; rw [Metric.mem_closedBall, dist_eq_norm] at hm
      have htri : ‖rzn n‖ ≤ ‖rzn n - (rn n : ℂ)‖ + ‖(rn n : ℂ)‖ := by
        simpa [add_comm] using norm_le_insert' (rzn n) (rn n : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [(hrn_mem n).1])] at htri
      linarith [(hrn_mem n).2]
    refine ⟨⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hzn_norm,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hwn_ub n (hψ_P k)⟩,
      ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hrzn_norm, hrn_mem n⟩⟩
  obtain ⟨p₀, hp₀_mem, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hseq_mem
  let χ : ℕ → ℕ := ψ ∘ φ
  set z₀ := p₀.1.1; set w₀ := p₀.1.2; set r₀z := p₀.2.1; set r₀ := p₀.2.2
  have hz_lim : Tendsto (fun k => zn (χ k)) atTop (𝓝 z₀) :=
    (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hφ_lim
  have hw_lim : Tendsto (fun k => wn (χ k)) atTop (𝓝 w₀) :=
    (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp hφ_lim
  have hrz_lim : Tendsto (fun k => rzn (χ k)) atTop (𝓝 r₀z) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hφ_lim
  have hr_lim : Tendsto (fun k => rn (χ k)) atTop (𝓝 r₀) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hφ_lim
  have hz₀_im : z₀.im = 0 := abs_nonpos_iff.mp <|
    le_of_tendsto_of_tendsto' (Complex.continuous_im.abs.continuousAt.tendsto.comp hz_lim)
      (hsn_lim.comp (hψ_mono.comp hφ_mono).tendsto_atTop) fun k => hzn_im (χ k)
  set x₀ : ℝ := z₀.re
  have hz_lim' : Tendsto (fun k => zn (χ k)) atTop (𝓝 (x₀ : ℂ)) :=
    (Complex.ext rfl hz₀_im : z₀ = (x₀ : ℂ)) ▸ hz_lim
  have hx₀_mem : x₀ ∈ Set.Icc a b := isClosed_Icc.mem_of_tendsto
    (Complex.continuous_re.continuousAt.tendsto.comp hz_lim)
      (Eventually.of_forall fun k => hzn_re (χ k))
  have hr₀_pos : 0 < r₀ := by linarith [hp₀_mem.2.2.1]
  have hroot_r₀ := evalPReal_eq_zero_of_tendsto W hr₀_pos (fun k => hrn_root (χ k))
    (Complex.continuous_re.continuousAt.tendsto.comp hz_lim) hr_lim
  have hrzn_lb : ∀ n, δ ≤ ‖rzn n‖ := fun n => by
    have hm := hrzn_mem n; rw [Metric.mem_closedBall, dist_eq_norm] at hm
    have htri := norm_sub_norm_le (rn n : ℂ) (rzn n)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [(hrn_mem n).1]), norm_sub_rev] at htri
    linarith [(hrn_mem n).1]
  have hr₀z_ne : r₀z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hδ0
    (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (continuous_norm.continuousAt.tendsto.comp hrz_lim) fun k => hrzn_lb (χ k))))
  have hr₀z_P := kernelPoly_eval_eq_zero_of_tendsto W hr₀z_ne
    (fun k => norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hδ0 (hrzn_lb (χ k)))))
    (fun k => hrzn_root (χ k)) hz_lim' hrz_lim
  have hr₀z_root : (W.kernelPoly (x₀ : ℂ)).eval r₀z = 0 := by
    rw [W.kernelPoly_eval_eq _ hr₀z_ne, hr₀z_P, mul_zero]
  have hr₀_root : (W.kernelPoly (x₀ : ℂ)).eval (r₀ : ℂ) = 0 := by
    rw [W.kernelPoly_eval_eq _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hr₀_pos)), W.evalP_ofReal]
    have hPc : (1 : ℂ) - (x₀ : ℂ) * (W.evalPReal r₀ : ℂ) = 0 := by exact_mod_cast hroot_r₀
    rw [hPc, mul_zero]
  have hr₀z_ball : r₀z ∈ Metric.closedBall (r₀ : ℂ) δ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp
      (hrz_lim.sub (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_lim)))
      (Eventually.of_forall fun k => by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hrzn_mem (χ k))
  obtain ⟨_, _, hr_uniq⟩ := huniq x₀ hx₀_mem r₀ hp₀_mem.2.2 hroot_r₀
  have hr₀z_eq : r₀z = (r₀ : ℂ) := (hr_uniq r₀z ⟨hr₀z_ball, hr₀z_root⟩).trans
    (hr_uniq (r₀ : ℂ) ⟨Metric.mem_closedBall_self (le_of_lt hδ0), hr₀_root⟩).symm
  have hw₀_ne : w₀ ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hδ0
    (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (continuous_norm.continuousAt.tendsto.comp hw_lim) fun k => hwn_lb (χ k) (hψ_P (φ k)))))
  exact ⟨χ, x₀, w₀, r₀, fun k => hψ_P (φ k), hx₀_mem, hp₀_mem.2.2, hroot_r₀, hw₀_ne,
    kernelPoly_eval_eq_zero_of_tendsto W hw₀_ne (fun k => hwn_ne (χ k)) (fun k => hwn_root (χ k))
      hz_lim' hw_lim,
    hw_lim, hr₀z_eq ▸ hrz_lim, hr_lim⟩

/-- **Remark 4** (`rem:domi`, `rhbridge.tex:1013-1020`, v3): on any compact subinterval
`[a, b] ⊂ (0, ρ)`, there exist `s₀ > 0` and `δ > 0` such that on the compact strip
`z.re ∈ [a, b]`, `|z.im| ≤ s₀`, we have `‖z‖ < ρ`, unique roots `u₁z` and `v₁z` near the real
roots `u₁(z.re)` and `v₁(z.re)`, and strict domination over all other nonzero kernel roots. -/
theorem remark_domi_compact_strip (W : DirectedWalk) (haper : W.IsAperiodic)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < W.domSingularity) :
    ∃ s₀ > 0, ∃ δ > 0, ∀ z : ℂ, z.re ∈ Set.Icc a b → |z.im| ≤ s₀ →
      ‖z‖ < W.domSingularity ∧
      ∀ {u₁ v₁ : ℝ},
        (0 < u₁ ∧ u₁ < W.structuralConst ∧ 1 - z.re * W.evalPReal u₁ = 0) →
        (W.structuralConst < v₁ ∧ 1 - z.re * W.evalPReal v₁ = 0) →
        ∃ u₁z v₁z : ℂ,
          (u₁z ∈ Metric.closedBall (u₁ : ℂ) δ ∧ (W.kernelPoly z).eval u₁z = 0 ∧
            ∀ u ∈ Metric.closedBall (u₁ : ℂ) δ, (W.kernelPoly z).eval u = 0 → u = u₁z) ∧
          (v₁z ∈ Metric.closedBall (v₁ : ℂ) δ ∧ (W.kernelPoly z).eval v₁z = 0 ∧
            ∀ v ∈ Metric.closedBall (v₁ : ℂ) δ, (W.kernelPoly z).eval v = 0 → v = v₁z) ∧
          u₁z ≠ 0 ∧ v₁z ≠ 0 ∧
          1 - z * W.evalP u₁z = 0 ∧ 1 - z * W.evalP v₁z = 0 ∧
          ‖u₁z‖ < ‖v₁z‖ ∧
          (∀ w : ℂ, w ≠ 0 → (W.kernelPoly z).eval w = 0 →
            (‖w‖ ≤ W.structuralConst → w ≠ u₁z → ‖w‖ < ‖u₁z‖) ∧
            (W.structuralConst ≤ ‖w‖ → w ≠ v₁z → ‖v₁z‖ < ‖w‖)) := by
  set τ : ℝ := W.structuralConst
  have hτ : 0 < τ := W.structuralConst_pos
  have ha_lt_ρ : a < W.domSingularity := lt_of_le_of_lt hab hb
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  obtain ⟨u_a, hu_a, _⟩ := W.existsUnique_domSmallRoot ha ha_lt_ρ
  obtain ⟨u_b, hu_b, _⟩ := W.existsUnique_domSmallRoot hb_pos hb
  obtain ⟨v_a, hv_a, _⟩ := W.existsUnique_domLargeRoot ha ha_lt_ρ
  obtain ⟨v_b, hv_b, _⟩ := W.existsUnique_domLargeRoot hb_pos hb
  have hu_ab : u_a ≤ u_b := (smallRoot_bounds_of_Icc W ha le_rfl hab hu_a hu_b hu_a).2
  have hv_ba : v_b ≤ v_a := (largeRoot_bounds_of_Icc W ha hab le_rfl hv_a hv_b hv_b).2
  have hdu_b_neg : W.derivPReal u_b < 0 := by
    rw [← W.derivPReal_structuralConst]; exact W.strictMonoOn_derivPReal hu_b.1 hτ hu_b.2.1
  have hdv_b_pos : 0 < W.derivPReal v_b := by
    rw [← W.derivPReal_structuralConst]
    exact W.strictMonoOn_derivPReal hτ (lt_trans hτ hv_b.1) hv_b.1
  set m : ℝ := min (-W.derivPReal u_b) (W.derivPReal v_b)
  have hm : 0 < m := lt_min (by linarith) hdv_b_pos
  have hR_le : u_a / 2 ≤ v_a + v_b / 2 := by linarith [hu_a.1, hv_b.1, hv_ba]
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := derivP_bound_on_annulus W (half_pos hu_a.1) hR_le
  obtain ⟨M₂, hM₂_pos, hM₂⟩ := deriv2P_bound_on_annulus W (half_pos hu_a.1) hR_le
  have hM₁_s : ∀ w : ℂ, u_a / 2 ≤ ‖w‖ → ‖w‖ ≤ u_b + u_a / 2 → ‖W.derivP w‖ ≤ M₁ :=
    fun w h1 h2 => hM₁ w h1 (le_trans h2 (by linarith [hu_b.2.1, hv_b.1, hv_ba]))
  have hM₂_s : ∀ w : ℂ, u_a / 2 ≤ ‖w‖ → ‖w‖ ≤ u_b + u_a / 2 → ‖W.deriv2P w‖ ≤ M₂ :=
    fun w h1 h2 => hM₂ w h1 (le_trans h2 (by linarith [hu_b.2.1, hv_b.1, hv_ba]))
  have hM₁_l : ∀ w : ℂ, v_b / 2 ≤ ‖w‖ → ‖w‖ ≤ v_a + v_b / 2 → ‖W.derivP w‖ ≤ M₁ :=
    fun w h1 h2 => hM₁ w (le_trans (by linarith [hu_a.2.1, hv_b.1]) h1) h2
  have hM₂_l : ∀ w : ℂ, v_b / 2 ≤ ‖w‖ → ‖w‖ ≤ v_a + v_b / 2 → ‖W.deriv2P w‖ ≤ M₂ :=
    fun w h1 h2 => hM₂ w (le_trans (by linarith [hu_a.2.1, hv_b.1]) h1) h2
  set δ : ℝ :=
    min (u_a / 2) (min ((τ - u_b) / 2) (min ((v_b - τ) / 2) ((a * m) / (4 * b * M₂))))
  have hδ0 : 0 < δ := lt_min (half_pos hu_a.1) (lt_min (by linarith [hu_b.2.1])
    (lt_min (by linarith [hv_b.1]) (div_pos (mul_pos ha hm) (by positivity))))
  have hδ_ua : δ ≤ u_a / 2 := min_le_left _ _
  have hδ_vb : δ ≤ v_b / 2 := le_trans hδ_ua (by linarith [hu_a.2.1, hv_b.1])
  have hδ_ub : u_b + δ < τ := by
    have : δ ≤ (τ - u_b) / 2 := le_trans (min_le_right _ _) (min_le_left _ _); linarith [hu_b.2.1]
  have hδ_vbtau : τ < v_b - δ := by
    have : δ ≤ (v_b - τ) / 2 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith [hv_b.1]
  have hδ_M₂ : b * M₂ * δ ≤ (a * m) / 4 :=
    (mul_le_mul_of_nonneg_left
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      (by positivity)).trans_eq (by field_simp [ne_of_gt hb_pos, ne_of_gt hM₂_pos])
  set s₁ : ℝ := min ((W.domSingularity - b) / 2) (min ((a * m) / (4 * M₁)) ((a ^ 2 * m * δ) / 2))
  have hs₁0 : 0 < s₁ := lt_min (by linarith) (lt_min (div_pos (mul_pos ha hm) (by positivity))
    (div_pos (mul_pos (mul_pos (sq_pos_of_pos ha) hm) hδ0) two_pos))
  have hs₁_disk : s₁ ≤ (W.domSingularity - b) / 2 := min_le_left _ _
  have hs₁_M₁ : s₁ * M₁ ≤ (a * m) / 4 :=
    (mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_left _ _))
      (le_of_lt hM₁_pos)).trans_eq (by field_simp [ne_of_gt hM₁_pos])
  have hs₁_δ : s₁ ≤ (a ^ 2 * m * δ) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hdu_bd : ∀ {u₁}, 0 < u₁ → u₁ ≤ u_b → m ≤ |W.derivPReal u₁| := fun hpos hle => by
    have hmono := W.strictMonoOn_derivPReal.monotoneOn hpos hu_b.1 hle
    rw [abs_of_neg (lt_of_le_of_lt hmono hdu_b_neg)]
    linarith [min_le_left (-W.derivPReal u_b) (W.derivPReal v_b)]
  have hdv_bd : ∀ {v₁}, v_b ≤ v₁ → m ≤ |W.derivPReal v₁| := fun {v₁} hle => by
    have hmono := W.strictMonoOn_derivPReal.monotoneOn
      (lt_trans hτ hv_b.1) (lt_trans hτ (lt_of_lt_of_le hv_b.1 hle)) hle
    rw [abs_of_pos (lt_of_lt_of_le hdv_b_pos hmono)]
    linarith [min_le_right (-W.derivPReal u_b) (W.derivPReal v_b)]
  have hlocal : ∀ z : ℂ, z.re ∈ Set.Icc a b → |z.im| ≤ s₁ →
      ‖z‖ < W.domSingularity ∧
      ∀ {u₁ v₁ : ℝ},
        (0 < u₁ ∧ u₁ < τ ∧ 1 - z.re * W.evalPReal u₁ = 0) →
        (τ < v₁ ∧ 1 - z.re * W.evalPReal v₁ = 0) →
        ∃ u₁z v₁z : ℂ,
          (u₁z ∈ Metric.closedBall (u₁ : ℂ) δ ∧ (W.kernelPoly z).eval u₁z = 0 ∧
            ∀ u ∈ Metric.closedBall (u₁ : ℂ) δ, (W.kernelPoly z).eval u = 0 → u = u₁z) ∧
          (v₁z ∈ Metric.closedBall (v₁ : ℂ) δ ∧ (W.kernelPoly z).eval v₁z = 0 ∧
            ∀ v ∈ Metric.closedBall (v₁ : ℂ) δ, (W.kernelPoly z).eval v = 0 → v = v₁z) ∧
          u₁z ≠ 0 ∧ v₁z ≠ 0 ∧ 1 - z * W.evalP u₁z = 0 ∧ 1 - z * W.evalP v₁z = 0 ∧
          ‖u₁z‖ < ‖v₁z‖ := by
    intro z hz_re hz_im
    refine ⟨?_, fun {u₁ v₁} hu₁ hv₁ => ?_⟩
    · have := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_nonneg (le_of_lt (lt_of_lt_of_le ha hz_re.1))] at this
      linarith [hz_re.2]
    · have hu_bds := smallRoot_bounds_of_Icc W ha hz_re.1 hz_re.2 hu_a hu_b hu₁
      have hv_bds := largeRoot_bounds_of_Icc W ha hz_re.1 hz_re.2 hv_a hv_b hv₁
      obtain ⟨u₁z, ⟨hu₁z_m, hu₁z_r⟩, hu₁z_u⟩ := contraction_root_in_closedBall W ha hu_a.1 hm
        hM₁_s hM₂_s hδ0 hδ_ua hδ_M₂ hs₁0 hs₁_M₁ hs₁_δ hz_re hz_im hu_bds.1 hu_bds.2
        hu₁.2.2 (hdu_bd hu₁.1 hu_bds.2)
      obtain ⟨v₁z, ⟨hv₁z_m, hv₁z_r⟩, hv₁z_u⟩ := contraction_root_in_closedBall W ha
        (lt_trans hτ hv_b.1) hm hM₁_l hM₂_l hδ0 hδ_vb hδ_M₂ hs₁0 hs₁_M₁ hs₁_δ hz_re hz_im
        hv_bds.1 hv_bds.2 hv₁.2 (hdv_bd hv_bds.1)
      have hu_lt : ‖u₁z‖ < τ := by
        have hm := hu₁z_m; rw [Metric.mem_closedBall, dist_eq_norm] at hm
        have h2 : ‖u₁z‖ ≤ ‖u₁z - (u₁ : ℂ)‖ + ‖(u₁ : ℂ)‖ := by
          simpa [add_comm] using norm_le_insert' u₁z (u₁ : ℂ)
        rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu₁.1)] at h2; linarith
      have hu_gt : u_a / 2 ≤ ‖u₁z‖ := by
        have hm := hu₁z_m; rw [Metric.mem_closedBall, dist_eq_norm] at hm
        have h1 := norm_sub_norm_le (u₁ : ℂ) u₁z
        rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu₁.1), norm_sub_rev] at h1; linarith
      have hv_norm : τ < ‖v₁z‖ := by
        have hm := hv₁z_m; rw [Metric.mem_closedBall, dist_eq_norm] at hm
        have h1 := norm_sub_norm_le (v₁ : ℂ) v₁z
        rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt (lt_trans hτ hv₁.1)),
          norm_sub_rev] at h1; linarith
      have hu_ne : u₁z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (by linarith))
      have hv_ne : v₁z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_trans hτ hv_norm))
      have hrootP : ∀ {w : ℂ}, w ≠ 0 → (W.kernelPoly z).eval w = 0 → 1 - z * W.evalP w = 0 :=
        fun hne hr => by rw [W.kernelPoly_eval_eq z hne, mul_eq_zero] at hr
                         exact hr.resolve_left (pow_ne_zero _ hne)
      exact ⟨u₁z, v₁z, ⟨hu₁z_m, hu₁z_r, fun u h1 h2 => hu₁z_u u ⟨h1, h2⟩⟩,
        ⟨hv₁z_m, hv₁z_r, fun v h1 h2 => hv₁z_u v ⟨h1, h2⟩⟩,
        hu_ne, hv_ne, hrootP hu_ne hu₁z_r, hrootP hv_ne hv₁z_r, lt_trans hu_lt hv_norm⟩
  have hdom : ∃ s₀ > 0, s₀ ≤ s₁ ∧ ∀ z : ℂ, z.re ∈ Set.Icc a b → |z.im| ≤ s₀ →
      ∀ {u₁ v₁ : ℝ},
        (0 < u₁ ∧ u₁ < τ ∧ 1 - z.re * W.evalPReal u₁ = 0) →
        (τ < v₁ ∧ 1 - z.re * W.evalPReal v₁ = 0) →
        ∀ u₁z ∈ Metric.closedBall (u₁ : ℂ) δ, (W.kernelPoly z).eval u₁z = 0 →
        ∀ v₁z ∈ Metric.closedBall (v₁ : ℂ) δ, (W.kernelPoly z).eval v₁z = 0 →
        ∀ w : ℂ, w ≠ 0 → (W.kernelPoly z).eval w = 0 →
          (‖w‖ ≤ τ → w ≠ u₁z → ‖w‖ < ‖u₁z‖) ∧
          (τ ≤ ‖w‖ → w ≠ v₁z → ‖v₁z‖ < ‖w‖) := by
    by_contra hno; push Not at hno
    let sn : ℕ → ℝ := fun n => s₁ / ((n : ℝ) + 1)
    have hsn_le : ∀ n, sn n ≤ s₁ := fun n =>
      div_le_self (le_of_lt hs₁0) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hex_bad : ∀ n : ℕ, ∃ z : ℂ, ∃ u₁ v₁ : ℝ, ∃ u₁z v₁z w : ℂ,
        z.re ∈ Set.Icc a b ∧ |z.im| ≤ sn n ∧
        (0 < u₁ ∧ u₁ < τ ∧ 1 - z.re * W.evalPReal u₁ = 0) ∧
        (τ < v₁ ∧ 1 - z.re * W.evalPReal v₁ = 0) ∧
        u₁z ∈ Metric.closedBall (u₁ : ℂ) δ ∧ (W.kernelPoly z).eval u₁z = 0 ∧
        v₁z ∈ Metric.closedBall (v₁ : ℂ) δ ∧ (W.kernelPoly z).eval v₁z = 0 ∧
        w ≠ 0 ∧ (W.kernelPoly z).eval w = 0 ∧
        ((‖w‖ ≤ τ ∧ w ≠ u₁z ∧ ‖u₁z‖ ≤ ‖w‖) ∨ (τ ≤ ‖w‖ ∧ w ≠ v₁z ∧ ‖w‖ ≤ ‖v₁z‖)) := fun n => by
      obtain ⟨z, hzr, hzi, u₁, v₁, hu₁, hv₁, u₁z, hum, hur, v₁z, hvm, hvr, w, hwn, hwr, hv⟩ :=
        hno (sn n) (div_pos hs₁0 (by positivity)) (hsn_le n)
      refine ⟨z, u₁, v₁, u₁z, v₁z, w, hzr, hzi, hu₁, hv₁, hum, hur, hvm, hvr, hwn, hwr, ?_⟩
      by_cases h1 : ‖w‖ ≤ τ ∧ w ≠ u₁z ∧ ‖u₁z‖ ≤ ‖w‖
      · exact Or.inl h1
      · exact Or.inr (hv fun a1 a2 => by by_contra hlt; push Not at hlt; exact h1 ⟨a1, a2, hlt⟩)
    choose zn u₁n v₁n u₁zn v₁zn wn hbad using hex_bad
    have hfreq : (∃ᶠ n in atTop, ‖wn n‖ ≤ τ ∧ wn n ≠ u₁zn n ∧ ‖u₁zn n‖ ≤ ‖wn n‖) ∨
        (∃ᶠ n in atTop, τ ≤ ‖wn n‖ ∧ wn n ≠ v₁zn n ∧ ‖wn n‖ ≤ ‖v₁zn n‖) := by
      by_contra hne; push Not at hne
      obtain ⟨n, hn1, hn2⟩ := (hne.1.and hne.2).exists
      rcases (hbad n).2.2.2.2.2.2.2.2.2.2 with h1 | h2
      · exact absurd (hn1 h1.1 h1.2.1) (not_lt_of_ge h1.2.2)
      · exact absurd (hn2 h2.1 h2.2.1) (not_lt_of_ge h2.2.2)
    have hsn_lim : Tendsto sn atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [sn, div_eq_mul_inv] using h1.const_mul s₁
    have hu_bds : ∀ n, u₁n n ∈ Set.Icc u_a u_b := fun n =>
      smallRoot_bounds_of_Icc W ha (hbad n).1.1 (hbad n).1.2 hu_a hu_b (hbad n).2.2.1
    have hv_bds : ∀ n, v₁n n ∈ Set.Icc v_b v_a := fun n =>
      largeRoot_bounds_of_Icc W ha (hbad n).1.1 (hbad n).1.2 hv_a hv_b (hbad n).2.2.2.1
    have huniq_u : ∀ x ∈ Set.Icc a b, ∀ r ∈ Set.Icc u_a u_b, 1 - x * W.evalPReal r = 0 →
        ∃! u ∈ Metric.closedBall (r : ℂ) δ, (W.kernelPoly (x : ℂ)).eval u = 0 :=
      fun x hx r hr hroot => contraction_root_in_closedBall W ha hu_a.1 hm hM₁_s hM₂_s hδ0
        hδ_ua hδ_M₂ hs₁0 hs₁_M₁ hs₁_δ (by simpa using hx) (by simpa using le_of_lt hs₁0)
        hr.1 hr.2 (by simpa using hroot) (hdu_bd (lt_of_lt_of_le hu_a.1 hr.1) hr.2)
    have huniq_v : ∀ x ∈ Set.Icc a b, ∀ r ∈ Set.Icc v_b v_a, 1 - x * W.evalPReal r = 0 →
        ∃! v ∈ Metric.closedBall (r : ℂ) δ, (W.kernelPoly (x : ℂ)).eval v = 0 :=
      fun x hx r hr hroot => contraction_root_in_closedBall W ha (lt_trans hτ hv_b.1) hm hM₁_l
        hM₂_l hδ0 hδ_vb hδ_M₂ hs₁0 hs₁_M₁ hs₁_δ (by simpa using hx)
        (by simpa using le_of_lt hs₁0) hr.1 hr.2 (by simpa using hroot) (hdv_bd hr.1)
    have hcontra_ball : ∀ (χ : ℕ → ℕ) (rn : ℕ → ℝ) (rzn : ℕ → ℂ) (r₀ : ℝ),
        Tendsto (fun k => wn (χ k)) atTop (𝓝 (r₀ : ℂ)) →
        Tendsto (fun k => rn (χ k)) atTop (𝓝 r₀) → (∀ k, wn (χ k) ≠ rzn (χ k)) →
        (∀ k, wn (χ k) ∈ Metric.closedBall (rn (χ k) : ℂ) δ → wn (χ k) = rzn (χ k)) → False :=
      fun χ rn rzn r₀ hw_lim hr_lim hne huniq_k => by
        have hdist : Tendsto (fun k => ‖wn (χ k) - (rn (χ k) : ℂ)‖) atTop (𝓝 0) := by
          have hsub :=
            (hw_lim.sub (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_lim)).norm
          rwa [sub_self, norm_zero] at hsub
        obtain ⟨k, hk⟩ := (hdist.eventually (gt_mem_nhds hδ0)).exists
        exact hne k (huniq_k k (by rw [Metric.mem_closedBall, dist_eq_norm]; exact le_of_lt hk))
    rcases hfreq with hfreq1 | hfreq2
    · obtain ⟨χ, x₀, w₀, u₀, hχ_P, hx₀_mem, hu₀_mem, hroot_u₀, hw₀_ne, hw₀_P,
        hw_lim, hu₁z_lim, hu₁_lim⟩ := strip_domi_subseq W (M_w := τ) ha hδ0 (by linarith)
        hsn_le hsn_lim (fun n => (hbad n).1) (fun n => (hbad n).2.1) hu_bds
        (fun n => (hbad n).2.2.1.2.2) (fun n => (hbad n).2.2.2.2.1)
        (fun n => (hbad n).2.2.2.2.2.1) (fun n => (hbad n).2.2.2.2.2.2.2.2.1)
        (fun n => (hbad n).2.2.2.2.2.2.2.2.2.1) huniq_u hfreq1
        (fun n hn => by
          have hm := (hbad n).2.2.2.2.1; rw [Metric.mem_closedBall, dist_eq_norm] at hm
          have htri := norm_sub_norm_le (u₁n n : ℂ) (u₁zn n)
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [(hu_bds n).1]),
            norm_sub_rev] at htri
          linarith [(hu_bds n).1, hn.2.2]) (fun _ hn => hn.1)
      have hu₀_pos : 0 < u₀ := lt_of_lt_of_le hu_a.1 hu₀_mem.1
      obtain ⟨v₀, hv₀, _⟩ := W.existsUnique_domLargeRoot
        (lt_of_lt_of_le ha hx₀_mem.1) (lt_of_le_of_lt hx₀_mem.2 hb)
      have hdom₀ := lemma_domin_aperiodic W haper (lt_of_lt_of_le ha hx₀_mem.1)
        (lt_of_le_of_lt hx₀_mem.2 hb) ⟨hu₀_pos, lt_of_le_of_lt hu₀_mem.2 hu_b.2.1, hroot_u₀⟩
        hv₀ hw₀_ne hw₀_P
      have hw₀_le : ‖w₀‖ ≤ τ := le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hw_lim)
        (Eventually.of_forall fun k => (hχ_P k).1)
      have hu₀_le : u₀ ≤ ‖w₀‖ := by
        have hle := le_of_tendsto_of_tendsto' (continuous_norm.continuousAt.tendsto.comp hu₁z_lim)
          (continuous_norm.continuousAt.tendsto.comp hw_lim) fun k => (hχ_P k).2.2
        rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu₀_pos)] at hle; exact hle
      have hw₀_eq : w₀ = (u₀ : ℂ) := by by_contra hne; linarith [hdom₀.1 hw₀_le hne]
      exact hcontra_ball χ u₁n u₁zn u₀ (hw₀_eq ▸ hw_lim) hu₁_lim (fun k => (hχ_P k).2.1)
        fun k hk_m => by
          obtain ⟨_, hloc_k⟩ := hlocal (zn (χ k)) (hbad (χ k)).1
            ((hbad (χ k)).2.1.trans (hsn_le (χ k)))
          obtain ⟨_, _, hu_spec, _⟩ := hloc_k (hbad (χ k)).2.2.1 (hbad (χ k)).2.2.2.1
          exact (hu_spec.2.2 _ hk_m (hbad (χ k)).2.2.2.2.2.2.2.2.2.1).trans
            (hu_spec.2.2 _ (hbad (χ k)).2.2.2.2.1 (hbad (χ k)).2.2.2.2.2.1).symm
    · obtain ⟨χ, x₀, w₀, v₀, hχ_P, hx₀_mem, hv₀_mem, hroot_v₀, hw₀_ne, hw₀_P,
        hw_lim, hv₁z_lim, hv₁_lim⟩ := strip_domi_subseq W (M_w := v_a + δ) ha hδ0 (by linarith)
        hsn_le hsn_lim (fun n => (hbad n).1) (fun n => (hbad n).2.1) hv_bds
        (fun n => (hbad n).2.2.2.1.2) (fun n => (hbad n).2.2.2.2.2.2.1)
        (fun n => (hbad n).2.2.2.2.2.2.2.1) (fun n => (hbad n).2.2.2.2.2.2.2.2.1)
        (fun n => (hbad n).2.2.2.2.2.2.2.2.2.1) huniq_v hfreq2
        (fun _ hn => le_trans (by linarith [hu_a.2.1]) hn.1)
        (fun n hn => by
          have hm := (hbad n).2.2.2.2.2.2.1; rw [Metric.mem_closedBall, dist_eq_norm] at hm
          have htri : ‖v₁zn n‖ ≤ ‖v₁zn n - (v₁n n : ℂ)‖ + ‖(v₁n n : ℂ)‖ := by
            simpa [add_comm] using norm_le_insert' (v₁zn n) (v₁n n : ℂ)
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [(hv_bds n).1])] at htri
          linarith [hn.2.2, (hv_bds n).2])
      have hv₀_gt : τ < v₀ := lt_of_lt_of_le hv_b.1 hv₀_mem.1
      obtain ⟨u₀, hu₀, _⟩ := W.existsUnique_domSmallRoot
        (lt_of_lt_of_le ha hx₀_mem.1) (lt_of_le_of_lt hx₀_mem.2 hb)
      have hdom₀ := lemma_domin_aperiodic W haper (lt_of_lt_of_le ha hx₀_mem.1)
        (lt_of_le_of_lt hx₀_mem.2 hb) hu₀ ⟨hv₀_gt, hroot_v₀⟩ hw₀_ne hw₀_P
      have hw₀_ge : τ ≤ ‖w₀‖ := le_of_tendsto_of_tendsto' tendsto_const_nhds
        (continuous_norm.continuousAt.tendsto.comp hw_lim) fun k => (hχ_P k).1
      have hv₀_ge : ‖w₀‖ ≤ v₀ := by
        have hle := le_of_tendsto_of_tendsto' (continuous_norm.continuousAt.tendsto.comp hw_lim)
          (continuous_norm.continuousAt.tendsto.comp hv₁z_lim) fun k => (hχ_P k).2.2
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hτ, hv₀_gt])] at hle; exact hle
      have hw₀_eq : w₀ = (v₀ : ℂ) := by by_contra hne; linarith [hdom₀.2 hw₀_ge hne]
      exact hcontra_ball χ v₁n v₁zn v₀ (hw₀_eq ▸ hw_lim) hv₁_lim (fun k => (hχ_P k).2.1)
        fun k hk_m => by
          obtain ⟨_, hloc_k⟩ := hlocal (zn (χ k)) (hbad (χ k)).1
            ((hbad (χ k)).2.1.trans (hsn_le (χ k)))
          obtain ⟨_, _, _, hv_spec, _⟩ := hloc_k (hbad (χ k)).2.2.1 (hbad (χ k)).2.2.2.1
          exact (hv_spec.2.2 _ hk_m (hbad (χ k)).2.2.2.2.2.2.2.2.2.1).trans
            (hv_spec.2.2 _ (hbad (χ k)).2.2.2.2.2.2.1 (hbad (χ k)).2.2.2.2.2.2.2.1).symm
  obtain ⟨s₀, hs₀0, hs₀1, hs₀_dom⟩ := hdom
  refine ⟨s₀, hs₀0, δ, hδ0, fun z hz_re hz_im => ?_⟩
  obtain ⟨hdisk, hloc⟩ := hlocal z hz_re (le_trans hz_im hs₀1)
  refine ⟨hdisk, fun {u₁ v₁} hu₁ hv₁ => ?_⟩
  obtain ⟨u₁z, v₁z, hu_spec, hv_spec, hu_ne, hv_ne, hu_P, hv_P, huv⟩ := hloc hu₁ hv₁
  exact ⟨u₁z, v₁z, hu_spec, hv_spec, hu_ne, hv_ne, hu_P, hv_P, huv,
    hs₀_dom z hz_re hz_im hu₁ hv₁ u₁z hu_spec.1 hu_spec.2.1 v₁z hv_spec.1 hv_spec.2.1⟩

/-- Any fixed-width horizontal strip `Im z = s > 0` exits the disk `‖z‖ < ρ` before
`Re z = ρ` (`rem:domi`). -/
theorem remark_domi_uniform_strip_exits_disk (W : DirectedWalk) {s : ℝ} (hs : 0 < s) :
    ∃ x ∈ Set.Ioo (0 : ℝ) W.domSingularity,
      W.domSingularity < ‖(x : ℂ) + (s : ℂ) * Complex.I‖ := by
  set ρ : ℝ := W.domSingularity; have hρ : 0 < ρ := W.domSingularity_pos
  set ε : ℝ := min (ρ / 2) (s ^ 2 / (4 * ρ))
  have hε1 : ε ≤ ρ / 2 := min_le_left _ _
  have hε2 : ε ≤ s ^ 2 / (4 * ρ) := min_le_right _ _
  set x : ℝ := ρ - ε
  have hε_pos : 0 < ε := lt_min (half_pos hρ) (div_pos (sq_pos_of_pos hs) (by positivity))
  refine ⟨x, ⟨by linarith, by linarith⟩, lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_⟩
  have hnorm_sq : ‖(x : ℂ) + (s : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + s ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [pow_two]
  have h2ρε : 2 * ρ * ε ≤ s ^ 2 / 2 :=
    (mul_le_mul_of_nonneg_left hε2 (by positivity)).trans_eq
      (by field_simp [ne_of_gt hρ]; ring)
  nlinarith [sq_pos_of_pos hs, sq_nonneg ε]

/-! ### Section 2: Example 3 (`ex:Hj`, `rhbridge.tex:1421-1443`) -/

private lemma exHj_shiftedPoly_eq :
    exampleNegCoeffWalk.shiftedPoly.map (algebraMap ℚ ℂ) =
      Polynomial.C (17 / 24 : ℂ) * Polynomial.X ^ 4 +
        Polynomial.C (1 / 6 : ℂ) * Polynomial.X + Polynomial.C (1 / 8 : ℂ) := by
  set Q : Polynomial ℂ := exampleNegCoeffWalk.shiftedPoly.map (algebraMap ℚ ℂ)
  set R : Polynomial ℂ := Polynomial.C (17 / 24 : ℂ) * Polynomial.X ^ 4 +
    Polynomial.C (1 / 6 : ℂ) * Polynomial.X + Polynomial.C (1 / 8 : ℂ)
  have hdegQ : Q.natDegree ≤ 4 := by
    dsimp [Q]; rw [DirectedWalk.shiftedPoly_def, exampleNegCoeffWalk_c, exampleNegCoeffWalk_d,
      Polynomial.map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ k) (by omega)
  have hdegR : R.natDegree ≤ 4 := by
    dsimp [R]; refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le
      (Polynomial.natDegree_C_mul_X_pow_le _ 4) (le_trans Polynomial.natDegree_mul_le (by simp)))
  have heval_real : ∀ r : ℝ, r ≠ 0 → Q.eval (r : ℂ) = R.eval (r : ℂ) := fun r hr => by
    dsimp [Q, R]
    rw [exampleNegCoeffWalk.shiftedPoly_eval_eq (Complex.ofReal_ne_zero.mpr hr),
      exampleNegCoeffWalk_c, exampleNegCoeffWalk.evalP_ofReal, exampleNegCoeffWalk_evalPReal]
    have h2 : r ^ (-2 : ℤ) = (r ^ 2)⁻¹ := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    have h3 : r ^ (-3 : ℤ) = (r ^ 3)⁻¹ := by
      rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, h2, h3]
    push_cast; field_simp [hr]
  set pts : Finset ℂ := (Finset.Icc 1 5).image ((↑) : ℕ → ℂ)
  have hpts_card : pts.card = 5 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective]; decide
  exact sub_eq_zero.mp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (Q - R) pts
    (fun x hx => by
      simp only [pts, Finset.mem_image, Finset.mem_Icc] at hx
      rcases hx with ⟨n, ⟨hn1, _⟩, rfl⟩
      rw [Polynomial.eval_sub, sub_eq_zero, ← Complex.ofReal_natCast]
      exact heval_real (n : ℝ) (Nat.cast_ne_zero.mpr (by omega)))
    (hpts_card ▸ lt_of_le_of_lt (Polynomial.natDegree_sub_le Q R) (by omega)))

private lemma exHj_evalP_eq {u : ℂ} (hu : u ≠ 0) :
    exampleNegCoeffWalk.evalP u = (17 * u ^ 4 + 4 * u + 3) / (24 * u ^ 3) := by
  have h1 := congrArg (Polynomial.eval u) exHj_shiftedPoly_eq
  rw [exampleNegCoeffWalk.shiftedPoly_eval_eq hu, exampleNegCoeffWalk_c] at h1
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at h1
  field_simp [hu]; linear_combination 24 * h1

/-- Closed-form derivative factorization for `exampleNegCoeffWalk`: for `u ≠ 0`,
`P'(u) = ((u - 1) (17 u^3 + 17 u^2 + 17 u + 9)) / (24 u^4)`. -/
theorem exampleNegCoeffWalk_derivP_eq_factor {u : ℂ} (hu : u ≠ 0) :
    exampleNegCoeffWalk.derivP u =
      ((u - 1) * (17 * u ^ 3 + 17 * u ^ 2 + 17 * u + 9)) / (24 * u ^ 4) := by
  let f : ℂ → ℂ := (fun w : ℂ => w ^ 3) * exampleNegCoeffWalk.evalP
  let g : ℂ → ℂ := fun w => (17 / 24 : ℂ) * w ^ 4 + (1 / 6 : ℂ) * w + (1 / 8 : ℂ)
  have hf_eq : f =ᶠ[nhds u] g := by
    filter_upwards [isOpen_ne.mem_nhds hu] with w hw
    have h1 := congrArg (Polynomial.eval w) exHj_shiftedPoly_eq
    rw [exampleNegCoeffWalk.shiftedPoly_eval_eq hw, exampleNegCoeffWalk_c] at h1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at h1
    exact h1
  have hf_deriv : HasDerivAt f
      (3 * u ^ 2 * exampleNegCoeffWalk.evalP u + u ^ 3 * exampleNegCoeffWalk.derivP u) u :=
    (hasDerivAt_pow 3 u).mul (exampleNegCoeffWalk.hasDerivAt_evalP hu)
  have hg_deriv : HasDerivAt g ((17 / 6 : ℂ) * u ^ 3 + (1 / 6 : ℂ)) u :=
    (((hasDerivAt_pow 4 u).const_mul (17 / 24 : ℂ)).add
      ((hasDerivAt_id u).const_mul (1 / 6 : ℂ))).add (hasDerivAt_const u (1 / 8 : ℂ))
      |>.congr_deriv (by ring)
  have hEq := hf_deriv.unique (hg_deriv.congr_of_eventuallyEq hf_eq)
  rw [exHj_evalP_eq hu] at hEq
  have hmul : 24 * u ^ 4 * exampleNegCoeffWalk.derivP u =
      (u - 1) * (17 * u ^ 3 + 17 * u ^ 2 + 17 * u + 9) := by
    have h24 := congrArg (24 * u * ·) hEq
    have hterm : 24 * u * (3 * u ^ 2 * ((17 * u ^ 4 + 4 * u + 3) / (24 * u ^ 3))) =
        3 * (17 * u ^ 4 + 4 * u + 3) := by field_simp [hu]
    linear_combination h24 - hterm
  rw [← hmul]; field_simp [hu]

/-- Verification at `u = 2` that the display in `rhbridge.tex:1426`
(`17/24 - 1/(3 u^2) - 3/(8 u^4)`) has an exponent typo (`u^2` in place of `u^3`) relative to
the true derivative `P'(2)`. -/
theorem exampleNegCoeffWalk_derivP_display_typo :
    (17 / 24 : ℂ) - 1 / (3 * (2 : ℂ) ^ 2) - 3 / (8 * (2 : ℂ) ^ 4) ≠
      exampleNegCoeffWalk.derivP 2 := by
  rw [exampleNegCoeffWalk_derivP_eq_factor (by norm_num)]; norm_num

/-- Cardano parameter `A = (17918 + 5202 √19)^(1/3) / 51` from Example 3 (`ex:Hj`). -/
noncomputable def exHjA : ℝ :=
  Real.rpow (17918 + 5202 * Real.sqrt 19) (1 / 3 : ℝ) / 51

/-- Cardano parameter `B = (17/3) / (17918 + 5202 √19)^(1/3)` from Example 3 (`ex:Hj`). -/
noncomputable def exHjB : ℝ :=
  (17 / 3 : ℝ) / Real.rpow (17918 + 5202 * Real.sqrt 19) (1 / 3 : ℝ)

/-- Dominant positive critical point `τ₀ = 1` of `exampleNegCoeffWalk` (`ex:Hj`). -/
def exHjTau0 : ℂ := 1

/-- Negative real critical point `τ₁ = -1/3 - 2(A/2 - B)` of `exampleNegCoeffWalk` (`ex:Hj`). -/
noncomputable def exHjTau1 : ℂ := ((-1 / 3 - 2 * (exHjA / 2 - exHjB) : ℝ) : ℂ)

/-- Lower complex critical point `τ₂ = -1/3 + A/2 - B - i (√3 / 2)(A + 2 B)` (`ex:Hj`). -/
noncomputable def exHjTau2 : ℂ :=
  ((-1 / 3 + exHjA / 2 - exHjB : ℝ) : ℂ) -
    Complex.I * ((Real.sqrt 3 / 2 * (exHjA + 2 * exHjB) : ℝ) : ℂ)

/-- Upper complex critical point `τ₃ = -1/3 + A/2 - B + i (√3 / 2)(A + 2 B)` (`ex:Hj`). -/
noncomputable def exHjTau3 : ℂ :=
  ((-1 / 3 + exHjA / 2 - exHjB : ℝ) : ℂ) +
    Complex.I * ((Real.sqrt 3 / 2 * (exHjA + 2 * exHjB) : ℝ) : ℂ)

lemma exHjA_def : exHjA = Real.rpow (17918 + 5202 * Real.sqrt 19) (1 / 3 : ℝ) / 51 := by
  unfold exHjA; rfl

lemma exHjB_def : exHjB = (17 / 3 : ℝ) / Real.rpow (17918 + 5202 * Real.sqrt 19) (1 / 3 : ℝ) := by
  unfold exHjB; rfl

lemma exHjTau0_def : exHjTau0 = 1 := by unfold exHjTau0; rfl

lemma exHjTau1_def : exHjTau1 = ((-1 / 3 - 2 * (exHjA / 2 - exHjB) : ℝ) : ℂ) := by
  unfold exHjTau1; rfl

lemma exHjTau2_def :
    exHjTau2 = ((-1 / 3 + exHjA / 2 - exHjB : ℝ) : ℂ) -
      Complex.I * ((Real.sqrt 3 / 2 * (exHjA + 2 * exHjB) : ℝ) : ℂ) := by
  unfold exHjTau2; rfl

lemma exHjTau3_def :
    exHjTau3 = ((-1 / 3 + exHjA / 2 - exHjB : ℝ) : ℂ) +
      Complex.I * ((Real.sqrt 3 / 2 * (exHjA + 2 * exHjB) : ℝ) : ℂ) := by
  unfold exHjTau3; rfl

private lemma exHj_cardano_identities :
    0 < exHjA ∧ 0 < exHjB ∧ exHjA * exHjB = 1 / 9 ∧
    exHjA ^ 3 - 8 * exHjB ^ 3 = 124 / 459 ∧
    (2 / 3 : ℝ) < exHjA ∧ exHjA < 35 / 51 ∧
    (17 / 105 : ℝ) < exHjB ∧ exHjB < 1 / 6 := by
  set D : ℝ := 17918 + 5202 * Real.sqrt 19
  have hsq19_gt : (43 / 10 : ℝ) < Real.sqrt 19 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq19_lt : Real.sqrt 19 < (44 / 10 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hD_pos : 0 < D := by positivity
  set s : ℝ := Real.rpow D (1 / 3 : ℝ)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hD_pos _
  have hs_cube : s ^ 3 = D := by
    change (D ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = D
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hD_pos)]; norm_num
  have hs_lb : 34 < s := by
    by_contra hle; push Not at hle
    have hD_lb : (34 : ℝ) ^ 3 < D := by dsimp [D]; linarith
    linarith [pow_le_pow_left₀ (le_of_lt hs_pos) hle 3]
  have hs_ub : s < 35 := by
    by_contra hge; push Not at hge
    have hD_ub : D < (35 : ℝ) ^ 3 := by dsimp [D]; linarith
    linarith [pow_le_pow_left₀ (by norm_num) hge 3]
  have hA_eq : exHjA = s / 51 := exHjA_def
  have hB_eq : exHjB = (17 / 3 : ℝ) / s := exHjB_def
  refine ⟨by rw [hA_eq]; positivity, by rw [hB_eq]; positivity,
    by rw [hA_eq, hB_eq]; field_simp [ne_of_gt hs_pos]; norm_num,
    by rw [hA_eq, hB_eq, div_pow, div_pow, hs_cube]; field_simp [ne_of_gt hD_pos]
       dsimp [D]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring,
    by rw [hA_eq]; linarith, by rw [hA_eq]; linarith,
    by rw [hB_eq, lt_div_iff₀ hs_pos]; linarith, by rw [hB_eq, div_lt_iff₀ hs_pos]; linarith⟩

private lemma exHj_tau1_eval_bounds {t : ℝ} (ht_lb : (-7 / 10 : ℝ) < t) (ht_ub : t < (-2 / 3 : ℝ)) :
    0 < |(17 / 24 : ℝ) * t + (1 / 6 : ℝ) * t ^ (-2 : ℤ) + (1 / 8 : ℝ) * t ^ (-3 : ℤ)| ∧
    |(17 / 24 : ℝ) * t + (1 / 6 : ℝ) * t ^ (-2 : ℤ) + (1 / 8 : ℝ) * t ^ (-3 : ℤ)| < 1 := by
  have ht2_lb : (4 / 9 : ℝ) < t ^ 2 := by nlinarith only [ht_ub]
  have ht2_ub : t ^ 2 < (49 / 100 : ℝ) := by nlinarith only [ht_lb, ht_ub]
  have ht3_lb : (-343 / 1000 : ℝ) < t ^ 3 := by nlinarith only [ht_lb, ht2_ub]
  have ht3_ub : t ^ 3 < (-8 / 27 : ℝ) := by nlinarith only [ht_ub, ht2_lb]
  have h2_eq : t ^ (-2 : ℤ) = 1 / t ^ 2 := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, inv_eq_one_div]
  have h3_eq : t ^ (-3 : ℤ) = -(1 / (-t ^ 3)) := by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, inv_eq_one_div]; ring
  have h2_ub : t ^ (-2 : ℤ) < 9 / 4 := by rw [h2_eq, div_lt_iff₀ (by positivity)]; linarith
  have h2_nn : 0 ≤ t ^ (-2 : ℤ) := by rw [h2_eq]; positivity
  have hmt_pos : 0 < -t ^ 3 := by linarith
  have h3_lb : (-27 / 8 : ℝ) < t ^ (-3 : ℤ) := by
    rw [h3_eq]; have : 1 / (-t ^ 3) < 27 / 8 := by rw [div_lt_iff₀ hmt_pos]; linarith
    linarith
  have h3_nonpos : t ^ (-3 : ℤ) ≤ 0 := by
    rw [h3_eq]; have : 0 ≤ 1 / (-t ^ 3) := div_nonneg zero_le_one (le_of_lt hmt_pos); linarith
  have hval_lt0 :
      (17 / 24 : ℝ) * t + (1 / 6 : ℝ) * t ^ (-2 : ℤ) + (1 / 8 : ℝ) * t ^ (-3 : ℤ) < 0 := by
    linarith
  rw [abs_of_neg hval_lt0]; exact ⟨by linarith, by linarith⟩

private lemma exHj_tau2_sq_ineq {a b : ℝ} (ha1 : (2 / 3 : ℝ) < a) (ha2 : a < 35 / 51)
    (hb1 : (17 / 105 : ℝ) < b) (hb2 : b < 1 / 6) :
    ((-1 / 3 + a / 2 - b) + 1) ^ 2 + (3 / 4 : ℝ) * (a + 2 * b) ^ 2 <
      4 * ((-1 / 3 + a / 2 - b) ^ 2 + (3 / 4 : ℝ) * (a + 2 * b) ^ 2) ^ 3 := by
  set x : ℝ := -1 / 3 + a / 2 - b; set r : ℝ := x ^ 2 + (3 / 4 : ℝ) * (a + 2 * b) ^ 2
  have hx1 : (5 / 6 : ℝ) < x + 1 := by dsimp [x]; linarith
  have hx2 : x + 1 < (43 / 50 : ℝ) := by dsimp [x]; linarith
  have hxp1_sq : (x + 1) ^ 2 < (74 / 100 : ℝ) := by nlinarith only [hx1, hx2]
  have hs1 : (99 / 100 : ℝ) < a + 2 * b := by linarith
  have hs2 : a + 2 * b < (102 / 100 : ℝ) := by linarith
  have hy_lb : (735 / 1000 : ℝ) < (3 / 4 : ℝ) * (a + 2 * b) ^ 2 := by nlinarith only [hs1]
  have hy_ub : (3 / 4 : ℝ) * (a + 2 * b) ^ 2 < (7803 / 10000 : ℝ) := by nlinarith only [hs1, hs2]
  have hr_lb : (735 / 1000 : ℝ) < r := by dsimp [r]; nlinarith only [hy_lb, sq_nonneg x]
  have hr_sq : (54 / 100 : ℝ) < r ^ 2 := by nlinarith only [hr_lb]
  have hcube : (158 / 100 : ℝ) < 4 * r ^ 3 := by nlinarith only [hr_lb, hr_sq]
  change (x + 1) ^ 2 + (3 / 4 : ℝ) * (a + 2 * b) ^ 2 < 4 * r ^ 3; linarith

/-- Verification of Example 3 (`ex:Hj`, `rhbridge.tex:1421-1443`):
`τ₀, τ₁, τ₂, τ₃` are pairwise distinct nonzero roots of `exampleNegCoeffWalk.derivP u = 0`,
and all secondary singularities `ζᵢ = 1 / P(τᵢ)` (`i = 1, 2, 3`) lie strictly outside the
dominant disk `|z| ≤ ρ = 1`. -/
theorem exampleNegCoeffWalk_exHj_critical_points :
    exHjTau0 ≠ 0 ∧ exHjTau1 ≠ 0 ∧ exHjTau2 ≠ 0 ∧ exHjTau3 ≠ 0 ∧
    exHjTau0 ≠ exHjTau1 ∧ exHjTau0 ≠ exHjTau2 ∧ exHjTau0 ≠ exHjTau3 ∧
    exHjTau1 ≠ exHjTau2 ∧ exHjTau1 ≠ exHjTau3 ∧ exHjTau2 ≠ exHjTau3 ∧
    exampleNegCoeffWalk.derivP exHjTau0 = 0 ∧
    exampleNegCoeffWalk.derivP exHjTau1 = 0 ∧
    exampleNegCoeffWalk.derivP exHjTau2 = 0 ∧
    exampleNegCoeffWalk.derivP exHjTau3 = 0 ∧
    1 < ‖(exampleNegCoeffWalk.evalP exHjTau1)⁻¹‖ ∧
    1 < ‖(exampleNegCoeffWalk.evalP exHjTau2)⁻¹‖ ∧
    1 < ‖(exampleNegCoeffWalk.evalP exHjTau3)⁻¹‖ := by
  obtain ⟨_, _, hAB, hAB3, hA_lb, hA_ub, hB_lb, hB_ub⟩ := exHj_cardano_identities
  have him_pos : 0 < Real.sqrt 3 / 2 * (exHjA + 2 * exHjB) := by
    have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num); positivity
  have htau0_ne : exHjTau0 ≠ 0 := by rw [exHjTau0_def]; norm_num
  have htau1_ne : exHjTau1 ≠ 0 := by rw [exHjTau1_def, Complex.ofReal_ne_zero]; linarith
  have h01 : exHjTau0 ≠ exHjTau1 := fun h => by
    have hre := congrArg Complex.re h; simp [exHjTau0_def, exHjTau1_def] at hre; linarith
  have him_ne : ∀ {z w : ℂ}, z.im ≠ w.im → z ≠ w := fun hne h => hne (congrArg Complex.im h)
  have htau2_ne : exHjTau2 ≠ 0 := him_ne (by simp [exHjTau2_def]; linarith)
  have htau3_ne : exHjTau3 ≠ 0 := him_ne (by simp [exHjTau3_def]; linarith)
  have h02 : exHjTau0 ≠ exHjTau2 := him_ne (by simp [exHjTau0_def, exHjTau2_def]; linarith)
  have h03 : exHjTau0 ≠ exHjTau3 := him_ne (by simp [exHjTau0_def, exHjTau3_def]; linarith)
  have h12 : exHjTau1 ≠ exHjTau2 := him_ne (by simp [exHjTau1_def, exHjTau2_def]; linarith)
  have h13 : exHjTau1 ≠ exHjTau3 := him_ne (by simp [exHjTau1_def, exHjTau3_def]; linarith)
  have h23 : exHjTau2 ≠ exHjTau3 := him_ne (by simp [exHjTau2_def, exHjTau3_def]; linarith)
  have hAB_c : (exHjA : ℂ) * (exHjB : ℂ) = 1 / 9 := by
    have h := congrArg ((↑) : ℝ → ℂ) hAB; push_cast at h; exact h
  have hAB3_c : (exHjA : ℂ) ^ 3 - 8 * (exHjB : ℂ) ^ 3 = 124 / 459 := by
    have h := congrArg ((↑) : ℝ → ℂ) hAB3; push_cast at h; exact h
  have hIsq3 : (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 = -3 := by
    have h := congrArg ((↑) : ℝ → ℂ) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
    push_cast at h; rw [mul_pow, Complex.I_sq, h]; norm_num
  have hcard : ∀ (ω₁ ω₂ u v : ℂ), ω₁ ^ 3 = 1 → ω₂ ^ 3 = 1 → ω₁ * ω₂ = 1 →
      u ^ 3 + v ^ 3 = -(124 / 459 : ℂ) → 3 * u * v = -(2 / 3 : ℂ) →
      17 * (-1 / 3 + (ω₁ * u + ω₂ * v)) ^ 3 + 17 * (-1 / 3 + (ω₁ * u + ω₂ * v)) ^ 2 +
        17 * (-1 / 3 + (ω₁ * u + ω₂ * v)) + 9 = 0 := by
    intro ω₁ ω₂ u v h1 h2 h12 hsum hprod; set y := ω₁ * u + ω₂ * v
    have hy3 : y ^ 3 = u ^ 3 + v ^ 3 + 3 * u * v * y := by
      dsimp [y]; linear_combination u ^ 3 * h1 + v ^ 3 * h2 + 3 * u * v * (ω₁ * u + ω₂ * v) * h12
    linear_combination 17 * hy3 + 17 * hsum + 17 * y * hprod
  have hsum_uv : (-(exHjA : ℂ)) ^ 3 + (2 * (exHjB : ℂ)) ^ 3 = -(124 / 459 : ℂ) := by
    linear_combination -hAB3_c
  have hprod_uv : 3 * (-(exHjA : ℂ)) * (2 * (exHjB : ℂ)) = -(2 / 3 : ℂ) := by
    linear_combination -6 * hAB_c
  set ω₁ : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2
  set ω₂ : ℂ := (-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2
  have hω₁ : ω₁ ^ 3 = 1 := by
    dsimp [ω₁]; linear_combination ((Complex.I * (Real.sqrt 3 : ℂ) - 3) / 8) * hIsq3
  have hω₂ : ω₂ ^ 3 = 1 := by
    dsimp [ω₂]; linear_combination ((-Complex.I * (Real.sqrt 3 : ℂ) - 3) / 8) * hIsq3
  have hω₁₂ : ω₁ * ω₂ = 1 := by dsimp [ω₁, ω₂]; linear_combination -(1 / 4 : ℂ) * hIsq3
  have hcub1 : 17 * exHjTau1 ^ 3 + 17 * exHjTau1 ^ 2 + 17 * exHjTau1 + 9 = 0 := by
    rw [show exHjTau1 = -1 / 3 + (1 * (-(exHjA : ℂ)) + 1 * (2 * (exHjB : ℂ))) by
      rw [exHjTau1_def]; push_cast; ring]
    exact hcard 1 1 _ _ (one_pow 3) (one_pow 3) (mul_one 1) hsum_uv hprod_uv
  have hcub2 : 17 * exHjTau2 ^ 3 + 17 * exHjTau2 ^ 2 + 17 * exHjTau2 + 9 = 0 := by
    rw [show exHjTau2 = -1 / 3 + (ω₁ * (-(exHjA : ℂ)) + ω₂ * (2 * (exHjB : ℂ))) by
      rw [exHjTau2_def]; dsimp [ω₁, ω₂]; push_cast; ring]
    exact hcard ω₁ ω₂ _ _ hω₁ hω₂ hω₁₂ hsum_uv hprod_uv
  have hcub3 : 17 * exHjTau3 ^ 3 + 17 * exHjTau3 ^ 2 + 17 * exHjTau3 + 9 = 0 := by
    rw [show exHjTau3 = -1 / 3 + (ω₂ * (-(exHjA : ℂ)) + ω₁ * (2 * (exHjB : ℂ))) by
      rw [exHjTau3_def]; dsimp [ω₁, ω₂]; push_cast; ring]
    exact hcard ω₂ ω₁ _ _ hω₂ hω₁ (mul_comm ω₁ ω₂ ▸ hω₁₂) hsum_uv hprod_uv
  have hd_cub : ∀ {u : ℂ}, u ≠ 0 → 17 * u ^ 3 + 17 * u ^ 2 + 17 * u + 9 = 0 →
      exampleNegCoeffWalk.derivP u = 0 := fun hu hc => by
    rw [exampleNegCoeffWalk_derivP_eq_factor hu, hc]; simp
  have hd0 : exampleNegCoeffWalk.derivP exHjTau0 = 0 := by
    rw [exampleNegCoeffWalk_derivP_eq_factor htau0_ne, exHjTau0_def]; norm_num
  have hP1_bds : 0 < ‖exampleNegCoeffWalk.evalP exHjTau1‖ ∧
      ‖exampleNegCoeffWalk.evalP exHjTau1‖ < 1 := by
    set t₁ : ℝ := -1 / 3 - 2 * (exHjA / 2 - exHjB)
    rw [show exHjTau1 = (t₁ : ℂ) from exHjTau1_def, exampleNegCoeffWalk.evalP_ofReal,
      Complex.norm_real, Real.norm_eq_abs, exampleNegCoeffWalk_evalPReal]
    exact exHj_tau1_eval_bounds (by dsimp [t₁]; linarith) (by dsimp [t₁]; linarith)
  have hP2_norm_lt : ∀ u : ℂ, u ≠ 0 → u + 1 ≠ 0 →
      17 * u ^ 3 + 17 * u ^ 2 + 17 * u + 9 = 0 → ‖u + 1‖ ^ 2 < 4 * (‖u‖ ^ 2) ^ 3 →
      0 < ‖exampleNegCoeffWalk.evalP u‖ ∧ ‖exampleNegCoeffWalk.evalP u‖ < 1 := by
    intro u hu hu1 hcub hsq
    have hnum : 17 * u ^ 4 + 4 * u + 3 = 12 * (u + 1) := by linear_combination (u - 1) * hcub
    have hPu : exampleNegCoeffWalk.evalP u = (u + 1) / (2 * u ^ 3) := by
      rw [exHj_evalP_eq hu, hnum]; field_simp [hu]; ring
    have hden_pos : 0 < 2 * ‖u‖ ^ 3 := mul_pos two_pos (pow_pos (norm_pos_iff.mpr hu) 3)
    refine ⟨norm_pos_iff.mpr (by
      rw [hPu]; exact div_ne_zero hu1 (mul_ne_zero two_ne_zero (pow_ne_zero 3 hu))), ?_⟩
    rw [hPu, norm_div, norm_mul, norm_pow, Complex.norm_ofNat, div_lt_one hden_pos]
    exact lt_of_pow_lt_pow_left₀ 2 (le_of_lt hden_pos)
      (hsq.trans_eq (by ring : 4 * (‖u‖ ^ 2) ^ 3 = (2 * ‖u‖ ^ 3) ^ 2))
  have hsq2 : ‖exHjTau2 + 1‖ ^ 2 < 4 * (‖exHjTau2‖ ^ 2) ^ 3 := by
    set x₂ : ℝ := -1 / 3 + exHjA / 2 - exHjB
    set y₂ : ℝ := Real.sqrt 3 / 2 * (exHjA + 2 * exHjB)
    have hnorm2 : ‖exHjTau2‖ ^ 2 = x₂ ^ 2 + y₂ ^ 2 := by
      rw [exHjTau2_def, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, x₂, y₂]; ring
    have hnorm2_p1 : ‖exHjTau2 + 1‖ ^ 2 = (x₂ + 1) ^ 2 + y₂ ^ 2 := by
      rw [exHjTau2_def, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, x₂, y₂]; ring
    have hy₂_sq : y₂ ^ 2 = (3 / 4 : ℝ) * (exHjA + 2 * exHjB) ^ 2 := by
      dsimp [y₂]; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [hnorm2_p1, hnorm2, hy₂_sq]; exact exHj_tau2_sq_ineq hA_lb hA_ub hB_lb hB_ub
  have htau2_p1_ne : exHjTau2 + 1 ≠ 0 := him_ne (by simp [exHjTau2_def]; linarith)
  have htau3_p1_ne : exHjTau3 + 1 ≠ 0 := him_ne (by simp [exHjTau3_def]; linarith)
  have hP2_bds := hP2_norm_lt exHjTau2 htau2_ne htau2_p1_ne hcub2 hsq2
  have hP3_bds : 0 < ‖exampleNegCoeffWalk.evalP exHjTau3‖ ∧
      ‖exampleNegCoeffWalk.evalP exHjTau3‖ < 1 := by
    refine hP2_norm_lt exHjTau3 htau3_ne htau3_p1_ne hcub3 ?_
    have hconj : exHjTau3 = starRingEnd ℂ exHjTau2 := by
      rw [exHjTau3_def, exHjTau2_def, map_sub, map_mul, Complex.conj_I,
        Complex.conj_ofReal, Complex.conj_ofReal]; ring
    rw [show ‖exHjTau3‖ = ‖exHjTau2‖ by rw [hconj, Complex.norm_conj],
      show ‖exHjTau3 + 1‖ = ‖exHjTau2 + 1‖ by
        rw [show exHjTau3 + 1 = starRingEnd ℂ (exHjTau2 + 1) by rw [hconj, map_add, map_one],
          Complex.norm_conj]]
    exact hsq2
  have hinv_gt : ∀ {u : ℂ}, 0 < ‖exampleNegCoeffWalk.evalP u‖ →
      ‖exampleNegCoeffWalk.evalP u‖ < 1 → 1 < ‖(exampleNegCoeffWalk.evalP u)⁻¹‖ := fun h0 h1 => by
    rw [norm_inv]; exact (one_lt_inv₀ h0).mpr h1
  refine ⟨htau0_ne, htau1_ne, htau2_ne, htau3_ne, h01, h02, h03, h12, h13, h23,
    hd0, hd_cub htau1_ne hcub1, hd_cub htau2_ne hcub2, hd_cub htau3_ne hcub3,
    hinv_gt hP1_bds.1 hP1_bds.2, hinv_gt hP2_bds.1 hP2_bds.2, hinv_gt hP3_bds.1 hP3_bds.2⟩

end

end Papers.arxiv_2506_02982
