/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Hadjisavvas, Felipe Lara,
   "Characterizations of Strongly Quasiconvex Functions", arXiv:2509.21580,
   https://arxiv.org/abs/2509.21580. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.StrongQuasiconvex
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonsmooth Directional Dini First-Order Characterizations and Hilbert-Ball Benchmark

This module formalizes the nonsmooth directional Dini derivative characterization of the quadratic
segment decrease inequality on open convex subsets of arbitrary real normed spaces from
Nicolas Hadjisavvas and Felipe Lara, *Characterizations of Strongly Quasiconvex Functions*
(`arXiv:2509.21580v1`), together with an infinite-dimensional smooth non-convex benchmark on the
unit ball of the real sequence Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`.

## Main declarations

* `saks_dini_recovery`: 1-to-1 recall of Saks' one-dimensional Dini recovery theorem
  (`Real.intervalIntegral_le_sub_of_continuousOn_of_le_upperRightDini`).
* `le_sub_of_segment_le_upperDiniDeriv`: directional-segment Saks recovery inequality bounding
  `h y - h (x + t • (y - x))` from below by `∫ s in t..1, ψ s` when `C` is open, `h` is continuous
  on closed segments in `C`, and `((s * ψ s : ℝ) : EReal) ≤ upperDiniDeriv h x_s (x_s - x)` along
  `x_s = x + s • (y - x)` for `s ∈ Set.Icc t 1`.
* `le_lowerDiniDeriv_of_le_sub_on_segment`: continuity-free forward implication from the quadratic
  segment inequality on an open set `C` to the lower directional Dini derivative bound
  `((γ / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ lowerDiniDeriv h y (y - x)` whenever `h x ≤ h y`.
* `strictQuasiconvexOn_of_le_lowerDiniDeriv`: deduction of `StrictQuasiconvexOn ℝ C h` on any
  convex set `C` from segment continuity and the lower directional Dini derivative condition with
  `0 < γ`.
* `le_sub_on_segment_of_le_lowerDiniDeriv`, `le_sub_on_segment_iff_le_lowerDiniDeriv`: converse and
  full equivalence between the quadratic segment decrease implication and the lower directional
  Dini derivative condition on open convex subsets of real normed spaces.
* `not_module_finite_lp_two`, `isOpen_and_convex_ball_lp_two`, `l2BoundedRationalPotential`,
  `l2BoundedRationalPotential_def`, `l2BoundedRationalPotential_zero`,
  `l2BoundedRationalPotential_neg`, `l2BoundedRationalPotential_nonneg`,
  `l2BoundedRationalPotential_lt_one`, `l2BoundedRationalPotential_single`,
  `l2BoundedRationalPotential_le_iff_norm_le`, `hasFDerivAt_l2BoundedRationalPotential`,
  `differentiableAt_l2BoundedRationalPotential`,
  `differentiableOn_l2BoundedRationalPotential_ball`,
  `gateauxDifferentiableOn_l2BoundedRationalPotential_ball`,
  `gateauxDeriv_l2BoundedRationalPotential`, `lowerDiniDeriv_l2BoundedRationalPotential`,
  `not_convexOn_l2BoundedRationalPotential_ball`,
  `mul_norm_sq_le_gateauxDeriv_l2BoundedRationalPotential`,
  `gateauxDeriv_condition_l2BoundedRationalPotential_ball`,
  `mul_norm_sq_le_lowerDiniDeriv_l2BoundedRationalPotential`,
  `strictQuasiconvexOn_l2BoundedRationalPotential_ball`,
  `le_sub_on_segment_l2BoundedRationalPotential_ball`,
  `mem_ball_and_isMinOn_l2BoundedRationalPotential_zero`: infinite-dimensional smooth non-convex
  intended-domain witness `x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2)` on
  `Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1`.

## Source correspondence

* `Had-Lara-2025.tex` (`arXiv:2509.21580v1`):
  - Section 2, Theorem 3 (`\label{Saks}`, Saks' Dini recovery theorem, via
    `Real.intervalIntegral_le_sub_of_continuousOn_of_le_upperRightDini` in
    `PaperLib.Analysis.Convex.StrongQuasiconvex`) and directional-segment corollary:
    `saks_dini_recovery`, `le_sub_of_segment_le_upperDiniDeriv`.
  - Section 3, `\label{theo:2}` part `(a)` (`\eqref{no-integral}` ↔
    `\eqref{r:Dini-neces}`) and Remark 7 (continuity-free forward implication):
    `le_lowerDiniDeriv_of_le_sub_on_segment`, `strictQuasiconvexOn_of_le_lowerDiniDeriv`,
    `le_sub_on_segment_of_le_lowerDiniDeriv`, `le_sub_on_segment_iff_le_lowerDiniDeriv`.
  - Infinite-dimensional Hilbert-ball witness for `\label{theo:2}`, `\label{Gateaux}`
    (`\eqref{basic'}`), and `\label{strong_min}`:
    `l2BoundedRationalPotential`, `not_module_finite_lp_two`,
    `hasFDerivAt_l2BoundedRationalPotential`,
    `gateauxDifferentiableOn_l2BoundedRationalPotential_ball`,
    `not_convexOn_l2BoundedRationalPotential_ball`,
    `gateauxDeriv_condition_l2BoundedRationalPotential_ball`,
    `mem_ball_and_isMinOn_l2BoundedRationalPotential_zero`.
-/

public section

namespace Papers.arxiv_2509_21580

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal RealInnerProductSpace

/-! ### 1. Directional-Segment Saks Recovery on Open Domains -/

section NormedFirstOrder

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma ereal_coe_le_of_mul_le_of_pos {s a : ℝ} {u : EReal} (hs : 0 < s)
    (h : ((s * a : ℝ) : EReal) ≤ (s : EReal) * u) :
    (a : EReal) ≤ u := by
  induction u using EReal.rec with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos hs, le_bot_iff] at h
    exact absurd h (EReal.coe_ne_bot _)
  | top => exact le_top
  | coe r =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.mpr (le_of_mul_le_mul_left h hs)

/-- **Saks' Dini recovery theorem** (Section 2, Theorem 3): if `F` and `g` are
continuous on `I ⊆ ℝ` and `(g s : EReal) ≤ Real.upperRightDini F s` for every `s ∈ I`, then
`∫ s in a..b, g s ≤ F b - F a` for every `[a, b] ⊆ I`. -/
theorem saks_dini_recovery {F g : ℝ → ℝ} {I : Set ℝ}
    (hF : ContinuousOn F I) (hg : ContinuousOn g I)
    (hd : ∀ s ∈ I, (g s : EReal) ≤ Real.upperRightDini F s)
    {a b : ℝ} (hab : a ≤ b) (habI : Set.Icc a b ⊆ I) :
    ∫ s in a..b, g s ≤ F b - F a :=
  Real.intervalIntegral_le_sub_of_continuousOn_of_le_upperRightDini hF hg hd hab habI

/-- **Directional-segment Saks integration inequality**: if `C` is an open subset of a real normed
space `X`, `h : X → ℝ` is continuous along every closed segment with endpoints in `C`, `x, y ∈ C`,
`0 < t`, `t ≤ 1`, `ψ : ℝ → ℝ` is continuous on `Set.Icc t 1`, and for every `s ∈ Set.Icc t 1` the
point `x_s = x + s • (y - x)` satisfies
`((s * ψ s : ℝ) : EReal) ≤ upperDiniDeriv h x_s (x_s - x)`, then
`∫ s in t..1, ψ s ≤ h y - h (x + t • (y - x))`. -/
theorem le_sub_of_segment_le_upperDiniDeriv {C : Set X} {h : X → ℝ} {ψ : ℝ → ℝ}
    (hC_open : IsOpen C)
    (hcont : ∀ ⦃u⦄, u ∈ C → ∀ ⦃v⦄, v ∈ C → ContinuousOn h (segment ℝ u v))
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hψ : ContinuousOn ψ (Set.Icc t 1))
    (hdini : ∀ s ∈ Set.Icc t 1,
      ((s * ψ s : ℝ) : EReal) ≤ upperDiniDeriv h (x + s • (y - x)) ((x + s • (y - x)) - x)) :
    ∫ s in t..1, ψ s ≤ h y - h (x + t • (y - x)) := by
  let φ : ℝ → X := fun s ↦ x + s • (y - x)
  have hφ_cont : Continuous φ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hU : IsOpen (φ ⁻¹' C) := hC_open.preimage hφ_cont
  have h0U : (0 : ℝ) ∈ φ ⁻¹' C := by simpa [φ] using hx
  have h1U : (1 : ℝ) ∈ φ ⁻¹' C := by simpa [φ] using hy
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.isOpen_iff.mp hU 0 h0U
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hU 1 h1U
  let δ : ℝ := min ε₀ ε₁ / 2
  have hδ : 0 < δ := half_pos (lt_min hε₀ hε₁)
  have hx_lo : φ (-δ) ∈ C := by
    apply hball₀
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ]
    exact (half_lt_self (lt_min hε₀ hε₁)).trans_le (min_le_left _ _)
  have hx_hi : φ (1 + δ) ∈ C := by
    apply hball₁
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
    exact (half_lt_self (lt_min hε₀ hε₁)).trans_le (min_le_right _ _)
  have hseg_ext : ContinuousOn (fun r : ℝ ↦ h (φ (-δ) + r • (φ (1 + δ) - φ (-δ))))
      (Set.Icc 0 1) :=
    continuousOn_segment_iff_Icc.mp (hcont hx_lo hx_hi)
  let ρ : ℝ → ℝ := fun s ↦ (s + δ) / (1 + 2 * δ)
  have hden_pos : 0 < 1 + 2 * δ := by linarith
  have hρ_cont : Continuous ρ := (continuous_id.add continuous_const).div_const _
  have hρ_maps : MapsTo ρ (Set.Icc (-δ) (1 + δ)) (Set.Icc 0 1) := by
    intro s hs
    exact ⟨div_nonneg (by linarith [hs.1]) hden_pos.le,
      (div_le_one hden_pos).mpr (by linarith [hs.2])⟩
  have hF_ext : ContinuousOn (fun s : ℝ ↦ h (φ s)) (Set.Icc (-δ) (1 + δ)) := by
    refine (hseg_ext.comp hρ_cont.continuousOn hρ_maps).congr fun s _ ↦ ?_
    dsimp only [Function.comp_apply, φ, ρ]
    congr 1
    have hdiff : (x + (1 + δ) • (y - x)) - (x + (-δ) • (y - x)) = (1 + 2 * δ) • (y - x) := by
      module
    rw [hdiff, smul_smul, div_mul_cancel₀ _ hden_pos.ne']
    module
  have hsub_Icc : Set.Icc t 1 ⊆ Set.Icc (-δ) (1 + δ) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hF_cont : ContinuousOn (fun s : ℝ ↦ h (φ s)) (Set.Icc t 1) := hF_ext.mono hsub_Icc
  have hd_right : ∀ s ∈ Set.Icc t 1,
      (ψ s : EReal) ≤ Real.upperRightDini (fun r : ℝ ↦ h (φ r)) s := by
    intro s hs
    have hs_pos : 0 < s := ht0.trans_le hs.1
    have hstep := hdini s hs
    have hdir : (x + s • (y - x)) - x = s • (y - x) := add_sub_cancel_left x _
    rw [hdir, upperDiniDeriv_smul_right_of_pos h (x + s • (y - x)) (y - x) hs_pos,
      upperDiniDeriv_line_eq h x (y - x) s] at hstep
    exact ereal_coe_le_of_mul_le_of_pos hs_pos hstep
  have hint := Real.intervalIntegral_le_sub_of_continuousOn_of_le_upperRightDini
    hF_cont hψ hd_right ht1 Subset.rfl
  have hφ1 : φ 1 = y := by simp [φ]
  simpa [φ, hφ1] using hint

/-! ### 2. Continuity-Free Forward Implication to Lower Directional Dini Bounds -/

/-- Forward implication from the quadratic segment decrease property on an open set `C` to the
lower directional Dini derivative bound, requiring zero continuity hypotheses on `h`: if `C` is
open and `h x ≤ h (x + t • (y - x))` implies
`h (x + t • (y - x)) ≤ h y - γ / 4 * (1 - t ^ 2) * ‖y - x‖ ^ 2` for all `x, y ∈ C` and
`t ∈ Set.Ioc 0 1`, then `((γ / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ lowerDiniDeriv h y (y - x)` for all
`x, y ∈ C` satisfying `h x ≤ h y`. -/
theorem le_lowerDiniDeriv_of_le_sub_on_segment {C : Set X} {γ : ℝ} {h : X → ℝ}
    (hC_open : IsOpen C)
    (himp : ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t ≤ 1 →
      h x ≤ h (x + t • (y - x)) →
        h (x + t • (y - x)) ≤ h y - γ / 4 * (1 - t ^ 2) * ‖y - x‖ ^ 2)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) (hxy : h x ≤ h y) :
    ((γ / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ lowerDiniDeriv h y (y - x) := by
  let φ : ℝ → X := fun t ↦ y + t • (y - x)
  have hφ_cont : Continuous φ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmem_nhds : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ t ∈ C :=
    nhdsWithin_le_nhds ((hC_open.preimage hφ_cont).mem_nhds (by simpa [φ] using hy))
  refine le_lowerDiniDeriv_of_forall_pos_eventually fun ε hε ↦ ?_
  let q : ℝ → ℝ := fun t ↦ γ / 4 * (t + 2) * ‖y - x‖ ^ 2
  have hq_cont : Continuous q := by fun_prop
  have hq0 : q 0 = γ / 2 * ‖y - x‖ ^ 2 := by dsimp [q]; ring
  have hq_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ / 2 * ‖y - x‖ ^ 2 - ε < q t :=
    nhdsWithin_le_nhds (hq_cont.tendsto 0 (Ioi_mem_nhds (by rw [hq0]; linarith)))
  filter_upwards [self_mem_nhdsWithin, hmem_nhds, hq_ev] with t (ht : (0 : ℝ) < t) hyt hqt
  have h1t : 0 < 1 + t := by linarith
  let r : ℝ := 1 / (1 + t)
  have hr0 : 0 < r := div_pos zero_lt_one h1t
  have hr1 : r ≤ 1 := (div_le_one h1t).mpr (by linarith)
  have hyt_sub : φ t - x = (1 + t) • (y - x) := by dsimp [φ]; module
  have hx_comb : x + r • (φ t - x) = y := by
    rw [hyt_sub, smul_smul, div_mul_cancel₀ 1 h1t.ne', one_smul, add_sub_cancel]
  have hstep := himp hx hyt hr0 hr1 (by rwa [hx_comb])
  rw [hx_comb] at hstep
  have hnorm_sq : ‖φ t - x‖ ^ 2 = (1 + t) ^ 2 * ‖y - x‖ ^ 2 := by
    rw [hyt_sub, norm_smul, Real.norm_of_nonneg h1t.le, mul_pow]
  have halg : γ / 4 * (1 - r ^ 2) * ‖φ t - x‖ ^ 2 = t * q t := by
    rw [hnorm_sq]
    dsimp [r, q]
    field_simp [h1t.ne']
    ring
  rw [halg] at hstep
  have hdiv : q t ≤ (h (y + t • (y - x)) - h y) / t :=
    (le_div_iff₀ ht).mpr (by dsimp [φ] at hstep; linarith)
  exact hqt.le.trans hdiv

/-! ### 3. Strict Quasiconvexity from Lower Directional Dini Bounds -/

/-- If `C` is a convex subset of a real normed space `X`, `0 < γ`, `h : X → ℝ` is continuous along
every closed segment in `C`, and `((γ / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ lowerDiniDeriv h y (y - x)`
whenever `x, y ∈ C` satisfy `h x ≤ h y`, then `h` is strictly quasiconvex on `C`. -/
theorem strictQuasiconvexOn_of_le_lowerDiniDeriv {C : Set X} {γ : ℝ} {h : X → ℝ}
    (hC_conv : Convex ℝ C) (hγ : 0 < γ)
    (hcont : ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ContinuousOn h (segment ℝ x y))
    (hdini : ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → h x ≤ h y →
      ((γ / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ lowerDiniDeriv h y (y - x)) :
    StrictQuasiconvexOn ℝ C h := by
  rw [strictQuasiconvexOn_iff]
  refine ⟨hC_conv, fun a ha b hb hab u v hu hv huv ↦ ?_⟩
  by_contra! hge
  have hv1 : v < 1 := by linarith
  have hu_eq : u = 1 - v := by linarith
  have hcomb : u • a + v • b = a + v • (b - a) := by rw [hu_eq]; module
  let ψ : ℝ → ℝ := fun s ↦ h (a + s • (b - a))
  have hψ0 : ψ 0 = h a := by simp [ψ]
  have hψ1 : ψ 1 = h b := by simp [ψ]
  have hψv : max (ψ 0) (ψ 1) ≤ ψ v := by
    rw [hψ0, hψ1]
    dsimp [ψ]
    rwa [← hcomb]
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) :=
    continuousOn_segment_iff_Icc.mp (hcont ha hb)
  obtain ⟨s_max, hs_max_mem, hs_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hψ_cont
  have hex_int : ∃ s_c ∈ Set.Ioo (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, ψ s ≤ ψ s_c := by
    rcases le_or_gt (ψ s_max) (ψ v) with hle | hgt
    · exact ⟨v, ⟨hv, hv1⟩, fun s hs ↦ (isMaxOn_iff.mp hs_max s hs).trans hle⟩
    · have hmax_lt : max (ψ 0) (ψ 1) < ψ s_max := hψv.trans_lt hgt
      have hs0_ne : s_max ≠ 0 := by
        intro heq
        subst heq
        exact lt_irrefl _ ((le_max_left (ψ 0) (ψ 1)).trans_lt hmax_lt)
      have hs1_ne : s_max ≠ 1 := by
        intro heq
        subst heq
        exact lt_irrefl _ ((le_max_right (ψ 0) (ψ 1)).trans_lt hmax_lt)
      exact ⟨s_max, ⟨lt_of_le_of_ne hs_max_mem.1 hs0_ne.symm,
        lt_of_le_of_ne hs_max_mem.2 hs1_ne⟩, isMaxOn_iff.mp hs_max⟩
  obtain ⟨s_c, hs_c, hs_c_max⟩ := hex_int
  let c : X := a + s_c • (b - a)
  have hc : c ∈ C := hC_conv.segment_subset ha hb (by
    rw [segment_eq_image']
    exact Set.mem_image_of_mem _ (Set.Ioo_subset_Icc_self hs_c))
  have hac_le : h a ≤ h c := by
    rw [← hψ0]
    exact hs_c_max 0 ⟨le_rfl, zero_le_one⟩
  have hlower := hdini ha hc hac_le
  have hca_eq : c - a = s_c • (b - a) := add_sub_cancel_left a _
  have hca_norm_pos : 0 < ‖c - a‖ := by
    rw [hca_eq, norm_smul, Real.norm_of_nonneg hs_c.1.le]
    exact mul_pos hs_c.1 (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm))
  have hquad_pos : 0 < γ / 2 * ‖c - a‖ ^ 2 := by positivity
  let r_max : ℝ := (1 - s_c) / s_c
  have hr_pos : 0 < r_max := div_pos (sub_pos.mpr hs_c.2) hs_c.1
  have hev_nonpos : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (((h (c + t • (c - a)) - h c) / t : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) := by
    filter_upwards [Ioc_mem_nhdsGT hr_pos] with t ht
    have hpt : c + t • (c - a) = a + (s_c * (1 + t)) • (b - a) := by
      dsimp [c]; module
    have ht_pos : 0 < t := ht.1
    have hmul_le : t * s_c ≤ 1 - s_c := (le_div_iff₀ hs_c.1).mp ht.2
    have hmem_Icc : s_c * (1 + t) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hs_c.1.le (by linarith), by linarith⟩
    have hval_le : h (c + t • (c - a)) ≤ h c := by
      rw [hpt]
      exact hs_c_max (s_c * (1 + t)) hmem_Icc
    exact EReal.coe_le_coe_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hval_le) ht.1.le)
  have hupper : lowerDiniDeriv h c (c - a) ≤ ((0 : ℝ) : EReal) :=
    lowerDiniDeriv_le_of_frequently hev_nonpos.frequently
  have hle_zero : γ / 2 * ‖c - a‖ ^ 2 ≤ 0 :=
    EReal.coe_le_coe_iff.mp (hlower.trans hupper)
  linarith

/-! ### 4. Converse and Full First-Order Equivalence on Open Convex Domains -/

/-- Converse implication from the lower directional Dini derivative condition on an open convex set
`C` with `0 < γ` and segment continuity of `h` to the quadratic segment decrease inequality
`h (x + t • (y - x)) ≤ h y - γ / 4 * (1 - t ^ 2) * ‖y - x‖ ^ 2` whenever `x, y ∈ C`,
`t ∈ Set.Ioc 0 1`, and `h x ≤ h (x + t • (y - x))`. -/
theorem le_sub_on_segment_of_le_lowerDiniDeriv {C : Set X} {γ : ℝ} {h : X → ℝ}
    (hC_open : IsOpen C) (hC_conv : Convex ℝ C) (hγ : 0 < γ)
    (hcont : ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ContinuousOn h (segment ℝ x y))
    (hdini : ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → h x ≤ h y →
      ((γ / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ lowerDiniDeriv h y (y - x))
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hxz : h x ≤ h (x + t • (y - x))) :
    h (x + t • (y - x)) ≤ h y - γ / 4 * (1 - t ^ 2) * ‖y - x‖ ^ 2 := by
  have hstrict : StrictQuasiconvexOn ℝ C h :=
    strictQuasiconvexOn_of_le_lowerDiniDeriv hC_conv hγ hcont hdini
  let ψ : ℝ → ℝ := fun s ↦ γ / 2 * s * ‖y - x‖ ^ 2
  have hψ_cont : Continuous ψ := by fun_prop
  have hdini_seg : ∀ s ∈ Set.Icc t 1,
      ((s * ψ s : ℝ) : EReal) ≤ upperDiniDeriv h (x + s • (y - x)) ((x + s • (y - x)) - x) := by
    intro s hs
    let x_s : X := x + s • (y - x)
    have hs0 : 0 ≤ s := ht0.le.trans hs.1
    have hxs : x_s ∈ C := hC_conv.segment_subset hx hy (by
      rw [segment_eq_image']
      exact Set.mem_image_of_mem _ ⟨hs0, hs.2⟩)
    have hx_le_xs : h x ≤ h x_s := by
      rcases eq_or_lt_of_le hs.1 with rfl | hts
      · exact hxz
      · rcases eq_or_ne x x_s with heq | hne
        · exact heq ▸ le_rfl
        · have hs_pos : 0 < s := ht0.trans hts
          have hb_pos : 0 < t / s := div_pos ht0 hs_pos
          have ha_pos : 0 < 1 - t / s := sub_pos.mpr ((div_lt_one hs_pos).mpr hts)
          have hcomb : (1 - t / s) • x + (t / s) • x_s = x + t • (y - x) := by
            dsimp [x_s]
            rw [smul_add, smul_smul, div_mul_cancel₀ t hs_pos.ne']
            module
          have hlt_max := hstrict.2 hx hxs hne ha_pos hb_pos (sub_add_cancel 1 (t / s))
          rw [hcomb] at hlt_max
          by_contra! hxs_lt
          rw [max_eq_left hxs_lt.le] at hlt_max
          exact not_lt_of_ge hxz hlt_max
    have hlow := (hdini hx hxs hx_le_xs).trans (lowerDiniDeriv_le_upperDiniDeriv h x_s (x_s - x))
    have hnorm_sq : s * ψ s = γ / 2 * ‖x_s - x‖ ^ 2 := by
      have hsub : x_s - x = s • (y - x) := add_sub_cancel_left x _
      rw [hsub, norm_smul, Real.norm_of_nonneg hs0]
      dsimp [ψ]
      ring
    rwa [hnorm_sq]
  have hsaks := le_sub_of_segment_le_upperDiniDeriv hC_open hcont hx hy ht0 ht1
    hψ_cont.continuousOn hdini_seg
  let Φ : ℝ → ℝ := fun s ↦ γ / 4 * s ^ 2 * ‖y - x‖ ^ 2
  have hΦ_deriv : ∀ s ∈ Set.uIcc t 1, HasDerivAt Φ (ψ s) s := by
    intro s _
    have hd := ((hasDerivAt_pow 2 s).const_mul (γ / 4)).mul_const (‖y - x‖ ^ 2)
    exact hd.congr_deriv (by dsimp [ψ]; ring)
  have hint_eq : ∫ s in t..1, ψ s = γ / 4 * (1 - t ^ 2) * ‖y - x‖ ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv (hψ_cont.intervalIntegrable t 1)]
    dsimp [Φ]
    ring
  linarith

/-- Equivalence on an open convex subset `C` of a real normed space `X` with `0 < γ` and segment
continuity of `h`: the quadratic segment decrease implication
`h x ≤ h (x + t • (y - x)) → h (x + t • (y - x)) ≤ h y - γ / 4 * (1 - t ^ 2) * ‖y - x‖ ^ 2` for
all `x, y ∈ C` and `t ∈ Set.Ioc 0 1` holds if and only if
`((γ / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ lowerDiniDeriv h y (y - x)` for all `x, y ∈ C` satisfying
`h x ≤ h y`. -/
theorem le_sub_on_segment_iff_le_lowerDiniDeriv {C : Set X} {γ : ℝ} {h : X → ℝ}
    (hC_open : IsOpen C) (hC_conv : Convex ℝ C) (hγ : 0 < γ)
    (hcont : ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ContinuousOn h (segment ℝ x y)) :
    (∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t ≤ 1 →
      h x ≤ h (x + t • (y - x)) →
        h (x + t • (y - x)) ≤ h y - γ / 4 * (1 - t ^ 2) * ‖y - x‖ ^ 2) ↔
      (∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → h x ≤ h y →
        ((γ / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ lowerDiniDeriv h y (y - x)) :=
  ⟨fun himp _ hx _ hy hxy ↦ le_lowerDiniDeriv_of_le_sub_on_segment hC_open himp hx hy hxy,
    fun hdini _ hx _ hy _ ht0 ht1 hxz ↦
      le_sub_on_segment_of_le_lowerDiniDeriv hC_open hC_conv hγ hcont hdini hx hy ht0 ht1 hxz⟩

end NormedFirstOrder

/-! ### 5. Infinite-Dimensional Non-Convex Intended-Domain Witness on `lp (fun _ : ℕ ↦ ℝ) 2` -/

section HilbertBallWitness

/-- The real sequence Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2` is not finite-dimensional over `ℝ`. -/
theorem not_module_finite_lp_two : ¬ Module.Finite ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  have hli : LinearIndependent ℝ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1) := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have heval : (∑ j ∈ s, c j • lp.single (E := fun _ : ℕ ↦ ℝ) 2 j 1) i = 0 := by
      rw [hc]; rfl
    rw [lp.coeFn_sum, Finset.sum_apply] at heval
    simpa [lp.coeFn_smul, lp.single_apply, Pi.single_apply, hi] using heval
  intro hfin
  have : Module.Finite ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := hfin
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

/-- The open unit ball `Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1` in `ℓ²(ℕ, ℝ)` is open and
convex. -/
theorem isOpen_and_convex_ball_lp_two :
    IsOpen (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) ∧
      Convex ℝ (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) :=
  ⟨Metric.isOpen_ball, convex_ball 0 1⟩

/-- Bounded rational potential `x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2)` on the infinite-dimensional real
Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def l2BoundedRationalPotential (x : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ :=
  ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2)

/-- Definitional expansion of `l2BoundedRationalPotential`. -/
theorem l2BoundedRationalPotential_def (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2BoundedRationalPotential x = ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) := by rfl

@[simp, grind =]
theorem l2BoundedRationalPotential_zero : l2BoundedRationalPotential 0 = 0 := by
  simp [l2BoundedRationalPotential_def]

@[simp, grind =]
theorem l2BoundedRationalPotential_neg (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2BoundedRationalPotential (-x) = l2BoundedRationalPotential x := by
  simp [l2BoundedRationalPotential_def]

/-- `l2BoundedRationalPotential` is globally nonnegative on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem l2BoundedRationalPotential_nonneg (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    0 ≤ l2BoundedRationalPotential x := by
  rw [l2BoundedRationalPotential_def]
  positivity

/-- `l2BoundedRationalPotential` is strictly bounded above by `1` on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem l2BoundedRationalPotential_lt_one (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2BoundedRationalPotential x < 1 := by
  rw [l2BoundedRationalPotential_def, div_lt_one (by positivity)]
  linarith

@[simp]
theorem l2BoundedRationalPotential_single (i : ℕ) (t : ℝ) :
    l2BoundedRationalPotential (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i t) =
      t ^ 2 / (1 + t ^ 2) := by
  have hp : (0 : ℝ≥0∞) < 2 := by norm_num
  rw [l2BoundedRationalPotential_def, lp.norm_single hp, Real.norm_eq_abs, sq_abs]

@[simp]
theorem l2BoundedRationalPotential_le_iff_norm_le {x y : lp (fun _ : ℕ ↦ ℝ) 2} :
    l2BoundedRationalPotential x ≤ l2BoundedRationalPotential y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [l2BoundedRationalPotential_def, l2BoundedRationalPotential_def,
    div_le_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    have hsq : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by linarith
    nlinarith [norm_nonneg x, norm_nonneg y]
  · intro h
    have hsq : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [norm_nonneg x, norm_nonneg y]
    linarith

/-- Explicit Fréchet derivative of `l2BoundedRationalPotential` at every `y : lp (fun _ : ℕ ↦ ℝ) 2`,
given by `((2 / (1 + ‖y‖ ^ 2) ^ 2) • innerSL ℝ y)`. -/
theorem hasFDerivAt_l2BoundedRationalPotential (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    HasFDerivAt l2BoundedRationalPotential ((2 / (1 + ‖y‖ ^ 2) ^ 2) • innerSL ℝ y) y := by
  have hnsq : HasFDerivAt (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ‖x‖ ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  let r : ℝ := ‖y‖ ^ 2
  have hden : 1 + r ≠ 0 := by dsimp [r]; positivity
  have hq : HasDerivAt (fun u : ℝ ↦ u / (1 + u)) (1 / (1 + r) ^ 2) r := by
    have hd := HasDerivAt.div (c := fun u : ℝ ↦ u) (d := fun u : ℝ ↦ 1 + u)
      (hasDerivAt_id r) ((hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_id r)) hden
    exact hd.congr_deriv (by ring)
  have hcomp : HasFDerivAt l2BoundedRationalPotential
      ((1 / (1 + r) ^ 2) • (2 • innerSL ℝ y)) y := by
    change HasFDerivAt ((fun u : ℝ ↦ u / (1 + u)) ∘ fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ‖x‖ ^ 2) _ y
    exact hq.comp_hasFDerivAt y hnsq
  convert hcomp using 1
  ext v
  simp only [smul_apply, smul_eq_mul, r]
  ring

/-- `l2BoundedRationalPotential` is Fréchet differentiable at every point of
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem differentiableAt_l2BoundedRationalPotential (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    DifferentiableAt ℝ l2BoundedRationalPotential y :=
  (hasFDerivAt_l2BoundedRationalPotential y).differentiableAt

/-- `l2BoundedRationalPotential` is Fréchet differentiable on the open unit ball
`Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1`. -/
theorem differentiableOn_l2BoundedRationalPotential_ball :
    DifferentiableOn ℝ l2BoundedRationalPotential
      (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) :=
  fun y _ ↦ (differentiableAt_l2BoundedRationalPotential y).differentiableWithinAt

/-- `l2BoundedRationalPotential` is Gâteaux differentiable on the open unit ball
`Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1`. -/
theorem gateauxDifferentiableOn_l2BoundedRationalPotential_ball :
    GateauxDifferentiableOn ℝ l2BoundedRationalPotential
      (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) :=
  differentiableOn_l2BoundedRationalPotential_ball.gateauxDifferentiableOn

/-- Evaluation formula for the Gâteaux derivative of `l2BoundedRationalPotential`. -/
theorem gateauxDeriv_l2BoundedRationalPotential (y v : lp (fun _ : ℕ ↦ ℝ) 2) :
    gateauxDeriv ℝ l2BoundedRationalPotential y v =
      2 / (1 + ‖y‖ ^ 2) ^ 2 * ⟪y, v⟫ := by
  rw [(hasFDerivAt_l2BoundedRationalPotential y).hasGateauxDerivAt.gateauxDeriv]
  simp [innerSL_apply_apply]

/-- Evaluation formula for the lower directional Dini derivative of `l2BoundedRationalPotential`. -/
theorem lowerDiniDeriv_l2BoundedRationalPotential (y v : lp (fun _ : ℕ ↦ ℝ) 2) :
    lowerDiniDeriv l2BoundedRationalPotential y v =
      ((2 / (1 + ‖y‖ ^ 2) ^ 2 * ⟪y, v⟫ : ℝ) : EReal) := by
  rw [(hasFDerivAt_l2BoundedRationalPotential y).hasGateauxDerivAt.lowerDiniDeriv_eq]
  simp [innerSL_apply_apply]

/-- `l2BoundedRationalPotential` is not convex on the open unit ball
`Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1`, witnessed along the `0`-th coordinate ray between
`1 / 2` and `9 / 10`. -/
theorem not_convexOn_l2BoundedRationalPotential_ball :
    ¬ ConvexOn ℝ (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) l2BoundedRationalPotential := by
  intro hconv
  let x : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 / 2 : ℝ)
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (9 / 10 : ℝ)
  have hp : (0 : ℝ≥0∞) < 2 := by norm_num
  have hx : x ∈ Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [x]
    rw [lp.norm_single hp, Real.norm_eq_abs]
    norm_num
  have hy : y ∈ Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [y]
    rw [lp.norm_single hp, Real.norm_eq_abs]
    norm_num
  have hmid_eq : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y =
      lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (7 / 10 : ℝ) := by
    dsimp [x, y]
    rw [← lp.single_smul, ← lp.single_smul, ← lp.single_add]
    congr 1
    norm_num
  have hineq := hconv.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid_eq] at hineq
  dsimp [x, y] at hineq
  simp only [l2BoundedRationalPotential_single] at hineq
  norm_num at hineq

/-- Pointwise Gâteaux first-order strong-quasiconvexity lower bound with modulus `γ = 1 / 2` for
`l2BoundedRationalPotential` whenever `y ∈ Metric.ball 0 1` and
`l2BoundedRationalPotential x ≤ l2BoundedRationalPotential y`. -/
theorem mul_norm_sq_le_gateauxDeriv_l2BoundedRationalPotential
    {x y : lp (fun _ : ℕ ↦ ℝ) 2} (hy : y ∈ Metric.ball 0 1)
    (hxy : l2BoundedRationalPotential x ≤ l2BoundedRationalPotential y) :
    (1 / 2 : ℝ) / 2 * ‖y - x‖ ^ 2 ≤ gateauxDeriv ℝ l2BoundedRationalPotential y (y - x) := by
  have hx_le_y : ‖x‖ ≤ ‖y‖ := l2BoundedRationalPotential_le_iff_norm_le.mp hxy
  have hsq_le : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [norm_nonneg x, norm_nonneg y]
  have hy_lt : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
  have hy_sq_lt : ‖y‖ ^ 2 < 1 := by nlinarith [norm_nonneg y]
  have hden_pos : 0 < (1 + ‖y‖ ^ 2) ^ 2 := by positivity
  have hden_le : (1 + ‖y‖ ^ 2) ^ 2 ≤ 4 := by nlinarith
  have hinner_id : 2 * ⟪y, y - x⟫ = ‖y - x‖ ^ 2 + (‖y‖ ^ 2 - ‖x‖ ^ 2) := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real]
    ring
  have hinner_ge : ‖y - x‖ ^ 2 ≤ 2 * ⟪y, y - x⟫ := by linarith
  rw [gateauxDeriv_l2BoundedRationalPotential]
  have hrhs_eq : 2 / (1 + ‖y‖ ^ 2) ^ 2 * ⟪y, y - x⟫ = (2 * ⟪y, y - x⟫) / (1 + ‖y‖ ^ 2) ^ 2 := by
    ring
  rw [hrhs_eq, le_div_iff₀ hden_pos]
  nlinarith [sq_nonneg ‖y - x‖]

/-- Domain-wide Gâteaux first-order condition with modulus `γ = 1 / 2` for
`l2BoundedRationalPotential` on `Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1`. -/
theorem gateauxDeriv_condition_l2BoundedRationalPotential_ball :
    ∀ x ∈ Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1,
      ∀ y ∈ Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1,
        l2BoundedRationalPotential x ≤ l2BoundedRationalPotential y →
          (1 / 2 : ℝ) / 2 * ‖y - x‖ ^ 2 ≤ gateauxDeriv ℝ l2BoundedRationalPotential y (y - x) :=
  fun _ _ _ hy hxy ↦ mul_norm_sq_le_gateauxDeriv_l2BoundedRationalPotential hy hxy

/-- Pointwise lower directional Dini derivative bound with modulus `γ = 1 / 2` for
`l2BoundedRationalPotential` whenever `y ∈ Metric.ball 0 1` and
`l2BoundedRationalPotential x ≤ l2BoundedRationalPotential y`. -/
theorem mul_norm_sq_le_lowerDiniDeriv_l2BoundedRationalPotential
    {x y : lp (fun _ : ℕ ↦ ℝ) 2} (hy : y ∈ Metric.ball 0 1)
    (hxy : l2BoundedRationalPotential x ≤ l2BoundedRationalPotential y) :
    (((1 / 2 : ℝ) / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤
      lowerDiniDeriv l2BoundedRationalPotential y (y - x) := by
  have hg := mul_norm_sq_le_gateauxDeriv_l2BoundedRationalPotential hy hxy
  rw [gateauxDeriv_l2BoundedRationalPotential] at hg
  rw [lowerDiniDeriv_l2BoundedRationalPotential]
  exact EReal.coe_le_coe_iff.mpr hg

/-- `l2BoundedRationalPotential` is strictly quasiconvex on the open unit ball
`Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1` via `strictQuasiconvexOn_of_le_lowerDiniDeriv`. -/
theorem strictQuasiconvexOn_l2BoundedRationalPotential_ball :
    StrictQuasiconvexOn ℝ (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)
      l2BoundedRationalPotential :=
  strictQuasiconvexOn_of_le_lowerDiniDeriv (convex_ball 0 1) (by norm_num : (0 : ℝ) < 1 / 2)
    (fun _ hx _ hy ↦ gateauxDifferentiableOn_l2BoundedRationalPotential_ball.continuousOn_segment
      (convex_ball 0 1) hx hy)
    (fun _ _ _ hy hxy ↦ mul_norm_sq_le_lowerDiniDeriv_l2BoundedRationalPotential hy hxy)

/-- `l2BoundedRationalPotential` satisfies the quadratic segment decrease inequality with modulus
`γ = 1 / 2` on `Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1` via
`le_sub_on_segment_of_le_lowerDiniDeriv`. -/
theorem le_sub_on_segment_l2BoundedRationalPotential_ball
    {x y : lp (fun _ : ℕ ↦ ℝ) 2} (hx : x ∈ Metric.ball 0 1) (hy : y ∈ Metric.ball 0 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hxz : l2BoundedRationalPotential x ≤ l2BoundedRationalPotential (x + t • (y - x))) :
    l2BoundedRationalPotential (x + t • (y - x)) ≤
      l2BoundedRationalPotential y - (1 / 2 : ℝ) / 4 * (1 - t ^ 2) * ‖y - x‖ ^ 2 :=
  le_sub_on_segment_of_le_lowerDiniDeriv Metric.isOpen_ball (convex_ball 0 1)
    (by norm_num : (0 : ℝ) < 1 / 2)
    (fun _ hu _ hv ↦ gateauxDifferentiableOn_l2BoundedRationalPotential_ball.continuousOn_segment
      (convex_ball 0 1) hu hv)
    (fun _ _ _ hv huv ↦ mul_norm_sq_le_lowerDiniDeriv_l2BoundedRationalPotential hv huv)
    hx hy ht0 ht1 hxz

/-- The origin `0 : lp (fun _ : ℕ ↦ ℝ) 2` lies in `Metric.ball 0 1` and minimizes
`l2BoundedRationalPotential` on `Metric.ball 0 1`. -/
theorem mem_ball_and_isMinOn_l2BoundedRationalPotential_zero :
    (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ Metric.ball 0 1 ∧
      IsMinOn l2BoundedRationalPotential (Metric.ball 0 1) 0 :=
  ⟨Metric.mem_ball_self zero_lt_one,
    isMinOn_iff.mpr fun x _ ↦ by
      rw [l2BoundedRationalPotential_zero]
      exact l2BoundedRationalPotential_nonneg x⟩

end HilbertBallWitness

end Papers.arxiv_2509_21580
