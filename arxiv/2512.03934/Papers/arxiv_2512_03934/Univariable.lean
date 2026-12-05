/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thi Van Hang, Felipe Lara, Nguyen
   Dong Yen, "Discontinuous Strongly Quasiconvex Functions", arXiv:2512.03934,
   https://arxiv.org/abs/2512.03934. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.StrongQuasiconvex
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Section 3: Univariable Strongly Quasiconvex Functions

This module formalizes Section 3 of Hang, Lara, and Yen,
"Discontinuous Strongly Quasiconvex Functions" (`arXiv:2512.03934`), establishing constructions of
discontinuous univariable strongly quasiconvex functions on compact intervals:
1. Boundary discontinuities at both endpoints of `[a, b]` obtained by raising `f₀` to
   `sSup (f₀ '' Set.Icc a b) + 1` at `{a, b}` (both for general continuous strongly quasiconvex
   `f₀` and specifically for `x ↦ x ^ 2`).
2. Single interior discontinuity at any `c ∈ (0, 1)` obtained from a continuous monotone strongly
   quasiconvex function `f₀` on `[0, 1]` by subtracting `1` on `[0, c]` (yielding lower
   semicontinuity) or on `[0, c)` (yielding upper semicontinuity).
3. Infinitely many interior discontinuities on `[0, 1]` obtained from a continuous monotone strongly
   quasiconvex function `f₀` by adding a monotone lower semicontinuous step function with jumps
   at `k⁻¹` (`k ≥ 2`).

## Main declarations

* `endpointJumpFun`, `endpointJumpFun_remark`, `prop1`: boundary-jump construction on `[a, b]`
  preserving strong quasiconvexity and continuity on `(a, b)` while failing continuity within
  `[a, b]` at `a` and `b`.
* `interiorStepLsc`, `interiorStepLsc_properties`, `prop2`: lower semicontinuous single-jump
  construction on `[0, 1]` with an interior discontinuity at `c ∈ (0, 1)`.
* `interiorStepUsc`, `interiorStepUsc_properties`, `prop2_usc`: upper semicontinuous single-jump
  twin on `[0, 1]` with an interior discontinuity at `c ∈ (0, 1)`.
* `stepShift`, `infDiscFun`, `infDiscFun_strongQuasiconvexOn`, `infDiscFun_lsc`,
  `infDiscFun_not_continuousWithinAt_of_ge_two`, `infDiscFun_infinite_discontinuities`, `prop3`:
  dyadic step-shift construction yielding a lower semicontinuous strongly quasiconvex function on
  `[0, 1]` discontinuous at infinitely many interior points `k⁻¹` (`k ≥ 2`).

## Source correspondence

* `SQC_functions_arXiv.tex`, Section 3:
  - Proposition 3.1: `prop1`, proved from the general construction `endpointJumpFun_remark`.
  - Remark 3.1 (after Proposition 3.1): `endpointJumpFun`, `endpointJumpFun_remark`.
  - Proposition 3.2: `interiorStepLsc`, `interiorStepLsc_properties`, `prop2`.
  - Remark 3.2 (after Proposition 3.2): `interiorStepUsc`, `interiorStepUsc_properties`,
    `prop2_usc`.
  - Proposition 3.3: `stepShift`, `infDiscFun`, `infDiscFun_strongQuasiconvexOn`,
    `infDiscFun_lsc`, `infDiscFun_not_continuousWithinAt_of_ge_two`,
    `infDiscFun_infinite_discontinuities`, `prop3`.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Papers.arxiv_2512_03934

/-! ### Private Helpers -/

private lemma strongConvexOn_sq (s : Set ℝ) (hs : Convex ℝ s) :
    StrongConvexOn s 2 (fun x : ℝ ↦ x ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have hfun : (fun x : ℝ ↦ x ^ 2 - (2 : ℝ) / 2 * ‖x‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
    ext x
    simp [Real.norm_eq_abs, sq_abs]
  rw [hfun]
  exact convexOn_const 0 hs

private lemma strongQuasiconvexOn_sq (s : Set ℝ) (hs : Convex ℝ s) :
    StrongQuasiconvexOn s 2 (fun x : ℝ ↦ x ^ 2) :=
  (strongConvexOn_sq s hs).strongQuasiconvexOn

private lemma monotoneOn_sq_Icc_zero_one :
    MonotoneOn (fun x : ℝ ↦ x ^ 2) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  exact sq_le_sq' (by linarith [hx.1, hy.1]) hxy

private lemma continuousWithinAt_Icc_iff_continuousAt_of_mem_Ioo {a b x : ℝ} {f : ℝ → ℝ}
    (hx : x ∈ Set.Ioo a b) :
    ContinuousWithinAt f (Set.Icc a b) x ↔ ContinuousAt f x := by
  have hmem : Set.Icc a b ∈ 𝓝 x := Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2)
    Set.Ioo_subset_Icc_self
  rw [ContinuousWithinAt, ContinuousAt, nhdsWithin_eq_nhds.mpr hmem]

private lemma strongQuasiconvexOn_add_monotoneOn {s : Set ℝ} {γ : ℝ} {f₀ δ : ℝ → ℝ}
    (hsqc : StrongQuasiconvexOn s γ f₀) (hf₀ : MonotoneOn f₀ s) (hδ : MonotoneOn δ s) :
    StrongQuasiconvexOn s γ (fun x ↦ f₀ x + δ x) := by
  rw [strongQuasiconvexOn_iff] at hsqc ⊢
  refine ⟨hsqc.1, fun x hx y hy t ht0 ht1 ↦ ?_⟩
  rcases le_total x y with hxy | hyx
  · have hz_mem : x + t • (y - x) ∈ s :=
      hsqc.1.segment_subset hx hy
        (by rw [segment_eq_image']; exact Set.mem_image_of_mem _ ⟨ht0, ht1⟩)
    have hdiff : y - (x + t • (y - x)) = (1 - t) * (y - x) := by
      simp only [smul_eq_mul]; ring
    have hzy : x + t • (y - x) ≤ y := by
      have hnonneg : 0 ≤ (1 - t) * (y - x) := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hxy)
      linarith
    have hfx_le : f₀ x ≤ f₀ y := hf₀ hx hy hxy
    have hδx_le : δ x ≤ δ y := hδ hx hy hxy
    have hδz_le : δ (x + t • (y - x)) ≤ δ y := hδ hz_mem hy hzy
    have hstep := hsqc.2 hx hy ht0 ht1
    rw [max_eq_right hfx_le] at hstep
    rw [max_eq_right (add_le_add hfx_le hδx_le)]
    linarith
  · have hpt : x + t • (y - x) = y + (1 - t) • (x - y) := by
      simp only [smul_eq_mul]; ring
    have hnorm : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
    have hz_mem : y + (1 - t) • (x - y) ∈ s :=
      hsqc.1.segment_subset hy hx
        (by rw [segment_eq_image']
            exact Set.mem_image_of_mem _ ⟨sub_nonneg.mpr ht1, by linarith⟩)
    have hdiff : x - (y + (1 - t) • (x - y)) = t * (x - y) := by
      simp only [smul_eq_mul]; ring
    have hzx : y + (1 - t) • (x - y) ≤ x := by
      have hnonneg : 0 ≤ t * (x - y) := mul_nonneg ht0 (sub_nonneg.mpr hyx)
      linarith
    have hfy_le : f₀ y ≤ f₀ x := hf₀ hy hx hyx
    have hδy_le : δ y ≤ δ x := hδ hy hx hyx
    have hδz_le : δ (y + (1 - t) • (x - y)) ≤ δ x := hδ hz_mem hx hzx
    have hstep := hsqc.2 hy hx (sub_nonneg.mpr ht1) (by linarith)
    rw [max_eq_right hfy_le] at hstep
    rw [hpt, max_eq_left (add_le_add hfy_le hδy_le), hnorm]
    have hmul : γ / 2 * t * (1 - t) * ‖x - y‖ ^ 2 =
        γ / 2 * (1 - t) * (1 - (1 - t)) * ‖x - y‖ ^ 2 := by ring
    rw [hmul]
    linarith

/-! ### 1. Boundary Discontinuities on a Compact Interval -/

/-- Modify `f₀ : ℝ → ℝ` outside `Set.Ioo a b` (in particular at the endpoints `a` and `b`) to take
the constant value `sSup (f₀ '' Set.Icc a b) + 1`. -/
noncomputable def endpointJumpFun (a b : ℝ) (f₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ Set.Ioo a b then f₀ x else sSup (f₀ '' Set.Icc a b) + 1

/-- Definitional expansion of `endpointJumpFun`. -/
theorem endpointJumpFun_def (a b : ℝ) (f₀ : ℝ → ℝ) (x : ℝ) :
    endpointJumpFun a b f₀ x =
      if x ∈ Set.Ioo a b then f₀ x else sSup (f₀ '' Set.Icc a b) + 1 := rfl

/-- Evaluation of `endpointJumpFun` on the open interval `Set.Ioo a b`. -/
@[simp, grind =]
theorem endpointJumpFun_of_mem_Ioo {a b x : ℝ} {f₀ : ℝ → ℝ} (hx : x ∈ Set.Ioo a b) :
    endpointJumpFun a b f₀ x = f₀ x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Evaluation of `endpointJumpFun` outside `Set.Ioo a b`. -/
@[simp, grind =]
theorem endpointJumpFun_of_notMem_Ioo {a b x : ℝ} {f₀ : ℝ → ℝ} (hx : x ∉ Set.Ioo a b) :
    endpointJumpFun a b f₀ x = sSup (f₀ '' Set.Icc a b) + 1 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- Value of `endpointJumpFun` at the left endpoint `a`. -/
theorem endpointJumpFun_left (a b : ℝ) (f₀ : ℝ → ℝ) :
    endpointJumpFun a b f₀ a = sSup (f₀ '' Set.Icc a b) + 1 :=
  endpointJumpFun_of_notMem_Ioo (fun h ↦ lt_irrefl a h.1)

/-- Value of `endpointJumpFun` at the right endpoint `b`. -/
theorem endpointJumpFun_right (a b : ℝ) (f₀ : ℝ → ℝ) :
    endpointJumpFun a b f₀ b = sSup (f₀ '' Set.Icc a b) + 1 :=
  endpointJumpFun_of_notMem_Ioo (fun h ↦ lt_irrefl b h.2)

private lemma bddAbove_image_Icc_of_continuousOn {a b : ℝ} {f₀ : ℝ → ℝ}
    (hcont : ContinuousOn f₀ (Set.Icc a b)) : BddAbove (f₀ '' Set.Icc a b) :=
  (isCompact_Icc.image_of_continuousOn hcont).bddAbove

private lemma le_endpointJumpFun_of_mem_Icc {a b x : ℝ} {f₀ : ℝ → ℝ}
    (hcont : ContinuousOn f₀ (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    f₀ x ≤ endpointJumpFun a b f₀ x := by
  by_cases hx_oo : x ∈ Set.Ioo a b
  · rw [endpointJumpFun_of_mem_Ioo hx_oo]
  · rw [endpointJumpFun_of_notMem_Ioo hx_oo]
    have hle := le_csSup (bddAbove_image_Icc_of_continuousOn hcont) ⟨x, hx, rfl⟩
    linarith

/-- If `f₀` is continuous and `γ`-strongly quasiconvex on `Set.Icc a b`, then
`endpointJumpFun a b f₀` remains `γ`-strongly quasiconvex on `Set.Icc a b`. -/
theorem endpointJumpFun_strongQuasiconvexOn {a b γ : ℝ} {f₀ : ℝ → ℝ}
    (hcont : ContinuousOn f₀ (Set.Icc a b))
    (hsqc : StrongQuasiconvexOn (Set.Icc a b) γ f₀) :
    StrongQuasiconvexOn (Set.Icc a b) γ (endpointJumpFun a b f₀) := by
  rw [strongQuasiconvexOn_iff] at hsqc ⊢
  refine ⟨hsqc.1, fun x hx y hy t ht0 ht1 ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    simp [smul_eq_mul]
  rcases eq_or_lt_of_le ht0 with rfl | ht0_pos
  · simp
  rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
  · simp
  have ht1_pos : 0 < 1 - t := sub_pos.mpr ht1_lt
  have hz_mem_Ioo : x + t • (y - x) ∈ Set.Ioo a b := by
    have hz_eq : x + t • (y - x) = (1 - t) * x + t * y := by
      simp only [smul_eq_mul]; ring
    rw [hz_eq]
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have ha_lt : a < (1 - t) * x + t * y := by
        have h1 : a ≤ x := hx.1
        have h2 : a < y := lt_of_le_of_lt hx.1 hlt
        nlinarith
      have hb_lt : (1 - t) * x + t * y < b := by
        have h1 : x < b := lt_of_lt_of_le hlt hy.2
        have h2 : y ≤ b := hy.2
        nlinarith
      exact ⟨ha_lt, hb_lt⟩
    · have ha_lt : a < (1 - t) * x + t * y := by
        have h1 : a < x := lt_of_le_of_lt hy.1 hgt
        have h2 : a ≤ y := hy.1
        nlinarith
      have hb_lt : (1 - t) * x + t * y < b := by
        have h1 : x ≤ b := hx.2
        have h2 : y < b := lt_of_lt_of_le hgt hx.2
        nlinarith
      exact ⟨ha_lt, hb_lt⟩
  rw [endpointJumpFun_of_mem_Ioo hz_mem_Ioo]
  have hstep := hsqc.2 hx hy ht0 ht1
  have hmax : max (f₀ x) (f₀ y) ≤ max (endpointJumpFun a b f₀ x) (endpointJumpFun a b f₀ y) :=
    max_le_max (le_endpointJumpFun_of_mem_Icc hcont hx)
      (le_endpointJumpFun_of_mem_Icc hcont hy)
  linarith

/-- `endpointJumpFun a b f₀` is continuous on `Set.Ioo a b` whenever `f₀` is continuous on
`Set.Icc a b`. -/
theorem endpointJumpFun_continuousOn_Ioo {a b : ℝ} {f₀ : ℝ → ℝ}
    (hcont : ContinuousOn f₀ (Set.Icc a b)) :
    ContinuousOn (endpointJumpFun a b f₀) (Set.Ioo a b) :=
  (hcont.mono Set.Ioo_subset_Icc_self).congr fun _ hx ↦ endpointJumpFun_of_mem_Ioo hx

/-- When `a < b` and `f₀` is continuous on `Set.Icc a b`, `endpointJumpFun a b f₀` fails to be
lower semicontinuous within `Set.Icc a b` at the left endpoint `a`. -/
theorem endpointJumpFun_not_lowerSemicontinuousWithinAt_left {a b : ℝ} {f₀ : ℝ → ℝ}
    (hab : a < b) (hcont : ContinuousOn f₀ (Set.Icc a b)) :
    ¬ LowerSemicontinuousWithinAt (endpointJumpFun a b f₀) (Set.Icc a b) a := by
  intro hlsc
  set M := sSup (f₀ '' Set.Icc a b)
  have hev : ∀ᶠ x in 𝓝[Set.Icc a b] a, M + 1 / 2 < endpointJumpFun a b f₀ x := by
    apply hlsc (M + 1 / 2)
    rw [endpointJumpFun_left]
    linarith
  obtain ⟨δ, hδ, hx⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let x : ℝ := min ((a + b) / 2) (a + δ / 2)
  have hax : a < x := lt_min (by linarith) (by linarith)
  have hxb : x < b := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hx_Ioo : x ∈ Set.Ioo a b := ⟨hax, hxb⟩
  have hx_Icc : x ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hx_Ioo
  have hx_ball : x ∈ Metric.ball a δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hax)]
    have hx_le : x ≤ a + δ / 2 := min_le_right _ _
    linarith
  have hlt : M + 1 / 2 < endpointJumpFun a b f₀ x := hx ⟨hx_ball, hx_Icc⟩
  rw [endpointJumpFun_of_mem_Ioo hx_Ioo] at hlt
  have hle := le_csSup (bddAbove_image_Icc_of_continuousOn hcont) ⟨x, hx_Icc, rfl⟩
  linarith

/-- When `a < b` and `f₀` is continuous on `Set.Icc a b`, `endpointJumpFun a b f₀` fails to be
lower semicontinuous within `Set.Icc a b` at the right endpoint `b`. -/
theorem endpointJumpFun_not_lowerSemicontinuousWithinAt_right {a b : ℝ} {f₀ : ℝ → ℝ}
    (hab : a < b) (hcont : ContinuousOn f₀ (Set.Icc a b)) :
    ¬ LowerSemicontinuousWithinAt (endpointJumpFun a b f₀) (Set.Icc a b) b := by
  intro hlsc
  set M := sSup (f₀ '' Set.Icc a b)
  have hev : ∀ᶠ x in 𝓝[Set.Icc a b] b, M + 1 / 2 < endpointJumpFun a b f₀ x := by
    apply hlsc (M + 1 / 2)
    rw [endpointJumpFun_right]
    linarith
  obtain ⟨δ, hδ, hx⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let x : ℝ := max ((a + b) / 2) (b - δ / 2)
  have hax : a < x := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hxb : x < b := max_lt (by linarith) (by linarith)
  have hx_Ioo : x ∈ Set.Ioo a b := ⟨hax, hxb⟩
  have hx_Icc : x ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hx_Ioo
  have hx_ball : x ∈ Metric.ball b δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hxb)]
    have hx_ge : b - δ / 2 ≤ x := le_max_right _ _
    linarith
  have hlt : M + 1 / 2 < endpointJumpFun a b f₀ x := hx ⟨hx_ball, hx_Icc⟩
  rw [endpointJumpFun_of_mem_Ioo hx_Ioo] at hlt
  have hle := le_csSup (bddAbove_image_Icc_of_continuousOn hcont) ⟨x, hx_Icc, rfl⟩
  linarith

/-- `endpointJumpFun a b f₀` is discontinuous within `Set.Icc a b` at `a`. -/
theorem endpointJumpFun_not_continuousWithinAt_left {a b : ℝ} {f₀ : ℝ → ℝ}
    (hab : a < b) (hcont : ContinuousOn f₀ (Set.Icc a b)) :
    ¬ ContinuousWithinAt (endpointJumpFun a b f₀) (Set.Icc a b) a :=
  fun h ↦ endpointJumpFun_not_lowerSemicontinuousWithinAt_left hab hcont
    h.lowerSemicontinuousWithinAt

/-- `endpointJumpFun a b f₀` is discontinuous within `Set.Icc a b` at `b`. -/
theorem endpointJumpFun_not_continuousWithinAt_right {a b : ℝ} {f₀ : ℝ → ℝ}
    (hab : a < b) (hcont : ContinuousOn f₀ (Set.Icc a b)) :
    ¬ ContinuousWithinAt (endpointJumpFun a b f₀) (Set.Icc a b) b :=
  fun h ↦ endpointJumpFun_not_lowerSemicontinuousWithinAt_right hab hcont
    h.lowerSemicontinuousWithinAt

/-- `endpointJumpFun a b f₀` is discontinuous at `a`. -/
theorem endpointJumpFun_not_continuousAt_left {a b : ℝ} {f₀ : ℝ → ℝ}
    (hab : a < b) (hcont : ContinuousOn f₀ (Set.Icc a b)) :
    ¬ ContinuousAt (endpointJumpFun a b f₀) a :=
  fun h ↦ endpointJumpFun_not_continuousWithinAt_left hab hcont h.continuousWithinAt

/-- `endpointJumpFun a b f₀` is discontinuous at `b`. -/
theorem endpointJumpFun_not_continuousAt_right {a b : ℝ} {f₀ : ℝ → ℝ}
    (hab : a < b) (hcont : ContinuousOn f₀ (Set.Icc a b)) :
    ¬ ContinuousAt (endpointJumpFun a b f₀) b :=
  fun h ↦ endpointJumpFun_not_continuousWithinAt_right hab hcont h.continuousWithinAt

/-- Given any continuous `γ`-strongly quasiconvex function `f₀` on `Set.Icc a b` with `a < b`,
the modified function `endpointJumpFun a b f₀` is `γ`-strongly quasiconvex on `Set.Icc a b`,
continuous on `Set.Ioo a b`, and discontinuous within `Set.Icc a b` at both `a` and `b`. -/
theorem endpointJumpFun_remark {a b γ : ℝ} {f₀ : ℝ → ℝ} (hab : a < b)
    (hcont : ContinuousOn f₀ (Set.Icc a b))
    (hsqc : StrongQuasiconvexOn (Set.Icc a b) γ f₀) :
    StrongQuasiconvexOn (Set.Icc a b) γ (endpointJumpFun a b f₀) ∧
      ContinuousOn (endpointJumpFun a b f₀) (Set.Ioo a b) ∧
      ¬ ContinuousWithinAt (endpointJumpFun a b f₀) (Set.Icc a b) a ∧
      ¬ ContinuousWithinAt (endpointJumpFun a b f₀) (Set.Icc a b) b :=
  ⟨endpointJumpFun_strongQuasiconvexOn hcont hsqc,
    endpointJumpFun_continuousOn_Ioo hcont,
    endpointJumpFun_not_continuousWithinAt_left hab hcont,
    endpointJumpFun_not_continuousWithinAt_right hab hcont⟩

/-- For any `a < b`, there exists a strongly quasiconvex function on `Set.Icc a b` that is
continuous on `Set.Ioo a b` and discontinuous within `Set.Icc a b` at both `a` and `b`. -/
theorem prop1 {a b : ℝ} (hab : a < b) :
    ∃ f : ℝ → ℝ, ∃ γ > 0,
      StrongQuasiconvexOn (Set.Icc a b) γ f ∧
      ContinuousOn f (Set.Ioo a b) ∧
      ¬ ContinuousWithinAt f (Set.Icc a b) a ∧
      ¬ ContinuousWithinAt f (Set.Icc a b) b := by
  let f₀ : ℝ → ℝ := fun x ↦ x ^ 2
  have hcont : ContinuousOn f₀ (Set.Icc a b) := by fun_prop
  have hsqc : StrongQuasiconvexOn (Set.Icc a b) 2 f₀ :=
    strongQuasiconvexOn_sq (Set.Icc a b) (convex_Icc a b)
  exact ⟨endpointJumpFun a b f₀, 2, by norm_num, endpointJumpFun_remark hab hcont hsqc⟩

/-! ### 2. Single Interior Discontinuity on `[0, 1]` -/

/-- Lower semicontinuous single-jump modification of `f₀` at `c`, subtracting `1` on `Set.Iic c`. -/
noncomputable def interiorStepLsc (c : ℝ) (f₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ c then f₀ x - 1 else f₀ x

/-- Definitional expansion of `interiorStepLsc`. -/
theorem interiorStepLsc_def (c : ℝ) (f₀ : ℝ → ℝ) (x : ℝ) :
    interiorStepLsc c f₀ x = if x ≤ c then f₀ x - 1 else f₀ x := rfl

/-- Evaluation of `interiorStepLsc` when `x ≤ c`. -/
@[simp, grind =]
theorem interiorStepLsc_of_le {c x : ℝ} {f₀ : ℝ → ℝ} (hx : x ≤ c) :
    interiorStepLsc c f₀ x = f₀ x - 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Evaluation of `interiorStepLsc` when `c < x`. -/
@[simp, grind =]
theorem interiorStepLsc_of_gt {c x : ℝ} {f₀ : ℝ → ℝ} (hx : c < x) :
    interiorStepLsc c f₀ x = f₀ x :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hx)

/-- If `f₀` is monotone and `γ`-strongly quasiconvex on `Set.Icc 0 1`, then `interiorStepLsc c f₀`
is `γ`-strongly quasiconvex on `Set.Icc 0 1`. -/
theorem interiorStepLsc_strongQuasiconvexOn (c : ℝ) {γ : ℝ} {f₀ : ℝ → ℝ}
    (hmono : MonotoneOn f₀ (Set.Icc 0 1))
    (hsqc : StrongQuasiconvexOn (Set.Icc 0 1) γ f₀) :
    StrongQuasiconvexOn (Set.Icc 0 1) γ (interiorStepLsc c f₀) := by
  let δ : ℝ → ℝ := fun x ↦ if x ≤ c then -1 else 0
  have hfun : interiorStepLsc c f₀ = fun x ↦ f₀ x + δ x := by
    ext x
    by_cases hx : x ≤ c
    · simp [δ, hx, sub_eq_add_neg]
    · simp [δ, hx, lt_of_not_ge hx]
  have hδ : MonotoneOn δ (Set.Icc 0 1) := by
    intro x _ y _ hxy
    by_cases hx : x ≤ c <;> by_cases hy : y ≤ c <;> simp [δ, hx, hy]
    linarith
  rw [hfun]
  exact strongQuasiconvexOn_add_monotoneOn hsqc hmono hδ

/-- `interiorStepLsc c f₀` is lower semicontinuous on `Set.Icc 0 1` whenever `f₀` is continuous on
`Set.Icc 0 1`. -/
theorem interiorStepLsc_lowerSemicontinuousOn (c : ℝ) {f₀ : ℝ → ℝ}
    (hcont : ContinuousOn f₀ (Set.Icc 0 1)) :
    LowerSemicontinuousOn (interiorStepLsc c f₀) (Set.Icc 0 1) := by
  have hfun : interiorStepLsc c f₀ =
      fun x ↦ f₀ x + Set.indicator (Set.Iic c) (fun _ ↦ (-1 : ℝ)) x := by
    ext x
    by_cases hx : x ≤ c
    · simp [hx, sub_eq_add_neg]
    · simp [hx, lt_of_not_ge hx]
  rw [hfun]
  exact hcont.lowerSemicontinuousOn.add
    (isClosed_Iic.lowerSemicontinuousOn_indicator (by norm_num : (-1 : ℝ) ≤ 0))

/-- `interiorStepLsc c f₀` is continuous on `Set.Icc 0 1 \ {c}` whenever `f₀` is continuous on
`Set.Icc 0 1`. -/
theorem interiorStepLsc_continuousOn_diff (c : ℝ) {f₀ : ℝ → ℝ}
    (hcont : ContinuousOn f₀ (Set.Icc 0 1)) :
    ContinuousOn (interiorStepLsc c f₀) (Set.Icc 0 1 \ {c}) := by
  intro x hx
  have hc : ContinuousWithinAt f₀ (Set.Icc 0 1 \ {c}) x :=
    (hcont x hx.1).mono Set.sdiff_subset
  rcases lt_or_gt_of_ne (fun h ↦ hx.2 h) with hlt | hgt
  · have hev : interiorStepLsc c f₀ =ᶠ[𝓝[Set.Icc 0 1 \ {c}] x] fun y ↦ f₀ y - 1 := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with y hy
      exact interiorStepLsc_of_le (le_of_lt hy)
    exact (hc.sub continuousWithinAt_const).congr_of_eventuallyEq hev
      (interiorStepLsc_of_le (le_of_lt hlt))
  · have hev : interiorStepLsc c f₀ =ᶠ[𝓝[Set.Icc 0 1 \ {c}] x] f₀ := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with y hy
      exact interiorStepLsc_of_gt hy
    exact hc.congr_of_eventuallyEq hev (interiorStepLsc_of_gt hgt)

/-- When `c ∈ Set.Ioo 0 1` and `f₀` is monotone on `Set.Icc 0 1`, `interiorStepLsc c f₀` fails to
be upper semicontinuous within `Set.Icc 0 1` at `c`. -/
theorem interiorStepLsc_not_upperSemicontinuousWithinAt {c : ℝ} {f₀ : ℝ → ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hmono : MonotoneOn f₀ (Set.Icc 0 1)) :
    ¬ UpperSemicontinuousWithinAt (interiorStepLsc c f₀) (Set.Icc 0 1) c := by
  intro husc
  have hev : ∀ᶠ x in 𝓝[Set.Icc 0 1] c, interiorStepLsc c f₀ x < f₀ c - 1 / 2 := by
    apply husc (f₀ c - 1 / 2)
    rw [interiorStepLsc_of_le le_rfl]
    linarith
  obtain ⟨δ, hδ, hx⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let x : ℝ := min 1 (c + δ / 2)
  have hcx : c < x := lt_min hc.2 (by linarith)
  have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hc.1.le hcx.le, min_le_left _ _⟩
  have hx_ball : x ∈ Metric.ball c δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hcx)]
    have hx_le : x ≤ c + δ / 2 := min_le_right _ _
    linarith
  have hlt : interiorStepLsc c f₀ x < f₀ c - 1 / 2 := hx ⟨hx_ball, hx_Icc⟩
  rw [interiorStepLsc_of_gt hcx] at hlt
  have hf_le := hmono (Set.Ioo_subset_Icc_self hc) hx_Icc hcx.le
  linarith

/-- `interiorStepLsc c f₀` is discontinuous within `Set.Icc 0 1` at `c ∈ Set.Ioo 0 1`. -/
theorem interiorStepLsc_not_continuousWithinAt {c : ℝ} {f₀ : ℝ → ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hmono : MonotoneOn f₀ (Set.Icc 0 1)) :
    ¬ ContinuousWithinAt (interiorStepLsc c f₀) (Set.Icc 0 1) c :=
  fun h ↦ interiorStepLsc_not_upperSemicontinuousWithinAt hc hmono
    h.upperSemicontinuousWithinAt

/-- `interiorStepLsc c f₀` is discontinuous at `c ∈ Set.Ioo 0 1`. -/
theorem interiorStepLsc_not_continuousAt {c : ℝ} {f₀ : ℝ → ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hmono : MonotoneOn f₀ (Set.Icc 0 1)) :
    ¬ ContinuousAt (interiorStepLsc c f₀) c :=
  fun h ↦ interiorStepLsc_not_continuousWithinAt hc hmono h.continuousWithinAt

/-- Combined properties of `interiorStepLsc c f₀` for a continuous monotone `γ`-strongly
quasiconvex function `f₀` on `Set.Icc 0 1` and `c ∈ Set.Ioo 0 1`. -/
theorem interiorStepLsc_properties {c γ : ℝ} {f₀ : ℝ → ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hcont : ContinuousOn f₀ (Set.Icc 0 1)) (hmono : MonotoneOn f₀ (Set.Icc 0 1))
    (hsqc : StrongQuasiconvexOn (Set.Icc 0 1) γ f₀) :
    StrongQuasiconvexOn (Set.Icc 0 1) γ (interiorStepLsc c f₀) ∧
      LowerSemicontinuousOn (interiorStepLsc c f₀) (Set.Icc 0 1) ∧
      ContinuousOn (interiorStepLsc c f₀) (Set.Icc 0 1 \ {c}) ∧
      ¬ UpperSemicontinuousWithinAt (interiorStepLsc c f₀) (Set.Icc 0 1) c ∧
      ¬ ContinuousWithinAt (interiorStepLsc c f₀) (Set.Icc 0 1) c :=
  ⟨interiorStepLsc_strongQuasiconvexOn c hmono hsqc,
    interiorStepLsc_lowerSemicontinuousOn c hcont,
    interiorStepLsc_continuousOn_diff c hcont,
    interiorStepLsc_not_upperSemicontinuousWithinAt hc hmono,
    interiorStepLsc_not_continuousWithinAt hc hmono⟩

/-- Upper semicontinuous single-jump modification of `f₀` at `c`, subtracting `1` on `Set.Iio c`. -/
noncomputable def interiorStepUsc (c : ℝ) (f₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < c then f₀ x - 1 else f₀ x

/-- Definitional expansion of `interiorStepUsc`. -/
theorem interiorStepUsc_def (c : ℝ) (f₀ : ℝ → ℝ) (x : ℝ) :
    interiorStepUsc c f₀ x = if x < c then f₀ x - 1 else f₀ x := rfl

/-- Evaluation of `interiorStepUsc` when `x < c`. -/
@[simp, grind =]
theorem interiorStepUsc_of_lt {c x : ℝ} {f₀ : ℝ → ℝ} (hx : x < c) :
    interiorStepUsc c f₀ x = f₀ x - 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Evaluation of `interiorStepUsc` when `c ≤ x`. -/
@[simp, grind =]
theorem interiorStepUsc_of_ge {c x : ℝ} {f₀ : ℝ → ℝ} (hx : c ≤ x) :
    interiorStepUsc c f₀ x = f₀ x :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge hx)

/-- If `f₀` is monotone and `γ`-strongly quasiconvex on `Set.Icc 0 1`, then `interiorStepUsc c f₀`
is `γ`-strongly quasiconvex on `Set.Icc 0 1`. -/
theorem interiorStepUsc_strongQuasiconvexOn (c : ℝ) {γ : ℝ} {f₀ : ℝ → ℝ}
    (hmono : MonotoneOn f₀ (Set.Icc 0 1))
    (hsqc : StrongQuasiconvexOn (Set.Icc 0 1) γ f₀) :
    StrongQuasiconvexOn (Set.Icc 0 1) γ (interiorStepUsc c f₀) := by
  let δ : ℝ → ℝ := fun x ↦ if x < c then -1 else 0
  have hfun : interiorStepUsc c f₀ = fun x ↦ f₀ x + δ x := by
    ext x
    by_cases hx : x < c
    · simp [δ, hx, sub_eq_add_neg]
    · simp [δ, hx, le_of_not_gt hx]
  have hδ : MonotoneOn δ (Set.Icc 0 1) := by
    intro x _ y _ hxy
    by_cases hx : x < c <;> by_cases hy : y < c <;> simp [δ, hx, hy]
    linarith
  rw [hfun]
  exact strongQuasiconvexOn_add_monotoneOn hsqc hmono hδ

/-- `interiorStepUsc c f₀` is upper semicontinuous on `Set.Icc 0 1` whenever `f₀` is continuous on
`Set.Icc 0 1`. -/
theorem interiorStepUsc_upperSemicontinuousOn (c : ℝ) {f₀ : ℝ → ℝ}
    (hcont : ContinuousOn f₀ (Set.Icc 0 1)) :
    UpperSemicontinuousOn (interiorStepUsc c f₀) (Set.Icc 0 1) := by
  have hfun : interiorStepUsc c f₀ =
      fun x ↦ f₀ x + Set.indicator (Set.Iio c) (fun _ ↦ (-1 : ℝ)) x := by
    ext x
    by_cases hx : x < c
    · simp [hx, sub_eq_add_neg]
    · simp [hx, le_of_not_gt hx]
  rw [hfun]
  exact hcont.upperSemicontinuousOn.add
    (isOpen_Iio.upperSemicontinuousOn_indicator (by norm_num : (-1 : ℝ) ≤ 0))

/-- `interiorStepUsc c f₀` is continuous on `Set.Icc 0 1 \ {c}` whenever `f₀` is continuous on
`Set.Icc 0 1`. -/
theorem interiorStepUsc_continuousOn_diff (c : ℝ) {f₀ : ℝ → ℝ}
    (hcont : ContinuousOn f₀ (Set.Icc 0 1)) :
    ContinuousOn (interiorStepUsc c f₀) (Set.Icc 0 1 \ {c}) := by
  intro x hx
  have hc : ContinuousWithinAt f₀ (Set.Icc 0 1 \ {c}) x :=
    (hcont x hx.1).mono Set.sdiff_subset
  rcases lt_or_gt_of_ne (fun h ↦ hx.2 h) with hlt | hgt
  · have hev : interiorStepUsc c f₀ =ᶠ[𝓝[Set.Icc 0 1 \ {c}] x] fun y ↦ f₀ y - 1 := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with y hy
      exact interiorStepUsc_of_lt hy
    exact (hc.sub continuousWithinAt_const).congr_of_eventuallyEq hev (interiorStepUsc_of_lt hlt)
  · have hev : interiorStepUsc c f₀ =ᶠ[𝓝[Set.Icc 0 1 \ {c}] x] f₀ := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with y hy
      exact interiorStepUsc_of_ge (le_of_lt hy)
    exact hc.congr_of_eventuallyEq hev (interiorStepUsc_of_ge (le_of_lt hgt))

/-- When `c ∈ Set.Ioo 0 1` and `f₀` is monotone on `Set.Icc 0 1`, `interiorStepUsc c f₀` fails to
be lower semicontinuous within `Set.Icc 0 1` at `c`. -/
theorem interiorStepUsc_not_lowerSemicontinuousWithinAt {c : ℝ} {f₀ : ℝ → ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hmono : MonotoneOn f₀ (Set.Icc 0 1)) :
    ¬ LowerSemicontinuousWithinAt (interiorStepUsc c f₀) (Set.Icc 0 1) c := by
  intro hlsc
  have hev : ∀ᶠ x in 𝓝[Set.Icc 0 1] c, f₀ c - 1 / 2 < interiorStepUsc c f₀ x := by
    apply hlsc (f₀ c - 1 / 2)
    rw [interiorStepUsc_of_ge le_rfl]
    linarith
  obtain ⟨δ, hδ, hx⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let x : ℝ := max 0 (c - δ / 2)
  have hxc : x < c := max_lt hc.1 (by linarith)
  have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, le_trans hxc.le hc.2.le⟩
  have hx_ball : x ∈ Metric.ball c δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hxc)]
    have hx_ge : c - δ / 2 ≤ x := le_max_right _ _
    linarith
  have hlt : f₀ c - 1 / 2 < interiorStepUsc c f₀ x := hx ⟨hx_ball, hx_Icc⟩
  rw [interiorStepUsc_of_lt hxc] at hlt
  have hf_le := hmono hx_Icc (Set.Ioo_subset_Icc_self hc) hxc.le
  linarith

/-- `interiorStepUsc c f₀` is discontinuous within `Set.Icc 0 1` at `c ∈ Set.Ioo 0 1`. -/
theorem interiorStepUsc_not_continuousWithinAt {c : ℝ} {f₀ : ℝ → ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hmono : MonotoneOn f₀ (Set.Icc 0 1)) :
    ¬ ContinuousWithinAt (interiorStepUsc c f₀) (Set.Icc 0 1) c :=
  fun h ↦ interiorStepUsc_not_lowerSemicontinuousWithinAt hc hmono
    h.lowerSemicontinuousWithinAt

/-- `interiorStepUsc c f₀` is discontinuous at `c ∈ Set.Ioo 0 1`. -/
theorem interiorStepUsc_not_continuousAt {c : ℝ} {f₀ : ℝ → ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hmono : MonotoneOn f₀ (Set.Icc 0 1)) :
    ¬ ContinuousAt (interiorStepUsc c f₀) c :=
  fun h ↦ interiorStepUsc_not_continuousWithinAt hc hmono h.continuousWithinAt

/-- Combined properties of `interiorStepUsc c f₀` for a continuous monotone `γ`-strongly
quasiconvex function `f₀` on `Set.Icc 0 1` and `c ∈ Set.Ioo 0 1`. -/
theorem interiorStepUsc_properties {c γ : ℝ} {f₀ : ℝ → ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hcont : ContinuousOn f₀ (Set.Icc 0 1)) (hmono : MonotoneOn f₀ (Set.Icc 0 1))
    (hsqc : StrongQuasiconvexOn (Set.Icc 0 1) γ f₀) :
    StrongQuasiconvexOn (Set.Icc 0 1) γ (interiorStepUsc c f₀) ∧
      UpperSemicontinuousOn (interiorStepUsc c f₀) (Set.Icc 0 1) ∧
      ContinuousOn (interiorStepUsc c f₀) (Set.Icc 0 1 \ {c}) ∧
      ¬ LowerSemicontinuousWithinAt (interiorStepUsc c f₀) (Set.Icc 0 1) c ∧
      ¬ ContinuousWithinAt (interiorStepUsc c f₀) (Set.Icc 0 1) c :=
  ⟨interiorStepUsc_strongQuasiconvexOn c hmono hsqc,
    interiorStepUsc_upperSemicontinuousOn c hcont,
    interiorStepUsc_continuousOn_diff c hcont,
    interiorStepUsc_not_lowerSemicontinuousWithinAt hc hmono,
    interiorStepUsc_not_continuousWithinAt hc hmono⟩

/-- There exists a strongly quasiconvex function on `Set.Icc 0 1` that is lower semicontinuous on
`Set.Icc 0 1` and discontinuous at a point in `interior (Set.Icc (0 : ℝ) 1)`. -/
theorem prop2 :
    ∃ f : ℝ → ℝ, ∃ γ > 0,
      StrongQuasiconvexOn (Set.Icc 0 1) γ f ∧
      ∃ c ∈ interior (Set.Icc (0 : ℝ) 1),
        LowerSemicontinuousOn f (Set.Icc 0 1) ∧
        ¬ ContinuousWithinAt f (Set.Icc 0 1) c := by
  let f₀ : ℝ → ℝ := fun x ↦ x ^ 2
  have hc : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hcont : ContinuousOn f₀ (Set.Icc 0 1) := by fun_prop
  have hsqc : StrongQuasiconvexOn (Set.Icc 0 1) 2 f₀ :=
    strongQuasiconvexOn_sq (Set.Icc 0 1) (convex_Icc 0 1)
  have hprop := interiorStepLsc_properties hc hcont monotoneOn_sq_Icc_zero_one hsqc
  refine ⟨interiorStepLsc (1 / 2) f₀, 2, by norm_num, hprop.1, 1 / 2, ?_, hprop.2.1, hprop.2.2.2.2⟩
  rw [interior_Icc]
  exact hc

/-- Upper semicontinuous witness for an interior discontinuity of a strongly quasiconvex function on
`Set.Icc 0 1`. -/
theorem prop2_usc :
    ∃ f : ℝ → ℝ, ∃ γ > 0,
      StrongQuasiconvexOn (Set.Icc 0 1) γ f ∧
      ∃ c ∈ interior (Set.Icc (0 : ℝ) 1),
        UpperSemicontinuousOn f (Set.Icc 0 1) ∧
        ¬ ContinuousWithinAt f (Set.Icc 0 1) c := by
  let f₀ : ℝ → ℝ := fun x ↦ x ^ 2
  have hc : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hcont : ContinuousOn f₀ (Set.Icc 0 1) := by fun_prop
  have hsqc : StrongQuasiconvexOn (Set.Icc 0 1) 2 f₀ :=
    strongQuasiconvexOn_sq (Set.Icc 0 1) (convex_Icc 0 1)
  have hprop := interiorStepUsc_properties hc hcont monotoneOn_sq_Icc_zero_one hsqc
  refine ⟨interiorStepUsc (1 / 2) f₀, 2, by norm_num, hprop.1, 1 / 2, ?_, hprop.2.1, hprop.2.2.2.2⟩
  rw [interior_Icc]
  exact hc

/-! ### 3. Infinitely Many Interior Discontinuities on `[0, 1]` -/

/-- Dyadic step shift taking `-1` for `x ≤ 0` and `-1 + 2 ^ (-(k - 1))` on
`Set.Ioc ((k + 1 : ℝ)⁻¹) (k : ℝ)⁻¹` for `k ≥ 1`. -/
noncomputable def stepShift (x : ℝ) : ℝ :=
  if x ≤ 0 then -1 else -1 + (2 : ℝ)⁻¹ ^ (Nat.floor x⁻¹ - 1)

/-- Definitional expansion of `stepShift`. -/
theorem stepShift_def (x : ℝ) :
    stepShift x = if x ≤ 0 then -1 else -1 + (2 : ℝ)⁻¹ ^ (Nat.floor x⁻¹ - 1) := rfl

/-- Evaluation of `stepShift` for `x ≤ 0`. -/
@[simp, grind =]
theorem stepShift_of_nonpos {x : ℝ} (hx : x ≤ 0) : stepShift x = -1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Evaluation of `stepShift` for `0 < x`. -/
@[simp, grind =]
theorem stepShift_of_pos {x : ℝ} (hx : 0 < x) :
    stepShift x = -1 + (2 : ℝ)⁻¹ ^ (Nat.floor x⁻¹ - 1) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hx)

private lemma stepShift_ge_neg_one (x : ℝ) : -1 ≤ stepShift x := by
  by_cases hx : x ≤ 0
  · rw [stepShift_of_nonpos hx]
  · rw [stepShift_of_pos (lt_of_not_ge hx)]
    have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (Nat.floor x⁻¹ - 1) := by positivity
    linarith

/-- On `Set.Ioc ((k : ℝ) + 1)⁻¹ (k : ℝ)⁻¹` with `1 ≤ k`, `stepShift` equals
`-1 + (2 : ℝ)⁻¹ ^ (k - 1)`. -/
theorem stepShift_eq_of_mem_Ioc {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Ioc ((k : ℝ) + 1)⁻¹ (k : ℝ)⁻¹) :
    stepShift x = -1 + (2 : ℝ)⁻¹ ^ (k - 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hx_pos : 0 < x := lt_trans (inv_pos.mpr hk1_pos) hx.1
  have hlow : (k : ℝ) ≤ x⁻¹ := by
    simpa [inv_inv] using inv_anti₀ hx_pos hx.2
  have hhigh : x⁻¹ < (k : ℝ) + 1 := by
    simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hk1_pos) hx.1
  have hfloor : Nat.floor x⁻¹ = k :=
    (Nat.floor_eq_iff (inv_nonneg.mpr hx_pos.le)).mpr ⟨hlow, hhigh⟩
  rw [stepShift_of_pos hx_pos, hfloor]

/-- `stepShift` is globally monotone on `ℝ`. -/
theorem stepShift_monotone : Monotone stepShift := by
  intro x y hxy
  by_cases hx : x ≤ 0
  · rw [stepShift_of_nonpos hx]
    exact stepShift_ge_neg_one y
  · have hx_pos : 0 < x := lt_of_not_ge hx
    have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
    have hinv : y⁻¹ ≤ x⁻¹ := inv_anti₀ hx_pos hxy
    have hfloor : Nat.floor y⁻¹ ≤ Nat.floor x⁻¹ := Nat.floor_mono hinv
    have hpow : (2 : ℝ)⁻¹ ^ (Nat.floor x⁻¹ - 1) ≤ (2 : ℝ)⁻¹ ^ (Nat.floor y⁻¹ - 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_right hfloor 1)
    rw [stepShift_of_pos hx_pos, stepShift_of_pos hy_pos]
    linarith

/-- `stepShift` is globally lower semicontinuous on `ℝ`. -/
theorem stepShift_lowerSemicontinuous : LowerSemicontinuous stepShift := by
  intro x₀ b hb
  by_cases hx₀ : x₀ ≤ 0
  · rw [stepShift_of_nonpos hx₀] at hb
    exact Filter.Eventually.of_forall fun x ↦ hb.trans_le (stepShift_ge_neg_one x)
  · have hx₀_pos : 0 < x₀ := lt_of_not_ge hx₀
    let k : ℕ := Nat.floor x₀⁻¹
    have hlt : x₀⁻¹ < (k : ℝ) + 1 := Nat.lt_floor_add_one x₀⁻¹
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hinv_lt : ((k : ℝ) + 1)⁻¹ < x₀ := by
      simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hx₀_pos) hlt
    filter_upwards [Ioi_mem_nhds hinv_lt] with x hx
    have hx_pos : 0 < x := lt_trans (inv_pos.mpr hk1_pos) hx
    have hx_inv_lt : x⁻¹ < (k : ℝ) + 1 := by
      simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hk1_pos) hx
    have hfloor_lt : Nat.floor x⁻¹ < k + 1 :=
      (Nat.floor_lt (inv_nonneg.mpr hx_pos.le)).mpr (by exact_mod_cast hx_inv_lt)
    have hfloor_le : Nat.floor x⁻¹ ≤ k := Nat.lt_succ_iff.mp hfloor_lt
    have hpow : (2 : ℝ)⁻¹ ^ (k - 1) ≤ (2 : ℝ)⁻¹ ^ (Nat.floor x⁻¹ - 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_right hfloor_le 1)
    rw [stepShift_of_pos hx₀_pos] at hb
    rw [stepShift_of_pos hx_pos]
    dsimp only [k] at hpow
    linarith

/-- Infinitely-many-discontinuities modification of `f₀` on `[0, 1]`, given by `f₀ + stepShift`. -/
noncomputable def infDiscFun (f₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  f₀ x + stepShift x

/-- Definitional expansion of `infDiscFun`. -/
theorem infDiscFun_def (f₀ : ℝ → ℝ) (x : ℝ) :
    infDiscFun f₀ x = f₀ x + stepShift x := rfl

/-- Evaluation of `infDiscFun`. -/
@[simp, grind =]
theorem infDiscFun_apply (f₀ : ℝ → ℝ) (x : ℝ) :
    infDiscFun f₀ x = f₀ x + stepShift x := rfl

/-- Value of `infDiscFun f₀` at `0`. -/
theorem infDiscFun_zero (f₀ : ℝ → ℝ) : infDiscFun f₀ 0 = f₀ 0 - 1 := by
  simp [sub_eq_add_neg]

/-- Evaluation of `infDiscFun f₀` on `Set.Ioc ((k : ℝ) + 1)⁻¹ (k : ℝ)⁻¹` for `1 ≤ k`. -/
theorem infDiscFun_eq_of_mem_Ioc {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (f₀ : ℝ → ℝ)
    (hx : x ∈ Set.Ioc ((k : ℝ) + 1)⁻¹ (k : ℝ)⁻¹) :
    infDiscFun f₀ x = f₀ x - 1 + (2 : ℝ)⁻¹ ^ (k - 1) := by
  rw [infDiscFun_apply, stepShift_eq_of_mem_Ioc hk hx]
  ring

/-- If `f₀` is monotone and `γ`-strongly quasiconvex on `Set.Icc 0 1`, then `infDiscFun f₀` is
`γ`-strongly quasiconvex on `Set.Icc 0 1`. -/
theorem infDiscFun_strongQuasiconvexOn {γ : ℝ} {f₀ : ℝ → ℝ}
    (hmono : MonotoneOn f₀ (Set.Icc 0 1))
    (hsqc : StrongQuasiconvexOn (Set.Icc 0 1) γ f₀) :
    StrongQuasiconvexOn (Set.Icc 0 1) γ (infDiscFun f₀) :=
  strongQuasiconvexOn_add_monotoneOn hsqc hmono (stepShift_monotone.monotoneOn _)

/-- `infDiscFun f₀` is lower semicontinuous on `Set.Icc 0 1` whenever `f₀` is continuous on
`Set.Icc 0 1`. -/
theorem infDiscFun_lsc {f₀ : ℝ → ℝ} (hcont : ContinuousOn f₀ (Set.Icc 0 1)) :
    LowerSemicontinuousOn (infDiscFun f₀) (Set.Icc 0 1) :=
  hcont.lowerSemicontinuousOn.add (stepShift_lowerSemicontinuous.lowerSemicontinuousOn _)

/-- For `2 ≤ k` and `f₀` monotone on `Set.Icc 0 1`, `infDiscFun f₀` fails to be upper
semicontinuous within `Set.Icc 0 1` at `(k : ℝ)⁻¹`. -/
theorem infDiscFun_not_upperSemicontinuousWithinAt_of_ge_two {k : ℕ} {f₀ : ℝ → ℝ}
    (hk : 2 ≤ k) (hmono : MonotoneOn f₀ (Set.Icc 0 1)) :
    ¬ UpperSemicontinuousWithinAt (infDiscFun f₀) (Set.Icc 0 1) (k : ℝ)⁻¹ := by
  intro husc
  let x₀ : ℝ := (k : ℝ)⁻¹
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_le : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hk1_le : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
  have hx₀_Icc : x₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hk_pos.le, inv_le_one_of_one_le₀ hk_le⟩
  have hx₀_mem_Ioc : x₀ ∈ Set.Ioc ((k : ℝ) + 1)⁻¹ (k : ℝ)⁻¹ :=
    ⟨inv_strictAnti₀ hk_pos (by linarith), le_rfl⟩
  have hstep_x₀ : stepShift x₀ = -1 + (2 : ℝ)⁻¹ ^ (k - 1) :=
    stepShift_eq_of_mem_Ioc (by omega) hx₀_mem_Ioc
  have hx₀_lt_prev : x₀ < ((k - 1 : ℕ) : ℝ)⁻¹ := by
    have hcast : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : k - 1 < k)
    exact inv_strictAnti₀ hk1_pos hcast
  have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := pow_pos (by norm_num) k
  have hev : ∀ᶠ x in 𝓝[Set.Icc 0 1] x₀,
      infDiscFun f₀ x < infDiscFun f₀ x₀ + (2 : ℝ)⁻¹ ^ k :=
    husc _ (lt_add_of_pos_right _ hpow_pos)
  obtain ⟨δ, hδ, hx⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let x : ℝ := min ((k - 1 : ℕ) : ℝ)⁻¹ (x₀ + δ / 2)
  have hx₀_lt_x : x₀ < x := lt_min hx₀_lt_prev (by linarith)
  have hx_le_prev : x ≤ ((k - 1 : ℕ) : ℝ)⁻¹ := min_le_left _ _
  have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans hx₀_Icc.1 hx₀_lt_x.le, le_trans hx_le_prev (inv_le_one_of_one_le₀ hk1_le)⟩
  have hx_ball : x ∈ Metric.ball x₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx₀_lt_x)]
    have hx_le : x ≤ x₀ + δ / 2 := min_le_right _ _
    linarith
  have hcast_succ : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    exact_mod_cast (by omega : k - 1 + 1 = k)
  have hx_mem_Ioc : x ∈ Set.Ioc (((k - 1 : ℕ) : ℝ) + 1)⁻¹ ((k - 1 : ℕ) : ℝ)⁻¹ := by
    rw [hcast_succ]
    exact ⟨hx₀_lt_x, hx_le_prev⟩
  have hstep_x : stepShift x = -1 + (2 : ℝ)⁻¹ ^ (k - 1 - 1) :=
    stepShift_eq_of_mem_Ioc (by omega) hx_mem_Ioc
  have hlt : infDiscFun f₀ x < infDiscFun f₀ x₀ + (2 : ℝ)⁻¹ ^ k := hx ⟨hx_ball, hx_Icc⟩
  have hf_le : f₀ x₀ ≤ f₀ x := hmono hx₀_Icc hx_Icc hx₀_lt_x.le
  have hexp1 : k - 1 = (k - 1 - 1) + 1 := by omega
  have hexp2 : k = (k - 1) + 1 := by omega
  have hpow1 : (2 : ℝ)⁻¹ ^ (k - 1) = (2 : ℝ)⁻¹ ^ (k - 1 - 1) * (2 : ℝ)⁻¹ := by
    conv_lhs => rw [hexp1, pow_succ]
  have hpow2 : (2 : ℝ)⁻¹ ^ k = (2 : ℝ)⁻¹ ^ (k - 1) * (2 : ℝ)⁻¹ := by
    conv_lhs => rw [hexp2, pow_succ]
  rw [infDiscFun_apply, infDiscFun_apply, hstep_x, hstep_x₀] at hlt
  linarith

/-- For `2 ≤ k` and `f₀` monotone on `Set.Icc 0 1`, `infDiscFun f₀` is discontinuous within
`Set.Icc 0 1` at `(k : ℝ)⁻¹`. -/
theorem infDiscFun_not_continuousWithinAt_of_ge_two {k : ℕ} {f₀ : ℝ → ℝ}
    (hk : 2 ≤ k) (hmono : MonotoneOn f₀ (Set.Icc 0 1)) :
    ¬ ContinuousWithinAt (infDiscFun f₀) (Set.Icc 0 1) (k : ℝ)⁻¹ :=
  fun h ↦ infDiscFun_not_upperSemicontinuousWithinAt_of_ge_two hk hmono
    h.upperSemicontinuousWithinAt

/-- For `2 ≤ k` and `f₀` monotone on `Set.Icc 0 1`, `infDiscFun f₀` is discontinuous at
`(k : ℝ)⁻¹`. -/
theorem infDiscFun_not_continuousAt_of_ge_two {k : ℕ} {f₀ : ℝ → ℝ}
    (hk : 2 ≤ k) (hmono : MonotoneOn f₀ (Set.Icc 0 1)) :
    ¬ ContinuousAt (infDiscFun f₀) (k : ℝ)⁻¹ :=
  fun h ↦ infDiscFun_not_continuousWithinAt_of_ge_two hk hmono h.continuousWithinAt

/-- For any monotone `f₀` on `Set.Icc 0 1`, `infDiscFun f₀` has infinitely many points of
discontinuity (within `Set.Icc 0 1`) in `interior (Set.Icc (0 : ℝ) 1)`. -/
theorem infDiscFun_infinite_discontinuities_within {f₀ : ℝ → ℝ}
    (hmono : MonotoneOn f₀ (Set.Icc 0 1)) :
    Set.Infinite {x ∈ interior (Set.Icc (0 : ℝ) 1) |
      ¬ ContinuousWithinAt (infDiscFun f₀) (Set.Icc 0 1) x} := by
  let g : ℕ → ℝ := fun n ↦ ((n + 2 : ℕ) : ℝ)⁻¹
  have hg_inj : Function.Injective g := by
    intro m n hmn
    have hcast : ((m + 2 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := inv_inj.mp hmn
    exact Nat.add_right_cancel (Nat.cast_inj.mp hcast)
  refine Set.infinite_of_injective_forall_mem hg_inj fun n ↦ ?_
  have hmem : g n ∈ interior (Set.Icc (0 : ℝ) 1) := by
    rw [interior_Icc]
    have h1 : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
    exact ⟨inv_pos.mpr (by positivity), inv_lt_one_of_one_lt₀ h1⟩
  exact ⟨hmem, infDiscFun_not_continuousWithinAt_of_ge_two (by omega : 2 ≤ n + 2) hmono⟩

/-- For any monotone `f₀` on `Set.Icc 0 1`, `infDiscFun f₀` has infinitely many points of
discontinuity in `interior (Set.Icc (0 : ℝ) 1)`. -/
theorem infDiscFun_infinite_discontinuities {f₀ : ℝ → ℝ}
    (hmono : MonotoneOn f₀ (Set.Icc 0 1)) :
    Set.Infinite {x ∈ interior (Set.Icc (0 : ℝ) 1) | ¬ ContinuousAt (infDiscFun f₀) x} := by
  refine (infDiscFun_infinite_discontinuities_within hmono).mono fun x hx ↦ ?_
  refine ⟨hx.1, fun hcont ↦ hx.2 ?_⟩
  rw [interior_Icc] at hx
  exact (continuousWithinAt_Icc_iff_continuousAt_of_mem_Ioo hx.1).mpr hcont

/-- There exists a strongly quasiconvex function on `Set.Icc 0 1` that is lower semicontinuous on
`Set.Icc 0 1` and discontinuous at infinitely many points in `interior (Set.Icc (0 : ℝ) 1)`. -/
theorem prop3 :
    ∃ f : ℝ → ℝ, ∃ γ > 0,
      StrongQuasiconvexOn (Set.Icc 0 1) γ f ∧
      LowerSemicontinuousOn f (Set.Icc 0 1) ∧
      Set.Infinite {x ∈ interior (Set.Icc (0 : ℝ) 1) |
        ¬ ContinuousWithinAt f (Set.Icc 0 1) x} := by
  let f₀ : ℝ → ℝ := fun x ↦ x ^ 2
  have hcont : ContinuousOn f₀ (Set.Icc 0 1) := by fun_prop
  have hsqc : StrongQuasiconvexOn (Set.Icc 0 1) 2 f₀ :=
    strongQuasiconvexOn_sq (Set.Icc 0 1) (convex_Icc 0 1)
  exact ⟨infDiscFun f₀, 2, by norm_num,
    infDiscFun_strongQuasiconvexOn monotoneOn_sq_Icc_zero_one hsqc,
    infDiscFun_lsc hcont,
    infDiscFun_infinite_discontinuities_within monotoneOn_sq_Icc_zero_one⟩

end Papers.arxiv_2512_03934
