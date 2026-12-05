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
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_21580/README.md.
-/

public import PaperLib.Analysis.Convex.StrongQuasiconvex

/-!
# Zeroth-Order Characterizations and Quadratic Growth of Strongly Quasiconvex Functions

This module formalizes the zeroth-order segment characterization, non-semicontinuous applicability
witness, and sharpened quadratic growth bound for strongly quasiconvex functions on convex subsets
of real normed spaces from Nicolas Hadjisavvas and Felipe Lara, *Characterizations of Strongly
Quasiconvex Functions* (`arXiv:2509.21580v1`, CC0 1.0 public-domain dedication), in Lean with
standard axioms.

Given a function `h : X → ℝ` on a convex subset `C` of an arbitrary real normed space `X` that is
`γ`-strongly quasiconvex with `γ > 0`, partitioning `[z, y]` into `n` equal subsegments and passing
to the limit `n → ∞` yields the zeroth-order inequality
`h (x + t • (y - x)) ≤ h y - γ / 4 * (1 - t ^ 2) * ‖y - x‖ ^ 2` for every `x, y ∈ C` and
`0 < t ≤ 1` with `h x ≤ h (x + t • (y - x))`, without any continuity or semicontinuity hypothesis
on `h`. Conversely, when `h` is continuous along closed segments in `C`, the same implication
implies `(γ / 2)`-strong quasiconvexity on `C` (handling the case where `x + t • (y - x)` itself
attains the minimum of `h` on `[x, y]` by right-continuity along `(t, 1)`). Specializing the
forward implication to a global minimizer `x₀` of `h` on `C` and sending `t → 0⁺` improves the
quadratic growth constant from `γ / 8` to `γ / 4`.

## Main declarations

* `norm_sq_sub_segment_norm_sq`: algebraic norm-difference identity
  `(1 - t ^ 2) * ‖y - x‖ ^ 2 = ‖y - x‖ ^ 2 - ‖x + t • (y - x) - x‖ ^ 2` along affine lines.
* `StrongQuasiconvexOn.le_sub_of_le_on_segment`,
  `StrongQuasiconvexOn.le_sub_norm_sq_diff_of_le_on_segment`: necessary zeroth-order segment
  decrease inequalities for `γ`-strongly quasiconvex functions with `γ > 0` and zero regularity
  assumptions.
* `strongQuasiconvexOn_half_of_le_sub_on_segment`,
  `strongQuasiconvexOn_half_of_le_sub_norm_sq_diff_on_segment`: converse zeroth-order sufficiency
  yielding `StrongQuasiconvexOn C (γ / 2) h` for segment-continuous functions.
* `jumpStrongQuasiconvex`, `jumpStrongQuasiconvex_def`, `jumpStrongQuasiconvex_zero`,
  `jumpStrongQuasiconvex_of_ne_zero`, `strongQuasiconvexOn_jumpStrongQuasiconvex`,
  `not_lowerSemicontinuousWithinAt_jumpStrongQuasiconvex`,
  `not_lowerSemicontinuousOn_jumpStrongQuasiconvex`,
  `strongQuasiconvexOn_jumpStrongQuasiconvex_and_not_lowerSemicontinuousOn`,
  `isMinOn_jumpStrongQuasiconvex`: concrete `2`-strongly quasiconvex witness on `Set.Icc 0 1` with
  a boundary jump at `0` that fails lower semicontinuity at `0`.
* `StrongQuasiconvexOn.add_quarter_mul_norm_sq_le_of_isMinOn`,
  `StrongQuasiconvexOn.lt_of_isMinOn_of_ne`: sharpened `γ / 4` quadratic growth bound and strict
  minimizer separation on `C` without lower semicontinuity.

## Source correspondence

* `Had-Lara-2025.tex` (`arXiv:2509.21580v1`):
  - Section 2, `\eqref{r:str-qcx}` and `\eqref{r:new-form}`: imported via
    `strongQuasiconvexOn_iff` and `strongQuasiconvexOn_iff_segment` from
    `PaperLib.Analysis.Convex.StrongQuasiconvex`.
  - Section 3, Theorem 4 (`\label{Th:Charact1}`, `\eqref{no-integral}`, `\eqref{no-integral1}`):
    `norm_sq_sub_segment_norm_sq`, `StrongQuasiconvexOn.le_sub_of_le_on_segment`,
    `StrongQuasiconvexOn.le_sub_norm_sq_diff_of_le_on_segment`,
    `strongQuasiconvexOn_half_of_le_sub_on_segment`,
    `strongQuasiconvexOn_half_of_le_sub_norm_sq_diff_on_segment`.
  - Section 3, Remark 5: `jumpStrongQuasiconvex`,
    `strongQuasiconvexOn_jumpStrongQuasiconvex_and_not_lowerSemicontinuousOn`,
    `isMinOn_jumpStrongQuasiconvex`.
  - Section 3, Corollary 9 (`\label{strong_min}`, `\eqref{qgp:improve}`):
    `StrongQuasiconvexOn.add_quarter_mul_norm_sq_le_of_isMinOn`,
    `StrongQuasiconvexOn.lt_of_isMinOn_of_ne`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_21580

open Filter Set
open scoped Topology

/-! ### 1. Segment Norm-Square Identity -/

section SegmentNormIdentity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Along any affine line through `x` and `y` in a real normed space, `(1 - t ^ 2) * ‖y - x‖ ^ 2`
equals the difference of squared distances `‖y - x‖ ^ 2 - ‖x + t • (y - x) - x‖ ^ 2` for every
scalar `t : ℝ`. -/
theorem norm_sq_sub_segment_norm_sq {x y : X} {t : ℝ} :
    (1 - t ^ 2) * ‖y - x‖ ^ 2 = ‖y - x‖ ^ 2 - ‖x + t • (y - x) - x‖ ^ 2 := by
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

end SegmentNormIdentity

/-! ### 2. Necessary Zeroth-Order Condition Without Semicontinuity -/

section NecessaryCondition

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma two_mul_sum_range_cast (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    linarith

private lemma strictQuasiconvexOn_lt_right_of_le {C : Set X} {h : X → ℝ}
    (hs : StrictQuasiconvexOn ℝ C h) {u v : X} (hu : u ∈ C) (hv : v ∈ C) (huv : u ≠ v)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hum : h u ≤ h (a • u + b • v)) :
    h (a • u + b • v) < h v := by
  have hlt := hs.2 hu hv huv ha hb hab
  rcases le_total (h u) (h v) with hle | hle
  · rwa [max_eq_right hle] at hlt
  · rw [max_eq_left hle] at hlt
    exact False.elim (not_lt_of_ge hum hlt)

private lemma le_sub_add_inv_nat_of_strongQuasiconvexOn {C : Set X} {γ : ℝ} {h : X → ℝ}
    (hh : StrongQuasiconvexOn C γ h) (hγ : 0 < γ) {x y : X} (hx : x ∈ C) (hy : y ∈ C)
    (hxy : x ≠ y) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hxz : h x ≤ h (x + t • (y - x)))
    (m : ℕ) :
    h (x + t • (y - x)) + γ / 4 * (1 - t ^ 2) * ‖y - x‖ ^ 2 -
        (γ / 4 * (1 - t) ^ 2 * ‖y - x‖ ^ 2) / ((m + 1 : ℕ) : ℝ) ≤ h y := by
  let n : ℕ := m + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  let δ : ℝ := (1 - t) / (n : ℝ)
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr ht1) hn_pos
  let τ : ℕ → ℝ := fun i ↦ t + (i : ℝ) * δ
  let w : ℕ → X := fun i ↦ x + τ i • (y - x)
  have hτ_pos : ∀ i : ℕ, 0 < τ i := fun i ↦
    add_pos_of_pos_of_nonneg ht0 (mul_nonneg (Nat.cast_nonneg i) hδ_pos.le)
  have hτ_le_one : ∀ i ≤ n, τ i ≤ 1 := by
    intro i hi
    have hi_cast : (i : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hi
    have hmul : (i : ℝ) * δ ≤ 1 - t := by
      calc
        (i : ℝ) * δ ≤ (n : ℝ) * ((1 - t) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hi_cast hδ_pos.le
        _ = 1 - t := mul_div_cancel₀ (1 - t) hn_pos.ne'
    linarith
  have hw_mem : ∀ i ≤ n, w i ∈ C := by
    intro i hi
    refine hh.convex.segment_subset hx hy ?_
    rw [segment_eq_image']
    exact Set.mem_image_of_mem _ ⟨(hτ_pos i).le, hτ_le_one i hi⟩
  have hw_zero : w 0 = x + t • (y - x) := by simp [w, τ]
  have hw_n : w n = y := by
    have hτn : τ n = 1 := by
      dsimp [τ, δ]
      rw [mul_div_cancel₀ (1 - t) hn_pos.ne']
      ring
    simp [w, hτn]
  have hyx_ne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hstrict : StrictQuasiconvexOn ℝ C h := hh.strictQuasiconvexOn hγ
  have hmono : ∀ i < n, h x ≤ h (w i) ∧ h (w i) ≤ h (w (i + 1)) := by
    intro i
    induction i with
    | zero =>
      intro hi0
      have hx_le_w0 : h x ≤ h (w 0) := hw_zero.symm ▸ hxz
      refine ⟨hx_le_w0, ?_⟩
      have hτ1_pos : 0 < τ 1 := hτ_pos 1
      have ha : 0 < δ / τ 1 := div_pos hδ_pos hτ1_pos
      have hb : 0 < t / τ 1 := div_pos ht0 hτ1_pos
      have hab : δ / τ 1 + t / τ 1 = 1 := by
        rw [← add_div, div_eq_iff hτ1_pos.ne']
        dsimp [τ]; push_cast; ring
      have hcomb : (δ / τ 1) • x + (t / τ 1) • w 1 = w 0 := by
        have h1 : δ / τ 1 + t / τ 1 = 1 := hab
        have h2 : t / τ 1 * τ 1 = t := div_mul_cancel₀ t hτ1_pos.ne'
        dsimp [w]
        calc
          (δ / τ 1) • x + (t / τ 1) • (x + τ 1 • (y - x)) =
              (δ / τ 1 + t / τ 1) • x + (t / τ 1 * τ 1) • (y - x) := by module
          _ = x + τ 0 • (y - x) := by rw [h1, h2]; simp [τ]
      have hx_ne_w1 : x ≠ w 1 := by
        intro heq
        have hsub : w 1 - x = 0 := sub_eq_zero.mpr heq.symm
        rw [show w 1 - x = τ 1 • (y - x) from add_sub_cancel_left x _,
          smul_eq_zero] at hsub
        exact hsub.elim (fun h0 ↦ hτ1_pos.ne' h0) hyx_ne
      rw [← hcomb]
      exact (strictQuasiconvexOn_lt_right_of_le hstrict hx (hw_mem 1 hi0) hx_ne_w1 ha hb hab
        (hcomb.symm ▸ hx_le_w0)).le
    | succ i ih =>
      intro hi1
      obtain ⟨hx_le_wi, hwi_le_wi1⟩ := ih (Nat.lt_of_succ_lt hi1)
      have hx_le_wi1 : h x ≤ h (w (i + 1)) := hx_le_wi.trans hwi_le_wi1
      refine ⟨hx_le_wi1, ?_⟩
      have hmid : (1 / 2 : ℝ) • w i + (1 / 2 : ℝ) • w (i + 2) = w (i + 1) := by
        have hτ_mid : (1 / 2 : ℝ) * τ i + (1 / 2 : ℝ) * τ (i + 2) = τ (i + 1) := by
          dsimp [τ]; push_cast; ring
        dsimp [w]
        calc
          (1 / 2 : ℝ) • (x + τ i • (y - x)) + (1 / 2 : ℝ) • (x + τ (i + 2) • (y - x)) =
              x + ((1 / 2 : ℝ) * τ i + (1 / 2 : ℝ) * τ (i + 2)) • (y - x) := by module
          _ = x + τ (i + 1) • (y - x) := by rw [hτ_mid]
      have hwi_ne : w i ≠ w (i + 2) := by
        intro heq
        have hsub : w (i + 2) - w i = 0 := sub_eq_zero.mpr heq.symm
        have hdiff : w (i + 2) - w i = (2 * δ) • (y - x) := by
          have hτ_diff : τ (i + 2) - τ i = 2 * δ := by dsimp [τ]; push_cast; ring
          dsimp [w]
          rw [← hτ_diff, sub_smul]
          abel
        rw [hdiff, smul_eq_zero] at hsub
        exact hsub.elim (fun h0 ↦ (by positivity : 0 < 2 * δ).ne' h0) hyx_ne
      change h (w (i + 1)) ≤ h (w (i + 2))
      rw [← hmid]
      exact (strictQuasiconvexOn_lt_right_of_le hstrict
        (hw_mem i (Nat.le_of_lt (Nat.lt_of_succ_lt hi1))) (hw_mem (i + 2) hi1) hwi_ne
        (by norm_num) (by norm_num) (by norm_num) (hmid.symm ▸ hwi_le_wi1)).le
  have hstep_bound : ∀ i ∈ Finset.range n,
      γ / 2 * δ * ‖y - x‖ ^ 2 * τ i ≤ h (w (i + 1)) - h (w i) := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    obtain ⟨hx_le_wi, hwi_le_wi1⟩ := hmono i hi_lt
    have hx_le_wi1 : h x ≤ h (w (i + 1)) := hx_le_wi.trans hwi_le_wi1
    have hτi1_pos : 0 < τ (i + 1) := hτ_pos (i + 1)
    let s : ℝ := τ i / τ (i + 1)
    have hs0 : 0 ≤ s := div_nonneg (hτ_pos i).le hτi1_pos.le
    have hs1 : s ≤ 1 := (div_le_one hτi1_pos).mpr (by dsimp [τ]; push_cast; linarith)
    have hsqc := (strongQuasiconvexOn_iff.mp hh).2 hx (hw_mem (i + 1) hi_lt) hs0 hs1
    have hpt : x + s • (w (i + 1) - x) = w i := by
      have hmul : s * τ (i + 1) = τ i := div_mul_cancel₀ (τ i) hτi1_pos.ne'
      dsimp [w]
      rw [add_sub_cancel_left, smul_smul, hmul]
    have hnorm : ‖w (i + 1) - x‖ = τ (i + 1) * ‖y - x‖ := by
      dsimp [w]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτi1_pos.le]
    have h1s : 1 - s = δ / τ (i + 1) := by
      dsimp [s]
      rw [one_sub_div hτi1_pos.ne']
      congr 1
      dsimp [τ]; push_cast; ring
    rw [hpt, max_eq_right hx_le_wi1, hnorm, h1s] at hsqc
    have hprod : γ / 2 * s * (δ / τ (i + 1)) * (τ (i + 1) * ‖y - x‖) ^ 2 =
        γ / 2 * δ * ‖y - x‖ ^ 2 * τ i := by
      dsimp [s]
      field_simp [hτi1_pos.ne']
    linarith
  have hsum_le : ∑ i ∈ Finset.range n, (γ / 2 * δ * ‖y - x‖ ^ 2 * τ i) ≤
      ∑ i ∈ Finset.range n, (h (w (i + 1)) - h (w i)) :=
    Finset.sum_le_sum hstep_bound
  rw [Finset.sum_range_sub (fun i ↦ h (w i)) n, hw_n, hw_zero, ← Finset.mul_sum] at hsum_le
  have hsum_τ : ∑ i ∈ Finset.range n, τ i =
      (n : ℝ) * t + (∑ i ∈ Finset.range n, (i : ℝ)) * δ := by
    simp only [τ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_mul]
  have hsum_id : γ / 2 * δ * ‖y - x‖ ^ 2 * ∑ i ∈ Finset.range n, τ i =
      γ / 4 * (1 - t ^ 2) * ‖y - x‖ ^ 2 -
        (γ / 4 * (1 - t) ^ 2 * ‖y - x‖ ^ 2) / (n : ℝ) := by
    have hgauss := two_mul_sum_range_cast n
    rw [hsum_τ]
    dsimp [δ]
    have hsum_eq : ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by linarith
    rw [hsum_eq]
    field_simp [hn_pos.ne']
    ring
  rw [hsum_id] at hsum_le
  linarith

/-- If `h : X → ℝ` is `γ`-strongly quasiconvex with `γ > 0` on a convex subset `C` of a real
normed space `X`, then for every `x, y ∈ C` and `0 < t ≤ 1` satisfying
`h x ≤ h (x + t • (y - x))`, one has
`h (x + t • (y - x)) ≤ h y - γ / 4 * (1 - t ^ 2) * ‖y - x‖ ^ 2`, without assuming continuity or
lower semicontinuity of `h`. -/
theorem StrongQuasiconvexOn.le_sub_of_le_on_segment {C : Set X} {γ : ℝ} {h : X → ℝ}
    (hh : StrongQuasiconvexOn C γ h) (hγ : 0 < γ) {x y : X} (hx : x ∈ C) (hy : y ∈ C)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hxz : h x ≤ h (x + t • (y - x))) :
    h (x + t • (y - x)) ≤ h y - γ / 4 * (1 - t ^ 2) * ‖y - x‖ ^ 2 := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
    · simp
    · let A : ℝ := h (x + t • (y - x)) + γ / 4 * (1 - t ^ 2) * ‖y - x‖ ^ 2
      let B : ℝ := γ / 4 * (1 - t) ^ 2 * ‖y - x‖ ^ 2
      have htend_nat : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      have htend : Tendsto (fun m : ℕ ↦ A - B / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 A) := by
        simpa [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop htend_nat)
      have hle : A ≤ h y :=
        le_of_tendsto htend (Eventually.of_forall fun m ↦
          le_sub_add_inv_nat_of_strongQuasiconvexOn hh hγ hx hy hxy ht0 ht1_lt hxz m)
      dsimp [A] at hle
      linarith

/-- Norm-difference formulation of `StrongQuasiconvexOn.le_sub_of_le_on_segment`: if `h : X → ℝ`
is `γ`-strongly quasiconvex with `γ > 0` on `C`, `x, y ∈ C`, `0 < t ≤ 1`, and
`h x ≤ h (x + t • (y - x))`, then
`h (x + t • (y - x)) ≤ h y - γ / 4 * (‖y - x‖ ^ 2 - ‖x + t • (y - x) - x‖ ^ 2)`. -/
theorem StrongQuasiconvexOn.le_sub_norm_sq_diff_of_le_on_segment {C : Set X} {γ : ℝ} {h : X → ℝ}
    (hh : StrongQuasiconvexOn C γ h) (hγ : 0 < γ) {x y : X} (hx : x ∈ C) (hy : y ∈ C)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hxz : h x ≤ h (x + t • (y - x))) :
    h (x + t • (y - x)) ≤ h y - γ / 4 * (‖y - x‖ ^ 2 - ‖x + t • (y - x) - x‖ ^ 2) := by
  have hbound := StrongQuasiconvexOn.le_sub_of_le_on_segment hh hγ hx hy ht0 ht1 hxz
  rw [mul_assoc (γ / 4), norm_sq_sub_segment_norm_sq] at hbound
  exact hbound

end NecessaryCondition

/-! ### 3. Sufficient Zeroth-Order Condition on Line-Segment-Continuous Functions -/

section SufficientCondition

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma two_point_eq_bound {C : Set X} {γ : ℝ} {h : X → ℝ}
    (hC : Convex ℝ C) (hγ : 0 < γ)
    (himp : ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t ≤ 1 →
      h x ≤ h (x + t • (y - x)) →
        h (x + t • (y - x)) ≤ h y - γ / 4 * (1 - t ^ 2) * ‖y - x‖ ^ 2)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) (hxy_le : h x ≤ h y)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) (hs₂ : s₂ < 1)
    (heq : h (x + s₁ • (y - x)) = h (x + s₂ • (y - x))) :
    h (x + s₁ • (y - x)) ≤ h y - γ / 4 * s₁ * (1 - s₁) * ‖y - x‖ ^ 2 ∧
      h (x + s₂ • (y - x)) ≤ h y - γ / 4 * s₂ * (1 - s₂) * ‖y - x‖ ^ 2 := by
  let z₁ : X := x + s₁ • (y - x)
  let z₂ : X := x + s₂ • (y - x)
  have hz₁_mem : z₁ ∈ C := by
    refine hC.segment_subset hx hy ?_
    rw [segment_eq_image']
    exact Set.mem_image_of_mem _ ⟨hs₁.le, (hs₁₂.trans hs₂).le⟩
  have hz₂_mem : z₂ ∈ C := by
    refine hC.segment_subset hx hy ?_
    rw [segment_eq_image']
    exact Set.mem_image_of_mem _ ⟨(hs₁.trans hs₁₂).le, hs₂.le⟩
  have h1s₁ : 0 < 1 - s₁ := sub_pos.mpr (hs₁₂.trans hs₂)
  have hs₂_pos : 0 < s₂ := hs₁.trans hs₁₂
  let r₁ : ℝ := (s₂ - s₁) / (1 - s₁)
  have hr₁_pos : 0 < r₁ := div_pos (sub_pos.mpr hs₁₂) h1s₁
  have hr₁_le : r₁ ≤ 1 := (div_le_one h1s₁).mpr (by linarith)
  have hpt₁ : z₁ + r₁ • (y - z₁) = z₂ := by
    have hmul : r₁ * (1 - s₁) = s₂ - s₁ := div_mul_cancel₀ (s₂ - s₁) h1s₁.ne'
    dsimp [z₁, z₂]
    calc
      x + s₁ • (y - x) + r₁ • (y - (x + s₁ • (y - x))) =
          x + (s₁ + r₁ * (1 - s₁)) • (y - x) := by module
      _ = x + s₂ • (y - x) := by rw [hmul]; congr 2; ring
  have hnorm₁ : ‖y - z₁‖ = (1 - s₁) * ‖y - x‖ := by
    have hsub : y - z₁ = (1 - s₁) • (y - x) := by dsimp [z₁]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg h1s₁.le]
  have hb₁ := himp hz₁_mem hy hr₁_pos hr₁_le (hpt₁.symm ▸ heq.le)
  rw [hpt₁, hnorm₁] at hb₁
  have hmod₁ : (1 - r₁ ^ 2) * ((1 - s₁) * ‖y - x‖) ^ 2 =
      ((1 - s₁) ^ 2 - (s₂ - s₁) ^ 2) * ‖y - x‖ ^ 2 := by
    dsimp [r₁]
    field_simp [h1s₁.ne']
  rw [mul_assoc (γ / 4), hmod₁] at hb₁
  let r₂ : ℝ := (s₂ - s₁) / s₂
  have hr₂_pos : 0 < r₂ := div_pos (sub_pos.mpr hs₁₂) hs₂_pos
  have hr₂_le : r₂ ≤ 1 := (div_le_one hs₂_pos).mpr (by linarith)
  have hpt₂ : z₂ + r₂ • (x - z₂) = z₁ := by
    have hmul : r₂ * s₂ = s₂ - s₁ := div_mul_cancel₀ (s₂ - s₁) hs₂_pos.ne'
    dsimp [z₁, z₂]
    calc
      x + s₂ • (y - x) + r₂ • (x - (x + s₂ • (y - x))) =
          x + (s₂ - r₂ * s₂) • (y - x) := by module
      _ = x + s₁ • (y - x) := by rw [hmul]; congr 2; ring
  have hnorm₂ : ‖x - z₂‖ = s₂ * ‖y - x‖ := by
    have hsub : x - z₂ = (-s₂) • (y - x) := by dsimp [z₂]; module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs₂_pos]
  have hb₂ := himp hz₂_mem hx hr₂_pos hr₂_le (hpt₂.symm ▸ heq.symm.le)
  rw [hpt₂, hnorm₂] at hb₂
  have hmod₂ : (1 - r₂ ^ 2) * (s₂ * ‖y - x‖) ^ 2 =
      (s₂ ^ 2 - (s₂ - s₁) ^ 2) * ‖y - x‖ ^ 2 := by
    dsimp [r₂]
    field_simp [hs₂_pos.ne']
  rw [mul_assoc (γ / 4), hmod₂] at hb₂
  have hpoly₁ : 2 * s₁ * (1 - s₁) ≤
      ((1 - s₁) ^ 2 - (s₂ - s₁) ^ 2) + (s₂ ^ 2 - (s₂ - s₁) ^ 2) := by
    have hid : ((1 - s₁) ^ 2 - (s₂ - s₁) ^ 2) + (s₂ ^ 2 - (s₂ - s₁) ^ 2) -
        2 * s₁ * (1 - s₁) = (1 - s₂ - s₁) ^ 2 + 2 * (1 - s₂) * (s₂ - s₁) := by ring
    have hnonneg : 0 ≤ (1 - s₂ - s₁) ^ 2 + 2 * (1 - s₂) * (s₂ - s₁) :=
      add_nonneg (sq_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hs₂.le)) (sub_nonneg.mpr hs₁₂.le))
    linarith
  have hpoly₂ : 2 * s₂ * (1 - s₂) ≤
      ((1 - s₁) ^ 2 - (s₂ - s₁) ^ 2) + (s₂ ^ 2 - (s₂ - s₁) ^ 2) := by
    have hid : ((1 - s₁) ^ 2 - (s₂ - s₁) ^ 2) + (s₂ ^ 2 - (s₂ - s₁) ^ 2) -
        2 * s₂ * (1 - s₂) = (1 - s₂ - s₁) ^ 2 + 2 * (s₂ - s₁) * s₁ := by ring
    have hnonneg : 0 ≤ (1 - s₂ - s₁) ^ 2 + 2 * (s₂ - s₁) * s₁ :=
      add_nonneg (sq_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hs₁₂.le)) hs₁.le)
    linarith
  have hcoef_nonneg : 0 ≤ γ / 4 * ‖y - x‖ ^ 2 := by positivity
  have hmul₁ := mul_le_mul_of_nonneg_left hpoly₁ hcoef_nonneg
  have hmul₂ := mul_le_mul_of_nonneg_left hpoly₂ hcoef_nonneg
  change h z₁ = h z₂ at heq
  constructor <;> dsimp only [z₁, z₂] at hb₁ hb₂ heq ⊢ <;> linarith

private lemma non_min_bound {C : Set X} {γ : ℝ} {h : X → ℝ}
    (hC : Convex ℝ C) (hγ : 0 < γ)
    (himp : ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t ≤ 1 →
      h x ≤ h (x + t • (y - x)) →
        h (x + t • (y - x)) ≤ h y - γ / 4 * (1 - t ^ 2) * ‖y - x‖ ^ 2)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) (hxy_le : h x ≤ h y)
    (hφ_cont : ContinuousOn (fun s : ℝ ↦ h (x + s • (y - x))) (Set.Icc 0 1))
    {sw t : ℝ} (hsw_mem : sw ∈ Set.Icc (0 : ℝ) 1) (ht0 : 0 < t) (ht1 : t < 1)
    (hsw_lt : h (x + sw • (y - x)) < h (x + t • (y - x)))
    (ht_lt : h (x + t • (y - x)) < h x) :
    h (x + t • (y - x)) ≤ h y - γ / 4 * t * (1 - t) * ‖y - x‖ ^ 2 := by
  let φ : ℝ → ℝ := fun s ↦ h (x + s • (y - x))
  have hφ0 : φ 0 = h x := by simp [φ]
  have hφ1 : φ 1 = h y := by simp [φ]
  have hne : sw ≠ t := fun heq ↦ (heq ▸ hsw_lt).false
  rcases lt_or_gt_of_ne hne with hsw_t | ht_sw
  · have hcont_left : ContinuousOn φ (Set.Icc 0 sw) :=
      hφ_cont.mono (Set.Icc_subset_Icc le_rfl hsw_mem.2)
    have hivt : φ t ∈ Set.Icc (φ sw) (φ 0) := ⟨hsw_lt.le, hφ0.symm ▸ ht_lt.le⟩
    obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ := intermediate_value_Icc' hsw_mem.1 hcont_left hivt
    have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁_mem.1 fun h0 ↦ by
      have heq0 : φ 0 = φ t := h0 ▸ hs₁_eq
      exact ht_lt.ne (heq0.symm.trans hφ0)
    have hs₁_lt_t : s₁ < t := hs₁_mem.2.trans_lt hsw_t
    exact (two_point_eq_bound hC hγ himp hx hy hxy_le hs₁_pos hs₁_lt_t ht1 hs₁_eq).2
  · have hcont_right : ContinuousOn φ (Set.Icc sw 1) :=
      hφ_cont.mono (Set.Icc_subset_Icc hsw_mem.1 le_rfl)
    have hivt : φ t ∈ Set.Icc (φ sw) (φ 1) := ⟨hsw_lt.le, hφ1.symm ▸ ht_lt.le.trans hxy_le⟩
    obtain ⟨s₂, hs₂_mem, hs₂_eq⟩ := intermediate_value_Icc hsw_mem.2 hcont_right hivt
    have ht_lt_s₂ : t < s₂ := ht_sw.trans_le hs₂_mem.1
    have hs₂_lt_one : s₂ < 1 := lt_of_le_of_ne hs₂_mem.2 fun h1 ↦ by
      have hlt_y : φ t < h y := ht_lt.trans_le hxy_le
      rw [← hs₂_eq, h1, hφ1] at hlt_y
      exact hlt_y.false
    exact (two_point_eq_bound hC hγ himp hx hy hxy_le ht0 ht_lt_s₂ hs₂_lt_one hs₂_eq.symm).1

private lemma le_sub_quarter_of_le_of_himp {C : Set X} {γ : ℝ} {h : X → ℝ}
    (hC : Convex ℝ C) (hγ : 0 < γ)
    (hcont : ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ContinuousOn h (segment ℝ x y))
    (himp : ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t ≤ 1 →
      h x ≤ h (x + t • (y - x)) →
        h (x + t • (y - x)) ≤ h y - γ / 4 * (1 - t ^ 2) * ‖y - x‖ ^ 2)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) (hxy_le : h x ≤ h y)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    h (x + t • (y - x)) ≤ h y - (γ / 2) / 2 * t * (1 - t) * ‖y - x‖ ^ 2 := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0_pos
  · simpa using hxy_le
  rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
  · simp
  have hcoef_eq : (γ / 2) / 2 * t * (1 - t) * ‖y - x‖ ^ 2 =
      γ / 4 * t * (1 - t) * ‖y - x‖ ^ 2 := by ring
  rw [hcoef_eq]
  rcases le_or_gt (h x) (h (x + t • (y - x))) with hxz | hzx
  · have hb := himp hx hy ht0_pos ht1 hxz
    have hdiff : 0 ≤ γ / 4 * ((1 - t ^ 2) - t * (1 - t)) * ‖y - x‖ ^ 2 := by
      have hid : (1 - t ^ 2) - t * (1 - t) = 1 - t := by ring
      rw [hid]
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      positivity
    linarith
  · let φ : ℝ → ℝ := fun s ↦ h (x + s • (y - x))
    have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
      continuousOn_segment_iff_Icc.mp (hcont hx hy)
    obtain ⟨sw, hsw_mem, hsw_min⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hφ_cont
    have hsw_le_t : φ sw ≤ φ t := isMinOn_iff.mp hsw_min t ⟨ht0, ht1⟩
    rcases lt_or_eq_of_le hsw_le_t with hsw_lt | hsw_eq
    · exact non_min_bound hC hγ himp hx hy hxy_le hφ_cont hsw_mem ht0_pos ht1_lt hsw_lt hzx
    · have hcont_at : ContinuousAt φ t := hφ_cont.continuousAt (Icc_mem_nhds ht0_pos ht1_lt)
      have hev_lt : ∀ᶠ u in 𝓝[>] t, φ u < h x :=
        (hcont_at.eventually (gt_mem_nhds hzx)).filter_mono nhdsWithin_le_nhds
      have hev_bound : ∀ᶠ u in 𝓝[>] t,
          φ t ≤ h y - γ / 4 * u * (1 - u) * ‖y - x‖ ^ 2 := by
        filter_upwards [Ioo_mem_nhdsGT ht1_lt, hev_lt] with u hu_mem hu_lt
        have hu0 : 0 < u := ht0_pos.trans hu_mem.1
        have hu_Icc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu0.le, hu_mem.2.le⟩
        have hsw_le_u : φ sw ≤ φ u := isMinOn_iff.mp hsw_min u hu_Icc
        rcases lt_or_eq_of_le hsw_le_u with hsw_lt_u | hsw_eq_u
        · have hu_bd := non_min_bound hC hγ himp hx hy hxy_le hφ_cont hsw_mem hu0 hu_mem.2
            hsw_lt_u hu_lt
          exact (hsw_eq.symm.trans_le hsw_le_u).trans hu_bd
        · have htu_eq : φ t = φ u := hsw_eq.symm.trans hsw_eq_u
          have hu_bd :=
            (two_point_eq_bound hC hγ himp hx hy hxy_le ht0_pos hu_mem.1 hu_mem.2 htu_eq).2
          exact htu_eq.le.trans hu_bd
      have htend_rhs : Tendsto (fun u : ℝ ↦ h y - γ / 4 * u * (1 - u) * ‖y - x‖ ^ 2)
          (𝓝[>] t) (𝓝 (h y - γ / 4 * t * (1 - t) * ‖y - x‖ ^ 2)) := by
        have hcont_rhs : Continuous (fun u : ℝ ↦ h y - γ / 4 * u * (1 - u) * ‖y - x‖ ^ 2) := by
          fun_prop
        exact (hcont_rhs.tendsto t).mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto htend_rhs hev_bound

/-- Converse zeroth-order strong quasiconvexity criterion: if `C` is a convex subset of a real
normed space `X`, `γ > 0`, `h : X → ℝ` is continuous along every closed segment in `C`, and
`h x ≤ h (x + t • (y - x))` implies
`h (x + t • (y - x)) ≤ h y - γ / 4 * (1 - t ^ 2) * ‖y - x‖ ^ 2` for all `x, y ∈ C` and
`0 < t ≤ 1`, then `h` is `(γ / 2)`-strongly quasiconvex on `C`. -/
theorem strongQuasiconvexOn_half_of_le_sub_on_segment {C : Set X} {γ : ℝ} {h : X → ℝ}
    (hC : Convex ℝ C) (hγ : 0 < γ)
    (hcont : ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ContinuousOn h (segment ℝ x y))
    (himp : ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t ≤ 1 →
      h x ≤ h (x + t • (y - x)) →
        h (x + t • (y - x)) ≤ h y - γ / 4 * (1 - t ^ 2) * ‖y - x‖ ^ 2) :
    StrongQuasiconvexOn C (γ / 2) h := by
  rw [strongQuasiconvexOn_iff]
  refine ⟨hC, fun x hx y hy t ht0 ht1 ↦ ?_⟩
  rcases le_total (h x) (h y) with hle | hle
  · rw [max_eq_right hle]
    exact le_sub_quarter_of_le_of_himp hC hγ hcont himp hx hy hle ht0 ht1
  · rw [max_eq_left hle]
    have hswap := le_sub_quarter_of_le_of_himp hC hγ hcont himp hy hx hle
      (sub_nonneg.mpr ht1) (by linarith)
    have hpt : y + (1 - t) • (x - y) = x + t • (y - x) := by module
    have hmod : (γ / 2) / 2 * (1 - t) * (1 - (1 - t)) * ‖x - y‖ ^ 2 =
        (γ / 2) / 2 * t * (1 - t) * ‖y - x‖ ^ 2 := by
      rw [norm_sub_rev]
      ring
    rwa [hpt, hmod] at hswap

/-- Norm-difference formulation of `strongQuasiconvexOn_half_of_le_sub_on_segment`: if `C` is
convex, `γ > 0`, `h : X → ℝ` is continuous along every closed segment in `C`, and
`h x ≤ h (x + t • (y - x))` implies
`h (x + t • (y - x)) ≤ h y - γ / 4 * (‖y - x‖ ^ 2 - ‖x + t • (y - x) - x‖ ^ 2)` for all
`x, y ∈ C` and `0 < t ≤ 1`, then `h` is `(γ / 2)`-strongly quasiconvex on `C`. -/
theorem strongQuasiconvexOn_half_of_le_sub_norm_sq_diff_on_segment {C : Set X} {γ : ℝ}
    {h : X → ℝ} (hC : Convex ℝ C) (hγ : 0 < γ)
    (hcont : ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ContinuousOn h (segment ℝ x y))
    (himp : ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t ≤ 1 →
      h x ≤ h (x + t • (y - x)) →
        h (x + t • (y - x)) ≤ h y - γ / 4 * (‖y - x‖ ^ 2 - ‖x + t • (y - x) - x‖ ^ 2)) :
    StrongQuasiconvexOn C (γ / 2) h := by
  refine strongQuasiconvexOn_half_of_le_sub_on_segment hC hγ hcont
    fun x hx y hy t ht0 ht1 hxz ↦ ?_
  have hb := himp hx hy ht0 ht1 hxz
  rw [← norm_sq_sub_segment_norm_sq, ← mul_assoc (γ / 4)] at hb
  exact hb

end SufficientCondition

/-! ### 4. Non-Lower-Semicontinuous Witness for the Necessary Condition -/

section NonSemicontinuousWitness

/-- Concrete function `t ↦ if t = 0 then 1 else (t - 1 / 2) ^ 2` on `ℝ`, which is `2`-strongly
quasiconvex on `Set.Icc 0 1` yet fails lower semicontinuity at the boundary point `0`. -/
noncomputable def jumpStrongQuasiconvex (t : ℝ) : ℝ :=
  if t = 0 then 1 else (t - 1 / 2) ^ 2

/-- Definitional expansion of `jumpStrongQuasiconvex`. -/
theorem jumpStrongQuasiconvex_def (t : ℝ) :
    jumpStrongQuasiconvex t = if t = 0 then 1 else (t - 1 / 2) ^ 2 := by rfl

@[simp, grind =]
theorem jumpStrongQuasiconvex_zero : jumpStrongQuasiconvex 0 = 1 := by
  simp [jumpStrongQuasiconvex]

/-- Off `0`, `jumpStrongQuasiconvex t` agrees with `(t - 1 / 2) ^ 2`. -/
theorem jumpStrongQuasiconvex_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    jumpStrongQuasiconvex t = (t - 1 / 2) ^ 2 := by
  simp [jumpStrongQuasiconvex, ht]

private lemma sq_sub_half_le_jumpStrongQuasiconvex (t : ℝ) :
    (t - 1 / 2) ^ 2 ≤ jumpStrongQuasiconvex t := by
  by_cases ht : t = 0
  · subst ht; norm_num
  · rw [jumpStrongQuasiconvex_of_ne_zero ht]

/-- `jumpStrongQuasiconvex` is `2`-strongly quasiconvex on `Set.Icc (0 : ℝ) 1`. -/
theorem strongQuasiconvexOn_jumpStrongQuasiconvex :
    StrongQuasiconvexOn (Set.Icc (0 : ℝ) 1) 2 jumpStrongQuasiconvex := by
  rw [strongQuasiconvexOn_iff]
  refine ⟨convex_Icc 0 1, fun x hx y hy s hs0 hs1 ↦ ?_⟩
  rcases eq_or_lt_of_le hs0 with rfl | hs0_pos
  · simp
  rcases eq_or_lt_of_le hs1 with rfl | hs1_lt
  · simp
  by_cases hxy0 : x = 0 ∧ y = 0
  · rcases hxy0 with ⟨rfl, rfl⟩
    simp
  · have hz_pos : 0 < x + s • (y - x) := by
      have hcomb : x + s • (y - x) = (1 - s) * x + s * y := by
        simp only [smul_eq_mul]; ring
      rw [hcomb]
      have h1s : 0 < 1 - s := sub_pos.mpr hs1_lt
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · have hy_pos : 0 < y := lt_of_le_of_ne hy.1 fun hy0 ↦ hxy0 ⟨rfl, hy0.symm⟩
        nlinarith [mul_pos hs0_pos hy_pos]
      · exact add_pos_of_pos_of_nonneg (mul_pos h1s hx_pos) (mul_nonneg hs0_pos.le hy.1)
    rw [jumpStrongQuasiconvex_of_ne_zero hz_pos.ne']
    have hquad : (x + s • (y - x) - 1 / 2) ^ 2 =
        (1 - s) * (x - 1 / 2) ^ 2 + s * (y - 1 / 2) ^ 2 -
          2 / 2 * s * (1 - s) * ‖y - x‖ ^ 2 := by
      simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
      ring
    have hle_max : (1 - s) * (x - 1 / 2) ^ 2 + s * (y - 1 / 2) ^ 2 ≤
        max (jumpStrongQuasiconvex x) (jumpStrongQuasiconvex y) := by
      have hx_le := (sq_sub_half_le_jumpStrongQuasiconvex x).trans
        (le_max_left (jumpStrongQuasiconvex x) (jumpStrongQuasiconvex y))
      have hy_le := (sq_sub_half_le_jumpStrongQuasiconvex y).trans
        (le_max_right (jumpStrongQuasiconvex x) (jumpStrongQuasiconvex y))
      nlinarith [sub_pos.mpr hs1_lt]
    linarith

/-- `jumpStrongQuasiconvex` is not lower semicontinuous within `Set.Icc (0 : ℝ) 1` at `0`, since
`jumpStrongQuasiconvex 0 = 1` whereas `jumpStrongQuasiconvex t → 1 / 4` as `t → 0⁺`. -/
theorem not_lowerSemicontinuousWithinAt_jumpStrongQuasiconvex :
    ¬ LowerSemicontinuousWithinAt jumpStrongQuasiconvex (Set.Icc (0 : ℝ) 1) 0 := by
  intro hlsc
  have hev := hlsc (1 / 2) (by norm_num)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let t : ℝ := min (δ / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by norm_num)
  have ht_le_half : t ≤ 1 / 2 := min_le_right _ _
  have ht_le_δ : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have ht_mem : t ∈ Metric.ball (0 : ℝ) δ ∩ Set.Icc (0 : ℝ) 1 := by
    refine ⟨?_, ht_pos.le, ht_le_half.trans (by norm_num)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact ht_le_δ
  have hgt : (1 / 2 : ℝ) < jumpStrongQuasiconvex t := hball ht_mem
  rw [jumpStrongQuasiconvex_of_ne_zero ht_pos.ne'] at hgt
  nlinarith

/-- `jumpStrongQuasiconvex` is not lower semicontinuous on `Set.Icc (0 : ℝ) 1`. -/
theorem not_lowerSemicontinuousOn_jumpStrongQuasiconvex :
    ¬ LowerSemicontinuousOn jumpStrongQuasiconvex (Set.Icc (0 : ℝ) 1) :=
  fun hlsc ↦ not_lowerSemicontinuousWithinAt_jumpStrongQuasiconvex
    (hlsc 0 ⟨le_rfl, zero_le_one⟩)

/-- `jumpStrongQuasiconvex` is `2`-strongly quasiconvex on `Set.Icc (0 : ℝ) 1` while failing both
`LowerSemicontinuousWithinAt` at `0` and `LowerSemicontinuousOn` on `Set.Icc (0 : ℝ) 1`, showing
that `StrongQuasiconvexOn.le_sub_of_le_on_segment` applies without continuity or lower
semicontinuity. -/
theorem strongQuasiconvexOn_jumpStrongQuasiconvex_and_not_lowerSemicontinuousOn :
    StrongQuasiconvexOn (Set.Icc (0 : ℝ) 1) 2 jumpStrongQuasiconvex ∧
      ¬ LowerSemicontinuousWithinAt jumpStrongQuasiconvex (Set.Icc (0 : ℝ) 1) 0 ∧
      ¬ LowerSemicontinuousOn jumpStrongQuasiconvex (Set.Icc (0 : ℝ) 1) :=
  ⟨strongQuasiconvexOn_jumpStrongQuasiconvex,
    not_lowerSemicontinuousWithinAt_jumpStrongQuasiconvex,
    not_lowerSemicontinuousOn_jumpStrongQuasiconvex⟩

/-- `1 / 2` minimizes `jumpStrongQuasiconvex` on `Set.Icc (0 : ℝ) 1`. -/
theorem isMinOn_jumpStrongQuasiconvex :
    IsMinOn jumpStrongQuasiconvex (Set.Icc (0 : ℝ) 1) (1 / 2) := by
  rw [isMinOn_iff]
  intro t _
  rw [jumpStrongQuasiconvex_of_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  have h0 : ((1 / 2 : ℝ) - 1 / 2) ^ 2 = 0 := by norm_num
  rw [h0]
  exact (sq_nonneg (t - 1 / 2)).trans (sq_sub_half_le_jumpStrongQuasiconvex t)

end NonSemicontinuousWitness

/-! ### 5. Quadratic Growth Around the Unique Minimizer -/

section QuadraticGrowth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Sharpened quadratic growth for strongly quasiconvex functions: if `h : X → ℝ` is `γ`-strongly
quasiconvex with `γ > 0` on a convex subset `C` of a real normed space `X` and `x₀ ∈ C` minimizes
`h` on `C`, then `h x₀ + γ / 4 * ‖y - x₀‖ ^ 2 ≤ h y` for every `y ∈ C`, without assuming
continuity or lower semicontinuity of `h`. -/
theorem StrongQuasiconvexOn.add_quarter_mul_norm_sq_le_of_isMinOn {C : Set X} {γ : ℝ}
    {h : X → ℝ} (hh : StrongQuasiconvexOn C γ h) (hγ : 0 < γ) {x₀ : X} (hx₀ : x₀ ∈ C)
    (hmin : IsMinOn h C x₀) {y : X} (hy : y ∈ C) :
    h x₀ + γ / 4 * ‖y - x₀‖ ^ 2 ≤ h y := by
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), h x₀ + γ / 4 * (1 - t ^ 2) * ‖y - x₀‖ ^ 2 ≤ h y := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    have hz_mem : x₀ + t • (y - x₀) ∈ C := by
      refine hh.convex.segment_subset hx₀ hy ?_
      rw [segment_eq_image']
      exact Set.mem_image_of_mem _ ⟨ht.1.le, ht.2⟩
    have hx₀_le : h x₀ ≤ h (x₀ + t • (y - x₀)) := isMinOn_iff.mp hmin _ hz_mem
    have hseg := StrongQuasiconvexOn.le_sub_of_le_on_segment hh hγ hx₀ hy ht.1 ht.2 hx₀_le
    linarith
  have htend : Tendsto (fun t : ℝ ↦ h x₀ + γ / 4 * (1 - t ^ 2) * ‖y - x₀‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (h x₀ + γ / 4 * ‖y - x₀‖ ^ 2)) := by
    have hcont : Continuous (fun t : ℝ ↦ h x₀ + γ / 4 * (1 - t ^ 2) * ‖y - x₀‖ ^ 2) := by
      fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto htend hev

/-- Strict separation from the minimizer of a `γ`-strongly quasiconvex function (`γ > 0`): if
`x₀ ∈ C` minimizes `h` on `C`, then `h x₀ < h y` for every `y ∈ C` with `y ≠ x₀`. -/
theorem StrongQuasiconvexOn.lt_of_isMinOn_of_ne {C : Set X} {γ : ℝ} {h : X → ℝ}
    (hh : StrongQuasiconvexOn C γ h) (hγ : 0 < γ) {x₀ : X} (hx₀ : x₀ ∈ C)
    (hmin : IsMinOn h C x₀) {y : X} (hy : y ∈ C) (hne : y ≠ x₀) :
    h x₀ < h y := by
  have hqg := StrongQuasiconvexOn.add_quarter_mul_norm_sq_le_of_isMinOn hh hγ hx₀ hmin hy
  have hnorm_pos : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hpos : 0 < γ / 4 * ‖y - x₀‖ ^ 2 := by positivity
  linarith

end QuadraticGrowth

end Papers.arxiv_2509_21580
