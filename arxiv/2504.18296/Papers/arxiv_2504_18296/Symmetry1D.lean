/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Nilsson, Pontus Giselsson, "The
   Symmetry Coefficient of Positively Homogeneous Functions", arXiv:2504.18296,
   https://arxiv.org/abs/2504.18296. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18296.Preliminaries
public import Mathlib.Analysis.Convex.Quasiconvex

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Power Symmetry Coefficient (Section 4, Part 1 of arXiv:2504.18296)

Formalization of Section 4 (`sections/4_The_Symmetry_Coefficient_of_1d.tex`, lines 1–182) of
Max Nilsson and Pontus Giselsson, *The Symmetry Coefficient of Positively Homogeneous Functions*
(`arXiv:2504.18296`):

1. **Proposition 4.1 (`first_proposition_of_p_norms`)**: positivity of the denominator of `fp`,
   continuity of `fp`, sharp differentiability of `fp` on `(-1, 1) \ {0}` for all `1 < p` (and on
   `(-1, 1)` for `2 ≤ p`, with explicit counterexample `fp_not_differentiableAt_zero` for
   `1 < p < 2`), positivity, inversion identity `fp p u⁻¹ = (fp p u)⁻¹`, and compact-interval
   formula for `bregmanSymmetryCoeff (absPow p)`.
2. **Corollary 4.2 (`tendsto_bregmanSymmetryCoeff_absPow_atTop`,
   `tendsto_bregmanSymmetryCoeff_absPow_nhdsGT_one`)**: limits as `p → ∞` and `q → 1⁺`.
3. **Proposition 4.3 (`technical_lemma_part_one`, `technical_lemma_part_two`)**: quasiconcavity
   and unique maximizer of `fp` on `[-1, 1]` for `p > 2`, unique root of `gp` on `[0, 1]`, and
   strict monotonicity in `p` on `(-1, 0)`.
4. **Corollary 4.4 (`bregmanSymmetryCoeff_absPow_eq_inv_max`)**: inverse-maximum formula on
   `(-1, 0)` and root evaluation `(fp p (-u₀))⁻¹`.
5. **Algorithm 1 (`algorithm1_correctness`)**: conjugacy reduction and bisection specification.
6. **Corollary 4.5 (`bregmanSymmetryCoeff_absPow_strictAnti_and_strictMono`)**: strict
   monotonicity of `p ↦ α(|·|^p)` on `(1, 2]` and `[2, ∞)`.
-/

public section

namespace Papers.arxiv_2504_18296

open Filter Metric Set Topology
open PaperLib
open PaperLib.Optimization (bregmanSymmetryCoeff bregmanSymmetryCoeff_def erealBregmanDiv)
open scoped Topology

/-! ### Private Sign, Power, and Calculus Helpers -/

section PrivateHelpers

private lemma sign_mul (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [Real.sign_of_neg ha, Real.sign_of_neg hb,
      Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb)]; ring
  · simp
  · rw [Real.sign_of_neg ha, Real.sign_of_pos hb,
      Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb)]; ring
  · simp
  · simp
  · simp
  · rw [Real.sign_of_pos ha, Real.sign_of_neg hb,
      Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb)]; ring
  · simp
  · rw [Real.sign_of_pos ha, Real.sign_of_pos hb, Real.sign_of_pos (mul_pos ha hb)]; ring

private lemma sign_mul_abs (x : ℝ) : Real.sign x * |x| = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx]; ring

private lemma sign_mul_self (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx]; ring

private noncomputable def fpNum (p u : ℝ) : ℝ :=
  |u| ^ p - p * u + (p - 1)

private noncomputable def fpDen (p u : ℝ) : ℝ :=
  (p - 1) * |u| ^ p - p * Real.sign u * |u| ^ (p - 1) + 1

private lemma fp_eq_div_of_ne_one {p u : ℝ} (hu : u ≠ 1) :
    fp p u = fpNum p u / fpDen p u :=
  fp_of_ne_one hu

private lemma erealBregmanDiv_absPow_formula {p : ℝ} (hp : 1 < p) (x y : ℝ) :
    erealBregmanDiv (absPow p) x y =
      |x| ^ p + (p - 1) * |y| ^ p - p * Real.sign y * |y| ^ (p - 1) * x := by
  have hdiff := (hasDerivAt_absPow_toReal hp y).differentiableAt
  rw [Optimization.erealBregmanDiv_eq_inner hdiff x, toReal_absPow, toReal_absPow,
    gradient_absPow_toReal hp y, Real.inner_apply]
  have hpow : |y| ^ (p - 1) * |y| = |y| ^ p := by
    by_cases hy : y = 0
    · subst hy; rw [abs_zero, mul_zero, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_add_one (abs_pos.mpr hy).ne', sub_add_cancel]
  have hterm : Real.sign y * |y| ^ (p - 1) * y = |y| ^ p := by
    calc
      Real.sign y * |y| ^ (p - 1) * y = |y| ^ (p - 1) * (Real.sign y * y) := by ring
      _ = |y| ^ (p - 1) * |y| := by rw [sign_mul_self]
      _ = |y| ^ p := hpow
  linear_combination p * hterm

private lemma erealBregmanDiv_absPow_left_eq {p : ℝ} (hp : 1 < p) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    erealBregmanDiv (absPow p) x y = |y| ^ p * fpNum p (x / y) := by
  rw [erealBregmanDiv_absPow_formula hp x y]
  have hy_abs : 0 < |y| := abs_pos.mpr hy
  have hx_eq : x = y * (x / y) := by field_simp
  have hxp : |x| ^ p = |y| ^ p * |x / y| ^ p := by
    conv_lhs => rw [hx_eq, abs_mul, Real.mul_rpow hy_abs.le (abs_nonneg _)]
  have hterm : Real.sign y * |y| ^ (p - 1) * x = |y| ^ p * (x / y) := by
    conv_lhs => rw [hx_eq]
    calc
      Real.sign y * |y| ^ (p - 1) * (y * (x / y))
          = |y| ^ (p - 1) * (Real.sign y * y) * (x / y) := by ring
      _ = |y| ^ (p - 1) * |y| * (x / y) := by rw [sign_mul_self]
      _ = |y| ^ p * (x / y) := by rw [← Real.rpow_add_one hy_abs.ne', sub_add_cancel]
  rw [hxp]
  dsimp only [fpNum]
  linear_combination -p * hterm

private lemma erealBregmanDiv_absPow_right_eq {p : ℝ} (hp : 1 < p) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    erealBregmanDiv (absPow p) y x = |y| ^ p * fpDen p (x / y) := by
  rw [erealBregmanDiv_absPow_formula hp y x]
  have hy_abs : 0 < |y| := abs_pos.mpr hy
  have hx_eq : x = y * (x / y) := by field_simp
  have hxp : |x| ^ p = |y| ^ p * |x / y| ^ p := by
    conv_lhs => rw [hx_eq, abs_mul, Real.mul_rpow hy_abs.le (abs_nonneg _)]
  have hxp1 : |x| ^ (p - 1) = |y| ^ (p - 1) * |x / y| ^ (p - 1) := by
    conv_lhs => rw [hx_eq, abs_mul, Real.mul_rpow hy_abs.le (abs_nonneg _)]
  have hsgn : Real.sign x = Real.sign y * Real.sign (x / y) := by
    conv_lhs => rw [hx_eq, sign_mul]
  have hterm :
      Real.sign x * |x| ^ (p - 1) * y = |y| ^ p * (Real.sign (x / y) * |x / y| ^ (p - 1)) := by
    rw [hsgn, hxp1]
    calc
      Real.sign y * Real.sign (x / y) * (|y| ^ (p - 1) * |x / y| ^ (p - 1)) * y
          = |y| ^ (p - 1) * (Real.sign y * y) * (Real.sign (x / y) * |x / y| ^ (p - 1)) := by
            ring
      _ = |y| ^ (p - 1) * |y| * (Real.sign (x / y) * |x / y| ^ (p - 1)) := by
            rw [sign_mul_self]
      _ = |y| ^ p * (Real.sign (x / y) * |x / y| ^ (p - 1)) := by
            rw [← Real.rpow_add_one hy_abs.ne', sub_add_cancel]
  rw [hxp]
  dsimp only [fpDen]
  linear_combination -p * hterm

private lemma erealBregmanDiv_absPow_pos {p : ℝ} (hp : 1 < p) {x y : ℝ} (hxy : x ≠ y) :
    0 < erealBregmanDiv (absPow p) x y := by
  obtain ⟨hG, hL⟩ := inGamma0_and_isLegendre_absPow hp
  have hdom : {z : ℝ | absPow p z ≠ ⊤} = Set.univ :=
    eq_univ_of_forall fun z ↦ by rw [mem_ofPred_eq, absPow_apply]; exact EReal.coe_ne_top _
  exact erealBregmanDiv_pos_of_isLegendre hG hL (by rw [hdom]; trivial)
    (by rw [hdom, interior_univ]; trivial) hxy

private lemma continuous_sign_mul_abs_rpow {r : ℝ} (hr : 0 < r) :
    Continuous (fun u : ℝ ↦ Real.sign u * |u| ^ r) := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hev : (fun z : ℝ ↦ Real.sign z * |z| ^ r) =ᶠ[𝓝 u] fun z ↦ -((-z) ^ r) :=
      Filter.eventually_of_mem (Iio_mem_nhds hu) fun z hz ↦ by
        dsimp only; rw [Real.sign_of_neg hz, abs_of_neg hz]; ring
    exact (((continuous_id.neg.rpow_const fun _ ↦ Or.inr hr.le).neg).continuousAt).congr
      hev.symm
  · rw [ContinuousAt, Real.sign_zero, abs_zero, Real.zero_rpow hr.ne', zero_mul]
    have hlim : Tendsto (fun z : ℝ ↦ |z| ^ r) (𝓝 0) (𝓝 0) := by
      have hc := (continuous_abs.rpow_const fun _ ↦ Or.inr hr.le).tendsto (0 : ℝ)
      simpa [Real.zero_rpow hr.ne'] using hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hlim.neg) hlim ?_ ?_
    · intro z; dsimp only
      rcases Real.sign_apply_eq z with h | h | h <;> rw [h] <;>
        linarith [Real.rpow_nonneg (abs_nonneg z) r]
    · intro z; dsimp only
      rcases Real.sign_apply_eq z with h | h | h <;> rw [h] <;>
        linarith [Real.rpow_nonneg (abs_nonneg z) r]
  · have hev : (fun z : ℝ ↦ Real.sign z * |z| ^ r) =ᶠ[𝓝 u] fun z ↦ z ^ r :=
      Filter.eventually_of_mem (Ioi_mem_nhds hu) fun z hz ↦ by
        dsimp only; rw [Real.sign_of_pos hz, abs_of_pos hz, one_mul]
    exact ((continuous_id.rpow_const fun _ ↦ Or.inr hr.le).continuousAt).congr hev.symm

private lemma hasDerivAt_abs_rpow {u : ℝ} (hu : u ≠ 0) (r : ℝ) :
    HasDerivAt (fun z : ℝ ↦ |z| ^ r) (r * Real.sign u * |u| ^ (r - 1)) u := by
  rcases lt_or_gt_of_ne hu with h | h
  · have hev : (fun z : ℝ ↦ |z| ^ r) =ᶠ[𝓝 u] fun z ↦ (-z) ^ r :=
      Filter.eventually_of_mem (Iio_mem_nhds h) fun z hz ↦ by dsimp only; rw [abs_of_neg hz]
    have hd := (Real.hasDerivAt_rpow_const (p := r) (Or.inl (neg_ne_zero.mpr h.ne))).comp u
      (hasDerivAt_neg u)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · have hev : (fun z : ℝ ↦ |z| ^ r) =ᶠ[𝓝 u] fun z ↦ z ^ r :=
      Filter.eventually_of_mem (Ioi_mem_nhds h) fun z hz ↦ by dsimp only; rw [abs_of_pos hz]
    have hd := Real.hasDerivAt_rpow_const (x := u) (p := r) (Or.inl h.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [Real.sign_of_pos h, abs_of_pos h, mul_one]

private lemma hasDerivAt_sign_mul_abs_rpow {u : ℝ} (hu : u ≠ 0) (r : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Real.sign z * |z| ^ r) (r * |u| ^ (r - 1)) u := by
  rcases lt_or_gt_of_ne hu with h | h
  · have hev : (fun z : ℝ ↦ Real.sign z * |z| ^ r) =ᶠ[𝓝 u] fun z ↦ -((-z) ^ r) :=
      Filter.eventually_of_mem (Iio_mem_nhds h) fun z hz ↦ by
        dsimp only; rw [Real.sign_of_neg hz, abs_of_neg hz]; ring
    have hd := ((Real.hasDerivAt_rpow_const (p := r) (Or.inl (neg_ne_zero.mpr h.ne))).comp u
      (hasDerivAt_neg u)).neg
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg h]; ring
  · have hev : (fun z : ℝ ↦ Real.sign z * |z| ^ r) =ᶠ[𝓝 u] fun z ↦ z ^ r :=
      Filter.eventually_of_mem (Ioi_mem_nhds h) fun z hz ↦ by
        dsimp only; rw [Real.sign_of_pos hz, abs_of_pos hz, one_mul]
    have hd := Real.hasDerivAt_rpow_const (x := u) (p := r) (Or.inl h.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos h]

end PrivateHelpers

/-! ### 1. Proposition 4.1 (`prp::first proposition of p norms`) -/

/-- Positivity of the denominator of `fp p` away from `1` for `1 < p`. -/
theorem fp_denom_pos {p : ℝ} (hp : 1 < p) :
    ∀ u : ℝ, u ≠ 1 → 0 < (p - 1) * |u| ^ p - p * Real.sign u * |u| ^ (p - 1) + 1 := by
  intro u hu
  have h := erealBregmanDiv_absPow_pos hp (x := (1 : ℝ)) (y := u) hu.symm
  rw [erealBregmanDiv_absPow_right_eq hp u (by norm_num : (1 : ℝ) ≠ 0)] at h
  simpa [fpDen] using h

private lemma fpDen_pos {p : ℝ} (hp : 1 < p) {u : ℝ} (hu : u ≠ 1) : 0 < fpDen p u :=
  fp_denom_pos hp u hu

private lemma fpNum_pos {p : ℝ} (hp : 1 < p) {u : ℝ} (hu : u ≠ 1) : 0 < fpNum p u := by
  have h := erealBregmanDiv_absPow_pos hp (x := u) (y := (1 : ℝ)) hu
  rw [erealBregmanDiv_absPow_left_eq hp u (by norm_num : (1 : ℝ) ≠ 0)] at h
  simpa [fpNum] using h

/-- `fp p` is strictly positive everywhere on `ℝ` for `1 < p`. -/
theorem fp_pos {p : ℝ} (hp : 1 < p) : ∀ u : ℝ, 0 < fp p u := by
  intro u
  by_cases hu : u = 1
  · subst hu; simp
  · rw [fp_eq_div_of_ne_one hu]
    exact div_pos (fpNum_pos hp hu) (fpDen_pos hp hu)

/-- Inversion identity `fp p u⁻¹ = (fp p u)⁻¹` for `u ≠ 0` (`1 < p`). -/
theorem fp_inv {p : ℝ} (hp : 1 < p) : ∀ {u : ℝ}, u ≠ 0 → fp p u⁻¹ = (fp p u)⁻¹ := by
  intro u hu0
  by_cases hu1 : u = 1
  · subst hu1; simp
  have huinv1 : u⁻¹ ≠ 1 := fun h ↦ hu1 (inv_eq_one.mp h)
  have hnum : erealBregmanDiv (absPow p) 1 u = |u| ^ p * fpNum p u⁻¹ := by
    simpa [one_div] using erealBregmanDiv_absPow_left_eq hp 1 hu0
  have hden : erealBregmanDiv (absPow p) u 1 = |u| ^ p * fpDen p u⁻¹ := by
    simpa [one_div] using erealBregmanDiv_absPow_right_eq hp 1 hu0
  have hnum' : erealBregmanDiv (absPow p) u 1 = fpNum p u := by
    simpa using erealBregmanDiv_absPow_left_eq hp u (by norm_num : (1 : ℝ) ≠ 0)
  have hden' : erealBregmanDiv (absPow p) 1 u = fpDen p u := by
    simpa using erealBregmanDiv_absPow_right_eq hp u (by norm_num : (1 : ℝ) ≠ 0)
  have habs : |u| ^ p ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hu0) p).ne'
  rw [fp_eq_div_of_ne_one huinv1, fp_eq_div_of_ne_one hu1, inv_div]
  calc
    fpNum p u⁻¹ / fpDen p u⁻¹
        = (|u| ^ p * fpNum p u⁻¹) / (|u| ^ p * fpDen p u⁻¹) := by
          rw [mul_div_mul_left _ _ habs]
    _ = fpDen p u / fpNum p u := by rw [← hnum, ← hden, hnum', hden']

private lemma tendsto_fp_nhdsNE_one {p : ℝ} (hp : 1 < p) :
    Tendsto (fp p) (𝓝[≠] 1) (𝓝 1) := by
  let f₁ : ℝ → ℝ := fun u ↦ u ^ p - p * u + (p - 1)
  let g₁ : ℝ → ℝ := fun u ↦ (p - 1) * u ^ p - p * u ^ (p - 1) + 1
  let f₁' : ℝ → ℝ := fun u ↦ p * u ^ (p - 1) - p
  let g₁' : ℝ → ℝ := fun u ↦ (p - 1) * p * u ^ (p - 1) - p * (p - 1) * u ^ (p - 2)
  have hpos_mem : Ioi (0 : ℝ) ∈ 𝓝[≠] (1 : ℝ) := nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have hf_eq : (fun u ↦ f₁ u / g₁ u) =ᶠ[𝓝[≠] 1] fp p := by
    filter_upwards [hpos_mem, self_mem_nhdsWithin] with u hu_pos hu_ne
    rw [fp_eq_div_of_ne_one hu_ne]
    dsimp only [f₁, g₁, fpNum, fpDen]
    rw [abs_of_pos hu_pos, Real.sign_of_pos hu_pos, mul_one]
  have hff' : ∀ᶠ u in 𝓝[≠] 1, HasDerivAt f₁ (f₁' u) u := by
    filter_upwards [hpos_mem] with u hu
    have h1 := ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hu.ne')).sub
      ((hasDerivAt_id u).const_mul p)).add_const (p - 1)
    simpa [f₁, f₁'] using h1
  have hgg' : ∀ᶠ u in 𝓝[≠] 1, HasDerivAt g₁ (g₁' u) u := by
    filter_upwards [hpos_mem] with u hu
    have h1 := (((Real.hasDerivAt_rpow_const (p := p) (Or.inl hu.ne')).const_mul (p - 1)).sub
      ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hu.ne')).const_mul p)).add_const 1
    exact h1.congr_deriv (by dsimp only [g₁']; rw [show p - 1 - 1 = p - 2 by ring]; ring)
  have hg'_ne : ∀ᶠ u in 𝓝[≠] 1, g₁' u ≠ 0 := by
    filter_upwards [hpos_mem, self_mem_nhdsWithin] with u hu_pos hu_ne
    have hfac : g₁' u = p * (p - 1) * u ^ (p - 2) * (u - 1) := by
      have hu_eq : u ^ (p - 1) = u ^ (p - 2) * u := by
        rw [← Real.rpow_add_one hu_pos.ne']; congr 1; ring
      dsimp only [g₁']; rw [hu_eq]; ring
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) (by linarith))
      (Real.rpow_pos_of_pos hu_pos _).ne') (sub_ne_zero.mpr hu_ne)
  have hf1 : Tendsto f₁ (𝓝[≠] 1) (𝓝 0) := by
    have ht1 : Tendsto (fun u : ℝ ↦ u ^ p) (𝓝 1) (𝓝 (1 ^ p)) :=
      (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto
    have ht : Tendsto f₁ (𝓝 1) (𝓝 (1 ^ p - p * 1 + (p - 1))) :=
      (ht1.sub (tendsto_const_nhds.mul tendsto_id)).add tendsto_const_nhds
    rw [Real.one_rpow, mul_one, show (1 : ℝ) - p + (p - 1) = 0 by ring] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hg1 : Tendsto g₁ (𝓝[≠] 1) (𝓝 0) := by
    have ht1 : Tendsto (fun u : ℝ ↦ u ^ p) (𝓝 1) (𝓝 (1 ^ p)) :=
      (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto
    have ht2 : Tendsto (fun u : ℝ ↦ u ^ (p - 1)) (𝓝 1) (𝓝 (1 ^ (p - 1))) :=
      (Real.continuousAt_rpow_const 1 (p - 1) (Or.inl one_ne_zero)).tendsto
    have ht : Tendsto g₁ (𝓝 1) (𝓝 ((p - 1) * 1 ^ p - p * 1 ^ (p - 1) + 1)) :=
      ((tendsto_const_nhds.mul ht1).sub (tendsto_const_nhds.mul ht2)).add tendsto_const_nhds
    rw [Real.one_rpow, Real.one_rpow, mul_one, mul_one,
      show (p - 1) - p + 1 = 0 by ring] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (fun u : ℝ ↦ (u ^ (p - 1) - 1) / (u - 1)) (𝓝[≠] 1) (𝓝 (p - 1)) := by
    have hd := (Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := p - 1)
      (Or.inl one_ne_zero)).tendsto_slope
    rw [Real.one_rpow, mul_one] at hd
    exact hd.congr fun u ↦ by rw [slope_def_field, Real.one_rpow]
  have hden_lim : Tendsto (fun u : ℝ ↦ (p - 1) * u ^ (p - 2)) (𝓝[≠] 1) (𝓝 (p - 1)) := by
    have ht := (tendsto_const_nhds (x := p - 1)).mul
      (Real.continuousAt_rpow_const 1 (p - 2) (Or.inl one_ne_zero)).tendsto
    rw [Real.one_rpow, mul_one] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun u ↦ f₁' u / g₁' u) (𝓝[≠] 1) (𝓝 1) := by
    have hquot : Tendsto (fun u : ℝ ↦
        ((u ^ (p - 1) - 1) / (u - 1)) / ((p - 1) * u ^ (p - 2))) (𝓝[≠] 1) (𝓝 1) := by
      simpa [Pi.div_def, div_self (sub_ne_zero.mpr hp.ne')] using
        hslope.div hden_lim (sub_ne_zero.mpr hp.ne')
    refine hquot.congr' ?_
    filter_upwards [hpos_mem, self_mem_nhdsWithin] with u hu_pos hu_ne
    have hu_eq : u ^ (p - 1) = u ^ (p - 2) * u := by
      rw [← Real.rpow_add_one hu_pos.ne']; congr 1; ring
    have hp0 : p ≠ 0 := by linarith
    have hp1 : p - 1 ≠ 0 := by linarith
    have hu_sub : u - 1 ≠ 0 := sub_ne_zero.mpr hu_ne
    have hpow : u ^ (p - 2) ≠ 0 := (Real.rpow_pos_of_pos hu_pos _).ne'
    dsimp only [f₁', g₁']
    rw [hu_eq]; field_simp
  exact (HasDerivAt.lhopital_zero_nhdsNE hff' hgg' hg'_ne hf1 hg1 hdiv).congr' hf_eq

private lemma continuous_fpDen {p : ℝ} (hp : 1 < p) : Continuous (fpDen p) := by
  have h : Continuous (fun u : ℝ ↦ (p - 1) * |u| ^ p - p * (Real.sign u * |u| ^ (p - 1)) + 1) :=
    ((continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))).sub
      (continuous_const.mul (continuous_sign_mul_abs_rpow (sub_pos.mpr hp)))).add
      continuous_const
  exact h.congr fun u ↦ by dsimp only [fpDen]; ring

/-- `fp p` is continuous everywhere on `ℝ` for `1 < p`. -/
theorem fp_continuous {p : ℝ} (hp : 1 < p) : Continuous (fp p) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 1
  · subst hu
    rw [continuousAt_iff_punctured_nhds, fp_one]
    exact tendsto_fp_nhdsNE_one hp
  · have hnum : Continuous (fpNum p) :=
      ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).sub
        (continuous_const.mul continuous_id)).add continuous_const
    have hden : Continuous (fpDen p) := continuous_fpDen hp
    have hrat : ContinuousAt (fun z ↦ fpNum p z / fpDen p z) u :=
      hnum.continuousAt.div hden.continuousAt (fpDen_pos hp hu).ne'
    exact hrat.congr (Filter.eventually_of_mem (isOpen_ne.mem_nhds hu) fun z hz ↦
      (fp_eq_div_of_ne_one hz).symm)

/-- Counterexample (Proposition 4.1 erratum): for `1 < p < 2`, `fp p` is not differentiable
at `0`. -/
theorem fp_not_differentiableAt_zero {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    ¬ DifferentiableAt ℝ (fp p) 0 := by
  intro hdiff
  have hsl_gt : Tendsto (slope (fp p) 0) (𝓝[>] 0) (𝓝 (deriv (fp p) 0)) :=
    hdiff.hasDerivAt.tendsto_slope.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  have hformula : (fun u : ℝ ↦ ((1 - (p - 1) ^ 2) * u ^ (p - 1) - p +
      p * (p - 1) * u ^ (p - 2)) / fpDen p u) =ᶠ[𝓝[>] 0] slope (fp p) 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u ≠ 1 := hu.2.ne
    have hfp0 : fp p 0 = p - 1 := by
      rw [fp_eq_div_of_ne_one zero_ne_one]
      simp [fpNum, fpDen, Real.zero_rpow (by linarith : p ≠ 0)]
    have hden_ne : fpDen p u ≠ 0 := (fpDen_pos hp1 hu1).ne'
    have hpow1 : u ^ p = u * u ^ (p - 1) := by
      nth_rw 1 [show p = 1 + (p - 1) by ring]; rw [Real.rpow_add hu0, Real.rpow_one]
    have hpow2 : u ^ (p - 1) = u * u ^ (p - 2) := by
      nth_rw 1 [show p - 1 = 1 + (p - 2) by ring]; rw [Real.rpow_add hu0, Real.rpow_one]
    rw [slope_def_field, sub_zero, fp_eq_div_of_ne_one hu1, hfp0]
    dsimp only [fpNum, fpDen] at hden_ne ⊢
    rw [abs_of_pos hu0, Real.sign_of_pos hu0, mul_one] at hden_ne ⊢
    field_simp [hu0.ne']; rw [hpow1, hpow2]; ring
  have hden_lim : Tendsto (fpDen p) (𝓝[>] 0) (𝓝 1) := by
    have hden : Continuous (fpDen p) := continuous_fpDen hp1
    have h0 : fpDen p 0 = 1 := by simp [fpDen, Real.zero_rpow (by linarith : p ≠ 0)]
    simpa [h0] using tendsto_nhdsWithin_of_tendsto_nhds (hden.tendsto 0)
  have hpow_top : Tendsto (fun u : ℝ ↦ u ^ (p - 2)) (𝓝[>] 0) atTop := by
    refine ((tendsto_rpow_atTop (sub_pos.mpr hp2)).comp tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    dsimp only [Function.comp_apply]
    rw [Real.inv_rpow hu.le, ← Real.rpow_neg hu.le, neg_sub]
  have hnum_top : Tendsto (fun u : ℝ ↦ (1 - (p - 1) ^ 2) * u ^ (p - 1) - p +
      p * (p - 1) * u ^ (p - 2)) (𝓝[>] 0) atTop := by
    have hlim0 : Tendsto (fun u : ℝ ↦ (1 - (p - 1) ^ 2) * u ^ (p - 1) - p)
        (𝓝[>] 0) (𝓝 (-p)) := by
      have hp0 : (0 : ℝ) < p - 1 := sub_pos.mpr hp1
      have ht : Tendsto (fun u : ℝ ↦ u ^ (p - 1)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (p - 1))) :=
        (Real.continuousAt_rpow_const 0 (p - 1) (Or.inr hp0.le)).tendsto
      have ht2 := ((tendsto_const_nhds (x := 1 - (p - 1) ^ 2)).mul ht).sub
        (tendsto_const_nhds (x := p))
      rw [Real.zero_rpow hp0.ne', mul_zero, zero_sub] at ht2
      exact ht2.mono_left nhdsWithin_le_nhds
    exact hlim0.add_atTop (hpow_top.const_mul_atTop (mul_pos (by linarith) (sub_pos.mpr hp1)))
  have hsl_top : Tendsto (slope (fp p) 0) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun u : ℝ ↦ ((1 - (p - 1) ^ 2) * u ^ (p - 1) - p +
        p * (p - 1) * u ^ (p - 2)) / 2) (𝓝[>] 0) atTop :=
      hnum_top.atTop_div_const (by norm_num : (0 : ℝ) < 2)
    have h2 : Tendsto (fun u : ℝ ↦ ((1 - (p - 1) ^ 2) * u ^ (p - 1) - p +
        p * (p - 1) * u ^ (p - 2)) / fpDen p u) (𝓝[>] 0) atTop := by
      refine tendsto_atTop_mono' _ ?_ h1
      filter_upwards [hnum_top.eventually_ge_atTop 0,
        hden_lim.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
        Ioo_mem_nhdsGT zero_lt_one] with u hnum0 hden2 hu
      exact div_le_div_of_nonneg_left hnum0 (fpDen_pos hp1 hu.2.ne) hden2.le
    exact h2.congr' hformula
  exact not_tendsto_nhds_of_tendsto_atTop hsl_top _ hsl_gt

/-- Counterexample (Proposition 4.1 erratum): for `1 < p < 2`, `fp p` is not differentiable on
`(-1, 1)`. -/
theorem fp_not_differentiableOn_Ioo {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    ¬ DifferentiableOn ℝ (fp p) (Set.Ioo (-1) 1) := fun hdiff ↦
  fp_not_differentiableAt_zero hp1 hp2
    ((hdiff 0 (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds (by norm_num)))

/-- Repaired differentiability (Proposition 4.1): for all `1 < p`, `fp p` is differentiable at
every `u ∉ {0, 1}`. -/
theorem fp_differentiableAt_of_ne_zero_ne_one {p : ℝ} (hp : 1 < p) {u : ℝ}
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) : DifferentiableAt ℝ (fp p) u := by
  have hda_pow := (hasDerivAt_abs_rpow hu0 p).differentiableAt
  have hda_num : DifferentiableAt ℝ (fpNum p) u :=
    (hda_pow.sub (differentiableAt_id.const_mul p)).add_const (p - 1)
  have hda_sgn := (hasDerivAt_sign_mul_abs_rpow hu0 (p - 1)).differentiableAt
  have hda_den : DifferentiableAt ℝ (fpDen p) u :=
    (((hda_pow.const_mul (p - 1)).sub (hda_sgn.const_mul p)).add_const
      1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by
        simp only [Pi.sub_apply]; dsimp only [fpDen]; ring)
  exact (hda_num.div hda_den (fpDen_pos hp hu1).ne').congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_ne.mem_nhds hu1) fun z hz ↦ fp_eq_div_of_ne_one hz)

/-- Repaired differentiability (Proposition 4.1): for all `1 < p`, `fp p` is differentiable on
`(-1, 1) \ {0}`. -/
theorem fp_differentiableOn {p : ℝ} (hp : 1 < p) :
    DifferentiableOn ℝ (fp p) (Set.Ioo (-1) 1 \ {0}) := fun _ hu ↦
  (fp_differentiableAt_of_ne_zero_ne_one hp hu.2 hu.1.2.ne).differentiableWithinAt

private lemma fp_two_eq_one (u : ℝ) : fp 2 u = 1 := by
  by_cases hu : u = 1
  · subst hu; simp
  · rw [fp_eq_div_of_ne_one hu]
    dsimp only [fpNum, fpDen]
    have h1 : |u| ^ (2 : ℝ) = u ^ 2 := by rw [Real.rpow_two, sq_abs]
    have h2 : |u| ^ ((2 : ℝ) - 1) = |u| := by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    rw [h1, h2, mul_assoc (2 : ℝ) (Real.sign u) |u|, sign_mul_abs]
    have hsq : (2 - 1) * u ^ 2 - 2 * u + 1 ≠ 0 := by
      rw [show (2 - 1) * u ^ 2 - 2 * u + 1 = (u - 1) ^ 2 by ring]
      exact pow_ne_zero 2 (sub_ne_zero.mpr hu)
    rw [div_eq_one_iff_eq hsq]; ring

/-- For `2 ≤ p`, `fp p` is differentiable on all of `(-1, 1)` (including `0`). -/
theorem fp_differentiableOn_of_two_le {p : ℝ} (hp : 2 ≤ p) :
    DifferentiableOn ℝ (fp p) (Set.Ioo (-1) 1) := by
  intro u hu
  rcases eq_or_lt_of_le hp with rfl | hp2
  · rw [show fp 2 = fun _ ↦ (1 : ℝ) from funext fp_two_eq_one]
    exact differentiableWithinAt_const 1
  · by_cases hu0 : u = 0
    · subst hu0
      have hp1 : 1 < p := by linarith
      have hda_abs : DifferentiableAt ℝ (fun z : ℝ ↦ |z| ^ p) 0 :=
        (hasDerivAt_absPow_toReal hp1 0).differentiableAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z ↦ (toReal_absPow p z).symm)
      have hda_num : DifferentiableAt ℝ (fpNum p) 0 :=
        (hda_abs.sub (differentiableAt_id.const_mul p)).add_const (p - 1)
      have hd_sgn : HasDerivAt (fun z : ℝ ↦ Real.sign z * |z| ^ (p - 1)) 0 0 := by
        rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
        intro c hc
        have hlim : Tendsto (fun z : ℝ ↦ |z| ^ (p - 2)) (𝓝 0) (𝓝 0) := by
          have h := (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp2).le).tendsto 0
          simpa [Real.zero_rpow (sub_pos.mpr hp2).ne'] using h
        filter_upwards [hlim.eventually (Iio_mem_nhds hc)] with z hz
        rw [zero_add, Real.sign_zero, abs_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0),
          mul_zero, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        by_cases hz0 : z = 0
        · subst hz0; simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
        · have hsgn_le : |Real.sign z| ≤ 1 := by
            rcases Real.sign_apply_eq z with h | h | h <;> rw [h] <;> norm_num
          calc
            |Real.sign z| * |(|z| ^ (p - 1))| ≤ 1 * (|z| ^ (p - 2) * |z|) := by
              gcongr
              rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg z) _),
                ← Real.rpow_add_one (abs_pos.mpr hz0).ne', show p - 2 + 1 = p - 1 by ring]
            _ ≤ c * |z| := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hz.le (abs_nonneg z)
      have hda_den : DifferentiableAt ℝ (fpDen p) 0 :=
        (((hda_abs.const_mul (p - 1)).sub (hd_sgn.differentiableAt.const_mul p)).add_const
          1).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z ↦ by
            simp only [Pi.sub_apply]; dsimp only [fpDen]; ring)
      exact ((hda_num.div hda_den (fpDen_pos hp1 zero_ne_one).ne').congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ne.mem_nhds zero_ne_one) fun z hz ↦
          fp_eq_div_of_ne_one hz)).differentiableWithinAt
    · exact (fp_differentiableAt_of_ne_zero_ne_one (by linarith) hu0 hu.2.ne).differentiableWithinAt

private lemma fp_neg_one {p : ℝ} (hp : 1 < p) : fp p (-1) = 1 := by
  rw [fp_eq_div_of_ne_one (by norm_num)]
  dsimp only [fpNum, fpDen]
  simp only [abs_neg, abs_one, Real.one_rpow, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]
  have hne : (p - 1) * 1 - p * (-1) * 1 + 1 ≠ 0 := by linarith
  rw [div_eq_one_iff_eq hne]; ring

/-- Compact-interval minimum characterization of `bregmanSymmetryCoeff (absPow p)` for `1 < p`
(Equation (4.2) of `arXiv:2504.18296`). -/
theorem bregmanSymmetryCoeff_absPow_eq_compact_min {p : ℝ} (hp : 1 < p) :
    IsLeast ((fun u ↦ min (fp p u) (fp p u)⁻¹) '' Set.Icc (-1) 1)
        (bregmanSymmetryCoeff (absPow p)) ∧
      bregmanSymmetryCoeff (absPow p) =
        sInf ((fun u ↦ min (fp p u) (fp p u)⁻¹) '' Set.Icc (-1) 1) := by
  let g : ℝ → ℝ := fun u ↦ min (fp p u) (fp p u)⁻¹
  let S : Set ℝ := g '' Set.Icc (-1) 1
  have hg_cont : Continuous g :=
    (fp_continuous hp).min ((fp_continuous hp).inv₀ fun u ↦ (fp_pos hp u).ne')
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, by norm_num⟩ : (Set.Icc (-1 : ℝ) 1).Nonempty) hg_cont.continuousOn
  have hm_least : IsLeast S (g u₀) :=
    ⟨⟨u₀, hu₀_mem, rfl⟩, fun _ ⟨_, hu, hru⟩ ↦ hru ▸ hu₀_min hu⟩
  have hdom : interior {z : ℝ | absPow p z ≠ ⊤} = Set.univ := by
    rw [show {z : ℝ | absPow p z ≠ ⊤} = Set.univ from
      eq_univ_of_forall fun z ↦ by rw [mem_ofPred_eq, absPow_apply]; exact EReal.coe_ne_top _,
      interior_univ]
  let A : Set ℝ := {erealBregmanDiv (absPow p) x y / erealBregmanDiv (absPow p) y x |
    (x ∈ interior {z : ℝ | absPow p z ≠ ⊤}) (y ∈ interior {z : ℝ | absPow p z ≠ ⊤}) (_ : x ≠ y)}
  have hmemA_fp {u : ℝ} (hu : u ≠ 1) : fp p u ∈ A := by
    refine ⟨u, by rw [hdom]; trivial, 1, by rw [hdom]; trivial, hu, ?_⟩
    rw [erealBregmanDiv_absPow_left_eq hp u one_ne_zero,
      erealBregmanDiv_absPow_right_eq hp u one_ne_zero, abs_one, Real.one_rpow, one_mul, one_mul,
      div_one, fp_eq_div_of_ne_one hu]
  have hmemA_fp_inv {u : ℝ} (hu : u ≠ 1) : (fp p u)⁻¹ ∈ A := by
    refine ⟨1, by rw [hdom]; trivial, u, by rw [hdom]; trivial, hu.symm, ?_⟩
    rw [erealBregmanDiv_absPow_left_eq hp u one_ne_zero,
      erealBregmanDiv_absPow_right_eq hp u one_ne_zero, abs_one, Real.one_rpow, one_mul, one_mul,
      div_one, fp_eq_div_of_ne_one hu, inv_div]
  have hS_sub_A : S ⊆ A := by
    rintro r ⟨u, _, rfl⟩
    by_cases hu1 : u = 1
    · subst hu1
      rw [show g 1 = 1 by simp [g], ← fp_neg_one hp]
      exact hmemA_fp (by norm_num)
    · dsimp only [g]
      rcases min_cases (fp p u) (fp p u)⁻¹ with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin]; exact hmemA_fp hu1
      · rw [hmin]; exact hmemA_fp_inv hu1
  have hm_mem_A : g u₀ ∈ A := hS_sub_A hm_least.1
  have hA_bdd : BddBelow A := ⟨0, by
    rintro r ⟨x, _, y, _, hxy, rfl⟩
    exact div_nonneg (erealBregmanDiv_absPow_pos hp hxy).le
      (erealBregmanDiv_absPow_pos hp hxy.symm).le⟩
  have hm_le_A : ∀ r ∈ A, g u₀ ≤ r := by
    rintro r ⟨x, _, y, _, hxy, rfl⟩
    by_cases hy0 : y = 0
    · subst hy0
      have hp0 : p ≠ 0 := by linarith
      have hp1 : p - 1 ≠ 0 := by linarith
      have hdiv : erealBregmanDiv (absPow p) x 0 / erealBregmanDiv (absPow p) 0 x = (fp p 0)⁻¹ := by
        rw [erealBregmanDiv_absPow_formula hp x 0, erealBregmanDiv_absPow_formula hp 0 x,
          fp_eq_div_of_ne_one zero_ne_one]
        dsimp only [fpNum, fpDen]
        simp only [abs_zero, Real.zero_rpow hp0, Real.zero_rpow hp1, Real.sign_zero, mul_zero,
          zero_mul, add_zero, zero_add, sub_zero, div_one]
        field_simp [(Real.rpow_pos_of_pos (abs_pos.mpr hxy) p).ne', hp1]
      rw [hdiv]
      exact (hm_least.2 ⟨0, by norm_num, rfl⟩).trans (min_le_right _ _)
    · set u : ℝ := x / y
      have hu1 : u ≠ 1 := fun h ↦ hxy ((div_eq_one_iff_eq hy0).mp h)
      have hdiv : erealBregmanDiv (absPow p) x y / erealBregmanDiv (absPow p) y x = fp p u := by
        rw [erealBregmanDiv_absPow_left_eq hp x hy0, erealBregmanDiv_absPow_right_eq hp x hy0,
          mul_div_mul_left _ _ (Real.rpow_pos_of_pos (abs_pos.mpr hy0) p).ne',
          fp_eq_div_of_ne_one hu1]
      rw [hdiv]
      by_cases hu_mem : u ∈ Set.Icc (-1 : ℝ) 1
      · exact (hm_least.2 ⟨u, hu_mem, rfl⟩).trans (min_le_left _ _)
      · have hu0 : u ≠ 0 := fun h ↦ hu_mem (by rw [h]; norm_num)
        have hlt : 1 < |u| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu_mem
          rcases hu_mem with h | h <;>
            [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith
        have huinv_mem : u⁻¹ ∈ Set.Icc (-1 : ℝ) 1 := by
          rw [Set.mem_Icc, ← abs_le, abs_inv]; exact inv_le_one_of_one_le₀ hlt.le
        rw [← inv_inv u, fp_inv hp (inv_ne_zero hu0)]
        exact (hm_least.2 ⟨u⁻¹, huinv_mem, rfl⟩).trans (min_le_right _ _)
  have heq : bregmanSymmetryCoeff (absPow p) = g u₀ := by
    rw [bregmanSymmetryCoeff_def]
    exact le_antisymm (csInf_le hA_bdd hm_mem_A) (le_csInf ⟨_, hm_mem_A⟩ hm_le_A)
  exact ⟨heq ▸ hm_least, heq ▸ hm_least.csInf_eq.symm⟩

/-- Summary of Proposition 4.1 (`prp::first proposition of p norms`) for `1 < p`, including the
repaired differentiability domain `(-1, 1) \ {0}` (and full `(-1, 1)` for `2 ≤ p`). -/
theorem first_proposition_of_p_norms {p : ℝ} (hp : 1 < p) :
    (∀ u : ℝ, u ≠ 1 → 0 < (p - 1) * |u| ^ p - p * Real.sign u * |u| ^ (p - 1) + 1) ∧
    Continuous (fp p) ∧
    DifferentiableOn ℝ (fp p) (Set.Ioo (-1) 1 \ {0}) ∧
    (2 ≤ p → DifferentiableOn ℝ (fp p) (Set.Ioo (-1) 1)) ∧
    (∀ u : ℝ, 0 < fp p u) ∧
    (∀ {u : ℝ}, u ≠ 0 → fp p u⁻¹ = (fp p u)⁻¹) ∧
    IsLeast ((fun u ↦ min (fp p u) (fp p u)⁻¹) '' Set.Icc (-1) 1)
      (bregmanSymmetryCoeff (absPow p)) ∧
    bregmanSymmetryCoeff (absPow p) =
      sInf ((fun u ↦ min (fp p u) (fp p u)⁻¹) '' Set.Icc (-1) 1) :=
  ⟨fp_denom_pos hp, fp_continuous hp, fp_differentiableOn hp, fp_differentiableOn_of_two_le,
    fp_pos hp, fp_inv hp, (bregmanSymmetryCoeff_absPow_eq_compact_min hp).1,
    (bregmanSymmetryCoeff_absPow_eq_compact_min hp).2⟩

/-! ### 2. Corollary 4.2 (`cor::simple consequence of ||p`) -/

/-- `α(|·|^p) → 0` as `p → ∞`. -/
theorem tendsto_bregmanSymmetryCoeff_absPow_atTop :
    Tendsto (fun p : ℝ ↦ bregmanSymmetryCoeff (absPow p)) atTop (𝓝 0) := by
  have hupper : Tendsto (fun p : ℝ ↦ (p - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
    obtain ⟨hG, hL⟩ := inGamma0_and_isLegendre_absPow hp
    exact Optimization.bregmanSymmetryCoeff_nonneg hG hL
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
    have hle := ((bregmanSymmetryCoeff_absPow_eq_compact_min hp).1.2
      ⟨0, by norm_num, rfl⟩).trans (min_le_right _ _)
    have hfp0 : fp p 0 = p - 1 := by
      rw [fp_eq_div_of_ne_one zero_ne_one]
      simp [fpNum, fpDen, Real.zero_rpow (by linarith : p ≠ 0)]
    rwa [hfp0] at hle

/-- `α(|·|^q) → 0` as `q → 1⁺`. -/
theorem tendsto_bregmanSymmetryCoeff_absPow_nhdsGT_one :
    Tendsto (fun q : ℝ ↦ bregmanSymmetryCoeff (absPow q)) (𝓝[>] 1) (𝓝 0) := by
  have hconj : (fun q : ℝ ↦ bregmanSymmetryCoeff (absPow (q / (q - 1)))) =ᶠ[𝓝[>] 1]
      fun q : ℝ ↦ bregmanSymmetryCoeff (absPow q) := by
    filter_upwards [self_mem_nhdsWithin] with q (hq : 1 < q)
    exact (bregmanSymmetryCoeff_absPow_conj hq).symm
  have hq_top : Tendsto (fun q : ℝ ↦ q / (q - 1)) (𝓝[>] 1) atTop := by
    have hsub : Tendsto (fun q : ℝ ↦ q - 1) (𝓝[>] 1) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h1 : Tendsto (fun q : ℝ ↦ q - 1) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
          (tendsto_id : Tendsto id (𝓝 (1 : ℝ)) (𝓝 1)).sub tendsto_const_nhds
        rw [sub_self] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with q (hq : 1 < q)
        exact sub_pos.mpr hq
    have hinv : Tendsto (fun q : ℝ ↦ (q - 1)⁻¹) (𝓝[>] 1) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsub
    refine (hinv.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : 1 < q)
    have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hq.ne'
    field_simp; ring
  exact (tendsto_bregmanSymmetryCoeff_absPow_atTop.comp hq_top).congr' hconj

/-! ### 3. Proposition 4.3 (`technical lemma`) -/

section TechnicalLemma

private noncomputable def g1p (p u : ℝ) : ℝ :=
  |u| ^ (2 * (p - 1)) - (p - 1) ^ 2 * |u| ^ p +
    2 * p * (p - 2) * (Real.sign u * |u| ^ (p - 1)) -
    (p - 1) ^ 2 * |u| ^ (p - 2) + 1

private noncomputable def g2p (p u : ℝ) : ℝ :=
  2 * |u| ^ p - p * (p - 1) * u ^ 2 + 2 * p * (p - 2) * u - (p - 1) * (p - 2)

private noncomputable def g3p (p u : ℝ) : ℝ :=
  |u| ^ (p - 1) - (p - 1) * |u| + (p - 2) * Real.sign u

private lemma gp_eq_g1p_neg {p u : ℝ} (hp : 2 < p) (hu : 0 ≤ u) :
    gp p u = g1p p (-u) := by
  rw [gp_apply]; dsimp only [g1p]
  rw [abs_neg, abs_of_nonneg hu]
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0), Real.zero_rpow (by linarith : p - 2 ≠ 0),
      Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow (by linarith : 2 * (p - 1) ≠ 0)]
  · rw [Real.sign_of_neg (neg_lt_zero.mpr hpos)]; ring

private lemma g1p_neg_one (p : ℝ) : g1p p (-1) = 4 * p * (2 - p) := by
  dsimp only [g1p]
  simp only [abs_neg, abs_one, Real.one_rpow, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]
  ring

private lemma g1p_zero {p : ℝ} (hp : 2 < p) : g1p p 0 = 1 := by
  dsimp only [g1p]
  rw [abs_zero, Real.zero_rpow (by linarith : 2 * (p - 1) ≠ 0),
    Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow (by linarith : p - 1 ≠ 0),
    Real.zero_rpow (by linarith : p - 2 ≠ 0)]
  ring

private lemma g1p_one (p : ℝ) : g1p p 1 = 0 := by
  dsimp only [g1p]; simp only [abs_one, Real.one_rpow, Real.sign_one]; ring

private lemma g2p_zero {p : ℝ} (hp : 2 < p) : g2p p 0 = -((p - 1) * (p - 2)) := by
  dsimp only [g2p]; rw [abs_zero, Real.zero_rpow (by linarith : p ≠ 0)]; ring

private lemma g2p_one (p : ℝ) : g2p p 1 = 0 := by
  dsimp only [g2p]; rw [abs_one, Real.one_rpow]; ring

private lemma g1p_continuous {p : ℝ} (hp : 2 < p) : Continuous (g1p p) :=
  ((((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).sub
    (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)))).add
    (continuous_const.mul (continuous_sign_mul_abs_rpow (by linarith)))).sub
    (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)))).add
    continuous_const

private lemma g2p_continuous {p : ℝ} (hp : 2 < p) : Continuous (g2p p) :=
  (((continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))).sub
    (continuous_const.mul (continuous_pow 2))).add
    (continuous_const.mul continuous_id)).sub continuous_const

private lemma fp_deriv_alg (p u s a x : ℝ) (hs : s = -1 ∨ s = 1) (hu : u = s * a) :
    (p * s * (x * a) - p) * ((p - 1) * (x * a ^ 2) - p * s * (x * a) + 1) -
      ((x * a ^ 2) - p * u + (p - 1)) * ((p - 1) * (p * s * (x * a)) - p * ((p - 1) * x)) =
    -p * ((x ^ 2 * a ^ 2) - (p - 1) ^ 2 * (x * a ^ 2) +
      2 * p * (p - 2) * (s * (x * a)) - (p - 1) ^ 2 * x + 1) := by
  subst hu; rcases hs with rfl | rfl <;> ring

private lemma hasDerivAt_fp_of_ne_zero {p u : ℝ} (hp : 1 < p) (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    HasDerivAt (fp p) (-p * g1p p u / (fpDen p u) ^ 2) u := by
  have ha : 0 < |u| := abs_pos.mpr hu0
  have hnum : HasDerivAt (fpNum p) (p * Real.sign u * |u| ^ (p - 1) - p) u :=
    (((hasDerivAt_abs_rpow hu0 p).sub ((hasDerivAt_id u).const_mul p)).add_const
      (p - 1)).congr_deriv (by ring)
  have hden : HasDerivAt (fpDen p)
      ((p - 1) * (p * Real.sign u * |u| ^ (p - 1)) - p * ((p - 1) * |u| ^ (p - 2))) u := by
    have h := (((hasDerivAt_abs_rpow hu0 p).const_mul (p - 1)).sub
      ((hasDerivAt_sign_mul_abs_rpow hu0 (p - 1)).const_mul p)).add_const 1
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
      simp only [Pi.sub_apply]; dsimp only [fpDen]; ring)).congr_deriv ?_
    rw [show p - 1 - 1 = p - 2 by ring]
  have hdiv := (hnum.div hden (fpDen_pos hp hu1).ne').congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_ne.mem_nhds hu1) fun z hz ↦ fp_eq_div_of_ne_one hz)
  refine hdiv.congr_deriv ?_
  congr 1
  have h1 : |u| ^ (2 * (p - 1)) = (|u| ^ (p - 2)) ^ 2 * |u| ^ 2 := by
    rw [← Real.rpow_two (|u| ^ (p - 2)), ← Real.rpow_mul ha.le, ← Real.rpow_natCast |u| 2,
      ← Real.rpow_add ha]
    congr 1; ring
  have h2 : |u| ^ (p - 1) = |u| ^ (p - 2) * |u| := by
    rw [← Real.rpow_add_one ha.ne']; congr 1; ring
  have h3 : |u| ^ p = |u| ^ (p - 2) * |u| ^ 2 := by
    rw [← Real.rpow_natCast |u| 2, ← Real.rpow_add ha]; congr 1; ring
  dsimp only [fpNum, fpDen, g1p]
  rw [h1, h2, h3]
  exact fp_deriv_alg p u (Real.sign u) |u| (|u| ^ (p - 2))
    (Real.sign_apply_eq_of_ne_zero u hu0) (sign_mul_abs u).symm

private lemma g1p_deriv_alg (p u s a x : ℝ) (hs : s = -1 ∨ s = 1) (hu : u = s * a) :
    2 * (p - 1) * s * (x ^ 2 * a ^ 3) - (p - 1) ^ 2 * (p * s * (x * a ^ 2)) +
      2 * p * (p - 2) * ((p - 1) * (x * a)) - (p - 1) ^ 2 * ((p - 2) * s * x) =
    (p - 1) * s * x *
      (2 * (x * a ^ 3) - p * (p - 1) * u ^ 2 + 2 * p * (p - 2) * u - (p - 1) * (p - 2)) := by
  subst hu; rcases hs with rfl | rfl <;> ring

private lemma hasDerivAt_g1p_of_ne_zero {p u : ℝ} (hu0 : u ≠ 0) :
    HasDerivAt (g1p p) ((p - 1) * Real.sign u * |u| ^ (p - 3) * g2p p u) u := by
  have ha : 0 < |u| := abs_pos.mpr hu0
  have hd1 := hasDerivAt_abs_rpow hu0 (2 * (p - 1))
  have hd2 := (hasDerivAt_abs_rpow hu0 p).const_mul ((p - 1) ^ 2)
  have hd3 := (hasDerivAt_sign_mul_abs_rpow hu0 (p - 1)).const_mul (2 * p * (p - 2))
  have hd4 := (hasDerivAt_abs_rpow hu0 (p - 2)).const_mul ((p - 1) ^ 2)
  refine ((((hd1.sub hd2).add hd3).sub hd4).add_const 1).congr_deriv ?_
  have h1 : |u| ^ (2 * (p - 1) - 1) = (|u| ^ (p - 3)) ^ 2 * |u| ^ 3 := by
    rw [← Real.rpow_two (|u| ^ (p - 3)), ← Real.rpow_mul ha.le, ← Real.rpow_natCast |u| 3,
      ← Real.rpow_add ha]
    congr 1; ring
  have h2 : |u| ^ (p - 1) = |u| ^ (p - 3) * |u| ^ 2 := by
    rw [← Real.rpow_natCast |u| 2, ← Real.rpow_add ha]; congr 1; ring
  have h3 : |u| ^ (p - 1 - 1) = |u| ^ (p - 3) * |u| := by
    rw [← Real.rpow_add_one ha.ne']; congr 1; ring
  have h4 : |u| ^ (p - 2 - 1) = |u| ^ (p - 3) := by congr 1; ring
  have h5 : |u| ^ p = |u| ^ (p - 3) * |u| ^ 3 := by
    rw [← Real.rpow_natCast |u| 3, ← Real.rpow_add ha]; congr 1; ring
  dsimp only [g2p]
  rw [h1, h2, h3, h4, h5]
  exact g1p_deriv_alg p u (Real.sign u) |u| (|u| ^ (p - 3))
    (Real.sign_apply_eq_of_ne_zero u hu0) (sign_mul_abs u).symm

private lemma g2p_deriv_alg (p u s a y : ℝ) (hs : s = -1 ∨ s = 1) (hu : u = s * a) :
    2 * (p * s * y) - p * (p - 1) * ((↑(2 : ℕ) : ℝ) * u ^ ((2 : ℕ) - 1)) +
      2 * p * (p - 2) * 1 =
      2 * p * s * (y - (p - 1) * a + (p - 2) * s) := by
  subst hu; norm_num; rcases hs with rfl | rfl <;> ring

private lemma hasDerivAt_g2p_of_ne_zero {p u : ℝ} (hu0 : u ≠ 0) :
    HasDerivAt (g2p p) (2 * p * Real.sign u * g3p p u) u := by
  have hd1 := (hasDerivAt_abs_rpow hu0 p).const_mul 2
  have hd2 := (hasDerivAt_pow 2 u).const_mul (p * (p - 1))
  have hd3 := (hasDerivAt_id u).const_mul (2 * p * (p - 2))
  refine (((hd1.sub hd2).add hd3).sub_const ((p - 1) * (p - 2))).congr_deriv ?_
  dsimp only [g3p]
  exact g2p_deriv_alg p u (Real.sign u) |u| (|u| ^ (p - 1))
    (Real.sign_apply_eq_of_ne_zero u hu0) (sign_mul_abs u).symm

private lemma g3p_neg_on_Ioo {p : ℝ} (hp : 2 < p) :
    ∀ u ∈ Set.Ioo (-1 : ℝ) 0, g3p p u < 0 := by
  let g3L : ℝ → ℝ := fun u ↦ (-u) ^ (p - 1) - (p - 1) * (-u) - (p - 2)
  have hcont : ContinuousOn g3L (Set.Icc (-1) 0) :=
    (((continuous_id.neg.rpow_const fun _ ↦ Or.inr (by linarith)).sub
      (continuous_const.mul continuous_id.neg)).sub continuous_const).continuousOn
  have hderiv : ∀ u ∈ interior (Set.Icc (-1 : ℝ) 0), 0 < deriv g3L u := by
    intro u hu
    rw [interior_Icc] at hu
    have hv : 0 < -u := neg_pos.mpr hu.2
    have hd : HasDerivAt g3L (-(p - 1) * ((-u) ^ (p - 2) - 1)) u := by
      have hd1 := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hv.ne')).comp u
        (hasDerivAt_neg u)
      exact ((hd1.sub ((hasDerivAt_neg u).const_mul (p - 1))).sub_const (p - 2)).congr_deriv
        (by rw [show p - 1 - 1 = p - 2 by ring]; ring)
    rw [hd.deriv]
    have hpow_lt : (-u) ^ (p - 2) < 1 :=
      Real.rpow_lt_one hv.le (by linarith [hu.1]) (sub_pos.mpr hp)
    nlinarith [sub_pos.mpr hp]
  have hmono : StrictMonoOn g3L (Set.Icc (-1) 0) :=
    strictMonoOn_of_deriv_pos (convex_Icc (-1) 0) hcont hderiv
  intro u hu
  have heq : g3p p u = g3L u := by
    dsimp only [g3p, g3L]; rw [abs_of_neg hu.2, Real.sign_of_neg hu.2]; ring
  have h0 : g3L 0 = -(p - 2) := by
    dsimp only [g3L]; rw [neg_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0)]; ring
  rw [heq]
  linarith [hmono ⟨hu.1.le, hu.2.le⟩ ⟨by norm_num, le_rfl⟩ hu.2]

private lemma g3p_pos_on_Ioo {p : ℝ} (hp : 2 < p) :
    ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < g3p p u := by
  let g3R : ℝ → ℝ := fun u ↦ u ^ (p - 1) - (p - 1) * u + (p - 2)
  have hcont : ContinuousOn g3R (Set.Icc 0 1) :=
    (((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).sub
      (continuous_const.mul continuous_id)).add continuous_const).continuousOn
  have hderiv : ∀ u ∈ interior (Set.Icc (0 : ℝ) 1), deriv g3R u < 0 := by
    intro u hu
    rw [interior_Icc] at hu
    have hd : HasDerivAt g3R ((p - 1) * (u ^ (p - 2) - 1)) u := by
      have hd1 := Real.hasDerivAt_rpow_const (x := u) (p := p - 1) (Or.inl hu.1.ne')
      exact ((hd1.sub ((hasDerivAt_id u).const_mul (p - 1))).add_const (p - 2)).congr_deriv
        (by rw [show p - 1 - 1 = p - 2 by ring]; ring)
    rw [hd.deriv]
    have hpow_lt : u ^ (p - 2) < 1 := Real.rpow_lt_one hu.1.le hu.2 (sub_pos.mpr hp)
    nlinarith [sub_pos.mpr hp]
  have hanti : StrictAntiOn g3R (Set.Icc 0 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 1) hcont hderiv
  intro u hu
  have heq : g3p p u = g3R u := by
    dsimp only [g3p, g3R]; rw [abs_of_pos hu.1, Real.sign_of_pos hu.1, mul_one]
  have h1 : g3R 1 = 0 := by dsimp only [g3R]; simp; ring
  rw [heq]
  linarith [hanti ⟨hu.1.le, hu.2.le⟩ ⟨by norm_num, le_rfl⟩ hu.2]

private lemma g2p_neg_on_Ico {p : ℝ} (hp : 2 < p) :
    ∀ u ∈ Set.Ico (-1 : ℝ) 1, g2p p u < 0 := by
  have hmonoL : StrictMonoOn (g2p p) (Set.Icc (-1) 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 0)
      (g2p_continuous hp).continuousOn fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hasDerivAt_g2p_of_ne_zero hu.2.ne).deriv, Real.sign_of_neg hu.2]
    nlinarith [g3p_neg_on_Ioo hp u hu, show (0 : ℝ) < p by linarith]
  have hmonoR : StrictMonoOn (g2p p) (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (g2p_continuous hp).continuousOn fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hasDerivAt_g2p_of_ne_zero hu.1.ne').deriv, Real.sign_of_pos hu.1]
    nlinarith [g3p_pos_on_Ioo hp u hu, show (0 : ℝ) < p by linarith]
  intro u hu
  rcases le_or_gt u 0 with hu0 | hu0
  · rcases eq_or_lt_of_le hu0 with rfl | hlt
    · rw [g2p_zero hp]; nlinarith
    · have := hmonoL ⟨hu.1, hu0⟩ ⟨by norm_num, le_rfl⟩ hlt
      rw [g2p_zero hp] at this; nlinarith
  · have := hmonoR ⟨hu0.le, hu.2.le⟩ ⟨by norm_num, le_rfl⟩ hu.2
    rwa [g2p_one p] at this

private lemma g1p_analysis {p : ℝ} (hp : 2 < p) :
    ∃ u₀ ∈ Set.Ioo (-1 : ℝ) 0,
      g1p p u₀ = 0 ∧
      StrictMonoOn (g1p p) (Set.Icc (-1) 0) ∧
      StrictAntiOn (g1p p) (Set.Icc 0 1) ∧
      (∀ u ∈ Set.Ico (-1 : ℝ) u₀, g1p p u < 0) ∧
      (∀ u ∈ Set.Ioc u₀ 0, 0 < g1p p u) ∧
      (∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < g1p p u) := by
  have hmonoL : StrictMonoOn (g1p p) (Set.Icc (-1) 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 0)
      (g1p_continuous hp).continuousOn fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hasDerivAt_g1p_of_ne_zero hu.2.ne).deriv, Real.sign_of_neg hu.2]
    have hpow : 0 < |u| ^ (p - 3) := Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _
    have hg2 : g2p p u < 0 := g2p_neg_on_Ico hp u ⟨hu.1.le, by linarith [hu.2]⟩
    exact mul_pos_of_neg_of_neg (by nlinarith) hg2
  have hantiR : StrictAntiOn (g1p p) (Set.Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (g1p_continuous hp).continuousOn fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hasDerivAt_g1p_of_ne_zero hu.1.ne').deriv, Real.sign_of_pos hu.1]
    have hpow : 0 < |u| ^ (p - 3) := Real.rpow_pos_of_pos (abs_pos.mpr hu.1.ne') _
    have hg2 : g2p p u < 0 := g2p_neg_on_Ico hp u ⟨by linarith [hu.1], hu.2⟩
    exact mul_neg_of_pos_of_neg (by nlinarith) hg2
  have hneg1 : g1p p (-1) < 0 := by rw [g1p_neg_one]; nlinarith
  have h0 : (0 : ℝ) < g1p p 0 := by rw [g1p_zero hp]; norm_num
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0)
    (g1p_continuous hp).continuousOn ⟨hneg1.le, h0.le⟩
  have hu₀_Ioo : u₀ ∈ Set.Ioo (-1 : ℝ) 0 := by
    refine ⟨lt_of_le_of_ne hu₀_mem.1 ?_, lt_of_le_of_ne hu₀_mem.2 ?_⟩ <;>
      · rintro rfl; linarith
  refine ⟨u₀, hu₀_Ioo, hu₀_eq, hmonoL, hantiR, ?_, ?_, ?_⟩
  · intro u hu; rw [← hu₀_eq]
    exact hmonoL ⟨hu.1, hu.2.le.trans hu₀_Ioo.2.le⟩ hu₀_mem hu.2
  · intro u hu; rw [← hu₀_eq]
    exact hmonoL hu₀_mem ⟨hu₀_Ioo.1.le.trans hu.1.le, hu.2⟩ hu.1
  · intro u hu
    have := hantiR ⟨hu.1, hu.2.le⟩ ⟨by norm_num, le_rfl⟩ hu.2
    rwa [g1p_one p] at this

end TechnicalLemma

/-- `gp p 0 = 1` for `2 < p`. -/
theorem gp_zero {p : ℝ} (hp : 2 < p) : gp p 0 = 1 := by
  rw [gp_eq_g1p_neg hp le_rfl, neg_zero, g1p_zero hp]

/-- `gp p 1 = 4 * p * (2 - p)` for `2 < p`. -/
theorem gp_one {p : ℝ} (hp : 2 < p) : gp p 1 = 4 * p * (2 - p) := by
  rw [gp_eq_g1p_neg hp zero_le_one, g1p_neg_one]

/-- Sign and interiority properties of any root `v₀ ∈ [0, 1]` of `gp p` (`2 < p`). -/
theorem gp_sign_at_root {p : ℝ} (hp : 2 < p) {v₀ : ℝ} (hv₀ : v₀ ∈ Set.Icc (0 : ℝ) 1)
    (hroot : gp p v₀ = 0) :
    v₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ u ∈ Set.Ico (0 : ℝ) v₀, 0 < gp p u) ∧
      (∀ u ∈ Set.Ioc v₀ 1, gp p u < 0) := by
  obtain ⟨u₀, hu₀_Ioo, hu₀_eq, hmonoL, _, hlt, hgt, _⟩ := g1p_analysis hp
  have hv₀_eq : v₀ = -u₀ := by
    have hneg_mem : -v₀ ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith [hv₀.2], by linarith [hv₀.1]⟩
    have hg1_eq : g1p p (-v₀) = g1p p u₀ := by
      rw [← gp_eq_g1p_neg hp hv₀.1, hroot, hu₀_eq]
    linarith [hmonoL.injOn hneg_mem ⟨hu₀_Ioo.1.le, hu₀_Ioo.2.le⟩ hg1_eq]
  subst hv₀_eq
  refine ⟨⟨neg_pos.mpr hu₀_Ioo.2, neg_lt.mpr hu₀_Ioo.1⟩, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rw [gp_eq_g1p_neg hp hu.1]
    exact hgt (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · rw [gp_eq_g1p_neg hp (by linarith [hu.1, hu₀_Ioo.2])]
    exact hlt (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- For `2 < p`, `gp p` has a unique root in `[0, 1]`. -/
theorem existsUnique_root_gp {p : ℝ} (hp : 2 < p) :
    ∃! v₀ ∈ Set.Icc (0 : ℝ) 1, gp p v₀ = 0 := by
  obtain ⟨u₀, hu₀_Ioo, hu₀_eq, hmonoL, _, _, _, _⟩ := g1p_analysis hp
  refine ⟨-u₀, ⟨⟨by linarith [hu₀_Ioo.2], by linarith [hu₀_Ioo.1]⟩, ?_⟩, fun v hv ↦ ?_⟩
  · rw [gp_eq_g1p_neg hp (by linarith [hu₀_Ioo.2]), neg_neg, hu₀_eq]
  · have hmem : -v ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith [hv.1.2], by linarith [hv.1.1]⟩
    have heq : g1p p (-v) = g1p p u₀ := by
      rw [← gp_eq_g1p_neg hp hv.1.1, hv.2, hu₀_eq]
    linarith [hmonoL.injOn hmem ⟨hu₀_Ioo.1.le, hu₀_Ioo.2.le⟩ heq]

/-- **Proposition 4.3(i) (`technical lemma`)**: for `2 < p`, `fp p` is quasiconcave on `[-1, 1]`
and uniquely maximized at a point `u₀ ∈ (-1, 0)`, which is the unique stationary point of `fp p`
on `(-1, 0)`, while `-u₀` is the unique root of `gp p` on `[0, 1]`. -/
theorem technical_lemma_part_one {p : ℝ} (hp : 2 < p) :
    QuasiconcaveOn ℝ (Set.Icc (-1) 1) (fp p) ∧
    (∃! u₀ ∈ Set.Icc (-1 : ℝ) 1, IsMaxOn (fp p) (Set.Icc (-1) 1) u₀) ∧
    ∀ u₀ ∈ Set.Icc (-1 : ℝ) 1, IsMaxOn (fp p) (Set.Icc (-1) 1) u₀ →
      u₀ ∈ Set.Ioo (-1) 0 ∧
      (∀ u ∈ Set.Ioo (-1) 0, deriv (fp p) u = 0 ↔ u = u₀) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, gp p u = 0 ↔ u = -u₀) := by
  obtain ⟨u₀, hu₀_Ioo, hu₀_eq, hmonoL_g1, _, hlt, hgt_L, hgt_R⟩ := g1p_analysis hp
  have hu₀_Icc : u₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨hu₀_Ioo.1.le, by linarith [hu₀_Ioo.2]⟩
  have hfp_mono : StrictMonoOn (fp p) (Set.Icc (-1) u₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-1) u₀)
      (fp_continuous (by linarith)).continuousOn fun u hu ↦ ?_
    rw [interior_Icc] at hu
    have hu0 : u ≠ 0 := by linarith [hu.2, hu₀_Ioo.2]
    have hu1 : u ≠ 1 := by linarith [hu.2, hu₀_Ioo.2]
    rw [(hasDerivAt_fp_of_ne_zero (by linarith) hu0 hu1).deriv]
    have hg1 : g1p p u < 0 := hlt u ⟨hu.1.le, hu.2⟩
    exact div_pos (by nlinarith) (sq_pos_of_pos (fpDen_pos (by linarith) hu1))
  have hfp_anti_L : StrictAntiOn (fp p) (Set.Icc u₀ 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc u₀ 0)
      (fp_continuous (by linarith)).continuousOn fun u hu ↦ ?_
    rw [interior_Icc] at hu
    have hu1 : u ≠ 1 := ne_of_lt (hu.2.trans zero_lt_one)
    rw [(hasDerivAt_fp_of_ne_zero (by linarith) hu.2.ne hu1).deriv]
    have hg1 : 0 < g1p p u := hgt_L u ⟨hu.1, hu.2.le⟩
    exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos (fpDen_pos (by linarith) hu1))
  have hfp_anti_R : StrictAntiOn (fp p) (Set.Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (fp_continuous (by linarith)).continuousOn fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hasDerivAt_fp_of_ne_zero (by linarith) hu.1.ne' hu.2.ne).deriv]
    have hg1 : 0 < g1p p u := hgt_R u ⟨hu.1.le, hu.2⟩
    exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos (fpDen_pos (by linarith) hu.2.ne))
  have hfp_anti : StrictAntiOn (fp p) (Set.Icc u₀ 1) := by
    intro x hx y hy hxy
    rcases le_or_gt y 0 with hy0 | hy0
    · exact hfp_anti_L ⟨hx.1, hxy.le.trans hy0⟩ ⟨hx.1.trans hxy.le, hy0⟩ hxy
    · rcases le_or_gt 0 x with hx0 | hx0
      · exact hfp_anti_R ⟨hx0, hx.2⟩ ⟨hy0.le, hy.2⟩ hxy
      · exact (hfp_anti_R ⟨le_rfl, by norm_num⟩ ⟨hy0.le, hy.2⟩ hy0).trans
          (hfp_anti_L ⟨hx.1, hx0.le⟩ ⟨hu₀_Ioo.2.le, le_rfl⟩ hx0)
  have hu₀_max : IsMaxOn (fp p) (Set.Icc (-1) 1) u₀ := by
    intro x hx
    rcases lt_trichotomy x u₀ with hlt_x | rfl | hgt_x
    · exact (hfp_mono ⟨hx.1, hlt_x.le⟩ ⟨hu₀_Ioo.1.le, le_rfl⟩ hlt_x).le
    · exact le_rfl
    · exact (hfp_anti ⟨le_rfl, hu₀_Icc.2⟩ ⟨hgt_x.le, hx.2⟩ hgt_x).le
  have hquasi : QuasiconcaveOn ℝ (Set.Icc (-1) 1) (fp p) := by
    rw [quasiconcaveOn_iff_min_le]
    refine ⟨convex_Icc (-1) 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hseg : a • x + b • y ∈ uIcc x y := by
      rw [← segment_eq_uIcc]; exact ⟨a, b, ha, hb, hab, rfl⟩
    have hbounds : min x y ≤ a • x + b • y ∧ a • x + b • y ≤ max x y := hseg
    rcases le_or_gt (a • x + b • y) u₀ with hz0 | hz0
    · by_cases hxy : x ≤ y
      · rw [min_eq_left hxy] at hbounds
        exact (min_le_left _ _).trans
          (hfp_mono.monotoneOn ⟨hx.1, hbounds.1.trans hz0⟩ ⟨hx.1.trans hbounds.1, hz0⟩ hbounds.1)
      · rw [min_eq_right (le_of_not_ge hxy)] at hbounds
        exact (min_le_right _ _).trans
          (hfp_mono.monotoneOn ⟨hy.1, hbounds.1.trans hz0⟩ ⟨hy.1.trans hbounds.1, hz0⟩ hbounds.1)
    · by_cases hxy : x ≤ y
      · rw [max_eq_right hxy] at hbounds
        exact (min_le_right _ _).trans
          (hfp_anti.antitoneOn ⟨hz0.le, hbounds.2.trans hy.2⟩ ⟨hz0.le.trans hbounds.2, hy.2⟩
            hbounds.2)
      · rw [max_eq_left (le_of_not_ge hxy)] at hbounds
        exact (min_le_left _ _).trans
          (hfp_anti.antitoneOn ⟨hz0.le, hbounds.2.trans hx.2⟩ ⟨hz0.le.trans hbounds.2, hx.2⟩
            hbounds.2)
  have huniq : ∀ y ∈ Set.Icc (-1 : ℝ) 1, IsMaxOn (fp p) (Set.Icc (-1) 1) y → y = u₀ := by
    intro y hy hym
    have hle : fp p u₀ ≤ fp p y := isMaxOn_iff.mp hym u₀ hu₀_Icc
    rcases lt_trichotomy y u₀ with h | rfl | h
    · exact absurd hle (not_le_of_gt (hfp_mono ⟨hy.1, h.le⟩ ⟨hu₀_Ioo.1.le, le_rfl⟩ h))
    · rfl
    · exact absurd hle (not_le_of_gt (hfp_anti ⟨le_rfl, hu₀_Icc.2⟩ ⟨h.le, hy.2⟩ h))
  refine ⟨hquasi, ⟨u₀, ⟨hu₀_Icc, hu₀_max⟩, fun y hy ↦ huniq y hy.1 hy.2⟩, fun u hu hmax ↦ ?_⟩
  obtain rfl := huniq u hu hmax
  refine ⟨hu₀_Ioo, fun x hx ↦ ?_, fun v hv ↦ ?_⟩
  · have hx1 : x ≠ 1 := ne_of_lt (hx.2.trans zero_lt_one)
    rw [(hasDerivAt_fp_of_ne_zero (by linarith) hx.2.ne hx1).deriv]
    have hden_ne : (fpDen p x) ^ 2 ≠ 0 := pow_ne_zero 2 (fpDen_pos (by linarith) hx1).ne'
    rw [div_eq_zero_iff, or_iff_left hden_ne, neg_mul, neg_eq_zero, mul_eq_zero,
      or_iff_right (by linarith)]
    exact ⟨fun hg ↦ hmonoL_g1.injOn ⟨hx.1.le, hx.2.le⟩ ⟨hu₀_Ioo.1.le, hu₀_Ioo.2.le⟩
      (hg.trans hu₀_eq.symm), fun heq ↦ heq ▸ hu₀_eq⟩
  · have hmem : -v ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    rw [gp_eq_g1p_neg hp hv.1]
    constructor
    · intro hgp
      have hnv := hmonoL_g1.injOn hmem ⟨hu₀_Ioo.1.le, hu₀_Ioo.2.le⟩ (hgp.trans hu₀_eq.symm)
      linarith
    · intro hveq; rw [hveq, neg_neg, hu₀_eq]

section TechnicalLemmaTwo

private noncomputable def g1pq (p q v : ℝ) : ℝ :=
  (v ^ q + q * v + (q - 1)) * ((p - 1) * v ^ p + p * v ^ (p - 1) + 1) -
    (v ^ p + p * v + (p - 1)) * ((q - 1) * v ^ q + q * v ^ (q - 1) + 1)

private noncomputable def g2pq (p q v : ℝ) : ℝ :=
  p * (q - 1) * (1 - v ^ (q - p + 1)) + q * (p - 1) * (v - v ^ (q - p))

private lemma fp_neg_eq_of_pos {r v : ℝ} (hv : 0 < v) :
    fp r (-v) = (v ^ r + r * v + (r - 1)) / ((r - 1) * v ^ r + r * v ^ (r - 1) + 1) := by
  rw [fp_eq_div_of_ne_one (by linarith : -v ≠ 1)]
  dsimp only [fpNum, fpDen]
  rw [abs_neg, abs_of_pos hv, Real.sign_of_neg (neg_lt_zero.mpr hv)]; ring

private lemma fpDen_neg_pos {r v : ℝ} (hr : 1 < r) (hv : 0 < v) :
    0 < (r - 1) * v ^ r + r * v ^ (r - 1) + 1 := by
  have h := fpDen_pos hr (by linarith : -v ≠ 1)
  dsimp only [fpDen] at h
  rw [abs_neg, abs_of_pos hv, Real.sign_of_neg (neg_lt_zero.mpr hv)] at h
  linarith

private lemma fp_neg_sub_fp_neg {p q v : ℝ} (hp : 1 < p) (hq : 1 < q) (hv : 0 < v) :
    fp q (-v) - fp p (-v) =
      g1pq p q v / (((q - 1) * v ^ q + q * v ^ (q - 1) + 1) *
        ((p - 1) * v ^ p + p * v ^ (p - 1) + 1)) := by
  rw [fp_neg_eq_of_pos hv, fp_neg_eq_of_pos hv]
  dsimp only [g1pq]
  field_simp [(fpDen_neg_pos hp hv).ne', (fpDen_neg_pos hq hv).ne']

private lemma g2pq_identity {p q v : ℝ} (hv : 0 < v) :
    v ^ (p - 1) * (v + 1) * g2pq p q v =
      g1pq p q v + (q - p) * (v + 1) * (v ^ (p + q - 1) - 1) := by
  set x := v ^ (p - 1)
  set y := v ^ (q - p)
  have h1 : v ^ p = x * v := by rw [← Real.rpow_add_one hv.ne']; congr 1; ring
  have h2 : v ^ (q - 1) = x * y := by rw [← Real.rpow_add hv]; congr 1; ring
  have h3 : v ^ q = x * y * v := by
    rw [← Real.rpow_add hv, ← Real.rpow_add_one hv.ne']; congr 1; ring
  have h4 : v ^ (q - p + 1) = y * v := by rw [← Real.rpow_add_one hv.ne']
  have h5 : v ^ (p + q - 1) = x ^ 2 * y * v := by
    rw [← Real.rpow_two x, ← Real.rpow_mul hv.le, ← Real.rpow_add hv,
      ← Real.rpow_add_one hv.ne']
    congr 1; ring
  dsimp only [g1pq, g2pq]
  rw [h1, h2, h3, h4, h5]
  ring

private lemma g2pq_pos_of_sub_lt_one {p q : ℝ} (hp : 2 < p) (hpq : p < q) (hq1 : q - p < 1) :
    ∀ v ∈ Set.Ioo (0 : ℝ) 1, 0 < g2pq p q v := by
  let s1 : ℝ := p * (q - 1) * (q - p + 1)
  let s2 : ℝ := q * (p - 1) * (p - q + 1)
  have hs1 : 0 < s1 := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hs2 : 0 < s2 := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hs_lt : s2 < s1 := by
    have hdiff : s1 - s2 = (q - p) * (p * (q - 1) + q * (p - 1) + 1) := by
      dsimp only [s1, s2]; ring
    linarith [mul_pos (sub_pos.mpr hpq) (by nlinarith : 0 < p * (q - 1) + q * (p - 1) + 1)]
  let ubar : ℝ := s2 / s1
  have hubar_pos : 0 < ubar := div_pos hs2 hs1
  have hubar_lt : ubar < 1 := (div_lt_one hs1).mpr hs_lt
  let g2' : ℝ → ℝ := fun v ↦
    -s1 * v ^ (q - p) + q * (p - 1) - q * (p - 1) * (q - p) * v ^ (q - p - 1)
  let g2'' : ℝ → ℝ := fun v ↦ (q - p) * v ^ (q - p - 2) * (s2 - s1 * v)
  have hg2_deriv : ∀ v ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (g2pq p q) (g2' v) v := by
    intro v hv
    have hd1 := ((hasDerivAt_const v (1 : ℝ)).sub
      (Real.hasDerivAt_rpow_const (p := q - p + 1) (Or.inl hv.1.ne'))).const_mul (p * (q - 1))
    have hd2 := ((hasDerivAt_id v).sub
      (Real.hasDerivAt_rpow_const (p := q - p) (Or.inl hv.1.ne'))).const_mul (q * (p - 1))
    refine (hd1.add hd2).congr_deriv ?_
    dsimp only [g2', s1]; simp only [add_sub_cancel_right]; ring
  have hg2'_deriv : ∀ v ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g2' (g2'' v) v := by
    intro v hv
    have hd1 := (Real.hasDerivAt_rpow_const (x := v) (p := q - p)
      (Or.inl hv.1.ne')).const_mul (-s1)
    have hd2 := (Real.hasDerivAt_rpow_const (x := v) (p := q - p - 1)
      (Or.inl hv.1.ne')).const_mul (q * (p - 1) * (q - p))
    refine ((hd1.add_const (q * (p - 1))).sub hd2).congr_deriv ?_
    have hv_eq : v ^ (q - p - 1) = v ^ (q - p - 2) * v := by
      rw [← Real.rpow_add_one hv.1.ne']; congr 1; ring
    dsimp only [g2'', s2]; rw [hv_eq, show q - p - 1 - 1 = q - p - 2 by ring]; ring
  have hg2'_cont : ContinuousOn g2' (Set.Ioi 0) :=
    (((continuousOn_id.rpow_const fun _ hv ↦ Or.inl (Set.mem_Ioi.mp hv).ne').const_mul (-s1)).add
      continuousOn_const).sub
      ((continuousOn_id.rpow_const fun _ hv ↦ Or.inl (Set.mem_Ioi.mp hv).ne').const_mul
        (q * (p - 1) * (q - p)))
  have hs1u : s1 * ubar = s2 := mul_div_cancel₀ s2 hs1.ne'
  have hg2'_mono : StrictMonoOn g2' (Set.Ioc 0 ubar) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 ubar)
      (hg2'_cont.mono fun v hv ↦ hv.1) fun v hv ↦ ?_
    rw [interior_Ioc] at hv
    rw [(hg2'_deriv v ⟨hv.1, hv.2.trans hubar_lt⟩).deriv]
    have hsub : 0 < s2 - s1 * v := by linarith [mul_lt_mul_of_pos_left hv.2 hs1]
    dsimp only [g2'']
    exact mul_pos (mul_pos (sub_pos.mpr hpq) (Real.rpow_pos_of_pos hv.1 _)) hsub
  have hg2'_anti : StrictAntiOn g2' (Set.Ico ubar 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico ubar 1)
      (hg2'_cont.mono fun v hv ↦ hubar_pos.trans_le hv.1) fun v hv ↦ ?_
    rw [interior_Ico] at hv
    rw [(hg2'_deriv v ⟨hubar_pos.trans hv.1, hv.2⟩).deriv]
    have hsub : s2 - s1 * v < 0 := by linarith [mul_lt_mul_of_pos_left hv.1 hs1]
    dsimp only [g2'']
    exact mul_neg_of_pos_of_neg
      (mul_pos (sub_pos.mpr hpq) (Real.rpow_pos_of_pos (hubar_pos.trans hv.1) _)) hsub
  have hubar_val : g2' ubar < 0 := by
    have hpow : ubar ^ (q - p) = ubar ^ (q - p - 1) * ubar := by
      rw [← Real.rpow_add_one hubar_pos.ne', sub_add_cancel]
    have hcalc : g2' ubar = q * (p - 1) * (1 - ubar ^ (q - p - 1)) := by
      dsimp only [g2']; rw [hpow]
      calc
        -s1 * (ubar ^ (q - p - 1) * ubar) + q * (p - 1) -
            q * (p - 1) * (q - p) * ubar ^ (q - p - 1)
            = -(s1 * ubar) * ubar ^ (q - p - 1) + q * (p - 1) -
                q * (p - 1) * (q - p) * ubar ^ (q - p - 1) := by ring
        _ = -s2 * ubar ^ (q - p - 1) + q * (p - 1) -
                q * (p - 1) * (q - p) * ubar ^ (q - p - 1) := by rw [hs1u]
        _ = q * (p - 1) * (1 - ubar ^ (q - p - 1)) := by dsimp only [s2]; ring
    rw [hcalc]
    have hpow_gt : 1 < ubar ^ (q - p - 1) := by
      have hpos_pow := Real.rpow_lt_one hubar_pos.le hubar_lt (by linarith : 0 < 1 - (q - p))
      rw [show q - p - 1 = -(1 - (q - p)) by ring, Real.rpow_neg hubar_pos.le]
      exact (one_lt_inv₀ (Real.rpow_pos_of_pos hubar_pos _)).mpr hpos_pow
    nlinarith [mul_pos (by linarith : 0 < q) (sub_pos.mpr (by linarith : 1 < p))]
  have hg2'_neg : ∀ v ∈ Set.Ioo (0 : ℝ) 1, g2' v < 0 := fun v hv ↦ by
    rcases le_or_gt v ubar with hle | hgt
    · exact (hg2'_mono.monotoneOn ⟨hv.1, hle⟩ ⟨hubar_pos, le_rfl⟩ hle).trans_lt hubar_val
    · exact (hg2'_anti.antitoneOn ⟨le_rfl, hubar_lt⟩ ⟨hgt.le, hv.2⟩ hgt.le).trans_lt hubar_val
  have hg2_cont : ContinuousOn (g2pq p q) (Set.Icc 0 1) :=
    ((continuous_const.mul (continuous_const.sub (continuous_id.rpow_const fun _ ↦
      Or.inr (by linarith)))).add (continuous_const.mul (continuous_id.sub
        (continuous_id.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hpq).le)))).continuousOn
  have hg2_anti : StrictAntiOn (g2pq p q) (Set.Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) hg2_cont fun v hv ↦ ?_
    rw [interior_Icc] at hv; rw [(hg2_deriv v hv).deriv]; exact hg2'_neg v hv
  intro v hv
  have h1 : g2pq p q 1 = 0 := by dsimp only [g2pq]; simp
  linarith [hg2_anti ⟨hv.1.le, hv.2.le⟩ ⟨by norm_num, le_rfl⟩ hv.2]

end TechnicalLemmaTwo

/-- **Proposition 4.3(ii) (`technical lemma`)**: for `2 < p < q` and `u ∈ (-1, 0)`,
`fp p u < fp q u`. -/
theorem technical_lemma_part_two {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    ∀ u ∈ Set.Ioo (-1 : ℝ) 0, fp p u < fp q u := by
  intro u hu
  set v := -u
  have hv : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨neg_pos.mpr hu.2, by linarith [hu.1]⟩
  have hg2 : 0 < g2pq p q v := by
    by_cases hge : 1 ≤ q - p
    · have h1 : 0 < 1 - v ^ (q - p + 1) :=
        sub_pos.mpr (Real.rpow_lt_one hv.1.le hv.2 (by linarith))
      have h2 : 0 ≤ v - v ^ (q - p) := by
        rw [sub_nonneg]; nth_rw 2 [← Real.rpow_one v]
        exact Real.rpow_le_rpow_of_exponent_ge hv.1 hv.2.le hge
      have ht1 := mul_pos (mul_pos (by linarith : 0 < p) (by linarith : 0 < q - 1)) h1
      have ht2 := mul_nonneg (mul_nonneg (by linarith : 0 ≤ q) (by linarith : 0 ≤ p - 1)) h2
      dsimp only [g2pq]; linarith
    · exact g2pq_pos_of_sub_lt_one hp hpq (lt_of_not_ge hge) v hv
  have hg1 : 0 < g1pq p q v := by
    have hlhs : 0 < v ^ (p - 1) * (v + 1) * g2pq p q v :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos hv.1 _) (by linarith [hv.1])) hg2
    have hrem : (q - p) * (v + 1) * (v ^ (p + q - 1) - 1) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hpq) (by linarith [hv.1]))
        (sub_neg.mpr (Real.rpow_lt_one hv.1.le hv.2 (by linarith)))
    linarith [g2pq_identity (p := p) (q := q) hv.1]
  have hdiff : 0 < fp q (-v) - fp p (-v) := by
    rw [fp_neg_sub_fp_neg (by linarith) (by linarith) hv.1]
    exact div_pos hg1 (mul_pos (fpDen_neg_pos (by linarith) hv.1)
      (fpDen_neg_pos (by linarith) hv.1))
  simpa [v] using hdiff

/-! ### 4. Corollary 4.4, Algorithm 1, and Corollary 4.5 -/

/-- **Corollary 4.4 (`corollary to lemmas`)**: for `2 < p`, `0 < α(|·|^p)`,
`α(|·|^p) = (sSup (fp p '' (-1, 0)))⁻¹`, and `α(|·|^p) = (fp p (-u₀))⁻¹` for the unique
root `u₀ ∈ [0, 1]` of `gp p`. -/
theorem bregmanSymmetryCoeff_absPow_eq_inv_max {p : ℝ} (hp : 2 < p) :
    0 < bregmanSymmetryCoeff (absPow p) ∧
    bregmanSymmetryCoeff (absPow p) = (sSup (fp p '' Set.Ioo (-1 : ℝ) 0))⁻¹ ∧
    ∀ u₀ ∈ Set.Icc (0 : ℝ) 1, gp p u₀ = 0 →
      bregmanSymmetryCoeff (absPow p) = (fp p (-u₀))⁻¹ := by
  obtain ⟨hquasi, ⟨v₀, ⟨hv₀_mem, hv₀_max⟩, _⟩, hprops⟩ := technical_lemma_part_one hp
  obtain ⟨hv₀_Ioo, _, hgp_iff⟩ := hprops v₀ hv₀_mem hv₀_max
  have hp1 : 1 < p := by linarith
  have hfp_m1 : fp p (-1) = 1 := fp_neg_one hp1
  have hge_one : ∀ u ∈ Set.Icc (-1 : ℝ) 1, 1 ≤ fp p u := by
    intro u hu
    have hseg : u ∈ segment ℝ (-1 : ℝ) 1 := by
      rw [segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1)]; exact hu
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
    have hmin := (quasiconcaveOn_iff_min_le.mp hquasi).2
      (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1) (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1)
      ha hb hab
    simpa [hfp_m1, fp_one] using hmin
  have hleast_inv : IsLeast ((fun u ↦ min (fp p u) (fp p u)⁻¹) '' Set.Icc (-1) 1)
      (fp p v₀)⁻¹ := by
    refine ⟨⟨v₀, hv₀_mem, ?_⟩, ?_⟩
    · have hv1 : 1 ≤ fp p v₀ := hge_one v₀ hv₀_mem
      exact min_eq_right ((inv_le_one_of_one_le₀ hv1).trans hv1)
    · rintro r ⟨u, hu, rfl⟩
      dsimp only
      have hu1 : 1 ≤ fp p u := hge_one u hu
      rw [min_eq_right ((inv_le_one_of_one_le₀ hu1).trans hu1)]
      exact inv_anti₀ (fp_pos hp1 u) (hv₀_max hu)
  have hcoeff_eq : bregmanSymmetryCoeff (absPow p) = (fp p v₀)⁻¹ :=
    (bregmanSymmetryCoeff_absPow_eq_compact_min hp1).1.unique hleast_inv
  have hgreatest : IsGreatest (fp p '' Set.Ioo (-1 : ℝ) 0) (fp p v₀) :=
    ⟨⟨v₀, hv₀_Ioo, rfl⟩, fun r ⟨u, hu, hru⟩ ↦ hru ▸ hv₀_max ⟨hu.1.le, by linarith [hu.2]⟩⟩
  refine ⟨hcoeff_eq ▸ inv_pos.mpr (fp_pos hp1 v₀), ?_, fun u₀ hu₀ hgp ↦ ?_⟩
  · rw [hcoeff_eq, hgreatest.csSup_eq]
  · rw [hcoeff_eq, (hgp_iff u₀ hu₀).mp hgp, neg_neg]

private lemma bregmanSymmetryCoeff_absPow_two :
    bregmanSymmetryCoeff (absPow 2) = 1 := by
  have hcompact := (bregmanSymmetryCoeff_absPow_eq_compact_min (p := 2) (by norm_num)).1
  have hconst : (fun u ↦ min (fp 2 u) (fp 2 u)⁻¹) '' Set.Icc (-1) 1 = {1} := by
    ext r
    simp only [mem_image, mem_Icc, mem_singleton_iff]
    exact ⟨fun ⟨u, _, h⟩ ↦ h ▸ by simp [fp_two_eq_one],
      fun h ↦ ⟨0, by norm_num, h ▸ by simp [fp_two_eq_one]⟩⟩
  rw [hconst] at hcompact
  exact mem_singleton_iff.mp hcompact.1

/-- **Algorithm 1 Correctness (`alg:compute symmetry for 1d norm`)**: for `p > 1`, either `p = 2`
and `α(|·|^p) = 1`, or `p' := if p < 2 then p / (p - 1) else p` satisfies `p' > 2` and `gp p'`
satisfies the bisection hypotheses (`gp p' 0 > 0`, `gp p' 1 < 0`, continuous on `[0, 1]`, unique
root `u₀ ∈ [0, 1]`) with `α(|·|^p) = (fp p' (-u₀))⁻¹`. -/
theorem algorithm1_correctness {p : ℝ} (hp : 1 < p) :
    (p = 2 → bregmanSymmetryCoeff (absPow p) = 1) ∧
    (p ≠ 2 →
      let p' : ℝ := if p < 2 then p / (p - 1) else p
      2 < p' ∧ 0 < gp p' 0 ∧ gp p' 1 < 0 ∧ ContinuousOn (gp p') (Set.Icc 0 1) ∧
        (∃! u₀ ∈ Set.Icc (0 : ℝ) 1, gp p' u₀ = 0) ∧
        ∀ u₀ ∈ Set.Icc (0 : ℝ) 1, gp p' u₀ = 0 →
          bregmanSymmetryCoeff (absPow p) = (fp p' (-u₀))⁻¹) := by
  refine ⟨fun hp2 ↦ hp2 ▸ bregmanSymmetryCoeff_absPow_two, fun hpne ↦ ?_⟩
  dsimp only
  set p' : ℝ := if p < 2 then p / (p - 1) else p
  have hp' : 2 < p' := by
    dsimp only [p']
    split_ifs with hlt
    · rw [lt_div_iff₀ (sub_pos.mpr hp)]; linarith
    · exact lt_of_le_of_ne (not_lt.mp hlt) hpne.symm
  have hcoeff : bregmanSymmetryCoeff (absPow p) = bregmanSymmetryCoeff (absPow p') := by
    by_cases hlt : p < 2
    · simpa [p', hlt] using bregmanSymmetryCoeff_absPow_conj hp
    · simp [p', hlt]
  have hcont : ContinuousOn (gp p') (Set.Icc 0 1) :=
    ((g1p_continuous hp').comp continuous_neg).continuousOn.congr
      fun _ hz ↦ gp_eq_g1p_neg hp' hz.1
  refine ⟨hp', ?_, ?_, hcont, existsUnique_root_gp hp', fun u₀ hu₀ hgp ↦ ?_⟩
  · rw [gp_zero hp']; norm_num
  · rw [gp_one hp']; nlinarith
  · rw [hcoeff]; exact (bregmanSymmetryCoeff_absPow_eq_inv_max hp').2.2 u₀ hu₀ hgp

private lemma bregmanSymmetryCoeff_absPow_strictAntiOn :
    StrictAntiOn (fun p : ℝ ↦ bregmanSymmetryCoeff (absPow p)) (Set.Ici 2) := by
  intro p hp q hq hpq
  dsimp only
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hp) with rfl | hp2
  · rw [bregmanSymmetryCoeff_absPow_two]
    have hq1 : 1 < q := by linarith
    have hle := ((bregmanSymmetryCoeff_absPow_eq_compact_min hq1).1.2
      ⟨0, by norm_num, rfl⟩).trans (min_le_right _ _)
    have hfp0 : fp q 0 = q - 1 := by
      rw [fp_eq_div_of_ne_one zero_ne_one]
      simp [fpNum, fpDen, Real.zero_rpow (by linarith : q ≠ 0)]
    rw [hfp0] at hle
    exact hle.trans_lt (inv_lt_one_of_one_lt₀ (by linarith))
  · obtain ⟨_, hsu_p, _⟩ := bregmanSymmetryCoeff_absPow_eq_inv_max hp2
    have hq2 : 2 < q := hp2.trans hpq
    obtain ⟨_, hsu_q, _⟩ := bregmanSymmetryCoeff_absPow_eq_inv_max hq2
    obtain ⟨_, ⟨u_p, ⟨hu_p_mem, hu_p_max⟩, _⟩, hprops_p⟩ := technical_lemma_part_one hp2
    obtain ⟨hu_p_Ioo, _, _⟩ := hprops_p u_p hu_p_mem hu_p_max
    obtain ⟨_, ⟨u_q, ⟨hu_q_mem, hu_q_max⟩, _⟩, hprops_q⟩ := technical_lemma_part_one hq2
    obtain ⟨hu_q_Ioo, _, _⟩ := hprops_q u_q hu_q_mem hu_q_max
    have hgp_p : IsGreatest (fp p '' Set.Ioo (-1 : ℝ) 0) (fp p u_p) :=
      ⟨⟨u_p, hu_p_Ioo, rfl⟩, fun r ⟨u, hu, hru⟩ ↦
        hru ▸ hu_p_max ⟨hu.1.le, by linarith [hu.2]⟩⟩
    have hgp_q : IsGreatest (fp q '' Set.Ioo (-1 : ℝ) 0) (fp q u_q) :=
      ⟨⟨u_q, hu_q_Ioo, rfl⟩, fun r ⟨u, hu, hru⟩ ↦
        hru ▸ hu_q_max ⟨hu.1.le, by linarith [hu.2]⟩⟩
    have hlt_fp : fp p u_p < fp q u_q :=
      (technical_lemma_part_two hp2 hpq u_p hu_p_Ioo).trans_le
        (hu_q_max ⟨hu_p_Ioo.1.le, by linarith [hu_p_Ioo.2]⟩)
    rw [hsu_q, hsu_p, hgp_q.csSup_eq, hgp_p.csSup_eq]
    exact inv_strictAnti₀ (fp_pos (by linarith) u_p) hlt_fp

/-- **Corollary 4.5 (`Monotonically Decreasing Symmetry Coefficient`)**: `p ↦ α(|·|^p)` is
strictly decreasing on `[2, ∞)` and strictly increasing on `(1, 2]`. -/
theorem bregmanSymmetryCoeff_absPow_strictAnti_and_strictMono {q₁ p₁ p₂ q₂ : ℝ}
    (hq₁ : p₁ < q₁) (hp₁ : 2 ≤ p₁) (hp₂ : p₂ ≤ 2) (hq₂ : q₂ < p₂) (hq₂_gt : 1 < q₂) :
    bregmanSymmetryCoeff (absPow q₁) < bregmanSymmetryCoeff (absPow p₁) ∧
      bregmanSymmetryCoeff (absPow q₂) < bregmanSymmetryCoeff (absPow p₂) := by
  refine ⟨bregmanSymmetryCoeff_absPow_strictAntiOn hp₁ (hp₁.trans hq₁.le) hq₁, ?_⟩
  have hp₂_gt : 1 < p₂ := hq₂_gt.trans hq₂
  set p₂' : ℝ := p₂ / (p₂ - 1)
  set q₂' : ℝ := q₂ / (q₂ - 1)
  have hp₂_ge : 2 ≤ p₂' := by rw [le_div_iff₀ (sub_pos.mpr hp₂_gt)]; linarith
  have hlt_conj : p₂' < q₂' := by
    have hp1 : 0 < p₂ - 1 := sub_pos.mpr hp₂_gt
    have hq1 : 0 < q₂ - 1 := sub_pos.mpr hq₂_gt
    dsimp only [p₂', q₂']; rw [div_lt_div_iff₀ hp1 hq1]; nlinarith
  rw [bregmanSymmetryCoeff_absPow_conj hq₂_gt, bregmanSymmetryCoeff_absPow_conj hp₂_gt]
  exact bregmanSymmetryCoeff_absPow_strictAntiOn hp₂_ge (hp₂_ge.trans hlt_conj.le) hlt_conj

end Papers.arxiv_2504_18296
