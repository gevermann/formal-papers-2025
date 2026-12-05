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

public import Papers.arxiv_2504_18296.AppendixPoly
public import Papers.arxiv_2504_18296.PosHomogeneous
public import Papers.arxiv_2504_18296.Symmetry1D

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Closed-Form Values and Section 3 Counterexample for arXiv:2504.18296

Formalization of Table 1 (`sections/1_Introduction.tex`), Section 6 closed-form symmetry
coefficients (`sections/6_Appendix.tex`), and the Section 3 example
(`sections/3_Positively_Homogeneous_Functions.tex`) from Max Nilsson and Pontus Giselsson,
*The Symmetry Coefficient of Positively Homogeneous Functions* (`arXiv:2504.18296`):

1. Exact closed-form symmetry coefficients `α(|·|^p)` for `p ∈ {2, 3, 4, 6, 8, 10}`;
2. Limit `α(piecewiseQuad 1 b) → 0` as `b → 0⁺`;
3. Explicit Section 3 sum potential `H = h* + h_{1,b} + h` with `D_H(x, y) / D_H(y, x) < 0.2676`
   strictly below `min(α(h*), α(h)) = 2 - √3`, proving `α(H) < min(α(h*), α(h))`.
-/

public section

namespace Papers.arxiv_2504_18296

open Filter Metric Set Topology
open PaperLib
open PaperLib.Optimization (bregmanSymmetryCoeff erealBregmanDiv)
open TauCeti (fenchelConjugate)
open VariationalAnalysis (InGamma0 IsLegendre)
open scoped Topology

/-! ### 1. Exact Closed-Form Values (Table 1 and Section 6) -/

/-- Exact symmetry coefficient `α(|·|^2) = 1` from Table 1. -/
theorem bregmanSymmetryCoeff_absPow_two :
    bregmanSymmetryCoeff (absPow 2) = 1 :=
  (algorithm1_correctness (p := 2) (by norm_num)).1 rfl

/-- Exact symmetry coefficient `α(|·|^3) = (1 - √2 · 3^(1/4) + √3) / 2` from Table 1. -/
theorem bregmanSymmetryCoeff_absPow_three :
    bregmanSymmetryCoeff (absPow 3) =
      (1 - Real.sqrt 2 * (3 : ℝ) ^ ((1 : ℝ) / 4) + Real.sqrt 3) / 2 := by
  obtain ⟨u₀, hu₀, hgp, hfp⟩ := exists_root_gp_three
  rw [(bregmanSymmetryCoeff_absPow_eq_inv_max (p := 3) (by norm_num)).2.2 u₀ hu₀ hgp, hfp]

/-- Exact symmetry coefficient `α(|·|^4) = 2 - √3` from Table 1. -/
theorem bregmanSymmetryCoeff_absPow_four :
    bregmanSymmetryCoeff (absPow 4) = 2 - Real.sqrt 3 := by
  obtain ⟨u₀, hu₀, hgp, hfp⟩ := exists_root_gp_four
  rw [(bregmanSymmetryCoeff_absPow_eq_inv_max (p := 4) (by norm_num)).2.2 u₀ hu₀ hgp, hfp]

/-- Exact symmetry coefficient `α(|·|^6) = (7 - 3√5) / 2` from Table 1 and Section 6. -/
theorem bregmanSymmetryCoeff_absPow_six :
    bregmanSymmetryCoeff (absPow 6) = (7 - 3 * Real.sqrt 5) / 2 := by
  obtain ⟨u₀, hu₀, hgp, hfp⟩ := exists_root_gp_six
  rw [(bregmanSymmetryCoeff_absPow_eq_inv_max (p := 6) (by norm_num)).2.2 u₀ hu₀ hgp, hfp]

/-- Exact symmetry coefficient `α(|·|^8) = alpha8ClosedForm` from Table 1 and Section 6. -/
theorem bregmanSymmetryCoeff_absPow_eight :
    bregmanSymmetryCoeff (absPow 8) = alpha8ClosedForm := by
  obtain ⟨u₀, hu₀, hgp, hfp⟩ := exists_root_gp_eight
  rw [(bregmanSymmetryCoeff_absPow_eq_inv_max (p := 8) (by norm_num)).2.2 u₀ hu₀ hgp, hfp]

/-- Exact symmetry coefficient `α(|·|^{10}) = alpha10ClosedForm` from Table 1 and Section 6. -/
theorem bregmanSymmetryCoeff_absPow_ten :
    bregmanSymmetryCoeff (absPow 10) = alpha10ClosedForm := by
  obtain ⟨u₀, hu₀, hgp, hfp⟩ := exists_root_gp_ten
  rw [(bregmanSymmetryCoeff_absPow_eq_inv_max (p := 10) (by norm_num)).2.2 u₀ hu₀ hgp, hfp]

/-! ### 2. Section 3 Example (`piecewiseQuad` Limit and Strict Upper-Bound Gap) -/

/-- In the Section 3 example, `α(piecewiseQuad 1 b) → 0` as `b → 0⁺`. -/
theorem example_three_piecewiseQuad_tendsto_zero :
    Tendsto (fun b : ℝ ↦ bregmanSymmetryCoeff (piecewiseQuad 1 b)) (𝓝[>] 0) (𝓝 0) := by
  have hsqrt_tend : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_tend ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
    have hGL := (inGamma0_and_isLegendre_piecewiseQuad zero_lt_one hb).1
    exact Optimization.bregmanSymmetryCoeff_nonneg hGL.1 hGL.2
  · filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
    rw [bregmanSymmetryCoeff_piecewiseQuad_eq zero_lt_one hb]
    have hs_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
    have hinv : Real.sqrt (b / 1) = Real.sqrt b ∧ Real.sqrt (1 / b) = (Real.sqrt b)⁻¹ := by
      simp [Real.sqrt_inv]
    rw [hinv.1, hinv.2]
    refine (min_le_right _ _).trans_eq ?_
    field_simp [hs_pos.ne']
    ring

/-- Section 3 example: for `h(x) = (1/4)|x|^4`, `b = 10⁻⁷`, `x = 10⁻³`, `y = -5 · 10⁻²`, and
`H = h* + piecewiseQuad 1 b + h`, the sum `H` is Legendre in `Γ₀(ℝ)` with
`D_H(x, y) / D_H(y, x) < 0.2676 < min(α(h*), α(h)) = 2 - √3`, so
`α(H) < min(α(h*), α(h))`. -/
theorem example_three_strictly_below_upper_bound :
    let h : ℝ → EReal := fun z ↦ ((4 : ℝ)⁻¹ : EReal) * absPow 4 z
    let hStar : ℝ → EReal := fenchelConjugate (innerₗ ℝ) h
    let b : ℝ := (10 : ℝ) ^ (-7 : ℤ)
    let x : ℝ := (10 : ℝ) ^ (-3 : ℤ)
    let y : ℝ := -5 * (10 : ℝ) ^ (-2 : ℤ)
    let H : ℝ → EReal := fun z ↦ hStar z + piecewiseQuad 1 b z + h z
    (InGamma0 H ∧ IsLegendre H) ∧
      erealBregmanDiv H x y / erealBregmanDiv H y x < 0.2676 ∧
      0.2676 < min (bregmanSymmetryCoeff hStar) (bregmanSymmetryCoeff h) ∧
      min (bregmanSymmetryCoeff hStar) (bregmanSymmetryCoeff h) = 2 - Real.sqrt 3 ∧
      bregmanSymmetryCoeff H < min (bregmanSymmetryCoeff hStar) (bregmanSymmetryCoeff h) := by
  extract_lets h hStar b x y H
  have h4 := inGamma0_and_isLegendre_absPow (p := 4) (by norm_num)
  have hh : InGamma0 h ∧ IsLegendre h :=
    inGamma0_and_isLegendre_smul_pos h4.1 h4.2 (by norm_num : (0 : ℝ) < 4⁻¹)
  have hhStar : InGamma0 hStar ∧ IsLegendre hStar :=
    ⟨hh.1.fenchelConjugate, hh.1.isLegendre_fenchelConjugate_iff.mpr hh.2⟩
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hhQuad : InGamma0 (piecewiseQuad 1 b) ∧ IsLegendre (piecewiseQuad 1 b) :=
    (inGamma0_and_isLegendre_piecewiseQuad zero_lt_one hb_pos).1
  have hStar_eq : hStar = fun z : ℝ ↦ ((3 / 4 : ℝ) : EReal) * absPow (4 / 3) z := by
    have hdiv := fenchelConjugate_absPow_div (p := 4) (by norm_num)
    have h1 : (4 : ℝ) / (4 - 1) = 4 / 3 := by norm_num
    have h2 : ((4 / 3 : ℝ)⁻¹ : ℝ) = 3 / 4 := by norm_num
    rw [h1, h2] at hdiv
    exact hdiv
  let HReal : ℝ → ℝ := fun z ↦
    (3 / 4 : ℝ) * |z| ^ ((4 : ℝ) / 3) + (if 0 ≤ z then z ^ 2 else b * z ^ 2) +
      (4 : ℝ)⁻¹ * z ^ 4
  have hH_coe (z : ℝ) : H z = (HReal z : EReal) := by
    dsimp only [H, HReal, h]
    rw [hStar_eq]
    have hz4 : |z| ^ (4 : ℝ) = z ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show |z| ^ 4 = (|z| ^ 2) ^ 2 by ring, sq_abs]
      ring
    simp only [absPow_apply, piecewiseQuad_apply, one_mul, hz4, ← EReal.coe_inv, ← EReal.coe_mul,
      ← EReal.coe_add]
  have hH_toReal : (fun z : ℝ ↦ (H z).toReal) = HReal :=
    funext fun z ↦ by rw [hH_coe z, EReal.toReal_coe]
  let f : Fin 3 → ℝ → EReal := ![hStar, piecewiseQuad 1 b, h]
  have hf_GL : ∀ i : Fin 3, InGamma0 (f i) ∧ IsLegendre (f i) := by
    intro i
    fin_cases i
    · exact hhStar
    · exact hhQuad
    · exact hh
  have hf_sum : (fun z : ℝ ↦ ∑ i : Fin 3, f i z) = H := by
    funext z
    rw [Fin.sum_univ_three]
    simp [f, H, add_assoc]
  have hdom_f : ∀ i : Fin 3, interior {z : ℝ | f i z ≠ ⊤} = Set.univ := by
    intro i
    have htop : ∀ z : ℝ, f i z ≠ ⊤ := by
      intro z
      match i with
      | ⟨0, _⟩ =>
        change hStar z ≠ ⊤
        rw [hStar_eq]
        simp [absPow_apply, ← EReal.coe_mul]
      | ⟨1, _⟩ =>
        change piecewiseQuad 1 b z ≠ ⊤
        simp [piecewiseQuad_apply]
      | ⟨2, _⟩ =>
        change h z ≠ ⊤
        dsimp only [h]
        rw [absPow_apply, ← EReal.coe_inv, ← EReal.coe_mul]
        exact EReal.coe_ne_top _
    rw [show {z : ℝ | f i z ≠ ⊤} = Set.univ from eq_univ_of_forall htop, interior_univ]
  have hinter : (⋂ i : Fin 3, interior {z : ℝ | f i z ≠ ⊤}).Nonempty :=
    ⟨0, mem_iInter.mpr fun i ↦ by rw [hdom_f i]; trivial⟩
  have hH_GL : InGamma0 H ∧ IsLegendre H := by
    simpa only [hf_sum] using (general_symmetry_lower_bound hf_GL hinter).1
  have hint_H : interior {z : ℝ | H z ≠ ⊤} = Set.univ := by
    rw [show {z : ℝ | H z ≠ ⊤} = Set.univ from eq_univ_of_forall fun z ↦ by
      rw [mem_ofPred_eq, hH_coe z]; exact EReal.coe_ne_top _, interior_univ]
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  have hy_neg : y < 0 := by dsimp only [y]; norm_num
  have hx_eq : x = (1 / 1000 : ℝ) := by dsimp only [x]; norm_num
  have hy_eq : y = -(1 / 20 : ℝ) := by dsimp only [y]; norm_num
  have hb_eq : b = (1 / 10000000 : ℝ) := by dsimp only [b]; norm_num
  have hx_pow13 : x ^ ((1 : ℝ) / 3) = 1 / 10 := by
    rw [show x = ((10 : ℝ)⁻¹) ^ (3 : ℕ) by dsimp only [x]; norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hx_pow43 : x ^ ((4 : ℝ) / 3) = 1 / 10000 := by
    rw [show x = ((10 : ℝ)⁻¹) ^ (3 : ℕ) by dsimp only [x]; norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  let c : ℝ := (1 / 20 : ℝ) ^ ((1 : ℝ) / 3)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hc3 : c ^ 3 = 1 / 20 := by
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hc_lt : c < 369 / 1000 := by
    refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
    rw [hc3]
    norm_num
  have hny_eq : -y = 1 / 20 := by linarith
  have hny_pow13 : (-y) ^ ((1 : ℝ) / 3) = c := by rw [hny_eq]
  have hny_pow43 : (-y) ^ ((4 : ℝ) / 3) = (1 / 20 : ℝ) * c := by
    rw [show (4 : ℝ) / 3 = 1 + (1 : ℝ) / 3 by norm_num, Real.rpow_add (neg_pos.mpr hy_neg),
      Real.rpow_one, hny_eq]
  have hdx : HasDerivAt (fun z : ℝ ↦ (H z).toReal)
      (x ^ ((1 : ℝ) / 3) + 2 * x + x ^ 3) x := by
    rw [hH_toReal]
    have hev : HReal =ᶠ[𝓝 x]
        fun z : ℝ ↦ (3 / 4 : ℝ) * z ^ ((4 : ℝ) / 3) + z ^ 2 + (4 : ℝ)⁻¹ * z ^ 4 := by
      filter_upwards [Ioi_mem_nhds hx_pos] with z hz
      dsimp only [HReal]
      rw [abs_of_pos hz, ite_eq_left_iff.mpr (fun hnot ↦ absurd hz.le hnot)]
    have hd1 := (Real.hasDerivAt_rpow_const (p := (4 : ℝ) / 3)
      (Or.inl hx_pos.ne')).const_mul (3 / 4 : ℝ)
    have hd2 := hasDerivAt_pow 2 x
    have hd3 := (hasDerivAt_pow 4 x).const_mul (4 : ℝ)⁻¹
    refine ((hd1.add hd2).add hd3).congr_of_eventuallyEq hev |>.congr_deriv ?_
    norm_num
  have hdy : HasDerivAt (fun z : ℝ ↦ (H z).toReal)
      (-((-y) ^ ((1 : ℝ) / 3)) + 2 * b * y + y ^ 3) y := by
    rw [hH_toReal]
    have hev : HReal =ᶠ[𝓝 y]
        fun z : ℝ ↦ (3 / 4 : ℝ) * (-z) ^ ((4 : ℝ) / 3) + b * z ^ 2 + (4 : ℝ)⁻¹ * z ^ 4 := by
      filter_upwards [Iio_mem_nhds hy_neg] with z hz
      dsimp only [HReal]
      rw [abs_of_neg hz, ite_eq_right_iff.mpr (fun hnot ↦ absurd hnot (not_le.mpr hz))]
    have hd1 := ((Real.hasDerivAt_rpow_const (p := (4 : ℝ) / 3)
      (Or.inl (neg_pos.mpr hy_neg).ne')).comp y (hasDerivAt_neg y)).const_mul (3 / 4 : ℝ)
    have hd2 := (hasDerivAt_pow 2 y).const_mul b
    have hd3 := (hasDerivAt_pow 4 y).const_mul (4 : ℝ)⁻¹
    refine ((hd1.add hd2).add hd3).congr_of_eventuallyEq hev |>.congr_deriv ?_
    norm_num
    ring
  have hgx : gradient (fun z : ℝ ↦ (H z).toReal) x = x ^ ((1 : ℝ) / 3) + 2 * x + x ^ 3 := by
    have hg : HasGradientAt (fun z : ℝ ↦ (H z).toReal) (x ^ ((1 : ℝ) / 3) + 2 * x + x ^ 3) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hdx.hasFDerivAt using 1; ext; simp [smul_eq_mul]
    exact hg.gradient
  have hgy : gradient (fun z : ℝ ↦ (H z).toReal) y =
      -((-y) ^ ((1 : ℝ) / 3)) + 2 * b * y + y ^ 3 := by
    have hg : HasGradientAt (fun z : ℝ ↦ (H z).toReal)
        (-((-y) ^ ((1 : ℝ) / 3)) + 2 * b * y + y ^ 3) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hdy.hasFDerivAt using 1; ext; simp [smul_eq_mul]
    exact hg.gradient
  have hHx_val : (H x).toReal = (3 / 4 : ℝ) * (1 / 10000) + x ^ 2 + (4 : ℝ)⁻¹ * x ^ 4 := by
    rw [hH_coe x, EReal.toReal_coe]
    dsimp only [HReal]
    rw [abs_of_pos hx_pos, ite_eq_left_iff.mpr (fun hnot ↦ absurd hx_pos.le hnot), hx_pow43]
  have hHy_val : (H y).toReal = (3 / 4 : ℝ) * ((1 / 20 : ℝ) * c) + b * y ^ 2 +
      (4 : ℝ)⁻¹ * y ^ 4 := by
    rw [hH_coe y, EReal.toReal_coe]
    dsimp only [HReal]
    rw [abs_of_neg hy_neg, ite_eq_right_iff.mpr (fun hnot ↦ absurd hnot (not_le.mpr hy_neg)),
      hny_pow43]
  have hdiv_xy : erealBregmanDiv H x y =
      ((3 / 4 : ℝ) * (1 / 10000) + x ^ 2 + (4 : ℝ)⁻¹ * x ^ 4) -
        ((3 / 4 : ℝ) * ((1 / 20 : ℝ) * c) + b * y ^ 2 + (4 : ℝ)⁻¹ * y ^ 4) -
        (-c + 2 * b * y + y ^ 3) * (x - y) := by
    rw [Optimization.erealBregmanDiv_eq_inner hdy.differentiableAt x, Real.inner_apply,
      hHx_val, hHy_val, hgy, hny_pow13]
  have hdiv_yx : erealBregmanDiv H y x =
      ((3 / 4 : ℝ) * ((1 / 20 : ℝ) * c) + b * y ^ 2 + (4 : ℝ)⁻¹ * y ^ 4) -
        ((3 / 4 : ℝ) * (1 / 10000) + x ^ 2 + (4 : ℝ)⁻¹ * x ^ 4) -
        (1 / 10 + 2 * x + x ^ 3) * (y - x) := by
    rw [Optimization.erealBregmanDiv_eq_inner hdx.differentiableAt y, Real.inner_apply,
      hHx_val, hHy_val, hgx, hx_pow13]
  have hxy : x ≠ y := by linarith
  have hyx_pos : 0 < erealBregmanDiv H y x :=
    erealBregmanDiv_pos_of_isLegendre hH_GL.1 hH_GL.2
      (interior_subset (by rw [hint_H]; trivial)) (by rw [hint_H]; trivial) hxy.symm
  have hratio_lt : erealBregmanDiv H x y / erealBregmanDiv H y x < 0.2676 := by
    rw [div_lt_iff₀ hyx_pos, hdiv_xy, hdiv_yx, hx_eq, hy_eq, hb_eq]
    linarith
  have hcoeff_h : bregmanSymmetryCoeff h = 2 - Real.sqrt 3 := by
    rw [show h = fun z : ℝ ↦ (((4 : ℝ)⁻¹ : ℝ) : EReal) * absPow 4 z from
      funext fun z ↦ by simp [h, EReal.coe_inv]]
    rw [bregmanSymmetryCoeff_smul_pos (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹),
      bregmanSymmetryCoeff_absPow_four]
  have hcoeff_star : bregmanSymmetryCoeff hStar = bregmanSymmetryCoeff h :=
    bregmanSymmetryCoeff_fenchelConjugate hh.1 hh.2
  have hmin_eq : min (bregmanSymmetryCoeff hStar) (bregmanSymmetryCoeff h) = 2 - Real.sqrt 3 := by
    rw [hcoeff_star, min_self, hcoeff_h]
  have hlt_min : 0.2676 < min (bregmanSymmetryCoeff hStar) (bregmanSymmetryCoeff h) := by
    have hsqrt3 : Real.sqrt 3 < 2 - 0.2676 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith [hmin_eq]
  have hH_lt :
      bregmanSymmetryCoeff H < min (bregmanSymmetryCoeff hStar) (bregmanSymmetryCoeff h) :=
    (bregmanSymmetryCoeff_le_div hH_GL.1 hH_GL.2 (by rw [hint_H]; trivial)
      (by rw [hint_H]; trivial) hxy).trans_lt (hratio_lt.trans hlt_min)
  exact ⟨hH_GL, hratio_lt, hlt_min, hmin_eq, hH_lt⟩

end Papers.arxiv_2504_18296
