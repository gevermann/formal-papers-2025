module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nat Sothanaphan, "An improved lower bound
   to Erdos' problem concerning products of distances for fixed diameter", arXiv:2512.14251
   (2025-12-16), https://arxiv.org/abs/2512.14251. Original paper copyright (c) 2025 Nat
   Sothanaphan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2512_14251.IntegralConstant

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Numerical Bounds for $I$ and $C$

This module establishes the rigorous numerical inequality $\mathrm{Re}\,I \le -0.478 < 0$ and
deduces $1 < C$ and $1.037 < C$ for $C = \exp(-I \pi^2 / 128)$.

## Main declarations

* `erdosIntegral_re_lt_zero`: proof that $\mathrm{Re}\,I < 0$.
* `one_lt_erdosConst`: proof that $1 < C$.
* `erdosConst_gt_1037`: proof that $1.037 < C$.

## Source correspondence

* `main.tex` (`arXiv:2512.14251`, lines 42--52):
  - `prop:lowerBd` (`lines 42--51`): `erdosIntegral_re_lt_zero`, `one_lt_erdosConst`,
    `erdosConst_gt_1037`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2512_14251

/-! ### Polynomial Taylor Bounds and Derivative Estimates for $\mathrm{sinc}$ -/

private lemma cos_eq_one_sub_two_sin_sq_half (x : ℝ) :
    Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
  have h1 := Real.cos_two_mul' (x / 2)
  have h2 := Real.sin_sq_add_cos_sq (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h1
  linarith

private lemma cos_le_taylor4 {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hsin := Real.sin_ge_sub_cube (by positivity : 0 ≤ x / 2)
  have hfactor : x / 2 - (x / 2) ^ 3 / 6 = (x / 2) * (1 - x ^ 2 / 24) := by ring
  have hnonneg : 0 ≤ x / 2 - (x / 2) ^ 3 / 6 := by
    rw [hfactor]
    exact mul_nonneg (by positivity) (by nlinarith)
  have hsq : (x / 2 - (x / 2) ^ 3 / 6) ^ 2 ≤ Real.sin (x / 2) ^ 2 := by nlinarith
  rw [cos_eq_one_sub_two_sin_sq_half]
  nlinarith [sq_nonneg (x ^ 3)]

private lemma sin_le_taylor5 {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hmono :
      ∫ t in (0 : ℝ)..x, Real.cos t ≤
        ∫ t in (0 : ℝ)..x, (1 - t ^ 2 / 2 + t ^ 4 / 24) := by
    refine intervalIntegral.integral_mono_on hx0
      (Real.continuous_cos.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro t ht
    exact cos_le_taylor4 ht.1 (ht.2.trans hx2)
  have hlhs : ∫ t in (0 : ℝ)..x, Real.cos t = Real.sin x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ Real.hasDerivAt_sin t)
      (Real.continuous_cos.intervalIntegrable _ _)]
    simp
  have hrhs :
      ∫ t in (0 : ℝ)..x, (1 - t ^ 2 / 2 + t ^ 4 / 24) = x - x ^ 3 / 6 + x ^ 5 / 120 := by
    let P : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120
    have hderiv : ∀ t ∈ Set.uIcc 0 x, HasDerivAt P (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ ↦ u) 1 t := hasDerivAt_id t
      have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 6) (t ^ 2 / 2) t := by
        refine ((hasDerivAt_pow 3 t).div_const 6).congr_deriv ?_
        norm_num
        ring
      have h5 : HasDerivAt (fun u : ℝ ↦ u ^ 5 / 120) (t ^ 4 / 24) t := by
        refine ((hasDerivAt_pow 5 t).div_const 120).congr_deriv ?_
        norm_num
        ring
      exact (h1.sub h3).add h5
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [P]
  linarith

private lemma sinc_le_taylor4 {x : ℝ} (hx0 : 0 < x) (hx2 : x ≤ 2) :
    Real.sinc x ≤ 1 - x ^ 2 / 6 + x ^ 4 / 120 := by
  rw [Real.sinc_of_ne_zero hx0.ne', div_le_iff₀ hx0]
  have h := sin_le_taylor5 hx0.le hx2
  nlinarith

private lemma cos_ge_taylor6 {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have hsin_nonneg : 0 ≤ Real.sin (x / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_gt_three])
  have hsin_le := sin_le_taylor5 (by positivity : 0 ≤ x / 2) (by linarith)
  have hsq : Real.sin (x / 2) ^ 2 ≤
      ((x / 2) - (x / 2) ^ 3 / 6 + (x / 2) ^ 5 / 120) ^ 2 := by nlinarith
  have h8 : 0 ≤ x ^ 8 * (1 / 92160 - x ^ 2 / 14745600) :=
    mul_nonneg (by positivity) (by nlinarith)
  have hpoly_eq :
      ((x / 2) - (x / 2) ^ 3 / 6 + (x / 2) ^ 5 / 120) ^ 2 =
        x ^ 2 / 4 - x ^ 4 / 48 + x ^ 6 / 1440 -
          x ^ 8 * (1 / 92160 - x ^ 2 / 14745600) := by
    ring
  rw [cos_eq_one_sub_two_sin_sq_half]
  linarith

private lemma abs_sinc_deriv_le {x : ℝ} (hx0 : 0 < x) :
    |(x * Real.cos x - Real.sin x) / x ^ 2| ≤ x / 2 := by
  have hcos_lo := Real.one_sub_sq_div_two_le_cos (x := x)
  have hcos_hi : Real.cos x ≤ 1 := Real.cos_le_one x
  have hsin_lo := Real.sin_ge_sub_cube hx0.le
  have hsin_hi := Real.sin_le hx0.le
  have hnum_lo : -(x ^ 3 / 2) ≤ x * Real.cos x - Real.sin x := by nlinarith
  have hnum_hi : x * Real.cos x - Real.sin x ≤ x ^ 3 / 2 := by nlinarith
  have habs : |x * Real.cos x - Real.sin x| ≤ x ^ 3 / 2 := abs_le.mpr ⟨hnum_lo, hnum_hi⟩
  rw [abs_div, abs_of_pos (sq_pos_of_pos hx0)]
  calc
    |x * Real.cos x - Real.sin x| / x ^ 2 ≤ (x ^ 3 / 2) / x ^ 2 := by gcongr
    _ = x / 2 := by field_simp [hx0.ne']

private lemma abs_sinc_second_deriv_le_two {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    |((2 - x ^ 2) * Real.sin x - 2 * x * Real.cos x) / x ^ 3| ≤ 2 := by
  have h2x : 0 ≤ 2 - x ^ 2 := by nlinarith
  have hsin_lo := Real.sin_ge_sub_cube hx0.le
  have hsin_hi := Real.sin_le hx0.le
  have hcos_lo := Real.one_sub_sq_div_two_le_cos (x := x)
  have hcos_hi : Real.cos x ≤ 1 := Real.cos_le_one x
  have hnum_lo : -(2 * x ^ 3) ≤ (2 - x ^ 2) * Real.sin x - 2 * x * Real.cos x := by
    have h1 : (2 - x ^ 2) * (x - x ^ 3 / 6) ≤ (2 - x ^ 2) * Real.sin x :=
      mul_le_mul_of_nonneg_left hsin_lo h2x
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  have hnum_hi : (2 - x ^ 2) * Real.sin x - 2 * x * Real.cos x ≤ 2 * x ^ 3 := by
    have h1 : (2 - x ^ 2) * Real.sin x ≤ (2 - x ^ 2) * x :=
      mul_le_mul_of_nonneg_left hsin_hi h2x
    nlinarith [sq_nonneg x]
  rw [abs_div, abs_of_pos (pow_pos hx0 3)]
  calc
    |(2 - x ^ 2) * Real.sin x - 2 * x * Real.cos x| / x ^ 3
        ≤ (2 * x ^ 3) / x ^ 3 := by gcongr; exact abs_le.mpr ⟨hnum_lo, hnum_hi⟩
    _ = 2 := by field_simp [hx0.ne']

/-! ### Folded 1D Integrand on $[0, \pi / 4]$ and Midpoint Upper Bound -/

private noncomputable def erdosFoldedIntegrand (s : ℝ) : ℝ :=
  16 * Real.cos (2 * s) *
    ((Real.pi / 6) * (1 - 2 * s / Real.pi) ^ 2 * (1 + 4 * s / Real.pi) / (Real.cos s) ^ 2 -
      (2 / Real.pi) * (1 - 4 * s / (3 * Real.pi)) / (Real.sinc s) ^ 2)

private lemma erdosReducedIntegrand_add_symm {s : ℝ} (hs : s ∈ Set.Ioo 0 (Real.pi / 4)) :
    erdosReducedIntegrand s + erdosReducedIntegrand (Real.pi / 2 - s) =
      erdosFoldedIntegrand s := by
  have hcos_ne : Real.cos s ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos],
      by linarith [hs.2, Real.pi_pos]⟩).ne'
  have hsin_ne : Real.sin s ≠ 0 :=
    (Real.sin_pos_of_mem_Ioo ⟨hs.1, by linarith [hs.2, Real.pi_pos]⟩).ne'
  have hsinc_ne : Real.sinc s ≠ 0 :=
    (Real.sinc_pos (by rw [abs_of_pos hs.1]; linarith [hs.2, Real.pi_pos])).ne'
  have hu_pos : 0 < Real.pi / 2 - s := by linarith [hs.2, Real.pi_pos]
  have hsinc_u : Real.sinc (Real.pi / 2 - s) = Real.cos s / (Real.pi / 2 - s) := by
    rw [Real.sinc_of_ne_zero hu_pos.ne', Real.sin_pi_div_two_sub]
  have hcos_2u : Real.cos (2 * (Real.pi / 2 - s)) = -Real.cos (2 * s) := by
    rw [show 2 * (Real.pi / 2 - s) = Real.pi - 2 * s by ring, Real.cos_pi_sub]
  have hcos_u : Real.cos (Real.pi / 2 - s) = Real.sin s := Real.cos_pi_div_two_sub s
  have hsin_eq : Real.sin s = s * Real.sinc s := by
    rw [Real.sinc_of_ne_zero hs.1.ne']
    field_simp [hs.1.ne']
  rw [erdosReducedIntegrand_def, erdosReducedIntegrand_def, erdosFoldedIntegrand,
    hcos_2u, hcos_u, hsinc_u, hsin_eq]
  field_simp [Real.pi_ne_zero, hs.1.ne', hu_pos.ne', hcos_ne, hsinc_ne]
  ring

private lemma erdosIntegral_re_eq_folded :
    erdosIntegral.re = ∫ s in (0 : ℝ)..(Real.pi / 4), erdosFoldedIntegrand s := by
  rw [erdosIntegral_re_eq_reduced]
  have hpi4 : (0 : ℝ) ≤ Real.pi / 4 := by positivity [Real.pi_pos]
  have hpi2 : Real.pi / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hmem : Real.pi / 4 ∈ Set.uIcc (0 : ℝ) (Real.pi / 2) := by
    rw [Set.uIcc_of_le (by positivity [Real.pi_pos])]
    exact ⟨hpi4, hpi2⟩
  have h_int1 : IntervalIntegrable erdosReducedIntegrand MeasureTheory.volume 0 (Real.pi / 4) :=
    intervalIntegrable_erdosReducedIntegrand.mono_set (Set.uIcc_subset_uIcc_left hmem)
  have h_int2 :
      IntervalIntegrable erdosReducedIntegrand MeasureTheory.volume (Real.pi / 4) (Real.pi / 2) :=
    intervalIntegrable_erdosReducedIntegrand.mono_set (Set.uIcc_subset_uIcc_right hmem)
  rw [← intervalIntegral.integral_add_adjacent_intervals h_int1 h_int2]
  have hsub := intervalIntegral.integral_comp_sub_left erdosReducedIntegrand (Real.pi / 2)
    (a := 0) (b := Real.pi / 4)
  rw [sub_zero, show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring] at hsub
  have h_int2' :
      IntervalIntegrable (fun s ↦ erdosReducedIntegrand (Real.pi / 2 - s))
        MeasureTheory.volume 0 (Real.pi / 4) := by
    have hcomp := h_int2.comp_sub_left (c := Real.pi / 2)
    rw [sub_self, show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring] at hcomp
    exact hcomp.symm
  rw [← hsub, ← intervalIntegral.integral_add h_int1 h_int2']
  refine intervalIntegral.integral_congr_Ioo_of_le hpi4 fun s hs ↦ ?_
  exact erdosReducedIntegrand_add_symm hs

private structure C2Bound where
  f : ℝ → ℝ
  f' : ℝ → ℝ
  f'' : ℝ → ℝ
  M₀ : ℝ
  M₁ : ℝ
  M₂ : ℝ
  hM₀ : 0 ≤ M₀
  hM₁ : 0 ≤ M₁
  hM₂ : 0 ≤ M₂
  hf' : ∀ s ∈ Set.Ioo 0 (Real.pi / 4), HasDerivAt f (f' s) s
  hf'' : ∀ s ∈ Set.Ioo 0 (Real.pi / 4), HasDerivAt f' (f'' s) s
  hb₀ : ∀ s ∈ Set.Ioo 0 (Real.pi / 4), |f s| ≤ M₀
  hb₁ : ∀ s ∈ Set.Ioo 0 (Real.pi / 4), |f' s| ≤ M₁
  hb₂ : ∀ s ∈ Set.Ioo 0 (Real.pi / 4), |f'' s| ≤ M₂

private noncomputable def C2Bound.mul (A B : C2Bound) : C2Bound where
  f s := A.f s * B.f s
  f' s := A.f' s * B.f s + A.f s * B.f' s
  f'' s := A.f'' s * B.f s + 2 * A.f' s * B.f' s + A.f s * B.f'' s
  M₀ := A.M₀ * B.M₀
  M₁ := A.M₁ * B.M₀ + A.M₀ * B.M₁
  M₂ := A.M₂ * B.M₀ + 2 * A.M₁ * B.M₁ + A.M₀ * B.M₂
  hM₀ := mul_nonneg A.hM₀ B.hM₀
  hM₁ := add_nonneg (mul_nonneg A.hM₁ B.hM₀) (mul_nonneg A.hM₀ B.hM₁)
  hM₂ := add_nonneg (add_nonneg (mul_nonneg A.hM₂ B.hM₀)
    (mul_nonneg (mul_nonneg zero_le_two A.hM₁) B.hM₁)) (mul_nonneg A.hM₀ B.hM₂)
  hf' s hs := (A.hf' s hs).mul (B.hf' s hs)
  hf'' s hs := by
    refine (((A.hf'' s hs).mul (B.hf' s hs)).add ((A.hf' s hs).mul (B.hf'' s hs))).congr_deriv ?_
    ring
  hb₀ s hs := by
    rw [abs_mul]
    exact mul_le_mul (A.hb₀ s hs) (B.hb₀ s hs) (abs_nonneg _) A.hM₀
  hb₁ s hs :=
    (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]
      exact add_le_add
        (mul_le_mul (A.hb₁ s hs) (B.hb₀ s hs) (abs_nonneg _) A.hM₁)
        (mul_le_mul (A.hb₀ s hs) (B.hb₁ s hs) (abs_nonneg _) A.hM₀))
  hb₂ s hs := by
    have htri : |(A.f'' s * B.f s + 2 * A.f' s * B.f' s) + A.f s * B.f'' s| ≤
        |A.f'' s * B.f s| + |2 * A.f' s * B.f' s| + |A.f s * B.f'' s| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    simp only [abs_mul, abs_two] at htri
    have h1 := mul_le_mul (A.hb₂ s hs) (B.hb₀ s hs) (abs_nonneg _) A.hM₂
    have h2 : 2 * |A.f' s| * |B.f' s| ≤ 2 * A.M₁ * B.M₁ :=
      mul_le_mul (by linarith [A.hb₁ s hs]) (B.hb₁ s hs) (abs_nonneg _) (by positivity [A.hM₁])
    have h3 := mul_le_mul (A.hb₀ s hs) (B.hb₂ s hs) (abs_nonneg _) A.hM₀
    linarith

private noncomputable def C2Bound.sub (A B : C2Bound) : C2Bound where
  f s := A.f s - B.f s
  f' s := A.f' s - B.f' s
  f'' s := A.f'' s - B.f'' s
  M₀ := A.M₀ + B.M₀
  M₁ := A.M₁ + B.M₁
  M₂ := A.M₂ + B.M₂
  hM₀ := add_nonneg A.hM₀ B.hM₀
  hM₁ := add_nonneg A.hM₁ B.hM₁
  hM₂ := add_nonneg A.hM₂ B.hM₂
  hf' s hs := (A.hf' s hs).sub (B.hf' s hs)
  hf'' s hs := (A.hf'' s hs).sub (B.hf'' s hs)
  hb₀ s hs := (abs_sub _ _).trans (add_le_add (A.hb₀ s hs) (B.hb₀ s hs))
  hb₁ s hs := (abs_sub _ _).trans (add_le_add (A.hb₁ s hs) (B.hb₁ s hs))
  hb₂ s hs := (abs_sub _ _).trans (add_le_add (A.hb₂ s hs) (B.hb₂ s hs))

private noncomputable def C2Bound.invSq (A : C2Bound) (c : ℝ) (hc : 0 < c)
    (hlow : ∀ s ∈ Set.Ioo 0 (Real.pi / 4), c ≤ A.f s) : C2Bound where
  f s := (A.f s)⁻¹ ^ 2
  f' s := -2 * A.f' s * (A.f s)⁻¹ ^ 3
  f'' s := (6 * A.f' s ^ 2 - 2 * A.f s * A.f'' s) * (A.f s)⁻¹ ^ 4
  M₀ := c⁻¹ ^ 2
  M₁ := 2 * A.M₁ * c⁻¹ ^ 3
  M₂ := (6 * A.M₁ ^ 2 + 2 * A.M₀ * A.M₂) * c⁻¹ ^ 4
  hM₀ := by positivity
  hM₁ := by have := A.hM₁; positivity
  hM₂ := by have := A.hM₀; have := A.hM₁; have := A.hM₂; positivity
  hf' s hs := by
    have hf0 : A.f s ≠ 0 := (hc.trans_le (hlow s hs)).ne'
    refine (((A.hf' s hs).inv hf0).pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.inv_apply]
    field_simp [hf0]
  hf'' s hs := by
    have hf0 : A.f s ≠ 0 := (hc.trans_le (hlow s hs)).ne'
    refine (((A.hf'' s hs).const_mul (-2)).mul (((A.hf' s hs).inv hf0).pow 3)).congr_deriv ?_
    simp only [Nat.cast_ofNat, inv_pow]
    norm_num
    field_simp [hf0]
    ring
  hb₀ s hs := by
    have hpos : 0 < A.f s := hc.trans_le (hlow s hs)
    rw [abs_pow, abs_of_pos (inv_pos.mpr hpos)]
    gcongr
    exact hlow s hs
  hb₁ s hs := by
    have hpos : 0 < A.f s := hc.trans_le (hlow s hs)
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_pow,
      abs_of_pos (inv_pos.mpr hpos)]
    have hinv : (A.f s)⁻¹ ^ 3 ≤ c⁻¹ ^ 3 := by
      gcongr
      exact hlow s hs
    exact mul_le_mul (mul_le_mul_of_nonneg_left (A.hb₁ s hs) zero_le_two) hinv
      (by positivity) (by have := A.hM₁; positivity)
  hb₂ s hs := by
    have hpos : 0 < A.f s := hc.trans_le (hlow s hs)
    rw [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hpos)]
    have hnum : |6 * A.f' s ^ 2 - 2 * A.f s * A.f'' s| ≤ 6 * A.M₁ ^ 2 + 2 * A.M₀ * A.M₂ := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow]
        have : |A.f' s| ^ 2 ≤ A.M₁ ^ 2 := by nlinarith [A.hb₁ s hs, abs_nonneg (A.f' s)]
        linarith
      · rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
        have := mul_le_mul (A.hb₀ s hs) (A.hb₂ s hs) (abs_nonneg _) A.hM₀
        linarith
    have hinv : (A.f s)⁻¹ ^ 4 ≤ c⁻¹ ^ 4 := by
      gcongr
      exact hlow s hs
    exact mul_le_mul hnum hinv (by positivity)
      (by have := A.hM₀; have := A.hM₁; have := A.hM₂; positivity)

private noncomputable def c2Cos2 : C2Bound where
  f s := 16 * Real.cos (2 * s)
  f' s := -32 * Real.sin (2 * s)
  f'' s := -64 * Real.cos (2 * s)
  M₀ := 16
  M₁ := 32
  M₂ := 64
  hM₀ := by norm_num
  hM₁ := by norm_num
  hM₂ := by norm_num
  hf' s _ := by
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
    refine (((Real.hasDerivAt_cos (2 * s)).comp s h2).const_mul 16).congr_deriv ?_
    ring
  hf'' s _ := by
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
    refine (((Real.hasDerivAt_sin (2 * s)).comp s h2).const_mul (-32)).congr_deriv ?_
    ring
  hb₀ s _ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith [Real.abs_cos_le_one (2 * s)]
  hb₁ s _ := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    linarith [Real.abs_sin_le_one (2 * s)]
  hb₂ s _ := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
    linarith [Real.abs_cos_le_one (2 * s)]

private noncomputable def c2Num1 : C2Bound where
  f s := (Real.pi / 6) * (1 - 2 * s / Real.pi) ^ 2 * (1 + 4 * s / Real.pi)
  f' s := -(4 * s / Real.pi) * (1 - 2 * s / Real.pi)
  f'' s := -(4 / Real.pi) + 16 * s / Real.pi ^ 2
  M₀ := 1
  M₁ := 1
  M₂ := 2
  hM₀ := zero_le_one
  hM₁ := zero_le_one
  hM₂ := zero_le_two
  hf' s _ := by
    have hp1 : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
    have hp2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    have hp3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * s ^ 2) s := by simpa using hasDerivAt_pow 3 s
    have heq : (fun t : ℝ ↦ (Real.pi / 6) * (1 - 2 * t / Real.pi) ^ 2 * (1 + 4 * t / Real.pi)) =
        fun t ↦ (Real.pi / 6) - (2 / Real.pi) * t ^ 2 + (8 / (3 * Real.pi ^ 2)) * t ^ 3 := by
      ext t
      field_simp [Real.pi_ne_zero]
      ring
    rw [heq]
    refine (((hasDerivAt_const s (Real.pi / 6)).sub (hp2.const_mul (2 / Real.pi))).add
      (hp3.const_mul (8 / (3 * Real.pi ^ 2)))).congr_deriv ?_
    field_simp [Real.pi_ne_zero]
    ring
  hf'' s _ := by
    have hp1 : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
    have hp2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    have heq : (fun t : ℝ ↦ -(4 * t / Real.pi) * (1 - 2 * t / Real.pi)) =
        fun t ↦ -(4 / Real.pi) * t + (8 / Real.pi ^ 2) * t ^ 2 := by
      ext t
      field_simp [Real.pi_ne_zero]
      ring
    rw [heq]
    refine ((hp1.const_mul (-(4 / Real.pi))).add (hp2.const_mul (8 / Real.pi ^ 2))).congr_deriv ?_
    field_simp [Real.pi_ne_zero]
    ring
  hb₀ s hs := by
    have hpi4 := Real.pi_lt_four
    have hs1 : 0 < 2 * s / Real.pi := by positivity [hs.1, Real.pi_pos]
    have hs2 : 2 * s / Real.pi < 1 / 2 := by
      rw [div_lt_div_iff₀ Real.pi_pos zero_lt_two]
      linarith [hs.2]
    have h1_sub : 0 ≤ 1 - 2 * s / Real.pi := by linarith
    have h1_add : 0 ≤ 1 + 4 * s / Real.pi := by positivity [hs.1, Real.pi_pos]
    have hnonneg : 0 ≤ (Real.pi / 6) * (1 - 2 * s / Real.pi) ^ 2 * (1 + 4 * s / Real.pi) := by
      positivity [Real.pi_pos]
    rw [abs_of_nonneg hnonneg]
    have hpoly : (1 - 2 * s / Real.pi) ^ 2 * (1 + 4 * s / Real.pi) ≤ 1 := by
      have hid : 1 - (1 - 2 * s / Real.pi) ^ 2 * (1 + 4 * s / Real.pi) =
          (2 * s / Real.pi) ^ 2 * (3 - 4 * s / Real.pi) := by ring
      have h3 : 0 ≤ 3 - 4 * s / Real.pi := by
        linarith [show 4 * s / Real.pi = 2 * (2 * s / Real.pi) by ring]
      nlinarith [sq_nonneg (2 * s / Real.pi)]
    nlinarith [Real.pi_pos]
  hb₁ s hs := by
    have hs1 : 0 < 2 * s / Real.pi := by positivity [hs.1, Real.pi_pos]
    have hs2 : 2 * s / Real.pi < 1 / 2 := by
      rw [div_lt_div_iff₀ Real.pi_pos zero_lt_two]
      linarith [hs.2]
    rw [abs_mul, abs_neg, abs_of_pos (by positivity [hs.1, Real.pi_pos] : 0 < 4 * s / Real.pi),
      abs_of_pos (by linarith : 0 < 1 - 2 * s / Real.pi)]
    nlinarith [show 4 * s / Real.pi = 2 * (2 * s / Real.pi) by ring]
  hb₂ s hs := by
    have hpi3 := Real.pi_gt_three
    have hs2 : 4 * s / Real.pi < 1 := by
      rw [div_lt_one Real.pi_pos]
      linarith [hs.2]
    rw [abs_le]
    constructor
    · have : 0 < 16 * s / Real.pi ^ 2 := by positivity [hs.1, Real.pi_pos]
      have : 4 / Real.pi ≤ 4 / 3 := by gcongr
      linarith
    · have heq : 16 * s / Real.pi ^ 2 = (4 / Real.pi) * (4 * s / Real.pi) := by ring
      have hprod : (4 / Real.pi) * (4 * s / Real.pi) ≤ (4 / 3) * 1 :=
        mul_le_mul (by gcongr) hs2.le (by positivity [hs.1, Real.pi_pos]) (by norm_num)
      have hneg : 0 ≤ 4 / Real.pi := by positivity [Real.pi_pos]
      linarith

private noncomputable def c2Cos : C2Bound where
  f := Real.cos
  f' s := -Real.sin s
  f'' s := -Real.cos s
  M₀ := 1
  M₁ := 1
  M₂ := 1
  hM₀ := zero_le_one
  hM₁ := zero_le_one
  hM₂ := zero_le_one
  hf' s _ := Real.hasDerivAt_cos s
  hf'' s _ := (Real.hasDerivAt_sin s).neg
  hb₀ s _ := Real.abs_cos_le_one s
  hb₁ s _ := by rw [abs_neg]; exact Real.abs_sin_le_one s
  hb₂ s _ := by rw [abs_neg]; exact Real.abs_cos_le_one s

private noncomputable def c2Num2 : C2Bound where
  f s := (2 / Real.pi) * (1 - 4 * s / (3 * Real.pi))
  f' _ := -8 / (3 * Real.pi ^ 2)
  f'' _ := 0
  M₀ := 1
  M₁ := 1
  M₂ := 0
  hM₀ := zero_le_one
  hM₁ := zero_le_one
  hM₂ := le_rfl
  hf' s _ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
    have heq : (fun t : ℝ ↦ (2 / Real.pi) * (1 - 4 * t / (3 * Real.pi))) =
        fun t ↦ (2 / Real.pi) + (-8 / (3 * Real.pi ^ 2)) * t := by
      ext t
      field_simp [Real.pi_ne_zero]
      ring
    rw [heq]
    refine ((hasDerivAt_const s (2 / Real.pi)).add
      (h1.const_mul (-8 / (3 * Real.pi ^ 2)))).congr_deriv ?_
    ring
  hf'' s _ := hasDerivAt_const s (-8 / (3 * Real.pi ^ 2))
  hb₀ s hs := by
    have hpi3 := Real.pi_gt_three
    have hs1 : 0 < 4 * s / (3 * Real.pi) := by positivity [hs.1, Real.pi_pos]
    have hs2 : 4 * s / (3 * Real.pi) < 1 / 3 := by
      rw [div_lt_div_iff₀ (by positivity [Real.pi_pos]) (by norm_num)]
      linarith [hs.2]
    rw [abs_mul, abs_of_pos (by positivity [Real.pi_pos]), abs_of_pos (by linarith)]
    have : 2 / Real.pi ≤ 2 / 3 := by gcongr
    nlinarith
  hb₁ _ _ := by
    have hpi3 := Real.pi_gt_three
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      abs_of_pos (by positivity [Real.pi_pos])]
    have : 27 ≤ 3 * Real.pi ^ 2 := by nlinarith
    rw [div_le_one (by positivity)]
    linarith
  hb₂ _ _ := by simp

private noncomputable def c2Sinc : C2Bound where
  f := Real.sinc
  f' s := (s * Real.cos s - Real.sin s) / s ^ 2
  f'' s := ((2 - s ^ 2) * Real.sin s - 2 * s * Real.cos s) / s ^ 3
  M₀ := 1
  M₁ := 1
  M₂ := 2
  hM₀ := zero_le_one
  hM₁ := zero_le_one
  hM₂ := zero_le_two
  hf' s hs := Real.hasDerivAt_sinc_of_ne_zero hs.1.ne'
  hf'' s hs := by
    have hs0 : s ≠ 0 := hs.1.ne'
    have hnum : HasDerivAt (fun t : ℝ ↦ t * Real.cos t - Real.sin t)
        (1 * Real.cos s + s * (-Real.sin s) - Real.cos s) s :=
      ((hasDerivAt_id s).mul (Real.hasDerivAt_cos s)).sub (Real.hasDerivAt_sin s)
    have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    refine (hnum.div hden (pow_ne_zero 2 hs0)).congr_deriv ?_
    field_simp [hs0]
    ring
  hb₀ s _ := Real.abs_sinc_le_one s
  hb₁ s hs := (abs_sinc_deriv_le hs.1).trans (by linarith [hs.2, Real.pi_lt_four])
  hb₂ s hs := abs_sinc_second_deriv_le_two hs.1 (by linarith [hs.2, Real.pi_lt_four])

private noncomputable def c2Folded : C2Bound :=
  c2Cos2.mul
    ((c2Num1.mul (c2Cos.invSq (2 / 3) (by norm_num) fun s hs ↦ by
      dsimp [c2Cos]
      have h1 := Real.one_sub_sq_div_two_le_cos (x := s)
      have hs1 : s < 4 / 5 := by linarith [hs.2, Real.pi_lt_d4]
      have hsq : s ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by nlinarith [hs.1]
      linarith)).sub
    (c2Num2.mul (c2Sinc.invSq (4 / 5) (by norm_num) fun s hs ↦ by
      dsimp [c2Sinc]
      have h1 := Real.sinc_le_sinc_of_abs_le (x := s) (y := 4 / 5)
        (by rw [abs_of_pos hs.1, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
            linarith [hs.2, Real.pi_lt_d4])
        (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]; linarith [Real.pi_gt_three])
      have h2 : (4 / 5 : ℝ) - (4 / 5 : ℝ) ^ 3 / 6 ≤ Real.sin (4 / 5) :=
        Real.sin_ge_sub_cube (by norm_num)
      have h3 : (4 / 5 : ℝ) ≤ Real.sinc (4 / 5) := by
        rw [Real.sinc_of_ne_zero (by norm_num)]
        linarith
      linarith)))

private lemma c2Folded_f_eq : c2Folded.f = erdosFoldedIntegrand := by
  ext s
  simp only [c2Folded, C2Bound.mul, C2Bound.sub, C2Bound.invSq, c2Cos2, c2Num1, c2Cos, c2Num2,
    c2Sinc, erdosFoldedIntegrand, div_eq_mul_inv, inv_pow]

private lemma c2Folded_M₂_le : c2Folded.M₂ ≤ 3000 := by
  simp only [c2Folded, C2Bound.mul, C2Bound.sub, C2Bound.invSq, c2Cos2, c2Num1, c2Cos, c2Num2,
    c2Sinc]
  norm_num

private lemma continuousOn_erdosFoldedIntegrand :
    ContinuousOn erdosFoldedIntegrand (Set.Icc 0 (Real.pi / 4)) := by
  refine ContinuousOn.mul (by fun_prop) (ContinuousOn.sub ?_ ?_)
  · refine ContinuousOn.div (by fun_prop) (Real.continuous_cos.continuousOn.pow 2) ?_
    intro t ht
    exact pow_ne_zero 2 (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩).ne'
  · refine ContinuousOn.div (by fun_prop) (Real.continuous_sinc.continuousOn.pow 2) ?_
    intro t ht
    exact pow_ne_zero 2 (Real.sinc_pos (by
      rw [abs_of_nonneg ht.1]; linarith [ht.2, Real.pi_pos])).ne'

private lemma midpoint_upper_bound_subinterval {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi / 4) :
    ∫ s in a..b, erdosFoldedIntegrand s ≤
      (b - a) * erdosFoldedIntegrand ((a + b) / 2) + 250 * (b - a) ^ 3 := by
  set m : ℝ := (a + b) / 2
  have hm_gt : 0 < m := by dsimp [m]; linarith
  have hm_lt : m < Real.pi / 4 := by dsimp [m]; linarith
  have hcont_f : ContinuousOn c2Folded.f (Set.Icc a b) := by
    rw [c2Folded_f_eq]
    exact continuousOn_erdosFoldedIntegrand.mono (Set.Icc_subset_Icc ha hb)
  have hpt : ∀ s ∈ Set.Icc a b,
      erdosFoldedIntegrand s ≤
        erdosFoldedIntegrand m + c2Folded.f' m * (s - m) + c2Folded.M₂ * (s - m) ^ 2 := by
    intro s hs
    rw [← c2Folded_f_eq]
    rcases lt_trichotomy s m with hsm | rfl | hms
    · obtain ⟨c₁, hc₁, hsl1⟩ := exists_hasDerivAt_eq_slope c2Folded.f c2Folded.f' hsm
        (hcont_f.mono (Set.Icc_subset_Icc hs.1 (by dsimp [m]; linarith)))
        fun t ht ↦ c2Folded.hf' t
          ⟨ha.trans_lt (hs.1.trans_lt ht.1), (ht.2.trans (by dsimp [m]; linarith)).trans_le hb⟩
      have hc₁_ioo : c₁ ∈ Set.Ioo 0 (Real.pi / 4) :=
        ⟨ha.trans_lt (hs.1.trans_lt hc₁.1), (hc₁.2.trans (by dsimp [m]; linarith)).trans_le hb⟩
      have hm_ioo : m ∈ Set.Ioo 0 (Real.pi / 4) := ⟨hm_gt, hm_lt⟩
      obtain ⟨c₂, hc₂, hsl2⟩ := exists_hasDerivAt_eq_slope c2Folded.f' c2Folded.f'' hc₁.2
        (fun t ht ↦ (c2Folded.hf'' t
          ⟨hc₁_ioo.1.trans_le ht.1, ht.2.trans_lt hm_ioo.2⟩).continuousAt.continuousWithinAt)
        fun t ht ↦ c2Folded.hf'' t ⟨hc₁_ioo.1.trans ht.1, ht.2.trans hm_ioo.2⟩
      have hc₂_ioo : c₂ ∈ Set.Ioo 0 (Real.pi / 4) :=
        ⟨hc₁_ioo.1.trans hc₂.1, hc₂.2.trans hm_ioo.2⟩
      have hne1 : m - s ≠ 0 := sub_ne_zero.mpr hsm.ne'
      have hne2 : m - c₁ ≠ 0 := sub_ne_zero.mpr hc₁.2.ne'
      rw [eq_div_iff hne1] at hsl1
      rw [eq_div_iff hne2] at hsl2
      have hf2_le : c2Folded.f'' c₂ ≤ c2Folded.M₂ := (abs_le.mp (c2Folded.hb₂ c₂ hc₂_ioo)).2
      have hf1_ge : c2Folded.f' m - c2Folded.M₂ * (m - s) ≤ c2Folded.f' c₁ := by
        have h1 : c2Folded.f'' c₂ * (m - c₁) ≤ c2Folded.M₂ * (m - s) := by
          nlinarith [hc₂.1, hc₂.2, hc₁.1, c2Folded.hM₂]
        linarith
      nlinarith [hc₁.1, hc₁.2]
    · simp
    · obtain ⟨c₁, hc₁, hsl1⟩ := exists_hasDerivAt_eq_slope c2Folded.f c2Folded.f' hms
        (hcont_f.mono (Set.Icc_subset_Icc (by dsimp [m]; linarith) hs.2))
        fun t ht ↦ c2Folded.hf' t ⟨hm_gt.trans ht.1, (ht.2.trans_le hs.2).trans_le hb⟩
      have hc₁_ioo : c₁ ∈ Set.Ioo 0 (Real.pi / 4) :=
        ⟨hm_gt.trans hc₁.1, (hc₁.2.trans_le hs.2).trans_le hb⟩
      have hm_ioo : m ∈ Set.Ioo 0 (Real.pi / 4) := ⟨hm_gt, hm_lt⟩
      obtain ⟨c₂, hc₂, hsl2⟩ := exists_hasDerivAt_eq_slope c2Folded.f' c2Folded.f'' hc₁.1
        (fun t ht ↦ (c2Folded.hf'' t
          ⟨hm_ioo.1.trans_le ht.1, ht.2.trans_lt hc₁_ioo.2⟩).continuousAt.continuousWithinAt)
        fun t ht ↦ c2Folded.hf'' t ⟨hm_ioo.1.trans ht.1, ht.2.trans hc₁_ioo.2⟩
      have hc₂_ioo : c₂ ∈ Set.Ioo 0 (Real.pi / 4) :=
        ⟨hm_ioo.1.trans hc₂.1, hc₂.2.trans hc₁_ioo.2⟩
      have hne1 : s - m ≠ 0 := sub_ne_zero.mpr hms.ne'
      have hne2 : c₁ - m ≠ 0 := sub_ne_zero.mpr hc₁.1.ne'
      rw [eq_div_iff hne1] at hsl1
      rw [eq_div_iff hne2] at hsl2
      have hf2_le : c2Folded.f'' c₂ ≤ c2Folded.M₂ := (abs_le.mp (c2Folded.hb₂ c₂ hc₂_ioo)).2
      have hf1_le : c2Folded.f' c₁ ≤ c2Folded.f' m + c2Folded.M₂ * (s - m) := by
        have h1 : c2Folded.f'' c₂ * (c₁ - m) ≤ c2Folded.M₂ * (s - m) := by
          nlinarith [hc₂.1, hc₂.2, hc₁.2, c2Folded.hM₂]
        linarith
      nlinarith [hc₁.1, hc₁.2]
  have hint_lhs : IntervalIntegrable erdosFoldedIntegrand MeasureTheory.volume a b :=
    (continuousOn_erdosFoldedIntegrand.mono (Set.Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc
      hab.le
  have hmono := intervalIntegral.integral_mono_on hab.le hint_lhs
    (Continuous.intervalIntegrable (by fun_prop) _ _) hpt
  have hrhs_eval :
      ∫ s in a..b, (erdosFoldedIntegrand m + c2Folded.f' m * (s - m) + c2Folded.M₂ * (s - m) ^ 2) =
        (b - a) * erdosFoldedIntegrand m + (c2Folded.M₂ / 12) * (b - a) ^ 3 := by
    let P : ℝ → ℝ := fun s ↦
      erdosFoldedIntegrand m * s + c2Folded.f' m * ((s - m) ^ 2 / 2) +
        c2Folded.M₂ * ((s - m) ^ 3 / 3)
    have hderiv : ∀ s ∈ Set.uIcc a b,
        HasDerivAt P
          (erdosFoldedIntegrand m + c2Folded.f' m * (s - m) + c2Folded.M₂ * (s - m) ^ 2) s := by
      intro s _
      have hs1 : HasDerivAt (fun t : ℝ ↦ t - m) 1 s := (hasDerivAt_id s).sub_const m
      have hs2 : HasDerivAt (fun t : ℝ ↦ (t - m) ^ 2 / 2) (s - m) s := by
        refine (((hs1.pow 2).div_const 2)).congr_deriv ?_
        norm_num
      have hs3 : HasDerivAt (fun t : ℝ ↦ (t - m) ^ 3 / 3) ((s - m) ^ 2) s := by
        refine (((hs1.pow 3).div_const 3)).congr_deriv ?_
        norm_num
      refine ((((hasDerivAt_id s).const_mul (erdosFoldedIntegrand m)).add
        (hs2.const_mul (c2Folded.f' m))).add (hs3.const_mul c2Folded.M₂)).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp only [P, m]
    ring
  have hM2_term : (c2Folded.M₂ / 12) * (b - a) ^ 3 ≤ 250 * (b - a) ^ 3 := by
    have : 0 ≤ (b - a) ^ 3 := by positivity [sub_nonneg.mpr hab.le]
    nlinarith [c2Folded_M₂_le]
  linarith

/-! ### Rational Evaluation at Midpoints and Lower Bound on $C$ -/

private def piLoQ : ℚ := 31415 / 10000
private def piHiQ : ℚ := 31416 / 10000

private def c2LoQ (r : ℚ) : ℚ :=
  1 - (2 * (r * piHiQ)) ^ 2 / 2 + (2 * (r * piHiQ)) ^ 4 / 24 - (2 * (r * piHiQ)) ^ 6 / 720

private def sincHiQ (r : ℚ) : ℚ :=
  1 - (r * piLoQ) ^ 2 / 6 + (r * piLoQ) ^ 4 / 120

private def midpointUpperQ (r : ℚ) : ℚ :=
  16 * c2LoQ r *
    ((piHiQ / 6) * (1 - 2 * r) ^ 2 * (1 + 4 * r) / ((1 + c2LoQ r) / 2) -
      (2 / piHiQ) * (1 - 4 * r / 3) / (sincHiQ r) ^ 2)

private lemma erdosFoldedIntegrand_le_midpointUpperQ {r : ℚ}
    (hr0 : 0 < r) (hr4 : r < 1 / 4) (hc2 : 0 < c2LoQ r) (hsinc_pos : 0 < sincHiQ r)
    (hbr : (piHiQ / 6) * (1 - 2 * r) ^ 2 * (1 + 4 * r) / ((1 + c2LoQ r) / 2) ≤
      (2 / piHiQ) * (1 - 4 * r / 3) / (sincHiQ r) ^ 2) :
    erdosFoldedIntegrand ((r : ℝ) * Real.pi) ≤ (midpointUpperQ r : ℝ) := by
  have hpi_lo : (piLoQ : ℝ) < Real.pi := by
    rw [piLoQ]
    push_cast
    linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (piHiQ : ℝ) := by
    rw [piHiQ]
    push_cast
    linarith [Real.pi_lt_d4]
  have hpi_lo_pos : (0 : ℝ) ≤ piLoQ := by rw [piLoQ]; norm_num
  have hpi_hi_pos : (0 : ℝ) < piHiQ := by rw [piHiQ]; norm_num
  have hr0_r : (0 : ℝ) < r := by exact_mod_cast hr0
  have hr4_r : (r : ℝ) < 1 / 4 := by
    have h : (r : ℝ) < ((1 / 4 : ℚ) : ℝ) := by exact_mod_cast hr4
    push_cast at h
    exact h
  set s : ℝ := (r : ℝ) * Real.pi
  have hs_pos : 0 < s := mul_pos hr0_r Real.pi_pos
  have hs_le_one : s ≤ 1 := by
    have : (r : ℝ) * Real.pi ≤ (1 / 4 : ℝ) * 4 := by nlinarith [Real.pi_lt_four]
    linarith
  have hs_lo : ((r * piLoQ : ℚ) : ℝ) ≤ s := by
    push_cast
    exact mul_le_mul_of_nonneg_left hpi_lo.le hr0_r.le
  have hs_hi : s ≤ ((r * piHiQ : ℚ) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left hpi_hi.le hr0_r.le
  have h2s_le_two : 2 * s ≤ 2 := by linarith
  have h2s_hi_le_two : 2 * ((r * piHiQ : ℚ) : ℝ) ≤ 2 := by
    have : (r : ℝ) * (piHiQ : ℝ) ≤ (1 / 4 : ℝ) * (31416 / 10000 : ℝ) := by
      rw [piHiQ]
      push_cast
      nlinarith
    push_cast
    linarith
  have hc2_r : (0 : ℝ) < (c2LoQ r : ℝ) := by exact_mod_cast hc2
  have hcos2_ge : (c2LoQ r : ℝ) ≤ Real.cos (2 * s) := by
    have h1 := cos_ge_taylor6 (by positivity : 0 ≤ 2 * s) h2s_le_two
    have hpoly_mono :
        (c2LoQ r : ℝ) ≤ 1 - (2 * s) ^ 2 / 2 + (2 * s) ^ 4 / 24 - (2 * s) ^ 6 / 720 := by
      dsimp only [c2LoQ]
      push_cast
      set a : ℝ := 2 * s
      set b : ℝ := 2 * ((r : ℝ) * (piHiQ : ℝ))
      have ha0 : 0 ≤ a := by positivity
      have hab : a ≤ b := by dsimp [a, b]; push_cast at hs_hi; linarith
      have hb2 : b ≤ 2 := by dsimp [b]; push_cast at h2s_hi_le_two; exact h2s_hi_le_two
      have hdiff :
          (1 - a ^ 2 / 2 + a ^ 4 / 24 - a ^ 6 / 720) -
            (1 - b ^ 2 / 2 + b ^ 4 / 24 - b ^ 6 / 720) =
            (b - a) * (b + a) * (1 / 2 - (b ^ 2 + a ^ 2) / 24 +
              (b ^ 4 + b ^ 2 * a ^ 2 + a ^ 4) / 720) := by
        ring
      have hfac : 0 ≤ 1 / 2 - (b ^ 2 + a ^ 2) / 24 +
          (b ^ 4 + b ^ 2 * a ^ 2 + a ^ 4) / 720 := by
        nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a ^ 2), sq_nonneg (b ^ 2)]
      have hprod : 0 ≤ (b - a) * (b + a) * (1 / 2 - (b ^ 2 + a ^ 2) / 24 +
          (b ^ 4 + b ^ 2 * a ^ 2 + a ^ 4) / 720) :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) (by positivity)) hfac
      linarith
    linarith
  have hcos_sq_ge : (1 + (c2LoQ r : ℝ)) / 2 ≤ Real.cos s ^ 2 := by
    have h2 : Real.cos (2 * s) = 2 * Real.cos s ^ 2 - 1 := Real.cos_two_mul s
    linarith
  have hcos_sq_pos : 0 < (1 + (c2LoQ r : ℝ)) / 2 := by linarith
  have hsinc_pos_r : (0 : ℝ) < (sincHiQ r : ℝ) := by exact_mod_cast hsinc_pos
  have hsinc_le : Real.sinc s ≤ (sincHiQ r : ℝ) := by
    have h1 := sinc_le_taylor4 hs_pos (by linarith)
    have hpoly_mono : 1 - s ^ 2 / 6 + s ^ 4 / 120 ≤ (sincHiQ r : ℝ) := by
      dsimp only [sincHiQ]
      push_cast
      set a : ℝ := (r : ℝ) * (piLoQ : ℝ)
      have ha0 : 0 ≤ a := by positivity
      have has : a ≤ s := by dsimp [a]; push_cast at hs_lo; exact hs_lo
      have hdiff :
          (1 - a ^ 2 / 6 + a ^ 4 / 120) - (1 - s ^ 2 / 6 + s ^ 4 / 120) =
            (s - a) * (s + a) * (1 / 6 - (s ^ 2 + a ^ 2) / 120) := by
        ring
      have hfac : 0 ≤ 1 / 6 - (s ^ 2 + a ^ 2) / 120 := by nlinarith
      have hprod : 0 ≤ (s - a) * (s + a) * (1 / 6 - (s ^ 2 + a ^ 2) / 120) :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr has) (by positivity)) hfac
      linarith
    linarith
  have hsinc_actual_pos : 0 < Real.sinc s :=
    Real.sinc_pos (by rw [abs_of_pos hs_pos]; linarith [Real.pi_gt_three])
  have hs_div_pi : s / Real.pi = (r : ℝ) := by
    dsimp [s]
    field_simp [Real.pi_ne_zero]
  have ht1 :
      (Real.pi / 6) * (1 - 2 * s / Real.pi) ^ 2 * (1 + 4 * s / Real.pi) / Real.cos s ^ 2 ≤
        ((piHiQ : ℝ) / 6) * (1 - 2 * (r : ℝ)) ^ 2 * (1 + 4 * (r : ℝ)) /
          ((1 + (c2LoQ r : ℝ)) / 2) := by
    rw [show 2 * s / Real.pi = 2 * (s / Real.pi) by ring,
      show 4 * s / Real.pi = 4 * (s / Real.pi) by ring, hs_div_pi]
    have hnum_nonneg : 0 ≤ (Real.pi / 6) * (1 - 2 * (r : ℝ)) ^ 2 * (1 + 4 * (r : ℝ)) := by
      positivity [Real.pi_pos]
    have hnum_le :
        (Real.pi / 6) * (1 - 2 * (r : ℝ)) ^ 2 * (1 + 4 * (r : ℝ)) ≤
          ((piHiQ : ℝ) / 6) * (1 - 2 * (r : ℝ)) ^ 2 * (1 + 4 * (r : ℝ)) := by
      have : 0 ≤ (1 - 2 * (r : ℝ)) ^ 2 * (1 + 4 * (r : ℝ)) := by positivity
      nlinarith
    exact div_le_div₀ (by positivity) hnum_le hcos_sq_pos hcos_sq_ge
  have ht2 :
      (2 / (piHiQ : ℝ)) * (1 - 4 * (r : ℝ) / 3) / (sincHiQ r : ℝ) ^ 2 ≤
        (2 / Real.pi) * (1 - 4 * s / (3 * Real.pi)) / Real.sinc s ^ 2 := by
    rw [show 4 * s / (3 * Real.pi) = 4 * (s / Real.pi) / 3 by ring, hs_div_pi]
    have h1r : 0 < 1 - 4 * (r : ℝ) / 3 := by linarith
    have hnum_nonneg : 0 ≤ (2 / Real.pi) * (1 - 4 * (r : ℝ) / 3) := by positivity [Real.pi_pos]
    have hnum_le :
        (2 / (piHiQ : ℝ)) * (1 - 4 * (r : ℝ) / 3) ≤
          (2 / Real.pi) * (1 - 4 * (r : ℝ) / 3) := by
      have : 2 / (piHiQ : ℝ) ≤ 2 / Real.pi := by gcongr
      nlinarith
    have hden_le : Real.sinc s ^ 2 ≤ (sincHiQ r : ℝ) ^ 2 := by nlinarith
    exact div_le_div₀ hnum_nonneg hnum_le (sq_pos_of_pos hsinc_actual_pos) hden_le
  have hbr_r :
      ((piHiQ : ℝ) / 6) * (1 - 2 * (r : ℝ)) ^ 2 * (1 + 4 * (r : ℝ)) /
          ((1 + (c2LoQ r : ℝ)) / 2) ≤
        (2 / (piHiQ : ℝ)) * (1 - 4 * (r : ℝ) / 3) / (sincHiQ r : ℝ) ^ 2 := by
    have h : (((piHiQ / 6) * (1 - 2 * r) ^ 2 * (1 + 4 * r) / ((1 + c2LoQ r) / 2) : ℚ) : ℝ) ≤
        (((2 / piHiQ) * (1 - 4 * r / 3) / (sincHiQ r) ^ 2 : ℚ) : ℝ) := by exact_mod_cast hbr
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow,
      Rat.cast_one, Rat.cast_ofNat] using h
  have hbracket :
      (Real.pi / 6) * (1 - 2 * s / Real.pi) ^ 2 * (1 + 4 * s / Real.pi) / Real.cos s ^ 2 -
        (2 / Real.pi) * (1 - 4 * s / (3 * Real.pi)) / Real.sinc s ^ 2 ≤
        ((piHiQ : ℝ) / 6) * (1 - 2 * (r : ℝ)) ^ 2 * (1 + 4 * (r : ℝ)) /
          ((1 + (c2LoQ r : ℝ)) / 2) -
          (2 / (piHiQ : ℝ)) * (1 - 4 * (r : ℝ) / 3) / (sincHiQ r : ℝ) ^ 2 := by
    linarith
  have hbracket_nonpos :
      ((piHiQ : ℝ) / 6) * (1 - 2 * (r : ℝ)) ^ 2 * (1 + 4 * (r : ℝ)) /
          ((1 + (c2LoQ r : ℝ)) / 2) -
        (2 / (piHiQ : ℝ)) * (1 - 4 * (r : ℝ) / 3) / (sincHiQ r : ℝ) ^ 2 ≤ 0 := by
    linarith
  have hrhs_eq : (midpointUpperQ r : ℝ) =
      16 * (c2LoQ r : ℝ) * (((piHiQ : ℝ) / 6) * (1 - 2 * (r : ℝ)) ^ 2 * (1 + 4 * (r : ℝ)) /
        ((1 + (c2LoQ r : ℝ)) / 2) -
        (2 / (piHiQ : ℝ)) * (1 - 4 * (r : ℝ) / 3) / (sincHiQ r : ℝ) ^ 2) := by
    dsimp only [midpointUpperQ]
    simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_add, Rat.cast_pow,
      Rat.cast_one, Rat.cast_ofNat]
  rw [erdosFoldedIntegrand, hrhs_eq]
  nlinarith

private def upperA : List ℤ :=
  [-10956, -10794, -10632, -10472, -10312, -10154, -9996, -9839,
   -9682, -9527, -9373, -9219, -9067, -8916, -8765, -8616,
   -8467, -8320, -8174, -8029, -7884, -7741, -7599, -7459,
   -7319, -7180, -7043, -6907, -6772, -6638, -6505, -6374,
   -6243, -6114, -5987, -5860, -5735, -5610, -5487, -5366,
   -5245, -5126, -5009, -4892, -4777, -4663, -4550, -4439,
   -4329, -4220, -4112, -4006, -3901, -3798, -3696, -3595,
   -3495, -3397, -3300, -3205, -3111, -3018, -2927, -2836]

private def upperB : List ℤ :=
  [-2748, -2660, -2574, -2490, -2406, -2324, -2244, -2165,
   -2087, -2010, -1935, -1861, -1789, -1718, -1648, -1580,
   -1513, -1448, -1384, -1321, -1260, -1200, -1141, -1084,
   -1028, -974, -921, -869, -819, -770, -723, -676,
   -632, -588, -546, -506, -467, -429, -393, -358,
   -324, -292, -261, -232, -204, -177, -152, -128,
   -106, -85, -65, -47, -31, -15, -1, 11,
   22, 32, 40, 46, 52, 55, 58]

private lemma erdosFolded_subinterval_le (k : ℕ) (hk : k < 127)
    (hc2 : 0 < c2LoQ ((2 * (k : ℚ) + 1) / 1024))
    (hbr : let r : ℚ := (2 * (k : ℚ) + 1) / 1024
      (piHiQ / 6) * (1 - 2 * r) ^ 2 * (1 + 4 * r) / ((1 + c2LoQ r) / 2) ≤
        (2 / piHiQ) * (1 - 4 * r / 3) / (sincHiQ r) ^ 2)
    (hnonpos : midpointUpperQ ((2 * (k : ℚ) + 1) / 1024) ≤ 0)
    (q : ℚ)
    (hq : (piLoQ / 512) * midpointUpperQ ((2 * (k : ℚ) + 1) / 1024) +
      250 * (piHiQ / 512) ^ 3 ≤ q) :
    ∫ s in ((k : ℝ) * (Real.pi / 512))..(((k + 1 : ℕ) : ℝ) * (Real.pi / 512)),
      erdosFoldedIntegrand s ≤ (q : ℝ) := by
  have ha : 0 ≤ (k : ℝ) * (Real.pi / 512) := by positivity [Real.pi_pos]
  have hab : (k : ℝ) * (Real.pi / 512) < ((k + 1 : ℕ) : ℝ) * (Real.pi / 512) := by
    push_cast
    linarith [Real.pi_pos]
  have hb : ((k + 1 : ℕ) : ℝ) * (Real.pi / 512) ≤ Real.pi / 4 := by
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ 128 := by exact_mod_cast (show k + 1 ≤ 128 by omega)
    nlinarith [Real.pi_pos]
  have hsub := midpoint_upper_bound_subinterval ha hab hb
  have hdiff : ((k + 1 : ℕ) : ℝ) * (Real.pi / 512) - (k : ℝ) * (Real.pi / 512) =
      Real.pi / 512 := by
    push_cast
    ring
  have hmid : ((k : ℝ) * (Real.pi / 512) + ((k + 1 : ℕ) : ℝ) * (Real.pi / 512)) / 2 =
      (((2 * (k : ℚ) + 1) / 1024 : ℚ) : ℝ) * Real.pi := by
    push_cast
    ring
  rw [hdiff, hmid] at hsub
  set r : ℚ := (2 * (k : ℚ) + 1) / 1024
  have hr0 : 0 < r := by
    dsimp [r]
    positivity
  have hr4 : r < 1 / 4 := by
    dsimp [r]
    have hk_q : (k : ℚ) ≤ 126 := by exact_mod_cast (show k ≤ 126 by omega)
    linarith
  have hsinc_q : 0 < sincHiQ r := by
    have hr_le : r ≤ 253 / 1024 := by
      dsimp [r]
      have hk_q : (k : ℚ) ≤ 126 := by exact_mod_cast (show k ≤ 126 by omega)
      linarith
    dsimp only [sincHiQ]
    rw [piLoQ]
    norm_num
    nlinarith [sq_nonneg r]
  have hmid_val := erdosFoldedIntegrand_le_midpointUpperQ hr0 hr4 hc2 hsinc_q hbr
  have hmid_nonpos_r : (midpointUpperQ r : ℝ) ≤ 0 := by
    exact_mod_cast hnonpos
  have hpi_lo : ((piLoQ : ℝ) / 512) ≤ Real.pi / 512 := by
    rw [piLoQ]
    push_cast
    linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi ≤ (piHiQ : ℝ) := by
    rw [piHiQ]
    push_cast
    linarith [Real.pi_lt_d4]
  have hq_r : (((piLoQ / 512) * midpointUpperQ r + 250 * (piHiQ / 512) ^ 3 : ℚ) : ℝ) ≤
      (q : ℝ) := by
    exact_mod_cast hq
  push_cast at hq_r
  have hprod1 : (Real.pi / 512) * erdosFoldedIntegrand ((r : ℝ) * Real.pi) ≤
      ((piLoQ : ℝ) / 512) * (midpointUpperQ r : ℝ) := by
    calc (Real.pi / 512) * erdosFoldedIntegrand ((r : ℝ) * Real.pi)
        ≤ (Real.pi / 512) * (midpointUpperQ r : ℝ) :=
          mul_le_mul_of_nonneg_left hmid_val (by positivity [Real.pi_pos])
      _ ≤ ((piLoQ : ℝ) / 512) * (midpointUpperQ r : ℝ) :=
          mul_le_mul_of_nonpos_right hpi_lo hmid_nonpos_r
  have hprod2 : 250 * (Real.pi / 512) ^ 3 ≤ 250 * ((piHiQ : ℝ) / 512) ^ 3 := by
    have : 0 ≤ Real.pi / 512 := by positivity [Real.pi_pos]
    gcongr
  linarith

private lemma erdosIntegral_re_chunkA :
    ∑ k ∈ Finset.range 64,
        ∫ s in ((k : ℝ) * (Real.pi / 512))..(((k + 1 : ℕ) : ℝ) * (Real.pi / 512)),
          erdosFoldedIntegrand s ≤
      ((∑ k ∈ Finset.range 64, upperA.getD k 0 : ℤ) : ℝ) / 1000000 := by
  have hterm : ∀ k ∈ Finset.range 64,
      ∫ s in ((k : ℝ) * (Real.pi / 512))..(((k + 1 : ℕ) : ℝ) * (Real.pi / 512)),
        erdosFoldedIntegrand s ≤ (((upperA.getD k 0 : ℚ) / 1000000 : ℚ) : ℝ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    refine erdosFolded_subinterval_le k (by omega) ?_ ?_ ?_ ((upperA.getD k 0 : ℚ) / 1000000) ?_
    · interval_cases k <;> simp only [c2LoQ, piHiQ] <;> norm_num
    · interval_cases k <;> simp only [c2LoQ, sincHiQ, piLoQ, piHiQ] <;> norm_num
    · interval_cases k <;> simp only [midpointUpperQ, c2LoQ, sincHiQ, piLoQ, piHiQ] <;> norm_num
    · interval_cases k <;>
        simp [midpointUpperQ, c2LoQ, sincHiQ, piLoQ, piHiQ, upperA] <;>
        norm_num
  have hsum := Finset.sum_le_sum hterm
  have hrhs : ∑ k ∈ Finset.range 64, (((upperA.getD k 0 : ℚ) / 1000000 : ℚ) : ℝ) =
      ((∑ k ∈ Finset.range 64, upperA.getD k 0 : ℤ) : ℝ) / 1000000 := by
    push_cast
    rw [← Finset.sum_div]
  linarith

private lemma erdosIntegral_re_chunkB :
    ∑ j ∈ Finset.range 63,
        ∫ s in (((j + 64 : ℕ) : ℝ) * (Real.pi / 512))..
          (((j + 64 + 1 : ℕ) : ℝ) * (Real.pi / 512)),
          erdosFoldedIntegrand s ≤
      ((∑ j ∈ Finset.range 63, upperB.getD j 0 : ℤ) : ℝ) / 1000000 := by
  have hterm : ∀ j ∈ Finset.range 63,
      ∫ s in (((j + 64 : ℕ) : ℝ) * (Real.pi / 512))..
        (((j + 64 + 1 : ℕ) : ℝ) * (Real.pi / 512)),
        erdosFoldedIntegrand s ≤ (((upperB.getD j 0 : ℚ) / 1000000 : ℚ) : ℝ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    refine erdosFolded_subinterval_le (j + 64) (by omega) ?_ ?_ ?_
      ((upperB.getD j 0 : ℚ) / 1000000) ?_
    · interval_cases j <;> simp only [c2LoQ, piHiQ] <;> norm_num
    · interval_cases j <;> simp only [c2LoQ, sincHiQ, piLoQ, piHiQ] <;> norm_num
    · interval_cases j <;> simp only [midpointUpperQ, c2LoQ, sincHiQ, piLoQ, piHiQ] <;> norm_num
    · interval_cases j <;>
        simp [midpointUpperQ, c2LoQ, sincHiQ, piLoQ, piHiQ, upperB] <;>
        norm_num
  have hsum := Finset.sum_le_sum hterm
  have hrhs : ∑ j ∈ Finset.range 63, (((upperB.getD j 0 : ℚ) / 1000000 : ℚ) : ℝ) =
      ((∑ j ∈ Finset.range 63, upperB.getD j 0 : ℤ) : ℝ) / 1000000 := by
    push_cast
    rw [← Finset.sum_div]
  linarith

private lemma erdosIntegral_re_tail127 :
    ∫ s in ((127 : ℝ) * (Real.pi / 512))..(((127 + 1 : ℕ) : ℝ) * (Real.pi / 512)),
      erdosFoldedIntegrand s ≤ 1 / 576 := by
  set a : ℝ := (127 : ℝ) * (Real.pi / 512)
  set b : ℝ := ((127 + 1 : ℕ) : ℝ) * (Real.pi / 512)
  have hab : a ≤ b := by dsimp [a, b]; linarith [Real.pi_pos]
  have hint_all : IntervalIntegrable erdosFoldedIntegrand MeasureTheory.volume 0 (Real.pi / 4) :=
    continuousOn_erdosFoldedIntegrand.intervalIntegrable_of_Icc (by positivity [Real.pi_pos])
  have hint_ab : IntervalIntegrable erdosFoldedIntegrand MeasureTheory.volume a b :=
    hint_all.mono_set (by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by positivity [Real.pi_pos])]
      refine Set.Icc_subset_Icc (by dsimp [a]; positivity [Real.pi_pos]) ?_
      dsimp [b]
      linarith [Real.pi_pos])
  have hpt : ∀ s ∈ Set.Icc a b, erdosFoldedIntegrand s ≤ (2 / 9 : ℝ) := by
    intro s hs
    have hs_lo : (127 : ℝ) * (Real.pi / 512) ≤ s := hs.1
    have hs0 : 0 ≤ s := le_trans (by positivity [Real.pi_pos]) hs_lo
    have hs_hi : s ≤ Real.pi / 4 := by
      have : b = Real.pi / 4 := by dsimp [b]; ring
      linarith [hs.2]
    have hcos2_nonneg : 0 ≤ Real.cos (2 * s) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
    have hcos2_le : Real.cos (2 * s) ≤ 1 / 64 := by
      have hsin : Real.cos (2 * s) = Real.sin (Real.pi / 2 - 2 * s) :=
        (Real.sin_pi_div_two_sub (2 * s)).symm
      have harg0 : 0 ≤ Real.pi / 2 - 2 * s := by linarith
      have hle1 := Real.sin_le harg0
      linarith [Real.pi_lt_four]
    have hcos_sq_ge : (1 / 2 : ℝ) ≤ Real.cos s ^ 2 := by
      have hcos_sq : Real.cos s ^ 2 = (1 + Real.cos (2 * s)) / 2 := by
        rw [Real.cos_two_mul]
        ring
      linarith
    have hsub1_nonneg : 0 ≤ 1 - 2 * s / Real.pi := by
      have : 2 * s / Real.pi ≤ 1 / 2 := by
        rw [div_le_div_iff₀ Real.pi_pos zero_lt_two]
        linarith
      linarith
    have hsub1_le : (1 - 2 * s / Real.pi) ^ 2 ≤ 1 / 3 := by
      have h1 : 1 - 2 * s / Real.pi ≤ 129 / 256 := by
        have h2 : 127 / 256 ≤ 2 * s / Real.pi := by
          rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
          linarith
        linarith
      nlinarith
    have hadd_le : 1 + 4 * s / Real.pi ≤ 2 := by
      have : 4 * s / Real.pi ≤ 1 := by
        rw [div_le_one Real.pi_pos]
        linarith
      linarith
    have hadd_nonneg : 0 ≤ 1 + 4 * s / Real.pi := by positivity [Real.pi_pos]
    have hnum1_nonneg : 0 ≤ (Real.pi / 6) * (1 - 2 * s / Real.pi) ^ 2 * (1 + 4 * s / Real.pi) :=
      mul_nonneg (mul_nonneg (by positivity [Real.pi_pos]) (sq_nonneg _)) hadd_nonneg
    have hnum1_le :
        (Real.pi / 6) * (1 - 2 * s / Real.pi) ^ 2 * (1 + 4 * s / Real.pi) ≤ 4 / 9 := by
      have hpi4 : Real.pi / 6 ≤ 2 / 3 := by linarith [Real.pi_lt_four]
      have hprod1 : (Real.pi / 6) * (1 - 2 * s / Real.pi) ^ 2 ≤ (2 / 3) * (1 / 3) :=
        mul_le_mul hpi4 hsub1_le (sq_nonneg _) (by norm_num)
      have hprod2 : (Real.pi / 6) * (1 - 2 * s / Real.pi) ^ 2 * (1 + 4 * s / Real.pi) ≤
          (2 / 3 * (1 / 3)) * 2 :=
        mul_le_mul hprod1 hadd_le hadd_nonneg (by norm_num)
      linarith
    have hterm1_le :
        (Real.pi / 6) * (1 - 2 * s / Real.pi) ^ 2 * (1 + 4 * s / Real.pi) / Real.cos s ^ 2 ≤
          8 / 9 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hterm2_nonneg : 0 ≤ (2 / Real.pi) * (1 - 4 * s / (3 * Real.pi)) / Real.sinc s ^ 2 := by
      have h4s : 4 * s / (3 * Real.pi) ≤ 1 := by
        rw [div_le_one (by positivity [Real.pi_pos])]
        linarith [Real.pi_pos]
      exact div_nonneg (mul_nonneg (by positivity [Real.pi_pos]) (by linarith)) (sq_nonneg _)
    rw [erdosFoldedIntegrand]
    nlinarith
  have hmono := intervalIntegral.integral_mono_on hab hint_ab
    (Continuous.intervalIntegrable (by fun_prop) _ _) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hlen : b - a ≤ 1 / 128 := by
    have : b - a = Real.pi / 512 := by dsimp [a, b]; ring
    linarith [Real.pi_lt_four]
  nlinarith

private lemma erdosIntegral_re_le : erdosIntegral.re ≤ -0.472 := by
  rw [erdosIntegral_re_eq_folded]
  have hint_all : IntervalIntegrable erdosFoldedIntegrand MeasureTheory.volume 0 (Real.pi / 4) :=
    continuousOn_erdosFoldedIntegrand.intervalIntegrable_of_Icc (by positivity [Real.pi_pos])
  let pt : ℕ → ℝ := fun k ↦ (k : ℝ) * (Real.pi / 512)
  have hsum_int :
      ∑ k ∈ Finset.range 128, ∫ s in pt k..pt (k + 1), erdosFoldedIntegrand s =
        ∫ s in (0 : ℝ)..(Real.pi / 4), erdosFoldedIntegrand s := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (n := 128)
      (f := erdosFoldedIntegrand) (a := pt) fun k hk ↦ hint_all.mono_set (by
        have hle : pt k ≤ pt (k + 1) := by dsimp [pt]; push_cast; linarith [Real.pi_pos]
        rw [Set.uIcc_of_le hle, Set.uIcc_of_le (by positivity [Real.pi_pos])]
        refine Set.Icc_subset_Icc (by dsimp [pt]; positivity [Real.pi_pos]) ?_
        dsimp [pt]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≤ 128 := by exact_mod_cast hk
        nlinarith [Real.pi_pos])
    rw [h]
    simp [pt, show (128 : ℝ) * (Real.pi / 512) = Real.pi / 4 by ring]
  rw [← hsum_int]
  have hsplit1 :
      ∑ k ∈ Finset.range 128, ∫ s in pt k..pt (k + 1), erdosFoldedIntegrand s =
        (∑ k ∈ Finset.range 127, ∫ s in pt k..pt (k + 1), erdosFoldedIntegrand s) +
          ∫ s in pt 127..pt (127 + 1), erdosFoldedIntegrand s :=
    Finset.sum_range_succ _ 127
  have hsplit2 :
      ∑ k ∈ Finset.range 127, ∫ s in pt k..pt (k + 1), erdosFoldedIntegrand s =
        (∑ k ∈ Finset.range 64, ∫ s in pt k..pt (k + 1), erdosFoldedIntegrand s) +
          ∑ j ∈ Finset.range 63, ∫ s in pt (j + 64)..pt (j + 64 + 1), erdosFoldedIntegrand s := by
    rw [show 127 = 64 + 63 by norm_num, Finset.sum_range_add]
    simp only [Nat.add_comm 64]
  have hsumA_z : (∑ k ∈ Finset.range 64, upperA.getD k 0) ≤ -416780 := by decide
  have hsumB_z : (∑ j ∈ Finset.range 63, upperB.getD j 0) ≤ -57093 := by decide
  have hA_r : ((∑ k ∈ Finset.range 64, upperA.getD k 0 : ℤ) : ℝ) / 1000000 ≤
      (-416780 : ℝ) / 1000000 := by
    have : ((∑ k ∈ Finset.range 64, upperA.getD k 0 : ℤ) : ℝ) ≤ (-416780 : ℝ) := by
      exact_mod_cast hsumA_z
    linarith
  have hB_r : ((∑ j ∈ Finset.range 63, upperB.getD j 0 : ℤ) : ℝ) / 1000000 ≤
      (-57093 : ℝ) / 1000000 := by
    have : ((∑ j ∈ Finset.range 63, upperB.getD j 0 : ℤ) : ℝ) ≤ (-57093 : ℝ) := by
      exact_mod_cast hsumB_z
    linarith
  have hA := erdosIntegral_re_chunkA
  have hB := erdosIntegral_re_chunkB
  have hT := erdosIntegral_re_tail127
  dsimp only [pt] at hsplit1 hsplit2
  linarith

/-- The real part of `erdosIntegral` is strictly negative. -/
theorem erdosIntegral_re_lt_zero : erdosIntegral.re < 0 := by
  linarith [erdosIntegral_re_le]

/-- The lower-bound constant `erdosConst` satisfies `1 < erdosConst`. -/
theorem one_lt_erdosConst : 1 < erdosConst := by
  rw [erdosConst_def, Real.one_lt_exp_iff]
  have hre : 0 < -erdosIntegral.re := by linarith [erdosIntegral_re_lt_zero]
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  positivity

/-- The lower-bound constant `erdosConst` satisfies `1.037 < erdosConst`. -/
theorem erdosConst_gt_1037 : (1.037 : ℝ) < erdosConst := by
  rw [erdosConst_def]
  have hpi : 3.1415 ^ 2 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_d4]
  have hexp_arg : (0.03638 : ℝ) ≤ -erdosIntegral.re * Real.pi ^ 2 / 128 := by
    nlinarith [erdosIntegral_re_le]
  have hseries := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.03638) 3
  have hval : (1.037 : ℝ) < ∑ i ∈ Finset.range 3, (0.03638 : ℝ) ^ i / Nat.factorial i := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  exact lt_of_lt_of_le (hval.trans_le hseries) (Real.exp_le_exp.mpr hexp_arg)

end Papers.arxiv_2512_14251
