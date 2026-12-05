module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Yang, Qipeng Zhang, "Bifurcation of
   limit cycles from a cubic reversible isochrone", arXiv:2503.09004,
   https://arxiv.org/abs/2503.09004. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09004.PeriodIntegrals
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Landen
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Evaluation of Generating Period Integrals via Elliptic Integrals and Landen Monotonicity

This module evaluates the generating period integrals `I_{0, 1}(h)`, `I_{1, 1}(h)`, `I_{2, 1}(h)`,
and `I_{3, 1}(h)` for `h > 0` via complete elliptic integrals `K(k)` and `E(k)` with modulus
`k = √(1 - u(h)⁴)`, and proves strict monotonicity of `I_{1, 1}(h) / h` via the Landen transform:

1. **Exact trigonometric substitution (`integral_radicand_subst`)**:
   `t = u(h)⁻¹ √(1 - k² sin² θ)`.
2. **Closed forms for `i = 0, 1, 2, 3`**: `I_{0, 1} = I_{2, 1} = -4 π h`,
   `I_{1, 1} = ((u⁴ + 1) K(k) - 2 E(k)) / u > 0`,
   `I_{3, 1} = (-2 u⁴ K(k) + (u⁴ + 1) E(k)) / (3 u³) > 0`.
3. **Landen monotonicity (`n ≤ 2` bound)**: with `r = (1 - u²) / (1 + u²) ∈ (0, 1)`,
   `I_{1, 1}(h(u)) / h(u) = 16 √(1 - r²) / r² * (K(r) - E(r))` increases on `(0, 1)` so
   `I_{1, 1}(h) / h` strictly decreases on `(0, ∞)` from `4 π` (`0⁺`) to `0` (`+∞`).

## Main declarations

* `sqrt_one_sub_uOfH_pow_four_eq`, `integral_radicand_subst`
* `periodIntegral_two_one_eq`, `periodIntegral_zero_one_eq`, `periodIntegral_one_one_eq`,
  `periodIntegral_one_one_eq_h_form`, `periodIntegral_one_one_pos`, `periodIntegral_three_one_eq`,
  `periodIntegral_three_one_eq_h_form`, `periodIntegral_three_one_pos`
* `landenModulus`, `periodIntegral_one_one_div_h_eq_landen`,
  `periodIntegral_one_one_div_h_eq_integral`,
  `two_sub_sq_mul_legendreK_sub_two_mul_legendreEc_pos`
* `hasDerivAt_periodIntegral_one_one_div_h_comp_hOfU`, `hasDerivAt_periodIntegral_one_one_div_h`,
  `deriv_periodIntegral_one_one_div_h_neg`, `strictMonoOn_periodIntegral_one_one_div_h_comp_hOfU`,
  `strictAntiOn_periodIntegral_one_one_div_h`, `abelianIntegral_le_two_zeros_le_one`,
  `tendsto_periodIntegral_one_one_div_h_zero`, `tendsto_periodIntegral_one_one_div_h_atTop`

## Source correspondence

* `main.tex`: Lemma 2.4 (`(2.14)`–`(2.17)`) and `n = 1, 2`
  uniqueness in Theorem 1.1 (`Section 3.1`).

## Formalization Notes

* **`main.tex:222` (`I_{1,1}` sign error)**: prints `-(I_{1,1}(h))`, whereas `I_{1,1}(h) > 0`.
* **`main.tex:223, 242, 246` (`I_{3,1}` sign and missing `b` factor)**: `main.tex:242` omits `b`
  in `-a k² / (3 b) J₀`, flipping the sign and inserting a spurious factor
  `√(8h + 1 - 4√(4h² + h))` on `8√(4h² + h)` in `main.tex:223`; exact identity is
  `periodIntegral_three_one_eq_h_form`.
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory Real Set TauCeti.Real
open scoped Topology

namespace Papers.arxiv_2503_09004

/-! ### 1. Elliptic Modulus and Trigonometric Substitution -/

section EllipticSubst

/-- Positivity of the elliptic modulus `k = √(1 - u(h)⁴)` for `h > 0`. -/
lemma sqrt_one_sub_uOfH_pow_four_pos {h : ℝ} (hh : 0 < h) :
    0 < Real.sqrt (1 - uOfH h ^ 4) :=
  Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ (uOfH_pos hh).le (uOfH_lt_one hh) (by norm_num)))

/-- Strict upper bound `√(1 - u(h)⁴) < 1` for `h > 0`. -/
lemma sqrt_one_sub_uOfH_pow_four_lt_one {h : ℝ} (hh : 0 < h) :
    Real.sqrt (1 - uOfH h ^ 4) < 1 := by
  rw [Real.sqrt_lt' one_pos, one_pow]; linarith [pow_pos (uOfH_pos hh) 4]

/-- Squared modulus bound `√(1 - u(h)⁴)² < 1` for `h > 0`. -/
lemma sqrt_one_sub_uOfH_pow_four_sq_lt_one {h : ℝ} (hh : 0 < h) :
    Real.sqrt (1 - uOfH h ^ 4) ^ 2 < 1 := by
  have := sqrt_one_sub_uOfH_pow_four_pos hh
  have := sqrt_one_sub_uOfH_pow_four_lt_one hh; nlinarith

private lemma sq_sqrt_one_sub_uOfH_pow_four {h : ℝ} (hh : 0 < h) :
    Real.sqrt (1 - uOfH h ^ 4) ^ 2 = 1 - uOfH h ^ 4 :=
  Real.sq_sqrt (sub_nonneg.mpr (pow_lt_one₀ (uOfH_pos hh).le (uOfH_lt_one hh) (by norm_num)).le)

/-- Radical representation of the elliptic modulus `k = √(1 - u(h)⁴)` in terms of `h > 0`. -/
theorem sqrt_one_sub_uOfH_pow_four_eq {h : ℝ} (hh : 0 < h) :
    Real.sqrt (1 - uOfH h ^ 4) =
      2 * Real.sqrt 2 *
        Real.sqrt (Real.sqrt (4 * h ^ 2 + h) / (8 * h + 1 + 4 * Real.sqrt (4 * h ^ 2 + h))) := by
  have hu0 := uOfH_pos hh; have h8 := eight_mul_sqrt_eq hh
  have hinv_sq : (uOfH h)⁻¹ ^ 2 = 8 * h + 1 + 4 * Real.sqrt (4 * h ^ 2 + h) := by
    rw [inv_uOfH_eq_sqrt hh.le, Real.sq_sqrt (by positivity)]
  rw [eq_div_iff (pow_ne_zero 2 hu0.ne')] at h8
  rw [show 1 - uOfH h ^ 4 =
      8 * (Real.sqrt (4 * h ^ 2 + h) / (8 * h + 1 + 4 * Real.sqrt (4 * h ^ 2 + h))) by
    rw [← h8, ← hinv_sq, inv_pow]; field_simp [hu0.ne']]
  rw [Real.sqrt_mul (by norm_num), show Real.sqrt 8 = 2 * Real.sqrt 2 by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]]

private lemma one_sub_sq_mul_sin_sq_pos {k : ℝ} (hk : k ^ 2 < 1) (θ : ℝ) :
    0 < 1 - k ^ 2 * Real.sin θ ^ 2 := by
  have := Real.sin_sq_le_one θ; nlinarith [sq_nonneg k]

private lemma hasDerivAt_one_sub_sq_mul_sin_sq (k θ : ℝ) :
    HasDerivAt (fun α ↦ 1 - k ^ 2 * Real.sin α ^ 2) (-k ^ 2 * (2 * Real.sin θ * Real.cos θ)) θ :=
  ((hasDerivAt_const θ 1).sub (((Real.hasDerivAt_sin θ).pow 2).const_mul (k ^ 2))).congr_deriv
    (by ring)

private lemma continuousOn_zpow_mul_sqrt_radicand (i : ℤ) {h : ℝ} (hh : 0 < h) :
    ContinuousOn (fun t ↦ t ^ (i - 3) * Real.sqrt (radicand h t))
      (Icc (uOfH h) (uOfH h)⁻¹) := by
  have hrad : ContinuousOn (radicand h) (Icc (uOfH h) (uOfH h)⁻¹) := by
    rw [show radicand h = fun t ↦ -t ^ 4 + (16 * h + 2) * t ^ 2 - 1 from
      funext fun t ↦ radicand_def h t]; fun_prop
  exact ((continuousOn_id : ContinuousOn id (Icc _ _)).zpow₀ (i - 3) fun t ht ↦
    Or.inl ((uOfH_pos hh).trans_le ht.1).ne').mul hrad.sqrt

/-- Exact trigonometric substitution `t = u(h)⁻¹ √(1 - k² sin² θ)` from `[0, π / 2]` onto
`[u(h), u(h)⁻¹]`, where `k = √(1 - u(h)⁴)`. -/
theorem integral_radicand_subst (i : ℤ) {h : ℝ} (hh : 0 < h) :
    ∫ t in uOfH h..(uOfH h)⁻¹, t ^ (i - 3) * Real.sqrt (radicand h t) =
      uOfH h ^ (-i) * Real.sqrt (1 - uOfH h ^ 4) ^ 4 *
        ∫ θ in (0 : ℝ)..(π / 2),
          (1 - Real.sqrt (1 - uOfH h ^ 4) ^ 2 * Real.sin θ ^ 2) ^ ((i - 4 : ℝ) / 2) *
            Real.sin θ ^ 2 * Real.cos θ ^ 2 := by
  set u := uOfH h; set k := Real.sqrt (1 - u ^ 4)
  have hu0 := uOfH_pos hh; have hk2 : k ^ 2 = 1 - u ^ 4 := sq_sqrt_one_sub_uOfH_pow_four hh
  have hk_sq_lt : k ^ 2 < 1 := sqrt_one_sub_uOfH_pow_four_sq_lt_one hh
  have hD_pos : ∀ θ, 0 < 1 - k ^ 2 * Real.sin θ ^ 2 := one_sub_sq_mul_sin_sq_pos hk_sq_lt
  let φ : ℝ → ℝ := fun θ ↦ u⁻¹ * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)
  let φ' : ℝ → ℝ := fun θ ↦
    u⁻¹ * (-k ^ 2 * Real.sin θ * Real.cos θ / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))
  have hφ_deriv : ∀ θ ∈ uIcc (0 : ℝ) (π / 2), HasDerivAt φ (φ' θ) θ := fun θ _ ↦
    (((hasDerivAt_one_sub_sq_mul_sin_sq k θ).sqrt (hD_pos θ).ne').const_mul u⁻¹).congr_deriv
      (by dsimp only [φ']; ring)
  have hφ'_cont : ContinuousOn φ' (uIcc (0 : ℝ) (π / 2)) :=
    (continuous_const.mul (Continuous.div (by fun_prop)
      ((by fun_prop : Continuous fun θ ↦ 1 - k ^ 2 * Real.sin θ ^ 2).sqrt)
      fun θ ↦ (Real.sqrt_pos.mpr (hD_pos θ)).ne')).continuousOn
  have himg : φ '' uIcc (0 : ℝ) (π / 2) ⊆ Icc u u⁻¹ := by
    rintro _ ⟨θ, _, rfl⟩; have hs := Real.sin_sq_le_one θ
    have hlo : (u ^ 2) ^ 2 ≤ 1 - k ^ 2 * Real.sin θ ^ 2 := by
      rw [show (u ^ 2) ^ 2 = 1 - k ^ 2 by rw [hk2]; ring]
      nlinarith [sq_nonneg k, sq_nonneg (Real.sin θ)]
    exact ⟨(show u = u⁻¹ * u ^ 2 by field_simp [hu0.ne']).trans_le
        (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hlo) (inv_nonneg.mpr hu0.le)),
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity,
        by nlinarith [sq_nonneg k, sq_nonneg (Real.sin θ)]⟩)
        (inv_nonneg.mpr hu0.le)).trans_eq (mul_one _)⟩
  have hcomp := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont
    ((continuousOn_zpow_mul_sqrt_radicand i hh).mono himg)
  rw [show φ 0 = u⁻¹ by simp [φ], show φ (π / 2) = u by
    simp only [φ, Real.sin_pi_div_two, one_pow, mul_one]
    rw [show 1 - k ^ 2 = (u ^ 2) ^ 2 by rw [hk2]; ring, Real.sqrt_sq (sq_nonneg u)]
    field_simp [hu0.ne'], intervalIntegral.integral_symm u u⁻¹] at hcomp
  have hint_eq : (∫ θ in (0 : ℝ)..(π / 2),
        ((fun t ↦ t ^ (i - 3) * Real.sqrt (radicand h t)) ∘ φ) θ * φ' θ) =
      -(u ^ (-i) * k ^ 4 * ∫ θ in (0 : ℝ)..(π / 2),
        (1 - k ^ 2 * Real.sin θ ^ 2) ^ ((i - 4 : ℝ) / 2) * Real.sin θ ^ 2 * Real.cos θ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 2)] at hθ
    have hsin_nn := Real.sin_nonneg_of_mem_Icc ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩
    have hcos_nn := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
    set D := 1 - k ^ 2 * Real.sin θ ^ 2; set S := Real.sqrt D
    have hφ2 : φ θ ^ 2 = u⁻¹ ^ 2 * D := by
      dsimp only [φ]; rw [mul_pow, Real.sq_sqrt (hD_pos θ).le]
    have hsqrt_rad : Real.sqrt (radicand h (φ θ)) =
        u ^ (-2 : ℤ) * k ^ 2 * Real.sin θ * Real.cos θ := by
      rw [radicand_eq_factor hh (φ θ),
        show φ θ ^ 2 - u ^ 2 = u⁻¹ ^ 2 * k ^ 2 * Real.cos θ ^ 2 by
          rw [hφ2, Real.cos_sq' θ]; dsimp only [D]; rw [hk2]; field_simp [hu0.ne']; ring,
        show u⁻¹ ^ 2 - φ θ ^ 2 = u⁻¹ ^ 2 * k ^ 2 * Real.sin θ ^ 2 by
          rw [hφ2]; dsimp only [D]; ring,
        show u⁻¹ ^ 2 * k ^ 2 * Real.cos θ ^ 2 * (u⁻¹ ^ 2 * k ^ 2 * Real.sin θ ^ 2) =
          (u ^ (-2 : ℤ) * k ^ 2 * Real.sin θ * Real.cos θ) ^ 2 by
          rw [zpow_neg, zpow_two, inv_pow]; ring]
      exact Real.sqrt_sq (by positivity)
    have hS_pow : S ^ (i - 3) * S⁻¹ = D ^ ((i - 4 : ℝ) / 2) := by
      rw [← Real.rpow_intCast S (i - 3), ← Real.rpow_neg_one S,
        ← Real.rpow_add (Real.sqrt_pos.mpr (hD_pos θ)), Real.sqrt_eq_rpow D,
        ← Real.rpow_mul (hD_pos θ).le]; congr 1; push_cast; ring
    have hu_pow : (u⁻¹) ^ (i - 3) * u ^ (-2 : ℤ) * u⁻¹ = u ^ (-i) := by
      rw [inv_zpow, ← zpow_neg, show u⁻¹ = u ^ (-1 : ℤ) by rw [zpow_neg_one],
        ← zpow_add₀ hu0.ne', ← zpow_add₀ hu0.ne']; congr 1; ring
    dsimp only [Function.comp_apply, φ, φ']; rw [hsqrt_rad, mul_zpow]
    rw [show (u⁻¹) ^ (i - 3) * S ^ (i - 3) * (u ^ (-2 : ℤ) * k ^ 2 * Real.sin θ * Real.cos θ) *
          (u⁻¹ * (-k ^ 2 * Real.sin θ * Real.cos θ / S)) =
        -(((u⁻¹) ^ (i - 3) * u ^ (-2 : ℤ) * u⁻¹) * (k ^ 2 * k ^ 2) *
          ((S ^ (i - 3) * S⁻¹) * Real.sin θ ^ 2 * Real.cos θ ^ 2)) by ring,
      hu_pow, hS_pow, show k ^ 2 * k ^ 2 = k ^ 4 by ring]
  rw [hint_eq] at hcomp; linarith

end EllipticSubst

/-! ### 2. Explicit Evaluations for `i = 0, 1, 2, 3` -/

section GeneratingEvaluations

private lemma integral_sin_sq_zero_pi_div_two :
    ∫ θ in (0 : ℝ)..(π / 2), Real.sin θ ^ 2 = π / 4 := by
  have hc : (∫ θ in (0 : ℝ)..(π / 2), Real.cos θ ^ 2) =
      ∫ θ in (0 : ℝ)..(π / 2), Real.sin θ ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (a := (0 : ℝ)) (b := π / 2) (fun θ ↦ Real.sin θ ^ 2) (π / 2)
    rw [sub_zero, sub_self] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun θ _ ↦ by rw [Real.sin_pi_div_two_sub]
  have hsum : (∫ θ in (0 : ℝ)..(π / 2), Real.sin θ ^ 2) +
      (∫ θ in (0 : ℝ)..(π / 2), Real.cos θ ^ 2) = π / 2 := by
    rw [← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun θ ↦ Real.sin θ ^ 2).intervalIntegrable 0 (π / 2))
      ((by fun_prop : Continuous fun θ ↦ Real.cos θ ^ 2).intervalIntegrable 0 (π / 2))]
    simp [Real.sin_sq_add_cos_sq]
  linarith

private lemma rpow_half_eq {D : ℝ} (hD : 0 < D) : D ^ (1 / 2 : ℝ) = D * D ^ (-1 / 2 : ℝ) := by
  rw [show (1 / 2 : ℝ) = 1 + (-1 / 2) by norm_num, Real.rpow_add hD, Real.rpow_one]

private lemma rpow_sub_three_halves {D : ℝ} (hD : 0 < D) :
    D⁻¹ * D ^ (-1 / 2 : ℝ) = D ^ (-3 / 2 : ℝ) ∧
    D ^ (1 / 2 : ℝ) = D ^ 2 * D ^ (-3 / 2 : ℝ) ∧
    D ^ (-1 / 2 : ℝ) = D * D ^ (-3 / 2 : ℝ) :=
  ⟨by rw [← Real.rpow_neg_one, ← Real.rpow_add hD, show (-1 : ℝ) + -1 / 2 = -3 / 2 by norm_num],
   by rw [show (1 / 2 : ℝ) = 2 + (-3 / 2 : ℝ) by norm_num, Real.rpow_add hD, Real.rpow_two],
   by rw [show (-1 / 2 : ℝ) = 1 + (-3 / 2 : ℝ) by norm_num, Real.rpow_add hD, Real.rpow_one]⟩

/-- Closed-form evaluation `I_{2, 1}(h) = -4 π h` for `h > 0`. -/
theorem periodIntegral_two_one_eq {h : ℝ} (hh : 0 < h) :
    periodIntegral 2 1 h = -4 * π * h := by
  set u := uOfH h; set k := Real.sqrt (1 - u ^ 4)
  have hu0 := uOfH_pos hh; have hk2 : k ^ 2 = 1 - u ^ 4 := sq_sqrt_one_sub_uOfH_pow_four hh
  have hk_sq_lt : k ^ 2 < 1 := sqrt_one_sub_uOfH_pow_four_sq_lt_one hh
  have hsub := integral_radicand_subst 2 hh
  rw [show ((2 : ℤ) - 4 : ℝ) / 2 = -1 by norm_num] at hsub
  have hint : k ^ 4 * ∫ θ in (0 : ℝ)..(π / 2),
      (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 : ℝ) * Real.sin θ ^ 2 * Real.cos θ ^ 2 =
      (1 - k ^ 2) * (π / 2) + k ^ 2 * (π / 4) - (1 - k ^ 2) * legendrePic 0 (k ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    have hdecomp : (fun θ ↦ k ^ 4 * ((1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 : ℝ) *
        Real.sin θ ^ 2 * Real.cos θ ^ 2)) = fun θ ↦ (1 - k ^ 2) + k ^ 2 * Real.sin θ ^ 2 -
        (1 - k ^ 2) * ((1 - k ^ 2 * Real.sin θ ^ 2)⁻¹ *
          (1 - 0 ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ)) := by
      ext θ; have hden := (one_sub_sq_mul_sin_sq_pos hk_sq_lt θ).ne'
      rw [Real.rpow_neg_one, zero_pow two_ne_zero, zero_mul, sub_zero, Real.one_rpow, mul_one,
        Real.cos_sq' θ]; field_simp [hden]; ring
    have hi1 := (continuous_const (y := 1 - k ^ 2)).intervalIntegrable (μ := volume) 0 (π / 2)
    have hi2 := (by fun_prop : Continuous fun θ ↦ k ^ 2 * Real.sin θ ^ 2).intervalIntegrable
      (μ := volume) 0 (π / 2)
    have hi3 := (intervalIntegrable_legendrePi_integrand (k := 0) (α2 := k ^ 2)
      (by norm_num) hk_sq_lt 0 (π / 2)).const_mul (1 - k ^ 2)
    rw [hdecomp, intervalIntegral.integral_sub (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_comm (π / 2), intervalIntegral.integral_const_mul,
      integral_sin_sq_zero_pi_div_two, intervalIntegral.integral_const_mul, ← legendrePi_def,
      ← legendrePic_def]
  have hsqrt1k : Real.sqrt (1 - k ^ 2) = u ^ 2 := by
    rw [show 1 - k ^ 2 = (u ^ 2) ^ 2 by rw [hk2]; ring, Real.sqrt_sq (sq_nonneg u)]
  rw [legendrePic_zero_modulus hk_sq_lt, hsqrt1k] at hint
  rw [periodIntegral_one_eq 2 hh, hsub, show (-1 : ℝ) ^ ((2 : ℤ) - 1) = -1 by norm_num,
    mul_assoc (u ^ (-2 : ℤ)), hint, show 1 - k ^ 2 = u ^ 4 by rw [hk2]; ring, hk2, zpow_neg,
    zpow_two]
  conv_rhs => rw [← hOfU_uOfH hh, hOfU_def]
  dsimp only [u]; field_simp [hu0.ne']; ring

/-- Closed-form evaluation `I_{0, 1}(h) = -4 π h` for `h > 0`. -/
theorem periodIntegral_zero_one_eq {h : ℝ} (hh : 0 < h) :
    periodIntegral 0 1 h = -4 * π * h := by
  have hs := periodIntegral_one_symm 2 hh
  rw [show (2 - 2 : ℤ) = 0 by norm_num] at hs; rw [hs, periodIntegral_two_one_eq hh]

/-- Closed-form elliptic evaluation of `I_{1, 1}(h)` in terms of `u(h)` and `k = √(1 - u(h)⁴)`. -/
theorem periodIntegral_one_one_eq {h : ℝ} (hh : 0 < h) :
    periodIntegral 1 1 h =
      ((uOfH h ^ 4 + 1) * TauCeti.Real.legendreK (Real.sqrt (1 - uOfH h ^ 4)) -
        2 * TauCeti.Real.legendreEc (Real.sqrt (1 - uOfH h ^ 4))) / uOfH h := by
  set u := uOfH h; set k := Real.sqrt (1 - u ^ 4)
  have hk2 : k ^ 2 = 1 - u ^ 4 := sq_sqrt_one_sub_uOfH_pow_four hh
  have hk_sq_lt : k ^ 2 < 1 := sqrt_one_sub_uOfH_pow_four_sq_lt_one hh
  have hsub := integral_radicand_subst 1 hh
  rw [show ((1 : ℤ) - 4 : ℝ) / 2 = (-3 / 2 : ℝ) by norm_num] at hsub
  have hint : k ^ 4 * ∫ θ in (0 : ℝ)..(π / 2),
      (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-3 / 2 : ℝ) * Real.sin θ ^ 2 * Real.cos θ ^ 2 =
      (2 - k ^ 2) * legendreK k - 2 * legendreEc k := by
    rw [← intervalIntegral.integral_const_mul]
    have hdecomp : (fun θ ↦ k ^ 4 * ((1 - k ^ 2 * Real.sin θ ^ 2) ^ (-3 / 2 : ℝ) *
        Real.sin θ ^ 2 * Real.cos θ ^ 2)) = fun θ ↦ -(1 - k ^ 2 * Real.sin θ ^ 2) ^ (1 / 2 : ℝ) +
        (2 - k ^ 2) * (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) - (1 - k ^ 2) *
          ((1 - k ^ 2 * Real.sin θ ^ 2)⁻¹ * (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ)) := by
      ext θ
      obtain ⟨h1, h2, h3⟩ := rpow_sub_three_halves (one_sub_sq_mul_sin_sq_pos hk_sq_lt θ)
      rw [h1, h2, h3]
      linear_combination (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-3 / 2 : ℝ) *
        (k ^ 4 * Real.sin θ ^ 2 * Real.cos_sq' θ)
    have hi1 : IntervalIntegrable (fun θ ↦ -(1 - k ^ 2 * Real.sin θ ^ 2) ^ (1 / 2 : ℝ))
        volume 0 (π / 2) := (intervalIntegrable_legendreE_integrand k 0 (π / 2)).neg
    have hi2 := (intervalIntegrable_legendreF_integrand hk_sq_lt 0 (π / 2)).const_mul (2 - k ^ 2)
    have hi3 :=
      (intervalIntegrable_legendrePi_integrand hk_sq_lt hk_sq_lt 0 (π / 2)).const_mul (1 - k ^ 2)
    rw [hdecomp, intervalIntegral.integral_sub (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← legendreE_def,
      ← legendreEc_def, ← legendreF_def, ← legendreK_def, ← legendrePi_def, ← legendrePic_def,
      legendrePic_modulus_sq hk_sq_lt]
    field_simp [sub_ne_zero.mpr hk_sq_lt.ne']; ring
  rw [periodIntegral_one_eq 1 hh, hsub, show (-1 : ℝ) ^ ((1 : ℤ) - 1) = 1 by norm_num, one_mul,
    zpow_neg_one, mul_assoc, hint, show 2 - k ^ 2 = u ^ 4 + 1 by rw [hk2]; ring]; ring

/-- Radical form of `I_{1, 1}(h)` explicitly in terms of `h > 0`. -/
theorem periodIntegral_one_one_eq_h_form {h : ℝ} (hh : 0 < h) :
    periodIntegral 1 1 h =
      (16 * h + 2) / Real.sqrt (8 * h + 1 + 4 * Real.sqrt (4 * h ^ 2 + h)) *
          TauCeti.Real.legendreK (Real.sqrt (1 - uOfH h ^ 4)) -
        2 / Real.sqrt (8 * h + 1 - 4 * Real.sqrt (4 * h ^ 2 + h)) *
          TauCeti.Real.legendreEc (Real.sqrt (1 - uOfH h ^ 4)) := by
  have hu0 := uOfH_pos hh
  rw [periodIntegral_one_one_eq hh, ← inv_uOfH_eq_sqrt hh.le, ← uOfH_def h,
    sixteen_mul_add_two_eq hh]
  field_simp [hu0.ne']

private lemma integral_radicand_pos (i : ℤ) {h : ℝ} (hh : 0 < h) :
    0 < ∫ t in uOfH h..(uOfH h)⁻¹, t ^ (i - 3) * Real.sqrt (radicand h t) := by
  have hu0 := uOfH_pos hh; have hu1 := uOfH_lt_one hh
  have hu_lt : uOfH h < (uOfH h)⁻¹ := hu1.trans ((one_lt_inv₀ hu0).mpr hu1)
  have hc_mem : (uOfH h + (uOfH h)⁻¹) / 2 ∈ Ioo (uOfH h) (uOfH h)⁻¹ := ⟨by linarith, by linarith⟩
  exact intervalIntegral.integral_pos hu_lt (continuousOn_zpow_mul_sqrt_radicand i hh)
    (fun t ht ↦ mul_nonneg (zpow_nonneg (hu0.trans ht.1).le _) (Real.sqrt_nonneg _))
    ⟨(uOfH h + (uOfH h)⁻¹) / 2, ⟨hc_mem.1.le, hc_mem.2.le⟩,
      mul_pos (zpow_pos (hu0.trans hc_mem.1) _) (Real.sqrt_pos.mpr (radicand_pos_on hh hc_mem))⟩

/-- Strict positivity `0 < I_{1, 1}(h)` for all `h > 0`. -/
theorem periodIntegral_one_one_pos {h : ℝ} (hh : 0 < h) : 0 < periodIntegral 1 1 h := by
  rw [periodIntegral_one_eq 1 hh, show (-1 : ℝ) ^ ((1 : ℤ) - 1) = 1 by norm_num, one_mul]
  exact integral_radicand_pos 1 hh

/-- Closed-form elliptic evaluation of `I_{3, 1}(h)` in terms of `u(h)` and `k = √(1 - u(h)⁴)`. -/
theorem periodIntegral_three_one_eq {h : ℝ} (hh : 0 < h) :
    periodIntegral 3 1 h =
      (-2 * uOfH h ^ 4 * TauCeti.Real.legendreK (Real.sqrt (1 - uOfH h ^ 4)) +
        (uOfH h ^ 4 + 1) * TauCeti.Real.legendreEc (Real.sqrt (1 - uOfH h ^ 4))) /
        (3 * uOfH h ^ 3) := by
  set u := uOfH h; set k := Real.sqrt (1 - u ^ 4)
  have hk2 : k ^ 2 = 1 - u ^ 4 := sq_sqrt_one_sub_uOfH_pow_four hh
  have hk_sq_lt : k ^ 2 < 1 := sqrt_one_sub_uOfH_pow_four_sq_lt_one hh
  have hD_pos : ∀ θ, 0 < 1 - k ^ 2 * Real.sin θ ^ 2 := one_sub_sq_mul_sin_sq_pos hk_sq_lt
  let F : ℝ → ℝ := fun θ ↦ Real.sin θ * Real.cos θ * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)
  let F' : ℝ → ℝ := fun θ ↦ (1 - 2 * (1 + k ^ 2) * Real.sin θ ^ 2 +
    3 * k ^ 2 * Real.sin θ ^ 4) * (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ)
  have hF_deriv : ∀ θ, HasDerivAt F (F' θ) θ := fun θ ↦ by
    have hDp := hD_pos θ
    refine (((Real.hasDerivAt_sin θ).fun_mul (Real.hasDerivAt_cos θ)).mul
      ((hasDerivAt_one_sub_sq_mul_sin_sq k θ).sqrt hDp.ne')).congr_deriv ?_
    have h1 : Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) =
        (1 - k ^ 2 * Real.sin θ ^ 2) * (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) :=
      (Real.sqrt_eq_rpow _).trans (rpow_half_eq hDp)
    have h2 : (2 * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹ =
        (1 / 2 : ℝ) * (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
      rw [mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hDp.le]; norm_num
    dsimp only [F']
    rw [div_eq_mul_inv, h2, h1, show Real.cos θ * Real.cos θ = Real.cos θ ^ 2 by ring]
    linear_combination (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) *
      ((1 - 2 * k ^ 2 * Real.sin θ ^ 2) * Real.cos_sq' θ)
  have hF'_cont : Continuous F' :=
    Continuous.mul (by fun_prop) (continuous_legendreF_integrand hk_sq_lt)
  have hF_zero : ∫ θ in (0 : ℝ)..(π / 2), F' θ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hF_deriv θ)
      (hF'_cont.intervalIntegrable 0 (π / 2))]; simp [F]
  have hid : (fun θ ↦ k ^ 2 * F' θ + 3 * (k ^ 4 * ((1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) *
      Real.sin θ ^ 2 * Real.cos θ ^ 2))) = fun θ ↦ (2 - k ^ 2) *
      (1 - k ^ 2 * Real.sin θ ^ 2) ^ (1 / 2 : ℝ) -
      2 * (1 - k ^ 2) * (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
    ext θ; dsimp only [F']; rw [rpow_half_eq (hD_pos θ)]
    linear_combination (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) *
      (3 * k ^ 4 * Real.sin θ ^ 2 * Real.cos_sq' θ)
  have hL := congrArg (fun f ↦ ∫ θ in (0 : ℝ)..(π / 2), f θ) hid; dsimp only at hL
  have hiJ : IntervalIntegrable (fun θ ↦ 3 * (k ^ 4 * ((1 - k ^ 2 * Real.sin θ ^ 2) ^
      (-1 / 2 : ℝ) * Real.sin θ ^ 2 * Real.cos θ ^ 2))) volume 0 (π / 2) :=
    (continuous_const.mul (continuous_const.mul (((continuous_legendreF_integrand hk_sq_lt).mul
      (by fun_prop)).mul (by fun_prop)))).intervalIntegrable 0 (π / 2)
  rw [intervalIntegral.integral_add ((hF'_cont.const_mul (k ^ 2)).intervalIntegrable 0 (π / 2))
      hiJ, intervalIntegral.integral_const_mul, hF_zero, mul_zero, zero_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((intervalIntegrable_legendreE_integrand k 0 (π / 2)).const_mul (2 - k ^ 2))
      ((intervalIntegrable_legendreF_integrand hk_sq_lt 0 (π / 2)).const_mul (2 * (1 - k ^ 2))),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← legendreE_def,
    ← legendreEc_def, ← legendreF_def, ← legendreK_def,
    show 1 - k ^ 2 = u ^ 4 by rw [hk2]; ring,
    show 2 - k ^ 2 = u ^ 4 + 1 by rw [hk2]; ring] at hL
  have hsub := integral_radicand_subst 3 hh
  rw [show ((3 : ℤ) - 4 : ℝ) / 2 = (-1 / 2 : ℝ) by norm_num] at hsub
  rw [periodIntegral_one_eq 3 hh, hsub, show (-1 : ℝ) ^ ((3 : ℤ) - 1) = 1 by norm_num,
    one_mul, mul_assoc, show k ^ 4 * ∫ θ in (0 : ℝ)..(π / 2),
      (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) * Real.sin θ ^ 2 * Real.cos θ ^ 2 =
      (-2 * u ^ 4 * legendreK k + (u ^ 4 + 1) * legendreEc k) / 3 by linarith,
    zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]; ring

/-- Radical form of `I_{3, 1}(h)` explicitly in terms of `h > 0`. -/
theorem periodIntegral_three_one_eq_h_form {h : ℝ} (hh : 0 < h) :
    periodIntegral 3 1 h =
      -(16 * h + 2 - 8 * Real.sqrt (4 * h ^ 2 + h)) /
          (3 * Real.sqrt (8 * h + 1 - 4 * Real.sqrt (4 * h ^ 2 + h))) *
          TauCeti.Real.legendreK (Real.sqrt (1 - uOfH h ^ 4)) +
        (16 * h + 2) / (3 * Real.sqrt (8 * h + 1 - 4 * Real.sqrt (4 * h ^ 2 + h))) *
          TauCeti.Real.legendreEc (Real.sqrt (1 - uOfH h ^ 4)) := by
  have hu0 := uOfH_pos hh
  rw [periodIntegral_three_one_eq hh, ← uOfH_def h, sixteen_mul_add_two_eq hh,
    eight_mul_sqrt_eq hh]
  field_simp [hu0.ne']; ring

/-- Strict positivity `0 < I_{3, 1}(h)` for all `h > 0`. -/
theorem periodIntegral_three_one_pos {h : ℝ} (hh : 0 < h) : 0 < periodIntegral 3 1 h := by
  rw [periodIntegral_one_eq 3 hh, show (-1 : ℝ) ^ ((3 : ℤ) - 1) = 1 by norm_num, one_mul]
  exact integral_radicand_pos 3 hh

end GeneratingEvaluations

/-! ### 3. Landen Transformation and Strict Monotonicity of `I_{1, 1}(h) / h` -/

section LandenMonotonicity

/-- Landen-transformed elliptic modulus `r(u) = (1 - u²) / (1 + u²)` for `u ∈ (0, 1)`. -/
def landenModulus (u : ℝ) : ℝ := (1 - u ^ 2) / (1 + u ^ 2)

lemma landenModulus_def (u : ℝ) :
    landenModulus u = (1 - u ^ 2) / (1 + u ^ 2) := by rw [landenModulus]

lemma landenModulus_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : 0 < landenModulus u := by
  rw [landenModulus_def]; exact div_pos (by nlinarith) (by positivity)

lemma landenModulus_lt_one {u : ℝ} (hu0 : 0 < u) : landenModulus u < 1 := by
  rw [landenModulus_def, div_lt_one (by positivity)]; nlinarith [sq_pos_of_pos hu0]

lemma landenModulus_sq_lt_one {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : landenModulus u ^ 2 < 1 := by
  have := landenModulus_pos hu0 hu1; have := landenModulus_lt_one hu0; nlinarith

lemma sqrt_one_sub_landenModulus_sq {u : ℝ} (hu0 : 0 < u) :
    Real.sqrt (1 - landenModulus u ^ 2) = 2 * u / (1 + u ^ 2) := by
  rw [landenModulus_def, show 1 - ((1 - u ^ 2) / (1 + u ^ 2)) ^ 2 = (2 * u / (1 + u ^ 2)) ^ 2 by
    field_simp [(by positivity : 1 + u ^ 2 ≠ 0)]; ring]
  exact Real.sqrt_sq (by positivity)

/-- Landen-transformed representation of `I_{1, 1}(h(u)) / h(u)` for `u ∈ (0, 1)`. -/
theorem periodIntegral_one_one_div_h_eq_landen {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    periodIntegral 1 1 (hOfU u) / hOfU u =
      16 * Real.sqrt (1 - landenModulus u ^ 2) / landenModulus u ^ 2 *
        (TauCeti.Real.legendreK (landenModulus u) -
          TauCeti.Real.legendreEc (landenModulus u)) := by
  have hh0 : 0 < hOfU u := hOfU_def u ▸ div_pos (pow_pos (by nlinarith) 2) (by positivity)
  set k := Real.sqrt (1 - u ^ 4)
  have hk2 : k ^ 2 = 1 - u ^ 4 :=
    Real.sq_sqrt (sub_nonneg.mpr (pow_lt_one₀ hu0.le hu1 (by norm_num)).le)
  have hk_sq_lt : k ^ 2 < 1 := by rw [hk2]; linarith [pow_pos hu0 4]
  have h1k_sq : Real.sqrt (1 - k ^ 2) = u ^ 2 := by
    rw [show 1 - k ^ 2 = (u ^ 2) ^ 2 by rw [hk2]; ring, Real.sqrt_sq (sq_nonneg u)]
  have hK := legendreK_eq_one_add_mul_legendreK hk_sq_lt
  have hE := legendreEc_eq_one_add_mul_legendreEc hk_sq_lt
  rw [h1k_sq, ← landenModulus_def] at hK hE
  have hI := periodIntegral_one_one_eq hh0; rw [uOfH_hOfU hu0 hu1] at hI
  have hK_comb : (u ^ 4 + 1) * legendreK k - 2 * legendreEc k =
      2 * (1 + u ^ 2) * (legendreK (landenModulus u) - legendreEc (landenModulus u)) := by
    rw [hE, hK, landenModulus_def]; field_simp [(by positivity : 1 + u ^ 2 ≠ 0)]; ring
  rw [hI, hK_comb, hOfU_def, sqrt_one_sub_landenModulus_sq hu0, landenModulus_def]
  field_simp [hu0.ne', (by nlinarith : 1 - u ^ 2 ≠ 0), (by positivity : 1 + u ^ 2 ≠ 0)]

/-- Integral representation of `I_{1, 1}(h(u)) / h(u)` in terms of `r = landenModulus u`. -/
theorem periodIntegral_one_one_div_h_eq_integral {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    periodIntegral 1 1 (hOfU u) / hOfU u =
      16 * ∫ θ in (0 : ℝ)..(π / 2),
        Real.sin θ ^ 2 * Real.sqrt ((1 - landenModulus u ^ 2) /
          (1 - landenModulus u ^ 2 * Real.sin θ ^ 2)) := by
  set r := landenModulus u; have hr_ne : r ≠ 0 := (landenModulus_pos hu0 hu1).ne'
  have hr_sq_lt : r ^ 2 < 1 := landenModulus_sq_lt_one hu0 hu1
  have hE := legendreE_eq_legendreF_sub (k := r) (φ := π / 2)
    (by positivity) le_rfl (by simpa using hr_sq_lt)
  rw [← legendreEc_def, ← legendreK_def] at hE
  set J := ∫ θ in (0 : ℝ)..(π / 2), (1 - r ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) * Real.sin θ ^ 2
  rw [periodIntegral_one_one_div_h_eq_landen hu0 hu1,
    show legendreK r - legendreEc r = r ^ 2 * J by linarith,
    show 16 * Real.sqrt (1 - r ^ 2) / r ^ 2 * (r ^ 2 * J) = 16 * (Real.sqrt (1 - r ^ 2) * J) by
      field_simp [hr_ne], ← intervalIntegral.integral_const_mul]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [legendreF_integrand_eq_inv_sqrt, Real.sqrt_div (sub_nonneg.mpr hr_sq_lt.le), div_eq_mul_inv]
  ring

/-- Strict positivity `(2 - r²) K(r) - 2 E(r) > 0` for `r ∈ (0, 1)`. -/
theorem two_sub_sq_mul_legendreK_sub_two_mul_legendreEc_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < (2 - r ^ 2) * TauCeti.Real.legendreK r - 2 * TauCeti.Real.legendreEc r := by
  have hr_sq_lt : r ^ 2 < 1 := by nlinarith
  have hD_pos : ∀ θ, 0 < 1 - r ^ 2 * Real.sin θ ^ 2 := one_sub_sq_mul_sin_sq_pos hr_sq_lt
  let f : ℝ → ℝ := fun θ ↦
    r ^ 2 * (2 * Real.sin θ ^ 2 - 1) * (1 - r ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ)
  have hf_cont : Continuous f :=
    Continuous.mul (by fun_prop) (continuous_legendreF_integrand hr_sq_lt)
  have hLHS : (2 - r ^ 2) * legendreK r - 2 * legendreEc r = ∫ θ in (0 : ℝ)..(π / 2), f θ := by
    rw [legendreK_def, legendreF_def, legendreEc_def, legendreE_def,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        ((intervalIntegrable_legendreF_integrand hr_sq_lt 0 (π / 2)).const_mul (2 - r ^ 2))
        ((intervalIntegrable_legendreE_integrand r 0 (π / 2)).const_mul 2)]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_; rw [rpow_half_eq (hD_pos θ)]; ring
  have hrefl : (∫ θ in (π / 4)..(π / 2), f θ) = ∫ θ in (0 : ℝ)..(π / 4), f (π / 2 - θ) := by
    have hc := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := π / 4) f (π / 2)
    rw [sub_zero, show π / 2 - π / 4 = π / 4 by ring] at hc; exact hc.symm
  let g : ℝ → ℝ := fun θ ↦ f θ + f (π / 2 - θ)
  have hg_eq : (∫ θ in (0 : ℝ)..(π / 2), f θ) = ∫ θ in (0 : ℝ)..(π / 4), g θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 (π / 4)) (hf_cont.intervalIntegrable (π / 4) (π / 2)), hrefl]
    exact (intervalIntegral.integral_add (hf_cont.intervalIntegrable 0 (π / 4))
      ((hf_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 (π / 4))).symm
  have hg_simpl : ∀ θ, g θ = r ^ 2 * (1 - 2 * Real.sin θ ^ 2) *
      ((1 - r ^ 2 * Real.cos θ ^ 2) ^ (-1 / 2 : ℝ) -
        (1 - r ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ)) := fun θ ↦ by
    dsimp only [g, f]
    rw [Real.sin_pi_div_two_sub, show 2 * Real.cos θ ^ 2 - 1 = 1 - 2 * Real.sin θ ^ 2 by
      have := Real.sin_sq_add_cos_sq θ; linarith]; ring
  have hg_nn : ∀ θ ∈ Ioc (0 : ℝ) (π / 4), 0 ≤ g θ := fun θ hθ ↦ by
    rw [hg_simpl]
    have hsin_sq : Real.sin θ ^ 2 ≤ 1 / 2 := by
      have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, hθ.1]) (by linarith [Real.pi_pos]) hθ.2
      have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [Real.pi_pos, hθ.2])
      have hsq : Real.sin θ ^ 2 ≤ Real.sin (π / 4) ^ 2 := sq_le_sq' (by linarith) hsin_le
      rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)] at hsq; linarith
    have hbase_pos : 0 < 1 - r ^ 2 * Real.cos θ ^ 2 := by
      have := Real.cos_sq_le_one θ; nlinarith [sq_nonneg r]
    have hrpow_le : (1 - r ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) ≤
        (1 - r ^ 2 * Real.cos θ ^ 2) ^ (-1 / 2 : ℝ) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (hD_pos θ).le,
        Real.rpow_neg hbase_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      exact inv_anti₀ (Real.sqrt_pos.mpr hbase_pos) (Real.sqrt_le_sqrt
        (by have := Real.sin_sq_add_cos_sq θ; nlinarith [sq_pos_of_pos hr0]))
    exact mul_nonneg (mul_nonneg (sq_nonneg r) (by linarith)) (sub_nonneg.mpr hrpow_le)
  have hg0 : 0 < g 0 := by
    rw [hg_simpl]; simp only [Real.sin_zero, zero_pow two_ne_zero, mul_zero, sub_zero, mul_one,
      Real.cos_zero, one_pow, Real.one_rpow]
    refine mul_pos (sq_pos_of_pos hr0) (sub_pos.mpr ?_)
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by linarith),
      ← Real.sqrt_eq_rpow, one_lt_inv₀ (Real.sqrt_pos.mpr (by linarith)), Real.sqrt_lt' one_pos]
    nlinarith [sq_pos_of_pos hr0]
  rw [hLHS, hg_eq]
  exact intervalIntegral.integral_pos (by positivity)
    (hf_cont.add (hf_cont.comp (continuous_const.sub continuous_id))).continuousOn hg_nn
    ⟨0, ⟨le_rfl, by positivity⟩, hg0⟩

/-- Derivative of `u ↦ I_{1, 1}(h(u)) / h(u)` on `(0, 1)`. -/
theorem hasDerivAt_periodIntegral_one_one_div_h_comp_hOfU {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun v ↦ periodIntegral 1 1 (hOfU v) / hOfU v)
      (32 * (1 + u ^ 2) ^ 2 / (1 - u ^ 2) ^ 3 *
        ((2 - landenModulus u ^ 2) * TauCeti.Real.legendreK (landenModulus u) -
          2 * TauCeti.Real.legendreEc (landenModulus u))) u := by
  have hev : (fun v ↦ 16 * Real.sqrt (1 - landenModulus v ^ 2) / landenModulus v ^ 2 *
      (legendreK (landenModulus v) - legendreEc (landenModulus v)))
      =ᶠ[𝓝 u] fun v ↦ periodIntegral 1 1 (hOfU v) / hOfU v :=
    Eventually.mono (Ioo_mem_nhds hu0 hu1) fun v hv ↦
      (periodIntegral_one_one_div_h_eq_landen hv.1 hv.2).symm
  set r := landenModulus u; have hr_ne : r ≠ 0 := (landenModulus_pos hu0 hu1).ne'
  have hr_sq_lt : r ^ 2 < 1 := landenModulus_sq_lt_one hu0 hu1
  have hr_deriv : HasDerivAt landenModulus (-4 * u / (1 + u ^ 2) ^ 2) u := by
    rw [show landenModulus = fun v ↦ (1 - v ^ 2) / (1 + v ^ 2) from funext landenModulus_def]
    refine (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_pow 2 u)).div
      ((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_pow 2 u)) (by positivity)).congr_deriv ?_
    field_simp [(by positivity : 1 + u ^ 2 ≠ 0)]; ring
  have hsr_pos : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hsq_r : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by linarith)
  have hfac1 : HasDerivAt (fun s ↦ 16 * Real.sqrt (1 - s ^ 2) / s ^ 2)
      (16 * (r ^ 2 - 2) / (r ^ 3 * Real.sqrt (1 - r ^ 2))) r := by
    have hd : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-(2 * r)) r := by
      simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_pow 2 r)
    refine (((hd.sqrt (by linarith)).const_mul 16).div
      (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr_ne)).congr_deriv ?_
    field_simp [hr_ne, hsr_pos.ne']; rw [hsq_r]; ring
  have hfac2 : HasDerivAt (fun s ↦ legendreK s - legendreEc s)
      (r * legendreEc r / (1 - r ^ 2)) r := by
    refine ((hasDerivAt_legendreK hr_sq_lt).sub (hasDerivAt_legendreEc hr_sq_lt)).congr_deriv ?_
    field_simp [hr_ne, (by linarith : 1 - r ^ 2 ≠ 0)]; ring
  have hG_r : HasDerivAt (fun s ↦ 16 * Real.sqrt (1 - s ^ 2) / s ^ 2 *
      (legendreK s - legendreEc s))
      (-16 * ((2 - r ^ 2) * legendreK r - 2 * legendreEc r) /
        (r ^ 3 * Real.sqrt (1 - r ^ 2))) r := by
    refine (hfac1.mul hfac2).congr_deriv ?_
    field_simp [hr_ne, hsr_pos.ne', (by linarith : 1 - r ^ 2 ≠ 0)]; rw [hsq_r]; ring
  refine ((hG_r.comp u hr_deriv).congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [sqrt_one_sub_landenModulus_sq hu0,
    show r = (1 - u ^ 2) / (1 + u ^ 2) from landenModulus_def u]
  field_simp [hu0.ne', (by nlinarith : 1 - u ^ 2 ≠ 0), (by positivity : 1 + u ^ 2 ≠ 0)]; ring

/-- Strict monotonicity of `u ↦ I_{1, 1}(h(u)) / h(u)` on `(0, 1)`. -/
theorem strictMonoOn_periodIntegral_one_one_div_h_comp_hOfU :
    StrictMonoOn (fun u ↦ periodIntegral 1 1 (hOfU u) / hOfU u) (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) (fun u hu ↦
    (hasDerivAt_periodIntegral_one_one_div_h_comp_hOfU hu.1 hu.2).continuousAt.continuousWithinAt)
    fun u hu ↦ ?_
  rw [interior_Ioo] at hu
  rw [(hasDerivAt_periodIntegral_one_one_div_h_comp_hOfU hu.1 hu.2).deriv]
  exact mul_pos (div_pos (by positivity) (pow_pos (by nlinarith [hu.1, hu.2]) 3))
    (two_sub_sq_mul_legendreK_sub_two_mul_legendreEc_pos
      (landenModulus_pos hu.1 hu.2) (landenModulus_lt_one hu.1))

/-- Derivative of `h ↦ I_{1, 1}(h) / h` on `(0, ∞)`. -/
theorem hasDerivAt_periodIntegral_one_one_div_h {h : ℝ} (hh : 0 < h) :
    HasDerivAt (fun s ↦ periodIntegral 1 1 s / s)
      ((32 * (1 + uOfH h ^ 2) ^ 2 / (1 - uOfH h ^ 2) ^ 3 *
          ((2 - landenModulus (uOfH h) ^ 2) *
              TauCeti.Real.legendreK (landenModulus (uOfH h)) -
            2 * TauCeti.Real.legendreEc (landenModulus (uOfH h)))) *
        (-uOfH h / Real.sqrt (4 * h ^ 2 + h))) h := by
  have hev : (fun s ↦ periodIntegral 1 1 (hOfU (uOfH s)) / hOfU (uOfH s)) =ᶠ[𝓝 h]
      fun s ↦ periodIntegral 1 1 s / s :=
    Eventually.mono (Ioi_mem_nhds hh) fun s hs ↦ by dsimp only; rw [hOfU_uOfH hs]
  exact ((hasDerivAt_periodIntegral_one_one_div_h_comp_hOfU
    (uOfH_pos hh) (uOfH_lt_one hh)).comp h (hasDerivAt_uOfH hh)).congr_of_eventuallyEq hev.symm

/-- Strict negativity of `d/dh (I_{1, 1}(h) / h)` for all `h > 0`. -/
theorem deriv_periodIntegral_one_one_div_h_neg {h : ℝ} (hh : 0 < h) :
    deriv (fun s ↦ periodIntegral 1 1 s / s) h < 0 := by
  rw [(hasDerivAt_periodIntegral_one_one_div_h hh).deriv]
  have hu0 := uOfH_pos hh; have hu1 := uOfH_lt_one hh
  exact mul_neg_of_pos_of_neg (mul_pos (div_pos (by positivity) (pow_pos (by nlinarith) 3))
    (two_sub_sq_mul_legendreK_sub_two_mul_legendreEc_pos
      (landenModulus_pos hu0 hu1) (landenModulus_lt_one hu0)))
    (div_neg_of_neg_of_pos (neg_neg_of_pos hu0) (Real.sqrt_pos.mpr (by positivity)))

/-- Strict antitone monotonicity of `h ↦ I_{1, 1}(h) / h` on `(0, ∞)`. -/
theorem strictAntiOn_periodIntegral_one_one_div_h :
    StrictAntiOn (fun h ↦ periodIntegral 1 1 h / h) (Ioi 0) := by
  intro h₁ hh₁ h₂ hh₂ hlt
  have hm := strictMonoOn_periodIntegral_one_one_div_h_comp_hOfU
    ⟨uOfH_pos hh₂, uOfH_lt_one hh₂⟩ ⟨uOfH_pos hh₁, uOfH_lt_one hh₁⟩
    (strictAntiOn_uOfH hh₁ hh₂ hlt)
  dsimp only at hm; rw [hOfU_uOfH hh₁, hOfU_uOfH hh₂] at hm; exact hm

private lemma abelianIntegral_le_two_decomp {a : ℕ → ℝ} {n : ℕ} (hn : n ≤ 2) :
    ∃ α β : ℝ, ∀ h ∈ Ioi (0 : ℝ), abelianIntegral a n h = α * h + β * periodIntegral 1 1 h := by
  rcases Nat.le_iff_lt_or_eq.mp hn with hn2 | rfl
  · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hn2) with hn1 | rfl
    · obtain rfl := Nat.lt_one_iff.mp hn1
      exact ⟨-2 * π * a 0, 0, fun h hh ↦ by
        simp [abelianIntegral_def, periodIntegral_zero_one_eq hh]; ring⟩
    · exact ⟨-2 * π * a 0, (1 / 2 : ℝ) * a 1, fun h hh ↦ by
        simp [abelianIntegral_def, Finset.sum_range_succ, periodIntegral_zero_one_eq hh]; ring⟩
  · exact ⟨-2 * π * (a 0 + a 2), (1 / 2 : ℝ) * a 1, fun h hh ↦ by
      simp [abelianIntegral_def, Finset.sum_range_succ, periodIntegral_zero_one_eq hh,
        periodIntegral_two_one_eq hh]; ring⟩

/-- For degree `n ≤ 2`, any non-identically-zero Abelian integral `I(h)` has at most one zero on
`(0, ∞)`, and any such zero is simple (`I'(h₀) ≠ 0`). -/
theorem abelianIntegral_le_two_zeros_le_one {a : ℕ → ℝ} {n : ℕ} (hn : n ≤ 2)
    (hne : ∃ h ∈ Ioi (0 : ℝ), abelianIntegral a n h ≠ 0) :
    Set.Subsingleton {h ∈ Ioi (0 : ℝ) | abelianIntegral a n h = 0} ∧
      ∀ h₀ ∈ Ioi (0 : ℝ), abelianIntegral a n h₀ = 0 → deriv (abelianIntegral a n) h₀ ≠ 0 := by
  obtain ⟨α, β, hdec⟩ := abelianIntegral_le_two_decomp (a := a) hn
  by_cases hβ : β = 0
  · obtain ⟨h₁, hh₁, hne₁⟩ := hne
    have hα : α ≠ 0 := fun h0 ↦ hne₁ (by rw [hdec h₁ hh₁, h0, hβ, zero_mul, zero_mul, add_zero])
    have hno : ∀ h ∈ Ioi (0 : ℝ), abelianIntegral a n h ≠ 0 := fun h hh hz ↦ by
      rw [hdec h hh, hβ, zero_mul, add_zero] at hz; exact mul_ne_zero hα hh.ne' hz
    exact ⟨fun h₁ hh₁ _ _ ↦ absurd hh₁.2 (hno h₁ hh₁.1), fun h₀ hh₀ hz ↦ absurd hz (hno h₀ hh₀)⟩
  · have hinj : InjOn (fun h ↦ abelianIntegral a n h / h) (Ioi 0) := fun h₁ hh₁ h₂ hh₂ heq ↦ by
      refine strictAntiOn_periodIntegral_one_one_div_h.injOn hh₁ hh₂ (mul_left_cancel₀ hβ ?_)
      have h1 : abelianIntegral a n h₁ / h₁ = α + β * (periodIntegral 1 1 h₁ / h₁) := by
        rw [hdec h₁ hh₁]; field_simp [hh₁.ne']
      have h2 : abelianIntegral a n h₂ / h₂ = α + β * (periodIntegral 1 1 h₂ / h₂) := by
        rw [hdec h₂ hh₂]; field_simp [hh₂.ne']
      linarith
    refine ⟨fun h₁ hh₁ h₂ hh₂ ↦ hinj hh₁.1 hh₂.1 (by simp [hh₁.2, hh₂.2]), fun h₀ hh₀ hz₀ ↦ ?_⟩
    have hev : abelianIntegral a n =ᶠ[𝓝 h₀]
        fun h ↦ α * h + β * (h * (periodIntegral 1 1 h / h)) :=
      Eventually.mono (Ioi_mem_nhds hh₀) fun h hh ↦ by rw [hdec h hh]; field_simp [hh.ne']
    obtain ⟨d, hd_div, hd_neg⟩ :
        ∃ d, HasDerivAt (fun s ↦ periodIntegral 1 1 s / s) d h₀ ∧ d < 0 :=
      ⟨_, hasDerivAt_periodIntegral_one_one_div_h hh₀,
        (hasDerivAt_periodIntegral_one_one_div_h hh₀).deriv ▸
          deriv_periodIntegral_one_one_div_h_neg hh₀⟩
    have hd_all : HasDerivAt (abelianIntegral a n)
        (α + β * (1 * (periodIntegral 1 1 h₀ / h₀) + h₀ * d)) h₀ :=
      ((((hasDerivAt_id' h₀).const_mul α).fun_add
        (((hasDerivAt_id' h₀).mul hd_div).const_mul β)).congr_of_eventuallyEq hev).congr_deriv
        (by ring)
    have hrel : α + β * (periodIntegral 1 1 h₀ / h₀) = 0 := by
      have hz' := hdec h₀ hh₀; rw [hz₀] at hz'; field_simp [hh₀.ne']; linarith
    rw [hd_all.deriv, show α + β * (1 * (periodIntegral 1 1 h₀ / h₀) + h₀ * d) = β * h₀ * d by
      linear_combination hrel]
    exact mul_ne_zero (mul_ne_zero hβ hh₀.ne') hd_neg.ne

private lemma intervalIntegrable_landenIntegrand {r : ℝ} (hr : r ^ 2 < 1) (a b : ℝ) :
    IntervalIntegrable (fun θ ↦
      Real.sin θ ^ 2 * Real.sqrt ((1 - r ^ 2) / (1 - r ^ 2 * Real.sin θ ^ 2))) volume a b :=
  ((Real.continuous_sin.pow 2).mul (Continuous.sqrt (Continuous.div continuous_const (by fun_prop)
    fun θ ↦ (one_sub_sq_mul_sin_sq_pos hr θ).ne'))).intervalIntegrable a b

private lemma landenIntegrand_le_sin_sq {r : ℝ} (hr : r ^ 2 < 1) (θ : ℝ) :
    Real.sin θ ^ 2 * Real.sqrt ((1 - r ^ 2) / (1 - r ^ 2 * Real.sin θ ^ 2)) ≤ Real.sin θ ^ 2 :=
  mul_le_of_le_one_right (sq_nonneg _) (Real.sqrt_le_iff.mpr ⟨by norm_num, by
    simpa [div_le_one (one_sub_sq_mul_sin_sq_pos hr θ)] using
      show 1 - r ^ 2 ≤ 1 - r ^ 2 * Real.sin θ ^ 2 by nlinarith [Real.sin_sq_le_one θ]⟩)

/-- Endpoint limit `I_{1, 1}(h) / h → 4 π` as `h → 0⁺`. -/
theorem tendsto_periodIntegral_one_one_div_h_zero :
    Tendsto (fun h ↦ periodIntegral 1 1 h / h) (𝓝[>] 0) (𝓝 (4 * π)) := by
  have hbounds : ∀ h ∈ Ioi (0 : ℝ), 4 * π / Real.sqrt (4 * h + 1) ≤
      periodIntegral 1 1 h / h ∧ periodIntegral 1 1 h / h ≤ 4 * π := fun h hh ↦ by
    have hu0 := uOfH_pos hh; have hu1 := uOfH_lt_one hh
    set r := landenModulus (uOfH h); have hr_sq_lt : r ^ 2 < 1 := landenModulus_sq_lt_one hu0 hu1
    have hint := periodIntegral_one_one_div_h_eq_integral hu0 hu1; rw [hOfU_uOfH hh] at hint
    have hsr_eq : Real.sqrt (1 - r ^ 2) = 1 / Real.sqrt (4 * h + 1) := by
      rw [sqrt_one_sub_landenModulus_sq hu0,
        show Real.sqrt (4 * h + 1) = ((uOfH h)⁻¹ + uOfH h) / 2 by
          linarith [inv_uOfH_eq_add hh.le, uOfH_eq_sub hh.le]]
      field_simp [hu0.ne']
    have hlo := intervalIntegral.integral_mono_on (a := 0) (b := π / 2) (by positivity)
      ((by fun_prop : Continuous fun θ ↦ Real.sqrt (1 - r ^ 2) *
        Real.sin θ ^ 2).intervalIntegrable 0 (π / 2))
      (intervalIntegrable_landenIntegrand hr_sq_lt 0 (π / 2)) fun θ _ ↦ by
        rw [mul_comm (Real.sqrt (1 - r ^ 2))]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_div_self (by linarith)
          (one_sub_sq_mul_sin_sq_pos hr_sq_lt θ)
          (by nlinarith [sq_nonneg r, sq_nonneg (Real.sin θ)]))) (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul, integral_sin_sq_zero_pi_div_two, hsr_eq] at hlo
    have hhi := intervalIntegral.integral_mono_on (a := 0) (b := π / 2) (by positivity)
      (intervalIntegrable_landenIntegrand hr_sq_lt 0 (π / 2))
      ((by fun_prop : Continuous fun θ ↦ Real.sin θ ^ 2).intervalIntegrable 0 (π / 2))
      fun θ _ ↦ landenIntegrand_le_sin_sq hr_sq_lt θ
    rw [hint]
    exact ⟨(show 4 * π / Real.sqrt (4 * h + 1) = 16 * (1 / Real.sqrt (4 * h + 1) * (π / 4))
        by ring).trans_le (mul_le_mul_of_nonneg_left hlo (by norm_num)),
      by linarith [integral_sin_sq_zero_pi_div_two]⟩
  have ht_lo : Tendsto (fun h : ℝ ↦ 4 * π / Real.sqrt (4 * h + 1)) (𝓝[>] 0) (𝓝 (4 * π)) := by
    have hc : ContinuousAt (fun h : ℝ ↦ 4 * π / Real.sqrt (4 * h + 1)) 0 :=
      continuousAt_const.div
        ((by fun_prop : Continuous fun h : ℝ ↦ 4 * h + 1).continuousAt.sqrt) (by norm_num)
    simpa using hc.continuousWithinAt.tendsto
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioi 0 := self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo tendsto_const_nhds
    (hev.mono fun h hh ↦ (hbounds h hh).1) (hev.mono fun h hh ↦ (hbounds h hh).2)

/-- Endpoint limit `I_{1, 1}(h) / h → 0` as `h → +∞`. -/
theorem tendsto_periodIntegral_one_one_div_h_atTop :
    Tendsto (fun h ↦ periodIntegral 1 1 h / h) atTop (𝓝 0) := by
  have hbound : ∀ h ∈ Ioi (0 : ℝ), 0 ≤ periodIntegral 1 1 h / h ∧
      periodIntegral 1 1 h / h ≤
        16 * (π ^ 2 / 2 + 1) * Real.sqrt (Real.sqrt (1 / (2 * h))) := fun h hh ↦ by
    have hu0 := uOfH_pos hh; have hu1 := uOfH_lt_one hh; set r := landenModulus (uOfH h)
    have hr0 := landenModulus_pos hu0 hu1; have hr1 := landenModulus_lt_one hu0
    have hr_sq_lt : r ^ 2 < 1 := landenModulus_sq_lt_one hu0 hu1
    refine ⟨div_nonneg (periodIntegral_one_one_pos hh).le hh.le, ?_⟩
    set δ := Real.sqrt (Real.sqrt (1 - r))
    have hδ0 : 0 < δ := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hr1))
    have hδ_pi : δ < π / 2 := ((Real.sqrt_lt' one_pos).mpr (by
      rw [one_pow, Real.sqrt_lt' one_pos, one_pow]; linarith)).trans_le
        (by linarith [Real.two_le_pi])
    have h1r_eq : 1 - r = δ ^ 4 := by
      rw [show δ ^ 4 = (δ ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (sub_nonneg.mpr hr1.le)]
    let φ : ℝ → ℝ :=
      fun θ ↦ Real.sin θ ^ 2 * Real.sqrt ((1 - r ^ 2) / (1 - r ^ 2 * Real.sin θ ^ 2))
    have hint := periodIntegral_one_one_div_h_eq_integral hu0 hu1; rw [hOfU_uOfH hh] at hint
    have hJ1 : (∫ θ in (0 : ℝ)..(π / 2 - δ), φ θ) ≤ (π ^ 2 / 2) * δ := by
      have hm := intervalIntegral.integral_mono_on (a := 0) (b := π / 2 - δ) (by linarith)
        (intervalIntegrable_landenIntegrand hr_sq_lt 0 (π / 2 - δ))
        ((continuous_const (y := π * δ)).intervalIntegrable _ _) fun θ hθ ↦ by
          have hm' := Real.mul_le_sin (x := π / 2 - θ)
            (by linarith [hθ.2, hδ0]) (by linarith [hθ.1])
          rw [Real.sin_pi_div_two_sub] at hm'
          have hcos_lb : 2 / π * δ ≤ Real.cos θ :=
            (mul_le_mul_of_nonneg_left (by linarith [hθ.2]) (by positivity)).trans hm'
          have hden_lb : (2 / π * δ) ^ 2 ≤ 1 - r ^ 2 * Real.sin θ ^ 2 := by
            have h1 := (sq_le_sq₀ (by positivity)
              (le_trans (by positivity) hcos_lb)).mpr hcos_lb
            rw [Real.cos_sq' θ] at h1; nlinarith [sq_nonneg (Real.sin θ)]
          have hdiv_ub : (1 - r ^ 2) / (1 - r ^ 2 * Real.sin θ ^ 2) ≤ (π * δ) ^ 2 := by
            rw [div_le_iff₀ (one_sub_sq_mul_sin_sq_pos hr_sq_lt θ)]
            have h1 : 1 - r ^ 2 ≤ (π * δ) ^ 2 * (2 / π * δ) ^ 2 := by
              rw [show (π * δ) ^ 2 * (2 / π * δ) ^ 2 = 4 * δ ^ 4 by
                field_simp [Real.pi_pos.ne']; ring, ← h1r_eq]; nlinarith
            exact h1.trans (mul_le_mul_of_nonneg_left hden_lb (sq_nonneg _))
          exact (mul_le_mul_of_nonneg_right (Real.sin_sq_le_one θ) (Real.sqrt_nonneg _)).trans
            (by rw [one_mul]; exact Real.sqrt_le_iff.mpr ⟨by positivity, hdiv_ub⟩)
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
      exact hm.trans (by
        have := mul_pos Real.pi_pos (sq_pos_of_pos hδ0)
        linarith [show (π / 2 - δ) * (π * δ) = π ^ 2 / 2 * δ - π * δ ^ 2 by ring])
    have hJ2 : (∫ θ in (π / 2 - δ)..(π / 2), φ θ) ≤ δ := by
      simpa [intervalIntegral.integral_const, smul_eq_mul] using
        intervalIntegral.integral_mono_on (a := π / 2 - δ) (b := π / 2) (by linarith)
          (intervalIntegrable_landenIntegrand hr_sq_lt _ _)
          ((continuous_const (y := (1 : ℝ))).intervalIntegrable _ _) fun θ _ ↦
            (landenIntegrand_le_sin_sq hr_sq_lt θ).trans (Real.sin_sq_le_one θ)
    have hr_bound : 1 - r ≤ 1 / (2 * h) := by
      have hu_inv : uOfH h ≤ 1 / (2 * Real.sqrt h) := by
        have hp : 2 * Real.sqrt h ≤ (uOfH h)⁻¹ := by
          rw [inv_uOfH_eq_add hh.le]; linarith [Real.sqrt_nonneg (4 * h + 1)]
        simpa [one_div] using inv_anti₀ (mul_pos two_pos (Real.sqrt_pos.mpr hh)) hp
      have hu_sq : uOfH h ^ 2 ≤ 1 / (4 * h) := by
        have hsq := (sq_le_sq₀ hu0.le (by positivity)).mpr hu_inv
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hh.le] at hsq; linarith
      rw [show 1 - r = 2 * uOfH h ^ 2 / (1 + uOfH h ^ 2) by
        dsimp only [r]; rw [landenModulus_def]
        field_simp [(by positivity : 1 + uOfH h ^ 2 ≠ 0)]; ring]
      exact (div_le_self (by positivity) (by linarith [sq_nonneg (uOfH h)])).trans
        (by linarith [show 2 * (1 / (4 * h)) = 1 / (2 * h) by ring])
    have hsum : (∫ θ in (0 : ℝ)..(π / 2), φ θ) ≤
        (π ^ 2 / 2 + 1) * Real.sqrt (Real.sqrt (1 / (2 * h))) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_landenIntegrand hr_sq_lt 0 (π / 2 - δ))
        (intervalIntegrable_landenIntegrand hr_sq_lt (π / 2 - δ) (π / 2))]
      exact (add_le_add hJ1 hJ2).trans ((by ring : (π ^ 2 / 2) * δ + δ =
        (π ^ 2 / 2 + 1) * δ).trans_le (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hr_bound)) (by positivity)))
    rw [hint]; exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq (by ring)
  have ht_hi : Tendsto (fun h : ℝ ↦
      16 * (π ^ 2 / 2 + 1) * Real.sqrt (Real.sqrt (1 / (2 * h)))) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp
      (Real.continuous_sqrt.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_id.const_mul_atTop two_pos)))).const_mul (16 * (π ^ 2 / 2 + 1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_hi
    ((eventually_gt_atTop (0 : ℝ)).mono fun h hh ↦ (hbound h hh).1)
    ((eventually_gt_atTop (0 : ℝ)).mono fun h hh ↦ (hbound h hh).2)

end LandenMonotonicity

end Papers.arxiv_2503_09004
