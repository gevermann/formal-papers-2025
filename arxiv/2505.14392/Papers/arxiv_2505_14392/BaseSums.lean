module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "An iterative approach
   toward hypergeometric accelerations", arXiv:2505.14392, https://arxiv.org/abs/2505.14392.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.DigammaMultiplication
public import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import PaperLib.Analysis.SpecialFunctions.CotangentIntegral
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Base Hypergeometric Series, Gamma Triplication, and Exact Fractional Gamma Evaluations

This module builds a reusable toolkit in Lean with standard axioms for evaluating all base
hypergeometric, Gamma, digamma, logarithmic, and Basel series arising across the iterative
Wilf–Zeilberger acceleration formulas of John M. Campbell,
*An iterative approach toward hypergeometric accelerations* (`arXiv:2505.14392v1`).

## Main declarations

* **Gamma triplication and shifts**: `Gamma_triplication`, `Gamma_sub_one`,
  `Gamma_add_one_div`, `Gamma_add_nat_eq`, `Gamma_sub_nat_eq`.
* **Exact trigonometric, radical, and fractional Gamma identities**: exact `sin`, `cos`, `tan`, and
  `cot` values at multiples of `π / 12` and `π / 8`, together with closed forms and product
  identities for `Real.Gamma` across all fifteen nonzero fractional parts modulo `1` with
  denominators `2, 3, 4, 6, 8, 12`.
* **Gauss `${}_2F_1(1)$` kernel evaluators**: `hasSum_gammaKernel_one_right`,
  `tsum_gammaKernel_one_right`, `hasSum_gammaKernel_one_left`, `tsum_gammaKernel_one_left`,
  `hasSum_gammaKernel_zero_left`, `tsum_gammaKernel_zero_left`, `hasSum_gammaKernel_zero_right`,
  `tsum_gammaKernel_zero_right`.
* **Digamma cotangent, rational telescoping, alternating harmonic, and Basel evaluators**:
  `hasSum_digamma_cot`, `hasSum_reciprocal_pair_eq_cot`, `hasSum_reciprocal_pair_one_fourth`,
  `hasSum_reciprocal_pair_one_sixth`, `hasSum_reciprocal_quad_one_sixth`,
  `hasSum_reciprocal_quad_one_fourth`, `hasSum_reciprocal_quad_one_half`,
  `hasSum_alternatingHarmonic_paired`, `hasSum_zeta_two_shifted`,
  `hasSum_zeta_two_half_shifted`, `hasSum_zeta_two_alternating`.
* **Watson `${}_3F_2(1, 1, r; 2, r/2 + 1; 1)$` evaluator and specializations**:
  `hasSum_watson_one_one_r`, `hasSum_watson_gammaKernel`, `hasSum_watson_one_third`,
  `hasSum_watson_one_half`, `hasSum_watson_two_thirds`, `hasSum_watson_three_halves`.
* **Gosper-telescoping `${}_3F_2(1)$` evaluators**: `whippleTerm`, `whippleTerm_def`,
  `hasSum_whippleTerm`, `ex85BaseTerm`, `ex85BaseTerm_def`, `hasSum_ex85BaseTerm`.

## Source correspondence

* Base series `\mathfrak{f}(n, a) = \sum_{k=0}^{\infty} F(n, k, a)` across the 100 examples of
  Sections 4–5 of `IterativeV227.tex`: Gauss `${}_2F_1(1)$` evaluations (79 examples), digamma
  cotangent, `\log 2`, and `\zeta(2)`/rational evaluations (15 examples), Watson `${}_3F_2(1)`
  evaluations (4 examples), and Gosper-telescoping `${}_3F_2(1)` evaluations (2 examples).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped Asymptotics ENNReal Nat Real

namespace Papers.arxiv_2505_14392

/-! ### 1. Gamma Triplication (`m = 3`) and Integer Shift Helpers -/

private lemma ne_neg_nat_of_pos {x : ℝ} (hx : 0 < x) : ∀ m : ℕ, x ≠ -(m : ℝ) := by
  intro m hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

private lemma neg_nat_shift {x : ℝ} (hx : ∀ k : ℕ, x ≠ -(k : ℝ)) (n : ℕ) :
    ∀ k : ℕ, x + n ≠ -(k : ℝ) := by
  intro k hk
  exact hx (k + n) (by push_cast; linear_combination hk)

/-- **Gauss's Gamma triplication formula (`m = 3`)** on `(0, ∞)`:
`Γ(x) * Γ(x + 1/3) * Γ(x + 2/3) = 2 * π * 3^(1/2 - 3*x) * Γ(3*x)`. -/
theorem Gamma_triplication {x : ℝ} (hx : 0 < x) :
    Real.Gamma x * Real.Gamma (x + 1 / 3) * Real.Gamma (x + 2 / 3) =
      2 * Real.pi * (3 : ℝ) ^ (1 / 2 - 3 * x) * Real.Gamma (3 * x) := by
  let g : ℝ → ℝ := fun t ↦
    Real.log (Real.Gamma t) + Real.log (Real.Gamma (t + 1 / 3)) +
      Real.log (Real.Gamma (t + 2 / 3)) - Real.log (Real.Gamma (3 * t)) +
      (3 * t - 1 / 2) * Real.log 3
  have hg_hasDeriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g 0 t := by
    intro t ht
    have ht0 : 0 < t := ht
    have h0 := Real.hasDerivAt_log_Gamma (ne_neg_nat_of_pos ht0)
    have h1 := (Real.hasDerivAt_log_Gamma (ne_neg_nat_of_pos (by linarith : 0 < t + 1 / 3))).comp t
      ((hasDerivAt_id t).add_const (1 / 3 : ℝ))
    have h2 := (Real.hasDerivAt_log_Gamma (ne_neg_nat_of_pos (by linarith : 0 < t + 2 / 3))).comp t
      ((hasDerivAt_id t).add_const (2 / 3 : ℝ))
    have h3 := (Real.hasDerivAt_log_Gamma (ne_neg_nat_of_pos (by linarith : 0 < 3 * t))).comp t
      ((hasDerivAt_id t).const_mul (3 : ℝ))
    have h4 : HasDerivAt (fun u : ℝ ↦ (3 * u - 1 / 2) * Real.log 3) (3 * Real.log 3) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ 3 * u - 1 / 2) 3 t := by
        simpa using ((hasDerivAt_id t).const_mul (3 : ℝ)).sub_const (1 / 2 : ℝ)
      simpa using hlin.mul_const (Real.log 3)
    have hcomb := (((h0.add h1).add h2).sub h3).add h4
    have hgauss := Real.sum_range_digamma_add_div_of_pos (by norm_num : 0 < 3) ht0
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hgauss
    norm_num at hgauss
    have hzero : Real.digamma t + Real.digamma (t + 1 / 3) * 1 +
        Real.digamma (t + 2 / 3) * 1 - Real.digamma (3 * t) * (3 * 1) + 3 * Real.log 3 = 0 := by
      linarith
    rw [hzero] at hcomb
    exact hcomb
  have hg_diff : DifferentiableOn ℝ g (Set.Ioi (0 : ℝ)) :=
    fun t ht ↦ (hg_hasDeriv t ht).differentiableAt.differentiableWithinAt
  have hg_deriv_zero : Set.EqOn (deriv g) 0 (Set.Ioi (0 : ℝ)) :=
    fun t ht ↦ (hg_hasDeriv t ht).deriv
  have hg_const : g x = g (1 / 6) :=
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected hg_diff
      hg_deriv_zero (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr (by norm_num))
  have hexp := congrArg Real.exp hg_const
  have hg_exp : ∀ {t : ℝ}, 0 < t →
      Real.exp (g t) =
        Real.Gamma t * Real.Gamma (t + 1 / 3) * Real.Gamma (t + 2 / 3) /
          Real.Gamma (3 * t) * (3 : ℝ) ^ (3 * t - 1 / 2) := by
    intro t ht
    have hG0 := Real.Gamma_pos_of_pos ht
    have hG1 := Real.Gamma_pos_of_pos (by linarith : 0 < t + 1 / 3)
    have hG2 := Real.Gamma_pos_of_pos (by linarith : 0 < t + 2 / 3)
    have hG3 := Real.Gamma_pos_of_pos (by linarith : 0 < 3 * t)
    dsimp only [g]
    rw [Real.exp_add, Real.exp_sub, Real.exp_add, Real.exp_add,
      Real.exp_log hG0, Real.exp_log hG1, Real.exp_log hG2, Real.exp_log hG3,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm (3 * t - 1 / 2) (Real.log 3)]
  rw [hg_exp hx, hg_exp (by norm_num : (0 : ℝ) < 1 / 6)] at hexp
  have h16 : (1 / 6 : ℝ) + 1 / 3 = 1 / 2 := by norm_num
  have h56 : (1 / 6 : ℝ) + 2 / 3 = 1 - 1 / 6 := by norm_num
  have h36 : 3 * (1 / 6 : ℝ) = 1 / 2 := by norm_num
  have h30 : (3 : ℝ) * (1 / 6) - 1 / 2 = 0 := by norm_num
  have href : Real.Gamma (1 / 6) * Real.Gamma (1 - 1 / 6) = 2 * Real.pi := by
    rw [Real.Gamma_mul_Gamma_one_sub, show Real.pi * (1 / 6 : ℝ) = Real.pi / 6 by ring,
      Real.sin_pi_div_six]
    ring
  have hGhalf : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [h30, Real.rpow_zero, mul_one, h16, h36, h56] at hexp
  have hrhs : Real.Gamma (1 / 6) * Real.Gamma (1 / 2) * Real.Gamma (1 - 1 / 6) /
      Real.Gamma (1 / 2) = 2 * Real.pi := by
    rw [mul_right_comm, mul_div_cancel_right₀ _ hGhalf, href]
  rw [hrhs] at hexp
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (3 * x - 1 / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hG3x : Real.Gamma (3 * x) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith : 0 < 3 * x)).ne'
  have hrpow : (3 : ℝ) ^ (1 / 2 - 3 * x) = ((3 : ℝ) ^ (3 * x - 1 / 2))⁻¹ := by
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1; ring
  rw [hrpow]
  field_simp [h3pos.ne', hG3x] at hexp ⊢
  linarith

/-- Backward Gamma recurrence: `Γ(x - 1) = Γ(x) / (x - 1)` when `x - 1 ≠ 0`. -/
theorem Gamma_sub_one {x : ℝ} (hx : x - 1 ≠ 0) :
    Real.Gamma (x - 1) = Real.Gamma x / (x - 1) := by
  have h := Real.Gamma_add_one hx (s := x - 1)
  rw [sub_add_cancel] at h
  exact (eq_div_iff hx).mpr (by linarith)

/-- Shifting `Γ(x + 1)` by `+1` unconditionally when `x ≠ 0`. -/
theorem Gamma_add_one_div {x : ℝ} (hx : x ≠ 0) :
    Real.Gamma (x + 1) / x = Real.Gamma x := by
  rw [Real.Gamma_add_one hx, mul_div_cancel_left₀ _ hx]

/-- Shifting `Γ(x + n)` for `n : ℕ` using `Real.Gamma_add_nat_div_Gamma_eq`. -/
theorem Gamma_add_nat_eq {x : ℝ} (hx : ∀ k : ℕ, x ≠ -(k : ℝ)) (n : ℕ) :
    Real.Gamma (x + n) = (ascPochhammer ℝ n).eval x * Real.Gamma x := by
  rw [← Real.Gamma_add_nat_div_Gamma_eq x hx, div_mul_cancel₀ _ (Real.Gamma_ne_zero hx)]

/-- Shifting `Γ(x - n)` for `n : ℕ` when `x - k ≠ 0` for all `1 ≤ k ≤ n`. -/
theorem Gamma_sub_nat_eq {x : ℝ} {n : ℕ} (hx : ∀ k : ℕ, 1 ≤ k → k ≤ n → x - k ≠ 0) :
    Real.Gamma (x - n) = Real.Gamma x / ∏ k ∈ Finset.range n, (x - (k + 1 : ℕ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∀ k : ℕ, 1 ≤ k → k ≤ n → x - k ≠ 0 := fun k hk1 hkn ↦ hx k hk1 (Nat.le_succ_of_le hkn)
    have hxn : x - (n + 1 : ℕ) ≠ 0 := hx (n + 1) (by omega) le_rfl
    have harg : x - ((n + 1 : ℕ) : ℝ) = (x - (n : ℝ)) - 1 := by push_cast; ring
    rw [harg, Gamma_sub_one (by rw [← harg]; exact hxn), ih h1, Finset.prod_range_succ, ← harg]
    rw [div_div, mul_comm]

/-! ### 2. Exact Trigonometric, Radical, and Fractional Gamma Table -/

/-- Exact value `sin (5 * π / 12) = (√6 + √2) / 4`. -/
theorem sin_five_pi_div_twelve :
    Real.sin (5 * Real.pi / 12) = (Real.sqrt 6 + Real.sqrt 2) / 4 := by
  rw [show (5 * Real.pi / 12 : ℝ) = Real.pi / 4 + Real.pi / 6 by ring,
    Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_six,
    Real.cos_pi_div_four, Real.sin_pi_div_six]
  have h23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  linarith [h23]

/-- Exact value `cos (5 * π / 12) = (√6 - √2) / 4`. -/
theorem cos_five_pi_div_twelve :
    Real.cos (5 * Real.pi / 12) = (Real.sqrt 6 - Real.sqrt 2) / 4 := by
  rw [show (5 * Real.pi / 12 : ℝ) = Real.pi / 4 + Real.pi / 6 by ring,
    Real.cos_add, Real.cos_pi_div_four, Real.cos_pi_div_six,
    Real.sin_pi_div_four, Real.sin_pi_div_six]
  have h23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  linarith [h23]

/-- Exact value `sin (π / 12) = (√6 - √2) / 4`. -/
theorem sin_pi_div_twelve :
    Real.sin (Real.pi / 12) = (Real.sqrt 6 - Real.sqrt 2) / 4 := by
  rw [show (Real.pi / 12 : ℝ) = Real.pi / 2 - 5 * Real.pi / 12 by ring,
    Real.sin_pi_div_two_sub, cos_five_pi_div_twelve]

/-- Exact value `cos (π / 12) = (√6 + √2) / 4`. -/
theorem cos_pi_div_twelve :
    Real.cos (Real.pi / 12) = (Real.sqrt 6 + Real.sqrt 2) / 4 := by
  rw [show (Real.pi / 12 : ℝ) = Real.pi / 2 - 5 * Real.pi / 12 by ring,
    Real.cos_pi_div_two_sub, sin_five_pi_div_twelve]

/-- Exact value `sin (3 * π / 8) = √(2 + √2) / 2`. -/
theorem sin_three_pi_div_eight :
    Real.sin (3 * Real.pi / 8) = Real.sqrt (2 + Real.sqrt 2) / 2 := by
  rw [show (3 * Real.pi / 8 : ℝ) = Real.pi / 2 - Real.pi / 8 by ring,
    Real.sin_pi_div_two_sub, Real.cos_pi_div_eight]

/-- Exact value `cos (3 * π / 8) = √(2 - √2) / 2`. -/
theorem cos_three_pi_div_eight :
    Real.cos (3 * Real.pi / 8) = Real.sqrt (2 - Real.sqrt 2) / 2 := by
  rw [show (3 * Real.pi / 8 : ℝ) = Real.pi / 2 - Real.pi / 8 by ring,
    Real.cos_pi_div_two_sub, Real.sin_pi_div_eight]

/-- Exact value `tan (π / 12) = 2 - √3`. -/
theorem tan_pi_div_twelve : Real.tan (Real.pi / 12) = 2 - Real.sqrt 3 := by
  rw [Real.tan_eq_sin_div_cos, sin_pi_div_twelve, cos_pi_div_twelve]
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hpos : 0 < Real.sqrt 6 + Real.sqrt 2 := by positivity
  field_simp [hpos.ne']
  nlinarith [h6, h2, h3, h23]

/-- Exact value `tan (5 * π / 12) = 2 + √3`. -/
theorem tan_five_pi_div_twelve : Real.tan (5 * Real.pi / 12) = 2 + Real.sqrt 3 := by
  rw [show (5 * Real.pi / 12 : ℝ) = Real.pi / 2 - Real.pi / 12 by ring,
    Real.tan_pi_div_two_sub, tan_pi_div_twelve]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 2 - Real.sqrt 3 := by
    have : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  field_simp [hpos.ne']
  linarith

/-- Exact value `tan (π / 8) = √2 - 1`. -/
theorem tan_pi_div_eight : Real.tan (Real.pi / 8) = Real.sqrt 2 - 1 := by
  rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_eight, Real.cos_pi_div_eight]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have ha : 0 < Real.sqrt (2 - Real.sqrt 2) := Real.sqrt_pos.mpr (by linarith)
  have hb : 0 < Real.sqrt (2 + Real.sqrt 2) := Real.sqrt_pos.mpr (by positivity)
  have ha2 : Real.sqrt (2 - Real.sqrt 2) ^ 2 = 2 - Real.sqrt 2 := Real.sq_sqrt (by linarith)
  have hb2 : Real.sqrt (2 + Real.sqrt 2) ^ 2 = 2 + Real.sqrt 2 := Real.sq_sqrt (by positivity)
  have hab : Real.sqrt (2 - Real.sqrt 2) * Real.sqrt (2 + Real.sqrt 2) = Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by linarith : 0 ≤ 2 - Real.sqrt 2)]
    congr 1; linarith
  field_simp [hb.ne']
  nlinarith [ha2, hb2, h2, hab]

/-- Exact value `tan (3 * π / 8) = √2 + 1`. -/
theorem tan_three_pi_div_eight : Real.tan (3 * Real.pi / 8) = Real.sqrt 2 + 1 := by
  rw [show (3 * Real.pi / 8 : ℝ) = Real.pi / 2 - Real.pi / 8 by ring,
    Real.tan_pi_div_two_sub, tan_pi_div_eight]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 - 1 := by
    have : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  field_simp [hpos.ne']
  linarith

/-- Reflection identity `Γ(1/3) * Γ(2/3) = 2 * π / √3`. -/
theorem Gamma_one_third_mul_Gamma_two_thirds :
    Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * Real.pi / Real.sqrt 3 := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
    show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at h
  rw [h]
  ring

/-- Canonical reduction of `Γ(2/3)` in terms of `Γ(1/3)`. -/
theorem Gamma_two_thirds :
    Real.Gamma (2 / 3) = 2 * Real.pi / (Real.sqrt 3 * Real.Gamma (1 / 3)) := by
  have h := Gamma_one_third_mul_Gamma_two_thirds
  have hG : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  rw [eq_div_iff (mul_ne_zero h3 hG)]
  have h1 : Real.Gamma (2 / 3) * (Real.sqrt 3 * Real.Gamma (1 / 3)) =
      (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) * Real.sqrt 3 := by ring
  rw [h1, h]
  field_simp [h3]

/-- Reflection identity `Γ(1/4) * Γ(3/4) = √2 * π`. -/
theorem Gamma_one_fourth_mul_Gamma_three_fourths :
    Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = Real.sqrt 2 * Real.pi := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 4)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
    show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four] at h
  rw [h]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hs2]
  nlinarith

/-- Canonical reduction of `Γ(3/4)` in terms of `Γ(1/4)`. -/
theorem Gamma_three_fourths :
    Real.Gamma (3 / 4) = Real.sqrt 2 * Real.pi / Real.Gamma (1 / 4) := by
  have h := Gamma_one_fourth_mul_Gamma_three_fourths
  have hG : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  exact (eq_div_iff hG).mpr (by linarith)

/-- Reflection identity `Γ(1/6) * Γ(5/6) = 2 * π`. -/
theorem Gamma_one_sixth_mul_Gamma_five_sixths :
    Real.Gamma (1 / 6) * Real.Gamma (5 / 6) = 2 * Real.pi := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 6)
  rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num,
    show Real.pi * (1 / 6 : ℝ) = Real.pi / 6 by ring, Real.sin_pi_div_six] at h
  linarith

/-- Canonical reduction of `Γ(1/6)` in terms of `Γ(1/3)`. -/
theorem Gamma_one_sixth :
    Real.Gamma (1 / 6) =
      Real.sqrt 3 / (2 * Real.sqrt Real.pi) * (2 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (1 / 3) ^ 2 := by
  have hdup := Real.Gamma_mul_Gamma_add_half (1 / 6)
  rw [show (1 / 6 : ℝ) + 1 / 2 = 2 / 3 by norm_num,
    show (2 : ℝ) * (1 / 6) = 1 / 3 by norm_num,
    show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at hdup
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hG13 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [Gamma_two_thirds] at hdup
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  field_simp [hpi, h3, hG13] at hdup ⊢
  calc
    Real.Gamma (1 / 6) * 2 * Real.sqrt Real.pi
        = (Real.Gamma (1 / 6) * 2 * Real.pi) / Real.sqrt Real.pi := by
          field_simp [hpi]; rw [hsq]
    _ = (Real.sqrt 3 * Real.Gamma (1 / 3) ^ 2 * (2 : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt Real.pi) /
          Real.sqrt Real.pi := by rw [hdup]
    _ = Real.sqrt 3 * Real.Gamma (1 / 3) ^ 2 * (2 : ℝ) ^ (2 / 3 : ℝ) := by
          field_simp [hpi]

/-- Canonical reduction of `Γ(5/6)` in terms of `Γ(1/3)`. -/
theorem Gamma_five_sixths :
    Real.Gamma (5 / 6) =
      (2 : ℝ) ^ (4 / 3 : ℝ) * Real.pi ^ (3 / 2 : ℝ) / (Real.sqrt 3 * Real.Gamma (1 / 3) ^ 2) := by
  have hprod := Gamma_one_sixth_mul_Gamma_five_sixths
  rw [Gamma_one_sixth] at hprod
  have h2pow : (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (4 / 3 : ℝ) = 4 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hpipow : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hG : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h2p : (2 : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  rw [hpipow]
  field_simp [hG, h2p, hpi, h3]
  have h1 : Real.sqrt 3 * (2 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (1 / 3) ^ 2 * Real.Gamma (5 / 6) =
      4 * Real.pi * Real.sqrt Real.pi := by
    field_simp [hpi] at hprod
    linarith
  have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) *
      (Real.Gamma (5 / 6) * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 2) =
      (2 : ℝ) ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ (4 / 3 : ℝ) * Real.pi * Real.sqrt Real.pi) := by
    calc
      (2 : ℝ) ^ (2 / 3 : ℝ) * (Real.Gamma (5 / 6) * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 2)
          = Real.sqrt 3 * (2 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (1 / 3) ^ 2 * Real.Gamma (5 / 6) := by
            ring
      _ = 4 * Real.pi * Real.sqrt Real.pi := h1
      _ = ((2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (4 / 3 : ℝ)) * Real.pi * Real.sqrt Real.pi := by
            rw [h2pow]
      _ = (2 : ℝ) ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ (4 / 3 : ℝ) * Real.pi * Real.sqrt Real.pi) := by
            ring
  exact mul_left_cancel₀ h2p h2

/-- Reflection identity `Γ(1/8) * Γ(7/8) = 2 * π / √(2 - √2)`. -/
theorem Gamma_one_eighth_mul_Gamma_seven_eighths :
    Real.Gamma (1 / 8) * Real.Gamma (7 / 8) = 2 * Real.pi / Real.sqrt (2 - Real.sqrt 2) := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 8)
  rw [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num,
    show Real.pi * (1 / 8 : ℝ) = Real.pi / 8 by ring, Real.sin_pi_div_eight] at h
  rw [h]
  ring

/-- Reflection identity `Γ(3/8) * Γ(5/8) = 2 * π / √(2 + √2)`. -/
theorem Gamma_three_eighths_mul_Gamma_five_eighths :
    Real.Gamma (3 / 8) * Real.Gamma (5 / 8) = 2 * Real.pi / Real.sqrt (2 + Real.sqrt 2) := by
  have h := Real.Gamma_mul_Gamma_one_sub (3 / 8)
  rw [show (1 : ℝ) - 3 / 8 = 5 / 8 by norm_num,
    show Real.pi * (3 / 8 : ℝ) = 3 * Real.pi / 8 by ring, sin_three_pi_div_eight] at h
  rw [h]
  ring

/-- Duplication identity `Γ(1/8) * Γ(5/8) = √π * 2^(3/4) * Γ(1/4)`. -/
theorem Gamma_one_eighth_mul_Gamma_five_eighths :
    Real.Gamma (1 / 8) * Real.Gamma (5 / 8) =
      Real.sqrt Real.pi * (2 : ℝ) ^ (3 / 4 : ℝ) * Real.Gamma (1 / 4) := by
  have h := Real.Gamma_mul_Gamma_add_half (1 / 8)
  rw [show (1 / 8 : ℝ) + 1 / 2 = 5 / 8 by norm_num,
    show (2 : ℝ) * (1 / 8) = 1 / 4 by norm_num,
    show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at h
  linarith

/-- Duplication identity `Γ(3/8) * Γ(7/8) = √π * 2^(1/4) * Γ(3/4)`. -/
theorem Gamma_three_eighths_mul_Gamma_seven_eighths :
    Real.Gamma (3 / 8) * Real.Gamma (7 / 8) =
      Real.sqrt Real.pi * (2 : ℝ) ^ (1 / 4 : ℝ) * Real.Gamma (3 / 4) := by
  have h := Real.Gamma_mul_Gamma_add_half (3 / 8)
  rw [show (3 / 8 : ℝ) + 1 / 2 = 7 / 8 by norm_num,
    show (2 : ℝ) * (3 / 8) = 3 / 4 by norm_num,
    show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] at h
  linarith

/-- Canonical reduction of `Γ(7/8)` in terms of `Γ(1/8)`. -/
theorem Gamma_seven_eighths :
    Real.Gamma (7 / 8) =
      2 * Real.pi / (Real.sqrt (2 - Real.sqrt 2) * Real.Gamma (1 / 8)) := by
  have h := Gamma_one_eighth_mul_Gamma_seven_eighths
  have hs2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs8 : Real.sqrt (2 - Real.sqrt 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hden : Real.sqrt (2 - Real.sqrt 2) * Real.Gamma (1 / 8) ≠ 0 :=
    mul_ne_zero hs8 (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [eq_div_iff hden]
  calc
    Real.Gamma (7 / 8) * (Real.sqrt (2 - Real.sqrt 2) * Real.Gamma (1 / 8))
        = (Real.Gamma (1 / 8) * Real.Gamma (7 / 8)) * Real.sqrt (2 - Real.sqrt 2) := by ring
    _ = 2 * Real.pi / Real.sqrt (2 - Real.sqrt 2) * Real.sqrt (2 - Real.sqrt 2) := by rw [h]
    _ = 2 * Real.pi := div_mul_cancel₀ _ hs8

/-- Canonical reduction of `Γ(5/8)` in terms of `Γ(1/4)` and `Γ(1/8)`. -/
theorem Gamma_five_eighths :
    Real.Gamma (5 / 8) =
      Real.sqrt Real.pi * (2 : ℝ) ^ (3 / 4 : ℝ) * Real.Gamma (1 / 4) / Real.Gamma (1 / 8) := by
  have h := Gamma_one_eighth_mul_Gamma_five_eighths
  have hG : Real.Gamma (1 / 8) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [eq_div_iff hG]
  linarith

/-- Canonical reduction of `Γ(3/8)` in terms of `Γ(1/8)` and `Γ(1/4)`. -/
theorem Gamma_three_eighths :
    Real.Gamma (3 / 8) =
      Real.sqrt Real.pi * (2 : ℝ) ^ (-1 / 4 : ℝ) * Real.sqrt (2 - Real.sqrt 2) *
        Real.Gamma (1 / 8) / Real.Gamma (1 / 4) := by
  have hdup := Gamma_three_eighths_mul_Gamma_seven_eighths
  rw [Gamma_seven_eighths, Gamma_three_fourths] at hdup
  have hs2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs8 : Real.sqrt (2 - Real.sqrt 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hG18 : Real.Gamma (1 / 8) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG14 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2pow : (2 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2 = 2 * (2 : ℝ) ^ (-1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (2 : ℝ) * (2 : ℝ) ^ (-1 / 4 : ℝ) =
        (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-1 / 4 : ℝ) by norm_num,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; norm_num
  field_simp [hs8, hG18, hG14, hpi] at hdup ⊢
  calc
    Real.Gamma (3 / 8) * Real.Gamma (1 / 4)
        = (Real.Gamma (3 / 8) * 2 * Real.Gamma (1 / 4)) / 2 := by ring
    _ = (Real.sqrt 2 * Real.sqrt (2 - Real.sqrt 2) * Real.Gamma (1 / 8) *
          Real.sqrt Real.pi * (2 : ℝ) ^ (1 / 4 : ℝ)) / 2 := by rw [hdup]
    _ = ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2) * Real.sqrt (2 - Real.sqrt 2) *
          Real.Gamma (1 / 8) * Real.sqrt Real.pi / 2 := by ring
    _ = (2 * (2 : ℝ) ^ (-1 / 4 : ℝ)) * Real.sqrt (2 - Real.sqrt 2) *
          Real.Gamma (1 / 8) * Real.sqrt Real.pi / 2 := by rw [h2pow]
    _ = _ := by ring_nf

/-- Reflection identity `Γ(1/12) * Γ(11/12) = π * √2 * (√3 + 1)`. -/
theorem Gamma_one_twelfth_mul_Gamma_eleven_twelfths :
    Real.Gamma (1 / 12) * Real.Gamma (11 / 12) =
      Real.pi * Real.sqrt 2 * (Real.sqrt 3 + 1) := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 12)
  rw [show (1 : ℝ) - 1 / 12 = 11 / 12 by norm_num,
    show Real.pi * (1 / 12 : ℝ) = Real.pi / 12 by ring, sin_pi_div_twelve] at h
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hden : Real.sqrt 6 - Real.sqrt 2 ≠ 0 := by
    have : Real.sqrt 2 < Real.sqrt 6 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have h4 : (Real.sqrt 6 - Real.sqrt 2) * (Real.sqrt 2 * (Real.sqrt 3 + 1)) = 4 := by
    calc
      (Real.sqrt 6 - Real.sqrt 2) * (Real.sqrt 2 * (Real.sqrt 3 + 1))
          = (Real.sqrt 2 * Real.sqrt 3) * Real.sqrt 6 -
              Real.sqrt 2 ^ 2 * Real.sqrt 3 + Real.sqrt 6 * Real.sqrt 2 - Real.sqrt 2 ^ 2 := by ring
      _ = Real.sqrt 6 ^ 2 - 2 * Real.sqrt 3 + (Real.sqrt 2 * Real.sqrt 3) * Real.sqrt 2 - 2 := by
          rw [h23, ← sq (Real.sqrt 6), h2]
      _ = 6 - 2 * Real.sqrt 3 + Real.sqrt 2 ^ 2 * Real.sqrt 3 - 2 := by
          rw [h6]; ring
      _ = 4 := by rw [h2]; ring
  rw [h]
  field_simp [hden]
  calc
    4 = (Real.sqrt 6 - Real.sqrt 2) * (Real.sqrt 2 * (Real.sqrt 3 + 1)) := h4.symm
    _ = Real.sqrt 2 * (Real.sqrt 6 - Real.sqrt 2) * (Real.sqrt 3 + 1) := by ring

/-- Reflection identity `Γ(5/12) * Γ(7/12) = π * √2 * (√3 - 1)`. -/
theorem Gamma_five_twelfths_mul_Gamma_seven_twelfths :
    Real.Gamma (5 / 12) * Real.Gamma (7 / 12) =
      Real.pi * Real.sqrt 2 * (Real.sqrt 3 - 1) := by
  have h := Real.Gamma_mul_Gamma_one_sub (5 / 12)
  rw [show (1 : ℝ) - 5 / 12 = 7 / 12 by norm_num,
    show Real.pi * (5 / 12 : ℝ) = 5 * Real.pi / 12 by ring, sin_five_pi_div_twelve] at h
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hden : Real.sqrt 6 + Real.sqrt 2 ≠ 0 := by positivity
  have h4 : (Real.sqrt 6 + Real.sqrt 2) * (Real.sqrt 2 * (Real.sqrt 3 - 1)) = 4 := by
    calc
      (Real.sqrt 6 + Real.sqrt 2) * (Real.sqrt 2 * (Real.sqrt 3 - 1))
          = (Real.sqrt 2 * Real.sqrt 3) * Real.sqrt 6 +
              Real.sqrt 2 ^ 2 * Real.sqrt 3 - Real.sqrt 6 * Real.sqrt 2 - Real.sqrt 2 ^ 2 := by ring
      _ = Real.sqrt 6 ^ 2 + 2 * Real.sqrt 3 - (Real.sqrt 2 * Real.sqrt 3) * Real.sqrt 2 - 2 := by
          rw [h23, ← sq (Real.sqrt 6), h2]
      _ = 6 + 2 * Real.sqrt 3 - Real.sqrt 2 ^ 2 * Real.sqrt 3 - 2 := by
          rw [h6]; ring
      _ = 4 := by rw [h2]; ring
  rw [h]
  field_simp [hden]
  calc
    4 = (Real.sqrt 6 + Real.sqrt 2) * (Real.sqrt 2 * (Real.sqrt 3 - 1)) := h4.symm
    _ = Real.sqrt 2 * (Real.sqrt 6 + Real.sqrt 2) * (Real.sqrt 3 - 1) := by ring

/-- Duplication identity `Γ(1/12) * Γ(7/12) = √π * 2^(5/6) * Γ(1/6)`. -/
theorem Gamma_one_twelfth_mul_Gamma_seven_twelfths :
    Real.Gamma (1 / 12) * Real.Gamma (7 / 12) =
      Real.sqrt Real.pi * (2 : ℝ) ^ (5 / 6 : ℝ) * Real.Gamma (1 / 6) := by
  have h := Real.Gamma_mul_Gamma_add_half (1 / 12)
  rw [show (1 / 12 : ℝ) + 1 / 2 = 7 / 12 by norm_num,
    show (2 : ℝ) * (1 / 12) = 1 / 6 by norm_num,
    show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num] at h
  linarith

/-- Duplication identity `Γ(5/12) * Γ(11/12) = √π * 2^(1/6) * Γ(5/6)`. -/
theorem Gamma_five_twelfths_mul_Gamma_eleven_twelfths :
    Real.Gamma (5 / 12) * Real.Gamma (11 / 12) =
      Real.sqrt Real.pi * (2 : ℝ) ^ (1 / 6 : ℝ) * Real.Gamma (5 / 6) := by
  have h := Real.Gamma_mul_Gamma_add_half (5 / 12)
  rw [show (5 / 12 : ℝ) + 1 / 2 = 11 / 12 by norm_num,
    show (2 : ℝ) * (5 / 12) = 5 / 6 by norm_num,
    show (1 : ℝ) - 5 / 6 = 1 / 6 by norm_num] at h
  linarith

/-- Triplication product `Γ(1/12) * Γ(5/12) = √2 * 3^(1/4) * Γ(1/4)^2`. -/
theorem Gamma_one_twelfth_mul_Gamma_five_twelfths :
    Real.Gamma (1 / 12) * Real.Gamma (5 / 12) =
      Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4) ^ 2 := by
  have h := Gamma_triplication (by norm_num : (0 : ℝ) < 1 / 12)
  rw [show (1 / 12 : ℝ) + 1 / 3 = 5 / 12 by norm_num,
    show (1 / 12 : ℝ) + 2 / 3 = 3 / 4 by norm_num,
    show (3 : ℝ) * (1 / 12) = 1 / 4 by norm_num,
    show (1 / 2 : ℝ) - (1 / 4 : ℝ) = 1 / 4 by norm_num,
    Gamma_three_fourths] at h
  have hG14 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [hG14, hpi, hs2] at h ⊢
  calc
    Real.Gamma (1 / 12) * Real.Gamma (5 / 12)
        = (Real.Gamma (1 / 12) * Real.Gamma (5 / 12) * Real.sqrt 2) / Real.sqrt 2 := by
          field_simp [hs2]
    _ = (Real.Gamma (1 / 4) ^ 2 * 2 * (3 : ℝ) ^ (1 / 4 : ℝ)) / Real.sqrt 2 := by rw [h]
    _ = (Real.Gamma (1 / 4) ^ 2 * (Real.sqrt 2 * Real.sqrt 2) * (3 : ℝ) ^ (1 / 4 : ℝ)) /
          Real.sqrt 2 := by rw [h2sq]
    _ = Real.sqrt 2 * Real.Gamma (1 / 4) ^ 2 * (3 : ℝ) ^ (1 / 4 : ℝ) := by
          field_simp [hs2]

/-- Triplication product `Γ(7/12) * Γ(11/12) = 2 * √2 * 3^(-1/4) * π^2 / Γ(1/4)^2`. -/
theorem Gamma_seven_twelfths_mul_Gamma_eleven_twelfths :
    Real.Gamma (7 / 12) * Real.Gamma (11 / 12) =
      2 * Real.sqrt 2 * (3 : ℝ) ^ (-1 / 4 : ℝ) * Real.pi ^ 2 / Real.Gamma (1 / 4) ^ 2 := by
  have h := Gamma_triplication (by norm_num : (0 : ℝ) < 1 / 4)
  rw [show (1 / 4 : ℝ) + 1 / 3 = 7 / 12 by norm_num,
    show (1 / 4 : ℝ) + 2 / 3 = 11 / 12 by norm_num,
    show (3 : ℝ) * (1 / 4) = 3 / 4 by norm_num,
    show (1 / 2 : ℝ) - (3 / 4 : ℝ) = -1 / 4 by norm_num,
    Gamma_three_fourths] at h
  have hG14 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp [hG14] at h ⊢
  linarith

/-- Explicit closed form `Γ(1/12) = 2^(-1/4) * 3^(3/8) * √(√3 + 1) / √π * Γ(1/3) * Γ(1/4)`. -/
theorem Gamma_one_twelfth :
    Real.Gamma (1 / 12) =
      (2 : ℝ) ^ (-1 / 4 : ℝ) * (3 : ℝ) ^ (3 / 8 : ℝ) * Real.sqrt (Real.sqrt 3 + 1) /
        Real.sqrt Real.pi * Real.Gamma (1 / 3) * Real.Gamma (1 / 4) := by
  have h1 := Gamma_one_twelfth_mul_Gamma_five_twelfths
  have h2 := Gamma_one_twelfth_mul_Gamma_seven_twelfths
  have h3 := Gamma_five_twelfths_mul_Gamma_seven_twelfths
  rw [Gamma_one_sixth] at h2
  have hG12_pos : 0 < Real.Gamma (1 / 12) := Real.Gamma_pos_of_pos (by norm_num)
  have hsq_eq : Real.Gamma (1 / 12) ^ 2 =
      ((2 : ℝ) ^ (-1 / 4 : ℝ) * (3 : ℝ) ^ (3 / 8 : ℝ) * Real.sqrt (Real.sqrt 3 + 1) /
        Real.sqrt Real.pi * Real.Gamma (1 / 3) * Real.Gamma (1 / 4)) ^ 2 := by
    have hlhs : Real.Gamma (1 / 12) ^ 2 * (Real.Gamma (5 / 12) * Real.Gamma (7 / 12)) =
        (Real.Gamma (1 / 12) * Real.Gamma (5 / 12)) *
          (Real.Gamma (1 / 12) * Real.Gamma (7 / 12)) := by ring
    rw [h1, h2, h3] at hlhs
    have h2m : (2 : ℝ) ^ (5 / 6 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) = 2 * Real.sqrt 2 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (5 / 6 : ℝ) + 2 / 3 = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.sqrt_eq_rpow]
    have h2m' : ((2 : ℝ) ^ (-1 / 4 : ℝ)) ^ 2 = (Real.sqrt 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; norm_num
    have h3m : (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 3 = ((3 : ℝ) ^ (3 / 8 : ℝ)) ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1; norm_num
    have h3s_sq : Real.sqrt (Real.sqrt 3 + 1) ^ 2 = Real.sqrt 3 + 1 :=
      Real.sq_sqrt (by positivity)
    have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs3_sub : Real.sqrt 3 - 1 ≠ 0 := by
      have : 1 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      linarith
    have hpi0 : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hs20 : Real.sqrt 2 ≠ 0 := by positivity
    have hden0 : Real.pi * Real.sqrt 2 * (Real.sqrt 3 - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero Real.pi_ne_zero hs20) hs3_sub
    have hG12_sq : Real.Gamma (1 / 12) ^ 2 =
        (Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4) ^ 2 *
          (Real.sqrt Real.pi * (2 : ℝ) ^ (5 / 6 : ℝ) *
            (Real.sqrt 3 / (2 * Real.sqrt Real.pi) * (2 : ℝ) ^ (2 / 3 : ℝ) *
              Real.Gamma (1 / 3) ^ 2))) / (Real.pi * Real.sqrt 2 * (Real.sqrt 3 - 1)) :=
      (eq_div_iff hden0).mpr hlhs
    rw [hG12_sq]
    have hnum_simp :
        Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4) ^ 2 *
          (Real.sqrt Real.pi * (2 : ℝ) ^ (5 / 6 : ℝ) *
            (Real.sqrt 3 / (2 * Real.sqrt Real.pi) * (2 : ℝ) ^ (2 / 3 : ℝ) *
              Real.Gamma (1 / 3) ^ 2)) =
        Real.sqrt 2 * ((3 : ℝ) ^ (3 / 8 : ℝ)) ^ 2 * (2 * Real.sqrt 2) / 2 *
          Real.Gamma (1 / 4) ^ 2 * Real.Gamma (1 / 3) ^ 2 := by
      have hsimp1 : Real.sqrt Real.pi * (2 : ℝ) ^ (5 / 6 : ℝ) *
            (Real.sqrt 3 / (2 * Real.sqrt Real.pi) * (2 : ℝ) ^ (2 / 3 : ℝ)) =
          Real.sqrt 3 * (2 * Real.sqrt 2) / 2 := by
        rw [← h2m]
        field_simp [hpi0]
      calc
        Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4) ^ 2 *
            (Real.sqrt Real.pi * (2 : ℝ) ^ (5 / 6 : ℝ) *
              (Real.sqrt 3 / (2 * Real.sqrt Real.pi) * (2 : ℝ) ^ (2 / 3 : ℝ) *
                Real.Gamma (1 / 3) ^ 2))
            = Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) *
                (Real.sqrt Real.pi * (2 : ℝ) ^ (5 / 6 : ℝ) *
                  (Real.sqrt 3 / (2 * Real.sqrt Real.pi) * (2 : ℝ) ^ (2 / 3 : ℝ))) *
                Real.Gamma (1 / 4) ^ 2 * Real.Gamma (1 / 3) ^ 2 := by ring
        _ = Real.sqrt 2 * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 3) * (2 * Real.sqrt 2) / 2 *
              Real.Gamma (1 / 4) ^ 2 * Real.Gamma (1 / 3) ^ 2 := by
            rw [hsimp1]; ring
        _ = _ := by rw [h3m]
    rw [hnum_simp]
    have hrhs_pow :
        ((2 : ℝ) ^ (-1 / 4 : ℝ) * (3 : ℝ) ^ (3 / 8 : ℝ) * Real.sqrt (Real.sqrt 3 + 1) /
            Real.sqrt Real.pi * Real.Gamma (1 / 3) * Real.Gamma (1 / 4)) ^ 2 =
          (Real.sqrt 2)⁻¹ * ((3 : ℝ) ^ (3 / 8 : ℝ)) ^ 2 * (Real.sqrt 3 + 1) /
            Real.pi * Real.Gamma (1 / 3) ^ 2 * Real.Gamma (1 / 4) ^ 2 := by
      have hpisq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
      rw [mul_pow, mul_pow, div_pow, mul_pow, mul_pow, h2m', h3s_sq, hpisq]
    rw [hrhs_pow]
    field_simp [Real.pi_ne_zero, hs20, hs3_sub]
    nlinarith [h3_sq, h2_sq]
  have hrhs_nn : 0 ≤ (2 : ℝ) ^ (-1 / 4 : ℝ) * (3 : ℝ) ^ (3 / 8 : ℝ) *
      Real.sqrt (Real.sqrt 3 + 1) / Real.sqrt Real.pi * Real.Gamma (1 / 3) *
      Real.Gamma (1 / 4) := by
    positivity
  exact (sq_eq_sq₀ hG12_pos.le hrhs_nn).mp hsq_eq

/-- Explicit closed form `Γ(5/12) = 2^(3/4) * 3^(-1/8) * √π / √(√3 + 1) * Γ(1/4) / Γ(1/3)`. -/
theorem Gamma_five_twelfths :
    Real.Gamma (5 / 12) =
      (2 : ℝ) ^ (3 / 4 : ℝ) * (3 : ℝ) ^ (-1 / 8 : ℝ) * Real.sqrt Real.pi /
        Real.sqrt (Real.sqrt 3 + 1) * Real.Gamma (1 / 4) / Real.Gamma (1 / 3) := by
  have h := Gamma_one_twelfth_mul_Gamma_five_twelfths
  rw [Gamma_one_twelfth] at h
  have hs3 : Real.sqrt (Real.sqrt 3 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hG13 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h2p : (2 : ℝ) ^ (-1 / 4 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ) = Real.sqrt 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.sqrt_eq_rpow]
    congr 1; norm_num
  have h3p : (3 : ℝ) ^ (3 / 8 : ℝ) * (3 : ℝ) ^ (-1 / 8 : ℝ) = (3 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1; norm_num
  have heq : ((2 : ℝ) ^ (-1 / 4 : ℝ) * (3 : ℝ) ^ (3 / 8 : ℝ) * Real.sqrt (Real.sqrt 3 + 1) /
        Real.sqrt Real.pi * Real.Gamma (1 / 3) * Real.Gamma (1 / 4)) *
      ((2 : ℝ) ^ (3 / 4 : ℝ) * (3 : ℝ) ^ (-1 / 8 : ℝ) * Real.sqrt Real.pi /
        Real.sqrt (Real.sqrt 3 + 1) * Real.Gamma (1 / 4) / Real.Gamma (1 / 3)) =
      Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4) ^ 2 := by
    calc
      _ = ((2 : ℝ) ^ (-1 / 4 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ)) *
            ((3 : ℝ) ^ (3 / 8 : ℝ) * (3 : ℝ) ^ (-1 / 8 : ℝ)) *
            (Real.sqrt (Real.sqrt 3 + 1) / Real.sqrt (Real.sqrt 3 + 1)) *
            (Real.sqrt Real.pi / Real.sqrt Real.pi) *
            (Real.Gamma (1 / 3) / Real.Gamma (1 / 3)) * Real.Gamma (1 / 4) ^ 2 := by ring
      _ = Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) * 1 * 1 * 1 * Real.Gamma (1 / 4) ^ 2 := by
          rw [h2p, h3p, div_self hs3, div_self hpi, div_self hG13]
      _ = _ := by ring
  have hpos : (2 : ℝ) ^ (-1 / 4 : ℝ) * (3 : ℝ) ^ (3 / 8 : ℝ) * Real.sqrt (Real.sqrt 3 + 1) /
      Real.sqrt Real.pi * Real.Gamma (1 / 3) * Real.Gamma (1 / 4) ≠ 0 := by
    positivity
  exact mul_left_cancel₀ hpos (h.trans heq.symm)

/-- Explicit closed form `Γ(7/12) = 2^(3/4) * 3^(1/8) * √π / √(√3 + 1) * Γ(1/3) / Γ(1/4)`. -/
theorem Gamma_seven_twelfths :
    Real.Gamma (7 / 12) =
      (2 : ℝ) ^ (3 / 4 : ℝ) * (3 : ℝ) ^ (1 / 8 : ℝ) * Real.sqrt Real.pi /
        Real.sqrt (Real.sqrt 3 + 1) * Real.Gamma (1 / 3) / Real.Gamma (1 / 4) := by
  have h := Gamma_five_twelfths_mul_Gamma_seven_twelfths
  rw [Gamma_five_twelfths] at h
  have hG13 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG14 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h2p : (2 : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ) = 2 * Real.sqrt 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (3 / 4 : ℝ) + 3 / 4 = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.sqrt_eq_rpow]
  have h3p : (3 : ℝ) ^ (-1 / 8 : ℝ) * (3 : ℝ) ^ (1 / 8 : ℝ) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have hpisq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have hss : Real.sqrt (Real.sqrt 3 + 1) * Real.sqrt (Real.sqrt 3 + 1) = Real.sqrt 3 + 1 :=
    Real.mul_self_sqrt (by positivity)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hden : Real.sqrt 3 + 1 ≠ 0 := by positivity
  have heq :
      ((2 : ℝ) ^ (3 / 4 : ℝ) * (3 : ℝ) ^ (-1 / 8 : ℝ) * Real.sqrt Real.pi /
          Real.sqrt (Real.sqrt 3 + 1) * Real.Gamma (1 / 4) / Real.Gamma (1 / 3)) *
        ((2 : ℝ) ^ (3 / 4 : ℝ) * (3 : ℝ) ^ (1 / 8 : ℝ) * Real.sqrt Real.pi /
          Real.sqrt (Real.sqrt 3 + 1) * Real.Gamma (1 / 3) / Real.Gamma (1 / 4)) =
      Real.pi * Real.sqrt 2 * (Real.sqrt 3 - 1) := by
    calc
      _ = ((2 : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ)) *
            ((3 : ℝ) ^ (-1 / 8 : ℝ) * (3 : ℝ) ^ (1 / 8 : ℝ)) *
            (Real.sqrt Real.pi * Real.sqrt Real.pi) /
            (Real.sqrt (Real.sqrt 3 + 1) * Real.sqrt (Real.sqrt 3 + 1)) *
            (Real.Gamma (1 / 4) / Real.Gamma (1 / 4)) *
            (Real.Gamma (1 / 3) / Real.Gamma (1 / 3)) := by ring
      _ = (2 * Real.sqrt 2) * 1 * Real.pi / (Real.sqrt 3 + 1) * 1 * 1 := by
          rw [h2p, h3p, hpisq, hss, div_self hG14, div_self hG13]
      _ = Real.pi * Real.sqrt 2 * (Real.sqrt 3 - 1) := by
          field_simp [hden]
          nlinarith [h3sq]
  have hpos : (2 : ℝ) ^ (3 / 4 : ℝ) * (3 : ℝ) ^ (-1 / 8 : ℝ) * Real.sqrt Real.pi /
      Real.sqrt (Real.sqrt 3 + 1) * Real.Gamma (1 / 4) / Real.Gamma (1 / 3) ≠ 0 := by
    positivity
  exact mul_left_cancel₀ hpos (h.trans heq.symm)

/-- Explicit closed form
`Γ(11/12) = 2^(3/4) * 3^(-3/8) * √(√3 + 1) * π^(3/2) / (Γ(1/3) * Γ(1/4))`. -/
theorem Gamma_eleven_twelfths :
    Real.Gamma (11 / 12) =
      (2 : ℝ) ^ (3 / 4 : ℝ) * (3 : ℝ) ^ (-3 / 8 : ℝ) * Real.sqrt (Real.sqrt 3 + 1) *
        Real.pi ^ (3 / 2 : ℝ) / (Real.Gamma (1 / 3) * Real.Gamma (1 / 4)) := by
  have h := Gamma_one_twelfth_mul_Gamma_eleven_twelfths
  rw [Gamma_one_twelfth] at h
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hG13 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG14 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h2p : (2 : ℝ) ^ (-1 / 4 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ) = Real.sqrt 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.sqrt_eq_rpow]
    congr 1; norm_num
  have h3p : (3 : ℝ) ^ (3 / 8 : ℝ) * (3 : ℝ) ^ (-3 / 8 : ℝ) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have hpipow : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hss : Real.sqrt (Real.sqrt 3 + 1) * Real.sqrt (Real.sqrt 3 + 1) = Real.sqrt 3 + 1 :=
    Real.mul_self_sqrt (by positivity)
  have heq :
      ((2 : ℝ) ^ (-1 / 4 : ℝ) * (3 : ℝ) ^ (3 / 8 : ℝ) * Real.sqrt (Real.sqrt 3 + 1) /
          Real.sqrt Real.pi * Real.Gamma (1 / 3) * Real.Gamma (1 / 4)) *
        ((2 : ℝ) ^ (3 / 4 : ℝ) * (3 : ℝ) ^ (-3 / 8 : ℝ) * Real.sqrt (Real.sqrt 3 + 1) *
          Real.pi ^ (3 / 2 : ℝ) / (Real.Gamma (1 / 3) * Real.Gamma (1 / 4))) =
      Real.pi * Real.sqrt 2 * (Real.sqrt 3 + 1) := by
    rw [hpipow]
    calc
      _ = ((2 : ℝ) ^ (-1 / 4 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ)) *
            ((3 : ℝ) ^ (3 / 8 : ℝ) * (3 : ℝ) ^ (-3 / 8 : ℝ)) *
            (Real.sqrt (Real.sqrt 3 + 1) * Real.sqrt (Real.sqrt 3 + 1)) *
            (Real.sqrt Real.pi / Real.sqrt Real.pi) * Real.pi *
            ((Real.Gamma (1 / 3) * Real.Gamma (1 / 4)) /
              (Real.Gamma (1 / 3) * Real.Gamma (1 / 4))) := by ring
      _ = Real.sqrt 2 * 1 * (Real.sqrt 3 + 1) * 1 * Real.pi * 1 := by
          rw [h2p, h3p, hss, div_self hpi, div_self (mul_ne_zero hG13 hG14)]
      _ = Real.pi * Real.sqrt 2 * (Real.sqrt 3 + 1) := by ring
  have hpos : (2 : ℝ) ^ (-1 / 4 : ℝ) * (3 : ℝ) ^ (3 / 8 : ℝ) * Real.sqrt (Real.sqrt 3 + 1) /
      Real.sqrt Real.pi * Real.Gamma (1 / 3) * Real.Gamma (1 / 4) ≠ 0 := by
    positivity
  exact mul_left_cancel₀ hpos (h.trans heq.symm)

/-! ### 3. Gauss `${}_2F_1(1)$` Kernel Evaluators -/

private lemma ne_neg_nat_of_add_nat_ne_zero {x : ℝ} (h : ∀ n : ℕ, x + n ≠ 0) :
    ∀ n : ℕ, x ≠ -(n : ℝ) := fun n hn ↦ h n (by linear_combination hn)

/-- Unnormalized Gauss `${}_2F_1(1)$` Gamma-kernel identity (`l₂ = 1`, `HasSum` form). -/
theorem hasSum_gammaKernel_one_right {u₁ u₂ l₁ : ℝ}
    (hu₁ : ∀ k : ℕ, u₁ ≠ -(k : ℝ)) (hu₂ : ∀ k : ℕ, u₂ ≠ -(k : ℝ))
    (hl₁ : ∀ k : ℕ, l₁ + k ≠ 0) (hconv : 0 < l₁ - u₁ - u₂) :
    HasSum
      (fun k : ℕ ↦
        Real.Gamma (u₁ + k) * Real.Gamma (u₂ + k) *
          (Real.Gamma (l₁ + k))⁻¹ * (Real.Gamma (1 + k))⁻¹)
      ((Real.Gamma u₁ * Real.Gamma u₂ / Real.Gamma l₁) *
        (Real.Gamma l₁ * Real.Gamma (l₁ - u₁ - u₂) /
          (Real.Gamma (l₁ - u₁) * Real.Gamma (l₁ - u₂)))) := by
  have hs := (Real.hasSum_ordinaryHypergeometricCoefficient hl₁ hconv).mul_left
    (Real.Gamma u₁ * Real.Gamma u₂ / Real.Gamma l₁)
  refine hs.congr_fun fun k ↦ ?_
  have h1 : Real.Gamma (u₁ + k) = (ascPochhammer ℝ k).eval u₁ * Real.Gamma u₁ :=
    Gamma_add_nat_eq hu₁ k
  have h2 : Real.Gamma (u₂ + k) = (ascPochhammer ℝ k).eval u₂ * Real.Gamma u₂ :=
    Gamma_add_nat_eq hu₂ k
  have hl₁' : ∀ m : ℕ, l₁ ≠ -(m : ℝ) := ne_neg_nat_of_add_nat_ne_zero hl₁
  have h3 : Real.Gamma (l₁ + k) = (ascPochhammer ℝ k).eval l₁ * Real.Gamma l₁ :=
    Gamma_add_nat_eq hl₁' k
  have h4 : Real.Gamma (1 + (k : ℝ)) = (k ! : ℝ) := by
    rw [add_comm, Real.Gamma_nat_eq_factorial]
  have hGl : Real.Gamma l₁ ≠ 0 := Real.Gamma_ne_zero hl₁'
  have hGkl : Real.Gamma (l₁ + k) ≠ 0 := Real.Gamma_ne_zero (neg_nat_shift hl₁' k)
  have hp_ne : (ascPochhammer ℝ k).eval l₁ ≠ 0 := by
    intro hp0
    rw [hp0, zero_mul] at h3
    exact hGkl h3
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  simp only [ordinaryHypergeometricCoefficient]
  rw [h1, h2, h3, h4]
  field_simp [hGl, hp_ne, hk_ne]

/-- Simplified `tsum` form of `hasSum_gammaKernel_one_right`. -/
theorem tsum_gammaKernel_one_right {u₁ u₂ l₁ : ℝ}
    (hu₁ : ∀ k : ℕ, u₁ ≠ -(k : ℝ)) (hu₂ : ∀ k : ℕ, u₂ ≠ -(k : ℝ))
    (hl₁ : ∀ k : ℕ, l₁ + k ≠ 0) (hconv : 0 < l₁ - u₁ - u₂) :
    (∑' k : ℕ,
        Real.Gamma (u₁ + k) * Real.Gamma (u₂ + k) *
          (Real.Gamma (l₁ + k))⁻¹ * (Real.Gamma (1 + k))⁻¹) =
      Real.Gamma u₁ * Real.Gamma u₂ * Real.Gamma (l₁ - u₁ - u₂) /
        (Real.Gamma (l₁ - u₁) * Real.Gamma (l₁ - u₂)) := by
  have hl₁' : ∀ m : ℕ, l₁ ≠ -(m : ℝ) := ne_neg_nat_of_add_nat_ne_zero hl₁
  have hGl : Real.Gamma l₁ ≠ 0 := Real.Gamma_ne_zero hl₁'
  rw [(hasSum_gammaKernel_one_right hu₁ hu₂ hl₁ hconv).tsum_eq]
  field_simp [hGl]

/-- Symmetric Gauss `${}_2F_1(1)$` Gamma-kernel evaluator (`l₁ = 1`, `HasSum` form). -/
theorem hasSum_gammaKernel_one_left {u₁ u₂ l₂ : ℝ}
    (hu₁ : ∀ k : ℕ, u₁ ≠ -(k : ℝ)) (hu₂ : ∀ k : ℕ, u₂ ≠ -(k : ℝ))
    (hl₂ : ∀ k : ℕ, l₂ + k ≠ 0) (hconv : 0 < l₂ - u₁ - u₂) :
    HasSum
      (fun k : ℕ ↦
        Real.Gamma (u₁ + k) * Real.Gamma (u₂ + k) *
          (Real.Gamma (1 + k))⁻¹ * (Real.Gamma (l₂ + k))⁻¹)
      (Real.Gamma u₁ * Real.Gamma u₂ * Real.Gamma (l₂ - u₁ - u₂) /
        (Real.Gamma (l₂ - u₁) * Real.Gamma (l₂ - u₂))) := by
  have hl₂' : ∀ m : ℕ, l₂ ≠ -(m : ℝ) := ne_neg_nat_of_add_nat_ne_zero hl₂
  have hGl : Real.Gamma l₂ ≠ 0 := Real.Gamma_ne_zero hl₂'
  have hs := hasSum_gammaKernel_one_right hu₁ hu₂ hl₂ hconv
  have hval : (Real.Gamma u₁ * Real.Gamma u₂ / Real.Gamma l₂) *
      (Real.Gamma l₂ * Real.Gamma (l₂ - u₁ - u₂) /
        (Real.Gamma (l₂ - u₁) * Real.Gamma (l₂ - u₂))) =
      Real.Gamma u₁ * Real.Gamma u₂ * Real.Gamma (l₂ - u₁ - u₂) /
        (Real.Gamma (l₂ - u₁) * Real.Gamma (l₂ - u₂)) := by
    field_simp [hGl]
  rw [hval] at hs
  refine hs.congr_fun fun k ↦ ?_
  ring

/-- Simplified `tsum` form of `hasSum_gammaKernel_one_left`. -/
theorem tsum_gammaKernel_one_left {u₁ u₂ l₂ : ℝ}
    (hu₁ : ∀ k : ℕ, u₁ ≠ -(k : ℝ)) (hu₂ : ∀ k : ℕ, u₂ ≠ -(k : ℝ))
    (hl₂ : ∀ k : ℕ, l₂ + k ≠ 0) (hconv : 0 < l₂ - u₁ - u₂) :
    (∑' k : ℕ,
        Real.Gamma (u₁ + k) * Real.Gamma (u₂ + k) *
          (Real.Gamma (1 + k))⁻¹ * (Real.Gamma (l₂ + k))⁻¹) =
      Real.Gamma u₁ * Real.Gamma u₂ * Real.Gamma (l₂ - u₁ - u₂) /
        (Real.Gamma (l₂ - u₁) * Real.Gamma (l₂ - u₂)) :=
  (hasSum_gammaKernel_one_left hu₁ hu₂ hl₂ hconv).tsum_eq

/-- Shifted Gauss `${}_2F_1(1)$` Gamma-kernel evaluator (`l₁ = 0`, `HasSum` form). -/
theorem hasSum_gammaKernel_zero_left {u₁ u₂ l₂ : ℝ}
    (hu₁ : ∀ k : ℕ, u₁ + 1 ≠ -(k : ℝ)) (hu₂ : ∀ k : ℕ, u₂ + 1 ≠ -(k : ℝ))
    (hl₂ : ∀ k : ℕ, (l₂ + 1) + k ≠ 0) (hconv : 1 < l₂ - u₁ - u₂) :
    HasSum
      (fun k : ℕ ↦
        Real.Gamma (u₁ + k) * Real.Gamma (u₂ + k) *
          (Real.Gamma (0 + k))⁻¹ * (Real.Gamma (l₂ + k))⁻¹)
      (Real.Gamma (u₁ + 1) * Real.Gamma (u₂ + 1) * Real.Gamma (l₂ - u₁ - u₂ - 1) /
        (Real.Gamma (l₂ - u₁) * Real.Gamma (l₂ - u₂))) := by
  have hs := hasSum_gammaKernel_one_left (u₁ := u₁ + 1) (u₂ := u₂ + 1) (l₂ := l₂ + 1)
    hu₁ hu₂ hl₂ (by linarith)
  have harg1 : (l₂ + 1) - (u₁ + 1) - (u₂ + 1) = l₂ - u₁ - u₂ - 1 := by ring
  have harg2 : (l₂ + 1) - (u₁ + 1) = l₂ - u₁ := by ring
  have harg3 : (l₂ + 1) - (u₂ + 1) = l₂ - u₂ := by ring
  rw [harg1, harg2, harg3] at hs
  rw [← hasSum_nat_add_iff' 1]
  have hzero : Finset.sum (Finset.range 1) (fun k : ℕ ↦
      Real.Gamma (u₁ + k) * Real.Gamma (u₂ + k) *
        (Real.Gamma (0 + k))⁻¹ * (Real.Gamma (l₂ + k))⁻¹) = 0 := by
    simp [Real.Gamma_zero]
  rw [hzero, sub_zero]
  refine hs.congr_fun fun m ↦ ?_
  rw [Nat.cast_add, Nat.cast_one]
  congr 3
  · rw [add_assoc, add_comm 1 (m : ℝ)]
  · rw [add_assoc, add_comm 1 (m : ℝ)]
  · rw [zero_add, add_comm 1 (m : ℝ)]
  · rw [add_assoc, add_comm 1 (m : ℝ)]

/-- Shifted Gauss `${}_2F_1(1)$` Gamma-kernel evaluator (`l₁ = 0`, `tsum` form). -/
theorem tsum_gammaKernel_zero_left {u₁ u₂ l₂ : ℝ}
    (hu₁ : ∀ k : ℕ, u₁ + 1 ≠ -(k : ℝ)) (hu₂ : ∀ k : ℕ, u₂ + 1 ≠ -(k : ℝ))
    (hl₂ : ∀ k : ℕ, (l₂ + 1) + k ≠ 0) (hconv : 1 < l₂ - u₁ - u₂) :
    (∑' k : ℕ,
        Real.Gamma (u₁ + k) * Real.Gamma (u₂ + k) *
          (Real.Gamma (0 + k))⁻¹ * (Real.Gamma (l₂ + k))⁻¹) =
      Real.Gamma (u₁ + 1) * Real.Gamma (u₂ + 1) * Real.Gamma (l₂ - u₁ - u₂ - 1) /
        (Real.Gamma (l₂ - u₁) * Real.Gamma (l₂ - u₂)) :=
  (hasSum_gammaKernel_zero_left hu₁ hu₂ hl₂ hconv).tsum_eq

/-- Shifted Gauss `${}_2F_1(1)$` Gamma-kernel evaluator (`l₂ = 0`, `HasSum` form). -/
theorem hasSum_gammaKernel_zero_right {u₁ u₂ l₁ : ℝ}
    (hu₁ : ∀ k : ℕ, u₁ + 1 ≠ -(k : ℝ)) (hu₂ : ∀ k : ℕ, u₂ + 1 ≠ -(k : ℝ))
    (hl₁ : ∀ k : ℕ, (l₁ + 1) + k ≠ 0) (hconv : 1 < l₁ - u₁ - u₂) :
    HasSum
      (fun k : ℕ ↦
        Real.Gamma (u₁ + k) * Real.Gamma (u₂ + k) *
          (Real.Gamma (l₁ + k))⁻¹ * (Real.Gamma (0 + k))⁻¹)
      (Real.Gamma (u₁ + 1) * Real.Gamma (u₂ + 1) * Real.Gamma (l₁ - u₁ - u₂ - 1) /
        (Real.Gamma (l₁ - u₁) * Real.Gamma (l₁ - u₂))) := by
  refine (hasSum_gammaKernel_zero_left hu₁ hu₂ hl₁ hconv).congr_fun fun k ↦ ?_
  ring

/-- Shifted Gauss `${}_2F_1(1)$` Gamma-kernel evaluator (`l₂ = 0`, `tsum` form). -/
theorem tsum_gammaKernel_zero_right {u₁ u₂ l₁ : ℝ}
    (hu₁ : ∀ k : ℕ, u₁ + 1 ≠ -(k : ℝ)) (hu₂ : ∀ k : ℕ, u₂ + 1 ≠ -(k : ℝ))
    (hl₁ : ∀ k : ℕ, (l₁ + 1) + k ≠ 0) (hconv : 1 < l₁ - u₁ - u₂) :
    (∑' k : ℕ,
        Real.Gamma (u₁ + k) * Real.Gamma (u₂ + k) *
          (Real.Gamma (l₁ + k))⁻¹ * (Real.Gamma (0 + k))⁻¹) =
      Real.Gamma (u₁ + 1) * Real.Gamma (u₂ + 1) * Real.Gamma (l₁ - u₁ - u₂ - 1) /
        (Real.Gamma (l₁ - u₁) * Real.Gamma (l₁ - u₂)) :=
  (hasSum_gammaKernel_zero_right hu₁ hu₂ hl₁ hconv).tsum_eq

/-! ### 4. Digamma Cotangent, Rational Telescoping, Alternating Harmonic, and Basel Evaluators -/

/-- **Digamma Euler-reflection cotangent series**: for `0 < x < 1`,
`∑' k : ℕ, (1 / (k + x) - 1 / (k + 1 - x)) = π / tan (π * x)`. -/
theorem hasSum_digamma_cot {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + x) - 1 / ((k : ℝ) + 1 - x))
      (Real.pi / Real.tan (Real.pi * x)) := by
  have hx_ne : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h1x_ne : ∀ m : ℕ, ((1 - x : ℝ) : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hxZ : ∀ n : ℤ, (x : ℂ) ≠ (n : ℂ) := fun n hn ↦ by
    have hre := congrArg Complex.re hn
    simp only [Complex.ofReal_re, Complex.intCast_re] at hre
    have h1 : (0 : ℤ) < n := Int.cast_lt.mp (by simpa using hre ▸ hx0)
    have h2 : n < (1 : ℤ) := Int.cast_lt.mp (by simpa using hre ▸ hx1)
    omega
  have hg1 := Complex.digamma_eq_gaussSeries hx_ne
  have hg2 := Complex.digamma_eq_gaussSeries h1x_ne
  have hs1 := Complex.summable_gaussSeries (x : ℂ)
  have hs2 := Complex.summable_gaussSeries ((1 - x : ℝ) : ℂ)
  have hdiff := hs2.hasSum.sub hs1.hasSum
  have href := Complex.digamma_one_sub hxZ
  have hval : (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (((1 - x : ℝ) : ℂ) + n))) -
      (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + n))) =
      ((Real.pi / Real.tan (Real.pi * x) : ℝ) : ℂ) := by
    have hg1' : ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + n)) =
        Complex.digamma (x : ℂ) + Real.eulerMascheroniConstant := by
      linear_combination -hg1
    have hg2' : ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (((1 - x : ℝ) : ℂ) + n)) =
        Complex.digamma ((1 - x : ℝ) : ℂ) + Real.eulerMascheroniConstant := by
      linear_combination -hg2
    rw [hg1', hg2']
    have hsub : Complex.digamma ((1 - x : ℝ) : ℂ) + Real.eulerMascheroniConstant -
        (Complex.digamma (x : ℂ) + Real.eulerMascheroniConstant) =
        Complex.digamma (1 - (x : ℂ)) - Complex.digamma (x : ℂ) := by
      push_cast; ring
    rw [hsub, href, add_sub_cancel_left, Complex.cot, Real.tan_eq_sin_div_cos]
    have hc : Complex.cos ((Real.pi : ℂ) * (x : ℂ)) = ((Real.cos (Real.pi * x) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Complex.ofReal_cos]
    have hs : Complex.sin ((Real.pi : ℂ) * (x : ℂ)) = ((Real.sin (Real.pi * x) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Complex.ofReal_sin]
    rw [hc, hs, Complex.ofReal_div, Complex.ofReal_div,
      div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv,
      mul_comm (((Real.sin (Real.pi * x) : ℝ) : ℂ)⁻¹)]
  rw [← hdiff.tsum_eq] at hval
  have heq_fun : (fun n : ℕ ↦
      (1 / ((n : ℂ) + 1) - 1 / (((1 - x : ℝ) : ℂ) + n)) -
      (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + n))) =
      fun k : ℕ ↦ ((1 / ((k : ℝ) + x) - 1 / ((k : ℝ) + 1 - x) : ℝ) : ℂ) := by
    ext k
    push_cast
    ring
  have hsumR : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + x) - 1 / ((k : ℝ) + 1 - x)) := by
    have hC : Summable (fun k : ℕ ↦
        ((1 / ((k : ℝ) + x) - 1 / ((k : ℝ) + 1 - x) : ℝ) : ℂ)) := by
      rw [← heq_fun]
      exact hs2.sub hs1
    exact Complex.summable_ofReal.mp hC
  have htsumR : ∑' k : ℕ, (1 / ((k : ℝ) + x) - 1 / ((k : ℝ) + 1 - x)) =
      Real.pi / Real.tan (Real.pi * x) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum]
    simpa only [heq_fun] using hval
  exact htsumR ▸ hsumR.hasSum

/-- Reciprocal-pair cotangent series: for `0 < x < 1` with `x ≠ 1 / 2`,
`∑' k : ℕ, 1 / ((k + x) * (k + 1 - x)) = π / ((1 - 2 * x) * tan (π * x))`. -/
theorem hasSum_reciprocal_pair_eq_cot {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hx_half : x ≠ 1 / 2) :
    HasSum (fun k : ℕ ↦ 1 / (((k : ℝ) + x) * ((k : ℝ) + 1 - x)))
      (Real.pi / ((1 - 2 * x) * Real.tan (Real.pi * x))) := by
  have hden : 1 - 2 * x ≠ 0 := by intro h; exact hx_half (by linarith)
  have hs := (hasSum_digamma_cot hx0 hx1).div_const (1 - 2 * x)
  have hval : (Real.pi / Real.tan (Real.pi * x)) / (1 - 2 * x) =
      Real.pi / ((1 - 2 * x) * Real.tan (Real.pi * x)) := by
    rw [div_div, mul_comm (Real.tan (Real.pi * x)) (1 - 2 * x)]
  rw [hval] at hs
  refine hs.congr_fun fun k ↦ ?_
  have hk1 : (k : ℝ) + x ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 1 - x ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1 : 1 / ((k : ℝ) + x) - 1 / ((k : ℝ) + 1 - x) =
      (1 - 2 * x) / (((k : ℝ) + x) * ((k : ℝ) + 1 - x)) := by
    field_simp [hk1, hk2]
    ring
  rw [h1, div_div, mul_comm (((k : ℝ) + x) * ((k : ℝ) + 1 - x)) (1 - 2 * x),
    div_mul_cancel_left₀ hden, one_div]

/-- Specialization at `x = 1 / 4`: `∑' k : ℕ, 1 / ((k + 1/4) * (k + 3/4)) = 2 * π`. -/
theorem hasSum_reciprocal_pair_one_fourth :
    HasSum (fun k : ℕ ↦ 1 / (((k : ℝ) + 1 / 4) * ((k : ℝ) + 3 / 4))) (2 * Real.pi) := by
  have h := hasSum_reciprocal_pair_eq_cot (x := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 2 * (1 / 4) = 1 / 2 by norm_num,
    show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.tan_pi_div_four] at h
  have hval : Real.pi / (1 / 2 * 1) = 2 * Real.pi := by ring
  rw [hval] at h
  refine h.congr_fun fun k ↦ ?_
  ring_nf

/-- Specialization at `x = 1 / 6`: `∑' k : ℕ, 1 / ((k + 1/6) * (k + 5/6)) = 3 * √3 * π / 2`. -/
theorem hasSum_reciprocal_pair_one_sixth :
    HasSum (fun k : ℕ ↦ 1 / (((k : ℝ) + 1 / 6) * ((k : ℝ) + 5 / 6)))
      (3 * Real.sqrt 3 * Real.pi / 2) := by
  have h := hasSum_reciprocal_pair_eq_cot (x := 1 / 6) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 2 * (1 / 6) = 2 / 3 by norm_num,
    show Real.pi * (1 / 6 : ℝ) = Real.pi / 6 by ring, Real.tan_pi_div_six] at h
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hval : Real.pi / (2 / 3 * (1 / Real.sqrt 3)) = 3 * Real.sqrt 3 * Real.pi / 2 := by
    field_simp [h3]
  rw [hval] at h
  refine h.congr_fun fun k ↦ ?_
  ring_nf

/-- Telescoping reciprocal shift series (`HasSum` form):
`∑' k : ℕ, (1 / (k + α) - 1 / (k + 1 + α)) = 1 / α` when `k + α ≠ 0` for all `k`. -/
theorem hasSum_reciprocal_telescope {α : ℝ} (hα : ∀ k : ℕ, (k : ℝ) + α ≠ 0) :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + α) - 1 / ((k : ℝ) + 1 + α)) (1 / α) := by
  let f : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + α) - 1 / ((k : ℝ) + 1 + α)
  have htele : ∀ n : ℕ, ∑ k ∈ Finset.range n, f k = 1 / α - 1 / ((n : ℝ) + α) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp only [f]
      push_cast
      ring
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖f k‖) := by
    have hinv2 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) ^ 2)) := by
      simp
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * |α| + 1)
    have hshift : Summable (fun m : ℕ ↦ ‖f (m + N)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        ((summable_nat_add_iff N).mpr (hinv2.mul_left 4))
      have hmN : (2 * |α| + 1 : ℝ) < ((m + N : ℕ) : ℝ) := by
        have : (N : ℝ) ≤ ((m + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N m
        linarith
      have hden1 : (((m + N : ℕ) : ℝ)) / 2 ≤ |((m + N : ℕ) : ℝ) + α| := by
        have h1 : |((m + N : ℕ) : ℝ)| - |α| ≤ |((m + N : ℕ) : ℝ) + α| := by
          have := abs_sub_abs_le_abs_sub (((m + N : ℕ) : ℝ)) (-α)
          simpa [sub_neg_eq_add, abs_neg] using this
        rw [abs_of_nonneg (Nat.cast_nonneg _)] at h1
        linarith
      have hden2 : (((m + N : ℕ) : ℝ)) / 2 ≤ |((m + N : ℕ) : ℝ) + 1 + α| := by
        have h1 : |((m + N : ℕ) : ℝ) + 1| - |α| ≤ |((m + N : ℕ) : ℝ) + 1 + α| := by
          have := abs_sub_abs_le_abs_sub (((m + N : ℕ) : ℝ) + 1) (-α)
          simpa [sub_neg_eq_add, abs_neg] using this
        rw [abs_of_nonneg (by positivity : 0 ≤ ((m + N : ℕ) : ℝ) + 1)] at h1
        linarith
      have h1 : ((m + N : ℕ) : ℝ) + α ≠ 0 := hα (m + N)
      have h2 : ((m + N : ℕ) : ℝ) + 1 + α ≠ 0 := by
        simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hα (m + N + 1)
      have heq : f (m + N) =
          1 / ((((m + N : ℕ) : ℝ) + α) * (((m + N : ℕ) : ℝ) + 1 + α)) := by
        dsimp only [f]
        field_simp [h1, h2]
        ring
      rw [Real.norm_eq_abs, heq, abs_div, abs_one, abs_mul]
      have hprod_ge : (((m + N : ℕ) : ℝ) ^ 2) / 4 ≤
          |((m + N : ℕ) : ℝ) + α| * |((m + N : ℕ) : ℝ) + 1 + α| := by
        calc
          (((m + N : ℕ) : ℝ) ^ 2) / 4 = (((m + N : ℕ) : ℝ) / 2) * (((m + N : ℕ) : ℝ) / 2) := by
            ring
          _ ≤ |((m + N : ℕ) : ℝ) + α| * |((m + N : ℕ) : ℝ) + 1 + α| :=
            mul_le_mul hden1 hden2 (by positivity) (by positivity)
      have hprod_pos : 0 < (((m + N : ℕ) : ℝ) ^ 2) / 4 := by
        have hN_pos : 0 < ((m + N : ℕ) : ℝ) := by linarith [abs_nonneg α]
        positivity
      calc
        1 / (|((m + N : ℕ) : ℝ) + α| * |((m + N : ℕ) : ℝ) + 1 + α|)
            ≤ 1 / ((((m + N : ℕ) : ℝ) ^ 2) / 4) := one_div_le_one_div_of_le hprod_pos hprod_ge
        _ = 4 * (1 / ((m + N : ℕ) : ℝ) ^ 2) := by ring
    exact (summable_nat_add_iff N).mp hshift
  refine (hasSum_iff_tendsto_nat_of_summable_norm hnorm_sum).mpr ?_
  have hlim : Tendsto (fun n : ℕ ↦ 1 / α - 1 / ((n : ℝ) + α)) atTop (𝓝 (1 / α - 0)) := by
    refine tendsto_const_nhds.sub ?_
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  simpa [htele] using hlim

/-- Master rational/cotangent quad series for `0 < x < 1`, `x ≠ 1 / 2`:
`∑' k : ℕ, 1 / ((k + x) * (k + 1 + x) * (k - x) * (k + 1 - x)) =`
`-π / (x * (1 - 4 * x ^ 2) * tan (π * x))`. -/
theorem hasSum_reciprocal_quad_eq_cot {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hx_half : x ≠ 1 / 2) :
    HasSum
      (fun k : ℕ ↦
        1 / (((k : ℝ) + x) * ((k : ℝ) + 1 + x) * ((k : ℝ) - x) * ((k : ℝ) + 1 - x)))
      (-Real.pi / (x * (1 - 4 * x ^ 2) * Real.tan (Real.pi * x))) := by
  have hx_ne : ∀ k : ℕ, (k : ℝ) + x ≠ 0 := fun k ↦ by positivity
  have hmx_ne : ∀ k : ℕ, (k : ℝ) - x ≠ 0 := by
    intro k hk
    rcases k with _ | k
    · simp only [Nat.cast_zero, zero_sub, neg_eq_zero] at hk
      linarith
    · push_cast at hk
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
  have h1mx_ne : ∀ k : ℕ, (k : ℝ) + 1 - x ≠ 0 := fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1px_ne : ∀ k : ℕ, (k : ℝ) + 1 + x ≠ 0 := fun k ↦ by positivity
  have hs_pair := hasSum_reciprocal_pair_eq_cot hx0 hx1 hx_half
  have hs_cot := hasSum_digamma_cot hx0 hx1
  have hs_tx := hasSum_reciprocal_telescope hx_ne
  have hs_tmx := hasSum_reciprocal_telescope (α := -x) (fun k ↦ by
    simpa [sub_eq_add_neg] using hmx_ne k)
  have h12x : 1 - 2 * x ≠ 0 := by intro h; exact hx_half (by linarith)
  have hp2x : 1 + 2 * x ≠ 0 := by positivity
  have h14x : 1 - 4 * x ^ 2 ≠ 0 := by
    have : 1 - 4 * x ^ 2 = (1 - 2 * x) * (1 + 2 * x) := by ring
    rw [this]; exact mul_ne_zero h12x hp2x
  have htan : Real.tan (Real.pi * x) ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos]
    have hsin : Real.sin (Real.pi * x) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0)
        (mul_lt_of_lt_one_right Real.pi_pos hx1)).ne'
    intro hdiv
    rcases div_eq_zero_iff.mp hdiv with hs0 | hc0
    · exact hsin hs0
    · obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hc0
      have hk_eq : (2 * (k : ℝ) + 1) / 2 = x := by
        have : Real.pi * ((2 * (k : ℝ) + 1) / 2) = Real.pi * x := by linarith [hk]
        exact mul_left_cancel₀ Real.pi_ne_zero this
      have h1' : (0 : ℤ) < 2 * k + 1 := by exact_mod_cast (by linarith : (0 : ℝ) < 2 * (k : ℝ) + 1)
      have h2' : 2 * k + 1 < 2 := by exact_mod_cast (by linarith : (2 * (k : ℝ) + 1) < 2)
      have hk0 : k = 0 := by omega
      subst hk0
      exact hx_half (by linarith [hk_eq])
  have hs_opp : HasSum (fun k : ℕ ↦ 1 / (((k : ℝ) - x) * ((k : ℝ) + 1 + x)))
      (-Real.pi / ((1 + 2 * x) * Real.tan (Real.pi * x))) := by
    have hcomb := ((hs_tmx.sub hs_cot).add hs_tx).div_const (1 + 2 * x)
    have hval : (1 / -x - Real.pi / Real.tan (Real.pi * x) + 1 / x) / (1 + 2 * x) =
        -Real.pi / ((1 + 2 * x) * Real.tan (Real.pi * x)) := by
      field_simp [hx0.ne', hp2x, htan]
      ring
    rw [hval] at hcomb
    refine hcomb.congr_fun fun k ↦ ?_
    have hk1 := hmx_ne k
    have hk2 := h1px_ne k
    have hk3 := hx_ne k
    have hk4 := h1mx_ne k
    have hkk : (k : ℝ) + 1 + -x = (k : ℝ) + 1 - x := by ring
    have hkk' : (k : ℝ) + -x = (k : ℝ) - x := by ring
    rw [hkk, hkk']
    field_simp [hk1, hk2, hk3, hk4, hp2x]
    ring
  have hfin := (hs_opp.sub hs_pair).div_const (2 * x)
  have hval_fin : (-Real.pi / ((1 + 2 * x) * Real.tan (Real.pi * x)) -
      Real.pi / ((1 - 2 * x) * Real.tan (Real.pi * x))) / (2 * x) =
      -Real.pi / (x * (1 - 4 * x ^ 2) * Real.tan (Real.pi * x)) := by
    have h14' : (1 - 4 * x ^ 2) = (1 - 2 * x) * (1 + 2 * x) := by ring
    rw [h14']
    field_simp [hx0.ne', hp2x, h12x, htan]
    ring
  rw [hval_fin] at hfin
  refine hfin.congr_fun fun k ↦ ?_
  have hk1 := hx_ne k
  have hk2 := h1px_ne k
  have hk3 := hmx_ne k
  have hk4 := h1mx_ne k
  field_simp [hk1, hk2, hk3, hk4, hx0.ne']
  ring

/-- Quad series specialization at `x = 1 / 6`:
`∑' k : ℕ, 1 / ((k + 1/6) * (k + 7/6) * (k - 1/6) * (k + 5/6)) = -27 * √3 * π / 4`. -/
theorem hasSum_reciprocal_quad_one_sixth :
    HasSum
      (fun k : ℕ ↦
        1 / (((k : ℝ) + 1 / 6) * ((k : ℝ) + 7 / 6) * ((k : ℝ) - 1 / 6) * ((k : ℝ) + 5 / 6)))
      (-27 * Real.sqrt 3 * Real.pi / 4) := by
  have h := hasSum_reciprocal_quad_eq_cot (x := 1 / 6) (by norm_num) (by norm_num) (by norm_num)
  rw [show Real.pi * (1 / 6 : ℝ) = Real.pi / 6 by ring, Real.tan_pi_div_six] at h
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hval : -Real.pi / (1 / 6 * (1 - 4 * (1 / 6 : ℝ) ^ 2) * (1 / Real.sqrt 3)) =
      -27 * Real.sqrt 3 * Real.pi / 4 := by
    field_simp [h3]
    ring
  rw [hval] at h
  refine h.congr_fun fun k ↦ ?_
  ring_nf

/-- Quad series specialization at `x = 1 / 4`:
`∑' k : ℕ, 1 / ((k + 1/4) * (k + 5/4) * (k - 1/4) * (k + 3/4)) = -16 * π / 3`. -/
theorem hasSum_reciprocal_quad_one_fourth :
    HasSum
      (fun k : ℕ ↦
        1 / (((k : ℝ) + 1 / 4) * ((k : ℝ) + 5 / 4) * ((k : ℝ) - 1 / 4) * ((k : ℝ) + 3 / 4)))
      (-16 * Real.pi / 3) := by
  have h := hasSum_reciprocal_quad_eq_cot (x := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.tan_pi_div_four] at h
  have hval : -Real.pi / (1 / 4 * (1 - 4 * (1 / 4 : ℝ) ^ 2) * 1) = -16 * Real.pi / 3 := by
    norm_num; ring
  rw [hval] at h
  refine h.congr_fun fun k ↦ ?_
  ring_nf

/-- Shifted Basel series `∑' k : ℕ, 1 / (k + 1) ^ 2 = π ^ 2 / 6`. -/
theorem hasSum_zeta_two_shifted :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  have h := hasSum_zeta_two
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero, sub_zero] at h
  refine h.congr_fun fun k ↦ ?_
  push_cast
  ring

/-- Paired alternating harmonic series (`log 2`):
`∑' k : ℕ, 1 / ((2 * k + 1) * (2 * k + 2)) = log 2`. -/
theorem hasSum_alternatingHarmonic_paired :
    HasSum (fun k : ℕ ↦ 1 / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2))) (Real.log 2) := by
  let f : ℕ → ℝ → ℝ := fun k t ↦ t ^ (2 * k) * (1 - t)
  have hnorm : Summable (fun k : ℕ ↦ 1 / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      hasSum_zeta_two_shifted.summable
    have h1 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpos : (0 : ℝ) < ((k : ℝ) + 1) * ((k : ℝ) + 1) := by positivity
    rw [sq]
    exact one_div_le_one_div_of_le hpos (mul_le_mul h1 h2 (by positivity) (by positivity))
  have hofReal : ∑' k : ℕ, ENNReal.ofReal (1 / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2))) =
      ENNReal.ofReal (Real.log 2) := by
    have hterm : ∀ k : ℕ,
        ENNReal.ofReal (1 / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2))) =
          ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f k t) := by
      intro k
      have hint : ∫ t in (0 : ℝ)..1, f k t =
          1 / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2)) := by
        have hf_sub : (fun t : ℝ ↦ f k t) = fun t ↦ t ^ (2 * k) - t ^ (2 * k + 1) := by
          ext t; dsimp only [f]; rw [pow_succ]; ring
        rw [hf_sub, intervalIntegral.integral_sub
          ((continuous_pow (2 * k)).intervalIntegrable 0 1)
          ((continuous_pow (2 * k + 1)).intervalIntegrable 0 1),
          integral_pow, integral_pow]
        simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          not_false_eq_true, zero_pow, sub_zero, Nat.mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
        have hzero0 : (0 : ℝ) ^ (2 * k + 1) = 0 := zero_pow (by omega)
        have hzero1 : (0 : ℝ) ^ (2 * k + 1 + 1) = 0 := zero_pow (by omega)
        push_cast
        have h21 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
        have h22 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
        field_simp [h21, h22]
        ring
      have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] f k := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        dsimp only [f]
        exact mul_nonneg (pow_nonneg ht.1.le _) (sub_nonneg.mpr ht.2.le)
      have hf_cont : Continuous (f k) :=
        (continuous_pow (2 * k)).mul (continuous_const.sub continuous_id)
      have hf_int : IntegrableOn (f k) (Set.Ioo (0 : ℝ) 1) :=
        hf_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      rw [← hint, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_int hnonneg]
    simp_rw [hterm]
    have hmeas : ∀ k : ℕ,
        AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal (f k t))
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun k ↦
      ((continuous_pow (2 * k)).mul
        (continuous_const.sub continuous_id)).measurable.ennreal_ofReal.aemeasurable
    rw [← lintegral_tsum hmeas]
    have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∑' k : ℕ, ENNReal.ofReal (f k t)) = ENNReal.ofReal (1 / (1 + t)) := by
      intro t ht
      have hgeom : HasSum (fun k : ℕ ↦ f k t) (1 / (1 + t)) := by
        have ht2 : t ^ 2 < 1 := by
          rw [sq_lt_one_iff_abs_lt_one, abs_of_pos ht.1]
          exact ht.2
        have hg := (hasSum_geometric_of_lt_one (sq_nonneg t) ht2).mul_right (1 - t)
        have hval : (1 - t ^ 2)⁻¹ * (1 - t) = 1 / (1 + t) := by
          have hm : 1 - t ≠ 0 := by linarith [ht.2]
          have hp : 1 + t ≠ 0 := by linarith [ht.1]
          field_simp [hm, hp]
          ring
        rw [hval] at hg
        refine hg.congr_fun fun k ↦ ?_
        dsimp only [f]
        rw [← pow_mul]
      have hnn : ∀ k : ℕ, 0 ≤ f k t := fun k ↦
        mul_nonneg (pow_nonneg ht.1.le _) (sub_nonneg.mpr ht.2.le)
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn hgeom.summable, hgeom.tsum_eq]
    have hlhs_eq : ∫⁻ t in Set.Ioo (0 : ℝ) 1, (∑' k : ℕ, ENNReal.ofReal (f k t)) =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (1 + t)) :=
      setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ hpt t ht
    rw [hlhs_eq]
    have hint_log : ∫ t in (0 : ℝ)..1, 1 / (1 + t) = Real.log 2 := by
      have hc : ContinuousOn (fun t : ℝ ↦ 1 / (1 + t)) (Set.uIcc 0 1) := by
        refine continuousOn_const.div (continuousOn_const.add continuousOn_id) fun t ht ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at ht
        linarith [ht.1]
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + t)) t := by
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hpos : 1 + t ≠ 0 := by linarith [ht.1]
        simpa [one_div] using ((hasDerivAt_id t).const_add 1).log hpos
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
      norm_num
    have hcont : IntegrableOn (fun t : ℝ ↦ 1 / (1 + t)) (Set.Ioo (0 : ℝ) 1) := by
      have hc : ContinuousOn (fun t : ℝ ↦ 1 / (1 + t)) (Set.Icc 0 1) :=
        continuousOn_const.div (continuousOn_const.add continuousOn_id) fun t ht ↦ by
          linarith [ht.1]
      exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hnn_log : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun t : ℝ ↦ 1 / (1 + t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht0 : 0 ≤ t := ht.1.le
      positivity
    rw [← hint_log, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hcont hnn_log]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hnorm] at hofReal
  have htsum_eq : ∑' k : ℕ, 1 / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2)) = Real.log 2 :=
    (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ ↦ by positivity)
      (Real.log_nonneg (by norm_num))).mp hofReal
  exact htsum_eq ▸ hnorm.hasSum

private lemma one_div_two_mul_add_one_sq (k : ℕ) :
    (1 : ℝ) / ((k : ℝ) + 1 / 2) ^ 2 = 4 * ((1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  have hne : ((k : ℝ) + 1 / 2) ≠ 0 := by positivity
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  field_simp [h4, hne]
  ring

private lemma summable_one_div_sq_even :
    Summable (fun m : ℕ ↦ (1 : ℝ) / ((2 * m : ℕ) : ℝ) ^ 2) := by
  refine hasSum_zeta_two.summable.comp_injective fun a b h ↦ by omega

private lemma summable_one_div_sq_odd :
    Summable (fun m : ℕ ↦ (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2) := by
  refine hasSum_zeta_two.summable.comp_injective fun a b h ↦ by omega

/-- Half-shifted Basel series `∑' k : ℕ, 1 / (k + 1 / 2) ^ 2 = π ^ 2 / 2`. -/
theorem hasSum_zeta_two_half_shifted :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1 / 2) ^ 2) (Real.pi ^ 2 / 2) := by
  have hev := summable_one_div_sq_even
  have hod := summable_one_div_sq_odd
  have heq_ev : (∑' m : ℕ, (1 : ℝ) / ((2 * m : ℕ) : ℝ) ^ 2) = Real.pi ^ 2 / 24 := by
    have h1 : (fun m : ℕ ↦ (1 : ℝ) / ((2 * m : ℕ) : ℝ) ^ 2) =
        fun m : ℕ ↦ (1 / 4 : ℝ) * ((1 : ℝ) / (m : ℝ) ^ 2) := by
      ext m
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow, div_mul_eq_div_mul_one_div,
        show (2 : ℝ) ^ 2 = 4 by norm_num, mul_comm ((1 : ℝ) / 4)]
    rw [h1, tsum_mul_left, hasSum_zeta_two.tsum_eq]
    ring
  have hsplit := tsum_even_add_odd (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) hev hod
  change (∑' m : ℕ, (1 : ℝ) / ((2 * m : ℕ) : ℝ) ^ 2) +
      (∑' m : ℕ, (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2) =
      ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 at hsplit
  rw [heq_ev, hasSum_zeta_two.tsum_eq] at hsplit
  have htsum_odd : ∑' m : ℕ, (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 8 := by
    linarith
  have hod_4 : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1 / 2) ^ 2) :=
    (hod.mul_left 4).congr fun k ↦ (one_div_two_mul_add_one_sq k).symm
  have htsum_4 : ∑' k : ℕ, 1 / ((k : ℝ) + 1 / 2) ^ 2 = Real.pi ^ 2 / 2 := by
    rw [funext one_div_two_mul_add_one_sq, tsum_mul_left, htsum_odd]
    ring
  exact htsum_4 ▸ hod_4.hasSum

/-- Alternating Basel series (`η(2) = π ^ 2 / 12`):
`∑' k : ℕ, (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2 = π ^ 2 / 12`. -/
theorem hasSum_zeta_two_alternating :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 12) := by
  let f : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2
  have hnorm : Summable (fun k : ℕ ↦ ‖f k‖) := by
    refine hasSum_zeta_two_shifted.summable.congr fun k ↦ ?_
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_nonneg (sq_nonneg _)]
  have hf_sum : Summable f := hnorm.of_norm
  have hev_eq : (fun m : ℕ ↦ f (2 * m)) = fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1 / 2) ^ 2 / 4 := by
    ext m
    dsimp only [f]
    rw [pow_mul, neg_one_sq, one_pow, Nat.cast_mul, Nat.cast_ofNat]
    have h4 : (4 : ℝ) ≠ 0 := by norm_num
    have hne : (m : ℝ) + 1 / 2 ≠ 0 := by positivity
    field_simp [h4, hne]
    ring
  have hod_eq : (fun m : ℕ ↦ f (2 * m + 1)) = fun m : ℕ ↦ -(1 / ((m : ℝ) + 1) ^ 2 / 4) := by
    ext m
    dsimp only [f]
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    have h4 : (4 : ℝ) ≠ 0 := by norm_num
    have hne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h4, hne]
    ring
  have hev_s : Summable (fun m : ℕ ↦ f (2 * m)) := by
    rw [hev_eq]
    exact (hasSum_zeta_two_half_shifted.div_const 4).summable
  have hod_s : Summable (fun m : ℕ ↦ f (2 * m + 1)) := by
    rw [hod_eq]
    exact (hasSum_zeta_two_shifted.div_const 4).neg.summable
  have hsplit := tsum_even_add_odd (f := f) hev_s hod_s
  rw [hev_eq, hod_eq, (hasSum_zeta_two_half_shifted.div_const 4).tsum_eq,
    (hasSum_zeta_two_shifted.div_const 4).neg.tsum_eq] at hsplit
  have hts : ∑' k : ℕ, f k = Real.pi ^ 2 / 12 := by linarith
  exact hts ▸ hf_sum.hasSum

end Papers.arxiv_2505_14392

end

