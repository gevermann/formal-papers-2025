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

public import Papers.arxiv_2503_09004.PeriodAnnulus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Period-Annulus Integrals `I_{i, j}(h)` and Abelian Integral `I(h)`

This module defines the counterclockwise period-annulus line integrals
`I_{i, j}(h) = ∮_{Γ_h} (x - 1) x^{i - 3} y^j dx` and the Abelian integral
`I(h) = (1/2) ∑_{i=0}^n a_i I_{i, 1}(h)` from `(1.8)` of Jihua Yang and Qipeng Zhang
(`arXiv:2503.09004`), and proves:

1. Vanishing of even-`y` integrals `I_{i, 2j}(h) = 0`.
2. Reduction of odd-`y` integrals `I_{i, 2m+1}(h)` to `[u(h), 1 / u(h)]` via the upper branch
   `y₊(h, t)`, and the simplified formula for `I_{i, 1}(h)`.
3. Reflection symmetry `I_{2 - i, 1}(h) = I_{i, 1}(h)` under `t ↦ t⁻¹`.
4. Smoothness of the polar parameterization `(polarPoint θ h)` and Green / periodic integration by
   parts formula `(2.2)` for `∮_{Γ_h} (x - 1)² x^i y^j dy`.

## Main declarations

* `upperBranchY`, `periodIntegral`, `abelianIntegral`, `periodIntegralDy`
* `periodIntegral_even_eq_zero`, `periodIntegral_odd_eq_upperBranch`, `periodIntegral_one_eq`,
  `periodIntegral_one_symm`, `periodIntegralDy_eq`

## Source correspondence

* `main.tex`: Equation `(1.8)`, Section 2 (`I_{i,j}`, `(2.2)`).

## Formalization Notes

None for the definitions and reduction identities in this module.
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2503_09004

section PeriodIntegrals

/-- Upper branch `y₊(h, t) = √(-t⁴ + (16h + 2)t² - 1) / (2(t + 1))` on `x = -t`,
`t ∈ [u, 1/u]`. -/
def upperBranchY (h t : ℝ) : ℝ :=
  Real.sqrt (radicand h t) / (2 * (t + 1))

lemma upperBranchY_def (h t : ℝ) :
    upperBranchY h t = Real.sqrt (radicand h t) / (2 * (t + 1)) := by
  rw [upperBranchY]

lemma firstIntegralH_neg_upperBranchY {h t : ℝ} (hh : 0 < h)
    (ht : t ∈ Icc (uOfH h) (uOfH h)⁻¹) :
    firstIntegralH (-t) (upperBranchY h t) = h := by
  have hu := uOfH_pos hh
  have ht_pos : 0 < t := hu.trans_le ht.1
  have ht1_pos : 0 < t + 1 := by linarith
  have hrad := radicand_nonneg_on hh ht
  rw [firstIntegralH_eq_div (neg_ne_zero.mpr ht_pos.ne'), upperBranchY_def]
  have hsq : Real.sqrt (radicand h t) ^ 2 = radicand h t := Real.sq_sqrt hrad
  field_simp [ht_pos.ne', ht1_pos.ne']
  rw [hsq, radicand_def]
  ring

/-- Counterclockwise period-annulus line integral `I_{i, j}(h) = ∮_{Γ_h} (x - 1) x^{i - 3} y^j dx`
defined along the counterclockwise polar parameterization `polarPoint θ h` for `θ ∈ [0, 2π]`. -/
def periodIntegral (i : ℤ) (j : ℕ) (h : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π),
    ((polarPoint θ h).1 - 1) * (polarPoint θ h).1 ^ (i - 3) * (polarPoint θ h).2 ^ j *
      deriv (fun α ↦ (polarPoint α h).1) θ

lemma periodIntegral_def (i : ℤ) (j : ℕ) (h : ℝ) :
    periodIntegral i j h =
      ∫ θ in (0 : ℝ)..(2 * π),
        ((polarPoint θ h).1 - 1) * (polarPoint θ h).1 ^ (i - 3) * (polarPoint θ h).2 ^ j *
          deriv (fun α ↦ (polarPoint α h).1) θ := by
  rw [periodIntegral]

/-- Counterclockwise contour `dy`-integral `∮_{Γ_h} (x - 1)² x^i y^j dy` appearing in `(2.2)`. -/
def periodIntegralDy (i : ℤ) (j : ℕ) (h : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π),
    ((polarPoint θ h).1 - 1) ^ 2 * (polarPoint θ h).1 ^ i * (polarPoint θ h).2 ^ j *
      deriv (fun α ↦ (polarPoint α h).2) θ

lemma periodIntegralDy_def (i : ℤ) (j : ℕ) (h : ℝ) :
    periodIntegralDy i j h =
      ∫ θ in (0 : ℝ)..(2 * π),
        ((polarPoint θ h).1 - 1) ^ 2 * (polarPoint θ h).1 ^ i * (polarPoint θ h).2 ^ j *
          deriv (fun α ↦ (polarPoint α h).2) θ := by
  rw [periodIntegralDy]

/-- Abelian integral `I(h) = (1/2) ∑_{i=0}^n a_i I_{i, 1}(h)` from `(1.8)`. -/
def abelianIntegral (a : ℕ → ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i ∈ Finset.range (n + 1), a i * periodIntegral (i : ℤ) 1 h

lemma abelianIntegral_def (a : ℕ → ℝ) (n : ℕ) (h : ℝ) :
    abelianIntegral a n h =
      (1 / 2 : ℝ) * ∑ i ∈ Finset.range (n + 1), a i * periodIntegral (i : ℤ) 1 h := by
  rw [abelianIntegral]

private lemma polarRadius_hasDerivAt_ex {h : ℝ} (hh : 0 < h) (θ : ℝ) :
    HasDerivAt (polarRadius · h)
      (-(2 * Real.sqrt h *
          (2 * Real.sqrt h * (-Real.sin θ) +
            4 * h * Real.cos θ * (-Real.sin θ) /
              Real.sqrt (1 + 4 * h * Real.cos θ ^ 2))) /
        (2 * Real.sqrt h * Real.cos θ + 1 + Real.sqrt (1 + 4 * h * Real.cos θ ^ 2)) ^ 2) θ := by
  have hd := polarDenom_pos hh (θ := θ)
  have hrad : 0 < 1 + 4 * h * Real.cos θ ^ 2 := by positivity
  have hcos := Real.hasDerivAt_cos θ
  have hsq : HasDerivAt (fun α ↦ 1 + 4 * h * Real.cos α ^ 2)
      (4 * h * (2 * Real.cos θ * (-Real.sin θ))) θ :=
    (((hcos.pow 2).const_mul (4 * h)).const_add 1).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun α ↦ Real.sqrt (1 + 4 * h * Real.cos α ^ 2))
      (4 * h * Real.cos θ * (-Real.sin θ) / Real.sqrt (1 + 4 * h * Real.cos θ ^ 2)) θ :=
    (HasDerivAt.sqrt hsq hrad.ne').congr_deriv (by ring)
  have hden : HasDerivAt (fun α ↦ 2 * Real.sqrt h * Real.cos α + 1 +
      Real.sqrt (1 + 4 * h * Real.cos α ^ 2))
      (2 * Real.sqrt h * (-Real.sin θ) +
        4 * h * Real.cos θ * (-Real.sin θ) / Real.sqrt (1 + 4 * h * Real.cos θ ^ 2)) θ :=
    ((hcos.const_mul (2 * Real.sqrt h)).add_const 1).add hsqrt
  have heq : (fun α ↦ polarRadius α h) = fun α ↦ 2 * Real.sqrt h /
      (2 * Real.sqrt h * Real.cos α + 1 + Real.sqrt (1 + 4 * h * Real.cos α ^ 2)) := by
    ext α; exact polarRadius_def α h
  rw [heq]
  exact ((hasDerivAt_const θ (2 * Real.sqrt h)).div hden hd.ne').congr_deriv (by ring)

lemma continuous_polarRadius {h : ℝ} (hh : 0 < h) : Continuous (polarRadius · h) := by
  rw [show (polarRadius · h) = fun θ ↦ 2 * Real.sqrt h /
      (2 * Real.sqrt h * Real.cos θ + 1 + Real.sqrt (1 + 4 * h * Real.cos θ ^ 2)) from
    funext fun θ ↦ polarRadius_def θ h]
  exact continuous_const.div (by fun_prop) fun θ ↦ (polarDenom_pos hh).ne'

lemma continuous_polarPoint_fst {h : ℝ} (hh : 0 < h) :
    Continuous fun θ ↦ (polarPoint θ h).1 := by
  rw [show (fun θ ↦ (polarPoint θ h).1) = fun θ ↦ -1 + 2 * polarRadius θ h * Real.cos θ from
    funext fun θ ↦ congrArg Prod.fst (polarPoint_def θ h)]
  exact continuous_const.add
    ((continuous_const.mul (continuous_polarRadius hh)).mul Real.continuous_cos)

lemma continuous_polarPoint_snd {h : ℝ} (hh : 0 < h) :
    Continuous fun θ ↦ (polarPoint θ h).2 := by
  rw [show (fun θ ↦ (polarPoint θ h).2) = fun θ ↦ polarRadius θ h * Real.sin θ from
    funext fun θ ↦ congrArg Prod.snd (polarPoint_def θ h)]
  exact (continuous_polarRadius hh).mul Real.continuous_sin

lemma polarPoint_fst_hasDerivAt {h : ℝ} (hh : 0 < h) (θ : ℝ) :
    DifferentiableAt ℝ (fun α ↦ (polarPoint α h).1) θ := by
  have hr := polarRadius_hasDerivAt_ex hh θ
  have hcos := Real.hasDerivAt_cos θ
  have heq : (fun α ↦ (polarPoint α h).1) = fun α ↦ -1 + 2 * polarRadius α h * Real.cos α := by
    ext α; simp [polarPoint_def]
  rw [heq]
  exact (((hr.const_mul 2).mul hcos).const_add (-1 : ℝ)).differentiableAt

lemma polarPoint_snd_hasDerivAt {h : ℝ} (hh : 0 < h) (θ : ℝ) :
    DifferentiableAt ℝ (fun α ↦ (polarPoint α h).2) θ := by
  have hr := polarRadius_hasDerivAt_ex hh θ
  have hsin := Real.hasDerivAt_sin θ
  have heq : (fun α ↦ (polarPoint α h).2) = fun α ↦ polarRadius α h * Real.sin α := by
    ext α; simp [polarPoint_def]
  rw [heq]
  exact (hr.mul hsin).differentiableAt

lemma continuous_deriv_polarPoint_fst {h : ℝ} (hh : 0 < h) :
    Continuous fun θ ↦ deriv (fun α ↦ (polarPoint α h).1) θ := by
  have hden_pos : ∀ θ, 0 < 2 * Real.sqrt h * Real.cos θ + 1 +
      Real.sqrt (1 + 4 * h * Real.cos θ ^ 2) := fun θ ↦ polarDenom_pos hh
  have hrad_pos : ∀ θ, 0 < 1 + 4 * h * Real.cos θ ^ 2 := fun θ ↦ by positivity
  let r' : ℝ → ℝ := fun θ ↦
    -(2 * Real.sqrt h *
        (2 * Real.sqrt h * (-Real.sin θ) +
          4 * h * Real.cos θ * (-Real.sin θ) / Real.sqrt (1 + 4 * h * Real.cos θ ^ 2))) /
      (2 * Real.sqrt h * Real.cos θ + 1 + Real.sqrt (1 + 4 * h * Real.cos θ ^ 2)) ^ 2
  have hr'_cont : Continuous r' := by
    refine Continuous.div (Continuous.neg (continuous_const.mul (Continuous.add (by fun_prop)
      (Continuous.div (by fun_prop) (by fun_prop)
        fun θ ↦ (Real.sqrt_pos.mpr (hrad_pos θ)).ne'))))
      (by fun_prop) fun θ ↦ pow_ne_zero 2 (hden_pos θ).ne'
  have heq : (fun θ ↦ deriv (fun α ↦ (polarPoint α h).1) θ) =
      fun θ ↦ 2 * r' θ * Real.cos θ + 2 * polarRadius θ h * (-Real.sin θ) := by
    ext θ
    have hd : HasDerivAt (fun α ↦ (polarPoint α h).1)
        (2 * r' θ * Real.cos θ + 2 * polarRadius θ h * (-Real.sin θ)) θ := by
      have hfn : (fun α ↦ (polarPoint α h).1) = fun α ↦ -1 + 2 * polarRadius α h * Real.cos α := by
        ext α; simp [polarPoint_def]
      rw [hfn]
      exact ((((polarRadius_hasDerivAt_ex hh θ).const_mul 2).mul
        (Real.hasDerivAt_cos θ)).const_add (-1 : ℝ)).congr_deriv (by dsimp only [r'])
    exact hd.deriv
  rw [heq]
  exact ((continuous_const.mul hr'_cont).mul Real.continuous_cos).add
    ((continuous_const.mul (continuous_polarRadius hh)).mul Real.continuous_sin.neg)

lemma continuous_deriv_polarPoint_snd {h : ℝ} (hh : 0 < h) :
    Continuous fun θ ↦ deriv (fun α ↦ (polarPoint α h).2) θ := by
  have hden_pos : ∀ θ, 0 < 2 * Real.sqrt h * Real.cos θ + 1 +
      Real.sqrt (1 + 4 * h * Real.cos θ ^ 2) := fun θ ↦ polarDenom_pos hh
  have hrad_pos : ∀ θ, 0 < 1 + 4 * h * Real.cos θ ^ 2 := fun θ ↦ by positivity
  let r' : ℝ → ℝ := fun θ ↦
    -(2 * Real.sqrt h *
        (2 * Real.sqrt h * (-Real.sin θ) +
          4 * h * Real.cos θ * (-Real.sin θ) / Real.sqrt (1 + 4 * h * Real.cos θ ^ 2))) /
      (2 * Real.sqrt h * Real.cos θ + 1 + Real.sqrt (1 + 4 * h * Real.cos θ ^ 2)) ^ 2
  have hr'_cont : Continuous r' := by
    refine Continuous.div (Continuous.neg (continuous_const.mul (Continuous.add (by fun_prop)
      (Continuous.div (by fun_prop) (by fun_prop)
        fun θ ↦ (Real.sqrt_pos.mpr (hrad_pos θ)).ne'))))
      (by fun_prop) fun θ ↦ pow_ne_zero 2 (hden_pos θ).ne'
  have heq : (fun θ ↦ deriv (fun α ↦ (polarPoint α h).2) θ) =
      fun θ ↦ r' θ * Real.sin θ + polarRadius θ h * Real.cos θ := by
    ext θ
    have hd : HasDerivAt (fun α ↦ (polarPoint α h).2)
        (r' θ * Real.sin θ + polarRadius θ h * Real.cos θ) θ := by
      have hfn : (fun α ↦ (polarPoint α h).2) = fun α ↦ polarRadius α h * Real.sin α := by
        ext α; simp [polarPoint_def]
      rw [hfn]
      exact ((polarRadius_hasDerivAt_ex hh θ).mul (Real.hasDerivAt_sin θ)).congr_deriv
        (by dsimp only [r'])
    exact hd.deriv
  rw [heq]
  exact (hr'_cont.mul Real.continuous_sin).add
    ((continuous_polarRadius hh).mul Real.continuous_cos)

lemma deriv_polarPoint_fst_two_pi_sub {h : ℝ} (hh : 0 < h) (θ : ℝ) :
    deriv (fun α ↦ (polarPoint α h).1) (2 * π - θ) = -deriv (fun α ↦ (polarPoint α h).1) θ := by
  have heq : (fun α ↦ (polarPoint (2 * π - α) h).1) = fun α ↦ (polarPoint α h).1 := by
    ext α
    have hpt := polarPoint_two_pi_sub α h
    simpa only [Prod.fst] using congrArg Prod.fst hpt
  have hcomp : HasDerivAt (fun α ↦ (polarPoint (2 * π - α) h).1)
      (deriv (fun α ↦ (polarPoint α h).1) (2 * π - θ) * (-1)) θ := by
    have hc : HasDerivAt (fun α ↦ 2 * π - α) (-1) θ :=
      ((hasDerivAt_id' θ).const_sub (2 * π)).congr_deriv (by ring)
    exact (polarPoint_fst_hasDerivAt hh (2 * π - θ)).hasDerivAt.comp θ hc
  rw [heq] at hcomp
  have hself := (polarPoint_fst_hasDerivAt hh θ).hasDerivAt
  linarith [hcomp.unique hself]

/-- **Even-`y` period integrals vanish identically**: `I_{i, 2j}(h) = 0` (`main.tex:120`). -/
theorem periodIntegral_even_eq_zero (i : ℤ) (j : ℕ) {h : ℝ} (hh : 0 < h) :
    periodIntegral i (2 * j) h = 0 := by
  rw [periodIntegral_def]
  set F : ℝ → ℝ := fun θ ↦
    ((polarPoint θ h).1 - 1) * (polarPoint θ h).1 ^ (i - 3) * (polarPoint θ h).2 ^ (2 * j) *
      deriv (fun α ↦ (polarPoint α h).1) θ
  have hc_1 := continuous_polarPoint_fst hh
  have hc_2 := continuous_polarPoint_snd hh
  have hcont : Continuous F :=
    (((hc_1.sub continuous_const).mul
      (hc_1.zpow₀ (i - 3) fun θ ↦ Or.inl (polarPoint_fst_neg hh).ne)).mul
      (hc_2.pow (2 * j))).mul (continuous_deriv_polarPoint_fst hh)
  have hsym : ∀ θ, F (2 * π - θ) = -F θ := fun θ ↦ by
    dsimp only [F]
    have hpt := polarPoint_two_pi_sub θ h
    have h1 : (polarPoint (2 * π - θ) h).1 = (polarPoint θ h).1 :=
      by simpa only [Prod.fst] using congrArg Prod.fst hpt
    have h2 : (polarPoint (2 * π - θ) h).2 = -(polarPoint θ h).2 :=
      by simpa only [Prod.snd] using congrArg Prod.snd hpt
    rw [h1, h2, deriv_polarPoint_fst_two_pi_sub hh θ, pow_mul, neg_sq, ← pow_mul]
    ring
  have hsplit : (∫ θ in (0 : ℝ)..(2 * π), F θ) =
      (∫ θ in (0 : ℝ)..π, F θ) + ∫ θ in π..(2 * π), F θ := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 π) (hcont.intervalIntegrable π (2 * π))]
  have hsub : (∫ θ in π..(2 * π), F θ) = - ∫ θ in (0 : ℝ)..π, F θ := by
    have hc := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := π) F (2 * π)
    rw [sub_zero, show 2 * π - π = π by ring] at hc
    rw [← hc]
    simp only [hsym, intervalIntegral.integral_neg]
  linarith

private lemma polarPoint_snd_eq_upperBranch {h θ : ℝ} (hh : 0 < h) (hθ : θ ∈ Icc 0 π) :
    (polarPoint θ h).2 = upperBranchY h (-(polarPoint θ h).1) := by
  have hH := firstIntegralH_polarPoint hh (θ := θ)
  have hx_neg := polarPoint_fst_neg hh (θ := θ)
  set t := -(polarPoint θ h).1
  set y := (polarPoint θ h).2
  have ht_pos : 0 < t := neg_pos.mpr hx_neg
  have ht1_pos : 0 < t + 1 := by linarith
  have hy_nn : 0 ≤ y := by
    rw [show y = (polarPoint θ h).2 from rfl, polarPoint_def]
    exact mul_nonneg (polarRadius_pos hh).le (Real.sin_nonneg_of_mem_Icc hθ)
  have hH' := firstIntegralH_eq_div hx_neg.ne y
  rw [hH] at hH'
  have hrad_eq : radicand h t = 4 * (t + 1) ^ 2 * y ^ 2 := by
    have hxt : (polarPoint θ h).1 = -t := by dsimp only [t]; ring
    rw [hxt] at hH'
    rw [radicand_def]
    field_simp [ht_pos.ne'] at hH'
    linarith
  have hrad_nn : 0 ≤ radicand h t := by rw [hrad_eq]; positivity
  have hsq : upperBranchY h t ^ 2 = y ^ 2 := by
    rw [upperBranchY_def, div_pow, Real.sq_sqrt hrad_nn, hrad_eq]
    field_simp [ht1_pos.ne']; ring
  exact ((sq_eq_sq₀ (div_nonneg (Real.sqrt_nonneg _) (by positivity)) hy_nn).mp hsq).symm

private lemma neg_polarPoint_fst_mem_Icc {h θ : ℝ} (hh : 0 < h) :
    -(polarPoint θ h).1 ∈ Icc (uOfH h) (uOfH h)⁻¹ := by
  have hu := uOfH_pos hh
  have hx_neg := polarPoint_fst_neg (θ := θ) hh
  have ht_pos : 0 < -(polarPoint θ h).1 := neg_pos.mpr hx_neg
  have hH := firstIntegralH_polarPoint hh (θ := θ)
  have hH' := firstIntegralH_eq_div hx_neg.ne (polarPoint θ h).2
  rw [hH] at hH'
  set t := -(polarPoint θ h).1
  have hrad_nn : 0 ≤ radicand h t := by
    have hxt : (polarPoint θ h).1 = -t := by dsimp only [t]; ring
    rw [hxt] at hH'
    field_simp [ht_pos.ne'] at hH'
    have hrad_eq : radicand h t = 4 * (t + 1) ^ 2 * (polarPoint θ h).2 ^ 2 := by
      rw [radicand_def]; linarith
    rw [hrad_eq]; positivity
  rw [radicand_eq_factor hh t] at hrad_nn
  have hu_lt := uOfH_lt_one hh
  have hu_inv : uOfH h < (uOfH h)⁻¹ := hu_lt.trans ((one_lt_inv₀ hu).mpr hu_lt)
  have hu_sq : uOfH h ^ 2 < (uOfH h)⁻¹ ^ 2 := by nlinarith
  by_contra hnot
  have hlt_or : t < uOfH h ∨ (uOfH h)⁻¹ < t := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot; exact hnot
  rcases hlt_or with hlt | hgt
  · have h1 : t ^ 2 - uOfH h ^ 2 < 0 := by nlinarith [ht_pos]
    have h2 : 0 < (uOfH h)⁻¹ ^ 2 - t ^ 2 := by nlinarith [ht_pos, hu_sq]
    nlinarith [mul_neg_of_neg_of_pos h1 h2]
  · have h1 : 0 < t ^ 2 - uOfH h ^ 2 := by nlinarith [ht_pos, hu_sq]
    have h2 : (uOfH h)⁻¹ ^ 2 - t ^ 2 < 0 := by nlinarith [ht_pos]
    nlinarith [mul_neg_of_pos_of_neg h1 h2]

lemma continuousOn_upperBranchY {h : ℝ} (hh : 0 < h) :
    ContinuousOn (upperBranchY h) (Icc (uOfH h) (uOfH h)⁻¹) := by
  have hu := uOfH_pos hh
  have hrad : ContinuousOn (radicand h) (Icc (uOfH h) (uOfH h)⁻¹) := by
    have heq : radicand h = fun t ↦ -t ^ 4 + (16 * h + 2) * t ^ 2 - 1 := by
      ext t; exact radicand_def h t
    rw [heq]; fun_prop
  have hu_eq : upperBranchY h = fun t ↦ Real.sqrt (radicand h t) / (2 * (t + 1)) := by
    ext t; exact upperBranchY_def h t
  rw [hu_eq]
  refine ContinuousOn.div hrad.sqrt (by fun_prop) fun t ht ↦ ?_
  have : 0 < t := hu.trans_le ht.1
  linarith

/-- Reduction of `I_{i, j}(h)` for odd `j = 2m + 1` to `[u(h), 1/u(h)]`:
`I_{i, 2m+1}(h) = 2 (-1)^{i-1} ∫_{u(h)}^{1/u(h)} (t + 1) t^{i-3} y₊(h, t)^{2m+1} dt`. -/
theorem periodIntegral_odd_eq_upperBranch (i : ℤ) (m : ℕ) {h : ℝ} (hh : 0 < h) :
    periodIntegral i (2 * m + 1) h =
      2 * (-1 : ℝ) ^ (i - 1) *
        ∫ t in uOfH h..(uOfH h)⁻¹,
          (t + 1) * t ^ (i - 3) * upperBranchY h t ^ (2 * m + 1) := by
  rw [periodIntegral_def]
  set j : ℕ := 2 * m + 1
  set F : ℝ → ℝ := fun θ ↦
    ((polarPoint θ h).1 - 1) * (polarPoint θ h).1 ^ (i - 3) * (polarPoint θ h).2 ^ j *
      deriv (fun α ↦ (polarPoint α h).1) θ
  have hc_x := continuous_polarPoint_fst hh
  have hc_y := continuous_polarPoint_snd hh
  have hc_dx := continuous_deriv_polarPoint_fst hh
  have hcont : Continuous F := by
    refine (((hc_x.sub continuous_const).mul (hc_x.zpow₀ (i - 3) fun θ ↦
      Or.inl (polarPoint_fst_neg hh).ne)).mul (hc_y.pow j)).mul hc_dx
  have hsym : ∀ θ, F (2 * π - θ) = F θ := fun θ ↦ by
    dsimp only [F]
    have hpt := polarPoint_two_pi_sub θ h
    have h1 : (polarPoint (2 * π - θ) h).1 = (polarPoint θ h).1 :=
      by simpa only [Prod.fst] using congrArg Prod.fst hpt
    have h2 : (polarPoint (2 * π - θ) h).2 = -(polarPoint θ h).2 :=
      by simpa only [Prod.snd] using congrArg Prod.snd hpt
    rw [h1, h2, deriv_polarPoint_fst_two_pi_sub hh θ]
    have hj_odd : (-((polarPoint θ h).2)) ^ j = -((polarPoint θ h).2 ^ j) := by
      rw [show j = 2 * m + 1 from rfl, Odd.neg_pow ⟨m, rfl⟩]
    rw [hj_odd]; ring
  have hsplit : (∫ θ in (0 : ℝ)..(2 * π), F θ) = 2 * ∫ θ in (0 : ℝ)..π, F θ := by
    have ha : (∫ θ in (0 : ℝ)..π, F θ) + ∫ θ in π..(2 * π), F θ =
        ∫ θ in (0 : ℝ)..(2 * π), F θ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 π) (hcont.intervalIntegrable π (2 * π))
    have hc := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := π) F (2 * π)
    rw [sub_zero, show 2 * π - π = π by ring] at hc
    have hc' : (∫ x in π..(2 * π), F x) = ∫ θ in (0 : ℝ)..π, F θ := by
      rw [← hc]
      exact intervalIntegral.integral_congr fun θ _ ↦ hsym θ
    linarith
  rw [hsplit]
  set φ : ℝ → ℝ := fun θ ↦ -(polarPoint θ h).1
  set φ' : ℝ → ℝ := fun θ ↦ -deriv (fun α ↦ (polarPoint α h).1) θ
  set g : ℝ → ℝ := fun t ↦ (t + 1) * t ^ (i - 3) * upperBranchY h t ^ j
  have hu := uOfH_pos hh
  have hg_cont : ContinuousOn g (Icc (uOfH h) (uOfH h)⁻¹) := by
    refine (ContinuousOn.mul (by fun_prop) ?_).mul ((continuousOn_upperBranchY hh).pow j)
    exact ContinuousOn.zpow₀ continuousOn_id (i - 3) fun t ht ↦
      Or.inl (hu.trans_le ht.1).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := π)
    (f := φ) (f' := φ') (g := g)
    (fun θ _ ↦ (polarPoint_fst_hasDerivAt hh θ).hasDerivAt.neg)
    hc_dx.neg.continuousOn
    (by
      have himg : φ '' uIcc (0 : ℝ) π ⊆ Icc (uOfH h) (uOfH h)⁻¹ := by
        rintro _ ⟨θ, _, rfl⟩; exact neg_polarPoint_fst_mem_Icc hh
      exact hg_cont.mono himg)
  rw [show φ 0 = uOfH h by simp [φ, polarPoint_zero hh],
    show φ π = (uOfH h)⁻¹ by simp [φ, polarPoint_pi hh]] at hsub
  have hint_eq : (∫ θ in (0 : ℝ)..π, F θ) =
      (-1 : ℝ) ^ (i - 1) * ∫ θ in (0 : ℝ)..π, (g ∘ φ) θ * φ' θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    dsimp only [F, Function.comp_apply, g, φ, φ']
    rw [← polarPoint_snd_eq_upperBranch hh hθ]
    set x := (polarPoint θ h).1
    have hpow : x ^ (i - 3) = (-1 : ℝ) ^ (i - 3) * (-x) ^ (i - 3) := by
      conv_lhs => rw [show x = (-1 : ℝ) * (-x) by ring, mul_zpow]
    have hsign : (-1 : ℝ) ^ (i - 3) = (-1 : ℝ) ^ (i - 1) := by
      calc (-1 : ℝ) ^ (i - 3) = (-1 : ℝ) ^ ((i - 1) + (-2 : ℤ)) := by congr 1; ring
        _ = (-1 : ℝ) ^ (i - 1) * (-1 : ℝ) ^ (-2 : ℤ) := zpow_add₀ (by norm_num) _ _
        _ = (-1 : ℝ) ^ (i - 1) := by norm_num
    have hsub1 : x - 1 = -(-x + 1) := by ring
    rw [hsub1, hpow, hsign]
    ring
  rw [hint_eq, hsub]
  ring

/-- Simplified `[u(h), 1/u(h)]` representation of `I_{i, 1}(h)`:
`I_{i, 1}(h) = (-1)^{i-1} ∫_{u(h)}^{1/u(h)} t^{i-3} √(-t⁴ + (16h + 2)t² - 1) dt`. -/
theorem periodIntegral_one_eq (i : ℤ) {h : ℝ} (hh : 0 < h) :
    periodIntegral i 1 h =
      (-1 : ℝ) ^ (i - 1) *
        ∫ t in uOfH h..(uOfH h)⁻¹, t ^ (i - 3) * Real.sqrt (radicand h t) := by
  have hodd := periodIntegral_odd_eq_upperBranch i 0 hh
  simp only [mul_zero, zero_add, pow_one] at hodd
  have hint_eq :
      2 * ∫ t in uOfH h..(uOfH h)⁻¹, (t + 1) * t ^ (i - 3) * upperBranchY h t =
        ∫ t in uOfH h..(uOfH h)⁻¹, t ^ (i - 3) * Real.sqrt (radicand h t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hu := uOfH_pos hh
    have hu_le : uOfH h ≤ (uOfH h)⁻¹ :=
      (uOfH_lt_one hh).le.trans ((one_lt_inv₀ hu).mpr (uOfH_lt_one hh)).le
    rw [uIcc_of_le hu_le] at ht
    have ht1 : t + 1 ≠ 0 := by linarith [hu.trans_le ht.1]
    rw [upperBranchY_def]
    field_simp [ht1]
  calc periodIntegral i 1 h
      = 2 * (-1 : ℝ) ^ (i - 1) *
          ∫ t in uOfH h..(uOfH h)⁻¹, (t + 1) * t ^ (i - 3) * upperBranchY h t := hodd
    _ = (-1 : ℝ) ^ (i - 1) *
          (2 * ∫ t in uOfH h..(uOfH h)⁻¹, (t + 1) * t ^ (i - 3) * upperBranchY h t) := by ring
    _ = (-1 : ℝ) ^ (i - 1) *
          ∫ t in uOfH h..(uOfH h)⁻¹, t ^ (i - 3) * Real.sqrt (radicand h t) := by rw [hint_eq]

/-- Reflection symmetry `I_{2 - i, 1}(h) = I_{i, 1}(h)` under `t ↦ t⁻¹` on `[u(h), 1/u(h)]`. -/
theorem periodIntegral_one_symm (i : ℤ) {h : ℝ} (hh : 0 < h) :
    periodIntegral (2 - i) 1 h = periodIntegral i 1 h := by
  rw [periodIntegral_one_eq (2 - i) hh, periodIntegral_one_eq i hh]
  have hsign : (-1 : ℝ) ^ ((2 - i) - 1) = (-1 : ℝ) ^ (i - 1) := by
    have hpow : ((2 - i) - 1 : ℤ) = -(i - 1) := by ring
    have hinv_self : (-1 : ℝ) ^ (i - 1) = ((-1 : ℝ) ^ (i - 1))⁻¹ := by
      rcases Int.even_or_odd (i - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, show k + k = 2 * k by ring, zpow_mul]; norm_num
      · rw [hk, zpow_add₀ (by norm_num), zpow_mul]; norm_num
    rw [hpow, zpow_neg, ← hinv_self]
  have hu := uOfH_pos hh
  have hu_le : uOfH h ≤ (uOfH h)⁻¹ :=
    (uOfH_lt_one hh).le.trans ((one_lt_inv₀ hu).mpr (uOfH_lt_one hh)).le
  have hint :
      (∫ t in uOfH h..(uOfH h)⁻¹, t ^ ((2 - i) - 3) * Real.sqrt (radicand h t)) =
        ∫ s in uOfH h..(uOfH h)⁻¹, s ^ (i - 3) * Real.sqrt (radicand h s) := by
    set g : ℝ → ℝ := fun t ↦ t ^ ((2 - i) - 3) * Real.sqrt (radicand h t)
    have hrad_cont : ContinuousOn (radicand h) (Icc (uOfH h) (uOfH h)⁻¹) := by
      have heq : radicand h = fun t ↦ -t ^ 4 + (16 * h + 2) * t ^ 2 - 1 := by
        ext t; exact radicand_def h t
      rw [heq]; fun_prop
    have hg_cont : ContinuousOn g (Icc (uOfH h) (uOfH h)⁻¹) := by
      refine ContinuousOn.mul ?_ hrad_cont.sqrt
      exact ContinuousOn.zpow₀ continuousOn_id ((2 - i) - 3) fun t ht ↦
        Or.inl (hu.trans_le ht.1).ne'
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := uOfH h) (b := (uOfH h)⁻¹)
      (f := Inv.inv) (f' := fun s : ℝ ↦ -(s ^ (-2 : ℤ))) (g := g)
      (fun s hs ↦ by
        rw [uIcc_of_le hu_le] at hs
        have hs_pos : 0 < s := hu.trans_le hs.1
        have hd := hasDerivAt_inv hs_pos.ne'
        refine hd.congr_deriv ?_
        rw [zpow_neg, zpow_two, sq])
      (by
        refine ContinuousOn.neg (ContinuousOn.zpow₀ continuousOn_id (-2) fun s hs ↦ ?_)
        rw [uIcc_of_le hu_le] at hs
        exact Or.inl (hu.trans_le hs.1).ne')
      (by
        have himg : Inv.inv '' uIcc (uOfH h) (uOfH h)⁻¹ ⊆ Icc (uOfH h) (uOfH h)⁻¹ := by
          rintro _ ⟨s, hs, rfl⟩
          rw [uIcc_of_le hu_le] at hs
          exact ⟨(le_inv_comm₀ (hu.trans_le hs.1) hu).mp hs.2, inv_anti₀ hu hs.1⟩
        exact hg_cont.mono himg)
    rw [inv_inv] at hcomp
    have hsymm : (∫ t in uOfH h..(uOfH h)⁻¹, g t) =
        - ∫ x in (uOfH h)⁻¹..uOfH h, g x := by
      rw [intervalIntegral.integral_symm (uOfH h) (uOfH h)⁻¹, neg_neg]
    have hneg_eq : (∫ x in uOfH h..(uOfH h)⁻¹, (g ∘ Inv.inv) x * (-x ^ (-2 : ℤ))) =
        - ∫ x in uOfH h..(uOfH h)⁻¹, (g ∘ Inv.inv) x * x ^ (-2 : ℤ) := by
      have hfn : (fun x ↦ (g ∘ Inv.inv) x * (-x ^ (-2 : ℤ))) =
          fun x ↦ -((g ∘ Inv.inv) x * x ^ (-2 : ℤ)) := by ext x; ring
      rw [hfn, intervalIntegral.integral_neg]
    have hRHS : (∫ s in uOfH h..(uOfH h)⁻¹, s ^ (i - 3) * Real.sqrt (radicand h s)) =
        ∫ x in uOfH h..(uOfH h)⁻¹, (g ∘ Inv.inv) x * x ^ (-2 : ℤ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hu_le] at hs
      have hs_pos : 0 < s := hu.trans_le hs.1
      dsimp only [Function.comp_apply, g]
      have hrad_inv : radicand h s⁻¹ = s ^ (-4 : ℤ) * radicand h s := by
        rw [radicand_def, radicand_def, zpow_neg, show (4 : ℤ) = (4 : ℕ) by rfl, zpow_natCast]
        field_simp [hs_pos.ne']; ring
      have hsqrt_inv : Real.sqrt (radicand h s⁻¹) = s ^ (-2 : ℤ) * Real.sqrt (radicand h s) := by
        rw [hrad_inv, Real.sqrt_mul (by positivity),
          show s ^ (-4 : ℤ) = (s ^ (-2 : ℤ)) ^ 2 by rw [← zpow_natCast, ← zpow_mul]; norm_num]
        rw [Real.sqrt_sq (by positivity)]
      have hz1 : (s⁻¹) ^ ((2 - i) - 3) = s ^ (i + 1) := by
        rw [inv_zpow, ← zpow_neg]; congr 1; ring
      rw [hz1, hsqrt_inv]
      have hpow_comb : s ^ (i + 1) * s ^ (-2 : ℤ) * s ^ (-2 : ℤ) = s ^ (i - 3) := by
        rw [← zpow_add₀ hs_pos.ne', ← zpow_add₀ hs_pos.ne']; congr 1; ring
      calc s ^ (i - 3) * Real.sqrt (radicand h s)
          = (s ^ (i + 1) * s ^ (-2 : ℤ) * s ^ (-2 : ℤ)) * Real.sqrt (radicand h s) := by
              rw [hpow_comb]
        _ = s ^ (i + 1) * (s ^ (-2 : ℤ) * Real.sqrt (radicand h s)) * s ^ (-2 : ℤ) := by ring
    rw [hsymm, ← hcomp, hneg_eq, neg_neg] at *
    exact hRHS.symm
  rw [hsign, hint]

/-- Periodic integration by parts along `Γ_h`:
`∮_{Γ_h} (x - 1)² x^i y^j dy = -(i + 2)/(j + 1) I_{i+3, j+1}(h) + i/(j + 1) I_{i+2, j+1}(h)`. -/
theorem periodIntegralDy_eq (i : ℤ) (j : ℕ) {h : ℝ} (hh : 0 < h) :
    periodIntegralDy i j h =
      -((i : ℝ) + 2) / ((j : ℝ) + 1) * periodIntegral (i + 3) (j + 1) h +
        (i : ℝ) / ((j : ℝ) + 1) * periodIntegral (i + 2) (j + 1) h := by
  let xθ : ℝ → ℝ := fun θ ↦ (polarPoint θ h).1
  let yθ : ℝ → ℝ := fun θ ↦ (polarPoint θ h).2
  let x' : ℝ → ℝ := fun θ ↦ deriv xθ θ
  let y' : ℝ → ℝ := fun θ ↦ deriv yθ θ
  have hx_ne : ∀ θ, xθ θ ≠ 0 := fun θ ↦ (polarPoint_fst_neg hh).ne
  have hx_cont : Continuous xθ := continuous_polarPoint_fst hh
  have hy_cont : Continuous yθ := continuous_polarPoint_snd hh
  have hx'_cont : Continuous x' := continuous_deriv_polarPoint_fst hh
  have hy'_cont : Continuous y' := continuous_deriv_polarPoint_snd hh
  let G : ℝ → ℝ := fun θ ↦ (xθ θ - 1) ^ 2 * xθ θ ^ i * yθ θ ^ (j + 1)
  have hG_per : G (2 * π) = G 0 := by
    have hpt : polarPoint (2 * π) h = polarPoint 0 h := by
      simpa using polarPoint_periodic h 0
    simp only [G, xθ, yθ, hpt]
  let G' : ℝ → ℝ := fun θ ↦
    ((2 * (xθ θ - 1) * xθ θ ^ i + (i : ℝ) * (xθ θ - 1) ^ 2 * xθ θ ^ (i - 1)) *
        yθ θ ^ (j + 1) * x' θ +
      ((j : ℝ) + 1) * (xθ θ - 1) ^ 2 * xθ θ ^ i * yθ θ ^ j * y' θ)
  have hG_deriv : ∀ θ, HasDerivAt G (G' θ) θ := fun θ ↦ by
    have hx_d := (polarPoint_fst_hasDerivAt hh θ).hasDerivAt
    have hy_d := (polarPoint_snd_hasDerivAt hh θ).hasDerivAt
    have h1 : HasDerivAt (fun α ↦ (xθ α - 1) ^ 2) (2 * (xθ θ - 1) ^ 1 * x' θ) θ :=
      (hx_d.sub_const 1).pow 2
    have h2 : HasDerivAt (fun α ↦ xθ α ^ i) ((i : ℝ) * xθ θ ^ (i - 1) * x' θ) θ :=
      (hasDerivAt_zpow i (xθ θ) (Or.inl (hx_ne θ))).comp θ hx_d
    have h3 : HasDerivAt (fun α ↦ yθ α ^ (j + 1)) (((j : ℝ) + 1) * yθ θ ^ j * y' θ) θ :=
      (HasDerivAt.fun_pow hy_d (j + 1)).congr_deriv (by simp [yθ, y'])
    exact ((h1.fun_mul h2).fun_mul h3).congr_deriv (by dsimp only [G']; ring)
  have hG'_cont : Continuous G' := by
    have hx_z1 : Continuous fun θ ↦ xθ θ ^ i :=
      hx_cont.zpow₀ i fun θ ↦ Or.inl (hx_ne θ)
    have hx_z2 : Continuous fun θ ↦ xθ θ ^ (i - 1) :=
      hx_cont.zpow₀ (i - 1) fun θ ↦ Or.inl (hx_ne θ)
    exact ((((continuous_const.mul (hx_cont.sub continuous_const)).mul hx_z1).add
      ((continuous_const.mul ((hx_cont.sub continuous_const).pow 2)).mul hx_z2)).mul
      (hy_cont.pow (j + 1))).mul hx'_cont |>.add
      ((((continuous_const.mul ((hx_cont.sub continuous_const).pow 2)).mul hx_z1).mul
        (hy_cont.pow j)).mul hy'_cont)
  have hzero : ∫ θ in (0 : ℝ)..(2 * π), G' θ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hG_deriv θ)
      (hG'_cont.intervalIntegrable 0 (2 * π)), hG_per, sub_self]
  let A : ℝ → ℝ := fun θ ↦
    ((xθ θ - 1) * xθ θ ^ ((i + 3) - 3) * yθ θ ^ (j + 1) * x' θ)
  let B : ℝ → ℝ := fun θ ↦
    ((xθ θ - 1) * xθ θ ^ ((i + 2) - 3) * yθ θ ^ (j + 1) * x' θ)
  let C : ℝ → ℝ := fun θ ↦
    ((xθ θ - 1) ^ 2 * xθ θ ^ i * yθ θ ^ j * y' θ)
  have hA_cont : Continuous A :=
    (((hx_cont.sub continuous_const).mul
      (hx_cont.zpow₀ ((i + 3) - 3) fun θ ↦ Or.inl (hx_ne θ))).mul
      (hy_cont.pow (j + 1))).mul hx'_cont
  have hB_cont : Continuous B :=
    (((hx_cont.sub continuous_const).mul
      (hx_cont.zpow₀ ((i + 2) - 3) fun θ ↦ Or.inl (hx_ne θ))).mul
      (hy_cont.pow (j + 1))).mul hx'_cont
  have hC_cont : Continuous C :=
    ((((hx_cont.sub continuous_const).pow 2).mul
      (hx_cont.zpow₀ i fun θ ↦ Or.inl (hx_ne θ))).mul
      (hy_cont.pow j)).mul hy'_cont
  have hpt_eq : G' = fun θ ↦ ((i : ℝ) + 2) * A θ - (i : ℝ) * B θ + ((j : ℝ) + 1) * C θ := by
    ext θ
    dsimp only [G', A, B, C]
    have hx_i3 : xθ θ ^ ((i + 3) - 3) = xθ θ ^ i := by congr 1; ring
    have hx_i2 : xθ θ ^ ((i + 2) - 3) = xθ θ ^ (i - 1) := by congr 1; ring
    have hx_step : xθ θ ^ i = xθ θ * xθ θ ^ (i - 1) := by
      conv_lhs => rw [show i = 1 + (i - 1) by ring, zpow_add₀ (hx_ne θ), zpow_one]
    rw [hx_i3, hx_i2, hx_step]
    ring
  rw [hpt_eq] at hzero
  have hint_eq : (∫ θ in (0 : ℝ)..(2 * π),
      ((i : ℝ) + 2) * A θ - (i : ℝ) * B θ + ((j : ℝ) + 1) * C θ) =
      ((i : ℝ) + 2) * (∫ θ in (0 : ℝ)..(2 * π), A θ) -
        (i : ℝ) * (∫ θ in (0 : ℝ)..(2 * π), B θ) +
        ((j : ℝ) + 1) * (∫ θ in (0 : ℝ)..(2 * π), C θ) := by
    have hA_int : IntervalIntegrable A volume 0 (2 * π) := hA_cont.intervalIntegrable 0 (2 * π)
    have hB_int : IntervalIntegrable B volume 0 (2 * π) := hB_cont.intervalIntegrable 0 (2 * π)
    have hC_int : IntervalIntegrable C volume 0 (2 * π) := hC_cont.intervalIntegrable 0 (2 * π)
    have h1 := intervalIntegral.integral_sub
      (hA_int.const_mul ((i : ℝ) + 2)) (hB_int.const_mul (i : ℝ))
    have h2 := intervalIntegral.integral_add
      ((hA_int.const_mul ((i : ℝ) + 2)).sub (hB_int.const_mul (i : ℝ)))
      (hC_int.const_mul ((j : ℝ) + 1))
    rw [h2, h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [hint_eq] at hzero
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  rw [periodIntegralDy_def, periodIntegral_def (i + 3) (j + 1) h,
    periodIntegral_def (i + 2) (j + 1) h]
  change ∫ θ in (0 : ℝ)..(2 * π), C θ =
    -((i : ℝ) + 2) / ((j : ℝ) + 1) * (∫ θ in (0 : ℝ)..(2 * π), A θ) +
      (i : ℝ) / ((j : ℝ) + 1) * (∫ θ in (0 : ℝ)..(2 * π), B θ)
  field_simp [hj1]
  linarith

end PeriodIntegrals

end Papers.arxiv_2503_09004
