/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Sezik, Jacob Knight, Henry Alston,
   Connor Roberts, Thibault Bertrand, Gunnar Pruessner, Luca Cocconi, "Conditional splitting
   probabilities for hidden-state inference in drift-diffusive processes", arXiv:2508.07386,
   https://arxiv.org/abs/2508.07386, DOI: https://doi.org/10.1098/rspa.2025.0716. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07386.IntermittentRatchet
public import Papers.arxiv_2508_07386.StochasticResetting

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Counterexamples for Printed Discrepancies in Sections 4.2 and 4.3

This module provides compiling Lean 4 counterexamples under standard Lean axioms on genuine
physical parameter regimes of Sezik, Knight, Alston, Roberts, Bertrand, Pruessner, and Cocconi,
*Conditional splitting probabilities for hidden-state inference in drift-diffusive processes*
(arXiv:2508.07386), for six of the seven printed typographical, statement, and figure-caption
discrepancies in `main.tex` (the remaining `n = 0` vs `n ≥ 1`
monotonicity counterexample is in `StochasticResettingConditional.lean`):

1. `\label{eq:solS}` (`main.tex:565`): prints `- (2 r / D^2) ρ'` instead of `- (2 r / D) ρ'`.
2. `\label{eq:solutionsigmarho}` first line (`main.tex:586`): prints left-region exponents
   `e^{k_i x}` in `\rho^{(2)}_{y_1}(x)` instead of right-region exponents `e^{\tilde{k}_i x}`.
3. `\label{eq:solutionsigmarho}` second line (`main.tex:587`) and `\label{eq:solutionpi}` fourth
   line (`main.tex:602`): divide by `\alpha` instead of `\beta` in the third exponential term of
   `\sigma^{(2)}_{y_1}(x)` and `\pi^{(2)}_{y_1}(x, 0)`.
4. Section 4.3 `c^\sigma_n` display (`main.tex:690`): prints `\pi^\sigma_n(x)` instead of
   `\pi^\sigma_0(x)` inside the integral (corrected on line 691).
5. Section 4.2 confining ratchet bias (`main.tex:622`, item 6 in `README.md#formalization-notes`):
   asserts without
   `a = 0` that for all `h < 0` the conditional probability of exiting "on" at `x = 0` is `< 1 / 2`;
   for an asymmetric apex `a ∈ (-L / 2, 0)` this fails (`1 / 2 < \Pi(\mathrm{on} \mid -L / 2)` at
   `(D = 1, r = 1 / 1000, L = 2, a = -1 / 2, h = -3)`).
6. Section 4.3 Figure 7 caption diffusivity (`main.tex:704` vs
   `Figures/CSP_resetting_Dx_0.2_r_2_L_1_xr_0.2.pdf`, item 7 in `README.md#formalization-notes`):
   the caption prints
   `D = 1` whereas the plotted curve uses `D = 0.2 = 1 / 5`, reversing the ordering between
   `\pi_R^1(0)` and `\pi_0^{\pm 1}(0)` (`resetting_fig7_diffusivity_separation`).

## Main declarations

* `Papers.«arxiv-2508.07386».ratchetRho1_printed_third_ode_ne`,
  `Papers.«arxiv-2508.07386».ratchet_solS_printed_ode_counterexample`.
* `Papers.«arxiv-2508.07386».ratchetCharPoly2_sub_ratchetCharPoly1`,
  `Papers.«arxiv-2508.07386».ratchetRho2_leftRoot_third_ode_ne`,
  `Papers.«arxiv-2508.07386».ratchet_rho2_printed_exponents_counterexample`.
* `Papers.«arxiv-2508.07386».printedRatchetSigma2`,
  `Papers.«arxiv-2508.07386».printedRatchetPi2`,
  `Papers.«arxiv-2508.07386».printedRatchetPi2_true`,
  `Papers.«arxiv-2508.07386».ratchetRho2_ode_fixingsigma`,
  `Papers.«arxiv-2508.07386».printedRatchetPi2_sum_ne_ratchetRho2`,
  `Papers.«arxiv-2508.07386».printedRatchetPi2_false_ode_ne`,
  `Papers.«arxiv-2508.07386».printedRatchetSigma2_fixingsigma_ne`,
  `Papers.«arxiv-2508.07386».ratchet_alpha_for_beta_printed_counterexample`.
* `Papers.«arxiv-2508.07386».resettingPrefactor_pos`,
  `Papers.«arxiv-2508.07386».resettingPrefactor_printed_integral_lt`,
  `Papers.«arxiv-2508.07386».resettingPrefactor_printed_integral_counterexample`.
* `Papers.«arxiv-2508.07386».ratchet_confining_condSplit_gt_half_counterexample`.
* `Papers.«arxiv-2508.07386».resetting_fig7_diffusivity_separation`.
-/

public section

noncomputable section

open Filter MeasureTheory Set

namespace Papers.arxiv_2508_07386

private lemma hasDerivAt_exp_mul (c x : ℝ) :
    HasDerivAt (fun z ↦ Real.exp (c * z)) (c * Real.exp (c * x)) x :=
  (((hasDerivAt_id x).const_mul c).congr_deriv (mul_one c)).exp.congr_deriv (by dsimp [id]; ring)

private lemma deriv_exp_mul (c : ℝ) :
    deriv (fun z ↦ Real.exp (c * z)) = fun x ↦ c * Real.exp (c * x) :=
  funext fun x ↦ (hasDerivAt_exp_mul c x).deriv

private lemma deriv_const_mul_exp (a c : ℝ) :
    deriv (fun z ↦ a * Real.exp (c * z)) = fun x ↦ (a * c) * Real.exp (c * x) :=
  funext fun x ↦ (((hasDerivAt_exp_mul c x).const_mul a).congr_deriv (by ring)).deriv

private lemma ratchetRho1_basis0_eq (k : Fin 3 → ℝ) :
    ratchetRho1 k 0 ![1, 0, 0] = fun z ↦ Real.exp (k 0 * z) := by
  ext z; simp [ratchetRho1_apply, Fin.sum_univ_three]

private lemma ratchetRho2_basis0_eq (k : Fin 3 → ℝ) :
    ratchetRho2 k 0 ![1, 0, 0] = fun z ↦ Real.exp (k 0 * z) := by
  ext z; simp [ratchetRho2_apply, Fin.sum_univ_three]

private lemma ratchetRho2_basis2_eq (kt : Fin 3 → ℝ) :
    ratchetRho2 kt 0 ![0, 0, 1] = fun z ↦ Real.exp (kt 2 * z) := by
  ext z; simp [ratchetRho2_apply, Fin.sum_univ_three]

/-! ### 1. Discrepancy 1: Printed Third-Order ODE `\label{eq:solS}` (`main.tex:565`) -/

/-- For `0 < D`, `D ≠ 1`, `0 < r`, and `k 0 ≠ 0` a root of `ratchetCharPoly1 D r alpha`, the
mode `ratchetRho1 k 0 ![1, 0, 0]` violates the printed ODE `\label{eq:solS}` at every `x`. -/
theorem ratchetRho1_printed_third_ode_ne {D r alpha : ℝ} (hD : 0 < D) (hD1 : D ≠ 1)
    (hr : 0 < r) {k : Fin 3 → ℝ} (hk : ∀ i, ratchetCharPoly1 D r alpha (k i) = 0)
    (hk0 : k 0 ≠ 0) (x : ℝ) :
    deriv (deriv (deriv (ratchetRho1 k 0 ![1, 0, 0]))) x -
      (alpha / D) * deriv (deriv (ratchetRho1 k 0 ![1, 0, 0])) x -
      (2 * r / D ^ 2) * deriv (ratchetRho1 k 0 ![1, 0, 0]) x +
      (alpha * r / D ^ 2) * ratchetRho1 k 0 ![1, 0, 0] x ≠ (alpha * r / D ^ 2) * 0 := by
  have hode := ratchetRho1_third_ode k 0 ![1, 0, 0] x hk
  have hd1 : deriv (ratchetRho1 k 0 ![1, 0, 0]) x = k 0 * Real.exp (k 0 * x) := by
    rw [ratchetRho1_basis0_eq, deriv_exp_mul]
  intro hprinted
  have hD0 : D ≠ 0 := hD.ne'
  have hsub : (2 * r / D - 2 * r / D ^ 2) * deriv (ratchetRho1 k 0 ![1, 0, 0]) x = 0 := by
    linarith
  rw [hd1, show 2 * r / D - 2 * r / D ^ 2 = 2 * r * (D - 1) / D ^ 2 by field_simp] at hsub
  have hcoeff : 2 * r * (D - 1) / D ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hr.ne') (sub_ne_zero.mpr hD1))
      (pow_ne_zero 2 hD0)
  exact mul_ne_zero hcoeff (mul_ne_zero hk0 (Real.exp_pos _).ne') hsub

/-- Counterexample for `\label{eq:solS}` (`main.tex:565`) at `(D = 2, r = 1, L = 4, a = 1, h = 3)`
(`α = 1 ≠ 3 = β`, `0 ∈ (-L / 2, a)`): the mode `ratchetRho1 k 0 ![1, 0, 0]` satisfies all coupled
backward ODEs and the repaired third-order ODE, yet fails the printed equation at `x = 0`. -/
theorem ratchet_solS_printed_ode_counterexample :
    let D : ℝ := 2; let r : ℝ := 1; let L : ℝ := 4; let a : ℝ := 1; let h : ℝ := 3
    let alpha : ℝ := h / (L / 2 + a); let beta : ℝ := h / (L / 2 - a)
    0 < D ∧ 0 < r ∧ 0 < L ∧ a ∈ Ioo (-L / 2) (L / 2) ∧ a ≠ 0 ∧ h ≠ 0 ∧
      alpha = 1 ∧ beta = 3 ∧ alpha ≠ beta ∧ (0 : ℝ) ∈ Ioo (-L / 2) a ∧
      deriv (ratchetPotential L a h) 0 = alpha ∧ (ratchetGenerator r).IsMarkovGenerator ∧
      ∃ k : Fin 3 → ℝ, (∀ i, ratchetCharPoly1 D r alpha (k i) = 0) ∧
        (∀ x y₀, D * deriv (deriv (fun z ↦ ratchetPi1 D alpha k 0 ![1, 0, 0] z y₀)) x +
          (if y₀ then -alpha else 0) * deriv (fun z ↦ ratchetPi1 D alpha k 0 ![1, 0, 0] z y₀) x +
          ∑ y', ratchetGenerator r y₀ y' * ratchetPi1 D alpha k 0 ![1, 0, 0] x y' = 0) ∧
        (∀ x, deriv (deriv (ratchetRho1 k 0 ![1, 0, 0])) x -
          (alpha / (2 * D)) * deriv (ratchetRho1 k 0 ![1, 0, 0]) x -
          (alpha / (2 * D)) * deriv (ratchetSigma1 D alpha k ![1, 0, 0]) x = 0) ∧
        (∀ x, deriv (deriv (ratchetSigma1 D alpha k ![1, 0, 0])) x -
          (alpha / (2 * D)) * deriv (ratchetRho1 k 0 ![1, 0, 0]) x -
          (alpha / (2 * D)) * deriv (ratchetSigma1 D alpha k ![1, 0, 0]) x -
          (2 * r / D) * ratchetSigma1 D alpha k ![1, 0, 0] x = 0) ∧
        (∀ x, deriv (deriv (deriv (ratchetRho1 k 0 ![1, 0, 0]))) x -
          (alpha / D) * deriv (deriv (ratchetRho1 k 0 ![1, 0, 0])) x -
          (2 * r / D) * deriv (ratchetRho1 k 0 ![1, 0, 0]) x +
          (alpha * r / D ^ 2) * ratchetRho1 k 0 ![1, 0, 0] x = (alpha * r / D ^ 2) * 0) ∧
        deriv (deriv (deriv (ratchetRho1 k 0 ![1, 0, 0]))) 0 -
          (1 / 2) * deriv (deriv (ratchetRho1 k 0 ![1, 0, 0])) 0 -
          (2 * 1 / (2 ^ 2)) * deriv (ratchetRho1 k 0 ![1, 0, 0]) 0 +
          (1 * 1 / (2 ^ 2)) * ratchetRho1 k 0 ![1, 0, 0] 0 ≠ (1 * 1 / (2 ^ 2)) * 0 := by
  intro D r L a h alpha beta
  have hD : 0 < D := by norm_num [D]
  have hr : 0 < r := by norm_num [r]
  have ha : a ∈ Ioo (-L / 2) (L / 2) := by constructor <;> norm_num [L, a]
  have hα : alpha = 1 := by norm_num [alpha, L, a, h]
  have hβ : beta = 3 := by norm_num [beta, L, a, h]
  have h0_mem : (0 : ℝ) ∈ Ioo (-L / 2) a := by constructor <;> norm_num [L, a]
  obtain ⟨k, _, _, _, _, hk_root, hk_nz⟩ := exists_three_roots_ratchetCharPoly1 hD hr alpha
  have hα_ne : alpha ≠ 0 := by rw [hα]; norm_num
  refine ⟨hD, hr, by norm_num [L], ha, by norm_num [a], by norm_num [h], hα, hβ,
    by rw [hα, hβ]; norm_num, h0_mem, deriv_ratchetPotential_left h h0_mem,
    isMarkovGenerator_ratchetGenerator hr.le, k, hk_root,
    fun x y₀ ↦ ratchetPi1_ode k 0 ![1, 0, 0] x y₀ hD.ne' hα_ne hk_root,
    fun x ↦ ratchetRho1_sigma1_ode_a k 0 ![1, 0, 0] x hD.ne' hα_ne,
    fun x ↦ ratchetRho1_sigma1_ode_b k 0 ![1, 0, 0] x hD.ne' hα_ne hk_root,
    fun x ↦ ratchetRho1_third_ode k 0 ![1, 0, 0] x hk_root, ?_⟩
  simpa only [hα, D, r] using
    ratchetRho1_printed_third_ode_ne hD (by norm_num [D]) hr hk_root (hk_nz hα_ne 0) 0

/-! ### 2. Discrepancy 2a: Printed `\rho^{(2)}_{y_1}` with Left Exponents (`main.tex:586`) -/

/-- Exact identity `P₂(k) - P₁(k) = ((α + β) / D) (k² - r / D)` for `D ≠ 0`. -/
theorem ratchetCharPoly2_sub_ratchetCharPoly1 {D : ℝ} (hD : D ≠ 0) (r alpha beta k : ℝ) :
    ratchetCharPoly2 D r beta k - ratchetCharPoly1 D r alpha k =
      ((alpha + beta) / D) * (k ^ 2 - r / D) := by
  simp only [ratchetCharPoly1_apply, ratchetCharPoly2_apply]; field_simp; ring

/-- For `0 < D`, `0 < r`, `alpha + beta ≠ 0`, and a left-region root `k 0 < -√(r / D)` of
`ratchetCharPoly1 D r alpha`, the printed mode `ratchetRho2 k 0 ![1, 0, 0]` (`main.tex:586`)
violates the right-region third-order ODE at every `x : ℝ`. -/
theorem ratchetRho2_leftRoot_third_ode_ne {D r alpha beta : ℝ} (hD : 0 < D) (hr : 0 < r)
    (hab : alpha + beta ≠ 0) {k : Fin 3 → ℝ} (hk0_lt : k 0 < -Real.sqrt (r / D))
    (hk0_root : ratchetCharPoly1 D r alpha (k 0) = 0) (x : ℝ) :
    deriv (deriv (deriv (ratchetRho2 k 0 ![1, 0, 0]))) x +
      (beta / D) * deriv (deriv (ratchetRho2 k 0 ![1, 0, 0])) x -
      (2 * r / D) * deriv (ratchetRho2 k 0 ![1, 0, 0]) x -
      (beta * r / D ^ 2) * ratchetRho2 k 0 ![1, 0, 0] x ≠ -(beta * r / D ^ 2) * 0 := by
  have hd1 : deriv (ratchetRho2 k 0 ![1, 0, 0]) = fun z ↦ k 0 * Real.exp (k 0 * z) := by
    rw [ratchetRho2_basis0_eq, deriv_exp_mul]
  have hd2 : deriv (deriv (ratchetRho2 k 0 ![1, 0, 0])) =
      fun z ↦ (k 0 ^ 2) * Real.exp (k 0 * z) := by
    rw [hd1, deriv_const_mul_exp]; ext z; ring
  have hd3 : deriv (deriv (deriv (ratchetRho2 k 0 ![1, 0, 0]))) =
      fun z ↦ (k 0 ^ 3) * Real.exp (k 0 * z) := by
    rw [hd2, deriv_const_mul_exp]; ext z; ring
  have hlhs : deriv (deriv (deriv (ratchetRho2 k 0 ![1, 0, 0]))) x +
      (beta / D) * deriv (deriv (ratchetRho2 k 0 ![1, 0, 0])) x -
      (2 * r / D) * deriv (ratchetRho2 k 0 ![1, 0, 0]) x -
      (beta * r / D ^ 2) * ratchetRho2 k 0 ![1, 0, 0] x =
      ratchetCharPoly2 D r beta (k 0) * Real.exp (k 0 * x) := by
    rw [hd3, hd2, hd1, ratchetRho2_basis0_eq, ratchetCharPoly2_apply]; ring
  have hP2 : ratchetCharPoly2 D r beta (k 0) = ((alpha + beta) / D) * (k 0 ^ 2 - r / D) := by
    linarith [ratchetCharPoly2_sub_ratchetCharPoly1 hD.ne' r alpha beta (k 0)]
  have hsq_gt : r / D < k 0 ^ 2 := by
    have hq_pos : 0 < Real.sqrt (r / D) := Real.sqrt_pos.mpr (div_pos hr hD)
    have hsq : Real.sqrt (r / D) ^ 2 = r / D := Real.sq_sqrt (div_pos hr hD).le
    nlinarith
  rw [hlhs, hP2, mul_zero]
  exact mul_ne_zero (mul_ne_zero (div_ne_zero hab hD.ne') (sub_ne_zero.mpr hsq_gt.ne'))
    (Real.exp_pos _).ne'

/-- Counterexample for `\label{eq:solutionsigmarho}` first line (`main.tex:586`) at
`(D = 1, r = 1, L = 4, a = 1, h = 2)` (`α = 2 / 3 ≠ 2 = β`): `ratchetRho2 kt 0 ![1, 0, 0]` solves
the right-region third-order ODE, whereas `ratchetRho2 k 0 ![1, 0, 0]` fails it at every `x`. -/
theorem ratchet_rho2_printed_exponents_counterexample :
    let D : ℝ := 1; let r : ℝ := 1; let L : ℝ := 4; let a : ℝ := 1; let h : ℝ := 2
    let alpha : ℝ := h / (L / 2 + a); let beta : ℝ := h / (L / 2 - a)
    0 < D ∧ 0 < r ∧ 0 < L ∧ a ∈ Ioo (-L / 2) (L / 2) ∧ a ≠ 0 ∧ h ≠ 0 ∧
      alpha = 2 / 3 ∧ beta = 2 ∧ alpha ≠ beta ∧ (3 / 2 : ℝ) ∈ Ioo a (L / 2) ∧
      deriv (ratchetPotential L a h) (3 / 2) = -beta ∧ (ratchetGenerator r).IsMarkovGenerator ∧
      ∃ k kt : Fin 3 → ℝ, k 0 < -1 ∧ (∀ i, ratchetCharPoly1 D r alpha (k i) = 0) ∧
        (∀ i, ratchetCharPoly2 D r beta (kt i) = 0) ∧ 0 < ratchetCharPoly2 D r beta (k 0) ∧
        (∀ x, deriv (deriv (deriv (ratchetRho2 kt 0 ![1, 0, 0]))) x +
          (beta / D) * deriv (deriv (ratchetRho2 kt 0 ![1, 0, 0])) x -
          (2 * r / D) * deriv (ratchetRho2 kt 0 ![1, 0, 0]) x -
          (beta * r / D ^ 2) * ratchetRho2 kt 0 ![1, 0, 0] x = -(beta * r / D ^ 2) * 0) ∧
        (∀ x, deriv (deriv (deriv (ratchetRho2 k 0 ![1, 0, 0]))) x +
          (beta / D) * deriv (deriv (ratchetRho2 k 0 ![1, 0, 0])) x -
          (2 * r / D) * deriv (ratchetRho2 k 0 ![1, 0, 0]) x -
          (beta * r / D ^ 2) * ratchetRho2 k 0 ![1, 0, 0] x ≠ -(beta * r / D ^ 2) * 0) := by
  intro D r L a h alpha beta
  have hD : 0 < D := by norm_num [D]
  have hr : 0 < r := by norm_num [r]
  have ha : a ∈ Ioo (-L / 2) (L / 2) := by constructor <;> norm_num [L, a]
  have hα : alpha = 2 / 3 := by norm_num [alpha, L, a, h]
  have hβ : beta = 2 := by norm_num [beta, L, a, h]
  have hx_mem : (3 / 2 : ℝ) ∈ Ioo a (L / 2) := by constructor <;> norm_num [L, a]
  obtain ⟨k, hk0_lt, _, _, _, hk_root, _⟩ := exists_three_roots_ratchetCharPoly1 hD hr alpha
  obtain ⟨kt, _, _, _, _, hkt_root, _⟩ := exists_three_roots_ratchetCharPoly2 hD hr beta
  have hsq : Real.sqrt (r / D) = 1 := by norm_num [D, r]
  have hk0_m1 : k 0 < -1 := by rwa [hsq] at hk0_lt
  have hP2_pos : 0 < ratchetCharPoly2 D r beta (k 0) := by
    have hsub := ratchetCharPoly2_sub_ratchetCharPoly1 hD.ne' r alpha beta (k 0)
    rw [hk_root 0, sub_zero] at hsub
    rw [hsub, hα, hβ, show ((2 / 3 : ℝ) + 2) / D = 8 / 3 by norm_num [D],
      show r / D = 1 by norm_num [D, r]]
    nlinarith
  refine ⟨hD, hr, by norm_num [L], ha, by norm_num [a], by norm_num [h], hα, hβ,
    by rw [hα, hβ]; norm_num, hx_mem, deriv_ratchetPotential_right h hx_mem,
    isMarkovGenerator_ratchetGenerator hr.le, k, kt, hk0_m1, hk_root, hkt_root, hP2_pos,
    fun x ↦ ratchetRho2_third_ode kt 0 ![1, 0, 0] x hkt_root,
    fun x ↦ ratchetRho2_leftRoot_third_ode_ne hD hr (by rw [hα, hβ]; norm_num)
      hk0_lt (hk_root 0) x⟩

/-! ### 3. Discrepancies 2b & 3: Printed `\alpha` Instead of `\beta` (`main.tex:587, 602`) -/

/-- Printed right-region difference mode `\sigma^{(2)}_{y_1}(x)` (`main.tex:587`), dividing by
`alpha` instead of `beta` in its third exponential term. -/
def printedRatchetSigma2 (D alpha beta : ℝ) (kt d : Fin 3 → ℝ) (x : ℝ) : ℝ :=
  -(d 0 * (2 * D * kt 0 / beta + 1) * Real.exp (kt 0 * x) +
    d 1 * (2 * D * kt 1 / beta + 1) * Real.exp (kt 1 * x) +
    d 2 * (2 * D * kt 2 / alpha + 1) * Real.exp (kt 2 * x))

lemma printedRatchetSigma2_def : printedRatchetSigma2 = fun D alpha beta kt d x ↦
    -(d 0 * (2 * D * kt 0 / beta + 1) * Real.exp (kt 0 * x) +
      d 1 * (2 * D * kt 1 / beta + 1) * Real.exp (kt 1 * x) +
      d 2 * (2 * D * kt 2 / alpha + 1) * Real.exp (kt 2 * x)) := by rfl

@[simp, grind =] lemma printedRatchetSigma2_apply (D alpha beta : ℝ) (kt d : Fin 3 → ℝ) (x : ℝ) :
    printedRatchetSigma2 D alpha beta kt d x =
      -(d 0 * (2 * D * kt 0 / beta + 1) * Real.exp (kt 0 * x) +
        d 1 * (2 * D * kt 1 / beta + 1) * Real.exp (kt 1 * x) +
        d 2 * (2 * D * kt 2 / alpha + 1) * Real.exp (kt 2 * x)) := by rfl

/-- Printed right-region joint mode `\pi^{(2)}_{y_1}(x, y_0)` (`main.tex:601--602`), dividing by
`alpha` instead of `beta` in the third term of its `y₀ = false` (`0`) branch. -/
def printedRatchetPi2 (D alpha beta : ℝ) (kt : Fin 3 → ℝ) (d0 : ℝ) (d : Fin 3 → ℝ)
    (x : ℝ) (y₀ : Bool) : ℝ :=
  match y₀ with
  | true => d0 / 2 - ∑ i : Fin 3, (D * kt i * d i / beta) * Real.exp (kt i * x)
  | false =>
      d0 / 2 + d 0 * (D * kt 0 / beta + 1) * Real.exp (kt 0 * x) +
        d 1 * (D * kt 1 / beta + 1) * Real.exp (kt 1 * x) +
        d 2 * (D * kt 2 / alpha + 1) * Real.exp (kt 2 * x)

lemma printedRatchetPi2_def : printedRatchetPi2 = fun D alpha beta kt d0 d x y₀ ↦
    match y₀ with
    | true => d0 / 2 - ∑ i : Fin 3, (D * kt i * d i / beta) * Real.exp (kt i * x)
    | false =>
        d0 / 2 + d 0 * (D * kt 0 / beta + 1) * Real.exp (kt 0 * x) +
          d 1 * (D * kt 1 / beta + 1) * Real.exp (kt 1 * x) +
          d 2 * (D * kt 2 / alpha + 1) * Real.exp (kt 2 * x) := by rfl

@[simp, grind =] lemma printedRatchetPi2_apply (D alpha beta : ℝ) (kt : Fin 3 → ℝ) (d0 : ℝ)
    (d : Fin 3 → ℝ) (x : ℝ) (y₀ : Bool) :
    printedRatchetPi2 D alpha beta kt d0 d x y₀ =
      match y₀ with
      | true => d0 / 2 - ∑ i : Fin 3, (D * kt i * d i / beta) * Real.exp (kt i * x)
      | false =>
          d0 / 2 + d 0 * (D * kt 0 / beta + 1) * Real.exp (kt 0 * x) +
            d 1 * (D * kt 1 / beta + 1) * Real.exp (kt 1 * x) +
            d 2 * (D * kt 2 / alpha + 1) * Real.exp (kt 2 * x) := by rfl

/-- On the `y₀ = true` (`1`) branch, `printedRatchetPi2` agrees identically with `ratchetPi2`. -/
theorem printedRatchetPi2_true (D alpha beta : ℝ) (kt : Fin 3 → ℝ) (d0 : ℝ) (d : Fin 3 → ℝ)
    (x : ℝ) :
    printedRatchetPi2 D alpha beta kt d0 d x true = ratchetPi2 D beta kt d0 d x true := by
  simp only [printedRatchetPi2_apply, ratchetPi2_apply]

/-- Right-region integrated relation (the `α ↦ -β` counterpart of `\eqref{eq:fixingsigma}`). -/
theorem ratchetRho2_ode_fixingsigma {D beta : ℝ} (kt : Fin 3 → ℝ) (d0 : ℝ) (d : Fin 3 → ℝ)
    (x : ℝ) (hD : D ≠ 0) (hb : beta ≠ 0) :
    deriv (ratchetRho2 kt d0 d) x =
      (-beta / (2 * D)) * (ratchetRho2 kt d0 d x + ratchetSigma2 D beta kt d x - d0) := by
  have h1 :=
    ratchetRho1_ode_fixingsigma (D := D) (alpha := -beta) kt d0 d x hD (neg_ne_zero.mpr hb)
  have hrho : ratchetRho2 kt d0 d = ratchetRho1 kt d0 d := by
    ext z; simp [ratchetRho2_apply, ratchetRho1_apply]
  rw [hrho, ratchetSigma2_eq_ratchetSigma1]; exact h1

/-- When `D ≠ 0`, `alpha ≠ 0`, `beta ≠ 0`, `alpha ≠ beta`, and `kt 2 ≠ 0`, `printedRatchetPi2`
violates `\pi^{(2)}(x, 1) + \pi^{(2)}(x, 0) = \rho^{(2)}(x)` at every `x : ℝ`. -/
theorem printedRatchetPi2_sum_ne_ratchetRho2 {D alpha beta : ℝ} (hD : D ≠ 0) (ha : alpha ≠ 0)
    (hb : beta ≠ 0) (hab : alpha ≠ beta) {kt : Fin 3 → ℝ} (hkt2 : kt 2 ≠ 0) (x : ℝ) :
    printedRatchetPi2 D alpha beta kt 0 ![0, 0, 1] x true +
      printedRatchetPi2 D alpha beta kt 0 ![0, 0, 1] x false ≠
      ratchetRho2 kt 0 ![0, 0, 1] x := by
  intro heq
  simp only [printedRatchetPi2_apply, ratchetRho2_apply, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, zero_mul, mul_zero, zero_div, zero_add, add_zero, one_mul, mul_one] at heq
  have hsub : (-(D * kt 2 / beta) + (D * kt 2 / alpha + 1) - 1) * Real.exp (kt 2 * x) = 0 := by
    linarith
  rw [show -(D * kt 2 / beta) + (D * kt 2 / alpha + 1) - 1 =
      D * kt 2 * (beta - alpha) / (alpha * beta) by field_simp; ring] at hsub
  have hnum : D * kt 2 * (beta - alpha) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hD hkt2) (sub_ne_zero.mpr hab.symm)
  exact mul_ne_zero (div_ne_zero hnum (mul_ne_zero ha hb)) (Real.exp_pos _).ne' hsub

/-- When `0 < D`, `0 < r`, `alpha ≠ 0`, `beta ≠ 0`, `alpha ≠ beta`, and `kt 2 > √(r / D)` is a
root of `ratchetCharPoly2 D r beta`, `printedRatchetPi2` fails the right-region coupled backward
ODE `D ∂²_x \pi^{(2)}(x, 0) + r (\pi^{(2)}(x, 1) - \pi^{(2)}(x, 0)) = 0` at every `x : ℝ`. -/
theorem printedRatchetPi2_false_ode_ne {D r alpha beta : ℝ} (hD : 0 < D) (hr : 0 < r)
    (ha : alpha ≠ 0) (hb : beta ≠ 0) (hab : alpha ≠ beta) {kt : Fin 3 → ℝ}
    (hkt2_gt : Real.sqrt (r / D) < kt 2) (hkt2_root : ratchetCharPoly2 D r beta (kt 2) = 0)
    (x : ℝ) :
    D * deriv (deriv (fun z ↦ printedRatchetPi2 D alpha beta kt 0 ![0, 0, 1] z false)) x +
      r * (printedRatchetPi2 D alpha beta kt 0 ![0, 0, 1] x true -
        printedRatchetPi2 D alpha beta kt 0 ![0, 0, 1] x false) ≠ 0 := by
  have hfnF : (fun z ↦ printedRatchetPi2 D alpha beta kt 0 ![0, 0, 1] z false) =
      fun z ↦ (D * kt 2 / alpha + 1) * Real.exp (kt 2 * z) := by
    ext z; simp [printedRatchetPi2_apply]
  have hd1 : deriv (fun z ↦ printedRatchetPi2 D alpha beta kt 0 ![0, 0, 1] z false) =
      fun z ↦ ((D * kt 2 / alpha + 1) * kt 2) * Real.exp (kt 2 * z) := by
    rw [hfnF, deriv_const_mul_exp]
  have hd2 : deriv (deriv (fun z ↦ printedRatchetPi2 D alpha beta kt 0 ![0, 0, 1] z false)) x =
      ((D * kt 2 / alpha + 1) * kt 2 ^ 2) * Real.exp (kt 2 * x) := by
    rw [hd1, deriv_const_mul_exp]; ring
  have hT : printedRatchetPi2 D alpha beta kt 0 ![0, 0, 1] x true =
      -(D * kt 2 / beta) * Real.exp (kt 2 * x) := by
    simp [printedRatchetPi2_apply, Fin.sum_univ_three]
  have hF : printedRatchetPi2 D alpha beta kt 0 ![0, 0, 1] x false =
      (D * kt 2 / alpha + 1) * Real.exp (kt 2 * x) := congrFun hfnF x
  have hP : kt 2 ^ 3 + (beta / D) * kt 2 ^ 2 - (2 * r / D) * kt 2 - beta * r / D ^ 2 = 0 := by
    simpa only [ratchetCharPoly2_apply] using hkt2_root
  have hlhs :
      D * deriv (deriv (fun z ↦ printedRatchetPi2 D alpha beta kt 0 ![0, 0, 1] z false)) x +
        r * (printedRatchetPi2 D alpha beta kt 0 ![0, 0, 1] x true -
          printedRatchetPi2 D alpha beta kt 0 ![0, 0, 1] x false) =
      (D * kt 2 ^ 2 - r) * (D * kt 2 * (beta - alpha) / (alpha * beta)) *
        Real.exp (kt 2 * x) := by
    have hD0 : D ≠ 0 := hD.ne'
    rw [hd2, hT, hF]
    have hcancel : D * ((D * kt 2 / alpha + 1) * kt 2 ^ 2) +
        r * (-(D * kt 2 / beta) - (D * kt 2 / alpha + 1)) -
        (D * kt 2 ^ 2 - r) * (D * kt 2 * (beta - alpha) / (alpha * beta)) =
        (D ^ 2 / beta) *
          (kt 2 ^ 3 + (beta / D) * kt 2 ^ 2 - (2 * r / D) * kt 2 - beta * r / D ^ 2) := by
      field_simp; ring
    rw [hP, mul_zero] at hcancel
    linear_combination Real.exp (kt 2 * x) * hcancel
  have hq_pos : 0 < Real.sqrt (r / D) := Real.sqrt_pos.mpr (div_pos hr hD)
  have hkt2_pos : 0 < kt 2 := lt_trans hq_pos hkt2_gt
  have hsq : Real.sqrt (r / D) ^ 2 = r / D := Real.sq_sqrt (div_pos hr hD).le
  have hsq_gt : r / D < kt 2 ^ 2 := by nlinarith
  have hfactor1 : D * kt 2 ^ 2 - r ≠ 0 := by
    have hgt : r < D * kt 2 ^ 2 :=
      calc r = D * (r / D) := by field_simp
        _ < D * kt 2 ^ 2 := mul_lt_mul_of_pos_left hsq_gt hD
    linarith
  have hfactor2 : D * kt 2 * (beta - alpha) / (alpha * beta) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero hD.ne' hkt2_pos.ne') (sub_ne_zero.mpr hab.symm))
      (mul_ne_zero ha hb)
  rw [hlhs]
  exact mul_ne_zero (mul_ne_zero hfactor1 hfactor2) (Real.exp_pos _).ne'

/-- When `D ≠ 0`, `alpha ≠ 0`, `alpha ≠ beta`, and `kt 2 ≠ 0`, `printedRatchetSigma2` violates the
right-region integrated relation (`\eqref{eq:fixingsigma}` with `α ↦ -β`) everywhere. -/
theorem printedRatchetSigma2_fixingsigma_ne {D alpha beta : ℝ} (hD : D ≠ 0) (ha : alpha ≠ 0)
    (hab : alpha ≠ beta) {kt : Fin 3 → ℝ} (hkt2 : kt 2 ≠ 0) (x : ℝ) :
    deriv (ratchetRho2 kt 0 ![0, 0, 1]) x ≠
      (-beta / (2 * D)) * (ratchetRho2 kt 0 ![0, 0, 1] x +
        printedRatchetSigma2 D alpha beta kt ![0, 0, 1] x - 0) := by
  intro heq
  have hd1 : deriv (ratchetRho2 kt 0 ![0, 0, 1]) x = kt 2 * Real.exp (kt 2 * x) := by
    rw [ratchetRho2_basis2_eq, deriv_exp_mul]
  have hrho : ratchetRho2 kt 0 ![0, 0, 1] x = Real.exp (kt 2 * x) := by rw [ratchetRho2_basis2_eq]
  have hsig : printedRatchetSigma2 D alpha beta kt ![0, 0, 1] x =
      -(2 * D * kt 2 / alpha + 1) * Real.exp (kt 2 * x) := by
    simp only [printedRatchetSigma2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  rw [hd1, hrho, hsig] at heq
  have hsub : ((-beta / (2 * D)) * (1 + -(2 * D * kt 2 / alpha + 1)) - kt 2) *
      Real.exp (kt 2 * x) = 0 := by linarith
  rw [show (-beta / (2 * D)) * (1 + -(2 * D * kt 2 / alpha + 1)) - kt 2 =
      kt 2 * (beta - alpha) / alpha by field_simp; ring] at hsub
  exact mul_ne_zero (div_ne_zero (mul_ne_zero hkt2 (sub_ne_zero.mpr hab.symm)) ha)
    (Real.exp_pos _).ne' hsub

/-- Counterexample for `\label{eq:solutionsigmarho}` (`main.tex:587`) and `\label{eq:solutionpi}`
(`main.tex:602`) at `(D = 1, r = 1, L = 4, a = 1, h = 2)` (`α = 2 / 3 ≠ 2 = β`): repaired
`ratchetPi2` and `ratchetSigma2` satisfy all right-region identities, whereas `printedRatchetPi2`
and `printedRatchetSigma2` fail them at every `x : ℝ`. -/
theorem ratchet_alpha_for_beta_printed_counterexample :
    let D : ℝ := 1; let r : ℝ := 1; let L : ℝ := 4; let a : ℝ := 1; let h : ℝ := 2
    let alpha : ℝ := h / (L / 2 + a); let beta : ℝ := h / (L / 2 - a)
    0 < D ∧ 0 < r ∧ 0 < L ∧ a ∈ Ioo (-L / 2) (L / 2) ∧ a ≠ 0 ∧ h ≠ 0 ∧
      alpha = 2 / 3 ∧ beta = 2 ∧ alpha ≠ beta ∧ (3 / 2 : ℝ) ∈ Ioo a (L / 2) ∧
      deriv (ratchetPotential L a h) (3 / 2) = -beta ∧ (ratchetGenerator r).IsMarkovGenerator ∧
      ∃ kt : Fin 3 → ℝ, 1 < kt 2 ∧ (∀ i, ratchetCharPoly2 D r beta (kt i) = 0) ∧
        (∀ x, ratchetPi2 D beta kt 0 ![0, 0, 1] x true +
          ratchetPi2 D beta kt 0 ![0, 0, 1] x false = ratchetRho2 kt 0 ![0, 0, 1] x) ∧
        (∀ x y₀, D * deriv (deriv (fun z ↦ ratchetPi2 D beta kt 0 ![0, 0, 1] z y₀)) x +
          (if y₀ then beta else 0) * deriv (fun z ↦ ratchetPi2 D beta kt 0 ![0, 0, 1] z y₀) x +
          ∑ y', ratchetGenerator r y₀ y' * ratchetPi2 D beta kt 0 ![0, 0, 1] x y' = 0) ∧
        (∀ x, deriv (ratchetRho2 kt 0 ![0, 0, 1]) x =
          (-beta / (2 * D)) * (ratchetRho2 kt 0 ![0, 0, 1] x +
            ratchetSigma2 D beta kt ![0, 0, 1] x - 0)) ∧
        (∀ x, printedRatchetPi2 D alpha beta kt 0 ![0, 0, 1] x true +
          printedRatchetPi2 D alpha beta kt 0 ![0, 0, 1] x false ≠
          ratchetRho2 kt 0 ![0, 0, 1] x) ∧
        (∀ x, D * deriv (deriv (fun z ↦
              printedRatchetPi2 D alpha beta kt 0 ![0, 0, 1] z false)) x +
          r * (printedRatchetPi2 D alpha beta kt 0 ![0, 0, 1] x true -
            printedRatchetPi2 D alpha beta kt 0 ![0, 0, 1] x false) ≠ 0) ∧
        (∀ x, deriv (ratchetRho2 kt 0 ![0, 0, 1]) x ≠
          (-beta / (2 * D)) * (ratchetRho2 kt 0 ![0, 0, 1] x +
            printedRatchetSigma2 D alpha beta kt ![0, 0, 1] x - 0)) := by
  intro D r L a h alpha beta
  have hD : 0 < D := by norm_num [D]
  have hr : 0 < r := by norm_num [r]
  have ha : a ∈ Ioo (-L / 2) (L / 2) := by constructor <;> norm_num [L, a]
  have hα : alpha = 2 / 3 := by norm_num [alpha, L, a, h]
  have hβ : beta = 2 := by norm_num [beta, L, a, h]
  have hα0 : alpha ≠ 0 := by rw [hα]; norm_num
  have hβ0 : beta ≠ 0 := by rw [hβ]; norm_num
  have hαβ : alpha ≠ beta := by rw [hα, hβ]; norm_num
  have hx_mem : (3 / 2 : ℝ) ∈ Ioo a (L / 2) := by constructor <;> norm_num [L, a]
  obtain ⟨kt, _, _, _, hkt2_gt, hkt_root, _⟩ := exists_three_roots_ratchetCharPoly2 hD hr beta
  have hsq : Real.sqrt (r / D) = 1 := by norm_num [D, r]
  have hkt2_gt1 : 1 < kt 2 := by rwa [hsq] at hkt2_gt
  have hkt2_ne : kt 2 ≠ 0 := by linarith
  refine ⟨hD, hr, by norm_num [L], ha, by norm_num [a], by norm_num [h], hα, hβ, hαβ, hx_mem,
    deriv_ratchetPotential_right h hx_mem, isMarkovGenerator_ratchetGenerator hr.le, kt,
    hkt2_gt1, hkt_root,
    fun x ↦ ratchetPi2_true_add_false D beta kt 0 ![0, 0, 1] x,
    fun x y₀ ↦ ratchetPi2_ode kt 0 ![0, 0, 1] x y₀ hD.ne' hβ0 hkt_root,
    fun x ↦ ratchetRho2_ode_fixingsigma kt 0 ![0, 0, 1] x hD.ne' hβ0,
    fun x ↦ printedRatchetPi2_sum_ne_ratchetRho2 hD.ne' hα0 hβ0 hαβ hkt2_ne x,
    fun x ↦ printedRatchetPi2_false_ode_ne hD hr hα0 hβ0 hαβ hkt2_gt (hkt_root 2) x,
    fun x ↦ printedRatchetSigma2_fixingsigma_ne hD.ne' hα0 hαβ hkt2_ne x⟩

/-! ### 4. Discrepancy 4: Printed Integral `\pi^\sigma_n` in `c^\sigma_n` (`main.tex:690`) -/

/-- Strict positivity `0 < c^\sigma_n` for `Pr` supported on `(-L / 2, L / 2)` and
`0 < D, 0 < r, 0 < L`. -/
theorem resettingPrefactor_pos {Pr : Measure ℝ} [IsProbabilityMeasure Pr] {D r L : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide) (n : ℕ)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) : 0 < resettingPrefactor Pr D r L s n := by
  rw [resettingPrefactor_apply]
  have hq_pos : 0 < 1 - (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
      Real.cosh (resettingInvLength D r * L / 2) :=
    sub_pos.mpr ((div_lt_one (Real.cosh_pos _)).mpr
      (integral_cosh_resettingInvLength_lt hD hr hL hPr))
  exact mul_pos (integral_resettingJointZero_pos hD hr hL s hPr) (pow_pos hq_pos n)

/-- For any `n ≥ 1` and `Pr` supported in `(-L / 2, L / 2)`, replacing `\pi^\sigma_0` with
`\pi^\sigma_n` inside the integral for `c^\sigma_n` (`main.tex:690`) strictly underestimates
`resettingPrefactor Pr D r L s n`. -/
theorem resettingPrefactor_printed_integral_lt {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide) {n : ℕ} (hn : 1 ≤ n)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) :
    (1 - (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
        Real.cosh (resettingInvLength D r * L / 2)) ^ n *
      (∫ x', resettingJoint Pr D r L s n x' ∂Pr) < resettingPrefactor Pr D r L s n := by
  have hIcc : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2) := hPr.mono fun _ hx ↦ Ioo_subset_Icc_self hx
  have hC_ge := one_le_integral_cosh_resettingInvLength D r hIcc
  have hC_lt := integral_cosh_resettingInvLength_lt hD hr hL hPr
  set q := 1 - (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
      Real.cosh (resettingInvLength D r * L / 2)
  have hq0 : 0 < q := sub_pos.mpr ((div_lt_one (Real.cosh_pos _)).mpr hC_lt)
  have hq1 : q < 1 := sub_lt_self 1 (div_pos (by linarith) (Real.cosh_pos _))
  have hqn_lt : q ^ n < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  rw [integral_resettingJoint_eq_resettingPrefactor s n hIcc]
  calc q ^ n * resettingPrefactor Pr D r L s n
      < 1 * resettingPrefactor Pr D r L s n :=
        mul_lt_mul_of_pos_right hqn_lt (resettingPrefactor_pos hD hr hL s n hPr)
    _ = resettingPrefactor Pr D r L s n := one_mul _

/-- Counterexample for `main.tex:690` on the Figure 7 caption parameter regime
`(D = 1, r = 2, L = 1, P_r = \delta_{1/5}, \sigma = -1, n = 1)`. -/
theorem resettingPrefactor_printed_integral_counterexample :
    let Pr : Measure ℝ := Measure.dirac (1 / 5)
    (∀ᵐ x' ∂Pr, x' ∈ Ioo (-(1 : ℝ) / 2) (1 / 2)) ∧
      0 < resettingPrefactor Pr 1 2 1 .left 1 ∧
      (1 - (∫ x', Real.cosh (resettingInvLength 1 2 * x') ∂Pr) /
          Real.cosh (resettingInvLength 1 2 * 1 / 2)) ^ 1 *
        (∫ x', resettingJoint Pr 1 2 1 .left 1 x' ∂Pr) ≠
        resettingPrefactor Pr 1 2 1 .left 1 := by
  intro Pr
  have hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-(1 : ℝ) / 2) (1 / 2) := by
    rw [ae_dirac_eq, Filter.eventually_pure]; norm_num
  exact ⟨hPr, resettingPrefactor_pos one_pos (by norm_num) one_pos .left 1 hPr,
    (resettingPrefactor_printed_integral_lt one_pos (by norm_num) one_pos .left le_rfl hPr).ne⟩

/-! ### 5. Discrepancy 6: Confining Ratchet Conditional Splitting > 1 / 2 (`main.tex:622`) -/

private lemma const_add_mul_exp_props (A B k d : ℝ) :
    ContDiff ℝ 2 (fun x ↦ A + B * Real.exp (k * x + d)) ∧
      (∀ x, HasDerivAt (fun z ↦ A + B * Real.exp (k * z + d))
        (B * k * Real.exp (k * x + d)) x) ∧
      (∀ x, HasDerivAt (deriv (fun z ↦ A + B * Real.exp (k * z + d)))
        (B * k ^ 2 * Real.exp (k * x + d)) x) := by
  have hlin : ∀ z, HasDerivAt (fun t ↦ k * t + d) k z := fun z ↦
    (((hasDerivAt_id z).const_mul k).add_const d).congr_deriv (by ring)
  have hd1 : ∀ x, HasDerivAt (fun z ↦ A + B * Real.exp (k * z + d))
      (B * k * Real.exp (k * x + d)) x := fun x ↦
    ((((hlin x).exp).const_mul B).const_add A).congr_deriv (by ring)
  have hcd : ContDiff ℝ 2 (fun x ↦ A + B * Real.exp (k * x + d)) :=
    contDiff_const.add
      (contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).add
        contDiff_const)))
  refine ⟨hcd, hd1, fun x ↦ ?_⟩
  rw [show deriv (fun z ↦ A + B * Real.exp (k * z + d)) =
      fun z ↦ B * k * Real.exp (k * z + d) from funext fun z ↦ (hd1 z).deriv]
  exact (((hlin x).exp).const_mul (B * k)).congr_deriv (by ring)

private lemma w0_quad_props (r : ℝ) :
    ContDiff ℝ 2 (fun x : ℝ ↦ (1 - x) / 2 + (r / 2) * (1 - x ^ 2)) ∧
      (∀ x, HasDerivAt (fun z : ℝ ↦ (1 - z) / 2 + (r / 2) * (1 - z ^ 2))
        (-1 / 2 - r * x) x) ∧
      (∀ x, HasDerivAt (deriv (fun z : ℝ ↦ (1 - z) / 2 + (r / 2) * (1 - z ^ 2))) (-r) x) := by
  have hcd : ContDiff ℝ 2 (fun x : ℝ ↦ (1 - x) / 2 + (r / 2) * (1 - x ^ 2)) :=
    ((contDiff_const.sub contDiff_id).div_const 2).add
      (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2)))
  have hd1 : ∀ x, HasDerivAt (fun z : ℝ ↦ (1 - z) / 2 + (r / 2) * (1 - z ^ 2))
      (-1 / 2 - r * x) x := fun x ↦ by
    have ha : HasDerivAt (fun z : ℝ ↦ (1 - z) / 2) (-1 / 2) x :=
      (((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).div_const 2).congr_deriv
        (by norm_num)
    have hb : HasDerivAt (fun z : ℝ ↦ (r / 2) * (1 - z ^ 2)) (-r * x) x :=
      (((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id x).pow 2)).const_mul
        (r / 2)).congr_deriv (by dsimp [id]; ring)
    exact (ha.add hb).congr_deriv (by ring)
  refine ⟨hcd, hd1, fun x ↦ ?_⟩
  rw [show deriv (fun z : ℝ ↦ (1 - z) / 2 + (r / 2) * (1 - z ^ 2)) =
      fun z : ℝ ↦ -1 / 2 - r * z from funext fun z ↦ (hd1 z).deriv]
  simpa using ((hasDerivAt_const x (-1 / 2 : ℝ)).fun_sub
    ((hasDerivAt_id x).const_mul r)).congr_deriv (by ring)

private def subF2 (x : ℝ) : ℝ :=
  (4 / 7) * Real.exp (-1 / 2) + (-(4 / 7)) * Real.exp ((7 / 4) * x + -(9 / 4))

private def subF1 (x : ℝ) : ℝ :=
  (subF2 (-1 / 2) - (4 / 25) * Real.exp (-25 / 8)) +
    (4 / 25) * Real.exp (-(25 / 4) * x + -(25 / 4))

private lemma sub_ratchet_left_bound :
    (11 / 20 : ℝ) <
      ratchetJointLeft 1 (1 / 1000) 2 (-1 / 2) (-3) true 0 true +
        ratchetJointLeft 1 (1 / 1000) 2 (-1 / 2) (-3) true 0 false := by
  have hexp_half_gt : (1648 / 1000 : ℝ) < Real.exp (1 / 2) := by
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_one_gt_d9, Real.exp_pos (1 / 2 : ℝ)]
  have hexp_half_lt : Real.exp (1 / 2) < 1649 / 1000 := by
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
  have hexp_nhalf_gt : (1000 / 1649 : ℝ) < Real.exp (-1 / 2) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.exp_neg]
    calc (1000 / 1649 : ℝ) = (1649 / 1000 : ℝ)⁻¹ := by norm_num
      _ < (Real.exp (1 / 2))⁻¹ := (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr hexp_half_lt
  have hexp_nhalf_lt : Real.exp (-1 / 2) < 1000 / 1648 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.exp_neg]
    calc (Real.exp (1 / 2))⁻¹ < (1648 / 1000 : ℝ)⁻¹ :=
        (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr hexp_half_gt
      _ = 1000 / 1648 := by norm_num
  have hexp_9_4_gt : (9 : ℝ) < Real.exp (9 / 4) := by
    have h14 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
    have he2 : (27 / 10 : ℝ) ^ 2 < Real.exp 2 := by
      rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
      nlinarith [Real.exp_one_gt_d9]
    have he94 : Real.exp (9 / 4) = Real.exp 2 * Real.exp (1 / 4) := by
      rw [← Real.exp_add]; norm_num
    rw [he94]; nlinarith
  have hexp_n9_4_lt : Real.exp (-9 / 4) < 1 / 9 := by
    rw [show (-9 / 4 : ℝ) = -(9 / 4) by norm_num, Real.exp_neg]
    calc (Real.exp (9 / 4))⁻¹ < (9 : ℝ)⁻¹ :=
        (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr hexp_9_4_gt
      _ = 1 / 9 := by norm_num
  have hexp_25_8_lt : Real.exp (25 / 8) < 81 := by
    have he4 : Real.exp 4 < 81 := by
      rw [show Real.exp 4 = Real.exp 1 ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
      have hsq : Real.exp 1 ^ 2 < (272 / 100 : ℝ) ^ 2 := by
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
      have h4 : (Real.exp 1 ^ 2) ^ 2 < ((272 / 100 : ℝ) ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (Real.exp 1)]
      linarith [show (Real.exp 1 ^ 2) ^ 2 = Real.exp 1 ^ 4 by ring,
        show (((272 / 100 : ℝ) ^ 2) ^ 2) < 81 by norm_num]
    exact (Real.exp_lt_exp.mpr (by norm_num)).trans he4
  have hexp_n25_8_gt : (1 / 81 : ℝ) < Real.exp (-25 / 8) := by
    rw [show (-25 / 8 : ℝ) = -(25 / 8) by norm_num, Real.exp_neg]
    calc (1 / 81 : ℝ) = (81 : ℝ)⁻¹ := by norm_num
      _ < (Real.exp (25 / 8))⁻¹ := (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr hexp_25_8_lt
  have hF2_val : ∀ x, subF2 x = (4 / 7) * (Real.exp (-1 / 2) - Real.exp ((7 / 4) * x - 9 / 4)) :=
    fun x ↦ by dsimp [subF2]; ring_nf
  have hF1_val : ∀ x, subF1 x =
      subF2 (-1 / 2) + (4 / 25) * (Real.exp (-(25 / 4) * (x + 1)) - Real.exp (-25 / 8)) :=
    fun x ↦ by dsimp [subF1]; ring_nf
  let N : ℝ := subF1 (-1)
  have hF2_half_pos : 0 < subF2 (-1 / 2) := by
    rw [hF2_val]; exact mul_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num)))
  have hN_pos : 0 < N := by
    dsimp [N]; rw [hF1_val]
    have h1 : 0 < Real.exp (-(25 / 4) * ((-1 : ℝ) + 1)) - Real.exp (-25 / 8) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))
    linarith
  have hN_lt_one : N < 1 := by
    dsimp [N]; rw [hF1_val, hF2_val]
    have h1 : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h2 : Real.exp (-(25 / 4) * ((-1 : ℝ) + 1)) = 1 := by norm_num
    nlinarith [Real.exp_pos (-25 / 8), Real.exp_pos ((7 / 4 : ℝ) * (-1 / 2) - 9 / 4)]
  have hN_lt_bd : N < 9134 / 18025 := by
    dsimp [N]; rw [hF1_val, hF2_val]
    have h2 : Real.exp (-(25 / 4) * ((-1 : ℝ) + 1)) = 1 := by norm_num
    have h3 : 0 < Real.exp ((7 / 4 : ℝ) * (-1 / 2) - 9 / 4) := Real.exp_pos _
    have h4 : 0 < Real.exp (-25 / 8) := Real.exp_pos _
    linarith
  have hF2_0_gt : (29404 / 103887 : ℝ) < subF2 0 := by
    rw [hF2_val]; norm_num; linarith
  have hratio_gt : (11 / 20 : ℝ) < subF2 0 / N := by
    rw [lt_div_iff₀ hN_pos]
    have h1 : (11 / 20 : ℝ) * N < (11 / 20 : ℝ) * (9134 / 18025) := by linarith
    linarith [show (11 / 20 : ℝ) * (9134 / 18025) < 29404 / 103887 by norm_num]
  have hpF1 := const_add_mul_exp_props (subF2 (-1 / 2) - (4 / 25) * Real.exp (-25 / 8))
    (4 / 25) (-(25 / 4)) (-(25 / 4))
  have hpF2 := const_add_mul_exp_props ((4 / 7) * Real.exp (-1 / 2))
    (-(4 / 7)) (7 / 4) (-(9 / 4))
  let u₁ : ℝ → Bool → ℝ := fun x y₀ ↦ if y₀ then subF1 x / N else 0
  let u₂ : ℝ → Bool → ℝ := fun x y₀ ↦ if y₀ then subF2 x / N else 0
  have hu₁_cd : ∀ y₀, ContDiff ℝ 2 (fun x ↦ u₁ x y₀) := fun y₀ ↦ by
    cases y₀
    · exact contDiff_const
    · exact hpF1.1.div_const N
  have hu₂_cd : ∀ y₀, ContDiff ℝ 2 (fun x ↦ u₂ x y₀) := fun y₀ ↦ by
    cases y₀
    · exact contDiff_const
    · exact hpF2.1.div_const N
  have ha : (-1 / 2 : ℝ) ∈ Ioo (-(2 : ℝ) / 2) (2 / 2) := by norm_num
  have hsub := le_ratchetJointLeft_of_piecewise_subsolution (D := 1) (r := 1 / 1000) (L := 2)
    (a := -1 / 2) (h := -3) one_pos (by norm_num) ha true hu₁_cd hu₂_cd
    (fun x hx y₀ ↦ by
      have hx1 : -1 < x := by linarith [hx.1]
      have hx2 : x < -1 / 2 := hx.2
      have hF1_le : subF1 x ≤ N := by
        rw [hF1_val]; dsimp [N]; rw [hF1_val]
        have hexp : Real.exp (-(25 / 4) * (x + 1)) ≤ Real.exp (-(25 / 4) * ((-1 : ℝ) + 1)) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith
      have hF1_nn : 0 ≤ subF1 x := by
        rw [hF1_val]
        have h1 : Real.exp (-25 / 8) ≤ Real.exp (-(25 / 4) * (x + 1)) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith
      have hsum_y : ∑ y', ratchetGenerator (1 / 1000) y₀ y' * u₁ x y' =
          ratchetGenerator (1 / 1000) y₀ true * (subF1 x / N) := by
        simp [u₁]
      rw [hsum_y]
      cases y₀
      · have h0 : (fun z ↦ u₁ z false) = fun _ ↦ 0 := rfl
        rw [h0]; simp only [deriv_const', mul_zero, add_zero, zero_add,
          ratchetGenerator_apply, Bool.false_eq_true, ↓reduceIte]
        exact mul_nonneg (by norm_num) (div_nonneg hF1_nn hN_pos.le)
      · have hd1 : deriv (fun z ↦ u₁ z true) x =
            ((4 / 25) * -(25 / 4) * Real.exp (-(25 / 4) * x + -(25 / 4))) / N :=
          ((hpF1.2.1 x).div_const N).deriv
        have hd2 : deriv (deriv (fun z ↦ u₁ z true)) x =
            ((4 / 25) * (-(25 / 4)) ^ 2 * Real.exp (-(25 / 4) * x + -(25 / 4))) / N := by
          have hfeq : deriv (fun z ↦ u₁ z true) =
              fun z ↦ (deriv subF1 z) / N := funext fun z ↦ by
            have h1 := ((hpF1.2.1 z).div_const N).deriv
            have h2 := (hpF1.2.1 z).deriv
            exact h1.trans (congrArg (· / N) h2.symm)
          rw [hfeq]; exact ((hpF1.2.2 x).div_const N).deriv
        rw [hd1, hd2, ratchetGenerator_apply]
        have hdrift : -((-3 : ℝ) / (2 / 2 + -1 / 2)) = 6 := by norm_num
        simp only [↓reduceIte, hdrift]
        have hexp_ge : Real.exp (-25 / 8) ≤ Real.exp (-(25 / 4) * x + -(25 / 4)) :=
          Real.exp_le_exp.mpr (by linarith)
        have heq_rew :
            (1 : ℝ) * ((4 / 25) * (-(25 / 4)) ^ 2 * Real.exp (-(25 / 4) * x + -(25 / 4)) / N) +
              6 * ((4 / 25) * -(25 / 4) * Real.exp (-(25 / 4) * x + -(25 / 4)) / N) +
              (-(1 / 1000)) * (subF1 x / N) =
            ((1 / 4) * Real.exp (-(25 / 4) * x + -(25 / 4)) - (1 / 1000) * subF1 x) / N := by
          ring
        rw [heq_rew]
        refine div_nonneg ?_ hN_pos.le
        have hF1_lt1 : subF1 x < 1 := hF1_le.trans_lt hN_lt_one
        nlinarith [hexp_n25_8_gt])
    (fun x hx y₀ ↦ by
      have hx1 : -1 / 2 ≤ x := hx.1
      have hx2 : x ≤ 1 := by linarith [hx.2]
      have hF2_le : subF2 x ≤ N := by
        have h1 : subF2 x ≤ subF2 (-1 / 2) := by
          rw [hF2_val, hF2_val]; gcongr
        have h2 : subF2 (-1 / 2) ≤ N := by
          dsimp [N]; rw [hF1_val]
          have hpos : 0 ≤ Real.exp (-(25 / 4) * ((-1 : ℝ) + 1)) - Real.exp (-25 / 8) :=
            sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num))
          linarith
        exact h1.trans h2
      have hF2_nn : 0 ≤ subF2 x := by
        rw [hF2_val]
        have h1 : Real.exp ((7 / 4) * x - 9 / 4) ≤ Real.exp (-1 / 2) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith
      have hsum_y : ∑ y', ratchetGenerator (1 / 1000) y₀ y' * u₂ x y' =
          ratchetGenerator (1 / 1000) y₀ true * (subF2 x / N) := by
        simp [u₂]
      rw [hsum_y]
      cases y₀
      · have h0 : (fun z ↦ u₂ z false) = fun _ ↦ 0 := rfl
        rw [h0]; simp only [deriv_const', mul_zero, add_zero, zero_add,
          ratchetGenerator_apply, Bool.false_eq_true, ↓reduceIte]
        exact mul_nonneg (by norm_num) (div_nonneg hF2_nn hN_pos.le)
      · have hd1 : deriv (fun z ↦ u₂ z true) x =
            (-(4 / 7) * (7 / 4) * Real.exp ((7 / 4) * x + -(9 / 4))) / N :=
          ((hpF2.2.1 x).div_const N).deriv
        have hd2 : deriv (deriv (fun z ↦ u₂ z true)) x =
            (-(4 / 7) * (7 / 4) ^ 2 * Real.exp ((7 / 4) * x + -(9 / 4))) / N := by
          have hfeq : deriv (fun z ↦ u₂ z true) =
              fun z ↦ (deriv subF2 z) / N := funext fun z ↦ by
            have h1 := ((hpF2.2.1 z).div_const N).deriv
            have h2 := (hpF2.2.1 z).deriv
            exact h1.trans (congrArg (· / N) h2.symm)
          rw [hfeq]; exact ((hpF2.2.2 x).div_const N).deriv
        rw [hd1, hd2, ratchetGenerator_apply]
        have hdrift : (-3 : ℝ) / (2 / 2 - -1 / 2) = -2 := by norm_num
        simp only [↓reduceIte, hdrift]
        have hexp_ge : Real.exp (-25 / 8) ≤ Real.exp ((7 / 4) * x + -(9 / 4)) :=
          Real.exp_le_exp.mpr (by linarith)
        have heq_rew :
            (1 : ℝ) * (-(4 / 7) * (7 / 4) ^ 2 * Real.exp ((7 / 4) * x + -(9 / 4)) / N) +
              (-2) * (-(4 / 7) * (7 / 4) * Real.exp ((7 / 4) * x + -(9 / 4)) / N) +
              (-(1 / 1000)) * (subF2 x / N) =
            ((1 / 4) * Real.exp ((7 / 4) * x + -(9 / 4)) - (1 / 1000) * subF2 x) / N := by
          ring
        rw [heq_rew]
        refine div_nonneg ?_ hN_pos.le
        have hF2_lt1 : subF2 x < 1 := hF2_le.trans_lt hN_lt_one
        nlinarith [hexp_n25_8_gt])
    (fun y₀ ↦ by
      cases y₀
      · rfl
      · simp only [u₁, u₂, ↓reduceIte]; rw [hF1_val]; norm_num)
    (fun y₀ ↦ by
      cases y₀
      · rfl
      · have h1 : deriv (fun z ↦ u₁ z true) (-1 / 2) =
            ((4 / 25) * -(25 / 4) * Real.exp (-(25 / 4) * (-1 / 2) + -(25 / 4))) / N :=
          ((hpF1.2.1 (-1 / 2)).div_const N).deriv
        have h2 : deriv (fun z ↦ u₂ z true) (-1 / 2) =
            (-(4 / 7) * (7 / 4) * Real.exp ((7 / 4) * (-1 / 2) + -(9 / 4))) / N :=
          ((hpF2.2.1 (-1 / 2)).div_const N).deriv
        rw [h1, h2]; norm_num)
    (fun y₀ ↦ by
      cases y₀
      · norm_num [u₁]
      · simp only [u₁, ↓reduceIte]
        rw [show (-2 : ℝ) / 2 = -1 by norm_num]
        change N / N ≤ 1
        rw [div_self hN_pos.ne'])
    (fun y₀ ↦ by
      cases y₀
      · norm_num [u₂]
      · simp only [u₂, ↓reduceIte]; rw [hF2_val]; norm_num)
  have h1 := hsub.2 0 (by norm_num) true
  have h2 := ratchetJointLeft_nonneg (D := 1) (r := 1 / 1000) (L := 2) (a := -1 / 2) (x := 0)
    (-3) one_pos (by norm_num) ha true (by norm_num) false
  change subF2 0 / N ≤ ratchetJointLeft 1 (1 / 1000) 2 (-1 / 2) (-3) true 0 true at h1
  linarith

private def supG2 (x : ℝ) : ℝ :=
  (2 / 5) * Real.exp 1 + (-(2 / 5)) * Real.exp ((5 / 2) * x + -(3 / 2))

private def supG1 (x : ℝ) : ℝ :=
  (supG2 (-1 / 2) - (2 / 11) * Real.exp (-11 / 4)) +
    (2 / 11) * Real.exp (-(11 / 2) * x + -(11 / 2))

private lemma sup_ratchet_left_bound :
    ratchetJointLeft 1 (1 / 1000) 2 (-1 / 2) (-3) false 0 true +
      ratchetJointLeft 1 (1 / 1000) 2 (-1 / 2) (-3) false 0 false < 11 / 20 := by
  have hexp1_lt : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have hexp_11_4_lt : Real.exp (11 / 4) < 21 := by
    have he3 : Real.exp 3 < 21 := by
      rw [show Real.exp 3 = Real.exp 1 ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
      have hsq : Real.exp 1 ^ 2 < (272 / 100 : ℝ) ^ 2 := by nlinarith [Real.exp_pos 1]
      have h3 : Real.exp 1 ^ 3 < (272 / 100 : ℝ) ^ 3 := by nlinarith [Real.exp_pos 1]
      linarith [show (272 / 100 : ℝ) ^ 3 < 21 by norm_num]
    exact (Real.exp_lt_exp.mpr (by norm_num)).trans he3
  have hexp_15_4_lt : Real.exp (15 / 4) < 55 := by
    have he4 : Real.exp 4 < 55 := by
      rw [show Real.exp 4 = Real.exp 1 ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
      have hsq : Real.exp 1 ^ 2 < (272 / 100 : ℝ) ^ 2 := by nlinarith [Real.exp_pos 1]
      have h4 : (Real.exp 1 ^ 2) ^ 2 < ((272 / 100 : ℝ) ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (Real.exp 1)]
      linarith [show (Real.exp 1 ^ 2) ^ 2 = Real.exp 1 ^ 4 by ring,
        show (((272 / 100 : ℝ) ^ 2) ^ 2) < 55 by norm_num]
    exact (Real.exp_lt_exp.mpr (by norm_num)).trans he4
  let C : ℝ := 2 * (1 / 1000) * Real.exp (11 / 4)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hG2_val : ∀ x, supG2 x = (2 / 5) * (Real.exp 1 - Real.exp ((5 / 2) * x - 3 / 2)) :=
    fun x ↦ by dsimp [supG2]; ring_nf
  have hG1_val : ∀ x, supG1 x =
      supG2 (-1 / 2) + (2 / 11) * (Real.exp (-(11 / 2) * (x + 1)) - Real.exp (-11 / 4)) :=
    fun x ↦ by dsimp [supG1]; ring_nf
  have hpG1 := const_add_mul_exp_props (supG2 (-1 / 2) - (2 / 11) * Real.exp (-11 / 4))
    (2 / 11) (-(11 / 2)) (-(11 / 2))
  have hpG2 := const_add_mul_exp_props ((2 / 5) * Real.exp 1) (-(2 / 5)) (5 / 2) (-(3 / 2))
  let W0 : ℝ → ℝ := fun x ↦ (1 - x) / 2 + ((1 / 1000) / 2) * (1 - x ^ 2)
  have hpW0 := w0_quad_props (1 / 1000)
  let v₁ : ℝ → Bool → ℝ := fun x y₀ ↦ if y₀ then C * supG1 x else W0 x
  let v₂ : ℝ → Bool → ℝ := fun x y₀ ↦ if y₀ then C * supG2 x else W0 x
  have hv₁_cd : ∀ y₀, ContDiff ℝ 2 (fun x ↦ v₁ x y₀) := fun y₀ ↦ by
    cases y₀
    · exact hpW0.1
    · exact contDiff_const.mul hpG1.1
  have hv₂_cd : ∀ y₀, ContDiff ℝ 2 (fun x ↦ v₂ x y₀) := fun y₀ ↦ by
    cases y₀
    · exact hpW0.1
    · exact contDiff_const.mul hpG2.1
  have hCG1_lt_one : ∀ x ∈ Icc (-1 : ℝ) (-1 / 2), C * supG1 x < 1 := fun x hx ↦ by
    have hG1_le : supG1 x ≤ supG1 (-1) := by
      rw [hG1_val, hG1_val]
      have hexp : Real.exp (-(11 / 2) * (x + 1)) ≤ Real.exp (-(11 / 2) * ((-1 : ℝ) + 1)) :=
        Real.exp_le_exp.mpr (by linarith [hx.1])
      linarith
    have hG1_nn : 0 ≤ supG1 (-1) := by
      rw [hG1_val, hG2_val]
      have h1 : 0 ≤ Real.exp 1 - Real.exp ((5 / 2 : ℝ) * (-1 / 2) - 3 / 2) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num))
      have h2 : 0 ≤ Real.exp (-(11 / 2) * ((-1 : ℝ) + 1)) - Real.exp (-11 / 4) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num))
      linarith
    have hG1_bd : supG1 (-1) < 2 := by
      rw [hG1_val, hG2_val]
      have h1 : Real.exp (-(11 / 2) * ((-1 : ℝ) + 1)) = 1 := by norm_num
      have h2 : 0 < Real.exp ((5 / 2 : ℝ) * (-1 / 2) - 3 / 2) := Real.exp_pos _
      have h3 : 0 < Real.exp (-11 / 4) := Real.exp_pos _
      linarith
    have hC_bd : C < 42 / 1000 := by dsimp [C]; linarith
    have hprod : C * supG1 (-1) < (42 / 1000 : ℝ) * 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hG1_le hC_pos.le]
  have hCG2_lt_one : ∀ x ∈ Icc (-1 / 2 : ℝ) 1, C * supG2 x < 1 := fun x hx ↦ by
    have hG2_le : supG2 x ≤ supG2 (-1 / 2) := by
      rw [hG2_val, hG2_val]
      have hexp : Real.exp ((5 / 2) * x - 3 / 2) ≥ Real.exp ((5 / 2) * (-1 / 2) - 3 / 2) :=
        Real.exp_le_exp.mpr (by linarith [hx.1])
      linarith
    have hG2_nn : 0 ≤ supG2 (-1 / 2) := by
      rw [hG2_val]
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num)))
    have hG2_bd : supG2 (-1 / 2) < 2 := by
      rw [hG2_val]
      have h2 : 0 < Real.exp ((5 / 2 : ℝ) * (-1 / 2) - 3 / 2) := Real.exp_pos _
      linarith
    have hC_bd : C < 42 / 1000 := by dsimp [C]; linarith
    have hprod : C * supG2 (-1 / 2) < (42 / 1000 : ℝ) * 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hG2_le hC_pos.le]
  have hW0_nn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ W0 x := fun x hx ↦ by
    dsimp [W0]
    have h1 : 0 ≤ (1 - x) / 2 := by linarith [hx.2]
    have h2 : 0 ≤ ((1 / 1000 : ℝ) / 2) * (1 - x ^ 2) :=
      mul_nonneg (by positivity) (by nlinarith [hx.1, hx.2])
    linarith
  have hW0_le_one : ∀ x ∈ Icc (-1 : ℝ) 1, W0 x ≤ 1 := fun x hx ↦ by
    dsimp [W0]
    have hfac : 1 - ((1 - x) / 2 + ((1 / 1000 : ℝ) / 2) * (1 - x ^ 2)) =
        ((1 + x) / 2) * (1 - (1 / 1000) * (1 - x)) := by ring
    have h1 : 0 ≤ (1 + x) / 2 := by linarith [hx.1]
    have h2 : 0 ≤ 1 - (1 / 1000 : ℝ) * (1 - x) := by nlinarith [hx.1, hx.2]
    linarith [mul_nonneg h1 h2]
  have ha : (-1 / 2 : ℝ) ∈ Ioo (-(2 : ℝ) / 2) (2 / 2) := by norm_num
  have hsup := ratchetJointLeft_le_of_piecewise_supersolution (D := 1) (r := 1 / 1000) (L := 2)
    (a := -1 / 2) (h := -3) one_pos (by norm_num) ha false hv₁_cd hv₂_cd
    (fun x hx y₀ ↦ by
      have hx_Icc : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hx_Icc1 : x ∈ Icc (-1 : ℝ) (-1 / 2) := ⟨by linarith [hx.1], hx.2.le⟩
      have hG1_nn : 0 ≤ supG1 x := by
        rw [hG1_val, hG2_val]
        have h1 : 0 ≤ Real.exp 1 - Real.exp ((5 / 2 : ℝ) * (-1 / 2) - 3 / 2) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num))
        have h2 : 0 ≤ Real.exp (-(11 / 2) * (x + 1)) - Real.exp (-11 / 4) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [hx.2]))
        linarith
      have hsum_y : ∑ y', ratchetGenerator (1 / 1000) y₀ y' * v₁ x y' =
          ratchetGenerator (1 / 1000) y₀ true * (C * supG1 x) +
            ratchetGenerator (1 / 1000) y₀ false * W0 x := by
        simp [v₁]
      rw [hsum_y]
      cases y₀
      · have h0 : (fun z ↦ v₁ z false) = W0 := rfl
        have hd2 : deriv (deriv W0) x = -(1 / 1000) := (hpW0.2.2 x).deriv
        rw [h0, hd2, ratchetGenerator_apply, ratchetGenerator_apply]
        simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
        have hrew : (1 : ℝ) * (-(1 / 1000)) +
              ((1 / 1000) * (C * supG1 x) + (-(1 / 1000)) * W0 x) =
            (1 / 1000) * (C * supG1 x - 1 - W0 x) := by ring
        rw [hrew]
        exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
          (by linarith [hCG1_lt_one x hx_Icc1, hW0_nn x hx_Icc])
      · have hd1 : deriv (fun z ↦ v₁ z true) x =
            C * ((2 / 11) * -(11 / 2) * Real.exp (-(11 / 2) * x + -(11 / 2))) :=
          ((hpG1.2.1 x).const_mul C).deriv
        have hd2 : deriv (deriv (fun z ↦ v₁ z true)) x =
            C * ((2 / 11) * (-(11 / 2)) ^ 2 * Real.exp (-(11 / 2) * x + -(11 / 2))) := by
          have hfeq : deriv (fun z ↦ v₁ z true) = fun z ↦ C * deriv supG1 z := funext fun z ↦ by
            have h1 := ((hpG1.2.1 z).const_mul C).deriv
            have h2 := (hpG1.2.1 z).deriv
            exact h1.trans (congrArg (C * ·) h2.symm)
          rw [hfeq]; exact ((hpG1.2.2 x).const_mul C).deriv
        rw [hd1, hd2, ratchetGenerator_apply, ratchetGenerator_apply]
        have hdrift : -((-3 : ℝ) / (2 / 2 + -1 / 2)) = 6 := by norm_num
        simp only [↓reduceIte, Bool.true_eq_false, hdrift]
        have hexp_ge : Real.exp (-11 / 4) ≤ Real.exp (-(11 / 2) * x + -(11 / 2)) :=
          Real.exp_le_exp.mpr (by linarith [hx.2])
        have hC_exp : C * Real.exp (-11 / 4) = 2 * (1 / 1000) := by
          dsimp [C]; rw [mul_assoc, ← Real.exp_add]; norm_num
        have heq_rew :
            (1 : ℝ) * (C * ((2 / 11) * (-(11 / 2)) ^ 2 *
                Real.exp (-(11 / 2) * x + -(11 / 2)))) +
              6 * (C * ((2 / 11) * -(11 / 2) * Real.exp (-(11 / 2) * x + -(11 / 2)))) +
              ((-(1 / 1000)) * (C * supG1 x) + (1 / 1000) * W0 x) =
            (-(C / 2) * Real.exp (-(11 / 2) * x + -(11 / 2)) + (1 / 1000) * W0 x) -
              (1 / 1000) * (C * supG1 x) := by
          ring
        rw [heq_rew]
        have h1 : -(C / 2) * Real.exp (-(11 / 2) * x + -(11 / 2)) ≤ -(1 / 1000) := by
          nlinarith [mul_le_mul_of_nonneg_left hexp_ge (show 0 ≤ C / 2 by positivity)]
        have h2 : (1 / 1000 : ℝ) * W0 x ≤ 1 / 1000 := by nlinarith [hW0_le_one x hx_Icc]
        have h3 : 0 ≤ (1 / 1000 : ℝ) * (C * supG1 x) :=
          mul_nonneg (by norm_num) (mul_nonneg hC_pos.le hG1_nn)
        linarith)
    (fun x hx y₀ ↦ by
      have hx_Icc : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hx_Icc2 : x ∈ Icc (-1 / 2 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
      have hG2_nn : 0 ≤ supG2 x := by
        rw [hG2_val]
        exact mul_nonneg (by norm_num)
          (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [hx_Icc2.2])))
      have hsum_y : ∑ y', ratchetGenerator (1 / 1000) y₀ y' * v₂ x y' =
          ratchetGenerator (1 / 1000) y₀ true * (C * supG2 x) +
            ratchetGenerator (1 / 1000) y₀ false * W0 x := by
        simp [v₂]
      rw [hsum_y]
      cases y₀
      · have h0 : (fun z ↦ v₂ z false) = W0 := rfl
        have hd2 : deriv (deriv W0) x = -(1 / 1000) := (hpW0.2.2 x).deriv
        rw [h0, hd2, ratchetGenerator_apply, ratchetGenerator_apply]
        simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
        have hrew : (1 : ℝ) * (-(1 / 1000)) +
              ((1 / 1000) * (C * supG2 x) + (-(1 / 1000)) * W0 x) =
            (1 / 1000) * (C * supG2 x - 1 - W0 x) := by ring
        rw [hrew]
        exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
          (by linarith [hCG2_lt_one x hx_Icc2, hW0_nn x hx_Icc])
      · have hd1 : deriv (fun z ↦ v₂ z true) x =
            C * (-(2 / 5) * (5 / 2) * Real.exp ((5 / 2) * x + -(3 / 2))) :=
          ((hpG2.2.1 x).const_mul C).deriv
        have hd2 : deriv (deriv (fun z ↦ v₂ z true)) x =
            C * (-(2 / 5) * (5 / 2) ^ 2 * Real.exp ((5 / 2) * x + -(3 / 2))) := by
          have hfeq : deriv (fun z ↦ v₂ z true) = fun z ↦ C * deriv supG2 z := funext fun z ↦ by
            have h1 := ((hpG2.2.1 z).const_mul C).deriv
            have h2 := (hpG2.2.1 z).deriv
            exact h1.trans (congrArg (C * ·) h2.symm)
          rw [hfeq]; exact ((hpG2.2.2 x).const_mul C).deriv
        rw [hd1, hd2, ratchetGenerator_apply, ratchetGenerator_apply]
        have hdrift : (-3 : ℝ) / (2 / 2 - -1 / 2) = -2 := by norm_num
        simp only [↓reduceIte, Bool.true_eq_false, hdrift]
        have hexp_ge : Real.exp (-11 / 4) ≤ Real.exp ((5 / 2) * x + -(3 / 2)) :=
          Real.exp_le_exp.mpr (by linarith [hx.1])
        have hC_exp : C * Real.exp (-11 / 4) = 2 * (1 / 1000) := by
          dsimp [C]; rw [mul_assoc, ← Real.exp_add]; norm_num
        have heq_rew :
            (1 : ℝ) * (C * (-(2 / 5) * (5 / 2) ^ 2 * Real.exp ((5 / 2) * x + -(3 / 2)))) +
              (-2) * (C * (-(2 / 5) * (5 / 2) * Real.exp ((5 / 2) * x + -(3 / 2)))) +
              ((-(1 / 1000)) * (C * supG2 x) + (1 / 1000) * W0 x) =
            (-(C / 2) * Real.exp ((5 / 2) * x + -(3 / 2)) + (1 / 1000) * W0 x) -
              (1 / 1000) * (C * supG2 x) := by
          ring
        rw [heq_rew]
        have h1 : -(C / 2) * Real.exp ((5 / 2) * x + -(3 / 2)) ≤ -(1 / 1000) := by
          nlinarith [mul_le_mul_of_nonneg_left hexp_ge (show 0 ≤ C / 2 by positivity)]
        have h2 : (1 / 1000 : ℝ) * W0 x ≤ 1 / 1000 := by nlinarith [hW0_le_one x hx_Icc]
        have h3 : 0 ≤ (1 / 1000 : ℝ) * (C * supG2 x) :=
          mul_nonneg (by norm_num) (mul_nonneg hC_pos.le hG2_nn)
        linarith)
    (fun y₀ ↦ by
      cases y₀
      · rfl
      · simp only [v₁, v₂, ↓reduceIte]; rw [hG1_val]; norm_num)
    (fun y₀ ↦ by
      cases y₀
      · rfl
      · have h1 : deriv (fun z ↦ v₁ z true) (-1 / 2) =
            C * ((2 / 11) * -(11 / 2) * Real.exp (-(11 / 2) * (-1 / 2) + -(11 / 2))) :=
          ((hpG1.2.1 (-1 / 2)).const_mul C).deriv
        have h2 : deriv (fun z ↦ v₂ z true) (-1 / 2) =
            C * (-(2 / 5) * (5 / 2) * Real.exp ((5 / 2) * (-1 / 2) + -(3 / 2))) :=
          ((hpG2.2.1 (-1 / 2)).const_mul C).deriv
        rw [h1, h2]; norm_num)
    (fun y₀ ↦ by
      cases y₀
      · norm_num [v₁, W0]
      · simp only [v₁, Bool.false_eq_true, ↓reduceIte]
        have hG1_nn : 0 ≤ supG1 (-(2 : ℝ) / 2) := by
          rw [hG1_val, hG2_val]
          have h1 : 0 ≤ Real.exp 1 - Real.exp ((5 / 2 : ℝ) * (-1 / 2) - 3 / 2) :=
            sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num))
          have h2 : 0 ≤ Real.exp (-(11 / 2) * (-(2 : ℝ) / 2 + 1)) - Real.exp (-11 / 4) :=
            sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num))
          linarith
        exact mul_nonneg hC_pos.le hG1_nn)
    (fun y₀ ↦ by
      cases y₀
      · norm_num [v₂, W0]
      · simp only [v₂, ↓reduceIte]; rw [hG2_val]; norm_num)
  have h1 := hsup.2 0 (by norm_num) true
  have h2 := hsup.2 0 (by norm_num) false
  have hCG2_0 : C * supG2 0 < 440 / 10000 := by
    have hG2_lt : supG2 0 < (2 / 5) * Real.exp 1 := by
      rw [hG2_val]; linarith [Real.exp_pos ((5 / 2 : ℝ) * 0 - 3 / 2)]
    have hC_G2_lt : C * supG2 0 < (4 / 5000) * Real.exp (15 / 4) := by
      have hprod : C * ((2 / 5) * Real.exp 1) = (4 / 5000) * Real.exp (15 / 4) := by
        dsimp [C]; rw [show (15 / 4 : ℝ) = 11 / 4 + 1 by norm_num, Real.exp_add]; ring
      linarith [mul_lt_mul_of_pos_left hG2_lt hC_pos]
    linarith
  have hW0_0 : W0 0 = 5005 / 10000 := by norm_num [W0]
  change ratchetJointLeft 1 (1 / 1000) 2 (-1 / 2) (-3) false 0 true ≤ C * supG2 0 at h1
  change ratchetJointLeft 1 (1 / 1000) 2 (-1 / 2) (-3) false 0 false ≤ W0 0 at h2
  linarith

/-- **Counterexample to the unquantified `h < 0` conditional bias (`main.tex:622`)**:
for `(D = 1, r = 1 / 1000, L = 2, a = -1 / 2, h = -3)` (`h < 0`, `a ∈ (-L / 2, L / 2)`, `x = 0`),
the conditional probability of exiting at `-L / 2` with the confining potential "on" exceeds
`1 / 2`. -/
theorem ratchet_confining_condSplit_gt_half_counterexample :
    let D : ℝ := 1; let r : ℝ := 1 / 1000; let L : ℝ := 2; let a : ℝ := -1 / 2; let h : ℝ := -3
    0 < D ∧ 0 < r ∧ 0 < L ∧ a ∈ Ioo (-L / 2) (L / 2) ∧ h < 0 ∧
      1 / 2 < condSplitPrior Measure.count ((Measure.dirac 0).prod rntUniformBoolPrior)
        (ratchetJoint D r L a h) .left true := by
  intro D r L a h
  have hD : 0 < D := by norm_num
  have hr : 0 < r := by norm_num
  have hL : 0 < L := by norm_num
  have ha : a ∈ Ioo (-L / 2) (L / 2) := by constructor <;> norm_num [L, a]
  have hh : h < 0 := by norm_num
  have hpi1_gt := sub_ratchet_left_bound
  have hpi0_lt := sup_ratchet_left_bound
  have hden_pos :
      0 < marginalSplit Measure.count (ratchetJoint D r L a h) .left 0 true +
        marginalSplit Measure.count (ratchetJoint D r L a h) .left 0 false := by
    have hnn := fun y₁ y₀ ↦ ratchetJointLeft_nonneg (D := D) (r := r) (L := L) (a := a)
      (x := 0) h hD hr ha y₁ (by constructor <;> norm_num [L]) y₀
    simp only [marginalSplit_apply, integral_count, Fintype.sum_bool, ratchetJoint_apply]
    dsimp only [D, r, L, a, h] at hnn ⊢
    linarith [hpi1_gt, hnn false true, hnn false false]
  have hcond_eq : condSplitPrior Measure.count ((Measure.dirac 0).prod rntUniformBoolPrior)
        (ratchetJoint D r L a h) .left true =
      (ratchetJointLeft D r L a h true 0 true + ratchetJointLeft D r L a h true 0 false) /
        ((ratchetJointLeft D r L a h true 0 true + ratchetJointLeft D r L a h true 0 false) +
          (ratchetJointLeft D r L a h false 0 true +
            ratchetJointLeft D r L a h false 0 false)) := by
    rw [condSplitPrior_ratchetJoint_uniform_center]
    simp only [marginalSplit_apply, integral_count, Fintype.sum_bool, ratchetJoint_apply]
    ring
  refine ⟨hD, hr, hL, ha, hh, ?_⟩
  rw [hcond_eq, lt_div_iff₀ (by
    simp only [marginalSplit_apply, integral_count, Fintype.sum_bool,
      ratchetJoint_apply] at hden_pos
    linarith)]
  dsimp only [D, r, L, a, h]
  linarith

/-! ### 6. Discrepancy 7: Figure 7 Caption (`D = 1`) vs Plotted (`D = 0.2`) Diffusivity
(`main.tex:701--706`, `Figures/CSP_resetting_Dx_0.2_r_2_L_1_xr_0.2.pdf`) -/

private lemma fig7_exp_sqrt10_div_10_bounds :
    (1349 / 1000 : ℝ) < Real.exp (Real.sqrt 10 / 10) ∧
      Real.exp (Real.sqrt 10 / 10) < 7 / 5 := by
  set t : ℝ := Real.sqrt 10 / 10
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hsq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hlb_t : (3 / 10 : ℝ) < t := by
    have h9 : (3 : ℝ) < Real.sqrt 10 := by
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 10)]
    dsimp [t]; linarith
  have hub_t : t < 1 / 3 := by
    have h10 : Real.sqrt 10 < 10 / 3 := by
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 10)]
    dsimp [t]; linarith
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hsum
  have hexp_lb : (1349 / 1000 : ℝ) < Real.exp t := by
    have h3 : (1349 / 1000 : ℝ) < Real.exp (3 / 10) := by
      have : (Nat.factorial 3 : ℝ) = 6 := by norm_num
      rw [this] at hsum; linarith
    exact h3.trans (Real.exp_lt_exp.mpr hlb_t)
  have hexp_ub : Real.exp t < 7 / 5 := by
    have hpow3 : Real.exp t ^ 3 = Real.exp (3 * t) := by rw [← Real.exp_nat_mul]; norm_num
    have hexp3_lt : Real.exp t ^ 3 < (7 / 5 : ℝ) ^ 3 := by
      rw [hpow3]
      calc Real.exp (3 * t) < Real.exp 1 := Real.exp_lt_exp.mpr (by linarith)
        _ < 272 / 100 := by linarith [Real.exp_one_lt_d9]
        _ < (7 / 5 : ℝ) ^ 3 := by norm_num
    exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hexp3_lt
  exact ⟨hexp_lb, hexp_ub⟩

private lemma fig7_zero_center_eq (D : ℝ) :
    resettingJointZero D 2 1 .left 0 = resettingJointZero D 2 1 .right 0 := by
  simp [resettingJointZero_apply]

private lemma fig7_caption_ordering :
    let Pr : Measure ℝ := Measure.dirac (1 / 5)
    resettingJointZero 1 2 1 .left 0 = resettingJointZero 1 2 1 .right 0 ∧
      ¬ (resettingJointZero 1 2 1 .left 0 < resettingJointZero 1 2 1 .right 0) ∧
      resettingJointAtLeastOnce Pr 1 2 1 .left 0 < resettingJointAtLeastOnce Pr 1 2 1 .right 0 ∧
      resettingJointAtLeastOnce Pr 1 2 1 .right 0 < resettingJointZero 1 2 1 .right 0 := by
  intro Pr
  set α : ℝ := resettingInvLength 1 2
  have hα_pos : 0 < α := resettingInvLength_pos one_pos (by norm_num)
  have hα_sq : α ^ 2 = 2 := by
    dsimp only [α]
    rw [resettingInvLength_sq one_pos (by norm_num)]
    norm_num
  have hα_lb : (7 / 5 : ℝ) < α := by nlinarith
  have hα_ub : α < 3 / 2 := by nlinarith
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hsum
  have hexp_lb : (2 : ℝ) < Real.exp (α / 2) := by
    have h1 : (2 : ℝ) < Real.exp (7 / 10) := by
      have : (Nat.factorial 3 : ℝ) = 6 := by norm_num
      rw [this] at hsum; linarith
    exact h1.trans (Real.exp_lt_exp.mpr (by linarith))
  have hexp_neg : Real.exp (-(α / 2)) < 1 / 2 := by
    rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr hexp_lb
  have hexp_ub : Real.exp (α / 2) < 212 / 100 := by
    have hpow4 : Real.exp (3 / 4 : ℝ) ^ 4 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have hexp1_lt : Real.exp 1 ^ 3 < (212 / 100 : ℝ) ^ 4 := by
      have h1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
      have h2 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide : 3 ≠ 0)
      linarith [show (272 / 100 : ℝ) ^ 3 < (212 / 100) ^ 4 by norm_num]
    have h34 := lt_of_pow_lt_pow_left₀ 4 (by positivity) (hpow4 ▸ hexp1_lt)
    exact (Real.exp_lt_exp.mpr (by linarith)).trans h34
  have hch_ub : Real.cosh (α / 2) < 131 / 100 := by rw [Real.cosh_eq]; linarith
  have hch_gt1 : 1 < Real.cosh (α / 2) := Real.one_lt_cosh.mpr (by positivity)
  have hch5_gt1 : 1 < Real.cosh (α / 5) := Real.one_lt_cosh.mpr (by positivity)
  have hsh_pos : 0 < Real.sinh α := Real.sinh_pos_iff.mpr hα_pos
  have hsh_lt : Real.sinh (7 * α / 10) < Real.sinh α := Real.sinh_lt_sinh.mpr (by linarith)
  have hsh37 : Real.sinh (3 * α / 10) < Real.sinh (7 * α / 10) :=
    Real.sinh_lt_sinh.mpr (by linarith)
  have hzero_eq : resettingJointZero 1 2 1 .right 0 = 1 / (2 * Real.cosh (α / 2)) := by
    have hsh2 : Real.sinh (α * 1) = 2 * Real.sinh (α / 2) * Real.cosh (α / 2) := by
      rw [show α * 1 = 2 * (α / 2) by ring, Real.sinh_two_mul]
    have hshh : Real.sinh (α / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
    simp only [resettingJointZero_apply, SplitSide.sign_right, mul_zero, add_zero]
    rw [show α * (1 / 2) = α / 2 by ring, hsh2]
    field_simp
  have hR_left : resettingJointAtLeastOnce Pr 1 2 1 .left 0 =
      (Real.sinh (3 * α / 10) / Real.sinh α) / Real.cosh (α / 5) * (Real.cosh (α / 2) - 1) := by
    simp only [resettingJointAtLeastOnce_apply, Pr, integral_dirac, resettingJointZero_apply,
      SplitSide.sign_left, mul_zero, Real.cosh_zero]
    dsimp only [α]; ring_nf
  have hR_right : resettingJointAtLeastOnce Pr 1 2 1 .right 0 =
      (Real.sinh (7 * α / 10) / Real.sinh α) / Real.cosh (α / 5) * (Real.cosh (α / 2) - 1) := by
    simp only [resettingJointAtLeastOnce_apply, Pr, integral_dirac, resettingJointZero_apply,
      SplitSide.sign_right, mul_zero, Real.cosh_zero]
    dsimp only [α]; ring_nf
  have hLR : resettingJointAtLeastOnce Pr 1 2 1 .left 0 <
      resettingJointAtLeastOnce Pr 1 2 1 .right 0 := by
    rw [hR_left, hR_right]
    exact mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_right (div_lt_div_of_pos_right hsh37 hsh_pos) (by linarith))
      (by linarith)
  have hR_ub : resettingJointAtLeastOnce Pr 1 2 1 .right 0 < 31 / 100 := by
    rw [hR_right]
    have h1 : Real.sinh (7 * α / 10) / Real.sinh α / Real.cosh (α / 5) < 1 := by
      have ha_lt : Real.sinh (7 * α / 10) / Real.sinh α < 1 := (div_lt_one hsh_pos).mpr hsh_lt
      exact (div_le_self (div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)) hsh_pos.le)
        hch5_gt1.le).trans_lt ha_lt
    have h2 : 0 < Real.cosh (α / 2) - 1 := by linarith
    nlinarith [mul_lt_mul_of_pos_right h1 h2]
  have h0_lb : (50 / 131 : ℝ) < resettingJointZero 1 2 1 .right 0 := by
    rw [hzero_eq, show (50 / 131 : ℝ) = 1 / (2 * (131 / 100)) by norm_num]
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  refine ⟨fig7_zero_center_eq 1, ?_, hLR, by linarith⟩
  rw [fig7_zero_center_eq 1]; exact lt_irrefl _

private lemma fig7_plotted_ordering :
    let Pr : Measure ℝ := Measure.dirac (1 / 5)
    resettingJointZero (1 / 5) 2 1 .left 0 = resettingJointZero (1 / 5) 2 1 .right 0 ∧
      resettingJointAtLeastOnce Pr (1 / 5) 2 1 .left 0 <
        resettingJointZero (1 / 5) 2 1 .left 0 ∧
      resettingJointZero (1 / 5) 2 1 .right 0 <
        resettingJointAtLeastOnce Pr (1 / 5) 2 1 .right 0 := by
  intro Pr
  have hα : resettingInvLength (1 / 5) 2 = Real.sqrt 10 := by
    rw [resettingInvLength_apply]; norm_num
  set t : ℝ := Real.sqrt 10 / 10
  set E : ℝ := Real.exp t
  obtain ⟨hEl, hEu⟩ := fig7_exp_sqrt10_div_10_bounds
  have hE_pos : 0 < E := Real.exp_pos t
  have hinv_lb : (5 / 7 : ℝ) < E⁻¹ := by
    rw [show (5 / 7 : ℝ) = (7 / 5 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (by norm_num) hE_pos).mpr hEu
  have hinv_ub : E⁻¹ < 1000 / 1349 := by
    rw [show (1000 / 1349 : ℝ) = (1349 / 1000 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ hE_pos (by norm_num)).mpr hEl
  have hexp_nat : ∀ k : ℕ, Real.exp ((k : ℝ) * t) = E ^ k := fun k ↦ by
    dsimp [E]; rw [← Real.exp_nat_mul]
  have hexp_neg_nat : ∀ k : ℕ, Real.exp (-((k : ℝ) * t)) = E⁻¹ ^ k := fun k ↦ by
    rw [Real.exp_neg, hexp_nat k, inv_pow]
  have hp2 : (1349 / 1000 : ℝ) ^ 2 < E ^ 2 ∧ E ^ 2 < (7 / 5 : ℝ) ^ 2 :=
    ⟨pow_lt_pow_left₀ hEl (by positivity) (by decide),
      pow_lt_pow_left₀ hEu hE_pos.le (by decide)⟩
  have hi2 : (5 / 7 : ℝ) ^ 2 < E⁻¹ ^ 2 ∧ E⁻¹ ^ 2 < (1000 / 1349 : ℝ) ^ 2 :=
    ⟨pow_lt_pow_left₀ hinv_lb (by positivity) (by decide),
      pow_lt_pow_left₀ hinv_ub (by positivity) (by decide)⟩
  have hp3 : (1349 / 1000 : ℝ) ^ 3 < E ^ 3 ∧ E ^ 3 < (7 / 5 : ℝ) ^ 3 :=
    ⟨pow_lt_pow_left₀ hEl (by positivity) (by decide),
      pow_lt_pow_left₀ hEu hE_pos.le (by decide)⟩
  have hi3 : (5 / 7 : ℝ) ^ 3 < E⁻¹ ^ 3 ∧ E⁻¹ ^ 3 < (1000 / 1349 : ℝ) ^ 3 :=
    ⟨pow_lt_pow_left₀ hinv_lb (by positivity) (by decide),
      pow_lt_pow_left₀ hinv_ub (by positivity) (by decide)⟩
  have hp5 : (1349 / 1000 : ℝ) ^ 5 < E ^ 5 ∧ E ^ 5 < (7 / 5 : ℝ) ^ 5 :=
    ⟨pow_lt_pow_left₀ hEl (by positivity) (by decide),
      pow_lt_pow_left₀ hEu hE_pos.le (by decide)⟩
  have hi5 : (5 / 7 : ℝ) ^ 5 < E⁻¹ ^ 5 ∧ E⁻¹ ^ 5 < (1000 / 1349 : ℝ) ^ 5 :=
    ⟨pow_lt_pow_left₀ hinv_lb (by positivity) (by decide),
      pow_lt_pow_left₀ hinv_ub (by positivity) (by decide)⟩
  have hp7 : (1349 / 1000 : ℝ) ^ 7 < E ^ 7 :=
    pow_lt_pow_left₀ hEl (by positivity) (by decide)
  have hi7 : E⁻¹ ^ 7 < (1000 / 1349 : ℝ) ^ 7 :=
    pow_lt_pow_left₀ hinv_ub (by positivity) (by decide)
  have hch2_bd : (116 / 100 : ℝ) < Real.cosh (2 * t) ∧ Real.cosh (2 * t) < 126 / 100 := by
    rw [Real.cosh_eq, show (2 : ℝ) * t = ((2 : ℕ) : ℝ) * t by norm_num, hexp_nat 2, hexp_neg_nat 2]
    constructor <;> norm_num at hp2 hi2 ⊢ <;> linarith
  have hsh3_bd : (0 : ℝ) < Real.sinh (3 * t) ∧ Real.sinh (3 * t) < 12 / 10 := by
    rw [Real.sinh_eq, show (3 : ℝ) * t = ((3 : ℕ) : ℝ) * t by norm_num, hexp_nat 3, hexp_neg_nat 3]
    constructor <;> norm_num at hp3 hi3 ⊢ <;> linarith
  have hsh5_bd : (21 / 10 : ℝ) < Real.sinh (5 * t) ∧ Real.sinh (5 * t) < 26 / 10 := by
    rw [Real.sinh_eq, show (5 : ℝ) * t = ((5 : ℕ) : ℝ) * t by norm_num, hexp_nat 5, hexp_neg_nat 5]
    constructor <;> norm_num at hp5 hi5 ⊢ <;> linarith
  have hch5_bd : (13 / 10 : ℝ) < Real.cosh (5 * t) - 1 ∧ Real.cosh (5 * t) - 1 < 181 / 100 := by
    rw [Real.cosh_eq, show (5 : ℝ) * t = ((5 : ℕ) : ℝ) * t by norm_num, hexp_nat 5, hexp_neg_nat 5]
    constructor <;> norm_num at hp5 hi5 ⊢ <;> linarith
  have hsh7_lb : (4 : ℝ) < Real.sinh (7 * t) := by
    rw [Real.sinh_eq, show (7 : ℝ) * t = ((7 : ℕ) : ℝ) * t by norm_num, hexp_nat 7, hexp_neg_nat 7]
    norm_num at hp7 hi7 ⊢; linarith
  have hden_pos : 0 < Real.sinh (10 * t) * Real.cosh (2 * t) :=
    mul_pos (Real.sinh_pos_iff.mpr (by dsimp [t]; positivity)) (Real.cosh_pos _)
  have hzero_rew : resettingJointZero (1 / 5) 2 1 .left 0 =
      (Real.sinh (5 * t) * Real.cosh (2 * t)) / (Real.sinh (10 * t) * Real.cosh (2 * t)) := by
    have hch2_ne : Real.cosh (2 * t) ≠ 0 := (Real.cosh_pos _).ne'
    simp only [resettingJointZero_apply, hα, SplitSide.sign_left, mul_zero, add_zero]
    rw [show Real.sqrt 10 * (1 / 2) = 5 * t by dsimp [t]; ring,
      show Real.sqrt 10 * 1 = 10 * t by dsimp [t]; ring]
    field_simp
  have hR_left_rew : resettingJointAtLeastOnce Pr (1 / 5) 2 1 .left 0 =
      (Real.sinh (3 * t) * (Real.cosh (5 * t) - 1)) / (Real.sinh (10 * t) * Real.cosh (2 * t)) := by
    simp only [resettingJointAtLeastOnce_apply, Pr, integral_dirac, resettingJointZero_apply, hα,
      SplitSide.sign_left, mul_zero, Real.cosh_zero]
    rw [show Real.sqrt 10 * (1 / 2 + -1 * (1 / 5)) = 3 * t by dsimp [t]; ring,
      show Real.sqrt 10 * 1 = 10 * t by dsimp [t]; ring,
      show Real.sqrt 10 * (1 / 5) = 2 * t by dsimp [t]; ring,
      show 10 * t / 2 = 5 * t by ring]
    ring
  have hR_right_rew : resettingJointAtLeastOnce Pr (1 / 5) 2 1 .right 0 =
      (Real.sinh (7 * t) * (Real.cosh (5 * t) - 1)) / (Real.sinh (10 * t) * Real.cosh (2 * t)) := by
    simp only [resettingJointAtLeastOnce_apply, Pr, integral_dirac, resettingJointZero_apply, hα,
      SplitSide.sign_right, mul_zero, Real.cosh_zero]
    rw [show Real.sqrt 10 * (1 / 2 + 1 * (1 / 5)) = 7 * t by dsimp [t]; ring,
      show Real.sqrt 10 * 1 = 10 * t by dsimp [t]; ring,
      show Real.sqrt 10 * (1 / 5) = 2 * t by dsimp [t]; ring,
      show 10 * t / 2 = 5 * t by ring]
    ring
  refine ⟨fig7_zero_center_eq (1 / 5), ?_, ?_⟩
  · rw [hR_left_rew, hzero_rew, div_lt_div_iff_of_pos_right hden_pos]
    nlinarith [hsh3_bd.1, hsh3_bd.2, hch5_bd.1, hch5_bd.2, hsh5_bd.1, hch2_bd.1]
  · rw [← fig7_zero_center_eq (1 / 5), hzero_rew, hR_right_rew,
      div_lt_div_iff_of_pos_right hden_pos]
    nlinarith [hsh5_bd.2, hch2_bd.2, hsh7_lb, hch5_bd.1]

/-- **Figure 7 caption vs plotted diffusivity separation** (`main.tex:701--706` vs
`Figures/CSP_resetting_Dx_0.2_r_2_L_1_xr_0.2.pdf`): at `(r = 2, L = 1, P_r = \delta_{1/5}, x = 0)`,
no diffusivity gives `\pi_0^-(0) < \pi_0^+(0)` (both sides are equal by symmetry), the caption
regime `D = 1` (`\alpha = \sqrt{2}`) satisfies
`\pi_R^{-1}(0) < \pi_R^1(0) < \pi_0^{-1}(0) = \pi_0^1(0)`, whereas the plotted regime
`D = 0.2 = 1 / 5` (`\alpha = \sqrt{10}`) reverses the ordering of `\pi_R^1(0)` and
`\pi_0^{\pm 1}(0)` to `\pi_R^{-1}(0) < \pi_0^{-1}(0) = \pi_0^1(0) < \pi_R^1(0)`. -/
theorem resetting_fig7_diffusivity_separation :
    let Pr : Measure ℝ := Measure.dirac (1 / 5)
    (∀ D : ℝ, resettingJointZero D 2 1 .left 0 = resettingJointZero D 2 1 .right 0) ∧
      ¬ (resettingJointZero 1 2 1 .left 0 < resettingJointZero 1 2 1 .right 0) ∧
      resettingJointAtLeastOnce Pr 1 2 1 .left 0 < resettingJointAtLeastOnce Pr 1 2 1 .right 0 ∧
      resettingJointAtLeastOnce Pr 1 2 1 .right 0 < resettingJointZero 1 2 1 .right 0 ∧
      resettingJointAtLeastOnce Pr (1 / 5) 2 1 .left 0 <
        resettingJointZero (1 / 5) 2 1 .left 0 ∧
      resettingJointZero (1 / 5) 2 1 .right 0 <
        resettingJointAtLeastOnce Pr (1 / 5) 2 1 .right 0 := by
  intro Pr
  obtain ⟨_, hnot, hcap1, hcap2⟩ := fig7_caption_ordering
  obtain ⟨_, hplot1, hplot2⟩ := fig7_plotted_ordering
  exact ⟨fig7_zero_center_eq, hnot, hcap1, hcap2, hplot1, hplot2⟩

end Papers.arxiv_2508_07386

end
