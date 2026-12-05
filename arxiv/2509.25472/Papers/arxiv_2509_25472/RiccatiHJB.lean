module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Dolinsky, "Exponential hedging for the
   Ornstein–Uhlenbeck process in the presence of linear price impact", arXiv:2509.25472,
   https://arxiv.org/abs/2509.25472, DOI: https://doi.org/10.1017/jpr.2026.10124. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25472.VariationalKernel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Smooth Riccati Matrix Coefficients and Hamilton–Jacobi–Bellman Identities

This module formalizes in Lean with standard axioms the denominator-cleared smooth Riccati matrix
coefficients $(P_{11}, P_{12}, P_{22})$ on $[0, \infty)$, the quadratic value form
$q(\delta, u, y, \Phi)$, their equivalence with the feedback trading-rate numerator/denominator
coefficients on $(0, \infty)$, and the exact scalar Riccati ODE and Hamilton–Jacobi–Bellman
identities governing optimal exponential hedging under linear temporary price impact.

## Main declarations

* `Papers.«arxiv-2509.25472».riccatiP11`, `riccatiP12`, `riccatiP22`, `riccatiQuadForm`:
  the denominator-cleared smooth Riccati matrix coefficients on $[0, \infty)$ and associated
  quadratic form.
* `Papers.«arxiv-2509.25472».mul_riccati_eq_feedbackRate`: exact equivalence between the linear
  feedback trading rate `feedbackRate` and $\delta(P_{12} y + P_{22} \Phi)$ on $(0, \infty)$.
* `Papers.«arxiv-2509.25472».riccati_ode_P11`, `riccati_ode_P12`, `riccati_ode_P22`,
  `hasDerivAt_riccatiQuadForm`, `deriv_riccatiQuadForm_hjb`: scalar Riccati ODEs and the
  Hamilton–Jacobi–Bellman verification identity on $[0, \infty)$.

## Source correspondence

* Optimal feedback rate and value kernel of `arxiv.tex`
  (Theorem 1.1, equations `\eqref{port}` and `\eqref{value}`), and general initial-holding
  Hamilton–Jacobi–Bellman Riccati equations corresponding to Lemma 3.2 (`\label{lem3}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_25472

open Set

/-- First diagonal Riccati coefficient $P_{11}(\delta, u) = \mathcal{V}(\delta, u)$ on
$[0, \infty)$. -/
noncomputable def riccatiP11 (δ u : ℝ) : ℝ :=
  hedgingValueKernel δ u

/-- Unfolding equation for `riccatiP11`. -/
theorem riccatiP11_def (δ u : ℝ) :
    riccatiP11 δ u = hedgingValueKernel δ u := by
  rfl

/-- Pointwise evaluation rule for `riccatiP11`. -/
@[simp, grind =]
theorem riccatiP11_apply (δ u : ℝ) :
    riccatiP11 δ u = hedgingValueKernel δ u := by
  rfl

/-- Off-diagonal Riccati coefficient $P_{12}(\delta, u)$ cleared of hyperbolic denominators so that
it extends smoothly to $u = 0$. -/
noncomputable def riccatiP12 (δ u : ℝ) : ℝ :=
  ((1 + δ + δ * u) * Real.sqrt (1 + δ) * Real.sinh (Real.sqrt (1 + δ) * u) +
    (1 - δ) * (Real.cosh (Real.sqrt (1 + δ) * u) - 1)) /
    hedgingValueKernelDenom δ u

/-- Unfolding equation for `riccatiP12`. -/
theorem riccatiP12_def (δ u : ℝ) :
    riccatiP12 δ u =
      ((1 + δ + δ * u) * Real.sqrt (1 + δ) * Real.sinh (Real.sqrt (1 + δ) * u) +
        (1 - δ) * (Real.cosh (Real.sqrt (1 + δ) * u) - 1)) /
        hedgingValueKernelDenom δ u := by
  rfl

/-- Pointwise evaluation rule for `riccatiP12`. -/
@[simp, grind =]
theorem riccatiP12_apply (δ u : ℝ) :
    riccatiP12 δ u =
      ((1 + δ + δ * u) * Real.sqrt (1 + δ) * Real.sinh (Real.sqrt (1 + δ) * u) +
        (1 - δ) * (Real.cosh (Real.sqrt (1 + δ) * u) - 1)) /
        hedgingValueKernelDenom δ u := by
  rfl

/-- Second diagonal Riccati coefficient $P_{22}(\delta, u)$ cleared of hyperbolic denominators so
that it extends smoothly to $u = 0$. -/
noncomputable def riccatiP22 (δ u : ℝ) : ℝ :=
  -((1 + δ) * Real.sqrt (1 + δ) * Real.sinh (Real.sqrt (1 + δ) * u)) /
    hedgingValueKernelDenom δ u

/-- Unfolding equation for `riccatiP22`. -/
theorem riccatiP22_def (δ u : ℝ) :
    riccatiP22 δ u =
      -((1 + δ) * Real.sqrt (1 + δ) * Real.sinh (Real.sqrt (1 + δ) * u)) /
        hedgingValueKernelDenom δ u := by
  rfl

/-- Pointwise evaluation rule for `riccatiP22`. -/
@[simp, grind =]
theorem riccatiP22_apply (δ u : ℝ) :
    riccatiP22 δ u =
      -((1 + δ) * Real.sqrt (1 + δ) * Real.sinh (Real.sqrt (1 + δ) * u)) /
        hedgingValueKernelDenom δ u := by
  rfl

/-- Smooth quadratic value form on $[0, \infty) \times \mathbb{R}^2$:
$$q(\delta, u, y, \Phi) = \frac{1}{2} P_{11}(\delta, u) y^2
  + P_{12}(\delta, u) y \Phi + \frac{1}{2} P_{22}(\delta, u) \Phi^2.$$ -/
noncomputable def riccatiQuadForm (δ u y Φ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * riccatiP11 δ u * y ^ 2 + riccatiP12 δ u * y * Φ +
    (1 / 2 : ℝ) * riccatiP22 δ u * Φ ^ 2

/-- Unfolding equation for `riccatiQuadForm`. -/
theorem riccatiQuadForm_def (δ u y Φ : ℝ) :
    riccatiQuadForm δ u y Φ =
      (1 / 2 : ℝ) * riccatiP11 δ u * y ^ 2 + riccatiP12 δ u * y * Φ +
        (1 / 2 : ℝ) * riccatiP22 δ u * Φ ^ 2 := by
  rfl

/-- Pointwise evaluation rule for `riccatiQuadForm`. -/
@[simp, grind =]
theorem riccatiQuadForm_apply (δ u y Φ : ℝ) :
    riccatiQuadForm δ u y Φ =
      (1 / 2 : ℝ) * riccatiP11 δ u * y ^ 2 + riccatiP12 δ u * y * Φ +
        (1 / 2 : ℝ) * riccatiP22 δ u * Φ ^ 2 := by
  rfl

/-- Initial condition `riccatiP11 δ 0 = 0` for `0 ≤ δ`. -/
theorem riccatiP11_zero {δ : ℝ} (hδ : 0 ≤ δ) : riccatiP11 δ 0 = 0 :=
  hedgingValueKernel_zero hδ

/-- Initial condition `riccatiP12 δ 0 = 0`. -/
theorem riccatiP12_zero (δ : ℝ) : riccatiP12 δ 0 = 0 := by
  simp [riccatiP12]

/-- Initial condition `riccatiP22 δ 0 = 0`. -/
theorem riccatiP22_zero (δ : ℝ) : riccatiP22 δ 0 = 0 := by
  simp [riccatiP22]

/-- Initial condition `riccatiQuadForm δ 0 y Φ = 0` for `0 ≤ δ`. -/
theorem riccatiQuadForm_zero {δ : ℝ} (hδ : 0 ≤ δ) (y Φ : ℝ) :
    riccatiQuadForm δ 0 y Φ = 0 := by
  rw [riccatiQuadForm_def, riccatiP11_zero hδ, riccatiP12_zero, riccatiP22_zero]
  ring

/-- Smoothness (`C^∞`) of `riccatiP11 δ` on `[0, ∞)` for `0 < δ`. -/
theorem contDiffOn_riccatiP11 {δ : ℝ} (hδ : 0 < δ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (riccatiP11 δ) (Ici 0) :=
  contDiffOn_hedgingValueKernel hδ

/-- Smoothness (`C^∞`) of `riccatiP12 δ` at any `u ≥ 0` (`0 < δ`). -/
theorem contDiffAt_riccatiP12 {δ u : ℝ} (hδ : 0 < δ) (hu : 0 ≤ u) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (riccatiP12 δ) u := by
  unfold riccatiP12
  have hnum : ContDiffAt ℝ n
      (fun v : ℝ ↦ (1 + δ + δ * v) * Real.sqrt (1 + δ) * Real.sinh (Real.sqrt (1 + δ) * v) +
        (1 - δ) * (Real.cosh (Real.sqrt (1 + δ) * v) - 1)) u := by
    fun_prop
  exact hnum.div (contDiff_hedgingValueKernelDenom δ).contDiffAt
    (hedgingValueKernelDenom_ne_zero hδ hu)

/-- Smoothness (`C^∞`) of `riccatiP12 δ` on `[0, ∞)` for `0 < δ`. -/
theorem contDiffOn_riccatiP12 {δ : ℝ} (hδ : 0 < δ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (riccatiP12 δ) (Ici 0) :=
  fun _ hu ↦ (contDiffAt_riccatiP12 hδ hu).contDiffWithinAt

/-- Smoothness (`C^∞`) of `riccatiP22 δ` at any `u ≥ 0` (`0 < δ`). -/
theorem contDiffAt_riccatiP22 {δ u : ℝ} (hδ : 0 < δ) (hu : 0 ≤ u) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (riccatiP22 δ) u := by
  unfold riccatiP22
  have hnum : ContDiffAt ℝ n
      (fun v : ℝ ↦ -((1 + δ) * Real.sqrt (1 + δ) * Real.sinh (Real.sqrt (1 + δ) * v))) u := by
    fun_prop
  exact hnum.div (contDiff_hedgingValueKernelDenom δ).contDiffAt
    (hedgingValueKernelDenom_ne_zero hδ hu)

/-- Smoothness (`C^∞`) of `riccatiP22 δ` on `[0, ∞)` for `0 < δ`. -/
theorem contDiffOn_riccatiP22 {δ : ℝ} (hδ : 0 < δ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (riccatiP22 δ) (Ici 0) :=
  fun _ hu ↦ (contDiffAt_riccatiP22 hδ hu).contDiffWithinAt

/-- Smoothness (`C^∞`) of `fun u ↦ riccatiQuadForm δ u y Φ` on `[0, ∞)` for `0 < δ`. -/
theorem contDiffOn_riccatiQuadForm {δ : ℝ} (hδ : 0 < δ) (y Φ : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun u ↦ riccatiQuadForm δ u y Φ) (Ici 0) := by
  unfold riccatiQuadForm
  exact (((contDiffOn_const.mul (contDiffOn_riccatiP11 hδ)).mul contDiffOn_const).add
    (((contDiffOn_riccatiP12 hδ).mul contDiffOn_const).mul contDiffOn_const)).add
    ((contDiffOn_const.mul (contDiffOn_riccatiP22 hδ)).mul contDiffOn_const)

/-- Exact identity `riccatiP12 δ u = feedbackNumerCoeff δ u / feedbackDenomCoeff δ u` for `0 < δ`
and `0 < u`. -/
theorem riccatiP12_eq_div_feedback {δ u : ℝ} (hδ : 0 < δ) (hu : 0 < u) :
    riccatiP12 δ u = feedbackNumerCoeff δ u / feedbackDenomCoeff δ u := by
  rw [riccatiP12_def, ← feedbackNumerCoeff_mul_sinh hδ u,
    ← feedbackDenomCoeff_mul_sinh hδ hu.ne']
  have ha : 0 < Real.sqrt (1 + δ) := Real.sqrt_pos.mpr (by linarith)
  have hs : 0 < Real.sinh (Real.sqrt (1 + δ) * u) := Real.sinh_pos_iff.mpr (mul_pos ha hu)
  have hfac_ne : (1 + δ) * Real.sqrt (1 + δ) * Real.sinh (Real.sqrt (1 + δ) * u) ≠ 0 := by
    positivity
  exact mul_div_mul_right _ _ hfac_ne

/-- Exact identity `riccatiP22 δ u = -(feedbackDenomCoeff δ u)⁻¹` for `0 < δ` and `0 < u`. -/
theorem riccatiP22_eq_neg_inv_feedback {δ u : ℝ} (hδ : 0 < δ) (hu : 0 < u) :
    riccatiP22 δ u = -(feedbackDenomCoeff δ u)⁻¹ := by
  rw [riccatiP22_def, ← feedbackDenomCoeff_mul_sinh hδ hu.ne']
  have hden_ne := feedbackDenomCoeff_ne_zero hδ hu
  have ha : 0 < Real.sqrt (1 + δ) := Real.sqrt_pos.mpr (by linarith)
  have hs : 0 < Real.sinh (Real.sqrt (1 + δ) * u) := Real.sinh_pos_iff.mpr (mul_pos ha hu)
  have hfac_ne : (1 + δ) * Real.sqrt (1 + δ) * Real.sinh (Real.sqrt (1 + δ) * u) ≠ 0 := by
    positivity
  field_simp [hden_ne, hfac_ne]

/-- On `(0, ∞)`, `δ * (riccatiP12 δ u * y + riccatiP22 δ u * Φ)` coincides with
`feedbackRate δ u y Φ`. -/
theorem mul_riccati_eq_feedbackRate {δ u : ℝ} (hδ : 0 < δ) (hu : 0 < u) (y Φ : ℝ) :
    δ * (riccatiP12 δ u * y + riccatiP22 δ u * Φ) = feedbackRate δ u y Φ := by
  rw [riccatiP12_eq_div_feedback hδ hu, riccatiP22_eq_neg_inv_feedback hδ hu, feedbackRate_def]
  have hden_ne := feedbackDenomCoeff_ne_zero hδ hu
  field_simp [hden_ne]; ring

/-- Exact Riccati differential equation for $P_{11}$ at every $u \ge 0$ (`0 < δ`):
$$\dot{P}_{11}(\delta, u) + 2 P_{11}(\delta, u) + P_{11}(\delta, u)^2
  - \delta P_{12}(\delta, u)^2 = 0.$$ -/
theorem riccati_ode_P11 {δ u : ℝ} (hδ : 0 < δ) (hu : 0 ≤ u) :
    HasDerivAt (riccatiP11 δ)
      (-2 * riccatiP11 δ u - riccatiP11 δ u ^ 2 + δ * riccatiP12 δ u ^ 2) u := by
  have hd := hasDerivAt_hedgingValueKernel hδ hu
  rw [riccatiP11_def]
  refine hd.congr_deriv ?_
  simp only [hedgingValueAuxA_def, hedgingValueAuxB_def, hedgingValueKernel_def, riccatiP12_def]
  have h1 : 0 < 1 + δ := by linarith
  have hD_ne := hedgingValueKernelDenom_ne_zero hδ hu
  set D := hedgingValueKernelDenom δ u
  have hD_def := hedgingValueKernelDenom_def δ u
  set a := Real.sqrt (1 + δ)
  have ha2 : a ^ 2 = 1 + δ := Real.sq_sqrt h1.le
  set x := a * u
  set S := Real.sinh x
  set C := Real.cosh x
  have hcs : C ^ 2 - S ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  field_simp [hD_ne]
  rw [show D = a * (1 + δ + δ * u) * S + (1 + δ ^ 2) * C + 2 * δ from hD_def]
  linear_combination
    (C ^ 2 + 2 * a * S * C + a ^ 2 * C ^ 2 + 3 * δ * C ^ 2 - 3 * δ * S ^ 2 +
      2 * δ * a * S * C + 2 * δ * a ^ 2 * C ^ 2 + 2 * δ * u * C ^ 2 - 2 * δ * u * S ^ 2 +
      2 * δ * u * a * S * C + 2 * δ * u * a ^ 2 * C ^ 2 + 3 * δ ^ 2 * C ^ 2 -
      3 * δ ^ 2 * S ^ 2 + δ ^ 2 * a ^ 2 * C ^ 2 + 4 * δ ^ 2 * u * C ^ 2 -
      4 * δ ^ 2 * u * S ^ 2 + 2 * δ ^ 2 * u * a ^ 2 * C ^ 2 + δ ^ 2 * u ^ 2 * C ^ 2 -
      δ ^ 2 * u ^ 2 * S ^ 2 + δ ^ 2 * u ^ 2 * a ^ 2 * C ^ 2 + δ ^ 3 * C ^ 2 - δ ^ 3 * S ^ 2 +
      2 * δ ^ 3 * u * C ^ 2 - 2 * δ ^ 3 * u * S ^ 2 + δ ^ 3 * u ^ 2 * C ^ 2 -
      δ ^ 3 * u ^ 2 * S ^ 2) * ha2 +
    (3 * δ + 2 * δ * u + 6 * δ ^ 2 + 6 * δ ^ 2 * u + δ ^ 2 * u ^ 2 + 3 * δ ^ 3 +
      6 * δ ^ 3 * u + 2 * δ ^ 3 * u ^ 2 + 2 * δ ^ 4 * u + δ ^ 4 * u ^ 2) * hcs

/-- Exact Riccati differential equation for $P_{12}$ at every $u \ge 0$ (`0 < δ`):
$$\dot{P}_{12}(\delta, u) + (1 + P_{11}(\delta, u))(P_{12}(\delta, u) - 1)
  - \delta P_{12}(\delta, u) P_{22}(\delta, u) = 0.$$ -/
theorem riccati_ode_P12 {δ u : ℝ} (hδ : 0 < δ) (hu : 0 ≤ u) :
    HasDerivAt (riccatiP12 δ)
      (-(1 + riccatiP11 δ u) * (riccatiP12 δ u - 1) + δ * riccatiP12 δ u * riccatiP22 δ u) u := by
  let a := Real.sqrt (1 + δ)
  have harg : HasDerivAt (fun v : ℝ ↦ a * v) a u :=
    ((hasDerivAt_id' u).const_mul a).congr_deriv (mul_one a)
  have hlin : HasDerivAt (fun v : ℝ ↦ (1 + δ + δ * v) * a) (δ * a) u :=
    ((((hasDerivAt_id' u).const_mul δ).const_add (1 + δ)).mul_const a).congr_deriv (by ring)
  have hnum : HasDerivAt
      (fun v : ℝ ↦ (1 + δ + δ * v) * a * Real.sinh (a * v) + (1 - δ) * (Real.cosh (a * v) - 1))
      ((δ * a * Real.sinh (a * u) + (1 + δ + δ * u) * a * (Real.cosh (a * u) * a)) +
        (1 - δ) * (Real.sinh (a * u) * a)) u :=
    (hlin.mul harg.sinh).add ((harg.cosh.sub_const 1).const_mul (1 - δ))
  have hden := hasDerivAt_hedgingValueKernelDenom δ u
  have hD_ne := hedgingValueKernelDenom_ne_zero hδ hu
  have hquot := hnum.div hden hD_ne
  change HasDerivAt ((fun v ↦ (1 + δ + δ * v) * a * Real.sinh (a * v) +
      (1 - δ) * (Real.cosh (a * v) - 1)) / hedgingValueKernelDenom δ) _ u
  refine hquot.congr_deriv ?_
  simp only [riccatiP11_def, hedgingValueKernel_def, riccatiP12_def, riccatiP22_def]
  set D := hedgingValueKernelDenom δ u
  have hD_def := hedgingValueKernelDenom_def δ u
  dsimp only [a]
  set b := Real.sqrt (1 + δ)
  set x := b * u
  set S := Real.sinh x
  set C := Real.cosh x
  field_simp [hD_ne]
  rw [show D = b * (1 + δ + δ * u) * S + (1 + δ ^ 2) * C + 2 * δ from hD_def]
  ring

/-- Exact Riccati differential equation for $P_{22}$ at every $u \ge 0$ (`0 < δ`):
$$\dot{P}_{22}(\delta, u) - \delta P_{22}(\delta, u)^2 + (P_{12}(\delta, u) - 1)^2 = 0.$$ -/
theorem riccati_ode_P22 {δ u : ℝ} (hδ : 0 < δ) (hu : 0 ≤ u) :
    HasDerivAt (riccatiP22 δ)
      (δ * riccatiP22 δ u ^ 2 - (riccatiP12 δ u - 1) ^ 2) u := by
  have h1 : 0 < 1 + δ := by linarith
  let a := Real.sqrt (1 + δ)
  have harg : HasDerivAt (fun v : ℝ ↦ a * v) a u :=
    ((hasDerivAt_id' u).const_mul a).congr_deriv (mul_one a)
  have hnum : HasDerivAt (fun v : ℝ ↦ -((1 + δ) * a * Real.sinh (a * v)))
      (-((1 + δ) * a * (Real.cosh (a * u) * a))) u :=
    (harg.sinh.const_mul ((1 + δ) * a)).neg
  have hden := hasDerivAt_hedgingValueKernelDenom δ u
  have hD_ne := hedgingValueKernelDenom_ne_zero hδ hu
  have hquot := hnum.div hden hD_ne
  change HasDerivAt ((fun v ↦ -((1 + δ) * a * Real.sinh (a * v))) / hedgingValueKernelDenom δ) _ u
  refine hquot.congr_deriv ?_
  simp only [riccatiP22_def, riccatiP12_def]
  set D := hedgingValueKernelDenom δ u
  have hD_def := hedgingValueKernelDenom_def δ u
  dsimp only [a]
  set b := Real.sqrt (1 + δ)
  have hb2 : b ^ 2 = 1 + δ := Real.sq_sqrt h1.le
  set x := b * u
  set S := Real.sinh x
  set C := Real.cosh x
  have hcs : C ^ 2 - S ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  field_simp [hD_ne]
  rw [show D = b * (1 + δ + δ * u) * S + (1 + δ ^ 2) * C + 2 * δ from hD_def]
  linear_combination
    (-C ^ 2 + S ^ 2 - 2 * δ * C - δ * C ^ 2 + δ * S ^ 2 - 2 * δ ^ 2 * C -
      δ ^ 2 * C ^ 2 - δ ^ 3 * C ^ 2) * hb2 +
    (-1 - 2 * δ - δ ^ 2) * hcs

/-- Differentiability (`HasDerivAt`) of `fun v ↦ riccatiQuadForm δ v y Φ` at every `u ≥ 0`
(`0 < δ`), with derivative given by the Hamilton–Jacobi–Bellman Riccati generator. -/
theorem hasDerivAt_riccatiQuadForm {δ u : ℝ} (hδ : 0 < δ) (hu : 0 ≤ u) (y Φ : ℝ) :
    let q_y := riccatiP11 δ u * y + riccatiP12 δ u * Φ
    let q_Φ := riccatiP12 δ u * y + riccatiP22 δ u * Φ
    HasDerivAt (fun v ↦ riccatiQuadForm δ v y Φ)
      (Φ * y - y * q_y + (1 / 2 : ℝ) * δ * q_Φ ^ 2 - (1 / 2 : ℝ) * (q_y - Φ) ^ 2) u := by
  dsimp only
  unfold riccatiQuadForm
  have h11 := ((riccati_ode_P11 hδ hu).const_mul (1 / 2 : ℝ)).mul_const (y ^ 2)
  have h12 := ((riccati_ode_P12 hδ hu).mul_const y).mul_const Φ
  have h22 := ((riccati_ode_P22 hδ hu).const_mul (1 / 2 : ℝ)).mul_const (Φ ^ 2)
  refine ((h11.add h12).add h22).congr_deriv ?_
  ring

/-- Pointwise Hamilton–Jacobi–Bellman Riccati PDE/ODE identity on all `u ≥ 0` (`0 < δ`):
$$\partial_u q(\delta, u, y, \Phi) - \Phi y + y q_y
  - \frac{1}{2}\delta q_\Phi^2 + \frac{1}{2}(q_y - \Phi)^2 = 0.$$ -/
theorem deriv_riccatiQuadForm_hjb {δ u : ℝ} (hδ : 0 < δ) (hu : 0 ≤ u) (y Φ : ℝ) :
    let q_y := riccatiP11 δ u * y + riccatiP12 δ u * Φ
    let q_Φ := riccatiP12 δ u * y + riccatiP22 δ u * Φ
    deriv (fun v ↦ riccatiQuadForm δ v y Φ) u - Φ * y + y * q_y -
      (1 / 2 : ℝ) * δ * q_Φ ^ 2 + (1 / 2 : ℝ) * (q_y - Φ) ^ 2 = 0 := by
  dsimp only
  rw [(hasDerivAt_riccatiQuadForm hδ hu y Φ).deriv]
  ring

end Papers.arxiv_2509_25472
