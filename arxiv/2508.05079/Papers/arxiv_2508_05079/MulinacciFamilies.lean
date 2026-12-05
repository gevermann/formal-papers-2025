module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabrina Mulinacci, Massimo Ricci, "Kaminsky
   Type Functional Equations and Bivariate Residual Lifetimes Distributions", arXiv:2508.05079,
   https://arxiv.org/abs/2508.05079. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_05079.KaminskyEquations

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Monotone.Union

/-!
# Mulinacci Weak-LMP Survival Families and Convex Distortion Preservation

This module formalizes the four-parameter and five-parameter Mulinacci weak lack-of-memory
bivariate survival families of Mulinacci and Ricci (2025), *Kaminsky Type Functional Equations
and Bivariate Residual Lifetimes Distributions* (`arXiv:2508.05079`), together with convex
increasing distortion preservation for `IsStrictBivariateSurvival`:

* **Four-parameter Mulinacci weak-LMP family (`\label{MU_LMP}`, lines 327–337)**:
  `mulinacciWeakLmp`, its piecewise representation on `x ≥ y` vs `x < y`,
  `IsStrictBivariateSurvival` structure (Mulinacci 2018, Theorem 5.1), satisfaction of
  `SatisfiesWeakLmp` and `SatisfiesGenWeakMO`, univariate marginals `mulinacciMarginal`, and
  hazard rates `mulinacciHazardRate`.
* **Five-parameter generalized Mulinacci family (`\label{MU_LMP_G}`, lines 556–568)**:
  `mulinacciGenWeakLmp`, positivity, normalization, `[0, 1]` upper bound, strict coordinatewise
  antitonicity, satisfaction of `SatisfiesWeakLmp`, recovery of `mulinacciWeakLmp` when
  `γ₁ = γ₂ = γ` and `λ = γ / α`, diagonal singularity mass `mulinacciGenSingularityMass`,
  and the full necessary-and-sufficient admissibility characterization
  `isStrictBivariateSurvival_mulinacciGenWeakLmp_iff`.
* **Convex increasing distortion**: `isStrictBivariateSurvival_comp_convex`, showing that any
  continuous, strictly increasing, convex bijection `h : [0, 1] → [0, 1]` preserves
  `IsStrictBivariateSurvival`.
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology

namespace Papers.arxiv_2508_05079

/-! ### 1. Four-Parameter Mulinacci Weak-LMP Survival Family (`\label{MU_LMP}`) -/

/-- The inner base expression `α₂ exp(γ x) + α₁ exp(γ y) + (1 - α₁ - α₂) exp(γ max x y)` of the
4-parameter Mulinacci survival family. -/
def mulinacciBase (γ α₁ α₂ x y : ℝ) : ℝ :=
  α₂ * Real.exp (γ * x) + α₁ * Real.exp (γ * y) + (1 - α₁ - α₂) * Real.exp (γ * max x y)

/-- Definitional unfolding of `mulinacciBase`. -/
theorem mulinacciBase_def (γ α₁ α₂ x y : ℝ) :
    mulinacciBase γ α₁ α₂ x y =
      α₂ * Real.exp (γ * x) + α₁ * Real.exp (γ * y) + (1 - α₁ - α₂) * Real.exp (γ * max x y) :=
  (rfl)

/-- Strict positivity of `mulinacciBase` for `α₁, α₂ > 0` and `α₁ + α₂ ≤ 1`. -/
theorem mulinacciBase_pos (γ : ℝ) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hα₁₂ : α₁ + α₂ ≤ 1) (x y : ℝ) :
    0 < mulinacciBase γ α₁ α₂ x y := by
  rw [mulinacciBase_def]
  have h1 : 0 < α₂ * Real.exp (γ * x) := mul_pos hα₂ (Real.exp_pos _)
  have h2 : 0 < α₁ * Real.exp (γ * y) := mul_pos hα₁ (Real.exp_pos _)
  have h3 : 0 ≤ (1 - α₁ - α₂) * Real.exp (γ * max x y) :=
    mul_nonneg (by linarith) (Real.exp_pos _).le
  linarith

/-- Lower bound `1 ≤ mulinacciBase γ α₁ α₂ x y` for `γ ≥ 0` and `x, y ≥ 0`. -/
theorem one_le_mulinacciBase {γ α₁ α₂ x y : ℝ} (hγ : 0 ≤ γ) (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1 ≤ mulinacciBase γ α₁ α₂ x y := by
  rw [mulinacciBase_def]
  have h1 := mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hγ hx)) hα₂.le
  have h2 := mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hγ hy)) hα₁.le
  have h3 : (1 - α₁ - α₂) * 1 ≤ (1 - α₁ - α₂) * Real.exp (γ * max x y) :=
    mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hγ (le_max_of_le_left hx)))
      (by linarith)
  linarith

/-- Diagonal evaluation `mulinacciBase γ α₁ α₂ t t = exp(γ t)`. -/
theorem mulinacciBase_diag (γ α₁ α₂ t : ℝ) :
    mulinacciBase γ α₁ α₂ t t = Real.exp (γ * t) := by
  rw [mulinacciBase_def, max_self]; ring

/-- Diagonal shift identity for `mulinacciBase`. -/
theorem mulinacciBase_add_diag (γ α₁ α₂ x y t : ℝ) :
    mulinacciBase γ α₁ α₂ (x + t) (y + t) =
      mulinacciBase γ α₁ α₂ x y * Real.exp (γ * t) := by
  rw [mulinacciBase_def, mulinacciBase_def, max_add_add_right]
  have e1 : Real.exp (γ * (x + t)) = Real.exp (γ * x) * Real.exp (γ * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (γ * (y + t)) = Real.exp (γ * y) * Real.exp (γ * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (γ * (max x y + t)) = Real.exp (γ * max x y) * Real.exp (γ * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2, e3]; ring

/-- Logarithmic diagonal shift identity for `mulinacciBase`. -/
theorem log_mulinacciBase_add_diag {γ α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hα₁₂ : α₁ + α₂ ≤ 1) (x y t : ℝ) :
    Real.log (mulinacciBase γ α₁ α₂ (x + t) (y + t)) =
      Real.log (mulinacciBase γ α₁ α₂ x y) + γ * t := by
  rw [mulinacciBase_add_diag,
    Real.log_mul (mulinacciBase_pos γ hα₁ hα₂ hα₁₂ x y).ne' (Real.exp_pos _).ne',
    Real.log_exp]

/-- Logarithmic diagonal evaluation for `mulinacciBase`. -/
theorem log_mulinacciBase_diag (γ α₁ α₂ t : ℝ) :
    Real.log (mulinacciBase γ α₁ α₂ t t) = γ * t := by
  rw [mulinacciBase_diag, Real.log_exp]

private lemma mulinacciBase_of_ge {γ α₁ α₂ x y : ℝ} (hyx : y ≤ x) :
    mulinacciBase γ α₁ α₂ x y =
      Real.exp (γ * y) * (α₁ + (1 - α₁) * Real.exp (γ * (x - y))) := by
  rw [mulinacciBase_def, max_eq_left hyx]
  have hex : Real.exp (γ * x) = Real.exp (γ * y) * Real.exp (γ * (x - y)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hex]; ring

private lemma mulinacciBase_of_lt {γ α₁ α₂ x y : ℝ} (hxy : x < y) :
    mulinacciBase γ α₁ α₂ x y =
      Real.exp (γ * x) * (α₂ + (1 - α₂) * Real.exp (γ * (y - x))) := by
  rw [mulinacciBase_def, max_eq_right hxy.le]
  have hey : Real.exp (γ * y) = Real.exp (γ * x) * Real.exp (γ * (y - x)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hey]; ring

private lemma linearExp_pos {γ α_i : ℝ} (h0 : 0 < α_i) (h1 : α_i < 1) (z : ℝ) :
    0 < α_i + (1 - α_i) * Real.exp (γ * z) := by
  have h2 : 0 < (1 - α_i) * Real.exp (γ * z) := mul_pos (by linarith) (Real.exp_pos _)
  linarith

/-- The 4-parameter Mulinacci (2018) bivariate weak lack-of-memory survival family
`\bar G_{\alpha,\gamma,\alpha_1,\alpha_2}(x,y)` (`\label{MU_LMP}`, line 329). -/
def mulinacciWeakLmp (α γ α₁ α₂ x y : ℝ) : ℝ :=
  (α₂ * Real.exp (γ * x) + α₁ * Real.exp (γ * y) +
    (1 - α₁ - α₂) * Real.exp (γ * max x y)) ^ (-1 / α)

/-- Definitional unfolding of `mulinacciWeakLmp`. -/
theorem mulinacciWeakLmp_def (α γ α₁ α₂ x y : ℝ) :
    mulinacciWeakLmp α γ α₁ α₂ x y =
      (α₂ * Real.exp (γ * x) + α₁ * Real.exp (γ * y) +
        (1 - α₁ - α₂) * Real.exp (γ * max x y)) ^ (-1 / α) := (rfl)

/-- Univariate marginal survival function `\bar G_{\alpha,\gamma,\alpha_i,i}(z)` (line 337). -/
def mulinacciMarginal (α γ α_i z : ℝ) : ℝ :=
  (α_i + (1 - α_i) * Real.exp (γ * z)) ^ (-1 / α)

/-- Definitional unfolding of `mulinacciMarginal`. -/
theorem mulinacciMarginal_def (α γ α_i z : ℝ) :
    mulinacciMarginal α γ α_i z = (α_i + (1 - α_i) * Real.exp (γ * z)) ^ (-1 / α) := (rfl)

/-- Hazard rate `r_{\alpha,\gamma,\alpha_i,i}(z)` associated to `mulinacciMarginal` (line 337). -/
def mulinacciHazardRate (α γ α_i z : ℝ) : ℝ :=
  (γ * (1 - α_i) / α) * (Real.exp (γ * z) / (α_i + (1 - α_i) * Real.exp (γ * z)))

/-- Definitional unfolding of `mulinacciHazardRate`. -/
theorem mulinacciHazardRate_def (α γ α_i z : ℝ) :
    mulinacciHazardRate α γ α_i z =
      (γ * (1 - α_i) / α) * (Real.exp (γ * z) / (α_i + (1 - α_i) * Real.exp (γ * z))) := (rfl)

/-- Strict positivity of `mulinacciWeakLmp` when `α₁, α₂ > 0` and `α₁ + α₂ ≤ 1`. -/
theorem mulinacciWeakLmp_pos (α γ : ℝ) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hα₁₂ : α₁ + α₂ ≤ 1) (x y : ℝ) :
    0 < mulinacciWeakLmp α γ α₁ α₂ x y :=
  Real.rpow_pos_of_pos (mulinacciBase_pos γ hα₁ hα₂ hα₁₂ x y) _

/-- Upper bound `mulinacciWeakLmp α γ α₁ α₂ x y ≤ 1` for `α > 0`, `γ ≥ 0`, and `x, y ≥ 0`. -/
theorem mulinacciWeakLmp_le_one {α γ α₁ α₂ x y : ℝ} (hα : 0 < α) (hγ : 0 ≤ γ)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    mulinacciWeakLmp α γ α₁ α₂ x y ≤ 1 := by
  rw [mulinacciWeakLmp_def]
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (one_le_mulinacciBase hγ hα₁ hα₂ hα₁₂ hx hy)
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hα.le)

/-- Normalization `mulinacciWeakLmp α γ α₁ α₂ 0 0 = 1`. -/
theorem mulinacciWeakLmp_zero_zero (α γ α₁ α₂ : ℝ) :
    mulinacciWeakLmp α γ α₁ α₂ 0 0 = 1 := by
  rw [mulinacciWeakLmp_def]
  change mulinacciBase γ α₁ α₂ 0 0 ^ (-1 / α) = 1
  rw [mulinacciBase_diag, mul_zero, Real.exp_zero, Real.one_rpow]

/-- Diagonal evaluation `mulinacciWeakLmp α γ α₁ α₂ t t = exp(-(γ t / α))`. -/
@[simp]
theorem mulinacciWeakLmp_diag (α γ α₁ α₂ t : ℝ) :
    mulinacciWeakLmp α γ α₁ α₂ t t = Real.exp (-(γ * t / α)) := by
  rw [mulinacciWeakLmp_def]
  change mulinacciBase γ α₁ α₂ t t ^ (-1 / α) = _
  rw [mulinacciBase_diag, ← Real.exp_mul]; congr 1; ring

/-- Piecewise branch of `mulinacciWeakLmp` for `x ≥ y` (`\label{MU_LMP}`, line 332). -/
theorem mulinacciWeakLmp_eq_of_ge {α γ α₁ α₂ x y : ℝ} (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1)
    (hyx : y ≤ x) :
    mulinacciWeakLmp α γ α₁ α₂ x y =
      Real.exp (-(γ * y / α)) * (α₁ + (1 - α₁) * Real.exp (γ * (x - y))) ^ (-1 / α) := by
  rw [mulinacciWeakLmp_def]
  change mulinacciBase γ α₁ α₂ x y ^ (-1 / α) = _
  rw [mulinacciBase_of_ge hyx,
    Real.mul_rpow (Real.exp_pos _).le (linearExp_pos hα₁0 hα₁1 _).le, ← Real.exp_mul]
  congr 2; ring

/-- Piecewise branch of `mulinacciWeakLmp` for `x < y` (`\label{MU_LMP}`, line 333). -/
theorem mulinacciWeakLmp_eq_of_lt {α γ α₁ α₂ x y : ℝ} (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1)
    (hxy : x < y) :
    mulinacciWeakLmp α γ α₁ α₂ x y =
      Real.exp (-(γ * x / α)) * (α₂ + (1 - α₂) * Real.exp (γ * (y - x))) ^ (-1 / α) := by
  rw [mulinacciWeakLmp_def]
  change mulinacciBase γ α₁ α₂ x y ^ (-1 / α) = _
  rw [mulinacciBase_of_lt hxy,
    Real.mul_rpow (Real.exp_pos _).le (linearExp_pos hα₂0 hα₂1 _).le, ← Real.exp_mul]
  congr 2; ring

/-- Complete piecewise representation of `mulinacciWeakLmp` (`\label{MU_LMP}`, lines 331–334). -/
theorem mulinacciWeakLmp_eq_ite {α γ α₁ α₂ : ℝ} (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1)
    (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (x y : ℝ) :
    mulinacciWeakLmp α γ α₁ α₂ x y =
      if y ≤ x then
        Real.exp (-(γ * y / α)) * (α₁ + (1 - α₁) * Real.exp (γ * (x - y))) ^ (-1 / α)
      else
        Real.exp (-(γ * x / α)) * (α₂ + (1 - α₂) * Real.exp (γ * (y - x))) ^ (-1 / α) := by
  split_ifs with hyx
  · exact mulinacciWeakLmp_eq_of_ge hα₁0 hα₁1 hyx
  · exact mulinacciWeakLmp_eq_of_lt hα₂0 hα₂1 (not_le.mp hyx)

/-- Multiplicative diagonal shift identity for `mulinacciWeakLmp`. -/
theorem mulinacciWeakLmp_add_diag {α γ α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hα₁₂ : α₁ + α₂ ≤ 1) (x y t : ℝ) :
    mulinacciWeakLmp α γ α₁ α₂ (x + t) (y + t) =
      mulinacciWeakLmp α γ α₁ α₂ x y * mulinacciWeakLmp α γ α₁ α₂ t t := by
  rw [mulinacciWeakLmp_def, mulinacciWeakLmp_def, mulinacciWeakLmp_def]
  change mulinacciBase γ α₁ α₂ (x + t) (y + t) ^ (-1 / α) =
    mulinacciBase γ α₁ α₂ x y ^ (-1 / α) * mulinacciBase γ α₁ α₂ t t ^ (-1 / α)
  rw [mulinacciBase_add_diag,
    Real.mul_rpow (mulinacciBase_pos γ hα₁ hα₂ hα₁₂ x y).le (Real.exp_pos _).le,
    mulinacciBase_diag]

/-- `mulinacciWeakLmp α γ α₁ α₂` satisfies `SatisfiesWeakLmp` (`\label{weak standard equation}`,
line 336). -/
theorem satisfiesWeakLmp_mulinacciWeakLmp {α γ α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hα₁₂ : α₁ + α₂ ≤ 1) :
    SatisfiesWeakLmp (mulinacciWeakLmp α γ α₁ α₂) := by
  rw [satisfiesWeakLmp_iff]
  intro x y t _ _ _
  exact mulinacciWeakLmp_add_diag hα₁ hα₂ hα₁₂ x y t

/-- First univariate marginal `z ↦ mulinacciWeakLmp α γ α₁ α₂ z 0` for `z ≥ 0` (line 337). -/
theorem mulinacciWeakLmp_zero_right {α γ α₁ α₂ z : ℝ} (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1)
    (hz : 0 ≤ z) :
    mulinacciWeakLmp α γ α₁ α₂ z 0 = mulinacciMarginal α γ α₁ z := by
  rw [mulinacciWeakLmp_eq_of_ge hα₁0 hα₁1 hz, mul_zero, zero_div, neg_zero, Real.exp_zero,
    one_mul, sub_zero, mulinacciMarginal_def]

/-- Second univariate marginal `z ↦ mulinacciWeakLmp α γ α₁ α₂ 0 z` for `z ≥ 0` (line 337). -/
theorem mulinacciWeakLmp_zero_left {α γ α₁ α₂ z : ℝ} (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1)
    (hz : 0 ≤ z) :
    mulinacciWeakLmp α γ α₁ α₂ 0 z = mulinacciMarginal α γ α₂ z := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · simp [mulinacciMarginal_def]
  · rw [mulinacciWeakLmp_eq_of_lt hα₂0 hα₂1 hz_pos, mul_zero, zero_div, neg_zero, Real.exp_zero,
      one_mul, sub_zero, mulinacciMarginal_def]

/-- Normalization `mulinacciMarginal α γ α_i 0 = 1`. -/
@[simp]
theorem mulinacciMarginal_zero (α γ α_i : ℝ) :
    mulinacciMarginal α γ α_i 0 = 1 := by
  rw [mulinacciMarginal_def, mul_zero, Real.exp_zero, mul_one, add_sub_cancel, Real.one_rpow]

/-- Positivity of `mulinacciMarginal α γ α_i z` for `0 < α_i < 1`. -/
theorem mulinacciMarginal_pos (α γ : ℝ) {α_i : ℝ} (h0 : 0 < α_i) (h1 : α_i < 1) (z : ℝ) :
    0 < mulinacciMarginal α γ α_i z :=
  Real.rpow_pos_of_pos (linearExp_pos h0 h1 z) _

/-- Derivative of `mulinacciMarginal α γ α_i` in terms of `mulinacciHazardRate` (line 337):
`S'(z) = -r(z) S(z)`. -/
theorem hasDerivAt_mulinacciMarginal {α γ α_i : ℝ} (hα : α ≠ 0) (h0 : 0 < α_i) (h1 : α_i < 1)
    (z : ℝ) :
    HasDerivAt (mulinacciMarginal α γ α_i)
      (-mulinacciHazardRate α γ α_i z * mulinacciMarginal α γ α_i z) z := by
  let u : ℝ → ℝ := fun w ↦ α_i + (1 - α_i) * Real.exp (γ * w)
  have hu_pos : 0 < u z := linearExp_pos h0 h1 z
  have hu_deriv : HasDerivAt u ((1 - α_i) * (Real.exp (γ * z) * γ)) z := by
    have hlin : HasDerivAt (fun w : ℝ ↦ γ * w) γ z := by
      simpa using (hasDerivAt_id z).const_mul γ
    exact ((hlin.exp).const_mul (1 - α_i)).const_add α_i
  have hrpow : HasDerivAt (fun w ↦ u w ^ (-1 / α))
      (((1 - α_i) * (Real.exp (γ * z) * γ)) * (-1 / α) * u z ^ (-1 / α - 1)) z :=
    hu_deriv.rpow_const (Or.inl hu_pos.ne')
  convert hrpow using 1
  · rfl
  · rw [Real.rpow_sub_one hu_pos.ne', mulinacciHazardRate_def, mulinacciMarginal_def]
    change -((γ * (1 - α_i) / α) * (Real.exp (γ * z) / u z)) * u z ^ (-1 / α) =
      (1 - α_i) * (Real.exp (γ * z) * γ) * (-1 / α) * (u z ^ (-1 / α) / u z)
    field_simp [hα, hu_pos.ne']

/-- Hazard rate identity `r_{\alpha,\gamma,\alpha_i,i}(z) = -S'(z) / S(z)` (line 337). -/
theorem neg_deriv_div_mulinacciMarginal {α γ α_i : ℝ} (hα : α ≠ 0) (h0 : 0 < α_i)
    (h1 : α_i < 1) (z : ℝ) :
    -deriv (mulinacciMarginal α γ α_i) z / mulinacciMarginal α γ α_i z =
      mulinacciHazardRate α γ α_i z := by
  rw [(hasDerivAt_mulinacciMarginal hα h0 h1 z).deriv]
  have hS_ne : mulinacciMarginal α γ α_i z ≠ 0 := (mulinacciMarginal_pos α γ h0 h1 z).ne'
  field_simp [hS_ne]

private lemma convexOn_rpow_neg_inv {α : ℝ} (hα : 0 < α) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ u ^ (-1 / α)) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg
    (f' := fun u : ℝ ↦ (-1 / α) * u ^ (-1 / α - 1))
    (f'' := fun u : ℝ ↦ (-1 / α) * ((-1 / α - 1) * u ^ (-1 / α - 1 - 1)))
    (convex_Ioi (0 : ℝ)) ?_ ?_ ?_ ?_
  · exact fun u hu ↦ ContinuousAt.continuousWithinAt
      (Real.continuousAt_rpow_const _ _ (Or.inl (Set.mem_Ioi.mp hu).ne'))
  · intro u hu
    have hu_ne : u ≠ 0 := (Set.mem_Ioi.mp (interior_subset hu)).ne'
    simpa only [one_mul, id_eq] using
      ((hasDerivAt_id u).rpow_const (Or.inl hu_ne)).hasDerivWithinAt
  · intro u hu
    have hu_ne : u ≠ 0 := (Set.mem_Ioi.mp (interior_subset hu)).ne'
    simpa only [one_mul, id_eq] using
      (((hasDerivAt_id u).rpow_const (Or.inl hu_ne)).const_mul (-1 / α)).hasDerivWithinAt
  · intro u hu
    have hu_pos : 0 < u := Set.mem_Ioi.mp (interior_subset hu)
    have h1 : -1 / α ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hα.le
    have h2 : -1 / α - 1 ≤ 0 := by linarith
    have h3 : 0 ≤ u ^ (-1 / α - 1 - 1) := Real.rpow_nonneg hu_pos.le _
    calc
      0 ≤ (-1 / α) * (-1 / α - 1) * u ^ (-1 / α - 1 - 1) :=
        mul_nonneg (mul_nonneg_of_nonpos_of_nonpos h1 h2) h3
      _ = (-1 / α) * ((-1 / α - 1) * u ^ (-1 / α - 1 - 1)) := by ring

private lemma mulinacciBase_mono_left {γ α₁ α₂ x₁ x₂ y : ℝ} (hγ : 0 ≤ γ) (hα₂ : 0 ≤ α₂)
    (hα₁₂ : α₁ + α₂ ≤ 1) (hx : x₁ ≤ x₂) :
    mulinacciBase γ α₁ α₂ x₁ y ≤ mulinacciBase γ α₁ α₂ x₂ y := by
  rw [mulinacciBase_def, mulinacciBase_def]
  have h1 := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hγ)) hα₂
  have h2 := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (max_le_max_right y hx) hγ))
    (show 0 ≤ 1 - α₁ - α₂ by linarith)
  linarith

private lemma mulinacciBase_mono_right {γ α₁ α₂ x y₁ y₂ : ℝ} (hγ : 0 ≤ γ) (hα₁ : 0 ≤ α₁)
    (hα₁₂ : α₁ + α₂ ≤ 1) (hy : y₁ ≤ y₂) :
    mulinacciBase γ α₁ α₂ x y₁ ≤ mulinacciBase γ α₁ α₂ x y₂ := by
  rw [mulinacciBase_def, mulinacciBase_def]
  have h1 := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy hγ)) hα₁
  have h2 := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (max_le_max_left x hy) hγ))
    (show 0 ≤ 1 - α₁ - α₂ by linarith)
  linarith

private lemma mulinacciBase_strictMono_left {γ α₁ α₂ y : ℝ} (hγ : 0 < γ) (hα₂ : 0 < α₂)
    (hα₁₂ : α₁ + α₂ ≤ 1) :
    StrictMono (fun x ↦ mulinacciBase γ α₁ α₂ x y) := by
  intro x₁ x₂ hx
  dsimp only
  rw [mulinacciBase_def, mulinacciBase_def]
  have h1 := mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hx hγ)) hα₂
  have h2 := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (max_le_max_right y hx.le) hγ.le))
    (show 0 ≤ 1 - α₁ - α₂ by linarith)
  linarith

private lemma mulinacciBase_strictMono_right {γ α₁ α₂ x : ℝ} (hγ : 0 < γ) (hα₁ : 0 < α₁)
    (hα₁₂ : α₁ + α₂ ≤ 1) :
    StrictMono (fun y ↦ mulinacciBase γ α₁ α₂ x y) := by
  intro y₁ y₂ hy
  dsimp only
  rw [mulinacciBase_def, mulinacciBase_def]
  have h1 := mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hy hγ)) hα₁
  have h2 := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (max_le_max_left x hy.le) hγ.le))
    (show 0 ≤ 1 - α₁ - α₂ by linarith)
  linarith

private lemma mulinacciBase_submodular {γ α₁ α₂ x₁ x₂ y₁ y₂ : ℝ} (hγ : 0 ≤ γ)
    (hα₁₂ : α₁ + α₂ ≤ 1) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    mulinacciBase γ α₁ α₂ x₂ y₂ + mulinacciBase γ α₁ α₂ x₁ y₁ ≤
      mulinacciBase γ α₁ α₂ x₂ y₁ + mulinacciBase γ α₁ α₂ x₁ y₂ := by
  have hmax : Real.exp (γ * max x₂ y₂) + Real.exp (γ * max x₁ y₁) ≤
      Real.exp (γ * max x₂ y₁) + Real.exp (γ * max x₁ y₂) := by
    by_cases hyx : y₂ ≤ x₂
    · rw [max_eq_left hyx, max_eq_left (hy.trans hyx)]
      have h1 : Real.exp (γ * max x₁ y₁) ≤ Real.exp (γ * max x₁ y₂) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (max_le_max_left x₁ hy) hγ)
      linarith
    · have hxy : x₂ ≤ y₂ := (not_le.mp hyx).le
      rw [max_eq_right hxy, max_eq_right (hx.trans hxy)]
      have h1 : Real.exp (γ * max x₁ y₁) ≤ Real.exp (γ * max x₂ y₁) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (max_le_max_right y₁ hx) hγ)
      linarith
  have hscaled := mul_le_mul_of_nonneg_left hmax (show 0 ≤ 1 - α₁ - α₂ by linarith)
  rw [mulinacciBase_def, mulinacciBase_def, mulinacciBase_def, mulinacciBase_def]
  linarith

private lemma convexOn_sum_supermod {S : Set ℝ} {h : ℝ → ℝ} (hconv : ConvexOn ℝ S h)
    {a b c : ℝ} (ha : a ∈ S) (hw : b + c - a ∈ S) (hab : a ≤ b) (hac : a ≤ c) :
    h b + h c ≤ h a + h (b + c - a) := by
  set w := b + c - a
  rcases eq_or_lt_of_le (show a ≤ w by dsimp only [w]; linarith) with h_eq | h_lt
  · have hb_eq : b = a := by dsimp only [w] at h_eq; linarith
    have hc_eq : c = a := by dsimp only [w] at h_eq; linarith
    rw [hb_eq, hc_eq, ← h_eq]
  · have hden_pos : 0 < w - a := sub_pos.mpr h_lt
    let t : ℝ := (b - a) / (w - a)
    have ht_nn : 0 ≤ t := div_nonneg (sub_nonneg.mpr hab) hden_pos.le
    have ht_le : t ≤ 1 := (div_le_one hden_pos).mpr (by dsimp only [w]; linarith)
    have hcomb1 : (1 - t) * a + t * w = b := by
      dsimp only [t]; field_simp [hden_pos.ne']; ring
    have hcomb2 : t * a + (1 - t) * w = c := by
      dsimp only [t]; field_simp [hden_pos.ne']; dsimp only [w]; ring
    have h1 := hconv.2 ha hw (sub_nonneg.mpr ht_le) ht_nn (sub_add_cancel 1 t)
    have h2 := hconv.2 ha hw ht_nn (sub_nonneg.mpr ht_le) (add_sub_cancel t 1)
    simp only [smul_eq_mul] at h1 h2
    rw [hcomb1] at h1
    rw [hcomb2] at h2
    linarith

/-- **Mulinacci (2018), Theorem 5.1** (`\label{MU_LMP}`, lines 327–336):
for `α, γ > 0` and `α₁, α₂ > 0` with `α₁ + α₂ ≤ 1`, `mulinacciWeakLmp α γ α₁ α₂`
is a strict bivariate survival function (`IsStrictBivariateSurvival`). -/
theorem isStrictBivariateSurvival_mulinacciWeakLmp {α γ α₁ α₂ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) :
    IsStrictBivariateSurvival (mulinacciWeakLmp α γ α₁ α₂) where
  continuousOn := by
    have hcont_base : Continuous (fun p : ℝ × ℝ ↦ mulinacciBase γ α₁ α₂ p.1 p.2) := by
      simp_rw [mulinacciBase_def]
      refine ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_fst))).add
        (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_snd)))).add ?_
      exact continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_fst.max continuous_snd)))
    exact (hcont_base.rpow_const fun p ↦
      Or.inl (mulinacciBase_pos γ hα₁ hα₂ hα₁₂ p.1 p.2).ne').continuousOn
  zero_zero := mulinacciWeakLmp_zero_zero α γ α₁ α₂
  pos _ _ _ _ := mulinacciWeakLmp_pos α γ hα₁ hα₂ hα₁₂ _ _
  strictAnti_left y _ x₁ _ x₂ _ hlt := by
    dsimp only
    rw [mulinacciWeakLmp_def, mulinacciWeakLmp_def]
    exact Real.rpow_lt_rpow_of_neg (mulinacciBase_pos γ hα₁ hα₂ hα₁₂ x₁ y)
      (mulinacciBase_strictMono_left hγ hα₂ hα₁₂ hlt)
      (div_neg_of_neg_of_pos (by norm_num) hα)
  strictAnti_right x _ y₁ _ y₂ _ hlt := by
    dsimp only
    rw [mulinacciWeakLmp_def, mulinacciWeakLmp_def]
    exact Real.rpow_lt_rpow_of_neg (mulinacciBase_pos γ hα₁ hα₂ hα₁₂ x y₁)
      (mulinacciBase_strictMono_right hγ hα₁ hα₁₂ hlt)
      (div_neg_of_neg_of_pos (by norm_num) hα)
  tendsto_left y _ := by
    have hlim_exp : Tendsto (fun x ↦ α₂ * Real.exp (γ * x)) atTop atTop :=
      Tendsto.const_mul_atTop hα₂
        (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hγ tendsto_id))
    have hlim_base : Tendsto (fun x ↦ mulinacciBase γ α₁ α₂ x y) atTop atTop := by
      refine tendsto_atTop_mono (fun x ↦ ?_) hlim_exp
      rw [mulinacciBase_def]
      have h1 : 0 ≤ α₁ * Real.exp (γ * y) := mul_nonneg hα₁.le (Real.exp_pos _).le
      have h2 : 0 ≤ (1 - α₁ - α₂) * Real.exp (γ * max x y) :=
        mul_nonneg (by linarith) (Real.exp_pos _).le
      linarith
    have hpow := (tendsto_rpow_neg_atTop (one_div_pos.mpr hα)).comp hlim_base
    simpa only [Function.comp_def, neg_div, mulinacciWeakLmp_def, mulinacciBase_def] using hpow
  tendsto_right x _ := by
    have hlim_exp : Tendsto (fun y ↦ α₁ * Real.exp (γ * y)) atTop atTop :=
      Tendsto.const_mul_atTop hα₁
        (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hγ tendsto_id))
    have hlim_base : Tendsto (fun y ↦ mulinacciBase γ α₁ α₂ x y) atTop atTop := by
      refine tendsto_atTop_mono (fun y ↦ ?_) hlim_exp
      rw [mulinacciBase_def]
      have h1 : 0 ≤ α₂ * Real.exp (γ * x) := mul_nonneg hα₂.le (Real.exp_pos _).le
      have h2 : 0 ≤ (1 - α₁ - α₂) * Real.exp (γ * max x y) :=
        mul_nonneg (by linarith) (Real.exp_pos _).le
      linarith
    have hpow := (tendsto_rpow_neg_atTop (one_div_pos.mpr hα)).comp hlim_base
    simpa only [Function.comp_def, neg_div, mulinacciWeakLmp_def, mulinacciBase_def] using hpow
  rectVol_nonneg x₁ x₂ y₁ y₂ _ hx _ hy := by
    let B := mulinacciBase γ α₁ α₂
    set u₁₁ := B x₁ y₁
    set u₂₁ := B x₂ y₁
    set u₁₂ := B x₁ y₂
    set u₂₂ := B x₂ y₂
    set w := u₂₁ + u₁₂ - u₁₁
    have hu₁₁_pos : 0 < u₁₁ := mulinacciBase_pos γ hα₁ hα₂ hα₁₂ x₁ y₁
    have hu₂₂_pos : 0 < u₂₂ := mulinacciBase_pos γ hα₁ hα₂ hα₁₂ x₂ y₂
    have hu₁₁_le_u₂₁ : u₁₁ ≤ u₂₁ := mulinacciBase_mono_left hγ.le hα₂.le hα₁₂ hx
    have hu₁₁_le_u₁₂ : u₁₁ ≤ u₁₂ := mulinacciBase_mono_right hγ.le hα₁.le hα₁₂ hy
    have hu₂₂_le_w : u₂₂ ≤ w := by
      have hsub := mulinacciBase_submodular hγ.le hα₁₂ hx hy
      dsimp only [w, u₁₁, u₂₁, u₁₂, u₂₂, B]
      linarith
    have hw_pos : 0 < w := lt_of_lt_of_le hu₂₂_pos hu₂₂_le_w
    have hg_anti : w ^ (-1 / α) ≤ u₂₂ ^ (-1 / α) := by
      rcases eq_or_lt_of_le hu₂₂_le_w with h_eq | h_lt
      · rw [h_eq]
      · exact (Real.rpow_lt_rpow_of_neg hu₂₂_pos h_lt
          (div_neg_of_neg_of_pos (by norm_num) hα)).le
    have hsum_conv := convexOn_sum_supermod (convexOn_rpow_neg_inv hα)
      (Set.mem_Ioi.mpr hu₁₁_pos) (Set.mem_Ioi.mpr hw_pos) hu₁₁_le_u₂₁ hu₁₁_le_u₁₂
    rw [mulinacciWeakLmp_def, mulinacciWeakLmp_def, mulinacciWeakLmp_def, mulinacciWeakLmp_def]
    change 0 ≤ u₂₂ ^ (-1 / α) - u₂₁ ^ (-1 / α) - u₁₂ ^ (-1 / α) + u₁₁ ^ (-1 / α)
    linarith

/-- Non-degenerate joint-hypothesis witness for `SatisfiesGenWeakMO` instantiated with
`mulinacciWeakLmp 1 1 (1 / 3) (1 / 3)`. -/
theorem mulinacciWeakLmp_witness_satisfiesGenWeakMO :
    ∃ (F : ℝ → ℝ → ℝ) (d : ℝ → unitInterval ≃o unitInterval),
      IsStrictBivariateSurvival F ∧ SatisfiesGenWeakMO F d := by
  let F : ℝ → ℝ → ℝ := mulinacciWeakLmp 1 1 (1 / 3) (1 / 3)
  have hF : IsStrictBivariateSurvival F :=
    isStrictBivariateSurvival_mulinacciWeakLmp zero_lt_one zero_lt_one
      (by norm_num) (by norm_num) (by norm_num)
  have hweak : SatisfiesWeakLmp F :=
    satisfiesWeakLmp_mulinacciWeakLmp (by norm_num) (by norm_num) (by norm_num)
  have hps : SatisfiesWeakPseudo F (OrderIso.refl unitInterval) := by
    rw [satisfiesWeakPseudo_iff]
    intro x y t hx hy ht
    rw [satisfiesWeakLmp_iff] at hweak
    have h1 := hweak hx hy ht
    ext
    rw [coe_projUnit_of_mem (hF.pos (add_nonneg hx ht) (add_nonneg hy ht)).le
        (hF.le_one_of_nonneg (add_nonneg hx ht) (add_nonneg hy ht)),
      unitPseudoProd_refl,
      Set.Icc.coe_mul, coe_projUnit_of_mem (hF.pos hx hy).le (hF.le_one_of_nonneg hx hy),
      coe_projUnit_of_mem (hF.pos ht ht).le (hF.le_one_of_nonneg ht ht), h1]
  obtain ⟨d, hd⟩ := (satisfiesGenWeakMO_iff hF).mpr ⟨OrderIso.refl unitInterval, hps⟩
  exact ⟨F, d, hF, hd⟩

/-! ### 2. Convex Increasing Distortion Preservation for Bivariate Survival Functions -/

/-- Composition `(x, y) ↦ h (F x y)` with a continuous, strictly increasing, convex bijection
`h : [0, 1] → [0, 1]` preserves `IsStrictBivariateSurvival`. -/
theorem isStrictBivariateSurvival_comp_convex {F : ℝ → ℝ → ℝ} (hF : IsStrictBivariateSurvival F)
    {h : ℝ → ℝ} (hcont : ContinuousOn h (Set.Icc 0 1)) (h0 : h 0 = 0) (h1 : h 1 = 1)
    (hmono : StrictMonoOn h (Set.Icc 0 1)) (hconv : ConvexOn ℝ (Set.Icc 0 1) h) :
    IsStrictBivariateSurvival (fun x y ↦ h (F x y)) where
  continuousOn := hcont.comp hF.continuousOn fun p hp ↦
    ⟨(hF.pos hp.1 hp.2).le, hF.le_one_of_nonneg hp.1 hp.2⟩
  zero_zero := by simp [hF.zero_zero, h1]
  pos x y hx hy := by
    rw [← h0]
    exact hmono ⟨le_rfl, zero_le_one⟩ ⟨(hF.pos hx hy).le, hF.le_one_of_nonneg hx hy⟩
      (hF.pos hx hy)
  strictAnti_left y hy x₁ hx₁ x₂ hx₂ hlt := by
    have hmem₁ : F x₁ y ∈ Set.Icc (0 : ℝ) 1 := ⟨(hF.pos hx₁ hy).le, hF.le_one_of_nonneg hx₁ hy⟩
    have hmem₂ : F x₂ y ∈ Set.Icc (0 : ℝ) 1 := ⟨(hF.pos hx₂ hy).le, hF.le_one_of_nonneg hx₂ hy⟩
    exact hmono hmem₂ hmem₁ (hF.strictAnti_left hy hx₁ hx₂ hlt)
  strictAnti_right x hx y₁ hy₁ y₂ hy₂ hlt := by
    have hmem₁ : F x y₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨(hF.pos hx hy₁).le, hF.le_one_of_nonneg hx hy₁⟩
    have hmem₂ : F x y₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨(hF.pos hx hy₂).le, hF.le_one_of_nonneg hx hy₂⟩
    exact hmono hmem₂ hmem₁ (hF.strictAnti_right hx hy₁ hy₂ hlt)
  tendsto_left y hy := by
    have ht0 : Tendsto (fun x ↦ F x y) atTop (𝓝[Set.Icc (0 : ℝ) 1] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hF.tendsto_left hy)
        ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦
          ⟨(hF.pos hx hy).le, hF.le_one_of_nonneg hx hy⟩)
    have hc : ContinuousWithinAt h (Set.Icc 0 1) 0 := hcont 0 ⟨le_rfl, zero_le_one⟩
    simpa only [h0, Function.comp_def] using hc.tendsto.comp ht0
  tendsto_right x hx := by
    have ht0 : Tendsto (fun y ↦ F x y) atTop (𝓝[Set.Icc (0 : ℝ) 1] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hF.tendsto_right hx)
        ((eventually_ge_atTop (0 : ℝ)).mono fun y hy ↦
          ⟨(hF.pos hx hy).le, hF.le_one_of_nonneg hx hy⟩)
    have hc : ContinuousWithinAt h (Set.Icc 0 1) 0 := hcont 0 ⟨le_rfl, zero_le_one⟩
    simpa only [h0, Function.comp_def] using hc.tendsto.comp ht0
  rectVol_nonneg x₁ x₂ y₁ y₂ hx₁ hx hy₁ hy := by
    set a := F x₂ y₂
    set b := F x₂ y₁
    set c := F x₁ y₂
    set d := F x₁ y₁
    have hx₂ : 0 ≤ x₂ := hx₁.trans hx
    have hy₂ : 0 ≤ y₂ := hy₁.trans hy
    have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨(hF.pos hx₂ hy₂).le, hF.le_one_of_nonneg hx₂ hy₂⟩
    have hd_mem : d ∈ Set.Icc (0 : ℝ) 1 := ⟨(hF.pos hx₁ hy₁).le, hF.le_one_of_nonneg hx₁ hy₁⟩
    have hab : a ≤ b :=
      (hF.strictAnti_right hx₂).antitoneOn (Set.mem_Ici.mpr hy₁) (Set.mem_Ici.mpr hy₂) hy
    have hac : a ≤ c :=
      (hF.strictAnti_left hy₂).antitoneOn (Set.mem_Ici.mpr hx₁) (Set.mem_Ici.mpr hx₂) hx
    have hvol := hF.rectVol_nonneg hx₁ hx hy₁ hy
    have hwd : b + c - a ≤ d := by dsimp only [a, b, c, d]; linarith
    have hw_mem : b + c - a ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨ha_mem.1.trans (by linarith), hwd.trans hd_mem.2⟩
    have hsum := convexOn_sum_supermod hconv ha_mem hw_mem hab hac
    have hhw : h (b + c - a) ≤ h d := hmono.monotoneOn hw_mem hd_mem hwd
    linarith

/-! ### 3. Five-Parameter Generalized Mulinacci Family (`\label{MU_LMP_G}`, lines 556–568) -/

/-- The 5-parameter generalized Mulinacci weak-LMP bivariate survival family
`\bar G_{\alpha,\gamma_1,\gamma_2,\alpha_1,\alpha_2}(x,y)` (`\label{MU_LMP_G}`, line 558). -/
def mulinacciGenWeakLmp (α γ₁ γ₂ α₁ α₂ lam x y : ℝ) : ℝ :=
  if y ≤ x then
    Real.exp (-lam * y) * (α₁ + (1 - α₁) * Real.exp (γ₁ * (x - y))) ^ (-1 / α)
  else
    Real.exp (-lam * x) * (α₂ + (1 - α₂) * Real.exp (γ₂ * (y - x))) ^ (-1 / α)

/-- Definitional unfolding of `mulinacciGenWeakLmp`. -/
theorem mulinacciGenWeakLmp_def (α γ₁ γ₂ α₁ α₂ lam x y : ℝ) :
    mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam x y =
      if y ≤ x then
        Real.exp (-lam * y) * (α₁ + (1 - α₁) * Real.exp (γ₁ * (x - y))) ^ (-1 / α)
      else
        Real.exp (-lam * x) * (α₂ + (1 - α₂) * Real.exp (γ₂ * (y - x))) ^ (-1 / α) := (rfl)

/-- Diagonal singularity mass `\mathbb{P}(X = Y) = ((1 - α₁) γ₁ + (1 - α₂) γ₂) / (α λ) - 1`
of `mulinacciGenWeakLmp` (line 567). -/
def mulinacciGenSingularityMass (α γ₁ γ₂ α₁ α₂ lam : ℝ) : ℝ :=
  ((1 - α₁) * γ₁ + (1 - α₂) * γ₂) / (α * lam) - 1

/-- Definitional unfolding of `mulinacciGenSingularityMass`. -/
theorem mulinacciGenSingularityMass_def (α γ₁ γ₂ α₁ α₂ lam : ℝ) :
    mulinacciGenSingularityMass α γ₁ γ₂ α₁ α₂ lam =
      ((1 - α₁) * γ₁ + (1 - α₂) * γ₂) / (α * lam) - 1 := (rfl)

/-- Strict positivity of `mulinacciGenWeakLmp` for `α₁, α₂ ∈ (0, 1)`. -/
theorem mulinacciGenWeakLmp_pos (α γ₁ γ₂ : ℝ) {α₁ α₂ : ℝ} (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1)
    (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (lam x y : ℝ) :
    0 < mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam x y := by
  rw [mulinacciGenWeakLmp_def]
  split_ifs
  · exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (linearExp_pos hα₁0 hα₁1 _) _)
  · exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (linearExp_pos hα₂0 hα₂1 _) _)

/-- Normalization `mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam 0 0 = 1`. -/
theorem mulinacciGenWeakLmp_zero_zero (α γ₁ γ₂ α₁ α₂ lam : ℝ) :
    mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam 0 0 = 1 := by
  simp [mulinacciGenWeakLmp_def]

/-- Upper bound `mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam x y ≤ 1` for `x, y ≥ 0` under the
admissibility conditions (line 565). -/
theorem mulinacciGenWeakLmp_le_one {α γ₁ γ₂ α₁ α₂ lam x y : ℝ}
    (hα : 0 < α) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1)
    (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hlam : (1 / α) * max γ₁ γ₂ ≤ lam)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam x y ≤ 1 := by
  have hlam_pos : 0 < lam :=
    lt_of_lt_of_le (mul_pos (one_div_pos.mpr hα) (lt_max_of_lt_left hγ₁)) hlam
  have hexp_neg : -1 / α ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hα.le
  rw [mulinacciGenWeakLmp_def]
  split_ifs with hyx
  · have h1 : Real.exp (-lam * y) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hbase : 1 ≤ α₁ + (1 - α₁) * Real.exp (γ₁ * (x - y)) := by
      have h2 := mul_le_mul_of_nonneg_left
        (Real.one_le_exp (mul_nonneg hγ₁.le (sub_nonneg.mpr hyx))) (show 0 ≤ 1 - α₁ by linarith)
      linarith
    have hpow : (α₁ + (1 - α₁) * Real.exp (γ₁ * (x - y))) ^ (-1 / α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hbase hexp_neg
    calc
      Real.exp (-lam * y) * (α₁ + (1 - α₁) * Real.exp (γ₁ * (x - y))) ^ (-1 / α) ≤
          1 * (α₁ + (1 - α₁) * Real.exp (γ₁ * (x - y))) ^ (-1 / α) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (linearExp_pos hα₁0 hα₁1 _).le _)
      _ = (α₁ + (1 - α₁) * Real.exp (γ₁ * (x - y))) ^ (-1 / α) := one_mul _
      _ ≤ 1 := hpow
  · have hxy : x ≤ y := (not_le.mp hyx).le
    have h1 : Real.exp (-lam * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hbase : 1 ≤ α₂ + (1 - α₂) * Real.exp (γ₂ * (y - x)) := by
      have h2 := mul_le_mul_of_nonneg_left
        (Real.one_le_exp (mul_nonneg hγ₂.le (sub_nonneg.mpr hxy))) (show 0 ≤ 1 - α₂ by linarith)
      linarith
    have hpow : (α₂ + (1 - α₂) * Real.exp (γ₂ * (y - x))) ^ (-1 / α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hbase hexp_neg
    calc
      Real.exp (-lam * x) * (α₂ + (1 - α₂) * Real.exp (γ₂ * (y - x))) ^ (-1 / α) ≤
          1 * (α₂ + (1 - α₂) * Real.exp (γ₂ * (y - x))) ^ (-1 / α) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (linearExp_pos hα₂0 hα₂1 _).le _)
      _ = (α₂ + (1 - α₂) * Real.exp (γ₂ * (y - x))) ^ (-1 / α) := one_mul _
      _ ≤ 1 := hpow

/-- Strict antitonicity of `x ↦ mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam x y` under the
admissibility lower bound `(1 / α) * max γ₁ γ₂ ≤ lam` (line 565). -/
theorem mulinacciGenWeakLmp_strictAnti_left {α γ₁ γ₂ α₁ α₂ lam : ℝ}
    (hα : 0 < α) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1)
    (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hlam : (1 / α) * max γ₁ γ₂ ≤ lam) (y : ℝ) :
    StrictAnti (fun x ↦ mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam x y) := by
  refine StrictAntiOn.Iic_union_Ici (a := y) ?_ ?_
  · have hγ₂_le : γ₂ / α ≤ lam := by
      have h1 : (1 / α) * γ₂ ≤ (1 / α) * max γ₁ γ₂ :=
        mul_le_mul_of_nonneg_left (le_max_right γ₁ γ₂) (one_div_nonneg.mpr hα.le)
      linarith [show γ₂ / α = (1 / α) * γ₂ by ring]
    have hle_eq : ∀ {x : ℝ}, x ≤ y →
        mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam x y =
          Real.exp ((-lam + γ₂ / α) * x - (γ₂ / α) * y) *
            (α₂ * Real.exp (γ₂ * (x - y)) + (1 - α₂)) ^ (-1 / α) := by
      intro x hxy
      have hbranch : mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam x y =
          Real.exp (-lam * x) * (α₂ + (1 - α₂) * Real.exp (γ₂ * (y - x))) ^ (-1 / α) := by
        rcases eq_or_lt_of_le hxy with rfl | hlt
        · simp [mulinacciGenWeakLmp_def]
        · simp [mulinacciGenWeakLmp_def, not_le.mpr hlt]
      have hfac : α₂ + (1 - α₂) * Real.exp (γ₂ * (y - x)) =
          Real.exp (γ₂ * (y - x)) * (α₂ * Real.exp (γ₂ * (x - y)) + (1 - α₂)) := by
        calc
          α₂ + (1 - α₂) * Real.exp (γ₂ * (y - x)) =
              α₂ * (Real.exp (γ₂ * (y - x)) * Real.exp (γ₂ * (x - y))) +
                (1 - α₂) * Real.exp (γ₂ * (y - x)) := by
            rw [← Real.exp_add]
            have h0 : γ₂ * (y - x) + γ₂ * (x - y) = 0 := by ring
            rw [h0, Real.exp_zero, mul_one]
          _ = Real.exp (γ₂ * (y - x)) * (α₂ * Real.exp (γ₂ * (x - y)) + (1 - α₂)) := by ring
      have hinner_pos : 0 < α₂ * Real.exp (γ₂ * (x - y)) + (1 - α₂) := by
        have ha : 0 < α₂ * Real.exp (γ₂ * (x - y)) := mul_pos hα₂0 (Real.exp_pos _)
        linarith
      rw [hbranch, hfac, Real.mul_rpow (Real.exp_pos _).le hinner_pos.le, ← mul_assoc,
        ← Real.exp_mul, ← Real.exp_add]
      congr 2
      field_simp [hα.ne']
      ring
    intro x₁ hx₁ x₂ hx₂ hlt
    dsimp only
    rw [hle_eq (Set.mem_Iic.mp hx₁), hle_eq (Set.mem_Iic.mp hx₂)]
    have hinner1_pos : 0 < α₂ * Real.exp (γ₂ * (x₁ - y)) + (1 - α₂) := by
      have ha : 0 < α₂ * Real.exp (γ₂ * (x₁ - y)) := mul_pos hα₂0 (Real.exp_pos _)
      linarith
    have hinner_lt :
        α₂ * Real.exp (γ₂ * (x₁ - y)) + (1 - α₂) <
          α₂ * Real.exp (γ₂ * (x₂ - y)) + (1 - α₂) := by
      have h1 := mul_lt_mul_of_pos_left
        (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right hlt y) hγ₂)) hα₂0
      linarith
    have hpow_lt :
        (α₂ * Real.exp (γ₂ * (x₂ - y)) + (1 - α₂)) ^ (-1 / α) <
          (α₂ * Real.exp (γ₂ * (x₁ - y)) + (1 - α₂)) ^ (-1 / α) :=
      Real.rpow_lt_rpow_of_neg hinner1_pos hinner_lt (div_neg_of_neg_of_pos (by norm_num) hα)
    have hexp_le :
        Real.exp ((-lam + γ₂ / α) * x₂ - (γ₂ / α) * y) ≤
          Real.exp ((-lam + γ₂ / α) * x₁ - (γ₂ / α) * y) := by
      apply Real.exp_le_exp.mpr
      have hcoeff : -lam + γ₂ / α ≤ 0 := by linarith
      nlinarith
    have hpos1 : 0 < Real.exp ((-lam + γ₂ / α) * x₂ - (γ₂ / α) * y) := Real.exp_pos _
    have hpos2 : 0 < (α₂ * Real.exp (γ₂ * (x₂ - y)) + (1 - α₂)) ^ (-1 / α) :=
      Real.rpow_pos_of_pos (by linarith [hinner1_pos, hinner_lt]) _
    calc
      Real.exp ((-lam + γ₂ / α) * x₂ - (γ₂ / α) * y) *
          (α₂ * Real.exp (γ₂ * (x₂ - y)) + (1 - α₂)) ^ (-1 / α) <
        Real.exp ((-lam + γ₂ / α) * x₂ - (γ₂ / α) * y) *
          (α₂ * Real.exp (γ₂ * (x₁ - y)) + (1 - α₂)) ^ (-1 / α) :=
        mul_lt_mul_of_pos_left hpow_lt hpos1
      _ ≤ Real.exp ((-lam + γ₂ / α) * x₁ - (γ₂ / α) * y) *
          (α₂ * Real.exp (γ₂ * (x₁ - y)) + (1 - α₂)) ^ (-1 / α) :=
        mul_le_mul_of_nonneg_right hexp_le (by linarith [hpos2, hpow_lt])
  · intro x₁ hx₁ x₂ hx₂ hlt
    simp only [mulinacciGenWeakLmp_def, Set.mem_Ici.mp hx₁, Set.mem_Ici.mp hx₂, ↓reduceIte]
    refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
    refine Real.rpow_lt_rpow_of_neg (linearExp_pos hα₁0 hα₁1 _) ?_
      (div_neg_of_neg_of_pos (by norm_num) hα)
    have h1 := mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right hlt y) hγ₁))
      (show 0 < 1 - α₁ by linarith)
    linarith

/-- Strict antitonicity of `y ↦ mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam x y` under the
admissibility lower bound `(1 / α) * max γ₁ γ₂ ≤ lam` (line 565). -/
theorem mulinacciGenWeakLmp_strictAnti_right {α γ₁ γ₂ α₁ α₂ lam : ℝ}
    (hα : 0 < α) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1)
    (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hlam : (1 / α) * max γ₁ γ₂ ≤ lam) (x : ℝ) :
    StrictAnti (fun y ↦ mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam x y) := by
  refine StrictAntiOn.Iic_union_Ici (a := x) ?_ ?_
  · have hγ₁_le : γ₁ / α ≤ lam := by
      have h1 : (1 / α) * γ₁ ≤ (1 / α) * max γ₁ γ₂ :=
        mul_le_mul_of_nonneg_left (le_max_left γ₁ γ₂) (one_div_nonneg.mpr hα.le)
      linarith [show γ₁ / α = (1 / α) * γ₁ by ring]
    have hle_eq : ∀ {y : ℝ}, y ≤ x →
        mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam x y =
          Real.exp ((-lam + γ₁ / α) * y - (γ₁ / α) * x) *
            (α₁ * Real.exp (γ₁ * (y - x)) + (1 - α₁)) ^ (-1 / α) := by
      intro y hyx
      have hbranch : mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam x y =
          Real.exp (-lam * y) * (α₁ + (1 - α₁) * Real.exp (γ₁ * (x - y))) ^ (-1 / α) := by
        simp [mulinacciGenWeakLmp_def, hyx]
      have hfac : α₁ + (1 - α₁) * Real.exp (γ₁ * (x - y)) =
          Real.exp (γ₁ * (x - y)) * (α₁ * Real.exp (γ₁ * (y - x)) + (1 - α₁)) := by
        calc
          α₁ + (1 - α₁) * Real.exp (γ₁ * (x - y)) =
              α₁ * (Real.exp (γ₁ * (x - y)) * Real.exp (γ₁ * (y - x))) +
                (1 - α₁) * Real.exp (γ₁ * (x - y)) := by
            rw [← Real.exp_add]
            have h0 : γ₁ * (x - y) + γ₁ * (y - x) = 0 := by ring
            rw [h0, Real.exp_zero, mul_one]
          _ = Real.exp (γ₁ * (x - y)) * (α₁ * Real.exp (γ₁ * (y - x)) + (1 - α₁)) := by ring
      have hinner_pos : 0 < α₁ * Real.exp (γ₁ * (y - x)) + (1 - α₁) := by
        have ha : 0 < α₁ * Real.exp (γ₁ * (y - x)) := mul_pos hα₁0 (Real.exp_pos _)
        linarith
      rw [hbranch, hfac, Real.mul_rpow (Real.exp_pos _).le hinner_pos.le, ← mul_assoc,
        ← Real.exp_mul, ← Real.exp_add]
      congr 2
      field_simp [hα.ne']
      ring
    intro y₁ hy₁ y₂ hy₂ hlt
    dsimp only
    rw [hle_eq (Set.mem_Iic.mp hy₁), hle_eq (Set.mem_Iic.mp hy₂)]
    have hinner1_pos : 0 < α₁ * Real.exp (γ₁ * (y₁ - x)) + (1 - α₁) := by
      have ha : 0 < α₁ * Real.exp (γ₁ * (y₁ - x)) := mul_pos hα₁0 (Real.exp_pos _)
      linarith
    have hinner_lt :
        α₁ * Real.exp (γ₁ * (y₁ - x)) + (1 - α₁) <
          α₁ * Real.exp (γ₁ * (y₂ - x)) + (1 - α₁) := by
      have h1 := mul_lt_mul_of_pos_left
        (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right hlt x) hγ₁)) hα₁0
      linarith
    have hpow_lt :
        (α₁ * Real.exp (γ₁ * (y₂ - x)) + (1 - α₁)) ^ (-1 / α) <
          (α₁ * Real.exp (γ₁ * (y₁ - x)) + (1 - α₁)) ^ (-1 / α) :=
      Real.rpow_lt_rpow_of_neg hinner1_pos hinner_lt (div_neg_of_neg_of_pos (by norm_num) hα)
    have hexp_le :
        Real.exp ((-lam + γ₁ / α) * y₂ - (γ₁ / α) * x) ≤
          Real.exp ((-lam + γ₁ / α) * y₁ - (γ₁ / α) * x) := by
      apply Real.exp_le_exp.mpr
      have hcoeff : -lam + γ₁ / α ≤ 0 := by linarith
      nlinarith
    have hpos1 : 0 < Real.exp ((-lam + γ₁ / α) * y₂ - (γ₁ / α) * x) := Real.exp_pos _
    have hpos2 : 0 < (α₁ * Real.exp (γ₁ * (y₂ - x)) + (1 - α₁)) ^ (-1 / α) :=
      Real.rpow_pos_of_pos (by linarith [hinner1_pos, hinner_lt]) _
    calc
      Real.exp ((-lam + γ₁ / α) * y₂ - (γ₁ / α) * x) *
          (α₁ * Real.exp (γ₁ * (y₂ - x)) + (1 - α₁)) ^ (-1 / α) <
        Real.exp ((-lam + γ₁ / α) * y₂ - (γ₁ / α) * x) *
          (α₁ * Real.exp (γ₁ * (y₁ - x)) + (1 - α₁)) ^ (-1 / α) :=
        mul_lt_mul_of_pos_left hpow_lt hpos1
      _ ≤ Real.exp ((-lam + γ₁ / α) * y₁ - (γ₁ / α) * x) *
          (α₁ * Real.exp (γ₁ * (y₁ - x)) + (1 - α₁)) ^ (-1 / α) :=
        mul_le_mul_of_nonneg_right hexp_le (by linarith [hpos2, hpow_lt])
  · intro y₁ hy₁ y₂ hy₂ hlt
    have hbranch : ∀ {y : ℝ}, x ≤ y →
        mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam x y =
          Real.exp (-lam * x) * (α₂ + (1 - α₂) * Real.exp (γ₂ * (y - x))) ^ (-1 / α) := by
      intro y hxy
      rcases eq_or_lt_of_le hxy with rfl | hgt
      · simp [mulinacciGenWeakLmp_def]
      · simp [mulinacciGenWeakLmp_def, not_le.mpr hgt]
    dsimp only
    rw [hbranch (Set.mem_Ici.mp hy₁), hbranch (Set.mem_Ici.mp hy₂)]
    refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
    refine Real.rpow_lt_rpow_of_neg (linearExp_pos hα₂0 hα₂1 _) ?_
      (div_neg_of_neg_of_pos (by norm_num) hα)
    have h1 := mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right hlt x) hγ₂))
      (show 0 < 1 - α₂ by linarith)
    linarith

/-- `mulinacciGenWeakLmp` satisfies `SatisfiesWeakLmp` (line 556). -/
theorem satisfiesWeakLmp_mulinacciGenWeakLmp (α γ₁ γ₂ α₁ α₂ lam : ℝ) :
    SatisfiesWeakLmp (mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam) := by
  rw [satisfiesWeakLmp_iff]
  intro x y t _ _ _
  have hdiag : mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam t t = Real.exp (-lam * t) := by
    simp [mulinacciGenWeakLmp_def]
  rw [hdiag]
  by_cases hyx : y ≤ x
  · have hyxt : y + t ≤ x + t := add_le_add_left hyx t
    simp only [mulinacciGenWeakLmp_def, hyx, hyxt, ↓reduceIte, add_sub_add_right_eq_sub]
    rw [show Real.exp (-lam * (y + t)) = Real.exp (-lam * y) * Real.exp (-lam * t) by
      rw [← Real.exp_add]; congr 1; ring]
    ring
  · have hyxt : ¬(y + t ≤ x + t) := fun h ↦ hyx (le_of_add_le_add_right h)
    simp only [mulinacciGenWeakLmp_def, hyx, hyxt, ↓reduceIte, add_sub_add_right_eq_sub]
    rw [show Real.exp (-lam * (x + t)) = Real.exp (-lam * x) * Real.exp (-lam * t) by
      rw [← Real.exp_add]; congr 1; ring]
    ring

/-- First univariate marginal of `mulinacciGenWeakLmp` for `z ≥ 0` (line 566). -/
theorem mulinacciGenWeakLmp_zero_right (α γ₁ γ₂ α₁ α₂ lam : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam z 0 = mulinacciMarginal α γ₁ α₁ z := by
  simp [mulinacciGenWeakLmp_def, hz, mulinacciMarginal_def]

/-- Second univariate marginal of `mulinacciGenWeakLmp` for `z ≥ 0` (line 566). -/
theorem mulinacciGenWeakLmp_zero_left (α γ₁ γ₂ α₁ α₂ lam : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam 0 z = mulinacciMarginal α γ₂ α₂ z := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · simp [mulinacciGenWeakLmp_def, mulinacciMarginal_def]
  · simp [mulinacciGenWeakLmp_def, not_le.mpr hz_pos, mulinacciMarginal_def]

/-- Recovery of the 4-parameter family `mulinacciWeakLmp` (`\label{MU_LMP}`) when
`γ₁ = γ₂ = γ` and `lam = γ / α` (line 567). -/
theorem mulinacciGenWeakLmp_eq_mulinacciWeakLmp {α γ α₁ α₂ : ℝ} (hα₁0 : 0 < α₁)
    (hα₁1 : α₁ < 1) (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (x y : ℝ) :
    mulinacciGenWeakLmp α γ γ α₁ α₂ (γ / α) x y = mulinacciWeakLmp α γ α₁ α₂ x y := by
  rw [mulinacciGenWeakLmp_def, mulinacciWeakLmp_eq_ite hα₁0 hα₁1 hα₂0 hα₂1]
  split_ifs <;> · congr 2; ring

/-- The singularity mass `mulinacciGenSingularityMass` agrees with the general Marshall–Olkin
singular-mass formula `(g₁(0) + g₂(0)) / λ - 1` where `g_i(0) = -S_i'(0)` (line 567). -/
theorem mulinacciGenSingularityMass_eq_density_formula {α γ₁ γ₂ α₁ α₂ lam : ℝ}
    (hα : α ≠ 0) (hlam : lam ≠ 0) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1)
    (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) :
    (-deriv (mulinacciMarginal α γ₁ α₁) 0 + -deriv (mulinacciMarginal α γ₂ α₂) 0) / lam - 1 =
      mulinacciGenSingularityMass α γ₁ γ₂ α₁ α₂ lam := by
  rw [(hasDerivAt_mulinacciMarginal hα hα₁0 hα₁1 0).deriv,
    (hasDerivAt_mulinacciMarginal hα hα₂0 hα₂1 0).deriv,
    mulinacciMarginal_zero, mulinacciMarginal_zero,
    mulinacciHazardRate_def, mulinacciHazardRate_def, mulinacciGenSingularityMass_def]
  simp only [mul_zero, Real.exp_zero, mul_one, add_sub_cancel, div_one, neg_neg]
  field_simp [hα, hlam]

/-- Under the admissibility bounds `(1 / α) max(γ₁, γ₂) ≤ λ ≤ (1 / α) (γ₁(1 - α₁) + γ₂(1 - α₂))`
(line 565), the singularity mass lies in `[0, 1)`. -/
theorem mulinacciGenSingularityMass_mem_Ico {α γ₁ γ₂ α₁ α₂ lam : ℝ}
    (hα : 0 < α) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlam_lo : (1 / α) * max γ₁ γ₂ ≤ lam)
    (hlam_hi : lam ≤ (1 / α) * (γ₁ * (1 - α₁) + γ₂ * (1 - α₂))) :
    0 ≤ mulinacciGenSingularityMass α γ₁ γ₂ α₁ α₂ lam ∧
      mulinacciGenSingularityMass α γ₁ γ₂ α₁ α₂ lam < 1 := by
  have hmax_pos : 0 < max γ₁ γ₂ := lt_max_of_lt_left hγ₁
  have hlam_pos : 0 < lam := lt_of_lt_of_le (mul_pos (one_div_pos.mpr hα) hmax_pos) hlam_lo
  have hαlam_pos : 0 < α * lam := mul_pos hα hlam_pos
  have hlo : α * lam ≤ (1 - α₁) * γ₁ + (1 - α₂) * γ₂ := by
    have h1 := mul_le_mul_of_nonneg_left hlam_hi hα.le
    have h2 : α * ((1 / α) * (γ₁ * (1 - α₁) + γ₂ * (1 - α₂))) =
        (1 - α₁) * γ₁ + (1 - α₂) * γ₂ := by field_simp [hα.ne']
    linarith
  have hhi : (1 - α₁) * γ₁ + (1 - α₂) * γ₂ < 2 * (α * lam) := by
    have h1 := mul_le_mul_of_nonneg_left hlam_lo hα.le
    have h2 : α * ((1 / α) * max γ₁ γ₂) = max γ₁ γ₂ := by field_simp [hα.ne']
    have h3 : (1 - α₁) * γ₁ + (1 - α₂) * γ₂ < γ₁ + γ₂ := by nlinarith
    have h4 : γ₁ + γ₂ ≤ 2 * max γ₁ γ₂ := by linarith [le_max_left γ₁ γ₂, le_max_right γ₁ γ₂]
    linarith
  rw [mulinacciGenSingularityMass_def]
  exact ⟨sub_nonneg.mpr ((one_le_div hαlam_pos).mpr hlo),
    by rw [sub_lt_iff_lt_add, div_lt_iff₀ hαlam_pos]; linarith⟩

/-! #### Full Admissibility Characterization (`main.tex` lines 564–565) -/

private lemma mulinacciGenWeakLmp_swap (α γ₁ γ₂ α₁ α₂ lam x y : ℝ) :
    mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam x y =
      mulinacciGenWeakLmp α γ₂ γ₁ α₂ α₁ lam y x := by
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · simp [mulinacciGenWeakLmp_def, hyx.le, not_le.mpr hyx]
  · simp [mulinacciGenWeakLmp_def]
  · simp [mulinacciGenWeakLmp_def, not_le.mpr hxy, hxy.le]

private lemma isStrictBivariateSurvival_swap {F : ℝ → ℝ → ℝ}
    (hF : IsStrictBivariateSurvival F) :
    IsStrictBivariateSurvival (fun x y ↦ F y x) where
  continuousOn := hF.continuousOn.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩
  zero_zero := hF.zero_zero
  pos _ _ hx hy := hF.pos hy hx
  strictAnti_left _ hy := hF.strictAnti_right hy
  strictAnti_right _ hx := hF.strictAnti_left hx
  tendsto_left _ hy := hF.tendsto_right hy
  tendsto_right _ hx := hF.tendsto_left hx
  rectVol_nonneg _ _ _ _ hx₁ hx hy₁ hy := by
    have hv := hF.rectVol_nonneg hy₁ hy hx₁ hx
    linarith

private def mulinacciRectVol (F : ℝ → ℝ → ℝ) (x₁ x₂ y₁ y₂ : ℝ) : ℝ :=
  F x₂ y₂ - F x₂ y₁ - F x₁ y₂ + F x₁ y₁

private lemma mulinacciRectVol_split3 (F : ℝ → ℝ → ℝ) (x₁ x₂ y₁ y₂ a b : ℝ) :
    mulinacciRectVol F x₁ x₂ y₁ y₂ =
      mulinacciRectVol F x₁ a y₁ a + mulinacciRectVol F x₁ a a b +
      mulinacciRectVol F x₁ a b y₂ + mulinacciRectVol F a b y₁ a +
      mulinacciRectVol F a b a b + mulinacciRectVol F a b b y₂ +
      mulinacciRectVol F b x₂ y₁ a + mulinacciRectVol F b x₂ a b +
      mulinacciRectVol F b x₂ b y₂ := by
  simp only [mulinacciRectVol]; ring

private lemma mulinacciRectVol_self_fst (F : ℝ → ℝ → ℝ) (c y₁ y₂ : ℝ) :
    mulinacciRectVol F c c y₁ y₂ = 0 := by
  simp only [mulinacciRectVol]; ring

private lemma mulinacciRectVol_self_snd (F : ℝ → ℝ → ℝ) (x₁ x₂ c : ℝ) :
    mulinacciRectVol F x₁ x₂ c c = 0 := by
  simp only [mulinacciRectVol]; ring

private lemma mulinacciGen_rectVol_lower {α γ₁ γ₂ α₁ α₂ lam x₁ x₂ y₁ y₂ : ℝ}
    (hα : 0 < α) (hγ₁ : 0 < γ₁) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1)
    (hlam₁ : γ₁ / α ≤ lam) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hyx : y₂ ≤ x₁) :
    0 ≤ mulinacciRectVol (mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam) x₁ x₂ y₁ y₂ := by
  let F₁ : ℝ → ℝ → ℝ := fun x y ↦
    Real.exp (-(lam - γ₁ / α) * y) *
      (α₁ * Real.exp (γ₁ * y) + (1 - α₁) * Real.exp (γ₁ * x)) ^ (-1 / α)
  have heq : ∀ {x y : ℝ}, y ≤ x →
      mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam x y = F₁ x y := by
    intro x y hle
    simp only [mulinacciGenWeakLmp_def, hle, ↓reduceIte, F₁]
    have hfac : α₁ * Real.exp (γ₁ * y) + (1 - α₁) * Real.exp (γ₁ * x) =
        Real.exp (γ₁ * y) * (α₁ + (1 - α₁) * Real.exp (γ₁ * (x - y))) := by
      have hex : Real.exp (γ₁ * x) = Real.exp (γ₁ * y) * Real.exp (γ₁ * (x - y)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hex]; ring
    rw [hfac, Real.mul_rpow (Real.exp_pos _).le (linearExp_pos hα₁0 hα₁1 _).le, ← mul_assoc,
      ← Real.exp_mul, ← Real.exp_add]
    congr 2; field_simp [hα.ne']; ring
  let u : ℝ → ℝ → ℝ := fun x y ↦ α₁ * Real.exp (γ₁ * y) + (1 - α₁) * Real.exp (γ₁ * x)
  have hu_pos : ∀ x y, 0 < u x y := fun x y ↦
    add_pos (mul_pos hα₁0 (Real.exp_pos _)) (mul_pos (sub_pos.mpr hα₁1) (Real.exp_pos _))
  let g : ℝ → ℝ → ℝ := fun x y ↦
    -((1 - α₁) * γ₁ / α) * Real.exp (γ₁ * x) *
      (Real.exp (-(lam - γ₁ / α) * y) * u x y ^ (-1 / α - 1))
  have hderiv : ∀ y x, HasDerivAt (fun w ↦ F₁ w y) (g x y) x := by
    intro y x
    have hu_d : HasDerivAt (fun w ↦ u w y) ((1 - α₁) * (Real.exp (γ₁ * x) * γ₁)) x := by
      have hl : HasDerivAt (fun w : ℝ ↦ γ₁ * w) γ₁ x := by
        simpa using (hasDerivAt_id x).const_mul γ₁
      exact ((hl.exp).const_mul (1 - α₁)).const_add (α₁ * Real.exp (γ₁ * y))
    have hr := (hu_d.rpow_const (p := -1 / α) (Or.inl (hu_pos x y).ne')).const_mul
      (Real.exp (-(lam - γ₁ / α) * y))
    convert hr using 1
    dsimp only [g]
    ring
  have hmono : Monotone (fun x ↦ F₁ x y₂ - F₁ x y₁) := by
    refine monotone_of_deriv_nonneg ?_ fun x ↦ ?_
    · exact fun x ↦ ((hderiv y₂ x).sub (hderiv y₁ x)).differentiableAt
    · have hd : deriv (fun w ↦ F₁ w y₂ - F₁ w y₁) x = g x y₂ - g x y₁ :=
        ((hderiv y₂ x).sub (hderiv y₁ x)).deriv
      rw [hd]
      have hexp_le : Real.exp (-(lam - γ₁ / α) * y₂) ≤ Real.exp (-(lam - γ₁ / α) * y₁) := by
        apply Real.exp_le_exp.mpr
        have hc : 0 ≤ lam - γ₁ / α := sub_nonneg.mpr hlam₁
        nlinarith
      have hu_le : u x y₁ ≤ u x y₂ := by
        dsimp only [u]
        have h1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy hγ₁.le)) hα₁0.le
        linarith
      have hpow_le : u x y₂ ^ (-1 / α - 1) ≤ u x y₁ ^ (-1 / α - 1) :=
        Real.rpow_le_rpow_of_nonpos (hu_pos x y₁) hu_le
          (by linarith [div_nonpos_of_nonpos_of_nonneg (show (-1 : ℝ) ≤ 0 by norm_num) hα.le])
      have hprod_le :
          Real.exp (-(lam - γ₁ / α) * y₂) * u x y₂ ^ (-1 / α - 1) ≤
            Real.exp (-(lam - γ₁ / α) * y₁) * u x y₁ ^ (-1 / α - 1) :=
        mul_le_mul hexp_le hpow_le (Real.rpow_pos_of_pos (hu_pos x y₂) _).le (Real.exp_pos _).le
      have hcoeff_nn : 0 ≤ (1 - α₁) * γ₁ / α * Real.exp (γ₁ * x) :=
        mul_nonneg (div_nonneg (mul_nonneg (sub_pos.mpr hα₁1).le hγ₁.le) hα.le)
          (Real.exp_pos _).le
      have hmul := mul_le_mul_of_nonneg_left hprod_le hcoeff_nn
      dsimp only [g]
      linarith
  have hm := hmono hx
  simp only [mulinacciRectVol, heq (hyx.trans hx), heq ((hy.trans hyx).trans hx),
    heq hyx, heq (hy.trans hyx)]
  linarith

private lemma mulinacciGen_rectVol_upper {α γ₁ γ₂ α₁ α₂ lam x₁ x₂ y₁ y₂ : ℝ}
    (hα : 0 < α) (hγ₂ : 0 < γ₂) (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1)
    (hlam₂ : γ₂ / α ≤ lam) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hxy : x₂ ≤ y₁) :
    0 ≤ mulinacciRectVol (mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam) x₁ x₂ y₁ y₂ := by
  simp only [mulinacciRectVol]
  rw [mulinacciGenWeakLmp_swap α γ₁ γ₂ α₁ α₂ lam x₂ y₂,
    mulinacciGenWeakLmp_swap α γ₁ γ₂ α₁ α₂ lam x₂ y₁,
    mulinacciGenWeakLmp_swap α γ₁ γ₂ α₁ α₂ lam x₁ y₂,
    mulinacciGenWeakLmp_swap α γ₁ γ₂ α₁ α₂ lam x₁ y₁]
  have hlow := mulinacciGen_rectVol_lower (γ₂ := γ₁) (α₂ := α₁) hα hγ₂ hα₂0 hα₂1 hlam₂ hy hx hxy
  simp only [mulinacciRectVol] at hlow
  linarith

private lemma mulinacciMarginal_deriv_bound {α γ α_i lam d : ℝ} (hα : 0 < α)
    (h0 : 0 < α_i) (h1 : α_i < 1) (hγ : 0 < γ) (hlam : γ / α ≤ lam) (hd : 0 ≤ d) :
    (1 - α_i) * γ / α ≤
      Real.exp (lam * d) * (mulinacciHazardRate α γ α_i d * mulinacciMarginal α γ α_i d) := by
  have hpos_in : 0 < α_i * Real.exp (-γ * d) + (1 - α_i) := by
    have ha : 0 < α_i * Real.exp (-γ * d) := mul_pos h0 (Real.exp_pos _)
    linarith
  have hfac : α_i + (1 - α_i) * Real.exp (γ * d) =
      Real.exp (γ * d) * (α_i * Real.exp (-γ * d) + (1 - α_i)) := by
    have hex : Real.exp (γ * d) * Real.exp (-γ * d) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      α_i + (1 - α_i) * Real.exp (γ * d) =
          α_i * (Real.exp (γ * d) * Real.exp (-γ * d)) + (1 - α_i) * Real.exp (γ * d) := by
        rw [hex, mul_one]
      _ = Real.exp (γ * d) * (α_i * Real.exp (-γ * d) + (1 - α_i)) := by ring
  have hrpow : (α_i + (1 - α_i) * Real.exp (γ * d)) ^ (-1 / α - 1) =
      (α_i + (1 - α_i) * Real.exp (γ * d)) ^ (-1 / α) /
        (α_i + (1 - α_i) * Real.exp (γ * d)) :=
    Real.rpow_sub_one (linearExp_pos h0 h1 d).ne' (-1 / α)
  have hsub : (α_i + (1 - α_i) * Real.exp (γ * d)) ^ (-1 / α - 1) =
      Real.exp (-(γ / α) * d - γ * d) *
        (α_i * Real.exp (-γ * d) + (1 - α_i)) ^ (-1 / α - 1) := by
    rw [hfac, Real.mul_rpow (Real.exp_pos _).le hpos_in.le, ← Real.exp_mul]
    congr 2; field_simp [hα.ne']
  have hrewrite :
      Real.exp (lam * d) * (mulinacciHazardRate α γ α_i d * mulinacciMarginal α γ α_i d) =
        ((1 - α_i) * γ / α) * Real.exp ((lam - γ / α) * d) *
          (α_i * Real.exp (-γ * d) + (1 - α_i)) ^ (-1 / α - 1) := by
    rw [mulinacciHazardRate_def, mulinacciMarginal_def]
    have hexp_comb :
        Real.exp (lam * d) * (Real.exp (γ * d) * Real.exp (-(γ / α) * d - γ * d)) =
          Real.exp ((lam - γ / α) * d) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc
      Real.exp (lam * d) *
          ((γ * (1 - α_i) / α) * (Real.exp (γ * d) / (α_i + (1 - α_i) * Real.exp (γ * d))) *
            (α_i + (1 - α_i) * Real.exp (γ * d)) ^ (-1 / α)) =
          Real.exp (lam * d) * ((γ * (1 - α_i) / α) * Real.exp (γ * d) *
            ((α_i + (1 - α_i) * Real.exp (γ * d)) ^ (-1 / α) /
              (α_i + (1 - α_i) * Real.exp (γ * d)))) := by ring
      _ = Real.exp (lam * d) * ((γ * (1 - α_i) / α) * Real.exp (γ * d) *
            (Real.exp (-(γ / α) * d - γ * d) *
              (α_i * Real.exp (-γ * d) + (1 - α_i)) ^ (-1 / α - 1))) := by
          rw [← hrpow, hsub]
      _ = ((1 - α_i) * γ / α) *
            (Real.exp (lam * d) * (Real.exp (γ * d) * Real.exp (-(γ / α) * d - γ * d))) *
            (α_i * Real.exp (-γ * d) + (1 - α_i)) ^ (-1 / α - 1) := by ring
      _ = _ := by rw [hexp_comb]
  rw [hrewrite]
  have hexp1 : 1 ≤ Real.exp ((lam - γ / α) * d) :=
    Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hlam) hd)
  have hin_le : α_i * Real.exp (-γ * d) + (1 - α_i) ≤ 1 := by
    have hle : Real.exp (-γ * d) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  have hpow1 : 1 ≤ (α_i * Real.exp (-γ * d) + (1 - α_i)) ^ (-1 / α - 1) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos_in hin_le
      (by linarith [div_nonpos_of_nonpos_of_nonneg (show (-1 : ℝ) ≤ 0 by norm_num) hα.le])
  have hcoeff : 0 ≤ (1 - α_i) * γ / α :=
    div_nonneg (mul_nonneg (sub_pos.mpr h1).le hγ.le) hα.le
  calc
    (1 - α_i) * γ / α = ((1 - α_i) * γ / α) * 1 * 1 := by ring
    _ ≤ ((1 - α_i) * γ / α) * Real.exp ((lam - γ / α) * d) *
        (α_i * Real.exp (-γ * d) + (1 - α_i)) ^ (-1 / α - 1) := by
      gcongr

private lemma mulinacciGen_rectVol_diag {α γ₁ γ₂ α₁ α₂ lam a b : ℝ}
    (hα : 0 < α) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1)
    (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hlam₁ : γ₁ / α ≤ lam) (hlam₂ : γ₂ / α ≤ lam)
    (hlam_hi : lam ≤ (1 / α) * (γ₁ * (1 - α₁) + γ₂ * (1 - α₂))) (hab : a ≤ b) :
    0 ≤ mulinacciRectVol (mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam) a b a b := by
  let φ : ℝ → ℝ := fun d ↦
    Real.exp (-lam * d) + 1 - mulinacciMarginal α γ₁ α₁ d - mulinacciMarginal α γ₂ α₂ d
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ_deriv : ∀ d, HasDerivAt φ
      (-lam * Real.exp (-lam * d) +
        mulinacciHazardRate α γ₁ α₁ d * mulinacciMarginal α γ₁ α₁ d +
        mulinacciHazardRate α γ₂ α₂ d * mulinacciMarginal α γ₂ α₂ d) d := by
    intro d
    have he : HasDerivAt (fun w : ℝ ↦ Real.exp (-lam * w)) (-lam * Real.exp (-lam * d)) d := by
      have hl : HasDerivAt (fun w : ℝ ↦ -lam * w) (-lam) d := by
        simpa using (hasDerivAt_id d).const_mul (-lam)
      simpa [mul_comm] using hl.exp
    have h1 := hasDerivAt_mulinacciMarginal (γ := γ₁) hα.ne' hα₁0 hα₁1 d
    have h2 := hasDerivAt_mulinacciMarginal (γ := γ₂) hα.ne' hα₂0 hα₂1 d
    refine (((he.add_const 1).sub h1).sub h2).congr_deriv ?_
    ring
  have hφ_mono : MonotoneOn φ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun d ↦ (hφ_deriv d).continuousAt).continuousOn
    · exact fun d _ ↦ (hφ_deriv d).differentiableAt.differentiableWithinAt
    · intro d hd
      have hd_nn : 0 ≤ d := (interior_subset hd : 0 ≤ d)
      rw [(hφ_deriv d).deriv]
      have hb1 := mulinacciMarginal_deriv_bound hα hα₁0 hα₁1 hγ₁ hlam₁ hd_nn
      have hb2 := mulinacciMarginal_deriv_bound hα hα₂0 hα₂1 hγ₂ hlam₂ hd_nn
      have hmul_pos : 0 < Real.exp (lam * d) := Real.exp_pos _
      have hupper : lam ≤ (1 - α₁) * γ₁ / α + (1 - α₂) * γ₂ / α := by
        have h1 : (1 / α) * (γ₁ * (1 - α₁) + γ₂ * (1 - α₂)) =
            (1 - α₁) * γ₁ / α + (1 - α₂) * γ₂ / α := by ring
        linarith
      have hprod : 0 ≤ Real.exp (lam * d) *
          (-lam * Real.exp (-lam * d) +
            mulinacciHazardRate α γ₁ α₁ d * mulinacciMarginal α γ₁ α₁ d +
            mulinacciHazardRate α γ₂ α₂ d * mulinacciMarginal α γ₂ α₂ d) := by
        have hcancel : Real.exp (lam * d) * (-lam * Real.exp (-lam * d)) = -lam := by
          have : Real.exp (lam * d) * Real.exp (-lam * d) = 1 := by
            rw [← Real.exp_add]; simp
          calc
            Real.exp (lam * d) * (-lam * Real.exp (-lam * d)) =
                -lam * (Real.exp (lam * d) * Real.exp (-lam * d)) := by ring
            _ = -lam := by rw [this, mul_one]
        rw [mul_add, mul_add, hcancel]
        linarith
      exact nonneg_of_mul_nonneg_right hprod hmul_pos
  have hφ_nn : 0 ≤ φ (b - a) := by
    rw [← hφ0]
    exact hφ_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (sub_nonneg.mpr hab))
      (sub_nonneg.mpr hab)
  have hvol_eq : mulinacciRectVol (mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam) a b a b =
      Real.exp (-lam * a) * φ (b - a) := by
    have hbb : mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam b b =
        Real.exp (-lam * a) * Real.exp (-lam * (b - a)) := by
      simp only [mulinacciGenWeakLmp_def, le_rfl, ↓reduceIte, sub_self, mul_zero,
        Real.exp_zero, mul_one, add_sub_cancel, Real.one_rpow]
      rw [← Real.exp_add]; congr 1; ring
    have haa : mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam a a = Real.exp (-lam * a) := by
      simp [mulinacciGenWeakLmp_def]
    have hba : mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam b a =
        Real.exp (-lam * a) * mulinacciMarginal α γ₁ α₁ (b - a) := by
      simp [mulinacciGenWeakLmp_def, hab, mulinacciMarginal_def]
    have hab_pt : mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam a b =
        Real.exp (-lam * a) * mulinacciMarginal α γ₂ α₂ (b - a) := by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp [mulinacciGenWeakLmp_def]
      · simp [mulinacciGenWeakLmp_def, not_le.mpr hlt, mulinacciMarginal_def]
    simp only [mulinacciRectVol, hbb, haa, hba, hab_pt, φ]
    ring
  rw [hvol_eq]
  exact mul_nonneg (Real.exp_pos _).le hφ_nn

private lemma mulinacciGen_tendsto_ratio_right {α γ₁ α₁ lam : ℝ} (hα : 0 < α)
    (hγ₁ : 0 < γ₁) (hα₁1 : α₁ < 1) :
    Tendsto (fun x ↦
      Real.exp (-lam) * ((α₁ + (1 - α₁) * Real.exp (γ₁ * (x - 1))) /
        (α₁ + (1 - α₁) * Real.exp (γ₁ * x))) ^ (-1 / α))
      atTop (𝓝 (Real.exp (γ₁ / α - lam))) := by
  have hexp_neg : Tendsto (fun x ↦ Real.exp (-γ₁ * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ₁) tendsto_id)
  have hnum : Tendsto (fun x ↦ α₁ * Real.exp (-γ₁ * x) + (1 - α₁) * Real.exp (-γ₁)) atTop
      (𝓝 ((1 - α₁) * Real.exp (-γ₁))) := by
    simpa using (tendsto_const_nhds.mul hexp_neg).add_const ((1 - α₁) * Real.exp (-γ₁))
  have hden : Tendsto (fun x ↦ α₁ * Real.exp (-γ₁ * x) + (1 - α₁)) atTop (𝓝 (1 - α₁)) := by
    simpa using (tendsto_const_nhds.mul hexp_neg).add_const (1 - α₁)
  have hdiv : Tendsto (fun x ↦ (α₁ * Real.exp (-γ₁ * x) + (1 - α₁) * Real.exp (-γ₁)) /
      (α₁ * Real.exp (-γ₁ * x) + (1 - α₁))) atTop (𝓝 (Real.exp (-γ₁))) := by
    have hq := hnum.div hden (sub_ne_zero.mpr hα₁1.ne')
    rwa [mul_div_cancel_left₀ _ (sub_ne_zero.mpr hα₁1.ne')] at hq
  have hcongr : ∀ x, (α₁ + (1 - α₁) * Real.exp (γ₁ * (x - 1))) /
      (α₁ + (1 - α₁) * Real.exp (γ₁ * x)) =
      (α₁ * Real.exp (-γ₁ * x) + (1 - α₁) * Real.exp (-γ₁)) /
        (α₁ * Real.exp (-γ₁ * x) + (1 - α₁)) := by
    intro x
    have hmul : Real.exp (γ₁ * x) ≠ 0 := (Real.exp_pos _).ne'
    have h1 : α₁ + (1 - α₁) * Real.exp (γ₁ * (x - 1)) =
        Real.exp (γ₁ * x) * (α₁ * Real.exp (-γ₁ * x) + (1 - α₁) * Real.exp (-γ₁)) := by
      have ea : Real.exp (γ₁ * x) * Real.exp (-γ₁ * x) = 1 := by
        rw [← Real.exp_add]; simp
      have eb : Real.exp (γ₁ * x) * Real.exp (-γ₁) = Real.exp (γ₁ * (x - 1)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        α₁ + (1 - α₁) * Real.exp (γ₁ * (x - 1)) =
            α₁ * (Real.exp (γ₁ * x) * Real.exp (-γ₁ * x)) +
              (1 - α₁) * (Real.exp (γ₁ * x) * Real.exp (-γ₁)) := by rw [ea, mul_one, eb]
        _ = Real.exp (γ₁ * x) * (α₁ * Real.exp (-γ₁ * x) + (1 - α₁) * Real.exp (-γ₁)) := by ring
    have h2 : α₁ + (1 - α₁) * Real.exp (γ₁ * x) =
        Real.exp (γ₁ * x) * (α₁ * Real.exp (-γ₁ * x) + (1 - α₁)) := by
      have ea : Real.exp (γ₁ * x) * Real.exp (-γ₁ * x) = 1 := by
        rw [← Real.exp_add]; simp
      calc
        α₁ + (1 - α₁) * Real.exp (γ₁ * x) =
            α₁ * (Real.exp (γ₁ * x) * Real.exp (-γ₁ * x)) + (1 - α₁) * Real.exp (γ₁ * x) := by
          rw [ea, mul_one]
        _ = Real.exp (γ₁ * x) * (α₁ * Real.exp (-γ₁ * x) + (1 - α₁)) := by ring
    rw [h1, h2, mul_div_mul_left _ _ hmul]
  have hrpow :=
    (hdiv.rpow_const (p := -1 / α) (Or.inl (Real.exp_pos _).ne')).const_mul (Real.exp (-lam))
  have hlim_eq : Real.exp (-lam) * Real.exp (-γ₁) ^ (-1 / α) = Real.exp (γ₁ / α - lam) := by
    rw [← Real.exp_mul, ← Real.exp_add]
    congr 1; field_simp [hα.ne']; ring
  rw [hlim_eq] at hrpow
  exact hrpow.congr fun x ↦ by rw [hcongr x]

private lemma mulinacciGen_lower_bound_fst {α γ₁ γ₂ α₁ α₂ lam : ℝ}
    (hα : 0 < α) (hγ₁ : 0 < γ₁) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1)
    (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1)
    (hF : IsStrictBivariateSurvival (mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam)) :
    (1 / α) * γ₁ ≤ lam := by
  by_contra hlt
  push Not at hlt
  have hc : 1 < Real.exp (γ₁ / α - lam) :=
    Real.one_lt_exp_iff.mpr (by linarith [show (1 / α) * γ₁ = γ₁ / α by ring])
  have ht := mulinacciGen_tendsto_ratio_right (lam := lam) hα hγ₁ hα₁1
  have hev := (eventually_ge_atTop (1 : ℝ)).and (ht.eventually (Ioi_mem_nhds hc))
  obtain ⟨x, hx1, hgt⟩ := hev.exists
  have hx0 : 0 ≤ x := by linarith
  have hanti := hF.strictAnti_right hx0 (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr zero_le_one) zero_lt_one
  have hpos0 : 0 < mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam x 0 :=
    mulinacciGenWeakLmp_pos _ _ _ hα₁0 hα₁1 hα₂0 hα₂1 _ _ _
  have hdiv_lt : mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam x 1 /
      mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam x 0 < 1 := (div_lt_one hpos0).mpr hanti
  have hdiv_eq : mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam x 1 /
      mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam x 0 =
      Real.exp (-lam) * ((α₁ + (1 - α₁) * Real.exp (γ₁ * (x - 1))) /
        (α₁ + (1 - α₁) * Real.exp (γ₁ * x))) ^ (-1 / α) := by
    simp only [mulinacciGenWeakLmp_def, hx1, hx0, ↓reduceIte, mul_zero, Real.exp_zero,
      sub_zero, one_mul, mul_one]
    rw [mul_div_assoc, Real.div_rpow (linearExp_pos hα₁0 hα₁1 _).le
      (linearExp_pos hα₁0 hα₁1 _).le]
  rw [hdiv_eq] at hdiv_lt
  linarith

/-- Necessary and sufficient parameter conditions for `mulinacciGenWeakLmp` to be a strict
bivariate survival function (`main.tex`, lines 564–565):
`IsStrictBivariateSurvival (mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam)` if and only if
`(1 / α) * max γ₁ γ₂ ≤ lam` and `lam ≤ (1 / α) * (γ₁ * (1 - α₁) + γ₂ * (1 - α₂))`. -/
theorem isStrictBivariateSurvival_mulinacciGenWeakLmp_iff
    {α γ₁ γ₂ α₁ α₂ lam : ℝ} (hα : 0 < α) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) :
    IsStrictBivariateSurvival (mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam) ↔
      (1 / α) * max γ₁ γ₂ ≤ lam ∧ lam ≤ (1 / α) * (γ₁ * (1 - α₁) + γ₂ * (1 - α₂)) := by
  constructor
  · intro hF
    have hlam_hi : lam ≤ (1 / α) * (γ₁ * (1 - α₁) + γ₂ * (1 - α₂)) := by
      let φ : ℝ → ℝ := fun d ↦
        Real.exp (-lam * d) - mulinacciMarginal α γ₁ α₁ d - mulinacciMarginal α γ₂ α₂ d + 1
      have hφ0 : φ 0 = 0 := by simp [φ]
      have hφ_nn : ∀ d : ℝ, 0 ≤ d → 0 ≤ φ d := by
        intro d hd
        have hv := hF.rectVol_nonneg le_rfl hd le_rfl hd
        have hdd : mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam d d = Real.exp (-lam * d) := by
          simp [mulinacciGenWeakLmp_def]
        rw [hdd, mulinacciGenWeakLmp_zero_right _ _ _ _ _ _ hd,
          mulinacciGenWeakLmp_zero_left _ _ _ _ _ _ hd, mulinacciGenWeakLmp_zero_zero] at hv
        exact hv
      have hφ_deriv : HasDerivAt φ
          (-lam + γ₁ * (1 - α₁) / α + γ₂ * (1 - α₂) / α) 0 := by
        have he : HasDerivAt (fun d : ℝ ↦ Real.exp (-lam * d)) (-lam) 0 := by
          have hl : HasDerivAt (fun d : ℝ ↦ -lam * d) (-lam) 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-lam)
          simpa using hl.exp
        have h1 := hasDerivAt_mulinacciMarginal (γ := γ₁) hα.ne' hα₁0 hα₁1 0
        have h2 := hasDerivAt_mulinacciMarginal (γ := γ₂) hα.ne' hα₂0 hα₂1 0
        simp only [mulinacciHazardRate_def, mulinacciMarginal_zero, mul_zero, Real.exp_zero,
          mul_one, add_sub_cancel, div_one] at h1 h2
        refine (((he.sub h1).sub h2).add_const 1).congr_deriv ?_
        ring
      have hslope := hφ_deriv.tendsto_slope_zero_right
      have hslope_nn : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 ≤ d⁻¹ • (φ (0 + d) - φ 0) := by
        filter_upwards [self_mem_nhdsWithin] with d hd
        have hd_pos : 0 < d := Set.mem_Ioi.mp hd
        rw [zero_add, hφ0, sub_zero, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr hd_pos.le) (hφ_nn d hd_pos.le)
      have h0_le : 0 ≤ -lam + γ₁ * (1 - α₁) / α + γ₂ * (1 - α₂) / α :=
        ge_of_tendsto hslope hslope_nn
      linarith [show (1 / α) * (γ₁ * (1 - α₁) + γ₂ * (1 - α₂)) =
        γ₁ * (1 - α₁) / α + γ₂ * (1 - α₂) / α by ring]
    have hγ₁_le : (1 / α) * γ₁ ≤ lam :=
      mulinacciGen_lower_bound_fst hα hγ₁ hα₁0 hα₁1 hα₂0 hα₂1 hF
    have hF_swap : IsStrictBivariateSurvival (mulinacciGenWeakLmp α γ₂ γ₁ α₂ α₁ lam) := by
      convert isStrictBivariateSurvival_swap hF using 1
      ext x y
      exact (mulinacciGenWeakLmp_swap α γ₁ γ₂ α₁ α₂ lam y x).symm
    have hγ₂_le : (1 / α) * γ₂ ≤ lam :=
      mulinacciGen_lower_bound_fst hα hγ₂ hα₂0 hα₂1 hα₁0 hα₁1 hF_swap
    refine ⟨?_, hlam_hi⟩
    rcases max_cases γ₁ γ₂ with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> rwa [hmax]
  · rintro ⟨hlam_lo, hlam_hi⟩
    have hlam₁ : γ₁ / α ≤ lam := by
      have h1 : (1 / α) * γ₁ ≤ (1 / α) * max γ₁ γ₂ :=
        mul_le_mul_of_nonneg_left (le_max_left γ₁ γ₂) (one_div_nonneg.mpr hα.le)
      linarith [show γ₁ / α = (1 / α) * γ₁ by ring]
    have hlam₂ : γ₂ / α ≤ lam := by
      have h1 : (1 / α) * γ₂ ≤ (1 / α) * max γ₁ γ₂ :=
        mul_le_mul_of_nonneg_left (le_max_right γ₁ γ₂) (one_div_nonneg.mpr hα.le)
      linarith [show γ₂ / α = (1 / α) * γ₂ by ring]
    refine
      { continuousOn := ?_
        zero_zero := mulinacciGenWeakLmp_zero_zero α γ₁ γ₂ α₁ α₂ lam
        pos := fun _ _ _ _ ↦ mulinacciGenWeakLmp_pos _ _ _ hα₁0 hα₁1 hα₂0 hα₂1 _ _ _
        strictAnti_left := fun y _ ↦
          (mulinacciGenWeakLmp_strictAnti_left hα hγ₁ hγ₂ hα₁0 hα₁1 hα₂0 hα₂1 hlam_lo y
            ).strictAntiOn _
        strictAnti_right := fun x _ ↦
          (mulinacciGenWeakLmp_strictAnti_right hα hγ₁ hγ₂ hα₁0 hα₁1 hα₂0 hα₂1 hlam_lo x
            ).strictAntiOn _
        tendsto_left := fun y _ ↦ ?_
        tendsto_right := fun x _ ↦ ?_
        rectVol_nonneg := fun x₁ x₂ y₁ y₂ _ hx _ hy ↦ ?_ }
    · have hc₁ : Continuous (fun p : ℝ × ℝ ↦
          Real.exp (-lam * p.2) *
            (α₁ + (1 - α₁) * Real.exp (γ₁ * (p.1 - p.2))) ^ (-1 / α)) := by
        refine (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul ?_
        refine Continuous.rpow_const ?_ fun p ↦ Or.inl (linearExp_pos hα₁0 hα₁1 _).ne'
        exact continuous_const.add (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_snd))))
      have hc₂ : Continuous (fun p : ℝ × ℝ ↦
          Real.exp (-lam * p.1) *
            (α₂ + (1 - α₂) * Real.exp (γ₂ * (p.2 - p.1))) ^ (-1 / α)) := by
        refine (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul ?_
        refine Continuous.rpow_const ?_ fun p ↦ Or.inl (linearExp_pos hα₂0 hα₂1 _).ne'
        exact continuous_const.add (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_snd.sub continuous_fst))))
      have hcont : Continuous (fun p : ℝ × ℝ ↦ mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam p.1 p.2) := by
        simp_rw [mulinacciGenWeakLmp_def]
        refine continuous_if_le continuous_snd continuous_fst hc₁.continuousOn hc₂.continuousOn ?_
        intro p hp
        have hpeq : p.2 = p.1 := hp
        simp [hpeq]
      exact hcont.continuousOn
    · have hev : ∀ᶠ x in atTop,
          Real.exp (-lam * y) * (α₁ + (1 - α₁) * Real.exp (γ₁ * (x - y))) ^ (-1 / α) =
            mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam x y := by
        filter_upwards [eventually_ge_atTop y] with x hx
        simp [mulinacciGenWeakLmp_def, hx]
      have hlin : Tendsto (fun x ↦ γ₁ * (x - y)) atTop atTop := by
        have h : (fun x ↦ γ₁ * (x - y)) = (fun x ↦ γ₁ * x + (-γ₁ * y)) := by ext x; ring
        rw [h]
        exact (Tendsto.const_mul_atTop hγ₁ tendsto_id).atTop_add tendsto_const_nhds
      have hbase : Tendsto (fun x ↦ α₁ + (1 - α₁) * Real.exp (γ₁ * (x - y))) atTop atTop :=
        tendsto_atTop_mono (fun x ↦ le_add_of_nonneg_left hα₁0.le)
          (Tendsto.const_mul_atTop (sub_pos.mpr hα₁1) (Real.tendsto_exp_atTop.comp hlin))
      have hpow := (tendsto_rpow_neg_atTop (one_div_pos.mpr hα)).comp hbase
      have hmul : Tendsto (fun x ↦
          Real.exp (-lam * y) * (α₁ + (1 - α₁) * Real.exp (γ₁ * (x - y))) ^ (-1 / α))
          atTop (𝓝 0) := by
        simpa [Function.comp_def, neg_div] using tendsto_const_nhds.mul hpow
      exact hmul.congr' hev
    · have hev : ∀ᶠ y in atTop,
          Real.exp (-lam * x) * (α₂ + (1 - α₂) * Real.exp (γ₂ * (y - x))) ^ (-1 / α) =
            mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam x y := by
        filter_upwards [eventually_gt_atTop x] with y hy
        simp [mulinacciGenWeakLmp_def, not_le.mpr hy]
      have hlin : Tendsto (fun y ↦ γ₂ * (y - x)) atTop atTop := by
        have h : (fun y ↦ γ₂ * (y - x)) = (fun y ↦ γ₂ * y + (-γ₂ * x)) := by ext y; ring
        rw [h]
        exact (Tendsto.const_mul_atTop hγ₂ tendsto_id).atTop_add tendsto_const_nhds
      have hbase : Tendsto (fun y ↦ α₂ + (1 - α₂) * Real.exp (γ₂ * (y - x))) atTop atTop :=
        tendsto_atTop_mono (fun y ↦ le_add_of_nonneg_left hα₂0.le)
          (Tendsto.const_mul_atTop (sub_pos.mpr hα₂1) (Real.tendsto_exp_atTop.comp hlin))
      have hpow := (tendsto_rpow_neg_atTop (one_div_pos.mpr hα)).comp hbase
      have hmul : Tendsto (fun y ↦
          Real.exp (-lam * x) * (α₂ + (1 - α₂) * Real.exp (γ₂ * (y - x))) ^ (-1 / α))
          atTop (𝓝 0) := by
        simpa [Function.comp_def, neg_div] using tendsto_const_nhds.mul hpow
      exact hmul.congr' hev
    · change 0 ≤ mulinacciRectVol (mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam) x₁ x₂ y₁ y₂
      by_cases hx₂y₁ : x₂ ≤ y₁
      · exact mulinacciGen_rectVol_upper hα hγ₂ hα₂0 hα₂1 hlam₂ hx hy hx₂y₁
      · by_cases hy₂x₁ : y₂ ≤ x₁
        · exact mulinacciGen_rectVol_lower hα hγ₁ hα₁0 hα₁1 hlam₁ hx hy hy₂x₁
        · have hy₁x₂ : y₁ < x₂ := not_le.mp hx₂y₁
          have hx₁y₂ : x₁ < y₂ := not_le.mp hy₂x₁
          set a := max x₁ y₁
          set b := min x₂ y₂
          have ha_x₁ : x₁ ≤ a := le_max_left x₁ y₁
          have ha_y₁ : y₁ ≤ a := le_max_right x₁ y₁
          have hb_x₂ : b ≤ x₂ := min_le_left x₂ y₂
          have hb_y₂ : b ≤ y₂ := min_le_right x₂ y₂
          have hab : a ≤ b := max_le (le_min hx hx₁y₂.le) (le_min hy₁x₂.le hy)
          rw [mulinacciRectVol_split3 _ x₁ x₂ y₁ y₂ a b]
          have h00 : 0 ≤ mulinacciRectVol (mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam) x₁ a y₁ a := by
            rcases max_cases x₁ y₁ with ⟨ha, _⟩ | ⟨ha, _⟩
            · rw [show a = x₁ from ha, mulinacciRectVol_self_fst]
            · rw [show a = y₁ from ha, mulinacciRectVol_self_snd]
          have h01 : 0 ≤ mulinacciRectVol (mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam) x₁ a a b :=
            mulinacciGen_rectVol_upper hα hγ₂ hα₂0 hα₂1 hlam₂ ha_x₁ hab le_rfl
          have h02 : 0 ≤ mulinacciRectVol (mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam) x₁ a b y₂ :=
            mulinacciGen_rectVol_upper hα hγ₂ hα₂0 hα₂1 hlam₂ ha_x₁ hb_y₂ hab
          have h10 : 0 ≤ mulinacciRectVol (mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam) a b y₁ a :=
            mulinacciGen_rectVol_lower hα hγ₁ hα₁0 hα₁1 hlam₁ hab ha_y₁ le_rfl
          have h11 : 0 ≤ mulinacciRectVol (mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam) a b a b :=
            mulinacciGen_rectVol_diag hα hγ₁ hγ₂ hα₁0 hα₁1 hα₂0 hα₂1 hlam₁ hlam₂ hlam_hi hab
          have h12 : 0 ≤ mulinacciRectVol (mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam) a b b y₂ :=
            mulinacciGen_rectVol_upper hα hγ₂ hα₂0 hα₂1 hlam₂ hab hb_y₂ le_rfl
          have h20 : 0 ≤ mulinacciRectVol (mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam) b x₂ y₁ a :=
            mulinacciGen_rectVol_lower hα hγ₁ hα₁0 hα₁1 hlam₁ hb_x₂ ha_y₁ hab
          have h21 : 0 ≤ mulinacciRectVol (mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam) b x₂ a b :=
            mulinacciGen_rectVol_lower hα hγ₁ hα₁0 hα₁1 hlam₁ hb_x₂ hab le_rfl
          have h22 : 0 ≤ mulinacciRectVol (mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam) b x₂ b y₂ := by
            rcases min_cases x₂ y₂ with ⟨hb, _⟩ | ⟨hb, _⟩
            · rw [show b = x₂ from hb, mulinacciRectVol_self_fst]
            · rw [show b = y₂ from hb, mulinacciRectVol_self_snd]
          linarith

end Papers.arxiv_2508_05079
