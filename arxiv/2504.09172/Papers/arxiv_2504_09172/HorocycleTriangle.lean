module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwen Xiong, Xu Xu, "Generalized circle
   patterns on surfaces with cusps", arXiv:2504.09172 (v1), https://arxiv.org/abs/2504.09172.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Generalized Hyperbolic Horocycle Triangles of Type `(0, 0, δ)`

This module formalizes Sections 4.1 and 4.2 of Zhiwen Xiong and Xu Xu, *Generalized circle patterns
on surfaces with cusps* (`20250412.tex`, lines 685–829), covering
the single-triangle cosine and sine laws, the single-edge Jacobian symmetry and strict negative
definiteness, the strictly convex single-edge potential, and the boundary limit behaviors for
generalized hyperbolic triangles of type `(0, 0, δ)` with `δ ∈ {-1, 0, 1}`.

Given an angle parameter `θ` in the open admissible angle interval
`I_δ° = (0, π)` (for `δ = 1`) or `I_δ° = (0, +∞)` (for `δ ∈ {-1, 0}`) and prescribed generalized
edge lengths `r₁, r₂ ∈ ℝ` (with change of variables `uᵢ = -2 e^{-rᵢ} < 0`), the opposite
generalized edge length `l₁₂` and opposite generalized horocycle arc-length angles `β₁, β₂` decouple
explicitly via the positive scale factor `s(θ) = horoTriScale δ θ` (`cot(θ/2)`, `coth(θ/2)`, or
`θ⁻¹` for `δ = 1, -1, 0`, respectively):
`βᵢ = -(1 / 2) s(θ) uᵢ = s(θ) e^{-rᵢ}`.

## Main declarations

* `GeneralizedCirclePattern.horoTriScale`: the positive angle scale factor `s(θ)` equal to
  `Real.cot (θ / 2)` (`δ = 1`), `Real.cosh (θ / 2) / Real.sinh (θ / 2)` (`δ = -1`), and `θ⁻¹`
  otherwise (`δ = 0`), with positivity theorem `horoTriScale_pos`.
* `GeneralizedCirclePattern.horoTriLen`: the opposite generalized edge length `l₁₂(θ, r₁, r₂)` in a
  `(0, 0, δ)` generalized hyperbolic triangle.
* `GeneralizedCirclePattern.horoTriBetaLeftU`, `GeneralizedCirclePattern.horoTriBetaRightU`,
  `GeneralizedCirclePattern.horoTriBetaLeft`, `GeneralizedCirclePattern.horoTriBetaRight`: the
  generalized horocycle angles `β₁, β₂` in `u`-coordinates and `r`-coordinates, together with all
  cosine and sine laws `(13)–(21)`, positivity on `uᵢ < 0`, and `ContDiff ℝ ⊤` smoothness.
* `GeneralizedCirclePattern.horoTriJacobianU`, `GeneralizedCirclePattern.horoTriPotentialU`: the
  `2 × 2` diagonal Jacobian `∂(β₁, β₂)/∂(u₁, u₂)` and single-edge quadratic potential
  `ℰ_e(u₁, u₂) = (1/4) s(θ) (u₁² + u₂²)`, with symmetry, `HasFDerivAt`, strict negative
  definiteness, gradient identity `∇ℰ_e = (-β₁, -β₂)`, and strict convexity on `ℝ²` and `(-∞, 0)²`.
* `GeneralizedCirclePattern.tendsto_horoTriBetaLeftU_atBot`,
  `GeneralizedCirclePattern.tendsto_horoTriBetaRightU_atBot`,
  `GeneralizedCirclePattern.tendsto_horoTriBetaLeftU_nhds_zero`,
  `GeneralizedCirclePattern.tendsto_horoTriBetaRightU_nhds_zero`: boundary limit behaviors as
  `uᵢ → -∞` and `uᵢ → 0`.
* Concrete numerical witnesses for `δ = 1`, `δ = -1`, and `δ = 0`.

## Source correspondence

* `20250412.tex`:
  - `\label{001}` (Section 4.1, single-triangle cosine and sine laws `(13)–(20)`):
    - `\label{001beta1}`: `horoTriBetaLeft_sq_one`, `horoTriBetaRight_sq_one`.
    - `\label{001chl12}`: `exp_horoTriLen_one`.
    - `\label{001shl12}`: `exp_horoTriLen_one_eq_div_betaLeft`,
      `exp_horoTriLen_one_eq_div_betaRight`, `horoTri_sine_law_one`.
    - `\label{00-1beta1}`: `horoTriBetaLeft_sq_neg_one`, `horoTriBetaRight_sq_neg_one`.
    - `\label{00-1chl12}`: `exp_horoTriLen_neg_one`.
    - `\label{00-1shl12}`: `exp_horoTriLen_neg_one_eq_div_betaLeft`,
      `exp_horoTriLen_neg_one_eq_div_betaRight`, `horoTri_sine_law_neg_one`.
    - `\label{000beta1}`: `horoTriBetaLeft_sq_zero`, `horoTriBetaRight_sq_zero`.
    - `\label{000shl12}`: `exp_horoTriLen_zero`, `exp_horoTriLen_zero_eq_div_betaLeft`,
      `exp_horoTriLen_zero_eq_div_betaRight`, `horoTri_sine_law_zero`.
  - `\label{Lem: matrix negative 1}` (Lemma 4.1, single-edge part and potential `ℰ_e`):
    `horoTriJacobianU`, `isSymm_horoTriJacobianU`, `hasFDerivAt_horoTriBetaPairU`,
    `dotProduct_mulVec_horoTriJacobianU_neg`, `horoTriPotentialU`, `hasFDerivAt_horoTriPotentialU`,
    `strictConvexOn_univ_horoTriPotentialU`, `strictConvexOn_horoTriPotentialU`.
  - `\label{limit 1}` and `\label{equ:betai}` (Lemma 4.2, explicit `(0, 0, δ)` angle formula `(21)`
    and boundary limits):
    `horoTriBetaLeftU_def`, `horoTriBetaRightU_def`, `horoTriBetaLeft_eq_scale_mul_exp`,
    `horoTriBetaRight_eq_scale_mul_exp`, `tendsto_horoTriBetaLeftU_atBot`,
    `tendsto_horoTriBetaRightU_atBot`, `tendsto_horoTriBetaLeftU_nhds_zero`,
    `tendsto_horoTriBetaRightU_nhds_zero`, `tendsto_horoTriBetaLeftU_nhdsWithin_zero`,
    `tendsto_horoTriBetaRightU_nhdsWithin_zero`.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2504_09172

namespace GeneralizedCirclePattern

/-! ### 1. Angle Scale Factor `s(θ)` and Opposite Generalized Edge Length `l₁₂` -/

/-- The angle scale factor `s(θ)` for a `(0, 0, δ)` generalized hyperbolic triangle:
`cot(θ / 2)` for `δ = 1`, `coth(θ / 2) = cosh(θ / 2) / sinh(θ / 2)` for `δ = -1`, and `θ⁻¹`
otherwise (including `δ = 0`). -/
noncomputable def horoTriScale (δ : ℤ) (θ : ℝ) : ℝ :=
  if δ = 1 then Real.cot (θ / 2)
  else if δ = -1 then Real.cosh (θ / 2) / Real.sinh (θ / 2)
  else θ⁻¹

lemma horoTriScale_def (δ : ℤ) (θ : ℝ) :
    horoTriScale δ θ =
      if δ = 1 then Real.cot (θ / 2)
      else if δ = -1 then Real.cosh (θ / 2) / Real.sinh (θ / 2)
      else θ⁻¹ :=
  rfl

@[simp, grind =]
lemma horoTriScale_one (θ : ℝ) : horoTriScale 1 θ = Real.cot (θ / 2) := by
  simp [horoTriScale]

@[simp, grind =]
lemma horoTriScale_neg_one (θ : ℝ) :
    horoTriScale (-1) θ = Real.cosh (θ / 2) / Real.sinh (θ / 2) := by
  simp [horoTriScale]

@[simp, grind =]
lemma horoTriScale_zero (θ : ℝ) : horoTriScale 0 θ = θ⁻¹ := by
  simp [horoTriScale]

/-- For `δ ∉ {-1, 1}`, `horoTriScale δ θ` equals `θ⁻¹`. -/
lemma horoTriScale_of_ne {δ : ℤ} (h₁ : δ ≠ 1) (h₂ : δ ≠ -1) (θ : ℝ) :
    horoTriScale δ θ = θ⁻¹ := by
  simp [horoTriScale, h₁, h₂]

private lemma sin_half_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < Real.sin (θ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith [hθ.2, Real.pi_pos])

private lemma cos_half_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < Real.cos (θ / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩

private lemma sinh_half_pos_of_pos {θ : ℝ} (hθ : 0 < θ) :
    0 < Real.sinh (θ / 2) :=
  Real.sinh_pos_iff.mpr (half_pos hθ)

/-- For `δ = 1` and `θ ∈ (0, π)`, the scale factor `horoTriScale 1 θ = cot(θ / 2)` is strictly
positive. -/
theorem horoTriScale_one_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < horoTriScale 1 θ := by
  rw [horoTriScale_one, Real.cot_eq_cos_div_sin]
  exact div_pos (cos_half_pos_of_mem_Ioo hθ) (sin_half_pos_of_mem_Ioo hθ)

/-- For `δ = -1` and `0 < θ`, the scale factor `horoTriScale (-1) θ = coth(θ / 2)` is strictly
positive. -/
theorem horoTriScale_neg_one_pos {θ : ℝ} (hθ : 0 < θ) :
    0 < horoTriScale (-1) θ := by
  rw [horoTriScale_neg_one]
  exact div_pos (Real.cosh_pos _) (sinh_half_pos_of_pos hθ)

/-- For `δ = 0` and `0 < θ`, the scale factor `horoTriScale 0 θ = θ⁻¹` is strictly positive. -/
theorem horoTriScale_zero_pos {θ : ℝ} (hθ : 0 < θ) :
    0 < horoTriScale 0 θ := by
  rw [horoTriScale_zero]
  exact inv_pos.mpr hθ

/-- Positivity of `horoTriScale δ θ` across the entire open angle domain `θ ∈ I_δ°`, expressed as
`if δ = 1 then θ ∈ Set.Ioo 0 Real.pi else 0 < θ` (equivalently
`(δ = 1 ∧ θ ∈ Set.Ioo 0 Real.pi) ∨ (δ ≠ 1 ∧ 0 < θ)`). -/
theorem horoTriScale_pos {δ : ℤ} {θ : ℝ}
    (hθ : (δ = 1 ∧ θ ∈ Set.Ioo 0 Real.pi) ∨ (δ ≠ 1 ∧ 0 < θ)) :
    0 < horoTriScale δ θ := by
  rcases hθ with ⟨rfl, hθ₁⟩ | ⟨hδ₁, hθ₀⟩
  · exact horoTriScale_one_pos hθ₁
  · by_cases hδ₂ : δ = -1
    · subst hδ₂
      exact horoTriScale_neg_one_pos hθ₀
    · rw [horoTriScale_of_ne hδ₁ hδ₂]
      exact inv_pos.mpr hθ₀

/-- Convenience form of `horoTriScale_pos` using `if δ = 1 then θ ∈ Set.Ioo 0 Real.pi else 0 < θ`.
-/
theorem horoTriScale_pos_of_ite {δ : ℤ} {θ : ℝ}
    (hθ : if δ = 1 then θ ∈ Set.Ioo 0 Real.pi else 0 < θ) :
    0 < horoTriScale δ θ := by
  by_cases hδ : δ = 1
  · subst hδ
    simp only [↓reduceIte] at hθ
    exact horoTriScale_pos (Or.inl ⟨rfl, hθ⟩)
  · simp only [hδ, ↓reduceIte] at hθ
    exact horoTriScale_pos (Or.inr ⟨hδ, hθ⟩)

/-- The opposite generalized edge length `l₁₂` in a `(0, 0, δ)` generalized hyperbolic triangle
with prescribed angle parameter `θ` and adjacent generalized edge lengths `r₁, r₂ ∈ ℝ`:
- `r₁ + r₂ + 2 log(sin(θ / 2))` for `δ = 1`,
- `r₁ + r₂ + 2 log(sinh(θ / 2))` for `δ = -1`,
- `r₁ + r₂ + 2 log θ` otherwise (`δ = 0`). -/
noncomputable def horoTriLen (δ : ℤ) (θ r₁ r₂ : ℝ) : ℝ :=
  if δ = 1 then r₁ + r₂ + 2 * Real.log (Real.sin (θ / 2))
  else if δ = -1 then r₁ + r₂ + 2 * Real.log (Real.sinh (θ / 2))
  else r₁ + r₂ + 2 * Real.log θ

lemma horoTriLen_def (δ : ℤ) (θ r₁ r₂ : ℝ) :
    horoTriLen δ θ r₁ r₂ =
      if δ = 1 then r₁ + r₂ + 2 * Real.log (Real.sin (θ / 2))
      else if δ = -1 then r₁ + r₂ + 2 * Real.log (Real.sinh (θ / 2))
      else r₁ + r₂ + 2 * Real.log θ :=
  rfl

@[simp, grind =]
lemma horoTriLen_one (θ r₁ r₂ : ℝ) :
    horoTriLen 1 θ r₁ r₂ = r₁ + r₂ + 2 * Real.log (Real.sin (θ / 2)) := by
  simp [horoTriLen]

@[simp, grind =]
lemma horoTriLen_neg_one (θ r₁ r₂ : ℝ) :
    horoTriLen (-1) θ r₁ r₂ = r₁ + r₂ + 2 * Real.log (Real.sinh (θ / 2)) := by
  simp [horoTriLen]

@[simp, grind =]
lemma horoTriLen_zero (θ r₁ r₂ : ℝ) :
    horoTriLen 0 θ r₁ r₂ = r₁ + r₂ + 2 * Real.log θ := by
  simp [horoTriLen]

/-- Symmetry of the opposite generalized edge length `horoTriLen δ θ r₁ r₂` in `(r₁, r₂)`. -/
lemma horoTriLen_comm (δ : ℤ) (θ r₁ r₂ : ℝ) :
    horoTriLen δ θ r₁ r₂ = horoTriLen δ θ r₂ r₁ := by
  simp only [horoTriLen, add_comm r₁ r₂]

/-! ### 2. Opposite Horocycle Angles `β₁, β₂` and Cosine/Sine Laws `(7)–(15)` -/

/-- The generalized horocycle angle `β₁ = -(1 / 2) s(θ) u₁` opposite `r₂` in a `(0, 0, δ)`
generalized hyperbolic triangle in the transformed coordinate `u₁ = -2 e^{-r₁}`. -/
noncomputable def horoTriBetaLeftU (δ : ℤ) (θ u₁ : ℝ) : ℝ :=
  -(1 / 2) * horoTriScale δ θ * u₁

/-- The generalized horocycle angle `β₂ = -(1 / 2) s(θ) u₂` opposite `r₁` in a `(0, 0, δ)`
generalized hyperbolic triangle in the transformed coordinate `u₂ = -2 e^{-r₂}`. -/
noncomputable def horoTriBetaRightU (δ : ℤ) (θ u₂ : ℝ) : ℝ :=
  -(1 / 2) * horoTriScale δ θ * u₂

/-- The generalized horocycle angle `β₁` opposite `r₂` in a `(0, 0, δ)` generalized hyperbolic
triangle in terms of the generalized edge length `r₁`, defined via `u₁ = -2 e^{-r₁}`. -/
noncomputable def horoTriBetaLeft (δ : ℤ) (θ r₁ : ℝ) : ℝ :=
  horoTriBetaLeftU δ θ (-2 * Real.exp (-r₁))

/-- The generalized horocycle angle `β₂` opposite `r₁` in a `(0, 0, δ)` generalized hyperbolic
triangle in terms of the generalized edge length `r₂`, defined via `u₂ = -2 e^{-r₂}`. -/
noncomputable def horoTriBetaRight (δ : ℤ) (θ r₂ : ℝ) : ℝ :=
  horoTriBetaRightU δ θ (-2 * Real.exp (-r₂))

/-- Explicit decoupled linear formula `β₁ = -(1 / 2) s(θ) u₁` in a `(0, 0, δ)` triangle. -/
lemma horoTriBetaLeftU_def (δ : ℤ) (θ u₁ : ℝ) :
    horoTriBetaLeftU δ θ u₁ = -(1 / 2) * horoTriScale δ θ * u₁ :=
  rfl

/-- Explicit decoupled linear formula `β₂ = -(1 / 2) s(θ) u₂` in a `(0, 0, δ)` triangle. -/
lemma horoTriBetaRightU_def (δ : ℤ) (θ u₂ : ℝ) :
    horoTriBetaRightU δ θ u₂ = -(1 / 2) * horoTriScale δ θ * u₂ :=
  rfl

lemma horoTriBetaLeft_def (δ : ℤ) (θ r₁ : ℝ) :
    horoTriBetaLeft δ θ r₁ = horoTriBetaLeftU δ θ (-2 * Real.exp (-r₁)) :=
  rfl

lemma horoTriBetaRight_def (δ : ℤ) (θ r₂ : ℝ) :
    horoTriBetaRight δ θ r₂ = horoTriBetaRightU δ θ (-2 * Real.exp (-r₂)) :=
  rfl

/-- Left and right `(0, 0, δ)` horocycle angle formulas coincide at equal conformal coordinates. -/
lemma horoTriBetaRightU_eq_leftU (δ : ℤ) (θ u : ℝ) :
    horoTriBetaRightU δ θ u = horoTriBetaLeftU δ θ u :=
  rfl

@[simp, grind =]
lemma horoTriBetaLeftU_zero_right (δ : ℤ) (θ : ℝ) :
    horoTriBetaLeftU δ θ 0 = 0 := by
  simp [horoTriBetaLeftU]

@[simp, grind =]
lemma horoTriBetaRightU_zero_right (δ : ℤ) (θ : ℝ) :
    horoTriBetaRightU δ θ 0 = 0 := by
  simp [horoTriBetaRightU]

/-- Explicit `r`-coordinate formula `β₁ = s(θ) e^{-r₁}` in a `(0, 0, δ)` triangle. -/
@[simp, grind =]
theorem horoTriBetaLeft_eq_scale_mul_exp (δ : ℤ) (θ r₁ : ℝ) :
    horoTriBetaLeft δ θ r₁ = horoTriScale δ θ * Real.exp (-r₁) := by
  simp only [horoTriBetaLeft, horoTriBetaLeftU]
  ring

/-- Explicit `r`-coordinate formula `β₂ = s(θ) e^{-r₂}` in a `(0, 0, δ)` triangle. -/
@[simp, grind =]
theorem horoTriBetaRight_eq_scale_mul_exp (δ : ℤ) (θ r₂ : ℝ) :
    horoTriBetaRight δ θ r₂ = horoTriScale δ θ * Real.exp (-r₂) := by
  simp only [horoTriBetaRight, horoTriBetaRightU]
  ring

/-- Strict positivity of `horoTriBetaLeftU δ θ u₁` for `u₁ < 0` and valid angle `θ ∈ I_δ°`. -/
theorem horoTriBetaLeftU_pos {δ : ℤ} {θ u₁ : ℝ}
    (hθ : if δ = 1 then θ ∈ Set.Ioo 0 Real.pi else 0 < θ) (hu₁ : u₁ < 0) :
    0 < horoTriBetaLeftU δ θ u₁ := by
  have hs : 0 < horoTriScale δ θ := horoTriScale_pos_of_ite hθ
  rw [horoTriBetaLeftU_def]
  nlinarith

/-- Strict positivity of `horoTriBetaRightU δ θ u₂` for `u₂ < 0` and valid angle `θ ∈ I_δ°`. -/
theorem horoTriBetaRightU_pos {δ : ℤ} {θ u₂ : ℝ}
    (hθ : if δ = 1 then θ ∈ Set.Ioo 0 Real.pi else 0 < θ) (hu₂ : u₂ < 0) :
    0 < horoTriBetaRightU δ θ u₂ :=
  horoTriBetaLeftU_pos hθ hu₂

/-- Strict positivity of `horoTriBetaLeft δ θ r₁` for any `r₁ ∈ ℝ` and valid angle `θ ∈ I_δ°`. -/
theorem horoTriBetaLeft_pos {δ : ℤ} {θ : ℝ}
    (hθ : if δ = 1 then θ ∈ Set.Ioo 0 Real.pi else 0 < θ) (r₁ : ℝ) :
    0 < horoTriBetaLeft δ θ r₁ :=
  horoTriBetaLeftU_pos hθ (by linarith [Real.exp_pos (-r₁)])

/-- Strict positivity of `horoTriBetaRight δ θ r₂` for any `r₂ ∈ ℝ` and valid angle `θ ∈ I_δ°`. -/
theorem horoTriBetaRight_pos {δ : ℤ} {θ : ℝ}
    (hθ : if δ = 1 then θ ∈ Set.Ioo 0 Real.pi else 0 < θ) (r₂ : ℝ) :
    0 < horoTriBetaRight δ θ r₂ :=
  horoTriBetaRightU_pos hθ (by linarith [Real.exp_pos (-r₂)])

/-- Smoothness (`C^∞`) of `u₁ ↦ horoTriBetaLeftU δ θ u₁` on `ℝ`. -/
theorem contDiff_horoTriBetaLeftU (δ : ℤ) (θ : ℝ) :
    ContDiff ℝ ⊤ (horoTriBetaLeftU δ θ) := by
  unfold horoTriBetaLeftU
  exact contDiff_const.mul contDiff_id

/-- Smoothness (`C^∞`) of `u₂ ↦ horoTriBetaRightU δ θ u₂` on `ℝ`. -/
theorem contDiff_horoTriBetaRightU (δ : ℤ) (θ : ℝ) :
    ContDiff ℝ ⊤ (horoTriBetaRightU δ θ) :=
  contDiff_horoTriBetaLeftU δ θ

/-- Smoothness (`C^∞`) of `r₁ ↦ horoTriBetaLeft δ θ r₁` on `ℝ`. -/
theorem contDiff_horoTriBetaLeft (δ : ℤ) (θ : ℝ) :
    ContDiff ℝ ⊤ (horoTriBetaLeft δ θ) := by
  have h : horoTriBetaLeft δ θ = fun r₁ ↦ horoTriScale δ θ * Real.exp (-r₁) := by
    ext r₁; exact horoTriBetaLeft_eq_scale_mul_exp δ θ r₁
  rw [h]
  exact contDiff_const.mul (Real.contDiff_exp.comp contDiff_id.neg)

/-- Smoothness (`C^∞`) of `r₂ ↦ horoTriBetaRight δ θ r₂` on `ℝ`. -/
theorem contDiff_horoTriBetaRight (δ : ℤ) (θ : ℝ) :
    ContDiff ℝ ⊤ (horoTriBetaRight δ θ) :=
  contDiff_horoTriBetaLeft δ θ

private lemma exp_add_two_mul_log {a x : ℝ} (hx : 0 < x) :
    Real.exp (a + 2 * Real.log x) = Real.exp a * x ^ 2 := by
  have h2 : (2 : ℝ) * Real.log x = Real.log x + Real.log x := two_mul (Real.log x)
  rw [Real.exp_add, h2, Real.exp_add, Real.exp_log hx, sq]

private lemma sin_eq_two_sin_half_cos_half (θ : ℝ) :
    Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
  conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
  exact Real.sin_two_mul (θ / 2)

private lemma sinh_eq_two_sinh_half_cosh_half (θ : ℝ) :
    Real.sinh θ = 2 * Real.sinh (θ / 2) * Real.cosh (θ / 2) := by
  conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
  exact Real.sinh_two_mul (θ / 2)

/-- Cosine law `e^{l₁₂} = e^{r₁ + r₂} sin²(θ / 2)` for a `(0, 0, 1)` generalized hyperbolic
triangle with `θ ∈ (0, π)`. -/
theorem exp_horoTriLen_one {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (r₁ r₂ : ℝ) :
    Real.exp (horoTriLen 1 θ r₁ r₂) = Real.exp (r₁ + r₂) * Real.sin (θ / 2) ^ 2 := by
  rw [horoTriLen_one]
  exact exp_add_two_mul_log (sin_half_pos_of_mem_Ioo hθ)

/-- Cosine law `β₁² = (e^{r₂} - e^{l₁₂ - r₁}) / e^{r₁ + l₁₂}` for a `(0, 0, 1)` generalized
hyperbolic triangle with `θ ∈ (0, π)`. -/
theorem horoTriBetaLeft_sq_one {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (r₁ r₂ : ℝ) :
    horoTriBetaLeft 1 θ r₁ ^ 2 =
      (Real.exp r₂ - Real.exp (horoTriLen 1 θ r₁ r₂ - r₁)) /
        Real.exp (r₁ + horoTriLen 1 θ r₁ r₂) := by
  have hs : Real.sin (θ / 2) ≠ 0 := (sin_half_pos_of_mem_Ioo hθ).ne'
  have hr₁ : Real.exp r₁ ≠ 0 := (Real.exp_pos r₁).ne'
  have hr₂ : Real.exp r₂ ≠ 0 := (Real.exp_pos r₂).ne'
  have hcos : Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 := Real.cos_sq' (θ / 2)
  rw [horoTriBetaLeft_eq_scale_mul_exp, horoTriScale_one, Real.cot_eq_cos_div_sin,
    Real.exp_neg, Real.exp_sub, Real.exp_add (x := r₁), exp_horoTriLen_one hθ, Real.exp_add]
  field_simp
  rw [hcos]

/-- Cosine law `β₂² = (e^{r₁} - e^{l₁₂ - r₂}) / e^{r₂ + l₁₂}` for a `(0, 0, 1)` generalized
hyperbolic triangle with `θ ∈ (0, π)`. -/
theorem horoTriBetaRight_sq_one {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (r₁ r₂ : ℝ) :
    horoTriBetaRight 1 θ r₂ ^ 2 =
      (Real.exp r₁ - Real.exp (horoTriLen 1 θ r₁ r₂ - r₂)) /
        Real.exp (r₂ + horoTriLen 1 θ r₁ r₂) := by
  rw [horoTriLen_comm 1 θ r₁ r₂]
  exact horoTriBetaLeft_sq_one hθ r₂ r₁

/-- First sine law `e^{l₁₂} = (e^{r₂} sin θ) / (2 β₁)` for a `(0, 0, 1)` generalized hyperbolic
triangle with `θ ∈ (0, π)`. -/
theorem exp_horoTriLen_one_eq_div_betaLeft {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (r₁ r₂ : ℝ) :
    Real.exp (horoTriLen 1 θ r₁ r₂) =
      Real.exp r₂ * Real.sin θ / (2 * horoTriBetaLeft 1 θ r₁) := by
  have hs : Real.sin (θ / 2) ≠ 0 := (sin_half_pos_of_mem_Ioo hθ).ne'
  have hc : Real.cos (θ / 2) ≠ 0 := (cos_half_pos_of_mem_Ioo hθ).ne'
  have hr₁ : Real.exp r₁ ≠ 0 := (Real.exp_pos r₁).ne'
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) :=
    sin_eq_two_sin_half_cos_half θ
  rw [exp_horoTriLen_one hθ, Real.exp_add, hsin,
    horoTriBetaLeft_eq_scale_mul_exp, horoTriScale_one, Real.cot_eq_cos_div_sin, Real.exp_neg]
  field_simp

/-- Second sine law `e^{l₁₂} = (e^{r₁} sin θ) / (2 β₂)` for a `(0, 0, 1)` generalized hyperbolic
triangle with `θ ∈ (0, π)`. -/
theorem exp_horoTriLen_one_eq_div_betaRight {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (r₁ r₂ : ℝ) :
    Real.exp (horoTriLen 1 θ r₁ r₂) =
      Real.exp r₁ * Real.sin θ / (2 * horoTriBetaRight 1 θ r₂) := by
  rw [horoTriLen_comm 1 θ r₁ r₂]
  exact exp_horoTriLen_one_eq_div_betaLeft hθ r₂ r₁

/-- Combined sine law `(e^{r₂} sin θ) / (2 β₁) = (e^{r₁} sin θ) / (2 β₂)` for `(0, 0, 1)`. -/
theorem horoTri_sine_law_one {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (r₁ r₂ : ℝ) :
    Real.exp r₂ * Real.sin θ / (2 * horoTriBetaLeft 1 θ r₁) =
      Real.exp r₁ * Real.sin θ / (2 * horoTriBetaRight 1 θ r₂) := by
  rw [← exp_horoTriLen_one_eq_div_betaLeft hθ, ← exp_horoTriLen_one_eq_div_betaRight hθ]

/-- Cosine law `e^{l₁₂} = e^{r₁ + r₂} sinh²(θ / 2)` for a `(0, 0, -1)` generalized hyperbolic
triangle with `0 < θ`. -/
theorem exp_horoTriLen_neg_one {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    Real.exp (horoTriLen (-1) θ r₁ r₂) = Real.exp (r₁ + r₂) * Real.sinh (θ / 2) ^ 2 := by
  rw [horoTriLen_neg_one]
  exact exp_add_two_mul_log (sinh_half_pos_of_pos hθ)

/-- Cosine law `β₁² = (e^{r₂} + e^{l₁₂ - r₁}) / e^{r₁ + l₁₂}` for a `(0, 0, -1)` generalized
hyperbolic triangle with `0 < θ`. -/
theorem horoTriBetaLeft_sq_neg_one {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    horoTriBetaLeft (-1) θ r₁ ^ 2 =
      (Real.exp r₂ + Real.exp (horoTriLen (-1) θ r₁ r₂ - r₁)) /
        Real.exp (r₁ + horoTriLen (-1) θ r₁ r₂) := by
  have hs : Real.sinh (θ / 2) ≠ 0 := (sinh_half_pos_of_pos hθ).ne'
  have hr₁ : Real.exp r₁ ≠ 0 := (Real.exp_pos r₁).ne'
  have hr₂ : Real.exp r₂ ≠ 0 := (Real.exp_pos r₂).ne'
  have hcosh : Real.cosh (θ / 2) ^ 2 = Real.sinh (θ / 2) ^ 2 + 1 := Real.cosh_sq (θ / 2)
  rw [horoTriBetaLeft_eq_scale_mul_exp, horoTriScale_neg_one,
    Real.exp_neg, Real.exp_sub, Real.exp_add (x := r₁), exp_horoTriLen_neg_one hθ, Real.exp_add]
  field_simp
  rw [hcosh]
  ring

/-- Cosine law `β₂² = (e^{r₁} + e^{l₁₂ - r₂}) / e^{r₂ + l₁₂}` for a `(0, 0, -1)` generalized
hyperbolic triangle with `0 < θ`. -/
theorem horoTriBetaRight_sq_neg_one {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    horoTriBetaRight (-1) θ r₂ ^ 2 =
      (Real.exp r₁ + Real.exp (horoTriLen (-1) θ r₁ r₂ - r₂)) /
        Real.exp (r₂ + horoTriLen (-1) θ r₁ r₂) := by
  rw [horoTriLen_comm (-1) θ r₁ r₂]
  exact horoTriBetaLeft_sq_neg_one hθ r₂ r₁

/-- First sine law `e^{l₁₂} = (e^{r₂} sinh θ) / (2 β₁)` for a `(0, 0, -1)` generalized hyperbolic
triangle with `0 < θ`. -/
theorem exp_horoTriLen_neg_one_eq_div_betaLeft {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    Real.exp (horoTriLen (-1) θ r₁ r₂) =
      Real.exp r₂ * Real.sinh θ / (2 * horoTriBetaLeft (-1) θ r₁) := by
  have hs : Real.sinh (θ / 2) ≠ 0 := (sinh_half_pos_of_pos hθ).ne'
  have hc : Real.cosh (θ / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hr₁ : Real.exp r₁ ≠ 0 := (Real.exp_pos r₁).ne'
  have hsh : Real.sinh θ = 2 * Real.sinh (θ / 2) * Real.cosh (θ / 2) :=
    sinh_eq_two_sinh_half_cosh_half θ
  rw [exp_horoTriLen_neg_one hθ, Real.exp_add, hsh,
    horoTriBetaLeft_eq_scale_mul_exp, horoTriScale_neg_one, Real.exp_neg]
  field_simp

/-- Second sine law `e^{l₁₂} = (e^{r₁} sinh θ) / (2 β₂)` for a `(0, 0, -1)` generalized hyperbolic
triangle with `0 < θ`. -/
theorem exp_horoTriLen_neg_one_eq_div_betaRight {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    Real.exp (horoTriLen (-1) θ r₁ r₂) =
      Real.exp r₁ * Real.sinh θ / (2 * horoTriBetaRight (-1) θ r₂) := by
  rw [horoTriLen_comm (-1) θ r₁ r₂]
  exact exp_horoTriLen_neg_one_eq_div_betaLeft hθ r₂ r₁

/-- Combined sine law `(e^{r₂} sinh θ) / (2 β₁) = (e^{r₁} sinh θ) / (2 β₂)` for `(0, 0, -1)`. -/
theorem horoTri_sine_law_neg_one {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    Real.exp r₂ * Real.sinh θ / (2 * horoTriBetaLeft (-1) θ r₁) =
      Real.exp r₁ * Real.sinh θ / (2 * horoTriBetaRight (-1) θ r₂) := by
  rw [← exp_horoTriLen_neg_one_eq_div_betaLeft hθ, ← exp_horoTriLen_neg_one_eq_div_betaRight hθ]

/-- Exponential edge-length law `e^{l₁₂} = e^{r₁ + r₂} θ²` for a `(0, 0, 0)` generalized
hyperbolic triangle with `0 < θ`. -/
theorem exp_horoTriLen_zero {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    Real.exp (horoTriLen 0 θ r₁ r₂) = Real.exp (r₁ + r₂) * θ ^ 2 := by
  rw [horoTriLen_zero]
  exact exp_add_two_mul_log hθ

/-- Cosine law `β₁² = e^{r₂ - r₁ - l₁₂}` for a `(0, 0, 0)` generalized hyperbolic triangle with
`0 < θ`. -/
theorem horoTriBetaLeft_sq_zero {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    horoTriBetaLeft 0 θ r₁ ^ 2 = Real.exp (r₂ - r₁ - horoTriLen 0 θ r₁ r₂) := by
  have hθ0 : θ ≠ 0 := hθ.ne'
  have hr₁ : Real.exp r₁ ≠ 0 := (Real.exp_pos r₁).ne'
  have hr₂ : Real.exp r₂ ≠ 0 := (Real.exp_pos r₂).ne'
  rw [horoTriBetaLeft_eq_scale_mul_exp, horoTriScale_zero, Real.exp_neg,
    Real.exp_sub, Real.exp_sub, exp_horoTriLen_zero hθ, Real.exp_add]
  field_simp

/-- Cosine law `β₂² = e^{r₁ - r₂ - l₁₂}` for a `(0, 0, 0)` generalized hyperbolic triangle with
`0 < θ`. -/
theorem horoTriBetaRight_sq_zero {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    horoTriBetaRight 0 θ r₂ ^ 2 = Real.exp (r₁ - r₂ - horoTriLen 0 θ r₁ r₂) := by
  rw [horoTriLen_comm 0 θ r₁ r₂]
  exact horoTriBetaLeft_sq_zero hθ r₂ r₁

/-- First sine law `e^{l₁₂} = (θ e^{r₂}) / β₁` for a `(0, 0, 0)` generalized hyperbolic triangle
with `0 < θ`. -/
theorem exp_horoTriLen_zero_eq_div_betaLeft {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    Real.exp (horoTriLen 0 θ r₁ r₂) = θ * Real.exp r₂ / horoTriBetaLeft 0 θ r₁ := by
  have hθ0 : θ ≠ 0 := hθ.ne'
  have hr₁ : Real.exp r₁ ≠ 0 := (Real.exp_pos r₁).ne'
  rw [exp_horoTriLen_zero hθ, Real.exp_add, horoTriBetaLeft_eq_scale_mul_exp,
    horoTriScale_zero, Real.exp_neg]
  field_simp

/-- Second sine law `e^{l₁₂} = (θ e^{r₁}) / β₂` for a `(0, 0, 0)` generalized hyperbolic triangle
with `0 < θ`. -/
theorem exp_horoTriLen_zero_eq_div_betaRight {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    Real.exp (horoTriLen 0 θ r₁ r₂) = θ * Real.exp r₁ / horoTriBetaRight 0 θ r₂ := by
  rw [horoTriLen_comm 0 θ r₁ r₂]
  exact exp_horoTriLen_zero_eq_div_betaLeft hθ r₂ r₁

/-- Combined sine law `(θ e^{r₂}) / β₁ = (θ e^{r₁}) / β₂` for `(0, 0, 0)` with `0 < θ`. -/
theorem horoTri_sine_law_zero {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    θ * Real.exp r₂ / horoTriBetaLeft 0 θ r₁ = θ * Real.exp r₁ / horoTriBetaRight 0 θ r₂ := by
  rw [← exp_horoTriLen_zero_eq_div_betaLeft hθ, ← exp_horoTriLen_zero_eq_div_betaRight hθ]

/-! ### 3. Single-Edge Jacobian Negativity and Strictly Convex Potential (Lemma 4.1) -/

/-- The `2 × 2` Jacobian matrix `∂(β₁, β₂)/∂(u₁, u₂)` of a `(0, 0, δ)` generalized hyperbolic
triangle in `u`-coordinates, equal to the scalar diagonal matrix
`diag(-(1 / 2) s(θ), -(1 / 2) s(θ))`. -/
noncomputable def horoTriJacobianU (δ : ℤ) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun _ ↦ -(1 / 2) * horoTriScale δ θ

lemma horoTriJacobianU_def (δ : ℤ) (θ : ℝ) :
    horoTriJacobianU δ θ = Matrix.diagonal fun _ ↦ -(1 / 2) * horoTriScale δ θ :=
  rfl

@[simp, grind =]
lemma horoTriJacobianU_apply_same (δ : ℤ) (θ : ℝ) (i : Fin 2) :
    horoTriJacobianU δ θ i i = -(1 / 2) * horoTriScale δ θ := by
  simp [horoTriJacobianU]

@[simp, grind =]
lemma horoTriJacobianU_apply_of_ne (δ : ℤ) (θ : ℝ) {i j : Fin 2} (hij : i ≠ j) :
    horoTriJacobianU δ θ i j = 0 := by
  simp [horoTriJacobianU, hij]

/-- Symmetry of the single-edge Jacobian matrix `horoTriJacobianU δ θ`. -/
theorem isSymm_horoTriJacobianU (δ : ℤ) (θ : ℝ) :
    (horoTriJacobianU δ θ).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · simp [horoTriJacobianU, hij, Ne.symm hij]

/-- Explicit Fréchet derivative of the pair map
`p = (u₁, u₂) ↦ (horoTriBetaLeftU δ θ p.1, horoTriBetaRightU δ θ p.2)` on `ℝ × ℝ`, matching the
entries of `horoTriJacobianU δ θ`. -/
theorem hasFDerivAt_horoTriBetaPairU (δ : ℤ) (θ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ (horoTriBetaLeftU δ θ q.1, horoTriBetaRightU δ θ q.2))
      (((horoTriJacobianU δ θ 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((horoTriJacobianU δ θ 1 1) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  simp only [horoTriJacobianU_apply_same]
  have h₁ : HasFDerivAt (fun q : ℝ × ℝ ↦ horoTriBetaLeftU δ θ q.1)
      ((-(1 / 2) * horoTriScale δ θ) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    simpa [horoTriBetaLeftU, mul_assoc] using
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul (-(1 / 2) * horoTriScale δ θ)
  have h₂ : HasFDerivAt (fun q : ℝ × ℝ ↦ horoTriBetaRightU δ θ q.2)
      ((-(1 / 2) * horoTriScale δ θ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa [horoTriBetaRightU, mul_assoc] using
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (-(1 / 2) * horoTriScale δ θ)
  exact h₁.prodMk h₂

/-- Explicit quadratic form identity `vᵀ (horoTriJacobianU δ θ) v = -(1 / 2) s(θ) (v₀² + v₁²)`. -/
lemma dotProduct_mulVec_horoTriJacobianU (δ : ℤ) (θ : ℝ) (v : Fin 2 → ℝ) :
    dotProduct v ((horoTriJacobianU δ θ).mulVec v) =
      -(1 / 2) * horoTriScale δ θ * (v 0 ^ 2 + v 1 ^ 2) := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, horoTriJacobianU]
  ring

/-- Single-edge strict negative definiteness of `horoTriJacobianU δ θ` for every valid angle
`θ ∈ I_δ°`. -/
theorem dotProduct_mulVec_horoTriJacobianU_neg {δ : ℤ} {θ : ℝ}
    (hθ : if δ = 1 then θ ∈ Set.Ioo 0 Real.pi else 0 < θ)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    dotProduct v ((horoTriJacobianU δ θ).mulVec v) < 0 := by
  have hs : 0 < horoTriScale δ θ := horoTriScale_pos_of_ite hθ
  have hsum : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := by
        intro hv1
        apply hv
        ext i
        fin_cases i <;> assumption
      have hsq : 0 < v 1 ^ 2 := sq_pos_of_ne_zero hv1
      linarith [sq_nonneg (v 0)]
    · have hsq : 0 < v 0 ^ 2 := sq_pos_of_ne_zero hv0
      linarith [sq_nonneg (v 1)]
  rw [dotProduct_mulVec_horoTriJacobianU]
  nlinarith

/-- The explicit single-edge potential function
`ℰ_e(u₁, u₂) = ∫ (-β₁) du₁ + (-β₂) du₂ = (1 / 4) s(θ) (u₁² + u₂²)` for a `(0, 0, δ)` generalized
hyperbolic triangle. -/
noncomputable def horoTriPotentialU (δ : ℤ) (θ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 4) * horoTriScale δ θ * (p.1 ^ 2 + p.2 ^ 2)

lemma horoTriPotentialU_def (δ : ℤ) (θ : ℝ) (p : ℝ × ℝ) :
    horoTriPotentialU δ θ p = (1 / 4) * horoTriScale δ θ * (p.1 ^ 2 + p.2 ^ 2) :=
  rfl

@[simp, grind =]
lemma horoTriPotentialU_apply (δ : ℤ) (θ u₁ u₂ : ℝ) :
    horoTriPotentialU δ θ (u₁, u₂) = (1 / 4) * horoTriScale δ θ * (u₁ ^ 2 + u₂ ^ 2) :=
  rfl

@[simp, grind =]
lemma horoTriPotentialU_zero (δ : ℤ) (θ : ℝ) :
    horoTriPotentialU δ θ 0 = 0 := by
  simp [horoTriPotentialU]

/-- Fréchet derivative of `horoTriPotentialU δ θ` on `ℝ × ℝ`, showing `∇ℰ_e(u₁, u₂) = (-β₁, -β₂)`:
`dℰ_e(p) = -β₁(p.1) dp₁ - β₂(p.2) dp₂`. -/
theorem hasFDerivAt_horoTriPotentialU (δ : ℤ) (θ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (horoTriPotentialU δ θ)
      (-(horoTriBetaLeftU δ θ p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (horoTriBetaRightU δ θ p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p) |>.pow 2
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p) |>.pow 2
  have hraw := (hfst.add hsnd).const_mul ((1 / 4) * horoTriScale δ θ)
  refine hraw.congr_fderiv (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_)
  simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', horoTriBetaLeftU_def, horoTriBetaRightU_def, smul_eq_mul]
  ring

/-- Global strict convexity of `horoTriPotentialU δ θ` on `Set.univ` (`ℝ × ℝ`) whenever
`θ ∈ I_δ°`. -/
theorem strictConvexOn_univ_horoTriPotentialU {δ : ℤ} {θ : ℝ}
    (hθ : if δ = 1 then θ ∈ Set.Ioo 0 Real.pi else 0 < θ) :
    StrictConvexOn ℝ Set.univ (horoTriPotentialU δ θ) := by
  have hs : 0 < horoTriScale δ θ := horoTriScale_pos_of_ite hθ
  refine ⟨convex_univ, fun p _ q _ hpq a b ha hb hab ↦ ?_⟩
  simp only [horoTriPotentialU_def, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  have hdiff_pos : 0 < (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
      have hsq2 : 0 < (p.2 - q.2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h2)
      linarith [sq_nonneg (p.1 - q.1)]
    · have hsq1 : 0 < (p.1 - q.1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
      linarith [sq_nonneg (p.2 - q.2)]
  have hab_pos : 0 < a * b := mul_pos ha hb
  have hident :
      a * (1 / 4 * horoTriScale δ θ * (p.1 ^ 2 + p.2 ^ 2)) +
          b * (1 / 4 * horoTriScale δ θ * (q.1 ^ 2 + q.2 ^ 2)) -
        1 / 4 * horoTriScale δ θ * ((a * p.1 + b * q.1) ^ 2 + (a * p.2 + b * q.2) ^ 2) =
      1 / 4 * horoTriScale δ θ * (a * b * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)) := by
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    ring
  have hpos_gap :
      0 < 1 / 4 * horoTriScale δ θ * (a * b * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)) := by
    positivity
  linarith

/-- Strict convexity of `horoTriPotentialU δ θ` on the admissible negative quadrant
`U_e = {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0} = (-∞, 0)²` whenever `θ ∈ I_δ°`. -/
theorem strictConvexOn_horoTriPotentialU {δ : ℤ} {θ : ℝ}
    (hθ : if δ = 1 then θ ∈ Set.Ioo 0 Real.pi else 0 < θ) :
    StrictConvexOn ℝ {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0} (horoTriPotentialU δ θ) := by
  have hconv : Convex ℝ {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hp hq ⊢
    rcases lt_or_eq_of_le ha with ha_pos | rfl
    · constructor
      · have h1 : a * p.1 < 0 := mul_neg_of_pos_of_neg ha_pos hp.1
        have h2 : b * q.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hq.1.le
        linarith
      · have h1 : a * p.2 < 0 := mul_neg_of_pos_of_neg ha_pos hp.2
        have h2 : b * q.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hq.2.le
        linarith
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hq
  exact (strictConvexOn_univ_horoTriPotentialU hθ).subset (Set.subset_univ _) hconv

/-! ### 4. Boundary Limit Behaviors of Generalized Angles (Lemma 4.2) -/

/-- As `u₁ → -∞`, `horoTriBetaLeftU δ θ u₁ → +∞` whenever `θ ∈ I_δ°`. -/
theorem tendsto_horoTriBetaLeftU_atBot {δ : ℤ} {θ : ℝ}
    (hθ : if δ = 1 then θ ∈ Set.Ioo 0 Real.pi else 0 < θ) :
    Tendsto (horoTriBetaLeftU δ θ) atBot atTop := by
  have hc : 0 < (1 / 2) * horoTriScale δ θ := by
    have hs := horoTriScale_pos_of_ite hθ
    linarith
  have h_eq : horoTriBetaLeftU δ θ = fun u₁ ↦ ((1 / 2) * horoTriScale δ θ) * (-u₁) := by
    ext u₁
    simp only [horoTriBetaLeftU_def]
    ring
  rw [h_eq]
  exact Tendsto.const_mul_atTop hc tendsto_neg_atBot_atTop

/-- As `u₂ → -∞`, `horoTriBetaRightU δ θ u₂ → +∞` whenever `θ ∈ I_δ°`. -/
theorem tendsto_horoTriBetaRightU_atBot {δ : ℤ} {θ : ℝ}
    (hθ : if δ = 1 then θ ∈ Set.Ioo 0 Real.pi else 0 < θ) :
    Tendsto (horoTriBetaRightU δ θ) atBot atTop :=
  tendsto_horoTriBetaLeftU_atBot hθ

/-- Two-sided limit at `0` for `β₁`: as `u₁ → 0`, `horoTriBetaLeftU δ θ u₁ → 0`. -/
theorem tendsto_horoTriBetaLeftU_nhds_zero (δ : ℤ) (θ : ℝ) :
    Tendsto (horoTriBetaLeftU δ θ) (𝓝 0) (𝓝 0) := by
  simpa [horoTriBetaLeftU_zero_right] using
    (contDiff_horoTriBetaLeftU δ θ).continuous.tendsto 0

/-- Two-sided limit at `0` for `β₂`: as `u₂ → 0`, `horoTriBetaRightU δ θ u₂ → 0`. -/
theorem tendsto_horoTriBetaRightU_nhds_zero (δ : ℤ) (θ : ℝ) :
    Tendsto (horoTriBetaRightU δ θ) (𝓝 0) (𝓝 0) :=
  tendsto_horoTriBetaLeftU_nhds_zero δ θ

/-- Left-sided limit on `u₁ < 0` for `β₁`: as `u₁ → 0⁻`, `horoTriBetaLeftU δ θ u₁ → 0`. -/
theorem tendsto_horoTriBetaLeftU_nhdsWithin_zero (δ : ℤ) (θ : ℝ) :
    Tendsto (horoTriBetaLeftU δ θ) (𝓝[<] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds (tendsto_horoTriBetaLeftU_nhds_zero δ θ)

/-- Left-sided limit on `u₂ < 0` for `β₂`: as `u₂ → 0⁻`, `horoTriBetaRightU δ θ u₂ → 0`. -/
theorem tendsto_horoTriBetaRightU_nhdsWithin_zero (δ : ℤ) (θ : ℝ) :
    Tendsto (horoTriBetaRightU δ θ) (𝓝[<] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds (tendsto_horoTriBetaRightU_nhds_zero δ θ)

/-! ### 5. Concrete Numerical Witnesses for `δ = 1`, `δ = -1`, and `δ = 0` -/

/-- Concrete `(0, 0, 1)` witness at `θ = π / 2 ∈ (0, π)` and `u₁ = u₂ = -2`:
`s(π / 2) = cot(π / 4) = 1`, `β₁ = β₂ = 1`, `ℰ_e(-2, -2) = 2`, and the Jacobian quadratic form at
`(1, 0)` equals `-1 / 2 < 0`. -/
theorem horoTri_witness_one :
    Real.pi / 2 ∈ Set.Ioo 0 Real.pi ∧
      horoTriScale 1 (Real.pi / 2) = 1 ∧
      horoTriBetaLeftU 1 (Real.pi / 2) (-2) = 1 ∧
      horoTriPotentialU 1 (Real.pi / 2) (-2, -2) = 2 ∧
      dotProduct ![1, 0] ((horoTriJacobianU 1 (Real.pi / 2)).mulVec ![1, 0]) = -(1 / 2) := by
  have hmem : Real.pi / 2 ∈ Set.Ioo 0 Real.pi :=
    ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  have hscale : horoTriScale 1 (Real.pi / 2) = 1 := by
    rw [horoTriScale_one, show (Real.pi / 2) / 2 = Real.pi / 4 by ring,
      Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four, div_self]
    positivity
  refine ⟨hmem, hscale, ?_, ?_, ?_⟩
  · rw [horoTriBetaLeftU_def, hscale]; norm_num
  · rw [horoTriPotentialU_apply, hscale]; norm_num
  · rw [dotProduct_mulVec_horoTriJacobianU, hscale]; norm_num

/-- Concrete `(0, 0, -1)` witness at `θ = 2 > 0`, `u₁ = -2`, and `u₂ = -4`:
`s(2) = coth 1 > 1`, `1 < β₁ < β₂`, `0 < ℰ_e(-2, -4)`, and the Jacobian is strictly negative
definite along `(1, -1)`. -/
theorem horoTri_witness_neg_one :
    (0 : ℝ) < 2 ∧
      1 < horoTriScale (-1) 2 ∧
      1 < horoTriBetaLeftU (-1) 2 (-2) ∧
      horoTriBetaLeftU (-1) 2 (-2) < horoTriBetaRightU (-1) 2 (-4) ∧
      dotProduct ![1, -1] ((horoTriJacobianU (-1) 2).mulVec ![1, -1]) < 0 := by
  have hsinh : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have hlt : Real.sinh 1 < Real.cosh 1 := by
    have hsq : Real.cosh 1 ^ 2 = Real.sinh 1 ^ 2 + 1 := Real.cosh_sq 1
    nlinarith [Real.cosh_pos 1]
  have hscale : 1 < horoTriScale (-1) 2 := by
    rw [horoTriScale_neg_one, show (2 : ℝ) / 2 = 1 by norm_num]
    exact (one_lt_div hsinh).mpr hlt
  refine ⟨by norm_num, hscale, ?_, ?_, ?_⟩
  · rw [horoTriBetaLeftU_def]; linarith
  · rw [horoTriBetaLeftU_def, horoTriBetaRightU_def]; linarith
  · rw [dotProduct_mulVec_horoTriJacobianU]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

/-- Concrete `(0, 0, 0)` witness at `θ = 2 > 0` and `r₁ = r₂ = 0` (`u₁ = u₂ = -2`):
`s(2) = 1 / 2`, `β₁ = β₂ = 1 / 2`, `e^{l₁₂} = 4`, `ℰ_e(-2, -2) = 1`, and the Jacobian quadratic
form at `(2, 0)` equals `-1 < 0`. -/
theorem horoTri_witness_zero :
    horoTriScale 0 2 = 1 / 2 ∧
      horoTriBetaLeft 0 2 0 = 1 / 2 ∧
      Real.exp (horoTriLen 0 2 0 0) = 4 ∧
      horoTriPotentialU 0 2 (-2, -2) = 1 ∧
      dotProduct ![2, 0] ((horoTriJacobianU 0 2).mulVec ![2, 0]) = -1 := by
  have hscale : horoTriScale 0 2 = 1 / 2 := by
    rw [horoTriScale_zero]; norm_num
  refine ⟨hscale, ?_, ?_, ?_, ?_⟩
  · rw [horoTriBetaLeft_eq_scale_mul_exp, hscale]; norm_num
  · rw [exp_horoTriLen_zero (by norm_num)]; norm_num
  · rw [horoTriPotentialU_apply, hscale]; norm_num
  · rw [dotProduct_mulVec_horoTriJacobianU, hscale]; norm_num

/-- Non-vacuity separation witness on `(0, 0, δ)`: outside the admissible negative quadrant (at
`u₁ = 2 > 0`), `horoTriBetaLeftU 0 2 2 = -1 / 2 < 0` fails positivity, showing `u₁ < 0` is sharp
in `horoTriBetaLeftU_pos`. -/
theorem not_horoTriBetaLeftU_pos_of_pos_witness :
    ¬ 0 < horoTriBetaLeftU 0 2 2 := by
  rw [horoTriBetaLeftU_def, horoTriScale_zero]
  norm_num

end GeneralizedCirclePattern

end Papers.arxiv_2504_09172

