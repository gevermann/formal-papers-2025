module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Bakr, Smain Amari,
   "Group-Theoretical Origin of the Sectoral-Tesseral-Zonal Trichotomy in Spherical Harmonics",
   arXiv:2512.20119 (v1), https://arxiv.org/abs/2512.20119. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Harmonics
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Angular Momentum Algebra and Spherical Harmonic Ladder Bridge

Formalization of Section 2 of Mustafa Bakr and Smain Amari,
*Group-Theoretical Origin of the Sectoral-Tesseral-Zonal Trichotomy in Spherical Harmonics*
(`arXiv:2512.20119v1`).

## Main Definitions and Results

- Coordinate-space angular momentum operators `angularLz`, `angularLPlus`, `angularLMinus`,
  `angularLx`, `angularLy`, and the angular Laplacian (Casimir operator) `angularCasimir` on
  spherical coordinates `(θ, φ)` (polar angle `θ`, azimuth `φ`).
- Separable mode carrier `separableMode f m θ φ = f θ * exp (i * m * φ)` together with exact
  action formulas, $\mathfrak{so}(3)$ commutation relations, Casimir factorizations
  $\mathrm{L}^2 = L_- L_+ + L_z^2 + L_z = L_+ L_- + L_z^2 - L_z = L_x^2 + L_y^2 + L_z^2$, and
  commutation of $\mathrm{L}^2$ with $L_z, L_+, L_-$.
- Abstract $\mathfrak{so}(3) \leftrightarrow \mathfrak{sl}_2$ Lie algebra bridge
  `isSl2Triple_of_angularMomentum` connecting angular momentum endomorphisms to Mathlib's
  `IsSl2Triple`.
- Canonical bridge `sphericalHarmonicMode` to `SphericalHarmonic.sphericalHarmonic`, proving
  the exact ladder actions $L_\pm Y_\ell^m = \sqrt{\ell(\ell+1) - m(m\pm 1)}\, Y_\ell^{m\pm 1}$,
  highest/lowest-weight annihilation, and the Casimir eigenvalue
  $\mathrm{L}^2 Y_\ell^m = \ell(\ell+1) Y_\ell^m$.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_20119

open scoped Real

/-! ### Private Calculus Helpers -/

private lemma deriv_const_mul_complex (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    deriv (fun t ↦ c * f t) x = c * deriv f x := by
  by_cases hc : c = 0
  · subst hc
    simp
  · by_cases hf : DifferentiableAt ℝ f x
    · exact (hf.hasDerivAt.const_mul c).deriv
    · have hcf : ¬ DifferentiableAt ℝ (fun t ↦ c * f t) x := by
        intro h
        apply hf
        have h' := h.const_mul c⁻¹
        simpa [← mul_assoc, inv_mul_cancel₀ hc] using h'
      rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hcf, mul_zero]

private lemma deriv_mul_const_complex (f : ℝ → ℂ) (c : ℂ) (x : ℝ) :
    deriv (fun t ↦ f t * c) x = deriv f x * c := by
  simp [mul_comm, deriv_const_mul_complex]

private lemma hasDerivAt_exp_I_mul (m : ℝ) (φ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)))
      (Complex.I * (m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) φ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (m : ℂ) * (t : ℂ)) (Complex.I * (m : ℂ)) φ := by
    simpa using ((hasDerivAt_id φ).ofReal_comp).const_mul (Complex.I * (m : ℂ))
  simpa [mul_comm] using h1.cexp

private lemma deriv_exp_I_mul (m : ℝ) (φ : ℝ) :
    deriv (fun t : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))) φ =
      Complex.I * (m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) :=
  (hasDerivAt_exp_I_mul m φ).deriv

private lemma hasDerivAt_cot_ofReal {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    HasDerivAt (fun s : ℝ ↦ ((Real.cos s / Real.sin s : ℝ) : ℂ))
      (-((1 / Real.sin θ ^ 2 : ℝ) : ℂ)) θ := by
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hreal : HasDerivAt (fun s : ℝ ↦ Real.cos s / Real.sin s) (-(1 / Real.sin θ ^ 2)) θ := by
    refine ((Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) hsin).congr_deriv ?_
    have hpyth : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    field_simp
    nlinarith
  simpa using hreal.ofReal_comp

private lemma hasDerivAt_conj_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ (starRingEnd ℂ) (f t)) ((starRingEnd ℂ) f') x := by
  simpa [Function.comp_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hf

private lemma deriv_conj_comp (f : ℝ → ℂ) (x : ℝ) :
    deriv (fun t ↦ (starRingEnd ℂ) (f t)) x = (starRingEnd ℂ) (deriv f x) := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact (hasDerivAt_conj_comp hf.hasDerivAt).deriv
  · have hsf : ¬ DifferentiableAt ℝ (fun t ↦ (starRingEnd ℂ) (f t)) x := by
      intro h
      apply hf
      have h' := (hasDerivAt_conj_comp h.hasDerivAt).differentiableAt
      simpa using h'
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hsf, map_zero]

/-! ### Section 1: Differential Operators on Spherical Coordinates -/

/-- Azimuthal angular momentum operator $L_z = -i \partial_\phi$. -/
def angularLz (ψ : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  -Complex.I * deriv (fun t ↦ ψ θ t) φ

/-- Raising angular momentum operator
$L_+ = e^{i\phi}(\partial_\theta + i \cot\theta \, \partial_\phi)$. -/
def angularLPlus (ψ : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (φ : ℂ)) *
    (deriv (fun s ↦ ψ s φ) θ +
      Complex.I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * deriv (fun t ↦ ψ θ t) φ)

/-- Lowering angular momentum operator
$L_- = e^{-i\phi}(-\partial_\theta + i \cot\theta \, \partial_\phi)$. -/
def angularLMinus (ψ : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (φ : ℂ)) *
    (-deriv (fun s ↦ ψ s φ) θ +
      Complex.I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * deriv (fun t ↦ ψ θ t) φ)

/-- Cartesian $x$-component $L_x = (L_+ + L_-) / 2$. -/
def angularLx (ψ : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  (angularLPlus ψ θ φ + angularLMinus ψ θ φ) / 2

/-- Cartesian $y$-component $L_y = (L_+ - L_-) / (2i)$. -/
def angularLy (ψ : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  (angularLPlus ψ θ φ - angularLMinus ψ θ φ) / (2 * Complex.I)

/-- Angular Laplacian (Casimir operator)
$\mathrm{L}^2 = -\frac{1}{\sin\theta}\partial_\theta(\sin\theta\,\partial_\theta)
  - \frac{1}{\sin^2\theta}\partial_\phi^2$. -/
def angularCasimir (ψ : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  -(((1 / Real.sin θ : ℝ) : ℂ)) *
      deriv (fun s ↦ ((Real.sin s : ℝ) : ℂ) * deriv (fun u ↦ ψ u φ) s) θ -
    (((1 / Real.sin θ ^ 2 : ℝ) : ℂ)) * deriv (fun t ↦ deriv (fun u ↦ ψ θ u) t) φ

/-- Definitional unfolding of `angularLz`. -/
theorem angularLz_def (ψ : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    angularLz ψ θ φ = -Complex.I * deriv (fun t ↦ ψ θ t) φ := by rfl

/-- Definitional unfolding of `angularLPlus`. -/
theorem angularLPlus_def (ψ : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    angularLPlus ψ θ φ =
      Complex.exp (Complex.I * (φ : ℂ)) *
        (deriv (fun s ↦ ψ s φ) θ +
          Complex.I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * deriv (fun t ↦ ψ θ t) φ) := by rfl

/-- Definitional unfolding of `angularLMinus`. -/
theorem angularLMinus_def (ψ : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    angularLMinus ψ θ φ =
      Complex.exp (-Complex.I * (φ : ℂ)) *
        (-deriv (fun s ↦ ψ s φ) θ +
          Complex.I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * deriv (fun t ↦ ψ θ t) φ) := by rfl

/-- Definitional unfolding of `angularLx`. -/
theorem angularLx_def (ψ : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    angularLx ψ θ φ = (angularLPlus ψ θ φ + angularLMinus ψ θ φ) / 2 := by rfl

/-- Definitional unfolding of `angularLy`. -/
theorem angularLy_def (ψ : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    angularLy ψ θ φ = (angularLPlus ψ θ φ - angularLMinus ψ θ φ) / (2 * Complex.I) := by rfl

/-- Definitional unfolding of `angularCasimir`. -/
theorem angularCasimir_def (ψ : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    angularCasimir ψ θ φ =
      -(((1 / Real.sin θ : ℝ) : ℂ)) *
          deriv (fun s ↦ ((Real.sin s : ℝ) : ℂ) * deriv (fun u ↦ ψ u φ) s) θ -
        (((1 / Real.sin θ ^ 2 : ℝ) : ℂ)) * deriv (fun t ↦ deriv (fun u ↦ ψ θ u) t) φ := by rfl

/-- `L_x + i L_y = L_+`. -/
theorem angularLx_add_I_mul_angularLy (ψ : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    angularLx ψ θ φ + Complex.I * angularLy ψ θ φ = angularLPlus ψ θ φ := by
  rw [angularLx_def, angularLy_def]
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp
  ring

/-- `L_x - i L_y = L_-`. -/
theorem angularLx_sub_I_mul_angularLy (ψ : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    angularLx ψ θ φ - Complex.I * angularLy ψ θ φ = angularLMinus ψ θ φ := by
  rw [angularLx_def, angularLy_def]
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp
  ring

@[simp]
theorem angularLz_zero (θ φ : ℝ) : angularLz (fun _ _ ↦ 0) θ φ = 0 := by
  simp [angularLz_def]

@[simp]
theorem angularLPlus_zero (θ φ : ℝ) : angularLPlus (fun _ _ ↦ 0) θ φ = 0 := by
  simp [angularLPlus_def]

@[simp]
theorem angularLMinus_zero (θ φ : ℝ) : angularLMinus (fun _ _ ↦ 0) θ φ = 0 := by
  simp [angularLMinus_def]

@[simp]
theorem angularLx_zero (θ φ : ℝ) : angularLx (fun _ _ ↦ 0) θ φ = 0 := by
  simp [angularLx_def]

@[simp]
theorem angularLy_zero (θ φ : ℝ) : angularLy (fun _ _ ↦ 0) θ φ = 0 := by
  simp [angularLy_def]

@[simp]
theorem angularCasimir_zero (θ φ : ℝ) : angularCasimir (fun _ _ ↦ 0) θ φ = 0 := by
  simp [angularCasimir_def]

@[simp]
theorem angularLz_const_mul (c : ℂ) (ψ : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    angularLz (fun s t ↦ c * ψ s t) θ φ = c * angularLz ψ θ φ := by
  rw [angularLz_def, angularLz_def, deriv_const_mul_complex]
  ring

@[simp]
theorem angularLPlus_const_mul (c : ℂ) (ψ : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    angularLPlus (fun s t ↦ c * ψ s t) θ φ = c * angularLPlus ψ θ φ := by
  rw [angularLPlus_def, angularLPlus_def, deriv_const_mul_complex, deriv_const_mul_complex]
  ring

@[simp]
theorem angularLMinus_const_mul (c : ℂ) (ψ : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    angularLMinus (fun s t ↦ c * ψ s t) θ φ = c * angularLMinus ψ θ φ := by
  rw [angularLMinus_def, angularLMinus_def, deriv_const_mul_complex, deriv_const_mul_complex]
  ring

@[simp]
theorem angularLx_const_mul (c : ℂ) (ψ : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    angularLx (fun s t ↦ c * ψ s t) θ φ = c * angularLx ψ θ φ := by
  rw [angularLx_def, angularLx_def, angularLPlus_const_mul, angularLMinus_const_mul]
  ring

@[simp]
theorem angularLy_const_mul (c : ℂ) (ψ : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    angularLy (fun s t ↦ c * ψ s t) θ φ = c * angularLy ψ θ φ := by
  rw [angularLy_def, angularLy_def, angularLPlus_const_mul, angularLMinus_const_mul]
  ring

@[simp]
theorem angularCasimir_const_mul (c : ℂ) (ψ : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    angularCasimir (fun s t ↦ c * ψ s t) θ φ = c * angularCasimir ψ θ φ := by
  rw [angularCasimir_def, angularCasimir_def]
  have h1 : (fun s ↦ ((Real.sin s : ℝ) : ℂ) * deriv (fun u ↦ c * ψ u φ) s) =
      fun s ↦ c * (((Real.sin s : ℝ) : ℂ) * deriv (fun u ↦ ψ u φ) s) := by
    ext s
    rw [deriv_const_mul_complex]
    ring
  have h2 : (fun t ↦ deriv (fun u ↦ c * ψ θ u) t) =
      fun t ↦ c * deriv (fun u ↦ ψ θ u) t := by
    ext t
    exact deriv_const_mul_complex c (fun u ↦ ψ θ u) t
  rw [h1, h2, deriv_const_mul_complex, deriv_const_mul_complex]
  ring

/-- Additivity of `angularLz` under azimuthal differentiability. -/
theorem angularLz_add {ψ₁ ψ₂ : ℝ → ℝ → ℂ} {θ φ : ℝ}
    (h1 : DifferentiableAt ℝ (fun t ↦ ψ₁ θ t) φ)
    (h2 : DifferentiableAt ℝ (fun t ↦ ψ₂ θ t) φ) :
    angularLz (fun s t ↦ ψ₁ s t + ψ₂ s t) θ φ = angularLz ψ₁ θ φ + angularLz ψ₂ θ φ := by
  rw [angularLz_def, angularLz_def, angularLz_def, deriv_fun_add h1 h2]
  ring

/-- Additivity of `angularLPlus` under polar and azimuthal differentiability. -/
theorem angularLPlus_add {ψ₁ ψ₂ : ℝ → ℝ → ℂ} {θ φ : ℝ}
    (hθ1 : DifferentiableAt ℝ (fun s ↦ ψ₁ s φ) θ)
    (hθ2 : DifferentiableAt ℝ (fun s ↦ ψ₂ s φ) θ)
    (hφ1 : DifferentiableAt ℝ (fun t ↦ ψ₁ θ t) φ)
    (hφ2 : DifferentiableAt ℝ (fun t ↦ ψ₂ θ t) φ) :
    angularLPlus (fun s t ↦ ψ₁ s t + ψ₂ s t) θ φ =
      angularLPlus ψ₁ θ φ + angularLPlus ψ₂ θ φ := by
  rw [angularLPlus_def, angularLPlus_def, angularLPlus_def,
    deriv_fun_add hθ1 hθ2, deriv_fun_add hφ1 hφ2]
  ring

/-- Additivity of `angularLMinus` under polar and azimuthal differentiability. -/
theorem angularLMinus_add {ψ₁ ψ₂ : ℝ → ℝ → ℂ} {θ φ : ℝ}
    (hθ1 : DifferentiableAt ℝ (fun s ↦ ψ₁ s φ) θ)
    (hθ2 : DifferentiableAt ℝ (fun s ↦ ψ₂ s φ) θ)
    (hφ1 : DifferentiableAt ℝ (fun t ↦ ψ₁ θ t) φ)
    (hφ2 : DifferentiableAt ℝ (fun t ↦ ψ₂ θ t) φ) :
    angularLMinus (fun s t ↦ ψ₁ s t + ψ₂ s t) θ φ =
      angularLMinus ψ₁ θ φ + angularLMinus ψ₂ θ φ := by
  rw [angularLMinus_def, angularLMinus_def, angularLMinus_def,
    deriv_fun_add hθ1 hθ2, deriv_fun_add hφ1 hφ2]
  ring

/-- Polar-domain congruence for `angularLPlus` on `θ ∈ (0, π)`. -/
theorem angularLPlus_congr_polar {ψ₁ ψ₂ : ℝ → ℝ → ℂ} {θ φ : ℝ} (hθ : θ ∈ Set.Ioo 0 π)
    (h : ∀ s ∈ Set.Ioo 0 π, ∀ t : ℝ, ψ₁ s t = ψ₂ s t) :
    angularLPlus ψ₁ θ φ = angularLPlus ψ₂ θ φ := by
  have heq_s : (fun s ↦ ψ₁ s φ) =ᶠ[nhds θ] (fun s ↦ ψ₂ s φ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Ioo 0 π, isOpen_Ioo.mem_nhds hθ, fun s hs ↦ h s hs φ⟩
  have heq_t : (fun t ↦ ψ₁ θ t) = fun t ↦ ψ₂ θ t := funext (h θ hθ)
  rw [angularLPlus_def, angularLPlus_def, heq_s.deriv_eq, heq_t]

/-- Polar-domain congruence for `angularLMinus` on `θ ∈ (0, π)`. -/
theorem angularLMinus_congr_polar {ψ₁ ψ₂ : ℝ → ℝ → ℂ} {θ φ : ℝ} (hθ : θ ∈ Set.Ioo 0 π)
    (h : ∀ s ∈ Set.Ioo 0 π, ∀ t : ℝ, ψ₁ s t = ψ₂ s t) :
    angularLMinus ψ₁ θ φ = angularLMinus ψ₂ θ φ := by
  have heq_s : (fun s ↦ ψ₁ s φ) =ᶠ[nhds θ] (fun s ↦ ψ₂ s φ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Ioo 0 π, isOpen_Ioo.mem_nhds hθ, fun s hs ↦ h s hs φ⟩
  have heq_t : (fun t ↦ ψ₁ θ t) = fun t ↦ ψ₂ θ t := funext (h θ hθ)
  rw [angularLMinus_def, angularLMinus_def, heq_s.deriv_eq, heq_t]

/-- Polar-domain congruence for `angularCasimir` on `θ ∈ (0, π)`. -/
theorem angularCasimir_congr_polar {ψ₁ ψ₂ : ℝ → ℝ → ℂ} {θ φ : ℝ} (hθ : θ ∈ Set.Ioo 0 π)
    (h : ∀ s ∈ Set.Ioo 0 π, ∀ t : ℝ, ψ₁ s t = ψ₂ s t) :
    angularCasimir ψ₁ θ φ = angularCasimir ψ₂ θ φ := by
  have hinner : ∀ s ∈ Set.Ioo 0 π,
      deriv (fun u ↦ ψ₁ u φ) s = deriv (fun u ↦ ψ₂ u φ) s := by
    intro s hs
    exact (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Ioo 0 π, isOpen_Ioo.mem_nhds hs, fun u hu ↦ h u hu φ⟩).deriv_eq
  have heq_s : (fun s ↦ ((Real.sin s : ℝ) : ℂ) * deriv (fun u ↦ ψ₁ u φ) s) =ᶠ[nhds θ]
      (fun s ↦ ((Real.sin s : ℝ) : ℂ) * deriv (fun u ↦ ψ₂ u φ) s) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Ioo 0 π, isOpen_Ioo.mem_nhds hθ, fun s hs ↦ by
        dsimp only
        rw [hinner s hs]⟩
  have heq_t : (fun t ↦ ψ₁ θ t) = fun t ↦ ψ₂ θ t := funext (h θ hθ)
  rw [angularCasimir_def, angularCasimir_def, heq_s.deriv_eq, heq_t]

private lemma angularLPlus_congr_nhds {ψ₁ ψ₂ : ℝ → ℝ → ℂ} {θ φ : ℝ}
    (h : ∀ᶠ s in nhds θ, ∀ t : ℝ, ψ₁ s t = ψ₂ s t) :
    angularLPlus ψ₁ θ φ = angularLPlus ψ₂ θ φ := by
  have heq_s : (fun s ↦ ψ₁ s φ) =ᶠ[nhds θ] (fun s ↦ ψ₂ s φ) := h.mono fun s hs ↦ hs φ
  have heq_t : (fun t ↦ ψ₁ θ t) = fun t ↦ ψ₂ θ t := funext h.self_of_nhds
  rw [angularLPlus_def, angularLPlus_def, heq_s.deriv_eq, heq_t]

private lemma angularLMinus_congr_nhds {ψ₁ ψ₂ : ℝ → ℝ → ℂ} {θ φ : ℝ}
    (h : ∀ᶠ s in nhds θ, ∀ t : ℝ, ψ₁ s t = ψ₂ s t) :
    angularLMinus ψ₁ θ φ = angularLMinus ψ₂ θ φ := by
  have heq_s : (fun s ↦ ψ₁ s φ) =ᶠ[nhds θ] (fun s ↦ ψ₂ s φ) := h.mono fun s hs ↦ hs φ
  have heq_t : (fun t ↦ ψ₁ θ t) = fun t ↦ ψ₂ θ t := funext h.self_of_nhds
  rw [angularLMinus_def, angularLMinus_def, heq_s.deriv_eq, heq_t]

/-- Complex conjugation exchanges `L_+` and `-L_-`. -/
theorem star_angularLPlus (ψ : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    star (angularLPlus ψ θ φ) = -angularLMinus (fun s t ↦ star (ψ s t)) θ φ := by
  rw [angularLPlus_def, angularLMinus_def]
  simp only [star_mul', star_add, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.conj_ofReal]
  rw [← deriv_conj_comp (fun s ↦ ψ s φ) θ, ← deriv_conj_comp (fun t ↦ ψ θ t) φ]
  ring

/-! ### Section 2: Separable Mode Carrier and Operator Formulas -/

/-- Separable angular mode $\psi(\theta, \phi) = f(\theta) e^{i m \phi}$ with real weight $m$. -/
def separableMode (f : ℝ → ℂ) (m : ℝ) (θ φ : ℝ) : ℂ :=
  f θ * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))

/-- Definitional unfolding of `separableMode`. -/
theorem separableMode_def (f : ℝ → ℂ) (m : ℝ) (θ φ : ℝ) :
    separableMode f m θ φ = f θ * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by rfl

@[simp]
theorem separableMode_zero_left (m θ φ : ℝ) :
    separableMode (fun _ ↦ 0) m θ φ = 0 := by
  simp [separableMode_def]

@[simp]
theorem separableMode_const_mul (c : ℂ) (f : ℝ → ℂ) (m θ φ : ℝ) :
    separableMode (fun s ↦ c * f s) m θ φ = c * separableMode f m θ φ := by
  simp [separableMode_def, mul_assoc]

@[simp]
theorem separableMode_zero_right (f : ℝ → ℂ) (θ φ : ℝ) :
    separableMode f 0 θ φ = f θ := by
  simp [separableMode_def]

@[simp]
theorem separableMode_add_left (f g : ℝ → ℂ) (m θ φ : ℝ) :
    separableMode (fun s ↦ f s + g s) m θ φ =
      separableMode f m θ φ + separableMode g m θ φ := by
  simp [separableMode_def, add_mul]

@[simp]
theorem separableMode_neg_left (f : ℝ → ℂ) (m θ φ : ℝ) :
    separableMode (fun s ↦ -f s) m θ φ = -separableMode f m θ φ := by
  simp [separableMode_def]

/-- Action of $L_z$ on a separable mode: $L_z(f(\theta) e^{im\phi}) = m f(\theta) e^{im\phi}$. -/
theorem angularLz_separableMode (f : ℝ → ℂ) (m θ φ : ℝ) :
    angularLz (separableMode f m) θ φ = (m : ℂ) * separableMode f m θ φ := by
  simp only [angularLz_def, separableMode_def]
  rw [deriv_const_mul_complex, deriv_exp_I_mul]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination -(f θ * (m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) * hI

/-- Action of $L_+$ on a separable mode (raising $m \mapsto m + 1$). -/
theorem angularLPlus_separableMode (f : ℝ → ℂ) (m θ φ : ℝ) :
    angularLPlus (separableMode f m) θ φ =
      Complex.exp (Complex.I * ((m + 1 : ℝ) : ℂ) * (φ : ℂ)) *
        (deriv f θ - (m : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * f θ) := by
  simp only [angularLPlus_def, separableMode_def]
  rw [deriv_mul_const_complex, deriv_const_mul_complex, deriv_exp_I_mul]
  have hexp : Complex.exp (Complex.I * ((m + 1 : ℝ) : ℂ) * (φ : ℂ)) =
      Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination
    Complex.exp (Complex.I * (φ : ℂ)) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) *
      f θ * (m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) * hI

/-- `angularLPlus` maps a separable mode of weight `m` to a separable mode of weight `m + 1`. -/
theorem angularLPlus_separableMode_eq (f : ℝ → ℂ) (m : ℝ) :
    angularLPlus (separableMode f m) =
      separableMode (fun s ↦ deriv f s - (m : ℂ) * ((Real.cos s / Real.sin s : ℝ) : ℂ) * f s)
        (m + 1) := by
  ext θ φ
  rw [angularLPlus_separableMode, separableMode_def]
  ring

/-- Action of $L_-$ on a separable mode (lowering $m \mapsto m - 1$). -/
theorem angularLMinus_separableMode (f : ℝ → ℂ) (m θ φ : ℝ) :
    angularLMinus (separableMode f m) θ φ =
      Complex.exp (Complex.I * ((m - 1 : ℝ) : ℂ) * (φ : ℂ)) *
        (-deriv f θ - (m : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * f θ) := by
  simp only [angularLMinus_def, separableMode_def]
  rw [deriv_mul_const_complex, deriv_const_mul_complex, deriv_exp_I_mul]
  have hexp : Complex.exp (Complex.I * ((m - 1 : ℝ) : ℂ) * (φ : ℂ)) =
      Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination
    Complex.exp (-Complex.I * (φ : ℂ)) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) *
      f θ * (m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) * hI

/-- `angularLMinus` maps a separable mode of weight `m` to a separable mode of weight `m - 1`. -/
theorem angularLMinus_separableMode_eq (f : ℝ → ℂ) (m : ℝ) :
    angularLMinus (separableMode f m) =
      separableMode (fun s ↦ -deriv f s - (m : ℂ) * ((Real.cos s / Real.sin s : ℝ) : ℂ) * f s)
        (m - 1) := by
  ext θ φ
  rw [angularLMinus_separableMode, separableMode_def]
  ring

/-- Sturm–Liouville form of the angular Laplacian on a separable mode. -/
theorem angularCasimir_separableMode_sturmLiouville (f : ℝ → ℂ) (m θ φ : ℝ) :
    angularCasimir (separableMode f m) θ φ =
      (-(((1 / Real.sin θ : ℝ) : ℂ) *
          deriv (fun s ↦ ((Real.sin s : ℝ) : ℂ) * deriv f s) θ) +
        ((m ^ 2 / Real.sin θ ^ 2 : ℝ) : ℂ) * f θ) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
  rw [angularCasimir_def]
  have h1 : (fun s : ℝ ↦ ((Real.sin s : ℝ) : ℂ) *
      deriv (fun u ↦ separableMode f m u φ) s) =
      fun s : ℝ ↦ (((Real.sin s : ℝ) : ℂ) * deriv f s) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
    ext s
    simp only [separableMode_def]
    rw [deriv_mul_const_complex]
    ring
  have h2 : (fun t : ℝ ↦ deriv (fun u ↦ separableMode f m θ u) t) =
      fun t : ℝ ↦ (f θ * (Complex.I * (m : ℂ))) *
        Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) := by
    ext t
    simp only [separableMode_def]
    rw [deriv_const_mul_complex, deriv_exp_I_mul]
    ring
  rw [h1, h2, deriv_mul_const_complex, deriv_const_mul_complex, deriv_exp_I_mul]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow]
  linear_combination
    -(1 / ((Real.sin θ : ℂ) ^ 2)) * f θ * (m : ℂ) ^ 2 *
      Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) * hI

/-- Expanded differential form of the angular Laplacian on a twice-differentiable separable mode. -/
theorem angularCasimir_separableMode {f : ℝ → ℂ} {m θ φ : ℝ}
    (hf' : DifferentiableAt ℝ (deriv f) θ) (hθ : θ ∈ Set.Ioo 0 π) :
    angularCasimir (separableMode f m) θ φ =
      (-deriv (deriv f) θ - ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * deriv f θ +
        ((m ^ 2 / Real.sin θ ^ 2 : ℝ) : ℂ) * f θ) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
  rw [angularCasimir_separableMode_sturmLiouville]
  have hsin : (Real.sin θ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2))
  have hsin_d : HasDerivAt (fun s : ℝ ↦ ((Real.sin s : ℝ) : ℂ)) ((Real.cos θ : ℝ) : ℂ) θ :=
    (Real.hasDerivAt_sin θ).ofReal_comp
  have hprod : deriv (fun s ↦ ((Real.sin s : ℝ) : ℂ) * deriv f s) θ =
      ((Real.cos θ : ℝ) : ℂ) * deriv f θ + ((Real.sin θ : ℝ) : ℂ) * deriv (deriv f) θ :=
    (hsin_d.mul hf'.hasDerivAt).deriv
  rw [hprod]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow]
  field_simp
  ring

/-! ### Section 3: Commutation Relations and Casimir Factorizations on Separable Modes -/

/-- Commutator $[L_z, L_+] = L_+$ on separable modes. -/
theorem comm_angularLz_angularLPlus_separableMode (f : ℝ → ℂ) (m θ φ : ℝ) :
    angularLz (angularLPlus (separableMode f m)) θ φ -
      angularLPlus (angularLz (separableMode f m)) θ φ =
      angularLPlus (separableMode f m) θ φ := by
  have h1 : angularLz (separableMode f m) = fun s t ↦ (m : ℂ) * separableMode f m s t := by
    ext s t
    exact angularLz_separableMode f m s t
  rw [h1, angularLPlus_const_mul, angularLPlus_separableMode_eq, angularLz_separableMode]
  push_cast
  ring

/-- Commutator $[L_z, L_-] = -L_-$ on separable modes. -/
theorem comm_angularLz_angularLMinus_separableMode (f : ℝ → ℂ) (m θ φ : ℝ) :
    angularLz (angularLMinus (separableMode f m)) θ φ -
      angularLMinus (angularLz (separableMode f m)) θ φ =
      -angularLMinus (separableMode f m) θ φ := by
  have h1 : angularLz (separableMode f m) = fun s t ↦ (m : ℂ) * separableMode f m s t := by
    ext s t
    exact angularLz_separableMode f m s t
  rw [h1, angularLMinus_const_mul, angularLMinus_separableMode_eq, angularLz_separableMode]
  push_cast
  ring

private lemma deriv_lPlus_radial {f : ℝ → ℂ} {m θ : ℝ} (hf : DifferentiableAt ℝ f θ)
    (hf' : DifferentiableAt ℝ (deriv f) θ) (hθ : θ ∈ Set.Ioo 0 π) :
    deriv (fun s ↦ deriv f s - (m : ℂ) * ((Real.cos s / Real.sin s : ℝ) : ℂ) * f s) θ =
      deriv (deriv f) θ + (m : ℂ) * ((1 / Real.sin θ ^ 2 : ℝ) : ℂ) * f θ -
        (m : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * deriv f θ := by
  have hcot := hasDerivAt_cot_ofReal hθ
  have hsub : HasDerivAt
      (fun s ↦ deriv f s - (m : ℂ) * ((Real.cos s / Real.sin s : ℝ) : ℂ) * f s)
      (deriv (deriv f) θ -
        (((m : ℂ) * -((1 / Real.sin θ ^ 2 : ℝ) : ℂ)) * f θ +
          (m : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * deriv f θ)) θ :=
    hf'.hasDerivAt.sub ((hcot.const_mul (m : ℂ)).mul hf.hasDerivAt)
  rw [hsub.deriv]
  ring

private lemma deriv_lMinus_radial {f : ℝ → ℂ} {m θ : ℝ} (hf : DifferentiableAt ℝ f θ)
    (hf' : DifferentiableAt ℝ (deriv f) θ) (hθ : θ ∈ Set.Ioo 0 π) :
    deriv (fun s ↦ -deriv f s - (m : ℂ) * ((Real.cos s / Real.sin s : ℝ) : ℂ) * f s) θ =
      -deriv (deriv f) θ + (m : ℂ) * ((1 / Real.sin θ ^ 2 : ℝ) : ℂ) * f θ -
        (m : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * deriv f θ := by
  have hcot := hasDerivAt_cot_ofReal hθ
  have hsub : HasDerivAt
      (fun s ↦ -deriv f s - (m : ℂ) * ((Real.cos s / Real.sin s : ℝ) : ℂ) * f s)
      (-deriv (deriv f) θ -
        (((m : ℂ) * -((1 / Real.sin θ ^ 2 : ℝ) : ℂ)) * f θ +
          (m : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * deriv f θ)) θ :=
    hf'.hasDerivAt.neg.sub ((hcot.const_mul (m : ℂ)).mul hf.hasDerivAt)
  rw [hsub.deriv]
  ring

/-- Casimir factorization $\mathrm{L}^2 = L_- L_+ + L_z^2 + L_z$ on separable $C^2$ modes. -/
theorem angularCasimir_eq_lMinus_lPlus_separableMode {f : ℝ → ℂ} {m θ φ : ℝ}
    (hf : DifferentiableAt ℝ f θ) (hf' : DifferentiableAt ℝ (deriv f) θ)
    (hθ : θ ∈ Set.Ioo 0 π) :
    angularCasimir (separableMode f m) θ φ =
      angularLMinus (angularLPlus (separableMode f m)) θ φ +
        angularLz (angularLz (separableMode f m)) θ φ +
        angularLz (separableMode f m) θ φ := by
  have hLz : angularLz (separableMode f m) = fun s t ↦ (m : ℂ) * separableMode f m s t := by
    ext s t
    exact angularLz_separableMode f m s t
  rw [angularCasimir_separableMode hf' hθ, angularLPlus_separableMode_eq,
    angularLMinus_separableMode, hLz, angularLz_const_mul, angularLz_separableMode,
    deriv_lPlus_radial hf hf' hθ]
  have hsin : (Real.sin θ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2))
  have hpyth : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  have hsub : ((m + 1 - 1 : ℝ) : ℂ) = (m : ℂ) := by
    push_cast
    ring
  have hadd : ((m + 1 : ℝ) : ℂ) = (m : ℂ) + 1 := by
    push_cast
    ring
  rw [hsub, hadd]
  simp only [separableMode_def, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow]
  field_simp
  linear_combination -f θ * ((m : ℂ) ^ 2 + (m : ℂ)) * hpyth

/-- Casimir factorization $\mathrm{L}^2 = L_+ L_- + L_z^2 - L_z$ on separable $C^2$ modes. -/
theorem angularCasimir_eq_lPlus_lMinus_separableMode {f : ℝ → ℂ} {m θ φ : ℝ}
    (hf : DifferentiableAt ℝ f θ) (hf' : DifferentiableAt ℝ (deriv f) θ)
    (hθ : θ ∈ Set.Ioo 0 π) :
    angularCasimir (separableMode f m) θ φ =
      angularLPlus (angularLMinus (separableMode f m)) θ φ +
        angularLz (angularLz (separableMode f m)) θ φ -
        angularLz (separableMode f m) θ φ := by
  have hLz : angularLz (separableMode f m) = fun s t ↦ (m : ℂ) * separableMode f m s t := by
    ext s t
    exact angularLz_separableMode f m s t
  rw [angularCasimir_separableMode hf' hθ, angularLMinus_separableMode_eq,
    angularLPlus_separableMode, hLz, angularLz_const_mul, angularLz_separableMode,
    deriv_lMinus_radial hf hf' hθ]
  have hsin : (Real.sin θ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2))
  have hpyth : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  have hsub : ((m - 1 + 1 : ℝ) : ℂ) = (m : ℂ) := by
    push_cast
    ring
  have hsub1 : ((m - 1 : ℝ) : ℂ) = (m : ℂ) - 1 := by
    push_cast
    ring
  rw [hsub, hsub1]
  simp only [separableMode_def, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow]
  field_simp
  linear_combination -f θ * ((m : ℂ) ^ 2 - (m : ℂ)) * hpyth

/-- Commutator $[L_+, L_-] = 2 L_z$ on separable $C^2$ modes. -/
theorem comm_angularLPlus_angularLMinus_separableMode {f : ℝ → ℂ} {m θ φ : ℝ}
    (hf : DifferentiableAt ℝ f θ) (hf' : DifferentiableAt ℝ (deriv f) θ)
    (hθ : θ ∈ Set.Ioo 0 π) :
    angularLPlus (angularLMinus (separableMode f m)) θ φ -
      angularLMinus (angularLPlus (separableMode f m)) θ φ =
      2 * angularLz (separableMode f m) θ φ := by
  have h1 := angularCasimir_eq_lMinus_lPlus_separableMode (m := m) (φ := φ) hf hf' hθ
  have h2 := angularCasimir_eq_lPlus_lMinus_separableMode (m := m) (φ := φ) hf hf' hθ
  linear_combination h1 - h2

private lemma differentiableAt_lPlus_mode {f : ℝ → ℂ} {m θ φ : ℝ}
    (hf : DifferentiableAt ℝ f θ) (hf' : DifferentiableAt ℝ (deriv f) θ)
    (hθ : θ ∈ Set.Ioo 0 π) :
    DifferentiableAt ℝ (fun s ↦ angularLPlus (separableMode f m) s φ) θ ∧
      DifferentiableAt ℝ (fun t ↦ angularLPlus (separableMode f m) θ t) φ := by
  rw [angularLPlus_separableMode_eq]
  constructor
  · have hcot := (hasDerivAt_cot_ofReal hθ).differentiableAt
    have hrad : DifferentiableAt ℝ
        (fun s ↦ deriv f s - (m : ℂ) * ((Real.cos s / Real.sin s : ℝ) : ℂ) * f s) θ :=
      hf'.sub ((hcot.const_mul (m : ℂ)).mul hf)
    exact hrad.mul_const _
  · exact (hasDerivAt_exp_I_mul (m + 1) φ).differentiableAt.const_mul _

private lemma differentiableAt_lMinus_mode {f : ℝ → ℂ} {m θ φ : ℝ}
    (hf : DifferentiableAt ℝ f θ) (hf' : DifferentiableAt ℝ (deriv f) θ)
    (hθ : θ ∈ Set.Ioo 0 π) :
    DifferentiableAt ℝ (fun s ↦ angularLMinus (separableMode f m) s φ) θ ∧
      DifferentiableAt ℝ (fun t ↦ angularLMinus (separableMode f m) θ t) φ := by
  rw [angularLMinus_separableMode_eq]
  constructor
  · have hcot := (hasDerivAt_cot_ofReal hθ).differentiableAt
    have hrad : DifferentiableAt ℝ
        (fun s ↦ -deriv f s - (m : ℂ) * ((Real.cos s / Real.sin s : ℝ) : ℂ) * f s) θ :=
      hf'.neg.sub ((hcot.const_mul (m : ℂ)).mul hf)
    exact hrad.mul_const _
  · exact (hasDerivAt_exp_I_mul (m - 1) φ).differentiableAt.const_mul _

private lemma angularLx_eq_lincomb (ψ : ℝ → ℝ → ℂ) :
    angularLx ψ = fun s t ↦
      (1 / 2 : ℂ) * angularLPlus ψ s t + (1 / 2 : ℂ) * angularLMinus ψ s t := by
  ext s t
  rw [angularLx_def]
  ring

private lemma angularLy_eq_lincomb (ψ : ℝ → ℝ → ℂ) :
    angularLy ψ = fun s t ↦
      (1 / (2 * Complex.I)) * angularLPlus ψ s t +
        (-(1 / (2 * Complex.I))) * angularLMinus ψ s t := by
  ext s t
  rw [angularLy_def]
  ring

/-- Casimir identity $\mathrm{L}^2 = L_x^2 + L_y^2 + L_z^2$ on separable $C^2$ modes. -/
theorem angularCasimir_eq_lx_sq_add_ly_sq_add_lz_sq_separableMode {f : ℝ → ℂ} {m θ φ : ℝ}
    (hf : DifferentiableAt ℝ f θ) (hf' : DifferentiableAt ℝ (deriv f) θ)
    (hθ : θ ∈ Set.Ioo 0 π) :
    angularCasimir (separableMode f m) θ φ =
      angularLx (angularLx (separableMode f m)) θ φ +
        angularLy (angularLy (separableMode f m)) θ φ +
        angularLz (angularLz (separableMode f m)) θ φ := by
  have hp := differentiableAt_lPlus_mode (m := m) (φ := φ) hf hf' hθ
  have hm := differentiableAt_lMinus_mode (m := m) (φ := φ) hf hf' hθ
  have h1 := angularCasimir_eq_lMinus_lPlus_separableMode (m := m) (φ := φ) hf hf' hθ
  have h2 := angularCasimir_eq_lPlus_lMinus_separableMode (m := m) (φ := φ) hf hf' hθ
  rw [angularLx_def (angularLx _), angularLy_def (angularLy _),
    angularLx_eq_lincomb, angularLy_eq_lincomb]
  rw [angularLPlus_add (hp.1.const_mul _) (hm.1.const_mul _) (hp.2.const_mul _) (hm.2.const_mul _),
    angularLMinus_add (hp.1.const_mul _) (hm.1.const_mul _) (hp.2.const_mul _) (hm.2.const_mul _),
    angularLPlus_add (hp.1.const_mul _) (hm.1.const_mul _) (hp.2.const_mul _) (hm.2.const_mul _),
    angularLMinus_add (hp.1.const_mul _) (hm.1.const_mul _) (hp.2.const_mul _) (hm.2.const_mul _)]
  simp only [angularLPlus_const_mul, angularLMinus_const_mul]
  have hI0 : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp
  simp only [Complex.I_sq]
  linear_combination -2 * (h1 + h2)

/-- Cartesian commutator $[L_x, L_y] = i L_z$ on separable $C^2$ modes. -/
theorem comm_angularLx_angularLy_separableMode {f : ℝ → ℂ} {m θ φ : ℝ}
    (hf : DifferentiableAt ℝ f θ) (hf' : DifferentiableAt ℝ (deriv f) θ)
    (hθ : θ ∈ Set.Ioo 0 π) :
    angularLx (angularLy (separableMode f m)) θ φ -
      angularLy (angularLx (separableMode f m)) θ φ =
      Complex.I * angularLz (separableMode f m) θ φ := by
  have hp := differentiableAt_lPlus_mode (m := m) (φ := φ) hf hf' hθ
  have hm := differentiableAt_lMinus_mode (m := m) (φ := φ) hf hf' hθ
  have hpm := comm_angularLPlus_angularLMinus_separableMode (m := m) (φ := φ) hf hf' hθ
  rw [angularLx_def (angularLy _), angularLy_def (angularLx _),
    angularLx_eq_lincomb, angularLy_eq_lincomb]
  rw [angularLPlus_add (hp.1.const_mul _) (hm.1.const_mul _) (hp.2.const_mul _) (hm.2.const_mul _),
    angularLMinus_add (hp.1.const_mul _) (hm.1.const_mul _) (hp.2.const_mul _) (hm.2.const_mul _),
    angularLPlus_add (hp.1.const_mul _) (hm.1.const_mul _) (hp.2.const_mul _) (hm.2.const_mul _),
    angularLMinus_add (hp.1.const_mul _) (hm.1.const_mul _) (hp.2.const_mul _) (hm.2.const_mul _)]
  simp only [angularLPlus_const_mul, angularLMinus_const_mul]
  have hI0 : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp
  simp only [Complex.I_sq]
  linear_combination -2 * hpm

/-- Cartesian commutator $[L_y, L_z] = i L_x$ on separable modes. -/
theorem comm_angularLy_angularLz_separableMode (f : ℝ → ℂ) (m θ φ : ℝ) :
    angularLy (angularLz (separableMode f m)) θ φ -
      angularLz (angularLy (separableMode f m)) θ φ =
      Complex.I * angularLx (separableMode f m) θ φ := by
  have hp : DifferentiableAt ℝ (fun t ↦ angularLPlus (separableMode f m) θ t) φ := by
    rw [angularLPlus_separableMode_eq]
    exact (hasDerivAt_exp_I_mul (m + 1) φ).differentiableAt.const_mul _
  have hm : DifferentiableAt ℝ (fun t ↦ angularLMinus (separableMode f m) θ t) φ := by
    rw [angularLMinus_separableMode_eq]
    exact (hasDerivAt_exp_I_mul (m - 1) φ).differentiableAt.const_mul _
  have hzp := comm_angularLz_angularLPlus_separableMode f m θ φ
  have hzm := comm_angularLz_angularLMinus_separableMode f m θ φ
  rw [angularLy_def (angularLz _), angularLy_eq_lincomb, angularLx_def,
    angularLz_add (hp.const_mul _) (hm.const_mul _)]
  simp only [angularLz_const_mul]
  have hI0 : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp
  simp only [Complex.I_sq]
  linear_combination -hzp + hzm

/-- Cartesian commutator $[L_z, L_x] = i L_y$ on separable modes. -/
theorem comm_angularLz_angularLx_separableMode (f : ℝ → ℂ) (m θ φ : ℝ) :
    angularLz (angularLx (separableMode f m)) θ φ -
      angularLx (angularLz (separableMode f m)) θ φ =
      Complex.I * angularLy (separableMode f m) θ φ := by
  have hp : DifferentiableAt ℝ (fun t ↦ angularLPlus (separableMode f m) θ t) φ := by
    rw [angularLPlus_separableMode_eq]
    exact (hasDerivAt_exp_I_mul (m + 1) φ).differentiableAt.const_mul _
  have hm : DifferentiableAt ℝ (fun t ↦ angularLMinus (separableMode f m) θ t) φ := by
    rw [angularLMinus_separableMode_eq]
    exact (hasDerivAt_exp_I_mul (m - 1) φ).differentiableAt.const_mul _
  have hzp := comm_angularLz_angularLPlus_separableMode f m θ φ
  have hzm := comm_angularLz_angularLMinus_separableMode f m θ φ
  rw [angularLx_def (angularLz _), angularLx_eq_lincomb, angularLy_def,
    angularLz_add (hp.const_mul _) (hm.const_mul _)]
  simp only [angularLz_const_mul]
  have hI0 : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp
  linear_combination hzp + hzm

/-- The angular Laplacian commutes with $L_z$ on separable modes. -/
theorem angularCasimir_angularLz_separableMode (f : ℝ → ℂ) (m θ φ : ℝ) :
    angularCasimir (angularLz (separableMode f m)) θ φ =
      angularLz (angularCasimir (separableMode f m)) θ φ := by
  have hLz : angularLz (separableMode f m) = fun s t ↦ (m : ℂ) * separableMode f m s t := by
    ext s t
    exact angularLz_separableMode f m s t
  have hCas : angularCasimir (separableMode f m) =
      separableMode (fun s ↦
        -(((1 / Real.sin s : ℝ) : ℂ) *
            deriv (fun r ↦ ((Real.sin r : ℝ) : ℂ) * deriv f r) s) +
          ((m ^ 2 / Real.sin s ^ 2 : ℝ) : ℂ) * f s) m := by
    ext s t
    rw [angularCasimir_separableMode_sturmLiouville, separableMode_def]
  rw [hLz, angularCasimir_const_mul, hCas, angularLz_separableMode]

private lemma contDiffAt_cot_ofReal {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    ContDiffAt ℝ 2 (fun s : ℝ ↦ ((Real.cos s / Real.sin s : ℝ) : ℂ)) θ := by
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hreal : ContDiffAt ℝ 2 (fun s : ℝ ↦ Real.cos s / Real.sin s) θ :=
    (Real.contDiff_cos (n := 2)).contDiffAt.div (Real.contDiff_sin (n := 2)).contDiffAt hsin
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp θ hreal

private lemma contDiffAt_three_deriv_nhds {f : ℝ → ℂ} {θ : ℝ} (hf : ContDiffAt ℝ 3 f θ) :
    ∀ᶠ s in nhds θ, DifferentiableAt ℝ f s ∧ DifferentiableAt ℝ (deriv f) s := by
  refine (hf.eventually (by norm_num)).mono fun s hfs ↦ ?_
  refine ⟨hfs.differentiableAt (by norm_num), ?_⟩
  exact (hfs.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)

private lemma differentiableAt_casimir_separableMode {f : ℝ → ℂ} {m θ φ : ℝ}
    (hf : ContDiffAt ℝ 3 f θ) (hθ : θ ∈ Set.Ioo 0 π) :
    DifferentiableAt ℝ (fun s ↦ angularCasimir (separableMode f m) s φ) θ ∧
      DifferentiableAt ℝ (fun t ↦ angularCasimir (separableMode f m) θ t) φ := by
  constructor
  · have hloc : (fun s ↦ angularCasimir (separableMode f m) s φ) =ᶠ[nhds θ]
        (fun s ↦ (-deriv (deriv f) s -
            ((Real.cos s / Real.sin s : ℝ) : ℂ) * deriv f s +
            ((m ^ 2 / Real.sin s ^ 2 : ℝ) : ℂ) * f s) *
          Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) := by
      filter_upwards [contDiffAt_three_deriv_nhds hf, isOpen_Ioo.mem_nhds hθ] with s ⟨_, hs'⟩ hsI
      exact angularCasimir_separableMode hs' hsI
    refine hloc.differentiableAt_iff.mpr ?_
    have hderiv_c2 : ContDiffAt ℝ 2 (deriv f) θ := hf.derivWithin (m := 2) (by norm_num)
    have hd2 : DifferentiableAt ℝ (deriv (deriv f)) θ :=
      (hderiv_c2.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hcot : DifferentiableAt ℝ (fun s : ℝ ↦ ((Real.cos s / Real.sin s : ℝ) : ℂ)) θ :=
      (hasDerivAt_cot_ofReal hθ).differentiableAt
    have hinv : DifferentiableAt ℝ (fun s : ℝ ↦ ((m ^ 2 / Real.sin s ^ 2 : ℝ) : ℂ)) θ := by
      have hsin_r : Real.sin θ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2))
      have hreal : DifferentiableAt ℝ (fun s : ℝ ↦ m ^ 2 / Real.sin s ^ 2) θ :=
        (differentiableAt_const (m ^ 2)).div
          (((Real.contDiff_sin (n := 1)).pow 2).contDiffAt.differentiableAt (by norm_num)) hsin_r
      exact Complex.ofRealCLM.differentiableAt.comp θ hreal
    exact ((hd2.neg.sub (hcot.mul (hderiv_c2.differentiableAt (by norm_num)))).add
      (hinv.mul (hf.differentiableAt (by norm_num)))).mul_const _
  · have hEq : (fun t : ℝ ↦ angularCasimir (separableMode f m) θ t) =
        fun t : ℝ ↦ (-(((1 / Real.sin θ : ℝ) : ℂ) *
            deriv (fun s ↦ ((Real.sin s : ℝ) : ℂ) * deriv f s) θ) +
          ((m ^ 2 / Real.sin θ ^ 2 : ℝ) : ℂ) * f θ) *
          Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) := by
      ext t
      exact angularCasimir_separableMode_sturmLiouville f m θ t
    rw [hEq]
    exact (hasDerivAt_exp_I_mul m φ).differentiableAt.const_mul _

/-- The angular Laplacian commutes with $L_-$ on $C^3$ separable modes. -/
theorem angularCasimir_angularLMinus_separableMode {f : ℝ → ℂ} {m θ φ : ℝ}
    (hf : ContDiffAt ℝ 3 f θ) (hθ : θ ∈ Set.Ioo 0 π) :
    angularCasimir (angularLMinus (separableMode f m)) θ φ =
      angularLMinus (angularCasimir (separableMode f m)) θ φ := by
  have hcot : ContDiffAt ℝ 2 (fun s : ℝ ↦ ((Real.cos s / Real.sin s : ℝ) : ℂ)) θ :=
    contDiffAt_cot_ofReal hθ
  have hderiv_c2 : ContDiffAt ℝ 2 (deriv f) θ := hf.derivWithin (m := 2) (by norm_num)
  have hg : ContDiffAt ℝ 2
      (fun s ↦ -deriv f s - (m : ℂ) * ((Real.cos s / Real.sin s : ℝ) : ℂ) * f s) θ :=
    hderiv_c2.neg.sub ((contDiffAt_const.mul hcot).mul (hf.of_le (by norm_num)))
  have hgd := hg.differentiableAt (by norm_num)
  have hgd' := (hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcas_lm := angularCasimir_eq_lMinus_lPlus_separableMode (m := m - 1) (φ := φ) hgd hgd' hθ
  rw [← angularLMinus_separableMode_eq] at hcas_lm
  have hnhds : ∀ᶠ s in nhds θ, ∀ t : ℝ,
      angularLPlus (angularLMinus (separableMode f m)) s t =
        angularCasimir (separableMode f m) s t +
          (-((m : ℂ) ^ 2 - (m : ℂ))) * separableMode f m s t := by
    filter_upwards [contDiffAt_three_deriv_nhds hf, isOpen_Ioo.mem_nhds hθ] with s ⟨hs, hs'⟩ hsI t
    have hfac := angularCasimir_eq_lPlus_lMinus_separableMode (m := m) (φ := t) hs hs' hsI
    have hLz : angularLz (separableMode f m) = fun u v ↦ (m : ℂ) * separableMode f m u v := by
      ext u v
      exact angularLz_separableMode f m u v
    rw [hLz, angularLz_const_mul, angularLz_separableMode] at hfac
    linear_combination -hfac
  have hcas := differentiableAt_casimir_separableMode (m := m) (φ := φ) hf hθ
  have hsep_s : DifferentiableAt ℝ (fun s ↦ separableMode f m s φ) θ :=
    (hf.differentiableAt (by norm_num)).mul_const _
  have hsep_t : DifferentiableAt ℝ (fun t ↦ separableMode f m θ t) φ :=
    (hasDerivAt_exp_I_mul m φ).differentiableAt.const_mul _
  rw [hcas_lm, angularLMinus_congr_nhds hnhds,
    angularLMinus_add hcas.1 (hsep_s.const_mul _) hcas.2 (hsep_t.const_mul _),
    angularLMinus_const_mul]
  have hLz_lm : angularLz (angularLMinus (separableMode f m)) =
      fun s t ↦ ((m - 1 : ℝ) : ℂ) * angularLMinus (separableMode f m) s t := by
    ext s t
    rw [angularLMinus_separableMode_eq, angularLz_separableMode]
  rw [hLz_lm, angularLz_const_mul, angularLMinus_separableMode_eq, angularLz_separableMode]
  push_cast
  ring

/-- The angular Laplacian commutes with $L_+$ on $C^3$ separable modes. -/
theorem angularCasimir_angularLPlus_separableMode {f : ℝ → ℂ} {m θ φ : ℝ}
    (hf : ContDiffAt ℝ 3 f θ) (hθ : θ ∈ Set.Ioo 0 π) :
    angularCasimir (angularLPlus (separableMode f m)) θ φ =
      angularLPlus (angularCasimir (separableMode f m)) θ φ := by
  have hcot : ContDiffAt ℝ 2 (fun s : ℝ ↦ ((Real.cos s / Real.sin s : ℝ) : ℂ)) θ :=
    contDiffAt_cot_ofReal hθ
  have hderiv_c2 : ContDiffAt ℝ 2 (deriv f) θ := hf.derivWithin (m := 2) (by norm_num)
  have hg : ContDiffAt ℝ 2
      (fun s ↦ deriv f s - (m : ℂ) * ((Real.cos s / Real.sin s : ℝ) : ℂ) * f s) θ :=
    hderiv_c2.sub ((contDiffAt_const.mul hcot).mul (hf.of_le (by norm_num)))
  have hgd := hg.differentiableAt (by norm_num)
  have hgd' := (hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcas_lp := angularCasimir_eq_lPlus_lMinus_separableMode (m := m + 1) (φ := φ) hgd hgd' hθ
  rw [← angularLPlus_separableMode_eq] at hcas_lp
  have hnhds : ∀ᶠ s in nhds θ, ∀ t : ℝ,
      angularLMinus (angularLPlus (separableMode f m)) s t =
        angularCasimir (separableMode f m) s t +
          (-((m : ℂ) ^ 2 + (m : ℂ))) * separableMode f m s t := by
    filter_upwards [contDiffAt_three_deriv_nhds hf, isOpen_Ioo.mem_nhds hθ] with s ⟨hs, hs'⟩ hsI t
    have hfac := angularCasimir_eq_lMinus_lPlus_separableMode (m := m) (φ := t) hs hs' hsI
    have hLz : angularLz (separableMode f m) = fun u v ↦ (m : ℂ) * separableMode f m u v := by
      ext u v
      exact angularLz_separableMode f m u v
    rw [hLz, angularLz_const_mul, angularLz_separableMode] at hfac
    linear_combination -hfac
  have hcas := differentiableAt_casimir_separableMode (m := m) (φ := φ) hf hθ
  have hsep_s : DifferentiableAt ℝ (fun s ↦ separableMode f m s φ) θ :=
    (hf.differentiableAt (by norm_num)).mul_const _
  have hsep_t : DifferentiableAt ℝ (fun t ↦ separableMode f m θ t) φ :=
    (hasDerivAt_exp_I_mul m φ).differentiableAt.const_mul _
  rw [hcas_lp, angularLPlus_congr_nhds hnhds,
    angularLPlus_add hcas.1 (hsep_s.const_mul _) hcas.2 (hsep_t.const_mul _),
    angularLPlus_const_mul]
  have hLz_lp : angularLz (angularLPlus (separableMode f m)) =
      fun s t ↦ ((m + 1 : ℝ) : ℂ) * angularLPlus (separableMode f m) s t := by
    ext s t
    rw [angularLPlus_separableMode_eq, angularLz_separableMode]
  rw [hLz_lp, angularLz_const_mul, angularLPlus_separableMode_eq, angularLz_separableMode]
  push_cast
  ring

/-! ### Section 4: Abstract $\mathfrak{so}(3) / \mathfrak{sl}_2$ Lie Algebra Bridge -/

section AbstractSl2

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Any non-zero angular momentum triple $(L_z, L_+, L_-)$ in `Module.End ℂ V` satisfying
$[L_z, L_+] = L_+$, $[L_z, L_-] = -L_-$, $[L_+, L_-] = 2 L_z$ forms an `IsSl2Triple` with
Cartan generator $H = 2 L_z$, raising operator $E = L_+$, and lowering operator $F = L_-$. -/
theorem isSl2Triple_of_angularMomentum {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Lz Lp Lm : Module.End ℂ V} (hLz : Lz ≠ 0)
    (h_z_p : ⁅Lz, Lp⁆ = Lp) (h_z_m : ⁅Lz, Lm⁆ = -Lm) (h_p_m : ⁅Lp, Lm⁆ = (2 : ℂ) • Lz) :
    IsSl2Triple ((2 : ℂ) • Lz) Lp Lm where
  h_ne_zero := smul_ne_zero (by norm_num) hLz
  lie_e_f := h_p_m
  lie_h_e_nsmul := by
    rw [smul_lie, h_z_p, two_smul, two_smul]
  lie_h_f_nsmul := by
    rw [smul_lie, h_z_m, smul_neg, two_smul, two_smul]

/-- Abstract Casimir factorization $L_x^2 + L_y^2 + L_z^2 = L_- L_+ + L_z^2 + L_z$ in
`Module.End ℂ V`. -/
theorem casimir_eq_lm_lp_add_lz_sq_add_lz {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Lz Lp Lm Lx Ly : Module.End ℂ V}
    (hLx : Lx = (1 / 2 : ℂ) • (Lp + Lm))
    (hLy : Ly = (1 / (2 * Complex.I)) • (Lp - Lm))
    (h_p_m : ⁅Lp, Lm⁆ = (2 : ℂ) • Lz) :
    Lx * Lx + Ly * Ly + Lz * Lz = Lm * Lp + Lz * Lz + Lz := by
  have hmul : Lp * Lm = Lm * Lp + (2 : ℂ) • Lz := by
    rw [Ring.lie_def, sub_eq_iff_eq_add] at h_p_m
    rw [h_p_m, add_comm]
  have hc1 : ((1 / 2 : ℂ) * (1 / 2 : ℂ)) = (1 / 4 : ℂ) := by norm_num
  have hc2 : ((1 / (2 * Complex.I)) * (1 / (2 * Complex.I))) = -(1 / 4 : ℂ) := by
    have hI0 : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp
    simp only [Complex.I_sq]
    ring
  rw [hLx, hLy, smul_mul_smul_comm, smul_mul_smul_comm, hc1, hc2]
  simp only [mul_add, add_mul, mul_sub, sub_mul, hmul, smul_add, smul_sub, neg_smul,
    smul_smul]
  module

/-- Abstract Casimir factorization $L_x^2 + L_y^2 + L_z^2 = L_+ L_- + L_z^2 - L_z$ in
`Module.End ℂ V`. -/
theorem casimir_eq_lp_lm_add_lz_sq_sub_lz {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Lz Lp Lm Lx Ly : Module.End ℂ V}
    (hLx : Lx = (1 / 2 : ℂ) • (Lp + Lm))
    (hLy : Ly = (1 / (2 * Complex.I)) • (Lp - Lm))
    (h_p_m : ⁅Lp, Lm⁆ = (2 : ℂ) • Lz) :
    Lx * Lx + Ly * Ly + Lz * Lz = Lp * Lm + Lz * Lz - Lz := by
  rw [casimir_eq_lm_lp_add_lz_sq_add_lz hLx hLy h_p_m]
  rw [Ring.lie_def] at h_p_m
  have h1 : Lm * Lp = Lp * Lm - (2 : ℂ) • Lz := by
    rw [← h_p_m]
    abel
  rw [h1]
  module

/-- The abstract Casimir operator commutes with $L_z$. -/
theorem lie_casimir_lz {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Lz Lp Lm Lx Ly : Module.End ℂ V}
    (hLx : Lx = (1 / 2 : ℂ) • (Lp + Lm))
    (hLy : Ly = (1 / (2 * Complex.I)) • (Lp - Lm))
    (h_z_p : ⁅Lz, Lp⁆ = Lp) (h_z_m : ⁅Lz, Lm⁆ = -Lm) (h_p_m : ⁅Lp, Lm⁆ = (2 : ℂ) • Lz) :
    ⁅Lx * Lx + Ly * Ly + Lz * Lz, Lz⁆ = 0 := by
  rw [casimir_eq_lm_lp_add_lz_sq_add_lz hLx hLy h_p_m]
  rw [Ring.lie_def] at h_z_p h_z_m ⊢
  have hzp : Lz * Lp = Lp * Lz + Lp := by
    rw [sub_eq_iff_eq_add] at h_z_p
    rw [h_z_p, add_comm]
  have hzm : Lz * Lm = Lm * Lz - Lm := by
    rw [sub_eq_iff_eq_add] at h_z_m
    rw [h_z_m]
    abel
  calc
    (Lm * Lp + Lz * Lz + Lz) * Lz - Lz * (Lm * Lp + Lz * Lz + Lz)
      = Lm * (Lp * Lz) - (Lz * Lm) * Lp := by noncomm_ring
    _ = Lm * (Lp * Lz) - (Lm * Lz - Lm) * Lp := by rw [hzm]
    _ = Lm * (Lp * Lz - Lz * Lp + Lp) := by noncomm_ring
    _ = Lm * (Lp * Lz - (Lp * Lz + Lp) + Lp) := by rw [hzp]
    _ = 0 := by noncomm_ring

/-- The abstract Casimir operator commutes with $L_+$. -/
theorem lie_casimir_lp {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Lz Lp Lm Lx Ly : Module.End ℂ V}
    (hLx : Lx = (1 / 2 : ℂ) • (Lp + Lm))
    (hLy : Ly = (1 / (2 * Complex.I)) • (Lp - Lm))
    (h_z_p : ⁅Lz, Lp⁆ = Lp) (h_p_m : ⁅Lp, Lm⁆ = (2 : ℂ) • Lz) :
    ⁅Lx * Lx + Ly * Ly + Lz * Lz, Lp⁆ = 0 := by
  rw [casimir_eq_lm_lp_add_lz_sq_add_lz hLx hLy h_p_m]
  rw [Ring.lie_def] at h_z_p h_p_m ⊢
  have hzp : Lz * Lp = Lp * Lz + Lp := by
    rw [sub_eq_iff_eq_add] at h_z_p
    rw [h_z_p, add_comm]
  have hpm : Lm * Lp = Lp * Lm - (Lz + Lz) := by
    rw [two_smul] at h_p_m
    rw [← h_p_m]
    abel
  calc
    (Lm * Lp + Lz * Lz + Lz) * Lp - Lp * (Lm * Lp + Lz * Lz + Lz)
      = (Lm * Lp - Lp * Lm) * Lp + Lz * (Lz * Lp) + Lz * Lp - Lp * (Lz * Lz) - Lp * Lz := by
          noncomm_ring
    _ = (-(Lz + Lz)) * Lp + Lz * (Lp * Lz + Lp) + (Lp * Lz + Lp) - Lp * (Lz * Lz) - Lp * Lz := by
          rw [hpm, hzp]
          noncomm_ring
    _ = (Lz * Lp) * Lz - Lz * Lp - Lp * (Lz * Lz) + Lp := by noncomm_ring
    _ = (Lp * Lz + Lp) * Lz - (Lp * Lz + Lp) - Lp * (Lz * Lz) + Lp := by rw [hzp]
    _ = 0 := by noncomm_ring

/-- The abstract Casimir operator commutes with $L_-$. -/
theorem lie_casimir_lm {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Lz Lp Lm Lx Ly : Module.End ℂ V}
    (hLx : Lx = (1 / 2 : ℂ) • (Lp + Lm))
    (hLy : Ly = (1 / (2 * Complex.I)) • (Lp - Lm))
    (h_z_m : ⁅Lz, Lm⁆ = -Lm) (h_p_m : ⁅Lp, Lm⁆ = (2 : ℂ) • Lz) :
    ⁅Lx * Lx + Ly * Ly + Lz * Lz, Lm⁆ = 0 := by
  rw [casimir_eq_lp_lm_add_lz_sq_sub_lz hLx hLy h_p_m]
  rw [Ring.lie_def] at h_z_m h_p_m ⊢
  have hzm : Lz * Lm = Lm * Lz - Lm := by
    rw [sub_eq_iff_eq_add] at h_z_m
    rw [h_z_m]
    abel
  have hpm : Lp * Lm = Lm * Lp + (Lz + Lz) := by
    rw [two_smul, sub_eq_iff_eq_add] at h_p_m
    rw [h_p_m, add_comm]
  calc
    (Lp * Lm + Lz * Lz - Lz) * Lm - Lm * (Lp * Lm + Lz * Lz - Lz)
      = (Lp * Lm - Lm * Lp) * Lm + Lz * (Lz * Lm) - Lz * Lm - Lm * (Lz * Lz) + Lm * Lz := by
          noncomm_ring
    _ = (Lz + Lz) * Lm + Lz * (Lm * Lz - Lm) - (Lm * Lz - Lm) - Lm * (Lz * Lz) + Lm * Lz := by
          rw [hpm, hzm]
          noncomm_ring
    _ = (Lz * Lm) * Lz + Lz * Lm - Lm * (Lz * Lz) + Lm := by noncomm_ring
    _ = (Lm * Lz - Lm) * Lz + (Lm * Lz - Lm) - Lm * (Lz * Lz) + Lm := by rw [hzm]
    _ = 0 := by noncomm_ring

end AbstractSl2

/-! ### Section 5: Canonical Bridge to `SphericalHarmonic.sphericalHarmonic` -/

/-- Physics-convention complex spherical harmonic $Y_\ell^m(\theta, \phi)$ (polar angle $\theta$,
azimuth $\phi$), obtained by swapping the `(azimuth, polar)` arguments of
`SphericalHarmonic.sphericalHarmonic`. -/
def sphericalHarmonicMode (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) : ℂ :=
  SphericalHarmonic.sphericalHarmonic ℓ m φ θ

/-- Definitional unfolding of `sphericalHarmonicMode`. -/
theorem sphericalHarmonicMode_def (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) :
    sphericalHarmonicMode ℓ m θ φ = SphericalHarmonic.sphericalHarmonic ℓ m φ θ := by rfl

/-- `sphericalHarmonicMode ℓ m` is a `separableMode` with integer weight `m`. -/
theorem sphericalHarmonicMode_eq_separableMode (ℓ : ℕ) (m : ℤ) :
    sphericalHarmonicMode ℓ m =
      separableMode
        (fun θ ↦ ((SphericalHarmonic.normFactor ℓ m *
          Real.assocLegendre ℓ m (Real.cos θ) : ℝ) : ℂ))
        (m : ℝ) := by
  ext θ φ
  rw [sphericalHarmonicMode_def, SphericalHarmonic.sphericalHarmonic_def, separableMode_def]
  simp only [Complex.ofReal_intCast]

/-- Eigenvalue relation $L_z Y_\ell^m = m Y_\ell^m$. -/
theorem angularLz_sphericalHarmonicMode (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) :
    angularLz (sphericalHarmonicMode ℓ m) θ φ = (m : ℂ) * sphericalHarmonicMode ℓ m θ φ := by
  rw [sphericalHarmonicMode_eq_separableMode, angularLz_separableMode, Complex.ofReal_intCast]

/-- Raising ladder relation
$L_+ Y_\ell^m = \sqrt{\ell(\ell+1) - m(m+1)}\, Y_\ell^{m+1}$ on $\theta \in (0, \pi)$. -/
theorem angularLPlus_sphericalHarmonicMode {ℓ : ℕ} {m : ℤ} (hm : -(ℓ : ℤ) ≤ m)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    angularLPlus (sphericalHarmonicMode ℓ m) θ φ =
      ((Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1)) : ℝ) : ℂ) *
        sphericalHarmonicMode ℓ (m + 1) θ φ := by
  simp only [angularLPlus_def, sphericalHarmonicMode_def]
  rw [SphericalHarmonic.deriv_sphericalHarmonic_phi hm φ hθ,
    SphericalHarmonic.deriv_sphericalHarmonic_theta ℓ m φ θ]
  have hsq : ((ℓ : ℝ) - (m : ℝ)) * ((ℓ : ℝ) + (m : ℝ) + 1) =
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1) := by ring
  rw [hsq]
  have hexp : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add, show Complex.I * (φ : ℂ) + -Complex.I * (φ : ℂ) = 0 by ring,
      Complex.exp_zero]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination
    Complex.exp (Complex.I * (φ : ℂ)) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) *
      (m : ℂ) * SphericalHarmonic.sphericalHarmonic ℓ m φ θ * hI +
    ((Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1)) : ℝ) : ℂ) *
      SphericalHarmonic.sphericalHarmonic ℓ (m + 1) φ θ * hexp

/-- Lowering ladder relation
$L_- Y_\ell^m = \sqrt{\ell(\ell+1) - m(m-1)}\, Y_\ell^{m-1}$ on $\theta \in (0, \pi)$. -/
theorem angularLMinus_sphericalHarmonicMode {ℓ : ℕ} {m : ℤ} (hm : m ≤ (ℓ : ℤ))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    angularLMinus (sphericalHarmonicMode ℓ m) θ φ =
      ((Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1) - (m : ℝ) * ((m : ℝ) - 1)) : ℝ) : ℂ) *
        sphericalHarmonicMode ℓ (m - 1) θ φ := by
  have hm' : -(ℓ : ℤ) ≤ -m := by omega
  have hlp := congrArg star (angularLPlus_sphericalHarmonicMode hm' hθ φ)
  rw [star_angularLPlus] at hlp
  have hstar_fn : (fun s t ↦ star (sphericalHarmonicMode ℓ (-m) s t)) =
      fun s t ↦ ((-1 : ℂ) ^ m) * sphericalHarmonicMode ℓ m s t := by
    ext s t
    exact SphericalHarmonic.star_sphericalHarmonic_neg ℓ m t s
  rw [hstar_fn, angularLMinus_const_mul] at hlp
  have hstar_rhs : star (sphericalHarmonicMode ℓ (-m + 1) θ φ) =
      ((-1 : ℂ) ^ (m - 1)) * sphericalHarmonicMode ℓ (m - 1) θ φ := by
    rw [show (-m + 1 : ℤ) = -(m - 1) by omega]
    exact SphericalHarmonic.star_sphericalHarmonic_neg ℓ (m - 1) φ θ
  rw [star_mul', hstar_rhs, Complex.star_def, Complex.conj_ofReal] at hlp
  have hrad : (ℓ : ℝ) * ((ℓ : ℝ) + 1) - ((-m : ℤ) : ℝ) * (((-m : ℤ) : ℝ) + 1) =
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) - (m : ℝ) * ((m : ℝ) - 1) := by
    push_cast
    ring
  rw [hrad] at hlp
  have hsign : (-1 : ℂ) ^ (m - 1) = -((-1 : ℂ) ^ m) := by
    rw [zpow_sub_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    norm_num
  rw [hsign] at hlp
  have hne : -((-1 : ℂ) ^ m) ≠ 0 := neg_ne_zero.mpr (zpow_ne_zero m (by norm_num))
  have hlp' : -((-1 : ℂ) ^ m) * angularLMinus (sphericalHarmonicMode ℓ m) θ φ =
      -((-1 : ℂ) ^ m) *
        (((Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1) - (m : ℝ) * ((m : ℝ) - 1)) : ℝ) : ℂ) *
          sphericalHarmonicMode ℓ (m - 1) θ φ) := by
    linear_combination hlp
  exact mul_left_cancel₀ hne hlp'

/-- Highest-weight annihilation $L_+ Y_\ell^\ell = 0$ on $\theta \in (0, \pi)$. -/
theorem angularLPlus_sphericalHarmonicMode_highest (ℓ : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    angularLPlus (sphericalHarmonicMode ℓ (ℓ : ℤ)) θ φ = 0 := by
  rw [angularLPlus_sphericalHarmonicMode (by omega) hθ φ]
  simp

/-- Lowest-weight annihilation $L_- Y_\ell^{-\ell} = 0$ on $\theta \in (0, \pi)$. -/
theorem angularLMinus_sphericalHarmonicMode_lowest (ℓ : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    angularLMinus (sphericalHarmonicMode ℓ (-(ℓ : ℤ))) θ φ = 0 := by
  rw [angularLMinus_sphericalHarmonicMode (by omega) hθ φ]
  have h0 :
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) - (((-(ℓ : ℤ) : ℤ) : ℝ)) * (((-(ℓ : ℤ) : ℤ) : ℝ) - 1) = 0 := by
    simp only [Int.cast_neg, Int.cast_natCast]
    ring
  rw [h0]
  simp

private lemma contDiff_poly_eval (p : Polynomial ℝ) :
    ContDiff ℝ 2 (fun x : ℝ ↦ p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [Polynomial.eval_add] using hp.add hq
  | monomial n a => simpa [Polynomial.eval_monomial] using contDiff_const.mul (contDiff_id.pow n)

private lemma contDiffAt_assocLegendre_cos (ℓ : ℕ) (m : ℤ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    ContDiffAt ℝ 2
      (fun t ↦ ((SphericalHarmonic.normFactor ℓ m *
        Real.assocLegendre ℓ m (Real.cos t) : ℝ) : ℂ)) θ := by
  have heq : (fun t ↦ ((SphericalHarmonic.normFactor ℓ m *
      Real.assocLegendre ℓ m (Real.cos t) : ℝ) : ℂ)) =ᶠ[nhds θ]
      (fun t ↦ ((SphericalHarmonic.normFactor ℓ m *
        ((if 0 ≤ m then (-1 : ℝ) ^ m.natAbs
          else ((ℓ - m.natAbs).factorial : ℝ) / ((ℓ + m.natAbs).factorial : ℝ)) *
          Real.sin t ^ m.natAbs *
          ((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre ℓ)).eval
            (Real.cos t)) : ℝ) : ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
    rw [Real.assocLegendre_cos ℓ m (Set.Ioo_subset_Icc_self ht)]
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have hpoly : ContDiff ℝ 2 (fun t : ℝ ↦
      ((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre ℓ)).eval (Real.cos t)) :=
    (contDiff_poly_eval ((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre ℓ))).comp
      (Real.contDiff_cos (n := 2))
  have hsin : ContDiff ℝ 2 (fun t : ℝ ↦ Real.sin t ^ m.natAbs) :=
    (Real.contDiff_sin (n := 2)).pow m.natAbs
  have hreal : ContDiff ℝ 2 (fun t : ℝ ↦
      SphericalHarmonic.normFactor ℓ m *
        ((if 0 ≤ m then (-1 : ℝ) ^ m.natAbs
          else ((ℓ - m.natAbs).factorial : ℝ) / ((ℓ + m.natAbs).factorial : ℝ)) *
          Real.sin t ^ m.natAbs *
          ((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre ℓ)).eval
            (Real.cos t))) :=
    contDiff_const.mul ((contDiff_const.mul hsin).mul hpoly)
  exact (Complex.ofRealCLM.contDiff.comp hreal).contDiffAt

/-- Casimir eigenvalue relation $\mathrm{L}^2 Y_\ell^m = \ell(\ell+1) Y_\ell^m$ on
$\theta \in (0, \pi)$ for $|m| \le \ell$. -/
theorem angularCasimir_sphericalHarmonicMode {ℓ : ℕ} {m : ℤ} (hm : |m| ≤ (ℓ : ℤ))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    angularCasimir (sphericalHarmonicMode ℓ m) θ φ =
      (((ℓ : ℝ) * ((ℓ : ℝ) + 1) : ℝ) : ℂ) * sphericalHarmonicMode ℓ m θ φ := by
  have hm_lo : -(ℓ : ℤ) ≤ m := neg_le_of_abs_le hm
  have hm_hi : m ≤ (ℓ : ℤ) := le_of_abs_le hm
  have hc2 := contDiffAt_assocLegendre_cos ℓ m hθ
  have hf := hc2.differentiableAt (by norm_num)
  have hf' := (hc2.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfac := angularCasimir_eq_lMinus_lPlus_separableMode (m := (m : ℝ)) (φ := φ) hf hf' hθ
  rw [← sphericalHarmonicMode_eq_separableMode] at hfac
  have hLz : angularLz (sphericalHarmonicMode ℓ m) =
      fun s t ↦ (m : ℂ) * sphericalHarmonicMode ℓ m s t := by
    ext s t
    exact angularLz_sphericalHarmonicMode ℓ m s t
  rw [hLz, angularLz_const_mul, angularLz_sphericalHarmonicMode] at hfac
  have hlp_eq : ∀ s ∈ Set.Ioo 0 π, ∀ t : ℝ,
      angularLPlus (sphericalHarmonicMode ℓ m) s t =
        ((Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1)) : ℝ) : ℂ) *
          sphericalHarmonicMode ℓ (m + 1) s t :=
    fun s hs t ↦ angularLPlus_sphericalHarmonicMode hm_lo hs t
  rw [angularLMinus_congr_polar hθ hlp_eq, angularLMinus_const_mul] at hfac
  rcases eq_or_lt_of_le hm_hi with rfl | hlt
  · have hzero : (ℓ : ℝ) * ((ℓ : ℝ) + 1) - ((ℓ : ℤ) : ℝ) * (((ℓ : ℤ) : ℝ) + 1) = 0 := by
      push_cast
      ring
    rw [hzero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, zero_add] at hfac
    rw [hfac]
    push_cast
    ring
  · have hm1 : m + 1 ≤ (ℓ : ℤ) := by omega
    rw [angularLMinus_sphericalHarmonicMode hm1 hθ φ, show (m + 1 - 1 : ℤ) = m by omega] at hfac
    have hrad_eq : (ℓ : ℝ) * ((ℓ : ℝ) + 1) - ((m + 1 : ℤ) : ℝ) * (((m + 1 : ℤ) : ℝ) - 1) =
        (ℓ : ℝ) * ((ℓ : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1) := by
      push_cast
      ring
    rw [hrad_eq] at hfac
    have hnonneg : 0 ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1) := by
      have h1 : (m : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hm_hi
      have h2 : -(ℓ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
      nlinarith
    have hmul_sq :
        ((Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1)) : ℝ) : ℂ) *
          ((Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1)) : ℝ) : ℂ) =
          (((ℓ : ℝ) * ((ℓ : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnonneg]
    rw [hfac]
    calc
      ((Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1)) : ℝ) : ℂ) *
          (((Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1)) : ℝ) : ℂ) *
            sphericalHarmonicMode ℓ m θ φ) +
          (m : ℂ) * ((m : ℂ) * sphericalHarmonicMode ℓ m θ φ) +
          (m : ℂ) * sphericalHarmonicMode ℓ m θ φ
        = (((ℓ : ℝ) * ((ℓ : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1) : ℝ) : ℂ) *
            sphericalHarmonicMode ℓ m θ φ +
          (m : ℂ) * ((m : ℂ) * sphericalHarmonicMode ℓ m θ φ) +
          (m : ℂ) * sphericalHarmonicMode ℓ m θ φ := by
            rw [← mul_assoc, hmul_sq]
      _ = (((ℓ : ℝ) * ((ℓ : ℝ) + 1) : ℝ) : ℂ) * sphericalHarmonicMode ℓ m θ φ := by
            push_cast
            ring

end Papers.arxiv_2512_20119
