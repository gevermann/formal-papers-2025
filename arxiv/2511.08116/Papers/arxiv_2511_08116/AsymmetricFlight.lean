module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander D. Kolesnik, "A diffusion model
   of surface soil pollution based on planar finite-velocity stochastic motion with random
   lifetime", arXiv:2511.08116, https://arxiv.org/abs/2511.08116v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Probability.Distributions.VonMises.Basic

/-!
# Asymmetric Planar Stochastic Motion and von Mises Angular Density

Formalization of the circular von Mises directional law in Section 6 of Alexander D. Kolesnik,
*A diffusion model of surface soil pollution based on planar finite-velocity stochastic motion
with random lifetime* (`arXiv:2511.08116v1`):

1. **Circular von Mises directional density** (`vonMisesAngularDensity`): the one-parameter
   family `χ_k(θ) = exp (k * cos θ) / (2 * π * I_0(k))` on `[-π, π)` modeling an asymmetric wind
   rose with concentration parameter `k ∈ ℝ`, bridged to `TauCeti.Probability.vonMisesPDFReal`.
2. **Positivity, uniform specialization, and unit normalization**: strict positivity for all
   `k, θ : ℝ`, specialization to the uniform circular density `1 / (2 * π)` at `k = 0`, evenness
   and `2 * π`-periodicity, and exact probability normalization `∫ θ in (-π)..π, χ_k(θ) = 1`.

## Main declarations

* `Papers.arxiv_2511_08116.vonMisesAngularDensity`,
  `Papers.arxiv_2511_08116.vonMisesAngularDensity_def`,
  `Papers.arxiv_2511_08116.vonMisesAngularDensity_eq_vonMisesPDFReal`:
  circular von Mises directional probability density `χ_k(θ)` and bridge to
  `TauCeti.Probability.vonMisesPDFReal`.
* `Papers.arxiv_2511_08116.vonMisesAngularDensity_pos`,
  `Papers.arxiv_2511_08116.vonMisesAngularDensity_zero`,
  `Papers.arxiv_2511_08116.vonMisesAngularDensity_neg`,
  `Papers.arxiv_2511_08116.vonMisesAngularDensity_add_two_pi`,
  `Papers.arxiv_2511_08116.integral_vonMisesAngularDensity`:
  positivity, uniform specialization at `k = 0`, reflection symmetry, `2 * π`-periodicity, and
  unit total mass on `[-π, π]`.

## Source correspondence

* `RandomLifetime.tex` (Section 6):
  - `\label{ADFgauss1}` (circular polar coordinate form): `vonMisesAngularDensity`,
    `vonMisesAngularDensity_eq_vonMisesPDFReal`, `vonMisesAngularDensity_pos`,
    `vonMisesAngularDensity_zero`, `vonMisesAngularDensity_neg`,
    `vonMisesAngularDensity_add_two_pi`, `integral_vonMisesAngularDensity`.

## Formalization Notes

None for Section 6.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Real

namespace Papers.arxiv_2511_08116

/-- Circular von Mises probability density `χ_k(θ) = exp (k * cos θ) / (2 * π * I_0(k))`
for angular direction `θ ∈ ℝ` and concentration parameter `k ∈ ℝ`. -/
def vonMisesAngularDensity (k θ : ℝ) : ℝ :=
  Real.exp (k * Real.cos θ) / (2 * Real.pi * Real.besselI 0 k)

/-- Unfolding formula for `vonMisesAngularDensity`. -/
theorem vonMisesAngularDensity_def (k θ : ℝ) :
    vonMisesAngularDensity k θ =
      Real.exp (k * Real.cos θ) / (2 * Real.pi * Real.besselI 0 k) := rfl

/-- Bridge between `vonMisesAngularDensity` (normalized with respect to Lebesgue measure on
`[-π, π]`) and `TauCeti.Probability.vonMisesPDFReal` (normalized with respect to the unit-mass
Haar measure on `AddCircle (2 * π)`). -/
theorem vonMisesAngularDensity_eq_vonMisesPDFReal (k θ : ℝ) :
    vonMisesAngularDensity k θ =
      TauCeti.Probability.vonMisesPDFReal (0 : ℝ) k θ / (2 * Real.pi) := by
  rw [vonMisesAngularDensity_def, TauCeti.Probability.vonMisesPDFReal_coe_coe, sub_zero, div_div]
  ring

/-- `vonMisesAngularDensity k θ` is strictly positive for all `k, θ : ℝ`. -/
theorem vonMisesAngularDensity_pos (k θ : ℝ) : 0 < vonMisesAngularDensity k θ := by
  rw [vonMisesAngularDensity_def]
  exact div_pos (Real.exp_pos _) (mul_pos (by positivity) (Real.besselI_zero_left_pos k))

/-- At concentration `k = 0`, the von Mises density reduces to the uniform density `1 / (2 * π)`
on `[-π, π)`. -/
@[simp]
theorem vonMisesAngularDensity_zero (θ : ℝ) :
    vonMisesAngularDensity 0 θ = 1 / (2 * Real.pi) := by
  rw [vonMisesAngularDensity_def, zero_mul, Real.exp_zero, Real.besselI_zero]
  simp

/-- Symmetry of `vonMisesAngularDensity k` under reflection `θ ↦ -θ`. -/
@[simp]
theorem vonMisesAngularDensity_neg (k θ : ℝ) :
    vonMisesAngularDensity k (-θ) = vonMisesAngularDensity k θ := by
  simp only [vonMisesAngularDensity_def, Real.cos_neg]

/-- `2 * π`-periodicity of `vonMisesAngularDensity k` in the angle `θ`. -/
theorem vonMisesAngularDensity_add_two_pi (k θ : ℝ) :
    vonMisesAngularDensity k (θ + 2 * Real.pi) = vonMisesAngularDensity k θ := by
  simp only [vonMisesAngularDensity_def, Real.cos_add_two_pi]

/-- Total probability mass of the von Mises density over `[-π, π]` equals `1` for every
concentration parameter `k : ℝ`. -/
theorem integral_vonMisesAngularDensity (k : ℝ) :
    (∫ θ in (-Real.pi)..Real.pi, vonMisesAngularDensity k θ) = 1 := by
  have h0 := Real.integral_exp_mul_cos_mul_cos k 0
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at h0
  simp_rw [vonMisesAngularDensity_def, div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, h0]
  have hI0 : Real.besselI 0 k ≠ 0 := (Real.besselI_zero_left_pos k).ne'
  field_simp [Real.pi_ne_zero, hI0]

end Papers.arxiv_2511_08116
