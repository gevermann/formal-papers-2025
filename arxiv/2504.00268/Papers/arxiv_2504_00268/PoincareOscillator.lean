module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Ernesto Alvarez, Mariano Rodriguez
   Ricard, "The Krylov-Bogoliuvob-Mitropolsky averaging method for polynomial dynamical
   systems", arXiv:2504.00268, https://arxiv.org/abs/2504.00268. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PeriodicPoincare
public import Papers.arxiv_2504_00268.KBMAveraging

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Polar Poincaré Return-Map Expansion for the Perturbed Oscillator

Develops the first-order quadratic polar profile, uniform polar vector-field bounds, strict
monotonicity of the scalar Poincaré return map, and quantitative second-order trajectory and
return-map asymptotic expansions for the rescaled perturbed planar oscillator `\eqref{varsigma2}`
in `arXiv:2504.00268`.

All proofs use standard Lean axioms only.

## Main declarations

* `Papers.arxiv_2504_00268.quadPolarProfile`: explicit $2\pi$-periodic antiderivative of the
  first-order quadratic polar perturbation $-Q(\phi)\sin\phi$, together with
  `hasDerivAt_quadPolarProfile`, `quadPolarProfile_zero`, `quadPolarProfile_two_pi`,
  `quadPolarProfile_periodic`, and `integral_quadPolarProfile_mul_quad_sin_eq_zero`.
* `Papers.arxiv_2504_00268.integral_oscillator_lead_eq`: exact evaluation of the leading
  second-order return-map integrand over $[0, 2\pi]$ in terms of `p3EffIntegral`.
* `Papers.arxiv_2504_00268.strictMono_poincareReturnMap_of_lipschitz`: strict monotonicity of
  the scalar period-$2\pi$ Poincaré return map under uniform spatial Lipschitz regularity.
* `Papers.arxiv_2504_00268.oscillatorPert_polar_bounds`: uniform amplitude, denominator,
  continuity, and spatial Lipschitz bounds for the clamped polar oscillator vector field.
* `Papers.arxiv_2504_00268.oscillator_traj_quad_expansion`: $O(\varepsilon^2)$ polar trajectory
  expansion around $r + \varepsilon r^2 \Phi(\phi)$ on $[0, 2\pi]$.
* `Papers.arxiv_2504_00268.oscillator_return_asymptotic`: $O(\varepsilon^3)$ single-trajectory
  return-map asymptotic expansion at $\phi = 2\pi$.

## Source correspondence

- `Template.tex` (`arXiv:2504.00268`):
  - Section 2 (`\label{varsigma2}`, `\label{3rdLC}`): `quadPolarProfile`,
    `integral_oscillator_lead_eq`, `oscillatorPert_polar_bounds`,
    `oscillator_traj_quad_expansion`, `oscillator_return_asymptotic`.
-/

public section

open Filter Function intervalIntegral Matrix Metric Real Set Topology
open scoped NNReal

namespace Papers.arxiv_2504_00268

/-! ### 1. First-Order Quadratic Polar Profile and Exact Integrals -/

/-- Explicit $2\pi$-periodic trigonometric antiderivative $\Phi(\phi)$ solving
$\Phi'(\phi) = -\frac{1}{\delta}(\mathcal{G}_2 \cdot \Lambda_2(\cos\phi, -\sqrt{\delta}\sin\phi))
\sin\phi$ with $\Phi(0) = \Phi(2\pi) = 0$. -/
noncomputable def quadPolarProfile (G₂ : Fin 3 → ℝ) (δ φ : ℝ) : ℝ :=
  let a₀ := G₂ 0 / δ
  let a₁ := G₂ 1 * Real.sqrt δ / δ
  let a₂ := G₂ 2 * Real.sqrt δ ^ 2 / δ
  ((a₀ - a₂) / 3) * (cos φ ^ 3 - 1) + (a₁ / 3) * sin φ ^ 3 + a₂ * (cos φ - 1)

theorem quadPolarProfile_def (G₂ : Fin 3 → ℝ) (δ : ℝ) :
    quadPolarProfile G₂ δ = fun φ ↦
      let a₀ := G₂ 0 / δ
      let a₁ := G₂ 1 * Real.sqrt δ / δ
      let a₂ := G₂ 2 * Real.sqrt δ ^ 2 / δ
      ((a₀ - a₂) / 3) * (cos φ ^ 3 - 1) + (a₁ / 3) * sin φ ^ 3 + a₂ * (cos φ - 1) := by
  rfl

@[simp] theorem quadPolarProfile_apply (G₂ : Fin 3 → ℝ) (δ φ : ℝ) :
    quadPolarProfile G₂ δ φ =
      ((G₂ 0 / δ - G₂ 2 * Real.sqrt δ ^ 2 / δ) / 3) * (cos φ ^ 3 - 1) +
        (G₂ 1 * Real.sqrt δ / δ / 3) * sin φ ^ 3 +
        (G₂ 2 * Real.sqrt δ ^ 2 / δ) * (cos φ - 1) := by
  rfl

theorem quadPolarProfile_zero (G₂ : Fin 3 → ℝ) (δ : ℝ) :
    quadPolarProfile G₂ δ 0 = 0 := by
  simp [quadPolarProfile_apply]

theorem quadPolarProfile_two_pi (G₂ : Fin 3 → ℝ) (δ : ℝ) :
    quadPolarProfile G₂ δ (2 * π) = 0 := by
  simp [quadPolarProfile_apply, cos_two_pi, sin_two_pi]

theorem quadPolarProfile_periodic (G₂ : Fin 3 → ℝ) (δ φ : ℝ) :
    quadPolarProfile G₂ δ (φ + 2 * π) = quadPolarProfile G₂ δ φ := by
  simp [quadPolarProfile_apply, cos_add_two_pi, sin_add_two_pi]

private lemma quadPolar_expand (G₂ : Fin 3 → ℝ) (δ φ : ℝ) :
    (1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ)) =
      (G₂ 0 / δ) * cos φ ^ 2 - (G₂ 1 * Real.sqrt δ / δ) * cos φ * sin φ +
        (G₂ 2 * Real.sqrt δ ^ 2 / δ) * sin φ ^ 2 := by
  simp [dotProduct, Fin.sum_univ_three, monomialVec_apply]
  ring

/-- Derivative of `quadPolarProfile G₂ δ`: its derivative is precisely `-Q G₂ δ φ * sin φ`. -/
theorem hasDerivAt_quadPolarProfile (G₂ : Fin 3 → ℝ) (δ φ : ℝ) :
    HasDerivAt (quadPolarProfile G₂ δ)
      (-((1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))) * sin φ) φ := by
  set a₀ := G₂ 0 / δ
  set a₁ := G₂ 1 * Real.sqrt δ / δ
  set a₂ := G₂ 2 * Real.sqrt δ ^ 2 / δ
  have h1 : HasDerivAt (fun ψ ↦ ((a₀ - a₂) / 3) * (cos ψ ^ 3 - 1))
      (((a₀ - a₂) / 3) * (3 * cos φ ^ 2 * -sin φ)) φ := by
    have hc : HasDerivAt (fun ψ ↦ cos ψ ^ 3 - 1) (3 * cos φ ^ 2 * -sin φ) φ := by
      simpa using ((hasDerivAt_cos φ).pow 3).sub_const 1
    exact hc.const_mul _
  have h2 : HasDerivAt (fun ψ ↦ (a₁ / 3) * sin ψ ^ 3)
      ((a₁ / 3) * (3 * sin φ ^ 2 * cos φ)) φ := by
    have hs : HasDerivAt (fun ψ ↦ sin ψ ^ 3) (3 * sin φ ^ 2 * cos φ) φ := by
      simpa only [Function.comp_def, Nat.cast_ofNat, Nat.add_one_sub_one] using
        (hasDerivAt_pow 3 (sin φ)).comp φ (hasDerivAt_sin φ)
    exact hs.const_mul _
  have h3 : HasDerivAt (fun ψ ↦ a₂ * (cos ψ - 1)) (a₂ * -sin φ) φ :=
    ((hasDerivAt_cos φ).sub_const 1).const_mul a₂
  refine ((h1.add h2).add h3).congr_deriv ?_
  rw [quadPolar_expand]
  linear_combination a₂ * sin φ * sin_sq_add_cos_sq φ

/-- Vanishing of the first-order cross-term integral
$\int_0^{2\pi} \Phi(\phi) (-Q(\phi)\sin\phi)\,d\phi = 0$, obtained immediately by the fundamental
theorem of calculus on $\Phi(\phi)^2 / 2$. -/
theorem integral_quadPolarProfile_mul_quad_sin_eq_zero (G₂ : Fin 3 → ℝ) (δ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * π),
      quadPolarProfile G₂ δ φ *
        (-((1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))) * sin φ) = 0 := by
  let F : ℝ → ℝ := fun φ ↦ quadPolarProfile G₂ δ φ ^ 2 / 2
  have hderiv : ∀ φ, HasDerivAt F
      (quadPolarProfile G₂ δ φ *
        (-((1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))) * sin φ)) φ := by
    intro φ
    have hsq := ((hasDerivAt_quadPolarProfile G₂ δ φ).pow 2).div_const 2
    refine hsq.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hcont : Continuous (fun φ ↦ quadPolarProfile G₂ δ φ *
      (-((1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))) * sin φ)) := by
    have hq : Continuous (fun φ ↦
        (1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))) := by
      simp_rw [quadPolar_expand]
      exact ((continuous_const.mul (continuous_cos.pow 2)).sub
        ((continuous_const.mul continuous_cos).mul continuous_sin)).add
        (continuous_const.mul (continuous_sin.pow 2))
    have hΦ : Continuous (quadPolarProfile G₂ δ) := by
      rw [quadPolarProfile_def]
      exact ((continuous_const.mul ((continuous_cos.pow 3).sub continuous_const)).add
        (continuous_const.mul (continuous_sin.pow 3))).add
        (continuous_const.mul (continuous_cos.sub continuous_const))
    exact hΦ.mul (hq.neg.mul continuous_sin)
  rw [integral_eq_sub_of_hasDerivAt (fun φ _ ↦ hderiv φ) (hcont.intervalIntegrable _ _)]
  simp [F]

private lemma integral_sin_sq_two_pi_loc :
    ∫ φ in (0 : ℝ)..(2 * π), sin φ ^ 2 = π := by
  let F : ℝ → ℝ := fun φ ↦ φ / 2 - sin φ * cos φ / 2
  have hderiv : ∀ φ, HasDerivAt F (sin φ ^ 2) φ := fun φ ↦ by
    have hp := ((hasDerivAt_sin φ).mul (hasDerivAt_cos φ)).div_const 2
    refine (((hasDerivAt_id φ).div_const 2).sub hp).congr_deriv ?_
    linear_combination -(sin_sq_add_cos_sq φ) / 2
  rw [integral_eq_sub_of_hasDerivAt (fun φ _ ↦ hderiv φ)
    ((by fun_prop : Continuous fun φ ↦ sin φ ^ 2).intervalIntegrable _ _)]
  simp [F, sin_two_pi]

private lemma integral_quad_sq_sin_cos_two_pi (G₂ : Fin 3 → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ φ in (0 : ℝ)..(2 * π),
      -((1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))) ^ 2 *
        sin φ * cos φ =
      2 * π * ((G₂ 1 / (8 * δ * Real.sqrt δ)) * (G₂ 0 + δ * G₂ 2)) := by
  have hsq : Real.sqrt δ ^ 2 / δ = 1 := by
    rw [Real.sq_sqrt hδ.le, div_self hδ.ne']
  have heq : (fun φ ↦
      -((1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))) ^ 2 *
        sin φ * cos φ) =
      fun φ ↦ -((G₂ 0 / δ) * cos φ ^ 2 - (G₂ 1 * Real.sqrt δ / δ) * cos φ * sin φ +
        G₂ 2 * sin φ ^ 2) ^ 2 * sin φ * cos φ := by
    ext φ
    rw [quadPolar_expand, show G₂ 2 * Real.sqrt δ ^ 2 / δ = G₂ 2 * (Real.sqrt δ ^ 2 / δ) by ring,
      hsq, mul_one]
  rw [heq, integral_quad_bautin_interaction]
  have hsδ : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  have hsq' : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
  field_simp [hδ.ne', hsδ]
  rw [hsq']

/-! ### 2. Quantitative Polar Poincaré Return-Map Expansion -/

/-- The absolute value of `Real.sign x` is at most `1`. -/
theorem abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [Real.sign_of_neg h]
  · simp [Real.sign_zero]
  · simp [Real.sign_of_pos h]

/-- Multiplying `Real.sign x` by `|x|` recovers `x`. -/
theorem sign_mul_abs (x : ℝ) : Real.sign x * |x| = x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp [Real.sign_zero]
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

/-- Quantitative difference bound for quotients with denominators bounded away from `0` by `m`. -/
theorem abs_div_sub_div_le {a₁ a₂ b₁ b₂ m : ℝ} (hm : 0 < m) (hb₁ : m ≤ |b₁|)
    (hb₂ : m ≤ |b₂|) :
    |a₂ / b₂ - a₁ / b₁| ≤ (|a₂ - a₁| * |b₁| + |a₁| * |b₂ - b₁|) / m ^ 2 := by
  have hb₁0 : b₁ ≠ 0 := abs_pos.mp (hm.trans_le hb₁)
  have hb₂0 : b₂ ≠ 0 := abs_pos.mp (hm.trans_le hb₂)
  have hsub : a₂ / b₂ - a₁ / b₁ = ((a₂ - a₁) * b₁ - a₁ * (b₂ - b₁)) / (b₁ * b₂) := by
    field_simp [hb₁0, hb₂0]; ring
  rw [hsub, abs_div, abs_mul]
  have hnum : |(a₂ - a₁) * b₁ - a₁ * (b₂ - b₁)| ≤ |a₂ - a₁| * |b₁| + |a₁| * |b₂ - b₁| := by
    calc |(a₂ - a₁) * b₁ - a₁ * (b₂ - b₁)|
      _ ≤ |(a₂ - a₁) * b₁| + |a₁ * (b₂ - b₁)| := abs_sub _ _
      _ = |a₂ - a₁| * |b₁| + |a₁| * |b₂ - b₁| := by rw [abs_mul, abs_mul]
  have hden : m ^ 2 ≤ |b₁| * |b₂| := by
    rw [sq]; exact mul_le_mul hb₁ hb₂ hm.le (abs_nonneg b₁)
  have hden_pos : 0 < |b₁| * |b₂| := mul_pos (hm.trans_le hb₁) (hm.trans_le hb₂)
  exact (div_le_div_of_nonneg_right hnum hden_pos.le).trans
    (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hm) hden)

private lemma cubicPolar_expand (G₃ : Fin 4 → ℝ) (δ φ : ℝ) :
    (1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ)) =
      (G₃ 0 / δ) * cos φ ^ 3 - (G₃ 1 * Real.sqrt δ / δ) * (cos φ ^ 2 * sin φ) +
        (G₃ 2 * Real.sqrt δ ^ 2 / δ) * (cos φ * sin φ ^ 2) -
        (G₃ 3 * Real.sqrt δ ^ 3 / δ) * sin φ ^ 3 := by
  simp [dotProduct, Fin.sum_univ_four, monomialVec_apply]
  ring

/-- Continuity in angle `φ` of the scaled quadratic polar factor `Q(φ)`. -/
theorem continuous_quadPolar (G₂ : Fin 3 → ℝ) (δ : ℝ) :
    Continuous (fun φ ↦ (1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))) := by
  simp_rw [quadPolar_expand]
  exact ((continuous_const.mul (continuous_cos.pow 2)).sub
    ((continuous_const.mul continuous_cos).mul continuous_sin)).add
    (continuous_const.mul (continuous_sin.pow 2))

/-- Continuity in angle `φ` of the scaled cubic polar factor `R(φ)`. -/
theorem continuous_cubicPolar (G₃ : Fin 4 → ℝ) (δ : ℝ) :
    Continuous (fun φ ↦ (1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ))) := by
  simp_rw [cubicPolar_expand]
  exact (((continuous_const.mul (continuous_cos.pow 3)).sub
    (continuous_const.mul ((continuous_cos.pow 2).mul continuous_sin))).add
    (continuous_const.mul (continuous_cos.mul (continuous_sin.pow 2)))).sub
    (continuous_const.mul (continuous_sin.pow 3))

/-- Continuity of the first-order quadratic polar antiderivative `quadPolarProfile G₂ δ`. -/
theorem continuous_quadPolarProfile (G₂ : Fin 3 → ℝ) (δ : ℝ) :
    Continuous (quadPolarProfile G₂ δ) := by
  rw [quadPolarProfile_def]
  exact ((continuous_const.mul ((continuous_cos.pow 3).sub continuous_const)).add
    (continuous_const.mul (continuous_sin.pow 3))).add
    (continuous_const.mul (continuous_cos.sub continuous_const))

/-- Polar-coordinate expansion of `oscillatorPert G₂ G₃ E τ δ (r * cos φ) (-r * sin φ)` in powers
of `ε = √|τ|` and `r`. -/
theorem oscillatorPert_polar_eq (G₂ : Fin 3 → ℝ) (G₃ : Fin 4 → ℝ) (E : ℝ → ℝ → ℝ)
    (τ δ r φ : ℝ) :
    oscillatorPert G₂ G₃ E τ δ (r * cos φ) (-r * sin φ) =
      Real.sqrt |τ| * r ^ 2 *
          ((1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))) +
        Real.sqrt |τ| ^ 2 * (-(Real.sign τ / Real.sqrt δ) * r * sin φ +
          r ^ 3 * ((1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ)))) +
        E (r * cos φ) (-r * sin φ) := by
  rw [oscillatorPert_apply]
  have hm2 : monomialVec 2 (r * cos φ) (Real.sqrt δ * (-r * sin φ)) =
      r ^ 2 • monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ) := by
    rw [show Real.sqrt δ * (-r * sin φ) = r * (-Real.sqrt δ * sin φ) by ring]
    exact monomialVec_smul 2 r (cos φ) (-Real.sqrt δ * sin φ)
  have hm3 : monomialVec 3 (r * cos φ) (Real.sqrt δ * (-r * sin φ)) =
      r ^ 3 • monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ) := by
    rw [show Real.sqrt δ * (-r * sin φ) = r * (-Real.sqrt δ * sin φ) by ring]
    exact monomialVec_smul 3 r (cos φ) (-Real.sqrt δ * sin φ)
  rw [hm2, hm3, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Radial derivative of `ρ ↦ oscillatorPert G₂ G₃ E τ δ (ρ * cos φ) (-ρ * sin φ)` given the
radial derivative of the remainder `E`. -/
theorem hasDerivAt_oscillatorPert_polar (G₂ : Fin 3 → ℝ) (G₃ : Fin 4 → ℝ)
    {E : ℝ → ℝ → ℝ} {dE_val : ℝ} (τ δ φ r : ℝ)
    (hE : HasDerivAt (fun ρ ↦ E (ρ * cos φ) (-ρ * sin φ)) dE_val r) :
    HasDerivAt (fun ρ ↦ oscillatorPert G₂ G₃ E τ δ (ρ * cos φ) (-ρ * sin φ))
      (2 * Real.sqrt |τ| * r *
          ((1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))) +
        Real.sqrt |τ| ^ 2 * (-(Real.sign τ / Real.sqrt δ) * sin φ +
          3 * r ^ 2 * ((1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ)))) +
        dE_val) r := by
  have heq : (fun ρ ↦ oscillatorPert G₂ G₃ E τ δ (ρ * cos φ) (-ρ * sin φ)) =
      fun ρ ↦ Real.sqrt |τ| * ρ ^ 2 *
          ((1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))) +
        Real.sqrt |τ| ^ 2 * (-(Real.sign τ / Real.sqrt δ) * ρ * sin φ +
          ρ ^ 3 * ((1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ)))) +
        E (ρ * cos φ) (-ρ * sin φ) :=
    funext fun ρ ↦ oscillatorPert_polar_eq G₂ G₃ E τ δ ρ φ
  rw [heq]
  have h1 : HasDerivAt (fun ρ ↦ Real.sqrt |τ| * ρ ^ 2 *
      ((1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))))
      (Real.sqrt |τ| * (2 * r ^ 1) *
        ((1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ)))) r :=
    (((hasDerivAt_pow 2 r).const_mul _).mul_const _)
  have h2a : HasDerivAt (fun ρ ↦ -(Real.sign τ / Real.sqrt δ) * ρ * sin φ)
      (-(Real.sign τ / Real.sqrt δ) * 1 * sin φ) r :=
    (((hasDerivAt_id r).const_mul _).mul_const _)
  have h2b : HasDerivAt (fun ρ ↦ ρ ^ 3 *
      ((1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ))))
      ((3 * r ^ 2) *
        ((1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ)))) r :=
    ((hasDerivAt_pow 3 r).mul_const _)
  have h2 := (h2a.add h2b).const_mul (Real.sqrt |τ| ^ 2)
  refine ((h1.add h2).add hE).congr_deriv ?_
  ring

/-- Uniform bound on the quadratic polar factor `|Q(φ)|` for `δ ∈ [δ_min, δ_max]` and
`‖G₂‖ ≤ M₂`. -/
theorem abs_quadPolar_le {δ δ_min δ_max M₂ : ℝ} {G₂ : Fin 3 → ℝ}
    (hδ_min : 0 < δ_min) (hδ : δ ∈ Icc δ_min δ_max) (hG₂ : ‖G₂‖ ≤ M₂) (φ : ℝ) :
    |(1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))| ≤
      (M₂ / δ_min) * (1 + Real.sqrt δ_max + δ_max) := by
  have hδ0 : 0 < δ := hδ_min.trans_le hδ.1
  have hM₂ : 0 ≤ M₂ := (norm_nonneg G₂).trans hG₂
  have hg (i : Fin 3) : |G₂ i| ≤ M₂ := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm G₂ i).trans hG₂
  have hc : |cos φ| ≤ 1 := abs_cos_le_one φ
  have hs : |sin φ| ≤ 1 := abs_sin_le_one φ
  have hsδ : Real.sqrt δ ≤ Real.sqrt δ_max := Real.sqrt_le_sqrt hδ.2
  have hsq : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ0.le
  rw [quadPolar_expand, hsq]
  have ht0 : |(G₂ 0 / δ) * cos φ ^ 2| ≤ M₂ / δ_min := by
    rw [abs_mul, abs_div, abs_of_pos hδ0, abs_pow]
    have h1 : |G₂ 0| / δ ≤ M₂ / δ_min :=
      (div_le_div_of_nonneg_right (hg 0) hδ0.le).trans
        (div_le_div_of_nonneg_left hM₂ hδ_min hδ.1)
    have hc2 : |cos φ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (cos φ)]
    nlinarith [div_nonneg hM₂ hδ_min.le, sq_nonneg |cos φ|]
  have ht1 : |(G₂ 1 * Real.sqrt δ / δ) * cos φ * sin φ| ≤ M₂ * Real.sqrt δ_max / δ_min := by
    rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos hδ0, abs_of_nonneg (Real.sqrt_nonneg δ)]
    have h1 : |G₂ 1| * Real.sqrt δ / δ ≤ M₂ * Real.sqrt δ_max / δ_min :=
      (div_le_div_of_nonneg_right
        (mul_le_mul (hg 1) hsδ (Real.sqrt_nonneg δ) hM₂) hδ0.le).trans
        (div_le_div_of_nonneg_left (by positivity) hδ_min hδ.1)
    have hcs : |cos φ| * |sin φ| ≤ 1 := by nlinarith [abs_nonneg (cos φ), abs_nonneg (sin φ)]
    calc |G₂ 1| * Real.sqrt δ / δ * |cos φ| * |sin φ|
      _ = (|G₂ 1| * Real.sqrt δ / δ) * (|cos φ| * |sin φ|) := by ring
      _ ≤ (M₂ * Real.sqrt δ_max / δ_min) * 1 :=
          mul_le_mul h1 hcs (by positivity) (by positivity)
      _ = M₂ * Real.sqrt δ_max / δ_min := mul_one _
  have ht2 : |(G₂ 2 * δ / δ) * sin φ ^ 2| ≤ M₂ * δ_max / δ_min := by
    rw [mul_div_cancel_right₀ _ hδ0.ne', abs_mul, abs_pow]
    have h1 : |G₂ 2| ≤ M₂ * δ_max / δ_min := by
      have hratio : 1 ≤ δ_max / δ_min := (one_le_div hδ_min).mpr (hδ.1.trans hδ.2)
      calc |G₂ 2| ≤ M₂ := hg 2
        _ = M₂ * 1 := (mul_one M₂).symm
        _ ≤ M₂ * (δ_max / δ_min) := mul_le_mul_of_nonneg_left hratio hM₂
        _ = M₂ * δ_max / δ_min := by ring
    have hs2 : |sin φ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (sin φ)]
    nlinarith [div_nonneg (mul_nonneg hM₂ (hδ_min.le.trans (hδ.1.trans hδ.2))) hδ_min.le,
      sq_nonneg |sin φ|]
  have htri : |(G₂ 0 / δ) * cos φ ^ 2 - (G₂ 1 * Real.sqrt δ / δ) * cos φ * sin φ +
      (G₂ 2 * δ / δ) * sin φ ^ 2| ≤
      |(G₂ 0 / δ) * cos φ ^ 2| + |(G₂ 1 * Real.sqrt δ / δ) * cos φ * sin φ| +
        |(G₂ 2 * δ / δ) * sin φ ^ 2| :=
    (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  linarith [show (M₂ / δ_min) * (1 + Real.sqrt δ_max + δ_max) =
    M₂ / δ_min + M₂ * Real.sqrt δ_max / δ_min + M₂ * δ_max / δ_min by ring]

/-- Uniform bound on the cubic polar factor `|R(φ)|` for `δ ∈ [δ_min, δ_max]` and
`‖G₃‖ ≤ M₃`. -/
theorem abs_cubicPolar_le {δ δ_min δ_max M₃ : ℝ} {G₃ : Fin 4 → ℝ}
    (hδ_min : 0 < δ_min) (hδ : δ ∈ Icc δ_min δ_max) (hG₃ : ‖G₃‖ ≤ M₃) (φ : ℝ) :
    |(1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ))| ≤
      (M₃ / δ_min) * (1 + Real.sqrt δ_max + δ_max + δ_max * Real.sqrt δ_max) := by
  have hδ0 : 0 < δ := hδ_min.trans_le hδ.1
  have hδmax : 0 ≤ δ_max := hδ0.le.trans hδ.2
  have hM₃ : 0 ≤ M₃ := (norm_nonneg G₃).trans hG₃
  have hg (i : Fin 4) : |G₃ i| ≤ M₃ := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm G₃ i).trans hG₃
  have hc : |cos φ| ≤ 1 := abs_cos_le_one φ
  have hs : |sin φ| ≤ 1 := abs_sin_le_one φ
  have hsδ : Real.sqrt δ ≤ Real.sqrt δ_max := Real.sqrt_le_sqrt hδ.2
  have hsq : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ0.le
  have hcb : Real.sqrt δ ^ 3 = δ * Real.sqrt δ := by rw [pow_succ, hsq]
  rw [cubicPolar_expand, hsq, hcb]
  have hc3 : |cos φ| ^ 3 ≤ 1 := by
    have : |cos φ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (cos φ)]
    nlinarith [abs_nonneg (cos φ)]
  have hs3 : |sin φ| ^ 3 ≤ 1 := by
    have : |sin φ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (sin φ)]
    nlinarith [abs_nonneg (sin φ)]
  have hc2s : |cos φ| ^ 2 * |sin φ| ≤ 1 := by
    have : |cos φ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (cos φ)]
    nlinarith [abs_nonneg (sin φ), sq_nonneg |cos φ|]
  have hcs2 : |cos φ| * |sin φ| ^ 2 ≤ 1 := by
    have : |sin φ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (sin φ)]
    nlinarith [abs_nonneg (cos φ), sq_nonneg |sin φ|]
  have ht0 : |(G₃ 0 / δ) * cos φ ^ 3| ≤ M₃ / δ_min := by
    rw [abs_mul, abs_div, abs_of_pos hδ0, abs_pow]
    have h1 : |G₃ 0| / δ ≤ M₃ / δ_min :=
      (div_le_div_of_nonneg_right (hg 0) hδ0.le).trans
        (div_le_div_of_nonneg_left hM₃ hδ_min hδ.1)
    exact (mul_le_mul h1 hc3 (by positivity) (by positivity)).trans (by linarith)
  have ht1 : |(G₃ 1 * Real.sqrt δ / δ) * (cos φ ^ 2 * sin φ)| ≤
      M₃ * Real.sqrt δ_max / δ_min := by
    rw [abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_of_pos hδ0,
      abs_of_nonneg (Real.sqrt_nonneg δ)]
    have h1 : |G₃ 1| * Real.sqrt δ / δ ≤ M₃ * Real.sqrt δ_max / δ_min :=
      (div_le_div_of_nonneg_right
        (mul_le_mul (hg 1) hsδ (Real.sqrt_nonneg δ) hM₃) hδ0.le).trans
        (div_le_div_of_nonneg_left (by positivity) hδ_min hδ.1)
    exact (mul_le_mul h1 hc2s (by positivity) (by positivity)).trans (by linarith)
  have ht2 : |(G₃ 2 * δ / δ) * (cos φ * sin φ ^ 2)| ≤ M₃ * δ_max / δ_min := by
    rw [abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_of_pos hδ0]
    have h1 : |G₃ 2| * δ / δ ≤ M₃ * δ_max / δ_min :=
      (div_le_div_of_nonneg_right
        (mul_le_mul (hg 2) hδ.2 hδ0.le hM₃) hδ0.le).trans
        (div_le_div_of_nonneg_left (by positivity) hδ_min hδ.1)
    exact (mul_le_mul h1 hcs2 (by positivity) (by positivity)).trans (by linarith)
  have ht3 : |(G₃ 3 * (δ * Real.sqrt δ) / δ) * sin φ ^ 3| ≤
      M₃ * (δ_max * Real.sqrt δ_max) / δ_min := by
    rw [abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_of_pos hδ0,
      abs_of_nonneg (Real.sqrt_nonneg δ)]
    have h1 : |G₃ 3| * (δ * Real.sqrt δ) / δ ≤ M₃ * (δ_max * Real.sqrt δ_max) / δ_min :=
      (div_le_div_of_nonneg_right
        (mul_le_mul (hg 3) (mul_le_mul hδ.2 hsδ (Real.sqrt_nonneg δ) hδmax)
          (by positivity) hM₃) hδ0.le).trans
        (div_le_div_of_nonneg_left (by positivity) hδ_min hδ.1)
    exact (mul_le_mul h1 hs3 (by positivity) (by positivity)).trans (by linarith)
  have htri1 := abs_sub
    ((G₃ 0 / δ) * cos φ ^ 3 - (G₃ 1 * Real.sqrt δ / δ) * (cos φ ^ 2 * sin φ) +
      (G₃ 2 * δ / δ) * (cos φ * sin φ ^ 2))
    ((G₃ 3 * (δ * Real.sqrt δ) / δ) * sin φ ^ 3)
  have htri2 := abs_add_le
    ((G₃ 0 / δ) * cos φ ^ 3 - (G₃ 1 * Real.sqrt δ / δ) * (cos φ ^ 2 * sin φ))
    ((G₃ 2 * δ / δ) * (cos φ * sin φ ^ 2))
  have htri3 := abs_sub ((G₃ 0 / δ) * cos φ ^ 3)
    ((G₃ 1 * Real.sqrt δ / δ) * (cos φ ^ 2 * sin φ))
  linarith [show (M₃ / δ_min) * (1 + Real.sqrt δ_max + δ_max + δ_max * Real.sqrt δ_max) =
    M₃ / δ_min + M₃ * Real.sqrt δ_max / δ_min + M₃ * δ_max / δ_min +
      M₃ * (δ_max * Real.sqrt δ_max) / δ_min by ring]

/-- Uniform bound on `|quadPolarProfile G₂ δ φ|` for `δ ∈ [δ_min, δ_max]` and `‖G₂‖ ≤ M₂`. -/
theorem abs_quadPolarProfile_le {δ δ_min δ_max M₂ : ℝ} {G₂ : Fin 3 → ℝ}
    (hδ_min : 0 < δ_min) (hδ : δ ∈ Icc δ_min δ_max) (hG₂ : ‖G₂‖ ≤ M₂) (φ : ℝ) :
    |quadPolarProfile G₂ δ φ| ≤ (M₂ / δ_min) * (1 + Real.sqrt δ_max + 3 * δ_max) := by
  have hδ0 : 0 < δ := hδ_min.trans_le hδ.1
  have hM₂ : 0 ≤ M₂ := (norm_nonneg G₂).trans hG₂
  have hg (i : Fin 3) : |G₂ i| ≤ M₂ := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm G₂ i).trans hG₂
  have hsq : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ0.le
  rw [quadPolarProfile_apply, hsq, mul_div_cancel_right₀ _ hδ0.ne']
  have ha0 : |G₂ 0 / δ| ≤ M₂ / δ_min := by
    rw [abs_div, abs_of_pos hδ0]
    exact (div_le_div_of_nonneg_right (hg 0) hδ0.le).trans
      (div_le_div_of_nonneg_left hM₂ hδ_min hδ.1)
  have ha1 : |G₂ 1 * Real.sqrt δ / δ| ≤ M₂ * Real.sqrt δ_max / δ_min := by
    rw [abs_div, abs_mul, abs_of_pos hδ0, abs_of_nonneg (Real.sqrt_nonneg δ)]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul (hg 1) (Real.sqrt_le_sqrt hδ.2) (Real.sqrt_nonneg δ) hM₂) hδ0.le).trans
      (div_le_div_of_nonneg_left (by positivity) hδ_min hδ.1)
  have ha2 : |G₂ 2| ≤ M₂ * δ_max / δ_min := by
    have hratio : 1 ≤ δ_max / δ_min := (one_le_div hδ_min).mpr (hδ.1.trans hδ.2)
    calc |G₂ 2| ≤ M₂ := hg 2
      _ = M₂ * 1 := (mul_one M₂).symm
      _ ≤ M₂ * (δ_max / δ_min) := mul_le_mul_of_nonneg_left hratio hM₂
      _ = M₂ * δ_max / δ_min := by ring
  have hc : |cos φ| ≤ 1 := abs_cos_le_one φ
  have hs : |sin φ| ≤ 1 := abs_sin_le_one φ
  have hc3 : |cos φ ^ 3 - 1| ≤ 2 := by
    have h1 : |cos φ ^ 3| ≤ 1 := by
      rw [abs_pow]
      have : |cos φ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (cos φ)]
      nlinarith [abs_nonneg (cos φ)]
    linarith [abs_sub (cos φ ^ 3) 1, abs_one (α := ℝ)]
  have hs3 : |sin φ ^ 3| ≤ 1 := by
    rw [abs_pow]
    have : |sin φ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (sin φ)]
    nlinarith [abs_nonneg (sin φ)]
  have hc1 : |cos φ - 1| ≤ 2 := by
    linarith [abs_sub (cos φ) 1, abs_one (α := ℝ)]
  have ht1 : |((G₂ 0 / δ - G₂ 2) / 3) * (cos φ ^ 3 - 1)| ≤
      (2 / 3) * (|G₂ 0 / δ| + |G₂ 2|) := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h1 : |G₂ 0 / δ - G₂ 2| / 3 ≤ (|G₂ 0 / δ| + |G₂ 2|) / 3 :=
      div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
    calc |G₂ 0 / δ - G₂ 2| / 3 * |cos φ ^ 3 - 1|
      _ ≤ ((|G₂ 0 / δ| + |G₂ 2|) / 3) * 2 :=
          mul_le_mul h1 hc3 (abs_nonneg _) (by positivity)
      _ = (2 / 3) * (|G₂ 0 / δ| + |G₂ 2|) := by ring
  have ht2 : |(G₂ 1 * Real.sqrt δ / δ / 3) * sin φ ^ 3| ≤
      (1 / 3) * |G₂ 1 * Real.sqrt δ / δ| := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc |G₂ 1 * Real.sqrt δ / δ| / 3 * |sin φ ^ 3|
      _ ≤ (|G₂ 1 * Real.sqrt δ / δ| / 3) * 1 :=
          mul_le_mul_of_nonneg_left hs3 (by positivity)
      _ = (1 / 3) * |G₂ 1 * Real.sqrt δ / δ| := by ring
  have ht3 : |G₂ 2 * (cos φ - 1)| ≤ 2 * |G₂ 2| := by
    rw [abs_mul]
    nlinarith [abs_nonneg (G₂ 2)]
  have htri : |((G₂ 0 / δ - G₂ 2) / 3) * (cos φ ^ 3 - 1) +
      (G₂ 1 * Real.sqrt δ / δ / 3) * sin φ ^ 3 + G₂ 2 * (cos φ - 1)| ≤
      |((G₂ 0 / δ - G₂ 2) / 3) * (cos φ ^ 3 - 1)| +
        |(G₂ 1 * Real.sqrt δ / δ / 3) * sin φ ^ 3| + |G₂ 2 * (cos φ - 1)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hnn0 : 0 ≤ |G₂ 0 / δ| := abs_nonneg _
  have hnn1 : 0 ≤ |G₂ 1 * Real.sqrt δ / δ| := abs_nonneg _
  have hnn2 : 0 ≤ |G₂ 2| := abs_nonneg _
  linarith [show (M₂ / δ_min) * (1 + Real.sqrt δ_max + 3 * δ_max) =
    M₂ / δ_min + M₂ * Real.sqrt δ_max / δ_min + 3 * (M₂ * δ_max / δ_min) by ring]

/-- Exact evaluation over `[0, 2π]` of the leading second-order polar return-map integrand
in terms of `Real.sign τ` and `p3EffIntegral G₂ G₃ δ`. -/
theorem integral_oscillator_lead_eq (G₂ : Fin 3 → ℝ) (G₃ : Fin 4 → ℝ) {τ δ ε r : ℝ}
    (hδ : 0 < δ) :
    ∫ φ in (0 : ℝ)..(2 * π),
      (ε * r ^ 2 * (-((1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))) * sin φ) +
        2 * ε ^ 2 * r ^ 3 * quadPolarProfile G₂ δ φ *
          (-((1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))) * sin φ) +
        ε ^ 2 * ((Real.sign τ / Real.sqrt δ) * r * sin φ ^ 2 -
          r ^ 3 * ((1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ))) * sin φ) +
        ε ^ 2 * r ^ 3 *
          (-((1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))) ^ 2 *
            sin φ * cos φ)) =
      2 * π * ε ^ 2 *
        ((Real.sign τ / (2 * Real.sqrt δ)) * r - (p3EffIntegral G₂ G₃ δ / δ) * r ^ 3) := by
  let Q : ℝ → ℝ := fun φ ↦ (1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))
  let R : ℝ → ℝ := fun φ ↦ (1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ))
  let Φ : ℝ → ℝ := quadPolarProfile G₂ δ
  have hQ : Continuous Q := continuous_quadPolar G₂ δ
  have hR : Continuous R := continuous_cubicPolar G₃ δ
  have hΦ : Continuous Φ := continuous_quadPolarProfile G₂ δ
  have hI1 : ∫ φ in (0 : ℝ)..(2 * π), (-Q φ * sin φ) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt (fun φ _ ↦ hasDerivAt_quadPolarProfile G₂ δ φ)
      ((hQ.neg.mul continuous_sin).intervalIntegrable _ _)]
    simp
  have hI2 : ∫ φ in (0 : ℝ)..(2 * π), Φ φ * (-Q φ * sin φ) = 0 :=
    integral_quadPolarProfile_mul_quad_sin_eq_zero G₂ δ
  have hI3b : ∫ φ in (0 : ℝ)..(2 * π), R φ * sin φ = 2 * π * (p3Integral G₃ δ / δ) := by
    have heq : (fun φ ↦ R φ * sin φ) =
        fun φ ↦ (1 / δ) * ((G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ)) * sin φ) := by
      ext φ; dsimp [R]; ring
    rw [heq, integral_const_mul, p3Integral_apply]
    have hpi : π ≠ 0 := pi_ne_zero
    field_simp [hpi, hδ.ne']
  have hI4 : ∫ φ in (0 : ℝ)..(2 * π), (-Q φ ^ 2 * sin φ * cos φ) =
      2 * π * ((G₂ 1 / (8 * δ * Real.sqrt δ)) * (G₂ 0 + δ * G₂ 2)) :=
    integral_quad_sq_sin_cos_two_pi G₂ hδ
  have hc1 : Continuous fun φ ↦ ε * r ^ 2 * (-Q φ * sin φ) :=
    continuous_const.mul (hQ.neg.mul continuous_sin)
  have hc2 : Continuous fun φ ↦ 2 * ε ^ 2 * r ^ 3 * Φ φ * (-Q φ * sin φ) :=
    (continuous_const.mul hΦ).mul (hQ.neg.mul continuous_sin)
  have hc3a : Continuous fun φ ↦ (Real.sign τ / Real.sqrt δ) * r * sin φ ^ 2 :=
    continuous_const.mul (continuous_sin.pow 2)
  have hc3b : Continuous fun φ ↦ r ^ 3 * R φ * sin φ :=
    (continuous_const.mul hR).mul continuous_sin
  have hc3 : Continuous fun φ ↦ ε ^ 2 * ((Real.sign τ / Real.sqrt δ) * r * sin φ ^ 2 -
      r ^ 3 * R φ * sin φ) :=
    continuous_const.mul (hc3a.sub hc3b)
  have hc4 : Continuous fun φ ↦ ε ^ 2 * r ^ 3 * (-Q φ ^ 2 * sin φ * cos φ) :=
    continuous_const.mul ((((hQ.pow 2).neg).mul continuous_sin).mul continuous_cos)
  have hi12 : IntervalIntegrable (fun φ ↦ ε * r ^ 2 * (-Q φ * sin φ) +
      2 * ε ^ 2 * r ^ 3 * Φ φ * (-Q φ * sin φ)) MeasureTheory.volume 0 (2 * π) :=
    (hc1.add hc2).intervalIntegrable _ _
  have hi123 : IntervalIntegrable (fun φ ↦ ε * r ^ 2 * (-Q φ * sin φ) +
      2 * ε ^ 2 * r ^ 3 * Φ φ * (-Q φ * sin φ) +
      ε ^ 2 * ((Real.sign τ / Real.sqrt δ) * r * sin φ ^ 2 - r ^ 3 * R φ * sin φ))
      MeasureTheory.volume 0 (2 * π) :=
    ((hc1.add hc2).add hc3).intervalIntegrable _ _
  change ∫ φ in (0 : ℝ)..(2 * π),
    (ε * r ^ 2 * (-Q φ * sin φ) + 2 * ε ^ 2 * r ^ 3 * Φ φ * (-Q φ * sin φ) +
      ε ^ 2 * ((Real.sign τ / Real.sqrt δ) * r * sin φ ^ 2 - r ^ 3 * R φ * sin φ) +
      ε ^ 2 * r ^ 3 * (-Q φ ^ 2 * sin φ * cos φ)) = _
  rw [integral_add hi123 (hc4.intervalIntegrable _ _),
    integral_add hi12 (hc3.intervalIntegrable _ _),
    integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    integral_const_mul,
    show (∫ φ in (0 : ℝ)..(2 * π), 2 * ε ^ 2 * r ^ 3 * Φ φ * (-Q φ * sin φ)) =
      (2 * ε ^ 2 * r ^ 3) * ∫ φ in (0 : ℝ)..(2 * π), Φ φ * (-Q φ * sin φ) by
      rw [← integral_const_mul]; congr 1; ext φ; ring,
    integral_const_mul,
    integral_sub (hc3a.intervalIntegrable _ _) (hc3b.intervalIntegrable _ _),
    integral_const_mul,
    show (∫ φ in (0 : ℝ)..(2 * π), r ^ 3 * R φ * sin φ) =
      r ^ 3 * ∫ φ in (0 : ℝ)..(2 * π), R φ * sin φ by
      rw [← integral_const_mul]; congr 1; ext φ; ring,
    integral_const_mul,
    hI1, hI2, integral_sin_sq_two_pi_loc, hI3b, hI4, p3EffIntegral_apply]
  have hsδ : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  field_simp [hδ.ne', hsδ]
  ring

/-- The scalar period-`2π` Poincaré return map `ODE.poincareReturnMap g 0 (2 * π)` is strictly
increasing whenever `g` is continuous in angle and uniformly `L`-Lipschitz in radius. -/
theorem strictMono_poincareReturnMap_of_lipschitz {g : ℝ → ℝ → ℝ} {L : ℝ≥0}
    (hg_cont : ∀ r, ContinuousOn (fun φ ↦ g φ r) (Icc 0 (2 * π)))
    (hg_lip : ∀ φ ∈ Icc (0 : ℝ) (2 * π), LipschitzWith L (g φ)) :
    StrictMono (ODE.poincareReturnMap g 0 (2 * π)) := by
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  intro r₁ r₂ hr
  by_contra hle
  push Not at hle
  obtain ⟨ρ₁, hρ₁_cont, hρ₁_0, hρ₁_sol, hρ₁_end, -⟩ :=
    ODE.poincareReturnMap_spec (t₀ := 0) (ω := 2 * π) h2pi
      (by simpa only [zero_add] using hg_cont) (by simpa only [zero_add] using hg_lip) r₁
  obtain ⟨ρ₂, hρ₂_cont, hρ₂_0, hρ₂_sol, hρ₂_end, -⟩ :=
    ODE.poincareReturnMap_spec (t₀ := 0) (ω := 2 * π) h2pi
      (by simpa only [zero_add] using hg_cont) (by simpa only [zero_add] using hg_lip) r₂
  simp only [zero_add] at hρ₁_cont hρ₁_sol hρ₁_end hρ₂_cont hρ₂_sol hρ₂_end
  have hdiff_cont : ContinuousOn (fun φ ↦ ρ₁ φ - ρ₂ φ) (Icc 0 (2 * π)) :=
    hρ₁_cont.sub hρ₂_cont
  have h0 : ρ₁ 0 - ρ₂ 0 ≤ 0 := by linarith
  have h1 : 0 ≤ ρ₁ (2 * π) - ρ₂ (2 * π) := by linarith
  obtain ⟨φStar, hφStar_mem, hφStar_eq⟩ :=
    intermediate_value_Icc h2pi hdiff_cont ⟨h0, h1⟩
  dsimp only at hφStar_eq
  have hgr := ODE.norm_sol_sub_le_of_perturbed_right (v₁ := g) (v₂ := g) (s := fun _ ↦ univ)
    (a := 0) (b := φStar) (L := L) (δ := 0)
    (hρ₁_cont.mono (Icc_subset_Icc_right hφStar_mem.2))
    (fun φ hφ ↦ hρ₁_sol.hasDerivAt_of_mem_interior (by
      rw [interior_Icc]; exact ⟨hφ.1, hφ.2.trans_le hφStar_mem.2⟩))
    (fun _ _ ↦ mem_univ _)
    (hρ₂_cont.mono (Icc_subset_Icc_right hφStar_mem.2))
    (fun φ hφ ↦ hρ₂_sol.hasDerivAt_of_mem_interior (by
      rw [interior_Icc]; exact ⟨hφ.1, hφ.2.trans_le hφStar_mem.2⟩))
    (fun _ _ ↦ mem_univ _)
    (fun φ hφ u _ w _ ↦ (hg_lip φ ⟨hφ.1.le, hφ.2.le.trans hφStar_mem.2⟩).norm_sub_le u w)
    (fun _ _ ↦ by simp) 0 ⟨le_rfl, hφStar_mem.1⟩
  rw [hφStar_eq, norm_zero, gronwallBound_ε0_δ0, hρ₁_0, hρ₂_0] at hgr
  have : r₁ = r₂ := sub_eq_zero.mp (norm_le_zero_iff.mp hgr)
  linarith

/-- Uniform amplitude, denominator, continuity, spatial Lipschitz, and joint-continuity estimates
for `oscillatorPert G₂ G₃ E τ δ` and its clamped polar vector field on `[l/2, 2u]`. -/
theorem oscillatorPert_polar_bounds {l u δ_min δ_max M₂ M₃ C_E C_E' τ δ : ℝ}
    {G₂ : Fin 3 → ℝ} {G₃ : Fin 4 → ℝ} {E dE : ℝ → ℝ → ℝ}
    (hl : 0 < l) (hlu : l < u) (hδ_min : 0 < δ_min) (hδ : δ ∈ Icc δ_min δ_max)
    (hG₂ : ‖G₂‖ ≤ M₂) (hG₃ : ‖G₃‖ ≤ M₃) (hCE : 0 ≤ C_E) (hCE' : 0 ≤ C_E')
    (hε_pos : 0 < Real.sqrt |τ|) (hε_one : Real.sqrt |τ| ≤ 1)
    (hE_cont : ∀ r ∈ Icc (l / 2) (2 * u), Continuous fun φ ↦ E (r * cos φ) (-r * sin φ))
    (hE_bound : ∀ φ, ∀ r ∈ Icc (l / 2) (2 * u),
      |E (r * cos φ) (-r * sin φ)| ≤ C_E * Real.sqrt |τ| ^ 3)
    (hE_deriv : ∀ φ, ∀ r ∈ Icc (l / 2) (2 * u),
      HasDerivAt (fun ρ ↦ E (ρ * cos φ) (-ρ * sin φ)) (dE φ r) r)
    (hE_dbound : ∀ φ, ∀ r ∈ Icc (l / 2) (2 * u), |dE φ r| ≤ C_E' * Real.sqrt |τ| ^ 3)
    (hsmall :
      ((2 * u) ^ 2 * ((M₂ / δ_min) * (1 + Real.sqrt δ_max + δ_max)) +
        (2 * u) * (1 / Real.sqrt δ_min) +
        (2 * u) ^ 3 *
          ((M₃ / δ_min) * (1 + Real.sqrt δ_max + δ_max + δ_max * Real.sqrt δ_max)) +
        C_E) * Real.sqrt |τ| ≤ l / 4) :
    let ε := Real.sqrt |τ|
    let Δ := oscillatorPert G₂ G₃ E τ δ
    let g := polarClampedField Δ (l / 2) (2 * u)
    let K_Q := (M₂ / δ_min) * (1 + Real.sqrt δ_max + δ_max)
    let K_R := (M₃ / δ_min) * (1 + Real.sqrt δ_max + δ_max + δ_max * Real.sqrt δ_max)
    let K_S := 1 / Real.sqrt δ_min
    let B₀_c := (2 * u) ^ 2 * K_Q + (2 * u) * K_S + (2 * u) ^ 3 * K_R + C_E
    let B₁_c := 2 * (2 * u) * K_Q + K_S + 3 * (2 * u) ^ 2 * K_R + C_E'
    let L_c := 8 * B₁_c + 12 * (B₀_c / (l / 2))
    (∀ φ, ∀ r ∈ Icc (l / 2) (2 * u), |Δ (r * cos φ) (-r * sin φ)| ≤ B₀_c * ε) ∧
    (∀ φ, ∀ r ∈ Icc (l / 2) (2 * u),
      1 - Δ (r * cos φ) (-r * sin φ) * cos φ / r ∈ Icc (1 / 2) (3 / 2)) ∧
    (∀ r, Continuous fun φ ↦ g φ r) ∧
    (∀ φ, LipschitzWith (L_c * ε).toNNReal (g φ)) ∧
    (∀ φ r, |g φ r| ≤ 2 * B₀_c * ε) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ Δ (p.2 * cos p.1) (-p.2 * sin p.1))
      (univ ×ˢ Icc (l / 2) (2 * u)) ∧
    (∀ φ, ∀ r₁ ∈ Icc (l / 2) (2 * u), ∀ r₂ ∈ Icc (l / 2) (2 * u),
      |Δ (r₂ * cos φ) (-r₂ * sin φ) - Δ (r₁ * cos φ) (-r₁ * sin φ)| ≤
        B₁_c * ε * |r₂ - r₁|) := by
  intro ε Δ g K_Q K_R K_S B₀_c B₁_c L_c
  have hM₂ : 0 ≤ M₂ := (norm_nonneg G₂).trans hG₂
  have hM₃ : 0 ≤ M₃ := (norm_nonneg G₃).trans hG₃
  have hδ0 : 0 < δ := hδ_min.trans_le hδ.1
  have hδmax : 0 ≤ δ_max := hδ0.le.trans hδ.2
  have hl' : 0 < l / 2 := by linarith
  have hu0 : 0 < u := hl.trans hlu
  have hlu' : l / 2 ≤ 2 * u := by linarith
  have hKQ : 0 ≤ K_Q := by dsimp only [K_Q]; positivity
  have hKR : 0 ≤ K_R := by dsimp only [K_R]; positivity
  have hKS : 0 ≤ K_S := by dsimp only [K_S]; positivity
  have hB0_nn : 0 ≤ B₀_c := by dsimp only [B₀_c]; positivity
  have hB1_nn : 0 ≤ B₁_c := by dsimp only [B₁_c]; positivity
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have hε3 : ε ^ 3 ≤ ε := by nlinarith
  have hs_le : |Real.sign τ / Real.sqrt δ| ≤ K_S := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hδ0)]
    exact (div_le_div_of_nonneg_right (abs_sign_le_one τ) (Real.sqrt_nonneg δ)).trans
      (div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hδ_min) (Real.sqrt_le_sqrt hδ.1))
  let Q : ℝ → ℝ := fun φ ↦ (1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))
  let R : ℝ → ℝ := fun φ ↦ (1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ))
  have hQb (φ : ℝ) : |Q φ| ≤ K_Q := abs_quadPolar_le hδ_min hδ hG₂ φ
  have hRb (φ : ℝ) : |R φ| ≤ K_R := abs_cubicPolar_le hδ_min hδ hG₃ φ
  have hΔ_bd : ∀ φ, ∀ r ∈ Icc (l / 2) (2 * u), |Δ (r * cos φ) (-r * sin φ)| ≤ B₀_c * ε := by
    intro φ r hr
    have hr0 : 0 ≤ r := hl'.le.trans hr.1
    dsimp only [Δ]
    rw [oscillatorPert_polar_eq]
    have ht1 : |ε * r ^ 2 * Q φ| ≤ (2 * u) ^ 2 * K_Q * ε := by
      rw [abs_mul, abs_mul, abs_of_pos hε_pos, abs_pow, abs_of_nonneg hr0]
      have hr2 : r ^ 2 ≤ (2 * u) ^ 2 := by nlinarith [hr.2]
      calc ε * r ^ 2 * |Q φ| = (r ^ 2 * |Q φ|) * ε := by ring
        _ ≤ ((2 * u) ^ 2 * K_Q) * ε :=
            mul_le_mul_of_nonneg_right (mul_le_mul hr2 (hQb φ) (abs_nonneg _) (by positivity))
              hε_pos.le
    have ht2a : |-(Real.sign τ / Real.sqrt δ) * r * sin φ| ≤ (2 * u) * K_S := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hr0]
      have h1 : |Real.sign τ / Real.sqrt δ| * r ≤ K_S * (2 * u) :=
        mul_le_mul hs_le hr.2 hr0 hKS
      calc |Real.sign τ / Real.sqrt δ| * r * |sin φ|
        _ ≤ (K_S * (2 * u)) * 1 := mul_le_mul h1 (abs_sin_le_one φ) (abs_nonneg _) (by positivity)
        _ = (2 * u) * K_S := by ring
    have ht2b : |r ^ 3 * R φ| ≤ (2 * u) ^ 3 * K_R := by
      rw [abs_mul, abs_pow, abs_of_nonneg hr0]
      have hr3 : r ^ 3 ≤ (2 * u) ^ 3 := pow_le_pow_left₀ hr0 hr.2 3
      exact mul_le_mul hr3 (hRb φ) (abs_nonneg _) (by positivity)
    have ht2 : |ε ^ 2 * (-(Real.sign τ / Real.sqrt δ) * r * sin φ + r ^ 3 * R φ)| ≤
        ((2 * u) * K_S + (2 * u) ^ 3 * K_R) * ε := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
      have hsum : |-(Real.sign τ / Real.sqrt δ) * r * sin φ + r ^ 3 * R φ| ≤
          (2 * u) * K_S + (2 * u) ^ 3 * K_R := (abs_add_le _ _).trans (add_le_add ht2a ht2b)
      calc ε ^ 2 * |-(Real.sign τ / Real.sqrt δ) * r * sin φ + r ^ 3 * R φ|
        _ ≤ ε * ((2 * u) * K_S + (2 * u) ^ 3 * K_R) := mul_le_mul hε2 hsum (abs_nonneg _) hε_pos.le
        _ = ((2 * u) * K_S + (2 * u) ^ 3 * K_R) * ε := mul_comm _ _
    have ht3 : |E (r * cos φ) (-r * sin φ)| ≤ C_E * ε :=
      (hE_bound φ r hr).trans (mul_le_mul_of_nonneg_left hε3 hCE)
    have htri : |ε * r ^ 2 * Q φ +
        ε ^ 2 * (-(Real.sign τ / Real.sqrt δ) * r * sin φ + r ^ 3 * R φ) +
        E (r * cos φ) (-r * sin φ)| ≤
        |ε * r ^ 2 * Q φ| +
          |ε ^ 2 * (-(Real.sign τ / Real.sqrt δ) * r * sin φ + r ^ 3 * R φ)| +
          |E (r * cos φ) (-r * sin φ)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    dsimp only [B₀_c]
    linarith
  let dΔ : ℝ → ℝ → ℝ := fun φ r ↦
    2 * ε * r * Q φ + ε ^ 2 * (-(Real.sign τ / Real.sqrt δ) * sin φ + 3 * r ^ 2 * R φ) + dE φ r
  have hdΔ_bd : ∀ φ, ∀ r ∈ Icc (l / 2) (2 * u), |dΔ φ r| ≤ B₁_c * ε := by
    intro φ r hr
    have hr0 : 0 ≤ r := hl'.le.trans hr.1
    dsimp only [dΔ]
    have ht1 : |2 * ε * r * Q φ| ≤ 2 * (2 * u) * K_Q * ε := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hε_pos, abs_of_nonneg hr0]
      calc 2 * ε * r * |Q φ| = (2 * r * |Q φ|) * ε := by ring
        _ ≤ (2 * (2 * u) * K_Q) * ε :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (by linarith [hr.2]) (hQb φ) (abs_nonneg _) (by positivity)) hε_pos.le
    have ht2a : |-(Real.sign τ / Real.sqrt δ) * sin φ| ≤ K_S := by
      rw [abs_mul, abs_neg]
      exact (mul_le_mul hs_le (abs_sin_le_one φ) (abs_nonneg _) hKS).trans (by linarith)
    have ht2b : |3 * r ^ 2 * R φ| ≤ 3 * (2 * u) ^ 2 * K_R := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow, abs_of_nonneg hr0]
      have hr2 : 3 * r ^ 2 ≤ 3 * (2 * u) ^ 2 := by nlinarith [hr.2]
      exact mul_le_mul hr2 (hRb φ) (abs_nonneg _) (by positivity)
    have ht2 : |ε ^ 2 * (-(Real.sign τ / Real.sqrt δ) * sin φ + 3 * r ^ 2 * R φ)| ≤
        (K_S + 3 * (2 * u) ^ 2 * K_R) * ε := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
      have hsum : |-(Real.sign τ / Real.sqrt δ) * sin φ + 3 * r ^ 2 * R φ| ≤
          K_S + 3 * (2 * u) ^ 2 * K_R := (abs_add_le _ _).trans (add_le_add ht2a ht2b)
      calc ε ^ 2 * |-(Real.sign τ / Real.sqrt δ) * sin φ + 3 * r ^ 2 * R φ|
        _ ≤ ε * (K_S + 3 * (2 * u) ^ 2 * K_R) := mul_le_mul hε2 hsum (abs_nonneg _) hε_pos.le
        _ = (K_S + 3 * (2 * u) ^ 2 * K_R) * ε := mul_comm _ _
    have ht3 : |dE φ r| ≤ C_E' * ε :=
      (hE_dbound φ r hr).trans (mul_le_mul_of_nonneg_left hε3 hCE')
    have htri : |2 * ε * r * Q φ +
        ε ^ 2 * (-(Real.sign τ / Real.sqrt δ) * sin φ + 3 * r ^ 2 * R φ) + dE φ r| ≤
        |2 * ε * r * Q φ| +
          |ε ^ 2 * (-(Real.sign τ / Real.sqrt δ) * sin φ + 3 * r ^ 2 * R φ)| + |dE φ r| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    dsimp only [B₁_c]
    linarith
  have hden_mem : ∀ φ, ∀ r ∈ Icc (l / 2) (2 * u),
      1 - Δ (r * cos φ) (-r * sin φ) * cos φ / r ∈ Icc (1 / 2) (3 / 2) := by
    intro φ r hr
    have hr_pos : 0 < r := hl'.trans_le hr.1
    have hle : |Δ (r * cos φ) (-r * sin φ) * cos φ / r| ≤ 1 / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hr_pos]
      have hn : |Δ (r * cos φ) (-r * sin φ)| * |cos φ| ≤ l / 4 := by
        calc |Δ (r * cos φ) (-r * sin φ)| * |cos φ|
          _ ≤ (B₀_c * ε) * 1 :=
              mul_le_mul (hΔ_bd φ r hr) (abs_cos_le_one φ) (abs_nonneg _) (by positivity)
          _ ≤ l / 4 := by linarith [hsmall]
      rw [div_le_div_iff₀ hr_pos two_pos]
      linarith [hr.1]
    exact ⟨by linarith [(abs_le.mp hle).2], by linarith [(abs_le.mp hle).1]⟩
  have hΔ_cont_φ : ∀ r ∈ Icc (l / 2) (2 * u), Continuous fun φ ↦ Δ (r * cos φ) (-r * sin φ) := by
    intro r hr
    have heq : (fun φ ↦ Δ (r * cos φ) (-r * sin φ)) =
        fun φ ↦ ε * r ^ 2 * Q φ +
          ε ^ 2 * (-(Real.sign τ / Real.sqrt δ) * r * sin φ + r ^ 3 * R φ) +
          E (r * cos φ) (-r * sin φ) :=
      funext fun φ ↦ oscillatorPert_polar_eq G₂ G₃ E τ δ r φ
    rw [heq]
    exact ((continuous_const.mul (continuous_quadPolar G₂ δ)).add
      (continuous_const.mul ((continuous_const.mul continuous_sin).add
        (continuous_const.mul (continuous_cubicPolar G₃ δ))))).add (hE_cont r hr)
  have hg_cont : ∀ r, Continuous fun φ ↦ g φ r := by
    intro r
    set rc := max (l / 2) (min (2 * u) r)
    have hrc : rc ∈ Icc (l / 2) (2 * u) := clamp_mem_Icc hlu' r
    have hd_c : Continuous fun φ ↦ Δ (rc * cos φ) (-rc * sin φ) := hΔ_cont_φ rc hrc
    have hden_ne : ∀ φ, 1 - Δ (rc * cos φ) (-rc * sin φ) * cos φ / rc ≠ 0 :=
      fun φ ↦ by linarith [(hden_mem φ rc hrc).1]
    have heq : (fun φ ↦ g φ r) = fun φ ↦ (-Δ (rc * cos φ) (-rc * sin φ) * sin φ) /
        (1 - Δ (rc * cos φ) (-rc * sin φ) * cos φ / rc) :=
      funext fun φ ↦ polarClampedField_apply Δ (l / 2) (2 * u) φ r
    rw [heq]
    exact (hd_c.neg.mul continuous_sin).div
      (continuous_const.sub ((hd_c.mul continuous_cos).div_const rc)) hden_ne
  have hg_lip : ∀ φ, LipschitzWith (L_c * ε).toNNReal (g φ) := by
    intro φ
    have hlip := lipschitzWith_polarClampedField (Δ := Δ) (dΔ := dΔ) (l := l / 2) (u := 2 * u)
      (B₀ := B₀_c * ε) (B₁ := B₁_c * ε) hl' hlu' (mul_nonneg hB0_nn hε_pos.le)
      (mul_nonneg hB1_nn hε_pos.le) hΔ_bd (by linarith only [hsmall])
      (fun ψ r hr ↦ hasDerivAt_oscillatorPert_polar G₂ G₃ τ δ ψ r (hE_deriv ψ r hr))
      hdΔ_bd φ
    rw [show (L_c * ε).toNNReal = (8 * (B₁_c * ε) + 12 * (B₀_c * ε / (l / 2))).toNNReal by
      congr 1; dsimp only [L_c]; ring]
    exact hlip
  have hg_bd : ∀ φ r, |g φ r| ≤ 2 * B₀_c * ε := by
    intro φ r
    set rc := max (l / 2) (min (2 * u) r)
    have hrc : rc ∈ Icc (l / 2) (2 * u) := clamp_mem_Icc hlu' r
    have hden : 1 / 2 ≤ 1 - Δ (rc * cos φ) (-rc * sin φ) * cos φ / rc := (hden_mem φ rc hrc).1
    have hden_pos : 0 < 1 - Δ (rc * cos φ) (-rc * sin φ) * cos φ / rc := by linarith only [hden]
    rw [show g φ r = (-Δ (rc * cos φ) (-rc * sin φ) * sin φ) /
      (1 - Δ (rc * cos φ) (-rc * sin φ) * cos φ / rc) from
      polarClampedField_apply Δ (l / 2) (2 * u) φ r]
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have hnum : |Δ (rc * cos φ) (-rc * sin φ)| * |sin φ| ≤ B₀_c * ε :=
      (mul_le_mul (hΔ_bd φ rc hrc) (abs_sin_le_one φ) (abs_nonneg _)
        (mul_nonneg hB0_nn hε_pos.le)).trans (by linarith only [mul_nonneg hB0_nn hε_pos.le])
    nlinarith only [hnum, hden, mul_nonneg hB0_nn hε_pos.le]
  have hΔ_lip : ∀ φ, ∀ r₁ ∈ Icc (l / 2) (2 * u), ∀ r₂ ∈ Icc (l / 2) (2 * u),
      |Δ (r₂ * cos φ) (-r₂ * sin φ) - Δ (r₁ * cos φ) (-r₁ * sin φ)| ≤
        B₁_c * ε * |r₂ - r₁| := by
    intro φ r₁ hr₁ r₂ hr₂
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (l / 2) (2 * u)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r ↦ Δ (r * cos φ) (-r * sin φ)) (f' := dΔ φ)
        (fun r hr ↦ (hasDerivAt_oscillatorPert_polar G₂ G₃ τ δ φ r
          (hE_deriv φ r hr)).hasDerivWithinAt)
        (fun r hr ↦ by simpa only [Real.norm_eq_abs] using hdΔ_bd φ r hr) hr₁ hr₂
  have hΔ_joint : ContinuousOn (fun p : ℝ × ℝ ↦ Δ (p.2 * cos p.1) (-p.2 * sin p.1))
      (univ ×ˢ Icc (l / 2) (2 * u)) := by
    refine continuousOn_prod_of_continuousOn_lipschitzOnWith' _ (B₁_c * ε).toNNReal
      (fun φ _ ↦ LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ ↦ ?_)
      (fun r hr ↦ (hΔ_cont_φ r hr).continuousOn)
    rw [Real.coe_toNNReal _ (mul_nonneg hB1_nn hε_pos.le), Real.dist_eq, Real.dist_eq,
      abs_sub_comm r₁ r₂, abs_sub_comm (Δ (r₁ * cos φ) (-r₁ * sin φ))]
    exact hΔ_lip φ r₁ hr₁ r₂ hr₂
  exact ⟨hΔ_bd, hden_mem, hg_cont, hg_lip, hg_bd, hΔ_joint, hΔ_lip⟩

/-- Uniform $O(\varepsilon^2)$ bound on the higher-order part of the polar perturbation
$\Delta(s\cos\phi, -s\sin\phi) - \varepsilon s^2 Q(\phi)$ for $s \in [l/2, 2u]$. -/
theorem abs_oscillatorPert_tail_le {l u τ δ K_R K_S C_E : ℝ}
    {G₃ : Fin 4 → ℝ} {E : ℝ → ℝ → ℝ}
    (hl : 0 < l) (hlu : l < u) (hKS : 0 ≤ K_S) (hCE : 0 ≤ C_E)
    (hε_one : Real.sqrt |τ| ≤ 1)
    (hRb : ∀ φ, |(1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ))| ≤ K_R)
    (hSb : |Real.sign τ / Real.sqrt δ| ≤ K_S)
    (hE_bound : ∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
      |E (s * cos φ) (-s * sin φ)| ≤ C_E * Real.sqrt |τ| ^ 3)
    (φ : ℝ) {s : ℝ} (hs : s ∈ Icc (l / 2) (2 * u)) :
    |Real.sqrt |τ| ^ 2 * (-(Real.sign τ / Real.sqrt δ) * s * sin φ +
        s ^ 3 * ((1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ)))) +
      E (s * cos φ) (-s * sin φ)| ≤
      ((2 * u) * K_S + (2 * u) ^ 3 * K_R + C_E) * Real.sqrt |τ| ^ 2 := by
  set ε := Real.sqrt |τ|
  have hε_nn : 0 ≤ ε := Real.sqrt_nonneg |τ|
  set R := (1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ))
  have hl' : 0 < l / 2 := by linarith only [hl]
  have hu0 : 0 < u := hl.trans hlu
  have hs0 : 0 ≤ s := hl'.le.trans hs.1
  have h1 : |-(Real.sign τ / Real.sqrt δ) * s * sin φ| ≤ (2 * u) * K_S := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hs0]
    have ha : |Real.sign τ / Real.sqrt δ| * s ≤ K_S * (2 * u) := mul_le_mul hSb hs.2 hs0 hKS
    calc |Real.sign τ / Real.sqrt δ| * s * |sin φ|
      _ ≤ (K_S * (2 * u)) * 1 := mul_le_mul ha (abs_sin_le_one φ) (abs_nonneg _) (by positivity)
      _ = (2 * u) * K_S := by ring
  have h2 : |s ^ 3 * R| ≤ (2 * u) ^ 3 * K_R := by
    rw [abs_mul, abs_pow, abs_of_nonneg hs0]
    exact mul_le_mul (pow_le_pow_left₀ hs0 hs.2 3) (hRb φ) (abs_nonneg _) (by positivity)
  have h3 : |E (s * cos φ) (-s * sin φ)| ≤ C_E * ε ^ 2 :=
    (hE_bound φ s hs).trans (mul_le_mul_of_nonneg_left (by nlinarith only [hε_nn, hε_one]) hCE)
  have hsum : |-(Real.sign τ / Real.sqrt δ) * s * sin φ + s ^ 3 * R| ≤
      (2 * u) * K_S + (2 * u) ^ 3 * K_R := (abs_add_le _ _).trans (add_le_add h1 h2)
  have ht1 : |ε ^ 2 * (-(Real.sign τ / Real.sqrt δ) * s * sin φ + s ^ 3 * R)| ≤
      ((2 * u) * K_S + (2 * u) ^ 3 * K_R) * ε ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε), mul_comm]
    exact mul_le_mul_of_nonneg_right hsum (sq_nonneg ε)
  have htri : |ε ^ 2 * (-(Real.sign τ / Real.sqrt δ) * s * sin φ + s ^ 3 * R) +
      E (s * cos φ) (-s * sin φ)| ≤
      |ε ^ 2 * (-(Real.sign τ / Real.sqrt δ) * s * sin φ + s ^ 3 * R)| +
        |E (s * cos φ) (-s * sin φ)| := abs_add_le _ _
  linarith

/-- Pure algebraic decomposition of the return-map integrand difference `(-d * s) / D - I_lead`
into six $O(\varepsilon^3)$ remainder terms. -/
theorem oscillator_return_integrand_alg {ε r ρ Q R Φ s_val s c d D e E_val : ℝ}
    (hρ : ρ ≠ 0) (hD : D ≠ 0) (hD_def : D = 1 - d * c / ρ)
    (hd_eq : d = ε * ρ ^ 2 * Q + e)
    (he_eq : e = ε ^ 2 * (-s_val * ρ * s + ρ ^ 3 * R) + E_val) :
    (-d * s) / D -
      (ε * r ^ 2 * (-Q * s) + 2 * ε ^ 2 * r ^ 3 * Φ * (-Q * s) +
        ε ^ 2 * (s_val * r * s ^ 2 - r ^ 3 * R * s) +
        ε ^ 2 * r ^ 3 * (-Q ^ 2 * s * c)) =
      ε * (ρ ^ 2 - r ^ 2 - 2 * ε * r ^ 3 * Φ) * (-Q * s) +
      ε ^ 2 * s_val * (ρ - r) * s ^ 2 -
      ε ^ 2 * (ρ ^ 3 - r ^ 3) * R * s -
      E_val * s -
      (ε ^ 2 * (ρ ^ 3 - r ^ 3) * Q ^ 2 + 2 * ε * ρ * Q * e + e ^ 2 / ρ) * (s * c) -
      (d ^ 3 * s * c ^ 2) / (ρ ^ 2 * D) := by
  have hdecomp := polar_fraction_decomp (d := d) (s := s) (c := c) (r := ρ) hρ (hD_def ▸ hD)
  rw [hD_def, hdecomp]
  have hdsq : (d ^ 2 * s * c) / ρ =
      (ε ^ 2 * ρ ^ 3 * Q ^ 2 + 2 * ε * ρ * Q * e + e ^ 2 / ρ) * (s * c) := by
    rw [hd_eq]; field_simp [hρ]; ring
  rw [hdsq, hd_eq, he_eq]
  ring

/-- Second-order polar trajectory expansion: any solution `ρ` of the clamped polar oscillator ODE
with `ρ 0 = r ∈ [l, u]` staying in `[l/2, 2u]` satisfies
`|ρ φ - (r + ε * r ^ 2 * quadPolarProfile G₂ δ φ)| ≤ C_traj * ε ^ 2` for `φ ∈ [0, 2π]`. -/
theorem oscillator_traj_quad_expansion
    {l u τ δ K_Q K_R K_S C_E B₀_c : ℝ}
    {G₂ : Fin 3 → ℝ} {G₃ : Fin 4 → ℝ} {E : ℝ → ℝ → ℝ} {r : ℝ} {ρ : ℝ → ℝ}
    (hl : 0 < l) (hlu : l < u) (hKQ : 0 ≤ K_Q) (hKR : 0 ≤ K_R) (hKS : 0 ≤ K_S)
    (hCE : 0 ≤ C_E) (hB0 : 0 ≤ B₀_c)
    (hε_pos : 0 < Real.sqrt |τ|) (hε_one : Real.sqrt |τ| ≤ 1)
    (hr : r ∈ Icc l u)
    (hQb : ∀ φ, |(1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))| ≤ K_Q)
    (hRb : ∀ φ, |(1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ))| ≤ K_R)
    (hSb : |Real.sign τ / Real.sqrt δ| ≤ K_S)
    (hE_bound : ∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
      |E (s * cos φ) (-s * sin φ)| ≤ C_E * Real.sqrt |τ| ^ 3)
    (hΔ_bd : ∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
      |oscillatorPert G₂ G₃ E τ δ (s * cos φ) (-s * sin φ)| ≤ B₀_c * Real.sqrt |τ|)
    (hden_mem : ∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
      1 - oscillatorPert G₂ G₃ E τ δ (s * cos φ) (-s * sin φ) * cos φ / s ∈ Icc (1 / 2) (3 / 2))
    (hρ_0 : ρ 0 = r)
    (hρ_sol : ODE.IsNonautODESolOn
      (polarClampedField (oscillatorPert G₂ G₃ E τ δ) (l / 2) (2 * u)) ρ (Icc 0 (2 * π)))
    (hρ_in : ∀ φ ∈ Icc 0 (2 * π), ρ φ ∈ Icc (l / 2) (2 * u))
    (hρ_close : ∀ φ ∈ Icc 0 (2 * π), |ρ φ - r| ≤ (4 * π * B₀_c) * Real.sqrt |τ|) :
    let ε := Real.sqrt |τ|
    let C₁ := 4 * π * B₀_c
    let K_e := (2 * u) * K_S + (2 * u) ^ 3 * K_R + C_E
    let K_h := 2 * B₀_c ^ 2 / (l / 2) + 4 * u * C₁ * K_Q + K_e
    ∀ φ ∈ Icc 0 (2 * π),
      |ρ φ - (r + ε * r ^ 2 * quadPolarProfile G₂ δ φ)| ≤ (2 * π * K_h) * ε ^ 2 := by
  intro ε C₁ K_e K_h
  let Δ := oscillatorPert G₂ G₃ E τ δ
  let g := polarClampedField Δ (l / 2) (2 * u)
  let Q : ℝ → ℝ := fun φ ↦ (1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))
  let Φ : ℝ → ℝ := quadPolarProfile G₂ δ
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  have hl' : 0 < l / 2 := by linarith
  have hu0 : 0 < u := hl.trans hlu
  have hC1 : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hKe : 0 ≤ K_e := by dsimp only [K_e]; positivity
  have hKh : 0 ≤ K_h := by dsimp only [K_h]; positivity
  let h : ℝ → ℝ := fun φ ↦ ρ φ - (r + ε * r ^ 2 * Φ φ)
  have hh_deriv : ∀ φ ∈ Icc 0 (2 * π),
      HasDerivWithinAt h (g φ (ρ φ) - ε * r ^ 2 * (-Q φ * sin φ)) (Icc 0 (2 * π)) φ := by
    intro φ hφ
    have hρd := hρ_sol φ hφ
    have hΦd := (((hasDerivAt_quadPolarProfile G₂ δ φ).const_mul (ε * r ^ 2)).const_add r)
    exact hρd.sub hΦd.hasDerivWithinAt
  have hh_bd : ∀ φ ∈ Icc 0 (2 * π),
      ‖g φ (ρ φ) - ε * r ^ 2 * (-Q φ * sin φ)‖ ≤ K_h * ε ^ 2 := by
    intro φ hφ
    have hρm : ρ φ ∈ Icc (l / 2) (2 * u) := hρ_in φ hφ
    have hρ_pos : 0 < ρ φ := hl'.trans_le hρm.1
    set d := Δ (ρ φ * cos φ) (-ρ φ * sin φ)
    set D := 1 - d * cos φ / ρ φ
    have hD_ge : 1 / 2 ≤ D := (hden_mem φ (ρ φ) hρm).1
    have hD_pos : 0 < D := by linarith
    have hg_eq : g φ (ρ φ) = (-d * sin φ) / D := polarClampedField_of_mem Δ hρm φ
    have hfrac : (-d * sin φ) / D - (-d * sin φ) = (-d * sin φ) * (d * cos φ / ρ φ) / D := by
      rw [← sub_eq_zero]
      have h1 : (-d * sin φ) / D - (-d * sin φ) - (-d * sin φ) * (d * cos φ / ρ φ) / D =
          (-d * sin φ) * (1 - D - d * cos φ / ρ φ) / D := by
        field_simp [hD_pos.ne']; ring
      rw [h1]; dsimp only [D]; ring
    have htail : |(-d * sin φ) / D - (-d * sin φ)| ≤ (2 * B₀_c ^ 2 / (l / 2)) * ε ^ 2 := by
      rw [hfrac, abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos, abs_mul, abs_mul, abs_neg,
        abs_div, abs_mul, abs_of_pos hρ_pos]
      have hd1 : |d| ≤ B₀_c * ε := hΔ_bd φ (ρ φ) hρm
      have h1 : |d| * |sin φ| ≤ B₀_c * ε :=
        (mul_le_mul hd1 (abs_sin_le_one φ) (abs_nonneg _) (by positivity)).trans (by linarith)
      have h2 : |d| * |cos φ| / ρ φ ≤ B₀_c * ε / (l / 2) := by
        have hn : |d| * |cos φ| ≤ B₀_c * ε :=
          (mul_le_mul hd1 (abs_cos_le_one φ) (abs_nonneg _) (by positivity)).trans (by linarith)
        exact (div_le_div_of_nonneg_right hn hρ_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hl' hρm.1)
      have hprod : |d| * |sin φ| * (|d| * |cos φ| / ρ φ) ≤
          (B₀_c * ε) * (B₀_c * ε / (l / 2)) := mul_le_mul h1 h2 (by positivity) (by positivity)
      have hprod' : (B₀_c * ε) * (B₀_c * ε / (l / 2)) = (B₀_c ^ 2 / (l / 2)) * ε ^ 2 := by ring
      have h2D : (B₀_c ^ 2 / (l / 2)) * ε ^ 2 ≤ (2 * B₀_c ^ 2 / (l / 2)) * ε ^ 2 * D := by
        have hnn : 0 ≤ (B₀_c ^ 2 / (l / 2)) * ε ^ 2 := by positivity
        have heq : (2 * B₀_c ^ 2 / (l / 2)) * ε ^ 2 * D =
            ((B₀_c ^ 2 / (l / 2)) * ε ^ 2) * (2 * D) := by ring
        rw [heq]; nlinarith [hD_ge]
      linarith
    set e := ε ^ 2 * (-(Real.sign τ / Real.sqrt δ) * ρ φ * sin φ +
        ρ φ ^ 3 * ((1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ)))) +
      E (ρ φ * cos φ) (-ρ φ * sin φ)
    have he_le : |e| ≤ K_e * ε ^ 2 :=
      abs_oscillatorPert_tail_le hl hlu hKS hCE hε_one hRb hSb hE_bound φ hρm
    have hd_eq : d = ε * ρ φ ^ 2 * Q φ + e := by
      dsimp only [d, Δ]; rw [oscillatorPert_polar_eq]; dsimp only [ε, Q, e]; ring
    have hdiff_d : -d * sin φ - ε * r ^ 2 * (-Q φ * sin φ) =
        -(ε * (ρ φ ^ 2 - r ^ 2) * Q φ + e) * sin φ := by rw [hd_eq]; ring
    have hq_diff : |ε * (ρ φ ^ 2 - r ^ 2) * Q φ| ≤ 4 * u * C₁ * K_Q * ε ^ 2 := by
      rw [show ρ φ ^ 2 - r ^ 2 = (ρ φ + r) * (ρ φ - r) by ring, abs_mul, abs_mul, abs_mul,
        abs_of_pos hε_pos, abs_of_pos (by linarith [hρm.1, hr.1] : 0 < ρ φ + r)]
      have hpr : ρ φ + r ≤ 4 * u := by linarith [hρm.2, hr.2]
      have h1 : (ρ φ + r) * |ρ φ - r| ≤ (4 * u) * (C₁ * ε) :=
        mul_le_mul hpr (hρ_close φ hφ) (abs_nonneg _) (by positivity)
      have h2 : ε * ((ρ φ + r) * |ρ φ - r|) * |Q φ| ≤ ε * ((4 * u) * (C₁ * ε)) * K_Q :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hε_pos.le) (hQb φ) (abs_nonneg _) (by positivity)
      linarith [show ε * ((4 * u) * (C₁ * ε)) * K_Q = 4 * u * C₁ * K_Q * ε ^ 2 by ring]
    have hmain : |-d * sin φ - ε * r ^ 2 * (-Q φ * sin φ)| ≤
        (4 * u * C₁ * K_Q + K_e) * ε ^ 2 := by
      rw [hdiff_d, abs_mul, abs_neg]
      have hsum : |ε * (ρ φ ^ 2 - r ^ 2) * Q φ + e| ≤ (4 * u * C₁ * K_Q + K_e) * ε ^ 2 := by
        have := (abs_add_le (ε * (ρ φ ^ 2 - r ^ 2) * Q φ) e).trans (add_le_add hq_diff he_le)
        linarith
      exact (mul_le_mul hsum (abs_sin_le_one φ) (abs_nonneg _) (by positivity)).trans (by linarith)
    rw [Real.norm_eq_abs, hg_eq]
    have hsplit : (-d * sin φ) / D - ε * r ^ 2 * (-Q φ * sin φ) =
        ((-d * sin φ) / D - (-d * sin φ)) + (-d * sin φ - ε * r ^ 2 * (-Q φ * sin φ)) := by ring
    rw [hsplit]
    have htri := (abs_add_le ((-d * sin φ) / D - (-d * sin φ))
      (-d * sin φ - ε * r ^ 2 * (-Q φ * sin φ))).trans (add_le_add htail hmain)
    dsimp only [K_h]; linarith
  intro φ hφ
  have hmvt := (convex_Icc (0 : ℝ) (2 * π)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hh_deriv hh_bd ⟨le_rfl, h2pi⟩ hφ
  have hh0 : h 0 = 0 := by dsimp only [h, Φ]; simp [hρ_0]
  rw [hh0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hφ.1] at hmvt
  have hmul : K_h * ε ^ 2 * φ ≤ (2 * π * K_h) * ε ^ 2 := by
    calc K_h * ε ^ 2 * φ ≤ K_h * ε ^ 2 * (2 * π) :=
          mul_le_mul_of_nonneg_left hφ.2 (by positivity)
      _ = (2 * π * K_h) * ε ^ 2 := by ring
  exact hmvt.trans hmul

/-- Third-order polar return-map asymptotic expansion at `φ = 2 * π`: given a polar trajectory `ρ`
satisfying the $O(\varepsilon^2)$ expansion around `r + ε * r ^ 2 * quadPolarProfile G₂ δ φ`, its
return value `ρ (2 * π)` matches `r + 2π ε² ((sign τ / (2√δ)) r - (p3EffIntegral / δ) r³)` up to
`(2 * π * K_4) * ε ^ 3`. -/
theorem oscillator_return_asymptotic
    {l u τ δ K_Q K_R K_S K_Φ C_E B₀_c C_traj : ℝ}
    {G₂ : Fin 3 → ℝ} {G₃ : Fin 4 → ℝ} {E : ℝ → ℝ → ℝ} {r : ℝ} {ρ : ℝ → ℝ}
    (hl : 0 < l) (hlu : l < u) (hδ : 0 < δ)
    (hKQ : 0 ≤ K_Q) (hKR : 0 ≤ K_R) (hKS : 0 ≤ K_S) (hKΦ : 0 ≤ K_Φ)
    (hCE : 0 ≤ C_E) (hB0 : 0 ≤ B₀_c) (hCtr : 0 ≤ C_traj)
    (hε_pos : 0 < Real.sqrt |τ|) (hε_one : Real.sqrt |τ| ≤ 1)
    (hr : r ∈ Icc l u)
    (hQb : ∀ φ, |(1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))| ≤ K_Q)
    (hRb : ∀ φ, |(1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ))| ≤ K_R)
    (hΦb : ∀ φ, |quadPolarProfile G₂ δ φ| ≤ K_Φ)
    (hSb : |Real.sign τ / Real.sqrt δ| ≤ K_S)
    (hE_bound : ∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
      |E (s * cos φ) (-s * sin φ)| ≤ C_E * Real.sqrt |τ| ^ 3)
    (hΔ_bd : ∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
      |oscillatorPert G₂ G₃ E τ δ (s * cos φ) (-s * sin φ)| ≤ B₀_c * Real.sqrt |τ|)
    (hden_mem : ∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
      1 - oscillatorPert G₂ G₃ E τ δ (s * cos φ) (-s * sin φ) * cos φ / s ∈ Icc (1 / 2) (3 / 2))
    (hρ_cont : ContinuousOn ρ (Icc 0 (2 * π)))
    (hρ_0 : ρ 0 = r)
    (hρ_sol : ODE.IsNonautODESolOn
      (polarClampedField (oscillatorPert G₂ G₃ E τ δ) (l / 2) (2 * u)) ρ (Icc 0 (2 * π)))
    (hρ_in : ∀ φ ∈ Icc 0 (2 * π), ρ φ ∈ Icc (l / 2) (2 * u))
    (hρ_close : ∀ φ ∈ Icc 0 (2 * π), |ρ φ - r| ≤ (4 * π * B₀_c) * Real.sqrt |τ|)
    (htraj : ∀ φ ∈ Icc 0 (2 * π),
      |ρ φ - (r + Real.sqrt |τ| * r ^ 2 * quadPolarProfile G₂ δ φ)| ≤ C_traj * Real.sqrt |τ| ^ 2)
    (hgρ_cont : ContinuousOn (fun φ ↦
      polarClampedField (oscillatorPert G₂ G₃ E τ δ) (l / 2) (2 * u) φ (ρ φ)) (Icc 0 (2 * π))) :
    let ε := Real.sqrt |τ|
    let C₁ := 4 * π * B₀_c
    let K_e := (2 * u) * K_S + (2 * u) ^ 3 * K_R + C_E
    let K_4 := K_Q * (u ^ 4 * K_Φ ^ 2 + (4 * u + u ^ 2 * K_Φ) * C_traj) +
      K_S * C₁ + 12 * u ^ 2 * C₁ * K_R + C_E +
      12 * u ^ 2 * C₁ * K_Q ^ 2 + 4 * u * K_Q * K_e + K_e ^ 2 / (l / 2) +
      2 * B₀_c ^ 3 / (l / 2) ^ 2
    |ρ (2 * π) - r - 2 * π * ε ^ 2 *
      ((Real.sign τ / (2 * Real.sqrt δ)) * r - (p3EffIntegral G₂ G₃ δ / δ) * r ^ 3)| ≤
      (2 * π * K_4) * ε ^ 3 := by
  intro ε C₁ K_e K_4
  let Δ := oscillatorPert G₂ G₃ E τ δ
  let g := polarClampedField Δ (l / 2) (2 * u)
  let Q : ℝ → ℝ := fun φ ↦ (1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))
  let R : ℝ → ℝ := fun φ ↦ (1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ))
  let Φ : ℝ → ℝ := quadPolarProfile G₂ δ
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  have hl' : 0 < l / 2 := by linarith
  have hu0 : 0 < u := hl.trans hlu
  have hr0 : 0 < r := hl.trans_le hr.1
  have hC1 : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hKe : 0 ≤ K_e := by dsimp only [K_e]; positivity
  let I_lead : ℝ → ℝ := fun φ ↦
    ε * r ^ 2 * (-Q φ * sin φ) +
    2 * ε ^ 2 * r ^ 3 * Φ φ * (-Q φ * sin φ) +
    ε ^ 2 * ((Real.sign τ / Real.sqrt δ) * r * sin φ ^ 2 - r ^ 3 * R φ * sin φ) +
    ε ^ 2 * r ^ 3 * (-Q φ ^ 2 * sin φ * cos φ)
  have hI_int : ∫ φ in (0 : ℝ)..(2 * π), I_lead φ =
      2 * π * ε ^ 2 *
        ((Real.sign τ / (2 * Real.sqrt δ)) * r - (p3EffIntegral G₂ G₃ δ / δ) * r ^ 3) :=
    integral_oscillator_lead_eq G₂ G₃ hδ
  have hI_cont : Continuous I_lead := by
    have hQc := continuous_quadPolar G₂ δ
    have hRc := continuous_cubicPolar G₃ δ
    have hΦc := continuous_quadPolarProfile G₂ δ
    exact (((continuous_const.mul (hQc.neg.mul continuous_sin)).add
      ((continuous_const.mul hΦc).mul (hQc.neg.mul continuous_sin))).add
      (continuous_const.mul ((continuous_const.mul (continuous_sin.pow 2)).sub
        ((continuous_const.mul hRc).mul continuous_sin)))).add
      (continuous_const.mul ((((hQc.pow 2).neg).mul continuous_sin).mul continuous_cos))
  have hftc : ∫ φ in (0 : ℝ)..(2 * π), g φ (ρ φ) = ρ (2 * π) - r := by
    rw [← hρ_0]
    exact integral_eq_sub_of_hasDerivAt_of_le h2pi hρ_cont
      (fun φ hφ ↦ hρ_sol.hasDerivAt_of_mem_interior (by rwa [interior_Icc]))
      (hgρ_cont.intervalIntegrable_of_Icc h2pi)
  have hdiff_eq : ρ (2 * π) - r - 2 * π * ε ^ 2 *
      ((Real.sign τ / (2 * Real.sqrt δ)) * r - (p3EffIntegral G₂ G₃ δ / δ) * r ^ 3) =
      ∫ φ in (0 : ℝ)..(2 * π), (g φ (ρ φ) - I_lead φ) := by
    rw [intervalIntegral.integral_sub (hgρ_cont.intervalIntegrable_of_Icc h2pi)
      (hI_cont.intervalIntegrable _ _), hftc, hI_int]
  rw [hdiff_eq]
  have hpt : ∀ φ ∈ Icc 0 (2 * π), |g φ (ρ φ) - I_lead φ| ≤ K_4 * ε ^ 3 := by
    intro φ hφ
    have hρm : ρ φ ∈ Icc (l / 2) (2 * u) := hρ_in φ hφ
    have hρ_pos : 0 < ρ φ := hl'.trans_le hρm.1
    set d := Δ (ρ φ * cos φ) (-ρ φ * sin φ)
    set D := 1 - d * cos φ / ρ φ
    have hD_ge : 1 / 2 ≤ D := (hden_mem φ (ρ φ) hρm).1
    have hD_pos : 0 < D := by linarith only [hD_ge]
    have hg_eq : g φ (ρ φ) = (-d * sin φ) / D := polarClampedField_of_mem Δ hρm φ
    set e := ε ^ 2 * (-(Real.sign τ / Real.sqrt δ) * ρ φ * sin φ + ρ φ ^ 3 * R φ) +
      E (ρ φ * cos φ) (-ρ φ * sin φ)
    have he_le : |e| ≤ K_e * ε ^ 2 :=
      abs_oscillatorPert_tail_le hl hlu hKS hCE hε_one hRb hSb hE_bound φ hρm
    have hd_eq : d = ε * ρ φ ^ 2 * Q φ + e := by
      dsimp only [d, Δ]; rw [oscillatorPert_polar_eq]; dsimp only [ε, Q, R, e]; ring
    have halg : g φ (ρ φ) - I_lead φ =
        ε * (ρ φ ^ 2 - r ^ 2 - 2 * ε * r ^ 3 * Φ φ) * (-Q φ * sin φ) +
        ε ^ 2 * (Real.sign τ / Real.sqrt δ) * (ρ φ - r) * sin φ ^ 2 -
        ε ^ 2 * (ρ φ ^ 3 - r ^ 3) * R φ * sin φ -
        E (ρ φ * cos φ) (-ρ φ * sin φ) * sin φ -
        (ε ^ 2 * (ρ φ ^ 3 - r ^ 3) * Q φ ^ 2 + 2 * ε * ρ φ * Q φ * e + e ^ 2 / ρ φ) *
          (sin φ * cos φ) -
        (d ^ 3 * sin φ * cos φ ^ 2) / (ρ φ ^ 2 * D) := by
      rw [hg_eq]
      exact oscillator_return_integrand_alg hρ_pos.ne' hD_pos.ne' rfl hd_eq rfl
    set h := ρ φ - (r + ε * r ^ 2 * Φ φ)
    have hh_le : |h| ≤ C_traj * ε ^ 2 := htraj φ hφ
    have hsq_id : ρ φ ^ 2 - r ^ 2 - 2 * ε * r ^ 3 * Φ φ =
        ε ^ 2 * r ^ 4 * Φ φ ^ 2 + (ρ φ + r + ε * r ^ 2 * Φ φ) * h := by
      dsimp only [h]; ring
    have hcb_le : |ρ φ ^ 3 - r ^ 3| ≤ 12 * u ^ 2 * C₁ * ε := by
      have hpos : 0 < ρ φ ^ 2 + ρ φ * r + r ^ 2 := by positivity
      rw [show ρ φ ^ 3 - r ^ 3 = (ρ φ - r) * (ρ φ ^ 2 + ρ φ * r + r ^ 2) by ring, abs_mul,
        abs_of_pos hpos]
      have hfac : ρ φ ^ 2 + ρ φ * r + r ^ 2 ≤ 12 * u ^ 2 := by
        have h1 : ρ φ ^ 2 ≤ (2 * u) ^ 2 := pow_le_pow_left₀ hρ_pos.le hρm.2 2
        have h2 : ρ φ * r ≤ (2 * u) * u := mul_le_mul hρm.2 hr.2 hr0.le (by positivity)
        have h3 : r ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hr0.le hr.2 2
        linarith only [h1, h2, h3, sq_nonneg u]
      have h1 := mul_le_mul (hρ_close φ hφ) hfac hpos.le (by positivity)
      linarith only [h1, show C₁ * ε * (12 * u ^ 2) = 12 * u ^ 2 * C₁ * ε by ring]
    have ht1 : |ε * (ρ φ ^ 2 - r ^ 2 - 2 * ε * r ^ 3 * Φ φ) * (-Q φ * sin φ)| ≤
        K_Q * (u ^ 4 * K_Φ ^ 2 + (4 * u + u ^ 2 * K_Φ) * C_traj) * ε ^ 3 := by
      rw [hsq_id, abs_mul, abs_mul, abs_of_pos hε_pos, abs_mul, abs_neg]
      have hsum_bd : |ρ φ + r + ε * r ^ 2 * Φ φ| ≤ 4 * u + u ^ 2 * K_Φ := by
        have h1 : |ρ φ + r| ≤ 4 * u := by
          rw [abs_of_pos (by linarith only [hρ_pos, hr0])]; linarith only [hρm.2, hr.2, hu0]
        have h2 : |ε * r ^ 2 * Φ φ| ≤ u ^ 2 * K_Φ := by
          rw [abs_mul, abs_mul, abs_of_pos hε_pos, abs_pow, abs_of_pos hr0]
          have hr2 : r ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hr0.le hr.2 2
          have hεr : ε * r ^ 2 ≤ u ^ 2 := by nlinarith only [hε_pos, hε_one, hr2, sq_nonneg u]
          exact mul_le_mul hεr (hΦb φ) (abs_nonneg _) (by positivity)
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
      have ha : |ε ^ 2 * r ^ 4 * Φ φ ^ 2| ≤ u ^ 4 * K_Φ ^ 2 * ε ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε), abs_pow, abs_of_pos hr0, abs_pow]
        have hr4 : r ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ hr0.le hr.2 4
        have hΦ2 : |Φ φ| ^ 2 ≤ K_Φ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hΦb φ) 2
        have hm := mul_le_mul hr4 hΦ2 (sq_nonneg _) (by positivity)
        calc ε ^ 2 * r ^ 4 * |Φ φ| ^ 2 = (r ^ 4 * |Φ φ| ^ 2) * ε ^ 2 := by ring
          _ ≤ (u ^ 4 * K_Φ ^ 2) * ε ^ 2 := mul_le_mul_of_nonneg_right hm (sq_nonneg ε)
      have hb : |(ρ φ + r + ε * r ^ 2 * Φ φ) * h| ≤ (4 * u + u ^ 2 * K_Φ) * C_traj * ε ^ 2 := by
        rw [abs_mul]
        calc |ρ φ + r + ε * r ^ 2 * Φ φ| * |h|
          _ ≤ (4 * u + u ^ 2 * K_Φ) * (C_traj * ε ^ 2) :=
              mul_le_mul hsum_bd hh_le (abs_nonneg _) (by positivity)
          _ = (4 * u + u ^ 2 * K_Φ) * C_traj * ε ^ 2 := by ring
      have hsq_bd : |ε ^ 2 * r ^ 4 * Φ φ ^ 2 + (ρ φ + r + ε * r ^ 2 * Φ φ) * h| ≤
          (u ^ 4 * K_Φ ^ 2 + (4 * u + u ^ 2 * K_Φ) * C_traj) * ε ^ 2 := by
        have htri := (abs_add_le (ε ^ 2 * r ^ 4 * Φ φ ^ 2)
          ((ρ φ + r + ε * r ^ 2 * Φ φ) * h)).trans (add_le_add ha hb)
        linarith only [htri]
      have hqs : |Q φ| * |sin φ| ≤ K_Q :=
        (mul_le_mul (hQb φ) (abs_sin_le_one φ) (abs_nonneg _) hKQ).trans (by linarith only [hKQ])
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hsq_bd hε_pos.le) hqs (by positivity)
        (by positivity)
      linarith only [hm,
        show ε * ((u ^ 4 * K_Φ ^ 2 + (4 * u + u ^ 2 * K_Φ) * C_traj) * ε ^ 2) * K_Q =
          K_Q * (u ^ 4 * K_Φ ^ 2 + (4 * u + u ^ 2 * K_Φ) * C_traj) * ε ^ 3 by ring]
    have ht2 : |ε ^ 2 * (Real.sign τ / Real.sqrt δ) * (ρ φ - r) * sin φ ^ 2| ≤
        K_S * C₁ * ε ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε), abs_pow]
      have hs2 : |sin φ| ^ 2 ≤ 1 := by
        have hs := abs_sin_le_one φ
        nlinarith only [hs, abs_nonneg (sin φ)]
      have hm := mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hSb (sq_nonneg ε)) (hρ_close φ hφ)
          (abs_nonneg _) (by positivity))
        hs2 (sq_nonneg _) (by positivity)
      linarith only [hm, show ε ^ 2 * K_S * (C₁ * ε) * 1 = K_S * C₁ * ε ^ 3 by ring]
    have ht3 : |ε ^ 2 * (ρ φ ^ 3 - r ^ 3) * R φ * sin φ| ≤ 12 * u ^ 2 * C₁ * K_R * ε ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε)]
      have h1 : |R φ| * |sin φ| ≤ K_R :=
        (mul_le_mul (hRb φ) (abs_sin_le_one φ) (abs_nonneg _) hKR).trans (by linarith only [hKR])
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hcb_le (sq_nonneg ε)) h1 (by positivity)
        (by positivity)
      linarith only [h2,
        show ε ^ 2 * |ρ φ ^ 3 - r ^ 3| * |R φ| * |sin φ| =
          ε ^ 2 * |ρ φ ^ 3 - r ^ 3| * (|R φ| * |sin φ|) by ring,
        show ε ^ 2 * (12 * u ^ 2 * C₁ * ε) * K_R = 12 * u ^ 2 * C₁ * K_R * ε ^ 3 by ring]
    have ht4 : |E (ρ φ * cos φ) (-ρ φ * sin φ) * sin φ| ≤ C_E * ε ^ 3 := by
      rw [abs_mul]
      exact (mul_le_mul (hE_bound φ (ρ φ) hρm) (abs_sin_le_one φ) (abs_nonneg _)
        (by positivity)).trans (by linarith only [hCE, pow_nonneg hε_pos.le 3])
    have ht5 : |(ε ^ 2 * (ρ φ ^ 3 - r ^ 3) * Q φ ^ 2 + 2 * ε * ρ φ * Q φ * e + e ^ 2 / ρ φ) *
        (sin φ * cos φ)| ≤
        (12 * u ^ 2 * C₁ * K_Q ^ 2 + 4 * u * K_Q * K_e + K_e ^ 2 / (l / 2)) * ε ^ 3 := by
      rw [abs_mul, abs_mul]
      have hsc : |sin φ| * |cos φ| ≤ 1 := by
        have hs := abs_sin_le_one φ; have hc := abs_cos_le_one φ
        nlinarith only [hs, hc, abs_nonneg (sin φ), abs_nonneg (cos φ)]
      have h5a : |ε ^ 2 * (ρ φ ^ 3 - r ^ 3) * Q φ ^ 2| ≤ 12 * u ^ 2 * C₁ * K_Q ^ 2 * ε ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε), abs_pow]
        have hq2 : |Q φ| ^ 2 ≤ K_Q ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hQb φ) 2
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left hcb_le (sq_nonneg ε)) hq2
          (sq_nonneg _) (by positivity)
        linarith only [hm, show ε ^ 2 * (12 * u ^ 2 * C₁ * ε) * K_Q ^ 2 =
          12 * u ^ 2 * C₁ * K_Q ^ 2 * ε ^ 3 by ring]
      have h5b : |2 * ε * ρ φ * Q φ * e| ≤ 4 * u * K_Q * K_e * ε ^ 3 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hε_pos,
          abs_of_pos hρ_pos]
        have h1 : 2 * ε * ρ φ * |Q φ| ≤ 4 * u * K_Q * ε := by
          have hm := mul_le_mul (show 2 * ρ φ ≤ 4 * u by linarith only [hρm.2]) (hQb φ)
            (abs_nonneg _) (by positivity)
          calc 2 * ε * ρ φ * |Q φ| = (2 * ρ φ * |Q φ|) * ε := by ring
            _ ≤ (4 * u * K_Q) * ε := mul_le_mul_of_nonneg_right hm hε_pos.le
        have hm := mul_le_mul h1 he_le (abs_nonneg _) (by positivity)
        linarith only [hm, show 4 * u * K_Q * ε * (K_e * ε ^ 2) = 4 * u * K_Q * K_e * ε ^ 3 by ring]
      have h5c : |e ^ 2 / ρ φ| ≤ (K_e ^ 2 / (l / 2)) * ε ^ 3 := by
        rw [abs_div, abs_pow, abs_of_pos hρ_pos]
        have he2 : |e| ^ 2 ≤ (K_e * ε ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) he_le 2
        have hd1 : |e| ^ 2 / ρ φ ≤ (K_e * ε ^ 2) ^ 2 / (l / 2) :=
          (div_le_div_of_nonneg_right he2 hρ_pos.le).trans
            (div_le_div_of_nonneg_left (sq_nonneg _) hl' hρm.1)
        have hε4 : ε ^ 4 ≤ ε ^ 3 := by
          calc ε ^ 4 = ε ^ 3 * ε := by ring
            _ ≤ ε ^ 3 * 1 := mul_le_mul_of_nonneg_left hε_one (pow_nonneg hε_pos.le 3)
            _ = ε ^ 3 := mul_one _
        calc |e| ^ 2 / ρ φ ≤ (K_e * ε ^ 2) ^ 2 / (l / 2) := hd1
          _ = (K_e ^ 2 / (l / 2)) * ε ^ 4 := by ring
          _ ≤ (K_e ^ 2 / (l / 2)) * ε ^ 3 :=
              mul_le_mul_of_nonneg_left hε4 (div_nonneg (sq_nonneg K_e) hl'.le)
      have hsum : |ε ^ 2 * (ρ φ ^ 3 - r ^ 3) * Q φ ^ 2 + 2 * ε * ρ φ * Q φ * e + e ^ 2 / ρ φ| ≤
          |ε ^ 2 * (ρ φ ^ 3 - r ^ 3) * Q φ ^ 2| + |2 * ε * ρ φ * Q φ * e| + |e ^ 2 / ρ φ| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hsum' : |ε ^ 2 * (ρ φ ^ 3 - r ^ 3) * Q φ ^ 2 + 2 * ε * ρ φ * Q φ * e + e ^ 2 / ρ φ| ≤
          (12 * u ^ 2 * C₁ * K_Q ^ 2 + 4 * u * K_Q * K_e + K_e ^ 2 / (l / 2)) * ε ^ 3 := by
        linarith only [hsum, h5a, h5b, h5c]
      have hnn_sum : 0 ≤ (12 * u ^ 2 * C₁ * K_Q ^ 2 + 4 * u * K_Q * K_e + K_e ^ 2 / (l / 2)) *
          ε ^ 3 := by positivity
      exact (mul_le_mul hsum' hsc (by positivity) hnn_sum).trans (by linarith only [hnn_sum])
    have ht6 : |(d ^ 3 * sin φ * cos φ ^ 2) / (ρ φ ^ 2 * D)| ≤
        (2 * B₀_c ^ 3 / (l / 2) ^ 2) * ε ^ 3 := by
      rw [abs_div, abs_mul, abs_mul, abs_pow, abs_pow, abs_mul, abs_pow, abs_of_pos hρ_pos,
        abs_of_pos hD_pos]
      have hd3 : |d| ^ 3 ≤ (B₀_c * ε) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (hΔ_bd φ (ρ φ) hρm) 3
      have hsc2 : |sin φ| * |cos φ| ^ 2 ≤ 1 := by
        have hs := abs_sin_le_one φ; have hc := abs_cos_le_one φ
        have hc2 : |cos φ| ^ 2 ≤ 1 := by nlinarith only [hc, abs_nonneg (cos φ)]
        nlinarith only [hs, hc2, abs_nonneg (sin φ), sq_nonneg |cos φ|]
      have hnum : |d| ^ 3 * |sin φ| * |cos φ| ^ 2 ≤ (B₀_c * ε) ^ 3 := by
        calc |d| ^ 3 * |sin φ| * |cos φ| ^ 2 = |d| ^ 3 * (|sin φ| * |cos φ| ^ 2) := by ring
          _ ≤ (B₀_c * ε) ^ 3 * 1 := mul_le_mul hd3 hsc2 (by positivity) (by positivity)
          _ = (B₀_c * ε) ^ 3 := mul_one _
      have hden : (l / 2) ^ 2 * (1 / 2) ≤ ρ φ ^ 2 * D :=
        mul_le_mul (pow_le_pow_left₀ hl'.le hρm.1 2) hD_ge (by norm_num) (sq_nonneg _)
      have hdiv := (div_le_div_of_nonneg_right hnum (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
      linarith only [hdiv, show (B₀_c * ε) ^ 3 / ((l / 2) ^ 2 * (1 / 2)) =
        (2 * B₀_c ^ 3 / (l / 2) ^ 2) * ε ^ 3 by ring]
    rw [halg]
    have htri : |ε * (ρ φ ^ 2 - r ^ 2 - 2 * ε * r ^ 3 * Φ φ) * (-Q φ * sin φ) +
        ε ^ 2 * (Real.sign τ / Real.sqrt δ) * (ρ φ - r) * sin φ ^ 2 -
        ε ^ 2 * (ρ φ ^ 3 - r ^ 3) * R φ * sin φ -
        E (ρ φ * cos φ) (-ρ φ * sin φ) * sin φ -
        (ε ^ 2 * (ρ φ ^ 3 - r ^ 3) * Q φ ^ 2 + 2 * ε * ρ φ * Q φ * e + e ^ 2 / ρ φ) *
          (sin φ * cos φ) -
        (d ^ 3 * sin φ * cos φ ^ 2) / (ρ φ ^ 2 * D)| ≤
        |ε * (ρ φ ^ 2 - r ^ 2 - 2 * ε * r ^ 3 * Φ φ) * (-Q φ * sin φ)| +
        |ε ^ 2 * (Real.sign τ / Real.sqrt δ) * (ρ φ - r) * sin φ ^ 2| +
        |ε ^ 2 * (ρ φ ^ 3 - r ^ 3) * R φ * sin φ| +
        |E (ρ φ * cos φ) (-ρ φ * sin φ) * sin φ| +
        |(ε ^ 2 * (ρ φ ^ 3 - r ^ 3) * Q φ ^ 2 + 2 * ε * ρ φ * Q φ * e + e ^ 2 / ρ φ) *
          (sin φ * cos φ)| +
        |(d ^ 3 * sin φ * cos φ ^ 2) / (ρ φ ^ 2 * D)| :=
      (abs_sub _ _).trans <| add_le_add
        ((abs_sub _ _).trans <| add_le_add
          ((abs_sub _ _).trans <| add_le_add
            ((abs_sub _ _).trans <| add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl) le_rfl
    dsimp only [K_4]
    linarith only [htri, ht1, ht2, ht3, ht4, ht5, ht6]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π)
    (f := fun φ ↦ g φ (ρ φ) - I_lead φ) (C := K_4 * ε ^ 3) fun φ hφ ↦ by
      rw [uIoc_of_le h2pi] at hφ
      simpa only [Real.norm_eq_abs] using hpt φ ⟨hφ.1.le, hφ.2⟩
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg h2pi] at hnorm
  linarith only [hnorm, show K_4 * ε ^ 3 * (2 * π) = (2 * π * K_4) * ε ^ 3 by ring]

end Papers.arxiv_2504_00268
