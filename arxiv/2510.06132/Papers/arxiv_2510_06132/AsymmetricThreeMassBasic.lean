module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soufiane Atouani, Olivier Marchal, Julyan
   Arbel, "Optimal sub-Gaussian variance proxy for 3-mass distributions", arXiv:2510.06132,
   https://arxiv.org/abs/2510.06132. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06132.HalfLineMerged
public import Papers.arxiv_2510_06132.BoundedSupport

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Asymmetric 3-Mass Distributions: Foundations and Regime 1

Formalizes Section 3.2 (`u₀`–`u₃`, `N`, `P`, `Δ`, `λ₀`), moments, derivatives of `g_Y`, reflection
symmetry around `λ₀`, and Section 3.2.1 / Appendix B (`TheoRegime1`,
`Strictsub-GaussianityRegime1`) from `arXiv:2510.06132`.

## Main declarations

* `Papers.arxiv_2510_06132.asymU0`, `asymU1`, `asymU2`, `asymU3`, `asymN`, `asymP`,
  `asymDelta`, `asymLambdaZero`: Section 3.2 auxiliary functions and discriminant.
* `Papers.arxiv_2510_06132.theoRegime1`,
  `Papers.arxiv_2510_06132.strictSubgaussianityRegime1`,
  `Papers.arxiv_2510_06132.strictSubgaussianityRegime1_symm_iff`: Theorem 3.2 and Corollary 3.3
  for Regime 1 (`1 - p₁ - p₂ ≤ 4 √(p₁ p₂)`).

## Source correspondence

* `arxive.tex` (Section 3.2 intro, Section 3.2.1, Appendix B).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology Set

namespace Papers.arxiv_2510_06132

section ThreeMassMomentsAndScaling

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

private lemma ae_abs_le_threeMassMeasure (a : ℝ) {p₁ p₂ : ℝ} :
    ∀ᵐ x ∂threeMassMeasure a p₁ p₂, |x| ≤ |a| := by rw [ae_iff, threeMassMeasure_def]; simp

/-- Integration against `threeMassMeasure a p₁ p₂` gives mean `a * (p₂ - p₁)`. -/
lemma integral_threeMassMeasure_eq {a p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : p₁ + p₂ ≤ 1)
    (hX : HasLaw X (threeMassMeasure a p₁ p₂) P) : P[X] = a * (p₂ - p₁) := by
  rw [hX.integral_eq, integral_threeMassMeasure hp₁ hp₂ hp₃]; ring

/-- Variance of `X ~ threeMassMeasure a p₁ p₂` is `a² (p₁ + p₂ - (p₂ - p₁)²)`. -/
lemma variance_threeMassMeasure_eq {a p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : p₁ + p₂ ≤ 1)
    (hX : HasLaw X (threeMassMeasure a p₁ p₂) P) :
    Var[X; P] = a ^ 2 * (p₁ + p₂ - (p₂ - p₁) ^ 2) := by
  rw [hX.variance_eq, variance_eq_integral aemeasurable_id, integral_threeMassMeasure_eq hp₁ hp₂ hp₃
    HasLaw.id, integral_threeMassMeasure hp₁ hp₂ hp₃]; simp only [id_eq]; ring

/-- Positivity of the variance for non-degenerate 3-mass parameters. -/
lemma variance_threeMassMeasure_pos {a p₁ p₂ : ℝ} (ha : 0 < a) (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) (hp₁₂ : p₁ + p₂ < 1) (hX : HasLaw X (threeMassMeasure a p₁ p₂) P) :
    0 < Var[X; P] := by
  rw [variance_threeMassMeasure_eq hp₁.1.le hp₂.1.le hp₁₂.le hX, show p₁ + p₂ - (p₂ - p₁) ^ 2 =
    (p₁ + p₂) * (1 - p₁ - p₂) + 4 * p₁ * p₂ by ring]
  exact mul_pos (sq_pos_of_pos ha) (by nlinarith [hp₁.1, hp₂.1])

/-- All centered exponential moments are finite for `threeMassMeasure a p₁ p₂`. -/
lemma integrableExpSet_sub_mean_threeMassMeasure (a : ℝ) {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hp₃ : p₁ + p₂ ≤ 1) : integrableExpSet (fun x : ℝ ↦
      id x - (threeMassMeasure a p₁ p₂)[id]) (threeMassMeasure a p₁ p₂) = Set.univ :=
  have := isProbabilityMeasure_threeMassMeasure (a := a) hp₁ hp₂ hp₃
  integrableExpSet_sub_mean_eq_univ (integrableExpSet_threeMassMeasure a p₁ p₂)

/-- `centeredCGF id (threeMassMeasure a p₁ p₂) lam = o(lam²)` as `|lam| → ∞`. -/
lemma tendsto_centeredCGF_div_sq_threeMassMeasure (a : ℝ) {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hp₃ : p₁ + p₂ ≤ 1) : Tendsto (fun lam ↦
      centeredCGF id (threeMassMeasure a p₁ p₂) lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0) :=
  have := isProbabilityMeasure_threeMassMeasure (a := a) hp₁ hp₂ hp₃
  tendsto_centeredCGF_div_sq_of_bounded aemeasurable_id ⟨|a|, ae_abs_le_threeMassMeasure a⟩

/-- `g_Y''(λ; s) → s` as `|λ| → ∞` for `threeMassMeasure a p₁ p₂`. -/
lemma tendsto_iteratedDeriv_two_gFun_threeMassMeasure (a : ℝ) {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hp₃ : p₁ + p₂ ≤ 1) (s : ℝ) :
    Tendsto (iteratedDeriv 2 (gFun id (threeMassMeasure a p₁ p₂) s)) (atBot ⊔ atTop) (𝓝 s) :=
  have := isProbabilityMeasure_threeMassMeasure (a := a) hp₁ hp₂ hp₃
  (asymptInf_bounded aemeasurable_id ⟨|a|, ae_abs_le_threeMassMeasure a⟩ s).2.2.2

/-- Every random variable with law `threeMassMeasure a p₁ p₂` is sub-Gaussian. -/
lemma isSubgaussian_threeMassMeasure {a p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : p₁ + p₂ ≤ 1)
    (hX : HasLaw X (threeMassMeasure a p₁ p₂) P) : IsSubgaussian X P :=
  have := isProbabilityMeasure_threeMassMeasure (a := a) hp₁ hp₂ hp₃
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  (isSubgaussian_congr_identDistrib ⟨hX.aemeasurable, aemeasurable_id,
    by simpa using hX.map_eq⟩).mpr (asymptInf_subgaussian
      (integrableExpSet_sub_mean_threeMassMeasure a hp₁ hp₂ hp₃)
      (tendsto_centeredCGF_div_sq_threeMassMeasure a hp₁ hp₂ hp₃))

private lemma hasLaw_map_threeMassMeasure {a p₁ p₂ : ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (hX : HasLaw X (threeMassMeasure a p₁ p₂) P) : HasLaw (fun ω ↦ f (X ω))
      (ENNReal.ofReal p₁ • Measure.dirac (f (-a)) + ENNReal.ofReal (1 - p₁ - p₂) •
        Measure.dirac (f 0) + ENNReal.ofReal p₂ • Measure.dirac (f a)) P :=
  ⟨hf.comp_aemeasurable hX.aemeasurable, by
    rw [← Function.comp_def, ← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable
      hX.aemeasurable, hX.map_eq, threeMassMeasure_def]
    simp only [Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf]⟩

/-- Scaling a 3-mass random variable by `a⁻¹` normalizes support to `{-1, 0, 1}`. -/
lemma hasLaw_inv_mul_threeMassMeasure {a p₁ p₂ : ℝ} (ha : a ≠ 0)
    (hX : HasLaw X (threeMassMeasure a p₁ p₂) P) :
    HasLaw (fun ω ↦ a⁻¹ * X ω) (threeMassMeasure 1 p₁ p₂) P := by
  convert hasLaw_map_threeMassMeasure (measurable_const_mul a⁻¹) hX using 1
  rw [threeMassMeasure_def]; simp [ha]

/-- Negating a 3-mass random variable swaps the outer masses `p₁` and `p₂`. -/
lemma hasLaw_neg_threeMassMeasure {a p₁ p₂ : ℝ} (hX : HasLaw X (threeMassMeasure a p₁ p₂) P) :
    HasLaw (fun ω ↦ -X ω) (threeMassMeasure a p₂ p₁) P := by
  convert hasLaw_map_threeMassMeasure measurable_neg hX using 1
  rw [threeMassMeasure_def]; simp only [neg_neg, neg_zero, show 1 - p₁ - p₂ = 1 - p₂ - p₁ by ring]
  abel

/-- Optimal variance proxy of `X ~ threeMassMeasure a p₁ p₂` scales by `a²`. -/
lemma optimalVarianceProxy_threeMassMeasure_scale {a p₁ p₂ : ℝ} (ha : a ≠ 0) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hp₃ : p₁ + p₂ ≤ 1) (hX : HasLaw X (threeMassMeasure a p₁ p₂) P) :
    optimalVarianceProxy X P = a ^ 2 * optimalVarianceProxy id (threeMassMeasure 1 p₁ p₂) := by
  have := isProbabilityMeasure_threeMassMeasure (a := a) hp₁ hp₂ hp₃
  have := hX.isProbabilityMeasure; have hY := hasLaw_inv_mul_threeMassMeasure ha hX
  have hsc := optimalVarianceProxy_const_mul_add (hX.integrable
    (integrable_threeMassMeasure a p₁ p₂ id)) (a := a⁻¹) (b := 0) (inv_ne_zero ha)
  simp only [add_zero, optimalVarianceProxy_id_map hY.aemeasurable, hY.map_eq] at hsc
  rw [hsc]; field_simp [ha]

/-- Optimal variance proxy of `threeMassMeasure a p₁ p₂` is symmetric in `p₁` and `p₂`. -/
lemma optimalVarianceProxy_threeMassMeasure_swap (a : ℝ) {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hp₃ : p₁ + p₂ ≤ 1) : optimalVarianceProxy id (threeMassMeasure a p₁ p₂) =
      optimalVarianceProxy id (threeMassMeasure a p₂ p₁) := by
  have := isProbabilityMeasure_threeMassMeasure (a := a) hp₁ hp₂ hp₃
  have hlaw := hasLaw_neg_threeMassMeasure (HasLaw.id (μ := threeMassMeasure a p₁ p₂))
  rw [← optimalVarianceProxy_neg (threeMassMeasure a p₁ p₂) id,
    optimalVarianceProxy_id_map hlaw.aemeasurable, hlaw.map_eq]

end ThreeMassMomentsAndScaling

section AsymmetricFunctions

/-- The moment-generating factor `u₀(λ) = p₁ e^{-λ} + p₂ e^λ + (1 - p₁ - p₂)`. -/
def asymU0 (p₁ p₂ lam : ℝ) : ℝ := p₁ * exp (-lam) + p₂ * exp lam + (1 - p₁ - p₂)
/-- First derivative of `asymU0`: `u₁(λ) = -p₁ e^{-λ} + p₂ e^λ`. -/
def asymU1 (p₁ p₂ lam : ℝ) : ℝ := -p₁ * exp (-lam) + p₂ * exp lam
/-- Second derivative of `asymU0`: `u₂(λ) = p₁ e^{-λ} + p₂ e^λ`. -/
def asymU2 (p₁ p₂ lam : ℝ) : ℝ := p₁ * exp (-lam) + p₂ * exp lam
/-- Third derivative of `asymU0`: `u₃(λ) = u₁(λ)`. -/
def asymU3 (p₁ p₂ lam : ℝ) : ℝ := asymU1 p₁ p₂ lam
/-- Numerator factor `N_{p₁,p₂}(λ) = p₃ u₀(λ) + 8 p₁ p₂ - 2 p₃²` in `g^{(3)}`. -/
def asymN (p₁ p₂ lam : ℝ) : ℝ :=
  (1 - p₁ - p₂) * asymU0 p₁ p₂ lam + 8 * p₁ * p₂ - 2 * (1 - p₁ - p₂) ^ 2
/-- Quadratic polynomial `P(x) = p₂ p₃ x² + (8 p₁ p₂ - p₃²) x + p₁ p₃` in `x = e^λ`. -/
def asymP (p₁ p₂ x : ℝ) : ℝ :=
  p₂ * (1 - p₁ - p₂) * x ^ 2 + (8 * p₁ * p₂ - (1 - p₁ - p₂) ^ 2) * x + p₁ * (1 - p₁ - p₂)
/-- Discriminant `Δ = (p₃² - 4 p₁ p₂)(p₃² - 16 p₁ p₂)` of `asymP`. -/
def asymDelta (p₁ p₂ : ℝ) : ℝ :=
  ((1 - p₁ - p₂) ^ 2 - 4 * p₁ * p₂) * ((1 - p₁ - p₂) ^ 2 - 16 * p₁ * p₂)
/-- Reflection center and unique root `λ₀ = -(1/2) log(p₂ / p₁)` of `asymU1`. -/
def asymLambdaZero (p₁ p₂ : ℝ) : ℝ := -(1 / 2) * log (p₂ / p₁)
/-- Unfolding lemma for `asymU0`. -/
lemma asymU0_def (p₁ p₂ lam : ℝ) :
    asymU0 p₁ p₂ lam = p₁ * exp (-lam) + p₂ * exp lam + (1 - p₁ - p₂) := rfl
/-- Unfolding lemma for `asymU1`. -/
lemma asymU1_def (p₁ p₂ lam : ℝ) : asymU1 p₁ p₂ lam = -p₁ * exp (-lam) + p₂ * exp lam := rfl
/-- Unfolding lemma for `asymU2`. -/
lemma asymU2_def (p₁ p₂ lam : ℝ) : asymU2 p₁ p₂ lam = p₁ * exp (-lam) + p₂ * exp lam := rfl
/-- Unfolding lemma for `asymU3`. -/
lemma asymU3_def (p₁ p₂ lam : ℝ) : asymU3 p₁ p₂ lam = asymU1 p₁ p₂ lam := rfl
/-- Unfolding lemma for `asymN`. -/
lemma asymN_def (p₁ p₂ lam : ℝ) :
    asymN p₁ p₂ lam = (1 - p₁ - p₂) * asymU0 p₁ p₂ lam + 8 * p₁ * p₂ - 2 * (1 - p₁ - p₂) ^ 2 := rfl
/-- Unfolding lemma for `asymP`. -/
lemma asymP_def (p₁ p₂ x : ℝ) : asymP p₁ p₂ x =
    p₂ * (1 - p₁ - p₂) * x ^ 2 + (8 * p₁ * p₂ - (1 - p₁ - p₂) ^ 2) * x + p₁ * (1 - p₁ - p₂) := rfl
/-- Unfolding lemma for `asymDelta`. -/
lemma asymDelta_def (p₁ p₂ : ℝ) : asymDelta p₁ p₂ =
    ((1 - p₁ - p₂) ^ 2 - 4 * p₁ * p₂) * ((1 - p₁ - p₂) ^ 2 - 16 * p₁ * p₂) := rfl
/-- Unfolding lemma for `asymLambdaZero`. -/
lemma asymLambdaZero_def (p₁ p₂ : ℝ) : asymLambdaZero p₁ p₂ = -(1 / 2) * log (p₂ / p₁) := rfl

/-- Strict positivity of `asymU0 p₁ p₂ lam` for valid probability weights. -/
lemma asymU0_pos {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : p₁ + p₂ ≤ 1) (lam : ℝ) :
    0 < asymU0 p₁ p₂ lam := by
  rw [asymU0_def]; rcases lt_or_eq_of_le hp₁ with h1 | rfl
  · linarith [mul_pos h1 (exp_pos (-lam)), mul_nonneg hp₂ (exp_pos lam).le]
  · rcases lt_or_eq_of_le hp₂ with h2 | rfl <;> [linarith [mul_pos h2 (exp_pos lam)]; norm_num]

/-- Value of `asymU0` at `0` is `1`. -/
@[simp] lemma asymU0_zero (p₁ p₂ : ℝ) : asymU0 p₁ p₂ 0 = 1 := by rw [asymU0_def]; simp

private lemma hasDerivAt_exp_comb (a b lam : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * exp (-t) + b * exp t) (-a * exp (-lam) + b * exp lam) lam := by
  convert (((hasDerivAt_exp (-lam)).comp lam (hasDerivAt_neg lam)).const_mul a).add
    ((hasDerivAt_exp lam).const_mul b) using 1 <;> [rfl; ring]

/-- Derivative of `asymU0 p₁ p₂` is `asymU1 p₁ p₂`. -/
lemma hasDerivAt_asymU0 (p₁ p₂ lam : ℝ) : HasDerivAt (asymU0 p₁ p₂) (asymU1 p₁ p₂ lam) lam :=
  (hasDerivAt_exp_comb p₁ p₂ lam).add_const (1 - p₁ - p₂)

/-- Derivative of `asymU1 p₁ p₂` is `asymU2 p₁ p₂`. -/
lemma hasDerivAt_asymU1 (p₁ p₂ lam : ℝ) : HasDerivAt (asymU1 p₁ p₂) (asymU2 p₁ p₂ lam) lam := by
  rw [show asymU1 p₁ p₂ = _ from funext (asymU1_def p₁ p₂)]
  convert hasDerivAt_exp_comb (-p₁) p₂ lam using 1; rw [asymU2_def]; ring

/-- Derivative of `asymU2 p₁ p₂` is `asymU3 p₁ p₂`. -/
lemma hasDerivAt_asymU2 (p₁ p₂ lam : ℝ) : HasDerivAt (asymU2 p₁ p₂) (asymU3 p₁ p₂ lam) lam :=
  hasDerivAt_exp_comb p₁ p₂ lam

/-- Algebraic relation `u₂(λ) = u₀(λ) - (1 - p₁ - p₂)`. -/
lemma asymU2_eq_sub (p₁ p₂ lam : ℝ) :
    asymU2 p₁ p₂ lam = asymU0 p₁ p₂ lam - (1 - p₁ - p₂) := by rw [asymU2_def, asymU0_def]; ring

/-- Algebraic relation `u₁(λ)² = (u₀(λ) - (1 - p₁ - p₂))² - 4 p₁ p₂`. -/
lemma asymU1_sq_eq (p₁ p₂ lam : ℝ) :
    (asymU1 p₁ p₂ lam) ^ 2 = (asymU0 p₁ p₂ lam - (1 - p₁ - p₂)) ^ 2 - 4 * p₁ * p₂ := by
  rw [asymU1_def, asymU0_def]
  linear_combination -4 * p₁ * p₂ * (by rw [← exp_add]; simp : exp (-lam) * exp lam = 1)

/-- Exponential polynomial identity `e^λ N_{p₁,p₂}(λ) = P(e^λ)`. -/
lemma exp_mul_asymN (p₁ p₂ lam : ℝ) : exp lam * asymN p₁ p₂ lam = asymP p₁ p₂ (exp lam) := by
  rw [asymN_def, asymU0_def, asymP_def]
  linear_combination p₁ * (1 - p₁ - p₂) * (by rw [← exp_add]; simp : exp lam * exp (-lam) = 1)

/-- Quadratic discriminant identity for `asymP`. -/
lemma asymP_discriminant (p₁ p₂ : ℝ) :
    (8 * p₁ * p₂ - (1 - p₁ - p₂) ^ 2) ^ 2 - 4 * (p₂ * (1 - p₁ - p₂)) * (p₁ * (1 - p₁ - p₂)) =
      asymDelta p₁ p₂ := by rw [asymDelta_def]; ring

/-- MGF of `threeMassMeasure 1 p₁ p₂` is `asymU0 p₁ p₂`. -/
lemma mgf_threeMassMeasure {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : p₁ + p₂ ≤ 1)
    (lam : ℝ) : mgf id (threeMassMeasure 1 p₁ p₂) lam = asymU0 p₁ p₂ lam := by
  rw [mgf, integral_threeMassMeasure hp₁ hp₂ hp₃, asymU0_def]; simp; ring

/-- Centered CGF of `threeMassMeasure 1 p₁ p₂`. -/
lemma centeredCGF_threeMassMeasure {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : p₁ + p₂ ≤ 1)
    (lam : ℝ) : centeredCGF id (threeMassMeasure 1 p₁ p₂) lam =
      log (asymU0 p₁ p₂ lam) - lam * (p₂ - p₁) := by
  have := isProbabilityMeasure_threeMassMeasure (a := 1) hp₁ hp₂ hp₃
  rw [centeredCGF_eq_cgf_sub (by rw [integrableExpSet_threeMassMeasure]; trivial), cgf,
    mgf_threeMassMeasure hp₁ hp₂ hp₃, integral_threeMassMeasure_eq hp₁ hp₂ hp₃ HasLaw.id, one_mul]

/-- Closed-form discrepancy function `gFun` on `threeMassMeasure 1 p₁ p₂`. -/
lemma gFun_threeMassMeasure {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : p₁ + p₂ ≤ 1)
    (s lam : ℝ) : gFun id (threeMassMeasure 1 p₁ p₂) s lam =
      1 / 2 * lam ^ 2 * s - log (asymU0 p₁ p₂ lam) + lam * (p₂ - p₁) := by
  rw [gFun_def, centeredCGF_threeMassMeasure hp₁ hp₂ hp₃]; ring

/-- Exact first derivative of `gFun id (threeMassMeasure 1 p₁ p₂) s`. -/
lemma deriv_gFun_asym {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : p₁ + p₂ ≤ 1) (s lam : ℝ) :
    deriv (gFun id (threeMassMeasure 1 p₁ p₂) s) lam =
      lam * s - asymU1 p₁ p₂ lam / asymU0 p₁ p₂ lam + (p₂ - p₁) := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / 2 * t ^ 2 * s) (lam * s) lam := by
    convert ((hasDerivAt_pow 2 lam).const_mul (1 / 2 : ℝ)).mul_const s using 1; ring
  rw [show gFun id (threeMassMeasure 1 p₁ p₂) s = _ from funext (gFun_threeMassMeasure hp₁ hp₂
    hp₃ s)]
  exact ((hd1.sub ((hasDerivAt_asymU0 p₁ p₂ lam).log (asymU0_pos hp₁ hp₂ hp₃ lam).ne')).add
    (by simpa using (hasDerivAt_id lam).mul_const (p₂ - p₁))).deriv

/-- Exact second derivative of `gFun id (threeMassMeasure 1 p₁ p₂) s`. -/
lemma iteratedDeriv_two_gFun_asym {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : p₁ + p₂ ≤ 1)
    (s lam : ℝ) : iteratedDeriv 2 (gFun id (threeMassMeasure 1 p₁ p₂) s) lam = s -
      (asymU0 p₁ p₂ lam * (1 - p₁ - p₂) - (1 - p₁ - p₂) ^ 2 + 4 * p₁ * p₂) /
        (asymU0 p₁ p₂ lam) ^ 2 := by
  have hd : HasDerivAt (fun t ↦ t * s - asymU1 p₁ p₂ t / asymU0 p₁ p₂ t + (p₂ - p₁))
      (s - (asymU2 p₁ p₂ lam * asymU0 p₁ p₂ lam - asymU1 p₁ p₂ lam ^ 2) /
        (asymU0 p₁ p₂ lam) ^ 2) lam := by
    convert (((hasDerivAt_id' lam).mul_const s).sub ((hasDerivAt_asymU1 p₁ p₂ lam).div
      (hasDerivAt_asymU0 p₁ p₂ lam) (asymU0_pos hp₁ hp₂ hp₃ lam).ne')).add_const _ using 1; ring
  rw [iteratedDeriv_succ', iteratedDeriv_one, show deriv (gFun id (threeMassMeasure 1 p₁ p₂) s) =
    _ from funext (deriv_gFun_asym hp₁ hp₂ hp₃ s), hd.deriv, asymU2_eq_sub, asymU1_sq_eq]; ring_nf

/-- Derivative of `iteratedDeriv 2 (gFun id (threeMassMeasure 1 p₁ p₂) s)`. -/
lemma hasDerivAt_iteratedDeriv_two_gFun_asym {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp₃ : p₁ + p₂ ≤ 1) (s lam : ℝ) :
    HasDerivAt (iteratedDeriv 2 (gFun id (threeMassMeasure 1 p₁ p₂) s))
      (asymU1 p₁ p₂ lam * asymN p₁ p₂ lam / (asymU0 p₁ p₂ lam) ^ 3) lam := by
  have hu0 : asymU0 p₁ p₂ lam ≠ 0 := (asymU0_pos hp₁ hp₂ hp₃ lam).ne'
  have hden : HasDerivAt (fun t ↦ (asymU0 p₁ p₂ t) ^ 2)
      (2 * asymU0 p₁ p₂ lam * asymU1 p₁ p₂ lam) lam := by
    convert (hasDerivAt_asymU0 p₁ p₂ lam).pow 2 using 1; ring
  rw [show iteratedDeriv 2 (gFun id (threeMassMeasure 1 p₁ p₂) s) = _ from
    funext (iteratedDeriv_two_gFun_asym hp₁ hp₂ hp₃ s)]
  convert (hasDerivAt_const lam s).sub (((((hasDerivAt_asymU0 p₁ p₂ lam).mul_const
    (1 - p₁ - p₂)).sub_const ((1 - p₁ - p₂) ^ 2)).add_const (4 * p₁ * p₂)).div hden
      (pow_ne_zero 2 hu0)) using 1; rw [asymN_def]; field_simp [hu0]; ring

/-- Exact third derivative of `gFun id (threeMassMeasure 1 p₁ p₂) s`. -/
lemma iteratedDeriv_three_gFun_asym {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : p₁ + p₂ ≤ 1)
    (s lam : ℝ) : iteratedDeriv 3 (gFun id (threeMassMeasure 1 p₁ p₂) s) lam =
      asymU1 p₁ p₂ lam * asymN p₁ p₂ lam / (asymU0 p₁ p₂ lam) ^ 3 := by
  rw [iteratedDeriv_succ, (hasDerivAt_iteratedDeriv_two_gFun_asym hp₁ hp₂ hp₃ s lam).deriv]

private lemma exp_two_mul_lambdaZero {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    exp (2 * asymLambdaZero p₁ p₂) = p₁ / p₂ := by
  rw [asymLambdaZero_def, show 2 * (-(1 / 2) * log (p₂ / p₁)) = -log (p₂ / p₁) by ring,
    exp_neg, exp_log (div_pos hp₂ hp₁), inv_div]

private lemma p1_mul_exp_neg_lambdaZero {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    p₁ * exp (-asymLambdaZero p₁ p₂) = sqrt (p₁ * p₂) ∧
      p₂ * exp (asymLambdaZero p₁ p₂) = sqrt (p₁ * p₂) := by
  have h : exp (asymLambdaZero p₁ p₂) ^ 2 = p₁ / p₂ := by
    rw [← exp_nat_mul, Nat.cast_ofNat, exp_two_mul_lambdaZero hp₁ hp₂]
  refine ⟨(sq_eq_sq₀ (by positivity) (by positivity)).mp ?_,
    (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_⟩ <;>
    [rw [mul_pow, exp_neg, inv_pow, h, inv_div, sq_sqrt (by positivity)];
     rw [mul_pow, h, sq_sqrt (by positivity)]] <;> field_simp

/-- Shifted representation `u₀(λ₀ + δ) = p₃ + 2 √(p₁ p₂) cosh δ`. -/
lemma asymU0_add_lambdaZero {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (δ : ℝ) :
    asymU0 p₁ p₂ (asymLambdaZero p₁ p₂ + δ) = (1 - p₁ - p₂) + 2 * sqrt (p₁ * p₂) * cosh δ := by
  obtain ⟨h1, h2⟩ := p1_mul_exp_neg_lambdaZero hp₁ hp₂
  rw [asymU0_def, neg_add, exp_add, exp_add, ← mul_assoc, ← mul_assoc, h1, h2, cosh_eq]; ring

/-- Shifted representation `u₁(λ₀ + δ) = 2 √(p₁ p₂) sinh δ`. -/
lemma asymU1_add_lambdaZero {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (δ : ℝ) :
    asymU1 p₁ p₂ (asymLambdaZero p₁ p₂ + δ) = 2 * sqrt (p₁ * p₂) * sinh δ := by
  obtain ⟨h1, h2⟩ := p1_mul_exp_neg_lambdaZero hp₁ hp₂
  rw [asymU1_def, neg_add, exp_add, exp_add, neg_mul, ← mul_assoc, ← mul_assoc, h1, h2, sinh_eq]
  ring

private lemma sinh_pos_iff' {x : ℝ} : 0 < sinh x ↔ 0 < x := by
  rw [sinh_eq]; exact ⟨fun h ↦ by linarith [exp_lt_exp.mp (by linarith : exp (-x) < exp x)],
    fun hx ↦ by linarith [exp_lt_exp.mpr (by linarith : -x < x)]⟩

/-- Strict positivity of `asymU1` above `asymLambdaZero`. -/
lemma asymU1_pos_iff {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) {lam : ℝ} :
    0 < asymU1 p₁ p₂ lam ↔ asymLambdaZero p₁ p₂ < lam := by
  have h := asymU1_add_lambdaZero hp₁ hp₂ (lam - asymLambdaZero p₁ p₂); rw [add_sub_cancel] at h
  rw [h, mul_pos_iff_of_pos_left (by positivity), sinh_pos_iff', sub_pos]

/-- Sign of `asymU1` below `asymLambdaZero`. -/
lemma asymU1_neg_iff {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) {lam : ℝ} :
    asymU1 p₁ p₂ lam < 0 ↔ lam < asymLambdaZero p₁ p₂ := by
  have h := asymU1_add_lambdaZero hp₁ hp₂ (lam - asymLambdaZero p₁ p₂); rw [add_sub_cancel] at h
  rw [h, ← neg_pos, ← mul_neg, ← sinh_neg, mul_pos_iff_of_pos_left (by positivity), sinh_pos_iff',
    neg_sub, sub_pos]

/-- Unique zero of `asymU1` is `asymLambdaZero`. -/
lemma asymU1_eq_zero_iff {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) {lam : ℝ} :
    asymU1 p₁ p₂ lam = 0 ↔ lam = asymLambdaZero p₁ p₂ := by
  rcases lt_trichotomy lam (asymLambdaZero p₁ p₂) with h | rfl | h
  · exact iff_of_false ((asymU1_neg_iff hp₁ hp₂).mpr h).ne h.ne
  · simpa using asymU1_add_lambdaZero hp₁ hp₂ 0
  · exact iff_of_false ((asymU1_pos_iff hp₁ hp₂).mpr h).ne' h.ne'

/-- Reflection symmetry `u₀(2 λ₀ - t) = u₀(t)`. -/
lemma asymU0_reflect {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (t : ℝ) :
    asymU0 p₁ p₂ (2 * asymLambdaZero p₁ p₂ - t) = asymU0 p₁ p₂ t := by
  rw [show 2 * asymLambdaZero p₁ p₂ - t = asymLambdaZero p₁ p₂ + (asymLambdaZero p₁ p₂ - t) by ring,
    asymU0_add_lambdaZero hp₁ hp₂, show asymLambdaZero p₁ p₂ - t = -(t - asymLambdaZero p₁ p₂) by
      ring, cosh_neg, ← asymU0_add_lambdaZero hp₁ hp₂, add_sub_cancel]

/-- Value `u₀(2 λ₀) = 1`. -/
lemma asymU0_two_mul_lambdaZero {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    asymU0 p₁ p₂ (2 * asymLambdaZero p₁ p₂) = 1 := by simpa using asymU0_reflect hp₁ hp₂ 0

/-- Value `u₁(2 λ₀) = -(p₂ - p₁)`. -/
lemma asymU1_two_mul_lambdaZero {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    asymU1 p₁ p₂ (2 * asymLambdaZero p₁ p₂) = -(p₂ - p₁) := by
  rw [asymU1_def, exp_neg, exp_two_mul_lambdaZero hp₁ hp₂, inv_div]; field_simp; ring

/-- Sign of `asymLambdaZero`: `λ₀ < 0 ↔ p₁ < p₂`. -/
lemma asymLambdaZero_neg_iff {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    asymLambdaZero p₁ p₂ < 0 ↔ p₁ < p₂ := by
  rw [asymLambdaZero_def]; exact ⟨fun h ↦ (one_lt_div hp₁).mp ((log_pos_iff
    (div_pos hp₂ hp₁).le).mp (by linarith)), fun h ↦ by linarith [log_pos ((one_lt_div hp₁).mpr h)]⟩

/-- Positivity of `2 (p₂ - p₁) / (log p₂ - log p₁)` for `p₁ ≠ p₂`. -/
lemma asymProxySym_pos {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hne : p₁ ≠ p₂) :
    0 < 2 * (p₂ - p₁) / (log p₂ - log p₁) :=
  (lt_or_gt_of_ne hne).elim (fun h ↦ div_pos (by linarith) (sub_pos.mpr (log_lt_log hp₁ h)))
    fun h ↦ div_pos_of_neg_of_neg (by linarith) (sub_neg.mpr (log_lt_log hp₂ h))

private lemma two_mul_lambdaZero_eq {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    2 * asymLambdaZero p₁ p₂ = -(log p₂ - log p₁) := by
  rw [asymLambdaZero_def, log_div hp₂.ne' hp₁.ne']; ring

/-- `gFun` at `(2 λ₀, 2 (p₂ - p₁) / (log p₂ - log p₁))` vanishes. -/
lemma gFun_two_mul_lambdaZero {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : p₁ + p₂ ≤ 1)
    (hne : p₁ ≠ p₂) : gFun id (threeMassMeasure 1 p₁ p₂)
      (2 * (p₂ - p₁) / (log p₂ - log p₁)) (2 * asymLambdaZero p₁ p₂) = 0 := by
  have hlog := sub_ne_zero.mpr (log_injOn_pos.ne hp₂ hp₁ hne.symm)
  rw [gFun_threeMassMeasure hp₁.le hp₂.le hp₃, asymU0_two_mul_lambdaZero hp₁ hp₂, log_one,
    sub_zero, two_mul_lambdaZero_eq hp₁ hp₂]; field_simp [hlog]; ring

/-- `deriv (gFun ...)` at `(2 λ₀, 2 (p₂ - p₁) / (log p₂ - log p₁))` vanishes. -/
lemma deriv_gFun_two_mul_lambdaZero {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : p₁ + p₂ ≤ 1)
    (hne : p₁ ≠ p₂) : deriv (gFun id (threeMassMeasure 1 p₁ p₂)
      (2 * (p₂ - p₁) / (log p₂ - log p₁))) (2 * asymLambdaZero p₁ p₂) = 0 := by
  have hlog := sub_ne_zero.mpr (log_injOn_pos.ne hp₂ hp₁ hne.symm)
  rw [deriv_gFun_asym hp₁.le hp₂.le hp₃, asymU0_two_mul_lambdaZero hp₁ hp₂, div_one,
    asymU1_two_mul_lambdaZero hp₁ hp₂, two_mul_lambdaZero_eq hp₁ hp₂]; field_simp [hlog]; ring

/-- Reflection symmetry of `M_Y''` around `λ₀`: `M_Y''(2 λ₀ - t) = M_Y''(t)`. -/
lemma iteratedDeriv_two_centeredCGF_reflect {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hp₃ : p₁ + p₂ ≤ 1) (t : ℝ) :
    iteratedDeriv 2 (centeredCGF id (threeMassMeasure 1 p₁ p₂)) (2 * asymLambdaZero p₁ p₂ - t) =
      iteratedDeriv 2 (centeredCGF id (threeMassMeasure 1 p₁ p₂)) t := by
  have hexp := integrableExpSet_sub_mean_threeMassMeasure 1 hp₁.le hp₂.le hp₃
  have h1 := iteratedDeriv_two_gFun (X := id) hexp 0 (2 * asymLambdaZero p₁ p₂ - t)
  rw [iteratedDeriv_two_gFun_asym hp₁.le hp₂.le hp₃ 0 _, asymU0_reflect hp₁ hp₂ t] at h1
  linarith [iteratedDeriv_two_gFun (X := id) hexp 0 t,
    iteratedDeriv_two_gFun_asym hp₁.le hp₂.le hp₃ 0 t]

end AsymmetricFunctions

section Regime1Analysis

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- Value of `asymN` at the reflection center `λ₀`. -/
lemma asymN_lambdaZero {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    asymN p₁ p₂ (asymLambdaZero p₁ p₂) =
      (4 * sqrt (p₁ * p₂) - (1 - p₁ - p₂)) * (2 * sqrt (p₁ * p₂) + (1 - p₁ - p₂)) := by
  have h := asymU0_add_lambdaZero hp₁ hp₂ 0; rw [add_zero, cosh_zero, mul_one] at h
  rw [asymN_def, h]; linear_combination -8 * sq_sqrt (mul_pos hp₁ hp₂).le

private lemma asymN_lambdaZero_lt {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₁₂ : p₁ + p₂ < 1)
    {lam : ℝ} (hne : lam ≠ asymLambdaZero p₁ p₂) :
    asymN p₁ p₂ (asymLambdaZero p₁ p₂) < asymN p₁ p₂ lam := by
  set δ := lam - asymLambdaZero p₁ p₂
  have h1 := asymU0_add_lambdaZero hp₁ hp₂ δ; rw [add_sub_cancel] at h1
  have h2 := asymU0_add_lambdaZero hp₁ hp₂ 0; rw [add_zero, cosh_zero, mul_one] at h2
  have hcosh : (exp δ - 1) ^ 2 * exp (-δ) = 2 * cosh δ - 2 := by
    rw [cosh_eq, exp_neg]; field_simp [(exp_pos δ).ne']; ring
  have hpos : 0 < (exp δ - 1) ^ 2 * exp (-δ) := mul_pos (sq_pos_of_ne_zero
    (sub_ne_zero.mpr (by simpa using exp_injective.ne (sub_ne_zero.mpr hne)))) (exp_pos _)
  rw [asymN_def, asymN_def, h1, h2]
  nlinarith [mul_pos (by linarith : 0 < 1 - p₁ - p₂) (sqrt_pos.mpr (mul_pos hp₁ hp₂))]

/-- In Regime 1 (`1 - p₁ - p₂ ≤ 4 √(p₁ p₂)`), `asymN p₁ p₂ lam > 0` away from `λ₀`. -/
lemma asymN_pos_of_ne_of_regime1 {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₁₂ : p₁ + p₂ < 1)
    (hreg : 1 - p₁ - p₂ ≤ 4 * sqrt (p₁ * p₂)) {lam : ℝ} (hne : lam ≠ asymLambdaZero p₁ p₂) :
    0 < asymN p₁ p₂ lam :=
  ((asymN_lambdaZero hp₁ hp₂).symm ▸ mul_nonneg (by linarith)
    (add_nonneg (by positivity) (by linarith))).trans_lt (asymN_lambdaZero_lt hp₁ hp₂ hp₁₂ hne)

/-- In Regime 1 (`1 - p₁ - p₂ ≤ 4 √(p₁ p₂)`), `0 ≤ asymN p₁ p₂ lam` everywhere. -/
lemma asymN_nonneg_of_regime1 {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₁₂ : p₁ + p₂ < 1)
    (hreg : 1 - p₁ - p₂ ≤ 4 * sqrt (p₁ * p₂)) (lam : ℝ) : 0 ≤ asymN p₁ p₂ lam :=
  (eq_or_ne lam (asymLambdaZero p₁ p₂)).elim (fun h ↦ h ▸ (asymN_lambdaZero hp₁ hp₂).symm ▸
    mul_nonneg (by linarith) (add_nonneg (by positivity) (by linarith)))
    fun hne ↦ (asymN_pos_of_ne_of_regime1 hp₁ hp₂ hp₁₂ hreg hne).le

/-- In strict Regime 1 (`1 - p₁ - p₂ < 4 √(p₁ p₂)`), `asymN p₁ p₂ lam > 0` everywhere. -/
lemma asymN_pos_of_strict_regime1 {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₁₂ : p₁ + p₂ < 1)
    (hreg : 1 - p₁ - p₂ < 4 * sqrt (p₁ * p₂)) (lam : ℝ) : 0 < asymN p₁ p₂ lam :=
  (eq_or_ne lam (asymLambdaZero p₁ p₂)).elim (fun h ↦ h ▸ (asymN_lambdaZero hp₁ hp₂).symm ▸
    mul_pos (by linarith) (add_pos_of_pos_of_nonneg (by positivity) (by linarith)))
    fun hne ↦ asymN_pos_of_ne_of_regime1 hp₁ hp₂ hp₁₂ hreg.le hne

/-- Discriminant and Vieta root equivalence for `asymP` in Regime 1 (Appendix B). -/
lemma asymP_discriminant_roots_of_regime1 {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hp₁₂ : p₁ + p₂ < 1) : 1 - p₁ - p₂ ≤ 4 * sqrt (p₁ * p₂) ↔
      asymDelta p₁ p₂ ≤ 0 ∨ (0 < asymDelta p₁ p₂ ∧ ∃ r₁ r₂ : ℝ, r₁ < r₂ ∧ r₂ < 0 ∧
        ∀ x : ℝ, asymP p₁ p₂ x = p₂ * (1 - p₁ - p₂) * (x - r₁) * (x - r₂)) := by
  set p₃ := 1 - p₁ - p₂; have hp₃ : 0 < p₃ := by linarith
  refine ⟨fun hreg ↦ ?_, fun h ↦ by_contra fun hgt ↦ ?_⟩
  · have hsq : p₃ ^ 2 ≤ 16 * p₁ * p₂ := by
      nlinarith [mul_self_le_mul_self hp₃.le hreg, sq_sqrt (mul_pos hp₁ hp₂).le]
    rcases le_or_gt (4 * p₁ * p₂) (p₃ ^ 2) with hge | hlt
    · exact Or.inl <| by
        rw [asymDelta_def]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    · have hdelta : 0 < asymDelta p₁ p₂ := by rw [asymDelta_def]; nlinarith [mul_pos hp₁ hp₂]
      set b := p₃ ^ 2 - 8 * p₁ * p₂; set d := sqrt (asymDelta p₁ p₂); set den := 2 * p₂ * p₃
      have hden : 0 < den := by positivity
      have hd_lt : d < -b := (sqrt_lt' (by linarith)).mpr <| by
        have : b ^ 2 - asymDelta p₁ p₂ = 4 * p₁ * p₂ * p₃ ^ 2 := by
          rw [asymDelta_def]; dsimp [b, p₃]; ring
        nlinarith [mul_pos (mul_pos hp₁ hp₂) (sq_pos_of_pos hp₃)]
      refine Or.inr ⟨hdelta, (b - d) / den, (b + d) / den, div_lt_div_of_pos_right
        (by linarith [sqrt_pos.mpr hdelta]) hden, div_neg_of_neg_of_pos (by linarith) hden,
        fun x ↦ ?_⟩
      have hdsq : d ^ 2 = asymDelta p₁ p₂ := sq_sqrt hdelta.le; rw [asymDelta_def] at hdsq
      rw [asymP_def]; dsimp [den, b, p₃] at *; field_simp; linear_combination hdsq
  · have hsq : 16 * p₁ * p₂ < p₃ ^ 2 := by
      nlinarith [mul_self_lt_mul_self (by positivity) (not_le.mp hgt),
        sq_sqrt (mul_pos hp₁ hp₂).le]
    have hdelta : 0 < asymDelta p₁ p₂ := by rw [asymDelta_def]; nlinarith [mul_pos hp₁ hp₂]
    rcases h with hle | ⟨_, _, r₂, _, hr₂, hfac⟩
    · linarith
    · have h0 : asymP p₁ p₂ r₂ = 0 := by rw [hfac r₂]; ring
      rw [asymP_def] at h0; nlinarith [mul_pos (mul_pos hp₂ hp₃) (sq_pos_of_neg hr₂),
        mul_pos (by linarith [mul_pos hp₁ hp₂] : 0 < p₃ ^ 2 - 8 * p₁ * p₂) (neg_pos.mpr hr₂),
        mul_pos hp₁ hp₃]

/-- Negative sign of `g^{(3)}` below `λ₀` whenever `0 < asymN p₁ p₂ lam`. -/
lemma iteratedDeriv_three_gFun_neg_of_asymN_pos {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hp₁₂ : p₁ + p₂ < 1) {lam : ℝ} (hlam : lam < asymLambdaZero p₁ p₂)
    (hN : 0 < asymN p₁ p₂ lam) (s : ℝ) :
    iteratedDeriv 3 (gFun id (threeMassMeasure 1 p₁ p₂) s) lam < 0 := by
  rw [iteratedDeriv_three_gFun_asym hp₁.le hp₂.le hp₁₂.le]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ((asymU1_neg_iff hp₁ hp₂).mpr hlam) hN)
    (pow_pos (asymU0_pos hp₁.le hp₂.le hp₁₂.le lam) 3)

/-- Positive sign of `g^{(3)}` above `λ₀` whenever `0 < asymN p₁ p₂ lam`. -/
lemma iteratedDeriv_three_gFun_pos_of_asymN_pos {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hp₁₂ : p₁ + p₂ < 1) {lam : ℝ} (hlam : asymLambdaZero p₁ p₂ < lam)
    (hN : 0 < asymN p₁ p₂ lam) (s : ℝ) :
    0 < iteratedDeriv 3 (gFun id (threeMassMeasure 1 p₁ p₂) s) lam := by
  rw [iteratedDeriv_three_gFun_asym hp₁.le hp₂.le hp₁₂.le]
  exact div_pos (mul_pos ((asymU1_pos_iff hp₁ hp₂).mpr hlam) hN)
    (pow_pos (asymU0_pos hp₁.le hp₂.le hp₁₂.le lam) 3)

/-- Value of `g''` at the reflection center `λ₀` (`arxive.tex` Appendix B). -/
lemma iteratedDeriv_two_gFun_lambdaZero {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hp₁₂ : p₁ + p₂ < 1) (s : ℝ) :
    iteratedDeriv 2 (gFun id (threeMassMeasure 1 p₁ p₂) s) (asymLambdaZero p₁ p₂) =
      s - 2 * sqrt (p₁ * p₂) / (1 - p₁ - p₂ + 2 * sqrt (p₁ * p₂)) := by
  have hden : 1 - p₁ - p₂ + 2 * sqrt (p₁ * p₂) ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg (by linarith) (by positivity))
  rw [iteratedDeriv_two_gFun_asym hp₁.le hp₂.le hp₁₂.le, show asymU0 p₁ p₂ (asymLambdaZero p₁ p₂) =
    1 - p₁ - p₂ + 2 * sqrt (p₁ * p₂) by simpa using asymU0_add_lambdaZero hp₁ hp₂ 0]
  congr 1; field_simp [hden]; linear_combination -4 * sq_sqrt (mul_pos hp₁ hp₂).le

/-- Non-negativity of `gFun` on `threeMassMeasure 1 p₁ p₂` from global non-negativity of `g''`. -/
lemma gFun_threeMass_nonneg_of_secondDeriv_nonneg {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp₃ : p₁ + p₂ ≤ 1) {s : ℝ}
    (h2 : ∀ t : ℝ, 0 ≤ iteratedDeriv 2 (gFun id (threeMassMeasure 1 p₁ p₂) s) t) (lam : ℝ) :
    0 ≤ gFun id (threeMassMeasure 1 p₁ p₂) s lam := by
  set g := gFun id (threeMassMeasure 1 p₁ p₂) s
  have := isProbabilityMeasure_threeMassMeasure (a := 1) hp₁ hp₂ hp₃
  have hexp := integrableExpSet_sub_mean_threeMassMeasure 1 hp₁ hp₂ hp₃
  have hc := contDiff_gFun (X := id) hexp s; have hd0 := deriv_gFun_zero (X := id) hexp s
  have hc1 : ContDiff ℝ 1 (deriv g) := (hc.of_le (by simp)).deriv'
  have hm : Monotone (deriv g) := monotone_of_deriv_nonneg (hc1.differentiable (by simp))
    fun t ↦ by rw [← iteratedDeriv_one, ← iteratedDeriv_succ']; exact h2 t
  have hd := hc.differentiable (by simp : (⊤ : WithTop ℕ∞) ≠ 0)
  have hpos : MonotoneOn g (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    hc.continuous.continuousOn hd.differentiableOn fun t ht ↦
      hd0 ▸ hm (by rw [interior_Ici] at ht; exact ht.le)
  have hneg : AntitoneOn g (Iic 0) := antitoneOn_of_deriv_nonpos (convex_Iic 0)
    hc.continuous.continuousOn hd.differentiableOn fun t ht ↦
      hd0 ▸ hm (by rw [interior_Iic] at ht; exact ht.le)
  simpa [show g 0 = 0 from gFun_zero s] using (le_total 0 lam).elim (fun h ↦ hpos le_rfl h h)
    fun h ↦ hneg h le_rfl h

/-- Strict monotonicity/antitonicity of `g''(·; s)` on `(-∞, λ₀]` and `[λ₀, hi]` when
`asymN > 0` on `(-∞, hi] \ {λ₀}`. -/
lemma gFun_secondDeriv_mono_of_asymN_pos {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hp₁₂ : p₁ + p₂ < 1) {hi : ℝ} (hN : ∀ t ≤ hi, t ≠ asymLambdaZero p₁ p₂ → 0 < asymN p₁ p₂ t)
    (hlam0 : asymLambdaZero p₁ p₂ ≤ hi) (s : ℝ) :
    StrictAntiOn (iteratedDeriv 2 (gFun id (threeMassMeasure 1 p₁ p₂) s))
        (Iic (asymLambdaZero p₁ p₂)) ∧
      StrictMonoOn (iteratedDeriv 2 (gFun id (threeMassMeasure 1 p₁ p₂) s))
        (Icc (asymLambdaZero p₁ p₂) hi) := by
  have hd : ∀ t, HasDerivAt (iteratedDeriv 2 (gFun id (threeMassMeasure 1 p₁ p₂) s))
      (iteratedDeriv 3 (gFun id (threeMassMeasure 1 p₁ p₂) s) t) t := fun t ↦ by
    rw [iteratedDeriv_three_gFun_asym hp₁.le hp₂.le hp₁₂.le]
    exact hasDerivAt_iteratedDeriv_two_gFun_asym hp₁.le hp₂.le hp₁₂.le s t
  have hc := continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  refine ⟨strictAntiOn_of_deriv_neg (convex_Iic _) hc.continuousOn fun t ht ↦ ?_,
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun t ht ↦ ?_⟩
  · rw [interior_Iic] at ht; rw [(hd t).deriv]
    exact iteratedDeriv_three_gFun_neg_of_asymN_pos hp₁ hp₂ hp₁₂ ht
      (hN t (ht.le.trans hlam0) ht.ne) s
  · rw [interior_Icc] at ht; rw [(hd t).deriv]
    exact iteratedDeriv_three_gFun_pos_of_asymN_pos hp₁ hp₂ hp₁₂ ht.1 (hN t ht.2.le ht.1.ne') s

/-- In Regime 1, `g''(·; s)` is strictly decreasing on `(-∞, λ₀]` and strictly increasing on
`[λ₀, ∞)`. -/
lemma strictAntiOn_and_strictMonoOn_iteratedDeriv_two_gFun_of_regime1 {p₁ p₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₁₂ : p₁ + p₂ < 1)
    (hreg : 1 - p₁ - p₂ ≤ 4 * sqrt (p₁ * p₂)) (s : ℝ) :
    StrictAntiOn (iteratedDeriv 2 (gFun id (threeMassMeasure 1 p₁ p₂) s))
        (Iic (asymLambdaZero p₁ p₂)) ∧
      StrictMonoOn (iteratedDeriv 2 (gFun id (threeMassMeasure 1 p₁ p₂) s))
        (Ici (asymLambdaZero p₁ p₂)) :=
  let hN := fun (_ : ℝ) _ _ hne ↦ asymN_pos_of_ne_of_regime1 hp₁ hp₂ hp₁₂ hreg hne
  ⟨(gFun_secondDeriv_mono_of_asymN_pos hp₁ hp₂ hp₁₂ (hN _) le_rfl s).1, fun _ hx y _ hxy ↦
    (gFun_secondDeriv_mono_of_asymN_pos hp₁ hp₂ hp₁₂ (hN y) (hx.trans hxy.le) s).2
      ⟨hx, hxy.le⟩ ⟨hx.trans hxy.le, le_rfl⟩ hxy⟩

private lemma gFun_nonneg_of_regime1_min_nonneg {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hp₁₂ : p₁ + p₂ < 1) (hreg : 1 - p₁ - p₂ ≤ 4 * sqrt (p₁ * p₂)) {s : ℝ}
    (hmin : 0 ≤ iteratedDeriv 2 (gFun id (threeMassMeasure 1 p₁ p₂) s) (asymLambdaZero p₁ p₂))
    (lam : ℝ) : 0 ≤ gFun id (threeMassMeasure 1 p₁ p₂) s lam :=
  have ⟨hanti, hmono⟩ :=
    strictAntiOn_and_strictMonoOn_iteratedDeriv_two_gFun_of_regime1 hp₁ hp₂ hp₁₂ hreg s
  gFun_threeMass_nonneg_of_secondDeriv_nonneg hp₁.le hp₂.le hp₁₂.le (fun t ↦ (le_total t
    (asymLambdaZero p₁ p₂)).elim (fun ht ↦ hmin.trans (hanti.antitoneOn ht le_rfl ht))
      fun ht ↦ hmin.trans (hmono.monotoneOn le_rfl ht ht)) lam

/-- Upper bound `2 √(p₁ p₂) / (p₃ + 2 √(p₁ p₂))` is a valid variance proxy in Regime 1. -/
lemma isVarianceProxy_regime1_upper {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hp₁₂ : p₁ + p₂ < 1) (hreg : 1 - p₁ - p₂ ≤ 4 * sqrt (p₁ * p₂)) :
    IsVarianceProxy id (threeMassMeasure 1 p₁ p₂)
      (2 * sqrt (p₁ * p₂) / (1 - p₁ - p₂ + 2 * sqrt (p₁ * p₂))) :=
  have := isProbabilityMeasure_threeMassMeasure (a := 1) hp₁.le hp₂.le hp₁₂.le
  (isVarianceProxy_iff_gFun_nonneg (X := id) (integrableExpSet_sub_mean_threeMassMeasure 1 hp₁.le
    hp₂.le hp₁₂.le) (div_pos (by positivity) (add_pos_of_pos_of_nonneg (by linarith)
      (by positivity)))).mpr <| gFun_nonneg_of_regime1_min_nonneg hp₁ hp₂ hp₁₂ hreg
        (by rw [iteratedDeriv_two_gFun_lambdaZero hp₁ hp₂ hp₁₂, sub_self])

/-- Optimal variance proxy upper bound in Regime 1 (`arxive.tex` Appendix B). -/
lemma optimalVarianceProxy_le_regime1_upper {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hp₁₂ : p₁ + p₂ < 1) (hreg : 1 - p₁ - p₂ ≤ 4 * sqrt (p₁ * p₂)) :
    optimalVarianceProxy id (threeMassMeasure 1 p₁ p₂) ≤
      2 * sqrt (p₁ * p₂) / (1 - p₁ - p₂ + 2 * sqrt (p₁ * p₂)) := by
  rw [optimalVarianceProxy_def]
  exact csInf_le bddBelow_isVarianceProxy (isVarianceProxy_regime1_upper hp₁ hp₂ hp₁₂ hreg)

/-- Below `2 √(p₁ p₂) / (p₃ + 2 √(p₁ p₂))` (for `0 < s`), `g''(·; s)` has exactly two zeros
`λ₁ < λ₀ < λ₂` on `ℝ`, with `λ₂ ≤ 0` when `s ≥ Var[Y]` and `p₁ < p₂`. -/
lemma exists_two_zeros_iteratedDeriv_two_gFun_of_regime1 {p₁ p₂ : ℝ} (hp₁ : 0 < p₁)
    (hp₂ : 0 < p₂) (hp₁₂ : p₁ + p₂ < 1) (hreg : 1 - p₁ - p₂ ≤ 4 * sqrt (p₁ * p₂))
    {s : ℝ} (hs_pos : 0 < s)
    (hs_lt : s < 2 * sqrt (p₁ * p₂) / (1 - p₁ - p₂ + 2 * sqrt (p₁ * p₂))) :
    ∃ lam₁ lam₂ : ℝ, lam₁ < asymLambdaZero p₁ p₂ ∧ asymLambdaZero p₁ p₂ < lam₂ ∧
      (Var[id; threeMassMeasure 1 p₁ p₂] ≤ s → p₁ < p₂ → lam₂ ≤ 0) ∧
      iteratedDeriv 2 (gFun id (threeMassMeasure 1 p₁ p₂) s) lam₁ = 0 ∧
      iteratedDeriv 2 (gFun id (threeMassMeasure 1 p₁ p₂) s) lam₂ = 0 ∧
      ∀ lam, iteratedDeriv 2 (gFun id (threeMassMeasure 1 p₁ p₂) s) lam = 0 →
        lam = lam₁ ∨ lam = lam₂ := by
  set g := gFun id (threeMassMeasure 1 p₁ p₂) s; set lam0 := asymLambdaZero p₁ p₂
  have := isProbabilityMeasure_threeMassMeasure (a := 1) hp₁.le hp₂.le hp₁₂.le
  have hexp := integrableExpSet_sub_mean_threeMassMeasure 1 hp₁.le hp₂.le hp₁₂.le
  have ht := tendsto_iteratedDeriv_two_gFun_threeMassMeasure 1 hp₁.le hp₂.le hp₁₂.le s
  obtain ⟨R₁, hR₁⟩ := eventually_atBot.mp (ht.mono_left le_sup_left <| lt_mem_nhds hs_pos)
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp (ht.mono_left le_sup_right <| lt_mem_nhds hs_pos)
  have hmin : iteratedDeriv 2 g lam0 < 0 := by
    rw [iteratedDeriv_two_gFun_lambdaZero hp₁ hp₂ hp₁₂ s]; linarith
  have hc := (contDiff_gFun (X := id) hexp s).continuous_iteratedDeriv 2 (by simp)
  obtain ⟨lam₁, h1, h1_eq⟩ := intermediate_value_Icc' (min_le_right R₁ lam0) hc.continuousOn
    ⟨hmin.le, (hR₁ _ (min_le_left _ _)).le⟩
  obtain ⟨lam₂, h2, h2_eq⟩ := intermediate_value_Icc (le_max_right R₂ lam0) hc.continuousOn
    ⟨hmin.le, (hR₂ _ (le_max_left _ _)).le⟩
  obtain ⟨hanti, hmono⟩ :=
    strictAntiOn_and_strictMonoOn_iteratedDeriv_two_gFun_of_regime1 hp₁ hp₂ hp₁₂ hreg s
  refine ⟨lam₁, lam₂, lt_of_le_of_ne h1.2 (fun h ↦ hmin.ne (h ▸ h1_eq)),
    lt_of_le_of_ne h2.1 (fun h ↦ hmin.ne (h.symm ▸ h2_eq)), fun hs_var hp12 ↦ ?_, h1_eq, h2_eq,
    fun lam hl ↦ (le_total lam lam0).elim (fun h ↦ Or.inl (hanti.injOn h h1.2 (hl.trans
      h1_eq.symm))) fun h ↦ Or.inr (hmono.injOn h h2.1 (hl.trans h2_eq.symm))⟩
  have h0 : 0 ≤ iteratedDeriv 2 g 0 := by
    rw [iteratedDeriv_two_gFun_zero (X := id) hexp s]; linarith
  by_contra hgt
  linarith [hmono ((asymLambdaZero_neg_iff hp₁ hp₂).mpr hp12).le h2.1 (not_le.mp hgt)]

private lemma exists_unique_zero_of_strict {f : ℝ → ℝ} {s : Set ℝ}
    (h : StrictAntiOn f s ∨ StrictMonoOn f s) : ∃ z : ℝ, ∀ x ∈ s, f x = 0 → x = z :=
  (em (∃ z ∈ s, f z = 0)).elim (fun ⟨z, hz, hz0⟩ ↦ ⟨z, fun _ hx fx ↦ h.elim
    (·.injOn hx hz (fx.trans hz0.symm)) (·.injOn hx hz (fx.trans hz0.symm))⟩)
    fun hn ↦ ⟨0, fun x hx fx ↦ absurd ⟨x, hx, fx⟩ hn⟩

/-- Whenever `0 < asymN p₁ p₂ t` holds on `(-∞, 0] \ {λ₀}` with `p₁ < p₂`,
`Var[Y] < 2 (p₂ - p₁) / (log p₂ - log p₁)` and non-negativity of `g(·; t)` on `(-∞, 0]` for
`t ≥ Var[Y]` holds iff `2 (p₂ - p₁) / (log p₂ - log p₁) ≤ t`. -/
lemma gFun_nonneg_nonpos_iff_of_asymN_pos {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hp₁₂ : p₁ + p₂ < 1) (hp12 : p₁ < p₂)
    (hN : ∀ lam ≤ 0, lam ≠ asymLambdaZero p₁ p₂ → 0 < asymN p₁ p₂ lam) :
    Var[id; threeMassMeasure 1 p₁ p₂] < 2 * (p₂ - p₁) / (log p₂ - log p₁) ∧
      ∀ t ≥ Var[id; threeMassMeasure 1 p₁ p₂], (∀ x ≤ 0, 0 ≤ gFun id (threeMassMeasure 1 p₁ p₂) t x)
        ↔ 2 * (p₂ - p₁) / (log p₂ - log p₁) ≤ t := by
  set μ₃ := threeMassMeasure 1 p₁ p₂; set lam0 := asymLambdaZero p₁ p₂
  set s_sym := 2 * (p₂ - p₁) / (log p₂ - log p₁)
  have := isProbabilityMeasure_threeMassMeasure (a := 1) hp₁.le hp₂.le hp₁₂.le
  have hexp := integrableExpSet_sub_mean_threeMassMeasure 1 hp₁.le hp₂.le hp₁₂.le
  have ho := tendsto_centeredCGF_div_sq_threeMassMeasure 1 hp₁.le hp₂.le hp₁₂.le
  have hlam0_neg : lam0 < 0 := (asymLambdaZero_neg_iff hp₁ hp₂).mpr hp12
  have h2_mono_anti := gFun_secondDeriv_mono_of_asymN_pos hp₁ hp₂ hp₁₂ hN hlam0_neg.le
  have hvar_lt : Var[id; μ₃] < s_sym := by
    set v := Var[id; μ₃]; set g := gFun id μ₃ v; obtain ⟨hanti, hmono⟩ := h2_mono_anti v
    have h2_0 : iteratedDeriv 2 g 0 = 0 := by
      rw [iteratedDeriv_two_gFun_zero (X := id) hexp v, sub_self]
    have h2_2lam0 : iteratedDeriv 2 g (2 * lam0) = 0 := by
      have h1 := iteratedDeriv_two_gFun (X := id) hexp v (2 * lam0 - 0)
      rw [iteratedDeriv_two_centeredCGF_reflect hp₁ hp₂ hp₁₂.le 0, sub_zero] at h1
      linarith [iteratedDeriv_two_gFun (X := id) hexp v 0]
    have hc := contDiff_gFun (X := id) hexp v
    have hd_anti : StrictAntiOn (deriv g) (Icc (2 * lam0) 0) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.continuous_deriv (by simp)).continuousOn
        fun t ht ↦ by
          rw [interior_Icc] at ht; rw [← iteratedDeriv_one, ← iteratedDeriv_succ']
          exact (le_total t lam0).elim (fun h ↦ h2_2lam0 ▸ hanti (by linarith : 2 * lam0 ≤ lam0)
            h ht.1) fun h ↦ h2_0 ▸ hmono ⟨h, ht.2.le⟩ ⟨hlam0_neg.le, le_rfl⟩ ht.2
    have hg_mono : StrictMonoOn g (Icc (2 * lam0) 0) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuous.continuousOn fun t ht ↦ by
        rw [interior_Icc] at ht; exact deriv_gFun_zero (X := id) hexp v ▸
          hd_anti ⟨ht.1.le, ht.2.le⟩ ⟨by linarith, le_rfl⟩ ht.2
    have hgv : g (2 * lam0) < 0 := (gFun_zero (X := id) (P := μ₃) v) ▸
      hg_mono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    have h0 := gFun_two_mul_lambdaZero hp₁ hp₂ hp₁₂.le hp12.ne
    rw [show gFun id μ₃ s_sym (2 * lam0) = g (2 * lam0) + 1 / 2 * (2 * lam0) ^ 2 * (s_sym - v)
      by simp only [g, gFun_def]; ring] at h0
    nlinarith [sq_pos_of_ne_zero (by linarith : 2 * lam0 ≠ 0)]
  have h2_zeros : ∀ s > 0, ∃ z₁ z₂ : ℝ, ∀ lam < 0,
      iteratedDeriv 2 (gFun id μ₃ s) lam = 0 → lam = z₁ ∨ lam = z₂ := fun s _ ↦ by
    obtain ⟨z₁, hz₁⟩ := exists_unique_zero_of_strict (Or.inl (h2_mono_anti s).1)
    obtain ⟨z₂, hz₂⟩ := exists_unique_zero_of_strict (Or.inr (h2_mono_anti s).2)
    exact ⟨z₁, z₂, fun lam hlam heq ↦ (le_total lam lam0).elim (fun h ↦ Or.inl (hz₁ lam h heq))
      fun h ↦ Or.inr (hz₂ lam ⟨h, hlam.le⟩ heq)⟩
  exact ⟨hvar_lt, (lemmaMerged_repaired_neg hexp ho h2_zeros).2.2.1 (2 * lam0) s_sym
    (by linarith) (lt_of_le_of_lt (variance_nonneg _ _) hvar_lt)
    (gFun_two_mul_lambdaZero hp₁ hp₂ hp₁₂.le hp12.ne)
    (deriv_gFun_two_mul_lambdaZero hp₁ hp₂ hp₁₂.le hp12.ne)⟩

private lemma optimalVarianceProxy_unit_regime1_lt {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) (hp₁₂ : p₁ + p₂ < 1)
    (hreg : 1 - p₁ - p₂ ≤ 4 * sqrt (p₁ * p₂)) (hp12 : p₁ < p₂) :
    optimalVarianceProxy id (threeMassMeasure 1 p₁ p₂) = 2 * (p₂ - p₁) / (log p₂ - log p₁) ∧
      Var[id; threeMassMeasure 1 p₁ p₂] < 2 * (p₂ - p₁) / (log p₂ - log p₁) := by
  set μ₃ := threeMassMeasure 1 p₁ p₂; set s_sym := 2 * (p₂ - p₁) / (log p₂ - log p₁)
  have := isProbabilityMeasure_threeMassMeasure (a := 1) hp₁.1.le hp₂.1.le hp₁₂.le
  have hexp := integrableExpSet_sub_mean_threeMassMeasure 1 hp₁.1.le hp₂.1.le hp₁₂.le
  have ho := tendsto_centeredCGF_div_sq_threeMassMeasure 1 hp₁.1.le hp₂.1.le hp₁₂.le
  have hsub := isSubgaussian_threeMassMeasure hp₁.1.le hp₂.1.le hp₁₂.le (HasLaw.id (μ := μ₃))
  obtain ⟨hvar_lt, hneg_iff⟩ := gFun_nonneg_nonpos_iff_of_asymN_pos hp₁.1 hp₂.1 hp₁₂ hp12
    fun _ _ hne ↦ asymN_pos_of_ne_of_regime1 hp₁.1 hp₂.1 hp₁₂ hreg hne
  have hlam0 := ((asymLambdaZero_neg_iff hp₁.1 hp₂.1).mpr hp12).le
  have hmono := (strictAntiOn_and_strictMonoOn_iteratedDeriv_two_gFun_of_regime1
    hp₁.1 hp₂.1 hp₁₂ hreg s_sym).2
  have h0 : 0 ≤ iteratedDeriv 2 (gFun id μ₃ s_sym) 0 := by
    rw [iteratedDeriv_two_gFun_zero (X := id) hexp s_sym]; linarith
  have h_proxy : IsVarianceProxy id μ₃ s_sym := (isVarianceProxy_iff_gFun_nonneg (X := id) hexp
    (asymProxySym_pos hp₁.1 hp₂.1 hp12.ne)).mpr fun lam ↦ (le_or_gt lam 0).elim (((hneg_iff s_sym
      hvar_lt.le).mpr le_rfl) lam) fun hgt ↦ (prop01Zeros_no_zero_pos hexp ho hvar_lt.le
        (fun t ht ↦ by linarith [hmono hlam0 (hlam0.trans ht.le) ht]) lam hgt).le
  rw [optimalVarianceProxy_def]; exact ⟨le_antisymm (csInf_le bddBelow_isVarianceProxy h_proxy)
    (le_csInf hsub fun v hv ↦ (hneg_iff v (variance_le_of_isVarianceProxy hv)).mp fun x _ ↦
      (isVarianceProxy_iff_gFun_nonneg (X := id) hexp hv.1).mp hv x), hvar_lt⟩

private lemma optimalVarianceProxy_unit_regime1_eq {p : ℝ} (hp : p ∈ Ioo 0 1)
    (hp₁₂ : p + p < 1) (hreg : 1 - p - p ≤ 4 * sqrt (p * p)) :
    optimalVarianceProxy id (threeMassMeasure 1 p p) = Var[id; threeMassMeasure 1 p p] := by
  set μ₃ := threeMassMeasure 1 p p; set v := Var[id; μ₃]
  have := isProbabilityMeasure_threeMassMeasure (a := 1) hp.1.le hp.1.le hp₁₂.le
  have hexp := integrableExpSet_sub_mean_threeMassMeasure 1 hp.1.le hp.1.le hp₁₂.le
  have hsub := isSubgaussian_threeMassMeasure hp.1.le hp.1.le hp₁₂.le (HasLaw.id (μ := μ₃))
  have h_proxy : IsVarianceProxy id μ₃ v := (isVarianceProxy_iff_gFun_nonneg (X := id) hexp
    (variance_threeMassMeasure_pos one_pos hp hp hp₁₂ HasLaw.id)).mpr
      (gFun_nonneg_of_regime1_min_nonneg hp.1 hp.1 hp₁₂ hreg <| by
        rw [asymLambdaZero_def, div_self hp.1.ne', log_one, mul_zero,
          iteratedDeriv_two_gFun_zero (X := id) hexp v, sub_self])
  rw [optimalVarianceProxy_def]; exact le_antisymm (csInf_le bddBelow_isVarianceProxy h_proxy)
    (by rw [← optimalVarianceProxy_def]; exact variance_le_optimalVarianceProxy hsub)

private lemma asymProxySym_comm (p₁ p₂ : ℝ) : 2 * (p₁ - p₂) / (log p₁ - log p₂) =
    2 * (p₂ - p₁) / (log p₂ - log p₁) := by rw [← neg_div_neg_eq]; congr 1 <;> ring

/-- Theorem 3.2 (`TheoRegime1`): in Regime 1 (`1 - p₁ - p₂ ≤ 4 √(p₁ p₂)`), the optimal variance
proxy of `X ~ threeMassMeasure a p₁ p₂` is `a² · 2 (p₂ - p₁) / (log p₂ - log p₁)` when `p₁ ≠ p₂`,
and equals `Var[X] = 2 a² p₁` when `p₁ = p₂`. -/
theorem theoRegime1 {a p₁ p₂ : ℝ} (ha : 0 < a) (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1)
    (hp₁₂ : p₁ + p₂ < 1) (hreg : 1 - p₁ - p₂ ≤ 4 * sqrt (p₁ * p₂))
    (hX : HasLaw X (threeMassMeasure a p₁ p₂) P) : (p₁ ≠ p₂ → optimalVarianceProxy X P =
      a ^ 2 * (2 * (p₂ - p₁) / (log p₂ - log p₁))) ∧
      (p₁ = p₂ → optimalVarianceProxy X P = Var[X; P] ∧ Var[X; P] = 2 * a ^ 2 * p₁) := by
  have hscale := optimalVarianceProxy_threeMassMeasure_scale ha.ne' hp₁.1.le hp₂.1.le hp₁₂.le hX
  refine ⟨fun hne ↦ ?_, fun heq ↦ ?_⟩
  · rw [hscale]; congr 1; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (optimalVarianceProxy_unit_regime1_lt hp₁ hp₂ hp₁₂ hreg hlt).1
    · rw [optimalVarianceProxy_threeMassMeasure_swap 1 hp₁.1.le hp₂.1.le hp₁₂.le,
        (optimalVarianceProxy_unit_regime1_lt hp₂ hp₁ (by linarith)
          (by rw [mul_comm p₂ p₁]; linarith) hgt).1, asymProxySym_comm]
  · subst heq; have hvar : Var[X; P] = 2 * a ^ 2 * p₁ := by
      rw [variance_threeMassMeasure_eq hp₁.1.le hp₁.1.le hp₁₂.le hX]; ring
    exact ⟨by rw [hscale, optimalVarianceProxy_unit_regime1_eq hp₁ hp₁₂ hreg,
      variance_threeMassMeasure_eq hp₁.1.le hp₁.1.le hp₁₂.le HasLaw.id, hvar]; ring, hvar⟩

/-- Symmetric specialization of the Regime 1 boundary in Corollary 3.3
(`Strictsub-GaussianityRegime1`, second sentence): for `p ∈ (0, 1/2)`,
`1 - p - p ≤ 4 √(p * p)` holds if and only if `1/6 ≤ p`. -/
theorem strictSubgaussianityRegime1_symm_iff {p : ℝ} (hp : p ∈ Ioo 0 (1 / 2)) :
    1 - p - p ≤ 4 * sqrt (p * p) ↔ 1 / 6 ≤ p := by
  rw [sqrt_mul_self hp.1.le]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Corollary 3.3 (`Strictsub-GaussianityRegime1`): in Regime 1 (`1 - p₁ - p₂ ≤ 4 √(p₁ p₂)`),
`X` is strictly sub-Gaussian iff `p₁ = p₂`, which in turn forces `1/6 ≤ p₁` (with the full
symmetric equivalence `1 - 2p ≤ 4 √(p²) ↔ 1/6 ≤ p` given by
`strictSubgaussianityRegime1_symm_iff`). -/
theorem strictSubgaussianityRegime1 {a p₁ p₂ : ℝ} (ha : 0 < a) (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) (hp₁₂ : p₁ + p₂ < 1) (hreg : 1 - p₁ - p₂ ≤ 4 * sqrt (p₁ * p₂))
    (hX : HasLaw X (threeMassMeasure a p₁ p₂) P) :
    (IsStrictlySubgaussian X P ↔ p₁ = p₂) ∧ (p₁ = p₂ → 1 / 6 ≤ p₁) := by
  have hsub := isSubgaussian_threeMassMeasure hp₁.1.le hp₂.1.le hp₁₂.le hX
  obtain ⟨hneq, heq⟩ := theoRegime1 ha hp₁ hp₂ hp₁₂ hreg hX
  refine ⟨⟨fun hstrict ↦ by_contra fun hne ↦ ?_, fun hp_eq ↦ ⟨hsub, (heq hp_eq).1⟩⟩,
    fun hp_eq ↦ by
      subst hp_eq
      exact (strictSubgaussianityRegime1_symm_iff ⟨hp₁.1, by linarith⟩).mp hreg⟩
  have h1 := mul_left_cancel₀ (sq_pos_of_pos ha).ne'
    ((hneq hne).symm.trans (hstrict.2.trans
      (variance_threeMassMeasure_eq hp₁.1.le hp₂.1.le hp₁₂.le hX)))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hv := (optimalVarianceProxy_unit_regime1_lt hp₁ hp₂ hp₁₂ hreg hlt).2
    rw [variance_threeMassMeasure_eq hp₁.1.le hp₂.1.le hp₁₂.le HasLaw.id] at hv; linarith
  · have hv := (optimalVarianceProxy_unit_regime1_lt hp₂ hp₁ (by linarith)
      (by rw [mul_comm p₂ p₁]; linarith) hgt).2
    rw [variance_threeMassMeasure_eq hp₂.1.le hp₁.1.le (by linarith) HasLaw.id,
      asymProxySym_comm] at hv; linarith

end Regime1Analysis

end Papers.arxiv_2510_06132
