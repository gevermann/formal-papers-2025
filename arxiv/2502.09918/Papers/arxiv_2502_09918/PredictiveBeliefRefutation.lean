module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Knaup, Jovin D'sa, Behdad Chalaki,
   Hossein Nourkhiz Mahjoub, Ehsan Moradi-Pari, Panagiotis Tsiotras, "Dual Control for
   Interactive Autonomous Merging with Model Predictive Diffusion", arXiv:2502.09918 (v1),
   https://arxiv.org/abs/2502.09918. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2502_09918.BayesianFiltering

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Linear-Gaussian Refutation of Predictive Belief and Expected Posterior Claims

This module establishes the standard-Lean-axioms counterexample refuting `thm:predictive_belief`
(`eq:bayesian_predictive`) and the faulty proof step/equivalence in `cor:expected_belief` of Knaup
et al., `arXiv:2502.09918v1`, together with a joint non-vacuity witness on a canonical 1D
linear-Gaussian control system.

## Main declarations

* `Papers.«arxiv-2502.09918».integral_gaussianPDFReal_mul`: closed-form inner product of two 1D
  Gaussian densities.
* `Papers.«arxiv-2502.09918».lgPrior`, `Papers.«arxiv-2502.09918».lgTransition`,
  `Papers.«arxiv-2502.09918».lgCtrlTransition`: 1D linear/bilinear Gaussian models.
* `Papers.«arxiv-2502.09918».nonvacuity_linearGaussianModel`: joint satisfiability of all standing
  assumptions of Sections II–III on `(lgPrior, lgTransition)`.
* `Papers.«arxiv-2502.09918».thm_predictive_belief_refuted`,
  `Papers.«arxiv-2502.09918».thm_predictive_belief_control_refuted`: disproof of
  `thm:predictive_belief` (`eq:bayesian_predictive`) and its spurious `u`-dependence.
* `Papers.«arxiv-2502.09918».cor_expected_belief_refuted`,
  `Papers.«arxiv-2502.09918».dropping_bayes_denominator_refuted`: disproof of
  `cor:expected_belief` equivalence to `eq:bayesian_predictive` and of dropping `Z(x₁)`.

## Source correspondence

* `main.tex:351-384` (`thm:predictive_belief`, `eq:bayesian_predictive`):
  `predictiveFactor_linearGaussian`, `thm_predictive_belief_refuted`,
  `thm_predictive_belief_control_refuted`.
* `main.tex:386-413` (`cor:expected_belief`, `eq:expected_belief`):
  `cor_expected_belief_refuted`, `dropping_bayes_denominator_refuted`.
-/

public section

namespace Papers.arxiv_2502_09918

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal

section GaussianCounterexample

/-- Closed-form product integral of two 1D Gaussian probability density functions:
`∫ x, N(m₁, v₁)(x) * N(m₂, v₂)(x) dx = N(m₁, v₁ + v₂)(m₂)`. -/
theorem integral_gaussianPDFReal_mul (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    ∫ x : ℝ, gaussianPDFReal m₁ v₁ x * gaussianPDFReal m₂ v₂ x =
      gaussianPDFReal m₁ (v₁ + v₂) m₂ := by
  have hv₁r : (0 : ℝ) < v₁ := hv₁
  have hv₂r : (0 : ℝ) < v₂ := hv₂
  have hsum : (0 : ℝ) < (v₁ : ℝ) + v₂ := add_pos hv₁r hv₂r
  set a : ℝ := ((v₁ : ℝ) + v₂) / (2 * (v₁ : ℝ) * v₂)
  set μc : ℝ := ((v₂ : ℝ) * m₁ + (v₁ : ℝ) * m₂) / ((v₁ : ℝ) + v₂)
  have ha_pos : 0 < a := by positivity
  have h_integrand :
      ∀ x : ℝ,
        gaussianPDFReal m₁ v₁ x * gaussianPDFReal m₂ v₂ x =
          (√(2 * π * v₁))⁻¹ * (√(2 * π * v₂))⁻¹ *
            exp (-(m₁ - m₂) ^ 2 / (2 * ((v₁ : ℝ) + v₂))) *
            exp (-a * (x - μc) ^ 2) := by
    intro x
    simp only [gaussianPDFReal_def]
    have hexp :
        -(x - m₁) ^ 2 / (2 * (v₁ : ℝ)) + -(x - m₂) ^ 2 / (2 * (v₂ : ℝ)) =
          -(m₁ - m₂) ^ 2 / (2 * ((v₁ : ℝ) + v₂)) + (-a * (x - μc) ^ 2) := by
      simp only [a, μc]
      field_simp [hv₁r.ne', hv₂r.ne', hsum.ne']
      ring
    calc
      (√(2 * π * v₁))⁻¹ * exp (-(x - m₁) ^ 2 / (2 * v₁)) *
          ((√(2 * π * v₂))⁻¹ * exp (-(x - m₂) ^ 2 / (2 * v₂)))
        = (√(2 * π * v₁))⁻¹ * (√(2 * π * v₂))⁻¹ *
            (exp (-(x - m₁) ^ 2 / (2 * v₁)) * exp (-(x - m₂) ^ 2 / (2 * v₂))) := by ring
      _ = (√(2 * π * v₁))⁻¹ * (√(2 * π * v₂))⁻¹ *
            exp (-(x - m₁) ^ 2 / (2 * v₁) + -(x - m₂) ^ 2 / (2 * v₂)) := by
          rw [← Real.exp_add]
      _ = (√(2 * π * v₁))⁻¹ * (√(2 * π * v₂))⁻¹ *
            (exp (-(m₁ - m₂) ^ 2 / (2 * ((v₁ : ℝ) + v₂))) * exp (-a * (x - μc) ^ 2)) := by
          rw [hexp, Real.exp_add]
      _ = _ := by ring
  simp_rw [h_integrand, integral_const_mul,
    integral_sub_right_eq_self (fun z => exp (-a * z ^ 2)) μc, integral_gaussian a]
  rw [gaussianPDFReal_def]
  have hsqrt :
      (√(2 * π * v₁))⁻¹ * (√(2 * π * v₂))⁻¹ * √(π / a) =
        (√(2 * π * (v₁ + v₂ : ℝ≥0)))⁻¹ := by
    have hπ : (0 : ℝ) < π := Real.pi_pos
    have h1 : π / a = 2 * π * (v₁ : ℝ) * v₂ / ((v₁ : ℝ) + v₂) := by
      simp only [a]
      field_simp [hπ.ne', hv₁r.ne', hv₂r.ne', hsum.ne']
    rw [h1, ← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
    congr 1
    push_cast
    field_simp [hπ.ne', hv₁r.ne', hv₂r.ne', hsum.ne']
  have h_exp :
      exp (-(m₁ - m₂) ^ 2 / (2 * ((v₁ : ℝ) + v₂))) =
        exp (-(m₂ - m₁) ^ 2 / (2 * ((v₁ + v₂ : ℝ≥0) : ℝ))) := by
    congr 2
    ring
  rw [h_exp]
  calc
    (√(2 * π * v₁))⁻¹ * (√(2 * π * v₂))⁻¹ *
        exp (-(m₂ - m₁) ^ 2 / (2 * ((v₁ + v₂ : ℝ≥0) : ℝ))) * √(π / a)
      = ((√(2 * π * v₁))⁻¹ * (√(2 * π * v₂))⁻¹ * √(π / a)) *
          exp (-(m₂ - m₁) ^ 2 / (2 * ((v₁ + v₂ : ℝ≥0) : ℝ))) := by ring
    _ = (√(2 * π * ↑(v₁ + v₂)))⁻¹ * exp (-(m₂ - m₁) ^ 2 / (2 * ↑(v₁ + v₂))) := by
        rw [hsqrt]

/-- Canonical 1D linear-Gaussian prior density `b₀(θ) = N(0, 1)(θ)`. -/
noncomputable def lgPrior (θ : ℝ) : ℝ :=
  gaussianPDFReal 0 1 θ

/-- Canonical 1D linear-Gaussian state transition density
`f(x' | x, u, θ) = N(x + u + θ, 1)(x')`. -/
noncomputable def lgTransition (x u θ x' : ℝ) : ℝ :=
  gaussianPDFReal (x + u + θ) 1 x'

/-- Canonical 1D bilinear-Gaussian state transition density
`f_ctrl(x' | x, u, θ) = N(x + u * θ, 1)(x')` (coupling control `u` and parameter `θ`). -/
noncomputable def lgCtrlTransition (x u θ x' : ℝ) : ℝ :=
  gaussianPDFReal (x + u * θ) 1 x'

private lemma integral_pos_of_pos {g : ℝ → ℝ} (hg : ∀ θ, 0 < g θ) (hint : Integrable g) :
    0 < ∫ θ, g θ := by
  rw [integral_pos_iff_support_of_nonneg (fun θ => (hg θ).le) hint]
  have hsupp : Function.support g = Set.univ := Set.eq_univ_iff_forall.mpr fun θ => (hg θ).ne'
  rw [hsupp]
  simp

private lemma lgTransition_le_const (x u θ x' : ℝ) :
    lgTransition x u θ x' ≤ (√(2 * π * (1 : ℝ≥0)))⁻¹ := by
  simp only [lgTransition, gaussianPDFReal_def]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
    rw [neg_div]
    exact neg_nonpos.mpr (by positivity)))

private lemma measurable_pathDensity_lgParam (x_init : ℝ) (u : ℕ → ℝ) (t n : ℕ)
    (y : Fin (n + 1) → ℝ) :
    Measurable fun ϑ : ℝ => pathDensity lgTransition x_init u t n ϑ y := by
  induction n with
  | zero =>
    simp_rw [pathDensity_zero]
    unfold lgTransition
    simp only [gaussianPDFReal_def]
    fun_prop
  | succ n ih =>
    simp_rw [pathDensity_succ]
    have hstep : Measurable fun ϑ : ℝ =>
        gaussianPDFReal (y (Fin.last n).castSucc + u (t + n + 1) + ϑ) 1 (y (Fin.last (n + 1))) := by
      simp only [gaussianPDFReal_def]
      fun_prop
    exact (ih fun j => y j.castSucc).mul hstep

private lemma pathDensity_lgTransition_le (x_init : ℝ) (u : ℕ → ℝ) (t n : ℕ) (ϑ : ℝ)
    (y : Fin (n + 1) → ℝ) :
    pathDensity lgTransition x_init u t n ϑ y ≤ (√(2 * π * (1 : ℝ≥0)))⁻¹ ^ (n + 1) := by
  induction n with
  | zero =>
    rw [pathDensity_zero, pow_one]
    exact lgTransition_le_const x_init (u t) ϑ (y 0)
  | succ n ih =>
    rw [pathDensity_succ, pow_succ]
    exact mul_le_mul (ih _) (lgTransition_le_const _ _ _ _)
      (gaussianPDFReal_nonneg _ 1 _) (by positivity)

/-- Non-vacuity witness: all standing hypotheses of Sections II and III hold simultaneously on
the canonical 1D linear-Gaussian stochastic control model (`lgPrior`, `lgTransition`), with
strictly positive densities everywhere, normalized transition kernels, nonvanishing marginal
predictive evidence, and exact satisfaction of `lem:recursive_bayesian` and
`eq:expected_belief`. -/
theorem nonvacuity_linearGaussianModel :
    InformationTheory.IsProbDensity volume lgPrior ∧
      IsControlledMarkovDensity volume lgTransition ∧
      (∀ θ, 0 < lgPrior θ) ∧
      (∀ x u θ x', 0 < lgTransition x u θ x') ∧
      (∀ t x u, 0 < ∫ ϑ, batchUnnormPosterior lgPrior lgTransition t x u ϑ) ∧
      (∀ x_init u t n (y : Fin (n + 1) → ℝ),
        0 < predictiveMarginal volume lgPrior lgTransition x_init u t n y) ∧
      (∀ x_init u t n θ,
        expectedFuturePosterior volume volume lgPrior lgTransition x_init u t n θ = lgPrior θ) := by
  have hb₀_int : Integrable lgPrior := integrable_gaussianPDFReal 0 1
  have hb₀ : InformationTheory.IsProbDensity volume lgPrior :=
    (InformationTheory.isProbDensity_iff).mpr
      ⟨(measurable_gaussianPDFReal 0 1).aemeasurable, ae_of_all _ (gaussianPDFReal_nonneg 0 1),
        hb₀_int, integral_gaussianPDFReal_eq_one 0 one_ne_zero⟩
  have hf : IsControlledMarkovDensity volume lgTransition :=
    (isControlledMarkovDensity_iff volume lgTransition).mpr
      ⟨fun x u θ =>
        (InformationTheory.isProbDensity_iff).mpr
          ⟨(measurable_gaussianPDFReal _ 1).aemeasurable, ae_of_all _ (gaussianPDFReal_nonneg _ 1),
            integrable_gaussianPDFReal _ 1, integral_gaussianPDFReal_eq_one _ one_ne_zero⟩,
        fun x u θ x' => gaussianPDFReal_nonneg _ 1 x'⟩
  have hb₀_pos : ∀ θ, 0 < lgPrior θ := fun θ => gaussianPDFReal_pos 0 1 θ one_ne_zero
  have hf_pos : ∀ x u θ x', 0 < lgTransition x u θ x' := fun x u θ x' =>
    gaussianPDFReal_pos _ 1 x' one_ne_zero
  have hmeas_unnorm : ∀ t x u, Measurable (batchUnnormPosterior lgPrior lgTransition t x u) := by
    intro t x u
    cases t with
    | zero =>
      have hfn : batchUnnormPosterior lgPrior lgTransition 0 x u = lgPrior :=
        funext fun θ => batchUnnormPosterior_zero lgPrior lgTransition x u θ
      rw [hfn]
      exact measurable_gaussianPDFReal 0 1
    | succ t =>
      have hfn :
          batchUnnormPosterior lgPrior lgTransition (t + 1) x u =
            fun θ => lgPrior θ *
              ∏ s ∈ Finset.range (t + 1), lgTransition (x s) (u s) θ (x (s + 1)) := by
        ext θ
        rw [batchUnnormPosterior_add_one, historyLikelihood_def]
      rw [hfn]
      refine (measurable_gaussianPDFReal 0 1).mul ?_
      refine Finset.measurable_prod _ fun s _ => ?_
      have heq : (fun θ => lgTransition (x s) (u s) θ (x (s + 1))) =
          fun θ => gaussianPDFReal (x (s + 1) - x s - u s) 1 θ := by
        ext θ
        simp only [lgTransition, gaussianPDFReal_def]
        congr 2
        ring
      rw [heq]
      exact measurable_gaussianPDFReal _ 1
  have hz_pos : ∀ t x u, 0 < ∫ ϑ, batchUnnormPosterior lgPrior lgTransition t x u ϑ := by
    intro t x u
    have hnn : ∀ ϑ, 0 < batchUnnormPosterior lgPrior lgTransition t x u ϑ := by
      intro ϑ
      cases t with
      | zero =>
        rw [batchUnnormPosterior_zero]
        exact hb₀_pos ϑ
      | succ t =>
        rw [batchUnnormPosterior_add_one, historyLikelihood_def]
        exact mul_pos (hb₀_pos ϑ) (Finset.prod_pos fun s _ => hf_pos _ _ _ _)
    have hint : Integrable (batchUnnormPosterior lgPrior lgTransition t x u) := by
      cases t with
      | zero =>
        have hfn : batchUnnormPosterior lgPrior lgTransition 0 x u = lgPrior := by
          ext ϑ; exact batchUnnormPosterior_zero lgPrior lgTransition x u ϑ
        rw [hfn]
        exact hb₀_int
      | succ t =>
        let C : ℝ := ∏ _s ∈ Finset.range (t + 1), (√(2 * π * (1 : ℝ≥0)))⁻¹
        refine (hb₀_int.const_mul C).mono' (hmeas_unnorm (t + 1) x u).aestronglyMeasurable
          (ae_of_all _ fun ϑ => ?_)
        rw [Real.norm_eq_abs, abs_of_pos (hnn ϑ), batchUnnormPosterior_add_one,
          historyLikelihood_def, mul_comm C]
        exact mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun s _ => (hf_pos _ _ _ _).le) fun s _ =>
            lgTransition_le_const (x s) (u s) ϑ (x (s + 1)))
          (hb₀_pos ϑ).le
    exact integral_pos_of_pos hnn hint
  have hmeas_path : ∀ u θ, Measurable (fun p : ℝ × ℝ => lgTransition p.1 u θ p.2) := by
    intro u θ
    change Measurable fun p : ℝ × ℝ => gaussianPDFReal (p.1 + u + θ) 1 p.2
    unfold gaussianPDFReal
    fun_prop
  have hmarg_pos :
      ∀ x_init u t n (y : Fin (n + 1) → ℝ),
        0 < predictiveMarginal volume lgPrior lgTransition x_init u t n y := by
    intro x_init u t n y
    rw [predictiveMarginal_def]
    have hnn : ∀ ϑ, 0 < lgPrior ϑ * pathDensity lgTransition x_init u t n ϑ y := by
      intro ϑ
      refine mul_pos (hb₀_pos ϑ) ?_
      induction n with
      | zero =>
        rw [pathDensity_zero]
        exact hf_pos _ _ _ _
      | succ n ih =>
        rw [pathDensity_succ]
        exact mul_pos (ih _) (hf_pos _ _ _ _)
    have hint : Integrable (fun ϑ => lgPrior ϑ * pathDensity lgTransition x_init u t n ϑ y) := by
      let C : ℝ := (√(2 * π * (1 : ℝ≥0)))⁻¹ ^ (n + 1)
      have hmeas_ϑ : Measurable fun ϑ => lgPrior ϑ * pathDensity lgTransition x_init u t n ϑ y :=
        (measurable_gaussianPDFReal 0 1).mul (measurable_pathDensity_lgParam x_init u t n y)
      refine (hb₀_int.const_mul C).mono' hmeas_ϑ.aestronglyMeasurable (ae_of_all _ fun ϑ => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (hnn ϑ), mul_comm C]
      exact mul_le_mul_of_nonneg_left (pathDensity_lgTransition_le x_init u t n ϑ y)
        (hb₀_pos ϑ).le
    exact integral_pos_of_pos hnn hint
  refine ⟨hb₀, hf, hb₀_pos, hf_pos, hz_pos, hmarg_pos, ?_⟩
  intro x_init u t n θ
  exact expectedFuturePosterior_eq_prior volume volume hf hmeas_path x_init u t n θ
    fun y => Or.inl (hmarg_pos x_init u t n y).ne'

/-- Exact computation of `predictiveFactor` on the canonical 1D linear-Gaussian model:
`predictiveFactor volume volume lgPrior (fun x θ => lgTransition 0 0 θ x) θ =`
`gaussianPDFReal 0 3 θ`. -/
theorem predictiveFactor_linearGaussian (θ : ℝ) :
    predictiveFactor volume volume lgPrior (fun x θ' => lgTransition 0 0 θ' x) θ =
      gaussianPDFReal 0 3 θ := by
  rw [predictiveFactor_def]
  have hinner :
      ∀ θbar : ℝ,
        (∫ x : ℝ, lgTransition 0 0 θ x * lgTransition 0 0 θbar x) =
          gaussianPDFReal θ 2 θbar := by
    intro θbar
    simp only [lgTransition, zero_add]
    convert integral_gaussianPDFReal_mul θ θbar one_pos one_pos using 2
    norm_num
  simp_rw [hinner]
  have hsymm :
      (fun θbar : ℝ => lgPrior θbar * gaussianPDFReal θ 2 θbar) =
        fun θbar => gaussianPDFReal 0 1 θbar * gaussianPDFReal θ 2 θbar := by
    ext θbar
    rfl
  rw [hsymm]
  have hmul := integral_gaussianPDFReal_mul 0 θ (v₁ := 1) (v₂ := 2) one_pos (by norm_num)
  have h12 : ((1 : ℝ≥0) + (2 : ℝ≥0)) = (3 : ℝ≥0) := by norm_num
  rw [h12] at hmul
  exact hmul

/-- Formal disproof of the predictive belief recursion (`thm:predictive_belief`,
`main.tex:351-384`, `eq:bayesian_predictive`): on the canonical 1D linear-Gaussian model
(`lgPrior`, `lgTransition`) at `t = k = 0, x₀ = 0, u₀ = 0`, where the true predicted belief
`b̂_{1|0}(θ) = b(θ | ξ_{0:0}) = b₀(θ)`, there is NO proportionality constant `c` making
`b̂_{1|0}(θ) = c * b₀(θ) * predictiveFactor(θ)` hold. -/
theorem thm_predictive_belief_refuted :
    ¬ ∃ c : ℝ, ∀ θ : ℝ,
      lgPrior θ =
        c * (lgPrior θ *
          predictiveFactor volume volume lgPrior (fun x θ' => lgTransition 0 0 θ' x) θ) := by
  rintro ⟨c, hc⟩
  have h0 := hc 0
  have h1 := hc 1
  rw [predictiveFactor_linearGaussian 0] at h0
  rw [predictiveFactor_linearGaussian 1] at h1
  have hb0 : lgPrior 0 ≠ 0 := (gaussianPDFReal_pos 0 1 0 one_ne_zero).ne'
  have hb1 : lgPrior 1 ≠ 0 := (gaussianPDFReal_pos 0 1 1 one_ne_zero).ne'
  have hc0 : 1 = c * gaussianPDFReal 0 3 0 := by
    have := congrArg (· / lgPrior 0) h0
    field_simp [hb0] at this
    exact this
  have hc1 : 1 = c * gaussianPDFReal 0 3 1 := by
    have := congrArg (· / lgPrior 1) h1
    field_simp [hb1] at this
    exact this
  have heq : c * gaussianPDFReal 0 3 0 = c * gaussianPDFReal 0 3 1 := hc0.symm.trans hc1
  have hcne : c ≠ 0 := by
    intro hcz
    rw [hcz, zero_mul] at hc0
    exact one_ne_zero hc0
  have hpdf : gaussianPDFReal 0 3 0 = gaussianPDFReal 0 3 1 := mul_left_cancel₀ hcne heq
  simp only [gaussianPDFReal_def, sub_zero, zero_pow (by norm_num : 2 ≠ 0), one_pow] at hpdf
  have hsqrt_ne : (√(2 * π * ((3 : ℝ≥0) : ℝ)))⁻¹ ≠ 0 := by positivity
  have hexp_eq : (1 : ℝ) = exp (-(1 : ℝ) / (2 * ((3 : ℝ≥0) : ℝ))) := by
    have hmul := mul_left_cancel₀ hsqrt_ne hpdf
    simpa [Real.exp_zero] using hmul
  have hlt : exp (-(1 : ℝ) / (2 * ((3 : ℝ≥0) : ℝ))) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  linarith

/-- Disproof of spurious control-dependence in `thm:predictive_belief` (`eq:bayesian_predictive`):
under `lgCtrlTransition x u θ x' = N(x + u * θ, 1)(x')`, `predictiveFactor` at `u = 0` is constant
in `θ` (`gaussianPDFReal 0 2 0`), whereas at `u = 1` it equals `gaussianPDFReal 0 3 θ`,
contradicting the invariance of both true `b(θ | ξ_{0:t}, u_{t+1:k}) = b_t(θ)` and true
`E[b_{k+1}(θ) | ξ_{0:t}, u_{t+1:k}] = b_t(θ)`. -/
theorem thm_predictive_belief_control_refuted :
    (∀ θ : ℝ,
      predictiveFactor volume volume lgPrior (fun x θ' => lgCtrlTransition 0 0 θ' x) θ =
        gaussianPDFReal 0 2 0) ∧
    (∀ θ : ℝ,
      predictiveFactor volume volume lgPrior (fun x θ' => lgCtrlTransition 0 1 θ' x) θ =
        gaussianPDFReal 0 3 θ) ∧
    (¬ ∃ c : ℝ, ∀ θ : ℝ,
      lgPrior θ =
        c * (lgPrior θ *
          predictiveFactor volume volume lgPrior (fun x θ' => lgCtrlTransition 0 1 θ' x) θ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro θ
    rw [predictiveFactor_def]
    have hinner :
        ∀ θbar : ℝ,
          (∫ x : ℝ, lgCtrlTransition 0 0 θ x * lgCtrlTransition 0 0 θbar x) =
            gaussianPDFReal 0 2 0 := by
      intro θbar
      simp only [lgCtrlTransition, zero_mul, zero_add]
      convert integral_gaussianPDFReal_mul 0 0 one_pos one_pos using 2
      norm_num
    simp_rw [hinner, integral_mul_const]
    have hb1 : ∫ θbar : ℝ, lgPrior θbar = 1 := by
      unfold lgPrior
      exact integral_gaussianPDFReal_eq_one 0 one_ne_zero
    rw [hb1, one_mul]
  · intro θ
    have hfun : (fun x θ' => lgCtrlTransition 0 1 θ' x) = fun x θ' => lgTransition 0 0 θ' x := by
      ext x θ'
      simp [lgCtrlTransition, lgTransition]
    rw [hfun]
    exact predictiveFactor_linearGaussian θ
  · have hfun : (fun x θ' => lgCtrlTransition 0 1 θ' x) = fun x θ' => lgTransition 0 0 θ' x := by
      ext x θ'
      simp [lgCtrlTransition, lgTransition]
    rw [hfun]
    exact thm_predictive_belief_refuted

/-- Formal disproof of the expected-belief equivalence (`cor:expected_belief`, `main.tex:386-413`):
while `expectedFuturePosterior` literally equals `lgPrior` (`eq:expected_belief`), the corollary's
claim that `eq:expected_belief` derives or equals `thm:predictive_belief`'s `eq:bayesian_predictive`
update is false on the canonical 1D linear-Gaussian system. -/
theorem cor_expected_belief_refuted :
    (∀ θ : ℝ,
      expectedFuturePosterior volume volume lgPrior lgTransition 0 (fun _ => 0) 0 0 θ =
        lgPrior θ) ∧
    (¬ ∃ c : ℝ, ∀ θ : ℝ,
      expectedFuturePosterior volume volume lgPrior lgTransition 0 (fun _ => 0) 0 0 θ =
        c * (lgPrior θ *
          predictiveFactor volume volume lgPrior (fun x θ' => lgTransition 0 0 θ' x) θ)) := by
  have heq : ∀ θ : ℝ,
      expectedFuturePosterior volume volume lgPrior lgTransition 0 (fun _ => 0) 0 0 θ =
        lgPrior θ :=
    nonvacuity_linearGaussianModel.2.2.2.2.2.2 0 (fun _ => 0) 0 0
  refine ⟨heq, ?_⟩
  rintro ⟨c, hc⟩
  refine thm_predictive_belief_refuted ⟨c, fun θ => ?_⟩
  calc lgPrior θ
      = expectedFuturePosterior volume volume lgPrior lgTransition 0 (fun _ => 0) 0 0 θ :=
        (heq θ).symm
    _ = c * (lgPrior θ *
          predictiveFactor volume volume lgPrior (fun x θ' => lgTransition 0 0 θ' x) θ) :=
        hc θ

/-- Explicit disproof of the proof step in `cor:expected_belief` (`main.tex:404`) of dropping
the observation-dependent Bayes normalizing denominator `Z(x₁)` inside the predictive expectation:
`E_{x₁}[b₁(θ)] ≠ c · E_{x₁}[b₀(θ) f(x₁ | x₀, u₀, θ)]` for every constant `c`. -/
theorem dropping_bayes_denominator_refuted :
    ¬ ∃ c : ℝ, ∀ θ : ℝ,
      (∫ x₁ : ℝ,
        (∫ ϑ, lgPrior ϑ * lgTransition 0 0 ϑ x₁) *
          ((lgPrior θ * lgTransition 0 0 θ x₁) / ∫ ϑ, lgPrior ϑ * lgTransition 0 0 ϑ x₁)) =
      c * ∫ x₁ : ℝ,
        (∫ ϑ, lgPrior ϑ * lgTransition 0 0 ϑ x₁) * (lgPrior θ * lgTransition 0 0 θ x₁) := by
  have hZ : ∀ x₁ : ℝ, (∫ ϑ, lgPrior ϑ * lgTransition 0 0 ϑ x₁) = gaussianPDFReal 0 2 x₁ := by
    intro x₁
    have hfun :
        (fun ϑ => lgPrior ϑ * lgTransition 0 0 ϑ x₁) =
          fun ϑ => gaussianPDFReal 0 1 ϑ * gaussianPDFReal x₁ 1 ϑ := by
      ext ϑ
      simp only [lgPrior, lgTransition, zero_add, gaussianPDFReal_def]
      ring_nf
    rw [hfun]
    convert integral_gaussianPDFReal_mul 0 x₁ (v₁ := 1) (v₂ := 1) one_pos one_pos using 2
    norm_num
  have h_lhs :
      ∀ θ : ℝ,
        (∫ x₁ : ℝ,
          (∫ ϑ, lgPrior ϑ * lgTransition 0 0 ϑ x₁) *
            ((lgPrior θ * lgTransition 0 0 θ x₁) / ∫ ϑ, lgPrior ϑ * lgTransition 0 0 ϑ x₁)) =
          lgPrior θ := by
    intro θ
    have hcongr :
        (fun x₁ : ℝ =>
          (∫ ϑ, lgPrior ϑ * lgTransition 0 0 ϑ x₁) *
            ((lgPrior θ * lgTransition 0 0 θ x₁) / ∫ ϑ, lgPrior ϑ * lgTransition 0 0 ϑ x₁)) =
          fun x₁ => lgPrior θ * lgTransition 0 0 θ x₁ := by
      ext x₁
      rw [hZ x₁]
      exact mul_div_cancel₀ _ (gaussianPDFReal_pos 0 2 x₁ (by norm_num)).ne'
    rw [hcongr, integral_const_mul]
    have hnorm := integral_gaussianPDFReal_eq_one θ (v := 1) one_ne_zero
    simp only [lgTransition, zero_add]
    rw [hnorm, mul_one]
  have h_rhs :
      ∀ θ : ℝ,
        (∫ x₁ : ℝ,
          (∫ ϑ, lgPrior ϑ * lgTransition 0 0 ϑ x₁) * (lgPrior θ * lgTransition 0 0 θ x₁)) =
          lgPrior θ *
            predictiveFactor volume volume lgPrior (fun x θ' => lgTransition 0 0 θ' x) θ := by
    intro θ
    simp_rw [hZ]
    have hswap :
        (fun x₁ : ℝ => gaussianPDFReal 0 2 x₁ * (lgPrior θ * lgTransition 0 0 θ x₁)) =
          fun x₁ => lgPrior θ * (gaussianPDFReal 0 2 x₁ * gaussianPDFReal θ 1 x₁) := by
      ext x₁
      simp [lgTransition]
      ring
    rw [hswap, integral_const_mul, predictiveFactor_linearGaussian θ]
    have hmul := integral_gaussianPDFReal_mul 0 θ (v₁ := 2) (v₂ := 1) (by norm_num) one_pos
    have h21 : ((2 : ℝ≥0) + (1 : ℝ≥0)) = (3 : ℝ≥0) := by norm_num
    rw [h21] at hmul
    rw [hmul]
  simp_rw [h_lhs, h_rhs]
  exact thm_predictive_belief_refuted

end GaussianCounterexample

end Papers.arxiv_2502_09918
