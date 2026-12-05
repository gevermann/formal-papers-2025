module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Chandak, "Nonexpansive Mappings
   in Two-Time-Scale Stochastic Approximation: Finite-Time Analysis", arXiv:2501.10806,
   https://arxiv.org/abs/2501.10806, DOI: https://doi.org/10.1137/25m1725000. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10806.GradientBounds
public import Papers.arxiv_2501_10806.Recurrences

/-!
# Two-Time-Scale Stochastic Approximation with Smooth Gradient Descent

This module completes the formalization of Section 4 and Appendix C of Chandak, building on
`GradientBounds` to prove the expected objective descent step, the combined Lyapunov telescoping
inequality, the main finite-time gradient convergence rate for smooth (possibly non-convex)
objectives `J : E₂ → ℝ`, and a concrete fair-coin witness:

1. **One-step objective descent and Lyapunov bounds**
   (`grad_objective_one_step_le`, `grad_lyapunov_one_step_le`): smoothness descent for
   `𝔼[J(y_k)]` and the combined telescoping Lyapunov inequality.
2. **Main finite-time gradient convergence rate**
   (`theorem_gradient_threshold`, `theorem_gradient`, `theorem_gradient_exists_index`):
   under `IsGradStepSize α β a b K₁` (without square-summability of `α_k`) and
   `α ≤ gradStepSizeThreshold μ L`, there exists `C₃ > 0` such that for all `k : ℕ`,
   `min_{0 ≤ i ≤ k} 𝔼[‖∇J(y_i)‖^2] ≤ C₃ * (1 + Real.log (k + 1)) / (k + 1) ^ (1 - b)`.
3. **Nontrivial witness** (`exists_nontrivial_gradientDescent_convergent`):
   concrete verification on `E₁ = E₂ = ℝ` and the nontrivial fair-coin probability space over `Bool`
   with Rademacher noise and optimal exponents `a = 2 / 5`, `b = 3 / 5`, achieving the
   `O(log(k + 1) / (k + 1) ^ (2 / 5))` rate.

## Main declarations

* `Papers.arxiv_2501_10806.grad_objective_one_step_le`,
  `Papers.arxiv_2501_10806.grad_lyapunov_one_step_le`
* `Papers.arxiv_2501_10806.theorem_gradient_threshold`,
  `Papers.arxiv_2501_10806.theorem_gradient`,
  `Papers.arxiv_2501_10806.theorem_gradient_exists_index`
* `Papers.arxiv_2501_10806.exists_nontrivial_gradientDescent_convergent`

## Source correspondence

All references are to `article_arXiv.tex`:

* `\label{thm:gradient}` and `\label{app:gradient-proof}` (lines 1044–1113):
  `grad_objective_one_step_le`, `grad_lyapunov_one_step_le`, `theorem_gradient_threshold`,
  `theorem_gradient`, `theorem_gradient_exists_index`.

## Formalization Notes

* **Erratum 2a (`\label{assu:grad-all}` part d, line 317)**: the source omits `0 < α`, `0 < β`,
  `0 < a`, and `1 ≤ K₁`; we use the repaired predicate `IsGradStepSize` from `StepSizes.lean`
  (see `erratum_gradient_zero_beta_fails` in `Errata.lean`).
* **Erratum 2b (`\label{app:gradient-proof}`, lines 1045 and 1112)**: the source writes
  `L_J = L * (L₀ + 1)`, dropping the `+ 1` from `∇J(y) = y - g(x*(y), y)`, which vanishes at
  `L = 0` and causes division by zero in the source's `C₄` formula; we use
  `gradSmoothnessConst μ L = L * (L / (1 - μ) + 1) + 1 ≥ 1` and
  `gradStepSizeThreshold μ L > 0` from `GradientBounds.lean` (see
  `erratum_gradient_LJ_formula_fails` in `Errata.lean`).
* **Erratum 2c (`\label{app:gradient-proof}`, line 1109)**: the source lower-bounds
  `∑_{i=0}^k β_i` by `k * β_k`, which vanishes at `k = 0`; we use the tight bound
  `(k + 1) * β_k ≤ ∑_{i=0}^k β_i` from antitonicity, yielding the claimed bound for all `k ≥ 0`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2501_10806

/-! ### 3. Objective Descent and Combined Lyapunov Bounds -/

section OneStepBounds

private lemma hg_lip_x_of_joint
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {L : ℝ}
    (hfg_lip : ∀ x₁ x₂ y₁ y₂,
      ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) :
    ∀ x₁ x₂ y, ‖g x₁ y - g x₂ y‖ ≤ L * ‖x₁ - x₂‖ := fun x₁ x₂ y ↦ by
  have h := hfg_lip x₁ x₂ y y
  simp only [sub_self, norm_zero, add_zero] at h
  linarith [norm_nonneg (f x₁ y - f x₂ y)]

private lemma objective_pointwise_le
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {J : E₂ → ℝ} {gradJ : E₂ → E₂} {μ L : ℝ}
    (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    (hf_contr : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖)
    (hL₀ : 0 ≤ L)
    (hfg_lip : ∀ x₁ x₂ y₁ y₂,
      ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hJ_fderiv : ∀ y, HasFDerivAt J (innerSL ℝ (gradJ y)) y)
    (hg_grad : ∀ y, g (fixedPointMap f hμ₀ hμ₁ hf_contr y) y - y = -gradJ y)
    {βk : ℝ} (hβk_nn : 0 ≤ βk) (hβk_le1 : βk ≤ 1)
    {x₀ : E₁} {y₀ y₁ m₁ : E₂}
    (hy₁ : y₁ = y₀ + βk • (g x₀ y₀ - y₀ + m₁)) :
    let xStar := fixedPointMap f hμ₀ hμ₁ hf_contr
    let LJ : ℝ := gradSmoothnessConst μ L
    J y₁ - βk * ⟪gradJ y₀, m₁⟫_ℝ ≤
      J y₀ + βk * (L ^ 2 + (3 / 2) * LJ * L ^ 2) * ‖x₀ - xStar y₀‖ ^ 2 +
        (-(3 / 4) * βk + (3 / 2) * LJ * βk ^ 2) * ‖gradJ y₀‖ ^ 2 +
        (3 / 2) * LJ * βk ^ 2 * ‖m₁‖ ^ 2 := by
  intro xStar LJ
  have hLJ_smooth :=
    hasLipschitzGrad_of_fixedPointMap hμ₀ hμ₁ hf_contr hL₀ hfg_lip hJ_fderiv hg_grad
  have hdesc := hLJ_smooth.apply_le_add_inner_add_div_norm_sq y₀ y₁
  have hg_lip_x := hg_lip_x_of_joint hfg_lip
  have hy_diff : y₁ - y₀ = βk • ((g x₀ y₀ - g (xStar y₀) y₀) + (-gradJ y₀) + m₁) := by
    rw [hy₁, ← hg_grad y₀]
    simp only [add_sub_cancel_left]
    congr 1
    abel
  have hinner_split : ⟪gradJ y₀, y₁ - y₀⟫_ℝ - βk * ⟪gradJ y₀, m₁⟫_ℝ =
      βk * ⟪gradJ y₀, g x₀ y₀ - g (xStar y₀) y₀⟫_ℝ - βk * ‖gradJ y₀‖ ^ 2 := by
    rw [hy_diff, real_inner_smul_right, inner_add_right, inner_add_right, inner_neg_right,
      real_inner_self_eq_norm_sq]
    ring
  have hcs_young : ⟪gradJ y₀, g x₀ y₀ - g (xStar y₀) y₀⟫_ℝ ≤
      (1 / 4) * ‖gradJ y₀‖ ^ 2 + L ^ 2 * ‖x₀ - xStar y₀‖ ^ 2 := by
    have hcs := (real_inner_le_norm (gradJ y₀) (g x₀ y₀ - g (xStar y₀) y₀)).trans
      (mul_le_mul_of_nonneg_left (hg_lip_x x₀ (xStar y₀) y₀) (norm_nonneg _))
    nlinarith [sq_nonneg ((1 / 2) * ‖gradJ y₀‖ - L * ‖x₀ - xStar y₀‖)]
  have hy_diff_sq := y_diff_sq_le hg_lip_x hg_grad hy₁
  have hLJ_nn : 0 ≤ LJ / 2 := div_nonneg (gradSmoothnessConst_pos hμ₁ hL₀).le zero_le_two
  have hβ_sq_le : βk ^ 2 ≤ βk := by rw [sq]; exact mul_le_of_le_one_right hβk_nn hβk_le1
  have h1 := mul_le_mul_of_nonneg_left hcs_young hβk_nn
  have h2 := mul_le_mul_of_nonneg_left hy_diff_sq hLJ_nn
  have h3 : (3 / 2) * LJ * L ^ 2 * βk ^ 2 * ‖x₀ - xStar y₀‖ ^ 2 ≤
      (3 / 2) * LJ * L ^ 2 * βk * ‖x₀ - xStar y₀‖ ^ 2 := by
    have hcoef : 0 ≤ (3 / 2) * LJ * L ^ 2 * ‖x₀ - xStar y₀‖ ^ 2 := by
      have : 0 ≤ LJ := (gradSmoothnessConst_pos hμ₁ hL₀).le
      positivity
    have hm := mul_le_mul_of_nonneg_left hβ_sq_le hcoef
    linarith only [hm, show (3 / 2) * LJ * L ^ 2 * βk ^ 2 * ‖x₀ - xStar y₀‖ ^ 2 =
      ((3 / 2) * LJ * L ^ 2 * ‖x₀ - xStar y₀‖ ^ 2) * βk ^ 2 by ring,
      show (3 / 2) * LJ * L ^ 2 * βk * ‖x₀ - xStar y₀‖ ^ 2 =
      ((3 / 2) * LJ * L ^ 2 * ‖x₀ - xStar y₀‖ ^ 2) * βk by ring]
  linarith only [hdesc, hinner_split, h1, h2, h3]

section LyapunovStep

variable {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- One-step expected objective descent bound for `J(y_k)` under smoothness and `α ≤ 1`. -/
theorem grad_objective_one_step_le
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {J : E₂ → ℝ} {gradJ : E₂ → E₂}
    {μ L c₂ α β a b K₁ : ℝ}
    (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    (hf_contr : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖)
    (hL₀ : 0 ≤ L)
    (hfg_lip : ∀ x₁ x₂ y₁ y₂,
      ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hJ_fderiv : ∀ y, HasFDerivAt J (innerSL ℝ (gradJ y)) y)
    (hg_grad : ∀ y, g (fixedPointMap f hμ₀ hμ₁ hf_contr y) y - y = -gradJ y)
    {M : ℕ → Ω → E₁} {M' : ℕ → Ω → E₂}
    (hM_md : IsMartingaleDifference M ℱ P) (hM'_md : IsMartingaleDifference M' ℱ P)
    (hM_L2 : ∀ k, MemLp (M k) 2 P) (hM'_L2 : ∀ k, MemLp (M' k) 2 P)
    (hM_var : ∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ c₂)
    (hstep : IsGradStepSize α β a b K₁) (hα₁ : α ≤ 1)
    {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂}
    (hx₀_meas : StronglyMeasurable[ℱ 0] (x 0)) (hy₀_meas : StronglyMeasurable[ℱ 0] (y 0))
    (hx₀_L2 : MemLp (x 0) 2 P) (hy₀_L2 : MemLp (y 0) 2 P)
    (hx_rec : ∀ k ω,
      x (k + 1) ω = x k ω + polyStepSize α K₁ a k • (f (x k ω) (y k ω) - x k ω + M k ω))
    (hy_rec : ∀ k ω,
      y (k + 1) ω = y k ω + polyStepSize β K₁ b k • (g (x k ω) (y k ω) - y k ω + M' k ω))
    (k : ℕ) :
    let xStar := fixedPointMap f hμ₀ hμ₁ hf_contr
    let LJ : ℝ := gradSmoothnessConst μ L
    let βk : ℝ := polyStepSize β K₁ b k
    ∫ ω, J (y (k + 1) ω) ∂P ≤
      ∫ ω, J (y k ω) ∂P + βk * (L ^ 2 + (3 / 2) * LJ * L ^ 2) *
          ∫ ω, ‖x k ω - xStar (y k ω)‖ ^ 2 ∂P +
        (-(3 / 4) * βk + (3 / 2) * LJ * βk ^ 2) * ∫ ω, ‖gradJ (y k ω)‖ ^ 2 ∂P +
        (3 / 2) * LJ * c₂ * βk ^ 2 := by
  intro xStar LJ βk
  have hβk_pos := hstep.beta_seq_pos k
  have hβk_le1 : βk ≤ 1 :=
    (hstep.beta_seq_le_alpha_seq hα₁ k).trans ((hstep.alpha_seq_le_alpha k).trans hα₁)
  have hJ_smooth := hasLipschitzGrad_of_fixedPointMap hμ₀ hμ₁ hf_contr hL₀ hfg_lip hJ_fderiv hg_grad
  obtain ⟨_, hyk_meas, hxk_L2, hyk_L2⟩ := gradIter_stronglyAdapted_memLp_two hL₀ hfg_lip
    hM_md hM'_md hM_L2 hM'_L2 hx₀_meas hy₀_meas hx₀_L2 hy₀_L2 hx_rec hy_rec k
  obtain ⟨_, hyk1_meas, _, hyk1_L2⟩ := gradIter_stronglyAdapted_memLp_two hL₀ hfg_lip
    hM_md hM'_md hM_L2 hM'_L2 hx₀_meas hy₀_meas hx₀_L2 hy₀_L2 hx_rec hy_rec (k + 1)
  obtain ⟨hxStar_yk_L2, hgradJ_meas, hgradJ_L2⟩ :=
    memLp_two_xStar_and_gradJ hμ₀ hμ₁ hf_contr hL₀ hfg_lip hg_grad hyk_meas hyk_L2
  have hJk_int := integrable_of_hasLipschitzGrad_memLp_two hJ_smooth
    ((hyk_meas.mono (ℱ.le k)).aestronglyMeasurable) hyk_L2
  have hJk1_int := integrable_of_hasLipschitzGrad_memLp_two hJ_smooth
    ((hyk1_meas.mono (ℱ.le (k + 1))).aestronglyMeasurable) hyk1_L2
  have hek_sq_int : Integrable (fun ω ↦ ‖x k ω - xStar (y k ω)‖ ^ 2) P :=
    (hxk_L2.sub hxStar_yk_L2).integrable_norm_pow (by norm_num)
  have hgrad_sq_int : Integrable (fun ω ↦ ‖gradJ (y k ω)‖ ^ 2) P :=
    hgradJ_L2.integrable_norm_pow (by norm_num)
  have hM'k_sq_int : Integrable (fun ω ↦ ‖M' k ω‖ ^ 2) P :=
    (hM'_L2 k).integrable_norm_pow (by norm_num)
  have hcross_int : Integrable (fun ω ↦ βk * ⟪gradJ (y k ω), M' k ω⟫_ℝ) P :=
    (hM'_md.integrable_inner_left hgradJ_L2 (hM'_L2 k)).const_mul βk
  have hcross_zero := hM'_md.integral_inner_left_eq_zero hgradJ_meas hgradJ_L2 (hM'_L2 k)
  have hint_mono :
      ∫ ω, (J (y (k + 1) ω) - βk * ⟪gradJ (y k ω), M' k ω⟫_ℝ) ∂P ≤
        ∫ ω, ((J (y k ω) + βk * (L ^ 2 + (3 / 2) * LJ * L ^ 2) * ‖x k ω - xStar (y k ω)‖ ^ 2) +
          (-(3 / 4) * βk + (3 / 2) * LJ * βk ^ 2) * ‖gradJ (y k ω)‖ ^ 2) +
          (3 / 2) * LJ * βk ^ 2 * ‖M' k ω‖ ^ 2 ∂P :=
    integral_mono (hJk1_int.sub hcross_int)
      (((hJk_int.add (hek_sq_int.const_mul _)).add (hgrad_sq_int.const_mul _)).add
        (hM'k_sq_int.const_mul _))
      (fun ω ↦ objective_pointwise_le hμ₀ hμ₁ hf_contr hL₀ hfg_lip hJ_fderiv hg_grad
        hβk_pos.le hβk_le1 (hy_rec k ω))
  rw [integral_sub hJk1_int hcross_int, integral_const_mul, hcross_zero, mul_zero, sub_zero,
    integral_add (f := fun ω ↦ (J (y k ω) + βk * (L ^ 2 + (3 / 2) * LJ * L ^ 2) *
        ‖x k ω - xStar (y k ω)‖ ^ 2) +
      (-(3 / 4) * βk + (3 / 2) * LJ * βk ^ 2) * ‖gradJ (y k ω)‖ ^ 2)
      ((hJk_int.add (hek_sq_int.const_mul _)).add (hgrad_sq_int.const_mul _))
      (hM'k_sq_int.const_mul _),
    integral_add (f := fun ω ↦ J (y k ω) + βk * (L ^ 2 + (3 / 2) * LJ * L ^ 2) *
        ‖x k ω - xStar (y k ω)‖ ^ 2)
      (hJk_int.add (hek_sq_int.const_mul _)) (hgrad_sq_int.const_mul _),
    integral_add hJk_int (hek_sq_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at hint_mono
  obtain ⟨_, hM'_bd⟩ := integral_norm_sq_le_of_condExp_sum_le hM_L2 hM'_L2 hM_var k
  have hLJ_nn : 0 ≤ LJ := (gradSmoothnessConst_pos hμ₁ hL₀).le
  have hM'_mul := mul_le_mul_of_nonneg_left hM'_bd (show 0 ≤ (3 / 2) * LJ * βk ^ 2 by positivity)
  linarith

/-- Combined Lyapunov one-step inequality for `β_k 𝔼[‖∇J(y_k)‖^2]` under
`α ≤ gradStepSizeThreshold μ L`. -/
theorem grad_lyapunov_one_step_le
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {J : E₂ → ℝ} {gradJ : E₂ → E₂}
    {μ L c₂ α β a b K₁ : ℝ}
    (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    (hf_contr : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖)
    (hL₀ : 0 ≤ L)
    (hfg_lip : ∀ x₁ x₂ y₁ y₂,
      ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hJ_fderiv : ∀ y, HasFDerivAt J (innerSL ℝ (gradJ y)) y)
    (hg_grad : ∀ y, g (fixedPointMap f hμ₀ hμ₁ hf_contr y) y - y = -gradJ y)
    (hc₂ : 0 ≤ c₂)
    {M : ℕ → Ω → E₁} {M' : ℕ → Ω → E₂}
    (hM_md : IsMartingaleDifference M ℱ P) (hM'_md : IsMartingaleDifference M' ℱ P)
    (hM_L2 : ∀ k, MemLp (M k) 2 P) (hM'_L2 : ∀ k, MemLp (M' k) 2 P)
    (hM_var : ∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ c₂)
    (hstep : IsGradStepSize α β a b K₁) (hα_le : α ≤ gradStepSizeThreshold μ L)
    {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂}
    (hx₀_meas : StronglyMeasurable[ℱ 0] (x 0)) (hy₀_meas : StronglyMeasurable[ℱ 0] (y 0))
    (hx₀_L2 : MemLp (x 0) 2 P) (hy₀_L2 : MemLp (y 0) 2 P)
    (hx_rec : ∀ k ω,
      x (k + 1) ω = x k ω + polyStepSize α K₁ a k • (f (x k ω) (y k ω) - x k ω + M k ω))
    (hy_rec : ∀ k ω,
      y (k + 1) ω = y k ω + polyStepSize β K₁ b k • (g (x k ω) (y k ω) - y k ω + M' k ω))
    (k : ℕ) :
    let xStar := fixedPointMap f hμ₀ hμ₁ hf_contr
    let μ' : ℝ := 1 - μ
    let L₀ : ℝ := L / μ'
    let LJ : ℝ := gradSmoothnessConst μ L
    let D₇ : ℝ := 2 * c₂ * (1 + 3 * L₀ ^ 2 + 3 * L₀ ^ 2 / μ')
    let D₈ : ℝ := (L ^ 2 + (3 / 2) * LJ * L ^ 2) / μ'
    let αk : ℝ := polyStepSize α K₁ a k
    let βk : ℝ := polyStepSize β K₁ b k
    βk * ∫ ω, ‖gradJ (y k ω)‖ ^ 2 ∂P ≤
      4 * (∫ ω, J (y k ω) ∂P - ∫ ω, J (y (k + 1) ω) ∂P) +
        4 * (D₇ * D₈ + (3 / 2) * LJ * c₂) * (βk * αk) +
        4 * D₈ * (βk / αk) *
          (∫ ω, ‖x k ω - xStar (y k ω)‖ ^ 2 ∂P -
            ∫ ω, ‖x (k + 1) ω - xStar (y (k + 1) ω)‖ ^ 2 ∂P) := by
  intro xStar μ' L₀ LJ D₇ D₈ αk βk
  let D₆ : ℝ := 6 * L₀ ^ 2 * (1 + 1 / μ')
  have hα₁ : α ≤ 1 := hα_le.trans (gradStepSizeThreshold_le_one μ L)
  have hαk_pos := hstep.alpha_seq_pos k
  have hβk_pos := hstep.beta_seq_pos k
  have hμ'_pos : 0 < μ' := sub_pos.mpr hμ₁
  have hLJ_nn : 0 ≤ LJ := (gradSmoothnessConst_pos hμ₁ hL₀).le
  have hL₀_nn : 0 ≤ L₀ := div_nonneg hL₀ hμ'_pos.le
  have hD₆_nn : 0 ≤ D₆ := by positivity
  have hD₈_nn : 0 ≤ D₈ := by positivity
  have htrack := grad_tracking_one_step_le hμ₀ hμ₁ hf_contr hL₀ hfg_lip hg_grad hM_md hM'_md
    hM_L2 hM'_L2 hM_var hstep hα_le hx₀_meas hy₀_meas hx₀_L2 hy₀_L2 hx_rec hy_rec k
  have hobj := grad_objective_one_step_le hμ₀ hμ₁ hf_contr hL₀ hfg_lip hJ_fderiv hg_grad
    hM_md hM'_md hM_L2 hM'_L2 hM_var hstep hα₁ hx₀_meas hy₀_meas hx₀_L2 hy₀_L2 hx_rec hy_rec k
  set E₀ : ℝ := ∫ ω, ‖x k ω - xStar (y k ω)‖ ^ 2 ∂P
  set E₁ : ℝ := ∫ ω, ‖x (k + 1) ω - xStar (y (k + 1) ω)‖ ^ 2 ∂P
  set G₀ : ℝ := ∫ ω, ‖gradJ (y k ω)‖ ^ 2 ∂P
  have hG₀_nn : 0 ≤ G₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hE_rearrange : E₀ ≤ (1 / (μ' * αk)) * (E₀ - E₁) + (D₆ / μ') * αk * G₀ + (D₇ / μ') * αk := by
    have hαk_ne : αk ≠ 0 := hαk_pos.ne'
    have h1 : μ' * αk * E₀ ≤ (E₀ - E₁) + D₆ * αk ^ 2 * G₀ + D₇ * αk ^ 2 := by linarith only [htrack]
    have hdiv := div_le_div_of_nonneg_right h1 (mul_pos hμ'_pos hαk_pos).le
    have hL : (μ' * αk * E₀) / (μ' * αk) = E₀ := by field_simp [hμ'_pos.ne', hαk_ne]
    have hR : ((E₀ - E₁) + D₆ * αk ^ 2 * G₀ + D₇ * αk ^ 2) / (μ' * αk) =
        (1 / (μ' * αk)) * (E₀ - E₁) + (D₆ / μ') * αk * G₀ + (D₇ / μ') * αk := by
      field_simp [hμ'_pos.ne', hαk_ne]
    rw [hL, hR] at hdiv
    exact hdiv
  have hE_mul : βk * (L ^ 2 + (3 / 2) * LJ * L ^ 2) * E₀ ≤
      D₈ * (βk / αk) * (E₀ - E₁) + D₆ * D₈ * (βk * αk) * G₀ + D₇ * D₈ * (βk * αk) := by
    have hαk_ne : αk ≠ 0 := hαk_pos.ne'
    have hcoef_eq : βk * (L ^ 2 + (3 / 2) * LJ * L ^ 2) = μ' * D₈ * βk := by
      dsimp only [D₈]; field_simp [hμ'_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left hE_rearrange (show 0 ≤ μ' * D₈ * βk by positivity)
    have hR : μ' * D₈ * βk * ((1 / (μ' * αk)) * (E₀ - E₁) + (D₆ / μ') * αk * G₀ +
          (D₇ / μ') * αk) =
        D₈ * (βk / αk) * (E₀ - E₁) + D₆ * D₈ * (βk * αk) * G₀ + D₇ * D₈ * (βk * αk) := by
      field_simp [hμ'_pos.ne', hαk_ne]
    rw [← hcoef_eq] at hmul hR
    linarith only [hmul, hR]
  have hβ_sq_mul := hstep.beta_seq_sq_le_beta_seq_mul_alpha_seq hα₁ k
  have hnoise_le := mul_le_mul_of_nonneg_left hβ_sq_mul (show 0 ≤ (3 / 2) * LJ * c₂ by positivity)
  have hdesc_bd : (D₆ * D₈ + (3 / 2) * LJ) * αk ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (hstep.alpha_seq_le_alpha k) (by positivity)).trans
      (gradStepSizeThreshold_descent_bound hμ₁ hL₀ hα_le)
  have hgrad_coef : D₆ * D₈ * (βk * αk) + (-(3 / 4) * βk + (3 / 2) * LJ * βk ^ 2) ≤
      -(1 / 4) * βk := by
    have h1 := mul_le_mul_of_nonneg_left hβ_sq_mul (show 0 ≤ (3 / 2) * LJ by positivity)
    have h2 : (D₆ * D₈ + (3 / 2) * LJ) * (βk * αk) ≤ (1 / 2) * βk := by
      have hm := mul_le_mul_of_nonneg_left hdesc_bd hβk_pos.le
      linarith only [hm]
    linarith only [h1, h2]
  have hgrad_term := mul_le_mul_of_nonneg_right hgrad_coef hG₀_nn
  have hcombine : D₆ * D₈ * (βk * αk) * G₀ + (-(3 / 4) * βk + (3 / 2) * LJ * βk ^ 2) * G₀ =
      (D₆ * D₈ * (βk * αk) + (-(3 / 4) * βk + (3 / 2) * LJ * βk ^ 2)) * G₀ := by ring
  linarith only [hobj, hE_mul, hnoise_le, hgrad_term, hcombine]

end LyapunovStep

end OneStepBounds

/-! ### 4. Main Finite-Time Gradient Convergence Theorem -/

section MainTheorem

section Thresholded

variable {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Finite-time convergence rate for two-time-scale stochastic approximation with a smooth
gradient-descent slower time-scale when `α ≤ gradStepSizeThreshold μ L`: there exists `C₃ > 0`
such that for all `k : ℕ`,
`(Finset.range (k + 1)).inf' Finset.nonempty_range_add_one (fun i ↦ ∫ ω, ‖gradJ (y i ω)‖ ^ 2 ∂P) ≤`
`C₃ * (1 + Real.log ((k : ℝ) + 1)) / ((k : ℝ) + 1) ^ (1 - b)`. -/
theorem theorem_gradient_threshold
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {J : E₂ → ℝ} {gradJ : E₂ → E₂} {J_min : ℝ}
    {μ L c₂ α β a b K₁ : ℝ}
    (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    (hf_contr : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖)
    (hL₀ : 0 ≤ L)
    (hfg_lip : ∀ x₁ x₂ y₁ y₂,
      ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hJ_fderiv : ∀ y, HasFDerivAt J (innerSL ℝ (gradJ y)) y)
    (hg_grad : ∀ y, g (fixedPointMap f hμ₀ hμ₁ hf_contr y) y - y = -gradJ y)
    (hJ_min : ∀ y, J_min ≤ J y)
    (hc₂ : 0 ≤ c₂)
    {M : ℕ → Ω → E₁} {M' : ℕ → Ω → E₂}
    (hM_md : IsMartingaleDifference M ℱ P) (hM'_md : IsMartingaleDifference M' ℱ P)
    (hM_L2 : ∀ k, MemLp (M k) 2 P) (hM'_L2 : ∀ k, MemLp (M' k) 2 P)
    (hM_var : ∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ c₂)
    (hstep : IsGradStepSize α β a b K₁) (hα_le : α ≤ gradStepSizeThreshold μ L)
    {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂}
    (hx₀_meas : StronglyMeasurable[ℱ 0] (x 0)) (hy₀_meas : StronglyMeasurable[ℱ 0] (y 0))
    (hx₀_L2 : MemLp (x 0) 2 P) (hy₀_L2 : MemLp (y 0) 2 P)
    (hx_rec : ∀ k ω,
      x (k + 1) ω = x k ω + polyStepSize α K₁ a k • (f (x k ω) (y k ω) - x k ω + M k ω))
    (hy_rec : ∀ k ω,
      y (k + 1) ω = y k ω + polyStepSize β K₁ b k • (g (x k ω) (y k ω) - y k ω + M' k ω)) :
    ∃ C₃ > 0, ∀ k : ℕ,
      (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
        (fun i ↦ ∫ ω, ‖gradJ (y i ω)‖ ^ 2 ∂P) ≤
        C₃ * (1 + Real.log ((k : ℝ) + 1)) / ((k : ℝ) + 1) ^ (1 - b) := by
  let xStar := fixedPointMap f hμ₀ hμ₁ hf_contr
  let μ' : ℝ := 1 - μ
  let L₀ : ℝ := L / μ'
  let LJ : ℝ := gradSmoothnessConst μ L
  let D₇ : ℝ := 2 * c₂ * (1 + 3 * L₀ ^ 2 + 3 * L₀ ^ 2 / μ')
  let D₈ : ℝ := (L ^ 2 + (3 / 2) * LJ * L ^ 2) / μ'
  let αs : ℕ → ℝ := polyStepSize α K₁ a
  let βs : ℕ → ℝ := polyStepSize β K₁ b
  let V : ℕ → ℝ := fun i ↦ ∫ ω, J (y i ω) ∂P - J_min
  let E : ℕ → ℝ := fun i ↦ ∫ ω, ‖x i ω - xStar (y i ω)‖ ^ 2 ∂P
  let G : ℕ → ℝ := fun i ↦ ∫ ω, ‖gradJ (y i ω)‖ ^ 2 ∂P
  have hμ'_pos : 0 < μ' := sub_pos.mpr hμ₁
  have hL₀_nn : 0 ≤ L₀ := div_nonneg hL₀ hμ'_pos.le
  have hLJ_nn : 0 ≤ LJ := (gradSmoothnessConst_pos hμ₁ hL₀).le
  have hD₇_nn : 0 ≤ D₇ := by positivity
  have hD₈_nn : 0 ≤ D₈ := by positivity
  have hJ_smooth := hasLipschitzGrad_of_fixedPointMap hμ₀ hμ₁ hf_contr hL₀ hfg_lip hJ_fderiv hg_grad
  have hV_nn : ∀ i, 0 ≤ V i := fun i ↦ by
    obtain ⟨_, hyi_meas, _, hyi_L2⟩ := gradIter_stronglyAdapted_memLp_two hL₀ hfg_lip
      hM_md hM'_md hM_L2 hM'_L2 hx₀_meas hy₀_meas hx₀_L2 hy₀_L2 hx_rec hy_rec i
    have hJi_int := integrable_of_hasLipschitzGrad_memLp_two hJ_smooth
      ((hyi_meas.mono (ℱ.le i)).aestronglyMeasurable) hyi_L2
    have hle : J_min ≤ ∫ ω, J (y i ω) ∂P := by
      calc
        J_min = ∫ _ : Ω, J_min ∂P := by simp
        _ ≤ ∫ ω, J (y i ω) ∂P := integral_mono (integrable_const J_min) hJi_int fun ω ↦ hJ_min _
    dsimp only [V]; linarith
  have hE_nn : ∀ i, 0 ≤ E i := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hG_nn : ∀ i, 0 ≤ G i := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  let D₉ : ℝ :=
    4 * V 0 + 4 * D₈ * (β / α) * E 0 + 4 * (D₇ * D₈ + (3 / 2) * LJ * c₂) * (β * α) + 1
  have hD₉_pos : 0 < D₉ := by
    have hV0 := hV_nn 0
    have hE0 := hE_nn 0
    have hαp := hstep.alpha_pos
    have hβp := hstep.beta_pos
    dsimp only [D₉]; positivity
  refine ⟨D₉ * (K₁ ^ b / β), mul_pos hD₉_pos (div_pos (Real.rpow_pos_of_pos hstep.K₁_pos b)
    hstep.beta_pos), fun k ↦ ?_⟩
  have hstep_i : ∀ i : ℕ, βs i * G i ≤
      4 * (V i - V (i + 1)) + 4 * (D₇ * D₈ + (3 / 2) * LJ * c₂) * (βs i * αs i) +
        4 * D₈ * (βs i / αs i) * (E i - E (i + 1)) := fun i ↦ by
    have hV_diff : ∫ ω, J (y i ω) ∂P - ∫ ω, J (y (i + 1) ω) ∂P = V i - V (i + 1) := by
      dsimp only [V]; ring
    simpa only [hV_diff] using grad_lyapunov_one_step_le hμ₀ hμ₁ hf_contr hL₀ hfg_lip hJ_fderiv
      hg_grad hc₂ hM_md hM'_md hM_L2 hM'_L2 hM_var hstep hα_le hx₀_meas hy₀_meas hx₀_L2 hy₀_L2
      hx_rec hy_rec i
  have hsum_V : ∑ i ∈ Finset.range (k + 1), 4 * (V i - V (i + 1)) ≤ 4 * V 0 := by
    rw [← Finset.mul_sum]
    have htele : ∑ i ∈ Finset.range (k + 1), (V i - V (i + 1)) = V 0 - V (k + 1) := by
      induction k with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    rw [htele]; linarith [hV_nn (k + 1)]
  have hsum_mul : ∑ i ∈ Finset.range (k + 1),
      4 * (D₇ * D₈ + (3 / 2) * LJ * c₂) * (βs i * αs i) ≤
      4 * (D₇ * D₈ + (3 / 2) * LJ * c₂) * (β * α) * (1 + Real.log ((k : ℝ) + 1)) := by
    rw [← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left (hstep.sum_mul_le k)
      (show 0 ≤ 4 * (D₇ * D₈ + (3 / 2) * LJ * c₂) by positivity)]
  have hsum_E : ∑ i ∈ Finset.range (k + 1), 4 * D₈ * (βs i / αs i) * (E i - E (i + 1)) ≤
      4 * D₈ * (β / α) * E 0 := by
    have hrew : ∑ i ∈ Finset.range (k + 1), 4 * D₈ * (βs i / αs i) * (E i - E (i + 1)) =
        4 * D₈ * ∑ i ∈ Finset.range (k + 1), (βs i / αs i) * (E i - E (i + 1)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrew]
    have hparts := sum_antitone_mul_sub_le hstep.antitone_ratio
      (fun i ↦ div_nonneg (hstep.beta_seq_pos i).le (hstep.alpha_seq_pos i).le) hE_nn k
    exact (mul_le_mul_of_nonneg_left (hparts.trans (mul_le_mul_of_nonneg_right hstep.ratio_zero_le
      (hE_nn 0))) (mul_nonneg (by norm_num) hD₈_nn)).trans_eq (by ring)
  have hlog_ge : 1 ≤ 1 + Real.log ((k : ℝ) + 1) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [Real.log_nonneg hk1]
  have hsum_upper : ∑ i ∈ Finset.range (k + 1), βs i * G i ≤
      D₉ * (1 + Real.log ((k : ℝ) + 1)) := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.range (k + 1)) ↦ hstep_i i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
    have hconst : 4 * V 0 + 4 * D₈ * (β / α) * E 0 + 1 ≤
        (4 * V 0 + 4 * D₈ * (β / α) * E 0 + 1) * (1 + Real.log ((k : ℝ) + 1)) := by
      have hV0 := hV_nn 0; have hE0 := hE_nn 0
      have hαp := hstep.alpha_pos; have hβp := hstep.beta_pos
      exact le_mul_of_one_le_right (by positivity) hlog_ge
    dsimp only [D₉]; linarith
  set m : ℝ := (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one G
  have hm_nn : 0 ≤ m := Finset.le_inf' Finset.nonempty_range_add_one G fun i _ ↦ hG_nn i
  have hsum_lower : ((k : ℝ) + 1) * βs k * m ≤ ∑ i ∈ Finset.range (k + 1), βs i * G i := by
    have h1 := mul_le_mul_of_nonneg_right (hstep.mul_beta_le_sum_beta k) hm_nn
    have h2 : (∑ i ∈ Finset.range (k + 1), βs i) * m = ∑ i ∈ Finset.range (k + 1), βs i * m :=
      Finset.sum_mul _ _ _
    have h3 : ∑ i ∈ Finset.range (k + 1), βs i * m ≤ ∑ i ∈ Finset.range (k + 1), βs i * G i :=
      Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_left (Finset.inf'_le G hi) (hstep.beta_seq_pos i).le
    linarith
  have hm_div : m ≤ (D₉ * (1 + Real.log ((k : ℝ) + 1))) / (((k : ℝ) + 1) * βs k) :=
    (le_div_iff₀ (mul_pos (by positivity) (hstep.beta_seq_pos k))).mpr (by linarith)
  calc
    m ≤ (D₉ * (1 + Real.log ((k : ℝ) + 1))) * (1 / (((k : ℝ) + 1) * βs k)) := by
          simpa only [mul_one_div] using hm_div
    _ ≤ (D₉ * (1 + Real.log ((k : ℝ) + 1))) * ((K₁ ^ b / β) / ((k : ℝ) + 1) ^ (1 - b)) :=
          mul_le_mul_of_nonneg_left (hstep.one_div_mul_beta_le k) (by positivity)
    _ = D₉ * (K₁ ^ b / β) * (1 + Real.log ((k : ℝ) + 1)) / ((k : ℝ) + 1) ^ (1 - b) := by ring

/-- Equivalent existential-index form of `theorem_gradient_threshold`: for every horizon `k : ℕ`,
there exists an index `i ≤ k` attaining
`𝔼[‖∇J(y_i)‖^2] ≤ C₃ * (1 + Real.log (k + 1)) / (k + 1) ^ (1 - b)`. -/
theorem theorem_gradient_exists_index
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {J : E₂ → ℝ} {gradJ : E₂ → E₂} {J_min : ℝ}
    {μ L c₂ α β a b K₁ : ℝ}
    (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    (hf_contr : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖)
    (hL₀ : 0 ≤ L)
    (hfg_lip : ∀ x₁ x₂ y₁ y₂,
      ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hJ_fderiv : ∀ y, HasFDerivAt J (innerSL ℝ (gradJ y)) y)
    (hg_grad : ∀ y, g (fixedPointMap f hμ₀ hμ₁ hf_contr y) y - y = -gradJ y)
    (hJ_min : ∀ y, J_min ≤ J y)
    (hc₂ : 0 ≤ c₂)
    {M : ℕ → Ω → E₁} {M' : ℕ → Ω → E₂}
    (hM_md : IsMartingaleDifference M ℱ P) (hM'_md : IsMartingaleDifference M' ℱ P)
    (hM_L2 : ∀ k, MemLp (M k) 2 P) (hM'_L2 : ∀ k, MemLp (M' k) 2 P)
    (hM_var : ∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ c₂)
    (hstep : IsGradStepSize α β a b K₁) (hα_le : α ≤ gradStepSizeThreshold μ L)
    {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂}
    (hx₀_meas : StronglyMeasurable[ℱ 0] (x 0)) (hy₀_meas : StronglyMeasurable[ℱ 0] (y 0))
    (hx₀_L2 : MemLp (x 0) 2 P) (hy₀_L2 : MemLp (y 0) 2 P)
    (hx_rec : ∀ k ω,
      x (k + 1) ω = x k ω + polyStepSize α K₁ a k • (f (x k ω) (y k ω) - x k ω + M k ω))
    (hy_rec : ∀ k ω,
      y (k + 1) ω = y k ω + polyStepSize β K₁ b k • (g (x k ω) (y k ω) - y k ω + M' k ω)) :
    ∃ C₃ > 0, ∀ k : ℕ, ∃ i ≤ k,
      ∫ ω, ‖gradJ (y i ω)‖ ^ 2 ∂P ≤
        C₃ * (1 + Real.log ((k : ℝ) + 1)) / ((k : ℝ) + 1) ^ (1 - b) := by
  obtain ⟨C₃, hC₃, hbd⟩ := theorem_gradient_threshold hμ₀ hμ₁ hf_contr hL₀ hfg_lip hJ_fderiv
    hg_grad hJ_min hc₂ hM_md hM'_md hM_L2 hM'_L2 hM_var hstep hα_le hx₀_meas hy₀_meas hx₀_L2 hy₀_L2
    hx_rec hy_rec
  refine ⟨C₃, hC₃, fun k ↦ ?_⟩
  obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one
    (fun i ↦ ∫ ω, ‖gradJ (y i ω)‖ ^ 2 ∂P)
  refine ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem), ?_⟩
  rw [← hi_eq]
  exact hbd k

end Thresholded

/-- **Main non-convex smooth gradient-descent convergence theorem** (`Theorem \ref{thm:gradient}`):
for fixed contraction factor `0 ≤ μ < 1` and Lipschitz constant `0 ≤ L`, there exists a uniform
step-size threshold `C₄ > 0` (independent of `(α, β, a, b, K₁, c₂, x₀, y₀, M, M', Ω, ℱ, P)`)
such that whenever `α ≤ C₄`, there exists `C₃ > 0` with
`min_{0 ≤ i ≤ k} 𝔼[‖∇J(y_i)‖^2] ≤ C₃ * (1 + Real.log (k + 1)) / (k + 1) ^ (1 - b)` for all `k`. -/
theorem theorem_gradient
    (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (μ L : ℝ) (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1) (hL₀ : 0 ≤ L) :
    ∃ C₄ > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω}
      {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
      {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {J : E₂ → ℝ} {gradJ : E₂ → E₂} {J_min : ℝ}
      {c₂ α β a b K₁ : ℝ} {M : ℕ → Ω → E₁} {M' : ℕ → Ω → E₂}
      {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂},
      (∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖) →
      (∀ x₁ x₂ y₁ y₂,
        ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) →
      (∀ y, HasFDerivAt J (innerSL ℝ (gradJ y)) y) →
      (∀ hμ_contr : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖,
        ∀ y, g (fixedPointMap f hμ₀ hμ₁ hμ_contr y) y - y = -gradJ y) →
      (∀ y, J_min ≤ J y) →
      0 ≤ c₂ →
      IsMartingaleDifference M ℱ P →
      IsMartingaleDifference M' ℱ P →
      (∀ k, MemLp (M k) 2 P) →
      (∀ k, MemLp (M' k) 2 P) →
      (∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ c₂) →
      IsGradStepSize α β a b K₁ →
      α ≤ C₄ →
      StronglyMeasurable[ℱ 0] (x 0) →
      StronglyMeasurable[ℱ 0] (y 0) →
      MemLp (x 0) 2 P →
      MemLp (y 0) 2 P →
      (∀ k ω, x (k + 1) ω =
        x k ω + polyStepSize α K₁ a k • (f (x k ω) (y k ω) - x k ω + M k ω)) →
      (∀ k ω, y (k + 1) ω =
        y k ω + polyStepSize β K₁ b k • (g (x k ω) (y k ω) - y k ω + M' k ω)) →
      ∃ C₃ > 0, ∀ k : ℕ,
        (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
          (fun i ↦ ∫ ω, ‖gradJ (y i ω)‖ ^ 2 ∂P) ≤
          C₃ * (1 + Real.log ((k : ℝ) + 1)) / ((k : ℝ) + 1) ^ (1 - b) :=
  ⟨gradStepSizeThreshold μ L, gradStepSizeThreshold_pos hμ₁ hL₀,
    fun hf_contr hfg_lip hJ_fderiv hg_grad hJ_min hc₂ hM_md hM'_md hM_L2 hM'_L2 hM_var
      hstep hα_le hx₀_meas hy₀_meas hx₀_L2 hy₀_L2 hx_rec hy_rec ↦
      theorem_gradient_threshold hμ₀ hμ₁ hf_contr hL₀ hfg_lip hJ_fderiv (hg_grad hf_contr)
        hJ_min hc₂ hM_md hM'_md hM_L2 hM'_L2 hM_var hstep hα_le hx₀_meas hy₀_meas hx₀_L2 hy₀_L2
        hx_rec hy_rec⟩

end MainTheorem

/-! ### 5. Nontrivial Non-Vacuity Witness -/

section Witness

private noncomputable def gradFairCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private noncomputable def gradFairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_gradFairCoinMeasure :
    IsProbabilityMeasure gradFairCoinMeasure where
  measure_univ := by
    simp [gradFairCoinMeasure, ENNReal.inv_two_add_inv_two]

private lemma integral_gradFairCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂gradFairCoinMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [gradFairCoinMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]

private def gradRademacherNoise : ℕ → Bool → ℝ
  | 0, false => -1
  | 0, true => 1
  | _ + 1, _ => 0

private noncomputable def gradWitnessFast (α K₁ a : ℝ) : ℕ → Bool → ℝ
  | 0, _ => 1
  | k + 1, ω =>
    gradWitnessFast α K₁ a k ω +
      polyStepSize α K₁ a k * (0 - gradWitnessFast α K₁ a k ω + gradRademacherNoise k ω)

private noncomputable def gradWitnessSlow (β K₁ b : ℝ) : ℕ → Bool → ℝ
  | 0, _ => 1
  | k + 1, ω =>
    gradWitnessSlow β K₁ b k ω +
      polyStepSize β K₁ b k * (0 - gradWitnessSlow β K₁ b k ω + gradRademacherNoise k ω)

/-- Non-vacuity witness on nontrivial real Hilbert spaces `E₁ = E₂ = ℝ` and the nontrivial
fair-coin probability space over `Bool`, with nonzero initial states `x₀ = 1`, `y₀ = 1`, nonzero
Rademacher martingale-difference noise, objective `J(y) = ‖y‖^2 / 2`, and optimal step-size
exponents `a = 2 / 5`, `b = 3 / 5`, satisfying every hypothesis of `theorem_gradient_threshold`
and attaining the `O((1 + log(k + 1)) / (k + 1)^(2/5))` rate. -/
theorem exists_nontrivial_gradientDescent_convergent :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M M' : ℕ → Bool → ℝ) (x y : ℕ → Bool → ℝ) (C₃ : ℝ),
      IsProbabilityMeasure P ∧ IsMartingaleDifference M ℱ P ∧ IsMartingaleDifference M' ℱ P ∧
      0 < C₃ ∧ M ≠ 0 ∧ M' ≠ 0 ∧ x 0 true = 1 ∧ y 0 true = 1 ∧
      IsGradStepSize (1 / 4) (1 / 8) (2 / 5) (3 / 5) 1 ∧
      (1 / 4 : ℝ) ≤ gradStepSizeThreshold 0 0 ∧
      ∀ k : ℕ,
        (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
          (fun i ↦ ∫ ω, ‖y i ω‖ ^ 2 ∂P) ≤
          C₃ * (1 + Real.log ((k : ℝ) + 1)) / ((k : ℝ) + 1) ^ (1 - (3 / 5 : ℝ)) := by
  let : IsProbabilityMeasure gradFairCoinMeasure := isProbabilityMeasure_gradFairCoinMeasure
  have hstep : IsGradStepSize (1 / 4) (1 / 8) (2 / 5) (3 / 5) 1 := by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl,
      fun k ↦ ?_, fun k ↦ ?_⟩
    · have hpos : 0 < (k : ℝ) + 1 := by positivity
      rw [polyStepSize_apply, polyStepSize_apply, div_pow (1 / 8 : ℝ), div_pow (1 / 4 : ℝ)]
      have hpow2 : (((k : ℝ) + 1) ^ (3 / 5 : ℝ)) ^ 2 = ((k : ℝ) + 1) ^ (6 / 5 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; norm_num
      have hpow3 : (((k : ℝ) + 1) ^ (2 / 5 : ℝ)) ^ 3 = ((k : ℝ) + 1) ^ (6 / 5 : ℝ) := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hpos.le]; norm_num
      rw [hpow2, hpow3]
      exact div_le_div_of_nonneg_right (by norm_num) (Real.rpow_nonneg hpos.le _)
    · have hpos : 0 < (k : ℝ) + 1 := by positivity
      rw [polyStepSize_apply, polyStepSize_apply, div_mul_div_comm, ← Real.rpow_add hpos]
      have hsum : (3 / 5 : ℝ) + 2 / 5 = 1 := by norm_num
      rw [hsum, Real.rpow_one]
  have hthresh : (1 / 4 : ℝ) ≤ gradStepSizeThreshold 0 0 := by
    rw [gradStepSizeThreshold_def, gradSmoothnessConst_def]
    norm_num
  have hM_md :
      IsMartingaleDifference gradRademacherNoise gradFairCoinFiltration gradFairCoinMeasure := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun _ ↦ (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable,
      fun _ ↦ Integrable.of_finite, fun n ↦ ?_⟩
    cases n with
    | zero =>
      change gradFairCoinMeasure[gradRademacherNoise 0 | ⊥] =ᵐ[gradFairCoinMeasure] 0
      rw [condExp_bot]
      exact ae_of_all _ fun _ ↦ by
        rw [integral_gradFairCoinMeasure]; simp only [gradRademacherNoise, Pi.zero_apply]; norm_num
    | succ k => rw [show gradRademacherNoise (k + 1) = 0 by ext; rfl, condExp_zero]
  have hM_var : ∀ k : ℕ, gradFairCoinMeasure[fun ω ↦
      ‖gradRademacherNoise k ω‖ ^ 2 + ‖gradRademacherNoise k ω‖ ^ 2 |
      gradFairCoinFiltration k] ≤ᵐ[gradFairCoinMeasure] fun _ ↦ (2 : ℝ) := by
    intro k
    have hpt : (fun ω ↦ ‖gradRademacherNoise k ω‖ ^ 2 + ‖gradRademacherNoise k ω‖ ^ 2) ≤
        fun _ ↦ (2 : ℝ) := fun ω ↦ by
      cases k with
      | zero => cases ω <;> norm_num [gradRademacherNoise]
      | succ _ => norm_num [gradRademacherNoise]
    exact (condExp_mono Integrable.of_finite Integrable.of_finite (ae_of_all _ hpt)).trans
      (ae_of_all _ fun ω ↦ by rw [condExp_const (gradFairCoinFiltration.le k) (2 : ℝ)])
  let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let g : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let J : ℝ → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  let gradJ : ℝ → ℝ := id
  have hf_contr : ∀ x₁ x₂ y : ℝ, ‖f x₁ y - f x₂ y‖ ≤ 0 * ‖x₁ - x₂‖ := by simp [f]
  have hfg_lip : ∀ x₁ x₂ y₁ y₂ : ℝ,
      ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤ 0 * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by simp [f, g]
  have hJ_smooth := TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)
  have hg_grad : ∀ y : ℝ, g (fixedPointMap f le_rfl zero_lt_one hf_contr y) y - y = -gradJ y := by
    intro y; simp [g, gradJ]
  have hJ_min : ∀ y : ℝ, (0 : ℝ) ≤ J y := fun y ↦ by dsimp only [J]; positivity
  let x := gradWitnessFast (1 / 4) 1 (2 / 5)
  let y := gradWitnessSlow (1 / 8) 1 (3 / 5)
  obtain ⟨C₃, hC₃_pos, hbd⟩ := theorem_gradient_threshold (E₁ := ℝ) (E₂ := ℝ)
    (P := gradFairCoinMeasure) (ℱ := gradFairCoinFiltration) (x := x) (y := y)
    le_rfl zero_lt_one hf_contr le_rfl hfg_lip
    hJ_smooth.hasFDerivAt hg_grad hJ_min (by norm_num : (0 : ℝ) ≤ 2) hM_md hM_md
    (fun _ ↦ MemLp.of_discrete) (fun _ ↦ MemLp.of_discrete) hM_var hstep hthresh
    (stronglyMeasurable_const : StronglyMeasurable[gradFairCoinFiltration 0] (x 0))
    (stronglyMeasurable_const : StronglyMeasurable[gradFairCoinFiltration 0] (y 0))
    (memLp_const 1) (memLp_const 1) (fun k ω ↦ by rfl) (fun k ω ↦ by rfl)
  refine ⟨gradFairCoinMeasure, gradFairCoinFiltration, gradRademacherNoise, gradRademacherNoise,
    x, y, C₃, isProbabilityMeasure_gradFairCoinMeasure, hM_md, hM_md, hC₃_pos,
    fun h0 ↦ by have h := congr_fun (congr_fun h0 0) true; simp [gradRademacherNoise] at h,
    fun h0 ↦ by have h := congr_fun (congr_fun h0 0) true; simp [gradRademacherNoise] at h,
    rfl, rfl, hstep, hthresh, fun k ↦ by simpa [gradJ] using hbd k⟩

end Witness

end Papers.arxiv_2501_10806
