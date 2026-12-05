module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kuznetsov, Armin Mohammadioroojeh,
   "Approximating functions on ${\mathbb R}^+$ by exponential sums", arXiv:2508.19095,
   https://arxiv.org/abs/2508.19095, DOI: https://doi.org/10.1016/j.cam.2026.117756. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19095.BarnesLogarithm
public import Papers.arxiv_2508_19095.ExponentialSumLaplace

import PaperLib.Analysis.Asymptotics.WatsonLemma
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Exponential-Sum Approximations to $\log \Gamma(z)$ and $\log G(z)$ on $\mathrm{Re}(z) \ge 3 / 2$

This module completes, under standard Lean axioms, the formalization of Section 3.2
(`\label{subsection_Gamma}`) of Alexey Kuznetsov and Armin Mohammadioroojeh, *Approximating
functions on $\mathbb{R}^+$ by exponential sums* (`arXiv:2508.19095v2`), building on
`Papers.arxiv-2508.19095.BarnesLogarithm` and `Papers.arxiv-2508.19095.ExponentialSumLaplace`:

1. **Weighted exponential-sum Laplace transform and rational approximations**:
   $\Phi(z) = \int_0^\infty \mathrm{e}^{-z x} x \phi(x)\,\mathrm{d}x$, its partial-fraction identity
   $\sum_{j=1}^M c_j / (z + \lambda_j)^2$ and derivative
   $-\sum_{j=1}^M 2 c_j / (z + \lambda_j)^3$, the approximations `LaplaceTransform.logGammaApprox`
   (`\eqref{eq:ln_Gamma_approx}`) and `LaplaceTransform.logBarnesGApprox`
   (`\eqref{eq:ln_G_approx}`), and the error profiles `LaplaceTransform.gammaErrorFunc` ($\eta_1$)
   and `LaplaceTransform.barnesErrorFunc` ($\eta_2$).
2. **Uniform half-plane error bounds (`[Kuznetsov 2022, Proposition 2]`,
   `\eqref{gamma_G_approximations}`)**: pole-free derivative representations of $\Phi'(z - 1)$
   under boundedness of $\eta_1$ or $\eta_2$, integration by parts for the Barnes $G$ remainder,
   the uniform half-plane bounds $|\log \Gamma(z) - \log \widehat{\Gamma}(z)| \le \epsilon_1$ and
   $|\log G(z) - \log \widehat{G}(z)| \le \epsilon_2$ for $\mathrm{Re}(z) \ge 3 / 2$ (both in
   explicit-bound and `sSup` norm forms), and a concrete non-degenerate exponential-sum witness
   verifying joint hypothesis inhabitation.

## Main declarations

- `LaplaceTransform.weightedExpSumLaplace`, `LaplaceTransform.weightedExpSumLaplace_eq_sum`,
  `LaplaceTransform.hasDerivAt_weightedExpSumLaplace`,
  `LaplaceTransform.deriv_weightedExpSumLaplace_eq_neg_integral`,
  `LaplaceTransform.deriv_weightedExpSumLaplace_of_norm_gammaErrorFunc_le`,
  `LaplaceTransform.deriv_weightedExpSumLaplace_of_norm_barnesErrorFunc_le`
- `LaplaceTransform.logGammaApprox`, `LaplaceTransform.logBarnesGApprox`,
  `LaplaceTransform.gammaErrorFunc`, `LaplaceTransform.barnesErrorFunc`
- `LaplaceTransform.logBarnesG_sub_logBarnesGApprox_eq_half_integral_barnesErrorFunc`,
  `LaplaceTransform.norm_logGamma_sub_logGammaApprox_le`,
  `LaplaceTransform.norm_logGamma_sub_logGammaApprox_le_sSup`,
  `LaplaceTransform.norm_logGamma_sub_logGammaApprox_le_sSup_range`,
  `LaplaceTransform.norm_logBarnesG_sub_logBarnesGApprox_le`,
  `LaplaceTransform.norm_logBarnesG_sub_logBarnesGApprox_le_sSup`,
  `LaplaceTransform.norm_logBarnesG_sub_logBarnesGApprox_le_sSup_range`,
  `LaplaceTransform.bddAbove_gammaErrorFunc_and_barnesErrorFunc_single_mode`

## Source correspondence

- `revised_version.tex`, Section 3.2 (`\label{subsection_Gamma}`):
  - Rational function $\Phi$ and logarithmic approximations `\label{eq:ln_Gamma_approx}`,
    `\label{eq:ln_G_approx}`: `LaplaceTransform.weightedExpSumLaplace`,
    `LaplaceTransform.weightedExpSumLaplace_eq_sum`, `LaplaceTransform.logGammaApprox`,
    `LaplaceTransform.logBarnesGApprox`, `LaplaceTransform.gammaErrorFunc`,
    `LaplaceTransform.barnesErrorFunc`.
  - Uniform half-plane error bounds `\label{gamma_G_approximations}`:
    `LaplaceTransform.logBarnesG_sub_logBarnesGApprox_eq_half_integral_barnesErrorFunc`,
    `LaplaceTransform.norm_logGamma_sub_logGammaApprox_le`,
    `LaplaceTransform.norm_logGamma_sub_logGammaApprox_le_sSup`,
    `LaplaceTransform.norm_logGamma_sub_logGammaApprox_le_sSup_range`,
    `LaplaceTransform.norm_logBarnesG_sub_logBarnesGApprox_le`,
    `LaplaceTransform.norm_logBarnesG_sub_logBarnesGApprox_le_sSup`,
    `LaplaceTransform.norm_logBarnesG_sub_logBarnesGApprox_le_sSup_range`,
    `LaplaceTransform.bddAbove_gammaErrorFunc_and_barnesErrorFunc_single_mode`.
-/

public section

namespace Papers.arxiv_2508_19095

open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators

namespace LaplaceTransform

/-! ### 1. Weighted Exponential-Sum Laplace Transform and Logarithmic Approximations -/

section ApproximationsAndErrors

/-- Weighted exponential-sum Laplace transform
$\Phi(z) = \int_0^\infty \mathrm{e}^{-z x} x \phi(x)\,\mathrm{d}x$. -/
noncomputable def weightedExpSumLaplace {M : ℕ} (c lam : Fin M → ℂ) (z : ℂ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) * (x : ℂ) * expSum c lam x

/-- Definitional unfolding of `LaplaceTransform.weightedExpSumLaplace`. -/
theorem weightedExpSumLaplace_def {M : ℕ} (c lam : Fin M → ℂ) (z : ℂ) :
    weightedExpSumLaplace c lam z =
      ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) * (x : ℂ) * expSum c lam x := by
  rfl

private lemma cexp_mul_pow_mul_expSum_eq {M : ℕ} (c lam : Fin M → ℂ) (z : ℂ) (k : ℕ) (x : ℝ) :
    Complex.exp (-z * (x : ℂ)) * (x : ℂ) ^ k * expSum c lam x =
      ∑ j : Fin M, c j * ((x : ℂ) ^ k * Complex.exp (-(z + lam j) * (x : ℂ))) := by
  rw [expSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp : Complex.exp (-z * (x : ℂ)) * Complex.exp (-lam j * (x : ℂ)) =
      Complex.exp (-(z + lam j) * (x : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
  calc Complex.exp (-z * (x : ℂ)) * (x : ℂ) ^ k * (c j * Complex.exp (-lam j * (x : ℂ)))
      = c j * ((x : ℂ) ^ k * (Complex.exp (-z * (x : ℂ)) * Complex.exp (-lam j * (x : ℂ)))) := by
        ring
    _ = c j * ((x : ℂ) ^ k * Complex.exp (-(z + lam j) * (x : ℂ))) := by rw [hexp]

/-- Rational partial-fraction formula $\Phi(z) = \sum_{j=1}^M c_j / (z + \lambda_j)^2$ whenever
every active exponent satisfies $\mathrm{Re}(z + \lambda_j) > 0$. -/
theorem weightedExpSumLaplace_eq_sum {M : ℕ} {c lam : Fin M → ℂ} {z : ℂ}
    (hz : ∀ j, c j ≠ 0 → 0 < (z + lam j).re) :
    weightedExpSumLaplace c lam z = ∑ j : Fin M, c j / (z + lam j) ^ 2 := by
  rw [weightedExpSumLaplace_def]
  have hfun : (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)) * (x : ℂ) * expSum c lam x) =
      fun x : ℝ ↦ ∑ j : Fin M, c j * ((x : ℂ) ^ 1 * Complex.exp (-(z + lam j) * (x : ℂ))) := by
    ext x; simpa only [pow_one] using cexp_mul_pow_mul_expSum_eq c lam z 1 x
  rw [hfun, integral_finsetSum Finset.univ]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hc : c j = 0
    · simp [hc]
    · rw [integral_const_mul, MeasureTheory.integral_pow_mul_cexp_Ioi (hz j hc) 1]
      simp [div_eq_mul_inv]
  · intro j _
    by_cases hc : c j = 0
    · simp [hc]
    · exact (MeasureTheory.integrableOn_pow_mul_cexp_Ioi (hz j hc) 1).const_mul (c j)

/-- Rational partial-fraction formula $\Phi(z) = \sum_{j=1}^M c_j / (z + \lambda_j)^2$ when all
exponents satisfy $\mathrm{Re}(z + \lambda_j) > 0$. -/
theorem weightedExpSumLaplace_eq_sum_of_pos_re {M : ℕ} (c : Fin M → ℂ) {lam : Fin M → ℂ} {z : ℂ}
    (hz : ∀ j, 0 < (z + lam j).re) :
    weightedExpSumLaplace c lam z = ∑ j : Fin M, c j / (z + lam j) ^ 2 :=
  weightedExpSumLaplace_eq_sum fun j _ ↦ hz j

/-- Complex derivative of `weightedExpSumLaplace c lam` when every active exponent satisfies
$\mathrm{Re}(z + \lambda_j) > 0$:
$\Phi'(z) = -\sum_{j=1}^M 2 c_j / (z + \lambda_j)^3$. -/
theorem hasDerivAt_weightedExpSumLaplace {M : ℕ} {c lam : Fin M → ℂ} {z : ℂ}
    (hz : ∀ j, c j ≠ 0 → 0 < (z + lam j).re) :
    HasDerivAt (weightedExpSumLaplace c lam)
      (-∑ j : Fin M, 2 * c j / (z + lam j) ^ 3) z := by
  let U : Set ℂ := ⋂ j : {j : Fin M // c j ≠ 0}, {w : ℂ | 0 < (w + lam j.1).re}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun j ↦
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.add continuous_const))
  have hev : weightedExpSumLaplace c lam =ᶠ[𝓝 z]
      fun w : ℂ ↦ ∑ j : Fin M, c j / (w + lam j) ^ 2 := by
    filter_upwards [hU_open.mem_nhds (mem_iInter.mpr fun j ↦ hz j.1 j.2)] with w hw
    exact weightedExpSumLaplace_eq_sum fun j hcj ↦ mem_iInter.mp hw ⟨j, hcj⟩
  have hd_sum : HasDerivAt (fun w : ℂ ↦ ∑ j : Fin M, c j / (w + lam j) ^ 2)
      (∑ j : Fin M, -(2 * c j / (z + lam j) ^ 3)) z := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    by_cases hcj : c j = 0
    · simp [hcj, hasDerivAt_const]
    · have hne : z + lam j ≠ 0 := fun h0 ↦ lt_irrefl 0 (by simpa [h0] using hz j hcj)
      have hd_den : HasDerivAt (fun w : ℂ ↦ (w + lam j) ^ 2) (2 * (z + lam j)) z := by
        simpa using ((hasDerivAt_id' z).add_const (lam j)).fun_pow 2
      exact (((hasDerivAt_const z (c j)).div hd_den (pow_ne_zero 2 hne)).congr_deriv
        (by field_simp [hne]; ring))
  rw [← Finset.sum_neg_distrib]
  exact hd_sum.congr_of_eventuallyEq hev

/-- Closed-form derivative formula $\Phi'(z) = -\sum_{j=1}^M 2 c_j / (z + \lambda_j)^3$ when every
active exponent satisfies $\mathrm{Re}(z + \lambda_j) > 0$. -/
theorem deriv_weightedExpSumLaplace_eq_neg_sum {M : ℕ} {c lam : Fin M → ℂ} {z : ℂ}
    (hz : ∀ j, c j ≠ 0 → 0 < (z + lam j).re) :
    deriv (weightedExpSumLaplace c lam) z = -∑ j : Fin M, 2 * c j / (z + lam j) ^ 3 :=
  (hasDerivAt_weightedExpSumLaplace hz).deriv

/-- Integral formula $\Phi'(z) = -\int_0^\infty \mathrm{e}^{-z x} x^2 \phi(x)\,\mathrm{d}x$ when
every active exponent satisfies $\mathrm{Re}(z + \lambda_j) > 0$. -/
theorem deriv_weightedExpSumLaplace_eq_neg_integral {M : ℕ} {c lam : Fin M → ℂ} {z : ℂ}
    (hz : ∀ j, c j ≠ 0 → 0 < (z + lam j).re) :
    deriv (weightedExpSumLaplace c lam) z =
      -∫ x in Set.Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) * (x : ℂ) ^ 2 * expSum c lam x := by
  rw [deriv_weightedExpSumLaplace_eq_neg_sum hz, neg_inj,
    funext (cexp_mul_pow_mul_expSum_eq c lam z 2), integral_finsetSum Finset.univ]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hc : c j = 0
    · simp [hc]
    · rw [integral_const_mul, MeasureTheory.integral_pow_mul_cexp_Ioi (hz j hc) 2]
      norm_num [Nat.factorial]; ring
  · intro j _
    by_cases hc : c j = 0
    · simp [hc]
    · exact (MeasureTheory.integrableOn_pow_mul_cexp_Ioi (hz j hc) 2).const_mul (c j)

/-- Exponential-sum approximation $\ln\widehat{\Gamma}(z)$ to $\ln\Gamma(z)$ defined in
`\eqref{eq:ln_Gamma_approx}`. -/
noncomputable def logGammaApprox {M : ℕ} (c lam : Fin M → ℂ) (z : ℂ) : ℂ :=
  (z - 1 / 2) * Complex.log z - z + 1 / 2 * (Real.log (2 * Real.pi) : ℂ) +
    1 / (12 * z) - deriv (weightedExpSumLaplace c lam) (z - 1)

/-- Definitional unfolding of `LaplaceTransform.logGammaApprox`. -/
theorem logGammaApprox_def {M : ℕ} (c lam : Fin M → ℂ) (z : ℂ) :
    logGammaApprox c lam z =
      (z - 1 / 2) * Complex.log z - z + 1 / 2 * (Real.log (2 * Real.pi) : ℂ) +
        1 / (12 * z) - deriv (weightedExpSumLaplace c lam) (z - 1) := by
  rfl

/-- Exponential-sum approximation $\ln\widehat{G}(z)$ to $\ln G(z)$ defined in
`\eqref{eq:ln_G_approx}`. -/
noncomputable def logBarnesGApprox {M : ℕ} (c lam : Fin M → ℂ) (z : ℂ) : ℂ :=
  (z ^ 2 / 2 - z + 5 / 12) * Complex.log z - 3 / 4 * z ^ 2 +
    1 / 2 * (Real.log (2 * Real.pi) : ℂ) * (z - 1) + z + 1 / 12 -
    (Real.log Real.glaisherKinkelinConstant : ℂ) - 1 / (12 * z) +
    weightedExpSumLaplace c lam (z - 1) -
    (z - 1) * deriv (weightedExpSumLaplace c lam) (z - 1)

/-- Definitional unfolding of `LaplaceTransform.logBarnesGApprox`. -/
theorem logBarnesGApprox_def {M : ℕ} (c lam : Fin M → ℂ) (z : ℂ) :
    logBarnesGApprox c lam z =
      (z ^ 2 / 2 - z + 5 / 12) * Complex.log z - 3 / 4 * z ^ 2 +
        1 / 2 * (Real.log (2 * Real.pi) : ℂ) * (z - 1) + z + 1 / 12 -
        (Real.log Real.glaisherKinkelinConstant : ℂ) - 1 / (12 * z) +
        weightedExpSumLaplace c lam (z - 1) -
        (z - 1) * deriv (weightedExpSumLaplace c lam) (z - 1) := by
  rfl

/-- Weighted error function $\eta_1(x) = 2 x^2 (f(x) - \phi(x))$ controlling the uniform error of
`logGammaApprox` on $\mathrm{Re}(z) \ge 3 / 2$. -/
noncomputable def gammaErrorFunc {M : ℕ} (c lam : Fin M → ℂ) (x : ℝ) : ℂ :=
  2 * (x : ℂ) ^ 2 * ((gammaBarnesKernel x : ℂ) - expSum c lam x)

/-- Definitional unfolding of `LaplaceTransform.gammaErrorFunc`. -/
theorem gammaErrorFunc_def {M : ℕ} (c lam : Fin M → ℂ) (x : ℝ) :
    gammaErrorFunc c lam x =
      2 * (x : ℂ) ^ 2 * ((gammaBarnesKernel x : ℂ) - expSum c lam x) := by
  rfl

/-- Weighted differential error function
$\eta_2(x) = 6 x (f(x) - \phi(x)) + 2 x^2 (f'(x) - \phi'(x))$ controlling the uniform error of
`logBarnesGApprox` on $\mathrm{Re}(z) \ge 3 / 2$. -/
noncomputable def barnesErrorFunc {M : ℕ} (c lam : Fin M → ℂ) (x : ℝ) : ℂ :=
  6 * (x : ℂ) * ((gammaBarnesKernel x : ℂ) - expSum c lam x) +
    2 * (x : ℂ) ^ 2 * (Complex.ofReal (deriv gammaBarnesKernel x) - deriv (expSum c lam) x)

/-- Definitional unfolding of `LaplaceTransform.barnesErrorFunc`. -/
theorem barnesErrorFunc_def {M : ℕ} (c lam : Fin M → ℂ) (x : ℝ) :
    barnesErrorFunc c lam x =
      6 * (x : ℂ) * ((gammaBarnesKernel x : ℂ) - expSum c lam x) +
        2 * (x : ℂ) ^ 2 *
          (Complex.ofReal (deriv gammaBarnesKernel x) - deriv (expSum c lam) x) := by
  rfl

private lemma deriv_weightedExpSumLaplace_of_mul_bound {M : ℕ} {c lam : Fin M → ℂ} {B : ℝ}
    (hB : ∀ x : ℝ, 0 ≤ x → ‖(x : ℂ) * expSum c lam x‖ ≤ B) {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ)) * (x : ℂ) ^ 2 * expSum c lam x)
        (Set.Ioi 0) volume ∧
      deriv (weightedExpSumLaplace c lam) w =
        -∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w * (x : ℂ)) * (x : ℂ) ^ 2 * expSum c lam x := by
  let ψ : ℝ → ℂ := fun x ↦ (x : ℂ) * expSum c lam x
  have hψ_cont : Continuous ψ := Complex.continuous_ofReal.fun_mul (continuous_expSum c lam)
  obtain ⟨hint, hderiv⟩ := hasDerivAt_integral_cexp_neg_mul_of_bound hψ_cont hB hw
  have hfun1 : (fun u : ℂ ↦ ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-u * (x : ℂ)) * ψ x) =
      weightedExpSumLaplace c lam := by
    ext u; rw [weightedExpSumLaplace_def]; simp_rw [ψ, mul_assoc]
  have hfun2 : (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ)) * ((x : ℂ) * ψ x)) =
      fun x : ℝ ↦ Complex.exp (-w * (x : ℂ)) * (x : ℂ) ^ 2 * expSum c lam x := by
    ext x; dsimp only [ψ]; ring
  rw [hfun1, hfun2] at hderiv; rw [hfun2] at hint
  exact ⟨hint, hderiv.deriv⟩

private lemma norm_mul_sub_expSum_le_of_norm_barnesErrorFunc_le {M : ℕ} {c lam : Fin M → ℂ}
    {ε₂ : ℝ} (hε₂ : ∀ x : ℝ, 0 ≤ x → ‖barnesErrorFunc c lam x‖ ≤ ε₂) :
    0 ≤ ε₂ ∧
      (∀ x : ℝ, 0 ≤ x →
        ‖(x : ℂ) * ((gammaBarnesKernel x : ℂ) - expSum c lam x)‖ ≤ ε₂ / 2) ∧
      (∀ x : ℝ, 0 ≤ x →
        ‖(x : ℂ) ^ 2 * ((gammaBarnesKernel x : ℂ) - expSum c lam x)‖ ≤ (ε₂ / 2) * x) := by
  have hε₂_nn : 0 ≤ ε₂ := (norm_nonneg _).trans (hε₂ 0 le_rfl)
  let g : ℝ → ℂ := fun t ↦ (gammaBarnesKernel t : ℂ) - expSum c lam t
  let H : ℝ → ℂ := fun t ↦ 2 * (t : ℂ) ^ 3 * g t
  have hH_deriv : ∀ t : ℝ, HasDerivAt H ((t : ℂ) * barnesErrorFunc c lam t) t := fun t ↦ by
    have hpow : HasDerivAt (fun u : ℝ ↦ 2 * (u : ℂ) ^ 3) (6 * (t : ℂ) ^ 2) t := by
      refine (((Complex.ofRealCLM.hasDerivAt (x := t)).fun_pow 3).const_mul (2 : ℂ)).congr_deriv ?_
      simp; ring
    have hgf : HasDerivAt (fun u : ℝ ↦ (gammaBarnesKernel u : ℂ))
        (Complex.ofReal (deriv gammaBarnesKernel t)) t :=
      ((contDiff_gammaBarnesKernel.differentiable (by simp)) t).hasDerivAt.ofReal_comp
    have hg : HasDerivAt g
        (Complex.ofReal (deriv gammaBarnesKernel t) - deriv (expSum c lam) t) t :=
      hgf.fun_sub (differentiable_expSum c lam t).hasDerivAt
    exact (hpow.mul hg).congr_deriv (by rw [barnesErrorFunc_def]; dsimp only [g]; ring)
  have hH_le : ∀ x : ℝ, 0 ≤ x → ‖H x‖ ≤ ε₂ * x ^ 2 := fun x hx ↦ by
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t _ ↦ (hH_deriv t).hasDerivWithinAt)
      (fun t ⟨ht0, htx⟩ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0, mul_comm]
        exact mul_le_mul (hε₂ t ht0) htx.le ht0 hε₂_nn)
      x (right_mem_Icc.mpr hx)
    simpa [H, mul_comm, mul_left_comm, sq] using hmvt
  refine ⟨hε₂_nn, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [Complex.ofReal_zero, zero_mul, norm_zero]; positivity
    · have h := hH_le x hx
      dsimp only [H, g] at h
      rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hx] at h
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx]
      have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx_pos
      nlinarith
  · rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp
    · have h := hH_le x hx
      dsimp only [H, g] at h
      rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hx] at h
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx]
      exact le_of_mul_le_mul_left (a := 2 * x) (by linarith) (by positivity)

/-- Integral derivative identity for `weightedExpSumLaplace c lam` on $\mathrm{Re}(w) > 0$ under
uniform boundedness of `gammaErrorFunc c lam` on $[0, \infty)$ (requiring no pole hypotheses on
individual exponents $\lambda_j$). -/
theorem deriv_weightedExpSumLaplace_of_norm_gammaErrorFunc_le {M : ℕ} {c lam : Fin M → ℂ}
    {ε₁ : ℝ} (hε₁ : ∀ x : ℝ, 0 ≤ x → ‖gammaErrorFunc c lam x‖ ≤ ε₁) {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ)) * (x : ℂ) ^ 2 * expSum c lam x)
        (Set.Ioi 0) volume ∧
      deriv (weightedExpSumLaplace c lam) w =
        -∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w * (x : ℂ)) * (x : ℂ) ^ 2 * expSum c lam x := by
  obtain ⟨A₀, hA₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
    (Complex.continuous_ofReal.fun_mul (continuous_expSum c lam)).continuousOn
  refine deriv_weightedExpSumLaplace_of_mul_bound (B := max A₀ (2 / 720 + ε₁ / 2))
    (fun x hx ↦ ?_) hw
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (hA₀ x ⟨hx, hx1⟩).trans (le_max_left _ _)
  · refine (?_ : ‖(x : ℂ) * expSum c lam x‖ ≤ 2 / 720 + ε₁ / 2).trans (le_max_right _ _)
    have herr := hε₁ x hx
    rw [gammaErrorFunc_def, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hx] at herr
    have hpow_exp : x ^ 2 * Real.exp (-x) ≤ 2 := by
      have hp := Real.pow_div_factorial_le_exp x hx 2
      rw [Nat.factorial_two, Nat.cast_ofNat] at hp
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]; linarith
    have hf_sq : x ^ 2 * |gammaBarnesKernel x| ≤ 2 / 720 := by
      calc x ^ 2 * |gammaBarnesKernel x|
          ≤ x ^ 2 * ((1 / 720 : ℝ) * Real.exp (-x)) :=
            mul_le_mul_of_nonneg_left (abs_gammaBarnesKernel_le x) (sq_nonneg x)
        _ ≤ 2 / 720 := by linarith
    have htri : ‖expSum c lam x‖ ≤ |gammaBarnesKernel x| +
        ‖(gammaBarnesKernel x : ℂ) - expSum c lam x‖ := by
      simpa [sub_sub_cancel, Complex.norm_real] using
        norm_sub_le (gammaBarnesKernel x : ℂ) ((gammaBarnesKernel x : ℂ) - expSum c lam x)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx]
    have hmul_tri := mul_le_mul_of_nonneg_left htri (sq_nonneg x)
    have hle_sq : x * ‖expSum c lam x‖ ≤ x ^ 2 * ‖expSum c lam x‖ :=
      mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
    linarith

/-- Integral derivative identity for `weightedExpSumLaplace c lam` on $\mathrm{Re}(w) > 0$ under
uniform boundedness of `barnesErrorFunc c lam` on $[0, \infty)$ (requiring no pole hypotheses on
individual exponents $\lambda_j$). -/
theorem deriv_weightedExpSumLaplace_of_norm_barnesErrorFunc_le {M : ℕ} {c lam : Fin M → ℂ}
    {ε₂ : ℝ} (hε₂ : ∀ x : ℝ, 0 ≤ x → ‖barnesErrorFunc c lam x‖ ≤ ε₂) {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ)) * (x : ℂ) ^ 2 * expSum c lam x)
        (Set.Ioi 0) volume ∧
      deriv (weightedExpSumLaplace c lam) w =
        -∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w * (x : ℂ)) * (x : ℂ) ^ 2 * expSum c lam x := by
  obtain ⟨_, hmul_le, _⟩ := norm_mul_sub_expSum_le_of_norm_barnesErrorFunc_le hε₂
  refine deriv_weightedExpSumLaplace_of_mul_bound (B := 1 / 720 + ε₂ / 2) (fun x hx ↦ ?_) hw
  have hx_exp : x * Real.exp (-x) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos x)]
    linarith [Real.add_one_le_exp x]
  have hf_x : ‖(x : ℂ) * (gammaBarnesKernel x : ℂ)‖ ≤ 1 / 720 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx, Complex.norm_real, Real.norm_eq_abs]
    calc x * |gammaBarnesKernel x|
        ≤ x * ((1 / 720 : ℝ) * Real.exp (-x)) :=
          mul_le_mul_of_nonneg_left (abs_gammaBarnesKernel_le x) hx
      _ ≤ 1 / 720 := by linarith
  have htri : ‖(x : ℂ) * expSum c lam x‖ ≤ ‖(x : ℂ) * (gammaBarnesKernel x : ℂ)‖ +
      ‖(x : ℂ) * ((gammaBarnesKernel x : ℂ) - expSum c lam x)‖ := by
    rw [show (x : ℂ) * expSum c lam x = (x : ℂ) * (gammaBarnesKernel x : ℂ) -
        (x : ℂ) * ((gammaBarnesKernel x : ℂ) - expSum c lam x) by ring]
    exact norm_sub_le _ _
  exact htri.trans (add_le_add hf_x (hmul_le x hx))

end ApproximationsAndErrors

/-! ### 2. Integration by Parts, Uniform Half-Plane Error Bounds, and Non-Vacuity Witness -/

section HalfPlaneErrorBounds

private lemma continuous_barnesErrorFunc {M : ℕ} (c lam : Fin M → ℂ) :
    Continuous (barnesErrorFunc c lam) := by
  have hcd : Continuous (deriv gammaBarnesKernel) :=
    contDiff_gammaBarnesKernel.continuous_deriv (by simp)
  have hce : Continuous (deriv (expSum c lam)) :=
    (contDiff_expSum c lam (n := ∞)).continuous_deriv (by simp)
  rw [funext (barnesErrorFunc_def c lam)]
  exact ((continuous_const.mul Complex.continuous_ofReal).mul
    ((Complex.continuous_ofReal.comp contDiff_gammaBarnesKernel.continuous).sub
      (continuous_expSum c lam))).add
    ((continuous_const.mul (Complex.continuous_ofReal.pow 2)).mul
      ((Complex.continuous_ofReal.comp hcd).sub hce))

private lemma norm_half_integral_cexp_mul_le {η : ℝ → ℂ} (hη_cont : Continuous η) {ε : ℝ}
    (hε : ∀ x : ℝ, 0 ≤ x → ‖η x‖ ≤ ε) {w : ℂ} (hw : 1 / 2 ≤ w.re) :
    ‖(1 / 2 : ℂ) * ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w * (x : ℂ)) * η x‖ ≤ ε := by
  have hε_nn : 0 ≤ ε := (norm_nonneg _).trans (hε 0 le_rfl)
  have hw_pos : 0 < w.re := by linarith
  have hint : IntegrableOn (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ)) * η x) (Set.Ioi 0) volume := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hw_pos) 0).const_mul ε).mono'
      ((Complex.continuous_exp.comp (continuous_const.mul
        Complex.continuous_ofReal)).mul hη_cont).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, mul_comm]
    exact mul_le_mul_of_nonneg_right (hε x hx.le) (Real.exp_pos _).le
  rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  calc (1 / 2 : ℝ) * ‖∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w * (x : ℂ)) * η x‖
      ≤ (1 / 2 : ℝ) * ∫ x in Set.Ioi (0 : ℝ), ε * Real.exp (-w.re * x) := by
        refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
          (integral_mono_ae hint.norm
            ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hw_pos) 0).const_mul ε) ?_)) (by norm_num)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
        rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, mul_comm]
        exact mul_le_mul_of_nonneg_right (hε x hx.le) (Real.exp_pos _).le
    _ = (1 / 2 : ℝ) * (ε / w.re) := by
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hw_pos) 0]; simp; ring
    _ ≤ (1 / 2 : ℝ) * (ε / (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hε_nn (by norm_num) hw) (by norm_num)
    _ = ε := by ring

/-- Integration-by-parts remainder identity on $\mathrm{Re}(z) > 1$: when `barnesErrorFunc c lam`
is bounded on $[0, \infty)$,
`Complex.logBarnesG z - logBarnesGApprox c lam z =
  (1 / 2) * ∫_{x > 0} exp (-(z - 1) * x) * barnesErrorFunc c lam x`. -/
theorem logBarnesG_sub_logBarnesGApprox_eq_half_integral_barnesErrorFunc
    {M : ℕ} {c lam : Fin M → ℂ} {ε₂ : ℝ}
    (hε₂ : ∀ x : ℝ, 0 ≤ x → ‖barnesErrorFunc c lam x‖ ≤ ε₂) {z : ℂ} (hz : 1 < z.re) :
    Complex.logBarnesG z - logBarnesGApprox c lam z =
      (1 / 2 : ℂ) * ∫ x in Set.Ioi (0 : ℝ),
        Complex.exp (-(z - 1) * (x : ℂ)) * barnesErrorFunc c lam x := by
  let w : ℂ := z - 1
  have hw : 0 < w.re := by dsimp [w]; simp; linarith
  have hz_pos : 0 < z.re := by linarith
  obtain ⟨_, hmul_le, hsq_le⟩ := norm_mul_sub_expSum_le_of_norm_barnesErrorFunc_le hε₂
  obtain ⟨hint_phi2, hderiv_phi⟩ := deriv_weightedExpSumLaplace_of_norm_barnesErrorFunc_le hε₂ hw
  have hint_phi1 : IntegrableOn
      (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ)) * (x : ℂ) * expSum c lam x) (Set.Ioi 0) volume := by
    have htri_bdd : ∀ x : ℝ, 0 ≤ x → ‖(x : ℂ) * expSum c lam x‖ ≤ 1 / 720 + ε₂ / 2 := fun x hx ↦ by
      have hx_exp : x * Real.exp (-x) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos x)]
        linarith [Real.add_one_le_exp x]
      have hf_x : ‖(x : ℂ) * (gammaBarnesKernel x : ℂ)‖ ≤ 1 / 720 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx, Complex.norm_real,
          Real.norm_eq_abs]
        calc x * |gammaBarnesKernel x|
            ≤ x * ((1 / 720 : ℝ) * Real.exp (-x)) :=
              mul_le_mul_of_nonneg_left (abs_gammaBarnesKernel_le x) hx
          _ ≤ 1 / 720 := by linarith
      rw [show (x : ℂ) * expSum c lam x = (x : ℂ) * (gammaBarnesKernel x : ℂ) -
          (x : ℂ) * ((gammaBarnesKernel x : ℂ) - expSum c lam x) by ring]
      exact (norm_sub_le _ _).trans (add_le_add hf_x (hmul_le x hx))
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hw) 0).const_mul
      (1 / 720 + ε₂ / 2)).mono'
      (((Complex.continuous_exp.comp (continuous_const.mul
        Complex.continuous_ofReal)).mul Complex.continuous_ofReal).mul
        (continuous_expSum c lam)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [mul_assoc, norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, mul_comm]
    exact mul_le_mul_of_nonneg_right (htri_bdd x hx.le) (Real.exp_pos _).le
  let g : ℝ → ℂ := fun x ↦ (gammaBarnesKernel x : ℂ) - expSum c lam x
  have hint_f1 := integrableOn_mul_gammaBarnesKernel_cexp_Ioi hz_pos
  have hint_f2 := integrableOn_sq_mul_gammaBarnesKernel_cexp_Ioi hz_pos
  have hint_comb_g : IntegrableOn
      (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ)) * ((x : ℂ) * g x + w * (x : ℂ) ^ 2 * g x))
      (Set.Ioi 0) volume := by
    have h1 : IntegrableOn (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ)) * (x : ℂ) * g x)
        (Set.Ioi 0) volume :=
      (hint_f1.sub hint_phi1).congr_fun (fun x _ ↦ by dsimp [w, g]; ring) measurableSet_Ioi
    have h2 : IntegrableOn (fun x : ℝ ↦ w * (Complex.exp (-w * (x : ℂ)) * (x : ℂ) ^ 2 * g x))
        (Set.Ioi 0) volume :=
      ((hint_f2.sub hint_phi2).congr_fun (fun x _ ↦ by dsimp [w, g]; ring)
        measurableSet_Ioi).const_mul w
    exact (h1.add h2).congr_fun (fun x _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hdiff_eq : Complex.logBarnesG z - logBarnesGApprox c lam z =
      ∫ x in Set.Ioi (0 : ℝ),
        Complex.exp (-w * (x : ℂ)) * ((x : ℂ) * g x + w * (x : ℂ) ^ 2 * g x) := by
    rw [logBarnesG_eq_asymptotic_add_integral_gammaBarnesKernel hz_pos, logBarnesGApprox_def]
    have hw_def : z - 1 = w := rfl
    rw [hw_def, hderiv_phi, weightedExpSumLaplace_def]
    have hf_comb : IntegrableOn (fun x : ℝ ↦
        Complex.exp (-w * (x : ℂ)) *
          ((x : ℂ) * (gammaBarnesKernel x : ℂ) + w * (x : ℂ) ^ 2 * (gammaBarnesKernel x : ℂ)))
        (Set.Ioi 0) volume :=
      (hint_f1.add (hint_f2.const_mul w)).congr_fun
        (fun x _ ↦ by dsimp only [Pi.add_apply, w]; ring) measurableSet_Ioi
    have hdiff_int : IntegrableOn (fun x : ℝ ↦
        Complex.exp (-w * (x : ℂ)) *
          ((x : ℂ) * (gammaBarnesKernel x : ℂ) + w * (x : ℂ) ^ 2 * (gammaBarnesKernel x : ℂ)) -
        Complex.exp (-w * (x : ℂ)) * (x : ℂ) * expSum c lam x) (Set.Ioi 0) volume :=
      hf_comb.sub hint_phi1
    have h1 : (∫ x in Set.Ioi (0 : ℝ),
        Complex.exp (-w * (x : ℂ)) *
          ((x : ℂ) * (gammaBarnesKernel x : ℂ) + w * (x : ℂ) ^ 2 * (gammaBarnesKernel x : ℂ))) -
        (∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w * (x : ℂ)) * (x : ℂ) * expSum c lam x) -
        w * (∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w * (x : ℂ)) * (x : ℂ) ^ 2 * expSum c lam x) =
        ∫ x in Set.Ioi (0 : ℝ),
          Complex.exp (-w * (x : ℂ)) * ((x : ℂ) * g x + w * (x : ℂ) ^ 2 * g x) := by
      rw [← integral_const_mul, ← integral_sub hf_comb hint_phi1,
        ← integral_sub hdiff_int (hint_phi2.const_mul w)]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by dsimp only [g]; ring
    dsimp only [w] at h1 ⊢
    linear_combination h1
  have hint_eta2 : IntegrableOn
      (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ)) * barnesErrorFunc c lam x) (Set.Ioi 0) volume := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hw) 0).const_mul ε₂).mono'
      ((Complex.continuous_exp.comp (continuous_const.mul
        Complex.continuous_ofReal)).mul (continuous_barnesErrorFunc c lam)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, mul_comm]
    exact mul_le_mul_of_nonneg_right (hε₂ x hx.le) (Real.exp_pos _).le
  let U : ℝ → ℂ := fun x ↦ -(Complex.exp (-w * (x : ℂ)) * ((x : ℂ) ^ 2 * g x))
  let U' : ℝ → ℂ := fun x ↦
    Complex.exp (-w * (x : ℂ)) * ((x : ℂ) * g x + w * (x : ℂ) ^ 2 * g x) -
      (1 / 2 : ℂ) * (Complex.exp (-w * (x : ℂ)) * barnesErrorFunc c lam x)
  have hU_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt U (U' x) x := fun x _ ↦ by
    have hexp_d : HasDerivAt (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)))
        (Complex.exp (-w * (x : ℂ)) * (-w)) x :=
      ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-w)).cexp.congr_deriv (by simp)
    have hpow_d : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (x : ℂ)) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).fun_pow 2
    have hgf : HasDerivAt (fun t : ℝ ↦ (gammaBarnesKernel t : ℂ))
        (Complex.ofReal (deriv gammaBarnesKernel x)) x :=
      ((contDiff_gammaBarnesKernel.differentiable (by simp)) x).hasDerivAt.ofReal_comp
    have hg_d : HasDerivAt g
        (Complex.ofReal (deriv gammaBarnesKernel x) - deriv (expSum c lam) x) x :=
      hgf.fun_sub (differentiable_expSum c lam x).hasDerivAt
    refine ((hexp_d.mul (hpow_d.mul hg_d)).fun_neg).congr_deriv ?_
    dsimp only [U', Pi.mul_apply]; rw [barnesErrorFunc_def]; dsimp only [g]; ring
  have hU_tend : Tendsto U atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun x : ℝ ↦ (ε₂ / 2) * (x * Real.exp (-(w.re * x)))) atTop (𝓝 0) := by
      have hcomp := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop hw)).const_mul ((ε₂ / 2) * w.re⁻¹)
      rw [mul_zero] at hcomp
      refine hcomp.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
      dsimp only [Function.comp_apply, id_eq]; rw [pow_one]; field_simp [hw.ne']
    refine squeeze_zero_norm' (a := fun x : ℝ ↦ (ε₂ / 2) * (x * Real.exp (-(w.re * x)))) ?_ hdom
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    dsimp only [U]
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_neg, norm_mul, Complex.norm_exp,
      Complex.re_mul_ofReal, Complex.neg_re, neg_mul]
    calc Real.exp (-(w.re * x)) * ‖(x : ℂ) ^ 2 * g x‖
        ≤ Real.exp (-(w.re * x)) * ((ε₂ / 2) * x) :=
          mul_le_mul_of_nonneg_left (hsq_le x hx) (Real.exp_pos _).le
      _ = (ε₂ / 2) * (x * Real.exp (-(w.re * x))) := by ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hU_deriv
    (hint_comb_g.sub (hint_eta2.const_mul (1 / 2 : ℂ))) hU_tend
  have hU0 : U 0 = 0 := by simp [U]
  rw [hU0, sub_zero] at hftc; dsimp only [U'] at hftc
  rw [integral_sub hint_comb_g (hint_eta2.const_mul (1 / 2 : ℂ)), integral_const_mul,
    sub_eq_zero] at hftc
  rw [hdiff_eq, hftc]

/-- **Uniform Half-Plane Approximation Bound for $\log \Gamma(z)$
(`[Kuznetsov 2022, Proposition 2]`, `\eqref{gamma_G_approximations}`).**
If $\|\eta_1(x)\| \le \epsilon_1$ for all $x \ge 0$, then for every $z \in \mathbb{C}$ with
$\mathrm{Re}(z) \ge 3 / 2$, $\|\log \Gamma(z) - \log \widehat{\Gamma}(z)\| \le \epsilon_1$. -/
theorem norm_logGamma_sub_logGammaApprox_le {M : ℕ} {c lam : Fin M → ℂ} {ε₁ : ℝ}
    (hε₁ : ∀ x : ℝ, 0 ≤ x → ‖gammaErrorFunc c lam x‖ ≤ ε₁) {z : ℂ} (hz : 3 / 2 ≤ z.re) :
    ‖TauCeti.logGamma z - logGammaApprox c lam z‖ ≤ ε₁ := by
  have hz_pos : 0 < z.re := by linarith
  have hw_half : 1 / 2 ≤ (z - 1).re := by simp; linarith
  obtain ⟨hint_phi, hderiv_phi⟩ := deriv_weightedExpSumLaplace_of_norm_gammaErrorFunc_le hε₁
    (by linarith)
  have hint_f := integrableOn_sq_mul_gammaBarnesKernel_cexp_Ioi hz_pos
  have hsub_eq : TauCeti.logGamma z - logGammaApprox c lam z =
      (1 / 2 : ℂ) * ∫ x in Set.Ioi (0 : ℝ),
        Complex.exp (-(z - 1) * (x : ℂ)) * gammaErrorFunc c lam x := by
    rw [logGamma_eq_stirling_add_integral_gammaBarnesKernel hz_pos, logGammaApprox_def, hderiv_phi]
    have hint_diff : (∫ x in Set.Ioi (0 : ℝ),
        Complex.exp (-(z - 1) * (x : ℂ)) * (x : ℂ) ^ 2 * (gammaBarnesKernel x : ℂ)) -
        (∫ x in Set.Ioi (0 : ℝ), Complex.exp (-(z - 1) * (x : ℂ)) * (x : ℂ) ^ 2 * expSum c lam x) =
        (1 / 2 : ℂ) * ∫ x in Set.Ioi (0 : ℝ),
          Complex.exp (-(z - 1) * (x : ℂ)) * gammaErrorFunc c lam x := by
      rw [← integral_sub hint_f hint_phi, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [gammaErrorFunc_def]; ring
    linear_combination hint_diff
  have hcont_eta1 : Continuous (gammaErrorFunc c lam) := by
    rw [funext (gammaErrorFunc_def c lam)]
    exact (continuous_const.mul (Complex.continuous_ofReal.pow 2)).mul
      ((Complex.continuous_ofReal.comp contDiff_gammaBarnesKernel.continuous).sub
        (continuous_expSum c lam))
  rw [hsub_eq]
  exact norm_half_integral_cexp_mul_le hcont_eta1 hε₁ hw_half

/-- Supremum-norm formulation of `norm_logGamma_sub_logGammaApprox_le` on $\mathrm{Re}(z) \ge 3/2$
with $\epsilon_1 = \sup \{\|\eta_1(x)\| : x \in [0, \infty)\}$. -/
theorem norm_logGamma_sub_logGammaApprox_le_sSup {M : ℕ} {c lam : Fin M → ℂ}
    (hbdd : BddAbove ((fun x : ℝ ↦ ‖gammaErrorFunc c lam x‖) '' Set.Ici 0))
    {z : ℂ} (hz : 3 / 2 ≤ z.re) :
    ‖TauCeti.logGamma z - logGammaApprox c lam z‖ ≤
      sSup ((fun x : ℝ ↦ ‖gammaErrorFunc c lam x‖) '' Set.Ici 0) :=
  norm_logGamma_sub_logGammaApprox_le (fun x hx ↦ le_csSup hbdd ⟨x, hx, rfl⟩) hz

/-- Subtype-range supremum-norm formulation of `norm_logGamma_sub_logGammaApprox_le`. -/
theorem norm_logGamma_sub_logGammaApprox_le_sSup_range {M : ℕ} {c lam : Fin M → ℂ}
    (hbdd : BddAbove (Set.range fun x : {x : ℝ // 0 ≤ x} ↦ ‖gammaErrorFunc c lam x.1‖))
    {z : ℂ} (hz : 3 / 2 ≤ z.re) :
    ‖TauCeti.logGamma z - logGammaApprox c lam z‖ ≤
      sSup (Set.range fun x : {x : ℝ // 0 ≤ x} ↦ ‖gammaErrorFunc c lam x.1‖) :=
  norm_logGamma_sub_logGammaApprox_le (fun x hx ↦ le_csSup hbdd ⟨⟨x, hx⟩, rfl⟩) hz

/-- **Uniform Half-Plane Approximation Bound for $\log G(z)$
(`[Kuznetsov 2022, Proposition 2]`, `\eqref{gamma_G_approximations}`).**
If $\|\eta_2(x)\| \le \epsilon_2$ for all $x \ge 0$, then for every $z \in \mathbb{C}$ with
$\mathrm{Re}(z) \ge 3 / 2$, $\|\log G(z) - \log \widehat{G}(z)\| \le \epsilon_2$. -/
theorem norm_logBarnesG_sub_logBarnesGApprox_le {M : ℕ} {c lam : Fin M → ℂ} {ε₂ : ℝ}
    (hε₂ : ∀ x : ℝ, 0 ≤ x → ‖barnesErrorFunc c lam x‖ ≤ ε₂) {z : ℂ} (hz : 3 / 2 ≤ z.re) :
    ‖Complex.logBarnesG z - logBarnesGApprox c lam z‖ ≤ ε₂ := by
  rw [logBarnesG_sub_logBarnesGApprox_eq_half_integral_barnesErrorFunc hε₂ (by linarith)]
  exact norm_half_integral_cexp_mul_le (continuous_barnesErrorFunc c lam) hε₂ (by simp; linarith)

/-- Supremum-norm formulation of `norm_logBarnesG_sub_logBarnesGApprox_le` on
$\mathrm{Re}(z) \ge 3 / 2$ with $\epsilon_2 = \sup \{\|\eta_2(x)\| : x \in [0, \infty)\}$. -/
theorem norm_logBarnesG_sub_logBarnesGApprox_le_sSup {M : ℕ} {c lam : Fin M → ℂ}
    (hbdd : BddAbove ((fun x : ℝ ↦ ‖barnesErrorFunc c lam x‖) '' Set.Ici 0))
    {z : ℂ} (hz : 3 / 2 ≤ z.re) :
    ‖Complex.logBarnesG z - logBarnesGApprox c lam z‖ ≤
      sSup ((fun x : ℝ ↦ ‖barnesErrorFunc c lam x‖) '' Set.Ici 0) :=
  norm_logBarnesG_sub_logBarnesGApprox_le (fun x hx ↦ le_csSup hbdd ⟨x, hx, rfl⟩) hz

/-- Subtype-range supremum-norm formulation of `norm_logBarnesG_sub_logBarnesGApprox_le`. -/
theorem norm_logBarnesG_sub_logBarnesGApprox_le_sSup_range {M : ℕ} {c lam : Fin M → ℂ}
    (hbdd : BddAbove (Set.range fun x : {x : ℝ // 0 ≤ x} ↦ ‖barnesErrorFunc c lam x.1‖))
    {z : ℂ} (hz : 3 / 2 ≤ z.re) :
    ‖Complex.logBarnesG z - logBarnesGApprox c lam z‖ ≤
      sSup (Set.range fun x : {x : ℝ // 0 ≤ x} ↦ ‖barnesErrorFunc c lam x.1‖) :=
  norm_logBarnesG_sub_logBarnesGApprox_le (fun x hx ↦ le_csSup hbdd ⟨⟨x, hx⟩, rfl⟩) hz

/-- **Concrete Non-Degenerate Exponential-Sum Witness (`M = 1`, `c = ![-(1/720)]`, `lam = ![1]`).**
The single-mode exponential sum $\phi(x) = -\frac{1}{720}\mathrm{e}^{-x}$ matches
`gammaBarnesKernel 0 = -1 / 720` at the origin and has bounded error functions $\eta_1, \eta_2$ on
$[0, \infty)$, witnessing joint inhabitation of all hypotheses of
`norm_logGamma_sub_logGammaApprox_le_sSup` and `norm_logBarnesG_sub_logBarnesGApprox_le_sSup`. -/
theorem bddAbove_gammaErrorFunc_and_barnesErrorFunc_single_mode :
    let c : Fin 1 → ℂ := ![-(1 / 720 : ℂ)]
    let lam : Fin 1 → ℂ := ![(1 : ℂ)]
    expSum c lam 0 = (gammaBarnesKernel 0 : ℂ) ∧
      BddAbove ((fun x : ℝ ↦ ‖gammaErrorFunc c lam x‖) '' Set.Ici 0) ∧
      BddAbove ((fun x : ℝ ↦ ‖barnesErrorFunc c lam x‖) '' Set.Ici 0) := by
  dsimp only
  let c : Fin 1 → ℂ := ![-(1 / 720 : ℂ)]
  let lam : Fin 1 → ℂ := ![(1 : ℂ)]
  have h0 : expSum c lam 0 = (gammaBarnesKernel 0 : ℂ) := by
    simp [expSum_def, c, gammaBarnesKernel_zero]
  have hpow1 : ∀ x : ℝ, x * Real.exp (-x) ≤ 1 := fun x ↦ by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos x)]
    linarith [Real.add_one_le_exp x]
  have hpow2 : ∀ x : ℝ, 0 ≤ x → x ^ 2 * Real.exp (-x) ≤ 2 := fun x hx ↦ by
    have hp := Real.pow_div_factorial_le_exp x hx 2
    rw [Nat.factorial_two, Nat.cast_ofNat] at hp
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]; linarith
  have hexp_norm : ∀ x : ℝ, ‖expSum c lam x‖ ≤ (1 / 720 : ℝ) * Real.exp (-x) := fun x ↦ by
    rw [expSum_def, Fin.sum_univ_one]
    simp only [c, lam, Matrix.cons_val_zero, neg_one_mul, norm_mul, Complex.norm_exp,
      Complex.neg_re, Complex.ofReal_re]
    norm_num
  have hderiv_norm : ∀ x : ℝ, ‖deriv (expSum c lam) x‖ ≤ (1 / 720 : ℝ) * Real.exp (-x) := fun x ↦ by
    rw [deriv_expSum, Fin.sum_univ_one]
    simp only [c, lam, Matrix.cons_val_zero, mul_one, neg_neg, neg_one_mul, norm_mul,
      Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    norm_num
  obtain ⟨K, hK_nn, hK⟩ := exists_abs_deriv_gammaBarnesKernel_le
  refine ⟨h0, ⟨1 / 90, ?_⟩, ⟨1 / 60 + 4 * (K + 1 / 720), ?_⟩⟩
  · rintro _ ⟨x, (hx : 0 ≤ x), rfl⟩
    dsimp only
    rw [gammaErrorFunc_def, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hx]
    have hdiff : ‖(gammaBarnesKernel x : ℂ) - expSum c lam x‖ ≤ (2 / 720 : ℝ) * Real.exp (-x) := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [abs_gammaBarnesKernel_le x, hexp_norm x]
    calc 2 * x ^ 2 * ‖(gammaBarnesKernel x : ℂ) - expSum c lam x‖
        ≤ 2 * x ^ 2 * ((2 / 720 : ℝ) * Real.exp (-x)) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ ≤ (4 / 720 : ℝ) * 2 := by nlinarith [hpow2 x hx]
      _ = 1 / 90 := by norm_num
  · rintro _ ⟨x, (hx : 0 ≤ x), rfl⟩
    dsimp only
    rw [barnesErrorFunc_def]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul, show ‖(6 : ℂ)‖ = 6 by norm_num, Complex.norm_real,
        Real.norm_of_nonneg hx]
      have hdiff : ‖(gammaBarnesKernel x : ℂ) - expSum c lam x‖ ≤
          (2 / 720 : ℝ) * Real.exp (-x) := by
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs]
        linarith [abs_gammaBarnesKernel_le x, hexp_norm x]
      calc 6 * x * ‖(gammaBarnesKernel x : ℂ) - expSum c lam x‖
          ≤ 6 * x * ((2 / 720 : ℝ) * Real.exp (-x)) :=
            mul_le_mul_of_nonneg_left hdiff (by positivity)
        _ ≤ 1 / 60 := by nlinarith [hpow1 x]
    · rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hx]
      have hdiff' : ‖Complex.ofReal (deriv gammaBarnesKernel x) - deriv (expSum c lam) x‖ ≤
          (K + 1 / 720) * Real.exp (-x) := by
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs]
        linarith [hK x, hderiv_norm x]
      calc 2 * x ^ 2 * ‖Complex.ofReal (deriv gammaBarnesKernel x) - deriv (expSum c lam) x‖
          ≤ 2 * x ^ 2 * ((K + 1 / 720) * Real.exp (-x)) :=
            mul_le_mul_of_nonneg_left hdiff' (by positivity)
        _ ≤ 4 * (K + 1 / 720) := by nlinarith [hpow2 x hx, hK_nn]

end HalfPlaneErrorBounds

end LaplaceTransform

end Papers.arxiv_2508_19095
