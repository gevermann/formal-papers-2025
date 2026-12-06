module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Faruk Saz, Siheng Xiong, Faramarz
   Fekri, "DISCD: Distributed Lossy Semantic Communication for Logical Deduction of Hypothesis",
   arXiv:2502.05744 (v1), https://arxiv.org/abs/2502.05744. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05744.Convergence
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additional Counterexamples for Section III.D (Theorem 3, eqs. (16)–(19))

This module supplements `Papers.arxiv_2502_05744.Convergence` with compiling counterexamples
showing why the two structural restrictions in Theorem 3
(`exactPosteriorErrorOdds_gammaPrior_le_pacBoundMax_real`) are mathematically necessary:

* `errata_thm3_fractional_alpha_gammaPrior_counterexample`: for fractional $0 < \alpha < 1$
  (specifically $\alpha = 1/2$), both the eq. (16) Gamma prior width-ratio bound and Theorem 3
  (eq. (19)) fail.
* `errata_thm3_finite_lambda_counterexample`: for finite prior strength $\lambda(w) = w$
  ($\lambda_0 = 1$) in eq. (17), Theorem 3 (eq. (19)) fails even for $\alpha = 1$, showing why the
  $\lambda \to \infty$ limit `uniformSamplingLikelihood` is necessary.
-/

public section

namespace Papers.arxiv_2502_05744

/-- Counterexample showing that for fractional prior parameter $\alpha = 1 / 2 \in (0, 1)$,
both the eq. (16) Gamma prior width-ratio bound and Theorem 3 (eq. (19)) literally fail:
at $K = 2, c = 1, \alpha = 1/2, l = 1$,
$\frac{P(C^2)}{P(C^1)} = \frac{\pi}{2} > \sqrt{2} = (1/2)^{-1/2}$ and
$\epsilon' = \frac{\pi}{4} > \frac{1}{\sqrt{2}} = \mathrm{pacBoundMax}(2, 1, 1/2)$. -/
theorem errata_thm3_fractional_alpha_gammaPrior_counterexample :
    ((1 : ℝ) / ((1 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) <
        constituentGammaPrior (1 / 2) 2 (1 + 1) / constituentGammaPrior (1 / 2) 2 1 ∧
      pacBoundMax 2 1 (1 / 2) <
        errorOddsTransform
          (1 - minimalConstituentPosterior
            (constituentGammaPrior (1 / 2) 2) (uniformSamplingLikelihood 1) 2 1) := by
  have hden : constituentGammaPriorDenom (1 / 2 : ℝ) 2 ≠ 0 :=
    ne_of_gt (constituentGammaPriorDenom_pos (by norm_num) (by decide))
  have hw1 : constituentGammaWeight (1 / 2 : ℝ) 2 1 = 1 / Real.sqrt Real.pi := by
    rw [constituentGammaWeight_def]; norm_num [Real.Gamma_one_half_eq]
  have hw2 : constituentGammaWeight (1 / 2 : ℝ) 2 2 = Real.sqrt Real.pi / 2 := by
    rw [constituentGammaWeight_def]
    rw [show ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 1 by norm_num, Real.Gamma_one, div_one,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  have hpr : constituentGammaPrior (1 / 2 : ℝ) 2 2 / constituentGammaPrior (1 / 2 : ℝ) 2 1 =
      Real.pi / 2 := by
    rw [constituentGammaPrior_def, constituentGammaPrior_def]
    rw [div_div_div_cancel_right₀ hden, hw1, hw2]
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    field_simp; linarith
  have hpow : ((1 : ℝ) / ((1 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 := by
    rw [show (1 : ℝ) / ((1 : ℝ) + 1) = (2 : ℝ)⁻¹ by norm_num, Real.rpow_neg (by norm_num),
      Real.inv_rpow (by norm_num), inv_inv, Real.sqrt_eq_rpow]
  have hsqrt_lt : Real.sqrt 2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hpi := Real.pi_gt_three
  refine ⟨by push_cast; rw [hpr, hpow]; linarith, ?_⟩
  have hprior_nn := constituentGammaPrior_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (by decide : 1 ≤ 2)
  have hlik_nn : ∀ w, 0 ≤ uniformSamplingLikelihood 1 w := fun w ↦ by
    rw [uniformSamplingLikelihood_def]
    exact Real.rpow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg w)) 1
  have hprior_c : 0 < constituentGammaPrior (1 / 2 : ℝ) 2 1 :=
    constituentGammaPrior_pos (by norm_num) (by decide) (by decide)
  have hlik_c : 0 < uniformSamplingLikelihood 1 1 := by
    rw [uniformSamplingLikelihood_def]; norm_num
  rw [errorOddsTransform_one_sub_minimalConstituentPosterior (by decide)
    hprior_nn hlik_nn hprior_c hlik_c]
  have hodds : posteriorErrorOdds (constituentGammaPrior (1 / 2) 2)
      (uniformSamplingLikelihood 1) 2 1 = Real.pi / 4 := by
    rw [posteriorErrorOdds_def]
    rw [show Finset.Icc 1 (2 - 1) = ({1} : Finset ℕ) by decide, Finset.sum_singleton]
    have hlik_r : uniformSamplingLikelihood 1 2 / uniformSamplingLikelihood 1 1 = 1 / 2 := by
      rw [uniformSamplingLikelihood_def, uniformSamplingLikelihood_def]; norm_num
    rw [mul_div_mul_comm, hpr, hlik_r]; simp; ring
  have hpac0 : pacBoundSum 2 0 1 (1 / 2) = 0 := by
    rw [pacBoundSum_def]
    rw [show Finset.Icc 1 (2 - 0) = ({1, 2} : Finset ℕ) by decide]
    norm_num
  have hpac1 : pacBoundSum 2 1 1 (1 / 2) = (Real.sqrt 2)⁻¹ := by
    rw [pacBoundSum_def]
    rw [show Finset.Icc 1 (2 - 1) = ({1} : Finset ℕ) by decide, Finset.sum_singleton]
    norm_num [← Real.sqrt_eq_rpow, Real.sqrt_inv]
  have hmax : pacBoundMax 2 1 (1 / 2) = (Real.sqrt 2)⁻¹ := by
    rw [pacBoundMax_def]
    simp only [Nat.zero_lt_two, ↓reduceDIte, show Finset.range 2 = ({0, 1} : Finset ℕ) by decide]
    rw [Finset.sup'_insert (H := Finset.singleton_nonempty 1), Finset.sup'_singleton,
      hpac0, hpac1, max_eq_right (by positivity)]
  have h43_lt : (4 / 3 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hinv_lt : (Real.sqrt 2)⁻¹ < 3 / 4 := by
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
    linarith
  rw [hodds, hmax]; linarith

/-- Counterexample showing that for finite prior strength $\lambda(w) = w$ ($\lambda_0 = 1$) in
eq. (17) `constituentGammaLikelihood`, Theorem 3 (eq. (19)) literally fails even at
$K = 2, c = 1, \alpha = 1, l = 2$: the exact posterior error odds equal $2 / 3 > 1 / 2 =
\mathrm{pacBoundMax}(2, 2, 1)$, demonstrating why the $\lambda \to \infty$ uniform-sampling limit
is mathematically necessary for eq. (19). -/
theorem errata_thm3_finite_lambda_counterexample :
    pacBoundMax 2 2 1 <
      errorOddsTransform
        (1 - minimalConstituentPosterior
          (constituentGammaPrior 1 2)
          (constituentGammaLikelihood (fun w ↦ (w : ℝ)) 1 (fun _ ↦ 2)) 2 1) := by
  let lCounts : Fin 1 → ℕ := fun _ ↦ 2
  have hpac0 : pacBoundSum 2 0 2 1 = 0 := by
    rw [pacBoundSum_def, show Finset.Icc 1 (2 - 0) = ({1, 2} : Finset ℕ) by decide]; norm_num
  have hpac1 : pacBoundSum 2 1 2 1 = 1 / 2 := by
    rw [pacBoundSum_def, show Finset.Icc 1 (2 - 1) = ({1} : Finset ℕ) by decide]; norm_num
  have hmax : pacBoundMax 2 2 1 = 1 / 2 := by
    rw [pacBoundMax_def]
    simp only [Nat.zero_lt_two, ↓reduceDIte, show Finset.range 2 = ({0, 1} : Finset ℕ) by decide]
    rw [Finset.sup'_insert (H := Finset.singleton_nonempty 1), Finset.sup'_singleton,
      hpac0, hpac1]; norm_num
  have hprior_nn := constituentGammaPrior_nonneg (by norm_num : (0 : ℝ) ≤ 1) (by decide : 1 ≤ 2)
  have hlik_nn : ∀ w, 0 ≤ constituentGammaLikelihood (fun w ↦ (w : ℝ)) 1 lCounts w := fun w ↦ by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · rw [constituentGammaLikelihood_def]; simp [Real.Gamma_zero]
    · exact (constituentGammaLikelihood_pos lCounts hw (by positivity)).le
  have hprior_c : 0 < constituentGammaPrior (1 : ℝ) 2 1 :=
    constituentGammaPrior_pos (by norm_num) (by decide) (by decide)
  have hlik_c : 0 < constituentGammaLikelihood (fun w ↦ (w : ℝ)) 1 lCounts 1 :=
    constituentGammaLikelihood_pos lCounts (by decide) (by norm_num)
  rw [errorOddsTransform_one_sub_minimalConstituentPosterior (by decide)
    hprior_nn hlik_nn hprior_c hlik_c, hmax]
  have hden : constituentGammaPriorDenom (1 : ℝ) 2 ≠ 0 :=
    ne_of_gt (constituentGammaPriorDenom_pos (by norm_num) (by decide))
  have hpr : constituentGammaPrior 1 2 2 / constituentGammaPrior 1 2 1 = 2 := by
    rw [constituentGammaPrior_def, constituentGammaPrior_def, div_div_div_cancel_right₀ hden,
      constituentGammaWeight_one_alpha (by decide) (by decide),
      constituentGammaWeight_one_alpha (by decide) (by decide)]
    norm_num
  have hlik_r : constituentGammaLikelihood (fun w ↦ (w : ℝ)) 1 lCounts 2 /
      constituentGammaLikelihood (fun w ↦ (w : ℝ)) 1 lCounts 1 = 1 / 3 := by
    have h := constituentGammaLikelihood_ratio_linear_eq lCounts (i := 1) (lam₀ := 1)
      (by decide) (by norm_num)
    simp only [one_mul, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      lCounts] at h
    rw [h, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  rw [posteriorErrorOdds_def, show Finset.Icc 1 (2 - 1) = ({1} : Finset ℕ) by decide,
    Finset.sum_singleton, mul_div_mul_comm, hpr, hlik_r]
  norm_num

end Papers.arxiv_2502_05744
