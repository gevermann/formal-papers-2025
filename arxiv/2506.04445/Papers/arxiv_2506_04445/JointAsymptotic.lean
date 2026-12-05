module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Jaenada, Juan Manuel Millán, Leandro
   Pardo, "Robust Estimation in Step-Stress Experiments under Exponential Lifetime
   Distributions", arXiv:2506.04445 (v1), https://arxiv.org/abs/2506.04445v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04445.Asymptotic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Joint Asymptotic Distribution of the Minimum Density Power Divergence Estimators

Formalizes Theorem 6, Corollary 7, and Appendices F–G of Section 3 of
Jaenada, Millán, and Pardo,
*Robust Estimation in Step-Stress Experiments under Exponential Lifetime Distributions*
(`arXiv:2506.04445v1`), together with integral-to-closed-form bridges to `ScoreBridge`,
positive-definiteness of the sensitivity and Fisher information matrices
$\boldsymbol{J}_\beta(a_0, a_1)$ and $\boldsymbol{J}_0(a_0, a_1)$, positive-semidefiniteness of
the variability matrix $\boldsymbol{K}_\beta(a_0, a_1)$, genuine i.i.d. SSALT MDPDE and MLE joint
asymptotic normality (`tendstoInDistribution_mdpde_joint` and `tendstoInDistribution_mle_joint`),
and exact discrepancy theorems for the two typographical slips in the body display of Theorem 6 /
Corollary 7 versus Appendices F and G (using standard Lean axioms):

1. **Cross sensitivity and Fisher information (Theorem 6 `\label{teo:theo_6}`, Corollary 7,
   Appendices F–G)**: closed-form cross components $J_{0, \tau_1}^\beta(a_0, a_1)$,
   $J_{\tau_1, \tau_2}^\beta(a_0, a_1)$, $J_{\tau_2}^\beta(a_0, a_1)$, and $J_\beta(a_0, a_1)$,
   their integral derivations from Appendix F, the $2 \times 2$ sensitivity matrix
   $\boldsymbol{J}_\beta(a_0, a_1)$ (`JMatrix`), the score mean vector
   $\boldsymbol{\xi}_\beta(a_0, a_1)$ (`xiVec`), the variability matrix
   $\boldsymbol{K}_\beta(a_0, a_1)$ (`KMatrix`), and their $\beta = 0$ Fisher information
   specializations (`J_zero_a0a1`, `JMatrix_zero`, `JMatrix_zero_eq`, `xiVec_zero_eq_zero`,
   `KMatrix_zero_eq`, `J_zero_a0a1_eq_weighted_prob`).
2. **Positive-definiteness, determinant, and integral-to-closed-form bridges**: closed-form Fisher
   information determinant
   $$\det \boldsymbol{J}_0(a_0, a_1) = p_1 p_2 (x_1 - x_2)^2 > 0$$
   (`det_JMatrix_zero`, `det_JMatrix_zero_pos`), strict positive-definiteness of
   $\boldsymbol{J}_\beta(a_0, a_1)$ for all $\beta + 1 \ne 0$, $0 < \tau_1 < \tau_2$, and
   $x_1 \ne x_2$ (`posDef_JMatrix`, `posDef_JMatrix_zero`), integral-to-closed-form bridges
   (`ssaltXiVecInt_eq_xiVec`, `ssaltInfoMatrixInt_01_eq_J_a0a1`,
   `ssaltInfoMatrixInt_10_eq_J_a0a1`, `ssaltInfoMatrixInt_eq_JMatrix`,
   `ssaltVarMatrixInt_eq_KMatrix`), and positive-semidefiniteness of
   $\boldsymbol{K}_\beta(a_0, a_1)$ (`posSemidef_KMatrix`).
3. **Genuine i.i.d. SSALT MDPDE and MLE joint asymptotic normality**: joint asymptotic normality of
   the empirical DPD minimizer $(\hat{a}_0^\beta, \hat{a}_1^\beta)^\top$
   (`tendstoInDistribution_mdpde_joint`) and MLE $(\hat{a}_0^0, \hat{a}_1^0)^\top$
   (`tendstoInDistribution_mle_joint`), wired directly to
   `tendstoInDistribution_ssaltDPDE_joint_int`.
4. **Body vs. Appendix F/G discrepancy analysis**: exact difference and counterexample witnesses
   for the extra $\tau_2$ factor in the Theorem 6 body display of
   $J_{\tau_1, \tau_2}^\beta(a_0, a_1)$ (`J12_a0a1_sub_J12_a0a1PaperBody`,
   `J12_a0a1_paperBody_ne_integral`) and the double-minus exponent in the Theorem 6 / Corollary 7
   body display of $J_{\tau_2}^\beta(a_0, a_1)$ (`J2_a0a1PaperBody`,
   `J2_a0a1_paperBody_ne_scoreSurv_product`).

## Main declarations

- `Papers.arxiv_2506_04445.J01_a0a1`, `Papers.arxiv_2506_04445.J12_a0a1`,
  `Papers.arxiv_2506_04445.J2_a0a1`, `Papers.arxiv_2506_04445.J_a0a1`
- `Papers.arxiv_2506_04445.JMatrix`, `Papers.arxiv_2506_04445.xiVec`,
  `Papers.arxiv_2506_04445.KMatrix`, `Papers.arxiv_2506_04445.J_zero_a0a1`,
  `Papers.arxiv_2506_04445.JMatrix_zero`
- `Papers.arxiv_2506_04445.det_JMatrix_zero`, `Papers.arxiv_2506_04445.det_JMatrix_zero_pos`,
  `Papers.arxiv_2506_04445.posDef_JMatrix`, `Papers.arxiv_2506_04445.posDef_JMatrix_zero`,
  `Papers.arxiv_2506_04445.posSemidef_KMatrix`
- `Papers.arxiv_2506_04445.ssaltXiVecInt_eq_xiVec`,
  `Papers.arxiv_2506_04445.ssaltInfoMatrixInt_01_eq_J_a0a1`,
  `Papers.arxiv_2506_04445.ssaltInfoMatrixInt_10_eq_J_a0a1`,
  `Papers.arxiv_2506_04445.ssaltInfoMatrixInt_eq_JMatrix`,
  `Papers.arxiv_2506_04445.ssaltVarMatrixInt_eq_KMatrix`
- `Papers.arxiv_2506_04445.tendstoInDistribution_mdpde_joint`,
  `Papers.arxiv_2506_04445.tendstoInDistribution_mle_joint`
- `Papers.arxiv_2506_04445.J12_a0a1PaperBody`,
  `Papers.arxiv_2506_04445.J12_a0a1_sub_J12_a0a1PaperBody`,
  `Papers.arxiv_2506_04445.J12_a0a1_paperBody_ne_integral`,
  `Papers.arxiv_2506_04445.J2_a0a1PaperBody`,
  `Papers.arxiv_2506_04445.J2_a0a1_paperBody_ne_scoreSurv_product`

## Source correspondence

- Section 3:
  - Theorem 6 and Appendix F: `J01_a0a1`, `J12_a0a1`, `J2_a0a1`, `J_a0a1`,
    `integral_score1_a0_mul_score1_a1_rpow_eq_J01_a0a1`,
    `integral_score2_a0_mul_score2_a1_rpow_eq_J12_a0a1`,
    `scoreSurv_a0_mul_scoreSurv_a1_rpow_eq_J2_a0a1`, `JMatrix`, `xiVec`, `KMatrix`,
    `ssaltXiVecInt_eq_xiVec`, `ssaltInfoMatrixInt_eq_JMatrix`, `ssaltVarMatrixInt_eq_KMatrix`,
    `posDef_JMatrix`, `posSemidef_KMatrix`, `tendstoInDistribution_mdpde_joint`.
  - Corollary 7 and Appendix G: `J01_zero_a0a1`, `J12_zero_a0a1`, `J2_zero_a0a1`, `J_zero_a0a1`,
    `JMatrix_zero`, `J_a0a1_zero_eq_J_zero_a0a1`, `JMatrix_zero_eq`, `xiVec_zero_eq_zero`,
    `KMatrix_zero_eq`, `J_zero_a0a1_eq_weighted_prob`, `det_JMatrix_zero`,
    `det_JMatrix_zero_pos`, `posDef_JMatrix_zero`, `tendstoInDistribution_mle_joint`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2506_04445

/-! ### 1. Cross Sensitivity and Fisher Information (Theorem 6, Corollary 7, Appendices F–G) -/

/-- Closed-form first-stage cross component $J_{0, \tau_1}^\beta(a_0, a_1) =
x_1 J_{0, \tau_1}^\beta(a_0)$ from Theorem 6 (`\label{teo:theo_6}` and Appendix F). -/
@[expose] noncomputable def J01_a0a1 (β a₀ a₁ x₁ τ₁ : ℝ) : ℝ :=
  x₁ * J01_a0 β a₀ a₁ x₁ τ₁

/-- Closed-form second-stage cross component $J_{\tau_1, \tau_2}^\beta(a_0, a_1)$ from Appendix F
(`Main_Exponential_MPDE.tex` line 2275). -/
@[expose] noncomputable def J12_a0a1 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  let L := ssaltScoreShiftL lam₁ lam₂ τ₁
  let LStar := ssaltScoreShiftLStar lam₁ lam₂ x₁ x₂ τ₁
  LStar * L * (1 / (lam₂ ^ β * (β + 1))) * Real.exp (-(h / lam₂) * (β + 1)) *
      (Real.exp (-(τ₁ / lam₂) * (β + 1)) - Real.exp (-(τ₂ / lam₂) * (β + 1))) +
    x₂ * (1 / (lam₂ ^ β * (β + 1) ^ 3)) * Real.exp (-(h / lam₂) * (β + 1)) *
      (Real.exp (-(τ₁ / lam₂) * (β + 1)) *
          (((τ₁ / lam₂) * (β + 1)) ^ 2 + (2 * τ₁ / lam₂) * (β + 1) + 2) -
        Real.exp (-(τ₂ / lam₂) * (β + 1)) *
          (((τ₂ / lam₂) * (β + 1)) ^ 2 + (2 * τ₂ / lam₂) * (β + 1) + 2)) +
    (LStar + x₂ * L) * (1 / (lam₂ ^ β * (β + 1) ^ 2)) * Real.exp (-(h / lam₂) * (β + 1)) *
      (Real.exp (-(τ₁ / lam₂) * (β + 1)) * ((τ₁ / lam₂) * (β + 1) + 1) -
        Real.exp (-(τ₂ / lam₂) * (β + 1)) * ((τ₂ / lam₂) * (β + 1) + 1))

/-- Definitional expansion of `J12_a0a1`. -/
theorem J12_a0a1_def (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    J12_a0a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ =
      let lam₁ := ssaltScale a₀ a₁ x₁
      let lam₂ := ssaltScale a₀ a₁ x₂
      let h := ceShift lam₁ lam₂ τ₁
      let L := ssaltScoreShiftL lam₁ lam₂ τ₁
      let LStar := ssaltScoreShiftLStar lam₁ lam₂ x₁ x₂ τ₁
      LStar * L * (1 / (lam₂ ^ β * (β + 1))) * Real.exp (-(h / lam₂) * (β + 1)) *
          (Real.exp (-(τ₁ / lam₂) * (β + 1)) - Real.exp (-(τ₂ / lam₂) * (β + 1))) +
        x₂ * (1 / (lam₂ ^ β * (β + 1) ^ 3)) * Real.exp (-(h / lam₂) * (β + 1)) *
          (Real.exp (-(τ₁ / lam₂) * (β + 1)) *
              (((τ₁ / lam₂) * (β + 1)) ^ 2 + (2 * τ₁ / lam₂) * (β + 1) + 2) -
            Real.exp (-(τ₂ / lam₂) * (β + 1)) *
              (((τ₂ / lam₂) * (β + 1)) ^ 2 + (2 * τ₂ / lam₂) * (β + 1) + 2)) +
        (LStar + x₂ * L) * (1 / (lam₂ ^ β * (β + 1) ^ 2)) * Real.exp (-(h / lam₂) * (β + 1)) *
          (Real.exp (-(τ₁ / lam₂) * (β + 1)) * ((τ₁ / lam₂) * (β + 1) + 1) -
            Real.exp (-(τ₂ / lam₂) * (β + 1)) * ((τ₂ / lam₂) * (β + 1) + 1)) := rfl

/-- Closed-form censoring-atom cross component $J_{\tau_2}^\beta(a_0, a_1)$ from Appendix F/G
(`Main_Exponential_MPDE.tex` line 2320). -/
@[expose] noncomputable def J2_a0a1 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  ((τ₂ / lam₂) * x₂ + (τ₁ / lam₁) * x₁ - (τ₁ / lam₂) * x₂) * ((τ₂ + h) / lam₂) *
    Real.exp (-((τ₂ + h) / lam₂) * (1 + β))

/-- Total cross sensitivity $J_\beta(a_0, a_1) = J_{0, \tau_1}^\beta(a_0, a_1) +
J_{\tau_1, \tau_2}^\beta(a_0, a_1) + J_{\tau_2}^\beta(a_0, a_1)$ from Theorem 6. -/
@[expose] noncomputable def J_a0a1 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  J01_a0a1 β a₀ a₁ x₁ τ₁ + J12_a0a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ + J2_a0a1 β a₀ a₁ x₁ x₂ τ₁ τ₂

/-- Appendix F derivation of $J_{0, \tau_1}^\beta(a_0, a_1)$. -/
theorem integral_score1_a0_mul_score1_a1_rpow_eq_J01_a0a1 (β a₀ a₁ x₁ τ₁ : ℝ) (hβ : β + 1 ≠ 0) :
    (∫ t in (0 : ℝ)..τ₁, score1_a0 (ssaltScale a₀ a₁ x₁) t *
        score1_a1 (ssaltScale a₀ a₁ x₁) x₁ t *
        expBranchPdf (ssaltScale a₀ a₁ x₁) t ^ (β + 1)) =
      J01_a0a1 β a₀ a₁ x₁ τ₁ := by
  have hcongr : (fun t : ℝ ↦
      score1_a0 (ssaltScale a₀ a₁ x₁) t * score1_a1 (ssaltScale a₀ a₁ x₁) x₁ t *
        expBranchPdf (ssaltScale a₀ a₁ x₁) t ^ (β + 1)) =
      fun t : ℝ ↦ x₁ *
        (score1_a0 (ssaltScale a₀ a₁ x₁) t ^ 2 *
          expBranchPdf (ssaltScale a₀ a₁ x₁) t ^ (β + 1)) := by
    ext t; rw [score1_a1_def, score1_a0_def]; ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    integral_score1_a0_sq_mul_rpow_eq_J01_a0 β a₀ a₁ x₁ τ₁ hβ, J01_a0a1]

/-- Appendix F derivation of $J_{\tau_1, \tau_2}^\beta(a_0, a_1)$. -/
theorem integral_score2_a0_mul_score2_a1_rpow_eq_J12_a0a1
    (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) (hβ : β + 1 ≠ 0) :
    (∫ t in τ₁..τ₂, score2_a0 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ t *
        score2_a1 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ t *
        expBranchPdf (ssaltScale a₀ a₁ x₂)
          (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1)) =
      J12_a0a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  have hlam₂ : ssaltScale a₀ a₁ x₂ ≠ 0 := ssaltScale_ne_zero a₀ a₁ x₂
  have hcongr : (fun t : ℝ ↦
      score2_a0 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ t *
        score2_a1 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ t *
        expBranchPdf (ssaltScale a₀ a₁ x₂)
          (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1)) =
      fun t : ℝ ↦
        (ssaltScoreShiftLStar (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ *
            ssaltScoreShiftL (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ +
          ((ssaltScoreShiftLStar (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ +
            x₂ * ssaltScoreShiftL (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) /
            ssaltScale a₀ a₁ x₂) * t +
          (x₂ / ssaltScale a₀ a₁ x₂ ^ 2) * t ^ 2) *
        expBranchPdf (ssaltScale a₀ a₁ x₂)
          (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1) := by
    ext t; rw [score2_a0_def, score2_a1_def]; ring
  rw [hcongr, intervalIntegral_quadratic_mul_shifted_expBranchPdf_rpow β a₀ a₁ x₁ x₂ τ₁ τ₂ _ _ _ hβ,
    J12_a0a1_def]
  dsimp only
  field_simp [hlam₂]
  ring

/-- Appendix F derivation of $J_{\tau_2}^\beta(a_0, a_1)$. -/
theorem scoreSurv_a0_mul_scoreSurv_a1_rpow_eq_J2_a0a1 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    scoreSurv_a0 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ *
        scoreSurv_a1 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ τ₂ *
        ssaltSurvivalMass (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ ^ (β + 1) =
      J2_a0a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  rw [scoreSurv_a0_def, scoreSurv_a1_def]
  unfold J2_a0a1
  dsimp only
  rw [ssaltSurvivalMass_eq_exp, ← Real.exp_mul, neg_div]
  have h1 : β + 1 = 1 + β := add_comm β 1
  rw [h1]
  ring

/-- The $2 \times 2$ sensitivity matrix $\boldsymbol{J}_\beta(a_0, a_1)$ from Theorem 6. -/
@[expose] noncomputable def JMatrix (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![J_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂, J_a0a1 β a₀ a₁ x₁ x₂ τ₁ τ₂;
     J_a0a1 β a₀ a₁ x₁ x₂ τ₁ τ₂, J_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂]

/-- The 2-dimensional score mean vector $\boldsymbol{\xi}_\beta(a_0, a_1) =
(\xi_\beta(a_0), \xi_\beta(a_1))$ from Theorem 6. -/
@[expose] noncomputable def xiVec (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : Fin 2 → ℝ :=
  ![xi_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂, xi_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂]

/-- The $2 \times 2$ variability matrix $\boldsymbol{K}_\beta(a_0, a_1) =
\boldsymbol{J}_{2\beta}(a_0, a_1) - \boldsymbol{\xi}_\beta(a_0, a_1)^\top
\boldsymbol{\xi}_\beta(a_0, a_1)$ from Theorem 6. -/
@[expose] noncomputable def KMatrix (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  JMatrix (2 * β) a₀ a₁ x₁ x₂ τ₁ τ₂ -
    Matrix.vecMulVec (xiVec β a₀ a₁ x₁ x₂ τ₁ τ₂) (xiVec β a₀ a₁ x₁ x₂ τ₁ τ₂)

/-- Corollary 7 closed-form first-stage cross Fisher information component
$J_{0, \tau_1}^0(a_0, a_1)$ (Appendix G). -/
@[expose] noncomputable def J01_zero_a0a1 (a₀ a₁ x₁ τ₁ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  x₁ * (1 - Real.exp (-(τ₁ / lam₁)) * (1 + (τ₁ / lam₁) ^ 2))

/-- Corollary 7 closed-form second-stage cross Fisher information component
$J_{\tau_1, \tau_2}^0(a_0, a_1)$ (Appendix G). -/
@[expose] noncomputable def J12_zero_a0a1 (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  let L := ssaltScoreShiftL lam₁ lam₂ τ₁
  let LStar := ssaltScoreShiftLStar lam₁ lam₂ x₁ x₂ τ₁
  LStar * L * Real.exp (-(h / lam₂)) * (Real.exp (-(τ₁ / lam₂)) - Real.exp (-(τ₂ / lam₂))) +
    x₂ * Real.exp (-(h / lam₂)) *
      (Real.exp (-(τ₁ / lam₂)) * ((τ₁ / lam₂) ^ 2 + 2 * τ₁ / lam₂ + 2) -
        Real.exp (-(τ₂ / lam₂)) * ((τ₂ / lam₂) ^ 2 + 2 * τ₂ / lam₂ + 2)) +
    (LStar + x₂ * L) * Real.exp (-(h / lam₂)) *
      (Real.exp (-(τ₁ / lam₂)) * (τ₁ / lam₂ + 1) - Real.exp (-(τ₂ / lam₂)) * (τ₂ / lam₂ + 1))

/-- Corollary 7 closed-form censoring-atom cross Fisher information component
$J_{\tau_2}^0(a_0, a_1)$ (Appendix G line 2320). -/
@[expose] noncomputable def J2_zero_a0a1 (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  ((τ₂ / lam₂) * x₂ + (τ₁ / lam₁) * x₁ - (τ₁ / lam₂) * x₂) * ((τ₂ + h) / lam₂) *
    Real.exp (-((τ₂ + h) / lam₂))

/-- Corollary 7 total cross Fisher information $J_0(a_0, a_1) = J_{0, \tau_1}^0(a_0, a_1) +
J_{\tau_1, \tau_2}^0(a_0, a_1) + J_{\tau_2}^0(a_0, a_1)$ (Appendix G). -/
@[expose] noncomputable def J_zero_a0a1 (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  J01_zero_a0a1 a₀ a₁ x₁ τ₁ + J12_zero_a0a1 a₀ a₁ x₁ x₂ τ₁ τ₂ + J2_zero_a0a1 a₀ a₁ x₁ x₂ τ₁ τ₂

/-- Corollary 7 Fisher information matrix $\boldsymbol{J}_0(a_0, a_1)$ (Appendix G). -/
@[expose] noncomputable def JMatrix_zero (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![J_zero_a0 a₀ a₁ x₁ x₂ τ₁ τ₂, J_zero_a0a1 a₀ a₁ x₁ x₂ τ₁ τ₂;
     J_zero_a0a1 a₀ a₁ x₁ x₂ τ₁ τ₂, J_zero_a1 a₀ a₁ x₁ x₂ τ₁ τ₂]

@[simp]
theorem J01_a0a1_zero_eq_J01_zero_a0a1 (a₀ a₁ x₁ τ₁ : ℝ) :
    J01_a0a1 0 a₀ a₁ x₁ τ₁ = J01_zero_a0a1 a₀ a₁ x₁ τ₁ := by
  unfold J01_a0a1 J01_zero_a0a1
  rw [J01_a0_zero_eq_J01_zero_a0]
  rfl

@[simp]
theorem J12_a0a1_zero_eq_J12_zero_a0a1 (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    J12_a0a1 0 a₀ a₁ x₁ x₂ τ₁ τ₂ = J12_zero_a0a1 a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  unfold J12_a0a1 J12_zero_a0a1
  dsimp only
  simp only [Real.rpow_zero, zero_add, mul_one]
  ring

@[simp]
theorem J2_a0a1_zero_eq_J2_zero_a0a1 (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    J2_a0a1 0 a₀ a₁ x₁ x₂ τ₁ τ₂ = J2_zero_a0a1 a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  unfold J2_a0a1 J2_zero_a0a1
  dsimp only
  simp only [add_zero, mul_one]

/-- Corollary 7 / Appendix G: at $\beta = 0$, $J_\beta(a_0, a_1)$ reduces to $J_0(a_0, a_1)$. -/
@[simp]
theorem J_a0a1_zero_eq_J_zero_a0a1 (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    J_a0a1 0 a₀ a₁ x₁ x₂ τ₁ τ₂ = J_zero_a0a1 a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  unfold J_a0a1 J_zero_a0a1
  rw [J01_a0a1_zero_eq_J01_zero_a0a1, J12_a0a1_zero_eq_J12_zero_a0a1,
    J2_a0a1_zero_eq_J2_zero_a0a1]

@[simp]
theorem JMatrix_zero_eq (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    JMatrix 0 a₀ a₁ x₁ x₂ τ₁ τ₂ = JMatrix_zero a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  unfold JMatrix JMatrix_zero
  rw [J_a0_zero_eq_J_zero_a0, J_a0a1_zero_eq_J_zero_a0a1, J_a1_zero_eq_J_zero_a1]

@[simp]
theorem xiVec_zero_eq_zero (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    xiVec 0 a₀ a₁ x₁ x₂ τ₁ τ₂ = 0 := by
  unfold xiVec
  rw [xi_a0_zero_eq_zero, xi_a1_zero_eq_zero]
  ext i
  fin_cases i <;> rfl

/-- Corollary 7 / Appendix G: at $\beta = 0$, $\boldsymbol{K}_0(a_0, a_1) =
\boldsymbol{J}_0(a_0, a_1)$. -/
@[simp]
theorem KMatrix_zero_eq (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    KMatrix 0 a₀ a₁ x₁ x₂ τ₁ τ₂ = JMatrix_zero a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  unfold KMatrix
  simp only [mul_zero, JMatrix_zero_eq, xiVec_zero_eq_zero]
  ext i j
  simp

/-- Exact telescoping simplification of the cross Fisher information $J_0(a_0, a_1)$:
$$J_0(a_0, a_1) = x_1 \left(1 - \exp\left(-\frac{\tau_1}{\lambda_1}\right)\right) +
x_2 \left(\exp\left(-\frac{\tau_1}{\lambda_1}\right) -
\exp\left(-\frac{\tau_2+h}{\lambda_2}\right)\right).$$ -/
theorem J_zero_a0a1_eq_weighted_prob (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    J_zero_a0a1 a₀ a₁ x₁ x₂ τ₁ τ₂ =
      x₁ * (1 - Real.exp (-(τ₁ / ssaltScale a₀ a₁ x₁))) +
        x₂ * (Real.exp (-(τ₁ / ssaltScale a₀ a₁ x₁)) -
          Real.exp (-((τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) /
            ssaltScale a₀ a₁ x₂))) := by
  unfold J_zero_a0a1 J01_zero_a0a1 J12_zero_a0a1 J2_zero_a0a1
  dsimp only
  have he1 := exp_neg_ceShift_mul_exp_neg_tau1 a₀ a₁ x₁ x₂ τ₁
  have he2 := exp_neg_ceShift_mul_exp_neg_tau2 a₀ a₁ x₁ x₂ τ₁ τ₂
  have htau2 := tau2_add_ceShift_div_eq (ssaltScale_ne_zero a₀ a₁ x₁)
    (ssaltScale_ne_zero a₀ a₁ x₂) τ₁ τ₂
  have h2m : 2 * τ₁ / ssaltScale a₀ a₁ x₂ = 2 * (τ₁ / ssaltScale a₀ a₁ x₂) := by ring
  have h2m' : 2 * τ₂ / ssaltScale a₀ a₁ x₂ = 2 * (τ₂ / ssaltScale a₀ a₁ x₂) := by ring
  rw [h2m, h2m', ssaltScoreShiftL_def, ssaltScoreShiftLStar_def]
  linear_combination
    (x₁ * (τ₁ / ssaltScale a₀ a₁ x₁) ^ 2 + x₂) * he1 -
      (x₂ + ((τ₂ / ssaltScale a₀ a₁ x₂) * x₂ + (τ₁ / ssaltScale a₀ a₁ x₁) * x₁ -
        (τ₁ / ssaltScale a₀ a₁ x₂) * x₂) *
        (τ₂ / ssaltScale a₀ a₁ x₂ + τ₁ / ssaltScale a₀ a₁ x₁ - τ₁ / ssaltScale a₀ a₁ x₂)) * he2 +
      ((τ₂ / ssaltScale a₀ a₁ x₂) * x₂ + (τ₁ / ssaltScale a₀ a₁ x₁) * x₁ -
        (τ₁ / ssaltScale a₀ a₁ x₂) * x₂) *
        Real.exp (-((τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) /
          ssaltScale a₀ a₁ x₂)) * htau2

/-! ### 2. Positive-Definiteness and Determinant of $\boldsymbol{J}_\beta(a_0, a_1)$ -/

/-- Exact closed-form determinant of the Fisher information matrix $\boldsymbol{J}_0(a_0, a_1)$:
$$\det \boldsymbol{J}_0(a_0, a_1) = \left(1 - \exp\left(-\frac{\tau_1}{\lambda_1}\right)\right)
\left(\exp\left(-\frac{\tau_1}{\lambda_1}\right) -
\exp\left(-\frac{\tau_2+h}{\lambda_2}\right)\right)(x_1 - x_2)^2.$$ -/
theorem det_JMatrix_zero (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    (JMatrix_zero a₀ a₁ x₁ x₂ τ₁ τ₂).det =
      (1 - Real.exp (-(τ₁ / ssaltScale a₀ a₁ x₁))) *
        (Real.exp (-(τ₁ / ssaltScale a₀ a₁ x₁)) -
          Real.exp (-((τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) /
            ssaltScale a₀ a₁ x₂))) *
        (x₁ - x₂) ^ 2 := by
  rw [JMatrix_zero, Matrix.det_fin_two_of]
  have h00 : J_zero_a0 a₀ a₁ x₁ x₂ τ₁ τ₂ =
      (1 - Real.exp (-(τ₁ / ssaltScale a₀ a₁ x₁))) +
        (Real.exp (-(τ₁ / ssaltScale a₀ a₁ x₁)) -
          Real.exp (-((τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) /
            ssaltScale a₀ a₁ x₂))) := by
    rw [J_zero_a0_eq_one_sub_survival]
    ring
  rw [h00, J_zero_a1_eq_weighted_prob, J_zero_a0a1_eq_weighted_prob]
  ring

/-- Under $0 < \tau_1 < \tau_2$ and $x_1 \ne x_2$, the Fisher information determinant
$\det \boldsymbol{J}_0(a_0, a_1)$ is strictly positive. -/
theorem det_JMatrix_zero_pos {a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ}
    (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) (hx : x₁ ≠ x₂) :
    0 < (JMatrix_zero a₀ a₁ x₁ x₂ τ₁ τ₂).det := by
  rw [det_JMatrix_zero]
  have hlam₁ : 0 < ssaltScale a₀ a₁ x₁ := ssaltScale_pos a₀ a₁ x₁
  have hlam₂ : 0 < ssaltScale a₀ a₁ x₂ := ssaltScale_pos a₀ a₁ x₂
  have hp1 : 0 < 1 - Real.exp (-(τ₁ / ssaltScale a₀ a₁ x₁)) := by
    rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
    exact div_pos hτ₁ hlam₁
  have hlt : τ₁ / ssaltScale a₀ a₁ x₁ <
      (τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) /
        ssaltScale a₀ a₁ x₂ := by
    rw [tau2_add_ceShift_div_eq hlam₁.ne' hlam₂.ne']
    have hdiff : 0 < (τ₂ - τ₁) / ssaltScale a₀ a₁ x₂ :=
      div_pos (sub_pos.mpr hτ) hlam₂
    rw [sub_div] at hdiff
    linarith
  have hp2 : 0 < Real.exp (-(τ₁ / ssaltScale a₀ a₁ x₁)) -
      Real.exp (-((τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) /
        ssaltScale a₀ a₁ x₂)) := by
    rw [sub_pos, Real.exp_lt_exp]
    linarith
  have hsq : 0 < (x₁ - x₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
  exact mul_pos (mul_pos hp1 hp2) hsq

/-- The $2 \times 2$ sensitivity matrix $\boldsymbol{J}_\beta(a_0, a_1)$ is symmetric
(Hermitian over $\mathbb{R}$). -/
theorem isHermitian_JMatrix (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    (JMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The $2 \times 2$ Fisher information matrix $\boldsymbol{J}_0(a_0, a_1)$ is symmetric
(Hermitian over $\mathbb{R}$). -/
theorem isHermitian_JMatrix_zero (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    (JMatrix_zero a₀ a₁ x₁ x₂ τ₁ τ₂).IsHermitian := by
  rw [← JMatrix_zero_eq]
  exact isHermitian_JMatrix 0 a₀ a₁ x₁ x₂ τ₁ τ₂

private theorem quad_J12_nonneg {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ}
    (hβ : β + 1 ≠ 0) (hτ : τ₁ ≤ τ₂) (v₀ v₁ : ℝ) :
    0 ≤ v₀ ^ 2 * J12_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ +
      2 * v₀ * v₁ * J12_a0a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ +
      v₁ ^ 2 * J12_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  rw [← integral_score2_a0_sq_mul_rpow_eq_J12_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ hβ,
    ← integral_score2_a0_mul_score2_a1_rpow_eq_J12_a0a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ hβ,
    ← integral_score2_a1_sq_mul_rpow_eq_J12_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ hβ]
  have hlam₂ : 0 < ssaltScale a₀ a₁ x₂ := ssaltScale_pos a₀ a₁ x₂
  have hint_a0 : IntervalIntegrable
      (fun t : ℝ ↦ score2_a0 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ t ^ 2 *
        expBranchPdf (ssaltScale a₀ a₁ x₂)
          (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1))
      volume τ₁ τ₂ := by
    refine Continuous.intervalIntegrable ?_ τ₁ τ₂
    have hcongr : (fun t : ℝ ↦ score2_a0 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ t ^ 2 *
        expBranchPdf (ssaltScale a₀ a₁ x₂)
          (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1)) =
        fun t : ℝ ↦
          (ssaltScoreShiftL (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ +
            t / ssaltScale a₀ a₁ x₂) ^ 2 *
          ((1 / ssaltScale a₀ a₁ x₂ ^ (β + 1)) *
            Real.exp (-(ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ /
              ssaltScale a₀ a₁ x₂) * (β + 1)) *
            Real.exp (-((β + 1) / ssaltScale a₀ a₁ x₂) * t)) := by
      ext t; rw [shifted_expBranchPdf_rpow_eq hlam₂ τ₁ t β, score2_a0_def]
    rw [hcongr]; continuity
  have hint_a0a1 : IntervalIntegrable
      (fun t : ℝ ↦ score2_a0 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ t *
        score2_a1 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ t *
        expBranchPdf (ssaltScale a₀ a₁ x₂)
          (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1))
      volume τ₁ τ₂ := by
    refine Continuous.intervalIntegrable ?_ τ₁ τ₂
    have hcongr : (fun t : ℝ ↦ score2_a0 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ t *
        score2_a1 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ t *
        expBranchPdf (ssaltScale a₀ a₁ x₂)
          (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1)) =
        fun t : ℝ ↦
          (ssaltScoreShiftL (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ +
            t / ssaltScale a₀ a₁ x₂) *
          (ssaltScoreShiftLStar (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ +
            (x₂ / ssaltScale a₀ a₁ x₂) * t) *
          ((1 / ssaltScale a₀ a₁ x₂ ^ (β + 1)) *
            Real.exp (-(ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ /
              ssaltScale a₀ a₁ x₂) * (β + 1)) *
            Real.exp (-((β + 1) / ssaltScale a₀ a₁ x₂) * t)) := by
      ext t; rw [shifted_expBranchPdf_rpow_eq hlam₂ τ₁ t β, score2_a0_def, score2_a1_def]
    rw [hcongr]; continuity
  have hint_a1 : IntervalIntegrable
      (fun t : ℝ ↦ score2_a1 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ t ^ 2 *
        expBranchPdf (ssaltScale a₀ a₁ x₂)
          (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1))
      volume τ₁ τ₂ := by
    refine Continuous.intervalIntegrable ?_ τ₁ τ₂
    have hcongr : (fun t : ℝ ↦
        score2_a1 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ t ^ 2 *
          expBranchPdf (ssaltScale a₀ a₁ x₂)
            (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1)) =
        fun t : ℝ ↦
          (ssaltScoreShiftLStar (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ +
            (x₂ / ssaltScale a₀ a₁ x₂) * t) ^ 2 *
          ((1 / ssaltScale a₀ a₁ x₂ ^ (β + 1)) *
            Real.exp (-(ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ /
              ssaltScale a₀ a₁ x₂) * (β + 1)) *
            Real.exp (-((β + 1) / ssaltScale a₀ a₁ x₂) * t)) := by
      ext t; rw [shifted_expBranchPdf_rpow_eq hlam₂ τ₁ t β, score2_a1_def]
    rw [hcongr]; continuity
  rw [← intervalIntegral.integral_const_mul (v₀ ^ 2),
    ← intervalIntegral.integral_const_mul (2 * v₀ * v₁),
    ← intervalIntegral.integral_const_mul (v₁ ^ 2),
    ← intervalIntegral.integral_add (hint_a0.const_mul _) (hint_a0a1.const_mul _),
    ← intervalIntegral.integral_add
      ((hint_a0.const_mul _).add (hint_a0a1.const_mul _)) (hint_a1.const_mul _)]
  refine intervalIntegral.integral_nonneg hτ fun t _ ↦ ?_
  have hsq : v₀ ^ 2 *
        (score2_a0 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ t ^ 2 *
          expBranchPdf (ssaltScale a₀ a₁ x₂)
            (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1)) +
      2 * v₀ * v₁ *
        (score2_a0 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ t *
          score2_a1 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ t *
          expBranchPdf (ssaltScale a₀ a₁ x₂)
            (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1)) +
      v₁ ^ 2 *
        (score2_a1 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ t ^ 2 *
          expBranchPdf (ssaltScale a₀ a₁ x₂)
            (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1)) =
      (v₀ * score2_a0 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ t +
        v₁ * score2_a1 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ t) ^ 2 *
      expBranchPdf (ssaltScale a₀ a₁ x₂)
        (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1) := by
    ring
  rw [hsq]
  exact mul_nonneg (sq_nonneg _)
    (Real.rpow_nonneg (expBranchPdf_pos hlam₂ _).le (β + 1))

private theorem quad_J2_eq_sq_mul_rpow (β a₀ a₁ x₁ x₂ τ₁ τ₂ v₀ v₁ : ℝ) :
    v₀ ^ 2 * J2_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ +
      2 * v₀ * v₁ * J2_a0a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ +
      v₁ ^ 2 * J2_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ =
      (v₀ * scoreSurv_a0 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ +
        v₁ * scoreSurv_a1 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ τ₂) ^ 2 *
      ssaltSurvivalMass (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ ^ (β + 1) := by
  rw [← scoreSurv_a0_sq_mul_rpow_eq_J2_a0,
    ← scoreSurv_a0_mul_scoreSurv_a1_rpow_eq_J2_a0a1,
    ← scoreSurv_a1_sq_mul_rpow_eq_J2_a1]
  ring

/-- For any $\beta$ with $\beta + 1 \ne 0$, $0 < \tau_1 < \tau_2$, and $x_1 \ne x_2$, the
$2 \times 2$ sensitivity matrix $\boldsymbol{J}_\beta(a_0, a_1)$ is strictly positive definite. -/
theorem posDef_JMatrix {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ}
    (hβ : β + 1 ≠ 0) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) (hx : x₁ ≠ x₂) :
    (JMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_JMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂)
    fun v hv ↦ ?_
  have hexpand : star v ⬝ᵥ (JMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂ *ᵥ v) =
      (v 0 + v 1 * x₁) ^ 2 * J01_a0 β a₀ a₁ x₁ τ₁ +
      (v 0 ^ 2 * J12_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ +
        2 * v 0 * v 1 * J12_a0a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ +
        v 1 ^ 2 * J12_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂) +
      (v 0 * scoreSurv_a0 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ +
        v 1 * scoreSurv_a1 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ τ₂) ^ 2 *
      ssaltSurvivalMass (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ ^ (β + 1) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial]
    dsimp [JMatrix]
    rw [J_a0_def, J_a0a1, J_a1_def, J01_a0a1, J01_a1_eq_sq_mul_J01_a0]
    linear_combination quad_J2_eq_sq_mul_rpow β a₀ a₁ x₁ x₂ τ₁ τ₂ (v 0) (v 1)
  rw [hexpand]
  have hJ01_pos : 0 < J01_a0 β a₀ a₁ x₁ τ₁ :=
    J01_a0_pos (a₀ := a₀) (a₁ := a₁) (x₁ := x₁) hβ hτ₁
  have h12_nn : 0 ≤ v 0 ^ 2 * J12_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ +
      2 * v 0 * v 1 * J12_a0a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ +
      v 1 ^ 2 * J12_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ :=
    quad_J12_nonneg hβ hτ.le (v 0) (v 1)
  have hsurv_pos : 0 < ssaltSurvivalMass (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ ^
      (β + 1) := by
    rw [ssaltSurvivalMass_eq_exp]
    exact Real.rpow_pos_of_pos (Real.exp_pos _) (β + 1)
  by_cases hv1 : v 0 + v 1 * x₁ ≠ 0
  · have h1 : 0 < (v 0 + v 1 * x₁) ^ 2 * J01_a0 β a₀ a₁ x₁ τ₁ :=
      mul_pos (sq_pos_of_ne_zero hv1) hJ01_pos
    have h3 : 0 ≤ (v 0 * scoreSurv_a0 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ +
        v 1 * scoreSurv_a1 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ τ₂) ^ 2 *
        ssaltSurvivalMass (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ ^ (β + 1) :=
      mul_nonneg (sq_nonneg _) hsurv_pos.le
    linarith
  · push Not at hv1
    have hv1_ne : v 1 ≠ 0 := by
      intro hv1_zero
      apply hv
      ext i
      fin_cases i
      · change v 0 = 0
        rw [hv1_zero, zero_mul, add_zero] at hv1
        exact hv1
      · exact hv1_zero
    have hcomb : v 0 * scoreSurv_a0 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ +
        v 1 * scoreSurv_a1 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ τ₂ =
        v 1 * ((τ₂ - τ₁) / ssaltScale a₀ a₁ x₂) * (x₂ - x₁) := by
      have hv0 : v 0 = -v 1 * x₁ := by linarith
      rw [hv0, scoreSurv_a0_def, scoreSurv_a1_def,
        tau2_add_ceShift_div_eq (ssaltScale_ne_zero a₀ a₁ x₁) (ssaltScale_ne_zero a₀ a₁ x₂)]
      ring
    have hcomb_ne : v 0 * scoreSurv_a0 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ +
        v 1 * scoreSurv_a1 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ τ₂ ≠ 0 := by
      rw [hcomb]
      refine mul_ne_zero (mul_ne_zero hv1_ne ?_) (sub_ne_zero.mpr hx.symm)
      exact div_ne_zero (sub_ne_zero.mpr hτ.ne') (ssaltScale_ne_zero a₀ a₁ x₂)
    have h1 : 0 ≤ (v 0 + v 1 * x₁) ^ 2 * J01_a0 β a₀ a₁ x₁ τ₁ :=
      mul_nonneg (sq_nonneg _) hJ01_pos.le
    have h3 : 0 < (v 0 * scoreSurv_a0 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ +
        v 1 * scoreSurv_a1 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ τ₂) ^ 2 *
        ssaltSurvivalMass (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ ^ (β + 1) :=
      mul_pos (sq_pos_of_ne_zero hcomb_ne) hsurv_pos
    linarith

/-- Under $0 < \tau_1 < \tau_2$ and $x_1 \ne x_2$, the Fisher information matrix
$\boldsymbol{J}_0(a_0, a_1)$ is strictly positive definite. -/
theorem posDef_JMatrix_zero {a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ}
    (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) (hx : x₁ ≠ x₂) :
    (JMatrix_zero a₀ a₁ x₁ x₂ τ₁ τ₂).PosDef := by
  rw [← JMatrix_zero_eq]
  exact posDef_JMatrix (by norm_num) hτ₁ hτ hx

/-! ### 3. Integral-to-Closed-Form Bridges and Positive-Semidefiniteness of $K_\beta$ -/

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : ∀ t, a < t → t < b → f t = g t) : (∫ t in a..b, f t) = ∫ t in a..b, g t :=
  intervalIntegral.integral_congr_ae <| by
    filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ b by rw [ae_iff]; simp] with t ht hm
    rw [uIoc_of_le hab] at hm; exact h t hm.1 (lt_of_le_of_ne hm.2 ht)

/-- The integral score mean vector `ssaltXiVecInt` equals the closed-form `xiVec`. -/
theorem ssaltXiVecInt_eq_xiVec {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ : β + 1 ≠ 0) (hτ₁ : 0 < τ₁)
    (hτ : τ₁ < τ₂) :
    (ssaltXiVecInt β x₁ x₂ τ₁ τ₂ !₂[a₀, a₁]).ofLp = xiVec β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  ext i
  fin_cases i
  · exact ssaltXiVecInt_apply_zero_eq_xi_a0 hβ hτ₁ hτ
  · exact ssaltXiVecInt_apply_one_eq_xi_a1 hβ hτ₁ hτ

/-- Off-diagonal `(0, 1)` entry of `ssaltInfoMatrixInt` equals the closed-form `J_a0a1`. -/
theorem ssaltInfoMatrixInt_01_eq_J_a0a1 {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ : β + 1 ≠ 0)
    (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) :
    ssaltInfoMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ 0 1 = J_a0a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  rw [ssaltInfoMatrixInt_apply_eq_sum_integrals hτ₁ hτ 0 1,
    intervalIntegral_congr_Ioo hτ₁.le (fun t h0 h1 ↦ by rw [ssaltScoreVec_of_mem_Ioo_eq h0 h1]),
    intervalIntegral_congr_Ioo hτ.le (fun t h1 h2 ↦ by
      rw [ssaltScoreVec_of_mem_Ico_eq (hτ₁.trans h1) h1.le h2]),
    ssaltScoreVec_of_ge_tau2_eq (hτ₁.trans hτ) hτ.le le_rfl]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [integral_score1_a0_mul_score1_a1_rpow_eq_J01_a0a1 β a₀ a₁ x₁ τ₁ hβ,
    integral_score2_a0_mul_score2_a1_rpow_eq_J12_a0a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ hβ,
    scoreSurv_a0_mul_scoreSurv_a1_rpow_eq_J2_a0a1, J_a0a1]

/-- Off-diagonal `(1, 0)` entry of `ssaltInfoMatrixInt` equals the closed-form `J_a0a1`. -/
theorem ssaltInfoMatrixInt_10_eq_J_a0a1 {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ : β + 1 ≠ 0)
    (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) :
    ssaltInfoMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ 1 0 = J_a0a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  rw [← ssaltInfoMatrixInt_01_eq_J_a0a1 hβ hτ₁ hτ, ssaltInfoMatrixInt_def, ssaltInfoMatrixInt_def]
  congr 1
  funext t
  ring

/-- The integral sensitivity matrix `ssaltInfoMatrixInt` equals the closed-form `JMatrix`. -/
theorem ssaltInfoMatrixInt_eq_JMatrix {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ : β + 1 ≠ 0)
    (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) :
    ssaltInfoMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ = JMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact ssaltInfoMatrixInt_00_eq_J_a0 hβ hτ₁ hτ
  · exact ssaltInfoMatrixInt_01_eq_J_a0a1 hβ hτ₁ hτ
  · exact ssaltInfoMatrixInt_10_eq_J_a0a1 hβ hτ₁ hτ
  · exact ssaltInfoMatrixInt_11_eq_J_a1 hβ hτ₁ hτ

/-- The integral variability matrix `ssaltVarMatrixInt` equals the closed-form `KMatrix`. -/
theorem ssaltVarMatrixInt_eq_KMatrix {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ : β + 1 ≠ 0)
    (h2β : 2 * β + 1 ≠ 0) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) :
    ssaltVarMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ = KMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  rw [ssaltVarMatrixInt_def, KMatrix, ssaltInfoMatrixInt_eq_JMatrix h2β hτ₁ hτ,
    ssaltXiVecInt_eq_xiVec hβ hτ₁ hτ]

/-- For any $\beta$ with $\beta + 1 \ne 0$ and $2\beta + 1 \ne 0$, and $0 < \tau_1 < \tau_2$,
the $2 \times 2$ variability matrix $\boldsymbol{K}_\beta(a_0, a_1)$ is positive semidefinite. -/
theorem posSemidef_KMatrix {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ : β + 1 ≠ 0)
    (h2β : 2 * β + 1 ≠ 0) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) :
    (KMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂).PosSemidef := by
  rw [← ssaltVarMatrixInt_eq_KMatrix hβ h2β hτ₁ hτ]
  exact posSemidef_ssaltVarMatrixInt hβ hτ₁ hτ

/-! ### 4. Joint Asymptotic Normality (Theorem 6 and Corollary 7) -/

/-- **Theorem 6 (`\label{teo:theo_6}`, Appendix F)**: joint asymptotic distribution of the MDPDE
$(\hat{a}_0^\beta, \hat{a}_1^\beta)^\top$ of $(a_0, a_1)^\top$ with fixed tuning parameter
$\beta \ge 0$ ($0 < \tau_1 < \tau_2$, $x_1 \ne x_2$):
$$\sqrt{N}\left((\hat{a}_0^\beta, \hat{a}_1^\beta)^\top - (a_0, a_1)^\top\right)
\xrightarrow[N \to \infty]{\mathscr{L}}
\mathcal{N}\left(\boldsymbol{0},
\boldsymbol{J}_\beta(a_0, a_1)^{-1} \boldsymbol{K}_\beta(a_0, a_1)
\boldsymbol{J}_\beta(a_0, a_1)^{-1}\right).$$ -/
theorem tendstoInDistribution_mdpde_joint
    {Ω Ω'' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} {D₀ : Set (EuclideanSpace ℝ (Fin 2))}
    {T : ℕ → Ω → ℝ} {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    {W : Ω'' → EuclideanSpace ℝ (Fin 2)}
    (hβ : 0 ≤ β) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) (hx : x₁ ≠ x₂)
    (hD₀ : IsCompact D₀) (hθ₀_int : !₂[a₀, a₁] ∈ interior D₀)
    (hindep : iIndepFun T P)
    (hlaw : ∀ k, HasLaw (T k)
      (ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂) P)
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) P) (hθ_in : ∀ N ω, θ_hat N ω ∈ D₀)
    (hθ_min : ∀ (N : ℕ) ω, IsMinOn (fun θ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (T k ω) θ) D₀ (θ_hat N ω))
    (hW : HasLaw W (multivariateGaussian 0
      ((JMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹ * KMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂ *
        (JMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹)) P'') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - !₂[a₀, a₁])) atTop W
      (fun _ ↦ P) P'' := by
  have hβ1 : β + 1 ≠ 0 := by linarith
  have h2β : 2 * β + 1 ≠ 0 := by linarith
  have hJ := posDef_JMatrix (a₀ := a₀) (a₁ := a₁) hβ1 hτ₁ hτ hx
  have hunit : IsUnit (ssaltInfoMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂).det := by
    rw [ssaltInfoMatrixInt_eq_JMatrix hβ1 hτ₁ hτ]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hJ.isUnit
  have hsymm : (JMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹.transpose =
      (JMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hJ.inv.isHermitian.eq
  have hW' : HasLaw W (multivariateGaussian 0
      ((ssaltInfoMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹ * ssaltVarMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ *
        (ssaltInfoMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹.transpose)) P'' := by
    rwa [ssaltInfoMatrixInt_eq_JMatrix hβ1 hτ₁ hτ,
      ssaltVarMatrixInt_eq_KMatrix hβ1 h2β hτ₁ hτ, hsymm]
  exact tendstoInDistribution_ssaltDPDE_joint_int hβ hτ₁ hτ hx hunit hD₀ hθ₀_int hindep hlaw
    hθ_meas hθ_in hθ_min hW'

/-- **Corollary 7 (Appendix G)**: joint asymptotic distribution of the MLE
$(\hat{a}_0^0, \hat{a}_1^0)^\top$ of $(a_0, a_1)^\top$ at $\beta = 0$
($0 < \tau_1 < \tau_2$, $x_1 \ne x_2$):
$$\sqrt{N}\left((\hat{a}_0^0, \hat{a}_1^0)^\top - (a_0, a_1)^\top\right)
\xrightarrow[N \to \infty]{\mathscr{L}}
\mathcal{N}\left(\boldsymbol{0}, \boldsymbol{J}_0(a_0, a_1)^{-1}\right).$$ -/
theorem tendstoInDistribution_mle_joint
    {Ω Ω'' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} {D₀ : Set (EuclideanSpace ℝ (Fin 2))}
    {T : ℕ → Ω → ℝ} {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    {W : Ω'' → EuclideanSpace ℝ (Fin 2)}
    (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) (hx : x₁ ≠ x₂)
    (hD₀ : IsCompact D₀) (hθ₀_int : !₂[a₀, a₁] ∈ interior D₀)
    (hindep : iIndepFun T P)
    (hlaw : ∀ k, HasLaw (T k)
      (ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂) P)
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) P) (hθ_in : ∀ N ω, θ_hat N ω ∈ D₀)
    (hθ_min : ∀ (N : ℕ) ω, IsMinOn (fun θ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      ssaltDPDCriterionSingle 0 x₁ x₂ τ₁ τ₂ (T k ω) θ) D₀ (θ_hat N ω))
    (hW : HasLaw W (multivariateGaussian 0 (JMatrix_zero a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹) P'') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - !₂[a₀, a₁])) atTop W
      (fun _ ↦ P) P'' := by
  have hunit : IsUnit (JMatrix_zero a₀ a₁ x₁ x₂ τ₁ τ₂).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_JMatrix_zero hτ₁ hτ hx).isUnit
  have hW' : HasLaw W (multivariateGaussian 0
      ((JMatrix 0 a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹ * KMatrix 0 a₀ a₁ x₁ x₂ τ₁ τ₂ *
        (JMatrix 0 a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹)) P'' := by
    rwa [JMatrix_zero_eq, KMatrix_zero_eq, Matrix.nonsing_inv_mul _ hunit, one_mul]
  exact tendstoInDistribution_mdpde_joint le_rfl hτ₁ hτ hx hD₀ hθ₀_int hindep hlaw
    hθ_meas hθ_in hθ_min hW'

/-! ### 5. Body vs. Appendix F/G Discrepancy Analysis for Theorem 6 and Corollary 7 -/

/-- The formula for $J_{\tau_1, \tau_2}^\beta(a_0, a_1)$ as printed in the body of Theorem 6
(`Main_Exponential_MPDE.tex` lines 761–769), which includes an extra factor of $\tau_2$ on the
linear term $\frac{2\tau_2}{\lambda_2}(\beta+1)\tau_2$ in line 765 (compared with the Appendix F
derivation on line 2275 and Corollary 7 on line 811). -/
@[expose] noncomputable def J12_a0a1PaperBody (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  let L := ssaltScoreShiftL lam₁ lam₂ τ₁
  let LStar := ssaltScoreShiftLStar lam₁ lam₂ x₁ x₂ τ₁
  LStar * L * (1 / (lam₂ ^ β * (β + 1))) * Real.exp (-(h / lam₂) * (β + 1)) *
      (Real.exp (-(τ₁ / lam₂) * (β + 1)) - Real.exp (-(τ₂ / lam₂) * (β + 1))) +
    x₂ * (1 / (lam₂ ^ β * (β + 1) ^ 3)) * Real.exp (-(h / lam₂) * (β + 1)) *
      (Real.exp (-(τ₁ / lam₂) * (β + 1)) *
          (((τ₁ / lam₂) * (β + 1)) ^ 2 + (2 * τ₁ / lam₂) * (β + 1) + 2) -
        Real.exp (-(τ₂ / lam₂) * (β + 1)) *
          (((τ₂ / lam₂) * (β + 1)) ^ 2 + (2 * τ₂ / lam₂) * (β + 1) * τ₂ + 2)) +
    (LStar + x₂ * L) * (1 / (lam₂ ^ β * (β + 1) ^ 2)) * Real.exp (-(h / lam₂) * (β + 1)) *
      (Real.exp (-(τ₁ / lam₂) * (β + 1)) * ((τ₁ / lam₂) * (β + 1) + 1) -
        Real.exp (-(τ₂ / lam₂) * (β + 1)) * ((τ₂ / lam₂) * (β + 1) + 1))

/-- Exact discrepancy between the true integral `J12_a0a1` (Appendix F line 2275) and the
Theorem 6 body display `J12_a0a1PaperBody` (`Main_Exponential_MPDE.tex` line 765). -/
theorem J12_a0a1_sub_J12_a0a1PaperBody (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) (hβ : β + 1 ≠ 0) :
    J12_a0a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ - J12_a0a1PaperBody β a₀ a₁ x₁ x₂ τ₁ τ₂ =
      x₂ * (1 / (ssaltScale a₀ a₁ x₂ ^ β * (β + 1) ^ 3)) *
        Real.exp (-(ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ /
          ssaltScale a₀ a₁ x₂) * (β + 1)) *
        Real.exp (-(τ₂ / ssaltScale a₀ a₁ x₂) * (β + 1)) *
        ((2 * τ₂ / ssaltScale a₀ a₁ x₂) * (β + 1) * (τ₂ - 1)) := by
  unfold J12_a0a1 J12_a0a1PaperBody
  dsimp only
  have hpow : ssaltScale a₀ a₁ x₂ ^ β ≠ 0 :=
    (Real.rpow_pos_of_pos (ssaltScale_pos a₀ a₁ x₂) β).ne'
  field_simp [hβ, hpow]
  ring

/-- Counterexample on the paper's Section 5 simulation design ($\beta = 1 > 0, a_0 = 3.5,
a_1 = -1 < 0, x_1 = 1 < x_2 = 2, 0 < \tau_1 = 10 < \tau_2 = 33$) showing that the Theorem 6
body display `J12_a0a1PaperBody` (`Main_Exponential_MPDE.tex` line 765) does not equal the
defining second-stage cross score integral. -/
theorem J12_a0a1_paperBody_ne_integral :
    J12_a0a1PaperBody 1 (7 / 2) (-1) 1 2 10 33 ≠
      (∫ t in (10 : ℝ)..33, score2_a0 (ssaltScale (7 / 2) (-1) 1) (ssaltScale (7 / 2) (-1) 2) 10 t *
        score2_a1 (ssaltScale (7 / 2) (-1) 1) (ssaltScale (7 / 2) (-1) 2) 1 2 10 t *
        expBranchPdf (ssaltScale (7 / 2) (-1) 2)
          (t + ceShift (ssaltScale (7 / 2) (-1) 1) (ssaltScale (7 / 2) (-1) 2) 10) ^
            ((1 : ℝ) + 1)) := by
  rw [integral_score2_a0_mul_score2_a1_rpow_eq_J12_a0a1 1 (7 / 2) (-1) 1 2 10 33 (by norm_num)]
  intro hEq
  have hsub : J12_a0a1 1 (7 / 2) (-1) 1 2 10 33 -
      J12_a0a1PaperBody 1 (7 / 2) (-1) 1 2 10 33 = 0 :=
    sub_eq_zero.mpr hEq.symm
  rw [J12_a0a1_sub_J12_a0a1PaperBody 1 (7 / 2) (-1) 1 2 10 33 (by norm_num)] at hsub
  have hlam₂ : 0 < ssaltScale (7 / 2) (-1) 2 := ssaltScale_pos (7 / 2) (-1) 2
  have hpos : 0 < (2 : ℝ) * (1 / (ssaltScale (7 / 2) (-1) 2 ^ (1 : ℝ) * (1 + 1) ^ 3)) *
      Real.exp (-(ceShift (ssaltScale (7 / 2) (-1) 1) (ssaltScale (7 / 2) (-1) 2) 10 /
        ssaltScale (7 / 2) (-1) 2) * (1 + 1)) *
      Real.exp (-(33 / ssaltScale (7 / 2) (-1) 2) * (1 + 1)) *
      ((2 * 33 / ssaltScale (7 / 2) (-1) 2) * (1 + 1) * (33 - 1)) := by
    positivity
  linarith

/-- The formula for $J_{\tau_2}^\beta(a_0, a_1)$ as printed in Theorem 6
(`Main_Exponential_MPDE.tex` line 775), Corollary 7 (line 821), and Appendix F (line 2285), which
contains a double minus sign $\exp\left(-\left(-\frac{\tau_2+h}{\lambda_2}\right)(1+\beta)\right)$
in the exponent (compared with the single minus sign in Appendix G line 2320). -/
@[expose] noncomputable def J2_a0a1PaperBody (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  ((τ₂ / lam₂) * x₂ + (τ₁ / lam₁) * x₁ - (τ₁ / lam₂) * x₂) * ((τ₂ + h) / lam₂) *
    Real.exp (-(-((τ₂ + h) / lam₂)) * (1 + β))

/-- Counterexample on the paper's Section 5 simulation design ($\beta = 1 > 0, a_0 = 3.5,
a_1 = -1 < 0, x_1 = 1 < x_2 = 2, 0 < \tau_1 = 10 < \tau_2 = 33$) showing that the double-minus
formula `J2_a0a1PaperBody` (`Main_Exponential_MPDE.tex` lines 775, 821, 2285) does not equal the
true censoring-atom cross score product. -/
theorem J2_a0a1_paperBody_ne_scoreSurv_product :
    J2_a0a1PaperBody 1 (7 / 2) (-1) 1 2 10 33 ≠
      scoreSurv_a0 (ssaltScale (7 / 2) (-1) 1) (ssaltScale (7 / 2) (-1) 2) 10 33 *
        scoreSurv_a1 (ssaltScale (7 / 2) (-1) 1) (ssaltScale (7 / 2) (-1) 2) 1 2 10 33 *
        ssaltSurvivalMass (ssaltScale (7 / 2) (-1) 1) (ssaltScale (7 / 2) (-1) 2) 10 33 ^
          ((1 : ℝ) + 1) := by
  rw [scoreSurv_a0_mul_scoreSurv_a1_rpow_eq_J2_a0a1]
  unfold J2_a0a1PaperBody J2_a0a1
  dsimp only
  intro hEq
  have hlam₁ : 0 < ssaltScale (7 / 2) (-1) 1 := ssaltScale_pos (7 / 2) (-1) 1
  have hlam₂ : 0 < ssaltScale (7 / 2) (-1) 2 := ssaltScale_pos (7 / 2) (-1) 2
  have hc1 : 0 < (33 / ssaltScale (7 / 2) (-1) 2) * 2 +
      (10 / ssaltScale (7 / 2) (-1) 1) * 1 - (10 / ssaltScale (7 / 2) (-1) 2) * 2 := by
    have : (33 / ssaltScale (7 / 2) (-1) 2) * 2 + (10 / ssaltScale (7 / 2) (-1) 1) * 1 -
        (10 / ssaltScale (7 / 2) (-1) 2) * 2 =
        46 / ssaltScale (7 / 2) (-1) 2 + 10 / ssaltScale (7 / 2) (-1) 1 := by ring
    rw [this]
    positivity
  have hc2 : 0 < (33 + ceShift (ssaltScale (7 / 2) (-1) 1)
      (ssaltScale (7 / 2) (-1) 2) 10) / ssaltScale (7 / 2) (-1) 2 := by
    rw [tau2_add_ceShift_div_eq hlam₁.ne' hlam₂.ne']
    have : (33 : ℝ) / ssaltScale (7 / 2) (-1) 2 + 10 / ssaltScale (7 / 2) (-1) 1 -
        10 / ssaltScale (7 / 2) (-1) 2 =
        23 / ssaltScale (7 / 2) (-1) 2 + 10 / ssaltScale (7 / 2) (-1) 1 := by ring
    rw [this]
    positivity
  have hexp_lt : Real.exp (-((33 + ceShift (ssaltScale (7 / 2) (-1) 1)
        (ssaltScale (7 / 2) (-1) 2) 10) / ssaltScale (7 / 2) (-1) 2) * (1 + 1)) <
      Real.exp (-(-((33 + ceShift (ssaltScale (7 / 2) (-1) 1)
        (ssaltScale (7 / 2) (-1) 2) 10) / ssaltScale (7 / 2) (-1) 2)) * (1 + 1)) := by
    rw [Real.exp_lt_exp]
    linarith
  have hprod_lt := mul_lt_mul_of_pos_left hexp_lt (mul_pos hc1 hc2)
  linarith

end Papers.arxiv_2506_04445

end
