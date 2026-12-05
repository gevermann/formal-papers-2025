module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Felipe, M. Jaenada, P. Miranda, L. Pardo, "Robust tests for log-logistic models based on
minimum density power divergence estimators", arXiv:2503.14447 (v1),
https://arxiv.org/abs/2503.14447. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2503_14447.LogLogisticIntegrals

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Log-Logistic DPD Score Functions and Estimating Equations

This module formalizes the minimum density power divergence (DPD) score functions for the
log-logistic scale and shape parameters $(\alpha, \beta)$, their sample averages, their closed-form
expressions (Propositions 3 and 4 of `TestWaldLL.tex`), and the
derivative-of-integral identities for the score-moment vector $\xi_\tau(\alpha, \beta)$.

## Main declarations

- **DPD score functions & sample averages**: `dpdScoreAlpha`, `dpdScoreBeta`, `dpdScoreVec`,
  `dpdScoreAvgAlpha`, `dpdScoreAvgBeta`, `dpdScoreAvgVec`, `measurable_logPdfDerivAlpha`,
  `measurable_logPdfDerivBeta`, `measurable_dpdScoreAlpha`, `measurable_dpdScoreBeta`,
  `measurable_dpdScoreVec`, `dpdScoreAvgVec_eq_inv_smul_sum`.
- **Closed-form scores & parameter derivatives**: `dpdScoreAlpha_eq_integral_sub`,
  `dpdScoreAlpha_eq_paper`, `hasDerivAt_integral_logLogisticPDFReal_rpow_alpha`,
  `deriv_integral_logLogisticPDFReal_rpow_alpha`,
  `hasDerivAt_setIntegral_logLogisticPDFReal_rpow_alpha`, `dpdScoreBeta_eq_integral_sub`,
  `dpdScoreBeta_eq_repaired`, `hasDerivAt_integral_logLogisticPDFReal_rpow_beta`,
  `deriv_integral_logLogisticPDFReal_rpow_beta`,
  `hasDerivAt_setIntegral_logLogisticPDFReal_rpow_beta`, `dpdScoreBetaPaper`,
  `dpdScoreBetaPaper_ne_dpdScoreBeta_of_pos`, `dpdScoreBetaPaper_ne_dpdScoreBeta_witness`.

## Source correspondence

* `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section 4.1):
  - Proposition `\label{prop:score_alpha}` (lines 564–576) and proof (lines 620–627):
    `dpdScoreAlpha_eq_integral_sub`, `dpdScoreAlpha_eq_paper`,
    `hasDerivAt_integral_logLogisticPDFReal_rpow_alpha`.
  - Proposition `\label{prop:score_beta}` (lines 633–655) and proof (lines 678–690):
    `dpdScoreBeta_eq_integral_sub`, `dpdScoreBeta_eq_repaired`,
    `hasDerivAt_integral_logLogisticPDFReal_rpow_beta`.

## Formalization Notes

* In `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section 4.1,
  Proposition `\label{prop:score_beta}`, lines 651–653 and proof display lines 688–690), the
  displayed formula for $u_\tau(x, \beta)$ (`dpdScoreBetaPaper`) prints
  $\psi((\beta\tau - \tau + \beta)/\beta) - \psi((\beta\tau - \tau + \beta)/\beta)$ (cancelling
  to zero) instead of
  $\psi((\beta\tau - \tau + \beta)/\beta) - \psi((\beta\tau + \tau + \beta)/\beta)$. Refuted by
  `dpdScoreBetaPaper_ne_dpdScoreBeta_of_pos` and `dpdScoreBetaPaper_ne_dpdScoreBeta_witness`, and
  repaired in `dpdScoreBeta_eq_repaired`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_14447

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace

/-! ### 1. DPD Score Functions & Sample Score Averages -/

/-- DPD score function $u_\tau(x, \alpha)$ with respect to the scale parameter $\alpha$. -/
def dpdScoreAlpha (τ α β x : ℝ) : ℝ :=
  logPdfDerivAlpha α β x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ - xiAlpha τ α β
/-- Definitional unfolding of `dpdScoreAlpha`. -/
theorem dpdScoreAlpha_def (τ α β x : ℝ) :
    dpdScoreAlpha τ α β x =
      logPdfDerivAlpha α β x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ -
        xiAlpha τ α β := by rfl
@[simp] theorem dpdScoreAlpha_zero (α β x : ℝ) :
    dpdScoreAlpha 0 α β x = logPdfDerivAlpha α β x := by simp [dpdScoreAlpha_def]

/-- DPD score function $u_\tau(x, \beta)$ with respect to the shape parameter $\beta$. -/
def dpdScoreBeta (τ α β x : ℝ) : ℝ :=
  logPdfDerivBeta α β x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ - xiBeta τ α β
/-- Definitional unfolding of `dpdScoreBeta`. -/
theorem dpdScoreBeta_def (τ α β x : ℝ) :
    dpdScoreBeta τ α β x =
      logPdfDerivBeta α β x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ -
        xiBeta τ α β := by rfl
@[simp] theorem dpdScoreBeta_zero (α β x : ℝ) :
    dpdScoreBeta 0 α β x = logPdfDerivBeta α β x := by simp [dpdScoreBeta_def]

/-- Bivariate DPD score vector `(u_τ(x, α), u_τ(x, β))` in `EuclideanSpace ℝ (Fin 2)`. -/
def dpdScoreVec (τ α β x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[dpdScoreAlpha τ α β x, dpdScoreBeta τ α β x]
/-- Definitional unfolding of `dpdScoreVec`. -/
theorem dpdScoreVec_def (τ α β x : ℝ) :
    dpdScoreVec τ α β x = !₂[dpdScoreAlpha τ α β x, dpdScoreBeta τ α β x] := by rfl
@[simp] theorem dpdScoreVec_zero_apply (τ α β x : ℝ) :
    dpdScoreVec τ α β x 0 = dpdScoreAlpha τ α β x := by rfl
@[simp] theorem dpdScoreVec_one_apply (τ α β x : ℝ) :
    dpdScoreVec τ α β x 1 = dpdScoreBeta τ α β x := by rfl

/-- Sample average $U_\tau(\alpha) = \frac{1}{n} \sum_{i=1}^n u_\tau(X_i, \alpha)$ of the scale
DPD score. -/
def dpdScoreAvgAlpha (τ α β : ℝ) {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, dpdScoreAlpha τ α β (X i)
/-- Definitional unfolding of `dpdScoreAvgAlpha`. -/
theorem dpdScoreAvgAlpha_def (τ α β : ℝ) {n : ℕ} (X : Fin n → ℝ) :
    dpdScoreAvgAlpha τ α β X = (n : ℝ)⁻¹ * ∑ i : Fin n, dpdScoreAlpha τ α β (X i) := by rfl

/-- Sample average $U_\tau(\beta) = \frac{1}{n} \sum_{i=1}^n u_\tau(X_i, \beta)$ of the shape
DPD score. -/
def dpdScoreAvgBeta (τ α β : ℝ) {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, dpdScoreBeta τ α β (X i)
/-- Definitional unfolding of `dpdScoreAvgBeta`. -/
theorem dpdScoreAvgBeta_def (τ α β : ℝ) {n : ℕ} (X : Fin n → ℝ) :
    dpdScoreAvgBeta τ α β X = (n : ℝ)⁻¹ * ∑ i : Fin n, dpdScoreBeta τ α β (X i) := by rfl

/-- Bivariate sample average DPD score vector `(U_τ(α), U_τ(β))` in `EuclideanSpace ℝ (Fin 2)`. -/
def dpdScoreAvgVec (τ α β : ℝ) {n : ℕ} (X : Fin n → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[dpdScoreAvgAlpha τ α β X, dpdScoreAvgBeta τ α β X]
/-- Definitional unfolding of `dpdScoreAvgVec`. -/
theorem dpdScoreAvgVec_def (τ α β : ℝ) {n : ℕ} (X : Fin n → ℝ) :
    dpdScoreAvgVec τ α β X = !₂[dpdScoreAvgAlpha τ α β X, dpdScoreAvgBeta τ α β X] := by rfl
@[simp] theorem dpdScoreAvgVec_zero_apply (τ α β : ℝ) {n : ℕ} (X : Fin n → ℝ) :
    dpdScoreAvgVec τ α β X 0 = dpdScoreAvgAlpha τ α β X := by rfl
@[simp] theorem dpdScoreAvgVec_one_apply (τ α β : ℝ) {n : ℕ} (X : Fin n → ℝ) :
    dpdScoreAvgVec τ α β X 1 = dpdScoreAvgBeta τ α β X := by rfl

/-- Measurability of `logPdfDerivAlpha α β`. -/
@[fun_prop] theorem measurable_logPdfDerivAlpha (α β : ℝ) : Measurable (logPdfDerivAlpha α β) := by
  rw [show logPdfDerivAlpha α β = fun x ↦ β * (x ^ β - α ^ β) / (α * (x ^ β + α ^ β)) from
    funext (logPdfDerivAlpha_def α β)]
  fun_prop

/-- Measurability of `logPdfDerivBeta α β`. -/
@[fun_prop] theorem measurable_logPdfDerivBeta (α β : ℝ) : Measurable (logPdfDerivBeta α β) := by
  rw [show logPdfDerivBeta α β = fun x ↦ Real.log (x / α) * (α ^ β - x ^ β) / (α ^ β + x ^ β) +
    1 / β from funext (logPdfDerivBeta_def α β)]
  fun_prop

/-- Measurability of `dpdScoreAlpha τ α β`. -/
@[fun_prop] theorem measurable_dpdScoreAlpha (τ α β : ℝ) : Measurable (dpdScoreAlpha τ α β) := by
  rw [show dpdScoreAlpha τ α β = fun x ↦ logPdfDerivAlpha α β x *
    (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ - xiAlpha τ α β from
    funext (dpdScoreAlpha_def τ α β)]
  have h1 := measurable_logPdfDerivAlpha α β; fun_prop

/-- Measurability of `dpdScoreBeta τ α β`. -/
@[fun_prop] theorem measurable_dpdScoreBeta (τ α β : ℝ) : Measurable (dpdScoreBeta τ α β) := by
  rw [show dpdScoreBeta τ α β = fun x ↦ logPdfDerivBeta α β x *
    (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ - xiBeta τ α β from
    funext (dpdScoreBeta_def τ α β)]
  have h1 := measurable_logPdfDerivBeta α β; fun_prop

/-- Measurability of `dpdScoreVec τ α β`. -/
@[fun_prop] theorem measurable_dpdScoreVec (τ α β : ℝ) : Measurable (dpdScoreVec τ α β) := by
  rw [show dpdScoreVec τ α β = fun x ↦ WithLp.toLp 2
    ![dpdScoreAlpha τ α β x, dpdScoreBeta τ α β x] from funext (dpdScoreVec_def τ α β)]
  refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  fin_cases i
  · simpa using measurable_dpdScoreAlpha τ α β
  · simpa using measurable_dpdScoreBeta τ α β

/-- The sample average DPD score vector equals `(n : ℝ)⁻¹ • ∑ i : Fin n, dpdScoreVec τ α β (X i)`.
-/
theorem dpdScoreAvgVec_eq_inv_smul_sum (τ α β : ℝ) {n : ℕ} (X : Fin n → ℝ) :
    dpdScoreAvgVec τ α β X = (n : ℝ)⁻¹ • ∑ i : Fin n, dpdScoreVec τ α β (X i) := by
  ext i; rw [PiLp.smul_apply, smul_eq_mul]
  change _ = (n : ℝ)⁻¹ * (WithLp.ofLp (∑ j : Fin n, dpdScoreVec τ α β (X j))) i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  fin_cases i <;> simp [dpdScoreAvgAlpha_def, dpdScoreAvgBeta_def]

/-! ### 2. Scale DPD Score Identity and Parameter Derivative -/

/-- Integral-subtraction form of `dpdScoreAlpha` for `0 < α`, `0 < β`, `0 ≤ τ`, and
`dpdMomentCondition β τ`. -/
theorem dpdScoreAlpha_eq_integral_sub {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) (x : ℝ) :
    dpdScoreAlpha τ α β x =
      logPdfDerivAlpha α β x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ -
        ∫ y in Set.Ioi (0 : ℝ),
          logPdfDerivAlpha α β y * (TauCeti.Probability.logLogisticPDFReal α β y) ^ (1 + τ) := by
  rw [dpdScoreAlpha_def, integral_logPdfDerivAlpha_mul_rpow hα hβ hτ hmom]

/-- Explicit rational-power formula for `dpdScoreAlpha τ α β x` when `α, β, x > 0` and `0 ≤ τ`. -/
theorem dpdScoreAlpha_eq_paper {α β x τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x)
    (hτ : 0 ≤ τ) :
    dpdScoreAlpha τ α β x =
      β * (-α ^ β + x ^ β) * β ^ τ * α ^ (β * τ) * x ^ ((β - 1) * τ) /
          (α * (α ^ β + x ^ β) ^ (2 * τ + 1)) +
        (1 / (1 + τ)) * (τ / α) * (β / α) ^ τ *
          ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) := by
  have hxα_pos : 0 < x ^ β + α ^ β :=
    add_pos (Real.rpow_pos_of_pos hx β) (Real.rpow_pos_of_pos hα β)
  have hden_pow : (α ^ β + x ^ β) ^ (2 * τ + 1) = (x ^ β + α ^ β) ^ (2 * τ) * (x ^ β + α ^ β) :=
    by rw [add_comm (α ^ β), Real.rpow_add_one hxα_pos.ne']
  have hba : (β / α) ^ (τ + 1) = (β / α) ^ τ * (β / α) :=
    Real.rpow_add_one (div_pos hβ hα).ne' τ
  have h1τ : (1 : ℝ) + τ ≠ 0 := by linarith
  have hαne : α ≠ 0 := hα.ne'; have hβne : β ≠ 0 := hβ.ne'; have hβτ : β + τ * β ≠ 0 := by nlinarith
  have hxα_ne : x ^ β + α ^ β ≠ 0 := hxα_pos.ne'
  have hxα_pow_ne : (x ^ β + α ^ β) ^ (2 * τ) ≠ 0 := (Real.rpow_pos_of_pos hxα_pos _).ne'
  rw [dpdScoreAlpha_def, logPdfDerivAlpha_def, logLogisticPDFReal_rpow_eq_paper hα hβ hx,
    xiAlpha_def, hden_pow, hba, mul_comm β τ, mul_comm (β - 1) τ]; field_simp; ring

/-- Derivative of `a ↦ (β / a) ^ τ * Β(llBetaP β τ, llBetaQ β τ)` with respect to `a` at
`α > 0` for `β > 0` and `0 ≤ τ`, equaling `(1 + τ) * xiAlpha τ α β`. -/
theorem hasDerivAt_integral_logLogisticPDFReal_rpow_alpha {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) :
    HasDerivAt (fun a ↦ (β / a) ^ τ * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ))
      ((1 + τ) * xiAlpha τ α β) α := by
  have hdiv : HasDerivAt (fun a : ℝ ↦ β / a) (-β / α ^ 2) α := by
    have h := (hasDerivAt_id α).inv hα.ne' |>.const_mul β
    refine (h.congr_of_eventuallyEq
      (Eventually.of_forall fun a ↦ by simp [div_eq_mul_inv])).congr_deriv ?_
    simp [div_eq_mul_inv]
  have hrpow : HasDerivAt (fun a : ℝ ↦ (β / a) ^ τ)
      (τ * (β / α) ^ (τ - 1) * (-β / α ^ 2)) α :=
    (hdiv.rpow_const (p := τ) (Or.inl (div_pos hβ hα).ne')).congr_deriv (by ring)
  refine (hrpow.mul_const (ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ))).congr_deriv ?_
  have hba_sub : (β / α) ^ (τ - 1) = (β / α) ^ τ / (β / α) :=
    Real.rpow_sub_one (div_pos hβ hα).ne' τ
  have hba_add : (β / α) ^ (τ + 1) = (β / α) ^ τ * (β / α) :=
    Real.rpow_add_one (div_pos hβ hα).ne' τ
  have h1τ : (1 : ℝ) + τ ≠ 0 := by linarith
  have hαne : α ≠ 0 := hα.ne'; have hβne : β ≠ 0 := hβ.ne'; have hβτ : β + τ * β ≠ 0 := by nlinarith
  rw [xiAlpha_def, hba_sub, hba_add]; field_simp

/-- Identification of `(1 + τ)⁻¹ * deriv (fun a ↦ (β / a) ^ τ * Β(...)) α` with `xiAlpha τ α β`
for `α > 0`, `β > 0`, and `0 ≤ τ`. -/
theorem deriv_integral_logLogisticPDFReal_rpow_alpha {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) :
    (1 + τ)⁻¹ * deriv (fun a ↦ (β / a) ^ τ * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ))
        α = xiAlpha τ α β := by
  have h1τ : (1 : ℝ) + τ ≠ 0 := by linarith
  rw [(hasDerivAt_integral_logLogisticPDFReal_rpow_alpha hα hβ hτ).deriv, inv_mul_cancel_left₀ h1τ]

/-- Derivative of `a ↦ ∫ x in Ioi 0, (logLogisticPDFReal a β x) ^ (1 + τ)` at `α > 0` for
`β > 0`, `0 ≤ τ`, and `dpdMomentCondition β τ`. -/
theorem hasDerivAt_setIntegral_logLogisticPDFReal_rpow_alpha {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β τ) :
    HasDerivAt
      (fun a ↦ ∫ x in Set.Ioi (0 : ℝ), (TauCeti.Probability.logLogisticPDFReal a β x) ^ (1 + τ))
      ((1 + τ) * xiAlpha τ α β) α := by
  refine (hasDerivAt_integral_logLogisticPDFReal_rpow_alpha hα hβ hτ).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hα] with a ha
  exact integral_logLogisticPDFReal_rpow_one_add ha hβ hτ hmom

/-! ### 3. Shape DPD Score Identity, Parameter Derivative, and Erratum Witness -/

/-- Integral-subtraction form of `dpdScoreBeta` for `0 < α`, `0 < β`, `0 ≤ τ`, and
`dpdMomentCondition β τ`. -/
theorem dpdScoreBeta_eq_integral_sub {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) (x : ℝ) :
    dpdScoreBeta τ α β x =
      logPdfDerivBeta α β x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ -
        ∫ y in Set.Ioi (0 : ℝ),
          logPdfDerivBeta α β y * (TauCeti.Probability.logLogisticPDFReal α β y) ^ (1 + τ) := by
  rw [dpdScoreBeta_def, integral_logPdfDerivBeta_mul_rpow hα hβ hτ hmom]

/-- Explicit repaired closed-form formula for `dpdScoreBeta τ α β x` when `α, β, x > 0` and
`0 ≤ τ`. -/
theorem dpdScoreBeta_eq_repaired {α β x τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x)
    (hτ : 0 ≤ τ) :
    dpdScoreBeta τ α β x =
      (Real.log (x / α) * ((α ^ β - x ^ β) / (α ^ β + x ^ β)) + 1 / β) *
          (β ^ τ * α ^ (β * τ) * x ^ ((β - 1) * τ) / (α ^ β + x ^ β) ^ (2 * τ)) -
        (1 / (1 + τ)) *
          ((τ / α) * (β / α) ^ (τ - 1) *
              ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) +
            (β / α) ^ τ * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
              (τ / β ^ 2) * (Real.digamma (llBetaQ β τ) - Real.digamma (llBetaP β τ))) := by
  have h1τ : (1 : ℝ) + τ ≠ 0 := by linarith
  have hαne : α ≠ 0 := hα.ne'; have hβne : β ≠ 0 := hβ.ne'
  have hατ : α ^ τ ≠ 0 := (Real.rpow_pos_of_pos hα τ).ne'
  have hβsub : β ^ (τ - 1) = β ^ τ / β := Real.rpow_sub_one hβne τ
  have hαsub : α ^ (τ - 1) = α ^ τ / α := Real.rpow_sub_one hαne τ
  rw [dpdScoreBeta_def, logPdfDerivBeta_def, logLogisticPDFReal_rpow_eq_paper hα hβ hx,
    xiBeta_def, Real.div_rpow hβ.le hα.le (τ - 1), Real.div_rpow hβ.le hα.le τ,
    hβsub, hαsub, mul_div_assoc (Real.log (x / α)), add_comm (x ^ β) (α ^ β),
    mul_comm τ β, mul_comm τ (β - 1)]
  field_simp

/-- Derivative of `b ↦ (b / α) ^ τ * Β(llBetaP b τ, llBetaQ b τ)` with respect to `b` at
`β > 0` for `α > 0`, `0 ≤ τ`, and `dpdMomentCondition β τ`, equaling `(1 + τ) * xiBeta τ α β`. -/
theorem hasDerivAt_integral_logLogisticPDFReal_rpow_beta {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β τ) :
    HasDerivAt (fun b ↦ (b / α) ^ τ * ProbabilityTheory.beta (llBetaP b τ) (llBetaQ b τ))
      ((1 + τ) * xiBeta τ α β) β := by
  have hp := llBetaP_pos hβ hτ; have hq := llBetaQ_pos hβ hmom
  have h1 : HasDerivAt (fun b : ℝ ↦ (b / α) ^ τ) (τ * (β / α) ^ (τ - 1) * α⁻¹) β :=
    (((hasDerivAt_id β).div_const α).rpow_const (p := τ)
      (Or.inl (div_pos hβ hα).ne')).congr_deriv (by simp; ring)
  have hg : HasDerivAt (fun b : ℝ ↦ τ / b - τ / β) (-τ / β ^ 2) β := by
    have h := ((hasDerivAt_const β τ).div (hasDerivAt_id β) hβ.ne').sub_const (τ / β)
    refine h.congr_deriv ?_; simp [neg_div]
  have hshift := hasDerivAt_beta_shift (llBetaP β τ) (llBetaQ β τ) hp hq
  rw [show (0 : ℝ) = τ / β - τ / β from (sub_self _).symm] at hshift
  have hcomp := hshift.comp β hg
  have hev : (fun b : ℝ ↦ ProbabilityTheory.beta (llBetaP b τ) (llBetaQ b τ)) =ᶠ[𝓝 β]
      fun b : ℝ ↦ ProbabilityTheory.beta (llBetaP β τ + (τ / b - τ / β))
        (llBetaQ β τ - (τ / b - τ / β)) := by
    filter_upwards [Ioi_mem_nhds hβ] with b (hb : 0 < b)
    rw [llBetaP_eq hb.ne', llBetaP_eq hβ.ne', llBetaQ_eq hb.ne', llBetaQ_eq hβ.ne']; ring_nf
  have h2 : HasDerivAt (fun b : ℝ ↦ ProbabilityTheory.beta (llBetaP b τ) (llBetaQ b τ))
      (ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
        (Real.digamma (llBetaP β τ) - Real.digamma (llBetaQ β τ)) * (-τ / β ^ 2)) β :=
    hcomp.congr_of_eventuallyEq hev
  refine (h1.mul h2).congr_deriv ?_
  have h1τ : (1 : ℝ) + τ ≠ 0 := by linarith
  have hαne : α ≠ 0 := hα.ne'; have hβne : β ≠ 0 := hβ.ne'
  have hατ : α ^ τ ≠ 0 := (Real.rpow_pos_of_pos hα τ).ne'
  rw [xiBeta_def, Real.div_rpow hβ.le hα.le (τ - 1), Real.div_rpow hβ.le hα.le τ,
    Real.rpow_sub_one hβne τ, Real.rpow_sub_one hαne τ]
  field_simp; ring

/-- Identification of `(1 + τ)⁻¹ * deriv (fun b ↦ (b / α) ^ τ * Β(...)) β` with `xiBeta τ α β`
for `α > 0`, `β > 0`, `0 ≤ τ`, and `dpdMomentCondition β τ`. -/
theorem deriv_integral_logLogisticPDFReal_rpow_beta {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β τ) :
    (1 + τ)⁻¹ *
        deriv (fun b ↦ (b / α) ^ τ * ProbabilityTheory.beta (llBetaP b τ) (llBetaQ b τ)) β =
      xiBeta τ α β := by
  have h1τ : (1 : ℝ) + τ ≠ 0 := by linarith
  rw [(hasDerivAt_integral_logLogisticPDFReal_rpow_beta hα hβ hτ hmom).deriv,
    inv_mul_cancel_left₀ h1τ]

/-- Derivative of `b ↦ ∫ x in Ioi 0, (logLogisticPDFReal α b x) ^ (1 + τ)` at `β > 0` for
`α > 0`, `0 ≤ τ`, and `dpdMomentCondition β τ`. -/
theorem hasDerivAt_setIntegral_logLogisticPDFReal_rpow_beta {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β τ) :
    HasDerivAt
      (fun b ↦ ∫ x in Set.Ioi (0 : ℝ), (TauCeti.Probability.logLogisticPDFReal α b x) ^ (1 + τ))
      ((1 + τ) * xiBeta τ α β) β := by
  refine (hasDerivAt_integral_logLogisticPDFReal_rpow_beta hα hβ hτ hmom).congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (fun b : ℝ ↦ 1 + τ - τ / b) β :=
    continuousAt_const.sub (continuousAt_const.div continuousAt_id hβ.ne')
  have hmom_ev : ∀ᶠ b in 𝓝 β, dpdMomentCondition b τ := by
    have hlim : ∀ᶠ b in 𝓝 β, 0 < 1 + τ - τ / b :=
      hcont.eventually (Ioi_mem_nhds (dpdMomentCondition_iff β τ |>.mp hmom))
    exact hlim.mono fun b hb ↦ (dpdMomentCondition_iff b τ).mpr hb
  filter_upwards [Ioi_mem_nhds hβ, hmom_ev] with b hb hbm
  exact integral_logLogisticPDFReal_rpow_one_add hα hb hτ hbm

/-- Literal formula for $u_\tau(x, \beta)$ printed in Proposition `\ref{prop:score_beta}`
(lines 640–653) of `TestWaldLL.tex`, where both digamma
arguments equal `llBetaQ β τ`. -/
def dpdScoreBetaPaper (τ α β x : ℝ) : ℝ :=
  (Real.log (x / α) * ((α ^ β - x ^ β) / (α ^ β + x ^ β)) + 1 / β) *
      (β ^ τ * α ^ (β * τ) * x ^ ((β - 1) * τ) / (α ^ β + x ^ β) ^ (2 * τ)) -
    (1 / (1 + τ)) *
      ((τ / α) * (β / α) ^ (τ - 1) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) +
        (β / α) ^ τ * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
          (τ / β ^ 2) * (Real.digamma (llBetaQ β τ) - Real.digamma (llBetaQ β τ)))

/-- Definitional unfolding of `dpdScoreBetaPaper`. -/
theorem dpdScoreBetaPaper_def (τ α β x : ℝ) :
    dpdScoreBetaPaper τ α β x =
      (Real.log (x / α) * ((α ^ β - x ^ β) / (α ^ β + x ^ β)) + 1 / β) *
          (β ^ τ * α ^ (β * τ) * x ^ ((β - 1) * τ) / (α ^ β + x ^ β) ^ (2 * τ)) -
        (1 / (1 + τ)) *
          ((τ / α) * (β / α) ^ (τ - 1) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) +
            (β / α) ^ τ * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
              (τ / β ^ 2) * (Real.digamma (llBetaQ β τ) - Real.digamma (llBetaQ β τ))) := by rfl

/-- For every `α, β, x, τ > 0` satisfying `dpdMomentCondition β τ`, the literal formula
`dpdScoreBetaPaper τ α β x` disagrees with `dpdScoreBeta τ α β x`. -/
theorem dpdScoreBetaPaper_ne_dpdScoreBeta_of_pos {α β x τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : 0 < x) (hτ : 0 < τ) (hmom : dpdMomentCondition β τ) :
    dpdScoreBetaPaper τ α β x ≠ dpdScoreBeta τ α β x := by
  have hp := llBetaP_pos hβ hτ.le; have hq := llBetaQ_pos hβ hmom
  have hqlp : llBetaQ β τ < llBetaP β τ := by
    rw [llBetaQ_eq hβ.ne', llBetaP_eq hβ.ne']; linarith [div_pos hτ hβ]
  have hdig : Real.digamma (llBetaQ β τ) < Real.digamma (llBetaP β τ) :=
    Real.strictMonoOn_digamma_Ioi hq hp hqlp
  have hdiff : dpdScoreBetaPaper τ α β x - dpdScoreBeta τ α β x =
      (1 / (1 + τ)) * ((β / α) ^ τ * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
        (τ / β ^ 2)) * (Real.digamma (llBetaQ β τ) - Real.digamma (llBetaP β τ)) := by
    rw [dpdScoreBetaPaper_def, dpdScoreBeta_eq_repaired hα hβ hx hτ.le]; ring
  have hpos1 : 0 < 1 / (1 + τ) := by positivity
  have hpos2 : 0 < (β / α) ^ τ * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
      (τ / β ^ 2) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (div_pos hβ hα) τ) (ProbabilityTheory.beta_pos hp hq))
      (div_pos hτ (sq_pos_of_pos hβ))
  have hneg : dpdScoreBetaPaper τ α β x - dpdScoreBeta τ α β x < 0 :=
    hdiff ▸ mul_neg_of_pos_of_neg (mul_pos hpos1 hpos2) (sub_neg.mpr hdig)
  exact sub_ne_zero.mp hneg.ne

/-- Concrete witness at `(τ, α, β, x) = (1, 1, 1, 1)` satisfying all standing positivity and
moment hypotheses, where `dpdScoreBetaPaper 1 1 1 1 - dpdScoreBeta 1 1 1 1 = -1 / 4`. -/
theorem dpdScoreBetaPaper_ne_dpdScoreBeta_witness :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
      dpdMomentCondition 1 1 ∧
      dpdScoreBetaPaper 1 1 1 1 - dpdScoreBeta 1 1 1 1 = -1 / 4 ∧
      dpdScoreBetaPaper 1 1 1 1 ≠ dpdScoreBeta 1 1 1 1 := by
  have hmom : dpdMomentCondition 1 1 := by rw [dpdMomentCondition_iff]; norm_num
  have hp : llBetaP 1 1 = 3 := by rw [llBetaP_def]; norm_num
  have hq : llBetaQ 1 1 = 1 := by rw [llBetaQ_def]; norm_num
  have hbeta : ProbabilityTheory.beta 3 1 = 1 / 3 := by simp
  have hdig2 : Real.digamma (2 : ℝ) = Real.digamma 1 + 1 := by
    have h := Real.digamma_apply_add_one (x := (1 : ℝ))
      (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
    norm_num at h ⊢; linarith
  have hdig3 : Real.digamma (3 : ℝ) = Real.digamma 1 + 3 / 2 := by
    have h := Real.digamma_apply_add_one (x := (2 : ℝ))
      (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
    norm_num at h; linarith [hdig2]
  have hpaper : dpdScoreBetaPaper 1 1 1 1 = 1 / 12 := by
    rw [dpdScoreBetaPaper_def, hp, hq, hbeta]; norm_num
  have htrue : dpdScoreBeta 1 1 1 1 = 1 / 3 := by
    rw [dpdScoreBeta_def, logPdfDerivBeta_def,
      TauCeti.Probability.logLogisticPDFReal_of_pos one_pos one_pos one_pos,
      xiBeta_def, hp, hq, hbeta, hdig3]; norm_num
  exact ⟨one_pos, one_pos, one_pos, one_pos, hmom,
    by rw [hpaper, htrue]; norm_num, by rw [hpaper, htrue]; norm_num⟩


end Papers.arxiv_2503_14447

end
