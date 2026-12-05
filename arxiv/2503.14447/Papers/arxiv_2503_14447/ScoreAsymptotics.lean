module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Felipe, M. Jaenada, P. Miranda, L. Pardo, "Robust tests for log-logistic models based on
minimum density power divergence estimators", arXiv:2503.14447 (v1),
https://arxiv.org/abs/2503.14447. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import Mathlib.Probability.CentralLimitTheorem
public import Papers.arxiv_2503_14447.InformationMatrices
public import Papers.arxiv_2503_14447.ScoreEquations
public import TauCeti.Probability.Moments.Covariance

/-!
# Log-Logistic DPD Score Moments, Covariance, and Central Limit Theorems

This module establishes the mean-zero property, $L^2$ integrability, exact covariance matrix
$K_\tau(\alpha, \beta)$, and univariate and bivariate central limit theorems (Theorem 5 and
Section 4.1 bivariate CLT) for the log-logistic DPD score functions under
`TauCeti.Probability.logLogisticMeasure α β`.

## Main declarations

- **Moments, $L^2$ integrability & covariance**: `integrable_dpdScoreAlpha`,
  `integrable_dpdScoreBeta`, `memLp_dpdScoreAlpha_two`, `memLp_dpdScoreBeta_two`,
  `memLp_dpdScoreVec_two`, `integral_dpdScoreAlpha_eq_zero`, `integral_dpdScoreBeta_eq_zero`,
  `integral_dpdScoreVec_eq_zero`, `variance_dpdScoreAlpha_eq_K11`, `variance_dpdScoreBeta_eq_K22`,
  `integral_dpdScoreAlpha_mul_dpdScoreBeta_eq_K12`, `covMatrix_map_dpdScoreVec_eq_KMat`.
- **Univariate & bivariate score CLTs**:
  `tendstoInDistribution_sqrt_mul_dpdScoreAvgAlpha`,
  `tendstoInDistribution_sqrt_mul_dpdScoreAvgBeta`,
  `tendstoInDistribution_sqrt_smul_dpdScoreAvgVec`.

## Source correspondence

* `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section 4.1, Theorem
  `\label{thm:score}`, lines 698–739, and bivariate score CLT, lines 778–788):
  `integral_dpdScoreAlpha_eq_zero`, `integral_dpdScoreBeta_eq_zero`, `integral_dpdScoreVec_eq_zero`,
  `variance_dpdScoreAlpha_eq_K11`, `variance_dpdScoreBeta_eq_K22`,
  `covMatrix_map_dpdScoreVec_eq_KMat`, `tendstoInDistribution_sqrt_mul_dpdScoreAvgAlpha`,
  `tendstoInDistribution_sqrt_mul_dpdScoreAvgBeta`,
  `tendstoInDistribution_sqrt_smul_dpdScoreAvgVec`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_14447

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace

/-! ### 4. Moments, $L^2$ Integrability, and Exact Covariance -/

private lemma rpow_one_add_mul_logLogistic {α β τ x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : x ∈ Set.Ioi (0 : ℝ)) :
    (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ *
        TauCeti.Probability.logLogisticPDFReal α β x =
      (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ) := by
  have hfx := TauCeti.Probability.logLogisticPDFReal_pos hα hβ hx
  rw [add_comm 1 τ, Real.rpow_add_one hfx.ne']

private lemma sq_rpow_mul_logLogistic {α β τ x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : x ∈ Set.Ioi (0 : ℝ)) :
    ((TauCeti.Probability.logLogisticPDFReal α β x) ^ τ) ^ 2 *
        TauCeti.Probability.logLogisticPDFReal α β x =
      (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + 2 * τ) := by
  have hfx := TauCeti.Probability.logLogisticPDFReal_pos hα hβ hx
  rw [← Real.rpow_natCast ((TauCeti.Probability.logLogisticPDFReal α β x) ^ τ) 2,
    ← Real.rpow_mul hfx.le, ← Real.rpow_add_one hfx.ne']; congr 1; push_cast; ring

private lemma integrable_mul_rpow_sub_const_logLogisticMeasure {α β τ c : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {g : ℝ → ℝ}
    (hg_int : MeasureTheory.IntegrableOn
      (fun x ↦ g x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) (Set.Ioi 0)) :
    MeasureTheory.Integrable
        (fun x ↦ g x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ - c)
        (TauCeti.Probability.logLogisticMeasure α β) ∧
      (∫ x, (g x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ - c)
          ∂(TauCeti.Probability.logLogisticMeasure α β)) =
        (∫ x in Set.Ioi (0 : ℝ),
            g x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) - c := by
  have hprob := TauCeti.Probability.isProbabilityMeasure_logLogisticMeasure hα hβ
  have hint_g : MeasureTheory.Integrable
      (fun x ↦ g x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ)
      (TauCeti.Probability.logLogisticMeasure α β) := by
    rw [integrable_logLogisticMeasure_iff]
    exact hg_int.congr_fun (fun x hx ↦ by rw [mul_assoc, rpow_one_add_mul_logLogistic hα hβ hx])
      measurableSet_Ioi
  refine ⟨hint_g.sub (integrable_const c), ?_⟩
  rw [integral_sub hint_g (integrable_const c), integral_const, probReal_univ, one_smul,
    integral_logLogisticMeasure_eq_setIntegral]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
    rw [mul_assoc, rpow_one_add_mul_logLogistic hα hβ hx]

private lemma logLogisticPDFReal_integrableOn_and_integral {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    MeasureTheory.IntegrableOn (TauCeti.Probability.logLogisticPDFReal α β) (Set.Ioi 0) ∧
      (∫ x in Set.Ioi (0 : ℝ), TauCeti.Probability.logLogisticPDFReal α β x) = 1 := by
  refine ⟨?_, ?_⟩
  · simpa using
      integrableOn_logLogisticPDFReal_rpow_one_add hα hβ le_rfl (dpdMomentCondition_zero β)
  · simpa [llBetaP_zero hβ.ne', llBetaQ_zero hβ.ne', beta_one_one] using
      integral_logLogisticPDFReal_rpow_one_add hα hβ le_rfl (dpdMomentCondition_zero β)

private lemma memLp_two_and_integral_sq_mul_rpow_sub_const {α β τ c : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg1 : MeasureTheory.IntegrableOn
      (fun x ↦ g x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) (Set.Ioi 0))
    (hg2 : MeasureTheory.IntegrableOn
      (fun x ↦ g x ^ 2 * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + 2 * τ))
      (Set.Ioi 0)) :
    MeasureTheory.MemLp
        (fun x ↦ g x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ - c)
        2 (TauCeti.Probability.logLogisticMeasure α β) ∧
      (∫ x, (g x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ - c) ^ 2
          ∂(TauCeti.Probability.logLogisticMeasure α β)) =
        (∫ x in Set.Ioi (0 : ℝ),
            g x ^ 2 * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + 2 * τ)) -
          2 * c * (∫ x in Set.Ioi (0 : ℝ),
            g x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) + c ^ 2 := by
  have hprob := TauCeti.Probability.isProbabilityMeasure_logLogisticMeasure hα hβ
  obtain ⟨hf_int, hf_val⟩ := logLogisticPDFReal_integrableOn_and_integral hα hβ
  have hcomb_int : MeasureTheory.IntegrableOn
      (fun x ↦ g x ^ 2 * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + 2 * τ) -
        (2 * c) * (g x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) +
        c ^ 2 * TauCeti.Probability.logLogisticPDFReal α β x) (Set.Ioi 0) :=
    (hg2.sub (hg1.const_mul (2 * c))).add (hf_int.const_mul (c ^ 2))
  have hsq_eq : ∀ x ∈ Set.Ioi (0 : ℝ),
      (g x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ - c) ^ 2 *
          TauCeti.Probability.logLogisticPDFReal α β x =
        g x ^ 2 * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + 2 * τ) -
          (2 * c) * (g x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) +
          c ^ 2 * TauCeti.Probability.logLogisticPDFReal α β x := fun x hx ↦ by
    have h1 := rpow_one_add_mul_logLogistic (τ := τ) hα hβ hx
    have h2 := sq_rpow_mul_logLogistic (τ := τ) hα hβ hx
    calc
      _ = g x ^ 2 * (((TauCeti.Probability.logLogisticPDFReal α β x) ^ τ) ^ 2 *
            TauCeti.Probability.logLogisticPDFReal α β x) -
          (2 * c) * (g x * ((TauCeti.Probability.logLogisticPDFReal α β x) ^ τ *
            TauCeti.Probability.logLogisticPDFReal α β x)) +
          c ^ 2 * TauCeti.Probability.logLogisticPDFReal α β x := by ring
      _ = _ := by rw [h1, h2]
  have hsq_int : MeasureTheory.Integrable
      (fun x ↦ (g x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ - c) ^ 2)
      (TauCeti.Probability.logLogisticMeasure α β) := by
    rw [integrable_logLogisticMeasure_iff]
    exact hcomb_int.congr_fun (fun x hx ↦ (hsq_eq x hx).symm) measurableSet_Ioi
  have hmeas : Measurable (fun x ↦ g x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ - c) :=
    by fun_prop
  refine ⟨(memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr hsq_int, ?_⟩
  let f1 : ℝ → ℝ := fun x ↦
    g x ^ 2 * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + 2 * τ)
  let f2 : ℝ → ℝ := fun x ↦
    2 * c * (g x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ))
  let f3 : ℝ → ℝ := fun x ↦ c ^ 2 * TauCeti.Probability.logLogisticPDFReal α β x
  have h12 : MeasureTheory.Integrable (fun x ↦ f1 x - f2 x) (volume.restrict (Set.Ioi 0)) :=
    hg2.sub (hg1.const_mul (2 * c))
  rw [integral_logLogisticMeasure_eq_setIntegral, setIntegral_congr_fun measurableSet_Ioi hsq_eq,
    show (fun x ↦ f1 x - f2 x + f3 x) = fun x ↦ (f1 x - f2 x) + f3 x from rfl,
    integral_add h12 (hf_int.const_mul (c ^ 2)), integral_sub hg2 (hg1.const_mul (2 * c)),
    integral_const_mul, integral_const_mul, hf_val]
  ring

/-- Integrability of `dpdScoreAlpha τ α β` under `TauCeti.Probability.logLogisticMeasure α β` for
`0 < α`, `0 < β`, `0 ≤ τ`, and `dpdMomentCondition β τ`. -/
theorem integrable_dpdScoreAlpha {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) :
    MeasureTheory.Integrable (dpdScoreAlpha τ α β)
      (TauCeti.Probability.logLogisticMeasure α β) := by
  rw [funext (dpdScoreAlpha_def τ α β)]
  exact (integrable_mul_rpow_sub_const_logLogisticMeasure hα hβ
    (integrableOn_logPdfDerivAlpha_mul_rpow hα hβ hτ hmom)).1

/-- Integrability of `dpdScoreBeta τ α β` under `TauCeti.Probability.logLogisticMeasure α β` for
`0 < α`, `0 < β`, `0 ≤ τ`, and `dpdMomentCondition β τ`. -/
theorem integrable_dpdScoreBeta {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) :
    MeasureTheory.Integrable (dpdScoreBeta τ α β)
      (TauCeti.Probability.logLogisticMeasure α β) := by
  rw [funext (dpdScoreBeta_def τ α β)]
  exact (integrable_mul_rpow_sub_const_logLogisticMeasure hα hβ
    (integrableOn_logPdfDerivBeta_mul_rpow hα hβ hτ hmom)).1

/-- Zero-mean identity for `dpdScoreAlpha τ α β` under `logLogisticMeasure α β`. -/
theorem integral_dpdScoreAlpha_eq_zero {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) :
    ∫ x, dpdScoreAlpha τ α β x ∂(TauCeti.Probability.logLogisticMeasure α β) = 0 := by
  simp only [dpdScoreAlpha_def]
  have h := (integrable_mul_rpow_sub_const_logLogisticMeasure (c := xiAlpha τ α β) hα hβ
    (integrableOn_logPdfDerivAlpha_mul_rpow hα hβ hτ hmom)).2
  rwa [integral_logPdfDerivAlpha_mul_rpow hα hβ hτ hmom, sub_self] at h

/-- Zero-mean identity for `dpdScoreBeta τ α β` under `logLogisticMeasure α β`. -/
theorem integral_dpdScoreBeta_eq_zero {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) :
    ∫ x, dpdScoreBeta τ α β x ∂(TauCeti.Probability.logLogisticMeasure α β) = 0 := by
  simp only [dpdScoreBeta_def]
  have h := (integrable_mul_rpow_sub_const_logLogisticMeasure (c := xiBeta τ α β) hα hβ
    (integrableOn_logPdfDerivBeta_mul_rpow hα hβ hτ hmom)).2
  rwa [integral_logPdfDerivBeta_mul_rpow hα hβ hτ hmom, sub_self] at h

/-- Zero-mean identity for `dpdScoreVec τ α β` under `logLogisticMeasure α β`. -/
theorem integral_dpdScoreVec_eq_zero {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) :
    ∫ x, dpdScoreVec τ α β x ∂(TauCeti.Probability.logLogisticMeasure α β) = 0 := by
  have hcoord : ∀ i : Fin 2, MeasureTheory.Integrable (fun x ↦ dpdScoreVec τ α β x i)
      (TauCeti.Probability.logLogisticMeasure α β) := fun i ↦ by
    fin_cases i
    · simpa using integrable_dpdScoreAlpha hα hβ hτ hmom
    · simpa using integrable_dpdScoreBeta hα hβ hτ hmom
  ext i; rw [eval_integral_piLp hcoord i]
  fin_cases i
  · simpa using integral_dpdScoreAlpha_eq_zero hα hβ hτ hmom
  · simpa using integral_dpdScoreBeta_eq_zero hα hβ hτ hmom

/-- Square-integrability of `dpdScoreAlpha τ α β` under `logLogisticMeasure α β` for
`0 < α`, `0 < β`, `0 ≤ τ`, and `dpdMomentCondition β (2 * τ)`. -/
theorem memLp_dpdScoreAlpha_two {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β (2 * τ)) :
    MeasureTheory.MemLp (dpdScoreAlpha τ α β) 2 (TauCeti.Probability.logLogisticMeasure α β) := by
  rw [funext (dpdScoreAlpha_def τ α β)]
  exact (memLp_two_and_integral_sq_mul_rpow_sub_const (c := xiAlpha τ α β) hα hβ
    (measurable_logPdfDerivAlpha α β)
    (integrableOn_logPdfDerivAlpha_mul_rpow hα hβ hτ
      (dpdMomentCondition_of_le hβ hτ (by linarith) hmom))
    (integrableOn_sq_logPdfDerivAlpha_mul_rpow hα hβ (by linarith) hmom)).1

/-- Square-integrability of `dpdScoreBeta τ α β` under `logLogisticMeasure α β` for
`0 < α`, `0 < β`, `0 ≤ τ`, and `dpdMomentCondition β (2 * τ)`. -/
theorem memLp_dpdScoreBeta_two {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β (2 * τ)) :
    MeasureTheory.MemLp (dpdScoreBeta τ α β) 2 (TauCeti.Probability.logLogisticMeasure α β) := by
  rw [funext (dpdScoreBeta_def τ α β)]
  exact (memLp_two_and_integral_sq_mul_rpow_sub_const (c := xiBeta τ α β) hα hβ
    (measurable_logPdfDerivBeta α β)
    (integrableOn_logPdfDerivBeta_mul_rpow hα hβ hτ
      (dpdMomentCondition_of_le hβ hτ (by linarith) hmom))
    (integrableOn_sq_logPdfDerivBeta_mul_rpow hα hβ (by linarith) hmom)).1

/-- Square-integrability of `dpdScoreVec τ α β` under `logLogisticMeasure α β` for
`0 < α`, `0 < β`, `0 ≤ τ`, and `dpdMomentCondition β (2 * τ)`. -/
theorem memLp_dpdScoreVec_two {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β (2 * τ)) :
    MeasureTheory.MemLp (dpdScoreVec τ α β) 2 (TauCeti.Probability.logLogisticMeasure α β) := by
  refine MeasureTheory.MemLp.of_eval_piLp fun i ↦ ?_
  fin_cases i
  · simpa using memLp_dpdScoreAlpha_two hα hβ hτ hmom
  · simpa using memLp_dpdScoreBeta_two hα hβ hτ hmom

/-- Exact variance of `dpdScoreAlpha τ α β` under `logLogisticMeasure α β`, equaling `K11 τ α β`.
-/
theorem variance_dpdScoreAlpha_eq_K11 {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β (2 * τ)) :
    ProbabilityTheory.variance (dpdScoreAlpha τ α β)
        (TauCeti.Probability.logLogisticMeasure α β) = K11 τ α β := by
  have hmom1 := dpdMomentCondition_of_le hβ hτ (by linarith) hmom
  have hsq := (memLp_two_and_integral_sq_mul_rpow_sub_const (c := xiAlpha τ α β) hα hβ
    (measurable_logPdfDerivAlpha α β) (integrableOn_logPdfDerivAlpha_mul_rpow hα hβ hτ hmom1)
    (integrableOn_sq_logPdfDerivAlpha_mul_rpow hα hβ (by linarith) hmom)).2
  rw [ProbabilityTheory.variance_of_integral_eq_zero
    (measurable_dpdScoreAlpha τ α β).aemeasurable (integral_dpdScoreAlpha_eq_zero hα hβ hτ hmom1)]
  simp only [dpdScoreAlpha_def]
  rw [hsq, ← J11_eq_integral hα hβ (by linarith) hmom,
    integral_logPdfDerivAlpha_mul_rpow hα hβ hτ hmom1, K11_def]; ring

/-- Exact variance of `dpdScoreBeta τ α β` under `logLogisticMeasure α β`, equaling `K22 τ α β`. -/
theorem variance_dpdScoreBeta_eq_K22 {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β (2 * τ)) :
    ProbabilityTheory.variance (dpdScoreBeta τ α β)
        (TauCeti.Probability.logLogisticMeasure α β) = K22 τ α β := by
  have hmom1 := dpdMomentCondition_of_le hβ hτ (by linarith) hmom
  have hsq := (memLp_two_and_integral_sq_mul_rpow_sub_const (c := xiBeta τ α β) hα hβ
    (measurable_logPdfDerivBeta α β) (integrableOn_logPdfDerivBeta_mul_rpow hα hβ hτ hmom1)
    (integrableOn_sq_logPdfDerivBeta_mul_rpow hα hβ (by linarith) hmom)).2
  rw [ProbabilityTheory.variance_of_integral_eq_zero
    (measurable_dpdScoreBeta τ α β).aemeasurable (integral_dpdScoreBeta_eq_zero hα hβ hτ hmom1)]
  simp only [dpdScoreBeta_def]
  rw [hsq, ← J22_eq_integral hα hβ (by linarith) hmom,
    integral_logPdfDerivBeta_mul_rpow hα hβ hτ hmom1, K22_def]; ring

/-- Cross second moment `∫ x, dpdScoreAlpha τ α β x * dpdScoreBeta τ α β x` under
`logLogisticMeasure α β`, equaling `K12 τ α β`. -/
theorem integral_dpdScoreAlpha_mul_dpdScoreBeta_eq_K12 {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β (2 * τ)) :
    ∫ x, dpdScoreAlpha τ α β x * dpdScoreBeta τ α β x
        ∂(TauCeti.Probability.logLogisticMeasure α β) = K12 τ α β := by
  have hmom1 := dpdMomentCondition_of_le hβ hτ (by linarith) hmom
  have hJ12_int :=
    integrableOn_logPdfDerivAlpha_mul_logPdfDerivBeta_mul_rpow hα hβ (by linarith) hmom
  have ha_int := integrableOn_logPdfDerivAlpha_mul_rpow hα hβ hτ hmom1
  have hb_int := integrableOn_logPdfDerivBeta_mul_rpow hα hβ hτ hmom1
  obtain ⟨hf_int, hf_val⟩ := logLogisticPDFReal_integrableOn_and_integral hα hβ
  have hdecomp : ∀ x ∈ Set.Ioi (0 : ℝ),
      dpdScoreAlpha τ α β x * dpdScoreBeta τ α β x *
          TauCeti.Probability.logLogisticPDFReal α β x =
        logPdfDerivAlpha α β x * logPdfDerivBeta α β x *
            (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + 2 * τ) -
          xiBeta τ α β * (logPdfDerivAlpha α β x *
            (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) -
          xiAlpha τ α β * (logPdfDerivBeta α β x *
            (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) +
          (xiAlpha τ α β * xiBeta τ α β) * TauCeti.Probability.logLogisticPDFReal α β x := by
    intro x hx
    have h1 := rpow_one_add_mul_logLogistic (τ := τ) hα hβ hx
    have h2 := sq_rpow_mul_logLogistic (τ := τ) hα hβ hx
    rw [dpdScoreAlpha_def, dpdScoreBeta_def]
    calc
      _ = logPdfDerivAlpha α β x * logPdfDerivBeta α β x *
            (((TauCeti.Probability.logLogisticPDFReal α β x) ^ τ) ^ 2 *
              TauCeti.Probability.logLogisticPDFReal α β x) -
          xiBeta τ α β * (logPdfDerivAlpha α β x *
            ((TauCeti.Probability.logLogisticPDFReal α β x) ^ τ *
              TauCeti.Probability.logLogisticPDFReal α β x)) -
          xiAlpha τ α β * (logPdfDerivBeta α β x *
            ((TauCeti.Probability.logLogisticPDFReal α β x) ^ τ *
              TauCeti.Probability.logLogisticPDFReal α β x)) +
          (xiAlpha τ α β * xiBeta τ α β) * TauCeti.Probability.logLogisticPDFReal α β x := by ring
      _ = _ := by rw [h1, h2]
  let f1 : ℝ → ℝ := fun x ↦ logPdfDerivAlpha α β x * logPdfDerivBeta α β x *
    (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + 2 * τ)
  let f2 : ℝ → ℝ := fun x ↦ xiBeta τ α β *
    (logPdfDerivAlpha α β x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ))
  let f3 : ℝ → ℝ := fun x ↦ xiAlpha τ α β *
    (logPdfDerivBeta α β x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ))
  let f4 : ℝ → ℝ := fun x ↦
    (xiAlpha τ α β * xiBeta τ α β) * TauCeti.Probability.logLogisticPDFReal α β x
  have h12 : MeasureTheory.Integrable (fun x ↦ f1 x - f2 x) (volume.restrict (Set.Ioi 0)) :=
    hJ12_int.sub (ha_int.const_mul (xiBeta τ α β))
  have h123 : MeasureTheory.Integrable (fun x ↦ f1 x - f2 x - f3 x)
      (volume.restrict (Set.Ioi 0)) := h12.sub (hb_int.const_mul (xiAlpha τ α β))
  rw [integral_logLogisticMeasure_eq_setIntegral, setIntegral_congr_fun measurableSet_Ioi hdecomp,
    show (fun x ↦ f1 x - f2 x - f3 x + f4 x) = fun x ↦ (f1 x - f2 x - f3 x) + f4 x from rfl,
    integral_add h123 (hf_int.const_mul (xiAlpha τ α β * xiBeta τ α β)),
    integral_sub h12 (hb_int.const_mul (xiAlpha τ α β)),
    integral_sub hJ12_int (ha_int.const_mul (xiBeta τ α β)),
    integral_const_mul, integral_const_mul, integral_const_mul, hf_val,
    ← J12_eq_integral hα hβ (by linarith) hmom, integral_logPdfDerivAlpha_mul_rpow hα hβ hτ hmom1,
    integral_logPdfDerivBeta_mul_rpow hα hβ hτ hmom1, K12_def]; ring

/-- Covariance matrix of the pushforward of `logLogisticMeasure α β` under `dpdScoreVec τ α β`,
equaling `KMat τ α β`. -/
theorem covMatrix_map_dpdScoreVec_eq_KMat {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β (2 * τ)) :
    TauCeti.covMatrix ((TauCeti.Probability.logLogisticMeasure α β).map (dpdScoreVec τ α β)) =
      KMat τ α β := by
  have hprob := TauCeti.Probability.isProbabilityMeasure_logLogisticMeasure hα hβ
  have hmom1 := dpdMomentCondition_of_le hβ hτ (by linarith) hmom
  have hLpA := memLp_dpdScoreAlpha_two hα hβ hτ hmom
  have hLpB := memLp_dpdScoreBeta_two hα hβ hτ hmom
  have hcovAB : cov[dpdScoreAlpha τ α β, dpdScoreBeta τ α β;
      TauCeti.Probability.logLogisticMeasure α β] = K12 τ α β := by
    rw [covariance_eq_sub hLpA hLpB]
    change (∫ x, dpdScoreAlpha τ α β x * dpdScoreBeta τ α β x
        ∂(TauCeti.Probability.logLogisticMeasure α β)) -
      (∫ x, dpdScoreAlpha τ α β x ∂(TauCeti.Probability.logLogisticMeasure α β)) *
      (∫ x, dpdScoreBeta τ α β x ∂(TauCeti.Probability.logLogisticMeasure α β)) = K12 τ α β
    rw [integral_dpdScoreAlpha_mul_dpdScoreBeta_eq_K12 hα hβ hτ hmom,
      integral_dpdScoreAlpha_eq_zero hα hβ hτ hmom1,
      integral_dpdScoreBeta_eq_zero hα hβ hτ hmom1]; ring
  ext i j; rw [covMatrix_map_apply (memLp_dpdScoreVec_two hα hβ hτ hmom) i j]
  fin_cases i <;> fin_cases j
  · simpa [covariance_self (measurable_dpdScoreAlpha τ α β).aemeasurable] using
      variance_dpdScoreAlpha_eq_K11 hα hβ hτ hmom
  · simpa using hcovAB
  · simpa [covariance_comm] using hcovAB
  · simpa [covariance_self (measurable_dpdScoreBeta τ α β).aemeasurable] using
      variance_dpdScoreBeta_eq_K22 hα hβ hτ hmom

/-! ### 5. Univariate and Bivariate Score Central Limit Theorems -/

private lemma sqrt_mul_inv_eq_inv_sqrt (n : ℕ) :
    √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hsn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).ne'
    have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    calc
      √(n : ℝ) * (n : ℝ)⁻¹ = √(n : ℝ) * (√(n : ℝ) * √(n : ℝ))⁻¹ := by rw [hsq]
      _ = (√(n : ℝ))⁻¹ := by field_simp [hsn]

private lemma tendstoInDistribution_sqrt_mul_avg_of_hasLaw {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {α β : ℝ} {X : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ k, ProbabilityTheory.HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α β) P)
    {u : ℝ → ℝ} (hu_meas : Measurable u)
    (hu_Lp : MeasureTheory.MemLp u 2 (TauCeti.Probability.logLogisticMeasure α β))
    (hu_mean : ∫ x, u x ∂(TauCeti.Probability.logLogisticMeasure α β) = 0)
    {v : ℝ} (hv_nn : 0 ≤ v)
    (hu_var : ProbabilityTheory.variance u (TauCeti.Probability.logLogisticMeasure α β) = v)
    {Z : Ω' → ℝ}
    (hZ : ProbabilityTheory.HasLaw Z (ProbabilityTheory.gaussianReal 0 ⟨v, hv_nn⟩) P') :
    MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, u (X (i : ℕ) ω)))
      Filter.atTop Z (fun _ ↦ P) P' := by
  let S : ℕ → Ω → ℝ := fun k ω ↦ u (X k ω)
  have hS_indep : ProbabilityTheory.iIndepFun S P := hindep.comp (fun _ ↦ u) (fun _ ↦ hu_meas)
  have hS_ident : ∀ k, ProbabilityTheory.IdentDistrib (S k) (S 0) P P := fun k ↦
    ((hX k).identDistrib (hX 0)).comp hu_meas
  have hS_Lp : MeasureTheory.MemLp (S 0) 2 P := (hX 0).memLp_comp hu_Lp
  have hS_mean : P[S 0] = 0 := by
    change ∫ ω, u (X 0 ω) ∂P = 0
    rw [← Function.comp_def u (X 0), (hX 0).integral_comp hu_meas.aestronglyMeasurable, hu_mean]
  have hS_var : ProbabilityTheory.variance (S 0) P = v := by
    change ProbabilityTheory.variance (u ∘ X 0) P = v
    rw [← variance_map (by rw [(hX 0).map_eq]; exact hu_meas.aemeasurable) (hX 0).aemeasurable,
      (hX 0).map_eq, hu_var]
  have hv_eq : (ProbabilityTheory.variance (S 0) P).toNNReal = ⟨v, hv_nn⟩ := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (ProbabilityTheory.variance_nonneg _ _), hS_var]; rfl
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub
    (hv_eq ▸ hZ) hS_Lp hS_indep hS_ident
  have hpt : (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, S k ω - (n : ℝ) * P[S 0])) =
      fun (n : ℕ) ω ↦ √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, u (X (i : ℕ) ω)) := by
    ext n ω
    rw [hS_mean, mul_zero, sub_zero, ← mul_assoc, sqrt_mul_inv_eq_inv_sqrt,
      ← Fin.sum_univ_eq_sum_range]
  simpa only [hpt] using hclt

/-- Univariate scale score central limit theorem: `√n * U_τ(α)` converges in distribution to
`N(0, K_τ^{11}(α, β))` for an i.i.d. sample from `logLogisticMeasure α β`. -/
theorem tendstoInDistribution_sqrt_mul_dpdScoreAvgAlpha {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β (2 * τ)) {X : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ k, ProbabilityTheory.HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α β) P)
    {Z : Ω' → ℝ}
    (hZ : ProbabilityTheory.HasLaw Z
      (ProbabilityTheory.gaussianReal 0 ⟨K11 τ α β, (K11_pos hα hβ hτ hmom).le⟩) P') :
    MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * dpdScoreAvgAlpha τ α β (fun i : Fin n ↦ X (i : ℕ) ω))
      Filter.atTop Z (fun _ ↦ P) P' := by
  have hmom1 := dpdMomentCondition_of_le hβ hτ (by linarith) hmom
  simpa only [dpdScoreAvgAlpha_def] using tendstoInDistribution_sqrt_mul_avg_of_hasLaw hindep hX
    (measurable_dpdScoreAlpha τ α β) (memLp_dpdScoreAlpha_two hα hβ hτ hmom)
    (integral_dpdScoreAlpha_eq_zero hα hβ hτ hmom1) (K11_pos hα hβ hτ hmom).le
    (variance_dpdScoreAlpha_eq_K11 hα hβ hτ hmom) hZ

/-- Univariate shape score central limit theorem: `√n * U_τ(β)` converges in distribution to
`N(0, K_τ^{22}(α, β))` for an i.i.d. sample from `logLogisticMeasure α β`. -/
theorem tendstoInDistribution_sqrt_mul_dpdScoreAvgBeta {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β (2 * τ)) {X : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ k, ProbabilityTheory.HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α β) P)
    {Z : Ω' → ℝ}
    (hZ : ProbabilityTheory.HasLaw Z
      (ProbabilityTheory.gaussianReal 0 ⟨K22 τ α β, (K22_pos hα hβ hτ hmom).le⟩) P') :
    MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * dpdScoreAvgBeta τ α β (fun i : Fin n ↦ X (i : ℕ) ω))
      Filter.atTop Z (fun _ ↦ P) P' := by
  have hmom1 := dpdMomentCondition_of_le hβ hτ (by linarith) hmom
  simpa only [dpdScoreAvgBeta_def] using tendstoInDistribution_sqrt_mul_avg_of_hasLaw hindep hX
    (measurable_dpdScoreBeta τ α β) (memLp_dpdScoreBeta_two hα hβ hτ hmom)
    (integral_dpdScoreBeta_eq_zero hα hβ hτ hmom1) (K22_pos hα hβ hτ hmom).le
    (variance_dpdScoreBeta_eq_K22 hα hβ hτ hmom) hZ

/-- Bivariate score central limit theorem: `√n • U_τ(α, β)` converges in distribution to
`N(0, K_τ(α, β))` on `EuclideanSpace ℝ (Fin 2)` for an i.i.d. sample from `logLogisticMeasure α β`.
-/
theorem tendstoInDistribution_sqrt_smul_dpdScoreAvgVec {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β (2 * τ)) {X : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ k, ProbabilityTheory.HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α β) P)
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : ProbabilityTheory.HasLaw Z (ProbabilityTheory.multivariateGaussian 0 (KMat τ α β)) P') :
    MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • dpdScoreAvgVec τ α β (fun i : Fin n ↦ X (i : ℕ) ω))
      Filter.atTop Z (fun _ ↦ P) P' := by
  have hmom1 := dpdMomentCondition_of_le hβ hτ (by linarith) hmom
  let S : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ dpdScoreVec τ α β (X k ω)
  have hS_meas := measurable_dpdScoreVec τ α β
  have hS_indep : ProbabilityTheory.iIndepFun S P := hindep.comp (fun _ ↦ dpdScoreVec τ α β)
    (fun _ ↦ hS_meas)
  have hS_ident : ∀ k, ProbabilityTheory.IdentDistrib (S k) (S 0) P P := fun k ↦
    ((hX k).identDistrib (hX 0)).comp hS_meas
  have hS_Lp : MeasureTheory.MemLp (S 0) 2 P :=
    (hX 0).memLp_comp (memLp_dpdScoreVec_two hα hβ hτ hmom)
  have hS_mean : ∫ ω', S 0 ω' ∂P = 0 := by
    change ∫ ω', dpdScoreVec τ α β (X 0 ω') ∂P = 0
    rw [← Function.comp_def (dpdScoreVec τ α β) (X 0),
      (hX 0).integral_comp hS_meas.aestronglyMeasurable,
      integral_dpdScoreVec_eq_zero hα hβ hτ hmom1]
  have hcov : TauCeti.covMatrix (P.map (S 0)) = KMat τ α β := by
    change TauCeti.covMatrix (P.map (dpdScoreVec τ α β ∘ X 0)) = KMat τ α β
    rw [← AEMeasurable.map_map_of_aemeasurable
        (by rw [(hX 0).map_eq]; exact hS_meas.aemeasurable) (hX 0).aemeasurable,
      (hX 0).map_eq, covMatrix_map_dpdScoreVec_eq_KMat hα hβ hτ hmom]
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    hS_indep hS_ident hS_Lp (hcov ▸ hZ)
  have hpt : (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ •
        (∑ k ∈ Finset.range n, S k ω - (n : ℝ) • ∫ ω', S 0 ω' ∂P)) =
      fun (n : ℕ) ω ↦ √(n : ℝ) • dpdScoreAvgVec τ α β (fun i : Fin n ↦ X (i : ℕ) ω) := by
    ext n ω; rw [dpdScoreAvgVec_eq_inv_smul_sum, smul_smul, sqrt_mul_inv_eq_inv_sqrt, hS_mean,
      smul_zero, sub_zero, ← Fin.sum_univ_eq_sum_range]
  simpa only [hpt] using hclt


end Papers.arxiv_2503_14447

end
