module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Felipe, M. Jaenada, P. Miranda, L. Pardo, "Robust tests for log-logistic models based on
minimum density power divergence estimators", arXiv:2503.14447 (v1),
https://arxiv.org/abs/2503.14447. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Papers.arxiv_2503_14447.MDPDEAsymptotics
public import Papers.arxiv_2503_14447.WaldCompositeCov
public import TauCeti.Probability.Distributions.ChiSquared.Quantile

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.SalicruTest
import PaperLib.Statistics.Asymptotic.WaldWilks.Trilogy
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

/-!
# Log-Logistic MDPDE Wald-Type Tests for Composite Null Hypotheses

This module formalizes Section 3.2 (`\subsection{Composite null hypothesis}`, lines 456–536) of
`TestWaldLL.tex`, building on `WaldCompositeCov`:
1. Theorem 2 (`tendstoInDistribution_waldCompositeStat_chiSquared` and
   `tendstoInDistribution_waldCompositeStatOn_chiSquared`): unconditional $\chi^2_r$ weak limit of
   `waldCompositeStat` under $H_0 : m(\alpha_0, \beta_0) = 0$, asymptotic equivalence with the
   null-evaluated covariance variant
   (`tendsto_measureReal_abs_waldCompositeStat_sub_nullCovStat_ge`),
   and asymptotic level-$\alpha_{\mathrm{sig}}$ rejection probability calibration.
2. Fraser power consistency under fixed alternatives $m(\alpha^*, \beta^*) \neq 0$
   (`tendsto_measureReal_waldCompositeStat_gt_of_ne_zero`,
   `tendsto_measureReal_waldCompositeStatOn_gt_quantile_of_ne_zero`, and
   `tendsto_measureReal_waldCompositeNullCovStat_gt_of_ne_zero`).
3. Section 3.2 line 497 statement-discrepancy counterexample (`waldCompositePaper` and
   `not_tendstoInDistribution_waldCompositePaper_chiSquared_two`), together with concrete $r = 1$
   linear-constraint null and alternative benchmarks.

## Main declarations

- **Theorem 2 ($\chi^2_r$ limit), plug-in equivalence & level-$\alpha_{\mathrm{sig}}$ calibration**:
  `tendstoInDistribution_waldCompositeStat_of_normality`,
  `tendstoInDistribution_waldCompositeStat_chiSquared`,
  `tendstoInDistribution_waldCompositeStatOn_chiSquared`,
  `tendsto_measureReal_abs_waldCompositeStat_sub_nullCovStat_ge`,
  `tendstoInDistribution_waldCompositeNullCovStat_chiSquared`,
  `tendsto_measureReal_waldCompositeStat_gt_quantile`,
  `tendsto_measureReal_waldCompositeStatOn_gt_quantile`.
- **Fraser power consistency under fixed alternatives**:
  `tendsto_measureReal_waldCompositeStat_gt_of_ne_zero`,
  `tendsto_measureReal_waldCompositeStat_gt_quantile_of_ne_zero`,
  `tendsto_measureReal_waldCompositeStatOn_gt_of_ne_zero`,
  `tendsto_measureReal_waldCompositeStatOn_gt_quantile_of_ne_zero`,
  `tendsto_measureReal_waldCompositeNullCovStat_gt_of_ne_zero`.
- **Section 3.2 erratum counterexample & concrete benchmark**: `waldCompositePaper`,
  `waldCompositePaper_def`, `waldCompositePaper_two_smul_eq`,
  `not_tendstoInDistribution_waldCompositePaper_chiSquared_two`,
  `tendstoInDistribution_waldCompositeStatOn_linear_constraint_benchmark`,
  `tendsto_measureReal_waldCompositeStatOn_linear_constraint_power_benchmark`.

## Source correspondence

* `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section 3.2,
  lines 456–536, eqs. `\label{W.Null}`–`\label{W1.5_2}`, Definition 2 / eq. `\label{W1.6}`,
  line 513 remark, Theorem 2, level-$\alpha$ rejection rule, and Fraser power consistency).

## Formalization Notes

* In Section 3.2 (line 497), the classical composite-null Wald statistic based on the MLE is
  displayed as $W_n(\widehat{\boldsymbol{\theta}}_{\tau=0}) =
  n\,\boldsymbol{m}(\widehat{\boldsymbol{\theta}}_{\tau=0})^T
  \boldsymbol{I}^{-1}(\widehat{\boldsymbol{\theta}}_{\tau=0})
  \boldsymbol{m}(\widehat{\boldsymbol{\theta}}_{\tau=0})$.
  This expression is dimensionally ill-typed whenever $r \neq 2$ and omits the constraint Jacobian
  $\boldsymbol{M}(\widehat{\boldsymbol{\theta}}_{\tau=0})$ (besides inverting $\boldsymbol{I}$)
  even when $r = 2$; refuted for $r = 2$ with $\boldsymbol{m}(\alpha, \beta) =
  (2(\alpha - 1), 2(\beta - 5))^T$ at $(\alpha_0, \beta_0, \tau) = (1, 5, 0)$ by
  `not_tendstoInDistribution_waldCompositePaper_chiSquared_two`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_14447

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped Topology RealInnerProductSpace Matrix MatrixOrder NNReal

private lemma norm_pair_sub_le (θ : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    ‖(θ 0, θ 1) - (a, b)‖ ≤ ‖θ - !₂[a, b]‖ := by
  have h0 : |θ 0 - a| ≤ ‖θ - !₂[a, b]‖ := by
    change |θ 0 - (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 0| ≤ _
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (θ - !₂[a, b]) 0
  have h1 : |θ 1 - b| ≤ ‖θ - !₂[a, b]‖ := by
    change |θ 1 - (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 1| ≤ _
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (θ - !₂[a, b]) 1
  exact max_le h0 h1

private lemma tendsto_pair_sub_prob_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α₀ β₀ : ℝ} {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ ‖θ_hat n ω - !₂[α₀, β₀]‖}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ ‖(θ_hat n ω 0, θ_hat n ω 1) - (α₀, β₀)‖})
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
    (hθ_prob ε hε)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact hω.trans (norm_pair_sub_le (θ_hat n ω) α₀ β₀)

private lemma closedBall_param_dom {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ Metric.closedBall !₂[a, b] (1 / 2)) :
    0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) 0 ∧ 0 < b + 0 * (θ 1 - 1) := by
  have hdist : ‖θ - !₂[a, b]‖ ≤ 1 / 2 := by simpa [dist_eq_norm] using hθ
  have hp := (norm_pair_sub_le θ a b).trans hdist
  have h0 : |θ 0 - a| ≤ 1 / 2 := (le_max_left _ _).trans hp
  have h1 : |θ 1 - b| ≤ 1 / 2 := (le_max_right _ _).trans hp
  exact ⟨by linarith [(abs_le.mp h0).1], by linarith [(abs_le.mp h1).1],
    dpdMomentCondition_zero (θ 1), by linarith⟩

/-! ### 4. Theorem 2 (`χ²_r` Null Limit), Plug-in Equivalence, and Level-`α_sig` Calibration -/

private lemma tendstoInDistribution_compositeWald_of_normality {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {α₀ β₀ τ : ℝ} {r : ℕ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ))
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hm_fderiv : HasFDerivAt m
      (LinearMap.toContinuousLinearMap (M α₀ β₀).transpose.toEuclideanLin) !₂[α₀, β₀])
    (hM_inj : Function.Injective (M α₀ β₀).mulVec)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) P)
    (hm_meas : ∀ n, AEMeasurable (fun ω ↦ m (θ_hat n ω)) P)
    (V_hat : ℕ → Ω → Matrix (Fin r) (Fin r) ℝ)
    (hV_meas : ∀ n j k, AEMeasurable (fun ω ↦ V_hat n ω j k) P)
    (hV_hat : ∀ j k : Fin r, ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P.real
      {ω | ε ≤ |V_hat n ω j k - waldCompositeCovMat τ α₀ β₀ (M α₀ β₀) j k|}) atTop (𝓝 0))
    (hθ_norm : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n ω - !₂[α₀, β₀]))
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun _ ↦ P) (multivariateGaussian 0 (sigmaMat τ α₀ β₀)))
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquaredMeasure r) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        ProbabilityTheory.compositeWaldStat √(n : ℝ) m !₂[α₀, β₀] (θ_hat n) (V_hat n) ω)
      atTop W (fun _ ↦ P) P' := by
  have hS := posDef_sigmaMat hα₀ hβ₀ hτ hmom
  have huS : IsUnit (sigmaMat τ α₀ β₀).det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hI₀_inv : ((sigmaMat τ α₀ β₀)⁻¹)⁻¹ = sigmaMat τ α₀ β₀ :=
    Matrix.nonsing_inv_nonsing_inv _ huS
  let J : Matrix (Fin r) (Fin 2) ℝ := (M α₀ β₀).transpose
  have hJ_eq : J * ((sigmaMat τ α₀ β₀)⁻¹)⁻¹ * J.transpose =
      waldCompositeCovMat τ α₀ β₀ (M α₀ β₀) := by
    rw [hI₀_inv, Matrix.transpose_transpose, waldCompositeCovMat_def]
  have hV : (J * ((sigmaMat τ α₀ β₀)⁻¹)⁻¹ * J.transpose).PosDef :=
    hJ_eq.symm ▸ posDef_waldCompositeCovMat hα₀ hβ₀ hτ hmom hM_inj
  have hr : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  let L_inv : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap ((sigmaMat τ α₀ β₀)⁻¹).toEuclideanLin
  let Δ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) :=
    fun n ω ↦ L_inv (√(n : ℝ) • (θ_hat n ω - !₂[α₀, β₀]))
  have hΔ : TendstoInDistribution Δ atTop (fun z ↦ L_inv z)
      (fun _ ↦ P) (multivariateGaussian 0 (sigmaMat τ α₀ β₀)) :=
    hθ_norm.continuous_comp L_inv.continuous
  have hZ : HasLaw (fun z ↦ L_inv z) (multivariateGaussian 0 (sigmaMat τ α₀ β₀)⁻¹)
      (multivariateGaussian 0 (sigmaMat τ α₀ β₀)) := by
    have hcov : (sigmaMat τ α₀ β₀)⁻¹ * sigmaMat τ α₀ β₀ * ((sigmaMat τ α₀ β₀)⁻¹).transpose =
        (sigmaMat τ α₀ β₀)⁻¹ := by
      rw [Matrix.nonsing_inv_mul _ huS, Matrix.one_mul,
        ← Matrix.conjTranspose_eq_transpose_of_trivial, hS.inv.isHermitian.eq]
    have hmap : (multivariateGaussian 0 (sigmaMat τ α₀ β₀)).map (fun z ↦ L_inv z) =
        multivariateGaussian 0 (sigmaMat τ α₀ β₀)⁻¹ := by
      have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ L_inv z) =
          fun x ↦ ((sigmaMat τ α₀ β₀)⁻¹).toEuclideanLin x + 0 := by
        ext z i; simp [L_inv]
      rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin 2)) hS.posSemidef ((sigmaMat τ α₀ β₀)⁻¹) 0,
        map_zero, add_zero, hcov]
    exact ⟨L_inv.measurable.aemeasurable, hmap⟩
  have hbahadur : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P.real
      {ω | ε ≤ ‖√(n : ℝ) • (θ_hat n ω - !₂[α₀, β₀]) -
        ((sigmaMat τ α₀ β₀)⁻¹)⁻¹.toEuclideanLin (Δ n ω)‖}) atTop (𝓝 0) := by
    intro ε hε
    have hemp (n : ℕ) : {ω | ε ≤ ‖√(n : ℝ) • (θ_hat n ω - !₂[α₀, β₀]) -
        ((sigmaMat τ α₀ β₀)⁻¹)⁻¹.toEuclideanLin (Δ n ω)‖} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hzero : √(n : ℝ) • (θ_hat n ω - !₂[α₀, β₀]) -
          ((sigmaMat τ α₀ β₀)⁻¹)⁻¹.toEuclideanLin (Δ n ω) = 0 := by
        have hL : Δ n ω =
            ((sigmaMat τ α₀ β₀)⁻¹).toEuclideanLin (√(n : ℝ) • (θ_hat n ω - !₂[α₀, β₀])) := rfl
        rw [hI₀_inv, hL]
        ext i
        simp only [PiLp.zero_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ huS, Matrix.one_mulVec, sub_self]
      rw [hzero, norm_zero]; exact hε
    simp_rw [hemp, measureReal_empty]
    exact tendsto_const_nhds
  exact ProbabilityTheory.tendstoInDistribution_compositeWaldStat_chiSquared
    hS.inv hV hr hΔ hZ hθ_meas hm_meas hV_meas hbahadur hm_fderiv
    (fun j k ε hε ↦ hJ_eq ▸ hV_hat j k ε hε) (by simpa [Fintype.card_fin] using hW)

/-- General asymptotic $\chi^2_r$ limit for `waldCompositeStat` from joint asymptotic normality
`√n • (θ_hat n - !₂[α₀, β₀]) →_d N(0, Σ_τ(α₀, β₀))` under `H₀ : m !₂[α₀, β₀] = 0`. -/
theorem tendstoInDistribution_waldCompositeStat_of_normality {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {α₀ β₀ τ : ℝ} {r : ℕ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ))
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    (hnull : m !₂[α₀, β₀] = 0)
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hm_fderiv : HasFDerivAt m
      (LinearMap.toContinuousLinearMap (M α₀ β₀).transpose.toEuclideanLin) !₂[α₀, β₀])
    (hM_cont : ContinuousAt (fun p : ℝ × ℝ ↦ M p.1 p.2) (α₀, β₀))
    (hM_inj : Function.Injective (M α₀ β₀).mulVec)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) P)
    (hm_meas : ∀ n, AEMeasurable (fun ω ↦ m (θ_hat n ω)) P)
    (hV_meas : ∀ n j k, AEMeasurable (fun ω ↦
      waldCompositeCovMat τ (θ_hat n ω 0) (θ_hat n ω 1) (M (θ_hat n ω 0) (θ_hat n ω 1)) j k) P)
    (hθ_norm : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n ω - !₂[α₀, β₀]))
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun _ ↦ P) (multivariateGaussian 0 (sigmaMat τ α₀ β₀)))
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquaredMeasure r) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ waldCompositeStat τ m M n (θ_hat n ω))
      atTop W (fun _ ↦ P) P' := by
  have hr : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hθ_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ ‖θ_hat n ω - !₂[α₀, β₀]‖}) atTop (𝓝 0) :=
    fun _ hε ↦ tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr hθ_norm hε
  have hp_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ ‖(θ_hat n ω 0, θ_hat n ω 1) - (α₀, β₀)‖})
        atTop (𝓝 0) :=
    fun _ hε ↦ tendsto_pair_sub_prob_zero hθ_prob hε
  let f : ℝ × ℝ → Matrix (Fin r) (Fin r) ℝ :=
    fun p ↦ waldCompositeCovMat τ p.1 p.2 (M p.1 p.2)
  have hf_cont : ContinuousAt f (α₀, β₀) := continuousAt_waldCompositeCovMat hα₀ hβ₀ hτ hmom hM_cont
  have hV_hat : ∀ j k : Fin r, ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P.real
      {ω | ε ≤ |waldCompositeCovMat τ (θ_hat n ω 0) (θ_hat n ω 1)
          (M (θ_hat n ω 0) (θ_hat n ω 1)) j k -
        waldCompositeCovMat τ α₀ β₀ (M α₀ β₀) j k|}) atTop (𝓝 0) := by
    intro j k ε hε
    have hjk_cont : ContinuousAt (fun p : ℝ × ℝ ↦ f p j k) (α₀, β₀) :=
      (continuous_apply k).continuousAt.comp ((continuous_apply j).continuousAt.comp hf_cont)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hjk_cont ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
      (hp_prob δ hδ_pos)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra! hlt
    have hlt' : dist (θ_hat n ω 0, θ_hat n ω 1) (α₀, β₀) < δ := by
      simpa only [dist_eq_norm] using hlt
    have hlt'' := hδ hlt'
    rw [Real.dist_eq] at hlt''
    exact not_le_of_gt hlt'' hω
  let V_hat : ℕ → Ω → Matrix (Fin r) (Fin r) ℝ := fun n ω ↦
    waldCompositeCovMat τ (θ_hat n ω 0) (θ_hat n ω 1) (M (θ_hat n ω 0) (θ_hat n ω 1))
  have hres := tendstoInDistribution_compositeWald_of_normality hα₀ hβ₀ hτ hmom hm_fderiv hM_inj
    hθ_meas hm_meas V_hat hV_meas hV_hat hθ_norm hW
  have hpt : (fun (n : ℕ) ω ↦ ProbabilityTheory.compositeWaldStat √(n : ℝ) m !₂[α₀, β₀]
        (θ_hat n) (V_hat n) ω) =
      fun (n : ℕ) ω ↦ waldCompositeStat τ m M n (θ_hat n ω) := by
    ext n ω
    exact (waldCompositeStat_eq_compositeWaldStat τ α₀ β₀ hnull M n (θ_hat n) ω).symm
  simpa only [hpt] using hres

/-- **Theorem 2 (Section 3.2)**: under $H_0 : m(\alpha_0, \beta_0) = 0$ and standard regularity
and full-column-rank conditions on $m$ and its Jacobian $M$, `waldCompositeStat τ m M n (θ_hat n ω)`
converges in distribution to `chiSquaredMeasure r` for any compact-domain empirical maximizer
`θ_hat n`. -/
theorem tendstoInDistribution_waldCompositeStat_chiSquared {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {α₀ β₀ τ : ℝ} {r : ℕ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    (hnull : m !₂[α₀, β₀] = 0) (hm_meas : Measurable m)
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hm_fderiv : HasFDerivAt m
      (LinearMap.toContinuousLinearMap (M α₀ β₀).transpose.toEuclideanLin) !₂[α₀, β₀])
    (hM_meas : Measurable (fun p : ℝ × ℝ ↦ M p.1 p.2))
    (hM_cont : ContinuousAt (fun p : ℝ × ℝ ↦ M p.1 p.2) (α₀, β₀))
    (hM_inj : Function.Injective (M α₀ β₀).mulVec)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn K
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_hat n ω))
    {W : Ω' → ℝ} (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure r) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ waldCompositeStat τ m M n (θ_hat n ω))
      atTop W (fun _ ↦ P) P' := by
  have hθ_norm := tendstoInDistribution_mdpdeJoint_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hmom hK
    hKdom hKint hindep hX hθ_meas hmax (W := id) ⟨aemeasurable_id, Measure.map_id⟩
  have hp_meas (n : ℕ) : AEMeasurable (fun ω ↦ (θ_hat n ω 0, θ_hat n ω 1)) P :=
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).prodMk
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable)).comp_aemeasurable
      (hθ_meas n)
  exact tendstoInDistribution_waldCompositeStat_of_normality hα₀ hβ₀ hτ hmom hnull hm_fderiv
    hM_cont hM_inj hθ_meas (fun n ↦ hm_meas.comp_aemeasurable (hθ_meas n))
    (fun n j k ↦ (measurable_waldCompositeCovMat_entry τ hM_meas j k).comp_aemeasurable
      (hp_meas n))
    hθ_norm hW

/-- Concrete instantiation of Theorem 2 on the Borel-measurable joint MDPDE `mdpdeJointOn τ K`. -/
theorem tendstoInDistribution_waldCompositeStatOn_chiSquared {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {α₀ β₀ τ : ℝ} {r : ℕ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    (hnull : m !₂[α₀, β₀] = 0) (hm_meas : Measurable m)
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hm_fderiv : HasFDerivAt m
      (LinearMap.toContinuousLinearMap (M α₀ β₀).transpose.toEuclideanLin) !₂[α₀, β₀])
    (hM_meas : Measurable (fun p : ℝ × ℝ ↦ M p.1 p.2))
    (hM_cont : ContinuousAt (fun p : ℝ × ℝ ↦ M p.1 p.2) (α₀, β₀))
    (hM_inj : Function.Injective (M α₀ β₀).mulVec)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {W : Ω' → ℝ} (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure r) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ waldCompositeStat τ m M n (mdpdeJointOn τ K (fun i : Fin n ↦ X (i : ℕ) ω)))
      atTop W (fun _ ↦ P) P' := by
  have hmem₀ : (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) ∈ K := mem_of_mem_nhds hKint
  refine tendstoInDistribution_waldCompositeStat_chiSquared hα₀ hβ₀ hτ hmom hK hKdom hKint
    hnull hm_meas hm_fderiv hM_meas hM_cont hM_inj hindep hX
    (fun n ↦ (measurable_mdpdeJointOn hτ ⟨_, hmem₀⟩ hK
      (fun θ hθ ↦ ⟨(hKdom θ hθ).1, (hKdom θ hθ).2.1, (hKdom θ hθ).2.2.1⟩)
      (fun i ↦ hX_meas (i : ℕ))).aemeasurable) ?_ hW
  filter_upwards [ae_all_pos_of_hasLaw_logLogistic hX] with ω hpos
  exact Eventually.of_forall fun n ↦ isEmpiricalMaximizerOn_mdpdeJointOn hτ ⟨_, hmem₀⟩ hK
    (fun θ hθ ↦ ⟨(hKdom θ hθ).1, (hKdom θ hθ).2.1, (hKdom θ hθ).2.2.1⟩) (fun i ↦ hpos i)

/-- **Plug-in covariance equivalence remark (Section 3.2, line 513)**: under $H_0$, evaluating the
covariance matrix at the MDPDE $\hat{\theta}_\tau$ (`waldCompositeStat`) versus at the null
parameter $\theta_0$ (`waldCompositeNullCovStat`) yields asymptotically equivalent statistics
whose difference converges to `0` in `P.real`-probability. -/
theorem tendsto_measureReal_abs_waldCompositeStat_sub_nullCovStat_ge {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α₀ β₀ τ : ℝ} {r : ℕ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    (hnull : m !₂[α₀, β₀] = 0) (hm_meas : Measurable m)
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hm_fderiv : HasFDerivAt m
      (LinearMap.toContinuousLinearMap (M α₀ β₀).transpose.toEuclideanLin) !₂[α₀, β₀])
    (hM_cont : ContinuousAt (fun p : ℝ × ℝ ↦ M p.1 p.2) (α₀, β₀))
    (hM_inj : Function.Injective (M α₀ β₀).mulVec)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn K
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_hat n ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |waldCompositeStat τ m M n (θ_hat n ω) -
        waldCompositeNullCovStat τ α₀ β₀ m M n (θ_hat n ω)|})
      atTop (𝓝 0) := by
  have hr : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hθ_norm := tendstoInDistribution_mdpdeJoint_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hmom hK
    hKdom hKint hindep hX hθ_meas hmax (W := id) ⟨aemeasurable_id, Measure.map_id⟩
  have hdelta_raw := hθ_norm.smul_sub_of_hasFDerivAt hr
    (fun n ↦ hm_meas.comp_aemeasurable (hθ_meas n)) hm_fderiv
  have hdelta : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • m (θ_hat n ω)) atTop
      (fun z ↦ LinearMap.toContinuousLinearMap (M α₀ β₀).transpose.toEuclideanLin z)
      (fun _ ↦ P) (multivariateGaussian 0 (sigmaMat τ α₀ β₀)) := by
    have hpt : (fun (n : ℕ) ω ↦ √(n : ℝ) • (m (θ_hat n ω) - m !₂[α₀, β₀])) =
        fun (n : ℕ) ω ↦ √(n : ℝ) • m (θ_hat n ω) := by
      ext n ω; rw [hnull, sub_zero]
    rwa [hpt] at hdelta_raw
  have hθ_prob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤ ‖θ_hat n ω - !₂[α₀, β₀]‖}) atTop (𝓝 0) :=
    fun _ hδ ↦ tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr hθ_norm hδ
  have hp_prob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤ ‖(θ_hat n ω 0, θ_hat n ω 1) - (α₀, β₀)‖})
        atTop (𝓝 0) :=
    fun _ hδ ↦ tendsto_pair_sub_prob_zero hθ_prob hδ
  let V₀ : Matrix (Fin r) (Fin r) ℝ := waldCompositeCovMat τ α₀ β₀ (M α₀ β₀)
  have hV₀_pos : V₀.PosDef := posDef_waldCompositeCovMat hα₀ hβ₀ hτ hmom hM_inj
  have hinv_cont : ContinuousAt Inv.inv V₀ := by
    apply continuousAt_matrix_inv V₀
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hV₀_pos.det_pos.ne'
  have hcomp_cont : ContinuousAt
      (fun p : ℝ × ℝ ↦ (waldCompositeCovMat τ p.1 p.2 (M p.1 p.2))⁻¹) (α₀, β₀) :=
    hinv_cont.comp (f := fun p : ℝ × ℝ ↦ waldCompositeCovMat τ p.1 p.2 (M p.1 p.2))
      (continuousAt_waldCompositeCovMat hα₀ hβ₀ hτ hmom hM_cont)
  have hA_prob : ∀ j k : Fin r, ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ P.real
      {ω | δ ≤ |(waldCompositeCovMat τ (θ_hat n ω 0) (θ_hat n ω 1)
          (M (θ_hat n ω 0) (θ_hat n ω 1)))⁻¹ j k - V₀⁻¹ j k|}) atTop (𝓝 0) := by
    intro j k δ hδ
    have hjk : ContinuousAt
        (fun p : ℝ × ℝ ↦ (waldCompositeCovMat τ p.1 p.2 (M p.1 p.2))⁻¹ j k) (α₀, β₀) :=
      (continuous_apply k).continuousAt.comp ((continuous_apply j).continuousAt.comp hcomp_cont)
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hjk δ hδ
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
      (hp_prob η hη_pos)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra! hlt
    have hlt' : dist (θ_hat n ω 0, θ_hat n ω 1) (α₀, β₀) < η := by
      simpa only [dist_eq_norm] using hlt
    have hlt'' := hη hlt'
    rw [Real.dist_eq] at hlt''
    exact not_le_of_gt hlt'' hω
  have hquad := ProbabilityTheory.tendsto_measureReal_abs_inner_matrix_diff_ge hdelta hA_prob hε
  refine hquad.congr fun n ↦ ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq]
  have h1 : waldCompositeStat τ m M n (θ_hat n ω) =
      ⟪√(n : ℝ) • m (θ_hat n ω),
        (waldCompositeCovMat τ (θ_hat n ω 0) (θ_hat n ω 1)
          (M (θ_hat n ω 0) (θ_hat n ω 1)))⁻¹.toEuclideanLin (√(n : ℝ) • m (θ_hat n ω))⟫ := by
    rw [waldCompositeStat_def]
    conv_lhs => arg 1; rw [← Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [← ProbabilityTheory.mahalanobisForm_smul, ProbabilityTheory.mahalanobisForm_def]
  have h2 : waldCompositeNullCovStat τ α₀ β₀ m M n (θ_hat n ω) =
      ⟪√(n : ℝ) • m (θ_hat n ω), V₀⁻¹.toEuclideanLin (√(n : ℝ) • m (θ_hat n ω))⟫ := by
    rw [waldCompositeNullCovStat_def]
    conv_lhs => arg 1; rw [← Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [← ProbabilityTheory.mahalanobisForm_smul, ProbabilityTheory.mahalanobisForm_def]
  rw [h1, h2]

/-- **Null-evaluated covariance $\chi^2_r$ limit (Section 3.2, line 513 remark)**: under $H_0$,
`waldCompositeNullCovStat τ α₀ β₀ m M n (θ_hat n ω)` also converges in distribution to
`chiSquaredMeasure r`. -/
theorem tendstoInDistribution_waldCompositeNullCovStat_chiSquared {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {α₀ β₀ τ : ℝ} {r : ℕ} (hα₀ : 0 < α₀)
    (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    (hnull : m !₂[α₀, β₀] = 0) (hm_meas : Measurable m)
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hm_fderiv : HasFDerivAt m
      (LinearMap.toContinuousLinearMap (M α₀ β₀).transpose.toEuclideanLin) !₂[α₀, β₀])
    (hM_inj : Function.Injective (M α₀ β₀).mulVec)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn K
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_hat n ω))
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquaredMeasure r) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ waldCompositeNullCovStat τ α₀ β₀ m M n (θ_hat n ω))
      atTop W (fun _ ↦ P) P' := by
  have hθ_norm := tendstoInDistribution_mdpdeJoint_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hmom hK
    hKdom hKint hindep hX hθ_meas hmax (W := id) ⟨aemeasurable_id, Measure.map_id⟩
  let V_hat : ℕ → Ω → Matrix (Fin r) (Fin r) ℝ :=
    fun _ _ ↦ waldCompositeCovMat τ α₀ β₀ (M α₀ β₀)
  have hV_hat : ∀ j k : Fin r, ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P.real
      {ω | ε ≤ |V_hat n ω j k - waldCompositeCovMat τ α₀ β₀ (M α₀ β₀) j k|})
      atTop (𝓝 0) := by
    intro j k ε hε
    have hemp : {ω : Ω | ε ≤ |V_hat 0 ω j k - waldCompositeCovMat τ α₀ β₀ (M α₀ β₀) j k|} = ∅ := by
      ext _; simp [V_hat, not_le.mpr hε]
    have hset (n : ℕ) :
        {ω : Ω | ε ≤ |V_hat n ω j k - waldCompositeCovMat τ α₀ β₀ (M α₀ β₀) j k|} = ∅ := hemp
    simp_rw [hset, measureReal_empty]
    exact tendsto_const_nhds
  have hres := tendstoInDistribution_compositeWald_of_normality hα₀ hβ₀ hτ hmom hm_fderiv hM_inj
    hθ_meas (fun n ↦ hm_meas.comp_aemeasurable (hθ_meas n)) V_hat
    (fun _ _ _ ↦ aemeasurable_const) hV_hat hθ_norm hW
  have hpt : (fun (n : ℕ) ω ↦ ProbabilityTheory.compositeWaldStat √(n : ℝ) m !₂[α₀, β₀]
        (θ_hat n) (V_hat n) ω) =
      fun (n : ℕ) ω ↦ waldCompositeNullCovStat τ α₀ β₀ m M n (θ_hat n ω) := by
    ext n ω
    exact (waldCompositeNullCovStat_eq_compositeWaldStat τ α₀ β₀ hnull M n (θ_hat n) ω).symm
  simpa only [hpt] using hres

/-- Asymptotic level-`α_sig` rejection probability calibration for `waldCompositeStat`. -/
theorem tendsto_measureReal_waldCompositeStat_gt_quantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₀ β₀ τ α_sig : ℝ} {r : ℕ} (hr : 0 < r)
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ))
    (hα_sig : α_sig ∈ Set.Ioo (0 : ℝ) 1)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    (hnull : m !₂[α₀, β₀] = 0) (hm_meas : Measurable m)
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hm_fderiv : HasFDerivAt m
      (LinearMap.toContinuousLinearMap (M α₀ β₀).transpose.toEuclideanLin) !₂[α₀, β₀])
    (hM_meas : Measurable (fun p : ℝ × ℝ ↦ M p.1 p.2))
    (hM_cont : ContinuousAt (fun p : ℝ × ℝ ↦ M p.1 p.2) (α₀, β₀))
    (hM_inj : Function.Injective (M α₀ β₀).mulVec)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn K
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_hat n ω)) :
    Tendsto
      (fun n : ℕ ↦ P.real {ω | (TauCeti.Probability.chiSquaredMeasure r).quantile (1 - α_sig) <
        waldCompositeStat τ m M n (θ_hat n ω)})
      atTop (𝓝 α_sig) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure r) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg r)
  have hW : HasLaw (id : ℝ → ℝ) (TauCeti.Probability.chiSquaredMeasure r)
      (TauCeti.Probability.chiSquaredMeasure r) := ⟨aemeasurable_id, Measure.map_id⟩
  exact ProbabilityTheory.tendsto_measureReal_gt_chiSquaredQuantile (Nat.cast_pos.mpr hr)
    hα_sig.1 hα_sig.2
    (tendstoInDistribution_waldCompositeStat_chiSquared hα₀ hβ₀ hτ hmom hK hKdom hKint
      hnull hm_meas hm_fderiv hM_meas hM_cont hM_inj hindep hX hθ_meas hmax hW) hW

/-- Asymptotic level-`α_sig` rejection probability calibration for `waldCompositeStat` evaluated at
the concrete Borel-measurable joint MDPDE `mdpdeJointOn τ K`. -/
theorem tendsto_measureReal_waldCompositeStatOn_gt_quantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₀ β₀ τ α_sig : ℝ} {r : ℕ} (hr : 0 < r)
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ))
    (hα_sig : α_sig ∈ Set.Ioo (0 : ℝ) 1)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    (hnull : m !₂[α₀, β₀] = 0) (hm_meas : Measurable m)
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hm_fderiv : HasFDerivAt m
      (LinearMap.toContinuousLinearMap (M α₀ β₀).transpose.toEuclideanLin) !₂[α₀, β₀])
    (hM_meas : Measurable (fun p : ℝ × ℝ ↦ M p.1 p.2))
    (hM_cont : ContinuousAt (fun p : ℝ × ℝ ↦ M p.1 p.2) (α₀, β₀))
    (hM_inj : Function.Injective (M α₀ β₀).mulVec)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P) :
    Tendsto
      (fun n : ℕ ↦ P.real {ω | (TauCeti.Probability.chiSquaredMeasure r).quantile (1 - α_sig) <
        waldCompositeStat τ m M n (mdpdeJointOn τ K (fun i : Fin n ↦ X (i : ℕ) ω))})
      atTop (𝓝 α_sig) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure r) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg r)
  have hW : HasLaw (id : ℝ → ℝ) (TauCeti.Probability.chiSquaredMeasure r)
      (TauCeti.Probability.chiSquaredMeasure r) := ⟨aemeasurable_id, Measure.map_id⟩
  exact ProbabilityTheory.tendsto_measureReal_gt_chiSquaredQuantile (Nat.cast_pos.mpr hr)
    hα_sig.1 hα_sig.2
    (tendstoInDistribution_waldCompositeStatOn_chiSquared hα₀ hβ₀ hτ hmom hK hKdom hKint
      hnull hm_meas hm_fderiv hM_meas hM_cont hM_inj hX_meas hindep hX hW) hW

/-! ### 5. Fraser Power Consistency Under Fixed Alternatives -/

private lemma measureReal_gt_eq_one_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) (c : ℝ) :
    P.real {ω | c < Y ω} = 1 - P.real {ω | Y ω ≤ c} := by
  have hmap_le : (P.map Y).real (Iic c) = P.real {ω | Y ω ≤ c} := by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hY measurableSet_Iic, ← measureReal_def]
    rfl
  have hmap_gt : (P.map Y).real (Ioi c) = P.real {ω | c < Y ω} := by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hY measurableSet_Ioi, ← measureReal_def]
    rfl
  let _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  rw [← hmap_le, ← hmap_gt, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

private lemma tendsto_prob_gt_one_of_aemeasurable_ae_tendsto_atTop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ}
    (hS : ∀ n, AEMeasurable (S n) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ S n ω) atTop atTop) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | c < S n ω}) atTop (𝓝 1) := by
  let Z : ℕ → Ω → ℝ := fun n ω ↦ min (S n ω) (c + 1)
  have hZ_meas : ∀ n, AEMeasurable (Z n) P := fun n ↦
    (continuous_id.min continuous_const).measurable.comp_aemeasurable (hS n)
  have hZ_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (c + 1)) := by
    filter_upwards [hae] with ω hω
    exact tendsto_const_nhds.congr'
      ((hω.eventually (eventually_ge_atTop (c + 1))).mono fun n hn ↦ (min_eq_right hn).symm)
  have hZ_prob := tendsto_measureReal_of_aemeasurable_ae_tendsto hZ_meas hZ_ae zero_lt_one
  have hle_zero : Tendsto (fun n : ℕ ↦ P.real {ω | S n ω ≤ c}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
      hZ_prob
    simp only [Set.mem_ofPred_eq, Z] at hω ⊢
    rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]
    linarith
  have hgt_eq : (fun n : ℕ ↦ P.real {ω | c < S n ω}) =
      fun n : ℕ ↦ 1 - P.real {ω | S n ω ≤ c} :=
    funext fun n ↦ measureReal_gt_eq_one_sub_le (hS n) c
  rw [hgt_eq]
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hle_zero

private lemma continuous_inner_toEuclideanLin {r : ℕ} :
    Continuous (fun p : Matrix (Fin r) (Fin r) ℝ × EuclideanSpace ℝ (Fin r) ↦
      ⟪p.2, p.1.toEuclideanLin p.2⟫) := by
  have heq : (fun p : Matrix (Fin r) (Fin r) ℝ × EuclideanSpace ℝ (Fin r) ↦
      ⟪p.2, p.1.toEuclideanLin p.2⟫) =
      fun p ↦ ∑ j : Fin r, ∑ k : Fin r, p.2 j * p.2 k * p.1 j k := by
    ext ⟨A, y⟩
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq]
  have hterm : ∀ j k : Fin r, Continuous
      (fun p : Matrix (Fin r) (Fin r) ℝ × EuclideanSpace ℝ (Fin r) ↦
        p.2 j * p.2 k * p.1 j k) := fun j k ↦
    (((PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) j).comp continuous_snd).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) k).comp continuous_snd)).mul
      ((continuous_apply k).comp ((continuous_apply j).comp continuous_fst))
  fun_prop

/-- **Fraser power consistency under fixed alternatives (Section 3.2, lines 528–531)**: if
`(αStar, βStar)` violates $H_0$ (`m !₂[αStar, βStar] ≠ 0`), then for every `c : ℝ`,
`P.real {ω | c < waldCompositeStat ...}` converges to `1`. -/
theorem tendsto_measureReal_waldCompositeStat_gt_of_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {αStar βStar τ : ℝ} {r : ℕ}
    (hαS : 0 < αStar) (hβS : 0 < βStar) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition βStar (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < βStar + τ * (θ 1 - 1))
    (hmemS : (!₂[αStar, βStar] : EuclideanSpace ℝ (Fin 2)) ∈ K)
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    (hm_ne : m !₂[αStar, βStar] ≠ 0) (hm_meas : Measurable m)
    (hm_cont : ContinuousAt m !₂[αStar, βStar])
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hM_meas : Measurable (fun p : ℝ × ℝ ↦ M p.1 p.2))
    (hM_cont : ContinuousAt (fun p : ℝ × ℝ ↦ M p.1 p.2) (αStar, βStar))
    (hM_inj : Function.Injective (M αStar βStar).mulVec)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure αStar βStar) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn K
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_hat n ω))
    (c : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | c < waldCompositeStat τ m M n (θ_hat n ω)})
      atTop (𝓝 1) := by
  have hae_conv := ae_tendsto_mdpdeJoint_of_isEmpiricalMaximizerOn hαS hβS hτ hK hKdom hmemS
    hindep hX hmax
  let VStar : Matrix (Fin r) (Fin r) ℝ := waldCompositeCovMat τ αStar βStar (M αStar βStar)
  have hVStar_pos : VStar.PosDef := posDef_waldCompositeCovMat hαS hβS hτ hmom hM_inj
  have hinv_cont : ContinuousAt Inv.inv VStar := by
    apply continuousAt_matrix_inv VStar
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hVStar_pos.det_pos.ne'
  have hcov_inv_cont : ContinuousAt
      (fun p : ℝ × ℝ ↦ (waldCompositeCovMat τ p.1 p.2 (M p.1 p.2))⁻¹) (αStar, βStar) :=
    hinv_cont.comp (f := fun p : ℝ × ℝ ↦ waldCompositeCovMat τ p.1 p.2 (M p.1 p.2))
      (continuousAt_waldCompositeCovMat hαS hβS hτ hmom hM_cont)
  let δ : ℝ := ProbabilityTheory.mahalanobisForm VStar (m !₂[αStar, βStar])
  have hδ_pos : 0 < δ := ProbabilityTheory.mahalanobisForm_pos_of_ne_zero hVStar_pos hm_ne
  have hae_top : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ waldCompositeStat τ m M n (θ_hat n ω)) atTop atTop := by
    filter_upwards [hae_conv] with ω hω
    have hp_lim : Tendsto (fun n : ℕ ↦ (θ_hat n ω 0, θ_hat n ω 1)) atTop (𝓝 (αStar, βStar)) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).tendsto !₂[αStar, βStar]).comp
        hω).prodMk_nhds
        (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).tendsto !₂[αStar, βStar]).comp hω)
    have hq_lim : Tendsto (fun n : ℕ ↦ ProbabilityTheory.mahalanobisForm
        (waldCompositeCovMat τ (θ_hat n ω 0) (θ_hat n ω 1) (M (θ_hat n ω 0) (θ_hat n ω 1)))
        (m (θ_hat n ω))) atTop (𝓝 δ) := by
      have hpair := (hcov_inv_cont.tendsto.comp hp_lim).prodMk_nhds (hm_cont.tendsto.comp hω)
      simpa only [Function.comp_def, ProbabilityTheory.mahalanobisForm_def, δ, VStar] using
        continuous_inner_toEuclideanLin.continuousAt.tendsto.comp hpair
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa only [waldCompositeStat_def] using hnat.atTop_mul_pos hδ_pos hq_lim
  exact tendsto_prob_gt_one_of_aemeasurable_ae_tendsto_atTop
    (fun n ↦ (measurable_waldCompositeStat τ hm_meas hM_meas n).comp_aemeasurable (hθ_meas n))
    hae_top c

/-- Fraser power consistency at the level-`α_sig` chi-squared quantile threshold. -/
theorem tendsto_measureReal_waldCompositeStat_gt_quantile_of_ne_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {αStar βStar τ α_sig : ℝ}
    {r : ℕ} (hαS : 0 < αStar) (hβS : 0 < βStar) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition βStar (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < βStar + τ * (θ 1 - 1))
    (hmemS : (!₂[αStar, βStar] : EuclideanSpace ℝ (Fin 2)) ∈ K)
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    (hm_ne : m !₂[αStar, βStar] ≠ 0) (hm_meas : Measurable m)
    (hm_cont : ContinuousAt m !₂[αStar, βStar])
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hM_meas : Measurable (fun p : ℝ × ℝ ↦ M p.1 p.2))
    (hM_cont : ContinuousAt (fun p : ℝ × ℝ ↦ M p.1 p.2) (αStar, βStar))
    (hM_inj : Function.Injective (M αStar βStar).mulVec)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure αStar βStar) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn K
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_hat n ω)) :
    Tendsto
      (fun n : ℕ ↦ P.real {ω | (TauCeti.Probability.chiSquaredMeasure r).quantile (1 - α_sig) <
        waldCompositeStat τ m M n (θ_hat n ω)})
      atTop (𝓝 1) :=
  tendsto_measureReal_waldCompositeStat_gt_of_ne_zero hαS hβS hτ hmom hK hKdom hmemS hm_ne
    hm_meas hm_cont hM_meas hM_cont hM_inj hindep hX hθ_meas hmax _

/-- Fraser power consistency for the concrete Borel-measurable joint MDPDE `mdpdeJointOn τ K`. -/
theorem tendsto_measureReal_waldCompositeStatOn_gt_of_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {αStar βStar τ : ℝ} {r : ℕ}
    (hαS : 0 < αStar) (hβS : 0 < βStar) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition βStar (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < βStar + τ * (θ 1 - 1))
    (hmemS : (!₂[αStar, βStar] : EuclideanSpace ℝ (Fin 2)) ∈ K)
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    (hm_ne : m !₂[αStar, βStar] ≠ 0) (hm_meas : Measurable m)
    (hm_cont : ContinuousAt m !₂[αStar, βStar])
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hM_meas : Measurable (fun p : ℝ × ℝ ↦ M p.1 p.2))
    (hM_cont : ContinuousAt (fun p : ℝ × ℝ ↦ M p.1 p.2) (αStar, βStar))
    (hM_inj : Function.Injective (M αStar βStar).mulVec)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure αStar βStar) P)
    (c : ℝ) :
    Tendsto
      (fun n : ℕ ↦ P.real {ω | c <
        waldCompositeStat τ m M n (mdpdeJointOn τ K (fun i : Fin n ↦ X (i : ℕ) ω))})
      atTop (𝓝 1) := by
  refine tendsto_measureReal_waldCompositeStat_gt_of_ne_zero hαS hβS hτ hmom hK hKdom hmemS hm_ne
    hm_meas hm_cont hM_meas hM_cont hM_inj hindep hX
    (fun n ↦ (measurable_mdpdeJointOn hτ ⟨_, hmemS⟩ hK
      (fun θ hθ ↦ ⟨(hKdom θ hθ).1, (hKdom θ hθ).2.1, (hKdom θ hθ).2.2.1⟩)
      (fun i ↦ hX_meas (i : ℕ))).aemeasurable) ?_ c
  filter_upwards [ae_all_pos_of_hasLaw_logLogistic hX] with ω hpos
  exact Eventually.of_forall fun n ↦ isEmpiricalMaximizerOn_mdpdeJointOn hτ ⟨_, hmemS⟩ hK
    (fun θ hθ ↦ ⟨(hKdom θ hθ).1, (hKdom θ hθ).2.1, (hKdom θ hθ).2.2.1⟩) (fun i ↦ hpos i)

/-- Fraser power consistency at the level-`α_sig` chi-squared quantile threshold for the concrete
Borel-measurable joint MDPDE `mdpdeJointOn τ K`. -/
theorem tendsto_measureReal_waldCompositeStatOn_gt_quantile_of_ne_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {αStar βStar τ α_sig : ℝ}
    {r : ℕ} (hαS : 0 < αStar) (hβS : 0 < βStar) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition βStar (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < βStar + τ * (θ 1 - 1))
    (hmemS : (!₂[αStar, βStar] : EuclideanSpace ℝ (Fin 2)) ∈ K)
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    (hm_ne : m !₂[αStar, βStar] ≠ 0) (hm_meas : Measurable m)
    (hm_cont : ContinuousAt m !₂[αStar, βStar])
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hM_meas : Measurable (fun p : ℝ × ℝ ↦ M p.1 p.2))
    (hM_cont : ContinuousAt (fun p : ℝ × ℝ ↦ M p.1 p.2) (αStar, βStar))
    (hM_inj : Function.Injective (M αStar βStar).mulVec)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure αStar βStar) P) :
    Tendsto
      (fun n : ℕ ↦ P.real {ω | (TauCeti.Probability.chiSquaredMeasure r).quantile (1 - α_sig) <
        waldCompositeStat τ m M n (mdpdeJointOn τ K (fun i : Fin n ↦ X (i : ℕ) ω))})
      atTop (𝓝 1) :=
  tendsto_measureReal_waldCompositeStatOn_gt_of_ne_zero hαS hβS hτ hmom hK hKdom hmemS hm_ne
    hm_meas hm_cont hM_meas hM_cont hM_inj hX_meas hindep hX _

/-- Fraser power consistency under fixed alternatives for the null-evaluated plug-in covariance
variant `waldCompositeNullCovStat`. -/
theorem tendsto_measureReal_waldCompositeNullCovStat_gt_of_ne_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α₀ β₀ αStar βStar τ : ℝ} {r : ℕ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hαS : 0 < αStar) (hβS : 0 < βStar) (hτ : 0 ≤ τ)
    (hmom₀ : dpdMomentCondition β₀ (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < βStar + τ * (θ 1 - 1))
    (hmemS : (!₂[αStar, βStar] : EuclideanSpace ℝ (Fin 2)) ∈ K)
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    (hm_ne : m !₂[αStar, βStar] ≠ 0) (hm_meas : Measurable m)
    (hm_cont : ContinuousAt m !₂[αStar, βStar])
    (M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ)
    (hM_inj : Function.Injective (M α₀ β₀).mulVec)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure αStar βStar) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn K
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_hat n ω))
    (c : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | c < waldCompositeNullCovStat τ α₀ β₀ m M n (θ_hat n ω)})
      atTop (𝓝 1) := by
  have hae_conv := ae_tendsto_mdpdeJoint_of_isEmpiricalMaximizerOn hαS hβS hτ hK hKdom hmemS
    hindep hX hmax
  let V₀ : Matrix (Fin r) (Fin r) ℝ := waldCompositeCovMat τ α₀ β₀ (M α₀ β₀)
  have hV₀_pos : V₀.PosDef := posDef_waldCompositeCovMat hα₀ hβ₀ hτ hmom₀ hM_inj
  have hq_cont : Continuous (ProbabilityTheory.mahalanobisForm V₀) := by
    rw [funext (ProbabilityTheory.mahalanobisForm_eq_norm_sq_inv_cfcSqrt hV₀_pos)]; fun_prop
  let δ : ℝ := ProbabilityTheory.mahalanobisForm V₀ (m !₂[αStar, βStar])
  have hδ_pos : 0 < δ := ProbabilityTheory.mahalanobisForm_pos_of_ne_zero hV₀_pos hm_ne
  let S : ℕ → Ω → ℝ := fun n ω ↦ (n : ℝ) * ProbabilityTheory.mahalanobisForm V₀ (m (θ_hat n ω))
  have hae_top : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ S n ω) atTop atTop := by
    filter_upwards [hae_conv] with ω hω
    have hq_lim : Tendsto (fun n : ℕ ↦ ProbabilityTheory.mahalanobisForm V₀ (m (θ_hat n ω)))
        atTop (𝓝 δ) :=
      hq_cont.continuousAt.tendsto.comp (hm_cont.tendsto.comp hω)
    exact tendsto_natCast_atTop_atTop.atTop_mul_pos hδ_pos hq_lim
  have hS_meas : ∀ n, AEMeasurable (S n) P := fun n ↦
    (measurable_const.mul (hq_cont.measurable.comp hm_meas)).comp_aemeasurable (hθ_meas n)
  simp_rw [waldCompositeNullCovStat_def]
  exact tendsto_prob_gt_one_of_aemeasurable_ae_tendsto_atTop hS_meas hae_top c

/-! ### 6. Section 3.2 Erratum Counterexample and Concrete Composite-Null Benchmark -/

/-- Literal displayed formula for the classical composite-null Wald statistic in Section 3.2
(line 497) of `TestWaldLL.tex` in the well-typed $r = 2$ case,
omitting the constraint Jacobian $M(\hat{\theta})$ (and inverting $I$) in the middle matrix:
$W_n^{\mathrm{paper}}(\hat{\theta}) =
n\, m(\hat{\theta})^T J_0(\hat{\theta})^{-1} m(\hat{\theta})$. -/
def waldCompositePaper (m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (n : ℕ) (θ_hat : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (n : ℝ) * ProbabilityTheory.mahalanobisForm (JMat 0 (θ_hat 0) (θ_hat 1)) (m θ_hat)

/-- Definitional unfolding of `waldCompositePaper`. -/
theorem waldCompositePaper_def (m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (n : ℕ) (θ_hat : EuclideanSpace ℝ (Fin 2)) :
    waldCompositePaper m n θ_hat =
      (n : ℝ) * ProbabilityTheory.mahalanobisForm (JMat 0 (θ_hat 0) (θ_hat 1)) (m θ_hat) := by rfl

/-- For the scaled constraint `m θ = !₂[2 * (θ 0 - α₀), 2 * (θ 1 - β₀)]`, the literal line-497
formula `waldCompositePaper` expands to `4 * n * mahalanobisForm (JMat 0 (θ_hat 0) (θ_hat 1))
(θ_hat - !₂[α₀, β₀])`. -/
theorem waldCompositePaper_two_smul_eq (α₀ β₀ : ℝ) (n : ℕ)
    (θ_hat : EuclideanSpace ℝ (Fin 2)) :
    waldCompositePaper (fun θ ↦ !₂[2 * (θ 0 - α₀), 2 * (θ 1 - β₀)]) n θ_hat =
      4 * (n : ℝ) * ProbabilityTheory.mahalanobisForm (JMat 0 (θ_hat 0) (θ_hat 1))
        (θ_hat - !₂[α₀, β₀]) := by
  have hm_eq : (!₂[2 * (θ_hat 0 - α₀), 2 * (θ_hat 1 - β₀)] : EuclideanSpace ℝ (Fin 2)) =
      (2 : ℝ) • (θ_hat - !₂[α₀, β₀]) := by
    ext i; fin_cases i <;> simp
  rw [waldCompositePaper_def, hm_eq, ProbabilityTheory.mahalanobisForm_smul]
  ring

private lemma map_four_mahalanobisForm_JMat_zero_1_5_ne_chiSquared_two :
    (multivariateGaussian 0 (JMat 0 1 5)⁻¹).map
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ 4 * ProbabilityTheory.mahalanobisForm (JMat 0 1 5) x) ≠
      chiSquaredMeasure 2 := by
  intro heq
  have h1pos : (0 : ℝ) < 1 := one_pos
  have h5pos : (0 : ℝ) < 5 := by norm_num
  have hJ := posDef_JMat h1pos h5pos le_rfl (dpdMomentCondition_zero 5)
  let S : Matrix (Fin 2) (Fin 2) ℝ := (JMat 0 1 5)⁻¹
  have hS : S.PosDef := hJ.inv
  have hJ11 : J11 0 1 5 = 25 / 3 := by rw [J11_zero h1pos h5pos]; norm_num
  have hJ12 : J12 0 1 5 = 0 := J12_zero h1pos h5pos
  have hJ22 : J22 0 1 5 = (3 + Real.pi ^ 2) / 225 := by rw [J22_zero 1 h5pos]; norm_num
  have hJdiag : JMat 0 1 5 = Matrix.diagonal ![25 / 3, (3 + Real.pi ^ 2) / 225] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [JMat_zero_zero, JMat_zero_one, JMat_one_zero,
      JMat_one_one, hJ11, hJ12, hJ22]
  have hSdiag : S = Matrix.diagonal ![3 / 25, 225 / (3 + Real.pi ^ 2)] := by
    apply Matrix.inv_eq_left_inv
    rw [hJdiag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i
    · norm_num
    · dsimp; field_simp
  have hS_psd : S.PosSemidef := hS.posSemidef
  have hB_psd : (CFC.sqrt S * S * CFC.sqrt S).PosSemidef := by
    have hsqrt_symm : (CFC.sqrt S)ᴴ = CFC.sqrt S :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
    have hraw := hS_psd.conjTranspose_mul_mul_same (CFC.sqrt S)
    rwa [hsqrt_symm] at hraw
  have hpencil : (1 - (2 * (-1 : ℝ)) • (CFC.sqrt S * S * CFC.sqrt S)).PosDef := by
    have hrew : (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (2 * (-1 : ℝ)) • (CFC.sqrt S * S * CFC.sqrt S) =
        1 + (2 : ℝ) • (CFC.sqrt S * S * CFC.sqrt S) := by
      ext i j; simp [sub_eq_add_neg]
    rw [hrew]
    exact Matrix.PosDef.one.add_posSemidef (hB_psd.smul (by norm_num : (0 : ℝ) ≤ 2))
  have hmgf_S : mgf (matrixQuadForm S) (multivariateGaussian 0 S) (-1) =
      (1 - (2 * (-1 : ℝ)) • (S * S)).det ^ (-1 / 2 : ℝ) := by
    have heq_f : matrixQuadForm S = fun x ↦ ⟪x, S.toEuclideanLin x⟫ :=
      funext (matrixQuadForm_def _)
    rw [heq_f]
    exact mgf_inner_toEuclideanLin_multivariateGaussian hS_psd hS.isHermitian hpencil
  have hmgf_lhs :
      mgf id ((multivariateGaussian 0 S).map
          (fun x : EuclideanSpace ℝ (Fin 2) ↦
            4 * ProbabilityTheory.mahalanobisForm (JMat 0 1 5) x)) (-1 / 4) =
        mgf (matrixQuadForm S) (multivariateGaussian 0 S) (-1) := by
    have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        4 * ProbabilityTheory.mahalanobisForm (JMat 0 1 5) x) := by
      have hfn : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          4 * ProbabilityTheory.mahalanobisForm (JMat 0 1 5) x) =
          fun x ↦ 4 * ⟪x, S.toEuclideanLin x⟫ := by
        ext x; rw [ProbabilityTheory.mahalanobisForm_def]
      rw [hfn]; fun_prop
    rw [congrFun (mgf_id_map hmeas.aemeasurable) (-1 / 4)]
    simp only [mgf]
    congr 1; ext x
    rw [ProbabilityTheory.mahalanobisForm_def, matrixQuadForm_def]
    dsimp [S]; ring_nf
  have hmgf_rhs : mgf id (chiSquaredMeasure 2) (-1 / 4) = 2 / 3 := by
    rw [mgf_id_chiSquaredMeasure zero_le_two (by norm_num)]
    norm_num
  have hdet_val : (1 - (2 * (-1 : ℝ)) • (S * S)).det =
      (1 + 2 * (3 / 25 : ℝ) ^ 2) * (1 + 2 * (225 / (3 + Real.pi ^ 2)) ^ 2) := by
    rw [hSdiag, Matrix.diagonal_mul_diagonal]
    have hM : (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (2 * (-1 : ℝ)) • Matrix.diagonal (fun i ↦ ![3 / 25, 225 / (3 + Real.pi ^ 2)] i *
          ![3 / 25, 225 / (3 + Real.pi ^ 2)] i) =
        Matrix.diagonal ![1 + 2 * (3 / 25 : ℝ) ^ 2,
          1 + 2 * (225 / (3 + Real.pi ^ 2)) ^ 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [hM, Matrix.det_diagonal, Fin.prod_univ_two]; rfl
  have hdet_gt : (9 : ℝ) < (1 - (2 * (-1 : ℝ)) • (S * S)).det := by
    rw [hdet_val]
    have hpi_ub : 3 + Real.pi ^ 2 < 19 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    have hfrac : (11 : ℝ) < 225 / (3 + Real.pi ^ 2) :=
      (lt_div_iff₀ (by positivity)).mpr (by linarith)
    have h1 : (1 : ℝ) < 1 + 2 * (3 / 25 : ℝ) ^ 2 := by norm_num
    have h2 : (9 : ℝ) < 1 + 2 * (225 / (3 + Real.pi ^ 2)) ^ 2 := by nlinarith
    nlinarith
  have hmgf_eq : ((1 - (2 * (-1 : ℝ)) • (S * S)).det) ^ (-1 / 2 : ℝ) = 2 / 3 := by
    rw [← hmgf_S, ← hmgf_lhs, heq, hmgf_rhs]
  set D : ℝ := (1 - (2 * (-1 : ℝ)) • (S * S)).det
  have hD_pos : 0 < D := by linarith
  have hsq : (D ^ (-1 / 2 : ℝ)) ^ (2 : ℕ) = (2 / 3 : ℝ) ^ (2 : ℕ) :=
    congrArg (fun x : ℝ ↦ x ^ (2 : ℕ)) hmgf_eq
  rw [← Real.rpow_natCast (D ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul hD_pos.le] at hsq
  have hexp : (-1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
  have hinv_eq : D⁻¹ = 4 / 9 := by rw [hexp, Real.rpow_neg_one] at hsq; linarith
  have hmul_one : D * D⁻¹ = 1 := mul_inv_cancel₀ hD_pos.ne'
  nlinarith

private lemma measurable_waldCompositePaper_two (n : ℕ) :
    Measurable (waldCompositePaper (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      !₂[2 * (θ 0 - 1), 2 * (θ 1 - 5)]) n) := by
  have hp : Measurable (fun θ : EuclideanSpace ℝ (Fin 2) ↦ (θ 0, θ 1)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).prodMk
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable)
  have hJ : ∀ j k : Fin 2,
      Measurable (fun θ : EuclideanSpace ℝ (Fin 2) ↦ JMat 0 (θ 0) (θ 1) j k) :=
    fun j k ↦ (measurable_JMat_entry 0 j k).comp hp
  have hmP : Measurable (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      (!₂[2 * (θ 0 - 1), 2 * (θ 1 - 5)] : EuclideanSpace ℝ (Fin 2))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ by
        fin_cases i
        · exact measurable_const.mul
            (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).sub measurable_const)
        · exact measurable_const.mul
            (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable).sub measurable_const))
  rw [show waldCompositePaper (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      !₂[2 * (θ 0 - 1), 2 * (θ 1 - 5)]) n = fun θ ↦ (n : ℝ) *
      ProbabilityTheory.mahalanobisForm (JMat 0 (θ 0) (θ 1)) !₂[2 * (θ 0 - 1), 2 * (θ 1 - 5)]
    from funext fun θ ↦ waldCompositePaper_def _ n θ]
  exact measurable_const.mul (measurable_mahalanobisForm_of_meas hJ hmP)

/-- At the simulation null `(α₀, β₀, τ) = (1, 5, 0)` with `r = 2` and
`m θ = !₂[2 * (θ 0 - 1), 2 * (θ 1 - 5)]`, the literal line-497 statistic `waldCompositePaper`
converges in distribution to `4 * mahalanobisForm (JMat 0 1 5) Z` (with `Z ~ N(0, (JMat 0 1 5)⁻¹)`)
rather than `χ²_2`, refuting line 497. -/
theorem not_tendstoInDistribution_waldCompositePaper_chiSquared_two {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure 1 5) P)
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquaredMeasure 2) P') :
    ¬ TendstoInDistribution
      (fun (n : ℕ) ω ↦ waldCompositePaper (fun θ ↦ !₂[2 * (θ 0 - 1), 2 * (θ 1 - 5)]) n
        (mdpdeJointOn 0 (Metric.closedBall !₂[1, 5] (1 / 2)) (fun i : Fin n ↦ X (i : ℕ) ω)))
      atTop W (fun _ ↦ P) P' := by
  intro hconv
  set K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall !₂[1, 5] (1 / 2)
  set θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2) :=
    fun n ω ↦ mdpdeJointOn 0 K (fun i : Fin n ↦ X (i : ℕ) ω)
  have hK : IsCompact K := ProperSpace.isCompact_closedBall _ _
  have hKint : K ∈ 𝓝 (!₂[(1 : ℝ), 5] : EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall_mem_nhds _ (by norm_num)
  have hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) 0 ∧
      0 < 5 + 0 * (θ 1 - 1) :=
    fun _ hθ ↦ closedBall_param_dom (by norm_num) (by norm_num) hθ
  have hθ_meas : ∀ n, AEMeasurable (θ_hat n) P := fun n ↦
    (measurable_mdpdeJointOn le_rfl ⟨_, mem_of_mem_nhds hKint⟩ hK
      (fun θ hθ ↦ ⟨(hKdom θ hθ).1, (hKdom θ hθ).2.1, (hKdom θ hθ).2.2.1⟩)
      (fun i ↦ hX_meas (i : ℕ))).aemeasurable
  have hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn K
        (fun θ ↦ llEmpiricalDPDObjective 0 (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_hat n ω) := by
    filter_upwards [ae_all_pos_of_hasLaw_logLogistic hX] with ω hpos
    exact Eventually.of_forall fun n ↦ isEmpiricalMaximizerOn_mdpdeJointOn le_rfl
      ⟨_, mem_of_mem_nhds hKint⟩ hK
      (fun θ hθ ↦ ⟨(hKdom θ hθ).1, (hKdom θ hθ).2.1, (hKdom θ hθ).2.2.1⟩) (fun i ↦ hpos i)
  have hmom0 : dpdMomentCondition (5 : ℝ) (2 * 0) := by
    rw [mul_zero]; exact dpdMomentCondition_zero 5
  have hθ_norm := tendstoInDistribution_mdpdeJoint_of_isEmpiricalMaximizerOn one_pos
    (by norm_num : (0 : ℝ) < 5) le_rfl hmom0 hK hKdom hKint hindep hX hθ_meas hmax
    (W := id) ⟨aemeasurable_id, Measure.map_id⟩
  let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ 4 * ProbabilityTheory.mahalanobisForm (JMat 0 1 5) x
  have hg_cont : Continuous g := by
    have heq : g = fun x ↦ 4 * ⟪x, (JMat 0 1 5)⁻¹.toEuclideanLin x⟫ := by
      ext x; dsimp [g]; rw [ProbabilityTheory.mahalanobisForm_def]
    rw [heq]; fun_prop
  have hlim_const := hθ_norm.continuous_comp hg_cont
  have hr : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hθ_prob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤ ‖θ_hat n ω - !₂[1, 5]‖}) atTop (𝓝 0) :=
    fun _ hδ ↦ tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr hθ_norm hδ
  have hp_prob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤ ‖(θ_hat n ω 0, θ_hat n ω 1) - (1, 5)‖})
        atTop (𝓝 0) :=
    fun _ hδ ↦ tendsto_pair_sub_prob_zero hθ_prob hδ
  have hJ_pos := posDef_JMat one_pos (by norm_num : (0 : ℝ) < 5) le_rfl (dpdMomentCondition_zero 5)
  have hinv_cont : ContinuousAt Inv.inv (JMat 0 1 5) := by
    apply continuousAt_matrix_inv (JMat 0 1 5)
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hJ_pos.det_pos.ne'
  have hJ_cont : ContinuousAt (fun p : ℝ × ℝ ↦ JMat 0 p.1 p.2) (1, 5) := by
    have hinv_S : ContinuousAt Inv.inv (sigmaMat 0 1 5) := by
      apply continuousAt_matrix_inv (sigmaMat 0 1 5)
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (posDef_sigmaMat one_pos (by norm_num : (0 : ℝ) < 5) le_rfl
        hmom0).det_pos.ne'
    have hS_cont : ContinuousAt (fun p : ℝ × ℝ ↦ sigmaMat 0 p.1 p.2) (1, 5) :=
      (continuousOn_sigmaMat (τ := 0) le_rfl).continuousAt
        (mem_of_superset (((isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_const continuous_snd)).mem_nhds
          ⟨one_pos, (by norm_num : (0 : ℝ) < 5)⟩)
          fun p hp ↦ ⟨hp.1, hp.2, by rw [mul_zero]; exact dpdMomentCondition_zero p.2⟩)
    have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ (sigmaMat 0 p.1 p.2)⁻¹) (1, 5) :=
      hinv_S.comp (f := fun p : ℝ × ℝ ↦ sigmaMat 0 p.1 p.2) hS_cont
    have hev : (fun p : ℝ × ℝ ↦ (sigmaMat 0 p.1 p.2)⁻¹) =ᶠ[𝓝 (1, 5)]
        fun p ↦ JMat 0 p.1 p.2 := by
      filter_upwards [((isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_const continuous_snd)).mem_nhds
          ⟨one_pos, (by norm_num : (0 : ℝ) < 5)⟩] with p hp
      have hu := isUnit_iff_ne_zero.mpr (posDef_JMat hp.1 hp.2 le_rfl
        (dpdMomentCondition_zero p.2)).det_pos.ne'
      rw [sigmaMat_zero hp.1 hp.2, Matrix.nonsing_inv_nonsing_inv _ hu]
    exact hcont.congr hev
  have hJinv_cont : ContinuousAt (fun p : ℝ × ℝ ↦ (JMat 0 p.1 p.2)⁻¹) (1, 5) :=
    hinv_cont.comp (f := fun p : ℝ × ℝ ↦ JMat 0 p.1 p.2) hJ_cont
  have hA_prob : ∀ j k : Fin 2, ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ P.real
      {ω | δ ≤ |(JMat 0 (θ_hat n ω 0) (θ_hat n ω 1))⁻¹ j k -
        (JMat 0 1 5)⁻¹ j k|}) atTop (𝓝 0) := by
    intro j k δ hδ
    have hjk : ContinuousAt (fun p : ℝ × ℝ ↦ (JMat 0 p.1 p.2)⁻¹ j k) (1, 5) :=
      (continuous_apply k).continuousAt.comp ((continuous_apply j).continuousAt.comp hJinv_cont)
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hjk δ hδ
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
      (hp_prob η hη_pos)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra! hlt
    have hlt' : dist (θ_hat n ω 0, θ_hat n ω 1) (1, 5) < η := by
      simpa only [dist_eq_norm] using hlt
    have hlt'' := hη hlt'
    rw [Real.dist_eq] at hlt''
    exact not_le_of_gt hlt'' hω
  set mPaper : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun θ ↦ !₂[2 * (θ 0 - 1), 2 * (θ 1 - 5)]
  have hdist_zero : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P.real
      {ω | ε ≤ dist (waldCompositePaper mPaper n (θ_hat n ω))
        ((g ∘ fun ω' ↦ √(n : ℝ) • (θ_hat n ω' - !₂[1, 5])) ω)}) atTop (𝓝 0) := by
    intro ε hε
    have hquad := ProbabilityTheory.tendsto_measureReal_abs_inner_matrix_diff_ge hθ_norm hA_prob
      (div_pos hε (by norm_num : (0 : ℝ) < 4))
    refine hquad.congr fun n ↦ ?_
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq, Function.comp_apply]
    have h_dist : dist (waldCompositePaper mPaper n (θ_hat n ω))
          (g (√(n : ℝ) • (θ_hat n ω - !₂[1, 5]))) =
        4 * |⟪√(n : ℝ) • (θ_hat n ω - !₂[1, 5]),
              (JMat 0 (θ_hat n ω 0) (θ_hat n ω 1))⁻¹.toEuclideanLin
                (√(n : ℝ) • (θ_hat n ω - !₂[1, 5]))⟫ -
            ⟪√(n : ℝ) • (θ_hat n ω - !₂[1, 5]),
              (JMat 0 1 5)⁻¹.toEuclideanLin (√(n : ℝ) • (θ_hat n ω - !₂[1, 5]))⟫| := by
      have hn_sq : (n : ℝ) * ProbabilityTheory.mahalanobisForm
            (JMat 0 (θ_hat n ω 0) (θ_hat n ω 1)) (θ_hat n ω - !₂[1, 5]) =
          ⟪√(n : ℝ) • (θ_hat n ω - !₂[1, 5]),
            (JMat 0 (θ_hat n ω 0) (θ_hat n ω 1))⁻¹.toEuclideanLin
              (√(n : ℝ) • (θ_hat n ω - !₂[1, 5]))⟫ := by
        conv_lhs => arg 1; rw [← Real.sq_sqrt (Nat.cast_nonneg n)]
        rw [← ProbabilityTheory.mahalanobisForm_smul, ProbabilityTheory.mahalanobisForm_def]
      dsimp only [g]
      rw [Real.dist_eq, ProbabilityTheory.mahalanobisForm_def,
        waldCompositePaper_two_smul_eq 1 5 n (θ_hat n ω), mul_assoc, hn_sq, ← mul_sub,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    rw [h_dist]
    constructor <;> intro h <;> linarith
  have hpaper_meas : ∀ n, AEMeasurable (fun ω ↦ waldCompositePaper mPaper n (θ_hat n ω)) P :=
    fun n ↦ (measurable_waldCompositePaper_two n).comp_aemeasurable (hθ_meas n)
  have hlim_paper := tendstoInDistribution_of_tendsto_measure_dist_ge hlim_const hpaper_meas
    hdist_zero
  have huniq := tendsto_nhds_unique hlim_paper.tendsto hconv.tendsto
  have hmeas_eq := congrArg (fun μ : ProbabilityMeasure ℝ ↦ (μ : Measure ℝ)) huniq
  simp only [ProbabilityMeasure.coe_mk] at hmeas_eq
  rw [sigmaMat_zero one_pos (by norm_num : (0 : ℝ) < 5), hW.map_eq] at hmeas_eq
  exact map_four_mahalanobisForm_JMat_zero_1_5_ne_chiSquared_two hmeas_eq

private lemma linear_constraint_fderiv_inj (a b : ℝ) :
    HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ (!₂[θ 1 - 5 * θ 0] : EuclideanSpace ℝ (Fin 1)))
        (LinearMap.toContinuousLinearMap
          (Matrix.of ![![(-5 : ℝ)], ![1]]).transpose.toEuclideanLin) !₂[a, b] ∧
      Function.Injective (Matrix.of ![![(-5 : ℝ)], ![1]]).mulVec := by
  refine ⟨?_, fun x y hxy ↦ ?_⟩
  · have hp0 : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1 - 5 * θ 0)
        ((EuclideanSpace.proj (𝕜 := ℝ) 1) - (5 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) 0))
        !₂[a, b] :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt.sub
        ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.const_mul 5)
    have hpi : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ ![θ 1 - 5 * θ 0])
        (ContinuousLinearMap.pi
          ![(EuclideanSpace.proj (𝕜 := ℝ) 1) - (5 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) 0)])
        !₂[a, b] :=
      hasFDerivAt_pi.mpr fun i ↦ by fin_cases i; exact hp0
    refine (((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv :
      (Fin 1 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1)).hasFDerivAt.comp !₂[a, b] hpi).congr_fderiv ?_
    ext x i; fin_cases i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · ext i; fin_cases i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hxy 1

/-- Concrete $r = 1$ composite-null benchmark (`m θ = !₂[θ 1 - 5 * θ 0]` at `(α₀, β₀) = (1, 5)`):
all regularity, full-column-rank, and compact-domain hypotheses hold jointly on
`K = Metric.closedBall !₂[1, 5] (1 / 2)` for `τ = 0`, yielding `waldCompositeStatOn →_d χ²_1`. -/
theorem tendstoInDistribution_waldCompositeStatOn_linear_constraint_benchmark {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure 1 5) P)
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquaredMeasure 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ waldCompositeStat 0 (fun θ ↦ !₂[θ 1 - 5 * θ 0])
        (fun _ _ ↦ Matrix.of ![![(-5 : ℝ)], ![1]]) n
        (mdpdeJointOn 0 (Metric.closedBall !₂[1, 5] (1 / 2)) (fun i : Fin n ↦ X (i : ℕ) ω)))
      atTop W (fun _ ↦ P) P' := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall !₂[(1 : ℝ), 5] (1 / 2)
  let m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun θ ↦ !₂[θ 1 - 5 * θ 0]
  let M : ℝ → ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun _ _ ↦ Matrix.of ![![(-5 : ℝ)], ![1]]
  have hK : IsCompact K := ProperSpace.isCompact_closedBall _ _
  have hKint : K ∈ 𝓝 (!₂[(1 : ℝ), 5] : EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall_mem_nhds _ (by norm_num)
  have hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) 0 ∧
      0 < (5 : ℝ) + 0 * (θ 1 - 1) :=
    fun _ hθ ↦ closedBall_param_dom (by norm_num) (by norm_num) hθ
  have hnull : m !₂[(1 : ℝ), 5] = 0 := by ext i; fin_cases i; simp [m]
  have hm_meas : Measurable m :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ by
        fin_cases i
        exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable).sub
          (measurable_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable)))
  obtain ⟨hm_fderiv, hM_inj⟩ := linear_constraint_fderiv_inj 1 5
  have hW' : HasLaw W (chiSquaredMeasure ((1 : ℕ) : ℝ)) P' := by
    simpa only [Nat.cast_one] using hW
  exact tendstoInDistribution_waldCompositeStatOn_chiSquared (α₀ := 1) (β₀ := 5) (τ := 0) (r := 1)
    (K := K) (m := m) (M := M) one_pos (by norm_num) le_rfl
    (by rw [mul_zero]; exact dpdMomentCondition_zero 5) hK hKdom hKint hnull hm_meas hm_fderiv
    measurable_const continuousAt_const hM_inj hX_meas hindep hX hW'

/-- Concrete $r = 1$ fixed-alternative power benchmark (`m θ = !₂[θ 1 - 5 * θ 0]` evaluated at
`(αStar, βStar) = (2, 5)` on `K = Metric.closedBall !₂[2, 5] (1 / 2)`): the level-`α_sig`
rejection probability converges to `1`. -/
theorem tendsto_measureReal_waldCompositeStatOn_linear_constraint_power_benchmark {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (α_sig : ℝ) {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure 2 5) P) :
    Tendsto
      (fun n : ℕ ↦ P.real {ω | (chiSquaredMeasure 1).quantile (1 - α_sig) <
        waldCompositeStat 0 (fun θ ↦ !₂[θ 1 - 5 * θ 0])
          (fun _ _ ↦ Matrix.of ![![(-5 : ℝ)], ![1]]) n
          (mdpdeJointOn 0 (Metric.closedBall !₂[2, 5] (1 / 2)) (fun i : Fin n ↦ X (i : ℕ) ω))})
      atTop (𝓝 1) := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall !₂[(2 : ℝ), 5] (1 / 2)
  let m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun θ ↦ !₂[θ 1 - 5 * θ 0]
  let M : ℝ → ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun _ _ ↦ Matrix.of ![![(-5 : ℝ)], ![1]]
  have hK : IsCompact K := ProperSpace.isCompact_closedBall _ _
  have hmemS : (!₂[(2 : ℝ), 5] : EuclideanSpace ℝ (Fin 2)) ∈ K :=
    Metric.mem_closedBall_self (by norm_num)
  have hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) 0 ∧
      0 < (5 : ℝ) + 0 * (θ 1 - 1) :=
    fun _ hθ ↦ closedBall_param_dom (by norm_num) (by norm_num) hθ
  have hm_ne : m !₂[(2 : ℝ), 5] ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    norm_num [m] at h0
  have hm_cont : Continuous m :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by
        fin_cases i
        exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).sub
          (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)))
  obtain ⟨_, hM_inj⟩ := linear_constraint_fderiv_inj 2 5
  simpa only [Nat.cast_one] using
    tendsto_measureReal_waldCompositeStatOn_gt_quantile_of_ne_zero (αStar := 2) (βStar := 5)
      (τ := 0) (α_sig := α_sig) (r := 1) (K := K) (m := m) (M := M) (by norm_num) (by norm_num)
      le_rfl (by rw [mul_zero]; exact dpdMomentCondition_zero 5) hK hKdom hmemS hm_ne
      hm_cont.measurable hm_cont.continuousAt measurable_const continuousAt_const
      hM_inj hX_meas hindep hX

end Papers.arxiv_2503_14447

end
