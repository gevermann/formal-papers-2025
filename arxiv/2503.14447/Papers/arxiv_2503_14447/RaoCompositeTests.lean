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
public import Papers.arxiv_2503_14447.RMDPDEAsymptotics
public import Papers.arxiv_2503_14447.WaldCompositeCov
public import TauCeti.Probability.Distributions.ChiSquared.Quantile

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.SalicruTest
import PaperLib.Statistics.Asymptotic.WaldWilks.Perturbation
import PaperLib.Statistics.Asymptotic.WaldWilks.Trilogy
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.LogLogistic.Moments

/-!
# Log-Logistic RMDPDE Rao-Type Composite-Null Asymptotics and Section 5 Errata

This module builds on `RMDPDEAsymptotics`, `RaoCompositeMatrix`, and `WaldCompositeCov` to
formalize the asymptotic distribution theory for the composite-null Rao-type test statistic
`raoCompositeStat` (Section 4.2, lines 938–960 of `TestWaldLL.tex`)
and the simulation-study formula discrepancies in Section 5 (line 1127):

1. **Joint measurability & projected score normality**: Borel measurability of `dpdScoreAlpha`,
   `dpdScoreBeta`, `dpdScoreAvgVec`, `QMat`, `sigmaRaoMat`, and the projected restricted score
   $Q_\tau(\tilde{\theta}_{n,\tau})^T \sqrt{n} U_{n,\tau}(\tilde{\theta}_{n,\tau})$, together with
   weak convergence to $\mathcal{N}(0, \Sigma_\tau^{\mathrm{Rao}}(\theta_0))$.
2. **Composite-null $\chi^2_r$ limit & level calibration**: unconditional convergence
   `raoCompositeStat →_d χ²_r` and asymptotic level-$\alpha_{\mathrm{sig}}$ rejection calibration
   for both general restricted empirical maximizers and the concrete estimator `rmdpdeOn`.
3. **Concrete $(\alpha_0, \beta_0) = (1, 5)$ benchmarks**: joint non-vacuity verification of the
   $r = 1$ composite-null Rao $\chi^2_1$ limit and the Section 5 simple-null scale Rao benchmark.
4. **Section 5 line-1127 simulation counterexamples**: `raoSimpleAlphaSimPaper` refuting the
   displayed $R_{n,\tau}(\hat{\alpha}_\tau)$ formula both at $\tau = 0$ (missing square) and at
   $\tau = 1$ (missing square, missing $1/n$ scaling relative to the constant term, and
   $\beta^5 / \alpha_0^6$ in place of $\beta^\tau / \alpha_0^{\tau + 1}$).

## Main declarations

- **Measurability**: `measurable_dpdScoreAlpha_joint`, `measurable_dpdScoreBeta_joint`,
  `measurable_dpdScoreAvgVec_joint`, `measurable_QMat_entry`, `measurable_sigmaRaoMat_entry`,
  `measurable_projected_score_pair`.
- **Projected score & composite-null Rao $\chi^2_r$ asymptotics**:
  `tendstoInDistribution_projected_restricted_score_of_isEmpiricalMaximizerOn`,
  `tendstoInDistribution_raoCompositeStat_of_isEmpiricalMaximizerOn`,
  `tendstoInDistribution_raoCompositeStatOn_chiSquared`,
  `tendsto_measureReal_raoCompositeStat_gt_quantile`,
  `tendsto_measureReal_raoCompositeStatOn_gt_quantile`.
- **Concrete `(1, 5)` benchmarks & Section 5 errata**:
  `tendstoInDistribution_raoCompositeStatOn_linear_constraint_benchmark`,
  `tendstoInDistribution_raoSimpleAlphaStat_sim_benchmark`,
  `raoSimpleAlphaSimPaper`, `raoSimpleAlphaSimPaper_def`,
  `raoSimpleAlphaSimPaper_zero_eq_paper`,
  `not_tendstoInDistribution_raoSimpleAlphaSimPaper_zero_chiSquared_one`,
  `raoSimpleAlphaSimPaper_one_ne_raoSimpleAlphaStat_witness`.

## Source correspondence

* `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section 4.2,
  lines 931–960; Section 5, lines 1120–1145).

## Formalization Notes

* In Section 5 (line 1127), the displayed formula `raoSimpleAlphaSimPaper` for
  $R_{n,\tau}(\hat{\alpha}_\tau)$ omits the square and $n^{-1}$ normalization on the centered
  score sum and writes $\beta^5 / \alpha_0^6$ instead of $5^\tau / \alpha_0^{\tau + 1}$; refuted
  at $(\alpha_0, \beta_0, \tau) = (1, 5, 0)$ by
  `not_tendstoInDistribution_raoSimpleAlphaSimPaper_zero_chiSquared_one` and at
  $(\tau, \alpha_0, \beta, n, X) = (1, 1, 5, 1, ![1])$ by
  `raoSimpleAlphaSimPaper_one_ne_raoSimpleAlphaStat_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_14447

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Topology Matrix NNReal RealInnerProductSpace

/-! ### 1. Borel Measurability of Projected Restricted Scores and Rao Covariance -/

private lemma measurable_polygamma_local (m : ℕ) : Measurable (Real.polygamma m) := by
  refine measurable_of_countable_not_continuousAt (Set.Countable.mono ?_
    (Set.countable_range fun k : ℕ ↦ -(k : ℝ)))
  intro x hx; by_contra hrange
  exact hx (Real.differentiableAt_polygamma m (x := x)
    fun k hk ↦ hrange ⟨k, by linarith⟩).continuousAt

private lemma measurable_digamma_local : Measurable Real.digamma := by
  simpa only [funext Real.polygamma_zero] using measurable_polygamma_local 0

private lemma measurable_beta_pair_local :
    Measurable (fun p : ℝ × ℝ ↦ ProbabilityTheory.beta p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ ProbabilityTheory.beta p.1 p.2) =
      fun p : ℝ × ℝ ↦ Real.Gamma p.1 * Real.Gamma p.2 / Real.Gamma (p.1 + p.2) := by
    ext p; rfl
  rw [heq]
  exact ((Real.measurable_Gamma.comp measurable_fst).mul
    (Real.measurable_Gamma.comp measurable_snd)).div
    (Real.measurable_Gamma.comp (measurable_fst.add measurable_snd))

private lemma measurable_llBetaP_local (τ : ℝ) : Measurable (fun p : ℝ × ℝ ↦ llBetaP p.2 τ) := by
  simp only [llBetaP_def]
  exact (((measurable_snd.mul measurable_const).add measurable_const).add measurable_snd).div
    measurable_snd

private lemma measurable_llBetaQ_local (τ : ℝ) : Measurable (fun p : ℝ × ℝ ↦ llBetaQ p.2 τ) := by
  simp only [llBetaQ_def]
  exact (((measurable_snd.mul measurable_const).sub measurable_const).add measurable_snd).div
    measurable_snd

private lemma measurable_xiAlpha_pair (τ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ xiAlpha τ p.1 p.2) := by
  simp only [xiAlpha_def]
  have hb := measurable_beta_pair_local.comp
    ((measurable_llBetaP_local τ).prodMk (measurable_llBetaQ_local τ))
  fun_prop

private lemma measurable_xiBeta_pair (τ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ xiBeta τ p.1 p.2) := by
  simp only [xiBeta_def]
  have hp := measurable_llBetaP_local τ
  have hq := measurable_llBetaQ_local τ
  have hb := measurable_beta_pair_local.comp (hp.prodMk hq)
  have hdp := measurable_digamma_local.comp hp
  have hdq := measurable_digamma_local.comp hq
  have hpow : Measurable (fun p : ℝ × ℝ ↦ p.2 ^ (τ - 1) / p.1 ^ τ) :=
    (measurable_snd.pow measurable_const).div (measurable_fst.pow measurable_const)
  fun_prop

/-- Joint Borel measurability of `q ↦ dpdScoreAlpha τ q.1.1 q.1.2 q.2` on `(ℝ × ℝ) × ℝ`. -/
theorem measurable_dpdScoreAlpha_joint (τ : ℝ) :
    Measurable (fun q : (ℝ × ℝ) × ℝ ↦ dpdScoreAlpha τ q.1.1 q.1.2 q.2) := by
  have heq : (fun q : (ℝ × ℝ) × ℝ ↦ dpdScoreAlpha τ q.1.1 q.1.2 q.2) =
      fun q ↦ (q.1.2 * (q.2 ^ q.1.2 - q.1.1 ^ q.1.2) /
        (q.1.1 * (q.2 ^ q.1.2 + q.1.1 ^ q.1.2))) *
        (logLogisticPDFReal q.1.1 q.1.2 q.2) ^ τ - xiAlpha τ q.1.1 q.1.2 := by
    ext q; rw [dpdScoreAlpha_def, logPdfDerivAlpha_def]
  rw [heq]
  have ha : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1) := measurable_fst.comp measurable_fst
  have hb : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2) := measurable_snd.comp measurable_fst
  have hx : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ q.2) := measurable_snd
  have hxb : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ q.2 ^ q.1.2) := hx.pow hb
  have hab : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 ^ q.1.2) := ha.pow hb
  have hpdf : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ logLogisticPDFReal q.1.1 q.1.2 q.2) :=
    measurable_uncurry_logLogisticPDFReal
  have hxi : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ xiAlpha τ q.1.1 q.1.2) :=
    (measurable_xiAlpha_pair τ).comp measurable_fst
  fun_prop

/-- Joint Borel measurability of `q ↦ dpdScoreBeta τ q.1.1 q.1.2 q.2` on `(ℝ × ℝ) × ℝ`. -/
theorem measurable_dpdScoreBeta_joint (τ : ℝ) :
    Measurable (fun q : (ℝ × ℝ) × ℝ ↦ dpdScoreBeta τ q.1.1 q.1.2 q.2) := by
  have heq : (fun q : (ℝ × ℝ) × ℝ ↦ dpdScoreBeta τ q.1.1 q.1.2 q.2) =
      fun q ↦ (Real.log (q.2 / q.1.1) * (q.1.1 ^ q.1.2 - q.2 ^ q.1.2) /
          (q.1.1 ^ q.1.2 + q.2 ^ q.1.2) + 1 / q.1.2) *
        (logLogisticPDFReal q.1.1 q.1.2 q.2) ^ τ - xiBeta τ q.1.1 q.1.2 := by
    ext q; rw [dpdScoreBeta_def, logPdfDerivBeta_def]
  rw [heq]
  have ha : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1) := measurable_fst.comp measurable_fst
  have hb : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2) := measurable_snd.comp measurable_fst
  have hx : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ q.2) := measurable_snd
  have hxb : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ q.2 ^ q.1.2) := hx.pow hb
  have hab : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 ^ q.1.2) := ha.pow hb
  have hpdf : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ logLogisticPDFReal q.1.1 q.1.2 q.2) :=
    measurable_uncurry_logLogisticPDFReal
  have hxi : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ xiBeta τ q.1.1 q.1.2) :=
    (measurable_xiBeta_pair τ).comp measurable_fst
  fun_prop

/-- Joint Borel measurability of `q ↦ dpdScoreAvgVec τ q.1.1 q.1.2 q.2` on
`(ℝ × ℝ) × (Fin n → ℝ)`. -/
theorem measurable_dpdScoreAvgVec_joint (τ : ℝ) (n : ℕ) :
    Measurable (fun q : (ℝ × ℝ) × (Fin n → ℝ) ↦ dpdScoreAvgVec τ q.1.1 q.1.2 q.2) := by
  have hA : Measurable (fun q : (ℝ × ℝ) × (Fin n → ℝ) ↦ dpdScoreAvgAlpha τ q.1.1 q.1.2 q.2) := by
    simp only [dpdScoreAvgAlpha_def]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    exact (measurable_dpdScoreAlpha_joint τ).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hB : Measurable (fun q : (ℝ × ℝ) × (Fin n → ℝ) ↦ dpdScoreAvgBeta τ q.1.1 q.1.2 q.2) := by
    simp only [dpdScoreAvgBeta_def]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    exact (measurable_dpdScoreBeta_joint τ).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have heq : (fun q : (ℝ × ℝ) × (Fin n → ℝ) ↦ dpdScoreAvgVec τ q.1.1 q.1.2 q.2) =
      fun q ↦ WithLp.toLp 2 ![dpdScoreAvgAlpha τ q.1.1 q.1.2 q.2,
        dpdScoreAvgBeta τ q.1.1 q.1.2 q.2] :=
    funext fun q ↦ dpdScoreAvgVec_def τ q.1.1 q.1.2 q.2
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ by fin_cases i; exacts [hA, hB])

/-- Entrywise Borel measurability of `p ↦ QMat τ p.1 p.2 (M p.1 p.2)`. -/
theorem measurable_QMat_entry (τ : ℝ) {r : ℕ}
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hM_meas : Measurable (fun p : ℝ × ℝ ↦ M p.1 p.2)) (j : Fin 2) (k : Fin r) :
    Measurable (fun p : ℝ × ℝ ↦ QMat τ p.1 p.2 (M p.1 p.2) j k) := by
  have hJ : Measurable (fun p : ℝ × ℝ ↦ JMat τ p.1 p.2) :=
    measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ measurable_JMat_entry τ a b
  have hJinv : ∀ a b : Fin 2, Measurable (fun p : ℝ × ℝ ↦ (JMat τ p.1 p.2)⁻¹ a b) :=
    fun a b ↦ (measurable_matrix_inv_entry a b).comp hJ
  have hMe : ∀ a b, Measurable (fun p : ℝ × ℝ ↦ M p.1 p.2 a b) :=
    fun a b ↦ (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hM_meas)
  have hMt : ∀ a b, Measurable (fun p : ℝ × ℝ ↦ (M p.1 p.2).transpose a b) :=
    fun a b ↦ hMe b a
  have hJinvM := measurable_matrix_mul_entry hJinv hMe
  have hGram : Measurable (fun p : ℝ × ℝ ↦
      (M p.1 p.2).transpose * (JMat τ p.1 p.2)⁻¹ * M p.1 p.2) :=
    measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦
      measurable_matrix_mul_entry (measurable_matrix_mul_entry hMt hJinv) hMe a b
  have hGram_inv : ∀ a b : Fin r, Measurable (fun p : ℝ × ℝ ↦
      ((M p.1 p.2).transpose * (JMat τ p.1 p.2)⁻¹ * M p.1 p.2)⁻¹ a b) :=
    fun a b ↦ (measurable_matrix_inv_entry a b).comp hGram
  simpa only [QMat_def] using measurable_matrix_mul_entry hJinvM hGram_inv j k

/-- Entrywise Borel measurability of `p ↦ sigmaRaoMat τ p.1 p.2 (M p.1 p.2)`. -/
theorem measurable_sigmaRaoMat_entry (τ : ℝ) {r : ℕ}
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hM_meas : Measurable (fun p : ℝ × ℝ ↦ M p.1 p.2)) (j k : Fin r) :
    Measurable (fun p : ℝ × ℝ ↦ sigmaRaoMat τ p.1 p.2 (M p.1 p.2) j k) := by
  have hQ := measurable_QMat_entry τ hM_meas
  have hQt : ∀ (a : Fin r) (b : Fin 2),
      Measurable (fun p : ℝ × ℝ ↦ (QMat τ p.1 p.2 (M p.1 p.2)).transpose a b) :=
    fun a b ↦ hQ b a
  have hQtK := measurable_matrix_mul_entry hQt (measurable_KMat_entry τ)
  simpa only [sigmaRaoMat_def] using measurable_matrix_mul_entry hQtK hQ j k

/-- Joint Borel measurability of the projected restricted score
`q ↦ (QMat τ (q.1 0) (q.1 1) (M (q.1 0) (q.1 1))).transpose.toEuclideanLin
  (√n • dpdScoreAvgVec τ (q.1 0) (q.1 1) q.2)`
on `EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ)`. -/
theorem measurable_projected_score_pair (τ : ℝ) {r : ℕ}
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hM_meas : Measurable (fun p : ℝ × ℝ ↦ M p.1 p.2)) (n : ℕ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) ↦
      (QMat τ (q.1 0) (q.1 1) (M (q.1 0) (q.1 1))).transpose.toEuclideanLin
        (√(n : ℝ) • dpdScoreAvgVec τ (q.1 0) (q.1 1) q.2)) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) ↦
      (QMat τ (q.1 0) (q.1 1) (M (q.1 0) (q.1 1))).transpose.toEuclideanLin
        (√(n : ℝ) • dpdScoreAvgVec τ (q.1 0) (q.1 1) q.2)) =
      fun q ↦ WithLp.toLp 2 (fun j : Fin r ↦
        ∑ k : Fin 2, QMat τ (q.1 0) (q.1 1) (M (q.1 0) (q.1 1)) k j *
          (√(n : ℝ) * dpdScoreAvgVec τ (q.1 0) (q.1 1) q.2 k)) := by
    ext q j
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    ring
  rw [heq]
  have hp : Measurable (fun q : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) ↦ (q.1 0, q.1 1)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp measurable_fst).prodMk
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp measurable_fst)
  have hU : Measurable (fun q : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) ↦
      dpdScoreAvgVec τ (q.1 0) (q.1 1) q.2) :=
    (measurable_dpdScoreAvgVec_joint τ n).comp (hp.prodMk measurable_snd)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun j ↦ Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
  have hQkj : Measurable (fun q : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) ↦
      QMat τ (q.1 0) (q.1 1) (M (q.1 0) (q.1 1)) k j) :=
    (measurable_QMat_entry τ hM_meas k j).comp hp
  have hUk : Measurable (fun q : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) ↦
      dpdScoreAvgVec τ (q.1 0) (q.1 1) q.2 k) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) k).measurable.comp hU
  exact hQkj.mul (measurable_const.mul hUk)

/-! ### 2. Projected Restricted Score Normality and Composite-Null Rao $\chi^2_r$ Limit -/

private lemma norm_pair_sub_le_rao (θ : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    ‖(θ 0, θ 1) - (a, b)‖ ≤ ‖θ - !₂[a, b]‖ := by
  have h0 : |θ 0 - a| ≤ ‖θ - !₂[a, b]‖ := by
    change |θ 0 - (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 0| ≤ _
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (θ - !₂[a, b]) 0
  have h1 : |θ 1 - b| ≤ ‖θ - !₂[a, b]‖ := by
    change |θ 1 - (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 1| ≤ _
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (θ - !₂[a, b]) 1
  exact max_le h0 h1

private lemma tendsto_pair_sub_prob_zero_rao {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α₀ β₀ : ℝ} {θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_prob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤ ‖θ_tilde n ω - !₂[α₀, β₀]‖}) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤ ‖(θ_tilde n ω 0, θ_tilde n ω 1) - (α₀, β₀)‖})
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
    (hθ_prob δ hδ)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact hω.trans (norm_pair_sub_le_rao (θ_tilde n ω) α₀ β₀)

private lemma norm_transpose_toEuclideanLin_sub_le {r : ℕ} (A B : Matrix (Fin 2) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hAB : ∀ (j : Fin 2) (k : Fin r), |A j k - B j k| ≤ δ) :
    ‖A.transpose.toEuclideanLin v - B.transpose.toEuclideanLin v‖ ≤ ((r : ℝ) * 2) * δ * ‖v‖ := by
  have hsub : A.transpose.toEuclideanLin v - B.transpose.toEuclideanLin v =
      (A - B).transpose.toEuclideanLin v := by
    ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hsub]
  let C : ℝ := (2 : ℝ) * δ * ‖v‖
  have hC : 0 ≤ C := by positivity
  have hcoord : ∀ i : Fin r, ‖((A - B).transpose.toEuclideanLin v).ofLp i‖ ≤ C := fun i ↦ by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Real.norm_eq_abs, Matrix.transpose_apply, Matrix.sub_apply]
    calc |∑ j : Fin 2, (A j i - B j i) * v j|
        ≤ ∑ j : Fin 2, |(A j i - B j i) * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin 2, |A j i - B j i| * |v j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ _j : Fin 2, δ * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
          have h2 : |v j| ≤ ‖v‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j
          exact mul_le_mul (hAB j i) h2 (abs_nonneg _) hδ
      _ = C := by simp [C, mul_assoc]
  have hsq : ‖(A - B).transpose.toEuclideanLin v‖ ^ 2 ≤ ((r : ℝ) * C) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum : ∑ i : Fin r, ‖((A - B).transpose.toEuclideanLin v).ofLp i‖ ^ 2 ≤
        ∑ _i : Fin r, C ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ (sq_le_sq₀ (norm_nonneg _) hC).mpr (hcoord i)
    have hr : (r : ℝ) ≤ (r : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · norm_num
      · have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrpos
        nlinarith
    calc ∑ i : Fin r, ‖((A - B).transpose.toEuclideanLin v).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin r, C ^ 2 := hsum
      _ = (r : ℝ) * C ^ 2 := by simp
      _ ≤ (r : ℝ) ^ 2 * C ^ 2 := mul_le_mul_of_nonneg_right hr (sq_nonneg _)
      _ = ((r : ℝ) * C) ^ 2 := by ring
  have hle : ‖(A - B).transpose.toEuclideanLin v‖ ≤ (r : ℝ) * C :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  simpa only [C, mul_assoc] using hle

private lemma dist_projected_score_lt {r : ℕ}
    {Q_th Q₀ M₀ : Matrix (Fin 2) (Fin r) ℝ} {U_th U₀ : EuclideanSpace ℝ (Fin 2)}
    (hQMQ : Q₀.transpose * (M₀ * Q₀.transpose) = Q₀.transpose)
    {Ku η_sc K_sc ε cQ cMQ δ : ℝ} (hcQ_pos : 0 < cQ) (hK_sc_pos : 0 < K_sc) (hδ_pos : 0 < δ)
    (hL_Q₀ : ‖LinearMap.toContinuousLinearMap Q₀.transpose.toEuclideanLin‖ ≤ cQ)
    (hMQ_op : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M₀ * Q₀.transpose)‖ ≤ cMQ)
    (hK_sc : 1 + cMQ * Ku ≤ K_sc)
    (h0 : ‖U₀‖ < Ku)
    (h1 : ‖U_th - (M₀ * Q₀.transpose).toEuclideanLin U₀‖ < η_sc)
    (hη_sc1 : η_sc ≤ 1) (hη_sc2 : η_sc ≤ ε / (2 * cQ))
    (hδ_lt : δ ≤ ε / (2 * ((r : ℝ) * 2 + 1) * K_sc))
    (hdistQ : ∀ (j : Fin 2) (k : Fin r), |Q_th j k - Q₀ j k| < δ) :
    dist (Q_th.transpose.toEuclideanLin U_th) (Q₀.transpose.toEuclideanLin U₀) < ε := by
  let L_Q₀ := LinearMap.toContinuousLinearMap Q₀.transpose.toEuclideanLin
  let MQ_op := Matrix.toEuclideanCLM (𝕜 := ℝ) (M₀ * Q₀.transpose)
  have hcMQ_nn : 0 ≤ cMQ := (norm_nonneg _).trans hMQ_op
  have hres_eq : Q₀.transpose.toEuclideanLin ((M₀ * Q₀.transpose).toEuclideanLin U₀) =
      Q₀.transpose.toEuclideanLin U₀ := by
    have hmul : Q₀.transpose.toEuclideanLin ((M₀ * Q₀.transpose).toEuclideanLin U₀) =
        (Q₀.transpose * (M₀ * Q₀.transpose)).toEuclideanLin U₀ := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hmul, hQMQ]
  have hU_th_bd : ‖U_th‖ ≤ K_sc := by
    have htri : ‖U_th‖ ≤ ‖U_th - MQ_op U₀‖ + ‖MQ_op U₀‖ := by
      calc ‖U_th‖ = ‖(U_th - MQ_op U₀) + MQ_op U₀‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have hMQ_bd : ‖MQ_op U₀‖ ≤ cMQ * Ku :=
      (MQ_op.le_opNorm U₀).trans (mul_le_mul hMQ_op h0.le (norm_nonneg _) hcMQ_nn)
    have h1' : ‖U_th - MQ_op U₀‖ ≤ 1 := by
      change ‖U_th - (M₀ * Q₀.transpose).toEuclideanLin U₀‖ ≤ 1
      exact h1.le.trans hη_sc1
    linarith
  have hterm1 : ‖Q_th.transpose.toEuclideanLin U_th - Q₀.transpose.toEuclideanLin U_th‖ <
      ε / 2 := by
    have hr2_pos : (0 : ℝ) < (r : ℝ) * 2 + 1 := by positivity
    calc ‖Q_th.transpose.toEuclideanLin U_th - Q₀.transpose.toEuclideanLin U_th‖
        ≤ ((r : ℝ) * 2) * δ * ‖U_th‖ :=
          norm_transpose_toEuclideanLin_sub_le Q_th Q₀ U_th hδ_pos.le fun j k ↦ (hdistQ j k).le
      _ < ((r : ℝ) * 2 + 1) * δ * K_sc := by
          have hlt1 : ((r : ℝ) * 2) * δ < ((r : ℝ) * 2 + 1) * δ :=
            mul_lt_mul_of_pos_right (by linarith) hδ_pos
          exact (mul_le_mul_of_nonneg_left hU_th_bd (by positivity)).trans_lt
            (mul_lt_mul_of_pos_right hlt1 hK_sc_pos)
      _ ≤ ((r : ℝ) * 2 + 1) * (ε / (2 * ((r : ℝ) * 2 + 1) * K_sc)) * K_sc :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_lt hr2_pos.le) hK_sc_pos.le
      _ = ε / 2 := by field_simp [hr2_pos.ne', hK_sc_pos.ne']
  have hterm2 : ‖Q₀.transpose.toEuclideanLin U_th - Q₀.transpose.toEuclideanLin U₀‖ < ε / 2 := by
    have hsub : Q₀.transpose.toEuclideanLin U_th - Q₀.transpose.toEuclideanLin U₀ =
        L_Q₀ (U_th - (M₀ * Q₀.transpose).toEuclideanLin U₀) := by
      rw [← hres_eq]
      exact (L_Q₀.map_sub U_th ((M₀ * Q₀.transpose).toEuclideanLin U₀)).symm
    rw [hsub]
    calc ‖L_Q₀ (U_th - (M₀ * Q₀.transpose).toEuclideanLin U₀)‖
        ≤ ‖L_Q₀‖ * ‖U_th - (M₀ * Q₀.transpose).toEuclideanLin U₀‖ := L_Q₀.le_opNorm _
      _ ≤ cQ * ‖U_th - (M₀ * Q₀.transpose).toEuclideanLin U₀‖ :=
          mul_le_mul_of_nonneg_right hL_Q₀ (norm_nonneg _)
      _ < cQ * η_sc := mul_lt_mul_of_pos_left h1 hcQ_pos
      _ ≤ cQ * (ε / (2 * cQ)) := mul_le_mul_of_nonneg_left hη_sc2 hcQ_pos.le
      _ = ε / 2 := by field_simp [hcQ_pos.ne']
  rw [dist_eq_norm]
  calc ‖Q_th.transpose.toEuclideanLin U_th - Q₀.transpose.toEuclideanLin U₀‖
      = ‖(Q_th.transpose.toEuclideanLin U_th - Q₀.transpose.toEuclideanLin U_th) +
          (Q₀.transpose.toEuclideanLin U_th - Q₀.transpose.toEuclideanLin U₀)‖ := by
        congr 1; abel
    _ ≤ ‖Q_th.transpose.toEuclideanLin U_th - Q₀.transpose.toEuclideanLin U_th‖ +
          ‖Q₀.transpose.toEuclideanLin U_th - Q₀.transpose.toEuclideanLin U₀‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
    _ = ε := add_halves ε

private lemma projected_score_limit_law {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {α₀ β₀ τ : ℝ} {r : ℕ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β₀ (2 * τ))
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure α₀ β₀) P)
    {Z : Ω' → EuclideanSpace ℝ (Fin r)}
    (hZ : HasLaw Z (multivariateGaussian 0 (sigmaRaoMat τ α₀ β₀ (M α₀ β₀))) P') :
    TendstoInDistribution (fun (n : ℕ) ↦
        (LinearMap.toContinuousLinearMap (QMat τ α₀ β₀ (M α₀ β₀)).transpose.toEuclideanLin) ∘
          (fun ω ↦ √(n : ℝ) • dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω)))
      atTop Z (fun _ ↦ P) P' := by
  let Q₀ : Matrix (Fin 2) (Fin r) ℝ := QMat τ α₀ β₀ (M α₀ β₀)
  let L_Q₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    LinearMap.toContinuousLinearMap Q₀.transpose.toEuclideanLin
  let Z₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  have hZ₀ : HasLaw Z₀ (multivariateGaussian 0 (KMat τ α₀ β₀))
      (multivariateGaussian 0 (KMat τ α₀ β₀)) := ⟨aemeasurable_id, Measure.map_id⟩
  have hCLT := tendstoInDistribution_sqrt_smul_dpdScoreAvgVec hα₀ hβ₀ hτ hmom hindep hX hZ₀
  have hQ_CLT := hCLT.continuous_comp L_Q₀.continuous
  have hKpsd := (posDef_KMat hα₀ hβ₀ hτ hmom).posSemidef
  have hmap_eq : (multivariateGaussian 0 (KMat τ α₀ β₀)).map (L_Q₀ ∘ Z₀) =
      multivariateGaussian 0 (sigmaRaoMat τ α₀ β₀ (M α₀ β₀)) := by
    have haff := map_affine_multivariateGaussian 0 hKpsd Q₀.transpose 0
    have hfun : (L_Q₀ ∘ Z₀) =
        fun x : EuclideanSpace ℝ (Fin 2) ↦ Q₀.transpose.toEuclideanLin x + 0 := by
      ext x i; simp [L_Q₀, Z₀]
    rw [hfun, haff, map_zero, add_zero, Matrix.transpose_transpose, sigmaRaoMat_def]
  have hLQZ_law : HasLaw (L_Q₀ ∘ Z₀) (multivariateGaussian 0 (sigmaRaoMat τ α₀ β₀ (M α₀ β₀)))
      (multivariateGaussian 0 (KMat τ α₀ β₀)) :=
    ⟨(L_Q₀.continuous.comp continuous_id).aemeasurable, hmap_eq⟩
  exact tendstoInDistribution_congr_law hQ_CLT hLQZ_law.aemeasurable hZ.aemeasurable
    (hLQZ_law.map_eq.trans hZ.map_eq.symm)

private lemma tendsto_measureReal_projected_score_dist_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₀ β₀ τ : ℝ} {r : ℕ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hnull : m !₂[α₀, β₀] = 0)
    (hm_fderiv : ∀ θ, 0 < θ 0 → 0 < θ 1 →
      HasFDerivAt m (LinearMap.toContinuousLinearMap (M (θ 0) (θ 1)).transpose.toEuclideanLin) θ)
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) logLogisticParamSpace)
    (hM_inj : Function.Injective (M α₀ β₀).mulVec)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure α₀ β₀) P)
    {θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_tilde n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn (K ∩ {θ | m θ = 0})
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_tilde n ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ dist
      (Matrix.toEuclideanLin
        (QMat τ (θ_tilde n ω 0) (θ_tilde n ω 1) (M (θ_tilde n ω 0) (θ_tilde n ω 1))).transpose
        (√(n : ℝ) • dpdScoreAvgVec τ (θ_tilde n ω 0) (θ_tilde n ω 1)
          (fun i : Fin n ↦ X (i : ℕ) ω)))
      (((LinearMap.toContinuousLinearMap (QMat τ α₀ β₀ (M α₀ β₀)).transpose.toEuclideanLin) ∘
        (fun ω' ↦ √(n : ℝ) • dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω'))) ω)})
      atTop (𝓝 0) := by
  have hmom1 := dpdMomentCondition_of_le hβ₀ hτ (by linarith) hmom
  have hmem₀ : (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) ∈ K := mem_of_mem_nhds hKint
  have hm_cont : ContinuousOn m K := fun θ hθ ↦
    (hm_fderiv θ (hKdom θ hθ).1 (hKdom θ hθ).2.1).continuousAt.continuousWithinAt
  have hcons : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ ≤ ‖θ_tilde n ω - !₂[α₀, β₀]‖})
      atTop (𝓝 0) :=
    fun _ hδ ↦ tendsto_measureReal_rmdpde_cons hα₀ hβ₀ hτ hK hm_cont hKdom hmem₀ hnull hindep hX
      hθ_meas hmax hδ
  let Q₀ : Matrix (Fin 2) (Fin r) ℝ := QMat τ α₀ β₀ (M α₀ β₀)
  let L_Q₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    LinearMap.toContinuousLinearMap Q₀.transpose.toEuclideanLin
  let Z₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  have hZ₀ : HasLaw Z₀ (multivariateGaussian 0 (KMat τ α₀ β₀))
      (multivariateGaussian 0 (KMat τ α₀ β₀)) := ⟨aemeasurable_id, Measure.map_id⟩
  have hCLT := tendstoInDistribution_sqrt_smul_dpdScoreAvgVec hα₀ hβ₀ hτ hmom hindep hX hZ₀
  have hM_at0 : ContinuousAt (fun p : ℝ × ℝ ↦ M p.1 p.2) (α₀, β₀) :=
    hM_cont.continuousAt (isOpen_logLogisticParamSpace.mem_nhds
      ((mem_logLogisticParamSpace_iff _).mpr ⟨hα₀, hβ₀⟩))
  have hQ_at0 := continuousAt_QMat hα₀ hβ₀ hτ hmom1 hM_at0 hM_inj
  have hQMQ : Q₀.transpose * (M α₀ β₀ * Q₀.transpose) = Q₀.transpose := by
    rw [← Matrix.mul_assoc, QMat_transpose_mul_M_eq_one hα₀ hβ₀ hτ hmom1 hM_inj, Matrix.one_mul]
  let MQ_op : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (M α₀ β₀ * Q₀.transpose)
  let cMQ : ℝ := ‖MQ_op‖ + 1
  let cQ : ℝ := ‖L_Q₀‖ + 1
  have hcQ_pos : 0 < cQ := by positivity
  have hcQ_le : ‖LinearMap.toContinuousLinearMap Q₀.transpose.toEuclideanLin‖ ≤ cQ :=
    le_add_of_nonneg_right zero_le_one
  have hcMQ_le : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M α₀ β₀ * Q₀.transpose)‖ ≤ cMQ :=
    le_add_of_nonneg_right zero_le_one
  rw [Metric.tendsto_nhds]
  intro η hη
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨Ku, _, hev_Ku⟩ := hCLT.exists_eventually_measureReal_norm_ge_lt hη4
  let η_sc : ℝ := min 1 (ε / (2 * cQ))
  have hη_sc_pos : 0 < η_sc := lt_min zero_lt_one (by positivity)
  have hbah := tendsto_bahadur_restricted_score_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hmom hK
    hKdom hKint hnull hm_fderiv hM_cont hM_inj hindep hX hθ_meas hmax hη_sc_pos
  let K_sc : ℝ := 1 + cMQ * Ku
  have hK_sc_pos : 0 < K_sc := by positivity
  let δ_entry : ℝ := ε / (2 * ((r : ℝ) * 2 + 1) * K_sc)
  have hδ_entry_pos : 0 < δ_entry := by positivity
  have hQ_unif : ∃ δQ > 0, ∀ p : ℝ × ℝ, dist p (α₀, β₀) < δQ →
      ∀ (j : Fin 2) (k : Fin r), |QMat τ p.1 p.2 (M p.1 p.2) j k - Q₀ j k| < δ_entry := by
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · exact ⟨1, one_pos, fun _ _ _ k ↦ Fin.elim0 k⟩
    · have hcont_jk : ∀ (j : Fin 2) (k : Fin r), ∃ η > 0, ∀ p : ℝ × ℝ, dist p (α₀, β₀) < η →
          |QMat τ p.1 p.2 (M p.1 p.2) j k - Q₀ j k| < δ_entry := fun j k ↦ by
        have hjk : ContinuousAt (fun p : ℝ × ℝ ↦ QMat τ p.1 p.2 (M p.1 p.2) j k) (α₀, β₀) :=
          (continuous_apply k).continuousAt.comp ((continuous_apply j).continuousAt.comp hQ_at0)
        simpa only [Real.dist_eq] using Metric.continuousAt_iff.mp hjk δ_entry hδ_entry_pos
      choose ηf hηf_pos hηf using hcont_jk
      let S : Finset (Fin 2 × Fin r) := Finset.univ
      have hSne : S.Nonempty := ⟨(0, ⟨0, hrpos⟩), Finset.mem_univ _⟩
      exact ⟨S.inf' hSne fun jk ↦ ηf jk.1 jk.2,
        (Finset.lt_inf'_iff hSne).mpr fun jk _ ↦ hηf_pos jk.1 jk.2, fun p hp j k ↦
          hηf j k p (lt_of_lt_of_le hp (Finset.inf'_le (f := fun jk : Fin 2 × Fin r ↦ ηf jk.1 jk.2)
            (Finset.mem_univ (j, k))))⟩
  obtain ⟨δQ, hδQ_pos, hδQ⟩ := hQ_unif
  filter_upwards [hev_Ku, hbah.eventually (gt_mem_nhds hη4),
    (hcons δQ hδQ_pos).eventually (gt_mem_nhds hη4)] with n hnKu hnbah hnθ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let A : Fin 3 → Set Ω := fun j ↦ match j with
    | 0 => {ω | Ku ≤ ‖√(n : ℝ) • dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω)‖}
    | 1 => {ω | η_sc ≤ ‖√(n : ℝ) • dpdScoreAvgVec τ (θ_tilde n ω 0) (θ_tilde n ω 1)
          (fun i : Fin n ↦ X (i : ℕ) ω) -
        (M α₀ β₀ * Q₀.transpose).toEuclideanLin
          (√(n : ℝ) • dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω))‖}
    | 2 => {ω | δQ ≤ ‖θ_tilde n ω - !₂[α₀, β₀]‖}
  have hsub : {ω | ε ≤ dist ((QMat τ (θ_tilde n ω 0) (θ_tilde n ω 1)
        (M (θ_tilde n ω 0) (θ_tilde n ω 1))).transpose.toEuclideanLin
        (√(n : ℝ) • dpdScoreAvgVec τ (θ_tilde n ω 0) (θ_tilde n ω 1)
          (fun i : Fin n ↦ X (i : ℕ) ω)))
        ((L_Q₀ ∘ fun ω' ↦ √(n : ℝ) • dpdScoreAvgVec τ α₀ β₀
          (fun i : Fin n ↦ X (i : ℕ) ω')) ω)} ⊆ ⋃ j : Fin 3, A j := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    by_contra! hnot
    have h0 : ‖√(n : ℝ) • dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω)‖ < Ku :=
      lt_of_not_ge fun hle ↦ hnot 0 hle
    have h1 : ‖√(n : ℝ) • dpdScoreAvgVec τ (θ_tilde n ω 0) (θ_tilde n ω 1)
          (fun i : Fin n ↦ X (i : ℕ) ω) -
        (M α₀ β₀ * Q₀.transpose).toEuclideanLin
          (√(n : ℝ) • dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω))‖ < η_sc :=
      lt_of_not_ge fun hle ↦ hnot 1 hle
    have h2 : ‖θ_tilde n ω - !₂[α₀, β₀]‖ < δQ := lt_of_not_ge fun hle ↦ hnot 2 hle
    have hpair : dist ((θ_tilde n ω 0, θ_tilde n ω 1) : ℝ × ℝ) (α₀, β₀) < δQ :=
      (dist_eq_norm ((θ_tilde n ω 0, θ_tilde n ω 1) : ℝ × ℝ) (α₀, β₀)).symm ▸
        (norm_pair_sub_le_rao (θ_tilde n ω) α₀ β₀).trans_lt h2
    have htot := dist_projected_score_lt (Q₀ := Q₀) (M₀ := M α₀ β₀) hQMQ hcQ_pos hK_sc_pos
      hδ_entry_pos hcQ_le hcMQ_le le_rfl h0 h1 (min_le_left _ _) (min_le_right _ _) le_rfl
      (hδQ _ hpair)
    have hω' : ε ≤ dist (Matrix.toEuclideanLin
          (QMat τ (θ_tilde n ω 0) (θ_tilde n ω 1)
            (M (θ_tilde n ω 0) (θ_tilde n ω 1))).transpose
          (√(n : ℝ) • dpdScoreAvgVec τ (θ_tilde n ω 0) (θ_tilde n ω 1)
            (fun i : Fin n ↦ X (i : ℕ) ω)))
        (Q₀.transpose.toEuclideanLin
          (√(n : ℝ) • dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω))) := hω
    exact not_le_of_gt htot hω'
  calc P.real {ω | ε ≤ dist ((QMat τ (θ_tilde n ω 0) (θ_tilde n ω 1)
          (M (θ_tilde n ω 0) (θ_tilde n ω 1))).transpose.toEuclideanLin
          (√(n : ℝ) • dpdScoreAvgVec τ (θ_tilde n ω 0) (θ_tilde n ω 1)
            (fun i : Fin n ↦ X (i : ℕ) ω)))
          ((L_Q₀ ∘ fun ω' ↦ √(n : ℝ) • dpdScoreAvgVec τ α₀ β₀
            (fun i : Fin n ↦ X (i : ℕ) ω')) ω)}
      ≤ P.real (⋃ j : Fin 3, A j) := measureReal_mono hsub
    _ ≤ ∑ j : Fin 3, P.real (A j) := measureReal_iUnion_fintype_le A
    _ < 3 * (η / 4) := by
        rw [Fin.sum_univ_three]
        have h0 : P.real (A 0) < η / 4 := hnKu
        have h1 : P.real (A 1) < η / 4 := hnbah
        have h2 : P.real (A 2) < η / 4 := hnθ
        linarith
    _ < η := by linarith

private lemma aemeasurable_projected_score {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (τ : ℝ) {r : ℕ} {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hM_meas : Measurable (fun p : ℝ × ℝ ↦ M p.1 p.2)) (n : ℕ) {X : ℕ → Ω → ℝ}
    (hX : ∀ k, AEMeasurable (X k) P) {θ_tilde : Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : AEMeasurable θ_tilde P) :
    AEMeasurable (fun ω ↦ Matrix.toEuclideanLin
      (QMat τ (θ_tilde ω 0) (θ_tilde ω 1) (M (θ_tilde ω 0) (θ_tilde ω 1))).transpose
      (√(n : ℝ) • dpdScoreAvgVec τ (θ_tilde ω 0) (θ_tilde ω 1)
        (fun i : Fin n ↦ X (i : ℕ) ω))) P := by
  have heq : (fun ω ↦ Matrix.toEuclideanLin
        (QMat τ (θ_tilde ω 0) (θ_tilde ω 1) (M (θ_tilde ω 0) (θ_tilde ω 1))).transpose
        (√(n : ℝ) • dpdScoreAvgVec τ (θ_tilde ω 0) (θ_tilde ω 1)
          (fun i : Fin n ↦ X (i : ℕ) ω))) =
      fun ω ↦ WithLp.toLp 2 (fun j : Fin r ↦
        ∑ k : Fin 2, QMat τ (θ_tilde ω 0) (θ_tilde ω 1) (M (θ_tilde ω 0) (θ_tilde ω 1)) k j *
          (√(n : ℝ) * dpdScoreAvgVec τ (θ_tilde ω 0) (θ_tilde ω 1)
            (fun i : Fin n ↦ X (i : ℕ) ω) k)) := by
    ext ω j
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    ring
  rw [heq]
  have hp : AEMeasurable (fun ω ↦ (θ_tilde ω 0, θ_tilde ω 1)) P :=
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).prodMk
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable)).comp_aemeasurable hθ_meas
  have hXvec : AEMeasurable (fun ω (i : Fin n) ↦ X (i : ℕ) ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ hX (i : ℕ)
  have hU : AEMeasurable (fun ω ↦
      dpdScoreAvgVec τ (θ_tilde ω 0) (θ_tilde ω 1) (fun i : Fin n ↦ X (i : ℕ) ω)) P :=
    (measurable_dpdScoreAvgVec_joint τ n).comp_aemeasurable (hp.prodMk hXvec)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)).measurable.comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun j ↦ Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ ?_)
  have hQkj : AEMeasurable (fun ω ↦
      QMat τ (θ_tilde ω 0) (θ_tilde ω 1) (M (θ_tilde ω 0) (θ_tilde ω 1)) k j) P :=
    (measurable_QMat_entry τ hM_meas k j).comp_aemeasurable hp
  have hUk : AEMeasurable (fun ω ↦
      dpdScoreAvgVec τ (θ_tilde ω 0) (θ_tilde ω 1) (fun i : Fin n ↦ X (i : ℕ) ω) k) P :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) k).measurable.comp_aemeasurable hU
  exact hQkj.mul (aemeasurable_const.mul hUk)

/-- **Asymptotic normality of the projected restricted DPD score (Section 4.2)**:
under `H₀ : m !₂[α₀, β₀] = 0`,
`QMat τ (θ_tilde n ω 0) (θ_tilde n ω 1) ...ᵀ (√n • U_{n,τ}(θ_tilde n))` converges in distribution
to `N(0, sigmaRaoMat τ α₀ β₀ (M α₀ β₀))`. -/
theorem tendstoInDistribution_projected_restricted_score_of_isEmpiricalMaximizerOn
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {α₀ β₀ τ : ℝ} {r : ℕ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β₀ (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hnull : m !₂[α₀, β₀] = 0)
    (hm_fderiv : ∀ θ, 0 < θ 0 → 0 < θ 1 →
      HasFDerivAt m (LinearMap.toContinuousLinearMap (M (θ 0) (θ 1)).transpose.toEuclideanLin) θ)
    (hM_meas : Measurable (fun p : ℝ × ℝ ↦ M p.1 p.2))
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) logLogisticParamSpace)
    (hM_inj : Function.Injective (M α₀ β₀).mulVec)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure α₀ β₀) P)
    {θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_tilde n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn (K ∩ {θ | m θ = 0})
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_tilde n ω))
    {Z : Ω' → EuclideanSpace ℝ (Fin r)}
    (hZ : HasLaw Z (multivariateGaussian 0 (sigmaRaoMat τ α₀ β₀ (M α₀ β₀))) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦
        Matrix.toEuclideanLin
          (QMat τ (θ_tilde n ω 0) (θ_tilde n ω 1) (M (θ_tilde n ω 0) (θ_tilde n ω 1))).transpose
          (√(n : ℝ) • dpdScoreAvgVec τ (θ_tilde n ω 0) (θ_tilde n ω 1)
            (fun i : Fin n ↦ X (i : ℕ) ω)))
      atTop Z (fun _ ↦ P) P' := by
  have hlim_ref := projected_score_limit_law hα₀ hβ₀ hτ hmom hindep hX hZ
  have hproj_meas : ∀ n : ℕ, AEMeasurable (fun ω ↦
      Matrix.toEuclideanLin
        (QMat τ (θ_tilde n ω 0) (θ_tilde n ω 1) (M (θ_tilde n ω 0) (θ_tilde n ω 1))).transpose
        (√(n : ℝ) • dpdScoreAvgVec τ (θ_tilde n ω 0) (θ_tilde n ω 1)
          (fun i : Fin n ↦ X (i : ℕ) ω))) P := fun n ↦
    aemeasurable_projected_score τ hM_meas n (fun k ↦ (hX k).aemeasurable) (hθ_meas n)
  exact tendstoInDistribution_of_tendsto_measure_dist_ge hlim_ref hproj_meas fun _ hε ↦
    tendsto_measureReal_projected_score_dist_ge hα₀ hβ₀ hτ hmom hK hKdom hKint hnull hm_fderiv
      hM_cont hM_inj hindep hX hθ_meas hmax hε

/-- **Composite-Null Rao Test Asymptotic $\chi^2_r$ Distribution (Section 4.2, line 954)**:
under $H_0 : m(\alpha_0, \beta_0) = 0$ and standard regularity and full-column-rank conditions,
the repaired composite-null Rao statistic `raoCompositeStat τ M X (θ_tilde n ω 0) (θ_tilde n ω 1)`
converges in distribution to `chiSquaredMeasure r` for any compact-domain RMDPDE `θ_tilde n`. -/
theorem tendstoInDistribution_raoCompositeStat_of_isEmpiricalMaximizerOn
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {α₀ β₀ τ : ℝ} {r : ℕ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β₀ (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hnull : m !₂[α₀, β₀] = 0)
    (hm_fderiv : ∀ θ, 0 < θ 0 → 0 < θ 1 →
      HasFDerivAt m (LinearMap.toContinuousLinearMap (M (θ 0) (θ 1)).transpose.toEuclideanLin) θ)
    (hM_meas : Measurable (fun p : ℝ × ℝ ↦ M p.1 p.2))
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) logLogisticParamSpace)
    (hM_inj : Function.Injective (M α₀ β₀).mulVec)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure α₀ β₀) P)
    {θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_tilde n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn (K ∩ {θ | m θ = 0})
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_tilde n ω))
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquaredMeasure r) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ raoCompositeStat τ M
        (fun i : Fin n ↦ X (i : ℕ) ω) (θ_tilde n ω 0) (θ_tilde n ω 1))
      atTop W (fun _ ↦ P) P' := by
  have hmom1 := dpdMomentCondition_of_le hβ₀ hτ (by linarith) hmom
  have hmem₀ : (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) ∈ K := mem_of_mem_nhds hKint
  have hm_cont : ContinuousOn m K := fun θ hθ ↦
    (hm_fderiv θ (hKdom θ hθ).1 (hKdom θ hθ).2.1).continuousAt.continuousWithinAt
  have hcons : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ ≤ ‖θ_tilde n ω - !₂[α₀, β₀]‖})
      atTop (𝓝 0) :=
    fun _ hδ ↦ tendsto_measureReal_rmdpde_cons hα₀ hβ₀ hτ hK hm_cont hKdom hmem₀ hnull hindep hX
      hθ_meas hmax hδ
  have hp_prob : ∀ δ > 0, Tendsto (fun n ↦ P.real
      {ω | δ ≤ ‖(θ_tilde n ω 0, θ_tilde n ω 1) - (α₀, β₀)‖}) atTop (𝓝 0) :=
    fun _ hδ ↦ tendsto_pair_sub_prob_zero_rao hcons hδ
  have hSigma_pos : (sigmaRaoMat τ α₀ β₀ (M α₀ β₀)).PosDef :=
    posDef_sigmaRaoMat hα₀ hβ₀ hτ hmom hM_inj
  have hZ_rao : HasLaw (id : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
      (multivariateGaussian 0 (sigmaRaoMat τ α₀ β₀ (M α₀ β₀)))
      (multivariateGaussian 0 (sigmaRaoMat τ α₀ β₀ (M α₀ β₀))) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hΔ := tendstoInDistribution_projected_restricted_score_of_isEmpiricalMaximizerOn
    hα₀ hβ₀ hτ hmom hK hKdom hKint hnull hm_fderiv hM_meas hM_cont hM_inj hindep hX hθ_meas
    hmax hZ_rao
  have hp_meas (n : ℕ) : AEMeasurable (fun ω ↦ (θ_tilde n ω 0, θ_tilde n ω 1)) P :=
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).prodMk
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable)).comp_aemeasurable
      (hθ_meas n)
  have hI_meas : ∀ (n : ℕ) (j k : Fin r), AEMeasurable (fun ω ↦
      sigmaRaoMat τ (θ_tilde n ω 0) (θ_tilde n ω 1) (M (θ_tilde n ω 0) (θ_tilde n ω 1)) j k) P :=
    fun n j k ↦ (measurable_sigmaRaoMat_entry τ hM_meas j k).comp_aemeasurable (hp_meas n)
  have hM_at0 : ContinuousAt (fun p : ℝ × ℝ ↦ M p.1 p.2) (α₀, β₀) :=
    hM_cont.continuousAt (isOpen_logLogisticParamSpace.mem_nhds
      ((mem_logLogisticParamSpace_iff _).mpr ⟨hα₀, hβ₀⟩))
  have hSigma_cont := continuousAt_sigmaRaoMat hα₀ hβ₀ hτ hmom hM_at0 hM_inj
  have hI_hat : ∀ j k : Fin r, ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ P.real
      {ω | δ ≤ |sigmaRaoMat τ (θ_tilde n ω 0) (θ_tilde n ω 1)
          (M (θ_tilde n ω 0) (θ_tilde n ω 1)) j k -
        sigmaRaoMat τ α₀ β₀ (M α₀ β₀) j k|}) atTop (𝓝 0) := by
    intro j k δ hδ
    have hjk : ContinuousAt (fun p : ℝ × ℝ ↦
        sigmaRaoMat τ p.1 p.2 (M p.1 p.2) j k) (α₀, β₀) :=
      (continuous_apply k).continuousAt.comp ((continuous_apply j).continuousAt.comp hSigma_cont)
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hjk δ hδ
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
      (hp_prob η hη_pos)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra! hlt
    have hlt' : dist (θ_tilde n ω 0, θ_tilde n ω 1) (α₀, β₀) < η := by
      simpa only [dist_eq_norm] using hlt
    have hlt'' := hη hlt'
    rw [Real.dist_eq] at hlt''
    exact not_le_of_gt hlt'' hω
  have hres := tendstoInDistribution_raoScoreStat_chiSquared hSigma_pos hΔ hZ_rao hI_meas hI_hat
    (by simpa [Fintype.card_fin] using hW)
  have hpt : (fun (n : ℕ) ω ↦ raoScoreStat
        (fun ω' ↦ (QMat τ (θ_tilde n ω' 0) (θ_tilde n ω' 1)
          (M (θ_tilde n ω' 0) (θ_tilde n ω' 1))).transpose.toEuclideanLin
          (√(n : ℝ) • dpdScoreAvgVec τ (θ_tilde n ω' 0) (θ_tilde n ω' 1)
            (fun i : Fin n ↦ X (i : ℕ) ω')))
        (fun ω' ↦ sigmaRaoMat τ (θ_tilde n ω' 0) (θ_tilde n ω' 1)
          (M (θ_tilde n ω' 0) (θ_tilde n ω' 1))) ω) =
      fun (n : ℕ) ω ↦ raoCompositeStat τ M (fun i : Fin n ↦ X (i : ℕ) ω)
        (θ_tilde n ω 0) (θ_tilde n ω 1) := by
    ext n ω
    rw [raoScoreStat_eq_mahalanobisForm, map_smul, mahalanobisForm_smul,
      Real.sq_sqrt (Nat.cast_nonneg n), raoCompositeStat_def]
  simpa only [hpt] using hres

/-- Concrete instantiation of the composite-null Rao $\chi^2_r$ limit on the Borel-measurable
restricted MDPDE `rmdpdeOn τ K m`. -/
theorem tendstoInDistribution_raoCompositeStatOn_chiSquared {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {α₀ β₀ τ : ℝ} {r : ℕ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hnull : m !₂[α₀, β₀] = 0)
    (hm_fderiv : ∀ θ, 0 < θ 0 → 0 < θ 1 →
      HasFDerivAt m (LinearMap.toContinuousLinearMap (M (θ 0) (θ 1)).transpose.toEuclideanLin) θ)
    (hM_meas : Measurable (fun p : ℝ × ℝ ↦ M p.1 p.2))
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) logLogisticParamSpace)
    (hM_inj : Function.Injective (M α₀ β₀).mulVec)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure α₀ β₀) P)
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquaredMeasure r) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ raoCompositeStat τ M
        (fun i : Fin n ↦ X (i : ℕ) ω)
        (rmdpdeOn τ K m (fun i : Fin n ↦ X (i : ℕ) ω) 0)
        (rmdpdeOn τ K m (fun i : Fin n ↦ X (i : ℕ) ω) 1))
      atTop W (fun _ ↦ P) P' := by
  have hmem₀ : (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) ∈ K := mem_of_mem_nhds hKint
  have hm_cont : ContinuousOn m K := fun θ hθ ↦
    (hm_fderiv θ (hKdom θ hθ).1 (hKdom θ hθ).2.1).continuousAt.continuousWithinAt
  have hKdom' : K ⊆ {θ | 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ} :=
    fun θ hθ ↦ ⟨(hKdom θ hθ).1, (hKdom θ hθ).2.1, (hKdom θ hθ).2.2.1⟩
  refine tendstoInDistribution_raoCompositeStat_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hmom hK hKdom
    hKint hnull hm_fderiv hM_meas hM_cont hM_inj hindep hX
    (fun _ ↦ (measurable_rmdpdeOn hτ ⟨_, hmem₀, hnull⟩ hK hm_cont hKdom'
      (fun i ↦ hX_meas (i : ℕ))).aemeasurable) ?_ hW
  filter_upwards [ae_all_pos_of_hasLaw_logLogistic hX] with ω hpos
  exact Eventually.of_forall fun n ↦
    isEmpiricalMaximizerOn_rmdpdeOn hτ ⟨_, hmem₀, hnull⟩ hK hm_cont hKdom' (fun i ↦ hpos i)

/-- Asymptotic level-`α_sig` rejection probability calibration for `raoCompositeStat`. -/
theorem tendsto_measureReal_raoCompositeStat_gt_quantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₀ β₀ τ α_sig : ℝ} {r : ℕ} (hr : 0 < r)
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ))
    (hα_sig : α_sig ∈ Ioo (0 : ℝ) 1)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hnull : m !₂[α₀, β₀] = 0)
    (hm_fderiv : ∀ θ, 0 < θ 0 → 0 < θ 1 →
      HasFDerivAt m (LinearMap.toContinuousLinearMap (M (θ 0) (θ 1)).transpose.toEuclideanLin) θ)
    (hM_meas : Measurable (fun p : ℝ × ℝ ↦ M p.1 p.2))
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) logLogisticParamSpace)
    (hM_inj : Function.Injective (M α₀ β₀).mulVec)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure α₀ β₀) P)
    {θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_tilde n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn (K ∩ {θ | m θ = 0})
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_tilde n ω)) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (chiSquaredMeasure r).quantile (1 - α_sig) <
        raoCompositeStat τ M (fun i : Fin n ↦ X (i : ℕ) ω) (θ_tilde n ω 0) (θ_tilde n ω 1)})
      atTop (𝓝 α_sig) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure r) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg r)
  have hW : HasLaw (id : ℝ → ℝ) (chiSquaredMeasure r) (chiSquaredMeasure r) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  exact tendsto_measureReal_gt_chiSquaredQuantile (Nat.cast_pos.mpr hr) hα_sig.1 hα_sig.2
    (tendstoInDistribution_raoCompositeStat_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hmom hK hKdom
      hKint hnull hm_fderiv hM_meas hM_cont hM_inj hindep hX hθ_meas hmax hW) hW

/-- Asymptotic level-`α_sig` rejection probability calibration for `raoCompositeStat` evaluated at
the concrete Borel-measurable RMDPDE `rmdpdeOn τ K m`. -/
theorem tendsto_measureReal_raoCompositeStatOn_gt_quantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₀ β₀ τ α_sig : ℝ} {r : ℕ} (hr : 0 < r)
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ))
    (hα_sig : α_sig ∈ Ioo (0 : ℝ) 1)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hnull : m !₂[α₀, β₀] = 0)
    (hm_fderiv : ∀ θ, 0 < θ 0 → 0 < θ 1 →
      HasFDerivAt m (LinearMap.toContinuousLinearMap (M (θ 0) (θ 1)).transpose.toEuclideanLin) θ)
    (hM_meas : Measurable (fun p : ℝ × ℝ ↦ M p.1 p.2))
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) logLogisticParamSpace)
    (hM_inj : Function.Injective (M α₀ β₀).mulVec)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure α₀ β₀) P) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (chiSquaredMeasure r).quantile (1 - α_sig) <
        raoCompositeStat τ M (fun i : Fin n ↦ X (i : ℕ) ω)
          (rmdpdeOn τ K m (fun i : Fin n ↦ X (i : ℕ) ω) 0)
          (rmdpdeOn τ K m (fun i : Fin n ↦ X (i : ℕ) ω) 1)})
      atTop (𝓝 α_sig) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure r) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg r)
  have hW : HasLaw (id : ℝ → ℝ) (chiSquaredMeasure r) (chiSquaredMeasure r) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  exact tendsto_measureReal_gt_chiSquaredQuantile (Nat.cast_pos.mpr hr) hα_sig.1 hα_sig.2
    (tendstoInDistribution_raoCompositeStatOn_chiSquared hα₀ hβ₀ hτ hmom hK hKdom hKint
      hnull hm_fderiv hM_meas hM_cont hM_inj hX_meas hindep hX hW) hW

/-! ### 3. Concrete Composite-Null and Simple-Null `(1, 5)` Simulation Benchmarks -/

private lemma closedBall_param_dom_rao {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ Metric.closedBall !₂[a, b] (1 / 2)) :
    0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) 0 ∧ 0 < b + 0 * (θ 1 - 1) := by
  have hdist : ‖θ - !₂[a, b]‖ ≤ 1 / 2 := by simpa [dist_eq_norm] using hθ
  have hp := (norm_pair_sub_le_rao θ a b).trans hdist
  have h0 : |θ 0 - a| ≤ 1 / 2 := (le_max_left _ _).trans hp
  have h1 : |θ 1 - b| ≤ 1 / 2 := (le_max_right _ _).trans hp
  exact ⟨by linarith [(abs_le.mp h0).1], by linarith [(abs_le.mp h1).1],
    dpdMomentCondition_zero (θ 1), by linarith⟩

private lemma linear_constraint_fderiv_inj_rao (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ (!₂[p 1 - 5 * p 0] : EuclideanSpace ℝ (Fin 1)))
        (LinearMap.toContinuousLinearMap
          (Matrix.of ![![(-5 : ℝ)], ![1]]).transpose.toEuclideanLin) θ ∧
      Function.Injective (Matrix.of ![![(-5 : ℝ)], ![1]]).mulVec := by
  refine ⟨?_, fun x y hxy ↦ ?_⟩
  · have hp0 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 - 5 * p 0)
        ((EuclideanSpace.proj (𝕜 := ℝ) 1) - (5 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) 0)) θ :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt.sub
        ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.const_mul 5)
    have hpi : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ ![p 1 - 5 * p 0])
        (ContinuousLinearMap.pi
          ![(EuclideanSpace.proj (𝕜 := ℝ) 1) - (5 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) 0)]) θ :=
      hasFDerivAt_pi.mpr fun i ↦ by fin_cases i; exact hp0
    refine (((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv :
      (Fin 1 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1)).hasFDerivAt.comp θ hpi).congr_fderiv ?_
    ext x i; fin_cases i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · ext i; fin_cases i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hxy 1

/-- Concrete $r = 1$ composite-null Rao benchmark (`m θ = !₂[θ 1 - 5 * θ 0]` at `(1, 5)`):
all regularity, full-column-rank, and compact-domain hypotheses hold jointly on
`K = Metric.closedBall !₂[1, 5] (1 / 2)` for `τ = 0`, yielding `raoCompositeStat →_d χ²_1`. -/
theorem tendstoInDistribution_raoCompositeStatOn_linear_constraint_benchmark {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure 1 5) P)
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquaredMeasure 1) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦
        raoCompositeStat 0 (fun _ _ ↦ Matrix.of ![![(-5 : ℝ)], ![1]])
          (fun i : Fin n ↦ X (i : ℕ) ω)
          (rmdpdeOn 0 (Metric.closedBall !₂[1, 5] (1 / 2))
            (fun θ ↦ !₂[θ 1 - 5 * θ 0]) (fun i : Fin n ↦ X (i : ℕ) ω) 0)
          (rmdpdeOn 0 (Metric.closedBall !₂[1, 5] (1 / 2))
            (fun θ ↦ !₂[θ 1 - 5 * θ 0]) (fun i : Fin n ↦ X (i : ℕ) ω) 1))
      atTop W (fun _ ↦ P) P' := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall !₂[(1 : ℝ), 5] (1 / 2)
  let m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun θ ↦ !₂[θ 1 - 5 * θ 0]
  let M : ℝ → ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun _ _ ↦ Matrix.of ![![(-5 : ℝ)], ![1]]
  have hK : IsCompact K := ProperSpace.isCompact_closedBall _ _
  have hKint : K ∈ 𝓝 (!₂[(1 : ℝ), 5] : EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall_mem_nhds _ (by norm_num)
  have hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) 0 ∧
      0 < (5 : ℝ) + 0 * (θ 1 - 1) :=
    fun _ hθ ↦ closedBall_param_dom_rao (by norm_num) (by norm_num) hθ
  have hnull : m !₂[(1 : ℝ), 5] = 0 := by ext i; fin_cases i; simp [m]
  have hW' : HasLaw W (chiSquaredMeasure ((1 : ℕ) : ℝ)) P' := by
    simpa only [Nat.cast_one] using hW
  exact tendstoInDistribution_raoCompositeStatOn_chiSquared (α₀ := 1) (β₀ := 5) (τ := 0) (r := 1)
    (K := K) (m := m) (M := M) one_pos (by norm_num) le_rfl
    (by rw [mul_zero]; exact dpdMomentCondition_zero 5) hK hKdom hKint hnull
    (fun θ _ _ ↦ (linear_constraint_fderiv_inj_rao θ).1)
    measurable_const continuousOn_const (linear_constraint_fderiv_inj_rao !₂[1, 5]).2
    hX_meas hindep hX hW'

/-- Concrete Section 5 simple-null scale Rao benchmark at `(α₀, β₀) = (1, 5)`: for any `τ ≥ 0`,
`raoSimpleAlphaStat τ 1 5` converges unconditionally in distribution to `chiSquaredMeasure 1`. -/
theorem tendstoInDistribution_raoSimpleAlphaStat_sim_benchmark {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {τ : ℝ} (hτ : 0 ≤ τ) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (logLogisticMeasure 1 5) P)
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquaredMeasure 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ raoSimpleAlphaStat τ 1 5 (fun i : Fin n ↦ X (i : ℕ) ω))
      atTop W (fun _ ↦ P) P' :=
  tendstoInDistribution_raoSimpleAlphaStat_chiSquared_one one_pos (by norm_num) hτ
    (dpdMomentCondition_of_one_le (by norm_num) (by positivity)) hindep hX hW

/-! ### 4. Section 5 Line-1127 Simulation Formula and Counterexamples -/

/-- Literal displayed formula for $R_{n,\tau}(\hat{\alpha}_\tau)$ in Section 5 (line 1127) of
`TestWaldLL.tex`, omitting the square and $n^{-1}$ normalization
on the centered score sum and writing $\beta^5 / \alpha_0^6$ for $5^\tau / \alpha_0^{\tau+1}$. -/
def raoSimpleAlphaSimPaper (τ α₀ β : ℝ) {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  (K11 τ α₀ 5)⁻¹ *
    ((∑ i : Fin n, 5 * (-α₀ ^ 5 + X i ^ 5) * 5 ^ τ * α₀ ^ (5 * τ) * X i ^ (4 * τ) /
        (α₀ * (α₀ ^ 5 + X i ^ 5) ^ (2 * τ + 1))) +
      (τ / (τ + 1)) * (β ^ 5 / α₀ ^ 6) *
        ProbabilityTheory.beta ((6 * τ + 5) / 5) ((4 * τ + 5) / 5))

/-- Definitional unfolding of `raoSimpleAlphaSimPaper`. -/
theorem raoSimpleAlphaSimPaper_def (τ α₀ β : ℝ) {n : ℕ} (X : Fin n → ℝ) :
    raoSimpleAlphaSimPaper τ α₀ β X =
      (K11 τ α₀ 5)⁻¹ *
        ((∑ i : Fin n, 5 * (-α₀ ^ 5 + X i ^ 5) * 5 ^ τ * α₀ ^ (5 * τ) * X i ^ (4 * τ) /
            (α₀ * (α₀ ^ 5 + X i ^ 5) ^ (2 * τ + 1))) +
          (τ / (τ + 1)) * (β ^ 5 / α₀ ^ 6) *
            ProbabilityTheory.beta ((6 * τ + 5) / 5) ((4 * τ + 5) / 5)) := by rfl

/-- At `τ = 0` with `0 < α₀`, `0 < n`, and positive observations `X`, the literal line-1127
simulation formula `raoSimpleAlphaSimPaper 0 α₀ 5 X` coincides with `raoSimpleAlphaPaper 0 α₀ 5 X`.
-/
theorem raoSimpleAlphaSimPaper_zero_eq_paper {α₀ : ℝ} (hα₀ : 0 < α₀) {n : ℕ} (hn : 0 < n)
    {X : Fin n → ℝ} (hX : ∀ i, 0 < X i) :
    raoSimpleAlphaSimPaper 0 α₀ 5 X = raoSimpleAlphaPaper 0 α₀ 5 X := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum : (∑ i : Fin n, 5 * (-α₀ ^ 5 + X i ^ 5) * (5 : ℝ) ^ (0 : ℝ) * α₀ ^ (5 * (0 : ℝ)) *
        X i ^ (4 * (0 : ℝ)) / (α₀ * (α₀ ^ 5 + X i ^ 5) ^ (2 * (0 : ℝ) + 1))) =
      (n : ℝ) * dpdScoreAvgAlpha 0 α₀ 5 X := by
    rw [dpdScoreAvgAlpha_def, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dpdScoreAlpha_eq_paper hα₀ (by norm_num : (0 : ℝ) < 5) (hX i) le_rfl]
    norm_num [Real.rpow_natCast]
  rw [raoSimpleAlphaSimPaper_def, raoSimpleAlphaPaper_def, hsum]
  norm_num [mul_comm]

/-- At the Section 5 simulation point `(α₀, β₀, τ) = (1, 5, 0)`, the literal line-1127 display
`raoSimpleAlphaSimPaper` fails to converge in distribution to `chiSquaredMeasure 1`. -/
theorem not_tendstoInDistribution_raoSimpleAlphaSimPaper_zero_chiSquared_one {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (logLogisticMeasure 1 5) P)
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquaredMeasure 1) P') :
    ¬ TendstoInDistribution
      (fun (n : ℕ) ω ↦ raoSimpleAlphaSimPaper 0 1 5 (fun i : Fin n ↦ X (i : ℕ) ω))
      atTop W (fun _ ↦ P) P' := by
  intro hconv
  have hmom0 : dpdMomentCondition (5 : ℝ) (2 * 0) := by
    rw [mul_zero]; exact dpdMomentCondition_zero 5
  have hfalse := not_tendstoInDistribution_raoSimpleAlphaPaper_chiSquared_one one_pos
    (by norm_num : (0 : ℝ) < 5) le_rfl hmom0 hindep hX hW
  have hmeas_eq : ∀ᶠ n : ℕ in atTop,
      (fun ω ↦ raoSimpleAlphaSimPaper 0 1 5 (fun i : Fin n ↦ X (i : ℕ) ω)) =ᵐ[P]
        (fun ω ↦ raoSimpleAlphaPaper 0 1 5 (fun i : Fin n ↦ X (i : ℕ) ω)) := by
    refine (eventually_gt_atTop 0).mono fun n hn ↦ ?_
    filter_upwards [ae_all_pos_of_hasLaw_logLogistic hX] with ω hpos
    exact raoSimpleAlphaSimPaper_zero_eq_paper one_pos hn (fun i ↦ hpos i)
  have hsim_meas : ∀ n, AEMeasurable
      (fun ω ↦ raoSimpleAlphaSimPaper 0 1 5 (fun i : Fin n ↦ X (i : ℕ) ω)) P :=
    hconv.forall_aemeasurable
  have hpap_meas : ∀ n, AEMeasurable
      (fun ω ↦ raoSimpleAlphaPaper 0 1 5 (fun i : Fin n ↦ X (i : ℕ) ω)) P := fun n ↦ by
    have heq : (fun ω ↦ raoSimpleAlphaPaper 0 1 5 (fun i : Fin n ↦ X (i : ℕ) ω)) =
        fun ω ↦ (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          dpdScoreAlpha 0 1 5 (X (i : ℕ) ω)) * (K11 0 1 5)⁻¹ := by
      ext ω; simp only [raoSimpleAlphaPaper_def, dpdScoreAvgAlpha_def]
    rw [heq]
    refine (aemeasurable_const.mul (aemeasurable_const.mul
      (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ?_))).mul aemeasurable_const
    exact ((measurable_dpdScoreAlpha_joint 0).comp
      ((measurable_const (a := ((1 : ℝ), (5 : ℝ)))).prodMk measurable_id)).comp_aemeasurable
        (hX (i : ℕ)).aemeasurable
  have hev_map : (fun n : ℕ ↦ P.map
        (fun ω ↦ raoSimpleAlphaSimPaper 0 1 5 (fun i : Fin n ↦ X (i : ℕ) ω))) =ᶠ[atTop]
      fun n : ℕ ↦ P.map (fun ω ↦ raoSimpleAlphaPaper 0 1 5 (fun i : Fin n ↦ X (i : ℕ) ω)) :=
    hmeas_eq.mono fun _ h ↦ Measure.map_congr h
  have hprob_eq : (fun n : ℕ ↦ (⟨P.map
        (fun ω ↦ raoSimpleAlphaSimPaper 0 1 5 (fun i : Fin n ↦ X (i : ℕ) ω)),
        (Measure.isProbabilityMeasure_map_iff (hsim_meas n)).mpr inferInstance⟩ :
          ProbabilityMeasure ℝ)) =ᶠ[atTop]
      fun n : ℕ ↦ ⟨P.map (fun ω ↦ raoSimpleAlphaPaper 0 1 5 (fun i : Fin n ↦ X (i : ℕ) ω)),
        (Measure.isProbabilityMeasure_map_iff (hpap_meas n)).mpr inferInstance⟩ :=
    hev_map.mono fun _ h ↦ Subtype.ext h
  exact hfalse ⟨hpap_meas, hconv.aemeasurable_limit, hconv.tendsto.congr' hprob_eq⟩

/-- Concrete witness at `(τ, α₀, β, n, X) = (1, 1, 5, 1, ![1])` showing the $\tau > 0$ centering
and missing-square discrepancy of `raoSimpleAlphaSimPaper`:
`0 < raoSimpleAlphaStat 1 1 5 ![1] < raoSimpleAlphaSimPaper 1 1 5 ![1]`. -/
theorem raoSimpleAlphaSimPaper_one_ne_raoSimpleAlphaStat_witness :
    let X : Fin 1 → ℝ := fun _ ↦ 1
    (∀ i, 0 < X i) ∧
      0 < raoSimpleAlphaStat 1 1 5 X ∧
      raoSimpleAlphaStat 1 1 5 X < raoSimpleAlphaSimPaper 1 1 5 X ∧
      raoSimpleAlphaSimPaper 1 1 5 X ≠ raoSimpleAlphaStat 1 1 5 X := by
  intro X
  have hp : llBetaP 5 1 = 11 / 5 := by rw [llBetaP_def]; norm_num
  have hq : llBetaQ 5 1 = 9 / 5 := by rw [llBetaQ_def]; norm_num
  set B : ℝ := ProbabilityTheory.beta (11 / 5) (9 / 5)
  have hB_pos : 0 < B := ProbabilityTheory.beta_pos (by norm_num) (by norm_num)
  have hB_le : B ≤ 1 := by
    have hint := TauCeti.integral_rpow_mul_one_sub_rpow (a := (11 / 5 : ℝ)) (b := (9 / 5 : ℝ))
      (by norm_num) (by norm_num)
    have hle : ∫ t in (0 : ℝ)..1, t ^ ((11 / 5 : ℝ) - 1) * (1 - t) ^ ((9 / 5 : ℝ) - 1) ≤
        ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (by norm_num) (by norm_num)
          ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
        intervalIntegrable_const fun t ht ↦ ?_
      have h1 : t ^ ((11 / 5 : ℝ) - 1) ≤ 1 :=
        Real.rpow_le_one ht.1 ht.2 (by norm_num)
      have h2 : (1 - t) ^ ((9 / 5 : ℝ) - 1) ≤ 1 :=
        Real.rpow_le_one (sub_nonneg.mpr ht.2) (by linarith [ht.1]) (by norm_num)
      exact (mul_le_mul h1 h2 (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
        zero_le_one).trans_eq (one_mul 1)
    have hone : (∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 1 := by norm_num
    simpa only [B, hint, hone] using hle
  have hK11 : 0 < K11 1 1 5 := K11_pos one_pos (by norm_num) zero_le_one
    (dpdMomentCondition_of_one_le (by norm_num) (by norm_num))
  have hscore : dpdScoreAvgAlpha 1 1 5 X = (5 / 2) * B := by
    rw [dpdScoreAvgAlpha_def, Fin.sum_univ_one]
    have hd := dpdScoreAlpha_eq_paper one_pos (by norm_num : (0 : ℝ) < 5) one_pos zero_le_one
    simp only [X, Real.one_rpow, neg_add_cancel, mul_zero, zero_mul, zero_div, zero_add] at hd ⊢
    rw [hp, hq] at hd
    rw [hd]; norm_num [B]
  have hstat : raoSimpleAlphaStat 1 1 5 X = ((5 / 2) * B) ^ 2 / K11 1 1 5 := by
    rw [raoSimpleAlphaStat_def, hscore]; simp
  have hsim : raoSimpleAlphaSimPaper 1 1 5 X = ((3125 / 2) * B) / K11 1 1 5 := by
    rw [raoSimpleAlphaSimPaper_def, Fin.sum_univ_one]
    simp only [X, Real.one_rpow, neg_add_cancel, mul_zero, zero_mul, zero_div, zero_add]
    have heq1 : ((6 * (1 : ℝ) + 5) / 5) = 11 / 5 := by norm_num
    have heq2 : ((4 * (1 : ℝ) + 5) / 5) = 9 / 5 := by norm_num
    rw [heq1, heq2]
    change (K11 1 1 5)⁻¹ * (1 / (1 + 1) * (5 ^ 5 / 1 ^ 6) * B) = _
    ring
  have hlt : ((5 / 2) * B) ^ 2 < (3125 / 2) * B := by
    have hsq : ((5 / 2) * B) ^ 2 = ((25 / 4) * B) * B := by ring
    have h1 : (25 / 4) * B ≤ (25 / 4 : ℝ) := by nlinarith
    nlinarith
  have hstat_pos : 0 < raoSimpleAlphaStat 1 1 5 X := by rw [hstat]; positivity
  have hstat_lt : raoSimpleAlphaStat 1 1 5 X < raoSimpleAlphaSimPaper 1 1 5 X := by
    rw [hstat, hsim]
    exact div_lt_div_of_pos_right hlt hK11
  exact ⟨fun _ ↦ one_pos, hstat_pos, hstat_lt, ne_of_gt hstat_lt⟩

end Papers.arxiv_2503_14447

end
