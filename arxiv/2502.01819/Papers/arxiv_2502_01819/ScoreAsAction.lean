module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanyang Zhao, Haoxian Chen, Ji Zhang, David
   D. Yao, Wenpin Tang, "Score as Action: Fine-Tuning Diffusion Generative Models by
   Continuous-time Reinforcement Learning", arXiv:2502.01819 (v1),
   https://arxiv.org/abs/2502.01819. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.MultiGirsanov.Basic
public import PaperLib.Probability.StochasticCalculus.MultiGirsanov.ExponentialMartingale
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.SpaceTimeGirsanov
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.SpaceTimeNovikov
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto
public import Papers.arxiv_2502_01819.Preliminaries

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Score as Action: Continuous-Time RL Formulation, KL Regularization, and Value Network Design

This module formalizes Section 3 (`Continuous-time RL for Diffusion Models Fine Tuning`) and
Appendix B.1 (`Proof of Theorem 3.1`) of *Score as Action: Fine-Tuning Diffusion Generative Models
by Continuous-time Reinforcement Learning* (`arXiv:2502.01819v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_01819.toReal_klDiv_exploratoryGaussianPolicy`,
  `Papers.arxiv_2502_01819.klDiv_exploratoryGaussianPolicy`,
  `Papers.arxiv_2502_01819.toReal_klDiv_exploratoryGaussianPolicy_isotropic`,
  `Papers.arxiv_2502_01819`
  `.ctrlRunningReward_eq_neg_mul_klDiv_exploratoryGaussianPolicy_isotropic`,
  `Papers.arxiv_2502_01819.integral_norm_sub_sq_exploratoryGaussianPolicy`:
  Closed-form KL divergence between Gaussian exploratory score policies, its isotropic
  specialization connecting the running reward to action-space KL divergence, and the exploratory
  action variance decomposition.
* `Papers.arxiv_2502_01819.scoreGirsanovDriftIntegrand`,
  `Papers.arxiv_2502_01819.girsanov_martingale_and_brownian_of_scoreDrift`,
  `Papers.arxiv_2502_01819.horizonCut`,
  `Papers.arxiv_2502_01819.brownianIntegrable_horizonCut`,
  `Papers.arxiv_2502_01819.girsanov_l2_martingale_and_brownian`,
  `Papers.arxiv_2502_01819.girsanov_l2_martingale_and_brownian_of_locallyIntegrable`,
  `Papers.arxiv_2502_01819.girsanov_l2_scoreDrift_of_unit_exp`,
  `Papers.arxiv_2502_01819.girsanov_l2_scoreDrift_horizonCut_of_unit_exp`,
  `Papers.arxiv_2502_01819.reverseDrift_add_girsanovShift_eq`,
  `Papers.arxiv_2502_01819.ctrlDrift_add_girsanovShift_eq`:
  Girsanov drift integrand on `MultiWienerSpace (Fin d)`, bounded-drift and general $L^2(Q)$
  multidimensional Girsanov martingale and Brownian path-law theorems, and the drift substitution
  identity transforming the pretrained reverse diffusion into the fine-tuned reverse diffusion.
* `Papers.arxiv_2502_01819.ctrlPathObjective`,
  `Papers.arxiv_2502_01819.ctrlValueFunction`,
  `Papers.arxiv_2502_01819.ctrlValueFunction_terminal`:
  Path-integral regularized continuous-time RL objective $\eta^\theta$ and value function
  $V^\theta(t, x; c)$ with its terminal boundary condition $V^\theta(T, x; c) = \mathrm{RM}(c, x)$.
* `Papers.arxiv_2502_01819.klDiv_girsanovPathMeasure_eq_half_energy`,
  `Papers.arxiv_2502_01819.toReal_klDiv_girsanovPathMeasure_eq_half_energy`,
  `Papers.arxiv_2502_01819.ctrlPathObjective_eq_expectedReward_sub_klDiv_pathMeasure`,
  `Papers.arxiv_2502_01819.toReal_klDiv_terminalMarginal_le_half_energy`,
  `Papers.arxiv_2502_01819.ctrlPathObjective_le_terminalKLObjective`:
  Exact path-measure KL identity under Girsanov exponential tilting and the terminal-marginal KL
  upper bound via the data-processing inequality.
* `Papers.arxiv_2502_01819.toReal_klDiv_terminalMarginal_eq_of_const_drift_dirac_init`,
  `Papers.arxiv_2502_01819.toReal_klDiv_terminalMarginal_lt_half_energy_of_gaussian_init`:
  Exact terminal-marginal equality for deterministic initialization and strict inequality under
  standard Gaussian noise initialization $X_0 \sim \mathcal{N}(0, I_d)$.
* `Papers.arxiv_2502_01819.denoisedSamplePredict`,
  `Papers.arxiv_2502_01819.tweedie_posterior_mean_eq_denoisedSamplePredict`,
  `Papers.arxiv_2502_01819.rewardMeanPredictor`,
  `Papers.arxiv_2502_01819.residualCorrector`,
  `Papers.arxiv_2502_01819.valueNetworkApprox`,
  `Papers.arxiv_2502_01819.valueNetworkApprox_terminal`,
  `Papers.arxiv_2502_01819.trigSkipSchedule`,
  `Papers.arxiv_2502_01819.trigOutSinSchedule`,
  `Papers.arxiv_2502_01819.trigOutOneSubCosSchedule`,
  `Papers.arxiv_2502_01819.valueNetworkApprox_trigSchedule_terminal`:
  Tweedie denoised sample prediction, reward mean predictor and residual corrector value network
  decomposition, trigonometric skip/output schedules, and terminal boundary verification.

## Source correspondence

* Section 3 (`CRL4DM_arxiv.tex`, lines 379–576, Figures 2 & 6,
  Table 1).
* Appendix B.1 (`CRL4DM_arxiv.tex`, lines 985–1031).

## Formalization notes

* In `CRL4DM_arxiv.tex` (`arXiv:2502.01819v1`), Section 3.3
  states equality between the terminal-marginal KL divergence
  $\mathrm{KL}(p^\theta(T, \cdot, c) \,\|\, p^{\theta_{\mathrm{pre}}}(T, \cdot, c))$ and the
  expected path-space quadratic score-difference integral (lines 464–468), while the proof in
  Appendix B.1 applies Girsanov's theorem on path space (lines 1018–1025) and concludes with the
  terminal-marginal upper bound $\le$ in display (39) (line 1029). Under standard Lean axioms,
  the exact path-measure equality (`toReal_klDiv_girsanovPathMeasure_eq_half_energy`), the general
  terminal-marginal upper bound (`toReal_klDiv_terminalMarginal_le_half_energy`), the
  deterministic-initialization equality case
  (`toReal_klDiv_terminalMarginal_eq_of_const_drift_dirac_init`), and the strict-inequality witness
  under standard Gaussian noise initialization $X_0 \sim \mathcal{N}(0, I_d)$
  (`toReal_klDiv_terminalMarginal_lt_half_energy_of_gaussian_init`) are all formalized below.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2502_01819

variable {d : ℕ} {C : Type*}

/-! ### Section 3.1 & 3.2: Exploratory Gaussian Policy KL Divergence and Variance Decomposition -/

private lemma smul_one_matrix_eq_diagonal (a : ℝ) :
    a • (1 : Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal (fun _ : Fin d ↦ a) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

private lemma posDef_smul_one_matrix {a : ℝ} (ha : 0 < a) :
    (a • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  rw [smul_one_matrix_eq_diagonal]
  exact Matrix.PosDef.diagonal fun _ ↦ ha

private lemma inv_smul_one_matrix {a : ℝ} (ha : a ≠ 0) :
    (a • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = a⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ ha, one_smul]

private lemma toEuclideanLin_one_apply (v : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v := by
  ext i
  simp [Matrix.toEuclideanLin]

private lemma inner_toEuclideanLin_smul_one (a : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (a • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v⟫ = a * ‖v‖ ^ 2 := by
  rw [map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, inner_smul_right,
    real_inner_self_eq_norm_sq]

private lemma inner_toEuclideanLin_sub_comm (M : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪v - u, M.toEuclideanLin (v - u)⟫ = ⟪u - v, M.toEuclideanLin (u - v)⟫ := by
  have h : v - u = -(u - v) := by abel
  rw [h, map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- Real-valued closed-form Kullback-Leibler divergence between two Gaussian exploratory policies
$\pi^{\theta_1}(\cdot \mid t, x, c) = \mathcal{N}(\mu_1(t, x, c), \Sigma_t)$ and
$\pi^{\theta_2}(\cdot \mid t, x, c) = \mathcal{N}(\mu_2(t, x, c), \Sigma_t)$ sharing a
positive-definite exploration covariance matrix $\Sigma_t$. -/
theorem toReal_klDiv_exploratoryGaussianPolicy
    (μ₁ μ₂ : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (S : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) (hS : (S t).PosDef) :
    (InformationTheory.klDiv
        (exploratoryGaussianPolicy μ₁ S t x c)
        (exploratoryGaussianPolicy μ₂ S t x c)).toReal =
      2⁻¹ * ⟪μ₁ t x c - μ₂ t x c, (S t)⁻¹.toEuclideanLin (μ₁ t x c - μ₂ t x c)⟫ := by
  simp only [exploratoryGaussianPolicy_apply]
  rw [InformationTheory.toReal_klDiv_multivariateGaussian_same_cov (μ₁ t x c) (μ₂ t x c) hS,
    inner_toEuclideanLin_sub_comm]

/-- Extended-nonnegative closed-form Kullback-Leibler divergence between two Gaussian exploratory
policies sharing a positive-definite exploration covariance matrix $\Sigma_t$. -/
theorem klDiv_exploratoryGaussianPolicy
    (μ₁ μ₂ : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (S : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) (hS : (S t).PosDef) :
    InformationTheory.klDiv
        (exploratoryGaussianPolicy μ₁ S t x c)
        (exploratoryGaussianPolicy μ₂ S t x c) =
      ENNReal.ofReal
        (2⁻¹ * ⟪μ₁ t x c - μ₂ t x c, (S t)⁻¹.toEuclideanLin (μ₁ t x c - μ₂ t x c)⟫) := by
  simp only [exploratoryGaussianPolicy_apply]
  rw [InformationTheory.klDiv_multivariateGaussian_same_cov (μ₁ t x c) (μ₂ t x c) hS,
    inner_toEuclideanLin_sub_comm]

/-- Isotropic specialization of `toReal_klDiv_exploratoryGaussianPolicy` for exploration covariance
$\Sigma_t = \sigma_{\mathrm{exp}}^2 I_d$ with $\sigma_{\mathrm{exp}} \neq 0$:
$$\mathrm{KL}\left(\pi^{\theta_1}(\cdot \mid t, x, c) \,\|\,
\pi^{\theta_2}(\cdot \mid t, x, c)\right)
= \frac{\|\mu_1(t, x, c) - \mu_2(t, x, c)\|^2}{2\sigma_{\mathrm{exp}}^2}.$$ -/
theorem toReal_klDiv_exploratoryGaussianPolicy_isotropic
    (μ₁ μ₂ : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    {σExp : ℝ} (hσ : σExp ≠ 0)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) :
    (InformationTheory.klDiv
        (exploratoryGaussianPolicy μ₁ (fun _ ↦ σExp ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) t x c)
        (exploratoryGaussianPolicy μ₂ (fun _ ↦ σExp ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) t x c)
      ).toReal =
      ‖μ₁ t x c - μ₂ t x c‖ ^ 2 / (2 * σExp ^ 2) := by
  have hpos : 0 < σExp ^ 2 := sq_pos_of_ne_zero hσ
  rw [toReal_klDiv_exploratoryGaussianPolicy μ₁ μ₂ _ t x c (posDef_smul_one_matrix hpos),
    inv_smul_one_matrix hpos.ne', inner_toEuclideanLin_smul_one]
  ring

/-- Extended-nonnegative isotropic specialization of `klDiv_exploratoryGaussianPolicy` for
$\Sigma_t = \sigma_{\mathrm{exp}}^2 I_d$. -/
theorem klDiv_exploratoryGaussianPolicy_isotropic
    (μ₁ μ₂ : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    {σExp : ℝ} (hσ : σExp ≠ 0)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) :
    InformationTheory.klDiv
        (exploratoryGaussianPolicy μ₁ (fun _ ↦ σExp ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) t x c)
        (exploratoryGaussianPolicy μ₂ (fun _ ↦ σExp ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) t x c) =
      ENNReal.ofReal (‖μ₁ t x c - μ₂ t x c‖ ^ 2 / (2 * σExp ^ 2)) := by
  have hpos : 0 < σExp ^ 2 := sq_pos_of_ne_zero hσ
  rw [klDiv_exploratoryGaussianPolicy μ₁ μ₂ _ t x c (posDef_smul_one_matrix hpos),
    inv_smul_one_matrix hpos.ne', inner_toEuclideanLin_smul_one]
  congr 1
  ring

/-- The KL-regularized continuous-time running reward
$r(t, x, c) = -\frac{\beta}{2} g(T - t)^2
\|\mu^\theta(t, x, c) - \mu^{\theta_{\mathrm{pre}}}(t, x, c)\|^2$
equals $-\beta \sigma_{\mathrm{exp}}^2 g(T - t)^2$ times the action-space KL divergence between the
isotropic Gaussian exploratory policies
$\mathcal{N}(\mu^\theta(t, x, c), \sigma_{\mathrm{exp}}^2 I_d)$ and
$\mathcal{N}(\mu^{\theta_{\mathrm{pre}}}(t, x, c), \sigma_{\mathrm{exp}}^2 I_d)$. -/
theorem ctrlRunningReward_eq_neg_mul_klDiv_exploratoryGaussianPolicy_isotropic
    (β : ℝ) (g : ℝ → ℝ)
    (μ μPre : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    {σExp : ℝ} (hσ : σExp ≠ 0)
    (T t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) :
    ctrlRunningReward β g μ μPre T t x c =
      -β * σExp ^ 2 * (g (T - t)) ^ 2 *
        (InformationTheory.klDiv
          (exploratoryGaussianPolicy μ (fun _ ↦ σExp ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) t x c)
          (exploratoryGaussianPolicy μPre
            (fun _ ↦ σExp ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) t x c)).toReal := by
  rw [toReal_klDiv_exploratoryGaussianPolicy_isotropic μ μPre hσ t x c, ctrlRunningReward_apply]
  have hσ2 : σExp ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  field_simp [hσ2]

/-- Bias-variance decomposition of the expected squared action deviation under the Gaussian
exploratory policy $\pi^\theta(\cdot \mid t, x, c) = \mathcal{N}(\mu^\theta(t, x, c), \Sigma_t)$:
$$\int_{\mathbb{R}^d} \|a - v\|^2\,\pi^\theta(\mathrm{d}a \mid t, x, c)
= \|\mu^\theta(t, x, c) - v\|^2 + \mathrm{Tr}(\Sigma_t).$$ -/
theorem integral_norm_sub_sq_exploratoryGaussianPolicy
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (S : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) (c : C) (hS : (S t).PosSemidef) :
    (∫ a, ‖a - v‖ ^ 2 ∂(exploratoryGaussianPolicy μ S t x c)) =
      ‖μ t x c - v‖ ^ 2 + (S t).trace := by
  have hpt : (fun a : EuclideanSpace ℝ (Fin d) ↦ ‖a - v‖ ^ 2) =
      fun a ↦ ⟪a - v, (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (a - v)⟫ := by
    ext a
    rw [toEuclideanLin_one_apply, real_inner_self_eq_norm_sq]
  simp only [exploratoryGaussianPolicy_apply, hpt]
  rw [InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
      IsGaussian.memLp_two_id Matrix.isHermitian_one v,
    integral_id_multivariateGaussian,
    covMatrix_multivariateGaussian (μ t x c) hS,
    Matrix.one_mul, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq, add_comm]

/-! ### Section 3.3 & Appendix B.1: Girsanov Drift Transformation -/

/-- The coordinatewise Girsanov drift integrand
$b_t^{(k)}(\omega) = g(T - t)(\mu^\theta(t, \omega, c)_k
- \mu^{\theta_{\mathrm{pre}}}(t, \omega, c)_k)$
on `MultiWienerSpace (Fin d)` transforming the pretrained reverse diffusion into the fine-tuned
reverse diffusion. -/
def scoreGirsanovDriftIntegrand
    (g : ℝ → ℝ)
    (μ μPre : ℝ → MultiWienerSpace (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T : ℝ≥0) (c : C) (k : Fin d) (t : ℝ≥0) (ω : MultiWienerSpace (Fin d)) : ℝ :=
  g ((T : ℝ) - (t : ℝ)) * (μ t ω c k - μPre t ω c k)

theorem scoreGirsanovDriftIntegrand_def
    (g : ℝ → ℝ)
    (μ μPre : ℝ → MultiWienerSpace (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T : ℝ≥0) (c : C) (k : Fin d) (t : ℝ≥0) (ω : MultiWienerSpace (Fin d)) :
    scoreGirsanovDriftIntegrand g μ μPre T c k t ω =
      g ((T : ℝ) - (t : ℝ)) * (μ t ω c k - μPre t ω c k) := by rfl

@[simp, grind =]
theorem scoreGirsanovDriftIntegrand_apply
    (g : ℝ → ℝ)
    (μ μPre : ℝ → MultiWienerSpace (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T : ℝ≥0) (c : C) (k : Fin d) (t : ℝ≥0) (ω : MultiWienerSpace (Fin d)) :
    scoreGirsanovDriftIntegrand g μ μPre T c k t ω =
      g ((T : ℝ) - (t : ℝ)) * (μ t ω c k - μPre t ω c k) := by rfl

/-- When the fine-tuned policy mean $\mu^\theta$ coincides with $\mu^{\theta_{\mathrm{pre}}}$, the
Girsanov drift integrand vanishes identically. -/
theorem scoreGirsanovDriftIntegrand_self
    (g : ℝ → ℝ)
    (μ : ℝ → MultiWienerSpace (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T : ℝ≥0) (c : C) (k : Fin d) (t : ℝ≥0) (ω : MultiWienerSpace (Fin d)) :
    scoreGirsanovDriftIntegrand g μ μ T c k t ω = 0 := by
  simp [scoreGirsanovDriftIntegrand]

/-- **Girsanov Drift-Transformation Consequence on `MultiWienerSpace (Fin d)`**:
for any locally Brownian-integrable drift process $H$ on `MultiWienerSpace (Fin d)` uniformly
bounded on $(0, T] \times \Omega$, the Doléans-Dade stochastic exponential
$t \mapsto \mathcal{E}(H \bullet W)_{t \wedge T}$ is a true
`(multiWienerFiltration (Fin d), multiWienerMeasure (Fin d))`-martingale with terminal expectation
$1$, the tilted measure $P = \mathcal{E}(H \bullet W)_T \cdot Q$ (`multiGirsanovMeasure H T`) is a
probability measure mutually absolutely continuous with
$Q = \mathrm{multiWienerMeasure}\;(\mathrm{Fin}\;d)$,
each drift-compensated coordinate
$\beta_t^{(k)} = B_t^{(k)} - \int_0^{t \wedge T} H_s^{(k)}\,\mathrm{d}s$
is a filtered and continuous Brownian motion under $P$, and the joint path law of $\beta$ under $P$
pushed forward via `multiWienerOfContinuous` equals `multiWienerMeasure (Fin d)`. -/
theorem girsanov_martingale_and_brownian_of_scoreDrift
    {H : Fin d → ℝ≥0 → MultiWienerSpace (Fin d) → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable
      (multiWienerFiltration (Fin d)) (multiWienerMeasure (Fin d)) (H k))
    (T : ℝ≥0) {K : ℝ} (hbdd : ∀ k, ∀ s ∈ Set.Ioc 0 T, ∀ ω, |H k s ω| ≤ K) :
    Martingale (fun t ↦ multiStochasticExp H (min t T))
        (multiWienerFiltration (Fin d)) (multiWienerMeasure (Fin d)) ∧
      (∫ ω, multiStochasticExp H T ω ∂(multiWienerMeasure (Fin d)) = 1) ∧
      IsProbabilityMeasure (multiGirsanovMeasure H T) ∧
      (multiGirsanovMeasure H T ≪ multiWienerMeasure (Fin d) ∧
        multiWienerMeasure (Fin d) ≪ multiGirsanovMeasure H T) ∧
      (∀ k : Fin d,
        IsFilteredPreBrownianReal (multiWienerFiltration (Fin d))
            (multiGirsanovDrift H T k) (multiGirsanovMeasure H T) ∧
          IsBrownianReal (multiGirsanovDrift H T k) (multiGirsanovMeasure H T)) ∧
      (multiGirsanovMeasure H T).map
        (multiWienerOfContinuous (multiGirsanovDrift H T)
          (fun k ↦ continuous_multiGirsanovDrift_of_bdd_on_Ioc
            (fun j ↦ (hH j).isStronglyPredictable) hbdd k)) =
        multiWienerMeasure (Fin d) :=
  ⟨(martingale_multiStochasticExp_of_bdd_on_Ioc hH T hbdd).1,
    (martingale_multiStochasticExp_of_bdd_on_Ioc hH T hbdd).2,
    isProbabilityMeasure_multiGirsanovMeasure hH hbdd,
    ⟨multiGirsanovMeasure_absolutelyContinuous H T,
      absolutelyContinuous_multiGirsanovMeasure (fun k ↦ (hH k).isStronglyPredictable) T⟩,
    isFilteredPreBrownianReal_multiGirsanovDrift_of_bdd_on_Ioc hH hbdd,
    map_multiGirsanovDrift_eq_multiWienerMeasure hH hbdd⟩

/-- Horizon truncation of a multidimensional predictable drift `b` at maturity `T : ℝ≥0`,
returning `b k s ω` for `s ≤ T` and `0` for `s > T`. -/
def horizonCut {ι Ω : Type*} (T : ℝ≥0) (b : ι → ℝ≥0 → Ω → ℝ)
    (k : ι) (s : ℝ≥0) (ω : Ω) : ℝ :=
  if s ≤ T then b k s ω else 0

theorem horizonCut_def {ι Ω : Type*} (T : ℝ≥0) (b : ι → ℝ≥0 → Ω → ℝ) :
    horizonCut T b = fun k s ω ↦ if s ≤ T then b k s ω else 0 := by rfl

@[simp, grind =]
theorem horizonCut_apply {ι Ω : Type*} (T : ℝ≥0) (b : ι → ℝ≥0 → Ω → ℝ)
    (k : ι) (s : ℝ≥0) (ω : Ω) :
    horizonCut T b k s ω = if s ≤ T then b k s ω else 0 := by rfl

theorem horizonCut_of_le {ι Ω : Type*} (T : ℝ≥0) (b : ι → ℝ≥0 → Ω → ℝ)
    (k : ι) {s : ℝ≥0} (hs : s ≤ T) (ω : Ω) :
    horizonCut T b k s ω = b k s ω := by
  simp [horizonCut_apply, hs]

theorem horizonCut_of_gt {ι Ω : Type*} (T : ℝ≥0) (b : ι → ℝ≥0 → Ω → ℝ)
    (k : ι) {s : ℝ≥0} (hs : T < s) (ω : Ω) :
    horizonCut T b k s ω = 0 := by
  simp [horizonCut_apply, hs.not_ge]

/-- Truncating a strongly predictable process `b k` at deterministic horizon `T : ℝ≥0`
preserves strong predictability. -/
theorem isStronglyPredictable_horizonCut {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (T : ℝ≥0) {b : ι → ℝ≥0 → Ω → ℝ}
    (hb : ∀ k, IsStronglyPredictable ℱ (b k)) (k : ι) :
    IsStronglyPredictable ℱ (horizonCut T b k) :=
  (hb k).measurable.isStronglyPredictable_ite_zero (measurableSet_Iic (a := T))

/-- Finite-horizon $L^2$ integrability of the truncated drift: if each coordinate `b k` is
strongly predictable and square-integrable on `(0, T] × Ω` with respect to `(timeMeasure T).prod Q`,
then `horizonCut T b k` is globally `BrownianIntegrable ℱ Q`. -/
theorem brownianIntegrable_horizonCut {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω} [SFinite Q] (T : ℝ≥0)
    {b : ι → ℝ≥0 → Ω → ℝ} (hb_pred : ∀ k, IsStronglyPredictable ℱ (b k))
    (hb_L2 : ∀ k, MemLp (Function.uncurry (b k)) 2 ((timeMeasure T).prod Q)) (k : ι) :
    BrownianIntegrable ℱ Q (horizonCut T b k) := by
  refine ⟨isStronglyPredictable_horizonCut T hb_pred k, fun u ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  have hfun : Function.uncurry (horizonCut T b k) =
      (Set.Iic T ×ˢ Set.univ).indicator (Function.uncurry (b k)) := by
    ext ⟨s, ω⟩
    by_cases hs : s ≤ T <;> simp [horizonCut_apply, hs]
  rw [hfun, memLp_indicator_iff_restrict
      (measurableSet_Iic.prod MeasurableSet.univ).nullMeasurableSet,
    ← Measure.restrict_prod_eq_prod_univ]
  have hres : (timeMeasure u).restrict (Set.Iic T) ≤ timeMeasure T := by
    conv_lhs =>
      rw [timeMeasure_def, Measure.restrict_restrict measurableSet_Iic, Set.inter_comm,
        Set.Ioc_inter_Iic, ← timeMeasure_def]
    exact timeMeasure_mono (min_le_right u T)
  exact (hb_L2 k).mono_measure (Measure.prod_mono hres le_rfl)

private lemma stoppedProcess_const_eq_min {Ω β : Type*} (X : ℝ≥0 → Ω → β) (T u : ℝ≥0) (ω : Ω) :
    stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0)) u ω = X (min u T) ω := by
  by_cases hu : u ≤ T
  · rw [stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0)) (WithTop.coe_le_coe.mpr hu),
      min_eq_left hu]
  · have hTu : T ≤ u := (lt_of_not_ge hu).le
    rw [stoppedProcess_eq_of_ge (τ := fun _ ↦ (T : WithTop ℝ≥0)) (WithTop.coe_le_coe.mpr hTu),
      min_eq_right hTu]
    rfl

/-- **General $L^2(Q)$ Multidimensional Girsanov Theorem (Le Gall 2016, Theorems 4.13 and 5.22)**:
for any filtered probability space `(Ω, mΩ, Q, ℱ)` carrying independent continuous Brownian motions
`B : Fin d → ℝ≥0 → Ω → ℝ` and any strongly predictable drift `b` satisfying
$\mathbb{E}_Q \int_0^T \|b_s\|^2\,\mathrm{d}s < \infty$ (without uniform boundedness):
1. The stochastic integral $\mathcal{L}_t = \mathrm{indepMultiIto}\; hB\; (\mathrm{horizonCut}\; T\;
b)\; t$
   (indistinguishable from `multiLocalItoIntegral hB (horizonCut T b)`) is an $L^2(Q)$
   `(ℱ, Q)`-martingale.
2. Whenever $\mathbb{E}_Q[\mathcal{E}(\mathcal{L})_T] = 1$, the stopped Doléans–Dade exponential
   $t \mapsto \mathcal{E}(\mathcal{L})_{t \wedge T}$ is an `(ℱ, Q)`-martingale, the tilted measure
   $P = \mathcal{E}(\mathcal{L})_T Q$ is a probability measure mutually absolutely continuous with
   `Q`, the drifted coordinate processes are independent continuous `(ℱ, P)`-Brownian motions, and
   for `t ≤ T` each drifted coordinate equals $B_t^{(k)} - \int_0^t b_s^{(k)}\,\mathrm{d}s$. -/
theorem girsanov_l2_martingale_and_brownian
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B Q)
    (hc : ∀ k, ∀ᵐ ω ∂Q, Continuous (fun t ↦ B k t ω))
    (T : ℝ≥0) {b : Fin d → ℝ≥0 → Ω → ℝ}
    (hb_pred : ∀ k, IsStronglyPredictable ℱ (b k))
    (hb_L2 : ∀ k, MemLp (Function.uncurry (b k)) 2 ((timeMeasure T).prod Q)) :
    Martingale (indepMultiIto hB (horizonCut T b)) ℱ Q ∧
      (∀ t : ℝ≥0, MemLp (indepMultiIto hB (horizonCut T b) t) 2 Q) ∧
      (multiLocalItoIntegral hB (horizonCut T b) ≡ᵐ[Q] indepMultiIto hB (horizonCut T b)) ∧
      ((∫ ω, multiStochasticExpGen hB (horizonCut T b) T ω ∂Q = 1) →
        let P := girsanovMeasure Q (multiStochasticExpGen hB (horizonCut T b)) T
        Martingale (fun t ↦ multiStochasticExpGen hB (horizonCut T b) (min t T)) ℱ Q ∧
          IsProbabilityMeasure P ∧ P ≪ Q ∧ Q ≪ P ∧
          IsFilteredIndepPreBrownian ℱ (fun k ↦ girsanovDrift (B k) (horizonCut T b k) T) P ∧
          (∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ girsanovDrift (B k) (horizonCut T b k) T t ω)) ∧
          (∀ k, IsBrownianReal (girsanovDrift (B k) (horizonCut T b k) T) P) ∧
          (∀ k, ∀ {t : ℝ≥0}, t ≤ T → ∀ ω,
            girsanovDrift (B k) (horizonCut T b k) T t ω =
              B k t ω - ∫ s in Set.Ioc 0 t, b k s ω ∂nnvolume)) := by
  have : IsProbabilityMeasure Q := hB.isProbabilityMeasure
  have hcut_bi : ∀ k, BrownianIntegrable ℱ Q (horizonCut T b k) :=
    brownianIntegrable_horizonCut T hb_pred hb_L2
  have hcut_loc : ∀ k, LocallyBrownianIntegrable ℱ Q (horizonCut T b k) :=
    fun k ↦ (hcut_bi k).locallyBrownianIntegrable
  refine ⟨hB.martingale_indepMultiIto hc hcut_bi,
    fun t ↦ hB.memLp_indepMultiIto hc hcut_bi t,
    hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc hcut_bi, fun hExp ↦ ?_⟩
  have hZ_mart :
      Martingale (fun t ↦ multiStochasticExpGen hB (horizonCut T b) (min t T)) ℱ Q :=
    (hB.martingale_multiStochasticExpGen_min_iff_integral_eq_one hc hcut_loc T).mpr hExp
  obtain ⟨hP_prob, hPQ, hQP, hBP, hcP⟩ :=
    hB.isFilteredIndepPreBrownian_multiGirsanov hc hcut_loc hZ_mart
  refine ⟨hZ_mart, hP_prob, hPQ, hQP, hBP, hcP,
    fun k ↦ ⟨(hBP.coord_isFilteredPreBrownianReal k).toIsPreBrownianReal, hcP k⟩,
    fun k t ht ω ↦ ?_⟩
  rw [girsanovDrift_apply, min_eq_left ht]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
    horizonCut_of_le T b k (hs.2.trans ht) ω

/-- **General $L^2(Q)$ Multidimensional Girsanov Theorem for Locally Integrable Drifts**:
under the hypotheses of `girsanov_l2_martingale_and_brownian` together with
`∀ k, LocallyBrownianIntegrable ℱ Q (b k)`, the conclusions hold directly in terms of the
untruncated process `b`, `multiLocalItoIntegral hB b (min · T)`, `multiStochasticExpGen hB b`,
and `girsanovDrift (B k) (b k) T`. -/
theorem girsanov_l2_martingale_and_brownian_of_locallyIntegrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B Q)
    (hc : ∀ k, ∀ᵐ ω ∂Q, Continuous (fun t ↦ B k t ω))
    (T : ℝ≥0) {b : Fin d → ℝ≥0 → Ω → ℝ}
    (hb_loc : ∀ k, LocallyBrownianIntegrable ℱ Q (b k))
    (hb_L2 : ∀ k, MemLp (Function.uncurry (b k)) 2 ((timeMeasure T).prod Q)) :
    Martingale (fun t ↦ multiLocalItoIntegral hB b (min t T)) ℱ Q ∧
      (∀ t : ℝ≥0, MemLp (multiLocalItoIntegral hB b (min t T)) 2 Q) ∧
      ((fun t ω ↦ multiLocalItoIntegral hB b (min t T) ω) ≡ᵐ[Q]
        indepMultiIto hB (horizonCut T b)) ∧
      ((∫ ω, multiStochasticExpGen hB b T ω ∂Q = 1) →
        let P := girsanovMeasure Q (multiStochasticExpGen hB b) T
        Martingale (fun t ↦ multiStochasticExpGen hB b (min t T)) ℱ Q ∧
          IsProbabilityMeasure P ∧ P ≪ Q ∧ Q ≪ P ∧
          IsFilteredIndepPreBrownian ℱ (fun k ↦ girsanovDrift (B k) (b k) T) P ∧
          (∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ girsanovDrift (B k) (b k) T t ω)) ∧
          (∀ k, IsBrownianReal (girsanovDrift (B k) (b k) T) P) ∧
          (∀ k, ∀ {t : ℝ≥0}, t ≤ T → ∀ ω,
            girsanovDrift (B k) (b k) T t ω =
              B k t ω - ∫ s in Set.Ioc 0 t, b k s ω ∂nnvolume)) := by
  have : IsProbabilityMeasure Q := hB.isProbabilityMeasure
  have hbase := girsanov_l2_martingale_and_brownian hB hc T
    (fun k ↦ (hb_loc k).isStronglyPredictable) hb_L2
  have hstop := hB.stoppedProcess_multiLocalItoIntegral_indist hc hb_loc (isStoppingTime_const ℱ T)
  have hcut_eq :
      (fun k (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then b k t ω else 0) =
        horizonCut T b := by
    ext k t ω
    have hcoe : ((t : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0)) ↔ t ≤ T := WithTop.coe_le_coe
    simp only [horizonCut_apply, hcoe]
  have hmin_indist :
      (fun t ω ↦ multiLocalItoIntegral hB b (min t T) ω) ≡ᵐ[Q]
        indepMultiIto hB (horizonCut T b) := by
    refine Indistinguishable.trans ?_ hbase.2.2.1
    filter_upwards [hstop] with ω hω t
    rw [← stoppedProcess_const_eq_min (multiLocalItoIntegral hB b) T t ω, hω t, hcut_eq]
  have hmin_sa : StronglyAdapted ℱ (fun t ω ↦ multiLocalItoIntegral hB b (min t T) ω) :=
    fun t ↦ ((hB.isStronglyPredictable_multiLocalItoIntegral b).stronglyAdapted (min t T)).mono
      (ℱ.mono (min_le_left t T))
  have hmin_mart : Martingale (fun t ↦ multiLocalItoIntegral hB b (min t T)) ℱ Q :=
    hbase.1.congr hmin_sa fun t ↦ hmin_indist.mono fun _ h ↦ (h t).symm
  have hmin_memLp (t : ℝ≥0) : MemLp (multiLocalItoIntegral hB b (min t T)) 2 Q :=
    (hbase.2.1 t).ae_eq (hmin_indist.mono fun _ h ↦ (h t).symm)
  refine ⟨hmin_mart, hmin_memLp, hmin_indist, fun hExp ↦ ?_⟩
  have hZ_mart : Martingale (fun t ↦ multiStochasticExpGen hB b (min t T)) ℱ Q :=
    (hB.martingale_multiStochasticExpGen_min_iff_integral_eq_one hc hb_loc T).mpr hExp
  obtain ⟨hP_prob, hPQ, hQP, hBP, hcP⟩ :=
    hB.isFilteredIndepPreBrownian_multiGirsanov hc hb_loc hZ_mart
  refine ⟨hZ_mart, hP_prob, hPQ, hQP, hBP, hcP,
    fun k ↦ ⟨(hBP.coord_isFilteredPreBrownianReal k).toIsPreBrownianReal, hcP k⟩,
    fun k t ht ω ↦ ?_⟩
  rw [girsanovDrift_apply, min_eq_left ht]

/-- **Unbounded $L^2(Q)$ Score-Drift Girsanov Theorem on `MultiWienerSpace (Fin d)`**:
for any locally Brownian-integrable `b := scoreGirsanovDriftIntegrand g μ μPre T c` with finite
expected $L^2$ energy on `(0, T] × MultiWienerSpace (Fin d)` and unit stochastic-exponential
expectation $\mathbb{E}_Q[\mathcal{E}(\mathcal{L})_T] = 1$, the stopped stochastic integral is an
$L^2(Q)$ martingale, `t ↦ multiStochasticExp b (min t T)` is a martingale,
`multiGirsanovMeasure b T` is a probability measure equivalent to `multiWienerMeasure (Fin d)`, and
`multiGirsanovDrift b T` is an independent filtered continuous Brownian family under
`multiGirsanovMeasure b T`. -/
theorem girsanov_l2_scoreDrift_of_unit_exp
    (g : ℝ → ℝ)
    (μ μPre : ℝ → MultiWienerSpace (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T : ℝ≥0) (c : C)
    (hb_loc : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration (Fin d))
      (multiWienerMeasure (Fin d)) (scoreGirsanovDriftIntegrand g μ μPre T c k))
    (hb_L2 : ∀ k, MemLp
      (Function.uncurry (scoreGirsanovDriftIntegrand g μ μPre T c k)) 2
      ((timeMeasure T).prod (multiWienerMeasure (Fin d))))
    (hExp : ∫ ω, multiStochasticExp (scoreGirsanovDriftIntegrand g μ μPre T c) T ω
      ∂(multiWienerMeasure (Fin d)) = 1) :
    let b := scoreGirsanovDriftIntegrand g μ μPre T c
    let Q := multiWienerMeasure (Fin d)
    let ℱ := multiWienerFiltration (Fin d)
    let P := multiGirsanovMeasure b T
    Martingale (fun t ↦ multiLocalItoIntegral (isFilteredIndepPreBrownian_multiWiener (Fin d))
        b (min t T)) ℱ Q ∧
      (∀ t : ℝ≥0, MemLp (multiLocalItoIntegral (isFilteredIndepPreBrownian_multiWiener (Fin d))
        b (min t T)) 2 Q) ∧
      Martingale (fun t ↦ multiStochasticExp b (min t T)) ℱ Q ∧
      IsProbabilityMeasure P ∧ P ≪ Q ∧ Q ≪ P ∧
      IsFilteredIndepPreBrownian ℱ (multiGirsanovDrift b T) P ∧
      (∀ k : Fin d,
        (∀ᵐ ω ∂P, Continuous (fun t ↦ multiGirsanovDrift b T k t ω)) ∧
          IsFilteredPreBrownianReal ℱ (multiGirsanovDrift b T k) P ∧
          IsBrownianReal (multiGirsanovDrift b T k) P) ∧
      (∀ k : Fin d, ∀ {t : ℝ≥0}, t ≤ T → ∀ ω,
        multiGirsanovDrift b T k t ω =
          multiWienerCoord k t ω - ∫ s in Set.Ioc 0 t, b k s ω ∂nnvolume) := by
  let b := scoreGirsanovDriftIntegrand g μ μPre T c
  let hB := isFilteredIndepPreBrownian_multiWiener (Fin d)
  have hc : ∀ k : Fin d, ∀ᵐ ω ∂(multiWienerMeasure (Fin d)),
      Continuous (fun t ↦ multiWienerCoord k t ω) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  have hZ_eq : multiStochasticExpGen hB b = multiStochasticExp b := by
    ext t ω
    rw [multiStochasticExpGen_eq_prod, multiStochasticExp_apply]
  have hP_eq : girsanovMeasure (multiWienerMeasure (Fin d)) (multiStochasticExpGen hB b) T =
      multiGirsanovMeasure b T := by
    rw [hZ_eq, multiGirsanovMeasure_def]
  have hDrift_eq : (fun k ↦ girsanovDrift (multiWienerCoord k) (b k) T) =
    multiGirsanovDrift b T := by
    ext k t ω
    rw [multiGirsanovDrift_def]
  have hExp' : ∫ ω, multiStochasticExpGen hB b T ω ∂(multiWienerMeasure (Fin d)) = 1 := by
    simpa only [hZ_eq] using hExp
  obtain ⟨hL_mart, hL_memLp, _, hCont⟩ :=
    girsanov_l2_martingale_and_brownian_of_locallyIntegrable hB hc T hb_loc hb_L2
  obtain ⟨hZ_mart, hP_prob, hPQ, hQP, hBP, hcP, hBrown, hDrift⟩ := hCont hExp'
  rw [hP_eq] at hP_prob hPQ hQP hBP hcP hBrown
  rw [hDrift_eq] at hBP
  simp_rw [← multiGirsanovDrift_def] at hcP hBrown
  have hZ_mart' : Martingale (fun t ↦ multiStochasticExp b (min t T))
      (multiWienerFiltration (Fin d)) (multiWienerMeasure (Fin d)) := by
    rw [← show (fun t ↦ multiStochasticExpGen hB (scoreGirsanovDriftIntegrand g μ μPre T c)
        (min t T)) = fun t ↦ multiStochasticExp b (min t T) by
      ext t ω; exact congrFun (congrFun hZ_eq (min t T)) ω]
    exact hZ_mart
  exact ⟨hL_mart, hL_memLp, hZ_mart', hP_prob, hPQ, hQP, hBP,
    fun k ↦ ⟨hcP k, hBP.coord_isFilteredPreBrownianReal k, hBrown k⟩,
    fun k t ht ω ↦ hDrift k ht ω⟩

/-- **Horizon-Truncated $L^2(Q)$ Score-Drift Girsanov Theorem on `MultiWienerSpace (Fin d)`**:
same conclusion as `girsanov_l2_scoreDrift_of_unit_exp` requiring only strong predictability and
finite $L^2$ energy on `(0, T] × MultiWienerSpace (Fin d)` (via `horizonCut T`), without assuming
local Brownian integrability beyond maturity `T`. -/
theorem girsanov_l2_scoreDrift_horizonCut_of_unit_exp
    (g : ℝ → ℝ)
    (μ μPre : ℝ → MultiWienerSpace (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T : ℝ≥0) (c : C)
    (hb_pred : ∀ k, IsStronglyPredictable (multiWienerFiltration (Fin d))
      (scoreGirsanovDriftIntegrand g μ μPre T c k))
    (hb_L2 : ∀ k, MemLp
      (Function.uncurry (scoreGirsanovDriftIntegrand g μ μPre T c k)) 2
      ((timeMeasure T).prod (multiWienerMeasure (Fin d))))
    (hExp : ∫ ω, multiStochasticExp
        (horizonCut T (scoreGirsanovDriftIntegrand g μ μPre T c)) T ω
        ∂(multiWienerMeasure (Fin d)) = 1) :
    let b := scoreGirsanovDriftIntegrand g μ μPre T c
    let bT := horizonCut T b
    let Q := multiWienerMeasure (Fin d)
    let ℱ := multiWienerFiltration (Fin d)
    let P := multiGirsanovMeasure bT T
    Martingale (indepMultiIto (isFilteredIndepPreBrownian_multiWiener (Fin d)) bT) ℱ Q ∧
      (∀ t : ℝ≥0, MemLp (indepMultiIto (isFilteredIndepPreBrownian_multiWiener (Fin d)) bT t)
        2 Q) ∧
      (multiLocalItoIntegral (isFilteredIndepPreBrownian_multiWiener (Fin d)) bT ≡ᵐ[Q]
        indepMultiIto (isFilteredIndepPreBrownian_multiWiener (Fin d)) bT) ∧
      Martingale (fun t ↦ multiStochasticExp bT (min t T)) ℱ Q ∧
      IsProbabilityMeasure P ∧ P ≪ Q ∧ Q ≪ P ∧
      IsFilteredIndepPreBrownian ℱ (multiGirsanovDrift bT T) P ∧
      (∀ k : Fin d,
        (∀ᵐ ω ∂P, Continuous (fun t ↦ multiGirsanovDrift bT T k t ω)) ∧
          IsFilteredPreBrownianReal ℱ (multiGirsanovDrift bT T k) P ∧
          IsBrownianReal (multiGirsanovDrift bT T k) P) ∧
      (∀ k : Fin d, ∀ {t : ℝ≥0}, t ≤ T → ∀ ω,
        multiGirsanovDrift bT T k t ω =
          multiWienerCoord k t ω - ∫ s in Set.Ioc 0 t, b k s ω ∂nnvolume) := by
  let b := scoreGirsanovDriftIntegrand g μ μPre T c
  let bT := horizonCut T b
  let hB := isFilteredIndepPreBrownian_multiWiener (Fin d)
  have hc : ∀ k : Fin d, ∀ᵐ ω ∂(multiWienerMeasure (Fin d)),
      Continuous (fun t ↦ multiWienerCoord k t ω) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  have hZ_eq : multiStochasticExpGen hB bT = multiStochasticExp bT := by
    ext t ω
    rw [multiStochasticExpGen_eq_prod, multiStochasticExp_apply]
  have hP_eq : girsanovMeasure (multiWienerMeasure (Fin d)) (multiStochasticExpGen hB bT) T =
      multiGirsanovMeasure bT T := by
    rw [hZ_eq, multiGirsanovMeasure_def]
  have hDrift_eq : (fun k ↦ girsanovDrift (multiWienerCoord k) (bT k) T) =
      multiGirsanovDrift bT T := by
    ext k t ω
    rw [multiGirsanovDrift_def]
  have hExp' : ∫ ω, multiStochasticExpGen hB bT T ω ∂(multiWienerMeasure (Fin d)) = 1 := by
    simpa only [hZ_eq] using hExp
  obtain ⟨hL_mart, hL_memLp, hL_indist, hCont⟩ :=
    girsanov_l2_martingale_and_brownian hB hc T hb_pred hb_L2
  obtain ⟨hZ_mart, hP_prob, hPQ, hQP, hBP, hcP, hBrown, hDrift⟩ := hCont hExp'
  rw [hP_eq] at hP_prob hPQ hQP hBP hcP hBrown
  rw [hDrift_eq] at hBP
  simp_rw [← multiGirsanovDrift_def] at hcP hBrown
  have hZ_mart' : Martingale (fun t ↦ multiStochasticExp bT (min t T))
      (multiWienerFiltration (Fin d)) (multiWienerMeasure (Fin d)) := by
    rw [← show (fun t ↦ multiStochasticExpGen hB
        (horizonCut T (scoreGirsanovDriftIntegrand g μ μPre T c)) (min t T)) =
        fun t ↦ multiStochasticExp bT (min t T) by
      ext t ω; exact congrFun (congrFun hZ_eq (min t T)) ω]
    exact hZ_mart
  exact ⟨hL_mart, hL_memLp, hL_indist, hZ_mart', hP_prob, hPQ, hQP, hBP,
    fun k ↦ ⟨hcP k, hBP.coord_isFilteredPreBrownianReal k, hBrown k⟩,
    fun k t ht ω ↦ hDrift k ht ω⟩

/-- Algebraic Girsanov drift-substitution identity: substituting the Brownian decomposition
$\mathrm{d}B_t = g(T - t)(\mu^\theta(t, x, c) - \mu^{\theta_{\mathrm{pre}}}(t, x, c))\,\mathrm{d}t
+ \mathrm{d}\beta_t$ into the pretrained reverse SDE drift
$-f(T - t, x) + g(T - t)^2 \mu^{\theta_{\mathrm{pre}}}(t, x, c)$ produces the fine-tuned reverse
SDE drift $-f(T - t, x) + g(T - t)^2 \mu^\theta(t, x, c)$. -/
theorem reverseDrift_add_girsanovShift_eq
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ → ℝ)
    (μ μPre : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) :
    (-f (T - t) x + (g (T - t)) ^ 2 • μPre t x c) +
        g (T - t) • (g (T - t) • (μ t x c - μPre t x c)) =
      -f (T - t) x + (g (T - t)) ^ 2 • μ t x c := by
  ext k
  simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- `ctrlDrift` form of the Girsanov drift-substitution identity: adding
$\sigma(t) b_t = g(T - t) \cdot g(T - t)(\mu^\theta(t, x, c)
- \mu^{\theta_{\mathrm{pre}}}(t, x, c))$
to `ctrlDrift f g T t x (μPre t x c)` yields `ctrlDrift f g T t x (μ t x c)`. -/
theorem ctrlDrift_add_girsanovShift_eq
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ → ℝ)
    (μ μPre : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) :
    ctrlDrift f g T t x (μPre t x c) +
        ctrlDiffusion g T t • (g (T - t) • (μ t x c - μPre t x c)) =
      ctrlDrift f g T t x (μ t x c) := by
  simp only [ctrlDrift_apply, ctrlDiffusion_apply]
  exact reverseDrift_add_girsanovShift_eq f g μ μPre T t x c

/-! ### Section 3.3: Path-Integral Objective, Regularized Value Function, and KL Identities -/

/-- The path-integral regularized continuous-time RL objective
$\eta^\theta = \mathbb{E}_P\left[\int_0^T r(t, X_t, c)\,\mathrm{d}t\right]
+ \mathbb{E}_P\left[\mathrm{RM}(c, X_T)\right]$
with running reward
$r(t, x, c) = -\frac{\beta}{2} g(T - t)^2
\|\mu^\theta(t, x, c) - \mu^{\theta_{\mathrm{pre}}}(t, x, c)\|^2$. -/
def ctrlPathObjective {Ω : Type*} [MeasurableSpace Ω]
    (RM : C → EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ) (g : ℝ → ℝ)
    (μ μPre : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (c : C)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) : ℝ :=
  (∫ ω, (∫ t in Set.Icc 0 T, ctrlRunningReward β g μ μPre T t (X t ω) c) ∂P) +
    (∫ ω, RM c (X T ω) ∂P)

theorem ctrlPathObjective_def {Ω : Type*} [MeasurableSpace Ω]
    (RM : C → EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ) (g : ℝ → ℝ)
    (μ μPre : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (c : C)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) :
    ctrlPathObjective RM β g μ μPre T c X P =
      (∫ ω, (∫ t in Set.Icc 0 T, ctrlRunningReward β g μ μPre T t (X t ω) c) ∂P) +
        (∫ ω, RM c (X T ω) ∂P) := by rfl

@[simp, grind =]
theorem ctrlPathObjective_apply {Ω : Type*} [MeasurableSpace Ω]
    (RM : C → EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ) (g : ℝ → ℝ)
    (μ μPre : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (c : C)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) :
    ctrlPathObjective RM β g μ μPre T c X P =
      (∫ ω, (∫ t in Set.Icc 0 T, ctrlRunningReward β g μ μPre T t (X t ω) c) ∂P) +
        (∫ ω, RM c (X T ω) ∂P) := by rfl

/-- At the pretrained policy $\mu^\theta = \mu^{\theta_{\mathrm{pre}}}$, the running KL penalty
vanishes and `ctrlPathObjective` reduces to the expected terminal reward
$\mathbb{E}_P[\mathrm{RM}(c, X_T)]$. -/
theorem ctrlPathObjective_self {Ω : Type*} [MeasurableSpace Ω]
    (RM : C → EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ) (g : ℝ → ℝ)
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (c : C)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) :
    ctrlPathObjective RM β g μ μ T c X P = ∫ ω, RM c (X T ω) ∂P := by
  simp [ctrlPathObjective]

/-- The regularized continuous-time value function
$V^\theta(t, x; c) = \mathbb{E}_{P_{t, x}}\left[\int_t^T r(s, X_s, c)\,\mathrm{d}s
+ \mathrm{RM}(c, X_T)\right]$ under a conditional path law $P_{t, x}$ given $X_t^\theta = x$. -/
def ctrlValueFunction {Ω : Type*} [MeasurableSpace Ω]
    (RM : C → EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ) (g : ℝ → ℝ)
    (μ μPre : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (c : C)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (P_cond : ℝ → EuclideanSpace ℝ (Fin d) → Measure Ω)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, ((∫ s in Set.Icc t T, ctrlRunningReward β g μ μPre T s (X s ω) c) +
    RM c (X T ω)) ∂(P_cond t x)

theorem ctrlValueFunction_def {Ω : Type*} [MeasurableSpace Ω]
    (RM : C → EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ) (g : ℝ → ℝ)
    (μ μPre : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (c : C)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (P_cond : ℝ → EuclideanSpace ℝ (Fin d) → Measure Ω)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ctrlValueFunction RM β g μ μPre T c X P_cond t x =
      ∫ ω, ((∫ s in Set.Icc t T, ctrlRunningReward β g μ μPre T s (X s ω) c) +
        RM c (X T ω)) ∂(P_cond t x) := by rfl

@[simp, grind =]
theorem ctrlValueFunction_apply {Ω : Type*} [MeasurableSpace Ω]
    (RM : C → EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ) (g : ℝ → ℝ)
    (μ μPre : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (c : C)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (P_cond : ℝ → EuclideanSpace ℝ (Fin d) → Measure Ω)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ctrlValueFunction RM β g μ μPre T c X P_cond t x =
      ∫ ω, ((∫ s in Set.Icc t T, ctrlRunningReward β g μ μPre T s (X s ω) c) +
        RM c (X T ω)) ∂(P_cond t x) := by rfl

/-- Terminal boundary condition for the regularized value function: when the terminal conditional
law $P_{T, x}$ is a probability measure concentrated on $\{X_T = x\}$,
$V^\theta(T, x; c) = \mathrm{RM}(c, x)$. -/
theorem ctrlValueFunction_terminal {Ω : Type*} [MeasurableSpace Ω]
    (RM : C → EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ) (g : ℝ → ℝ)
    (μ μPre : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (c : C)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (P_cond : ℝ → EuclideanSpace ℝ (Fin d) → Measure Ω)
    (x : EuclideanSpace ℝ (Fin d))
    [IsProbabilityMeasure (P_cond T x)]
    (hXT : ∀ᵐ ω ∂(P_cond T x), X T ω = x) :
    ctrlValueFunction RM β g μ μPre T c X P_cond T x = RM c x := by
  simp only [ctrlValueFunction_apply, Set.Icc_self,
    Measure.restrict_eq_zero.mpr (Real.volume_singleton (a := T)),
    integral_zero_measure, zero_add]
  have hcongr : (fun ω ↦ RM c (X T ω)) =ᵐ[P_cond T x] fun _ ↦ RM c x := by
    filter_upwards [hXT] with ω hω
    rw [hω]
  rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]

/-- **Part (a) — Exact Path-Space KL Identity under Girsanov Exponential Tilting (Extended Form)**:
for any reference probability measure $Q$ on path space $\Omega$ and Girsanov-tilted probability
measure
$$P = Q.\mathrm{withDensity}\left(\omega \mapsto \mathrm{ENNReal.ofReal}\left(\exp\left(
\mathcal{L}_T(\omega) - \frac{1}{2}\int_0^T \|b_s(\omega)\|^2\,\mathrm{d}s\right)\right)\right)$$
whose stochastic integral satisfies the Girsanov Brownian decomposition
$\mathcal{L}_T(\omega) = \tilde{\mathcal{L}}_T(\omega) + \int_0^T \|b_s(\omega)\|^2\,\mathrm{d}s$
with $\mathbb{E}_P[\tilde{\mathcal{L}}_T] = 0$, the path-space KL divergence equals:
$$\mathrm{KL}(P \,\|\, Q) = \mathrm{ENNReal.ofReal}\left(\frac{1}{2} \int_\Omega
\left(\int_0^T \|b_s(\omega)\|^2\,\mathrm{d}s\right)\mathrm{d}P(\omega)\right).$$ -/
theorem klDiv_girsanovPathMeasure_eq_half_energy
    {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (L_T L_tilde : Ω → ℝ)
    (b : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (T : ℝ)
    (hP_prob : IsProbabilityMeasure
      (Q.withDensity fun ω ↦ ENNReal.ofReal
        (Real.exp (L_T ω - 2⁻¹ * ∫ s in Set.Icc 0 T, ‖b s ω‖ ^ 2))))
    (h_meas : AEMeasurable
      (fun ω ↦ L_T ω - 2⁻¹ * ∫ s in Set.Icc 0 T, ‖b s ω‖ ^ 2) Q)
    (h_shift : ∀ᵐ ω ∂(Q.withDensity fun ω ↦ ENNReal.ofReal
        (Real.exp (L_T ω - 2⁻¹ * ∫ s in Set.Icc 0 T, ‖b s ω‖ ^ 2))),
      L_T ω = L_tilde ω + ∫ s in Set.Icc 0 T, ‖b s ω‖ ^ 2)
    (hL_tilde_int : Integrable L_tilde
      (Q.withDensity fun ω ↦ ENNReal.ofReal
        (Real.exp (L_T ω - 2⁻¹ * ∫ s in Set.Icc 0 T, ‖b s ω‖ ^ 2))))
    (hL_tilde_zero : (∫ ω, L_tilde ω ∂(Q.withDensity fun ω ↦ ENNReal.ofReal
        (Real.exp (L_T ω - 2⁻¹ * ∫ s in Set.Icc 0 T, ‖b s ω‖ ^ 2)))) = 0)
    (hE_int : Integrable (fun ω ↦ ∫ s in Set.Icc 0 T, ‖b s ω‖ ^ 2)
      (Q.withDensity fun ω ↦ ENNReal.ofReal
        (Real.exp (L_T ω - 2⁻¹ * ∫ s in Set.Icc 0 T, ‖b s ω‖ ^ 2)))) :
    InformationTheory.klDiv
        (Q.withDensity fun ω ↦ ENNReal.ofReal
          (Real.exp (L_T ω - 2⁻¹ * ∫ s in Set.Icc 0 T, ‖b s ω‖ ^ 2)))
        Q =
      ENNReal.ofReal
        (2⁻¹ * ∫ ω, (∫ s in Set.Icc 0 T, ‖b s ω‖ ^ 2)
          ∂(Q.withDensity fun ω ↦ ENNReal.ofReal
            (Real.exp (L_T ω - 2⁻¹ * ∫ s in Set.Icc 0 T, ‖b s ω‖ ^ 2)))) := by
  let f : Ω → ℝ := fun ω ↦ L_T ω - 2⁻¹ * ∫ s in Set.Icc 0 T, ‖b s ω‖ ^ 2
  let P : Measure Ω := Q.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (f ω))
  have : IsProbabilityMeasure P := hP_prob
  have hPQ : P ≪ Q := withDensity_absolutelyContinuous Q _
  have hllr_Q : llr P Q =ᵐ[Q] f := TauCeti.llr_withDensity_exp h_meas
  have hllr_P : llr P Q =ᵐ[P] f := hPQ.ae_le hllr_Q
  have hf_eq : f =ᵐ[P] fun ω ↦ L_tilde ω + 2⁻¹ * ∫ s in Set.Icc 0 T, ‖b s ω‖ ^ 2 := by
    filter_upwards [h_shift] with ω hω
    dsimp only [f]
    linarith
  have hllr_eq : llr P Q =ᵐ[P]
      fun ω ↦ L_tilde ω + 2⁻¹ * ∫ s in Set.Icc 0 T, ‖b s ω‖ ^ 2 :=
    hllr_P.trans hf_eq
  have hllr_int : Integrable (llr P Q) P :=
    (integrable_congr hllr_eq).mpr (hL_tilde_int.add (hE_int.const_mul 2⁻¹))
  rw [InformationTheory.klDiv_of_ac_of_integrable hPQ hllr_int, probReal_univ, probReal_univ,
    add_sub_cancel_right, integral_congr_ae hllr_eq,
    integral_add hL_tilde_int (hE_int.const_mul 2⁻¹), hL_tilde_zero, zero_add,
    integral_const_mul]

/-- **Part (a) — Real-Valued Path-Space KL Identity for Score-Difference Girsanov Drift**:
when the Girsanov drift process is
$b_t(\omega) = g(T - t)(\mu^\theta(t, X_t(\omega), c)
- \mu^{\theta_{\mathrm{pre}}}(t, X_t(\omega), c))$,
the path-space KL divergence satisfies:
$$(\mathrm{KL}(P \,\|\, Q)).\mathrm{toReal} = \int_\Omega \left(\int_0^T \frac{g(T - t)^2}{2}
\|\mu^\theta(t, X_t(\omega), c)
- \mu^{\theta_{\mathrm{pre}}}(t, X_t(\omega), c)\|^2\,\mathrm{d}t\right)
\mathrm{d}P(\omega).$$ -/
theorem toReal_klDiv_girsanovPathMeasure_eq_half_energy
    {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (L_T L_tilde : Ω → ℝ)
    (g : ℝ → ℝ)
    (μ μPre : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (c : C)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (hP_prob : IsProbabilityMeasure
      (Q.withDensity fun ω ↦ ENNReal.ofReal
        (Real.exp (L_T ω - 2⁻¹ * ∫ t in Set.Icc 0 T,
          ‖g (T - t) • (μ t (X t ω) c - μPre t (X t ω) c)‖ ^ 2))))
    (h_meas : AEMeasurable
      (fun ω ↦ L_T ω - 2⁻¹ * ∫ t in Set.Icc 0 T,
        ‖g (T - t) • (μ t (X t ω) c - μPre t (X t ω) c)‖ ^ 2) Q)
    (h_shift : ∀ᵐ ω ∂(Q.withDensity fun ω ↦ ENNReal.ofReal
        (Real.exp (L_T ω - 2⁻¹ * ∫ t in Set.Icc 0 T,
          ‖g (T - t) • (μ t (X t ω) c - μPre t (X t ω) c)‖ ^ 2))),
      L_T ω = L_tilde ω + ∫ t in Set.Icc 0 T,
        ‖g (T - t) • (μ t (X t ω) c - μPre t (X t ω) c)‖ ^ 2)
    (hL_tilde_int : Integrable L_tilde
      (Q.withDensity fun ω ↦ ENNReal.ofReal
        (Real.exp (L_T ω - 2⁻¹ * ∫ t in Set.Icc 0 T,
          ‖g (T - t) • (μ t (X t ω) c - μPre t (X t ω) c)‖ ^ 2))))
    (hL_tilde_zero : (∫ ω, L_tilde ω ∂(Q.withDensity fun ω ↦ ENNReal.ofReal
        (Real.exp (L_T ω - 2⁻¹ * ∫ t in Set.Icc 0 T,
          ‖g (T - t) • (μ t (X t ω) c - μPre t (X t ω) c)‖ ^ 2)))) = 0)
    (hE_int : Integrable
      (fun ω ↦ ∫ t in Set.Icc 0 T, ‖g (T - t) • (μ t (X t ω) c - μPre t (X t ω) c)‖ ^ 2)
      (Q.withDensity fun ω ↦ ENNReal.ofReal
        (Real.exp (L_T ω - 2⁻¹ * ∫ t in Set.Icc 0 T,
          ‖g (T - t) • (μ t (X t ω) c - μPre t (X t ω) c)‖ ^ 2)))) :
    (InformationTheory.klDiv
        (Q.withDensity fun ω ↦ ENNReal.ofReal
          (Real.exp (L_T ω - 2⁻¹ * ∫ t in Set.Icc 0 T,
            ‖g (T - t) • (μ t (X t ω) c - μPre t (X t ω) c)‖ ^ 2)))
        Q).toReal =
      ∫ ω, (∫ t in Set.Icc 0 T,
          (g (T - t)) ^ 2 / 2 * ‖μ t (X t ω) c - μPre t (X t ω) c‖ ^ 2)
        ∂(Q.withDensity fun ω ↦ ENNReal.ofReal
          (Real.exp (L_T ω - 2⁻¹ * ∫ t in Set.Icc 0 T,
            ‖g (T - t) • (μ t (X t ω) c - μPre t (X t ω) c)‖ ^ 2))) := by
  let b : ℝ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ g (T - t) • (μ t (X t ω) c - μPre t (X t ω) c)
  let P : Measure Ω := Q.withDensity fun ω ↦ ENNReal.ofReal
    (Real.exp (L_T ω - 2⁻¹ * ∫ t in Set.Icc 0 T, ‖b t ω‖ ^ 2))
  have hkl := klDiv_girsanovPathMeasure_eq_half_energy Q L_T L_tilde b T
    hP_prob h_meas h_shift hL_tilde_int hL_tilde_zero hE_int
  have hnn : 0 ≤ 2⁻¹ * ∫ ω, (∫ t in Set.Icc 0 T, ‖b t ω‖ ^ 2) ∂P :=
    mul_nonneg (by positivity)
      (integral_nonneg fun ω ↦ integral_nonneg fun t ↦ sq_nonneg _)
  have hpt : ∀ ω, 2⁻¹ * (∫ t in Set.Icc 0 T, ‖b t ω‖ ^ 2) =
      ∫ t in Set.Icc 0 T, (g (T - t)) ^ 2 / 2 * ‖μ t (X t ω) c - μPre t (X t ω) c‖ ^ 2 := by
    intro ω
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    dsimp only [b]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hkl, ENNReal.toReal_ofReal hnn, ← integral_const_mul]
  exact integral_congr_ae (.of_forall hpt)

/-- Under the Girsanov path-space KL identity, the regularized path-integral objective
`ctrlPathObjective` equals the expected terminal reward minus $\beta$ times the path-space KL
divergence $(\mathrm{KL}(P \,\|\, Q)).\mathrm{toReal}$. -/
theorem ctrlPathObjective_eq_expectedReward_sub_klDiv_pathMeasure
    {Ω : Type*} [MeasurableSpace Ω]
    (RM : C → EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ) (g : ℝ → ℝ)
    (μ μPre : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (c : C)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (P Q : Measure Ω)
    (hkl : (InformationTheory.klDiv P Q).toReal =
      ∫ ω, (∫ t in Set.Icc 0 T,
        (g (T - t)) ^ 2 / 2 * ‖μ t (X t ω) c - μPre t (X t ω) c‖ ^ 2) ∂P) :
    ctrlPathObjective RM β g μ μPre T c X P =
      (∫ ω, RM c (X T ω) ∂P) - β * (InformationTheory.klDiv P Q).toReal := by
  have hrun : ∀ ω,
      (∫ t in Set.Icc 0 T, ctrlRunningReward β g μ μPre T t (X t ω) c) =
        -β * ∫ t in Set.Icc 0 T,
          (g (T - t)) ^ 2 / 2 * ‖μ t (X t ω) c - μPre t (X t ω) c‖ ^ 2 := by
    intro ω
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    simp only [ctrlRunningReward_apply]
    ring
  simp only [ctrlPathObjective_apply, hrun, integral_const_mul, hkl]
  ring

/-- **Part (b) — Terminal-Marginal KL Upper Bound via Data-Processing**:
for the terminal marginal laws $p^\theta(T, \cdot, c) = P.\mathrm{map}(X_T)$ and
$p^{\theta_{\mathrm{pre}}}(T, \cdot, c) = Q.\mathrm{map}(X_T)$ obtained by pushing forward the
Girsanov-tilted path measure $P$ and pretrained path measure $Q$ along a measurable terminal state
evaluation $X_T : \Omega \to \mathbb{R}^d$, the data-processing inequality yields:
$$\mathrm{KL}\left(p^\theta(T, \cdot, c) \,\|\, p^{\theta_{\mathrm{pre}}}(T, \cdot, c)\right)
\le \int_\Omega \left(\int_0^T \frac{g(T - t)^2}{2}
\|\mu^\theta(t, X_t(\omega), c)
- \mu^{\theta_{\mathrm{pre}}}(t, X_t(\omega), c)\|^2\,\mathrm{d}t\right)
\mathrm{d}P(\omega).$$ -/
theorem toReal_klDiv_terminalMarginal_le_half_energy
    {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (g : ℝ → ℝ)
    (μ μPre : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (c : C)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (hXT_meas : Measurable (X T))
    (hkl_ne_top : InformationTheory.klDiv P Q ≠ ⊤)
    (hkl : (InformationTheory.klDiv P Q).toReal =
      ∫ ω, (∫ t in Set.Icc 0 T,
        (g (T - t)) ^ 2 / 2 * ‖μ t (X t ω) c - μPre t (X t ω) c‖ ^ 2) ∂P) :
    (InformationTheory.klDiv (P.map (X T)) (Q.map (X T))).toReal ≤
      ∫ ω, (∫ t in Set.Icc 0 T,
        (g (T - t)) ^ 2 / 2 * ‖μ t (X t ω) c - μPre t (X t ω) c‖ ^ 2) ∂P := by
  rw [← hkl]
  exact ENNReal.toReal_mono hkl_ne_top (InformationTheory.klDiv_map_le P Q hXT_meas)

/-- **Part (b) — Path-Integral Objective Lower-Bounds Terminal-Marginal KL Objective**:
for any penalty cost $\beta \ge 0$, maximizing the tractable path-integral regularized objective
$\eta^\theta$ (`ctrlPathObjective`) maximizes a lower bound on the terminal-marginal KL-regularized
objective `terminalKLObjective`:
$$\eta^\theta \le \mathbb{E}_{x \sim P.\mathrm{map}(X_T)}[\mathrm{RM}(c, x)]
- \beta\,\mathrm{KL}\left(P.\mathrm{map}(X_T) \,\|\, Q.\mathrm{map}(X_T)\right).$$ -/
theorem ctrlPathObjective_le_terminalKLObjective
    {Ω : Type*} [MeasurableSpace Ω]
    (RM : C → EuclideanSpace ℝ (Fin d) → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (g : ℝ → ℝ)
    (μ μPre : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (c : C)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hXT_meas : Measurable (X T))
    (hRM_meas : AEStronglyMeasurable (RM c) (P.map (X T)))
    (hkl_ne_top : InformationTheory.klDiv P Q ≠ ⊤)
    (hkl : (InformationTheory.klDiv P Q).toReal =
      ∫ ω, (∫ t in Set.Icc 0 T,
        (g (T - t)) ^ 2 / 2 * ‖μ t (X t ω) c - μPre t (X t ω) c‖ ^ 2) ∂P) :
    ctrlPathObjective RM β g μ μPre T c X P ≤
      terminalKLObjective RM β c (P.map (X T)) (Q.map (X T)) := by
  rw [ctrlPathObjective_eq_expectedReward_sub_klDiv_pathMeasure RM β g μ μPre T c X P Q hkl,
    terminalKLObjective_apply, integral_map hXT_meas.aemeasurable hRM_meas]
  have hle : (InformationTheory.klDiv (P.map (X T)) (Q.map (X T))).toReal ≤
      (InformationTheory.klDiv P Q).toReal :=
    ENNReal.toReal_mono hkl_ne_top (InformationTheory.klDiv_map_le P Q hXT_meas)
  have hmul : β * (InformationTheory.klDiv (P.map (X T)) (Q.map (X T))).toReal ≤
      β * (InformationTheory.klDiv P Q).toReal :=
    mul_le_mul_of_nonneg_left hle hβ
  linarith

/-! ### Part (c): Deterministic-Initialization Terminal Equality vs. Gaussian-Initialization Gap -/

private lemma toReal_klDiv_multivariateGaussian_smul_one
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) {a : ℝ} (ha : 0 < a) :
    (InformationTheory.klDiv
        (multivariateGaussian m₁ (a • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (multivariateGaussian m₂ (a • (1 : Matrix (Fin d) (Fin d) ℝ)))).toReal =
      ‖m₁ - m₂‖ ^ 2 / (2 * a) := by
  rw [InformationTheory.toReal_klDiv_multivariateGaussian_same_cov m₁ m₂
      (posDef_smul_one_matrix ha),
    inner_toEuclideanLin_sub_comm, inv_smul_one_matrix ha.ne',
    inner_toEuclideanLin_smul_one]
  ring

private lemma setIntegral_Icc_const_half_norm_sq
    {T : ℝ} (hT : 0 ≤ T) (u : EuclideanSpace ℝ (Fin d)) :
    (∫ _ in Set.Icc 0 T, ((1 : ℝ) ^ 2 / 2) * ‖u - (0 : EuclideanSpace ℝ (Fin d))‖ ^ 2) =
      T * ‖u‖ ^ 2 / 2 := by
  rw [setIntegral_const, Real.volume_real_Icc_of_le hT]
  simp only [sub_zero, smul_eq_mul]
  ring

/-- **Part (c.1) — Exact Terminal-Marginal KL Equality under Deterministic Initial State**:
for the reverse SDE with deterministic initial state $X_0 = x_0$, zero base drift $f = 0$, unit
diffusion $g \equiv 1$, zero reference score $\mu^{\theta_{\mathrm{pre}}} = 0$, and constant score
action $\mu^\theta \equiv u$ on $[0, T]$ ($T > 0$), the terminal distributions are
$p^\theta(T) = \mathcal{N}(x_0 + T u, T I_d)$ and
$p^{\theta_{\mathrm{pre}}}(T) = \mathcal{N}(x_0, T I_d)$,
and the terminal-marginal KL divergence equals the path-space quadratic score-difference integral:
$$\mathrm{KL}\left(\mathcal{N}(x_0 + T u, T I_d) \,\|\, \mathcal{N}(x_0, T I_d)\right)
= \frac{T \|u\|^2}{2} = \int_0^T \frac{1^2}{2} \|u - 0\|^2\,\mathrm{d}t.$$ -/
theorem toReal_klDiv_terminalMarginal_eq_of_const_drift_dirac_init
    {T : ℝ} (hT : 0 < T) (x₀ u : EuclideanSpace ℝ (Fin d)) :
    (InformationTheory.klDiv
        (multivariateGaussian (x₀ + T • u) (T • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (multivariateGaussian x₀ (T • (1 : Matrix (Fin d) (Fin d) ℝ)))).toReal =
      T * ‖u‖ ^ 2 / 2 ∧
    (InformationTheory.klDiv
        (multivariateGaussian (x₀ + T • u) (T • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (multivariateGaussian x₀ (T • (1 : Matrix (Fin d) (Fin d) ℝ)))).toReal =
      ∫ _ in Set.Icc 0 T, ((1 : ℝ) ^ 2 / 2) * ‖u - (0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
  have hkl :
      (InformationTheory.klDiv
          (multivariateGaussian (x₀ + T • u) (T • (1 : Matrix (Fin d) (Fin d) ℝ)))
          (multivariateGaussian x₀ (T • (1 : Matrix (Fin d) (Fin d) ℝ)))).toReal =
        T * ‖u‖ ^ 2 / 2 := by
    rw [toReal_klDiv_multivariateGaussian_smul_one (x₀ + T • u) x₀ hT, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_pos hT, mul_pow]
    have hT_ne : T ≠ 0 := hT.ne'
    field_simp [hT_ne]
  refine ⟨hkl, ?_⟩
  rw [hkl, setIntegral_Icc_const_half_norm_sq hT.le u]

/-- **Part (c.2) — Strict Inequality between Terminal-Marginal KL and Path-Space Energy under
Standard Gaussian Noise Initialization**:
when the reverse diffusion starts from the standard Gaussian prior
$X_0 \sim p_{\mathrm{noise}} = \mathcal{N}(0, I_d)$ with $f = 0$, $g \equiv 1$,
$\mu^{\theta_{\mathrm{pre}}} = 0$, and constant non-zero score action $\mu^\theta \equiv u \neq 0$
on $[0, T]$ ($T > 0$), the terminal marginal distributions are
$p^\theta(T) = \mathcal{N}(T u, (1 + T) I_d)$ and
$p^{\theta_{\mathrm{pre}}}(T) = \mathcal{N}(0, (1 + T) I_d)$, and the terminal-marginal KL
divergence satisfies the strict inequality:
$$\mathrm{KL}\left(\mathcal{N}(T u, (1 + T) I_d) \,\|\, \mathcal{N}(0, (1 + T) I_d)\right)
= \frac{T^2 \|u\|^2}{2(1 + T)} < \frac{T \|u\|^2}{2}
= \int_0^T \frac{1^2}{2} \|u - 0\|^2\,\mathrm{d}t.$$ -/
theorem toReal_klDiv_terminalMarginal_lt_half_energy_of_gaussian_init
    {T : ℝ} (hT : 0 < T) {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    (InformationTheory.klDiv
        (multivariateGaussian (T • u) ((1 + T) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (multivariateGaussian 0 ((1 + T) • (1 : Matrix (Fin d) (Fin d) ℝ)))).toReal =
      T ^ 2 * ‖u‖ ^ 2 / (2 * (1 + T)) ∧
    (∫ _ in Set.Icc 0 T, ((1 : ℝ) ^ 2 / 2) * ‖u - (0 : EuclideanSpace ℝ (Fin d))‖ ^ 2) =
      T * ‖u‖ ^ 2 / 2 ∧
    (InformationTheory.klDiv
        (multivariateGaussian (T • u) ((1 + T) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (multivariateGaussian 0 ((1 + T) • (1 : Matrix (Fin d) (Fin d) ℝ)))).toReal <
      ∫ _ in Set.Icc 0 T, ((1 : ℝ) ^ 2 / 2) * ‖u - (0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
  have h1T : 0 < 1 + T := by linarith
  have hkl :
      (InformationTheory.klDiv
          (multivariateGaussian (T • u) ((1 + T) • (1 : Matrix (Fin d) (Fin d) ℝ)))
          (multivariateGaussian 0 ((1 + T) • (1 : Matrix (Fin d) (Fin d) ℝ)))).toReal =
        T ^ 2 * ‖u‖ ^ 2 / (2 * (1 + T)) := by
    rw [toReal_klDiv_multivariateGaussian_smul_one (T • u) 0 h1T, sub_zero,
      norm_smul, Real.norm_eq_abs, abs_of_pos hT, mul_pow]
  have hint :
      (∫ _ in Set.Icc 0 T, ((1 : ℝ) ^ 2 / 2) * ‖u - (0 : EuclideanSpace ℝ (Fin d))‖ ^ 2) =
        T * ‖u‖ ^ 2 / 2 :=
    setIntegral_Icc_const_half_norm_sq hT.le u
  refine ⟨hkl, hint, ?_⟩
  rw [hkl, hint]
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hdiff :
      T * ‖u‖ ^ 2 / 2 - T ^ 2 * ‖u‖ ^ 2 / (2 * (1 + T)) =
        T * ‖u‖ ^ 2 / (2 * (1 + T)) := by
    have h1T_ne : 1 + T ≠ 0 := h1T.ne'
    field_simp [h1T_ne]
    ring
  have hpos : 0 < T * ‖u‖ ^ 2 / (2 * (1 + T)) := by positivity
  linarith

/-! ### Section 3.4: Value Network Design, Tweedie's Formula, and Trigonometric Schedules -/

/-- Tweedie denoised sample prediction
$\hat{x}_\theta(t, x, c) = \alpha_t^{-1}(\sigma_t^2 s_\theta(t, x, c) + x)$
from noise schedule parameters $\alpha_t, \sigma_t$ and score network $s_\theta$. -/
def denoisedSamplePredict
    (α_t σ_t : ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) : EuclideanSpace ℝ (Fin d) :=
  α_t⁻¹ • (σ_t ^ 2 • s t x c + x)

theorem denoisedSamplePredict_def
    (α_t σ_t : ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) :
    denoisedSamplePredict α_t σ_t s t x c = α_t⁻¹ • (σ_t ^ 2 • s t x c + x) := by rfl

@[simp, grind =]
theorem denoisedSamplePredict_apply
    (α_t σ_t : ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) :
    denoisedSamplePredict α_t σ_t s t x c = α_t⁻¹ • (σ_t ^ 2 • s t x c + x) := by rfl

/-- At the clean terminal boundary where $\alpha_T = 1$ and $\sigma_T = 0$, the denoised sample
prediction $\hat{x}_\theta(T, x, c)$ equals $x$. -/
theorem denoisedSamplePredict_zero_sigma
    (s : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) :
    denoisedSamplePredict 1 0 s t x c = x := by
  simp [denoisedSamplePredict]

/-- **Tweedie's Formula Identity**: when the score estimate satisfies the Gaussian posterior mean
relation $s_\theta(t, x, c) = \sigma_t^{-2}(\alpha_t m_{\mathrm{post}}(t, x, c) - x)$ with
$\alpha_t \neq 0$ and $\sigma_t \neq 0$, `denoisedSamplePredict` recovers the exact posterior mean
$m_{\mathrm{post}}(t, x, c) = \mathbb{E}[X_0 \mid X_t = x, c]$. -/
theorem tweedie_posterior_mean_eq_denoisedSamplePredict
    {α_t σ_t : ℝ} (hα : α_t ≠ 0) (hσ : σ_t ≠ 0)
    (s mPost : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C)
    (hs : s t x c = (σ_t ^ 2)⁻¹ • (α_t • mPost t x c - x)) :
    denoisedSamplePredict α_t σ_t s t x c = mPost t x c := by
  have hσ2 : σ_t ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  rw [denoisedSamplePredict_apply, hs, smul_inv_smul₀ hσ2, sub_add_cancel,
    inv_smul_smul₀ hα]

/-- Substituting the exact Stein score of the Gaussian forward transition density
$p_t(y \mid x_0) = \exp(-\|y - \alpha_t x_0\|^2 / (2\sigma_t^2))$ into `denoisedSamplePredict`
with $\alpha_t \neq 0$ and $\sigma_t \neq 0$ recovers the clean sample $x_0$. -/
theorem denoisedSamplePredict_steinScore_gaussianDensity
    {α_t σ_t : ℝ} (hα : α_t ≠ 0) (hσ : σ_t ≠ 0)
    (t : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) (c : C) :
    denoisedSamplePredict α_t σ_t
        (fun _ y _ ↦ steinScore (fun z ↦ Real.exp (-‖z - α_t • x₀‖ ^ 2 / (2 * σ_t ^ 2))) y)
        t x c =
      x₀ := by
  refine tweedie_posterior_mean_eq_denoisedSamplePredict hα hσ _ (fun _ _ _ ↦ x₀) t x c ?_
  rw [steinScore_gaussianDensity (α_t • x₀) hσ x, neg_smul, ← smul_neg, neg_sub]

/-- The reward mean predictor branch
$c_{\mathrm{skip}}(t) \cdot \mathrm{RM}(c, \hat{x}_\theta(t, x, c))$ of the value network
architecture. -/
def rewardMeanPredictor
    (cSkip : ℝ → ℝ)
    (RM : C → EuclideanSpace ℝ (Fin d) → ℝ)
    (xHat : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) : ℝ :=
  cSkip t * RM c (xHat t x c)

theorem rewardMeanPredictor_def
    (cSkip : ℝ → ℝ)
    (RM : C → EuclideanSpace ℝ (Fin d) → ℝ)
    (xHat : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) :
    rewardMeanPredictor cSkip RM xHat t x c = cSkip t * RM c (xHat t x c) := by rfl

@[simp, grind =]
theorem rewardMeanPredictor_apply
    (cSkip : ℝ → ℝ)
    (RM : C → EuclideanSpace ℝ (Fin d) → ℝ)
    (xHat : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) :
    rewardMeanPredictor cSkip RM xHat t x c = cSkip t * RM c (xHat t x c) := by rfl

/-- The residual corrector branch $c_{\mathrm{out}}(t) \cdot F_\phi(t, x, c)$ of the value network
architecture. -/
def residualCorrector
    (cOut : ℝ → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin d) → C → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) : ℝ :=
  cOut t * F t x c

theorem residualCorrector_def
    (cOut : ℝ → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin d) → C → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) :
    residualCorrector cOut F t x c = cOut t * F t x c := by rfl

@[simp, grind =]
theorem residualCorrector_apply
    (cOut : ℝ → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin d) → C → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) :
    residualCorrector cOut F t x c = cOut t * F t x c := by rfl

/-- The value network parametrization
$\mathcal{V}_\phi^\theta(t, x; c)
= c_{\mathrm{skip}}(t) \cdot \mathrm{RM}(c, \hat{x}_\theta(t, x, c))
+ c_{\mathrm{out}}(t) \cdot F_\phi(t, x, c)$ combining the reward mean predictor and residual
corrector branches. -/
def valueNetworkApprox
    (cSkip cOut : ℝ → ℝ)
    (RM : C → EuclideanSpace ℝ (Fin d) → ℝ)
    (xHat : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (F : ℝ → EuclideanSpace ℝ (Fin d) → C → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) : ℝ :=
  rewardMeanPredictor cSkip RM xHat t x c + residualCorrector cOut F t x c

theorem valueNetworkApprox_def
    (cSkip cOut : ℝ → ℝ)
    (RM : C → EuclideanSpace ℝ (Fin d) → ℝ)
    (xHat : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (F : ℝ → EuclideanSpace ℝ (Fin d) → C → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) :
    valueNetworkApprox cSkip cOut RM xHat F t x c =
      rewardMeanPredictor cSkip RM xHat t x c + residualCorrector cOut F t x c := by rfl

@[simp, grind =]
theorem valueNetworkApprox_apply
    (cSkip cOut : ℝ → ℝ)
    (RM : C → EuclideanSpace ℝ (Fin d) → ℝ)
    (xHat : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (F : ℝ → EuclideanSpace ℝ (Fin d) → C → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) :
    valueNetworkApprox cSkip cOut RM xHat F t x c =
      rewardMeanPredictor cSkip RM xHat t x c + residualCorrector cOut F t x c := by rfl

/-- Terminal boundary condition for the value network approximation: whenever
$c_{\mathrm{skip}}(T) = 1$, $c_{\mathrm{out}}(T) = 0$, and $\hat{x}_\theta(T, x, c) = x$, the value
network satisfies $\mathcal{V}_\phi^\theta(T, x; c) = \mathrm{RM}(c, x)$ for any residual network
$F_\phi$. -/
theorem valueNetworkApprox_terminal
    (cSkip cOut : ℝ → ℝ)
    (RM : C → EuclideanSpace ℝ (Fin d) → ℝ)
    (xHat : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (F : ℝ → EuclideanSpace ℝ (Fin d) → C → ℝ)
    (T : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C)
    (hSkip : cSkip T = 1) (hOut : cOut T = 0) (hxHat : xHat T x c = x) :
    valueNetworkApprox cSkip cOut RM xHat F T x c = RM c x := by
  simp [valueNetworkApprox, rewardMeanPredictor, residualCorrector, hSkip, hOut, hxHat]

/-- Trigonometric skip schedule $c_{\mathrm{skip}}(t) = \cos\left(\frac{\pi}{2T}(T - t)\right)$ in
reverse-SDE time $t \in [0, T]$ (satisfying $c_{\mathrm{skip}}(T) = 1$ at the clean terminal time
$t = T$ and $c_{\mathrm{skip}}(0) = 0$ at pure noise $t = 0$). -/
def trigSkipSchedule (T t : ℝ) : ℝ :=
  Real.cos (Real.pi / (2 * T) * (T - t))

theorem trigSkipSchedule_def (T t : ℝ) :
    trigSkipSchedule T t = Real.cos (Real.pi / (2 * T) * (T - t)) := by rfl

@[simp, grind =]
theorem trigSkipSchedule_apply (T t : ℝ) :
    trigSkipSchedule T t = Real.cos (Real.pi / (2 * T) * (T - t)) := by rfl

/-- Forward-diffusion time parametrization
$c_{\mathrm{skip}}^{\mathrm{fwd}}(\tau) = \cos\left(\frac{\pi}{2T}\tau\right)$ for
$\tau = T - t \in [0, T]$. -/
def trigSkipScheduleFwd (T τ : ℝ) : ℝ :=
  Real.cos (Real.pi / (2 * T) * τ)

theorem trigSkipScheduleFwd_def (T τ : ℝ) :
    trigSkipScheduleFwd T τ = Real.cos (Real.pi / (2 * T) * τ) := by rfl

@[simp, grind =]
theorem trigSkipScheduleFwd_apply (T τ : ℝ) :
    trigSkipScheduleFwd T τ = Real.cos (Real.pi / (2 * T) * τ) := by rfl

/-- Sine output schedule $c_{\mathrm{out}}(t) = \sin\left(\frac{\pi}{2T}(T - t)\right)$ in
reverse-SDE time $t \in [0, T]$ (satisfying $c_{\mathrm{out}}(T) = 0$ at the clean terminal time
$t = T$ and $c_{\mathrm{out}}(0) = 1$ at pure noise $t = 0$). -/
def trigOutSinSchedule (T t : ℝ) : ℝ :=
  Real.sin (Real.pi / (2 * T) * (T - t))

theorem trigOutSinSchedule_def (T t : ℝ) :
    trigOutSinSchedule T t = Real.sin (Real.pi / (2 * T) * (T - t)) := by rfl

@[simp, grind =]
theorem trigOutSinSchedule_apply (T t : ℝ) :
    trigOutSinSchedule T t = Real.sin (Real.pi / (2 * T) * (T - t)) := by rfl

/-- Forward-diffusion time parametrization
$c_{\mathrm{out}}^{\mathrm{fwd}}(\tau) = \sin\left(\frac{\pi}{2T}\tau\right)$ for
$\tau = T - t \in [0, T]$. -/
def trigOutSinScheduleFwd (T τ : ℝ) : ℝ :=
  Real.sin (Real.pi / (2 * T) * τ)

theorem trigOutSinScheduleFwd_def (T τ : ℝ) :
    trigOutSinScheduleFwd T τ = Real.sin (Real.pi / (2 * T) * τ) := by rfl

@[simp, grind =]
theorem trigOutSinScheduleFwd_apply (T τ : ℝ) :
    trigOutSinScheduleFwd T τ = Real.sin (Real.pi / (2 * T) * τ) := by rfl

/-- Complementary cosine output schedule
$c_{\mathrm{out}}(t) = 1 - \cos\left(\frac{\pi}{2T}(T - t)\right)$ compared in the value network
architecture ablation study. -/
def trigOutOneSubCosSchedule (T t : ℝ) : ℝ :=
  1 - Real.cos (Real.pi / (2 * T) * (T - t))

theorem trigOutOneSubCosSchedule_def (T t : ℝ) :
    trigOutOneSubCosSchedule T t = 1 - Real.cos (Real.pi / (2 * T) * (T - t)) := by rfl

@[simp, grind =]
theorem trigOutOneSubCosSchedule_apply (T t : ℝ) :
    trigOutOneSubCosSchedule T t = 1 - Real.cos (Real.pi / (2 * T) * (T - t)) := by rfl

/-- At the terminal reverse time $t = T$, `trigSkipSchedule T T = 1`. -/
theorem trigSkipSchedule_terminal (T : ℝ) : trigSkipSchedule T T = 1 := by
  simp [trigSkipSchedule]

/-- At initial reverse time $t = 0$ (for $T \neq 0$), `trigSkipSchedule T 0 = 0`. -/
theorem trigSkipSchedule_zero {T : ℝ} (hT : T ≠ 0) : trigSkipSchedule T 0 = 0 := by
  have harg : Real.pi / (2 * T) * T = Real.pi / 2 := by field_simp [hT]
  rw [trigSkipSchedule_apply, sub_zero, harg, Real.cos_pi_div_two]

/-- At clean forward time $\tau = 0$, `trigSkipScheduleFwd T 0 = 1`. -/
theorem trigSkipScheduleFwd_zero (T : ℝ) : trigSkipScheduleFwd T 0 = 1 := by
  simp [trigSkipScheduleFwd]

/-- At the terminal reverse time $t = T$, `trigOutSinSchedule T T = 0`. -/
theorem trigOutSinSchedule_terminal (T : ℝ) : trigOutSinSchedule T T = 0 := by
  simp [trigOutSinSchedule]

/-- At initial reverse time $t = 0$ (for $T \neq 0$), `trigOutSinSchedule T 0 = 1`. -/
theorem trigOutSinSchedule_zero {T : ℝ} (hT : T ≠ 0) : trigOutSinSchedule T 0 = 1 := by
  have harg : Real.pi / (2 * T) * T = Real.pi / 2 := by field_simp [hT]
  rw [trigOutSinSchedule_apply, sub_zero, harg, Real.sin_pi_div_two]

/-- At clean forward time $\tau = 0$, `trigOutSinScheduleFwd T 0 = 0`. -/
theorem trigOutSinScheduleFwd_zero (T : ℝ) : trigOutSinScheduleFwd T 0 = 0 := by
  simp [trigOutSinScheduleFwd]

/-- At the terminal reverse time $t = T$, `trigOutOneSubCosSchedule T T = 0`. -/
theorem trigOutOneSubCosSchedule_terminal (T : ℝ) : trigOutOneSubCosSchedule T T = 0 := by
  simp [trigOutOneSubCosSchedule]

/-- At initial reverse time $t = 0$ (for $T \neq 0$), `trigOutOneSubCosSchedule T 0 = 1`. -/
theorem trigOutOneSubCosSchedule_zero {T : ℝ} (hT : T ≠ 0) :
    trigOutOneSubCosSchedule T 0 = 1 := by
  have harg : Real.pi / (2 * T) * T = Real.pi / 2 := by field_simp [hT]
  rw [trigOutOneSubCosSchedule_apply, sub_zero, harg, Real.cos_pi_div_two, sub_zero]

/-- Unit-energy trigonometric identity
$c_{\mathrm{skip}}(t)^2 + c_{\mathrm{out}}(t)^2 = 1$ for `trigSkipSchedule` and
`trigOutSinSchedule`. -/
theorem sq_trigSkipSchedule_add_sq_trigOutSinSchedule (T t : ℝ) :
    (trigSkipSchedule T t) ^ 2 + (trigOutSinSchedule T t) ^ 2 = 1 := by
  simp [trigSkipSchedule, trigOutSinSchedule, Real.cos_sq_add_sin_sq]

/-- Unit-energy trigonometric identity for the forward-time schedules `trigSkipScheduleFwd` and
`trigOutSinScheduleFwd`. -/
theorem sq_trigSkipScheduleFwd_add_sq_trigOutSinScheduleFwd (T τ : ℝ) :
    (trigSkipScheduleFwd T τ) ^ 2 + (trigOutSinScheduleFwd T τ) ^ 2 = 1 := by
  simp [trigSkipScheduleFwd, trigOutSinScheduleFwd, Real.cos_sq_add_sin_sq]

/-- With the cosine/sine schedule pair `(trigSkipSchedule T, trigOutSinSchedule T)` and clean
terminal denoised prediction $\hat{x}_\theta(T, x, c) = x$, the value network approximation
satisfies the exact terminal boundary condition
$\mathcal{V}_\phi^\theta(T, x; c) = \mathrm{RM}(c, x)$. -/
theorem valueNetworkApprox_trigSchedule_terminal
    (RM : C → EuclideanSpace ℝ (Fin d) → ℝ)
    (xHat : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (F : ℝ → EuclideanSpace ℝ (Fin d) → C → ℝ)
    (T : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C)
    (hxHat : xHat T x c = x) :
    valueNetworkApprox (trigSkipSchedule T) (trigOutSinSchedule T) RM xHat F T x c =
      RM c x :=
  valueNetworkApprox_terminal (trigSkipSchedule T) (trigOutSinSchedule T) RM xHat F T x c
    (trigSkipSchedule_terminal T) (trigOutSinSchedule_terminal T) hxHat

/-- With the cosine/one-minus-cosine schedule pair
`(trigSkipSchedule T, trigOutOneSubCosSchedule T)` and clean terminal denoised prediction
$\hat{x}_\theta(T, x, c) = x$, the value network approximation also satisfies the terminal boundary
condition $\mathcal{V}_\phi^\theta(T, x; c) = \mathrm{RM}(c, x)$. -/
theorem valueNetworkApprox_trigOneSubCosSchedule_terminal
    (RM : C → EuclideanSpace ℝ (Fin d) → ℝ)
    (xHat : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (F : ℝ → EuclideanSpace ℝ (Fin d) → C → ℝ)
    (T : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C)
    (hxHat : xHat T x c = x) :
    valueNetworkApprox (trigSkipSchedule T) (trigOutOneSubCosSchedule T) RM xHat F T x c =
      RM c x :=
  valueNetworkApprox_terminal (trigSkipSchedule T) (trigOutOneSubCosSchedule T) RM xHat F T x c
    (trigSkipSchedule_terminal T) (trigOutOneSubCosSchedule_terminal T) hxHat

end Papers.arxiv_2502_01819
