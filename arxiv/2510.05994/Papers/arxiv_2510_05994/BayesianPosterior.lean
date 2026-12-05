module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiliang Deng, Zhiyuan Wang, Xiaomei Yang,
   Xiaofei Guan, "A novel viewpoint for Bayesian inversion based on the Poisson point process",
   arXiv:2510.05994, https://arxiv.org/abs/2510.05994. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_05994/README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import PaperLib.Statistics.Bayesian.StuartWellPosedness
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Bayesian Inverse Problem Posteriors, Stuart Convergence, and PPP Intensity Stability

Formalization of the Bayesian inverse problem posterior framework and convergence theory from
Section 3 of Deng, Wang, Yang, and Guan (*A novel viewpoint for Bayesian inversion based on the
Poisson point process*, `arXiv:2510.05994`, `Poisson_v1.tex`, lines 333–452).

## Main declarations

* `Papers.arxiv_2510_05994.operatorMisfitPotential`: negative log-likelihood potential
  $\Phi(\theta; u) = \|\Sigma^{-1/2}(G(\theta) - u)\|_Y^2$ for forward operator $G$ and inverse
  square-root covariance $\Sigma^{-1/2}$.
* `Papers.arxiv_2510_05994.bayesianPartition`,
  `Papers.arxiv_2510_05994.bayesianPosterior`,
  `Papers.arxiv_2510_05994.approxBayesianPosterior`,
  `Papers.arxiv_2510_05994.rnDeriv_bayesianPosterior`,
  `Papers.arxiv_2510_05994.rnDeriv_approxBayesianPosterior`: exact and discretized Gibbs
  posterior measures relative to a prior $\mu_{\mathrm{pr}}$ and their Radon–Nikodym derivatives.
* `Papers.arxiv_2510_05994.HasSubquadGrowthAndLocalBound`,
  `Papers.arxiv_2510_05994.HasUniformSubquadGrowthAndLocalBound`,
  `Papers.arxiv_2510_05994.IsUniformPotentialApprox`,
  `Papers.arxiv_2510_05994.IsPotentialApproxAt`,
  `Papers.arxiv_2510_05994.IsUniformPotentialApprox.isPotentialApproxAt`,
  `Papers.arxiv_2510_05994.IsPotentialApproxAt.nonneg`,
  `Papers.arxiv_2510_05994.IsStuartPotential.hasSubquadGrowthAndLocalBound`: sub-quadratic lower
  growth, local boundedness, and uniform and fixed-observation potential approximation rate
  $\psi(N)$.
* `Papers.arxiv_2510_05994.paperHellingerDist`,
  `Papers.arxiv_2510_05994.paperTvDist`,
  `Papers.arxiv_2510_05994.paperHellingerDist_eq_inv_sqrt_two_mul_hellingerDist`,
  `Papers.arxiv_2510_05994.paperTvDist_eq_half_tvDist`,
  `Papers.arxiv_2510_05994.paperHellingerDist_eq_integral_rnDeriv`,
  `Papers.arxiv_2510_05994.paperTvDist_eq_integral_rnDeriv`,
  `Papers.arxiv_2510_05994.paperTvDist_le_sqrt_two_mul_paperHellingerDist`: normalized Hellinger
  and total variation metrics, Radon–Nikodym integral representations, and Le Cam comparison.
* `Papers.arxiv_2510_05994.stuart_hellinger_and_tv_convergence`,
  `Papers.arxiv_2510_05994.stuart_hellinger_and_tv_convergence_of_isGaussian`: quantitative
  Hellinger and total variation convergence of $\tilde{\mu}^u_N$ to $\mu^u$ under Fernique-type
  quadratic exponential prior integrability and Gaussian priors.
* `Papers.arxiv_2510_05994.posteriorPPPIntensity`,
  `Papers.arxiv_2510_05994.paperTvDist_posteriorIntensity_le`,
  `Papers.arxiv_2510_05994.tendsto_paperTvDist_posteriorIntensity`: intensity measure
  $\Lambda = \gamma \mu^u$ of the associated Poisson point process and total variation stability.

## Source correspondence

* `Poisson_v1.tex` (`arXiv:2510.05994v1`):
  Section 3, equations (3)–(8), Assumption 1, and Theorem 3.1.

## Formalization Notes

* **Theorem 3.1 (`\label{thmStuart2010}`, lines 382–395)**: the theorem statement in
  `Poisson_v1.tex` assumes only $\mu_{\mathrm{pr}}(\mathbb{X}) = 1$ without requiring quadratic
  exponential integrability $\exists c > 0,\, \int_{\mathbb{X}} \exp(c\|\theta\|_{\mathbb{X}}^2)
  \,\mathrm{d}\mu_{\mathrm{pr}}(\theta) < \infty$ (Fernique's theorem for Gaussian priors).
  Without quadratic exponential tail decay on $\mu_{\mathrm{pr}}$, the sub-quadratic lower bound
  $\Phi(\theta; u) \ge M - \epsilon \|\theta\|^2$ fails to guarantee integrability of
  $\exp(-\Phi(\theta; u))$. Here we include explicit Fernique integrability alongside the
  standard tacit Borel measurability of $\Phi(\cdot; u)$ and $\tilde{\Phi}_N(\cdot; u)$, while
  $0 \le \psi(N)$ is derived directly from the fixed-observation approximation bound
  `IsPotentialApproxAt`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_05994

/-! ### Forward operator misfit potential and Bayesian posterior measures -/

section PotentialAndPosterior

/-- The negative log-likelihood potential
$\Phi(\theta; u) = \|\Sigma^{-1/2}(G(\theta) - u)\|_Y^2$ induced by a forward map
$G : X \to Y$ and a bounded linear inverse square-root covariance operator
$\Sigma^{-1/2} : Y \to_L Y$. -/
noncomputable def operatorMisfitPotential {X Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (G : X → Y) (invSqrtCov : Y →L[ℝ] Y) (θ : X) (u : Y) : ℝ :=
  ‖invSqrtCov (G θ - u)‖ ^ 2

/-- Unfolding equation for `operatorMisfitPotential`. -/
theorem operatorMisfitPotential_def {X Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (G : X → Y) (invSqrtCov : Y →L[ℝ] Y) :
    operatorMisfitPotential G invSqrtCov = fun θ u ↦ ‖invSqrtCov (G θ - u)‖ ^ 2 := by rfl

/-- Pointwise evaluation of `operatorMisfitPotential`. -/
@[simp, grind =]
theorem operatorMisfitPotential_apply {X Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (G : X → Y) (invSqrtCov : Y →L[ℝ] Y) (θ : X) (u : Y) :
    operatorMisfitPotential G invSqrtCov θ u = ‖invSqrtCov (G θ - u)‖ ^ 2 := by rfl

/-- Nonnegativity of `operatorMisfitPotential`. -/
theorem operatorMisfitPotential_nonneg {X Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (G : X → Y) (invSqrtCov : Y →L[ℝ] Y) (θ : X) (u : Y) :
    0 ≤ operatorMisfitPotential G invSqrtCov θ u :=
  sq_nonneg _

/-- Measurability of `θ ↦ operatorMisfitPotential G invSqrtCov θ u` when `G` is measurable. -/
theorem measurable_operatorMisfitPotential {X Y : Type*}
    [MeasurableSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {G : X → Y} (hG : Measurable G) (invSqrtCov : Y →L[ℝ] Y) (u : Y) :
    Measurable (fun θ ↦ operatorMisfitPotential G invSqrtCov θ u) := by
  simp only [operatorMisfitPotential_apply]
  have hcont : Continuous (fun y : Y ↦ invSqrtCov (y - u)) :=
    invSqrtCov.continuous.comp (continuous_id.sub continuous_const)
  exact ((hcont.measurable.comp hG).norm).pow_const 2

/-- The normalizing constant
$Z(u) = \int_X \exp(-\Phi(\theta; u)) \, \mathrm{d}\mu_{\mathrm{pr}}(\theta)$ of the Bayesian
posterior for prior $\mu_{\mathrm{pr}}$, potential $\Phi$, and observation $u$. -/
noncomputable def bayesianPartition {X Y : Type*} [MeasurableSpace X]
    (μ_pr : Measure X) (Φ : X → Y → ℝ) (u : Y) : ℝ :=
  gibbsPartition μ_pr (fun θ ↦ Φ θ u)

/-- Unfolding equation for `bayesianPartition`. -/
theorem bayesianPartition_def {X Y : Type*} [MeasurableSpace X]
    (μ_pr : Measure X) (Φ : X → Y → ℝ) (u : Y) :
    bayesianPartition μ_pr Φ u = gibbsPartition μ_pr (fun θ ↦ Φ θ u) := by rfl

/-- Integral formula $Z(u) = \int_X \exp(-\Phi(\theta; u)) \, \mathrm{d}\mu_{\mathrm{pr}}(\theta)$
for `bayesianPartition`. -/
theorem bayesianPartition_eq_integral {X Y : Type*} [MeasurableSpace X]
    (μ_pr : Measure X) (Φ : X → Y → ℝ) (u : Y) :
    bayesianPartition μ_pr Φ u = ∫ θ, Real.exp (-Φ θ u) ∂μ_pr := by
  rw [bayesianPartition_def, gibbsPartition_eq_integral]

/-- The Bayesian posterior measure $\mu^u$ with density
$Z(u)^{-1} \exp(-\Phi(\theta; u))$ relative to the prior $\mu_{\mathrm{pr}}$. -/
noncomputable def bayesianPosterior {X Y : Type*} [MeasurableSpace X]
    (μ_pr : Measure X) (Φ : X → Y → ℝ) (u : Y) : Measure X :=
  gibbsPosterior μ_pr (fun θ ↦ Φ θ u)

/-- Unfolding equation for `bayesianPosterior`. -/
theorem bayesianPosterior_def {X Y : Type*} [MeasurableSpace X]
    (μ_pr : Measure X) (Φ : X → Y → ℝ) (u : Y) :
    bayesianPosterior μ_pr Φ u = gibbsPosterior μ_pr (fun θ ↦ Φ θ u) := by rfl

/-- The $N$-th approximate Bayesian posterior measure $\tilde{\mu}^u_N$ with density
$(\tilde{Z}^N(u))^{-1} \exp(-\tilde{\Phi}_N(\theta; u))$ relative to the prior
$\mu_{\mathrm{pr}}$. -/
noncomputable def approxBayesianPosterior {X Y : Type*} [MeasurableSpace X]
    (μ_pr : Measure X) (Φ_tilde : ℕ → X → Y → ℝ) (N : ℕ) (u : Y) : Measure X :=
  gibbsPosterior μ_pr (fun θ ↦ Φ_tilde N θ u)

/-- Unfolding equation for `approxBayesianPosterior`. -/
theorem approxBayesianPosterior_def {X Y : Type*} [MeasurableSpace X]
    (μ_pr : Measure X) (Φ_tilde : ℕ → X → Y → ℝ) (N : ℕ) (u : Y) :
    approxBayesianPosterior μ_pr Φ_tilde N u = gibbsPosterior μ_pr (fun θ ↦ Φ_tilde N θ u) := by
  rfl

/-- Characterization of `approxBayesianPosterior` as `bayesianPosterior` for the $N$-th
approximate potential $\tilde{\Phi}_N$. -/
theorem approxBayesianPosterior_eq_bayesianPosterior {X Y : Type*} [MeasurableSpace X]
    (μ_pr : Measure X) (Φ_tilde : ℕ → X → Y → ℝ) (N : ℕ) (u : Y) :
    approxBayesianPosterior μ_pr Φ_tilde N u = bayesianPosterior μ_pr (Φ_tilde N) u := by rfl

/-- Absolute continuity $\mu^u \ll \mu_{\mathrm{pr}}$ of `bayesianPosterior` with respect to
the prior $\mu_{\mathrm{pr}}$. -/
theorem bayesianPosterior_absolutelyContinuous {X Y : Type*} [MeasurableSpace X]
    (μ_pr : Measure X) (Φ : X → Y → ℝ) (u : Y) :
    bayesianPosterior μ_pr Φ u ≪ μ_pr :=
  gibbsPosterior_absolutelyContinuous μ_pr (fun θ ↦ Φ θ u)

/-- Absolute continuity $\tilde{\mu}^u_N \ll \mu_{\mathrm{pr}}$ of `approxBayesianPosterior` with
respect to the prior $\mu_{\mathrm{pr}}$. -/
theorem approxBayesianPosterior_absolutelyContinuous {X Y : Type*} [MeasurableSpace X]
    (μ_pr : Measure X) (Φ_tilde : ℕ → X → Y → ℝ) (N : ℕ) (u : Y) :
    approxBayesianPosterior μ_pr Φ_tilde N u ≪ μ_pr :=
  gibbsPosterior_absolutelyContinuous μ_pr (fun θ ↦ Φ_tilde N θ u)

/-- Radon–Nikodym derivative $\frac{\mathrm{d}\mu^u}{\mathrm{d}\mu_{\mathrm{pr}}}(\theta) =
Z(u)^{-1} \exp(-\Phi(\theta; u))$ $\mu_{\mathrm{pr}}$-almost everywhere when
$\theta \mapsto \Phi(\theta; u)$ is measurable and $\mu_{\mathrm{pr}}$ is $\sigma$-finite. -/
theorem rnDeriv_bayesianPosterior {X Y : Type*} [MeasurableSpace X]
    {μ_pr : Measure X} [SigmaFinite μ_pr] {Φ : X → Y → ℝ} {u : Y}
    (hΦ : Measurable (fun θ ↦ Φ θ u)) :
    (bayesianPosterior μ_pr Φ u).rnDeriv μ_pr =ᵐ[μ_pr]
      fun θ ↦ ENNReal.ofReal ((bayesianPartition μ_pr Φ u)⁻¹ * Real.exp (-Φ θ u)) := by
  have hmeas : Measurable (fun θ ↦
      ENNReal.ofReal ((bayesianPartition μ_pr Φ u)⁻¹ * Real.exp (-Φ θ u))) :=
    (measurable_const.mul (Real.measurable_exp.comp hΦ.neg)).ennreal_ofReal
  have hpost : bayesianPosterior μ_pr Φ u =
      μ_pr.withDensity (fun θ ↦
        ENNReal.ofReal ((bayesianPartition μ_pr Φ u)⁻¹ * Real.exp (-Φ θ u))) := by
    rw [bayesianPosterior_def, gibbsPosterior_def, weightedGibbsPosterior_def]
    congr 1; ext θ
    simp only [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul,
      bayesianPartition_def, gibbsPartition_def]
  rw [hpost]
  exact Measure.rnDeriv_withDensity μ_pr hmeas

/-- Radon–Nikodym derivative
$\frac{\mathrm{d}\tilde{\mu}^u_N}{\mathrm{d}\mu_{\mathrm{pr}}}(\theta) =
(\tilde{Z}^N(u))^{-1} \exp(-\tilde{\Phi}_N(\theta; u))$ $\mu_{\mathrm{pr}}$-almost everywhere
when $\theta \mapsto \tilde{\Phi}_N(\theta; u)$ is measurable and $\mu_{\mathrm{pr}}$ is
$\sigma$-finite. -/
theorem rnDeriv_approxBayesianPosterior {X Y : Type*} [MeasurableSpace X]
    {μ_pr : Measure X} [SigmaFinite μ_pr] {Φ_tilde : ℕ → X → Y → ℝ} {N : ℕ} {u : Y}
    (hΦ : Measurable (fun θ ↦ Φ_tilde N θ u)) :
    (approxBayesianPosterior μ_pr Φ_tilde N u).rnDeriv μ_pr =ᵐ[μ_pr]
      fun θ ↦ ENNReal.ofReal
        ((bayesianPartition μ_pr (Φ_tilde N) u)⁻¹ * Real.exp (-Φ_tilde N θ u)) :=
  rnDeriv_bayesianPosterior hΦ

end PotentialAndPosterior

/-! ### Sub-quadratic growth, local boundedness, and uniform potential approximation -/

section PotentialAssumptions

/-- Sub-quadratic lower growth in $\theta$ and local boundedness on bounded balls for a
likelihood potential $\Phi : X \to Y \to \mathbb{R}$. -/
def HasSubquadGrowthAndLocalBound {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (Φ : X → Y → ℝ) : Prop :=
  (∀ ε > 0, ∀ r > 0, ∃ M : ℝ, ∀ θ : X, ∀ u : Y, ‖u‖ < r → M - ε * ‖θ‖ ^ 2 ≤ Φ θ u) ∧
  (∀ r > 0, ∃ K > 0, ∀ θ : X, ∀ u : Y, ‖θ‖ < r → ‖u‖ < r → Φ θ u ≤ K)

/-- Unfolding equation for `HasSubquadGrowthAndLocalBound`. -/
theorem hasSubquadGrowthAndLocalBound_def {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] (Φ : X → Y → ℝ) :
    HasSubquadGrowthAndLocalBound Φ =
      ((∀ ε > 0, ∀ r > 0, ∃ M : ℝ, ∀ θ : X, ∀ u : Y, ‖u‖ < r → M - ε * ‖θ‖ ^ 2 ≤ Φ θ u) ∧
      (∀ r > 0, ∃ K > 0, ∀ θ : X, ∀ u : Y, ‖θ‖ < r → ‖u‖ < r → Φ θ u ≤ K)) := by rfl

/-- Characterization of `HasSubquadGrowthAndLocalBound` by its lower growth and local upper
bound conditions. -/
@[simp, grind =]
theorem hasSubquadGrowthAndLocalBound_iff {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {Φ : X → Y → ℝ} :
    HasSubquadGrowthAndLocalBound Φ ↔
      (∀ ε > 0, ∀ r > 0, ∃ M : ℝ, ∀ θ : X, ∀ u : Y, ‖u‖ < r → M - ε * ‖θ‖ ^ 2 ≤ Φ θ u) ∧
      (∀ r > 0, ∃ K > 0, ∀ θ : X, ∀ u : Y, ‖θ‖ < r → ‖u‖ < r → Φ θ u ≤ K) := by rfl

/-- Every `ProbabilityTheory.IsStuartPotential` satisfies `HasSubquadGrowthAndLocalBound`. -/
theorem IsStuartPotential.hasSubquadGrowthAndLocalBound {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {Φ : X → Y → ℝ}
    (hΦ : IsStuartPotential Φ) : HasSubquadGrowthAndLocalBound Φ :=
  ⟨fun _ hε _ hr ↦ hΦ.lower_bound hε hr, fun _ hr ↦ hΦ.upper_bound hr⟩

/-- Constructor for `HasSubquadGrowthAndLocalBound` when the potential is globally nonnegative. -/
theorem hasSubquadGrowthAndLocalBound_of_nonneg {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {Φ : X → Y → ℝ}
    (h_nonneg : ∀ θ : X, ∀ u : Y, 0 ≤ Φ θ u)
    (h_upper : ∀ r > 0, ∃ K > 0, ∀ θ : X, ∀ u : Y, ‖θ‖ < r → ‖u‖ < r → Φ θ u ≤ K) :
    HasSubquadGrowthAndLocalBound Φ :=
  ⟨fun ε _ _ _ ↦ ⟨0, fun θ u _ ↦ by
    have : 0 ≤ ε * ‖θ‖ ^ 2 := by positivity
    linarith [h_nonneg θ u]⟩, h_upper⟩

/-- Uniform-in-$N$ sub-quadratic lower growth and local boundedness on bounded balls for a
sequence of approximate potentials $\tilde{\Phi}_N : X \to Y \to \mathbb{R}$. -/
def HasUniformSubquadGrowthAndLocalBound {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] (Φ_tilde : ℕ → X → Y → ℝ) : Prop :=
  (∀ ε > 0, ∀ r > 0, ∃ M : ℝ, ∀ N : ℕ, ∀ θ : X, ∀ u : Y,
    ‖u‖ < r → M - ε * ‖θ‖ ^ 2 ≤ Φ_tilde N θ u) ∧
  (∀ r > 0, ∃ K > 0, ∀ N : ℕ, ∀ θ : X, ∀ u : Y,
    ‖θ‖ < r → ‖u‖ < r → Φ_tilde N θ u ≤ K)

/-- Unfolding equation for `HasUniformSubquadGrowthAndLocalBound`. -/
theorem hasUniformSubquadGrowthAndLocalBound_def {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] (Φ_tilde : ℕ → X → Y → ℝ) :
    HasUniformSubquadGrowthAndLocalBound Φ_tilde =
      ((∀ ε > 0, ∀ r > 0, ∃ M : ℝ, ∀ N : ℕ, ∀ θ : X, ∀ u : Y,
        ‖u‖ < r → M - ε * ‖θ‖ ^ 2 ≤ Φ_tilde N θ u) ∧
      (∀ r > 0, ∃ K > 0, ∀ N : ℕ, ∀ θ : X, ∀ u : Y,
        ‖θ‖ < r → ‖u‖ < r → Φ_tilde N θ u ≤ K)) := by rfl

/-- Characterization of `HasUniformSubquadGrowthAndLocalBound`. -/
@[simp, grind =]
theorem hasUniformSubquadGrowthAndLocalBound_iff {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {Φ_tilde : ℕ → X → Y → ℝ} :
    HasUniformSubquadGrowthAndLocalBound Φ_tilde ↔
      (∀ ε > 0, ∀ r > 0, ∃ M : ℝ, ∀ N : ℕ, ∀ θ : X, ∀ u : Y,
        ‖u‖ < r → M - ε * ‖θ‖ ^ 2 ≤ Φ_tilde N θ u) ∧
      (∀ r > 0, ∃ K > 0, ∀ N : ℕ, ∀ θ : X, ∀ u : Y,
        ‖θ‖ < r → ‖u‖ < r → Φ_tilde N θ u ≤ K) := by rfl

/-- Specializing `HasUniformSubquadGrowthAndLocalBound` to a fixed index $N$. -/
theorem HasUniformSubquadGrowthAndLocalBound.hasSubquadGrowthAndLocalBound {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {Φ_tilde : ℕ → X → Y → ℝ}
    (hΦ : HasUniformSubquadGrowthAndLocalBound Φ_tilde) (N : ℕ) :
    HasSubquadGrowthAndLocalBound (Φ_tilde N) :=
  ⟨fun ε hε r hr ↦ let ⟨M, hM⟩ := hΦ.1 ε hε r hr; ⟨M, fun θ u hu ↦ hM N θ u hu⟩,
   fun r hr ↦ let ⟨K, hKpos, hK⟩ := hΦ.2 r hr; ⟨K, hKpos, fun θ u hθ hu ↦ hK N θ u hθ hu⟩⟩

/-- Exponential-quadratic potential approximation bound
$|\Phi(\theta; u) - \tilde{\Phi}_N(\theta; u)| \le K \exp(\epsilon \|\theta\|_X^2) \psi(N)$
with rate $\psi(N)$, locally uniform on bounded data balls $\|u\|_Y < r$. -/
def IsUniformPotentialApprox {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (Φ : X → Y → ℝ) (Φ_tilde : ℕ → X → Y → ℝ) (ψ : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∀ r > 0, ∃ K > 0, ∀ N : ℕ, ∀ θ : X, ∀ u : Y, ‖u‖ < r →
    |Φ θ u - Φ_tilde N θ u| ≤ K * Real.exp (ε * ‖θ‖ ^ 2) * ψ N

/-- Unfolding equation for `IsUniformPotentialApprox`. -/
theorem isUniformPotentialApprox_def {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (Φ : X → Y → ℝ) (Φ_tilde : ℕ → X → Y → ℝ) (ψ : ℕ → ℝ) :
    IsUniformPotentialApprox Φ Φ_tilde ψ =
      (∀ ε > 0, ∀ r > 0, ∃ K > 0, ∀ N : ℕ, ∀ θ : X, ∀ u : Y, ‖u‖ < r →
        |Φ θ u - Φ_tilde N θ u| ≤ K * Real.exp (ε * ‖θ‖ ^ 2) * ψ N) := by rfl

/-- Characterization of `IsUniformPotentialApprox`. -/
@[simp, grind =]
theorem isUniformPotentialApprox_iff {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {Φ : X → Y → ℝ} {Φ_tilde : ℕ → X → Y → ℝ} {ψ : ℕ → ℝ} :
    IsUniformPotentialApprox Φ Φ_tilde ψ ↔
      ∀ ε > 0, ∀ r > 0, ∃ K > 0, ∀ N : ℕ, ∀ θ : X, ∀ u : Y, ‖u‖ < r →
        |Φ θ u - Φ_tilde N θ u| ≤ K * Real.exp (ε * ‖θ‖ ^ 2) * ψ N := by rfl

/-- Fixed-observation exponential-quadratic potential approximation bound
$|\Phi(\theta; u) - \tilde{\Phi}_N(\theta; u)| \le K \exp(\epsilon \|\theta\|_X^2) \psi(N)$
with rate $\psi(N)$ at a fixed observation $u \in Y$. -/
def IsPotentialApproxAt {X Y : Type*} [NormedAddCommGroup X]
    (Φ : X → Y → ℝ) (Φ_tilde : ℕ → X → Y → ℝ) (ψ : ℕ → ℝ) (u : Y) : Prop :=
  ∀ ε > 0, ∃ K > 0, ∀ N : ℕ, ∀ θ : X,
    |Φ θ u - Φ_tilde N θ u| ≤ K * Real.exp (ε * ‖θ‖ ^ 2) * ψ N

/-- Unfolding equation for `IsPotentialApproxAt`. -/
theorem isPotentialApproxAt_def {X Y : Type*} [NormedAddCommGroup X]
    (Φ : X → Y → ℝ) (Φ_tilde : ℕ → X → Y → ℝ) (ψ : ℕ → ℝ) (u : Y) :
    IsPotentialApproxAt Φ Φ_tilde ψ u =
      (∀ ε > 0, ∃ K > 0, ∀ N : ℕ, ∀ θ : X,
        |Φ θ u - Φ_tilde N θ u| ≤ K * Real.exp (ε * ‖θ‖ ^ 2) * ψ N) := by rfl

/-- Characterization of `IsPotentialApproxAt`. -/
@[simp, grind =]
theorem isPotentialApproxAt_iff {X Y : Type*} [NormedAddCommGroup X]
    {Φ : X → Y → ℝ} {Φ_tilde : ℕ → X → Y → ℝ} {ψ : ℕ → ℝ} {u : Y} :
    IsPotentialApproxAt Φ Φ_tilde ψ u ↔
      ∀ ε > 0, ∃ K > 0, ∀ N : ℕ, ∀ θ : X,
        |Φ θ u - Φ_tilde N θ u| ≤ K * Real.exp (ε * ‖θ‖ ^ 2) * ψ N := by rfl

/-- Specializing `IsUniformPotentialApprox` to a fixed observation $u \in Y$. -/
theorem IsUniformPotentialApprox.isPotentialApproxAt {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {Φ : X → Y → ℝ} {Φ_tilde : ℕ → X → Y → ℝ} {ψ : ℕ → ℝ}
    (happrox : IsUniformPotentialApprox Φ Φ_tilde ψ) (u : Y) :
    IsPotentialApproxAt Φ Φ_tilde ψ u := by
  intro ε hε
  obtain ⟨K, hKpos, hK⟩ := happrox ε hε (‖u‖ + 1) (by positivity)
  exact ⟨K, hKpos, fun N θ ↦ hK N θ u (lt_add_one ‖u‖)⟩

/-- Nonnegativity $0 \le \psi(N)$ of the approximation rate follows automatically from
`IsPotentialApproxAt` by evaluating at $\theta = 0$. -/
theorem IsPotentialApproxAt.nonneg {X Y : Type*} [NormedAddCommGroup X]
    {Φ : X → Y → ℝ} {Φ_tilde : ℕ → X → Y → ℝ} {ψ : ℕ → ℝ} {u : Y}
    (happrox : IsPotentialApproxAt Φ Φ_tilde ψ u) (N : ℕ) :
    0 ≤ ψ N := by
  obtain ⟨K, hKpos, hK⟩ := happrox 1 zero_lt_one
  have h0 := hK N 0
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero, mul_one] at h0
  exact nonneg_of_mul_nonneg_right (le_trans (abs_nonneg _) h0) hKpos

end PotentialAssumptions

/-! ### Paper Hellinger and total variation distances and Le Cam comparison -/

section MetricsAndComparison

/-- The Hellinger distance
$d_{\mathrm{Hell}}(\mu, \nu) = \sqrt{\frac{1}{2} H^2(\mu, \nu)}$ between measures $\mu$ and $\nu$,
scaled so that probability measures lie at distance at most $1$. -/
noncomputable def paperHellingerDist {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) : ℝ :=
  √((1 / 2) * hellingerSq μ ν)

/-- Unfolding equation for `paperHellingerDist`. -/
theorem paperHellingerDist_def {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    paperHellingerDist μ ν = √((1 / 2) * hellingerSq μ ν) := by rfl

/-- The normalized Hellinger distance from a measure to itself is zero. -/
@[simp, grind =]
theorem paperHellingerDist_self {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    paperHellingerDist μ μ = 0 := by simp [paperHellingerDist_def]

/-- Symmetry of `paperHellingerDist`. -/
theorem paperHellingerDist_comm {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    paperHellingerDist μ ν = paperHellingerDist ν μ := by
  rw [paperHellingerDist_def, paperHellingerDist_def, hellingerSq_comm]

/-- Nonnegativity of `paperHellingerDist`. -/
theorem paperHellingerDist_nonneg {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    0 ≤ paperHellingerDist μ ν :=
  Real.sqrt_nonneg _

/-- Relation $d_{\mathrm{Hell}}(\mu, \nu) = (\sqrt{2})^{-1} d_{\mathrm{H}}(\mu, \nu)$ between
`paperHellingerDist` and `InformationTheory.hellingerDist`. -/
theorem paperHellingerDist_eq_inv_sqrt_two_mul_hellingerDist {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) :
    paperHellingerDist μ ν = (√2)⁻¹ * hellingerDist μ ν := by
  rw [paperHellingerDist_def, hellingerDist_def, one_div,
    Real.sqrt_mul (inv_nonneg.mpr zero_le_two), Real.sqrt_inv]

/-- The total variation distance
$d_{\mathrm{TV}}(\mu, \nu) = \frac{1}{2} \mathrm{tvDist}(\mu, \nu)$ between measures $\mu$ and
$\nu$, normalized to $[0, 1]$ on probability measures. -/
noncomputable def paperTvDist {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) : ℝ :=
  (1 / 2) * tvDist μ ν

/-- Unfolding equation for `paperTvDist`. -/
theorem paperTvDist_def {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    paperTvDist μ ν = (1 / 2) * tvDist μ ν := by rfl

/-- The normalized total variation distance from a measure to itself is zero. -/
@[simp, grind =]
theorem paperTvDist_self {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    paperTvDist μ μ = 0 := by simp [paperTvDist_def]

/-- Symmetry of `paperTvDist`. -/
theorem paperTvDist_comm {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    paperTvDist μ ν = paperTvDist ν μ := by
  rw [paperTvDist_def, paperTvDist_def, tvDist_comm]

/-- Nonnegativity of `paperTvDist`. -/
theorem paperTvDist_nonneg {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    0 ≤ paperTvDist μ ν :=
  mul_nonneg (by positivity) tvDist_nonneg

/-- Relation $d_{\mathrm{TV}}(\mu, \nu) = \frac{1}{2} \mathrm{tvDist}(\mu, \nu)$ between
`paperTvDist` and `MeasureTheory.tvDist`. -/
theorem paperTvDist_eq_half_tvDist {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    paperTvDist μ ν = (1 / 2) * tvDist μ ν := by rfl

/-- Radon–Nikodym integral representation of `paperHellingerDist` for finite measures
$\mu, \nu \ll \mu_{\mathrm{pr}}$ relative to a $\sigma$-finite reference measure
$\mu_{\mathrm{pr}}$. -/
theorem paperHellingerDist_eq_integral_rnDeriv {X : Type*} [MeasurableSpace X]
    {μ ν μ_pr : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite μ_pr]
    (hμ : μ ≪ μ_pr) (hν : ν ≪ μ_pr) :
    paperHellingerDist μ ν =
      √((1 / 2) * ∫ θ,
        (√((μ.rnDeriv μ_pr θ).toReal) - √((ν.rnDeriv μ_pr θ).toReal)) ^ 2 ∂μ_pr) := by
  rw [paperHellingerDist_def, hellingerSq_eq_integral_of_ac hμ hν]

/-- Radon–Nikodym integral representation of `paperTvDist` for finite measures
$\mu, \nu \ll \mu_{\mathrm{pr}}$ relative to a $\sigma$-finite reference measure
$\mu_{\mathrm{pr}}$. -/
theorem paperTvDist_eq_integral_rnDeriv {X : Type*} [MeasurableSpace X]
    {μ ν μ_pr : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite μ_pr]
    (hμ : μ ≪ μ_pr) (hν : ν ≪ μ_pr) :
    paperTvDist μ ν =
      (1 / 2) * ∫ θ, |(μ.rnDeriv μ_pr θ).toReal - (ν.rnDeriv μ_pr θ).toReal| ∂μ_pr := by
  rw [paperTvDist_def]
  congr 1
  set s := {θ | μ.rnDeriv μ_pr θ ≤ ν.rnDeriv μ_pr θ}
  have hs : MeasurableSet s :=
    measurableSet_le (μ.measurable_rnDeriv μ_pr) (ν.measurable_rnDeriv μ_pr)
  have h_hahn : IsHahnDecomposition μ ν s := by
    refine ⟨hs, Measure.le_iff.mpr fun t ht ↦ ?_, Measure.le_iff.mpr fun t ht ↦ ?_⟩
    · rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        ← Measure.setLIntegral_rnDeriv' hμ (ht.inter hs),
        ← Measure.setLIntegral_rnDeriv' hν (ht.inter hs)]
      exact setLIntegral_mono (ν.measurable_rnDeriv μ_pr) fun _ hx ↦ hx.2
    · rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        ← Measure.setLIntegral_rnDeriv' hν (ht.inter hs.compl),
        ← Measure.setLIntegral_rnDeriv' hμ (ht.inter hs.compl)]
      exact setLIntegral_mono (μ.measurable_rnDeriv μ_pr) fun _ hx ↦ le_of_not_ge hx.2
  have hμ_int : Integrable (fun θ ↦ (μ.rnDeriv μ_pr θ).toReal) μ_pr :=
    Measure.integrable_toReal_rnDeriv
  have hν_int : Integrable (fun θ ↦ (ν.rnDeriv μ_pr θ).toReal) μ_pr :=
    Measure.integrable_toReal_rnDeriv
  rw [h_hahn.tvDist_eq, ← Measure.setIntegral_toReal_rnDeriv hν s,
    ← Measure.setIntegral_toReal_rnDeriv hμ s, ← Measure.setIntegral_toReal_rnDeriv hμ sᶜ,
    ← Measure.setIntegral_toReal_rnDeriv hν sᶜ,
    ← integral_sub hν_int.integrableOn hμ_int.integrableOn,
    ← integral_sub hμ_int.integrableOn hν_int.integrableOn]
  have hs_eq : ∫ θ in s, ((ν.rnDeriv μ_pr θ).toReal - (μ.rnDeriv μ_pr θ).toReal) ∂μ_pr =
      ∫ θ in s, |(μ.rnDeriv μ_pr θ).toReal - (ν.rnDeriv μ_pr θ).toReal| ∂μ_pr := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae (ν.rnDeriv_ne_top μ_pr)] with θ hθs hνtop
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hνtop hθs))]
  have hsc_eq : ∫ θ in sᶜ, ((μ.rnDeriv μ_pr θ).toReal - (ν.rnDeriv μ_pr θ).toReal) ∂μ_pr =
      ∫ θ in sᶜ, |(μ.rnDeriv μ_pr θ).toReal - (ν.rnDeriv μ_pr θ).toReal| ∂μ_pr := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hs.compl,
      ae_restrict_of_ae (μ.rnDeriv_ne_top μ_pr)] with θ hθsc hμtop
    rw [abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hμtop (le_of_not_ge hθsc)))]
  rw [hs_eq, hsc_eq]
  exact integral_add_compl hs (hμ_int.sub hν_int).abs

/-- **Le Cam's total variation–Hellinger upper bound**: for probability measures $\mu$ and $\nu$,
$d_{\mathrm{TV}}(\mu, \nu) \le \sqrt{2} \, d_{\mathrm{Hell}}(\mu, \nu)$. -/
theorem paperTvDist_le_sqrt_two_mul_paperHellingerDist {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    paperTvDist μ ν ≤ √2 * paperHellingerDist μ ν := by
  have hsq_tv : paperTvDist μ ν ^ 2 ≤ hellingerSq μ ν := by
    rw [paperTvDist_def, mul_pow]
    have hle := tvDist_sq_le_hellingerSq_mul_four_sub μ ν
    have h4 : hellingerSq μ ν * (4 - hellingerSq μ ν) ≤ 4 * hellingerSq μ ν := by
      nlinarith [sq_nonneg (hellingerSq μ ν)]
    linarith
  have hsq_rhs : (√2 * paperHellingerDist μ ν) ^ 2 = hellingerSq μ ν := by
    rw [paperHellingerDist_def, mul_pow, Real.sq_sqrt zero_le_two,
      Real.sq_sqrt (mul_nonneg (by positivity) (hellingerSq_nonneg μ ν))]
    ring
  exact le_of_sq_le_sq (hsq_tv.trans_eq hsq_rhs.symm)
    (mul_nonneg (Real.sqrt_nonneg _) (paperHellingerDist_nonneg μ ν))

end MetricsAndComparison

/-! ### Stuart's Hellinger and total variation convergence theorem -/

section PrivateStuartHelpers

private lemma abs_exp_sub_exp_le_max_mul_abs (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ max (Real.exp a) (Real.exp b) * |a - b| := by
  have hle : ∀ {u v : ℝ}, u ≤ v → Real.exp v - Real.exp u ≤ Real.exp v * (v - u) := by
    intro u v huv
    have h1 : (u - v + 1) * Real.exp v ≤ Real.exp u :=
      (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (u - v)) (Real.exp_nonneg _)).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
    linarith
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm (Real.exp a), abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
      max_eq_right (Real.exp_le_exp.mpr hab), abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hle hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      max_eq_left (Real.exp_le_exp.mpr hba), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hle hba

private lemma abs_inv_sqrt_sub_inv_sqrt_le {z₁ z₂ m : ℝ} (hm : 0 < m)
    (hz₁ : m ≤ z₁) (hz₂ : m ≤ z₂) :
    |(√z₁)⁻¹ - (√z₂)⁻¹| ≤ |z₁ - z₂| / (2 * m * √m) := by
  have h1 : 0 < z₁ := lt_of_lt_of_le hm hz₁
  have h2 : 0 < z₂ := lt_of_lt_of_le hm hz₂
  have hs1 : 0 < √z₁ := Real.sqrt_pos.mpr h1
  have hs2 : 0 < √z₂ := Real.sqrt_pos.mpr h2
  have hdiff : (√z₁)⁻¹ - (√z₂)⁻¹ = (z₂ - z₁) / (√z₁ * √z₂ * (√z₁ + √z₂)) := by
    have h12 : √z₁ * √z₂ * (√z₁ + √z₂) ≠ 0 := by positivity
    have hs1ne : √z₁ ≠ 0 := hs1.ne'
    have hs2ne : √z₂ ≠ 0 := hs2.ne'
    field_simp [hs1ne, hs2ne, h12]
    nlinarith [Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
  rw [hdiff, abs_div, abs_sub_comm z₂ z₁, abs_of_pos (by positivity : 0 < √z₁ * √z₂ * (√z₁ + √z₂))]
  refine div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) ?_
  have hprod : m ≤ √z₁ * √z₂ := by
    calc m = √m * √m := (Real.mul_self_sqrt hm.le).symm
      _ ≤ √z₁ * √z₂ := mul_le_mul (Real.sqrt_le_sqrt hz₁) (Real.sqrt_le_sqrt hz₂)
          (Real.sqrt_nonneg _) hs1.le
  have hsum : 2 * √m ≤ √z₁ + √z₂ := by linarith [Real.sqrt_le_sqrt hz₁, Real.sqrt_le_sqrt hz₂]
  calc 2 * m * √m = m * (2 * √m) := by ring
    _ ≤ (√z₁ * √z₂) * (√z₁ + √z₂) := mul_le_mul hprod hsum (by positivity) (by positivity)

private lemma exp_le_exp_of_mul_le {c d : ℝ} (hcd : c ≤ d) (x : ℝ) :
    Real.exp (c * x ^ 2) ≤ Real.exp (d * x ^ 2) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcd (sq_nonneg x))

private lemma abs_exp_neg_sub_le_of_bounds {a b M c r2 K ψ : ℝ}
    (hc : 0 ≤ c) (hr2 : 0 ≤ r2) (hK : 0 ≤ K) (hψ : 0 ≤ ψ)
    (ha : Real.exp (-a) ≤ Real.exp (-M) * Real.exp ((c / 4) * r2))
    (hb : Real.exp (-b) ≤ Real.exp (-M) * Real.exp ((c / 4) * r2))
    (hdiff : |a - b| ≤ K * Real.exp ((c / 4) * r2) * ψ) :
    |Real.exp (-a) - Real.exp (-b)| ≤ (K * Real.exp (-M) * ψ) * Real.exp (c * r2) := by
  have h1 : |-a - -b| ≤ K * Real.exp ((c / 4) * r2) * ψ := by
    rw [show -a - -b = -(a - b) by ring, abs_neg]; exact hdiff
  calc |Real.exp (-a) - Real.exp (-b)|
      ≤ max (Real.exp (-a)) (Real.exp (-b)) * |-a - -b| :=
        abs_exp_sub_exp_le_max_mul_abs _ _
    _ ≤ (Real.exp (-M) * Real.exp ((c / 4) * r2)) * (K * Real.exp ((c / 4) * r2) * ψ) :=
        mul_le_mul (max_le ha hb) h1 (abs_nonneg _) (by positivity)
    _ = (K * Real.exp (-M) * ψ) * Real.exp ((c / 2) * r2) := by
        have hexp : Real.exp (-M) * Real.exp ((c / 4) * r2) * Real.exp ((c / 4) * r2) =
            Real.exp (-M) * Real.exp ((c / 2) * r2) := by
          rw [mul_assoc (Real.exp (-M)), ← Real.exp_add]; congr 2; ring
        calc (Real.exp (-M) * Real.exp ((c / 4) * r2)) * (K * Real.exp ((c / 4) * r2) * ψ)
            = K * (Real.exp (-M) * Real.exp ((c / 4) * r2) * Real.exp ((c / 4) * r2)) * ψ := by
                ring
          _ = (K * Real.exp (-M) * ψ) * Real.exp ((c / 2) * r2) := by rw [hexp]; ring
    _ ≤ (K * Real.exp (-M) * ψ) * Real.exp (c * r2) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hr2)) (by positivity)

private lemma sq_exp_neg_half_sub_le_of_bounds {a b M c r2 K ψ : ℝ}
    (hc : 0 ≤ c) (hr2 : 0 ≤ r2)
    (ha : Real.exp (-a / 2) ≤ Real.exp (-M / 2) * Real.exp ((c / 8) * r2))
    (hb : Real.exp (-b / 2) ≤ Real.exp (-M / 2) * Real.exp ((c / 8) * r2))
    (hdiff : |a - b| ≤ K * Real.exp ((c / 4) * r2) * ψ) :
    (Real.exp (-a / 2) - Real.exp (-b / 2)) ^ 2 ≤
      ((1 / 4) * K ^ 2 * Real.exp (-M) * ψ ^ 2) * Real.exp (c * r2) := by
  have h1 : |-a / 2 - -b / 2| ≤ (1 / 2) * K * Real.exp ((c / 4) * r2) * ψ := by
    rw [show -a / 2 - -b / 2 = -(1 / 2) * (a - b) by ring, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (by ring)
  have habs : |Real.exp (-a / 2) - Real.exp (-b / 2)| ≤
      ((1 / 2) * K * Real.exp (-M / 2) * ψ) * Real.exp ((3 * c / 8) * r2) := by
    calc |Real.exp (-a / 2) - Real.exp (-b / 2)|
        ≤ max (Real.exp (-a / 2)) (Real.exp (-b / 2)) * |-a / 2 - -b / 2| :=
          abs_exp_sub_exp_le_max_mul_abs _ _
      _ ≤ (Real.exp (-M / 2) * Real.exp ((c / 8) * r2)) *
            ((1 / 2) * K * Real.exp ((c / 4) * r2) * ψ) :=
          mul_le_mul (max_le ha hb) h1 (abs_nonneg _) (by positivity)
      _ = ((1 / 2) * K * Real.exp (-M / 2) * ψ) * Real.exp ((3 * c / 8) * r2) := by
          have hexp : Real.exp (-M / 2) * Real.exp ((c / 8) * r2) *
              Real.exp ((c / 4) * r2) = Real.exp (-M / 2) * Real.exp ((3 * c / 8) * r2) := by
            rw [mul_assoc (Real.exp (-M / 2)), ← Real.exp_add]; congr 2; ring
          calc (Real.exp (-M / 2) * Real.exp ((c / 8) * r2)) *
                ((1 / 2) * K * Real.exp ((c / 4) * r2) * ψ)
              = (1 / 2) * K * (Real.exp (-M / 2) * Real.exp ((c / 8) * r2) *
                  Real.exp ((c / 4) * r2)) * ψ := by ring
            _ = ((1 / 2) * K * Real.exp (-M / 2) * ψ) * Real.exp ((3 * c / 8) * r2) := by
                rw [hexp]; ring
  calc (Real.exp (-a / 2) - Real.exp (-b / 2)) ^ 2
      = |Real.exp (-a / 2) - Real.exp (-b / 2)| ^ 2 := (sq_abs _).symm
    _ ≤ (((1 / 2) * K * Real.exp (-M / 2) * ψ) * Real.exp ((3 * c / 8) * r2)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = ((1 / 4) * K ^ 2 * Real.exp (-M) * ψ ^ 2) * Real.exp ((3 * c / 4) * r2) := by
        have hexp1 : Real.exp (-M / 2) ^ 2 = Real.exp (-M) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have hexp2 : Real.exp ((3 * c / 8) * r2) ^ 2 = Real.exp ((3 * c / 4) * r2) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        calc (((1 / 2) * K * Real.exp (-M / 2) * ψ) * Real.exp ((3 * c / 8) * r2)) ^ 2
            = ((1 / 4) * K ^ 2 * Real.exp (-M / 2) ^ 2 * ψ ^ 2) *
                Real.exp ((3 * c / 8) * r2) ^ 2 := by ring
          _ = ((1 / 4) * K ^ 2 * Real.exp (-M) * ψ ^ 2) *
                Real.exp ((3 * c / 4) * r2) := by rw [hexp1, hexp2]
    _ ≤ ((1 / 4) * K ^ 2 * Real.exp (-M) * ψ ^ 2) * Real.exp (c * r2) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hr2)) (by positivity)

private lemma integrable_exp_neg_of_subquad {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [MeasurableSpace X]
    {μ_pr : Measure X}
    (hF : ∃ c > 0, Integrable (fun θ : X ↦ Real.exp (c * ‖θ‖ ^ 2)) μ_pr)
    {Φ : X → Y → ℝ} (hΦ : HasSubquadGrowthAndLocalBound Φ) (u : Y)
    (hΦ_meas : Measurable (fun θ ↦ Φ θ u)) :
    Integrable (fun θ ↦ Real.exp (-Φ θ u)) μ_pr := by
  obtain ⟨c, hc, hFc⟩ := hF
  obtain ⟨M, hM⟩ := hΦ.1 c hc (‖u‖ + 1) (by positivity)
  have hmeas : AEStronglyMeasurable (fun θ ↦ Real.exp (-Φ θ u)) μ_pr :=
    (Real.measurable_exp.comp hΦ_meas.neg).aestronglyMeasurable
  refine (hFc.const_mul (Real.exp (-M))).mono' hmeas (ae_of_all _ fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [hM θ u (lt_add_one ‖u‖)])

private lemma gibbsPartition_lower_bound_of_subquad {X Y : Type*}
    [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    {μ_pr : Measure X}
    {Φ : X → Y → ℝ} {u : Y} {R₀ K : ℝ}
    (hL : Integrable (fun θ ↦ Real.exp (-Φ θ u)) μ_pr)
    (hK : ∀ θ : X, ‖θ‖ < R₀ → Φ θ u ≤ K) :
    μ_pr.real (Metric.ball (0 : X) R₀) * Real.exp (-K) ≤
      gibbsPartition μ_pr (fun θ ↦ Φ θ u) := by
  refine measureReal_mul_exp_neg_le_gibbsPartition hL Metric.isOpen_ball.measurableSet fun θ hθ ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hθ
  exact hK θ hθ

end PrivateStuartHelpers

section StuartConvergence

/-- **Stuart's Hellinger and total variation posterior approximation theorem**: for a probability
prior $\mu_{\mathrm{pr}}$ satisfying Fernique-type quadratic exponential integrability, exact and
approximate potentials $\Phi, \tilde{\Phi}_N$ satisfying sub-quadratic lower growth and local
boundedness uniformly in $N$ with measurable slices at $u$ and fixed-observation approximation rate
$\psi(N)$ (whose nonnegativity follows from the bound), there exists $C > 0$ independent of $N$
such that $d_{\mathrm{Hell}}(\mu^u, \tilde{\mu}^u_N) \le C \psi(N)$ and
$d_{\mathrm{TV}}(\mu^u, \tilde{\mu}^u_N) \le \sqrt{2} C \psi(N)$. -/
theorem stuart_hellinger_and_tv_convergence
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [MeasurableSpace X] [BorelSpace X]
    {μ_pr : Measure X} [IsProbabilityMeasure μ_pr]
    (hF : ∃ c > 0, Integrable (fun θ : X ↦ Real.exp (c * ‖θ‖ ^ 2)) μ_pr)
    {Φ : X → Y → ℝ} {Φ_tilde : ℕ → X → Y → ℝ} {ψ : ℕ → ℝ}
    (hΦ : HasSubquadGrowthAndLocalBound Φ)
    (hΦ_tilde : HasUniformSubquadGrowthAndLocalBound Φ_tilde)
    (u : Y)
    (happrox : IsPotentialApproxAt Φ Φ_tilde ψ u)
    (hΦ_meas : Measurable (fun θ ↦ Φ θ u))
    (hΦ_tilde_meas : ∀ N : ℕ, Measurable (fun θ ↦ Φ_tilde N θ u)) :
    ∃ C > 0, ∀ N : ℕ,
      paperHellingerDist (bayesianPosterior μ_pr Φ u)
        (approxBayesianPosterior μ_pr Φ_tilde N u) ≤ C * ψ N ∧
      paperTvDist (bayesianPosterior μ_pr Φ u)
        (approxBayesianPosterior μ_pr Φ_tilde N u) ≤ √2 * C * ψ N := by
  obtain ⟨c, hc, hFc⟩ := hF
  set r : ℝ := ‖u‖ + 1
  have hr : 0 < r := by positivity
  have hu_lt : ‖u‖ < r := lt_add_one ‖u‖
  obtain ⟨M₁, hM₁⟩ := hΦ.1 (c / 4) (by positivity) r hr
  obtain ⟨M₂, hM₂⟩ := hΦ_tilde.1 (c / 4) (by positivity) r hr
  set M : ℝ := min M₁ M₂
  obtain ⟨K_ap, hKap_pos, hKap⟩ := happrox (c / 4) (by positivity)
  obtain ⟨R₀, _, hball_pos⟩ := exists_ball_measure_pos_of_isProbabilityMeasure μ_pr
  set R₁ : ℝ := max R₀ r
  have hR₁ : 0 < R₁ := lt_of_lt_of_le hr (le_max_right _ _)
  obtain ⟨K₁, _, hK₁⟩ := hΦ.2 R₁ hR₁
  obtain ⟨K₂, _, hK₂⟩ := hΦ_tilde.2 R₁ hR₁
  set Zmin : ℝ := μ_pr.real (Metric.ball (0 : X) R₀) * Real.exp (-max K₁ K₂)
  have hZmin_pos : 0 < Zmin := mul_pos
    (ENNReal.toReal_pos hball_pos.ne' (measure_ne_top μ_pr _)) (Real.exp_pos _)
  set I : ℝ := ∫ θ, Real.exp (c * ‖θ‖ ^ 2) ∂μ_pr
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ Real.exp_nonneg _
  set L_Z : ℝ := K_ap * Real.exp (-M) * I
  set A₁ : ℝ := 2 * Zmin⁻¹ * ((1 / 4) * K_ap ^ 2 * Real.exp (-M) * I)
  set A₂ : ℝ := 2 * (L_Z / (2 * Zmin * √Zmin)) ^ 2 * (Real.exp (-M) * I)
  set C : ℝ := √((A₁ + A₂) / 2) + 1
  have hL : Integrable (fun θ ↦ Real.exp (-Φ θ u)) μ_pr :=
    integrable_exp_neg_of_subquad ⟨c, hc, hFc⟩ hΦ u hΦ_meas
  set Z : ℝ := bayesianPartition μ_pr Φ u
  have hZ_lb : Zmin ≤ Z := by
    rw [show Z = gibbsPartition μ_pr (fun θ ↦ Φ θ u) from rfl]
    refine gibbsPartition_lower_bound_of_subquad hL fun θ hθ ↦ ?_
    exact (hK₁ θ u (lt_of_lt_of_le hθ (le_max_left _ _))
      (lt_of_lt_of_le hu_lt (le_max_right _ _))).trans (le_max_left _ _)
  have hZ_pos : 0 < Z := lt_of_lt_of_le hZmin_pos hZ_lb
  have hΦ_exp : ∀ θ : X, Real.exp (-Φ θ u) ≤ Real.exp (-M) * Real.exp ((c / 4) * ‖θ‖ ^ 2) :=
    fun θ ↦ (Real.exp_add _ _).symm ▸
      Real.exp_le_exp.mpr (by linarith [hM₁ θ u hu_lt, show M ≤ M₁ from min_le_left _ _])
  have hΦ_half : ∀ θ : X,
      Real.exp (-Φ θ u / 2) ≤ Real.exp (-M / 2) * Real.exp ((c / 8) * ‖θ‖ ^ 2) :=
    fun θ ↦ (Real.exp_add _ _).symm ▸
      Real.exp_le_exp.mpr (by linarith [hM₁ θ u hu_lt, show M ≤ M₁ from min_le_left _ _])
  refine ⟨C, by positivity, fun N ↦ ?_⟩
  have hψN : 0 ≤ ψ N := happrox.nonneg N
  have hL_N : Integrable (fun θ ↦ Real.exp (-Φ_tilde N θ u)) μ_pr :=
    integrable_exp_neg_of_subquad ⟨c, hc, hFc⟩ (hΦ_tilde.hasSubquadGrowthAndLocalBound N)
      u (hΦ_tilde_meas N)
  set Z_N : ℝ := bayesianPartition μ_pr (Φ_tilde N) u
  have hZN_lb : Zmin ≤ Z_N := by
    rw [show Z_N = gibbsPartition μ_pr (fun θ ↦ Φ_tilde N θ u) from rfl]
    refine gibbsPartition_lower_bound_of_subquad hL_N fun θ hθ ↦ ?_
    exact (hK₂ N θ u (lt_of_lt_of_le hθ (le_max_left _ _))
      (lt_of_lt_of_le hu_lt (le_max_right _ _))).trans (le_max_right _ _)
  have hZN_pos : 0 < Z_N := lt_of_lt_of_le hZmin_pos hZN_lb
  have hΦN_exp : ∀ θ : X,
      Real.exp (-Φ_tilde N θ u) ≤ Real.exp (-M) * Real.exp ((c / 4) * ‖θ‖ ^ 2) :=
    fun θ ↦ (Real.exp_add _ _).symm ▸
      Real.exp_le_exp.mpr (by linarith [hM₂ N θ u hu_lt, show M ≤ M₂ from min_le_right _ _])
  have hΦN_half : ∀ θ : X,
      Real.exp (-Φ_tilde N θ u / 2) ≤ Real.exp (-M / 2) * Real.exp ((c / 8) * ‖θ‖ ^ 2) :=
    fun θ ↦ (Real.exp_add _ _).symm ▸
      Real.exp_le_exp.mpr (by linarith [hM₂ N θ u hu_lt, show M ≤ M₂ from min_le_right _ _])
  have hZN_ub : Z_N ≤ Real.exp (-M) * I := by
    rw [show Z_N = ∫ θ, Real.exp (-Φ_tilde N θ u) ∂μ_pr from
      bayesianPartition_eq_integral μ_pr (Φ_tilde N) u]
    calc ∫ θ, Real.exp (-Φ_tilde N θ u) ∂μ_pr
        ≤ ∫ θ, Real.exp (-M) * Real.exp (c * ‖θ‖ ^ 2) ∂μ_pr :=
          integral_mono hL_N (hFc.const_mul _) fun θ ↦ (hΦN_exp θ).trans
            (mul_le_mul_of_nonneg_left (exp_le_exp_of_mul_le (by linarith) ‖θ‖)
              (Real.exp_nonneg _))
      _ = Real.exp (-M) * I := integral_const_mul _ _
  have hZdiff : |Z - Z_N| ≤ L_Z * ψ N := by
    rw [show Z = ∫ θ, Real.exp (-Φ θ u) ∂μ_pr from bayesianPartition_eq_integral μ_pr Φ u,
      show Z_N = ∫ θ, Real.exp (-Φ_tilde N θ u) ∂μ_pr from
        bayesianPartition_eq_integral μ_pr (Φ_tilde N) u, ← integral_sub hL hL_N]
    calc |∫ θ, (Real.exp (-Φ θ u) - Real.exp (-Φ_tilde N θ u)) ∂μ_pr|
        ≤ ∫ θ, |Real.exp (-Φ θ u) - Real.exp (-Φ_tilde N θ u)| ∂μ_pr :=
          abs_integral_le_integral_abs
      _ ≤ ∫ θ, (K_ap * Real.exp (-M) * ψ N) * Real.exp (c * ‖θ‖ ^ 2) ∂μ_pr :=
          integral_mono (hL.sub hL_N).abs (hFc.const_mul _) fun θ ↦
            abs_exp_neg_sub_le_of_bounds hc.le (sq_nonneg _) hKap_pos.le hψN
              (hΦ_exp θ) (hΦN_exp θ) (hKap N θ)
      _ = L_Z * ψ N := by rw [integral_const_mul]; dsimp [L_Z]; ring
  have hinv_sqrt : |(√Z)⁻¹ - (√Z_N)⁻¹| ≤ (L_Z / (2 * Zmin * √Zmin)) * ψ N := by
    calc |(√Z)⁻¹ - (√Z_N)⁻¹| ≤ |Z - Z_N| / (2 * Zmin * √Zmin) :=
          abs_inv_sqrt_sub_inv_sqrt_le hZmin_pos hZ_lb hZN_lb
      _ ≤ (L_Z * ψ N) / (2 * Zmin * √Zmin) :=
          div_le_div_of_nonneg_right hZdiff (by positivity)
      _ = (L_Z / (2 * Zmin * √Zmin)) * ψ N := by ring
  have hhalf_sq : ∀ θ : X, (Real.exp (-Φ θ u / 2) - Real.exp (-Φ_tilde N θ u / 2)) ^ 2 ≤
      ((1 / 4) * K_ap ^ 2 * Real.exp (-M) * ψ N ^ 2) * Real.exp (c * ‖θ‖ ^ 2) := fun θ ↦
    sq_exp_neg_half_sub_le_of_bounds hc.le (sq_nonneg _)
      (hΦ_half θ) (hΦN_half θ) (hKap N θ)
  set p₁ : X → ℝ := weightedGibbsDensity μ_pr (fun _ ↦ 1) (fun θ ↦ Φ θ u)
  set p₂ : X → ℝ := weightedGibbsDensity μ_pr (fun _ ↦ 1) (fun θ ↦ Φ_tilde N θ u)
  have hp₁_meas : AEMeasurable p₁ μ_pr :=
    (measurable_weightedGibbsDensity μ_pr measurable_const hΦ_meas).aemeasurable
  have hp₂_meas : AEMeasurable p₂ μ_pr :=
    (measurable_weightedGibbsDensity μ_pr measurable_const (hΦ_tilde_meas N)).aemeasurable
  have hp₁_nn : 0 ≤ᵐ[μ_pr] p₁ := ae_of_all _ fun θ ↦ by
    dsimp [p₁]; rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul,
      ← gibbsPartition_def]
    exact mul_nonneg (inv_nonneg.mpr hZ_pos.le) (Real.exp_nonneg _)
  have hp₂_nn : 0 ≤ᵐ[μ_pr] p₂ := ae_of_all _ fun θ ↦ by
    dsimp [p₂]; rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul,
      ← gibbsPartition_def]
    exact mul_nonneg (inv_nonneg.mpr hZN_pos.le) (Real.exp_nonneg _)
  have hsqrt_p : ∀ (Ψ : X → ℝ), 0 < gibbsPartition μ_pr Ψ → ∀ θ : X,
      √(weightedGibbsDensity μ_pr (fun _ ↦ 1) Ψ θ) =
        (√(gibbsPartition μ_pr Ψ))⁻¹ * Real.exp (-Ψ θ / 2) :=
    fun Ψ hZΨ θ ↦ by
      rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul, ← gibbsPartition_def,
        Real.sqrt_mul (inv_nonneg.mpr hZΨ.le), Real.sqrt_inv,
        show Real.exp (-Ψ θ) = Real.exp (-Ψ θ / 2) * Real.exp (-Ψ θ / 2) by
          rw [← Real.exp_add]; congr 1; ring,
        Real.sqrt_mul_self (Real.exp_nonneg _)]
  have hpointwise : ∀ θ : X, (√(p₁ θ) - √(p₂ θ)) ^ 2 ≤
      2 * Z⁻¹ * (Real.exp (-Φ θ u / 2) - Real.exp (-Φ_tilde N θ u / 2)) ^ 2 +
        2 * ((√Z)⁻¹ - (√Z_N)⁻¹) ^ 2 * Real.exp (-Φ_tilde N θ u) := fun θ ↦ by
    rw [hsqrt_p (fun θ ↦ Φ θ u) hZ_pos θ, hsqrt_p (fun θ ↦ Φ_tilde N θ u) hZN_pos θ]
    dsimp only [Z, Z_N]
    rw [bayesianPartition_def, bayesianPartition_def,
      show (√(gibbsPartition μ_pr fun θ ↦ Φ θ u))⁻¹ * Real.exp (-Φ θ u / 2) -
          (√(gibbsPartition μ_pr fun θ ↦ Φ_tilde N θ u))⁻¹ * Real.exp (-Φ_tilde N θ u / 2) =
        (√(gibbsPartition μ_pr fun θ ↦ Φ θ u))⁻¹ *
            (Real.exp (-Φ θ u / 2) - Real.exp (-Φ_tilde N θ u / 2)) +
          ((√(gibbsPartition μ_pr fun θ ↦ Φ θ u))⁻¹ -
            (√(gibbsPartition μ_pr fun θ ↦ Φ_tilde N θ u))⁻¹) *
            Real.exp (-Φ_tilde N θ u / 2) by ring]
    have hab : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 :=
      fun a b ↦ by nlinarith [sq_nonneg (a - b)]
    refine (hab _ _).trans_eq ?_
    have hzsq : ((√(gibbsPartition μ_pr fun θ ↦ Φ θ u))⁻¹) ^ 2 =
        (gibbsPartition μ_pr fun θ ↦ Φ θ u)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (show 0 ≤ gibbsPartition μ_pr fun θ ↦ Φ θ u from hZ_pos.le)]
    have hexp2 : Real.exp (-Φ_tilde N θ u / 2) ^ 2 = Real.exp (-Φ_tilde N θ u) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc 2 * ((√(gibbsPartition μ_pr fun θ ↦ Φ θ u))⁻¹ *
            (Real.exp (-Φ θ u / 2) - Real.exp (-Φ_tilde N θ u / 2))) ^ 2 +
          2 * (((√(gibbsPartition μ_pr fun θ ↦ Φ θ u))⁻¹ -
            (√(gibbsPartition μ_pr fun θ ↦ Φ_tilde N θ u))⁻¹) *
            Real.exp (-Φ_tilde N θ u / 2)) ^ 2
        = 2 * ((√(gibbsPartition μ_pr fun θ ↦ Φ θ u))⁻¹) ^ 2 *
            (Real.exp (-Φ θ u / 2) - Real.exp (-Φ_tilde N θ u / 2)) ^ 2 +
          2 * ((√(gibbsPartition μ_pr fun θ ↦ Φ θ u))⁻¹ -
            (√(gibbsPartition μ_pr fun θ ↦ Φ_tilde N θ u))⁻¹) ^ 2 *
            Real.exp (-Φ_tilde N θ u / 2) ^ 2 := by ring
      _ = _ := by rw [hzsq, hexp2]
  have hterm1_int : Integrable (fun θ ↦
      (Real.exp (-Φ θ u / 2) - Real.exp (-Φ_tilde N θ u / 2)) ^ 2) μ_pr := by
    have hmeas : Measurable (fun θ ↦
        (Real.exp (-Φ θ u / 2) - Real.exp (-Φ_tilde N θ u / 2)) ^ 2) :=
      ((Real.measurable_exp.comp (hΦ_meas.neg.div_const 2)).sub
        (Real.measurable_exp.comp ((hΦ_tilde_meas N).neg.div_const 2))).pow_const 2
    refine (hFc.const_mul ((1 / 4) * K_ap ^ 2 * Real.exp (-M) * ψ N ^ 2)).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hhalf_sq θ
  have hterm1_le : ∫ θ, (Real.exp (-Φ θ u / 2) - Real.exp (-Φ_tilde N θ u / 2)) ^ 2 ∂μ_pr ≤
      ((1 / 4) * K_ap ^ 2 * Real.exp (-M) * I) * ψ N ^ 2 := by
    calc ∫ θ, (Real.exp (-Φ θ u / 2) - Real.exp (-Φ_tilde N θ u / 2)) ^ 2 ∂μ_pr
        ≤ ∫ θ, ((1 / 4) * K_ap ^ 2 * Real.exp (-M) * ψ N ^ 2) * Real.exp (c * ‖θ‖ ^ 2) ∂μ_pr :=
          integral_mono hterm1_int (hFc.const_mul _) hhalf_sq
      _ = ((1 / 4) * K_ap ^ 2 * Real.exp (-M) * I) * ψ N ^ 2 := by rw [integral_const_mul]; ring
  have hlhs_int : Integrable (fun θ ↦ (√(p₁ θ) - √(p₂ θ)) ^ 2) μ_pr := by
    have hmeas : Measurable (fun θ ↦ (√(p₁ θ) - √(p₂ θ)) ^ 2) :=
      ((measurable_weightedGibbsDensity μ_pr measurable_const hΦ_meas).sqrt.sub
        (measurable_weightedGibbsDensity μ_pr measurable_const
          (hΦ_tilde_meas N)).sqrt).pow_const 2
    refine ((hterm1_int.const_mul (2 * Z⁻¹)).add
      (hL_N.const_mul (2 * ((√Z)⁻¹ - (√Z_N)⁻¹) ^ 2))).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpointwise θ
  have hsq_bound : ∫ θ, (√(p₁ θ) - √(p₂ θ)) ^ 2 ∂μ_pr ≤ (A₁ + A₂) * ψ N ^ 2 := by
    have hinv_sq : ((√Z)⁻¹ - (√Z_N)⁻¹) ^ 2 ≤ (L_Z / (2 * Zmin * √Zmin)) ^ 2 * ψ N ^ 2 := by
      calc ((√Z)⁻¹ - (√Z_N)⁻¹) ^ 2 = |(√Z)⁻¹ - (√Z_N)⁻¹| ^ 2 := (sq_abs _).symm
        _ ≤ ((L_Z / (2 * Zmin * √Zmin)) * ψ N) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hinv_sqrt 2
        _ = (L_Z / (2 * Zmin * √Zmin)) ^ 2 * ψ N ^ 2 := mul_pow _ _ _
    calc ∫ θ, (√(p₁ θ) - √(p₂ θ)) ^ 2 ∂μ_pr
        ≤ ∫ θ, (2 * Z⁻¹ * (Real.exp (-Φ θ u / 2) - Real.exp (-Φ_tilde N θ u / 2)) ^ 2 +
            2 * ((√Z)⁻¹ - (√Z_N)⁻¹) ^ 2 * Real.exp (-Φ_tilde N θ u)) ∂μ_pr :=
          integral_mono hlhs_int ((hterm1_int.const_mul _).add (hL_N.const_mul _)) hpointwise
      _ = 2 * Z⁻¹ * ∫ θ, (Real.exp (-Φ θ u / 2) - Real.exp (-Φ_tilde N θ u / 2)) ^ 2 ∂μ_pr +
            2 * ((√Z)⁻¹ - (√Z_N)⁻¹) ^ 2 * Z_N := by
          rw [integral_add (hterm1_int.const_mul _) (hL_N.const_mul _),
            integral_const_mul, integral_const_mul,
            ← bayesianPartition_eq_integral μ_pr (Φ_tilde N) u]
      _ ≤ 2 * Zmin⁻¹ * (((1 / 4) * K_ap ^ 2 * Real.exp (-M) * I) * ψ N ^ 2) +
            2 * ((L_Z / (2 * Zmin * √Zmin)) ^ 2 * ψ N ^ 2) * (Real.exp (-M) * I) :=
          add_le_add
            (mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ hZmin_pos hZ_lb) zero_le_two)
              hterm1_le (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_left hinv_sq zero_le_two) hZN_ub
              hZN_pos.le (by positivity))
      _ = (A₁ + A₂) * ψ N ^ 2 := by dsimp [A₁, A₂]; ring
  have hhell : paperHellingerDist (bayesianPosterior μ_pr Φ u)
      (approxBayesianPosterior μ_pr Φ_tilde N u) ≤ C * ψ N := by
    rw [paperHellingerDist_def, bayesianPosterior_def, approxBayesianPosterior_def,
      gibbsPosterior_def, gibbsPosterior_def, weightedGibbsPosterior_def,
      weightedGibbsPosterior_def,
      hellingerSq_withDensity_ofReal hp₁_meas hp₂_meas hp₁_nn hp₂_nn]
    calc √((1 / 2) * ∫ θ, (√(p₁ θ) - √(p₂ θ)) ^ 2 ∂μ_pr)
        ≤ √(((A₁ + A₂) / 2) * ψ N ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = √((A₁ + A₂) / 2) * ψ N := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hψN]
      _ ≤ C * ψ N := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hψN
  have hpost₁ : IsProbabilityMeasure (bayesianPosterior μ_pr Φ u) :=
    isProbabilityMeasure_gibbsPosterior hL
  have hpost₂ : IsProbabilityMeasure (approxBayesianPosterior μ_pr Φ_tilde N u) :=
    isProbabilityMeasure_gibbsPosterior hL_N
  refine ⟨hhell, ?_⟩
  calc paperTvDist (bayesianPosterior μ_pr Φ u) (approxBayesianPosterior μ_pr Φ_tilde N u)
      ≤ √2 * paperHellingerDist (bayesianPosterior μ_pr Φ u)
          (approxBayesianPosterior μ_pr Φ_tilde N u) :=
        paperTvDist_le_sqrt_two_mul_paperHellingerDist _ _
    _ ≤ √2 * (C * ψ N) := mul_le_mul_of_nonneg_left hhell (Real.sqrt_nonneg _)
    _ = √2 * C * ψ N := by ring

/-- **Gaussian-prior specialization of Stuart's posterior convergence theorem**: on a
second-countable real Banach space $X$ with a Gaussian prior $\mu_{\mathrm{pr}}$, Fernique
integrability holds automatically and yields Hellinger and total variation convergence at
rates $C \psi(N)$ and $\sqrt{2} C \psi(N)$. -/
theorem stuart_hellinger_and_tv_convergence_of_isGaussian
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [SecondCountableTopology X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y]
    {μ_pr : Measure X} [IsGaussian μ_pr]
    {Φ : X → Y → ℝ} {Φ_tilde : ℕ → X → Y → ℝ} {ψ : ℕ → ℝ}
    (hΦ : HasSubquadGrowthAndLocalBound Φ)
    (hΦ_tilde : HasUniformSubquadGrowthAndLocalBound Φ_tilde)
    (u : Y)
    (happrox : IsPotentialApproxAt Φ Φ_tilde ψ u)
    (hΦ_meas : Measurable (fun θ ↦ Φ θ u))
    (hΦ_tilde_meas : ∀ N : ℕ, Measurable (fun θ ↦ Φ_tilde N θ u)) :
    ∃ C > 0, ∀ N : ℕ,
      paperHellingerDist (bayesianPosterior μ_pr Φ u)
        (approxBayesianPosterior μ_pr Φ_tilde N u) ≤ C * ψ N ∧
      paperTvDist (bayesianPosterior μ_pr Φ u)
        (approxBayesianPosterior μ_pr Φ_tilde N u) ≤ √2 * C * ψ N :=
  stuart_hellinger_and_tv_convergence (IsGaussian.exists_integrable_exp_sq μ_pr)
    hΦ hΦ_tilde u happrox hΦ_meas hΦ_tilde_meas

end StuartConvergence

/-! ### Posterior Poisson point process intensity measure and total variation stability -/

section PosteriorPPPIntensity

/-- The intensity measure $\Lambda = \gamma \mu$ of a Poisson point process driven by expected
point count $\gamma \ge 0$ and spatial sampling measure $\mu$. -/
noncomputable def posteriorPPPIntensity {X : Type*} [MeasurableSpace X]
    (γ : ℝ) (μ : Measure X) : Measure X :=
  ENNReal.ofReal γ • μ

/-- Unfolding equation for `posteriorPPPIntensity`. -/
theorem posteriorPPPIntensity_def {X : Type*} [MeasurableSpace X] (γ : ℝ) (μ : Measure X) :
    posteriorPPPIntensity γ μ = ENNReal.ofReal γ • μ := by rfl

/-- Evaluation of `posteriorPPPIntensity` on a set. -/
@[simp, grind =]
theorem posteriorPPPIntensity_apply {X : Type*} [MeasurableSpace X]
    (γ : ℝ) (μ : Measure X) (s : Set X) :
    posteriorPPPIntensity γ μ s = ENNReal.ofReal γ * μ s := by rfl

/-- Scaling a finite measure by a real scalar produces a finite measure. -/
theorem isFiniteMeasure_posteriorPPPIntensity {X : Type*} [MeasurableSpace X]
    (γ : ℝ) (μ : Measure X) [IsFiniteMeasure μ] :
    IsFiniteMeasure (posteriorPPPIntensity γ μ) :=
  ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)⟩

private lemma tvDist_nnreal_smul_le {X : Type*} [MeasurableSpace X]
    (c : ℝ≥0) (μ₁ μ₂ : Measure X) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    tvDist ((c : ℝ≥0∞) • μ₁) ((c : ℝ≥0∞) • μ₂) ≤ (c : ℝ) * tvDist μ₁ μ₂ := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have hμ : μ₁ = μ₂ := by
      ext s _
      simp [Set.eq_empty_of_isEmpty s]
    subst hμ; simp
  · have hfin₁ : IsFiniteMeasure ((c : ℝ≥0∞) • μ₁) :=
      ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top μ₁ Set.univ)⟩
    have hfin₂ : IsFiniteMeasure ((c : ℝ≥0∞) • μ₂) :=
      ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top μ₂ Set.univ)⟩
    let topPart : Subtype (MeasurableSet (α := X)) := ⟨Set.univ, MeasurableSet.univ⟩
    have huniv_ne_bot : topPart ≠ ⊥ := by
      intro hbot
      obtain ⟨x₀⟩ := hX
      have : x₀ ∈ (⊥ : Subtype (MeasurableSet (α := X))).1 := hbot ▸ Set.mem_univ x₀
      exact this
    have : Nonempty (Finpartition topPart) := ⟨Finpartition.indiscrete huniv_ne_bot⟩
    rw [tvDist_eq_iSup_finPartition_abs]
    refine ciSup_le fun P ↦ ?_
    have hsum : ∑ p ∈ P.parts,
          |((c : ℝ≥0∞) • μ₁).real p - ((c : ℝ≥0∞) • μ₂).real p| =
        (c : ℝ) * ∑ p ∈ P.parts, |μ₁.real p - μ₂.real p| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have h1 : ((c : ℝ≥0∞) • μ₁).real p = (c : ℝ) * μ₁.real p := by
        simp [Measure.real, ENNReal.toReal_mul]
      have h2 : ((c : ℝ≥0∞) • μ₂).real p = (c : ℝ) * μ₂.real p := by
        simp [Measure.real, ENNReal.toReal_mul]
      rw [h1, h2, ← mul_sub, abs_mul, abs_of_nonneg c.coe_nonneg]
    rw [hsum, tvDist_eq_iSup_finPartition_abs]
    refine mul_le_mul_of_nonneg_left
      (le_ciSup (f := fun Q : Finpartition topPart ↦ ∑ p ∈ Q.parts, |μ₁.real p - μ₂.real p|)
        ?_ P) c.coe_nonneg
    refine ⟨μ₁.real Set.univ + μ₂.real Set.univ, ?_⟩
    rintro _ ⟨Q, rfl⟩
    calc ∑ p ∈ Q.parts, |μ₁.real p - μ₂.real p|
        ≤ ∑ p ∈ Q.parts, (μ₁.real p + μ₂.real p) :=
          Finset.sum_le_sum fun p _ ↦ (abs_sub _ _).trans_eq (by
            rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg])
      _ = ∑ p ∈ Q.parts, μ₁.real p + ∑ p ∈ Q.parts, μ₂.real p := Finset.sum_add_distrib
      _ ≤ μ₁.real Set.univ + μ₂.real Set.univ := by
          have hle_univ : ∀ (ν : Measure X) [IsFiniteMeasure ν],
              ∑ p ∈ Q.parts, ν.real p ≤ ν.real Set.univ := fun ν _ ↦ by
            have hdisj : (Q.parts : Set (Subtype (MeasurableSet (α := X)))).PairwiseDisjoint
                (fun p ↦ (p : Set X)) := fun p hp q hq hpq ↦
              disjoint_iff.mpr (congrArg Subtype.val (Q.disjoint hp hq hpq).eq_bot)
            have hsum_enn : (∑ p ∈ Q.parts, ν p) ≤ ν Set.univ := by
              rw [← measure_biUnion_finset hdisj fun p _ ↦ p.2]
              exact measure_mono (Set.subset_univ _)
            calc ∑ p ∈ Q.parts, ν.real p
                = (∑ p ∈ Q.parts, ν (p : Set X)).toReal := by
                    symm; rw [ENNReal.toReal_sum (by simp)]; rfl
              _ ≤ (ν Set.univ).toReal :=
                  ENNReal.toReal_mono (measure_ne_top ν Set.univ) hsum_enn
          exact add_le_add (hle_univ μ₁) (hle_univ μ₂)

/-- Scaling two finite measures $\mu_1, \mu_2$ by $\gamma \ge 0$ scales their normalized total
variation distance by at most $\gamma$:
$d_{\mathrm{TV}}(\gamma \mu_1, \gamma \mu_2) \le \gamma \, d_{\mathrm{TV}}(\mu_1, \mu_2)$. -/
theorem paperTvDist_posteriorIntensity_le {X : Type*} [MeasurableSpace X]
    {γ : ℝ} (hγ : 0 ≤ γ) (μ₁ μ₂ : Measure X)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    paperTvDist (posteriorPPPIntensity γ μ₁) (posteriorPPPIntensity γ μ₂) ≤
      γ * paperTvDist μ₁ μ₂ := by
  let c : ℝ≥0 := Real.toNNReal γ
  have hc_coe : (c : ℝ) = γ := Real.coe_toNNReal γ hγ
  have hc_enn : (c : ℝ≥0∞) = ENNReal.ofReal γ := rfl
  rw [paperTvDist_def, paperTvDist_def, posteriorPPPIntensity_def, posteriorPPPIntensity_def,
    ← hc_enn]
  have hle := tvDist_nnreal_smul_le c μ₁ μ₂
  rw [hc_coe] at hle
  calc (1 / 2) * tvDist ((c : ℝ≥0∞) • μ₁) ((c : ℝ≥0∞) • μ₂)
      ≤ (1 / 2) * (γ * tvDist μ₁ μ₂) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = γ * ((1 / 2) * tvDist μ₁ μ₂) := by ring

/-- Convergence of the approximate posterior Poisson point process intensity measures
$\tilde{\Lambda}_N = \gamma \tilde{\mu}^u_N$ to $\Lambda = \gamma \mu^u$ in total variation
distance as $N \to \infty$ whenever $\psi(N) \to 0$. -/
theorem tendsto_paperTvDist_posteriorIntensity
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [MeasurableSpace X] [BorelSpace X]
    {μ_pr : Measure X} [IsProbabilityMeasure μ_pr]
    (hF : ∃ c > 0, Integrable (fun θ : X ↦ Real.exp (c * ‖θ‖ ^ 2)) μ_pr)
    {Φ : X → Y → ℝ} {Φ_tilde : ℕ → X → Y → ℝ} {ψ : ℕ → ℝ}
    (hΦ : HasSubquadGrowthAndLocalBound Φ)
    (hΦ_tilde : HasUniformSubquadGrowthAndLocalBound Φ_tilde)
    (u : Y)
    (happrox : IsPotentialApproxAt Φ Φ_tilde ψ u)
    (hΦ_meas : Measurable (fun θ ↦ Φ θ u))
    (hΦ_tilde_meas : ∀ N : ℕ, Measurable (fun θ ↦ Φ_tilde N θ u))
    (hψ_tendsto : Tendsto ψ atTop (𝓝 0))
    {γ : ℝ} (hγ : 0 ≤ γ) :
    Tendsto (fun N ↦
      paperTvDist
        (posteriorPPPIntensity γ (approxBayesianPosterior μ_pr Φ_tilde N u))
        (posteriorPPPIntensity γ (bayesianPosterior μ_pr Φ u)))
      atTop (𝓝 0) := by
  obtain ⟨c, hc, hFc⟩ := hF
  obtain ⟨C, _, hC⟩ :=
    stuart_hellinger_and_tv_convergence ⟨c, hc, hFc⟩ hΦ hΦ_tilde u happrox
      hΦ_meas hΦ_tilde_meas
  have hL : Integrable (fun θ ↦ Real.exp (-Φ θ u)) μ_pr :=
    integrable_exp_neg_of_subquad ⟨c, hc, hFc⟩ hΦ u hΦ_meas
  have hpost : IsProbabilityMeasure (bayesianPosterior μ_pr Φ u) :=
    isProbabilityMeasure_gibbsPosterior hL
  refine squeeze_zero (fun _ ↦ paperTvDist_nonneg _ _) (fun N ↦ ?_)
    (by simpa using hψ_tendsto.const_mul (γ * (√2 * C)))
  have hL_N : Integrable (fun θ ↦ Real.exp (-Φ_tilde N θ u)) μ_pr :=
    integrable_exp_neg_of_subquad ⟨c, hc, hFc⟩ (hΦ_tilde.hasSubquadGrowthAndLocalBound N)
      u (hΦ_tilde_meas N)
  have hpost_N : IsProbabilityMeasure (approxBayesianPosterior μ_pr Φ_tilde N u) :=
    isProbabilityMeasure_gibbsPosterior hL_N
  calc paperTvDist
        (posteriorPPPIntensity γ (approxBayesianPosterior μ_pr Φ_tilde N u))
        (posteriorPPPIntensity γ (bayesianPosterior μ_pr Φ u))
      = paperTvDist
          (posteriorPPPIntensity γ (bayesianPosterior μ_pr Φ u))
          (posteriorPPPIntensity γ (approxBayesianPosterior μ_pr Φ_tilde N u)) :=
        paperTvDist_comm _ _
    _ ≤ γ * paperTvDist (bayesianPosterior μ_pr Φ u)
          (approxBayesianPosterior μ_pr Φ_tilde N u) :=
        paperTvDist_posteriorIntensity_le hγ _ _
    _ ≤ γ * (√2 * C * ψ N) :=
        mul_le_mul_of_nonneg_left (hC N).2 hγ
    _ = γ * (√2 * C) * ψ N := by ring

end PosteriorPPPIntensity

end Papers.arxiv_2510_05994
