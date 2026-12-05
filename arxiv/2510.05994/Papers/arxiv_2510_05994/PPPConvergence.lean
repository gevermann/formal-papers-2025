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

public import Papers.arxiv_2510_05994.PointProcess
public import Papers.arxiv_2510_05994.BayesianPosterior
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Poisson.Transforms

/-!
# Convergence of Posterior Poisson Point Processes and Mixture Sampling

Formalization of Sections 3 and 4 of Deng, Wang, Yang, and Guan (*A novel viewpoint for Bayesian
inversion based on the Poisson point process*, `arXiv:2510.05994`, `Poisson_v1.tex`, lines
449–569):
- **Theorem 3.2**: sharp total variation pairing bound
  $|\int f\,\mathrm{d}\mu_1 - \int f\,\mathrm{d}\mu_2| \le 2\|f\|_\infty
  d_{\mathrm{TV}}(\mu_1, \mu_2)$ and weak convergence of approximate posterior PPP intensities
  $\tilde{\Lambda}_N \to \Lambda$ in `FiniteMeasure X`.
- **Theorem 3.3 (eqs. (10)–(11))**: convergence of joint finite-dimensional count Laplace
  transforms and convergence in distribution of disjoint-set count vectors.
- **Theorem 3.4 (eq. (11))**: convergence of Laplace functionals
  $\mathbb{E}[\exp(-\int f\,\mathrm{d}\tilde{\eta}_N)] \to
  \mathbb{E}[\exp(-\int f\,\mathrm{d}\eta)]$ and weak convergence in distribution of linear
  functionals $\int f\,\mathrm{d}\tilde{\eta}_N \to_d \int f\,\mathrm{d}\eta$ for all
  $f \in C_b(X)$.
- **Intensity Radon–Nikodym densities & a.s. $\sigma$-finiteness and $s$-finiteness
  (eqs. (12)–(13))**: formulas for $\mathrm{d}\Lambda/\mathrm{d}\mu_{\mathrm{pr}}$ and
  $\mathrm{d}\Lambda/\mathrm{d}\nu$, plus almost-sure $\sigma$-finiteness and $s$-finiteness of the
  posterior PPP.
- **Gaussian mixture superposition & Algorithm 2 (eqs. (14)–(16))**: superposition of independent
  component PPPs and weighted Expectation–Maximization (EM) updates with simplex and
  positive-semidefiniteness guarantees.

## Formalization Notes

* **Theorem 3.2 (`\label{thmvogue}`, lines 454–460)**: under the paper's normalization
  $d_{\mathrm{TV}}(\mu, \nu) = \frac{1}{2}|\mu - \nu|(X) \in [0, 1]$ on probability measures,
  the sharp constant in $|\int f\,\mathrm{d}\tilde{\Lambda}_N - \int f\,\mathrm{d}\Lambda| \le
  C \|f\|_\infty d_{\mathrm{TV}}(\tilde{\Lambda}_N, \Lambda)$ is $C = 2$ (attained for
  $\mu_1 = \delta_0, \mu_2 = \delta_1$ and $f(0) = 1, f(1) = -1$), rather than $1$.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2510_05994

/-! ### Total variation integral bound and weak convergence of intensities -/

section WeakIntensityConvergence

private lemma integrable_exp_neg_potential_of_subquad {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [MeasurableSpace X]
    {μ_pr : Measure X}
    (hF : ∃ c > 0, Integrable (fun θ : X ↦ Real.exp (c * ‖θ‖ ^ 2)) μ_pr)
    {Φ : X → Y → ℝ} (hΦ : HasSubquadGrowthAndLocalBound Φ) (u : Y)
    (hΦ_meas : Measurable (fun θ ↦ Φ θ u)) :
    Integrable (fun θ ↦ Real.exp (-Φ θ u)) μ_pr := by
  obtain ⟨c, hc, hFc⟩ := hF
  obtain ⟨M, hM⟩ := (hasSubquadGrowthAndLocalBound_iff.mp hΦ).1 c hc (‖u‖ + 1) (by positivity)
  refine (hFc.const_mul (Real.exp (-M))).mono'
    (Real.measurable_exp.comp hΦ_meas.neg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [hM θ u (lt_add_one ‖u‖)])

/-- Total variation upper bound on the difference of integrals of a bounded measurable function
against two finite measures, with the sharp factor `2` for `paperTvDist`. -/
theorem abs_integral_sub_integral_le_two_mul_paperTvDist_of_measurable
    {X : Type*} [MeasurableSpace X]
    (μ₁ μ₂ : Measure X) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hf_bound : ∀ x, |f x| ≤ B) :
    |∫ θ, f θ ∂μ₁ - ∫ θ, f θ ∂μ₂| ≤ 2 * B * paperTvDist μ₁ μ₂ := by
  let ν : Measure X := μ₁ + μ₂
  have h1_ac : μ₁ ≪ ν := (Measure.le_add_right le_rfl).absolutelyContinuous
  have h2_ac : μ₂ ≪ ν := (Measure.le_add_left le_rfl).absolutelyContinuous
  let d₁ : X → ℝ := fun θ ↦ (μ₁.rnDeriv ν θ).toReal
  let d₂ : X → ℝ := fun θ ↦ (μ₂.rnDeriv ν θ).toReal
  have hbound : ∀ x, ‖f x‖ ≤ B := fun x ↦ by simpa [Real.norm_eq_abs] using hf_bound x
  have hf_int1 : Integrable f μ₁ :=
    Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall hbound)
  have hf_int2 : Integrable f μ₂ :=
    Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall hbound)
  have hprod₁ : Integrable (fun θ ↦ d₁ θ * f θ) ν := by
    simpa [d₁, smul_eq_mul] using (integrable_rnDeriv_smul_iff h1_ac).mpr hf_int1
  have hprod₂ : Integrable (fun θ ↦ d₂ θ * f θ) ν := by
    simpa [d₂, smul_eq_mul] using (integrable_rnDeriv_smul_iff h2_ac).mpr hf_int2
  have hint (μ : Measure X) [IsFiniteMeasure μ] (hac : μ ≪ ν) :
      ∫ θ, f θ ∂μ = ∫ θ, (μ.rnDeriv ν θ).toReal * f θ ∂ν := by
    conv_lhs => rw [← μ.withDensity_rnDeriv_eq ν hac]
    rw [integral_withDensity_eq_integral_toReal_smul (μ.measurable_rnDeriv ν)
      (μ.rnDeriv_lt_top ν)]
    simp [smul_eq_mul]
  have hsub : ∫ θ, f θ ∂μ₁ - ∫ θ, f θ ∂μ₂ = ∫ θ, (d₁ θ - d₂ θ) * f θ ∂ν := by
    rw [hint μ₁ h1_ac, hint μ₂ h2_ac, ← integral_sub hprod₁ hprod₂]
    exact integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by ring)
  have hdiff_int : Integrable (fun θ ↦ |(d₁ θ - d₂ θ) * f θ|) ν :=
    ((hprod₁.sub hprod₂).abs).congr
      (Filter.Eventually.of_forall fun θ ↦ by dsimp; rw [← sub_mul])
  rw [hsub, paperTvDist_eq_integral_rnDeriv h1_ac h2_ac]
  calc |∫ θ, (d₁ θ - d₂ θ) * f θ ∂ν|
      ≤ ∫ θ, |(d₁ θ - d₂ θ) * f θ| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ θ, B * |d₁ θ - d₂ θ| ∂ν :=
        integral_mono hdiff_int
          ((Measure.integrable_toReal_rnDeriv.sub
            Measure.integrable_toReal_rnDeriv).abs.const_mul B) fun θ ↦ by
          rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hf_bound θ) (abs_nonneg _)
    _ = B * ∫ θ, |d₁ θ - d₂ θ| ∂ν := integral_const_mul B _
    _ = 2 * B * ((1 / 2) * ∫ θ, |d₁ θ - d₂ θ| ∂ν) := by ring

/-- Sharp total variation integral bound for bounded continuous test functions `f : X →ᵇ ℝ`:
$|\int f\,\mathrm{d}\mu_1 - \int f\,\mathrm{d}\mu_2| \le
2 \|f\|_\infty d_{\mathrm{TV}}(\mu_1, \mu_2)$. -/
theorem abs_integral_sub_integral_le_two_mul_paperTvDist
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ₁ μ₂ : Measure X) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (f : X →ᵇ ℝ) :
    |∫ θ, f θ ∂μ₁ - ∫ θ, f θ ∂μ₂| ≤ 2 * ‖f‖ * paperTvDist μ₁ μ₂ :=
  abs_integral_sub_integral_le_two_mul_paperTvDist_of_measurable μ₁ μ₂ f.continuous.measurable
    fun θ ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm θ

/-- Convergence of integrals of every bounded continuous test function against the approximate
posterior PPP intensities $\tilde{\Lambda}_N = \gamma \tilde{\mu}^u_N$ to that against
$\Lambda = \gamma \mu^u$. -/
theorem tendsto_integral_posteriorIntensity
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
    {γ : ℝ} (hγ : 0 ≤ γ) (f : X →ᵇ ℝ) :
    Tendsto (fun N ↦
      ∫ θ, f θ ∂posteriorPPPIntensity γ (approxBayesianPosterior μ_pr Φ_tilde N u))
      atTop (𝓝 (∫ θ, f θ ∂posteriorPPPIntensity γ (bayesianPosterior μ_pr Φ u))) := by
  have hL := integrable_exp_neg_potential_of_subquad hF hΦ u hΦ_meas
  have hpost : IsProbabilityMeasure (bayesianPosterior μ_pr Φ u) := by
    rw [bayesianPosterior_def]; exact isProbabilityMeasure_gibbsPosterior hL
  have _ := isFiniteMeasure_posteriorPPPIntensity γ (bayesianPosterior μ_pr Φ u)
  have htv := tendsto_paperTvDist_posteriorIntensity hF hΦ hΦ_tilde u happrox
    hΦ_meas hΦ_tilde_meas hψ_tendsto hγ
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun N ↦ ?_)
    (by simpa using htv.const_mul (2 * ‖f‖))
  have hL_N := integrable_exp_neg_potential_of_subquad hF
    (hΦ_tilde.hasSubquadGrowthAndLocalBound N) u (hΦ_tilde_meas N)
  have hpost_N : IsProbabilityMeasure (approxBayesianPosterior μ_pr Φ_tilde N u) := by
    rw [approxBayesianPosterior_def]; exact isProbabilityMeasure_gibbsPosterior hL_N
  have _ := isFiniteMeasure_posteriorPPPIntensity γ (approxBayesianPosterior μ_pr Φ_tilde N u)
  rw [Real.dist_eq]
  exact abs_integral_sub_integral_le_two_mul_paperTvDist _ _ f

/-- Weak convergence of the finite intensity measures
$\tilde{\Lambda}_N = \gamma \tilde{\mu}^u_N \to \Lambda = \gamma \mu^u$ in `FiniteMeasure X`. -/
theorem tendsto_posteriorIntensity_finiteMeasure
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
    Tendsto
      (fun N : ℕ ↦
        (show FiniteMeasure X from
          have : IsProbabilityMeasure (approxBayesianPosterior μ_pr Φ_tilde N u) := by
            have hL_N := integrable_exp_neg_potential_of_subquad hF
              (hΦ_tilde.hasSubquadGrowthAndLocalBound N) u (hΦ_tilde_meas N)
            rw [approxBayesianPosterior_def]; exact isProbabilityMeasure_gibbsPosterior hL_N
          ⟨posteriorPPPIntensity γ (approxBayesianPosterior μ_pr Φ_tilde N u),
            isFiniteMeasure_posteriorPPPIntensity γ _⟩))
      atTop
      (𝓝 (show FiniteMeasure X from
        have : IsProbabilityMeasure (bayesianPosterior μ_pr Φ u) := by
          have hL := integrable_exp_neg_potential_of_subquad hF hΦ u hΦ_meas
          rw [bayesianPosterior_def]; exact isProbabilityMeasure_gibbsPosterior hL
        ⟨posteriorPPPIntensity γ (bayesianPosterior μ_pr Φ u),
          isFiniteMeasure_posteriorPPPIntensity γ _⟩)) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  exact fun f ↦ tendsto_integral_posteriorIntensity hF hΦ hΦ_tilde u happrox
    hΦ_meas hΦ_tilde_meas hψ_tendsto hγ f

end WeakIntensityConvergence

/-! ### Finite-dimensional count Laplace transforms and convergence in distribution -/

section FiniteDimCountConvergence

private lemma tendsto_finset_prod_real {ι : Type*}
    (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun N ↦ ∏ i ∈ s, f i N) atTop (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Joint independent Poisson law of natural-valued count vectors on pairwise disjoint
measurable sets of finite intensity. -/
theorem hasLaw_natFloor_counts
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {η : Ω → Measure X} {Λ : Measure X} [IsFiniteMeasure Λ]
    (hη : TauCeti.Probability.IsPoissonRandomMeasure P η Λ)
    {k : ℕ} {A : Fin k → Set X} (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (Disjoint on A)) :
    HasLaw (fun ω (i : Fin k) ↦ ⌊(η ω (A i)).toNNReal⌋₊)
      (Measure.pi fun i ↦ poissonMeasure (Λ (A i)).toNNReal) P := by
  let _ := hη.isProbabilityMeasure
  have hind : iIndepFun (fun (i : Fin k) ω ↦ ⌊(η ω (A i)).toNNReal⌋₊) P :=
    (hη.iIndepFun hA (fun i ↦ measure_lt_top Λ (A i)) hdisj).comp
      (fun _ x ↦ ⌊x.toNNReal⌋₊) fun _ ↦ Nat.measurable_floor.comp ENNReal.measurable_toNNReal
  exact iIndepFun.hasLaw_pi
    (fun i ↦ hη.hasLaw_natFloor (hA i) (measure_lt_top Λ (A i))) hind

/-- Joint Laplace transform of Poisson random measure counts on a finite family of pairwise
disjoint measurable sets of finite intensity. -/
theorem laplaceTransform_poisson_counts_eq
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {η : Ω → Measure X} {Λ : Measure X} [IsFiniteMeasure Λ]
    (hη : TauCeti.Probability.IsPoissonRandomMeasure P η Λ)
    {k : ℕ} {A : Fin k → Set X} (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (Disjoint on A)) (t : Fin k → ℝ≥0) :
    ∫ ω, Real.exp (-∑ i : Fin k, (t i : ℝ) * (η ω (A i)).toReal) ∂P =
      ∏ i : Fin k, Real.exp ((Λ (A i)).toReal * (Real.exp (-(t i : ℝ)) - 1)) := by
  let _ := hη.isProbabilityMeasure
  have hlaw := hasLaw_natFloor_counts hη hA hdisj
  have hae : ∀ᵐ ω ∂P, ∀ i : Fin k, (⌊(η ω (A i)).toNNReal⌋₊ : ℝ≥0∞) = η ω (A i) :=
    ae_all_iff.mpr fun i ↦ hη.ae_natCast_natFloor_eq (hA i) (measure_lt_top Λ (A i))
  have hcongr : (fun ω ↦ Real.exp (-∑ i : Fin k, (t i : ℝ) * (η ω (A i)).toReal)) =ᵐ[P]
      fun ω ↦ Real.exp (-∑ i : Fin k, (t i : ℝ) * (⌊(η ω (A i)).toNNReal⌋₊ : ℝ)) := by
    filter_upwards [hae] with ω hω
    congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← hω i]; simp
  rw [integral_congr_ae hcongr]
  change ∫ ω, ((fun z : Fin k → ℕ ↦ Real.exp (-∑ i : Fin k, (t i : ℝ) * (z i : ℝ))) ∘
      (fun ω (i : Fin k) ↦ ⌊(η ω (A i)).toNNReal⌋₊)) ω ∂P = _
  rw [hlaw.integral_comp Measurable.of_discrete.aestronglyMeasurable]
  have hmgf : ∫ z : Fin k → ℕ, Real.exp (-∑ i : Fin k, (t i : ℝ) * (z i : ℝ))
      ∂(Measure.pi fun i ↦ poissonMeasure (Λ (A i)).toNNReal) =
      mgf (fun z : Fin k → ℕ ↦ ∑ i : Fin k, (t i : ℝ) * (z i : ℝ))
        (Measure.pi fun i ↦ poissonMeasure (Λ (A i)).toNNReal) (-1) := by
    simp only [mgf, neg_one_mul]
  rw [hmgf, TauCeti.Probability.mgf_sum_mul_natCast_pi_poissonMeasure, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [neg_one_mul]
  rfl

private lemma tendsto_measureReal_apply
    {X : Type*} [MeasurableSpace X]
    {Λ_tilde : ℕ → Measure X} [∀ N, IsFiniteMeasure (Λ_tilde N)]
    {Λ : Measure X} [IsFiniteMeasure Λ]
    (hΛ : Tendsto (fun N ↦ paperTvDist (Λ_tilde N) Λ) atTop (𝓝 0))
    {B : Set X} (hB : MeasurableSet B) :
    Tendsto (fun N ↦ (Λ_tilde N B).toReal) atTop (𝓝 (Λ B).toReal) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun N ↦ ?_) (by simpa using hΛ.const_mul 2)
  rw [Real.dist_eq]
  calc |(Λ_tilde N B).toReal - (Λ B).toReal|
      ≤ tvDist (Λ_tilde N) Λ := MeasureTheory.abs_measureReal_sub_le_tvDist hB
    _ = 2 * paperTvDist (Λ_tilde N) Λ := by rw [paperTvDist_def]; ring

/-- Convergence of the joint Laplace transform of Poisson random measure counts on pairwise
disjoint measurable sets when `paperTvDist (Λ_tilde N) Λ → 0`. -/
theorem laplaceTransform_poisson_counts_tendsto
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {Λ_tilde : ℕ → Measure X} [∀ N, IsFiniteMeasure (Λ_tilde N)]
    {Λ : Measure X} [IsFiniteMeasure Λ]
    (hΛ : Tendsto (fun N ↦ paperTvDist (Λ_tilde N) Λ) atTop (𝓝 0))
    {η_tilde : ℕ → Ω → Measure X}
    (hη_tilde : ∀ N : ℕ, TauCeti.Probability.IsPoissonRandomMeasure P (η_tilde N) (Λ_tilde N))
    {k : ℕ} {A : Fin k → Set X} (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (Disjoint on A)) (t : Fin k → ℝ≥0) :
    Tendsto (fun N ↦ ∫ ω, Real.exp (-∑ i : Fin k, (t i : ℝ) * (η_tilde N ω (A i)).toReal) ∂P)
      atTop (𝓝 (∏ i : Fin k, Real.exp ((Λ (A i)).toReal * (Real.exp (-(t i : ℝ)) - 1)))) := by
  simp_rw [fun N ↦ laplaceTransform_poisson_counts_eq (hη_tilde N) hA hdisj t]
  exact tendsto_finset_prod_real Finset.univ fun i _ ↦
    Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_measureReal_apply hΛ (hA i)).mul_const (Real.exp (-(t i : ℝ)) - 1))

private lemma tendsto_integral_pi_poissonMeasure
    {k : ℕ} {r_tilde : ℕ → Fin k → ℝ≥0} {r : Fin k → ℝ≥0}
    (hr : ∀ i : Fin k, Tendsto (fun N ↦ (r_tilde N i : ℝ)) atTop (𝓝 (r i : ℝ)))
    (g : (Fin k → ℕ) →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ z : Fin k → ℕ, g z ∂(Measure.pi fun i ↦ poissonMeasure (r_tilde N i)))
      atTop (𝓝 (∫ z : Fin k → ℕ, g z ∂(Measure.pi fun i ↦ poissonMeasure (r i)))) := by
  have hint_eq (s : Fin k → ℝ≥0) :
      ∫ z : Fin k → ℕ, g z ∂(Measure.pi fun i ↦ poissonMeasure (s i)) =
        ∑' z : Fin k → ℕ, (∏ i : Fin k, (poissonMeasure (s i) {z i}).toReal) * g z := by
    rw [integral_countable (f := g) (μ := Measure.pi fun i ↦ poissonMeasure (s i))
      (g.integrable _)]
    refine tsum_congr fun z ↦ ?_
    rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod, smul_eq_mul]
  simp_rw [hint_eq]
  have hbdd : ∀ i : Fin k, ∃ R : ℝ≥0, ∀ N : ℕ, r_tilde N i ≤ R := by
    intro i
    obtain ⟨M, hM⟩ := (hr i).isBoundedUnder_le
    rw [Filter.eventually_map, Filter.eventually_atTop] at hM
    obtain ⟨N₀, hN₀⟩ := hM
    let R₀ : ℝ := max M ((Finset.range (N₀ + 1)).sup' (by simp) fun N ↦ (r_tilde N i : ℝ))
    refine ⟨R₀.toNNReal, fun N ↦ ?_⟩
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_trans NNReal.zero_le_coe
      ((le_max_right _ _).trans' (Finset.le_sup' (f := fun n ↦ (r_tilde n i : ℝ))
        (Finset.mem_range.mpr (Nat.zero_lt_succ N₀)))))]
    by_cases hN : N₀ ≤ N
    · exact (hN₀ N hN).trans (le_max_left _ _)
    · push Not at hN
      exact (Finset.le_sup' (f := fun n ↦ (r_tilde n i : ℝ))
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hN))).trans (le_max_right _ _)
  choose R_vec hR_vec using hbdd
  let R : ℝ≥0 := Finset.univ.sup R_vec
  have hR (i : Fin k) (N : ℕ) : r_tilde N i ≤ R :=
    (hR_vec i N).trans (Finset.le_sup (Finset.mem_univ i))
  let dom : (Fin k → ℕ) → ℝ := fun z ↦
    (Real.exp (R : ℝ) ^ k * ‖g‖) * ((Measure.pi fun _ : Fin k ↦ poissonMeasure R) {z}).toReal
  have hdom_sum : Summable dom := by
    let μR : Measure (Fin k → ℕ) := Measure.pi fun _ : Fin k ↦ poissonMeasure R
    have hsum_int : Integrable (fun _ : Fin k → ℕ ↦ (1 : ℝ))
        (Measure.sum fun z : Fin k → ℕ ↦ μR {z} • Measure.dirac z) := by
      rw [Measure.sum_smul_dirac]; exact integrable_const (1 : ℝ)
    have hprob : Summable fun z : Fin k → ℕ ↦ (μR {z}).toReal := by
      simpa [integral_smul_measure, integral_dirac, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        using (integrable_sum_measure_iff.mp hsum_int).2
    exact hprob.mul_left _
  refine tendsto_tsum_of_dominated_convergence hdom_sum (fun z ↦ ?_)
    (Filter.Eventually.of_forall fun N z ↦ ?_)
  · refine (tendsto_finset_prod_real Finset.univ fun i _ ↦ ?_).mul_const (g z)
    simp only [poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity :
      0 ≤ Real.exp (-(r_tilde _ i : ℝ)) * (r_tilde _ i : ℝ) ^ z i / (z i).factorial),
      ENNReal.toReal_ofReal (by positivity :
      0 ≤ Real.exp (-(r i : ℝ)) * (r i : ℝ) ^ z i / (z i).factorial)]
    exact ((Real.continuous_exp.continuousAt.tendsto.comp (hr i).neg).mul
      ((hr i).pow (z i))).div_const _
  · rw [Real.norm_eq_abs, abs_mul]
    have hprod_le :
        |∏ i : Fin k, (poissonMeasure (r_tilde N i) {z i}).toReal| ≤
          Real.exp (R : ℝ) ^ k * ((Measure.pi fun _ : Fin k ↦ poissonMeasure R) {z}).toReal := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg),
        Measure.pi_singleton, ENNReal.toReal_prod,
        show Real.exp (R : ℝ) ^ k = ∏ _ : Fin k, Real.exp (R : ℝ) by simp,
        ← Finset.prod_mul_distrib]
      have hterm_le (i : Fin k) :
          (poissonMeasure (r_tilde N i) {z i}).toReal ≤
            Real.exp (R : ℝ) * (poissonMeasure R {z i}).toReal := by
        simp only [poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity :
          0 ≤ Real.exp (-(r_tilde N i : ℝ)) * (r_tilde N i : ℝ) ^ z i / (z i).factorial),
          ENNReal.toReal_ofReal (by positivity :
          0 ≤ Real.exp (-(R : ℝ)) * (R : ℝ) ^ z i / (z i).factorial)]
        have hexp1 : Real.exp (-(r_tilde N i : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (r_tilde N i).coe_nonneg)
        have hpow : (r_tilde N i : ℝ) ^ z i ≤ (R : ℝ) ^ z i :=
          pow_le_pow_left₀ (r_tilde N i).coe_nonneg (NNReal.coe_le_coe.mpr (hR i N)) _
        have hnum : Real.exp (-(r_tilde N i : ℝ)) * (r_tilde N i : ℝ) ^ z i ≤
            Real.exp (R : ℝ) * (Real.exp (-(R : ℝ)) * (R : ℝ) ^ z i) := by
          calc Real.exp (-(r_tilde N i : ℝ)) * (r_tilde N i : ℝ) ^ z i
              ≤ 1 * (R : ℝ) ^ z i := mul_le_mul hexp1 hpow (by positivity) zero_le_one
            _ = Real.exp (R : ℝ) * (Real.exp (-(R : ℝ)) * (R : ℝ) ^ z i) := by
                rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        calc Real.exp (-(r_tilde N i : ℝ)) * (r_tilde N i : ℝ) ^ z i / (z i).factorial
            ≤ (Real.exp (R : ℝ) * (Real.exp (-(R : ℝ)) * (R : ℝ) ^ z i)) / (z i).factorial :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = Real.exp (R : ℝ) * (Real.exp (-(R : ℝ)) * (R : ℝ) ^ z i / (z i).factorial) := by ring
      clear_value dom
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact mul_le_mul (hterm_le a) ih (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
          (ENNReal.toReal_nonneg.trans (hterm_le a))
    calc |∏ i : Fin k, (poissonMeasure (r_tilde N i) {z i}).toReal| * |g z|
        ≤ (Real.exp (R : ℝ) ^ k *
            ((Measure.pi fun _ : Fin k ↦ poissonMeasure R) {z}).toReal) * ‖g‖ :=
          mul_le_mul hprod_le (by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm z)
            (abs_nonneg _) (by positivity)
      _ = dom z := by dsimp [dom]; ring

/-- Convergence in distribution in `ProbabilityMeasure (Fin k → ℕ)` of the natural-valued count
vectors `fun ω i ↦ ⌊(η_tilde N ω (A i)).toNNReal⌋₊` on pairwise disjoint measurable sets
`A : Fin k → Set X` whenever `paperTvDist (Λ_tilde N) Λ → 0`. -/
theorem tendstoInDistribution_counts
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {Λ_tilde : ℕ → Measure X} [∀ N, IsFiniteMeasure (Λ_tilde N)]
    {Λ : Measure X} [IsFiniteMeasure Λ]
    (hΛ : Tendsto (fun N ↦ paperTvDist (Λ_tilde N) Λ) atTop (𝓝 0))
    {η_tilde : ℕ → Ω → Measure X} {η : Ω → Measure X}
    (hη_tilde : ∀ N : ℕ, TauCeti.Probability.IsPoissonRandomMeasure P (η_tilde N) (Λ_tilde N))
    (hη : TauCeti.Probability.IsPoissonRandomMeasure P η Λ)
    {k : ℕ} {A : Fin k → Set X} (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (Disjoint on A)) :
    Tendsto
      (fun N ↦
        have : IsProbabilityMeasure
            (P.map (fun ω (i : Fin k) ↦ ⌊(η_tilde N ω (A i)).toNNReal⌋₊)) := by
          let _ := hη.isProbabilityMeasure
          exact (Measure.isProbabilityMeasure_map_iff (hasLaw_natFloor_counts (hη_tilde N)
            hA hdisj).aemeasurable).mpr inferInstance
        (P.map (fun ω (i : Fin k) ↦ ⌊(η_tilde N ω (A i)).toNNReal⌋₊)).toProbabilityMeasure)
      atTop
      (𝓝 (by
        have : IsProbabilityMeasure (P.map (fun ω (i : Fin k) ↦ ⌊(η ω (A i)).toNNReal⌋₊)) := by
          let _ := hη.isProbabilityMeasure
          exact (Measure.isProbabilityMeasure_map_iff
            (hasLaw_natFloor_counts hη hA hdisj).aemeasurable).mpr inferInstance
        exact (P.map (fun ω (i : Fin k) ↦ ⌊(η ω (A i)).toNNReal⌋₊)).toProbabilityMeasure)) := by
  let _ := hη.isProbabilityMeasure
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  simp only [Measure.coe_toProbabilityMeasure]
  have hlaw_N (N : ℕ) := hasLaw_natFloor_counts (hη_tilde N) hA hdisj
  have hlaw := hasLaw_natFloor_counts hη hA hdisj
  rw [hlaw.map_eq]
  refine (tendsto_integral_pi_poissonMeasure (fun i ↦ ?_) g).congr fun N ↦ by
    rw [(hlaw_N N).map_eq]
  exact tendsto_measureReal_apply hΛ (hA i)

end FiniteDimCountConvergence

/-! ### Laplace functional and weak convergence of linear functionals -/

section LaplaceFunctionalConvergence

private def approxBoundedContinuousIntegral {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (f : X →ᵇ ℝ) (ξ : Measure X) : ℝ :=
  (∫⁻ x, (f.nnrealPart x : ℝ≥0∞) ∂ξ).toReal - (∫⁻ x, ((-f).nnrealPart x : ℝ≥0∞) ∂ξ).toReal

private lemma measurable_approxBoundedContinuousIntegral {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (f : X →ᵇ ℝ) :
    Measurable (approxBoundedContinuousIntegral f) :=
  (ENNReal.measurable_toReal.comp (Measure.measurable_lintegral
    (BoundedContinuousFunction.measurable_coe_ennreal_comp f.nnrealPart))).sub
    (ENNReal.measurable_toReal.comp (Measure.measurable_lintegral
      (BoundedContinuousFunction.measurable_coe_ennreal_comp (-f).nnrealPart)))

private lemma approxBoundedContinuousIntegral_eq_integral {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (f : X →ᵇ ℝ) (ξ : Measure X)
    [IsFiniteMeasure ξ] :
    approxBoundedContinuousIntegral f ξ = ∫ x, f x ∂ξ := by
  change (∫⁻ x, (f.nnrealPart x : ℝ≥0∞) ∂ξ).toReal -
    (∫⁻ x, ((-f).nnrealPart x : ℝ≥0∞) ∂ξ).toReal = ∫ x, f x ∂ξ
  rw [BoundedContinuousFunction.integral_eq_integral_nnrealPart_sub,
    BoundedContinuousFunction.toReal_lintegral_coe_eq_integral,
    BoundedContinuousFunction.toReal_lintegral_coe_eq_integral]

/-- Almost-everywhere measurability of the linear functional `ω ↦ ∫ x, f x ∂η ω` for a Poisson
random measure `η` with finite intensity and a bounded continuous test function `f : X →ᵇ ℝ`. -/
theorem aemeasurable_integral_boundedContinuous_ppp
    {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    {P : Measure Ω} {η : Ω → Measure X} {Λ : Measure X} [IsFiniteMeasure Λ]
    (hη : TauCeti.Probability.IsPoissonRandomMeasure P η Λ) (f : X →ᵇ ℝ) :
    AEMeasurable (fun ω ↦ ∫ x, f x ∂η ω) P := by
  let _ := hη.isProbabilityMeasure
  refine ((measurable_approxBoundedContinuousIntegral f).comp hη.measurable).aemeasurable.congr ?_
  filter_upwards [hη.ae_lt_top MeasurableSet.univ (measure_lt_top Λ Set.univ)] with ω hω_fin
  have _ : IsFiniteMeasure (η ω) := ⟨hω_fin⟩
  exact approxBoundedContinuousIntegral_eq_integral f (η ω)

private lemma integral_finset_sum_dirac {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (s : Finset ℕ) (x : ℕ → X) (f : X →ᵇ ℝ) :
    ∫ y, f y ∂(∑ i ∈ s, Measure.dirac (x i)) = ∑ i ∈ s, f (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, integral_add_measure (f.integrable _) (f.integrable _),
      integral_dirac' f (x a) f.continuous.stronglyMeasurable, ih, Finset.sum_insert ha]

private lemma finset_prod_le_pow {ι : Type*} (s : Finset ι) {f : ι → ℝ} {B : ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfB : ∀ i ∈ s, f i ≤ B) :
    ∏ i ∈ s, f i ≤ B ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (hfB a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfB i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      ((hf0 a (Finset.mem_insert_self a s)).trans (hfB a (Finset.mem_insert_self a s)))

private lemma integral_pi_fin_prod
    {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {h : X → ℝ} (hh : Measurable h) {B : ℝ} (hB : 0 ≤ B) (hh_bound : ∀ x, |h x| ≤ B) :
    ∀ n : ℕ, ∫ y : Fin n → X, (∏ i : Fin n, h (y i)) ∂(Measure.pi fun _ ↦ μ) =
      (∫ x, h x ∂μ) ^ n
  | 0 => by
      rw [integral_unique]
      simp
  | n + 1 => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) 0
      let H : (Fin (n + 1) → X) → ℝ := fun y ↦ ∏ i : Fin (n + 1), h (y i)
      have hH_meas : Measurable H :=
        Finset.measurable_prod Finset.univ fun i _ ↦ hh.comp (measurable_pi_apply i)
      have hH_bound : ∀ y : Fin (n + 1) → X, |H y| ≤ B ^ (n + 1) := by
        intro y
        dsimp [H]
        rw [Finset.abs_prod]
        simpa using finset_prod_le_pow Finset.univ
          (fun i _ ↦ abs_nonneg (h (y i))) (fun i _ ↦ hh_bound (y i))
      have hfub :
          ∫ y : Fin (n + 1) → X, H y ∂(Measure.pi fun _ ↦ μ) =
            ∫ x₀ : X, (∫ w : Fin n → X, H (Fin.cons x₀ w) ∂(Measure.pi fun _ ↦ μ)) ∂μ := by
        rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm.integral_comp' H,
          integral_prod]
        · refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ ↦ ?_)
          refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
          dsimp [e]; rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
        · exact Integrable.of_bound (hH_meas.comp e.symm.measurable).aestronglyMeasurable
            (B ^ (n + 1)) (Filter.Eventually.of_forall fun p ↦ by
              rw [Real.norm_eq_abs]; exact hH_bound (e.symm p))
      rw [show (∫ y : Fin (n + 1) → X, (∏ i : Fin (n + 1), h (y i)) ∂(Measure.pi fun _ ↦ μ)) =
          ∫ y : Fin (n + 1) → X, H y ∂(Measure.pi fun _ ↦ μ) from rfl, hfub]
      have hcons : ∀ x₀ : X,
          (∫ w : Fin n → X, H (Fin.cons x₀ w) ∂(Measure.pi fun _ ↦ μ)) =
            h x₀ * (∫ x, h x ∂μ) ^ n := by
        intro x₀
        have hpt : (fun w : Fin n → X ↦ H (Fin.cons x₀ w)) =
            fun w : Fin n → X ↦ h x₀ * ∏ i : Fin n, h (w i) := by
          funext w; dsimp [H]; exact Fin.prod_univ_succ _
        rw [hpt, integral_const_mul, integral_pi_fin_prod μ hh hB hh_bound n]
      simp_rw [hcons]
      rw [integral_mul_const, pow_succ']

/-- Exponential Laplace identity
$\mathbb{E}[\exp(-\int_X f\,\mathrm{d}\eta)] = \exp(-\int_X (1 - e^{-f})\,\mathrm{d}\Lambda)$
for a Poisson random measure $\eta$ with finite intensity $\Lambda$ and every bounded continuous
test function $f : X \to_b \mathbb{R}$. -/
theorem integral_exp_neg_integral_boundedContinuous_eq
    {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    {P : Measure Ω} {η : Ω → Measure X} {Λ : Measure X} [IsFiniteMeasure Λ]
    (hη : TauCeti.Probability.IsPoissonRandomMeasure P η Λ)
    (f : X →ᵇ ℝ) :
    ∫ ω, Real.exp (-∫ x, f x ∂η ω) ∂P =
      Real.exp (-∫ x, (1 - Real.exp (-f x)) ∂Λ) := by
  let _ := hη.isProbabilityMeasure
  by_cases hΛ0 : Λ Set.univ = 0
  · have hΛ_zero : Λ = 0 := Measure.measure_univ_eq_zero.mp hΛ0
    have hlaw := hη.hasLaw_natFloor MeasurableSet.univ (measure_lt_top Λ Set.univ)
    have hlaw_dirac : P.map (fun ω ↦ ⌊(η ω Set.univ).toNNReal⌋₊) = Measure.dirac 0 := by
      simpa [hΛ0] using hlaw.map_eq
    have hae_floor_zero : ∀ᵐ ω ∂P, ⌊(η ω Set.univ).toNNReal⌋₊ = 0 := by
      rw [ae_iff]
      have hmeas_ne : MeasurableSet ({n : ℕ | n ≠ 0}) := MeasurableSet.of_discrete
      have hmap_ne :
          P {ω | ¬⌊(η ω Set.univ).toNNReal⌋₊ = 0} =
            (P.map (fun ω ↦ ⌊(η ω Set.univ).toNNReal⌋₊)) {n : ℕ | n ≠ 0} :=
        (Measure.map_apply_of_aemeasurable hlaw.aemeasurable hmeas_ne).symm
      rw [hmap_ne, hlaw_dirac, Measure.dirac_apply' _ hmeas_ne]
      simp
    have hae_eta_zero : ∀ᵐ ω ∂P, η ω = 0 := by
      filter_upwards [hae_floor_zero,
        hη.ae_natCast_natFloor_eq MeasurableSet.univ (measure_lt_top Λ Set.univ)] with ω hfl heq
      exact Measure.measure_univ_eq_zero.mp (by rw [← heq, hfl, Nat.cast_zero])
    have hcongr : (fun ω ↦ Real.exp (-∫ x, f x ∂η ω)) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hae_eta_zero] with ω hω
      simp [hω]
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul, hΛ_zero]
    simp
  · let r : ℝ≥0 := (Λ Set.univ).toNNReal
    let μ : Measure X := (Λ Set.univ)⁻¹ • Λ
    have hfin : Λ Set.univ ≠ ∞ := measure_ne_top Λ Set.univ
    have hμ_prob : IsProbabilityMeasure μ :=
      ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hΛ0 hfin]⟩
    have hr_eq : Λ = (r : ℝ≥0∞) • μ := by
      have hcoe : (r : ℝ≥0∞) = Λ Set.univ := ENNReal.coe_toNNReal hfin
      rw [hcoe, smul_smul, ENNReal.mul_inv_cancel hΛ0 hfin, one_smul]
    have hη' : TauCeti.Probability.IsPoissonRandomMeasure P η ((r : ℝ≥0∞) • μ) := hr_eq ▸ hη
    have hmap_η : P.map η = TauCeti.Probability.finitePoissonLaw r μ := by
      simpa using
        (hη'.identDistrib (TauCeti.Probability.isPoissonRandomMeasure_finitePoissonLaw r μ)).map_eq
    let Φ : Measure X → ℝ := fun ξ ↦ Real.exp (-approxBoundedContinuousIntegral f ξ)
    have hΦ_meas : Measurable Φ :=
      Real.measurable_exp.comp (measurable_approxBoundedContinuousIntegral f).neg
    have hcongr_ω : (fun ω ↦ Real.exp (-∫ x, f x ∂η ω)) =ᵐ[P] fun ω ↦ Φ (η ω) := by
      filter_upwards [hη.ae_lt_top MeasurableSet.univ (measure_lt_top Λ Set.univ)] with ω hω_fin
      have _ : IsFiniteMeasure (η ω) := ⟨hω_fin⟩
      dsimp [Φ]; rw [approxBoundedContinuousIntegral_eq_integral f (η ω)]
    have hsum_meas : Measurable fun p : ℕ × (ℕ → X) ↦
        ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i) :=
      measurable_from_prod_countable_right fun n ↦
        Finset.measurable_sum (Finset.range n) fun i _ ↦
          Measure.measurable_dirac.comp (measurable_pi_apply i)
    let F : ℕ × (ℕ → X) → ℝ := fun p ↦ Φ (∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i))
    have hF_meas : Measurable F := hΦ_meas.comp hsum_meas
    have hF_eq : ∀ (n : ℕ) (x : ℕ → X),
        F (n, x) = ∏ i : Fin n, Real.exp (-f (x i.val)) := by
      intro n x
      dsimp [F, Φ]
      rw [approxBoundedContinuousIntegral_eq_integral f _,
        integral_finset_sum_dirac (Finset.range n) x f,
        ← Finset.sum_neg_distrib, Real.exp_sum, Finset.prod_fin_eq_prod_range]
      exact Finset.prod_congr rfl fun m hm ↦ by rw [dite_eq_left (Finset.mem_range.mp hm)]
    have hdom_int : Integrable (fun p : ℕ × (ℕ → X) ↦ (Real.exp ‖f‖) ^ p.1)
        ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ μ)) := by
      have h1 : Integrable (fun n : ℕ ↦ (Real.exp ‖f‖) ^ n) (poissonMeasure r) :=
        integrable_poissonMeasure_iff.mpr (by
          simpa [Real.norm_of_nonneg (pow_nonneg (Real.exp_nonneg _) _)] using
            (TauCeti.Probability.hasSum_pow_poissonMeasure r (Real.exp ‖f‖)).summable)
      exact measurePreserving_fst.integrable_comp_of_integrable h1
    have hF_int : Integrable F ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ μ)) := by
      refine hdom_int.mono' hF_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
      rcases p with ⟨n, x⟩
      rw [hF_eq n x, Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)]
      simpa using finset_prod_le_pow (Finset.univ : Finset (Fin n))
        (fun i _ ↦ Real.exp_nonneg (-f (x i.val))) fun i _ ↦
          Real.exp_le_exp.mpr ((neg_le_abs (f (x i.val))).trans
            (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (x i.val)))
    have hlhs :
        ∫ ω, Real.exp (-∫ x, f x ∂η ω) ∂P =
          Real.exp ((r : ℝ) * ((∫ x, Real.exp (-f x) ∂μ) - 1)) := by
      rw [integral_congr_ae hcongr_ω,
        ← integral_map hη.measurable.aemeasurable hΦ_meas.aestronglyMeasurable,
        hmap_η, TauCeti.Probability.finitePoissonLaw_eq_map_prod_infinitePi,
        integral_map hsum_meas.aemeasurable hΦ_meas.aestronglyMeasurable,
        integral_prod _ hF_int]
      have hinner (n : ℕ) :
          (∫ x : ℕ → X, F (n, x) ∂(Measure.infinitePi fun _ : ℕ ↦ μ)) =
            (∫ x, Real.exp (-f x) ∂μ) ^ n := by
        have hind_inf :
            iIndepFun (fun k (x : ℕ → X) ↦ x k) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
          iIndepFun_infinitePi fun _ ↦ measurable_id
        have hproj : (Measure.infinitePi fun _ : ℕ ↦ μ).map
            (fun (x : ℕ → X) (i : Fin n) ↦ x i.val) = Measure.pi fun _ : Fin n ↦ μ :=
          ((hind_inf.precomp Fin.val_injective).hasLaw_pi fun (i : Fin n) ↦
            (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i.val).hasLaw).map_eq
        let G : (Fin n → X) → ℝ := fun y ↦ ∏ i : Fin n, Real.exp (-f (y i))
        have hG_meas : Measurable G :=
          Finset.measurable_prod Finset.univ fun i _ ↦
            (Real.measurable_exp.comp f.continuous.measurable.neg).comp (measurable_pi_apply i)
        have hproj_int :
            ∫ x : ℕ → X, G (fun (i : Fin n) ↦ x i.val) ∂(Measure.infinitePi fun _ : ℕ ↦ μ) =
              ∫ y : Fin n → X, G y ∂(Measure.pi fun _ : Fin n ↦ μ) := by
          rw [← hproj, integral_map
            (measurable_pi_iff.mpr fun (i : Fin n) ↦ measurable_pi_apply i.val).aemeasurable
            (hproj ▸ hG_meas.aestronglyMeasurable)]
        simp_rw [hF_eq n]
        rw [show (∫ x : ℕ → X, ∏ i : Fin n, Real.exp (-f (x i.val))
            ∂(Measure.infinitePi fun _ : ℕ ↦ μ)) =
            ∫ x : ℕ → X, G (fun (i : Fin n) ↦ x i.val) ∂(Measure.infinitePi fun _ : ℕ ↦ μ)
            from rfl, hproj_int]
        exact integral_pi_fin_prod μ (Real.measurable_exp.comp f.continuous.measurable.neg)
          (Real.exp_nonneg _) (fun x ↦ by
            dsimp; rw [abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.mpr ((neg_le_abs (f x)).trans
              (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x))) n
      simp_rw [hinner]
      simpa [TauCeti.Probability.pgf_def] using
        TauCeti.Probability.pgf_poissonMeasure r (∫ x, Real.exp (-f x) ∂μ)
    rw [hlhs]
    congr 1
    have hexp_int : Integrable (fun x : X ↦ Real.exp (-f x)) μ :=
      Integrable.of_bound
        (Real.measurable_exp.comp f.continuous.measurable.neg).aestronglyMeasurable
        (Real.exp ‖f‖) (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_exp.mpr ((neg_le_abs (f x)).trans
            (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)))
    have hsub_int : (∫ x, Real.exp (-f x) ∂μ) - 1 = -∫ x, (1 - Real.exp (-f x)) ∂μ := by
      have h1 : (1 : ℝ) = ∫ _ : X, (1 : ℝ) ∂μ := by simp
      conv_lhs => rw [h1]
      rw [← integral_sub hexp_int (integrable_const (1 : ℝ)), ← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
    have hΛ_int : ∫ x, (1 - Real.exp (-f x)) ∂Λ = (r : ℝ) * ∫ x, (1 - Real.exp (-f x)) ∂μ := by
      rw [hr_eq, integral_smul_measure]
      simp [smul_eq_mul]
    rw [hsub_int, hΛ_int]
    ring

/-- Convergence of the Laplace functional
$\mathbb{E}[\exp(-\int_X f\,\mathrm{d}\tilde{\eta}_N)] \to
\mathbb{E}[\exp(-\int_X f\,\mathrm{d}\eta)]$ for every bounded continuous function
$f : X \to_b \mathbb{R}$ when `paperTvDist (Λ_tilde N) Λ → 0`. -/
theorem tendsto_laplaceFunctional_boundedContinuous
    {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    {P : Measure Ω} {Λ_tilde : ℕ → Measure X} [∀ N, IsFiniteMeasure (Λ_tilde N)]
    {Λ : Measure X} [IsFiniteMeasure Λ]
    (hΛ : Tendsto (fun N ↦ paperTvDist (Λ_tilde N) Λ) atTop (𝓝 0))
    {η_tilde : ℕ → Ω → Measure X} {η : Ω → Measure X}
    (hη_tilde : ∀ N : ℕ, TauCeti.Probability.IsPoissonRandomMeasure P (η_tilde N) (Λ_tilde N))
    (hη : TauCeti.Probability.IsPoissonRandomMeasure P η Λ)
    (f : X →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ ω, Real.exp (-∫ x, f x ∂η_tilde N ω) ∂P)
      atTop (𝓝 (∫ ω, Real.exp (-∫ x, f x ∂η ω) ∂P)) := by
  simp_rw [fun N ↦ integral_exp_neg_integral_boundedContinuous_eq (hη_tilde N) f,
    integral_exp_neg_integral_boundedContinuous_eq hη f]
  let g : X →ᵇ ℝ :=
    { toFun := fun x ↦ 1 - Real.exp (-f x)
      continuous_toFun := continuous_const.sub (Real.continuous_exp.comp f.continuous.neg)
      map_bounded' := ⟨2 * (1 + Real.exp ‖f‖), fun x y ↦ by
        have hbd : ∀ z : X, |1 - Real.exp (-f z)| ≤ 1 + Real.exp ‖f‖ := fun z ↦ by
          have hexp_le : Real.exp (-f z) ≤ Real.exp ‖f‖ :=
            Real.exp_le_exp.mpr ((neg_le_abs (f z)).trans
              (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm z))
          calc |1 - Real.exp (-f z)|
              ≤ |(1 : ℝ)| + |Real.exp (-f z)| := abs_sub _ _
            _ = 1 + Real.exp (-f z) := by
                rw [abs_one, abs_of_pos (Real.exp_pos _)]
            _ ≤ 1 + Real.exp ‖f‖ := by linarith
        rw [Real.dist_eq]
        exact (abs_sub _ _).trans (by linarith [hbd x, hbd y])⟩ }
  have hg_tendsto : Tendsto (fun N ↦ ∫ x, g x ∂Λ_tilde N) atTop (𝓝 (∫ x, g x ∂Λ)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun N ↦ ?_)
      (by simpa using hΛ.const_mul (2 * ‖g‖))
    rw [Real.dist_eq]
    exact abs_integral_sub_integral_le_two_mul_paperTvDist (Λ_tilde N) Λ g
  exact (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp hg_tendsto

private lemma abs_integral_pi_sub_integral_pi_le
    {X : Type*} [MeasurableSpace X]
    (ν₁ ν₂ : Measure X) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    ∀ (n : ℕ) {H : (Fin n → X) → ℝ}, Measurable H → ∀ {B : ℝ}, 0 ≤ B →
      (∀ y, |H y| ≤ B) →
      |∫ y : Fin n → X, H y ∂(Measure.pi fun _ ↦ ν₁) -
        ∫ y : Fin n → X, H y ∂(Measure.pi fun _ ↦ ν₂)| ≤ 2 * (n : ℝ) * B * paperTvDist ν₁ ν₂
  | 0, H, _, _, _, _ => by
      have h0 (ν : Measure X) [IsProbabilityMeasure ν] :
          ∫ y : Fin 0 → X, H y ∂(Measure.pi fun _ ↦ ν) = H Fin.elim0 := by
        rw [integral_unique]; simp [Subsingleton.elim default Fin.elim0]
      simp [h0 ν₁, h0 ν₂]
  | n + 1, H, hH, B, hB, hHB => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) 0
      have hfub (ν : Measure X) [IsProbabilityMeasure ν] :
          ∫ y : Fin (n + 1) → X, H y ∂(Measure.pi fun _ ↦ ν) =
            ∫ x₀ : X, (∫ w : Fin n → X, H (Fin.cons x₀ w) ∂(Measure.pi fun _ ↦ ν)) ∂ν := by
        rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0).symm.integral_comp' H,
          integral_prod]
        · refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ ↦ ?_)
          refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
          dsimp [e]; rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
        · exact Integrable.of_bound (hH.comp e.symm.measurable).aestronglyMeasurable B
            (Filter.Eventually.of_forall fun p ↦ by
              rw [Real.norm_eq_abs]; exact hHB (e.symm p))
      rw [hfub ν₁, hfub ν₂]
      let g₁ : X → ℝ := fun x₀ ↦ ∫ w : Fin n → X, H (Fin.cons x₀ w) ∂(Measure.pi fun _ ↦ ν₁)
      let g₂ : X → ℝ := fun x₀ ↦ ∫ w : Fin n → X, H (Fin.cons x₀ w) ∂(Measure.pi fun _ ↦ ν₂)
      have hprod_meas : Measurable (fun p : X × (Fin n → X) ↦ H (Fin.cons p.1 p.2)) := by
        have heq : (fun p : X × (Fin n → X) ↦ H (Fin.cons p.1 p.2)) = H ∘ e.symm := by
          funext p; dsimp [e]; rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
        rw [heq]; exact hH.comp e.symm.measurable
      have hcons_meas (x₀ : X) : Measurable (fun w : Fin n → X ↦ H (Fin.cons x₀ w)) :=
        hprod_meas.comp (measurable_const.prodMk measurable_id)
      have hg₂_meas : Measurable g₂ := hprod_meas.stronglyMeasurable.integral_prod_right'.measurable
      have hg₁_meas : Measurable g₁ := hprod_meas.stronglyMeasurable.integral_prod_right'.measurable
      have hg_bdd (ν : Measure X) [IsProbabilityMeasure ν] (x₀ : X) :
          |∫ w : Fin n → X, H (Fin.cons x₀ w) ∂(Measure.pi fun _ ↦ ν)| ≤ B := by
        calc |∫ w : Fin n → X, H (Fin.cons x₀ w) ∂(Measure.pi fun _ ↦ ν)|
            ≤ ∫ w : Fin n → X, |H (Fin.cons x₀ w)| ∂(Measure.pi fun _ ↦ ν) :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _ : Fin n → X, B ∂(Measure.pi fun _ ↦ ν) :=
              integral_mono (Integrable.of_bound (hcons_meas x₀).aestronglyMeasurable B
                (Filter.Eventually.of_forall fun w ↦ by
                  simpa [Real.norm_eq_abs] using hHB _)).abs
                (integrable_const B) fun w ↦ hHB _
          _ = B := by simp
      have hg₁_int : Integrable g₁ ν₁ := Integrable.of_bound hg₁_meas.aestronglyMeasurable B
        (Filter.Eventually.of_forall fun x₀ ↦ by simpa [Real.norm_eq_abs] using hg_bdd ν₁ x₀)
      have hg₂_int : Integrable g₂ ν₁ := Integrable.of_bound hg₂_meas.aestronglyMeasurable B
        (Filter.Eventually.of_forall fun x₀ ↦ by simpa [Real.norm_eq_abs] using hg_bdd ν₂ x₀)
      have hterm1 : |∫ x₀, g₁ x₀ ∂ν₁ - ∫ x₀, g₂ x₀ ∂ν₁| ≤ 2 * (n : ℝ) * B * paperTvDist ν₁ ν₂ := by
        rw [← integral_sub hg₁_int hg₂_int]
        calc |∫ x₀, (g₁ x₀ - g₂ x₀) ∂ν₁|
            ≤ ∫ x₀, |g₁ x₀ - g₂ x₀| ∂ν₁ := abs_integral_le_integral_abs
          _ ≤ ∫ _ : X, (2 * (n : ℝ) * B * paperTvDist ν₁ ν₂) ∂ν₁ :=
              integral_mono (hg₁_int.sub hg₂_int).abs (integrable_const _) fun x₀ ↦
                abs_integral_pi_sub_integral_pi_le ν₁ ν₂ n (hcons_meas x₀) hB fun w ↦ hHB _
          _ = 2 * (n : ℝ) * B * paperTvDist ν₁ ν₂ := by simp
      calc |∫ x₀, g₁ x₀ ∂ν₁ - ∫ x₀, g₂ x₀ ∂ν₂|
          ≤ |∫ x₀, g₁ x₀ ∂ν₁ - ∫ x₀, g₂ x₀ ∂ν₁| + |∫ x₀, g₂ x₀ ∂ν₁ - ∫ x₀, g₂ x₀ ∂ν₂| :=
            abs_sub_le _ _ _
        _ ≤ 2 * (n : ℝ) * B * paperTvDist ν₁ ν₂ + 2 * B * paperTvDist ν₁ ν₂ :=
            add_le_add hterm1
              (abs_integral_sub_integral_le_two_mul_paperTvDist_of_measurable ν₁ ν₂ hg₂_meas
                (hg_bdd ν₂))
        _ = 2 * ((n + 1 : ℕ) : ℝ) * B * paperTvDist ν₁ ν₂ := by push_cast; ring

private lemma integral_boundedContinuous_ppp_eq_poisson_expectation
    {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    {P : Measure Ω} {η : Ω → Measure X} {γ : ℝ} (hγ : 0 ≤ γ)
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hη : TauCeti.Probability.IsPoissonRandomMeasure P η (posteriorPPPIntensity γ μ))
    (f : X →ᵇ ℝ) (g : ℝ →ᵇ ℝ) :
    ∫ x, g x ∂(P.map (fun ω ↦ ∫ y, f y ∂η ω)) =
      ∫ n : ℕ, (∫ y : Fin n → X, g (∑ i : Fin n, f (y i)) ∂(Measure.pi fun _ ↦ μ))
        ∂(poissonMeasure γ.toNNReal) := by
  let _ := hη.isProbabilityMeasure
  let r : ℝ≥0 := γ.toNNReal
  have hr_eq : posteriorPPPIntensity γ μ = (r : ℝ≥0∞) • μ := by
    rw [posteriorPPPIntensity_def, ENNReal.ofReal_eq_coe_nnreal hγ]
    congr 2; exact (Real.toNNReal_of_nonneg hγ).symm
  have hη' : TauCeti.Probability.IsPoissonRandomMeasure P η ((r : ℝ≥0∞) • μ) := hr_eq ▸ hη
  have _ := isFiniteMeasure_posteriorPPPIntensity γ μ
  have hmap_η : P.map η = TauCeti.Probability.finitePoissonLaw r μ := by
    simpa using
      (hη'.identDistrib (TauCeti.Probability.isPoissonRandomMeasure_finitePoissonLaw r μ)).map_eq
  let Φ_g : Measure X → ℝ := fun ξ ↦ g (approxBoundedContinuousIntegral f ξ)
  have hΦ_g_meas : Measurable Φ_g :=
    g.continuous.measurable.comp (measurable_approxBoundedContinuousIntegral f)
  have hcongr_ω : (fun ω ↦ g (∫ y, f y ∂η ω)) =ᵐ[P] fun ω ↦ Φ_g (η ω) := by
    filter_upwards [hη.ae_lt_top MeasurableSet.univ
      (measure_lt_top (posteriorPPPIntensity γ μ) Set.univ)] with ω hω_fin
    have _ : IsFiniteMeasure (η ω) := ⟨hω_fin⟩
    dsimp [Φ_g]; rw [approxBoundedContinuousIntegral_eq_integral f (η ω)]
  have hsum_meas : Measurable fun p : ℕ × (ℕ → X) ↦
      ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i) :=
    measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun i _ ↦
        Measure.measurable_dirac.comp (measurable_pi_apply i)
  rw [integral_map (aemeasurable_integral_boundedContinuous_ppp hη f)
    g.continuous.measurable.aestronglyMeasurable, integral_congr_ae hcongr_ω,
    ← integral_map hη.measurable.aemeasurable hΦ_g_meas.aestronglyMeasurable,
    hmap_η, TauCeti.Probability.finitePoissonLaw_eq_map_prod_infinitePi,
    integral_map hsum_meas.aemeasurable hΦ_g_meas.aestronglyMeasurable, integral_prod]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only
    have hind_inf : iIndepFun (fun k (x : ℕ → X) ↦ x k) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
      iIndepFun_infinitePi fun _ ↦ measurable_id
    have hproj : (Measure.infinitePi fun _ : ℕ ↦ μ).map
        (fun (x : ℕ → X) (i : Fin n) ↦ x i.val) = Measure.pi fun _ : Fin n ↦ μ :=
      ((hind_inf.precomp Fin.val_injective).hasLaw_pi fun (i : Fin n) ↦
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i.val).hasLaw).map_eq
    have hinner_eq :
        (fun x : ℕ → X ↦ Φ_g (∑ i ∈ Finset.range n, Measure.dirac (x i))) =
          fun x : ℕ → X ↦ g (∑ i : Fin n, f (x i.val)) := by
      funext x; dsimp [Φ_g]; congr 1
      rw [approxBoundedContinuousIntegral_eq_integral f _,
        integral_finset_sum_dirac (Finset.range n) x f, Finset.sum_fin_eq_sum_range]
      exact Finset.sum_congr rfl fun m hm ↦ by rw [dite_eq_left (Finset.mem_range.mp hm)]
    have hsum_f_meas : Measurable fun y : Fin n → X ↦ g (∑ i : Fin n, f (y i)) :=
      g.continuous.measurable.comp (Finset.measurable_sum Finset.univ fun (i : Fin n) _ ↦
        f.continuous.measurable.comp (measurable_pi_apply i))
    rw [hinner_eq, ← hproj, integral_map (measurable_pi_iff.mpr fun (i : Fin n) ↦
      measurable_pi_apply i.val).aemeasurable hsum_f_meas.aestronglyMeasurable]
  · refine Integrable.of_bound (hΦ_g_meas.comp hsum_meas).aestronglyMeasurable ‖g‖
      (Filter.Eventually.of_forall fun p ↦ ?_)
    simpa [Φ_g, Real.norm_eq_abs] using g.norm_coe_le_norm _

/-- Weak convergence in distribution in `ProbabilityMeasure ℝ` of linear functionals
$\int_X f\,\mathrm{d}\tilde{\eta}_N \to_d \int_X f\,\mathrm{d}\eta$ for every bounded continuous
test function $f : X \to_b \mathbb{R}$, when
$\tilde{\eta}_N \sim \mathrm{PPP}(\gamma \tilde{\mu}_N)$ and $\eta \sim \mathrm{PPP}(\gamma \mu)$
with $d_{\mathrm{TV}}(\tilde{\mu}_N, \mu) \to 0$. -/
theorem tendstoInDistribution_integral_boundedContinuous
    {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    {P : Measure Ω} {γ : ℝ} (hγ : 0 ≤ γ)
    {μ_tilde : ℕ → Measure X} [∀ N, IsProbabilityMeasure (μ_tilde N)]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : Tendsto (fun N ↦ paperTvDist (μ_tilde N) μ) atTop (𝓝 0))
    {η_tilde : ℕ → Ω → Measure X} {η : Ω → Measure X}
    (hη_tilde : ∀ N : ℕ, TauCeti.Probability.IsPoissonRandomMeasure P (η_tilde N)
      (posteriorPPPIntensity γ (μ_tilde N)))
    (hη : TauCeti.Probability.IsPoissonRandomMeasure P η (posteriorPPPIntensity γ μ))
    (f : X →ᵇ ℝ) :
    Tendsto
      (fun N ↦
        have : IsProbabilityMeasure (P.map (fun ω ↦ ∫ x, f x ∂η_tilde N ω)) := by
          let _ := hη.isProbabilityMeasure
          have _ := isFiniteMeasure_posteriorPPPIntensity γ (μ_tilde N)
          exact (Measure.isProbabilityMeasure_map_iff
            (aemeasurable_integral_boundedContinuous_ppp (hη_tilde N) f)).mpr inferInstance
        (P.map (fun ω ↦ ∫ x, f x ∂η_tilde N ω)).toProbabilityMeasure)
      atTop
      (𝓝 (by
        have : IsProbabilityMeasure (P.map (fun ω ↦ ∫ x, f x ∂η ω)) := by
          let _ := hη.isProbabilityMeasure
          have _ := isFiniteMeasure_posteriorPPPIntensity γ μ
          exact (Measure.isProbabilityMeasure_map_iff
            (aemeasurable_integral_boundedContinuous_ppp hη f)).mpr inferInstance
        exact (P.map (fun ω ↦ ∫ x, f x ∂η ω)).toProbabilityMeasure)) := by
  let _ := hη.isProbabilityMeasure
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  simp only [Measure.coe_toProbabilityMeasure]
  have hfin_N (N : ℕ) := isFiniteMeasure_posteriorPPPIntensity γ (μ_tilde N)
  have hfin := isFiniteMeasure_posteriorPPPIntensity γ μ
  rw [integral_boundedContinuous_ppp_eq_poisson_expectation hγ hη f g]
  have hH_meas (n : ℕ) : Measurable fun y : Fin n → X ↦ g (∑ i : Fin n, f (y i)) :=
    g.continuous.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦
      f.continuous.measurable.comp (measurable_pi_apply i))
  refine (tendsto_integral_of_dominated_convergence (fun _ : ℕ ↦ ‖g‖)
    (fun N ↦ Measurable.of_discrete.aestronglyMeasurable) (integrable_const ‖g‖)
    (fun N ↦ Filter.Eventually.of_forall fun n ↦ ?_)
    (Filter.Eventually.of_forall fun n ↦ ?_)).congr fun N ↦
      (integral_boundedContinuous_ppp_eq_poisson_expectation hγ (hη_tilde N) f g).symm
  · rw [Real.norm_eq_abs]
    calc |∫ y : Fin n → X, g (∑ i : Fin n, f (y i)) ∂(Measure.pi fun _ ↦ μ_tilde N)|
        ≤ ∫ y : Fin n → X, |g (∑ i : Fin n, f (y i))| ∂(Measure.pi fun _ ↦ μ_tilde N) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ : Fin n → X, ‖g‖ ∂(Measure.pi fun _ ↦ μ_tilde N) :=
          integral_mono (Integrable.of_bound (hH_meas n).aestronglyMeasurable ‖g‖
            (Filter.Eventually.of_forall fun y ↦ by
              simpa [Real.norm_eq_abs] using g.norm_coe_le_norm _)).abs
            (integrable_const ‖g‖) fun y ↦ by
              simpa [Real.norm_eq_abs] using g.norm_coe_le_norm _
      _ = ‖g‖ := by simp
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun N ↦ ?_)
      (by simpa using hμ.const_mul (2 * (n : ℝ) * ‖g‖))
    rw [Real.dist_eq]
    exact abs_integral_pi_sub_integral_pi_le (μ_tilde N) μ n (hH_meas n) (norm_nonneg g) fun y ↦ by
      simpa [Real.norm_eq_abs] using g.norm_coe_le_norm _

end LaplaceFunctionalConvergence

/-! ### Intensity Radon–Nikodym formulas and almost-sure σ-finiteness -/

section IntensityRadonNikodym

private lemma posteriorPPPIntensity_eq_withDensity
    {X Y : Type*} [MeasurableSpace X]
    (μ_pr : Measure X) (Φ : X → Y → ℝ) (u : Y) {γ : ℝ} (hγ : 0 ≤ γ) :
    posteriorPPPIntensity γ (bayesianPosterior μ_pr Φ u) =
      μ_pr.withDensity (fun θ ↦
        ENNReal.ofReal (γ * (bayesianPartition μ_pr Φ u)⁻¹ * Real.exp (-Φ θ u))) := by
  rw [posteriorPPPIntensity_def, bayesianPosterior_def, gibbsPosterior_def,
    weightedGibbsPosterior_def,
    ← withDensity_smul' (ENNReal.ofReal γ) _ ENNReal.ofReal_ne_top]
  congr 1; ext θ
  simp only [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul,
    bayesianPartition_def, gibbsPartition_def, Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul hγ, mul_assoc]

/-- Radon–Nikodym derivative of the posterior PPP intensity $\Lambda = \gamma \mu^u$ with respect
to the prior $\mu_{\mathrm{pr}}$:
$\frac{\mathrm{d}\Lambda}{\mathrm{d}\mu_{\mathrm{pr}}}(\theta) =
\gamma Z(u)^{-1} \exp(-\Phi(\theta; u))$ $\mu_{\mathrm{pr}}$-almost everywhere. -/
theorem rnDeriv_posteriorIntensity_prior
    {X Y : Type*} [MeasurableSpace X]
    {μ_pr : Measure X} [SigmaFinite μ_pr] {Φ : X → Y → ℝ} {u : Y}
    (hΦ : Measurable (fun θ ↦ Φ θ u)) {γ : ℝ} (hγ : 0 ≤ γ) :
    (posteriorPPPIntensity γ (bayesianPosterior μ_pr Φ u)).rnDeriv μ_pr =ᵐ[μ_pr]
      fun θ ↦ ENNReal.ofReal (γ * (bayesianPartition μ_pr Φ u)⁻¹ * Real.exp (-Φ θ u)) := by
  rw [posteriorPPPIntensity_eq_withDensity μ_pr Φ u hγ]
  exact Measure.rnDeriv_withDensity μ_pr
    ((measurable_const.mul (Real.measurable_exp.comp hΦ.neg)).ennreal_ofReal)

/-- Radon–Nikodym derivative of the posterior PPP intensity $\Lambda = \gamma \mu^u$ with respect
to a $\sigma$-finite reference measure $\nu$ when $\mathrm{d}\mu_{\mathrm{pr}} = \pi_{\mathrm{pr}}
\,\mathrm{d}\nu$:
$\frac{\mathrm{d}\Lambda}{\mathrm{d}\nu}(\theta) =
\gamma Z(u)^{-1} \exp(-\Phi(\theta; u)) \pi_{\mathrm{pr}}(\theta)$ $\nu$-almost everywhere. -/
theorem rnDeriv_posteriorIntensity_ref
    {X Y : Type*} [MeasurableSpace X]
    {ref : Measure X} [SigmaFinite ref]
    {π_pr : X → ℝ} (hπ_meas : Measurable π_pr) (hπ_nonneg : ∀ θ : X, 0 ≤ π_pr θ)
    {μ_pr : Measure X} (hμ_pr : μ_pr = ref.withDensity (fun θ ↦ ENNReal.ofReal (π_pr θ)))
    {Φ : X → Y → ℝ} {u : Y} (hΦ : Measurable (fun θ ↦ Φ θ u))
    {γ : ℝ} (hγ : 0 ≤ γ) :
    (posteriorPPPIntensity γ (bayesianPosterior μ_pr Φ u)).rnDeriv ref =ᵐ[ref]
      fun θ ↦ ENNReal.ofReal
        (γ * (bayesianPartition μ_pr Φ u)⁻¹ * Real.exp (-Φ θ u) * π_pr θ) := by
  have hint : posteriorPPPIntensity γ (bayesianPosterior μ_pr Φ u) =
      ref.withDensity (fun θ ↦
        ENNReal.ofReal (γ * (bayesianPartition μ_pr Φ u)⁻¹ * Real.exp (-Φ θ u) * π_pr θ)) := by
    have hmul := withDensity_mul ref
      (f := fun θ ↦ ENNReal.ofReal (π_pr θ))
      (g := fun θ ↦ ENNReal.ofReal
        (γ * (bayesianPartition (ref.withDensity fun θ ↦ ENNReal.ofReal (π_pr θ)) Φ u)⁻¹ *
          Real.exp (-Φ θ u)))
      (ENNReal.measurable_ofReal.comp hπ_meas)
      ((measurable_const.mul (Real.measurable_exp.comp hΦ.neg)).ennreal_ofReal)
    rw [posteriorPPPIntensity_eq_withDensity μ_pr Φ u hγ, hμ_pr, ← hmul]
    congr 1; ext θ
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hπ_nonneg θ), mul_comm (π_pr θ)]
  rw [hint]
  exact Measure.rnDeriv_withDensity ref
    (((measurable_const.mul (Real.measurable_exp.comp hΦ.neg)).mul hπ_meas).ennreal_ofReal)

/-- Almost every realization of a Poisson random measure with intensity $\Lambda = \gamma \mu$ is
$\sigma$-finite whenever $\mu$ is $\sigma$-finite. -/
theorem ae_sigmaFinite_posteriorPPP
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {μ : Measure X} [SigmaFinite μ] {γ : ℝ}
    {η : Ω → Measure X}
    (hη : TauCeti.Probability.IsPoissonRandomMeasure P η (posteriorPPPIntensity γ μ)) :
    ∀ᵐ ω ∂P, SigmaFinite (η ω) := by
  have _ : SigmaFinite (posteriorPPPIntensity γ μ) := by
    rw [posteriorPPPIntensity_def]
    exact ⟨⟨⟨spanningSets μ, fun _ ↦ mem_univ _,
      fun n ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_spanningSets_lt_top μ n),
      iUnion_spanningSets μ⟩⟩⟩
  exact hη.ae_sigmaFinite

/-- Almost every realization of a Poisson random measure with intensity $\Lambda = \gamma \mu$ is
$s$-finite whenever $\mu$ is $\sigma$-finite. -/
theorem ae_sFinite_posteriorPPP
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {μ : Measure X} [SigmaFinite μ] {γ : ℝ}
    {η : Ω → Measure X}
    (hη : TauCeti.Probability.IsPoissonRandomMeasure P η (posteriorPPPIntensity γ μ)) :
    ∀ᵐ ω ∂P, SFinite (η ω) := by
  filter_upwards [ae_sigmaFinite_posteriorPPP hη] with ω hω
  infer_instance

end IntensityRadonNikodym

/-! ### Gaussian mixture superposition and EM decomposition sampling -/

section GaussianMixtureEM

/-- Mixture density $\sum_{k=1}^K w_k \varphi_k(\theta)$ formed from weights $w_k$ and component
densities $\varphi_k$. -/
def gaussianMixtureDensity {X : Type*} {K : ℕ}
    (w : Fin K → ℝ) (φ : Fin K → X → ℝ) (θ : X) : ℝ :=
  ∑ k : Fin K, w k * φ k θ

/-- Unfolding equation for `gaussianMixtureDensity`. -/
theorem gaussianMixtureDensity_def {X : Type*} {K : ℕ}
    (w : Fin K → ℝ) (φ : Fin K → X → ℝ) :
    gaussianMixtureDensity w φ = fun θ ↦ ∑ k : Fin K, w k * φ k θ := by rfl

/-- Pointwise evaluation of `gaussianMixtureDensity`. -/
@[simp, grind =]
theorem gaussianMixtureDensity_apply {X : Type*} {K : ℕ}
    (w : Fin K → ℝ) (φ : Fin K → X → ℝ) (θ : X) :
    gaussianMixtureDensity w φ θ = ∑ k : Fin K, w k * φ k θ := by rfl

/-- Nonnegativity of `gaussianMixtureDensity` when weights and component densities are
nonnegative. -/
theorem gaussianMixtureDensity_nonneg {X : Type*} {K : ℕ}
    {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    {φ : Fin K → X → ℝ} (hφ : ∀ k : Fin K, ∀ θ : X, 0 ≤ φ k θ) (θ : X) :
    0 ≤ gaussianMixtureDensity w φ θ :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (hφ k θ)

private lemma finset_sum_withDensity_eq_withDensity_sum
    {ι X : Type*} [MeasurableSpace X] (ref : Measure X)
    (s : Finset ι) (f : ι → X → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    (∑ i ∈ s, ref.withDensity (f i)) = ref.withDensity (fun θ ↦ ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
    ext B hB
    simp only [add_apply, withDensity_apply _ hB, Finset.sum_insert ha]
    rw [← lintegral_add_left (hf a (Finset.mem_insert_self a s))]

/-- Superposition of independent component Poisson point processes with intensity densities
$\gamma w_k \varphi_k(\theta)$ yields a Poisson point process with mixture intensity density
$\gamma \sum_{k=1}^K w_k \varphi_k(\theta)$. -/
theorem isPoissonRandomMeasure_gaussianMixture_superposition
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {ref : Measure X}
    {K : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    {φ : Fin K → X → ℝ} (hφ_meas : ∀ k : Fin K, Measurable (φ k))
    (hφ_nonneg : ∀ k : Fin K, ∀ θ : X, 0 ≤ φ k θ)
    {η : Fin K → Ω → Measure X}
    (hind : iIndepFun η P)
    (hη : ∀ k : Fin K, TauCeti.Probability.IsPoissonRandomMeasure P (η k)
      (ref.withDensity fun θ ↦ ENNReal.ofReal (γ * w k * φ k θ))) :
    TauCeti.Probability.IsPoissonRandomMeasure P (fun ω ↦ ∑ k : Fin K, η k ω)
      (ref.withDensity fun θ ↦ ENNReal.ofReal (γ * gaussianMixtureDensity w φ θ)) := by
  have hsup := TauCeti.Probability.isPoissonRandomMeasure_finsetSum (s := Finset.univ)
    (fun k _ ↦ hη k) (hind.precomp Subtype.val_injective)
  have hint :
      (∑ k : Fin K, ref.withDensity fun θ ↦ ENNReal.ofReal (γ * w k * φ k θ)) =
        ref.withDensity fun θ ↦ ENNReal.ofReal (γ * gaussianMixtureDensity w φ θ) := by
    rw [finset_sum_withDensity_eq_withDensity_sum ref Finset.univ
      (fun k θ ↦ ENNReal.ofReal (γ * w k * φ k θ))
      fun k _ ↦ (measurable_const.mul (hφ_meas k)).ennreal_ofReal]
    congr 1; ext θ
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg hγ (hw k)) (hφ_nonneg k θ)]
    congr 1; rw [gaussianMixtureDensity_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rwa [hint] at hsup

/-- Normalized importance weights $\tilde{r}^{(i)} = r^{(i)} / \sum_{j=1}^M r^{(j)}$ in the
preliminary step of the EM mixture-approximation algorithm. -/
def emNormalizedPriorWeights {M : ℕ} (r : Fin M → ℝ) (i : Fin M) : ℝ :=
  r i / ∑ j : Fin M, r j

/-- Unfolding equation for `emNormalizedPriorWeights`. -/
theorem emNormalizedPriorWeights_def {M : ℕ} (r : Fin M → ℝ) :
    emNormalizedPriorWeights r = fun i ↦ r i / ∑ j : Fin M, r j := by rfl

/-- Pointwise evaluation of `emNormalizedPriorWeights`. -/
@[simp, grind =]
theorem emNormalizedPriorWeights_apply {M : ℕ} (r : Fin M → ℝ) (i : Fin M) :
    emNormalizedPriorWeights r i = r i / ∑ j : Fin M, r j := by rfl

/-- Nonnegativity of `emNormalizedPriorWeights` when raw weights are nonnegative. -/
theorem emNormalizedPriorWeights_nonneg {M : ℕ} {r : Fin M → ℝ}
    (hr : ∀ i : Fin M, 0 ≤ r i) (i : Fin M) :
    0 ≤ emNormalizedPriorWeights r i :=
  div_nonneg (hr i) (Finset.sum_nonneg fun j _ ↦ hr j)

/-- Normalized prior weights sum to `1` whenever their total sum is nonzero. -/
theorem sum_emNormalizedPriorWeights_eq_one {M : ℕ} {r : Fin M → ℝ}
    (hr_sum : ∑ j : Fin M, r j ≠ 0) :
    ∑ i : Fin M, emNormalizedPriorWeights r i = 1 := by
  simp only [emNormalizedPriorWeights_apply, ← Finset.sum_div, div_self hr_sum]

/-- E-step mixture responsibility
$\rho_{ik} = \frac{w_k \varphi_k(\theta)}{\sum_{l=1}^K w_l \varphi_l(\theta)}$. -/
def emResponsibility {X : Type*} {K : ℕ}
    (w : Fin K → ℝ) (φ : Fin K → X → ℝ) (θ : X) (k : Fin K) : ℝ :=
  w k * φ k θ / ∑ l : Fin K, w l * φ l θ

/-- Unfolding equation for `emResponsibility`. -/
theorem emResponsibility_def {X : Type*} {K : ℕ}
    (w : Fin K → ℝ) (φ : Fin K → X → ℝ) :
    emResponsibility w φ = fun θ k ↦ w k * φ k θ / ∑ l : Fin K, w l * φ l θ := by rfl

/-- Pointwise evaluation of `emResponsibility`. -/
@[simp, grind =]
theorem emResponsibility_apply {X : Type*} {K : ℕ}
    (w : Fin K → ℝ) (φ : Fin K → X → ℝ) (θ : X) (k : Fin K) :
    emResponsibility w φ θ k = w k * φ k θ / ∑ l : Fin K, w l * φ l θ := by rfl

/-- Nonnegativity of `emResponsibility`. -/
theorem emResponsibility_nonneg {X : Type*} {K : ℕ}
    {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    {φ : Fin K → X → ℝ} (hφ : ∀ k : Fin K, ∀ θ : X, 0 ≤ φ k θ)
    (θ : X) (k : Fin K) :
    0 ≤ emResponsibility w φ θ k :=
  div_nonneg (mul_nonneg (hw k) (hφ k θ))
    (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hw l) (hφ l θ))

/-- E-step responsibilities sum to `1` whenever the mixture denominator is nonzero. -/
theorem sum_emResponsibility_eq_one {X : Type*} {K : ℕ}
    {w : Fin K → ℝ} {φ : Fin K → X → ℝ} {θ : X}
    (hden : ∑ l : Fin K, w l * φ l θ ≠ 0) :
    ∑ k : Fin K, emResponsibility w φ θ k = 1 := by
  simp only [emResponsibility_apply, ← Finset.sum_div, div_self hden]

/-- Importance-weighted E-step responsibility $\hat{\rho}_{ik} = \tilde{r}^{(i)} \rho_{ik}$. -/
def emWeightedResponsibility {X : Type*} {M K : ℕ}
    (r : Fin M → ℝ) (w : Fin K → ℝ) (φ : Fin K → X → ℝ)
    (θ : Fin M → X) (i : Fin M) (k : Fin K) : ℝ :=
  emNormalizedPriorWeights r i * emResponsibility w φ (θ i) k

/-- Unfolding equation for `emWeightedResponsibility`. -/
theorem emWeightedResponsibility_def {X : Type*} {M K : ℕ}
    (r : Fin M → ℝ) (w : Fin K → ℝ) (φ : Fin K → X → ℝ) (θ : Fin M → X) :
    emWeightedResponsibility r w φ θ =
      fun i k ↦ emNormalizedPriorWeights r i * emResponsibility w φ (θ i) k := by rfl

/-- Pointwise evaluation of `emWeightedResponsibility`. -/
@[simp, grind =]
theorem emWeightedResponsibility_apply {X : Type*} {M K : ℕ}
    (r : Fin M → ℝ) (w : Fin K → ℝ) (φ : Fin K → X → ℝ)
    (θ : Fin M → X) (i : Fin M) (k : Fin K) :
    emWeightedResponsibility r w φ θ i k =
      emNormalizedPriorWeights r i * emResponsibility w φ (θ i) k := by rfl

/-- Nonnegativity of `emWeightedResponsibility`. -/
theorem emWeightedResponsibility_nonneg {X : Type*} {M K : ℕ}
    {r : Fin M → ℝ} (hr : ∀ i : Fin M, 0 ≤ r i)
    {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    {φ : Fin K → X → ℝ} (hφ : ∀ k : Fin K, ∀ x : X, 0 ≤ φ k x)
    (θ : Fin M → X) (i : Fin M) (k : Fin K) :
    0 ≤ emWeightedResponsibility r w φ θ i k :=
  mul_nonneg (emNormalizedPriorWeights_nonneg hr i) (emResponsibility_nonneg hw hφ (θ i) k)

/-- M-step mixture weight update
$w_k^{\mathrm{new}} = \frac{\sum_{i=1}^M \hat{\rho}_{ik}}
{\sum_{i=1}^M \sum_{j=1}^K \hat{\rho}_{ij}}$. -/
def emWeightUpdate {X : Type*} {M K : ℕ}
    (r : Fin M → ℝ) (w : Fin K → ℝ) (φ : Fin K → X → ℝ)
    (θ : Fin M → X) (k : Fin K) : ℝ :=
  (∑ i : Fin M, emWeightedResponsibility r w φ θ i k) /
    ∑ i : Fin M, ∑ j : Fin K, emWeightedResponsibility r w φ θ i j

/-- Unfolding equation for `emWeightUpdate`. -/
theorem emWeightUpdate_def {X : Type*} {M K : ℕ}
    (r : Fin M → ℝ) (w : Fin K → ℝ) (φ : Fin K → X → ℝ) (θ : Fin M → X) :
    emWeightUpdate r w φ θ = fun k ↦
      (∑ i : Fin M, emWeightedResponsibility r w φ θ i k) /
        ∑ i : Fin M, ∑ j : Fin K, emWeightedResponsibility r w φ θ i j := by rfl

/-- Pointwise evaluation of `emWeightUpdate`. -/
@[simp, grind =]
theorem emWeightUpdate_apply {X : Type*} {M K : ℕ}
    (r : Fin M → ℝ) (w : Fin K → ℝ) (φ : Fin K → X → ℝ)
    (θ : Fin M → X) (k : Fin K) :
    emWeightUpdate r w φ θ k =
      (∑ i : Fin M, emWeightedResponsibility r w φ θ i k) /
        ∑ i : Fin M, ∑ j : Fin K, emWeightedResponsibility r w φ θ i j := by rfl

/-- Nonnegativity of the M-step updated mixture weights. -/
theorem emWeightUpdate_nonneg {X : Type*} {M K : ℕ}
    {r : Fin M → ℝ} (hr : ∀ i : Fin M, 0 ≤ r i)
    {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    {φ : Fin K → X → ℝ} (hφ : ∀ k : Fin K, ∀ x : X, 0 ≤ φ k x)
    (θ : Fin M → X) (k : Fin K) :
    0 ≤ emWeightUpdate r w φ θ k :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ emWeightedResponsibility_nonneg hr hw hφ θ i k)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      emWeightedResponsibility_nonneg hr hw hφ θ i j)

/-- Strict positivity of the M-step updated weight $w_k^{\mathrm{new}}$ whenever component $k$ has
positive weight and density at a sample point with positive prior weight. -/
theorem emWeightUpdate_pos {X : Type*} {M K : ℕ}
    {r : Fin M → ℝ} (hr : ∀ i : Fin M, 0 ≤ r i)
    {w : Fin K → ℝ} (hw : ∀ l : Fin K, 0 ≤ w l)
    {φ : Fin K → X → ℝ} (hφ : ∀ l : Fin K, ∀ x : X, 0 ≤ φ l x)
    (θ : Fin M → X) {k : Fin K} {i₀ : Fin M}
    (hr_i₀ : 0 < r i₀) (hw_k : 0 < w k) (hφ_i₀ : 0 < φ k (θ i₀)) :
    0 < emWeightUpdate r w φ θ k := by
  have hr_sum_pos : 0 < ∑ j : Fin M, r j :=
    Finset.sum_pos' (fun j _ ↦ hr j) ⟨i₀, Finset.mem_univ i₀, hr_i₀⟩
  have hden_i₀_pos : 0 < ∑ l : Fin K, w l * φ l (θ i₀) :=
    Finset.sum_pos' (fun l _ ↦ mul_nonneg (hw l) (hφ l (θ i₀)))
      ⟨k, Finset.mem_univ k, mul_pos hw_k hφ_i₀⟩
  have hρ_hat_pos : 0 < emWeightedResponsibility r w φ θ i₀ k :=
    mul_pos (div_pos hr_i₀ hr_sum_pos) (div_pos (mul_pos hw_k hφ_i₀) hden_i₀_pos)
  have hnum_pos : 0 < ∑ i : Fin M, emWeightedResponsibility r w φ θ i k :=
    Finset.sum_pos' (fun i _ ↦ emWeightedResponsibility_nonneg hr hw hφ θ i k)
      ⟨i₀, Finset.mem_univ i₀, hρ_hat_pos⟩
  have htot_pos : 0 < ∑ i : Fin M, ∑ j : Fin K, emWeightedResponsibility r w φ θ i j :=
    Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      emWeightedResponsibility_nonneg hr hw hφ θ i j) ⟨i₀, Finset.mem_univ i₀,
      Finset.sum_pos' (fun j _ ↦ emWeightedResponsibility_nonneg hr hw hφ θ i₀ j)
        ⟨k, Finset.mem_univ k, hρ_hat_pos⟩⟩
  exact div_pos hnum_pos htot_pos

/-- The M-step updated mixture weights sum to `1` whenever the total weighted responsibility is
nonzero. -/
theorem sum_emWeightUpdate_eq_one {X : Type*} {M K : ℕ}
    {r : Fin M → ℝ} {w : Fin K → ℝ} {φ : Fin K → X → ℝ} {θ : Fin M → X}
    (htot : ∑ i : Fin M, ∑ j : Fin K, emWeightedResponsibility r w φ θ i j ≠ 0) :
    ∑ k : Fin K, emWeightUpdate r w φ θ k = 1 := by
  simp only [emWeightUpdate_apply, ← Finset.sum_div]
  rw [Finset.sum_comm, div_self htot]

/-- M-step component mean update
$\vartheta_k^{\mathrm{new}} = \frac{\sum_{i=1}^M \hat{\rho}_{ik} \theta^{(i)}}
{\sum_{i=1}^M \hat{\rho}_{ik}}$. -/
def emMeanUpdate {V : Type*} [AddCommGroup V] [Module ℝ V] {M K : ℕ}
    (r : Fin M → ℝ) (w : Fin K → ℝ) (φ : Fin K → V → ℝ)
    (θ : Fin M → V) (k : Fin K) : V :=
  (∑ i : Fin M, emWeightedResponsibility r w φ θ i k)⁻¹ •
    ∑ i : Fin M, emWeightedResponsibility r w φ θ i k • θ i

/-- Unfolding equation for `emMeanUpdate`. -/
theorem emMeanUpdate_def {V : Type*} [AddCommGroup V] [Module ℝ V] {M K : ℕ}
    (r : Fin M → ℝ) (w : Fin K → ℝ) (φ : Fin K → V → ℝ) (θ : Fin M → V) :
    emMeanUpdate r w φ θ = fun k ↦
      (∑ i : Fin M, emWeightedResponsibility r w φ θ i k)⁻¹ •
        ∑ i : Fin M, emWeightedResponsibility r w φ θ i k • θ i := by rfl

/-- Pointwise evaluation of `emMeanUpdate`. -/
@[simp, grind =]
theorem emMeanUpdate_apply {V : Type*} [AddCommGroup V] [Module ℝ V] {M K : ℕ}
    (r : Fin M → ℝ) (w : Fin K → ℝ) (φ : Fin K → V → ℝ)
    (θ : Fin M → V) (k : Fin K) :
    emMeanUpdate r w φ θ k =
      (∑ i : Fin M, emWeightedResponsibility r w φ θ i k)⁻¹ •
        ∑ i : Fin M, emWeightedResponsibility r w φ θ i k • θ i := by rfl

/-- M-step component covariance matrix update
$\Xi_k^{\mathrm{new}} = \frac{\sum_{i=1}^M \hat{\rho}_{ik}
(\theta^{(i)} - \vartheta_k^{\mathrm{new}})(\theta^{(i)} - \vartheta_k^{\mathrm{new}})^\top}
{\sum_{i=1}^M \hat{\rho}_{ik}}$. -/
def emCovUpdate {M K d : ℕ}
    (r : Fin M → ℝ) (w : Fin K → ℝ) (φ : Fin K → (Fin d → ℝ) → ℝ)
    (θ : Fin M → Fin d → ℝ) (k : Fin K) : Matrix (Fin d) (Fin d) ℝ :=
  (∑ i : Fin M, emWeightedResponsibility r w φ θ i k)⁻¹ •
    ∑ i : Fin M, emWeightedResponsibility r w φ θ i k •
      Matrix.vecMulVec (θ i - emMeanUpdate r w φ θ k) (θ i - emMeanUpdate r w φ θ k)

/-- Unfolding equation for `emCovUpdate`. -/
theorem emCovUpdate_def {M K d : ℕ}
    (r : Fin M → ℝ) (w : Fin K → ℝ) (φ : Fin K → (Fin d → ℝ) → ℝ) (θ : Fin M → Fin d → ℝ) :
    emCovUpdate r w φ θ = fun k ↦
      (∑ i : Fin M, emWeightedResponsibility r w φ θ i k)⁻¹ •
        ∑ i : Fin M, emWeightedResponsibility r w φ θ i k •
          Matrix.vecMulVec (θ i - emMeanUpdate r w φ θ k) (θ i - emMeanUpdate r w φ θ k) := by
  rfl

/-- Pointwise evaluation of `emCovUpdate`. -/
@[simp, grind =]
theorem emCovUpdate_apply {M K d : ℕ}
    (r : Fin M → ℝ) (w : Fin K → ℝ) (φ : Fin K → (Fin d → ℝ) → ℝ)
    (θ : Fin M → Fin d → ℝ) (k : Fin K) :
    emCovUpdate r w φ θ k =
      (∑ i : Fin M, emWeightedResponsibility r w φ θ i k)⁻¹ •
        ∑ i : Fin M, emWeightedResponsibility r w φ θ i k •
          Matrix.vecMulVec (θ i - emMeanUpdate r w φ θ k)
            (θ i - emMeanUpdate r w φ θ k) := by
  rfl

private lemma posSemidef_vecMulVec_self {d : ℕ} (v : Fin d → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext a b; simp [Matrix.vecMulVec_apply, mul_comm]
  · have hquad : (x.sum fun a xa ↦ x.sum fun b xb ↦ star xa * (v a * v b) * xb) =
        (x.sum fun a xa ↦ xa * v a) ^ 2 := by
      rw [sq, Finsupp.sum_mul]
      refine Finsupp.sum_congr fun a _ ↦ ?_
      rw [Finsupp.mul_sum]
      refine Finsupp.sum_congr fun b _ ↦ ?_
      simp only [star_trivial]; ring
    simp only [Matrix.vecMulVec_apply, hquad]; exact sq_nonneg _

private lemma posSemidef_smul_real {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (c • A).PosSemidef := by
  refine ⟨IsSelfAdjoint.smul (show IsSelfAdjoint c from star_trivial c) hA.1, fun x ↦ ?_⟩
  have hsum : (x.sum fun a xa ↦ x.sum fun b xb ↦ star xa * (c • A) a b * xb) =
      c * (x.sum fun a xa ↦ x.sum fun b xb ↦ star xa * A a b * xb) := by
    rw [Finsupp.mul_sum]; refine Finsupp.sum_congr fun a _ ↦ ?_
    rw [Finsupp.mul_sum]; refine Finsupp.sum_congr fun b _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul]; ring
  rw [hsum]; exact mul_nonneg hc (hA.2 x)

/-- Positive semidefiniteness of the M-step updated covariance matrix $\Xi_k^{\mathrm{new}}$ when
all weights and component densities are nonnegative. -/
theorem emCovUpdate_posSemidef {M K d : ℕ}
    {r : Fin M → ℝ} (hr : ∀ i : Fin M, 0 ≤ r i)
    {w : Fin K → ℝ} (hw : ∀ l : Fin K, 0 ≤ w l)
    {φ : Fin K → (Fin d → ℝ) → ℝ} (hφ : ∀ l : Fin K, ∀ x : Fin d → ℝ, 0 ≤ φ l x)
    (θ : Fin M → Fin d → ℝ) (k : Fin K) :
    (emCovUpdate r w φ θ k).PosSemidef := by
  rw [emCovUpdate_apply]
  refine posSemidef_smul_real (Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_)
    (inv_nonneg.mpr (Finset.sum_nonneg fun i _ ↦
      emWeightedResponsibility_nonneg hr hw hφ θ i k))
  exact posSemidef_smul_real (posSemidef_vecMulVec_self _)
    (emWeightedResponsibility_nonneg hr hw hφ θ i k)

end GaussianMixtureEM

end Papers.arxiv_2510_05994
