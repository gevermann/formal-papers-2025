module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitan Greenshtein,
   "Consistent Empirical Bayes Estimation of the Mean of a Mixing Distribution with Applications
   to Treatment of Nonresponse", arXiv:2511.15373 (v1), https://arxiv.org/abs/2511.15373v1.
   Original paper copyright (c) 2025 Eitan Greenshtein, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.Statistics.Bayesian.MixtureLikelihood
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2511_15373.TruncatedRegularity

import PaperLib.Statistics.Bayesian.GibbsStability
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.StrongLaw

/-!
# Asymptotic Uniqueness and Consistency of Empirical Bayes Functional Estimators

This module formalizes Sections 2 and 3 (together with the posterior self-consistency identity from
Section 1) of Eitan Greenshtein, *"Consistent Empirical Bayes Estimation of the Mean of a Mixing
Distribution with Applications to Treatment of Nonresponse"* (`arXiv:2511.15373v1`): mixture
functional means `Papers.arxiv_2511_15373.mixtureMean`, truncated, censored, and untruncated
marginal mixture densities and laws (`Papers.arxiv_2511_15373.truncatedMixtureDensity`,
`Papers.arxiv_2511_15373.censoredMixtureDensity`,
`Papers.arxiv_2511_15373.truncatedMixtureMeasure`, `Papers.arxiv_2511_15373.mixtureMeasure`),
convexity of the GMLE set, general/censored/truncated finite-sample fitted-density uniqueness,
posterior self-consistency of GMLEs, response-covering functional uniqueness in the truncated
nonresponse model, almost sure asymptotic uniqueness of Empirical Bayes mixture-mean estimators
across arbitrary generalized maximum likelihood estimator (GMLE) sequences on both finite and
general inner-regular uniform response spaces without identifiability, the Section 3 strong law,
log-likelihood optimality, and Gibbs--Jensen identities, almost sure strong consistency under
existence of a single weakly consistent GMLE sequence, and the responder-subsample reduction from
censored and untruncated-mixture observation streams to truncated GMLEs.

## Main declarations

* `Papers.arxiv_2511_15373.mixtureMean`,
  `Papers.arxiv_2511_15373.truncatedMixtureDensity`,
  `Papers.arxiv_2511_15373.censoredMixtureDensity`,
  `Papers.arxiv_2511_15373.truncatedMixtureMeasure`,
  `Papers.arxiv_2511_15373.mixtureMeasure`:
  target mixing functional $\eta_G = \int_\Theta \eta(\theta)\,\mathrm{d}G(\theta)$, marginal
  truncated and censored mixture densities $f_G^T$, $f_G^C$, truncated mixture probability
  measure $P_G^T$ supported on the response region $A$, and untruncated mixture measure $P_G$.
* `Papers.arxiv_2511_15373.isGMLE_convexComb`,
  `Papers.arxiv_2511_15373.mixingDensity_eq_of_isGMLE`,
  `Papers.arxiv_2511_15373.censoredMixtureDensity_eq_of_isGMLE`,
  `Papers.arxiv_2511_15373.avg_mixturePosteriorMean_eq_mixtureMean_of_isGMLE`,
  `Papers.arxiv_2511_15373.truncatedMixtureDensity_eq_of_isGMLE`,
  `Papers.arxiv_2511_15373.CoversResponseSet`,
  `Papers.arxiv_2511_15373.mixtureMean_eq_of_isGMLE_truncated`: convexity of the GMLE set,
  general/censored/truncated sample fitted-density uniqueness, posterior self-consistency of GMLEs,
  and exact equality $\eta_{\hat{G}_1^T} = \eta_{\hat{G}_2^T}$ when the sample covers $A$.
* `Papers.arxiv_2511_15373.ae_eventually_coversResponseSet_of_finite`,
  `Papers.arxiv_2511_15373.ae_eventually_mixtureMean_eq_of_finite`,
  `Papers.arxiv_2511_15373.ae_tendsto_mixtureMean_sub_of_finite`: almost sure eventual equality
  and convergence $\eta_{\hat{G}_1^n} - \eta_{\hat{G}_2^n} \to 0$ when $A$ is finite.
* `Papers.arxiv_2511_15373.ae_forall_pos_exists_forall_isGMLE_abs_mixtureMean_sub_lt`,
  `Papers.arxiv_2511_15373.ae_tendsto_mixtureMean_sub_truncated`: uniform-over-all-GMLEs
  oscillation vanishing and almost sure asymptotic uniqueness
  $\eta_{\hat{G}_1^T} - \eta_{\hat{G}_2^T} \to 0$ for general support sizes on Borel uniform spaces
  with inner-regular dominating measure $\mu$.
* `Papers.arxiv_2511_15373.ae_tendsto_avg_log_mixingDensity`,
  `Papers.arxiv_2511_15373.isGMLE_iff_forall_mixtureLogLikelihood_le`,
  `Papers.arxiv_2511_15373.integral_log_mixingDensity_le`,
  `Papers.arxiv_2511_15373.ExistsWeaklyConsistentTruncatedGMLE`,
  `Papers.arxiv_2511_15373.ae_tendsto_mixtureMean_of_existsWeaklyConsistentTruncatedGMLE`:
  strong law for empirical average log-likelihoods, log-likelihood GMLE characterization,
  population Gibbs--Jensen optimality, existence of at least one weakly consistent truncated GMLE
  sequence, and resulting almost sure consistency $\eta_{\hat{G}^n} \to \eta_G$ for *every*
  truncated GMLE sequence without identifiability.
* `Papers.arxiv_2511_15373.IsResponderTruncatedGMLE`,
  `Papers.arxiv_2511_15373.ae_tendsto_mixtureMean_sub_of_isResponderTruncatedGMLE`,
  `Papers.arxiv_2511_15373.ae_tendsto_mixtureMean_of_isResponderTruncatedGMLE`,
  `Papers.arxiv_2511_15373.ae_tendsto_mixtureMean_sub_of_isResponderTruncatedGMLE_mixture`,
  `Papers.arxiv_2511_15373.ae_tendsto_mixtureMean_of_isResponderTruncatedGMLE_mixture`: reduction
  of censored or untruncated-mixture observation streams to truncated GMLEs on the responder
  subsample $\{i \mid Y_i \in A\}$.

## Source correspondence

* Section 1 (`sts.tex` lines 147, 263–265): `avg_mixturePosteriorMean_eq_mixtureMean_of_isGMLE`.
* Section 2.1 (`sts.tex` lines 474–504):
  `isGMLE_convexComb`, `mixingDensity_eq_of_isGMLE`, `censoredMixtureDensity`,
  `censoredMixtureDensity_def`, `censoredMixtureDensity_of_mem`,
  `censoredMixtureDensity_of_notMem_eq_setIntegral`, `censoredMixtureDensity_eq_of_isGMLE`,
  `truncatedMixtureDensity_eq_of_isGMLE`.
* Section 2.2 (`sts.tex` lines 548, 579–580): `mixtureMean`, `mixtureMean_def`,
  `mixtureMean_dirac`, `mixtureMean_convexComb`,
  `tendsto_mixtureMean_of_tendsto_probabilityMeasure`.
* Section 2.3 (`sts.tex` lines 607–644, 707–730):
  `truncatedMixtureDensity`, `truncatedMixtureDensity_def`, `truncatedMixtureDensity_of_notMem`,
  `truncatedMixtureDensity_nonneg`, `exists_pos_le_truncatedMixtureDensity`,
  `integral_truncatedMixtureDensity_eq_one`, `truncatedMixtureMeasure`,
  `truncatedMixtureMeasure_def`, `truncatedMixtureMeasure_compl_eq_zero`,
  `isProbabilityMeasure_truncatedMixtureMeasure`, `truncatedMixtureMeasure_pos_of_measure_pos`,
  `CoversResponseSet`, `coversResponseSet_def`, `coversResponseSet_iff`,
  `mixtureMean_eq_of_isGMLE_truncated`.
* Section 2.4 (`sts.tex` lines 839–870):
  `ae_eventually_coversResponseSet_of_finite`, `ae_eventually_mixtureMean_eq_of_finite`,
  `ae_tendsto_mixtureMean_sub_of_finite`.
* Section 2.5 (`sts.tex` lines 884–940):
  `ae_forall_pos_exists_forall_isGMLE_abs_mixtureMean_sub_lt`,
  `ae_tendsto_mixtureMean_sub_truncated`.
* Section 3 (`sts.tex` lines 963–985, 1020–1031):
  `ae_tendsto_avg_log_mixingDensity`, `isGMLE_iff_forall_mixtureLogLikelihood_le`,
  `integral_log_mixingDensity_le`, `ExistsWeaklyConsistentTruncatedGMLE`,
  `existsWeaklyConsistentTruncatedGMLE_def`, `existsWeaklyConsistentTruncatedGMLE_iff`,
  `ae_tendsto_mixtureMean_of_existsWeaklyConsistentTruncatedGMLE`.
* Section 3.1 (`sts.tex` lines 1039–1043):
  `mixtureMeasure`, `mixtureMeasure_def`, `mixtureMeasure_pos_of_measure_pos`,
  `IsResponderTruncatedGMLE`, `isResponderTruncatedGMLE_def`,
  `ae_tendsto_mixtureMean_sub_of_isResponderTruncatedGMLE`,
  `ae_tendsto_mixtureMean_of_isResponderTruncatedGMLE`,
  `ae_tendsto_mixtureMean_sub_of_isResponderTruncatedGMLE_mixture`,
  `ae_tendsto_mixtureMean_of_isResponderTruncatedGMLE_mixture`.

## Formalization notes

* In Section 2.4 (`sts.tex` line 839), the prose before Theorem 1 remarks that when $A$ is finite,
  every $y \in A$ is realized almost surely for large $n$; strictly speaking, zero-$\mu$-mass atoms
  $z \in A$ with $\mu(\{z\}) = 0$ have zero observation probability under $P_G^T$
  (`Papers.arxiv_2511_15373.ae_eventually_coversResponseSet_of_finite` includes
  `∀ z ∈ A, 0 < μ {z}`), whereas Theorem 1 itself
  (`Papers.arxiv_2511_15373.ae_tendsto_mixtureMean_sub_of_finite` and
  `Papers.arxiv_2511_15373.ae_eventually_mixtureMean_eq_of_finite`) holds unconditionally for
  every finite measurable set $A$ because $\{z \in A \mid \mu(\{z\}) = 0\}$ is $\mu$-null and
  contributes zero to $\int_A h(y) f_G^T(y)\,\mathrm{d}\mu(y)$.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Uniformity

namespace Papers.arxiv_2511_15373

/-! ### Mixture functional mean and truncated/censored marginal mixture densities -/

section MixtureMeanAndChannels

/-- Mixing-distribution functional expectation
$\eta_G := \int_\Theta \eta(\theta)\,\mathrm{d}G(\theta)$ of $\eta : \Theta \to \mathbb{R}$ under
$G : \mathrm{ProbabilityMeasure}\,\Theta$. -/
noncomputable def mixtureMean {Θ : Type*} [MeasurableSpace Θ]
    (η : Θ → ℝ) (G : ProbabilityMeasure Θ) : ℝ :=
  ∫ θ, η θ ∂(G : Measure Θ)

/-- Unfolding equation for `mixtureMean`. -/
lemma mixtureMean_def {Θ : Type*} [MeasurableSpace Θ] (η : Θ → ℝ) (G : ProbabilityMeasure Θ) :
    mixtureMean η G = ∫ θ, η θ ∂(G : Measure Θ) := by rfl

/-- Under a Dirac probability measure $\delta_{\theta_0}$ on a measurable-singleton space,
`mixtureMean` evaluates to $\eta(\theta_0)$. -/
@[simp, grind =]
lemma mixtureMean_dirac {Θ : Type*} [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    (η : Θ → ℝ) (θ₀ : Θ) : mixtureMean η (diracProba θ₀) = η θ₀ := by
  rw [mixtureMean_def]; exact integral_dirac η θ₀

/-- Affinity of `mixtureMean` under `ProbabilityMeasure.convexComb` for integrable functionals. -/
theorem mixtureMean_convexComb {Θ : Type*} [MeasurableSpace Θ] {η : Θ → ℝ}
    {G₁ G₂ : ProbabilityMeasure Θ} {a b : ℝ≥0∞} (hab : a + b = 1)
    (hη₁ : Integrable η (G₁ : Measure Θ)) (hη₂ : Integrable η (G₂ : Measure Θ)) :
    mixtureMean η (G₁.convexComb hab G₂) =
      a.toReal * mixtureMean η G₁ + b.toReal * mixtureMean η G₂ := by
  simpa only [mixtureMean_def, mixingDensity_apply] using
    mixingDensity_convexComb (f := fun _ : Unit ↦ η) (y := ()) hab hη₁ hη₂

/-- Weak convergence $G_\gamma \Rightarrow G$ in `ProbabilityMeasure Θ` implies convergence of
`mixtureMean` for any bounded continuous functional $\eta : \Theta \to \mathbb{R}$. -/
theorem tendsto_mixtureMean_of_tendsto_probabilityMeasure {γ Θ : Type*} [TopologicalSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] {F : Filter γ}
    {Gn : γ → ProbabilityMeasure Θ} {G : ProbabilityMeasure Θ} {η : Θ → ℝ}
    (hη_cont : Continuous η) (hη_bdd : Bornology.IsBounded (Set.range η))
    (hGn : Tendsto Gn F (𝓝 G)) :
    Tendsto (fun a ↦ mixtureMean η (Gn a)) F (𝓝 (mixtureMean η G)) := by
  simpa only [mixtureMean_def] using
    tendsto_integral_of_tendsto_probabilityMeasure hη_cont hη_bdd hGn

/-- Marginal truncated mixture density
$f_G^T(y) := \int_\Theta f^T(y \mid \theta)\,\mathrm{d}G(\theta)$ supported on $A$. -/
noncomputable def truncatedMixtureDensity {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    (μ : Measure Y) (f : Y → Θ → ℝ) (A : Set Y) (G : ProbabilityMeasure Θ) (y : Y) : ℝ :=
  mixingDensity (truncatedDensity μ f A) G y

/-- Unfolding equation for `truncatedMixtureDensity`. -/
lemma truncatedMixtureDensity_def {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    (μ : Measure Y) (f : Y → Θ → ℝ) (A : Set Y) (G : ProbabilityMeasure Θ) (y : Y) :
    truncatedMixtureDensity μ f A G y = mixingDensity (truncatedDensity μ f A) G y := by rfl

/-- Outside the response region $A$, `truncatedMixtureDensity` vanishes. -/
@[simp, grind =]
lemma truncatedMixtureDensity_of_notMem {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} (G : ProbabilityMeasure Θ) {y : Y} (hy : y ∉ A) :
    truncatedMixtureDensity μ f A G y = 0 := by
  rw [truncatedMixtureDensity_def, mixingDensity_apply]
  simp [truncatedDensity_of_notMem hy]

/-- Nonnegativity of `truncatedMixtureDensity` when $f \ge 0$ on $A \times \Theta$. -/
theorem truncatedMixtureDensity_nonneg {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} (G : ProbabilityMeasure Θ)
    (hf : ∀ y ∈ A, ∀ θ, 0 ≤ f y θ) (y : Y) :
    0 ≤ truncatedMixtureDensity μ f A G y := by
  rw [truncatedMixtureDensity_def]
  exact mixingDensity_nonneg fun θ ↦ truncatedDensity_nonneg (fun z hz ↦ hf z hz θ) y

private lemma nonempty_of_probabilityMeasure {Θ : Type*} [MeasurableSpace Θ]
    (G : ProbabilityMeasure Θ) : Nonempty Θ := by
  by_contra h_empty
  rw [not_nonempty_iff] at h_empty
  have h0 : (G : Measure Θ) Set.univ = 0 := by
    rw [Set.eq_empty_of_isEmpty (Set.univ : Set Θ), measure_empty]
  exact one_ne_zero ((measure_univ (μ := (G : Measure Θ))).symm.trans h0)

/-- Under `IsConditionalMeanRegular` and $0 < \mu(A)$, there exists a uniform positive constant
$c_T > 0$ bounding `truncatedMixtureDensity μ f A G y` below across all $G$ and all $y \in A$. -/
theorem exists_pos_le_truncatedMixtureDensity {Y Θ : Type*} [MeasurableSpace Y] [UniformSpace Y]
    [OpensMeasurableSpace Y] [UniformSpace Θ] [MeasurableSpace Θ]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hf : Measurable f.uncurry)
    (hA : MeasurableSet A) (hμA : 0 < μ A) :
    ∃ c_T > 0, ∀ (G : ProbabilityMeasure Θ), ∀ y ∈ A, c_T ≤ truncatedMixtureDensity μ f A G y := by
  by_cases hΘ : Nonempty Θ
  · obtain ⟨c, hc_pos, hc⟩ := hCond.exists_pos_lower_bound
    obtain ⟨M, hM⟩ := hCond.exists_upper_bound
    have hμ_top : μ A < ⊤ := hCond.measure_lt_top hA
    have hμ_nn : 0 ≤ μ.real A := ENNReal.toReal_nonneg
    let M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    let U : ℝ := M' * μ.real A + 1
    have hU_pos : 0 < U := by positivity
    have hresp_le : ∀ θ : Θ, responseProb μ f A θ ≤ U := fun θ ↦ by
      rw [responseProb_def]
      calc ∫ z in A, f z θ ∂μ
          ≤ ∫ _ in A, M' ∂μ :=
            setIntegral_mono_on (hCond.integrableOn_f hA θ) (integrableOn_const hμ_top.ne) hA
              fun z hz ↦ (hM z hz θ).trans (le_max_left M 1)
        _ = M' * μ.real A := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ U := by dsimp [U]; linarith
    refine ⟨c / U, div_pos hc_pos hU_pos, fun G y hy ↦ ?_⟩
    rw [truncatedMixtureDensity_def]
    refine le_mixingDensity_of_forall_le (fun θ ↦ ?_)
      (hCond.integrable_truncatedDensity_probMeasure hf hA hμA y G)
    have hpos : 0 < responseProb μ f A θ := hCond.responseProb_pos hA hμA θ
    rw [truncatedDensity_of_mem hy]
    calc c / U
        ≤ c / responseProb μ f A θ := div_le_div_of_nonneg_left hc_pos.le hpos (hresp_le θ)
      _ ≤ f y θ / responseProb μ f A θ := div_le_div_of_nonneg_right (hc y hy θ) hpos.le
  · refine ⟨1, zero_lt_one, fun G ↦ False.elim (hΘ (nonempty_of_probabilityMeasure G))⟩

/-- Under `IsConditionalMeanRegular` and $0 < \mu(A)$, the marginal truncated mixture density
`truncatedMixtureDensity μ f A G` integrates to $1$ with respect to $\mu$. -/
theorem integral_truncatedMixtureDensity_eq_one {Y Θ : Type*} [MeasurableSpace Y] [UniformSpace Y]
    [OpensMeasurableSpace Y] [UniformSpace Θ] [MeasurableSpace Θ]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hf : Measurable f.uncurry)
    (hA : MeasurableSet A) (hμA : 0 < μ A) (G : ProbabilityMeasure Θ) :
    ∫ y, truncatedMixtureDensity μ f A G y ∂μ = 1 := by
  have hbnd : Bornology.IsBounded (Set.range (fun _ : Y ↦ (1 : ℝ))) :=
    (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩
  have hη₁ : ∀ θ : Θ, (1 : ℝ) = condResponseMean μ f A (fun _ ↦ 1) θ := fun θ ↦ by
    rw [condResponseMean_def]
    simpa only [one_mul] using
      (setIntegral_truncatedDensity_eq_one hA (hCond.responseProb_pos hA hμA θ)).symm
  have hCond₁ : IsConditionalMeanRegular μ f A (fun _ ↦ 1) :=
    isConditionalMeanRegular_iff.mpr ⟨⟨fun _ ↦ 1, continuous_const, hbnd, hη₁⟩,
      hCond.exists_pos_lower_bound, hCond.uniformContinuousOn, hCond.exists_upper_bound,
      hCond.exists_integrable_dominator⟩
  have hfub := hCond₁.integral_eta_eq_setIntegral hf hA hμA continuous_const hbnd hη₁ G
  have hind : truncatedMixtureDensity μ f A G = A.indicator (truncatedMixtureDensity μ f A G) := by
    ext y
    by_cases hy : y ∈ A
    · exact (Set.indicator_of_mem hy _).symm
    · rw [Set.indicator_of_notMem hy, truncatedMixtureDensity_of_notMem G hy]
  rw [hind, integral_indicator hA]
  simpa [truncatedMixtureDensity_def, mixingDensity_apply] using hfub.symm

/-- Marginal censored mixture density
$f_G^C(y) := \int_\Theta f^C(y \mid \theta)\,\mathrm{d}G(\theta)$, equal to $f_G(y)$ on $A$ and to
$\int_\Theta P_\theta(A^c)\,\mathrm{d}G(\theta)$ outside $A$. -/
noncomputable def censoredMixtureDensity {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    (μ : Measure Y) (f : Y → Θ → ℝ) (A : Set Y) (G : ProbabilityMeasure Θ) (y : Y) : ℝ :=
  mixingDensity (censoredDensity μ f A) G y

/-- Unfolding equation for `censoredMixtureDensity`. -/
lemma censoredMixtureDensity_def {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    (μ : Measure Y) (f : Y → Θ → ℝ) (A : Set Y) (G : ProbabilityMeasure Θ) (y : Y) :
    censoredMixtureDensity μ f A G y = mixingDensity (censoredDensity μ f A) G y := by
  rfl

/-- On the response region $A$, `censoredMixtureDensity` agrees with the untruncated marginal
mixture density `ProbabilityTheory.mixingDensity`. -/
@[simp, grind =]
lemma censoredMixtureDensity_of_mem {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} (G : ProbabilityMeasure Θ) {y : Y} (hy : y ∈ A) :
    censoredMixtureDensity μ f A G y = mixingDensity f G y := by
  rw [censoredMixtureDensity_def, mixingDensity_apply, mixingDensity_apply]
  simp_rw [censoredDensity_of_mem hy]

/-- Outside the response region $A$, `censoredMixtureDensity` equals the nonresponse set integral
$\int_{A^c} f_G(z)\,\mathrm{d}\mu(z)$ whenever $f$ is integrable on $(A^c, \mu|_{A^c}) \otimes G$.
-/
theorem censoredMixtureDensity_of_notMem_eq_setIntegral {Y Θ : Type*} [MeasurableSpace Y]
    [MeasurableSpace Θ] {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} [SFinite (μ.restrict Aᶜ)]
    {G : ProbabilityMeasure Θ} {y : Y} (hy : y ∉ A)
    (hint : Integrable f.uncurry ((μ.restrict Aᶜ).prod (G : Measure Θ))) :
    censoredMixtureDensity μ f A G y = ∫ z in Aᶜ, mixingDensity f G z ∂μ := by
  rw [censoredMixtureDensity_def, mixingDensity_apply]
  simp_rw [censoredDensity_of_notMem hy, mixingDensity_apply]
  exact (integral_integral_swap hint).symm

/-- Truncated mixture observation law $P_G^T := \mu.\mathrm{withDensity}(f_G^T)$ supported on the
response region $A$. -/
noncomputable def truncatedMixtureMeasure {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    (μ : Measure Y) (f : Y → Θ → ℝ) (A : Set Y) (G : ProbabilityMeasure Θ) : Measure Y :=
  μ.withDensity fun y ↦ ENNReal.ofReal (truncatedMixtureDensity μ f A G y)

/-- Unfolding equation for `truncatedMixtureMeasure`. -/
lemma truncatedMixtureMeasure_def {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    (μ : Measure Y) (f : Y → Θ → ℝ) (A : Set Y) (G : ProbabilityMeasure Θ) :
    truncatedMixtureMeasure μ f A G =
      μ.withDensity fun y ↦ ENNReal.ofReal (truncatedMixtureDensity μ f A G y) := by
  rfl

/-- `truncatedMixtureMeasure` assigns zero mass to $A^c$ whenever $A$ is measurable. -/
theorem truncatedMixtureMeasure_compl_eq_zero {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} (hA : MeasurableSet A)
    (G : ProbabilityMeasure Θ) :
    truncatedMixtureMeasure μ f A G Aᶜ = 0 := by
  rw [truncatedMixtureMeasure_def, withDensity_apply _ hA.compl]
  have hcongr : ∫⁻ y in Aᶜ, ENNReal.ofReal (truncatedMixtureDensity μ f A G y) ∂μ =
      ∫⁻ _ in Aᶜ, 0 ∂μ :=
    setLIntegral_congr_fun hA.compl fun y hy ↦ by
      rw [truncatedMixtureDensity_of_notMem G hy, ENNReal.ofReal_zero]
  rw [hcongr, lintegral_zero]

/-- Under `IsConditionalMeanRegular` and $0 < \mu(A)$, `truncatedMixtureMeasure` is a probability
measure on $Y$. -/
theorem isProbabilityMeasure_truncatedMixtureMeasure {Y Θ : Type*} [MeasurableSpace Y]
    [UniformSpace Y] [OpensMeasurableSpace Y] [UniformSpace Θ] [MeasurableSpace Θ]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hf : Measurable f.uncurry)
    (hA : MeasurableSet A) (hμA : 0 < μ A) (G : ProbabilityMeasure Θ) :
    IsProbabilityMeasure (truncatedMixtureMeasure μ f A G) := by
  have hone := integral_truncatedMixtureDensity_eq_one hCond hf hA hμA G
  have hint : Integrable (truncatedMixtureDensity μ f A G) μ := by
    by_contra hni
    rw [integral_undef hni] at hone
    exact zero_ne_one hone
  obtain ⟨c, hc_pos, hc⟩ := hCond.exists_pos_lower_bound
  have hnn : ∀ y, 0 ≤ truncatedMixtureDensity μ f A G y :=
    truncatedMixtureDensity_nonneg G fun y hy θ ↦ hc_pos.le.trans (hc y hy θ)
  rw [truncatedMixtureMeasure_def]
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn), hone, ENNReal.ofReal_one]

/-- Under `IsConditionalMeanRegular` and $0 < \mu(A)$, every measurable subset $\Delta \subseteq A$
with $0 < \mu(\Delta)$ has strictly positive mass under `truncatedMixtureMeasure μ f A G`. -/
theorem truncatedMixtureMeasure_pos_of_measure_pos {Y Θ : Type*} [MeasurableSpace Y]
    [UniformSpace Y] [OpensMeasurableSpace Y] [UniformSpace Θ] [MeasurableSpace Θ]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hf : Measurable f.uncurry)
    (hA : MeasurableSet A) (hμA : 0 < μ A) (G : ProbabilityMeasure Θ)
    {Δ : Set Y} (hΔ : MeasurableSet Δ) (hΔA : Δ ⊆ A) (hμΔ : 0 < μ Δ) :
    0 < truncatedMixtureMeasure μ f A G Δ := by
  obtain ⟨c_T, hc_pos, hc_le⟩ := exists_pos_le_truncatedMixtureDensity hCond hf hA hμA
  rw [truncatedMixtureMeasure_def, withDensity_apply _ hΔ]
  have hle : ENNReal.ofReal c_T * μ Δ ≤
      ∫⁻ y in Δ, ENNReal.ofReal (truncatedMixtureDensity μ f A G y) ∂μ := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hΔ fun y hy ↦ ENNReal.ofReal_le_ofReal (hc_le G y (hΔA hy))
  exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne' hμΔ.ne').trans_le hle

/-- Untruncated mixture observation law $P_G := \mu.\mathrm{withDensity}(f_G)$ on $Y$. -/
noncomputable def mixtureMeasure {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    (μ : Measure Y) (f : Y → Θ → ℝ) (G : ProbabilityMeasure Θ) : Measure Y :=
  μ.withDensity fun y ↦ ENNReal.ofReal (mixingDensity f G y)

/-- Unfolding equation for `mixtureMeasure`. -/
lemma mixtureMeasure_def {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    (μ : Measure Y) (f : Y → Θ → ℝ) (G : ProbabilityMeasure Θ) :
    mixtureMeasure μ f G = μ.withDensity fun y ↦ ENNReal.ofReal (mixingDensity f G y) := by
  rfl

/-- Under `IsConditionalMeanRegular`, every measurable subset $\Delta \subseteq A$ with
$0 < \mu(\Delta)$ has strictly positive mass under `mixtureMeasure μ f G`. -/
theorem mixtureMeasure_pos_of_measure_pos {Y Θ : Type*} [MeasurableSpace Y] [UniformSpace Y]
    [UniformSpace Θ] [MeasurableSpace Θ] {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hf : Measurable f.uncurry)
    (G : ProbabilityMeasure Θ) {Δ : Set Y} (hΔ : MeasurableSet Δ) (hΔA : Δ ⊆ A) (hμΔ : 0 < μ Δ) :
    0 < mixtureMeasure μ f G Δ := by
  obtain ⟨c, hc_pos, hc⟩ := hCond.exists_pos_lower_bound
  obtain ⟨M, hM⟩ := hCond.exists_upper_bound
  have hc_le : ∀ y ∈ A, c ≤ mixingDensity f G y := fun y hy ↦ by
    have hmeas : Measurable (f y) := hf.of_uncurry_left
    have hint : Integrable (f y) (G : Measure Θ) :=
      Integrable.of_bound hmeas.aestronglyMeasurable (max M 1) (ae_of_all _ fun θ ↦ by
        rw [Real.norm_of_nonneg (hc_pos.le.trans (hc y hy θ))]
        exact (hM y hy θ).trans (le_max_left M 1))
    exact le_mixingDensity_of_forall_le (hc y hy) hint
  rw [mixtureMeasure_def, withDensity_apply _ hΔ]
  have hle : ENNReal.ofReal c * μ Δ ≤ ∫⁻ y in Δ, ENNReal.ofReal (mixingDensity f G y) ∂μ := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hΔ fun y hy ↦ ENNReal.ofReal_le_ofReal (hc_le y (hΔA hy))
  exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne' hμΔ.ne').trans_le hle

private lemma measure_pos_and_ae_mem_of_hasLaw_truncatedMixtureMeasure {Ω Y Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace Θ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {G : ProbabilityMeasure Θ} {X : Ω → Y}
    (hA : MeasurableSet A) (hX : HasLaw X (truncatedMixtureMeasure μ f A G) P) :
    0 < μ A ∧ (∀ᵐ ω ∂P, X ω ∈ A) := by
  have hae : ∀ᵐ ω ∂P, X ω ∈ A := by
    rw [ae_iff]
    change P (X ⁻¹' Aᶜ) = 0
    rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable hA.compl, hX.map_eq,
      truncatedMixtureMeasure_compl_eq_zero hA]
  refine ⟨?_, hae⟩
  by_contra hnot
  have hTA : truncatedMixtureMeasure μ f A G A = 0 := by
    rw [truncatedMixtureMeasure_def, withDensity_apply _ hA,
      Measure.restrict_eq_zero.mpr (nonpos_iff_eq_zero.mp (not_lt.mp hnot)),
      lintegral_zero_measure]
  have huniv : truncatedMixtureMeasure μ f A G Set.univ = 0 := nonpos_iff_eq_zero.mp <|
    calc truncatedMixtureMeasure μ f A G Set.univ
        = truncatedMixtureMeasure μ f A G (A ∪ Aᶜ) := by rw [union_compl_self]
      _ ≤ truncatedMixtureMeasure μ f A G A + truncatedMixtureMeasure μ f A G Aᶜ :=
          measure_union_le A Aᶜ
      _ = 0 := by rw [hTA, truncatedMixtureMeasure_compl_eq_zero hA, add_zero]
  have h1 : P (X ⁻¹' (Set.univ : Set Y)) = 1 := by simp
  rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ, hX.map_eq,
    huniv] at h1
  exact zero_ne_one h1

end MixtureMeanAndChannels

/-! ### Fitted-density uniqueness and exact functional equality under response coverage -/

section ResponseCoverageUniqueness

/-- Convexity of the GMLE set: under nonnegative integrable sample component densities and
existence of a positive-density mixing law, any convex combination `G₁.convexComb hab G₂` of two
GMLEs is again a GMLE. -/
theorem isGMLE_convexComb {ι Y Θ : Type*} [Fintype ι] [MeasurableSpace Θ]
    {f : Y → Θ → ℝ} {y : ι → Y} {G₁ G₂ : ProbabilityMeasure Θ}
    {a b : ℝ≥0∞} (hab : a + b = 1)
    (hf₁ : ∀ i, Integrable (f (y i)) (G₁ : Measure Θ))
    (hf₂ : ∀ i, Integrable (f (y i)) (G₂ : Measure Θ))
    (hf_nn : ∀ i θ, 0 ≤ f (y i) θ)
    (hpos : ∃ H : ProbabilityMeasure Θ, ∀ i, 0 < mixingDensity f H (y i))
    (hG₁ : IsGMLE f y G₁) (hG₂ : IsGMLE f y G₂) :
    IsGMLE f y (G₁.convexComb hab G₂) :=
  IsGMLE.convexComb hab hf₁ hf₂ hf_nn hpos hG₁ hG₂

/-- General fitted-density uniqueness for GMLEs: for any family of nonnegative sample component
densities integrable under two GMLEs `G₁, G₂` with a positive-likelihood mixing law witness, the
fitted mixture densities coincide at every observed point `y i`. -/
theorem mixingDensity_eq_of_isGMLE {ι Y Θ : Type*} [Fintype ι] [MeasurableSpace Θ]
    {f : Y → Θ → ℝ} {y : ι → Y} {G₁ G₂ : ProbabilityMeasure Θ}
    (hf₁ : ∀ i, Integrable (f (y i)) (G₁ : Measure Θ))
    (hf₂ : ∀ i, Integrable (f (y i)) (G₂ : Measure Θ))
    (hf_nn : ∀ i θ, 0 ≤ f (y i) θ)
    (hpos : ∃ H : ProbabilityMeasure Θ, ∀ i, 0 < mixingDensity f H (y i))
    (hG₁ : IsGMLE f y G₁) (hG₂ : IsGMLE f y G₂) (i : ι) :
    mixingDensity f G₁ (y i) = mixingDensity f G₂ (y i) :=
  ProbabilityTheory.mixingDensity_eq_of_isGMLE hf₁ hf₂ hf_nn hpos hG₁ hG₂ i

/-- Censored-model fitted-density uniqueness: for any two GMLEs `G₁, G₂` of `censoredDensity μ f A`
under integrable censored sample densities, nonnegative `f`, and a positive-likelihood witness, the
fitted censored mixture densities agree at every sample point `y i`. -/
theorem censoredMixtureDensity_eq_of_isGMLE {ι Y Θ : Type*} [Fintype ι] [MeasurableSpace Y]
    [MeasurableSpace Θ] {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {y : ι → Y}
    {G₁ G₂ : ProbabilityMeasure Θ}
    (hf₁ : ∀ j, Integrable (censoredDensity μ f A (y j)) (G₁ : Measure Θ))
    (hf₂ : ∀ j, Integrable (censoredDensity μ f A (y j)) (G₂ : Measure Θ))
    (hf_nn : ∀ z θ, 0 ≤ f z θ)
    (hpos : ∃ H : ProbabilityMeasure Θ, ∀ j, 0 < censoredMixtureDensity μ f A H (y j))
    (hG₁ : IsGMLE (censoredDensity μ f A) y G₁)
    (hG₂ : IsGMLE (censoredDensity μ f A) y G₂) (i : ι) :
    censoredMixtureDensity μ f A G₁ (y i) = censoredMixtureDensity μ f A G₂ (y i) := by
  have hc_nn : ∀ j θ, 0 ≤ censoredDensity μ f A (y j) θ := fun j θ ↦ by
    by_cases hy : y j ∈ A
    · rw [censoredDensity_of_mem hy]; exact hf_nn (y j) θ
    · rw [censoredDensity_of_notMem hy]; exact integral_nonneg fun z ↦ hf_nn z θ
  simp_rw [censoredMixtureDensity_def] at hpos ⊢
  exact ProbabilityTheory.mixingDensity_eq_of_isGMLE hf₁ hf₂ hc_nn hpos hG₁ hG₂ i

/-- Posterior self-consistency identity for a GMLE: on a nonempty finite sample, the sample average
of plug-in posterior means of a bounded measurable functional `η` under a GMLE `G` equals
`mixtureMean η G`. -/
theorem avg_mixturePosteriorMean_eq_mixtureMean_of_isGMLE {ι Y Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {f : Y → Θ → ℝ} {y : ι → Y} {G : ProbabilityMeasure Θ} {η : Θ → ℝ}
    (hf_nn : ∀ i θ, 0 ≤ f (y i) θ)
    (hf_int : ∀ i, Integrable (f (y i)) (G : Measure Θ))
    (hf_pos : ∀ i, 0 < mixingDensity f G (y i))
    (hG : IsGMLE f y G) (hη_meas : Measurable η) (hη_bdd : ∃ B, ∀ θ, |η θ| ≤ B) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, mixturePosteriorMean f G η (y i) = mixtureMean η G := by
  rw [mixtureMean_def]
  exact avg_mixturePosteriorMean_eq_integral_of_isGMLE hf_nn hf_int hf_pos hG hη_meas hη_bdd

/-- Fitted-density uniqueness on truncated observations: under `IsConditionalMeanRegular` and
$0 < \mu(A)$, any two GMLEs $G_1, G_2$ for a sample $y : \iota \to Y$ lying in $A$ induce identical
fitted truncated mixture densities at every observed point $y_i$. -/
theorem truncatedMixtureDensity_eq_of_isGMLE {ι Y Θ : Type*} [Fintype ι] [MeasurableSpace Y]
    [UniformSpace Y] [OpensMeasurableSpace Y] [UniformSpace Θ] [MeasurableSpace Θ]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hf : Measurable f.uncurry)
    (hA : MeasurableSet A) (hμA : 0 < μ A)
    {y : ι → Y} (hyA : ∀ i, y i ∈ A) {G₁ G₂ : ProbabilityMeasure Θ}
    (hG₁ : IsGMLE (truncatedDensity μ f A) y G₁)
    (hG₂ : IsGMLE (truncatedDensity μ f A) y G₂) (i : ι) :
    truncatedMixtureDensity μ f A G₁ (y i) = truncatedMixtureDensity μ f A G₂ (y i) := by
  obtain ⟨c, hc_pos, hc⟩ := hCond.exists_pos_lower_bound
  obtain ⟨c_T, hcT_pos, hcT_le⟩ := exists_pos_le_truncatedMixtureDensity hCond hf hA hμA
  rw [truncatedMixtureDensity_def, truncatedMixtureDensity_def]
  exact ProbabilityTheory.mixingDensity_eq_of_isGMLE
    (fun j ↦ hCond.integrable_truncatedDensity_probMeasure hf hA hμA (y j) G₁)
    (fun j ↦ hCond.integrable_truncatedDensity_probMeasure hf hA hμA (y j) G₂)
    (fun j θ ↦ truncatedDensity_nonneg (fun z hz ↦ hc_pos.le.trans (hc z hz θ)) (y j))
    ⟨G₁, fun j ↦ hcT_pos.trans_le (hcT_le G₁ (y j) (hyA j))⟩ hG₁ hG₂ i

/-- Sample response-covering condition: every element $z \in A$ appears among the realized sample
values $y_j$ ($j \in \iota$). -/
def CoversResponseSet {ι Y : Type*} (A : Set Y) (y : ι → Y) : Prop :=
  ∀ z ∈ A, ∃ j : ι, y j = z

/-- Unfolding equation for `CoversResponseSet`. -/
lemma coversResponseSet_def {ι Y : Type*} (A : Set Y) (y : ι → Y) :
    CoversResponseSet A y = (∀ z ∈ A, ∃ j : ι, y j = z) := by rfl

/-- Logical equivalence unfolding `CoversResponseSet`. -/
@[simp, grind =]
lemma coversResponseSet_iff {ι Y : Type*} {A : Set Y} {y : ι → Y} :
    CoversResponseSet A y ↔ ∀ z ∈ A, ∃ j : ι, y j = z := by rfl

/-- Exact equality of plug-in mixture means $\eta_{G_1} = \eta_{G_2}$ for any two truncated-model
GMLEs $G_1, G_2$ whenever `IsConditionalMeanRegular` holds and the observed sample in $A$ covers
the entire response region $A$. -/
theorem mixtureMean_eq_of_isGMLE_truncated {ι Y Θ : Type*} [Fintype ι] [MeasurableSpace Y]
    [UniformSpace Y] [OpensMeasurableSpace Y] [UniformSpace Θ] [MeasurableSpace Θ]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hf : Measurable f.uncurry)
    (hA : MeasurableSet A) {y : ι → Y} (hyA : ∀ j, y j ∈ A) (hB : CoversResponseSet A y)
    {G₁ G₂ : ProbabilityMeasure Θ}
    (hG₁ : IsGMLE (truncatedDensity μ f A) y G₁)
    (hG₂ : IsGMLE (truncatedDensity μ f A) y G₂) :
    mixtureMean η G₁ = mixtureMean η G₂ := by
  obtain ⟨h, hh_cont, hh_bdd, hη⟩ := hCond.exists_condMean
  by_cases hμA : 0 < μ A
  · rw [mixtureMean_def, mixtureMean_def,
      hCond.integral_eta_eq_setIntegral hf hA hμA hh_cont hh_bdd hη G₁,
      hCond.integral_eta_eq_setIntegral hf hA hμA hh_cont hh_bdd hη G₂]
    refine setIntegral_congr_fun hA fun z hz ↦ ?_
    obtain ⟨j, rfl⟩ := hB z hz
    have heq := truncatedMixtureDensity_eq_of_isGMLE hCond hf hA hμA hyA hG₁ hG₂ j
    simp only [truncatedMixtureDensity_def, mixingDensity_apply] at heq
    rw [heq]
  · have hμA0 : μ.restrict A = 0 :=
      Measure.restrict_eq_zero.mpr (nonpos_iff_eq_zero.mp (not_lt.mp hμA))
    have hη0 : ∀ θ : Θ, η θ = 0 := fun θ ↦ by
      rw [hη θ, condResponseMean_def, hμA0, integral_zero_measure]
    simp [mixtureMean_def, hη0]

end ResponseCoverageUniqueness

/-! ### Probabilistic cell-hitting and finite-support asymptotic uniqueness -/

section FiniteSupportAsymptoticUniqueness

private lemma ae_eventually_exists_mem_of_measure_pos {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Y}
    {Y_obs : ℕ → Ω → Y} (hindep : iIndepFun Y_obs P) (hlaw : ∀ i, HasLaw (Y_obs i) Q P)
    {Δ : Set Y} (hΔ : MeasurableSet Δ) (hQΔ : 0 < Q Δ) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∃ j : Fin n, Y_obs j ω ∈ Δ := by
  let E : Set Ω := {ω | ∀ i : ℕ, Y_obs i ω ∈ Δᶜ}
  have hsub : {ω | ¬∀ᶠ n in atTop, ∃ j : Fin n, Y_obs j ω ∈ Δ} ⊆ E := by
    intro ω hnot i
    by_contra hi
    rw [mem_compl_iff, not_not] at hi
    exact hnot (eventually_atTop.mpr ⟨i + 1, fun n hn ↦ ⟨⟨i, by omega⟩, hi⟩⟩)
  have hpre : ∀ i : ℕ, P (Y_obs i ⁻¹' Δᶜ) = Q Δᶜ := fun i ↦ by
    rw [← Measure.map_apply_of_aemeasurable (hlaw i).aemeasurable hΔ.compl, (hlaw i).map_eq]
  have hsum : Q Δ + Q Δᶜ = 1 := by
    rw [← measure_union disjoint_compl_right hΔ.compl, union_compl_self, ← (hlaw 0).map_eq,
      Measure.map_apply_of_aemeasurable (hlaw 0).aemeasurable MeasurableSet.univ, preimage_univ,
      measure_univ]
  have hq_lt_one : Q Δᶜ < 1 := by
    by_contra hge
    have hgt : 1 < Q Δ + Q Δᶜ :=
      calc (1 : ℝ≥0∞) = 0 + 1 := (zero_add 1).symm
        _ < Q Δ + 1 := ENNReal.add_lt_add_right ENNReal.one_ne_top hQΔ
        _ ≤ Q Δ + Q Δᶜ := by gcongr; exact not_lt.mp hge
    exact hgt.ne' hsum
  have hE_le : ∀ n : ℕ, P E ≤ (Q Δᶜ) ^ n := fun n ↦ by
    calc P E
        ≤ P (⋂ i ∈ Finset.range n, Y_obs i ⁻¹' Δᶜ) :=
          measure_mono fun ω hω ↦ mem_biInter fun i _ ↦ hω i
      _ = ∏ i ∈ Finset.range n, P (Y_obs i ⁻¹' Δᶜ) :=
          hindep.measure_inter_preimage_eq_mul (Finset.range n) fun _ _ ↦ hΔ.compl
      _ = ∏ _ ∈ Finset.range n, Q Δᶜ := Finset.prod_congr rfl fun i _ ↦ hpre i
      _ = (Q Δᶜ) ^ n := by rw [Finset.prod_const, Finset.card_range]
  have hE0 : P E = 0 := nonpos_iff_eq_zero.mp <|
    le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt_one) hE_le
  rw [ae_iff]
  exact measure_mono_null hsub hE0

/-- Under `IsConditionalMeanRegular`, finite response set $A$ on an opens-measurable uniform space
$Y$ with measurable singletons whose singletons in $A$ carry positive $\mu$-mass, and i.i.d.
observations from `truncatedMixtureMeasure μ f A G`, the sample almost surely covers $A$ for all
sufficiently large $n$. -/
theorem ae_eventually_coversResponseSet_of_finite {Ω Y Θ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [UniformSpace Y] [OpensMeasurableSpace Y] [MeasurableSingletonClass Y]
    [UniformSpace Θ] [MeasurableSpace Θ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hf : Measurable f.uncurry)
    (hA : MeasurableSet A) (hAfin : A.Finite) (hpos_atom : ∀ z ∈ A, 0 < μ {z})
    {Y_obs : ℕ → Ω → Y} {G : ProbabilityMeasure Θ}
    (hindep : iIndepFun Y_obs P)
    (hlaw : ∀ i, HasLaw (Y_obs i) (truncatedMixtureMeasure μ f A G) P) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, CoversResponseSet A (fun j : Fin n ↦ Y_obs j ω) := by
  have hμA : 0 < μ A := (measure_pos_and_ae_mem_of_hasLaw_truncatedMixtureMeasure hA (hlaw 0)).1
  have hall : ∀ z ∈ A, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∃ j : Fin n, Y_obs j ω = z := fun z hz ↦ by
    have hmeas_z : MeasurableSet ({z} : Set Y) := measurableSet_singleton z
    have hQ_pos : 0 < truncatedMixtureMeasure μ f A G {z} :=
      truncatedMixtureMeasure_pos_of_measure_pos hCond hf hA hμA G hmeas_z
        (singleton_subset_iff.mpr hz) (hpos_atom z hz)
    simpa only [mem_singleton_iff] using
      ae_eventually_exists_mem_of_measure_pos hindep hlaw hmeas_z hQ_pos
  filter_upwards [(ae_ball_iff (Set.Finite.countable hAfin)).mpr hall] with ω hω
  simpa only [coversResponseSet_iff] using (eventually_all_finite hAfin).mpr hω

/-- On any finite measurable response set $A$ in an opens-measurable uniform space $Y$ with
measurable singletons, under `IsConditionalMeanRegular` and i.i.d. observations from
`truncatedMixtureMeasure μ f A G`, any two sequences of truncated-model GMLEs $G_1(n), G_2(n)$ have
*eventually identical* plug-in mixture means $\eta_{G_1(n)} = \eta_{G_2(n)}$ almost surely (without
assuming every point of $A$ has positive $\mu$-mass). -/
theorem ae_eventually_mixtureMean_eq_of_finite {Ω Y Θ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [UniformSpace Y] [OpensMeasurableSpace Y] [MeasurableSingletonClass Y]
    [UniformSpace Θ] [MeasurableSpace Θ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hf : Measurable f.uncurry)
    (hA : MeasurableSet A) (hAfin : A.Finite)
    {Y_obs : ℕ → Ω → Y} {G : ProbabilityMeasure Θ}
    (hindep : iIndepFun Y_obs P)
    (hlaw : ∀ i, HasLaw (Y_obs i) (truncatedMixtureMeasure μ f A G) P)
    {G₁ G₂ : ℕ → Ω → ProbabilityMeasure Θ}
    (hG₁ : ∀ᵐ ω ∂P, ∀ n, IsGMLE (truncatedDensity μ f A) (fun j : Fin n ↦ Y_obs j ω) (G₁ n ω))
    (hG₂ : ∀ᵐ ω ∂P, ∀ n, IsGMLE (truncatedDensity μ f A) (fun j : Fin n ↦ Y_obs j ω) (G₂ n ω)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, mixtureMean η (G₁ n ω) = mixtureMean η (G₂ n ω) := by
  have hμA : 0 < μ A := (measure_pos_and_ae_mem_of_hasLaw_truncatedMixtureMeasure hA (hlaw 0)).1
  have hae_mem : ∀ᵐ ω ∂P, ∀ i : ℕ, Y_obs i ω ∈ A :=
    ae_all_iff.mpr fun i ↦ (measure_pos_and_ae_mem_of_hasLaw_truncatedMixtureMeasure hA (hlaw i)).2
  let Apos : Set Y := {z ∈ A | 0 < μ {z}}
  have hApos_fin : Apos.Finite := hAfin.subset fun _ hz ↦ hz.1
  have hdiff_null : μ (A \ Apos) = 0 := by
    have hdiff_fin : (A \ Apos).Finite := hAfin.subset sdiff_subset
    have hbiUnion : A \ Apos = ⋃ z ∈ A \ Apos, ({z} : Set Y) := by ext y; simp
    rw [hbiUnion, measure_biUnion_null_iff (Set.Finite.countable hdiff_fin)]
    exact fun z hz ↦ nonpos_iff_eq_zero.mp (not_lt.mp fun hpos ↦ hz.2 ⟨hz.1, hpos⟩)
  have hall_pos : ∀ z ∈ Apos, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∃ j : Fin n, Y_obs j ω = z :=
    fun z hz ↦ by
      have hmeas_z : MeasurableSet ({z} : Set Y) := measurableSet_singleton z
      have hQ_pos : 0 < truncatedMixtureMeasure μ f A G {z} :=
        truncatedMixtureMeasure_pos_of_measure_pos hCond hf hA hμA G hmeas_z
          (singleton_subset_iff.mpr hz.1) hz.2
      simpa only [mem_singleton_iff] using
        ae_eventually_exists_mem_of_measure_pos hindep hlaw hmeas_z hQ_pos
  obtain ⟨h, hh_cont, hh_bdd, hη⟩ := hCond.exists_condMean
  filter_upwards [hae_mem, hG₁, hG₂,
    (ae_ball_iff (Set.Finite.countable hApos_fin)).mpr hall_pos] with ω hω_mem hω_G₁ hω_G₂ hω_cov
  filter_upwards [(eventually_all_finite hApos_fin).mpr hω_cov] with n hn_cov
  rw [mixtureMean_def, mixtureMean_def,
    hCond.integral_eta_eq_setIntegral hf hA hμA hh_cont hh_bdd hη (G₁ n ω),
    hCond.integral_eta_eq_setIntegral hf hA hμA hh_cont hh_bdd hη (G₂ n ω)]
  refine integral_congr_ae ?_
  have hae_Apos : ∀ᵐ z ∂μ.restrict A, z ∈ Apos := by
    rw [ae_iff, Measure.restrict_apply' hA]
    have hset : {z | z ∉ Apos} ∩ A = A \ Apos := by ext z; simp [and_comm]
    rw [hset]
    exact hdiff_null
  filter_upwards [hae_Apos] with z hz
  obtain ⟨j, rfl⟩ := hn_cov z hz
  have heq := truncatedMixtureDensity_eq_of_isGMLE hCond hf hA hμA (fun k ↦ hω_mem k.1)
    (hω_G₁ n) (hω_G₂ n) j
  simp only [truncatedMixtureDensity_def, mixingDensity_apply] at heq
  rw [heq]

/-- Finite-support asymptotic uniqueness of truncated Empirical Bayes functional estimators: when
$A$ is finite on an opens-measurable uniform space $Y$ with measurable singletons and
`IsConditionalMeanRegular` holds, for any two sequences of truncated GMLEs $G_1(n), G_2(n)$ along
i.i.d. observations from `truncatedMixtureMeasure μ f A G`, almost surely
$\lim_{n \to \infty} (\eta_{G_1(n)} - \eta_{G_2(n)}) = 0$. -/
theorem ae_tendsto_mixtureMean_sub_of_finite {Ω Y Θ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [UniformSpace Y] [OpensMeasurableSpace Y] [MeasurableSingletonClass Y]
    [UniformSpace Θ] [MeasurableSpace Θ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hf : Measurable f.uncurry)
    (hA : MeasurableSet A) (hAfin : A.Finite)
    {Y_obs : ℕ → Ω → Y} {G : ProbabilityMeasure Θ}
    (hindep : iIndepFun Y_obs P)
    (hlaw : ∀ i, HasLaw (Y_obs i) (truncatedMixtureMeasure μ f A G) P)
    {G₁ G₂ : ℕ → Ω → ProbabilityMeasure Θ}
    (hG₁ : ∀ᵐ ω ∂P, ∀ n, IsGMLE (truncatedDensity μ f A) (fun j : Fin n ↦ Y_obs j ω) (G₁ n ω))
    (hG₂ : ∀ᵐ ω ∂P, ∀ n, IsGMLE (truncatedDensity μ f A) (fun j : Fin n ↦ Y_obs j ω) (G₂ n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ mixtureMean η (G₁ n ω) - mixtureMean η (G₂ n ω)) atTop (𝓝 0) := by
  filter_upwards [ae_eventually_mixtureMean_eq_of_finite hCond hf hA hAfin hindep hlaw hG₁ hG₂]
    with ω hω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hω] with n hn
  simp [hn]

end FiniteSupportAsymptoticUniqueness

/-! ### General-support asymptotic uniqueness via inner-regular compact approximation -/

section GeneralSupportAsymptoticUniqueness

private lemma exists_cells_abs_mixtureMean_sub_lt {Y Θ : Type*} [MeasurableSpace Y]
    [UniformSpace Y] [BorelSpace Y] [UniformSpace Θ] [MeasurableSpace Θ]
    {μ : Measure Y} [μ.InnerRegularCompactLTTop] {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hf : Measurable f.uncurry)
    (hA : MeasurableSet A) (hμA : 0 < μ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (l : ℕ) (D : Fin l → Set Y),
      (∀ r : Fin l, MeasurableSet (D r) ∧ D r ⊆ A ∧ 0 < μ (D r)) ∧
      ∀ {κ : Type*} [Fintype κ] (z : κ → Y), (∀ k, z k ∈ A) →
        (∀ r : Fin l, ∃ k : κ, z k ∈ D r) →
        ∀ G₁ G₂ : ProbabilityMeasure Θ,
          IsGMLE (truncatedDensity μ f A) z G₁ →
          IsGMLE (truncatedDensity μ f A) z G₂ →
          |mixtureMean η G₁ - mixtureMean η G₂| < ε := by
  by_cases hΘ : Nonempty Θ
  · classical
    have hμ_top : μ A < ⊤ := hCond.measure_lt_top hA
    obtain ⟨h, hh_cont, hh_bdd, hη⟩ := hCond.exists_condMean
    obtain ⟨B, hB_pos, hB_range⟩ := hh_bdd.exists_pos_norm_le
    have hBy : ∀ y, |h y| ≤ B := fun y ↦ by
      simpa only [Real.norm_eq_abs] using hB_range (h y) (mem_range_self y)
    obtain ⟨c, hc_pos, hc⟩ := hCond.exists_pos_lower_bound
    obtain ⟨g, K, hK_pos, hg_int, hg_nn, hg_dom⟩ :=
      hCond.exists_truncatedDensity_le_mul_dom hA hμA
    let ν : Measure Y := μ.withDensity fun y ↦ ENNReal.ofReal (g y)
    have hνA_lt : ν A < ⊤ := by
      rw [withDensity_apply _ hA]
      refine lt_of_le_of_lt ?_ (hg_int.integrableOn (s := A)).2
      exact setLIntegral_mono' hA fun y _ ↦
        (ENNReal.ofReal_le_ofReal (le_abs_self (g y))).trans_eq (ofReal_norm (g y))
    let δ_tail : ℝ := (ε / 4) / (2 * B * K)
    have hBK_pos : 0 < 2 * B * K := by positivity
    have hδ_tail_pos : 0 < δ_tail := div_pos (by linarith) hBK_pos
    obtain ⟨C, hCA, hC_comp, hC_closed, hν_diff⟩ :=
      hA.exists_isCompact_isClosed_sdiff_lt (μ := ν) hνA_lt.ne
        (ENNReal.ofReal_pos.mpr hδ_tail_pos).ne'
    have hC_meas : MeasurableSet C := hC_closed.measurableSet
    have hAC_meas : MeasurableSet (A \ C) := hA.diff hC_meas
    have hg_diff_lt : ∫ y in A \ C, g y ∂μ < δ_tail := by
      have hg_nn_AC : ∀ᵐ y ∂μ.restrict (A \ C), 0 ≤ g y :=
        ae_restrict_of_forall_mem hAC_meas fun y hy ↦ hg_nn y hy.1
      rw [withDensity_apply _ hAC_meas,
        ← ofReal_integral_eq_lintegral_ofReal (hg_int.integrableOn (s := A \ C)) hg_nn_AC]
        at hν_diff
      exact (ENNReal.ofReal_lt_ofReal_iff hδ_tail_pos).mp hν_diff
    have hμC_lt : μ C < ⊤ := (measure_mono hCA).trans_lt hμ_top
    let M_C : ℝ := μ.real C + 1
    have hMC_pos : 0 < M_C := by
      have : 0 ≤ μ.real C := ENNReal.toReal_nonneg
      dsimp [M_C]; linarith
    let ε_core : ℝ := (ε / 4) / M_C
    have hε_core_pos : 0 < ε_core := div_pos (by linarith) hMC_pos
    obtain ⟨U, hU_mem, _, _, hU_eq⟩ :=
      hCond.exists_entourage_abs_mul_integral_truncatedDensity_sub_lt hf hA hμA hh_cont hh_bdd
        hC_comp hCA hε_core_pos
    obtain ⟨W, hW_mem, hW_open, _, hWW_U⟩ := comp_open_symm_mem_uniformity_sets hU_mem
    let ballW : Y → Set Y := fun x ↦ Prod.mk x ⁻¹' W
    have hball_open : ∀ x, IsOpen (ballW x) := fun x ↦
      hW_open.preimage (Continuous.prodMk_right x)
    obtain ⟨S, hCS⟩ := hC_comp.elim_finite_subcover ballW hball_open
      fun x _ ↦ mem_iUnion.mpr ⟨x, refl_mem_uniformity hW_mem⟩
    let Δ : Y → Set Y := fun x ↦ ballW x ∩ C
    have hΔ_meas : ∀ x, MeasurableSet (Δ x) := fun x ↦ (hball_open x).measurableSet.inter hC_meas
    let Spos : Finset Y := S.filter fun x ↦ 0 < μ (Δ x)
    let e : Fin Spos.card ≃ {x // x ∈ Spos} := Spos.equivFin.symm
    let D : Fin Spos.card → Set Y := fun r ↦ Δ (e r).1
    refine ⟨Spos.card, D, fun r ↦ ?_, ?_⟩
    · have hr := Finset.mem_filter.mp (e r).2
      exact ⟨hΔ_meas (e r).1, inter_subset_right.trans hCA, hr.2⟩
    · intro κ _ z hzA hhit G₁ G₂ hG₁ hG₂
      let ψ : ProbabilityMeasure Θ → Y → ℝ :=
        fun H y ↦ h y * truncatedMixtureDensity μ f A H y
      have hψ_eval : ∀ (H : ProbabilityMeasure Θ) (y : Y),
          ψ H y = h y * ∫ θ, truncatedDensity μ f A y θ ∂(H : Measure Θ) := fun H y ↦ by
        simp only [ψ, truncatedMixtureDensity_def, mixingDensity_apply]
      have hψ_dom : ∀ (H : ProbabilityMeasure Θ), ∀ y ∈ A, |ψ H y| ≤ (B * K) * g y :=
        fun H y hy ↦ by
          have ht_nn : 0 ≤ truncatedMixtureDensity μ f A H y :=
            truncatedMixtureDensity_nonneg H (fun w hw θ ↦ hc_pos.le.trans (hc w hw θ)) y
          have ht_le : truncatedMixtureDensity μ f A H y ≤ K * g y :=
            mixingDensity_le_of_forall_le (fun θ ↦ hg_dom y hy θ)
              (hCond.integrable_truncatedDensity_probMeasure hf hA hμA y H)
          rw [abs_mul, abs_of_nonneg ht_nn]
          calc |h y| * truncatedMixtureDensity μ f A H y
              ≤ B * (K * g y) := mul_le_mul (hBy y) ht_le ht_nn hB_pos.le
            _ = (B * K) * g y := by ring
      have hψ_meas : ∀ H : ProbabilityMeasure Θ, Measurable (ψ H) := fun H ↦ by
        have h_eq : truncatedMixtureDensity μ f A H =
            fun x ↦ ∫ θ, truncatedDensity μ f A x θ ∂(H : Measure Θ) :=
          funext fun x ↦ by rw [truncatedMixtureDensity_def, mixingDensity_apply]
        refine hh_cont.measurable.mul ?_
        rw [h_eq]
        have hT_meas := hCond.measurable_truncatedDensity_uncurry hf hA
        exact (hT_meas.stronglyMeasurable.integral_prod_right (ν := (H : Measure Θ))).measurable
      have hψ_int : ∀ H : ProbabilityMeasure Θ, IntegrableOn (ψ H) A μ := fun H ↦
        ((hg_int.integrableOn (s := A)).const_mul (B * K)).mono' (hψ_meas H).aestronglyMeasurable
          (ae_restrict_of_forall_mem hA fun y hy ↦
            (Real.norm_eq_abs _).trans_le (hψ_dom H y hy))
      have hmean_diff : mixtureMean η G₁ - mixtureMean η G₂ =
          ∫ y in A, (ψ G₁ y - ψ G₂ y) ∂μ := by
        rw [mixtureMean_def, mixtureMean_def,
          hCond.integral_eta_eq_setIntegral hf hA hμA hh_cont hh_bdd hη G₁,
          hCond.integral_eta_eq_setIntegral hf hA hμA hh_cont hh_bdd hη G₂]
        simp_rw [← hψ_eval]
        exact (integral_sub (hψ_int G₁) (hψ_int G₂)).symm
      have hC_diff_null : μ (C \ ⋃ x ∈ Spos, Δ x) = 0 := by
        let Szero : Finset Y := S.filter fun x ↦ ¬0 < μ (Δ x)
        have hsub0 : C \ ⋃ x ∈ Spos, Δ x ⊆ ⋃ x ∈ Szero, Δ x := by
          intro y ⟨hyC, hy_not⟩
          rcases mem_iUnion₂.mp (hCS hyC) with ⟨x, hxS, hxW⟩
          by_cases hpos : 0 < μ (Δ x)
          · exact False.elim (hy_not (mem_iUnion₂.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, hpos⟩,
              ⟨hxW, hyC⟩⟩))
          · exact mem_iUnion₂.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, hpos⟩, ⟨hxW, hyC⟩⟩
        refine measure_mono_null hsub0 ((measure_biUnion_null_iff Szero.countable_toSet).mpr ?_)
        exact fun x hx ↦ nonpos_iff_eq_zero.mp (not_lt.mp (Finset.mem_filter.mp hx).2)
      have hae_C : ∀ᵐ y ∂μ.restrict C, |ψ G₁ y - ψ G₂ y| ≤ 2 * ε_core := by
        have hae_mem : ∀ᵐ y ∂μ.restrict C, y ∈ ⋃ x ∈ Spos, Δ x := by
          rw [ae_iff, Measure.restrict_apply' hC_meas]
          have hset : {y | y ∉ ⋃ x ∈ Spos, Δ x} ∩ C = C \ ⋃ x ∈ Spos, Δ x := by
            ext y; simp [and_comm]
          rw [hset]
          exact hC_diff_null
        filter_upwards [hae_mem] with y hy
        rcases mem_iUnion₂.mp hy with ⟨x, hxSpos, hyΔ⟩
        let r : Fin Spos.card := e.symm ⟨x, hxSpos⟩
        obtain ⟨k, hzk⟩ := hhit r
        have hzkΔ : z k ∈ Δ x := by simpa [D, r] using hzk
        have hyzk_U : (y, z k) ∈ U := hWW_U ⟨x, SetRel.symm W hyΔ.1, hzkΔ.1⟩
        have heq_k : ψ G₁ (z k) = ψ G₂ (z k) := by
          dsimp [ψ]
          rw [truncatedMixtureDensity_eq_of_isGMLE hCond hf hA hμA hzA hG₁ hG₂ k]
        have h₁ : |ψ G₁ y - ψ G₂ (z k)| < ε_core := by
          rw [← heq_k]
          simpa only [← hψ_eval] using hU_eq y hyΔ.2 (z k) hzkΔ.2 hyzk_U G₁
        have h₂ : |ψ G₂ y - ψ G₂ (z k)| < ε_core := by
          simpa only [← hψ_eval] using hU_eq y hyΔ.2 (z k) hzkΔ.2 hyzk_U G₂
        have htri := abs_sub_le (ψ G₁ y) (ψ G₂ (z k)) (ψ G₂ y)
        rw [abs_sub_comm (ψ G₂ (z k)) (ψ G₂ y)] at htri
        linarith [htri, h₁, h₂]
      have hdiff_int : IntegrableOn (fun y ↦ |ψ G₁ y - ψ G₂ y|) A μ :=
        ((hψ_int G₁).sub (hψ_int G₂)).abs
      have hC_bound : ∫ y in C, |ψ G₁ y - ψ G₂ y| ∂μ ≤ (2 * ε_core) * μ.real C := by
        calc ∫ y in C, |ψ G₁ y - ψ G₂ y| ∂μ
            ≤ ∫ _ in C, 2 * ε_core ∂μ :=
              integral_mono_ae (hdiff_int.mono_set hCA) (integrableOn_const hμC_lt.ne) hae_C
          _ = (2 * ε_core) * μ.real C := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      have htail_bound :
          ∫ y in A \ C, |ψ G₁ y - ψ G₂ y| ∂μ ≤ (2 * B * K) * ∫ y in A \ C, g y ∂μ := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hdiff_int.mono_set sdiff_subset)
          (((hg_int.integrableOn (s := A)).mono_set sdiff_subset).const_mul (2 * B * K))
          hAC_meas fun y hy ↦ ?_
        calc |ψ G₁ y - ψ G₂ y|
            ≤ |ψ G₁ y| + |ψ G₂ y| := abs_sub _ _
          _ ≤ (B * K) * g y + (B * K) * g y :=
              add_le_add (hψ_dom G₁ y hy.1) (hψ_dom G₂ y hy.1)
          _ = (2 * B * K) * g y := by ring
      have hsplit_int : ∫ y in A, |ψ G₁ y - ψ G₂ y| ∂μ =
          (∫ y in C, |ψ G₁ y - ψ G₂ y| ∂μ) + ∫ y in A \ C, |ψ G₁ y - ψ G₂ y| ∂μ := by
        conv_lhs => rw [(union_sdiff_cancel hCA).symm]
        exact setIntegral_union disjoint_sdiff_self_right hAC_meas
          (hdiff_int.mono_set hCA) (hdiff_int.mono_set sdiff_subset)
      have hcore_lt : (2 * ε_core) * μ.real C < ε / 2 := by
        calc (2 * ε_core) * μ.real C
            < (2 * ε_core) * M_C :=
              mul_lt_mul_of_pos_left (by dsimp [M_C]; linarith) (by positivity)
          _ = ε / 2 := by dsimp [ε_core]; field_simp [hMC_pos.ne']; ring
      have htail_lt : (2 * B * K) * ∫ y in A \ C, g y ∂μ < ε / 4 := by
        calc (2 * B * K) * ∫ y in A \ C, g y ∂μ
            < (2 * B * K) * δ_tail := mul_lt_mul_of_pos_left hg_diff_lt hBK_pos
          _ = ε / 4 := by dsimp [δ_tail]; field_simp [hBK_pos.ne']
      calc |mixtureMean η G₁ - mixtureMean η G₂|
          = |∫ y in A, (ψ G₁ y - ψ G₂ y) ∂μ| := by rw [hmean_diff]
        _ ≤ ∫ y in A, |ψ G₁ y - ψ G₂ y| ∂μ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun y ↦ ψ G₁ y - ψ G₂ y)
        _ = (∫ y in C, |ψ G₁ y - ψ G₂ y| ∂μ) + ∫ y in A \ C, |ψ G₁ y - ψ G₂ y| ∂μ := hsplit_int
        _ ≤ (2 * ε_core) * μ.real C + (2 * B * K) * ∫ y in A \ C, g y ∂μ :=
            add_le_add hC_bound htail_bound
        _ < ε / 2 + ε / 4 := add_lt_add hcore_lt htail_lt
        _ < ε := by linarith
  · refine ⟨0, Fin.elim0, fun r ↦ Fin.elim0 r, fun _ _ _ G₁ ↦
      False.elim (hΘ (nonempty_of_probabilityMeasure G₁))⟩

private lemma ae_eventually_hit_cell_seq {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Y} {A : Set Y} {μ : Measure Y}
    {Y_obs : ℕ → Ω → Y} (hindep : iIndepFun Y_obs P) (hlaw : ∀ i, HasLaw (Y_obs i) Q P)
    (hQA : ∀ Δ, MeasurableSet Δ → Δ ⊆ A → 0 < μ Δ → 0 < Q Δ)
    (l : ℕ → ℕ) (D : ∀ m, Fin (l m) → Set Y)
    (hD : ∀ m r, MeasurableSet (D m r) ∧ D m r ⊆ A ∧ 0 < μ (D m r)) :
    ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ n in atTop, ∀ r : Fin (l m), ∃ j : Fin n, Y_obs j ω ∈ D m r := by
  rw [ae_all_iff]
  intro m
  have hr_hit : ∀ r : Fin (l m), ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∃ j : Fin n, Y_obs j ω ∈ D m r :=
    fun r ↦ ae_eventually_exists_mem_of_measure_pos hindep hlaw (hD m r).1
      (hQA (D m r) (hD m r).1 (hD m r).2.1 (hD m r).2.2)
  filter_upwards [ae_all_iff.mpr hr_hit] with ω hω using eventually_all.mpr hω

/-- Uniform-over-all-GMLEs oscillation vanishing: on a Borel uniform space $Y$ with
`InnerRegularCompactLTTop` dominating measure $\mu$, under `IsConditionalMeanRegular` and i.i.d.
observations from `truncatedMixtureMeasure μ f A G`, almost surely for every $\varepsilon > 0$ and
all sufficiently large $n$, *every* pair of truncated GMLEs $G_1, G_2$ on the $n$-sample satisfies
$|\eta_{G_1} - \eta_{G_2}| < \varepsilon$. -/
theorem ae_forall_pos_exists_forall_isGMLE_abs_mixtureMean_sub_lt {Ω Y Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [UniformSpace Y] [BorelSpace Y]
    [UniformSpace Θ] [MeasurableSpace Θ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Y} [μ.InnerRegularCompactLTTop] {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hf : Measurable f.uncurry)
    (hA : MeasurableSet A) {Y_obs : ℕ → Ω → Y} {G : ProbabilityMeasure Θ}
    (hindep : iIndepFun Y_obs P)
    (hlaw : ∀ i, HasLaw (Y_obs i) (truncatedMixtureMeasure μ f A G) P) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ G₁ G₂ : ProbabilityMeasure Θ,
      IsGMLE (truncatedDensity μ f A) (fun j : Fin n ↦ Y_obs j ω) G₁ →
      IsGMLE (truncatedDensity μ f A) (fun j : Fin n ↦ Y_obs j ω) G₂ →
      |mixtureMean η G₁ - mixtureMean η G₂| < ε := by
  have hμA : 0 < μ A := (measure_pos_and_ae_mem_of_hasLaw_truncatedMixtureMeasure hA (hlaw 0)).1
  have hae_mem : ∀ᵐ ω ∂P, ∀ i : ℕ, Y_obs i ω ∈ A :=
    ae_all_iff.mpr fun i ↦ (measure_pos_and_ae_mem_of_hasLaw_truncatedMixtureMeasure hA (hlaw i)).2
  choose l D hD_props hD_bound using fun m : ℕ ↦
    exists_cells_abs_mixtureMean_sub_lt hCond hf hA hμA
      (show (0 : ℝ) < ((m : ℝ) + 1)⁻¹ by positivity)
  have hae_hit := ae_eventually_hit_cell_seq hindep hlaw
    (fun Δ hΔ hΔA hμΔ ↦ truncatedMixtureMeasure_pos_of_measure_pos hCond hf hA hμA G hΔ hΔA hμΔ)
    l D hD_props
  filter_upwards [hae_mem, hae_hit] with ω hω_mem hω_hit ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt ε⁻¹
  have hεm_lt : ((m : ℝ) + 1)⁻¹ < ε := inv_lt_of_inv_lt₀ hε (hm.trans (by linarith))
  filter_upwards [hω_hit m] with n hn_hit G₁ G₂ hG₁ hG₂
  exact (hD_bound m (fun j : Fin n ↦ Y_obs j ω) (fun j ↦ hω_mem j.1) hn_hit G₁ G₂ hG₁ hG₂).trans
    hεm_lt

/-- General-support asymptotic uniqueness of truncated Empirical Bayes functional estimators: on a
Borel uniform space $Y$ with `InnerRegularCompactLTTop` dominating measure $\mu$, under
`IsConditionalMeanRegular` and i.i.d. observations from `truncatedMixtureMeasure μ f A G`, any two
sequences of truncated GMLEs $G_1(n), G_2(n)$ satisfy
$\lim_{n \to \infty} (\eta_{G_1(n)} - \eta_{G_2(n)}) = 0$ almost surely without identifiability. -/
theorem ae_tendsto_mixtureMean_sub_truncated {Ω Y Θ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [UniformSpace Y] [BorelSpace Y] [UniformSpace Θ] [MeasurableSpace Θ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Y} [μ.InnerRegularCompactLTTop]
    {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hf : Measurable f.uncurry)
    (hA : MeasurableSet A) {Y_obs : ℕ → Ω → Y} {G : ProbabilityMeasure Θ}
    (hindep : iIndepFun Y_obs P)
    (hlaw : ∀ i, HasLaw (Y_obs i) (truncatedMixtureMeasure μ f A G) P)
    {G₁ G₂ : ℕ → Ω → ProbabilityMeasure Θ}
    (hG₁ : ∀ᵐ ω ∂P, ∀ n, IsGMLE (truncatedDensity μ f A) (fun j : Fin n ↦ Y_obs j ω) (G₁ n ω))
    (hG₂ : ∀ᵐ ω ∂P, ∀ n, IsGMLE (truncatedDensity μ f A) (fun j : Fin n ↦ Y_obs j ω) (G₂ n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ mixtureMean η (G₁ n ω) - mixtureMean η (G₂ n ω)) atTop (𝓝 0) := by
  filter_upwards [ae_forall_pos_exists_forall_isGMLE_abs_mixtureMean_sub_lt hCond hf hA hindep
    hlaw, hG₁, hG₂] with ω hω hω₁ hω₂
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω ε hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  simpa only [Real.dist_eq, sub_zero] using hN n hn (G₁ n ω) (G₂ n ω) (hω₁ n) (hω₂ n)

end GeneralSupportAsymptoticUniqueness

/-! ### Strong consistency under a single weakly consistent GMLE and censored reduction -/

section ConsistencyAndCensoredReduction

/-- Strong law of large numbers for empirical average log-likelihoods: for any probability measure
`Q` on `Y` and mixing distribution `H` whose log mixture density `y ↦ log (mixingDensity f H y)` is
`Q`-integrable, the sample average along the i.i.d. product law `Measure.infinitePi (fun _ ↦ Q)`
converges almost surely to `∫ y, log (mixingDensity f H y) ∂Q`. -/
theorem ae_tendsto_avg_log_mixingDensity {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    (Q : Measure Y) [IsProbabilityMeasure Q] {f : Y → Θ → ℝ} (H : ProbabilityMeasure Θ)
    (hint : Integrable (fun y ↦ Real.log (mixingDensity f H y)) Q) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.log (mixingDensity f H (x i)))
        atTop (𝓝 (∫ y, Real.log (mixingDensity f H y) ∂Q)) := by
  simpa only [smul_eq_mul] using TauCeti.Probability.strong_law_ae_infinitePi Q hint

/-- Log-likelihood optimality characterization of a GMLE: under nonnegative sample component
densities and existence of a positive-density mixing law, `G` is a GMLE if and only if all its
fitted sample densities are strictly positive and it maximizes `mixtureLogLikelihood f y` over all
positive-density mixing laws. -/
theorem isGMLE_iff_forall_mixtureLogLikelihood_le {ι Y Θ : Type*} [Fintype ι] [MeasurableSpace Θ]
    {f : Y → Θ → ℝ} {y : ι → Y} {G : ProbabilityMeasure Θ} (hf_nn : ∀ i θ, 0 ≤ f (y i) θ)
    (hpos : ∃ H : ProbabilityMeasure Θ, ∀ i, 0 < mixingDensity f H (y i)) :
    IsGMLE f y G ↔
      (∀ i, 0 < mixingDensity f G (y i)) ∧
        ∀ H : ProbabilityMeasure Θ,
          (∀ i, 0 < mixingDensity f H (y i)) →
            mixtureLogLikelihood f y H ≤ mixtureLogLikelihood f y G :=
  ProbabilityTheory.isGMLE_iff_forall_mixtureLogLikelihood_le hf_nn hpos

/-- Population Gibbs--Jensen optimality of the true mixing distribution `G`: for nonnegative
component densities `f`, if `f_G` integrates to `1`, `f_H` is integrable with integral at most `1`,
`f_H > 0` wherever `f_G > 0`, and both log-weighted densities are integrable, then
`∫ y, log (f_H(y)) * f_G(y) ∂μ ≤ ∫ y, log (f_G(y)) * f_G(y) ∂μ`. -/
theorem integral_log_mixingDensity_le {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    {μ : Measure Y} {f : Y → Θ → ℝ} {G H : ProbabilityMeasure Θ}
    (hf_nn : ∀ y θ, 0 ≤ f y θ)
    (hGH_pos : ∀ y, 0 < mixingDensity f G y → 0 < mixingDensity f H y)
    (hG_mass : ∫ y, mixingDensity f G y ∂μ = 1)
    (hH_int : Integrable (fun y ↦ mixingDensity f H y) μ)
    (hH_mass : ∫ y, mixingDensity f H y ∂μ ≤ 1)
    (hlogH_int : Integrable (fun y ↦ Real.log (mixingDensity f H y) * mixingDensity f G y) μ)
    (hlogG_int : Integrable (fun y ↦ Real.log (mixingDensity f G y) * mixingDensity f G y) μ) :
    ∫ y, Real.log (mixingDensity f H y) * mixingDensity f G y ∂μ ≤
      ∫ y, Real.log (mixingDensity f G y) * mixingDensity f G y ∂μ :=
  ProbabilityTheory.integral_log_mixingDensity_le_of_nonneg hf_nn hGH_pos hG_mass hH_int hH_mass
    hlogH_int hlogG_int

/-- Existence of at least one sequence $G_0(n)$ of truncated-model GMLEs along the observation
stream `Y_obs` that converges weakly almost surely to the true mixing distribution $G$. -/
def ExistsWeaklyConsistentTruncatedGMLE {Ω Y Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    (P : Measure Ω) (μ : Measure Y) (f : Y → Θ → ℝ) (A : Set Y)
    (Y_obs : ℕ → Ω → Y) (G : ProbabilityMeasure Θ) : Prop :=
  ∃ G₀ : ℕ → Ω → ProbabilityMeasure Θ, ∀ᵐ ω ∂P,
    (∀ n, IsGMLE (truncatedDensity μ f A) (fun j : Fin n ↦ Y_obs j ω) (G₀ n ω)) ∧
      Tendsto (fun n ↦ G₀ n ω) atTop (𝓝 G)

/-- Unfolding equation for `ExistsWeaklyConsistentTruncatedGMLE`. -/
lemma existsWeaklyConsistentTruncatedGMLE_def {Ω Y Θ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    (P : Measure Ω) (μ : Measure Y) (f : Y → Θ → ℝ) (A : Set Y)
    (Y_obs : ℕ → Ω → Y) (G : ProbabilityMeasure Θ) :
    ExistsWeaklyConsistentTruncatedGMLE P μ f A Y_obs G =
      (∃ G₀ : ℕ → Ω → ProbabilityMeasure Θ, ∀ᵐ ω ∂P,
        (∀ n, IsGMLE (truncatedDensity μ f A) (fun j : Fin n ↦ Y_obs j ω) (G₀ n ω)) ∧
          Tendsto (fun n ↦ G₀ n ω) atTop (𝓝 G)) := by rfl

/-- Logical equivalence unfolding `ExistsWeaklyConsistentTruncatedGMLE`. -/
@[simp, grind =]
lemma existsWeaklyConsistentTruncatedGMLE_iff {Ω Y Θ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {P : Measure Ω} {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y}
    {Y_obs : ℕ → Ω → Y} {G : ProbabilityMeasure Θ} :
    ExistsWeaklyConsistentTruncatedGMLE P μ f A Y_obs G ↔
      ∃ G₀ : ℕ → Ω → ProbabilityMeasure Θ, ∀ᵐ ω ∂P,
        (∀ n, IsGMLE (truncatedDensity μ f A) (fun j : Fin n ↦ Y_obs j ω) (G₀ n ω)) ∧
          Tendsto (fun n ↦ G₀ n ω) atTop (𝓝 G) := by rfl

/-- Strong consistency of Empirical Bayes functional estimators without identifiability: under
`IsConditionalMeanRegular` and `ExistsWeaklyConsistentTruncatedGMLE`, *every* sequence $\hat{G}(n)$
of truncated GMLEs satisfies $\lim_{n \to \infty} \eta_{\hat{G}(n)} = \eta_G$ almost surely. -/
theorem ae_tendsto_mixtureMean_of_existsWeaklyConsistentTruncatedGMLE {Ω Y Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [UniformSpace Y] [BorelSpace Y]
    [UniformSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Y} [μ.InnerRegularCompactLTTop]
    {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hf : Measurable f.uncurry)
    (hA : MeasurableSet A) {Y_obs : ℕ → Ω → Y} {G : ProbabilityMeasure Θ}
    (hindep : iIndepFun Y_obs P)
    (hlaw : ∀ i, HasLaw (Y_obs i) (truncatedMixtureMeasure μ f A G) P)
    (hAs2 : ExistsWeaklyConsistentTruncatedGMLE P μ f A Y_obs G)
    {Ghat : ℕ → Ω → ProbabilityMeasure Θ}
    (hGhat : ∀ᵐ ω ∂P, ∀ n, IsGMLE (truncatedDensity μ f A) (fun j : Fin n ↦ Y_obs j ω) (Ghat n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ mixtureMean η (Ghat n ω)) atTop (𝓝 (mixtureMean η G)) := by
  have hμA : 0 < μ A := (measure_pos_and_ae_mem_of_hasLaw_truncatedMixtureMeasure hA (hlaw 0)).1
  obtain ⟨G₀, hG₀⟩ := existsWeaklyConsistentTruncatedGMLE_iff.mp hAs2
  have hG₀_gmle : ∀ᵐ ω ∂P,
      ∀ n, IsGMLE (truncatedDensity μ f A) (fun j : Fin n ↦ Y_obs j ω) (G₀ n ω) := by
    filter_upwards [hG₀] with ω hω using hω.1
  filter_upwards [ae_tendsto_mixtureMean_sub_truncated hCond hf hA hindep hlaw hGhat hG₀_gmle,
    hG₀] with ω hω_diff hω₀
  simpa only [sub_add_cancel, zero_add] using hω_diff.add
    (tendsto_mixtureMean_of_tendsto_probabilityMeasure
      (hCond.continuous_eta hA hμA) (hCond.isBounded_range_eta hA hμA) hω₀.2)

/-- Responder-subsample truncated GMLE predicate for censored or missing-data samples: $G$ is a
truncated-model GMLE applied to the subsample $\{i : \iota \mid y_i \in A\}$ of responders. -/
def IsResponderTruncatedGMLE {ι Y Θ : Type*} [Fintype ι] [MeasurableSpace Y] [MeasurableSpace Θ]
    (μ : Measure Y) (f : Y → Θ → ℝ) (A : Set Y) (y : ι → Y) (G : ProbabilityMeasure Θ) : Prop := by
  classical exact IsGMLE (truncatedDensity μ f A) (fun j : {i : ι // y i ∈ A} ↦ y j.1) G

/-- Unfolding equation for `IsResponderTruncatedGMLE`. -/
lemma isResponderTruncatedGMLE_def {ι Y Θ : Type*} [Fintype ι] [MeasurableSpace Y]
    [MeasurableSpace Θ] (μ : Measure Y) (f : Y → Θ → ℝ) (A : Set Y) (y : ι → Y)
    (G : ProbabilityMeasure Θ) :
    IsResponderTruncatedGMLE μ f A y G =
      @IsGMLE {i : ι // y i ∈ A} Y Θ (by classical infer_instance) _
        (truncatedDensity μ f A) (fun j ↦ y j.1) G := by classical rfl

/-- Responder-subsample reduction for censored streams: along any i.i.d. stream `Y_obs` with
marginal law $Q$ assigning positive probability to every $\mu$-positive measurable subset of $A$
(with $0 < \mu(A)$), any two responder-subsample truncated GMLE sequences $G_1(n), G_2(n)$ satisfy
$\lim_{n \to \infty} (\eta_{G_1(n)} - \eta_{G_2(n)}) = 0$ almost surely. -/
theorem ae_tendsto_mixtureMean_sub_of_isResponderTruncatedGMLE {Ω Y Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [UniformSpace Y] [BorelSpace Y]
    [UniformSpace Θ] [MeasurableSpace Θ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Y} [μ.InnerRegularCompactLTTop] {Q : Measure Y}
    {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hf : Measurable f.uncurry)
    (hA : MeasurableSet A) (hμA : 0 < μ A)
    {Y_obs : ℕ → Ω → Y} (hindep : iIndepFun Y_obs P) (hlaw : ∀ i, HasLaw (Y_obs i) Q P)
    (hQA : ∀ Δ, MeasurableSet Δ → Δ ⊆ A → 0 < μ Δ → 0 < Q Δ)
    {G₁ G₂ : ℕ → Ω → ProbabilityMeasure Θ}
    (hG₁ : ∀ᵐ ω ∂P, ∀ n, IsResponderTruncatedGMLE μ f A (fun j : Fin n ↦ Y_obs j ω) (G₁ n ω))
    (hG₂ : ∀ᵐ ω ∂P, ∀ n, IsResponderTruncatedGMLE μ f A (fun j : Fin n ↦ Y_obs j ω) (G₂ n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ mixtureMean η (G₁ n ω) - mixtureMean η (G₂ n ω)) atTop (𝓝 0) := by
  classical
  choose l D hD_props hD_bound using fun m : ℕ ↦
    exists_cells_abs_mixtureMean_sub_lt hCond hf hA hμA
      (show (0 : ℝ) < ((m : ℝ) + 1)⁻¹ by positivity)
  filter_upwards [ae_eventually_hit_cell_seq hindep hlaw hQA l D hD_props, hG₁, hG₂] with
    ω hω_hit hω₁ hω₂
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt ε⁻¹
  have hεm_lt : ((m : ℝ) + 1)⁻¹ < ε := inv_lt_of_inv_lt₀ hε (hm.trans (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω_hit m)
  refine ⟨N, fun n hn ↦ ?_⟩
  let κ := {j : Fin n // Y_obs j ω ∈ A}
  let z : κ → Y := fun j ↦ Y_obs j.1 ω
  have hhit_resp : ∀ r : Fin (l m), ∃ k : κ, z k ∈ D m r := fun r ↦ by
    obtain ⟨j, hj⟩ := hN n hn r; exact ⟨⟨j, (hD_props m r).2.1 hj⟩, hj⟩
  have hgmle₁ : IsGMLE (truncatedDensity μ f A) z (G₁ n ω) := by
    simpa [isResponderTruncatedGMLE_def, κ, z] using hω₁ n
  have hgmle₂ : IsGMLE (truncatedDensity μ f A) z (G₂ n ω) := by
    simpa [isResponderTruncatedGMLE_def, κ, z] using hω₂ n
  have hlt := (hD_bound m z (fun j ↦ j.2) hhit_resp (G₁ n ω) (G₂ n ω) hgmle₁ hgmle₂).trans hεm_lt
  simpa only [Real.dist_eq, sub_zero] using hlt

/-- Strong consistency of responder-subsample truncated GMLEs on censored streams: if there exists
at least one responder-subsample truncated GMLE sequence $G_0(n)$ converging weakly almost surely to
$G$, then *every* responder-subsample truncated GMLE sequence $\hat{G}(n)$ satisfies
$\lim_{n \to \infty} \eta_{\hat{G}(n)} = \eta_G$ almost surely. -/
theorem ae_tendsto_mixtureMean_of_isResponderTruncatedGMLE {Ω Y Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [UniformSpace Y] [BorelSpace Y]
    [UniformSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Y} [μ.InnerRegularCompactLTTop]
    {Q : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hf : Measurable f.uncurry)
    (hA : MeasurableSet A) (hμA : 0 < μ A)
    {Y_obs : ℕ → Ω → Y} (hindep : iIndepFun Y_obs P) (hlaw : ∀ i, HasLaw (Y_obs i) Q P)
    (hQA : ∀ Δ, MeasurableSet Δ → Δ ⊆ A → 0 < μ Δ → 0 < Q Δ)
    {G : ProbabilityMeasure Θ}
    (hG₀ : ∃ G₀ : ℕ → Ω → ProbabilityMeasure Θ, ∀ᵐ ω ∂P,
      (∀ n, IsResponderTruncatedGMLE μ f A (fun j : Fin n ↦ Y_obs j ω) (G₀ n ω)) ∧
        Tendsto (fun n ↦ G₀ n ω) atTop (𝓝 G))
    {Ghat : ℕ → Ω → ProbabilityMeasure Θ}
    (hGhat : ∀ᵐ ω ∂P, ∀ n, IsResponderTruncatedGMLE μ f A (fun j : Fin n ↦ Y_obs j ω) (Ghat n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ mixtureMean η (Ghat n ω)) atTop (𝓝 (mixtureMean η G)) := by
  obtain ⟨G₀, hG₀_ae⟩ := hG₀
  have hG₀_gmle : ∀ᵐ ω ∂P,
      ∀ n, IsResponderTruncatedGMLE μ f A (fun j : Fin n ↦ Y_obs j ω) (G₀ n ω) := by
    filter_upwards [hG₀_ae] with ω hω using hω.1
  filter_upwards [ae_tendsto_mixtureMean_sub_of_isResponderTruncatedGMLE hCond hf hA hμA
    hindep hlaw hQA hGhat hG₀_gmle, hG₀_ae] with ω hω_diff hω₀
  simpa only [sub_add_cancel, zero_add] using hω_diff.add
    (tendsto_mixtureMean_of_tendsto_probabilityMeasure
      (hCond.continuous_eta hA hμA) (hCond.isBounded_range_eta hA hμA) hω₀.2)

/-- Untruncated-mixture-law specialization of
`ae_tendsto_mixtureMean_sub_of_isResponderTruncatedGMLE`: along an i.i.d. observation stream drawn
from `mixtureMeasure μ f G`, any two responder-subsample truncated GMLE sequences $G_1(n), G_2(n)$
satisfy $\lim_{n \to \infty} (\eta_{G_1(n)} - \eta_{G_2(n)}) = 0$ almost surely. -/
theorem ae_tendsto_mixtureMean_sub_of_isResponderTruncatedGMLE_mixture {Ω Y Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [UniformSpace Y] [BorelSpace Y]
    [UniformSpace Θ] [MeasurableSpace Θ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Y} [μ.InnerRegularCompactLTTop] {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hf : Measurable f.uncurry)
    (hA : MeasurableSet A) (hμA : 0 < μ A)
    {Y_obs : ℕ → Ω → Y} {G : ProbabilityMeasure Θ}
    (hindep : iIndepFun Y_obs P) (hlaw : ∀ i, HasLaw (Y_obs i) (mixtureMeasure μ f G) P)
    {G₁ G₂ : ℕ → Ω → ProbabilityMeasure Θ}
    (hG₁ : ∀ᵐ ω ∂P, ∀ n, IsResponderTruncatedGMLE μ f A (fun j : Fin n ↦ Y_obs j ω) (G₁ n ω))
    (hG₂ : ∀ᵐ ω ∂P, ∀ n, IsResponderTruncatedGMLE μ f A (fun j : Fin n ↦ Y_obs j ω) (G₂ n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ mixtureMean η (G₁ n ω) - mixtureMean η (G₂ n ω)) atTop (𝓝 0) :=
  ae_tendsto_mixtureMean_sub_of_isResponderTruncatedGMLE hCond hf hA hμA hindep hlaw
    (fun _ hΔ hΔA hμΔ ↦ mixtureMeasure_pos_of_measure_pos hCond hf G hΔ hΔA hμΔ) hG₁ hG₂

/-- Untruncated-mixture-law specialization of `ae_tendsto_mixtureMean_of_isResponderTruncatedGMLE`:
along an i.i.d. observation stream drawn from `mixtureMeasure μ f G`, if there exists at least one
responder-subsample truncated GMLE sequence $G_0(n)$ converging weakly almost surely to $G$, then
*every* responder-subsample truncated GMLE sequence $\hat{G}(n)$ satisfies
$\lim_{n \to \infty} \eta_{\hat{G}(n)} = \eta_G$ almost surely. -/
theorem ae_tendsto_mixtureMean_of_isResponderTruncatedGMLE_mixture {Ω Y Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [UniformSpace Y] [BorelSpace Y]
    [UniformSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Y} [μ.InnerRegularCompactLTTop]
    {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hf : Measurable f.uncurry)
    (hA : MeasurableSet A) (hμA : 0 < μ A)
    {Y_obs : ℕ → Ω → Y} {G : ProbabilityMeasure Θ}
    (hindep : iIndepFun Y_obs P) (hlaw : ∀ i, HasLaw (Y_obs i) (mixtureMeasure μ f G) P)
    (hG₀ : ∃ G₀ : ℕ → Ω → ProbabilityMeasure Θ, ∀ᵐ ω ∂P,
      (∀ n, IsResponderTruncatedGMLE μ f A (fun j : Fin n ↦ Y_obs j ω) (G₀ n ω)) ∧
        Tendsto (fun n ↦ G₀ n ω) atTop (𝓝 G))
    {Ghat : ℕ → Ω → ProbabilityMeasure Θ}
    (hGhat : ∀ᵐ ω ∂P, ∀ n, IsResponderTruncatedGMLE μ f A (fun j : Fin n ↦ Y_obs j ω) (Ghat n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ mixtureMean η (Ghat n ω)) atTop (𝓝 (mixtureMean η G)) :=
  ae_tendsto_mixtureMean_of_isResponderTruncatedGMLE hCond hf hA hμA hindep hlaw
    (fun _ hΔ hΔA hμΔ ↦ mixtureMeasure_pos_of_measure_pos hCond hf G hΔ hΔA hμΔ) hG₀ hGhat

end ConsistencyAndCensoredReduction

end Papers.arxiv_2511_15373
