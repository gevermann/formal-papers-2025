module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ridwan Olabiyi, Han Hu, and Ashif Iquebal, "Discovering Governing Equations in the Presence of
Uncertainty", arXiv:2507.09740 (v1), https://arxiv.org/abs/2507.09740. Original paper copyright
(c) 2025 Ridwan Olabiyi, Han Hu, and Ashif Iquebal, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_09740/README.md. -/

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Kolmogorov Consistency of Bootstrap Resampling and Push-Forward Posteriors

This module formalizes Section 2.4 ("Statistical Consistency under Bootstrapping", lines 449–536)
of Ridwan Olabiyi, Han Hu, and Ashif Iquebal, *"Discovering Governing Equations in the Presence of
Uncertainty"* (`arXiv:2507.09740v1`), covering the multivariate Kolmogorov distance on preordered
measurable spaces, Theorem 1 (consistency of matched block bootstrap resampling), Theorem 2
(push-forward data consistency of the stochastic inverse posterior), and their combined corollary.

## Main declarations

- `Papers.arxiv_2507_09740.kolmogorovMetric`: the uniform lower-orthant Kolmogorov
  distance $d_K(\mu, \nu) = \sup_{y \in E} |\mu((-\infty, y]) - \nu((-\infty, y])|$ on any
  preordered measurable space $E$, together with its pseudometric API and exact 1D specialization
  `Papers.arxiv_2507_09740.kolmogorovMetric_real_eq_kolmogorovSmirnovDist`.
- `Papers.arxiv_2507_09740.kolmogorovMetric_ge_of_measure_Iic_eq_zero`,
  `Papers.arxiv_2507_09740.not_tendsto_kolmogorovMetric_gaussianReal_of_supported`,
  `Papers.arxiv_2507_09740.exists_gaussian_mbb_kolmogorovMetric_not_tendsto_zero`:
  counterexample to the unguarded fixed-$n$ formulation of Theorem 1 under the paper's Gaussian
  observation noise model (Equation (4)).
- `Papers.arxiv_2507_09740.tendsto_kolmogorovMetric_empiricalBootstrap_ae`,
  `Papers.arxiv_2507_09740.tendsto_kolmogorovMetric_empiricalBootstrap_infinitePi_ae`,
  `Papers.arxiv_2507_09740.tendsto_kolmogorovMetric_of_bootstrap_and_empirical`:
  repaired Theorem 1 establishing 1D almost-sure Glivenko–Cantelli convergence of the $r$-replicate
  empirical bootstrap measure $\widehat{\mu}_{Y, r} \to \mu_{Y^*}$ as $r \to \infty$ on
  `Measure ℝ`, together with a general conditional triangle-inequality composition yielding
  $\widehat{\mu}_{\bm{Y}, k} \to \mu_{\bm{Y}}$.
- `Papers.arxiv_2507_09740.withDensity_preimage_eq_zero_of_preimage_eq_zero`,
  `Papers.arxiv_2507_09740.exists_posterior_pushforward_ne_obs_without_ac`:
  counterexample showing that Equation (12) of Theorem 2 fails without the predictability
  (absolute continuity) condition $\mu_{\mathcal{Y}} \ll \mu_{\Lambda}^{\mathrm{prior}} \circ
  \widehat{Q}^{-1}$.
- `Papers.arxiv_2507_09740.dataConsistentPosterior`,
  `Papers.arxiv_2507_09740.map_dataConsistentPosterior`,
  `Papers.arxiv_2507_09740.dataConsistentPosterior_preimage`,
  `Papers.arxiv_2507_09740.isProbabilityMeasure_dataConsistentPosterior`,
  `Papers.arxiv_2507_09740.klDiv_map_dataConsistentPosterior_eq_zero`:
  repaired Theorem 2A proving exact push-forward data consistency
  $\mu_{\Lambda}(\widehat{Q}^{-1}(A)) = \mu_{\mathcal{Y}}^{\widehat{Q}(\mu_{\Lambda})}(A) =
  \mu_{\mathcal{Y}}(A)$ and zero Kullback–Leibler divergence (Equation (5)) under absolute
  continuity.
- `Papers.arxiv_2507_09740.disintegratedPosterior`,
  `Papers.arxiv_2507_09740.disintegratedPosterior_preimage_eq`:
  repaired Theorem 2B proving the coarea / fiber-disintegrated integral identity matching
  Equations (11) and (12).
- `Papers.arxiv_2507_09740.tendsto_kolmogorovMetric_map_dataConsistentPosterior`:
  Section 2.4 combined consistency corollary showing that the push-forward of the posterior
  computed from consistent bootstrap data distributions converges in the Kolmogorov metric to the
  target data distribution.

## Source correspondence

- Section 2.4, Theorem 1 (lines 468–487, Kolmogorov metric and MBB consistency):
  `Papers.arxiv_2507_09740.kolmogorovMetric`,
  `Papers.arxiv_2507_09740.kolmogorovMetric_real_eq_kolmogorovSmirnovDist`,
  `Papers.arxiv_2507_09740.exists_gaussian_mbb_kolmogorovMetric_not_tendsto_zero`,
  `Papers.arxiv_2507_09740.tendsto_kolmogorovMetric_empiricalBootstrap_ae`,
  `Papers.arxiv_2507_09740.tendsto_kolmogorovMetric_empiricalBootstrap_infinitePi_ae`,
  `Papers.arxiv_2507_09740.tendsto_kolmogorovMetric_of_bootstrap_and_empirical`.
- Section 2.4, Theorem 2 (`\label{thm:push-forward_consistency}`, lines 494–533, Equations (11)
  and (12)):
  `Papers.arxiv_2507_09740.exists_posterior_pushforward_ne_obs_without_ac`,
  `Papers.arxiv_2507_09740.dataConsistentPosterior`,
  `Papers.arxiv_2507_09740.map_dataConsistentPosterior`,
  `Papers.arxiv_2507_09740.dataConsistentPosterior_preimage`,
  `Papers.arxiv_2507_09740.isProbabilityMeasure_dataConsistentPosterior`,
  `Papers.arxiv_2507_09740.klDiv_map_dataConsistentPosterior_eq_zero`,
  `Papers.arxiv_2507_09740.disintegratedPosterior`,
  `Papers.arxiv_2507_09740.disintegratedPosterior_preimage_eq`.
- Section 2.4, combined consistency remark (line 535):
  `Papers.arxiv_2507_09740.tendsto_kolmogorovMetric_map_dataConsistentPosterior`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2507_09740

/-! ### Multivariate Kolmogorov Uniform Distance on Preordered Measurable Spaces -/

section KolmogorovMetric

variable {E : Type*} [Preorder E] [MeasurableSpace E]

/-- The Kolmogorov uniform distance
$d_K(\mu, \nu) = \sup_{y \in E} |\mu((-\infty, y]) - \nu((-\infty, y])|$ between two measures
$\mu, \nu$ on a preordered measurable space $E$, generalizing the multivariate lower-orthant
Kolmogorov metric $\sup_{\bm{Y} \in \mathbb{R}^{p \times n}} |\mu((-\infty, \bm{Y}]) -
\nu((-\infty, \bm{Y}])|$ of Theorem 1 in `main.tex`
(lines 478–486). -/
def kolmogorovMetric (μ ν : Measure E) : ℝ :=
  sSup (Set.range fun y : E ↦ |μ.real (Set.Iic y) - ν.real (Set.Iic y)|)

/-- Unfolding identity for `kolmogorovMetric`. -/
lemma kolmogorovMetric_def (μ ν : Measure E) :
    kolmogorovMetric μ ν =
      sSup (Set.range fun y : E ↦ |μ.real (Set.Iic y) - ν.real (Set.Iic y)|) :=
  rfl

/-- For finite measures $\mu, \nu$ on a preordered measurable space $E$, the range of pointwise
lower-orthant discrepancies $|\mu((-\infty, y]) - \nu((-\infty, y])|$ is bounded above by
$\mu(E) + \nu(E)$. -/
theorem bddAbove_range_abs_measureReal_Iic_sub (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    BddAbove (Set.range fun y : E ↦ |μ.real (Set.Iic y) - ν.real (Set.Iic y)|) := by
  refine ⟨μ.real Set.univ + ν.real Set.univ, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hμ : μ.real (Set.Iic y) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
  have hν : ν.real (Set.Iic y) ≤ ν.real Set.univ := measureReal_mono (Set.subset_univ _)
  have hμ0 : 0 ≤ μ.real (Set.Iic y) := measureReal_nonneg
  have hν0 : 0 ≤ ν.real (Set.Iic y) := measureReal_nonneg
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Pointwise lower-orthant discrepancy bound: for finite measures $\mu, \nu$ on $E$ and any
threshold $y \in E$, $|\mu((-\infty, y]) - \nu((-\infty, y])| \le d_K(\mu, \nu)$. -/
theorem abs_measureReal_Iic_sub_le_kolmogorovMetric (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (y : E) :
    |μ.real (Set.Iic y) - ν.real (Set.Iic y)| ≤ kolmogorovMetric μ ν :=
  le_csSup (bddAbove_range_abs_measureReal_Iic_sub μ ν) ⟨y, rfl⟩

/-- Least-upper-bound characterization of `kolmogorovMetric` on a nonempty preordered measurable
space $E$: for finite measures $\mu, \nu$, $d_K(\mu, \nu) \le c$ if and only if
$|\mu((-\infty, y]) - \nu((-\infty, y])| \le c$ for every $y \in E$. -/
theorem kolmogorovMetric_le_iff [Nonempty E] {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ} :
    kolmogorovMetric μ ν ≤ c ↔ ∀ y : E, |μ.real (Set.Iic y) - ν.real (Set.Iic y)| ≤ c := by
  constructor
  · intro h y
    exact (abs_measureReal_Iic_sub_le_kolmogorovMetric μ ν y).trans h
  · intro h
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    exact h y

/-- Nonnegativity of the Kolmogorov distance $d_K(\mu, \nu) \ge 0$. -/
theorem kolmogorovMetric_nonneg (μ ν : Measure E) :
    0 ≤ kolmogorovMetric μ ν := by
  rw [kolmogorovMetric_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨y, rfl⟩
  exact abs_nonneg _

/-- Reflexivity of the Kolmogorov distance: $d_K(\mu, \mu) = 0$. -/
@[simp, grind =]
theorem kolmogorovMetric_self [Nonempty E] (μ : Measure E) :
    kolmogorovMetric μ μ = 0 := by
  simp [kolmogorovMetric_def]

/-- Symmetry of the Kolmogorov distance: $d_K(\mu, \nu) = d_K(\nu, \mu)$. -/
theorem kolmogorovMetric_comm (μ ν : Measure E) :
    kolmogorovMetric μ ν = kolmogorovMetric ν μ := by
  simp_rw [kolmogorovMetric_def, abs_sub_comm]

/-- Triangle inequality for the Kolmogorov distance across finite measures $\mu, \nu, \rho$ on a
nonempty preordered measurable space $E$:
$d_K(\mu, \rho) \le d_K(\mu, \nu) + d_K(\nu, \rho)$. -/
theorem kolmogorovMetric_triangle [Nonempty E] (μ ν ρ : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    kolmogorovMetric μ ρ ≤ kolmogorovMetric μ ν + kolmogorovMetric ν ρ := by
  rw [kolmogorovMetric_le_iff]
  intro y
  calc
    |μ.real (Set.Iic y) - ρ.real (Set.Iic y)|
      ≤ |μ.real (Set.Iic y) - ν.real (Set.Iic y)| +
          |ν.real (Set.Iic y) - ρ.real (Set.Iic y)| := abs_sub_le _ _ _
    _ ≤ kolmogorovMetric μ ν + kolmogorovMetric ν ρ :=
      add_le_add (abs_measureReal_Iic_sub_le_kolmogorovMetric μ ν y)
        (abs_measureReal_Iic_sub_le_kolmogorovMetric ν ρ y)

/-- Unit upper bound for probability measures: $d_K(\mu, \nu) \le 1$ for any probability measures
$\mu, \nu$ on a nonempty preordered measurable space $E$. -/
theorem kolmogorovMetric_le_one [Nonempty E] (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    kolmogorovMetric μ ν ≤ 1 := by
  rw [kolmogorovMetric_le_iff]
  intro y
  have hμ1 : μ.real (Set.Iic y) ≤ 1 := measureReal_le_one
  have hν1 : ν.real (Set.Iic y) ≤ 1 := measureReal_le_one
  have hμ0 : 0 ≤ μ.real (Set.Iic y) := measureReal_nonneg
  have hν0 : 0 ≤ ν.real (Set.Iic y) := measureReal_nonneg
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- On Borel probability measures on $\mathbb{R}$, the general lower-orthant Kolmogorov distance
`kolmogorovMetric` coincides with `ProbabilityTheory.kolmogorovSmirnovDist`. -/
@[simp, grind =]
theorem kolmogorovMetric_real_eq_kolmogorovSmirnovDist (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    kolmogorovMetric μ ν = ProbabilityTheory.kolmogorovSmirnovDist μ ν := by
  simp_rw [kolmogorovMetric_def, ProbabilityTheory.kolmogorovSmirnovDist_def,
    ProbabilityTheory.cdf_eq_real]

end KolmogorovMetric

/-! ### Theorem 1: Matched Block Bootstrap Discrepancy Counterexample and Repaired Consistency -/

section BootstrapConsistency

/-- Lower bound on `kolmogorovMetric` at a null lower orthant: if $\nu((-\infty, y_0]) = 0$, then
$d_K(\mu, \nu) \ge \mu((-\infty, y_0])$. -/
theorem kolmogorovMetric_ge_of_measure_Iic_eq_zero {E : Type*} [Preorder E] [MeasurableSpace E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {y₀ : E}
    (hν : ν (Set.Iic y₀) = 0) :
    μ.real (Set.Iic y₀) ≤ kolmogorovMetric μ ν := by
  have hle := abs_measureReal_Iic_sub_le_kolmogorovMetric μ ν y₀
  have hν_real : ν.real (Set.Iic y₀) = 0 := by simp [Measure.real, hν]
  rw [hν_real, sub_zero, abs_of_nonneg measureReal_nonneg] at hle
  exact hle

/-- Every non-degenerate real Gaussian distribution $\mathcal{N}(m, v)$ ($v \ne 0$) assigns strictly
positive probability to every lower half-line $(-\infty, x]$. -/
theorem gaussianReal_measureReal_Iic_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    0 < (ProbabilityTheory.gaussianReal m v).real (Set.Iic x) := by
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  refine ⟨?_, measure_lt_top (ProbabilityTheory.gaussianReal m v) (Set.Iic x)⟩
  rw [pos_iff_ne_zero]
  intro hzero
  have hvol : volume (Set.Iic x) = 0 :=
    ProbabilityTheory.gaussianReal_absolutelyContinuous' m hv hzero
  have hIoo : volume (Set.Ioo (x - 1) x) = 0 :=
    measure_mono_null (fun z hz ↦ hz.2.le) hvol
  rw [Real.volume_Ioo] at hIoo
  norm_num at hIoo

/-- If a measure $\nu$ on $\mathbb{R}$ is supported on a nonempty finite set $S \subset \mathbb{R}$
in the sense that $\nu(S^c) = 0$, then $\nu((-\infty, \min S - 1]) = 0$. -/
theorem measure_Iic_min_sub_one_eq_zero_of_compl_eq_zero {S : Finset ℝ} (hS : S.Nonempty)
    {ν : Measure ℝ} (hsupp : ν ((S : Set ℝ)ᶜ) = 0) :
    ν (Set.Iic (S.min' hS - 1)) = 0 := by
  refine measure_mono_null (fun y hy ↦ ?_) hsupp
  rw [Set.mem_compl_iff, Finset.mem_coe]
  intro hyS
  have hmin : S.min' hS ≤ y := S.min'_le y hyS
  have hy_le : y ≤ S.min' hS - 1 := hy
  linarith

/-- For any non-degenerate Gaussian observation distribution $\mu_Y = \mathcal{N}(m, v)$ ($v \ne 0$,
satisfying Equation (4) with finite variance $v$), any nonempty finite set $S \subset \mathbb{R}$
containing the block-resampled values of a fixed observed trajectory of finite length $n$, and any
sequence of bootstrap measures $\nu_r$ vanishing on $(-\infty, \min S - 1]$, the Kolmogorov
distance $d_K(\mu_Y, \nu_r)$ is bounded below by $\mu_Y((-\infty, \min S - 1]) > 0$ for all $r$
and therefore cannot converge to $0$ as $r \to \infty$. -/
theorem not_tendsto_kolmogorovMetric_gaussianReal_of_supported
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {S : Finset ℝ} (hS : S.Nonempty)
    (ν : ℕ → Measure ℝ) [∀ r, IsFiniteMeasure (ν r)]
    (hν : ∀ r, ν r (Set.Iic (S.min' hS - 1)) = 0) :
    (∀ r, (ProbabilityTheory.gaussianReal m v).real (Set.Iic (S.min' hS - 1)) ≤
        kolmogorovMetric (ProbabilityTheory.gaussianReal m v) (ν r)) ∧
      ¬ Tendsto (fun r ↦ kolmogorovMetric (ProbabilityTheory.gaussianReal m v) (ν r))
        atTop (𝓝 0) := by
  have hpos : 0 < (ProbabilityTheory.gaussianReal m v).real (Set.Iic (S.min' hS - 1)) :=
    gaussianReal_measureReal_Iic_pos m hv (S.min' hS - 1)
  have hle : ∀ r, (ProbabilityTheory.gaussianReal m v).real (Set.Iic (S.min' hS - 1)) ≤
      kolmogorovMetric (ProbabilityTheory.gaussianReal m v) (ν r) :=
    fun r ↦ kolmogorovMetric_ge_of_measure_Iic_eq_zero
      (ProbabilityTheory.gaussianReal m v) (ν r) (hν r)
  refine ⟨hle, fun hlim ↦ ?_⟩
  exact not_lt_of_ge (ge_of_tendsto' hlim hle) hpos

/-- **Counterexample to the unguarded fixed-$n$ statement of Theorem 1**
(`main.tex`, lines 468–487): under the paper's Gaussian observation
distribution $\mu_Y = \mathcal{N}(0, 1)$ (which has finite variance $\mathrm{Var}(\mu_Y) = 1$) and
for any fixed finite set $S$ of block-resampled values from a fixed observed trajectory of finite
length $n$, every sequence of bootstrap probability measures $\nu_r$ supported on $S$ (covering
both the $r$-independent single-replicate law $\mu_{Y^*}$ and the $r$-sample empirical bootstrap
distribution $\widehat{\mu}_{Y, r}$) satisfies
$d_K(\mu_Y, \nu_r) \ge \mu_Y((-\infty, \min S - 1]) > 0$ for all $r$ and thus fails to converge to
$0$ as $r \to \infty$. -/
theorem exists_gaussian_mbb_kolmogorovMetric_not_tendsto_zero :
    ∃ (μ_Y : Measure ℝ) (S : Finset ℝ) (hS : S.Nonempty),
      IsProbabilityMeasure μ_Y ∧
      Var[id; μ_Y] = 1 ∧
      0 < μ_Y.real (Set.Iic (S.min' hS - 1)) ∧
      ∀ (ν : ℕ → Measure ℝ) [∀ r, IsFiniteMeasure (ν r)],
        (∀ r, ν r ((S : Set ℝ)ᶜ) = 0) →
        (∀ r, μ_Y.real (Set.Iic (S.min' hS - 1)) ≤ kolmogorovMetric μ_Y (ν r)) ∧
          ¬ Tendsto (fun r ↦ kolmogorovMetric μ_Y (ν r)) atTop (𝓝 0) := by
  refine ⟨ProbabilityTheory.gaussianReal 0 1, {0}, Finset.singleton_nonempty 0,
    inferInstance, ?_, gaussianReal_measureReal_Iic_pos 0 one_ne_zero _, ?_⟩
  · simp
  · intro ν _ hsupp
    exact not_tendsto_kolmogorovMetric_gaussianReal_of_supported 0 one_ne_zero
      (Finset.singleton_nonempty 0) ν
      (fun r ↦ measure_Iic_min_sub_one_eq_zero_of_compl_eq_zero _ (hsupp r))

/-- **Repaired Theorem 1A (Empirical Bootstrap Glivenko–Cantelli Consistency as $r \to \infty$)**:
Given a bootstrap replicate probability distribution $\mu_{Y^*}$ on $\mathbb{R}$ and conditionally
pairwise independent bootstrap replicates $Y'_0, Y'_1, \dots \sim \mu_{Y^*}$ on a probability space
$(\Omega, \mu)$, the $(r + 1)$-sample empirical bootstrap distribution
$\widehat{\mu}_{Y, r}(\omega) = \mathrm{empiricalMeasure}(Y'(\omega), r)$ converges almost surely
in the Kolmogorov metric $d_K$ to the bootstrap replicate distribution $\mu_{Y^*}$ as
$r \to \infty$. -/
theorem tendsto_kolmogorovMetric_empiricalBootstrap_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ_Y_star : Measure ℝ}
    [IsProbabilityMeasure μ_Y_star] {Y_boot : ℕ → Ω → ℝ}
    (hY_meas : ∀ i, Measurable (Y_boot i))
    (hY_law : ∀ i, μ.map (Y_boot i) = μ_Y_star)
    (hY_indep : Pairwise fun i j ↦ ProbabilityTheory.IndepFun (Y_boot i) (Y_boot j) μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun r : ℕ ↦ kolmogorovMetric
        (TauCeti.Probability.empiricalMeasure (fun i ↦ Y_boot i ω) r : Measure ℝ) μ_Y_star)
      atTop (𝓝 0) := by
  simp_rw [kolmogorovMetric_real_eq_kolmogorovSmirnovDist]
  exact ProbabilityTheory.tendsto_kolmogorovSmirnovDist_empiricalMeasure_ae
    hY_meas hY_law hY_indep

/-- **Canonical Countable-Product Specialization of Repaired Theorem 1A**: for any bootstrap
replicate probability distribution $\mu_{Y^*}$ on $\mathbb{R}$, the empirical bootstrap measure
$\widehat{\mu}_{Y, r}(y)$ converges in the Kolmogorov metric $d_K$ to $\mu_{Y^*}$ as
$r \to \infty$ for $\mu_{Y^*}^{\otimes \mathbb{N}}$-almost every sequence of bootstrap draws
$y \in \mathbb{R}^{\mathbb{N}}$. -/
theorem tendsto_kolmogorovMetric_empiricalBootstrap_infinitePi_ae
    (μ_Y_star : Measure ℝ) [IsProbabilityMeasure μ_Y_star] :
    ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ ↦ μ_Y_star), Tendsto
      (fun r : ℕ ↦ kolmogorovMetric
        (TauCeti.Probability.empiricalMeasure y r : Measure ℝ) μ_Y_star)
      atTop (𝓝 0) := by
  simp_rw [kolmogorovMetric_real_eq_kolmogorovSmirnovDist]
  exact ProbabilityTheory.tendsto_kolmogorovSmirnovDist_infinitePi_ae μ_Y_star

/-- **Repaired Theorem 1B (Joint Asymptotic MBB Consistency via Kolmogorov Triangle Inequality)**:
On any nonempty preordered measurable space $E$ (including the multivariate trajectory space
$\mathbb{R}^{p \times n}$), if the conditional block-bootstrap distributions $\mu_{\bm{Y}^*, k}$
converge in the Kolmogorov metric to the true data distribution $\mu_{\bm{Y}}$ as the sample length
and block schedule grow ($d_K(\mu_{\bm{Y}}, \mu_{\bm{Y}^*, k}) \to 0$) and the empirical bootstrap
approximation error vanishes ($d_K(\mu_{\bm{Y}^*, k}, \widehat{\mu}_{\bm{Y}, k}) \to 0$), then the
empirical bootstrap distribution converges in the Kolmogorov metric to the true data distribution:
$d_K(\mu_{\bm{Y}}, \widehat{\mu}_{\bm{Y}, k}) \to 0$. -/
theorem tendsto_kolmogorovMetric_of_bootstrap_and_empirical
    {E : Type*} [Preorder E] [MeasurableSpace E] [Nonempty E]
    (μ_Y : Measure E) [IsFiniteMeasure μ_Y]
    (μ_star μ_hat : ℕ → Measure E)
    [∀ k, IsFiniteMeasure (μ_star k)] [∀ k, IsFiniteMeasure (μ_hat k)]
    (h_boot : Tendsto (fun k ↦ kolmogorovMetric μ_Y (μ_star k)) atTop (𝓝 0))
    (h_emp : Tendsto (fun k ↦ kolmogorovMetric (μ_star k) (μ_hat k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ kolmogorovMetric μ_Y (μ_hat k)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun k ↦ kolmogorovMetric μ_Y (μ_star k) +
      kolmogorovMetric (μ_star k) (μ_hat k)) atTop (𝓝 0) := by
    simpa using h_boot.add h_emp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun k ↦ kolmogorovMetric_nonneg μ_Y (μ_hat k))
    (fun k ↦ kolmogorovMetric_triangle μ_Y (μ_star k) (μ_hat k))

end BootstrapConsistency

/-! ### Theorem 2: Push-Forward Consistency of the Stochastic Inverse Posterior -/

section PushForwardConsistency

/-- Any density-reweighted posterior measure $\mu_{\mathrm{prior}}.\mathrm{withDensity}\;w$ assigns
zero measure to every preimage $Q^{-1}(A)$ of zero prior measure, regardless of the reweighting
density $w$. -/
theorem withDensity_preimage_eq_zero_of_preimage_eq_zero
    {Λ Y : Type*} [MeasurableSpace Λ] (Q : Λ → Y) (μ_prior : Measure Λ)
    (w : Λ → ℝ≥0∞) {A : Set Y} (hzero : μ_prior (Q ⁻¹' A) = 0) :
    (μ_prior.withDensity w) (Q ⁻¹' A) = 0 :=
  withDensity_absolutelyContinuous μ_prior w hzero

/-- **Counterexample to Theorem 2 without the Predictability / Absolute Continuity Hypothesis**
(`main.tex`, lines 494–533, Equation (12)): there exist Gaussian
prior and observed data probability measures $\mu_{\mathrm{prior}} = \mu_{\mathcal{Y}} =
\mathcal{N}(0, 1)$ on $\mathbb{R}$, a measurable forward map $\widehat{Q} : \mathbb{R} \to
\mathbb{R}$, and a measurable event $A \subseteq \mathbb{R}$ with $\mu_{\mathcal{Y}}(A) > 0$ such
that $\mu_{\mathcal{Y}}$ is not absolutely continuous with respect to
$\mu_{\mathrm{prior}} \circ \widehat{Q}^{-1}$, and for *every* density weight
$w : \mathbb{R} \to \mathbb{R}_{\ge 0}^\infty$ (including the Equation (6) / Equation (11)
likelihood ratio), the posterior measure
$\mu_\Lambda = \mu_{\mathrm{prior}}.\mathrm{withDensity}\;w$ satisfies
$\mu_\Lambda(\widehat{Q}^{-1}(A)) = (\mu_\Lambda \circ \widehat{Q}^{-1})(A) = 0 \ne
\mu_{\mathcal{Y}}(A)$. -/
theorem exists_posterior_pushforward_ne_obs_without_ac :
    ∃ (μ_prior μ_Y : Measure ℝ) (Q : ℝ → ℝ) (A : Set ℝ),
      IsProbabilityMeasure μ_prior ∧
      IsProbabilityMeasure μ_Y ∧
      Measurable Q ∧
      MeasurableSet A ∧
      0 < μ_Y A ∧
      ∀ w : ℝ → ℝ≥0∞,
        (μ_prior.withDensity w) (Q ⁻¹' A) = 0 ∧
        ((μ_prior.withDensity w).map Q) A = 0 ∧
        (μ_prior.withDensity w) (Q ⁻¹' A) ≠ μ_Y A := by
  refine ⟨ProbabilityTheory.gaussianReal 0 1, ProbabilityTheory.gaussianReal 0 1,
    fun _ ↦ 0, Set.Iic (-1), inferInstance, inferInstance, measurable_const, measurableSet_Iic,
    ?_, ?_⟩
  · have hpos := gaussianReal_measureReal_Iic_pos 0 one_ne_zero (-1)
    rw [measureReal_def, ENNReal.toReal_pos_iff] at hpos
    exact hpos.1
  · intro w
    have hpre : (fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' Set.Iic (-1 : ℝ) = ∅ := by
      ext x
      simp
    have h1 : (ProbabilityTheory.gaussianReal 0 1 |>.withDensity w)
        ((fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' Set.Iic (-1 : ℝ)) = 0 := by
      rw [hpre, measure_empty]
    have h2 : ((ProbabilityTheory.gaussianReal 0 1 |>.withDensity w).map
        (fun _ : ℝ ↦ (0 : ℝ))) (Set.Iic (-1 : ℝ)) = 0 := by
      rw [Measure.map_apply measurable_const measurableSet_Iic, h1]
    have hpos := gaussianReal_measureReal_Iic_pos 0 one_ne_zero (-1)
    rw [measureReal_def, ENNReal.toReal_pos_iff] at hpos
    exact ⟨h1, h2, by rw [h1]; exact hpos.1.ne⟩

/-- The canonical data-consistent posterior measure on the parameter space $\Lambda$ for the
stochastic inverse problem (Section 2.1 Equation (6) and Theorem 2 Equations (11)–(12) of
`main.tex`), obtained by reweighting the prior measure
$\mu_{\mathrm{prior}}$ by the Radon–Nikodym derivative of the observed data distribution
$\mu_{\mathcal{Y}}$ with respect to the prior push-forward measure
$\mu_{\mathrm{prior}} \circ Q^{-1}$ evaluated along the forward map $Q : \Lambda \to Y$. -/
def dataConsistentPosterior {Λ Y : Type*} [MeasurableSpace Λ] [MeasurableSpace Y]
    (Q : Λ → Y) (μ_prior : Measure Λ) (μ_Y : Measure Y) : Measure Λ :=
  μ_prior.withDensity (fun θ ↦ μ_Y.rnDeriv (μ_prior.map Q) (Q θ))

/-- Unfolding identity for `dataConsistentPosterior`. -/
lemma dataConsistentPosterior_def {Λ Y : Type*} [MeasurableSpace Λ] [MeasurableSpace Y]
    (Q : Λ → Y) (μ_prior : Measure Λ) (μ_Y : Measure Y) :
    dataConsistentPosterior Q μ_prior μ_Y =
      μ_prior.withDensity (fun θ ↦ μ_Y.rnDeriv (μ_prior.map Q) (Q θ)) :=
  rfl

/-- **Repaired Theorem 2A (Push-Forward Measure Identity)**: under the predictability (absolute
continuity) condition $\mu_{\mathcal{Y}} \ll \mu_{\mathrm{prior}} \circ Q^{-1}$ for a measurable
forward model $Q : \Lambda \to Y$, pushing forward `dataConsistentPosterior Q μ_prior μ_Y` along
$Q$ recovers the observed data distribution $\mu_{\mathcal{Y}}$ exactly:
$(\mu_\Lambda^{\mathrm{post}} \circ Q^{-1}) = \mu_{\mathcal{Y}}$. -/
@[simp, grind =]
theorem map_dataConsistentPosterior {Λ Y : Type*} [MeasurableSpace Λ] [MeasurableSpace Y]
    {Q : Λ → Y} (hQ : Measurable Q) (μ_prior : Measure Λ) (μ_Y : Measure Y)
    [μ_Y.HaveLebesgueDecomposition (μ_prior.map Q)] (hac : μ_Y ≪ μ_prior.map Q) :
    (dataConsistentPosterior Q μ_prior μ_Y).map Q = μ_Y := by
  ext A hA
  rw [Measure.map_apply hQ hA, dataConsistentPosterior_def, withDensity_apply _ (hQ hA),
    ← setLIntegral_map hA (Measure.measurable_rnDeriv μ_Y (μ_prior.map Q)) hQ,
    ← withDensity_apply _ hA, Measure.withDensity_rnDeriv_eq μ_Y (μ_prior.map Q) hac]

/-- **Repaired Theorem 2A (Equation (12) Setwise Preimage & Push-Forward Consistency)**: under
$\mu_{\mathcal{Y}} \ll \mu_{\mathrm{prior}} \circ Q^{-1}$ for a measurable forward map
$Q : \Lambda \to Y$, every measurable event $A \subseteq Y$ satisfies the two-step Equation (12)
identity
$\mu_\Lambda(Q^{-1}(A)) = \mu_{\mathcal{Y}}^{Q(\mu_\Lambda)}(A) = \mu_{\mathcal{Y}}(A)$. -/
theorem dataConsistentPosterior_preimage {Λ Y : Type*} [MeasurableSpace Λ] [MeasurableSpace Y]
    {Q : Λ → Y} (hQ : Measurable Q) (μ_prior : Measure Λ) (μ_Y : Measure Y)
    [μ_Y.HaveLebesgueDecomposition (μ_prior.map Q)] (hac : μ_Y ≪ μ_prior.map Q)
    {A : Set Y} (hA : MeasurableSet A) :
    dataConsistentPosterior Q μ_prior μ_Y (Q ⁻¹' A) =
        ((dataConsistentPosterior Q μ_prior μ_Y).map Q) A ∧
      dataConsistentPosterior Q μ_prior μ_Y (Q ⁻¹' A) = μ_Y A := by
  have hmap : dataConsistentPosterior Q μ_prior μ_Y (Q ⁻¹' A) =
      ((dataConsistentPosterior Q μ_prior μ_Y).map Q) A :=
    (Measure.map_apply hQ hA).symm
  refine ⟨hmap, ?_⟩
  rw [hmap, map_dataConsistentPosterior hQ μ_prior μ_Y hac]

/-- If the observed data distribution $\mu_{\mathcal{Y}}$ is a probability measure and
$\mu_{\mathcal{Y}} \ll \mu_{\mathrm{prior}} \circ Q^{-1}$, then the data-consistent posterior
`dataConsistentPosterior Q μ_prior μ_Y` is a probability measure on $\Lambda$. -/
theorem isProbabilityMeasure_dataConsistentPosterior
    {Λ Y : Type*} [MeasurableSpace Λ] [MeasurableSpace Y]
    {Q : Λ → Y} (hQ : Measurable Q) (μ_prior : Measure Λ) (μ_Y : Measure Y)
    [IsProbabilityMeasure μ_Y] [μ_Y.HaveLebesgueDecomposition (μ_prior.map Q)]
    (hac : μ_Y ≪ μ_prior.map Q) :
    IsProbabilityMeasure (dataConsistentPosterior Q μ_prior μ_Y) :=
  ⟨by
    have huniv : (Set.univ : Set Λ) = Q ⁻¹' (Set.univ : Set Y) := rfl
    rw [huniv, (dataConsistentPosterior_preimage hQ μ_prior μ_Y hac MeasurableSet.univ).2,
      measure_univ]⟩

/-- **Variational Optimality for the Equation (5) Kullback–Leibler Objective**: under
$\mu_{\mathcal{Y}} \ll \mu_{\mathrm{prior}} \circ Q^{-1}$ with $\sigma$-finite $\mu_{\mathcal{Y}}$,
the push-forward of `dataConsistentPosterior Q μ_prior μ_Y` achieves the global minimum value $0$
of the Kullback–Leibler divergence $D_{\mathrm{KL}}(\mu_{\widehat{Y}} \parallel \mu_Y)$ in
Equation (5) of `main.tex` (lines 223–226). -/
theorem klDiv_map_dataConsistentPosterior_eq_zero
    {Λ Y : Type*} [MeasurableSpace Λ] [MeasurableSpace Y]
    {Q : Λ → Y} (hQ : Measurable Q) (μ_prior : Measure Λ) (μ_Y : Measure Y)
    [SigmaFinite μ_Y] [μ_Y.HaveLebesgueDecomposition (μ_prior.map Q)]
    (hac : μ_Y ≪ μ_prior.map Q) :
    InformationTheory.klDiv ((dataConsistentPosterior Q μ_prior μ_Y).map Q) μ_Y = 0 := by
  rw [map_dataConsistentPosterior hQ μ_prior μ_Y hac, InformationTheory.klDiv_self]

/-- The disintegrated (coarea / fiber-integral) posterior functional from Equation (11) of
Theorem 2 (`main.tex`, lines 499–507), with the inner fiber domain
repaired from $A \cap Q^{-1}(q)$ to $E \cap Q^{-1}(\{q\})$ for measurable parameter events
$E \subseteq \Lambda$:
$$\mu_{\Lambda}^{\mathrm{dis}}(E) = \int_Y \left(\int_{E \cap Q^{-1}(\{q\})} \pi_\Lambda(\theta)\,
  \frac{\pi_{\mathcal{Y}}(Q(\theta))}{\int_\Lambda \pi_\Lambda(\theta')\,
  d\tilde{\mu}_{\Lambda, q}(\theta')}\,d\tilde{\mu}_{\Lambda, q}(\theta)\right)
  d\tilde{\mu}_{\mathcal{Y}}(q).$$ -/
def disintegratedPosterior {Λ Y : Type*} [MeasurableSpace Λ] [MeasurableSpace Y]
    (Q : Λ → Y) (μ_ref_Y : Measure Y) (μ_fiber : Y → Measure Λ)
    (π_Λ : Λ → ℝ≥0∞) (π_Y : Y → ℝ≥0∞) (E : Set Λ) : ℝ≥0∞ :=
  ∫⁻ q, (∫⁻ θ in E ∩ Q ⁻¹' {q},
    π_Λ θ * (π_Y (Q θ) / (∫⁻ θ', π_Λ θ' ∂(μ_fiber q))) ∂(μ_fiber q)) ∂μ_ref_Y

/-- Unfolding identity for `disintegratedPosterior`. -/
lemma disintegratedPosterior_def {Λ Y : Type*} [MeasurableSpace Λ] [MeasurableSpace Y]
    (Q : Λ → Y) (μ_ref_Y : Measure Y) (μ_fiber : Y → Measure Λ)
    (π_Λ : Λ → ℝ≥0∞) (π_Y : Y → ℝ≥0∞) (E : Set Λ) :
    disintegratedPosterior Q μ_ref_Y μ_fiber π_Λ π_Y E =
      ∫⁻ q, (∫⁻ θ in E ∩ Q ⁻¹' {q},
        π_Λ θ * (π_Y (Q θ) / (∫⁻ θ', π_Λ θ' ∂(μ_fiber q))) ∂(μ_fiber q)) ∂μ_ref_Y :=
  rfl

/-- **Repaired Theorem 2B (Disintegrated / Coarea Fiber-Integral Push-Forward Consistency,
Equations (11)–(12))**: if each fiber measure $\tilde{\mu}_{\Lambda, q}$ is concentrated on the
fiber $Q^{-1}(\{q\})$ for $q \in A$ and the prior push-forward fiber density
$\pi_Q(q) = \int_\Lambda \pi_\Lambda(\theta')\,d\tilde{\mu}_{\Lambda, q}(\theta')$ lies in
$(0, \infty)$ whenever $\pi_{\mathcal{Y}}(q) \ne 0$ on $A$, then the disintegrated posterior
measure of the preimage $E = Q^{-1}(A)$ equals the observed data measure
$\int_A \pi_{\mathcal{Y}}(q)\,d\tilde{\mu}_{\mathcal{Y}}(q)$. -/
theorem disintegratedPosterior_preimage_eq
    {Λ Y : Type*} [MeasurableSpace Λ] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {Q : Λ → Y} (hQ : Measurable Q) (μ_ref_Y : Measure Y) (μ_fiber : Y → Measure Λ)
    {π_Λ : Λ → ℝ≥0∞} (hπ_Λ : Measurable π_Λ) (π_Y : Y → ℝ≥0∞)
    {A : Set Y} (hA : MeasurableSet A)
    (hfiber : ∀ q ∈ A, μ_fiber q ((Q ⁻¹' {q})ᶜ) = 0)
    (hpred : ∀ q ∈ A, π_Y q ≠ 0 →
      (∫⁻ θ', π_Λ θ' ∂(μ_fiber q)) ≠ 0 ∧ (∫⁻ θ', π_Λ θ' ∂(μ_fiber q)) ≠ ⊤) :
    disintegratedPosterior Q μ_ref_Y μ_fiber π_Λ π_Y (Q ⁻¹' A) =
      ∫⁻ q in A, π_Y q ∂μ_ref_Y := by
  rw [disintegratedPosterior_def, ← lintegral_indicator hA]
  congr 1 with q
  by_cases hq : q ∈ A
  · rw [Set.indicator_of_mem hq]
    have hinter : Q ⁻¹' A ∩ Q ⁻¹' {q} = Q ⁻¹' {q} :=
      Set.inter_eq_right.mpr fun θ hθ ↦ by
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hθ
        simpa [Set.mem_preimage, hθ] using hq
    rw [hinter]
    have hcongr : ∫⁻ θ in Q ⁻¹' {q},
        π_Λ θ * (π_Y (Q θ) / (∫⁻ θ', π_Λ θ' ∂(μ_fiber q))) ∂(μ_fiber q) =
      ∫⁻ θ in Q ⁻¹' {q},
        π_Λ θ * (π_Y q / (∫⁻ θ', π_Λ θ' ∂(μ_fiber q))) ∂(μ_fiber q) :=
      setLIntegral_congr_fun (hQ (measurableSet_singleton q)) fun θ hθ ↦ by
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hθ
        rw [hθ]
    rw [hcongr]
    have hrest : (μ_fiber q).restrict (Q ⁻¹' {q}) = μ_fiber q :=
      Measure.restrict_eq_self_of_ae_mem (hfiber q hq)
    rw [hrest, lintegral_mul_const _ hπ_Λ]
    by_cases hπq : π_Y q = 0
    · simp [hπq]
    · exact ENNReal.mul_div_cancel (hpred q hq hπq).1 (hpred q hq hπq).2
  · rw [Set.indicator_of_notMem hq]
    have hinter : Q ⁻¹' A ∩ Q ⁻¹' {q} = ∅ := by
      ext θ
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro hθA rfl
      exact hq hθA
    simp [hinter]

/-- **Section 2.4 Combined Bootstrap and Push-Forward Consistency Corollary**
(`main.tex`, line 535): if a sequence of bootstrapped data
distributions $\widehat{\mu}_{\bm{Y}, r}$ on a preordered measurable data space $E$ converges in
the Kolmogorov metric $d_K$ to a target data distribution $\mu_{\bm{Y}}$ as $r \to \infty$, and
each $\widehat{\mu}_{\bm{Y}, r}$ satisfies the predictability condition
$\widehat{\mu}_{\bm{Y}, r} \ll \mu_{\mathrm{prior}} \circ Q^{-1}$, then the push-forward
$(\mu_{\Lambda, r}^{\mathrm{post}} \circ Q^{-1})$ of the posterior computed from the bootstrapped
data distribution $\widehat{\mu}_{\bm{Y}, r}$ converges in the Kolmogorov metric $d_K$ to
$\mu_{\bm{Y}}$ as $r \to \infty$. -/
theorem tendsto_kolmogorovMetric_map_dataConsistentPosterior
    {Λ E : Type*} [MeasurableSpace Λ] [Preorder E] [MeasurableSpace E]
    {Q : Λ → E} (hQ : Measurable Q) (μ_prior : Measure Λ)
    (μ_boot : ℕ → Measure E) (μ_target : Measure E)
    [∀ r, (μ_boot r).HaveLebesgueDecomposition (μ_prior.map Q)]
    (hac : ∀ r, μ_boot r ≪ μ_prior.map Q)
    (h_boot : Tendsto (fun r ↦ kolmogorovMetric (μ_boot r) μ_target) atTop (𝓝 0)) :
    Tendsto
      (fun r ↦ kolmogorovMetric ((dataConsistentPosterior Q μ_prior (μ_boot r)).map Q) μ_target)
      atTop (𝓝 0) := by
  simp_rw [map_dataConsistentPosterior hQ μ_prior (μ_boot _) (hac _)]
  exact h_boot

end PushForwardConsistency

end Papers.arxiv_2507_09740
