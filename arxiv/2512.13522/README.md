# Collective Annealing by Switching Temperatures: a Boltzmann-type framework

- **Authors**: Frédéric Blondeel, Lorenzo Pareschi, Giovanni Samaey
- **Title**: *Collective Annealing by Switching Temperatures: a Boltzmann-type framework*
- **Source**: `arXiv:2512.13522v2` (`main.tex`)
- **Top-level Lean module**: `Papers.arxiv_2512_13522` (`Papers/arxiv-2512.13522.lean`)

## Source & Attribution

- **Title**: *Collective Annealing by Switching Temperatures: a Boltzmann-type framework*
- **Authors**: Frédéric Blondeel, Lorenzo Pareschi, Giovanni Samaey
- **Copyright**: Copyright © 2025 the authors
- **Source URL**: https://arxiv.org/abs/2512.13522v2 (`arXiv:2512.13522v2`)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (legal text:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty disclaimer**: Provided as-is without warranties or representations of any kind (see
  CC BY 4.0 Section 5).
- **Modification & non-endorsement notice**: This directory is an AI-generated Lean 4 adaptation
  and formalization of the mathematical definitions, statements, and proofs from the source paper,
  with convention clarifications and illustrative counterexamples documented under
  `## Formalization Notes` below. No endorsement by the original authors is implied.

## Mathematical Scope

This directory contains a complete, `sorry`-free Lean 4 formalization under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) of all mathematical definitions, lemmas, theorems,
algorithms, examples, and remarks in `arXiv:2512.13522v2` (`Sections 1–5`). Empirical simulation plots and benchmark
runs in Section 5 (`Figures 3–15`) are empirical simulations without extra theorem obligations;
the benchmark objective functions (Ackley and Rastrigin, illustrated in `Figure 2`), basin
properties, and hyperparameter marginalization metrics are formalized in Lean.

## Main Results

1. **Particle Dynamics and Temperature Nonnegativity (`ParticleDynamics.lean`)**:
   - Exploration candidate `Papers.arxiv_2512_13522.explorationCandidate`, Boltzmann–Gibbs
     acceptance probability `Papers.arxiv_2512_13522.castAcceptProb`, Markov exploration kernel
     `Papers.arxiv_2512_13522.castExplorationKernel` (identified with
     `ProbabilityTheory.acceptRejectKernel`), central symmetry of Gaussian and Cauchy step noise,
     and asymptotic comparison of `invLogSchedule` and `geometricSchedule`.
   - Binary temperature exchange `Papers.arxiv_2512_13522.tempUpdateLeft` /
     `Papers.arxiv_2512_13522.tempUpdateRight`, equivalence of viewpoints `VP1` and `VP2`,
     conservation at $\lambda = \mu$, and Lemma 2.1 (Eq. (2.8)) temperature nonnegativity
     `Papers.arxiv_2512_13522.tempUpdate_nonneg_of_bound` with 2D non-vacuity witness
     `Papers.arxiv_2512_13522.exists_nonvacuity_witness_dim2`.
2. **Kinetic Operators (`KineticOperators.lean`)**:
   - Extended phase space `Papers.arxiv_2512_13522.omegaPhase` ($\Omega = \mathbb{R}^d \times
     (0, \infty)$), fiberwise and bounded-temperature Boltzmann–Gibbs equilibria
     `fiberGibbsEquilibrium` / `boundedTempGibbsEquilibrium` (Eqs. (2.11), (2.14)), and
     stationarity `Papers.arxiv_2512_13522.explorationOp_fiberGibbs_eq_zero`.
   - Spatial proposal symmetry (`Papers.arxiv_2512_13522.symm_proposal_integral_swap`,
     Lemma 2.2, Eq. (2.20)), weak forms of $\mathcal{L}$ (Eq. (2.21)), Boltzmann–Povzner
     operator $Q(f, f)$ with Jacobian determinant $|1 - \lambda - \mu|$
     (`Papers.arxiv_2512_13522.activeTempLinear_det`, `setIntegral_activeTempLinear_image`),
     equivalence of symmetrized and unsymmetrized weak forms
     (`Papers.arxiv_2512_13522.boltzmannPovznerWeakSymm_eq_boltzmannPovznerWeak`, Eqs.
     (2.27)–(2.28)), and combined weak kinetic equations (`IsCASTWeakSolution`, Eq. (2.29);
     `IsCASTWeakSolutionScaled`, Eq. (4.9)).
3. **Entropy Dissipation and Zero-Temperature Laplace Principle (`EntropyAndLaplace.lean`)**:
   - Zero-temperature Laplace principle for probability densities
     `Papers.arxiv_2512_13522.laplacePrinciple_density` (Eq. (3.1)).
   - Shannon–Boltzmann relative entropy `Papers.arxiv_2512_13522.shannonBoltzmannEntropy`
     (Eq. (3.2)) identified with `(InformationTheory.klDiv μ ν).toReal`
     (`shannonBoltzmannEntropy_eq_toReal_klDiv`), entropy-production identity
     `explorationWeakSymm_log_ratio_eq_neg_fisher` (Eq. (3.3)) and dissipation theorem
     `hasDerivAt_shannonBoltzmannEntropy_eq_neg_fisher` (Theorem 3.1, Eqs. (3.4)–(3.5)),
     Grönwall decay `shannonBoltzmannEntropy_le_exp_mul` (Eq. (3.7)), Csiszár–Kullback–Pinsker
     $L^1$ convergence `tendsto_l1_dist_zero_of_entropy_dissipation`, and cooling schedule
     adiabaticity limits (Remark 3.1, Eqs. (3.8)–(3.9)).
4. **Evolution of Temperature Moments (`MomentEvolution.lean`)**:
   - Symmetric pairwise ordering split (`Papers.arxiv_2512_13522.integral_indicator_lt_eq_half_sub`,
     `integral_indicator_lt_bounds`), first-moment evolution and dissipation
     (`boltzmannPovznerWeak_temp_eq`, `boltzmannPovznerWeak_temp_nonpos`, Lemma 3.1, Remark 3.2),
     deterministic and noisy second-moment evolution
     (`boltzmannPovznerWeak_temp_sq_eq`, `boltzmannPovznerWeak_temp_sq_nonpos`,
     `boltzmannPovznerWeak_temp_sq_noisy_neg_of_small_noise`, Lemma 3.2, Remark 3.3), separable
     tie-free reductions, and Chebyshev $L^2$ temperature concentration
     (`tendsto_tail_mass_zero_of_tendsto_tempSecondMoment`).
5. **Marginals and Grazing-Collision Mean-Field Limit (`MeanFieldMarginals.lean` &
   `MeanFieldLimit.lean`)**:
   - Spatial and temperature marginals `spaceMarginal`, `tempMarginal` (Eqs. (2.13), (3.11)), mass
     conservation under Boltzmann–Povzner (`integral_Ioi_boltzmannPovznerOp_eq_zero`) and
     exploration (`integral_explorationOp_space_eq_zero`), and exact spatial Fokker–Planck flux
     identity (`spatialFokkerPlanckFlux_fderiv_eq`, `spatialFokkerPlanckFlux_deriv_eq`, Eq. (3.16)).
   - Rigorous grazing-collision limit `Papers.arxiv_2512_13522.tendsto_rescaledBoltzmannPovznerWeak`
     converging to `tempFPWeakOperator` as $\varepsilon \to 0^+$ (Section 3.2.3, Eqs. (3.21)–(3.30)),
     separable drift decomposition `tempFPDriftWeak_separable`, and multiplicative-noise diffusion
     evaluation `tempFPDiffusionCoeff_multTempNoise_eq_sq` ($D[f](T) = T^2$).
6. **Implementation and Benchmarks (`ImplementationAndBenchmarks.lean`)**:
   - Best particle `bestParticle`, admissible mean `admissibleMean`, `meanSquaredError`,
     `monteCarloMean`, unbiased stochastic integer rounding `iroundPMF` (exact mean and variance
     $\le 1/4$), disjoint matching existence `exists_isDisjointMatching_card`, Nanbu–Babovsky
     ensemble step `nanbuTempStep` / `nanbuStep` with temperature nonnegativity and cooling
     invariants, `multTempNoise` and `uniformTempGrid`, Ackley and Rastrigin functions with
     1D basin monotonicity, `marginalizedMetric`, and `benchmarkEnsemble2D_properties`.

## Section-to-Module Mapping

| Paper Section | Informal Content | Lean Module(s) |
| :--- | :--- | :--- |
| Section 2.1 (Lemma 2.1, Eq. (2.8)) | Particle exploration, Gaussian/Cauchy noise, SA schedules, binary exchange, Lemma 2.1 | `Papers/arxiv_2512_13522/ParticleDynamics.lean` |
| Section 2.2 (Lemma 2.2, Eq. (2.29)) & Section 4.3 (Eq. (4.9)) | Phase space, Boltzmann–Gibbs equilibria, $\mathcal{L}$, $Q(f, f)$, weak forms, $\gamma Q$ | `Papers/arxiv_2512_13522/KineticOperators.lean` |
| Section 3.1.1 (Theorem 3.1, Eqs. (3.1)–(3.9)) | Laplace principle, Shannon–Boltzmann entropy, dissipation, Grönwall + Csiszár–Kullback, cooling rates | `Papers/arxiv_2512_13522/EntropyAndLaplace.lean` |
| Section 3.1.2 (Lemmas 3.1–3.2, Remarks 3.2–3.3) | Pairwise ordering split, $M_1$ and $M_2$ evolution, noisy threshold, $L^2$ concentration | `Papers/arxiv_2512_13522/MomentEvolution.lean` |
| Sections 3.2.1–3.2.2 (Eqs. (3.11)–(3.20)) | Spatial/temperature marginals, averaged equations, spatial Fokker–Planck flux | `Papers/arxiv_2512_13522/MeanFieldMarginals.lean` |
| Section 3.2.3 (Eqs. (3.21)–(3.30)) | Grazing-collision scaling limit, temperature Fokker–Planck drift and diffusion | `Papers/arxiv_2512_13522/MeanFieldLimit.lean` |
| Sections 4–5 (Algorithm 1, Eqs. (4.1)–(5.2)) | Diagnostics, `Iround`, Nanbu–Babovsky ensemble, $\sigma = T$, $T_{\mathrm{spread}}$ grid, Ackley/Rastrigin | `Papers/arxiv_2512_13522/ImplementationAndBenchmarks.lean` |
| Counterexamples & Illustrations | Compiling witness constructions for hypothesis necessity | `Papers/arxiv_2512_13522/Errata.lean` |

## Formalization Notes

The formalization matches `main.tex` (`arXiv:2512.13522v2`) across all definitions, lemmas, and
theorems. One implicit convention is made explicit in Lean, and `Errata.lean` provides five
illustrative counterexample witnesses confirming the necessity of the structural hypotheses
already present in `arXiv:2512.13522v2`:

1. **Implicit nonnegativity / absolute-value convention on $\sigma$ in Lemma 2.1 (Eq. (2.8))**:
   In `main.tex`, Eq. (2.8) bounds $\sigma(x, x_*, T, T_*) \le \frac{1}{a}\min\{T, T(1-\lambda)+\lambda T_*,
   T(1-\mu)+\mu T_*\}$ under the implicit convention $\sigma \ge 0$. In Lean,
   `Papers.arxiv_2512_13522.tempUpdate_nonneg_of_bound` makes this explicit for arbitrary
   real-valued $\sigma$ by bounding $|\sigma(x, x_*, T, T_*)|$. Additionally,
   `Papers.arxiv_2512_13522.exists_counterexample_lemma21` illustrates that omitting the outer
   $T$ branch from the minimum in Eq. (2.8) allows $T' < 0$.
2. **Fiberwise normalization of the Boltzmann–Gibbs weight (Eqs. (2.11), (2.14))**:
   `Papers.arxiv_2512_13522.not_integrableOn_gibbsWeight_omegaPhase` proves that the
   unnormalized weight $(x, T) \mapsto \exp(-\mathcal{F}(x)/T)$ is not Lebesgue-integrable over
   $\Omega = \mathbb{R}^d \times (0, \infty)$ for any continuous $\mathcal{F}$, matching the
   fiberwise normalization $\pi_{T, \mathcal{F}}$ (`fiberGibbsEquilibrium`) and bounded-temperature
   normalization (`boundedTempGibbsEquilibrium`) in `arXiv:2512.13522v2`.
3. **Sign in the entropy-production identity (Eq. (3.3), Theorem 3.1)**:
   `Papers.arxiv_2512_13522.exists_counterexample_eq_SAentr_long` exhibits a positive
   non-equilibrium density on $\mathbb{R}^1 \times (0, \infty)$ where
   $\langle \mathcal{L}(f), \log(f/f^\infty) \rangle_{\mathrm{symm}} = -I_{\mathcal{F}}[f] < 0 <
   I_{\mathcal{F}}[f]$, confirming the leading minus sign in Eq. (3.3)
   (`Papers.arxiv_2512_13522.explorationWeakSymm_log_ratio_eq_neg_fisher`).
4. **Non-closure of moment reductions without separability (Lemmas 3.1 and 3.2)**:
   `Papers.arxiv_2512_13522.exists_counterexample_moment1_nonseparable` constructs a
   non-separable unit-mass density with zero objective tie mass for which the tie-free
   $\frac{1}{4}(\mu - \lambda)\iint |T - T_*| f f_*$ formula fails, confirming the remarks after
   Lemmas 3.1 and 3.2 in `main.tex` that no closed marginal expression holds without an additional
   separability assumption (`Papers.arxiv_2512_13522.boltzmannPovznerWeak_temp_separable` and
   `Papers.arxiv_2512_13522.boltzmannPovznerWeak_temp_sq_separable`).
5. **Local-temperature gradient term in the spatial Fokker–Planck flux (Section 3.2.1, Eq. (3.16))**:
   `Papers.arxiv_2512_13522.exists_counterexample_spatial_fp_nonuniform_temp` exhibits a smooth
   normalized density with spatially varying $\bar{T}(x) = x^2 + 1$ where
   $\partial_{xx}(\bar{T}\rho) \ne \partial_x(\bar{T}\partial_x\rho)$ at $x = 0$, illustrating the
   $\rho \nabla_x \bar{T}$ term in Eq. (3.16) prior to the spatially uniform closure $\bar{T}(x,t)
   \approx \bar{T}(t)$ in Eq. (3.17).
