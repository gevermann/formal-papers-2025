# Synchronization and Chaos in Complex Ecological Communities with Delayed Interactions

Lean 4 formalization of Francesco Ferraro, Christian Grilletta, Emanuele Pigani, Samir Suweis,
Sandro Azaele, and Amos Maritan, *Synchronization and chaos in complex ecological communities with
delayed interactions*, [`arXiv:2503.21551v1`](https://arxiv.org/abs/2503.21551).

## Formalization Notes

1. **Zero-delay (`\tau = 0`) stability of positive cooperative equilibria under general bounded increasing functional responses (`SI.tex`, lines 215 and 245, Section "Bounded functional responses")**:
   - **Source statement**: In the sensitivity analysis of global bounded functional responses (`1 - x^* + g(\mu x^*) = 0` with `\sigma = 0`, `g` bounded and strictly increasing, `SI.tex` line 215) and local bounded functional responses (`1 - x^* + \mu J(x^*) = 0` with `\sigma = 0`, `J` bounded and strictly increasing, `SI.tex` line 245), `arXiv:2503.21551v1` remarks that a positive equilibrium `x^* > 0` is *"always stable at `\tau = 0` for any choice of `g(x)`"* (respectively *"always stable at `\tau = 0` for any choice of `J(x)`"*), i.e., `\mu_{\mathrm{eff}} := \mu g'(\mu x^*) < 1` (respectively `\mu_{\mathrm{eff}} := \mu J'(x^*) < 1`).
   - **Counterexample**: Boundedness, smoothness, `g(0) = J(0) = 0`, and strict monotonicity (`g' > 0`, `J' > 0`) alone do not prevent a steep sigmoidal inflection near `x^*` where `\mu_{\mathrm{eff}} > 1`. Taking `J(x) = \arctan(10(x - 3)) + \arctan 30` (`sigmoidResponseCounterexample` in `Papers/arxiv_2503_21551/SensitivityAnalysis.lean`) gives a smooth function satisfying `J(0) = 0`, `J'(x) > 0` for all `x \in \mathbb{R}`, and `\lvert J(x)\rvert < \pi`. At `\mu = 2 / \arctan 30 > 0` and `x^* = 3 > 0`, `1 - x^* + \mu J(x^*) = 0` holds, whereas `\mu J'(x^*) = 20 / \arctan 30 > 1`, so the `\tau = 0` linearization rate `x^*(-1 + \mu J'(x^*)) > 0` is unstable (`local_functional_response_tau_zero_unstable_counterexample`). Scaling `g(x) = (2 / \arctan 30) J(x)` with `\mu = 1` and `x^* = 3` gives the corresponding global-response counterexample (`global_functional_response_tau_zero_unstable_counterexample`).
   - **Resolution**: In `SensitivityAnalysis.lean`, the general cooperative non-oscillation theorems (`global_functional_response_no_coop_oscillations` and `local_functional_response_no_coop_oscillations`) take the `\tau = 0` stability condition `\mu_{\mathrm{eff}} < 1` explicitly. In addition, `concave_global_response_tau_zero_stable` and `concave_local_response_tau_zero_stable` prove unconditionally that whenever `g` or `J` is concave on `[0, \infty)` with `g(0) \ge 0` (respectively `J(0) \ge 0`) — as holds for the Holling type II responses analyzed in `SI.tex` (`hollingTypeIIGlobal_no_coop_oscillations` and `hollingTypeIILocal_no_coop_oscillations`) — `\mu_{\mathrm{eff}} < 1` and cooperative non-oscillation hold automatically.

## Source & Attribution

- **Title**: *Synchronization and chaos in complex ecological communities with delayed interactions*
- **Author(s)**: Francesco Ferraro, Christian Grilletta, Emanuele Pigani, Samir Suweis, Sandro Azaele, Amos Maritan
- **Copyright**: Copyright © 2025 Francesco Ferraro, Christian Grilletta, Emanuele Pigani, Samir Suweis, Sandro Azaele, Amos Maritan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.21551 (`arXiv:2503.21551v1`); arXiv q-bio.PE (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical definitions, derivations, linear stability theorems, critical bifurcation curves,
delay-induced chaos results, and sensitivity-analysis propositions in the compiled source of
`arXiv:2503.21551v1` (`main.tex`, `1_intro.tex`–`5_awk.tex`, and `SI.tex`) are formalized in
`Papers/arxiv_2503_21551/` strictly inside `namespace Papers.arxiv_2503_21551` and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero
`admit`, and zero custom axioms. One mathematical overclaim in `SI.tex` lines 215 and 245
concerning unconditioned `\tau = 0` stability for arbitrary non-concave bounded increasing
functional responses is documented in [`## Formalization Notes`](#formalization-notes) alongside compiling smooth sigmoidal counterexamples and unconditional sufficiency proofs for concave responses and Holling type II models.

Non-theorem numerical PDE/ODE integration plots and finite-size Monte Carlo simulations reported
in the paper (phase-diagram simulation curves in Figures 2–4 and numerical sensitivity plots in SI
Figures S1–S7) are computational/empirical experiments outside deductive theorem formalization;
the analytical equations, algebraic identities, and theoretical bounds underlying those sections
are formalized in full.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2503_21551.lean` | Top-level export module (`Papers.arxiv_2503_21551`). |
| [Defs.lean](Papers/arxiv_2503_21551/Defs.lean) | Coupled community–environment ODEs (`CoupledCommunityEnv`), exact variation-of-constants projection to delayed GLV (`env_variation_of_constants`, `env_elimination_gives_delayed_glv`), consumer–resource competitive kernel sign and uptake-rate growth monotonicity (`consumer_resource_competitive_kernel`, `effectiveGrowthRate_strictMono_uptake`), non-degenerate two-species two-resource instantiation (`twoSpeciesTwoResourceEnv_witness`), delayed GLV and low-heterogeneity DMFT equations, and quenched equilibrium profiles (`quenchedEquilibrium_stationary`, `quenchedEquilibrium_isLowHetDiscreteDMFT`). |
| [PeriodicAverage.lean](Papers/arxiv_2503_21551/PeriodicAverage.lean) | Period-`T` shift invariance, balance equations and equivalence of time-averaged abundances with unique equilibria for distributed and discrete delays (`periodic_delayed_glv_timeAverage_eq`, `periodic_delayed_glv_timeAverage_eq_unique_equilibrium`, `periodic_discrete_delayed_glv_timeAverage_eq`, `periodic_discrete_delayed_glv_timeAverage_eq_unique_equilibrium`), Gaussian disorder characteristic functional (`gaussian_disorder_charFun_identity`, `gaussian_disorder_order_parameter_charFun`), DMFT saddle-point stationarity and causal vanishing (`dmft_saddle_point_stationarity`, `dmft_saddle_point_causal_vanishing`), and Hubbard–Stratonovich noise identity (`gaussian_noise_hubbard_stratonovich`). |
| [DiscreteDelay.lean](Papers/arxiv_2503_21551/DiscreteDelay.lean) | Delay-independent stability of the zero equilibrium (`zero_equilibrium_delay_independent_stability`), discrete-delay Hopf characteristic equation (`discreteHopfEigenvalueEq`, `discrete_hopf_real_imag_iff`, `discrete_hopf_phase_amplitude_unique`), monotonicity of phase shift and intermediate-abundance amplitude peak (`strictMonoOn_phaseShiftOfAbundance`, `amplitude_eq_amplitudeOfAbundance`, `amplitudeOfAbundance_intermediate_peak`), Gaussian self-consistency equations (`discrete_critical_integral_equations`), and the neutral critical curve (`discrete_neutral_critical_iff`, `discrete_neutral_critical_delay_gt_pi_div_two`, `tendsto_discreteNeutralCriticalDelay_atBot`). |
| [DistributedDelay.lean](Papers/arxiv_2503_21551/DistributedDelay.lean) | Gamma delay kernel density, moments, and `CV < 1 ↔ 1 < α` (`gammaDelayKernel_eq`, `gammaDelayKernel_mean_variance_cv`), complex Laplace transform via analytic continuation (`gammaDelayKernel_laplaceTransform`), Gamma Hopf necessity and sufficiency for `α > 1` and `β > sin(π/(2α)) cos(π/(2α))^{-(α+1)}` (`gamma_hopf_real_imag_iff`, `gamma_hopf_frequency_and_mu_eq`, `gamma_hopf_no_solution_of_le_one`, `gamma_hopf_no_solution_of_beta_le`, `gamma_hopf_exists_of_beta_gt`), and exponential-kernel stability and overdamped/underdamped boundary (`exp_kernel_eigenvalue_quad_iff`, `exp_kernel_eigenvalue_re_neg`, `exp_kernel_discriminant_boundary`). |
| [StructuredChaos.lean](Papers/arxiv_2503_21551/StructuredChaos.lean) | Delayed intraspecific (`u ≠ 0`) Hopf equations (`intra_delay_hopf_real_imag_iff`, `intra_delay_hopf_phase_amplitude`, `intra_delay_critical_integral_equations`), fluctuation power spectrum and chaos instability on `chaosResponseB` (`chaosResponseDenom_eq_normSq`, `chaosResponseDenom_pos`, `fluctuation_spectrum_self_consistent`, `fluctuation_spectrum_instability_iff`), delay-independent `σ = √2` UFP–MA threshold and zero-frequency peak at `u = 0` (`chaosResponseB_zero_zero`, `chaosResponseB_zero_le_zero`, `chaosResponseB_zero_lt_zero`, `ufp_ma_transition_sigma_sqrt_two`), and delay-induced chaos at nonzero maximizing frequency `ω_max > 0` for `-1 < u < 0` (`delay_induced_chaos_critical_point`). |
| [SensitivityAnalysis.lean](Papers/arxiv_2503_21551/SensitivityAnalysis.lean) | Sparse `Bernoulli(C)` dilution moments and `S → ∞` rescaling (`sparse_bernoulli_dilution_moments`, `sparse_bernoulli_scaled_cumulants_tendsto`), cooperative non-oscillation, concave `τ = 0` stability, sigmoidal `τ = 0` instability counterexamples, and general competitive Hopf classification (`global_functional_response_no_coop_oscillations`, `local_functional_response_no_coop_oscillations`, `concave_global_response_tau_zero_stable`, `concave_local_response_tau_zero_stable`, `global_functional_response_tau_zero_unstable_counterexample`, `local_functional_response_tau_zero_unstable_counterexample`, `local_functional_response_subcritical_no_oscillations`, `local_functional_response_competitive_hopf_exists`), and Holling type II applications (`hollingTypeIIGlobal_no_coop_oscillations`, `hollingTypeIILocal_no_coop_oscillations`, `hollingTypeIILocal_competitive_witness`). |
