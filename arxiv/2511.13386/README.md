# A Space-Time Hybrid Parareal Method for Kinetic Equations in the Diffusive Scaling

Lean 4 formalization of Tino Laidin, *A space-time hybrid parareal method for kinetic equations in the diffusive scaling* (`arXiv:2511.13386`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Tino Laidin, *A space-time hybrid parareal method for kinetic equations in the diffusive scaling* (`arXiv:2511.13386`, `SpaceTimeHybrid.tex`).

### 1. Missing Minus Sign in the Maxwellian Exponent (Equation (2))

- **Source location**: `SpaceTimeHybrid.tex`, Section 1, Equation (2) (line 152).
- **Note**: Equation (2) defines the local Maxwellian as
  $$\mathcal{M}(v) = \frac{1}{(2\pi)^{d_v/2}} \exp\left(\frac{|v|^2}{2}\right)$$
  with a positive sign in the exponential instead of $-\frac{|v|^2}{2}$. For any velocity dimension $d_v \ge 1$, the function $v \mapsto (2\pi)^{-d_v/2}\exp(|v|^2/2)$ is bounded below by $(2\pi)^{-d_v/2} > 0$ on $\mathbb{R}^{d_v}$ and is therefore not Lebesgue integrable, violating unit normalization $\int_{\mathbb{R}^{d_v}} \mathcal{M}(v)\,dv = 1$ and velocity mass conservation $\int_{\mathbb{R}^{d_v}} \mathcal{Q}(f)(v)\,dv = 0$ (Equation (4)).
- **Counterexample**: `unnegatedGaussian_not_integrable` and `integral_unnegatedGaussian_ne_one` in [Papers/arxiv_2511_13386/Errata.lean](Papers/arxiv_2511_13386/Errata.lean) prove that for every $d \ge 1$, the positive-exponent expression is not integrable on `EuclideanSpace ℝ (Fin d)` and its Bochner integral equals $0 \ne 1$.
- **Resolution**: `unitMaxwellian` in [Papers/arxiv_2511_13386/ContinuousModel.lean](Papers/arxiv_2511_13386/ContinuousModel.lean) uses the standard decaying Gaussian $\mathcal{M}(v) = (2\pi)^{-d_v/2}\exp(-|v|^2/2)$ and establishes `integral_unitMaxwellian` and `integral_linearBGKOp_eq_zero`.

### 2. Reversed Threshold Symbols $\delta_0$ and $\eta_0$ in Section 2.3

- **Source location**: `SpaceTimeHybrid.tex`, Section 2.3 (lines 364–371), compared with Section 2.2 (Domain indicators, lines 254–255).
- **Note**: Section 2.2 introduces $\delta_0$ as the threshold for the macroscopic remainder indicator ($|\mathcal{R}^\varepsilon| > \delta_0$ or $|\mathcal{R}| > \delta_0$) and $\eta_0$ as the threshold for the velocity perturbation norm ($\|g^\varepsilon\| > \eta_0$). In Section 2.3 (lines 364–371), the two threshold symbols are transposed, comparing $|\mathcal{R}^n_i|$ against $\eta_0$ and $\|g^{\varepsilon,n}_{i\pm 1/2}\|_2$ against $\delta_0$.
- **Counterexample**: `swappedThresholds_counterexample` in [Papers/arxiv_2511_13386/Errata.lean](Papers/arxiv_2511_13386/Errata.lean) exhibits $\delta_0 = 10^{-5}$, $\eta_0 = 10^{-2}$, $|\mathcal{R}| = 10^{-3}$, and $\|g_\pm\|_2 = 0$, where the criterion of Section 2.2 switches a fluid cell to kinetic (`updateDomainRegime δ₀ η₀ .fluid 1e-3 0 0 = .kinetic`), whereas the transposed rule keeps it in the fluid regime (`updateDomainRegime η₀ δ₀ .fluid 1e-3 0 0 = .fluid`).
- **Resolution**: `updateDomainRegime` in [Papers/arxiv_2511_13386/DiscreteSchemes.lean](Papers/arxiv_2511_13386/DiscreteSchemes.lean) uses the consistent threshold assignment from Section 2.2 ($\delta_0$ on $|\mathcal{R}|$ and $\eta_0$ on $\|g_\pm\|_2$).

### 3. Iteration Index in Algorithm 1, Line 14

- **Source location**: `SpaceTimeHybrid.tex`, Section 3.3, Algorithm 1 (line 454), compared with Section 3.1 (line 407) and the proof of Lemma 1 (line 485).
- **Note**: Line 14 of Algorithm 1 (line 454) writes
  $$\rho^{n,k+1} \gets \mathcal{S}^0(\rho^{n-1,k}) + \Delta^{n,k},$$
  where $\Delta^{n,k} = \mathcal{S}^{\mathrm{HMM}}(\rho^{n-1,k}, g^{n-1,k}) - \mathcal{S}^0(\rho^{n-1,k})$. With index $k$ rather than $k+1$ in the first term, $\mathcal{S}^0(\rho^{n-1,k})$ cancels identically with $-\mathcal{S}^0(\rho^{n-1,k})$ in $\Delta^{n,k}$, reducing the update to a non-sequential Jacobi fine evaluation $\rho^{n,k+1} = \mathcal{S}^{\mathrm{HMM}}(\rho^{n-1,k}, g^{n-1,k})$ rather than the parareal predictor-corrector step $\mathcal{S}^0(\rho^{n-1,k+1}) + \Delta^{n,k}$ stated in Section 3.1 (line 407) and used in Lemma 1 (line 485).
- **Counterexample**: `literalAlgo1Iter_ne_multiscaleKineticParareal` in [Papers/arxiv_2511_13386/Errata.lean](Papers/arxiv_2511_13386/Errata.lean) evaluates both recurrences for $G(\rho) = 2\rho$, $F(\rho, g) = 3\rho$, $N_x = 1$, and $\rho_0 = 1$ at outer iteration $k = 0$ ($k + 1 = 1$) and time node $n = 2$, obtaining $6$ for the literal line-14 update versus $8$ for the standard parareal recurrence.
- **Resolution**: `multiscaleKineticParareal` in [Papers/arxiv_2511_13386/MultiscaleParareal.lean](Papers/arxiv_2511_13386/MultiscaleParareal.lean) implements the sequential parareal recurrence (`NumericalAnalysis.multiscalePararealIter`), while `literalAlgo1Iter` records the literal Jacobi-like recurrence for comparison.

### 4. Ceiling Instead of Floor in Optimal Parareal Iteration Bound (Section 4)

- **Source location**: `SpaceTimeHybrid.tex`, Section 4 (line 516).
- **Note**: For $N_g, N_p \ge 1$ and positive solver runtimes $T_{\mathrm{Fluid}} > 0$, $T_{\mathrm{Lift}}, T_{\mathrm{HMM}} \ge 0$, the ideal runtime inequality $T_{\mathrm{Parareal}} \le N_g T_{\mathrm{HMM}}$ is equivalent to $k \le R_{\mathrm{opt}}$, where
  $$R_{\mathrm{opt}} = \frac{N_g T_{\mathrm{HMM}} - T_{\mathrm{Fluid}}}{N_g \left(\frac{T_{\mathrm{Lift}} + T_{\mathrm{HMM}} + T_{\mathrm{Fluid}}}{N_p} + T_{\mathrm{Fluid}}\right)}.$$
  For integer $k \in \mathbb{N}$, $k \le R_{\mathrm{opt}}$ is equivalent to $k \le \lfloor R_{\mathrm{opt}} \rfloor$, whereas line 516 states $k_{\mathrm{opt}} \le \lceil R_{\mathrm{opt}} \rceil$. Whenever $R_{\mathrm{opt}} \notin \mathbb{Z}$, taking $k = \lceil R_{\mathrm{opt}} \rceil$ strictly violates $T_{\mathrm{Parareal}} \le N_g T_{\mathrm{HMM}}$.
- **Counterexample**: `ceil_optimalIterRatio_violates_speedup` in [Papers/arxiv_2511_13386/Errata.lean](Papers/arxiv_2511_13386/Errata.lean) sets $N_g = 2$, $N_p = 2$, $T_{\mathrm{Fluid}} = 1$, $T_{\mathrm{Lift}} = 1$, and $T_{\mathrm{HMM}} = 4$, giving $R_{\mathrm{opt}} = 7/8$, so $k = 1 \le \lceil R_{\mathrm{opt}} \rceil = 1$ while $T_{\mathrm{Parareal}}(k = 1) = 9 > 8 = N_g T_{\mathrm{HMM}}$.
- **Resolution**: `pararealIdealRuntime_le_iff_le_floor` in [Papers/arxiv_2511_13386/MultiscaleParareal.lean](Papers/arxiv_2511_13386/MultiscaleParareal.lean) proves the exact equivalence $T_{\mathrm{Parareal}} \le N_g T_{\mathrm{HMM}} \iff (k : \mathbb{Z}) \le \lfloor R_{\mathrm{opt}} \rfloor$, and `pararealIdealRuntime_le_imp_le_ceil` states the valid one-way implication $(k : \mathbb{Z}) \le \lceil R_{\mathrm{opt}} \rceil$.

## Source & Attribution

- **Title**: *A space-time hybrid parareal method for kinetic equations in the diffusive scaling*
- **Author(s)**: Tino Laidin
- **Copyright**: Copyright © 2025 Tino Laidin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.13386 (`arXiv:2511.13386`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem in `Papers/arxiv_2511_13386/` and its imported `PaperLib` modules is proved from first principles under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Mathematical scope**: Formalizes all mathematical models, operators, numerical schemes, algorithms, lemmas, and analytical formulas in Sections 1–5 of `SpaceTimeHybrid.tex`:
  - Section 1: unit-variance Maxwellian $\mathcal{M}(v)$, linear BGK operator $\mathcal{Q}(f)$ and velocity mass conservation, diffusive Vlasov-Poisson-BGK system ($\mathcal{P}^\varepsilon$), periodic Poisson equation, limiting drift-diffusion system ($\mathcal{P}^0$), and the Asymptotic-Preserving commutative diagram (Figure 1).
  - Section 2: recursive Chapman-Enskog expansion and asymptotic residual cancellation, $L = 3$ macroscopic remainder $\mathcal{R}^\varepsilon$ / $\mathcal{R}$, 7-point central finite difference weights (Table 1) with polynomial moment identities through degree $6$, finite-volume upwind fluxes, discrete periodic Poisson solver, AP micro-macro scheme $\mathcal{S}^{\mathrm{MM}}$ with $\varepsilon \to 0^+$ limit, drift-diffusion limit scheme $\mathcal{S}^0$, hybrid scheme $\mathcal{S}^{\mathrm{HMM}}$, and dynamic domain adaptation indicators.
  - Section 3: Chapman-Enskog lifting operator $\mathcal{L}^L$ (Definition 1) and zero-mass preservation, multiscale kinetic parareal iteration (Algorithm 1), exact discrete mass conservation (Lemma 1), non-conservation without interface flux matching (Remark 1), and finite-horizon convergence in $N_g$ iterations.
  - Section 4 & Section 5: ideal parallel runtime $T_{\mathrm{Parareal}}$ and sharp integer speedup condition $k \le \lfloor R_{\mathrm{opt}} \rfloor$, benchmark initial datum non-negativity and periodicity, and discrete mass variation $\Delta m^n$.
  - Empirical timing tables and simulation plots in Section 5 (Tables 2–3 and Figures 2–8) are numerical experiments rather than mathematical theorems and are not formalized.
- **Statement clarifications**: Four minor statement discrepancies in `SpaceTimeHybrid.tex` (the sign in Equation (2), swapped $\delta_0$/$\eta_0$ symbols in Section 2.3, the iteration index on line 14 of Algorithm 1, and $\lceil \cdot \rceil$ vs $\lfloor \cdot \rfloor$ in Section 4) are documented in [Formalization Notes](#formalization-notes) with compiling counterexamples in [Errata.lean](Papers/arxiv_2511_13386/Errata.lean).

## Module Map

- [Papers/arxiv_2511_13386.lean](Papers/arxiv_2511_13386/): Umbrella export module for `Papers.arxiv_2511_13386`.
- [Papers/arxiv_2511_13386/ContinuousModel.lean](Papers/arxiv_2511_13386/ContinuousModel.lean): Unit-variance Maxwellian, linear BGK operator, diffusive Vlasov-Poisson-BGK equations ($\mathcal{P}^\varepsilon$), periodic Poisson closure, drift-diffusion limit ($\mathcal{P}^0$), Asymptotic-Preserving diagram, and Section 5 initial condition.
- [Papers/arxiv_2511_13386/ChapmanEnskog.lean](Papers/arxiv_2511_13386/ChapmanEnskog.lean): Chapman-Enskog hierarchy, lifting operator $\mathcal{L}^L$, asymptotic kinetic residual cancellation, $L = 3$ macroscopic remainder $\mathcal{R}$, and 7-point central finite difference stencils (Table 1).
- [Papers/arxiv_2511_13386/DiscreteSchemes.lean](Papers/arxiv_2511_13386/DiscreteSchemes.lean): 1D-3V finite-volume grid, upwind fluxes, discrete periodic Poisson solver, schemes $\mathcal{S}^{\mathrm{MM}}$, $\mathcal{S}^0$, and $\mathcal{S}^{\mathrm{HMM}}$, AP convergence as $\varepsilon \to 0^+$, interface flux-matched mass conservation, and domain adaptation indicators.
- [Papers/arxiv_2511_13386/MultiscaleParareal.lean](Papers/arxiv_2511_13386/MultiscaleParareal.lean): Discrete lifting, multiscale kinetic parareal iteration (Algorithm 1), discrete mass conservation (Lemma 1), finite-horizon convergence, mass variation $\Delta m^n$, and parallel cost / optimal iteration threshold.
- [Papers/arxiv_2511_13386/Errata.lean](Papers/arxiv_2511_13386/Errata.lean): Compiling counterexamples for the four statement discrepancies in `SpaceTimeHybrid.tex`.

## Source Correspondence

| Compiled Source Item (`SpaceTimeHybrid.tex`) | Formalized Declaration(s) (`Papers.arxiv_2511_13386`) |
|:--- |:--- |
| Section 1, Equations (1)–(4) ($\mathcal{P}^\varepsilon$ and Poisson closure) | `unitMaxwellian`, `integral_unitMaxwellian`, `linearBGKOp`, `integral_linearBGKOp_eq_zero`, `transportOpEval`, `IsDiffusiveVlasovBGK`, `IsPeriodicPoissonField` |
| Section 1, Equation (5) (drift-diffusion limit $\mathcal{P}^0$) | `IsDriftDiffusionLimit` |
| Section 1, Figure 1 (Asymptotic-Preserving diagram) | `APDiagram`, `IsAsymptoticPreserving`, `IsAsymptoticPreserving.exists_norm_sub_continuousLimit_lt` |
| Section 2.1, Equations (6)–(7) (Chapman-Enskog expansion and identification) | `chapmanEnskogCorrector`, `chapmanEnskogExpansion`, `chapmanEnskog_kinetic_residual`, `chapmanEnskog_zeroth_order_residual`, `firstOrderChapmanEnskog_driftDiffusion_flux` |
| Section 2.1, Equations (8)–(10) (higher-order model and remainders $\mathcal{R}^\varepsilon$, $\mathcal{R}$) | `macroscopicRemainder`, `macroscopicRemainder_of_const` |
| Section 2.2, Table 1 (7-point central finite difference weights) | `fdWeights1`, `fdWeights2`, `fdWeights3`, `fdWeights4`, `sum_fdWeights1_mul_pow`, `sum_fdWeights2_mul_pow`, `sum_fdWeights3_mul_pow`, `sum_fdWeights4_mul_pow`, `periodicFdOp`, `discreteMacroscopicRemainder` |
| Section 2.3, Scheme $\mathcal{S}^{\mathrm{MM}}$ and upwind fluxes | `VelIdx`, `velQuad`, `spatialUpwindFlux`, `velocityUpwindFlux`, `upwindInterfacialFlux_eq_abs_split`, `IsDiscretePoisson`, `discretePoissonField`, `mmPerturbStep`, `mmDensityStep`, `quad_mmPerturbStep_eq_zero`, `mass_mmDensityStep_eq`, `tendsto_mmDensityStep_zero` |
| Section 2.3, Limit scheme $\mathcal{S}^0$ | `discreteSecondMoment`, `limitFlux`, `limitDensityStep`, `mass_limitDensityStep_eq` |
| Section 2.3, Hybrid scheme $\mathcal{S}^{\mathrm{HMM}}$ and Section 2.2–2.3 domain indicators | `DomainRegime`, `hybridPerturbStep`, `hybridMacroFlux`, `hybridDensityStep`, `hybridDensityStep_all_fluid`, `hybridDensityStep_all_kinetic`, `hybridInterfaceFlux`, `mass_hybridDensityStep_eq_of_fluxMatched`, `not_mass_hybridDensityStep_eq_without_fluxMatch`, `updateDomainRegime`, `updateDomainRegime_eq_fluid_of_le` |
| Section 3.2–3.3, Definition 1 (lifting operator $\mathcal{L}^L$) and Algorithm 1 (multiscale kinetic parareal) | `liftingOp`, `map_liftingOp_eq_zero`, `discreteLifting`, `quad_discreteLifting_eq_zero`, `multiscaleKineticParareal`, `literalAlgo1Iter` |
| Section 3.3, Lemma 1 (mass conservation, $m^{n,k+1} = m^{0,0}$) and Remark 1 | `discreteMass`, `discreteMass_pararealStep_eq`, `lemma_massCons`, `lemma_massCons_of_concrete_schemes`, `multiscaleKineticParareal_converges_in_horizon` |
| Section 4, Parallel runtime and $k_{\mathrm{opt}}$ | `pararealIdealRuntime`, `pararealOptimalIterRatio`, `pararealIdealRuntime_le_iff_le_ratio`, `pararealIdealRuntime_le_iff_le_floor`, `pararealIdealRuntime_le_imp_le_ceil` |
| Section 5, Initial datum and mass variation $\Delta m^n$ | `farFromEquilibriumInit`, `farFromEquilibriumInit_nonneg`, `periodic_farFromEquilibriumInit`, `discreteMassVariation`, `discreteMassVariation_eq_zero_of_mass_eq` |
