# Fractional Modelling of COVID-19 Transmission Incorporating Asymptomatic and Super-Spreader Individuals

Lean 4 formalization of **Moein Khalighi, Leo Lahti, Faïçal Ndaïrou, Peter Rashkov, and
Delfim F. M. Torres**, *"Fractional modelling of COVID-19 transmission incorporating asymptomatic
and super-spreader individuals"*, `arXiv:2501.03428v1` (*Mathematical Biosciences* 380 (2025),
Art. 109373, 1–9). Under the preprint's standing hypotheses, two headline invariance/stability
claims in Section 4 (incommensurate $\Omega$-invariance in Theorem 4.1 and global asymptotic
stability of the isolated point $DFE$ in Theorem 4.3) and the coupled Lipschitz constant $\Sigma$
in Lemma 4.4 fail as stated; all sound definitions, lemmas, and theorems across Sections 2–5 are
formalized in full, alongside standard-Lean-axiom formal disproofs, non-vacuity witnesses, and
repaired theorems (see `## Refuted Key Results` and `## Formalization Notes`).

## Source & Attribution

- **Title**: *Fractional modelling of COVID-19 transmission incorporating asymptomatic and super-spreader individuals*
- **Author(s)**: Moein Khalighi, Leo Lahti, Faïçal Ndaïrou, Peter Rashkov, Delfim F. M. Torres
- **Copyright**: Copyright © 2025 Moein Khalighi, Leo Lahti, Faïçal Ndaïrou, Peter Rashkov, Delfim F. M. Torres (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.03428 (`arXiv:2501.03428v1`); DOI: https://doi.org/10.1016/j.mbs.2024.109373; Math. Biosci. 380 (2025), Art. 109373, 1--9
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all sound mathematical definitions, lemmas, theorems, remarks, model
specializations, and analytical sensitivity results across Sections 2–5 of `arXiv:2501.03428v1`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 — Fractional Calculus Preliminaries**:
  - Definition 2.1: Caputo incommensurate fractional derivative ${}^C D^{(\alpha_i)} x(t)$ on
    $\mathbb{R}^n$, Euler Gamma integral representation
    $\Gamma(1 - \alpha_i) = \int_0^\infty t^{-\alpha_i} e^{-t}\,\mathrm{d}t$, linearity, and
    convergence ${}^C D^{\alpha_i} x_i(t) \to x_i'(t)$ as $\alpha_i \to 1^-$.
  - Lemma 2.2: Generalized weakly singular fractional Gronwall inequality on $[a, b)$.
  - Theorem 2.3: Global existence and uniqueness on $[0, +\infty)$ for
    incommensurate Caputo fractional initial value problems in Volterra integral form under linear
    growth and local Lipschitz / $C^1$ regularity, Caputo–Volterra equivalence, non-degenerate
    witness, and the non-autonomous spatial-derivative counterexample.
- **Section 3 — The 8-Compartment COVID-19 Model**:
  - System (6) on $(S, E, I, P, A, H, R, F) \in \mathbb{R}^8$, force of infection,
    parameter structure from Table 1, auxiliary progression/removal rates
    $(\varpi_e, \varpi_i, \varpi_p, \varpi_h)$, smoothness, and exact total-rate conservation
    $\sum_{i=1}^8 F_i(X) = 0$.
- **Section 4 — Qualitative Analysis**:
  - Feasible region $\Omega = \{X \in \mathbb{R}_+^8 : \sum_{i=1}^8 X_i \le N\}$, matrix
    splitting $F(X) = \frac{S}{N} A_1 X + A_2 X$, linear growth on $\Omega$, global unclamped
    existence, uniqueness, nonnegativity, and strict positivity on $\mathbb{R}_+^8$ for all
    incommensurate orders $\alpha_i \in (0, 1]$ (via
    `PaperLib.Analysis.IntegralEquation.Volterra.FractionalPositivity`), commensurate and
    integer-order $\Omega$-invariance, and the incommensurate $\Omega$-exit disproof
    (Theorem 4.1).
  - Theorem 4.2 and Remark 1: Basic reproduction number (equation (9))
    $$\mathcal{R}_0 = \frac{\beta \rho_1 (\gamma_a l + \varpi_h)}{\varpi_h \varpi_i} + \frac{\rho_2 (\beta \gamma_a l + \beta' \varpi_h)}{\varpi_h \varpi_p} + \frac{\beta'' (1 - \rho_1 - \rho_2)}{\delta_a},$$
    invertibility and determinant of the $5 \times 5$ transition matrix $V$, explicit structure and
    trace of the next-generation matrix $F V^{-1}$, spectral radius theorem
    $\rho(F V^{-1}) = \mathcal{R}_0$, Hurwitz stability threshold, and strict increase of
    $\mathcal{R}_0$ due to asymptomatic transmission.
  - Theorem 4.3: Disease-free equilibrium $DFE = (N, 0, 0, 0, 0, 0, 0, 0)$ and disease-free
    equilibrium manifold $\mathcal{E}_{\mathrm{DF}} = \{X \in \Omega : E = I = P = A = H = 0\}$,
    Lyapunov function $V = b_0 E + b_1 I + b_2 P + b_3 A + b_4 H$, exact cancellation of the
    $(I, P, A, H)$ coefficients, fractional Lyapunov dissipation bound
    ${}^C D^\alpha V(t) \le \kappa \delta_a \varpi_i \varpi_p \varpi_h (\mathcal{R}_0 - 1) E(t) \le 0$
    for $\mathcal{R}_0 < 1$, formal disproofs of global/local attractivity of the isolated point
    $DFE$, and repaired exponential convergence of all infected compartments and trajectories to
    $\mathcal{E}_{\mathrm{DF}}$.
  - Lemma 4.4, Theorem 4.5, and Theorem 4.6:
    coordinatewise self-dependency Lipschitz bounds $\Sigma_1, \dots, \Sigma_6$ and $\Sigma$,
    counterexamples and repaired coupled Lipschitz bounds on $\Omega$ and $[0, R]^8$, Picard
    contraction and global unclamped existence/uniqueness/positivity for the COVID-19 system, and
    Ulam–Hyers / generalized Ulam–Hyers stability with constant $\Sigma_G$ both on $\Omega$ and
    on unclamped bounded boxes $[0, R]^8$.
- **Section 5 — Model Variants, RMSD, and Sensitivity Analysis of $\mathcal{R}_0$**:
  - Portugal initial conditions (Section 5, equation (27)), submodel specifications M1, FM1, M2, FM2, M3,
    FM3 (Table 2 and Summary Box) including $P = 0$ and $A = 0$
    trajectory invariance, root mean square deviation (RMSD) properties and Table 2 error rankings,
    and Subsection 5.1 forward normalized sensitivity indices
    $\mathcal{S}_{\mathcal{P}}^{\mathcal{R}_0} = \frac{\partial \mathcal{R}_0}{\partial \mathcal{P}} \frac{\mathcal{P}}{\mathcal{R}_0}$
    across all parameters (closed-form derivatives, sign theorems, Euler homogeneity laws, Table 3
    rankings, and the Table 3 $\delta_a$ discrepancy).
  - Empirical time-series data fitting via Hamiltonian Monte Carlo (`Turing.jl`) and numerical
    predictor-corrector trajectories (`FdeSolver.jl`) in Subsection 5.2 are numerical simulations;
    all analytical formulas, parameter tables, RMSD comparisons, and sensitivity rankings from
    Section 5 are formalized.

## Refuted Key Results

Under all standing and local hypotheses of `arXiv:2501.03428v1`, the following compiled claims
cannot hold as stated and are formalized via public standard-Lean-axiom refutation theorems
paired with standing-hypothesis non-vacuity witnesses:

- **Theorem 4.1 (`Khalighi_Lahti_Ndairou_Rashkov_Torres-rv.tex:424-428`, `arXiv:2501.03428v1`) — Incommensurate $\Omega$-Invariance**: refuted by `Papers.arxiv_2501_03428.theorem4_1_not_feasibleRegion_invariant` (with constructive exit `Papers.arxiv_2501_03428.errata_theorem4_1_exists_incommensurate_volterra_exits_feasibleRegion` and `Papers.arxiv_2501_03428.errata_theorem4_1_concrete_incommensurate_exit`; standing-hypothesis non-vacuity: `Papers.arxiv_2501_03428.theorem4_1_standing_hypotheses_nonvacuous`). Repaired scope: global existence, uniqueness, nonnegativity, and strict positivity on $\mathbb{R}_+^8$ hold for all $\alpha_i \in (0, 1]$ (`Papers.arxiv_2501_03428.existsUnique_global_covid_volterra_solution`, `Papers.arxiv_2501_03428.covid_volterra_mem_nonnegOrthant`, `Papers.arxiv_2501_03428.covid_volterra_pos_of_pos_init`), and $\Omega$-invariance holds for commensurate orders $\alpha_0 \in (0, 1]$ (`Papers.arxiv_2501_03428.existsUnique_commensurate_covid_volterra_mem_feasibleRegion`) and integer order $\alpha = 1$ (`Papers.arxiv_2501_03428.existsUnique_ode_solution_mem_feasibleRegion`).
- **Theorem 4.3 (`Khalighi_Lahti_Ndairou_Rashkov_Torres-rv.tex:555-558`, `arXiv:2501.03428v1`) — Global Asymptotic Stability of the Isolated Point $DFE$ when $\mathcal{R}_0 < 1$**: refuted by `Papers.arxiv_2501_03428.theorem4_3_dfe_not_globally_asymptotically_stable`, `Papers.arxiv_2501_03428.theorem4_3_dfe_not_globally_asymptotically_stable_fractional`, and `Papers.arxiv_2501_03428.theorem4_3_dfe_not_locally_attracting_on_simplex` (from `Papers.arxiv_2501_03428.errata_theorem4_3_stationary_equilibrium_ne_dfe`; standing-hypothesis non-vacuity: `Papers.arxiv_2501_03428.theorem4_3_standing_hypotheses_nonvacuous`). Repaired scope: global exponential extinction of all five infected compartments $(E, I, P, A, H)$ and convergence of every trajectory in $\Omega$ to the disease-free manifold $\mathcal{E}_{\mathrm{DF}}$ (`Papers.arxiv_2501_03428.ode_infected_tendsto_zero_of_R0_lt_one`, `Papers.arxiv_2501_03428.ode_exists_limit_in_diseaseFreeManifold_of_R0_lt_one`, `Papers.arxiv_2501_03428.volterra_riemannLiouvilleIntegral_perturbedLyapunovV_le`).
- **Lemma 4.4 (`Khalighi_Lahti_Ndairou_Rashkov_Torres-rv.tex:652-674`, `arXiv:2501.03428v1`) — Full Coupled Lipschitz Bound with Diagonal Constant $\Sigma$**: refuted by `Papers.arxiv_2501_03428.lemma4_4_not_coupled_lipschitz_with_sigmaMax`, `Papers.arxiv_2501_03428.errata_lemma4_4_coupled_lipschitz_counterexample`, `Papers.arxiv_2501_03428.errata_lemma4_4_exposed_variation_exceeds_sigma2`, and `Papers.arxiv_2501_03428.errata_lemma4_4_susceptible_variation_boxCube` (standing-hypothesis non-vacuity: `Papers.arxiv_2501_03428.lemma4_4_standing_hypotheses_nonvacuous`). Repaired scope: exact diagonal self-dependency bounds in equations (14)–(16) (`Papers.arxiv_2501_03428.norm_diagVariation_le_sigmaMax`) and repaired full coupled Lipschitz bounds on $\Omega$ and $[0, R]^8$ (`Papers.arxiv_2501_03428.lipschitzOnWith_covidVectorField_feasibleRegion`, `Papers.arxiv_2501_03428.lipschitzOnWith_covidVectorField_boxCube`).

All downstream results in Section 4 — Theorem 4.5 (`Papers.arxiv_2501_03428.theorem4_5_covid_existsUnique_positive_volterra`) and Theorem 4.6 (`Papers.arxiv_2501_03428.covid_generalized_ulamHyers_stability_of_nonneg`, `Papers.arxiv_2501_03428.covid_generalized_ulamHyers_stability_of_caputo`, `Papers.arxiv_2501_03428.covid_feasible_generalized_ulamHyers_stability`) — are formalized in full without relying on incommensurate $\Omega$-invariance or the underestimated constant $\Sigma$.

## Formalization Notes

All notes below are documented under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) relative to `Khalighi_Lahti_Ndairou_Rashkov_Torres-rv.tex` (`arXiv:2501.03428v1`):

1. **Theorem 2.3 (`Khalighi_Lahti_Ndairou_Rashkov_Torres-rv.tex:219-235`)**:
   In the non-autonomous case, measurability/continuity in $t$ together with pointwise-in-$t$
   differentiability in $x$ and global linear growth does not rule out non-uniqueness without joint
   regularity of $\partial_x f(t, x)$ on $[0, \infty) \times \mathbb{R}^n$
   (`errata_theorem2_3_nonautonomous_nonuniqueness`). Adding uniform-on-compacts continuity of
   $\partial_x f(t, x)$ (`existsUnique_global_incommensurateVolterraSolution_of_continuous_fderiv`)
   or autonomous $C^1$ regularity (`existsUnique_global_incommensurateVolterraSolution_of_contDiff`)
   establishes global existence and uniqueness on $[0, +\infty)$.
2. **Theorem 4.1 (`Khalighi_Lahti_Ndairou_Rashkov_Torres-rv.tex:424-495`)**:
   The proof's linear growth inequality $\|F(X)\| \le \|A_1 X\| + \|A_2 X\|$ holds on $\{|S| \le N\}$
   (and $\Omega$), not on unrestricted $\mathbb{R}^8$
   (`errata_theorem4_1_no_global_linear_growth_on_univ`), and incommensurate orders with
   $0 < \alpha_E < \alpha_S$ can cause $\sum_i X_i(t) > N$ for small $t > 0$
   (`Papers.arxiv_2501_03428.theorem4_1_not_feasibleRegion_invariant`,
   `Papers.arxiv_2501_03428.errata_theorem4_1_exists_incommensurate_volterra_exits_feasibleRegion`,
   `Papers.arxiv_2501_03428.errata_theorem4_1_concrete_incommensurate_exit`). Global existence,
   uniqueness, nonnegativity, and positivity on $\mathbb{R}_+^8$ still hold unconditionally via the
   monotone-susceptible positivity argument and
   `PaperLib.Analysis.IntegralEquation.Volterra.FractionalPositivity`.
3. **Theorem 4.3 (`Khalighi_Lahti_Ndairou_Rashkov_Torres-rv.tex:555-645`)**:
   Because model (6) has no demographic inflow into $S$ and no outflow from $R$ or $F$, every
   point on $\mathcal{E}_{\mathrm{DF}} = \{(S, 0, 0, 0, 0, 0, R, F) \in \Omega\}$ is a stationary
   equilibrium (`errata_theorem4_3_stationary_equilibrium_ne_dfe`). Thus trajectories starting with
   $R(0) > 0$ or $F(0) > 0$ remain bounded away from $DFE$, while the perturbed strict Lyapunov
   function drives all infected compartments $(E, I, P, A, H)$ exponentially to $0$ and every
   trajectory in $\Omega$ to a limit in $\mathcal{E}_{\mathrm{DF}}$.
4. **Lemma 4.4 (`Khalighi_Lahti_Ndairou_Rashkov_Torres-rv.tex:652-717`)**:
   Equations (14)–(16) vary one coordinate at a time and yield the diagonal
   bound $\|\Delta_{\mathrm{diag}}(X, X^*)\| \le \Sigma \|X - X^*\|$
   (`norm_diagVariation_le_sigmaMax`); for coupled variations on $\Omega$, the full Lipschitz ratio
   can exceed $\Sigma$ (`errata_lemma4_4_coupled_lipschitz_counterexample`), and is bounded by
   $L_{\Omega} = 4\|A_1\| + \|A_2\|$ (`lipschitzOnWith_covidVectorField_feasibleRegion`) and
   $(4R/N)\|A_1\| + \|A_2\|$ on $[0, R]^8$ (`lipschitzOnWith_covidVectorField_boxCube`).
5. **Table 3 (`Khalighi_Lahti_Ndairou_Rashkov_Torres-rv.tex:1105-1127`)**:
   Because $\mathcal{R}_0$ depends on $\beta''$ and $\delta_a$ solely through $\beta'' / \delta_a$,
   the exact elasticity identity
   $\mathcal{S}_{\beta''}^{\mathcal{R}_0} + \mathcal{S}_{\delta_a}^{\mathcal{R}_0} = 0$ holds
   whenever $\delta_a \ne 0$ (`sensitivityBetaDoublePrime_add_deltaA`). The printed Table 3 entries
   for $\mathcal{S}_{\delta_a}^{\mathcal{R}_0}$ (`-0.3415, -0.3674, -0.4403, -0.4096`) differ from
   $-\mathcal{S}_{\beta''}^{\mathcal{R}_0}$ by more than $0.20$ and invert the calibrated ranking
   between $\delta_a$ and $\rho_2$ in M3 and FM3
   (`errata_table3_deltaA_contradicts_exact_identity`,
   `errata_table3_printed_row_deltaA_violates_sum_rule`).

## Section-to-Module Mapping

| Paper Section / Topic | Lean Module | Main Contents |
| :--- | :--- | :--- |
| Fractional Volterra Positivity (shared library) | `PaperLib/Analysis/IntegralEquation/Volterra/FractionalPositivity.lean` | Mittag–Leffler resolvent integral operator $R_{\alpha, M}$, resolvent identity, nonnegativity and strict positivity for damped fractional Volterra equations |
| Section 3 & Section 4 ($\Omega$, $A_1, A_2$) | `Papers/arxiv_2501_03428/Defs.lean` | `CovidParams`, `IsValid`, `IsNonneg`, `forceOfInfection`, `covidVectorField`, `sum_covidVectorField_eq_zero`, `feasibleRegion`, `matrixA1`, `matrixA2`, `lipschitzOnWith_covidVectorField_boxCube` |
| Section 2 Part 1 (Def. 2.1, Lemma 2.2) | `Papers/arxiv_2501_03428/FractionalCalculus.lean` | `incommensurateCaputoDeriv`, `gamma_one_sub_eq_integral`, `tendsto_incommensurateCaputoDeriv_nhdsLT_one`, `fractional_gronwall_inequality`, `gronwallAmplification` |
| Section 2 Part 2 (Thm. 2.3) | `Papers/arxiv_2501_03428/FractionalPreliminaries.lean` | `incommensurateVolterraOp`, Caputo–Volterra equivalence, `existsUnique_global_incommensurateVolterraSolution_of_locallyLipschitz` / `_of_contDiff`, `theorem2_3_nondegenerate_witness`, `errata_theorem2_3_nonautonomous_nonuniqueness` |
| Section 4 Part 1 (Thm. 4.1–4.2, Remark 1) | `Papers/arxiv_2501_03428/ModelAndReproduction.lean` | Global unclamped COVID-19 existence/positivity, commensurate/ODE $\Omega$-invariance, Thm. 4.1 $\Omega$-invariance disproof, `basicReproductionNumber`, $5 \times 5$ matrices $F, V$, spectral radius $\rho(F V^{-1}) = \mathcal{R}_0$, Remark 1 |
| Section 4 Part 2 (Thm. 4.3) | `Papers/arxiv_2501_03428/DiseaseFreeStability.lean` | `diseaseFreeEquilibrium`, `diseaseFreeManifold`, `lyapunovV`, formal disproofs of isolated $DFE$ stability, perturbed strict Lyapunov exponential convergence to $\mathcal{E}_{\mathrm{DF}}$ |
| Section 4 Part 3 (Lemma 4.4, Thm. 4.5–4.6) | `Papers/arxiv_2501_03428/UlamHyersStability.lean` | Clamped bridge, `sigma1`..`sigmaMax`, diagonal bounds, Lemma 4.4 counterexamples & coupled bounds, Picard contraction & unclamped positivity (Thm. 4.5), Ulam–Hyers stability on $\Omega$ & $[0, R]^8$ (Thm. 4.6) |
| Section 5 | `Papers/arxiv_2501_03428/SensitivityAndModels.lean` | Portugal initial state, Table 1 & Table 2 parameters, $P = 0$ / $A = 0$ invariance, `rmsd` rankings, Subsection 5.1 sensitivity indices, sign/homogeneity laws, Table 3 rankings & $\delta_a$ discrepancy |
| Umbrella | `Papers/arxiv_2501_03428.lean` | Public re-export of all 7 paper modules |
