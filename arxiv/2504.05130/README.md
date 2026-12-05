# Formalization of `arXiv:2504.05130v1`

## Formalization Notes

The notes below record formalization notes identified in Xin Liu, *"Viscous pressureless flows with
free boundary in one space dimension: The constant viscosity case"* (`arXiv:2504.05130v1`,
`main.tex`), together with their machine-checked counterexamples in
`Papers/arxiv_2504_05130/ErrataCounterexamples.lean` and the amended statements proved in the Lean
formalization.

### 1. Omitted Initial Thermal Gradient Term $\|\Theta_x(0)\|_{L^2}^2$ in Eq. `(3.30)`

- **Location in `main.tex`**: Section 3.3, line 623 (Eq. `(3.30)`, thermal gradient bound).
- **Source equation**: After integrating
  $$\frac{d}{dt}\|\Theta_x(t)\|_{L^2}^2 = 2\int_{-1}^1 \Theta_x \Theta_{xt}\,dx \le
  \int_{-1}^1 \Theta_x^2\,dx + \int_{-1}^1 \Theta_{xt}^2\,dx$$
  against $e^{\mathfrak{c}_1 t}$ on $[0, t]$, Eq. `(3.30)` writes
  $$e^{\mathfrak{c}_1 t}\|\Theta_x(t)\|_{L^2}^2 \le (\mathfrak{c}_1 + 1)\int_0^t
  e^{\mathfrak{c}_1 s}\bigl(\|\Theta_x(s)\|_{L^2}^2 + \|\Theta_{xt}(s)\|_{L^2}^2\bigr)\,ds \le
  (\mathfrak{c}_1 + 1)\mathcal{E}(t),$$
  omitting the boundary evaluation at $s = 0$, namely $+\|\Theta_x(0)\|_{L^2}^2$, from the
  Fundamental Theorem of Calculus. Note that $\mathcal{E}(0) = \mathcal{E}_0$ in Eq. `(3.26)` only
  contains $\int \rho_0(v_0^2 + v_t(0)^2 + \Theta_0^2 + \Theta_t(0)^2)\,dx$ and does **not**
  include $\|\Theta_x(0)\|_{L^2}^2$; evaluating Eq. `(3.30)` at $t = 0$ yields the false inequality
  $\|\Theta_x(0)\|_{L^2}^2 \le 0$ whenever $\Theta_0 \not\equiv 0$ (since $\Theta_0(\pm 1) = 0$).
- **Machine-checked counterexample**: `erratum_eq_3_30_false_at_zero` in
  `Papers/arxiv_2504_05130/ErrataCounterexamples.lean` proves on the explicit Dirichlet initial
  profile $\Theta_0(x) = \sin^2(k\pi x)$ (`oscillatoryDirichletTemp`, satisfying
  $\Theta_0(\pm 1) = 0$ and $\|\Theta_x(0)\|_{L^2}^2 > 0$) that the literal inequality of
  Eq. `(3.30)` fails at $t = 0$.
- **Amended formalization**: `LagrangianNSFSol.exp_thetax_l2_le_nsfTotalEnergy_of_le` in
  `Papers/arxiv_2504_05130/AlmostPressurelessCollecting.lean` retains the exact initial term
  `initialTempGradEnergy` ($G_0 = \int_{-1}^1 \Theta_x(x, 0)^2\,dx$):
  $$e^{\mathfrak{c}_1 t}\|\Theta_x(t)\|_{L^2}^2 \le \|\Theta_x(0)\|_{L^2}^2 +
  (\mathfrak{c}_1 + 1)\,\mathcal{E}(T),$$
  and threads $G_0$ explicitly through the bootstrap threshold `nsfThresholdM` and sublevel-uniform
  bound `nsfSublevelThresholdM`.

### 2. Sign Typo in the Exponential Integrand of Eq. `(3.36)`

- **Location in `main.tex`**: Section 3.3, line 667 (Eq. `(3.36)`, bootstrap closure integral).
- **Source equation**: Substituting the exponential decay $e^{\mathfrak{c}_1 s}\|\Theta_x(s)\|_{L^2}^2
  \le C$ (i.e., $\|\Theta_x(s)\|_{L^2} \le C^{1/2} e^{-\mathfrak{c}_1 s / 2}$) into the bootstrap
  integral $\frac{1}{\mu M^2}\int_0^T \rho_0 \Theta\,ds$, Eq. `(3.36)` prints a positive exponent
  $e^{+\mathfrak{c}_1 s / 2}$ in the middle display while evaluating it as the convergent integral of
  $e^{-\mathfrak{c}_1 s / 2}$:
  $$\sup_{-1 \le x \le 1}\frac{1}{\mu M^2}\int_0^T \rho_0(x)\,\Theta(x, s)\,ds \le
  \frac{C(\text{initial data})}{M^2}\int_0^T e^{\mathfrak{c}_1 s / 2}\,ds \le
  \frac{C(\text{initial data})}{M^2} < 1.$$
  For $\mathfrak{c}_1 > 0$, $\int_0^T e^{+\mathfrak{c}_1 s / 2}\,ds =
  \frac{2}{\mathfrak{c}_1}(e^{\mathfrak{c}_1 T / 2} - 1) \to +\infty$ as $T \to \infty$, which
  cannot be uniformly bounded in $T$.
- **Machine-checked counterexample**: `erratum_eq_3_36_pos_exp_unbounded` in
  `Papers/arxiv_2504_05130/ErrataCounterexamples.lean` proves that for every $\mathfrak{c}_1 > 0$
  and $B \in \mathbb{R}$, there exists $T \ge 0$ with $\int_0^T e^{\mathfrak{c}_1 s / 2}\,ds > B$.
- **Amended formalization**: `LagrangianNSFSol.nsf_global_apriori_and_energy` in
  `Papers/arxiv_2504_05130/AlmostPressurelessClosure.lean` uses the true decaying integrand
  $e^{-(\mathfrak{c}_1 / 2) s}$ with uniform integral bound
  $\int_0^T e^{-(\mathfrak{c}_1 / 2) s}\,ds \le 2 / \mathfrak{c}_1$.

### 3. Omitted Time Factor $t$ in $e^{\mathfrak{c}_1 t}$ in Eq. `(3.25)`

- **Location in `main.tex`**: Section 3.3, lines 564–565 (Eq. `(3.25)`, definition of $\mathcal{E}(t)$).
- **Source equation**: The first two instantaneous summands of $\mathcal{E}(t)$ are printed with
  constant factor $e^{\mathfrak{c}_1}$ while the third and fourth instantaneous summands carry
  $e^{\mathfrak{c}_1 t}$:
  $$\mathcal{E}(t) := \sup_{0 \le s \le t}\Bigl\{e^{\mathfrak{c}_1}\!\int \rho_0 |v|^2 +
  e^{\mathfrak{c}_1}\!\int \rho_0 |v_t|^2 + e^{\mathfrak{c}_1 t}\!\int \rho_0 |\Theta|^2 +
  e^{\mathfrak{c}_1 t}\!\int \rho_0 |\Theta_t|^2\Bigr\} + \int_0^t e^{\mathfrak{c}_1 s}(\cdots)\,ds.$$
  Moreover, inside $\sup_{0 \le s \le t}$, the weight must be evaluated at the running time $s$
  ($e^{\mathfrak{c}_1 s}$), otherwise at $t = 0$ we would have $e^{\mathfrak{c}_1} \ne 1$ (violating
  Eq. `(3.26)`, $\mathcal{E}(0) = \mathcal{E}_0$) and an unweighted velocity term could not control
  $e^{\mathfrak{c}_1 s}\|v_x(s)\|_{L^\infty}^2$ in Eqs. `(3.28)`–`(3.32)`.
- **Machine-checked counterexample**: `erratum_eq_3_25_missing_t_fails` in
  `Papers/arxiv_2504_05130/ErrataCounterexamples.lean` proves both that $e^{\mathfrak{c}_1} \ne 1$
  for $\mathfrak{c}_1 > 0$ (contradicting $\mathcal{E}(0) = \mathcal{E}_0$ for non-zero initial
  velocity) and that $e^{\mathfrak{c}_1}$ fails to dominate $e^{\mathfrak{c}_1 t}$ on $[0, \infty)$.
- **Amended formalization**: `LagrangianNSFSol.nsfTotalEnergy` in
  `Papers/arxiv_2504_05130/AlmostPressurelessCollecting.lean` weights all four instantaneous
  components uniformly by $e^{\mathfrak{c}_1 t}$ (satisfying `nsfTotalEnergy_zero : E(0) = E_0`),
  and all estimates in `AlmostPressurelessCollecting.lean`, `AlmostPressurelessEulerian.lean`, and
  `AlmostPressurelessClosure.lean` prove $\sup_{0 \le s \le T} \mathcal{E}(s) \le B_{\mathcal{E}}$.

### 4. Exponential Initial-Data Prefactors in Eqs. `(1.6)`, `(1.12)`, and `(3.28)`–`(3.34)`

- **Location in `main.tex`**: Theorem 1 Eq. `(1.6)` (line 113), Section 2.2 Eq. `(2.10)` (line 260),
  Section 2.3 Eq. `(2.17)` (line 327), Theorem 2 Eq. `(1.12)` (line 154), and Section 3.3 Eqs.
  `(3.28)`–`(3.34)` (lines 606–617, 636, 650).
- **Source equations**:
  1. In Section 2.2 Eq. `(2.10)`, the Jacobian bound constant $c_1 = \exp\bigl(\frac{C}{\mu}
     \sqrt{\mathcal{M}_0 \mathcal{K}_0}\bigr)$ depends exponentially on $\sqrt{\mathcal{K}_0}$, and
     in Section 2.3 Eq. `(2.17)` Grönwall's inequality on $\int_0^\infty \|v_x\|_{L^2}^2\,dt \le
     \frac{c_1}{2\mu}\|u_0\|_{L^2}^2$ introduces an additional factor
     $\exp(C c_1^6 \mathcal{M}_0 \mathcal{K}_0 / \mu^2)$.
  2. Similarly, in Section 3.3 Eq. `(3.28)`, applying Grönwall's inequality on
     $e^{\mathfrak{c}_1 t}\|v_t(t)\|_{L^2}^2$ against the integrable coefficient $\mathfrak{c}_2
     \|v_x(t)\|_{L^2}^2$ (whose integral is $\le \frac{\mathfrak{c}_2}{\mathfrak{c}_1}\mathcal{E}_0$)
     produces the exponential factor $A_0 = \exp\bigl(\frac{\mathfrak{c}_2}{\mathfrak{c}_1}
     \mathcal{E}_0\bigr)$, not a polynomial constant independent of $\mathcal{E}_0$.
  Consequently, a single constant $C$ independent of initial data cannot satisfy $< C\mathfrak{E}_0$
  or $< C(\mathfrak{E}_0 + \mathfrak{E}_1 + \mathfrak{E}_0^3 + \mathfrak{E}_1^3)$ globally as
  $\mathfrak{E}_0 \to +\infty$; rather, the polynomial scaling holds **uniformly on every bounded
  initial-data sublevel set** ($\mathfrak{E}_0, \mathfrak{E}_1 \le E_{\max}$,
  $0 < \rho_{\min} \le \rho_0 \le \rho_{\max}$, and bounded initial spatial gradients).
- **Machine-checked counterexample**: `erratum_exponential_not_polynomial_bounded` in
  `Papers/arxiv_2504_05130/ErrataCounterexamples.lean` constructs the explicit linear ODE family
  $y'(t) = k(t)\,y(t)$ with $y(0) = E_0$ and $\int_0^1 k(t)\,dt = \alpha E_0$ ($\alpha > 0$),
  proving $y(1) = E_0 e^{\alpha E_0}$ and showing that **no** data-independent constant $C$ can
  satisfy $y(1) \le C(E_0 + E_0^3)$ for all $E_0 > 0$.
- **Amended formalization**:
  - `thm_pressureless_uniform` in `Papers/arxiv_2504_05130/PressurelessUniquenessAndTheorem.lean`
    and `thm_almost_pressureless_uniform` in `Papers/arxiv_2504_05130/AlmostPressurelessTheorem.lean`
    quantify $M_0 \ge 1$, $C_{\mathrm{len}} > 0$, and $C > 0$ **outside** the solution and initial
    energies $(\mathfrak{E}_0, \mathfrak{E}_1)$ uniformly over every bounded initial-data sublevel
    class, preserving genuine homogeneous polynomial scaling (including cold flows
    $\mathfrak{E}_1 = 0$, with zero $+1$ padding in `nsfEnergyBound` and zero $1/\mathfrak{E}_0$
    factors in `nsfEnergyPolyConst`).

### 5. Standard PDE Local-to-Global Existence Theory (Section 1.2, Lines 170–171)

- **Scope note**: As explicitly stated by the author in Section 1.2 (lines 170–171 of `main.tex`),
  the paper omits local-in-time existence proofs by citing standard parabolic/hyperbolic PDE theory
  (Evans, *Partial Differential Equations*, 2010) and proves the global *a priori* bounds. In this
  formalization:
  - Global **uniqueness** of strong solutions is proved in full in Lean in both Lagrangian and
    Eulerian coordinates for both systems (`LagrangianPressurelessSol.unique`,
    `EulerianPressurelessSol.unique_of_trajectory` in `PressurelessUniquenessAndTheorem.lean`;
    `LagrangianNSFSol.unique`, `EulerianNSFSol.unique_of_trajectory` in
    `AlmostPressurelessUniqueness.lean`), without citing external axioms.
  - Non-trivial **existence** of global strong moving-boundary solutions with spatially
    inhomogeneous, time-dependent density ($\rho_y \not\equiv 0$, $\rho_t \not\equiv 0$,
    $\dot a = \dot b = u_c$) is established explicitly via `inhomogeneousTranslatingEulerianSol` and
    `inhomogeneousTranslatingNSFSol`, instantiated directly in `inhomogeneousTranslating_satisfies_thm1`
    and `inhomogeneousTranslatingNSF_satisfies_thm2`.

## Source & Attribution

- **Title**: *Viscous pressureless flows with free boundary in one space dimension: The constant viscosity case*
- **Author(s)**: Xin Liu (Texas A&M University)
- **Copyright**: Copyright © 2025 Xin Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.05130 (`arXiv:2504.05130v1`); arXiv math.AP (submitted April 7, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Scope and Mathematical Fidelity

This formalization covers all analytical sections and results of `arXiv:2504.05130v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Section 1.2 & Section 2 (Viscous pressureless flow with constant viscosity $\mu > 0$)**:
   - Eulerian free-boundary system (`EulerianPressurelessSol`), Galilean transformation
     invariance (`galileanShift`, Remark 1(ii)), and Lagrangian particle trajectory bridge
     (`LagrangianTrajectoryMap`, `toLagrangianRegularSol`).
   - Global **uniqueness** of strong solutions in both Lagrangian (`LagrangianPressurelessSol.unique`)
     and Eulerian (`EulerianPressurelessSol.unique_of_trajectory`) coordinates via coupled
     velocity–Jacobian Grönwall estimates.
   - Basic energy dissipation (`energy_deriv`, `energy_integral_bound`), logarithmic Jacobian
     bounds $1/c_1 \le \eta_x(x, t) \le c_1$ (`jacobian_bounds`), exponential kinetic energy
     decay (`kinetic_energy_exp_decay`), and exact terminal domain-length convergence
     `tendsto_domain_length` (Eq. `(1.4)`).
   - Global $H^1$ and $H^2$ regularity (`vx_l2_exp_decay`, `etaxx_l2_bound`, `vxx_l2_exp_decay`,
     `weighted_vxt_l2_integral_bound`), sublevel-uniform **Theorem 1** (`thm_pressureless_uniform`,
     Theorem 1 and Eq. `(1.5)`), per-solution `thm_pressureless`, and general-momentum Galilean
     corollary `thm_pressureless_general`.
   - Spatially inhomogeneous, time-dependent, moving-boundary witness
     `inhomogeneousTranslatingEulerianSol` ($\rho_0(x) = \rho_c + \delta(1 - x^2)^2$,
     $\Omega(t) = (-1 + u_c t, 1 + u_c t)$) instantiated in `inhomogeneousTranslating_satisfies_thm1`.

2. **Section 1.2 & Section 3 (Almost-pressureless Navier–Stokes–Fourier flow)**:
   - Eulerian free-boundary Navier–Stokes–Fourier system (`EulerianNSFSol`), Galilean shift
     invariance (`EulerianNSFSol.galileanShift`, `galileanShift_zero_momentum`), hypersonic
     temperature rescaling $\widetilde{\theta} = \theta / M^2$ (`rescaledTemperature`,
     Remark 2(iii)), Lagrangian formulation (`LagrangianNSFSol`), and trajectory bridge
     (`NSFLagrangianTrajectoryMap`, `toLagrangianNSFSol`).
   - Global **uniqueness** of strong solutions to the coupled Navier–Stokes–Fourier free-boundary
     system in both Lagrangian (`LagrangianNSFSol.unique`) and Eulerian
     (`EulerianNSFSol.unique_of_trajectory`) coordinates via a coupled $(\delta v, \delta\eta_x,
     \delta\Theta)$ parabolic–hyperbolic energy functional.
   - Variation-of-constants Jacobian bounds (`jacobian_bounds_of_apriori`), acceleration
     ($v_t$), temperature ($\Theta$), and temperature-rate ($\Theta_t$) differential inequalities
     and Grönwall bounds (`nsf_velocity_energy_bound`, `nsf_accel_energy_bound`,
     `nsf_theta_energy_bound`, `nsf_thetat_energy_bound`).
   - Nonlinear master energy inequality (`nsf_master_energy_ineq`), homogeneous energy ceiling
     `nsfEnergyBound` ($B_{\mathcal{E}} = 2 C_{\mathrm{master}}(\mathcal{E}_0 + \mathcal{E}_0^3)$),
     global continuity bootstrap (`nsf_global_apriori_and_energy`), higher-order $H^2$ bounds
     (`etaxx_l2_bound`, `vxx_l2_exp_decay`, `Thetaxx_l2_exp_decay`), sublevel-uniform **Theorem 2**
     (`thm_almost_pressureless_uniform`, Theorem 2 and Eq. `(1.8)`) including cold flows
     $\mathfrak{E}_1 = 0$, per-solution `thm_almost_pressureless`, and general-momentum Galilean
     corollary `thm_almost_pressureless_general`.
   - Spatially inhomogeneous moving-boundary witness `inhomogeneousTranslatingNSFSol`
     instantiated in `inhomogeneousTranslatingNSF_satisfies_thm2`, structural non-stationarity under
     positive interior temperature (`positive_temp_forces_nonstationary_velocity`), and positive
     interior temperature heat-conduction mode (`hypersonicHeatTemp_positive_and_hypersonic_limit`).

3. **Section 4 (Appendix: Self-similar solutions for degenerate viscosity $\mu = \rho^\alpha$)**:
   - Self-similar ansatz $\eta(x, t) = \sigma(t) x$ (`SelfSimilarScaling`), ODE reduction
     (`selfSimilar_ode_iff_momentum`), and the small-energy stationary asymptotic vs. large-energy
     linear-in-time dispersion dichotomy across $\alpha > 1$, $\alpha = 1$, and $0 < \alpha < 1$.

4. **Formalization notes & Counterexamples (`## Formalization Notes`, `ErrataCounterexamples.lean`)**:
   - Machine-checked counterexamples and corrected theorem links for Equations `(3.25)`, `(3.30)`,
     `(3.36)`, and the exponential Grönwall constant dependence on unbounded initial-energy sets.

As noted in Section 1.2 of the paper, general local-in-time existence of strong solutions for
arbitrary smooth initial data follows from standard parabolic/hyperbolic PDE theory (Evans, 2010);
see `## Formalization Notes` Section 5 for details.

## Section-to-Module Mapping

| Paper Section / References | Lean Module | Key Declarations |
| --- | --- | --- |
| Analytic prerequisites | `Papers/arxiv_2504_05130/CalculusTools.lean` | `integral_mul_deriv_Icc`, `sq_integral_mul_le_integral_sq_mul`, `dirichlet_poincare_Icc`, `gronwall_exp_inhomog_of_deriv_le`, `bootstrap_lt_of_continuousOn` |
| Sec. 1.2, 2.1–2.2 (System `(1.1)`, Eqs. `(2.4)`–`(2.15)`) | `Papers/arxiv_2504_05130/PressurelessLagrangian.lean` | `LagrangianPressurelessSol`, `jacobian_bounds`, `kinetic_energy_exp_decay`, `tendsto_domain_length` |
| Sec. 2.3 (Eqs. `(2.16)`–`(2.26)`) | `Papers/arxiv_2504_05130/PressurelessRegularity.lean` | `LagrangianPressurelessRegularSol`, `vx_l2_exp_decay`, `etaxx_l2_bound`, `vxx_l2_exp_decay` |
| Sec. 1.2, 2.1 (Eulerian bridge & witnesses) | `Papers/arxiv_2504_05130/PressurelessEulerian.lean` | `EulerianPressurelessSol`, `galileanShift`, `LagrangianTrajectoryMap`, `inhomogeneousTranslatingEulerianSol` |
| Sec. 1.2, 2.3 (Theorem 1, uniqueness) | `Papers/arxiv_2504_05130/PressurelessUniquenessAndTheorem.lean` | `LagrangianPressurelessSol.unique`, `EulerianPressurelessSol.unique_of_trajectory`, `thm_pressureless_uniform`, `thm_pressureless_general`, `inhomogeneousTranslating_satisfies_thm1` |
| Sec. 3.1–3.2 (System `(3.2)`, Eqs. `(3.3)`–`(3.12)`) | `Papers/arxiv_2504_05130/AlmostPressurelessEstimates.lean` | `LagrangianNSFSol`, `jacobian_bounds_of_apriori` |
| Sec. 3.2 (Eqs. `(3.13)`–`(3.19)`) | `Papers/arxiv_2504_05130/AlmostPressurelessAccel.lean` | `vxSupBound`, `vt_l2_diff_ineq`, `exp_vxSupBound_le` |
| Sec. 3.2 (Eqs. `(3.20)`–`(3.26)`) | `Papers/arxiv_2504_05130/AlmostPressurelessThermal.lean` | `theta_l2_diff_ineq`, `thetat_l2_diff_ineq`, `thetat_gronwall_bound` |
| Sec. 3.3 (Eqs. `(3.27)`–`(3.35)`) | `Papers/arxiv_2504_05130/AlmostPressurelessCollecting.lean` | `nsfTotalEnergy`, `nsfInitialEnergy`, `exp_thetax_l2_le_nsfTotalEnergy_of_le`, `nsf_accel_energy_bound` |
| Sec. 3.3 (Eq. `(3.36)`) | `Papers/arxiv_2504_05130/AlmostPressurelessEulerian.lean` | `nsf_theta_energy_bound` |
| Sec. 3.3 (Eqs. `(3.37)`–`(3.41)`) | `Papers/arxiv_2504_05130/AlmostPressurelessClosure.lean` | `nsf_thetat_energy_bound`, `nsf_master_energy_ineq`, `nsfEnergyBound`, `nsf_global_apriori_and_energy` |
| Sec. 1.2, 3 (System `(1.6)`, Remarks 1–2) | `Papers/arxiv_2504_05130/AlmostPressurelessFlow.lean` | `EulerianNSFSol`, `galileanShift`, `NSFLagrangianTrajectoryMap`, `inhomogeneousTranslatingNSFSol`, `positive_temp_forces_nonstationary_velocity`, `hypersonicHeatTemp_positive_and_hypersonic_limit` |
| Sec. 3.3 ($H^2$ regularity) | `Papers/arxiv_2504_05130/AlmostPressurelessHigherReg.lean` | `etaxxBoundConstNSF`, `vxxDecayConstNSF`, `etaxx_l2_bound`, `vxx_l2_exp_decay` |
| Sec. 3.3 (threshold $M_0$ & $\Theta_{xx}$ decay) | `Papers/arxiv_2504_05130/AlmostPressurelessThetaxx.lean` | `nsfThresholdM`, `ThetaxxDecayConstNSF`, `nsfEnergyPolyConst`, `nsfEnergyBound_le_initial_poly` |
| Sec. 3.3 (sublevel-uniform bounds) | `Papers/arxiv_2504_05130/AlmostPressurelessSublevel.lean` | `nsfSublevelThresholdM`, `nsfSublevelPolyConst`, `nsfSublevel_base_bounds`, `nsfSublevel_higher_bounds` |
| Sec. 3.3 (Eulerian energy & dissipation pullback) | `Papers/arxiv_2504_05130/AlmostPressurelessDissipation.lean` | `thm_almost_pressureless_instantaneous`, `thm_almost_pressureless_dissipation`, `u_sq_le_velSupSq` |
| Sec. 1.2, 3.3 (Theorem 2, Eq. `(1.8)`) | `Papers/arxiv_2504_05130/AlmostPressurelessTheorem.lean` | `thm_almost_pressureless_uniform`, `thm_almost_pressureless`, `thm_almost_pressureless_general`, `inhomogeneousTranslatingNSF_satisfies_thm2` |
| Sec. 1.2, 3.1 (NSF global uniqueness) | `Papers/arxiv_2504_05130/AlmostPressurelessUniqueness.lean` | `LagrangianNSFSol.unique`, `EulerianNSFSol.unique_of_trajectory` |
| Sec. 4 Appendix (Eqs. `(4.1)`–`(4.6)`) | `Papers/arxiv_2504_05130/DegenerateViscosity.lean` | `SelfSimilarScaling`, `selfSimilar_ode_iff_momentum`, `tendsto_of_isGlobalDegViscScaleSolution_nonneg`, `tendsto_of_isGlobalDegViscScaleSolution_neg` |
| Formalization notes counterexamples | `Papers/arxiv_2504_05130/ErrataCounterexamples.lean` | `erratum_eq_3_30_false_at_zero`, `erratum_eq_3_36_pos_exp_unbounded`, `erratum_eq_3_25_missing_t_fails`, `erratum_exponential_not_polynomial_bounded` |
| Barrel export | `Papers/arxiv_2504_05130.lean` | Re-exports all 20 modules |
