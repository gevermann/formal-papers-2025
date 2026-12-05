# Network-Optimised Spiking Neural Network for Event-Driven Networking (`arXiv:2509.23516v1`)

Lean 4 formalization of the mathematical definitions, derivations, lemmas, corollaries, and
discrete-time simulation equations in **Muhammad Bilal**, *"Network-Optimised Spiking Neural
Network for Event-Driven Networking"* (`arXiv:2509.23516v1`).

## Source & Attribution

- **Title**: *Network-Optimised Spiking Neural Network for Event-Driven Networking*
- **Author(s)**: Muhammad Bilal
- **Copyright**: Copyright © 2026 Muhammad Bilal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.23516 (`arXiv:2509.23516v1`); arXiv cs.NE (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification & Mathematical Scope

All declarations live inside `namespace Papers.arxiv_2509_23516`, are exported via
`Papers/arxiv_2509_23516.lean`, and compile with zero `sorry`s under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional
conjecture hypotheses.

Every NOS mathematical definition, analytical derivation, numbered lemma, numbered corollary, and
algorithmic state-transition rule in the compiled source `references.tex`
is formalized, including statement repairs and compiling counterexamples documented under
`## Formalization Notes` below. Background literature-review equations surveying prior spiking
models (`sec:classicsnn`: Gelenbe random neural networks, Hodgkin--Huxley conductances, and the
Izhikevich neuron) and empirical forecasting benchmark tables and simulation plots comparing NOS
against trained MLP, RNN, GRU, and temporal-GNN baselines (`sec:net-topology`,
`sec:ML-comparison`, `noise_avalanche` Table 2, `subsec:mm1` figures, `subsec:zeroshot` Table 7,
and `sec:evaluation-protocol`) are contextual survey or experimental evaluation material rather
than NOS theorems; the underlying analytical baselines used in the derivations (M/M/1 light-load
mean calibration along nonlinear NOS equilibrium branches, truncated continuous Pareto
maximum-likelihood estimation, Kuramoto synchrony order parameter and period average, fluid queue
step, and the coupled four-stage discrete-time network simulator in Algorithm 1) are formalized.

## Formalization Notes

During formalization of `references.tex` (`arXiv:2509.23516v1`),
seven displayed statements were found to require sign, prefactor, quantifier, or cross-term
refinements under the paper's standing assumptions. For each item below, the formalization proves
both a concrete counterexample on genuine mathematical carriers under the standing assumptions and
the corresponding repaired theorem together with all downstream dependents:

1. **Corollary 2.1 (`\label{cor:nos-algebra}`, `references.tex:2025-2039`, `arXiv:2509.23516v1`,
   Equations `\eqref{eq:nos-cor-raw}`, `\eqref{eq:nos-cor-service}`, and rule of thumb
   `\eqref{eq:nos-rule}` at `references.tex:2045`)**:
   - *Compiled statement*: Asserts that a sufficient condition for a unique equilibrium in $[0, 1]$
     is $\beta - \lambda - \chi - \frac{ab}{a + \mu} > -\frac{3\sqrt{3}}{8}\frac{\alpha}{\sqrt{\kappa}}$
     or, equivalently, $\lambda + \chi + \frac{ab}{a + \mu} > \frac{3\sqrt{3}}{8}\frac{\alpha}{\sqrt{\kappa}} - \beta$.
   - *Mathematical divergence*: The inequality sign in `\eqref{eq:nos-cor-raw}` is reversed
     relative to Lemma 2's global slope bound $L < -\frac{3\sqrt{3}}{8}\frac{\alpha}{\sqrt{\kappa}}$
     (`\eqref{eq:nos-L-sufficient}`, `references.tex:2016`), and `\eqref{eq:nos-cor-service}` has
     $-\beta$ instead of $+\beta$ on the right-hand side. Even when both displayed inequalities
     and the endpoint sign condition $F(0) > 0 > F(1)$ hold simultaneously inside Table 3's
     admissible parameter box ($\alpha = 1$, $\kappa = 2$, $\beta = 4/5$, $\lambda = 3/10$,
     $\chi = 2/25$, $a = 1$, $b = 24/25$, $\mu = 1/5$, $\gamma = 1/40$, $v_{\mathrm{rest}} = 0$,
     $I_i^* = 0$), the equilibrium equation $F(v) = 0$ admits three distinct equilibria in
     $(0, 1) \subset [0, 1]$.
   - *Formalized counterexample and repair*: `Papers.arxiv_2509_23516.reversed_slope_gt_iff`,
     `Papers.arxiv_2509_23516.exists_three_equilibria_in_Ioo_table3_counterexample`,
     `Papers.arxiv_2509_23516.nosLinSlope_lt_neg_fSatDerivMax_iff`,
     `Papers.arxiv_2509_23516.nosLinSlope_lt_neg_fSatDerivMax_iff_netDrain`,
     `Papers.arxiv_2509_23516.fSatDeriv_add_nosLinSlope_le_neg_margin`, and
     `Papers.arxiv_2509_23516.existsUnique_steadyState_Icc_of_repaired_cor` (establishing the
     repaired equivalence $L < -\frac{3\sqrt{3}}{8}\frac{\alpha}{\sqrt{\kappa}} \iff
     \lambda + \chi + \frac{ab}{a + \mu} > \frac{3\sqrt{3}}{8}\frac{\alpha}{\sqrt{\kappa}} + \beta$
     and unique equilibrium in $[0, 1]$ when paired with $C \ge 0 \ge F(1)$).

2. **Saturated-cap equilibrium existence (`\label{eq:sat_cap}`, `references.tex:1719-1725`,
   `arXiv:2509.23516v1`, Appendix `\ref{app:global_stability}`)**:
   - *Compiled statement*: Claims that since $f_{\mathrm{sat}}(v) \le \alpha / \kappa$,
     $C \le \alpha / \kappa$ implies existence of a nonnegative equilibrium whenever $L \le 0$.
   - *Mathematical divergence*: When $L = 0$ and $0 < C \le \alpha / \kappa$ (e.g., $\alpha = 7/10$,
     $\kappa = 1$, $\beta = 17/25$, $\lambda = 9/50$, $\chi = 0$, $a = 1$, $b = 3/5$, $\mu = 1/5$,
     $C = 1/5$), $F(v) = f_{\mathrm{sat}}(v) + C \ge C > 0$ for all $v \in \mathbb{R}$; when
     $L < 0$ and $C \le -\alpha / \kappa$ (e.g., $\alpha = 1/2$, $\kappa = 2$, $L = -1$,
     $C = -1/2$), $F(v) < \alpha / \kappa + C \le 0$ for all $v \ge 0$.
   - *Formalized counterexample and repair*: `Papers.arxiv_2509_23516.sat_cap_counterexample_zero_slope`,
     `Papers.arxiv_2509_23516.sat_cap_counterexample_neg_const`,
     `Papers.arxiv_2509_23516.exists_nonneg_root_nosEqMap_of_neg_slope` (for $L < 0$ and $C \ge 0$,
     existence in $[0, (C + \alpha / \kappa)/(-L)]$), and
     `Papers.arxiv_2509_23516.exists_nonneg_root_nosEqMap_zero_slope_iff` (at $L = 0$,
     existence of $v^* \ge 0$ iff $-\alpha / \kappa < C \le 0$).

3. **Gershgorin $\ell_\infty$-norm coupling bound (`\ref{sec:gershgorin}`, `references.tex:1886-1890`,
   `arXiv:2509.23516v1`)**:
   - *Compiled statement*: Deduces from $\mathrm{Re}(\bar d_i) + 1 + |g|\sum_{j \ne i}|W_{ij}| < 0$
     for all $i$ the $\ell_\infty$-norm condition
     $|g| < (-\min_i \mathrm{Re}(\bar d_i) - 1) / \|W\|_\infty$ and $|ab| < a + \mu$.
   - *Mathematical divergence*: Taking the worst-case bound over heterogeneous nodes yields
     $-\max_i \mathrm{Re}(\bar d_i) - 1$ rather than $-\min_i \mathrm{Re}(\bar d_i) - 1$. On the
     coupled two-node undirected graph $W = \bigl[\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr]$
     ($\|W\|_\infty = 1$) at $g = 1/10 > 0$ and steady state $v^* = (1/5, 1/2) \in [0, 1]^2$,
     $u^* = (1/20, 1/8)$ driven by positive exogenous arrivals $\bar\eta = (173/260, 113/104) > 0$,
     the node damping vector $\bar d = (-389/169, 2/5)$ satisfies
     $|g| = 1/10 < 220/169 = (-\min_i \bar d_i - 1)/\|W\|_\infty$ and $|ab| = 1/2 < 2 = a + \mu$,
     yet $\det(\mathcal{J}) = -26551/16900 < 0$ so the $4 \times 4$ block Jacobian is unstable.
   - *Formalized counterexample and repair*: `Papers.arxiv_2509_23516.exists_gershgorin_min_bound_counterexample`,
     `Papers.arxiv_2509_23516.isHurwitzStable_nosBlockJacobian_of_linftyOpNorm`, and
     `Papers.arxiv_2509_23516.isHurwitzStable_nosBlockJacobian_of_linftyOpNorm_div`.

4. **Shot-noise Lorentzian power spectral density (`\label{eq:shot_psd}`, `references.tex:1089`,
   `arXiv:2509.23516v1`, Appendix `\ref{subsec:nos-noise}`)**:
   - *Compiled statement*: Writes $S_{\eta_i}(\omega) = \frac{2\,\nu_i\,\mathbb{E}[A_i^2]\,\tau_s}{1 + \omega^2 \tau_s^2}$
     alongside $\mathrm{Var}[\eta_i] = \nu_i\,\mathbb{E}[A_i^2]\frac{\tau_s}{2}$
     (`\eqref{eq:shot_moments}`, `references.tex:1081`) and Parseval normalisation
     $\frac{1}{2\pi}\int_{-\infty}^\infty \cdots\,d\omega$ (`\eqref{eq:lin_dc_var}`, `references.tex:1115`).
   - *Mathematical divergence*: Integrating `\eqref{eq:shot_psd}` against $\frac{d\omega}{2\pi}$
     gives $\nu_i\,\mathbb{E}[A_i^2]$, differing from $\mathrm{Var}[\eta_i] = \nu_i\,\mathbb{E}[A_i^2]\frac{\tau_s}{2}$
     whenever $\tau_s \ne 2$ and $\nu_i\,\mathbb{E}[A_i^2] \ne 0$ (missing the autocovariance
     prefactor $\tau_s / 2$ in $\int_{\mathbb{R}} \frac{\tau_s}{2} e^{-|\tau|/\tau_s}
     e^{-i\omega\tau}\,d\tau = \frac{\tau_s^2}{1 + \omega^2 \tau_s^2}$).
   - *Formalized counterexample and repair*: `Papers.arxiv_2509_23516.integral_shotPsdCompiled_ne_variance`,
     `Papers.arxiv_2509_23516.counterexample_shotPsdCompiled_parseval`,
     `Papers.arxiv_2509_23516.shotPsdRepaired`,
     `Papers.arxiv_2509_23516.wienerKhinchin_shotPsdRepaired`, and
     `Papers.arxiv_2509_23516.parseval_shotPsdRepaired`.

5. **Non-dimensionalisation of recovery coupling in net drain (`references.tex:2101-2105, 2137-2145`,
   `arXiv:2509.23516v1`, Appendix `\ref{app:nos-scaling}`)**:
   - *Compiled statement*: Rescales $\tilde a = a T$, $\tilde\mu = \mu T$, $\tilde b = b$,
     $\tilde\lambda = \lambda T$, $\tilde\chi = \chi T$, $\tilde\beta = \beta T$, and states that
     $\Lambda = \lambda + \chi + \frac{ab}{a + \mu} - \beta$ scales as $\tilde\Lambda = T\Lambda$.
   - *Mathematical divergence*: Fixing the inverse-time recovery coupling $\xi = 1$ from
     `\eqref{eq:nos-v-eq}` in both coordinate systems while $\tilde b = b$ leaves
     $\frac{\tilde a \tilde b}{\tilde a + \tilde\mu} = \frac{ab}{a + \mu}$ unscaled, so
     $\tilde\Lambda - T\Lambda = (1 - T)\frac{ab}{a + \mu} \ne 0$ whenever $T \ne 1$ and $ab \ne 0$.
   - *Formalized counterexample and repair*: `Papers.arxiv_2509_23516.netDrain_rescaled_sub_mul`,
     `Papers.arxiv_2509_23516.netDrain_rescaled_ne_mul_of_xi_one`,
     `Papers.arxiv_2509_23516.netDrain_rescaled_admissible_counterexample`,
     `Papers.arxiv_2509_23516.nosVDriftGen_rescale`,
     `Papers.arxiv_2509_23516.nosTrajectory_rescale_iff`,
     `Papers.arxiv_2509_23516.netDrainGen_rescale`, and
     `Papers.arxiv_2509_23516.threshold_proxy_rescale_iff` (restoring exact invariance under
     $\tilde\xi = \xi T$ and $\tilde g = g T$).

6. **Neuromorphic quantisation margin cross-term (`\label{eq:nm-margin}`, `references.tex:929-943`,
   `arXiv:2509.23516v1`, Appendix `\ref{sec:neuromorphic}`)**:
   - *Compiled statement*: States that under relative error bounds $\delta_{f'}$, $\delta_W$, and
     $\delta_g$ on $f'_{\mathrm{sat}}(v^*)$, $\rho(W)$, and $g$, the first-order condition
     $\Delta_{\mathrm{net}} > f'_{\mathrm{sat}}(v^*)\,\delta_{f'} + g\,\rho(W)\,(\delta_W +
     \delta_g) + \varepsilon_{\mathrm{LUT}}\,\rho(W)\,\mathbb{E}\{|v - c|\}$ suffices to preserve
     the stability proxy after rounding.
   - *Mathematical divergence*: Simultaneous relative perturbations $|\widehat{g} - g| \le \delta_g g$
     and $|\rho(\widehat{W}) - \rho(W)| \le \delta_W \rho(W)$ produce the bilinear cross-term
     $g\,\rho(W)\,\delta_W \delta_g$. On $W = \bigl[\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr]$
     inside Table 3 with $\delta_{f'} = 0$, $\delta_W = \delta_g = 9/20$, $\varepsilon_{\mathrm{LUT}} = 0$,
     $\widehat{W} = \frac{29}{20}W$, $\widehat{g} = 29/20$, the displayed inequality holds
     ($18/20 < 19/20$) while $\widehat{g}\,\rho(\widehat{W}) + \widehat{f}' = 841/400 > 39/20 = \Lambda$.
   - *Formalized counterexample and repair*: `Papers.arxiv_2509_23516.nm_margin_crossterm_table3_counterexample`,
     `Papers.arxiv_2509_23516.quantised_stability_of_repaired_nm_margin`, and
     `Papers.arxiv_2509_23516.quantised_stability_of_repaired_nm_margin_of_abs` (with
     $\delta_W + \delta_g + \delta_W \delta_g$).

7. **Directed complex eigenmodes in the Perron-mode block-Jacobian threshold
   (`references.tex:1493-1500, 1828-1836, 1945-1951`, `arXiv:2509.23516v1`)**:
   - *Compiled statement*: States that along eigenmodes of $W$ with eigenvalue $\omega \in \mathbb{C}$,
     the least stable mode of $J_{\mathrm{eff}}(\omega)$ uses the Perron eigenvalue $\omega = \rho(W)$,
     so Hurwitz stability of the homogeneous block Jacobian $\mathcal{J}$ holds for
     $0 \le g\,\rho(W) < k^\star = \min\{(a + \mu) - \bar d,\, \frac{ab}{a + \mu} - \bar d\}$.
   - *Mathematical divergence*: While $g\,\rho(W) < k^\star$ is always necessary for Hurwitz stability
     of $\mathcal{J}$ on any nonnegative graph $W \ge 0$, on non-symmetric directed graphs with
     complex eigenvalues $\omega = u + \mathrm{i}v$ ($v \ne 0$), the complex Bilharz--Frank
     invariant $(A - X)^2(ab - A X) - A X g^2 v^2$ ($A = a + \mu$, $X = \bar d + g u$) can become
     negative before $g\,\rho(W)$ reaches $k^\star$ when $\bar d > 0$ and $ab > (a + \mu)^2$. On the
     directed $4$-cycle permutation matrix $W = C_4 \in M_4(\mathbb{R})$ inside Table 3, the Perron
     mode $J_{\mathrm{eff}}(1)$ is Hurwitz stable at $g = 9/100 < k^\star / \rho(W) = 1/10$, yet
     $\omega = \mathrm{i}$ yields an unstable eigenvalue of $\mathcal{J}$.
   - *Formalized counterexample and repair*: `Papers.arxiv_2509_23516.c4Matrix_not_isHurwitzStable_of_lt_kStar`,
     `Papers.arxiv_2509_23516.isHurwitzStable_nosBlockJacobian_imp_lt_kStar`,
     `Papers.arxiv_2509_23516.isHurwitzStable_nosBlockJacobian_iff_of_real_spectrum`,
     `Papers.arxiv_2509_23516.isHurwitzStable_nosBlockJacobian_iff_of_isSymm`,
     `Papers.arxiv_2509_23516.isHurwitzStable_nosBlockJacobian_iff_lt_gStar_of_isSymm`,
     `Papers.arxiv_2509_23516.isHurwitzStable_nosBlockJacobian_iff_of_dBar_add_nonpos`, and
     `Papers.arxiv_2509_23516.isHurwitzStable_nosBlockJacobian_iff_bilharzFrank`.

## Module Map

| Module | Mathematical Content |
| :--- | :--- |
| `Papers/arxiv_2509_23516/Defs.lean` | Two-state NOS ODEs, per-bin/physical rate conversion, graph-local delayed input, bounded excitability $f_{\mathrm{sat}}$ small-signal/saturation/slope ceiling $\frac{3\sqrt{3}}{8}\frac{\alpha}{\sqrt{\kappa}}$, nullclines, net drain $\Lambda$, operational/network margins, local/effective/block Jacobians, causal exponential shot-noise kernels, differentiable resets, adaptive threshold/recovery rates, `Real.sigmoid`-grounded gates, surrogate homotopy, and `NosSimState`. |
| `Papers/arxiv_2509_23516/Equilibrium.lean` | Steady-state scalar reduction, Lemma 2 (`lem:nos-exist-unique`), Corollary 2.1 (`cor:nos-algebra`, three-root Table 3 counterexample and repaired service-dominance equivalence), implicit-function DC gain, $\ell_\infty$/$\ell_2$ steady-drive bounds, saturated-cap counterexamples/repairs, quadratic small-signal surrogate, and operational margin properties. |
| `Papers/arxiv_2509_23516/LocalStability.lean` | Fréchet Jacobian of the 2D NOS vector field, Routh--Hurwitz criterion, overdamped/underdamped modes and dominant return time, Lemma 1 (`lem:monotone-saturation`), moving-equilibrium total derivatives and queue reduction $dv^*/d\kappa < 0$, Corollary 1.1 (`cor:net-threshold-sat`), and saddle-node/Hopf/Bogdanov--Takens bifurcation analysis. |
| `Papers/arxiv_2509_23516/NetworkSpectrum.lean` | Linearised coupling norm bounds, heterogeneous Rayleigh Perron-mode projection via `Matrix.perronVec`, exact $2N \times 2N$ block-Jacobian complex eigenpair reduction, complex Bilharz--Frank criterion, Perron-mode threshold and spectral collapse equivalences, and directed $4$-cycle counterexample. |
| `Papers/arxiv_2509_23516/DelayGershgorin.lean` | Continuous-time delayed input reduction, per-link gated Perron-root attenuation, queue-congestion monotonicity, and margin enlargement, conservative row-wise Gershgorin and $\ell_\infty$-norm Hurwitz bounds (with coupled positive-gain steady-state counterexample and repair), and delay-aware Perron-mode DDE characteristic and phase-boundary equations. |
| `Papers/arxiv_2509_23516/StochasticResponse.lean` | Campbell mean/variance/autocovariance on `IsPoissonRandomMeasure` and `shotNoise`, single-shot excursion calibration ratio, Lorentzian PSD Wiener--Khinchin and Parseval repairs, $2 \times 2$ resolvent transfer function, margin-vanishing DC-gain blowup, output variance integral and damping attenuation, and truncated `paretoMeasure`/`paretoPDFReal` Pareto MLE uniqueness. |
| `Papers/arxiv_2509_23516/ScalingGates.lean` | Dimensional rescaling of NOS ODE trajectories, equilibrium maps, operational margins, graph-local delayed inputs, shot-noise sums, and net-drain invariance under $\tilde\xi = \xi T$, adaptive threshold/recovery bounds, soft exponential and continuous logistic pullback resets, fast-sigmoid surrogate derivative, sharpness homotopy, `nosUDrift` BPTT decay window, and leaky link-queue $[0, 1]$ forward invariance. |
| `Papers/arxiv_2509_23516/HardwareSimulation.lean` | Fixed-point $Q_{m.n}$ quantisation bounds/accuracy, LUT pullback drift error, AER tick delay quantisation, spike-rate admission budget, Table 3 quantised margin cross-term counterexample and repair, `Dynamics.kuramotoOrderParam` splay/phase-locked states and `Dynamics.periodAverage` bounds, nonlinear M/M/1 light-load calibration, fluid step, and coupled Algorithm 1 (`alg:NOS`) network simulator. |
| `Papers/arxiv_2509_23516/NetworkSynthesis.lean` | Canonical five-node undirected star network ($\rho(W) = 1$) and unconditional end-to-end joint admissibility and coupled spectral/stochastic/scaling/quantised/discrete-simulator synthesis inside Table 3. |
