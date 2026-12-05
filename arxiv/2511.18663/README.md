# Understanding the Role of Phase and Position Design in Fluid Reconfigurable Intelligent Surfaces

Lean 4 formalization of J. D. Vega-Sánchez, V. H. Garzón Pacheco, N. V. Orozco Garzón, H. R. Carvajal Mora, and F. J. López-Martínez, *"Understanding the Role of Phase and Position Design in Fluid Reconfigurable Intelligent Surfaces"* (`arXiv:2511.18663v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records mathematical discrepancies identified during the Lean 4 formalization of J. D. Vega-Sánchez, V. H. Garzón Pacheco, N. V. Orozco Garzón, H. R. Carvajal Mora, and F. J. López-Martínez, *"Understanding the Role of Phase and Position Design in Fluid Reconfigurable Intelligent Surfaces"* (`main.tex`, `arXiv:2511.18663v1`).

### 1. Omitted Mixture Weights in Proposition 1 (Section IV-B / Section 4.2, Eq. (12))

- **Source location**: `main.tex`, Section IV-B (Section 4.2), Proposition 1, Eq. (12), lines 403–413 (`arXiv:2511.18663v1`).
- **Source statement**: For a $\mathcal{Q}$-component Nakagami-$m$ mixture PDF (Eq. (11))
  $$f_z(r) = \sum_{i=1}^{\mathcal{Q}} \alpha_i \frac{m_i^{m_i} r^{2m_i} e^{-\frac{m_i r^2}{\Omega_i}}}{2^{-1}\Gamma(m_i)\Omega_i^{m_i} r}, \qquad \sum_{i=1}^{\mathcal{Q}} \alpha_i = 1,\quad 0 \le \alpha_i \le 1,$$
  Proposition 1 writes the outage probability as
  $$\mathrm{OP} = 1 - \sum_{i=1}^{\mathcal{Q}} \frac{\Gamma\!\left(m_i, \frac{m_i(2^{R_{\mathrm{th}}} - 1)}{\Omega_i P_{\mathrm{T}}/\sigma_{\widetilde{w}}^2}\right)}{\Gamma(m_i)}.$$
- **Note**: Integrating $f_z(r)$ from $0$ to $x = \sqrt{(2^{R_{\mathrm{th}}} - 1)/\overline{\gamma}}$ (where $\overline{\gamma} = P_{\mathrm{T}}/\sigma_{\widetilde{w}}^2$) and using $\sum_{i=1}^{\mathcal{Q}} \alpha_i = 1$ yields
  $$\mathrm{OP} = \sum_{i=1}^{\mathcal{Q}} \alpha_i \left(1 - \frac{\Gamma(m_i, m_i x^2 / \Omega_i)}{\Gamma(m_i)}\right) = 1 - \sum_{i=1}^{\mathcal{Q}} \alpha_i \frac{\Gamma\!\left(m_i, \frac{m_i(2^{R_{\mathrm{th}}} - 1)}{\Omega_i \overline{\gamma}}\right)}{\Gamma(m_i)}.$$
  The source equation omits the mixture weights $\alpha_i$ inside the sum. While the unweighted formula coincides with the true CDF when $\mathcal{Q} = 1$ (since $\alpha_1 = 1$), for $\mathcal{Q} \ge 2$ it does not match the CDF of Eq. (11) and can take strictly negative values (for instance, as $\overline{\gamma} \to \infty$ it approaches $1 - \mathcal{Q} \le -1$).
- **Lean counterexample & amended theorem** (`Papers/arxiv-2511.18663/PerformanceAnalysis.lean`):
  - `Papers.arxiv_2511_18663.paperEq11Expr_counterexample` (with `paperEq11Expr_counterexample_eval` and `paperEq11Expr_counterexample_neg`) instantiates $\mathcal{Q} = 2$ (the mixture order used in Algorithm 3 and Section V), uniform simplex weights $\alpha = (1/2, 1/2)$, $m = (1, 1)$, $\Omega = (1, 1)$, $R_{\mathrm{th}} = 1$, and $\overline{\gamma} = 10$, proving that Eq. (12) evaluates to $1 - 2 e^{-1/10} < 0$, whereas the true outage probability is $1 - e^{-1/10} > 0$.
  - `Papers.arxiv_2511_18663.proposition1_repaired` proves the exact amended identity with the mixture weights $\alpha_i$ included, and `Papers.arxiv_2511_18663.paperEq11Expr_eq_repaired_of_one` confirms agreement in the single-component case $\mathcal{Q} = 1$.

### 2. Prior-Iterate Mean Power and Index Typos in Algorithm 3 M-Step (Section IV-B / Section 4.2)

- **Source location**: `main.tex`, Section IV-B (Section 4.2), Algorithm 3, lines 380–396 (`arXiv:2511.18663v1`).
- **Source statement**: Line 394 defines the M-step log-moment auxiliary statistic as
  $$\Delta_i^{(k)} = \frac{\sum_{j=1}^{t} \tau_{ij}^{(k)} \!\left[\log\!\big(\Omega_i^{(k)}\big) - \log\!\big((h_j^\star)^2\big)\right]}{\sum_{j=1}^{t} \tau_{ij}^{(k)}}, \qquad m_i^{(k+1)} = \frac{1 + \sqrt{1 + \frac{4\Delta_i^{(k)}}{3}}}{4\,\Delta_i^{(k)}},$$
  evaluating $\log(\Omega_i^{(k)})$ at the **prior** iterate $\Omega_i^{(k)}$ rather than the updated M-step mean power $\Omega_i^{(k+1)} = \frac{\sum_{j=1}^{t_{\mathrm{sp}}} \tau_{ij}^{(k)} (h_j^\star)^2}{\sum_{j=1}^{t_{\mathrm{sp}}} \tau_{ij}^{(k)}}$, writing $t$ instead of the training sample count $t_{\mathrm{sp}}$ in the summation upper bound, and writing $2$ instead of $\mathcal{Q}$ in lines 380, 382, and 385.
- **Note**: When $\Omega_i^{(k)}$ is smaller than the $\tau_{ij}^{(k)}$-weighted geometric mean of $(h_j^\star)^2$, the prior-iterate expression $\Delta_i^{(k)}$ becomes strictly negative. In particular, whenever $\Delta_i^{(k)} < -3/4 < 0$, the Greenwood–Durand radicand $1 + 4\Delta_i^{(k)}/3$ becomes strictly negative and $m_i^{(k+1)} < 0$, whereas using the updated mean power $\Omega_i^{(k+1)}$ makes $\Delta_i \ge 0$ unconditionally by concavity of $\log$ (and strictly positive whenever two sample squares differ).
- **Lean counterexample & amended theorems** (`Papers/arxiv-2511.18663/PerformanceAnalysis.lean`):
  - `Papers.arxiv_2511_18663.emMStepDelta_neg_counterexample` instantiates $\mathcal{Q} = 2$, $t_{\mathrm{sp}} = 1$, uniform positive memberships $\tau_{ij} = 1/2$, positive prior powers $\Omega_i^{(k)} = 1$, and positive sample $h_1^\star = 2$, proving `emMStepDelta 2 1 τ Ω samples 0 = -Real.log 4`, `emMStepDelta ... < -3 / 4`, `1 + 4 * emMStepDelta ... / 3 < 0`, and `emMStepShape (emMStepDelta ...) < 0`.
  - `Papers.arxiv_2511_18663.emMStepDelta_updated_nonneg` and `Papers.arxiv_2511_18663.emMStepDeltaUpdated_pos_of_exists_ne` prove `0 ≤ emMStepDeltaUpdated` unconditionally and `0 < emMStepDeltaUpdated` whenever two samples have distinct squares, yielding `0 < emMStepShape` and the Greenwood–Durand quadratic identity in `emMStepShape_updated_pos_and_quadratic`.

### 3. Formalization Notes on Grid Indexing, Channel Dimensions, and Algorithm Normalization

- **3D Array Coordinate Indexing (Section II / Section 2, Eq. (2), lines 221–224)**: The source defines $\mathbf{u}_\zeta = [0, \mathrm{mod}(\zeta - 1, M_h) d_{\mathrm{H}}, \lfloor (\zeta - 1) / M_v \rfloor d_{\mathrm{V}}]^{\mathrm{T}}$ for $\zeta \in \{1, \dots, M_h M_v\}$, dividing the vertical index by $M_v$ rather than $M_h$, and writes $\mathbf{u}_\zeta$ on a contiguous $M_h \times M_v$ grid. When $M_h = M_v$ (the square-grid setting $M \in \{4, 16, 36, 196\}$ used in Section V), both divisors produce identical coordinates (`paperGridCoord_eq_rowMajorGridCoord_of_eq`). When $M_h \ne M_v$, dividing by $M_v$ maps distinct grid indices to the same coordinate (`paperGridCoord_two_three_collision` at $M_h = 2, M_v = 3$), whereas row-major division by $M_h$ (`rowMajorGridCoord`) is injective for all $d_{\mathrm{H}}, d_{\mathrm{V}} > 0$ (`rowMajorGridCoord_injective`). In `SystemModel.lean`, `jakesCorrMatrix` is defined directly on arbitrary selected 2D coordinates $\mathbf{p}_1, \dots, \mathbf{p}_M$ and agrees with Eq. (2) on `rowMajorGridCoord` (`dist_rowMajorGridCoord_eq_dist_gridPoint2D`).
- **Channel Dimension Notation & Nakagami Mixture Argument Labels (Section II / Section 2, line 215; Section IV-B / Section 4.2, Eq. (11), line 365)**: In Section II, $\mathbf{h}_{(\mathcal{P})} \in \mathbb{C}^{M \times 1}$ and the $L$ columns of $\mathbf{G}_{(\mathcal{P})} \in \mathbb{C}^{M \times L}$ have covariance $A \beta_2 \mathbf{R}_{(\mathcal{P})}$ and $A \beta_1 \mathbf{R}_{(\mathcal{P})}$ in $\mathbb{C}^{M \times M}$, so their zero mean vectors have dimension $M$ (`frisUserChannelLaw`, `bsFrisColumnLaw`, with column index $l \in \{1, \dots, L\}$ rather than $m \in \{1, \dots, M\}$). In Eq. (11), the middle expression writes $\varphi_i(r; m_i, \alpha_i)$ before expanding the component Nakagami-$m$ density with spread parameter $\Omega_i$ on the right-hand side (`nakagamiMixturePDF_of_pos`).
- **E-PSO Post-Projection Mutation & Problem `(P2)` vs. Algorithm 2 Power Normalization (Section III / Section 3.2.1–3.2.2, Eq. (6), Eq. (7b), Algorithm 2)**:
  - In Eq. (6) (line 259), additive Gaussian mutation $\mathcal{E}(\mathbf{z}) = \mathbf{z} + \boldsymbol{\xi}$ is applied after projection $\mathcal{Z}(\cdot)$, which can move an iterate outside subarea $\mathcal{S}_m$ whenever $\boldsymbol{\xi} \ne \mathbf{0}$ (`exists_mutation_not_mem_subarea`) unless followed by a feasibility projection (`epsoFeasiblePositionUpdate`) and inter-element spacing repair (`epsoSequentialSelect` in `EpsoAlgorithm.lean`).
  - In Problem `(P2)` (Eq. (7b), line 298), the transmit beamforming constraint is $\|\mathbf{w}\|^2 \le P_{\max}$, whereas Algorithm 2 (lines 334 and 342) initializes $\mathbf{w}^{(1)} = \mathbf{1}_L / \sqrt{L}$ and normalizes $\mathbf{w}^{(k+1)}$ to unit Euclidean norm ($P_{\max} = 1$, since transmit power $P$ is already factored into Eqs. (1) and (3)), violating $\|\mathbf{w}\|^2 \le P_{\max}$ if $P_{\max} < 1$ (`altOptInitW_not_feasible_of_lt_one`) and achieving strictly lower SNR than `mrtBeamformer P_max` when $P_{\max} > 1$ (`receivedSNR_mrtBeamformer_one_lt_of_one_lt`). Scaling $\mathbf{w} \mapsto \sqrt{P_{\max}}\,\mathbf{w}$ scales received SNR by $P_{\max}$ (`altOptIter_scaled_snr_eq` in `Optimization.lean`).
- **Section V Figure 3 Parameter Note (Section V / Section 5, line 454 vs. line 466)**: The caption of Figure 3 (line 454) states $L = 2$ antennas while the text on line 466 writes $L = 3$; all analytical theorems in `ComparativeBenchmark.lean` and `CorrelationDiversity.lean` are proved universally for arbitrary $L$ (with $L = 1$ in the SISO closed-form variance/diversity identities).

## Source & Attribution

- **Title**: *Understanding the Role of Phase and Position Design in Fluid Reconfigurable Intelligent Surfaces*
- **Author(s)**: J. D. Vega-Sánchez, V. H. Garzón Pacheco, N. V. Orozco Garzón, H. R. Carvajal Mora, F. J. López-Martínez
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2511.18663 (`arXiv:2511.18663v1`); arXiv cs.IT (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical models, optimization problems, iterative algorithms, statistical approximations, closed-form outage probability expressions, and analytical benchmark comparisons in `main.tex` (`arXiv:2511.18663v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `sorry` or extra axioms:

1. **System and Channel Models (Section 2)**: 2D rectangular metasurface candidate grid, disjoint subarea partitions, Conventional RIS (subarea centers) and Compact RIS (sub-wavelength contiguous array) layouts, feasible FRIS position configurations, unitary diagonal phase-shift matrices, MISO received signal and SNR, Jakes' spatial correlation matrix (with unconditional Hermitian positive semidefiniteness proved from Bessel's integral representation), and spatially correlated proper complex Gaussian Rayleigh channels with Nakagami-`1` coordinate moduli.
2. **Problem Formulation and Algorithms (Section 3)**:
   - **Problem `(P1)`**: Finiteness, injectivity, global optimum attainment over feasible subarea configurations, and deterministic dominance over Conventional RIS (`Optimization.lean`).
   - **E-PSO (Algorithm 1)**: Velocity, Gaussian mutation, nearest-preset subarea projection, post-mutation feasibility projection, sequential `M`-element subarea selection with spacing re-optimization (`epsoFullAlgorithm`), monotone non-decreasing global-best fitness along trajectories, and equivalence with `ParticleSwarm.swarmTrajectory` on `-fit` under zero mutation (`EpsoAlgorithm.lean`).
   - **Problem `(P2)` & Distributed Optimization (Algorithm 2)**: Closed-form coherent phase alignment (and `[0, 2π)` wrapping), maximal ratio transmission (MRT) beamforming optimality via Cauchy–Schwarz, monotone SNR ascent, Frobenius upper bound, monotone convergence, fractional-increase stopping criterion and termination (`altOptIter_exists_isConverged`), `P_max` power-budget scaling (`altOptIter_scaled_snr_eq`), and exact closed-form single-antenna (`L = 1`) global optimality (`Optimization.lean`).
3. **Performance Analysis and EM Clustering (Section 4)**: Outage probability threshold characterization, finite Nakagami-$m$ mixture PDF, probability measure, CDF, and moments, Expectation–Maximization (EM) E-step simplex normalization and M-step global log-likelihood optimality for weights and mean powers, Jensen nonnegativity and strict positivity of the updated log-moment gap (`emMStepDeltaUpdated_pos_of_exists_ne`), the Greenwood–Durand quadratic identity for shape updates, a compiling counterexample to the prior-$\Omega_i^{(k)}$ update $\Delta_i^{(k)}$ (`emMStepDelta_neg_counterexample`), and the amended Proposition 1 outage probability expression alongside a compiling counterexample to the unweighted sum in the preprint (`PerformanceAnalysis.lean`).
4. **Comparative Benchmark Findings (Abstract (i)–(iii) & Section 5)**:
   - Spatial Position Optimization (SPO) dominance (both SNR and outage probability) and selection diversity gain over Conventional RIS without phase design (`ComparativeBenchmark.lean`).
   - Exact distributional invariance of jointly optimized SNR across configurations under uncorrelated or grid-stationary Rayleigh channels (explaining the coinciding outage curves of optimized FRIS and optimized Conventional RIS), together with quadratic $O(M^2)$ vs. linear $O(M)$ expected SNR scaling (`ComparativeBenchmark.lean`).
   - Variance inflation ($\mathrm{Var}_{\mathrm{corr}} = M \cdot \mathrm{Var}_{\mathrm{uncorr}}$) and diversity-order collapse ($M$ vs. $1$) in Compact RIS as inter-element spacing approaches zero, plus a joint intended-domain non-vacuity witness (`M = 4`, `L = 2`, `Q = 2`) (`CorrelationDiversity.lean`).

Numerical Monte Carlo simulations and empirical curve-fitting comparisons in Section 5 are computational experiments rather than formal theorem statements; their governing analytical laws are formalized in `ComparativeBenchmark.lean` and `CorrelationDiversity.lean`.

## Module Structure

| Module | Source Section | Content |
|:--- |:--- |:--- |
| `Papers/arxiv-2511.18663.lean` | Umbrella | Public export of all paper modules and documentation |
| `Papers/arxiv-2511.18663/SystemModel.lean` | Section 2, Section 5 | Surface grid, subarea partition, RIS layouts, signal/SNR, Jakes' correlation PSD, Rayleigh channels |
| `Papers/arxiv-2511.18663/EpsoAlgorithm.lean` | Section 3.2.1 | E-PSO dynamics, nearest-preset projection, sequential `M`-element spacing repair (Algorithm 1) |
| `Papers/arxiv-2511.18663/Optimization.lean` | Section 3.1, 3.2.2 | Problem `(P1)`, Problem `(P2)`, alternating BF+PS, termination & `P_max` scaling (Algorithm 2) |
| `Papers/arxiv-2511.18663/PerformanceAnalysis.lean` | Section 4 | Outage probability, Nakagami-$m$ mixture, amended Proposition 1 & counterexample, EM clustering (Algorithm 3) |
| `Papers/arxiv-2511.18663/ComparativeBenchmark.lean` | Abstract (i)–(ii), Section 5 | SPO dominance (SNR & OP), distributional invariance under joint BF+PS, $O(M^2)$ vs. $O(M)$ array gain |
| `Papers/arxiv-2511.18663/CorrelationDiversity.lean` | Abstract (iii), Section 5 | Compact RIS correlation limit, variance inflation, diversity collapse ($M$ vs. $1$), joint witness |
| `## Formalization Notes` | Sections 2–4 | Statement discrepancies and formalization notes with Lean counterexamples and amended theorems |
