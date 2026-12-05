# Linear Operator Causality Analysis (`arXiv:2506.08118v3`)

Lean 4 formalization of **Ankit Srivastava, Victor Jimenez-Fernandez, Louis N. Cattafesta III, and Scott T. M. Dawson**, *Operator theoretic causality analysis of fluid flows using linearized dynamics* (`arXiv:2506.08118v3`).

## Formalization Notes

The notes below record minor notational clarifications and version-alignment context for the compiled LaTeX source (`main.tex`, `arXiv:2506.08118v3`).

### 1. Parenthesization in the Logarithmic LOCA Formula (`sec:granger`, `eq:log-loca`)

- **Source statement**: In Section 3.2 (`sec:granger`, `eq:log-loca` in `main.tex`), the logarithmic LOCA statistic corresponding to the variance-weighted $F$-statistic $F_{j\to i} = |[\exp(\mathbf{A}\Delta t)]_{ij}|^2 \sigma_{c_j}^2 / \sigma_{\epsilon,i}^2$ (`eq:F1`) is printed with the standard parenthesization
  $$F^{(L)}_{j\to i} = \log\!\left(1 + \frac{\left|[\exp(\mathbf{A}\Delta t)]_{ij}\right|^2 \sigma_{c_j}^2}{\sigma_{\epsilon,i}^2}\right).$$
- **Note**: In `arXiv:2506.08118v3` (`main.tex`, `eq:log-loca`), this formula is already parenthesized correctly as $\log(1 + F_{j\to i})$, which is non-negative for all $\sigma_{c_j}^2 \ge 0$, $\sigma_{\epsilon,i}^2 > 0$ and vanishes if and only if $[\exp(\mathbf{A}\Delta t)]_{ij} = 0$ (when $\sigma_{c_j}^2 > 0$). In an earlier preprint version (v1), the division by $\sigma_\epsilon^2$ appeared outside `1 + ...`, which has since been corrected in v3 `eq:log-loca`.
- **Formalization**:
  - Definition and properties matching v3 `eq:log-loca`: `Papers.arxiv_2506_08118.logLikelihoodCausality` defines $\log(1 + F_{j\to i})$, and `logLikelihoodCausality_nonneg` and `logLikelihoodCausality_eq_zero_iff` (`Papers/arxiv_2506_08118/GlobalAndGranger.lean`) prove non-negativity and vanishing if and only if $[\exp(\tau\mathbf{A})]_{ij} = 0$ (for $\sigma_j^2 > 0$ and $\sigma_{\epsilon,i}^2 > 0$).
  - Historical sanity check: `Papers.arxiv_2506_08118.erratum_eq406_counterexample` (`Papers/arxiv_2506_08118/GlobalAndGranger.lean`) is retained as an explicit verification that placing the division outside `1 + ...` (as in v1) yields $\log(1/2) < 0$ for the $2 \times 2$ zero matrix $\mathbf{A} = 0$ with $\sigma_{c_j}^2 = 1$ and $\sigma_\epsilon^2 = 2$, whereas `logLikelihoodCausality` vanishes.

### 2. Off-Diagonal Hypothesis $i \neq j$ in the Global-Causality Zero Criterion (`sec:bt`, `main.tex`)

- **Source statement**: Section 3.4 (`sec:bt`, `main.tex`) states: *"Suppose that $M_{ij}=0$ for some indices $i\neq j$. As discussed earlier, this implies $[\mathbf{A}^k]_{ij} = 0,\; \forall\, k \ge 0$."*
- **Formalization note**: The $i \neq j$ hypothesis in the prose is essential when $k = 0$ is included, because $[\mathbf{A}^0]_{ii} = \mathbf{I}_{ii} = 1$ for every $n \times n$ matrix $\mathbf{A}$, and in fact $M(\alpha)_{ii} \ge \alpha^{-1} > 0$ whenever $\alpha > \rho(|\mathbf{A}|)$.
- **Formalization**: `Papers.arxiv_2506_08118.globalCausalityMatrix_eq_zero_iff` and `Papers.arxiv_2506_08118.pow_eq_zero_of_globalCausalityMatrix_eq_zero` (`Papers/arxiv_2506_08118/GlobalAndGranger.lean`) establish the exact equivalence $M(\alpha)_{ij} = 0 \iff \forall k \in \mathbb{N},\; (|\mathbf{A}|^k)_{ij} = 0$ (which automatically forces $i \neq j$ since $(|\mathbf{A}|^0)_{ii} = 1$), and `not_isControllable_of_globalCausalityMatrix_eq_zero` and `not_isObservable_of_globalCausalityMatrix_eq_zero` (`Papers/arxiv_2506_08118/ControlAndCouette.lean`) prove the resulting controllability and observability rank deficiencies without any redundant hypothesis.

### 3. Sub-Block Subscript in the Linearized Navier–Stokes Operator (`sec:resultsCouette`, `eq:chan`)

- **Source statement**: In Section 5 (`sec:resultsCouette`, `eq:chan` in `main.tex`), the $2 \times 2$ block matrix $\mathbf{L}$ acting on $(\hat{v}, \hat{\eta})^T$ is displayed with $(2,1)$ entry $\mathbf{L}_{v\eta}$ and $(1,2)$ entry $0$, whereas the constituent operator definitions immediately below `eq:chan` define the $(2,1)$ coupling operator as $\mathbf{L}_{\eta v} = \mathrm{i} k_z U_y$.
- **Formalization note**: In standard Orr–Sommerfeld/Squire notation, the $(2,1)$ block mapping wall-normal velocity $\hat{v}$ into the wall-normal vorticity $\hat{\eta}$ equation is $\mathbf{L}_{\eta v} = \mathrm{i} k_z U_y$ (the lift-up coupling), while the $(1,2)$ block $\mathbf{L}_{v\eta}$ is zero.
- **Formalization**: `Papers.arxiv_2506_08118.couetteGenerator` (`Papers/arxiv_2506_08118/ControlAndCouette.lean`) adopts the unambiguous `fromBlocks (E_vvInv * L_vv) 0 L_ηv L_ηη` convention matching the constituent operator definition below `eq:chan` and `eq:Adchan`.

## Source & Attribution

- **Title**: *Operator theoretic causality analysis of fluid flows using linearized dynamics*
- **Author(s)**: Ankit Srivastava, Victor Jimenez-Fernandez, Louis Cattafesta, Scott Dawson
- **Copyright**: Copyright © 2026 Ankit Srivastava, Victor Jimenez-Fernandez, Louis Cattafesta, Scott Dawson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.08118 (`arXiv:2506.08118v3`); arXiv nlin.CD (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

For a linearized dynamical system $\dot{\mathbf{c}} = \mathbf{A}\mathbf{c}$, Linear Operator Causality Analysis (LOCA) characterizes directional causal influence across three time scales:

1. **Immediate causality** (`sec:causality`, Section 2.1): direct coupling $A_{ij} \neq 0$.
2. **Delayed causality** (`sec:causality`, Section 2.2): finite-horizon sensitivity $G^\tau_{j\to i} = [\exp(\tau\mathbf{A})]_{ij} = \partial c_i^\tau / \partial c_j^0$, together with the variance-weighted $F$-statistic $F_{j\to i} = [\exp(\tau\mathbf{A})]_{ij}^2 \sigma_j^2 / \sigma_{\epsilon,i}^2$ (`eq:F1`) and the discrete-time Lyapunov covariance equation $\exp(\tau\mathbf{A})\mathbf{R}\exp(\tau\mathbf{A})^* - \mathbf{R} + \mathbf{Q} = 0$ (`eq:dlyap`).
3. **Global causality** (`sec:causality`, Section 2.3 & `sec:graph`, Section 3.3): the Neumann-series resolvent bound $\mathbf{M}(\alpha) = (\alpha\mathbf{I} - |\mathbf{A}|)^{-1} = \sum_{k=0}^\infty \alpha^{-(k+1)} |\mathbf{A}|^k$ (`eq:M`) for $\alpha > \rho(|\mathbf{A}|)$, guaranteeing $[\exp(t\mathbf{A})]_{ij} = 0$ for all $t$ whenever $M(\alpha)_{ij} = 0$.

All definitions, analytical theorems, algebraic identities, and linearized planar Couette flow operator results in `main.tex` (`arXiv:2506.08118v3`) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical Chebyshev collocation discretization experiments, wake DNS computations, and Monte Carlo simulation plots (`ChannelFigs/*.eps`, `*.pdf`) are empirical figures rather than symbolic theorems and are outside the symbolic theorem scope.

## Module Structure

- **`Papers/arxiv_2506_08118.lean`**: Root umbrella module re-exporting all formalization leaves inside `namespace Papers.arxiv_2506_08118`.
- **`Papers/arxiv_2506_08118/Defs.lean`**: Core definitions (`immediateCausality`, `HasImmediateCausality`, `delayedCausality`, `locaFStat`, `logLikelihoodCausality`, `IsDiscreteLyapunovSolution`, `globalCausalityMatrix`, `absPowerSeriesPartial`, `dmdOperator`, `dmdGeneratorEst`), similarity and unitary propagator covariance (`exp_conj_propagator`, `exp_unitary_propagator`), Section 2.1 and 2.3 $3\times 3$ complex and nilpotent examples, and Section 2.3 block-diagonal invariance (`blockDiagonal_pow_off_block`, `blockDiagonal_delayedCausality_eq_zero`, `blockDiagonal_globalCausalityMatrix_eq_zero`).
- **`Papers/arxiv_2506_08118/GlobalAndGranger.lean`**: Section 3.2 (`sec:granger`) fixed-coefficient Granger causality $F$-statistic derivation (`restrictedResidual_of_models`, `rssDiff_eq`, `grangerFStat_eq_mul_locaFStat`), logarithmic LOCA properties (`logLikelihoodCausality_nonneg`, `logLikelihoodCausality_eq_zero_iff`, matching `eq:log-loca`) and historical parenthesization check (`erratum_eq406_counterexample`), and Section 3.3 (`sec:graph`) Neumann series convergence (`hasSum_globalCausalityMatrix`), entrywise domination (`absPowerSeriesPartial_le_globalCausalityMatrix`, via `Matrix.entrywiseAbs_pow_le`), zero-entry equivalence (`globalCausalityMatrix_eq_zero_iff`, `delayedCausality_eq_zero_of_globalCausalityMatrix_eq_zero`), and timescale rescaling (`globalCausalityMatrix_smul_timescale`).
- **`Papers/arxiv_2506_08118/ControlAndCouette.lean`**: Section 3.4 (`sec:bt`) Kalman controllability and observability rank deficiency and discrete/continuous/infinite Gramian singularity under vanishing global causality (`controllabilityMatrix_row_eq_zero_of_globalCausalityMatrix_eq_zero`, `not_isControllable_of_globalCausalityMatrix_eq_zero`, `observabilityMatrix_col_eq_zero_of_globalCausalityMatrix_eq_zero`, `not_isObservable_of_globalCausalityMatrix_eq_zero`), Section 4 (`sec:causal-inference`) exact DMD operator recovery (`dmdOperator_eq_of_exact_snapshots`) and $3\times 3$ examples (`dmdExampleOne_globalCausalityMatrix_upperTriangular`, `dmdExampleTwo_indirect_globalCausality`), and Section 5 (`sec:resultsCouette`, `eq:chan`–`eq:Adchan`) linearized planar Couette flow $(\hat{v}, \hat{\eta})$ block-triangular decoupling (`couetteDiscreteOperator_offBlock_eq_zero`, `couetteGlobalCausality_offBlock_eq_zero`) and lift-up coupling (`couette_liftUp_immediate_causality`).
- **`Papers/arxiv_2506_08118/LyapunovAndGraph.lean`**: Fréchet derivative Jacobian characterization (`fderiv_delayedCausality`), invariant-subspace reduced-order propagator identity (`exp_isometry_invariant_propagator`), convergent series solution and positive semidefiniteness for the discrete-time Lyapunov covariance equation (`isDiscreteLyapunovSolution_discreteLyapunovSeries`, `posSemidef_discreteLyapunovSeries`), and graph-walk reachability equivalence for entrywise non-negative dynamics (`globalCausalityMatrix_pos_iff_exists_pow_pos_of_nonneg`).
- **`Papers/arxiv_2506_08118/BalancingAndCouetteEnergy.lean`**: Simultaneous congruence balancing transformation for symmetric positive-definite Gramians (`exists_balancing_congruence`), first-order DMD generator error bound (`norm_dmdGeneratorEst_sub_le`), Hurwitz stability of $\mathbf{A}^{(1)}$ and $\mathbf{A}^{(2)}$ (`isHurwitzStable_dmdExampleOne`, `isHurwitzStable_dmdExampleTwo`), and integration-by-parts energy identity and non-negativity for the velocity-vorticity kinetic-energy inner product (`couetteEnergyInnerProduct_eq_ibp`, `couetteEnergyInnerProduct_re_nonneg`, `eq:IP`).
- **`## Formalization Notes`**: Detailed notational clarifications and v3 alignment notes for `arXiv:2506.08118v3`.
