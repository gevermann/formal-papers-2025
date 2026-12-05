# Differentiating Through Power Flow Solutions for Admittance and Topology Control

Lean 4 formalization of Talkington, Turizo, Dorado-Rojas, Gupta, and Molzahn, *Differentiating Through Power Flow Solutions for Admittance and Topology Control* (`arXiv:2510.17071v1`).

## Formalization Notes

All references below are to the compiled LaTeX source (`main_r4.tex`) of Samuel Talkington, Daniel Turizo, Sergio A. Dorado-Rojas, Rahul K. Gupta, and Daniel K. Molzahn, *Differentiating Through Power Flow Solutions for Admittance and Topology Control* (`arXiv:2510.17071v1`).

### 1. Column and Row Dimensions of $\boldsymbol{F}(\boldsymbol{x})$ and $\mathring{\boldsymbol{A}}_n$ (Section II-A, Lemma 1)

- **Source location**: `main_r4.tex`, Section II-A, Lemma 1 (lines 251–260) and line 264.
- **Note**: Lemma 1 states $\boldsymbol{F} : \mathbb{C}^n \to \mathbb{C}^{n \times n(n-1)/2}$ and $\mathring{\boldsymbol{A}}_{(\cdot)} : n \mapsto \{-1,0,1\}^{n(n-1)/2 \times n}$, whereas Eq. (6) (line 245) defines $\boldsymbol{w} \in \mathbb{C}^{n(n+1)/2}$ by concatenating the $n(n-1)/2$ branch admittances with the $n$ nodal self-admittances, and Eq. (8) (lines 266–296) appends the $n \times n$ identity block $\mathbf{I}_n$. Consequently, $\mathring{\boldsymbol{A}}_n \in \mathbb{C}^{n(n+1)/2 \times n}$ and $\boldsymbol{F}(\boldsymbol{x}) \in \mathbb{C}^{n \times n(n+1)/2}$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2510_17071.erratum_lemma1_col_dim` (`Papers/arxiv_2510_17071/Model.lean`) constructs a two-bus network with flat voltage $\boldsymbol{x} = (1, 1)^\top$, zero branch admittance, and unit shunt admittance $y_1 = 1$, showing $(\overline{\boldsymbol{s}})_1 = 1 \neq 0$, which cannot equal $\boldsymbol{M}\boldsymbol{0}$ for any $2 \times \binom{2}{2}$ matrix $\boldsymbol{M}$, whereas `completePowerFlowMatrix 2 x` has $2(2+1)/2 = 3$ columns and satisfies `lemma_special_pf_eqns`.

### 2. Transpose vs. Hermitian Conjugate Transpose with Phase-Shifting Transformers (Section II-A, Eq. (9a))

- **Source location**: `main_r4.tex`, Section II-A, Eq. (9a) (line 301) and lines 309–316.
- **Note**: Eq. (9a) writes $\overline{\boldsymbol{s}} = \mathrm{diag}(\overline{\boldsymbol{x}})\,\mathring{\boldsymbol{A}}_n^\top\,\mathrm{diag}(\boldsymbol{w})\,\mathring{\boldsymbol{A}}_n\,\boldsymbol{x}$ and states in lines 309–316 that the phase-shifting transformer case follows by the same computation when $\boldsymbol{A}(n)$ is the complex generalized incidence matrix. When off-nominal complex tap ratios are present, the nodal admittance matrix is $\boldsymbol{Y} = \mathring{\boldsymbol{A}}_n^{\mathrm{H}}\,\mathrm{diag}(\boldsymbol{w})\,\mathring{\boldsymbol{A}}_n$ using the Hermitian conjugate transpose $\mathring{\boldsymbol{A}}_n^{\mathrm{H}}$ rather than the real transpose $\mathring{\boldsymbol{A}}_n^\top$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2510_17071.erratum_lemma1_phase_shift_transpose` and `Papers.arxiv_2510_17071.erratum_lemma1_phase_shift_pi_div_eight` (`Papers/arxiv_2510_17071/Model.lean`) exhibit a two-bus lossless phase-shifting transformer ($\tau_{\mathrm{from}} = e^{\mathrm{j}\pi/4}$ and $e^{\mathrm{j}\pi/8}$, $\tau_{\mathrm{to}} = 1$, $w_{\mathrm{br}} = \mathrm{j}$, $w_{\mathrm{sh}} = 0$, $\boldsymbol{x} = (1, 0)^\top$) where $\mathring{\boldsymbol{A}}^\top \mathrm{diag}(\boldsymbol{w})\mathring{\boldsymbol{A}}$ fails off-diagonal conjugate symmetry and yields spurious active power injection $-1 \neq 0$ (respectively $-1/\sqrt{2} \neq 0$), whereas $\mathring{\boldsymbol{A}}^{\mathrm{H}}\,\mathrm{diag}(\boldsymbol{w})\,\mathring{\boldsymbol{A}}$ preserves conjugate symmetry and exact active-power conservation (`selected_pf_eqns`).

### 3. Global $\mathrm{U}(1)$ Phase-Rotation Singularity of the Unreduced Mismatch Map (Section III-A, Unnumbered Mismatch Definition & Theorem 1)

- **Source location**: `main_r4.tex`, Section III-A, unnumbered mismatch definition and proof of Theorem 1 (lines 355–368).
- **Note**: The unnumbered mismatch display in the proof of Theorem 1 defines $\boldsymbol{\kappa}(\boldsymbol{v}_{\mathcal{P}}, \boldsymbol{\delta}; \boldsymbol{g}, \boldsymbol{b}) \in \mathbb{R}^{2n - g}$ over all $n$ bus phase angles $\boldsymbol{\delta} \in (-\pi, \pi]^n$ and all $n$ active power equations without fixing a slack-bus reference angle or omitting the slack active power equation. Because $\overline{\boldsymbol{s}}(\boldsymbol{v}, \boldsymbol{\delta} + \theta \mathbf{1}; \boldsymbol{w}) = \overline{\boldsymbol{s}}(\boldsymbol{v}, \boldsymbol{\delta}; \boldsymbol{w})$ for every $\theta \in \mathbb{R}$, the unreduced state derivative always annihilates $(0, \mathbf{1}_n) \neq 0$, rendering the unreduced state Jacobian singular for every $n \ge 1$ and violating local solution uniqueness.
- **Counterexample and formalization**:
  - `Papers.arxiv_2510_17071.erratum_unreducedKappa_phase_shift_invariant`, `erratum_unreducedKappa_not_locally_unique`, `erratum_unreducedKappa_solution_branch_not_unique`, and `erratum_unreducedKappa_fderiv_singular` (`Papers/arxiv_2510_17071/Defs.lean`) prove the $\mathrm{U}(1)$ invariance, non-uniqueness of solutions and $C^1$ branches, and kernel degeneracy of `unreducedKappa` for every $n \ge 1$.
  - Fixing $\delta_{\mathrm{slack}}$ at `bp.slack` and retaining the $n - 1$ non-slack active power equations yields `reducedKappa` (`Defs.lean`), on which `NoVoltageCollapse` is nonsingular (`twoBus_noVoltageCollapse_witness`) and Theorem 1 holds (`thm_dvdw_*` in `VoltageSensitivity.lean`).

### 4. Horizontal Block Padding in Shunt-Augmented Current Sensitivities (Section III-B.2, Eq. (20))

- **Source location**: `main_r4.tex`, Section III-B.2, Eq. (20a)–(20b) (lines 458–459).
- **Note**: Eq. (20a)–(20b) writes $\partial \boldsymbol{u}^{\mathrm{br}}/\partial \boldsymbol{w} = \mathrm{diag}(\boldsymbol{A}(n)\boldsymbol{x}) + \mathrm{diag}(\boldsymbol{w}^{\mathrm{br}})\boldsymbol{A}(n)\,\partial \boldsymbol{x}/\partial \boldsymbol{w}$ and $\partial \boldsymbol{u}^{\mathrm{sh}}/\partial \boldsymbol{w} = \mathrm{diag}(\boldsymbol{x}) + \mathrm{diag}(\boldsymbol{w}^{\mathrm{sh}})\,\partial \boldsymbol{x}/\partial \boldsymbol{w}$. Since $\boldsymbol{w} = [\boldsymbol{w}^{\mathrm{br}}; \boldsymbol{w}^{\mathrm{sh}}] \in \mathbb{C}^{n(n+1)/2}$ while $\mathrm{diag}(\boldsymbol{A}(n)\boldsymbol{x}) \in \mathbb{C}^{\binom{n}{2}\times\binom{n}{2}}$ and $\mathrm{diag}(\boldsymbol{x}) \in \mathbb{C}^{n\times n}$, the direct-term matrices require horizontal zero-block padding $[\mathrm{diag}(\boldsymbol{A}(n)\boldsymbol{x})\ \ \mathbf{0}]$ and $[\mathbf{0}\ \ \mathrm{diag}(\boldsymbol{x})]$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2510_17071.erratum_current_sensitivities_cross_block` (`Papers/arxiv_2510_17071/CurrentAndFlowSensitivity.lean`) witnesses the dimension mismatch $\binom{2}{2} \neq 3$ and $2 \neq 3$ for $n = 2$ and verifies the exact cross-block entry $\partial u^{\mathrm{br}}_0/\partial w^{\mathrm{sh}}_1 = -w^{\mathrm{br}}_0\,(\partial x_1/\partial w^{\mathrm{sh}}_1)$. The block-decomposed formulas are proved in `branchCurrents_wirtingerJacobian_inl`, `branchCurrents_wirtingerJacobian_inr`, `shuntCurrents_wirtingerJacobian_inl`, `shuntCurrents_wirtingerJacobian_inr`, and `augmentedCurrents_wirtingerJacobian`.

### 5. Missing Equality Sign and Repeated Label in Reactive Power Parameter Derivatives (Appendix A, Eq. (39c)–(39d))

- **Source location**: `main_r4.tex`, Appendix A, Eq. (39c)–(39d) (lines 860–861).
- **Note**: Eq. (39c) omits the second `=` sign, printing $\frac{\partial q_i}{\partial b_{ij}} = \frac{\partial q_i}{\partial b_{ji}} - v_i^2 + \mathds{1}\{j \neq i\} v_i v_j \cos(\delta_{ij})$ (which forces $0 = -v_i^2 + \mathds{1}\{j \neq i\} v_i v_j \cos(\delta_{ij})$ because $b_{ij} = b_{ji}$), and Eq. (39d) repeats $\frac{\partial q_i}{\partial g_{kj}} = 0$ instead of $\frac{\partial q_i}{\partial b_{kj}} = 0$ for $k, j \neq i$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2510_17071.erratum_apdx_q_to_b_eq_typo` (`Papers/arxiv_2510_17071/ParameterDerivatives.lean`) refutes the un-equated subtraction on a two-bus network at $\boldsymbol{v} = (2, 1)^\top$, $\boldsymbol{\delta} = (0, 0)^\top$ (where $-v_0^2 + v_0 v_1 \cos(\delta_{01}) = -2 \neq 0$) and verifies the corrected formulas `apdx_q_to_bBr_deriv`, `apdx_q_to_bBr_pair_deriv`, and `apdx_q_to_bSh_deriv`.

## Source & Attribution

- **Title**: *Differentiating Through Power Flow Solutions for Admittance and Topology Control*
- **Author(s)**: Samuel Talkington, Daniel Turizo, Sergio A. Dorado-Rojas, Rahul K. Gupta, Daniel K. Molzahn
- **Copyright**: Copyright © 2025 Samuel Talkington, Daniel Turizo, Sergio A. Dorado-Rojas, Rahul K. Gupta, Daniel K. Molzahn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.17071 (`arXiv:2510.17071v1`); arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Covers all analytical definitions, lemmas, assumptions, theorems, algorithms, and optimization formulations in the compiled source (`main_r4.tex` and `sections/switch_v2.tex`), including:
  - Section II: two-bus $\pi$-line admittance model (Figure 1), controllable admittance parameterization, complete-graph quadratic power-flow factorization (Lemma 1), and controllable-subset generalization with complex transformer tap ratios.
  - Section III-A: bus partitioning, slack-reduced power-flow mismatch map, Assumption 1, Theorem 1 via the Banach-space Implicit Function Theorem, coordinate sensitivity Jacobian Eq. (13), and Wirtinger voltage sensitivities Eq. (14).
  - Section III-B & III-C: shuntless branch current sensitivities Eqs. (15)–(17), shunt- and phase-shifter-augmented current Wirtinger sensitivities Eqs. (18)–(22), current magnitude sensitivities Eqs. (23)–(24), and polar, rectangular, and shunt-augmented directional line power flow sensitivities Eqs. (25)–(29).
  - Section IV & `sections/switch_v2.tex`: first-order admittance predictor with midpoint Taylor error bounds, continuous admittance voltage-regulation linear program (compactness, attainment of maximizers, and feasible-set/value monotonicity), discrete congestion switching formulation, squared current gradient, exact binary integrality of the continuous knapsack LP, soundness of Algorithm 1 (`QuickSwitch`), and expectation of Bernoulli randomized rounding.
  - Appendix A: closed-form partial derivatives of active and reactive nodal power injections with respect to branch and shunt conductances and susceptances Eqs. (37)–(39), proved equal to the entries of `paramJacobian`.
- **Empirical simulations**: Section V (Table I and benchmark plots on CIGRE LV, `case33bw`, and `case69bw`) reports numerical experiments rather than mathematical theorems and is not formalized.

## Module Map

- `Papers/arxiv_2510_17071.lean`: Top-level module re-exporting all submodules below.
- `Papers/arxiv_2510_17071/Model.lean`: $\pi$-line model, controllable branch admittance parameterization, complete-graph and subset-restricted power-flow factorizations, and Section II-A formalization notes witnesses.
- `Papers/arxiv_2510_17071/Defs.lean`: `BusPartition`, polar voltage/angle assembly, `unreducedKappa` $\mathrm{U}(1)$ singularity witnesses, `reducedKappa`, `stateJacobian`, `paramJacobian`, and `NoVoltageCollapse`.
- `Papers/arxiv_2510_17071/VoltageSensitivity.lean`: Smoothness, local uniqueness, implicit solution maps, Theorem 1 (`thm_dvdw_*`), Wirtinger voltage sensitivities, and concrete two-bus `NoVoltageCollapse` witness.
- `Papers/arxiv_2510_17071/ParameterDerivatives.lean`: Appendix A closed-form partial derivatives of active and reactive injections (`apdx_p_to_*`, `apdx_q_to_*`), equivalence with `paramJacobian`, and Appendix A reactive-block formalization note witness.
- `Papers/arxiv_2510_17071/CurrentAndFlowSensitivity.lean`: Shuntless and shunt-augmented line current sensitivities, current magnitude Wirtinger sensitivities, polar/rectangular/shunt line power flow sensitivities, and Eq. (20) cross-block padding witness.
- `Papers/arxiv_2510_17071/Applications.lean`: Linearized power-flow predictor and midpoint bounds, continuous admittance voltage-regulation LP, discrete congestion switching, exact binary knapsack LP theorem, `QuickSwitch` soundness, and Bernoulli rounding expectation.
