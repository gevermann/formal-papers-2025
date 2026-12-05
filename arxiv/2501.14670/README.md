# Safe Adaptive NMPC Using Ellipsoidal Tubes (`arXiv:2501.14670`)

A complete Lean 4 formalization of the mathematical definitions, lemmas, algorithm invariants,
recursive feasibility, and closed-loop stability theorems in Johannes Buerger and Mark Cannon,
*Safe adaptive NMPC using ellipsoidal tubes* (`arXiv:2501.14670`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
Johannes Buerger and Mark Cannon, *Safe adaptive NMPC using ellipsoidal tubes*
(`arXiv:2501.14670v2`, `ecc_ellipsoidal_anmpc_final.tex`),
together with formal counterexamples and amended statements in Lean 4.

### 1. Missing $\gamma$ Factor in $\hat{\sigma}$ and $\bar{\sigma}$ (Lemma 5, Theorem 1, and Theorem 2)

- **Compiled locations**:
  - Equation `(33)`, Equation `(35)`, and Lemma 5 in Section VI;
  - Problem `(19)` in Section V, and Theorem 1 and Theorem 2 (Equation `(38)`) in Section VII.
- **Note**:
  In Section VI, the paper defines $\gamma^2 = (1 - \hat{\lambda}^{1/2})^{-1}$ and
  $$\hat{\sigma} = \gamma \sigma + \gamma \hat{\lambda}^{\hat{N}/2}\bigl(d_{\hat{\Phi}} r_{\max} + d_\Theta L \|x_N^0\|_V\bigr),$$
  and in Theorem 2 defines
  $$\bar{\sigma} = \gamma \sigma + \gamma \hat{\rho}\bigl(d_{\hat{\Phi}} + d_\Theta L\bigr).$$
  In the proof of Lemma 5, the final summand
  $$l_{N+\hat{N}}^2 = \gamma^2\bigl(\hat{\lambda}^{\hat{N}/2}(\|x_{N+1}^0\|_V + \|z_{N+1}\|_V) + \beta_{N+\hat{N}+1}\bigr)^2$$
  is bounded using $(\hat{\lambda}^{1/2} a + b)^2 \leq \hat{\lambda}^{1/2} a^2 + b^2 / (1 - \hat{\lambda}^{1/2}) = \hat{\lambda}^{1/2} a^2 + \gamma^2 b^2$. Multiplying by the outer $\gamma^2$ weight produces $\gamma^4 b^2$ rather than $\gamma^2 b^2$. Consequently, Equation `(33)` (Lemma 5) does not hold in general with $\hat{\sigma}$ as written, which in turn breaks the paper's proof of the $i = 1$ inter-step cost-decrease constraint in Problem `(19)` (used in Theorem 1) and the closed-loop cost bound in Equation `(38)` (Theorem 2). Note that `Counterexamples.lean` formally refutes Lemma 5 / Equation `(33)` directly rather than Equation `(38)` itself. Multiplying $\hat{\sigma}$ and $\bar{\sigma}$ by $\gamma$ repairs Lemma 5 and restores the proofs of Theorem 1 and Theorem 2:
  $$\hat{\sigma}_{\mathrm{corr}} = \gamma^2 \sigma + \gamma^2 \hat{\lambda}^{\hat{N}/2}\bigl(d_{\hat{\Phi}} r_{\max} + d_\Theta L \|x_N^0\|_V\bigr) = \gamma \hat{\sigma},$$
  $$\bar{\sigma}_{\mathrm{corr}} = \gamma^2 \sigma + \gamma^2 \hat{\rho}\bigl(d_{\hat{\Phi}} + d_\Theta L\bigr) = \gamma \bar{\sigma}.$$
- **Formal counterexample and repair**:
  - `Papers/arxiv_2501_14670/Counterexamples.lean` (`counterexample_standing_hypotheses`,
    `counterexample_lemma5_paper_sigmaHat`, `counterexample_terminal_decrease_paper_sigmaHat`)
    constructs an explicit 1-dimensional instance ($V = 1$, $Q = \frac{3}{4}$, $R = 1$, $K = 0$,
    $\hat{\lambda} = \frac{1}{4}$, $\gamma = \sqrt{2}$, $\sigma = 1$, $d_{\hat{\Phi}} = 0$,
    $d_\Theta = 1$, $L = 1$, $\hat{N} = 1$, $\hat{\rho} = 1000$, $\|x_N^0\|_V = 100$, $z_N = 0$,
    $\beta_N = 0$) satisfying all standing LMI, contraction, and terminal-set hypotheses, for
    which the left-hand side of Equation `(33)` is strictly less than $1300.5$ while the right-hand
    side with the paper's $\hat{\sigma}$ equals $2298$.
  - `lemma5_term_cost_repaired` (`TerminalDesign.lean`), `counterexample_repaired_by_sigmaHatCorr`
    (`Counterexamples.lean`), Theorem 1 (`theorem1_inter_step_feasibility` and
    `theorem1_recursive_feasibility` in `RecursiveFeasibility.lean`, using the repaired
    `termSigmaHatCorr` in Problem `(19)`'s $i = 1$ cost-decrease constraint), and Theorem 2
    (`theorem2_closed_loop_constraints_and_cost` in `RecursiveFeasibility.lean`) prove the sharp
    amended bounds using `termSigmaHatCorr` and `uniformSigmaBarCorr`.

### 2. Typographical Index and Notation Slips

1. **Disturbance vertex index in Lemma 1** (Equation `(17)`):
   The maximum is written over $r \in \mathbb{N}_{\nu_r}$ instead of $r \in \mathbb{N}_{\nu_w}$.
   Formalized with $r \in \nu_w$ in `tubeContractionRate` (`TubeMembership.lean`).
2. **Contraction exponent in Lemma 3** (Equation `(27)`):
   The inequality is printed as $\|z_{k+1}\|_V \leq \hat{\lambda}^{i/2} \|z_k\|_V$ instead of
   $\hat{\lambda}^{1/2} \|z_k\|_V$ (cf. Equation `(26)`). Formalized with $\hat{\lambda}^{1/2}$
   in `lemma3_term_tube` (`TerminalDesign.lean`).
3. **Horizon state index in Equation `(31)` and Remark 2** (Equation `(32)`):
   The final term is printed as $\|x_k^0\|_V$ rather than $\|x_N^0\|_V$. Formalized with
   $\|x_N^0\|_V$ in `termHorizonCond` (`TerminalDesign.lean`).
4. **Definition of $\gamma$ in Algorithm 2** (Line 1):
   Line 1 of Algorithm 2 prints $\gamma \gets 2\|V^{-1/2}\|_{\hat{Q}}^2 / (1 - \hat{\lambda}^{1/2})$,
   whereas Section VI and the proof of Lemma 5 use $\gamma^2 = 1/(1 - \hat{\lambda}^{1/2})$.
   Formalized with $\gamma = (1 - \hat{\lambda}^{1/2})^{-1/2}$ in `termGamma` (`TerminalDesign.lean`).
5. **Omitted Lipschitz factor $L$ in Lemma 6** (Equation `(36)` and its proof):
   Equation `(36)` prints $d_\Theta \|x_k^0\|_V$ without the Lipschitz factor $L$ present in
   Equation `(28)` ($d_\Theta L \|x_k^0\|_V$), and the proof of Lemma 6 prints
   $V - \frac{1}{\gamma}(Q + K^\top R K) \preceq \hat{\lambda} V$ instead of
   $V - (Q + K^\top R K) \preceq \hat{\lambda} V$. Formalized with $d_\Theta L \|x_k^0\|_V$ in
   `lemma6_beta_dynamics_term_bound` (`RecursiveFeasibility.lean`).

## Source & Attribution

- **Title**: *Safe adaptive NMPC using ellipsoidal tubes*
- **Author(s)**: Johannes Buerger, Mark Cannon
- **Copyright**: Copyright © 2025 Johannes Buerger, Mark Cannon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.14670 (`arXiv:2501.14670v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All mathematical definitions and results in Sections II–VIII of
  `ecc_ellipsoidal_anmpc_final.tex` are formalized inside
  `namespace Papers.arxiv_2501_14670` under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), including Definition 1, Lemmas 1–6, Remarks 2–3, Problem `(19)`, Algorithm 1,
  Theorem 1, Theorem 2, and the quadratic-nonlinearity plant model of Section VIII (excluding
  only the empirical Gurobi/Yalmip runtime benchmark table in Table I).
- As documented in `## Formalization Notes`, Lemma 5 (Equation `(33)`) does not hold in general
  with $\hat{\sigma}$ as written (formally refuted in `Counterexamples.lean`), which breaks the
  paper's proof of Theorem 1's $i = 1$ inter-step cost-decrease constraint and Theorem 2's
  closed-loop cost bound (Equation `(38)`). Both the counterexamples refuting Lemma 5 / Equation
  `(33)` and the amended theorems using $\hat{\sigma}_{\mathrm{corr}} = \gamma \hat{\sigma}$ and
  $\bar{\sigma}_{\mathrm{corr}} = \gamma \bar{\sigma}$ (`lemma5_term_cost_repaired`,
  `theorem1_inter_step_feasibility`, `theorem1_recursive_feasibility`,
  `theorem2_closed_loop_constraints_and_cost`) are proved in Lean 4.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2501_14670.lean` | Barrel | Re-exports all formalization modules |
| `Papers/arxiv_2501_14670/QuadraticEllipsoids.lean` | Sections I, IV–VI | `quadNormSq`, `quadNorm`, `scaledEllipsoid`, `ellipsoid_shift_subset_polyhedron_iff`, `inscribedRadius`, `quadOpNormSq`, `posSemidef_fromBlocks_iff_schur₂₂`, `sq_add_le_weighted_sq` |
| `Papers/arxiv_2501_14670/LinearizationDynamics.lean` | Sections II–III | `affineParamDynamics`, `prestabilizedDynamics`, `nominalRollout`, `zeroOrderError`, `firstOrderError`, `taylor_expansion_eq`, `perturbation_decomp_step`, `segment_sub_mem_polytope_of_hasFDeriv`, `firstOrderError_mem_convexHull`, `dynamics_mem_convexHull_ldi` |
| `Papers/arxiv_2501_14670/TubeMembership.lean` | Sections IV–V | `disturbanceMetric`, `tubeContractionRate`, `tubeBlockLMI`, `tubeBlockLMI_posSemidef_iff`, `lemma1_beta_mode1_dynamics`, `tube_membership_step`, `stageCostUpperBound`, `stageCost_le_stageCostUpperBound` |
| `Papers/arxiv_2501_14670/TerminalDesign.lean` | Section VI | `terminalCostLMI`, `lemma2_cost_bound`, `terminalCostLMI_scale_disturbance`, `terminalContractionRate`, `paramL1Diam`, `ldiQuadDiam`, `lemma3_term_tube`, `inTerminalSet`, `termHorizonCond`, `lemma4_termset_invariant`, `remark2_finite_horizon_exists`, `termCostSeqSq`, `termSigmaHatCorr`, `lemma5_term_cost_repaired` |
| `Papers/arxiv_2501_14670/RecursiveFeasibility.lean` | Sections III, VII | `lemma6_beta_dynamics_term_bound`, `TubePlan`, `SubproblemFeasible`, `shiftTubePlan`, `Algo1IntraStepAccepted`, `algo1IntraStepAccepted_fallback`, `subproblemFeasible_terminal_bounds`, `theorem1_intra_step_feasibility`, `theorem1_inter_step_feasibility`, `theorem1_recursive_feasibility`, `uniformSigmaBarCorr`, `theorem2_closed_loop_constraints_and_cost`, `remark3_uniformSigmaBarCorr_mono` |
| `Papers/arxiv_2501_14670/Counterexamples.lean` | Sections VI–VII | `counterexample_standing_hypotheses`, `counterexample_lemma5_paper_sigmaHat`, `counterexample_terminal_decrease_paper_sigmaHat`, `counterexample_repaired_by_sigmaHatCorr` |
| `Papers/arxiv_2501_14670/QuadraticBenchmark.lean` | Section VIII | `quadraticPlantDynamics`, `quadraticPlantFiGen_sub_norm_le`, `quadraticPlant_hasFDerivAt`, `quadraticPlant_firstOrderError_exact`, `quadraticPlantHorizon2Plan`, `quadraticPlant_subproblemFeasible_horizon2`, `quadraticPlant_joint_nonvacuity` |
