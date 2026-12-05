# Incorporating Structural Uncertainty in Causal Decision Making (`arXiv:2507.23495v1`)

Lean 4 formalization of the mathematical definitions, assumptions, propositions, theorems, examples, and analytical comparative statics in Maurits Kaptein, *Incorporating structural uncertainty in causal decision making* (`arXiv:2507.23495v1`).

## Formalization Notes

During formalization of Maurits Kaptein, *Incorporating structural uncertainty in causal decision making* (`arXiv:2507.23495v1`, `BivariateCausalDecisions.tex`), three statement discrepancies in Section 4 required additional regularity hypotheses or sharpened conclusions. Each discrepancy is accompanied by a compiling counterexample and an adjusted formulation in [`Papers/arxiv_2507_23495/WhenMatters.lean`](Papers/arxiv_2507_23495/WhenMatters.lean).

### 1. Proposition 1 (`\label{prop:1}`, lines 256–263): Uniqueness of Limiting Optimal Actions

- **Source statement**: Proposition 1 states that as $P(\mathcal{G}_1 \mid \mathbf{D}) \to 1$, $a_{MA} \to a_{MS}$ and both converge to "the optimal action under $\mathcal{G}_1$" (and symmetrically to "the optimal action under $\mathcal{G}_2$" as $P(\mathcal{G}_1 \mid \mathbf{D}) \to 0$).
- **Note**: Without assuming that the optimal action under $\mathcal{G}_1$ (respectively $\mathcal{G}_2$) is unique, the set of minimizers of $R_1$ (respectively $R_2$) can contain multiple points, allowing $a_{MA}(p_1)$ and $a_{MS}(p_1)$ to select distinct minimizers as $p_1 \to 1$.
- **Counterexample**: `Papers.arxiv_2507_23495.counterexample_prop1_nonunique` in [`WhenMatters.lean`](Papers/arxiv_2507_23495/WhenMatters.lean) takes $A = [0, 1]$, $R_1(a) = 0$, and $R_2(a) = a$. Every $a \in [0, 1]$ is optimal under $\mathcal{G}_1$, yet for every $p_1 \in [1/2, 1)$ the unique model-averaging action is $a_{MA}(p_1) = 0$ while $a_{MS}(p_1) = 1$ is a valid model-selection action at distance $1$.
- **Formalization**: Assuming a unique minimizer $a^*_1$ of $R_1$ on compact $A$ (respectively $a^*_2$ of $R_2$), `tendsto_modelAveragingAction_one` and `tendsto_dist_modelAveraging_modelSelection_one` (respectively `tendsto_modelAveragingAction_zero` and `tendsto_dist_modelAveraging_modelSelection_zero`) prove that both $a_{MA}(p_1)$ and $a_{MS}(p_1)$ converge to $a^*_1$ (respectively $a^*_2$) and $\mathrm{dist}(a_{MA}(p_1), a_{MS}(p_1)) \to 0$.

### 2. Proposition 2 (`\label{prop:2}`, lines 268–270): Unimodality / Convexity for Decision Convergence

- **Source statement**: Proposition 2 states that if $|a^*_1 - a^*_2| \le \varepsilon$, then regardless of structural uncertainty magnitude, $|a_{MA} - a_{MS}| \le \varepsilon$.
- **Note**: Under Assumption 1 (`\label{ass:regularity}`, compact action space and continuous expected losses) alone—even when $a^*_1$ and $a^*_2$ are unique—non-convex or multimodal losses $R_1, R_2$ can produce a weighted average $p_1 R_1 + (1 - p_1) R_2$ whose global minimizer $a_{MA}$ jumps far outside $[a^*_1, a^*_2]$.
- **Counterexample**: `Papers.arxiv_2507_23495.counterexample_prop2_general_continuous` in [`WhenMatters.lean`](Papers/arxiv_2507_23495/WhenMatters.lean) constructs continuous piecewise-linear losses $R_1, R_2$ on $A = [-1, 1]$ with unique minimizers $a^*_1 = -1/20$ and $a^*_2 = 1/20$ ($|a^*_1 - a^*_2| = 1/10$), yet at $p_1 = 1/2$ the unique model-averaging action is $a_{MA} = 1$, giving $|a_{MA} - a_{MS}| = 21/20 > 1/10$.
- **Formalization**: When $R_1$ and $R_2$ are unimodal around $a^*_1$ and $a^*_2$ on $A \subseteq \mathbb{R}$, `unimodal_modelAveraging_mem_Icc` and `unimodal_modelAveraging_dist_le` show $a_{MA} \in [\min(a^*_1, a^*_2), \max(a^*_1, a^*_2)]$ and $|a_{MA} - a_{MS}| \le |a^*_1 - a^*_2| \le \varepsilon$ (and `convexActionAveraging_dist_le` covers convex action combinations $a_{MA} = p_1 a^*_1 + (1 - p_1) a^*_2$).

### 3. Proposition 3 (`\label{prop:3}`, lines 292–300): Lower Bound Under $\kappa$-Sensitivity

- **Source statement**: Given Definition 1 (`\label{def:1}`, $|L(a_1, \mathcal{G}_i, \boldsymbol{\theta}_i) - L(a_2, \mathcal{G}_i, \boldsymbol{\theta}_i)| \ge \kappa \delta$ whenever $|a_1 - a_2| \ge \delta$) and $\Delta = |a^*_1 - a^*_2| > 0$, Proposition 3 claims
  $$\mathbb{E}[L(a_{MS}, \mathcal{G}^{\text{true}}, \boldsymbol{\theta}^{\text{true}})] - \mathbb{E}[L(a_{MA}, \mathcal{G}^{\text{true}}, \boldsymbol{\theta}^{\text{true}})] \ge \kappa \cdot \Delta \cdot \min\{P(\mathcal{G}_1 \mid \mathbf{D}), P(\mathcal{G}_2 \mid \mathbf{D})\} \cdot P_{\text{err}}.$$
- **Note**: For linear (or piecewise-linear) $\kappa$-sensitive losses, the minimizer of $p_1 L_1(a) + (1 - p_1) L_2(a)$ can coincide with the model-selection action $a_{MS}$ even when $p_1 \in (1/2, 1)$ and $\Delta > 0$, yielding zero expected loss reduction while the right-hand side is strictly positive.
- **Counterexample**: `Papers.arxiv_2507_23495.counterexample_prop3` in [`WhenMatters.lean`](Papers/arxiv_2507_23495/WhenMatters.lean) takes $A = [0, 1]$, $L_1(a) = a$, and $L_2(a) = 1 - a$. Both losses are $1$-sensitive with unique minimizers $a^*_1 = 0$ and $a^*_2 = 1$ ($\Delta = 1$), yet at $p_1 = 3/5$ ($p_2 = 2/5 = P_{\text{err}}$) both strategies choose $a_{MS} = a_{MA} = 0$, incurring zero loss difference against the claimed lower bound $1 \cdot 1 \cdot (2/5) \cdot (2/5) = 4/25$.
- **Formalization**: Two sharp bounds hold unconditionally:
  1. `modelAveragedLoss_le_of_isModelAveragingAction` proves non-negativity of the posterior expected loss advantage: $0 \le R_{\mathrm{MA}}(a_{MS}) - R_{\mathrm{MA}}(a_{MA})$.
  2. For the quadratic intervention loss $L(a) = \frac{1}{2}(E_i - a)^2 + \lambda a^2$ of Section 6.4 (whose curvature is $\kappa = 1 + 2\lambda$), `quadratic_expected_loss_diff_exact` establishes the exact identity
     $$\Delta L = \frac{1 + 2\lambda}{2} \Delta^2 \min(p_1, 1 - p_1)^2,$$
     scaling quadratically in $\Delta$ and $\min(p_1, 1 - p_1)$.

## Source & Attribution

- **Title**: *Incorporating structural uncertainty in causal decision making*
- **Author(s)**: Maurits Kaptein
- **Copyright**: Copyright © 2025 Maurits Kaptein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.23495 (`arXiv:2507.23495v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations live inside `Papers.arxiv_2507_23495` and are exported through [`Papers/arxiv_2507_23495.lean`](Papers/arxiv_2507_23495/).
- **Mathematical Coverage**: Covers all formal definitions, regularity and hierarchical-model assumptions, propositions, theorems, decision examples, and closed-form comparative statics in Sections 3–5 of `BivariateCausalDecisions.tex` (`arXiv:2507.23495v1`), including Section 6.1 and Sections 6.4–6.5. The empirical R Monte Carlo simulation tables/figures in Section 6.6 and qualitative future-work discussion in Sections 7–8 contain no mathematical theorems and are out of scope.
- **Statement Discrepancies**: Three minor statement issues in Propositions 1–3 are documented in `## Formalization Notes` alongside compiling counterexamples and adjusted formulations.

## Module Map

1. **[`Papers/arxiv_2507_23495.lean`](Papers/arxiv_2507_23495/)**: Root umbrella exporting all formalization modules.
2. **[`Papers/arxiv_2507_23495/Framework.lean`](Papers/arxiv_2507_23495/Framework.lean)**:
   - Candidate bivariate causal graphs `BivariateGraph` ($\mathcal{G}_1 : X \to Y$ and $\mathcal{G}_2 : Y \to X$) and measure-theoretic structural causal models `ForwardSCM`, `ReverseSCM`, and `BivariateSCM` built from `MeasureTheory.ProbabilityMeasure` and `ProbabilityTheory.Kernel`.
   - Pearl's intervention operator `BivariateSCM.doX`, causal effect functional `causalEffect` ($\tau_i(x)$), average treatment effect `ate` ($\mathrm{ATE}_i$), marginal causal effect `marginalCausalEffect` ($E_i(x)$), and vanishing causal-effect theorems under $\mathcal{G}_2$ (`causalEffect_reverse_const`, `ate_reverse_eq_zero`, `marginalCausalEffect_reverse_eq_zero`).
   - Decision regularity conditions `RegularDecisionProblem` (Assumption 1), existence of optimal actions (`exists_optimalAction₁`, `exists_optimalAction₂`, `exists_modelSelectionAction`, `exists_modelAveragingAction`), and model selection (`IsModelSelectionAction`) vs. model averaging (`IsModelAveragingAction`).
   - Heteroskedastic and nonlinear DGP causal effect formulas (`heteroskedasticCausalEffect`, `nonlinearCausalEffect`, derivatives, and interval-integral ATE identities).
3. **[`Papers/arxiv_2507_23495/WhenMatters.lean`](Papers/arxiv_2507_23495/WhenMatters.lean)** (`\label{sec:when_matters}`, Sections 6.4–6.5):
   - Proposition 1: Convergence of model-averaging and model-selection actions to the unique optimal action under $\mathcal{G}_1$ as $P(\mathcal{G}_1 \mid \mathbf{D}) \to 1$ and under $\mathcal{G}_2$ as $P(\mathcal{G}_1 \mid \mathbf{D}) \to 0$, midpoint maximum divergence `convexActionAveraging_dist_ms_le_midpoint`, and non-uniqueness counterexample `counterexample_prop1_nonunique`.
   - Proposition 2: Convex action averaging bound `convexActionAveraging_dist_le`, general continuous multimodal counterexample `counterexample_prop2_general_continuous`, and unimodal repair `unimodal_modelAveraging_mem_Icc` / `unimodal_modelAveraging_dist_le`.
   - Definition 1 & Proposition 3: $\kappa$-sensitivity `IsKappaSensitive`, linear-loss counterexample `counterexample_prop3`, Bayes-risk dominance `modelAveragedLoss_le_of_isModelAveragingAction`, and exact quadratic loss difference `quadratic_expected_loss_diff_exact`.
   - Examples 1–2 and Sections 6.4–6.5 comparative statics: binary treatment thresholds (`treatmentLoss`, `isOptimalActionOn_binary_treatment_one`, `isOptimalActionOn_binary_treatment_zero`), general and marginal quadratic intervention losses (`continuousInterventionLoss`, `quadraticInterventionLoss`), closed-form MA/MS actions (`quadraticModelAveraging_eq`, `quadraticModelSelection_eq`), and monotonicity in posterior certainty, effect magnitude $|E_1|$, and intervention cost $\lambda$.
4. **[`Papers/arxiv_2507_23495/Optimality.lean`](Papers/arxiv_2507_23495/Optimality.lean)**:
   - Assumption 2: Well-specified hierarchical Bayesian causal model `HierarchicalCausalModel` and two-component mixture constructor `HierarchicalCausalModel.ofTwoComponentMixture`.
   - Theorem 1: Bayesian optimality of model averaging (`bayes_optimal_posterior_loss`, `bayes_optimal_isMinOn`, `bayes_optimal_le_modelSelection`).
   - Theorem 2: Frequentist risk `frequentistRisk`, law of total expectation for finite-range and general measurable decision rules (`frequentistRisk_eq_expected_posterior_of_finiteRange`, `frequentistRisk_eq_expected_posterior_of_measurable`), and frequentist optimality of model averaging (`frequentist_optimal_modelAveraging_of_finiteRange`, `frequentist_optimal_modelAveraging`).
   - Proposition 4 & Example 3: Suboptimality under posterior misspecification (`misspecified_posterior_suboptimal`), failure of action averaging under hard-threshold losses (`extremeThresholdLoss_actionAveraging_fails`), and joint non-vacuity witness `nonvacuous_hierarchical_model_witness`.
