# Stochastic Joint Replenishment in High Dimensions (`arXiv:2511.11830v2`)

Formalization in Lean 4 of the mathematical definitions, stochastic identities, discrete-time MDP
reductions, periodic and renewal benchmark propositions, and parameter validations from Barış Ata,
Wouter van Eekelen, and Yuan Zhong, *"A Computational Method for Solving the Stochastic Joint
Replenishment Problem in High Dimensions"* (`minor1.tex`,
`arXiv:2511.11830v2`).

## Source & Attribution

- **Title**: *A Computational Method for Solving the Stochastic Joint Replenishment Problem in High Dimensions*
- **Author(s)**: Barış Ata, Wouter van Eekelen, Yuan Zhong
- **Copyright**: Copyright © 2026 Barış Ata, Wouter van Eekelen, Yuan Zhong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.11830 (`arXiv:2511.11830v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The notes below document two boundary side conditions identified while formalizing
`minor1.tex` (`arXiv:2511.11830v2`). Each entry cites the exact
compiled source location, states the boundary behavior, and references the compiling Lean witness
and sharpened theorems.

### 1. Deep-backlog boundary in `eq:single_order_up_to_level` (§5)

- **Source location**: `minor1.tex`, §5 (*Simulation and optimization*), lines 1154–1176,
  Eq. `eq:single_order_up_to_level`.
- **Printed claim**: Assuming the optimal solution $y^* \ne 0$, the paper rewrites
  $H_\theta(x + y) + c(y) + \sum_{i=1}^d c_i x_i$ over $y \in \mathbb{R}_+^d$ as
  $$\min_{y \in \mathbb{R}_+^d} \left\{ H_\theta(x+y) + c(y) + \sum_{i=1}^d c_i x_i \right\}
    = \min_{y \in \mathbb{R}_+^d} \left\{ H_\theta(x+y) + c(x+y) \right\}
    \ge \min_{z \in \mathbb{R}^d} \left\{ H_\theta(z) + c(z) \right\},$$
  noting that $c(y^*) + \sum_{i=1}^d c_i x_i = c(x + y^*)$ when $y^* \ne 0$.
- **Boundary condition**: Under the paper's ordering cost `sjrpOrderCost`
  ($c(v) = c_0 + \sum_{i=1}^d c_i v_i$ if $\sum_i v_i > 0$ and $0$ otherwise),
  $c(y^*) + \sum_i c_i x_i = c(x + y^*)$ holds when both $\sum_i y^*_i > 0$ and
  $\sum_i (x_i + y^*_i) > 0$. In a deep backlog where $\sum_i (x_i + y^*_i) \le 0$, $c(x + y^*) = 0$
  even when $y^* \ne 0$.
- **Lean witness and sharp formulations** ([AlgorithmAndScaling.lean](Papers/arxiv_2511_11830/AlgorithmAndScaling.lean)):
  - Boundary witness on `sulemOneDimCosts` with $H(z) = 10 z_0^2$, $x = ![-2]$,
    $y^* = ![39/20] \ne 0$, and $z^* = 0$:
    `Papers.arxiv_2511_11830.singleOrderUpTo_nonposPostState_counterexample` shows
    that $y^*$ globally minimizes `sjrpImpulseObjective` over `nonnegOrderSet 1` and $z^*$
    globally minimizes `sjrpSingleOrderUpToObj` over $\mathbb{R}$ with $x \le z^*$, yet
    $x + y^* = ![-1/20]$ gives $c(y^*) + c_1 x_1 = 29/20 \ne 0 = c(x + y^*)$ and
    $y^* \ne z^* - x$.
  - Exact positive-order formulations (`sjrpOrderUpToFixedAffineObj`, `sjrpSingleOrderUpToObj`):
    `sjrpImpulseObjectiveAlt_eq_orderUpToFixedAffineObj` (for $\sum_i y_i > 0$),
    `sjrpImpulseObjective_isMinOn_posOrder_of_orderUpTo`,
    `sjrpImpulseObjective_isMinOn_nonnegOrderSet_of_orderUpTo` (full orthant when ordering to
    $z^*$ strictly improves over $y = 0$), and
    `sjrpImpulseObjective_isMinOn_posOrder_of_singleOrderUpTo_of_nonneg` (directly recovering the
    printed `sjrpSingleOrderUpToObj` equivalence when $x \in \mathbb{R}_+^d$, e.g. the initial
    simulation state $x_0 = 0$).

### 2. Zero-cycle-demand boundary in Proposition `prop:RQS`(a) (App. C.2)

- **Source location**: `minor1.tex`, Appendix C.2 (*Benchmark Policies*, `$(R,Q,S)$ policy`),
  lines 3233–3246, Proposition `prop:RQS`(a).
- **Printed claim**: Under a given $(R,Q,S)$ policy with $S \ge 0$ componentwise, an order placed
  at $t = 0$, and $\exists i,\, S_i > 0$, Proposition `prop:RQS`(a) states the expected total
  discounted fixed cost of ordering as
  $$\frac{c_0}{1 - \mathbb{E}[\gamma^{\tilde{R}}]}, \qquad \tilde{R} = \min\{R_Q, R\}.$$
- **Boundary condition**: The formula `c_0 / (1 - E[\gamma^{\tilde R}])` (`rqsFixedCostFormula`)
  holds whenever a setup fee $c_0$ is incurred at every epoch $\tilde{R}_k$, or when aggregate cycle
  demand $D_{\mathrm{agg}}^{(\tilde{R})} = \sum_{i=1}^d D_i^{(\tilde{R})}$ is almost surely strictly
  positive (for example when $R_Q \le R$ a.s. with $Q > 0$). When $R < R_Q$ and
  $\mathbb{P}(D_{\mathrm{agg}}^{(R)} = 0) > 0$ (e.g., for Poisson demand), the model's ordering cost
  `sjrpOrderCost` charges $c(0) = 0$ on a zero-demand review cycle, giving the exact expression
  $$c_0 + \frac{c_0 \,\mathbb{E}\!\left[\mathbf{1}_{\{0 < D_{\mathrm{agg}}\}} \gamma^{\tilde{R}}\right]}{1 - \mathbb{E}[\gamma^{\tilde{R}}]}$$
  (`rqsFixedCostExact`). (Note that Proposition `prop:RS`(a) at `minor1.tex:2962–2975` explicitly
  includes the corresponding $\mathbb{P}(\sum_{i=1}^d D_i^{(R)} > 0)$ factor; meanwhile,
  Proposition `prop:RQS`(b) and the optimal base-stock reduction `eq:optimalbasestock_RQS` do not
  depend on part (a) and hold unconditionally.)
- **Lean witness and exact theorems** ([HybridBenchmarks.lean](Papers/arxiv_2511_11830/HybridBenchmarks.lean)):
  - `prop_RQS_fixed_cost_infinitePi` (fixed cost $c_0$ paid at every cycle boundary),
  - `prop_RQS_fixed_cost_of_pos_demand` (exact `rqsFixedCostFormula` under `sjrpOrderCost` when
    $0 < D_{\mathrm{agg}}$ a.s., witnessed by `atkinsTwoDim_rqs_posDemand_witness`),
  - `prop_RQS_fixed_cost_exact` and `rqsFixedCostExact_lt_formula` (exact `sjrpOrderCost` fixed
    cost and strict gap when $\mathbb{P}(\neg(0 < D_{\mathrm{agg}})) > 0$, witnessed on
    `atkinsTwoDimBaseCosts` by `atkinsTwoDim_rqs_witness` and, under full standing i.i.d.
    nonnegative demand with positive-definite covariance, by
    `Papers.arxiv_2511_11830.prop_RQS_fixed_cost_iid_counterexample`),
  - `prop_RQS_item_cost` (Proposition `prop:RQS`(b)) and `rqsOptimalBaseStockObj_isMinOn_iff` /
    `rqsOptimalBaseStockObj_isMinOn_iff_of_stopping` (`eq:optimalbasestock_RQS`).

## Module Map

| Module | Sections / Labels | Main Contents |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2511_11830/Defs.lean) | §3–4, §6–7, App. A, C, D | `SJRPCosts`, concrete 1D/2D/12D/50D instances, discrete MDP & Bellman operators (`discreteBellmanZ`), continuous impulse control, HJB QVI, reference process, target feasible set `sjrpTargetFeasibleSet`, remainders `A`, `B` |
| [MethodDefs.lean](Papers/arxiv_2511_11830/MethodDefs.lean) | §5, §7, App. B, C.2, D | `squaredRectifier`, Euler–Maruyama discretization, `sjrpEmpiricalLoss`, HJB policy extraction & stationarity, `TrainingHyperparameters` (`tab:hyperparams`), `(R, S)` / `(Q, S)` / `(R, Q, S)` / can-order / comparison defs |
| [StochasticIdentity.lean](Papers/arxiv_2511_11830/StochasticIdentity.lean) | §3–4, App. A, D | Brownian demand mean/covariance, `sjrpDiffusionOp` linearity & `homEllipticOp`/`ellipticHamiltonian` bridge, compound Poisson reference-policy stability `α < 1`, `generalized_ito_to_align_ito`, HJB remainder nonpositivity, `lemma_derivation`, 1D witnesses |
| [AlgorithmAndScaling.lean](Papers/arxiv_2511_11830/AlgorithmAndScaling.lean) | §5, App. B, D | Lognormal moment-matching existence/uniqueness, Euler–Maruyama & empirical loss properties, HJB policy extraction, `eq:single_order_up_to_level` deep-backlog witness & positive-order reductions, stationarity `eq:stationary_conditionZ`, `V_κ = κ V` scaling, `Δt ≤ 0.005` (`N = 100`, `T ≤ 0.2`) |
| [DiscreteMDP.lean](Papers/arxiv_2511_11830/DiscreteMDP.lean) | §3, App. C.1 | Lattice invariance & cost nonnegativity, `prop:mdpequiv` (`eq:bellman` ↔ `eq:bellman_z` over `ℝ₊^d` and `ℕ₀^d`/`ℤ^d`), coercivity, finite sublevel sets, lossless state-space truncation `prop_boundedOrderUpTo_and_stateTruncation` |
| [PeriodicBenchmarks.lean](Papers/arxiv_2511_11830/PeriodicBenchmarks.lean) | §6–7, App. C.2 | Poisson & negative binomial CV/moment matching across 12D/50D problems, `prop:RS` (`eq:RS_ordering0`, `eq:RS_ordering1`, `eq:RS_inv`, `eq:optimalbasestock`), can-order bounds, `matches`/`beats` trichotomy, `tab:2d_results` verification |
| [RenewalBenchmarks.lean](Papers/arxiv_2511_11830/RenewalBenchmarks.lean) | App. C.2, D | `(Q, S)` stopping time `ae_one_le_qsAggregateStoppingTime_of_iid` (`eq:R_Q`), `Measure.infinitePi` discounted renewal-reward proof of `prop:QS` (`eq:QS_fixed_cost`, `eq:QS_item_cost`), `eq:optimalbasestock_QS`, non-vacuous `(Q, S)` witnesses, 1D Sulem benchmark |
| [HybridBenchmarks.lean](Papers/arxiv_2511_11830/HybridBenchmarks.lean) | App. C.2 | Hybrid `(R, Q, S)` stopping time `rqsAggregateStoppingTime` ($\tilde{R} = \min\{R_Q, R\}$), `prop:RQS`, exact `sjrpOrderCost` fixed cost `rqsFixedCostExact`, `eq:optimalbasestock_RQS`, non-vacuous `(R, Q, S)` witnesses |

All declarations live strictly inside `namespace Papers.arxiv_2511_11830`, exported via
[arxiv-2511.11830.lean](Papers/arxiv_2511_11830/).
