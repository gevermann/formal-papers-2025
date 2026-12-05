# Bus Fleet Electrification Planning Through Logic-Based Benders Decomposition and Restriction Heuristics (`arXiv:2508.05863v3`)

Lean 4 formalization of the mathematical optimization models, structural properties, dual reductions,
valid inequalities, Benders cut selection theory, accelerated logic-based Benders decomposition
(Algorithm 1), arc selection restriction heuristic (Algorithm 2), and strong NP-hardness reductions
from Robin Legault, Filipe Cabral, and Xu Andy Sun, *"Bus Fleet Electrification Planning Through
Logic-Based Benders Decomposition and Restriction Heuristics"* (`arXiv:2508.05863v3`, compiled
source `main_revision_arxiv.tex`).

## Source & Attribution

- **Title**: *Bus Fleet Electrification Planning Through Logic-Based Benders Decomposition and Restriction Heuristics*
- **Author(s)**: Robin Legault, Filipe Cabral, Xu Andy Sun
- **Copyright**: Copyright © 2026 Robin Legault, Filipe Cabral, Xu Andy Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.05863 (`arXiv:2508.05863v3`; compiled `main_revision_arxiv.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties (as-is, without representations or warranties of any kind under Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Source Coverage | Summary |
| --- | --- | --- |
| [`Papers/arxiv_2508_05863.lean`](Papers/arxiv_2508_05863/) | Umbrella | Re-exports all modules of `Papers.arxiv_2508_05863`. |
| [`Model.lean`](Papers/arxiv_2508_05863/Model.lean) | Sec. 3.2–3.3, Eqs. `(1)`–`(2)` | `StrategicState`, `BFEPInstance` (including Eq. `(1f)` `bebTarget` and `discountFactor ≤ 1`), `IsStrategicFeasible`, `OperationalVars`, `IsOperationalFeasible`, `IsOperationalLPFeasible`, `operationalValue`, `bfepOptimalValue`, scoped instances, and joint non-vacuity witness `exists_feasible_bfep_witness`. |
| [`CompactModelDefs.lean`](Papers/arxiv_2508_05863/CompactModelDefs.lean) | Sec. 3.3, Eq. `(3)` | Variable/row index types (`OpVarIdx`, `OpLinkRow`, `OpRouteRow`, `OpTotalRow`), vector conversions, and `scoped` `Fintype` instances. |
| [`CompactModelMatrices.lean`](Papers/arxiv_2508_05863/CompactModelMatrices.lean) | Sec. 3.3, Eq. `(3)` | Constraint matrices (`linkingMat`, `routeMat`, `compactNegMat`), RHS vectors, and linear operational cost vector `compactCostVec`. |
| [`CompactModelRoute.lean`](Papers/arxiv_2508_05863/CompactModelRoute.lean) | Sec. 3.3, Eq. `(3)` | Linear objective identity `compactCostVec_dotProduct_eq` and route-by-route inequality characterizations. |
| [`CompactModel.lean`](Papers/arxiv_2508_05863/CompactModel.lean) | Sec. 3.3, Eq. `(3)` (`model:operations`) | Equivalence between detailed operational feasibility and `LinearProgramming.IsIneqPrimalFeasible` (`isOperationalLPFeasible_iff_compact`, `isOperationalFeasible_iff_compact`). |
| [`Properties.lean`](Papers/arxiv_2508_05863/Properties.lean) | Sec. 3.4 (`remark2:IP_operational_model`, `remark3:monotonicity`), App. 1.2 (`ec:Example_operational_model`) | Cyclic battery/fleet conservation laws, recourse antitonicity (`operationalValue_antitone`, `operationalLPValue_antitone`), strict LP/IP integrality gap on a strategically feasible state (`operational_lacks_integrality_property`), and the 6-interval illustrative example (`plots/example_schedules.tex`). |
| [`OperationalIntegralityGap.lean`](Papers/arxiv_2508_05863/OperationalIntegralityGap.lean) | App. 1.1, Prop. 4 (`prop:lp_vs_ip`) | 50% minimum fleet-size gap: LP feasible at `n = 2` (and impossible for `n < 2`), IP infeasible for `n ≤ 2`, IP feasible at `n = 3` (`prop_lp_vs_ip`). |
| [`Preprocessing.lean`](Papers/arxiv_2508_05863/Preprocessing.lean) | Sec. 4.1.1, App. 1.1 (`def:bound_dominated_terminals`, `prop1:bound_dominated_terminals`, Eq. `(4)`) | Terminal dominance strict partial order (`IsDominatedTerminal`), bound `dominatedChargerBound`, and dual reduction validity `prop_bound_dominated_terminals`. |
| [`PreprocessingCounterexamples.lean`](Papers/arxiv_2508_05863/PreprocessingCounterexamples.lean) | Sec. 4.1.1 (`prop1:bound_dominated_terminals`) | Five counterexamples showing every structural hypothesis added in `prop_bound_dominated_terminals` (`non_nat_rho`, `initTermCharger`, `negInvest`, `maintCost`, `onRouteCost`) is required. |
| [`FleetSizeBounds.lean`](Papers/arxiv_2508_05863/FleetSizeBounds.lean) | Sec. 4.1.2, Eqs. `(5)`–`(6)` (`model:min_fleet`, `ineq:flett_size_lin_constraints`) | Route-level minimum depot BEB fleet function `minDepotFleetLB`, piecewise-linear lower-envelope convex hull membership `mem_convexHull_fleetSizeEpigraph_of_operationalFeasible`. |
| [`Decomposition.lean`](Papers/arxiv_2508_05863/Decomposition.lean) | Sec. 4.2, Eq. `(7)` (`prop2:LBBD`), Sec. 4.2.1 Eqs. `(8)`–`(9)`, Sec. 4.2.2 Eqs. `(10)`–`(15)` | Exact monotone Benders master equivalence (`monotoneMasterValue_eq_bfepOptimalValue`), single-route disaggregation lower bounds, and compact approximate operational model using `convexHull ℝ`. |
| [`CutSelection.lean`](Papers/arxiv_2508_05863/CutSelection.lean) | Sec. 4.2.3 Eqs. `(16)`–`(17)`, App. 1.3 (`ec:benders_theory`, `prop3:closest_deepest`) | Unified dual cone, Farkas separation, Magnanti–Wong Pareto-optimality via `intrinsicInterior ℝ (convexHull ℝ X)`, MIS / `ℓ_q` normalizations, and Proposition 3 closest/Conforti–Wolsey deepest cut equivalence (`prop_closest_deepest`, `bfep_prop_closest_deepest`). |
| [`MonotoneCuts.lean`](Papers/arxiv_2508_05863/MonotoneCuts.lean) | Sec. 4.2.4 Eqs. `(18)`–`(20)` (`feas_cut_sr`, `feas_cut_mr`, `feas_cut_gen`), App. 1.4 (`ec:sec:Monotone_cuts_implementation`) | Single-route, aggregate-depot, and generic monotone feasibility cuts, strict dominance `(18) ⊂ (19) ⊂ (20)`, counterexample `feasCutSR_empty_terminals_counterexample` for empty `terminalsOf r`, and sparse binary indicator pool encoding. |
| [`BendersAlgorithm.lean`](Papers/arxiv_2508_05863/BendersAlgorithm.lean) | Sec. 4.2.5 (`sec:Benders:outline`, `alg:Benders`) | Cut pool `BendersCutPool`, anytime lower/upper bounds (`benders_anytime_bounds`), `ε`-optimality certificate, and finite termination `benders_finite_termination` via `Optimization.cuttingPlane_finite_termination`. |
| [`ArcSelection.lean`](Papers/arxiv_2508_05863/ArcSelection.lean) | Sec. 4.3 (`sec:Algorithms:Heuristic`, `alg:arc_selection`) | Depot arc masks, Phase-1 LP2/single-route arc generation, nesting chain `arcSelection_nesting_bounds`, warm-start preservation, and strict improvement witness. |
| [`ComplexityDefs.lean`](Papers/arxiv_2508_05863/ComplexityDefs.lean) | Sec. 3.4, Remark 1 (`remark1:NP_hardness`) | Decision instance `BFEPDecisionInstance`, well-formedness, languages `bfepDecisionLanguage` / `bfepOnRouteLanguage` / `bfepDepotLanguage`, and canonical Nat/Bool flattening. |
| [`ComplexityEncoding.lean`](Papers/arxiv_2508_05863/ComplexityEncoding.lean) | Sec. 3.4, Remark 1 (`remark1:NP_hardness`) | Injective unary encoding `encodeUnaryBFEPDecision` and polynomial-time unary list-encoding lemmas. |
| [`Complexity.lean`](Papers/arxiv_2508_05863/Complexity.lean) | Sec. 3.4, Remark 1 (`remark1:NP_hardness`) | Strong NP-hardness of both single-period on-route (`prop_np_hard_route`) and depot (`prop_np_hard_depot`) special cases and full BFEP via Set Cover. |

## Formalization Notes

- **Dominated-terminal dual reduction (Proposition 1, `main_revision_arxiv.tex:387-392, 954-958`, `arXiv:2508.05863v3`):**
  The statement in `main_revision_arxiv.tex:387-392` and proof in `main_revision_arxiv.tex:954-958` rely on five standing model assumptions that are explicit hypotheses of `Papers.arxiv_2508_05863.BFEPInstance.prop_bound_dominated_terminals` (`Papers/arxiv_2508_05863/Preprocessing.lean`):
  1. Positive integer fast-charger sharing factor `ρ ∈ ℕ_{>0}` (required so moving one charger yields integer throughput `ρ` rather than `⌊ρ⌋`);
  2. Zero initial on-route chargers `initialState.termCharger = 0` (so charger monotonicity `(1c)` never locks chargers at a dominated terminal);
  3. Uniform nonnegative marginal charger investment cost across terminals;
  4. Terminal-invariant marginal fixed maintenance cost in `H_p`;
  5. Terminal-invariant on-route operating cost `c^{\widetilde{w}}_{ptrj}` across `j ∈ \mathcal{J}(r)`.
  All five hypotheses are shown sharp on strategically feasible instances by the five counterexamples `prop_bound_dominated_terminals_non_nat_rho_counterexample`, `prop_bound_dominated_terminals_initTermCharger_counterexample`, `prop_bound_dominated_terminals_negInvest_counterexample`, `prop_bound_dominated_terminals_maintCost_counterexample`, and `prop_bound_dominated_terminals_onRouteCost_counterexample` in `Papers/arxiv_2508_05863/PreprocessingCounterexamples.lean`.

- **Single-route monotone feasibility cut (Eq. `(18)`, `main_revision_arxiv.tex:587`, `arXiv:2508.05863v3`):**
  Cut `(18)` swaps on-route BEBs `\widetilde{\eta}^p_r` and conventional buses `\widehat{\eta}^p_r` via their sum `\widetilde{\eta}^p_r + \widehat{\eta}^p_r`. On routes with no connected terminals (`inst.terminalsOf r = ∅`, permitted by the formulation at `main_revision_arxiv.tex:296`), on-route BEBs cannot satisfy demand in `(2d)`, whereas conventional buses can. Accordingly, `Papers.arxiv_2508_05863.BFEPInstance.feasCutSR_sound` (`Papers/arxiv_2508_05863/MonotoneCuts.lean`) requires `(inst.terminalsOf r).Nonempty`, and `Papers.arxiv_2508_05863.feasCutSR_empty_terminals_counterexample` witnesses a strategically feasible instance with `terminalsOf () = ∅` where `(18)` excludes an operationally feasible plan.
