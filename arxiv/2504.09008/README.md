# A Linear and Scalable Cutting-Plane Algorithm for Electricity Pricing

Lean 4 formalization of Matías Romero, Felipe Verástegui, and Matías Villagra, *"A Linear and Scalable Cutting-Plane Algorithm for Electricity Pricing"* (`arXiv:2504.09008`, published `2025-04-11`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *A Linear and Scalable Cutting-Plane Algorithm for Electricity Pricing*
- **Author(s)**: Matías Romero, Felipe Verástegui, Matías Villagra
- **Copyright**: Copyright © 2025 Matías Romero, Felipe Verástegui, Matías Villagra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.09008 (`arXiv:2504.09008`, publication date `2025-04-11`); arXiv math.OC (2025). Note: `arxiv_metadata.json` is not bundled in the source archive; metadata and version date `2025-04-11` are recorded from `SOURCE_LICENSE.txt` and `arxiv_main.tex`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical declarations in `Papers/arxiv_2504_09008/` reside in `namespace Papers.arxiv_2504_09008` and depend exclusively on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported external `megatheorem`s and zero open-conjecture hypotheses.

- **Formalized mathematical content**:
  - **Section II**: AC transmission networks with `2 × 2` complex branch admittance matrices, generator binary and convex-hull unit commitments, social-welfare maximization (`\eqref{model:acopf-welfare-problem}`), full polar AC-OPF (`\eqref{eq:Q_AC}`, metric boundedness, and two-bus nonconvexity), Jabr rotated second-order cone (SOC) relaxation and linear outer relaxation (outer-approximation inclusion, convexity, polyhedrality, and strict relaxation witness), lossless DC-OPF approximation (zero active losses/reactive flows and polyhedrality via Fourier–Motzkin cone duality), rotated-cone Lorentz norm rewrite (`\eqref{eq:rotatedrewrite}`), maximum-Euclidean-distance SOC separating hyperplanes, rotated-cone linear cuts, cut-pool pruning, cosine parallelism filtering, and branch-tagged contingency warm-start validity.
  - **Section III**: Polyhedral cutting-plane power-flow region $\mathcal{Q}^{\mathrm{CP}}$, exact branch separation outside $\mathcal{Q}^{\mathrm{Jabr}}$, Convex Hull (`CH`) vs. fixed-commitment Integer Programming (`IP`) operational formulations, Algorithm 1 (`CPPA`) loop invariants, valid outer-approximation preservation, zero-violation Jabr optimality, bounded-step termination, nodal active/reactive price Lagrangian duality, finite LP strong nodal price duality, and DC uncongested active-price uniformity.
  - **Section IV**: Nodal price statistics (`Avg`, `Std`), average nodal $\ell_1$ price distance $\delta(\mathrm{rel})$, relative objective gap (`Gap%`), participant direct and indirect utilities, congestion surplus accounting, post-redispatch economic efficiency metrics (`MWP`, `GLOC`, `LLOC`, `RDC`), structural dominance inequalities (`LLOC ≤ GLOC`, `MWP ≤ GLOC`), competitive-equilibrium vanishing (`LLOC = 0`), IP-pricing startup uplift witness, $\delta$-Lipschitz stability bounds, and concrete two-bus AC-redispatch benchmarks.
- **Empirical benchmark boundary**: Section IV also reports numerical experiments on GOC2 grid instances (617-bus, 17,700-bus, 19,402-bus, and 31,777-bus scenarios in Tables I–V and Figure 1) solved with commercial solvers (Gurobi, Mosek, Artelys Knitro). Solver wall-clock runtimes and empirical GOC2 tables/plots are numerical experiments rather than formal theorems and are outside the scope of deductive proof, whereas every mathematical formula, optimization model, separation rule, and efficiency metric evaluated in Section IV is formalized.

## Section-to-Module Mapping

| Source Section (`arxiv_main.tex`) | Lean Module | Principal Formalized Contents |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2504_09008.lean` | Public re-export of all five formalization modules |
| Section II, II.A–II.C (lines 150–269) | `Papers/arxiv_2504_09008/PowerFlowModels.lean` | `PowerNetwork`, `BranchParams.admittanceMatrix`, `convexHull_isBinaryCommitment_eq_isRelaxedCommitment`, `acFlowRegion`, `not_convex_acFlowRegion_twoBusNet`, `jabrFlowRegion`, `acFlowRegion_subset_jabrFlowRegion`, `dcFlowRegion`, `isConvexPolyhedron_dcFlowRegion` |
| Section II.D (lines 270–330) & IV.B warm-starts | `Papers/arxiv_2504_09008/CuttingPlane.lean` | `rotatedLorentzVec`, `sq_add_sq_le_mul_iff_norm_rotatedLorentzVec_le_of_nonneg`, `socCutHyperplane`, `soc_separating_hyperplane_max_dist`, `soc_separating_hyperplane_eq_iff_max_dist`, `rotatedCutLinearForm`, `apparentCurrentCutAffineMap`, `pruneExpiredCuts`, `warmStart_branch_cuts_valid`, `infeasible_jabr_of_infeasible_warmStart` |
| Section III.A–III.B (lines 331–388, Algorithm 1) | `Papers/arxiv_2504_09008/PricingAlgorithm.lean` | `cpLiftedRegion`, `cpFlowRegion`, `cp_outer_approx_sandwich`, `exists_separating_branchCut_of_notMem_jabrLiftedRegion`, `IsFixedCommitmentFeasible`, `IsCHJointFeasible`, `isConvexPolyhedron_ch_operational`, `cppaStep`, `cppaLoop`, `cppaLoop_preserves_valid`, `cppa_zero_violation_optimal_jabr`, `cppaLoop_terminates_in_bounded_steps` |
| Section III.A–III.B & IV.B nodal prices | `Papers/arxiv_2504_09008/NodalPricing.lean` | `NodalPrices`, `marketLagrangian_eq_participant_congestion`, `weak_nodal_pricing_duality_relaxed`, `weak_nodal_pricing_duality_fixedCommitment`, `LinearMarketProgram`, `exists_strongDual_nodalPrices_linearMarket`, `dc_uniform_activePrice_of_connected`, `twoBusBenchmark_strongDual_witness` |
| Section IV.A–IV.B (lines 389–688) | `Papers/arxiv_2504_09008/EfficiencyMetrics.lean` | `nodalPriceAvg`, `nodalPriceStd`, `nodalPriceDist`, `relativeObjGapPct`, `sum_directUtility_add_congestionSurplus_eq_welfareObjective`, `makeWholePayment`, `globalLostOpportunityCost`, `localLostOpportunityCost`, `redispatchCost`, `localLostOpportunityCost_le_globalLostOpportunityCost`, `makeWholePayment_le_globalLostOpportunityCost`, `ipPricing_startup_uplift_witness`, `twoBusMarket_benchmark_metrics` |
