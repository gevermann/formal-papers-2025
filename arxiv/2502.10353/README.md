# Matching with Choice: Menu Design for Patient--Provider Assignment (`arXiv:2502.10353v3`)

## Source & Attribution

- **Title**: *Matching with Choice: Menu Design for Patient--Provider Assignment*
- **Author(s)**: Naveen Raman, Holly Wiberg
- **Copyright**: Copyright © 2026 Naveen Raman, Holly Wiberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.10353 (`arXiv:2502.10353v3`); arXiv cs.CY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization (`namespace Papers.arxiv_2502_10353`) of the mathematical model, algorithms, worked examples, lemmas, propositions, corollaries, and theorems from `arXiv:2502.10353v3`.

### Truthful Scope

- **Covered mathematical content**: All mathematical definitions, sequential patient-arrival dynamics (`Defs.lean`), offline early-response monotonicity (`prop:early-response`, `EarlyResponse.lean`), capacitated assignment LP duality and total-unimodularity integrality, loss decomposition (`eq:decomp`), shadow-price optimality (`lem:shadow_price`), Offer-One matching (`AssignmentLP.lean`), Scenario-Averaged Marginals algorithm (`alg:sam`), general menu and coordination loss bounds (`lem:menu_loss`, `lem:coordination_loss`, `cor:sufficient_conditions`), structural market conditions `(C1)`–`(C3)` and SAM regret guarantees (`prop:slack`, `prop:sam_menu_loss`, `prop:sam_coordination`, `SAM.lean`), NP-hardness via Product Partition (`thm:nphard`, `MenuNPHard.lean`), information-theoretic lower bound (`thm:info_theory_lower_bound`, `MenuLimits.lean`), Offer-One minimax performance characterization (`prop:robustness_main`) and Offer-All failure under capacity contention (`prop:offer_all_poor`, `Baselines.lean`), worked Examples 1–3 (`ex:value-of-choice`, `ex:sam-choice`, `ex:sam-hurts`, `Examples.lean`), and Appendix A semi-synthetic match quality plus Appendix B sample-average MILP formulation (`eq:milp`, `Extensions.lean`) across Sections 3–5 and Appendices A–B and D–G of `arXiv:2502.10353v3`.
- **Empirical / numerical plots**: Computational simulation plots, semi-synthetic Medicare data-calibration pipelines, and ablation experiments in Section 6 (`sections/empirical_analysis.tex`) and Appendix C (`appendix/ablations.tex`) are empirical experiments rather than mathematical theorems and are not formalized.

## Module Map

| Module | Source Coverage (`arXiv:2502.10353v3`) | Main Contents |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2502_10353/Defs.lean) | Section 3.1 (`sections/model.tex`) | Utility matrices (`IsUtilityMatrix`), `utilityAdv`, uncertainty ball (`uncertBall`), binary menus (`IsBinaryMenu`, `IsFeasibleMenu`), deterministic tie-breaking (`TieRule`), sequential dynamics (`selectOption`, `finalChoice`), `realizedWelfare`, `expectedWelfareOrder`, `omniscientOpt`, `relOpt` |
| [EarlyResponse.lean](Papers/arxiv_2502_10353/EarlyResponse.lean) | Section 3.2 & Appendix D (`prop:early-response`) | Repositioned arrival permutations (`arrivalOrderAt`, `insertAtPerm`), prefix capacity coupling, pointwise monotonicity (`prop_early_response_pointwise`), expected utility monotonicity (`prop_early_response`) |
| [AssignmentLP.lean](Papers/arxiv_2502_10353/AssignmentLP.lean) | Sections 4.2, 4.3, 5.1 (`eq:decomp`, `lem:shadow_price`) | Capacitated assignment LP duality & integrality via bipartite total unimodularity (`exists_integral_optimal_capLP`), omniscient OPT characterization (`relOpt_eq_menuLPVal_allMenu`), welfare loss decomposition (`welfare_loss_decomposition`), dual shadow-price optimality (`lem_shadow_price`), `offerOneMenu` |
| [SAM.lean](Papers/arxiv_2502_10353/SAM.lean) | Sections 5.1–5.3 & Appendix G (`alg:sam`, `lem:menu_loss`, `lem:coordination_loss`, `cor:sufficient_conditions`, `prop:slack`, `prop:sam_menu_loss`, `prop:sam_coordination`) | `samShadowPrices`, `samMarginal`, `samDesignated`, `samMenu`, general menu/coordination loss bounds, conditions `(C1)`–`(C3)`, SAM regret guarantees, joint non-vacuity witness (`sam_conditions_nonvacuous`) |
| [MenuNPHard.lean](Papers/arxiv_2502_10353/MenuNPHard.lean) | Section 4.1 & Appendix E.1 (`thm:nphard`) | Independent-Bernoulli menu optimization decision language, binary integer square root (`natSqrtBinary`), polynomial-time Karp reduction from `Computability.productPartitionLanguage`, `thm_nphard`, `thm_nphard_general`, membership witnesses |
| [MenuLimits.lean](Papers/arxiv_2502_10353/MenuLimits.lean) | Section 4.1 & Appendix E.2 (`thm:info_theory_lower_bound`) | Minimum capacity (`cMin`), vanishing `o(1)` rate bound (`errInfo`, `errInfo_tendsto_zero`), information-theoretic regret lower bound (`thm_info_theory_lower_bound`), positive-rate non-vacuity witness (`thm_info_theory_lower_bound_nonvacuous`) |
| [Baselines.lean](Papers/arxiv_2502_10353/Baselines.lean) | Sections 4.2–4.3 & Appendix F (`prop:robustness_main`, `prop:offer_all_poor`) | Offer-One $2\varepsilon\min(C, N)$ upper bound (`prop_robustness_upper`), random bipartite matching lower bound (`prop_robustness_lower_explicit`, `prop_robustness_lower`), Offer-All failure under capacity contention (`prop_offer_all_poor`) |
| [Examples.lean](Papers/arxiv_2502_10353/Examples.lean) | Sections 4.3 & 5.4 (`ex:value-of-choice`, `ex:sam-choice`, `ex:sam-hurts`) | Worked Example 1 (`ex_value_of_choice`: Offer-One $1/2$ vs. Offer-All $1/2 + \varepsilon/3$), Example 2 (`ex_sam_choice`: Offer-One $5/4$, min-norm dual $\varepsilon/6$, SAM $5/4 + \varepsilon/3$, Offer-All $7/6 + 17\varepsilon/36$), Example 3 (`ex_sam_hurts`: min-norm dual $\varepsilon/3$, SAM coinciding with Offer-All at $9/8 + \varepsilon/6 < 5/4$) |
| [Extensions.lean](Papers/arxiv_2502_10353/Extensions.lean) | Appendices A & B (`app:experimental_details`, `eq:milp`) | Clipped semi-synthetic match quality (`semiSyntheticQuality`, threshold calibration, distance monotonicity, $[0, 1]$ bounds), sample-average MILP (`MILPScenario`, `IsMILPSol`), sequential-choice feasibility (`finalChoice_isMILPSol`), uniqueness under strict preferences (`milpObj_eq_sampleAverage_of_strict`), witness (`exists_isMILPSol_strict`) |

Supporting reusable `PaperLib` modules introduced for this formalization:
* `PaperLib.Probability.Combinatorics.BipartiteRandomMatching` — non-asymptotic Erdős–Rényi bipartite perfect matching bound (`bipartiteUniformPMF_no_perfectMatching_le`, `tendsto_bipartiteUniformGraphPMF_perfectMatching`).
* `PaperLib.Computability.Complexity.ProductPartition` — binary `Product Partition` language (`productPartitionLanguage`), `productPartitionLanguage_inNP`, membership/non-membership witnesses, and `productPartitionLanguage_isNPHard`.

## Formalization Notes

None. In `arXiv:2502.10353v3` (`main_arxiv.tex`), the authors revised the model and theoretical statements from earlier preprints (replacing the v1 Match Rate/Batching/MNL/GD-surrogate sections and resolving all earlier formula and proof discrepancies, including clipping the semi-synthetic quality formula in Appendix A). All mathematical definitions, lemmas, propositions, corollaries, theorems, and worked examples in `arXiv:2502.10353v3` match the formal statements and verify unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Build and Verification

Scoped verification from repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2502_10353'
```

All declarations verify cleanly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
