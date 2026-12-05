# On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games (`arXiv:2507.11509`)

## Source & Attribution

- **Title**: *On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games*
- **Author(s)**: Vincent Cheval, Florian Horn, Soumyajit Paul, Mahsa Shirmohammadi
- **Copyright**: Copyright © 2026 Vincent Cheval, Florian Horn, Soumyajit Paul, Mahsa Shirmohammadi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.11509 (`arXiv:2507.11509`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, unconditional Lean 4 formalization of the complexity classification of the **Threshold** problem (deciding whether an extensive-form game with perfect recall admits an equilibrium attaining at least a given linear objective value) across all seven equilibrium concepts studied in Cheval, Horn, Paul, and Shirmohammadi (`arXiv:2507.11509`):

- **Normal-Form Correlated Equilibrium (NFCE)**: `PSPACE`-hard (Theorem 1).
- **Nash Equilibrium (NE)**: `∃ℝ`-complete (Proposition 1).
- **NFCCE, EFCE, EFCCE, AFCE, and AFCCE**: `NP`-complete (Theorem 2).
- **AFCE / AFCCE in 2-player games without chance nodes**: `NP`-complete for both threshold existence and pure-equilibrium existence (Proposition 2).

All definitions, intermediate characterizations (Carathéodory support compression, Kuhn's theorem, best-deviation dynamic programming, polynomial-size LP characterizations, and polynomial-time reductions), and headline complexity theorems are exported under `namespace Papers.arxiv_2507_11509` via [`Papers/arxiv_2507_11509.lean`](Papers/arxiv_2507_11509/).

## Main Results

### Headline Theorems and Propositions

| Paper Reference | Statement Summary | Lean Declaration (`Papers.arxiv_2507_11509`) | Module |
| --- | --- | --- | --- |
| Theorem 1 (`theo:NFCE-PSPACEh`) | Threshold problem for NFCE is `PSPACE`-hard | `NFCEThreshold_pspaceHard` | `NFCEReduction.lean` |
| Proposition 1 (`theo:Nash-ExistRCom`) | Threshold problem for Nash equilibria is `∃ℝ`-complete | `NashThreshold_existsRealComplete` (`NashThreshold_mem_ExistsReal`, `NashThreshold_existsRealHard`) | `NashUpperBound.lean`, `NashLowerBound.lean` |
| Theorem 2 (`theo:Correlated-NPCom`) | Threshold problem for EFCE, EFCCE, NFCCE, AFCE, AFCCE is `NP`-complete | `EFCEThreshold_npComplete`, `EFCCEThreshold_npComplete`, `NFCCEThreshold_npComplete`, `AFCEThreshold_npComplete`, `AFCCEThreshold_npComplete` | `EFCEUpperBound.lean`, `EFCCEUpperBound.lean`, `NFCCEUpperBound.lean`, `AFCEUpperBound.lean` |
| Proposition 2 (`prop:AFCE`) | Threshold and pure existence for AFCE/AFCCE in 2-player games without chance nodes are `NP`-complete | `AFCEThresholdTwoPlayerNoChance_npComplete`, `AFCCEThresholdTwoPlayerNoChance_npComplete`, `PureAFCEAnyTwoPlayerNoChance_npComplete`, `PureAFCCEAnyTwoPlayerNoChance_npComplete` | `AFCEUpperBound.lean`, `PureAFCEUpper.lean` |

### Structural Lemmas, Propositions, Corollaries, and Remarks

| Paper Reference | Description | Lean Declaration (`Papers.arxiv_2507_11509`) | Module |
| --- | --- | --- | --- |
| Theorem (`thm:cara`) | Carathéodory's theorem on finite convex hulls | `thm_cara` | `SupportCompression.lean` |
| Proposition (`prop:Cara`) | Small-support correlation plan matching a history family | `prop_cara` | `SupportCompression.lean` |
| Lemma (`prop:Zvar-best payoff`) | Equating `Z`-variables to history-matching plan weights | `prop_Zvar_best_payoff` | `SupportCompression.lean` |
| Lemma (`prop:generic best deviation`) | Generic best-deviation dynamic programming characterization | `prop_generic_best_deviation` | `BestDevDP.lean` |
| Lemmas (`prop:EFCE-best deviation payoff-last`, `prop:EFCCE-best deviation payoff-last`, `prop:NFCCE-best deviation payoff-last`) | Indicator identities for EFCE, EFCCE, and NFCCE best deviations | `prop_EFCE_best_deviation_payoff_last`, `prop_EFCCE_best_deviation_payoff_last`, `prop_NFCCE_best_deviation_payoff_last` | `SupportCompression.lean` |
| Lemmas (`prop:AFCE-best deviation payoff`, `prop:AFCCE-best deviation payoff`) | Indicator identities for AFCE and AFCCE single-information-set deviations | `prop_AFCE_best_deviation_payoff_last`, `prop_AFCCE_best_deviation_payoff_last` | `LPSystemsBase.lean` |
| Propositions (`th:EFCE`, `th:EFCCE`, `th:NFCCE`, `th:AFCE`, `th:AFCCE`) | Polynomial-size LP characterizations of EFCE, EFCCE, NFCCE, AFCE, AFCCE | `th_EFCE`, `th_EFCCE`, `th_NFCCE`, `th_AFCE`, `th_AFCCE` | `LPSystems.lean` |
| Remark (`r:allreachable`) | Every leaf of the QBF-to-NFCE gadget has positive chance reach probability | `r_allreachable` | `NFCEStructure.lean` |
| Lemma (`prop:minimalproof`) | QBF truth iff existence of a minimal explicit proof | `prop_minimalproof` | `NFCEGame.lean` |
| Remark (`rem:minExpProofSubtree`) | Subtree characterization of minimal explicit proofs | `rem_minExpProofSubtree` | `NFCEGame.lean` |
| Remark (`rem:getGoodProfile`) | Good pure strategy profiles from satisfying term assignments | `rem_getGoodProfile` | `NFCEGood.lean` |
| Lemma (`prop:invalidprofile`) | Payoff characterization of good vs. invalid pure profiles | `prop_invalidprofile` | `NFCEGood.lean` |
| Corollary (`cor:value1plan`) | Social welfare 3 iff every profile in the support is good | `cor_value1plan` | `NFCEGood.lean` |
| Propositions (`lem:trueimplieseq1`, `lem:eq1impliestrue`) | Completeness and soundness of the QBF-to-NFCE reduction | `lem_trueimplieseq1`, `lem_eq1impliestrue`, `nfceHardInstance_mem_NFCEThreshold_iff` | `NFCEProof.lean` |
| Lemmas (`lem:pure AFCE`, `lem:no satisfiable AFCE`) and Corollary (`cor:AFCE`) | Completeness, soundness, and pure-equilibrium equivalence for the 3-SAT-to-AFCE/AFCCE gadget | `lem_pure_AFCE`, `lem_no_satisfiable_AFCE`, `cor_AFCE`, `cor_AFCCE` | `AFCEHardness.lean` |
| Theorem (Kuhn, 1953) | Realization equivalence of mixed and behavioral strategies under perfect recall | `EFG.exists_behavior_realization_equiv`, `EFGInstance.hasNashEquilibrium_iff_exists_behavior_dp` | `KuhnBridge.lean` |
| Proposition 1 hardness pipeline | Tseitin–Horner elementary equations, `CriticalSystem` double-exponential root bound, `[0,1]` bilinear reduction, and 3-player Nash EFG gadget | `etrToElemEqs_iff`, `exists_bounded_solution_of_elemEqs`, `etrToBilinEqs_iff`, `bilinGameInst_mem_NashThreshold_iff`, `ETR_polyTimeReducible_NashThreshold` | `ETRTseitin.lean`, `ETRQuadratic.lean`, `NashGadget.lean`, `NashLowerBound.lean` |

## Upstream Library Reuse

This formalization builds directly on `Mathlib` and `CslibFrontier`:

- **Complexity classes & reductions**: `NP`, `NPComplete`, `NPHard`, `PSPACEHard`, `ExistsReal`, `PolyTimeReducible`, `PolyTimeHard`, `PolyTimeComplete`, `Turing.MultiTapeTM.ComputableInPolyTime` (`CslibFrontier.Computability.Complexity.*` and `CslibFrontier.Computability.Machines.Turing.MultiTape.*`).
- **Complete source problems**: `SAT3` (`CslibFrontier.Computability.Complexity.Problems.SAT3`), `TQBFCNF` (`CslibFrontier.Computability.Complexity.Classes.Space.TQBF.Prenex`), `LPFeasibility` (`CslibFrontier.Computability.Complexity.Problems.LinearProgramming`), and `ETR` (`CslibFrontier.Computability.Complexity.Classes.ExistsReal`).
- **Algebraic & convex geometry**: `MvPolynomial.CriticalSystem` (`CslibFrontier.Foundations.Analysis.MvPolynomial.CoordinateCriticalLimit`), `MvPolynomial.coeffNorm1`, Farkas' lemma (`CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas`), Carathéodory's theorem (`Mathlib.Analysis.Convex.Caratheodory`), and mixed strategies (`CslibFrontier.GameTheory.MixedStrategy`).

## Formalization Notes

- **Game representation**: Extensive-form games (`EFG`) are represented as topologically ordered finite trees of `NodeSpec` nodes (chance, decision, or leaf) with 0-indexed players `Fin G.numPlayers`, binary-encoded rational payoffs and chance probabilities, and explicit structural validity (`EFG.Valid`, including perfect recall and uniform action arity within each information set).
- **Existential theory of the reals (`∃ℝ`)**: For Proposition 1 (`theo:Nash-ExistRCom`), `NashUpperBound.lean` encodes the behavioral-strategy Nash constraints (via `KuhnBridge.lean`) directly as a polynomial-time computable `ETR` formula. For the matching lower bound (`NashLowerBound.lean`), rather than relying on an external black-box theorem for 3-player normal-form games, we give a self-contained polynomial-time reduction directly from `ETR`: Tseitin–Horner compilation to elementary quadratic equations (`ETRTseitin.lean`), double-exponential root bounds via `MvPolynomial.CriticalSystem` and rescaling to `[0, 1]` bilinear equations (`ETRQuadratic.lean`), and a 3-player perfect-recall EFG gadget (`NashGadget.lean`, `NashLowerBound.lean`) where Player 2 checks all bilinear equations against an opt-out action of payoff `0`.
- **Two-player games without chance nodes**: In Proposition 2 (`prop:AFCE`), `EFG.IsTwoPlayerNoChance` requires `G.numPlayers = 2` and no `.chance` nodes in `G.nodes`, matching the paper's 2-player chance-free restriction.
