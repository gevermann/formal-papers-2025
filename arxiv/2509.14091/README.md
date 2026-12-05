# Generalised Reachability Games Revisited (`arXiv:2509.14091`)

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of all definitions, examples, remarks, corollaries, and complexity theorems in *Generalised Reachability Games Revisited* (`arXiv:2509.14091`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib`, `Cslib`, and `CslibFrontier`.

## Source & Attribution

- **Title**: *Generalised Reachability Games Revisited*
- **Author(s)**: Sougata Bose, Daniel Hausmann, Soumyajit Paul, Sven Schewe, Tansholpan Zhanabekova
- **Copyright**: Copyright © 2025 Sougata Bose, Daniel Hausmann, Soumyajit Paul, Sven Schewe, Tansholpan Zhanabekova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.14091 (`arXiv:2509.14091v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All public declarations live in `namespace Papers.arxiv_2509_14091` and are re-exported by `Papers/arxiv_2509_14091.lean`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Preliminaries (`main.tex:156–192`) | `GenReachGame`, `MaxGenReachInstance`, `GenReachGame.attr`, `GenReach`, `MaxGenReach`, `MaxGenReachPromise`, `encGame`, `encMaxGenReach` | `Defs`, `Encoding` |
| Theorem 1 (`main.tex:194–196`) | `genReach_pspaceComplete`, `genReachSizeThree_pspaceComplete`, `genReachSizeThreeDAGPW2_pspaceHard`, `genReachSingleton_mem_P` | `PSPACEUpper`, `QBFHardness`, `SingletonsPoly` |
| Figure 1 (`fig:maxproblem`, `main.tex:201–250`) | `fig1Game`, `fig1AdamGame`, `fig1Game_allTargetsSingleton`, `fig1Game_evWinsMaxGenReach_two`, `fig1Game_not_evWinsMaxGenReach_three`, `fig1Game_not_evWinsGenReach`, `fig1Game_evWinsMaxGenReachPromise_one`, `fig1Game_not_evWinsMaxGenReachPromise_two`, `fig1AdamGame_evWinsMaxGenReach_one`, `fig1AdamGame_not_evWinsMaxGenReachPromise_one` | `MaxGenReachTwoPlayer` |
| Theorem 2 (`main.tex:283–285`) | `qbfGame`, `qbfGame_isDAGWithSinkLoops`, `qbfGame_pathwidth_le_two`, `evWinsGenReach_qbfGame_iff` | `QBFExpanded` |
| Example 1 (`fig:qbf`, `main.tex:287–351`) | `example1Quantifiers`, `example1Matrix`, `example1Game`, `example1Game_not_evWins` | `QBFExpanded` |
| Theorem 3 (`thm:genReachSingletons`, `main.tex:360–362`) | `evWinsGenReach_allButOne_chain_iff`, `genReachAllButOneSingleton_mem_P` | `Singletons`, `SingletonsPoly` |
| Theorem 4 (`main.tex:469–471`) | `prodGame`, `prodDP`, `evWinsGenReach_prodDP_iff`, `genReach_decidableInExpTime`, `genReach_mem_FPT` | `MostlySingletons`, `MostlySingletonsFPT` |
| Corollary 1 (`main.tex:532–534`) | `GenReachLogNonSingleton`, `genReachLogNonSingleton_mem_P` | `Encoding`, `MostlySingletonsFPT` |
| Theorem 5 (`main.tex:540–542`) | `adamGenReach_mem_NL`, `adamGenReachOneTarget_mem_NL`, `adamGenReach_logSpaceComplete`, `adamGenReachOneTarget_logSpaceComplete` | `AdamOnePlayerNL`, `AdamOnePlayerNLHardness` |
| Remark 1 (`main.tex:647–649`) | `GenReachGame.Lasso`, `GenReachGame.exists_simple_lasso_of_isPathFrom`, `GenReachGame.exists_lasso_visitedTargets_subset`, `GenReachGame.evWinsGenReach_iff_no_avoiding_lasso_of_isAdamOnly`, `GenReachGame.evWinsMaxGenReach_iff_forall_lasso_of_isAdamOnly` | `Defs` |
| Theorem 6 (`thm:maxgrev`, `main.tex:658–665`, `811`) | `eveMaxGenReachSingleton_mem_P`, `eveMaxGenReach_mem_NP`, `eveMaxGenReachSizeTwoDAGPW2_npHard`, `eveMaxGenReachSizeTwo_npHard`, `eveMaxGenReach_npHard`, `eveMaxGenReach_npComplete`, `eveMaxGenReachSizeTwo_npComplete` | `MaxGenReachEve` |
| Theorem 7 (`thm:maxgrad`, `main.tex:682–689`, `811`) | `adamMaxGenReachSingleton_mem_P`, `adamMaxGenReach_mem_coNP`, `adamMaxGenReachSizeTwo_mem_coNP`, `adamMaxGenReachSizeTwoDAGPW2_coNPHard`, `adamMaxGenReachSizeTwo_coNPHard`, `adamMaxGenReach_coNPHard`, `adamMaxGenReach_coNPComplete`, `adamMaxGenReachSizeTwo_coNPComplete` | `MaxGenReachAdamPoly`, `MaxGenReachAdam` |
| Theorem 8 (`thm:maxgrprad`, `main.tex:711–715`) | `evWinsMaxGenReachPromise_iff_of_isAdamOnly`, `adamMaxGenReachPromise_mem_P` | `MaxGenReachAdamPoly` |
| Theorem 9(1) (`main.tex:729`) | `maxGenReach_mem_PSPACE`, `maxGenReachSizeTwo_pspaceHard`, `maxGenReach_pspaceHard`, `maxGenReach_pspaceComplete`, `maxGenReachSizeTwo_pspaceComplete` | `QBFHardness`, `PSPACEUpper` |
| Theorem 9(2) (`main.tex:730`, `742–752`) | `vcGame`, `evWinsMaxGenReach_vcGame_iff`, `main_tex_line_747_counterexample`, `maxGenReachSingleton_coNPHard`, `maxGenReachSingleton_npTuringHard` | `MaxGenReachTwoPlayer` |
| Theorem 10 (`thm:maxgrp2p`, `main.tex:758–765`) | `maxGenReachPromiseSingleton_mem_P`, `maxGenReachPromise_mem_PSPACE`, `maxGenReachPromiseSizeThree_pspaceHard`, `maxGenReachPromise_pspaceHard`, `maxGenReachPromise_pspaceComplete`, `maxGenReachPromiseSizeThree_pspaceComplete` | `MaxGenReachPromiseSing`, `QBFHardness`, `PSPACEUpper` |
| Promise size-2 remark (`main.tex:798, 818`) | `MaxGenReachPromiseSizeTwo`, `maxGenReachPromiseSizeTwo_npHard` | `MaxGenReachEve` |
| Joint non-vacuity witnesses | `genReachSizeThreeDAGPW2_nonempty`, `eveMaxGenReachSizeTwoDAGPW2_nonempty`, `adamMaxGenReachSizeTwoDAGPW2_nonempty` | `MaxGenReachAdam` |

## Formalization Notes

- **Theorem 9(2) (`main.tex:747`, `arXiv:2509.14091v1`)**: In the proof of Theorem 9(2), the game `vcGame G` built from an undirected graph `G` has exact optimal value equal to the minimum vertex cover size of `G`, as established in `main.tex:749–750` and formalized in `Papers.arxiv_2509_14091.evWinsMaxGenReach_vcGame_iff`:
  > Eve can reach at least `k` singleton targets in `vcGame G` if and only if every vertex cover of `G` has size at least `k` (equivalently, `G` has no vertex cover of size `≤ k - 1`).

  The intermediate sentence at `main.tex:747` (*"$G$ has a vertex cover of size at most $\ell$ iff $\mathsf{Eve}$ can reach at least $\ell$ targets"*) states the inequality in the opposite direction. The public theorem `Papers.arxiv_2509_14091.main_tex_line_747_counterexample` (proved unconditionally under standard Lean axioms) exhibits the counterexample `G = K₂` (minimum vertex cover size `1`) at both `ℓ = 2` (vertex cover of size `≤ 2` exists, yet Eve cannot reach `2` targets) and `ℓ = 0` (no vertex cover of size `≤ 0`, yet Eve reaches `≥ 0` targets). Under the exact value equality `evWinsMaxGenReach_vcGame_iff`, mapping `(G, k)` to `(vcGame G, k + 1)` yields a polynomial-time many-one reduction from `VertexCoverᶜ` to `MaxGenReachSingleton`, establishing both Karp `coNP`-hardness (`Papers.arxiv_2509_14091.maxGenReachSingleton_coNPHard`) and polynomial-time Turing/Cook `NP`-hardness (`Papers.arxiv_2509_14091.maxGenReachSingleton_npTuringHard`).

## Upstream Libraries Reused

This formalization builds directly on canonical complexity, logic, and graph-theory infrastructure from `Mathlib`, `Cslib`, and `CslibFrontier`:

- Complexity classes & reductions: `P`, `NP`, `coNP`, `NL`, `PSPACE`, `FPT`, `DecidableInExpTime`, `LogSpaceComplete`, `NPHard`, `NPComplete`, `coNPHard`, `coNPComplete`, `NPTuringHard`, `PSPACEHard`, `PSPACEComplete`, `Savitch` (`Alternation.Savitch`), `ImmermanSzelepcsenyi` (`NL` closure under complement), and `STCON_logSpaceComplete` from `CslibFrontier.Computability.Complexity.*`.
- Canonical hard problems & encodings: `TQBFCNF_pspaceHard`, `MaxTwoSAT_npHard`, `VertexCover_npHard`, `Graph`, `CNF`, `QBF`, `ExactThreeSAT`, and multi-tape Turing machine polynomial-time/log-space combinators from `CslibFrontier.*`.
- Graph pathwidth: `SimpleGraph.pathwidth` from `CslibFrontier.Graph.Pathwidth`.

## Module Structure

1. `Papers/arxiv_2509_14091/Defs.lean`: game arenas, strategies, plays, attractors, one-player characterizations, simple lassos (Remark 1), and decision-problem sets.
2. `Papers/arxiv_2509_14091/Encoding.lean`: binary encodings `encGame` / `encMaxGenReach` and polynomial-time attractor/bitvector primitives.
3. `Papers/arxiv_2509_14091/Singletons.lean` & `SingletonsPoly.lean`: singleton and all-but-one-singleton characterizations and `P` algorithms (Theorems 1 and 3).
4. `Papers/arxiv_2509_14091/MostlySingletons.lean` & `MostlySingletonsFPT.lean`: product-arena backward DP, `FPT` algorithm (Theorem 4), and logarithmic-non-singleton `P` membership (Corollary 1).
5. `Papers/arxiv_2509_14091/AdamOnePlayerNL.lean` & `AdamOnePlayerNLHardness.lean`: `NL`-completeness of one-player Adam `GenReach` and `AdamGenReachOneTarget` (Theorem 5).
6. `Papers/arxiv_2509_14091/QBFReduction.lean`, `QBFExpanded.lean`, `QBFHardness.lean`, & `PSPACEUpper.lean`: diamond-chain pathwidth-2 DAGs, Theorem 2, Example 1, and `PSPACE`-completeness (Theorems 1, 9(1), 10(2)).
7. `Papers/arxiv_2509_14091/MaxGenReachPromiseSing.lean`: two-player singleton `MaxGenReachPromise` in `P` (Theorem 10(1)).
8. `Papers/arxiv_2509_14091/MaxGenReachTwoPlayer.lean`: Theorem 9(2) (`vcGame`, `main_tex_line_747_counterexample`, `coNP`/`NP`-Turing hardness) and Figure 1 separations.
9. `Papers/arxiv_2509_14091/MaxGenReachEve.lean`: one-player Eve `MaxGenReach` (Theorem 6) and `MaxGenReachPromiseSizeTwo` `NP`-hardness.
10. `Papers/arxiv_2509_14091/MaxGenReachAdamPoly.lean` & `MaxGenReachAdam.lean`: one-player Adam `MaxGenReachPromise` (Theorem 8), `MaxGenReach` (Theorem 7), and joint non-vacuity witnesses.
