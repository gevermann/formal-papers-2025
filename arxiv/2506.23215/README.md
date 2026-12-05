# Near-Optimal Vertex Fault-Tolerant Labels for Steiner Connectivity (`arXiv:2506.23215`)

Lean 4 formalization of **Koustav Bhanja** and **Asaf Petruschka**,
*Near-Optimal Vertex Fault-Tolerant Labels for Steiner Connectivity* (`arXiv:2506.23215`).

## Overview & Scope

This package formalizes the graph-theoretic decompositions, subset separation labels,
main vertex- and mixed-fault Steiner connectivity labeling schemes, worst-case lower bound,
and Appendix A recursive warm-up scheme of `arXiv:2506.23215` inside
`namespace Papers.arxiv_2506_23215` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

### Black-Box Reduction Structure and Scope Notes

- **Black-box `s`-`t` connectivity labels (`thm:st-labels`, `[LongPS25]`):** Following
  Section 1.1 (`main.tex:305-306`), where the `O(f^4 log^{7.5} n)`-bit `f`-FT `s`-`t`
  connectivity labeling scheme of Long, Pettie, and Saranurak `[LongPS25]` is treated as a
  black box, Corollary `cor:is-conn-to-U-labels` (`terminalReachSchemeOfST`), Theorem
  `thm:main` (`thm_main_vertex_faults`, `thm_main_mixed_faults`), and the Appendix A warm-up
  scheme (`thm_warmUp_steiner_labels`) are formalized as exact black-box reductions taking
  arbitrary `STConnLabelingScheme`s for `G` and `auxTerminalGraph G U`. Instantiating those
  parameters with any `poly(f, log n)`-bit `s`-`t` scheme yields the paper's
  `|U|^{1 - 1/f} · poly(f, log n)` (respectively `|U|^{1 - 1 / 2^{f - 1}} · poly(f, log n)`)
  label-length bounds; instantiating them with the unconditional baseline schemes
  `trivialSTConnScheme` and `trivialAuxSTConnScheme` yields the unconditional non-vacuity
  witnesses `witness_main_cycle5` and `witness_warmUp_cycle5`.
- **Unconditional combinatorial pillars:** The Duan–Pettie high-degree Steiner forest
  decomposition (`thm:Decomp`, via a full Fürer–Raghavachari witness-tree proof), the
  `O(f log n)`-bit subset separation labels (`lem:explicit-labels`) and `O(f^2 log n)`-bit
  remark, the worst-case `Ω(k^{1 - 1/f} / f)` lower bound, the Appendix A tree high-degree
  fact, the `|U| ≤ 1` and `f = 1` base cases, and the edge-subdivision mixed-fault reduction
  are all proved unconditionally under standard Lean axioms.
- **Computational complexity:** Deterministic polynomial-time construction/query runtimes
  (`main.tex:268, 383`) are not formalized in a Turing-machine model; labels and query
  deciders are formalized as mathematical functions (using classical choice for graph
  decompositions).
- **Explicit edge-case handling:** In `remark_simple_subset_labels` (`main.tex:534-538`),
  storing up to `f + 1` terminals from up to `f + 2` connected components (still
  `O(f^2 log n)` bits) handles the boundary case of `f + 2` singleton-terminal components
  under `f` faults. In `WarmUp.lean` (`alg : simple label`), each recursive label also
  carries a 1-bit single-fault cut flag and an `O(k log n)`-bit `∅`-separation label so the
  recursive scheme is sound and complete on arbitrary (possibly disconnected) graphs and
  vertex-deleted subgraphs `G - D`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2506_23215.Defs` | Graph separation, Steiner cuts, Steiner forests, `deleteVertsGraph`, mixed vertex+edge faults, self-delimiting binary codecs, labeling scheme structures, and `trivialSTConnScheme`. |
| `Papers.arxiv_2506_23215.SubsetLabels` | Unconditional `O(f log n)`-bit subset separation scheme (`lem:explicit-labels`) and `O(f^2 log n)`-bit remark. |
| `Papers.arxiv_2506_23215.ForestUtils` | Pruned Steiner forests, degree-sum identities, Appendix A tree high-degree fact, unique acyclic paths, and edge-replacement lemmas. |
| `Papers.arxiv_2506_23215.DuanPettieDecomp` | Unconditional Fürer–Raghavachari witness-tree proof of Theorem `thm:Decomp` (`DuanP20`). |
| `Papers.arxiv_2506_23215.BasicTools` | Graph-isomorphism transport, Corollary `cor:is-conn-to-U-labels` (`auxTerminalGraph`, `terminalReachSchemeOfST`), `trivialAuxSTConnScheme`, and mixed-fault edge-subdivision reduction (`subdivisionGraph`, `mixedFaultSchemeOfVertexScheme`). |
| `Papers.arxiv_2506_23215.MainScheme` | Unconditional `|U| ≤ 1` / `f = 1` base cases, binomial bound (`sum_choose_le_three_mul_rpow`), `algLabel`, `algQuery`, `claim_soundness`, `claim_completeness`, `claim_label_length`, `thm_main_vertex_faults`, `thm_main_mixed_faults`, and `witness_main_cycle5`. |
| `Papers.arxiv_2506_23215.LowerBound` | Unconditional hard graph family (`lowerBoundGraph`), cut characterization, pigeonhole inequality (`steiner_lower_bound_pigeonhole`), and `Ω(k^{1 - 1/f} / f)` lower bound (`thm_steiner_label_lower_bound`). |
| `Papers.arxiv_2506_23215.WarmUp` | Appendix A tree high-degree fact (`appendix_tree_high_degree_fact`), recursive warm-up scheme (`warmUpLabel`, `warmUpQuery`), square-root recurrence solution (`warmUpBound_le`), `thm_warmUp_steiner_labels`, and `witness_warmUp_cycle5`. |
| `Papers.arxiv_2506_23215` | Root module re-exporting all eight submodules. |

## Mapping to `main.tex`

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2506_23215` |
| :--- | :--- |
| Intro lower bound (`main.tex:260-262`) | `lowerBoundGraph`, `isSteinerCut_lowerBoundGraph_iff`, `steiner_lower_bound_pigeonhole`, `thm_steiner_label_lower_bound` |
| Theorem `thm:main` — vertex faults (`main.tex:265-269`) | `steinerSchemeCardLeOne`, `steinerSchemeOneFault`, `thm_main_vertex_faults`, `witness_main_cycle5` |
| Theorem `thm:main` — mixed vertex+edge faults (`main.tex:271-274`) | `subdivisionGraph`, `reachableAvoid_subdivisionGraph_iff`, `isSteinerCut_subdivisionGraph_iff`, `mixedFaultSchemeOfVertexScheme`, `thm_main_mixed_faults` |
| Corollary `cor:is-conn-to-U-labels` (`main.tex:402-413`) | `auxTerminalGraph`, `reachableAvoid_auxTerminalGraph_iff`, `terminalReachSchemeOfST` |
| Lemma `lem:explicit-labels` (`main.tex:427-453`) | `subsetLabel`, `subsetQuery`, `length_subsetLabel_le`, `subsetQuery_subsetLabel_iff`, `lemma_explicit_labels` |
| Theorem `thm:Decomp` (`main.tex:462-475`) | `duan_pettie_decomp`, `duan_pettie_decomp_real` |
| Base case `f = 1` (`main.tex:477`) | `steinerSchemeOneFault` |
| Algorithm `alg:label` (`main.tex:485-500`) | `ellStar`, `decodeEllStar`, `algLabel` |
| Claim `claim:label-legnth` (`main.tex:504-531`) | `sum_choose_le_three_mul_rpow`, `mainLabelBound`, `length_algLabel_le`, `claim_label_length` |
| Remark `O(f^2 log n)` subset labels (`main.tex:534-538`) | `remark_simple_subset_labels` |
| Algorithm `alg:query` (`main.tex:545-576`) | `algQuery` |
| Claim `claim:soudness` (`main.tex:583-594`) | `claim_soundness` |
| Claim `claim:completness` (`main.tex:598-675`) | `claim_completeness` |
| Appendix A Fact (`main.tex:703-706`) | `tree_high_degree_count_mul_le`, `tree_high_degree_count_le`, `appendix_tree_high_degree_fact` |
| Appendix A `alg : simple label` & analysis (`main.tex:714-765`) | `warmUpBound`, `warmUpBound_le`, `warmUpLabel`, `warmUpQuery`, `warmUpQuery_correct`, `length_warmUpLabel_le`, `thm_warmUp_steiner_labels`, `witness_warmUp_cycle5` |

## Source & Attribution

- **Title:** *Near-Optimal Vertex Fault-Tolerant Labels for Steiner Connectivity*
- **Author(s):** Koustav Bhanja, Asaf Petruschka
- **Copyright:** Copyright © 2025 Koustav Bhanja, Asaf Petruschka (retained under CC BY 4.0).
- **Source:** https://arxiv.org/abs/2506.23215 (`arXiv:2506.23215`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** AI-generated mathematical formalization adapted from the source preprint; no endorsement by or affiliation with the original authors or copyright holders is implied.
