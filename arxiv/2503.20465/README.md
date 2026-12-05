# Linear-Time Graph Programs without Preconditions (`arXiv:2503.20465`)

Lean 4 (`v4.36.0`) formalization of the graph data structures, GP 2 operational semantics,
correctness specifications, 2020-compiler quadratic lower bounds, and enhanced-compiler
linear-time complexity theorems from Ziad Ismaili Alaoui and Detlef Plump,
*"Linear-Time Graph Programs without Preconditions"*.

## Source & Attribution

- **Title**: *Linear-Time Graph Programs without Preconditions*
- **Author(s)**: Ziad Ismaili Alaoui, Detlef Plump
- **Copyright**: Copyright © 2025 Ziad Ismaili Alaoui, Detlef Plump (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.20465 (`arXiv:2503.20465v1`); DOI: https://doi.org/10.4204/EPTCS.417.3
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All formal definitions and theorems reside in `namespace Papers.arxiv_2503_20465` and are
re-exported through `Papers/arxiv_2503_20465.lean`. Upstream canonical carriers reused directly
from Mathlib and Cslib include:

- `Mathlib.Combinatorics.Digraph.Basic` (`Digraph`),
- `Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected` (`SimpleGraph`,
  `SimpleGraph.Reachable`, `SimpleGraph.Preconnected`, `SimpleGraph.ConnectedComponent`),
- `Cslib.Foundations.Relation.Defs` (`Relation.Acyclic`, `Relation.Terminating`).

Every mathematical specification, data-structure invariant, program correctness theorem, 2020-compiler
superlinear lower bound, and enhanced-compiler linear-time upper bound in Sections 1–8 of
`main.tex` is formalized using only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Empirical C timing experiments and benchmark plots cited in the paper are
non-theorem experimental measurements outside the scope of formal proof.

## Module Inventory

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2503_20465.lean` | Root re-export module for `Papers.arxiv_2503_20465`. |
| `Papers/arxiv_2503_20465/HostGraph.lean` | Marked/rooted directed multigraphs (`HostGraph`) with parallel edges and self-loops; 5 `NodeMark`s, 5 `EdgeMark`s, 3 `EdgeOrientation`s (`5 × 3 = 15`); bridges to Mathlib `Digraph`/`SimpleGraph` and Cslib `Relation.Acyclic`. |
| `Papers/arxiv_2503_20465/CompilerStore.lean` | Enhanced GP 2 runtime store (`IndexedGraphStore`: 5 global node-mark lists, per-node `5 × 3` incident edge-list arrays, root pointer list) with `O(1)` lookup/update operations and partition conservation; 2020-compiler `LegacyGraphStore` with linear scan cost model. |
| `Papers/arxiv_2503_20465/UnboundedAndDiscrete.lean` | Section 2 (`is-connected` operational semantics, termination, correctness, and exact `k`-edge star-graph matching-attempt count `2k + ∑_{i=1}^k i = k(k+5)/2`) and Sections 4–5 (`is-discrete` correctness, `Θ(n²)` legacy lower bound, and `≤ 22|V| + 2` enhanced-compiler bound). |
| `Papers/arxiv_2503_20465/IsDag.lean` | Section 6 (`is-dag` operational semantics, at-most-one-root and red-path invariants, exact soundness/completeness wrt `Relation.Acyclic`, and `≤ 26|V| + 39|E| + 14` linear-time store-backed evaluator). |
| `Papers/arxiv_2503_20465/ComponentNumbering.lean` | Section 7 (`component-numbering` operational semantics, unique component IDs bijecting with `SimpleGraph.ConnectedComponent`, exact `|V| - 1` `next` calls on discrete graphs, and `≤ 30|V| + 45|E| + 15` linear-time evaluator). |
| `Papers/arxiv_2503_20465/BFS.lean` | Section 8 (`bfs` operational semantics, shortest directed path distance, exact breadth-first layer-by-layer wave advancement on `BfsWaveStep`, all-`blue` postcondition, and `≤ 32|V| + 8|E| + 8` linear-time evaluator). |
| `Papers/arxiv_2503_20465/Witnesses.lean` | Concrete, non-degenerate finite multigraph witnesses (including disconnected graphs, parallel edges, self-loops, and the 8-edge star graph) exercising every main definition, invariant, and evaluator. |

## Paper Claim-to-Theorem Mapping

| Source Location (`main.tex`) | Claim / Specification | Lean Declaration (`Papers.arxiv_2503_20465.*`) |
| --- | --- | --- |
| Sec. 2 (`main.tex:87-89`) | `is-connected` terminates and fails iff input graph is disconnected | `isConnectedDfsStep_terminating`, `isConnectedExec_correct` |
| Sec. 2 (`main.tex:93, 103`) | Worst-case `forward` matching attempts on `k`-edge star under 2020 compiler equal `2|E| + ∑_{i=1}^{|E|} i = Θ(|E|²)` (`52` for `|E| = 8`) | `starForwardAttempts_eq`, `two_mul_starForwardAttempts`, `starForwardAttempts_eight`, `starForwardAttempts_superlinear` |
| Sec. 3 (`main.tex:121`) | Per-node `5 × 3 = 15` `(EdgeMark, EdgeOrientation)` incident edge-list array with `O(1)` lookup & update | `card_edgeMark_prod_orientation`, `IndexedGraphStore.Valid.sum_edgeLists_length`, `IndexedGraphStore.findIncidentEdge`, `IndexedGraphStore.findNonLoopIncidentEdge`, `IndexedGraphStore.Valid.updateEdgeMark` |
| Sec. 4 (`main.tex:146, 149`) | `is-discrete` fails iff input graph is discrete; 2020 compiler incurs `Θ(n²)` `mark` attempts | `isDiscreteExec_correct`, `isDiscreteLegacyAttempts_eq`, `two_mul_isDiscreteLegacyAttempts`, `isDiscreteLegacyAttempts_superlinear` |
| Sec. 5 (`main.tex:154-156`) | Five global node-mark lists give `O(1)` mark lookup & `O(n)` runtime (`≤ 22|V| + 2`) for `is-discrete` | `card_nodeMark`, `IndexedGraphStore.Valid.sum_nodeLists_length`, `IndexedGraphStore.findNodeByMark`, `runIsDiscreteStore_spec` |
| Sec. 6 (`main.tex:214`) | `is-dag` maintains at most one root and a directed path from every `red` node to the current root | `isDag_atMostOneRoot`, `isDag_red_path_to_root` |
| Sec. 6 (`main.tex:199-206, 242`) | `is-dag` returns a structurally isomorphic graph preserving labels iff `G.IsAcyclic`, else fails | `isDagExec_correct` |
| Sec. 6 (`main.tex:246-248`) | Monotone remarking yields `≤ 2|V| + 3|E| + 1` steps and `≤ 26|V| + 39|E| + 14` (`O(|V| + |E|)`) runtime for `is-dag` | `isDagStep_marks_monotone`, `isDagStep_potential_lt`, `runIsDagStore_spec` |
| Sec. 7 (`main.tex:265-280`) | `component-numbering` appends unique IDs in `{1, ..., #components}` matching `SimpleGraph.ConnectedComponent` | `compNumExec_correct` |
| Sec. 7 (`main.tex:283`) | Discrete graphs invoke `next` exact `n - 1` times; overall `component-numbering` runtime is `≤ 30|V| + 45|E| + 15` (`O(|V| + |E|)`) | `compNumExec_discrete_nextCalls`, `compNumStep_potential_lt`, `runCompNumStore_spec` |
| Sec. 8 (`main.tex:303-305`) | Each `BFS` wave advances the `green` frontier from exact shortest directed distance `d` to `d + 1` | `bfsWaveFrontier_init`, `bfsWave_exact_layer`, `bfsWaveStep_exact_layer`, `bfsWave_fromPickRoot_exact_layer` |
| Sec. 8 (`main.tex:292-299, 309`) | `bfs` returns a structurally isomorphic all-`blue` graph preserving labels in `≤ 32|V| + 8|E| + 8` (`O(|V| + |E|)`) time | `bfsExec_correct`, `bfsStep_potential_lt`, `runBfsStore_spec` |
| Secs. 2–8 | Non-degenerate finite multigraph joint-hypothesis witnesses | `witness_starGraph_eight`, `witness_isConnected_disconnected`, `witness_isDiscrete_four`, `witness_isDiscrete_nonDiscrete`, `witness_isDag_acyclic`, `witness_isDag_cyclic`, `witness_compNum_threeComps`, `witness_compNum_discrete_four`, `witness_bfs_disconnected` |

## Verification

Verified on Lean `v4.36.0` via:

- `lake build`
- `lake exe module-system Papers.arxiv_2503_20465`
- `lake exe axioms --module Papers.arxiv_2503_20465`
- `lake exe runLinter --no-build`
