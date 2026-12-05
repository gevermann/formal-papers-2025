# Unfolding Iterators: Specification and Verification of Higher-Order Iterators in OCaml

Lean 4 formalization of *Unfolding Iterators: Specification and Verification of Higher-Order
Iterators in OCaml* by Ion Chirica and Mário Pereira (`arXiv:2506.20310v1`), proved unconditionally
under standard Lean axioms with zero `sorry`s.

## Source & Attribution

- **Title**: *Unfolding Iterators: Specification and Verification of Higher-Order Iterators in OCaml*
- **Author(s)**: Ion Chirica, Mário Pereira
- **Copyright**: Copyright © 2025 Ion Chirica, Mário Pereira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.20310 (`arXiv:2506.20310v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

All declarations live in `namespace Papers.arxiv_2506_20310` and are re-exported by
`Papers/arxiv_2506_20310.lean`. The formalization models first-order cursors (`permitted`,
`complete`, embedded type invariant `permitted visited`, `has_next`, `next`) directly on upstream
`Cslib.DataStructure.StateTransitionSpec`, verifies cursor clients via demonic
`Cslib.DataStructure.StateTransitionSpec.Hoare` triples and `StateTransitionImpl`, establishes the
relational equivalence between higher-order `fold` and unfolded first-order cursor loops (as well
as side-effect isolation, exception isolation, degeneracy of `iter`/`map`/`filter` into `fold`, and
nested invariant propagation), and verifies every concrete sequence, `OCamlGraph`, and binary-tree
case study from the paper.

### Upstream Carriers Reused

- `Cslib.DataStructure.StateTransitionSpec`, `StateTransitionSpec.product`,
  `StateTransitionSpec.Total`, `StateTransitionSpec.Client`, `StateTransitionSpec.ClientRun`,
  `StateTransitionSpec.DemonicValid` (`CslibFrontier.DataStructure.StateTransition`)
- `Cslib.DataStructure.StateTransitionSpec.Hoare`, `Hoare.pure`, `Hoare.call_ofFn`, `Hoare.bind`,
  `Hoare.consequence`, `Hoare.realize` (`CslibFrontier.DataStructure.StateTransition.Hoare`)
- `Cslib.DataStructure.StateTransitionImpl`, `Executes`
  (`CslibFrontier.DataStructure.StateTransition.Impl`)
- `Cslib.DataStructure.Queue.stack`, `Cslib.DataStructure.Queue.queue`, `StackOp`, `QueueOp`
  (`CslibFrontier.DataStructure.Queue.Spec`)
- `Digraph` (`Mathlib.Combinatorics.Digraph.Basic`), `Relation.ReflTransGen`
  (`Mathlib.Logic.Relation`), `BinaryTree` (`Mathlib.Data.Tree.Basic`), `Finset` / `Finset.Ico`

## Formalized Results

| Paper Section | Module | Key Declarations |
| :--- | :--- | :--- |
| §4 Generic cursor | `Cursor.lean` | `CursorSpec`, `CursorState`, `CursorOp`, `CursorSpec.toStateTransitionSpec`, `CursorSpec.total_of_progress`, `listCursorImpl` |
| §6 Pure unfolding & relational equivalence | `Cursor.lean` | `cursorFoldClient`, `cursorFold_hoare`, `cursorFoldClient_clientRun_eq_foldl`, `CursorFoldRel`, `cursorFoldRel_hoare`, `cursorFoldRel_exists_of_variant`, `cursorFoldRel_iff_conformingList`, `cursorFoldRel_iff_clientRun`, `foldl_satisfies_of_cursor_invariant` |
| §5.1, §6.1–6.3, §7 Stateful unfolding, exceptions, degeneracy, translation, nesting | `Translation.lean` | `hoare_liftRight`, `statefulCursorFold_hoare`, `statefulCursorFold_pure_preserves_state`, `exceptCursorFold_hoare`, `exceptCursorFold_no_raise`, `cursorIter_hoare`, `cursorMap_hoare`, `foldl_map_eq`, `cursorFilter_hoare`, `foldl_filter_eq`, `FoldDecl`, `FoldCall`, `foldCall_translate_sound`, `nestedCursorFold_sound`, `EnclosingFrame`, `nestedStack_hoare`, `refSpec`, `counterSpec` |
| §2–4 Motivating sequence examples & sequence cursor | `Sequences.lean` | `seqPermitted`, `seqComplete`, `seqPermitted_iff_isPrefix`, `not_seqPermittedLiteral_nil_of_nonempty`, `sumRecursive_eq_seqRangeSum`, `sumCycle_eq_seqRangeSum`, `sumRecursive_eq_sumCycle`, `seqCursorSpec`, `seqCursorImpl`, `sumCursor_hoare`, `sumCursor_realize` |
| §5, §7, §8.4 / Table 1 Sequences | `Sequences.lean` | `sumFold_eq_sum`, `stackOfSeq_hoare`, `queueOfSeq_hoare`, `gtSeq_hoare`, `counterFilterSeq_hoare`, `counterMapSeq_hoare`, `sequences_nonvacuity_witness` |
| §8.1–8.3 `OCamlGraph` model, cursors & `union` | `Graphs.lean` | `RawGraph`, `GraphModel`, `GraphModel.toDigraph`, `not_exists_closed_addEdge`, `union_intermediate_not_domClosed`, `nodup_subset_card_eq_iff_toFinset_eq`, `vertexCursorSpec`, `succCursorSpec`, `unionOuter`, `unionInner`, `union_sound`, `unionClosed_sound` |
| §8.4 / Table 1 `OCamlGraph` operations | `GraphAlgorithms.lean` | `copyVertices_sound`, `mirror_sound`, `intersect_sound`, `complement_sound`, `expandVertex_spec`, `checkPath_sound`, `graphs_nonvacuity_witness` |
| §8.4 / Table 1 Binary trees | `Trees.lean` | `treeFlatten_sum`, `treeFlatten_countP_gt`, `treeLevels_length`, `treeLevels_getElem`, `levelNodes_ne_nil_of_lt_height`, `treeCursorSpec`, `treeLevelCursorSpec`, `treeLevelCursorSpec_permitted_getElem`, `sumTree_hoare`, `heightTree_hoare`, `gtTree_hoare`, `trees_nonvacuity_witness` |

## Formalization Notes

1. **Sequence `permitted` index bound (§2, `arXiv:2506.20310v1`)**:
   In the §2 background display equation, the index quantifier is written with an inclusive upper
   bound `0 ≤ i ≤ ||v||` rather than the strict upper bound `0 ≤ i < ||v||` used in all subsequent
   Gospel/WhyML listings (§4, §5.1, §7). Under 0-indexed sequence lookup, the literal inclusive
   bound makes even the initial empty visited sequence `[]` non-permitted for every nonempty
   sequence `s`, proved by `Papers.arxiv_2506_20310.not_seqPermittedLiteral_nil_of_nonempty` (with
   concrete witness `Papers.arxiv_2506_20310.seqPermittedLiteral_counterexample` on `[1]`). All
   cursor specifications and proofs use the intended strict bound `0 ≤ i < ||v||` (`seqPermitted`),
   which characterizes list prefixes (`seqPermitted_iff_isPrefix`).

2. **Graph `add_edge` specification and intermediate `union` domain closure
   (§8.1–8.3, `arXiv:2506.20310v1`)**:
   The `Oper` functor signature in §8.1 equips `gt` with the type invariant that `dom` is closed
   under `suc` and vertices outside `dom` have empty successor sets, while specifying
   `add_edge g v v'` unconditionally with `g'.dom = g.dom` and
   `g'.suc = g.suc[v ← add v' (g.suc v)]`. No total function on `GraphModel` can satisfy that
   unconditional postcondition while preserving the graph invariant when `v ∉ g.dom` or
   `v' ∉ g.dom`, proved by `Papers.arxiv_2506_20310.not_exists_closed_addEdge`. Furthermore, during
   `union g1 g2` (§8.3), if `g1` contains an edge `v → e` with `e ∉ g2.dom` and `fold_vertex`
   visits `v` before `e`, the intermediate accumulator `add_edge (add_vertex (copy g2) v) v e`
   temporarily violates domain closure, proved by
   `Papers.arxiv_2506_20310.union_intermediate_not_domClosed`. We verify both:
   - the paper's exact `union` algorithm, `union_outer`, and `union_inner` on `RawGraph`
     (maintaining off-domain emptiness `ZeroOutsideDom` throughout every step and restoring the
     full `GraphInvariant` upon completion of the outer loop: `Papers.arxiv_2506_20310.union_sound`); and
   - an invariant-preserving repair `graphUnionClosed` using `GraphModel.addEdgeClosed` (which
     inserts both endpoints into `dom`, matching `OCamlGraph`'s concrete `add_edge`), verified in
     `Papers.arxiv_2506_20310.unionClosed_sound`.

3. **Pure worklist model of `check_path` (§8.4, Table 1)**:
   In `GraphAlgorithms.lean`, `checkPath` models `OCamlGraph`'s imperative visited/worklist search
   via a pure fuel-bounded worklist loop (`checkPathLoop`) using `succCursorSpec`-verified
   `expandVertex` folds (`expandVertex_spec`), establishing equivalence with reachability in
   `g.toDigraph` (`Relation.ReflTransGen`) in `Papers.arxiv_2506_20310.checkPath_sound`.

4. **Presentation conventions**:
   - Following the §4 footnote on `sum f l u`, `sum f l u` denotes the Why3 standard library
     half-open sum $\sum_{i=l}^{u-1} f(i)$, formalized via `Finset.Ico lower upper` in `seqRangeSum`.
   - In the OCaml listings, `fold_succ` writes `gt -> 'a -> 'a` in its §8.2 signature (whereas
     the Gospel specification in §8.2 and the `union` body in §8.3 confirm `elt = vt`) and `union`
     in §8.3 swaps `(g, v)` relative to `fold_vertex` in §8.2; our Lean definitions use consistent
     `vt` element types and accumulator-first `List.foldl` conventions.
