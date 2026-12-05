# Pushing Cops and Robber on Graphs of Maximum Degree 4 (`arXiv:2505.21450`)

## Source & Attribution

- **Title**: *Pushing Cops and Robber on Graphs of Maximum Degree 4*
- **Author(s)**: Harmender Gahlawat
- **Copyright**: Copyright © 2025 Harmender Gahlawat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.21450v1 (`arXiv:2505.21450v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This directory provides a complete, unconditional formalization of all compiled definitions,
propositions, lemmas, claims, corollaries, and theorems in `arXiv:2505.21450`
(`main.tex`, lines 1–736; uncompiled `%`-commented draft lines
639–714 and post-`\end{document}` scratch text are excluded). Every result is proved in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`s, and zero external
axioms.

## Mathematical Summary

On an oriented graph $\overrightarrow{G}$ whose underlying simple graph $G$ is finite and connected,
the *push* operation at a vertex $v$ reverses the orientation of all arcs incident to $v$. In the
pushing variant of Cops and Robber (with a push-free robber), each cop in its turn either moves to a
vertex in $N^+[c] = N^+(c) \cup \{c\}$ or pushes a vertex ($c$ itself under *weak push*, or any
vertex of $\overrightarrow{G}$ under *strong push*). Denoting the strong-push, weak-push, and
classical oriented cop numbers by $\mathsf{c_{sp}}(\overrightarrow{G})$,
$\mathsf{c_{wp}}(\overrightarrow{G})$, and $c(\overrightarrow{G})$, this formalization establishes:

1. **Hierarchy and structural properties** (`PushGame.lean`):
   $\mathsf{c_{sp}}(\overrightarrow{G}) \le \mathsf{c_{wp}}(\overrightarrow{G}) \le
   c(\overrightarrow{G})$, invariance of $\mathsf{c_{sp}}$ under vertex pushes, $\mathsf{c_{sp}} > 1$
   on disconnected underlying graphs, capture of any trapped robber ($N^+(v) = \emptyset$) by a
   single weak- or strong-push cop via shortest-path induction (Proposition 2.1), and one-round
   trapping whenever $|N^+(v)| \le 1$ on the cop's turn (Lemma 4.1 and Remark 4.2).
2. **Orientations pushable to DAGs** (`PushableDAG.lean`):
   Pushing the nonempty set $Y$ of vertices unreachable from a source $u$ in a connected DAG
   preserves acyclicity and $u$ being a source while strictly enlarging the set of vertices
   reachable from $u$ (Lemma 3.1). Iterating this step transforms any finite connected DAG into a
   single-source DAG (Lemma 3.2), which is 1-cop-win even without push ability; hence every
   orientation pushable to a DAG satisfies $\mathsf{c_{sp}}(\overrightarrow{G}) = 1$ (Theorem 1.1).
3. **Degree-$\le 3$ deletion and $3$-degenerate graphs** (`Degenerate.lean`):
   Lifting 1-cop strong-push winning strategies across a vertex $v$ with $|N^+(v)| + |N^-(v)| \le 3$
   (both when $G - v$ is connected, Proposition 1.2, and component-wise across the connected
   components of $G - v$) yields $\mathsf{c_{sp}}(\overrightarrow{G}) = 1$ for every orientation of
   a finite connected $3$-degenerate graph (Corollary 1.3), including subcubic and outerplanar
   graphs as well as every finite connected non-$4$-regular graph with $\Delta(G) \le 4$.
4. **$4$-regular graphs and graphs of maximum degree $4$** (`FourRegularClaims.lean`,
   `MaxDegreeFour.lean`):
   On an orientation of a finite connected $4$-regular graph, a single strong-push cop either
   maintains the invariant that every visited robber vertex has out-degree at most $1$ or forces
   capture in finitely many rounds across all adjacent and non-adjacent out-neighborhood
   configurations (Claims 4.4, 4.5, and 4.6; Lemma 4.3). By finiteness of $V(G)$, every orientation
   of a finite connected $4$-regular graph satisfies $\mathsf{c_{sp}}(\overrightarrow{G}) = 1$
   (Lemma 1.4), and combining this with the non-regular $3$-degeneracy reduction gives
   $\mathsf{c_{sp}}(\overrightarrow{G}) = 1$ whenever $\Delta(G) \le 4$ (Theorem 1.5).

## Section-to-Module Mapping

| Paper section / result (`main.tex`) | Lean module | Key declarations (`Papers.arxiv_2505_21450`) |
|:--- |:--- |:--- |
| §1–§2 Game definitions, push calculus, cop-number hierarchy, disconnectedness | `PushGame.lean` | `pushVertex`, `pushList`, `pushSet`, `IsPushReachable`, `StrongPushCapturesFrom`, `WeakPushCapturesFrom`, `ClassicalCapturesFrom`, `strongPushCopNumber`, `strongPushCopNumber_le_weakPushCopNumber`, `weakPushCopNumber_le_copNumber`, `one_lt_strongPushCopNumber_of_not_preconnected` |
| §2 Proposition 2.1 (`P:trap`), §4 Lemma 4.1 (`L:trivial`) & Remark 4.2 (`R:trivial`) | `PushGame.lean` | `oneCopWeakCaptures_of_isTrapped`, `oneCopStrongCaptures_of_isTrapped`, `exists_strongLegal_isTrapped_of_outDegree_le_one`, `oneCopStrongCaptures_of_outDegree_le_one`, `oneCopStrongCaptures_of_push_outNeighbor_pair` |
| §1 Theorem 1.1 (`C:DAG`), §3 Lemma 3.1 (`L:pushDAG`) & Lemma 3.2 (`T:DAG`) | `PushableDAG.lean` | `IsPushableToDAG`, `pushSet_compl_reflTransGen_step`, `exists_pushList_compl_reflTransGen_step`, `exists_isPushReachable_isAcyclic_unique_source`, `classicalCapturesFrom_of_isAcyclic_reflTransGen`, `strongPushCopNumber_eq_one_of_isPushableToDAG`, `cyclicDiamondDigraph_benchmark` |
| §1 Proposition 1.2 (`P:degenerate`) & Corollary 1.3 (`T:3-degenrate`) | `Degenerate.lean` | `oneCopStrongCaptures_of_induce_degree_le_three`, `isStrongPushCopWin_one_of_degree_le_three_of_components`, `strongPushCopNumber_eq_one_of_outDegree_add_inDegree_le_three`, `strongPushCopNumber_eq_one_of_isSubgraphDegenerate_three`, `strongPushCopNumber_eq_one_of_isDegenerate_three`, `wheelFiveGraph_nonvacuity` |
| §4 Claims 4.4 (`C:edge`), 4.5 (`C:neighborvisited`), & 4.6 Case 1 (`C:nonEdge`) | `FourRegularClaims.lean` | `PurePushTrapsWithin`, `purePushTrapsWithin_three_of_outNeighborSet_pair_adj`, `purePushTrapsWithin_two_of_outDegree_ne_two`, `purePushTrapsWithin_four_of_nonEdge_case_one`, `oneCopStrongCaptures_of_nonEdge_case_one` |
| §4 Claim 4.6 (`C:nonEdge`), Lemma 4.3 (`L:regular`), §1 & §4 Lemma 1.4 (`T:4-regular`) & Theorem 1.5 (`T:maxdegree`) | `MaxDegreeFour.lean` | `oneCopStrongCaptures_of_nonEdge_case_two`, `exists_push_invariant_or_oneCopStrongCaptures_of_nonEdge`, `exists_strongLegal_invariant_or_oneCopStrongCaptures_of_isRegularOfDegree_four`, `strongPushCopNumber_eq_one_of_isRegularOfDegree_four`, `strongPushCopNumber_eq_one_of_maxDegree_le_four`, `cyclicOctahedronDigraph_benchmark`, `nonPushableDAGFiveDigraph_benchmark` |
