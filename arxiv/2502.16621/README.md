# Segment Intersection Representations, Level Planarity and Constrained Ordering Problems

Lean 4 (`v4.36.0`) formalization of all 9 theorems, lemmas, and corollaries in Simon D. Fink,
Matthias Pfretzschner, and Peter Stumpf's paper *"Segment Intersection Representations, Level
Planarity and Constrained Ordering Problems"* (`arXiv:2502.16621`), proved unconditionally under
standard Lean axioms.

## Source & Attribution

- **Title**: *Segment Intersection Representations, Level Planarity and Constrained Ordering Problems*
- **Author(s)**: Simon D. Fink, Matthias Pfretzschner, Peter Stumpf
- **Copyright**: Copyright © 2025 Simon D. Fink, Matthias Pfretzschner, Peter Stumpf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.16621 (`arXiv:2502.16621`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All 9 compiled claims—including the Bläsius–Rutter quadratic-time algorithm for alternating-path
2-fixed Simultaneous PQ-Ordering (`buildPyramidM`, `extractTwoColorM`, `solveTwoColoringM`) and
the resulting quadratic-time algorithm for proper $\mathcal{T}$-Level Planarity and quartic-time
algorithm for Semi-Fixed HV-Segment Intersection—are proved completely without `sorry`, `admit`,
`native_decide`, or external axioms.

## Formalized Results

Every compiled theorem, lemma, and corollary in `main.tex` is
formalized under `namespace Papers.arxiv_2502_16621`:

| Paper Claim (`main.tex`) | Lean Declaration (`Papers.arxiv_2502_16621.*`) | Module | Summary |
| :--- | :--- | :--- | :--- |
| Theorem `thm:hv-to-rtlp` (`main.tex:214-217`) | `thm_hv_to_rtlp` | `HVToTLP.lean` | $O((n+1)^2)$ reduction from `SF-HV-SEG` (`HVSegFin`) to proper $\mathcal{T}$-Level Planarity (`TLevelFin`) on disjoint level-monotone paths with at most one non-trivial constraint per level |
| Corollary `cor:hvp-quartic` (`main.tex:252-254`) | `cor_hvp_quartic` | `QuadraticSolver.lean` | `SF-HV-SEG` (`HVSegFin`) is decidable in $O((n+1)^4)$ time via `solveHVSeg` |
| Lemma `lem:level-monotone` (`main.tex:263-266`) | `lem_level_monotone` | `LevelMatching.lean` | Linear-time reduction (`tlpToMatching`) from proper $\mathcal{T}$-Level Planarity to an equivalent matching instance |
| Lemma `lem:tlp-hv` (`main.tex:280-283`) | `lem_tlp_hv` | `TLPToHV.lean` | Quadratic-time reduction (`tlpToHV`) from proper $\mathcal{T}$-Level Planarity to `SF-HV-SEG` |
| Lemma `lem:pqprobCharacterization` (`main.tex:360-368`) | `lem_pqprob_characterization` | `PQEquiv.lean` | Sequential PQ-Ordering (`SeqPQInstance`) equivalence with pairwise consistent per-tree linear orders |
| Lemma `lem:levelPlanarEmbedding` (`main.tex:426-430`) | `levelPlanar_iff_consistent_orders` | `LevelPlanarity.lean` | Proper level graph level planarity iff consistent per-level linear orders exist (citing Randerath–Speckenmeyer–Boros–Hammer–Kogan–Makino–Simeone `rsb-asf-01`) |
| Lemma `lem:pqprob2tlp` (`main.tex:434-436`) | `lem_pqprob2tlp` | `PQToTLP.lean` | Linear-time reduction (`seqPQToTLP`) from Sequential PQ-Ordering to proper $\mathcal{T}$-Level Planarity via two-laminar PQ-tree decomposition |
| Lemma `lem:tlp2pqprob` (`main.tex:462-465`) | `lem_tlp2pqprob` | `TLPToPQ.lean` | Linear-time reduction (`tlpToSeqPQ`) from proper $\mathcal{T}$-Level Planarity to Sequential PQ-Ordering |
| Theorem `thm:pqrob2simpq` (`main.tex:486-489`) | `thm_pqrob2simpq` | `QuadraticSolver.lean` | Linear-time reduction (`seqPQToSimPQ`) from Sequential PQ-Ordering to max-degree-2 alternating-path Simultaneous PQ-Ordering (`SimPQInstance`) plus $O((n+1)^2)$ decision algorithm (`solveAlternatingSimPQ`, `solveSeqPQ`) |

Additional supporting results exported in `QuadraticSolver.lean` and `Witnesses.lean`:

- `solveAlternatingSimPQ_ret_iff`, `solveAlternatingSimPQ_time_le`: exact soundness, top-down
  reconstruction completeness, and $O((n+1)^2)$ time bound for alternating-path `SimPQOrd`.
- `solveTLP_quadratic`: $O((n+1)^2)$ decision algorithm `solveTLP` for proper $\mathcal{T}$-Level Planarity.
- `Witnesses.lean`: concrete non-degenerate intended-domain YES and NO instances for `HVSegFin`,
  `TLevelFin`, `SeqPQFin`, and `SimPQInstance`, plus a concrete non-proper level graph witnessing
  the necessity of `G.IsProper` in `levelPlanar_iff_consistent_orders`.

## Upstream Dependencies

- **`Mathlib`**: `SimpleGraph`, `Finset`, `LinearOrder`, `ContinuousOn`, `intermediate_value_Icc`,
  and finite cardinality/permutation APIs.
- **`Cslib`**: `Cslib.Algorithms.Lean.TimeM` for explicit, compositional time-complexity tracking
  of all reductions and decision algorithms.

## Modeling Conventions

- **Geometric definitions**: `HVSegmentRep` models horizontal and vertical closed line segments in
  $\mathbb{R}^2$ (`Set.Icc` intervals with strict horizontal $y$-ordering, pairwise disjoint
  vertical segments, and exact intersection equivalence with adjacency). `LevelPlanarDrawing`
  models continuous $y$-monotone edge curves in $\mathbb{R}^2$ avoiding non-endpoint vertices and
  edge crossings for general `LevelGraph`s; `levelPlanar_iff_consistent_orders` explicitly uses
  properness (`G.IsProper`).
- **Typographic clarifications in `main.tex`**:
  - In Lemma `lem:levelPlanarEmbedding` (`main.tex:429`), the printed equation
    $i = \ell(a) = \ell(u) = 1 + \ell(b) = 1 + \ell(v)$ pairs with $b <_{\sigma_{i+1}} v$; the
    formalization follows the intended adjacent-level convention
    $\ell(a) = \ell(u) = i$ and $\ell(b) = \ell(v) = i + 1$ with
    $a <_{\sigma_i} u \Leftrightarrow b <_{\sigma_{i+1}} v$ (`ConsistentLevelOrders`).
  - In the `SimPQOrd` prose (`main.tex:480`), the arc leaf-map direction is written from target to
    source while lines `main.tex:481` and `main.tex:493` state that the source order induces a
    suborder of the target order; `SimPQArc` follows lines `481` and `493` with an injective
    `leafMap : Fin (leafBound src) → Fin (leafBound tgt)`.

## Module Structure

- `Papers/arxiv_2502_16621.lean`: root umbrella re-exporting all 33 submodules.
- `Defs.lean`: core geometric, graph, laminar-tree, PQ-tree, and problem-instance definitions.
- `LevelPlanarity.lean`: `lem:levelPlanarEmbedding`, linear-order merging, and `SF-HV-SEG` combinatorial characterization.
- `HVToTLP.lean`: `thm:hv-to-rtlp`.
- `LaminarExt.lean`, `LevelMatching.lean`, `TLPToHV.lean`: laminar order extension, `lem:level-monotone`, and `lem:tlp-hv`.
- `PQEquiv.lean`, `PQLaminar.lean`, `PQToTLP.lean`, `TLPToPQ.lean`: `lem:pqprobCharacterization`, two-laminar PQ-tree decomposition, `lem:pqprob2tlp`, and `lem:tlp2pqprob`.
- `PQToSimPQ.lean`: linear-time reduction from `SeqPQOrd` to max-degree-2 alternating-path `SimPQOrd`.
- `PQProj.lean`, `PQReduceDefs.lean`, `PQReduceP.lean`, `PQReduce.lean`, `PQIntersect.lean`, `PQTimeM.lean`: Booth–Lueker canonical PQ-tree projection, single-pass reduction, intersection, and time-tracked implementations.
- `TwoColor.lean`: linear-time BFS signed 2-coloring (`solveTwoColoringM`).
- `PQStructure.lean`, `PQRealize.lean`, `PQNormalized.lean`, `PQChains.lean`: canonical PQ-tree subtree structure, realization via flip/P-node permutations, normalized arcs, and chain merging.
- `SimPQPyramidDefs.lean`, `SimPQPyramidValid.lean`, `SimPQPyramidPotential.lean`, `SimPQPyramidBuild.lean`, `SimPQPyramidLevels.lean`, `SimPQPyramidSound.lean`: Bläsius–Rutter normalization pyramid construction, potential-based quadratic complexity bound, and soundness.
- `PyramidTwoColorDefs.lean`, `PyramidTwoColorExtract.lean`, `PyramidTwoColor.lean`: binary-node synchronization 2-coloring extraction and quadratic bounds.
- `QuadraticSolver.lean`: `solveAlternatingSimPQ`, `thm:pqrob2simpq`, `solveTLP_quadratic`, and `cor:hvp-quartic`.
- `Witnesses.lean`: concrete non-degenerate YES/NO instances and joint-hypothesis non-vacuity witnesses.
