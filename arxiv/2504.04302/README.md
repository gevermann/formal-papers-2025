# Formalization of `arXiv:2504.04302`: AbsInf in Dijkstra's Algorithm

Lean 4 (`v4.36.0`) formalization of the object semantics, Dijkstra integration, IEEE-754 binary64 comparison correspondence, Welch's one-tailed $t$-test framework, and Appendix A.1 synthetic benchmark graphs from *AbsInf: A Lightweight Object to Represent `float('inf')` in Dijkstra's Algorithm* (`arXiv:2504.04302`).

All formalized results live inside `namespace Papers.arxiv_2504_04302` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical hardware runtime measurements reported in Tables 1 and 2, the OpenStreetMap route timing experiments, and the empirically observed $p$-value `0.0002175` are physical benchmarking measurements outside formal deductive verification; we formalize the algorithmic equivalence, shortest-path correctness, operation/coercion counts, IEEE-754 representation, and statistical test bounds that underpin them.

## Source & Attribution

- **Title**: *AbsInf: A Lightweight Object to Represent float('inf') in Dijkstra's Algorithm*
- **Author(s)**: Anjan Bellamkonda, Laksh Bharani, Harivatsan Selvam
- **Copyright**: Copyright © 2025 Anjan Bellamkonda, Laksh Bharani, Harivatsan Selvam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.04302 (`arXiv:2504.04302`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Structure & Main Results

Root export module: `Papers/arxiv_2504_04302.lean`.

| Module | Paper Section (`main.tex`) | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2504_04302/AbsInf.lean` | §2.1 Object Behavior (`main.tex:82-167`) | `AbsInfVal`, `RichCmpOp`, `absInfRichCompare`, `pyCompare`, `pyLt`, `absInfAddLeft`, `toWithTopEquiv`, `pyCompare_lt_eq_some_decide`, `pyCompare_gt_absInf_finite`, `pyCompare_lt_finite_absInf`, `toWithTop_absInfAddLeft_finite`, `pyCompareWith_lt_eq_some_decide`, `opCoercions_absInf_le_floatInf` |
| `Papers/arxiv_2504_04302/Dijkstra.lean` | §2.2 Integration with Dijkstra's Algorithm (`main.tex:169-204`) | `dijkstraBasic`, `dijkstraAbs`, `dijkstraBasicLiteral`, `dijkstraAbsLiteral`, `dijkstraAbs_equiv_dijkstraBasic`, `dijkstraVisitedOrderAbs_eq_basic`, `dijkstraAbsWith_eq_dijkstraAbs`, `dijkstraAbs_correct`, `dijkstraAbs_eq_cslib_dijkstra_client`, `dijkstraComparisons_eq`, `dijkstraRunCoercions_absInf`, `dijkstraRunCoercions_floatInf_pos` |
| `Papers/arxiv_2504_04302/Binary64AndStats.lean` | §1 Fig. 1 (`main.tex:68-74`), §2.5 & §3 (`main.tex:216-269`) | `Binary64`, `Binary64.bitsEquiv`, `Binary64.toBits_posInf`, `Binary64.classification_exhaustive`, `Binary64.ieeeLt_eq_pyLt`, `welchSE_pos`, `welchTStat_neg_iff`, `welchDF_ge_min`, `welchDF_le_add`, `paper_welch_df_bounds`, `paper_welch_rejects_null`, `percentImprovement_pos_iff` |
| `Papers/arxiv_2504_04302/Benchmarks.lean` | Appendix A.1 (`main.tex:339-442`) | `linearChain1`, `sparseTree1`, `denseGraph1`, `disconnectedGraph1`, `cycleGraph1`, `worstCaseTie1`, `realWorldLike1`, `literal_dijkstraAbs_fails_linearChain1`, `dijkstraAbs_linearChain1`, `dijkstraAbs_denseGraph1`, `dijkstraAbs_disconnectedGraph1`, `dijkstraAbs_cycleGraph1`, `dijkstraAbs_worstCaseTie1`, `dijkstraAbs_realWorldLike1`, `nonvacuity_joint_absInf_dijkstra_welch` |

### Upstream Library Reuse

- **Mathlib**: `WithTop`, `ENat` (`ℕ∞`), `EReal`, `Real.sqrt`, `Equiv`, `BitVec`.
- **CslibFrontier**: `Cslib.Algorithms.Dijkstra.ListInstance`, `Cslib.Algorithms.Dijkstra.Instance`, `Cslib.Algorithms.Dijkstra.Instance.Inv` (`Inv.init`, `Inv.step`, `Inv.eq_dist`), `Cslib.Algorithms.Dijkstra.ListInstance.relaxEdges_eq_relax`, and `Cslib.Algorithms.Lean.Dijkstra.dijkstra_correct`.

## Formalization Notes

1. **Relaxation condition orientation in `dijkstra_basic` and `dijkstra_abs` (`main.tex:183, 199`, `arXiv:2504.04302`)**:
   The printed Python listings at `main.tex:183` and `main.tex:199` write `if distances[neighbor] < new_distance:` rather than `if new_distance < distances[neighbor]:`. Because all non-source distances are initialized to infinity (`float('inf')` or `AbsInf()`), `∞ < new_distance` always evaluates to `False`, so no non-source distance is ever updated. We formalize this verbatim in `Papers.arxiv_2504_04302.dijkstraBasicLiteral_eq_top_of_ne_source` and `Papers.arxiv_2504_04302.dijkstraAbsLiteral_eq_absInf_of_ne_source`, together with a concrete counterexample witness on the paper's Appendix A.1 graph `Linear_Chain_1` (`main.tex:343`) in `Papers.arxiv_2504_04302.literal_dijkstraAbs_fails_linearChain1`. Under the standard relaxation check `new_distance < distances[neighbor]` matching Dijkstra's algorithm (`main.tex:171`), we prove exact behavioral equivalence (`dijkstraAbs_equiv_dijkstraBasic`), identical vertex-extraction order (`dijkstraVisitedOrderAbs_eq_basic`), and full shortest-path correctness (`dijkstraAbs_correct`, `dijkstraAbs_eq_cslib_dijkstra_client`).

2. **`AbsInf_richcompare` asymmetry on `(AbsInf, AbsInf)` and unimplemented operators (`main.tex:107-117`, `arXiv:2504.04302`)**:
   The C function `AbsInf_richcompare` unconditionally returns `Py_RETURN_TRUE` for `Py_GT`, `Py_RETURN_FALSE` for `Py_LT`, and `Py_RETURN_NOTIMPLEMENTED` for all other opcodes. Consequently, `AbsInf() > AbsInf()` evaluates to `True` (`Papers.arxiv_2504_04302.pyCompare_gt_absInf_self`), violating irreflexivity of `>` and `<`/`>` duality (`Papers.arxiv_2504_04302.pyCompare_gt_ne_lt_swap`), while `<=`, `>=`, `==`, and `!=` return `NotImplemented` (`pyCompare_le_absInf_left`, `pyCompare_ge_absInf_left`, `pyCompare_eq_absInf_left`, `pyCompare_ne_absInf_left`). Remarkably, CPython's reflected `<` dispatch (`pyCompare .lt`) agrees identically with Mathlib's `WithTop` strict order across all four operand combinations (`pyCompare_lt_eq_some_decide`), and `Papers.arxiv_2504_04302.dijkstraAbsWith_eq_dijkstraAbs` proves that Dijkstra's algorithm is invariant to these edge cases.

3. **`AbsInf_add` operand order under CPython `nb_add` (`main.tex:119-123`, `arXiv:2504.04302`)**:
   `AbsInf_add(self, other)` executes `Py_INCREF(self); return self;`. This satisfies left-addition neutrality `AbsInf + x = AbsInf` (`absInfAddLeft_absInf`) and matches Mathlib's `WithTop` addition whenever the right operand is finite (`toWithTop_absInfAddLeft_finite`), which covers `distances[current] + weight` at `main.tex:198`. Under CPython's C-API `nb_add` calling convention (which passes `(v, w)` in original operand order on fallback), `finite a + AbsInf` returns `finite a` (`absInfAddLeft_finite_absInf`) rather than `AbsInf`.
