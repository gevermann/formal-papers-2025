# Reflexive Digraph Reconfiguration by Orientation Strings (`arXiv:2501.01599`)

Lean 4 formalization of **David Emmanuel Pazmiño Pullas** and **Mark Siggers**, *Reflexive Digraph Reconfiguration by Orientation Strings* ([`arXiv:2501.01599`](https://arxiv.org/abs/2501.01599), 2025).

**Scope & Outcome Summary**: All well-posed definitions, Section 1 background facts/remarks, Section 2 reduction tools, Section 3 monotone-fiber characterization, and Section 4 `Turing.FinTM2` streaming complexity algorithms are formalized inside `namespace Papers.arxiv_2501_01599` using **standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound`). For **Theorem 1.8 Case (3)** (`main.tex:313-330`), the paper's literal non-cyclic component count `c = |[s] \ Γ|` is disproved under all standing and local hypotheses (`Papers.arxiv_2501_01599.theorem_1_3_refuted`) with a standing-hypothesis non-vacuity witness (`Papers.arxiv_2501_01599.standing_hypotheses_nonvacuous`), and the exact sharp replacement (`r * |strictly extendable non-cyclic shifts|`) is proved in `Papers.arxiv_2501_01599.theorem_1_3_repaired`. See `## Refuted Key Results` and `## Formalization Notes` below.

## Source & Attribution

- **Title**: *Reflexive Digraph Reconfiguration by Orientation Strings*
- **Author(s)**: David Emmanuel Pazmiño Pullas, Mark Siggers
- **Copyright**: Copyright © 2025 David Emmanuel Pazmiño Pullas, Mark Siggers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.01599 (`arXiv:2501.01599v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 1.8 Case (3)** (`main.tex:313-330`, `arXiv:2501.01599`) — disproved in `Papers.arxiv_2501_01599.theorem_1_3_refuted` (`: ¬ Theorem1_3LiteralStatement`, zero `sorry`s under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`), with standing-hypothesis non-vacuity witness `Papers.arxiv_2501_01599.standing_hypotheses_nonvacuous`, `r > 1` counterexample `Papers.arxiv_2501_01599.theorem_1_3_counterexample_r_gt_1` (`C = D = ++++`, `m = n = 4`, `√D = +`, `s = 1`, `r = 4`, `R = 4`, `w = 1`: `#(Finset.univ \ Γ) = 1` vs `Nat.card (homWindSubgraph x x 1).WCC = 4`), `r = 1` counterexamples `Papers.arxiv_2501_01599.theorem_1_3_counterexample_r_eq_1` (`C = D = +++-` and `C = +++--+`, `D = +++--`: `c = 4` vs `1`), sharp replacement `Papers.arxiv_2501_01599.theorem_1_3_repaired` (and `Papers.arxiv_2501_01599.theorem_1_3_noncyclic_case`: `r * #{i : ZMod s | σ^i(√D)^{wr} ≤* C ∧ σ^i(√D)^{wr} y_{i+1} ≰* C}`), with zero broken downstream dependencies (every downstream result, including Section 4 Proposition 4.3, is formalized directly against the true component characterization in `decideRecon_iff_reachable` and `proposition_4_3_recon_complexity`).

## Formalization Notes

The following discrepancies between compiled claims in `arXiv:2501.01599` (`main.tex`) and their true mathematical statements were identified and addressed during formalization (note that internal Lean declaration names such as `theorem_1_3_*` retain their original identifier naming while corresponding to compiled Theorem 1.8):

1. **Theorem 1.8 Case (3) non-cyclic component count** (`main.tex:313-330`, `arXiv:2501.01599`):
   As recorded in `## Refuted Key Results`, the literal formula `|[s] \ Γ|` (counting shifts `i : ZMod s` with `σ^i(√D)^{wr} y_{i+1} ≰* C`) omits the multiplicity factor `r = n / s` when `r > 1` (`Papers.arxiv_2501_01599.theorem_1_3_counterexample_r_gt_1`) and fails to intersect with `Γ` (shifts satisfying `σ^i(√D)^{wr} ≤* C`, i.e., having at least one homomorphism in the corresponding cyclic fiber; see also `Papers.arxiv_2501_01599.theorem_1_3_counterexample_r_eq_1`). The literal statement is disproved under all standing and local hypotheses in `Papers.arxiv_2501_01599.theorem_1_3_refuted` (with standing-hypothesis non-vacuity witness `Papers.arxiv_2501_01599.standing_hypotheses_nonvacuous`), and replaced by the sharp count `r * |strictly extendable non-cyclic shifts|` in `Papers.arxiv_2501_01599.theorem_1_3_noncyclic_case` and `Papers.arxiv_2501_01599.theorem_1_3_repaired`.

2. **Theorem 1.8 exceptional-case typo `w ≤^* R/r`** (`main.tex:324`, `arXiv:2501.01599`):
   The inequality printed as `w ≤^* R/r` in `main.tex:324` is a typo for the numeric bound `w ≤ R / r` (`w * r ≤ R`). In `theorem_1_3_exceptional_case` and `theorem_1_3_repaired`, this condition is formalized as `w * r ≤ R`, and is verified even at the tight boundary `m = w * n` (where simultaneous multi-vertex up/down moves link all vertices of `Hom_w(C, D)` into a single cyclic component).

3. **Lemma 2.4** (`main.tex:421-425`, `arXiv:2501.01599`):
   The literal auxiliary digraph definition in `main.tex:421-425` puts an arc `g → g'` when `(φ(g), φ'(g')) ∈ E(H)`, rather than the Maróti–Zádori condition `(g, g') ∈ E(G)` and `(φ'(g), φ(g')) ∉ E(H)` (or its dual). Under the literal definition (`auxDigraphPaper`), the Maróti–Zádori non-refinability equivalence fails (`lemma_2_4_mz_literal_refuted`). We formalize the standard Maróti–Zádori digraph (`auxDigraphMZ`) and prove both the equivalence (`lemma_2_4_mz_repaired`) and the terminal-SCC characterization (`lemma_2_4_mz_terminal_scc`).

4. **Lemma 2.6** (`main.tex:439-490`, `arXiv:2501.01599`):
   - **Part (1) (`m = n`)**: Formalized in `lemma_2_6_refine_part1` for all `3 ≤ n` and non-contractible `D` (`IsNonContractibleCycle (reflexiveCycle n y)`, including directed `3`-cycles `n = 3` where the hypothesis holds vacuously) under `IsIncreasingHom φ` (since the §2 standing hypothesis `0 ≤ w ≤ m/n` at `main.tex:356` excludes decreasing maps, whose wind is `-m/n < 0`).
   - **Part (2) (`m > n`)**: The literal claim that `m > n` implies `|T| = 1` for every non-refinable up edge `φφ'` out of an increasing map fails for two independent reasons: (i) when `C` contains symmetric (`*`) arcs, a non-refinable one-step up edge can move a multi-vertex monochromatic interval of `C` simultaneously (`C = +++++*`, `D = ++++`, `|T| = 2`, formalized in `lemma_2_6_refine_literal_part2_refuted`); and (ii) even when `C` is strictly oriented, the proof at `main.tex:488` infers existence of a stationary edge from `m > n` alone, overlooking wind `w ≥ 2` with `m = w * n > n` (`C = --------`, `D = ****`, `w = 2`, `|T| = 8` and `φ` non-constant on `T`, formalized in `lemma_2_6_refine_literal_part2_refuted_oriented`), where Part (1)'s full-cycle shift occurs instead. `lemma_2_6_refine_part2_repaired` proves the exact unconditional `m > n` dichotomy across all `3 ≤ n` and non-contractible `D`: whenever `(m : ℤ) ≠ homWind φ * n` (which holds whenever `homWind φ = 1`, `lemma_2_6_refine_part2_wind_one`, and whenever `φ` has a stationary edge, `lemma_2_6_refine_part2_of_stationary`), `φ` is constant on `T`, `IsOneStepUpEdge φ φ'` holds, and `|T| = 1` if `C` is oriented; whereas when `(m : ℤ) = homWind φ * n` (`w ≥ 2`), `D` is symmetric, `T = V(C)`, and `C` is directed (`lemma_2_6_refine_of_all_inc`).

5. **Lemma 4.2 proof rounding notation** (`main.tex:696`, `arXiv:2501.01599`):
   The proof at `main.tex:696` writes `⌈c/p⌉` where floor `⌊c / p⌋` (`greedyRepeatCount u (cycleStringList x) / s`) is meant; Part (1) is proved with exact floor division in `lemma_4_2_streaming_complexity` and `lemma_4_2_part1_tm2`.

6. **Proposition 4.3 boundary case `m = |w| * n`** (`main.tex:710-719`, `arXiv:2501.01599`):
   While the text focuses on `m > |w| * n`, our decider `decideRecon` and explicit `Turing.FinTM2` machine `reconTM2` cover all `m ≥ 3` including `m = |w| * n` (where outside the exceptional symmetric-target directed-instance case, `Hom_w(C, D)` has no edges so reachability reduces to `φ = ψ`), proved in `decideRecon_iff_reachable` and `proposition_4_3_recon_complexity`.

(The informal Remark 1.10 at `main.tex:344-348` summarizes `[BLS21]` on non-reflexive `C` and notes an open complexity problem for `D` of length `4` containing a `4`-cycle of algebraic length `4`, containing no theorem or proof.)

## Module & Theorem Mapping

| Paper Item | Compiled Source (`main.tex`) | Lean Declaration(s) | Module |
|---|---|---|---|
| Section 1 Definitions (incl. Definition 1.3) | `main.tex:118-299` | `OrientationSym`, `reflexiveCycle`, `homGraph`, `homWind`, `primitivePeriod`, `IsMonotoneHom`, `IsUpEdge`, `IsDownEdge`, `maxRepeatR`, `shiftExtendSet` | `Defs.lean` |
| Fact 1.1 (Symmetric cycles) | `main.tex:147-155` | `fact_1_1_symmetric_cycles` | `SymmetricCycles.lean` |
| Fact 1.4 (Wind invariance) | `main.tex:220-222` | `fact_1_3_wind_invariance` | `WindScaling.lean` |
| Fact 1.5 (Monotone wind-1 characterization) | `main.tex:263-265` | `fact_1_4_monotone_wind_one` | `WindScaling.lean` |
| Fact 1.6 (Monotone wind-`w` characterization) | `main.tex:270-272` | `fact_1_5_monotone_wind_w` | `WindScaling.lean` |
| Remark 1.9 (Reduction to `w = 0, 1`) | `main.tex:333-335` | `remark_1_2_wind_scaling` | `WindCoverLift.lean` |
| Reverse-orientation remark | `main.tex:218, 339` | `remark_1_4_reverse_wind` | `WindReverse.lean` |
| Theorem 1.8 Refutation | `main.tex:313-330` | `Theorem1_3LiteralStatement`, `standing_hypotheses_nonvacuous`, `theorem_1_3_counterexample_r_gt_1`, `theorem_1_3_refuted` | `MainTheoremRefutation.lean` |
| Theorem 1.8 (`r = 1` counterexamples) | `main.tex:313-330` | `theorem_1_3_counterexample_r_eq_1` | `MainTheorem.lean` |
| Theorem 1.8 (Repaired, all 5 cases) | `main.tex:313-330` | `theorem_1_3_repaired`, `theorem_1_3_wind_zero`, `theorem_1_3_exceptional_case`, `theorem_1_3_cyclic_case`, `theorem_1_3_noncyclic_case`, `theorem_1_3_empty_case` | `MainTheorem.lean`, `MainTheoremCases.lean`, `MainTheoremNonCyclic.lean` |
| Lemma 2.1 | `main.tex:362-375` | `lemma_2_1_pushup` | `CycleStepHelpers.lean` |
| Lemma 2.2 | `main.tex:387-396` | `lemma_2_2_uptomono` | `ToolsCutbacks.lean` |
| Corollary 2.3 | `main.tex:401-403` | `corollary_2_3_uptomono2` | `Tools.lean` |
| Lemma 2.4 | `main.tex:421-425` | `lemma_2_4_mz_literal_refuted`, `lemma_2_4_mz_repaired`, `lemma_2_4_mz_terminal_scc` | `ToolsRefinement.lean` |
| Lemma 2.5 | `main.tex:430-432` | `lemma_2_5_bls21_up_or_down` | `ToolsRefinement.lean` |
| Lemma 2.6 | `main.tex:439-490` | `lemma_2_6_refine_part1`, `lemma_2_6_refine_literal_part2_refuted`, `lemma_2_6_refine_literal_part2_refuted_oriented`, `lemma_2_6_refine_part2_repaired` | `ToolsRefineLem.lean`, `ToolsRefinePart2.lean` |
| Fact 3.1 (`Mon_0(C,D) ≃ D`) | `main.tex:502-509` | `fact_3_1_mon_zero_iso` | `MonotoneFibersBase.lean` |
| Fact 3.5 (`Mon_1(C,D;i)` connected) | `main.tex:562-565` | `fact_3_5_mon_fiber_connected` | `MonotoneFibersOrder.lean` |
| Fact 3.6 | `main.tex:571-573` | `fact_3_6_mon_red_easy` | `MonotoneFibersRedEasy.lean` |
| Proposition 3.7 | `main.tex:582-615` | `prop_3_7_mon_reduction` | `MonotoneFibers.lean` |
| Fact 4.1 (Primitive root) | `main.tex:670-677` | `fact_4_1_primitive_root_complexity` | `AlgorithmsGreedy.lean` |
| Lemma 4.2 | `main.tex:682-707` | `lemma_4_2_streaming_complexity`, `lemma_4_2_part1_tm2`, `lemma_4_2_part2_tm2`, `lemma_4_2_part3_tm2` | `AlgorithmsGreedy.lean`, `Algorithms.lean` |
| Proposition 4.3 | `main.tex:710-719` | `decideRecon_iff_reachable`, `evalSpec_reconSpec`, `proposition_4_3_recon_complexity` | `AlgorithmsRecon.lean`, `AlgorithmsReconTM2Proofs.lean`, `Algorithms.lean` |
