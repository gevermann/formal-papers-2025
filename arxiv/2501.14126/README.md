# Generalized Cell Maps (`arXiv:2501.14126v1`)

Lean 4 formalization of **Generalized cell maps** by Carlos Islas, Benjamín A. Itzá-Ortiz, and
Rocío Leonel (`arXiv:2501.14126v1`, `main.tex`). All theorems are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

The items below record minor typographical slips and boundary hypotheses clarified during the Lean 4
formalization of *Generalized cell maps* (`arXiv:2501.14126v1`, `main.tex`).
Every boundary condition is backed by a compiling counterexample in
`Papers/arxiv-2501.14126/Counterexamples.lean` or `Papers/arxiv-2501.14126/SineCurveExample.lean`.

1. **Non-transitive star relation in Example 2.6 (`main.tex:582–584`)**
   - *Source text*: Defines $s_n = \Delta \cup ([1/2, 1] \times \{1/2\}) \cup (\{1/2\} \times [1/2, 1])$ on $[0, 1]$ and takes $(H_n, s_n)$ as a g-cell structure.
   - *Clarification*: Because $3/4 \sim 1/2 \sim 1$ without $3/4 \sim 1$, the induced limit relation fails transitivity (`ex26LiteralH_not_isGCellStructure`). Replacing $s_n$ by its transitive closure $\Delta \cup [1/2, 1]^2$ (`ex26H`) restores transitivity and yields a homeomorphic quotient map `ex26F : G^* ≃ₜ H^*` between copies of $[0, 1]$ with no continuous weak g-cell lift (`ex26_continuous_quotMap_no_continuous_lift`).

2. **Quotient-projection vs. inverse-limit neighborhoods in Theorem 2.5 (1) (`main.tex:465–468`)**
   - *Source text*: Phrases the continuity criterion using open sets $V \subset H^*$ while applying the inverse-limit neighborhood basis to the preimage $q_H^{-1}(V) \subseteq H_\infty$.
   - *Clarification*: `continuous_weakGCellMap_of_isOpenMap_quotProj` and `continuous_weakGCellMap_of_saturated_nhds_basis` state the criterion directly in terms of saturated inverse-limit neighborhoods of $q_H^{-1}(y)$ (which holds automatically when $q_H$ is an open map, as in Debski–Tymchatyn cell structures).

3. **Neighborhood-separation hypothesis in Theorem 2.5 (2) (`main.tex:469–473`)**
   - *Source text*: Asserts that if $G$ and $H$ are g-cell structures and each domain level $G_n$ satisfies the neighborhood-separation property (`HasNeighborhoodSep`: for every $x \in G_n$ and open $U \supset B(x, r_n)$ there exists open $O \ni x$ with $B(O, r_n) \subset U$), then any continuous map $F : G^* \to H^*$ lifts to a continuous weak g-cell map $f : G_\infty \to H_\infty$.
   - *Clarification*: Even when both $G$ and $H$ are g-cell structures with compact Hausdorff levels and both satisfy `HasNeighborhoodSep`, folding $[0, 1]_\Delta$ onto $(\{0, 1\} \times [0, 1]) / ((0, 1) \sim (1, 0))$ produces a continuous map $F : G^* \to H^*$ with no continuous lift (`liftF2_hasNeighborhoodSep_continuous_no_lift`). `exists_continuous_weakGCellMap_of_hasSection` supplies a continuous lift in the presence of a continuous section of $q_H$.

4. **Nonempty-slice side condition in Lemma 3.2 (1b) (`main.tex:719`)**
   - *Source text*: States that if $x_i$ and $y_j$ are close cells in $G$ and $b \in f(y_j)$, then $a$ and $b$ are close cells in $H$ for every $a \in f(x_i) \cap H_{b.1}$.
   - *Clarification*: The proof assumes $f(y_j) \cap H_{b.1} \neq \emptyset$ (indeed, when $a \in f(x_i) \cap H_{b.1}$ and $f(y_j) \cap H_{b.1} = \emptyset$, $a$ and $b$ need not be close even for Debski–Tymchatyn cell structures, as shown in `closecells1b_counterexample`). `closeCells_of_closeCells_nonempty` includes $(f(y_j) \cap H_{b.1}).\mathrm{Nonempty}$.

5. **1-based index typography in Proposition 3.3 (level-induced g-cell map) (`main.tex:765`)**
   - *Source text*: Writes $j \in \{0, 1, \dots, i\}$ in a 1-based sequence $G_1, G_2, \dots$.
   - *Clarification*: In 0-based indexing (`gcellMapOfLevelMaps`), the image slice at $\langle i, x \rangle$ spans levels $k \le i$.

6. **Transitivity of level relations in Proposition 3.4 (`main.tex:790–903`)**
   - *Source text*: Assumes only that $H$ is a g-cell structure (transitivity of the limit relation on $H_\infty$) when constructing a weak g-cell selector $\bar{f}$ from slices of a g-cell map $f$, and uses $f(x_i)$ rather than $f(x_{i_k})$ in the inductive step at line 857.
   - *Clarification*: When individual level relations on $H_k$ are not transitive (even though the limit relation on $H_\infty$ is transitive), a g-cell map $f$ can admit no weak g-cell selector at all (`propGCellMap_inducedThread_counterexample`). Assuming levelwise transitivity on $H_k$ (`isWeakGCellMap_inducedThread_of_levelTrans`) makes the diagonal selector `hf.inducedThread` a weak g-cell map.

7. **Full disjoint-union upper hemicontinuity vs. single-summand upper hemicontinuity in Theorem 3.7 (`main.tex:185, 984–1000`)**
   - *Source text*: Defines upper hemicontinuity on $\bigsqcup_{k} H_k$ using sets $W \subset H_k$ in a single summand rather than arbitrary open subsets $W \subseteq \bigsqcup_k H_k$.
   - *Clarification*: When $f(p)$ intersects multiple levels $H_k$, the single-summand condition is vacuously satisfied while `hf.inducedThread` can still be discontinuous (`singleSummandUSC_gcellMap_discontinuous_inducedThread`). Using standard upper hemicontinuity into the topological disjoint union $\bigsqcup_k H_k$ (`UpperHemicontinuous f`), `continuous_of_upperHemicontinuous_singleton` and `continuous_inducedThread_and_quotMap` recover continuity of both $\bar{f}$ and $F$.

8. **Non-transitive star relation in Example 2.4 (`main.tex:423–450`) and complete target relation in Example 3.6 (`main.tex:932–958`)**
   - *Source text*: Example 2.4 defines the star relation around $(1/2, 0)$ on $H_n = [0, 1] \times \{0\} \cup \{1/2\} \times [0, 1]$ and takes $(H_n, s_n)$ as a g-cell structure; Example 3.6 defines $f(g) = \bigcup_{k \le i} H_k$ for $g \in G_i$ between g-cell structures with compact, non-degenerate, Hausdorff $H_n$.
   - *Clarification*: In Example 2.4, the literal star relation around $(1/2, 0)$ fails transitivity (`ex1LiteralH_not_isGCellStructure`); replacing it by its transitive closure $\Delta \cup (\{1/2\} \times [0, 1])^2$ (`ex1H`) yields a g-cell structure with $G^* \simeqₜ [0, 1]$ and $H^* \simeqₜ [0, 1]$ admitting both a discontinuous and a continuous weak g-cell lift (`ex1_quotients_homeomorph_and_F_continuous`, `ex1_exists_discontinuous_and_continuous_lift`). In Example 3.6, Axiom (3) of `IsGCellMap` forces $s_n = H_n \times H_n$, which is instantiated on $[0, 1]$ in `ex36_continuous_gcellMap_discontinuous_lift`.

9. **Simplex-refinement and lift hypotheses in Theorem 3.8 (`main.tex:1012–1035`)**
   - *Source text*: Asserts that every continuous map $F : G^* \to H^*$ between g-cell quotients with $H_1$ a simplex and compact Hausdorff point-pullback slices admits a g-cell map $f$ with a weak g-cell selector $\bar{f}$ realizing $F$.
   - *Clarification*: The proof requires ball pullbacks $q_H^{-1}(F(q_G(\mathrm{St}^2_i(x_i)))) \cap H_k$ to form simplices in $H_k$; without this hypothesis, the identity map between $[0, 1]$ with $(1/2)^n$-tolerances and $[0, 1]$ with $H_1$ complete and $H_{n+1}$ diagonal is a counterexample (`thmLast_counterexample`). `isGCellMap_quotMapLiftGCellMap` formalizes `quotMapLiftGCellMap` under this ball-pullback simplex condition (`hrefine`) together with projection surjectivity (`hsurj : ∀ j, Function.Surjective (InverseLimit.proj G.toInverseSeq j)`), and `quotMapLiftGCellMap_inducedThread_quotMap_eq` establishes $\widehat{\overline{f}} = F$ under an explicit weak g-cell assumption (`hfbar : IsWeakGCellMap G H hf.inducedThread`, which holds for example via `isWeakGCellMap_inducedThread_of_levelTrans`).

## Source & Attribution

- **Title**: *Generalized cell maps*
- **Author(s)**: Carlos Islas, Benjamín A. Itzá Ortiz, Rocío Leonel
- **Copyright**: Copyright © 2025 Carlos Islas, Benjamín A. Itzá Ortiz, Rocío Leonel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.14126 (`arXiv:2501.14126v1`, submitted 2025-01-23; arXiv math.GN (2025); source file `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint under `namespace Papers.arxiv_2501_14126` (and reusable cell-structure foundations under `PaperLib.Topology.CellStructure`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- **Shared Foundations (`PaperLib/Topology/CellStructure/`)**:
  - `PaperLib/Topology/CellStructure/Basic.lean`: cellular graphs (`Topology.CellularGraph`),
    cellular inverse sequences (`Topology.CellularInverseSeq`), close cells (`CloseCells`), Cauchy
    sequences and completeness (`IsCauchyCellSeq`, `ConvergesToThread`, `IsCompleteCellSeq`),
    Debski–Tymchatyn cell structures (`Topology.IsCellStructure`), generalized cell structures
    (`Topology.IsGCellStructure`), and Debski–Tymchatyn cell maps (`Topology.IsDTCellMap`).
  - `PaperLib/Topology/CellStructure/Quotient.lean`: cellular quotient spaces
    (`Topology.GCellQuotient`), Leonel basic open sets (`leonelBasicSet`), neighborhood separation
    (`HasNeighborhoodSep`), and upper/lower hemicontinuity characterizations on disjoint unions of
    levels (`lowerHemicontinuous_sigma_iff`, `upperHemicontinuous_sigma_iff`,
    `UpperHemicontinuous.isOpen_levelSlice_subset`).
- **Paper Modules (`Papers/arxiv-2501.14126/`)**:
  - `Papers/arxiv-2501.14126/WeakGCellMap.lean`: Section 2 weak generalized cell maps
    (`IsWeakGCellMap`), induced weak g-cell maps on inverse limits (`inducedWeakGCellMap`,
    `isWeakGCellMap_inducedWeakGCellMap`), induced continuous quotient maps
    (`WeakGCellMap.quotMap`, `WeakGCellMap.continuous_quotMap`), and lifting/continuity theorems
    (`continuous_weakGCellMap_of_isOpenMap_quotProj`,
    `continuous_weakGCellMap_of_saturated_nhds_basis`, `exists_continuous_weakGCellMap_of_hasSection`).
  - `Papers/arxiv-2501.14126/GCellMap.lean`: Section 3 set-valued generalized cell maps
    (`IsGCellMap`), close-cell preservation (`closeCells_of_same`,
    `closeCells_of_closeCells_nonempty`), g-cell maps induced by level maps (`gcellMapOfLevelMaps`,
    `isGCellMap_gcellMapOfLevelMaps`), thread selection (`exists_weakGCellMap`, `exists_quotMap`,
    `inducedThread`, `isWeakGCellMap_inducedThread_of_levelTrans`), continuity under upper
    hemicontinuity (`continuous_of_upperHemicontinuous_singleton`,
    `continuous_inducedThread_and_quotMap`), and set-valued g-cell lifts of quotient maps
    (`quotMapLiftGCellMap`, `isGCellMap_quotMapLiftGCellMap`,
    `quotMapLiftGCellMap_inducedThread_quotMap_eq`).
  - `Papers/arxiv-2501.14126/Examples.lean`: Example 2.4 (discontinuous weak g-cell
    lift on `[0, 1]`) and Example 3.6 (constant-union g-cell map with discontinuous lift).
  - `Papers/arxiv-2501.14126/SineCurveExample.lean`: Example 2.6 (zigzag topologist's sine-curve
    g-cell structure, non-transitivity of the literal star relation `s_n`, and homeomorphic quotient
    map `G^* ≃ₜ H^*` with no continuous weak g-cell lift).
  - `Papers/arxiv-2501.14126/Counterexamples.lean`: compiling counterexamples documenting the
    boundary hypotheses recorded in `## Formalization Notes`.

## Source-to-Lean Correspondence (`main.tex`)

| Source Reference (`arXiv:2501.14126v1`) | Lean Declaration |
|---|---|
| Section 1 (`main.tex:158–333`): cell structures, g-cell structures, `G^*`, Leonel basis, semicontinuity | `Topology.CellularGraph`, `Topology.CellularInverseSeq`, `Topology.IsCellStructure`, `Topology.IsGCellStructure`, `Topology.GCellQuotient`, `leonelBasicSet`, `upperHemicontinuous_sigma_iff`, `lowerHemicontinuous_sigma_iff` |
| Section 2 Definition (`main.tex:347–355`): weak g-cell map | `Papers.arxiv_2501_14126.IsWeakGCellMap` |
| Section 2 Proposition 2.2 (`main.tex:362–392`) | `inducedWeakGCellMap`, `isWeakGCellMap_inducedWeakGCellMap` |
| Section 2 Theorem 2.3 (`main.tex:398–408`) | `WeakGCellMap.quotMap`, `WeakGCellMap.continuous_quotMap` |
| Section 2 Example 2.4 (`main.tex:423–450`) | `ex1LiteralH_not_isGCellStructure`, `ex1_quotients_homeomorph_and_F_continuous`, `ex1_exists_discontinuous_and_continuous_lift` |
| Section 2 Theorem 2.5 (`main.tex:453–506`) | `continuous_weakGCellMap_of_isOpenMap_quotProj`, `continuous_weakGCellMap_of_saturated_nhds_basis`, `exists_continuous_weakGCellMap_of_hasSection` |
| Section 2 Example 2.6 (`main.tex:555–595`): topologist's sine curve | `ex26LiteralH_not_isGCellStructure`, `ex26_continuous_quotMap_no_continuous_lift` |
| Section 3 Definition 3.1 (`main.tex:648–697`): g-cell map | `Papers.arxiv_2501_14126.IsGCellMap` |
| Section 3 Lemma 3.2 (`main.tex:702–730`) | `closeCells_of_same`, `closeCells_of_closeCells_nonempty` |
| Section 3 Proposition 3.3 (`main.tex:734–788`): g-cell map induced by level maps | `gcellMapOfLevelMaps`, `isGCellMap_gcellMapOfLevelMaps` |
| Section 3 Proposition 3.4 (`main.tex:790–903`) & Corollary 3.5 (`main.tex:905–928`) | `exists_weakGCellMap`, `exists_quotMap`, `inducedThread`, `isWeakGCellMap_inducedThread_of_levelTrans` |
| Section 3 Example 3.6 (`main.tex:932–958`) | `ex36_continuous_gcellMap_discontinuous_lift` |
| Section 3 Theorem 3.7 (`main.tex:962–1008`): continuity from upper hemicontinuity | `continuous_of_upperHemicontinuous_singleton`, `continuous_inducedThread_and_quotMap` |
| Section 3 Theorem 3.8 (`main.tex:1012–1071`): g-cell lift of continuous quotient map | `quotMapLiftGCellMap`, `isGCellMap_quotMapLiftGCellMap`, `quotMapLiftGCellMap_inducedThread_quotMap_eq` |
