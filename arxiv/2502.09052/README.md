# Formalization of `arXiv:2502.09052`: *Bipartite Turán number of trees*

This directory contains a Lean 4 formalization of the compiled definitions, constructions, propositions, theorems, and comparison inequalities in Yair Caro, Balázs Patkós, and Zsolt Tuza, *"Bipartite Turán number of trees"* (`main.tex`, `arXiv:2502.09052v1`, source dated `2025-02-13`), proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2502_09052`.

## Source & Attribution

- **Title**: *Bipartite Turán number of trees*
- **Author(s)**: Yair Caro, Balázs Patkós, Zsolt Tuza
- **Copyright**: Copyright © 2025 Yair Caro, Balázs Patkós, Zsolt Tuza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.09052 (`arXiv:2502.09052v1`); arXiv math.CO (2025, 2025-02-13)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every declaration across `Papers/arxiv_2502_09052.lean` and `Papers/arxiv_2502_09052/*.lean` compiles with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only. The three Section 1.4 implications conditional on the Erdős–Sós conjecture (`main.tex:473`) take `(hES : SimpleGraph.ErdosSosConjecture)` explicitly as a `Prop` hypothesis (`PaperLib.Combinatorics.ExtremalGraphTheory.ErdosSos`), introducing zero custom axioms.
- **Canonical carriers**: Graphs and trees are formalized directly on `Mathlib` carriers (`SimpleGraph`, `completeBipartiteGraph`, `IsBipartiteWith`, `extremalNumber`, `pathGraph`, `cycleGraph`, `starGraph`) and `PaperLib` carriers (`SimpleGraph.doubleStar`, `SimpleGraph.caterpillarGraph`, `SimpleGraph.spiderGraph`, `SimpleGraph.thetaGraph`, `SimpleGraph.IsTree.isContained_of_le_minDegree`, and `SimpleGraph.ErdosSosConjecture`).
- **Source scope**: All 12 numbered propositions/theorems (Propositions 1, 3, 4, 5 and Theorems 2, 6, 7, 8, 9, 10, 11, 12), Table 1 entries, the greedy classical/bipartite tree bounds, and all unconditional and Erdős–Sós-conditional Section 1.4 comparison inequalities in the compiled body of `main.tex` (lines 128–952 up to `\end{document}`) are formalized. Section 4 (`Concluding remarks and open problems`, Problems 1–4) states open research problems and carries no proof obligations; background literature quotes (e.g. Gyárfás–Rousseau–Schelp on disconnected bipartite path Turán numbers) are context remarks rather than numbered results of the paper.
- **Statement discrepancies**: Four boundary/factor discrepancies found during formalization are documented in [Formalization Notes](#formalization-notes), each accompanied by a verified counterexample theorem and a sharply repaired positive theorem under standard Lean axioms.

## Module Overview

| Module | Source Coverage | Key Public Declarations (`Papers.arxiv_2502_09052.*`) |
| :--- | :--- | :--- |
| `Papers/arxiv_2502_09052.lean` | Root export | Re-exports all 15 leaf modules |
| `Defs.lean` | §1, §1.3, §1.4 defs | `bipartiteExtremalNumber`, `bipartiteExtremalNumberSymm`, `bipartiteConnectedExtremalNumber`, `bipartiteConnectedExtremalNumberSymm`, `bipartiteExtremalNumberFamily`, `bipartiteConnectedExtremalNumberFamily`, `BipartiteTreeClass`, `TreeOfCardGe`, `spiderStarLeaf`, `spiderLongStarLeaf`, `spiderTwoTwoOne`, `spiderEvenLeg`, `caterpillarThree`, `thetaThreeMatching`, `gammaBTree`, `gammaBCTree`, `gammaBToCTree`, `gammaB`, `gammaBC`, `gammaBToC` |
| `Constructions.lean` | §2 constructions | `circulantBipartiteGraph`, `twoCompleteBipartiteGraph`, `blockCompleteBipartiteGraph` and degree, edge-count, connectivity, and freeness API |
| `ConnectedFeasibility.lean` | Proposition 1 | `IsExcludedConnectedBipartite`, `doubleStarSpanning`, `spiderSpanning`, `exists_connected_spanning_free_iff` |
| `ClassicalComparison.lean` | Theorem 2 | `bipartiteExtremalNumberSymm_le_extremalNumber`, `two_mul_extremalNumber_le_extremalNumber_two_mul`, `bylka_idzik_tuza_bipartite_bound`, `extremalNumber_lt_bipartiteExtremalNumberSymm`, `extremalNumber_eq_bipartiteExtremalNumberSymm_two_K2_three` |
| `GeneralBounds.lean` | Propositions 3–4 | `bipartiteExtremalNumberSymm_ge_of_maxDegree`, `_ge_of_maxDegree_eq_one`, `bipartiteConnectedExtremalNumberSymm_ge_of_maxDegree`, `_ge_two_mul_sub_one` (via Prop 1), `bipartiteExtremalNumberSymm_ge_self_of_two_le_edges`, `bipartiteExtremalNumber_ge_of_smallerPart`, `bipartiteExtremalNumberSymm_ge_of_smallerPart`, `_ge_of_largerPart`, `_ge_of_card` |
| `ContainmentHelpers.lean` | §2–§3 infrastructure | Shared tree-embedding lemmas, `swapSides`, greedy minimum-degree path, and vertex-deletion lemmas |
| `SmallTrees.lean` | Proposition 5, Theorem 6(1) | `bipartiteExtremalNumberSymm_starGraph`, `bipartiteConnectedExtremalNumberSymm_starGraph`, `bipartiteExtremalNumberSymm_spiderStarLeaf`, `bipartiteConnectedExtremalNumberSymm_spiderStarLeaf`, `bipartiteExtremalNumberSymm_pathGraph_three`, `_pathGraph_four`, `not_exists_connected_spanning_pathGraph_three_free`, `_four_free`, `bipartiteExtremalNumberSymm_spiderLongStarLeaf_two_eq_iff`, `extremal_spiderLongStarLeaf_two_iso_blockCompleteBipartiteGraph` |
| `SmallTreesExt.lean` | Theorem 6(2)–(3) | `thetaThreeMatchingBipartite`, `bipartiteExtremalNumberSymm_doubleStar_two_two_of_ge_five`, `extremal_doubleStar_two_two_iso_twoCompleteBipartiteGraph`, `_three`, `_four`, `bipartiteExtremalNumberSymm_spiderTwoTwoOne_three`, `bipartiteExtremalNumberSymm_spiderTwoTwoOne` |
| `SmallTreesConnected.lean` | Theorem 7(1)–(4) | `bipartiteConnectedExtremalNumberSymm_pathGraph_five`, `_pathGraph_six`, `bipartiteConnectedExtremalNumberSymm_doubleStar_two_two_three`, `_four`, `_five`, `_of_le_five`, `_of_ge_six`, `bipartiteConnectedExtremalNumberSymm_spiderLongStarLeaf_two`, `bipartiteConnectedExtremalNumberSymm_spiderTwoTwoOne` |
| `Spiders.lean` | Theorem 8(1)–(3) | `bipartiteExtremalNumber_spiderStarLeaf`, `bipartiteExtremalNumberSymm_spiderLongStarLeaf_ge`, `_le`, `_eq_iff`, `bipartiteConnectedExtremalNumberSymm_spiderLongStarLeaf` |
| `Classes.lean` | Theorem 9(1)–(5) | `bipartiteExtremalNumber_doubleStar_of_lt_two_mul`, `extremal_doubleStar_of_lt_two_mul_iso`, `not_bipartiteConnectedExtremalNumber_doubleStar_one_one_eq`, `bipartiteConnectedExtremalNumber_doubleStar_of_lt_two_mul`, `two_mul_bipartiteExtremalNumber_doubleStar_le`, `bipartiteExtremalNumberSymm_doubleStar_eq_of_dvd`, `bipartiteExtremalNumber_spiderEvenLeg_le`, `bipartiteExtremalNumberSymm_spiderEvenLeg_eq_of_dvd`, `bipartiteExtremalNumber_caterpillarThree_le` |
| `TreesKL.lean` | Theorem 10(1)–(2) | `not_bipartiteExtremalNumberFamily_bipartiteTreeClass_two_three_eq`, `bipartiteExtremalNumberFamily_bipartiteTreeClass_one_one`, `extremal_bipartiteTreeClass_one_one_iso`, `bipartiteExtremalNumberFamily_bipartiteTreeClass_of_le_two_mul_sub_two`, `extremal_bipartiteTreeClass_of_le_two_mul_sub_two_iso`, `not_bipartiteExtremalNumberFamily_bipartiteTreeClass_two_four_eq`, `two_mul_bipartiteExtremalNumberFamily_bipartiteTreeClass_le`, `bipartiteExtremalNumberFamily_bipartiteTreeClass_symm_eq_of_dvd` |
| `Theorem11.lean` | Theorem 11 | `extremalNumber_two_mul_le_two_mul_card_sub_two_mul`, `bipartiteExtremalNumberSymm_le_two_mul_card_sub_two_mul`, `two_thirds_le_gammaBTree`, `gammaBTree_doubleStar_le_two_thirds`, `gammaB_eq_two_thirds` |
| `WorstCaseRatios.lean` | Theorem 12 | `worstCaseRoot`, `worstCaseRoot_quad`, `worstCaseBound_eq`, `worstCaseBound_gt`, `worstCaseBound_le_gammaBC`, `gammaBC_ge_207_div_1000`, `gammaBCTree_le_two_mul_gammaBToCTree`, `gammaBToC_ge_1035_div_10000` |
| `WorstCaseComparison.lean` | §1.4 comparisons (`main.tex:472–473`) | `gammaBCTree_le_gammaBTree`, `gammaBC_le_gammaB`, `gammaBC_le_two_mul_gammaBToC`, `extremalNumber_two_mul_le_of_isTree_of_erdosSos`, `gammaBCTree_le_gammaBToCTree_of_erdosSos`, `gammaBC_le_gammaBToC_of_erdosSos` |

## Formalization Notes

Four minor boundary/factor discrepancies in the source preprint are refuted on concrete witnesses and proved in sharply repaired form (details below):

1. **Theorem 2 (`main.tex:260`)**: `ex(n, F) < ex_b(n, F)` fails for disconnected `F = 2K₂` at `n = 3` (`extremalNumber_eq_bipartiteExtremalNumberSymm_two_K2_three`); repaired under `F.Connected`, `2 ≤ #F.edgeFinset`, and `1 ≤ n` (`extremalNumber_lt_bipartiteExtremalNumberSymm`).
2. **Theorem 9 (2) (`main.tex:422`)**: `ex_{b,c}(a, b, D_{s,t}) = s(a + b - 2s) - 1` fails at `s = t = 1` (`not_bipartiteConnectedExtremalNumber_doubleStar_one_one_eq`); repaired for `2 ≤ s` (`bipartiteConnectedExtremalNumber_doubleStar_of_lt_two_mul`).
3. **Theorem 10 (1) (`main.tex:441`)**: `k ≤ ℓ ≤ 2k - 1` fails at `(k, ℓ, a, b) = (2, 3, 32, 32)` (`not_bipartiteExtremalNumberFamily_bipartiteTreeClass_two_three_eq`); repaired to `k = ℓ = 1` (`= 0`) and `2 ≤ k`, `k ≤ ℓ ≤ 2k - 2` (`bipartiteExtremalNumberFamily_bipartiteTreeClass_of_le_two_mul_sub_two`).
4. **Theorem 10 (2) (`main.tex:444`)**: omits factor `1/2` in the upper bound claimed sharp at `a = b = n` (`not_bipartiteExtremalNumberFamily_bipartiteTreeClass_two_four_eq`); repaired to `2 * ex_b(a, b, 𝒯_{k,ℓ}) ≤ (ℓ - 1)(a + b)` (`two_mul_bipartiteExtremalNumberFamily_bipartiteTreeClass_le`).

All discrepancies below occur in compiled claims of Yair Caro, Balázs Patkós, and Zsolt Tuza, *"Bipartite Turán number of trees"* (`main.tex`, `arXiv:2502.09052v1`). Every counterexample and repaired theorem is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2502_09052`.

### 1. Theorem 2 (`main.tex:260–266`): Connectivity and Size Conditions for Strict Inequality

- **Compiled claim (`main.tex:260–264`)**: For any graph $F$ and any $n$, $\mathrm{ex}(n, F) < \mathrm{ex}_{\mathrm{b}}(n, F) \le \mathrm{ex}(2n, F)$, and $\mathrm{ex}_{\mathrm{b}}(n, F) \ge \left(\frac{1}{2} + \frac{1}{4n - 2}\right)\mathrm{ex}(2n, F)$.
- **Discrepancy**: The strict inequality $\mathrm{ex}(n, F) < \mathrm{ex}_{\mathrm{b}}(n, F)$ can fail when $F$ is disconnected (or has $\le 1$ edge, or when $n = 0$). Specifically, for $F = 2K_2$ and $n = 3$, any $2K_2$-free graph on $3$ vertices is either $K_3$ ($3$ edges) or a star (at most $2$ edges), so $\mathrm{ex}(3, 2K_2) = 3$; likewise any $2K_2$-free subgraph of $K_{3,3}$ is a star, so $\mathrm{ex}_{\mathrm{b}}(3, 2K_2) = 3$. In addition, the paper's proof (`main.tex:522`) uses $\mathrm{ex}(2n, F) \ge 2\,\mathrm{ex}(n, F)$, which relies on connectivity of $F$ (and the fractional formula $\frac{1}{2} + \frac{1}{4n - 2}$ requires $n \ge 1$).
- **Verified counterexample (`ClassicalComparison.lean`)**: `Papers.arxiv_2502_09052.extremalNumber_eq_bipartiteExtremalNumberSymm_two_K2_three` establishes `(pathGraph 2 ⊕g pathGraph 2).extremalNumber 3 = 3 ∧ bipartiteExtremalNumberSymm 3 (pathGraph 2 ⊕g pathGraph 2) = 3`.
- **Sharp repair (`ClassicalComparison.lean`)**:
  - `Papers.arxiv_2502_09052.two_mul_extremalNumber_le_extremalNumber_two_mul` proves `2 * F.extremalNumber n ≤ F.extremalNumber (2 * n)` under `F.Connected`.
  - `Papers.arxiv_2502_09052.bylka_idzik_tuza_bipartite_bound` proves `(2 * n - 1) * bipartiteExtremalNumberSymm n F ≥ n * F.extremalNumber (2 * n)` for all `n`.
  - `Papers.arxiv_2502_09052.extremalNumber_lt_bipartiteExtremalNumberSymm` proves `F.extremalNumber n < bipartiteExtremalNumberSymm n F` under `F.Connected`, `2 ≤ #F.edgeFinset`, and `1 ≤ n`.

### 2. Theorem 9 (2) (`main.tex:422`): Excluding $s = 1$ ($D_{1,1} \cong P_4$)

- **Compiled claim (`main.tex:422`)**: $\mathrm{ex}_{\mathrm{b,c}}(a, b, D_{s,t}) = s(a + b - 2s) - 1$ if $a, b \ge 4(s + 1)^3$ and $2s > t \ge s$.
- **Discrepancy**: When $s = 1$ (which forces $t = 1$ since $s \le t < 2s$), the double star $D_{1,1}$ is isomorphic to $P_4$. By Proposition 1 (`main.tex:253`), no connected spanning $P_4$-free subgraph of $K_{a,b}$ exists when $a, b \ge 3$. Thus at $s = t = 1$ and $a = b = 32 = 4(1 + 1)^3$, there are no feasible connected subgraphs and $\mathrm{ex}_{\mathrm{b,c}}(32, 32, D_{1,1}) = 0 \ne 61 = 1(32 + 32 - 2) - 1$.
- **Verified counterexample (`Classes.lean`)**: `Papers.arxiv_2502_09052.not_bipartiteConnectedExtremalNumber_doubleStar_one_one_eq` proves `bipartiteConnectedExtremalNumber 32 32 (doubleStar 1 1) ≠ 1 * (32 + 32 - 2 * 1) - 1`.
- **Sharp repair (`Classes.lean`)**: `Papers.arxiv_2502_09052.bipartiteConnectedExtremalNumber_doubleStar_of_lt_two_mul` proves `bipartiteConnectedExtremalNumber a b (doubleStar s t) = s * (a + b - 2 * s) - 1` under the additional sharp condition `2 ≤ s` (together with `s ≤ t`, `t < 2 * s`, `4 * (s + 1) ^ 3 ≤ a`, `4 * (s + 1) ^ 3 ≤ b`).

### 3. Theorem 10 (1) (`main.tex:441–442`): Upper Endpoint $\ell = 2k - 1$

- **Compiled claim (`main.tex:438–442`)**: Suppose $k \le \ell$ and $a \le b$. If $k \le \ell \le 2k - 1$ and $a \ge 4k^3$, then $\mathrm{ex}_{\mathrm{b}}(a, b, \mathcal{T}_{k,\ell}) = (k - 1)(a + b - 2(k - 1))$ and the unique extremal graph is $K_{k-1, a-k+1} \cup K_{k-1, b-k+1}$.
- **Discrepancy**: For $k \ge 2$ and $\ell = 2k - 1$, the double star $D_{k-1, \ell-1} = D_{k-1, 2k-2} \in \mathcal{T}_{k, \ell}$ violates the condition $t < 2s$ of Theorem 9 (1) ($2(k - 1) \le 2k - 2$), and the bound fails. Indeed, for $k = 2$, $\ell = 3 = 2k - 1$, and $a = b = 32 = 4k^3$, the block-diagonal graph $16 K_{2,2} \subseteq K_{32, 32}$ (`blockCompleteBipartiteGraph 32 2`) is $\mathcal{T}_{2,3}$-free (every $T \in \mathcal{T}_{2,3}$ is connected with larger part size $3 > 2$) and has $64$ edges, whereas $(k - 1)(a + b - 2(k - 1)) = 62$. When $k = \ell = 1$, $K_{1,1} \in \mathcal{T}_{1,1}$ forces $\mathrm{ex}_{\mathrm{b}}(a, b, \mathcal{T}_{1,1}) = 0$ for all $a, b$.
- **Verified counterexample (`TreesKL.lean`)**: `Papers.arxiv_2502_09052.not_bipartiteExtremalNumberFamily_bipartiteTreeClass_two_three_eq` proves `bipartiteExtremalNumberFamily 32 32 (Subtype.val : BipartiteTreeClass 2 3 → SimpleGraph (Fin 2 ⊕ Fin 3)) ≠ (2 - 1) * (32 + 32 - 2 * (2 - 1))`.
- **Sharp repair (`TreesKL.lean`)**:
  - For $k = \ell = 1$: `Papers.arxiv_2502_09052.bipartiteExtremalNumberFamily_bipartiteTreeClass_one_one` (`= 0`) and `Papers.arxiv_2502_09052.extremal_bipartiteTreeClass_one_one_iso` (uniquely `twoCompleteBipartiteGraph 0 a b`).
  - For $2 \le k$, $k \le \ell \le 2k - 2$, and $4k^3 \le a \le b$: `Papers.arxiv_2502_09052.bipartiteExtremalNumberFamily_bipartiteTreeClass_of_le_two_mul_sub_two` proves `ex_b(a, b, BipartiteTreeClass k l) = (k - 1) * (a + b - 2 * (k - 1))`, and `Papers.arxiv_2502_09052.extremal_bipartiteTreeClass_of_le_two_mul_sub_two_iso` proves extremal uniqueness of `twoCompleteBipartiteGraph (k - 1) a b`.

### 4. Theorem 10 (2) (`main.tex:444–445`): Omitted Factor $1/2$

- **Compiled claim (`main.tex:444–445`)**: If $2k \le \ell$, then $\mathrm{ex}_{\mathrm{b}}(a, b, \mathcal{T}_{k,\ell}) \le (\ell - 1)(a + b)$ and the inequality is sharp if $a = b = n$ and $n$ is divisible by $\ell - 1$.
- **Discrepancy**: Theorem 10 (2) is derived (`main.tex:692`) from Theorem 9 (3) and Theorem 9 (4), omitting the factor $1/2$ from Theorem 9 (3): `2 * ex_b(a, b, 𝒯_{k,ℓ}) ≤ (ℓ - 1)(a + b)`. Because of this factor of $2$, the formula $(\ell - 1)(a + b)$ is not sharp when $a = b = n$ and $(\ell - 1) \mid n$: the true value is $(\ell - 1)n = \frac{\ell - 1}{2}(n + n)$, not $2(\ell - 1)n$. For instance, at $(k, \ell, a, b) = (2, 4, 6, 6)$, $\mathrm{ex}_{\mathrm{b}}(6, 6, \mathcal{T}_{2,4}) \le 18$ (in fact $= 18$) $\ne 36 = (4 - 1)(6 + 6)$. (Note also that $k \ge 1$ is required so $\mathcal{T}_{k,\ell}$ is nonempty since every tree has at least $1$ vertex in each part once $\ell \ge 2k \ge 2$, and for $k = 0$ there are no trees on $\ge 2$ vertices with an empty part.)
- **Verified counterexample (`TreesKL.lean`)**: `Papers.arxiv_2502_09052.not_bipartiteExtremalNumberFamily_bipartiteTreeClass_two_four_eq` proves `bipartiteExtremalNumberFamily 6 6 (Subtype.val : BipartiteTreeClass 2 4 → SimpleGraph (Fin 2 ⊕ Fin 4)) ≠ (4 - 1) * (6 + 6)` (via the `≤ 18` upper bound).
- **Sharp repair (`TreesKL.lean`)**:
  - `Papers.arxiv_2502_09052.two_mul_bipartiteExtremalNumberFamily_bipartiteTreeClass_le` proves `2 * ex_b(a, b, BipartiteTreeClass k l) ≤ (l - 1) * (a + b)` for `1 ≤ k` and `2 * k ≤ l`.
  - `Papers.arxiv_2502_09052.bipartiteExtremalNumberFamily_bipartiteTreeClass_symm_eq_of_dvd` proves `ex_b(n, n, BipartiteTreeClass k l) = (l - 1) * n` when `1 ≤ k`, `2 * k ≤ l`, and `(l - 1) ∣ n`.
