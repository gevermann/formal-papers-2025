# On Perrin Cordial Labeling: A New Approach in Graph Labeling Theory (`arXiv:2511.00575v1`)

Lean 4 formalization of Sarbari Mitra and Soumya Bhoumik, *On Perrin Cordial Labeling: A New Approach in Graph Labeling Theory* (`arXiv:2511.00575v1`).

All sound definitions, intermediate parity identities, lemmas, propositions, and valid theorems in `main.tex` (`arXiv:2511.00575v1`) are formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Four compiled claims in `main.tex`—**Theorem 2.4** (`main.tex:385-387`), **Corollary 2.7** (`main.tex:460-462`), **Theorem 2.12** (`main.tex:689-691`), and **Theorem 2.13** (`main.tex:733-735`)—are false as literally stated; their formal standard-Lean-axioms disproofs, standing-hypothesis witnesses, and sharp repaired characterizations are documented in `## Refuted Key Results` below and in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *On Perrin Cordial Labeling: A New Approach in Graph Labeling Theory*
- **Author(s)**: Sarbari Mitra, Soumya Bhoumik
- **Copyright**: Copyright © 2025 Sarbari Mitra, Soumya Bhoumik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.00575 (`arXiv:2511.00575v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 2.4** (`main.tex:385-387`, `arXiv:2511.00575v1`): Refuted as stated by `Papers.arxiv_2511_00575.not_theorem_2_4_iff` (witnessed by `Papers.arxiv_2511_00575.isPerrinCordial_top_51` for $K_{51}$ and `Papers.arxiv_2511_00575.exists_top_pos_witness`; sharply repaired in `Papers.arxiv_2511_00575.isPerrinCordial_top_iff`). See [Formalization Notes](#formalization-notes).
- **Corollary 2.7** (`main.tex:460-462`, `arXiv:2511.00575v1`): Refuted as stated by `Papers.arxiv_2511_00575.not_corollary_2_7` (witnessed by `Papers.arxiv_2511_00575.not_isPerrinCordial_on_starGraph_28` and `Papers.arxiv_2511_00575.not_isPerrinCordial_starGraph_28` for $S_{28}$, alongside `Papers.arxiv_2511_00575.isPerrinCordial_on_starGraph_25` for $S_{25}$ and `Papers.arxiv_2511_00575.exists_starGraph_nonvacuous`; sharply repaired in `Papers.arxiv_2511_00575.isPerrinCordial_starGraph_iff`, `Papers.arxiv_2511_00575.isPerrinCordial_starGraph_on_starGraph_iff`, and `Papers.arxiv_2511_00575.isPerrinCordial_starGraph_of_mem_repaired`). See [Formalization Notes](#formalization-notes).
- **Theorem 2.12** (`main.tex:689-691`, `arXiv:2511.00575v1`): Literal `iff` refuted under standing hypotheses $m, n \ge 1$ by `Papers.arxiv_2511_00575.not_theorem_2_12_iff` and `Papers.arxiv_2511_00575.not_bistar_theorem_2_12_iff` (witnessed by `Papers.arxiv_2511_00575.isPerrinCordial_doubleStar_6_21` and `Papers.arxiv_2511_00575.isPerrinCordial_bistar_6_21` for $B_{6,21}$ at $m + n = 27$, alongside `Papers.arxiv_2511_00575.exists_bistar_nonvacuous`; sufficiency proved in `Papers.arxiv_2511_00575.isPerrinCordial_bistar_of_mem` and `Papers.arxiv_2511_00575.isPerrinCordial_doubleStar_of_mem`, exact characterization proved in `Papers.arxiv_2511_00575.isPerrinCordial_bistar_iff` and `Papers.arxiv_2511_00575.isPerrinCordial_doubleStar_iff`). See [Formalization Notes](#formalization-notes).
- **Theorem 2.13** (`main.tex:733-735`, `arXiv:2511.00575v1`): Universal statement refuted even under positive pendant counts $m_1, m_2 \ge 1$ by `Papers.arxiv_2511_00575.not_theorem_2_13` (witnessed by `Papers.arxiv_2511_00575.not_isPerrinCordial_jellyfishGraph_7_140` for $J_{7,140}$ as well as `Papers.arxiv_2511_00575.not_isPerrinCordial_jellyfishGraph_0_39` and `Papers.arxiv_2511_00575.not_isPerrinCordial_jellyfishGraph_0_49`, alongside `Papers.arxiv_2511_00575.exists_jellyfishGraph_nonvacuous`; exact characterization and repaired sufficient bound proved in `Papers.arxiv_2511_00575.isPerrinCordial_jellyfishGraph_iff` and `Papers.arxiv_2511_00575.isPerrinCordial_jellyfishGraph_of_bound`). See [Formalization Notes](#formalization-notes).

Downstream dependent claims omitted (depend on refuted Theorem 2.4, Corollary 2.7, Theorem 2.12, Theorem 2.13): None — every subsequent theorem and corollary in `main.tex` is independent of these four refuted claims and is formalized in full.

## Mathematical Scope

All definitions, intermediate parity identities, lemmas, propositions, theorems, and corollaries in `main.tex` (`arXiv:2511.00575v1`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), stated on canonical `SimpleGraph` carriers (`SimpleGraph.IsCordialLabeling`, `SimpleGraph.IsCordial`, `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `⊤ : SimpleGraph (Fin n)`, `completeBipartiteGraph`, `SimpleGraph.starGraph`, `SimpleGraph.wheelGraph`, `SimpleGraph.friendshipGraph`, `SimpleGraph.doubleStar`, `SimpleGraph.bistar`, plus `triangularSnakeGraph` and `jellyfishGraph`).

## Module Structure & Source Correspondence

| Source Item (`main.tex`) | Lean Module | Key Declaration(s) (`namespace Papers.arxiv_2511_00575`) |
| :--- | :--- | :--- |
| Definition 1.1 (lines 167–174) | `Papers.arxiv_2511_00575.Basic` | `IsCordialLabeling`, `IsCordial`, `isCordialLabeling_iff_parityCounts`, `exists_nontrivial_cordialLabeling` |
| Definition 1.2 (lines 184–187) | `Papers.arxiv_2511_00575.Basic` | `perrin`, `perrin_three_ne_one_add_zero`, `perrin_recurrence`, `perrin_parity_add_seven` |
| Definition 1.3 (lines 189–192) | `Papers.arxiv_2511_00575.Basic` | `IsPerrinCordialLabeling`, `IsPerrinCordial`, `IsPerrinCordial.of_iso`, `exists_nontrivial_perrinCordialLabeling` |
| Section 2 parity counts (lines 203–211) | `Papers.arxiv_2511_00575.Basic` | `evenPerrinCount_eq`, `oddPerrinCount_eq`, `isPerrinCordial_iff_exists_parity` |
| Theorem 2.1: Paths $P_n$ (lines 214–216) | `Papers.arxiv_2511_00575.PathCycle` | `isPerrinCordial_pathGraph` |
| Lemma 2.2 (`lem-cycle`): $C_{2m}$ obstruction (lines 246–248) | `Papers.arxiv_2511_00575.PathCycle` | `not_isPerrinCordialLabeling_cycleGraph_two_mul_of_modEq_four`, `not_isPerrinCordial_cycleGraph_two_mul_of_modEq_four`, `exists_cycleGraph_six_edgeImbalance_modEq_four` |
| Theorem 2.3 (`cycle`): Cycles $C_n$ (lines 250–252) | `Papers.arxiv_2511_00575.PathCycle` | `isPerrinCordial_cycleGraph_iff` |
| Theorem 2.4: Complete graphs $K_n$ (lines 385–387) | `Papers.arxiv_2511_00575.CompleteBipartite` | `isPerrinCordial_top_iff`, `isPerrinCordial_top_of_mem`, `isPerrinCordial_top_51`, `not_theorem_2_4_iff`, `exists_top_pos_witness` |
| Equation (1): $K_{m,n}$ imbalance (lines 398–400) | `Papers.arxiv_2511_00575.CompleteBipartite` | `completeBipartiteGraph_edgeImbalance`, `isPerrinCordial_completeBipartiteGraph_of_even_of_le` |
| Theorem 2.5: $K_{m,n}$ ($n$ odd, $m$ even) (lines 404–406) | `Papers.arxiv_2511_00575.CompleteBipartite` | `isPerrinCordial_completeBipartiteGraph_iff_of_odd_right` |
| Theorem 2.6: $K_{m,n}$ ($m, n$ odd) (lines 425–438) | `Papers.arxiv_2511_00575.CompleteBipartite` | `isPerrinCordial_completeBipartiteGraph_of_odd_odd`, `isPerrinCordial_completeBipartiteGraph_iff_of_odd_odd` |
| Corollary 2.7: Star graphs $S_n$ (lines 460–462) | `Papers.arxiv_2511_00575.CompleteBipartite` | `isPerrinCordial_starGraph_iff`, `isPerrinCordial_starGraph_on_starGraph_iff`, `isPerrinCordial_starGraph_of_mem_repaired`, `not_corollary_2_7`, `exists_starGraph_nonvacuous`, `isPerrinCordial_starGraph_25`, `not_isPerrinCordial_starGraph_28` |
| Theorem 2.8: Wheel graphs $W_n$ (lines 467–469) | `Papers.arxiv_2511_00575.WheelFriendship` | `isPerrinCordial_wheelGraph`, `isPerrinCordial_wheelGraph_of_pos`, `isPerrinCordial_wheelGraph_all` |
| Proposition 2.9 (`Prop-odd-even`): Blade $C_3$ (lines 543–545) | `Papers.arxiv_2511_00575.WheelFriendship` | `even_parityOddEdgeCount_cycleGraph_three`, `even_oddEdgeCount_cycleGraph_three`, `even_oddEdgeCount_map_cycleGraph_three`, `even_parityOddEdgeCount_top_three` |
| Theorem 2.10: Triangular snakes $\mathrm{TS}_n$ (lines 601–607) | `Papers.arxiv_2511_00575.TriangularSnake` | `triangularSnakeGraph`, `isPerrinCordial_triangularSnakeGraph_iff` |
| Theorem 2.11: Friendship graphs $F_n$ (lines 640–646) | `Papers.arxiv_2511_00575.WheelFriendship` | `isPerrinCordial_friendshipGraph_iff` |
| Theorem 2.12: Bistar graphs $B_{m,n}$ (lines 689–691) | `Papers.arxiv_2511_00575.BistarJellyfish` | `isPerrinCordial_doubleStar_iff`, `isPerrinCordial_bistar_iff`, `isPerrinCordial_bistar_of_mem`, `doubleStar_odd_apices_iff`, `not_theorem_2_12_iff`, `not_bistar_theorem_2_12_iff`, `exists_bistar_nonvacuous`, `isPerrinCordial_bistar_6_21`, `not_isPerrinCordial_bistar_1_40` |
| Theorem 2.13: Jellyfish graphs $J_{m_1, m_2}$ (lines 733–735) | `Papers.arxiv_2511_00575.BistarJellyfish` | `jellyfishGraph`, `isPerrinCordial_jellyfishGraph_iff`, `isPerrinCordial_jellyfishGraph_of_bound`, `isPerrinCordial_jellyfishGraph_diag`, `not_theorem_2_13`, `exists_jellyfishGraph_nonvacuous`, `not_isPerrinCordial_jellyfishGraph_7_140`, `not_isPerrinCordial_jellyfishGraph_0_39`, `not_isPerrinCordial_jellyfishGraph_0_49`, `isPerrinCordial_jellyfishGraph_0_50` |

## Formalization Notes

This document records statement discrepancies identified while formalizing Sarbari Mitra and Soumya Bhoumik, *On Perrin Cordial Labeling: A New Approach in Graph Labeling Theory* (`arXiv:2511.00575v1`, `main.tex`).

### 1. Definition 1.2 (`main.tex:186`, `arXiv:2511.00575v1`): Recurrence Index Bound

- **Source statement**: Defines the reindexed Perrin sequence by $P_n = P_{n-2} + P_{n-3}$ "(for $n \ge 2$)" with initial values $P_0 = 0, P_1 = 3, P_2 = 0, P_3 = 2, P_4 = 3, P_5 = 2, P_6 = 5, \dots$.
- **Discrepancy**: For $n = 3$, the recurrence formula gives $P_1 + P_0 = 3 + 0 = 3 \neq 2 = P_3$. Thus the four values $P_0 = 0, P_1 = 3, P_2 = 0, P_3 = 2$ serve as base cases and the recurrence $P_n = P_{n-2} + P_{n-3}$ holds for all $n \ge 4$ (matching $P_4 = P_2 + P_1 = 3$, $P_5 = P_3 + P_2 = 2$, $P_6 = P_4 + P_3 = 5$, and all parity counts and figures in the paper).
- **Lean formalization**: `Papers.arxiv_2511_00575.perrin`, `Papers.arxiv_2511_00575.perrin_recurrence`, and `Papers.arxiv_2511_00575.perrin_three_ne_one_add_zero` in `Papers/arxiv_2511_00575/Basic.lean`.

### 2. Theorem 2.4 (`main.tex:385-387`, `arXiv:2511.00575v1`): Omitted Order $n = 51$ for Complete Graphs $K_n$

- **Source statement**: States that the complete graph $K_n$ is Perrin cordial if and only if $n \in \{1, 2, 3, 4, 6, 36, 49, 62, 64, 66, 79, 81, 83\}$.
- **Discrepancy**: The order $n = 51$ is omitted from the necessary and sufficient list. Writing $51 = 7 \cdot 7 + 2$, the sequence $(P_0, P_1, \dots, P_{51})$ contains $3 \cdot 7 + 2 = 23$ even Perrin numbers and $52 - 23 = 29$ odd Perrin numbers. Skipping one even Perrin number assigns $22$ even labels and $29$ odd labels to the $51$ vertices of $K_{51}$, producing
  $$\varepsilon_0 = \binom{22}{2} + \binom{29}{2} = 231 + 406 = 637, \qquad \varepsilon_1 = 22 \cdot 29 = 638,$$
  so $|\varepsilon_0 - \varepsilon_1| = 1 \le 1$.
- **Lean disproof, witness & repaired theorem**:
  - Disproof & standing-hypothesis witness: `Papers.arxiv_2511_00575.not_theorem_2_4_iff`, `Papers.arxiv_2511_00575.isPerrinCordial_top_51 : IsPerrinCordial (⊤ : SimpleGraph (Fin 51))`, and `Papers.arxiv_2511_00575.exists_top_pos_witness` in `Papers/arxiv_2511_00575/CompleteBipartite.lean`.
  - Sharp repaired theorem: `Papers.arxiv_2511_00575.isPerrinCordial_top_iff` in `Papers/arxiv_2511_00575/CompleteBipartite.lean`, proving that for $n \ge 1$, $K_n$ is Perrin cordial if and only if $n \in \{1, 2, 3, 4, 6, 36, 49, 51, 62, 64, 66, 79, 81, 83\}$.

### 3. Corollary 2.7 (`main.tex:460-462`, `arXiv:2511.00575v1`): Excluded Index $n = 28$ vs. $n = 25$ and Higher Orders for Star Graphs $S_n$

- **Source statement**: States that the star graph $S_n \cong K_{1,n}$ is Perrin cordial for all $n \in \{1, 2, \dots, 32\} \setminus \{25\}$.
- **Discrepancy**: When $n$ is even, $S_n \cong K_{n,1}$ falls under Theorem 2.5 ($n_{2.5} = 1$ odd, $m_{2.5} = n$ even), which excludes $n = 6(1) + 22 = 28$ (since $29 = 7 \cdot 4 + 1$ provides at most $13$ even Perrin numbers in $(P_0, \dots, P_{29})$, whereas $28 / 2 = 14$ even labels are required). Conversely, for $n = 25$ ($n$ odd), $S_{25} \cong K_{1,25}$ falls under Theorem 2.6 with $1 + 25 = 26 \equiv 5 \pmod 7 \le 40$, so $S_{25}$ admits a Perrin cordial labeling. Moreover, Theorem 2.6 shows that $S_n$ is also Perrin cordial for the odd orders $n \in \{33, 37, 39\}$ (and no larger $n$). Thus for $n \ge 1$, $S_n$ is Perrin cordial if and only if $n \in (\{1, 2, \dots, 33\} \setminus \{28\}) \cup \{37, 39\}$.
- **Lean disproof, witness & repaired theorems**:
  - Disproof, counterexample & witnesses: `Papers.arxiv_2511_00575.not_corollary_2_7`, `Papers.arxiv_2511_00575.not_isPerrinCordial_starGraph_28`, `Papers.arxiv_2511_00575.not_isPerrinCordial_on_starGraph_28`, `Papers.arxiv_2511_00575.isPerrinCordial_starGraph_25`, `Papers.arxiv_2511_00575.isPerrinCordial_on_starGraph_25`, and `Papers.arxiv_2511_00575.exists_starGraph_nonvacuous` in `Papers/arxiv_2511_00575/CompleteBipartite.lean`.
  - Repaired Corollary 2.7 & exact iff characterization: `Papers.arxiv_2511_00575.isPerrinCordial_starGraph_of_mem_repaired`, `Papers.arxiv_2511_00575.isPerrinCordial_starGraph_on_starGraph_of_mem_repaired`, `Papers.arxiv_2511_00575.isPerrinCordial_starGraph_iff`, and `Papers.arxiv_2511_00575.isPerrinCordial_starGraph_on_starGraph_iff` in `Papers/arxiv_2511_00575/CompleteBipartite.lean`.

### 4. Theorem 2.12 (`main.tex:689-694`, `arXiv:2511.00575v1`): Exact Characterization vs. Odd-Apices Restriction for Bistar Graphs $B_{m,n}$

- **Source statement**: States that the bistar graph $B_{m,n}$ ($m, n \ge 1$) admits a Perrin cordial labeling if and only if $1 < m + n \le 26$ or $m + n \in \{28, 29, 30, 32, 36\}$.
- **Discrepancy**: The sufficiency ("if") direction holds unconditionally, and under the proof's restriction that both apex vertices $u, v$ receive odd Perrin numbers (`doubleStar_odd_apices_iff`), the edge imbalance is $(m + n) - 2(p_1 + p_2) + 1$ (which is cordial for $1 < m + n \le 26$ with $m + n \ne 3$, and for $m + n \in \{28, 29, 30, 31, 32, 36, 38\}$). However, when one apex receives an even Perrin number and the other receives an odd Perrin number, the edge imbalance becomes $2(p_1 - p_2) + n - m - 1$, allowing any $m, n$ satisfying $|n - m| \le 2 \cdot \mathrm{evenPerrinCount}(m + n + 2)$ (such as $m = 6, n = 21$ with $m + n = 27$, while failing for $m = 1, n = 40$ where $40 - 1 = 39 > 2 \cdot 19 = 38$).
- **Lean disproof, witnesses & exact iff theorem**:
  - Disproofs & witnesses: `Papers.arxiv_2511_00575.not_theorem_2_12_iff`, `Papers.arxiv_2511_00575.not_bistar_theorem_2_12_iff`, `Papers.arxiv_2511_00575.exists_bistar_nonvacuous`, `Papers.arxiv_2511_00575.isPerrinCordial_doubleStar_6_21`, `Papers.arxiv_2511_00575.isPerrinCordial_bistar_6_21`, `Papers.arxiv_2511_00575.not_isPerrinCordial_doubleStar_1_40`, and `Papers.arxiv_2511_00575.not_isPerrinCordial_bistar_1_40` in `Papers/arxiv_2511_00575/BistarJellyfish.lean`.
  - Exact characterization, sufficiency, & odd-apices characterization: `Papers.arxiv_2511_00575.isPerrinCordial_doubleStar_iff`, `Papers.arxiv_2511_00575.isPerrinCordial_bistar_iff`, `Papers.arxiv_2511_00575.isPerrinCordial_doubleStar_of_mem`, `Papers.arxiv_2511_00575.isPerrinCordial_bistar_of_mem`, and `Papers.arxiv_2511_00575.doubleStar_odd_apices_iff` in `Papers/arxiv_2511_00575/BistarJellyfish.lean`.

### 5. Theorem 2.13 (`main.tex:733-757`, `arXiv:2511.00575v1`): Unbalanced Jellyfish Graphs $J_{m_1, m_2}$

- **Source statement**: States that all jellyfish graphs $J_{m_1, m_2}$ are Perrin cordial.
- **Discrepancy**: In the proof for $m_i = 7p_i$, solving $13 p_2 - p_1 - 4 k_2 \pm 1 \in \{-1, 0, 1\}$ with $k_1 + k_2 = 3(p_1 + p_2)$ yields $k_1 \approx \frac{13 p_1 - p_2}{4}$ and $k_2 \approx \frac{13 p_2 - p_1}{4}$, which violates $0 \le k_1 \le m_1$ or $0 \le k_2 \le m_2$ whenever one pendant star is much larger than the other. In fact, $J_{m_1, m_2}$ is Perrin cordial if and only if $|m_2 - m_1| \le 2 \cdot \mathrm{evenPerrinCount}(m_1 + m_2 + 4)$ (which holds unconditionally whenever $m_2 \le 13 m_1 + 38$ and $m_1 \le 13 m_2 + 38$, as well as on boundary residue cases such as $J_{0, 50}$, but fails on $J_{0, 39}$, $J_{0, 49}$, and the positive-pendant graph $J_{7, 140}$ where $|\varepsilon_0 - \varepsilon_1| \ge 2$). Also `main.tex` line 751 writes the second scheme's imbalance as $13p_2 - p_1 - 4k_2 + 3$ instead of $13p_2 - p_1 - 4k_2 + 1$.
- **Lean disproof, counterexamples & exact iff theorem**:
  - Disproof, counterexamples & witnesses: `Papers.arxiv_2511_00575.not_theorem_2_13`, `Papers.arxiv_2511_00575.exists_jellyfishGraph_nonvacuous`, `Papers.arxiv_2511_00575.not_isPerrinCordial_jellyfishGraph_7_140`, `Papers.arxiv_2511_00575.not_isPerrinCordial_jellyfishGraph_0_39`, `Papers.arxiv_2511_00575.not_isPerrinCordial_jellyfishGraph_0_49`, and `Papers.arxiv_2511_00575.isPerrinCordial_jellyfishGraph_0_50` in `Papers/arxiv_2511_00575/BistarJellyfish.lean`.
  - Exact iff & sufficient-bound theorems: `Papers.arxiv_2511_00575.isPerrinCordial_jellyfishGraph_iff`, `Papers.arxiv_2511_00575.isPerrinCordial_jellyfishGraph_of_bound`, and `Papers.arxiv_2511_00575.isPerrinCordial_jellyfishGraph_diag` in `Papers/arxiv_2511_00575/BistarJellyfish.lean`.
