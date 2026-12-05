# Two Dimensional Silver Dollar Game (`arXiv:2506.06307v1`)

## Formalization Notes

1. **Theorem 2 (`1D2Dcoindrop.tex`, lines 192–195, `arXiv:2506.06307v1`)**:
   - **Statement in source**: Theorem 2 asserts that in the two-dimensional Silver Dollar game with a push (Definition 1.2), the set of $\mathcal{P}$-positions is $\{(w, x, y, z) : (w - 1) \oplus (x - 1) \oplus (y - 1) \oplus (z - 1) = 0\}$.
   - **Note**: On the 1-indexed board $\{1, 2, \dots\}^2$, moving a coin to coordinate `0` drops it off the board so that players can no longer use it (Definition 1.2), leaving at most one coin on the board (an immediate 1-move win for the next player). In the configuration `(1, 1, 1, 2)`, the two coins sit on distinct board squares `(1, 1)` and `(1, 2)` and satisfy $(1 - 1) \oplus (1 - 1) \oplus (1 - 1) \oplus (2 - 1) = 1 \neq 0$, yet every legal move in `pushSilverDollarDigraph`—including moving `(1, 2)` upward to `(1, 1)` and pushing `(1, 1)` off the board to `(1, 0)`—leaves only a single coin on the board, making `(1, 1, 1, 2)` a $\mathcal{P}$-position. Consequently, `(1, 1, 2, 2)` has bitwise xor $(1 - 1) \oplus (1 - 1) \oplus (2 - 1) \oplus (2 - 1) = 0$ but admits a legal move to `(1, 1, 1, 2)` and is therefore an $\mathcal{N}$-position.
   - **Lean counterexample & amended statement** (`Papers/arxiv_2506_06307/PushGame.lean`):
     - `pushSilverDollar_isPPosition_one_one_one_two` and `pushSilverDollar_not_isPPosition_one_one_two_two` establish the counterexamples on valid two-coin board configurations, and `pushSilverDollar_theorem2_counterexample` proves the negation of the universal equivalence for `pushSilverDollarDigraph`.
     - `jumpingOnOrOverSilverDollar_isPPosition_iff` proves that the bitwise-xor characterization $(w - 1) \oplus (x - 1) \oplus (y - 1) \oplus (z - 1) = 0$ holds on two-coin board configurations (`OnBoard w x ∧ OnBoard y z`) for the variant permitting jumping on or over another coin (Definition 1.3, `jumpingOnOrOverSilverDollarDigraph`).

## Source & Attribution

- **Title**: *Two Dimensional Silver Dollar Game*
- **Author(s)**: Ryohei Miyadera, Enchong Li, Akito Tsujii
- **Copyright**: Copyright © 2025 Ryohei Miyadera, Enchong Li, Akito Tsujii (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.06307 (`arXiv:2506.06307v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 formalization covers the definitions, lemmas, and theorems of `arXiv:2506.06307v1` (`1D2Dcoindrop.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Impartial Games and Sprague–Grundy Theory (Section 1)**:
   - $\mathcal{P}$-positions, $\mathcal{N}$-positions, disjunctive game sums (`Digraph.cartSum`), move sets (`Digraph.outNeighborSet`), minimum excluded values (`Nat.mex`), Grundy functions (`Digraph.grundy`), and both parts of the Sprague–Grundy theorem (`theorem_of_sum_g_part1`, `theorem_of_sum_g_part2`).
2. **Two-Dimensional Silver Dollar Game with a Push (Subsection 1.1)**:
   - Formalizes both the push ruleset (`pushSilverDollarDigraph`) and the variant permitting jumping on or over another coin (`jumpingOnOrOverSilverDollarDigraph`).
   - As documented in `## Formalization Notes`, the literal statement of Theorem 2 (`1D2Dcoindrop.tex:192-195`) does not hold for `pushSilverDollarDigraph` on the 1-indexed board $\{1, 2, \dots\}^2$ where dropping a coin to coordinate `0` removes it from play (`pushSilverDollar_theorem2_counterexample`, via `(1, 1, 1, 2)` and `(1, 1, 2, 2)`), whereas the bitwise-xor characterization $(w - 1) \oplus (x - 1) \oplus (y - 1) \oplus (z - 1) = 0$ holds on two-coin board configurations for `jumpingOnOrOverSilverDollarDigraph` (`jumpingOnOrOverSilverDollar_isPPosition_iff`).
3. **Corner the Two Rooks (Subsection 1.3)**:
   - Formalizes *Corner the Two Rooks* (`cornerTwoRooksDigraph`), its terminal set $\mathcal{E}$ (`terminalRooks`), the characteristic sets $\mathcal{P}_1, \mathcal{N}_0, \mathcal{P}, \mathcal{N}$, and a complete Berge kernel proof of Theorem 4 (`cornerTwoRooks_isPPosition_iff`, `cornerTwoRooks_isNPosition_iff`).
4. **Two-Dimensional Silver Dollar Game without a Push & Equivalence Lemma (Subsection 1.2 & Lemma 1)**:
   - Formalizes `noPushSilverDollarDigraph`, proves that forbidding moves off the board preserves $\mathcal{P}$-positions on two-coin board configurations (`noPushSilverDollar_isPPosition_iff_noDrop`), constructs the coordinate-shift digraph isomorphism $(w, x, y, z) \mapsto (w - 1, x - 1, y - 1, z - 1)$ with *Corner the Two Rooks* (`noDropNoPushIsoCornerTwoRooks`, Lemma 1 `lemma_samemath_isPPosition_iff`), and deduces Theorem 3 (`noPushSilverDollar_isPPosition_iff`).

## Module Map

| Source section / item | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (Definition 1.1, Theorem 1) | `Papers/arxiv_2506_06307/Basic.lean` | `isPPosition_iff_char`, `isNPosition_iff_char`, `grundy_eq_mex`, `theorem_of_sum_g_part1`, `theorem_of_sum_g_part2`, `ValidTwoCoinPos`, `ValidTwoRookPos`, `shiftToRook`, `shiftFromRook`, `exists_nim_step_xor_eq_zero` |
| Subsection 1.1 (Definition 1.2, Definition 1.3, Theorem 2) | `Papers/arxiv_2506_06307/PushGame.lean` | `pushSilverDollarDigraph`, `jumpingOnOrOverSilverDollarDigraph`, `jumpingOnOrOverSilverDollar_isPPosition_iff`, `pushSilverDollar_theorem2_counterexample` |
| Subsection 1.3 (Definition 1.6, Definition 1.7, Theorem 4) | `Papers/arxiv_2506_06307/CornerTwoRooks.lean` | `cornerTwoRooksDigraph`, `terminalRooks`, `cornerTwoRooksDigraph_isSink_iff`, `rookP1Set`, `rookN0Set`, `rookPSet`, `rookNSet`, `cornerTwoRooks_isPPosition_iff`, `cornerTwoRooks_isNPosition_iff` |
| Subsection 1.2 & Lemma 1 (Definition 1.4, Definition 1.5, Theorem 3, Lemma 1) | `Papers/arxiv_2506_06307/NoPushGame.lean` | `noPushSilverDollarDigraph`, `noDropNoPushIsoCornerTwoRooks`, `lemma_samemath_isPPosition_iff`, `noPushPSet`, `noPushSilverDollar_isPPosition_iff` |
| Root export | `Papers/arxiv_2506_06307.lean` | Re-exports all four modules above |
