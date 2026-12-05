# Stable Pairs of Hahn and Extremal Sections of Separately Continuous Functions on Products with a Scattered Multiplier

## Source & Attribution

- **Title**: *On stable pairs of Hahn and extremal sections of separately continuous functions on the products with a scattered multiplier*
- **Author(s)**: Oleksandr Maslyuchenko, Anastasiia Lianha
- **Copyright**: Copyright © 2025 Oleksandr Maslyuchenko, Anastasiia Lianha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.01261 (`arXiv:2501.01261v1`, dated 2025-01-02); arXiv math.GN (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, and counterexamples in Sections 1–8 of `arXiv:2501.01261v1` under standard Lean axioms.

## Module Map

- [`Papers/arxiv_2501_01261.lean`](Papers/arxiv_2501_01261/): top-level import module re-exporting all formalization leaves.
- [`Papers/arxiv_2501_01261/Defs.lean`](Papers/arxiv_2501_01261/Defs.lean): minimal and maximal sections ($\wedge_f$, $\vee_f$), pairs of Hahn, countable pairs of Hahn, stable pairs of Hahn, stable convergence, first stable Baire class, functionally closed subsets, and $\sigma$-continuous maps (Sections 1–2).
- [`Papers/arxiv_2501_01261/StablePairs.lean`](Papers/arxiv_2501_01261/StablePairs.lean):
  - Theorem 2.1 (`isStablePairOfHahn_of_compactSpace_countable`): extremal sections for a compact countable second factor form a stable pair of Hahn.
  - Proposition 2.2 (`exists_continuous_ereal_eq_on_of_isFunctionallyClosed`) and Corollary 2.3 (`exists_continuous_ereal_eq_on_of_perfectlyNormalSpace`): constrained continuous extension between a countable pair of Hahn on functionally closed subsets and on perfectly normal spaces.
  - Proposition (`isStablePairOfHahn_tfae`, `isStablePairOfHahn_tfae_normal`): characterizations of stable pairs of Hahn via the first stable Baire class and (on normal spaces) $\sigma$-continuity.
- [`Papers/arxiv_2501_01261/ScatteredCompactSections.lean`](Papers/arxiv_2501_01261/ScatteredCompactSections.lean):
  - Lemma 3.1 (`exists_countable_const_compl_onePoint_of_continuous`, `exists_countable_const_compl_onePoint`): Baire class one functions on the Alexandroff one-point compactification $\alpha T$ of a discrete space $T$ are constant outside a countable subset of $T$.
  - Example 3.2 (`exists_isSeparatelyContinuous_onePoint_not_baireOne`): a separately continuous function on $(\alpha T)^2$ for uncountable discrete $T$ whose extremal sections are not of Baire class one.
  - Proposition 3.3 (`isStablePairOfHahn_of_separableSpace_onePoint`): extremal sections on $X \times \alpha T$ for separable $X$ form a stable pair of Hahn.
  - Proposition 4.1 (`countable_of_isScatteredSpace_firstCountable_compact`): every first-countable scattered compact Hausdorff space is countable.
  - Theorem 4.2 (`isStablePairOfHahn_of_separableSpace_isScatteredSpace`): extremal sections on $X \times Y$ for separable $X$ and scattered compact $Y$ form a stable pair of Hahn.
  - Theorem 4.3 (`isStablePairOfHahn_of_isScatteredSpace_suslin`): extremal sections on $X \times Y$ for compact $X$ and scattered compact $Y$, when $X$ or $Y$ satisfies the countable chain condition, form a stable pair of Hahn.
- [`Papers/arxiv_2501_01261/Realization.lean`](Papers/arxiv_2501_01261/Realization.lean):
  - Lemma 5.1 (`exists_pairwise_disjoint_closure_open_seq`) and Lemma 5.2 (`exists_pairwise_disjoint_infinite_open_seq`): sequences of nonempty open sets with pairwise disjoint closures and sequences of pairwise disjoint infinite open sets in regular $T_1$ spaces.
  - Lemma 6.1 (`continuous_tsum_of_disjoint_closure_support`) and Lemma 6.2 (`exists_continuous_Icc_neg_one_one_seq`): continuity of series of functions supported on sets with pairwise disjoint closures and construction of oscillatory $[-1, 1]$-valued continuous functions on completely regular $T_1$ spaces.
  - Lemma 7.1 (`exists_isSeparatelyContinuous_support_subset_eq_min_max`): local slice realization via the Schwartz function on $A^c \times G$.
  - Theorem 8.1 (`exists_isSeparatelyContinuous_minSection_maxSection_eq`): every stable pair of Hahn $(g, h)$ on a topological space $X$ is realized as $(\wedge_f, \vee_f)$ for a separately continuous function $f : X \times Y \to \overline{\mathbb{R}}$ whenever $Y$ is an infinite completely regular $T_1$ space.

## Supporting Library Modules

- `PaperLib.Topology.EberleinCompact.Namioka`: separate continuity API, Namioka's local joint-continuity oscillation theorem, dense metrizable subspaces of Eberlein compacts, and the Schwartz function.
- `PaperLib.Topology.Semicontinuity.KatetovTong`: Katětov–Tong sandwich theorems on normal spaces and monotone/antitone continuous approximation of semicontinuous functions on perfectly normal spaces.
- `PaperLib.Topology.Compactness.ScatteredCompact`: Cantor–Bendixson derived-set characterization of scattered spaces, preservation under continuous images of compact spaces, countability of first-countable scattered compact Hausdorff spaces, and separability of Eberlein compacts satisfying the countable chain condition.
