# Rankwidth of Graphs with Balanced Separations: Expansion for Dense Graphs

Lean 4 (`v4.36.0`) formalization of `arXiv:2511.13528` by Emile Anand, proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

All definitions, structural lemmas, treewidth and VC-dimension bounds, and intermediate steps of
the paper's rank-tangle compression and lifting framework are formalized in
`namespace Papers.arxiv_2511_13528`:

- **Sections 1–2 (`Papers/arxiv_2511_13528/Defs.lean`, `Papers/arxiv_2511_13528/TreewidthBounds.lean`)**:
  rank decompositions and rankwidth (Definition 1.1), rank-expansion (Definition 1.2), binary
  two-set cutrank (Definition 2.1), `(α, β)`-balanced and `(1/3, 2/3)`-balanced vertex partitions
  (Definition 2.2), minimum balanced cutrank and the right-hand inequality
  `minBalCutRank (G.induce U) ≤ graphRankwidth G` of Equation (4) (Definition 2.3), rank-tangles
  of order `k` with full Oum–Seymour duality (Definition 2.4), `(s, ε)`-well-behaved separations
  (Definition 2.5), tree decompositions and treewidth with Seymour–Thomas bramble equivalence
  (Definitions 2.6–2.7), Dvořák–Norin's linear treewidth theorem `graphTreewidth G ≤ 15 * a`
  (Lemma 2.1), Gurski–Wanke's biclique-free treewidth bound (Lemma 2.2), and Corollary 2.3.
- **Section 3 (`Papers/arxiv_2511_13528/NeighborhoodVC.lean`)**: `X`-neighborhood equivalence
  classes, VC-dimension, Sauer–Shelah's polynomial bound, cutrank vs. equivalence-class bounds,
  minimal row-basis selection, and neighborhood-class invariance under row-basis compression
  (Lemma 3.1).
- **Section 4 & Theorem 1.1 (`Papers/arxiv_2511_13528/ProofApproach.lean`)**: maximal
  `(3|Y|, 1/7)`-well-behaved separation extraction (Claim 4.1), representative subgraph compression
  (Claim 4.2), `Y`-splitting balanced cuts (Lemma 4.3), Frobenius and $2 \times 2$ block-matrix /
  cutrank inequalities (Lemmas 4.4–4.7), the size bound `|X| > 18 |Y|` (Lemma 4.8), the `< 72r`
  lifted separation bounds (Lemma 4.9), the unconditional `r = 1` case of Theorem 1.1
  (`thm_main_r_eq_one`), and a concrete `r = 2` counterexample
  (`not_lifted_cutrank_lt_seventy_mul`) showing that the lifted separations in Section 4.3 can
  both attain cutrank `70r` (`< 72r` but not `< 70r`), preventing the maximality contradiction at
  `main.tex:464`; consequently, the general `r ≥ 2` case of Theorem 1.1 (`main.tex:109–112`) and
  the left-hand inequality of Equation (4) (`main.tex:117–120`) are omitted as strictly dependent
  on that refuted step.

General textbook results on Seymour–Thomas bramble–treewidth duality and rectangular grid
treewidth (`PaperLib/Combinatorics/GraphMinor/BrambleDuality.lean`), as well as $2 \times 2$
block-matrix rank inequalities, two-set cut-rank, neighborhood trace families, balanced cuts in
subcubic rank layouts, and Gurski–Wanke's theorem
(`PaperLib/Combinatorics/StructuralDecomposition/BalancedCutRank.lean`), are contributed to
`PaperLib`.

## Source & Attribution

- **Title**: *Rankwidth of Graphs with Balanced Separations: Expansion for Dense Graphs*
- **Author(s)**: Emile Anand
- **Copyright**: Copyright © 2025 Emile Anand (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.13528 (`arXiv:2511.13528`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Formalized Results

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2511_13528` |
| :--- | :--- |
| Definition 1.1 (`main.tex:94–98`) & clique/complement properties (`main.tex:91`) | `IsRankDecomposition`, `graphRankwidth`, `rankwidth_clique_eq_one`, `cutRank_and_rankwidth_compl_le_add_one` |
| Definition 1.2 (`main.tex:102–105`) | `rankExpansion` |
| Equation (4), right-hand inequality (`main.tex:117–124`) | `minBalCutRank_induce_le_rankwidth` |
| Definition 2.1 (`main.tex:142–147`) | `cutrank`, `cutrank_eq_cutRank_of_bipartition` |
| Definition 2.2 (`main.tex:150–154`) | `IsAlphaBetaBalanced`, `IsBalancedPartition`, `isBalancedPartition_iff_alphaBeta` |
| Definition 2.3 (`main.tex:86, 156–159`) | `minBalCutRank` |
| Definition 2.4 (`main.tex:163–166`) | `IsLiteralRankTangle`, `not_le_rankwidth_of_isLiteralRankTangle`, `IsRankTangle`, `le_rankwidth_of_isRankTangle`, `exists_isRankTangle_of_le_rankwidth` |
| Definition 2.5 (`main.tex:171–172`) | `IsWellBehavedSeparation`, `isWellBehavedSeparation_three_mul_one_seventh_iff` |
| Definitions 2.6–2.7 (`main.tex:181–191`) | `IsTreeDecomposition`, `graphTreewidth`, `treewidth_ge_sub_one_iff_exists_bramble` |
| Lemma 2.1 (`main.tex:193–195`) | `lemma_2_1_dvorak_norin`, `lemma_2_1_dvorak_norin_of_induce` |
| Lemma 2.2 (`main.tex:197–198`) | `lemma_2_2_dvorak_norin_rankwidth_treewidth` |
| Corollary 2.3 (`main.tex:203–204`) | `corollary_2_3_balanced_separation_minBalCutRank`, `minBalCutRank_le_of_hasBalancedVertexSeparation` |
| Definition 3.1 (`main.tex:210–217`) | `SameXNeighborhood`, `neighborTraceFamily`, `neighborEquivClassCard`, `sauer_shelah_neighbor_classes`, `cutrank_and_two_pow_bounds_neighborEquivClassCard`, `exists_minimal_subset_cutrank_eq` |
| Lemma 3.1 (`main.tex:218–224`) | `lemma_3_1_equivalence_class_vc` |
| Claim 4.1 (`main.tex:242–279`) | `claim_4_1_rank_tangle_existence`, `claim_4_1_of_bounded_minBalCutRank`, `not_claim_4_1_of_isLiteralRankTangle` |
| Claim 4.2 (`main.tex:284–291`) | `claim_4_2_findingH` |
| Lemma 4.3 (`main.tex:295–308`) | `lemma_4_3_splitting_Y` |
| Lemma 4.4 (`main.tex:312–314`) | `lemma_4_4_frobenius_rank` |
| Lemma 4.5 (`main.tex:316–322`) | `lemma_4_5_matrix_block_rank` |
| Lemma 4.6 (`main.tex:355–368`) | `lemma_4_6_cutrank_block_inequality` |
| Lemma 4.7 (`main.tex:370–399`) | `lemma_4_7_second_condition` |
| Lemma 4.8 (`main.tex:403–415`) | `lemma_4_8_card_gt_eighteen_mul` |
| Lemma 4.9 (`main.tex:420–457`) | `lemma_4_9_lifting_balanced_cuts` |
| Theorem 1.1 at `r = 1` (`main.tex:109–112`) | `thm_main_r_eq_one` |

## Refuted Key Results

- **Section 4.3 `< 70r` Lifting / Maximality Step (Lemma 4.9, `main.tex:420, 464`, `arXiv:2511.13528`)**: Refuted by `Papers.arxiv_2511_13528.not_lifted_cutrank_lt_seventy_mul` under standard Lean axioms.
  - Downstream results not formalized (depend on refuted Section 4.3 `< 70r` lifting / maximality step): Theorem 1.1 (`main.tex:109–112`, `177`, `231`) for general `r ≥ 2` and the left-hand inequality `rankwidth(G) / 72 ≤ max_{H ⊆ G} min-bal-cutrank(H)` of Equation (4) (`main.tex:117–120`). (The `r = 1` case of Theorem 1.1 is proved unconditionally in `Papers.arxiv_2511_13528.thm_main_r_eq_one`, and the right-hand inequality of Equation (4) is proved unconditionally in `Papers.arxiv_2511_13528.minBalCutRank_induce_le_rankwidth`.)

## Formalization Notes

1. **Definition 2.4 (`main.tex:163–166`, `arXiv:2511.13528`) and Claim 4.1 (`main.tex:242–279`, `arXiv:2511.13528`)**:
   Definition 2.4 cites Robertson and Seymour (`J. Combin. Theory Ser. B` **52** (1991), 153–190)
   for rank-tangles of order `k`, stating the two orientation and no-three-cover axioms while
   leaving implicit Robertson–Seymour's `< k` cutrank membership bound and co-singleton exclusion
   (`∀ v, {v}ᶜ ∉ 𝒯`, the complement-dual of singleton exclusion `{v} ∉ 𝒯*`). Without co-singleton
   exclusion, on the 4-vertex edgeless graph `(⊥ : SimpleGraph (Fin 4))` (`rankwidth = 0`), the
   family `𝒯₀ = {S | 0 ∉ S}` satisfies the literal two-axiom predicate `IsLiteralRankTangle` for
   every `k ≥ 1`, which neither witnesses `k ≤ rankwidth(G)` (`main.tex:165`) nor admits a
   `(3|Y|, 1/7)`-well-behaved separation in Claim 4.1 (`Papers.arxiv_2511_13528.not_le_rankwidth_of_isLiteralRankTangle`
   and `Papers.arxiv_2511_13528.not_claim_4_1_of_isLiteralRankTangle`). Adding Robertson–Seymour's
   standard `< k` and co-singleton conditions in `Papers.arxiv_2511_13528.IsRankTangle` also
   ensures `2 ≤ |Y_i|` at every amplification step of Claim 4.1, yielding full proofs of
   rank-tangle duality (`Papers.arxiv_2511_13528.le_rankwidth_of_isRankTangle`,
   `Papers.arxiv_2511_13528.exists_isRankTangle_of_le_rankwidth`) and Claim 4.1
   (`Papers.arxiv_2511_13528.claim_4_1_rank_tangle_existence`).
2. **Section 4.3 Lifting Threshold (Lemma 4.9, `main.tex:420–423, 461–465`, `arXiv:2511.13528`)**:
   Claim 4.1 maximizes `|X|` over small sides `X ∈ τ` satisfying `cutrank_G(X, Y) < 70r`, whereas
   Lemma 4.9 proves that the two lifted partitions `P₁ = (X ∪ (A' ∩ Y), B' ∩ Y)` and
   `P₂ = (X ∪ (B' ∩ Y), A' ∩ Y)` satisfy `cutrank_G(P_i) ≤ (70r - 1) + (r - 1) = 71r - 2 < 72r`
   (`Papers.arxiv_2511_13528.lemma_4_9_lifting_balanced_cuts`). At `main.tex:464`, the proof of
   Theorem 1.1 concludes that `P₁ ∈ τ` (`|P₁| > |X|`) or `P₂ ∈ τ` (`|P₂| > |X|`) contradicts the
   maximality of `X` from Claim 4.1, which requires at least one of `P₁` or `P₂` to have cutrank
   strictly less than `70r` (matching the source label `lemma:cutrank<r implies cutrank<70r` for Lemma 4.9).
   For `r = 2`, `Papers.arxiv_2511_13528.not_lifted_cutrank_lt_seventy_mul` constructs a finite
   simple graph `G`, a rank-tangle `τ` of order `72r = 144`, a `(3|Y|, 1/7)`-well-behaved
   separation `(X, Y)` with `X ∈ τ` and `cutrank_G(X, Y) = 139 < 70r`, a representative subset
   `X* ⊆ X`, `X** = ∅` (`2|X**| < |Y|`), and a `(1/3, 2/3)`-balanced partition `(A', B')` of
   `H' = G[Y ∪ X**]` splitting `Y` with `cutrank_{H'}(A', B') = 1 < r` such that both lifted
   partitions `P₁` and `P₂` have `cutrank_G(P_i) = 140 = 70r`. Because the general `r ≥ 2` case of
   Theorem 1.1 (`main.tex:109–112`) and the left-hand inequality of Equation (4) (`main.tex:117–120`)
   rely directly on this step, they are omitted; whether a linear bound `rankwidth(G) ≤ C · r`
   holds for all `r ≥ 2` remains open by this argument.
