# Weighted Partition Vertex and Edge Cover (`arXiv:2508.13055`)

Lean 4 (`v4.36.0`) formalization of:

> **Rajni Dabas, Samir Khuller, Emilie Rivkin**, *Weighted Partition Vertex and Edge Cover*, `arXiv:2508.13055v1` (2025).

## Source & Attribution

- **Title**: *Weighted Partition Vertex and Edge Cover*
- **Author(s)**: Rajni Dabas, Samir Khuller, Emilie Rivkin
- **Copyright**: Copyright © 2025 Rajni Dabas, Samir Khuller, Emilie Rivkin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.13055v1 (`arXiv:2508.13055v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes every compiled definition, lemma, and sound theorem of `main.tex` (`arXiv:2508.13055v1`) on canonical `Mathlib` and `CslibFrontier` carriers, and formally refutes Theorem 3 (`thm:VC2`, `main.tex:158-165`), which is false as stated. Because Theorem 3 is refuted rather than proved, this package does not claim all theorems in the paper hold; every sound claim in Sections 1, 2, 4, and 5 is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and Section 3 is accompanied by formal counterexamples plus the valid repaired threshold-rounding bounds.

### Modules

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2508_13055.Defs` | Core `SimpleGraph` definitions for WPP-VC (`WPPVCInstance`), W-PEC (`WPECInstance`), WBM (`WBMInstance`), and WP-PEC (`WPPECInstance`), matching bridge (`isMatchingEdgeSet_iff_exists_subgraph`), and LP optimum existence (`exists_optimal_lp`). |
| `Papers.arxiv_2508_13055.VertexCoverApprox` | Section 2 guessing-and-LP-rounding `2`-approximation for WPP-VC (`theorem_VC1`, Lemma 7 `lemma_phi`, Lemma 8 `lemma_sparse_opt`, Lemma 9 fractionality bound `card_fractional_le_of_extremePoint` and `exists_optimal_sparseLP_card_fractional_le`, `theorem_VC1_guess_count`, `strict_modifiedWeight_infeasible_equal_weights`, `wppvc_two_approx_nonvacuity`). |
| `Papers.arxiv_2508_13055.BiCriteriaRefutation` | Section 3 analysis: valid threshold-rounding cost and repaired coverage bounds (`thresholdRound_weight_le`, `thresholdRound_coveredProfit_ge`, `thresholdRound_full_cover_approx`), and formal Case-2 refutations of Theorem 3 (`theorem_VC2_refutation_connected`, `theorem_VC2_refutation`, `theorem_VC2_threshold_rounding_refutation`, `theorem_VC2_standing_nonvacuity`). |
| `Papers.arxiv_2508_13055.EdgeCoverReduction` | Section 4 reduction from W-PEC to WBM (`wpecToWBM`, `wbmToWPEC`, Lemma 11 `lemma_PEC_WBM`) and the unified bipartite-extended weight identity (`extended_weight_eq`). |
| `Papers.arxiv_2508_13055.EdgeCover` | Section 4 reductions from WBM to maximum-weight matching (Lemma 13 `lemma_feasibility`, Lemma 14 `lemma_optimality`, Lemma 12 `lemma_min_max`) and sparse contracted `f`-factors (`wbm_contracted_fFactor_equiv`), establishing Theorem 5 (`theorem_EC`), plus the Figure 1 witness (`wpec_nonvacuity`). |
| `Papers.arxiv_2508_13055.WPPEC` | Section 5 NP-completeness of WP-PEC (Theorem 6): abstract reduction (Lemmas 16–17 `lemma_knapsack_to_wppec_forward`, `lemma_knapsack_to_wppec_backward`), binary-encoded problem & exact 1:1 bridge (`mem_WPPEC_iff_abstract`), `NP` membership (`WPPEC.mem_NP`, `WPPECTwoGroup.mem_NP`), polynomial-time reduction from `Cslib.Complexity.Knapsack` (`theorem_npc_wp_pec_two_group`, `theorem_npc_wp_pec`), and YES/NO witnesses (`wppec_nonvacuity`). |
| `Papers.arxiv_2508_13055` | Root umbrella module re-exporting all six submodules. |

## Refuted Key Results

- **Theorem 3 (`thm:VC2`, `main.tex:158-165`, `arXiv:2508.13055v1`)**: Refuted by `Papers.arxiv_2508_13055.theorem_VC2_refutation_connected`, `Papers.arxiv_2508_13055.theorem_VC2_refutation`, and `Papers.arxiv_2508_13055.theorem_VC2_threshold_rounding_refutation` (with standing-hypothesis witness `Papers.arxiv_2508_13055.theorem_VC2_standing_nonvacuity`). The paper claims that for every `ε ∈ (0, 1/2)`, there exists a bicriteria approximation algorithm for Weighted Prize-Collecting Partition Vertex Cover returning a vertex subset `V_r ⊆ V` of weight at most `(1/ε) · OPT_LP` that covers at least `(1 - 2ε) · ρ_g` profit in every group `g`. Under all standing hypotheses, for every `ε ∈ (0, 1/2)` the connected unweighted star `K_{1, d}` (`d = ⌊1/ε⌋ + 1 ≥ 2`, `w ≡ 1`, `p ≡ 1`, `ω = 1`, `ρ_0 = 1`) has `OPT_LP = 1/d < ε` and admits **no** vertex subset `S ⊆ V` satisfying both `w(S) ≤ (1/ε) · OPT_LP` and `coveredProfit(S, 0) ≥ (1 - 2ε) · ρ_0` (extended to arbitrary `ω ≥ 1` on `multiStarInstance ω d`, and even on zero-integrality-gap disjoint-edge instances `matchingInstance k` Section 3's threshold rounding outputs `∅` when `k > 1/(2ε)`).

Downstream results not formalized (depend on refuted Theorem 3): None (Theorem 3 is standalone).

## Formalization Notes

1. **Theorem 3 (`thm:VC2`, `main.tex:158-165`, Section 3 `main.tex:360-396`, `arXiv:2508.13055v1`)**:
   In the proof of Theorem 3 (`main.tex:387`), the inequality `∑_{e ∈ C_g \ C'_g} p(e) < ∑_{e ∈ C_g \ C'_g} p(e) · x*_e / (2ε)` uses `x*_e < 2ε` in the reversed direction (`x*_e / (2ε) < 1`, not `≥ 1`), and bounds the uncovered profit relative to the fractional edge sum rather than the total group profit `p(E_g)`. Beyond the proof step, the theorem statement itself cannot hold for any algorithm comparing against `OPT_LP`: on an unweighted star `K_{1, d}` with unit edge profits and `ρ_0 = 1`, the LP assigns `1/d` to the center vertex (cost `OPT_LP = 1/d`) and covers `1/d` of each of the `d` edges (total fractional profit `1`), whereas every nonempty integral vertex subset has cost at least `1 > (1/ε) · (1/d)` once `d > 1/ε`. The formalization commits the disproof theorems `Papers.arxiv_2508_13055.theorem_VC2_refutation_connected`, `Papers.arxiv_2508_13055.theorem_VC2_refutation`, and `Papers.arxiv_2508_13055.theorem_VC2_threshold_rounding_refutation` (with standing-hypothesis witness `Papers.arxiv_2508_13055.theorem_VC2_standing_nonvacuity`), together with the valid repaired threshold-rounding bounds (`Papers.arxiv_2508_13055.thresholdRound_weight_le`, `Papers.arxiv_2508_13055.thresholdRound_coveredProfit_ge`, and `Papers.arxiv_2508_13055.thresholdRound_full_cover_approx`, which recovers `(1 - 2ε) · ρ_g` in the full-cover case `ρ_g = totalGroupProfit g`).
2. **Modified Weight Tie-Breaking in Section 2 (`main.tex:223`, `arXiv:2508.13055v1`)**:
   At `main.tex:223`, the modified weight `w'(v)` assigns `w(v)` only when `w(v) < w(v'_1)` (strict inequality) and `∞` otherwise. On equal-weight instances (for example, unweighted graphs with `w ≡ 1`) whenever an optimal cover satisfies `|S*| > ω`, every vertex outside the guessed set `V_ω` receives weight `∞`, rendering the modified instance infeasible and invalidating `OPT' + w(V_ω) = OPT` (`main.tex:236`). This is witnessed formally by `Papers.arxiv_2508_13055.strict_modifiedWeight_infeasible_equal_weights`. Using the non-strict condition `w(v) ≤ w(v'_1)` (which matches the paper's own ordering convention in Section 2.1, `main.tex:347`) repairs the modified instance cleanly, and all subsequent claims of Section 2 and Theorem 2 (`Papers.arxiv_2508_13055.theorem_VC1`) are proved unconditionally.
3. **Algorithmic Primitives & Running-Time Scope**:
   - For Theorem 2 (`thm:VC1`, Section 2), we formalize the complete combinatorial and polyhedral analysis (optimal LP existence via `CslibFrontier`'s `Matrix.exists_isGreatest_of_bddAbove`, Lemma 9 extreme-point sparsity `|V_F| ≤ ω`, `2`-approximation guarantee `theorem_VC1`, and the `C(n, ω) ≤ n^ω` and `∑_{k ≤ ω} C(n, k) ≤ (n + 1)^ω` guess-count bounds via `Cslib.sum_range_choose_le_add_one_pow`), treating polynomial-time LP solving as a standard algorithmic primitive.
   - For Theorem 5 (`thm:EC`, Section 4), we formalize the complete exact reductions `W-PEC → WBM` (Lemma 11, `lemma_PEC_WBM`), `WBM → Maximum-Weight Matching` (Lemmas 12–14, `lemma_min_max`, `lemma_feasibility`, `lemma_optimality`), and `W-PEC → Contracted f-Factor` (`theorem_EC`), together with all vertex, edge, and total degree-capacity bounds (`2n + ω + 1` vertices, `≤ m + 3n` edges, `∑ b(x) ≤ 4n`) underlying the `O(mn + n^2 log n)` time bound via Gabow's `f`-factor algorithm.
   - For Theorem 6 (`thm:npc-wp-pec`, Section 5), we formalize both the abstract `SimpleGraph` + `ℝ` reduction (Lemmas 16–17) and genuine multi-tape Turing-machine `NP`-completeness (`Cslib.Complexity.NPComplete`) for both `ω = 2` (`theorem_npc_wp_pec_two_group`) and general `ω` (`theorem_npc_wp_pec`), together with the exact 1:1 bridge `mem_WPPEC_iff_abstract` to `WPPECInstance.IsFeasibleWPPEC`.

## Source-to-Lean Fidelity Table

| Paper Item | Source Location | Lean Declaration | Module | Carrier / Formulation | Status | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| Definition 1 (WPP-VC) | `main.tex:136-143` | `WPPVCInstance`, `WPPVCInstance.IsFeasibleCover`, `WPPVCInstance.IsLPFeasible` | `Defs.lean` | `SimpleGraph V`, `ℝ`, `Fin ω` | Proved / Defined | Includes LP relaxation & `exists_optimal_lp` |
| Theorem 2 (`thm:VC1`) | `main.tex:151-154` | `theorem_VC1`, `theorem_VC1_guess_count` | `VertexCoverApprox.lean` | `WPPVCInstance V ω` | Proved | Unconditional `2`-approx + `≤ n^ω` guess bound; repaired `≤` at `main.tex:223` |
| Theorem 3 (`thm:VC2`) | `main.tex:158-165` | `theorem_VC2_refutation_connected`, `theorem_VC2_refutation`, `theorem_VC2_threshold_rounding_refutation` | `BiCriteriaRefutation.lean` | `WPPVCInstance`, `starInstance`, `multiStarInstance`, `matchingInstance` | Refuted (Case 2) | False for all `ε ∈ (0, 1/2)`; repaired bounds also proved |
| Definition 4 (W-PEC) | `main.tex:171-173` | `WPECInstance`, `WPECInstance.IsFeasibleEdgeCover`, `WPECInstance.IsOptimalEdgeCover` | `Defs.lean` | `SimpleGraph V`, `ℝ`, `Fin ω` | Proved / Defined | `exists_optimal_edgeCover` proved |
| Theorem 5 (`thm:EC`) | `main.tex:179-182` | `theorem_EC`, `wbm_contracted_fFactor_equiv` | `EdgeCover.lean` | `WPECInstance V ω`, `IsUpperDegreeSubgraph` | Proved | Exact reduction to `f`-factor (`2n + ω + 1` verts, `≤ m + 3n` edges, `∑ b ≤ 4n`) |
| Theorem 6 (`thm:npc-wp-pec`) | `main.tex:187-190, 653` | `theorem_npc_wp_pec_two_group`, `theorem_npc_wp_pec` | `WPPEC.lean` | `Cslib.Complexity.NPComplete encWPPEC` | Proved | Genuine multi-tape TM `NPComplete` (for `ω = 2` and general `ω`) + bridge `mem_WPPEC_iff_abstract` |
| Lemma 7 (`lem:phi`) | `main.tex:242-250` | `lemma_phi` | `VertexCoverApprox.lean` | `WPPVCInstance V ω`, `modifiedWeight` | Proved | Constructive `φ : E → V` with `2`-factor LP value preservation |
| Lemma 8 (`lem:sparse-opt`) | `main.tex:293-295` | `lemma_sparse_opt` | `VertexCoverApprox.lean` | `IsSparseLPFeasible`, `sparseLPCost` | Proved | `opt_sparse ≤ optModifiedLP` |
| Lemma 9 (Fractionality) | `main.tex:311-313` | `card_fractional_le_of_extremePoint`, `exists_optimal_sparseLP_card_fractional_le` | `VertexCoverApprox.lean` | `sparseLPPolytope`, `extremePoints ℝ` | Proved | Both extreme-point characterization and existence of optimal sparse LP with `|V_F| ≤ ω` |
| Definition 10 (WBM) | `main.tex:402-404` | `WBMInstance`, `IsMatchingEdgeSet`, `WBMInstance.IsFeasibleWBM` | `Defs.lean` | `SimpleGraph V`, `ℝ`, `Fin ω` | Proved / Defined | Bridged to `SimpleGraph.Subgraph.IsMatching` |
| Lemma 11 (`lem:PEC-WBM`) | `main.tex:408-411` | `lemma_PEC_WBM`, `wpecToWBM_card_edges_le` | `EdgeCoverReduction.lean` | `WPECInstance V ω → WBMInstance (V ⊕ V) (ω + 1)` | Proved | Exact reduction on `2n` vertices, `≤ m + n` edges |
| Lemma 12 (`lem:min-max`) | `main.tex:505-507` | `lemma_min_max`, `wbmRedGraph_size_bounds` | `EdgeCover.lean` | `WBMInstance V ω → SimpleGraph (WBMRedVert inst)` | Proved | Exact reduction to max-weight matching (`≤ 2n` verts, `≤ m + n^2` edges) |
| Lemma 13 (`lem:feasibility`) | `main.tex:509-520` | `lemma_feasibility` | `EdgeCover.lean` | `wbmRedGraph`, `IsMaxWeightMatchingH` | Proved | Exact feasibility threshold `> (n - 1)M` with `∀ g, r_g ≤ |S_g|` guard |
| Lemma 14 (`lem:optimality`) | `main.tex:523-546` | `lemma_optimality` | `EdgeCover.lean` | `wbmRedGraph`, `IsMaxWeightMatchingH` | Proved | Exact optimal weight recovery `restrictToG inst.G M_H` |
| Definition 15 (WP-PEC) | `main.tex:592-597` | `WPPECInstance`, `WPPECInstance.IsFeasibleWPPEC`, `WPPECProblemInstance`, `WPPEC` | `Defs.lean`, `WPPEC.lean` | `SimpleGraph V`, `ℝ`, `encWPPEC` | Proved / Defined | Abstract and binary-encoded forms bridged 1:1 by `mem_WPPEC_iff_abstract` |
| Lemma 16 (Forward) | `main.tex:619-633` | `lemma_knapsack_to_wppec_forward` | `WPPEC.lean` | `KnapsackRealInstance N → WPPECInstance (Fin N ⊕ Fin N) 2` | Proved | Forward direction of Knapsack → 2-group WP-PEC reduction |
| Lemma 17 (Backward) | `main.tex:635-651` | `lemma_knapsack_to_wppec_backward` | `WPPEC.lean` | `KnapsackRealInstance N`, `knapsackToWPPECAbstract` | Proved | Backward direction of Knapsack → 2-group WP-PEC reduction |

## Upstream Declarations Reused

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.Subgraph.IsMatching`, `SimpleGraph.fromRel`, `Sym2`, `Finset`, `extremePoints`, `Module.finrank_pi`, `Nat.choose_le_pow`.
- **`CslibFrontier`**:
  - `Matrix.exists_isGreatest_of_bddAbove` (`CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`) for LP optimum existence in `Defs.lean` and `VertexCoverApprox.lean`.
  - `Cslib.sum_range_choose_le_add_one_pow` (`CslibFrontier.Foundations.Data.Nat.Choose.Sum`) for guess-count bounds in `VertexCoverApprox.lean`.
  - `Cslib.Complexity.Knapsack`, `Cslib.Complexity.KnapsackInstance`, `Cslib.Complexity.Knapsack_npComplete`, `Cslib.Complexity.NPComplete`, `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.mem_NP_of_subMultisetWitness`, `Turing.MultiTapeTM.ComputableInPolyTime`, and `enc_structure` (`CslibFrontier.Computability.*`) for multi-tape Turing-machine NP-completeness in `WPPEC.lean`.
