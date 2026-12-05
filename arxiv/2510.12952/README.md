# Efficiency of Constant Log Utility Market Makers

Lean 4 formalization of *Efficiency of Constant Log Utility Market Makers* (`arXiv:2510.12952v1`) by Maneesha Papireddygari, Xintong Wang, Bo Waggoner, and David M. Pennock.

All sound mathematical results from the paper's Background, Section 2 (`#P`-hardness for CLUM and general symmetric CUMMs), Section 3 (randomized multiplicative approximation of the CLUM cost function `C(q)`), Section 4 (`Ω(N)` exact-pricing query lower bound and `O(log k)` AVL interval-market oracle), and Appendix A (Lemma 5 and the sharp repair of Lemma 7) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Three compiled claims in Appendix A (Lemma 4, Lemma 6, and Theorem 2 for the WISH algorithm) are refuted on CLUM-realizable instances by explicit counterexample theorems documented in [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes).

All declarations live in `namespace Papers.arxiv_2510_12952` and are re-exported by `Papers/arxiv_2510_12952.lean`.

## Source & Attribution

- **Title**: *Efficiency of Constant Log Utility Market Makers*
- **Author(s)**: Maneesha Papireddygari, Xintong Wang, Bo Waggoner, David M. Pennock
- **Copyright**: Copyright (c) 2025 the author(s) (`arXiv:2510.12952v1` preprint; the AAMAS 2026 LaTeX template in the source archive lists copyright year 2026)
- **Source**: https://arxiv.org/abs/2510.12952v1 (`arXiv:2510.12952v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Three compiled claims in Appendix A (`arXiv:2510.12952v1`) are false on CLUM-realizable instances under all standing and local hypotheses of the paper, and are formally disproved under standard Lean axioms:

- **Lemma 4** (`main.tex:1101`, `arXiv:2510.12952v1`): disproved by `Papers.arxiv_2510_12952.not_lemma_unequal_limits_negS` (under both filtered `k`-MAP and constrained MAP definitions of `M_i'`, on an `n = 4` CLUM-realizable market where `M_0' ≤ 1 < 100 = b_2`).
- **Lemma 6** (`main.tex:1167`, `arXiv:2510.12952v1`): disproved by `Papers.arxiv_2510_12952.not_lemma_unequal_limits_S` (under both filtered `k`-MAP and constrained MAP definitions of `M_i`, on an `n = 4` CLUM-realizable market where `M_0 ≤ 1 < 100 = b_1`).
- **Theorem 2 (WISH 64-approximation)** (`main.tex:1180`, `arXiv:2510.12952v1`): disproved by `Papers.arxiv_2510_12952.not_wish_sixtyfour_approx` on a CLUM-realizable `n = 7` market with `k = 12`, `δ = 1/2`, `α = 762 / 1000000`, where the probability of outputting a 64-approximation of `p_S` is strictly less than `1 / 4 < 1 / 2` (refuting both `≥ δ` and `≥ 1 - δ`).
Standing-hypothesis non-vacuity is witnessed by `Papers.arxiv_2510_12952.wish_standing_hypotheses_inhabited`.

Downstream results not formalized (depend on refuted claims): None (all three refuted Appendix A claims are directly disproved, and no further compiled results depend on them).

## Module Overview

| Module | Paper Section | Key Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2510_12952/CLUM.lean` | §1.1 Background, §3 Proposition 3 | CLUM & CUMM cost existence/uniqueness, worst-case loss, convexity, price derivative `∂C/∂q_j = p_j`, cost bounds |
| `Papers/arxiv_2510_12952/Complexity.lean` | §2, §2.3 | Lemma 1, Proposition 1, Algorithm 1 `#P`-hardness of CLUM pricing, general CUMM `#P`-hardness (Proposition 2) |
| `Papers/arxiv_2510_12952/Approximation.lean` | §3 | Algorithms 2 & 3, Lemma 2, Lemma 3, Theorem 1 |
| `Papers/arxiv_2510_12952/IntervalTree.lean` | §4.3 (Algorithm 4 & supporting functions) | Augmented AVL interval tree with lazy range updates, splitting, merging, and visit bounds |
| `Papers/arxiv_2510_12952/IntervalMarket.lean` | §4.1–4.3 | `Ω(N)` exact-pricing query lower bound (Proposition 4) and end-to-end `O(log k)` (`k ≤ 2U + 1`) AVL oracle theorem |
| `Papers/arxiv_2510_12952/WishAppendix.lean` | Appendix A | Lemma 5, counterexample + sharp repair of Lemma 7, refutations of Lemma 4, Lemma 6, and Theorem 2 |

## Statement Correspondence

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2510_12952.*`) | Status |
| :--- | :--- | :--- |
| Background Equation (1) (`main.tex:326`) | `existsUnique_clumCost`, `clumCost`, `clumCost_worst_case_loss`, `clumCost_convex` | Formalized |
| Instantaneous & security prices (`main.tex:331–341`) | `clumPrice`, `clumSecurityPrice`, `hasDerivAt_clumCost_update`, `clumPrice_ne_neg_deriv` | Formalized (sign noted) |
| Algorithm 1 & Proposition 1 (`main.tex:381, 402`) | `modelCount_eq_floor_inv_clumPrice`, `countingTuringReducible_SharpTwoSAT_clum`, `countingTuringReducible_SharpSAT_clum`, `clumIndicatorInvPriceFloor_countingTuringHard` | Formalized |
| Lemma 1 (`main.tex:439`) | `clumCost_sub_mul_lt`, `clumCost_sub_mul_lt_of_twoClauseDistinct` | Formalized |
| §2.3 Proposition 2 (`main.tex:456`) | `existsUnique_cummCost`, `cummCost_sub_mul_lt`, `modelCount_eq_floor_inv_cummPrice`, `cummIndicatorInvPriceFloor_countingTuringHard`, `cumm_general_hypotheses_inhabited` | Formalized |
| Proposition 3 (`main.tex:549`) | `clumCost_bounds` | Formalized |
| Algorithm 2 & Algorithm 3 (`main.tex:574, 599`) | `approxU2`, `costApproxStep`, `costApproxLoop`, `costApprox` | Formalized |
| Lemma 2 (`main.tex:614`) | `costApprox_terminates_in_T_rounds`, `costApproxLoop_stationary` | Formalized |
| Lemma 3 (`main.tex:637`) | `approxU2_abs_gt_le`, `costApprox_accurate_and_contains_cost` | Formalized |
| Theorem 1 (`main.tex:668`) | `costApprox_multiplicative_approx` | Formalized |
| §4.2 Proposition 4 (`main.tex:741`) | `intervalPrice_query_complexity_ge_N`, `intervalPrice_all_outcomes_eq_one`, `readAllAlgorithm_spec` | Formalized (proof note) |
| §4.3 AVL Interval-Market Oracle (`main.tex:779–925`) | `IntervalTree.init`, `IntervalTree.intervalPurchase`, `IntervalTree.intervalPurchase_spec`, `IntervalTree.height_le_two_mul_log`, `IntervalTree.applyPurchases`, `IntervalTree.applyPurchases_spec` | Formalized |
| Appendix A Lemma 4 (`main.tex:1101`) | `not_lemma_unequal_limits_negS` | Refuted |
| Appendix A Lemma 5 (`main.tex:1147`) | `wishU'_le_two_pow_mul_wishL'` | Formalized |
| Appendix A Lemma 6 (`main.tex:1167`) | `not_lemma_unequal_limits_S` | Refuted |
| Appendix A Lemma 7 (`main.tex:1175`) | `not_wishU_le_two_pow_succ_mul_wishL`, `wishU_le_two_pow_add_two_mul_wishL` | Repaired (`2^(c+2)`) |
| Appendix A Theorem 2 (WISH) (`main.tex:1180`) | `not_wish_sixtyfour_approx`, `wish_standing_hypotheses_inhabited` | Refuted |

## Formalization Notes

1. **Instantaneous price derivative sign (`main.tex:331`, `arXiv:2510.12952v1`)**: The displayed equation writes `p_j = -∂C/∂q_j`, whereas implicit differentiation of the CLUM invariant yields `∂C/∂q_j = p_j > 0`. `Papers.arxiv_2510_12952.hasDerivAt_clumCost_update` proves the exact positive derivative identity, and `Papers.arxiv_2510_12952.clumPrice_ne_neg_deriv` witnesses that `p_j ≠ -∂C/∂q_j`.
2. **General CUMM regularity conditions (Proposition 2, `main.tex:456`, `arXiv:2510.12952v1`)**: To guarantee global existence and uniqueness of the cost function `C(q)` and the price formula `p_i = φ'(C - q_i) / ∑_ω φ'(C - q_ω)` in Section 2.3, `Papers.arxiv_2510_12952.existsUnique_cummCost` and `Papers.arxiv_2510_12952.cummIndicatorInvPriceFloor_countingTuringHard` explicitly include the standard domain hypotheses (continuity and strict concavity/monotonicity of `φ` on `(0, ∞)`, positive derivative `φ'` with inverse `invφ'`, and the Inada boundary condition `Tendsto φ (𝓝[>] 0) atBot`). Joint satisfiability is witnessed by `Papers.arxiv_2510_12952.cumm_general_hypotheses_inhabited` (taking `φ = Real.log`).
3. **Section 4.2 exact-pricing query lower bound proof (Proposition 4, `main.tex:741–777`, `arXiv:2510.12952v1`)**: The proposition itself is true for every `N ≥ 2` and is proved in `Papers.arxiv_2510_12952.intervalPrice_query_complexity_ge_N`. The paper's proof sketch selects the full interval `J = {1, ..., N}` and invokes strict concavity of `C`; however, purchasing one share of every outcome shifts `q` by the all-ones vector, so `C(q + 1) - C(q) = 1` identically for all `q` (witnessed by `Papers.arxiv_2510_12952.intervalPrice_all_outcomes_eq_one`), and `C` is convex rather than concave (`Papers.arxiv_2510_12952.clumCost_convex`). Our proof establishes the proposition cleanly using the singleton interval `J = {0}` instead.
4. **Appendix A `S`-side ratio lemma (Lemma 7, `main.tex:1175–1177`, `arXiv:2510.12952v1`)**: The paper states `U ≤ 2^(c+1) L` for `L = b_0 + ∑_{i=0}^{n-1} b_{min(i+2, n)} 2^i` and `U = b_0 + ∑_{i=0}^{n-1} b_{max(i-c, 0)} 2^i`. Because the `S`-side lower bound shifts indices by `+2` rather than `+1`, the factor `2^(c+1)` is off by a factor of `2`: `Papers.arxiv_2510_12952.not_wishU_le_two_pow_succ_mul_wishL` gives a concrete non-negative antitone counterexample (`c = 2`, `n = 4`, `b = [1, 1, 1/100, 1/100, 1/100]` where `U > 8 L`), and `Papers.arxiv_2510_12952.wishU_le_two_pow_add_two_mul_wishL` proves the sharp bound `U ≤ 2^(c+2) L` for all `n, c` and all non-negative antitone `b`.
5. **Appendix A probabilistic lemmas and 64-approximation theorem (Lemma 4, Lemma 6, and Theorem 2, `main.tex:1101–1106, 1167–1172, 1180–1182`, `arXiv:2510.12952v1`)**:
   - In Lemma 4 (`main.tex:1101`) and Lemma 6 (`main.tex:1167`), the quantile vector `b_i` is indexed over the *global* ordering of all `2^n` outcomes, whereas `M_i'` and `M_i` take maxima restricted to `Sᶜ` and `S` respectively. When the heaviest global outcomes lie entirely in `S` (or entirely in `Sᶜ`), the level-`0` median `M_0'` (or `M_0`) deterministically stays strictly below `b_{c}` (or `b_1`), violating the claimed lower tail bound with probability `1`. `Papers.arxiv_2510_12952.not_lemma_unequal_limits_negS` and `Papers.arxiv_2510_12952.not_lemma_unequal_limits_S` formally disprove both statements on CLUM-realizable `n = 4` instances (for both filtered `k`-MAP and constrained MAP semantics).
   - In Theorem 2 for the WISH algorithm (`main.tex:1180`), because the algorithm filters the *global* top-`k` outcomes in each random hash slice through `S` and `Sᶜ`, a heavy `Sᶜ` can starve `S` out of the top `k = 12` elements at level `0` and with high probability at all levels `i ≥ 1`. `Papers.arxiv_2510_12952.not_wish_sixtyfour_approx` constructs a CLUM-realizable `n = 7` market (`S = {ω | ω 0 = 1 ∨ ω 1 = 1}`, `k = 12`, `δ = 1/2`, `α = 762 / 1000000`) and proves via pairwise independence and Hoeffding's inequality that the WISH algorithm outputs a 64-approximation of `p_S` with probability strictly below `1 / 4`.

## Reused Upstream Declarations

- **Complexity (`CslibFrontier`)**: `Cslib.Complexity.{SharpTwoSAT,TwoSAT,SharpSAT,CountingTuringReducible,CountingTuringHard,SharpSAT_sharpPHard,countingTuringReducible_trans,ComputableInPolyTime}` and `Cslib.Logic.PL.{CNF,Clause,Literal}` from `CslibFrontier.Computability.Complexity.*` and `CslibFrontier.Logics.Propositional.CNF.*`.
- **Probability & Hashing (`CslibFrontier`)**: `Cslib.median`, `Cslib.median_le`, `Cslib.Probability.affineHash`, `Cslib.Probability.isPairwiseIndependentHash_affineHash`, and `Cslib.Probability.PMF.{uniformOfFintype,pi,pi_map_eval,pi_sum_ge_mean_add_card_mul}` from `CslibFrontier.Foundations.Data.Finset.Median`, `CslibFrontier.Probability.PairwiseIndependentHash.Affine`, `CslibFrontier.Probability.Concentration`, `CslibFrontier.Probability.Product`, and `CslibFrontier.Probability.PMF.*`.
- **Analysis & Combinatorics (`Mathlib`)**: `Real.log`, `HasDerivAt`, `ConvexOn`, `intermediate_value_Icc`, `Nat.fib`, `ZMod 2`, `PMF`, `Finset`.
