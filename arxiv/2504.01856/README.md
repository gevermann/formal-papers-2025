# Lower Bounds for Leader Election and Collective Coin Flipping, Revisited

Lean 4 (`v4.36.0`) formalization of Eshan Chattopadhyay, Mohit Gurumukhani, Noam Ringach, and
Rocco Servedio, *Lower Bounds for Leader Election and Collective Coin Flipping, Revisited*
(`arXiv:2504.01856v1`).

Every definition, lemma, claim, theorem, and corollary in the source paper is proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
including a self-contained proof of the Ajtai–Linial (1993) resilient Boolean function theorem
backing the constant-round protocol construction.

## Source & Attribution

- **Title**: *Lower Bounds for Leader Election and Collective Coin Flipping, Revisited*
- **Author(s)**: Eshan Chattopadhyay, Mohit Gurumukhani, Noam Ringach, Rocco Servedio
- **Copyright**: Copyright © 2025 Eshan Chattopadhyay, Mohit Gurumukhani, Noam Ringach, Rocco Servedio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.01856 (`arXiv:2504.01856v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2504_01856.lean`: Package entrypoint exporting all submodules.
- `Papers/arxiv_2504_01856/Defs.lean`: Iterated logarithms (`iterLogReal`), Reverse Markov and
  lower-tail Chernoff bounds, full-information protocols (`Protocol`, `UniformProtocol`),
  adaptive strategies (`Strategy`), execution distributions (`execDist`, `execProb`,
  `unbiasedProb`), coin-flipping and leader-election resilience, and the leader-election to
  coin-flipping reduction (Section 3).
- `Papers/arxiv_2504_01856/FamilyBiasing.lean`: Conditional-drift submartingale tail bound
  (`azuma_rsz`) and unconditional counterexample, Talagrand/KKL heavy-variable vs.
  average-influence dichotomy (`kkl_heavy_or_average_influence`), semi-random process
  (`semi_random_process_succeeds`), permutation coupling, single-function corruption
  (`most_random_set_with_small_heavy_set_corrupts`), and family biasing
  (`most_functions_from_family_corrupted`) (Section 4).
- `Papers/arxiv_2504_01856/ProtocolLowerBound.lean`: Non-monotone KKL coalitional biasing
  (`kkl_biasing`, `thm_kkl`), delayed-commitment induction (`step_1b_assertion`,
  `delayed_commitment_step`), and optimal 1-bit-per-round lower bounds (`protocol_lb`,
  `protocol_lb_intro`, `round_lb`) (Section 5).
- `Papers/arxiv_2504_01856/LongerMessages.lean`: Longer-message protocol lower bounds up to
  `(log₂^(i) ℓ)^(1 - ε)` bits per round (`protocol_lb_longer_messages`,
  `protocol_lb_longer_messages_cor_omega`, `protocol_lb_longer_messages_cor_const`) (Section 5)
  and the open simultaneous biasing question (`SimultaneousBiasingQuestion`) (Section 7).
- `Papers/arxiv_2504_01856/AjtaiLinialMoments.lean`, `AjtaiLinialClauses.lean`, and
  `AjtaiLinial.lean`: Self-contained proof of the Ajtai–Linial (1993) resilient Boolean function
  theorem (`exists_ajtai_linial_resilient`) and adversarial expectation bound
  (`abs_expect_adv_sub_half_le_of_coalitionInfluence`).
- `Papers/arxiv_2504_01856/Assemblies.lean`: `(b, n, s)`-assemblies (`Assembly`), oblivious
  grouping, splitting, and Feige's lightest-bin transformations (`assembly_grouping`,
  `assembly_splitting`, `assembly_lightest_bin`, `lightest_bin_non_pow_two_counterexample`),
  1-round resilient coin flip (`assembly_resilient_coin_flip`), and multi-round adaptive failure
  composition (`multiround_adaptive_failure_bound`) (Section 6).
- `Papers/arxiv_2504_01856/Constructions.lean`: Constant-round (`k`-round) 1-bit-per-round
  collective coin-flipping protocol construction (`construct_protocol`, `construct_protocol_intro`),
  backed by the non-explicit Ajtai–Linial resilient function existence proof, and non-degenerate
  intended-domain non-vacuity witnesses (`nonvacuity_assembly_and_protocol`) (Section 6).

## Main Results

All declarations live in `namespace Papers.arxiv_2504_01856`.

| Paper Item | Source Location | Lean Declaration | Status | Axioms | Notes |
| --- | --- | --- | --- | --- | --- |
| Claim 3.3 (Reverse Markov) | `sections/preliminaries.tex:48-55` | `reverse_markov` | Proved | Standard Lean | Finite-type expectation form |
| Claim 3.4 (Lower-Tail Chernoff) | `sections/preliminaries.tex:58-68` | `lower_tail_chernoff` | Proved | Standard Lean | Via `CslibFrontier.Probability.Chernoff` |
| Full-information protocols, coin flipping & leader election (Section 3) | `sections/preliminaries.tex:77-132` | `Protocol`, `UniformProtocol`, `Strategy`, `CanBiasProtocol`, `IsCoinFlipResilient`, `IsLeaderElectionResilient` | Defined | Standard Lean | Full adaptive adversary model |
| Claim 3.10 (Leader Election to Coin Flipping) | `sections/preliminaries.tex:134-142` | `leader_to_coin_flip` | Proved | Standard Lean | Balanced partition witness |
| Corollary 3.11 (Coin Flipping LB Implies Leader Election LB) | `sections/preliminaries.tex:144-150` | `coin_lb_implies_leader_lb` | Proved | Standard Lean | Follows from `leader_to_coin_flip` |
| Lemma 4.3 (Submartingale Lower-Tail Bound) | `sections/family_corruption.tex:47-53` | `azuma_rsz` | Proved | Standard Lean | Conditional drift; see Formalization Notes |
| Lemma 4.4 (Heavy Variable or Average Influence) | `sections/family_corruption.tex:58-67` | `kkl_heavy_or_average_influence` | Proved | Standard Lean | Via `CslibFrontier` Talagrand bound |
| Claim 4.5 (Semi-Random Process Succeeds) | `sections/family_corruption.tex:82-86` | `semi_random_process_succeeds` | Proved | Standard Lean | Iterative heavy-coordinate biasing |
| Lemma 4.2 (Single-Function Corruption) | `sections/family_corruption.tex:23-35` | `most_random_set_with_small_heavy_set_corrupts` | Proved | Standard Lean | Exact permutation coupling |
| Theorem 4.1 (Simultaneous Family Biasing) | `sections/family_corruption.tex:13-21` | `most_functions_from_family_corrupted` | Proved | Standard Lean | Simultaneous family biasing |
| Theorem 5.3 (Non-Monotone KKL Biasing) | `sections/protocol_corruption.tex:28-33` | `thm_kkl` (`kkl_biasing`) | Proved | Standard Lean | Non-monotone KKL coalitional biasing |
| Claim 5.4 (Delayed-Commitment Conditioning) | `sections/protocol_corruption.tex:151-162` | `step_1b_assertion` | Proved | Standard Lean | Delayed-commitment conditioning |
| Theorem 5.1 & Theorem 1 | `sections/protocol_corruption.tex:11-16`, `sections/introduction.tex:44-46` | `protocol_lb`, `protocol_lb_intro` | Proved | Standard Lean | 1-bit-per-round lower bound |
| Corollary 5.2 & Corollary 1 | `sections/protocol_corruption.tex:18-24`, `sections/introduction.tex:51-53` | `round_lb` | Proved | Standard Lean | `log* ℓ - O(1)` round lower bound |
| Theorem 5.5 & Theorem 2 | `sections/protocol_corruption.tex:214-219`, `sections/introduction.tex:61-64` | `protocol_lb_longer_messages` | Proved | Standard Lean | Up to `(log₂^(i) ℓ)^(1-ε)` bits/round |
| Corollaries 5.6 & 5.7 | `sections/protocol_corruption.tex:221-235` | `protocol_lb_longer_messages_cor_omega`, `protocol_lb_longer_messages_cor_const` | Proved | Standard Lean | `log* ℓ - ω(1)` and `log* ℓ - O(1)` regimes |
| Definition 6.2 (Assembly) | `sections/constructions.tex:21-31` | `Assembly`, `Assembly.badSets`, `Assembly.IsGood` | Defined | Standard Lean | Pairwise-disjoint `s`-subsets |
| Lemma 6.3 (Assembly Transformations) | `sections/constructions.tex:35-48` | `assembly_grouping`, `assembly_splitting`, `assembly_lightest_bin` | Proved | Standard Lean | Power-of-two `β`; see Formalization Notes |
| Lemma 6.4 (Resilient Function) | `sections/constructions.tex:52-55` | `exists_ajtai_linial_resilient`, `assembly_resilient_coin_flip` | Proved | Standard Lean | Self-contained Ajtai–Linial proof |
| Theorem 6.1 & Theorem 3 | `sections/constructions.tex:11-14`, `sections/introduction.tex:70-72` | `construct_protocol`, `construct_protocol_intro` | Proved | Standard Lean | Non-explicit `k`-round construction (via Ajtai–Linial); see Formalization Notes |
| Open Question (Section 7, Simultaneous Biasing) | `sections/open_problems.tex:9-15` | `SimultaneousBiasingQuestion` | Stated | Standard Lean | Open problem formalized as `Prop` |

## Upstream Reuse

The formalization builds directly on `Mathlib` and `CslibFrontier`, including:
- `CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb` and `Nat.logStar` / `Nat.twoTower`
  for iterated-logarithm bounds;
- `CslibFrontier.Foundations.BooleanAnalysis.CoalitionalInfluence`, `Influence`, and `Talagrand`
  for Boolean influence, coalitional influence, and Talagrand's total-influence inequality;
- `CslibFrontier.Probability.Chernoff`, `Product`, and `PMF.*` for product-measure Chernoff
  tail bounds and finite-type expectations (`CslibFrontier.Foundations.Data.Finset.Expect`).

## Formalization Notes

1. **Conditional vs. unconditional drift in Lemma 4.3**
   (`sections/family_corruption.tex:47-53`, `arXiv:2504.01856v1`):
   The literal display of Lemma 4.3 assumes only the unconditional marginal expectation bound
   `E[Z_i - Z_{i-1}] ≥ μ` for each `i`, rather than the conditional submartingale drift bound
   `E[Z_i - Z_{i-1} | Z_0, …, Z_{i-1}] ≥ μ` (as used in the proof and in Lemma 9 of
   Russell–Saks–Zuckerman). Under only the unconditional hypothesis `E[Z_i - Z_{i-1}] ≥ μ`, the
   lower-tail concentration bound fails for correlated increments; this is witnessed unconditionally
   by `Papers.arxiv_2504_01856.azuma_rsz_unconditional_counterexample`. The sharp conditional-drift
   statement (matching the proof's intended submartingale hypothesis and sufficient for every
   downstream application in Section 4, including Claim 4.5) is proved in
   `Papers.arxiv_2504_01856.azuma_rsz`.

2. **Parameter domain typo in Theorem 5.5**
   (`sections/protocol_corruption.tex:216`, `arXiv:2504.01856v1`):
   Line 216 of `sections/protocol_corruption.tex` writes `ε ∈ ℕ` where the surrounding text and
   corollaries treat `ε > 0` as a real parameter tending to `0` (`ε = o(1)`). We formalize
   `ε : ℝ` accordingly in `Papers.arxiv_2504_01856.protocol_lb_longer_messages`.

3. **Divisibility condition in Feige's Lightest Bin (Lemma 6.3, Part 3)**
   (`sections/constructions.tex:44-45, 128-144`, `arXiv:2504.01856v1`):
   The proof of Part 3 maps each set's `s` uniform random bits deterministically onto a uniform
   vote over `β` bins (`β ≤ 2^s`). An exact uniform distribution `1 / β` on `Fin β` as the pushforward
   of uniform bits on `Fin s → Bool` exists only when `β ∣ 2^s` (i.e., `β = 2^m ≤ 2^s`); for
   `β = 3, s = 2`, impossibility is proved unconditionally in
   `Papers.arxiv_2504_01856.lightest_bin_non_pow_two_counterexample`. Choosing power-of-two bin
   counts `β = 2^m ≤ 2^s` in `Papers.arxiv_2504_01856.assembly_lightest_bin` preserves the exact
   Chernoff analysis and suffices for the full `k`-round construction in
   `Papers.arxiv_2504_01856.construct_protocol`.

4. **Non-explicitness of the constant-round protocol construction (Theorem 3, Theorem 2.8, Theorem 2.9, Theorem 6.1, and Lemma 6.4)**
   (`sections/introduction.tex:70-72`, `sections/constructions.tex:11-14, 52-55`, `arXiv:2504.01856v1`):
   Informal Theorems 3, 2.8, and 2.9 refer to polynomial-time explicitness of the underlying
   resilient Boolean function (citing Ivanov–Viola [IV25]) and the resulting constant-round
   protocols, though computational complexity is not formally defined in the paper. Polynomial-time
   explicitness is not formalized here; instead, `Papers.arxiv_2504_01856.assembly_resilient_coin_flip`,
   `Papers.arxiv_2504_01856.construct_protocol`, and `Papers.arxiv_2504_01856.construct_protocol_intro`
   are backed by our self-contained, non-explicit existence proof of Ajtai–Linial (1993) resilient
   Boolean functions (`Papers.arxiv_2504_01856.exists_ajtai_linial_resilient`).
