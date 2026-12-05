# Value Iteration with Guessing for Markov Chains and Markov Decision Processes

Lean 4 (`v4.36.0`) formalization of **arXiv:2505.06769** (*"Value Iteration with Guessing for Markov
Chains and Markov Decision Processes"* by Krishnendu Chatterjee, Mahdi JafariRaviz, Raimundo Saona,
and Jakub Svoboda; DOI: `10.1007/978-3-031-90653-4_11`).

## Source & Attribution

- **Title**: Value Iteration with Guessing for Markov Chains and Markov Decision Processes
- **Authors**: Krishnendu Chatterjee, Mahdi JafariRaviz, Raimundo Saona, Jakub Svoboda
- **Source**: https://arxiv.org/abs/2505.06769 (`arXiv:2505.06769`, DOI: https://doi.org/10.1007/978-3-031-90653-4_11)
- **Copyright / Dedication**: Public domain dedication under CC0 1.0
- **License**: CC0 1.0 Universal (`CC0-1.0`, https://creativecommons.org/publicdomain/zero/1.0/; legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind under Section 4(c) / disclaimer provisions of CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Adaptation Notice**: Adapted (AI-generated Lean 4 formalization) from the source paper above; no endorsement by the original authors is implied.

## Overview & Module Structure

This package formalizes all mathematical definitions, algorithms, lemmas, corollaries, remarks,
propositions, and theorems of `arXiv:2505.06769` across two shared `PaperLib` modules and eight paper
modules in `namespace Papers.arxiv_2505_06769` (exported via `Papers/arxiv_2505_06769.lean`):

### Shared `PaperLib` Foundations (`namespace PaperLib.ProbabilityTheory`)

- `PaperLib/Probability/MarkovChain/AbsorbingBellman.lean`:
  discrete absorbing sets, positive-weight reachability (`ReachesSet`, `AllReachSet`), minimum
  positive transition probability (`minPosProb`), shortest-path BFS level indices (`levelIndex`,
  `numLevels`), unified affine/reachability/SSP Bellman operators (`affineBellman`, `reachBellman`,
  `sspBellman`), Banach contraction and unique fixed points (`affineBellmanVal`, `reachVal`,
  `sspVal`), `k * t` interval value iteration contraction (`affineBellman_ivi_interval_bound`), and
  reduced-chain harmonic interpolation & encompassing guess verification (`reduceChain`,
  `affineBellmanVal_insert_eq`, `gt_iff_affineBellman_insert_gt`, `lt_iff_affineBellman_insert_lt`,
  `affineBellman_encompassing_lower`, `affineBellman_encompassing_upper`).
- `PaperLib/Probability/MarkovChain/AbsorbingPathLaw.lean`:
  Kolmogorov path-space measure (`pathLaw`), first-hitting payoffs (`reachPayoff`, `sspPayoff`),
  finite-horizon avoidance identity (`pathLaw_real_avoid_eq_survivalSet`), almost-sure hitting
  (`pathLaw_eventually_mem_eq_one`), and equality of discrete Bellman fixed points with path-space
  expectations (`integral_reachPayoff_eq_reachVal`, `toReal_lintegral_sspPayoff_eq_sspVal`).

### Paper Modules (`namespace Papers.arxiv_2505_06769`)

| Paper Item (`main.tex`) | Lean Declaration(s) | Module |
|---|---|---|
| §2 MDPs, positional strategies, MCs (`main.tex:318–354`) | `MDP`, `MDP.Strategy`, `MDP.IsMarkovChain`, `MDP.nonempty_unique_strategy_iff_isMarkovChain`, `MDP.minTransProb`, `MDP.IsPlay` | `Defs.lean` |
| §2 & Def. 6 MECs & contracting MDPs (`main.tex:427–448, 1564–1641`) | `MDP.IsEndComponent`, `MDP.IsMEC`, `MDP.IsContracting`, `MDP.isContracting_iff_no_endComponent` | `Defs.lean` |
| §2 Objectives, Bellman updates & VI error bound (`main.tex:366–459`) | `ReachObj`, `SSPObj`, `valReach`, `valSSP`, `reachBellmanMDP`, `sspBellmanMDP`, `valReach_isFixedPt_and_optimalStrategy`, `valSSP_isFixedPt_and_optimalStrategy`, `reach_vi_error_bound` | `Defs.lean` |
| §3.1–3.3 Levels, initial vectors & absorbing reductions (`main.tex:500–564, 643, 1189`) | `MDP.mcLevelIndex`, `MDP.mcNumLevels`, `MDP.levelSet`, `initialLowerReach`, `initialUpperReach`, `initialLowerSSP`, `initialUpperSSP`, `MDP.makeAbsorbing`, `MDP.makeSetAbsorbing` | `Reductions.lean` |
| §3.1 Def. 1–2, Remark 1 & Lemma 1 (`main.tex:500–548`) | `mc_observation_no_return`, `initialReach_brackets_val`, `initialSSP_brackets_val`, `levels_vi_reach`, `levels_vi_ssp` | `MarkovChainVI.lean` |
| §3.2 Def. 3, Remark 2, Lemma 2, Cor. 1 & Lemma 3 (`main.tex:561–608`) | `reducedMC_unique_fixpoint_reach`, `reducedMC_unique_fixpoint_ssp`, `guess_verify_iff_reach`, `guess_verify_iff_ssp`, `guess_verify_of_lower_reach`, `guess_verify_of_lower_ssp`, `encompassing_lower_reach`, `encompassing_upper_reach`, `encompassing_lower_ssp`, `encompassing_upper_ssp` | `MarkovChainVI.lean` |
| §3.3 Lemma 4, Alg. 1 `MarkToGuess`, Lemma 5 & Lemma 6 (`main.tex:629–687`) | `exists_small_level_middle_third`, `markToGuess`, `markToGuessTrace`, `markToGuess_sizes`, `markToGuess_complexity` | `MarkovChainVI.lean` |
| §3.4 Alg. 2 & Lemma 7 (`main.tex:703–764`) | `solveWithGuessingSetReach`, `solveWithGuessingSetSSP`, `solveWithGuessingSetReach_correct`, `solveWithGuessingSetSSP_correct` | `GuessingSetSolve.lean` |
| §3.5 Alg. 3, Lemma 8 & **Theorem 1** (`main.tex:767–809`) | `guessingVISolveReach`, `guessingVISolveSSP`, `subexponential_mc_algorithm_reach`, `subexponential_mc_algorithm_ssp`, `subexponential_mc_reach`, `subexponential_mc_ssp`, `subexponential_mc_reach_nonvacuous` | `SubexponentialMC.lean` |
| §4 Def. 4, Property 1, Lemma 9 & Remark 3 (`main.tex:831–875`) | `MDP.optLevelIndex`, `MDP.optNumLevels`, `reach_vi_ge_inducedChain`, `ssp_vi_le_inducedChain`, `mdp_vi_speed_reach`, `mdp_vi_speed_ssp_upper`, `mdp_subexponential_given_optimal_strategy` | `MDPGuessing.lean` |
| §5 & App. B Def. 5, Alg. 4–6 (`Verify`, `PickState`, `PickVerify`) & Lemma 10 (`main.tex:940–973, 1189–1306`) | `verifyGuessReach`, `verifyGuessSSP`, `pickState`, `pickVerifyReach`, `pickVerifySSP`, `pickVerifyReach_correct`, `pickVerifySSP_correct`, `pickVerifyReach_nonvacuous` | `MDPPractical.lean` |
| App. A Prop. 1, Strawman `Claim` & Example 1 (`main.tex:1121–1180`) | `mdp_state_partition`, `slowChainMDP`, `not_appendix_claim_ivi_partition_bound` | `MDPPartition.lean` |

## Formalization Notes

During formalization of `arXiv:2505.06769`, five localized domain/rounding/duality discrepancies in
the TeX formulas were identified and resolved with machine-checked counterexamples and sharp repairs
under standard Lean axioms:

1. **Domain of `w_max` for SSP initial upper bounds (§2, §3.1 Definition 2; `main.tex:376, 533`)**:
   Line 376 defines `w_max := max {w(s) : s ∈ T}` over the target set `T`, whereas for SSP
   `w : S → ℝ_{>0}` assigns positive step costs on every state of `S`. On a 2-state deterministic
   Markov chain `1 → 0` with `T = {0}`, `w(0) = 1`, and `w(1) = 3` (`k = 1`, `δ_min = 1`), the
   target-only formula gives `w_max(T) · (k + 1) / δ_min ^ k = 2 < 4 = valSSP(1)`, verified in
   `Papers.arxiv_2505_06769.ssp_initial_upper_false_of_target_only_wMax`. Taking
   `SSPObj.wMax := max {w(s) : s ∈ S}` over the domain `S` of `w` makes the initial upper vector
   sound unconditionally (`Papers.arxiv_2505_06769.initialSSP_brackets_val`).
2. **Integer-endpoint rounding in Lemma 4 (§3.3; `main.tex:629–633`)**:
   For `k ≡ 1 (mod 3)`, the unrounded real interval `[k / 3, 2k / 3]` contains `(k - 1) / 3 < k / 3`
   integers. For `k = 7` and `|S| = 48` (`7 > √48`), `[7 / 3, 14 / 3] ∩ ℤ = {3, 4}`, and placing
   `21` states in levels `3` and `4` (and `1` state in each of the remaining `6` levels `0, 1, 2, 5,
   6, 7`) yields `|ℓ_i| = 21 > 144 / 7 = 3 |S| / k` for every integer `i ∈ [k / 3, 2k / 3]`,
   verified in `Papers.arxiv_2505_06769.small_guess_literal_interval_counterexample`. Using the
   discrete middle-third range `i ∈ [⌈k / 3⌉, ⌊2k / 3⌋ + 1]` (`Finset.Icc ((k + 2) / 3) (2 * k / 3 + 1)`)
   provides `> k / 3` integer levels in `{1, …, k}`, guarantees `|ℓ_i| ≤ 3 |S| / k` and post-guess
   level count `≤ 2k / 3` (`Papers.arxiv_2505_06769.exists_small_level_middle_third`), and
   preserves Lemma 5 (`Papers.arxiv_2505_06769.markToGuess_sizes`) and Theorem 1 in full.
3. **Maximization vs. minimization direction in Property 1 & Lemma 9 (§4; `main.tex:846–862`)**:
   For Weighted Reachability (maximization at decision states), `ReachBellman(P, v) ≥
   ReachBellman(P_{σ*}, v)` holds (`Papers.arxiv_2505_06769.reach_vi_ge_inducedChain`), yielding
   `valReach(s) - l_{k t}(s) ≤ (1 - δ_min ^ i)(1 - δ_min ^ k)^{t - 1} w_max`
   (`Papers.arxiv_2505_06769.mdp_vi_speed_reach`). For SSP (minimization at decision states), the
   inequality reverses (`SSPBellman(P, v) ≤ SSPBellman(P_{σ*}, v)`,
   `Papers.arxiv_2505_06769.ssp_vi_le_inducedChain`): on a 5-state contracting SSP MDP with
   `k = 1` and `δ_min = 1`, `valSSP(3) - l_1(3) = 9 > 0`, verified in
   `Papers.arxiv_2505_06769.ssp_mdp_lower_vi_speed_counterexample`. The exact dual bound holds on
   the upper VI sequence `u_{k t}(s) - valSSP(s) ≤ (1 - δ_min ^ i)(1 - δ_min ^ k)^{t - 1} C`,
   proved in `Papers.arxiv_2505_06769.mdp_vi_speed_ssp_upper`.
4. **Branch ordering in Algorithm 4 (`Verify`, `main.tex:944–947, 1203–1214`) and Algorithm 6
   (`PickVerify`, `main.tex:1250–1306`)**:
   In Algorithm 4 (`main.tex:1203–1206`), testing `‖l - u‖_∞ ≤ ε δ_min ^ |S| / (2 (1 + δ_min ^ |S|))`
   on `P[s = γ]` *before* testing `Lower` / `Upper` accepts an arbitrary unverified guess `γ` once
   the reduced subproblem converges (`l ≈ u ≈ val_{P[s = γ]}`), as demonstrated on a 2-state MC in
   `Papers.arxiv_2505_06769.verify_literal_branch_order_counterexample`. Testing `Lower` and
   `Upper` via a one-step Bellman update of `P` at `s` prior to returning `Bounds` (matching the
   recursive verification pattern in `main.tex:1281–1299`) ensures full soundness and termination
   for all `K₁, K₂ : ℕ` (`Papers.arxiv_2505_06769.pickVerifyReach_correct`,
   `Papers.arxiv_2505_06769.pickVerifySSP_correct`).
5. **Complemented event in Proposition 1 Item 2 (Appendix A; `main.tex:1128`)**:
   Line 1128 states in prose *"the probability of not having reached the target after t stages is
   upper bounded ... as follows"*, while the displayed formula writes the reaching event
   `ℙ_s^σ(∃ t' ≤ K t : s_{t'} ∈ T) ≤ (1 - δ_min ^ K)^t` (which evaluates to `1 ≤ 0` at `s ∈ T,
   t = 1, δ_min = 1`, verified in
   `Papers.arxiv_2505_06769.partition_mdp_literal_item2_counterexample`). Formalizing the
   non-reaching event `ℙ_s^σ(∀ t' ≤ K t : s_{t'} ∉ T) ≤ (1 - δ_min ^ K)^t` matching the prose
   establishes all three items of Proposition 1 in `Papers.arxiv_2505_06769.mdp_state_partition`.
