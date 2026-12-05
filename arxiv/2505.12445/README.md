# ResidualSketch (`arXiv:2505.12445`)

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, algorithms, unbiasedness
analysis, incremental variance bounds, and space/time complexity analysis from
*ResidualSketch: Enhancing Layer Efficiency and Error Reduction in Hierarchical Heavy Hitter
Detection with ResNet Innovations* (`arXiv:2505.12445`), proved under standard Lean axioms.

## Source & Attribution

- **Title**: *ResidualSketch: Enhancing Layer Efficiency and Error Reduction in Hierarchical Heavy Hitter Detection with ResNet Innovations*
- **Author(s)**: Xilai Liu, Yuxuan Tian, Xiangyuan Wang, Yuhan Wu, Wenhao Wu, Tong Yang, Gaogang Xie
- **Copyright**: Copyright © 2025 Xilai Liu, Yuxuan Tian, Xiangyuan Wang, Yuhan Wu, Wenhao Wu, Tong Yang, Gaogang Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.12445 (`arXiv:2505.12445`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, algorithms, and theoretical claims from
Sections 2–4 of `main.tex` (Section 5 reports empirical evaluations
on network packet traces and is outside theorem-proving scope):

- **Problem Definition (§2.1, Definitions 1–2) & Bottom-Up Detection (§3.1)**
  (`Papers/arxiv_2505_12445/Hierarchy.lean`): 1D and 2D hierarchical prefix spaces (`Prefix`,
  `Prefix2D`), generalization order (`IsDescendant`), aggregated prefix frequency (`prefixFreq`,
  agreeing with `Cslib.DataStructure.CountMin.frequency` at layer `0` and
  `Cslib.DataStructure.CountMin.mass` at the apex), conditional counts (`condCount`), Heavy
  Hitters (`IsHeavyHitter`), Hierarchical Heavy Hitters (`hhhSet`, `hhhTarget`), the 1D
  cardinality bound `|HHH_d| · θ ≤ 1`, and exactness of Section 3.1's bottom-up bucket-merging
  detection algorithm (`bottomUpDetect_eq_hhhTarget`).
- **Finite-Support `PMF` Expectation & Variance** (`Papers/arxiv_2505_12445/PMFExpect.lean`):
  expectation (`pmfExpect`) and variance (`pmfVar`) built on `Mathlib` `PMF` and
  `Cslib.Probability.PMF` / `Cslib.Probability.PMF.coin`, including linearity, tower property,
  two-branch coin formulas, and the law of total variance under constant conditional drift.
- **Single-Level Residual Block (§3.1, §4.3 Part A, §4.4)**
  (`Papers/arxiv_2505_12445/ResidualBlock.lean`): CocoSketch without Circular Dependency Removal
  (`Bucket`, `Block`, `blockInsertStep`, `runBlock`), exact Case-3 expected-increase identities
  from the proof of Theorem 1, full-stream subset and point unbiasedness
  (`runBlock_subsetEst_unbiased`, `runBlock_pointEst_unbiased`), exact Section 4.4 total
  incremental variance `2 · v_f · B_min.v` (`blockInsertStep_total_var_increment`), monotonicity
  in `B_min.v` (`variance_increment_mono`), and full-stream variance decomposition.
- **Multi-Level ResidualSketch (§3.1–3.2, §4.2–4.3)**
  (`Papers/arxiv_2505_12445/ResidualSketch.lean`): multi-level configuration (`LevelConfig`,
  `coveringLevel`), limiting cases `L = 1` and `L = d + 1`, Theorem 1 without residual
  connections (`theorem1_noRC_unbiased`), Theorem 1 under disjoint `D ∪ H` residual partitioning
  (`theorem1_partitionRC_unbiased`), a repaired online dynamic residual-split Residual Connection
  (`theorem1_onlineRC_unbiased`, `onlineRC_mass_conservation`, `onlineRC_stepLookups_le`),
  Section 4.2 `O(L / ε)` space and `O(L)` update-time bounds (`totalBuckets_uniform_bounds`,
  `worstCaseUpdateLookups_eq`), and an unconditional 3-level IPv4 (`d = 32`, prefix lengths
  `32, 24, 12`) joint-hypothesis witness (`ipv4_three_level_joint_witness`).
- **Literal Algorithm 1 Analysis** (`Papers/arxiv_2505_12445/AlgorithmNotes.lean`): literal
  two-level Algorithm 1 formalization and three compiling counterexamples under standard Lean
  axioms supporting the formalization notes below.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definition 1: Heavy Hitter (`def:first`, L324–327) | `Papers.arxiv_2505_12445.IsHeavyHitter`, `isHeavyHitter_fullPrefix_iff` |
| Hierarchy & 2D layer counts (Figure 2, L329–343) | `Prefix`, `Prefix2D`, `IsDescendant`, `prefix2D_layer_counts` |
| Conditional count `C_{p \| P}` (L355) | `condCount`, `condCount_empty`, `sum_condCount_le_mass` |
| Definition 2: Hierarchical Heavy Hitter (`def:two`, L357–365) | `hhhSet`, `hhhTarget`, `hhhSet_mono`, `hhhTarget_card_le` |
| Bottom-up HHH detection (§3.1, L514–532) | `bottomUpBuckets`, `bottomUpDetect`, `bottomUpDetect_eq_hhhTarget` |
| Residual Block & PPS insertion (§3.1, L430–450) | `Bucket`, `Block`, `replaceProb`, `blockInsertStep`, `runBlock` |
| Level limiting cases `L = 1` / `L = d + 1` (§3.2, L538) | `LevelConfig.coveringLevel_eq_zero_of_L_eq_one`, `LevelConfig.coveringLevel_eq_self_of_all_layers` |
| Space & time complexities (§4.2, L616–619) | `totalBuckets_uniform_bounds`, `worstCaseUpdateLookups_eq`, `onlineRC_stepLookups_le` |
| Theorem 1: Unbiasedness without RC (§4.3, L623–637) | `case3_expected_increase_old_key`, `case3_expected_increase_new_key`, `runBlock_subsetEst_unbiased`, `theorem1_noRC_unbiased` |
| Theorem 1: Disjoint-partition RC (§4.3, L639–640) | `theorem1_partitionRC_unbiased` |
| Theorem 1: Repaired online RC (§3.1 / §4.3) | `OnlineRCState`, `onlineRCStep`, `theorem1_onlineRC_unbiased`, `onlineRC_mass_conservation` |
| Algorithm 1 & eviction-lock counterexamples (L454, L469–508) | `algo1_biased_unit_weights`, `algo1_biased_nonunit_no_collision`, `evictionLock_biased_level1` |
| Variance increment `2 · v_f · B_min.v` (§4.4, L644–646) | `blockInsertStep_subsetEst_var`, `blockInsertStep_total_var_increment`, `variance_increment_mono`, `runBlock_subsetEst_var_eq_sum` |

## Formalization Notes

1. **Algorithm 1 loop bound (`main.tex:496`, `arXiv:2505.12445`)**: Algorithm 1 writes
   `for i ← 1 to d` while indexing the level-specific layer boundaries `l_i` and thresholds `θ_i`
   defined for `1 ≤ i ≤ L` (Table 1, `main.tex:296-302`, and Algorithm 1, `main.tex:482, 498-505`).
   The formalization indexes levels over `Fin cfg.L` (`1 ≤ i ≤ L`).
2. **Residual Connection unbiasedness under literal Algorithm 1 (`main.tex:469-508`,
   `main.tex:623-625`, `arXiv:2505.12445`)**: Theorem 1 holds exactly without residual
   connections (`theorem1_noRC_unbiased`) and under the disjoint `D ∪ H` residual partition used
   in the final paragraph of the proof (`theorem1_partitionRC_unbiased`, `main.tex:639`).
   However, the literal pseudocode in Algorithm 1 introduces bias when residual connections fire:
   - *Truncated retroactive subtraction under Level-1 collisions* (`algo1_biased_unit_weights`):
     On the 3-packet unit-weight stream `[(A, 1), (B, 1), (A, 1)]` with `L = 2`, `g = 1`, `b₁ = 1`,
     collision-free `b₂ = 2`, and `θ₂ = 3`, a Level-1 collision can raise `A`'s counter to
     `θ₂ = 3` while `A*` has count `2` at Level 2, causing `max(0, 2 - 3) = 0` truncation. The
     restored expected estimate for `A*` is `5/2` (under locked-key restoration) or `3` (under
     `v ≥ θ₂` restoration), whereas the true frequency is `V_{A*} = 2`.
   - *Skipped equality check `cnt == θ_i` for non-unit packet sizes*
     (`algo1_biased_nonunit_no_collision`): Section 2.1 (`main.tex:322`) allows `v_f` to represent
     packet sizes. On `[(A, 3), (A, 4)]` with injective hashes at both levels (`b₁ = 4`, `b₂ = 2`)
     and `θ₂ = 5`, `cnt` jumps directly from `3` to `7 > 5`, triggering `break` without ever
     executing the `cnt == 5` decrement branch and yielding deterministic restored estimate
     `10 ≠ 7`.
   - *Eviction locking at Level 1* (`main.tex:454`, `evictionLock_biased_level1`): Preventing
     eviction from a bucket once its counter reaches `θ` leaves colliding arrivals unrecorded at
     Level 1, giving expected increment `0 ≠ 1`.
   - *Sharp online repair* (`theorem1_onlineRC_unbiased`, `onlineRC_mass_conservation`,
     `onlineRC_stepLookups_le`): Replacing retroactive `max(0, v - θ_i)` subtraction with exact
     post-promotion residual accumulation—where packets whose lower-level key was already promoted
     before arrival skip all higher-level Residual Blocks and increment an exact residual counter—
     preserves early-exit skipping and upper-level counter-mass reduction while guaranteeing exact
     unbiasedness `𝔼[V̂_{f_p}] = V_{f_p}` for all streams, packet weights, hash functions, and
     thresholds.
