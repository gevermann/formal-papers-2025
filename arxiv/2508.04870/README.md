# Linear Search for Capturing an Oblivious Mobile Target in the Sender/Receiver Model

Lean 4 (`v4.36.0`) formalization of Khaled Jawhar and Evangelos Kranakis, *Linear Search for Capturing an Oblivious Mobile Target in the Sender/Receiver Model* (`arXiv:2508.04870`).

## Scope & Summary

This package formalizes all models, algorithms, and theorems of `arXiv:2508.04870` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and genuine `1`-Lipschitz (`LipschitzWith 1`) continuous-time trajectories:

- **Proved theorems (7 of 9)**:
  - **Theorem 1** (`NoDistanceTowardOppositeDirection`, Section 2.1.1) for `0 ≤ v ≤ 1`, together with a boundary counterexample for `v > 1`.
  - **Theorem 3** (Waiting Algorithm, Section 2.1.3) for all `v > 0`, plus comparison theorems and the triple agreement `CR = 4` at `v = 1/3`.
  - **Theorem 4** (`NoDistanceAway S/R`, Section 2.2) for all `0 ≤ v < 1`, recovering `3 + 2√2` at `v = 0`.
  - **Theorem 5** (`NoSpeedToward S/R`, Section 3.1) upper bound (`CR ≤ 3` for all `v ≥ 0`, including the `v ≥ 2` overtake regime) and matching lower bound over all causal algorithms.
  - **Theorem 7** (`NoSpeedAway S/R` lower bound, Section 3.2): `CR ≥ 1 + 2 / (1 - v) - ε` for all `v ∈ [0, 1)`, `ε > 0`, and causal algorithms.
  - **Theorem 8** (`NoKnowledge` toward model, Section 4.1): waiting upper bound `1 + 1/v`, a co-location lemma for all causal two-robot algorithms, and matching lower bound under the paper's first-step condition (`main.tex:675`).
  - **Theorem 9** (`NoKnowledgeAway S/R`, Section 4.2): explicit `1`-Lipschitz S/R trajectories with `f_k = g_k = 2^k`, a sharper `1 + 64 M^5` bound for all `d ≥ 1`, and the stated `1 + O(M^(16/3) log M (log log M)^(3/2))` bound for `d ≥ 1` and `M ≥ 16`, plus a boundary counterexample for `0 < d < 1`.
- **Formally refuted key results (2 of 9)**:
  - **Theorem 2** (`ZigZagTillMeeting`, Section 2.1.2) is formally refuted on left-side targets (while its positive bound is proved on right-side targets for `0 ≤ v < 1/3`, `d ≥ 1`).
  - **Theorem 6** (`NoSpeedAway S/R`, Section 3.2) is formally refuted for both `f_k = 2^k` and every strictly increasing sequence `f : ℕ → ℕ` with `f 0 = 1` (while its `1 + O(u^(10/3) log u)` bound is proved in the Left-`R`-confirmation subcase and the sharp global `1 + O(u^(14/3) log u)` bound is proved for `f_k = 2^k`).

## Source & Attribution

- **Title**: *Linear Search for Capturing an Oblivious Mobile Target in the Sender/Receiver Model*
- **Author(s)**: Khaled Jawhar, Evangelos Kranakis
- **Copyright**: Copyright © 2025 Khaled Jawhar, Evangelos Kranakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.04870 (`arXiv:2508.04870`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 2 (Section 2.1.2, `main.tex:320-332`, `arXiv:2508.04870`)**: formally refuted on left-side targets under standard Lean axioms by `Papers.arxiv_2508_04870.zigZagTillMeeting_theorem_refuted` (concrete instance `v = 0`, `d = 101/100`) and `Papers.arxiv_2508_04870.zigZagTillMeeting_theorem_refuted_large_dist` (arbitrarily large `d ≥ D`), with non-vacuity witness `Papers.arxiv_2508_04870.zigZagTillMeeting_refutation_nonvacuous` (`0 < a ∧ zigZagPoly 0 a = 0`). Downstream results not formalized (depend on refuted Theorem 2): None.
- **Theorem 6 (Section 3.2, `main.tex:565-572`, `arXiv:2508.04870`)**: formally refuted under standard Lean axioms by `Papers.arxiv_2508_04870.noSpeedAway_theorem_refuted_pow2` (paper sequence `f_k = 2^k`) and `Papers.arxiv_2508_04870.noSpeedAway_theorem_refuted_any_seq` (every strictly increasing `f : ℕ → ℕ` with `f 0 = 1`), with non-vacuity witness `Papers.arxiv_2508_04870.noSpeedAway_refutation_nonvacuous`. Downstream results not formalized (depend on refuted Theorem 6): None.

## Formalization Notes

- **Theorem 1 (`main.tex:203-266`, `arXiv:2508.04870`) — Speed range `0 ≤ v ≤ 1`**:
  The introduction (`main.tex:109`) considers Theorem 1 over `0 ≤ v ≤ 1`, whereas the general toward model (`main.tex:72`, `main.tex:179`) allows arbitrary `v ≥ 0` and Theorem 1's statement (`main.tex:205`) omits an explicit upper bound on `v`. For `v > 1`, a unit-speed sender `S` cannot move with the target (speed `v > 1`), and when `R` finds the target first, Equation `(4)` (`main.tex:236`) yields a negative step-3 duration `d(1 + u)(1 - v) / ((1 + v)² (1 - u)) < 0`. This boundary is witnessed in `Papers.arxiv_2508_04870.noDistanceTowardOppositeDirection_fails_gt_one`, and Theorem 1 is proved faithfully for all `0 ≤ v ≤ 1`.
- **Theorem 2 (`main.tex:320-370`, `arXiv:2508.04870`) — Left-side counterexample vs. right-side bound**:
  The proof in `main.tex:333-370` analyzes only the case where `R` misses the target on the right at turnpoint `a^(2m-1)` and catches it on the next right excursion `a^(2m+1)`. Under `0 ≤ v < 1/3`, `a > 1` (the unique positive root of Equation `(7)` at `main.tex:330`, proved via `zigZagPoly_root_gt_one_iff`), and `d ≥ 1`, that right-side bound holds and is proved in `zigZagTillMeeting_right_upper_bound`. However, when the target is on the left (`S`'s side) just past `-a^(2m)` (so `S` misses it and catches it on its next left excursion at `-a^(2m+2)`), `R` cannot wirelessly alert `S` and `S` must first complete its return to meet `R` after `R`'s larger right excursion `a^(2m+1)`. At `v = 0` (`a ≈ 1.6529`, claimed bound `≈ 7.1266`), placing the target on the left at `d = 101/100` already forces `CR > 7.55` (`zigZagTillMeeting_theorem_refuted`), and for arbitrarily large `d = a^(2m) + 1/100` (`m` even) the competitive ratio approaches `≈ 8.6155` (`zigZagTillMeeting_theorem_refuted_large_dist`).
- **Theorem 6 (`main.tex:565-636`, `arXiv:2508.04870`) — Right-side growth `Ω(u^(14/3) log u)` and impossibility for all `f`**:
  The analysis in `main.tex:599-634` evaluates only Subcase 3 (target on the left, missed by `S` with `v_{2m}`, confirmed by `R` with `v_{2m+1}`), where `1 + O(u^(10/3) log u)` holds (`noSpeedAway_left_confirm_upper_bound`, with exact recurrence factor `4^m` refining the paper's `6^m`). On a right-side target whose speed exceeds the previous right-side guess `v_{2m-1}` (`1 / (1 - v) = 2^(f(2m-1)) + 1`), `R` cannot wirelessly notify `S`, so `S` completes its left leg `D_S(m) ~ 2^(f(2m)) T_m`, yielding `CR = Ω(u^(14/3) log u)` for `f_k = 2^k` (`noSpeedAway_theorem_refuted_pow2`). Combining Subcase 2 and Subcase 3 shows that no strictly increasing sequence `f : ℕ → ℕ` with `f 0 = 1` achieves `1 + O(u^(10/3) log u)` (`noSpeedAway_theorem_refuted_any_seq`). For `f_k = 2^k`, the sharp global upper bound across all sides and speeds `0 ≤ v < 1` is `1 + O(u^(14/3) log u)` (`noSpeedAway_true_upper_bound`).
- **Theorem 8 (`main.tex:669-681`, `arXiv:2508.04870`) — Co-location and first-step condition**:
  The proof in `main.tex:675` assumes the algorithm either waits at the origin or makes a first excursion of distance `x > 0` in one direction, and treats the search as single-trajectory. We prove `noKnowledgeToward_colocated_before_detection` showing that every causal two-robot algorithm capturing all `v > 0` targets must keep `S` and `R` co-located prior to detection (otherwise a `v = 2` target prevents simultaneous capture), and formalize the non-Zeno first-step condition explicitly as `HasFirstExcursionOrWaits A.preS`.
- **Theorem 9 (`main.tex:697, 726-831`, `arXiv:2508.04870`) — Unit-distance lower bound and `g_i = f_i = 2^i`**:
  Algorithm `NoKnowledgeAway S/R` initializes `g_0 = 0` in `main.tex:697` while the proof sets `g_i = f_i = 2^i` (`g_0 = 1`) in `main.tex:811`; our formalization uses `f_k = g_k = 2^k` matching the proof (`main.tex:811`). Without a positive lower bound on `d` (standard `d ≥ 1` in linear search), static targets with `0 < d < 1` keep `M = max(d, 1/(1-v)) = 1` while `CR = 1 + 8/d` is unbounded (`noKnowledgeAway_unbounded_small_dist`). For all `d ≥ 1` and `0 ≤ v < 1`, we prove the sharper bound `CR ≤ 1 + 64 M^5` (`noKnowledgeAway_poly_bound`), which implies the stated `1 + O(M^(16/3) log M (log log M)^(3/2))` bound whenever `M ≥ 16` (`noKnowledgeAway_upper_bound`).

## Module Overview

- `Papers.arxiv_2508_04870.Defs`: target kinematics, `1`-Lipschitz `RobotTrajectory`, capture, offline optima `tOptToward`/`tOptAway`, and causal algorithm structures.
- `Papers.arxiv_2508_04870.ZigZag`: Algorithm 2 (`ZigZagTillMeeting`), Equation `(7)` quintic analysis, right-side upper bound, and Theorem 2 refutations.
- `Papers.arxiv_2508_04870.NoDistanceToward`: Algorithms 1 & 3, Theorems 1 & 3, `v > 1` counterexample, and Section 2.1 algorithm comparisons.
- `Papers.arxiv_2508_04870.NoDistanceAway`: `NoDistanceAway S/R` algorithm and Theorem 4.
- `Papers.arxiv_2508_04870.NoSpeedToward`: `NoSpeedToward S/R` algorithm and Theorem 5 (upper and lower bounds).
- `Papers.arxiv_2508_04870.NoSpeedAwayModel`: Theorem 7 lower bound and `NoSpeedAway S/R` `1`-Lipschitz S/R trajectories.
- `Papers.arxiv_2508_04870.NoSpeedAway`: Theorem 6 refutations (`f_k = 2^k` and arbitrary `f`) and sharp positive bounds.
- `Papers.arxiv_2508_04870.NoKnowledge`: Theorem 8 (waiting upper bound, co-location lemma, lower bound), Algorithm `NoKnowledgeAway S/R`, Theorem 9, and small-distance witness.

## Theorem Correspondence

| Paper Claim (`main.tex`) | Status | Lean Declaration (`Papers.arxiv_2508_04870.*`) |
| --- | --- | --- |
| Theorem 1 (Section 2.1.1, `NoDistanceTowardOppositeDirection`, `L203-266`) | Proved (`0 ≤ v ≤ 1`) + `v > 1` witness | `noDistanceTowardOppositeDirection_captures`, `noDistanceTowardOppositeDirection_competitiveRatio`, `noDistanceTowardOptimalSpeed_minimizes`, `noDistanceTowardOppositeDirection_fails_gt_one` |
| Theorem 2 (Section 2.1.2, `ZigZagTillMeeting`, `L320-370`) | **Refuted** + right-side bound | `zigZagTillMeeting_theorem_refuted`, `zigZagTillMeeting_theorem_refuted_large_dist`, `zigZagTillMeeting_refutation_nonvacuous`, `zigZagTillMeeting_right_upper_bound`, `hasDerivAt_zigZagBound`, `zigZagPoly_root_gt_one_iff` |
| Theorem 3 (Section 2.1.3, Waiting Algorithm, `L375-378`) | Proved (`v > 0`) | `waiting_captures`, `waiting_competitiveRatio`, `all_three_algorithms_agree_at_one_third` |
| Theorem 4 (Section 2.2, `NoDistanceAway S/R`, `L417-468`) | Proved (`0 ≤ v < 1`) | `noDistanceAway_captures`, `noDistanceAway_competitiveRatio`, `noDistanceAwayOptimalSpeed_minimizes`, `noDistanceAwayCR_zero` |
| Theorem 5 (Section 3.1, `NoSpeedToward S/R`, `L489-511`) | Proved (all `v ≥ 0`) | `noSpeedToward_upper_bound`, `noSpeedToward_attains_three`, `noSpeedToward_lower_bound`, `noSpeedToward_lower_bound_pos_speed` |
| Theorem 6 (Section 3.2, `NoSpeedAway S/R`, `L565-636`) | **Refuted** + sharp bounds | `noSpeedAway_theorem_refuted_pow2`, `noSpeedAway_theorem_refuted_any_seq`, `noSpeedAway_refutation_nonvacuous`, `noSpeedAway_captures`, `noSpeedAway_left_confirm_upper_bound`, `noSpeedAway_true_upper_bound` |
| Theorem 7 (Section 3.2, `NoSpeedAway S/R` lower bound, `L637-662`) | Proved (`0 ≤ v < 1`) | `noSpeedAway_lower_bound`, `noSpeedAwayCoLocatedAlg` |
| Theorem 8 (Section 4.1, `NoKnowledge` toward model, `L669-681`) | Proved (`v > 0`, non-Zeno) | `noKnowledgeToward_waiting_upper_bound`, `noKnowledgeToward_colocated_before_detection`, `noKnowledgeToward_lower_bound`, `noKnowledgeTowardWaitingAlg_hasFirstExcursionOrWaits` |
| Theorem 9 (Section 4.2, `NoKnowledgeAway S/R`, `L726-831`) | Proved (`d ≥ 1`) + `d < 1` witness | `noKnowledgeAway_captures`, `noKnowledgeAway_poly_bound`, `noKnowledgeAway_upper_bound`, `noKnowledgeAway_unbounded_small_dist` |
