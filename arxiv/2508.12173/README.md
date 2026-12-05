# Carry the Tail in Consensus Protocols (`arXiv:2508.12173`)

Lean 4 formalization of *Carry the Tail in Consensus Protocols* by Suyash Gupta, Dakai Kang, Dahlia Malkhi, and Mohammad Sadoghi (`arXiv:2508.12173`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom or megatheorem axioms.

This formalization proves all sound protocol definitions, safety guarantees (**Lemma 1**, **Lemma 2**, **Corollary 1**, **Theorem 2**), $\rho$-tail-resilience fork-prevention and easy-case guarantees (**Theorem 1**), **Lemma 3** (`lemma:learnall`), a sharp conditional version of **Lemma 4**, the round-robin honest-trio lemma, and **Definition 3** linear view-handover complexity, while formally refuting the literal liveness statements **Lemma 4** (`lemma:voteall`) and **Theorem 3** (Liveness) under all standing hypotheses.

## Source & Attribution

- **Title**: *Carry the Tail in Consensus Protocols*
- **Author(s)**: Suyash Gupta, Dakai Kang, Dahlia Malkhi, Mohammad Sadoghi
- **Copyright**: © Suyash Gupta, Dakai Kang, Dahlia Malkhi, and Mohammad Sadoghi
- **Source**: https://arxiv.org/abs/2508.12173 (`arXiv:2508.12173`); arXiv:2508.12173
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Primitives Reused

This package builds directly on canonical distributed-consensus primitives from `CslibFrontier`:

- `Cslib.Distributed.PartialSynchrony.quorum_inter_notMem` — honest-replica quorum intersection under $n \ge 3f + 1$ and $|F| \le f$.
- `Cslib.Distributed.ByzantineQuorum.thresholdQuorums` and `Cslib.Distributed.ByzantineQuorum.isThresholdDisseminationQuorumSystem_thresholdQuorums_sub` — threshold Byzantine dissemination quorum system instantiation (`isDisseminationQuorumSystem_quorumSize` in `Defs.lean`).
- `Cslib.Distributed.rotatingCoordinator` — round-robin leader schedule (`exists_three_consecutive_honest_leaders` in `TailResilience.lean` and the concrete schedules `leader4`, `leader10`).

## Refuted Key Results

Under all standing assumptions of `arXiv:2508.12173` ($n = 3f + 1$, $|F| \le f$, round-robin `rotatingCoordinator`, and post-GST synchronization), the following compiled liveness claims are formally disproved on standard Lean axioms:

- **Lemma 4 (`lemma:voteall`, `main.tex:1201-1203`, `arXiv:2508.12173`)**: disproved by `Papers.arxiv_2508_12173.refute_lemma_voteall_fin4` (reachable synchronized state on `Fin 4`, $f = 1$, $n = 4$, $F = \{3\}$, $\rho = 3$, zero equivocation, where at honest view $8$ no block `b : Block (Fin 4) Bool` of view $8$ whatsoever satisfies `VotingRule` at all honest replicas) and `Papers.arxiv_2508_12173.refute_liveness_arbitrary_qc_fin10` (infinite $\text{GST} = 0$ trace on `Fin 10`, $f = 3$, $\rho = 9$, where at every honest view $v \ge 1$ no block of view $v$ satisfies `VotingRule` at all honest replicas).
- **Theorem 3 (Liveness, `main.tex:1217-1219`, `arXiv:2508.12173`)**: unconditionally disproved by `Papers.arxiv_2508_12173.refute_liveness_arbitrary_qc_fin10` (infinite $\text{GST} = 0$ `ViewTrace` on `Fin 10`, $f = 3$, $\rho = 9$, ruling out arbitrary QC selection at every honest view $v \ge 1$, with zero honest-leader commits and `¬ SatisfiesLiveness tr`), as well as `Papers.arxiv_2508_12173.refute_liveness_attachMetadata_fin4` (infinite zero-equivocation `ViewTrace` on `Fin 4`, $f = 1$, $\rho = 3$, $\text{GST} = 6$, where no two consecutive valid QCs ever form, zero blocks ever commit, and `¬ SatisfiesLiveness tr`; note that while the trace obeys `AttachMetadata` at view $6$, at views $4k + 6$ for $k \ge 1$ `honBlock4 k` sets `qcBlock = .genesis` rather than `highQC = honBlock4 (k - 1)`).

Downstream results not formalized (depend on refuted Lemma 4): the unconditional proposal-existence subclaim of Theorem 1 (`main.tex:767-790`) for views $y > \mathrm{view}(T) + 1$. The fork-prevention and straggler-resilience guarantees (`rho_tail_resilience_straggler`, `rho_tail_resilience_quorum`, taking explicit lock-lower-bound hypotheses rather than `IsRhoIsolated`) and the easy-case extension guarantee for $y = \mathrm{view}(T) + 1$ (`rho_tail_resilience_easy_case`) are formalized unconditionally, and the sharp conditional version of Lemma 4 (assuming no honest replica voted for a non-extending block during an intervening view) is formalized in `honest_leader_proposes_and_all_vote_of_abstained_gap`.

## Formalization Notes

1. **Carry Rule empty-certificate gap (Lemma 4 at `main.tex:1201-1203` and Theorem 3 at `main.tex:1217-1219`, `arXiv:2508.12173`)**:
   Under the Carry Rule (`main.tex:702-707`), a proposal $B_v$ with $v \le \mathrm{view}(B_v.\mathrm{qc}) + \rho$ must justify every intervening view $u \in (\mathrm{view}(B_v.\mathrm{qc}), v)$ either by extending a view-$u$ block that extends $B_v.\mathrm{qc}$, or by carrying an `empty-cert(u)` of $n - f = 2f + 1$ shares signed on `empty(u)`. Honest replicas only emit an `empty(u)` share when they abstain in view $u$ (`main.tex:666-667`). If even a single honest replica $r$ validly votes in view $u$ for a block $B_u'$ that does not extend $B_v.\mathrm{qc}$ — which can occur with zero equivocation when $u > \mathrm{view}(B_u'.\mathrm{qc}) + \rho$ makes the Carry Rule vacuous while $r$'s lock is still low (`refute_lemma_voteall_fin4`, `refute_liveness_attachMetadata_fin4`), or synchronously at $\text{GST} = 0$ via Byzantine equivocation (`refute_liveness_arbitrary_qc_fin10`) — and the $f$ Byzantine replicas withhold `empty(u)` shares, then at most $2f < 2f + 1$ shares of `empty(u)` exist while no view-$u$ proposal extends $B_v.\mathrm{qc}$. Thus no Carry-Rule-valid block of view $v$ can extend $B_v.\mathrm{qc}$, preventing Lemma 4 and Theorem 3 from holding as stated.
2. **Algorithm 2 pseudocode vs. prose Carry Rule (`main.tex:657, 684, 702-718`, `arXiv:2508.12173`)**:
   In Algorithm 2 (`main.tex:684`), the `if` condition writes `view(B_v.qc) + ρ ≤ v` whereas the prose Carry Rule (`main.tex:702-707`) specifies carrying intervening views whenever $v - x \le \rho$ (i.e., $v \le \mathrm{view}(B_v.\mathrm{qc}) + \rho$). Likewise, Algorithm 2 (`main.tex:657`) states an unguarded voting check `B_v extends highest-vote`, whereas the prose voting rule (`main.tex:702-718`) requires `B_v.qc.view ≥ lock.view` together with Carry-Rule validity. The formalization adopts the intended prose Carry Rule and prose voting rule (`Block.CarryValidIn`, `VotingRule`), which is strictly more permissive than the unguarded check on line 657; both safety and the liveness refutations hold under this prose specification.
3. **Explicit lock-lower-bound hypotheses in Theorem 1 (`rho_tail_resilience_quorum`, `rho_tail_resilience_straggler`)**:
   Neither `rho_tail_resilience_quorum` nor `rho_tail_resilience_straggler` invokes `IsRhoIsolated` directly. Instead, both theorems take `x ≤ T.qcBlock.view` explicitly (repairing the paper's implicit assumption in `main.tex:780` that $T.\mathrm{qc}$ has view at least $x$) together with `x ≤ b.qcBlock.view` for any `CarryValidIn` proposal `b` in $(\mathrm{view}(T), y]$, and prove that `b` must extend `T` rather than asserting unconditional proposal existence for $y > \mathrm{view}(T) + 1$.
4. **Joint non-vacuity and benign liveness**:
   `standing_hypotheses_nonvacuous_fin4`, `standing_hypotheses_nonvacuous_fin7`, and `benign_liveness_unbounded_commits` (in `TailResilience.lean`) verify that the protocol model and standing hypotheses are non-vacuous and admit infinite traces with unboundedly many committed blocks in benign executions.

## Module & Declaration Map

| Paper Item (`main.tex`) | Lean Module | Lean Declaration(s) | Status |
| :--- | :--- | :--- | :--- |
| Authenticated block tree, QCs, Carry Rule, transition system (`§2–§4`, `Alg. 1–2`) | `Defs.lean` | `Block`, `HasValidQC`, `EmptyCert`, `Block.CarryValidIn`, `VotingRule`, `CarryStep`, `CarryReachable`, `CarryInv`, `ViewTrace` | Formalized |
| Definition 1 (Safety & Liveness, `main.tex:182-186`) | `Defs.lean`, `Safety.lean` | `SatisfiesLiveness`, `consensus_safety_trace` | Formalized |
| Definition 2 ($\rho$-Tail-Resilience, `main.tex:190-196`) | `Defs.lean`, `TailResilience.lean` | `IsRhoIsolated`, `rho_tail_resilience_quorum` | Formalized |
| Definition 3 (Linearity, `main.tex:200, 210, 263, 270-271`) | `TailResilience.lean` | `newViewWordCost`, `proposalWordCost`, `viewHandoverWordCost`, `newViewWordCost_honest_le`, `proposalWordCost_direct_le`, `viewHandoverWordCost_le`, `multiViewWordCost_le` | Formalized |
| Lemma 1 (`lem:no-equivocation`, `main.tex:1118-1121`) | `Safety.lean` | `qc_unique_per_view`, `honest_locks_same_view_eq` | Proved |
| Lemma 2 (`lem:no-conflict-cert`, `main.tex:1137-1140`) | `Safety.lean` | `qc_extends_of_consecutive_qc`, `no_conflicting_qc_above_consecutive` | Proved |
| Corollary 1 (`cor:unique-commit`, `main.tex:1155-1157`) | `Safety.lean` | `committed_blocks_non_conflicting` | Proved |
| Theorem 2 (Consensus Safety, `main.tex:1168-1171`) | `Safety.lean` | `consensus_safety`, `consensus_safety_chain`, `consensus_safety_trace` | Proved |
| Theorem 1 ($\rho$-Tail-Resilience & Straggler Resilience, `main.tex:767-790, 826`) | `TailResilience.lean` | `no_emptyCert_of_honest_votes`, `rho_tail_resilience_straggler`, `rho_tail_resilience_quorum`, `rho_tail_resilience_easy_case` | Fork-prevention & easy case proved |
| Lemma 3 (`lemma:learnall`, `main.tex:1190-1198`) | `TailResilience.lean` | `honest_leader_learn_all` | Proved |
| Round-robin honest-trio lemma (`main.tex:1224`) | `TailResilience.lean` | `exists_three_consecutive_honest_leaders` | Proved |
| Sharp conditional Lemma 4 | `TailResilience.lean` | `honest_leader_proposes_and_all_vote_of_abstained_gap` | Proved |
| Non-vacuity & benign liveness | `TailResilience.lean` | `standing_hypotheses_nonvacuous_fin4`, `standing_hypotheses_nonvacuous_fin7`, `benign_liveness_unbounded_commits` | Proved |
| Lemma 4 (`lemma:voteall`, `main.tex:1201-1203`) | `Refutations.lean` | `refute_lemma_voteall_fin4` | **Refuted** |
| Theorem 3 (Liveness, `main.tex:1217-1219`) | `SyncLivenessRefutation.lean`, `Refutations.lean` | `refute_liveness_arbitrary_qc_fin10`, `refute_liveness_attachMetadata_fin4` | **Refuted** |
