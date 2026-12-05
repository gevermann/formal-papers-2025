# QADR: A Scalable, Quantum-Resistant Protocol for Anonymous Data Reporting

Lean 4 formalization of the mathematical model, protocol correctness, security analysis,
combinatorial collision probabilities, multi-round rerun model, and asymptotic complexity results
from Nilesh Vyas and Konstantin Baier, *"QADR: A Scalable, Quantum-Resistant Protocol for Anonymous
Data Reporting"* (`arXiv:2511.15272`).

## Source & Attribution

- **Title**: *QADR: A Scalable, Quantum-Resistant Protocol for Anonymous Data Reporting*
- **Author(s)**: Nilesh Vyas, Konstantin Baier
- **Copyright**: Copyright © 2025 Nilesh Vyas, Konstantin Baier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.15272 (`arXiv:2511.15272`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Contents |
| --- | --- |
| [`Papers/arxiv_2511_15272.lean`](Papers/arxiv_2511_15272/) | Umbrella re-export of all submodules |
| [`Defs.lean`](Papers/arxiv_2511_15272/Defs.lean) | XOR words (`ZMod 2`), slot vectors, masking/aggregation, collision structures, Definitions 1–2 (`SenderAnonymous`, `Unlinkable`), cost/latency functions |
| [`Protocol.lean`](Papers/arxiv_2511_15272/Protocol.lean) | Pairwise pad cancellation, slot reservation outcomes, random SRM non-cancellation, consolidation, Data Submission recovery, validation flags |
| [`Security.lean`](Papers/arxiv_2511_15272/Security.lean) | QKD-OTP perfect unlinkability and sender anonymity, hybrid QS-PRF reduction, anonymity-set partitioning, collision `k`-anonymity, Shannon entropy loss, oblivious shuffle |
| [`CollisionProb.lean`](Papers/arxiv_2511_15272/CollisionProb.lean) | Exact single-round collision probability and exact closed-form collision-structure formula (Appendix A.1–A.3) |
| [`MultiRound.lean`](Papers/arxiv_2511_15272/MultiRound.lean) | Two-round rerun probability factorization, `n = 5, m = 10` worked example, and Case-1 arithmetic discrepancy witnesses |
| [`Complexity.lean`](Papers/arxiv_2511_15272/Complexity.lean) | Asymptotic bandwidth (`Θ(n²)` vs `Θ(n⁴)`), key consumption, shuffle key reduction (`2 / (r + 2)`), latency (`O(1)` vs `Θ(n)`), Figure 4 crossover (`n ≥ 7`) |
| [`NonVacuity.lean`](Papers/arxiv_2511_15272/NonVacuity.lean) | Concrete non-degenerate joint witnesses on `n = 5, m = 10, l = 4` |

All declarations live in `namespace Papers.arxiv_2511_15272`.

## Main Formalized Results

All line references below refer to `main.tex` (`arXiv:2511.15272`).

### Definitions & Protocol Mechanics (Sections IV–V)

- **Security Definitions 1–2 (`main.tex:151-159`)**: `SenderAnonymous` (posterior distribution
  equals uniform prior via `Cslib.Probability.PMF.posteriorDist`) and `Unlinkable` (statistical
  closeness of transcript distributions under honest-set permutations via
  `Cslib.Probability.PMF.StatisticallyClose`).
- **Pairwise XOR Pad Cancellation (Eqs. (1)–(6), (9)–(10), `main.tex:105,188-209,253-263`)**:
  `aggregateVectors_maskedVector`, `aggregateVectors_maskedVector_xorWord`,
  `aggregateVectors_maskedVector_slotVector`, `aggregate_slotReservation`.
- **Slot Reservation Outcomes & SRM Collision Non-Cancellation (`main.tex:211-237`)**:
  `aggregate_slot_empty`, `aggregate_slot_singleton`, `aggregate_slot_pair`,
  `pair_collision_ne_zero`, `pair_collision_ne_left`, `pair_collision_ne_right`,
  `prob_collision_sum_eq_zero` (`(2 ^ l : ℝ)⁻¹`), and `prob_collision_sum_eq_self` (`(2 ^ l : ℝ)⁻¹`).
- **Consolidation, Data Submission & Validation Flags (Section V.B–C, `main.tex:239-278`)**:
  `occupiedSlots_eq_image`, `consolidatedOrder_strictMono`, `dataSubmission_slot_eq`,
  `dataSubmission_participant_msg`, `dataSubmission_allFlagsValid`, and
  `not_allFlagsValid_of_corrupted`.

### Security & Anonymity Analysis (Section VI)

- **Information-Theoretic QKD-OTP Security (Section VI.A & VI.D, `main.tex:285-290,374-376`)**:
  `qadrOtpViewPMF_eq_of_honest_sum_eq`, `qadrOtp_unlinkable` (`Unlinkable ... 0`), and
  `qadrOtp_senderAnonymous` (`SenderAnonymous`).
- **Computational Hybrid QS-PRF Security (Section VI.A, `main.tex:287-291`)**:
  `multiPad_hybrid_advantage_le` and `qadrHybrid_unlinkability_advantage_le` (advantage bounded by
  `2 · (|H| - 1) · ε` against any `ε`-secure `Cslib.Crypto.PRG.Generator`).
- **Anonymity-Set Partitioning & Collision Structure Identities (Section VI.B.1, Eq. (11),
  `main.tex:297-318`)**: `successfulParticipants_union_collidingParticipants`,
  `successfulParticipants_disjoint_collidingParticipants`, `nonzeroSlots_eq_occupiedSlots`,
  `sum_mul_collisionStructure_eq`, `card_occupiedSlots_eq_sum_collisionStructure`,
  `card_successfulParticipants_eq`, `card_collidingParticipants_eq_sub`,
  `card_collidingParticipants_eq_sum`.
- **Collision `k`-Anonymity & Shannon Entropy Quantification (Section VI.B.2, Eqs. (12)–(14),
  `main.tex:319-340`)**: `collision_sum_posterior_uniform`, `roundTwo_partition_unlinkable`,
  `initialEntropy_eq` (`H_initial = log₂ n`), `collidingEntropy_eq` (`H_final = log₂ (n - c₁)`),
  `anonymityInformationGain_eq` (`I_gain = log₂ (n / (n - c₁))`),
  `anonymityInformationGain_nonneg_and_eq_zero_iff`, and `guessingProb_le_colliding`.
- **Verifiable Oblivious Shuffle Mitigation (Section VI.C, `main.tex:342-353`)**:
  `obliviousShuffle_unlinkable` and `obliviousShuffle_slot_uniform`.

### Combinatorial Collision Probability & Multi-Round Model (Section VII.A & Appendix A)

- **Single-Round Collision Probability (Eq. (15), `main.tex:386-390`)**:
  `card_injective_assignments`, `descFactorial_div_pow_eq_prod`, and `prob_atLeastOneCollision_eq`
  (`P_coll(n, m) = 1 - ∏_{k=1}^{n-1} (1 - k / m)`).
- **Exact Collision-Structure Probability (Eqs. (16), (20)–(21), `main.tex:391-397`,
  Appendix A.1–A.2, `main.tex:494-521`)**: `card_finpartition_with_profile`
  (`W_partition(n, c⃗) = n! / ∏_{k=1}^n (k!)^{c_k} c_k!`), `card_slot_embeddings`
  (`W_placement(m, j) = m! / (m - j)!`), `card_assignments_with_collisionStructure`,
  `prob_collisionStructure`, and `prob_collisionStructure_noCollision`.
- **Multi-Round Rerun Factorization & Worked Example (Eqs. (22)–(23), `main.tex:399-401`,
  Appendix A.3–A.4, `main.tex:523-554`)**: `twoRound_joint_prob_eq`,
  `example_round1_prob` (`63 / 125`), `example_round2_prob` (`5 / 6`), and
  `example_twoRound_joint_prob` (`21 / 50`).

### Scalability, Latency & Benchmark Analysis (Section VII.B & Figure 4)

- **Bandwidth & Key Consumption (Eqs. (17)–(19), `main.tex:428-455,472-476`)**:
  `apmtBulkCost_isTheta` (`Θ(n⁴)`), `qadrBandwidthCost_isTheta` (`Θ(n²)`),
  `qadrKeyCost_isTheta` (`Θ(n²)`), `qadrShuffleKeyCost_isBigO` (`O(n²)`),
  `qadrShuffleKeyCost_lt_qadrKeyCost`, `qadrShuffleKeyCost_div_qadrKeyCost` (`2 / (r + 2)`),
  `qadrBandwidthCost_isLittleO_apmtBulkCost`, `qadrKeyCost_isLittleO_apmtBulkCost`, and
  `eventually_qadrTotalCost_lt_apmtBulkCost`.
- **Setup Latency (Section VII.B.1, `main.tex:456-462`)**: `qadrSetupLatency_isBigO_one` (`O(1)`),
  `apmtBulkLatency_isTheta_id` (`Θ(n)`), and `qadrSetupLatency_isLittleO_apmtBulkLatency`.
- **Figure 4 Concrete Crossover (`main.tex:422-426,454`)**: `benchmark_qadr_lt_apmt` proves that
  for the Figure 4 parameters (`β = 16`, `l_srm = 256`, `l_mes = 1024`, `γ = 3`, `r = 3`,
  `λ = 256`), QADR's total bandwidth + key consumption is strictly less than APMT's for every
  `n ≥ 7`.

### Non-Vacuity Witnesses

- `witness_protocol_end_to_end`, `witness_security_unlinkability_and_anonymity`, and
  `witness_partition_and_entropy` instantiate all protocol, security, partitioning, and entropy
  hypotheses simultaneously on concrete non-degenerate parameters (`n = 5`, `m = 10`, `l = 4`,
  `|H| = 3`).

## Scope

All theoretical definitions, security proofs, combinatorial formulas, multi-round probability
models, asymptotic complexity bounds, and analytical benchmark comparisons in `arXiv:2511.15272`
are formalized under standard Lean axioms. Empirical Monte Carlo Python simulation charts
(Section VII.A.2, Figures 2–3, `main.tex:405-419`) are experimental plots rather than formal
mathematical claims and are outside the scope of this formalization.

## Formalization Notes

- **Two-round worked example arithmetic (`main.tex:401,552`,
  `arXiv:2511.15272`)**: The Automated Rerun specification (`main.tex:231`) and the multi-round
  model (`main.tex:399,526`) define the Round-2 parameters after Round-1 structure `c⃗` with
  `j = ∑_{k=1}^n c_k` occupied slots as `n' = n - c₁` and `m' = m - j` (colliding participants
  select from slots that were empty in Round 1). For the worked example `n = 5, m = 10` with
  `c⃗ = (3, 1, 0, 0, 0)`, we have `c₁ = 3` and `j = 4`, so `n' = 2` and `m' = 10 - 4 = 6`
  (`main.tex:543`), yielding Round-1 probability `63 / 125 = 0.504` (`example_round1_prob`),
  Round-2 conditional probability `5 / 6 ≈ 0.833` (`example_round2_prob`, matching
  `main.tex:545-547`), and joint probability `(63 / 125) · (5 / 6) = 21 / 50 = 0.42`
  (`example_twoRound_joint_prob`, matching the final value `0.42` in `main.tex:552`).
  Two minor arithmetic slips appear in the source prose:
  1. Section VII.A.1 (`main.tex:401`) writes `m' = 7`, conditional success probability `≈ 85.7%`,
     and joint probability `0.504 × 0.857 ≈ 0.432`, which corresponds to `m - c₁ = 7` (recycling
     the colliding slot) rather than `m - j = 6` as defined at `main.tex:399`.
  2. Appendix A.4.3 (`main.tex:552`) writes `0.504 × (6 / 7) ≈ 0.42`, combining the `m' = 7`
     fraction `6 / 7` (whose product with `63 / 125` is `54 / 125 = 0.432 ≠ 21 / 50`) with the
     `m' = 6` joint probability `0.42`.
  Both the exact `m' = m - j = 6` formulas and the comparison against the `m' = 7` numbers are
  proved in `Papers.arxiv_2511_15272.formalization_note_round2_slots_ne_seven`,
  `Papers.arxiv_2511_15272.formalization_note_round2_prob_discrepancy`, and
  `Papers.arxiv_2511_15272.formalization_note_recycled_slot_comparison`.
