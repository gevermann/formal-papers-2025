# Formalization of `arXiv:2512.17613` (`E2E-PQ-EVot`)

Lean 4 (`v4.36.0`) formalization of the post-quantum end-to-end verifiable e-voting protocol
`E2E-PQ-EVot`, its multivariate quadratic (`MQ`, `MQE`, `MQS`) building blocks, end-to-end
verifiability properties, security theorems (Theorems 1–5), Section 5 complexity counts, and
unconditional non-degenerate witnesses over $\mathbb{F}_2$ and `Fin 3` candidates.

## Source & Attribution

- **Title**: *A Post-Quantum Secure End-to-End Verifiable E-Voting Protocol Based on Multivariate Polynomials*
- **Author(s)**: Vikas Srivastava, Debasish Roy, Sihem Mesnager, Nibedita Kundu, Sumit Kumar Debnath, Sourav Mukhopadhyay
- **Copyright**: Copyright © 2025 Vikas Srivastava, Debasish Roy, Sihem Mesnager, Nibedita Kundu, Sumit Kumar Debnath, Sourav Mukhopadhyay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.17613 (`arXiv:2512.17613`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Declarations Reused

All cryptographic primitives, probability semantics, games, and quadratic maps are built directly on
canonical upstream declarations from `CslibFrontier` and `Mathlib`:

- `Cslib.MultivariateQuadraticMap` (`CslibFrontier.Foundations.LinearAlgebra.MultivariateQuadratic`)
- `Cslib.Crypto.Commitment.Scheme`, `BindingCollision`, `hidingExperiment`, `bindingExperiment`,
  `PerfectlyHidingAt` (`CslibFrontier.Crypto.Computational.Commitment.Scheme`)
- `Cslib.Crypto.Signature.Scheme`, `Forger`, `eufCmaExperiment`
  (`CslibFrontier.Crypto.Computational.Signature.Scheme`)
- `Cslib.Crypto.PKE`, `PKE.cpaExperiment`
  (`CslibFrontier.Crypto.Computational.Encryption.Scheme`)
- `Cslib.Crypto.inversionExperiment` (`CslibFrontier.Crypto.Game.Inversion`)
- `Cslib.Crypto.Experiment`, `Experiment.advantage`, `Experiment.succProbability`,
  `Cslib.Crypto.distAdvantage`, `Cslib.Crypto.TwoStage`, `Cslib.Crypto.Negligible`
  (`CslibFrontier.Crypto.Game.Experiment`, `CslibFrontier.Crypto.Negligible.Basic`)
- `Cslib.Probability.ProbComp`, `Cslib.Probability.ProbOracleComp`, `OracleComp.pi`,
  `ProbOracleComp.simulate`, `ProbOracleComp.runLog`, `ProbOracleComp.IsQueryBounded`
  (`CslibFrontier.Languages.Probabilistic.{Basic,Vector,Oracle.Run,Oracle.RunState,Oracle.Substitution}`)
- `AffineEquiv` (`Mathlib.LinearAlgebra.AffineSpace.AffineEquiv`) and `ZMod`
  (`Mathlib.Algebra.Field.ZMod`)

## Module Organization

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2512_17613` | Umbrella module re-exporting the entire formalization. |
| `Papers.arxiv_2512_17613.MQPrimitives` | Inhomogeneous `MQSystem F n m`, affine masking `L ∘ F ∘ T`, MQ inversion game, `MQE`/`MQS` trapdoors, and deterministic-PKE IND-CPA impossibility. |
| `Papers.arxiv_2512_17613.Protocol` | Five phases of `E2E-PQ-EVot`, E2E verifiability (`castAsIntended_correct`, `recordedAsCast_correct`, `talliedAsRecorded_correct`), and Section 5 cost/storage formulas. |
| `Papers.arxiv_2512_17613.MaliciousPO` | **Theorem 1** (`main.tex:283-299`): exact black-box reduction from malicious `Poll-Officer` guessing to commitment hiding. |
| `Papers.arxiv_2512_17613.MaliciousCCAndVC` | **Theorem 2** (`main.tex:301-306`, malicious `Count-Center`) and **Theorem 3** (`main.tex:309-314`, malicious `Vot-Center` MQ-inversion, IND-CCA2/IND-CPA ballot confidentiality, and omission detection). |
| `Papers.arxiv_2512_17613.MaliciousVoterAndOutsider` | **Theorem 4** (`main.tex:317-323`): ticket EUF-CMA eligibility, replay non-reusability, invalid-ballot rejection, fresh and `Q`-query one-more oblivious-signature unforgeability. |
| `Papers.arxiv_2512_17613.CollusionSecurity` | **Theorem 5** (`main.tex:325-331`): collusion MQ-inversion, ticket-backed unforgeability, full-turnout fake-ballot detection, and abstention-gap counterexample. |
| `Papers.arxiv_2512_17613.Witnesses` | Unconditional non-degenerate intended-domain witnesses over `ZMod 2` and `Fin 3` candidates. |

## Statement-by-Statement Correspondence

Every compiled mathematical definition, protocol claim, security theorem, and cost formula in
`main.tex` (`arXiv:2512.17613`) is formalized under
`namespace Papers.arxiv_2512_17613`:

| Source Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| MQ system, affine masking & MQ problem (`§2.2, §3.2`, L134–163, L199–201) | `MQSystem`, `MQSystem.composeAffine_eval`, `MQSystem.isSolution_shiftTarget_iff`, `mqInversionExperiment`, `eval_mqInversionExperiment` |
| `MQE` & `MQS` trapdoor correctness (`§2.2`, L137–163) | `MQEncryptionTrapdoor.decrypt_encrypt`, `MQEncryptionTrapdoor.toPKE_correct`, `MQSignatureTrapdoor.verify_sign_mem_support`, `MQSignatureTrapdoor.toSignatureScheme_correct` |
| Protocol phases & E2E verifiability (`§2.1, §3`, L121–132, L218–277) | `PQEVot.registration_correct`, `PQEVot.obliviousSign_correct`, `PQEVot.castAsIntended_correct`, `PQEVot.recordedAsCast_correct`, `PQEVot.talliedAsRecorded_correct`, `PQEVot.publicVerifyTally_eq_true_iff` |
| **Theorem 1** — Malicious `Poll-Officer` (`§4`, L283–299) | `eval_hidingExperiment_false_eq_poCandidateGuess`, `succProbability_hidingExperiment_true_eq_inv`, `theorem_1_malicious_po_advantage_eq`, `theorem_1_malicious_po_abs_eq`, `theorem_1_malicious_po_perfect_hiding`, `theorem_1_malicious_po_negligible`, `PQEVot.theorem_1_malicious_po_security` |
| **Theorem 2** — Malicious `Count-Center` (`§4`, L301–306) | `PQEVot.theorem_2_cc_identity_privacy`, `PQEVot.theorem_2_cc_malicious_tally_detected`, `PQEVot.theorem_2_cc_honest_ballot_counted` |
| **Theorem 3** — Malicious `Vot-Center` (`§4`, L309–314) | `PQEVot.theorem_3_vc_mq_inversion_reduction`, `PQEVot.theorem_3_vc_mq_inversion_negligible`, `PQEVot.theorem_3_vc_ballot_confidentiality_cca`, `PQEVot.theorem_3_vc_ballot_confidentiality_negligible`, `PQEVot.theorem_3_vc_ballot_confidentiality_cpa`, `PQEVot.theorem_3_vc_omission_detection` |
| **Theorem 4** — Malicious Outside User / Inside Voter (`§4`, L317–323) | `PQEVot.theorem_4_eligibility_ticket_unforgeability`, `PQEVot.theorem_4_eligibility_ticket_negligible`, `PQEVot.theorem_4_ticket_non_reusability`, `PQEVot.theorem_4_vc_no_double_ballot`, `PQEVot.theorem_4_invalid_ballot_rejected`, `theorem_4_fresh_oblivious_forgery_reduction`, `oneMore_pigeonhole_dichotomy`, `theorem_4_one_more_oblivious_forgery_bound`, `theorem_4_one_more_oblivious_forgery_negligible` |
| **Theorem 5** — Collusion Attacks (`§4`, L325–331) | `PQEVot.theorem_5_collusion_mq_inversion_reduction`, `PQEVot.theorem_5_collusion_mq_inversion_negligible`, `PQEVot.theorem_5_collusion_ticket_unforgeability`, `PQEVot.theorem_5_collusion_ticket_negligible`, `PQEVot.theorem_5_collusion_full_turnout_ballot_stuffing_detected`, `PQEVot.theorem_5_collusion_abstention_stuffing_counterexample` |
| Performance & storage counts (`§5`, Tables 1–2, L333–370) | `preparation_cost`, `registration_cost`, `voting_cost`, `verification_cost`, `tally_cost`, `voteStorage`, `totalAuthorityKeyStorage_gt_publicParamStorage` |
| Non-degenerate intended-domain witnesses | `witnessMQSystem_nontrivial`, `witnessMQEncryptionTrapdoor_toPKE_correct`, `witness_deterministic_pke_breaks_cpa`, `witnessMQSignatureTrapdoor_toSignatureScheme_correct`, `witnessPQEVot_correct`, `witness_e2e_election_fin3`, `witness_theorem_1_perfect_hiding_fin3`, `witness_theorem_5_abstention_flips_tie` |

## Formalization Notes

During formal verification of `arXiv:2512.17613` (`main.tex`), we
identified and formally analyzed the following mathematical nuances in the source preprint, proving
both explicit counterexamples and sharp repaired formulations under standard Lean axioms:

1. **Theorem 5 — Fake-ballot injection under partial turnout (`main.tex:325-331`, esp. `main.tex:329`)**:
   In the proof of Theorem 5, the preprint argues that colluding `(PO, VC, CC)` cannot inject fake
   ballots into the tally because `RC` publishes all certified pseudonyms and holds `sk_{S_RC}`.
   However, under the protocol's literal Verification Phase (`main.tex:264`, publishing only the
   encrypted ballot `B_j^u` on the Bulletin Board without `Ticket(V_u) = (v_p, s_p)`) and Tally
   Phase (`main.tex:270-274`, checking only `sk_{E_CC}` decryption and `PO`'s oblivious signature),
   whenever at least one registered voter abstains (`bulletinBoard.length < certifiedPseudonyms.length`),
   colluding `(PO, VC, CC)` holding `sk_{S_PO}` can fabricate a valid ballot `bFake` for any
   candidate and prepend it to the Bulletin Board without failing any honest voter's
   recorded-as-cast check, without exceeding `RC`'s certified-pseudonym count, and while passing
   `publicVerifyTally` with a strictly altered tally.
   - *Formal counterexample*: `Papers.arxiv_2512_17613.PQEVot.theorem_5_collusion_abstention_stuffing_counterexample`
     (instantiated concretely on a `3`-registered-voter, `3`-candidate election flipping a `1–1`
     tie to `2–1` in `Papers.arxiv_2512_17613.witness_theorem_5_abstention_flips_tie`).
   - *Sharp repairs proved*: (i) under full turnout (`honestBallots.length = certifiedPseudonyms.length`),
     any injected fake ballot strictly overflows `RC`'s published pseudonym count
     (`Papers.arxiv_2512_17613.PQEVot.theorem_5_collusion_full_turnout_ballot_stuffing_detected`);
     (ii) if public auditing checks `RC`-signed tickets, forging a ticket for an abstaining or
     unregistered voter reduces identically to EUF-CMA security of `sigRC`
     (`Papers.arxiv_2512_17613.PQEVot.theorem_5_collusion_ticket_unforgeability`,
     `Papers.arxiv_2512_17613.PQEVot.theorem_5_collusion_ticket_negligible`).

2. **Deterministic `MQE` sketch vs. IND-CCA assumption and input-dimension slip (`main.tex:142-147`)**:
   At `main.tex:142`, encryption writes the plaintext as $\mathbf{x} \in \mathbb{F}_q^m$ rather
   than $\mathbb{F}_q^n$ (contradicting $\mathcal{T} : \mathbb{F}_q^n \to \mathbb{F}_q^n$ at
   `main.tex:140` and decryption output $\mathbf{x} \in \mathbb{F}_q^n$ at `main.tex:145`), and
   sketches deterministic evaluation $\mathbf{y} = \mathcal{P}(\mathbf{x})$ while assuming IND-CCA
   security at `main.tex:147`. In `Papers.arxiv_2512_17613.deterministic_pke_cpaAdvantage_eq_one`
   (witnessed on a nonlinear Feistel trapdoor over $\mathbb{F}_2^3$ in
   `Papers.arxiv_2512_17613.witness_deterministic_pke_breaks_cpa`), we prove that any correct
   deterministic `PKE` admitting two distinct messages has IND-CPA advantage `1`. Accordingly,
   `MQEncryptionTrapdoor` uses plaintext space $\mathbb{F}_q^n$, while `PQEVot` is parameterized
   over general probabilistic `Cslib.Crypto.PKE` schemes so that Theorem 3's IND-CCA2 and IND-CPA
   reductions hold faithfully.

3. **Minor polarity and table discrepancies (`main.tex:322, 350, 365`)**:
   - In the proof of Theorem 4 (`main.tex:322`), the text writes that `PO` checks whether the
     ticket is already in its database and "if it is not, `PO` aborts," inverting the Voting Phase
     rule (`main.tex:245`, which aborts when the ticket *is* already in the database). The
     formalization follows `main.tex:245` (`PQEVot.acceptTicketStep`,
     `PQEVot.theorem_4_ticket_non_reusability`).
   - In Table 1 (`main.tex:350`), the Verification Phase row prints $T_{\mathrm{dec}} + T_{\mathrm{sig}}$,
     whereas the Verification Phase specification (`main.tex:264`) and cost derivation
     (`main.tex:337`) perform one `MQE.Dec` and one `MQS.Ver` (`verification_cost`).
   - In Table 2 (`main.tex:365`), the size of `pp` lists
     $4|\mathrm{SK\text{-}E}| + 4|\mathrm{PK\text{-}E}| + 4|\mathrm{SK\text{-}S}| + 4|\mathrm{PK\text{-}S}|$
     (total authority key storage across all four authorities), whereas `main.tex:224` defines `pp`
     as containing only the eight public keys and `P` (`totalAuthorityKeyStorage_gt_publicParamStorage`).
