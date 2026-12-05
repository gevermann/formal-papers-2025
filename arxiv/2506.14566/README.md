# Anonymous Authentication using Attribute-based Encryption (`arXiv:2506.14566`)

Lean 4 (`v4.36.0`) formalization of the cryptographic constructions, security reductions, and
quantitative anonymity analysis of Nouha Oualha, *Anonymous Authentication using Attribute-based
Encryption* (`arXiv:2506.14566`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Anonymous Authentication using Attribute-based Encryption*
- **Author(s)**: Nouha Oualha
- **Copyright**: Copyright © 2025 Nouha Oualha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.14566 (`arXiv:2506.14566`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live under `namespace Papers.arxiv_2506_14566` and are re-exported by
`Papers/arxiv_2506_14566.lean`:

| Module | Source sections (`main.tex`) | Key definitions & proved theorems |
| :--- | :--- | :--- |
| `Papers/arxiv_2506_14566/Defs.lean` | §3.1 Eqs. (1)–(11) (`L59–123`), §4.2 (`L147–152`), §4.3 (`L154–163`) | `BilinearPairingParams` (bridged from `Cslib.Crypto.PairingGroupFamily`), `LabeledMSP` (bridged via `satisfies_iff_mspAccepts` to `Cslib.Circuits.MonotoneSpanProgram`), `MonotoneFormula.toLabeledMSP` (`toLabeledMSP_entries`, `toLabeledMSP_satisfies_iff`), Waters `setup`, `keyGen`, `keyEncap`, `keyEncapStar`, `keyDecap`, upstream `DDHAssumption`, `DBDHAssumption`, `symmetric_pairing_not_ddh` |
| `Papers/arxiv_2506_14566/ABKEM.lean` | §3.1 Eqs. (6)–(11), §4.3, §5.1 (`L203–204`) | `keyDecapWithWitness_keyEncapStar`, `keyDecap_keyEncapStar_eq_some`, `keyDecap_keyEncapStar_eq_of_satisfies`, `watersKEM` & `watersKEM_correct` (`Cslib.Crypto.KEM.Correct`), `shareVector_unauthorized_privacy`, `advantage_uniformBind_le_of_eq_on_good`, `abkem_unauthorized_advantage_le_dbdh` (asymmetric-pairing DBDH reduction with loss `2 * (1 + n) / q`) |
| `Papers/arxiv_2506_14566/AuthProtocol.lean` | §4.4 (`L165–199`), §5.2 (`L206–215`) | `literal_keyAgreement_iff_eq`, `literal_keyAgreement_ne_of_ne_one`, `literal_keyAgreement_false` (concrete `ZMod 5` counterexample to literal `B = g₂^b`), `public_z_bypass_breaks_auth`, repaired protocol `repaired_keyAgreement_correct` & `keyConfirmation_correct`, `unauthorized_dhKey_recovers_abkemKey`, `standalone_mitm_server_impersonation`, `mitm_redirect_distinct_transcript`, `replay_transcript_distinct_of_ne`, `server_challenge_collision_prob`, `user_partialKey_collision_prob` |
| `Papers/arxiv_2506_14566/ForwardSecrecy.lean` | §4.1 (`L133`), §4.4 (`L178`), §5.2 (`L213`) | `fullCompromiseFS_advantage_le_dbdh` (symmetric-pairing DBDH forward secrecy under full compromise of `(a, b₀, mpk, msk)` with loss `3 / q`), `targetGroupFS_advantage_eq_ddh` (zero-loss fixed-group DDH equivalence in `G_T`), `targetGroupECDHE_forwardSecrecy_of_ddh` & `targetGroupECDHEProb_forwardSecrecy_of_ddh` (asymptotic uniform-PPT `KeyExchange.EavSecure`) |
| `Papers/arxiv_2506_14566/Anonymity.lean` | §5.3 (`L217–226`) | `anonymitySet`, `HasRAnonymity`, `userKeyConfirmResponse_eq_of_mem_anonymitySet`, `authTranscriptDist_eq_of_mem_anonymitySet`, `joint_user_transcript_independent`, `r_anonymity_identification_prob_le_inv_card`, `r_anonymity_identification_prob_le` (`≤ 1 / r`), `constant_identifier_prob_eq`, `singleton_anonymitySet_full_identification`, and unconditional non-degenerate witnesses `nonvacuity_andOr_policy_system` and `nonvacuity_security_reductions` |

## Upstream Libraries Reused

This formalization directly reuses canonical cryptographic and algebraic carriers from `Cslib`,
`CslibFrontier`, and `Mathlib`:

- `Cslib.Crypto.PairingGroupFamily` (`CslibFrontier.Crypto.Computational.Pairing`)
- `Cslib.Crypto.PairingGroupFamily.DecisionBDH`, `dbdhRealExperiment`, `dbdhRandomExperiment`,
  `dbdhAdvantage`, and `not_ddh_of_symmetric`
  (`CslibFrontier.Crypto.Computational.Pairing.Assumptions`)
- `Cslib.Crypto.PrimeOrderGroupFamily.DDH`, `ddhRealExperiment`, `ddhRandomExperiment`, and
  `ddhAdvantage` (`CslibFrontier.Crypto.Computational.DiffieHellman`)
- `Cslib.Crypto.KeyExchange`, `PrimeOrderGroupFamily.dhKeyExchange`, `dhKeyExchangeProb`,
  `DDH.dhKeyExchange_eavSecure_ideal`, and `DDH.dhKeyExchangeProb_eavSecure`
  (`CslibFrontier.Crypto.Computational.KeyExchange`)
- `Cslib.Crypto.KEM` and `Cslib.Crypto.KEM.Correct`
  (`CslibFrontier.Crypto.Computational.Encryption.KEM`)
- `Cslib.Circuits.MonotoneSpanProgram`, `Accepts`, `accepts_mono`, `not_accepts_empty`, and
  `exists_nullVector_of_not_accepts`
  (`CslibFrontier.Computability.Circuit.SpanProgram.Basic`)
- `Cslib.Probability.PMF.uniformOfFintype` and `uniformOfFintype_bind_equiv`
  (`Cslib.Probability.PMF`, `CslibFrontier.Probability.PMF.Uniform`)

## Formalization Notes

1. **Key-agreement partial key in Section 4.4 (`main.tex:178`, `arXiv:2506.14566`):**
   Section 4.4 states that the server encapsulates $K = mpk_2^s = e(g_1, g_2)^{as} \in G_T$ via
   `CP-ABKEM*` (retaining $s$), the user selects $b \in \mathbb{Z}_p$ and computes $B = g_2^b \in
   G_2$, and both parties obtain the shared Diffie–Hellman key $K_{\mathrm{DH}} = K^b = B^s$. In
   general pairing groups, $K^b \in G_T$ and $B^s \in G_2$ reside in different groups; moreover,
   even when $G_1 = G_2 = G_T = \mathbb{Z}_p$ with $e(x, y) = xy$ and $g_1 = g_2 = 1$,
   `Papers.arxiv_2506_14566.literal_keyAgreement_iff_eq` shows that $b \cdot K = s \cdot (b \cdot
   g_2)$ holds if and only if $(a - 1) s b = 0 \pmod p$, failing whenever $a \neq 1$, $s \neq 0$,
   and $b \neq 0$ (`Papers.arxiv_2506_14566.literal_keyAgreement_ne_of_ne_one`, with concrete
   `ZMod 5` witness `Papers.arxiv_2506_14566.literal_keyAgreement_false`). Substituting the
   public ciphertext element $z = g_2^s$ on the user side to match $B^s = g_2^{bs}$ would bypass
   attribute decapsulation entirely (`Papers.arxiv_2506_14566.public_z_bypass_breaks_auth`).

   The sharp repair uses the public master key component $mpk_2 = e(g_1, g_2)^a \in G_T$ and sets
   $B = mpk_2^b \in G_T$ (`Papers.arxiv_2506_14566.userPartialKey`). Under this formulation,
   exact key agreement $K^b = B^s = e(g_1, g_2)^{asb}$ holds for every authorized user
   (`repaired_keyAgreement_correct`, `keyConfirmation_correct`), unauthorized DH key computation
   for any $b \neq 0$ reduces algebraically to recovering the ABKEM key $K$
   (`unauthorized_dhKey_recovers_abkemKey`), and forward secrecy holds under both DBDH
   (`fullCompromiseFS_advantage_le_dbdh`) and target-group DDH
   (`targetGroupFS_advantage_eq_ddh`, `targetGroupECDHEProb_forwardSecrecy_of_ddh`).

2. **DDH and symmetric pairings in Section 4.2 (`main.tex:150-151`, `arXiv:2506.14566`):**
   Section 4.2 states DBDH over a symmetric pairing $e : G \times G \to G_T$ alongside DDH in a
   prime-order group $G$. In any symmetric pairing group ($G_1 = G_2$), the pairing itself decides
   DDH in the source group $G$ (`Papers.arxiv_2506_14566.symmetric_pairing_not_ddh`, recalling
   `Cslib.Crypto.PairingGroupFamily.not_ddh_of_symmetric`). Operating the repaired ephemeral
   Diffie–Hellman exchange in the target group $G_T$ (or over an asymmetric pairing) avoids this
   obstruction.

3. **Group notation and scope:**
   To interoperate directly with `Cslib.Crypto.PairingGroupFamily`, prime-order groups are written
   additively as `ZMod p`-modules (`a • g` for $g^a$, `u + v` for $u \cdot v$, `u - v` for
   $u / v$). Section 6 (the Charm/Python OpenID Connect demonstrator) and Section 7 (qualitative
   deployment and revocation discussion) contain no mathematical claims beyond the formalized
   protocol and are outside the scope of the Lean proofs.
