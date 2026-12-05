# SLIE: A Secure and Lightweight Cryptosystem for Data Sharing in IoT Healthcare Services

Lean 4 (`v4.36.0`) formalization of the mathematical access-control, time-bound key-expiry, and
Wildcard Key Derivation Identity-Based Encryption (WKD-IBE) framework of **SLIE**
(`arXiv:2510.14708`, accepted at ICSOC 2025), built on `Mathlib`, `Cslib`, and `CslibFrontier`
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *SLIE: A Secure and Lightweight Cryptosystem for Data Sharing in IoT Healthcare Services*
- **Author(s)**: Ha Xuan Son, Nguyen Quoc Anh, Phat T. Tran-Truong, Le Thanh Tuan, Pham Thanh Nghiem
- **Copyright**: Copyright © 2025 Ha Xuan Son, Nguyen Quoc Anh, Phat T. Tran-Truong, Le Thanh Tuan, Pham Thanh Nghiem (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.14708 (`arXiv:2510.14708`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes the mathematical specification in Sections 1 and 3 of `arXiv:2510.14708`
(`main.tex`)—namely the WKD-IBE pattern space
$(\mathbb{Z}_p^* \cup \{\bot\})^\ell$, disjoint slot partitions for concurrent healthcare
departments, hierarchical delegation, time-bound key expiry (`eq:expire`), periodic key refresh
(`eq:refresh`), automatic revocation by non-renewal, the WKD-IBE interface
(`eq:setup`–`eq:decrypt`), and DBDH-based cryptographic security—by instantiating the cited WKD-IBE
framework (JEDI, Kumar et al., USENIX Security 2019, `\cite{intro19}`) concretely via a
Boneh–Boyen (`BB₁`) prime-order bilinear-pairing WKD-IBE over
`Cslib.Crypto.PrimeOrderGroupFamily` and `Cslib.Crypto.IBE` together with a logarithmic
binary-tree time-interval prefix cover.

Because Section 4 (`main.tex:260-355`, Tables 1–4) reports empirical hardware latency, power, RAM,
and energy benchmarks on the LifeSnaps Fitbit dataset rather than mathematical theorems, those
experimental measurements are outside the formalization scope.

## Modules

- `Papers/arxiv_2510_14708/Patterns.lean`: WKD-IBE pattern carrier `WKDPattern p ℓ`, refinement
  partial order `Refines`, left-priority specialization `specialize`, and `DepartmentPartition`.
- `Papers/arxiv_2510_14708/Expiry.lean`: `ExpiryStatus`, `expire` (`eq:expire`), `HealthcareRole`,
  `maxValidityDays`, `TimedKey`, `RefreshTransition` (`eq:refresh`), and binary-tree WKD-IBE
  `timePattern` / `expiryCover` encoding with exact equivalence and logarithmic size bound.
- `Papers/arxiv_2510_14708/Scheme.lean`: `BilinearPairingGroup` (bridging
  `Cslib.Crypto.PrimeOrderGroupFamily` and concrete `ZMod q` pairings), `slieSetup`, `slieKeyDer`,
  `slieDelegate`, `slieEncrypt`, `slieDecrypt`, `slieIBE` (`Cslib.Crypto.IBE`), wildcard
  decryption correctness, and exact `PMF` delegation re-randomization invariance.
- `Papers/arxiv_2510_14708/Security.lean`: Decision BDH experiments (`dbdhRealExperiment`,
  `dbdhRandomExperiment`, `dbdhAdvantage`, `DecisionBDHOn`), adaptive two-phase
  `SelectiveWKDAdversary`, `selectiveWKDExperiment`, `dbdhDistinguisher`, tight factor-2
  fixed-group reduction to `dbdhAdvantage`, and asymptotic `Cslib.Crypto.Negligible` IND-sID-CPA
  security under `DecisionBDHOn` via `Cslib.Crypto.Game.Indistinguishable`.
- `Papers/arxiv_2510_14708/Witness.lean`: unconditional non-degenerate intended-domain witnesses
  over prime order `q = 5` and a 32-day (`d = 5`) clinical hierarchy modeling Doctor Alice, Nurse
  Charlie, Third-Party Provider, and Family roles.
- `Papers/arxiv_2510_14708.lean`: top-level re-export umbrella.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2510_14708.*`) |
| :--- | :--- |
| Pattern space $(\mathbb{Z}_p^* \cup \{\bot\})^\ell$ (`main.tex:201`) | `WKDPattern`, `WKDPattern.allWildcard`, `WKDPattern.ofFull`, `WKDPattern.fixedSlots`, `WKDPattern.wildcardSlots` |
| Hierarchical delegation & irreversibility (`main.tex:101-102`, `147-151`, `201`) | `WKDPattern.Refines`, `WKDPattern.refines_refl`, `WKDPattern.refines_trans`, `WKDPattern.refines_antisymm`, `WKDPattern.not_refines_of_strict` |
| Disjoint slot partitions for concurrent departments (`main.tex:201`) | `DepartmentPartition`, `WKDPattern.specialize_comm_of_disjoint`, `DepartmentPartition.specialize_comm`, `DepartmentPartition.slot_isolation` |
| Non-commutative authorization on overlapping slots (`main.tex:102`, `201`) | `WKDPattern.specialize`, `WKDPattern.specialize_noncomm_of_conflict`, `WKDPattern.exists_noncomm_specialize` |
| Eq. (1) `eq:expire` (`main.tex:172-179`) | `ExpiryStatus`, `expire`, `expire_eq_valid_iff`, `expire_eq_invalid_iff` |
| Clinical role validity windows (`main.tex:181`) | `HealthcareRole`, `maxValidityDays`, `role_validity_strict_order` |
| Eq. (2) `eq:refresh` & non-renewal revocation (`main.tex:183-194`) | `TimedKey`, `RefreshTransition`, `RefreshTransition.valid_preserved`, `RefreshTransition.strictly_extends`, `TimedKey.revoked_of_gt` |
| Binary-tree WKD-IBE time-interval cover (JEDI `\cite{intro19}`, `main.tex:170-221`) | `timePattern`, `prefixPattern`, `expiryCover`, `exists_expiryCover_refines_iff`, `not_refines_expiryCover_of_expired`, `card_expiryCover_le`, `expiryCover_refresh_extends`, `timeBoundAccess_iff` |
| Eqs. (3)–(6) `eq:setup`, `eq:keyder`, `eq:encrypt`, `eq:decrypt` (`main.tex:203-218`) | `BilinearPairingGroup`, `slieSetup`, `slieKeyDer`, `slieDelegate`, `slieEncrypt`, `slieDecrypt`, `slieIBE` |
| WKD-IBE decryption & delegation correctness (`main.tex:201-218`) | `slieDecrypt_eq_of_refines`, `slieIBE_correct`, `eval_slieDelegate_eq_eval_slieKeyDer`, `slieDelegate_decrypt_correct`, `timeBound_slie_decrypt_sound` |
| DBDH-based cryptographic security (`main.tex:116`, `201-218`) | `dbdhRealExperiment`, `dbdhRandomExperiment`, `dbdhAdvantage`, `DecisionBDHOn`, `SelectiveWKDAdversary`, `selectiveWKDExperiment`, `selectiveWKDAdvantage`, `dbdhDistinguisher`, `eval_realSim_eq_selectiveWKD`, `eval_randSim_false_eq_true`, `selectiveWKD_advantage_le_two_mul_dbdh`, `familySelectiveWKD_advantage_le_two_mul_dbdh`, `selectiveWKD_negligible_of_decisionBDH` |
| Concrete clinical scenario (`main.tex:147-151`, `181`) | `slieDemoGroup`, `doctorAlicePattern`, `nurseCharliePattern`, `thirdPartyPattern`, `clinical_hierarchy_strict_delegation`, `clinical_disjoint_departments_commute`, `clinical_expiry_lifecycle_witness`, `slie_end_to_end_cryptosystem_witness`, `slie_selective_security_witness` |

## Upstream `Cslib` / `CslibFrontier` Declarations Used

- `Cslib.Crypto.PrimeOrderGroupFamily`, `Cslib.Crypto.PrimeOrderGroupFamily.smul_generator_bijective` (`CslibFrontier.Crypto.Computational.DiscreteLog`)
- `Cslib.Crypto.IBE`, `Cslib.Crypto.IBE.Correct` (`CslibFrontier.Crypto.Computational.Encryption.IdentityBased`)
- `Cslib.Crypto.Game`, `Cslib.Crypto.Game.advantage`, `Cslib.Crypto.Game.Indistinguishable`, `Cslib.Crypto.Game.advantage_le_two_mul_uniform_bool_xor`, `Cslib.Crypto.Game.withSetup`, `Cslib.Crypto.Experiment`, `Cslib.Crypto.Experiment.advantage`, `Cslib.Crypto.Negligible` (`CslibFrontier.Crypto.Game`, `CslibFrontier.Crypto.Game.Experiment`, `Cslib.Crypto.Negligible`)
- `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.uniformOfFintype_bind_equiv` (`Cslib.Probability.PMF`, `CslibFrontier.Probability.PMF.Uniform`)

## Formalization Notes

1. **Concrete pairing-based WKD-IBE instantiation of Equations (1)–(6):** The compiled paper
   `main.tex` presents Equations (1)–(6) and the pattern domain
   $(\mathbb{Z}_p^* \cup \{\bot\})^\ell$ at an interface level, citing JEDI (`\cite{intro19}`)
   for WKD-IBE key management and asserting DBDH-based security (`main.tex:116`) without writing
   out explicit bilinear-group formulas or formal proofs. This formalization instantiates the
   interface with the Boneh–Boyen (`BB₁`) prime-order bilinear-pairing WKD-IBE over
   `Cslib.Crypto.PrimeOrderGroupFamily` and `Cslib.Crypto.IBE`, and embeds `eq:expire` into
   pattern slots via JEDI's binary-tree prefix cover `expiryCover` (requiring prime order `p ≥ 3`
   so two distinct units `1, 2 ∈ (ZMod p)ˣ` encode binary bits). All theorems—wildcard decryption
   correctness, exact `PMF` delegation re-randomization invariance, binary-tree expiry soundness
   and non-renewal revocation, and the tight factor-2 selective-ID security reduction to Decision
   BDH—are proved in full under standard Lean axioms.
2. **Commutativity on disjoint slot partitions vs. non-commutativity on overlapping slots:**
   `main.tex:102` and `main.tex:201` describe SLIE's pattern designs over
   $(\mathbb{Z}_p^* \cup \{\bot\})^\ell$ as supporting both "non-commutative delegation" and
   "multiple concurrent healthcare departments encoded as disjoint slot partitions." Over
   $(\mathbb{Z}_p^* \cup \{\bot\})^\ell$, these two properties coexist cleanly with distinct
   algebraic scopes: left-priority specializations supported on disjoint slot partitions commute
   (`WKDPattern.specialize_comm_of_disjoint`, `DepartmentPartition.specialize_comm`), whereas
   strict hierarchical refinement is asymmetric/irreversible (`WKDPattern.not_refines_of_strict`)
   and conflicting specializations targeting the same wildcard slot do not commute
   (`WKDPattern.specialize_noncomm_of_conflict`, `WKDPattern.exists_noncomm_specialize`).
3. **Empirical evaluations:** Section 4 (`main.tex:260-355`, Tables 1–4) reports experimental
   timing, power, RAM, CPU, and energy measurements on IoT hardware using the LifeSnaps Fitbit
   dataset; these empirical benchmarks carry no formal theorem claims and are outside the scope of
   this Lean 4 formalization.
