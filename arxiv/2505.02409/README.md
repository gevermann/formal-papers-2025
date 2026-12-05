# Encrypted Federated Search Using Homomorphic Encryption (`arXiv:2505.02409`)

Lean 4 formalization of the algorithms, data encodings, approximate-HE noise thresholds, hybrid
CKKS+BFV federated search semantics, and confidentiality properties described in Om Rathod, Aastha
Baid, and Aswani Kumar Cherukuri, *Encrypted Federated Search Using Homomorphic Encryption*
(`arXiv:2505.02409`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Encrypted Federated Search Using Homomorphic Encryption*
- **Author(s)**: Om Rathod, Aastha Baid, Aswani Kumar Cherukuri
- **Copyright**: Copyright © 2025 Om Rathod, Aastha Baid, Aswani Kumar Cherukuri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.02409 (`arXiv:2505.02409`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axioms

The source manuscript `arXiv:2505.02409` is an applied cryptographic systems paper describing a
Python/TenSEAL/PostgreSQL federated search prototype with no numbered theorem environments. This
formalization models and proves the mathematical specifications, correctness conditions,
confidentiality reductions (reusing `Cslib` and `CslibFrontier`), concrete intended-domain
instantiations, and formal discrepancy analyses corresponding to Sections 3–6 of
`paper.md`.

## Modules

- `Papers/arxiv_2505_02409.lean`: Root umbrella exporting all four submodules.
- `Papers/arxiv_2505_02409/Encoding.lean`: Case-insensitive query tokenization
  (`encodeSearchTerm`), substring crime-type vectorization (`vectorizeCrimeType`), exact one-hot
  encoding (`encodeExactCrimeType`), the verbatim 72-category taxonomy (`paperKeywords`), exact
  Euclidean inner-product characterization, keyword-overlap witness, and fixed-length BFV ASCII
  string encoding (`encodeStringBFV` / `decodeStringBFV`, `max_length = 30`) with sharpness
  witnesses.
- `Papers/arxiv_2505_02409/HomomorphicEval.lean`: Approximate homomorphic vector encryption
  interface (`ApproxHEScheme`, `ApproxHEScheme.HasErrorBounds`), exactness and sharpness of the
  `> 0.5` binary recovery threshold (`decodeBinaryVector`), exactness and asymmetry of the
  `> 0.01` dot-product match threshold, end-to-end correctness for both the §6.2 routine
  (`evalSection62DotProduct`) and the keyless server routine (`evalIdealHomomorphicDotProduct`),
  and a concrete leveled fixed-point CKKS-scale rounding + noise instantiation
  (`quantizedCKKSScheme`) verified at `d = 72`, `Δ = 2 ^ 40`, and non-zero noise `± 10⁻³`.
- `Papers/arxiv_2505_02409/FederatedSearch.lean`: 9-column `encrypted_crime_reports` schema
  (`PlainCrimeRecord`, `EncryptedCrimeRecord`), field-wise hybrid CKKS+BFV record encryption
  (`hybridEncryptRecord`) and exact BFV payload recovery (`hybridEncryptRecord_payload_roundTrip`),
  multi-agency federated search (`federatedSearch`), partition invariance
  (`federatedSearch_eq_pooled`), end-to-end federated soundness and completeness
  (`federatedSearch_decrypt_eq_plaintext_filter`), post-query attribute filtering
  (`QueryFilter`, `applyQueryFilter`) with commutativity/idempotence/distributivity proofs, a
  concrete 3-agency `"Identity Theft"` + `"Portland"` witness, and the §6.4 latency overhead check.
- `Papers/arxiv_2505_02409/Confidentiality.lean`: Information-theoretic query confidentiality and
  zero posterior leakage via `Cslib.Crypto.Protocols.PerfectSecrecy` (instantiated on the
  72-category vocabulary with `Cslib.Crypto.Protocols.PerfectSecrecy.otp`), multi-record
  `WordLoRINDCPA` from single-message `WordINDCPA` via
  `CslibFrontier.Crypto.Computational.Encryption.LoRCPA.FromSingle`, explicit Boolean inner-product
  circuit synthesis (`≤ 2 * d + 1` gates) via `Cslib.Circuits.Synthesis` and keyless homomorphic
  evaluation correctness on `Cslib.Crypto.Homomorphic.Scheme`, and a formal analysis of the §6.2
  server-side decryption discrepancy (`section62_server_recovers_plaintext_crimeType`,
  `section62_server_breaks_record_indistinguishability`).

## Correspondence with Source (`paper.md`)

| Source section (`paper.md` lines) | Lean declaration(s) in `Papers.arxiv_2505_02409` | Summary |
| :--- | :--- | :--- |
| §6.2 (`L218-244`), §6.3 (`L388-394`) | `paperKeywords`, `encodeSearchTerm`, `vectorizeCrimeType`, `inner_encodeSearchTerm_vectorizeCrimeType` | Exact Euclidean dot-product characterization on duplicate-free keyword lists and verbatim 72-category vocabulary |
| §5.3 (`L158`) | `encodeExactCrimeType`, `inner_encodeSearchTerm_encodeExactCrimeType` | Exact one-hot category matching characterization |
| §6.2–§6.4 (`L218-244, 388-394, 491`) | `paperKeywords_normalize_nodup`, `paperKeywords_identityTheft_match`, `paperKeywords_fraud_overlap_match` | Distinctness of the 72 normalized keywords, `"Identity Theft"` match witness, and `"Fraud"` / `"Credit Card Fraud"` substring-overlap witness |
| §6.3 (`L396-400`) | `encodeStringBFV`, `decodeStringBFV`, `decodeStringBFV_encodeStringBFV`, `encodeStringBFV_injOn` | Exact round-trip and injectivity of fixed-length (`30`) ASCII-to-`ZMod t` BFV encoding, plus truncation/modulus/null sharpness witnesses |
| §6.2 (`L238-270`) | `decodeBinaryVector_exact_of_err_lt_half`, `paperMatch_iff_eq_one`, `evalSection62DotProduct_match_iff`, `evalIdealHomomorphicDotProduct_match_iff` | Exactness/sharpness of `> 0.5` and `> 0.01` thresholds and end-to-end dot-product match equivalence |
| §6.2 (`L238, 250-251`) | `quantizedCKKSScheme`, `quantizedCKKS_hasErrorBounds`, `paperQuantizedCKKS_witness` | Analytical CKKS rounding + noise bounds instantiated at `d = 72`, `Δ = 2 ^ 40`, and `|noise| = 10⁻³` |
| §5.1–§5.3 (`L124-165`), §6.3 (`L280-431`) | `PlainCrimeRecord`, `EncryptedCrimeRecord`, `hybridEncryptRecord_payload_roundTrip`, `federatedSearch_eq_pooled`, `federatedSearch_decrypt_eq_plaintext_filter` | 9-column hybrid schema, BFV payload recovery, federated partition invariance, and multi-agency soundness/completeness |
| §6.5 (`L504-521`) | `QueryFilter`, `applyQueryFilter_append`, `applyQueryFilter_comm`, `applyQueryFilter_idempotent`, `sampleFederation_identityTheft_portland_witness` | Post-query attribute filter algebra and concrete 3-agency `"Identity Theft"` + `"Portland"` end-to-end witness |
| §6.4 (`L453-456`) | `encryptionLatencyOverhead`, `encryptionLatencyOverhead_paper_exact` | Additive latency decomposition and exact evaluation of `20.5 - 3 × 0.058 = 20.326` |
| §3.3, §5.3 (`L67, 154`) | `query_serverView_indist_of_perfectSecrecy`, `query_posterior_eq_prior_of_perfectSecrecy`, `otp_query_perfect_confidentiality`, `multiRecord_wordLoRINDCPA_of_wordINDCPA` | Information-theoretic query confidentiality (`Cslib`) and multi-record `WordLoRINDCPA` (`CslibFrontier`) |
| §5.3, §6.2 (`L158, 258-270`) | `exists_booleanDotProduct_circuit`, `fhe_booleanDotProduct_correct`, `section62_server_recovers_plaintext_crimeType`, `section62_server_breaks_record_indistinguishability` | Keyless Boolean FHE matching circuit (`≤ 2d + 1` gates) vs. server-side decryption analysis of the §6.2 snippet |

## Formalization Notes

1. **Server-side decryption in the §6.2 dot-product snippet (`paper.md:258-270`).** Sections 4.4,
   5.3, and 6.2 state in prose that encrypted search avoids plaintext exposure on the server
   (`paper.md:101, 164, 258`). However, the concrete Python listing in Section 6.2
   (`paper.md:260-269`) calls `decrypt_ckks_vector(ckks_context, encrypted_crime_type)` before
   thresholding at `> 0.5`, re-encrypting, and calling `dot_product_result.decrypt()[0]`.
   `Papers.arxiv_2505_02409.section62_server_recovers_plaintext_crimeType` proves that under
   `encErr < 1 / 2`, executing lines 260–261 deterministically recovers the exact plaintext binary
   vector `vectorizeCrimeType keywords crimeType`, and
   `Papers.arxiv_2505_02409.section62_server_breaks_record_indistinguishability` shows this
   allows a server holding `sk` to distinguish encrypted `"Identity Theft"` and `"Burglary"`
   records with `Cslib.Crypto.Game.advantage = 1`. The formalization models both the published
   snippet (`evalSection62DotProduct`) and the keyless server workflow
   (`evalIdealHomomorphicDotProduct`, `fhe_booleanDotProduct_correct`, and the `Cslib`/`CslibFrontier`
   confidentiality theorems).
2. **Substring indexing vs. exact query matching across the 72 keywords (`paper.md:218-244,
   388-394, 491`).** `encode_search_term` uses case-insensitive equality (`==`), whereas
   `vectorize_crime_type` uses substring containment (`in`).
   `Papers.arxiv_2505_02409.paperKeywords_fraud_overlap_match` verifies that querying `"Fraud"`
   matches `"Credit Card Fraud"` with exact inner product `1` on the paper's 72-category list,
   making precise the paper's Section 6.4/6.6 remark on overlapping keywords.
3. **Asymmetry of the `> 0.01` match threshold (`paper.md:269`).** For `{0, 1}`-valued dot
   products, `> 0.01` tolerates error `< 0.99` on matching records (`paperMatch_no_false_negatives`)
   but only `≤ 0.01` on non-matching records (`paperMatch_no_false_positives`);
   `Papers.arxiv_2505_02409.paperMatch_asymmetry_false_positive_witness` exhibits a false positive
   at noise `0.02` that is rejected by a symmetric `0.5` threshold.
4. **Invertibility conditions for fixed-length BFV string encoding (`paper.md:396-400`).** Exact
   round-trip recovery (`decodeStringBFV_encodeStringBFV`) requires string length `≤ 30`, no
   embedded `'\x00'` characters, and plaintext modulus `t` exceeding all character codes;
   `encodeStringBFV_truncation_collision`, `encodeStringBFV_null_collision`, and
   `encodeStringBFV_modulus_collision` confirm that relaxing any of these three conditions causes
   collisions or decoding loss.
5. **Latency subtraction arithmetic in §6.4 (`paper.md:453-456`).** With the reported measurements
   (`20.5` s for three encrypted databases and `0.058` s per plaintext database),
   `Papers.arxiv_2505_02409.encryptionLatencyOverhead_paper_exact` evaluates
   `20.5 - 3 × 0.058 = 20.326` s, which exceeds the rounded prose estimate `"≈ 19 seconds"` by
   `1.326` s.
