# VeLoPIR: Versatile and Fast Location-Based Private Information Retrieval with TFHE (`arXiv:2506.12761`)

Lean 4 formalization of the mathematical foundations, homomorphic circuits, end-to-end protocol
correctness, security and privacy reductions, and theoretical parallel resource complexity of
**VeLoPIR**, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Versatile and Fast Location-Based Private Information Retrieval with Fully Homomorphic Encryption over the Torus*
- **Author(s)**: Joon Soo Yoo, Taeho Kim, Ji Won Yoon
- **Copyright**: Copyright © 2025 Joon Soo Yoo, Taeho Kim, Ji Won Yoon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.12761 (`arXiv:2506.12761`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all theoretical and mathematical results described in Sections 2.2, 3, 4,
5, 6.1, and 7 of `main.tex` (`arXiv:2506.12761`):

1. **Torus FHE and Homomorphic Gates** (`Papers/arxiv_2506_12761/TFHE.lean`): TLWE over the real
   torus `𝕋 = ℝ / ℤ` (`UnitAddCircle`), encoding `m ↦ m / 4 - 1 / 8`, phase arithmetic, decryption
   correctness under `|e| < 1 / 16` (and sharp `|e| < 1 / 8`), and torus phase-sign proofs for
   bootstrapped `HomAND`, `HomNOT`, `HomOR`, `HomXOR`, `HomXNOR`, and `HomMUX`.
2. **Core Comparison, Equality, and Validation Circuits** (`Papers/arxiv_2506_12761/CoreAlgs.lean`):
   `HomCompLE`, `HomCompL`, parallel-optimized `HomCompLeOPT` / `HomCompLOPT`, log-depth binary-tree
   reduction, `HomEQ` / `HomEqOPT`, 2D and `d`-dimensional Interval Validation (`IntV`), 2D and
   `d`-dimensional Coordinate Validation (`CoV`), and Identifier Matching (`IdM`).
3. **Supporting Algorithms and Full Protocol** (`Papers/arxiv_2506_12761/Protocol.lean`):
   `HomBitwiseAND`, sequential `HomSum`, log-depth parallel `HomSumOPT`, and end-to-end `VeLoPIR`
   correctness across `IntV`, `CoV`, and `IdM` under pairwise disjoint database locations.
4. **Security and Privacy Analysis** (`Papers/arxiv_2506_12761/Security.lean`): Discretized
   `ℤ / 2^w ℤ ↪ 𝕋 = ℝ / ℤ` embedding (`ZMod.toAddCircle`), concrete `λ`-security (`Adv ≤ 2⁻λ`),
   Threat 1 (auxiliary parameter and sample leakage) location-privacy and secret-key recovery
   reductions, Threat 2 (semi-honest server access to raw database `D` and deterministic evaluation
   transcripts) corollaries, and an asymptotic indistinguishability theorem directly from
   `Cslib.Crypto.DecisionLWE`.
5. **Theoretical Resource Complexity** (`Papers/arxiv_2506_12761/Complexity.lean`): Per-component
   parallel unit allocations, exact `Nat.clog 2` reduction depths, formal `Asymptotics.IsBigO` and
   `Asymptotics.IsTheta` confirmation of `O(M · (l_S + d · l_I))` parallel resource complexity, and
   ideal work-span speed-up bounds.

Empirical hardware benchmarks and dataset experiments in Section 9 (`main.tex:485-591`) are
experimental measurements outside the scope of formal proof.

## Modules and Theorem Correspondence

| Source reference (`main.tex`) | Mathematical claim | Lean declaration (`Papers.arxiv_2506_12761`) |
| :--- | :--- | :--- |
| Sec. 2.2 (`main.tex:170-171`) | TLWE encoding & decryption for `\|e\| < 1/16` | `encodeBit_eq_quarter_sub_eighth`, `tlweDecrypt_encryptWith`, `tlweDecrypt_eq_of_isValid` |
| Sec. 2.2 (`main.tex:182-186`) | `HomAND` and bootstrapped TFHE logic gates | `homANDPre_phase_sign`, `homAND_valid`, `homNOT_valid`, `homOR_valid`, `homXOR_valid`, `homXNOR_valid`, `homMUX_valid` |
| Theorem 1 / `thm:comple` (`main.tex:312, 394-397, 700`) | Correctness of `HomCompLE` (and `HomCompLeOPT`) | `thm_homCompLE_correct`, `tlweDecrypt_homCompLE`, `homCompLEOpt_eq_homCompLE`, `homCompLEOpt_correct` |
| Corollary 1 / `cor:compl` (`main.tex:318, 704`) | Correctness of `HomCompL` (and `HomCompLOPT`) | `cor_homCompL_correct`, `tlweDecrypt_homCompL`, `homCompLOpt_eq_homCompL`, `homCompLOpt_correct` |
| Lemma 1 / `lem:EQ` (`main.tex:330, 405, 708`) | Correctness of `HomEQ` and log-depth `HomEqOPT` | `lem_homEQ_correct`, `tlweDecrypt_homEQ`, `homEQOpt_correct`, `homEQOpt_depth` |
| Theorem 2 / `thm:bb1` (`main.tex:300, 321, 421-428, 712`) | Correctness of Interval Validation (`IntV`) | `thm_intV_correct`, `tlweDecrypt_intV`, `intVOpt_eq_intV`, `intVDim_correct` |
| Theorem / `thm:bb2` (`main.tex:327-336, 430-431`) | Correctness of `CoV` and `IdM` | `thm_coV_correct`, `tlweDecrypt_coV`, `coVOpt_correct`, `coVDim_correct`, `cor_idM_correct`, `idMOpt_correct` |
| Lemma / `lem:bitAND` (`main.tex:344, 412`) | Zero-out correctness of `HomBitwiseAND` | `lem_homBitwiseAND_correct`, `lem_homBitwiseAND_true`, `lem_homBitwiseAND_false` |
| Lemma / `lem:HomSum` (`main.tex:348-352, 449-457`) | Unique-nonzero aggregation via `HomSum` / `HomSumOPT` | `lem_homSum_correct`, `homSum_zero`, `lem_homSumOpt_correct`, `homSumOpt_zero`, `homSumOpt_depth` |
| Theorem / `thm:VeLoPIR` (`main.tex:280-291, 356`) | End-to-end correctness of `VeLoPIR` across modes | `thm_veLoPIR_correct`, `tlweDecryptWord_veLoPIR`, `thm_veLoPIROpt_correct`, `thm_veLoPIR_intV_correct`, `thm_veLoPIR_coV_correct`, `thm_veLoPIR_idM_correct` |
| Sec. 2.2 & 5 / `thm:aux_adv` (`main.tex:164, 364-366`) | Threat 1: location privacy & key-recovery hardness under auxiliary info | `negligible_two_inv_pow`, `thm_aux_location_privacy`, `thm_aux_key_recovery_hardness`, `thm_veLoPIR_asymptotic_privacy_of_decisionLWE` |
| Sec. 5 / `cor:raw_data` (`main.tex:368-370, 717`) | Threat 2: security under raw database access | `cor_raw_data_location_privacy`, `cor_raw_data_key_recovery_hardness` |
| Sec. 6.1 & 7 (`main.tex:402-474`) | Parallel resource complexity `O(M · (l_S + d · l_I))` and speed-up bound | `homSumParallelUnits_le`, `thm_parallel_resource_complexity_isBigO`, `thm_parallel_resource_complexity_isTheta`, `thm_parallel_resource_complexity_idM_isBigO`, `veLoPIRSpeedup_le`, `thm_theoretical_speedup_isBigO` |
| Joint non-vacuity witnesses | Non-degenerate inhabitation of TFHE, protocol, and security hypotheses | `nondegenerate_bootstrap_witness`, `veLoPIR_nonvacuity_witness`, `security_nonvacuity_witness` |

## Upstream Reuse

- **Mathlib**: `UnitAddCircle` (`Mathlib.Topology.Instances.AddCircle.Real`), `AddCircle.equivIoc`,
  `ZMod.toAddCircle`, `Nat.clog` (`Mathlib.Data.Nat.Log`), `Asymptotics.IsBigO`,
  `Asymptotics.IsTheta` (`Mathlib.Analysis.Asymptotics.Defs`).
- **Cslib & CslibFrontier**: `Cslib.BitString.equivBitVec`
  (`CslibFrontier.Foundations.Data.BitString.BitVec`), `Cslib.Crypto.Game` / `Game.advantage` /
  `Game.succProbability` (`CslibFrontier.Crypto.Game`), `Cslib.Crypto.LWE.realGame` /
  `LWE.randomGame` / `LWE.advantage` / `Cslib.Crypto.DecisionLWE`
  (`CslibFrontier.Crypto.Computational.LWE.Basic`), `Cslib.Crypto.Negligible` /
  `negligible_geometric` (`CslibFrontier.Crypto.Negligible.Basic`), `Cslib.ProbComp`, and
  `Cslib.Probability.PMF`.

## Formalization Notes

1. **Staged LaTeX subfile omissions (`main.tex`)**: In the staged
   arXiv source file `main.tex` (`arXiv:2506.12761`), the external `\input`ed algorithm boxes,
   theorem environments, tables, and appendix proof bodies referenced by `\ref{thm:comple}`,
   `\ref{cor:compl}`, `\ref{lem:EQ}`, `\ref{thm:bb1}`, `\ref{thm:bb2}`, `\ref{lem:bitAND}`,
   `\ref{lem:HomSum}`, `\ref{thm:VeLoPIR}`, `\ref{thm:aux_adv}`, and `\ref{cor:raw_data}` are not
   inlined (Appendix sections `appendix:proof_LE`, `appendix:proof_L`, `appendix:proof_EQ`,
   `appendix:proof_bb1`, and `appendix:proof_raw` have empty bodies in `main.tex:699-719`). Every
   definition, recurrence, circuit equation, security claim, and complexity bound in this
   formalization is faithfully reconstructed from the compiled prose and display equations in
   Sections 2.2, 3, 4, 5, 6.1, and 7 of `main.tex`.
2. **Discretized torus-LWE security model**: While Section 2.2 introduces TLWE over the continuous
   torus `𝕋 = ℝ / ℤ` (`UnitAddCircle`, formalized directly in `TFHE.lean`), cryptographic games and
   uniform sampling over finite ciphertext spaces in `Security.lean` are formulated on the
   discretized torus subgroup `ℤ / 2^w ℤ` (`ZMod (2 ^ w)`, e.g., `w = 32` as in TFHE v1.1 cited at
   `main.tex:501`) and connected canonically back to `UnitAddCircle` via Mathlib's injective group
   homomorphism `ZMod.toAddCircle` (`toAddCircle_discreteEncodeBit`, `tlwePhase_discreteToTorusCT`,
   `tlweDecrypt_discrete_encrypt`).
3. **Bitwise unsigned representation**: Scalars and coordinates of bit-length `l_I` (and service
   payloads of bit-length `l_S`) are represented as unsigned `BitVec l` words ordered from LSB (`0`)
   to MSB (`l - 1`), matching the loop recurrence in `main.tex:394-397` and binary bit notation in
   `main.tex:130`.
