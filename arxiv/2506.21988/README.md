# Unifying Communication Paradigms in Measurement-Based Delegated Quantum Computing

Lean 4 (`v4.36.0`) formalization of Fabian Wiesner, Jens Eisert, and Anna Pappa,
*"Unifying communication paradigms in measurement-based delegated quantum computing"*
(`arXiv:2506.21988`, DOI `10.1145/3800578`), completely proved with zero `sorry` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Unifying communication paradigms in measurement-based delegated quantum computing*
- **Author(s)**: Fabian Wiesner, Jens Eisert, Anna Pappa
- **Copyright**: Copyright © 2025 Fabian Wiesner, Jens Eisert, Anna Pappa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.21988 (`arXiv:2506.21988`); DOI: https://doi.org/10.1145/3800578
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2506_21988` and are re-exported by
`Papers/arxiv_2506_21988.lean`, building directly on `Mathlib` and `CslibFrontier`
(`CslibFrontier.Foundations.Quantum.{Pauli,PauliTwirl,DensityMatrix,Bell,Bipartite,Measurement,POVM}`,
`CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing`,
`CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup`, and
`CslibFrontier.Foundations.Data.BitString.Sign`).

- `Papers/arxiv_2506_21988/AbstractCrypto.lean` — Abstract Cryptography (`ACSystem`,
  `FilteredResource`, `Protocol`), Definition 1 (`SecureConstruction`), sequential composability
  (`SecureConstruction.comp`), Kraus-complete `CPTPMap` channels, data-processing inequality, and
  the concrete `quantumChannelACSystem`.
- `Papers/arxiv_2506_21988/SingleQubit.lean` — Single-qubit Pauli algebra, phase rotations `Z^θ`,
  `XY`-plane states `|+^θ⟩`, Pauli eigenprojectors, Bell-pair partial-trace identities, and
  single-qubit QOTP / `Z^θ` averaging lemmas.
- `Papers/arxiv_2506_21988/GraphStates.lean` — Multi-qubit tensor operators `tensorOp`, `CZ`-graph
  unitaries `czGraphUnitary`, graph states `|G⟩`, canonical stabilizer generators `g_j`, even
  `Y`-weight parity for graph-state stabilizers, and dummy-trap isolation (`czGraphUnitary_break_isolated`).
- `Papers/arxiv_2506_21988/DottedTripleGraph.lean` — Dotted triple-graph construction `DT(G)`,
  coloring probabilities (`1/3`, `1/9`), QOTP error basis, and the `8/9` coloring-average bound.
- `Papers/arxiv_2506_21988/TrapVerification.lean` — Protocol 1 (`DTG` trap verification in `RM`),
  headline soundness bound `p_fail ≤ 8/9`, honest acceptance (`p_fail = 0`), tightness witness
  (`p_fail = 8/9` on `K₂`), and the Appendix A full-Pauli diagonalization observation.
- `Papers/arxiv_2506_21988/StabilizerTesting.lean` — Section 3.1 stabilizer testing (`PS` vs `RM`),
  exact outcome-probability equivalence, Appendix B Simulator 3 (`σ_S`, `σ'_S`) `ε = 0` reduction,
  and the Appendix B `Y`-partial-trace observation.
- `Papers/arxiv_2506_21988/TwoColorableVerification.lean` — Protocol 2 (`[HM15]` in `PS`),
  per-generator acceptance check, honest acceptance probability `1`, `ε = 0` composable reduction,
  and the Protocol 2 global-parity observation on `P₃`.
- `Papers/arxiv_2506_21988/RemoteStatePrep.lean` — Section 3.2 collective remote state preparation:
  Ideal Resource 1 (`RSP`), Protocol 3 (`RM_RSP`), honest correctness (`|+^θ⟩⟨+^θ|`), Simulator 1
  (`sim:sigD`) honest-server `ε = 0` security, repaired Simulator 2 (`sim:sigDS`) dishonest-server
  `ε = 0` security, and the `b ⊕ 1` observation.
- `Papers/arxiv_2506_21988/ACReductions.lean` — Unconditional Kraus-complete `CPTPMap` realization
  of Protocol 3 / Simulator 2 for a dishonest server (`rmRSPDishonestServerChannel`,
  `rmRSP_dishonestServer_ac_channel_secure`) and concrete non-degenerate non-vacuity witnesses for
  all four AC reduction theorems.

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2506_21988.*`) | Summary |
| :--- | :--- | :--- |
| Section 2, Definition 1 (`main.tex:217-224`) | `ACSystem`, `FilteredResource`, `Protocol`, `SecureConstruction` | Abstract Cryptography ε-secure resource construction |
| Section 2, Composability (`main.tex:270-274`) | `SecureConstruction.comp`, `CPTPMap`, `channelDist`, `quantumChannelACSystem`, `quantumChannelACSystem_nonvacuity` | Sequential composition (`ε₁ + ε₂`) and concrete quantum channel AC system |
| Section 3.1, Protocol 1 & Dotted Triple-Graph (`main.tex:328-356`) | `tripleGraph`, `dottedGraph`, `dottedTripleGraph`, `DTColoring`, `dt_trap_isolated`, `dt_comp_iso_dottedGraph`, `dt_primary_trap_prob`, `dt_added_trap_prob` | `DT(G)` structure, isolated traps, `1/3` and `1/9` trap probabilities |
| Section 3.1 & Appendix A, Trap Verification (`main.tex:328-356, 658-702`) | `trapVerification_honest_accept`, `trapVerificationPFail`, `trapVerification_pFail_le_eight_ninths`, `trapVerification_honest_pFail_eq_zero`, `trapVerification_addedZ_eq_eight_ninths`, `trapVerification_tightness_witness` | Honest acceptance (`p_fail = 0`), headline `p_fail ≤ 8/9`, and tightness `8/9` on `K₂` |
| Section 3.1, Stabilizer Testing in `RM` vs `PS` (`main.tex:358-518`) | `graphStabilizerGen_mulVec_graphState`, `even_card_pauliY_of_stabilizer`, `stabRM_even_sum_eq_one`, `stabRM_odd_sum_eq_zero`, `stabRM_trace_insert_Z_nonSupp`, `stabPSOutcomeProb_eq_stabRMOutcomeProb`, `stabPS_odd_sum_eq_zero`, `stabPS_even_sum_eq_one` | Exact pointwise equivalence of `PS` and `RM` stabilizer test probabilities |
| Appendix B, Simulator 3 (`sim:S`) & `σ'_S` (`main.tex:763-788`) | `epr_partialTrace_pauliY_repaired`, `epr_partialTrace_all_paulis`, `stabRMPrimeSimJointState_eq_stabRMSimPrimeJointState`, `stabPSJointState_eq_stabRMPrimeSimJointState`, `stabPS_ac_secure_reduction`, `stabPS_ac_secure_reduction_nonvacuity` | Exact `ε = 0` composable reduction `π_C^{g, PS} QC = π_C^{g, RM} QC (σ'_S ∘ σ_S)` |
| Appendix B, Protocol 2 (`[HM15]` in `PS`, `main.tex:704-778`) | `IsProperTwoColoring`, `hm15Pattern`, `hm15AcceptCheck`, `hm15PSOutcomeProb_eq_hm15RMOutcomeProb`, `hm15PS_honest_accept`, `hm15PSJointState_eq_hm15RMSimJointState`, `hm15PS_ac_secure_reduction`, `hm15PS_ac_secure_reduction_nonvacuity` | Per-generator acceptance check, honest acceptance `1`, and `ε = 0` AC reduction |
| Section 3.2, Resource 1 (`RSP`) & Protocol 3 (`RM_RSP`, `main.tex:526-571`) | `rspIdealOutput`, `rspIdealOutput_allHonest`, `rspIdealOutput_dishonest`, `rspIdealEntangled`, `cxServerClients_mulVec_init`, `rspCorrectionAngle`, `rmRSPPostMeasServerState_eq`, `rmRSP_honest_correct` | Ideal Resource 1 (`RSP`), GHZ preparation, and exact honest output `|+^θ⟩⟨+^θ|` |
| Section 3.2, Simulator 1 (`sim:sigD`, `main.tex:571-597`) | `rmRSP_honestServer_reducedGHZ_eq`, `rmRSP_honestServer_eq_sim`, `rmRSP_ac_secure_honestServer`, `rmRSP_ac_secure_honestServer_nonvacuity` | Exact GHZ reduction and `ε = 0` honest-server security against arbitrary coalitions `𝒟` |
| Section 3.2, Simulator 2 (`sim:sigDS`, `main.tex:599-632`) | `cx_measure_zRot_effect`, `rmRSP_dishonestServer_eq_sim`, `rmRSP_ac_secure_dishonestServer`, `rmRSPDishonestServerChannel`, `rmRSP_dishonestServer_ac_channel_secure`, `rmRSP_ac_secure_dishonestServer_nonvacuity` | `CX_{k, I}` measurement identity, `ε = 0` dishonest-server security (both `A` and `A_BFK`), and Kraus-complete `CPTPMap` realization |

## Formalization Notes

During formalization of `arXiv:2506.21988` (`main.tex`), four local
algebraic or specification discrepancies were identified in intermediate derivations or protocol
descriptions. In every case, the intended security theorem holds unconditionally after the minimal
local repair; both a compiling counterexample to the literal formulation and the full repaired
theorem are included in this formalization under standard Lean axioms.

1. **Appendix A error-basis diagonalization (`main.tex:690, 698`)**:
   In the proof of the `8/9` trap-verification bound, expanding a general server Kraus operator
   `Ω` in the full multi-qubit Pauli basis over all vertices (including unencrypted `|+⟩` resource
   qubits) does not cancel cross-terms between `I` and `X` on resource qubits, because `|+⟩` is a
   `+1`-eigenstate of `X` and `Z^{θ_v}`-averaging does not separate `I` from `X` acting on `|+⟩`.
   The concrete witness `Papers.arxiv_2506_21988.appendixA_fullPauliDiag_counterexample`
   constructs the unitary `Ω = |+⟩⟨+| ⊗ Z + |-⟩⟨-| ⊗ I` whose full-Pauli error-weight formula
   evaluates to `1/2` rather than `1` (giving `4/9` instead of `8/9`). Expanding `Ω` instead in
   the canonical basis `{Z^{b_v} |+⟩}` on resource qubits tensored with the full Pauli basis on
   QOTP-encrypted input qubits (`dtErrorBasis`, `dtKraus_expansion_eq_on_plus`) diagonalizes all
   cross-terms exactly and proves the headline bound `trapVerification_pFail_le_eight_ninths`
   (`p_fail ≤ 8/9`) together with tightness (`trapVerification_tightness_witness`).

2. **Protocol 2 acceptance check and angle grid (`main.tex:743, 748, 749`)**:
   In Protocol 2 (`proto:StabPS`), line 749 states the client's acceptance test as a single global
   parity check `⨁_{n ∈ V} r_n = 1` (and lines 743/748 sample `θ` from `{ℓπ/8 | ℓ = 1..7}` without
   `ℓ = 0`, which is not closed under `+π mod 2π`). For a general 2-colorable graph, the global
   parity check can reject an honest server: `Papers.arxiv_2506_21988.stabPS_globalParity_honest_abort`
   exhibits the 3-vertex path graph `P₃` (`0 — 1 — 2`) with proper 2-coloring `B = {1}, W = {0, 2}`,
   where an honest server fails the literal global parity check with probability `1/2`. Replacing
   the acceptance predicate with the standard `[HM15]` per-generator check
   `∀ w, col w ≠ c → r_w = ⨁_{u ∈ N_G(w)} r_u` (`hm15AcceptCheck`) over the closed BFK angle set
   `A_BFK = {ℓπ/4 | ℓ ∈ Fin 8}` restores honest acceptance with probability `1`
   (`hm15PS_honest_accept`) and the exact `ε = 0` composable reduction
   (`hm15PSJointState_eq_hm15RMSimJointState`, `hm15PS_ac_secure_reduction`).

3. **Appendix B Bell-pair partial trace for `Y` (`main.tex:782-783`)**:
   In the Appendix B reduction for Pauli `Y`, equation (783) writes the right-hand side of the
   partial trace as
   `Z_{n'}^{θ_n} Z_{n'}^{r ⊕ 1} |Y(0)_{n'}⟩⟨Y(0)_{n'}| Z_{n'}^{r ⊕ 1} Z_{n'}^{θ_n}`,
   omitting both the normalization factor `1/2` and the adjoint `†` on the rightmost `Z_{n'}^{θ_n}`.
   As verified by `Papers.arxiv_2506_21988.appendixB_eq783_counterexample`, the literal
   right-hand side without `†` is non-Hermitian at `r = false, θ = π/2`, and its trace at
   `r = false, θ = 0` is `1` rather than `1/2`. Restoring the adjoint `(Z_{n'}^{θ_n})†` and factor
   `1/2` yields `epr_partialTrace_pauliY_repaired` and the unified `epr_partialTrace_all_paulis`,
   completing the exact `ε = 0` reduction (`stabPSJointState_eq_stabRMPrimeSimJointState`,
   `stabPS_ac_secure_reduction`).

4. **Collective RSP Simulator 2 classical bit `b` (`main.tex:612, 619, 621, 624`)**:
   In Simulator 2 (`sim:sigDS`) for dishonest-server collective remote state preparation, lines
   612, 619, 621, and 624 instruct the simulator to output the flipped classical bit `b ⊕ 1`
   alongside `δ`. Because the `CX_{k, I}` + `Z`-measurement gadget (`cx_measure_zRot_effect`)
   applies `Z_k^{(-1)^b θ}` (with sign `(-1)^b`, not `(-1)^{b ⊕ 1}`), flipping the output bit
   reverses the sign of `θ` in the joint distribution. As shown by
   `Papers.arxiv_2506_21988.simSigDS_flippedBit_distinguishable`, for `n = 1, k = 0, ℋ = {0}`,
   `θ = π/2`, `δD = 0`, and server state `|+⟩⟨+|`, Protocol 3 outputs `(δ = π/2, b_out = false)`
   with probability `1/16`, whereas literal Simulator 2 outputting `b ⊕ 1` assigns it probability
   `0`. Outputting `(δ, b)` without flipping `b` (`flipBit = false`) yields exact `ε = 0`
   indistinguishability (`rmRSP_dishonestServer_eq_sim`, `rmRSP_ac_secure_dishonestServer`,
   `rmRSP_dishonestServer_ac_channel_secure`) across all discrete angles `m · π/8` (covering both
   `A` and `A_BFK`).
