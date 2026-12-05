# Fault-Tolerant Quantum Error Correction for Constant-Excitation Stabilizer Codes under Coherent Noise (`arXiv:2507.10395v2`)

Lean 4 formalization of Ching-Yi Lai, Pei-Hao Liou, and Yingkai Ouyang,
*"Fault-Tolerant Quantum Error Correction for Constant-Excitation Stabilizer Codes under Coherent Noise"* (`arXiv:2507.10395v2`, `coherent_FTQC_v1.64_clean.tex`).

## Source & Attribution

- **Title:** Fault-Tolerant Quantum Error Correction for Constant-Excitation Stabilizer Codes under Coherent Noise
- **Authors:** Ching-Yi Lai, Pei-Hao Liou, Yingkai Ouyang
- **Source:** [https://arxiv.org/abs/2507.10395](https://arxiv.org/abs/2507.10395) (`arXiv:2507.10395v2`)
- **Copyright & License:** Original paper copyright (c) 2026 the author(s), licensed under the Creative Commons Attribution 4.0 International License (**CC BY 4.0**, [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)).
- **Legalcode & Warranty (§5):** Provided without warranties (as-is, without representations or warranties of any kind, and with limitation of liability as set forth in §5 of the CC BY 4.0 legalcode, [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation Notice:** This formalization is an AI-generated Lean 4 adaptation in which the mathematical definitions, theorem statements, constructions, and proofs of the original work are translated and formalized in Lean 4 on top of `Mathlib`, `TauCeti`, and `PaperLib` (`PaperLib/`).
- **Non-Endorsement:** No endorsement of this formalization or adaptation by the original authors is implied.

## Overview & Scope

All declarations in `Papers/arxiv_2507_10395.lean` and its submodules live inside `namespace Papers.arxiv_2507_10395`, contain zero `sorry`, and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization reuses shared carriers from `Mathlib`, `TauCeti` (`TauCeti.LinearCode`, `Submodule.euclideanDual`, `hammingNorm`), and `PaperLib` (`PaperLib.LinearAlgebra.QuantumInformation.{Defs,Basic,FixedWeightSubspace,PauliGroup,QAOA}` — including `QuantumInformation.qubitBitWeight` and `QuantumInformation.fixedWeightSubspace` — and `PaperLib.InformationTheory.Coding.SpherePacking`) rather than duplicating quantum-information or coding-theory infrastructure. All theorem statements and proofs target the compiled `arXiv:2507.10395v2` source (`coherent_FTQC_v1.64_clean.tex`).

## Module Architecture

- [Papers/arxiv_2507_10395.lean](Papers/arxiv_2507_10395/) — root export module re-exporting all 19 submodules below.
- [PauliGroup.lean](Papers/arxiv_2507_10395/PauliGroup.lean) — `n`-qubit signed Pauli group `PauliOp n`, multiplication, commutation, weight, and action on `QuantumInformation.QubitSpace n`.
- [StabilizerCSSCodes.lean](Papers/arxiv_2507_10395/StabilizerCSSCodes.lean) — `StabilizerCode n`, `CSSCode n`, codespace projectors, normalizers, stabilizer/CSS distances, CE code conditions (`IsCECode`, `IsCECSSCode` on `QuantumInformation.fixedWeightSubspace`), and parity structure (Lemma 1).
- [CircuitGates.lean](Papers/arxiv_2507_10395/CircuitGates.lean) — `cnotOp`, `c0notOp`, `czOp`, `c0zOp`, `hadamardOp`, `multiZRot`, `pauliZRot`, and `Fig. 1` anti-control conjugation identities.
- [DualRailConcatenation.lean](Papers/arxiv_2507_10395/DualRailConcatenation.lean) — dual-rail concatenation `dualRailStabilizer` and `dualRailCSS`, CE invariance, dimension, and distance preservation (Theorem 2).
- [SmallCEBounds.lean](Papers/arxiv_2507_10395/SmallCEBounds.lean) — `[[4,1,2]]` CE code `ceCSS412`, Johnson/constant-weight bounds, non-existence of `n ≤ 9`, `d ≥ 3` CE CSS codes (Lemma 3), and non-existence of `[[10,1,3]]` dual-rail CE CSS codes (Lemma 4).
- [SmallCEConstructions.lean](Papers/arxiv_2507_10395/SmallCEConstructions.lean) — explicit `[[12,1,3]]` (`ceCSS1213`), `[[14,1,3]]` (`ceCSS1413`), and `[[14,3,3]]` (`ceCSS1433`) CE CSS codes and their degeneration properties (Theorem 5).
- [CoherentNoiseTwirling.lean](Papers/arxiv_2507_10395/CoherentNoiseTwirling.lean) — Pauli twirling of collective coherent noise $\mathcal{P}_{\mathrm{coh}}^{\otimes n}$, depolarizing composition $\mathcal{D}_p^{\otimes n} \circ \mathcal{P}_{\mathrm{coh}}^{\otimes n}$, and effective $Z$-error rate threshold $p < 3/4$.
- [CoherentPropagation.lean](Papers/arxiv_2507_10395/CoherentPropagation.lean) — Pauli and Clifford conjugation identities for $e^{-i\theta Z}$ and multi-qubit $Z$-rotations (Lemma 7).
- [TransversalCNOT.lean](Papers/arxiv_2507_10395/TransversalCNOT.lean) — logical transversal CNOT with $\prod_{j=1}^n X_{2j}$ Pauli correction on CE codes (Lemma 8).
- [ModifiedShorCircuit.lean](Papers/arxiv_2507_10395/ModifiedShorCircuit.lean) — CE cat states `ceCatState`, alternating $CP / C_0 P$ syndrome extraction circuit layers, and data-ancilla Hilbert-space embeddings.
- [ModifiedShor.lean](Papers/arxiv_2507_10395/ModifiedShor.lean) — modified Shor syndrome extraction soundness, CC-immunity, single-fault weight-$\le 1$ hook protection for both even and odd weights (Theorem 9), and the `[[4,1,2]]` circuit.
- [ModifiedSteane.lean](Papers/arxiv_2507_10395/ModifiedSteane.lean) — two-stage modified Steane syndrome extraction soundness, CC-immunity, and $\prod_{j=1}^n X_{2j}$ correction necessity (Appendix A.9, Theorem 12).
- [ExtendedStabilizerSim.lean](Papers/arxiv_2507_10395/ExtendedStabilizerSim.lean) — extended stabilizer simulation state `ExtStabState`, update soundness, and $X$-basis measurement collapse.
- [MeasurementTwirling.lean](Papers/arxiv_2507_10395/MeasurementTwirling.lean) — coherent-error measurement twirling for even- and odd-weight modified Shor syndrome extraction (Lemma 10).
- [CircuitInstances.lean](Papers/arxiv_2507_10395/CircuitInstances.lean) — syndrome extraction circuit soundness and single-error syndrome analysis for `ceCSS1213` (`ceCSS1213_circuit_sound`).
- [CircuitInstances1413.lean](Papers/arxiv_2507_10395/CircuitInstances1413.lean) — 6-slot `[[14,1,3]]` syndrome extraction circuit soundness (`\label{fig:1413_circuit}` / `\label{app:1413}`, `fig3_ceCSS1413_circuit_sound`).
- [SteaneExample.lean](Papers/arxiv_2507_10395/SteaneExample.lean) — concrete Stage-2 modified Steane calculation on `ceCSS412` (Appendix A.10, Example 1).
- [FaultTolerantEC.lean](Papers/arxiv_2507_10395/FaultTolerantEC.lean) — Weak FTEC specification `IsWeakFTEC` (Definition 6), perfect/lookup decoders, and single-fault projective syndrome round abstraction `SingleFaultRound`.
- [ControlFlowFTEC.lean](Papers/arxiv_2507_10395/ControlFlowFTEC.lean) — CSS-separated distance-`3` control flow, counterexample to printed line 1137 on `ceCSS1413`, repaired control flow with `CERound` (Theorem 11), and instantiations on `ceCSS1213`, `ceCSS1413`, and `ceCSS1433`.

## Paper Result Correspondence

| Paper Reference (`arXiv:2507.10395v2`) | Lean Module | Key Declaration(s) in `Papers.arxiv_2507_10395` |
| --- | --- | --- |
| Sec. II, Eq. `\label{eq:FT-noise-model2}` & App. `\label{app:twirling}` | `CoherentNoiseTwirling.lean` | `pauliTwirl_ccErrorChannel`, `pauliTwirl_depolarizing_comp_ccErrorChannel`, `effectiveZRate_gt_depolarizing_iff` |
| Sec. III, Fig. 1 | `CircuitGates.lean` | `c0notOp_eq_pauliX_ctrl_conj_cnotOp`, `c0zOp_eq_pauliX_ctrl_conj_czOp`, `c0notOp_eq_cnotOp_comp_pauliX`, `c0zOp_eq_czOp_comp_pauliZ` |
| Sec. III, Fig. 2 | `ModifiedShor.lean` | `fig2_ceCSS412_circuit_sound` |
| Sec. IV, Lemma 1 (CE stabilizer structure) | `StabilizerCSSCodes.lean` | `negOnePow_pauliZAll_mem_of_isCECode`, `even_xyCount_of_mem_normalizer_of_isCECode`, `even_xyCount_of_mem_subgroup_of_isCECode` |
| Sec. IV, Theorem 2 | `DualRailConcatenation.lean`, `SmallCEBounds.lean` | `isCECode_dualRailStabilizer`, `hasParams_dualRailStabilizer`, `isCECSSCode_dualRailCSS`, `cssDistance_le_dualRailCSS`, `hasParams_ceCSS412` |
| Sec. IV, Lemma 3 | `SmallCEBounds.lean` | `no_ce_css_le_nine_dist_three`, `no_ce_css_hasParams_one_three_of_le_nine` |
| Sec. IV, Lemma 4 | `SmallCEBounds.lean` | `no_ten_one_three_dualRail_ce_css`, `no_ten_one_three_dualRail_ce_css_hasParams` |
| Sec. IV, Theorem 5 & App. `\label{app:constructions}` | `SmallCEConstructions.lean`, `CircuitInstances.lean` | `ceCSS1213`, `hasParams_ceCSS1213`, `ceCSS1413`, `hasParams_ceCSS1413`, `ceCSS1433`, `hasParams_ceCSS1433`, `exists_twelve_one_three_and_fourteen_three_three_ce_css`, `ceCSS1213_and_ceCSS1433_degenerate`, `ceCSS1213_circuit_sound`, `ce1213_singleError_syndrome_eq_iff` |
| Sec. V.A, Definition 6 | `FaultTolerantEC.lean` | `IsCorrectableByPerfectDecoding`, `DiffersFromCodewordByPauli`, `IsWeakFTEC` |
| Sec. V.B, Lemma 7 (`\label{lemma:CE_identity}`, Eqs. `\label{eq:CE1}`–`\label{eq:CE3}`) | `CoherentPropagation.lean` | `pauliZRot_comp_pauliX`, `cnotOp_comp_pauliZRot_tgt`, `c0notOp_comp_pauliZRot_tgt`, `ccErrorOp_comp_pauliX` |
| Sec. V.B, Lemma 8 | `TransversalCNOT.lean` | `logicalTransversalCNOT_preserves_twoBlockStabilizer`, `logicalTransversalCNOT_ketLogical`, `logicalTransversalCNOT_conj_logical`, `bitwise_transversal_fault_weight_le_one` |
| Sec. V.B, Fig. 3, Alg. 1, Theorem 9 | `ModifiedShorCircuit.lean`, `ModifiedShor.lean` | `modifiedShorUnitary_eq_fig3ExtractionLayer`, `syndromeProb_false_of_fix`, `syndromeProb_true_of_neg`, `hookError_dataPauli_weight_le_one`, `ancillaSingleFault_dataPauli_weight_le_one`, `ccErrorOp_fig3ExtractionLayer_tensorDataAnc_ceCatState`, `oddWeightShor_sound_and_cc_immune`, `oddWeightShor_ancillaSingleFault_dataPauli_weight_le_one` |
| Sec. V.C, Lemma 10 | `MeasurementTwirling.lean` | `twirling_measurement_even_comm`, `twirling_measurement_even_anticomm`, `twirling_measurement_odd_comm`, `twirling_measurement_odd_anticomm` |
| Sec. V.C, Algorithm 2 & App. `\label{sec:sim_algorithms}` | `ExtendedStabilizerSim.lean` | `ExtStabState`, `applyPauli_sound`, `applyCCLayer_sound`, `applyTwoQubitGate_sound`, `xBasisProj_measure_same`, `xBasisProj_measure_flip`, `xBasisProj_measure_born_probs_add` |
| Sec. V.D, Algorithm 3 | `ControlFlowFTEC.lean` | `algControlFlowOutcome`, `algControlFlow_fails_weakFTEC_ceCSS1413`, `repairedControlFlowOutcome` |
| Sec. V.D, Fig. 4 & App. `\label{app:1413}` | `CircuitInstances1413.lean` | `fig3_ceCSS1413_circuit_sound` |
| Sec. V.D, Theorem 11 & App. A.12 | `ControlFlowFTEC.lean` | `repairedControlFlow_satisfies_weakFTEC`, `CERound`, `repairedCEControlFlowOutcome`, `repairedCEControlFlow_satisfies_weakFTEC`, `ceCSS1213_ceCSS1413_ceCSS1433_weakFTEC_protocols` |
| App. A.9 (`\label{app:steane}`, Fig. 9 `\label{fig:Steane_SE}`), Theorem 12 | `ModifiedSteane.lean` | `steaneStage1_slice_sound`, `steaneStage2_slice_sound`, `steaneStage2_omit_correction_shift`, `steaneStages_cc_immune`, `modifiedSteaneSE_theorem10` |
| App. A.10, Example 1 | `SteaneExample.lean` | `ex1_logicalAllPlus_eq`, `ex1_transversalCNOT_step`, `ex1_steaneStage2_outcome_probs`, `ex1_steaneStage2NoCorr_outcome_probs`, `ex1_syndrome_0101_and_omit_shift` |

Section VI presents numerical Monte Carlo circuit-level simulation plots (not mathematical theorems); the analytical results underpinning the composed noise model (`Eq. (1)`) and extended stabilizer simulation (`Section V.C`) are formalized in `CoherentNoiseTwirling.lean`, `ExtendedStabilizerSim.lean`, and `MeasurementTwirling.lean`.

## Formalization Notes

During formalization of `arXiv:2507.10395v2`, one minor discrepancy in the printed pseudocode of Algorithm 3 was identified and verified with a concrete counterexample and sharp repair:

- **Algorithm 3 (`\label{alg:control_flow}`, `coherent_FTQC_v1.64_clean.tex`, lines 1103–1142, specifically line 1137, `arXiv:2507.10395v2`)**: In the printed control flow, when the first $Z$-syndrome check gives `mZ1 = 0`, the first $X$-syndrome check gives `mX1 ≠ 0`, and the second $Z$-syndrome check gives `mZ2 = 0`, line 1137 applies a $Z$-correction decoded directly from `mX1` without re-measuring a second $X$-syndrome `mX2`. Under Weak FTEC (`\label{def:weak_FTEC}`, `IsWeakFTEC`), Condition (a) (`IsCorrectableByPerfectDecoding`) requires that for $e_1 + e_2 \le t = 1$, the output differs from the input codeword by a Pauli error of weight $\le 1$ (ideal-decoder correctability, not weight $0$). When a single mid-round fault `pauliZ 4` occurs during the `mX1` measurement on `ceCSS1413` ($e_1 = 0, e_2 = 1$, after $g_1$ and before $g_2$), `pauliZ 4` remains on the data while `mX1` reports the mismatched partial syndrome `010`; applying the `mX1`-derived weight-`1` $Z$-correction (`pauliZ 2` or `pauliZ 3`) on top of `pauliZ 4` yields a **weight-2** error (`pauliZ 2 * pauliZ 4` or `pauliZ 3 * pauliZ 4`), which is stabilizer-equivalent to `pauliZ 0 * \bar{Z}` (weight `1` from the wrong logical codeword $\bar{Z}\ket{+}_L$) and therefore violates Weak FTEC Condition (a). This printed flow is formalized in `Papers.arxiv_2507_10395.algControlFlowOutcome` and refuted in `Papers.arxiv_2507_10395.algControlFlow_fails_weakFTEC_ceCSS1413`.
- **Sharp repair (matching Appendix A.12, `coherent_FTQC_v1.64_clean.tex`, lines 3197–3201)**: In the paper's own proof of Theorem 11, the intended control flow on the `mZ1 = 0, mX1 ≠ 0, mZ2 = 0` branch (and symmetrically after detecting a nonzero initial `mZ1`) performs a second $X$-syndrome measurement `mX2` and applies the $Z$-correction decoded from `mX2`. Formalizing that repaired control flow (`repairedControlFlowOutcome` and the collective-coherent interleaved variant `repairedCEControlFlowOutcome`) recovers the full Weak $1$-FTEC theorem (`repairedControlFlow_satisfies_weakFTEC`, `repairedCEControlFlow_satisfies_weakFTEC`, and `ceCSS1213_ceCSS1413_ceCSS1433_weakFTEC_protocols`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
