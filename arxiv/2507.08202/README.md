# Quantum Properties Trojans (QuPTs) for Attacking Quantum Neural Networks (`arXiv:2507.08202`)

Lean 4 formalization of the mathematical models, quantum circuit identities, depolarizing noise
channel formulations, Walsh–Hadamard Quantum Fourier Transform analysis, and binary
classification metric properties in Sounak Bhowmik, Travis S. Humble, and Himanshu Thapliyal,
*Quantum Properties Trojans (QuPTs) for Attacking Quantum Neural Networks* (`arXiv:2507.08202`).

## Source & Attribution

- **Title**: *Quantum Properties Trojans (QuPTs) for Attacking Quantum Neural Networks*
- **Author(s)**: Sounak Bhowmik, Travis S. Humble, Himanshu Thapliyal
- **Copyright**: Copyright © 2025 Sounak Bhowmik, Travis S. Humble, Himanshu Thapliyal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.08202 (`arXiv:2507.08202`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, circuit constructions, noise-channel
identities, interference derivations, and classification-metric formulas presented in
`main.tex`, built directly on canonical quantum computing and
linear-algebra carriers from `CslibFrontier` (`Cslib.Quantum.Qubits`, `Circuit`, `Gate`,
`PlacedGate`, `IsDensityMatrix`, `pureState`, `partialTraceLeft`, `prodState`, `pauliX`,
`pauliZ`, `pauliString`, `sum_pauliTwirl`, `hadamardCodes`, `Gate.controlled`) and `Mathlib`.
All theorems are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The empirical MNIST binary-classification training runs and PennyLane / IonQ Aria-1 simulator
measurements reported in Sections V–VI (Tables I–II) are experimental benchmarks outside formal
proof scope; however, the depolarizing Kraus noise model parameterized by the IonQ Aria-1
rates (`r_{1q} = 5×10⁻⁴`, `r_{2q} = 13.3×10⁻³`) and the algebraic balanced all-negative
collapse explaining the Class-C metrics in Table II are proved formally.

## Modules & Correspondence with `arXiv:2507.08202`

| Module | Source section (`main.tex`) | Formalized content |
| :--- | :--- | :--- |
| `Papers.arxiv_2507_08202.Defs` | Sections II-A, IV-A, V-A, VI (`104–116`, `144`, `171`, `278`, `323–331`) | Ground state `groundState`, pure/density expectation values (`expectationVal`, `densityExpectation`, `densityExpectation_pureState`), single-wire Pauli operators (`wirePauliX`, `wirePauliZ`, `trace_wirePauliZ`), QNN model `QNN`, circuit adjoint `circuitDagger`, unitary gate primitives (`swapGate`, `rzGate`, `crzGate`, `isingXXGate`, `isingYYGate`, `isingZZGate`), and `ConfusionMatrix`. |
| `Papers.arxiv_2507_08202.ClassANoiseInjector` | Sections IV-A, V-B (`143–182`, `262`, `287`) | Noiseless Class-A stealthiness (`classABlock_eq_one`, `classAOperator_eq_one`, `classACircuit_eval_eq_id`, `qnn_output_classA_noiseless`), Fig. 3(b) attack circuit (`classAFigure3bCircuit`, `classAFigure3b_noiseless_stealth`), Equation (1) noisy operator identity (`eqn_noise_injector`, `noiseInjectorPerturbation_add`), `n`-qubit depolarizing channel with Pauli-string Kraus representation (`depolarizingKraus_completeness`, `depolarizingKraus_action`, `isDensityMatrix_depolarizingChannel`), and depth-`d` exponential attenuation of traceless observables (`noisyClassA_eq`, `densityExpectation_noisyClassA_wirePauliZ`, `tendsto_norm_densityExpectation_noisyClassA`). |
| `Papers.arxiv_2507_08202.ClassBAncillaTrigger` | Sections III, IV-B, VI-A (`136`, `184–198`, `339`) | Ancilla-controlled unitary `controlledUnitary`, config-file Pauli-`X` trigger `ancillaTriggerOp`, benign stealthiness (`controlledUnitary_prodState_false`, `partialTraceLeft_controlledUnitary_benign`, `expectationVal_controlledUnitary_benign`), malicious activation (`classB_triggered_eval`, `expectationVal_classB_triggered`), noiseless identity (`classB_noiseless_eq_one`), triggered noisy equivalence to Class-A (`classBNoisyChannel_triggered`), and Trojan-shield CNOT pair analysis (`ancillaToQubitCNOT_mul_self`, `qubitToAncillaCNOT_mul_self`, `alternatingCNOT_aq_qa_ket`, `alternatingCNOT_qa_aq_ket`). |
| `Papers.arxiv_2507_08202.ClassCHadamardImplant` | Section IV-C (`200–228`, `303–306`) | Bitwise inner product `bitDot`, phase factor `phaseFactor` and parity characterization (`phaseFactor_eq_ite_even`), Walsh–Hadamard unitary `hadamardTensor` and gate-level layer `hadamardLayerCircuit` (`hadamardLayerCircuit_matrix`), exact QFT formula over `ℤ₂ⁿ` (`hadamardLayer_eval_eq`, `hadamardLayer_eval_sum_ket`), consistency with `Cslib.Quantum.hadamardCodes` (`hadamardLayer_eval_groundState_eq_hadamardCodes`), uniform spreading (`hadamardLayer_eval_ket_measureProb`), constructive/destructive interference (`hadamardLayer_interference_uniform`), Pauli conjugation (`hadamardTensor_conj_wirePauliZ`, `hadamardTensor_conj_wirePauliX`), controlled Class-C benign stealthiness (`classC_benign_stealth`), and strict noiseless separation from Class-A/B (`classC_noiseless_distortion_vs_classAB`). |
| `Papers.arxiv_2507_08202.PoolingAndMetrics` | Sections V-A, VI (`278`, `323–348`) | Parameterized controlled-`R_Z` quantum pooling layer (`quantumPoolingCircuit`, `quantumPoolingCircuit_eval_ket`, `quantumPoolingCircuit_measureProb_ket`, `expectationVal_wirePauliZ_quantumPooling_ket`), binary classification metrics (`ConfusionMatrix`, `accuracyPct`, `precision`, `recallRate`, `f1Score`, `tpr`, `fpr`, `f1Score_eq_two_tp_div`), balanced all-negative collapse (`all_negative_balanced_collapse`), and unconditional joint non-vacuity witness (`witnessQNN`, `qupt_joint_nonvacuity_witness`). |

## Formalization Notes

1. **Missing figure assets and Section IV-B Trojan-shield wiring (`main.tex:187`, Fig. 4):**
   The PNG figure files referenced in `main.tex` (`QNN.png`, `Qcompiler.png`, `Class-AQuPT.png`,
   `Class-A_attack_U.png`, `Class-BQuPT.png`, `Class-CQuPT_Hadamard.png`, `Quanvolution.png`) are
   not included in the staged TeX source. In Section IV-B (`main.tex:187`), the Trojan-shield is
   described in prose as "a pair of cross-connected C-NOT gates, between the ancilla and any
   other qubits used in the original QNN" and stated to have no meaningful impact on circuit
   outcomes in either benign or malicious regimes. Because Fig. 4 (`Class-BQuPT.png`) is absent,
   `Papers.arxiv_2507_08202.ClassBAncillaTrigger` proves the exact unitary behavior of both
   possible wirings:
   - A **same-direction** CNOT pair (`CNOT_{a→i} ∘ CNOT_{a→i}` or `CNOT_{i→a} ∘ CNOT_{i→a}`)
     cancels to the exact identity in both benign and malicious cases
     (`ancillaToQubitCNOT_mul_self`, `qubitToAncillaCNOT_mul_self`).
   - An **alternating-direction** CNOT pair (`CNOT_{i→a} ∘ CNOT_{a→i}` or
     `CNOT_{a→i} ∘ CNOT_{i→a}`) does *not* cancel to the identity (`alternatingCNOT_aq_qa_ket`,
     `alternatingCNOT_qa_aq_ket`): in particular, `CNOT_{i→a} ∘ CNOT_{a→i}` flips the Pauli-`Z`
     expectation on wire `i` from `+1` to `-1` in the malicious state `|1⟩ ⊗ |0^{⊗ n}⟩`
     (`expectationVal_alternatingCNOT_aq_qa_malicious_flips_Z`), and `CNOT_{a→i} ∘ CNOT_{i→a}`
     alters the Pauli-`Z` expectation on wire `i` from `-1` to `+1` in the benign state
     `|0⟩ ⊗ |1^{⊗ n}⟩` (`expectationVal_alternatingCNOT_qa_aq_benign_alters_Z`).

2. **Noisy operator Eq. (1) and depolarizing Kraus channel (`main.tex:145–149, 287`):**
   Equation (1) (`eqn: noise_injector`) writes
   `Ũ† ∘ Ũ = (N_{U†} ∘ U†) ∘ (N_U ∘ U) = U† U + δ = I + δ` at the operator level without fixing a
   specific noise map in Section IV-A, while Section V-B (`main.tex:287`) specifies the
   depolarizing channel via Kraus operators parameterized by `r_{1q} = 5×10⁻⁴` and
   `r_{2q} = 13.3×10⁻³`. Both formulations are formalized: `eqn_noise_injector` and
   `noiseInjectorPerturbation_add` give the exact linear-operator identity and perturbation
   expansion, while `depolarizingKraus_completeness`, `depolarizingKraus_action`, and
   `noisyClassA_eq` establish the CPTP Pauli-string Kraus representation and exact `(1 - p)^{2d}`
   signal attenuation for depth-`d` Class-A / triggered Class-B noise injectors.

3. **Precision denominator under all-negative predictions (`main.tex:346`):**
   Section VI-B notes that when Class-C causes the binary classifier to label every test sample as
   class `0`, precision is undefined due to `0 / 0` division. Rather than relying on Lean's
   totalized `0 / 0 = 0`, `ConfusionMatrix.all_negative_balanced_collapse` explicitly proves
   `cm.tp + cm.fp = 0` alongside `cm.accuracyPct = 50`, `cm.recallRate = 0`, and `cm.f1Score = 0`.
