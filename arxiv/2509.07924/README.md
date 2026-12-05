# Lean 4 Formalization of `arXiv:2509.07924`

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, structural theorems, quantum
circuit constructions, and evaluation-metric properties underlying the empirical hybrid
quantum-classical study *A Non-Monotonic Relationship: An Empirical Analysis of Hybrid Quantum
Classifiers for Unseen Ransomware Detection* (`arXiv:2509.07924`) by Huu Phu Le, Phuc Hao Do,
Vo Hoang Long Nguyen, and Nang Hung Van Nguyen.

All declarations live inside `namespace Papers.arxiv_2509_07924` and are proved with zero
`sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), reusing
canonical carriers from `Mathlib`, `TauCeti`, and `CslibFrontier`. The source manuscript is an
empirical benchmark comparing Scikit-learn/XGBoost baselines against Qiskit v1.4.4 VQC runs on an
external ransomware dataset; this package formalizes every mathematical equation (Equations (1)–(8)),
the metric framework of Algorithm 1, and exact arithmetic properties of Tables 1–2, while the
empirical Python/Qiskit runtime measurements themselves are experimental data rather than
mathematical theorems.

## Source & Attribution

- **Title**: *A Non-Monotonic Relationship: An Empirical Analysis of Hybrid Quantum Classifiers for Unseen Ransomware Detection*
- **Author(s)**: Huu Phu Le, Phuc Hao Do, Vo Hoang Long Nguyen, Nang Hung Van Nguyen
- **Copyright**: Copyright © 2025 Huu Phu Le, Phuc Hao Do, Vo Hoang Long Nguyen, Nang Hung Van Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.07924 (`arXiv:2509.07924v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2509_07924/ClassicalBaseline.lean` — Logistic regression probability model (§3.3,
  Eq. (1)) built on `Mathlib.Analysis.SpecialFunctions.Sigmoid` (`Real.sigmoid`).
- `Papers/arxiv_2509_07924/PCA.lean` — Principal Component Analysis trace maximization and
  projection (§3.4.1, Eqs. (2)–(3)), Ky Fan global optimality via
  `TauCeti.Analysis.InnerProductSpace.KyFan`, Frobenius reconstruction-error decomposition,
  diminishing marginal variance gain, and strict information-bottleneck ceiling.
- `Papers/arxiv_2509_07924/QuantumClassifier.lean` — Variational Quantum Classifier (§3.4.2,
  Eqs. (4)–(8)) built on `CslibFrontier`'s `Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate`,
  `Cslib.Quantum.Circuit`, `Cslib.Quantum.pauliZPow`, `Cslib.Quantum.ket`, and
  `Cslib.Quantum.prodState`, plus `Mathlib.Analysis.Normed.Algebra.MatrixExponential`.
- `Papers/arxiv_2509_07924/EvaluationMetrics.lean` — Binary classification evaluation metrics
  (`ConfusionMatrix`, accuracy, precision, recall, F1 harmonic-mean identity) for Algorithm 1 and
  Section 4, plus exact verification of the reported Table 1 and Table 2 empirical trends.

## Paper-to-Lean Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2509_07924` | Summary |
| :--- | :--- | :--- |
| §3.3 Eq. (1) (`main.tex:155–157`) | `logisticProb`, `logisticProb_eq_inv`, `logisticProb_mem_Ioo`, `one_sub_logisticProb`, `log_odds_logisticProb`, `half_le_logisticProb_iff`, `hasDerivAt_logisticProb_bias`, `logisticLoss_pos`, `logisticProb_nonvacuous_witness` | Logistic regression model on `Real.sigmoid`, open-interval bounds, log-odds identity, half-space boundary, derivative, and positive cross-entropy loss. |
| §3.4.1 Eqs. (2)–(3) (`main.tex:165–171`) | `pcaScatter`, `pcaProject`, `pcaVariance`, `pcaVariance_eq_frobeniusNormSq`, `pcaVariance_orthogonal_invariant`, `pcaReconstructionError_add_variance`, `pcaVariance_le_optimal`, `exists_pcaMaximizer` | Exact Frobenius identity, orthogonal invariance, Pythagorean reconstruction-error law, Ky Fan upper bound, and existence of a global orthonormal PCA maximizer. |
| §3.4.1 Information Bottleneck (`main.tex:172, 269, 308`) | `pcaOptimalVariance_mono`, `pcaOptimalVariance_full`, `pcaOptimalVariance_diminishing_returns`, `pcaExplainedVarianceRatio_mem_Icc`, `pcaExplainedVarianceRatio_lt_one_of_tail_pos`, `pca_nonvacuous_witness` | Monotonicity, full recovery at `n = D`, concavity (diminishing returns), and strict explained-variance ceiling `< 1` whenever omitted components carry positive variance. |
| §3.4.2 Eq. (4) (`main.tex:193–195`) | `pauliZOn`, `pauliZZOn`, `zzFeatureMapMatrix`, `zzFeatureMapMatrix_eq_diagonal`, `zzFeatureMapMatrix_mem_unitaryGroup`, `zzFeatureMapUnitary` | Matrix-exponential product `U_{Φ(x)}` on `Cslib.Quantum.pauliZPow`, closed-form diagonal phase formula, and unitarity. |
| §3.4.2 Eqs. (5)–(6) (`main.tex:197–204`) | `allZeroKet`, `literalEncodedState`, `ryMatrix_mem_unitaryGroup`, `realAmplitudesRY`, `realAmplitudesCircuit`, `vqcFinalState`, `norm_literalEncodedState`, `norm_vqcFinalState` | `RealAmplitudes` (`R_y` + CNOT) ansatz circuits in `Cslib.Quantum.Circuit` and unit-norm preservation. |
| §3.4.2 Eq. (7) (`main.tex:206–209`) | `vqcExpectation`, `pauliZ0Observable`, `vqcExpectation_real_and_mem_Icc` | Reality and `[-1, 1]` range of `⟨ψ \| M \| ψ⟩` for every Hermitian involutive observable (including `Z_0 ⊗ I_{n-1}`) and unit state. |
| §3.4.2 Eq. (8) (`main.tex:211–214`) | `vqcMSECost`, `vqcMSECost_mem_Icc_and_eq_zero_iff`, `vqc_fourQubit_nonvacuous_witness` | `[0, 4]` bounds and zero-loss characterization for binary-label MSE, witnessed on a 4-qubit `RealAmplitudes` circuit. |
| §3.4.2 Literal Eqs. (4)–(7) vs. Hadamard `ZZFeatureMap` (`main.tex:192–214`) | `literalEncodedState_eq_globalPhase`, `literalVqcExpectation_indep_of_input`, `literalVqcMSECost_ge_labelVariance`, `hadamardLayer_allZeroKet_apply`, `hadamardZZEncodedState_entangled`, `hadamardVqcExpectation_depends_on_input` | Global-phase collapse and input-independence of literal Eqs. (4)–(7), contrasted with entanglement and full `[-1, 1]` input sensitivity when `H^{⊗ n}` is prepended. |
| Alg. 1, §4, Tables 1–2 (`main.tex:126–151, 174–187, 246–266`) | `ConfusionMatrix`, `accuracy_mem_Icc`, `precision_mem_Icc`, `recall_mem_Icc`, `f1Score_mem_Icc`, `f1Score_eq_harmonicMean`, `f1Score_between_precision_recall`, `recall_strictAnti_fn`, `table1_explainedVariance_properties`, `table2_nonMonotonic_and_deficit`, `confusionMatrix_nonvacuous_witness` | Classification metric bounds, F1 harmonic-mean identity, recall sensitivity to false negatives, and exact verification of Table 1 variance and Table 2 non-monotonicity/deficit inequalities. |

## Formalization Notes

1. **Initial Hadamard layer in Equations (4)–(5) (`main.tex:192–199`, `arXiv:2509.07924`):**
   Section 3.4.2 describes the feature map circuit as Qiskit's `ZZFeatureMap` ("a second-order
   Pauli expansion that introduces entanglement through two-qubit interactions"), but Equations
   (4)–(5) write the diagonal operator
   `U_{Φ(x)} = ∏_j exp(-i x_j Z_j) ∏_{j<k} exp(-i (x_j - x_k)^2 Z_j Z_k)` applied directly to
   `|0⟩^{⊗ n}` without the initial Hadamard layer `H^{⊗ n}`. Because `|0⟩^{⊗ n}` is a joint
   `+1`-eigenstate of every `Z_j` and `Z_j Z_k`, the literal state of Equation (5) reduces to a
   scalar global phase `exp(-i φ(x)) • |0⟩^{⊗ n}`
   (`Papers.arxiv_2509_07924.literalEncodedState_eq_globalPhase`), which is unentangled and
   makes the literal Equation (7) expectation value completely independent of `x` for every
   unitary ansatz `U` and observable `M`
   (`Papers.arxiv_2509_07924.literalVqcExpectation_indep_of_input`), forcing the literal
   Equation (8) MSE to be at least the label variance `ȳ (1 - ȳ)`
   (`Papers.arxiv_2509_07924.literalVqcMSECost_ge_labelVariance`). The paper's Python
   experiments execute Qiskit v1.4.4's library `ZZFeatureMap`, which prepends `H^{⊗ n}` (and uses
   Qiskit's default interaction factor `(π - x_j)(π - x_k)`). Formalizing the Hadamard-initialized
   state `hadamardZZEncodedState x = U_{Φ(x)} H^{⊗ n} |0⟩^{⊗ n}` confirms both genuine 2-qubit
   entanglement (`Papers.arxiv_2509_07924.hadamardZZEncodedState_entangled`) and non-constant
   predictions spanning `[-1, 1]` under a single `RealAmplitudes` `R_y(π/2)` layer
   (`Papers.arxiv_2509_07924.hadamardVqcExpectation_depends_on_input`).
2. **Non-degeneracy hypotheses on ratios:** Theorems involving division by total scatter variance
   (`pcaExplainedVarianceRatio_mem_Icc`), training-set size (`vqcMSECost_mem_Icc_and_eq_zero_iff`,
   `literalVqcMSECost_ge_labelVariance`), or confusion-matrix totals (`ConfusionMatrix.*`) carry
   standard positivity guards (`X ≠ 0`, `0 < m`, `0 < cm.total`, `0 < cm.tp`, etc.) to rule out
   zero denominators.
