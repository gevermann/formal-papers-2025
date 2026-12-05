# `\texttt{Range-Arithmetic}`: Verifiable Deep Learning Inference on an Untrusted Party

Lean 4 formalization of the mathematical definitions, protocols, and theorems in
`arXiv:2505.17623`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *\texttt{Range-Arithmetic}: Verifiable Deep Learning Inference on an Untrusted Party*
- **Author(s)**: Ali Rahimi, Babak H. Khalaj, Mohammad Ali Maddah-Ali
- **Copyright**: Copyright © 2025 Ali Rahimi, Babak H. Khalaj, Mohammad Ali Maddah-Ali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.17623 (`arXiv:2505.17623`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

All formal mathematical definitions, lemmas, theorems, algebraic protocol reductions, and modular
layer-composition results in Sections 2, 3, and Appendices A–B of `arXiv:2505.17623` are formalized
inside `namespace Papers.arxiv_2505_17623` (empirical Python benchmarks and MNIST timing plots in
Section 4 are out of scope; the Section 4.1 fixed-point parameters `t = 6, s = 8` are exercised in
the concrete witness `nonvacuity_witness`).

Upstream canonical carriers and theorems reused directly:

| Concept | Upstream Module | Upstream Declaration(s) |
| :--- | :--- | :--- |
| Symmetric residues | `Mathlib.Data.ZMod.ValMinAbs` | `ZMod.valMinAbs`, `ZMod.valMinAbs_mem_Ioc`, `ZMod.valMinAbs_spec` |
| Multilinear extensions | `CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension` | `Cslib.BitString.indicatorPoly`, `Cslib.BitString.multilinearExtension`, `Cslib.BitString.eval_multilinearExtension`, `Cslib.BitString.multilinearExtension_mem_restrictDegree` |
| Schwartz–Zippel lemma | `CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel` | `MvPolynomial.card_filter_eval_eq_mul_card_le`, `MvPolynomial.card_filter_eval_eq_zero_mul_card_le` |
| Sum-check protocol | `CslibFrontier.Computability.Interactive.Sumcheck` | `Cslib.Interactive.Sumcheck.proof`, `proof_complete`, `proof_sound` |
| Uniform finite probability | `Cslib.Probability.PMF`, `CslibFrontier.Probability.PMF.Uniform` | `Cslib.Probability.PMF.uniformOfFintype`, `toOuterMeasure_uniformOfFintype` |
| Matrices | `Mathlib.Data.Matrix.Mul` | `Matrix`, `Matrix.mul_apply` |

## Module Structure & Source Correspondence

| Source Item (`main.tex`) | Module | Lean Declaration(s) in `Papers.arxiv_2505_17623` |
| :--- | :--- | :--- |
| Def. 2.1 (`main.tex:198-202`): Symmetric finite field $\mathbb{F}_p$ | `SymmetricField.lean` | `symmetricResidueSet`, `symRep`, `symRepEquiv`, `symRep_neg`, `symRep_add_modEq`, `symRep_mul_modEq` |
| §2.1 (`main.tex:241-251`): Fixed-point format & rounding $\mathfrak{R}$ | `SymmetricField.lean` | `IsFixedPoint`, `roundOp`, `roundErr`, `roundOp_decomp`, `roundErr_bounds`, `roundOp_nearest_int`, `roundOp_bounds_of_isFixedPoint` |
| Thm. 3.1 / Thm. B.1 (`\label{Range_arithmetic_correctness}`, `main.tex:392-404, 851-927`) | `SymmetricField.lean` | `range_arithmetic_correctness`, `range_arithmetic_correctness_zmod`, `range_arithmetic_correctness_of_roundOp_bounds`, `roundOp_satisfies_conditions` |
| Def. 2.2 (`\label{MLEdef}`, `main.tex:206-213`) & Eq. (1) (`\label{equation_MLE}`, `main.tex:216-221`) | `MultilinearAndSchwartzZippel.lean` | `IsMultilinear`, `IsMultilinearExtension`, `mle`, `lagrangeBasisEval`, `mle_isMultilinearExtension`, `eval_mle_eq_equation`, `mle_unique` |
| Lem. 2.1 (`\label{Schwartz}`, `main.tex:223-230`): Schwartz–Zippel | `MultilinearAndSchwartzZippel.lean` | `schwartz_zippel_multilinear`, `schwartz_zippel_multilinear_fintype`, `schwartz_zippel_multilinear_detect_ge` |
| §2.2 & Alg. 3 (`\label{Innerproduct}`, `main.tex:259-266, 576-612`): IPA | `VectorCommitAndBulletproofs.lean` | `IpaTranscript`, `ipaVerify`, `ipaHonestTranscript`, `ipa_fold_invariant`, `ipa_protocol_complete`, `ipaTranscriptGroupElems_eq` |
| §2.3 & Alg. 2 (`\label{Polycommit}`, `main.tex:268-285, 615-629`): PolyCommit | `VectorCommitAndBulletproofs.lean` | `mleBasisVec`, `polyCommitOpenP`, `polyCommit_eval_eq_inner`, `polyCommit_ipa_complete` |
| §2.5 & Alg. 6 (`\label{rangeproof}`, `main.tex:308-315, 719-746`): Range proof | `VectorCommitAndBulletproofs.lean` | `natBitVec`, `rangeDelta`, `rangeL`, `rangeR`, `rangeT`, `rangePPrime`, `rangeErrorPoly`, `rangeProof_inner_eq`, `rangeProof_commit_eq`, `rangeErrorPoly_eq_zero_iff`, `rangeProof_soundness_bound` |
| §3.1.1 (`\label{VerArith}`, `main.tex:349-384`), Eqs. (2)–(4), Algs. 4–5 | `MatrixMultiplication.lean` | `bitsToFin`, `matrixFunc`, `matrixMLE`, `matMulSumPoly`, `matMulGamma`, `matrixMul_iff_matrixFunc_sum`, `matrixMul_iff_mle_eq`, `matrixMul_random_eval_complete`, `matrixMul_random_eval_sound`, `matrixMul_random_eval_detect_ge`, `matMul_sumcheck_complete`, `matMul_sumcheck_sound` |
| §3.1.3 & Alg. 1 (`\label{algorithm1}`, `main.tex:406-461`) | `MatrixMultiplication.lean` | `matrixRoundOp`, `algorithm1_error_commit_eq`, `algorithm1_output_commit_eq`, `algorithm1_matmul_rounding_correctness` |
| §3.2 (`\label{VerArith2}`, `main.tex:473-501`), Eqs. (5)–(6), Algs. 7–8 | `ReLUAndNeuralNet.lean` | `intReLU`, `matrixReLU`, `symField_abs_unique`, `symField_relu_of_abs_and_double`, `algorithm8_relu_commit_eq`, `idMatrixMLE`, `reluEqPoly`, `reluSumcheckPoly`, `relu_sq_eq_iff_poly_zero`, `relu_sq_eq_random_sound`, `relu_sumcheck_complete`, `relu_sumcheck_sound`, `algorithm8_relu_correctness` |
| §3.3 (`main.tex:502-506`): Modular DNN composition & witness | `ReLUAndNeuralNet.lean` | `FixedPointNetwork`, `evalNetwork`, `VerifiedNetworkTrace`, `HonestNetworkInRange`, `network_verification_soundness`, `network_verification_complete`, `nonvacuity_witness` |

## Formalization Notes

- **Group notation:** The prime-order group $\mathbb{G}$ in Sections 2.2–2.5 and Appendix A is modeled additively as an `F`-module `[AddCommGroup G] [Module F G]` (aligned with `Cslib.Crypto.PrimeOrderGroupFamily`), so multi-exponentiation $\mathbf{g}^{\mathbf{a}}$ is written `vectorCommit g a = ∑ i, a i • g i`.
- **Fixed-point fractional bits and modulus generality:** In Theorem 3.1 / Theorem B.1 (`range_arithmetic_correctness`), `1 ≤ s` makes `2^(s-1)` an exact integer, and the proof uses only the bit-length bound `t + s + 3 ≤ p.size` (equivalently `2^(t+s+2) ≤ p`), so `range_arithmetic_correctness` holds for any modulus `p` of at least `t + s + 3` bits (in particular every prime `p` with at least `t + s + 3` bits). The paper's proof line 901 (`main.tex:901`) writes strict inequalities for `e₂ - e₁`, whereas the sharp bound is non-strict `-2^s + 1 ≤ e₂ - e₁ ≤ 2^s - 1`; line 909 and the theorem conclusion hold unchanged.
- **ReLU range bound in symmetric fields:** In Algorithm 8 (`algorithm8_relu_correctness`), non-negativity of `Y` in the symmetric finite field `ZMod p` (`p > 2` prime) is ensured by `2^r - 1 ≤ (p - 1) / 2` together with `0 ≤ Y_int i j < 2^r`, which guarantees `0 ≤ symRep (Y_int i j : ZMod p)`.
- **Algorithm 1 shifted range width:** The shifted range `-2^(t+1) ≤ c'_i < 2^(t+1)` (`main.tex:455`) corresponds to the `(t + 2)`-bit non-negative range `0 ≤ c'_i + 2^(t+1) < 2^(t+2)` (`range_shift_iff`).
