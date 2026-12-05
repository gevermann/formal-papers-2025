# Evaluation of Privacy-aware Support Vector Machine (SVM) Learning using Homomorphic Encryption

Lean 4 (`v4.36.0`) formalization of the algebraic, cryptographic, and classification structures,
equations, and encrypted inference algorithm in William J. Buchanan and Hisham Ali, *Evaluation of
Privacy-aware Support Vector Machine (SVM) Learning using Homomorphic Encryption*
(`arXiv:2503.04652`).

## Source & Attribution

- **Title**: *Evaluation of Privacy-aware Support Vector Machine (SVM) Learning using Homomorphic Encryption*
- **Author(s)**: William J Buchanan, Hisham Ali
- **Copyright**: Copyright © 2025 William J Buchanan, Hisham Ali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.04652 (`arXiv:2503.04652`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The source preprint `arXiv:2503.04652` is primarily an experimental performance evaluation of
OpenFHE CKKS homomorphic encryption applied to `scikit-learn` Linear and Polynomial Support Vector
Machine (SVM) models on the UCI Iris dataset. The empirical hardware benchmarks, runtime tables,
plots, Python code listings, and terminal logs (§4, §6, §7, and Appendices A–B) are experimental
observations rather than mathematical theorems and are outside the formal theorem scope.

This package formalizes, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
all concrete mathematical definitions, algebraic identities, homomorphic encryption operations,
encrypted SVM classification procedures, and quantitative soundness theorems corresponding to
§2.6–2.8, §3.2–3.4, §5.2 (`alg:homomorphic_svm`), and Appendix A's packed-slot linear SVM
pipeline:

1. **Negacyclic Cyclotomic Ring & Canonical Embedding** (`Cslib.Negacyclic` and
   `Cslib.Crypto.negacyclicEquiv`): binary/ternary polynomial encodings (§2.6 Eqs. 1–2, §2.7.1
   Eq. 11), primitive `2n`-th roots of unity `ζ_j`, the canonical embedding ring homomorphism
   `intCanonicalEmbed : Cslib.Negacyclic ℤ n →+* (Fin n → ℂ)`, odd-index Galois slot
   automorphisms `galoisMap`, and modular `ZMod q` no-wrap recovery via
   `TauCeti.ZMod.valMinAbs_intCast_of_two_mul_natAbs_lt`.
2. **Symmetric BFV/BGV RLWE Scheme** (§2.6 Eqs. 3–10): lift-invariance of modular scaling-rounding,
   exact decryption recovery (both general `q = Δ t + r_q` and exact-divisibility `t ∣ q`),
   homomorphic addition soundness, Fan–Vercauteren degree-2 tensor multiplication soundness under
   an explicit polynomial noise budget, and an unconditional non-degenerate joint witness.
3. **Concrete RLWE-Based CKKS Arithmetic & Algorithm 1 (`alg:homomorphic_svm`)** (§2.7, §3.4.1,
   §5.2, Appendix A): concrete RLWE encryption/decryption, addition, finite sums,
   plaintext-ciphertext multiplication, rescaling (`ckksRescale`), key-switching relinearization
   (`ckksMulRelin`), full multiplication (`ckksMul`), iterative exponentiation (`ckksPow`), Galois
   rotation key-switching (`ckksRotate`), margin-based sign-preservation theorems for Algorithm 1
   (`homomorphicLinearSvm_correct`, `homomorphicPolySvm_correct`), bridge to
   `Cslib.MachineLearning.hingeLoss` and Appendix A's dual polynomial kernel SVM, Appendix A's
   4-feature packed-slot OpenFHE pipeline on `Cslib.Negacyclic ℤ 8`, unconditional non-degenerate
   joint witnesses, and a small-scale misclassification sharpness witness.
4. **Section 2.8 & Section 3.2–3.3 Mathematical Primitives**: concrete quadratic polynomial
   evaluation `p(2) = 33`, logistic/sigmoid properties via Mathlib's `Real.sigmoid`, Euclidean
   inner-product angle identity via `InnerProductGeometry.cos_angle_mul_norm_mul_norm`, 3×3
   vector–matrix product analysis, and Pearson chi-square GWAS statistic properties.

## Module Structure

All declarations live strictly inside `namespace Papers.arxiv_2503_04652`:

- `Papers/arxiv_2503_04652.lean`: root re-export module importing the three leaf modules below.
- `Papers/arxiv_2503_04652/Defs.lean`: core definitions on `Cslib.Negacyclic`, canonical embedding,
  Galois automorphisms, BFV/CKKS structures and operations, SVM decision functions, Algorithm 1
  (`homomorphicSvmAlgorithm`), and Section 2–3 primitives.
- `Papers/arxiv_2503_04652/BfvPrimitives.lean`: binary/ternary encoding proofs, BFV decryption,
  homomorphic addition and Fan–Vercauteren degree-2 multiplication soundness, Section 2–3 primitive
  proofs, joint BFV witness, and source-note counterexamples.
- `Papers/arxiv_2503_04652/CkksSvm.lean`: CKKS embedding and Galois rotation theorems,
  quantitative rescaling/relinearization/multiplication/power bounds, Algorithm 1 classification
  fidelity theorems, Appendix A packed-slot linear SVM correctness, hinge-loss bridge, joint SVM
  witness, and small-scale sharpness witness.

## Source Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2503_04652`) |
| :--- | :--- |
| §2.6 Eqs. 1–2 (`main.tex:159-169`), §2.7.1 Eq. 11 (`main.tex:256-258`) | `binaryPoly`, `binaryPoly_injective`, `binaryPoly_isBinary`, `IsBinaryPoly.isTernary`, `toIntPolynomial_binaryPoly_eval_two`, `binary_101101_poly_example` |
| §2.6 Eqs. 3–8 (`main.tex:171-194`) | `IsPrimePowerModulus`, `BfvParams`, `bfvEncrypt`, `bfvDecrypt`, `bfvEncrypt_phase`, `bfvDecrypt_bfvEncrypt_general`, `bfvDecrypt_bfvEncrypt`, `bfvLiteralDecrypt_ne_plaintext_counterexample` |
| §2.6 Eqs. 9–10 (`main.tex:198-201`) | `bfvAdd`, `bfvDecrypt_bfvAdd`, `bfvEncrypt_add_ne_bfvAdd_counterexample`, `bfvMulTensor`, `bfvDecryptDeg2`, `bfvDecryptDeg2_bfvMulTensor`, `bfv_operations_joint_witness` |
| §2.7 (`main.tex:240-247`) | `canonicalEmbed`, `intCanonicalEmbed`, `CkksCiphertext`, `CkksRelinKey`, `ckksEncrypt`, `ckksDecrypt`, `ckksRescale`, `ckksMulRelin`, `ckksMul`, `ckksDecrypt_ckksEncrypt_error`, `ckksDecrypt_ckksRescale_error`, `ckksDecrypt_ckksMulRelin_error`, `ckksDecrypt_ckksMul_error`, `ckksPhase_liftCentered_mod_eq` |
| §2.8 (`main.tex:273`) | `examplePoly`, `examplePoly_eval_two` |
| §3.2.1 (`main.tex:330`) | `logisticFunction` (`Real.sigmoid`), `logisticFunction_eq_one_div`, `logisticFunction_mem_Ioo`, `logisticFunction_neg`, `logisticFunction_zero`, `logisticFunction_strictMono` |
| §3.2.2 (`main.tex:347`) | `inner_eq_norm_mul_norm_mul_cos_angle` |
| §3.2.3 (`main.tex:352-377`) | `paperWeightMatrix`, `paperDisplayedVecMatrixProduct`, `paperDisplayedVecMatrixProduct_eq_mulVec`, `paperDisplayedVecMatrixProduct_ne_vecMul_counterexample`, `paperDisplayedVecMatrixProduct_eq_vecMul_of_symm` |
| §3.3.1 (`main.tex:399`) | `chiSquareStat`, `chiSquareStat_nonneg`, `chiSquareStat_eq_zero_iff` |
| §3.4.1 (`eq:ckks_encryption`–`eq:final_classification`, `main.tex:467-534`) & §5.2 Algorithm 1 (`alg:homomorphic_svm`, `main.tex:663-692`) | `linearSvmScore`, `polySvmScore`, `svmClassify`, `SvmKernel`, `encryptedLinearSvmCt`, `encryptedSvmDecisionCt`, `homomorphicSvmAlgorithm`, `ckksDecrypt_ckksPow_error`, `homomorphicLinearSvm_correct`, `homomorphicPolySvm_correct`, `homomorphicLinearSvm_correct_of_hingeLoss_zero`, `homomorphicSvm_joint_witness`, `ckks_small_scale_misclassification_witness` |
| Appendix A (`main.tex:1024, 1048-1083`) | `dualPolySvmScore`, `dualPolySvmScore_rankOne_eq_polySvmScore`, `galoisMap`, `intCanonicalEmbed_galoisMap`, `CkksRotKey`, `ckksRotate`, `ckksDecrypt_ckksRotate_error`, `irisSlotIndex`, `galoisSlotPerm_five_pow_iris`, `openFhePackedLinearSvmCt`, `openFhePackedLinearSvm_slot0_error` |

## Formalization Notes

1. **BFV decryption parenthesization (§2.6 Eq. 5, `main.tex:184`, `arXiv:2503.04652`):**
   Equation 5 displays $m = \lfloor \frac{t}{q}(c_0 + c_1) \cdot \mathbf{s} \rceil$, placing
   parentheses around $c_0 + c_1$ so that $\mathbf{s}$ multiplies $c_0$ as well as $c_1$, whereas
   Equation 6 (`main.tex:190`) expands $c_0 + c_1 \cdot \mathbf{s}$ so that
   $\mathbf{a}\mathbf{s} - \mathbf{a}\mathbf{s}$ cancels. The theorem
   `Papers.arxiv_2503_04652.bfvLiteralDecrypt_ne_plaintext_counterexample` verifies that the
   literal Eq. 5 parenthesization fails to recover `m = 1` even at zero noise for
   `n = 2, t = 2, q = 16, s = X`, while the intended Eq. 6 formula `bfvDecrypt` recovers `m`
   exactly (`bfvDecrypt_bfvEncrypt` and `bfvDecrypt_bfvEncrypt_general`).

2. **Homomorphic ciphertext identities vs. decryption soundness (§2.6 Eqs. 9–10, `main.tex:199-200`, `arXiv:2503.04652`):**
   Equations 9–10 write $\mathrm{Enc}(m_1 + m_2) = \mathrm{Enc}(m_1) + \mathrm{Enc}(m_2)$ and
   $\mathrm{Enc}(m_1 \cdot m_2) = \mathrm{Enc}(m_1) \cdot \mathrm{Enc}(m_2)$ as schematic
   homomorphic shorthand. Because RLWE encryption involves fresh random masks $\mathbf{a}$ and
   noise $e$, raw ciphertext equality does not hold across independent encryptions
   (`bfvEncrypt_add_ne_bfvAdd_counterexample`), while homomorphic decryption soundness holds
   exactly under explicit noise bounds (`bfvDecrypt_bfvAdd` and `bfvDecryptDeg2_bfvMulTensor`).

3. **Vector–matrix product transpose indexing (§3.2.3, `main.tex:352-377`, `arXiv:2503.04652`):**
   In §3.2.3, the row vector $v_1 = [x_1, x_2, x_3]$ and 3×3 matrix $m_1$ with rows
   $[w_{11}, w_{21}, w_{31}]$, $[w_{12}, w_{22}, w_{32}]$, $[w_{13}, w_{23}, w_{33}]$ are
   followed by the expansion
   $[x_1 w_{11} + x_2 w_{21} + x_3 w_{31}, x_1 w_{12} + x_2 w_{22} + x_3 w_{32}, x_1 w_{13} + x_2 w_{23} + x_3 w_{33}]$.
   This expression equals `v₁ ᵥ* m₁ᵀ` (row-by-row inner products, `paperDisplayedVecMatrixProduct_eq_mulVec`)
   rather than the standard row-vector–matrix product `v₁ ᵥ* m₁`, as witnessed for an asymmetric
   matrix by `paperDisplayedVecMatrixProduct_ne_vecMul_counterexample`; the two coincide whenever
   $m_1$ is symmetric (`paperDisplayedVecMatrixProduct_eq_vecMul_of_symm`).

4. **Polynomial SVM formulation (§3.4.1 `eq:svm_polynomial_decision`, `main.tex:504` vs. Appendix A, `main.tex:1024`, `arXiv:2503.04652`):**
   Section 3.4.1 and Algorithm 1 write the polynomial decision function in primal-like form
   $f_{\mathrm{poly}}(\mathbf{x}) = (\mathbf{w}^T \mathbf{x} + b)^d$, while Appendix A trains
   `sklearn.svm.SVC(kernel='poly', degree=3, gamma=2)`, which evaluates a dual support-vector
   kernel expansion $\sum_i \alpha_i (\gamma \langle \mathbf{s}_i, \mathbf{x} \rangle + c_0)^d + b_0$.
   Both are formalized (`polySvmScore` and `dualPolySvmScore`), and
   `dualPolySvmScore_rankOne_eq_polySvmScore` records the exact single-support-vector
   specialization.
