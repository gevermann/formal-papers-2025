# Molecular Properties from Quantum Krylov Subspace Diagonalization (`arXiv:2501.05286`)

## Source & Attribution

- **Title**: *Molecular Properties from Quantum Krylov Subspace Diagonalization*
- **Author(s)**: Oumarou Oumarou, Pauline J. Ollitrault, Cristian L. Cortes, Maximilian Scheurer, Robert M. Parrish, Christian Gogolin
- **Copyright**: Copyright © 2025 Oumarou Oumarou, Pauline J. Ollitrault, Cristian L. Cortes, Maximilian Scheurer, Robert M. Parrish, Christian Gogolin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.05286 (`arXiv:2501.05286`); DOI: https://doi.org/10.1021/acs.jctc.5c00194
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the analytical mathematical content of *Molecular Properties from Quantum Krylov Subspace Diagonalization* (`arXiv:2501.05286`, Sections 2–5 and Appendices A–B) in Lean 4 under `namespace Papers.arxiv_2501_05286`. Every definition, theorem, circuit identity, cited foundational theorem (Low–Chuang qubitization, the Quantum Signal Processing theorem, and Gilyén et al. real-part QSP polynomial completion), and source-note counterexample is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

Empirical numerical simulation benchmarks of $\mathrm{H}_2$, $\mathrm{H}_4$, $\mathrm{LiH}$, and $\mathrm{BeH}_2$ in Section 5 (`main.tex:640-726`) are computational experiments rather than proved claims; Section 5's analytical quartic variance scaling law $\mathrm{Var}[\gamma_{pq}] = \eta^4 \mathrm{Var}[\langle \psi_0 \vert f(\hat{H}) \hat{E}_{pq} f(\hat{H}) \vert \psi_0 \rangle]$ (`main.tex:707-711`) is formalized in full, along with an end-to-end non-degenerate 2-qubit Pauli LCU witness exercising the complete QKSD + QSP + coherent RDM pipeline.

## Module Structure

- `Papers/arxiv_2501_05286.lean` — Top-level umbrella re-exporting all seven submodules.
- `Papers/arxiv_2501_05286/Defs.lean` — Shared definitions and basic interface lemmas across Sections 2–4 and Appendix B.
- `Papers/arxiv_2501_05286/KrylovSubspace.lean` — Section 2.1: Krylov subspace polynomial/Chebyshev equivalence, Hankel structure and linear measurement counts (`2D - 1` / `2D - 2`), Rayleigh–Ritz characterization, Löwdin canonical orthonormalization, basis-change congruence, and spectral-threshold regularization.
- `Papers/arxiv_2501_05286/EnergyDerivatives.lean` — Section 2.2 & Appendix A: generalized eigenvalue derivative identities, matrix-power derivative product rule and exact `O(D²)` measurement counts, exact Krylov Pulay basis-response decomposition with sharp Hellmann–Feynman repairs, molecular nuclear gradient chain rule, and compiling counterexamples.
- `Papers/arxiv_2501_05286/Qubitization.lean` — Section 3.1: Pauli matrix exponentials, LCU block encoding, spectral bound `[-1, 1]`, ancilla reflection, Low–Chuang Corollary 9 invariant 2D subspaces, and Chebyshev polynomial block encoding `T_m(H)` by powers of the qubitization walk iterate `W = R_G U`.
- `Papers/arxiv_2501_05286/QSP.lean` — Section 3.2: conjugation between `W_Y` and `W_X` QSP conventions, full Quantum Signal Processing theorem (Low–Chuang / Gilyén et al. Theorem 3), and counterexample for the literal `d - 1` product upper index in Eq. `eq:qsp`.
- `Papers/arxiv_2501_05286/QSPCompletion.lean` — Section 3.2: real-part QSP polynomial completion (Gilyén et al. Corollary 5), even/odd polynomial decomposition, Figure 2 Hadamard-controlled LCU circuits, and full-space Hermitian Hamiltonian polynomial block encoding.
- `Papers/arxiv_2501_05286/CoherentRDM.lean` — Sections 4–5 & Appendix B: polynomial infinity norm `η` and normalization, QSP state-preparation decomposition (Eq. `eq:u_phi`), post-selection success probability, commutativity and joint measurability of `I ⊗ P_ν` and `R₀ (I ⊗ P_ν)`, Appendix B coherent RDM derivation (`2 ⟨Ψ₀ | P_ν | Ψ₀⟩ = η² (o₁ + o₂)`), quartic `η⁴` variance scaling, and an unconditional 2-qubit end-to-end witness.

## Upstream Library Reuse

The formalization builds directly on canonical upstream carriers rather than redefining them:

- **CslibFrontier**: `Cslib.Quantum.ket`, `Cslib.Quantum.measureProb`, `Cslib.Quantum.measure`, `Cslib.Quantum.prodState`, `Cslib.Quantum.condState`, `Cslib.Quantum.postMeasure`, `Cslib.Quantum.inner_prodState`, `Cslib.Quantum.norm_prodState`, `Cslib.Quantum.norm_condState_sq`, `Cslib.Quantum.measure_map_fst_apply`, `Matrix.IsHermitian.mem_unitaryGroup_of_mul_self`, `Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM`, `Matrix.kronecker_one_mulVec_apply`, and `Matrix.one_kronecker_mulVec_apply`.
- **TauCeti**: `TauCeti.pauli` (single-qubit Pauli matrices) and `Matrix.adjoint_toEuclideanCLM`.
- **Mathlib**: `EuclideanSpace ℂ n`, `Matrix.toEuclideanCLM`, `Matrix.IsHermitian.spectral_theorem` / `eigenvectorUnitary` / `eigenvalues`, `Matrix.PosDef` / `PosSemidef`, `Polynomial.Chebyshev.T`, `NormedSpace.exp`, `HasDerivAt`, `Complex.exists_root`, and `ProbabilityTheory.variance`.

## Main Results

| Source section / equation | Lean declaration (`Papers.arxiv_2501_05286.*`) | Summary |
| :--- | :--- | :--- |
| §2.1, Eq. `eq:monomials` (`main.tex:166-170`) | `polyKrylovSubspace_eq_krylovSubspace`, `chebyshevKrylovSubspace_eq_krylovSubspace` | Degree-indexed polynomial and Chebyshev Krylov subspaces equal the monomial Krylov subspace |
| §2.1, Eq. `eq:gen_eigen` (`main.tex:192-222`) | `overlapMatrix_posDef_iff_linearIndependent`, `isGeneralizedEigenpair_iff_ritz`, `canonical_eigenpair_iff_generalized`, `canonical_lowest_eigenvalue_le_rayleigh`, `thresholdRegularizedOverlap_posDef` | Gram-matrix positivity, Ritz characterization, Löwdin canonical orthonormalization, variational principle, and threshold regularization |
| §2.1 (`main.tex:226-237`) | `krylovHam_isHankel`, `krylovOverlap_isHankel`, `krylovOverlap_eq_krylovHam_shift`, `card_hankel_index_sums`, `card_hankel_nonzero_index_sums` | Hankel structure and exact linear measurement counts (`2D - 1` and `2D - 2`) |
| §2.2 & App. A, Eqs. `eq:general_derivative_of_gs_energy`, `eq:app1` (`main.tex:246-254`, `810-824`) | `generalizedEigenvalue_deriv_eq`, `generalizedEigenvalue_deriv_quotient_eq`, `generalizedEigenvalue_deriv_sum_eq`, `hasDerivAt_krylovHam_entry`, `hasDerivAt_krylovOverlap_entry`, `card_deriv_ordered_exponent_pairs`, `card_deriv_unordered_exponent_pairs` | Generalized eigenvalue derivative formula, matrix-power product rule, and exact `D(2D - 1)` / `D²` scaling |
| §2.2, Eqs. `eq:est_hamiltonian`, `eq:nucl_grad_chain_rule`, `eq:derivative_1rdm`, `eq:derivative_2rdm` (`main.tex:264-301`) | `krylov_energy_deriv_decomposition`, `hellmannFeynman_of_exact_eigenstate`, `hellmannFeynman_of_dim_one`, `hasDerivAt_molecularHam_oneBody`, `hasDerivAt_molecularHam_twoBody`, `molecular_nuclear_gradient_chain_rule` | Exact Pulay decomposition, sharp Hellmann–Feynman conditions, and repaired molecular nuclear gradient chain rule |
| §3.1, Eq. `eq:reflection` (`main.tex:335-379`, `680`) | `lcu_block_encoding_identity`, `lcu_eigenvalue_mem_Icc`, `ryGate_two_arccos_eq_qspSignalY`, `qubitizationIterate_action_2d`, `qubitizationIterate_subspace_invariant`, `qubitizationIterate_pow_blockEncoding` | LCU block encoding, spectral bound `[-1, 1]`, Low–Chuang invariant 2D subspaces, and Chebyshev block encoding `T_m(H)` |
| §3.2, Eq. `eq:qsp`, Fig. 1 (`main.tex:385-438`) | `qspUnitaryY_eq_qspChain_signalX`, `qsp_theorem_all`, `qsp_theorem` | Full Quantum Signal Processing theorem (repaired to `d` signal factors matching Figure 1) |
| §3.2, Fig. 2 (`main.tex:442-466`) | `real_qsp_poly_completion`, `qsp_real_part_existence`, `poly_even_odd_decomp`, `hadamardLcu_block_encoding`, `qsp_real_part_hadamardLcu`, `hadamardLcu_combine_even_odd`, `qsp_hamiltonian_block_encoding` | Real-part QSP polynomial completion, Figure 2 Hadamard-controlled LCU circuits, and full-space `f(H)` block encoding |
| §4, Eqs. `eq:normalized_f`, `eq:u_phi`, `eq:grad_gs` (`main.tex:518-567`) | `polyInfNorm_achieved`, `abs_eval_normalizedPoly_le_one`, `normalizedPoly_chebyshevCombo_scale`, `qsp_state_prep_decomp`, `post_selection_success_prob`, `qsp_state_recovery_and_energy`, `qsp_pauli_sum_recovery` | Infinity-norm normalization, QSP state-preparation decomposition, post-selection probability `P_suc`, and repaired energy/RDM recovery |
| §4 & App. B, Eqs. `eq:hadamard_test_1`, `eq:hadamard_test_2`, `eq:alt_approach`, `pr_eq:1`, `pr_eq:2` (`main.tex:588-600`, `826-845`) | `ancillaReflection_comm_one_kronecker`, `coherentObs_commute`, `coherentObs2_op_isHermitian`, `coherentObs1_eq_decomp`, `coherentObs2_eq_decomp`, `coherent_rdm_pauli_sum`, `coherent_rdm_linear_combo` | Joint measurability of `I ⊗ P_ν` and `R₀ (I ⊗ P_ν)` and full Appendix B proof of `2 ⟨Ψ₀ | P_ν | Ψ₀⟩ = η² (o₁ + o₂)` |
| §5 (`main.tex:707-711`) | `rdm_variance_quartic_scaling` | Quartic scaling `Var[η² X] = η⁴ Var[X]` |
| End-to-end witness | `witness_two_qubit_qksd_qsp_coherent_rdm` | Unconditional non-degenerate 2-qubit Pauli LCU instantiation of the full pipeline |

## Formalization Notes

During formalization of the compiled source (`arXiv:2501.05286`, `main.tex`), four localized discrepancies were observed between displayed equations and the exact underlying algebra. Each is documented below with a compiling counterexample theorem proved under standard Lean axioms and the corresponding sharp repaired theorem:

1. **Krylov basis-response (Pulay) term in Eq. `eq:derivative_1rdm` (`main.tex:294-297`):** Replacing the Krylov energy derivative of Eq. `eq:general_derivative_of_gs_energy` (`main.tex:246`) by the Hellmann–Feynman expectation value $\langle \Psi_0 \vert \hat{E}_{pq} \vert \Psi_0 \rangle$ omits the Pulay basis-response contribution $2 \operatorname{Re}\langle \Phi_0, (H - E_0 I)\Psi_0 \rangle$ arising from the parameter dependence of the Krylov basis vectors $H(\theta)^k \vert \psi_0 \rangle$. While this term vanishes for an exact eigenstate ($H \vert \Psi_0 \rangle = E_0 \vert \Psi_0 \rangle$, i.e., the converged Krylov limit) or for $D = 1$, it is generally nonzero for finite $D \ge 2$.
   - Counterexample: `Papers.arxiv_2501_05286.counterexample_finite_krylov_hellmann_feynman` (explicit 3-level diagonal Hamiltonian $H(\theta) = \mathrm{diag}(-1+\theta, -2\theta, 1+\theta)$ at $D = 2$, where $dE_0/d\theta(0) = 3/2 \ne 1/2 = \langle \Psi_0 \vert H'(0) \vert \Psi_0 \rangle$).
   - Exact decomposition and sharp repairs: `Papers.arxiv_2501_05286.krylov_energy_deriv_decomposition`, `Papers.arxiv_2501_05286.hellmannFeynman_of_exact_eigenstate`, `Papers.arxiv_2501_05286.hellmannFeynman_of_dim_one`.

2. **Two-body `1/2` prefactor in Eq. `eq:derivative_2rdm` (`main.tex:300`) and nuclear repulsion derivative in Eq. `eq:nucl_grad_chain_rule` (`main.tex:274`):** Because Eq. `eq:est_hamiltonian` (`main.tex:264-266`) carries a prefactor $1/2$ on the two-body sum $\frac{1}{2}\sum_{pqrs} g_{pqrs} \hat{E}_{pq}\hat{E}_{rs}$ and includes the nuclear repulsion term $E_{\mathrm{nuc}}(x)$, the exact partial derivative with respect to $g_{pqrs}$ is $\frac{1}{2} \Gamma_{pqrs}$ rather than $\Gamma_{pqrs}$, and the nuclear gradient chain rule includes the additive term $dE_{\mathrm{nuc}}/dx$.
   - Counterexamples: `Papers.arxiv_2501_05286.counterexample_two_body_half_factor` and `Papers.arxiv_2501_05286.counterexample_nuclear_repulsion_term`.
   - Repaired theorems: `Papers.arxiv_2501_05286.hasDerivAt_molecularHam_twoBody` and `Papers.arxiv_2501_05286.molecular_nuclear_gradient_chain_rule`.

3. **QSP product upper index in Eq. `eq:qsp` (`main.tex:401`) and `R_Y` exponential sign (`main.tex:373-378`):**
   - In Eq. `eq:qsp` (`main.tex:401`), the displayed product $\prod_{k=1}^{d-1} \hat{W}(x) e^{i\phi_k \hat{\sigma}_Z}$ contains $d - 1$ copies of $\hat{W}(x)$ rather than the $d$ copies depicted in Figure 1 (`main.tex:429-431`). At $d = 1$ the literal product is independent of $x$ and cannot realize $(P(x), Q(x)) = (x, 1)$.
     - Counterexample: `Papers.arxiv_2501_05286.counterexample_qsp_literal_eq_401`.
     - Repaired theorem (matching Figure 1 with $d$ signal factors): `Papers.arxiv_2501_05286.qsp_theorem`.
   - At `main.tex:373-378`, the $2 \times 2$ qubitization rotation matrix $\bigl(\begin{smallmatrix} \lambda_j & -\sqrt{1-\lambda_j^2} \\ \sqrt{1-\lambda_j^2} & \lambda_j \end{smallmatrix}\bigr)$ equals $\hat{R}_Y(2\arccos\lambda_j) = e^{-i\arccos(\lambda_j)\hat{\sigma}_Y}$, whereas $e^{+i\arccos(\lambda_j)\hat{\sigma}_Y}$ has the opposite off-diagonal sign.
     - Counterexample: `Papers.arxiv_2501_05286.counterexample_pauliY_exp_sign`.
     - Repaired identity: `Papers.arxiv_2501_05286.ryGate_two_arccos_eq_qspSignalY`.

4. **Extra `λ_LCU` factor in Eq. `eq:grad_gs` (`main.tex:555-560`):** While the energy expression $E_0 = \lambda_{\mathrm{LCU}}\langle \Psi_0 \vert \hat{H} \vert \Psi_0 \rangle$ (`main.tex:553`) carries $\lambda_{\mathrm{LCU}}$ because $\hat{H} = \hat{H}_{\mathrm{LCU}} / \lambda_{\mathrm{LCU}}$, the unnormalized one-body excitation operator $\hat{E}_{pq}$ satisfies $\langle \Psi_0 \vert \hat{E}_{pq} \vert \Psi_0 \rangle = \eta^2 \langle \psi_0 \vert \langle 0 \vert \hat{\mathcal{U}}_\Phi^\dagger (\vert 0 \rangle\langle 0 \vert \otimes \hat{E}_{pq}) \hat{\mathcal{U}}_\Phi \vert 0 \rangle \vert \psi_0 \rangle$ without an extra $\lambda_{\mathrm{LCU}}$ prefactor (consistent with Eq. `eq:alt_approach`, `main.tex:598`).
   - Counterexample: `Papers.arxiv_2501_05286.counterexample_grad_gs_lambda_factor`.
   - Repaired theorems: `Papers.arxiv_2501_05286.qsp_state_recovery_and_energy`, `Papers.arxiv_2501_05286.qsp_pauli_sum_recovery`, `Papers.arxiv_2501_05286.coherent_rdm_pauli_sum`.
