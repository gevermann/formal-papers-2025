# Explicit Quantum Circuits for Simulating Linear Differential Equations via Dilation

Lean 4 (`v4.36.0`) formalization of Seonggeun Park, *Explicit Quantum Circuits for Simulating Linear Differential Equations via Dilation* (`arXiv:2509.16777`), proved completely and unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Explicit Quantum Circuits for Simulating Linear Differential Equations via Dilation*
- **Author(s)**: Seonggeun Park
- **Copyright**: Copyright © 2025 Seonggeun Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.16777 (`arXiv:2509.16777`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live inside `namespace Papers.arxiv_2509_16777` and are re-exported by `Papers/arxiv_2509_16777.lean`.

| Module | Paper Section | Key Contents |
| :--- | :--- | :--- |
| `ContinuousDilation.lean` | §2.1 | Dilated Hamiltonian `I ⊗ H + i F ⊗ K`, moment conditions (Theorem 1), continuous dilation triple `(F_θ, |r), (l|)` (Lemma 3) |
| `Discretization.lean` | §2.2 | Grid nodes, `|r_h⟩`, `⟨l_h|`, `I_mid`, `C_{M,θ}^2` bounds (Lemma 4), SBP operators, SAT energy balance, skew-Hermitian `F_h` |
| `ErrorAnalysis.lean` | §3 | Ideal PDE profile (Lemma 6), interior truncation analysis & sharp repair (Lemma 7, Corollary 8), light-cone bound (Lemma 10) |
| `ScalarGlobalBound.lean` | §3 | Exact-boundary evolution error (Lemma 9), boundary-mismatch bound (Lemma 11), scalar ancilla error bound |
| `GlobalBound.lean` | §3 | Theorem 5 for scalar dissipation `K(t) = -κ(t) I` and simultaneously diagonalizable `H(t), K(t) ⪯ 0` |
| `GeneralGlobalBound.lean` | §3 | Theorem 5 for arbitrary non-commuting continuous Hermitian `H(t)` and `K(t) ⪯ 0`, asymptotic `O(M^{-3/2} + M 2^{-M/4})` scaling |
| `FejerRiesz.lean` | §4.1 | Real palindromic Fejér–Riesz spectral factorization supporting constructive QSP/QSVT synthesis |
| `QSP.lean` | §4.1 | Single-qubit gates (`R_Z`, `R_Y`, `P`), complex `SU(2)` QSP, and reflection-convention phase conversion |
| `QSVT.lean` | §4.1 | Real-polynomial and monomial `x^β` QSP/QSVT synthesis and exact Figure 3 QSVT circuit verification |
| `Mottonen.lean` | §4.1–§4.2 | Constructive recursive Möttönen state preparation with exact `2^a - 1` `R_Y` and `2^a - 2` CNOT gate counts (Figure 1) |
| `StatePrep.lean` | §4.1 | `L²` operator-norm block-encodings, Pauli-`Z` decomposition & LCU `U_init` of `Ĥ_init` (Figure 2), Algorithm 1 preparing `|r_h⟩` |
| `BlockEncodeFh.lean` | §4.2 | `D`, `R` commutator decomposition, LCU `U_D`, QFT-adder `U_R` via `Cslib.Quantum.qft` (Figure 4a), `(2a+3)`-ancilla `U_{θF}` (Figure 4b, Algorithm 2) |
| `QuantumCircuits.lean` | §4.2–§4.3 | Unconditional Kronecker & Figure 5 `U_tot` (Algorithm 3), reflections `S_χ` / `S_0` (Figure 6), Brassard–Høyer–Mosca–Tapp amplitude amplification |

## Main Results Mapping

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2509_16777.*`) |
| :--- | :--- |
| Theorem 1 (`main.tex:196–208`) | `moment_conditions_exact_dilation`, `dilatedHamiltonian_isHermitian`, `dysonSeriesLeft_dilatedEvolutionGen_mem_unitary` |
| Lemma 3 (`main.tex:247–258`) | `continuousF_skewHermitian`, `continuousFTheta_r_eq_of_nonneg`, `continuous_moment_condition` |
| Lemma 4 (`main.tex:289–304`) | `normConstSq_bounds`, `norm_ketRh`, `braLh_dot_ketRh` |
| SBP identity & SAT energy balance (Eqs. (12)–(20), `main.tex:327–393`) | `sbp_identity`, `sat_energy_balance`, `satOpGhTilde_H_skew`, `opFhTilde_mem_skewAdjoint`, `opFh_mem_skewAdjoint`, `opFh_sub_opFhTilde_corner_support` |
| Theorem 5 (`main.tex:420–464`) | `thm_main_scalar_dissipation`, `thm_main_simultaneous_eigenbasis`, `thm_main_general_noncommuting`, `thm_main_general_noncommuting_literal_of_le_two`, `thm_main_asymptotics` |
| Lemma 6 (`main.tex:469–489`) | `idealProfile_solves_pde` |
| Lemma 7 (`main.tex:512–546`) | `lem_interior_exact_remainder`, `lem_interior_repaired`, `lem_interior_zero_bound`, `lem_interior_literal_counterexample` |
| Corollary 8 (`main.tex:548–566`) | `cor_g_all_nonlast` |
| Lemma 9 (`main.tex:569–623`) | `lem_ex_error_l2`, `lem_ex_error`, `exists_boundaryForcedSol` |
| Lemma 10 (`main.tex:626–655`) | `opFh_pow_eq_zero_of_dist_gt`, `opFh_pow_norm_le`, `exp_opFh_entry_last_bound` |
| Lemma 11 (`main.tex:657–741`) | `lem_bdry_mismatch`, `scalar_ancilla_error_bound` |
| Eq. (30) & Figures 1–2 (`main.tex:780–836`) | `opHInit_pauli_decomp`, `mottonenPrep_ryCount`, `mottonenPrep_cnotCount`, `mottonenPrep_prepares`, `uInit_isBlockEncoding` |
| Figure 3 & Algorithm 1 (`main.tex:838–889`) | `qsp_real_poly_exists`, `qsp_monomial_exists`, `qsvt_real_poly_block_encoding`, `qsvt_monomial_block_encoding`, `alg_prep_rh_correct` |
| Eqs. (32)–(33), Figure 4 & Algorithm 2 (`main.tex:935–1072`) | `opFh_commutator_decomp`, `opD_pauli_decomp`, `uD_isBlockEncoding`, `qftPhaseLayer_eq_tensor_phaseGate`, `uShiftZMod_apply`, `uShiftQFT_isBlockEncoding`, `uThetaFh_isBlockEncoding` |
| Figure 5 & Algorithm 3 (`main.tex:1074–1172`) | `blockEncoding_kronecker`, `uTot_isBlockEncoding_dilatedHamiltonian`, `uTot_concrete_thetaFh` |
| Section 4.3 & Figure 6 (`main.tex:1175–1261`) | `mem_midIndices_iff_two_msbs`, `reflectionSChi_apply_iff_midIndices`, `reflectionS0_eq_sub_proj`, `amplitudeAmplification_iterate` |

## Upstream Libraries Reused

- **TauCeti**: `TauCeti.Analysis.ODE.DysonSeries` (`dysonSeries`, `dysonSeriesLeft`, `dysonSeries_mem_unitary`, `hasDerivAt_dysonSeriesLeft`) for time-ordered exponentials `𝒯 exp(∫ ·)`.
- **Cslib / CslibFrontier**: `Cslib.Quantum.ket`, `Cslib.Quantum.sum_smul_ket`, `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliZ`, `Cslib.Quantum.Gate.hadamardMatrix`, `Cslib.Quantum.qft`, `Cslib.Quantum.qft_apply_eq_exp`, and `Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM`.
- **Mathlib**: `Matrix.Norms.L2Operator`, `Matrix.unitaryGroup`, `Matrix.IsHermitian`, `skewAdjoint`, `Polynomial.Chebyshev`, `NormedSpace.exp`, `EuclideanSpace`, and real/complex calculus.

## Formalization Notes

1. **Lemma 7 (`main.tex:512–546`, `arXiv:2509.16777`)**:
   In the source statement of Lemma 7, the interior truncation remainder `(F_h v)_i - (F v)(p_i)` is bounded by `(h^2 / 4) ‖v'' + (2p / 3) v'''‖_∞`. In the Taylor expansion around `p_i`, the third-order Lagrange remainder evaluates `v'''` at an intermediate point `ξ_i ∈ (p_i - h, p_i + h)` (or as an integral average over `[-1, 1]`), where `ξ_i ≠ p_i` in general, so the combined supremum `‖v'' + (2p / 3) v'''‖_∞` does not bound the literal remainder on all `C^4([0, 1])` functions. We commit a compiling degree-11 polynomial counterexample in `Papers.arxiv_2509_16777.lem_interior_literal_counterexample`, prove the exact integral-remainder identity and sharp repaired bound `Papers.arxiv_2509_16777.lem_interior_exact_remainder` / `lem_interior_repaired` (together with `lem_interior_zero_bound` at `i = 0`, where `(F_h v)_0 = (1 / 4) v_1` rather than `(1 / 2) v_1` as written at `main.tex:542`), and recover Corollary 8 (`Papers.arxiv_2509_16777.cor_g_all_nonlast`) verbatim with the exact constant `C(θ) = (θ / 12) β (β - 1) (2β - 1)`.

2. **SAT Energy Balance Sign (Eq. (16), `main.tex:359`, `arXiv:2509.16777`)**:
   In Equation (16), the boundary term from the split operator `-θ κ(t) G_h` is printed as `+θ κ(t) |u_M|^2` before introducing the penalty `τ_M = θ κ(t) / 2`. Because `H G_h + (H G_h)ᴴ = e_M e_Mᵀ` has a positive boundary entry, the evolution `u̇ = -θ κ(t) G_h u` yields `-θ κ(t) |u_M|^2`, which is the sign required for exact cancellation at `τ_M = θ κ(t) / 2` in Equation (17). Both the corrected energy balance (`Papers.arxiv_2509_16777.sat_energy_balance`) and a witness illustrating the sign (`Papers.arxiv_2509_16777.energy_balance_sign_counterexample`) are proved in `Discretization.lean`.

3. **Theorem 5 Scope for Non-Commuting `H(t), K(t)` (`main.tex:420–464`, `arXiv:2509.16777`)**:
   In Equation (21), the source writes the time-dependent dissipation rate as a scalar `κ(t)` while stating Theorem 5 for general Hermitian `H(t)` and negative semidefinite `K(t) ⪯ 0`. We formalize all three regimes: (i) scalar dissipation `K(t) = -κ(t) I` with arbitrary continuous Hermitian `H(t)` (`Papers.arxiv_2509_16777.thm_main_scalar_dissipation`), (ii) simultaneously diagonalizable continuous Hermitian `H(t)` and `K(t) ⪯ 0` (`Papers.arxiv_2509_16777.thm_main_simultaneous_eigenbasis`), and (iii) arbitrary non-commuting continuous Hermitian `H(t)` and `K(t) ⪯ 0` (`Papers.arxiv_2509_16777.thm_main_general_noncommuting`, recovering the literal Equation (22) envelope whenever `K_max T ≤ 2` in `thm_main_general_noncommuting_literal_of_le_two`, and the `O(M^{-3/2} + M · 2^{-M/4})` scaling in `thm_main_asymptotics`).

4. **QFT-Adder Shift Direction and Phase-Gate Convention (`main.tex:975–989`, `arXiv:2509.16777`)**:
   With the standard discrete Fourier transform `(F_N)_{k, j} = e^{2π i k j / N} / √N` (`Cslib.Quantum.qft`), the diagonal phase layer `diag(ω^0, ω^{-1}, ..., ω^{-(N-1)})` factors exactly into single-qubit phase gates `⨂_{r=0}^m P(-π / 2^{m - r})` (`Papers.arxiv_2509_16777.qftPhaseLayer_eq_tensor_phaseGate`), differing from the `⨂_{r=0}^m R_Z(-π / 2^{m - r})` layer written at `main.tex:984` by the `k`-independent global phase `exp(i π (1 - 2^{-(m + 1)}))` (`Papers.arxiv_2509_16777.qftPhaseLayer_eq_globalPhase_mul_tensor_rzGate`)—a global phase on uncontrolled `U_R` that must be preserved when controlling `U_R` in Figure 4(b). Furthermore, `U_R = F_Nᴴ diag(ω^{-k}) F_N` implements the cyclic decrement `|j⟩ ↦ |(j - 1) mod 2^{m + 1}⟩` (rather than `|i⟩ ↦ |(i + 1) mod 2^{m + 1}⟩` as stated in prose at `main.tex:986`), which is precisely the shift direction whose `|0⟩`-MSB block equals `R = ∑_{i=0}^{M-1} |i⟩⟨i + 1|` (`Papers.arxiv_2509_16777.uShiftZMod_apply`, `uShiftQFT_isBlockEncoding`).
