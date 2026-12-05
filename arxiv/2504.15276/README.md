# Improved Algorithms for Quantum MaxCut via Partially Entangled Matchings

Lean 4 formalization of *Improved Algorithms for Quantum MaxCut via Partially Entangled Matchings* by Anuj Apte, Eunou Lee, Kunal Marwaha, Ojas Parekh, and James Sud (`arXiv:2504.15276v1`).

All modules live under `namespace Papers.arxiv_2504_15276` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms. **Theorem 1** (`thm_epr_improved`, achieving $\alpha = \varphi/2 > 0.809$ for EPR) and all supporting lemmas (Lemmas 1, 2, 4, 5, 6, King's Lemmas 9–10, Briët–de Oliveira Filho–Vallentin rank-3 Gaussian rounding, Remark 2, and $K_2$ tightness) are proved unconditionally under standard Lean axioms. **Theorem 2** (`thm_qmc_improved`, achieving $\alpha > 0.611$ for QMC) and its $d = 1$ variant (`thm_qmc_improved_of_d_eq_one`, achieving $\alpha > 0.614$) are proved conditionally on the explicit `Prop` hypothesis `StrengthenedMonogamyHypothesis` (Lemma 3, citing Gribling–Sinjorgo–Sotirov 2025 for $d = 14/15$ and conjectured $d = 1$; the bound at $d = 1/2$ is proved unconditionally as `strengthenedMonogamyHypothesis_half`).

Three minor discrepancies in the literal source preprint are documented with compiling standard-Lean-axiom counterexamples and repaired proofs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Improved Algorithms for Quantum MaxCut via Partially Entangled Matchings*
- **Author(s)**: Anuj Apte, Eunou Lee, Kunal Marwaha, Ojas Parekh, James Sud
- **Copyright**: Copyright © 2025 Anuj Apte, Eunou Lee, Kunal Marwaha, Ojas Parekh, James Sud (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.15276 (`arXiv:2504.15276v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Papers.arxiv_2504_15276.StrengthenedMonogamyHypothesis` (`QMCSDP.lean`) — Lemma 3 (citing Gribling–Sinjorgo–Sotirov 2025, Lemma 3.10 for `d = 14 / 15`, and conjectured `d = 1` in §4.2; unconditionally proved at `d = 1 / 2` as `Papers.arxiv_2504_15276.strengthenedMonogamyHypothesis_half`). Used by: `Papers.arxiv_2504_15276.s_matching_relation_of_densityMatrix`, `Papers.arxiv_2504_15276.isQMCSDPCorrelation_stateCorrelation`, `Papers.arxiv_2504_15276.exists_optimal_qmcSDP`, `Papers.arxiv_2504_15276.thm_qmc_improved`, `Papers.arxiv_2504_15276.thm_qmc_improved_of_d_eq_one`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Weighted matchings (`IsFractionalMatching`, `IsMatchingSet`, `maxFractionalMatching`, `maxIntegralMatching`), single-qubit Pauli/Bloch objects, `hQMC`, `hEPR`, multi-qubit Hamiltonians (`qmcHamiltonian`, `eprHamiltonian`), and `maxEigenvalue`. |
| `MatchingState.lean` | General tensor-product matching states (`matchingState`), single-qubit reduced states (`matchingMarginal`), and matched/unmatched two-qubit trace identities. |
| `Monogamy.lean` | Star monogamy for QMC and EPR, LP strong duality (`exists_fractional_vertex_cover`), and **Lemma 2** (`fractional_monogamy_qmc`, `fractional_monogamy_epr`). |
| `QMCSDP.lean` | **Lemma 3** (`StrengthenedMonogamyHypothesis`, `strengthenedMonogamyHypothesis_half`), Pauli correlation matrices (`stateCorrelation`), QMC SDP relaxation (`IsQMCSDPCorrelation`, `qmcSDPObjective`), Eq. (13) (`exists_optimal_qmcSDP`), and Eq. (14) (`s_matching_relation_of_densityMatrix`). |
| `EPRNumerical.lean` | **Lemma 4** (`lemma_epr_numerical_inequality`, `epr_ratio_ge_half_goldenRatio`, `half_goldenRatio_gt`). |
| `EPRCircuit.lean` | Rotated Pauli operators $P, Q$, commuting edge unitaries $\exp(i \gamma P_u P_v)$, `eprCircuitKet`, and Heisenberg conjugation identities for Algorithm 1. |
| `EPR.lean` | King (2023) Lemma 9 (`king_lemma9_epr`), Algorithm 1 energy bound (`epr_algo1_edge_energy`), **Theorem 1** (`thm_epr_improved`, `thm_epr_improved_gt_0809`), $K_2$ tightness (`epr_algo1_tight_K2`), and `counterexample_king_lemma9_qmc_typo`. |
| `QMCState.lean` | King (2023) Lemma 10 (`re_trace_hQMC_kronecker`), **Lemma 1** (`lem_qmc_energy_by_edge`), `MATCH` (`exists_matchState_optimal`), **Lemma 5** (`lem_qmc_energy_by_edge_all`), and `pmatch_energy_eq`. |
| `GaussianRounding.lean` | Rank-3 Gaussian rounding (`prodRoundBloch`), Briët–de Oliveira Filho–Vallentin curve `brietF3`, closed form (`brietF3_eq_closed`), polynomial lower bound (`brietF3_ge_poly3`), and exact expectation identity (`integral_prodRoundBloch_dotProduct`). |
| `QMCAnalysis.lean` | **Lemma 6** (`lem_minimax_reduction`), **Remark 2** (`rem_s_t_negative`), repaired deterministic-matching `PMATCH` expectation bound (`expectation_pmatch_ge`), certified minimax bounds (`qmc_minimax_bound_14_15`, `qmc_minimax_bound_one`), and **Theorem 2** (`thm_qmc_improved`, `thm_qmc_improved_of_d_eq_one`). |
| `QMCCounterexamples.lean` | Standard-Lean-axiom counterexamples for the literal source notes in Algorithm 2/3 (`counterexample_qmc_theta_1286_minimax`, `counterexample_qmc_theta_1286_complete_bipartite`, `counterexample_random_matching_expectation`) and joint non-vacuity witness (`witness_P3_nonvacuity`). |

## Mapping from Source Paper

All line references correspond to `main.tex` of `arXiv:2504.15276v1`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 1 (L114–118) | `thm_epr_improved`, `thm_epr_improved_gt_0809` | `EPR.lean` |
| Theorem 2 (L120–123) | `thm_qmc_improved` | `QMCAnalysis.lean` |
| $K_2$ tightness of Algorithm 1 (L129–132) | `epr_algo1_tight_K2` | `EPR.lean` |
| Lemma 1 (L211–219, proof L575–637) | `lem_qmc_energy_by_edge`, `partialEntangledState` | `QMCState.lean` |
| Algorithm 1 (L227–250) | `eprCircuitKet`, `eprFracMatchingAngle`, `epr_algo1_edge_energy` | `EPRCircuit.lean`, `EPR.lean` |
| Algorithm 2 (L255–270) | `pmatchState`, `pmatchRescaledWeight`, `expectation_pmatch_ge` | `QMCState.lean`, `QMCAnalysis.lean` |
| Algorithm 3 (L274–283) | `qmcThetaOpt`, `thm_qmc_improved` | `QMCAnalysis.lean` |
| Lemma 2 (L288–293) | `fractional_monogamy_epr`, `fractional_monogamy_qmc` | `Monogamy.lean` |
| Lemma 3 (L296–302) | `StrengthenedMonogamyHypothesis`, `strengthenedMonogamyHypothesis_half` | `QMCSDP.lean` |
| King (2023) Lemma 9, Eq. (6) (L309–325) | `king_lemma9_epr` (note: see Formalization Notes) | `EPR.lean` |
| Lemma 4 (L348–358, proof L639–793) | `lemma_epr_numerical_inequality`, `epr_ratio_ge_half_goldenRatio` | `EPRNumerical.lean` |
| QMC SDP upper bound & matching polytope, Eqs. (13)–(14) (L361–389) | `exists_optimal_qmcSDP`, `s_matching_relation_of_densityMatrix`, `mem_integralMatchingPolytope_iff` | `QMCSDP.lean` |
| Lemma 5 (L391–404) | `lem_qmc_energy_by_edge_all`, `pmatch_energy_eq` | `QMCState.lean` |
| King (2023) Lemma 10 (L408) | `re_trace_hQMC_kronecker` | `QMCState.lean` |
| Rank-3 Gaussian rounding, Eq. (17) (L457–461) | `brietF3`, `brietF3_eq_closed`, `integral_prodRoundBloch_dotProduct` | `GaussianRounding.lean` |
| Lemma 6 (L477–487) | `lem_minimax_reduction` | `QMCAnalysis.lean` |
| Minimax bounds for $d = 14/15$ and $d = 1$ (L546–549) | `qmc_minimax_bound_14_15`, `qmc_minimax_bound_one`, `thm_qmc_improved_of_d_eq_one` | `QMCAnalysis.lean` |
| Remark 2 (L551–553) | `rem_s_t_negative`, `qmcEPM_order_nonneg`, `qmcEPM_order_nonpos` | `QMCAnalysis.lean` |

## Formalization Notes

Three minor discrepancies in the compiled source preprint (`arXiv:2504.15276v1`) were encountered during formalization. Each is resolved cleanly while preserving all main results of the paper, and each literal discrepancy is witnessed by a compiling theorem under standard Lean axioms.

1. **Hamiltonian subscript in King's Lemma 9 (`main.tex:309, 311, 325`, Eq. (6), `arXiv:2504.15276v1`)**:
   Section 4.1 quotes King's Lemma 9 with the QMC local term $h^{QMC}_{ij}$ in place of the EPR local term $h^{EPR}_{ij}$. On $K_2$ with $\gamma_{01} = \pi / 8$, the Algorithm 1 state $\lvert \chi \rangle = \exp(i \gamma P_0 P_1)\lvert 00 \rangle$ has $\langle \chi \rvert h^{QMC}_{01} \lvert \chi \rangle = 0$, whereas the stated lower bound is $(1 + 1 + 2 \sin(2\gamma))/2 = 1 + \sqrt{2}/2 > 0$. This is formalized in `Papers.arxiv_2504_15276.counterexample_king_lemma9_qmc_typo`. With $h^{EPR}_{ij}$ in place of $h^{QMC}_{ij}$ — matching the rest of §4.1 and Theorem 1 — the bound holds unconditionally (`Papers.arxiv_2504_15276.king_lemma9_epr`) and yields Theorem 1 (`Papers.arxiv_2504_15276.thm_epr_improved`).

2. **Complementary entanglement angle $\theta$ in Algorithm 3 and §4.2 (`main.tex:279`, Algorithm 3; `main.tex:549`, `arXiv:2504.15276v1`)**:
   Under the $\sin\theta / \cos\theta$ parameterization of Lemma 1 and Lemma 5, $\theta = 0$ corresponds to the unentangled product state and $\theta = \pi / 2$ to the singlet. Algorithm 3 and §4.2 report $\theta = 1.286$ (for $d = 14/15$) and $\theta = 1.288$ (for $d = 1$), which are the complementary angles $\pi / 2 - \theta_{\mathrm{opt}}$. At literal $\theta = 1.286$:
   - In the single-edge minimax problem at $s = -1/3$, every convex combination $\mu E_{\mathrm{PM}}(1.286) + (1 - \mu) E_{\mathrm{M}}$ for $\mu \in [0, 1]$ is strictly below $0.611$ (`Papers.arxiv_2504_15276.counterexample_qmc_theta_1286_minimax`).
   - On the complete bipartite graph $K_{100, 100}$ with unit edge weights and the Néel product state, both `MATCH` and `PMATCH(1.286)` achieve strictly less than $0.611 \cdot \lambda_{\max}(H_G^{QMC})$ (`Papers.arxiv_2504_15276.counterexample_qmc_theta_1286_complete_bipartite`).

   Using the complementary angles `qmcThetaOpt := π / 2 - 1.286` (for $d = 14/15$) and `qmcThetaOptOne := π / 2 - 1.288` (for $d = 1$) restores both minimax bounds (`Papers.arxiv_2504_15276.qmc_minimax_bound_14_15`, `Papers.arxiv_2504_15276.qmc_minimax_bound_one`) and establishes Theorem 2 (`Papers.arxiv_2504_15276.thm_qmc_improved`, `Papers.arxiv_2504_15276.thm_qmc_improved_of_d_eq_one`).

3. **Matching-selection correlation in Algorithm 2 Step 3 (`main.tex:262-265`, Algorithm 2; `main.tex:454-468`, Eq. (16) → Eq. (18), `arXiv:2504.15276v1`)**:
   In Algorithm 2 Step 3, choosing the maximum-weight matching $\widetilde{M}$ from the realized random weights $t_{ij} = \mathbf{b}_i(Z) \cdot \mathbf{b}_j(Z)$ makes the unmatched edge sets $\widetilde{S}_0(Z), \widetilde{S}_1(Z)$ correlated with $t_{ij}(Z)$. Consequently, the step passing expectation inside $\sum_{e \in \widetilde{S}_0} w_e t_e$ fails in general: on $K_2$ with SDP correlation matrix $S = I$ ($s_{01} = 0$, $F_3(0) = 0$), for every $\theta \in (0, \pi/2]$ the event $\{0, 1\} \in \widetilde{S}_0(Z)$ coincides with $t_{01}(Z) \ge (1 + \sin\theta)^{-1}$, yielding $\mathbb{E}[\mathbf{1}_{t_{01} \ge (1 + \sin\theta)^{-1}} t_{01}] > 0 = \mathbb{P}(t_{01} \ge (1 + \sin\theta)^{-1}) F_3(0)$ (`Papers.arxiv_2504_15276.counterexample_random_matching_expectation`). Selecting $\widetilde{M}$ deterministically as a maximum-weight integral matching for the SDP expected rescaled weights $u_e = w_e (\sin\theta (1 - F_3(s_e)(1 + \sin\theta))/2)^+$ (computable directly from the SDP solution $S$ in polynomial time) decouples $\widetilde{M}, \widetilde{S}_0, \widetilde{S}_1$ from $Z$, yields the exact expectation lower bound of Eq. (18) (`Papers.arxiv_2504_15276.expectation_pmatch_ge`), and proves Theorem 2 (`Papers.arxiv_2504_15276.thm_qmc_improved`).

## Upstream Libraries Used

- **Mathlib**: `SimpleGraph`, `Sym2`, `Matrix.PosSemidef`, `Matrix.IsHermitian.spectral_theorem`, `Matrix.kroneckerMap`, `Real.goldenRatio`, `ProbabilityTheory.gaussianReal`, `MeasureTheory.Measure.pi_map_pi`, `MeasureTheory.integral_finsetSum`, `Real.integral_rpow_mul_exp_neg_mul_Ioi`.
- **TauCeti**: `TauCeti.pauli`, `TauCeti.pauli_apply`, `TauCeti.isHermitian_pauli`, `TauCeti.trace_pauli`, `TauCeti.trace_pauli_mul_pauli`, `TauCeti.pauli_mul_self`, and `Fin 2` positive semidefiniteness utilities (`TauCeti.Analysis.Matrix.PosSemidef.FinTwo`).
- **Cslib & CslibFrontier**: `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.partialTraceLeft`, `Cslib.Quantum.partialTraceRight`, `ProbabilityTheory.stdGaussian`, `ProbabilityTheory.stdGaussian_map_inner`, `ProbabilityTheory.stdGaussian_map_inner_prod`, `Real.cos_bound_ten`, `Real.sin_bound_ten`, and PSD matrix trace nonnegativity (`CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace`).
