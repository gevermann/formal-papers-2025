# Subspace Variational Quantum Simulation: Fidelity Lower Bounds as Measures of Training Success (`arXiv:2509.06360`)

Lean 4 formalization of the theoretical results in Seung Park, Dongkeun Lee, Jeongho Bang,
Hoon Ryu, and Kyunghyun Baek, *Subspace Variational Quantum Simulation: Fidelity Lower Bounds
as Measures of Training Success* (`arXiv:2509.06360`). Every formalized theorem is proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with
zero `sorry` declarations and zero external `megatheorem` axioms, inside
`namespace Papers.arxiv_2509_06360`.

## Source & Attribution

- **Title**: *Subspace Variational Quantum Simulation: Fidelity Lower Bounds as Measures of Training Success*
- **Author(s)**: Seung Park, Dongkeun Lee, Jeongho Bang, Hoon Ryu, Kyunghyun Baek
- **Copyright**: Copyright © 2025 Seung Park, Dongkeun Lee, Jeongho Bang, Hoon Ryu, Kyunghyun Baek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.06360 (`arXiv:2509.06360v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, propositions, and theorems in Sections 2–4
and Appendix B (`main.tex`, compiled through `\end{document}`):

- **Section 2–3 (Framework & Fidelity Lower Bounds)**: subspace training cost Eq. (3),
  **Proposition 1** (`prop:lb_m`, Eq. (5)), QCQP and semidefinite relaxation (Eq. (7)–(11) and
  additional constraints Eq. (13)–(14)), exactness at perfect training (`F_α = F_β⁺ = 1`), and
  **Theorem 1** (`thm:lb`, strict Slater feasibility, strong duality with primal and dual
  attainment, exact constraint count `5d - 2`, and `O(d⁷)` Alizadeh–Haeberly–Overton
  per-iteration arithmetic scaling). For Theorem 1's algorithmic runtime discussion
  (`main.tex:189–193`), the formalization proves the exact matrix dimension `N = d²`, constraint
  count `m = 5d - 2`, and the explicit bound `m N³ + m² N² + m³ ≤ 155 d⁷` on the
  Alizadeh–Haeberly–Overton (1998) per-iteration arithmetic formula; the cited polynomial-time
  interior-point solver runtime theorems of Alizadeh–Haeberly–Overton (1998) and Jiang et al.
  (2020) are external complexity-theoretic references in the paper rather than formalized
  solver-execution proofs.
- **Section 4 & Appendix B (Barren-Plateau-Free Warm-Start Regions)**: Pauli-generated PQC
  unitaries `U(φ) = ∏_{i=1}^M W_i U_i(φ_i)` in right-to-left circuit order, uniform hypercube
  measures `𝒟(φ̄, r)`, trigonometric moments `c₊, c₋, c₀, k₊, k₋`, **Proposition 2**
  (`prop:var`, Eq. (18)), **Theorem 2** (`thm:var`, `main.tex:505–515`), and its polynomial-scaling
  consequence (`main.tex:516`).
- **Sections 5 & Appendix A (Demonstrations)**: hardware experiments on IBMQ Eagle (2-qubit
  Ising model) and 10-qubit numerical simulations contain empirical benchmarks rather than formal
  theorems. The 2-qubit Ising Hamiltonian Eq. (15) (`N = 2, J = g = h = 1`) and target subspace
  `{|00⟩, |11⟩}` are formalized in `Witnesses.lean` to provide concrete non-degenerate
  intended-domain witnesses for all four main theorems.

## Module Map

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2509_06360/Defs.lean) | State fidelity, Bures angle, superposition states, subspace cost `C_m`, iterative lower bound, Hermitian inner product, QCQP/SDP objective & constraint matrices, primal/dual SDP feasibility and optima |
| [FidelityBounds.lean](Papers/arxiv_2509_06360/FidelityBounds.lean) | Bures-angle triangle inequality, **Proposition 1** (`prop_lb_m`, `prop_lb_m_matrix`), QCQP/SDR soundness, transpose equivalence for Eq. (7), conjugation counterexample, perfect-training exactness |
| [SdpDuality.lean](Papers/arxiv_2509_06360/SdpDuality.lean) | Weak duality, strict Slater witness & counterexample to the paper's unperturbed diagonal Slater matrix, Hahn–Banach strong duality, compactness primal attainment, `O(d⁷)` AHO scaling, **Theorem 1** (`thm_lb`) |
| [TrigBounds.lean](Papers/arxiv_2509_06360/TrigBounds.lean) | Uniform interval & hypercube probability measures, translation invariance, sequential variance contraction, exact closed forms and global bounds for `k₊(r)` and `c₊(r) - k₊(r)²`, 1D trigonometric variance lower bound |
| [WarmStart.lean](Papers/arxiv_2509_06360/WarmStart.lean) | Pauli rotation gates (`rotGate`), exact Hamiltonian evolution (`timeEvol`), PQC product (`pqcUnitary`), `warmStartCost`, `deltaBar`, `maxAbsEigenvalue`, `sigmaOverlapAvg`, **Proposition 2** (`prop_var`) |
| [WarmStartBounds.lean](Papers/arxiv_2509_06360/WarmStartBounds.lean) | First- and second-order Taylor remainder bounds (`deltaBar_ge`), **Theorem 2** (`thm_var`, `thm_var_of_lt_div`), polynomial scaling (`thm_var_poly_scaling`, `thm_var_const_gap_poly_scaling`) |
| [Witnesses.lean](Papers/arxiv_2509_06360/Witnesses.lean) | Concrete 2-qubit Ising Hamiltonian Eq. (15) and non-degenerate intended-domain joint-hypothesis witnesses for Proposition 1, Theorem 1, Proposition 2, and Theorem 2 |

## Theorem Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2509_06360.*`) |
| :--- | :--- |
| Cost function Eq. (3) (`L115`) | `subspaceCost`, `subspaceCost_nonneg`, `subspaceCost_le_one` |
| **Proposition 1** (`prop:lb_m`, Eq. (5), `L136–150`) | `prop_lb_m`, `prop_lb_m_matrix` |
| QCQP / SDR soundness Eq. (7)–(11) (`L155–186`) | `hermInner_rankOne_objMatrix_eq_stateFidelity`, `rankOne_isSdpFeasible`, `sdpPrimalOpt_le_stateFidelity`, `sdpPrimalOpt_objMatrixLiteral_eq`, `sdpPrimalOpt_objMatrixLiteral_le_stateFidelity` |
| Additional constraints Eq. (13)–(14) (`L225–236`) | `generalSuperposConstraintMatrix`, `hermInner_rankOne_generalSuperposConstraint` |
| Exactness at perfect training (`L206–207`) | `fidelity_eq_one_of_perfect_training`, `sdp_exact_at_perfect_training` |
| **Theorem 1** (`thm:lb`, `L187–204`) | `thm_lb`, `exists_strictlyFeasible_of_lt_one`, `sdp_strong_duality_of_strictlyFeasible`, `exists_primalOpt_attained`, `card_sdpConstraintIdx`, `sdp_aho_iteration_cost_le`, `sdp_aho_iteration_cost_isBigO` |
| **Proposition 2** (`prop:var`, Eq. (18), `L405–419`) | `prop_var` |
| **Theorem 2** (`thm:var`, `main.tex:505–515`) | `thm_var`, `thm_var_of_lt_div`, `deltaBar_ge` |
| Theorem 2 polynomial scaling (`L516`) | `thm_var_poly_scaling`, `thm_var_const_gap_poly_scaling` |
| 2-qubit Ising model Eq. (15) & witnesses (`L259, 277`) | `isingHamiltonian2Q`, `witness_prop_lb_m`, `witness_thm_lb`, `witness_prop_var`, `witness_thm_var` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2509.06360`), two minor
convention/construction discrepancies were identified and resolved with verified repairs:

1. **Objective matrix conjugation in Eq. (7) (`main.tex:160`, `arXiv:2509.06360`)**:
   The text defines overlaps $f_{ij} = \langle \Phi_i | \Psi_j \rangle$ and writes the objective
   matrix entries as $[C]_{ij, kq} = c_i^* c_j c_k c_q^*$ so that
   $f^\dagger C f = |\langle \Phi | \Psi \rangle|^2$. Under the standard Dirac convention
   (conjugate-linear in the bra, linear in the ket),
   $\langle \Phi | \Psi \rangle = \sum_{i,j} c_i^* c_j f_{ij}$, so
   $|\langle \Phi | \Psi \rangle|^2 = f^\dagger C_{\mathrm{true}} f$ holds with the transposed
   (entrywise-conjugated) matrix $[C_{\mathrm{true}}]_{ij, kq} = c_i c_j^* c_k^* c_q$.
   The literal matrix $C^{\mathrm{lit}}$ does not satisfy $\mathrm{Tr}[(f f^\dagger) C^{\mathrm{lit}}] = |\langle \Phi | \Psi \rangle|^2$
   in general, as witnessed by `Papers.arxiv_2509_06360.objMatrixLiteral_qcqp_counterexample`
   (for $d = 2$, $\Phi = (|0\rangle, |1\rangle)$, $\Psi = (i|1\rangle, |0\rangle)$, and
   $c = (1/\sqrt{2}, e^{i\pi/4}/\sqrt{2})$, giving $|\langle \Phi | \Psi \rangle|^2 = 1$ while
   $\mathrm{Re}\,\mathrm{Tr}[(f f^\dagger) C^{\mathrm{lit}}] = 0$). However, because every
   constraint matrix in Eq. (8)–(10) (used in Eq. (11)) is real symmetric, transposition $F \mapsto F^\top$ preserves
   SDP feasibility (`Papers.arxiv_2509_06360.isSdpFeasible_transpose_iff`), so the SDP
   optima coincide: `Papers.arxiv_2509_06360.sdpPrimalOpt_objMatrixLiteral_eq` proves
   $\mathrm{sdpPrimalOpt}(C^{\mathrm{lit}}) = \mathrm{sdpPrimalOpt}(C_{\mathrm{true}}) \le |\langle \Phi | \Psi \rangle|^2$.

2. **Slater witness positive-definiteness in the proof of Theorem 1 (`main.tex:195–202`, `arXiv:2509.06360`)**:
   To verify Slater's condition under $F_\alpha, F_\beta^+ < 1$, the proof sets
   $F_{\max} = \max(F_\alpha, F_\beta^+)$, places $F_{\max}$ on the diagonal-block diagonal
   entries, places $F_{\max} - \varepsilon$ on the diagonal-block off-diagonal entries, and sets
   all other diagonal entries to $\varepsilon$, stating that any
   $0 < \varepsilon < (1 - F_{\max})/(d - 1)$ yields a strictly feasible $F \succ 0$.
   The diagonal $d \times d$ block has the form $\varepsilon I_d + (F_{\max} - \varepsilon)\mathbf{1}\mathbf{1}^\top$,
   whose eigenvalue on the all-ones vector is $d F_{\max} - (d - 1)\varepsilon$, which is
   non-positive whenever $\varepsilon \ge d F_{\max} / (d - 1)$ (in particular for every
   $\varepsilon > 0$ when $F_{\max} = 0$). This is witnessed by
   `Papers.arxiv_2509_06360.slaterMatrix_paper_counterexample` ($d = 2$, $F_{\max} = 1/10$,
   $\varepsilon = 1/2$, which satisfies $0 < \varepsilon < (1 - F_{\max})/(d - 1) = 9/10$ yet has
   $e_{\mathrm{diag}}^\dagger F e_{\mathrm{diag}} = -3/5 < 0$, so $F$ is not positive definite;
   in addition, $\mathrm{Tr}[F C_\alpha] = F_{\max}$ is non-strict at the maximizing index).
   Replacing $F_{\max}$ by $M_0 = (1 + \max(0, F_{\max})) / 2 \in (\max(0, F_{\max}), 1)$ and
   choosing $0 < \varepsilon \le \min(M_0 / 2, (1 - M_0) / (2(d - 1)))$ yields a strictly
   positive-definite matrix $F = \varepsilon I + (M_0 - \varepsilon) e_{\mathrm{diag}} e_{\mathrm{diag}}^\dagger \succ 0$
   satisfying every inequality of Eq. (11) strictly for all $d \ge 1$
   (`Papers.arxiv_2509_06360.exists_strictlyFeasible_of_lt_one`), establishing Theorem 1 in full
   (`Papers.arxiv_2509_06360.thm_lb`).
