# Counting with the Quantum Alternating Operator Ansatz (`arXiv:2503.07720`)

Lean 4 (`v4.36.0`) formalization of all mathematical definitions, circuit identities, reductions,
counting algorithms, sample-complexity bounds, and Ising Hamiltonian encodings in *Counting with
the quantum alternating operator ansatz* (`arXiv:2503.07720`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

> **Scope:** Every formalizable mathematical claim in Sections 2–5 of `main.tex` is formalized
> and verified in `namespace Papers.arxiv_2503_07720`, including exact repairs and compiling
> counterexamples for edge-case discrepancies noted in [Formalization Notes](#formalization-notes).
> Empirical tensor-network simulation plots, hyperparameter sweeps, and numerical fits in Section 5
> and Appendices A–B are computational experiments outside proof scope.

## Source & Attribution

- **Title**: *Counting with the quantum alternating operator ansatz*
- **Author(s)**: Julien Drapeau, Shreya Banerjee, Stefanos Kourtis
- **Copyright**: Copyright © 2025 Julien Drapeau, Shreya Banerjee, Stefanos Kourtis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.07720 (`arXiv:2503.07720`); DOI: https://doi.org/10.1088/2058-9565/ae57d6
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Paper Mapping

| Module | Source section (`main.tex`) | Key formalized results |
| :--- | :--- | :--- |
| `Papers.arxiv_2503_07720.QAOA` | Sec. 2 (Eqs. (1)–(4), L71–97), Sec. 3 (Eqs. (6)–(7), L144–152), Sec. 4 (Eq. (10), L170–177) | `xMixerHamiltonian_isHermitian`, `hasDerivAt_xMixerUnitary`, `eval_hadamardLayer_ket_zero`, `groverMixer_eq_conj_zeroProj`, `inner_diagHamiltonianOp_eq_energyExpectation`, `inner_solutionProjector_eq_successRate`, `nonuniformity_eq_half_sum`, `gmQaoaState_amplitude_eq`, `gmQaoaState_groundState_amplitudes_equal`, `postselectMeasure_gmQaoa_eq_uniform`, `nonuniformity_postselectMeasure_gmQaoa`, `witness_gmQaoa_uniformity_three_qubits` |
| `Papers.arxiv_2503_07720.GroverSelfReduction` | Sec. 4 (Fig. 2, L178–202) | `selfReduced_qaoaState_eq`, `successRate_selfReducedGmQaoaState`, `gmQaoa_groverLimit_amplitudes`, `successRate_gmQaoa_groverLimit`, `successRate_gmQaoa_groverLimit_eq_cslib_grover`, `solutionRatio_le_of_majority_branch`, `groverLimit_successRate_mono_prePeak`, `counterexample_groverLimit_successRate_overshoot`, `witness_groverLimit_prePeak_mono` |
| `Papers.arxiv_2503_07720.JVV` | Sec. 3 (Eqs. (5), (8)–(9), `thm:jvv`, L103–164) | `sat_selfReducible_iff`, `jvv_telescoping_product`, `jvv_isFPRAS_of_isFPAUS`, `jvv_mem_FPRAS_of_mem_FPAUS`, `jvv_mem_FPAUS_iff_mem_FPRAS`, `jvv_fpras_multiplicative_approx`, `abs_branchProb_sub_le_nonuniformity`, `theorem_jvv_nonuniform`, `theorem_jvv_nonuniform_O_eta_n`, `jvv_constant_nonuniformity_exponential_bias`, `witness_jvv_nonuniform` |
| `Papers.arxiv_2503_07720.PostselectSampling` | Sec. 4 (Algorithm 1 `alg:vqcount` lines 5–11) | `sum_pi_sub_mean_sq`, `toOuterMeasure_ge_le_div_sum`, `toOuterMeasure_pi_indicator_abs_ge_le`, `prob_hits_lt_le_chebyshev`, `postselectBatchPMF_some_toReal`, `pi_map_splitBatch` |
| `Papers.arxiv_2503_07720.VQCount` | Sec. 4 (Algorithm 1 `alg:vqcount`, L205–232) & Conclusion (L321) | `vqCountSingleRun_accuracy`, `vqCountBoosted_accuracy`, `vqCountTotalShots_le`, `vqCountBoosted_gmQaoa_accuracy`, `vqCount_ratio_sundar_eq`, `vqCount_exponential_improvement_over_sundar`, `sundar_smaller_when_N_eq_one`, `witness_vqCountBoosted_gmQaoa` |
| `Papers.arxiv_2503_07720.IsingMappings` | Sec. 5 (Eq. (11), L239–256) | `groundStates_nae_eq_solutions`, `groundStates_oneInThree_eq_solutions`, `groundStates_oneInThree_regular_eq_solutions`, `isingHamiltonian_inverted_spin_eq`, `counterexample_oneInThree_positive_field_sign`, `counterexample_oneInThree_irregular_constant_field`, `witness_k4_cubic_oneInThree_and_nae` |

## Upstream Library Reuse

This formalization builds directly on canonical carriers and theorems from `Mathlib`, `Cslib`, and
`CslibFrontier`:

- **Quantum registers, circuits, measurement, and Grover's algorithm:**
  `Cslib.Quantum.Qubits`, `Cslib.Quantum.ket`, `Cslib.Quantum.measure`, `Cslib.Quantum.measureProb`,
  `Cslib.Quantum.Circuit`, `Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.searchAngle`,
  `Cslib.Quantum.grover`, and `Cslib.Quantum.run_grover_of_weight`.
- **Total-variation distance, concentration, and median boosting:**
  `Cslib.Probability.PMF` (`MetricSpace`, `dist_eq`, `uniformOfFinset`, `pi`, `filter`),
  `Cslib.Probability.CloseTo`, `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul`,
  `Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul`,
  `Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le`, and `Cslib.median`
  (`Cslib.le_median`, `Cslib.median_le`).
- **JVV self-reducibility and propositional CNF:**
  `Cslib.Complexity.SelfReducible`, `Cslib.Complexity.IsFPAUS`, `Cslib.Complexity.IsFPRAS`,
  `Cslib.Complexity.SelfReducible.isFPRAS_of_isFPAUS`, `mem_FPRAS_of_mem_FPAUS`,
  `mem_FPAUS_iff_mem_FPRAS`, `IsFPRAS.approx`, `Cslib.Logic.PL.CNF`, `CNF.evalNAE`, and
  `CNF.evalOne`.

## Formalization Notes

The following mathematical clarifications and sharpened side conditions arose while formalizing
`arXiv:2503.07720` (`main.tex`). Each point is backed by a
compiling Lean 4 theorem proved strictly under standard Lean axioms.

1. **Grover-limit monotonicity under majority-branch self-reduction (`main.tex` Sec. 4, L184–185, `arXiv:2503.07720`):**
   The text notes that in the Grover limit ($\beta_i = \gamma_i = \pi$) at fixed depth $p = O(1)$,
   self-reduction onto the majority branch cannot decrease the solution density
   $\rho = |\mathcal{G}| / 2^n$, and states that the Grover success rate is a non-decreasing
   function of $\rho$. While majority-branch self-reduction always satisfies
   $\rho \le \rho_{\text{red}}$ (`Papers.arxiv_2503_07720.solutionRatio_le_of_majority_branch`),
   the Grover success rate $\sin^2((2p + 1)\arcsin\sqrt{\rho})$ is non-decreasing only in the
   pre-peak quarter-period $(2p + 1)\arcsin\sqrt{\rho_{\text{red}}} \le \pi / 2$
   (`Papers.arxiv_2503_07720.groverLimit_successRate_mono_prePeak`). Beyond that threshold,
   Grover overshooting strictly reduces the success rate: for $p = 1$, $n = 2$, and $|\mathcal{G}| = 1$,
   density increases from $1/4$ to $1/2$ while the success rate drops from $1$ to $1/2$
   (`Papers.arxiv_2503_07720.counterexample_groverLimit_successRate_overshoot`).

2. **Ising longitudinal field sign and variable regularity for positive `#1-in-3SAT` (`main.tex` Sec. 5, L239 & Eq. (11), L250–254, `arXiv:2503.07720`):**
   Under the spin convention $\sigma_i = 2x_i - 1$ (L239) and
   $H_P = -\sum_{(i,j)\in E} J_{ij}\sigma_i\sigma_j - \sum_{i\in V} h_i\sigma_i$ (Eq. (11), L250)
   with $J_{ij} = -1$, setting $h_i = +1$ (L252) shifts the clause minimum from spin sum
   $\sigma_a + \sigma_b + \sigma_c = -1$ (1-in-3SAT) to $+1$ (2-in-3SAT): on a single clause, the
   non-solution $(1,1,0)$ has energy $-2 < 0 = H_P(1,0,0)$
   (`Papers.arxiv_2503_07720.counterexample_oneInThree_positive_field_sign`). Using $h_i = -1$
   (equivalently inverted spins $\tilde\sigma_i = 1 - 2x_i$ with $h_i = +1$,
   `Papers.arxiv_2503_07720.isingHamiltonian_inverted_spin_eq`) gives an exact ground-state
   bijection on every $d$-variable-regular formula such as the cubic-graph ensemble ($d = 2$,
   L254; `Papers.arxiv_2503_07720.groundStates_oneInThree_regular_eq_solutions`), whereas general
   irregular formulas require degree-weighted fields $h_i = -\deg(i)$
   (`Papers.arxiv_2503_07720.groundStates_oneInThree_eq_solutions`,
   `Papers.arxiv_2503_07720.counterexample_oneInThree_irregular_constant_field`). Here the edge
   sum runs over clause triangles, which coincides with the simple Ising graph whenever no two
   clauses share two variables (automatic for simple cubic graphs).

3. **Nonuniformity scaling in Theorem 1 (`main.tex` Sec. 3, `thm:jvv`, L154–156 vs. L159 & Fig. 4 L262, `arXiv:2503.07720`):**
   Theorem 1 states multiplicative approximation factor $1 + O(\eta n)$ for a generator with
   nonuniformity $\eta$; as clarified at L159 and in Fig. 4 (L262), the linear multiplicative error
   regime requires $\eta = O(1/n)$ (formalized with explicit condition $16\eta n \le 1$ in
   `Papers.arxiv_2503_07720.theorem_jvv_nonuniform_O_eta_n`). For constant $\eta = 1/4$ on
   $W = \{0,1\}^n$, a generator placing probability $3/4$ on bit `0` at every level incurs an
   exponential multiplicative bias $(3/2)^n$
   (`Papers.arxiv_2503_07720.jvv_constant_nonuniformity_exponential_bias`).

4. **Exponential-solution regime relative to Sundar et al. (`main.tex` Sec. 4, L230 vs. Conclusion L321, `arXiv:2503.07720`):**
   L230 writes *"When $N = O(2^n)$, VQCount requires exponentially fewer samples than the methods of
   Ref. [Sundar et al.]"*, meaning exponentially many solutions $N(n) = \Omega(c^n)$ ($c > 1$), as
   stated in the Conclusion (L321: *"whenever the number of solutions is exponential"*). An upper
   bound $N \le 2^n$ alone includes $N = 1$, where Sundar et al.'s complexity is strictly smaller
   (`Papers.arxiv_2503_07720.sundar_smaller_when_N_eq_one`), while any exponential lower bound
   $N(n) \ge c_0 c^n$ ($c > 1, c_0 > 0$) gives exponential decay $O(n^2 / (\sqrt{c})^n) \to 0$
   (`Papers.arxiv_2503_07720.vqCount_exponential_improvement_over_sundar`).
