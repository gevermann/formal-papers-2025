# Ordering Matters: Structure, Accuracy and Gate Cost in Second-Order Suzuki Product Formulas

Standalone Lean 4 (`v4.36.0`) formalization of the mathematical definitions, product-formula
error bounds, decomposition combinatorics, greedy/fractional ordering heuristics, quantum spin
Hamiltonians, and depolarising-noise crossover analysis from Matthew A Lane and Dan E Browne,
*Ordering Matters: Structure, Accuracy and Gate Cost in Second-Order Suzuki Product Formulas*
(`arXiv:2505.04240`).

## Source & Attribution

- **Title**: *Ordering Matters: Structure, Accuracy and Gate Cost in Second-Order Suzuki Product Formulas*
- **Author(s)**: Matthew A Lane, Dan E Browne
- **Copyright**: Copyright © 2025 Matthew A Lane, Dan E Browne (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.04240 (`arXiv:2505.04240v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live under `namespace Papers.arxiv_2505_04240` and are re-exported by
`Papers/arxiv_2505_04240.lean`:

| Module | Summary |
| --- | --- |
| `Papers/arxiv_2505_04240/Defs.lean` | Commutators, unitary evolution `timeEvol`, Lie–Trotter `S₁`, Strang/Suzuki `S₂`, higher-order `S_{2k}`, recursive `SuzukiTree`, and local commutator error bounds |
| `Papers/arxiv_2505_04240/ProductFormulas.lean` | Duhamel integral formula, Lie–Trotter (Eq. (1)) and Strang (Eq. (2)) convergence, sharp and verbatim Eq. (10) bounds |
| `Papers/arxiv_2505_04240/HigherOrderSuzuki.lean` | Suzuki weights `p_k` (Eq. (5)), odd-power cancellation, `5^{k-1}` copy count, time-reversal symmetry, and full arbitrary even-order `O(t^{2k+1})` scaling (Eq. (4)) |
| `Papers/arxiv_2505_04240/SuzukiTrees.lean` | `m! · 2^{m-1}` uniform decomposition count, `FullBinaryTree` node counts, extremal lengths (`2m - 1` and `2^m - 1`), fractional length `2^{w+1}(m - w) - 1`, Eqs. (8)–(9), universal `O(T^3 / r^2)` error bounds, and higher-order lifting |
| `Papers/arxiv_2505_04240/Heuristics.lean` | Shallow-vs-wide commutator criterion, greedy hybrid construction (Algorithm 1), fractional shallow/wide heuristics, extremal collapse, and concrete Pauli witnesses |
| `Papers/arxiv_2505_04240/SpinModels.lean` | `L`-qubit Pauli operators (via `CslibFrontier`), open and periodic TFIM and XYZ Heisenberg spin-chain Hamiltonians, `X`-magnetization, and uniform random Pauli Hamiltonians (via `Cslib.Probability.PMF`) |
| `Papers/arxiv_2505_04240/NoiseAndTraceDistance.lean` | Trace distance (Eq. (13), via `CslibFrontier`), operator-norm-to-trace-distance bridge, depolarising channel (Eq. (14)) with Pauli-twirl Kraus form, exact `N`-gate noisy evolution, two-sided noisy error bounds, and low/high-noise crossover theorems with a concrete 2-qubit witness |

## Main Formalized Results

| Paper Reference (`arXiv:2505.04240`) | Lean Declaration (`Papers.arxiv_2505_04240.*`) |
| --- | --- |
| Eq. (1) (`main.tex:46-48`) | `tendsto_lieTrotter`, `norm_lieTrotterStep₂_sub_timeEvol_le`, `norm_lieTrotterStep₂_pow_sub_timeEvol_le`, `norm_lieTrotter_general_step_le` |
| Eq. (2) (`main.tex:62-64`) | `tendsto_simple_suzuki`, `norm_strangStep_pow_sub_timeEvol_le`, `norm_strang_general_step_le` |
| Eq. (3) (`main.tex:68-71`) | `suzukiS2`, `SuzukiTree.suzukiS2_eq_allShallow_eval` |
| Eqs. (4)–(5) (`main.tex:79-86`) | `suzukiWeight`, `suzukiHigherOrder`, `suzukiWeight_pos`, `suzukiWeight_bounds`, `suzukiWeight_sum_eq_one`, `suzukiWeight_odd_power_cancel`, `suzukiHigherOrderCopies_eq_pow`, `timeReversal_even_order_cancel`, `suzukiHigherOrder_isBigO` |
| Eqs. (8)–(9) (`main.tex:123-128`) | `SuzukiTree.threeTermMin_eval`, `SuzukiTree.threeTermMax_eval` |
| Decomposition lengths & `m! · 2^{m-1}` space (`main.tex:137-151`) | `card_uniform_decomposition_space`, `SuzukiTree.seqLength_allShallow`, `SuzukiTree.seqLength_allWide`, `SuzukiTree.seqLength_allWide_succ`, `SuzukiTree.seqLength_bounds`, `SuzukiTree.paper_extremal_lengths_examples` |
| Eq. (10) (`main.tex:159-160`) | `norm_timeEvol_add_sub_strangStep_le_sharp` (sharp `1/24` constant), `norm_timeEvol_add_sub_strangStep_le` (verbatim Eq. (10)) |
| Universal recursive Suzuki `O(T^3 / r^2)` bound & lifting (`main.tex:75`, `155-162`) | `SuzukiTree.norm_timeEvol_sum_sub_eval_le`, `SuzukiTree.norm_eval_pow_sub_timeEvol_sum_le`, `SuzukiTree.suzukiHigherOrder_eval_isBigO` |
| Algorithm 1 & shallow/wide heuristic (`main.tex:165-192`) | `wideLocalBound_lt_shallowLocalBound_iff`, `selectHybridStep`, `hybridSuzukiTree`, `hybridSuzukiTree_validFor`, `hybridSuzukiTree_isSymmetric`, `hybridSuzukiTree_seqLength_bounds`, `hybridSuzukiTree_seqLength_eq_max_of_wide_preferred`, `hybridSuzukiTree_seqLength_eq_min_of_shallow_preferred`, `hybridSuzukiTree_error_le`, `pauli_wide_and_shallow_preference_witness` |
| Fractional heuristics & `2^{w+1}(m - w) - 1` scaling (`main.tex:193-204`, `311`) | `fractionalSuzukiTree`, `fractionalSuzukiTreeOfRatio`, `fractionalSuzukiTree_seqLength`, `fractionalSuzukiTree_single_wide_seqLength`, `SuzukiTree.seqLength_fractionalPattern`, `SuzukiTree.seqLength_fractionalPattern_mono`, `SuzukiTree.seqLength_fractionalPattern_strictMono`, `fractionalSuzukiTree_error_le` |
| Spin Hamiltonians: TFIM (Eq. (11)), XYZ (Eq. (12)), Random Pauli (`main.tex:212-238`) | `tfimHamiltonian`, `tfimPeriodicHamiltonian`, `xMagnetization`, `tfimTerms_card`, `tfimPeriodicTerms_card`, `tfim_noncommuting_terms`, `xyzHamiltonian`, `xyzPeriodicHamiltonian`, `xyzTerms_card`, `xyzPeriodicTerms_card`, `xyz_same_bond_commute`, `xyz_adjacent_bonds_noncommute`, `randomPauliOnSitePMF`, `randomPauliPairPMF`, `randomPauliConfigPMF`, `randomPauliHamiltonian` |
| Trace distance (Eq. (13)) & depolarising noise crossover (Eq. (14)) (`main.tex:240-247`, `314-343`) | `traceDistance`, `allZeroState`, `traceDistance_conj_unitary_sub_le`, `suzukiTree_traceDistance_le`, `depolarisingChannel`, `depolarisingChannel_isDensityMatrix`, `depolarisingChannel_eq_pauliTwirl`, `depolarisingChannel_traceDistance`, `depolarisingChannel_conj_unitary`, `noisyGateSequence_eq`, `traceDistance_pureState_maximallyMixed`, `traceDistance_noisy_le`, `traceDistance_noisy_ge`, `traceDistance_noisy_exact_pure`, `noise_crossover_low_noise`, `noise_crossover_high_noise`, `noise_crossover_two_qubit_witness` |

## Upstream Reuse

The formalization builds directly on canonical library carriers rather than redefining them:

- **`CslibFrontier`**: `Cslib.Quantum.pauliString`, `pauliString_isHermitian`,
  `pauliString_mul_self`, `sum_pauliTwirl`, `IsDensityMatrix`, `pureState`,
  `isDensityMatrix_pureState`, `pureState_mul_self_of_norm_eq_one`, `Cslib.Quantum.traceDistance`,
  `traceDistance_nonneg`, `traceDistance_self`, `traceDistance_comm`, `traceDistance_triangle`,
  and `Matrix.traceNorm` / polar-decomposition variational characterizations.
- **`Cslib`**: `Cslib.PMF.uniformOfFintype` and `Cslib.PMF.uniformOfFintype_apply` for uniform
  random Pauli distributions.
- **`TauCeti`**: `TauCeti.Analysis.Matrix.L2OpNorm` (`Matrix.norm_apply_le_l2_opNorm`),
  `TauCeti.Analysis.Normed.Algebra.Exponential`, and `TauCeti.Analysis.Asymptotics.Lemmas`.
- **`Mathlib`**: `CStarAlgebra`, `NormedSpace.exp`, `unitary` / `Matrix.unitaryGroup`,
  `Matrix.Norms.L2Operator`, `AnalyticAt` / `HasFPowerSeriesAt`, and `intervalIntegral`.

## Scope & Empirical Sections

All symbolic definitions, error inequalities, combinatorial counts, algorithms, spin-chain
models, and noise-channel crossover theorems in Sections 2, 3.1, and 3.2.4 of `arXiv:2505.04240`
are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The numerical simulation experiments and benchmark plots in Section 3.2 (Figures 2–5 and
empirical scaling curves on 5–7 qubit spin chains) are empirical evaluations rather than formal
mathematical claims; instead of hardcoding numerical plot data, we formalize the exact underlying
Hamiltonians (in both open-boundary form matching `main.tex:216,224` with `2L - 1` TFIM and
`3(L - 1)` XYZ terms, and periodic-boundary form matching the reported counts `m = 10, 14, 15` at
`main.tex:259,260,268` with `2L` TFIM and `3L` XYZ terms), the trace-distance metric, the exact
`N`-gate depolarising noise model, and the general analytical low-noise and high-noise crossover
theorems.

## Formalization Notes

1. **Full binary tree node count (`main.tex:138`, `arXiv:2505.04240`)**: The prose states that the
   maximum-length decomposition has $2^m - 1$ elements, *"which is the size of a full binary tree
   with $m$ leaves."* Every full binary tree with $m$ leaves actually has $2m - 1$ total nodes
   (`Papers.arxiv_2505_04240.FullBinaryTree.nodeCount_eq`), whereas a *perfect* binary tree of
   height $m - 1$ (which has $2^{m-1}$ leaves) has $2^m - 1$ total nodes
   (`Papers.arxiv_2505_04240.FullBinaryTree.perfect_nodeCount`). For $m = 3$, this discrepancy is
   witnessed explicitly by
   `Papers.arxiv_2505_04240.FullBinaryTree.fullBinaryTree_three_leaves_ne_seven`, while the
   intended maximum decomposition length $2^m - 1$ is proved unconditionally in
   `Papers.arxiv_2505_04240.SuzukiTree.seqLength_allWide`.
2. **Shallow/wide $A$–$B$ assignment (`main.tex:137-138` vs. `main.tex:141-148`, `arXiv:2505.04240`)**:
   The summary sentence at `main.tex:137-138` describes placing each new term in $B$ as yielding
   $2m - 1$ elements and in $A$ as yielding $2^m - 1$ elements, reversing the roles of $A$ and $B$
   relative to the explicit recursive definitions at `main.tex:141-148` (and the three-term
   examples in Eqs. (8) and (9) at `main.tex:123-128`), where placing the single term
   in outer $A$ is shallow (length $2m - 1$, `SuzukiTree.seqLength_allShallow`) and placing it in
   middle $B$ is wide (length $2^m - 1$, `SuzukiTree.seqLength_allWide`). Our formalization follows
   the explicit recursive definitions of `main.tex:141-148`.
