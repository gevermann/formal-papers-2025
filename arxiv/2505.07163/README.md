# Exact Spin Elimination in Ising Hamiltonians and Energy-Based Machine Learning (`arXiv:2505.07163v1`)

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, exact spin-elimination theory,
Walsh–Hadamard / FWHT algorithms, elimination gadgets, and analytical applications in Natalia G.
Berloff, *Exact Spin Elimination in Ising Hamiltonians and Energy-Based Machine Learning*
(`arXiv:2505.07163v1`; also listed on arXiv as *Exact Spin Elimination for Quadratic and k-Local
Ising Optimization*).

All formalized theorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Exact Spin Elimination in Ising Hamiltonians and Energy-Based Machine Learning* (also listed on arXiv as *Exact Spin Elimination for Quadratic and k-Local Ising Optimization*)
- **Author(s)**: Natalia G. Berloff
- **Copyright**: Copyright © 2025 Natalia G. Berloff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.07163 (`arXiv:2505.07163v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

Every analytical result, equation, gadget, and exact worked reduction in Sections 1–6 and
Appendices A.1, A.3, and A.4 of `main.tex` is formalized in `namespace Papers.arxiv_2505_07163`.
Empirical Monte-Carlo / gradient-descent frequency plots (Figures 3, 5, and 6, including the
`N = 32` random-trial statistics in Section 5) and the Mathematica source listing in Appendix A.2
(whose underlying mathematical Walsh–Hadamard expansion is proved in `Elimination.lean`) are
non-theorem empirical/implementation material.

The formalization builds directly on canonical upstream libraries:

- **`CslibFrontier.Foundations.BooleanAnalysis.Fourier`** &
  **`CslibFrontier.Foundations.Data.BitString.Sign`**: `Cslib.BitString.signVal`,
  `Cslib.BitString.bitVal`, `Cslib.BitString.chi`, `Cslib.BitString.fourierCoeff`, Boolean Fourier
  inversion (`sum_fourierCoeff_mul_chi`), uniqueness (`fourierCoeff_sum_mul_chi`), and even-parity
  vanishing (`fourierCoeff_eq_zero_of_odd_card`).
- **`CslibFrontier.Foundations.Combinatorics.WeightedCut`**: `Cslib.WeightedCut.cutWeight` and
  cut-complement symmetry for the exact Max-Cut / Ising Hamiltonian correspondence.
- **`PaperLib.LinearAlgebra.Matrix.WalshHadamard`**: `Matrix.sylvesterHadamard`,
  `Matrix.bitsEquiv`, and `Matrix.qubitSplitEquiv` for proving correctness of the recursive
  butterfly Fast Walsh–Hadamard Transform.
- **`PaperLib.Combinatorics.SimpleGraph.Brooks`**: `SimpleGraph.colorable_of_forall_degree_le_of_cliqueFree`
  and `SimpleGraph.exists_isNIndepSet_of_colorable` for the `≥ N / 3` independent-set spin
  reduction on cubic `K_4`-free graphs.
- **`TauCeti.Analysis.SpecialFunctions.Hyperbolic`**: `Real.hasDerivAt_tanh` for the continuous
  Hopfield Lyapunov derivative analysis.

## Module Structure & Paper Correspondence

| Paper section / equation (`main.tex`) | Lean module | Main declarations (`Papers.arxiv_2505_07163.*`) |
| :--- | :--- | :--- |
| §1 Eq. (1) (`main.tex:70`), §2 Eqs. (2)–(3) (`main.tex:119-138`) | `Defs.lean`, `Elimination.lean` | `IsingHamiltonian`, `conventionalTwoLocalHamiltonian_eval`, `conventionalTwoLocalHamiltonian_isTwoLocal`, `termIndexedHamiltonian_eval`, `termIndexedHamiltonian_isKLocal` |
| §2 Local block Eq. (4) & exact spin elimination (`main.tex:141-189`), §6 order independence (`main.tex:781`) | `Defs.lean`, `Elimination.lean` | `existsUnique_hamiltonian_eval`, `neg_abs_eq_walsh_expansion`, `IsingHamiltonian.groundEnergy_eliminate`, `IsingHamiltonian.groundEnergy_eliminateSub`, `IsingHamiltonian.isGroundState_backMap_of_isGroundState_eliminate`, `IsingHamiltonian.spin_eq_optimalSpin_of_isGroundState_of_ne_zero`, `IsingHamiltonian.isGroundState_update_both_of_localPoly_eq_zero`, `IsingHamiltonian.eliminate_comm`, `IsingHamiltonian.groundEnergy_eliminateSet`, `IsingHamiltonian.isKLocal_eliminate`, `IsingHamiltonian.isKLocal_eliminate_of_even_localPoly`, `IsingHamiltonian.locality_reduction_k_local_subgraph` |
| §2 FWHT & Eq. (5) (`main.tex:156-188`) & App. A.1 3-spin example (`main.tex:817-823`) | `Elimination.lean` | `fwht`, `fwht_eq_sylvesterHadamard_mulVec`, `fwht_div_two_pow_eq_fourierCoeff`, `appendixExampleP3_vec0`, `appendixExample_fwht`, `appendixExample_stages`, `appendixExample_eq_p3` |
| §2 Gadgets Eqs. (6)–(9), (13) (`main.tex:195-215,392`) | `Gadgets.lean` | `twoSpinGadget`, `twoSpinFieldGadget`, `threeSpinGadget`, `fullyCoupledTripletGadget` |
| §2 Symmetric `n`-spin Eqs. (10)–(11) (`main.tex:243-276`) & signed `{±1}` Eq. (12) (`main.tex:280-371`) | `Gadgets.lean` | `symSpinCoeff`, `fourierCoeff_neg_abs_sum_eq_symSpinCoeff`, `symmetric_n_spin_gadget`, `symmetric_two_spin`, `symmetric_three_spin`, `symmetric_four_spin`, `signed_spin_gadget`, `signed_three_spin_example`, `signed_four_spin_example`, `signed_zero_coupling_literal_counterexample`, `signed_zero_coupling_support_expansion` |
| App. A.3 two-body & three-body gadgets (`main.tex:950-963`) & §2 worked example `H_I^{(0)}` Eqs. (14)–(15) (`main.tex:399-417`) | `Gadgets.lean` | `twoBodyGadget`, `threeBodyGadget`, `exampleHI0_elim_s1_gadget`, `exampleHI0_elim_four`, `exampleHI0_unique_groundState` |
| §3 Cubic Max-Cut (`main.tex:423-461`) | `MaxCut.lean` | `graphIsing`, `graphIsing_eval_eq_card_edgeFinset_sub_two_mul_cutWeight`, `isGroundState_graphIsing_iff_maxCut`, `isTwoLocal_eliminateSet_graphIsing_of_isIndepSet`, `neighbors_card_le_six_of_regular_three`, `neighbors_card_le_four_of_disjoint_closedNbrs`, `exists_twoLocal_cubic_reduction_one_third`, `cubic_reduction_nonvacuity_K33`, `telescoping_k_local_remaining_fraction` |
| §4 `J`-Möbius Ladder Eqs. (16)–(18) (`main.tex:464-508`) | `MobiusLadder.lean` | `mobiusHamiltonian`, `mobiusHamiltonian_eval_S0`, `mobiusHamiltonian_eval_S1`, `mobiusHamiltonian_S0_lt_S1_iff`, `mobiusHamiltonian_groundState_S0_of_le`, `mobiusHamiltonian_groundState_S1_of_ge`, `mobius8H3_paper_sign_counterexample`, `mobius8H3_exact_reduction`, `mobius8H6_paper_factor_counterexample`, `mobius8H6_exact_reduction` |
| §5 Hopfield networks & Lyapunov Eqs. (19)–(20) (`main.tex:529-570`) | `HopfieldAdder.lean` | `hebbianCoupling`, `hopfieldEnergy_eq_sub_sum_sq`, `hopfield_orthogonal_patterns_groundState`, `hopfield_orthogonal_nonvacuity`, `denseHopfieldTensor`, `lyapunov_paper_counterexample`, `lyapunov_hopfield_standard_hasDerivAt_nonpos` |
| §5 Eq. (21) & App. A.4 Two-bit ripple-carry adder (`main.tex:575-596,967-1013`) | `HopfieldAdder.lean` | `isSpin_adderCarry`, `adderH0_eq_eight_add_simp`, `adderH1_exact`, `adderH2_exact`, `adderH3_exact`, `adderH4_exact`, `adderH4_isTwoLocal`, `adderH0_groundStates_card`, `adderH4_minima_card_and_projection` |
| §6 Factorization of `291311` Eqs. (22)–(23) (`main.tex:631-677`) & `H_c^{10}` Eq. (24) (`main.tex:681-782`) | `Factorization.lean` | `factor291311_hp_eq_h3p`, `factor291311_h2p_exact`, `factor291311_groundStates`, `hc10_localPoly_s1`, `hc3_exact`, `hc2_exact`, `hc10_unique_groundState` |

## Formalization Notes

During formalization of `arXiv:2505.07163v1`, we encountered several minor formula discrepancies
and clarifying points in `main.tex`, each verified with compiling counterexamples and sharp
repaired theorems under standard Lean axioms:

1. **Signed `{±1, 0}` coupling expansion (`main.tex:280-320`)**: The heading introduces
   `σ_i ∈ {±1, 0}` and sets `t_i = σ_i s_i ∈ {±1}`, applying the `n`-spin coefficients `c_{2k}(n)`
   directly. When some `σ_i = 0`, `t_i = 0 ∉ {±1}` and the literal `c_{2k}(n)` formula does not
   hold: for `n = 3`, `σ = (1, 1, 0)`, and `s = (1, -1, 1)`, `-|∑ σ_i s_i| = 0` whereas the
   literal `n = 3` expansion evaluates to `-1`
   (`Papers.arxiv_2505_07163.signed_zero_coupling_literal_counterexample`). The formula holds
   verbatim whenever `σ_i ∈ {±1}` for all `i` (`signed_spin_gadget`), and for general
   `σ_i ∈ {±1, 0}` after restricting to the nonzero support `U = {i | σ_i ≠ 0}` with coefficients
   `c_{2k}(|U|)` (`signed_zero_coupling_support_expansion`).

2. **Sign of the `J`-dependent block in `H_M^{(3)}` for the `N = 8` Möbius ladder
   (`main.tex:483-488`, Eq. (17))**: Eliminating spins `s_1, s_3, s_6` from `H_M^{(0)}`
   (`main.tex:479-480`, Eq. (16)) yields `+(1/2) J (-3 + s_2 s_4 - 2 s_2 s_5 - 2 s_2 s_7 -
   s_4 s_7 + s_5 s_7 + s_2 s_8 + 2 s_4 s_8 - s_5 s_8)` for `0 ≤ J ≤ 2`
   (`mobius8H3_exact_reduction`), rather than `-(1/2) J (...)` as printed in `main.tex:486`. At
   `J = 1/2` and `s = (+1, ..., +1)`, the exact reduced energy is `-5` while the printed expression
   gives `-3` (`mobius8H3_paper_sign_counterexample`).

3. **Factor of `2` in the `J < 1/2` branch of `H_M^{(6)}` for the `N = 8` Möbius ladder
   (`main.tex:493-500`, Eq. (18))**: Eliminating spins `1, 2, 3, 4, 6, 8` from `H_M^{(0)}` yields
   `-4 - 4J` for `J ≥ 1/2` and `-6 + 2(2J - 1) s_5 s_7` for `0 ≤ J < 1/2`
   (`mobius8H6_exact_reduction`), rather than `-6 + (2J - 1) s_5 s_7` as printed in `main.tex:497`.
   At `J = 0` and `s_5 = s_7 = 1`, the exact reduced energy is `-8` (`H_M(S_0)`) while the printed
   branch gives `-7` (`mobius8H6_paper_factor_counterexample`). Both the critical value `J = 1/2`
   and the ground-state condition `s_5 s_7 = 1` for `0 ≤ J < 1/2` are preserved identically.

4. **Continuous Hopfield Lyapunov function (`main.tex:548-560`, Eq. (20))**: Along the
   continuous Hopfield ODE `τ ẋ_i = -x_i + ∑_j J_{ij} tanh(x_j)`, the printed candidate
   `-(1/2) ∑ J_{ij} y_i y_j + (1/2) ∑ [x_i y_i - ln(1 + y_i²)]` can strictly increase: for
   `N = 2`, `J = ![![0, 1], ![1, 0]]`, `τ = 1`, and `x_1 = x_2 = (1/2) log 3`, its time derivative
   along the ODE is strictly positive (`lyapunov_paper_counterexample`). Replacing the barrier term
   with the standard Hopfield (1984) integral `∑ [x_i y_i + (1/2) ln(1 - y_i²)]` restores
   `dE/dt = -τ ∑ (1 - tanh²(x_i)) ẋ_i² ≤ 0` for every symmetric `J` and `τ > 0`
   (`lyapunov_hopfield_standard_hasDerivAt_nonpos`).

5. **Minimum count of the 4-spin reduced adder `H_a^{(4)}` (`main.tex:590-596`)**: The original
   8-spin Hamiltonian `H_a^{(0)}` has exactly `16` zero-energy ground states
   (`adderH0_groundStates_card`). Its exact 4-spin reduction `H_a^{(4)}` (`adderH4_exact`) has
   exactly `9` distinct zero-energy configurations in `{±1}^4`, whose projection coincides with the
   image of the `16` full ground states (`adderH4_minima_card_and_projection`); back-mapping the
   eliminated inputs `(s_1, s_2, s_3, s_4)` recovers all `16` ground states with multiplicities
   corresponding to degenerate local fields (e.g., commutativity of addition).

6. **Minor typographical conventions in worked examples**: In `main.tex:781`, the printed spin
   tuple `(1,-1,1,,1,1,1,-1,1,1,-1,1)` contains a typographical double comma and repeated `1`
   (11 entries), whereas the accompanying 10-bit binary string `(0100010010)` corresponds to the
   verified unique 10-spin ground state `(1, -1, 1, 1, 1, -1, 1, 1, -1, 1)` of `H_c^{10}`
   (`hc10_unique_groundState`). Similarly, `main.tex:818` omits a comma in Stage 1 of the FWHT
   vector (`-2,0-4,2` for `[-4, -2, -2, 0, -2, 0, -4, 2]`, verified in `appendixExample_stages`),
   and `main.tex:988` retains the constant `+8` offset from Eq. (21) (`adderH0_eq_eight_add_simp`).
