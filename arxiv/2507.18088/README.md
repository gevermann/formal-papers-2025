# An Initialization-free Quantum Algorithm for General Abelian Hidden Subgroup Problem

Lean 4 formalization of **Sekang Kwon and Jeong San Kim**, *"An Initialization-free Quantum
Algorithm for General Abelian Hidden Subgroup Problem"* (`arXiv:2507.18088`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2507_18088`.

## Source & Attribution

- **Title**: *An Initialization-free Quantum Algorithm for General Abelian Hidden Subgroup Problem*
- **Author(s)**: Sekang Kwon, Jeong San Kim
- **Copyright**: Copyright © 2025 Sekang Kwon, Jeong San Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.18088 (`arXiv:2507.18088`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all numbered definitions, lemmas, propositions, theorems, and state/channel
identities of `arXiv:2507.18088`:

- **Algebraic framework (`Defs.lean`)**: Definition 1 (HSP separating condition), finite abelian
  groups `G = ⨁_{j=1}^k ℤ_{N_j}`, coordinate subgroups `H = ⨁_{j=1}^k ⟨h_j⟩`, Definition 2
  (generalized inner product modulo `M = lcm(N_1, ..., N_k)`), Definition 3 (orthogonal subgroup
  `H⊥` with character orthogonality, cardinality duality `|H| · |H⊥| = |G|`, and biduality
  `(H⊥)⊥ = H`), Lemma 1 (`lem_H_perp`), and explicit GCD-based classical recovery of coordinate
  generators (`recoverCoordGenerators_eq`).
- **Quantum Fourier transform & coset states (`QuantumFourier.lean`)**: tensor-product abelian QFT
  `F_G = ⨂ F_{N_j}` built directly over `Cslib.Quantum.qft`, coset states `|r + H⟩`, the cyclic
  geometric character sum, and `F_G |r + H⟩` proved for arbitrary subgroups `H ≤ G` (strictly
  generalizing Eq. (15) beyond coordinate-split subgroups).
- **Standard AHSP algorithm (`StandardAHSP.lean`)**: additive quantum oracle `U_f`, state
  evolution `|ψ_0⟩`–`|ψ_3⟩`, exact uniform measurement distribution on `H⊥`
  (`standardMeasure_eq_uniform`), exact post-measurement auxiliary state (`standardPostMeasure_eq`),
  and a proof that the auxiliary register is never left in `|0⟩_B` (up to global phase) whenever
  `H ≠ ⊤` (`standardPostMeasure_ne_smul_ket_zero`).
- **Initialization-free AHSP algorithm (`InitFreeAHSP.lean`)**: Definition 4 (the involution
  `S_z |y⟩ = ω^{z · y} |-y⟩`) and its exact factorization `S_z = F_Y^2 D_z`, exact decoupling of
  each unitary branch `Λ_z = U_A(z) ⊗ I_B` (`ifqaUnitary_eq_kronecker`), pure-state evolution
  `|φ_1⟩`–`|φ_4⟩`, single-branch and averaged probabilities, the mixed-state channel `Λ`, exact
  output decoupling `Λ(|0⟩⟨0|_A ⊗ ρ_B) = ρ_{H⊥} ⊗ ρ_B` (`ifqaChannel_init_eq_uniform_kron`),
  exact mixed-state measurement probability matching standard AHSP (`ifqaChannel_mixed_prob`), and
  multi-round restoration of any unknown density matrix `ρ_B` (`ifqaChannel_iter_restores_aux`).
- **Concrete 1- and 2-qubit circuit synthesis (`QubitCircuits.lean`)**: explicit circuits in
  `Cslib.Quantum.Circuit` realizing the abelian QFT (`abelianQftCircuit`, at most
  `⌊log₂ |G|⌋^2 + ⌊log₂ |G|⌋` gates) and `S_z = F_Y^2 D_z` (`abelianUnitarySCircuit`, at most
  `2 ⌊log₂ |Y|⌋^2 + 3 ⌊log₂ |Y|⌋` gates) using only 1- and 2-qubit gates, with exact matrix
  equality to `abelianQFT` and `unitaryS` for every finite abelian 2-group `⨁ ℤ_{2^{n_j}}`. For
  general non-power-of-two cyclic orders `N_j`, Proposition 1 and Theorem 1 are proved at the
  exact unitary, channel, and oracle/primitive complexity level (`prop_stan`, `thm_ifqa`), while
  exact 1- and 2-qubit gate-level circuits are proved for arbitrary finite abelian 2-groups
  (`prop_stan_qubit_circuit`, `thm_ifqa_qubit_circuit`).
- **Random generation, asymptotics & headline theorems (`MainTheorems.lean`)**: unconditional
  `O(log |G|)` random subgroup-generation proof (`prob_not_closure_eq_top_le`,
  `prob_generate_orthogonalSubgroup_ge`) via a `3/4`-contracting Lagrange potential, formal
  `Asymptotics.IsBigO Filter.atTop` `O(log |G|)` and `O(log^3 |G|)` bounds, Proposition 1,
  Theorem 1, their generalizations to arbitrary `H ≤ G`, their concrete qubit-circuit forms, and
  two non-degenerate joint non-vacuity witnesses (`witness_nondegenerate_ahsp` on `ℤ_4 × ℤ_6` and
  `witness_nondegenerate_qubit_ahsp` on `ℤ_4 × ℤ_4`).

## Module Map

| File | Contents |
| :--- | :--- |
| [Papers/arxiv_2507_18088.lean](Papers/arxiv_2507_18088/) | Public package entrypoint re-exporting all submodules |
| [Defs.lean](Papers/arxiv_2507_18088/Defs.lean) | Definitions 1–3, Lemma 1, duality, generator recovery, Section 2.1 counterexamples |
| [QuantumFourier.lean](Papers/arxiv_2507_18088/QuantumFourier.lean) | Abelian QFT `F_G`, coset states `|r + H⟩`, character sums, `F_G |r + H⟩` |
| [StandardAHSP.lean](Papers/arxiv_2507_18088/StandardAHSP.lean) | Oracle `U_f`, standard AHSP states, uniform `H⊥` distribution, post-measurement state |
| [InitFreeAHSP.lean](Papers/arxiv_2507_18088/InitFreeAHSP.lean) | Definition 4 (`S_z`), phase kickback, channel `Λ`, decoupling & `ρ_B` restoration |
| [QubitCircuits.lean](Papers/arxiv_2507_18088/QubitCircuits.lean) | Exact 1- and 2-qubit circuits for `F_G` and `S_z` over abelian 2-groups |
| [MainTheorems.lean](Papers/arxiv_2507_18088/MainTheorems.lean) | Random generation, `IsBigO` bounds, Proposition 1, Theorem 1, joint witnesses |

## Correspondence with `arXiv:2507.18088`

| Paper item (`arXiv:2507.18088`) | Lean declaration(s) (`Papers.arxiv_2507_18088.*`) |
| :--- | :--- |
| Definition 1 (Eq. (1)) | `HidesSubgroup`, `HidesAddSubgroup`, `hidesSubgroup_iff_leftCoset`, `hidesAddSubgroup_iff_leftAddCoset` |
| Eqs. (2), (4), (18) | `CyclicProd`, `cyclicProdEquivDirectSum`, `coordSubgroup`, `quotientCoordSubgroupEquiv` |
| Definition 2 (Eq. (5)) | `groupLCM`, `innerWeight`, `genInnerProd`, `stdAddChar_genInnerProd_eq_prod` |
| Definition 3 (Eq. (6)) | `orthogonalSubgroup`, `mem_orthogonalSubgroup_iff`, `card_mul_card_orthogonalSubgroup`, `orthogonalSubgroup_orthogonalSubgroup` |
| Lemma 1 (Eq. (7)) | `lem_H_perp`, `mem_orthogonalSubgroup_coordSubgroup_iff`, `card_orthogonalSubgroup_coordSubgroup` |
| Section 2.2 QFT & coset states (Eqs. (9)–(15)) | `abelianQFT`, `cosetState`, `geom_sum_cyclic`, `abelianQFT_cosetState`, `abelianQFT_cosetState_coordSubgroup` |
| Section 3 standard AHSP & Eq. (24) (Eqs. (16)–(24)) | `abelianAddOracle`, `standardState1_eq`, `standardState2_eq_coset_sum`, `standardState3_eq_sum`, `standardMeasureProb_eq`, `standardMeasure_eq_uniform`, `standardPostMeasure_eq`, `standardPostMeasure_ne_smul_ket_zero` |
| Proposition 1 | `prop_stan`, `prop_stan_general`, `prop_stan_qubit_circuit`, `ahspRounds_isBigO_log`, `standardQubitGateBound_isBigO_log_cubed` |
| Definition 4 (Eq. (28)) | `phaseDiag`, `unitaryS`, `unitaryS_eq_qft_sq_mul_phaseDiag`, `unitaryS_ket`, `unitaryS_mul_self` |
| Section 4 pure-state evolution & probabilities (Eqs. (26)–(35)) | `ifqaState1_eq`, `ifqaState2_eq`, `ifqaState3_eq`, `ifqaState3_eq_coset_sum`, `ifqaState4_eq`, `ifqaProbZ_eq`, `ifqaAvgProb_eq` |
| Section 4 mixed-state channel & restoration (Eqs. (36)–(37)) | `ifqaChannel`, `ifqaChannel_eq_ratio_sum`, `isDensityMatrix_ifqaChannel`, `ifqaChannel_init_eq_uniform_kron`, `partialTraceLeft_ifqaChannel_init`, `ifqaChannel_mixed_prob`, `ifqaChannel_iter_restores_aux` |
| Theorem 1 | `thm_ifqa`, `thm_ifqa_general`, `thm_ifqa_qubit_circuit`, `ifqaQueries_isBigO_log`, `ifqaQubitGateBound_isBigO_log_cubed` |

## Upstream Libraries Reused

This formalization builds directly on canonical declarations from `Mathlib` and `CslibFrontier`
(`Cslib.Quantum` / `Cslib.Probability`):

- `CslibFrontier.Foundations.Quantum.Fourier` (`Cslib.Quantum.qft`, `qft_apply_eq_exp`, `qft_ket`, `qft_ket_zero`)
- `CslibFrontier.Foundations.Quantum.Register` (`Cslib.Quantum.ket`, `prodState`, `onFirst`, `onSecond`, `unitaryEquiv`)
- `CslibFrontier.Foundations.Quantum.Measurement` (`Cslib.Quantum.measure`, `condState`, `postMeasure`)
- `CslibFrontier.Foundations.Quantum.DensityMatrix` (`Cslib.Quantum.IsDensityMatrix`, `pureState`, `partialTraceLeft`)
- `CslibFrontier.Computability.Circuit.Quantum.Basic` (`Cslib.Quantum.Gate`, `PlacedGate`, `Circuit`, `place`, `Gate.hadamard`, `Gate.controlled`, `Gate.ofPerm`, `Gate.ofInvolutive`)
- `CslibFrontier.Foundations.Analysis.Fourier.ZModMultiples` (`ZMod.sum_dvd_val_stdAddChar_mul`)
- `CslibFrontier.Probability.PMF.Uniform` (`Cslib.Probability.PMF.uniformOfFinset`)
- `Mathlib.Analysis.Fourier.ZMod` (`ZMod.stdAddChar`), `Mathlib.Analysis.Asymptotics.Defs` (`Asymptotics.IsBigO`)

## Formalization Notes

During formalization of `arXiv:2507.18088`, three minor presentation discrepancies in the source
text were identified, verified by compiling counterexamples under standard Lean axioms, and
addressed without affecting the main results:

1. **Coordinate-splitting remark for subgroups (Section 2.1, Eq. (4))**:
   Section 2.1 remarks that any subgroup `H` of a finite abelian group `G = ⨁_{j=1}^k ℤ_{N_j}`
   can be written as a coordinate direct sum `H = ⨁_{j=1}^k ⟨h_j⟩`. In general, this fails both
   for a fixed cyclic decomposition (`Papers.arxiv_2507_18088.exists_subgroup_not_coordSubgroup`,
   using the diagonal subgroup of `ℤ_2 × ℤ_2`) and even if one allows an arbitrary additive
   isomorphism `G ≃+ ⨁ ℤ_{N_j}`
   (`Papers.arxiv_2507_18088.exists_subgroup_not_splittable_any_cyclic_decomp`, using
   `⟨(2, 1)⟩ ≤ ℤ_8 × ℤ_2`). All numbered results (`lem_H_perp`, `prop_stan`, `thm_ifqa`)
   explicitly assume Eq. (4) as stated in the paper, and the formalization
   additionally proves the full quantum analysis (`abelianQFT_cosetState`, `StandardAHSP`,
   `InitFreeAHSP`, `prop_stan_general`, `thm_ifqa_general`, `prop_stan_qubit_circuit`,
   `thm_ifqa_qubit_circuit`) for arbitrary subgroups `H ≤ G` without requiring coordinate
   splitting.

2. **Convention for trivial coordinate factors in Lemma 1 (Section 2.1 & Lemma 1)**:
   Section 2.1 and Lemma 1 describe `h_j` as the "smallest nonnegative
   generator" of `⟨h_j⟩ ≤ ℤ_{N_j}`. When a coordinate factor is trivial (`⟨0⟩ = {0} ≤ ℤ_{N_j}`),
   the literal smallest nonnegative representative `h_j = 0` makes the index range
   `0 ≤ t_j < h_j` in Eq. (7) empty, whereas `0 ∈ H⊥`
   (`Papers.arxiv_2507_18088.nonneg_zero_generator_breaks_lem_H_perp`). Taking `h_j` to be the
   smallest *positive* divisor of `N_j` generating `⟨h_j⟩` (so `h_j = N_j` for `{0}`) makes
   `h_j ∣ N_j`, `|H| = ∏ (N_j / h_j)`, `G / H ≅ ⨁ ℤ_{h_j}`, and Lemma 1 (`lem_H_perp`) hold
   uniformly for all coordinate subgroups, including trivial factors.

3. **Intermediate phase factorization in Eq. (29) (Section 4)**: In the
   intermediate step `|φ_2⟩_{AB} = U_f (I_A ⊗ S_z) |φ_1⟩_{AB}`, Eq. (29) writes
   the `b`-dependent factor `ω_{h_1}^{z_1 (b_1 + f(x)_1)} ⋯ ω_{h_k}^{z_k (b_k + f(x)_k)}` outside
   the state `|-Φ⟩_B`. Because `ω^{z · b}` depends on the summation index `b` inside `|Φ⟩_B`,
   the auxiliary factor is `S_z |Φ⟩_B = ∑_b β_b ω^{z · b} |-b⟩_B`, which is not a scalar multiple
   of `|-Φ⟩_B` in general (`Papers.arxiv_2507_18088.unitaryS_not_smul_negState`, witnessed on
   `Y = ℤ_2`, `z = 1`, `|Φ⟩ = |0⟩ + |1⟩`). The exact intermediate state is proved in
   `Papers.arxiv_2507_18088.ifqaState2_eq`:
   `|φ_2⟩_{AB} = (|G|^{-1/2} ∑_x ω^{z · f(x)} |x⟩_A) ⊗ (S_z |Φ⟩_B)`. Applying `I_A ⊗ S_z` in the
   next step cancels `S_z^2 = I_B` (`unitaryS_mul_self`), recovering Eq. (31)
   (`ifqaState3_eq`) and all subsequent formulas (Eqs. (32)–(37)
   and Theorem 1) verbatim.
