# Formalization of `arXiv:2506.03014`

Lean 4 (`v4.36.0`) formalization of *Convergence and efficiency proof of quantum imaginary time
evolution for bounded order systems* by Tobias Hartung and Karl Jansen (`arXiv:2506.03014`).

## Source & Attribution

- **Title**: *Convergence and efficiency proof of quantum imaginary time evolution for bounded order systems*
- **Author(s)**: Tobias Hartung, Karl Jansen
- **Copyright**: Copyright © 2026 Tobias Hartung, Karl Jansen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.03014 (`arXiv:2506.03014`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization verifies **all sound mathematical results** of `arXiv:2506.03014` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including Theorem 1 part 1
(continuous-time convergence with probability 1, absence of critical slowing down, exponential
convergence rates, linear-in-`Q / Δ` threshold times, and combinatorial optimisation on Pauli-`Z`
Hamiltonians), together with the sound complexity-analysis ingredients (first-order Lie–Trotter
convergence, hyperbolic Pauli-string exponentials, Pauli-string cardinality bounds, single-shot
and multi-shot variance bounds, and exact local compilation on product states).

The paper's fixed-order local-circuit compilation claim (`imaginarytimeevolution.tex:113–115`,
on which Theorem 1 part 2 at `imaginarytimeevolution.tex:74` depends) does not hold in general on
entangled states: we prove public refutation theorems under all standing and local hypotheses and
omit the strictly dependent Theorem 1 part 2 without conditional wrappers.

### Module Structure

- **Shared library modules (`PaperLib`)**:
  - `PaperLib.Computability.Quantum.HermitianPauli`: Hermitian Pauli strings, involution and
    unitarity, hyperbolic exponentials `exp (-α S) = cosh α • 1 - sinh α • S`, exact and
    polynomial Pauli-string cardinality bounds, single-shot involutory variance bounds, and the
    `BoundedOrderHamiltonian` / `PauliZHamiltonian` carriers.
  - `PaperLib.Computability.Quantum.ImaginaryTimeEvolution`: spectral setup, continuous-time ITE
    convergence (Eq. (1)), spherical gradient-flow and energy-dissipation ODEs (Eq. (2)),
    convergence rates and threshold times (Eq. (3)), and the spherical null-set theorem for
    ground-eigenspace orthogonality.
- **Paper modules (`Papers.arxiv_2506_03014`)**:
  - `Papers.arxiv_2506_03014.Defs`: canonical recalls and explicit states/Hamiltonians.
  - `Papers.arxiv_2506_03014.Convergence`: convergence guarantees, probability-1 convergence
    under `TauCeti.Probability.uniformSphereMeasure`, critical-slowing-down ODEs, Case-1
    amplitude-monotonicity counterexample and repairs, convergence rates, and combinatorial
    optimisation.
  - `Papers.arxiv_2506_03014.Complexity`: sound complexity-analysis ingredients (quantitative and
    asymptotic first-order Lie–Trotter product formula, hyperbolic Pauli exponential, Case-1
    Pauli-count counterexample and repairs, variance bounds, and exact product-state boundary
    case).
  - `Papers.arxiv_2506_03014.Obstruction`: Case-2 local-circuit compilation refutations and
    unconditional joint non-vacuity witness.
  - `Papers.arxiv_2506_03014`: root re-export module.

## Refuted Key Results

- **Fixed-order local-circuit compilation of Trotter steps and `Ω`-maximisation**
  (`imaginarytimeevolution.tex:113–115`, `arXiv:2506.03014`):
  Refuted under all standing and local hypotheses by
  `Papers.arxiv_2506_03014.local_unitary_ite_error_lower_bound`,
  `Papers.arxiv_2506_03014.not_local_unitary_ite_exact`,
  `Papers.arxiv_2506_03014.not_local_unitary_ite_quadratic_error`,
  `Papers.arxiv_2506_03014.bell_omega_maximized_at_identity`,
  `Papers.arxiv_2506_03014.not_local_circuit_convergence_bell`,
  `Papers.arxiv_2506_03014.local_circuit_convergence_prob_lt_one`, and
  `Papers.arxiv_2506_03014.not_two_local_ite_quadratic_error_from_uniform`, with joint
  non-vacuity of all standing and local hypotheses verified by
  `Papers.arxiv_2506_03014.standing_hypotheses_nonvacuous`.

Downstream results not formalized (depend on refuted local-circuit compilation in
`imaginarytimeevolution.tex:113–115`): Theorem 1 part 2 (`thm:main`,
`imaginarytimeevolution.tex:74`).

## Formalization Notes

1. **Fixed-order local-circuit compilation and Theorem 1 part 2
   (`imaginarytimeevolution.tex:74, 113–115`, `arXiv:2506.03014`)**:
   Lines 113–115 state that each Trotter step `exp (-δ a_i S_i) |ψ_{i,τ}⟩` for a `B`-local Pauli
   string `S_i` can be represented (up to normalisation) by a `B`-qubit parametric circuit
   `C_{i,τ}(θ)` of constant depth `5 · 2^{B-1} - 2`, or approximated to `O(δ²)` error by up to
   `4^B` Pauli-rotation gates via maximising `Ω(δ, θ) = Re ⟨ψ | exp (-δ a_i S_i) C(θ) | ψ⟩` and
   homotopy continuation. On entangled states, however, a unitary supported strictly on the `B`
   qubits of `S_i` preserves the reduced density matrix (and marginal probabilities) on the
   remaining `Q - B` qubits, whereas `exp (-δ a_i S_i)` changes those marginals at first order
   `Θ(δ)`. Specifically:
   - On the two-qubit Bell state `(|00⟩ + |11⟩) / √2` with `B = 1` and `S = Z₀`, every 1-qubit
     unitary on qubit `0` (even up to arbitrary global phase) has squared `ℓ²`-error at least
     `sinh² δ / cosh (2 δ)` (`local_unitary_ite_error_lower_bound`), preventing both exact
     representation (`not_local_unitary_ite_exact`) and `O(δ²)` error
     (`not_local_unitary_ite_quadratic_error`), while `Ω(δ, U)` is globally maximised at `U = I`
     for every `δ` (`bell_omega_maximized_at_identity`).
   - For the 1-local Hamiltonian `H = Z₀ + Z₁` (`Δ = 2`, unique ground state `|11⟩`), no circuit
     of 1-qubit gates raises the Bell-state ground fidelity above `1 / 2`
     (`not_local_circuit_convergence_bell`), and a positive-measure open ball around the Bell
     state on the unit sphere has all 1-qubit-circuit fidelities strictly below `3 / 4`
     (`local_circuit_convergence_prob_lt_one`).
   - Even for combinatorial optimisation (`B = 2`, `Q = 3`, `H = Z₀ Z₂ + Z₁ Z₂ + Z₀ + Z₁`)
     starting from the exact uniform superposition `|+⟩^{⊗ 3}`, at every `t > 0` no 2-qubit
     unitary on `{0, 1}` approximates the 2-local step `S = Z₀ Z₁` to `O(δ²)` error
     (`not_two_local_ite_quadratic_error_from_uniform`).
   - By contrast, on any unentangled product state `|φ⟩ ⊗ |η⟩`, a 1-qubit unitary on qubit `0`
     implements the normalised step with zero error (`exists_local_unitary_ite_on_product_state`).
   - Joint non-vacuity of all standing and local hypotheses on both `hamiltonianZ0Z1` (with
     `twoQubitBell`) and `hamiltonianThreeQubit` (with `uniformSuperposition 3`) is verified
     unconditionally by `Papers.arxiv_2506_03014.standing_hypotheses_nonvacuous`.
   Because Theorem 1 part 2 (`imaginarytimeevolution.tex:74`) relies directly on this compilation
   step, it is omitted rather than wrapped in a vacuous hypothesis.

2. **Monotonicity of excited-state amplitudes (`imaginarytimeevolution.tex:81, 97`,
   `arXiv:2506.03014`)**:
   Lines 81 and 97 state that every eigenbasis amplitude `|α_j(t)|` converges monotonically
   (decreasing for `j ≥ μ`). Since `d/dt |α_j(t)|² = 2 (E(t) - λ_j) |α_j(t)|²`
   (`hasDerivAt_norm_sq_iteCoeff`), intermediate excited states with `λ₀ < λ_j < E(0)` initially
   increase in modulus. We prove the concrete 2-qubit counterexample `H = diag(0, 1, 10, 10)`
   with `ψ₀ = (1/10)|00⟩ + (1/2)|01⟩ + √(74/100)|10⟩` (`not_excited_amplitude_monotone`, where
   `E(0) = 7.65 > 1` so `|α₁(t)|` strictly increases near `t = 0`), together with the sharp
   repaired statements: `|α_j(t)|` is globally monotone increasing for `j < μ`
   (`norm_iteCoeff_monotone_of_ground`), globally monotone decreasing when `λ_j` is maximal
   (`norm_iteCoeff_antitone_of_max_eigenvalue`), and monotone decreasing on `[t₀, ∞)` whenever
   `E(t₀) ≤ λ_j` (`norm_iteCoeff_antitoneOn_of_energy_le`). Note that `f(t)` and `E(t)` are
   monotone on all of `ℝ` (`iteFidelity_monotone`, `iteEnergy_antitone`), and the paper's
   convergence-rate and critical-slowing-down conclusions remain unaffected.

3. **Pauli-string cardinality bound (`imaginarytimeevolution.tex:111`, `arXiv:2506.03014`)**:
   Line 111 states that a `B`-bounded-order Hamiltonian on `Q` qubits contains at most
   `Q.choose B` Pauli strings `S_i`. For `Q = 2, B = 1`, there are `7` Pauli strings of weight
   `≤ 1` (and `6` non-identity ones), while `Nat.choose 2 1 = 2` (`not_pauli_count_le_choose`).
   We prove the exact count `∑_{k=0}^B 3^k * Q.choose k` (`card_pauliWeight_le`), the sharp
   bound `≤ 4^B * Q.choose B` matching line 115 for `B ≤ Q` (`card_boundedOrder_support_le`),
   and the unconditional polynomial bound `≤ (3 * Q + 1)^B` (`card_pauliWeight_le_poly`),
   preserving the paper's `O(Q^B)` asymptotic scaling.

## Fidelity Table

| Source Item | Source Location | Lean Declaration(s) | Module | Fidelity | Axioms | Notes |
|---|---|---|---|---|---|---|
| Theorem 1 part 1 (probability-1 convergence in `O(Q/Δ)` time) | `imaginarytimeevolution.tex:71–72` | `tendsto_iteState_ground_ae`, `iteFidelity_ge_of_linear_time`, `combinatorial_iteFidelity_ge_of_time_ge` | `Convergence` | Faithful | Standard Lean | Continuous-time ITE convergence |
| Theorem 1 part 2 (polynomial-depth local circuit compilation) | `imaginarytimeevolution.tex:74` | Omitted (depends on refuted L113–115) | `Obstruction` | Refuted / Omitted | Standard Lean | Case-2 omission; see Refuted Key Results |
| Eigenbasis amplitude formula & support preservation | `imaginarytimeevolution.tex:81` | `iteCoeff_eq`, `iteCoeff_ne_zero_iff` | `Convergence` | Faithful | Standard Lean | Closed-form `α_j(t)` and `α_j(t) ≠ 0 ↔ α_j(0) ≠ 0` |
| Eq. (1): convergence of `α_j(t)` and active-eigenspace limit | `imaginarytimeevolution.tex:82–89` | `tendsto_iteCoeff_ground`, `tendsto_iteCoeff_excited`, `tendsto_iteState_ground`, `tendsto_iteState_active` | `Convergence` | Faithful | Standard Lean | Ground and general active-eigenspace limits |
| Monotonicity of `|α_j(t)|` | `imaginarytimeevolution.tex:81, 97` | `not_excited_amplitude_monotone`, `norm_iteCoeff_monotone_of_ground`, `norm_iteCoeff_antitoneOn_of_energy_le`, `norm_iteCoeff_antitone_of_max_eigenvalue` | `Convergence` | Repaired (Case 1) | Standard Lean | Counterexample for intermediate excited states + sharp repairs |
| Probability-1 ground-eigenspace overlap | `imaginarytimeevolution.tex:91` | `uniformSphereMeasure_ground_overlap_eq_one`, `tendsto_iteState_ground_ae` | `Convergence` | Faithful | Standard Lean | Proved via Haar-to-sphere null set (no Sard megatheorem needed) |
| Eq. (2): spherical gradient-flow ODE, energy dissipation, critical points | `imaginarytimeevolution.tex:93–97` | `hasDerivAt_iteState`, `hasDerivAt_iteEnergy`, `iteEnergy_antitone`, `deriv_iteEnergy_eq_zero_iff`, `hasDerivAt_norm_sq_iteCoeff` | `Convergence` | Faithful | Standard Lean | Exact ODEs and eigenstate characterization |
| Exponential suppression & Eq. (3) state-distance bound | `imaginarytimeevolution.tex:99–103` | `iteCoeff_norm_sq_le_of_excited`, `iteState_dist_sq_eq`, `iteState_dist_sq_le_sharp`, `iteState_dist_sq_le_cube` | `Convergence` | Faithful (stronger) | Standard Lean | Proves Eq. (3) with `O(e^{-2tΔ}) = 0` |
| Fidelity lower bound & linear-in-`Q / Δ` threshold time | `imaginarytimeevolution.tex:105` | `iteFidelity_ge`, `iteFidelity_ge_of_time_ge`, `iteFidelity_ge_of_linear_time` | `Convergence` | Faithful | Standard Lean | Explicit `t ≥ 0` guard included |
| Combinatorial optimisation (diagonal Pauli-`Z`, Hadamard layer, multi-shot limit, `p(t)` & time bound) | `imaginarytimeevolution.tex:107` | `pauliZ_toMatrix_eq_diagonal`, `uniformSuperposition_eq_hadamardLayer`, `tendsto_multiShotSuccessProb`, `pauliZ_uniformSuperposition_groundOverlap`, `combinatorial_iteFidelity_ge`, `combinatorial_iteFidelity_ge_of_time_ge` | `Convergence` | Faithful | Standard Lean | Uses `Cslib.Quantum.eval_hadamardCodes_ket` |
| Pauli-string cardinality bound & Lie–Trotter expansion | `imaginarytimeevolution.tex:111` | `card_pauliWeight_le`, `card_boundedOrder_support_le`, `card_pauliWeight_le_poly`, `not_pauli_count_le_choose`, `tendsto_lieTrotterProd` | `Complexity` | Repaired (Case 1) / Faithful | Standard Lean | Repairs `Q.choose B` to `4^B * Q.choose B` / `(3Q+1)^B`; exact Lie–Trotter |
| Hyperbolic Pauli exponential & single-/multi-shot variance | `imaginarytimeevolution.tex:115` | `exp_neg_smul_pauliString`, `singleShotVariance_pauli_le_one`, `multiShot_std_le_inv_sqrt` | `Complexity` | Faithful | Standard Lean | Exact `cosh/sinh` identity and `S^{-1/2}` scaling |
| Fixed-order `B`-local unitary compilation, `O(δ²)` error, & `Ω`-maximisation | `imaginarytimeevolution.tex:113–115` | `exists_local_unitary_ite_on_product_state`, `local_unitary_ite_error_lower_bound`, `not_local_unitary_ite_exact`, `not_local_unitary_ite_quadratic_error`, `bell_omega_maximized_at_identity`, `not_local_circuit_convergence_bell`, `local_circuit_convergence_prob_lt_one`, `not_two_local_ite_quadratic_error_from_uniform` | `Complexity`, `Obstruction` | Refuted (Case 2) | Standard Lean | Positive product-state boundary + 7 refutation theorems |
| Joint non-vacuity of standing and local hypotheses | `imaginarytimeevolution.tex:79, 111` | `standing_hypotheses_nonvacuous` | `Obstruction` | Faithful | Standard Lean | Simultaneous witness on `hamiltonianZ0Z1` and `hamiltonianThreeQubit` |
