# Efficient Quantum Gibbs Sampling of Stabilizer Codes Using Hybrid Computation (`arXiv:2511.10839`)

## Source & Attribution

- **Title**: *Efficient quantum Gibbs sampling of stabilizer codes using hybrid computation*
- **Author(s)**: Ivan H. C. Shum, Angela Capel
- **Copyright**: Copyright © 2025 Ivan H. C. Shum, Angela Capel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.10839 (`arXiv:2511.10839`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of Ivan H. C. Shum and Angela Capel, *Efficient quantum Gibbs sampling of stabilizer codes using hybrid computation* (`arXiv:2511.10839`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace `Papers.arxiv_2511_10839`.

All quantum circuits are modeled with explicit 1- and 2-qubit unitary gates (`LocalGate`, `LayeredCircuit`) bridged directly to `Cslib.Quantum.Circuit` (`CslibFrontier`), strict disjoint-qubit circuit depth (`IsValidLayeredCircuit`), geometric lattice locality (`IsLocalLayeredCircuit`), and exact thermal Gibbs density matrices `gibbsDensity H β = exp(-β H) / Tr(exp(-β H))` defined via `Mathlib`'s Hermitian functional calculus (`cfc Real.exp`) and `Cslib.Quantum.IsDensityMatrix`.

For Section 5 (Theorem 3, periodic 1D Ising loop sampling), three intermediate constructions in `main.tex` are shown via compiling counterexample theorems not to yield the stated Gibbs states as written (see [Formalization Notes](#formalization-notes)); we formalize exact ancilla-free, postselection-free repairs that establish both Theorem 3 (logarithmic depth for every $n \ge 2$ and $\beta \in \mathbb{R}$) and Theorem 2 (torus-local $O(L)$-depth Gibbs sampling of the 2D toric code for every $L \ge 2$ and $\beta \in \mathbb{R}$).

## Main Results

Every compiled claim in `main.tex` is formalized in `Papers.arxiv_2511_10839`:

| Source claim (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Section 2 (`main.tex:96-117`): CNOT self-adjointness, Pauli conjugation, commuting CX layers, 3-CX `SWAP` | `cxGate_isHermitian`, `cxGate_mul_self`, `cx_conj_IX`, `cx_conj_XX`, `cx_conj_XI`, `cx_conj_ZI`, `cx_conj_ZZ`, `cx_conj_IZ`, `IsCommutingCXLayer.pairwise_commute`, `swap_eq_three_cx` | `PauliConjugation.lean` |
| Theorem 1 — Rotated Surface Code (`main.tex:61-63, 129-238`): $O(L)$-depth local decoupling to uncoupled magnetic field ($L \ge 1$) & exact Gibbs sampling ($\beta \in \mathbb{R}$) | `rsc_local_decoupling_to_magnetic_field`, `rsc_local_gibbs_sampling`, `rscEvenFullCircuit_conj_hamiltonian`, `rscEven_gibbs_sampling`, `rscOddFullCircuit_conj_hamiltonian`, `rscOneCircuit_conj_hamiltonian` | `RotatedSurfaceCodeOdd.lean`, `RotatedSurfaceCodeEvenChains.lean` |
| Section 3 (`main.tex:194-198`): local preparation of rotated surface code logical $\lvert 0_L \rangle$ (even $L = 2m$) | `rscEvenZeroLogical_props` | `RotatedSurfaceCodeEven.lean` |
| Theorem 1 — 2D Toric Code (`main.tex:61-63, 117-120, 240-291`): $O(L)$-depth torus-local decoupling to two parity-check Hamiltonians & unitary equivalence to two $L^2$-qubit Ising loops ($L \ge 2$) | `toricWCircuit_conj_hamiltonian`, `toric_equiv_two_isingLoops` | `ToricCodeDecoupling.lean`, `ToricCodeGibbs.lean` |
| Section 4 (`main.tex:268-274`): torus-local preparation of toric code logical $\lvert 00_L \rangle$ ($L \ge 2$) | `toricZeroLogical_props` | `ToricCodeGibbs.lean` |
| Theorem 2 (`main.tex:69-71, 375-393`): torus-local $O(L)$-depth hybrid Gibbs sampling of the $L \times L$ 2D toric code ($L \ge 2$, $\beta \in \mathbb{R}$) | `toric_code_local_gibbs_sampling`, `gridParitySplitCircuit_apply_zeroState` | `ToricCodeGibbs.lean`, `GridParitySampler.lean` |
| Theorem 3 (`main.tex:75-77, 294-366`): $O(\log n)$-depth non-local hybrid Gibbs sampling of the $n$-qubit periodic 1D Ising loop ($n \ge 2$, $\beta \in \mathbb{R}$) | `ising_loop_log_depth_gibbs_sampling`, `blellochSuffixXor_conj_parityCheckHamFin`, `chainJoin_conj` | `ParitySampler.lean`, `BlellochSuffixXor.lean`, `Section5Notes.lean` |
| Appendix A (`main.tex:406-436`): exact Gibbs sampling of $H_1$ and unitary equivalences among $H_1, H_2, H_3, H_4, H_0$ | `gibbsSampleState_uniformMagneticField`, `seqXor_conj_isingChainOneEnd`, `seqXor_conj_isingLoop`, `fanOut_conj_isingChainBothEnds`, `fanOut_gibbs_isingChainBothEnds_eq_isingLoop` | `IsingModels.lean`, `Section5Notes.lean` |
| Concrete non-degenerate witnesses | `witness_rsc_L1`..`witness_rsc_L4`, `witness_rscEvenZeroLogical_L2`, `witness_toric_L2`, `witness_toric_L3`, `witness_isingLoop_n2`..`witness_isingLoop_n4`, `witness_section5_notes`, `witness_section2_and_appendixA` | `Witnesses.lean` |

Conventions reconciled cleanly with `main.tex`:
- In `main.tex:117-119`, the prose says "2 decoupled Ising loops of length $L$" while the displayed Hamiltonian immediately below sums over $L^2$ qubits per loop; `toric_equiv_two_isingLoops` formalizes the exact displayed formula with two disjoint $L^2$-qubit Ising loops.
- In `main.tex:420`, $H_3$ omits the leading minus sign on $\sum_{i=1}^{n-1} Z_i Z_{i+1}$ that is used in `main.tex:119, 436`; `isingLoop n` carries the ferromagnetic minus sign on all $n$ bonds.
- In `main.tex:436`, the prose mentions reaching $H_4$ from $H_0$ via $\prod_{i=1}^{n-1} CX(n, i)$; we prove the exact unitary conjugations `fanOut_conj_isingChainBothEnds` ($H_0 \mapsto H_3$) and `seqXor_conj_isingLoop` ($H_3 \mapsto H_4$).

## Formalization Notes

During formalization of Section 5 of `arXiv:2511.10839` (`main.tex`), three intermediate steps in the construction of the periodic 1D Ising loop sampler do not hold verbatim as written. Each is documented below with a compiling counterexample theorem proved under standard Lean axioms and a verified repair that establishes Theorem 3 (and its 2D local counterpart Theorem 2) in full generality for all $n \ge 2$ and $\beta \in \mathbb{R}$.

1. **Single-qubit extension from $\rho_n(\beta) \otimes \lvert +1\rangle\langle +1\rvert$ to $\rho_{n+1}(\beta)$ (`main.tex:308-320, 346, 356`):**
   Section 5 proposes extending the $n$-qubit parity-check Gibbs state $\rho_n(\beta) \propto \exp(\beta \sum_{i=1}^n Z_i + \beta \prod_{i=1}^n Z_i)$ to $\rho_{n+1}(\beta)$ by applying a parity-controlled rotation on qubit $n+1$ alone without modifying the first $n$ qubits. However, the conditional probability ratio `parityCheck_conditional_ratio` ($\exp(2\beta(1 + \pi(x)))$) yields different normalizing sums for even-parity versus odd-parity prefixes $x$, so the marginal of $\rho_{n+1}(\beta)$ on its first $n$ qubits does not equal $\rho_n(\beta)$.
   - **Disproof (`Section5Notes.lean`):** `Papers.arxiv_2511_10839.classical_extension_marginal_ne` proves that for every $n \ge 1$ and every $\beta \ne 0$, there exists $x \in \{0,1\}^n$ such that `marginalLastDiag n (fullParityCheckGibbs (n + 1) β) x ≠ fullParityCheckGibbs n β x x`.
   - **Related rotation-amplitude discrepancy (`main.tex:313-315`):** `Papers.arxiv_2511_10839.rotation_ratio_ne` proves that for every $\beta \ne 0$, the displayed amplitudes $e^{\pm \beta / 2} / \sqrt{e^\beta + e^{-\beta}}$ have squared-amplitude ratio $e^{2\beta} \ne e^{4\beta}$, whereas `main.tex:310` requires $e^{4\beta}$ for $\pi(x) = +1$.

2. **Pure-state ancilla reset before fan-out (`main.tex:366`):**
   The closing step of Section 5 states that resetting the last qubit to the pure state $\lvert +1\rangle\langle +1\rvert$ and applying the fan-out layer $\prod_{i=1}^{n-1} CX(n, i)$ prepares the Gibbs state of the $n$-qubit Ising loop $H_3$. Because the fan-out layer leaves the control qubit $n$ invariant in the computational basis, any input supported on qubit $n$ being in $\lvert +1\rangle$ produces an output with zero probability on every configuration whose $n$-th bit is $\lvert -1\rangle$, whereas every diagonal entry of `gibbsDensity (isingLoop n) β` is strictly positive.
   - **Disproof (`Section5Notes.lean`):** `Papers.arxiv_2511_10839.ising_loop_pure_ancilla_ne_gibbs` proves that for every $n \ge 2$, every $\beta \in \mathbb{R}$, and every $(n-1)$-qubit matrix $\rho_0$, conjugating $\rho_0 \otimes \lvert +1\rangle\langle +1\rvert$ by `cxLayerMatrix (fanOutLayer n)` is never equal to `gibbsDensity (isingLoop n) β`.
   - **Exact repair (`Section5Notes.lean`):** Replacing $\lvert +1\rangle\langle +1\rvert$ with the maximally mixed state $I_2 / 2$ on qubit $n$ (i.e., starting from `gibbsDensity (isingChainBothEnds n) β`) yields the exact Ising-loop Gibbs state, proved in `Papers.arxiv_2511_10839.fanOut_gibbs_isingChainBothEnds_eq_isingLoop`.

3. **Repaired logarithmic-depth Theorem 3 & local Theorem 2 (`ParitySampler.lean`, `BlellochSuffixXor.lean`, `GridParitySampler.lean`, `ToricCodeGibbs.lean`):**
   Rather than extending $\rho_n$ to $\rho_{n+1}$ or conditioning on an ancilla measurement, we prepare the exact even-parity coherent thermal amplitude state directly via a balanced binary-tree parity-splitting circuit (`balancedParitySplitCircuit`, depth $\le 2 \lceil \log_2 n \rceil$) followed by a single Hadamard on the free qubit `n - 1` (`isingLoopPreCircuit`, depth $\le 2 \lceil \log_2 n \rceil + 1$). Simultaneous measurement of all $n$ qubits yields the exact parity-check Gibbs distribution `parityCheckHamFin n` with zero ancillas and zero postselection, and a depth-$\le 2 \lceil \log_2 n \rceil$ Blelloch suffix-XOR circuit (`blellochSuffixXor`) maps `parityCheckHamFin n` unitarily to `isingLoop n`, proving `Papers.arxiv_2511_10839.ising_loop_log_depth_gibbs_sampling` for all $n \ge 2$ and $\beta \in \mathbb{R}$. Replacing the binary tree by a 2D row/column Manhattan-local parity-splitting tree (`gridParitySplitCircuit`, depth $\le 4L - 4$) yields Theorem 2 (`Papers.arxiv_2511_10839.toric_code_local_gibbs_sampling`) with $O(L)$ torus-local depth and simultaneous measurement of all $2L^2$ qubits.

## Upstream Reuse

- **`CslibFrontier` (`Cslib.Quantum`, `Cslib.BitString`)**: `CslibFrontier.Computability.Circuit.Quantum.Basic` (`Gate`, `PlacedGate`, `Gate.cnot`, `Gate.hadamard`, `Gate.not`, `unitaryEquiv`), `CslibFrontier.Computability.Circuit.Quantum.GateMatrix` (`PlacedGate.toMatrix`, `PlacedGate.toUnitary`), `CslibFrontier.Foundations.Quantum.DensityMatrix` (`IsDensityMatrix`), `CslibFrontier.Foundations.Quantum.Measurement.Classical`, and `CslibFrontier.Foundations.Quantum.PauliTwirl` (`pauliXPow`, `pauliZPow`, `signVal`).
- **`Mathlib`**: `Mathlib.Analysis.Matrix.HermitianFunctionalCalculus` (`cfc` for matrix exponentials of Hermitian Hamiltonians), `Matrix`, `unitaryGroup`, `Finset`, `Real.exp`, `Real.arctan`, `Nat.clog`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Pauli operators, `ryGate`/`ctrlRYGate`, `LocalGate`/`LayeredCircuit`, `Cslib.Quantum.Circuit` bridge, `gibbsDensity`, `measureAll`, `gibbsSampleState` |
| `PauliConjugation.lean` | Section 2 CNOT conjugation rules, commuting `CX` layers, 3-`CX` `SWAP`, Hadamard-layer conjugation |
| `IsingModels.lean` | Uniform magnetic field, parity-check Hamiltonian, `ryMagneticFieldLayer`, Appendix A Ising models $H_1, H_2, H_3, H_4, H_0$ and equivalences |
| `BlellochSuffixXor.lean` | Logarithmic-depth (`≤ 2 * Nat.clog 2 n`) Blelloch suffix-XOR circuit mapping `parityCheckHamFin n` to `isingLoop n` |
| `ParitySampler.lean` | Balanced binary-tree parity-splitting circuit and Repaired Theorem 3 (`ising_loop_log_depth_gibbs_sampling`) |
| `Section5Notes.lean` | `chainJoin_conj`, `parityCheck_conditional_ratio`, Section 5 disproofs (`classical_extension_marginal_ne`, `rotation_ratio_ne`, `ising_loop_pure_ancilla_ne_gibbs`), and fan-out repair |
| `GridParitySampler.lean` | 2D grid Manhattan-local parity-splitting circuit (`gridParitySplitCircuit`, depth `≤ 4 * L - 4`) |
| `CommutingCXTools.lean` | Commuting `CX` layer decomposition, `IsLocalLayeredCircuit` helpers, and parallel circuit zipping (`zipLayers`) |
| `EmbedMatrix.lean` | Register embeddings (`LayeredCircuit.embed`, `embedMatrix`) and matrix-level homomorphism lemmas |
| `RotatedSurfaceCode.lean` | Rotated surface code lattice `RscQubit L`, Manhattan distance `rscDist`, bulk/boundary stabilizers, `rscHamiltonian L`, stabilizer commutativity |
| `RotatedSurfaceCodeEven.lean` | Even `L = 2m` decoupling `CX` layers, stabilizer action, and logical `|0_L⟩` preparation (`rscEvenZeroLogical_props`) |
| `RotatedSurfaceCodeEvenChains.lean` | Even `L = 2m` chain-reduction circuit, full decoupling to uniform magnetic field, and exact Gibbs sampling |
| `RotatedSurfaceCodeOddSetup.lean` | Odd `L = 2m + 1` Stages 1–2 bottom/left edge decoupling reducing to shifted even `2m × 2m` sublattice |
| `RotatedSurfaceCodeOdd.lean` | `L = 1` base case, odd `L = 2m + 1` Stages 3–4 cleanup, unified Theorem 1 (`rsc_local_decoupling_to_magnetic_field`), and `rsc_local_gibbs_sampling` |
| `ToricCode.lean` | 2D toric code `ToricQubit L`, cyclic torus distance `toricDist`, vertex/plaquette stabilizers, `toricHamiltonian L`, edge partition |
| `ToricCodeDecoupling.lean` | Torus-local primal/dual decoupling circuit `toricWCircuit L` and Theorem 1 for the 2D toric code (`toricWCircuit_conj_hamiltonian`) |
| `ToricCodeGibbs.lean` | Logical `|00_L⟩` preparation (`toricZeroLogical_props`), two-Ising-loop equivalence (`toric_equiv_two_isingLoops`), and Theorem 2 (`toric_code_local_gibbs_sampling`) |
| `Witnesses.lean` | Concrete non-degenerate witnesses for all headline theorems and Section 5 disproofs/repairs |
