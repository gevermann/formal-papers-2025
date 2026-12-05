# Recursive Clifford Noise Reduction (`arXiv:2511.22624`)

Lean 4 (`v4.36.0`) formalization of Aharon Brodutch, Gregory Baimetov, Edwin Tham, and Nicolas
Delfosse, *Recursive Clifford noise reduction* (`arXiv:2511.22624`).

All compiled definitions, algorithms, lemmas, propositions, and Theorem 1 are formalized in
`namespace Papers.arxiv_2511_22624` and proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero custom axioms, and zero
`megatheorem` dependencies.

## Source & Attribution

- **Title**: *Recursive Clifford noise reduction*
- **Author(s)**: Aharon Brodutch, Gregory Baimetov, Edwin Tham, Nicolas Delfosse
- **Copyright**: Copyright © 2025 Aharon Brodutch, Gregory Baimetov, Edwin Tham, Nicolas Delfosse (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.22624 (`arXiv:2511.22624`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2511_22624.lean`: package umbrella re-exporting all six submodules.
- `Papers/arxiv_2511_22624/StabilizerChecks.lean`: `n`-qubit Clifford unitaries and circuits on
  `Cslib.Quantum.Circuit`, stabilizer groups via `PaperLib.InformationTheory.Coding.StabilizerCode`,
  uniform check sampling on `Cslib.Probability.PMF`, Lemma 1 (`lemma:checks`), and a 2-qubit
  Bell-pair witness.
- `Papers/arxiv_2511_22624/NoiseAndCliNR1.lean`: circuit-level noise functions `g_p(x)`,
  implementation constants `(A_P, A_V, B_V, A_I)`, `n`-Bell-pair stabilizer resource states,
  exact geometric-series repeat-until-success `CliNR_{1, r}` execution model, and Lemma 2
  (`lemma:clinr1`).
- `Papers/arxiv_2511_22624/CliNRTree.lean`: depth-indexed recursive `CliNR` trees, Algorithm 1
  circuit partitioning and qubit trace, Proposition 1 (`lemma:qubit_overhead`), Lemmas 3–4
  (`lemma:clinrtlogical`, `lemma:clinrtoverhead`), exact level-sum affine gate bounds, and
  counterexamples to two literal formula typos in Lemma 3.
- `Papers/arxiv_2511_22624/UniformlyBounded.lean`: Definition 1 (`R(p, n)`, `paperT`, and
  repaired `repairedT`), Algorithm 2 (`algo:bounded`), repaired Proposition 2, repaired Lemma 5
  (`lemma:logicalbounded`), Lemma 6 (`lemma:gateoverheadbound`), small-`m p` `4^D` gate-overhead
  tightening, and compiling counterexamples for the literal bounds in Proposition 2, Lemma 5, and
  Theorem 1's intermediate inequality.
- `Papers/arxiv_2511_22624/MainTheorem.lean`: Theorem 1 (`theorem:main`) in both the recursive
  regime (`s p > 1`, unconditional on `s / n`) and the full regime (`s p > 1` and `s p ≤ 1`),
  tiny-circuit counterexample (`thm1_tiny_circuit_gateOverhead_counterexample`), and a
  non-degenerate quadratic-size Clifford family witness (`n_k = (k + 1)^2`, `s_k = (k + 1)^4`,
  `p_k = (k + 1)^{-3}`, `D_k → ∞`).
- `Papers/arxiv_2511_22624/MarkovModel.lean`: Appendix B.1 (`sec:estimates`) column-stochastic
  Markov transition matrices `T(k)` and `W`, probability conservation, restart identities, and a
  2-check numerical witness.

## Paper-to-Lean Result Map

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2511_22624` |
| :--- | :--- |
| §2.1 Clifford circuits (`main.tex:108-120`) | `IsCliffordUnitary`, `IsCliffordCircuit`, `isCliffordUnitary_hadamard`, `isCliffordUnitary_pauli` |
| §2.2–2.3 `CliNR` tree & Algorithm 1 (`main.tex:157-244`) | `OrderedTree`, `OrderedTree.IsValid`, `subcircuitsAtHeight`, `subcircuitsAtHeight_flatten_eq`, `algorithm1Qubits` |
| Proposition 1 (`lemma:qubit_overhead`, `main.tex:259-263`) | `proposition_qubit_overhead`, `qubitOverhead_eq`, `tendsto_qubitOverhead` |
| Theorem 1 (`theorem:main`, `main.tex:305-324`) | `theorem_main_large_circuits`, `theorem_main`, `theorem_main_witness` |
| Lemma 1 (`lemma:checks`, `main.tex:354-361`) | `prob_commute_random_stabilizers`, `pmf_commute_random_stabilizers`, `lemma_checks_stabilizerCode` |
| Lemma 2 (`lemma:clinr1`, `main.tex:366-416`) | `lemma_clinr1_error`, `lemma_clinr1_expectedGates`, `lemma_clinr1_gateOverhead`, `lemma_clinr1_qubits` |
| Lemma 3 (`lemma:clinrtlogical`, `main.tex:419-454`) | `lemma_clinrt_logical`, `treeExecution_bounds_from_bottom` |
| Lemma 4 (`lemma:clinrtoverhead`, `main.tex:456-478`) | `lemma_clinrt_gateOverhead`, `treeExecution_affine_gates_le` |
| Definition 1 & Algorithm 2 (`def:bounded`, `algo:bounded`, `main.tex:498-572`) | `paramR`, `paperT`, `repairedT`, `leafCount`, `buildUniformTree`, `uniformlyBoundedTree` |
| Proposition 2 (`main.tex:578-597`) | `proposition2_uniformTree_properties` |
| Lemma 5 (`lemma:logicalbounded`, `main.tex:600-627`) | `uniformlyBounded_pBar_le_two_thirds`, `lemma_logical_bounded`, `lemma_logical_bounded_closedForm` |
| Lemma 6 (`lemma:gateoverheadbound`, `main.tex:633-653`) | `lemma_gate_overhead_bounded`, `lemma_gate_overhead_small_mp` |
| Appendix B.1 Markov model (`sec:estimates`, `main.tex:800-828`) | `rspInitVec`, `rsvTransitionMatrix`, `rsiTransitionMatrix`, `propagateCliNR1Markov`, `propagateCliNR1Markov_sum`, `markov_accepted_prob_eq`, `sum_markovExpectedRestartsAt` |

## Upstream Reuse

- **PaperLib**: `PaperLib.InformationTheory.Coding.StabilizerCode.Basic` (`PauliOp`,
  `StabilizerCode`, `StabilizerCode.ofIsotropicSubspace`, symplectic commutation).
- **Cslib**: `Cslib.Probability.PMF` (`PMF.uniformOfFintype`).
- **CslibFrontier**: `CslibFrontier.Computability.Circuit.Quantum.Basic` (`Cslib.Quantum.Circuit`,
  `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Gate.hadamard`).
- **Mathlib**: `Mathlib.Analysis.SpecificLimits.Normed` (geometric series expectation),
  `Mathlib.Analysis.SpecialFunctions.Log.Base` (`Real.logb`),
  `Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics` (`tendsto_log_div_rpow_nhdsGT_zero`),
  `Mathlib.Algebra.Order.Ring.Pow` (Bernoulli's inequality), and `Mathlib.Data.Matrix.Mul`.

## Formalization Notes

During formalization of `arXiv:2511.22624`, several literal formula and edge-case discrepancies
were identified in intermediate statements and proofs of `main.tex`.
All of them are repairable without changing the main asymptotic theorem (Theorem 1), and each note
below is backed by a compiling counterexample theorem under standard Lean axioms together with its
sharp formal repair.

1. **Lemma 3 (`lemma:clinrtlogical`, `main.tex:419-454`, `arXiv:2511.22624`)**:
   - In `eq:pbd` (`main.tex:438`), the base-case leaf error bound is written as
     $\bar{p}_{bD} = (1 - p)^{\bar{s}_D}$ rather than $g_p(\bar{s}_D) = 1 - (1 - p)^{\bar{s}_D}$.
     At $p = 9/10$ and $\bar{s}_D = 1$, $(1 - p)^1 = 1/10 < 9/10 = g_p(1)$, violating the claimed
     upper bound; witnessed by `Papers.arxiv_2511_22624.lemma3_literal_pbd_counterexample`.
   - In `eq:pbl` (`main.tex:431-434`), the RSP no-error factor is written as $(1 - p)^{A_P}$
     instead of $(1 - p)^{A_P n}$ (omitting the qubit factor $n$), and the recursion index is
     written $\ell \le D$ rather than $\ell < D$. At $c = \langle 1, 0, 0, 0 \rangle$, $n = 2$,
     $r = 0$, $p = 1/10$, $q = 0$, the literal formula evaluates to $10/81 < 19/81$ (the true
     `clinr1ErrorBound`); witnessed by `Papers.arxiv_2511_22624.lemma3_literal_pbl_counterexample`.
   - **Repair**: `pBarFromBottom` and `lemma_clinrt_logical` use $g_p(\bar{s}_D)$ at the leaf
     level, $(1 - p)^{A_P n}$ at internal levels $\ell < D$, and the positivity condition
     $\bar{p}_{b\ell} < 1$ so all denominators remain strictly positive.

2. **Proposition 2, bullet 1 (`main.tex:585`, `arXiv:2511.22624`)**:
   - Bullet 1 states that for $s > 1/p$, Algorithm 2 produces leaf sizes satisfying
     $\frac{1}{2p} \le s_{D, j} \le \frac{2}{3p}$. Because $t' = \lceil 3sp / 2 \rceil$ is rounded
     up to an integer and $s$ is distributed as $\lfloor s / t' \rfloor$ and
     $\lfloor s / t' \rfloor + 1$, both literal inequalities can fail:
     - *Upper bound*: at $p = 10^{-3}, s = 1333$, Algorithm 2 chooses $t' = 2$ and assigns
       $s_{D, 0} = 667 > 2000/3 = 2/(3p)$ (`Papers.arxiv_2511_22624.prop2_upper_bound_counterexample`).
     - *Lower bound*: at $p = 10^{-3}, s = 1334$, Algorithm 2 chooses $t' = 3$ and assigns leaf
       sizes $445$ and $444$, all below $500 = 1/(2p)$ (`Papers.arxiv_2511_22624.prop2_lower_bound_counterexample`).
   - **Repair**: `proposition2_uniformTree_properties` proves the sharp bounds
     $\lfloor 4/(9p) \rfloor \le s_{D, j} \le 2/(3p) + 1$ for every $s > 1/p$, and proves that
     whenever $p \le 1/11$ the key downstream leaf-error inequality $g_p(s_{D, j}) \le 2/3$ still
     holds unconditionally (`gp_le_two_thirds_of_le_two_thirds_div_add_one`).

3. **Definition 1 & Lemma 5 (`eq:T`, `lemma:logicalbounded`, `main.tex:504, 600-627`, `arXiv:2511.22624`)**:
   - *(a) $T(p, n) = 0$ under the stated hypothesis*: at $c = \langle 1, 1, 1, 1 \rangle$, $n = 10$,
     $p = 1/200$, we have $R = 3$ and $A_P n + 2 R (A_V n + B_V) + A_I n = 86 < 100 = 1/(2p)$, yet
     `paperT c p n = 0`, so Algorithm 2 cannot group layers for $D \ge 2$
     (`Papers.arxiv_2511_22624.lemma5_paperT_eq_zero_counterexample`).
   - *(b) Factor $9$ vs. $18$ in `eq:T`*: the derivation at `main.tex:622-624` bounds
     $(1 - p)^m (1 - \bar{p}_{b\ell})$ as if $(1 - p)^m$ contributed $1$ instead of $> 1/2$
     (omitting a factor of $2$ in the RSV/RSP fraction). At $c = \langle 450, 1, 0, 0 \rangle$,
     $n = 1$, $p = 10^{-3}$, Lemma 5's hypothesis holds ($468 < 500$) and `paperT = 55`, yet the
     downward recursion `pBarFromBottom` violates the claimed invariant $\bar{p}_{b\ell} \le 2/3$
     by height 2 (`Papers.arxiv_2511_22624.lemma5_paperT_invariant_counterexample`).
   - *(c) Dropped ceiling on $t_1$ (`main.tex:626`)*: dropping the ceiling $+1$ in
     $t_1 = \lceil 3sp / (2 T^{D-1}) \rceil$ produces a literal bound that decays exponentially
     with $D$ below the unavoidable final-RSI error $g_p(A_I n)$ noted at `main.tex:326`. At
     $c = \langle 1, 1, 1, 1 \rangle$, $n = 1$, $p = 10^{-3}$, $s = 2000$, $D = 3$, the literal RHS
     is strictly less than $g_p(A_I n) = 10^{-3}$
     (`Papers.arxiv_2511_22624.lemma5_dropped_ceiling_counterexample`).
   - **Repair**: `repairedT` replaces factor $9$ by $18$ (giving $\beta(c, n) = (18(4 A_V n + 2 B_V) + 3 A_I n)/2$),
     retaining the invariant $\bar{p}_{b\ell} \le 2/3$ (`uniformlyBounded_pBar_le_two_thirds`),
     and `lemma_logical_bounded` / `lemma_logical_bounded_closedForm` retain both the ceiling term
     $+(2/3)\beta p$ and the exact floor $T^* \ge 1/(2\beta p)$ when $\beta p \le 1/2$, which
     still vanishes as $n p \to 0$ at Theorem 1's depth $D = \max\{1, \lceil \log_2(sp) + 1 \rceil\}$.

4. **Lemma 6 (`lemma:gateoverheadbound`, `main.tex:633-653`, `arXiv:2511.22624`)**:
   - The proof sketch in `main.tex:646-651` relies on $s_{D, j} \ge 1/(2p)$ (which can fail per
     Note 2) and drops ceilings on $t_1$. Nevertheless, the statement $\omega_G \le 2 \cdot 12^D$
     itself holds for the repaired uniformly bounded tree: `lemma_gate_overhead_bounded` proves the
     stronger bound $\omega_G \le \frac{47}{20} \cdot 6^D \le 2 \cdot 12^D$ directly via the exact
     level-sum affine gate formula (`treeExecution_affine_gates_le`).

5. **Theorem 1 (`theorem:main`, `main.tex:305-324`, `arXiv:2511.22624`)**:
   - *Intermediate inequality (`main.tex:322`)*: the proof invokes
     $2 \cdot 12^D < 24 \lceil (sp)^4 \rceil$, which fails for small $sp > 1$ (for example,
     at $sp = 3/2$, $D = 2$, $2 \cdot 12^2 = 288 > 144 = 24 \lceil (3/2)^4 \rceil$; witnessed by
     `Papers.arxiv_2511_22624.thm1_intermediate_bound_counterexample`). However, Theorem 1's
     actual claim $\omega_G \le 24 \lceil (sp)^4 \rceil$ holds for every $sp > 1$ as $np \to 0$:
     `lemma_gate_overhead_small_mp` tightens the gate overhead to $\omega_G \le 4^D$ once
     $m p \le 1/10$ and $A_I n p \le 1/10$, and `four_pow_mainDepth_le` proves
     $4^D \le 24 \lceil (sp)^4 \rceil$ for all $sp > 1$.
   - *Tiny-circuit sub-regime ($s p \le 1$)*: when $s p \le 1$ ($D = 1$) and $(A_P + A_I) n > 23 s$
     (for example, $c = \langle 2, 2, 4, 5 \rangle$, $n = 10$, $s = 1$, $p = 10^{-6}$), even the
     noiseless Bell-pair preparation and injection cost $(A_P n + s + A_I n) / s = 71$ exceeds
     $24 = 24 \lceil (sp)^4 \rceil$ for every check count $r \in \mathbb{N}$
     (`Papers.arxiv_2511_22624.thm1_tiny_circuit_gateOverhead_counterexample`). For $sp > 1$,
     `theorem_main_large_circuits` requires no size-to-qubit ratio assumption; for the full regime
     including $s p \le \sqrt{n p}$, `theorem_main` adds the sharp linear guard
     $\sqrt{n p} < s p \lor (A_P + A_I) n \le 20 s$.
