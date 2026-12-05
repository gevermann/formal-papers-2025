# Quantum Advantage from Sampling Shallow Circuits: Beyond Hardness of Marginals (`arXiv:2510.07808`)

Lean 4 (`v4.36.0`) formalization of Daniel Grier, Daniel M. Kane, Jackson Morris, Anthony Ostuni,
and Kewen Wu, *"Quantum Advantage from Sampling Shallow Circuits: Beyond Hardness of Marginals"*
(`arXiv:2510.07808`).

All definitions, intermediate lemmas, upper bounds, lower bounds, reductions, direct-product
amplification, and main quantum sampling advantage theorems are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`namespace Papers.arxiv_2510_07808`, exported through
[`Papers/arxiv_2510_07808.lean`](Papers/arxiv_2510_07808/).

## Source & Attribution

- **Title**: *Quantum Advantage from Sampling Shallow Circuits: Beyond Hardness of Marginals*
- **Author(s)**: Daniel Grier, Daniel M. Kane, Jackson Morris, Anthony Ostuni, Kewen Wu
- **Copyright**: Copyright © 2025 Daniel Grier, Daniel M. Kane, Jackson Morris, Anthony Ostuni, Kewen Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.07808 (`arXiv:2510.07808`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- [`Defs.lean`](Papers/arxiv_2510_07808/Defs.lean): tower function `tow`, distributions `dHost` (`def:dhost`), `dHard` and
  `dHardStar` (`def:dhard`), parity halving relations `ParityHalvingRel` (`def:PHP`) and
  `RelaxedParityHalvingRel` (`def:RPHP`), `d`-locality (`IsLocal`, `IsLocalDist`,
  `IsUnbiasedLocalDist`), bipartite dependency graphs (`BipartiteDepGraph`), `NC0Family`
  (`def:nc0` on `Cslib.Circuits.Circuit`), and layered `QNC⁰` / `FH_2` / 2D-grid-local quantum
  circuits (`LayeredQuantumCircuit`, `QNC0Family` on `Cslib.Quantum.Circuit`).
- [`ProbabilityTools.lean`](Papers/arxiv_2510_07808/ProbabilityTools.lean): real and complex expectations, multiplicative
  Chernoff lower tail (`chernoff_lower_tail`), total variation distance characterizations,
  heterogeneous product lower bound (`tvDist_product_lower_bound`, `lem:tvdist_after_product`),
  mixture-conditioning lower bound (`tvDist_mixture_of_tv_or_expect`), and conditioning stability
  (`tvDist_filter_le`, `tvDist_map_filter_le`, `lem:tvdist_after_conditioning`).
- [`GraphElimination.lean`](Papers/arxiv_2510_07808/GraphElimination.lean): bipartite graph elimination for non-connected
  vertices (`exists_nonConnected_vertices`, `lem:non-adj_vtx`) and non-connected neighborhoods
  (`exists_nonConnected_neighborhoods`, `lem:non-adj_nbhd`), plus `NC⁰` locality bounds
  (`circuit_eval_isLocal`, `nc0Family_eval_isLocal`).
- [`QuantumCircuitTools.lean`](Papers/arxiv_2510_07808/QuantumCircuitTools.lean): placed gate primitives (`H`, `CS`,
  `CNOT`, `Tof`), Toffoli-to-CNOT simulation (`toffoli_simulates_cnot`), `PHP` quantum circuit
  correctness (`php_circuit_solves_php`), tree edge-coloring
  (`exists_edgeColoring_of_isAcyclic`), tree edge-XOR fibers (`tree_edgeXor_fiber`),
  non-embeddability of complete binary trees in bounded-radius 2D grids
  (`completeBinaryTree_no_bounded_grid_embedding`), and parallel circuit matrix factorization
  (`layered_parallel_matrix_eq`).
- [`QuantumHostCircuit.lean`](Papers/arxiv_2510_07808/QuantumHostCircuit.lean): depth-`(2Δ + 1)` `FH_2` quantum circuit
  over `{H, CS, CNOT, Tof}` sampling `dHost T` exactly (`prop_qnc0`, `prop:qnc0`).
- [`QuantumUpperBound.lean`](Papers/arxiv_2510_07808/QuantumUpperBound.lean): degree-`3` comb tree `combTree L` with
  explicit 2D integer-grid embedding (`combGridPos_gridLocal`,
  `combTree_hostCircuit_isGridLocal2D`) and parallel `k`-copy + `r`-padding depth-`7` circuits
  (`parallelPadCircuit_spec`).
- [`ClassicalLowerBoundTools.lean`](Papers/arxiv_2510_07808/ClassicalLowerBoundTools.lean): structural decomposition
  (`lem_nc0_structure_sharp`, `lem_nc0_structure`, `lem:nc0_structure`), Type-1 lower bound
  (`lem_nc0_type1`, `lem:nc0_type-1`), potential expectation (`clm_dhard_potential`,
  `clm:dhard_potential`), resampling anti-concentration (`lem_nc0_resample`, `lem:nc0_resample`),
  and modulo-4 phase decay (`clm_nc0_single_decay`, `clm:nc0_single_decay`).
- [`ClassicalLowerBound.lean`](Papers/arxiv_2510_07808/ClassicalLowerBound.lean): conditional parity bias second moment
  (`clm_nc0_type2_q_sq`, `clm:lem:nc0_type-2_1`), Type-2 potential decay (`lem_nc0_type2`,
  `lem_nc0_type2_of_large_m`, `lem_nc0_type2_counterexample`, `lem:nc0_type-2`), and the weak
  `NC⁰` lower bound (`thm_nc0_sharp`, `thm_nc0`, `thm:nc0`).
- [`ClassicalUpperBound.lean`](Papers/arxiv_2510_07808/ClassicalUpperBound.lean): `6`-local unbiased classical upper
  bounds for `dHard` (`prop_nc0_upper`, `prop:nc0_upper`) and `dHardStar` (`prop_nc0_upper2`,
  `prop:nc0_upper2`).
- [`HostToHardReduction.lean`](Papers/arxiv_2510_07808/HostToHardReduction.lean): constant-locality reduction from
  `dHost T` to `dHard` (`lem_reduction_strong`, `lem_reduction`, `lem:reduction`) and iterated
  classical hardness (`cor_nc_iterated`, `cor:nc_iterated`, proved verbatim with threshold
  $\mathrm{tow}(30(d + 5))$ via $(2d + 2)$-local composition and `thm_nc0_sharp` since
  $7(2d + 2) + 12 = 14d + 26 \le 30(d + 5)$).
- [`MainTheorem.lean`](Papers/arxiv_2510_07808/MainTheorem.lean): direct product theorem (`thm_direct_product`,
  `thm_direct_product_flat`, `thm:direct_product`), main quantitative and `NC⁰`-family quantum
  sampling advantage theorems (`thm_main_quantitative`, `thm:main_quantitative`; `thm_main`,
  `thm:main`), and non-degenerate non-vacuity witnesses (`combTree_two_nonvacuity`,
  `nc0Family_nonvacuity`).

## Result Coverage

| Paper label (`main.tex`) | Lean declaration (`Papers.arxiv_2510_07808.*`) |
| --- | --- |
| `thm:main` (L264) | `thm_main` |
| `thm:main_quantitative` (L310) | `thm_main_quantitative` |
| `def:PHP` (L342), `def:RPHP` (L365) | `ParityHalvingRel`, `RelaxedParityHalvingRel` |
| `def:dhost` (L399) | `dHost` |
| `prop:qnc0` (L407) | `prop_qnc0` (+ `combTree_hostCircuit_isGridLocal2D`, `parallelPadCircuit_spec`) |
| `def:dhard` (L416) | `dHard`, `dHardStar` |
| `lem:reduction` (L424) | `lem_reduction`, `lem_reduction_strong` |
| `thm:nc0` (L436) | `thm_nc0`, `thm_nc0_sharp` |
| `cor:nc_iterated` (L444) | `cor_nc_iterated` |
| `thm:direct_product` (L591) | `thm_direct_product`, `thm_direct_product_flat` |
| `lem:tvdist_after_product` (L695) | `tvDist_product_lower_bound` |
| `lem:tvdist_after_conditioning` (L711) | `tvDist_filter_le`, `tvDist_map_filter_le` |
| `lem:non-adj_vtx` (L768) | `exists_nonConnected_vertices`, `exists_nonConnected_vertices_sharp` |
| `lem:non-adj_nbhd` (L782) | `exists_nonConnected_neighborhoods` |
| `def:nc0` (L808) | `NC0Family`, `nc0Family_eval_isLocal` |
| `lem:nc0_structure` (L927) | `lem_nc0_structure`, `lem_nc0_structure_sharp` |
| `lem:nc0_type-1` (L959) | `lem_nc0_type1` |
| `clm:dhard_potential` (L998) | `clm_dhard_potential` |
| `lem:nc0_resample` (L1015) | `lem_nc0_resample` |
| `clm:nc0_single_decay` (L1071) | `clm_nc0_single_decay` |
| `lem:nc0_type-2` (L1096) | `lem_nc0_type2`, `lem_nc0_type2_of_large_m`, `lem_nc0_type2_counterexample` |
| `clm:lem:nc0_type-2_1` (L1186) | `clm_nc0_type2_q_sq` |
| `prop:nc0_upper` (L1290) | `prop_nc0_upper` |
| `prop:nc0_upper2` (L1319) | `prop_nc0_upper2` |

## Formalization Notes

1. **Small-`m` regime in Lemma 5.6 (`lem:nc0_type-2`, `main.tex:1096-1101`, `arXiv:2510.07808`)**:
   As stated in `main.tex:1096-1101`, the upper bound
   $2 \exp(-r^2 / (m d^2 2^{3t+9}))$ (where $r = |I|$) assumes that the greedy disjoint-set size
   $C = \lfloor r^2 / (16 m d^2) \rfloor$ fits inside the subset of size at most $r / 4$. When
   $m < r / (4 d^2)$, the actual number of disjoint indices available is bounded by $r / 4$, so the
   stated bound without a $\min$ cap is too small.
   - `Papers.arxiv_2510_07808.lem_nc0_type2_counterexample` proves unconditionally (under standard
     Lean axioms) that at $d = 1$, $t = 1$, $m = 1$, $n = r = 10000$, $S = \emptyset$,
     $\Pi = \mathcal{U}_{1/4}^n$, and $f(z) = (z, 0)$, all hypotheses of `lem:nc0_type-2` hold while
     $|\mathbb{E}[h(f(z))]| = (5/8)^{5000} > 2 \exp(-r^2 / (m d^2 2^{3t+9}))$.
   - `Papers.arxiv_2510_07808.lem_nc0_type2` proves the sharp repaired bound
     $2 \exp(-\min(r / 2^{3t+7},\, r^2 / (m d^2 2^{3t+9})))$, and
     `Papers.arxiv_2510_07808.lem_nc0_type2_of_large_m` recovers the exact formula of
     `main.tex:1096-1101` whenever $r \le 4 m d^2$.
   - All downstream theorems (`thm:nc0`, `cor:nc_iterated`, `thm:main_quantitative`, `thm:main`)
     are proved **verbatim** without weakening any hypothesis or conclusion.
