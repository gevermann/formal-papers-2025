# Capacitated Partition Vertex Cover and Partition Edge Cover (`arXiv:2512.17844`)

## Source & Attribution

- **Title**: *Capacitated Partition Vertex Cover and Partition Edge Cover*
- **Author(s)**: Rajni Dabas, Samir Khuller, Emilie Rivkin
- **Copyright**: Copyright © 2025 Rajni Dabas, Samir Khuller, Emilie Rivkin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.17844 (`arXiv:2512.17844`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, lemmas, and main theorems of Rajni Dabas, Samir Khuller,
and Emilie Rivkin, *Capacitated Partition Vertex Cover and Partition Edge Cover*
(`arXiv:2512.17844`), in Lean 4 under standard Lean axioms inside
`namespace Papers.arxiv_2512_17844`:

1. **Soft-Capacitated Weighted Partition Vertex Cover (`thm:CVC1`, Section 2)**: An unconditional
   `(f + 1)`-approximation algorithm for hypergraphs of rank `f ≥ 1` with `ω` edge groups,
   combining `≤ (n + 1)^ω` top-weight vertex guesses with dynamic LP iterative rounding
   (`≤ n + m` iterations per guess) and Edmonds–Karp integral assignment recovery (`lem:flow`).
2. **Hard-Capacitated Unweighted Partition Vertex Cover (`thm:CVC2`, Section 3)**: For every
   `ε > 0`, an `(f + ε)`-approximation algorithm for hypergraphs of rank `f ≥ 1` combining
   enumeration of all subsets of size `≤ ⌊ω / ε⌋` (at most `(n + 1)^{⌊ω / ε⌋}` subsets, verified
   via Edmonds–Karp max-flow) with dynamic LP iterative rounding (Algorithm 1, `≤ n + m`
   iterations).
3. **Weighted Partition Edge Cover (`thm:EC`, Section 4)**: Exact reduction of Weighted Partition
   Edge Cover on an `n`-vertex, `m`-edge graph with `ω` vertex groups to a single maximum-weight
   `b`-matching (`f`-factor) instance on `2n + ω + 1` vertices, at most `m + 3n` edges, and total
   capacity `≤ 4n` (together with the intermediate reduction to Weighted Budgeted Matching and
   the `O(mn + n^2 log n)` complexity composition bound).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2512_17844/Defs.lean` | Core problem carriers (`CPVCInstance`, `CPVCSolution`, `WPECInstance`, `WBMInstance`, `WeightedGraph`, `BMatchingInstance`), LP relaxations (`IP-SC`, `LP-M`, hard LP), and optimal-value attainment. |
| `Papers/arxiv_2512_17844/LPExtremePoint.lean` | Optimal basic feasible vertices for line-free real LPs (`exists_min_vertex_of_lineFree`, `exists_max_vertex_of_lineFree`, `card_le_card_of_tightRows_orthogonal`) and Edmonds–Karp integral assignment rounding (`lem_flow_integral_rounding`, `lem_flow_lpm`). |
| `Papers/arxiv_2512_17844/IRMatrix.lean` | Dynamic `LP-IR(S)` state (`IRState`), matrix encoding (`irMatrix`, `irRhs`, `irObj`), and optimal basic vertex attainment (`exists_opt_vertex_LPIR`, `exists_opt_initialLP`). |
| `Papers/arxiv_2512_17844/IRRankCount.lean` | Terminating vertex rank-counting argument (`lem_count_general`) proving `|W| ≤ |U_1| + ω` (hard capacities) and `|W| ≤ ω` (soft capacities). |
| `Papers/arxiv_2512_17844/IterativeRounding.lean` | Algorithm 1 step transition (`irStepState`, `irStep_spec`), feasibility preservation (`lem_fes_general`), loop termination (`ir_run_from_state`), and unified driver (`ir_driver`). |
| `Papers/arxiv_2512_17844/HardCPVC.lean` | Section 3 analysis (`lem_intx`, `lem_fes`, `lem_cost1`, `lem_count`, `hardCPVC_ir_additive_omega`, `card_subsets_le_pow`, and `thm_CVC2`). |
| `Papers/arxiv_2512_17844/SoftCPVC.lean` | Section 2 analysis (`lem_op`, `lem_phi`, `lem_sparse_opt`, `lem_sparse_fractional_count`, and `thm_CVC1`). |
| `Papers/arxiv_2512_17844/SoftCPVCCounterexamples.lean` | Compiling counterexamples (`lem_phi_l302_counterexample`, `lps_rounding_infeasible_counterexample`) documenting Section 2 proof-level discrepancies. |
| `Papers/arxiv_2512_17844/PartitionEdgeCover.lean` | Section 4.1 exact reduction from Weighted Partition Edge Cover to Weighted Budgeted Matching (`wpecToWBM`, `wpecRecover`, `lem_PEC_WBM`). |
| `Papers/arxiv_2512_17844/BudgetedMatching.lean` | Sections 4.2–4.3 reductions from Weighted Budgeted Matching to maximum-weight matching (`lem_feasibility`, `lem_optimality`, `lem_min_max`) and contracted `b`-matching (`wbmToBMatching_optimal`, `thm_EC_exact_reduction`, `thm_EC_runtime_composition`). |
| `Papers/arxiv_2512_17844/Witnesses.lean` | Non-degenerate joint-hypothesis non-vacuity witnesses (`witness_thm_CVC1`, `witness_thm_CVC2`, `witness_thm_EC`). |
| `Papers/arxiv_2512_17844.lean` | Umbrella module re-exporting all submodules. |

## Theorem Mapping (`main.tex`)

All declarations below reside in `namespace Papers.arxiv_2512_17844`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition `def:cpvc` (`main.tex:163-176`) | `CPVCInstance`, `CPVCSolution`, `CPVCInstance.IsSoftFeasibleSol`, `CPVCInstance.IsHardFeasibleSol` | `Defs` |
| Theorem `thm:CVC1` (`main.tex:188-191`, `369-384`) | `thm_CVC1` | `SoftCPVC` |
| Theorem `thm:CVC2` (`main.tex:197-200`, `574-596`) | `thm_CVC2`, `hardCPVC_ir_additive_omega` | `HardCPVC` |
| Definition Weighted Partition-EC (`main.tex:206-208`) | `WPECInstance`, `WPECInstance.IsFeasibleCover`, `WPECInstance.IsOptimal` | `Defs` |
| Theorem `thm:EC` (`main.tex:214-217`, `778-781`) | `thm_EC_exact_reduction`, `thm_EC_runtime_composition` | `BudgetedMatching` |
| `IP-SC` / `LP-M` (`main.tex:232-253`) | `CPVCInstance.IsFracFeasible`, `CPVCInstance.IsLPMFeasible` | `Defs` |
| Lemma `lem:flow` (`main.tex:257-272`) | `lem_flow_integral_rounding`, `lem_flow_lpm`, `edmondsKarpFlowRound_augmentations_le` | `LPExtremePoint` |
| Lemma `lem:op` (`main.tex:276-278`) | `lem_op` | `SoftCPVC` |
| Lemma `lem:phi` (`main.tex:282-290`) | `lem_phi` | `SoftCPVC` |
| `LP-S` (`main.tex:334-347`) | `lpsMTilde`, `lpsFTilde`, `lpsGamma`, `lpsRhoTilde`, `IsLPSFeasible`, `lpsMatrix`, `lpsRhs`, `lpsObj` | `SoftCPVC` |
| Lemma `lem:sparse-opt` (`main.tex:349-351`) | `lem_sparse_opt` | `SoftCPVC` |
| Lemma (fractional count in `LP-S`, `main.tex:362-364`) | `lem_sparse_fractional_count` | `SoftCPVC` |
| Hard-capacitated LP & `LP-IP` (`main.tex:392-425`) | `CPVCInstance.IsHardLPFeasible`, `IRState`, `IRState.IsLPIRFeasible` | `Defs`, `IRMatrix` |
| Algorithm `alg:my-cr-vchc` (`main.tex:431-471`) | `irInitState`, `irStepState`, `irFinalX`, `ir_run_from_state`, `ir_driver` | `IterativeRounding` |
| Lemma `lem:intx` (`main.tex:476-488`) | `lem_intx` | `HardCPVC` |
| Lemma `lem:fes` (`main.tex:491-512`) | `lem_fes`, `lem_fes_general` | `HardCPVC`, `IterativeRounding` |
| Lemma `lem:cost1` (`main.tex:515-521`) | `lem_cost1` | `HardCPVC` |
| Lemma `lem:count` (`main.tex:524-571`) | `lem_count`, `lem_count_general` | `HardCPVC`, `IRRankCount` |
| Definition Weighted Budgeted Matching (`main.tex:602-604`) | `WBMInstance`, `WBMInstance.IsFeasibleMatching`, `WBMInstance.IsOptimal` | `Defs` |
| Lemma `lem:PEC-WBM` (`main.tex:608-610`) | `lem_PEC_WBM` | `PartitionEdgeCover` |
| Lemma `lem:min-max` (`main.tex:705-707`) | `lem_min_max` | `BudgetedMatching` |
| Lemma `lem:feasibility` (`main.tex:709-720`) | `lem_feasibility`, `wbmToMWM_infeasible_iff` | `BudgetedMatching` |
| Lemma `lem:optimality` (`main.tex:723-746`) | `lem_optimality` | `BudgetedMatching` |
| Contracted `b`-matching reduction (`main.tex:778-781`) | `wbmToBMatching`, `wbmToBMatching_optimal`, `wpecToBMatching` | `BudgetedMatching` |

## Upstream Declarations Reused

- **`Mathlib`**: `Hypergraph`, `SimpleGraph`, `SimpleGraph.Subgraph.IsMatching`, `Matrix`,
  `Sym2`, `Finset`, `Fintype`, `Nat.floor`, `Nat.ceil`, `Set.ncard`.
- **`PaperLib`**: `PaperLib.Combinatorics.Hypergraph.Defs` (`PaperLib.Hypergraph.maxRank`,
  `PaperLib.Hypergraph.HasNonemptyEdges`, `PaperLib.Hypergraph.le_maxRank_of_mem`,
  `PaperLib.Hypergraph.finite_edgeSet_of_finite_vertexSet`).
- **`CslibFrontier`**: `CslibFrontier.Foundations.LinearAlgebra.Matrix.{LinearProgramming, Vertex, VertexExtremePoints}`
  (`Matrix.IsVertex`, `Matrix.tightRows`, `Matrix.exists_isGreatest_of_bddAbove`,
  `Matrix.isVertex_iff_mem_extremePoints_real`) and
  `CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp` (`edmondsKarpDense`,
  `edmondsKarpDense_correct`, `Network`).

## Formalization Notes

Every theorem and lemma statement in `arXiv:2512.17844` is true and proved unconditionally in this
formalization. During proof formalization, three proof-level discrepancies in Section 2 of
`main.tex` were identified and resolved:

1. **Outlier-to-sink arc capacity in the proof of Lemma `lem:flow` (`main.tex:268`,
   `arXiv:2512.17844`)**: The proof text assigns capacity `ρ_g` to each outlier-to-sink arc
   `(O_g, t)`, which would bound the number of uncovered edges in group `E_g` by `ρ_g` rather
   than `|E_g| - ρ_g`. Setting the capacity of `(O_g, t)` to `|E_g| - ρ_g` ensures that any flow
   of value `|E|` routes at most `|E_g| - ρ_g` edges of `E_g` through `O_g` and therefore covers
   at least `ρ_g` edges of `E_g`. This corrected capacity is used in `flowNetwork` and verified
   in `Papers.arxiv_2512_17844.lem_flow_integral_rounding`.
2. **Definition of `x̃_v` in the proof of Lemma `lem:phi` (`main.tex:302` vs. `main.tex:324, 328`,
   `arXiv:2512.17844`)**: Line 302 writes `x̃_v = (1 / k_v) ∑_{e ∈ δ(v)} ỹ_{e, v}`, whereas
   lines 324 and 328 use `x̃_v = f · x'_v`. As verified by the compiling counterexample
   `Papers.arxiv_2512_17844.lem_phi_l302_counterexample` (on `V = Fin 2`, `e₀ = {0, 1}`,
   `f = 2`, `k ≡ 2`, `w ≡ 1`, `ρ_0 = 1`, `V_1 = {0}`), the line 302 formula yields `x̃_0 = 1/2 < 1`,
   violating both `ỹ_{e₀, 0} ≤ x̃_0` and the `LP-M` constraint `x̃_0 ≥ 1`. Using `x̃_v = f · x'_v`
   (matching lines 324 and 328) satisfies all four properties of Lemma `lem:phi`, proved in
   `Papers.arxiv_2512_17844.lem_phi`.
3. **Feasibility of the `LP-S` rounding step in the proof of Theorem `thm:CVC1`
   (`main.tex:360-384`, `arXiv:2512.17844`)**: In `LP-S`, each vertex `v` is credited
   `k_v γ_{g, v} (m̃_v + α'_v)` toward group `g`. When `m̃_v ≥ 1` and `f̃_v > 0`, raising `α'_v`
   above `f̃_v` can make `k_v γ_{g, v} (m̃_v + α'_v)` exceed the total number of hyperedges
   assigned to `v`, allowing `LP-S` to shift budget onto vertices whose incident edges are already
   saturated while dropping vertices with `m̃_v = 0` whose edges are required to reach `ρ_g`. The
   compiling counterexample `Papers.arxiv_2512_17844.lps_rounding_infeasible_counterexample`
   constructs an 11-vertex graph (`f = 2`, `ω = 1`, `ρ_0 = 10`, `OPT = 31`, top-`1` guess
   `V_1 = {0}`) with a strictly optimal `LP-M({0})` solution `(x', y')`, a valid `lem:phi`
   solution `(x̃, ỹ, φ)` using `x̃_v = f · x'_v`, and the unique optimal basic feasible vertex
   `α'` of `LP-S` (`1 ≤ ω` fractional entry), for which the rounded multiplicity vector
   `x̂_v = m̃_v + ⌈α'_v⌉` admits no feasible C-PVC solution. To prove **Theorem `thm:CVC1`**
   (`Papers.arxiv_2512_17844.thm_CVC1`) unconditionally for all `1 ≤ I.rank`, we apply the
   soft-capacitated variant of the paper's own dynamic iterative rounding framework (`ir_driver`
   with `isHard = false`) directly to the top-`ω` guessed forbidden set `D₀ = V_∞`: removing the
   hard-capacity upper bounds `x_v ≤ 1` tightens Lemma `lem:count` to `|W| ≤ ω`, so rounding `U_>`
   pays at most `f · OPT_final`, rounding `W` pays at most `∑_{v ∈ V_ω} w_v ≤ OPT`, and
   `lem:flow` recovers a feasible integral assignment of total cost at most `(f + 1) · OPT` in at
   most `(n + 1)^ω` guesses and `n + m` LP-IR iterations per guess.
