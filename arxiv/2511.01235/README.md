# Scalable Maxflow Processing for Dynamic Graphs (`arXiv:2511.01235`)

Lean 4 formalization of the static and dynamic GPU push–relabel maximum-flow algorithms,
correctness proofs, and `O(|V|²|E|)` termination bounds of Shruthi Kannappan, Ashwina Kumar, and
Rupesh Nasre (`arXiv:2511.01235`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Scalable Maxflow Processing for Dynamic Graphs*
- **Author(s)**: Shruthi Kannappan, Ashwina Kumar, Rupesh Nasre
- **Copyright**: Copyright © 2025 Shruthi Kannappan, Ashwina Kumar, Rupesh Nasre (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.01235 (`arXiv:2511.01235`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

Every compiled mathematical algorithm, lemma, claim, and theorem in Sections 2–5 of
`main.tex` (`arXiv:2511.01235`) is formalized in Lean 4 under
`namespace Papers.arxiv_2511_01235` (Section 6 consists solely of empirical GPU benchmark plots
and tables). The formalization builds directly on the canonical network-flow library in
`CslibFrontier`:

- `Cslib.Algorithms.Lean.MaxFlow.Network`, `Network.Flow`, `Network.IsCut`, `Network.cutCapacity`,
  `Network.IsMinCut`, `Network.Flow.IsMaxFlow`, `Network.Flow.isMaxFlow_iff_exists_cut_value_eq`,
  `Network.Flow.value_eq_cutCapacity_of_resCap_eq_zero`, `Network.Flow.isMinCut_of_value_eq_cutCapacity`,
  `pathArcs`, `exists_nodup_list_of_reflTransGen`, `sum_pathArcs_sign`
  (`CslibFrontier.Algorithms.Lean.MaxFlow.Basic`)
- `Network.Preflow`, `Network.Preflow.initial`, `Network.Preflow.pushFun`,
  `Network.Preflow.gapLevel`, `Network.Preflow.gapCut`
  (`CslibFrontier.Algorithms.Lean.MaxFlow.Preflow`)
- `Network.posArcs`, `Network.symArcs`, `Network.card_symArcs_le_two_mul_posArcs`
  (`CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp`)

## Modules

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2511_01235/Defs.lean) | `Pseudoflow`, `ResidualState`, `resDistToENat`, `resDistTo`, `IsGPUValidLabeling`, `GPUState`, `GPUOp` |
| [BackwardBFS.lean](Papers/arxiv_2511_01235/BackwardBFS.lean) | Edge-flow reconstruction, `removeInvalidEdges` (Alg. 3), `backwardBFS` / `backwardBFSDyn` (Algs. 4 & 6), `lemma_distheight`, `lemma_distheight2`, height monotonicity (`Theorem heightinc`) |
| [CutAndOptimality.lean](Papers/arxiv_2511_01235/CutAndOptimality.lean) | `theorem_abcut`, `theorem_abcut_bfs`, `lemma_path1`, `claim_path2`, constructive two-stage flow repair, `static_termination_isMaxFlow`, `dynamic_termination_isMaxFlow` |
| [TerminationAndAlgorithms.lean](Papers/arxiv_2511_01235/TerminationAndAlgorithms.lean) | $O(\lvert V\rvert^2 \lvert E\rvert)$ relabel/push/global-relabel bounds, dynamic batch-update clamping & source saturation, executable `gpuStaticMaxflow` (Alg. 1) and `gpuDynamicMaxflow` (Alg. 5), O1/O2 optimizations |
| [WitnessesAndNotes.lean](Papers/arxiv_2511_01235/WitnessesAndNotes.lean) | Intended-domain non-vacuity witnesses and compiling formalization-note counterexamples |

## Main Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2511_01235.*`) |
| :--- | :--- |
| Algorithm 1 (`static_mf`, L207–231) | `gpuStaticMaxflow`, `gpuStaticMaxflow_correct` |
| Algorithm 2 (`pr_kernel`, L234–268) | `lowestResNbr`, `selectGPUOp`, `prKernelLoop`, `prKernelLoop_spec` |
| Algorithm 3 (`invalid_edges_kernel`, L270–284) | `ResidualState.removeInvalidEdges`, `ResidualState.removeInvalidEdges_le_add_one`, `ResidualState.removeInvalidEdges_isPreflow` |
| Algorithm 4 (`backward_bfs`, L286–310) | `backwardBFS`, `backwardBFS_eq_resDistTo`, `isGPUValidLabeling_backwardBFS` |
| Lemma `distheight` (L315) | `lemma_distheight`, `lemma_distheight_capped` |
| Theorem `heightinc` (L321) | `min_height_le_backwardBFS`, `min_height_le_backwardBFSDyn`, `height_le_backwardBFSDyn_of_le_card`, `GPUState.truncHeight_le_apply` |
| Theorem (valid edge flow from residual graph, L327) | `ResidualState.reconstructFlow_cases`, `ResidualState.reconstructFlow_resCap`, `ResidualState.excess_reconstructFlow_ofPseudoflow` |
| Theorem `abcut` (L336) | `theorem_abcut`, `theorem_abcut_bfs` |
| Lemma `path1` (L349) | `lemma_path1`, `lemma_path1_in_cut` |
| Theorem (static `e(t)` is maxflow, L362) | `static_termination_isMaxFlow`, `gpuStaticMaxflow_correct` |
| Theorem (static $O(\lvert V\rvert^2 \lvert E\rvert)$ termination, L370) | `GPUState.numRelabels_le`, `GPUState.numSatPushes_le_card_mul_posArcs`, `GPUState.numNonsatPushes_lt`, `GPUState.numPushRelabels_le`, `GPUState.numGlobalRelabels_le_succ_numPushRelabels` |
| Algorithm 5 (`dynamic_mf`, L396–431) | `clampedResidualState`, `saturateSource`, `dynamicInit`, `gpuDynamicMaxflow`, `gpuDynamicMaxflow_correct` |
| Algorithm 6 (`backward_bfs_dyn`, L433–460) | `backwardBFSDyn`, `backwardBFSDyn_eq_resDistTo`, `isGPUValidLabeling_backwardBFSDyn` |
| Claim `path2` (L464) | `claim_path2`, `claim_path2_in_cut` |
| Theorem (dynamic `maxflow` is maxflow, L477) | `dynamic_termination_isMaxFlow`, `gpuDynamicMaxflow_correct` |
| Lemma `distheight2` (L486) | `lemma_distheight2`, `lemma_distheight2_capped`, `isDynamicTarget_push_subset` |
| Theorem (dynamic termination, L492) | `GPUState.numPushRelabels_le`, `GPUState.length_le_maxGPUOps`, `gpuDynamicMaxflow_correct` |
| Optimizations O1 & O2 (L507–533) | `activeWorklist_find_eq`, `saturatedCut_no_cross_reach` |

## Formalization Notes

Three minor statement/pseudocode discrepancies were identified in `main.tex` (`arXiv:2511.01235`), each accompanied by a compiling counterexample theorem under standard Lean axioms in [WitnessesAndNotes.lean](Papers/arxiv_2511_01235/WitnessesAndNotes.lean) and its sharp repaired form:

1. **Uncapped relabel height vs. `|V|`-capped Backward BFS (`Theorem heightinc`, `main.tex:321`, Algorithm 2 L260, Algorithm 4 L291):** Algorithm 2 sets `h(u) ← ĥ + 1` without capping at `|V|`, so an active vertex whose only residual neighbor is `s` (`h(s) = |V|`) lifts to `|V| + 1`. A subsequent Backward BFS resets unreachable vertices to `|V|`, strictly lowering the raw height from `|V| + 1` to `|V|`. This is witnessed on a 3-vertex path by `Papers.arxiv_2511_01235.uncapped_relabel_height_decreases_after_bfs`. The quantity `min (h v) |V|` is unconditionally non-decreasing across every push, uncapped relabel, and Backward BFS (`GPUState.truncHeight_le_apply`), and raw `h v` itself is non-decreasing if relabeling is capped at `|V|` (`relabelHeightCapped`, `height_le_backwardBFSDyn_of_le_card`); either suffices for all downstream `O(|V|²|E|)` complexity bounds.
2. **Level-`|V|` cut vs. gap cut at termination (`Theorem abcut` proof `main.tex:337–340`, Notes `main.tex:379, 494`):** In Algorithm 1, Backward BFS executes at the start of the `while` loop before `pr_kernel`. When the loop terminates directly after `pr_kernel`, an active vertex can be lifted to height `|V|` while a residual neighbor sits at height `|V| - 1`, leaving a positive-residual forward arc across `A = {u | h(u) = |V|}`. On a 5-vertex path, `Papers.arxiv_2511_01235.level_card_cut_not_saturated_without_final_bfs` constructs a 6-step deterministic terminating run where `A = {u | h(u) = |V|}` has unsaturated forward arc `(1, 2)` and capacity `2 ≠ 1 = e(t)`. The theorem statement at `main.tex:336` holds unconditionally via the gap cut `Preflow.gapCut h` (`theorem_abcut`), and the explicit cut `levelCardCut h = {u | h(u) = |V|}` holds whenever a final Backward BFS pass is run (`theorem_abcut_bfs`).
3. **Source-saturation excess update in Dynamic Maxflow (Algorithm 5 L411–416, `main.tex:414`):** Lines 414–415 overwrite `e(u) ← c_{su}` (copied from the static initialization) rather than adding the newly pushed residual capacity `c_f(s, u)` on the updated network `c'`. On a 3-vertex saturated path under an empty batch update, `Papers.arxiv_2511_01235.dynamic_source_overwrite_breaks_excess_identity` witnesses that overwriting `e(1) ← c_{0, 1} = 5` breaks the flow-excess identity `e(1) = 0`, whereas `saturateSource` (`excess_saturateSource`) updates `e(u)` by `+ g.resCap s u` in agreement with the prose at `main.tex:392`. Similarly, Algorithm 5 L418–423 uses `while loopflag` without resetting `loopflag` inside the loop and L425–427 writes `u` / `v` interchangeably; we follow the explicit prose termination condition (`A ≠ ∅`, `main.tex:393`) and height-0 excess sum (`dynamicMaxflowOutput`). In Claim `path2` (`main.tex:473`), `f(u, v) = 0` for `u ∈ X' ⊆ B, v ∈ A` implies `∑_{u ∈ X'} ∑_{v ∈ A} f(u, v) = 0` (the TeX prints `f(v, u)` in the displayed sum), which is handled cleanly in `claim_path2_in_cut`.
