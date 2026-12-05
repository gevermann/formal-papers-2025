module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shruthi Kannappan, Ashwina Kumar, Rupesh
   Nasre, "Scalable Maxflow Processing for Dynamic Graphs", arXiv:2511.01235,
   https://arxiv.org/abs/2511.01235. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_01235.TerminationAndAlgorithms
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Non-Vacuity Witnesses and Formalization-Note Counterexamples (`arXiv:2511.01235`)

Provides:
1. Concrete non-degenerate intended-domain joint-hypothesis non-vacuity witnesses for the static
   and dynamic GPU max-flow algorithms, residual invalid-edge removal, and cut/optimality theorems.
2. Compiling counterexample theorems (under standard Lean axioms only) documenting the three
   compiled-source statement/pseudocode discrepancies recorded in
   `Papers/arxiv_2511_01235/README.md` (`## Formalization Notes`):
   * `uncapped_relabel_height_decreases_after_bfs` (`Theorem heightinc`, `main.tex:321` with
     Algorithm 2 line 260 and Algorithm 4 line 291);
   * `level_card_cut_not_saturated_without_final_bfs` (`Theorem abcut` proof `main.tex:337-340`
     and Notes `main.tex:379, 494`);
   * `dynamic_source_overwrite_breaks_excess_identity` (Algorithm 5 line 414, `main.tex:414`).
-/

public section

namespace Papers.arxiv_2511_01235

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.Network

/-! ### 1. Non-Degenerate Intended-Domain Witnesses -/

/-- A 4-vertex branching diamond network on `Fin 4` (`s = 0`, intermediate `1, 2`, `t = 3`) with
arcs `(0, 1):3`, `(0, 2):2`, `(1, 2):1`, `(1, 3):2`, `(2, 3):4` (max flow `= 5`). -/
@[expose] def diamondNetwork : Network (Fin 4) where
  cap u v :=
    match u.val, v.val with
    | 0, 1 => 3
    | 0, 2 => 2
    | 1, 2 => 1
    | 1, 3 => 2
    | 2, 3 => 4
    | _, _ => 0
  s := 0
  t := 3

/-- Mixed batch capacity update on `diamondNetwork`: decreases `(0, 1)` from `3` to `1`
(decremental, creating a deficient vertex at `1`) and increases `(0, 2)` from `2` to `3`
(incremental, creating positive excess at `2`); new max flow `= 4`. -/
@[expose] def diamondUpdatedCap (u v : Fin 4) : ℕ :=
  match u.val, v.val with
  | 0, 1 => 1
  | 0, 2 => 3
  | 1, 2 => 1
  | 1, 3 => 2
  | 2, 3 => 4
  | _, _ => 0

/-- Concrete maximum feasible flow on `diamondNetwork` of value `5`: `f(0,1)=3, f(0,2)=2, f(1,2)=1,
f(1,3)=2, f(2,3)=3`. -/
@[expose] def diamondStaticFlow : Pseudoflow diamondNetwork where
  toFun u v :=
    match u.val, v.val with
    | 0, 1 => 3
    | 0, 2 => 2
    | 1, 2 => 1
    | 1, 3 => 2
    | 2, 3 => 3
    | _, _ => 0
  le_cap u v := by
    fin_cases u <;> fin_cases v <;> decide

/-- **Joint non-vacuity witness for Algorithms 1 & 5 and all static/dynamic optimality and
termination theorems**: on the 4-vertex branching `diamondNetwork` and mixed update
`diamondUpdatedCap`,
* `staticInit` has strictly active intermediate vertices and satisfies `Inv` and `IsPreflow`;
* `gpuStaticMaxflow` executes a nontrivial admissible run and returns exact max flow `5`;
* `dynamicInit` simultaneously exhibits a genuinely deficient vertex (`e(1) = -2 < 0`, `h(1) = 0`)
  and a genuinely active overflowing vertex (`e(2) = 1 > 0`, `h(2) < 4`);
* `gpuDynamicMaxflow` executes an admissible run and returns exact updated max flow `4`. -/
theorem nonvacuity_static_and_dynamic_witness :
    let vs := List.finRange 4
    let outStatic := gpuStaticMaxflow diamondNetwork vs 2
    let dyn0 := dynamicInit diamondNetwork diamondUpdatedCap diamondStaticFlow
    let outDyn := gpuDynamicMaxflow diamondNetwork diamondUpdatedCap diamondStaticFlow vs 2
    diamondNetwork.s ≠ diamondNetwork.t ∧
      (staticInit diamondNetwork).Inv ∧
      (staticInit diamondNetwork).flow.IsGPUActive (staticInit diamondNetwork).height 1 ∧
      outStatic.maxFlowValue = 5 ∧
      dyn0.Inv ∧
      dyn0.flow.IsDeficient 1 ∧
      dyn0.flow.IsGPUActive dyn0.height 2 ∧
      outDyn.maxFlowValue = 4 := by
  have hst : diamondNetwork.s ≠ diamondNetwork.t := by decide
  have hvs : ∀ v : Fin 4, v ∈ List.finRange 4 := List.mem_finRange
  obtain ⟨hinvS, _⟩ := inv_staticInit diamondNetwork hst
  have hinvD := inv_dynamicInit diamondNetwork diamondUpdatedCap diamondStaticFlow hst
  obtain ⟨_, _, _, fS, hfS_max, hfS_val, _, _⟩ :=
    gpuStaticMaxflow_correct (N := diamondNetwork) hvs (kernelCycles := 2) (by omega) hst
  obtain ⟨_, _, _, fD, hfD_max, hfD_val, _, _⟩ :=
    gpuDynamicMaxflow_correct diamondNetwork diamondUpdatedCap diamondStaticFlow hvs
      (kernelCycles := 2) (by omega) hst
  have hvalS : (gpuStaticMaxflow diamondNetwork (List.finRange 4) 2).maxFlowValue = 5 := by
    -- Upper bound by cut `{0}` of capacity `3 + 2 = 5`; lower bound by `diamondStaticFlow`.
    have hcut5 : diamondNetwork.IsCut ({0} : Finset (Fin 4)) := by decide
    have hcap5 : diamondNetwork.cutCapacity ({0} : Finset (Fin 4)) = 5 := by decide
    have hle : fS.value ≤ 5 := by
      have := fS.value_le_cutCapacity hcut5
      omega
    have hflow5 : ∀ v : Fin 4, v ≠ diamondNetwork.s → v ≠ diamondNetwork.t →
        diamondStaticFlow.excess v = 0 := by
      intro v; fin_cases v <;> decide
    have hge : 5 ≤ fS.value := by
      have h1 := hfS_max (diamondStaticFlow.toFlow hflow5)
      have h2 : (diamondStaticFlow.toFlow hflow5).value = 5 := by
        rw [diamondStaticFlow.value_toFlow_eq_sink_excess hflow5 hst]
        decide
      omega
    omega
  have hvalD : (gpuDynamicMaxflow diamondNetwork diamondUpdatedCap diamondStaticFlow
      (List.finRange 4) 2).maxFlowValue = 4 := by
    let N' : Network (Fin 4) := ⟨diamondUpdatedCap, diamondNetwork.s, diamondNetwork.t⟩
    have hcut4 : N'.IsCut ({0} : Finset (Fin 4)) := by decide
    have hcap4 : N'.cutCapacity ({0} : Finset (Fin 4)) = 4 := by decide
    have hle : fD.value ≤ 4 := by
      have h1 := fD.value_le_cutCapacity hcut4
      rw [hcap4] at h1
      exact h1
    let g4 : N'.Flow :=
      { toFun u v :=
          match u.val, v.val with
          | 0, 1 => 1
          | 0, 2 => 3
          | 1, 3 => 1
          | 2, 3 => 3
          | _, _ => 0
        le_cap u v := by fin_cases u <;> fin_cases v <;> decide
        conserve v := by fin_cases v <;> decide }
    have hge : 4 ≤ fD.value := by
      have h1 := hfD_max g4
      have h2 : g4.value = 4 := rfl
      omega
    omega
  have hactS :
      (staticInit diamondNetwork).flow.IsGPUActive (staticInit diamondNetwork).height 1 := by
    decide
  have hdefD :
      (dynamicInit diamondNetwork diamondUpdatedCap diamondStaticFlow).flow.IsDeficient 1 := by
    decide
  have hactD : (dynamicInit diamondNetwork diamondUpdatedCap diamondStaticFlow).flow.IsGPUActive
      (dynamicInit diamondNetwork diamondUpdatedCap diamondStaticFlow).height 2 := by decide
  exact ⟨hst, hinvS, hactS, hvalS, hinvD, hdefD, hactD, hvalD⟩

/-- **Non-vacuity witness for Algorithm 3 (`removeInvalidEdges`)**: a concrete 4-vertex residual
state with a genuine steep downward arc `(1, 2)` (`h(1) = 3 > h(2) + 1 = 1`, `c_f(1, 2) = 1`)
satisfying the steep-outflow bound, where `removeInvalidEdges` saturates `(1, 2)`, restores
`h(u) ≤ h(v) + 1` everywhere, and preserves `IsPreflow`. -/
theorem nonvacuity_removeInvalidEdges_witness :
    let h : Fin 4 → ℕ := fun v => match v.val with | 0 => 4 | 1 => 3 | 2 => 0 | _ => 0
    let f : Pseudoflow diamondNetwork :=
      { toFun u v := match u.val, v.val with | 0, 1 => 3 | 0, 2 => 2 | 1, 3 => 1 | _, _ => 0
        le_cap u v := by fin_cases u <;> fin_cases v <;> decide }
    let R := ResidualState.ofPseudoflow f
    0 < R.resCap 1 2 ∧ h 2 + 1 < h 1 ∧
      (R.removeInvalidEdges h).resCap 1 2 = 0 ∧
      (∀ u v, 0 < (R.removeInvalidEdges h).resCap u v → h u ≤ h v + 1) ∧
      (R.removeInvalidEdges h).reconstructFlow.IsPreflow := by
  let h : Fin 4 → ℕ := fun v => match v.val with | 0 => 4 | 1 => 3 | 2 => 0 | _ => 0
  let f : Pseudoflow diamondNetwork :=
    { toFun u v := match u.val, v.val with | 0, 1 => 3 | 0, 2 => 2 | 1, 3 => 1 | _, _ => 0
      le_cap u v := by fin_cases u <;> fin_cases v <;> decide }
  let R := ResidualState.ofPseudoflow f
  have hpos : 0 < R.resCap 1 2 := by decide
  have hsteep : h 2 + 1 < h 1 := by decide
  have hrem0 : (R.removeInvalidEdges h).resCap 1 2 = 0 := by decide
  have hvalid : ∀ u v, 0 < (R.removeInvalidEdges h).resCap u v → h u ≤ h v + 1 := by
    intro u v h0
    have hsat : ∀ w, w ≠ diamondNetwork.s → R.resCap diamondNetwork.s w = 0 := by
      intro w; fin_cases w <;> decide
    exact ResidualState.removeInvalidEdges_le_add_one R hsat rfl h0
  have hpre : (R.removeInvalidEdges h).reconstructFlow.IsPreflow := by
    refine ResidualState.removeInvalidEdges_isPreflow R h (by decide) ?_
    intro u
    fin_cases u <;> decide
  exact ⟨hpos, hsteep, hrem0, hvalid, hpre⟩

/-! ### 2. Formalization-Note Counterexample Theorems -/

/-- A 3-vertex path network `0 → 1 → 2` (`s = 0, t = 2`) with `cap 0 1 = 2` and `cap 1 2 = 1`. -/
@[expose] def threeVertexPath : Network (Fin 3) where
  cap u v :=
    match u.val, v.val with
    | 0, 1 => 2
    | 1, 2 => 1
    | _, _ => 0
  s := 0
  t := 2

/-- **Formalization Note 1 (`Theorem heightinc`, `main.tex:321` + Algorithm 2 line 260 + Algorithm
4 line 291)**: With Algorithm 2's uncapped relabel `h(u) ← ĥ + 1` and Algorithm 4's `|V|`-capped
Backward BFS, raw height `h(1)` is NOT non-decreasing: on `threeVertexPath` (`|V| = 3`), the
admissible sequence `[.push 1 2, .relabel 1]` lifts `h(1)` to `4 = |V| + 1`, and the subsequent
`.globalRelabel` (`backwardBFS`) lowers `h(1)` back to `3 = |V| < 4`.
By contrast, `min (h v) |V|` is unconditionally non-decreasing (`min_height_le_backwardBFS`). -/
theorem uncapped_relabel_height_decreases_after_bfs :
    let σ₀ := staticInit threeVertexPath
    let σ₁ := σ₀.run [.push 1 2, .relabel 1]
    let σ₂ := σ₁.apply .globalRelabel
    σ₀.Inv ∧
      σ₀.IsRun [.push 1 2, .relabel 1, .globalRelabel] ∧
      σ₁.height 1 = 4 ∧
      σ₂.height 1 = 3 ∧
      σ₂.height 1 < σ₁.height 1 := by
  have hst : threeVertexPath.s ≠ threeVertexPath.t := by decide
  obtain ⟨hinv, _⟩ := inv_staticInit threeVertexPath hst
  have hrun : (staticInit threeVertexPath).IsRun [.push 1 2, .relabel 1, .globalRelabel] := by
    refine ⟨?_, ?_, trivial, trivial⟩
    · decide
    · decide
  have h4 : ((staticInit threeVertexPath).run [.push 1 2, .relabel 1]).height 1 = 4 := by decide
  have h3 : (((staticInit threeVertexPath).run [.push 1 2, .relabel 1]).apply
      .globalRelabel).height 1 = 3 := by decide
  exact ⟨hinv, hrun, h4, h3, by omega⟩

/-- A 5-vertex path network `0 → 1 → 2 → 3 → 4` (`s = 0, t = 4`) with capacities
`(2, 2, 1, 1)` (max flow `= 1`). -/
@[expose] def fiveVertexPath : Network (Fin 5) where
  cap u v :=
    match u.val, v.val with
    | 0, 1 => 2
    | 1, 2 => 2
    | 2, 3 => 1
    | 3, 4 => 1
    | _, _ => 0
  s := 0
  t := 4

/-- **Formalization Note 2 (`Theorem abcut` proof `main.tex:337-340` and Notes `main.tex:379,
494`)**: On `fiveVertexPath` (`|V| = 5`), the deterministic 6-step admissible push–relabel run
`[.push 1 2, .push 2 3, .push 3 4, .relabel 2, .push 2 1, .relabel 1]` from `staticInit` reaches a
terminating preflow state `σ_end` (`Inv`, `IsPreflow`, zero GPU-active vertices, zero invalid
edges) where the explicit level-`|V|` set `A = levelCardCut σ_end.height = {0, 1}` fails the proof
claim at `main.tex:339-348`:
* forward arc `(1, 2)` crosses from `A` to `V \ A` with `f(1, 2) = 1 < 2 = c(1, 2)` and
  `c_f(1, 2) = 1 > 0` (unsaturated);
* `cutCapacity A = 2 ≠ 1 = e(t)`.
By contrast, both the gap cut `Preflow.gapCut σ_end.height` (`theorem_abcut`) and the post-BFS
cut `levelCardCut (backwardBFS σ_end.flow)` (`theorem_abcut_bfs`) are saturated minimum cuts of
capacity `1 = e(t)`. -/
theorem level_card_cut_not_saturated_without_final_bfs :
    let os : List (GPUOp (Fin 5)) :=
      [.push 1 2, .push 2 3, .push 3 4, .relabel 2, .push 2 1, .relabel 1]
    let σ₀ := staticInit fiveVertexPath
    let σ_end := σ₀.run os
    let A_paper := levelCardCut σ_end.height
    σ₀.IsRun os ∧
      σ_end.Inv ∧
      σ_end.flow.IsPreflow ∧
      (∀ v, ¬ σ_end.flow.IsGPUActive σ_end.height v) ∧
      (1 : Fin 5) ∈ A_paper ∧
      (2 : Fin 5) ∉ A_paper ∧
      0 < σ_end.flow.resCap 1 2 ∧
      σ_end.flow 1 2 < fiveVertexPath.cap 1 2 ∧
      (fiveVertexPath.cutCapacity A_paper : ℤ) ≠ σ_end.flow.excess 4 ∧
      (fiveVertexPath.cutCapacity (Preflow.gapCut σ_end.height) : ℤ) = σ_end.flow.excess 4 := by
  let os : List (GPUOp (Fin 5)) :=
    [.push 1 2, .push 2 3, .push 3 4, .relabel 2, .push 2 1, .relabel 1]
  have hst : fiveVertexPath.s ≠ fiveVertexPath.t := by decide
  obtain ⟨hinv₀, hpre₀⟩ := inv_staticInit fiveVertexPath hst
  have hrun : (staticInit fiveVertexPath).IsRun os := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> decide
  have hinv_end : ((staticInit fiveVertexPath).run os).Inv := hinv₀.run hrun
  have hpre_end : ((staticInit fiveVertexPath).run os).flow.IsPreflow :=
    GPUState.isPreflow_run hpre₀ hrun
  have hno_act : ∀ v : Fin 5, ¬ ((staticInit fiveVertexPath).run os).flow.IsGPUActive
      ((staticInit fiveVertexPath).run os).height v := by
    intro v; fin_cases v <;> decide
  have h1A : (1 : Fin 5) ∈ levelCardCut ((staticInit fiveVertexPath).run os).height := by decide
  have h2B : (2 : Fin 5) ∉ levelCardCut ((staticInit fiveVertexPath).run os).height := by decide
  have hres : 0 < ((staticInit fiveVertexPath).run os).flow.resCap 1 2 := by decide
  have hunsat : ((staticInit fiveVertexPath).run os).flow 1 2 < fiveVertexPath.cap 1 2 := by decide
  have hne : (fiveVertexPath.cutCapacity
      (levelCardCut ((staticInit fiveVertexPath).run os).height) : ℤ) ≠
      ((staticInit fiveVertexPath).run os).flow.excess 4 := by decide
  have hgap := (theorem_abcut hpre_end hinv_end.valid hno_act).2.2.2
  exact ⟨hrun, hinv_end, hpre_end, hno_act, h1A, h2B, hres, hunsat, hne, hgap⟩

/-- A 3-vertex unit-saturated path `0 → 1 → 2` with `cap 0 1 = 5`, `cap 1 2 = 5`. -/
@[expose] def saturatedThreePath : Network (Fin 3) where
  cap u v :=
    match u.val, v.val with
    | 0, 1 => 5
    | 1, 2 => 5
    | _, _ => 0
  s := 0
  t := 2

/-- **Formalization Note 3 (Algorithm 5 line 414, `main.tex:414`)**: On `saturatedThreePath` with
maximum flow `f(0, 1) = 5, f(1, 2) = 5` and an empty capacity update (`cap' = cap`), overwriting
`e(1) ← c_{0, 1} = 5` (literal line 414) violates the excess-flow identity `e(1) = ∑ f_in - ∑ f_out
= 0`, whereas residual-accumulation `saturateSource` preserves `e(1) = 0`. -/
theorem dynamic_source_overwrite_breaks_excess_identity :
    let f : Pseudoflow saturatedThreePath :=
      { toFun u v := match u.val, v.val with | 0, 1 => 5 | 1, 2 => 5 | _, _ => 0
        le_cap u v := by fin_cases u <;> fin_cases v <;> decide }
    let g := saturateSource
      (clampedResidualState saturatedThreePath saturatedThreePath.cap f).reconstructFlow
    g.excess 1 = 0 ∧ (saturatedThreePath.cap 0 1 : ℤ) ≠ g.excess 1 := by
  decide

end Papers.arxiv_2511_01235
