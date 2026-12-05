module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen Thomas, Tarun Rambha, "A
   Branch-and-Cut Algorithm for the Optimal Design of Parking Lots with One-way and Two-way
   Lanes", arXiv:2506.09961v3, https://arxiv.org/abs/2506.09961, DOI:
   https://doi.org/10.1016/j.trb.2026.103587. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_09961.BendersTwoWayEquiv
public import Papers.arxiv_2506_09961.OneWayBranchCut
public import Papers.arxiv_2506_09961.OneWayIntegrality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Way Valid Inequalities, `F^{CCC}_{1W}`, and Upper-Bound Flow Connectivity

This module formalizes Proposition 4, formulation `F^{CCC}_{1W}`, forward Theorem 2 implications,
and the upper-bound-only connectivity formulation `F^{flow, ub}_{1W}` from Thomas and Rambha
(2026), *A Branch-and-Cut Algorithm for the Optimal Design of Parking Lots with One-way and
Two-way Lanes* (`arXiv:2506.09961v3`), proved under standard Lean axioms (Appendix A one-way
Benders subproblems, dual cones, weak duality, and dual rays live in
`Papers.arxiv_2506_09961.BendersOneWayDual`, and extreme-ray, simplified-cut, and sharp
repaired Theorem 2 equivalences live in `Papers.arxiv_2506_09961.BendersOneWayEquiv`):

- **Proposition 4 (`prop:1w_aggregate`, `main_v3.tex:1001–1022`)**: aggregate one-way edge-cut
  inequalities (`GridLot.OneWayAggregateEntranceCut`, `GridLot.OneWayAggregateExitCut`) derived
  from flow conservation `(6)` and `(17)` together with `GridLot.OneWayFlowUpperBound`
  (`f ≤ M z`, giving `(36)–(37)`), and contrapositive derivation of `(34)–(35)`
  (`GridLot.proposition4_oneWayEdgeCuts_of_flow`).
- **Formulation `F^{CCC}_{1W}` (`main_v3.tex:1024–1032`)**: all strengthened entrance and exit
  edge-cut inequalities `(38)–(39)` (`GridLot.OneWayAllStrongEntranceCuts`,
  `GridLot.OneWayAllStrongExitCuts`), full `F^{CCC}_{1W}` feasibility (`GridLot.OneWayCCCFeasible`,
  `GridLot.OneWayCCCFeasibleLit`), exact equivalence with `OneWayBranchCutFeasible`
  (`GridLot.oneWayCCCFeasible_iff_branchCutFeasible`), and forward inclusion from
  `OneWayMIPFeasible` (`GridLot.oneWayMIPFeasible_implies_oneWayCCCFeasible`).
- **Upper-bound-only connectivity (`main_v3.tex:1460–1526`)**: `GridLot.OneWayConnectivityUB` and
  `GridLot.OneWayMIPUBFeasible` / `GridLot.OneWayMIPUBFeasibleLit` (`F^{flow, ub}_{1W}`), together
  with Proposition 4 corollaries.

## Formalization Notes

Theorem 2 (`main_v3.tex:1460–1462`) drops the lower bounds `z ≤ f` and `z ≤ g` from `(22)–(23)`
when forming the Appendix A Benders subproblems (`main_v3.tex:1469, 1490`). The sharp repaired
Theorem 2 (`Papers.arxiv_2506_09961.BendersOneWayEquiv`) establishes exact equivalence between
`F^{flow, ub}_{1W}` (`GridLot.OneWayMIPUBFeasible`) and `F^{CCC}_{1W}`
(`GridLot.OneWayCCCFeasible`).
-/

public section

namespace Papers.arxiv_2506_09961

open Finset Relation TauCeti

namespace GridLot

section Helpers

variable {μ ν : ℕ}

/-- Express `TauCeti.arrowSum` over the driving digraph as a filtered sum over `L.gridArcs`. -/
lemma arrowSum_eq_sum_gridArcs {L : GridLot μ ν}
    (h : (Fin μ × Fin ν) × (Fin μ × Fin ν) → ℝ) (A B : Finset (Fin μ × Fin ν)) :
    TauCeti.arrowSum
        (fun u v (_ : L.driveDigraph.AdjHom u v) ↦ h (u, v) :
          TauCeti.Assignment L.driveDigraph.AdjHom ℝ)
        A B =
      ∑ e ∈ L.gridArcs with e.1 ∈ A ∧ e.2 ∈ B, h e := by
  classical
  rw [TauCeti.arrowSum_def]
  calc
    ∑ a ∈ A, ∑ b ∈ B, ∑ _e : L.driveDigraph.AdjHom a b, h (a, b) =
        ∑ a ∈ A, ∑ b ∈ B, if (a, b) ∈ L.gridArcs then h (a, b) else 0 := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hadj : L.driveDigraph.Adj a b
      · rw [ite_eq_left (mem_gridArcs.mpr hadj)]
        have hu : (Finset.univ : Finset (L.driveDigraph.AdjHom a b)) = {PLift.up hadj} := by
          ext ⟨_⟩; simp
        rw [hu, Finset.sum_singleton]
      · rw [ite_eq_right (fun hm ↦ hadj (mem_gridArcs.mp hm))]
        have hu : (Finset.univ : Finset (L.driveDigraph.AdjHom a b)) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun ⟨e⟩ _ ↦ hadj e
        rw [hu, Finset.sum_empty]
    _ = ∑ p ∈ A ×ˢ B, if p ∈ L.gridArcs then h p else 0 := by
      rw [← Finset.sum_product A B (fun p ↦ if p ∈ L.gridArcs then h p else 0)]
    _ = ∑ p ∈ (A ×ˢ B).filter (· ∈ L.gridArcs), h p := by rw [Finset.sum_filter]
    _ = ∑ e ∈ L.gridArcs with e.1 ∈ A ∧ e.2 ∈ B, h e := by
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext e; simp only [Finset.mem_filter, Finset.mem_product, and_comm]

/-- Contrapositive extraction of a pointwise binary edge cut `y_{m} ≤ ∑_{e ∈ E} z_{e}` from an
aggregate cut `∑_{u ∈ S} y_{u} ≤ ∑_{e ∈ E} M z_{e}`. -/
lemma contrapositive_edgeCut_step {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} {M : ℝ} (hb : L.BinaryLayout vars) (hbz : L.BinaryDirection z)
    {S : Finset (Fin μ × Fin ν)} {E : Finset ((Fin μ × Fin ν) × (Fin μ × Fin ν))}
    (hEA : E ⊆ L.gridArcs) (hagg : ∑ u ∈ S, vars.y u ≤ ∑ e ∈ E, M * z.dir e)
    (hSD : S ⊆ L.validDrive) {m : Fin μ × Fin ν} (hm : m ∈ S) :
    vars.y m ≤ ∑ e ∈ E, z.dir e := by
  have hbin := ((L.binaryLayout_def vars).mp hb).2.2
  have hnn_y := ((L.nonnegLayout_def vars).mp hb.nonneg).2.2
  have hbz' := (L.binaryDirection_def z).mp hbz
  have hnn_z : ∀ e ∈ E, 0 ≤ z.dir e := fun e he ↦ (hbz.bounds (hEA he)).1
  by_contra hlt; push Not at hlt
  have hm1 : vars.y m = 1 := by
    have hs := Finset.sum_nonneg hnn_z
    rcases hbin m (hSD hm) with h0 | h1 <;> [linarith; exact h1]
  have hz0 : ∀ e ∈ E, z.dir e = 0 := fun e he ↦ by
    rcases hbz' e (hEA he) with h0 | h1
    · exact h0
    · exfalso; linarith [Finset.single_le_sum hnn_z he]
  have hrhs0 : ∑ e ∈ E, M * z.dir e = 0 := Finset.sum_eq_zero fun e he ↦ by rw [hz0 e he, mul_zero]
  have hlhs1 : 1 ≤ ∑ u ∈ S, vars.y u := by
    rw [← hm1]; exact Finset.single_le_sum (fun u hu ↦ hnn_y u (hSD hu)) hm
  linarith

end Helpers

/-! ### 1. Proposition 4: Aggregate one-way edge cuts and valid inequalities `(34)–(35)` -/

section Proposition4

variable {μ ν : ℕ} (L : GridLot μ ν)

/-- Upper-bound directionality coupling `f_{e} ≤ M z_{e}` on all grid arcs `e ∈ A`
(dropping the lower bound `z ≤ f` from `(22)`). -/
def OneWayFlowUpperBound (f : FlowAssignment μ ν) (z : DirectionAssignment μ ν)
    (M : ℝ := L.defaultBigM) : Prop :=
  ∀ e ∈ L.gridArcs, f.flow e ≤ M * z.dir e

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayFlowUpperBound`. -/
lemma oneWayFlowUpperBound_def (f : FlowAssignment μ ν) (z : DirectionAssignment μ ν)
    (M : ℝ := L.defaultBigM) :
    L.OneWayFlowUpperBound f z M ↔ ∀ e ∈ L.gridArcs, f.flow e ≤ M * z.dir e := Iff.rfl

/-- Two-sided entry direction bounds `(22)` imply `OneWayFlowUpperBound`. -/
lemma OneWayFlowDirectionBounds.toUpperBound {L : GridLot μ ν} {f : FlowAssignment μ ν}
    {z : DirectionAssignment μ ν} {M : ℝ} (h : L.OneWayFlowDirectionBounds f z M) :
    L.OneWayFlowUpperBound f z M := by
  rw [L.oneWayFlowUpperBound_def f z M]; rw [L.oneWayFlowDirectionBounds_def f z M] at h
  exact fun e he ↦ (h e he).2

/-- Two-sided exit direction bounds `(23)` imply `OneWayFlowUpperBound`. -/
lemma OneWayExitDirectionBounds.toUpperBound {L : GridLot μ ν} {g : FlowAssignment μ ν}
    {z : DirectionAssignment μ ν} {M : ℝ} (h : L.OneWayExitDirectionBounds g z M) :
    L.OneWayFlowUpperBound g z M := by
  rw [L.oneWayFlowUpperBound_def g z M]; rw [L.oneWayExitDirectionBounds_def g z M] at h
  exact fun e he ↦ (h e he).2

/-- Aggregate one-way entrance edge cut (`(36)`, `eq:aggregate_vi_1w_a`, `main_v3.tex:1011`):
`∑_{m ∈ D \ W} y_{m} ≤ ∑_{e ∈ A : e.1 ∈ D \ W, e.2 ∈ W} M z_{e}`. -/
def OneWayAggregateEntranceCut (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν)
    (M : ℝ) (W : Finset (Fin μ × Fin ν)) : Prop :=
  ∑ m ∈ L.validDrive \ W, vars.y m ≤
    ∑ e ∈ L.gridArcs with e.1 ∈ L.validDrive \ W ∧ e.2 ∈ W, M * z.dir e

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayAggregateEntranceCut`. -/
lemma oneWayAggregateEntranceCut_def (vars : LayoutAssignment μ ν)
    (z : DirectionAssignment μ ν) (M : ℝ) (W : Finset (Fin μ × Fin ν)) :
    L.OneWayAggregateEntranceCut vars z M W ↔
      ∑ m ∈ L.validDrive \ W, vars.y m ≤
        ∑ e ∈ L.gridArcs with e.1 ∈ L.validDrive \ W ∧ e.2 ∈ W, M * z.dir e := Iff.rfl

/-- Aggregate one-way exit edge cut (`(37)`, `eq:aggregate_vi_1w_b`, `main_v3.tex:1019`):
`∑_{m ∈ D \ W} y_{m} ≤ ∑_{e ∈ A : e.1 ∈ W, e.2 ∈ D \ W} M z_{e}`. -/
def OneWayAggregateExitCut (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν)
    (M : ℝ) (W : Finset (Fin μ × Fin ν)) : Prop :=
  ∑ m ∈ L.validDrive \ W, vars.y m ≤
    ∑ e ∈ L.gridArcs with e.1 ∈ W ∧ e.2 ∈ L.validDrive \ W, M * z.dir e

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayAggregateExitCut`. -/
lemma oneWayAggregateExitCut_def (vars : LayoutAssignment μ ν)
    (z : DirectionAssignment μ ν) (M : ℝ) (W : Finset (Fin μ × Fin ν)) :
    L.OneWayAggregateExitCut vars z M W ↔
      ∑ m ∈ L.validDrive \ W, vars.y m ≤
        ∑ e ∈ L.gridArcs with e.1 ∈ W ∧ e.2 ∈ L.validDrive \ W, M * z.dir e := Iff.rfl

/-- **Proposition 4 (`prop:1w_aggregate`, entrance cut `eq:aggregate_vi_1w_a`)**: summing `(6)`
over `W' = D \ W`, dropping nonnegative incoming flows, and applying `f ≤ M z` yields the
aggregate entrance edge cut `(36)` for any `W ∈ 𝒲_{pq}`. -/
theorem oneWayAggregateEntranceCut_of_flow {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    {W : Finset (Fin μ × Fin ν)} (hW : L.IsOneWayPartition L.entrance W)
    (horig : L.TwoWayFlowOrigin vars f) (hbound : L.OneWayFlowUpperBound f z M)
    (hnn : L.FlowNonneg f) : L.OneWayAggregateEntranceCut vars z M W := by
  classical
  rw [oneWayAggregateEntranceCut_def]
  obtain ⟨_, hentW, _⟩ := (L.isOneWayPartition_def L.entrance W).mp hW
  have horig' := (L.twoWayFlowOrigin_def vars f).mp horig
  have hbound' := (L.oneWayFlowUpperBound_def f z M).mp hbound
  have hnn' := (L.flowNonneg_def f).mp hnn
  let W' := L.validDrive \ W
  have hlhs_eq : ∑ m ∈ W', vars.y m =
      TauCeti.arrowSum (L.toGridAssignment f) W' W'ᶜ -
        TauCeti.arrowSum (L.toGridAssignment f) W'ᶜ W' := by
    have hsum_y : ∑ m ∈ W', vars.y m = ∑ m ∈ W', -TauCeti.excessAt (L.toGridAssignment f) m := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_sdiff : m ∈ L.validDrive \ {L.entrance} := Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp hm).1, fun hmem ↦
          (Finset.mem_sdiff.mp hm).2 (Finset.mem_singleton.mp hmem ▸ hentW)⟩
      rw [excessAt_toGridAssignment, ← horig' m hm_sdiff]; ring
    rw [hsum_y, Finset.sum_neg_distrib, TauCeti.sum_excessAt_eq_arrowSum_sub]; ring
  have hin_nn : 0 ≤ TauCeti.arrowSum (L.toGridAssignment f) W'ᶜ W' :=
    TauCeti.arrowSum_nonneg (fun u v e ↦ hnn' (u, v) (mem_gridArcs.mpr e.down)) W'ᶜ W'
  have harcs_eq : L.gridArcs.filter (fun e ↦ e.1 ∈ W' ∧ e.2 ∈ W'ᶜ) =
      L.gridArcs.filter (fun e ↦ e.1 ∈ W' ∧ e.2 ∈ W) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_compl, W']
    refine ⟨fun ⟨he, h1, h2⟩ ↦ ⟨he, h1, by
        by_contra h2W
        exact h2 (Finset.mem_sdiff.mpr ⟨(driveDigraph_adj.mp (mem_gridArcs.mp he)).2.1, h2W⟩)⟩,
      fun ⟨he, h1, h2⟩ ↦ ⟨he, h1, fun hm ↦ (Finset.mem_sdiff.mp hm).2 h2⟩⟩
  have harrow_eq : TauCeti.arrowSum (L.toGridAssignment f) W' W'ᶜ =
      ∑ e ∈ L.gridArcs with e.1 ∈ W' ∧ e.2 ∈ W, f.flow e := by
    change TauCeti.arrowSum
      (fun u v (_ : L.driveDigraph.AdjHom u v) ↦ f.flow (u, v) :
        TauCeti.Assignment L.driveDigraph.AdjHom ℝ) W' W'ᶜ = _
    rw [arrowSum_eq_sum_gridArcs (L := L) f.flow W' W'ᶜ, harcs_eq]
  have hsum_le : ∑ e ∈ L.gridArcs with e.1 ∈ W' ∧ e.2 ∈ W, f.flow e ≤
      ∑ e ∈ L.gridArcs with e.1 ∈ W' ∧ e.2 ∈ W, M * z.dir e :=
    Finset.sum_le_sum fun e he ↦ hbound' e (Finset.mem_filter.mp he).1
  linarith

/-- **Proposition 4 (`prop:1w_aggregate`, exit cut `eq:aggregate_vi_1w_b`)**: summing `(17)` over
`W' = D \ W`, dropping nonnegative outgoing flows, and applying `g ≤ M z` yields the aggregate
exit edge cut `(37)` for any `W ∈ 𝒲_{rs}`. -/
theorem oneWayAggregateExitCut_of_flow {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    {W : Finset (Fin μ × Fin ν)} (hW : L.IsOneWayPartition L.exit W)
    (horig : L.OneWayExitOrigin vars g) (hbound : L.OneWayFlowUpperBound g z M)
    (hnn : L.FlowNonneg g) : L.OneWayAggregateExitCut vars z M W := by
  classical
  rw [oneWayAggregateExitCut_def]
  obtain ⟨_, hexitW, _⟩ := (L.isOneWayPartition_def L.exit W).mp hW
  have horig' := (L.oneWayExitOrigin_def vars g).mp horig
  have hbound' := (L.oneWayFlowUpperBound_def g z M).mp hbound
  have hnn' := (L.flowNonneg_def g).mp hnn
  let W' := L.validDrive \ W
  have hlhs_eq : ∑ m ∈ W', vars.y m =
      TauCeti.arrowSum (L.toGridAssignment g) W'ᶜ W' -
        TauCeti.arrowSum (L.toGridAssignment g) W' W'ᶜ := by
    have hsum_y : ∑ m ∈ W', vars.y m = ∑ m ∈ W', TauCeti.excessAt (L.toGridAssignment g) m := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_sdiff : m ∈ L.validDrive \ {L.exit} := Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp hm).1, fun hmem ↦
          (Finset.mem_sdiff.mp hm).2 (Finset.mem_singleton.mp hmem ▸ hexitW)⟩
      rw [excessAt_toGridAssignment, horig' m hm_sdiff]
    rw [hsum_y, TauCeti.sum_excessAt_eq_arrowSum_sub]
  have hout_nn : 0 ≤ TauCeti.arrowSum (L.toGridAssignment g) W' W'ᶜ :=
    TauCeti.arrowSum_nonneg (fun u v e ↦ hnn' (u, v) (mem_gridArcs.mpr e.down)) W' W'ᶜ
  have harcs_eq : L.gridArcs.filter (fun e ↦ e.1 ∈ W'ᶜ ∧ e.2 ∈ W') =
      L.gridArcs.filter (fun e ↦ e.1 ∈ W ∧ e.2 ∈ W') := by
    ext e; simp only [Finset.mem_filter, Finset.mem_compl, W']
    refine ⟨fun ⟨he, h1, h2⟩ ↦ ⟨he, by
        by_contra h1W
        exact h1 (Finset.mem_sdiff.mpr ⟨(driveDigraph_adj.mp (mem_gridArcs.mp he)).1, h1W⟩),
      h2⟩,
      fun ⟨he, h1, h2⟩ ↦ ⟨he, fun hm ↦ (Finset.mem_sdiff.mp hm).2 h1, h2⟩⟩
  have harrow_eq : TauCeti.arrowSum (L.toGridAssignment g) W'ᶜ W' =
      ∑ e ∈ L.gridArcs with e.1 ∈ W ∧ e.2 ∈ W', g.flow e := by
    change TauCeti.arrowSum
      (fun u v (_ : L.driveDigraph.AdjHom u v) ↦ g.flow (u, v) :
        TauCeti.Assignment L.driveDigraph.AdjHom ℝ) W'ᶜ W' = _
    rw [arrowSum_eq_sum_gridArcs (L := L) g.flow W'ᶜ W', harcs_eq]
  have hsum_le : ∑ e ∈ L.gridArcs with e.1 ∈ W ∧ e.2 ∈ W', g.flow e ≤
      ∑ e ∈ L.gridArcs with e.1 ∈ W ∧ e.2 ∈ W', M * z.dir e :=
    Finset.sum_le_sum fun e he ↦ hbound' e (Finset.mem_filter.mp he).1
  linarith

/-- **Proposition 4 (`prop:1w_aggregate`, `main_v3.tex:1001–1022`)**: on binary `(vars, z)`, any
flow pair `(f, g)` satisfying `(6)`, `(17)`, `f, g ≥ 0`, and upper bounds `f ≤ M z`, `g ≤ M z`
satisfies both one-way edge-cut constraints `(34)–(35)`. -/
theorem proposition4_oneWayEdgeCuts_of_flow {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (hb : L.BinaryLayout vars) (hbz : L.BinaryDirection z)
    (hf_orig : L.TwoWayFlowOrigin vars f) (hf_ub : L.OneWayFlowUpperBound f z M)
    (hf_nn : L.FlowNonneg f) (hg_orig : L.OneWayExitOrigin vars g)
    (hg_ub : L.OneWayFlowUpperBound g z M) (hg_nn : L.FlowNonneg g) :
    L.OneWayEntranceEdgeCut vars z ∧ L.OneWayExitEdgeCut vars z := by
  refine ⟨?_, ?_⟩
  · rw [oneWayEntranceEdgeCut_def]; intro W hW m hm
    exact contrapositive_edgeCut_step hb hbz (Finset.filter_subset _ _)
      ((L.oneWayAggregateEntranceCut_def vars z M W).mp
        (oneWayAggregateEntranceCut_of_flow hW hf_orig hf_ub hf_nn)) Finset.sdiff_subset hm
  · rw [oneWayExitEdgeCut_def]; intro W hW m hm
    exact contrapositive_edgeCut_step hb hbz (Finset.filter_subset _ _)
      ((L.oneWayAggregateExitCut_def vars z M W).mp
        (oneWayAggregateExitCut_of_flow hW hg_orig hg_ub hg_nn)) Finset.sdiff_subset hm

/-- Corollary of Proposition 4 for literal one-way MIP feasibility (`OneWayMIPFeasibleLit`). -/
theorem proposition4_oneWayEdgeCuts_of_mipLit {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (hmip : L.OneWayMIPFeasibleLit vars f g z M) :
    L.OneWayEntranceEdgeCut vars z ∧ L.OneWayExitEdgeCut vars z := by
  obtain ⟨-, -, hconn, -, hb⟩ := (L.oneWayMIPFeasibleLit_def vars f g z M).mp hmip
  rcases (L.oneWayConnectivity_def vars f g z M).mp hconn with
    ⟨hf_orig, -, hf_nn, -, hg_orig, hg_nn, hfz, hgz, -, -, -, hbz⟩
  exact proposition4_oneWayEdgeCuts_of_flow hb hbz hf_orig hfz.toUpperBound hf_nn
    hg_orig hgz.toUpperBound hg_nn

/-- Corollary of Proposition 4 for repaired one-way MIP feasibility (`OneWayMIPFeasible`). -/
theorem proposition4_oneWayEdgeCuts_of_mip {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (hmip : L.OneWayMIPFeasible vars f g z M) :
    L.OneWayEntranceEdgeCut vars z ∧ L.OneWayExitEdgeCut vars z :=
  proposition4_oneWayEdgeCuts_of_mipLit hmip.toLit

end Proposition4

/-! ### 2. Formulation `F^{CCC}_{1W}` (`main_v3.tex:1024–1032`) -/

section OneWayCCC

variable {μ ν : ℕ} (L : GridLot μ ν)

/-- All strengthened one-way entrance edge-cut inequalities
(`(38)`, `eq:cutconstraint_entrance_strengthened`, `main_v3.tex:1030`). -/
def OneWayAllStrongEntranceCuts (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν) :
    Prop :=
  ∀ W : Finset (Fin μ × Fin ν), L.IsOneWayPartition L.entrance W →
    ∀ m ∈ L.validDrive \ W, ∀ u ∈ L.invDriveCut m (L.validDrive \ W),
      L.StrongOneWayEntranceEdgeCut vars z W m u

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayAllStrongEntranceCuts`. -/
lemma oneWayAllStrongEntranceCuts_def (vars : LayoutAssignment μ ν)
    (z : DirectionAssignment μ ν) :
    L.OneWayAllStrongEntranceCuts vars z ↔
      ∀ W : Finset (Fin μ × Fin ν), L.IsOneWayPartition L.entrance W →
        ∀ m ∈ L.validDrive \ W, ∀ u ∈ L.invDriveCut m (L.validDrive \ W),
          L.StrongOneWayEntranceEdgeCut vars z W m u := Iff.rfl

/-- All strengthened one-way exit edge-cut inequalities (`(39)`,
`eq:cutconstraint_exit_strengthened`, `main_v3.tex:1031`). -/
def OneWayAllStrongExitCuts (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν) :
    Prop :=
  ∀ W : Finset (Fin μ × Fin ν), L.IsOneWayPartition L.exit W →
    ∀ m ∈ L.validDrive \ W, ∀ u ∈ L.invDriveCut m (L.validDrive \ W),
      L.StrongOneWayExitEdgeCut vars z W m u

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayAllStrongExitCuts`. -/
lemma oneWayAllStrongExitCuts_def (vars : LayoutAssignment μ ν)
    (z : DirectionAssignment μ ν) :
    L.OneWayAllStrongExitCuts vars z ↔
      ∀ W : Finset (Fin μ × Fin ν), L.IsOneWayPartition L.exit W →
        ∀ m ∈ L.validDrive \ W, ∀ u ∈ L.invDriveCut m (L.validDrive \ W),
          L.StrongOneWayExitEdgeCut vars z W m u := Iff.rfl

/-- Literal feasibility predicate for `F^{CCC}_{1W}` (`main_v3.tex:1026–1032`, omitting `(1)`). -/
def OneWayCCCFeasibleLit (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν) : Prop :=
  L.SinglePurposeDisagg vars ∧ L.Accessible vars ∧ L.OneWayDirectionTail vars z ∧
    L.OneWayDirectionHead vars z ∧ L.OneWayAntiParallel z ∧ L.FixedOneWayDrive vars ∧
    L.BinaryDirection z ∧ L.BinaryLayout vars ∧ L.OneWayAllStrongEntranceCuts vars z ∧
    L.OneWayAllStrongExitCuts vars z

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayCCCFeasibleLit`. -/
lemma oneWayCCCFeasibleLit_def (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν) :
    L.OneWayCCCFeasibleLit vars z ↔
      L.SinglePurposeDisagg vars ∧ L.Accessible vars ∧ L.OneWayDirectionTail vars z ∧
        L.OneWayDirectionHead vars z ∧ L.OneWayAntiParallel z ∧ L.FixedOneWayDrive vars ∧
        L.BinaryDirection z ∧ L.BinaryLayout vars ∧ L.OneWayAllStrongEntranceCuts vars z ∧
        L.OneWayAllStrongExitCuts vars z := Iff.rfl

/-- Repaired feasibility predicate for `F^{CCC}_{1W}` including single-purpose `(1)`. -/
def OneWayCCCFeasible (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν) : Prop :=
  L.SinglePurpose vars ∧ L.Accessible vars ∧ L.OneWayDirectionTail vars z ∧
    L.OneWayDirectionHead vars z ∧ L.OneWayAntiParallel z ∧ L.FixedOneWayDrive vars ∧
    L.BinaryDirection z ∧ L.BinaryLayout vars ∧ L.OneWayAllStrongEntranceCuts vars z ∧
    L.OneWayAllStrongExitCuts vars z

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayCCCFeasible`. -/
lemma oneWayCCCFeasible_def (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν) :
    L.OneWayCCCFeasible vars z ↔
      L.SinglePurpose vars ∧ L.Accessible vars ∧ L.OneWayDirectionTail vars z ∧
        L.OneWayDirectionHead vars z ∧ L.OneWayAntiParallel z ∧ L.FixedOneWayDrive vars ∧
        L.BinaryDirection z ∧ L.BinaryLayout vars ∧ L.OneWayAllStrongEntranceCuts vars z ∧
        L.OneWayAllStrongExitCuts vars z := Iff.rfl

/-- Sound `F^{CCC}_{1W}` feasibility implies literal `F^{CCC}_{1W}` feasibility. -/
lemma OneWayCCCFeasible.toLit {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} (h : L.OneWayCCCFeasible vars z) :
    L.OneWayCCCFeasibleLit vars z := by
  rw [L.oneWayCCCFeasible_def vars z] at h; rw [L.oneWayCCCFeasibleLit_def vars z]
  exact ⟨((L.singlePurpose_def vars).mp h.1).2, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2⟩

/-- Equivalence between all strengthened entrance cuts `(38)`
(`eq:cutconstraint_entrance_strengthened`) and `(34)` (`OneWayEntranceEdgeCut`) under
`(3)–(5), (12)–(14), (28)` and `0 < L.driveWidth`. -/
theorem oneWayAllStrongEntranceCuts_iff_edgeCut {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} (hw : 0 < L.driveWidth)
    (hsp : L.SinglePurposeDisagg vars) (hacc : L.Accessible vars) (hb : L.BinaryLayout vars)
    (hbz : L.BinaryDirection z) :
    L.OneWayAllStrongEntranceCuts vars z ↔ L.OneWayEntranceEdgeCut vars z := by
  have hnn := (L.nonnegLayout_def vars).mp hb.nonneg
  constructor
  · intro hstrong; rw [oneWayAllStrongEntranceCuts_def] at hstrong; rw [oneWayEntranceEdgeCut_def]
    intro W hW m hm
    have hm_inv : m ∈ L.invDriveCut m (L.validDrive \ W) := mem_invDriveCut.mpr
      ⟨mem_invDrive.mpr ⟨(Finset.mem_sdiff.mp hm).1,
        by rw [driveCells_def]; exact self_mem_rectCells hw hw⟩, hm⟩
    have hs := (L.strongOneWayEntranceEdgeCut_def vars z W m m).mp (hstrong W hW m hm m hm_inv)
    have h0_nn : 0 ≤ ∑ k ∈ L.invPark0Cut m (L.validDrive \ W), vars.x0 k :=
      Finset.sum_nonneg fun k hk ↦ hnn.1 k (mem_invPark0.mp (mem_invPark0Cut.mp hk).1).1
    have h90_nn : 0 ≤ ∑ k ∈ L.invPark90Cut m (L.validDrive \ W), vars.x90 k :=
      Finset.sum_nonneg fun k hk ↦ hnn.2.1 k (mem_invPark90.mp (mem_invPark90Cut.mp hk).1).1
    linarith
  · intro hcut; rw [oneWayAllStrongEntranceCuts_def]; intro W hW m hm u hu
    have hm_unb : m ∈ Finset.univ \ L.blocked := Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ m, notMem_blocked_of_mem_invDrive (mem_invDrive.mpr
        ⟨(Finset.mem_sdiff.mp hm).1, by rw [driveCells_def]; exact self_mem_rectCells hw hw⟩)⟩
    exact strongOneWayEntranceEdgeCut_valid hsp hacc hb hbz hcut hW hm_unb hu

/-- Equivalence between all strengthened exit cuts `(39)` (`eq:cutconstraint_exit_strengthened`)
and `(35)` (`OneWayExitEdgeCut`) under `(3)–(5), (12)–(14), (28)` and `0 < L.driveWidth`. -/
theorem oneWayAllStrongExitCuts_iff_edgeCut {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} (hw : 0 < L.driveWidth)
    (hsp : L.SinglePurposeDisagg vars) (hacc : L.Accessible vars) (hb : L.BinaryLayout vars)
    (hbz : L.BinaryDirection z) :
    L.OneWayAllStrongExitCuts vars z ↔ L.OneWayExitEdgeCut vars z := by
  have hnn := (L.nonnegLayout_def vars).mp hb.nonneg
  constructor
  · intro hstrong; rw [oneWayAllStrongExitCuts_def] at hstrong; rw [oneWayExitEdgeCut_def]
    intro W hW m hm
    have hm_inv : m ∈ L.invDriveCut m (L.validDrive \ W) := mem_invDriveCut.mpr
      ⟨mem_invDrive.mpr ⟨(Finset.mem_sdiff.mp hm).1,
        by rw [driveCells_def]; exact self_mem_rectCells hw hw⟩, hm⟩
    have hs := (L.strongOneWayExitEdgeCut_def vars z W m m).mp (hstrong W hW m hm m hm_inv)
    have h0_nn : 0 ≤ ∑ k ∈ L.invPark0Cut m (L.validDrive \ W), vars.x0 k :=
      Finset.sum_nonneg fun k hk ↦ hnn.1 k (mem_invPark0.mp (mem_invPark0Cut.mp hk).1).1
    have h90_nn : 0 ≤ ∑ k ∈ L.invPark90Cut m (L.validDrive \ W), vars.x90 k :=
      Finset.sum_nonneg fun k hk ↦ hnn.2.1 k (mem_invPark90.mp (mem_invPark90Cut.mp hk).1).1
    linarith
  · intro hcut; rw [oneWayAllStrongExitCuts_def]; intro W hW m hm u hu
    have hm_unb : m ∈ Finset.univ \ L.blocked := Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ m, notMem_blocked_of_mem_invDrive (mem_invDrive.mpr
        ⟨(Finset.mem_sdiff.mp hm).1, by rw [driveCells_def]; exact self_mem_rectCells hw hw⟩)⟩
    exact strongOneWayExitEdgeCut_valid hsp hacc hb hbz hcut hW hm_unb hu

/-- Exact equivalence between repaired `F^{CCC}_{1W}` (`OneWayCCCFeasible`) and
`OneWayBranchCutFeasible` under `0 < L.driveWidth`. -/
theorem oneWayCCCFeasible_iff_branchCutFeasible {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} (hw : 0 < L.driveWidth) :
    L.OneWayCCCFeasible vars z ↔ L.OneWayBranchCutFeasible vars z := by
  rw [oneWayCCCFeasible_def, oneWayBranchCutFeasible_def]
  constructor
  · rintro ⟨hsp, hacc, hzt, hzh, hanti, hfix, hbz, hb, hsent, hsexit⟩
    have hsp_d := ((L.singlePurpose_def vars).mp hsp).2
    exact ⟨hsp, hacc, hzt, hzh, hanti, hfix, hbz, hb,
      (oneWayAllStrongEntranceCuts_iff_edgeCut hw hsp_d hacc hb hbz).mp hsent,
      (oneWayAllStrongExitCuts_iff_edgeCut hw hsp_d hacc hb hbz).mp hsexit⟩
  · rintro ⟨hsp, hacc, hzt, hzh, hanti, hfix, hbz, hb, hcut1, hcut2⟩
    have hsp_d := ((L.singlePurpose_def vars).mp hsp).2
    exact ⟨hsp, hacc, hzt, hzh, hanti, hfix, hbz, hb,
      (oneWayAllStrongEntranceCuts_iff_edgeCut hw hsp_d hacc hb hbz).mpr hcut1,
      (oneWayAllStrongExitCuts_iff_edgeCut hw hsp_d hacc hb hbz).mpr hcut2⟩

/-- Exact equivalence between literal `F^{CCC}_{1W}` (`OneWayCCCFeasibleLit`) and
`OneWayBranchCutFeasibleLit` under `0 < L.driveWidth`. -/
theorem oneWayCCCFeasibleLit_iff_branchCutFeasibleLit {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {z : DirectionAssignment μ ν} (hw : 0 < L.driveWidth) :
    L.OneWayCCCFeasibleLit vars z ↔ L.OneWayBranchCutFeasibleLit vars z := by
  rw [oneWayCCCFeasibleLit_def, oneWayBranchCutFeasibleLit_def]
  constructor
  · rintro ⟨hsp, hacc, hzt, hzh, hanti, hfix, hbz, hb, hsent, hsexit⟩
    exact ⟨hsp, hacc, hzt, hzh, hanti, hfix, hbz, hb,
      (oneWayAllStrongEntranceCuts_iff_edgeCut hw hsp hacc hb hbz).mp hsent,
      (oneWayAllStrongExitCuts_iff_edgeCut hw hsp hacc hb hbz).mp hsexit⟩
  · rintro ⟨hsp, hacc, hzt, hzh, hanti, hfix, hbz, hb, hcut1, hcut2⟩
    exact ⟨hsp, hacc, hzt, hzh, hanti, hfix, hbz, hb,
      (oneWayAllStrongEntranceCuts_iff_edgeCut hw hsp hacc hb hbz).mpr hcut1,
      (oneWayAllStrongExitCuts_iff_edgeCut hw hsp hacc hb hbz).mpr hcut2⟩

/-- Forward direction of Theorem 2 (`main_v3.tex:1460–1462`): every literal flow-MIP feasible
solution `(vars, f, g, z)` satisfies literal `F^{CCC}_{1W}` feasibility. -/
theorem oneWayMIPFeasibleLit_implies_oneWayCCCFeasibleLit {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν}
    {M : ℝ} (hw : 0 < L.driveWidth) (hmip : L.OneWayMIPFeasibleLit vars f g z M) :
    L.OneWayCCCFeasibleLit vars z := by
  obtain ⟨hcut1, hcut2⟩ := proposition4_oneWayEdgeCuts_of_mipLit hmip
  obtain ⟨hsp, hacc, hconn, hfix, hb⟩ := (L.oneWayMIPFeasibleLit_def vars f g z M).mp hmip
  rcases (L.oneWayConnectivity_def vars f g z M).mp hconn with
    ⟨-, -, -, -, -, -, -, -, hzt, hzh, hanti, hbz⟩
  rw [oneWayCCCFeasibleLit_iff_branchCutFeasibleLit hw, oneWayBranchCutFeasibleLit_def]
  exact ⟨hsp, hacc, hzt, hzh, hanti, hfix, hbz, hb, hcut1, hcut2⟩

/-- Forward direction of Theorem 2 (`main_v3.tex:1460–1462`): every repaired flow-MIP feasible
solution `(vars, f, g, z)` satisfies repaired `F^{CCC}_{1W}` feasibility. -/
theorem oneWayMIPFeasible_implies_oneWayCCCFeasible {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν}
    {M : ℝ} (hw : 0 < L.driveWidth) (hmip : L.OneWayMIPFeasible vars f g z M) :
    L.OneWayCCCFeasible vars z := by
  obtain ⟨hcut1, hcut2⟩ := proposition4_oneWayEdgeCuts_of_mip hmip
  obtain ⟨hsp, hacc, hconn, hfix, hb⟩ := (L.oneWayMIPFeasible_def vars f g z M).mp hmip
  rcases (L.oneWayConnectivity_def vars f g z M).mp hconn with
    ⟨-, -, -, -, -, -, -, -, hzt, hzh, hanti, hbz⟩
  rw [oneWayCCCFeasible_iff_branchCutFeasible hw, oneWayBranchCutFeasible_def]
  exact ⟨hsp, hacc, hzt, hzh, hanti, hfix, hbz, hb, hcut1, hcut2⟩

end OneWayCCC

/-! ### 3. Upper-bound-only connectivity `F^{flow, ub}_{1W}` (`main_v3.tex:1465–1492`) -/

section OneWayMIPUB

variable {μ ν : ℕ} (L : GridLot μ ν)

/-- Upper-bound-only one-way flow and direction connectivity constraints matching the Appendix A
Benders subproblems (`main_v3.tex:1465–1492`), replacing `(22)–(23)` with `f ≤ M z` and
`g ≤ M z` (`OneWayFlowUpperBound`). -/
def OneWayConnectivityUB (vars : LayoutAssignment μ ν) (f g : FlowAssignment μ ν)
    (z : DirectionAssignment μ ν) (M : ℝ := L.defaultBigM) : Prop :=
  L.TwoWayFlowOrigin vars f ∧ L.TwoWayFlowDest vars f ∧ L.FlowNonneg f ∧
    L.OneWayExitDest vars g ∧ L.OneWayExitOrigin vars g ∧ L.FlowNonneg g ∧
    L.OneWayFlowUpperBound f z M ∧ L.OneWayFlowUpperBound g z M ∧
    L.OneWayDirectionTail vars z ∧ L.OneWayDirectionHead vars z ∧
    L.OneWayAntiParallel z ∧ L.BinaryDirection z

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayConnectivityUB`. -/
lemma oneWayConnectivityUB_def (vars : LayoutAssignment μ ν) (f g : FlowAssignment μ ν)
    (z : DirectionAssignment μ ν) (M : ℝ := L.defaultBigM) :
    L.OneWayConnectivityUB vars f g z M ↔
      L.TwoWayFlowOrigin vars f ∧ L.TwoWayFlowDest vars f ∧ L.FlowNonneg f ∧
        L.OneWayExitDest vars g ∧ L.OneWayExitOrigin vars g ∧ L.FlowNonneg g ∧
        L.OneWayFlowUpperBound f z M ∧ L.OneWayFlowUpperBound g z M ∧
        L.OneWayDirectionTail vars z ∧ L.OneWayDirectionHead vars z ∧
        L.OneWayAntiParallel z ∧ L.BinaryDirection z := Iff.rfl

/-- Full two-sided one-way connectivity `(22)–(23)` implies `OneWayConnectivityUB`. -/
lemma OneWayConnectivity.toUB {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (h : L.OneWayConnectivity vars f g z M) : L.OneWayConnectivityUB vars f g z M := by
  rw [L.oneWayConnectivity_def vars f g z M] at h; rw [L.oneWayConnectivityUB_def vars f g z M]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1.toUpperBound, h.2.2.2.2.2.2.2.1.toUpperBound,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Literal upper-bound-only one-way MIP feasibility `F^{flow, ub}_{1W}` (omitting `(1)`). -/
def OneWayMIPUBFeasibleLit (vars : LayoutAssignment μ ν) (f g : FlowAssignment μ ν)
    (z : DirectionAssignment μ ν) (M : ℝ := L.defaultBigM) : Prop :=
  L.SinglePurposeDisagg vars ∧ L.Accessible vars ∧ L.OneWayConnectivityUB vars f g z M ∧
    L.FixedOneWayDrive vars ∧ L.BinaryLayout vars

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayMIPUBFeasibleLit`. -/
lemma oneWayMIPUBFeasibleLit_def (vars : LayoutAssignment μ ν) (f g : FlowAssignment μ ν)
    (z : DirectionAssignment μ ν) (M : ℝ := L.defaultBigM) :
    L.OneWayMIPUBFeasibleLit vars f g z M ↔
      L.SinglePurposeDisagg vars ∧ L.Accessible vars ∧ L.OneWayConnectivityUB vars f g z M ∧
        L.FixedOneWayDrive vars ∧ L.BinaryLayout vars := Iff.rfl

/-- Repaired upper-bound-only one-way MIP feasibility `F^{flow, ub}_{1W}` including `(1)`. -/
def OneWayMIPUBFeasible (vars : LayoutAssignment μ ν) (f g : FlowAssignment μ ν)
    (z : DirectionAssignment μ ν) (M : ℝ := L.defaultBigM) : Prop :=
  L.SinglePurpose vars ∧ L.Accessible vars ∧ L.OneWayConnectivityUB vars f g z M ∧
    L.FixedOneWayDrive vars ∧ L.BinaryLayout vars

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayMIPUBFeasible`. -/
lemma oneWayMIPUBFeasible_def (vars : LayoutAssignment μ ν) (f g : FlowAssignment μ ν)
    (z : DirectionAssignment μ ν) (M : ℝ := L.defaultBigM) :
    L.OneWayMIPUBFeasible vars f g z M ↔
      L.SinglePurpose vars ∧ L.Accessible vars ∧ L.OneWayConnectivityUB vars f g z M ∧
        L.FixedOneWayDrive vars ∧ L.BinaryLayout vars := Iff.rfl

/-- Sound `F^{flow, ub}_{1W}` feasibility implies literal `F^{flow, ub}_{1W}` feasibility. -/
lemma OneWayMIPUBFeasible.toLit {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (h : L.OneWayMIPUBFeasible vars f g z M) : L.OneWayMIPUBFeasibleLit vars f g z M := by
  rw [L.oneWayMIPUBFeasible_def vars f g z M, L.singlePurpose_def vars] at h
  rw [L.oneWayMIPUBFeasibleLit_def vars f g z M]
  exact ⟨h.1.2, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Literal `F^{flow}_{1W}` feasibility implies literal `F^{flow, ub}_{1W}` feasibility. -/
lemma OneWayMIPFeasibleLit.toUB {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (h : L.OneWayMIPFeasibleLit vars f g z M) : L.OneWayMIPUBFeasibleLit vars f g z M := by
  rw [L.oneWayMIPFeasibleLit_def vars f g z M] at h
  rw [L.oneWayMIPUBFeasibleLit_def vars f g z M]
  exact ⟨h.1, h.2.1, h.2.2.1.toUB, h.2.2.2.1, h.2.2.2.2⟩

/-- Repaired `F^{flow}_{1W}` feasibility implies repaired `F^{flow, ub}_{1W}` feasibility. -/
lemma OneWayMIPFeasible.toUB {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (h : L.OneWayMIPFeasible vars f g z M) : L.OneWayMIPUBFeasible vars f g z M := by
  rw [L.oneWayMIPFeasible_def vars f g z M] at h; rw [L.oneWayMIPUBFeasible_def vars f g z M]
  exact ⟨h.1, h.2.1, h.2.2.1.toUB, h.2.2.2.1, h.2.2.2.2⟩

/-- Corollary of Proposition 4 for `OneWayMIPUBFeasibleLit`. -/
theorem proposition4_oneWayEdgeCuts_of_mipUBLit {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (hmip : L.OneWayMIPUBFeasibleLit vars f g z M) :
    L.OneWayEntranceEdgeCut vars z ∧ L.OneWayExitEdgeCut vars z := by
  obtain ⟨-, -, hconn, -, hb⟩ := (L.oneWayMIPUBFeasibleLit_def vars f g z M).mp hmip
  rcases (L.oneWayConnectivityUB_def vars f g z M).mp hconn with
    ⟨hf_orig, -, hf_nn, -, hg_orig, hg_nn, hf_ub, hg_ub, -, -, -, hbz⟩
  exact proposition4_oneWayEdgeCuts_of_flow hb hbz hf_orig hf_ub hf_nn hg_orig hg_ub hg_nn

/-- Corollary of Proposition 4 for `OneWayMIPUBFeasible`. -/
theorem proposition4_oneWayEdgeCuts_of_mipUB {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (hmip : L.OneWayMIPUBFeasible vars f g z M) :
    L.OneWayEntranceEdgeCut vars z ∧ L.OneWayExitEdgeCut vars z :=
  proposition4_oneWayEdgeCuts_of_mipUBLit hmip.toLit

end OneWayMIPUB

end GridLot

end Papers.arxiv_2506_09961
