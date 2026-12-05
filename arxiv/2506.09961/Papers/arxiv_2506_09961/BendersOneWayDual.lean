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

public import Papers.arxiv_2506_09961.BendersOneWay

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Way Entrance/Exit Symmetry, Benders Subproblems, Dual Cones, and Dual Rays

This module formalizes entrance/exit swap symmetry (`main_v3.tex:527`) and the Appendix A
one-way Benders subproblems, dual objectives, dual cones, weak duality, and dual rays `F₁`–`F₄`
(`main_v3.tex:1465–1515`) from Thomas and Rambha (2026) (`arXiv:2506.09961v3`), proved under
standard Lean axioms (extremality, simplified cuts, and repaired Theorem 2 live in
`Papers.arxiv_2506_09961.BendersOneWayEquiv`):

- **Swap symmetry (`main_v3.tex:527`)**: `GridLot.reverseLot`, `swapFlow`, `swapDir`, `swapDual`,
  `GridLot.reverseLot_stallCount`, `GridLot.reverseLot_oneWayConnectivity_iff`, and
  `GridLot.reverseLot_oneWayMIPFeasible_iff`.
- **Subproblems (`main_v3.tex:1467–1491`)**: `GridLot.OneWayEntranceBendersSubproblem`,
  `GridLot.OneWayExitBendersSubproblem`, `GridLot.oneWayEntranceBendersSubproblem_iff`,
  `GridLot.oneWayExitBendersSubproblem_iff`, `GridLot.oneWayBendersSubproblems_iff_connectivityUB`.
- **Duals & rays (`main_v3.tex:1474, 1496–1515`)**: `GridLot.oneWayEntranceDualObj`,
  `GridLot.oneWayExitDualObj`, `GridLot.OneWayExitDualCone`/`Lit`, weak duality, and
  `GridLot.oneWayExitDualRayF1`–`F4`.

## Formalization Notes

In Appendix A (`main_v3.tex:1501`), `eq:sp_dual_1w_8` omits `π_{kl}` on arcs `(exit, v)`, writing
`π_{rs} + ξ_{rs,kl} ≥ 0`. `GridLot.OneWayExitDualCone` encodes `π_{rs} + π_{kl} + ξ_{rs,kl} ≥ 0`,
while `GridLot.OneWayExitDualConeLit` records the literal source text.
-/

public section

namespace Papers.arxiv_2506_09961

open Finset Relation TauCeti

namespace GridLot

section BendersOneWayDual

variable {μ ν : ℕ}

/-! ### 1. Entrance/exit reversal symmetry (`main_v3.tex:527`) -/

/-- Reverse entrance and exit anchors of a grid lot (`main_v3.tex:527`). -/
@[expose] def reverseLot (L : GridLot μ ν) : GridLot μ ν :=
  { L with entrance := L.exit, exit := L.entrance }

/-- Entrance of `L.reverseLot` is `L.exit`. -/
@[simp] lemma reverseLot_entrance (L : GridLot μ ν) : L.reverseLot.entrance = L.exit := rfl
/-- Exit of `L.reverseLot` is `L.entrance`. -/
@[simp] lemma reverseLot_exit (L : GridLot μ ν) : L.reverseLot.exit = L.entrance := rfl
/-- Valid driving anchors are invariant under `reverseLot`. -/
@[simp] lemma reverseLot_validDrive (L : GridLot μ ν) : L.reverseLot.validDrive = L.validDrive :=
  rfl
/-- Directed grid arcs are invariant under `reverseLot`. -/
@[simp] lemma reverseLot_gridArcs (L : GridLot μ ν) : L.reverseLot.gridArcs = L.gridArcs := rfl
/-- Induced driving digraph is invariant under `reverseLot`. -/
@[simp] lemma reverseLot_driveDigraph (L : GridLot μ ν) :
    L.reverseLot.driveDigraph = L.driveDigraph := rfl
/-- Applying `reverseLot` twice returns the original lot. -/
lemma reverseLot_reverseLot (L : GridLot μ ν) : L.reverseLot.reverseLot = L := by cases L; rfl
/-- Total parking stall count is invariant under swapping entrance and exit (`main_v3.tex:527`). -/
lemma reverseLot_stallCount (L : GridLot μ ν) (vars : LayoutAssignment μ ν) :
    L.reverseLot.stallCount vars = L.stallCount vars := rfl

/-- Nonnegativity of `(x⁰, x⁹⁰, y)` is invariant under `reverseLot`. -/
lemma reverseLot_nonnegLayout_iff {L : GridLot μ ν} {vars : LayoutAssignment μ ν} :
    L.reverseLot.NonnegLayout vars ↔ L.NonnegLayout vars := by
  rw [L.reverseLot.nonnegLayout_def vars, L.nonnegLayout_def vars]; rfl

private lemma reverseLot_fixedOneWayDrive {L : GridLot μ ν} {vars : LayoutAssignment μ ν} :
    L.reverseLot.FixedOneWayDrive vars ↔ L.FixedOneWayDrive vars := by
  simp only [fixedOneWayDrive_def, reverseLot]
  constructor <;> intro h a ha <;> apply h a <;>
    simpa only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_left_comm,
      or_comm] using ha

/-- Reverse arc orientation of a flow assignment (`e ↦ e.swap`). -/
@[expose] def swapFlow (f : FlowAssignment μ ν) : FlowAssignment μ ν := ⟨fun e ↦ f.flow e.swap⟩
/-- Arc evaluation on `swapFlow f`. -/
@[simp] lemma swapFlow_flow (f : FlowAssignment μ ν) (e : (Fin μ × Fin ν) × (Fin μ × Fin ν)) :
    (swapFlow f).flow e = f.flow e.swap := rfl
/-- `swapFlow` is an involution. -/
lemma swapFlow_swapFlow (f : FlowAssignment μ ν) : swapFlow (swapFlow f) = f := by
  cases f; simp [swapFlow]

/-- Reverse arc orientation of a direction assignment (`e ↦ e.swap`). -/
@[expose] def swapDir (z : DirectionAssignment μ ν) : DirectionAssignment μ ν :=
  ⟨fun e ↦ z.dir e.swap⟩
/-- Arc evaluation on `swapDir z`. -/
@[simp] lemma swapDir_dir (z : DirectionAssignment μ ν) (e : (Fin μ × Fin ν) × (Fin μ × Fin ν)) :
    (swapDir z).dir e = z.dir e.swap := rfl

/-- Reverse arc orientation on dual multipliers `(α, β)` (`β ↦ β ∘ Prod.swap`). -/
@[expose] def swapDual (d : TwoWayDualAssignment μ ν) : TwoWayDualAssignment μ ν :=
  ⟨d.alpha, fun e ↦ d.beta e.swap⟩
/-- Node evaluation on `swapDual d`. -/
@[simp] lemma swapDual_alpha (d : TwoWayDualAssignment μ ν) (u : Fin μ × Fin ν) :
    (swapDual d).alpha u = d.alpha u := rfl
/-- Arc evaluation on `swapDual d`. -/
@[simp] lemma swapDual_beta (d : TwoWayDualAssignment μ ν)
    (e : (Fin μ × Fin ν) × (Fin μ × Fin ν)) : (swapDual d).beta e = d.beta e.swap := rfl
/-- `swapDual` is an involution. -/
lemma swapDual_swapDual (d : TwoWayDualAssignment μ ν) : swapDual (swapDual d) = d := by
  ext x <;> simp [swapDual]

private lemma forall_gridArcs_swap_iff (L : GridLot μ ν)
    (P : (Fin μ × Fin ν) × (Fin μ × Fin ν) → Prop) :
    (∀ e ∈ L.gridArcs, P e.swap) ↔ (∀ e ∈ L.gridArcs, P e) :=
  ⟨fun h e he ↦ by simpa using h e.swap (swap_mem_gridArcs_iff.mpr he),
    fun h e he ↦ h e.swap (swap_mem_gridArcs_iff.mpr he)⟩

private lemma sum_gridArcs_swap {L : GridLot μ ν} (f : (Fin μ × Fin ν) × (Fin μ × Fin ν) → ℝ) :
    ∑ e ∈ L.gridArcs, f e.swap = ∑ e ∈ L.gridArcs, f e :=
  Finset.sum_bij (fun e _ ↦ e.swap) (fun _ he ↦ swap_mem_gridArcs_iff.mpr he)
    (fun _ _ _ _ h ↦ Prod.swap_injective h)
    (fun e he ↦ ⟨e.swap, swap_mem_gridArcs_iff.mpr he, Prod.swap_swap e⟩) (fun _ _ ↦ rfl)

/-- Reindex a cut sum of `f e.swap` from `A → B` arcs to a cut sum of `f e` over `B → A` arcs. -/
lemma sum_gridArcs_filter_swap_cut {L : GridLot μ ν} (A B : Finset (Fin μ × Fin ν))
    (f : (Fin μ × Fin ν) × (Fin μ × Fin ν) → ℝ) :
    ∑ e ∈ L.gridArcs with e.1 ∈ A ∧ e.2 ∈ B, f e.swap =
      ∑ e ∈ L.gridArcs with e.1 ∈ B ∧ e.2 ∈ A, f e :=
  Finset.sum_bij (fun e _ ↦ e.swap)
    (fun _ he ↦ Finset.mem_filter.mpr ⟨swap_mem_gridArcs_iff.mpr (Finset.mem_filter.mp he).1,
      (Finset.mem_filter.mp he).2.2, (Finset.mem_filter.mp he).2.1⟩)
    (fun _ _ _ _ h ↦ Prod.swap_injective h)
    (fun e he ↦ ⟨e.swap, Finset.mem_filter.mpr ⟨swap_mem_gridArcs_iff.mpr
      (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.2,
      (Finset.mem_filter.mp he).2.1⟩, Prod.swap_swap e⟩) (fun _ _ ↦ rfl)

private lemma sum_swapFlow_out (L : GridLot μ ν) (g : FlowAssignment μ ν) (u : Fin μ × Fin ν) :
    ∑ v ∈ L.driveAdjSet u, (swapFlow g).flow (u, v) =
      ∑ v ∈ L.driveInAdjSet u, g.flow (v, u) := by rw [L.driveInAdjSet_eq_driveAdjSet u]; rfl

private lemma sum_swapFlow_in (L : GridLot μ ν) (g : FlowAssignment μ ν) (u : Fin μ × Fin ν) :
    ∑ v ∈ L.driveInAdjSet u, (swapFlow g).flow (v, u) =
      ∑ v ∈ L.driveAdjSet u, g.flow (u, v) := by rw [L.driveInAdjSet_eq_driveAdjSet u]; rfl

/-- Entrance flow conservation on `L.reverseLot` for `swapFlow g` equals exit flow conservation on
`L` for `g`. -/
lemma reverseLot_twoWayFlowOrigin_iff {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {g : FlowAssignment μ ν} :
    L.reverseLot.TwoWayFlowOrigin vars (swapFlow g) ↔ L.OneWayExitOrigin vars g := by
  rw [twoWayFlowOrigin_def, oneWayExitOrigin_def, reverseLot_validDrive, reverseLot_entrance]
  refine forall₂_congr fun u _ ↦ ?_
  rw [show L.reverseLot.driveAdjSet u = L.driveAdjSet u from rfl,
    show L.reverseLot.driveInAdjSet u = L.driveInAdjSet u from rfl,
    sum_swapFlow_out, sum_swapFlow_in]

/-- Entrance sink conservation on `L.reverseLot` for `swapFlow g` equals exit source conservation
on `L` for `g`. -/
lemma reverseLot_twoWayFlowDest_iff {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {g : FlowAssignment μ ν} :
    L.reverseLot.TwoWayFlowDest vars (swapFlow g) ↔ L.OneWayExitDest vars g := by
  rw [twoWayFlowDest_def, oneWayExitDest_def, reverseLot_validDrive, reverseLot_entrance,
    show L.reverseLot.driveInAdjSet L.exit = L.driveInAdjSet L.exit from rfl, sum_swapFlow_in]

/-- Upper-bound directionality coupling is invariant under `reverseLot` and arc swapping. -/
lemma reverseLot_flowUpperBound_iff {L : GridLot μ ν} {g : FlowAssignment μ ν}
    {z : DirectionAssignment μ ν} {M : ℝ} :
    L.reverseLot.OneWayFlowUpperBound (swapFlow g) (swapDir z) M ↔
      L.OneWayFlowUpperBound g z M := by
  rw [L.reverseLot.oneWayFlowUpperBound_def (swapFlow g) (swapDir z) M,
    L.oneWayFlowUpperBound_def g z M, reverseLot_gridArcs]
  exact forall_gridArcs_swap_iff L fun e ↦ g.flow e ≤ M * z.dir e

/-- Flow nonnegativity is invariant under `reverseLot` and `swapFlow`. -/
lemma reverseLot_flowNonneg_iff {L : GridLot μ ν} {g : FlowAssignment μ ν} :
    L.reverseLot.FlowNonneg (swapFlow g) ↔ L.FlowNonneg g := by
  rw [flowNonneg_def, flowNonneg_def, reverseLot_gridArcs]
  exact forall_gridArcs_swap_iff L fun e ↦ 0 ≤ g.flow e

/-- Swapping entrance and exit (`reverseLot`), commodities `(f, g)` (`swapFlow`), and arc
directions (`swapDir`) preserves `OneWayConnectivity` (`main_v3.tex:527`). -/
theorem reverseLot_oneWayConnectivity_iff {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ} :
    L.reverseLot.OneWayConnectivity vars (swapFlow g) (swapFlow f) (swapDir z) M ↔
      L.OneWayConnectivity vars f g z M := by
  rw [L.reverseLot.oneWayConnectivity_def vars (swapFlow g) (swapFlow f) (swapDir z) M,
    L.oneWayConnectivity_def vars f g z M, reverseLot_twoWayFlowOrigin_iff,
    reverseLot_twoWayFlowDest_iff, reverseLot_flowNonneg_iff, reverseLot_flowNonneg_iff]
  have h1 := (@reverseLot_twoWayFlowDest_iff _ _ L.reverseLot vars (swapFlow f)).symm
  have h2 := (@reverseLot_twoWayFlowOrigin_iff _ _ L.reverseLot vars (swapFlow f)).symm
  rw [reverseLot_reverseLot, swapFlow_swapFlow] at h1 h2
  have h3 : L.reverseLot.OneWayFlowDirectionBounds (swapFlow g) (swapDir z) M ↔
      L.OneWayExitDirectionBounds g z M := by
    rw [L.reverseLot.oneWayFlowDirectionBounds_def _ _ M, L.oneWayExitDirectionBounds_def _ _ M]
    rw [reverseLot_gridArcs]; simp only [swapFlow_flow, swapDir_dir]
    exact forall_gridArcs_swap_iff L fun e ↦ z.dir e ≤ g.flow e ∧ g.flow e ≤ M * z.dir e
  have h4 : L.reverseLot.OneWayExitDirectionBounds (swapFlow f) (swapDir z) M ↔
      L.OneWayFlowDirectionBounds f z M := by
    rw [L.reverseLot.oneWayExitDirectionBounds_def _ _ M, L.oneWayFlowDirectionBounds_def _ _ M]
    rw [reverseLot_gridArcs]; simp only [swapFlow_flow, swapDir_dir]
    exact forall_gridArcs_swap_iff L fun e ↦ z.dir e ≤ f.flow e ∧ f.flow e ≤ M * z.dir e
  have h5 : L.reverseLot.OneWayDirectionTail vars (swapDir z) ↔
      L.OneWayDirectionHead vars z := by
    rw [oneWayDirectionTail_def, oneWayDirectionHead_def, reverseLot_gridArcs]
    simpa only [swapDir_dir, Prod.snd_swap] using forall_gridArcs_swap_iff L fun e ↦
      z.dir e ≤ vars.y e.2
  have h6 : L.reverseLot.OneWayDirectionHead vars (swapDir z) ↔
      L.OneWayDirectionTail vars z := by
    rw [oneWayDirectionHead_def, oneWayDirectionTail_def, reverseLot_gridArcs]
    simpa only [swapDir_dir, Prod.fst_swap] using forall_gridArcs_swap_iff L fun e ↦
      z.dir e ≤ vars.y e.1
  have h7 : L.reverseLot.OneWayAntiParallel (swapDir z) ↔ L.OneWayAntiParallel z := by
    rw [oneWayAntiParallel_def, oneWayAntiParallel_def, reverseLot_gridArcs]
    simpa only [swapDir_dir, Prod.swap_swap] using forall_gridArcs_swap_iff L fun e ↦
      z.dir e + z.dir e.swap ≤ 1
  have h8 : L.reverseLot.BinaryDirection (swapDir z) ↔ L.BinaryDirection z := by
    rw [binaryDirection_def, binaryDirection_def, reverseLot_gridArcs]; simp only [swapDir_dir]
    exact forall_gridArcs_swap_iff L fun e ↦ z.dir e = 0 ∨ z.dir e = 1
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  exact ⟨fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ ↦
      ⟨a5, a4, a6, a2, a1, a3, a8, a7, a10, a9, a11, a12⟩,
    fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ ↦
      ⟨a5, a4, a6, a2, a1, a3, a8, a7, a10, a9, a11, a12⟩⟩

/-- One-way MIP symmetry (`main_v3.tex:527`): interchanging `L.entrance` and `L.exit` via
`L.reverseLot` preserves `OneWayMIPFeasible` under `(vars, swapFlow g, swapFlow f, swapDir z)`
while keeping `L.stallCount vars` unchanged (`reverseLot_stallCount`). -/
theorem reverseLot_oneWayMIPFeasible_iff {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ} :
    L.reverseLot.OneWayMIPFeasible vars (swapFlow g) (swapFlow f) (swapDir z) M ↔
      L.OneWayMIPFeasible vars f g z M := by
  rw [L.reverseLot.oneWayMIPFeasible_def vars (swapFlow g) (swapFlow f) (swapDir z) M,
    L.oneWayMIPFeasible_def vars f g z M]
  have hsp : L.reverseLot.SinglePurpose vars ↔ L.SinglePurpose vars := by
    simp only [singlePurpose_def, singlePurposeZero_def, singlePurposeDisagg_def]; rfl
  have hacc : L.reverseLot.Accessible vars ↔ L.Accessible vars := by
    simp only [accessible_def, accessiblePark0_def, accessiblePark90_def]; rfl
  have hb : L.reverseLot.BinaryLayout vars ↔ L.BinaryLayout vars := by
    simp only [binaryLayout_def]; rfl
  exact and_congr hsp (and_congr hacc (and_congr reverseLot_oneWayConnectivity_iff
    (and_congr reverseLot_fixedOneWayDrive hb)))

/-! ### 2. Inequality-form Benders subproblems (`main_v3.tex:1467–1491`) -/

section WithLot

variable (L : GridLot μ ν)

/-- Inequality-form entrance Benders subproblem (`eq:floworigin_1w_sp`–`eq:flowvar_1w_nonneg`,
`main_v3.tex:1467–1470`). -/
def OneWayEntranceBendersSubproblem (vars : LayoutAssignment μ ν) (f : FlowAssignment μ ν)
    (z : DirectionAssignment μ ν) (M : ℝ := L.defaultBigM) : Prop :=
  (∀ u ∈ L.validDrive \ {L.entrance},
    vars.y u ≤ (∑ v ∈ L.driveAdjSet u, f.flow (u, v)) -
      (∑ v ∈ L.driveInAdjSet u, f.flow (v, u))) ∧
  (∑ u ∈ L.driveInAdjSet L.entrance, f.flow (u, L.entrance) ≤
    (∑ u ∈ L.validDrive, vars.y u) - 1) ∧
  L.OneWayFlowUpperBound f z M ∧ L.FlowNonneg f

/-- Definitional unfolding of
`Papers.arxiv_2506_09961.GridLot.OneWayEntranceBendersSubproblem`. -/
lemma oneWayEntranceBendersSubproblem_def (vars : LayoutAssignment μ ν) (f : FlowAssignment μ ν)
    (z : DirectionAssignment μ ν) (M : ℝ := L.defaultBigM) :
    L.OneWayEntranceBendersSubproblem vars f z M ↔
      (∀ u ∈ L.validDrive \ {L.entrance}, vars.y u ≤ (∑ v ∈ L.driveAdjSet u, f.flow (u, v)) -
        (∑ v ∈ L.driveInAdjSet u, f.flow (v, u))) ∧
      (∑ u ∈ L.driveInAdjSet L.entrance, f.flow (u, L.entrance) ≤
        (∑ u ∈ L.validDrive, vars.y u) - 1) ∧
      L.OneWayFlowUpperBound f z M ∧ L.FlowNonneg f := Iff.rfl

/-- Exact equivalence between the entrance inequality subproblem (`main_v3.tex:1467–1470`) and
equality `(6), (7), (15), f ≤ M z` under `L.entrance ∈ D` and `FixedOneWayDrive`. -/
theorem oneWayEntranceBendersSubproblem_iff {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (hent : L.entrance ∈ L.validDrive) (hfix : L.FixedOneWayDrive vars) :
    L.OneWayEntranceBendersSubproblem vars f z M ↔
      L.TwoWayFlowOrigin vars f ∧ L.TwoWayFlowDest vars f ∧ L.FlowNonneg f ∧
        L.OneWayFlowUpperBound f z M := by
  constructor
  · intro hsub
    obtain ⟨horig_le, hdest_le, hub, hnn⟩ :=
      (L.oneWayEntranceBendersSubproblem_def vars f z M).mp hsub
    have hnn' := (L.flowNonneg_def f).mp hnn
    have hy_ent : vars.y L.entrance = 1 := (L.fixedOneWayDrive_def vars).mp hfix L.entrance
      (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    have hsum_y : ∑ u ∈ L.validDrive \ {L.entrance}, vars.y u =
        (∑ u ∈ L.validDrive, vars.y u) - 1 := by
      have hsdiff : L.validDrive \ {L.entrance} = L.validDrive.erase L.entrance := by
        ext u; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
      rw [hsdiff]; linarith [Finset.add_sum_erase L.validDrive vars.y hent]
    have htele := sum_sdiff_outflow_sub_inflow_eq L f
    have hout_ent_nn : 0 ≤ ∑ v ∈ L.driveAdjSet L.entrance, f.flow (L.entrance, v) :=
      Finset.sum_nonneg fun v hv ↦ hnn' (L.entrance, v) (mem_gridArcs.mpr (mem_driveAdjSet.mp hv))
    have hsum_orig_ge := Finset.sum_le_sum fun u hu ↦ horig_le u hu
    have horig : L.TwoWayFlowOrigin vars f := by
      rw [twoWayFlowOrigin_def]; intro u hu
      have hdiff0 : ∑ w ∈ L.validDrive \ {L.entrance}, (((∑ v ∈ L.driveAdjSet w, f.flow (w, v)) -
          ∑ v ∈ L.driveInAdjSet w, f.flow (v, w)) - vars.y w) = 0 := by
        rw [Finset.sum_sub_distrib]; linarith
      linarith [(Finset.sum_eq_zero_iff_of_nonneg
        (fun w hw ↦ sub_nonneg.mpr (horig_le w hw))).mp hdiff0 u hu]
    exact ⟨horig, by rw [twoWayFlowDest_def]; linarith, hnn, hub⟩
  · rintro ⟨horig, hdest, hnn, hub⟩
    rw [L.oneWayEntranceBendersSubproblem_def vars f z M]
    exact ⟨fun u hu ↦ ((L.twoWayFlowOrigin_def vars f).mp horig u hu).symm.le,
      ((L.twoWayFlowDest_def vars f).mp hdest).le, hub, hnn⟩

/-- Inequality-form exit Benders subproblem
(`eq:flow_dash_origin_singlelane_sp`–`eq:g_non_negative_sp`, `main_v3.tex:1488–1491`). -/
def OneWayExitBendersSubproblem (vars : LayoutAssignment μ ν) (g : FlowAssignment μ ν)
    (z : DirectionAssignment μ ν) (M : ℝ := L.defaultBigM) : Prop :=
  (∀ u ∈ L.validDrive \ {L.exit},
    vars.y u ≤ (∑ v ∈ L.driveInAdjSet u, g.flow (v, u)) -
      (∑ v ∈ L.driveAdjSet u, g.flow (u, v))) ∧
  (∑ v ∈ L.driveAdjSet L.exit, g.flow (L.exit, v) ≤ (∑ u ∈ L.validDrive, vars.y u) - 1) ∧
  L.OneWayFlowUpperBound g z M ∧ L.FlowNonneg g

/-- Definitional unfolding of
`Papers.arxiv_2506_09961.GridLot.OneWayExitBendersSubproblem`. -/
lemma oneWayExitBendersSubproblem_def (vars : LayoutAssignment μ ν) (g : FlowAssignment μ ν)
    (z : DirectionAssignment μ ν) (M : ℝ := L.defaultBigM) :
    L.OneWayExitBendersSubproblem vars g z M ↔
      (∀ u ∈ L.validDrive \ {L.exit}, vars.y u ≤ (∑ v ∈ L.driveInAdjSet u, g.flow (v, u)) -
        (∑ v ∈ L.driveAdjSet u, g.flow (u, v))) ∧
      (∑ v ∈ L.driveAdjSet L.exit, g.flow (L.exit, v) ≤ (∑ u ∈ L.validDrive, vars.y u) - 1) ∧
      L.OneWayFlowUpperBound g z M ∧ L.FlowNonneg g := Iff.rfl

private lemma reverseLot_oneWayEntranceBendersSubproblem_iff {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {g : FlowAssignment μ ν} {z : DirectionAssignment μ ν}
    {M : ℝ} :
    L.reverseLot.OneWayEntranceBendersSubproblem vars (swapFlow g) (swapDir z) M ↔
      L.OneWayExitBendersSubproblem vars g z M := by
  rw [L.reverseLot.oneWayEntranceBendersSubproblem_def vars (swapFlow g) (swapDir z) M,
    L.oneWayExitBendersSubproblem_def vars g z M, reverseLot_validDrive, reverseLot_entrance]
  simp only [show ∀ u, L.reverseLot.driveAdjSet u = L.driveAdjSet u from fun _ ↦ rfl,
    show ∀ u, L.reverseLot.driveInAdjSet u = L.driveInAdjSet u from fun _ ↦ rfl,
    sum_swapFlow_out, sum_swapFlow_in, reverseLot_flowUpperBound_iff,
    reverseLot_flowNonneg_iff]

/-- Exact equivalence between the exit inequality subproblem (`main_v3.tex:1488–1491`) and
equality `(16), (17), (20), g ≤ M z` under `L.exit ∈ D` and `FixedOneWayDrive`. -/
theorem oneWayExitBendersSubproblem_iff {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (hexit : L.exit ∈ L.validDrive) (hfix : L.FixedOneWayDrive vars) :
    L.OneWayExitBendersSubproblem vars g z M ↔
      L.OneWayExitDest vars g ∧ L.OneWayExitOrigin vars g ∧ L.FlowNonneg g ∧
        L.OneWayFlowUpperBound g z M := by
  rw [← reverseLot_oneWayEntranceBendersSubproblem_iff]
  refine (oneWayEntranceBendersSubproblem_iff (L := L.reverseLot) (vars := vars)
    (f := swapFlow g) (z := swapDir z) (M := M) hexit
    (reverseLot_fixedOneWayDrive.mpr hfix)).trans ?_
  rw [reverseLot_twoWayFlowOrigin_iff, reverseLot_twoWayFlowDest_iff,
    reverseLot_flowNonneg_iff, reverseLot_flowUpperBound_iff]; tauto

/-- Combined equivalence between the two inequality Benders subproblems (together with direction
constraints `(24)–(26), (28)`) and `L.OneWayConnectivityUB vars f g z M`. -/
theorem oneWayBendersSubproblems_iff_connectivityUB {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν}
    {M : ℝ} (hent : L.entrance ∈ L.validDrive) (hexit : L.exit ∈ L.validDrive)
    (hfix : L.FixedOneWayDrive vars) :
    (L.OneWayEntranceBendersSubproblem vars f z M ∧ L.OneWayExitBendersSubproblem vars g z M ∧
        L.OneWayDirectionTail vars z ∧ L.OneWayDirectionHead vars z ∧
        L.OneWayAntiParallel z ∧ L.BinaryDirection z) ↔
      L.OneWayConnectivityUB vars f g z M := by
  rw [oneWayEntranceBendersSubproblem_iff hent hfix, oneWayExitBendersSubproblem_iff hexit hfix,
    L.oneWayConnectivityUB_def vars f g z M]; tauto

/-! ### 3. Dual objectives, exit dual cones, weak duality, and dual rays `F₁`–`F₄` -/

/-- Dual objective (`main_v3.tex:1474`) for the one-way entrance Benders subproblem. -/
def oneWayEntranceDualObj (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν) (M : ℝ)
    (d : TwoWayDualAssignment μ ν) : ℝ :=
  (∑ u ∈ L.validDrive \ {L.entrance}, vars.y u * d.alpha u) +
    ((∑ u ∈ L.validDrive, vars.y u) - 1) * d.alpha L.entrance +
    ∑ e ∈ L.gridArcs, M * z.dir e * d.beta e

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.oneWayEntranceDualObj`. -/
lemma oneWayEntranceDualObj_def (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν)
    (M : ℝ) (d : TwoWayDualAssignment μ ν) :
    L.oneWayEntranceDualObj vars z M d =
      (∑ u ∈ L.validDrive \ {L.entrance}, vars.y u * d.alpha u) +
        ((∑ u ∈ L.validDrive, vars.y u) - 1) * d.alpha L.entrance +
        ∑ e ∈ L.gridArcs, M * z.dir e * d.beta e := by unfold oneWayEntranceDualObj; rfl

/-- Weak duality for the one-way entrance Benders subproblem: any feasible flow of
`OneWayEntranceBendersSubproblem` and repaired dual cone point `TwoWayDualCone d` satisfy
`0 ≤ L.oneWayEntranceDualObj vars z M d`. -/
theorem oneWayEntranceBenders_weakDuality {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    {d : TwoWayDualAssignment μ ν}
    (hsub : L.OneWayEntranceBendersSubproblem vars f z M) (hd : L.TwoWayDualCone d) :
    0 ≤ L.oneWayEntranceDualObj vars z M d := by
  classical
  rw [oneWayEntranceDualObj_def]
  obtain ⟨horig, hdest, hub, hnn⟩ := (L.oneWayEntranceBendersSubproblem_def vars f z M).mp hsub
  have hub' := (L.oneWayFlowUpperBound_def f z M).mp hub
  have hnn' := (L.flowNonneg_def f).mp hnn
  obtain ⟨hd1, hd2, hd3, hd4, hd45, hd5⟩ := (L.twoWayDualCone_def d).mp hd
  have hterm1 : ∑ u ∈ L.validDrive \ {L.entrance}, ((∑ v ∈ L.driveAdjSet u, f.flow (u, v)) -
      ∑ v ∈ L.driveInAdjSet u, f.flow (v, u)) * d.alpha u ≤
      ∑ u ∈ L.validDrive \ {L.entrance}, vars.y u * d.alpha u :=
    Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonpos_right (horig u hu) (hd4 u hu)
  have hterm2 := mul_le_mul_of_nonneg_right hdest hd45
  have hterm3 := Finset.sum_le_sum fun e (he : e ∈ L.gridArcs) ↦
    mul_le_mul_of_nonneg_right (hub' e he) (hd5 e he)
  let φ : Fin μ × Fin ν → ℝ := fun u ↦ if u = L.entrance then 0 else d.alpha u
  let ψ : Fin μ × Fin ν → ℝ := fun u ↦ if u = L.entrance then -d.alpha L.entrance else d.alpha u
  let fm : Fin μ × Fin ν → Fin μ × Fin ν → ℝ := fun u v ↦
    if (u, v) ∈ L.gridArcs then f.flow (u, v) else 0
  have hout (u) : ∑ v ∈ L.driveAdjSet u, f.flow (u, v) = ∑ v : Fin μ × Fin ν, fm u v := by
    rw [show L.driveAdjSet u = Finset.univ.filter fun v ↦ (u, v) ∈ L.gridArcs from by ext v; simp,
      Finset.sum_filter]
  have hin (u) : ∑ v ∈ L.driveInAdjSet u, f.flow (v, u) = ∑ v : Fin μ × Fin ν, fm v u := by
    rw [show L.driveInAdjSet u = Finset.univ.filter fun v ↦ (v, u) ∈ L.gridArcs from by
      ext v; simp, Finset.sum_filter]
  have hgrid_filt : L.gridArcs = Finset.univ.filter (· ∈ L.gridArcs) := by ext e; simp
  have hcongr : ∑ u ∈ L.validDrive \ {L.entrance}, ((∑ v ∈ L.driveAdjSet u, f.flow (u, v)) -
      ∑ v ∈ L.driveInAdjSet u, f.flow (v, u)) * d.alpha u = ∑ u ∈ Finset.univ.erase L.entrance,
      ((∑ v : Fin μ × Fin ν, fm u v) * φ u - (∑ v : Fin μ × Fin ν, fm v u) * ψ u) := by
    refine Finset.sum_subset_zero_on_sdiff (fun u hu ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_sdiff.mp hu).2 (Finset.mem_singleton.mpr h), Finset.mem_univ u⟩)
      (fun u hu ↦ ?_) fun u hu ↦ ?_
    · have huD : u ∉ L.validDrive := fun huD ↦ (Finset.mem_sdiff.mp hu).2
        (Finset.mem_sdiff.mpr ⟨huD,
          Finset.notMem_singleton.mpr (Finset.mem_erase.mp (Finset.mem_sdiff.mp hu).1).1⟩)
      rw [← hout u, ← hin u, L.driveInAdjSet_eq_driveAdjSet u,
        L.driveAdjSet_eq_empty_of_notMem huD, Finset.sum_empty, Finset.sum_empty]; ring
    · have hne : u ≠ L.entrance := fun h ↦ (Finset.mem_sdiff.mp hu).2 (Finset.mem_singleton.mpr h)
      rw [← hout u, ← hin u]; dsimp [φ, ψ]; rw [ite_eq_right hne, ite_eq_right hne]; ring
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin μ × Fin ν))
    (fun u ↦ (∑ v, fm u v) * φ u - (∑ v, fm v u) * ψ u) (Finset.mem_univ L.entrance)
  have hent_val : (∑ v, fm L.entrance v) * φ L.entrance - (∑ v, fm v L.entrance) * ψ L.entrance =
      (∑ u ∈ L.driveInAdjSet L.entrance, f.flow (u, L.entrance)) * d.alpha L.entrance := by
    rw [← hin L.entrance]; dsimp [φ, ψ]; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
  have hsum_out : ∑ u, (∑ v, fm u v) * φ u = ∑ e ∈ L.gridArcs, f.flow e * φ e.1 := by
    simp_rw [Finset.sum_mul]
    rw [← Fintype.sum_prod_type (fun e ↦ fm e.1 e.2 * φ e.1), hgrid_filt, Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ ↦ by dsimp [fm]; split_ifs <;> ring
  have hsum_in : ∑ u, (∑ v, fm v u) * ψ u = ∑ e ∈ L.gridArcs, f.flow e * ψ e.2 := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, ← Fintype.sum_prod_type
      (fun e ↦ fm e.1 e.2 * ψ e.2), hgrid_filt, Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ ↦ by dsimp [fm]; split_ifs <;> ring
  have hsum_nonneg : 0 ≤ ∑ e ∈ L.gridArcs, f.flow e * (φ e.1 - ψ e.2 + d.beta e) := by
    refine Finset.sum_nonneg fun e he ↦ mul_nonneg (hnn' e he) ?_
    have hne : e.1 ≠ e.2 := L.ne_of_mem_gridArcs he; dsimp [φ, ψ]
    by_cases h1 : e.1 = L.entrance
    · have h2 : e.2 ≠ L.entrance := fun heq ↦ hne (h1.trans heq.symm)
      rw [ite_eq_left h1, ite_eq_right h2]
      linarith [(Prod.ext h1.symm rfl : (L.entrance, e.2) = e) ▸
        hd2 e.2 (mem_driveAdjSet.mpr (h1 ▸ mem_gridArcs.mp he))]
    · by_cases h2 : e.2 = L.entrance
      · rw [ite_eq_right h1, ite_eq_left h2]
        linarith [(Prod.ext rfl h2.symm : (e.1, L.entrance) = e) ▸
          hd3 e.1 (mem_driveInAdjSet.mpr (h2 ▸ mem_gridArcs.mp he))]
      · rw [ite_eq_right h1, ite_eq_right h2]; exact hd1 e he h1 h2
  have ha (e) : f.flow e * (φ e.1 - ψ e.2 + d.beta e) =
      f.flow e * φ e.1 - f.flow e * ψ e.2 + f.flow e * d.beta e := by ring
  simp_rw [ha, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_nonneg
  simp_rw [Finset.sum_sub_distrib] at hsplit hcongr; linarith

/-- Dual objective (`eq:sp_dual_1w`, `main_v3.tex:1496`) for the one-way exit Benders subproblem,
where `d.alpha` represents `π` and `d.beta` represents `ξ`. -/
def oneWayExitDualObj (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν) (M : ℝ)
    (d : TwoWayDualAssignment μ ν) : ℝ :=
  (∑ u ∈ L.validDrive \ {L.exit}, vars.y u * d.alpha u) +
    ((∑ u ∈ L.validDrive, vars.y u) - 1) * d.alpha L.exit +
    ∑ e ∈ L.gridArcs, M * z.dir e * d.beta e

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.oneWayExitDualObj`. -/
lemma oneWayExitDualObj_def (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν)
    (M : ℝ) (d : TwoWayDualAssignment μ ν) :
    L.oneWayExitDualObj vars z M d =
      (∑ u ∈ L.validDrive \ {L.exit}, vars.y u * d.alpha u) +
        ((∑ u ∈ L.validDrive, vars.y u) - 1) * d.alpha L.exit +
        ∑ e ∈ L.gridArcs, M * z.dir e * d.beta e := by unfold oneWayExitDualObj; rfl

/-- Repaired dual polyhedral cone (`eq:sp_dual_1w_6`–`eq:sp_dual_1w_10`, `main_v3.tex:1499–1504`)
for the one-way exit Benders subproblem, repairing `eq:sp_dual_1w_8` to
`0 ≤ d.alpha L.exit + d.alpha v + d.beta (L.exit, v)`. -/
def OneWayExitDualCone (d : TwoWayDualAssignment μ ν) : Prop :=
  (∀ e ∈ L.gridArcs, e.1 ≠ L.exit → e.2 ≠ L.exit → 0 ≤ -d.alpha e.1 + d.alpha e.2 + d.beta e) ∧
  (∀ u ∈ L.driveInAdjSet L.exit, 0 ≤ -d.alpha u + d.beta (u, L.exit)) ∧
  (∀ v ∈ L.driveAdjSet L.exit, 0 ≤ d.alpha L.exit + d.alpha v + d.beta (L.exit, v)) ∧
  (∀ u ∈ L.validDrive \ {L.exit}, d.alpha u ≤ 0) ∧ 0 ≤ d.alpha L.exit ∧
  (∀ e ∈ L.gridArcs, 0 ≤ d.beta e)

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayExitDualCone`. -/
lemma oneWayExitDualCone_def (d : TwoWayDualAssignment μ ν) : L.OneWayExitDualCone d ↔
    (∀ e ∈ L.gridArcs, e.1 ≠ L.exit → e.2 ≠ L.exit → 0 ≤ -d.alpha e.1 + d.alpha e.2 + d.beta e) ∧
    (∀ u ∈ L.driveInAdjSet L.exit, 0 ≤ -d.alpha u + d.beta (u, L.exit)) ∧
    (∀ v ∈ L.driveAdjSet L.exit, 0 ≤ d.alpha L.exit + d.alpha v + d.beta (L.exit, v)) ∧
    (∀ u ∈ L.validDrive \ {L.exit}, d.alpha u ≤ 0) ∧ 0 ≤ d.alpha L.exit ∧
    (∀ e ∈ L.gridArcs, 0 ≤ d.beta e) := Iff.rfl

/-- Literal exit dual cone from `main_v3.tex:1499–1504`, omitting `d.alpha v` in
`eq:sp_dual_1w_8`. -/
def OneWayExitDualConeLit (d : TwoWayDualAssignment μ ν) : Prop :=
  (∀ e ∈ L.gridArcs, e.1 ≠ L.exit → e.2 ≠ L.exit → 0 ≤ -d.alpha e.1 + d.alpha e.2 + d.beta e) ∧
  (∀ u ∈ L.driveInAdjSet L.exit, 0 ≤ -d.alpha u + d.beta (u, L.exit)) ∧
  (∀ v ∈ L.driveAdjSet L.exit, 0 ≤ d.alpha L.exit + d.beta (L.exit, v)) ∧
  (∀ u ∈ L.validDrive \ {L.exit}, d.alpha u ≤ 0) ∧ 0 ≤ d.alpha L.exit ∧
  (∀ e ∈ L.gridArcs, 0 ≤ d.beta e)

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayExitDualConeLit`. -/
lemma oneWayExitDualConeLit_def (d : TwoWayDualAssignment μ ν) : L.OneWayExitDualConeLit d ↔
    (∀ e ∈ L.gridArcs, e.1 ≠ L.exit → e.2 ≠ L.exit → 0 ≤ -d.alpha e.1 + d.alpha e.2 + d.beta e) ∧
    (∀ u ∈ L.driveInAdjSet L.exit, 0 ≤ -d.alpha u + d.beta (u, L.exit)) ∧
    (∀ v ∈ L.driveAdjSet L.exit, 0 ≤ d.alpha L.exit + d.beta (L.exit, v)) ∧
    (∀ u ∈ L.validDrive \ {L.exit}, d.alpha u ≤ 0) ∧ 0 ≤ d.alpha L.exit ∧
    (∀ e ∈ L.gridArcs, 0 ≤ d.beta e) := Iff.rfl

/-- Repaired exit dual cone feasibility implies literal exit dual cone feasibility. -/
lemma OneWayExitDualCone.toLit {L : GridLot μ ν} {d : TwoWayDualAssignment μ ν}
    (hd : L.OneWayExitDualCone d) : L.OneWayExitDualConeLit d := by
  obtain ⟨hd1, hd2, hd3, hd4, hd45, hd5⟩ := (L.oneWayExitDualCone_def d).mp hd
  refine (L.oneWayExitDualConeLit_def d).mpr ⟨hd1, hd2, fun v hv ↦ ?_, hd4, hd45, hd5⟩
  have hadj : L.driveDigraph.Adj L.exit v := mem_driveAdjSet.mp hv
  have hpi_le := hd4 v (Finset.mem_sdiff.mpr ⟨(driveDigraph_adj.mp hadj).2.1,
    Finset.notMem_singleton.mpr (L.isLoopless_driveDigraph.ne_of_adj hadj).symm⟩)
  linarith [hd3 v hv]

/-- Dual cone membership for `swapDual d` on `L.reverseLot` coincides with `OneWayExitDualCone`
on `L`. -/
lemma reverseLot_twoWayDualCone_iff {L : GridLot μ ν} {d : TwoWayDualAssignment μ ν} :
    L.reverseLot.TwoWayDualCone (swapDual d) ↔ L.OneWayExitDualCone d := by
  rw [L.reverseLot.twoWayDualCone_def (swapDual d), L.oneWayExitDualCone_def d,
    reverseLot_gridArcs, reverseLot_entrance, reverseLot_validDrive,
    show L.reverseLot.driveAdjSet L.exit = L.driveAdjSet L.exit from rfl,
    show L.reverseLot.driveInAdjSet L.exit = L.driveInAdjSet L.exit from rfl]
  have h1 : (∀ e ∈ L.gridArcs, e.1 ≠ L.exit → e.2 ≠ L.exit →
        0 ≤ d.alpha e.1 - d.alpha e.2 + d.beta e.swap) ↔
      (∀ e ∈ L.gridArcs, e.1 ≠ L.exit → e.2 ≠ L.exit →
        0 ≤ -d.alpha e.1 + d.alpha e.2 + d.beta e) :=
    ⟨fun h e he h1' h2' ↦ by
      have hs := h e.swap (swap_mem_gridArcs_iff.mpr he) h2' h1'
      simp only [Prod.fst_swap, Prod.snd_swap, Prod.swap_swap] at hs; linarith,
      fun h e he h1' h2' ↦ by
        have hs := h e.swap (swap_mem_gridArcs_iff.mpr he) h2' h1'
        simp only [Prod.fst_swap, Prod.snd_swap] at hs; linarith⟩
  have h2 : (∀ v ∈ L.driveAdjSet L.exit, 0 ≤ -d.alpha v + d.beta (v, L.exit)) ↔
      (∀ u ∈ L.driveInAdjSet L.exit, 0 ≤ -d.alpha u + d.beta (u, L.exit)) := by
    rw [L.driveInAdjSet_eq_driveAdjSet L.exit]
  have h3 : (∀ u ∈ L.driveInAdjSet L.exit, 0 ≤ d.alpha u + d.alpha L.exit + d.beta (L.exit, u)) ↔
      (∀ v ∈ L.driveAdjSet L.exit, 0 ≤ d.alpha L.exit + d.alpha v + d.beta (L.exit, v)) := by
    rw [L.driveInAdjSet_eq_driveAdjSet L.exit]; exact forall₂_congr fun v _ ↦ by ring_nf
  have h6 := forall_gridArcs_swap_iff L fun e ↦ 0 ≤ d.beta e
  simp only [swapDual_alpha, swapDual_beta, Prod.swap] at *; rw [h1, h2, h3, h6]

/-- Entrance dual objective on `L.reverseLot` for `(swapDir z, swapDual d)` equals the exit dual
objective on `L` for `(z, d)`. -/
lemma reverseLot_oneWayEntranceDualObj_eq {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} {M : ℝ} {d : TwoWayDualAssignment μ ν} :
    L.reverseLot.oneWayEntranceDualObj vars (swapDir z) M (swapDual d) =
      L.oneWayExitDualObj vars z M d := by
  rw [L.reverseLot.oneWayEntranceDualObj_def vars (swapDir z) M (swapDual d),
    L.oneWayExitDualObj_def vars z M d, reverseLot_validDrive, reverseLot_entrance,
    reverseLot_gridArcs]
  simp only [swapDual_alpha, swapDir_dir, swapDual_beta]
  rw [sum_gridArcs_swap (fun e ↦ M * z.dir e * d.beta e)]

/-- Weak duality for the one-way exit Benders subproblem: any feasible flow of
`OneWayExitBendersSubproblem` and repaired dual cone point `OneWayExitDualCone d` satisfy
`0 ≤ L.oneWayExitDualObj vars z M d`. -/
theorem oneWayExitBenders_weakDuality {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    {d : TwoWayDualAssignment μ ν}
    (hsub : L.OneWayExitBendersSubproblem vars g z M) (hd : L.OneWayExitDualCone d) :
    0 ≤ L.oneWayExitDualObj vars z M d := by
  rw [← reverseLot_oneWayEntranceDualObj_eq]
  exact oneWayEntranceBenders_weakDuality (reverseLot_oneWayEntranceBendersSubproblem_iff.mpr hsub)
    (reverseLot_twoWayDualCone_iff.mpr hd)

/-- Exit dual ray `F₁` (`main_v3.tex:1508`): `π_{rs} = 1`, all other coordinates `0`. -/
@[expose] def oneWayExitDualRayF1 : TwoWayDualAssignment μ ν where
  alpha u := if u = L.exit then 1 else 0; beta _ := 0
/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.oneWayExitDualRayF1`. -/
lemma oneWayExitDualRayF1_def :
    L.oneWayExitDualRayF1 = ⟨fun u ↦ if u = L.exit then 1 else 0, fun _ ↦ 0⟩ := rfl
/-- Evaluation of `alpha` on `oneWayExitDualRayF1`. -/
@[simp] lemma oneWayExitDualRayF1_alpha (u : Fin μ × Fin ν) :
    L.oneWayExitDualRayF1.alpha u = if u = L.exit then 1 else 0 := rfl
/-- Evaluation of `beta` on `oneWayExitDualRayF1`. -/
@[simp] lemma oneWayExitDualRayF1_beta (e : (Fin μ × Fin ν) × (Fin μ × Fin ν)) :
    L.oneWayExitDualRayF1.beta e = 0 := rfl
/-- `oneWayExitDualRayF1` lies in `L.OneWayExitDualCone`. -/
theorem oneWayExitDualRayF1_mem_cone : L.OneWayExitDualCone L.oneWayExitDualRayF1 := by
  have heq : swapDual L.oneWayExitDualRayF1 = L.reverseLot.twoWayDualRayE1 := by
    ext x <;> [by_cases hx : x =
      L.exit <;> simp [swapDual, reverseLot_entrance, hx]; simp [swapDual]]
  rw [← reverseLot_twoWayDualCone_iff, heq]; exact L.reverseLot.twoWayDualRayE1_mem_cone

/-- Exit dual ray `F₂(e)` (`main_v3.tex:1509`): `ξ_{e} = 1` on `e ∈ A`, `0` elsewhere. -/
@[expose] def oneWayExitDualRayF2 (e : (Fin μ × Fin ν) × (Fin μ × Fin ν)) :
    TwoWayDualAssignment μ ν where
  alpha _ := 0; beta e' := if e' = e ∧ e' ∈ L.gridArcs then 1 else 0
/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.oneWayExitDualRayF2`. -/
lemma oneWayExitDualRayF2_def (e : (Fin μ × Fin ν) × (Fin μ × Fin ν)) : L.oneWayExitDualRayF2 e =
    ⟨fun _ ↦ 0, fun e' ↦ if e' = e ∧ e' ∈ L.gridArcs then 1 else 0⟩ := rfl
/-- Evaluation of `alpha` on `oneWayExitDualRayF2`. -/
@[simp] lemma oneWayExitDualRayF2_alpha (e : (Fin μ × Fin ν) × (Fin μ × Fin ν))
    (u : Fin μ × Fin ν) : (L.oneWayExitDualRayF2 e).alpha u = 0 := rfl
/-- Evaluation of `beta` on `oneWayExitDualRayF2`. -/
@[simp] lemma oneWayExitDualRayF2_beta (e e' : (Fin μ × Fin ν) × (Fin μ × Fin ν)) :
    (L.oneWayExitDualRayF2 e).beta e' = if e' = e ∧ e' ∈ L.gridArcs then 1 else 0 := rfl
/-- `oneWayExitDualRayF2 e` lies in `L.OneWayExitDualCone`. -/
theorem oneWayExitDualRayF2_mem_cone (e : (Fin μ × Fin ν) × (Fin μ × Fin ν)) :
    L.OneWayExitDualCone (L.oneWayExitDualRayF2 e) := by
  have heq : swapDual (L.oneWayExitDualRayF2 e) = L.reverseLot.twoWayDualRayE2 e.swap := by
    ext x
    · simp [swapDual]
    · simp only [swapDual, oneWayExitDualRayF2_beta, twoWayDualRayE2_beta, reverseLot_gridArcs,
        swap_mem_gridArcs_iff]
      simp [show x.swap = e ↔ x = e.swap from
        ⟨fun h ↦ h ▸ (Prod.swap_swap x).symm, fun h ↦ h ▸ Prod.swap_swap e⟩]
  rw [← reverseLot_twoWayDualCone_iff, heq]; exact L.reverseLot.twoWayDualRayE2_mem_cone e.swap

/-- Cut dual ray `F₃(S)` (`main_v3.tex:1510–1515`): `π_{u} = -1` on `S` and `ξ_{u, v} = 1` for
arcs `(u, v) ∈ A` with `u ∈ D \ S` and `v ∈ S`. -/
@[expose] def oneWayExitDualRayF3 (S : Finset (Fin μ × Fin ν)) : TwoWayDualAssignment μ ν where
  alpha u := if u ∈ S then -1 else 0
  beta e := if e ∈ L.gridArcs ∧ e.1 ∈ L.validDrive \ S ∧ e.2 ∈ S then 1 else 0
/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.oneWayExitDualRayF3`. -/
lemma oneWayExitDualRayF3_def (S : Finset (Fin μ × Fin ν)) :
    L.oneWayExitDualRayF3 S = ⟨fun u ↦ if u ∈ S then -1 else 0,
      fun e ↦ if e ∈ L.gridArcs ∧ e.1 ∈ L.validDrive \ S ∧ e.2 ∈ S then 1 else 0⟩ := rfl
/-- Evaluation of `alpha` on `oneWayExitDualRayF3`. -/
@[simp] lemma oneWayExitDualRayF3_alpha (S : Finset (Fin μ × Fin ν)) (u : Fin μ × Fin ν) :
    (L.oneWayExitDualRayF3 S).alpha u = if u ∈ S then -1 else 0 := rfl
/-- Evaluation of `beta` on `oneWayExitDualRayF3`. -/
@[simp] lemma oneWayExitDualRayF3_beta (S : Finset (Fin μ × Fin ν))
    (e : (Fin μ × Fin ν) × (Fin μ × Fin ν)) : (L.oneWayExitDualRayF3 S).beta e =
      if e ∈ L.gridArcs ∧ e.1 ∈ L.validDrive \ S ∧ e.2 ∈ S then 1 else 0 := rfl
/-- Swapping arcs identifies `oneWayExitDualRayF3 S` with `twoWayDualRayE3 S` on
`L.reverseLot`. -/
lemma swapDual_oneWayExitDualRayF3 (S : Finset (Fin μ × Fin ν)) :
    swapDual (L.oneWayExitDualRayF3 S) = L.reverseLot.twoWayDualRayE3 S := by
  ext x
  · simp [swapDual]
  · simp only [swapDual, oneWayExitDualRayF3_beta, twoWayDualRayE3_beta, reverseLot_gridArcs,
      reverseLot_validDrive, swap_mem_gridArcs_iff, Prod.fst_swap, Prod.snd_swap, and_comm,
      and_left_comm]
/-- `oneWayExitDualRayF3 S` lies in `L.OneWayExitDualCone` whenever `S ⊆ D \ {(r, s)}`. -/
theorem oneWayExitDualRayF3_mem_cone {L : GridLot μ ν} {S : Finset (Fin μ × Fin ν)}
    (hS : S ⊆ L.validDrive \ {L.exit}) : L.OneWayExitDualCone (L.oneWayExitDualRayF3 S) := by
  rw [← reverseLot_twoWayDualCone_iff, swapDual_oneWayExitDualRayF3]
  exact twoWayDualRayE3_mem_cone hS

/-- Exit-lifted dual ray `F₄(S)` (symmetric counterpart to `twoWayDualRayE4`). -/
@[expose] def oneWayExitDualRayF4 (S : Finset (Fin μ × Fin ν)) : TwoWayDualAssignment μ ν where
  alpha u := if u = L.exit then 1 else if u ∈ S then -1 else 0
  beta e :=
    if e ∈ L.gridArcs ∧ e.1 ∈ (L.validDrive \ S) \ {L.exit} ∧ e.2 ∈ S then 1 else 0
/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.oneWayExitDualRayF4`. -/
lemma oneWayExitDualRayF4_def (S : Finset (Fin μ × Fin ν)) :
    L.oneWayExitDualRayF4 S = ⟨fun u ↦ if u = L.exit then 1 else if u ∈ S then -1 else 0,
      fun e ↦
        if e ∈ L.gridArcs ∧ e.1 ∈ (L.validDrive \ S) \ {L.exit} ∧ e.2 ∈ S then 1 else 0⟩ := rfl
/-- Evaluation of `alpha` on `oneWayExitDualRayF4`. -/
@[simp] lemma oneWayExitDualRayF4_alpha (S : Finset (Fin μ × Fin ν)) (u : Fin μ × Fin ν) :
    (L.oneWayExitDualRayF4 S).alpha u =
      if u = L.exit then 1 else if u ∈ S then -1 else 0 := rfl
/-- Evaluation of `beta` on `oneWayExitDualRayF4`. -/
@[simp] lemma oneWayExitDualRayF4_beta (S : Finset (Fin μ × Fin ν))
    (e : (Fin μ × Fin ν) × (Fin μ × Fin ν)) : (L.oneWayExitDualRayF4 S).beta e =
      if e ∈ L.gridArcs ∧ e.1 ∈ (L.validDrive \ S) \ {L.exit} ∧ e.2 ∈ S then 1 else 0 := rfl
/-- `oneWayExitDualRayF4 S` lies in `L.OneWayExitDualCone` for every
`S : Finset (Fin μ × Fin ν)`. -/
theorem oneWayExitDualRayF4_mem_cone {L : GridLot μ ν} {S : Finset (Fin μ × Fin ν)} :
    L.OneWayExitDualCone (L.oneWayExitDualRayF4 S) := by
  have heq : swapDual (L.oneWayExitDualRayF4 S) = L.reverseLot.twoWayDualRayE4 S := by
    ext x
    · by_cases hx : x = L.exit <;> simp [swapDual, reverseLot_entrance, hx]
    · simp only [swapDual, oneWayExitDualRayF4_beta, twoWayDualRayE4_beta, reverseLot_gridArcs,
        reverseLot_validDrive, reverseLot_entrance, swap_mem_gridArcs_iff, Prod.fst_swap,
        Prod.snd_swap, and_comm, and_left_comm]
  rw [← reverseLot_twoWayDualCone_iff, heq]; exact twoWayDualRayE4_mem_cone

end WithLot

end BendersOneWayDual

end GridLot

end Papers.arxiv_2506_09961
