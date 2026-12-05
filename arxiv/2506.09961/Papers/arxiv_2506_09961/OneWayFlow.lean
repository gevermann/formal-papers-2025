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

public import Papers.arxiv_2506_09961.TwoWayFlow

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Way Flow Formulation, Directionality, and Dead-End Avoidance

This module formalizes the single-lane one-way parking lot mixed-integer program from Section 3 of
Thomas and Rambha (2026), *A Branch-and-Cut Algorithm for the Optimal Design of Parking Lots with
One-way and Two-way Lanes* (`arXiv:2506.09961v3`), together with its dead-end prevention
properties and active directed connectivity (total unimodularity and Hoffman cut equivalences live
in `Papers.arxiv_2506_09961.OneWayIntegrality`):

- `Papers.arxiv_2506_09961.DirectionAssignment`: pure-data arc-direction assignment $z_{u, v}$.
- Exit-commodity flow constraints `(16)`–`(20)` (`GridLot.OneWayExitDest`,
  `GridLot.OneWayExitOrigin`, `GridLot.OneWayExitTail`, `GridLot.OneWayExitHead`,
  `GridLot.FlowNonneg`), joint flow balance `(21)` (`GridLot.inflow_outflow_oneway`), and
  directionality constraints `(22)`–`(28)` (`GridLot.OneWayFlowDirectionBounds`,
  `GridLot.OneWayExitDirectionBounds`, `GridLot.OneWayDirectionTail`,
  `GridLot.OneWayDirectionHead`, `GridLot.OneWayAntiParallel`, `GridLot.FixedOneWayDrive`,
  `GridLot.BinaryDirection`).
- Redundancy of big-`M` arc bounds `(8)`–`(9)` and `(18)`–`(19)` under `(22)`–`(25)`
  (`GridLot.oneWayConnectivity_implies_flowTailHead`), vanishing entrance outflow and exit inflow
  for `f`, `g`, `z` (`GridLot.outflow_entrance_dir_eq_zero`, `GridLot.inflow_exit_dir_eq_zero`),
  unit out-degree/in-degree bounds at the exit and entrance (`GridLot.out_dir_exit_le_one`,
  `GridLot.in_dir_entrance_le_one`), and interior dead-end exclusion
  (`GridLot.exists_out_arc_zActiveDigraph`, `GridLot.exists_in_arc_zActiveDigraph`,
  `GridLot.two_le_active_neighbors_of_active`).
- Active directed subgraph `GridLot.zActiveDigraph` (including orientation
  `GridLot.isOriented_zActiveDigraph`) and directed connectivity to the entrance and from the exit
  (`GridLot.oneWayConnectivity_implies_directedConnected`).

## Source correspondence

- Section 3.1 (`(16)`–`(20)`, `eq:flowdashdest_singlelane`–`eq:g_non_negative`):
  `GridLot.OneWayExitDest`, `GridLot.OneWayExitOrigin`, `GridLot.OneWayExitTail`,
  `GridLot.OneWayExitHead`, `GridLot.OneWayExitConnectivity`.
- Section 3.1 (`(21)`, `eq:inflow_outflow_oneway`): `GridLot.inflow_outflow_oneway`.
- Section 3.2 (`sec:dead_end`, `(22)`–`(28)`): `GridLot.OneWayFlowDirectionBounds`,
  `GridLot.OneWayExitDirectionBounds`, `GridLot.OneWayDirectionTail`,
  `GridLot.OneWayDirectionHead`, `GridLot.OneWayAntiParallel`, `GridLot.BinaryDirection`,
  `GridLot.OneWayConnectivity`, `GridLot.OneWayMIPFeasibleLit`, `GridLot.OneWayMIPFeasible`.
- Section 3.2 prose (`main_v3.tex:578–590`): `GridLot.oneWayConnectivity_implies_flowTailHead`,
  `GridLot.dir_eq_one_iff_flows_pos`, `GridLot.outflow_entrance_dir_eq_zero`,
  `GridLot.inflow_exit_dir_eq_zero`, `GridLot.oneWayConnectivity_implies_directedConnected`,
  `GridLot.two_le_active_neighbors_of_active` (polyhedral total unimodularity and Hoffman cut
  equivalences live in `Papers.arxiv_2506_09961.OneWayIntegrality`).

## Formalization Notes

The complete one-way MIP `(27)`–`(28)` inherits Section 2.2's omission of `(1)` alongside `(3)`;
`GridLot.OneWayMIPFeasible` includes `GridLot.SinglePurpose` (`(1) ∧ (3)`), whereas
`GridLot.OneWayMIPFeasibleLit` captures the literal text `(3)–(7), (12)–(17), (20), (22)–(28)`.
-/

public section

namespace Papers.arxiv_2506_09961

open Finset TauCeti Relation

/-! ### 1. Direction assignment and Section 3 constraints `(16)`–`(28)` -/

/-- Binary/continuous arc-direction assignment `z_{u, v}` indexed over ordered grid cell pairs. -/
@[ext]
structure DirectionAssignment (μ ν : ℕ) where
  /-- Direction variable `z_{u, v}` along directed arc `(u, v)`. -/
  dir : (Fin μ × Fin ν) × (Fin μ × Fin ν) → ℝ

namespace GridLot

section Constraints

variable {μ ν : ℕ} (L : GridLot μ ν) (vars : LayoutAssignment μ ν)

/-- Exit-flow source conservation `(16)` (`eq:flowdashdest_singlelane`): total `g`-flow emerging
from `(r, s)` equals `∑_{u ∈ D} y_{u} - 1`. -/
def OneWayExitDest (g : FlowAssignment μ ν) : Prop :=
  ∑ v ∈ L.driveAdjSet L.exit, g.flow (L.exit, v) = (∑ u ∈ L.validDrive, vars.y u) - 1

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayExitDest`. -/
lemma oneWayExitDest_def (g : FlowAssignment μ ν) :
    L.OneWayExitDest vars g ↔
      ∑ v ∈ L.driveAdjSet L.exit, g.flow (L.exit, v) = (∑ u ∈ L.validDrive, vars.y u) - 1 :=
  Iff.rfl

/-- Exit-flow node conservation `(17)` (`eq:flow_dash_origin_singlelane`): each driving anchor
`u ∈ D \ {(r, s)}` has net inflow `inflow(u) - outflow(u) = y_{u}`. -/
def OneWayExitOrigin (g : FlowAssignment μ ν) : Prop :=
  ∀ u ∈ L.validDrive \ {L.exit},
    (∑ v ∈ L.driveInAdjSet u, g.flow (v, u)) -
      (∑ v ∈ L.driveAdjSet u, g.flow (u, v)) = vars.y u

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayExitOrigin`. -/
lemma oneWayExitOrigin_def (g : FlowAssignment μ ν) :
    L.OneWayExitOrigin vars g ↔
      ∀ u ∈ L.validDrive \ {L.exit},
        (∑ v ∈ L.driveInAdjSet u, g.flow (v, u)) -
          (∑ v ∈ L.driveAdjSet u, g.flow (u, v)) = vars.y u := Iff.rfl

/-- Exit-flow tail forcing `(18)` (`eq:flow_dash_tail_singlelane`): `g_{u, v} ≤ M y_{u}` for all
`(u, v) ∈ A`. -/
def OneWayExitTail (g : FlowAssignment μ ν) (M : ℝ := L.defaultBigM) : Prop :=
  ∀ e ∈ L.gridArcs, g.flow e ≤ M * vars.y e.1

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayExitTail`. -/
lemma oneWayExitTail_def (g : FlowAssignment μ ν) (M : ℝ := L.defaultBigM) :
    L.OneWayExitTail vars g M ↔ ∀ e ∈ L.gridArcs, g.flow e ≤ M * vars.y e.1 := Iff.rfl

/-- Exit-flow head forcing `(19)` (`eq:flow_dash_head_singlelane`): `g_{u, v} ≤ M y_{v}` for all
`(u, v) ∈ A`. -/
def OneWayExitHead (g : FlowAssignment μ ν) (M : ℝ := L.defaultBigM) : Prop :=
  ∀ e ∈ L.gridArcs, g.flow e ≤ M * vars.y e.2

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayExitHead`. -/
lemma oneWayExitHead_def (g : FlowAssignment μ ν) (M : ℝ := L.defaultBigM) :
    L.OneWayExitHead vars g M ↔ ∀ e ∈ L.gridArcs, g.flow e ≤ M * vars.y e.2 := Iff.rfl

/-- Combined exit-flow connectivity constraints `(16)`–`(20)`. -/
def OneWayExitConnectivity (g : FlowAssignment μ ν) (M : ℝ := L.defaultBigM) : Prop :=
  L.OneWayExitDest vars g ∧ L.OneWayExitOrigin vars g ∧ L.OneWayExitTail vars g M ∧
    L.OneWayExitHead vars g M ∧ L.FlowNonneg g

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayExitConnectivity`. -/
lemma oneWayExitConnectivity_def (g : FlowAssignment μ ν) (M : ℝ := L.defaultBigM) :
    L.OneWayExitConnectivity vars g M ↔
      L.OneWayExitDest vars g ∧ L.OneWayExitOrigin vars g ∧ L.OneWayExitTail vars g M ∧
        L.OneWayExitHead vars g M ∧ L.FlowNonneg g := Iff.rfl

/-- Section 3.1 identity `(21)` (`eq:inflow_outflow_oneway`): at every valid driving cell
`u ∈ D \ {(p, q), (r, s)}`, combined outgoing `f + g` flow equals combined incoming `f + g` flow. -/
theorem inflow_outflow_oneway {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f g : FlowAssignment μ ν} (hf : L.TwoWayFlowOrigin vars f) (hg : L.OneWayExitOrigin vars g) :
    ∀ u ∈ L.validDrive \ {L.entrance, L.exit},
      ∑ v ∈ L.driveAdjSet u, (f.flow (u, v) + g.flow (u, v)) =
        ∑ v ∈ L.driveInAdjSet u, (f.flow (v, u) + g.flow (v, u)) := by
  intro u hu
  obtain ⟨huD, hu_not⟩ := Finset.mem_sdiff.mp hu
  have hu_ne_ent : u ≠ L.entrance := fun h ↦
    hu_not (Finset.mem_insert.mpr (Or.inl h))
  have hu_ne_exit : u ≠ L.exit := fun h ↦
    hu_not (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
  have hf_u := (L.twoWayFlowOrigin_def vars f).mp hf u
    (Finset.mem_sdiff.mpr ⟨huD, fun h ↦ hu_ne_ent (Finset.mem_singleton.mp h)⟩)
  have hg_u := (L.oneWayExitOrigin_def vars g).mp hg u
    (Finset.mem_sdiff.mpr ⟨huD, fun h ↦ hu_ne_exit (Finset.mem_singleton.mp h)⟩)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith

/-- Entry-flow directionality bounds `(22)` (`eq:count_var_bounds`):
`z_{u, v} ≤ f_{u, v} ≤ M z_{u, v}` for all `(u, v) ∈ A`. -/
def OneWayFlowDirectionBounds (f : FlowAssignment μ ν) (z : DirectionAssignment μ ν)
    (M : ℝ := L.defaultBigM) : Prop :=
  ∀ e ∈ L.gridArcs, z.dir e ≤ f.flow e ∧ f.flow e ≤ M * z.dir e

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayFlowDirectionBounds`. -/
lemma oneWayFlowDirectionBounds_def (f : FlowAssignment μ ν) (z : DirectionAssignment μ ν)
    (M : ℝ := L.defaultBigM) :
    L.OneWayFlowDirectionBounds f z M ↔
      ∀ e ∈ L.gridArcs, z.dir e ≤ f.flow e ∧ f.flow e ≤ M * z.dir e := Iff.rfl

/-- Exit-flow directionality bounds `(23)` (`eq:count_dash_var_bounds`):
`z_{u, v} ≤ g_{u, v} ≤ M z_{u, v}` for all `(u, v) ∈ A`. -/
def OneWayExitDirectionBounds (g : FlowAssignment μ ν) (z : DirectionAssignment μ ν)
    (M : ℝ := L.defaultBigM) : Prop :=
  ∀ e ∈ L.gridArcs, z.dir e ≤ g.flow e ∧ g.flow e ≤ M * z.dir e

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayExitDirectionBounds`. -/
lemma oneWayExitDirectionBounds_def (g : FlowAssignment μ ν) (z : DirectionAssignment μ ν)
    (M : ℝ := L.defaultBigM) :
    L.OneWayExitDirectionBounds g z M ↔
      ∀ e ∈ L.gridArcs, z.dir e ≤ g.flow e ∧ g.flow e ≤ M * z.dir e := Iff.rfl

/-- Direction tail activation `(24)` (`eq:count_drive1`): `z_{u, v} ≤ y_{u}` on `A`. -/
def OneWayDirectionTail (z : DirectionAssignment μ ν) : Prop :=
  ∀ e ∈ L.gridArcs, z.dir e ≤ vars.y e.1

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayDirectionTail`. -/
lemma oneWayDirectionTail_def (z : DirectionAssignment μ ν) :
    L.OneWayDirectionTail vars z ↔ ∀ e ∈ L.gridArcs, z.dir e ≤ vars.y e.1 := Iff.rfl

/-- Direction head activation `(25)` (`eq:count_drive2`): `z_{u, v} ≤ y_{v}` on `A`. -/
def OneWayDirectionHead (z : DirectionAssignment μ ν) : Prop :=
  ∀ e ∈ L.gridArcs, z.dir e ≤ vars.y e.2

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayDirectionHead`. -/
lemma oneWayDirectionHead_def (z : DirectionAssignment μ ν) :
    L.OneWayDirectionHead vars z ↔ ∀ e ∈ L.gridArcs, z.dir e ≤ vars.y e.2 := Iff.rfl

/-- Anti-parallel one-way restriction `(26)` (`eq:flow_one_direction`):
`z_{u, v} + z_{v, u} ≤ 1` for every `(u, v) ∈ A`. -/
def OneWayAntiParallel (z : DirectionAssignment μ ν) : Prop :=
  ∀ e ∈ L.gridArcs, z.dir e + z.dir e.swap ≤ 1

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayAntiParallel`. -/
lemma oneWayAntiParallel_def (z : DirectionAssignment μ ν) :
    L.OneWayAntiParallel z ↔ ∀ e ∈ L.gridArcs, z.dir e + z.dir e.swap ≤ 1 := Iff.rfl

/-- Binary directionality `(28)` (`eq:binary_countvar`): `z_{u, v} ∈ {0, 1}` on `A`. -/
def BinaryDirection (z : DirectionAssignment μ ν) : Prop :=
  ∀ e ∈ L.gridArcs, z.dir e = 0 ∨ z.dir e = 1

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.BinaryDirection`. -/
lemma binaryDirection_def (z : DirectionAssignment μ ν) :
    L.BinaryDirection z ↔ ∀ e ∈ L.gridArcs, z.dir e = 0 ∨ z.dir e = 1 := Iff.rfl

/-- Nonnegativity and unit upper bound on `z` implied by `(28)`. -/
lemma BinaryDirection.bounds {L : GridLot μ ν} {z : DirectionAssignment μ ν}
    (hb : L.BinaryDirection z) {e : (Fin μ × Fin ν) × (Fin μ × Fin ν)} (he : e ∈ L.gridArcs) :
    0 ≤ z.dir e ∧ z.dir e ≤ 1 := by
  rcases (L.binaryDirection_def z).mp hb e he with h | h <;> constructor <;> linarith

/-- Complete one-way flow and direction connectivity constraints `(6)–(7), (15)–(17), (20),
(22)–(26), (28)`. -/
def OneWayConnectivity (f g : FlowAssignment μ ν) (z : DirectionAssignment μ ν)
    (M : ℝ := L.defaultBigM) : Prop :=
  L.TwoWayFlowOrigin vars f ∧ L.TwoWayFlowDest vars f ∧ L.FlowNonneg f ∧
    L.OneWayExitDest vars g ∧ L.OneWayExitOrigin vars g ∧ L.FlowNonneg g ∧
    L.OneWayFlowDirectionBounds f z M ∧ L.OneWayExitDirectionBounds g z M ∧
    L.OneWayDirectionTail vars z ∧ L.OneWayDirectionHead vars z ∧
    L.OneWayAntiParallel z ∧ L.BinaryDirection z

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayConnectivity`. -/
lemma oneWayConnectivity_def (f g : FlowAssignment μ ν) (z : DirectionAssignment μ ν)
    (M : ℝ := L.defaultBigM) :
    L.OneWayConnectivity vars f g z M ↔
      L.TwoWayFlowOrigin vars f ∧ L.TwoWayFlowDest vars f ∧ L.FlowNonneg f ∧
        L.OneWayExitDest vars g ∧ L.OneWayExitOrigin vars g ∧ L.FlowNonneg g ∧
        L.OneWayFlowDirectionBounds f z M ∧ L.OneWayExitDirectionBounds g z M ∧
        L.OneWayDirectionTail vars z ∧ L.OneWayDirectionHead vars z ∧
        L.OneWayAntiParallel z ∧ L.BinaryDirection z := Iff.rfl

/-- Literal one-way MIP feasibility `(3)–(7), (12)–(17), (20), (22)–(28)` (omitting `(1)`). -/
def OneWayMIPFeasibleLit (f g : FlowAssignment μ ν) (z : DirectionAssignment μ ν)
    (M : ℝ := L.defaultBigM) : Prop :=
  L.SinglePurposeDisagg vars ∧ L.Accessible vars ∧ L.OneWayConnectivity vars f g z M ∧
    L.FixedOneWayDrive vars ∧ L.BinaryLayout vars

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayMIPFeasibleLit`. -/
lemma oneWayMIPFeasibleLit_def (f g : FlowAssignment μ ν) (z : DirectionAssignment μ ν)
    (M : ℝ := L.defaultBigM) :
    L.OneWayMIPFeasibleLit vars f g z M ↔
      L.SinglePurposeDisagg vars ∧ L.Accessible vars ∧ L.OneWayConnectivity vars f g z M ∧
        L.FixedOneWayDrive vars ∧ L.BinaryLayout vars := Iff.rfl

/-- Repaired one-way MIP feasibility `(1), (3)–(7), (12)–(17), (20), (22)–(28)`. -/
def OneWayMIPFeasible (f g : FlowAssignment μ ν) (z : DirectionAssignment μ ν)
    (M : ℝ := L.defaultBigM) : Prop :=
  L.SinglePurpose vars ∧ L.Accessible vars ∧ L.OneWayConnectivity vars f g z M ∧
    L.FixedOneWayDrive vars ∧ L.BinaryLayout vars

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayMIPFeasible`. -/
lemma oneWayMIPFeasible_def (f g : FlowAssignment μ ν) (z : DirectionAssignment μ ν)
    (M : ℝ := L.defaultBigM) :
    L.OneWayMIPFeasible vars f g z M ↔
      L.SinglePurpose vars ∧ L.Accessible vars ∧ L.OneWayConnectivity vars f g z M ∧
        L.FixedOneWayDrive vars ∧ L.BinaryLayout vars := Iff.rfl

/-- Sound one-way feasibility implies literal feasibility. -/
lemma OneWayMIPFeasible.toLit {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (h : L.OneWayMIPFeasible vars f g z M) :
    L.OneWayMIPFeasibleLit vars f g z M := by
  rw [L.oneWayMIPFeasible_def vars f g z M, L.singlePurpose_def vars] at h
  rw [L.oneWayMIPFeasibleLit_def vars f g z M]
  exact ⟨h.1.2, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Redundancy claim from Section 3.2 (after `(23)`): when `0 ≤ M`, constraints `(22)–(25)` render
the big-`M` arc bounds `(8)–(9)` and `(18)–(19)` redundant, so `OneWayConnectivity` yields both
`TwoWayConnectivity` and `OneWayExitConnectivity`. -/
theorem oneWayConnectivity_implies_flowTailHead {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (hM : 0 ≤ M) (hconn : L.OneWayConnectivity vars f g z M) :
    L.TwoWayConnectivity vars f M ∧ L.OneWayExitConnectivity vars g M := by
  rw [L.oneWayConnectivity_def vars f g z M] at hconn
  rcases hconn with ⟨hf_orig, hf_dest, hf_nn, hg_dest, hg_orig, hg_nn, hfz, hgz, hzt, hzh, -, -⟩
  rw [L.oneWayFlowDirectionBounds_def f z M] at hfz
  rw [L.oneWayExitDirectionBounds_def g z M] at hgz
  rw [oneWayDirectionTail_def] at hzt
  rw [oneWayDirectionHead_def] at hzh
  rw [L.twoWayConnectivity_def vars f M, L.oneWayExitConnectivity_def vars g M,
    L.twoWayFlowTail_def vars f M, L.twoWayFlowHead_def vars f M,
    L.oneWayExitTail_def vars g M, L.oneWayExitHead_def vars g M]
  have hft : ∀ e ∈ L.gridArcs, f.flow e ≤ M * vars.y e.1 := fun e he ↦
    (hfz e he).2.trans (mul_le_mul_of_nonneg_left (hzt e he) hM)
  have hfh : ∀ e ∈ L.gridArcs, f.flow e ≤ M * vars.y e.2 := fun e he ↦
    (hfz e he).2.trans (mul_le_mul_of_nonneg_left (hzh e he) hM)
  have hgt : ∀ e ∈ L.gridArcs, g.flow e ≤ M * vars.y e.1 := fun e he ↦
    (hgz e he).2.trans (mul_le_mul_of_nonneg_left (hzt e he) hM)
  have hgh : ∀ e ∈ L.gridArcs, g.flow e ≤ M * vars.y e.2 := fun e he ↦
    (hgz e he).2.trans (mul_le_mul_of_nonneg_left (hzh e he) hM)
  exact ⟨⟨hf_orig, hf_dest, hft, hfh, hf_nn⟩, ⟨hg_dest, hg_orig, hgt, hgh, hg_nn⟩⟩

end Constraints

/-! ### 2. Active direction digraph, boundary vanishing, and dead-end exclusion -/

section Identities

variable {μ ν : ℕ} (L : GridLot μ ν)

/-- Directed subgraph on `Fin μ × Fin ν` retaining grid arcs with active direction `z_{u, v} = 1`.
-/
@[expose] def zActiveDigraph (z : DirectionAssignment μ ν) : Digraph (Fin μ × Fin ν) where
  Adj u v := (u, v) ∈ L.gridArcs ∧ z.dir (u, v) = 1

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.zActiveDigraph`. -/
@[simp] lemma zActiveDigraph_adj {L : GridLot μ ν} {z : DirectionAssignment μ ν}
    {u v : Fin μ × Fin ν} :
    (L.zActiveDigraph z).Adj u v ↔ (u, v) ∈ L.gridArcs ∧ z.dir (u, v) = 1 := Iff.rfl

/-- Because `(26)` forbids both `z_{u, v}` and `z_{v, u}` from equalling `1`, `zActiveDigraph` is
asymmetric (`¬(u → v ∧ v → u)`). -/
lemma zActiveDigraph_isAsymmetric {L : GridLot μ ν} {z : DirectionAssignment μ ν}
    (hanti : L.OneWayAntiParallel z) {u v : Fin μ × Fin ν} :
    ¬ ((L.zActiveDigraph z).Adj u v ∧ (L.zActiveDigraph z).Adj v u) := by
  rintro ⟨⟨huv, h1⟩, ⟨_, h2⟩⟩
  have hle := (L.oneWayAntiParallel_def z).mp hanti (u, v) huv
  dsimp [Prod.swap] at hle
  linarith

/-- Because `(26)` forbids anti-parallel active arcs, `zActiveDigraph` is oriented
(`Digraph.IsOriented`). -/
theorem isOriented_zActiveDigraph {L : GridLot μ ν} {z : DirectionAssignment μ ν}
    (hanti : L.OneWayAntiParallel z) : (L.zActiveDigraph z).IsOriented :=
  Digraph.isOriented_iff.mpr fun _ _ huv hvu ↦ zActiveDigraph_isAsymmetric hanti ⟨huv, hvu⟩

/-- Every arc of `zActiveDigraph` joins two active driving cells under `(24)–(25)` and binary
`y`. -/
lemma zActiveDigraph_sub_activeDriveDigraph {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} (hb : L.BinaryLayout vars)
    (hzt : L.OneWayDirectionTail vars z) (hzh : L.OneWayDirectionHead vars z)
    {u v : Fin μ × Fin ν} (huv : (L.zActiveDigraph z).Adj u v) :
    (L.activeDriveDigraph vars).Adj u v := by
  obtain ⟨harc, hz1⟩ := zActiveDigraph_adj.mp huv
  have hdig : L.driveDigraph.Adj u v := mem_gridArcs.mp harc
  have huD : u ∈ L.validDrive := (driveDigraph_adj.mp hdig).1
  have hvD : v ∈ L.validDrive := (driveDigraph_adj.mp hdig).2.1
  have hu1 : vars.y u = 1 := by
    have := (L.oneWayDirectionTail_def vars z).mp hzt (u, v) harc
    rcases ((L.binaryLayout_def vars).mp hb).2.2 u huD with h0 | h1 <;> linarith
  have hv1 : vars.y v = 1 := by
    have := (L.oneWayDirectionHead_def vars z).mp hzh (u, v) harc
    rcases ((L.binaryLayout_def vars).mp hb).2.2 v hvD with h0 | h1 <;> linarith
  exact activeDriveDigraph_adj.mpr
    ⟨mem_activeDriveSet.mpr ⟨huD, hu1⟩, mem_activeDriveSet.mpr ⟨hvD, hv1⟩, hdig⟩

/-- Section 3.2 prose claim (`main_v3.tex:578`): under `(22), (23), (28)`, on any arc `(u, v) ∈ A`
either `z_{u, v} = 1`, `f_{u, v} > 0`, and `g_{u, v} > 0` simultaneously, or all three vanish. -/
theorem dir_eq_one_iff_flows_pos {L : GridLot μ ν} {f g : FlowAssignment μ ν}
    {z : DirectionAssignment μ ν} {M : ℝ} (hfz : L.OneWayFlowDirectionBounds f z M)
    (hgz : L.OneWayExitDirectionBounds g z M) (hbz : L.BinaryDirection z)
    {e : (Fin μ × Fin ν) × (Fin μ × Fin ν)} (he : e ∈ L.gridArcs) :
    (z.dir e = 1 ↔ 0 < f.flow e) ∧ (z.dir e = 1 ↔ 0 < g.flow e) ∧
      (f.flow e = 0 ↔ g.flow e = 0) := by
  obtain ⟨hf_lo, hf_hi⟩ := (L.oneWayFlowDirectionBounds_def f z M).mp hfz e he
  obtain ⟨hg_lo, hg_hi⟩ := (L.oneWayExitDirectionBounds_def g z M).mp hgz e he
  rcases (L.binaryDirection_def z).mp hbz e he with hz0 | hz1
  · rw [hz0] at hf_lo hf_hi hg_lo hg_hi
    rw [mul_zero] at hf_hi hg_hi
    have hf0 : f.flow e = 0 := le_antisymm hf_hi hf_lo
    have hg0 : g.flow e = 0 := le_antisymm hg_hi hg_lo
    simp [hz0, hf0, hg0]
  · rw [hz1] at hf_lo hg_lo
    have hfpos : 0 < f.flow e := by linarith
    have hgpos : 0 < g.flow e := by linarith
    refine ⟨⟨fun _ ↦ hfpos, fun _ ↦ hz1⟩, ⟨fun _ ↦ hgpos, fun _ ↦ hz1⟩, ?_⟩
    exact ⟨fun hf0 ↦ absurd hf0 hfpos.ne', fun hg0 ↦ absurd hg0 hgpos.ne'⟩

/-- Telescoping identity for `g`: summing `inflow - outflow` over `D \ {(r, s)}` yields
`outflow(r, s) - inflow(r, s)`. -/
theorem exit_inflow_sub_outflow_sum_eq (L : GridLot μ ν) (g : FlowAssignment μ ν) :
    ∑ u ∈ L.validDrive \ {L.exit},
        ((∑ v ∈ L.driveInAdjSet u, g.flow (v, u)) - ∑ v ∈ L.driveAdjSet u, g.flow (u, v)) =
      (∑ v ∈ L.driveAdjSet L.exit, g.flow (L.exit, v)) -
        ∑ u ∈ L.driveInAdjSet L.exit, g.flow (u, L.exit) := by
  have hex_univ : ∑ u : Fin μ × Fin ν, TauCeti.excessAt (L.toGridAssignment g) u = 0 :=
    TauCeti.sum_excessAt _
  have hex_off : ∀ u ∉ L.validDrive, TauCeti.excessAt (L.toGridAssignment g) u = 0 := by
    intro u hu
    rw [excessAt_toGridAssignment]
    have h1 : ∑ v ∈ L.driveInAdjSet u, g.flow (v, u) = 0 := Finset.sum_eq_zero fun _ hv ↦
      False.elim (hu (driveDigraph_adj.mp (mem_driveInAdjSet.mp hv)).2.1)
    have h2 : ∑ v ∈ L.driveAdjSet u, g.flow (u, v) = 0 := Finset.sum_eq_zero fun _ hv ↦
      False.elim (hu (driveDigraph_adj.mp (mem_driveAdjSet.mp hv)).1)
    rw [h1, h2, sub_zero]
  have hex_valid : ∑ u ∈ L.validDrive, TauCeti.excessAt (L.toGridAssignment g) u = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ L.validDrive) fun u _ hu ↦ hex_off u hu]
    exact hex_univ
  have hsdiff_eq (s : Finset (Fin μ × Fin ν)) :
      ∑ u ∈ s, ((∑ v ∈ L.driveInAdjSet u, g.flow (v, u)) - ∑ v ∈ L.driveAdjSet u, g.flow (u, v)) =
        ∑ u ∈ s, TauCeti.excessAt (L.toGridAssignment g) u :=
    Finset.sum_congr rfl fun u _ ↦ (excessAt_toGridAssignment L g u).symm
  rw [hsdiff_eq]
  by_cases hexit : L.exit ∈ L.validDrive
  · have hsdiff : L.validDrive \ {L.exit} = L.validDrive.erase L.exit := by
      ext u; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
    have hsplit := Finset.add_sum_erase L.validDrive (TauCeti.excessAt (L.toGridAssignment g)) hexit
    rw [hsdiff]
    linarith [excessAt_toGridAssignment L g L.exit]
  · have hsdiff : L.validDrive \ {L.exit} = L.validDrive := by
      ext u; simp only [Finset.mem_sdiff, Finset.mem_singleton, and_iff_left_iff_imp]
      intro hu heq; exact hexit (heq ▸ hu)
    rw [hsdiff, hex_valid]
    linarith [hex_off L.exit hexit, excessAt_toGridAssignment L g L.exit]

/-- Section 3.2 prose claim (`main_v3.tex:589–590`): all exit-commodity flow `g` incoming to
`(r, s)` vanishes. -/
theorem inflow_exit_eq_zero {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {g : FlowAssignment μ ν} (hexit : L.exit ∈ L.validDrive)
    (hfix : L.FixedOneWayDrive vars) (horig : L.OneWayExitOrigin vars g)
    (hdest : L.OneWayExitDest vars g) (hnn : L.FlowNonneg g) :
    ∀ u ∈ L.driveInAdjSet L.exit, g.flow (u, L.exit) = 0 := by
  rw [fixedOneWayDrive_def] at hfix
  rw [oneWayExitOrigin_def] at horig
  rw [oneWayExitDest_def] at hdest
  rw [flowNonneg_def] at hnn
  have hy_exit : vars.y L.exit = 1 :=
    hfix L.exit (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hsum_eq :
      ∑ u ∈ L.validDrive \ {L.exit},
          ((∑ v ∈ L.driveInAdjSet u, g.flow (v, u)) - ∑ v ∈ L.driveAdjSet u, g.flow (u, v)) =
        (∑ u ∈ L.validDrive, vars.y u) - 1 := by
    calc
      ∑ u ∈ L.validDrive \ {L.exit},
          ((∑ v ∈ L.driveInAdjSet u, g.flow (v, u)) - ∑ v ∈ L.driveAdjSet u, g.flow (u, v)) =
        ∑ u ∈ L.validDrive \ {L.exit}, vars.y u :=
          Finset.sum_congr rfl fun u hu ↦ horig u hu
      _ = (∑ u ∈ L.validDrive, vars.y u) - vars.y L.exit := by
          have hsdiff : L.validDrive \ {L.exit} = L.validDrive.erase L.exit := by
            ext u; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
          rw [hsdiff]
          linarith [Finset.add_sum_erase L.validDrive vars.y hexit]
      _ = (∑ u ∈ L.validDrive, vars.y u) - 1 := by rw [hy_exit]
  have hdest' : ∑ v ∈ L.driveAdjSet L.exit, g.flow (L.exit, v) =
      (∑ u ∈ L.validDrive, vars.y u) - 1 := hdest
  have hzero_sum : ∑ u ∈ L.driveInAdjSet L.exit, g.flow (u, L.exit) = 0 := by
    linarith [exit_inflow_sub_outflow_sum_eq L g, hdest']
  have hnonneg : ∀ u ∈ L.driveInAdjSet L.exit, 0 ≤ g.flow (u, L.exit) := fun u hu ↦
    hnn (u, L.exit) (mem_gridArcs.mpr (mem_driveInAdjSet.mp hu))
  exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero_sum

/-- Section 3.2 prose claim (`main_v3.tex:590`): all outgoing `f`, `z`, and `g` values from
`(p, q)` vanish. -/
theorem outflow_entrance_dir_eq_zero {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (hent : L.entrance ∈ L.validDrive) (hfix : L.FixedOneWayDrive vars)
    (hconn : L.OneWayConnectivity vars f g z M) :
    ∀ v ∈ L.driveAdjSet L.entrance,
      f.flow (L.entrance, v) = 0 ∧ z.dir (L.entrance, v) = 0 ∧ g.flow (L.entrance, v) = 0 := by
  rw [L.oneWayConnectivity_def vars f g z M] at hconn
  rcases hconn with ⟨hf_orig, hf_dest, hf_nn, -, -, -, hfz, hgz, -, -, -, hbz⟩
  have hfix2 : L.FixedTwoWayDrive vars := (L.fixedTwoWayDrive_def vars).mpr fun a ha ↦ by
    apply (L.fixedOneWayDrive_def vars).mp hfix a
    rcases Finset.mem_union.mp ha with hQ | hE
    · exact Finset.mem_union_left _ hQ
    · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _ |> fun h ↦
        (Finset.mem_singleton.mp hE).symm ▸ h)
  have hf0 := outflow_entrance_eq_zero hent hfix2 hf_orig hf_dest hf_nn
  intro v hv
  have he : (L.entrance, v) ∈ L.gridArcs := mem_gridArcs.mpr (mem_driveAdjSet.mp hv)
  have hfv0 := hf0 v hv
  have hiff := dir_eq_one_iff_flows_pos hfz hgz hbz he
  have hz0 : z.dir (L.entrance, v) = 0 := by
    rcases (L.binaryDirection_def z).mp hbz (L.entrance, v) he with h | h
    · exact h
    · have := hiff.1.mp h; linarith
  have hg0 : g.flow (L.entrance, v) = 0 := hiff.2.2.mp hfv0
  exact ⟨hfv0, hz0, hg0⟩

/-- Section 3.2 prose claim (`main_v3.tex:590`): all incoming `g`, `z`, and `f` values to `(r, s)`
vanish. -/
theorem inflow_exit_dir_eq_zero {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (hexit : L.exit ∈ L.validDrive) (hfix : L.FixedOneWayDrive vars)
    (hconn : L.OneWayConnectivity vars f g z M) :
    ∀ u ∈ L.driveInAdjSet L.exit,
      g.flow (u, L.exit) = 0 ∧ z.dir (u, L.exit) = 0 ∧ f.flow (u, L.exit) = 0 := by
  rw [L.oneWayConnectivity_def vars f g z M] at hconn
  rcases hconn with ⟨-, -, -, hg_dest, hg_orig, hg_nn, hfz, hgz, -, -, -, hbz⟩
  have hg0 := inflow_exit_eq_zero hexit hfix hg_orig hg_dest hg_nn
  intro u hu
  have he : (u, L.exit) ∈ L.gridArcs := mem_gridArcs.mpr (mem_driveInAdjSet.mp hu)
  have hgu0 := hg0 u hu
  have hiff := dir_eq_one_iff_flows_pos hfz hgz hbz he
  have hz0 : z.dir (u, L.exit) = 0 := by
    rcases (L.binaryDirection_def z).mp hbz (u, L.exit) he with h | h
    · exact h
    · have := hiff.2.1.mp h; linarith
  have hf0 : f.flow (u, L.exit) = 0 := hiff.2.2.mpr hgu0
  exact ⟨hgu0, hz0, hf0⟩

/-- On any one-way feasible flow solution with `entrance ≠ exit`, the exit sends out at most one
active direction arc (`∑_{v ∈ D_{rs}} z_{(r, s), v} ≤ 1`). -/
theorem out_dir_exit_le_one {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (hne : L.entrance ≠ L.exit) (hexit : L.exit ∈ L.validDrive)
    (hfix : L.FixedOneWayDrive vars) (hconn : L.OneWayConnectivity vars f g z M) :
    ∑ v ∈ L.driveAdjSet L.exit, z.dir (L.exit, v) ≤ 1 := by
  have hy_exit : vars.y L.exit = 1 := (L.fixedOneWayDrive_def vars).mp hfix L.exit
    (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have h_in0 : ∑ u ∈ L.driveInAdjSet L.exit, f.flow (u, L.exit) = 0 :=
    Finset.sum_eq_zero fun u hu ↦ (inflow_exit_dir_eq_zero hexit hfix hconn u hu).2.2
  rcases (L.oneWayConnectivity_def vars f g z M).mp hconn with
    ⟨hf_orig, -, -, -, -, -, hfz, -, -, -, -, -⟩
  have hf_exit := (L.twoWayFlowOrigin_def vars f).mp hf_orig L.exit (Finset.mem_sdiff.mpr
    ⟨hexit, fun h ↦ hne.symm (Finset.mem_singleton.mp h)⟩)
  have hsum_le : ∑ v ∈ L.driveAdjSet L.exit, z.dir (L.exit, v) ≤
      ∑ v ∈ L.driveAdjSet L.exit, f.flow (L.exit, v) :=
    Finset.sum_le_sum fun v hv ↦
      ((L.oneWayFlowDirectionBounds_def f z M).mp hfz (L.exit, v)
        (mem_gridArcs.mpr (mem_driveAdjSet.mp hv))).1
  linarith

/-- On any one-way feasible flow solution with `entrance ≠ exit`, the entrance receives at most one
active direction arc (`∑_{u ∈ D⁻¹_{pq}} z_{u, (p, q)} ≤ 1`). -/
theorem in_dir_entrance_le_one {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (hne : L.entrance ≠ L.exit) (hent : L.entrance ∈ L.validDrive)
    (hfix : L.FixedOneWayDrive vars) (hconn : L.OneWayConnectivity vars f g z M) :
    ∑ u ∈ L.driveInAdjSet L.entrance, z.dir (u, L.entrance) ≤ 1 := by
  have hy_ent : vars.y L.entrance = 1 := (L.fixedOneWayDrive_def vars).mp hfix L.entrance
    (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have h_out0 : ∑ v ∈ L.driveAdjSet L.entrance, g.flow (L.entrance, v) = 0 :=
    Finset.sum_eq_zero fun v hv ↦ (outflow_entrance_dir_eq_zero hent hfix hconn v hv).2.2
  rcases (L.oneWayConnectivity_def vars f g z M).mp hconn with
    ⟨-, -, -, -, hg_orig, -, -, hgz, -, -, -, -⟩
  have hg_ent := (L.oneWayExitOrigin_def vars g).mp hg_orig L.entrance (Finset.mem_sdiff.mpr
    ⟨hent, fun h ↦ hne (Finset.mem_singleton.mp h)⟩)
  have hsum_le : ∑ u ∈ L.driveInAdjSet L.entrance, z.dir (u, L.entrance) ≤
      ∑ u ∈ L.driveInAdjSet L.entrance, g.flow (u, L.entrance) :=
    Finset.sum_le_sum fun u hu ↦
      ((L.oneWayExitDirectionBounds_def g z M).mp hgz (u, L.entrance)
        (mem_gridArcs.mpr (mem_driveInAdjSet.mp hu))).1
  linarith

/-- Dead-end avoidance (out-arc): every active driving field `u ≠ (p, q)` has at least one active
outgoing direction arc (`∑_{v ∈ D_{u}} z_{u, v} ≥ y_{u}`). -/
theorem one_le_out_dir_of_active {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (hconn : L.OneWayConnectivity vars f g z M)
    {u : Fin μ × Fin ν} (hu : u ∈ L.activeDriveSet vars) (hne : u ≠ L.entrance) :
    1 ≤ ∑ v ∈ L.driveAdjSet u, z.dir (u, v) := by
  rw [L.oneWayConnectivity_def vars f g z M] at hconn
  rcases hconn with ⟨hf_orig, -, hf_nn, -, -, -, hfz, hgz, -, -, -, hbz⟩
  rw [twoWayFlowOrigin_def] at hf_orig
  rw [flowNonneg_def] at hf_nn
  obtain ⟨huD, hu1⟩ := mem_activeDriveSet.mp hu
  have hf_u := hf_orig u (Finset.mem_sdiff.mpr ⟨huD, fun h ↦ hne (Finset.mem_singleton.mp h)⟩)
  have hin_nn : 0 ≤ ∑ v ∈ L.driveInAdjSet u, f.flow (v, u) := Finset.sum_nonneg fun v hv ↦
    hf_nn (v, u) (mem_gridArcs.mpr (mem_driveInAdjSet.mp hv))
  have hout_pos : 0 < ∑ v ∈ L.driveAdjSet u, f.flow (u, v) := by linarith
  obtain ⟨v, hv, hfv⟩ : ∃ v ∈ L.driveAdjSet u, 0 < f.flow (u, v) := by
    by_contra hnone; push Not at hnone
    exact absurd (lt_of_lt_of_le hout_pos (Finset.sum_nonpos hnone)) (lt_irrefl _)
  have he : (u, v) ∈ L.gridArcs := mem_gridArcs.mpr (mem_driveAdjSet.mp hv)
  have hz1 : z.dir (u, v) = 1 := (dir_eq_one_iff_flows_pos hfz hgz hbz he).1.mpr hfv
  have hnn : ∀ w ∈ L.driveAdjSet u, 0 ≤ z.dir (u, w) := fun w hw ↦ by
    rcases (L.binaryDirection_def z).mp hbz (u, w)
      (mem_gridArcs.mpr (mem_driveAdjSet.mp hw)) with h0 | h1 <;> linarith
  have hle : z.dir (u, v) ≤ ∑ w ∈ L.driveAdjSet u, z.dir (u, w) :=
    Finset.single_le_sum (s := L.driveAdjSet u) (f := fun w ↦ z.dir (u, w)) hnn hv
  linarith

/-- Existence of an active outgoing arc in `zActiveDigraph` for any active `u ≠ (p, q)`. -/
lemma exists_out_arc_zActiveDigraph {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (hconn : L.OneWayConnectivity vars f g z M)
    {u : Fin μ × Fin ν} (hu : u ∈ L.activeDriveSet vars) (hne : u ≠ L.entrance) :
    ∃ v, (L.zActiveDigraph z).Adj u v := by
  have hge := one_le_out_dir_of_active hconn hu hne
  have hbz := ((L.oneWayConnectivity_def vars f g z M).mp hconn).2.2.2.2.2.2.2.2.2.2.2
  by_contra hnone; push Not at hnone
  have hsum0 : ∑ v ∈ L.driveAdjSet u, z.dir (u, v) = 0 := Finset.sum_eq_zero fun v hv ↦ by
    have he : (u, v) ∈ L.gridArcs := mem_gridArcs.mpr (mem_driveAdjSet.mp hv)
    rcases (L.binaryDirection_def z).mp hbz (u, v) he with h0 | h1
    · exact h0
    · exact absurd (zActiveDigraph_adj.mpr ⟨he, h1⟩) (hnone v)
  rw [hsum0] at hge; exact absurd hge (by norm_num)

/-- Dead-end avoidance (in-arc): every active driving field `u ≠ (r, s)` has at least one active
incoming direction arc (`∑_{v ∈ D⁻¹_{u}} z_{v, u} ≥ y_{u}`). -/
theorem one_le_in_dir_of_active {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (hconn : L.OneWayConnectivity vars f g z M)
    {u : Fin μ × Fin ν} (hu : u ∈ L.activeDriveSet vars) (hne : u ≠ L.exit) :
    1 ≤ ∑ v ∈ L.driveInAdjSet u, z.dir (v, u) := by
  rw [L.oneWayConnectivity_def vars f g z M] at hconn
  rcases hconn with ⟨-, -, -, -, hg_orig, hg_nn, hfz, hgz, -, -, -, hbz⟩
  rw [oneWayExitOrigin_def] at hg_orig
  rw [flowNonneg_def] at hg_nn
  obtain ⟨huD, hu1⟩ := mem_activeDriveSet.mp hu
  have hg_u := hg_orig u (Finset.mem_sdiff.mpr ⟨huD, fun h ↦ hne (Finset.mem_singleton.mp h)⟩)
  have hout_nn : 0 ≤ ∑ v ∈ L.driveAdjSet u, g.flow (u, v) := Finset.sum_nonneg fun v hv ↦
    hg_nn (u, v) (mem_gridArcs.mpr (mem_driveAdjSet.mp hv))
  have hin_pos : 0 < ∑ v ∈ L.driveInAdjSet u, g.flow (v, u) := by linarith
  obtain ⟨v, hv, hgv⟩ : ∃ v ∈ L.driveInAdjSet u, 0 < g.flow (v, u) := by
    by_contra hnone; push Not at hnone
    exact absurd (lt_of_lt_of_le hin_pos (Finset.sum_nonpos hnone)) (lt_irrefl _)
  have he : (v, u) ∈ L.gridArcs := mem_gridArcs.mpr (mem_driveInAdjSet.mp hv)
  have hz1 : z.dir (v, u) = 1 := (dir_eq_one_iff_flows_pos hfz hgz hbz he).2.1.mpr hgv
  have hnn : ∀ w ∈ L.driveInAdjSet u, 0 ≤ z.dir (w, u) := fun w hw ↦ by
    rcases (L.binaryDirection_def z).mp hbz (w, u)
      (mem_gridArcs.mpr (mem_driveInAdjSet.mp hw)) with h0 | h1 <;> linarith
  have hle : z.dir (v, u) ≤ ∑ w ∈ L.driveInAdjSet u, z.dir (w, u) :=
    Finset.single_le_sum (s := L.driveInAdjSet u) (f := fun w ↦ z.dir (w, u)) hnn hv
  linarith

/-- Existence of an active incoming arc in `zActiveDigraph` for any active `u ≠ (r, s)`. -/
lemma exists_in_arc_zActiveDigraph {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (hconn : L.OneWayConnectivity vars f g z M)
    {u : Fin μ × Fin ν} (hu : u ∈ L.activeDriveSet vars) (hne : u ≠ L.exit) :
    ∃ v, (L.zActiveDigraph z).Adj v u := by
  have hge := one_le_in_dir_of_active hconn hu hne
  have hbz := ((L.oneWayConnectivity_def vars f g z M).mp hconn).2.2.2.2.2.2.2.2.2.2.2
  by_contra hnone; push Not at hnone
  have hsum0 : ∑ v ∈ L.driveInAdjSet u, z.dir (v, u) = 0 := Finset.sum_eq_zero fun v hv ↦ by
    have he : (v, u) ∈ L.gridArcs := mem_gridArcs.mpr (mem_driveInAdjSet.mp hv)
    rcases (L.binaryDirection_def z).mp hbz (v, u) he with h0 | h1
    · exact h0
    · exact absurd (zActiveDigraph_adj.mpr ⟨he, h1⟩) (hnone v)
  rw [hsum0] at hge; exact absurd hge (by norm_num)

/-- Dead-end avoidance (prose `main_v3.tex:587`): every valid driving field
`u ∈ D \ {(p, q), (r, s)}` satisfies `∑_{v ∈ D_{u}} y_{v} ≥ 2 y_{u}`, so no active interior cell is
a leaf/cul-de-sac. -/
theorem two_le_active_neighbors_of_active {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (hb : L.BinaryLayout vars) (hconn : L.OneWayConnectivity vars f g z M) :
    ∀ u ∈ L.validDrive \ {L.entrance, L.exit},
      2 * vars.y u ≤ ∑ v ∈ L.driveAdjSet u, vars.y v := by
  intro u hu
  obtain ⟨huD, hu_not⟩ := Finset.mem_sdiff.mp hu
  have hu_ne_ent : u ≠ L.entrance := fun h ↦ hu_not (Finset.mem_insert.mpr (Or.inl h))
  have hu_ne_exit : u ≠ L.exit := fun h ↦
    hu_not (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
  rcases ((L.binaryLayout_def vars).mp hb).2.2 u huD with h0 | h1
  · rw [h0, mul_zero]
    exact Finset.sum_nonneg fun v hv ↦
      ((L.nonnegLayout_def vars).mp hb.nonneg).2.2 v (mem_validDrive_of_mem_driveAdjSet hv)
  · rw [h1, mul_one]
    have hu_act : u ∈ L.activeDriveSet vars := mem_activeDriveSet.mpr ⟨huD, h1⟩
    obtain ⟨v₁, hv₁⟩ := exists_out_arc_zActiveDigraph hconn hu_act hu_ne_ent
    obtain ⟨v₂, hv₂⟩ := exists_in_arc_zActiveDigraph hconn hu_act hu_ne_exit
    have hconn' := (L.oneWayConnectivity_def vars f g z M).mp hconn
    have hzt := hconn'.2.2.2.2.2.2.2.2.1
    have hzh := hconn'.2.2.2.2.2.2.2.2.2.1
    have hanti := hconn'.2.2.2.2.2.2.2.2.2.2.1
    have hne12 : v₁ ≠ v₂ := fun heq ↦ zActiveDigraph_isAsymmetric hanti ⟨heq ▸ hv₁, hv₂⟩
    have hv₁_mem : v₁ ∈ L.driveAdjSet u :=
      mem_driveAdjSet.mpr (mem_gridArcs.mp (zActiveDigraph_adj.mp hv₁).1)
    have hv₂_mem : v₂ ∈ L.driveAdjSet u :=
      mem_driveAdjSet_comm.mpr (mem_driveAdjSet.mpr (mem_gridArcs.mp (zActiveDigraph_adj.mp hv₂).1))
    have hsub : ({v₁, v₂} : Finset (Fin μ × Fin ν)) ⊆ L.driveAdjSet u := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hv₁_mem
      · rwa [Finset.mem_singleton.mp hw']
    have hy1 : vars.y v₁ = 1 := (mem_activeDriveSet.mp (activeDriveDigraph_adj.mp
      (zActiveDigraph_sub_activeDriveDigraph hb hzt hzh hv₁)).2.1).2
    have hy2 : vars.y v₂ = 1 := (mem_activeDriveSet.mp (activeDriveDigraph_adj.mp
      (zActiveDigraph_sub_activeDriveDigraph hb hzt hzh hv₂)).1).2
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub fun w hw _ ↦
      ((L.nonnegLayout_def vars).mp hb.nonneg).2.2 w (mem_validDrive_of_mem_driveAdjSet hw)
    rw [Finset.sum_pair hne12, hy1, hy2] at hsum_le
    linarith

/-- One-way active directed connectivity predicate: every active driving field `u ∈ D^{act}` has
a directed `z`-path to the entrance `(p, q)` and a directed `z`-path from the exit `(r, s)`. -/
def OneWayDirectedConnected (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν) : Prop :=
  ∀ u ∈ L.activeDriveSet vars,
    ReflTransGen (L.zActiveDigraph z).Adj u L.entrance ∧
      ReflTransGen (L.zActiveDigraph z).Adj L.exit u

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayDirectedConnected`. -/
lemma oneWayDirectedConnected_def (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν) :
    L.OneWayDirectedConnected vars z ↔
      ∀ u ∈ L.activeDriveSet vars,
        ReflTransGen (L.zActiveDigraph z).Adj u L.entrance ∧
          ReflTransGen (L.zActiveDigraph z).Adj L.exit u := Iff.rfl

/-- Any one-way connectivity solution `(f, g, z)` guarantees directed `z`-paths from `(r, s)` to
every active driving cell `u` and from `u` to `(p, q)`. -/
theorem oneWayConnectivity_implies_directedConnected {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν}
    {M : ℝ} (hb : L.BinaryLayout vars) (hconn : L.OneWayConnectivity vars f g z M) :
    L.OneWayDirectedConnected vars z := by
  classical
  rw [L.oneWayConnectivity_def vars f g z M] at hconn
  rcases hconn with ⟨hf_orig, -, hf_nn, -, hg_orig, hg_nn, hfz, hgz, hzt, hzh, -, hbz⟩
  rw [twoWayFlowOrigin_def] at hf_orig
  rw [flowNonneg_def] at hf_nn hg_nn
  rw [oneWayExitOrigin_def] at hg_orig
  rw [L.oneWayFlowDirectionBounds_def f z M] at hfz
  rw [L.oneWayExitDirectionBounds_def g z M] at hgz
  rw [binaryDirection_def] at hbz
  intro u hu
  constructor
  · by_contra hnot
    let S := (L.activeDriveSet vars).filter fun w ↦
      ¬ ReflTransGen (L.zActiveDigraph z).Adj w L.entrance
    have hS_no : L.entrance ∉ S := fun h ↦ (Finset.mem_filter.mp h).2 ReflTransGen.refl
    have hcut_eq : (∑ w ∈ S, - TauCeti.excessAt (L.toGridAssignment f) w) =
        arrowSum (L.toGridAssignment f) S Sᶜ - arrowSum (L.toGridAssignment f) Sᶜ S := by
      rw [Finset.sum_neg_distrib, TauCeti.sum_excessAt_eq_arrowSum_sub]; ring
    have hlhs : ∑ w ∈ S, - TauCeti.excessAt (L.toGridAssignment f) w = (S.card : ℝ) := by
      have hterm : ∀ w ∈ S, - TauCeti.excessAt (L.toGridAssignment f) w = 1 := fun w hw ↦ by
        rw [excessAt_toGridAssignment]
        have hw_act := (Finset.mem_filter.mp hw).1
        have hbal := hf_orig w (Finset.mem_sdiff.mpr ⟨(mem_activeDriveSet.mp hw_act).1,
          fun heq ↦ hS_no (Finset.mem_singleton.mp heq ▸ hw)⟩)
        linarith [(mem_activeDriveSet.mp hw_act).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hout0 : arrowSum (L.toGridAssignment f) S Sᶜ = 0 := by
      rw [TauCeti.arrowSum_def]
      refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb' ↦
        Finset.sum_eq_zero fun e _ ↦ ?_
      have he : (a, b) ∈ L.gridArcs := mem_gridArcs.mpr e.down
      rcases hbz (a, b) he with hz0 | hz1
      · have hle := (hfz (a, b) he).2
        rw [hz0, mul_zero] at hle
        rw [toGridAssignment_def]; linarith [hf_nn (a, b) he]
      · exfalso
        have hz_adj : (L.zActiveDigraph z).Adj a b := zActiveDigraph_adj.mpr ⟨he, hz1⟩
        have hb_act := (activeDriveDigraph_adj.mp
          (zActiveDigraph_sub_activeDriveDigraph hb hzt hzh hz_adj)).2.1
        have hreach : ReflTransGen (L.zActiveDigraph z).Adj b L.entrance := by
          by_contra hr; exact Finset.mem_compl.mp hb' (Finset.mem_filter.mpr ⟨hb_act, hr⟩)
        exact (Finset.mem_filter.mp ha).2 (ReflTransGen.head hz_adj hreach)
    have hin_nn : 0 ≤ arrowSum (L.toGridAssignment f) Sᶜ S :=
      TauCeti.arrowSum_nonneg (fun a b e ↦ hf_nn (a, b) (mem_gridArcs.mpr e.down)) Sᶜ S
    have hpos : (0 : ℝ) < S.card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hnot⟩⟩)
    linarith
  · by_contra hnot
    let S := (L.activeDriveSet vars).filter fun w ↦
      ¬ ReflTransGen (L.zActiveDigraph z).Adj L.exit w
    have hS_no : L.exit ∉ S := fun h ↦ (Finset.mem_filter.mp h).2 ReflTransGen.refl
    have hcut_eq : ∑ w ∈ S, TauCeti.excessAt (L.toGridAssignment g) w =
        arrowSum (L.toGridAssignment g) Sᶜ S - arrowSum (L.toGridAssignment g) S Sᶜ :=
      TauCeti.sum_excessAt_eq_arrowSum_sub _ _
    have hlhs : ∑ w ∈ S, TauCeti.excessAt (L.toGridAssignment g) w = (S.card : ℝ) := by
      have hterm : ∀ w ∈ S, TauCeti.excessAt (L.toGridAssignment g) w = 1 := fun w hw ↦ by
        rw [excessAt_toGridAssignment]
        have hw_act := (Finset.mem_filter.mp hw).1
        have hbal := hg_orig w (Finset.mem_sdiff.mpr ⟨(mem_activeDriveSet.mp hw_act).1,
          fun heq ↦ hS_no (Finset.mem_singleton.mp heq ▸ hw)⟩)
        linarith [(mem_activeDriveSet.mp hw_act).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hin0 : arrowSum (L.toGridAssignment g) Sᶜ S = 0 := by
      rw [TauCeti.arrowSum_def]
      refine Finset.sum_eq_zero fun a ha' ↦ Finset.sum_eq_zero fun b hbS ↦
        Finset.sum_eq_zero fun e _ ↦ ?_
      have he : (a, b) ∈ L.gridArcs := mem_gridArcs.mpr e.down
      rcases hbz (a, b) he with hz0 | hz1
      · have hle := (hgz (a, b) he).2
        rw [hz0, mul_zero] at hle
        rw [toGridAssignment_def]; linarith [hg_nn (a, b) he]
      · exfalso
        have hz_adj : (L.zActiveDigraph z).Adj a b := zActiveDigraph_adj.mpr ⟨he, hz1⟩
        have ha_act := (activeDriveDigraph_adj.mp
          (zActiveDigraph_sub_activeDriveDigraph hb hzt hzh hz_adj)).1
        have hreach : ReflTransGen (L.zActiveDigraph z).Adj L.exit a := by
          by_contra hr; exact Finset.mem_compl.mp ha' (Finset.mem_filter.mpr ⟨ha_act, hr⟩)
        exact (Finset.mem_filter.mp hbS).2 (ReflTransGen.tail hreach hz_adj)
    have hout_nn : 0 ≤ arrowSum (L.toGridAssignment g) S Sᶜ :=
      TauCeti.arrowSum_nonneg (fun a b e ↦ hg_nn (a, b) (mem_gridArcs.mpr e.down)) S Sᶜ
    have hpos : (0 : ℝ) < S.card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hnot⟩⟩)
    linarith

end Identities

end GridLot

end Papers.arxiv_2506_09961
