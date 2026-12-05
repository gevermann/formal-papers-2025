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

public import Papers.arxiv_2506_09961.OneWayFlow
public import Papers.arxiv_2506_09961.TwoWayBranchCut
public import TauCeti.Combinatorics.Network.AuxiliaryTerminals.Basic
public import TauCeti.Combinatorics.Network.ShortestAugmentation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One-Way Branch-and-Cut Formulation, Valid Inequalities, and Edge-Cut Separation

This module formalizes Section 4.2 (`sec:one-way-branch-and-cut`, `(34)–(35)`, `(40)–(45)`) of
Thomas and Rambha (2026), *A Branch-and-Cut Algorithm for the Optimal Design of Parking Lots with
One-way and Two-way Lanes* (`arXiv:2506.09961v3`), covering:

- Strongly connected driving partitions `𝒲_{u}` (`GridLot.StronglyConnectedOn`,
  `GridLot.IsOneWayPartition`), directed entrance and exit edge-cut constraints `(34)–(35)`
  (`GridLot.OneWayEntranceEdgeCut`, `GridLot.OneWayExitEdgeCut`), and branch-and-cut feasibility
  (`GridLot.OneWayBranchCutFeasible` and literal `GridLot.OneWayBranchCutFeasibleLit`).
- Cut-to-path equivalences showing that both the strongly connected cuts `(34)–(35)` and the
  unrestricted edge cuts over all `W ⊆ D` coincide with `GridLot.OneWayDirectedConnected` on
  binary `(vars, z)` (`GridLot.oneWayEdgeCuts_iff_directedConnected`,
  `GridLot.oneWayEdgeCuts_iff_unrestricted`), embed into `GridLot.TwoWayVertexCut`
  (`GridLot.oneWayBranchCut_implies_twoWayVertexCut`), and strictly relax
  `GridLot.OneWayMIPFeasible` (`GridLot.oneWayMIPFeasible_implies_branchCutFeasible`, while
  Section 4.2's direct `(exit, entrance)` arc removal fails when `|D^{act}| = 2` and holds cleanly
  when `3 ≤ |D^{act}|` under flow connectivity via
  `GridLot.z_exit_entrance_eq_zero_of_three_le_card`).
- Section 4.2.1 valid inequalities: one-way bidirectional hops `(32)`
  (`GridLot.oneWay_forwardHop_valid`, `GridLot.oneWay_reverseHop_valid`), literal and repaired
  dead-end exclusion `(40)` (`GridLot.OneWayDeadEndZeroLit`, `GridLot.OneWayDeadEndZero`), interior
  degree bound `(41)` (`GridLot.OneWayAtLeastTwoNeighbors`), and single-lane outflow/inflow
  inequalities `(42)–(43)` (`GridLot.OneWayOutflowCount`, `GridLot.OneWayInflowCount`).
- Section 4.2.2 weighted edge-cut separation (`(44)–(45)`): active reachability sets `D^{int}_{pq}`
  and `D^{int}_{rs}` (`GridLot.activeReachToEntrance`, `GridLot.activeReachFromExit`), strengthened
  edge cuts (`GridLot.StrongOneWayEntranceEdgeCut`, `GridLot.StrongOneWayExitEdgeCut`,
  `GridLot.strongOneWayEntranceEdgeCut_valid`, `GridLot.strongOneWayExitEdgeCut_valid`), and
  minimum-weighted edge-cut extraction via `TauCeti.AuxTerminalHom` and
  `TauCeti.Flow.exists_val_eq_arrowSum` (`GridLot.exists_minWeightedEdgeCut_entrance`,
  `GridLot.exists_minWeightedEdgeCut_exit`).

## Main declarations

- `Papers.arxiv_2506_09961.GridLot.StronglyConnectedOn`,
  `Papers.arxiv_2506_09961.GridLot.IsOneWayPartition`,
  `Papers.arxiv_2506_09961.GridLot.OneWayEntranceEdgeCut`,
  `Papers.arxiv_2506_09961.GridLot.OneWayExitEdgeCut`,
  `Papers.arxiv_2506_09961.GridLot.OneWayBranchCutFeasibleLit`,
  `Papers.arxiv_2506_09961.GridLot.OneWayBranchCutFeasible`
- `Papers.arxiv_2506_09961.GridLot.oneWayEdgeCuts_iff_directedConnected`,
  `Papers.arxiv_2506_09961.GridLot.oneWayEdgeCuts_iff_unrestricted`,
  `Papers.arxiv_2506_09961.GridLot.oneWayBranchCut_implies_twoWayVertexCut`,
  `Papers.arxiv_2506_09961.GridLot.oneWayMIPFeasible_implies_branchCutFeasible`,
  `Papers.arxiv_2506_09961.GridLot.z_exit_entrance_eq_zero_of_three_le_card`
- `Papers.arxiv_2506_09961.GridLot.oneWay_forwardHop_valid`,
  `Papers.arxiv_2506_09961.GridLot.oneWay_reverseHop_valid`,
  `Papers.arxiv_2506_09961.GridLot.OneWayDeadEndZeroLit`,
  `Papers.arxiv_2506_09961.GridLot.OneWayDeadEndZero`,
  `Papers.arxiv_2506_09961.GridLot.OneWayAtLeastTwoNeighbors`,
  `Papers.arxiv_2506_09961.GridLot.OneWayOutflowCount`,
  `Papers.arxiv_2506_09961.GridLot.OneWayInflowCount`,
  `Papers.arxiv_2506_09961.GridLot.oneWay_validInequalities_of_directed`
- `Papers.arxiv_2506_09961.GridLot.activeReachToEntrance`,
  `Papers.arxiv_2506_09961.GridLot.activeReachFromExit`,
  `Papers.arxiv_2506_09961.GridLot.oneWaySepWeight`,
  `Papers.arxiv_2506_09961.GridLot.StrongOneWayEntranceEdgeCut`,
  `Papers.arxiv_2506_09961.GridLot.StrongOneWayExitEdgeCut`,
  `Papers.arxiv_2506_09961.GridLot.strongOneWayEntranceEdgeCut_valid`,
  `Papers.arxiv_2506_09961.GridLot.strongOneWayExitEdgeCut_valid`,
  `Papers.arxiv_2506_09961.GridLot.exists_minWeightedEdgeCut_entrance`,
  `Papers.arxiv_2506_09961.GridLot.exists_minWeightedEdgeCut_exit`

## Source correspondence

- Section 4.2 (`sec:one-way-branch-and-cut`, `(34)–(35)`, `eq:cutconstraint_entrance`,
  `eq:cutconstraint_exit`): `StronglyConnectedOn`, `IsOneWayPartition`, `OneWayEntranceEdgeCut`,
  `OneWayExitEdgeCut`, `OneWayBranchCutFeasible`, `oneWayEdgeCuts_iff_directedConnected`.
- Section 4.2.1 (`sec:vis_one_way`, `(32)`, `(40)–(43)`): `oneWay_forwardHop_valid`,
  `oneWay_reverseHop_valid`, `OneWayDeadEndZeroLit`, `OneWayDeadEndZero`,
  `OneWayAtLeastTwoNeighbors`, `OneWayOutflowCount`, `OneWayInflowCount`.
- Section 4.2.2 (`sec:disc_infeasible_one_way`, `(44)–(45)`): `activeReachToEntrance`,
  `activeReachFromExit`, `oneWaySepWeight`, `StrongOneWayEntranceEdgeCut`,
  `StrongOneWayExitEdgeCut`, `exists_minWeightedEdgeCut_entrance`, `exists_minWeightedEdgeCut_exit`.

## Formalization Notes

1. Section 4.2 (`F^{CCC}_{1W}`, `main_v3.tex:1026–1031`) omits `(1)` alongside `(3)`;
   `OneWayBranchCutFeasible` includes `(1)` whereas `OneWayBranchCutFeasibleLit` uses `(3)`
   literally.
2. Section 4.2 prose (`main_v3.tex:928`) claims direct arcs between entrance and exit can always be
   removed from `G`; this fails when `|D^{act}| = 2` and holds when `3 ≤ |D^{act}|` under flow
   connectivity.
3. Section 4.2.1 `(40)` (`main_v3.tex:1044–1045`) omits `{(p, q), (r, s)}` from `D`;
   `OneWayDeadEndZero` restricts `(40)` to `D \ {L.entrance, L.exit}`.
4. Section 4.2.2 (`main_v3.tex:1088, 1093`) reverses the super-source and super-sink orientations
   relative to the cut sums in `(44)–(45)` (`main_v3.tex:1090, 1095`, where `v3` fixed the `v1`
   unbound `(i, j)` indices in `𝒫⁰_{mn}` and `𝒫⁹⁰_{mn}` to `(m, n)`).
-/

public section

open Finset Relation TauCeti

namespace Papers.arxiv_2506_09961

namespace GridLot

/-! ### 1. Strongly connected partitions and directed edge cuts `(34)–(35)` -/

section EdgeCuts

variable {μ ν : ℕ} (L : GridLot μ ν)

/-- Strong connectivity of a vertex subset `W` in the grid digraph `L.driveDigraph`: every pair
of vertices in `W` is connected by a directed path staying inside `W`. -/
def StronglyConnectedOn (W : Finset (Fin μ × Fin ν)) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, ReflTransGen (fun x y ↦ x ∈ W ∧ y ∈ W ∧ L.driveDigraph.Adj x y) a b

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.StronglyConnectedOn`. -/
lemma stronglyConnectedOn_def (W : Finset (Fin μ × Fin ν)) :
    L.StronglyConnectedOn W ↔
      ∀ a ∈ W, ∀ b ∈ W, ReflTransGen (fun x y ↦ x ∈ W ∧ y ∈ W ∧ L.driveDigraph.Adj x y) a b :=
  Iff.rfl

/-- Admissibility condition `W ∈ 𝒲_{u}` for a one-way partition: `W ⊆ D`, `u ∈ W`, and `W` is
strongly connected in `G`. -/
def IsOneWayPartition (u : Fin μ × Fin ν) (W : Finset (Fin μ × Fin ν)) : Prop :=
  W ⊆ L.validDrive ∧ u ∈ W ∧ L.StronglyConnectedOn W

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.IsOneWayPartition`. -/
lemma isOneWayPartition_def (u : Fin μ × Fin ν) (W : Finset (Fin μ × Fin ν)) :
    L.IsOneWayPartition u W ↔ W ⊆ L.validDrive ∧ u ∈ W ∧ L.StronglyConnectedOn W := Iff.rfl

private lemma reflTransGen_inSet_symm {L : GridLot μ ν} {W : Finset (Fin μ × Fin ν)} {a b}
    (hp : ReflTransGen (fun x y ↦ x ∈ W ∧ y ∈ W ∧ L.driveDigraph.Adj x y) a b) :
    ReflTransGen (fun x y ↦ x ∈ W ∧ y ∈ W ∧ L.driveDigraph.Adj x y) b a := by
  induction hp with
  | refl => exact ReflTransGen.refl
  | tail _ hab ih =>
    exact ReflTransGen.head ⟨hab.2.1, hab.1, L.isSymmetric_driveDigraph hab.2.2⟩ ih

private lemma stronglyConnectedOn_of_toRoot {L : GridLot μ ν} {W : Finset (Fin μ × Fin ν)}
    {root : Fin μ × Fin ν}
    (hreach : ∀ a ∈ W, ReflTransGen (fun x y ↦ x ∈ W ∧ y ∈ W ∧ L.driveDigraph.Adj x y) a root) :
    L.StronglyConnectedOn W := fun a ha b hb ↦
  (hreach a ha).trans (reflTransGen_inSet_symm (hreach b hb))

/-- Directed entrance edge-cut constraint `(34)` (`eq:cutconstraint_entrance`): for every
strongly connected partition `W ∈ 𝒲_{pq}` and every `m ∈ D \ W`,
`y_{m} ≤ ∑_{(i, j) ∈ D \ W, (k, l) ∈ W} z_{ij,kl}`. -/
def OneWayEntranceEdgeCut (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν) : Prop :=
  ∀ W : Finset (Fin μ × Fin ν), L.IsOneWayPartition L.entrance W →
    ∀ m ∈ L.validDrive \ W,
      vars.y m ≤ ∑ e ∈ L.gridArcs with e.1 ∈ L.validDrive \ W ∧ e.2 ∈ W, z.dir e

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayEntranceEdgeCut`. -/
lemma oneWayEntranceEdgeCut_def (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν) :
    L.OneWayEntranceEdgeCut vars z ↔
      ∀ W : Finset (Fin μ × Fin ν), L.IsOneWayPartition L.entrance W →
        ∀ m ∈ L.validDrive \ W,
          vars.y m ≤ ∑ e ∈ L.gridArcs with e.1 ∈ L.validDrive \ W ∧ e.2 ∈ W, z.dir e :=
  Iff.rfl

/-- Directed exit edge-cut constraint `(35)` (`eq:cutconstraint_exit`): for every strongly
connected partition `W ∈ 𝒲_{rs}` and every `m ∈ D \ W`,
`y_{m} ≤ ∑_{(i, j) ∈ W, (k, l) ∈ D \ W} z_{ij,kl}`. -/
def OneWayExitEdgeCut (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν) : Prop :=
  ∀ W : Finset (Fin μ × Fin ν), L.IsOneWayPartition L.exit W →
    ∀ m ∈ L.validDrive \ W,
      vars.y m ≤ ∑ e ∈ L.gridArcs with e.1 ∈ W ∧ e.2 ∈ L.validDrive \ W, z.dir e

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayExitEdgeCut`. -/
lemma oneWayExitEdgeCut_def (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν) :
    L.OneWayExitEdgeCut vars z ↔
      ∀ W : Finset (Fin μ × Fin ν), L.IsOneWayPartition L.exit W →
        ∀ m ∈ L.validDrive \ W,
          vars.y m ≤ ∑ e ∈ L.gridArcs with e.1 ∈ W ∧ e.2 ∈ L.validDrive \ W, z.dir e :=
  Iff.rfl

/-- Literal one-way branch-and-cut feasibility `(3)–(5), (12)–(14), (24)–(28), (34)–(35)`
(omitting `(1)`). -/
def OneWayBranchCutFeasibleLit (vars : LayoutAssignment μ ν)
    (z : DirectionAssignment μ ν) : Prop :=
  L.SinglePurposeDisagg vars ∧ L.Accessible vars ∧ L.OneWayDirectionTail vars z ∧
    L.OneWayDirectionHead vars z ∧ L.OneWayAntiParallel z ∧ L.FixedOneWayDrive vars ∧
    L.BinaryDirection z ∧ L.BinaryLayout vars ∧ L.OneWayEntranceEdgeCut vars z ∧
    L.OneWayExitEdgeCut vars z

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayBranchCutFeasibleLit`. -/
lemma oneWayBranchCutFeasibleLit_def (vars : LayoutAssignment μ ν)
    (z : DirectionAssignment μ ν) :
    L.OneWayBranchCutFeasibleLit vars z ↔
      L.SinglePurposeDisagg vars ∧ L.Accessible vars ∧ L.OneWayDirectionTail vars z ∧
        L.OneWayDirectionHead vars z ∧ L.OneWayAntiParallel z ∧ L.FixedOneWayDrive vars ∧
        L.BinaryDirection z ∧ L.BinaryLayout vars ∧ L.OneWayEntranceEdgeCut vars z ∧
        L.OneWayExitEdgeCut vars z := Iff.rfl

/-- Repaired one-way branch-and-cut feasibility `(1), (3)–(5), (12)–(14), (24)–(28), (34)–(35)`.
-/
def OneWayBranchCutFeasible (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν) :
    Prop :=
  L.SinglePurpose vars ∧ L.Accessible vars ∧ L.OneWayDirectionTail vars z ∧
    L.OneWayDirectionHead vars z ∧ L.OneWayAntiParallel z ∧ L.FixedOneWayDrive vars ∧
    L.BinaryDirection z ∧ L.BinaryLayout vars ∧ L.OneWayEntranceEdgeCut vars z ∧
    L.OneWayExitEdgeCut vars z

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayBranchCutFeasible`. -/
lemma oneWayBranchCutFeasible_def (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν) :
    L.OneWayBranchCutFeasible vars z ↔
      L.SinglePurpose vars ∧ L.Accessible vars ∧ L.OneWayDirectionTail vars z ∧
        L.OneWayDirectionHead vars z ∧ L.OneWayAntiParallel z ∧ L.FixedOneWayDrive vars ∧
        L.BinaryDirection z ∧ L.BinaryLayout vars ∧ L.OneWayEntranceEdgeCut vars z ∧
        L.OneWayExitEdgeCut vars z := Iff.rfl

/-- Sound one-way branch-and-cut feasibility implies literal feasibility. -/
lemma OneWayBranchCutFeasible.toLit {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} (h : L.OneWayBranchCutFeasible vars z) :
    L.OneWayBranchCutFeasibleLit vars z :=
  ⟨((L.singlePurpose_def vars).mp h.1).2, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2⟩

private lemma exists_zArc_across_cut_forward_ow {L : GridLot μ ν} {z : DirectionAssignment μ ν}
    {W : Finset (Fin μ × Fin ν)} {u v : Fin μ × Fin ν}
    (hp : ReflTransGen (L.zActiveDigraph z).Adj u v) (hu : u ∉ W) (hv : v ∈ W) :
    ∃ a b, a ∉ W ∧ b ∈ W ∧ (L.zActiveDigraph z).Adj a b := by
  induction hp with
  | refl => exact absurd hv hu
  | @tail y c _ hyc ih =>
    by_cases hy : y ∈ W
    · exact ih hy
    · exact ⟨y, c, hy, hv, hyc⟩

private lemma exists_zArc_across_cut_backward_ow {L : GridLot μ ν} {z : DirectionAssignment μ ν}
    {W : Finset (Fin μ × Fin ν)} {u v : Fin μ × Fin ν}
    (hp : ReflTransGen (L.zActiveDigraph z).Adj u v) (hu : u ∈ W) (hv : v ∉ W) :
    ∃ a b, a ∈ W ∧ b ∉ W ∧ (L.zActiveDigraph z).Adj a b := by
  induction hp using ReflTransGen.head_induction_on with
  | refl => exact absurd hu hv
  | @head a b hab _ ih =>
    by_cases hb : b ∈ W
    · exact ih hb
    · exact ⟨a, b, hu, hb, hab⟩

/-- If `W₀ = {w ∈ D | w →*_{z} entrance}`, then `W₀` is an admissible strongly connected one-way
partition containing `L.entrance`. -/
lemma isOneWayPartition_reachToEntrance {L : GridLot μ ν} (z : DirectionAssignment μ ν)
    (hent : L.entrance ∈ L.validDrive) :
    L.IsOneWayPartition L.entrance
      (by classical exact L.validDrive.filter fun u ↦
        ReflTransGen (L.zActiveDigraph z).Adj u L.entrance) := by
  classical
  let W₀ := L.validDrive.filter fun u ↦ ReflTransGen (L.zActiveDigraph z).Adj u L.entrance
  refine ⟨Finset.filter_subset _ _, Finset.mem_filter.mpr ⟨hent, ReflTransGen.refl⟩,
    stronglyConnectedOn_of_toRoot (root := L.entrance) fun a ha ↦ ?_⟩
  have hp := (Finset.mem_filter.mp ha).2
  induction hp using ReflTransGen.head_induction_on with
  | refl => exact ReflTransGen.refl
  | @head u v huv hv_reach ih =>
    have huv_arc := (zActiveDigraph_adj.mp huv).1
    have hdig := mem_gridArcs.mp huv_arc
    have huD : u ∈ L.validDrive := (driveDigraph_adj.mp hdig).1
    have hvD : v ∈ L.validDrive := (driveDigraph_adj.mp hdig).2.1
    have huW : u ∈ W₀ := Finset.mem_filter.mpr ⟨huD, ReflTransGen.head huv hv_reach⟩
    have hvW : v ∈ W₀ := Finset.mem_filter.mpr ⟨hvD, hv_reach⟩
    exact ReflTransGen.head ⟨huW, hvW, hdig⟩ (ih hvW)

/-- If `W₁ = {w ∈ D | exit →*_{z} w}`, then `W₁` is an admissible strongly connected one-way
partition containing `L.exit`. -/
lemma isOneWayPartition_reachFromExit {L : GridLot μ ν} (z : DirectionAssignment μ ν)
    (hexit : L.exit ∈ L.validDrive) :
    L.IsOneWayPartition L.exit
      (by classical exact L.validDrive.filter fun u ↦
        ReflTransGen (L.zActiveDigraph z).Adj L.exit u) := by
  classical
  let W₁ := L.validDrive.filter fun u ↦ ReflTransGen (L.zActiveDigraph z).Adj L.exit u
  have hfrom : ∀ a ∈ W₁,
      ReflTransGen (fun x y ↦ x ∈ W₁ ∧ y ∈ W₁ ∧ L.driveDigraph.Adj x y) L.exit a := by
    intro a ha
    have hp := (Finset.mem_filter.mp ha).2
    induction hp with
    | refl => exact ReflTransGen.refl
    | @tail u v hreach huv ih =>
      have huv_arc := (zActiveDigraph_adj.mp huv).1
      have hdig := mem_gridArcs.mp huv_arc
      have huD : u ∈ L.validDrive := (driveDigraph_adj.mp hdig).1
      have hvD : v ∈ L.validDrive := (driveDigraph_adj.mp hdig).2.1
      have huW : u ∈ W₁ := Finset.mem_filter.mpr ⟨huD, hreach⟩
      have hvW : v ∈ W₁ := Finset.mem_filter.mpr ⟨hvD, ReflTransGen.tail hreach huv⟩
      exact ReflTransGen.tail (ih huW) ⟨huW, hvW, hdig⟩
  refine ⟨Finset.filter_subset _ _, Finset.mem_filter.mpr ⟨hexit, ReflTransGen.refl⟩,
    stronglyConnectedOn_of_toRoot (root := L.exit) fun a ha ↦
      reflTransGen_inSet_symm (hfrom a ha)⟩

private lemma edgeCuts_of_directedConnected {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} (hb : L.BinaryLayout vars) (hbz : L.BinaryDirection z)
    (hconn : L.OneWayDirectedConnected vars z) :
    (∀ W : Finset (Fin μ × Fin ν), L.entrance ∈ W → ∀ m ∈ L.validDrive \ W,
      vars.y m ≤ ∑ e ∈ L.gridArcs with e.1 ∈ L.validDrive \ W ∧ e.2 ∈ W, z.dir e) ∧
    (∀ W : Finset (Fin μ × Fin ν), L.exit ∈ W → ∀ m ∈ L.validDrive \ W,
      vars.y m ≤ ∑ e ∈ L.gridArcs with e.1 ∈ W ∧ e.2 ∈ L.validDrive \ W, z.dir e) := by
  have hbin := ((L.binaryLayout_def vars).mp hb).2.2
  have hdir := (L.oneWayDirectedConnected_def vars z).mp hconn
  refine ⟨fun W hentW m hm ↦ ?_, fun W hexitW m hm ↦ ?_⟩
  · obtain ⟨hmD, hmW⟩ := Finset.mem_sdiff.mp hm
    have hnn : ∀ e ∈ L.gridArcs.filter (fun p ↦ p.1 ∈ L.validDrive \ W ∧ p.2 ∈ W),
        0 ≤ z.dir e := fun e he ↦ (hbz.bounds (Finset.mem_filter.mp he).1).1
    rcases hbin m hmD with hm0 | hm1
    · rw [hm0]; exact Finset.sum_nonneg hnn
    · obtain ⟨a, b, haW, hbW, hab⟩ := exists_zArc_across_cut_forward_ow
        (hdir m (mem_activeDriveSet.mpr ⟨hmD, hm1⟩)).1 hmW hentW
      obtain ⟨harc, hz1⟩ := zActiveDigraph_adj.mp hab
      linarith [Finset.single_le_sum hnn (Finset.mem_filter.mpr
        ⟨harc, Finset.mem_sdiff.mpr ⟨(driveDigraph_adj.mp (mem_gridArcs.mp harc)).1, haW⟩,
          hbW⟩)]
  · obtain ⟨hmD, hmW⟩ := Finset.mem_sdiff.mp hm
    have hnn : ∀ e ∈ L.gridArcs.filter (fun p ↦ p.1 ∈ W ∧ p.2 ∈ L.validDrive \ W),
        0 ≤ z.dir e := fun e he ↦ (hbz.bounds (Finset.mem_filter.mp he).1).1
    rcases hbin m hmD with hm0 | hm1
    · rw [hm0]; exact Finset.sum_nonneg hnn
    · obtain ⟨a, b, haW, hbW, hab⟩ := exists_zArc_across_cut_backward_ow
        (hdir m (mem_activeDriveSet.mpr ⟨hmD, hm1⟩)).2 hexitW hmW
      obtain ⟨harc, hz1⟩ := zActiveDigraph_adj.mp hab
      linarith [Finset.single_le_sum hnn (Finset.mem_filter.mpr
        ⟨harc, haW, Finset.mem_sdiff.mpr
          ⟨(driveDigraph_adj.mp (mem_gridArcs.mp harc)).2.1, hbW⟩⟩)]

/-- Exact equivalence between the strongly connected edge-cut constraints `(34)–(35)` and active
directed reachability `L.OneWayDirectedConnected vars z` on binary `(vars, z)`. -/
theorem oneWayEdgeCuts_iff_directedConnected {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} (hent : L.entrance ∈ L.validDrive)
    (hexit : L.exit ∈ L.validDrive) (hb : L.BinaryLayout vars) (hbz : L.BinaryDirection z) :
    (L.OneWayEntranceEdgeCut vars z ∧ L.OneWayExitEdgeCut vars z) ↔
      L.OneWayDirectedConnected vars z := by
  classical
  have hbz' := (L.binaryDirection_def z).mp hbz
  rw [L.oneWayDirectedConnected_def]
  constructor
  · rintro ⟨hcut_ent, hcut_exit⟩ u hu
    have huD : u ∈ L.validDrive := (mem_activeDriveSet.mp hu).1
    have hu1 : vars.y u = 1 := (mem_activeDriveSet.mp hu).2
    constructor
    · by_contra hno
      let W₀ := L.validDrive.filter fun w ↦ ReflTransGen (L.zActiveDigraph z).Adj w L.entrance
      have hle := hcut_ent W₀ (L.isOneWayPartition_reachToEntrance z hent) u
        (Finset.mem_sdiff.mpr ⟨huD, fun hm ↦ hno (Finset.mem_filter.mp hm).2⟩)
      obtain ⟨e, he_filt, he_ne⟩ := show ∃ e ∈ L.gridArcs.filter
          (fun p ↦ p.1 ∈ L.validDrive \ W₀ ∧ p.2 ∈ W₀), z.dir e ≠ 0 by
        by_contra hnone; push Not at hnone; linarith [Finset.sum_eq_zero hnone]
      obtain ⟨he_arc, he1_mem, he2_mem⟩ := Finset.mem_filter.mp he_filt
      exact (Finset.mem_sdiff.mp he1_mem).2 (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp he1_mem).1,
          ReflTransGen.head
            (zActiveDigraph_adj.mpr ⟨he_arc, (hbz' e he_arc).resolve_left he_ne⟩)
            (Finset.mem_filter.mp he2_mem).2⟩)
    · by_contra hno
      let W₁ := L.validDrive.filter fun w ↦ ReflTransGen (L.zActiveDigraph z).Adj L.exit w
      have hle := hcut_exit W₁ (L.isOneWayPartition_reachFromExit z hexit) u
        (Finset.mem_sdiff.mpr ⟨huD, fun hm ↦ hno (Finset.mem_filter.mp hm).2⟩)
      obtain ⟨e, he_filt, he_ne⟩ := show ∃ e ∈ L.gridArcs.filter
          (fun p ↦ p.1 ∈ W₁ ∧ p.2 ∈ L.validDrive \ W₁), z.dir e ≠ 0 by
        by_contra hnone; push Not at hnone; linarith [Finset.sum_eq_zero hnone]
      obtain ⟨he_arc, he1_mem, he2_mem⟩ := Finset.mem_filter.mp he_filt
      exact (Finset.mem_sdiff.mp he2_mem).2 (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp he2_mem).1,
          ReflTransGen.tail (Finset.mem_filter.mp he1_mem).2
            (zActiveDigraph_adj.mpr ⟨he_arc, (hbz' e he_arc).resolve_left he_ne⟩)⟩)
  · intro hconn
    have hc := edgeCuts_of_directedConnected hb hbz
      ((L.oneWayDirectedConnected_def vars z).mpr hconn)
    exact ⟨fun W hW ↦ hc.1 W hW.2.1, fun W hW ↦ hc.2 W hW.2.1⟩

/-- Strong-connectivity of partitions `W ∈ 𝒲_{u}` is non-restrictive on binary layouts: `(34)–(35)`
holds over `𝒲_{entrance}` and `𝒲_{exit}` if and only if the edge-cut inequalities hold over all
subsets `W ⊆ D` containing the respective terminal. -/
theorem oneWayEdgeCuts_iff_unrestricted {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} (hent : L.entrance ∈ L.validDrive)
    (hexit : L.exit ∈ L.validDrive) (hb : L.BinaryLayout vars) (hbz : L.BinaryDirection z) :
    (L.OneWayEntranceEdgeCut vars z ∧ L.OneWayExitEdgeCut vars z) ↔
      (∀ W : Finset (Fin μ × Fin ν), W ⊆ L.validDrive → L.entrance ∈ W →
        ∀ m ∈ L.validDrive \ W,
          vars.y m ≤ ∑ e ∈ L.gridArcs with e.1 ∈ L.validDrive \ W ∧ e.2 ∈ W, z.dir e) ∧
      (∀ W : Finset (Fin μ × Fin ν), W ⊆ L.validDrive → L.exit ∈ W →
        ∀ m ∈ L.validDrive \ W,
          vars.y m ≤ ∑ e ∈ L.gridArcs with e.1 ∈ W ∧ e.2 ∈ L.validDrive \ W, z.dir e) := by
  constructor
  · intro h
    have hc := edgeCuts_of_directedConnected hb hbz
      ((oneWayEdgeCuts_iff_directedConnected hent hexit hb hbz).mp h)
    exact ⟨fun W _ hentW ↦ hc.1 W hentW, fun W _ hexitW ↦ hc.2 W hexitW⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun W hW ↦ h1 W hW.1 hW.2.1, fun W hW ↦ h2 W hW.1 hW.2.1⟩

/-- Every solution satisfying the one-way edge-cut constraints `(34)–(35)` together with
`(24)–(25), (27)–(28), (14)` induces undirected entrance connectivity `(29)` (`TwoWayVertexCut`).
-/
theorem oneWayBranchCut_implies_twoWayVertexCut {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} (hent : L.entrance ∈ L.validDrive)
    (hexit : L.exit ∈ L.validDrive) (hb : L.BinaryLayout vars) (hbz : L.BinaryDirection z)
    (hfix : L.FixedOneWayDrive vars) (hzt : L.OneWayDirectionTail vars z)
    (hzh : L.OneWayDirectionHead vars z) (hcut_ent : L.OneWayEntranceEdgeCut vars z)
    (hcut_exit : L.OneWayExitEdgeCut vars z) :
    L.TwoWayVertexCut vars := by
  have hconn := (oneWayEdgeCuts_iff_directedConnected hent hexit hb hbz).mp ⟨hcut_ent, hcut_exit⟩
  have hfix' := (L.fixedOneWayDrive_def vars).mp hfix
  have hfix2 : L.FixedTwoWayDrive vars := (L.fixedTwoWayDrive_def vars).mpr fun a ha ↦ by
    apply hfix' a
    rcases Finset.mem_union.mp ha with hQ | hE
    · exact Finset.mem_union_left _ hQ
    · rw [Finset.mem_singleton.mp hE]
      exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  refine (twoWayVertexCut_iff_entranceConnected hent hb hfix2).mpr
    ((L.entranceConnected_def vars).mpr fun u hu ↦ ?_)
  have hz_walk := ((L.oneWayDirectedConnected_def vars z).mp hconn u hu).1
  clear hu
  induction hz_walk using ReflTransGen.head_induction_on with
  | refl => exact ReflTransGen.refl
  | @head a b hab _ ih =>
    exact ReflTransGen.head (zActiveDigraph_sub_activeDriveDigraph hb hzt hzh hab) ih

/-- Flow-based one-way feasibility (`(27)–(28)`) implies literal branch-and-cut feasibility
(`(34)–(35)`). -/
theorem oneWayMIPFeasibleLit_implies_branchCutFeasibleLit {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν}
    {M : ℝ} (hent : L.entrance ∈ L.validDrive) (hexit : L.exit ∈ L.validDrive)
    (hfeas : L.OneWayMIPFeasibleLit vars f g z M) :
    L.OneWayBranchCutFeasibleLit vars z := by
  obtain ⟨hsp, hacc, hconn, hfix, hb⟩ := (L.oneWayMIPFeasibleLit_def vars f g z M).mp hfeas
  obtain ⟨hf1, hf2, hf3, hg1, hg2, hg3, hfz, hgz, hzt, hzh, hanti, hbz⟩ :=
    (L.oneWayConnectivity_def vars f g z M).mp hconn
  have hconn' : L.OneWayConnectivity vars f g z M :=
    (L.oneWayConnectivity_def vars f g z M).mpr
      ⟨hf1, hf2, hf3, hg1, hg2, hg3, hfz, hgz, hzt, hzh, hanti, hbz⟩
  obtain ⟨hcut_ent, hcut_exit⟩ := (oneWayEdgeCuts_iff_directedConnected hent hexit hb hbz).mpr
    (oneWayConnectivity_implies_directedConnected hb hconn')
  exact ⟨hsp, hacc, hzt, hzh, hanti, hfix, hbz, hb, hcut_ent, hcut_exit⟩

/-- Repaired flow-based one-way feasibility implies repaired branch-and-cut feasibility. -/
theorem oneWayMIPFeasible_implies_branchCutFeasible {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν}
    {M : ℝ} (hent : L.entrance ∈ L.validDrive) (hexit : L.exit ∈ L.validDrive)
    (hfeas : L.OneWayMIPFeasible vars f g z M) :
    L.OneWayBranchCutFeasible vars z := by
  obtain ⟨hsp, hacc, hconn, hfix, hb⟩ := (L.oneWayMIPFeasible_def vars f g z M).mp hfeas
  have hsp_disagg := ((L.singlePurpose_def vars).mp hsp).2
  have hlit := oneWayMIPFeasibleLit_implies_branchCutFeasibleLit hent hexit
    ((L.oneWayMIPFeasibleLit_def vars f g z M).mpr ⟨hsp_disagg, hacc, hconn, hfix, hb⟩)
  exact ⟨hsp, hlit.2.1, hlit.2.2.1, hlit.2.2.2.1, hlit.2.2.2.2.1, hlit.2.2.2.2.2.1,
    hlit.2.2.2.2.2.2.1, hlit.2.2.2.2.2.2.2.1, hlit.2.2.2.2.2.2.2.2.1,
    hlit.2.2.2.2.2.2.2.2.2⟩

private lemma reflTransGen_first_step {α : Type*} {r : α → α → Prop} {a b : α}
    (h : ReflTransGen r a b) (hne : a ≠ b) : ∃ w, r a w ∧ ReflTransGen r w b := by
  cases h using ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hne
  | @head _ w haw hwb => exact ⟨w, haw, hwb⟩

/-- Sharp repair of Section 4.2 (`main_v3.tex:928`) on direct entrance–exit arcs:
under one-way flow connectivity `OneWayConnectivity`, `z_{(p, q), (r, s)} = 0` unconditionally, and
whenever there is at least one interior active cell (`3 ≤ |D^{act}|`), the reverse arc
`z_{(r, s), (p, q)}` also vanishes (`= 0`). (When `|D^{act}| = 2`, a `2 × 3` lot uses
`z_{(r, s), (p, q)} = 1` strictly to gain a second stall.) -/
theorem z_exit_entrance_eq_zero_of_three_le_card {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (hne : L.entrance ≠ L.exit) (hent : L.entrance ∈ L.validDrive)
    (hexit : L.exit ∈ L.validDrive) (hb : L.BinaryLayout vars) (hfix : L.FixedOneWayDrive vars)
    (hconn : L.OneWayConnectivity vars f g z M) :
    ((L.entrance, L.exit) ∈ L.gridArcs → z.dir (L.entrance, L.exit) = 0) ∧
      (3 ≤ (L.activeDriveSet vars).card → (L.exit, L.entrance) ∈ L.gridArcs →
        z.dir (L.exit, L.entrance) = 0) := by
  have hbz : L.BinaryDirection z := by
    rcases (L.oneWayConnectivity_def vars f g z M).mp hconn with
      ⟨-, -, -, -, -, -, -, -, -, -, -, h⟩
    exact h
  have hbz' := (L.binaryDirection_def z).mp hbz
  have hfix' := (L.fixedOneWayDrive_def vars).mp hfix
  constructor
  · intro he
    exact (outflow_entrance_dir_eq_zero hent hfix hconn L.exit
      (mem_driveAdjSet.mpr (mem_gridArcs.mp he))).2.1
  · intro hcard he
    have hdir := (L.oneWayDirectedConnected_def vars z).mp
      (oneWayConnectivity_implies_directedConnected hb hconn)
    have hout_le := out_dir_exit_le_one hne hexit hfix hconn
    have hnn : ∀ v ∈ L.driveAdjSet L.exit, 0 ≤ z.dir (L.exit, v) := fun v hv ↦
      (hbz.bounds (e := (L.exit, v)) (mem_gridArcs.mpr (mem_driveAdjSet.mp hv))).1
    have hent_mem : L.entrance ∈ L.driveAdjSet L.exit :=
      mem_driveAdjSet.mpr (mem_gridArcs.mp he)
    by_contra hz_ne
    have hz1 : z.dir (L.exit, L.entrance) = 1 :=
      (hbz' (L.exit, L.entrance) he).resolve_left hz_ne
    have hsub : {L.entrance, L.exit} ⊆ L.activeDriveSet vars := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact mem_activeDriveSet.mpr ⟨hent, hfix' _
          (Finset.mem_union_right _ (Finset.mem_insert_self _ _))⟩
      · rw [Finset.mem_singleton.mp hx']
        exact mem_activeDriveSet.mpr ⟨hexit, hfix' _
          (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
    have hpair_card : ({L.entrance, L.exit} : Finset (Fin μ × Fin ν)).card = 2 :=
      Finset.card_pair hne
    have hdiff_pos : 0 < (L.activeDriveSet vars \ {L.entrance, L.exit}).card := by
      have hs := Finset.card_sdiff_add_card_inter (L.activeDriveSet vars) {L.entrance, L.exit}
      rw [Finset.inter_eq_right.mpr hsub, hpair_card] at hs
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hdiff_pos
    obtain ⟨hu_act, hu_not⟩ := Finset.mem_sdiff.mp hu
    have hu_ne_exit : u ≠ L.exit := fun h ↦
      hu_not (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
    have hu_ne_ent : u ≠ L.entrance := fun h ↦ hu_not (Finset.mem_insert_self _ _ |> fun m ↦ h ▸ m)
    obtain ⟨w, hxw, hw_reach⟩ := reflTransGen_first_step (hdir u hu_act).2 hu_ne_exit.symm
    have hxw_arc := (zActiveDigraph_adj.mp hxw).1
    have hw_mem : w ∈ L.driveAdjSet L.exit :=
      mem_driveAdjSet.mpr (mem_gridArcs.mp hxw_arc)
    have hw_eq : w = L.entrance := by
      by_contra hwe
      have h2 := Finset.add_le_sum (fun v hv ↦ hnn v hv) hent_mem hw_mem (Ne.symm hwe)
      have hzw := (zActiveDigraph_adj.mp hxw).2
      linarith
    subst hw_eq
    obtain ⟨y, hy, _⟩ := reflTransGen_first_step hw_reach hu_ne_ent.symm
    have hy_arc := (zActiveDigraph_adj.mp hy).1
    have hzero := (outflow_entrance_dir_eq_zero hent hfix hconn y
      (mem_driveAdjSet.mpr (mem_gridArcs.mp hy_arc))).2.1
    linarith [(zActiveDigraph_adj.mp hy).2]

end EdgeCuts

/-! ### 2. Section 4.2.1 valid inequalities `(32), (40)–(43)` -/

section ValidInequalities

variable {μ ν : ℕ} (L : GridLot μ ν)

/-- Literal Section 4.2.1 single-neighbor dead-end constraint `(40)` (`eq:one_neigbhor`), applied
to all `u ∈ D` with `|D_{u}| = 1` without excluding `L.entrance` or `L.exit`. -/
def OneWayDeadEndZeroLit (vars : LayoutAssignment μ ν) : Prop :=
  ∀ u ∈ L.validDrive, (L.driveAdjSet u).card = 1 → vars.y u = 0

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayDeadEndZeroLit`. -/
lemma oneWayDeadEndZeroLit_def (vars : LayoutAssignment μ ν) :
    L.OneWayDeadEndZeroLit vars ↔
      ∀ u ∈ L.validDrive, (L.driveAdjSet u).card = 1 → vars.y u = 0 := Iff.rfl

/-- Repaired Section 4.2.1 single-neighbor dead-end constraint `(40)`: every interior valid
driving anchor `u ∈ D \ {(p, q), (r, s)}` with only one grid neighbor (`|D_{u}| = 1`) must be
inactive (`y_{u} = 0`). -/
def OneWayDeadEndZero (vars : LayoutAssignment μ ν) : Prop :=
  ∀ u ∈ L.validDrive \ {L.entrance, L.exit}, (L.driveAdjSet u).card = 1 → vars.y u = 0

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayDeadEndZero`. -/
lemma oneWayDeadEndZero_def (vars : LayoutAssignment μ ν) :
    L.OneWayDeadEndZero vars ↔
      ∀ u ∈ L.validDrive \ {L.entrance, L.exit}, (L.driveAdjSet u).card = 1 → vars.y u = 0 :=
  Iff.rfl

/-- Interior dead-end prevention constraint `(41)` (`eq:at_least_two_neigbhors`): every
`u ∈ D \ {(p, q), (r, s)}` with `|D_{u}| > 1` satisfies `∑_{v ∈ D_{u}} y_{v} ≥ 2 y_{u}`. -/
def OneWayAtLeastTwoNeighbors (vars : LayoutAssignment μ ν) : Prop :=
  ∀ u ∈ L.validDrive \ {L.entrance, L.exit}, 1 < (L.driveAdjSet u).card →
    2 * vars.y u ≤ ∑ v ∈ L.driveAdjSet u, vars.y v

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayAtLeastTwoNeighbors`. -/
lemma oneWayAtLeastTwoNeighbors_def (vars : LayoutAssignment μ ν) :
    L.OneWayAtLeastTwoNeighbors vars ↔
      ∀ u ∈ L.validDrive \ {L.entrance, L.exit}, 1 < (L.driveAdjSet u).card →
        2 * vars.y u ≤ ∑ v ∈ L.driveAdjSet u, vars.y v := Iff.rfl

/-- Outgoing single-lane direction valid inequality `(42)` (`eq:outflow_count_singlelane`): for
every `u ∈ D \ {(p, q)}`, `∑_{v ∈ D_{u}} z_{u, v} ≥ y_{u}`. -/
def OneWayOutflowCount (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν) : Prop :=
  ∀ u ∈ L.validDrive \ {L.entrance}, vars.y u ≤ ∑ v ∈ L.driveAdjSet u, z.dir (u, v)

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayOutflowCount`. -/
lemma oneWayOutflowCount_def (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν) :
    L.OneWayOutflowCount vars z ↔
      ∀ u ∈ L.validDrive \ {L.entrance}, vars.y u ≤ ∑ v ∈ L.driveAdjSet u, z.dir (u, v) :=
  Iff.rfl

/-- Incoming single-lane direction valid inequality `(43)` (`eq:inflow_count_singlelane`): for
every `u ∈ D \ {(r, s)}`, `∑_{v ∈ D⁻¹_{u}} z_{v, u} ≥ y_{u}`. -/
def OneWayInflowCount (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν) : Prop :=
  ∀ u ∈ L.validDrive \ {L.exit}, vars.y u ≤ ∑ v ∈ L.driveInAdjSet u, z.dir (v, u)

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayInflowCount`. -/
lemma oneWayInflowCount_def (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν) :
    L.OneWayInflowCount vars z ↔
      ∀ u ∈ L.validDrive \ {L.exit}, vars.y u ≤ ∑ v ∈ L.driveInAdjSet u, z.dir (v, u) :=
  Iff.rfl

/-- Every one-way branch-and-cut feasible layout satisfies the forward hop inequalities `(32)`. -/
theorem oneWay_forwardHop_valid {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} (hL : L.OneWayAdmissible)
    (hfeas : L.OneWayBranchCutFeasibleLit vars z) :
    L.ForwardHopInequality vars := by
  rw [oneWayAdmissible_def] at hL
  rw [forwardHopInequality_def]
  intro u hu d hd hu_dist
  rcases hfeas with ⟨hsp, hacc, hzt, hzh, -, hfix, hbz, hb, hcut_ent, hcut_exit⟩
  have hnn := (L.nonnegLayout_def vars).mp hb.nonneg
  have hw : 0 < L.driveWidth := by linarith [hL.1, hL.2.2.1]
  have huD : u ∈ L.validDrive := (Finset.mem_sdiff.mp hu).1
  have hentD : L.entrance ∈ L.validDrive := hL.2.2.2.2.1
  have hexitD : L.exit ∈ L.validDrive := hL.2.2.2.2.2.1
  have htwo := oneWayBranchCut_implies_twoWayVertexCut hentD hexitD hb hbz hfix hzt hzh hcut_ent
    hcut_exit
  have hu_comp : u ∈ L.twoWayPartitionComp (L.hopNodes u d) :=
    mem_twoWayPartitionComp_hopNodes_self hd huD hu_dist
  by_cases hsep_ent : L.entrance ∈ L.hopNodes u d
  · rw [strongVertexCut_def]
    have hu_unblocked : u ∈ Finset.univ \ L.blocked := Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ u, notMem_blocked_of_mem_invDrive (mem_invDrive.mpr
        ⟨huD, by rw [driveCells_def]; exact self_mem_rectCells hw hw⟩)⟩
    have hsp_u := (L.singlePurposeDisagg_def vars).mp hsp u hu_unblocked u (mem_invDrive.mpr
      ⟨huD, by rw [driveCells_def]; exact self_mem_rectCells hw hw⟩)
    have h0_le : ∑ k ∈ L.invPark0Cut u (L.twoWayPartitionComp (L.hopNodes u d) ∪
        L.hopNodes u d), vars.x0 k ≤ ∑ k ∈ L.invPark0 u, vars.x0 k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k hk _ ↦
        hnn.1 k (mem_invPark0.mp hk).1
    have h90_le : ∑ k ∈ L.invPark90Cut u (L.twoWayPartitionComp (L.hopNodes u d) ∪
        L.hopNodes u d), vars.x90 k ≤ ∑ k ∈ L.invPark90 u, vars.x90 k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k hk _ ↦
        hnn.2.1 k (mem_invPark90.mp hk).1
    have hent1 : vars.y L.entrance = 1 :=
      (L.fixedOneWayDrive_def vars).mp hfix L.entrance
        (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    have hle_sum : vars.y L.entrance ≤ ∑ k ∈ L.hopNodes u d, vars.y k :=
      Finset.single_le_sum (fun k hk ↦ hnn.2.2 k (L.hopNodes_subset_validDrive u d hk))
        hsep_ent
    linarith
  · have hsep : L.IsTwoWayVertexSep (L.hopNodes u d) :=
      (L.isTwoWayVertexSep_def (L.hopNodes u d)).mpr
        ⟨L.hopNodes_subset_validDrive u d, hsep_ent⟩
    have hu_inv : u ∈ L.invDriveCut u (L.twoWayPartitionComp (L.hopNodes u d)) :=
      mem_invDriveCut.mpr ⟨mem_invDrive.mpr
        ⟨huD, by rw [driveCells_def]; exact self_mem_rectCells hw hw⟩, hu_comp⟩
    exact strongVertexCut_valid hw hsp hacc hb htwo hsep hu_comp hu_inv

/-- Every one-way branch-and-cut feasible layout satisfies the reverse hop inequalities from
Sections 4.1.1 and 4.2.1. -/
theorem oneWay_reverseHop_valid {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} (hL : L.OneWayAdmissible)
    (hfeas : L.OneWayBranchCutFeasibleLit vars z) :
    L.ReverseHopInequality vars := by
  rw [oneWayAdmissible_def] at hL
  rw [reverseHopInequality_def]
  intro d hd u hu_comp
  rcases hfeas with ⟨hsp, hacc, hzt, hzh, -, hfix, hbz, hb, hcut_ent, hcut_exit⟩
  have hw : 0 < L.driveWidth := by linarith [hL.1, hL.2.2.1]
  have huD : u ∈ L.validDrive := (mem_twoWayPartitionComp.mp hu_comp).1
  have hentD : L.entrance ∈ L.validDrive := hL.2.2.2.2.1
  have hexitD : L.exit ∈ L.validDrive := hL.2.2.2.2.2.1
  have htwo := oneWayBranchCut_implies_twoWayVertexCut hentD hexitD hb hbz hfix hzt hzh hcut_ent
    hcut_exit
  have hu_inv : u ∈ L.invDriveCut u (L.twoWayPartitionComp (L.hopNodes L.entrance d)) :=
    mem_invDriveCut.mpr ⟨mem_invDrive.mpr
      ⟨huD, by rw [driveCells_def]; exact self_mem_rectCells hw hw⟩, hu_comp⟩
  have hsep : L.IsTwoWayVertexSep (L.hopNodes L.entrance d) := by
    refine (L.isTwoWayVertexSep_def (L.hopNodes L.entrance d)).mpr
      ⟨L.hopNodes_subset_validDrive L.entrance d, fun hmem ↦ ?_⟩
    have heq := (mem_hopNodes.mp hmem).2
    rw [SimpleGraph.edist_self] at heq
    have : (0 : ℕ) = d := Nat.cast_injective heq
    omega
  exact strongVertexCut_valid hw hsp hacc hb htwo hsep hu_comp hu_inv

/-- Any binary one-way direction assignment satisfying `OneWayDirectedConnected`, `(24)–(26)`, and
`(28)` satisfies all dead-end valid inequalities: repaired `(40)` (`OneWayDeadEndZero`), `(41)`
(`OneWayAtLeastTwoNeighbors`), `(42)` (`OneWayOutflowCount`), and `(43)` (`OneWayInflowCount`).
-/
theorem oneWay_validInequalities_of_directed {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} (hb : L.BinaryLayout vars) (hbz : L.BinaryDirection z)
    (hzt : L.OneWayDirectionTail vars z) (hzh : L.OneWayDirectionHead vars z)
    (hanti : L.OneWayAntiParallel z) (hdir : L.OneWayDirectedConnected vars z) :
    L.OneWayDeadEndZero vars ∧ L.OneWayAtLeastTwoNeighbors vars ∧
      L.OneWayOutflowCount vars z ∧ L.OneWayInflowCount vars z := by
  have hbin := ((L.binaryLayout_def vars).mp hb).2.2
  have hnn := ((L.nonnegLayout_def vars).mp hb.nonneg).2.2
  have hdir' := (L.oneWayDirectedConnected_def vars z).mp hdir
  have h_interior : ∀ u ∈ L.validDrive \ {L.entrance, L.exit}, vars.y u = 1 →
      ∃ v₁ v₂ : Fin μ × Fin ν, v₁ ∈ L.driveAdjSet u ∧ v₂ ∈ L.driveAdjSet u ∧ v₁ ≠ v₂ ∧
        vars.y v₁ = 1 ∧ vars.y v₂ = 1 := by
    intro u hu hu1
    obtain ⟨huD, hu_not⟩ := Finset.mem_sdiff.mp hu
    have hu_ne_ent : u ≠ L.entrance := fun h ↦ hu_not (Finset.mem_insert.mpr (Or.inl h))
    have hu_ne_exit : u ≠ L.exit := fun h ↦
      hu_not (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
    obtain ⟨hout, hin⟩ := hdir' u (mem_activeDriveSet.mpr ⟨huD, hu1⟩)
    obtain ⟨v₁, hv₁⟩ : ∃ v₁, (L.zActiveDigraph z).Adj u v₁ := by
      cases hout using ReflTransGen.head_induction_on with
      | refl => exact absurd rfl hu_ne_ent
      | @head _ b h _ => exact ⟨b, h⟩
    obtain ⟨v₂, hv₂⟩ : ∃ v₂, (L.zActiveDigraph z).Adj v₂ u := by
      cases hin with
      | refl => exact absurd rfl hu_ne_exit.symm
      | tail _ h => exact ⟨_, h⟩
    have hne12 : v₁ ≠ v₂ := fun heq ↦ zActiveDigraph_isAsymmetric hanti ⟨heq ▸ hv₁, hv₂⟩
    have hv₁_mem : v₁ ∈ L.driveAdjSet u :=
      mem_driveAdjSet.mpr (mem_gridArcs.mp (zActiveDigraph_adj.mp hv₁).1)
    have hv₂_mem : v₂ ∈ L.driveAdjSet u :=
      mem_driveAdjSet_comm.mpr (mem_driveAdjSet.mpr (mem_gridArcs.mp (zActiveDigraph_adj.mp hv₂).1))
    have hv₁_y : vars.y v₁ = 1 := (mem_activeDriveSet.mp (activeDriveDigraph_adj.mp
      (zActiveDigraph_sub_activeDriveDigraph hb hzt hzh hv₁)).2.1).2
    have hv₂_y : vars.y v₂ = 1 := (mem_activeDriveSet.mp (activeDriveDigraph_adj.mp
      (zActiveDigraph_sub_activeDriveDigraph hb hzt hzh hv₂)).1).2
    exact ⟨v₁, v₂, hv₁_mem, hv₂_mem, hne12, hv₁_y, hv₂_y⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu hcard1
    obtain ⟨huD, _⟩ := Finset.mem_sdiff.mp hu
    rcases hbin u huD with h0 | h1
    · exact h0
    · exfalso
      obtain ⟨v₁, v₂, hv₁, hv₂, hne12, -, -⟩ := h_interior u hu h1
      have hsub : ({v₁, v₂} : Finset (Fin μ × Fin ν)) ⊆ L.driveAdjSet u := by
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hv₁
        · rwa [Finset.mem_singleton.mp hw']
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hne12, hcard1] at hcard
      omega
  · intro u hu _
    obtain ⟨huD, _⟩ := Finset.mem_sdiff.mp hu
    rcases hbin u huD with h0 | h1
    · rw [h0, mul_zero]
      exact Finset.sum_nonneg fun v hv ↦ hnn v (mem_validDrive_of_mem_driveAdjSet hv)
    · rw [h1, mul_one]
      obtain ⟨v₁, v₂, hv₁, hv₂, hne12, hv₁_y, hv₂_y⟩ := h_interior u hu h1
      have hadd := Finset.add_le_sum
        (fun v hv ↦ hnn v (mem_validDrive_of_mem_driveAdjSet hv)) hv₁ hv₂ hne12
      linarith
  · intro u hu
    obtain ⟨huD, hu_not⟩ := Finset.mem_sdiff.mp hu
    have hu_ne_ent : u ≠ L.entrance := fun h ↦ hu_not (Finset.mem_singleton.mpr h)
    have hnn_z : ∀ v ∈ L.driveAdjSet u, 0 ≤ z.dir (u, v) := fun v hv ↦
      (hbz.bounds (e := (u, v)) (mem_gridArcs.mpr (mem_driveAdjSet.mp hv))).1
    rcases hbin u huD with h0 | h1
    · rw [h0]; exact Finset.sum_nonneg hnn_z
    · rw [h1]
      obtain ⟨v₁, hv₁⟩ : ∃ v₁, (L.zActiveDigraph z).Adj u v₁ := by
        cases (hdir' u (mem_activeDriveSet.mpr ⟨huD, h1⟩)).1
          using ReflTransGen.head_induction_on with
        | refl => exact absurd rfl hu_ne_ent
        | @head _ b h _ => exact ⟨b, h⟩
      have hv₁_mem : v₁ ∈ L.driveAdjSet u :=
        mem_driveAdjSet.mpr (mem_gridArcs.mp (zActiveDigraph_adj.mp hv₁).1)
      have hz1 : z.dir (u, v₁) = 1 := (zActiveDigraph_adj.mp hv₁).2
      linarith [Finset.single_le_sum hnn_z hv₁_mem]
  · intro u hu
    obtain ⟨huD, hu_not⟩ := Finset.mem_sdiff.mp hu
    have hu_ne_exit : u ≠ L.exit := fun h ↦ hu_not (Finset.mem_singleton.mpr h)
    have hnn_z : ∀ v ∈ L.driveInAdjSet u, 0 ≤ z.dir (v, u) := fun v hv ↦
      (hbz.bounds (e := (v, u)) (mem_gridArcs.mpr (mem_driveInAdjSet.mp hv))).1
    rcases hbin u huD with h0 | h1
    · rw [h0]; exact Finset.sum_nonneg hnn_z
    · rw [h1]
      obtain ⟨v₂, hv₂⟩ : ∃ v₂, (L.zActiveDigraph z).Adj v₂ u := by
        cases (hdir' u (mem_activeDriveSet.mpr ⟨huD, h1⟩)).2 with
        | refl => exact absurd rfl hu_ne_exit.symm
        | tail _ h => exact ⟨_, h⟩
      have hv₂_mem : v₂ ∈ L.driveInAdjSet u :=
        mem_driveInAdjSet.mpr (mem_gridArcs.mp (zActiveDigraph_adj.mp hv₂).1)
      have hz1 : z.dir (v₂, u) = 1 := (zActiveDigraph_adj.mp hv₂).2
      linarith [Finset.single_le_sum hnn_z hv₂_mem]

/-- Every one-way branch-and-cut feasible layout `(vars, z)` satisfies the dead-end prevention
inequalities: repaired `(40)`, `(41)`, `(42)`, and `(43)`. -/
theorem oneWay_validInequalities_of_branchCut {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} (hent : L.entrance ∈ L.validDrive)
    (hexit : L.exit ∈ L.validDrive) (hfeas : L.OneWayBranchCutFeasibleLit vars z) :
    L.OneWayDeadEndZero vars ∧ L.OneWayAtLeastTwoNeighbors vars ∧
      L.OneWayOutflowCount vars z ∧ L.OneWayInflowCount vars z := by
  rcases hfeas with ⟨-, -, hzt, hzh, hanti, -, hbz, hb, hcut_ent, hcut_exit⟩
  exact oneWay_validInequalities_of_directed hb hbz hzt hzh hanti
    ((oneWayEdgeCuts_iff_directedConnected hent hexit hb hbz).mp ⟨hcut_ent, hcut_exit⟩)

end ValidInequalities

/-! ### 3. Section 4.2.2 weighted edge-cut separation `(44)–(45)` -/

section WeightedEdgeCutSeparation

variable {μ ν : ℕ} (L : GridLot μ ν)

/-- Active driving fields with a directed `z`-path to the entrance (`D^{int}_{pq}`). -/
noncomputable def activeReachToEntrance (vars : LayoutAssignment μ ν)
    (z : DirectionAssignment μ ν) : Finset (Fin μ × Fin ν) := by
  classical
  exact (L.activeDriveSet vars).filter fun u ↦ ReflTransGen (L.zActiveDigraph z).Adj u L.entrance

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.activeReachToEntrance`. -/
lemma activeReachToEntrance_def (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν) :
    L.activeReachToEntrance vars z =
      by classical
        exact (L.activeDriveSet vars).filter fun u ↦
          ReflTransGen (L.zActiveDigraph z).Adj u L.entrance := by
  rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.activeReachToEntrance`. -/
@[simp] lemma mem_activeReachToEntrance {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} {u : Fin μ × Fin ν} :
    u ∈ L.activeReachToEntrance vars z ↔
      u ∈ L.activeDriveSet vars ∧ ReflTransGen (L.zActiveDigraph z).Adj u L.entrance := by
  classical
  simp [activeReachToEntrance_def]

/-- Active driving fields reachable via directed `z`-paths from the exit (`D^{int}_{rs}`). -/
noncomputable def activeReachFromExit (vars : LayoutAssignment μ ν)
    (z : DirectionAssignment μ ν) : Finset (Fin μ × Fin ν) := by
  classical
  exact (L.activeDriveSet vars).filter fun u ↦ ReflTransGen (L.zActiveDigraph z).Adj L.exit u

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.activeReachFromExit`. -/
lemma activeReachFromExit_def (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν) :
    L.activeReachFromExit vars z =
      by classical
        exact (L.activeDriveSet vars).filter fun u ↦
          ReflTransGen (L.zActiveDigraph z).Adj L.exit u := by
  rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.activeReachFromExit`. -/
@[simp] lemma mem_activeReachFromExit {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} {u : Fin μ × Fin ν} :
    u ∈ L.activeReachFromExit vars z ↔
      u ∈ L.activeDriveSet vars ∧ ReflTransGen (L.zActiveDigraph z).Adj L.exit u := by
  classical
  simp [activeReachFromExit_def]

/-- Weighted arc capacity `M` on active arcs (`z_{e} = 1`) and `1` on inactive arcs (`z_{e} ≠ 1`)
for Section 4.2.2 minimum-weighted edge-cut separation. -/
noncomputable def oneWaySepWeight (z : DirectionAssignment μ ν) (M : ℝ) :
    TauCeti.Assignment L.driveDigraph.AdjHom ℝ :=
  by classical exact fun u v _ ↦ if z.dir (u, v) = 1 then M else 1

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.oneWaySepWeight`. -/
lemma oneWaySepWeight_apply (z : DirectionAssignment μ ν) (M : ℝ) {u v : Fin μ × Fin ν}
    (e : L.driveDigraph.AdjHom u v) :
    L.oneWaySepWeight z M e = by classical exact if z.dir (u, v) = 1 then M else 1 := by
  rfl

/-- Strengthened entrance edge-cut inequality `(44)` (`eq:strongedgecutconstraints1`): for
partition `W` (`W' = D \ W`), unblocked cell `c`, and `m ∈ 𝒟_{c}(W')`:
`y_{m} + ∑_{k ∈ 𝒫⁰_{c}(W')} x⁰_{k} + ∑_{k ∈ 𝒫⁹⁰_{c}(W')} x⁹⁰_{k} ≤ ∑_{W' → W} z_{e}`. -/
noncomputable def StrongOneWayEntranceEdgeCut (vars : LayoutAssignment μ ν)
    (z : DirectionAssignment μ ν) (W : Finset (Fin μ × Fin ν)) (c m : Fin μ × Fin ν) : Prop :=
  vars.y m + (∑ k ∈ L.invPark0Cut c (L.validDrive \ W), vars.x0 k) +
      (∑ k ∈ L.invPark90Cut c (L.validDrive \ W), vars.x90 k) ≤
    ∑ e ∈ L.gridArcs with e.1 ∈ L.validDrive \ W ∧ e.2 ∈ W, z.dir e

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.StrongOneWayEntranceEdgeCut`. -/
lemma strongOneWayEntranceEdgeCut_def (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν)
    (W : Finset (Fin μ × Fin ν)) (c m : Fin μ × Fin ν) :
    L.StrongOneWayEntranceEdgeCut vars z W c m ↔
      vars.y m + (∑ k ∈ L.invPark0Cut c (L.validDrive \ W), vars.x0 k) +
          (∑ k ∈ L.invPark90Cut c (L.validDrive \ W), vars.x90 k) ≤
        ∑ e ∈ L.gridArcs with e.1 ∈ L.validDrive \ W ∧ e.2 ∈ W, z.dir e := Iff.rfl

/-- Strengthened exit edge-cut inequality `(45)` (`eq:strongedgecutconstraints2`): for partition `W`
(`W' = D \ W`), unblocked cell `c`, and `m ∈ 𝒟_{c}(W')`:
`y_{m} + ∑_{k ∈ 𝒫⁰_{c}(W')} x⁰_{k} + ∑_{k ∈ 𝒫⁹⁰_{c}(W')} x⁹⁰_{k} ≤ ∑_{W → W'} z_{e}`. -/
noncomputable def StrongOneWayExitEdgeCut (vars : LayoutAssignment μ ν)
    (z : DirectionAssignment μ ν) (W : Finset (Fin μ × Fin ν)) (c m : Fin μ × Fin ν) : Prop :=
  vars.y m + (∑ k ∈ L.invPark0Cut c (L.validDrive \ W), vars.x0 k) +
      (∑ k ∈ L.invPark90Cut c (L.validDrive \ W), vars.x90 k) ≤
    ∑ e ∈ L.gridArcs with e.1 ∈ W ∧ e.2 ∈ L.validDrive \ W, z.dir e

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.StrongOneWayExitEdgeCut`. -/
lemma strongOneWayExitEdgeCut_def (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν)
    (W : Finset (Fin μ × Fin ν)) (c m : Fin μ × Fin ν) :
    L.StrongOneWayExitEdgeCut vars z W c m ↔
      vars.y m + (∑ k ∈ L.invPark0Cut c (L.validDrive \ W), vars.x0 k) +
          (∑ k ∈ L.invPark90Cut c (L.validDrive \ W), vars.x90 k) ≤
        ∑ e ∈ L.gridArcs with e.1 ∈ W ∧ e.2 ∈ L.validDrive \ W, z.dir e := Iff.rfl

private lemma strongEdgeCut_valid_aux {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {c m : Fin μ × Fin ν} {W : Finset (Fin μ × Fin ν)}
    {arcs : Finset ((Fin μ × Fin ν) × (Fin μ × Fin ν))}
    {rhs : ((Fin μ × Fin ν) × (Fin μ × Fin ν)) → ℝ}
    (hsp : L.SinglePurposeDisagg vars) (hacc : L.Accessible vars) (hb : L.BinaryLayout vars)
    (hc : c ∈ Finset.univ \ L.blocked) (hm_inv : m ∈ L.invDrive c)
    (hcut0 : (∀ e ∈ arcs, rhs e = 0) → ∀ u ∈ L.validDrive \ W, vars.y u = 0)
    (hm_sdiff : m ∈ L.validDrive \ W)
    (hrhs_val : ∀ e ∈ arcs, rhs e = 0 ∨ rhs e = 1) :
    vars.y m + (∑ k ∈ L.invPark0Cut c (L.validDrive \ W), vars.x0 k) +
        (∑ k ∈ L.invPark90Cut c (L.validDrive \ W), vars.x90 k) ≤
      ∑ e ∈ arcs, rhs e := by
  have hnn := (L.nonnegLayout_def vars).mp hb.nonneg
  have hacc' := (L.accessible_def vars).mp hacc
  have hsp_c := (L.singlePurposeDisagg_def vars).mp hsp c hc m hm_inv
  have h0_le : ∑ k ∈ L.invPark0Cut c (L.validDrive \ W), vars.x0 k ≤
      ∑ k ∈ L.invPark0 c, vars.x0 k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k hk _ ↦
      hnn.1 k (mem_invPark0.mp hk).1
  have h90_le : ∑ k ∈ L.invPark90Cut c (L.validDrive \ W), vars.x90 k ≤
      ∑ k ∈ L.invPark90 c, vars.x90 k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k hk _ ↦
      hnn.2.1 k (mem_invPark90.mp hk).1
  have hlhs_le1 : vars.y m + (∑ k ∈ L.invPark0Cut c (L.validDrive \ W), vars.x0 k) +
      (∑ k ∈ L.invPark90Cut c (L.validDrive \ W), vars.x90 k) ≤ 1 := by
    linarith
  have hnn_rhs : ∀ e ∈ arcs, 0 ≤ rhs e := fun e he ↦ by
    rcases hrhs_val e he with h0 | h1 <;> linarith
  by_cases hex : ∃ e ∈ arcs, rhs e = 1
  · obtain ⟨e, he_mem, he1⟩ := hex
    have hle_sum : rhs e ≤ ∑ e' ∈ arcs, rhs e' := Finset.single_le_sum hnn_rhs he_mem
    linarith
  · push Not at hex
    have hrhs0 : ∀ e ∈ arcs, rhs e = 0 := fun e he ↦ (hrhs_val e he).resolve_right (hex e he)
    have hsum0 : ∑ e ∈ arcs, rhs e = 0 := Finset.sum_eq_zero hrhs0
    have hy0 := hcut0 hrhs0
    have hm0 : vars.y m = 0 := hy0 m hm_sdiff
    have hx0 : ∑ k ∈ L.invPark0Cut c (L.validDrive \ W), vars.x0 k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      obtain ⟨hk_inv, hsub⟩ := mem_invPark0Cut.mp hk
      have hkP := (mem_invPark0.mp hk_inv).1
      have hk_le := (L.accessiblePark0_def vars).mp hacc'.1 k hkP
      have hk_sum : ∑ b ∈ L.park0Neighbors k, vars.y b = 0 :=
        Finset.sum_eq_zero fun b hb' ↦ hy0 b (hsub hb')
      linarith [hnn.1 k hkP]
    have hx90 : ∑ k ∈ L.invPark90Cut c (L.validDrive \ W), vars.x90 k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      obtain ⟨hk_inv, hsub⟩ := mem_invPark90Cut.mp hk
      have hkP := (mem_invPark90.mp hk_inv).1
      have hk_le := (L.accessiblePark90_def vars).mp hacc'.2 k hkP
      have hk_sum : ∑ b ∈ L.park90Neighbors k, vars.y b = 0 :=
        Finset.sum_eq_zero fun b hb' ↦ hy0 b (hsub hb')
      linarith [hnn.2.1 k hkP]
    linarith

/-- Universal validity of the strengthened entrance edge-cut inequality `(44)` for every
one-way layout satisfying `(3)–(5), (12)–(14), (28), (34)` on any partition `W ∈ 𝒲_{pq}`. -/
theorem strongOneWayEntranceEdgeCut_valid {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} (hsp : L.SinglePurposeDisagg vars) (hacc : L.Accessible vars)
    (hb : L.BinaryLayout vars) (hbz : L.BinaryDirection z) (hcut : L.OneWayEntranceEdgeCut vars z)
    {W : Finset (Fin μ × Fin ν)} (hW : L.IsOneWayPartition L.entrance W)
    {c m : Fin μ × Fin ν} (hc : c ∈ Finset.univ \ L.blocked)
    (hm : m ∈ L.invDriveCut c (L.validDrive \ W)) :
    L.StrongOneWayEntranceEdgeCut vars z W c m := by
  rw [strongOneWayEntranceEdgeCut_def]
  have hbz' := (L.binaryDirection_def z).mp hbz
  have hnn := ((L.nonnegLayout_def vars).mp hb.nonneg).2.2
  refine strongEdgeCut_valid_aux hsp hacc hb hc (mem_invDriveCut.mp hm).1 (fun h0 u hu ↦ ?_)
    (mem_invDriveCut.mp hm).2 (fun e he ↦ hbz' e (Finset.mem_filter.mp he).1)
  have hle := hcut W hW u hu
  have hsum0 : ∑ e ∈ L.gridArcs with e.1 ∈ L.validDrive \ W ∧ e.2 ∈ W, z.dir e = 0 :=
    Finset.sum_eq_zero h0
  linarith [hnn u (Finset.mem_sdiff.mp hu).1]

/-- Universal validity of the strengthened exit edge-cut inequality `(45)` for every one-way
layout satisfying `(3)–(5), (12)–(14), (28), (35)` on any partition `W ∈ 𝒲_{rs}`. -/
theorem strongOneWayExitEdgeCut_valid {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} (hsp : L.SinglePurposeDisagg vars) (hacc : L.Accessible vars)
    (hb : L.BinaryLayout vars) (hbz : L.BinaryDirection z) (hcut : L.OneWayExitEdgeCut vars z)
    {W : Finset (Fin μ × Fin ν)} (hW : L.IsOneWayPartition L.exit W)
    {c m : Fin μ × Fin ν} (hc : c ∈ Finset.univ \ L.blocked)
    (hm : m ∈ L.invDriveCut c (L.validDrive \ W)) :
    L.StrongOneWayExitEdgeCut vars z W c m := by
  rw [strongOneWayExitEdgeCut_def]
  have hbz' := (L.binaryDirection_def z).mp hbz
  have hnn := ((L.nonnegLayout_def vars).mp hb.nonneg).2.2
  refine strongEdgeCut_valid_aux hsp hacc hb hc (mem_invDriveCut.mp hm).1 (fun h0 u hu ↦ ?_)
    (mem_invDriveCut.mp hm).2 (fun e he ↦ hbz' e (Finset.mem_filter.mp he).1)
  have hle := hcut W hW u hu
  have hsum0 : ∑ e ∈ L.gridArcs with e.1 ∈ W ∧ e.2 ∈ L.validDrive \ W, z.dir e = 0 :=
    Finset.sum_eq_zero h0
  linarith [hnn u (Finset.mem_sdiff.mp hu).1]

private lemma card_crossingArcs_le_half_gridArcs (L : GridLot μ ν) (R : Finset (Fin μ × Fin ν)) :
    2 * (L.gridArcs.filter fun e ↦ e.1 ∈ R ∧ e.2 ∉ R).card ≤ L.gridArcs.card := by
  let E_out := L.gridArcs.filter fun e ↦ e.1 ∈ R ∧ e.2 ∉ R
  let E_in := L.gridArcs.filter fun e ↦ e.1 ∉ R ∧ e.2 ∈ R
  have hdisj : Disjoint E_out E_in := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact (Finset.mem_filter.mp he2).2.1 (Finset.mem_filter.mp he1).2.1
  have hcard_eq : E_out.card = E_in.card := by
    refine Finset.card_bij (fun e _ ↦ e.swap) (fun e he ↦ ?_) (fun e₁ _ e₂ _ h ↦ ?_)
      (fun e he ↦ ?_)
    · rw [Finset.mem_filter] at he ⊢
      exact ⟨swap_mem_gridArcs_iff.mpr he.1, he.2.2, he.2.1⟩
    · exact Prod.swap_injective h
    · rw [Finset.mem_filter] at he
      refine ⟨e.swap, Finset.mem_filter.mpr
        ⟨swap_mem_gridArcs_iff.mpr he.1, he.2.2, he.2.1⟩, Prod.swap_swap e⟩
  have hsub : E_out ∪ E_in ⊆ L.gridArcs :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hunion := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, ← hcard_eq] at hunion
  change 2 * E_out.card ≤ L.gridArcs.card
  omega

private lemma arrowSum_oneWaySepWeight_zero_cut_lt {L : GridLot μ ν}
    {z : DirectionAssignment μ ν} {M : ℝ} (hM : (L.gridArcs.card : ℝ) / 2 < M)
    {R : Finset (Fin μ × Fin ν)}
    (hno : ∀ a ∈ R, ∀ b ∉ R, L.driveDigraph.Adj a b → z.dir (a, b) ≠ 1) :
    TauCeti.arrowSum (L.oneWaySepWeight z M) R Rᶜ < M := by
  classical
  have heq : TauCeti.arrowSum (L.oneWaySepWeight z M) R Rᶜ =
      ((L.gridArcs.filter fun e ↦ e.1 ∈ R ∧ e.2 ∉ R).card : ℝ) := by
    rw [TauCeti.arrowSum_def]
    calc
      ∑ a ∈ R, ∑ b ∈ Rᶜ, ∑ e : L.driveDigraph.AdjHom a b, L.oneWaySepWeight z M e =
          ∑ a ∈ R, ∑ b ∈ Rᶜ, ∑ _e : L.driveDigraph.AdjHom a b, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦
          Finset.sum_congr rfl fun e _ ↦ ?_
        rw [oneWaySepWeight_apply, ite_eq_right (hno a ha b (Finset.mem_compl.mp hb) e.down)]
      _ = ∑ a ∈ R, ∑ b ∈ Rᶜ,
            if (a, b) ∈ L.gridArcs then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases h : L.driveDigraph.Adj a b
        · have harc : (a, b) ∈ L.gridArcs := mem_gridArcs.mpr h
          rw [ite_eq_left harc]
          have huniv : (Finset.univ : Finset (L.driveDigraph.AdjHom a b)) = {PLift.up h} := by
            ext ⟨_⟩; simp
          rw [huniv, Finset.sum_singleton]
        · have harc : (a, b) ∉ L.gridArcs := fun hm ↦ h (mem_gridArcs.mp hm)
          rw [ite_eq_right harc]
          have huniv : (Finset.univ : Finset (L.driveDigraph.AdjHom a b)) = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun ⟨e⟩ _ ↦ h e
          rw [huniv, Finset.sum_empty]
      _ = ∑ p ∈ R ×ˢ Rᶜ, if p ∈ L.gridArcs then (1 : ℝ) else 0 := by
        rw [← Finset.sum_product R Rᶜ (fun p ↦ if p ∈ L.gridArcs then (1 : ℝ) else 0)]
      _ = ∑ _p ∈ (R ×ˢ Rᶜ).filter (· ∈ L.gridArcs), (1 : ℝ) := by
        rw [Finset.sum_filter]
      _ = ∑ _e ∈ L.gridArcs.filter (fun e ↦ e.1 ∈ R ∧ e.2 ∉ R), (1 : ℝ) := by
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext e
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, and_comm]
      _ = ((L.gridArcs.filter fun e ↦ e.1 ∈ R ∧ e.2 ∉ R).card : ℝ) := by simp
  have hle_half : ((L.gridArcs.filter fun e ↦ e.1 ∈ R ∧ e.2 ∉ R).card : ℝ) ≤
      (L.gridArcs.card : ℝ) / 2 := by
    have h2 : (2 : ℝ) * ((L.gridArcs.filter fun e ↦ e.1 ∈ R ∧ e.2 ∉ R).card : ℝ) ≤
        L.gridArcs.card := by
      exact_mod_cast L.card_crossingArcs_le_half_gridArcs R
    linarith
  linarith

/-- Whenever `L.gridArcs.Nonempty`, `M = L.gridArcs.card` satisfies the big-`M` strict inequality
`(L.gridArcs.card : ℝ) / 2 < M` used in Section 4.2.2 minimum-weighted edge-cut separation. -/
lemma half_gridArcs_lt_gridArcs_of_nonempty {L : GridLot μ ν} (h : L.gridArcs.Nonempty) :
    (L.gridArcs.card : ℝ) / 2 < (L.gridArcs.card : ℝ) := by
  have hpos : (0 : ℝ) < L.gridArcs.card := Nat.cast_pos.mpr (Finset.card_pos.mpr h)
  linarith

private lemma oneWaySepWeight_nonneg {L : GridLot μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (hM : 0 ≤ M) : 0 ≤ L.oneWaySepWeight z M := fun u v e ↦ by
  classical
  rw [oneWaySepWeight_apply]
  split_ifs
  · exact hM
  · exact zero_le_one

private lemma extract_minWeightedCut {L : GridLot μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    {A B : Finset (Fin μ × Fin ν)} (hAB : Disjoint A B) (hM : (L.gridArcs.card : ℝ) / 2 < M)
    (hnoA : ∀ a ∈ A, ∀ b ∉ A, L.driveDigraph.Adj a b → z.dir (a, b) ≠ 1) :
    ∃ R : Finset (Fin μ × Fin ν), A ⊆ R ∧ Disjoint R B ∧
      TerminalCut.IsMinimum (fun T ↦ TauCeti.arrowSum (L.oneWaySepWeight z M) T Tᶜ) A B R ∧
      TauCeti.arrowSum (L.oneWaySepWeight z M) R Rᶜ < M ∧
      (∀ u ∈ R, ∀ v ∉ R, (u, v) ∈ L.gridArcs → z.dir (u, v) ≠ 1) := by
  classical
  have hM0 : 0 < M := lt_of_le_of_lt (by positivity) hM
  let cap := L.oneWaySepWeight z M
  let auxCap := TauCeti.auxTerminalCapacity (A := A) (B := B) cap (fun _ ↦ M) (fun _ ↦ M)
  have haux_nn : 0 ≤ auxCap :=
    TauCeti.auxTerminalCapacity_nonneg (oneWaySepWeight_nonneg hM0.le)
      (fun _ _ ↦ hM0.le) (fun _ _ ↦ hM0.le)
  have hst : (Sum.inr false : (Fin μ × Fin ν) ⊕ Bool) ≠ Sum.inr true := by simp
  obtain ⟨f, S, hσ, hτ, hval_eq⟩ := TauCeti.Flow.exists_val_eq_arrowSum hst haux_nn
  have hA_adm : TerminalCut.IsAdmissible A B A :=
    TerminalCut.isAdmissible_iff.mpr ⟨Subset.rfl, hAB⟩
  have hS0_sep : (Sum.inr false : (Fin μ × Fin ν) ⊕ Bool) ∈ A.disjSum {false} ∧
      Sum.inr true ∉ A.disjSum {false} := ⟨by simp, by simp⟩
  have hcut_lt : TauCeti.arrowSum auxCap S Sᶜ < M := by
    calc
      TauCeti.arrowSum auxCap S Sᶜ = f.val := hval_eq.symm
      _ ≤ TauCeti.arrowSum auxCap (A.disjSum {false}) (A.disjSum {false})ᶜ :=
        f.val_le_arrowSum hS0_sep.1 hS0_sep.2
      _ = TauCeti.arrowSum cap A Aᶜ := hA_adm.arrowSum_auxTerminalCapacity cap _ _
      _ < M := arrowSum_oneWaySepWeight_zero_cut_lt hM hnoA
  have hsum_eq := TauCeti.arrowSum_auxTerminalCapacity (A := A) (B := B) cap
    (fun _ ↦ M) (fun _ ↦ M) hσ hτ
  have hcap_nn : 0 ≤ TauCeti.arrowSum cap S.toLeft S.toLeftᶜ :=
    TauCeti.arrowSum_nonneg (oneWaySepWeight_nonneg hM0.le) _ _
  have hA_diff : A \ S.toLeft = ∅ := by
    by_contra hne
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hM_le : M ≤ ∑ x ∈ A \ S.toLeft, M :=
      Finset.single_le_sum (s := A \ S.toLeft) (f := fun _ ↦ M) (fun _ _ ↦ hM0.le) ha
    have hB_nn : 0 ≤ ∑ b ∈ B ∩ S.toLeft, M := Finset.sum_nonneg fun _ _ ↦ hM0.le
    linarith
  have hA_sub : A ⊆ S.toLeft := Finset.sdiff_eq_empty_iff_subset.mp hA_diff
  have hB_inter : B ∩ S.toLeft = ∅ := by
    by_contra hne
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hM_le : M ≤ ∑ x ∈ B ∩ S.toLeft, M :=
      Finset.single_le_sum (s := B ∩ S.toLeft) (f := fun _ ↦ M) (fun _ _ ↦ hM0.le) hb
    have hA_nn : 0 ≤ ∑ a ∈ A \ S.toLeft, M := Finset.sum_nonneg fun _ _ ↦ hM0.le
    linarith
  have hdisj : Disjoint S.toLeft B := Finset.disjoint_iff_inter_eq_empty.mpr
    (by rwa [Finset.inter_comm])
  have hS_cap_eq : TauCeti.arrowSum cap S.toLeft S.toLeftᶜ = TauCeti.arrowSum auxCap S Sᶜ := by
    rw [hsum_eq, hA_diff, hB_inter, Finset.sum_empty, zero_add, zero_add]
  have hmin : TerminalCut.IsMinimum (fun T ↦ TauCeti.arrowSum cap T Tᶜ) A B S.toLeft := by
    refine TerminalCut.isMinimum_iff.mpr ⟨TerminalCut.isAdmissible_iff.mpr ⟨hA_sub, hdisj⟩,
      fun T hT ↦ ?_⟩
    calc
      TauCeti.arrowSum cap S.toLeft S.toLeftᶜ = f.val := hS_cap_eq.trans hval_eq.symm
      _ ≤ TauCeti.arrowSum auxCap (T.disjSum {false}) (T.disjSum {false})ᶜ :=
        f.val_le_arrowSum (by simp) (by simp)
      _ = TauCeti.arrowSum cap T Tᶜ := hT.arrowSum_auxTerminalCapacity cap _ _
  have hno_cross : ∀ u ∈ S.toLeft, ∀ v ∉ S.toLeft, (u, v) ∈ L.gridArcs → z.dir (u, v) ≠ 1 := by
    intro u hu v hv he hz1
    let e' : L.driveDigraph.AdjHom u v := ⟨mem_gridArcs.mp he⟩
    have hle := TauCeti.apply_le_arrowSum (f := cap) (oneWaySepWeight_nonneg (z := z) hM0.le)
      hu (Finset.mem_compl.mpr hv) e'
    have hwt : cap e' = M := by dsimp [cap]; rw [oneWaySepWeight_apply, ite_eq_left hz1]
    linarith
  exact ⟨S.toLeft, hA_sub, hdisj, hmin, hS_cap_eq.symm ▸ hcut_lt, hno_cross⟩

private lemma isOneWayPartition_component {L : GridLot μ ν} {W₀ : Finset (Fin μ × Fin ν)}
    (hW₀ : W₀ ⊆ L.validDrive) {root : Fin μ × Fin ν} (hroot : root ∈ W₀) :
    let W := by
      classical
      exact W₀.filter fun x ↦
        ReflTransGen (fun u v ↦ u ∈ W₀ ∧ v ∈ W₀ ∧ L.driveDigraph.Adj u v) root x
    W ⊆ W₀ ∧ L.IsOneWayPartition root W ∧
      ∀ {u v}, u ∈ W₀ → v ∈ W → L.driveDigraph.Adj u v → u ∈ W := by
  classical
  let W := W₀.filter fun x ↦
    ReflTransGen (fun u v ↦ u ∈ W₀ ∧ v ∈ W₀ ∧ L.driveDigraph.Adj u v) root x
  have hW_sub : W ⊆ W₀ := Finset.filter_subset _ _
  have hW_conn : L.StronglyConnectedOn W := by
    refine stronglyConnectedOn_of_toRoot (root := root) fun a ha ↦ ?_
    have hp := (Finset.mem_filter.mp ha).2
    have hfrom : ∀ x,
        ReflTransGen (fun u v ↦ u ∈ W₀ ∧ v ∈ W₀ ∧ L.driveDigraph.Adj u v) root x →
        ReflTransGen (fun u v ↦ u ∈ W ∧ v ∈ W ∧ L.driveDigraph.Adj u v) root x := by
      intro x hx
      induction hx with
      | refl => exact ReflTransGen.refl
      | @tail u v hu_reach huv ih =>
        have huW : u ∈ W := Finset.mem_filter.mpr ⟨huv.1, hu_reach⟩
        have hvW : v ∈ W := Finset.mem_filter.mpr ⟨huv.2.1, ReflTransGen.tail hu_reach huv⟩
        exact ReflTransGen.tail ih ⟨huW, hvW, huv.2.2⟩
    exact reflTransGen_inSet_symm (hfrom a hp)
  refine ⟨hW_sub, ⟨Subset.trans hW_sub hW₀, Finset.mem_filter.mpr ⟨hroot, ReflTransGen.refl⟩,
    hW_conn⟩, fun {u v} hu_W₀ hvW huv ↦ ?_⟩
  exact Finset.mem_filter.mpr ⟨hu_W₀, ReflTransGen.tail (Finset.mem_filter.mp hvW).2
    ⟨hW_sub hvW, hu_W₀, L.isSymmetric_driveDigraph huv⟩⟩

/-- Minimum-weighted edge-cut separation `(44)` for Section 4.2.2 (`sec:disc_infeasible_one_way`):
orienting the auxiliary terminal network with super-source linked to `D^{int} \ D^{int}_{pq}` and
`D^{int}_{pq}` linked to the super-sink yields a minimum-weight cut `R` separating them, and the
`L.entrance`-component `W` of `D \ R` forms an admissible one-way partition `W ∈ 𝒲_{pq}` (`D \ W`
containing `D^{int} \ D^{int}_{pq}`) with zero active crossing arcs `D \ W → W`, strictly
separating every `m ∈ D^{int} \ D^{int}_{pq}` (`¬ StrongOneWayEntranceEdgeCut vars z W m m`) while
preserving validity `(44)` for all feasible layouts. -/
theorem exists_minWeightedEdgeCut_entrance {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} {M : ℝ}
    (hent : L.entrance ∈ L.validDrive) (hb : L.BinaryLayout vars) (hfix : L.FixedOneWayDrive vars)
    (hzh : L.OneWayDirectionHead vars z) (hbz : L.BinaryDirection z)
    (hM : (L.gridArcs.card : ℝ) / 2 < M) :
    let A := L.activeDriveSet vars \ L.activeReachToEntrance vars z
    let B := L.activeReachToEntrance vars z
    ∃ (R W : Finset (Fin μ × Fin ν)),
      A ⊆ R ∧ Disjoint R B ∧
      TerminalCut.IsMinimum (fun T ↦ TauCeti.arrowSum (L.oneWaySepWeight z M) T Tᶜ) A B R ∧
      TauCeti.arrowSum (L.oneWaySepWeight z M) R Rᶜ < M ∧
      L.IsOneWayPartition L.entrance W ∧
      A ⊆ L.validDrive \ W ∧
      (∀ e ∈ L.gridArcs, e.1 ∈ L.validDrive \ W → e.2 ∈ W → z.dir e = 0) ∧
      (∀ m ∈ A, ¬ L.StrongOneWayEntranceEdgeCut vars z W m m) ∧
      (∀ vars' : LayoutAssignment μ ν, ∀ z' : DirectionAssignment μ ν,
        L.SinglePurposeDisagg vars' → L.Accessible vars' → L.BinaryLayout vars' →
          L.BinaryDirection z' → L.OneWayEntranceEdgeCut vars' z' →
          ∀ c ∈ Finset.univ \ L.blocked, ∀ m ∈ L.invDriveCut c (L.validDrive \ W),
            L.StrongOneWayEntranceEdgeCut vars' z' W c m) := by
  classical
  have hbin := ((L.binaryLayout_def vars).mp hb).2.2
  have hnn := (L.nonnegLayout_def vars).mp hb.nonneg
  have hbz' := (L.binaryDirection_def z).mp hbz
  have hzh' := (L.oneWayDirectionHead_def vars z).mp hzh
  let A := L.activeDriveSet vars \ L.activeReachToEntrance vars z
  let B := L.activeReachToEntrance vars z
  have hAB : Disjoint A B := disjoint_sdiff_self_left
  have hnoA : ∀ a ∈ A, ∀ b ∉ A, L.driveDigraph.Adj a b → z.dir (a, b) ≠ 1 := by
    intro a ha b hb_not hdig hz1
    have harc : (a, b) ∈ L.gridArcs := mem_gridArcs.mpr hdig
    have hbD : b ∈ L.validDrive := (driveDigraph_adj.mp hdig).2.1
    have hb1 : vars.y b = 1 := (hbin b hbD).resolve_left fun h0 ↦ by
      linarith [hzh' (a, b) harc]
    have hact_b : b ∈ L.activeDriveSet vars := mem_activeDriveSet.mpr ⟨hbD, hb1⟩
    by_cases hbB : b ∈ B
    · exact (Finset.mem_sdiff.mp ha).2 (mem_activeReachToEntrance.mpr
        ⟨(Finset.mem_sdiff.mp ha).1, ReflTransGen.head (zActiveDigraph_adj.mpr ⟨harc, hz1⟩)
          (mem_activeReachToEntrance.mp hbB).2⟩)
    · exact hb_not (Finset.mem_sdiff.mpr ⟨hact_b, hbB⟩)
  obtain ⟨R, hAR, hRB, hmin, hR_lt, hR_no⟩ := extract_minWeightedCut hAB hM hnoA
  let W₀ := L.validDrive \ R
  have hy_ent : vars.y L.entrance = 1 :=
    (L.fixedOneWayDrive_def vars).mp hfix L.entrance
      (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have hent_B : L.entrance ∈ B := mem_activeReachToEntrance.mpr
    ⟨mem_activeDriveSet.mpr ⟨hent, hy_ent⟩, ReflTransGen.refl⟩
  have hent_W₀ : L.entrance ∈ W₀ :=
    Finset.mem_sdiff.mpr ⟨hent, Finset.disjoint_right.mp hRB hent_B⟩
  obtain ⟨hW_sub_W₀, hW_part, hW_closed⟩ :=
    isOneWayPartition_component (L := L) (W₀ := W₀) Finset.sdiff_subset hent_W₀
  let W := W₀.filter fun x ↦
    ReflTransGen (fun u v ↦ u ∈ W₀ ∧ v ∈ W₀ ∧ L.driveDigraph.Adj u v) L.entrance x
  have hA_sub : A ⊆ L.validDrive \ W := fun m hm ↦ by
    have hmD : m ∈ L.validDrive := (mem_activeDriveSet.mp (Finset.mem_sdiff.mp hm).1).1
    exact Finset.mem_sdiff.mpr ⟨hmD, fun hmW ↦ (Finset.mem_sdiff.mp (hW_sub_W₀ hmW)).2 (hAR hm)⟩
  have hcross0 : ∀ e ∈ L.gridArcs, e.1 ∈ L.validDrive \ W → e.2 ∈ W → z.dir e = 0 := by
    intro ⟨u, v⟩ harc hu_sdiff hvW
    have hv_notR : v ∉ R := (Finset.mem_sdiff.mp (hW_sub_W₀ hvW)).2
    have hu_R : u ∈ R := by
      by_contra hu_notR
      have hu_W₀ : u ∈ W₀ := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu_sdiff).1, hu_notR⟩
      exact (Finset.mem_sdiff.mp hu_sdiff).2 (hW_closed hu_W₀ hvW (mem_gridArcs.mp harc))
    exact (hbz' (u, v) harc).resolve_right (hR_no u hu_R v hv_notR harc)
  refine ⟨R, W, hAR, hRB, hmin, hR_lt, hW_part, hA_sub, hcross0, ?_, ?_⟩
  · intro m hm hcut
    rw [strongOneWayEntranceEdgeCut_def] at hcut
    have hm1 : vars.y m = 1 := (mem_activeDriveSet.mp (Finset.mem_sdiff.mp hm).1).2
    have h0_nn : 0 ≤ ∑ k ∈ L.invPark0Cut m (L.validDrive \ W), vars.x0 k :=
      Finset.sum_nonneg fun k hk ↦ hnn.1 k (mem_invPark0.mp (mem_invPark0Cut.mp hk).1).1
    have h90_nn : 0 ≤ ∑ k ∈ L.invPark90Cut m (L.validDrive \ W), vars.x90 k :=
      Finset.sum_nonneg fun k hk ↦ hnn.2.1 k (mem_invPark90.mp (mem_invPark90Cut.mp hk).1).1
    have hsum0 : ∑ e ∈ L.gridArcs with e.1 ∈ L.validDrive \ W ∧ e.2 ∈ W, z.dir e = 0 :=
      Finset.sum_eq_zero fun e he ↦ hcross0 e (Finset.mem_filter.mp he).1
        (Finset.mem_filter.mp he).2.1 (Finset.mem_filter.mp he).2.2
    linarith
  · intro vars' z' hsp' hacc' hb' hbz' hcut' c hc m hm
    exact strongOneWayEntranceEdgeCut_valid hsp' hacc' hb' hbz' hcut' hW_part hc hm

/-- Minimum-weighted edge-cut separation `(45)` for Section 4.2.2 (`sec:disc_infeasible_one_way`):
orienting the auxiliary terminal network with super-source linked to `D^{int}_{rs}` and
`D^{int} \ D^{int}_{rs}` linked to the super-sink yields a minimum-weight cut `R` separating them,
and the `L.exit`-component `W` of `D ∩ R` forms an admissible one-way partition `W ∈ 𝒲_{rs}`
(`D \ W` containing `D^{int} \ D^{int}_{rs}`) with zero active crossing arcs `W → D \ W`, strictly
separating every `m ∈ D^{int} \ D^{int}_{rs}` (`¬ StrongOneWayExitEdgeCut vars z W m m`) while
preserving validity `(45)` for all feasible layouts. -/
theorem exists_minWeightedEdgeCut_exit {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} {M : ℝ}
    (hexit : L.exit ∈ L.validDrive) (hb : L.BinaryLayout vars) (hfix : L.FixedOneWayDrive vars)
    (hzh : L.OneWayDirectionHead vars z) (hbz : L.BinaryDirection z)
    (hM : (L.gridArcs.card : ℝ) / 2 < M) :
    let A := L.activeReachFromExit vars z
    let B := L.activeDriveSet vars \ L.activeReachFromExit vars z
    ∃ (R W : Finset (Fin μ × Fin ν)),
      A ⊆ R ∧ Disjoint R B ∧
      TerminalCut.IsMinimum (fun T ↦ TauCeti.arrowSum (L.oneWaySepWeight z M) T Tᶜ) A B R ∧
      TauCeti.arrowSum (L.oneWaySepWeight z M) R Rᶜ < M ∧
      L.IsOneWayPartition L.exit W ∧
      B ⊆ L.validDrive \ W ∧
      (∀ e ∈ L.gridArcs, e.1 ∈ W → e.2 ∈ L.validDrive \ W → z.dir e = 0) ∧
      (∀ m ∈ B, ¬ L.StrongOneWayExitEdgeCut vars z W m m) ∧
      (∀ vars' : LayoutAssignment μ ν, ∀ z' : DirectionAssignment μ ν,
        L.SinglePurposeDisagg vars' → L.Accessible vars' → L.BinaryLayout vars' →
          L.BinaryDirection z' → L.OneWayExitEdgeCut vars' z' →
          ∀ c ∈ Finset.univ \ L.blocked, ∀ m ∈ L.invDriveCut c (L.validDrive \ W),
            L.StrongOneWayExitEdgeCut vars' z' W c m) := by
  classical
  have hbin := ((L.binaryLayout_def vars).mp hb).2.2
  have hnn := (L.nonnegLayout_def vars).mp hb.nonneg
  have hbz' := (L.binaryDirection_def z).mp hbz
  have hzh' := (L.oneWayDirectionHead_def vars z).mp hzh
  let A := L.activeReachFromExit vars z
  let B := L.activeDriveSet vars \ L.activeReachFromExit vars z
  have hAB : Disjoint A B := disjoint_sdiff_self_right
  have hnoA : ∀ a ∈ A, ∀ b ∉ A, L.driveDigraph.Adj a b → z.dir (a, b) ≠ 1 := by
    intro a ha b hb_not hdig hz1
    have harc : (a, b) ∈ L.gridArcs := mem_gridArcs.mpr hdig
    have hbD : b ∈ L.validDrive := (driveDigraph_adj.mp hdig).2.1
    have hb1 : vars.y b = 1 := (hbin b hbD).resolve_left fun h0 ↦ by
      linarith [hzh' (a, b) harc]
    have hact_b : b ∈ L.activeDriveSet vars := mem_activeDriveSet.mpr ⟨hbD, hb1⟩
    exact hb_not (mem_activeReachFromExit.mpr
      ⟨hact_b, ReflTransGen.tail (mem_activeReachFromExit.mp ha).2
        (zActiveDigraph_adj.mpr ⟨harc, hz1⟩)⟩)
  obtain ⟨R, hAR, hRB, hmin, hR_lt, hR_no⟩ := extract_minWeightedCut hAB hM hnoA
  let W₀ := L.validDrive ∩ R
  have hy_exit : vars.y L.exit = 1 :=
    (L.fixedOneWayDrive_def vars).mp hfix L.exit
      (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hexit_A : L.exit ∈ A := mem_activeReachFromExit.mpr
    ⟨mem_activeDriveSet.mpr ⟨hexit, hy_exit⟩, ReflTransGen.refl⟩
  have hexit_W₀ : L.exit ∈ W₀ := Finset.mem_inter.mpr ⟨hexit, hAR hexit_A⟩
  obtain ⟨hW_sub_W₀, hW_part, hW_closed⟩ :=
    isOneWayPartition_component (L := L) (W₀ := W₀) Finset.inter_subset_left hexit_W₀
  let W := W₀.filter fun x ↦
    ReflTransGen (fun u v ↦ u ∈ W₀ ∧ v ∈ W₀ ∧ L.driveDigraph.Adj u v) L.exit x
  have hB_sub : B ⊆ L.validDrive \ W := fun m hm ↦ by
    have hmD : m ∈ L.validDrive := (mem_activeDriveSet.mp (Finset.mem_sdiff.mp hm).1).1
    exact Finset.mem_sdiff.mpr ⟨hmD, fun hmW ↦
      Finset.disjoint_left.mp hRB (Finset.mem_inter.mp (hW_sub_W₀ hmW)).2 hm⟩
  have hcross0 : ∀ e ∈ L.gridArcs, e.1 ∈ W → e.2 ∈ L.validDrive \ W → z.dir e = 0 := by
    intro ⟨u, v⟩ harc huW hv_sdiff
    have hu_R : u ∈ R := (Finset.mem_inter.mp (hW_sub_W₀ huW)).2
    have hv_notR : v ∉ R := by
      intro hvR
      have hv_W₀ : v ∈ W₀ := Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hv_sdiff).1, hvR⟩
      exact (Finset.mem_sdiff.mp hv_sdiff).2
        (hW_closed hv_W₀ huW (L.isSymmetric_driveDigraph (mem_gridArcs.mp harc)))
    exact (hbz' (u, v) harc).resolve_right (hR_no u hu_R v hv_notR harc)
  refine ⟨R, W, hAR, hRB, hmin, hR_lt, hW_part, hB_sub, hcross0, ?_, ?_⟩
  · intro m hm hcut
    rw [strongOneWayExitEdgeCut_def] at hcut
    have hm1 : vars.y m = 1 := (mem_activeDriveSet.mp (Finset.mem_sdiff.mp hm).1).2
    have h0_nn : 0 ≤ ∑ k ∈ L.invPark0Cut m (L.validDrive \ W), vars.x0 k :=
      Finset.sum_nonneg fun k hk ↦ hnn.1 k (mem_invPark0.mp (mem_invPark0Cut.mp hk).1).1
    have h90_nn : 0 ≤ ∑ k ∈ L.invPark90Cut m (L.validDrive \ W), vars.x90 k :=
      Finset.sum_nonneg fun k hk ↦ hnn.2.1 k (mem_invPark90.mp (mem_invPark90Cut.mp hk).1).1
    have hsum0 : ∑ e ∈ L.gridArcs with e.1 ∈ W ∧ e.2 ∈ L.validDrive \ W, z.dir e = 0 :=
      Finset.sum_eq_zero fun e he ↦ hcross0 e (Finset.mem_filter.mp he).1
        (Finset.mem_filter.mp he).2.1 (Finset.mem_filter.mp he).2.2
    linarith
  · intro vars' z' hsp' hacc' hb' hbz' hcut' c hc m hm
    exact strongOneWayExitEdgeCut_valid hsp' hacc' hb' hbz' hcut' hW_part hc hm

end WeightedEdgeCutSeparation

end GridLot

end Papers.arxiv_2506_09961
