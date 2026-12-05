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

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2506_09961.TwoWayFlow
public import TauCeti.Combinatorics.Network.Menger.Vertex

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two-Way Branch-and-Cut Formulation, Valid Inequalities, and Feasibility Cuts

This module formalizes the flow-free vertex-cut formulation, strengthened valid inequalities,
bidirectional hop inequalities, and dynamic minimum-separator feasibility cuts for two-way
parking lots from Section 4.1 of Thomas and Rambha (2026), *A Branch-and-Cut Algorithm for the
Optimal Design of Parking Lots with One-way and Two-way Lanes* (`arXiv:2506.09961v3`):

- Vertex-cut partitions `(V_{pq}, V, V'_{pq})` on the driving grid graph `G = (D, A)`
  (`GridLot.twoWayPartitionSide`, `GridLot.twoWayPartitionComp`, `GridLot.IsTwoWayVertexSep`),
  with cut constraints `(29)` (`GridLot.TwoWayVertexCut`) and full branch-and-cut feasibility
  (`GridLot.TwoWayBranchCutFeasible` and literal `GridLot.TwoWayBranchCutFeasibleLit`).
- Exact equivalence between the vertex-cut branch-and-cut formulation `(29)` and the
  flow-based two-way formulation `(6)–(9), (15)` (`GridLot.twoWayVertexCut_iff_entranceConnected`,
  `GridLot.twoWayBranchCutFeasible_iff_exists_flow`).
- Strengthened cut index sets `𝒫⁰_{ij}(S)`, `𝒫⁹⁰_{ij}(S)`, `𝒟_{ij}(S)` (`GridLot.invPark0Cut`,
  `GridLot.invPark90Cut`, `GridLot.invDriveCut`) and validity of the strengthened cut
  inequalities `(31)` (`GridLot.StrongVertexCut`, `GridLot.strongVertexCut_valid`).
- Graph distance hop layers `H_{u}^{d}` (`GridLot.hopNodes`), separation lemmas, and validity of
  the forward `(32)` (`GridLot.ForwardHopInequality`, `GridLot.forwardHop_valid`) and reverse
  (`GridLot.ReverseHopInequality`, `GridLot.reverseHop_valid`) bidirectional hop inequalities.
- Shrunk essential vertex separators `GridLot.essentialTwoWaySep` (`main_v3.tex:820, 825, 882,
  891, 922`) isolating a separated set or component `K ⊆ V'_{pq}` while preserving
  `GridLot.IsTwoWayVertexSep`, `K ⊆ V'_{pq}`, `GridLot.StrongVertexCut` validity, and
  inclusion-minimality.
- Active-component node contraction `GridLot.ContractedTwoWayHom` and Menger-based extraction of a
  minimum-cardinality vertex separator `(33)` (`GridLot.exists_minSeparator_separationCut`,
  `GridLot.exists_essentialMinSeparator_separationCut`) that cuts off a disconnected integer layout
  while remaining valid for every feasible layout.

## Source correspondence

- Section 4.1 (`sec:two-way-branch-and-cut`, `(29)`, `eq:cutconstraints`):
  `GridLot.IsTwoWayVertexSep`, `GridLot.twoWayPartitionSide`, `GridLot.twoWayPartitionComp`,
  `GridLot.TwoWayVertexCut`, `GridLot.TwoWayBranchCutFeasible`,
  `GridLot.twoWayVertexCut_iff_entranceConnected`,
  `GridLot.twoWayBranchCutFeasible_iff_exists_flow`.
- Section 4.1.1 (`sec:vis_two_way`, `(31)`, `eq:strongcutconstraints`):
  `GridLot.invPark0Cut`, `GridLot.invPark90Cut`, `GridLot.invDriveCut`,
  `GridLot.StrongVertexCut`, `GridLot.strongVertexCut_valid`,
  `GridLot.essentialTwoWaySep`, `GridLot.strongVertexCut_essentialTwoWaySep_valid`.
- Section 4.1.1 (`(32)`, `eq:hop1`, reverse hop prose): `GridLot.hopNodes`,
  `GridLot.ForwardHopInequality`, `GridLot.forwardHop_valid`, `GridLot.ReverseHopInequality`,
  `GridLot.reverseHop_valid`.
- Section 4.1.2 (`sec:disc_infeasible_two_way`, `(33)`, `eq:strongcutconstraints_feasibility`):
  `GridLot.IsDisconnectedActiveComponent`, `GridLot.ContractedTwoWayHom`,
  `GridLot.exists_minSeparator_separationCut`, `GridLot.exists_essentialMinSeparator_separationCut`.

## Formalization Notes

Section 4.1 (`F^{CCC}_{2W}`, `main_v3.tex:750–754`) omits `(1)` alongside `(3)` when
cross-referencing Section 2.2; `GridLot.TwoWayBranchCutFeasible` includes
`GridLot.SinglePurpose` (`(1) ∧ (3)`), while `GridLot.TwoWayBranchCutFeasibleLit` records
the literal constraint list `(3)–(5), (11)–(14), (29)`.
-/

public section

open Finset Relation TauCeti

namespace Papers.arxiv_2506_09961

namespace GridLot

/-! ### 1. Vertex separators, two-way partitions, and cut equivalence `(29)` -/

section VertexCuts

variable {μ ν : ℕ} (L : GridLot μ ν)

/-- Reachability from `L.entrance` to `u` inside `L.driveDigraph` while avoiding all vertices in
`V`. -/
def ReachableAvoidingEntrance (V : Finset (Fin μ × Fin ν)) (u : Fin μ × Fin ν) : Prop :=
  L.entrance ∉ V ∧
    ReflTransGen (fun a b ↦ a ∉ V ∧ b ∉ V ∧ L.driveDigraph.Adj a b) L.entrance u

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.ReachableAvoidingEntrance`. -/
lemma reachableAvoidingEntrance_def (V : Finset (Fin μ × Fin ν)) (u : Fin μ × Fin ν) :
    L.ReachableAvoidingEntrance V u ↔
      L.entrance ∉ V ∧
        ReflTransGen (fun a b ↦ a ∉ V ∧ b ∉ V ∧ L.driveDigraph.Adj a b) L.entrance u := Iff.rfl

/-- Partition side `V_{pq}` containing the entrance `(p, q)`: all valid driving anchors reachable
from `(p, q)` in `G \ V`. Empty when `(p, q) ∈ V`. -/
noncomputable def twoWayPartitionSide (V : Finset (Fin μ × Fin ν)) : Finset (Fin μ × Fin ν) := by
  classical
  exact L.validDrive.filter fun u ↦ L.ReachableAvoidingEntrance V u

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.twoWayPartitionSide`. -/
lemma twoWayPartitionSide_def (V : Finset (Fin μ × Fin ν)) :
    L.twoWayPartitionSide V =
      by classical exact L.validDrive.filter fun u ↦ L.ReachableAvoidingEntrance V u := by
  rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.twoWayPartitionSide`. -/
@[simp] lemma mem_twoWayPartitionSide {L : GridLot μ ν} {V : Finset (Fin μ × Fin ν)}
    {u : Fin μ × Fin ν} :
    u ∈ L.twoWayPartitionSide V ↔ u ∈ L.validDrive ∧ L.ReachableAvoidingEntrance V u := by
  classical
  simp [twoWayPartitionSide]

/-- Partition side `V'_{pq} = D \ (V_{pq} ∪ V)` containing all valid driving anchors outside `V`
that are unreachable from `(p, q)` in `G \ V`. -/
noncomputable def twoWayPartitionComp (V : Finset (Fin μ × Fin ν)) : Finset (Fin μ × Fin ν) :=
  L.validDrive \ (L.twoWayPartitionSide V ∪ V)

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.twoWayPartitionComp`. -/
lemma twoWayPartitionComp_def (V : Finset (Fin μ × Fin ν)) :
    L.twoWayPartitionComp V = L.validDrive \ (L.twoWayPartitionSide V ∪ V) := by
  rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.twoWayPartitionComp`. -/
@[simp] lemma mem_twoWayPartitionComp {L : GridLot μ ν} {V : Finset (Fin μ × Fin ν)}
    {u : Fin μ × Fin ν} :
    u ∈ L.twoWayPartitionComp V ↔
      u ∈ L.validDrive ∧ u ∉ L.twoWayPartitionSide V ∧ u ∉ V := by
  rw [twoWayPartitionComp_def, Finset.mem_sdiff, Finset.mem_union, not_or]

/-- Admissibility condition `V ∈ 𝒱_{pq}` for a two-way vertex separator: `V ⊆ D` and
`(p, q) ∉ V`. -/
def IsTwoWayVertexSep (V : Finset (Fin μ × Fin ν)) : Prop :=
  V ⊆ L.validDrive ∧ L.entrance ∉ V

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.IsTwoWayVertexSep`. -/
lemma isTwoWayVertexSep_def (V : Finset (Fin μ × Fin ν)) :
    L.IsTwoWayVertexSep V ↔ V ⊆ L.validDrive ∧ L.entrance ∉ V := Iff.rfl

/-- When `(p, q) ∈ D` and `(p, q) ∉ V`, the entrance belongs to `V_{pq}`. -/
lemma entrance_mem_twoWayPartitionSide {L : GridLot μ ν} {V : Finset (Fin μ × Fin ν)}
    (hent : L.entrance ∈ L.validDrive) (hV : L.entrance ∉ V) :
    L.entrance ∈ L.twoWayPartitionSide V :=
  mem_twoWayPartitionSide.mpr ⟨hent, hV, ReflTransGen.refl⟩

/-- Every vertex in `V_{pq}` avoids `V`. -/
lemma notMem_of_mem_twoWayPartitionSide {L : GridLot μ ν} {V : Finset (Fin μ × Fin ν)}
    {u : Fin μ × Fin ν} (hu : u ∈ L.twoWayPartitionSide V) : u ∉ V := by
  obtain ⟨_, hno, hp⟩ := mem_twoWayPartitionSide.mp hu
  cases hp with
  | refl => exact hno
  | tail _ h => exact h.2.1

/-- `V'_{pq} ∪ V` is a subset of `D`. -/
lemma twoWayPartitionComp_union_subset_validDrive {L : GridLot μ ν}
    {V : Finset (Fin μ × Fin ν)} (hV : V ⊆ L.validDrive) :
    L.twoWayPartitionComp V ∪ V ⊆ L.validDrive := by
  intro u hu
  rcases Finset.mem_union.mp hu with hc | hv
  · exact (mem_twoWayPartitionComp.mp hc).1
  · exact hV hv

/-- No edge in `L.driveDigraph` connects `V_{pq}` to `V'_{pq}` (or conversely). -/
lemma no_adj_between_twoWayPartitions {L : GridLot μ ν} {V : Finset (Fin μ × Fin ν)}
    {a b : Fin μ × Fin ν} (ha : a ∈ L.twoWayPartitionSide V)
    (hb : b ∈ L.twoWayPartitionComp V) :
    ¬ L.driveDigraph.Adj a b ∧ ¬ L.driveDigraph.Adj b a := by
  obtain ⟨_, hno, hp⟩ := mem_twoWayPartitionSide.mp ha
  obtain ⟨hbD, hb_not_side, hb_not_V⟩ := mem_twoWayPartitionComp.mp hb
  have ha_not_V : a ∉ V := notMem_of_mem_twoWayPartitionSide ha
  have h1 : ¬ L.driveDigraph.Adj a b := by
    intro hadj
    exact hb_not_side (mem_twoWayPartitionSide.mpr
      ⟨hbD, hno, Relation.ReflTransGen.tail hp ⟨ha_not_V, hb_not_V, hadj⟩⟩)
  have h2 : ¬ L.driveDigraph.Adj b a := fun hadj ↦ h1 (L.isSymmetric_driveDigraph hadj)
  exact ⟨h1, h2⟩

/-- Reversal of a walk avoiding `V` in `L.driveDigraph`. -/
private lemma reflTransGen_avoiding_symm {L : GridLot μ ν} {V : Finset (Fin μ × Fin ν)}
    {a b : Fin μ × Fin ν}
    (hp : ReflTransGen (fun x y ↦ x ∉ V ∧ y ∉ V ∧ L.driveDigraph.Adj x y) a b) :
    ReflTransGen (fun x y ↦ x ∉ V ∧ y ∉ V ∧ L.driveDigraph.Adj x y) b a := by
  induction hp with
  | refl => exact ReflTransGen.refl
  | tail _ hab ih =>
    exact ReflTransGen.head ⟨hab.2.1, hab.1, L.isSymmetric_driveDigraph hab.2.2⟩ ih

/-- Monotonicity of a walk avoiding a separator under shrinking the separator. -/
private lemma reflTransGen_avoiding_mono {L : GridLot μ ν} {W V : Finset (Fin μ × Fin ν)}
    (hWV : W ⊆ V) {a b : Fin μ × Fin ν}
    (hp : ReflTransGen (fun x y ↦ x ∉ V ∧ y ∉ V ∧ L.driveDigraph.Adj x y) a b) :
    ReflTransGen (fun x y ↦ x ∉ W ∧ y ∉ W ∧ L.driveDigraph.Adj x y) a b := by
  induction hp with
  | refl => exact ReflTransGen.refl
  | tail _ hab ih =>
    exact ReflTransGen.tail ih ⟨fun h ↦ hab.1 (hWV h), fun h ↦ hab.2.1 (hWV h), hab.2.2⟩

/-- Reversal of an active walk in `L.activeDriveDigraph vars`. -/
private lemma reflTransGen_activeDrive_symm {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {a b : Fin μ × Fin ν} (hp : ReflTransGen (L.activeDriveDigraph vars).Adj a b) :
    ReflTransGen (L.activeDriveDigraph vars).Adj b a := by
  induction hp with
  | refl => exact ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨ha_act, hb_act, hdig⟩ := activeDriveDigraph_adj.mp hab
    exact ReflTransGen.head
      (activeDriveDigraph_adj.mpr ⟨hb_act, ha_act, L.isSymmetric_driveDigraph hdig⟩) ih

/-- Connectivity vertex-cut constraints `(29)` (`eq:cutconstraints`): for every vertex separator
`V ∈ 𝒱_{pq}` and every `u ∈ V'_{pq}`, `y_{u} ≤ ∑_{v ∈ V} y_{v}`. -/
def TwoWayVertexCut (vars : LayoutAssignment μ ν) : Prop :=
  ∀ V : Finset (Fin μ × Fin ν), L.IsTwoWayVertexSep V →
    ∀ u ∈ L.twoWayPartitionComp V, vars.y u ≤ ∑ v ∈ V, vars.y v

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.TwoWayVertexCut`. -/
lemma twoWayVertexCut_def (vars : LayoutAssignment μ ν) :
    L.TwoWayVertexCut vars ↔
      ∀ V : Finset (Fin μ × Fin ν), L.IsTwoWayVertexSep V →
        ∀ u ∈ L.twoWayPartitionComp V, vars.y u ≤ ∑ v ∈ V, vars.y v := Iff.rfl

/-- Exact equivalence between vertex-cut connectivity `(29)` and active entrance reachability on
binary layouts fixing `(p, q)` active. -/
theorem twoWayVertexCut_iff_entranceConnected {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    (hent : L.entrance ∈ L.validDrive) (hb : L.BinaryLayout vars)
    (hfix : L.FixedTwoWayDrive vars) :
    L.TwoWayVertexCut vars ↔ L.EntranceConnected vars := by
  have hy_ent : vars.y L.entrance = 1 :=
    (L.fixedTwoWayDrive_def vars).mp hfix L.entrance
      (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hbin := ((L.binaryLayout_def vars).mp hb).2.2
  have hnn := ((L.nonnegLayout_def vars).mp hb.nonneg).2.2
  rw [L.entranceConnected_def]
  constructor
  · intro hcut u hu
    by_contra hnot
    let V : Finset (Fin μ × Fin ν) := L.validDrive \ L.activeDriveSet vars
    have hV_sep : L.IsTwoWayVertexSep V := by
      refine ⟨Finset.sdiff_subset, ?_⟩
      intro hv
      exact (Finset.mem_sdiff.mp hv).2 (mem_activeDriveSet.mpr ⟨hent, hy_ent⟩)
    have huD : u ∈ L.validDrive := (mem_activeDriveSet.mp hu).1
    have hu_not_V : u ∉ V := fun hv ↦ (Finset.mem_sdiff.mp hv).2 hu
    have hu_not_side : u ∉ L.twoWayPartitionSide V := by
      intro hside
      obtain ⟨_, _, hp⟩ := mem_twoWayPartitionSide.mp hside
      have hreach_act : ReflTransGen (L.activeDriveDigraph vars).Adj L.entrance u := by
        have lift : ∀ {x},
            ReflTransGen (fun a b ↦ a ∉ V ∧ b ∉ V ∧ L.driveDigraph.Adj a b) L.entrance x →
            ReflTransGen (L.activeDriveDigraph vars).Adj L.entrance x := by
          intro x hx
          induction hx with
          | refl => exact ReflTransGen.refl
          | @tail a b _ hab ih =>
            have ha_act : a ∈ L.activeDriveSet vars := by
              by_contra ha_not
              exact hab.1 (Finset.mem_sdiff.mpr ⟨(driveDigraph_adj.mp hab.2.2).1, ha_not⟩)
            have hb_act : b ∈ L.activeDriveSet vars := by
              by_contra hb_not
              exact hab.2.1 (Finset.mem_sdiff.mpr ⟨(driveDigraph_adj.mp hab.2.2).2.1, hb_not⟩)
            exact ReflTransGen.tail ih (activeDriveDigraph_adj.mpr ⟨ha_act, hb_act, hab.2.2⟩)
        exact lift hp
      exact hnot (reflTransGen_activeDrive_symm hreach_act)
    have hu_comp : u ∈ L.twoWayPartitionComp V :=
      mem_twoWayPartitionComp.mpr ⟨huD, hu_not_side, hu_not_V⟩
    have hle := hcut V hV_sep u hu_comp
    have hsum0 : ∑ v ∈ V, vars.y v = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      obtain ⟨hvD, hv_not⟩ := Finset.mem_sdiff.mp hv
      rcases hbin v hvD with h0 | h1
      · exact h0
      · exact absurd (mem_activeDriveSet.mpr ⟨hvD, h1⟩) hv_not
    have hu1 : vars.y u = 1 := (mem_activeDriveSet.mp hu).2
    linarith
  · intro hconn V hV u hu
    obtain ⟨huD, hu_not_side, _⟩ := mem_twoWayPartitionComp.mp hu
    by_cases hex : ∃ v ∈ V, vars.y v = 1
    · obtain ⟨v, hvV, hv1⟩ := hex
      have hle_sum : vars.y v ≤ ∑ w ∈ V, vars.y w := by
        refine Finset.single_le_sum (fun w hw ↦ ?_) hvV
        exact hnn w (hV.1 hw)
      have hu_le : vars.y u ≤ 1 := by
        rcases hbin u huD with h0 | h1 <;> linarith
      linarith
    · push Not at hex
      have hv0 : ∀ v ∈ V, vars.y v = 0 := by
        intro v hv
        rcases hbin v (hV.1 hv) with h0 | h1
        · exact h0
        · exact absurd h1 (hex v hv)
      have hsum0 : ∑ v ∈ V, vars.y v = 0 := Finset.sum_eq_zero hv0
      have hu0 : vars.y u = 0 := by
        rcases hbin u huD with h0 | h1
        · exact h0
        · exfalso
          have hrev := reflTransGen_activeDrive_symm (hconn u (mem_activeDriveSet.mpr ⟨huD, h1⟩))
          have havoid : ∀ {x}, ReflTransGen (L.activeDriveDigraph vars).Adj L.entrance x →
              ReflTransGen (fun a b ↦ a ∉ V ∧ b ∉ V ∧ L.driveDigraph.Adj a b) L.entrance x := by
            intro x hx
            induction hx with
            | refl => exact ReflTransGen.refl
            | @tail a b _ hab ih =>
              obtain ⟨ha_act, hb_act, hdig⟩ := activeDriveDigraph_adj.mp hab
              have ha_not : a ∉ V := fun haV ↦ by
                have := (mem_activeDriveSet.mp ha_act).2
                linarith [hv0 a haV]
              have hb_not : b ∉ V := fun hbV ↦ by
                have := (mem_activeDriveSet.mp hb_act).2
                linarith [hv0 b hbV]
              exact ReflTransGen.tail ih ⟨ha_not, hb_not, hdig⟩
          exact hu_not_side (mem_twoWayPartitionSide.mpr ⟨huD, hV.2, havoid hrev⟩)
      linarith

/-- Literal two-way branch-and-cut feasibility `(3)–(5), (11)–(14), (29)` (omitting `(1)`). -/
def TwoWayBranchCutFeasibleLit (vars : LayoutAssignment μ ν) : Prop :=
  L.SinglePurposeDisagg vars ∧ L.Accessible vars ∧ L.FixedTwoWayDrive vars ∧
    L.BinaryLayout vars ∧ L.TwoWayVertexCut vars

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.TwoWayBranchCutFeasibleLit`. -/
lemma twoWayBranchCutFeasibleLit_def (vars : LayoutAssignment μ ν) :
    L.TwoWayBranchCutFeasibleLit vars ↔
      L.SinglePurposeDisagg vars ∧ L.Accessible vars ∧ L.FixedTwoWayDrive vars ∧
        L.BinaryLayout vars ∧ L.TwoWayVertexCut vars := Iff.rfl

/-- Repaired two-way branch-and-cut feasibility `(1), (3)–(5), (11)–(14), (29)`. -/
def TwoWayBranchCutFeasible (vars : LayoutAssignment μ ν) : Prop :=
  L.SinglePurpose vars ∧ L.Accessible vars ∧ L.FixedTwoWayDrive vars ∧
    L.BinaryLayout vars ∧ L.TwoWayVertexCut vars

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.TwoWayBranchCutFeasible`. -/
lemma twoWayBranchCutFeasible_def (vars : LayoutAssignment μ ν) :
    L.TwoWayBranchCutFeasible vars ↔
      L.SinglePurpose vars ∧ L.Accessible vars ∧ L.FixedTwoWayDrive vars ∧
        L.BinaryLayout vars ∧ L.TwoWayVertexCut vars := Iff.rfl

/-- Exact equivalence between flow-based two-way MIP feasibility `(1), (3)–(9), (11)–(15)` and
flow-free vertex-cut branch-and-cut feasibility `(1), (3)–(5), (11)–(14), (29)`. -/
theorem twoWayBranchCutFeasible_iff_exists_flow {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {M : ℝ} (hent : L.entrance ∈ L.validDrive) (hM : L.defaultBigM ≤ M) :
    (∃ f : FlowAssignment μ ν, L.TwoWayMIPFeasible vars f M) ↔
      L.TwoWayBranchCutFeasible vars := by
  constructor
  · rintro ⟨f, hmip⟩
    obtain ⟨hsp, hacc, hconn, hfix, hb⟩ := (L.twoWayMIPFeasible_def vars f M).mp hmip
    exact ⟨hsp, hacc, hfix, hb,
      (twoWayVertexCut_iff_entranceConnected hent hb hfix).mpr
        (twoWayConnectivity_implies_entranceConnected hb hconn)⟩
  · rintro ⟨hsp, hacc, hfix, hb, hcut⟩
    obtain ⟨f, hconn⟩ := (twoWayConnectivity_exists_iff_entranceConnected hent hb hfix hM).mpr
      ((twoWayVertexCut_iff_entranceConnected hent hb hfix).mp hcut)
    exact ⟨f, (L.twoWayMIPFeasible_def vars f M).mpr ⟨hsp, hacc, hconn, hfix, hb⟩⟩

/-- Literal version of `twoWayBranchCutFeasible_iff_exists_flow` for `(3)–(5), (11)–(14), (29)`.
-/
theorem twoWayBranchCutFeasibleLit_iff_exists_flow {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {M : ℝ} (hent : L.entrance ∈ L.validDrive)
    (hM : L.defaultBigM ≤ M) :
    (∃ f : FlowAssignment μ ν, L.TwoWayMIPFeasibleLit vars f M) ↔
      L.TwoWayBranchCutFeasibleLit vars := by
  constructor
  · rintro ⟨f, hmip⟩
    obtain ⟨hsp, hacc, hconn, hfix, hb⟩ := (L.twoWayMIPFeasibleLit_def vars f M).mp hmip
    exact ⟨hsp, hacc, hfix, hb,
      (twoWayVertexCut_iff_entranceConnected hent hb hfix).mpr
        (twoWayConnectivity_implies_entranceConnected hb hconn)⟩
  · rintro ⟨hsp, hacc, hfix, hb, hcut⟩
    obtain ⟨f, hconn⟩ := (twoWayConnectivity_exists_iff_entranceConnected hent hb hfix hM).mpr
      ((twoWayVertexCut_iff_entranceConnected hent hb hfix).mp hcut)
    exact ⟨f, (L.twoWayMIPFeasibleLit_def vars f M).mpr ⟨hsp, hacc, hconn, hfix, hb⟩⟩

end VertexCuts

/-! ### 2. Strengthened vertex cut sets and valid inequalities `(31)` -/

section StrongCuts

variable {μ ν : ℕ} (L : GridLot μ ν)

/-- Strengthened `0°` parking index set `𝒫⁰_{c}(S)`: anchors in `𝒫⁰_{c}` whose driving
neighbors all belong to `S`. -/
@[expose] def invPark0Cut (c : Fin μ × Fin ν) (S : Finset (Fin μ × Fin ν)) :
    Finset (Fin μ × Fin ν) :=
  (L.invPark0 c).filter fun k ↦ L.park0Neighbors k ⊆ S

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.invPark0Cut`. -/
lemma invPark0Cut_def (c : Fin μ × Fin ν) (S : Finset (Fin μ × Fin ν)) :
    L.invPark0Cut c S = (L.invPark0 c).filter fun k ↦ L.park0Neighbors k ⊆ S := rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.invPark0Cut`. -/
@[simp] lemma mem_invPark0Cut {L : GridLot μ ν} {c k : Fin μ × Fin ν}
    {S : Finset (Fin μ × Fin ν)} :
    k ∈ L.invPark0Cut c S ↔ k ∈ L.invPark0 c ∧ L.park0Neighbors k ⊆ S := by
  simp [invPark0Cut_def]

/-- Strengthened `90°` parking index set `𝒫⁹⁰_{c}(S)`: anchors in `𝒫⁹⁰_{c}` whose driving
neighbors all belong to `S`. -/
@[expose] def invPark90Cut (c : Fin μ × Fin ν) (S : Finset (Fin μ × Fin ν)) :
    Finset (Fin μ × Fin ν) :=
  (L.invPark90 c).filter fun k ↦ L.park90Neighbors k ⊆ S

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.invPark90Cut`. -/
lemma invPark90Cut_def (c : Fin μ × Fin ν) (S : Finset (Fin μ × Fin ν)) :
    L.invPark90Cut c S = (L.invPark90 c).filter fun k ↦ L.park90Neighbors k ⊆ S := rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.invPark90Cut`. -/
@[simp] lemma mem_invPark90Cut {L : GridLot μ ν} {c k : Fin μ × Fin ν}
    {S : Finset (Fin μ × Fin ν)} :
    k ∈ L.invPark90Cut c S ↔ k ∈ L.invPark90 c ∧ L.park90Neighbors k ⊆ S := by
  simp [invPark90Cut_def]

/-- Strengthened driving index set `𝒟_{c}(S) = 𝒟_{c} ∩ S`. -/
@[expose] def invDriveCut (c : Fin μ × Fin ν) (S : Finset (Fin μ × Fin ν)) :
    Finset (Fin μ × Fin ν) :=
  L.invDrive c ∩ S

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.invDriveCut`. -/
lemma invDriveCut_def (c : Fin μ × Fin ν) (S : Finset (Fin μ × Fin ν)) :
    L.invDriveCut c S = L.invDrive c ∩ S := rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.invDriveCut`. -/
@[simp] lemma mem_invDriveCut {L : GridLot μ ν} {c m : Fin μ × Fin ν}
    {S : Finset (Fin μ × Fin ν)} :
    m ∈ L.invDriveCut c S ↔ m ∈ L.invDrive c ∧ m ∈ S := by
  simp [invDriveCut_def]

/-- Strengthened connectivity cut inequality `(31)` (`eq:strongcutconstraints`) for a given
separator `V`, target cell `i ∈ V'_{pq}`, and covering driving anchor `m ∈ 𝒟_{i}(V'_{pq})`. -/
noncomputable def StrongVertexCut (vars : LayoutAssignment μ ν) (V : Finset (Fin μ × Fin ν))
    (i m : Fin μ × Fin ν) : Prop :=
  vars.y m + (∑ k ∈ L.invPark0Cut i (L.twoWayPartitionComp V ∪ V), vars.x0 k) +
      (∑ k ∈ L.invPark90Cut i (L.twoWayPartitionComp V ∪ V), vars.x90 k) ≤
    ∑ k ∈ V, vars.y k

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.StrongVertexCut`. -/
lemma strongVertexCut_def (vars : LayoutAssignment μ ν) (V : Finset (Fin μ × Fin ν))
    (i m : Fin μ × Fin ν) :
    L.StrongVertexCut vars V i m ↔
      vars.y m + (∑ k ∈ L.invPark0Cut i (L.twoWayPartitionComp V ∪ V), vars.x0 k) +
          (∑ k ∈ L.invPark90Cut i (L.twoWayPartitionComp V ∪ V), vars.x90 k) ≤
        ∑ k ∈ V, vars.y k := Iff.rfl

/-- Auxiliary lemma for proving `(31)`: handles both `(p, q) ∉ V` (via `TwoWayVertexCut`) and
`(p, q) ∈ V` (via `y_{pq} = 1`). -/
private theorem strongVertexCut_aux {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {V : Finset (Fin μ × Fin ν)} (hw : 0 < L.driveWidth)
    (hsp : L.SinglePurposeDisagg vars) (hacc : L.Accessible vars) (hb : L.BinaryLayout vars)
    (hV : V ⊆ L.validDrive) (hentV : L.entrance ∈ V → vars.y L.entrance = 1)
    (hcut : L.IsTwoWayVertexSep V → ∀ u ∈ L.twoWayPartitionComp V, vars.y u ≤ ∑ v ∈ V, vars.y v)
    {i m : Fin μ × Fin ν} (hi : i ∈ L.twoWayPartitionComp V)
    (hm : m ∈ L.invDriveCut i (L.twoWayPartitionComp V)) :
    L.StrongVertexCut vars V i m := by
  rw [strongVertexCut_def]
  have hnn := (L.nonnegLayout_def vars).mp hb.nonneg
  have hbin := ((L.binaryLayout_def vars).mp hb).2.2
  have hacc' := (L.accessible_def vars).mp hacc
  have hiD : i ∈ L.validDrive := (mem_twoWayPartitionComp.mp hi).1
  have hi_unblocked : i ∈ Finset.univ \ L.blocked := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, notMem_blocked_of_mem_invDrive (mem_invDrive.mpr
      ⟨hiD, by rw [driveCells_def]; exact self_mem_rectCells hw hw⟩)⟩
  have hm_inv : m ∈ L.invDrive i := (mem_invDriveCut.mp hm).1
  have hsp_i : vars.y m + (∑ k ∈ L.invPark0 i, vars.x0 k) + ∑ k ∈ L.invPark90 i, vars.x90 k ≤ 1 :=
    (L.singlePurposeDisagg_def vars).mp hsp i hi_unblocked m hm_inv
  have h0_le : ∑ k ∈ L.invPark0Cut i (L.twoWayPartitionComp V ∪ V), vars.x0 k ≤
      ∑ k ∈ L.invPark0 i, vars.x0 k := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k hk _ ↦ ?_
    exact hnn.1 k (mem_invPark0.mp hk).1
  have h90_le : ∑ k ∈ L.invPark90Cut i (L.twoWayPartitionComp V ∪ V), vars.x90 k ≤
      ∑ k ∈ L.invPark90 i, vars.x90 k := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k hk _ ↦ ?_
    exact hnn.2.1 k (mem_invPark90.mp hk).1
  have hlhs_le1 : vars.y m + (∑ k ∈ L.invPark0Cut i (L.twoWayPartitionComp V ∪ V), vars.x0 k) +
      (∑ k ∈ L.invPark90Cut i (L.twoWayPartitionComp V ∪ V), vars.x90 k) ≤ 1 := by
    linarith
  by_cases hex : ∃ v ∈ V, vars.y v = 1
  · obtain ⟨v, hvV, hv1⟩ := hex
    have hle_sum : vars.y v ≤ ∑ k ∈ V, vars.y k :=
      Finset.single_le_sum (fun w hw' ↦ hnn.2.2 w (hV hw')) hvV
    linarith
  · by_cases hsep : L.entrance ∈ V
    · exact absurd (hentV hsep) (by push Not at hex; exact hex L.entrance hsep)
    · have hsep' : L.IsTwoWayVertexSep V := ⟨hV, hsep⟩
      have hv0 : ∀ v ∈ V, vars.y v = 0 := by
        intro v hv
        rcases hbin v (hV hv) with h0 | h1
        · exact h0
        · push Not at hex; exact absurd h1 (hex v hv)
      have hsum0 : ∑ k ∈ V, vars.y k = 0 := Finset.sum_eq_zero hv0
      have hcomp0 : ∀ u ∈ L.twoWayPartitionComp V, vars.y u = 0 := by
        intro u hu
        have hle := hcut hsep' u hu
        have hge : 0 ≤ vars.y u := hnn.2.2 u (mem_twoWayPartitionComp.mp hu).1
        linarith
      have hunion0 : ∀ u ∈ L.twoWayPartitionComp V ∪ V, vars.y u = 0 := by
        intro u hu
        rcases Finset.mem_union.mp hu with hc | hv
        · exact hcomp0 u hc
        · exact hv0 u hv
      have hm0 : vars.y m = 0 := hcomp0 m (mem_invDriveCut.mp hm).2
      have hx0 : ∑ k ∈ L.invPark0Cut i (L.twoWayPartitionComp V ∪ V), vars.x0 k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        obtain ⟨hk_inv, hsub⟩ := mem_invPark0Cut.mp hk
        have hkP : k ∈ L.validPark0 := (mem_invPark0.mp hk_inv).1
        have hk_le : vars.x0 k ≤ ∑ b ∈ L.park0Neighbors k, vars.y b :=
          (L.accessiblePark0_def vars).mp hacc'.1 k hkP
        have hk_sum : ∑ b ∈ L.park0Neighbors k, vars.y b = 0 :=
          Finset.sum_eq_zero fun b hb' ↦ hunion0 b (hsub hb')
        have hk_nn : 0 ≤ vars.x0 k := hnn.1 k hkP
        linarith
      have hx90 : ∑ k ∈ L.invPark90Cut i (L.twoWayPartitionComp V ∪ V), vars.x90 k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        obtain ⟨hk_inv, hsub⟩ := mem_invPark90Cut.mp hk
        have hkP : k ∈ L.validPark90 := (mem_invPark90.mp hk_inv).1
        have hk_le : vars.x90 k ≤ ∑ b ∈ L.park90Neighbors k, vars.y b :=
          (L.accessiblePark90_def vars).mp hacc'.2 k hkP
        have hk_sum : ∑ b ∈ L.park90Neighbors k, vars.y b = 0 :=
          Finset.sum_eq_zero fun b hb' ↦ hunion0 b (hsub hb')
        have hk_nn : 0 ≤ vars.x90 k := hnn.2.1 k hkP
        linarith
      linarith

/-- Validity of the strengthened vertex-cut inequality `(31)` (`eq:strongcutconstraints`) for every
vertex separator `V ∈ 𝒱_{pq}`, every `i ∈ V'_{pq}`, and every `m ∈ 𝒟_{i}(V'_{pq})`. -/
theorem strongVertexCut_valid {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    (hw : 0 < L.driveWidth) (hsp : L.SinglePurposeDisagg vars) (hacc : L.Accessible vars)
    (hb : L.BinaryLayout vars) (hcut : L.TwoWayVertexCut vars)
    {V : Finset (Fin μ × Fin ν)} (hV : L.IsTwoWayVertexSep V)
    {i m : Fin μ × Fin ν} (hi : i ∈ L.twoWayPartitionComp V)
    (hm : m ∈ L.invDriveCut i (L.twoWayPartitionComp V)) :
    L.StrongVertexCut vars V i m :=
  strongVertexCut_aux hw hsp hacc hb hV.1 (fun h ↦ absurd h hV.2) (fun h ↦ hcut V h) hi hm

end StrongCuts

/-! ### 3. Shrunk essential vertex separators (`main_v3.tex:820, 825, 882, 891, 922`) -/

section EssentialSeparators

variable {μ ν : ℕ} (L : GridLot μ ν)

/-- Monotonicity of the entrance partition `V_{pq}` under shrinking the vertex separator. -/
lemma twoWayPartitionSide_mono {L : GridLot μ ν} {W V : Finset (Fin μ × Fin ν)} (hWV : W ⊆ V) :
    L.twoWayPartitionSide V ⊆ L.twoWayPartitionSide W := by
  intro u hu
  obtain ⟨huD, hent, hp⟩ := mem_twoWayPartitionSide.mp hu
  exact mem_twoWayPartitionSide.mpr
    ⟨huD, fun hW ↦ hent (hWV hW), reflTransGen_avoiding_mono hWV hp⟩

/-- Identity `V'_{pq} ∪ V = D \ V_{pq}` for any vertex subset `V ⊆ D`. -/
lemma twoWayPartitionComp_union_eq {L : GridLot μ ν} {V : Finset (Fin μ × Fin ν)}
    (hV : V ⊆ L.validDrive) :
    L.twoWayPartitionComp V ∪ V = L.validDrive \ L.twoWayPartitionSide V := by
  ext u
  simp only [Finset.mem_union, mem_twoWayPartitionComp, Finset.mem_sdiff]
  constructor
  · rintro (⟨huD, huS, _⟩ | huV)
    · exact ⟨huD, huS⟩
    · refine ⟨hV huV, fun huS ↦ notMem_of_mem_twoWayPartitionSide huS huV⟩
  · rintro ⟨huD, huS⟩
    by_cases huV : u ∈ V
    · exact Or.inr huV
    · exact Or.inl ⟨huD, huS, huV⟩

/-- Union of connected components of `G \ V` meeting `K`: all valid driving anchors in `D \ V`
reachable from some vertex of `K \ V` in `G \ V`. -/
noncomputable def twoWayTargetComp (V K : Finset (Fin μ × Fin ν)) :
    Finset (Fin μ × Fin ν) := by
  classical
  exact L.validDrive.filter fun w ↦
    ∃ k ∈ K, k ∉ V ∧ w ∉ V ∧
      ReflTransGen (fun a b ↦ a ∉ V ∧ b ∉ V ∧ L.driveDigraph.Adj a b) k w

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.twoWayTargetComp`. -/
lemma twoWayTargetComp_def (V K : Finset (Fin μ × Fin ν)) :
    L.twoWayTargetComp V K =
      by
        classical
        exact L.validDrive.filter fun w ↦
          ∃ k ∈ K, k ∉ V ∧ w ∉ V ∧
            ReflTransGen (fun a b ↦ a ∉ V ∧ b ∉ V ∧ L.driveDigraph.Adj a b) k w := by
  rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.twoWayTargetComp`. -/
@[simp] lemma mem_twoWayTargetComp {L : GridLot μ ν} {V K : Finset (Fin μ × Fin ν)}
    {w : Fin μ × Fin ν} :
    w ∈ L.twoWayTargetComp V K ↔
      w ∈ L.validDrive ∧
        ∃ k ∈ K, k ∉ V ∧ w ∉ V ∧
          ReflTransGen (fun a b ↦ a ∉ V ∧ b ∉ V ∧ L.driveDigraph.Adj a b) k w := by
  classical
  simp [twoWayTargetComp]

/-- Any target set `K ⊆ V'_{pq}` is contained in `L.twoWayTargetComp V K`. -/
lemma subset_twoWayTargetComp {L : GridLot μ ν} {V K : Finset (Fin μ × Fin ν)}
    (hK : K ⊆ L.twoWayPartitionComp V) :
    K ⊆ L.twoWayTargetComp V K := by
  intro k hk
  obtain ⟨hkD, _, hkV⟩ := mem_twoWayPartitionComp.mp (hK hk)
  exact mem_twoWayTargetComp.mpr ⟨hkD, k, hk, hkV, hkV, ReflTransGen.refl⟩

/-- Every vertex in `L.twoWayTargetComp V K` stays in `V'_{pq}` whenever `K ⊆ V'_{pq}`. -/
lemma twoWayTargetComp_subset_twoWayPartitionComp {L : GridLot μ ν}
    {V K : Finset (Fin μ × Fin ν)} (hK : K ⊆ L.twoWayPartitionComp V) :
    L.twoWayTargetComp V K ⊆ L.twoWayPartitionComp V := by
  intro w hw
  obtain ⟨hwD, k, hk, hkV, hwV, hp⟩ := mem_twoWayTargetComp.mp hw
  refine mem_twoWayPartitionComp.mpr ⟨hwD, fun hw_side ↦ ?_, hwV⟩
  obtain ⟨_, hent, hq⟩ := mem_twoWayPartitionSide.mp hw_side
  have hk_not_side : k ∉ L.twoWayPartitionSide V := (mem_twoWayPartitionComp.mp (hK hk)).2.1
  have hkD : k ∈ L.validDrive := (mem_twoWayPartitionComp.mp (hK hk)).1
  exact hk_not_side
    (mem_twoWayPartitionSide.mpr ⟨hkD, hent, hq.trans (reflTransGen_avoiding_symm hp)⟩)

/-- Shrinking the separator enlarges `twoWayTargetComp`. -/
lemma twoWayTargetComp_mono {L : GridLot μ ν} {W V K : Finset (Fin μ × Fin ν)} (hWV : W ⊆ V) :
    L.twoWayTargetComp V K ⊆ L.twoWayTargetComp W K := by
  intro w hw
  obtain ⟨hwD, k, hk, hkV, hwV, hp⟩ := mem_twoWayTargetComp.mp hw
  exact mem_twoWayTargetComp.mpr
    ⟨hwD, k, hk, fun h ↦ hkV (hWV h), fun h ↦ hwV (hWV h), reflTransGen_avoiding_mono hWV hp⟩

/-- Intermediate boundary of `V` adjacent to the `G \ V`-component(s) `L.twoWayTargetComp V K`. -/
noncomputable def twoWayTargetBoundary (V K : Finset (Fin μ × Fin ν)) :
    Finset (Fin μ × Fin ν) := by
  classical
  exact V.filter fun v ↦ ∃ b ∈ L.twoWayTargetComp V K, L.driveDigraph.Adj v b

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.twoWayTargetBoundary`. -/
lemma twoWayTargetBoundary_def (V K : Finset (Fin μ × Fin ν)) :
    L.twoWayTargetBoundary V K =
      by
        classical
        exact V.filter fun v ↦ ∃ b ∈ L.twoWayTargetComp V K, L.driveDigraph.Adj v b := by
  rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.twoWayTargetBoundary`. -/
@[simp] lemma mem_twoWayTargetBoundary {L : GridLot μ ν} {V K : Finset (Fin μ × Fin ν)}
    {v : Fin μ × Fin ν} :
    v ∈ L.twoWayTargetBoundary V K ↔
      v ∈ V ∧ ∃ b ∈ L.twoWayTargetComp V K, L.driveDigraph.Adj v b := by
  classical
  simp [twoWayTargetBoundary]

/-- `L.twoWayTargetBoundary V K` is a subset of `V`. -/
lemma twoWayTargetBoundary_subset (V K : Finset (Fin μ × Fin ν)) :
    L.twoWayTargetBoundary V K ⊆ V :=
  Finset.filter_subset _ _

/-- Shrunk essential vertex separator `V* ⊆ V` separating `(p, q)` from `K` (`main_v3.tex:820,
825, 882, 891, 922`): first restricts `V` to `V₁ = L.twoWayTargetBoundary V K` (vertices adjacent to
the `G \ V`-component(s) of `K`), then retains only vertices of `V₁` adjacent to the entrance
component `L.twoWayPartitionSide V₁` in `G \ V₁`. -/
noncomputable def essentialTwoWaySep (V K : Finset (Fin μ × Fin ν)) :
    Finset (Fin μ × Fin ν) := by
  classical
  exact (L.twoWayTargetBoundary V K).filter fun v ↦
    ∃ a ∈ L.twoWayPartitionSide (L.twoWayTargetBoundary V K), L.driveDigraph.Adj a v

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.essentialTwoWaySep`. -/
lemma essentialTwoWaySep_def (V K : Finset (Fin μ × Fin ν)) :
    L.essentialTwoWaySep V K =
      by
        classical
        exact (L.twoWayTargetBoundary V K).filter fun v ↦
          ∃ a ∈ L.twoWayPartitionSide (L.twoWayTargetBoundary V K), L.driveDigraph.Adj a v := by
  rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.essentialTwoWaySep`. -/
lemma mem_essentialTwoWaySep {L : GridLot μ ν} {V K : Finset (Fin μ × Fin ν)}
    {v : Fin μ × Fin ν} :
    v ∈ L.essentialTwoWaySep V K ↔
      v ∈ V ∧ (∃ b ∈ L.twoWayTargetComp V K, L.driveDigraph.Adj v b) ∧
        ∃ a ∈ L.twoWayPartitionSide (L.twoWayTargetBoundary V K), L.driveDigraph.Adj a v := by
  classical
  rw [essentialTwoWaySep_def, Finset.mem_filter, mem_twoWayTargetBoundary, and_assoc]

/-- The shrunk essential separator is a subset of `V`. -/
lemma essentialTwoWaySep_subset (V K : Finset (Fin μ × Fin ν)) :
    L.essentialTwoWaySep V K ⊆ V :=
  fun _ hv ↦ (mem_essentialTwoWaySep.mp hv).1

/-- Cardinality shrinkage `#(L.essentialTwoWaySep V K) ≤ #V`. -/
lemma essentialTwoWaySep_card_le (V K : Finset (Fin μ × Fin ν)) :
    #(L.essentialTwoWaySep V K) ≤ #V :=
  Finset.card_le_card (L.essentialTwoWaySep_subset V K)

/-- `L.essentialTwoWaySep V K` preserves admissibility `IsTwoWayVertexSep`. -/
lemma essentialTwoWaySep_isTwoWayVertexSep {L : GridLot μ ν} {V : Finset (Fin μ × Fin ν)}
    (K : Finset (Fin μ × Fin ν)) (hV : L.IsTwoWayVertexSep V) :
    L.IsTwoWayVertexSep (L.essentialTwoWaySep V K) :=
  ⟨(L.essentialTwoWaySep_subset V K).trans hV.1,
    fun hmem ↦ hV.2 (L.essentialTwoWaySep_subset V K hmem)⟩

/-- Removing non-entrance-adjacent vertices from `V₁ = L.twoWayTargetBoundary V K` does not alter
the entrance component `V_{pq}`. -/
lemma twoWayPartitionSide_essentialTwoWaySep {L : GridLot μ ν} {V K : Finset (Fin μ × Fin ν)}
    (hentV : L.entrance ∉ V) :
    L.twoWayPartitionSide (L.essentialTwoWaySep V K) =
      L.twoWayPartitionSide (L.twoWayTargetBoundary V K) := by
  have hsub : L.essentialTwoWaySep V K ⊆ L.twoWayTargetBoundary V K := by
    classical
    rw [essentialTwoWaySep_def]
    exact Finset.filter_subset _ _
  apply Finset.Subset.antisymm _ (twoWayPartitionSide_mono hsub)
  intro u hu
  obtain ⟨huD, _, hp⟩ := mem_twoWayPartitionSide.mp hu
  have hent_not1 : L.entrance ∉ L.twoWayTargetBoundary V K :=
    fun h ↦ hentV (L.twoWayTargetBoundary_subset V K h)
  have hentD : L.entrance ∈ L.validDrive := by
    have aux : ∀ {x},
        ReflTransGen (fun a b ↦ a ∉ L.essentialTwoWaySep V K ∧
          b ∉ L.essentialTwoWaySep V K ∧ L.driveDigraph.Adj a b) L.entrance x →
        x ∈ L.validDrive → L.entrance ∈ L.validDrive := by
      intro x hx hxD
      induction hx with
      | refl => exact hxD
      | @tail a _ _ hab ih => exact ih (driveDigraph_adj.mp hab.2.2).1
    exact aux hp huD
  have lift : ∀ {x},
      ReflTransGen (fun a b ↦ a ∉ L.essentialTwoWaySep V K ∧
        b ∉ L.essentialTwoWaySep V K ∧ L.driveDigraph.Adj a b) L.entrance x →
      x ∈ L.twoWayPartitionSide (L.twoWayTargetBoundary V K) := by
    intro x hx
    induction hx with
    | refl => exact entrance_mem_twoWayPartitionSide hentD hent_not1
    | @tail a b _ hab ih =>
      have hbD : b ∈ L.validDrive := (driveDigraph_adj.mp hab.2.2).2.1
      have hb_not1 : b ∉ L.twoWayTargetBoundary V K := by
        intro hb1
        exact hab.2.1 (mem_essentialTwoWaySep.mpr
          ⟨(mem_twoWayTargetBoundary.mp hb1).1, (mem_twoWayTargetBoundary.mp hb1).2,
            a, ih, hab.2.2⟩)
      obtain ⟨_, _, hpa⟩ := mem_twoWayPartitionSide.mp ih
      have ha_not1 : a ∉ L.twoWayTargetBoundary V K := notMem_of_mem_twoWayPartitionSide ih
      exact mem_twoWayPartitionSide.mpr
        ⟨hbD, hent_not1, ReflTransGen.tail hpa ⟨ha_not1, hb_not1, hab.2.2⟩⟩
  exact lift hp

/-- Shrinking `V` can only enlarge (or preserve) the entrance partition `V_{pq}`. -/
lemma twoWayPartitionSide_subset_essentialTwoWaySep {L : GridLot μ ν}
    (V K : Finset (Fin μ × Fin ν)) :
    L.twoWayPartitionSide V ⊆ L.twoWayPartitionSide (L.essentialTwoWaySep V K) :=
  twoWayPartitionSide_mono (L.essentialTwoWaySep_subset V K)

/-- The entire `G \ V`-component `L.twoWayTargetComp V K` remains separated in
`L.twoWayPartitionComp (L.essentialTwoWaySep V K)`. -/
lemma twoWayTargetComp_subset_twoWayPartitionComp_essentialTwoWaySep {L : GridLot μ ν}
    {V K : Finset (Fin μ × Fin ν)} (hentV : L.entrance ∉ V)
    (hK : K ⊆ L.twoWayPartitionComp V) :
    L.twoWayTargetComp V K ⊆ L.twoWayPartitionComp (L.essentialTwoWaySep V K) := by
  intro w hw
  have hwD : w ∈ L.validDrive := (mem_twoWayTargetComp.mp hw).1
  have hw_notV : w ∉ V := (mem_twoWayTargetComp.mp hw).2.choose_spec.2.2.1
  have hw_not_ess : w ∉ L.essentialTwoWaySep V K :=
    fun h ↦ hw_notV (L.essentialTwoWaySep_subset V K h)
  refine mem_twoWayPartitionComp.mpr ⟨hwD, ?_, hw_not_ess⟩
  rw [twoWayPartitionSide_essentialTwoWaySep hentV]
  intro hw_side
  obtain ⟨_, _, hp⟩ := mem_twoWayPartitionSide.mp hw_side
  have hent_not_tc : L.entrance ∉ L.twoWayTargetComp V K := by
    intro hent_tc
    have hent_comp := twoWayTargetComp_subset_twoWayPartitionComp hK hent_tc
    exact (mem_twoWayPartitionComp.mp hent_comp).2.1
      (entrance_mem_twoWayPartitionSide (mem_twoWayPartitionComp.mp hent_comp).1 hentV)
  have avoid_tc : ∀ {x},
      ReflTransGen (fun a b ↦ a ∉ L.twoWayTargetBoundary V K ∧
        b ∉ L.twoWayTargetBoundary V K ∧ L.driveDigraph.Adj a b) L.entrance x →
      x ∉ L.twoWayTargetComp V K := by
    intro x hx
    induction hx with
    | refl => exact hent_not_tc
    | @tail a b _ hab ih =>
      intro hb_tc
      have ha_notV : a ∉ V := by
        intro haV
        exact hab.1 (mem_twoWayTargetBoundary.mpr ⟨haV, b, hb_tc, hab.2.2⟩)
      obtain ⟨_, k, hk, hkV, hbV, hkb⟩ := mem_twoWayTargetComp.mp hb_tc
      have haD : a ∈ L.validDrive := (driveDigraph_adj.mp hab.2.2).1
      exact ih (mem_twoWayTargetComp.mpr
        ⟨haD, k, hk, hkV, ha_notV,
          ReflTransGen.tail hkb ⟨hbV, ha_notV, L.isSymmetric_driveDigraph hab.2.2⟩⟩)
  exact avoid_tc hp hw

/-- Shrinking `V` to `L.essentialTwoWaySep V K` preserves separation `K ⊆ V'_{pq}`. -/
theorem essentialTwoWaySep_subset_twoWayPartitionComp {L : GridLot μ ν}
    {V K : Finset (Fin μ × Fin ν)} (hV : L.IsTwoWayVertexSep V)
    (hK : K ⊆ L.twoWayPartitionComp V) :
    K ⊆ L.twoWayPartitionComp (L.essentialTwoWaySep V K) :=
  (subset_twoWayTargetComp hK).trans
    (twoWayTargetComp_subset_twoWayPartitionComp_essentialTwoWaySep hV.2 hK)

/-- Every vertex in `L.essentialTwoWaySep V K` is adjacent to both the entrance component
`L.twoWayPartitionSide (L.essentialTwoWaySep V K)` and the `G \ V`-component
`L.twoWayTargetComp V K` of `K`. -/
theorem adj_of_mem_essentialTwoWaySep {L : GridLot μ ν} {V K : Finset (Fin μ × Fin ν)}
    (hV : L.IsTwoWayVertexSep V) {v : Fin μ × Fin ν} (hv : v ∈ L.essentialTwoWaySep V K) :
    (∃ a ∈ L.twoWayPartitionSide (L.essentialTwoWaySep V K), L.driveDigraph.Adj a v) ∧
      (∃ b ∈ L.twoWayTargetComp V K, L.driveDigraph.Adj v b) := by
  obtain ⟨_, hb, ha⟩ := mem_essentialTwoWaySep.mp hv
  rw [twoWayPartitionSide_essentialTwoWaySep hV.2]
  exact ⟨ha, hb⟩

/-- Every vertex in `L.essentialTwoWaySep V K` is adjacent to both
`L.twoWayPartitionSide (L.essentialTwoWaySep V K)` and
`L.twoWayPartitionComp (L.essentialTwoWaySep V K)`. -/
theorem adj_twoWayPartitionComp_of_mem_essentialTwoWaySep {L : GridLot μ ν}
    {V K : Finset (Fin μ × Fin ν)} (hV : L.IsTwoWayVertexSep V)
    (hK : K ⊆ L.twoWayPartitionComp V) {v : Fin μ × Fin ν}
    (hv : v ∈ L.essentialTwoWaySep V K) :
    (∃ a ∈ L.twoWayPartitionSide (L.essentialTwoWaySep V K), L.driveDigraph.Adj a v) ∧
      (∃ b ∈ L.twoWayPartitionComp (L.essentialTwoWaySep V K), L.driveDigraph.Adj v b) := by
  obtain ⟨ha, b, hb, hvb⟩ := adj_of_mem_essentialTwoWaySep hV hv
  exact ⟨ha, b, twoWayTargetComp_subset_twoWayPartitionComp_essentialTwoWaySep hV.2 hK hb, hvb⟩

/-- Deleting any vertex `v ∈ L.essentialTwoWaySep V K` reconnects `L.entrance` to some vertex of
`K` in `G \ (V* \ {v})`. -/
theorem mem_twoWayPartitionSide_erase_of_mem_essentialTwoWaySep {L : GridLot μ ν}
    {V K : Finset (Fin μ × Fin ν)} (hV : L.IsTwoWayVertexSep V)
    (hK : K ⊆ L.twoWayPartitionComp V) {v : Fin μ × Fin ν}
    (hv : v ∈ L.essentialTwoWaySep V K) :
    ∃ k ∈ K, k ∈ L.twoWayPartitionSide ((L.essentialTwoWaySep V K).erase v) := by
  obtain ⟨⟨a, ha, hav⟩, ⟨b, hb, hvb⟩⟩ := adj_of_mem_essentialTwoWaySep hV hv
  obtain ⟨_, hent_not, hpa⟩ := mem_twoWayPartitionSide.mp ha
  obtain ⟨_, k, hk, hkV, hbV, hkb⟩ := mem_twoWayTargetComp.mp hb
  have hkD : k ∈ L.validDrive := (mem_twoWayPartitionComp.mp (hK hk)).1
  have hsub : (L.essentialTwoWaySep V K).erase v ⊆ L.essentialTwoWaySep V K :=
    Finset.erase_subset _ _
  have hsubV : (L.essentialTwoWaySep V K).erase v ⊆ V :=
    hsub.trans (L.essentialTwoWaySep_subset V K)
  have hent_not' : L.entrance ∉ (L.essentialTwoWaySep V K).erase v := fun h ↦ hent_not (hsub h)
  have ha_not' : a ∉ (L.essentialTwoWaySep V K).erase v :=
    fun h ↦ notMem_of_mem_twoWayPartitionSide ha (hsub h)
  have hv_not' : v ∉ (L.essentialTwoWaySep V K).erase v := Finset.notMem_erase v _
  have hb_not' : b ∉ (L.essentialTwoWaySep V K).erase v := fun h ↦ hbV (hsubV h)
  have hpa' := reflTransGen_avoiding_mono hsub hpa
  have hbk' := reflTransGen_avoiding_mono hsubV (reflTransGen_avoiding_symm hkb)
  have hpk' := ((hpa'.tail ⟨ha_not', hv_not', hav⟩).tail ⟨hv_not', hb_not', hvb⟩).trans hbk'
  exact ⟨k, hk, mem_twoWayPartitionSide.mpr ⟨hkD, hent_not', hpk'⟩⟩

/-- Inclusion-minimality (tightness) of `L.essentialTwoWaySep V K`: no proper subset obtained by
deleting `v ∈ L.essentialTwoWaySep V K` keeps `K` inside `V'_{pq}`. -/
theorem not_subset_twoWayPartitionComp_erase_of_mem_essentialTwoWaySep {L : GridLot μ ν}
    {V K : Finset (Fin μ × Fin ν)} (hV : L.IsTwoWayVertexSep V)
    (hK : K ⊆ L.twoWayPartitionComp V) {v : Fin μ × Fin ν}
    (hv : v ∈ L.essentialTwoWaySep V K) :
    ¬ (K ⊆ L.twoWayPartitionComp ((L.essentialTwoWaySep V K).erase v)) := by
  intro hsub
  obtain ⟨k, hk, hk_side⟩ := mem_twoWayPartitionSide_erase_of_mem_essentialTwoWaySep hV hK hv
  exact (mem_twoWayPartitionComp.mp (hsub hk)).2.1 hk_side

/-- Strict shrinkage whenever `V` contains a vertex redundant for separating `K` from `(p, q)`. -/
theorem essentialTwoWaySep_ssubset_of_redundant {L : GridLot μ ν}
    {V K : Finset (Fin μ × Fin ν)} (hV : L.IsTwoWayVertexSep V)
    (hK : K ⊆ L.twoWayPartitionComp V)
    (hred : ∃ v ∈ V, K ⊆ L.twoWayPartitionComp (V.erase v)) :
    L.essentialTwoWaySep V K ⊂ V := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨L.essentialTwoWaySep_subset V K, fun heq ↦ ?_⟩
  obtain ⟨v, hvV, hkv⟩ := hred
  have hv_ess : v ∈ L.essentialTwoWaySep V K := heq.symm ▸ hvV
  have hnot := not_subset_twoWayPartitionComp_erase_of_mem_essentialTwoWaySep hV hK hv_ess
  rw [heq] at hnot
  exact hnot hkv

/-- Strict cardinality reduction whenever `V` contains a vertex redundant for separating `K`. -/
theorem essentialTwoWaySep_card_lt_of_redundant {L : GridLot μ ν}
    {V K : Finset (Fin μ × Fin ν)} (hV : L.IsTwoWayVertexSep V)
    (hK : K ⊆ L.twoWayPartitionComp V)
    (hred : ∃ v ∈ V, K ⊆ L.twoWayPartitionComp (V.erase v)) :
    #(L.essentialTwoWaySep V K) < #V :=
  Finset.card_lt_card (essentialTwoWaySep_ssubset_of_redundant hV hK hred)

/-- Strict shrinkage whenever some `v ∈ V` fails to border either `twoWayTargetComp V K` or the
shrunk entrance partition `twoWayPartitionSide (essentialTwoWaySep V K)`. -/
theorem essentialTwoWaySep_ssubset_of_nonadjacent {L : GridLot μ ν}
    {V K : Finset (Fin μ × Fin ν)} (hV : L.IsTwoWayVertexSep V)
    (hnonadj : ∃ v ∈ V,
      (¬ ∃ b ∈ L.twoWayTargetComp V K, L.driveDigraph.Adj v b) ∨
        (¬ ∃ a ∈ L.twoWayPartitionSide (L.essentialTwoWaySep V K), L.driveDigraph.Adj a v)) :
    L.essentialTwoWaySep V K ⊂ V := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨L.essentialTwoWaySep_subset V K, fun heq ↦ ?_⟩
  obtain ⟨v, hvV, hv_fail⟩ := hnonadj
  have hv_ess : v ∈ L.essentialTwoWaySep V K := heq.symm ▸ hvV
  obtain ⟨ha, hb⟩ := adj_of_mem_essentialTwoWaySep hV hv_ess
  rcases hv_fail with hno_b | hno_a
  · exact hno_b hb
  · exact hno_a ha

/-- Idempotence of `essentialTwoWaySep`: shrinking an already essential separator leaves it
unchanged. -/
theorem essentialTwoWaySep_idem {L : GridLot μ ν} {V K : Finset (Fin μ × Fin ν)}
    (hV : L.IsTwoWayVertexSep V) :
    L.essentialTwoWaySep (L.essentialTwoWaySep V K) K = L.essentialTwoWaySep V K := by
  have hsub := L.essentialTwoWaySep_subset V K
  have hbound : L.twoWayTargetBoundary (L.essentialTwoWaySep V K) K = L.essentialTwoWaySep V K := by
    refine Finset.Subset.antisymm (L.twoWayTargetBoundary_subset _ _) fun v hv ↦ ?_
    obtain ⟨_, b, hb, hvb⟩ := adj_of_mem_essentialTwoWaySep hV hv
    exact mem_twoWayTargetBoundary.mpr ⟨hv, b, twoWayTargetComp_mono hsub hb, hvb⟩
  refine Finset.Subset.antisymm (L.essentialTwoWaySep_subset _ _) fun v hv ↦ ?_
  obtain ⟨⟨a, ha, hav⟩, b, hb, hvb⟩ := adj_of_mem_essentialTwoWaySep hV hv
  refine mem_essentialTwoWaySep.mpr ⟨hv, ⟨b, twoWayTargetComp_mono hsub hb, hvb⟩, ?_⟩
  rw [hbound]
  exact ⟨a, ha, hav⟩

/-- Validity of the strengthened vertex-cut inequality `(31)` (`eq:strongcutconstraints`) on the
shrunk essential separator `L.essentialTwoWaySep V K` for every `i ∈ K` and every
`m ∈ 𝒟_{i}(V'_{pq}(V*))`. -/
theorem strongVertexCut_essentialTwoWaySep_valid {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} (hw : 0 < L.driveWidth)
    (hsp : L.SinglePurposeDisagg vars) (hacc : L.Accessible vars) (hb : L.BinaryLayout vars)
    (hcut : L.TwoWayVertexCut vars) {V K : Finset (Fin μ × Fin ν)} (hV : L.IsTwoWayVertexSep V)
    (hK : K ⊆ L.twoWayPartitionComp V) {i m : Fin μ × Fin ν} (hi : i ∈ K)
    (hm : m ∈ L.invDriveCut i (L.twoWayPartitionComp (L.essentialTwoWaySep V K))) :
    L.StrongVertexCut vars (L.essentialTwoWaySep V K) i m :=
  strongVertexCut_valid hw hsp hacc hb hcut (essentialTwoWaySep_isTwoWayVertexSep K hV)
    (essentialTwoWaySep_subset_twoWayPartitionComp hV hK hi) hm

/-- The right-hand side of `StrongVertexCut` on `L.essentialTwoWaySep V K` is at most the
right-hand side on `V` for any layout with nonnegative `y` on `V`. -/
lemma strongVertexCut_essentialTwoWaySep_rhs_le {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {V K : Finset (Fin μ × Fin ν)}
    (hnn : ∀ v ∈ V, 0 ≤ vars.y v) :
    ∑ v ∈ L.essentialTwoWaySep V K, vars.y v ≤ ∑ v ∈ V, vars.y v :=
  Finset.sum_le_sum_of_subset_of_nonneg (L.essentialTwoWaySep_subset V K) fun v hv _ ↦ hnn v hv

/-- When shrinking `V` preserves the entrance partition `V_{pq}`, the strengthened cut inequality
on `L.essentialTwoWaySep V K` has the exact same left-hand side as on `V` and therefore directly
implies `L.StrongVertexCut vars V i m`. -/
theorem strongVertexCut_essentialTwoWaySep_implies {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {V K : Finset (Fin μ × Fin ν)} (hV : L.IsTwoWayVertexSep V)
    (hnn : ∀ v ∈ V, 0 ≤ vars.y v)
    (hside : L.twoWayPartitionSide (L.essentialTwoWaySep V K) = L.twoWayPartitionSide V)
    {i m : Fin μ × Fin ν}
    (hstrong : L.StrongVertexCut vars (L.essentialTwoWaySep V K) i m) :
    L.StrongVertexCut vars V i m := by
  have hunion : L.twoWayPartitionComp (L.essentialTwoWaySep V K) ∪ L.essentialTwoWaySep V K =
      L.twoWayPartitionComp V ∪ V := by
    rw [twoWayPartitionComp_union_eq (essentialTwoWaySep_isTwoWayVertexSep K hV).1,
      twoWayPartitionComp_union_eq hV.1, hside]
  rw [strongVertexCut_def, hunion] at hstrong
  rw [strongVertexCut_def]
  exact hstrong.trans (strongVertexCut_essentialTwoWaySep_rhs_le hnn)

end EssentialSeparators

/-! ### 4. Graph distance hop sets and bidirectional hop inequalities `(32)` -/

section HopInequalities

variable {μ ν : ℕ} (L : GridLot μ ν)

/-- Hop sphere `H_{u}^{d} = {v ∈ D | edist_{G}(u, v) = d}` of valid driving anchors at shortest-path
distance `d` from anchor `u`. -/
noncomputable def hopNodes (u : Fin μ × Fin ν) (d : ℕ) : Finset (Fin μ × Fin ν) := by
  classical
  exact L.validDrive.filter fun v ↦ L.driveSimpleGraph.edist u v = (d : ℕ∞)

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.hopNodes`. -/
lemma hopNodes_def (u : Fin μ × Fin ν) (d : ℕ) :
    L.hopNodes u d =
      by classical exact L.validDrive.filter fun v ↦ L.driveSimpleGraph.edist u v = (d : ℕ∞) := by
  rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.hopNodes`. -/
@[simp] lemma mem_hopNodes {L : GridLot μ ν} {u v : Fin μ × Fin ν} {d : ℕ} :
    v ∈ L.hopNodes u d ↔ v ∈ L.validDrive ∧ L.driveSimpleGraph.edist u v = (d : ℕ∞) := by
  classical
  simp [hopNodes]

/-- Every `d`-hop layer lies in `D`. -/
lemma hopNodes_subset_validDrive (u : Fin μ × Fin ν) (d : ℕ) :
    L.hopNodes u d ⊆ L.validDrive := by
  intro v hv
  exact (mem_hopNodes.mp hv).1

/-- Any walk in `L.driveDigraph` from `origin` avoiding `hopNodes origin d` (`1 ≤ d`) remains
strictly within distance `< d` of `origin`. -/
lemma edist_lt_of_avoiding_hopNodes {L : GridLot μ ν} {origin u : Fin μ × Fin ν} {d : ℕ}
    (hd : 1 ≤ d)
    (hp : ReflTransGen (fun a b ↦ a ∉ L.hopNodes origin d ∧ b ∉ L.hopNodes origin d ∧
      L.driveDigraph.Adj a b) origin u) :
    L.driveSimpleGraph.edist origin u < (d : ℕ∞) := by
  induction hp with
  | refl =>
    rw [SimpleGraph.edist_self]
    exact Nat.cast_pos.mpr hd
  | @tail a b _ hab ih =>
    have hadj : L.driveSimpleGraph.Adj a b := hab.2.2
    have hbD : b ∈ L.validDrive := (driveSimpleGraph_adj.mp hadj).2.1
    have htri : L.driveSimpleGraph.edist origin b ≤ L.driveSimpleGraph.edist origin a + 1 := by
      calc
        L.driveSimpleGraph.edist origin b ≤
            L.driveSimpleGraph.edist origin a + L.driveSimpleGraph.edist a b :=
          SimpleGraph.edist_triangle
        _ = L.driveSimpleGraph.edist origin a + 1 := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
    have hlt_top : L.driveSimpleGraph.edist origin a ≠ ⊤ := ne_top_of_lt ih
    have hadd_le : L.driveSimpleGraph.edist origin a + 1 ≤ (d : ℕ∞) := by
      cases h : L.driveSimpleGraph.edist origin a with
      | top => exact absurd h hlt_top
      | coe n =>
        rw [h] at ih
        have hnd : n < d := Nat.cast_lt.mp ih
        have hn1 : n + 1 ≤ d := hnd
        exact_mod_cast hn1
    have hle : L.driveSimpleGraph.edist origin b ≤ (d : ℕ∞) := htri.trans hadd_le
    have hne : L.driveSimpleGraph.edist origin b ≠ (d : ℕ∞) :=
      fun heq ↦ hab.2.1 (mem_hopNodes.mpr ⟨hbD, heq⟩)
    exact lt_of_le_of_ne hle hne

/-- Any node `t ∈ D` at distance `> d` (`1 ≤ d`) from `L.entrance` lies in
`V'_{pq}` for `V = H_{pq}^{d}`. -/
lemma mem_twoWayPartitionComp_hopNodes_entrance {L : GridLot μ ν} {t : Fin μ × Fin ν} {d : ℕ}
    (hd : 1 ≤ d) (htD : t ∈ L.validDrive)
    (ht : (d : ℕ∞) < L.driveSimpleGraph.edist L.entrance t) :
    t ∈ L.twoWayPartitionComp (L.hopNodes L.entrance d) := by
  refine mem_twoWayPartitionComp.mpr ⟨htD, ?_, ?_⟩
  · intro hside
    obtain ⟨_, _, hp⟩ := mem_twoWayPartitionSide.mp hside
    exact not_lt_of_ge ht.le (edist_lt_of_avoiding_hopNodes hd hp)
  · intro hmem
    exact ht.ne (mem_hopNodes.mp hmem).2.symm

/-- For `u ∈ D \ {L.entrance}` and `1 ≤ d ≤ edist_{G}(u, entrance)`, the anchor `u` belongs to
`V'_{pq}` for `V = H_{u}^{d}`. -/
lemma mem_twoWayPartitionComp_hopNodes_self {L : GridLot μ ν} {u : Fin μ × Fin ν} {d : ℕ}
    (hd : 1 ≤ d) (huD : u ∈ L.validDrive)
    (hu_le : (d : ℕ∞) ≤ L.driveSimpleGraph.edist u L.entrance) :
    u ∈ L.twoWayPartitionComp (L.hopNodes u d) := by
  have hu_not_hop : u ∉ L.hopNodes u d := by
    intro hmem
    have heq := (mem_hopNodes.mp hmem).2
    rw [SimpleGraph.edist_self] at heq
    have : (0 : ℕ) = d := Nat.cast_injective heq
    omega
  refine mem_twoWayPartitionComp.mpr ⟨huD, ?_, hu_not_hop⟩
  intro hside
  obtain ⟨_, _, hp⟩ := mem_twoWayPartitionSide.mp hside
  exact not_lt_of_ge hu_le (edist_lt_of_avoiding_hopNodes hd (reflTransGen_avoiding_symm hp))

/-- Forward hop valid inequality `(32)` (`eq:hop1`): for every `u ∈ D \ {(p, q)}` and every hop
radius `1 ≤ d ≤ π_{u}`, the strengthened cut inequality `(31)` holds at `V = H_{u}^{d}` with
`(m, n) = (i, j) = u`. -/
def ForwardHopInequality (vars : LayoutAssignment μ ν) : Prop :=
  ∀ u ∈ L.validDrive \ {L.entrance}, ∀ d : ℕ, 1 ≤ d →
    (d : ℕ∞) ≤ L.driveSimpleGraph.edist u L.entrance →
      L.StrongVertexCut vars (L.hopNodes u d) u u

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.ForwardHopInequality`. -/
lemma forwardHopInequality_def (vars : LayoutAssignment μ ν) :
    L.ForwardHopInequality vars ↔
      ∀ u ∈ L.validDrive \ {L.entrance}, ∀ d : ℕ, 1 ≤ d →
        (d : ℕ∞) ≤ L.driveSimpleGraph.edist u L.entrance →
          L.StrongVertexCut vars (L.hopNodes u d) u u := Iff.rfl

/-- Reverse hop valid inequality (Section 4.1.1): for every hop radius `1 ≤ d` around `(p, q)`
and every `u ∈ V'_{pq}(H_{pq}^{d})`, the strengthened cut inequality `(31)` holds with
`V = H_{pq}^{d}` and `(m, n) = (i, j) = u`. -/
def ReverseHopInequality (vars : LayoutAssignment μ ν) : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ u ∈ L.twoWayPartitionComp (L.hopNodes L.entrance d),
    L.StrongVertexCut vars (L.hopNodes L.entrance d) u u

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.ReverseHopInequality`. -/
lemma reverseHopInequality_def (vars : LayoutAssignment μ ν) :
    L.ReverseHopInequality vars ↔
      ∀ d : ℕ, 1 ≤ d → ∀ u ∈ L.twoWayPartitionComp (L.hopNodes L.entrance d),
        L.StrongVertexCut vars (L.hopNodes L.entrance d) u u := Iff.rfl

/-- Every feasible two-way branch-and-cut (or flow-based) layout with `0 < L.driveWidth` satisfies
all forward hop valid inequalities `(32)`. -/
theorem forwardHop_valid {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    (hw : 0 < L.driveWidth) (hfeas : L.TwoWayBranchCutFeasibleLit vars) :
    L.ForwardHopInequality vars := by
  intro u hu d hd hu_dist
  obtain ⟨hsp, hacc, hfix, hb, hcut⟩ := hfeas
  have huD : u ∈ L.validDrive := (Finset.mem_sdiff.mp hu).1
  have hu_comp : u ∈ L.twoWayPartitionComp (L.hopNodes u d) :=
    mem_twoWayPartitionComp_hopNodes_self hd huD hu_dist
  have hu_inv : u ∈ L.invDriveCut u (L.twoWayPartitionComp (L.hopNodes u d)) :=
    mem_invDriveCut.mpr ⟨mem_invDrive.mpr
      ⟨huD, by rw [driveCells_def]; exact self_mem_rectCells hw hw⟩, hu_comp⟩
  have hent_act : L.entrance ∈ L.hopNodes u d → vars.y L.entrance = 1 := fun _ ↦
    (L.fixedTwoWayDrive_def vars).mp hfix L.entrance
      (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  exact strongVertexCut_aux hw hsp hacc hb (L.hopNodes_subset_validDrive u d) hent_act
    (fun hsep ↦ hcut (L.hopNodes u d) hsep) hu_comp hu_inv

/-- Every feasible two-way branch-and-cut (or flow-based) layout with `0 < L.driveWidth` satisfies
all reverse hop valid inequalities from Section 4.1.1. -/
theorem reverseHop_valid {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    (hw : 0 < L.driveWidth) (hfeas : L.TwoWayBranchCutFeasibleLit vars) :
    L.ReverseHopInequality vars := by
  intro d hd u hu_comp
  obtain ⟨hsp, hacc, hfix, hb, hcut⟩ := hfeas
  have huD : u ∈ L.validDrive := (mem_twoWayPartitionComp.mp hu_comp).1
  have hu_inv : u ∈ L.invDriveCut u (L.twoWayPartitionComp (L.hopNodes L.entrance d)) :=
    mem_invDriveCut.mpr ⟨mem_invDrive.mpr
      ⟨huD, by rw [driveCells_def]; exact self_mem_rectCells hw hw⟩, hu_comp⟩
  have hsep : L.IsTwoWayVertexSep (L.hopNodes L.entrance d) := by
    refine ⟨L.hopNodes_subset_validDrive L.entrance d, fun hmem ↦ ?_⟩
    have heq := (mem_hopNodes.mp hmem).2
    rw [SimpleGraph.edist_self] at heq
    have : (0 : ℕ) = d := Nat.cast_injective heq
    omega
  exact strongVertexCut_valid hw hsp hacc hb hcut hsep hu_comp hu_inv

/-- Shrunk forward hop valid inequality (`main_v3.tex:820, 825`): whenever `1 ≤ d` and
`(d : ℕ∞) < edist_{G}(u, entrance)`, shrinking `H_{u}^{d}` to `L.essentialTwoWaySep (H_{u}^{d}) {u}`
preserves admissibility, keeps `u ∈ V'_{pq}`, and yields a valid `StrongVertexCut` for every
feasible layout. -/
theorem forwardHop_essentialTwoWaySep_valid {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    (hw : 0 < L.driveWidth) (hfeas : L.TwoWayBranchCutFeasibleLit vars)
    {u : Fin μ × Fin ν} (hu : u ∈ L.validDrive) {d : ℕ} (hd : 1 ≤ d)
    (hu_dist : (d : ℕ∞) < L.driveSimpleGraph.edist u L.entrance) :
    let V' := L.essentialTwoWaySep (L.hopNodes u d) {u}
    L.IsTwoWayVertexSep V' ∧ u ∈ L.twoWayPartitionComp V' ∧ L.StrongVertexCut vars V' u u := by
  obtain ⟨hsp, hacc, _, hb, hcut⟩ := hfeas
  have hsep : L.IsTwoWayVertexSep (L.hopNodes u d) := by
    refine ⟨L.hopNodes_subset_validDrive u d, fun hent_mem ↦ ?_⟩
    exact hu_dist.ne (mem_hopNodes.mp hent_mem).2.symm
  have hu_comp : u ∈ L.twoWayPartitionComp (L.hopNodes u d) :=
    mem_twoWayPartitionComp_hopNodes_self hd hu hu_dist.le
  have hK : ({u} : Finset (Fin μ × Fin ν)) ⊆ L.twoWayPartitionComp (L.hopNodes u d) :=
    Finset.singleton_subset_iff.mpr hu_comp
  have hu_comp' : u ∈ L.twoWayPartitionComp (L.essentialTwoWaySep (L.hopNodes u d) {u}) :=
    essentialTwoWaySep_subset_twoWayPartitionComp hsep hK (Finset.mem_singleton_self u)
  have hu_inv : u ∈ L.invDriveCut u
      (L.twoWayPartitionComp (L.essentialTwoWaySep (L.hopNodes u d) {u})) :=
    mem_invDriveCut.mpr ⟨mem_invDrive.mpr
      ⟨hu, by rw [driveCells_def]; exact self_mem_rectCells hw hw⟩, hu_comp'⟩
  exact ⟨essentialTwoWaySep_isTwoWayVertexSep {u} hsep, hu_comp',
    strongVertexCut_essentialTwoWaySep_valid hw hsp hacc hb hcut hsep hK
      (Finset.mem_singleton_self u) hu_inv⟩

/-- Shrunk reverse hop valid inequality (`main_v3.tex:882`): for any `1 ≤ d` and
`u ∈ V'_{pq}(H_{pq}^{d})`, shrinking `H_{pq}^{d}` to `L.essentialTwoWaySep (H_{pq}^{d}) {u}`
preserves admissibility, keeps `u ∈ V'_{pq}`, and yields a valid `StrongVertexCut` for every
feasible layout. -/
theorem reverseHop_essentialTwoWaySep_valid {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    (hw : 0 < L.driveWidth) (hfeas : L.TwoWayBranchCutFeasibleLit vars)
    {d : ℕ} (hd : 1 ≤ d) {u : Fin μ × Fin ν}
    (hu_comp : u ∈ L.twoWayPartitionComp (L.hopNodes L.entrance d)) :
    let V' := L.essentialTwoWaySep (L.hopNodes L.entrance d) {u}
    L.IsTwoWayVertexSep V' ∧ u ∈ L.twoWayPartitionComp V' ∧ L.StrongVertexCut vars V' u u := by
  obtain ⟨hsp, hacc, _, hb, hcut⟩ := hfeas
  have huD : u ∈ L.validDrive := (mem_twoWayPartitionComp.mp hu_comp).1
  have hsep : L.IsTwoWayVertexSep (L.hopNodes L.entrance d) := by
    refine ⟨L.hopNodes_subset_validDrive L.entrance d, fun hmem ↦ ?_⟩
    have heq := (mem_hopNodes.mp hmem).2
    rw [SimpleGraph.edist_self] at heq
    have : (0 : ℕ) = d := Nat.cast_injective heq
    omega
  have hK : ({u} : Finset (Fin μ × Fin ν)) ⊆ L.twoWayPartitionComp (L.hopNodes L.entrance d) :=
    Finset.singleton_subset_iff.mpr hu_comp
  have hu_comp' :
      u ∈ L.twoWayPartitionComp (L.essentialTwoWaySep (L.hopNodes L.entrance d) {u}) :=
    essentialTwoWaySep_subset_twoWayPartitionComp hsep hK (Finset.mem_singleton_self u)
  have hu_inv : u ∈ L.invDriveCut u
      (L.twoWayPartitionComp (L.essentialTwoWaySep (L.hopNodes L.entrance d) {u})) :=
    mem_invDriveCut.mpr ⟨mem_invDrive.mpr
      ⟨huD, by rw [driveCells_def]; exact self_mem_rectCells hw hw⟩, hu_comp'⟩
  exact ⟨essentialTwoWaySep_isTwoWayVertexSep {u} hsep, hu_comp',
    strongVertexCut_essentialTwoWaySep_valid hw hsp hacc hb hcut hsep hK
      (Finset.mem_singleton_self u) hu_inv⟩

end HopInequalities

/-! ### 5. Dynamic feasibility cuts via contraction and Menger's theorem `(33)` -/

section FeasibilityCuts

variable {μ ν : ℕ} (L : GridLot μ ν)

/-- Disconnected active component `C ∈ 𝒞(D^{int}) \ {D^{int}_{pq}}` of an integer solution `vars`:
nonempty subset of `D^{int}` not containing the entrance and closed under active grid adjacency. -/
def IsDisconnectedActiveComponent (vars : LayoutAssignment μ ν)
    (C : Finset (Fin μ × Fin ν)) : Prop :=
  C ⊆ L.activeDriveSet vars ∧ C.Nonempty ∧ L.entrance ∉ C ∧
    ∀ a ∈ C, ∀ b ∈ L.activeDriveSet vars, (L.activeDriveDigraph vars).Adj a b → b ∈ C

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.IsDisconnectedActiveComponent`. -/
lemma isDisconnectedActiveComponent_def (vars : LayoutAssignment μ ν)
    (C : Finset (Fin μ × Fin ν)) :
    L.IsDisconnectedActiveComponent vars C ↔
      C ⊆ L.activeDriveSet vars ∧ C.Nonempty ∧ L.entrance ∉ C ∧
        ∀ a ∈ C, ∀ b ∈ L.activeDriveSet vars, (L.activeDriveDigraph vars).Adj a b → b ∈ C :=
  Iff.rfl

/-- Contracted digraph arrow family for Section 4.1.2:
- `Sum.inr false` contracts `D^{int}_{pq} ∪ (D^{int} \ C)` into the super-source;
- `Sum.inr true` contracts `C` into the super-sink;
- `Sum.inl v` represents uncontracted cells `v ∉ D^{int}` (inactive cells carry zero capacity or
  no arrows outside `D`). -/
@[expose] def ContractedTwoWayHom (vars : LayoutAssignment μ ν) (C : Finset (Fin μ × Fin ν)) :
    (Fin μ × Fin ν ⊕ Bool) → (Fin μ × Fin ν ⊕ Bool) → Type
  | .inl u, .inl v =>
      PLift (u ∉ L.activeDriveSet vars ∧ v ∉ L.activeDriveSet vars ∧ L.driveDigraph.Adj u v)
  | .inr false, .inl v =>
      PLift (v ∉ L.activeDriveSet vars ∧
        ∃ a ∈ L.activeDriveSet vars \ C, L.driveDigraph.Adj a v)
  | .inl u, .inr true =>
      PLift (u ∉ L.activeDriveSet vars ∧ ∃ b ∈ C, L.driveDigraph.Adj u b)
  | _, _ => PEmpty

/-- Definitional absence of direct arrows between super-source and super-sink in
`ContractedTwoWayHom`. -/
instance instIsEmptyContractedTwoWayHomSourceSink (vars : LayoutAssignment μ ν)
    (C : Finset (Fin μ × Fin ν)) :
    IsEmpty (L.ContractedTwoWayHom vars C (Sum.inr false) (Sum.inr true)) :=
  inferInstanceAs (IsEmpty PEmpty)

private lemma contractedTwoWay_walk_mem {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {C : Finset (Fin μ × Fin ν)} {y : Fin μ × Fin ν ⊕ Bool}
    (w : ArrowWalk (L.ContractedTwoWayHom vars C) (Sum.inr false) y)
    {z : Fin μ × Fin ν ⊕ Bool} (hz : z ∈ w.vertices) (hzs : z ≠ Sum.inr false)
    (hzt : z ≠ Sum.inr true) :
    ∃ v ∈ L.validDrive \ L.activeDriveSet vars, z = Sum.inl v := by
  induction w with
  | nil =>
    rw [ArrowWalk.vertices_nil, List.mem_singleton] at hz
    exact absurd hz hzs
  | @cons a b q e ih =>
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hz
    rcases hz with hzq | rfl
    · exact ih hzq
    · rcases a with u | _ | _ <;> rcases z with v | _ | _
      · exact ⟨v, Finset.mem_sdiff.mpr ⟨(driveDigraph_adj.mp e.down.2.2).2.1, e.down.2.1⟩, rfl⟩
      · exact PEmpty.elim e
      · exact absurd rfl hzt
      · exact ⟨v, Finset.mem_sdiff.mpr
          ⟨(driveDigraph_adj.mp e.down.2.choose_spec.2).2.1, e.down.1⟩, rfl⟩
      · exact PEmpty.elim e
      · exact PEmpty.elim e
      · exact PEmpty.elim e
      · exact PEmpty.elim e
      · exact PEmpty.elim e

private lemma contractedTwoWay_avoiding_inv {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {C : Finset (Fin μ × Fin ν)} {X : Finset (Fin μ × Fin ν ⊕ Bool)}
    (hent_act : L.entrance ∈ L.activeDriveSet vars)
    (hC : L.IsDisconnectedActiveComponent vars C)
    (hsX : Sum.inr false ∉ X) (htX : Sum.inr true ∉ X)
    (hX_sep : ¬ ReachableAvoiding (L.ContractedTwoWayHom vars C)
      (X : Set (Fin μ × Fin ν ⊕ Bool)) (Sum.inr false) (Sum.inr true)) :
    let V : Finset (Fin μ × Fin ν) :=
      X.toLeft.filter fun v ↦ v ∈ L.validDrive \ L.activeDriveSet vars
    ∀ {y : Fin μ × Fin ν},
      ReflTransGen (fun a b ↦ a ∉ V ∧ b ∉ V ∧ L.driveDigraph.Adj a b) L.entrance y →
      y ∈ L.activeDriveSet vars \ C ∨
        (y ∉ L.activeDriveSet vars ∧
          ReachableAvoiding (L.ContractedTwoWayHom vars C) (X : Set (Fin μ × Fin ν ⊕ Bool))
            (Sum.inr false) (Sum.inl y)) := by
  intro V y hp
  induction hp with
  | refl => exact Or.inl (Finset.mem_sdiff.mpr ⟨hent_act, hC.2.2.1⟩)
  | @tail a b _ hab ih =>
    have hbD : b ∈ L.validDrive := (driveDigraph_adj.mp hab.2.2).2.1
    by_cases hb_act : b ∈ L.activeDriveSet vars
    · by_cases hbC : b ∈ C
      · exfalso
        rcases ih with ha_in | ⟨ha_not, hreach⟩
        · obtain ⟨ha_act, ha_notC⟩ := Finset.mem_sdiff.mp ha_in
          have hadj_act : (L.activeDriveDigraph vars).Adj b a :=
            activeDriveDigraph_adj.mpr ⟨hb_act, ha_act, L.isSymmetric_driveDigraph hab.2.2⟩
          exact ha_notC (hC.2.2.2 b hbC a ha_act hadj_act)
        · obtain ⟨q, hq⟩ := reachableAvoiding_def.1 hreach
          let e : L.ContractedTwoWayHom vars C (Sum.inl a) (Sum.inr true) :=
            ⟨ha_not, b, hbC, hab.2.2⟩
          refine hX_sep (reachableAvoiding_def.2 ⟨q.cons e, fun z hz ↦ ?_⟩)
          rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
            List.mem_singleton] at hz
          rcases hz with hzq | rfl
          · exact hq z hzq
          · exact htX
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hb_act, hbC⟩)
    · have hb_notX : Sum.inl b ∉ X := fun hmem ↦
        hab.2.1 (Finset.mem_filter.mpr
          ⟨(Finset.mem_toLeft).mpr hmem, Finset.mem_sdiff.mpr ⟨hbD, hb_act⟩⟩)
      refine Or.inr ⟨hb_act, ?_⟩
      rcases ih with ha_in | ⟨ha_not, hreach⟩
      · obtain ⟨ha_act, ha_notC⟩ := Finset.mem_sdiff.mp ha_in
        let e : L.ContractedTwoWayHom vars C (Sum.inr false) (Sum.inl b) :=
          ⟨hb_act, a, Finset.mem_sdiff.mpr ⟨ha_act, ha_notC⟩, hab.2.2⟩
        refine reachableAvoiding_def.2 ⟨(ArrowWalk.nil _).cons e, fun z hz ↦ ?_⟩
        rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_nil, List.concat_eq_append,
          List.singleton_append, List.mem_cons, List.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hsX
        · exact hb_notX
      · obtain ⟨q, hq⟩ := reachableAvoiding_def.1 hreach
        let e : L.ContractedTwoWayHom vars C (Sum.inl a) (Sum.inl b) :=
          ⟨ha_not, hb_act, hab.2.2⟩
        refine reachableAvoiding_def.2 ⟨q.cons e, fun z hz ↦ ?_⟩
        rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
          List.mem_singleton] at hz
        rcases hz with hzq | rfl
        · exact hq z hzq
        · exact hb_notX

/-- Extraction of a minimum-cardinality vertex separator `V ⊆ D \ D^{int}` `(33)` via
node contraction and Menger's theorem (`TauCeti.exists_paths_vertexSeparator_card_eq`).
For every disconnected active component `C`, the resulting separator `V` achieves exact equality
`#V = k` with `k` internally vertex-disjoint contracted paths, excludes all active cells of `vars`,
isolates `C ⊆ V'_{pq}`, strictly rejects `vars` (`LHS ≥ 1 > 0 = RHS`), and yields a valid
inequality `(33)` for every feasible layout `vars'`. -/
theorem exists_minSeparator_separationCut {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {C : Finset (Fin μ × Fin ν)} (hw : 0 < L.driveWidth) (hent : L.entrance ∈ L.validDrive)
    (hb : L.BinaryLayout vars) (hfix : L.FixedTwoWayDrive vars)
    (hC : L.IsDisconnectedActiveComponent vars C) :
    ∃ (k : ℕ) (P : Fin k → ArrowWalk (L.ContractedTwoWayHom vars C)
        (Sum.inr false) (Sum.inr true))
      (V : Finset (Fin μ × Fin ν)),
      Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
        (Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) ∧
        V ⊆ L.validDrive \ L.activeDriveSet vars ∧ #V = k ∧
        L.IsTwoWayVertexSep V ∧ C ⊆ L.twoWayPartitionComp V ∧
        (∀ i ∈ C, ¬ L.StrongVertexCut vars V i i) ∧
        (∀ vars' : LayoutAssignment μ ν,
          L.SinglePurposeDisagg vars' → L.Accessible vars' → L.BinaryLayout vars' →
            L.TwoWayVertexCut vars' → ∀ i ∈ C, L.StrongVertexCut vars' V i i) := by
  classical
  have hy_ent : vars.y L.entrance = 1 :=
    (L.fixedTwoWayDrive_def vars).mp hfix L.entrance
      (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hent_act : L.entrance ∈ L.activeDriveSet vars := mem_activeDriveSet.mpr ⟨hent, hy_ent⟩
  have hst : (Sum.inr false : Fin μ × Fin ν ⊕ Bool) ≠ Sum.inr true := by simp
  obtain ⟨k, P, X, hP_inj, hP_path, hP_disj, hsX, htX, hX_sep, hXk⟩ :=
    TauCeti.exists_paths_vertexSeparator_card_eq (Q := L.ContractedTwoWayHom vars C) hst
      (inferInstanceAs (IsEmpty (L.ContractedTwoWayHom vars C (Sum.inr false) (Sum.inr true))))
  let V : Finset (Fin μ × Fin ν) :=
    X.toLeft.filter fun v ↦ v ∈ L.validDrive \ L.activeDriveSet vars
  let X' : Finset (Fin μ × Fin ν ⊕ Bool) := V.map Function.Embedding.inl
  have hX'_sub : X' ⊆ X := fun x hx ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    exact (Finset.mem_toLeft).mp (Finset.mem_filter.mp hv).1
  have hX'_sep :
      ¬ ReachableAvoiding (L.ContractedTwoWayHom vars C) (X' : Set (Fin μ × Fin ν ⊕ Bool))
        (Sum.inr false) (Sum.inr true) := by
    intro hreach
    obtain ⟨w, hw_av⟩ := reachableAvoiding_def.1 hreach
    refine hX_sep (reachableAvoiding_def.2 ⟨w, fun z hz hzX ↦ ?_⟩)
    obtain ⟨v, hv_sdiff, rfl⟩ := contractedTwoWay_walk_mem w hz
      (fun h ↦ hsX (h ▸ hzX)) (fun h ↦ htX (h ▸ hzX))
    have hv_V : v ∈ V := Finset.mem_filter.mpr ⟨(Finset.mem_toLeft).mpr hzX, hv_sdiff⟩
    exact hw_av (Sum.inl v) hz (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨v, hv_V, rfl⟩))
  have hk_le_X' : k ≤ #X' := by
    simpa using TauCeti.card_le_card_of_not_reachableAvoiding
      (P := P) hP_disj (Finset.mem_coe.not.mpr fun h ↦ hsX (hX'_sub h))
      (Finset.mem_coe.not.mpr fun h ↦ htX (hX'_sub h)) hX'_sep
  have hV_card : #V = k := by
    have hcard_eq : #X' = #X := le_antisymm (Finset.card_le_card hX'_sub) (hXk.symm ▸ hk_le_X')
    rw [Finset.card_map] at hcard_eq
    exact hcard_eq.trans hXk
  have hV_sub : V ⊆ L.validDrive \ L.activeDriveSet vars := fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hV_sep : L.IsTwoWayVertexSep V :=
    ⟨fun v hv ↦ (Finset.mem_sdiff.mp (hV_sub hv)).1,
     fun hentV ↦ (Finset.mem_sdiff.mp (hV_sub hentV)).2 hent_act⟩
  have hC_sub : C ⊆ L.twoWayPartitionComp V := fun c hc ↦ by
    have hc_act : c ∈ L.activeDriveSet vars := hC.1 hc
    refine mem_twoWayPartitionComp.mpr
      ⟨(mem_activeDriveSet.mp hc_act).1, fun hc_side ↦ ?_,
       fun hcV ↦ (Finset.mem_sdiff.mp (hV_sub hcV)).2 hc_act⟩
    obtain ⟨_, _, hp⟩ := mem_twoWayPartitionSide.mp hc_side
    rcases contractedTwoWay_avoiding_inv hent_act hC hsX htX hX_sep hp with hnot | hnot
    · exact (Finset.mem_sdiff.mp hnot).2 hc
    · exact hnot.1 hc_act
  refine ⟨k, P, V, hP_inj, hP_path, hP_disj, hV_sub, hV_card, hV_sep, hC_sub, ?_, ?_⟩
  · intro i hi hstrong
    rw [strongVertexCut_def] at hstrong
    have hnn := (L.nonnegLayout_def vars).mp hb.nonneg
    have hbin := ((L.binaryLayout_def vars).mp hb).2.2
    have hi1 : vars.y i = 1 := (mem_activeDriveSet.mp (hC.1 hi)).2
    have h0_nn : 0 ≤ ∑ k ∈ L.invPark0Cut i (L.twoWayPartitionComp V ∪ V), vars.x0 k :=
      Finset.sum_nonneg fun k hk ↦ hnn.1 k (mem_invPark0.mp (mem_invPark0Cut.mp hk).1).1
    have h90_nn : 0 ≤ ∑ k ∈ L.invPark90Cut i (L.twoWayPartitionComp V ∪ V), vars.x90 k :=
      Finset.sum_nonneg fun k hk ↦ hnn.2.1 k (mem_invPark90.mp (mem_invPark90Cut.mp hk).1).1
    have hsum0 : ∑ k ∈ V, vars.y k = 0 := Finset.sum_eq_zero fun v hv ↦ by
      have hv_sdiff := hV_sub hv
      rcases hbin v (Finset.mem_sdiff.mp hv_sdiff).1 with h0 | h1
      · exact h0
      · exact absurd (mem_activeDriveSet.mpr ⟨(Finset.mem_sdiff.mp hv_sdiff).1, h1⟩)
          (Finset.mem_sdiff.mp hv_sdiff).2
    linarith
  · intro vars' hsp' hacc' hb' hcut' i hi
    have hi_comp : i ∈ L.twoWayPartitionComp V := hC_sub hi
    have hi_inv : i ∈ L.invDriveCut i (L.twoWayPartitionComp V) :=
      mem_invDriveCut.mpr ⟨mem_invDrive.mpr
        ⟨(mem_twoWayPartitionComp.mp hi_comp).1,
         by rw [driveCells_def]; exact self_mem_rectCells hw hw⟩, hi_comp⟩
    exact strongVertexCut_valid hw hsp' hacc' hb' hcut' hV_sep hi_comp hi_inv

/-- Shrunk essential feasibility cut `(33)` (`main_v3.tex:891, 922`): shrinking the Menger separator
`V` from `exists_minSeparator_separationCut` to `V' = L.essentialTwoWaySep V C` yields a subset
`V' ⊆ D \ D^{int}` of cardinality `#V' ≤ k` that is admissible (`IsTwoWayVertexSep V'`), preserves
`C ⊆ V'_{pq}`, is inclusion-minimal (`∀ v ∈ V'`, deleting `v` breaks `C ⊆ V'_{pq}` and `v` borders
both `V_{pq}(V')` and `V'_{pq}(V')`), strictly rejects `vars`, and remains valid for every
feasible layout `vars'`. -/
theorem exists_essentialMinSeparator_separationCut {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {C : Finset (Fin μ × Fin ν)} (hw : 0 < L.driveWidth)
    (hent : L.entrance ∈ L.validDrive) (hb : L.BinaryLayout vars)
    (hfix : L.FixedTwoWayDrive vars) (hC : L.IsDisconnectedActiveComponent vars C) :
    ∃ (k : ℕ) (P : Fin k → ArrowWalk (L.ContractedTwoWayHom vars C)
        (Sum.inr false) (Sum.inr true))
      (V' : Finset (Fin μ × Fin ν)),
      Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
        (Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) ∧
        V' ⊆ L.validDrive \ L.activeDriveSet vars ∧ #V' ≤ k ∧
        L.IsTwoWayVertexSep V' ∧ C ⊆ L.twoWayPartitionComp V' ∧
        (∀ v ∈ V', (∃ a ∈ L.twoWayPartitionSide V', L.driveDigraph.Adj a v) ∧
          (∃ b ∈ L.twoWayPartitionComp V', L.driveDigraph.Adj v b) ∧
          ¬ (C ⊆ L.twoWayPartitionComp (V'.erase v))) ∧
        (∀ i ∈ C, ¬ L.StrongVertexCut vars V' i i) ∧
        (∀ vars' : LayoutAssignment μ ν,
          L.SinglePurposeDisagg vars' → L.Accessible vars' → L.BinaryLayout vars' →
            L.TwoWayVertexCut vars' → ∀ i ∈ C, L.StrongVertexCut vars' V' i i) := by
  obtain ⟨k, P, V, hP_inj, hP_path, hP_disj, hV_sub, hV_card, hV_sep, hC_sub, _, _⟩ :=
    exists_minSeparator_separationCut hw hent hb hfix hC
  let V' : Finset (Fin μ × Fin ν) := L.essentialTwoWaySep V C
  have hsub : V' ⊆ V := L.essentialTwoWaySep_subset V C
  have hV'_sub : V' ⊆ L.validDrive \ L.activeDriveSet vars := hsub.trans hV_sub
  have hV'_sep : L.IsTwoWayVertexSep V' := essentialTwoWaySep_isTwoWayVertexSep C hV_sep
  have hC_sub' : C ⊆ L.twoWayPartitionComp V' :=
    essentialTwoWaySep_subset_twoWayPartitionComp hV_sep hC_sub
  refine ⟨k, P, V', hP_inj, hP_path, hP_disj, hV'_sub,
    (L.essentialTwoWaySep_card_le V C).trans hV_card.le, hV'_sep, hC_sub', ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨ha, hb_comp⟩ := adj_twoWayPartitionComp_of_mem_essentialTwoWaySep hV_sep hC_sub hv
    exact ⟨ha, hb_comp,
      not_subset_twoWayPartitionComp_erase_of_mem_essentialTwoWaySep hV_sep hC_sub hv⟩
  · intro i hi hstrong
    rw [strongVertexCut_def] at hstrong
    have hnn := (L.nonnegLayout_def vars).mp hb.nonneg
    have hbin := ((L.binaryLayout_def vars).mp hb).2.2
    have hi1 : vars.y i = 1 := (mem_activeDriveSet.mp (hC.1 hi)).2
    have h0_nn : 0 ≤ ∑ k ∈ L.invPark0Cut i (L.twoWayPartitionComp V' ∪ V'), vars.x0 k :=
      Finset.sum_nonneg fun k hk ↦ hnn.1 k (mem_invPark0.mp (mem_invPark0Cut.mp hk).1).1
    have h90_nn : 0 ≤ ∑ k ∈ L.invPark90Cut i (L.twoWayPartitionComp V' ∪ V'), vars.x90 k :=
      Finset.sum_nonneg fun k hk ↦ hnn.2.1 k (mem_invPark90.mp (mem_invPark90Cut.mp hk).1).1
    have hsum0 : ∑ k ∈ V', vars.y k = 0 := Finset.sum_eq_zero fun v hv ↦ by
      have hv_sdiff := hV'_sub hv
      rcases hbin v (Finset.mem_sdiff.mp hv_sdiff).1 with h0 | h1
      · exact h0
      · exact absurd (mem_activeDriveSet.mpr ⟨(Finset.mem_sdiff.mp hv_sdiff).1, h1⟩)
          (Finset.mem_sdiff.mp hv_sdiff).2
    linarith
  · intro vars' hsp' hacc' hb' hcut' i hi
    have hi_comp : i ∈ L.twoWayPartitionComp V' := hC_sub' hi
    have hi_inv : i ∈ L.invDriveCut i (L.twoWayPartitionComp V') :=
      mem_invDriveCut.mpr ⟨mem_invDrive.mpr
        ⟨(mem_twoWayPartitionComp.mp hi_comp).1,
         by rw [driveCells_def]; exact self_mem_rectCells hw hw⟩, hi_comp⟩
    exact strongVertexCut_essentialTwoWaySep_valid hw hsp' hacc' hb' hcut' hV_sep hC_sub hi hi_inv

end FeasibilityCuts

end GridLot

end Papers.arxiv_2506_09961
