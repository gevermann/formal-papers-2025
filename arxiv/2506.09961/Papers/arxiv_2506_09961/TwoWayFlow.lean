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

public import Papers.arxiv_2506_09961.LotConstraints
public import TauCeti.Combinatorics.Network.Rounding

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two-Way Driveway Flow Formulation and Connectivity Equivalence

This module formalizes the single-commodity flow formulation for two-way parking lots from
Section 2.4 of Thomas and Rambha (2026), *A Branch-and-Cut Algorithm for the Optimal Design of
Parking Lots with One-way and Two-way Lanes* (`arXiv:2506.09961v3`), together with its
graph-connectivity equivalence (polyhedral total unimodularity and integer-hull theorems live in
`Papers.arxiv_2506_09961.TwoWayIntegrality`):

- `Papers.arxiv_2506_09961.FlowAssignment`: pure-data assignment of real arc flows $f_{u, v}$.
- Constraints `(6)`–`(9)` and `(15)` (`GridLot.TwoWayFlowOrigin`, `GridLot.TwoWayFlowDest`,
  `GridLot.TwoWayFlowTail`, `GridLot.TwoWayFlowHead`, `GridLot.FlowNonneg`,
  `GridLot.TwoWayConnectivity`), and complete MIP feasibility (`GridLot.TwoWayMIPFeasible`
  with single-purpose `(1)` and `(3)`, alongside literal `GridLot.TwoWayMIPFeasibleLit`).
- Vanishing entrance outflow (`GridLot.outflow_entrance_eq_zero`, prose claim after `(15)`).
- Necessary and sufficient characterization of two-way flow feasibility via active-driveway
  reachability to the entrance (`GridLot.twoWayConnectivity_exists_iff_entranceConnected`) and
  existence of integer flows (`GridLot.twoWayConnectivity_exists_iff_exists_integral`) via
  `TauCeti.ExcessFlow.exists_mem_of_forall_cut`.

## Source correspondence

- Section 2.4 (`eq:floworigin`–`eq:flowhead`, `(6)`–`(9)`): `GridLot.TwoWayFlowOrigin`,
  `GridLot.TwoWayFlowDest`, `GridLot.TwoWayFlowTail`, `GridLot.TwoWayFlowHead`.
- Section 2.4 (`(10)`–`(15)`): `GridLot.stallCount` and `GridLot.FixedTwoWayDrive` /
  `GridLot.BinaryLayout` (imported from `Papers.arxiv_2506_09961.LotConstraints`),
  `GridLot.FlowNonneg`, `GridLot.TwoWayMIPFeasibleLit`, `GridLot.TwoWayMIPFeasible`.
- Section 2.4 prose after `(15)`: `GridLot.outflow_entrance_eq_zero`,
  `GridLot.twoWayConnectivity_exists_iff_entranceConnected`,
  `GridLot.twoWayConnectivity_exists_iff_exists_integral` (with total unimodularity and
  integer-hull exactness in `Papers.arxiv_2506_09961.TwoWayIntegrality`).

## Formalization Notes

Section 2.4 (`(10)`–`(15)`) cites `(3)–(9)`, omitting `(1)` by the same oversight discussed in
Section 2.2; `GridLot.TwoWayMIPFeasible` includes `GridLot.SinglePurpose` (`(1) ∧ (3)`), while
`GridLot.TwoWayMIPFeasibleLit` captures the literal text `(3)–(9), (11)–(15)`.
-/

public section

namespace Papers.arxiv_2506_09961

open Finset TauCeti Relation

/-! ### 1. Pure-data flow assignment and `TauCeti` network bridge -/

/-- Continuous arc-flow assignment `f_{u, v}` indexed over ordered pairs of grid cells. -/
@[ext]
structure FlowAssignment (μ ν : ℕ) where
  /-- Flow `f_{u, v}` along directed arc `(u, v)`. -/
  flow : (Fin μ × Fin ν) × (Fin μ × Fin ν) → ℝ

namespace GridLot

section Setup

variable {μ ν : ℕ} (L : GridLot μ ν)

/-- Incoming neighbor anchor set `D⁻¹_{u}` of valid driving anchors with an arc into `u` in
`G = (D, A)`. -/
@[expose] def driveInAdjSet (u : Fin μ × Fin ν) : Finset (Fin μ × Fin ν) :=
  Finset.univ.filter fun v ↦ L.driveDigraph.Adj v u

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.driveInAdjSet`. -/
lemma driveInAdjSet_def (u : Fin μ × Fin ν) :
    L.driveInAdjSet u = Finset.univ.filter fun v ↦ L.driveDigraph.Adj v u := rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.driveInAdjSet`. -/
@[simp] lemma mem_driveInAdjSet {L : GridLot μ ν} {u v : Fin μ × Fin ν} :
    v ∈ L.driveInAdjSet u ↔ L.driveDigraph.Adj v u := by
  simp [driveInAdjSet_def]

/-- Because `G` is bidirected, incoming neighbors coincide with outgoing neighbors:
`D⁻¹_{u} = D_{u}`. -/
lemma driveInAdjSet_eq_driveAdjSet (u : Fin μ × Fin ν) :
    L.driveInAdjSet u = L.driveAdjSet u := by
  ext v
  rw [mem_driveInAdjSet, ← mem_driveAdjSet (L := L) (u := v) (v := u), mem_driveAdjSet_comm]

/-- Default big-`M` bound `|D| - 1` used in capacity forcing constraints `(8)–(9)` and `(18)–(23)`.
-/
@[expose] def defaultBigM : ℝ :=
  (L.validDrive.card : ℝ) - 1

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.defaultBigM`. -/
lemma defaultBigM_def : L.defaultBigM = (L.validDrive.card : ℝ) - 1 := rfl

/-- If `(p, q) ∈ D`, then `1 ≤ |D|` and hence `0 ≤ |D| - 1 = L.defaultBigM`. -/
lemma defaultBigM_nonneg_of_entrance {L : GridLot μ ν} (h : L.entrance ∈ L.validDrive) :
    0 ≤ L.defaultBigM := by
  have hpos : 1 ≤ L.validDrive.card := Finset.card_pos.mpr ⟨L.entrance, h⟩
  have hreal : (1 : ℝ) ≤ L.validDrive.card := by exact_mod_cast hpos
  linarith [L.defaultBigM_def]

/-- Active driving anchors `{u ∈ D | y_{u} = 1}`. -/
@[expose] noncomputable def activeDriveSet (vars : LayoutAssignment μ ν) :
    Finset (Fin μ × Fin ν) :=
  L.validDrive.filter fun u ↦ vars.y u = 1

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.activeDriveSet`. -/
lemma activeDriveSet_def (vars : LayoutAssignment μ ν) :
    L.activeDriveSet vars = L.validDrive.filter fun u ↦ vars.y u = 1 := rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.activeDriveSet`. -/
@[simp] lemma mem_activeDriveSet {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {u : Fin μ × Fin ν} :
    u ∈ L.activeDriveSet vars ↔ u ∈ L.validDrive ∧ vars.y u = 1 := by
  simp [activeDriveSet_def]

/-- Sum of `vars.y` over `L.validDrive` equals `(L.activeDriveSet vars).card` on binary layouts. -/
lemma sum_validDrive_eq_card_active {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    (hb : L.BinaryLayout vars) :
    ∑ u ∈ L.validDrive, vars.y u = ((L.activeDriveSet vars).card : ℝ) := by
  classical
  calc
    ∑ u ∈ L.validDrive, vars.y u =
        ∑ u ∈ L.validDrive, if vars.y u = 1 then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rcases ((L.binaryLayout_def vars).mp hb).2.2 u hu with h0 | h1
      · simp [h0]
      · simp [h1]
    _ = ((L.validDrive.filter fun u ↦ vars.y u = 1).card : ℝ) := by simp
    _ = ((L.activeDriveSet vars).card : ℝ) := rfl

/-- Induced digraph on active driving anchors `D^{act} = {u ∈ D | y_{u} = 1}` over ambient
coordinates `Fin μ × Fin ν`. -/
@[expose] def activeDriveDigraph (vars : LayoutAssignment μ ν) : Digraph (Fin μ × Fin ν) where
  Adj u v := u ∈ L.activeDriveSet vars ∧ v ∈ L.activeDriveSet vars ∧ L.driveDigraph.Adj u v

/-- Adjacency characterization for `Papers.arxiv_2506_09961.GridLot.activeDriveDigraph`. -/
@[simp] lemma activeDriveDigraph_adj {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {u v : Fin μ × Fin ν} :
    (L.activeDriveDigraph vars).Adj u v ↔
      u ∈ L.activeDriveSet vars ∧ v ∈ L.activeDriveSet vars ∧ L.driveDigraph.Adj u v := Iff.rfl

/-- Two-way connectivity predicate: every active driving field has a directed path to `L.entrance`
within `L.activeDriveDigraph vars`. -/
def EntranceConnected (vars : LayoutAssignment μ ν) : Prop :=
  ∀ u ∈ L.activeDriveSet vars,
    ReflTransGen (L.activeDriveDigraph vars).Adj u L.entrance

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.EntranceConnected`. -/
lemma entranceConnected_def (vars : LayoutAssignment μ ν) :
    L.EntranceConnected vars ↔
      ∀ u ∈ L.activeDriveSet vars,
        ReflTransGen (L.activeDriveDigraph vars).Adj u L.entrance := Iff.rfl

end Setup

/-! ### 2. Two-way flow constraints `(6)`–`(9)` and `(15)` -/

section Constraints

variable {μ ν : ℕ} (L : GridLot μ ν) (vars : LayoutAssignment μ ν) (f : FlowAssignment μ ν)

/-- Flow conservation `(6)` (`eq:floworigin`): each driving cell `u ∈ D \ {(p, q)}` has net outflow
equal to `y_{u}`. -/
def TwoWayFlowOrigin : Prop :=
  ∀ u ∈ L.validDrive \ {L.entrance},
    (∑ v ∈ L.driveAdjSet u, f.flow (u, v)) -
      (∑ v ∈ L.driveInAdjSet u, f.flow (v, u)) = vars.y u

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.TwoWayFlowOrigin`. -/
lemma twoWayFlowOrigin_def :
    L.TwoWayFlowOrigin vars f ↔
      ∀ u ∈ L.validDrive \ {L.entrance},
        (∑ v ∈ L.driveAdjSet u, f.flow (u, v)) -
          (∑ v ∈ L.driveInAdjSet u, f.flow (v, u)) = vars.y u := Iff.rfl

/-- Entrance sink conservation `(7)` (`eq:flowdest`): total flow entering `(p, q)` equals
`∑_{u ∈ D} y_{u} - 1`. -/
def TwoWayFlowDest : Prop :=
  ∑ u ∈ L.driveInAdjSet L.entrance, f.flow (u, L.entrance) =
    (∑ u ∈ L.validDrive, vars.y u) - 1

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.TwoWayFlowDest`. -/
lemma twoWayFlowDest_def :
    L.TwoWayFlowDest vars f ↔
      ∑ u ∈ L.driveInAdjSet L.entrance, f.flow (u, L.entrance) =
        (∑ u ∈ L.validDrive, vars.y u) - 1 := Iff.rfl

/-- Tail forcing constraint `(8)` (`eq:flowtail`): `f_{u, v} ≤ M y_{u}` for every arc `(u, v) ∈ A`.
-/
def TwoWayFlowTail (M : ℝ := L.defaultBigM) : Prop :=
  ∀ e ∈ L.gridArcs, f.flow e ≤ M * vars.y e.1

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.TwoWayFlowTail`. -/
lemma twoWayFlowTail_def (M : ℝ := L.defaultBigM) :
    L.TwoWayFlowTail vars f M ↔ ∀ e ∈ L.gridArcs, f.flow e ≤ M * vars.y e.1 := Iff.rfl

/-- Head forcing constraint `(9)` (`eq:flowhead`): `f_{u, v} ≤ M y_{v}` for every arc `(u, v) ∈ A`.
-/
def TwoWayFlowHead (M : ℝ := L.defaultBigM) : Prop :=
  ∀ e ∈ L.gridArcs, f.flow e ≤ M * vars.y e.2

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.TwoWayFlowHead`. -/
lemma twoWayFlowHead_def (M : ℝ := L.defaultBigM) :
    L.TwoWayFlowHead vars f M ↔ ∀ e ∈ L.gridArcs, f.flow e ≤ M * vars.y e.2 := Iff.rfl

/-- Nonnegativity constraint `(15)` (`eq:flow var is continuous non negative`): `f_{u, v} ≥ 0` on
`A`. -/
def FlowNonneg : Prop :=
  ∀ e ∈ L.gridArcs, 0 ≤ f.flow e

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.FlowNonneg`. -/
lemma flowNonneg_def : L.FlowNonneg f ↔ ∀ e ∈ L.gridArcs, 0 ≤ f.flow e := Iff.rfl

/-- Combined two-way driveway flow connectivity constraints `(6)`–`(9)` and `(15)`. -/
def TwoWayConnectivity (M : ℝ := L.defaultBigM) : Prop :=
  L.TwoWayFlowOrigin vars f ∧ L.TwoWayFlowDest vars f ∧ L.TwoWayFlowTail vars f M ∧
    L.TwoWayFlowHead vars f M ∧ L.FlowNonneg f

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.TwoWayConnectivity`. -/
lemma twoWayConnectivity_def (M : ℝ := L.defaultBigM) :
    L.TwoWayConnectivity vars f M ↔
      L.TwoWayFlowOrigin vars f ∧ L.TwoWayFlowDest vars f ∧ L.TwoWayFlowTail vars f M ∧
        L.TwoWayFlowHead vars f M ∧ L.FlowNonneg f := Iff.rfl

/-- Literal two-way MIP feasibility from `(3)`–`(9)` and `(11)`–`(15)` (which omits `(1)`). -/
def TwoWayMIPFeasibleLit (M : ℝ := L.defaultBigM) : Prop :=
  L.SinglePurposeDisagg vars ∧ L.Accessible vars ∧ L.TwoWayConnectivity vars f M ∧
    L.FixedTwoWayDrive vars ∧ L.BinaryLayout vars

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.TwoWayMIPFeasibleLit`. -/
lemma twoWayMIPFeasibleLit_def (M : ℝ := L.defaultBigM) :
    L.TwoWayMIPFeasibleLit vars f M ↔
      L.SinglePurposeDisagg vars ∧ L.Accessible vars ∧ L.TwoWayConnectivity vars f M ∧
        L.FixedTwoWayDrive vars ∧ L.BinaryLayout vars := Iff.rfl

/-- Repaired two-way MIP feasibility `(1)`, `(3)`–`(9)`, and `(11)`–`(15)`. -/
def TwoWayMIPFeasible (M : ℝ := L.defaultBigM) : Prop :=
  L.SinglePurpose vars ∧ L.Accessible vars ∧ L.TwoWayConnectivity vars f M ∧
    L.FixedTwoWayDrive vars ∧ L.BinaryLayout vars

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.TwoWayMIPFeasible`. -/
lemma twoWayMIPFeasible_def (M : ℝ := L.defaultBigM) :
    L.TwoWayMIPFeasible vars f M ↔
      L.SinglePurpose vars ∧ L.Accessible vars ∧ L.TwoWayConnectivity vars f M ∧
        L.FixedTwoWayDrive vars ∧ L.BinaryLayout vars := Iff.rfl

/-- Sound two-way feasibility implies literal feasibility. -/
lemma TwoWayMIPFeasible.toLit {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f : FlowAssignment μ ν} {M : ℝ} (h : L.TwoWayMIPFeasible vars f M) :
    L.TwoWayMIPFeasibleLit vars f M :=
  ⟨((L.singlePurpose_def vars).mp h.1).2, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end Constraints

/-! ### 3. Zero outflow from entrance and inactive-arc vanishing -/

section Identities

variable {μ ν : ℕ}

/-- Telescoping flow identity: summing `outflow - inflow` over `D \ {(p, q)}` yields total
inflow into `(p, q)` minus total outflow from `(p, q)`. -/
theorem sum_sdiff_outflow_sub_inflow_eq (L : GridLot μ ν) (f : FlowAssignment μ ν) :
    ∑ u ∈ L.validDrive \ {L.entrance},
        ((∑ v ∈ L.driveAdjSet u, f.flow (u, v)) - ∑ v ∈ L.driveInAdjSet u, f.flow (v, u)) =
      (∑ u ∈ L.driveInAdjSet L.entrance, f.flow (u, L.entrance)) -
        ∑ v ∈ L.driveAdjSet L.entrance, f.flow (L.entrance, v) := by
  let flowMat : Fin μ × Fin ν → Fin μ × Fin ν → ℝ := fun u v ↦
    if L.driveDigraph.Adj u v then f.flow (u, v) else 0
  have hout : ∀ u, ∑ v ∈ L.driveAdjSet u, f.flow (u, v) = ∑ v : Fin μ × Fin ν, flowMat u v := by
    intro u
    rw [← Finset.sum_subset (Finset.subset_univ (L.driveAdjSet u))]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hadj : L.driveDigraph.Adj u v := mem_driveAdjSet.mp hv
      dsimp [flowMat]
      rw [ite_eq_left hadj]
    · intro v _ hv
      have hnot : ¬ L.driveDigraph.Adj u v := fun hadj ↦ hv (mem_driveAdjSet.mpr hadj)
      dsimp [flowMat]
      rw [ite_eq_right hnot]
  have hin : ∀ u, ∑ v ∈ L.driveInAdjSet u, f.flow (v, u) =
      ∑ v : Fin μ × Fin ν, flowMat v u := by
    intro u
    rw [← Finset.sum_subset (Finset.subset_univ (L.driveInAdjSet u))]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hadj : L.driveDigraph.Adj v u := mem_driveInAdjSet.mp hv
      dsimp [flowMat]
      rw [ite_eq_left hadj]
    · intro v _ hv
      have hnot : ¬ L.driveDigraph.Adj v u := fun hadj ↦ hv (mem_driveInAdjSet.mpr hadj)
      dsimp [flowMat]
      rw [ite_eq_right hnot]
  have hzero_col : ∀ u ∉ L.validDrive, ∑ v : Fin μ × Fin ν, flowMat u v = 0 := by
    intro u hu
    apply Finset.sum_eq_zero; intro v _
    dsimp [flowMat]
    rw [ite_eq_right fun hadj ↦ hu (driveDigraph_adj.mp hadj).1]
  have hzero_row : ∀ u ∉ L.validDrive, ∑ v : Fin μ × Fin ν, flowMat v u = 0 := by
    intro u hu
    apply Finset.sum_eq_zero; intro v _
    dsimp [flowMat]
    rw [ite_eq_right fun hadj ↦ hu (driveDigraph_adj.mp hadj).2.1]
  simp_rw [hout, hin]
  have hfull : ∑ u ∈ L.validDrive,
      ((∑ v : Fin μ × Fin ν, flowMat u v) - ∑ v : Fin μ × Fin ν, flowMat v u) = 0 := by
    calc
      ∑ u ∈ L.validDrive,
          ((∑ v : Fin μ × Fin ν, flowMat u v) - ∑ v : Fin μ × Fin ν, flowMat v u) =
        ∑ u : Fin μ × Fin ν,
          ((∑ v : Fin μ × Fin ν, flowMat u v) - ∑ v : Fin μ × Fin ν, flowMat v u) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
        rw [hzero_col u hu, hzero_row u hu, sub_self]
      _ = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_comm, sub_self]
  by_cases hent : L.entrance ∈ L.validDrive
  · have hsplit := Finset.add_sum_erase L.validDrive
      (fun u ↦ (∑ v, flowMat u v) - ∑ v, flowMat v u) hent
    have hsdiff : L.validDrive \ {L.entrance} = L.validDrive.erase L.entrance := by
      ext u; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
    rw [hsdiff]
    linarith
  · have hsdiff : L.validDrive \ {L.entrance} = L.validDrive := by
      ext u; simp only [Finset.mem_sdiff, Finset.mem_singleton, and_iff_left_iff_imp]
      intro hu heq; subst heq; exact hent hu
    rw [hsdiff, hfull, hzero_row L.entrance hent, hzero_col L.entrance hent, sub_self]

/-- Section 2.4 prose claim (after `(15)`): all arc
flows emerging from the entrance cell `(p, q)` are zero. -/
theorem outflow_entrance_eq_zero {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f : FlowAssignment μ ν} (hent : L.entrance ∈ L.validDrive)
    (hfix : L.FixedTwoWayDrive vars) (horig : L.TwoWayFlowOrigin vars f)
    (hdest : L.TwoWayFlowDest vars f) (hnn : L.FlowNonneg f) :
    ∀ v ∈ L.driveAdjSet L.entrance, f.flow (L.entrance, v) = 0 := by
  have hy_ent : vars.y L.entrance = 1 :=
    (L.fixedTwoWayDrive_def vars).mp hfix L.entrance
      (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hsum_eq :
      ∑ u ∈ L.validDrive \ {L.entrance},
          ((∑ v ∈ L.driveAdjSet u, f.flow (u, v)) - ∑ v ∈ L.driveInAdjSet u, f.flow (v, u)) =
        (∑ u ∈ L.validDrive, vars.y u) - 1 := by
    calc
      ∑ u ∈ L.validDrive \ {L.entrance},
          ((∑ v ∈ L.driveAdjSet u, f.flow (u, v)) - ∑ v ∈ L.driveInAdjSet u, f.flow (v, u)) =
        ∑ u ∈ L.validDrive \ {L.entrance}, vars.y u :=
          Finset.sum_congr rfl fun u hu ↦ horig u hu
      _ = (∑ u ∈ L.validDrive, vars.y u) - vars.y L.entrance := by
          have hsdiff : L.validDrive \ {L.entrance} = L.validDrive.erase L.entrance := by
            ext u; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
          rw [hsdiff]
          linarith [Finset.add_sum_erase L.validDrive vars.y hent]
      _ = (∑ u ∈ L.validDrive, vars.y u) - 1 := by rw [hy_ent]
  have hdest' : ∑ u ∈ L.driveInAdjSet L.entrance, f.flow (u, L.entrance) =
      (∑ u ∈ L.validDrive, vars.y u) - 1 := hdest
  have hzero_sum : ∑ v ∈ L.driveAdjSet L.entrance, f.flow (L.entrance, v) = 0 := by
    linarith [sum_sdiff_outflow_sub_inflow_eq L f, hdest']
  have hnonneg : ∀ v ∈ L.driveAdjSet L.entrance, 0 ≤ f.flow (L.entrance, v) := by
    intro v hv
    exact hnn (L.entrance, v) (mem_gridArcs.mpr (mem_driveAdjSet.mp hv))
  exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero_sum

/-- Any grid arc incident to an inactive driving cell carries zero flow. -/
theorem flow_eq_zero_of_notMem_active {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f : FlowAssignment μ ν} {M : ℝ} (hb : L.BinaryLayout vars)
    (hconn : L.TwoWayConnectivity vars f M) {u v : Fin μ × Fin ν} (huv : (u, v) ∈ L.gridArcs)
    (hinact : u ∉ L.activeDriveSet vars ∨ v ∉ L.activeDriveSet vars) :
    f.flow (u, v) = 0 := by
  have huD : u ∈ L.validDrive := (driveDigraph_adj.mp (mem_gridArcs.mp huv)).1
  have hvD : v ∈ L.validDrive := (driveDigraph_adj.mp (mem_gridArcs.mp huv)).2.1
  have hnn : 0 ≤ f.flow (u, v) := hconn.2.2.2.2 (u, v) huv
  rcases hinact with hu | hv
  · have hy0 : vars.y u = 0 := by
      rcases ((L.binaryLayout_def vars).mp hb).2.2 u huD with h0 | h1
      · exact h0
      · exact absurd (mem_activeDriveSet.mpr ⟨huD, h1⟩) hu
    have hle := hconn.2.2.1 (u, v) huv
    rw [hy0, mul_zero] at hle
    exact le_antisymm hle hnn
  · have hy0 : vars.y v = 0 := by
      rcases ((L.binaryLayout_def vars).mp hb).2.2 v hvD with h0 | h1
      · exact h0
      · exact absurd (mem_activeDriveSet.mpr ⟨hvD, h1⟩) hv
    have hle := hconn.2.2.2.1 (u, v) huv
    rw [hy0, mul_zero] at hle
    exact le_antisymm hle hnn

end Identities

/-! ### 4. `TauCeti` network flow bridge and exact connectivity equivalence -/

section ConnectivityEquivalence

variable {μ ν : ℕ} (L : GridLot μ ν)

/-- Restrict a `FlowAssignment μ ν` to a `TauCeti.Assignment L.driveDigraph.AdjHom ℝ`. -/
@[expose] def toGridAssignment (f : FlowAssignment μ ν) :
    TauCeti.Assignment L.driveDigraph.AdjHom ℝ :=
  fun u v _ ↦ f.flow (u, v)

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.toGridAssignment`. -/
lemma toGridAssignment_def (f : FlowAssignment μ ν) {u v : Fin μ × Fin ν}
    (e : L.driveDigraph.AdjHom u v) : L.toGridAssignment f e = f.flow (u, v) := rfl

/-- Excess of `L.toGridAssignment f` at `u` equals net inflow minus net outflow in `G = (D, A)`. -/
theorem excessAt_toGridAssignment (f : FlowAssignment μ ν) (u : Fin μ × Fin ν) :
    TauCeti.excessAt (L.toGridAssignment f) u =
      (∑ v ∈ L.driveInAdjSet u, f.flow (v, u)) - ∑ v ∈ L.driveAdjSet u, f.flow (u, v) := by
  have hin : ∑ v : Fin μ × Fin ν, ∑ e : L.driveDigraph.AdjHom v u, L.toGridAssignment f e =
      ∑ v ∈ L.driveInAdjSet u, f.flow (v, u) := by
    rw [← Finset.sum_subset (Finset.subset_univ (L.driveInAdjSet u))]
    · symm
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hadj : L.driveDigraph.Adj v u := mem_driveInAdjSet.mp hv
      have huniq : Unique (L.driveDigraph.AdjHom v u) := ⟨⟨⟨hadj⟩⟩, fun _ ↦ rfl⟩
      rw [Fintype.sum_unique]
      rfl
    · intro v _ hv
      have hnot : ¬ L.driveDigraph.Adj v u := fun hadj ↦ hv (mem_driveInAdjSet.mpr hadj)
      have hemp : IsEmpty (L.driveDigraph.AdjHom v u) := ⟨fun e ↦ hnot e.down⟩
      exact Fintype.sum_eq_zero _ fun e ↦ False.elim (hemp.false e)
  have hout : ∑ v : Fin μ × Fin ν, ∑ e : L.driveDigraph.AdjHom u v, L.toGridAssignment f e =
      ∑ v ∈ L.driveAdjSet u, f.flow (u, v) := by
    rw [← Finset.sum_subset (Finset.subset_univ (L.driveAdjSet u))]
    · symm
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hadj : L.driveDigraph.Adj u v := mem_driveAdjSet.mp hv
      have huniq : Unique (L.driveDigraph.AdjHom u v) := ⟨⟨⟨hadj⟩⟩, fun _ ↦ rfl⟩
      rw [Fintype.sum_unique]
      rfl
    · intro v _ hv
      have hnot : ¬ L.driveDigraph.Adj u v := fun hadj ↦ hv (mem_driveAdjSet.mpr hadj)
      have hemp : IsEmpty (L.driveDigraph.AdjHom u v) := ⟨fun e ↦ hnot e.down⟩
      exact Fintype.sum_eq_zero _ fun e ↦ False.elim (hemp.false e)
  rw [TauCeti.excessAt_def, hin, hout]

/-- Forward connectivity direction: any feasible two-way flow `(6)`–`(9), (15)` guarantees that
every active driving field has a directed path to the entrance in `activeDriveDigraph`. -/
theorem twoWayConnectivity_implies_entranceConnected {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {f : FlowAssignment μ ν} {M : ℝ}
    (hb : L.BinaryLayout vars) (hconn : L.TwoWayConnectivity vars f M) :
    L.EntranceConnected vars := by
  classical
  intro u hu
  by_contra hnot
  let S : Finset (Fin μ × Fin ν) :=
    (L.activeDriveSet vars).filter fun w ↦
      ¬ ReflTransGen (L.activeDriveDigraph vars).Adj w L.entrance
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨hu, hnot⟩
  have hS_ne : 0 < S.card := Finset.card_pos.mpr ⟨u, huS⟩
  have hS_no_ent : L.entrance ∉ S :=
    fun h ↦ (Finset.mem_filter.mp h).2 Relation.ReflTransGen.refl
  have hcut_eq : (∑ w ∈ S,
      ((∑ v ∈ L.driveAdjSet w, f.flow (w, v)) - ∑ v ∈ L.driveInAdjSet w, f.flow (v, w))) =
      arrowSum (L.toGridAssignment f) S Sᶜ - arrowSum (L.toGridAssignment f) Sᶜ S := by
    have hsum_neg : ∀ w ∈ S,
        ((∑ v ∈ L.driveAdjSet w, f.flow (w, v)) - ∑ v ∈ L.driveInAdjSet w, f.flow (v, w)) =
          - TauCeti.excessAt (L.toGridAssignment f) w := by
      intro w _; rw [excessAt_toGridAssignment]; ring
    rw [Finset.sum_congr rfl hsum_neg, Finset.sum_neg_distrib,
      TauCeti.sum_excessAt_eq_arrowSum_sub]
    ring
  have hlhs_pos : ∑ w ∈ S,
      ((∑ v ∈ L.driveAdjSet w, f.flow (w, v)) - ∑ v ∈ L.driveInAdjSet w, f.flow (v, w)) =
      (S.card : ℝ) := by
    calc
      ∑ w ∈ S, ((∑ v ∈ L.driveAdjSet w, f.flow (w, v)) - ∑ v ∈ L.driveInAdjSet w, f.flow (v, w)) =
          ∑ w ∈ S, vars.y w := by
        refine Finset.sum_congr rfl fun w hw ↦ hconn.1 w ?_
        have hw_act := (Finset.mem_filter.mp hw).1
        refine Finset.mem_sdiff.mpr ⟨(mem_activeDriveSet.mp hw_act).1, ?_⟩
        intro heq
        exact hS_no_ent (Finset.mem_singleton.mp heq ▸ hw)
      _ = ∑ _w ∈ S, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        exact (mem_activeDriveSet.mp (Finset.mem_filter.mp hw).1).2
      _ = (S.card : ℝ) := by simp
  have hout_zero : arrowSum (L.toGridAssignment f) S Sᶜ = 0 := by
    rw [TauCeti.arrowSum_def]
    refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb' ↦
      Finset.sum_eq_zero fun e _ ↦ ?_
    have ha_act := (Finset.mem_filter.mp ha).1
    have ha_no := (Finset.mem_filter.mp ha).2
    by_cases hb_act : b ∈ L.activeDriveSet vars
    · exfalso
      have hb_not_S : b ∉ S := Finset.mem_compl.mp hb'
      have hreach : ReflTransGen (L.activeDriveDigraph vars).Adj b L.entrance := by
        by_contra hr
        exact hb_not_S (Finset.mem_filter.mpr ⟨hb_act, hr⟩)
      exact ha_no (Relation.ReflTransGen.head ⟨ha_act, hb_act, e.down⟩ hreach)
    · rw [toGridAssignment_def]
      exact flow_eq_zero_of_notMem_active hb hconn (mem_gridArcs.mpr e.down) (Or.inr hb_act)
  have hin_nn : 0 ≤ arrowSum (L.toGridAssignment f) Sᶜ S := by
    refine TauCeti.arrowSum_nonneg ?_ Sᶜ S
    intro a b e
    exact hconn.2.2.2.2 (a, b) (mem_gridArcs.mpr e.down)
  have hS_real_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne
  linarith

/-- Helper cut-crossing lemma along `ReflTransGen` of `activeDriveDigraph`. -/
private lemma exists_arc_across_cut_of_reflTransGen {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {S : Finset (Fin μ × Fin ν)}
    {u v : Fin μ × Fin ν} (hreach : ReflTransGen (L.activeDriveDigraph vars).Adj u v)
    (hu : u ∉ S) (hv : v ∈ S) :
    ∃ a b, a ∉ S ∧ b ∈ S ∧ (L.activeDriveDigraph vars).Adj a b := by
  induction hreach with
  | refl => exact absurd hv hu
  | @tail y z hxy hyz ih =>
    by_cases hy : y ∈ S
    · exact ih hy
    · exact ⟨y, z, hy, hv, hyz⟩

private lemma twoWayExcess_balance {μ ν : ℕ} (L : GridLot μ ν) (vars : LayoutAssignment μ ν)
    (hent_act : L.entrance ∈ L.activeDriveSet vars) :
    let b : Fin μ × Fin ν → ℝ := fun u ↦
      if u = L.entrance then ((L.activeDriveSet vars).card : ℝ) - 1
      else if u ∈ L.activeDriveSet vars then -1 else 0
    ∑ u, b u = 0 := by
  intro b
  have hsplit : ∑ u : Fin μ × Fin ν, b u = ∑ u ∈ L.activeDriveSet vars, b u := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
    have hne : u ≠ L.entrance := fun h ↦ hu (h ▸ hent_act)
    dsimp [b]
    rw [ite_eq_right hne, ite_eq_right hu]
  rw [hsplit]
  have herase := Finset.add_sum_erase (L.activeDriveSet vars) b hent_act
  have hb_ent : b L.entrance = ((L.activeDriveSet vars).card : ℝ) - 1 := by simp [b]
  have hb_rest : ∑ u ∈ (L.activeDriveSet vars).erase L.entrance, b u =
      - (((L.activeDriveSet vars).card : ℝ) - 1) := by
    have hconst : ∀ u ∈ (L.activeDriveSet vars).erase L.entrance, b u = (-1 : ℝ) := by
      intro u hu
      have hmem := Finset.mem_erase.mp hu
      dsimp [b]
      rw [ite_eq_right hmem.1, ite_eq_left hmem.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one,
      Finset.card_erase_of_mem hent_act]
    have hpos : 1 ≤ (L.activeDriveSet vars).card := Finset.card_pos.mpr ⟨L.entrance, hent_act⟩
    rw [Nat.cast_sub hpos, Nat.cast_one]
  linarith

private lemma twoWayExcess_cut {μ ν : ℕ} {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    (hent : L.entrance ∈ L.validDrive) (hent_act : L.entrance ∈ L.activeDriveSet vars)
    (hconn : L.EntranceConnected vars) :
    let hi : TauCeti.Assignment L.driveDigraph.AdjHom ℝ := fun u v _ ↦
      if u ∈ L.activeDriveSet vars ∧ v ∈ L.activeDriveSet vars ∧ u ≠ L.entrance then
        L.defaultBigM else 0
    let b : Fin μ × Fin ν → ℝ := fun u ↦
      if u = L.entrance then ((L.activeDriveSet vars).card : ℝ) - 1
      else if u ∈ L.activeDriveSet vars then -1 else 0
    ∀ S : Finset (Fin μ × Fin ν),
      (∑ u ∈ S, b u) + TauCeti.arrowSum (0 : TauCeti.Assignment L.driveDigraph.AdjHom ℝ) S Sᶜ ≤
        TauCeti.arrowSum hi Sᶜ S := by
  intro hi b S
  have hM_nn : 0 ≤ L.defaultBigM := defaultBigM_nonneg_of_entrance hent
  have hhi_nn_edge : (0 : TauCeti.Assignment L.driveDigraph.AdjHom ℝ) ≤ hi := fun u v _ ↦ by
    dsimp [hi]; split_ifs <;> [exact hM_nn; exact le_rfl]
  have hlo0 : TauCeti.arrowSum (0 : TauCeti.Assignment L.driveDigraph.AdjHom ℝ) S Sᶜ = 0 := by
    simp [TauCeti.arrowSum_def]
  rw [hlo0, add_zero]
  have hhi_nn : 0 ≤ TauCeti.arrowSum hi Sᶜ S := TauCeti.arrowSum_nonneg hhi_nn_edge Sᶜ S
  by_cases hS_ent : L.entrance ∈ S
  · have hS_eq : ∑ u ∈ S, b u = ((L.activeDriveSet vars \ S).card : ℝ) := by
      have hsub : ∑ u ∈ S, b u = ∑ u ∈ S ∩ L.activeDriveSet vars, b u := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun u huS huI ↦ ?_
        have hu_not : u ∉ L.activeDriveSet vars := fun h ↦ huI (Finset.mem_inter.mpr ⟨huS, h⟩)
        have hne : u ≠ L.entrance := fun h ↦ hu_not (h ▸ hent_act)
        dsimp [b]
        rw [ite_eq_right hne, ite_eq_right hu_not]
      rw [hsub]
      have hent_inter : L.entrance ∈ S ∩ L.activeDriveSet vars :=
        Finset.mem_inter.mpr ⟨hS_ent, hent_act⟩
      have herase := Finset.add_sum_erase (S ∩ L.activeDriveSet vars) b hent_inter
      have hconst : ∀ u ∈ (S ∩ L.activeDriveSet vars).erase L.entrance, b u = (-1 : ℝ) := by
        intro u hu
        have hmem := Finset.mem_erase.mp hu
        dsimp [b]
        rw [ite_eq_right hmem.1, ite_eq_left (Finset.mem_inter.mp hmem.2).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one,
        Finset.card_erase_of_mem hent_inter] at herase
      have hb_ent : b L.entrance = ((L.activeDriveSet vars).card : ℝ) - 1 := by simp [b]
      have hpos : 1 ≤ (S ∩ L.activeDriveSet vars).card :=
        Finset.card_pos.mpr ⟨L.entrance, hent_inter⟩
      rw [hb_ent, Nat.cast_sub hpos, Nat.cast_one] at herase
      have hcard_sdiff : (L.activeDriveSet vars \ S).card + (S ∩ L.activeDriveSet vars).card =
          (L.activeDriveSet vars).card := by
        have := Finset.card_sdiff_add_card_inter (L.activeDriveSet vars) S
        rwa [Finset.inter_comm] at this
      have hreal : ((L.activeDriveSet vars \ S).card : ℝ) +
          ((S ∩ L.activeDriveSet vars).card : ℝ) = ((L.activeDriveSet vars).card : ℝ) := by
        exact_mod_cast hcard_sdiff
      linarith
    rw [hS_eq]
    by_cases hemp : (L.activeDriveSet vars \ S).Nonempty
    · obtain ⟨w, hw⟩ := hemp
      obtain ⟨hw_act, hw_notS⟩ := Finset.mem_sdiff.mp hw
      obtain ⟨a, c, ha_notS, hcS, hadj⟩ := exists_arc_across_cut_of_reflTransGen
        (hconn w hw_act) hw_notS hS_ent
      obtain ⟨ha_act, hc_act, hdig⟩ := (activeDriveDigraph_adj).mp hadj
      have ha_ne : a ≠ L.entrance := fun h ↦ ha_notS (h ▸ hS_ent)
      have harc_le : L.defaultBigM ≤ TauCeti.arrowSum hi Sᶜ S := by
        have heq : hi (⟨hdig⟩ : L.driveDigraph.AdjHom a c) = L.defaultBigM := by
          dsimp [hi]; exact ite_eq_left ⟨ha_act, hc_act, ha_ne⟩
        rw [← heq]
        exact TauCeti.apply_le_arrowSum hhi_nn_edge (Finset.mem_compl.mpr ha_notS) hcS ⟨hdig⟩
      have hcard_le : (L.activeDriveSet vars \ S).card ≤ L.validDrive.card - 1 := by
        have hsub : L.activeDriveSet vars \ S ⊆ L.validDrive.erase L.entrance := by
          intro x hx
          obtain ⟨hxD, hxs⟩ := Finset.mem_sdiff.mp hx
          exact Finset.mem_erase.mpr ⟨fun h ↦ hxs (h ▸ hS_ent), (mem_activeDriveSet.mp hxD).1⟩
        calc
          (L.activeDriveSet vars \ S).card ≤ (L.validDrive.erase L.entrance).card :=
            Finset.card_le_card hsub
          _ = L.validDrive.card - 1 := Finset.card_erase_of_mem hent
      have hposD : 1 ≤ L.validDrive.card := Finset.card_pos.mpr ⟨L.entrance, hent⟩
      have hcard_real : ((L.activeDriveSet vars \ S).card : ℝ) ≤ L.defaultBigM := by
        rw [defaultBigM_def]
        have : ((L.activeDriveSet vars \ S).card : ℝ) ≤ ((L.validDrive.card - 1 : ℕ) : ℝ) := by
          exact_mod_cast hcard_le
        rwa [Nat.cast_sub hposD, Nat.cast_one] at this
      exact hcard_real.trans harc_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero]
      exact hhi_nn
  · have hle0 : ∑ u ∈ S, b u ≤ 0 := by
      refine Finset.sum_nonpos fun u hu ↦ ?_
      have hne : u ≠ L.entrance := fun h ↦ hS_ent (h ▸ hu)
      dsimp [b]; rw [ite_eq_right hne]; split_ifs <;> norm_num
    exact hle0.trans hhi_nn

/-- Reverse connectivity direction via `TauCeti.ExcessFlow.exists_mem_of_forall_cut`: if every
active driving field has a directed path to `L.entrance` inside `activeDriveDigraph`, then for any
`M ≥ L.defaultBigM` there exists an integer flow assignment satisfying `(6)–(9)` and `(15)`. -/
theorem exists_integral_twoWayConnectivity_of_entranceConnected {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {M : ℝ} (hent : L.entrance ∈ L.validDrive)
    (hb : L.BinaryLayout vars) (hfix : L.FixedTwoWayDrive vars)
    (hconn : L.EntranceConnected vars) (hM : L.defaultBigM ≤ M) :
    ∃ f : FlowAssignment μ ν, (∀ e, ∃ n : ℤ, f.flow e = n) ∧
      L.TwoWayConnectivity vars f M := by
  classical
  have hy_ent : vars.y L.entrance = 1 :=
    (L.fixedTwoWayDrive_def vars).mp hfix L.entrance
      (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hent_act : L.entrance ∈ L.activeDriveSet vars := mem_activeDriveSet.mpr ⟨hent, hy_ent⟩
  have hM_nn : 0 ≤ L.defaultBigM := defaultBigM_nonneg_of_entrance hent
  let lo : TauCeti.Assignment L.driveDigraph.AdjHom ℝ := 0
  let hi : TauCeti.Assignment L.driveDigraph.AdjHom ℝ := fun u v _ ↦
    if u ∈ L.activeDriveSet vars ∧ v ∈ L.activeDriveSet vars ∧ u ≠ L.entrance then
      L.defaultBigM else 0
  let b : Fin μ × Fin ν → ℝ := fun u ↦
    if u = L.entrance then ((L.activeDriveSet vars).card : ℝ) - 1
    else if u ∈ L.activeDriveSet vars then -1 else 0
  have hlo : lo ≤ hi := fun u v _ ↦ by dsimp [lo, hi]; split_ifs <;> linarith
  have hbalance : ∑ u, b u = 0 := twoWayExcess_balance L vars hent_act
  have hcut : ∀ S : Finset (Fin μ × Fin ν),
      (∑ u ∈ S, b u) + TauCeti.arrowSum lo S Sᶜ ≤ TauCeti.arrowSum hi Sᶜ S :=
    twoWayExcess_cut hent hent_act hconn
  let H := AddSubgroup.zmultiples (1 : ℝ)
  have hloH : ∀ ⦃x y⦄ (e : L.driveDigraph.AdjHom x y), lo e ∈ H := fun _ _ _ ↦ H.zero_mem
  have hhiH : ∀ ⦃x y⦄ (e : L.driveDigraph.AdjHom x y), hi e ∈ H := fun x y _ ↦ by
    dsimp [hi]
    split_ifs
    · have : L.defaultBigM = (((L.validDrive.card : ℤ) - 1 : ℤ) : ℝ) := by
        simp [defaultBigM_def]
      rw [this]
      exact AddSubgroup.intCast_mem_zmultiples_one _
    · exact H.zero_mem
  have hbH : ∀ u, b u ∈ H := fun u ↦ by
    dsimp [b]
    split_ifs
    · have : ((L.activeDriveSet vars).card : ℝ) - 1 =
          ((((L.activeDriveSet vars).card : ℤ) - 1 : ℤ) : ℝ) := by simp
      rw [this]
      exact AddSubgroup.intCast_mem_zmultiples_one _
    · simpa using H.neg_mem (AddSubgroup.intCast_mem_zmultiples_one (1 : ℤ))
    · exact H.zero_mem
  obtain ⟨g, hg⟩ := TauCeti.ExcessFlow.exists_mem_of_forall_cut hlo hbalance hcut H hloH hhiH hbH
  let f : FlowAssignment μ ν :=
    { flow := fun e ↦ if h : L.driveDigraph.Adj e.1 e.2 then g.val ⟨h⟩ else 0 }
  have hgrid_eq : L.toGridAssignment f = g.val := by
    funext a c e; dsimp [toGridAssignment, f]; rw [dite_eq_left e.down]
  have hhi_le : ∀ {u v} (hadj : L.driveDigraph.Adj u v), hi ⟨hadj⟩ ≤ L.defaultBigM := fun _ ↦ by
    dsimp [hi]; split_ifs <;> [exact le_rfl; exact hM_nn]
  refine ⟨f, fun e ↦ ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · dsimp [f]; split_ifs with h
    · obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨h⟩)
      exact ⟨n, by simpa using hn.symm⟩
    · exact ⟨0, by simp⟩
  · intro u hu
    have hu_mem := (Finset.mem_sdiff.mp hu).1
    have hu_ne : u ≠ L.entrance := fun h ↦ (Finset.mem_sdiff.mp hu).2 (Finset.mem_singleton.mpr h)
    have hex_eq := g.excessAt_eq u
    rw [← hgrid_eq, excessAt_toGridAssignment] at hex_eq
    have hbu : b u = - vars.y u := by
      dsimp [b]; rw [ite_eq_right hu_ne]
      by_cases ha : u ∈ L.activeDriveSet vars
      · rw [ite_eq_left ha, (mem_activeDriveSet.mp ha).2]
      · rw [ite_eq_right ha]
        rcases ((L.binaryLayout_def vars).mp hb).2.2 u hu_mem with h0 | h1
        · simp [h0]
        · exact absurd (mem_activeDriveSet.mpr ⟨hu_mem, h1⟩) ha
    linarith
  · rw [twoWayFlowDest_def]
    have hex_eq := g.excessAt_eq L.entrance
    rw [← hgrid_eq, excessAt_toGridAssignment] at hex_eq
    have hout0 : ∑ v ∈ L.driveAdjSet L.entrance, f.flow (L.entrance, v) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hadj : L.driveDigraph.Adj L.entrance v := mem_driveAdjSet.mp hv
      have hi0 : hi ⟨hadj⟩ = 0 := by dsimp [hi]; exact ite_eq_right fun h ↦ h.2.2 rfl
      have hval0 : g.val ⟨hadj⟩ = 0 := le_antisymm
        (by simpa [hi0] using g.mem_Icc.2 _ _ ⟨hadj⟩) (g.mem_Icc.1 _ _ ⟨hadj⟩)
      dsimp [f]; rw [dite_eq_left hadj, hval0]
    have hbu : b L.entrance = (∑ u ∈ L.validDrive, vars.y u) - 1 := by
      simp [b, L.sum_validDrive_eq_card_active hb]
    linarith
  · rintro ⟨u, v⟩ huv
    have hadj : L.driveDigraph.Adj u v := mem_gridArcs.mp huv
    have huD : u ∈ L.validDrive := (driveDigraph_adj.mp hadj).1
    have hle := g.mem_Icc.2 _ _ ⟨hadj⟩
    have hf_eq : f.flow (u, v) = g.val ⟨hadj⟩ := by dsimp [f]; rw [dite_eq_left hadj]
    rw [hf_eq]
    rcases ((L.binaryLayout_def vars).mp hb).2.2 u huD with hu0 | hu1
    · have hu_not : u ∉ L.activeDriveSet vars := fun h ↦ by linarith [(mem_activeDriveSet.mp h).2]
      have hi0 : hi ⟨hadj⟩ = 0 := by dsimp [hi]; exact ite_eq_right fun h ↦ hu_not h.1
      rw [hu0, mul_zero]; linarith
    · rw [hu1, mul_one]; exact hle.trans ((hhi_le hadj).trans hM)
  · rintro ⟨u, v⟩ huv
    have hadj : L.driveDigraph.Adj u v := mem_gridArcs.mp huv
    have hvD : v ∈ L.validDrive := (driveDigraph_adj.mp hadj).2.1
    have hle := g.mem_Icc.2 _ _ ⟨hadj⟩
    have hf_eq : f.flow (u, v) = g.val ⟨hadj⟩ := by dsimp [f]; rw [dite_eq_left hadj]
    rw [hf_eq]
    rcases ((L.binaryLayout_def vars).mp hb).2.2 v hvD with hv0 | hv1
    · have hv_not : v ∉ L.activeDriveSet vars := fun h ↦ by linarith [(mem_activeDriveSet.mp h).2]
      have hi0 : hi ⟨hadj⟩ = 0 := by dsimp [hi]; exact ite_eq_right fun h ↦ hv_not h.2.1
      rw [hv0, mul_zero]; linarith
    · rw [hv1, mul_one]; exact hle.trans ((hhi_le hadj).trans hM)
  · rintro ⟨u, v⟩ huv
    have hadj : L.driveDigraph.Adj u v := mem_gridArcs.mp huv
    dsimp [f]; rw [dite_eq_left hadj]
    exact g.mem_Icc.1 _ _ ⟨hadj⟩

/-- Exact characterization of two-way flow feasibility on binary layouts (`L.entrance ∈ D`,
`(11)` holds, `M ≥ |D| - 1`): a nonnegative flow satisfying `(6)–(9)` exists if and only if
every active driving anchor has a directed path to `L.entrance` in `activeDriveDigraph`. -/
theorem twoWayConnectivity_exists_iff_entranceConnected {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {M : ℝ} (hent : L.entrance ∈ L.validDrive)
    (hb : L.BinaryLayout vars) (hfix : L.FixedTwoWayDrive vars) (hM : L.defaultBigM ≤ M) :
    (∃ f : FlowAssignment μ ν, L.TwoWayConnectivity vars f M) ↔ L.EntranceConnected vars :=
  ⟨fun ⟨_, hf⟩ ↦ twoWayConnectivity_implies_entranceConnected hb hf,
   fun hc ↦ let ⟨f, _, hf⟩ :=
     exists_integral_twoWayConnectivity_of_entranceConnected hent hb hfix hc hM; ⟨f, hf⟩⟩

/-- Existence of a real two-way flow satisfying `(6)–(9)` and `(15)` is equivalent to existence
of an integral flow satisfying `(6)–(9)` and `(15)`. -/
theorem twoWayConnectivity_exists_iff_exists_integral {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {M : ℝ} (hent : L.entrance ∈ L.validDrive)
    (hb : L.BinaryLayout vars) (hfix : L.FixedTwoWayDrive vars) (hM : L.defaultBigM ≤ M) :
    (∃ f : FlowAssignment μ ν, L.TwoWayConnectivity vars f M) ↔
      ∃ f : FlowAssignment μ ν, (∀ e, ∃ n : ℤ, f.flow e = n) ∧
        L.TwoWayConnectivity vars f M :=
  ⟨fun ⟨_, hf⟩ ↦ exists_integral_twoWayConnectivity_of_entranceConnected hent hb hfix
      (twoWayConnectivity_implies_entranceConnected hb hf) hM,
   fun ⟨f, _, hf⟩ ↦ ⟨f, hf⟩⟩

end ConnectivityEquivalence

end GridLot

end Papers.arxiv_2506_09961
