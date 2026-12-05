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

/-!
# Practical Considerations: Multiple Entrances and Exits

This module formalizes the multiple-entrance and multiple-exit formulations from Appendix B
(`sec:practical_considerations`, *Practical considerations*, *Multiple entrances and exits*,
formerly Appendix A in `v1`) of Thomas and Rambha (2026), *A Branch-and-Cut Algorithm for the
Optimal Design of Parking Lots with One-way and Two-way Lanes* (`arXiv:2506.09961v3`; turn
restrictions live in `Papers.arxiv_2506_09961.TurnRestrictions`):

- **Connected multi-terminal formulations**:
  `Papers.arxiv_2506_09961.GridLot.FixedMultiDrive`,
  `Papers.arxiv_2506_09961.GridLot.MultiConnectedTwoWay`, and
  `Papers.arxiv_2506_09961.GridLot.MultiConnectedOneWay`, together with reduction to
  single-terminal feasibility and mutual active-anchor reachability
  (`Papers.arxiv_2506_09961.GridLot.multiConnectedTwoWay_all_connected`,
  `Papers.arxiv_2506_09961.GridLot.multiConnectedOneWay_all_connected`).
- **Potentially disconnected two-way dummy-arc cut reduction**:
  `Papers.arxiv_2506_09961.GridLot.multiTwoWayDummyDigraph`,
  `Papers.arxiv_2506_09961.GridLot.multiTwoWayActiveDummyDigraph`,
  `Papers.arxiv_2506_09961.GridLot.MultiDisconnectedTwoWayVertexCut`, and exact equivalence
  with original terminal reachability
  (`Papers.arxiv_2506_09961.GridLot.multiTwoWayDummyVertexCut_iff_exists_terminal_path`).
- **Potentially disconnected one-way dummy-arc cut reduction**:
  `Papers.arxiv_2506_09961.GridLot.multiOneWayEntranceDummyDigraph`,
  `Papers.arxiv_2506_09961.GridLot.multiOneWayExitDummyDigraph`,
  `Papers.arxiv_2506_09961.GridLot.MultiDisconnectedOneWayCut`,
  `Papers.arxiv_2506_09961.GridLot.OneWayDummyEntranceCut`,
  `Papers.arxiv_2506_09961.GridLot.OneWayDummyExitCut`, and exact equivalences
  (`Papers.arxiv_2506_09961.GridLot.multiDisconnectedOneWayCut_iff_dummyCuts`,
  `Papers.arxiv_2506_09961.GridLot.multiOneWayDummy_connected_iff_exists_original`,
  `Papers.arxiv_2506_09961.GridLot.multiOneWayDummyCuts_iff_exists_original`).

## Main declarations

- `Papers.arxiv_2506_09961.GridLot.FixedMultiDrive`,
  `Papers.arxiv_2506_09961.GridLot.MultiConnectedTwoWay`,
  `Papers.arxiv_2506_09961.GridLot.MultiConnectedOneWay`
- `Papers.arxiv_2506_09961.GridLot.multiTwoWayDummyDigraph`,
  `Papers.arxiv_2506_09961.GridLot.multiTwoWayActiveDummyDigraph`,
  `Papers.arxiv_2506_09961.GridLot.MultiDisconnectedTwoWayVertexCut`,
  `Papers.arxiv_2506_09961.GridLot.multiTwoWayDummyVertexCut_iff_exists_terminal_path`
- `Papers.arxiv_2506_09961.GridLot.multiOneWayEntranceDummyDigraph`,
  `Papers.arxiv_2506_09961.GridLot.multiOneWayExitDummyDigraph`,
  `Papers.arxiv_2506_09961.GridLot.MultiDisconnectedOneWayCut`,
  `Papers.arxiv_2506_09961.GridLot.OneWayDummyEntranceCut`,
  `Papers.arxiv_2506_09961.GridLot.OneWayDummyExitCut`,
  `Papers.arxiv_2506_09961.GridLot.multiDisconnectedOneWayCut_iff_dummyCuts`,
  `Papers.arxiv_2506_09961.GridLot.multiOneWayDummy_connected_iff_exists_original`,
  `Papers.arxiv_2506_09961.GridLot.multiOneWayDummyCuts_iff_exists_original`

## Source correspondence

- Appendix B (`sec:practical_considerations`, formerly Appendix A in `v1`, *Multiple entrances and
  exits*, `main_v3.tex:1638–1662`):
  `GridLot.FixedMultiDrive`, `GridLot.MultiConnectedTwoWay`, `GridLot.MultiConnectedOneWay`,
  `GridLot.MultiDisconnectedTwoWayVertexCut`,
  `GridLot.multiTwoWayDummyVertexCut_iff_exists_terminal_path`,
  `GridLot.MultiDisconnectedOneWayCut`, `GridLot.OneWayDummyEntranceCut`,
  `GridLot.OneWayDummyExitCut`, `GridLot.multiOneWayDummy_connected_iff_exists_original`,
  `GridLot.multiOneWayDummyCuts_iff_exists_original`.

## Formalization Notes

None.
-/

public section

open Finset Relation

namespace Papers.arxiv_2506_09961

namespace GridLot

section MultiEntrancesExits

variable {μ ν : ℕ} (L : GridLot μ ν)

/-- Multi-terminal driveway anchor fixing: `y_{u} = 1` for every existing driveway `u ∈ Q`, every
entrance `u ∈ entrances`, and every exit `u ∈ exits`. -/
def FixedMultiDrive (vars : LayoutAssignment μ ν)
    (entrances exits : Finset (Fin μ × Fin ν)) : Prop :=
  ∀ u ∈ L.existingDrive ∪ entrances ∪ exits, vars.y u = 1

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.FixedMultiDrive`. -/
lemma fixedMultiDrive_def (vars : LayoutAssignment μ ν)
    (entrances exits : Finset (Fin μ × Fin ν)) :
    L.FixedMultiDrive vars entrances exits ↔
      ∀ u ∈ L.existingDrive ∪ entrances ∪ exits, vars.y u = 1 := Iff.rfl

/-- Connected multiple-entrance/exit two-way MIP formulation (Appendix B,
`sec:practical_considerations`, approach `(1)`, `main_v3.tex:1639`; formerly Appendix A in `v1`):
activates all anchors in `entrances ∪ exits` alongside `Q` and enforces standard single-entrance
two-way feasibility anchored at `L.entrance ∈ entrances ∪ exits`. -/
def MultiConnectedTwoWay (vars : LayoutAssignment μ ν) (f : FlowAssignment μ ν)
    (entrances exits : Finset (Fin μ × Fin ν)) (M : ℝ := L.defaultBigM) : Prop :=
  L.SinglePurpose vars ∧ L.Accessible vars ∧ L.TwoWayConnectivity vars f M ∧
    L.FixedMultiDrive vars entrances exits ∧ L.BinaryLayout vars ∧
    L.entrance ∈ entrances ∪ exits

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.MultiConnectedTwoWay`. -/
lemma multiConnectedTwoWay_def (vars : LayoutAssignment μ ν) (f : FlowAssignment μ ν)
    (entrances exits : Finset (Fin μ × Fin ν)) (M : ℝ := L.defaultBigM) :
    L.MultiConnectedTwoWay vars f entrances exits M ↔
      L.SinglePurpose vars ∧ L.Accessible vars ∧ L.TwoWayConnectivity vars f M ∧
        L.FixedMultiDrive vars entrances exits ∧ L.BinaryLayout vars ∧
        L.entrance ∈ entrances ∪ exits := Iff.rfl

/-- Connected multiple-entrance/exit two-way feasibility implies single-entrance fixing `(11)`. -/
theorem MultiConnectedTwoWay.implies_fixedTwoWayDrive {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {f : FlowAssignment μ ν}
    {entrances exits : Finset (Fin μ × Fin ν)} {M : ℝ}
    (h : L.MultiConnectedTwoWay vars f entrances exits M) :
    L.FixedTwoWayDrive vars := by
  refine (L.fixedTwoWayDrive_def vars).mpr fun a ha ↦ ?_
  rcases Finset.mem_union.mp ha with hQ | hE
  · exact h.2.2.2.1 a (Finset.mem_union_left _ (Finset.mem_union_left _ hQ))
  · rw [Finset.mem_singleton.mp hE]
    rcases Finset.mem_union.mp h.2.2.2.2.2 with h1 | h2
    · exact h.2.2.2.1 _ (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
    · exact h.2.2.2.1 _ (Finset.mem_union_right _ h2)

/-- Connected multiple-entrance/exit two-way feasibility implies `L.TwoWayMIPFeasible vars f M`.
-/
theorem MultiConnectedTwoWay.toTwoWayMIPFeasible {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {f : FlowAssignment μ ν}
    {entrances exits : Finset (Fin μ × Fin ν)} {M : ℝ}
    (h : L.MultiConnectedTwoWay vars f entrances exits M) :
    L.TwoWayMIPFeasible vars f M :=
  (L.twoWayMIPFeasible_def vars f M).mpr
    ⟨h.1, h.2.1, h.2.2.1, h.implies_fixedTwoWayDrive, h.2.2.2.2.1⟩

private lemma reflTransGen_activeDrive_symm_ext {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {a b : Fin μ × Fin ν} (hp : ReflTransGen (L.activeDriveDigraph vars).Adj a b) :
    ReflTransGen (L.activeDriveDigraph vars).Adj b a := by
  induction hp with
  | refl => exact ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨ha_act, hb_act, hdig⟩ := activeDriveDigraph_adj.mp hab
    exact ReflTransGen.head
      (activeDriveDigraph_adj.mpr ⟨hb_act, ha_act, L.isSymmetric_driveDigraph hdig⟩) ih

/-- In the connected multi-terminal two-way formulation, every active driving anchor and every
terminal `t ∈ entrances ∪ exits` is mutually path-connected to `L.entrance` in
`L.activeDriveDigraph vars`. -/
theorem multiConnectedTwoWay_all_connected {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {f : FlowAssignment μ ν}
    {entrances exits : Finset (Fin μ × Fin ν)} {M : ℝ}
    (hterm : entrances ∪ exits ⊆ L.validDrive)
    (h : L.MultiConnectedTwoWay vars f entrances exits M) :
    (∀ u ∈ L.activeDriveSet vars,
      ReflTransGen (L.activeDriveDigraph vars).Adj u L.entrance ∧
        ReflTransGen (L.activeDriveDigraph vars).Adj L.entrance u) ∧
    (∀ t ∈ entrances ∪ exits,
      ReflTransGen (L.activeDriveDigraph vars).Adj t L.entrance ∧
        ReflTransGen (L.activeDriveDigraph vars).Adj L.entrance t) := by
  have hconn := (L.entranceConnected_def vars).mp
    (twoWayConnectivity_implies_entranceConnected h.2.2.2.2.1 h.2.2.1)
  have hact : ∀ u ∈ L.activeDriveSet vars,
      ReflTransGen (L.activeDriveDigraph vars).Adj u L.entrance ∧
        ReflTransGen (L.activeDriveDigraph vars).Adj L.entrance u := fun u hu ↦
    ⟨hconn u hu, reflTransGen_activeDrive_symm_ext (hconn u hu)⟩
  refine ⟨hact, fun t ht ↦ hact t (mem_activeDriveSet.mpr ⟨hterm ht, ?_⟩)⟩
  rcases Finset.mem_union.mp ht with h1 | h2
  · exact h.2.2.2.1 t (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
  · exact h.2.2.2.1 t (Finset.mem_union_right _ h2)

/-- Connected multiple-entrance/exit one-way MIP formulation (Appendix B,
`sec:practical_considerations`, approach `(1)`, `main_v3.tex:1639`; formerly Appendix A in `v1`):
activates all anchors in `entrances ∪ exits` alongside `Q` and enforces standard single-terminal
one-way feasibility anchored at `L.entrance ∈ entrances` and `L.exit ∈ exits`. -/
def MultiConnectedOneWay (vars : LayoutAssignment μ ν) (f g : FlowAssignment μ ν)
    (z : DirectionAssignment μ ν) (entrances exits : Finset (Fin μ × Fin ν))
    (M : ℝ := L.defaultBigM) : Prop :=
  L.SinglePurpose vars ∧ L.Accessible vars ∧ L.OneWayConnectivity vars f g z M ∧
    L.FixedMultiDrive vars entrances exits ∧ L.BinaryLayout vars ∧
    L.entrance ∈ entrances ∧ L.exit ∈ exits

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.MultiConnectedOneWay`. -/
lemma multiConnectedOneWay_def (vars : LayoutAssignment μ ν) (f g : FlowAssignment μ ν)
    (z : DirectionAssignment μ ν) (entrances exits : Finset (Fin μ × Fin ν))
    (M : ℝ := L.defaultBigM) :
    L.MultiConnectedOneWay vars f g z entrances exits M ↔
      L.SinglePurpose vars ∧ L.Accessible vars ∧ L.OneWayConnectivity vars f g z M ∧
        L.FixedMultiDrive vars entrances exits ∧ L.BinaryLayout vars ∧
        L.entrance ∈ entrances ∧ L.exit ∈ exits := Iff.rfl

/-- Connected multiple-entrance/exit one-way feasibility implies single-terminal fixing `(27)`. -/
theorem MultiConnectedOneWay.implies_fixedOneWayDrive {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {f g : FlowAssignment μ ν}
    {z : DirectionAssignment μ ν} {entrances exits : Finset (Fin μ × Fin ν)} {M : ℝ}
    (h : L.MultiConnectedOneWay vars f g z entrances exits M) :
    L.FixedOneWayDrive vars := by
  refine (L.fixedOneWayDrive_def vars).mpr fun a ha ↦ ?_
  rcases Finset.mem_union.mp ha with hQ | hE
  · exact h.2.2.2.1 a (Finset.mem_union_left _ (Finset.mem_union_left _ hQ))
  · rcases Finset.mem_insert.mp hE with rfl | hEx
    · exact h.2.2.2.1 _ (Finset.mem_union_left _ (Finset.mem_union_right _ h.2.2.2.2.2.1))
    · rw [Finset.mem_singleton.mp hEx]
      exact h.2.2.2.1 _ (Finset.mem_union_right _ h.2.2.2.2.2.2)

/-- Connected multiple-entrance/exit one-way feasibility implies `L.OneWayMIPFeasible`. -/
theorem MultiConnectedOneWay.toOneWayMIPFeasible {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {f g : FlowAssignment μ ν}
    {z : DirectionAssignment μ ν} {entrances exits : Finset (Fin μ × Fin ν)} {M : ℝ}
    (h : L.MultiConnectedOneWay vars f g z entrances exits M) :
    L.OneWayMIPFeasible vars f g z M :=
  (L.oneWayMIPFeasible_def vars f g z M).mpr
    ⟨h.1, h.2.1, h.2.2.1, h.implies_fixedOneWayDrive, h.2.2.2.2.1⟩

/-- In the connected multi-terminal one-way formulation, every active driving anchor and every
terminal `t ∈ entrances ∪ exits` reaches `L.entrance` and is reached from `L.exit` in
`L.zActiveDigraph z`. -/
theorem multiConnectedOneWay_all_connected {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {f g : FlowAssignment μ ν}
    {z : DirectionAssignment μ ν} {entrances exits : Finset (Fin μ × Fin ν)} {M : ℝ}
    (hterm : entrances ∪ exits ⊆ L.validDrive)
    (h : L.MultiConnectedOneWay vars f g z entrances exits M) :
    (∀ u ∈ L.activeDriveSet vars,
      ReflTransGen (L.zActiveDigraph z).Adj u L.entrance ∧
        ReflTransGen (L.zActiveDigraph z).Adj L.exit u) ∧
    (∀ t ∈ entrances ∪ exits,
      ReflTransGen (L.zActiveDigraph z).Adj t L.entrance ∧
        ReflTransGen (L.zActiveDigraph z).Adj L.exit t) := by
  have hconn := (L.oneWayDirectedConnected_def vars z).mp
    (oneWayConnectivity_implies_directedConnected h.2.2.2.2.1 h.2.2.1)
  refine ⟨hconn, fun t ht ↦ hconn t (mem_activeDriveSet.mpr ⟨hterm ht, ?_⟩)⟩
  rcases Finset.mem_union.mp ht with h1 | h2
  · exact h.2.2.2.1 t (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
  · exact h.2.2.2.1 t (Finset.mem_union_right _ h2)

/-- Augmented bidirected digraph obtained from `L.driveDigraph` by adding dummy arcs between
distinct valid terminals in `terminals`. -/
@[expose] def multiTwoWayDummyDigraph (terminals : Finset (Fin μ × Fin ν)) :
    Digraph (Fin μ × Fin ν) where
  Adj u v := L.driveDigraph.Adj u v ∨
    (u ∈ terminals ∧ v ∈ terminals ∧ u ≠ v ∧ u ∈ L.validDrive ∧ v ∈ L.validDrive)

/-- Adjacency characterization for
`Papers.arxiv_2506_09961.GridLot.multiTwoWayDummyDigraph`. -/
@[simp] lemma multiTwoWayDummyDigraph_adj {L : GridLot μ ν}
    {terminals : Finset (Fin μ × Fin ν)} {u v : Fin μ × Fin ν} :
    (L.multiTwoWayDummyDigraph terminals).Adj u v ↔
      L.driveDigraph.Adj u v ∨
        (u ∈ terminals ∧ v ∈ terminals ∧ u ≠ v ∧ u ∈ L.validDrive ∧ v ∈ L.validDrive) :=
  Iff.rfl

private lemma multiTwoWayDummyDigraph_symm {L : GridLot μ ν}
    {terminals : Finset (Fin μ × Fin ν)} {u v : Fin μ × Fin ν}
    (h : (L.multiTwoWayDummyDigraph terminals).Adj u v) :
    (L.multiTwoWayDummyDigraph terminals).Adj v u := by
  rcases h with hdig | ⟨hu, hv, hne, huD, hvD⟩
  · exact Or.inl (L.isSymmetric_driveDigraph hdig)
  · exact Or.inr ⟨hv, hu, hne.symm, hvD, huD⟩

private lemma mem_validDrive_of_multiTwoWayDummyDigraph_adj {L : GridLot μ ν}
    {terminals : Finset (Fin μ × Fin ν)} {u v : Fin μ × Fin ν}
    (h : (L.multiTwoWayDummyDigraph terminals).Adj u v) :
    u ∈ L.validDrive ∧ v ∈ L.validDrive := by
  rcases h with hdig | ⟨_, _, _, huD, hvD⟩
  · exact ⟨(driveDigraph_adj.mp hdig).1, (driveDigraph_adj.mp hdig).2.1⟩
  · exact ⟨huD, hvD⟩

/-- Active-anchor induced subgraph of `L.multiTwoWayDummyDigraph terminals`. -/
@[expose] def multiTwoWayActiveDummyDigraph (vars : LayoutAssignment μ ν)
    (terminals : Finset (Fin μ × Fin ν)) : Digraph (Fin μ × Fin ν) where
  Adj u v := u ∈ L.activeDriveSet vars ∧ v ∈ L.activeDriveSet vars ∧
    (L.multiTwoWayDummyDigraph terminals).Adj u v

/-- Adjacency characterization for
`Papers.arxiv_2506_09961.GridLot.multiTwoWayActiveDummyDigraph`. -/
@[simp] lemma multiTwoWayActiveDummyDigraph_adj {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {terminals : Finset (Fin μ × Fin ν)} {u v : Fin μ × Fin ν} :
    (L.multiTwoWayActiveDummyDigraph vars terminals).Adj u v ↔
      u ∈ L.activeDriveSet vars ∧ v ∈ L.activeDriveSet vars ∧
        (L.multiTwoWayDummyDigraph terminals).Adj u v := Iff.rfl

private lemma reflTransGen_activeDummy_symm {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {terminals : Finset (Fin μ × Fin ν)} {a b : Fin μ × Fin ν}
    (hp : ReflTransGen (L.multiTwoWayActiveDummyDigraph vars terminals).Adj a b) :
    ReflTransGen (L.multiTwoWayActiveDummyDigraph vars terminals).Adj b a := by
  induction hp with
  | refl => exact ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨ha_act, hb_act, hdum⟩ := multiTwoWayActiveDummyDigraph_adj.mp hab
    exact ReflTransGen.head
      (multiTwoWayActiveDummyDigraph_adj.mpr
        ⟨hb_act, ha_act, multiTwoWayDummyDigraph_symm hdum⟩) ih

/-- Reachability from `L.entrance` to `u` in `L.multiTwoWayDummyDigraph terminals` avoiding `V`. -/
def twoWayDummyReachAvoiding (terminals V : Finset (Fin μ × Fin ν))
    (u : Fin μ × Fin ν) : Prop :=
  L.entrance ∉ V ∧
    ReflTransGen
      (fun a b ↦ a ∉ V ∧ b ∉ V ∧ (L.multiTwoWayDummyDigraph terminals).Adj a b)
      L.entrance u

/-- Definitional unfolding of
`Papers.arxiv_2506_09961.GridLot.twoWayDummyReachAvoiding`. -/
lemma twoWayDummyReachAvoiding_def (terminals V : Finset (Fin μ × Fin ν))
    (u : Fin μ × Fin ν) :
    L.twoWayDummyReachAvoiding terminals V u ↔
      L.entrance ∉ V ∧
        ReflTransGen
          (fun a b ↦ a ∉ V ∧ b ∉ V ∧ (L.multiTwoWayDummyDigraph terminals).Adj a b)
          L.entrance u := Iff.rfl

/-- Partition side containing `L.entrance` for the dummy-arc two-way vertex separator `V`. -/
@[expose] noncomputable def twoWayDummyPartitionSide (terminals V : Finset (Fin μ × Fin ν)) :
    Finset (Fin μ × Fin ν) := by
  classical
  exact L.validDrive.filter fun u ↦ L.twoWayDummyReachAvoiding terminals V u

/-- Definitional unfolding of
`Papers.arxiv_2506_09961.GridLot.twoWayDummyPartitionSide`. -/
lemma twoWayDummyPartitionSide_def (terminals V : Finset (Fin μ × Fin ν)) :
    L.twoWayDummyPartitionSide terminals V =
      by classical
        exact L.validDrive.filter fun u ↦ L.twoWayDummyReachAvoiding terminals V u := rfl

/-- Membership characterization for
`Papers.arxiv_2506_09961.GridLot.twoWayDummyPartitionSide`. -/
@[simp] lemma mem_twoWayDummyPartitionSide {L : GridLot μ ν}
    {terminals V : Finset (Fin μ × Fin ν)} {u : Fin μ × Fin ν} :
    u ∈ L.twoWayDummyPartitionSide terminals V ↔
      u ∈ L.validDrive ∧ L.twoWayDummyReachAvoiding terminals V u := by
  classical
  simp [twoWayDummyPartitionSide]

/-- Partition complement `D \ (side ∪ V)` for the dummy-arc two-way vertex separator `V`. -/
@[expose] noncomputable def twoWayDummyPartitionComp (terminals V : Finset (Fin μ × Fin ν)) :
    Finset (Fin μ × Fin ν) :=
  L.validDrive \ (L.twoWayDummyPartitionSide terminals V ∪ V)

/-- Definitional unfolding of
`Papers.arxiv_2506_09961.GridLot.twoWayDummyPartitionComp`. -/
lemma twoWayDummyPartitionComp_def (terminals V : Finset (Fin μ × Fin ν)) :
    L.twoWayDummyPartitionComp terminals V =
      L.validDrive \ (L.twoWayDummyPartitionSide terminals V ∪ V) := rfl

/-- Membership characterization for
`Papers.arxiv_2506_09961.GridLot.twoWayDummyPartitionComp`. -/
@[simp] lemma mem_twoWayDummyPartitionComp {L : GridLot μ ν}
    {terminals V : Finset (Fin μ × Fin ν)} {u : Fin μ × Fin ν} :
    u ∈ L.twoWayDummyPartitionComp terminals V ↔
      u ∈ L.validDrive ∧ u ∉ L.twoWayDummyPartitionSide terminals V ∧ u ∉ V := by
  rw [twoWayDummyPartitionComp_def, Finset.mem_sdiff, Finset.mem_union, not_or]

/-- Vertex-cut connectivity constraint on `L.multiTwoWayDummyDigraph terminals`: allows
disconnected lot components provided each active driving field connects to some terminal. -/
def MultiDisconnectedTwoWayVertexCut (vars : LayoutAssignment μ ν)
    (terminals : Finset (Fin μ × Fin ν)) : Prop :=
  ∀ V : Finset (Fin μ × Fin ν), L.IsTwoWayVertexSep V →
    ∀ u ∈ L.twoWayDummyPartitionComp terminals V, vars.y u ≤ ∑ v ∈ V, vars.y v

/-- Definitional unfolding of
`Papers.arxiv_2506_09961.GridLot.MultiDisconnectedTwoWayVertexCut`. -/
lemma multiDisconnectedTwoWayVertexCut_def (vars : LayoutAssignment μ ν)
    (terminals : Finset (Fin μ × Fin ν)) :
    L.MultiDisconnectedTwoWayVertexCut vars terminals ↔
      ∀ V : Finset (Fin μ × Fin ν), L.IsTwoWayVertexSep V →
        ∀ u ∈ L.twoWayDummyPartitionComp terminals V, vars.y u ≤ ∑ v ∈ V, vars.y v :=
  Iff.rfl

/-- Exact equivalence for potentially disconnected two-way multiple-terminal layouts (Appendix B,
`sec:practical_considerations`, `main_v3.tex:1662`, formerly Appendix A in `v1`): on binary layouts
with active terminals `terminals ⊆ D` containing `L.entrance`, the dummy-arc vertex-cut constraints
hold if and only if every active driving anchor reaches `L.entrance` in
`multiTwoWayActiveDummyDigraph`, if and only if every active driving anchor has an original active
path in `activeDriveDigraph` to at least one terminal `t ∈ terminals`. -/
theorem multiTwoWayDummyVertexCut_iff_exists_terminal_path {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {terminals : Finset (Fin μ × Fin ν)}
    (hterm : terminals ⊆ L.validDrive) (hent : L.entrance ∈ terminals)
    (hb : L.BinaryLayout vars) (hact : ∀ t ∈ terminals, vars.y t = 1) :
    (L.MultiDisconnectedTwoWayVertexCut vars terminals ↔
      ∀ u ∈ L.activeDriveSet vars,
        ReflTransGen (L.multiTwoWayActiveDummyDigraph vars terminals).Adj u L.entrance) ∧
    ((∀ u ∈ L.activeDriveSet vars,
        ReflTransGen (L.multiTwoWayActiveDummyDigraph vars terminals).Adj u L.entrance) ↔
      ∀ u ∈ L.activeDriveSet vars,
        ∃ t ∈ terminals, ReflTransGen (L.activeDriveDigraph vars).Adj u t) := by
  have hentD : L.entrance ∈ L.validDrive := hterm hent
  have hy_ent : vars.y L.entrance = 1 := hact L.entrance hent
  have hent_act : L.entrance ∈ L.activeDriveSet vars := mem_activeDriveSet.mpr ⟨hentD, hy_ent⟩
  have hb_bin := ((L.binaryLayout_def vars).mp hb).2.2
  have hnn := ((L.nonnegLayout_def vars).mp hb.nonneg).2.2
  constructor
  · constructor
    · intro hcut u hu
      by_contra hnot
      let V : Finset (Fin μ × Fin ν) := L.validDrive \ L.activeDriveSet vars
      have hV_sep : L.IsTwoWayVertexSep V := (L.isTwoWayVertexSep_def V).mpr
        ⟨Finset.sdiff_subset, fun hv ↦ (Finset.mem_sdiff.mp hv).2 hent_act⟩
      have huD : u ∈ L.validDrive := (mem_activeDriveSet.mp hu).1
      have hu_not_side : u ∉ L.twoWayDummyPartitionSide terminals V := by
        intro hside
        obtain ⟨_, _, hp⟩ := mem_twoWayDummyPartitionSide.mp hside
        have lift : ∀ {x}, ReflTransGen
            (fun a b ↦ a ∉ V ∧ b ∉ V ∧ (L.multiTwoWayDummyDigraph terminals).Adj a b)
            L.entrance x →
            ReflTransGen (L.multiTwoWayActiveDummyDigraph vars terminals).Adj L.entrance x := by
          intro x hx
          induction hx with
          | refl => exact ReflTransGen.refl
          | @tail a b _ hab ih =>
            obtain ⟨haD, hbD⟩ := mem_validDrive_of_multiTwoWayDummyDigraph_adj hab.2.2
            exact ReflTransGen.tail ih (multiTwoWayActiveDummyDigraph_adj.mpr
              ⟨by by_contra h0; exact hab.1 (Finset.mem_sdiff.mpr ⟨haD, h0⟩),
               by by_contra h0; exact hab.2.1 (Finset.mem_sdiff.mpr ⟨hbD, h0⟩), hab.2.2⟩)
        exact hnot (reflTransGen_activeDummy_symm (lift hp))
      have hle := hcut V hV_sep u (mem_twoWayDummyPartitionComp.mpr
        ⟨huD, hu_not_side, fun hv ↦ (Finset.mem_sdiff.mp hv).2 hu⟩)
      have hsum0 : ∑ v ∈ V, vars.y v = 0 := Finset.sum_eq_zero fun v hv ↦ by
        obtain ⟨hvD, hv_not⟩ := Finset.mem_sdiff.mp hv
        exact (hb_bin v hvD).resolve_right fun h1 ↦ hv_not (mem_activeDriveSet.mpr ⟨hvD, h1⟩)
      linarith [(mem_activeDriveSet.mp hu).2]
    · intro hconn V hV u hu
      obtain ⟨hV_sub, hV_ent⟩ := (L.isTwoWayVertexSep_def V).mp hV
      obtain ⟨huD, hu_not_side, _⟩ := mem_twoWayDummyPartitionComp.mp hu
      by_cases hex : ∃ v ∈ V, vars.y v = 1
      · obtain ⟨v, hvV, hv1⟩ := hex
        have hle_sum : vars.y v ≤ ∑ w ∈ V, vars.y w :=
          Finset.single_le_sum (fun w hw ↦ hnn w (hV_sub hw)) hvV
        rcases hb_bin u huD with h0 | h1 <;> linarith
      · push Not at hex
        have hv0 : ∀ v ∈ V, vars.y v = 0 := fun v hv ↦
          (hb_bin v (hV_sub hv)).resolve_right (hex v hv)
        have hsum0 : ∑ v ∈ V, vars.y v = 0 := Finset.sum_eq_zero hv0
        have hu0 : vars.y u = 0 := by
          rcases hb_bin u huD with h0 | h1
          · exact h0
          · exfalso
            have hrev := reflTransGen_activeDummy_symm
              (hconn u (mem_activeDriveSet.mpr ⟨huD, h1⟩))
            have havoid : ∀ {x},
                ReflTransGen (L.multiTwoWayActiveDummyDigraph vars terminals).Adj L.entrance x →
                ReflTransGen (fun a b ↦
                  a ∉ V ∧ b ∉ V ∧ (L.multiTwoWayDummyDigraph terminals).Adj a b)
                  L.entrance x := by
              intro x hx
              induction hx with
              | refl => exact ReflTransGen.refl
              | @tail a b _ hab ih =>
                obtain ⟨ha_act, hb_act, hdig⟩ := multiTwoWayActiveDummyDigraph_adj.mp hab
                have ha_not : a ∉ V := fun haV ↦ by
                  linarith [(mem_activeDriveSet.mp ha_act).2, hv0 a haV]
                have hb_not : b ∉ V := fun hbV ↦ by
                  linarith [(mem_activeDriveSet.mp hb_act).2, hv0 b hbV]
                exact ReflTransGen.tail ih ⟨ha_not, hb_not, hdig⟩
            exact hu_not_side (mem_twoWayDummyPartitionSide.mpr ⟨huD, hV_ent, havoid hrev⟩)
        linarith
  · constructor
    · intro hconn u hu
      have hwalk := hconn u hu; clear hu
      induction hwalk using ReflTransGen.head_induction_on with
      | refl => exact ⟨L.entrance, hent, ReflTransGen.refl⟩
      | @head a b hab hbc ih =>
        by_cases ha_term : a ∈ terminals
        · exact ⟨a, ha_term, ReflTransGen.refl⟩
        · obtain ⟨t, ht, hbt⟩ := ih
          obtain ⟨ha_act, hb_act, hdum⟩ := multiTwoWayActiveDummyDigraph_adj.mp hab
          rcases hdum with hdig | ⟨ha_t, _⟩
          · exact ⟨t, ht, ReflTransGen.head (activeDriveDigraph_adj.mpr ⟨ha_act, hb_act, hdig⟩) hbt⟩
          · exact absurd ha_t ha_term
    · intro hex u hu
      obtain ⟨t, ht, hut⟩ := hex u hu
      have hut_dum : ReflTransGen (L.multiTwoWayActiveDummyDigraph vars terminals).Adj u t := by
        clear ht
        induction hut with
        | refl => exact ReflTransGen.refl
        | @tail a b _ hab ih =>
          obtain ⟨ha_act, hb_act, hdig⟩ := activeDriveDigraph_adj.mp hab
          exact ReflTransGen.tail ih
            (multiTwoWayActiveDummyDigraph_adj.mpr ⟨ha_act, hb_act, Or.inl hdig⟩)
      by_cases hte : t = L.entrance
      · exact hte ▸ hut_dum
      · exact hut_dum.trans (ReflTransGen.single (multiTwoWayActiveDummyDigraph_adj.mpr
          ⟨mem_activeDriveSet.mpr ⟨hterm ht, hact t ht⟩, hent_act,
            Or.inr ⟨ht, hent, hte, hterm ht, hentD⟩⟩))

/-- Augmented one-way active digraph obtained from `L.zActiveDigraph z` by adding dummy arcs among
valid entrance terminals `entrances ∩ D`. -/
@[expose] def multiOneWayEntranceDummyDigraph (z : DirectionAssignment μ ν)
    (entrances : Finset (Fin μ × Fin ν)) : Digraph (Fin μ × Fin ν) where
  Adj u v := (L.zActiveDigraph z).Adj u v ∨
    (u ∈ entrances ∧ v ∈ entrances ∧ u ≠ v ∧ u ∈ L.validDrive ∧ v ∈ L.validDrive)

/-- Adjacency characterization for
`Papers.arxiv_2506_09961.GridLot.multiOneWayEntranceDummyDigraph`. -/
@[simp] lemma multiOneWayEntranceDummyDigraph_adj {L : GridLot μ ν}
    {z : DirectionAssignment μ ν} {entrances : Finset (Fin μ × Fin ν)} {u v : Fin μ × Fin ν} :
    (L.multiOneWayEntranceDummyDigraph z entrances).Adj u v ↔
      (L.zActiveDigraph z).Adj u v ∨
        (u ∈ entrances ∧ v ∈ entrances ∧ u ≠ v ∧ u ∈ L.validDrive ∧ v ∈ L.validDrive) :=
  Iff.rfl

/-- Augmented one-way active digraph obtained from `L.zActiveDigraph z` by adding dummy arcs among
valid exit terminals `exits ∩ D`. -/
@[expose] def multiOneWayExitDummyDigraph (z : DirectionAssignment μ ν)
    (exits : Finset (Fin μ × Fin ν)) : Digraph (Fin μ × Fin ν) where
  Adj u v := (L.zActiveDigraph z).Adj u v ∨
    (u ∈ exits ∧ v ∈ exits ∧ u ≠ v ∧ u ∈ L.validDrive ∧ v ∈ L.validDrive)

/-- Adjacency characterization for
`Papers.arxiv_2506_09961.GridLot.multiOneWayExitDummyDigraph`. -/
@[simp] lemma multiOneWayExitDummyDigraph_adj {L : GridLot μ ν}
    {z : DirectionAssignment μ ν} {exits : Finset (Fin μ × Fin ν)} {u v : Fin μ × Fin ν} :
    (L.multiOneWayExitDummyDigraph z exits).Adj u v ↔
      (L.zActiveDigraph z).Adj u v ∨
        (u ∈ exits ∧ v ∈ exits ∧ u ≠ v ∧ u ∈ L.validDrive ∧ v ∈ L.validDrive) :=
  Iff.rfl

/-- Directed edge-cut connectivity constraints for potentially disconnected multi-terminal one-way
lots: every cut `W ⊆ D` containing all entrances (resp. all exits) forces each `m ∈ D \ W` to
satisfy `y_{m} ≤ ∑_{(i, j) ∈ D \ W, (k, l) ∈ W} z_{(i, j), (k, l)}` (resp. outgoing from `W` to
`D \ W`). -/
def MultiDisconnectedOneWayCut (vars : LayoutAssignment μ ν)
    (entrances exits : Finset (Fin μ × Fin ν)) (z : DirectionAssignment μ ν) : Prop :=
  (∀ W : Finset (Fin μ × Fin ν), W ⊆ L.validDrive → L.entrance ∈ W → entrances ⊆ W →
    ∀ m ∈ L.validDrive \ W,
      vars.y m ≤ ∑ e ∈ L.gridArcs with e.1 ∈ L.validDrive \ W ∧ e.2 ∈ W, z.dir e) ∧
  (∀ W : Finset (Fin μ × Fin ν), W ⊆ L.validDrive → L.exit ∈ W → exits ⊆ W →
    ∀ m ∈ L.validDrive \ W,
      vars.y m ≤ ∑ e ∈ L.gridArcs with e.1 ∈ W ∧ e.2 ∈ L.validDrive \ W, z.dir e)

/-- Definitional unfolding of
`Papers.arxiv_2506_09961.GridLot.MultiDisconnectedOneWayCut`. -/
lemma multiDisconnectedOneWayCut_def (vars : LayoutAssignment μ ν)
    (entrances exits : Finset (Fin μ × Fin ν)) (z : DirectionAssignment μ ν) :
    L.MultiDisconnectedOneWayCut vars entrances exits z ↔
      (∀ W : Finset (Fin μ × Fin ν), W ⊆ L.validDrive → L.entrance ∈ W → entrances ⊆ W →
        ∀ m ∈ L.validDrive \ W,
          vars.y m ≤ ∑ e ∈ L.gridArcs with e.1 ∈ L.validDrive \ W ∧ e.2 ∈ W, z.dir e) ∧
      (∀ W : Finset (Fin μ × Fin ν), W ⊆ L.validDrive → L.exit ∈ W → exits ⊆ W →
        ∀ m ∈ L.validDrive \ W,
          vars.y m ≤ ∑ e ∈ L.gridArcs with e.1 ∈ W ∧ e.2 ∈ L.validDrive \ W, z.dir e) :=
  Iff.rfl

/-- Dummy-arc entrance cut constraints for potentially disconnected multi-terminal one-way lots:
for every `W ⊆ D` containing `L.entrance` and every `m ∈ D \ W`, `y_{m}` is bounded by `z` on
grid arcs crossing from `D \ W` into `W` plus the number of dummy entrance arcs crossing from
`D \ W` into `W`. -/
def OneWayDummyEntranceCut (vars : LayoutAssignment μ ν)
    (entrances : Finset (Fin μ × Fin ν)) (z : DirectionAssignment μ ν) : Prop :=
  ∀ W : Finset (Fin μ × Fin ν), W ⊆ L.validDrive → L.entrance ∈ W →
    ∀ m ∈ L.validDrive \ W,
      vars.y m ≤
        (∑ e ∈ L.gridArcs with e.1 ∈ L.validDrive \ W ∧ e.2 ∈ W, z.dir e) +
          ((((entrances ∩ (L.validDrive \ W)) ×ˢ (entrances ∩ W)).card : ℕ) : ℝ)

/-- Definitional unfolding of
`Papers.arxiv_2506_09961.GridLot.OneWayDummyEntranceCut`. -/
lemma oneWayDummyEntranceCut_def (vars : LayoutAssignment μ ν)
    (entrances : Finset (Fin μ × Fin ν)) (z : DirectionAssignment μ ν) :
    L.OneWayDummyEntranceCut vars entrances z ↔
      ∀ W : Finset (Fin μ × Fin ν), W ⊆ L.validDrive → L.entrance ∈ W →
        ∀ m ∈ L.validDrive \ W,
          vars.y m ≤
            (∑ e ∈ L.gridArcs with e.1 ∈ L.validDrive \ W ∧ e.2 ∈ W, z.dir e) +
              ((((entrances ∩ (L.validDrive \ W)) ×ˢ (entrances ∩ W)).card : ℕ) : ℝ) :=
  Iff.rfl

/-- Dummy-arc exit cut constraints for potentially disconnected multi-terminal one-way lots: for
every `W ⊆ D` containing `L.exit` and every `m ∈ D \ W`, `y_{m}` is bounded by `z` on grid arcs
crossing from `W` into `D \ W` plus the number of dummy exit arcs crossing from `W` into
`D \ W`. -/
def OneWayDummyExitCut (vars : LayoutAssignment μ ν)
    (exits : Finset (Fin μ × Fin ν)) (z : DirectionAssignment μ ν) : Prop :=
  ∀ W : Finset (Fin μ × Fin ν), W ⊆ L.validDrive → L.exit ∈ W →
    ∀ m ∈ L.validDrive \ W,
      vars.y m ≤
        (∑ e ∈ L.gridArcs with e.1 ∈ W ∧ e.2 ∈ L.validDrive \ W, z.dir e) +
          ((((exits ∩ W) ×ˢ (exits ∩ (L.validDrive \ W))).card : ℕ) : ℝ)

/-- Definitional unfolding of
`Papers.arxiv_2506_09961.GridLot.OneWayDummyExitCut`. -/
lemma oneWayDummyExitCut_def (vars : LayoutAssignment μ ν)
    (exits : Finset (Fin μ × Fin ν)) (z : DirectionAssignment μ ν) :
    L.OneWayDummyExitCut vars exits z ↔
      ∀ W : Finset (Fin μ × Fin ν), W ⊆ L.validDrive → L.exit ∈ W →
        ∀ m ∈ L.validDrive \ W,
          vars.y m ≤
            (∑ e ∈ L.gridArcs with e.1 ∈ W ∧ e.2 ∈ L.validDrive \ W, z.dir e) +
              ((((exits ∩ W) ×ˢ (exits ∩ (L.validDrive \ W))).card : ℕ) : ℝ) :=
  Iff.rfl

private lemma inter_sdiff_eq_empty_of_subset {α : Type*} [DecidableEq α]
    {S D W : Finset α} (hsub : S ⊆ W) : S ∩ (D \ W) = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ he ↦
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp he).2).2 (hsub (Finset.mem_inter.mp he).1)

/-- On binary `(vars, z)` with `entrances, exits ⊆ D`, `L.entrance ∈ entrances`, and
`L.exit ∈ exits`, the restricted cut constraints `MultiDisconnectedOneWayCut` are equivalent to
the unrestricted dummy-arc cut constraints `OneWayDummyEntranceCut ∧ OneWayDummyExitCut`. -/
theorem multiDisconnectedOneWayCut_iff_dummyCuts {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {entrances exits : Finset (Fin μ × Fin ν)}
    {z : DirectionAssignment μ ν} (hent_sub : entrances ⊆ L.validDrive)
    (hexit_sub : exits ⊆ L.validDrive) (hent : L.entrance ∈ entrances)
    (hexit : L.exit ∈ exits) (hb : L.BinaryLayout vars) (hbz : L.BinaryDirection z) :
    L.MultiDisconnectedOneWayCut vars entrances exits z ↔
      L.OneWayDummyEntranceCut vars entrances z ∧ L.OneWayDummyExitCut vars exits z := by
  have hb_bin := ((L.binaryLayout_def vars).mp hb).2.2
  constructor
  · rintro ⟨hcut_ent, hcut_exit⟩
    refine ⟨fun W hW hentW m hm ↦ ?_, fun W hW hexitW m hm ↦ ?_⟩
    · by_cases hsub : entrances ⊆ W
      · simpa [inter_sdiff_eq_empty_of_subset hsub] using hcut_ent W hW hentW hsub m hm
      · obtain ⟨e, he_ent, heW⟩ := Finset.not_subset.mp hsub
        have hcard : (1 : ℝ) ≤
            ((((entrances ∩ (L.validDrive \ W)) ×ˢ (entrances ∩ W)).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨(e, L.entrance), Finset.mem_product.mpr
            ⟨Finset.mem_inter.mpr ⟨he_ent, Finset.mem_sdiff.mpr ⟨hent_sub he_ent, heW⟩⟩,
              Finset.mem_inter.mpr ⟨hent, hentW⟩⟩⟩
        have hnn : 0 ≤ ∑ a ∈ L.gridArcs with a.1 ∈ L.validDrive \ W ∧ a.2 ∈ W, z.dir a :=
          Finset.sum_nonneg fun a ha ↦ (hbz.bounds (Finset.mem_filter.mp ha).1).1
        rcases hb_bin m (Finset.mem_sdiff.mp hm).1 with h0 | h1 <;> linarith
    · by_cases hsub : exits ⊆ W
      · simpa [inter_sdiff_eq_empty_of_subset hsub] using hcut_exit W hW hexitW hsub m hm
      · obtain ⟨x, hx_exit, hxW⟩ := Finset.not_subset.mp hsub
        have hcard : (1 : ℝ) ≤
            ((((exits ∩ W) ×ˢ (exits ∩ (L.validDrive \ W))).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨(L.exit, x), Finset.mem_product.mpr
            ⟨Finset.mem_inter.mpr ⟨hexit, hexitW⟩,
              Finset.mem_inter.mpr ⟨hx_exit, Finset.mem_sdiff.mpr ⟨hexit_sub hx_exit, hxW⟩⟩⟩⟩
        have hnn : 0 ≤ ∑ a ∈ L.gridArcs with a.1 ∈ W ∧ a.2 ∈ L.validDrive \ W, z.dir a :=
          Finset.sum_nonneg fun a ha ↦ (hbz.bounds (Finset.mem_filter.mp ha).1).1
        rcases hb_bin m (Finset.mem_sdiff.mp hm).1 with h0 | h1 <;> linarith
  · rintro ⟨hdum_ent, hdum_exit⟩
    refine ⟨fun W hW hentW hsub m hm ↦ ?_, fun W hW hexitW hsub m hm ↦ ?_⟩
    · simpa [inter_sdiff_eq_empty_of_subset hsub] using hdum_ent W hW hentW m hm
    · simpa [inter_sdiff_eq_empty_of_subset hsub] using hdum_exit W hW hexitW m hm

private lemma exists_zArc_across_cut_forward {L : GridLot μ ν} {z : DirectionAssignment μ ν}
    {W : Finset (Fin μ × Fin ν)} {u v : Fin μ × Fin ν}
    (hp : ReflTransGen (L.zActiveDigraph z).Adj u v) (hu : u ∉ W) (hv : v ∈ W) :
    ∃ a b, a ∉ W ∧ b ∈ W ∧ (L.zActiveDigraph z).Adj a b := by
  induction hp with
  | refl => exact absurd hv hu
  | @tail y c _ hyc ih =>
    by_cases hy : y ∈ W
    · exact ih hy
    · exact ⟨y, c, hy, hv, hyc⟩

private lemma exists_zArc_across_cut_backward {L : GridLot μ ν} {z : DirectionAssignment μ ν}
    {W : Finset (Fin μ × Fin ν)} {u v : Fin μ × Fin ν}
    (hp : ReflTransGen (L.zActiveDigraph z).Adj u v) (hu : u ∈ W) (hv : v ∉ W) :
    ∃ a b, a ∈ W ∧ b ∉ W ∧ (L.zActiveDigraph z).Adj a b := by
  induction hp using ReflTransGen.head_induction_on with
  | refl => exact absurd hu hv
  | @head a b hab _ ih =>
    by_cases hb : b ∈ W
    · exact ih hb
    · exact ⟨a, b, hu, hb, hab⟩

private lemma multiDisconnectedOneWayCut_iff_exists_original_aux {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {entrances exits : Finset (Fin μ × Fin ν)}
    {z : DirectionAssignment μ ν} (hent_sub : entrances ⊆ L.validDrive)
    (hexit_sub : exits ⊆ L.validDrive) (hent : L.entrance ∈ entrances)
    (hexit : L.exit ∈ exits) (hb : L.BinaryLayout vars) (hbz : L.BinaryDirection z) :
    L.MultiDisconnectedOneWayCut vars entrances exits z ↔
      ∀ u ∈ L.activeDriveSet vars,
        (∃ e ∈ entrances, ReflTransGen (L.zActiveDigraph z).Adj u e) ∧
          (∃ x ∈ exits, ReflTransGen (L.zActiveDigraph z).Adj x u) := by
  classical
  have hb_bin := ((L.binaryLayout_def vars).mp hb).2.2
  have hbz_bin := (L.binaryDirection_def z).mp hbz
  constructor
  · rintro ⟨hcut_ent, hcut_exit⟩ u hu
    have huD : u ∈ L.validDrive := (mem_activeDriveSet.mp hu).1
    have hu1 : vars.y u = 1 := (mem_activeDriveSet.mp hu).2
    constructor
    · let W : Finset (Fin μ × Fin ν) := L.validDrive.filter fun w ↦
        ∃ e ∈ entrances, ReflTransGen (L.zActiveDigraph z).Adj w e
      have hW_ents : entrances ⊆ W := fun e he ↦
        Finset.mem_filter.mpr ⟨hent_sub he, e, he, ReflTransGen.refl⟩
      by_contra hno
      have hle := hcut_ent W (Finset.filter_subset _ _) (hW_ents hent) hW_ents u
        (Finset.mem_sdiff.mpr ⟨huD, fun hm ↦ hno (Finset.mem_filter.mp hm).2⟩)
      obtain ⟨a, ha_filt, ha_ne⟩ := show ∃ a ∈ L.gridArcs.filter
          (fun p ↦ p.1 ∈ L.validDrive \ W ∧ p.2 ∈ W), z.dir a ≠ 0 by
        by_contra hnone; push Not at hnone; linarith [Finset.sum_eq_zero hnone]
      obtain ⟨ha_arc, ha1_mem, ha2_mem⟩ := Finset.mem_filter.mp ha_filt
      obtain ⟨e, he_ent, hreach⟩ := (Finset.mem_filter.mp ha2_mem).2
      exact (Finset.mem_sdiff.mp ha1_mem).2 (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp ha1_mem).1, e, he_ent,
          ReflTransGen.head
            (zActiveDigraph_adj.mpr ⟨ha_arc, (hbz_bin a ha_arc).resolve_left ha_ne⟩)
            hreach⟩)
    · let W : Finset (Fin μ × Fin ν) := L.validDrive.filter fun w ↦
        ∃ x ∈ exits, ReflTransGen (L.zActiveDigraph z).Adj x w
      have hW_exits : exits ⊆ W := fun x hx ↦
        Finset.mem_filter.mpr ⟨hexit_sub hx, x, hx, ReflTransGen.refl⟩
      by_contra hno
      have hle := hcut_exit W (Finset.filter_subset _ _) (hW_exits hexit) hW_exits u
        (Finset.mem_sdiff.mpr ⟨huD, fun hm ↦ hno (Finset.mem_filter.mp hm).2⟩)
      obtain ⟨a, ha_filt, ha_ne⟩ := show ∃ a ∈ L.gridArcs.filter
          (fun p ↦ p.1 ∈ W ∧ p.2 ∈ L.validDrive \ W), z.dir a ≠ 0 by
        by_contra hnone; push Not at hnone; linarith [Finset.sum_eq_zero hnone]
      obtain ⟨ha_arc, ha1_mem, ha2_mem⟩ := Finset.mem_filter.mp ha_filt
      obtain ⟨x, hx_exit, hreach⟩ := (Finset.mem_filter.mp ha1_mem).2
      exact (Finset.mem_sdiff.mp ha2_mem).2 (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp ha2_mem).1, x, hx_exit,
          ReflTransGen.tail hreach
            (zActiveDigraph_adj.mpr ⟨ha_arc, (hbz_bin a ha_arc).resolve_left ha_ne⟩)⟩)
  · intro hreach
    refine ⟨fun W _ _ hW_ents m hm ↦ ?_, fun W _ _ hW_exits m hm ↦ ?_⟩
    · obtain ⟨hmD, hmW⟩ := Finset.mem_sdiff.mp hm
      have hnn : ∀ e ∈ L.gridArcs.filter (fun p ↦ p.1 ∈ L.validDrive \ W ∧ p.2 ∈ W),
          0 ≤ z.dir e := fun e he ↦ (hbz.bounds (Finset.mem_filter.mp he).1).1
      rcases hb_bin m hmD with hm0 | hm1
      · rw [hm0]; exact Finset.sum_nonneg hnn
      · obtain ⟨e, he_ent, hme⟩ := (hreach m (mem_activeDriveSet.mpr ⟨hmD, hm1⟩)).1
        obtain ⟨a, b, haW, hbW, hab⟩ := exists_zArc_across_cut_forward hme hmW (hW_ents he_ent)
        obtain ⟨harc, hz1⟩ := zActiveDigraph_adj.mp hab
        linarith [Finset.single_le_sum hnn (Finset.mem_filter.mpr
          ⟨harc, Finset.mem_sdiff.mpr ⟨(driveDigraph_adj.mp (mem_gridArcs.mp harc)).1, haW⟩, hbW⟩)]
    · obtain ⟨hmD, hmW⟩ := Finset.mem_sdiff.mp hm
      have hnn : ∀ e ∈ L.gridArcs.filter (fun p ↦ p.1 ∈ W ∧ p.2 ∈ L.validDrive \ W),
          0 ≤ z.dir e := fun e he ↦ (hbz.bounds (Finset.mem_filter.mp he).1).1
      rcases hb_bin m hmD with hm0 | hm1
      · rw [hm0]; exact Finset.sum_nonneg hnn
      · obtain ⟨x, hx_exit, hxm⟩ := (hreach m (mem_activeDriveSet.mpr ⟨hmD, hm1⟩)).2
        obtain ⟨a, b, haW, hbW, hab⟩ := exists_zArc_across_cut_backward hxm (hW_exits hx_exit) hmW
        obtain ⟨harc, hz1⟩ := zActiveDigraph_adj.mp hab
        linarith [Finset.single_le_sum hnn (Finset.mem_filter.mpr
          ⟨harc, haW, Finset.mem_sdiff.mpr
            ⟨(driveDigraph_adj.mp (mem_gridArcs.mp harc)).2.1, hbW⟩⟩)]

private lemma exists_original_iff_multiOneWayDummy_aux {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {entrances exits : Finset (Fin μ × Fin ν)}
    {z : DirectionAssignment μ ν} (hent_sub : entrances ⊆ L.validDrive)
    (hexit_sub : exits ⊆ L.validDrive) (hent : L.entrance ∈ entrances)
    (hexit : L.exit ∈ exits) :
    (∀ u ∈ L.activeDriveSet vars,
        (∃ e ∈ entrances, ReflTransGen (L.zActiveDigraph z).Adj u e) ∧
          (∃ x ∈ exits, ReflTransGen (L.zActiveDigraph z).Adj x u)) ↔
      ∀ u ∈ L.activeDriveSet vars,
        ReflTransGen (L.multiOneWayEntranceDummyDigraph z entrances).Adj u L.entrance ∧
          ReflTransGen (L.multiOneWayExitDummyDigraph z exits).Adj L.exit u := by
  have hentD : L.entrance ∈ L.validDrive := hent_sub hent
  have hexitD : L.exit ∈ L.validDrive := hexit_sub hexit
  constructor
  · intro hreach u hu
    obtain ⟨⟨e, he_ent, hue⟩, ⟨x, hx_exit, hxu⟩⟩ := hreach u hu
    constructor
    · have hue_dum : ReflTransGen (L.multiOneWayEntranceDummyDigraph z entrances).Adj u e := by
        clear he_ent; induction hue with
        | refl => exact ReflTransGen.refl
        | @tail _ _ _ hab ih =>
          exact ReflTransGen.tail ih (multiOneWayEntranceDummyDigraph_adj.mpr (Or.inl hab))
      by_cases hee : e = L.entrance
      · exact hee ▸ hue_dum
      · exact hue_dum.trans (ReflTransGen.single (multiOneWayEntranceDummyDigraph_adj.mpr
          (Or.inr ⟨he_ent, hent, hee, hent_sub he_ent, hentD⟩)))
    · have hxu_dum : ReflTransGen (L.multiOneWayExitDummyDigraph z exits).Adj x u := by
        clear hu hue hx_exit; induction hxu with
        | refl => exact ReflTransGen.refl
        | @tail _ _ _ hab ih =>
          exact ReflTransGen.tail ih (multiOneWayExitDummyDigraph_adj.mpr (Or.inl hab))
      by_cases hxe : x = L.exit
      · exact hxe ▸ hxu_dum
      · exact (ReflTransGen.single (multiOneWayExitDummyDigraph_adj.mpr
          (Or.inr ⟨hexit, hx_exit, Ne.symm hxe, hexitD, hexit_sub hx_exit⟩))).trans hxu_dum
  · intro hreach u hu
    obtain ⟨hu_ent, hu_exit⟩ := hreach u hu
    refine ⟨?_, ?_⟩
    · clear hu hu_exit
      induction hu_ent using ReflTransGen.head_induction_on with
      | refl => exact ⟨L.entrance, hent, ReflTransGen.refl⟩
      | @head a b hab _ ih =>
        by_cases ha_ent : a ∈ entrances
        · exact ⟨a, ha_ent, ReflTransGen.refl⟩
        · obtain ⟨e, he_ent, hbe⟩ := ih
          rcases multiOneWayEntranceDummyDigraph_adj.mp hab with horig | ⟨ha_e, _⟩
          · exact ⟨e, he_ent, ReflTransGen.head horig hbe⟩
          · exact absurd ha_e ha_ent
    · clear hu hu_ent
      induction hu_exit with
      | refl => exact ⟨L.exit, hexit, ReflTransGen.refl⟩
      | @tail a b _ hab ih =>
        by_cases hb_exit : b ∈ exits
        · exact ⟨b, hb_exit, ReflTransGen.refl⟩
        · obtain ⟨x, hx_exit, hxa⟩ := ih
          rcases multiOneWayExitDummyDigraph_adj.mp hab with horig | ⟨_, hb_e, _⟩
          · exact ⟨x, hx_exit, ReflTransGen.tail hxa horig⟩
          · exact absurd hb_e hb_exit

/-- Exact equivalence for potentially disconnected one-way multiple-terminal layouts (Appendix B,
`sec:practical_considerations`, `main_v3.tex:1662`, formerly Appendix A in `v1`): on binary
`(vars, z)` with `entrances, exits ⊆ D`, `L.entrance ∈ entrances`, and `L.exit ∈ exits`, both
directed cut conditions hold simultaneously if and only if every active driving anchor has an
original `zActiveDigraph` walk to some `e ∈ entrances` and from some `x ∈ exits`, if and only if
it reaches `L.entrance` in `multiOneWayEntranceDummyDigraph` and is reached from `L.exit` in
`multiOneWayExitDummyDigraph`. -/
theorem multiOneWayDummy_connected_iff_exists_original {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {entrances exits : Finset (Fin μ × Fin ν)}
    {z : DirectionAssignment μ ν} (hent_sub : entrances ⊆ L.validDrive)
    (hexit_sub : exits ⊆ L.validDrive) (hent : L.entrance ∈ entrances)
    (hexit : L.exit ∈ exits) (hb : L.BinaryLayout vars) (hbz : L.BinaryDirection z) :
    (L.MultiDisconnectedOneWayCut vars entrances exits z ↔
      ∀ u ∈ L.activeDriveSet vars,
        (∃ e ∈ entrances, ReflTransGen (L.zActiveDigraph z).Adj u e) ∧
          (∃ x ∈ exits, ReflTransGen (L.zActiveDigraph z).Adj x u)) ∧
    ((∀ u ∈ L.activeDriveSet vars,
        (∃ e ∈ entrances, ReflTransGen (L.zActiveDigraph z).Adj u e) ∧
          (∃ x ∈ exits, ReflTransGen (L.zActiveDigraph z).Adj x u)) ↔
      ∀ u ∈ L.activeDriveSet vars,
        ReflTransGen (L.multiOneWayEntranceDummyDigraph z entrances).Adj u L.entrance ∧
          ReflTransGen (L.multiOneWayExitDummyDigraph z exits).Adj L.exit u) :=
  ⟨multiDisconnectedOneWayCut_iff_exists_original_aux hent_sub hexit_sub hent hexit hb hbz,
    exists_original_iff_multiOneWayDummy_aux hent_sub hexit_sub hent hexit⟩

/-- Equivalence between the unrestricted dummy-arc one-way cuts (`OneWayDummyEntranceCut` and
`OneWayDummyExitCut`) and directed reachability in both original and dummy-arc digraphs. -/
theorem multiOneWayDummyCuts_iff_exists_original {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {entrances exits : Finset (Fin μ × Fin ν)}
    {z : DirectionAssignment μ ν} (hent_sub : entrances ⊆ L.validDrive)
    (hexit_sub : exits ⊆ L.validDrive) (hent : L.entrance ∈ entrances)
    (hexit : L.exit ∈ exits) (hb : L.BinaryLayout vars) (hbz : L.BinaryDirection z) :
    (L.OneWayDummyEntranceCut vars entrances z ∧ L.OneWayDummyExitCut vars exits z ↔
      ∀ u ∈ L.activeDriveSet vars,
        (∃ e ∈ entrances, ReflTransGen (L.zActiveDigraph z).Adj u e) ∧
          (∃ x ∈ exits, ReflTransGen (L.zActiveDigraph z).Adj x u)) ∧
    ((L.OneWayDummyEntranceCut vars entrances z ∧ L.OneWayDummyExitCut vars exits z) ↔
      ∀ u ∈ L.activeDriveSet vars,
        ReflTransGen (L.multiOneWayEntranceDummyDigraph z entrances).Adj u L.entrance ∧
          ReflTransGen (L.multiOneWayExitDummyDigraph z exits).Adj L.exit u) :=
  let hdum := multiDisconnectedOneWayCut_iff_dummyCuts hent_sub hexit_sub hent hexit hb hbz
  let hmain := multiOneWayDummy_connected_iff_exists_original hent_sub hexit_sub hent hexit hb hbz
  ⟨hdum.symm.trans hmain.1, (hdum.symm.trans hmain.1).trans hmain.2⟩

end MultiEntrancesExits

end GridLot

end Papers.arxiv_2506_09961
