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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimizing Entrance and Exit Locations (Remark 2)

This module formalizes the terminal-location optimization extension from Remark 2
(`main_v3.tex:620–645`) of `arXiv:2506.09961v3` (Thomas and Rambha, 2026, *A Branch-and-Cut
Algorithm for the Optimal Design of Parking Lots with One-way and Two-way Lanes*) under standard
Lean axioms:

1. **Terminal replacement helpers**: `Papers.arxiv_2506_09961.GridLot.withEntrance` and
   `Papers.arxiv_2506_09961.GridLot.withEntranceExit` with preservation `@[simp]` lemmas.
2. **Two-way dummy super-sink model**: `GridLot.OptimizedEntranceTwoWay`, flow sum identity
   `GridLot.optimizedEntranceTwoWay_sum_fin`, unique-terminal extraction
   `GridLot.optimizedEntranceTwoWay_exists_entrance_connected`, fixed-entrance MIP feasibility
   `GridLot.optimizedEntranceTwoWay_exists_twoWayMIPFeasible`, converse embedding
   `GridLot.optimizedEntranceTwoWay_of_twoWayMIPFeasible`, and exact equivalence
   `GridLot.exists_optimizedEntranceTwoWay_iff`.
3. **One-way dummy super-sink and super-source model**: `GridLot.OptimizedEntranceExitOneWay` with
   non-overlapping entrance/exit selection, terminal extraction
   `GridLot.optimizedEntranceExitOneWay_exists_disjoint_terminals`, and converse embedding
   `GridLot.optimizedEntranceExitOneWay_of_oneWayMIPFeasible`.
-/

public section

namespace Papers.arxiv_2506_09961

open Finset Relation

/-! ### 1. Terminal replacement helpers (`withEntrance` and `withEntranceExit`) -/

namespace GridLot

section TerminalUpdate

variable {μ ν : ℕ} (L : GridLot μ ν)

/-- Replace both `entrance` and `exit` of a two-way parking lot `L` with `e`. -/
@[expose] def withEntrance (e : Fin μ × Fin ν) : GridLot μ ν :=
  { L with entrance := e, exit := e }

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.withEntrance`. -/
lemma withEntrance_def (e : Fin μ × Fin ν) :
    L.withEntrance e = { L with entrance := e, exit := e } := rfl

@[simp] lemma withEntrance_entrance (e : Fin μ × Fin ν) : (L.withEntrance e).entrance = e := rfl
@[simp] lemma withEntrance_exit (e : Fin μ × Fin ν) : (L.withEntrance e).exit = e := rfl
@[simp] lemma withEntrance_existingDrive (e : Fin μ × Fin ν) :
    (L.withEntrance e).existingDrive = L.existingDrive := rfl
@[simp] lemma withEntrance_blocked (e : Fin μ × Fin ν) :
    (L.withEntrance e).blocked = L.blocked := rfl
@[simp] lemma withEntrance_driveCells (e a : Fin μ × Fin ν) :
    (L.withEntrance e).driveCells a = L.driveCells a := rfl
@[simp] lemma withEntrance_validDrive (e : Fin μ × Fin ν) :
    (L.withEntrance e).validDrive = L.validDrive := rfl
@[simp] lemma withEntrance_validPark0 (e : Fin μ × Fin ν) :
    (L.withEntrance e).validPark0 = L.validPark0 := rfl
@[simp] lemma withEntrance_validPark90 (e : Fin μ × Fin ν) :
    (L.withEntrance e).validPark90 = L.validPark90 := rfl
@[simp] lemma withEntrance_driveAdjSet (e u : Fin μ × Fin ν) :
    (L.withEntrance e).driveAdjSet u = L.driveAdjSet u := rfl
@[simp] lemma withEntrance_driveInAdjSet (e u : Fin μ × Fin ν) :
    (L.withEntrance e).driveInAdjSet u = L.driveInAdjSet u := rfl
@[simp] lemma withEntrance_driveDigraph (e : Fin μ × Fin ν) :
    (L.withEntrance e).driveDigraph = L.driveDigraph := rfl
@[simp] lemma withEntrance_gridArcs (e : Fin μ × Fin ν) :
    (L.withEntrance e).gridArcs = L.gridArcs := rfl
@[simp] lemma withEntrance_defaultBigM (e : Fin μ × Fin ν) :
    (L.withEntrance e).defaultBigM = L.defaultBigM := rfl
@[simp] lemma withEntrance_activeDriveSet (e : Fin μ × Fin ν) (vars : LayoutAssignment μ ν) :
    (L.withEntrance e).activeDriveSet vars = L.activeDriveSet vars := rfl
@[simp] lemma withEntrance_activeDriveDigraph (e : Fin μ × Fin ν) (vars : LayoutAssignment μ ν) :
    (L.withEntrance e).activeDriveDigraph vars = L.activeDriveDigraph vars := rfl
@[simp] lemma withEntrance_stallCount (e : Fin μ × Fin ν) (vars : LayoutAssignment μ ν) :
    (L.withEntrance e).stallCount vars = L.stallCount vars := rfl
@[simp] lemma withEntrance_binaryLayout (e : Fin μ × Fin ν) (vars : LayoutAssignment μ ν) :
    (L.withEntrance e).BinaryLayout vars ↔ L.BinaryLayout vars := by
  simp only [binaryLayout_def]; rfl
@[simp] lemma withEntrance_singlePurpose (e : Fin μ × Fin ν) (vars : LayoutAssignment μ ν) :
    (L.withEntrance e).SinglePurpose vars ↔ L.SinglePurpose vars := by
  simp only [singlePurpose_def, singlePurposeZero_def, singlePurposeDisagg_def]; rfl
@[simp] lemma withEntrance_accessible (e : Fin μ × Fin ν) (vars : LayoutAssignment μ ν) :
    (L.withEntrance e).Accessible vars ↔ L.Accessible vars := by
  simp only [accessible_def, accessiblePark0_def, accessiblePark90_def]; rfl
@[simp] lemma withEntrance_twoWayFlowTail (e : Fin μ × Fin ν) (vars : LayoutAssignment μ ν)
    (f : FlowAssignment μ ν) (M : ℝ) :
    (L.withEntrance e).TwoWayFlowTail vars f M ↔ L.TwoWayFlowTail vars f M := by
  simp only [twoWayFlowTail_def]; rfl
@[simp] lemma withEntrance_twoWayFlowHead (e : Fin μ × Fin ν) (vars : LayoutAssignment μ ν)
    (f : FlowAssignment μ ν) (M : ℝ) :
    (L.withEntrance e).TwoWayFlowHead vars f M ↔ L.TwoWayFlowHead vars f M := by
  simp only [twoWayFlowHead_def]; rfl
@[simp] lemma withEntrance_flowNonneg (e : Fin μ × Fin ν) (f : FlowAssignment μ ν) :
    (L.withEntrance e).FlowNonneg f ↔ L.FlowNonneg f := by
  simp only [flowNonneg_def]; rfl

/-- Replace `entrance` and `exit` of a parking lot `L` with `e` and `x`. -/
@[expose] def withEntranceExit (e x : Fin μ × Fin ν) : GridLot μ ν :=
  { L with entrance := e, exit := x }

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.withEntranceExit`. -/
lemma withEntranceExit_def (e x : Fin μ × Fin ν) :
    L.withEntranceExit e x = { L with entrance := e, exit := x } := rfl

@[simp] lemma withEntranceExit_entrance (e x : Fin μ × Fin ν) :
    (L.withEntranceExit e x).entrance = e := rfl
@[simp] lemma withEntranceExit_exit (e x : Fin μ × Fin ν) :
    (L.withEntranceExit e x).exit = x := rfl
@[simp] lemma withEntranceExit_existingDrive (e x : Fin μ × Fin ν) :
    (L.withEntranceExit e x).existingDrive = L.existingDrive := rfl
@[simp] lemma withEntranceExit_blocked (e x : Fin μ × Fin ν) :
    (L.withEntranceExit e x).blocked = L.blocked := rfl
@[simp] lemma withEntranceExit_driveCells (e x a : Fin μ × Fin ν) :
    (L.withEntranceExit e x).driveCells a = L.driveCells a := rfl
@[simp] lemma withEntranceExit_validDrive (e x : Fin μ × Fin ν) :
    (L.withEntranceExit e x).validDrive = L.validDrive := rfl
@[simp] lemma withEntranceExit_validPark0 (e x : Fin μ × Fin ν) :
    (L.withEntranceExit e x).validPark0 = L.validPark0 := rfl
@[simp] lemma withEntranceExit_validPark90 (e x : Fin μ × Fin ν) :
    (L.withEntranceExit e x).validPark90 = L.validPark90 := rfl
@[simp] lemma withEntranceExit_driveAdjSet (e x u : Fin μ × Fin ν) :
    (L.withEntranceExit e x).driveAdjSet u = L.driveAdjSet u := rfl
@[simp] lemma withEntranceExit_driveInAdjSet (e x u : Fin μ × Fin ν) :
    (L.withEntranceExit e x).driveInAdjSet u = L.driveInAdjSet u := rfl
@[simp] lemma withEntranceExit_driveDigraph (e x : Fin μ × Fin ν) :
    (L.withEntranceExit e x).driveDigraph = L.driveDigraph := rfl
@[simp] lemma withEntranceExit_gridArcs (e x : Fin μ × Fin ν) :
    (L.withEntranceExit e x).gridArcs = L.gridArcs := rfl
@[simp] lemma withEntranceExit_defaultBigM (e x : Fin μ × Fin ν) :
    (L.withEntranceExit e x).defaultBigM = L.defaultBigM := rfl
@[simp] lemma withEntranceExit_activeDriveSet (e x : Fin μ × Fin ν)
    (vars : LayoutAssignment μ ν) :
    (L.withEntranceExit e x).activeDriveSet vars = L.activeDriveSet vars := rfl
@[simp] lemma withEntranceExit_activeDriveDigraph (e x : Fin μ × Fin ν)
    (vars : LayoutAssignment μ ν) :
    (L.withEntranceExit e x).activeDriveDigraph vars = L.activeDriveDigraph vars := rfl
@[simp] lemma withEntranceExit_zActiveDigraph (e x : Fin μ × Fin ν)
    (z : DirectionAssignment μ ν) :
    (L.withEntranceExit e x).zActiveDigraph z = L.zActiveDigraph z := rfl
@[simp] lemma withEntranceExit_stallCount (e x : Fin μ × Fin ν)
    (vars : LayoutAssignment μ ν) :
    (L.withEntranceExit e x).stallCount vars = L.stallCount vars := rfl
@[simp] lemma withEntranceExit_binaryLayout (e x : Fin μ × Fin ν) (vars : LayoutAssignment μ ν) :
    (L.withEntranceExit e x).BinaryLayout vars ↔ L.BinaryLayout vars := by
  simp only [binaryLayout_def]; rfl
@[simp] lemma withEntranceExit_singlePurpose (e x : Fin μ × Fin ν) (vars : LayoutAssignment μ ν) :
    (L.withEntranceExit e x).SinglePurpose vars ↔ L.SinglePurpose vars := by
  simp only [singlePurpose_def, singlePurposeZero_def, singlePurposeDisagg_def]; rfl
@[simp] lemma withEntranceExit_accessible (e x : Fin μ × Fin ν) (vars : LayoutAssignment μ ν) :
    (L.withEntranceExit e x).Accessible vars ↔ L.Accessible vars := by
  simp only [accessible_def, accessiblePark0_def, accessiblePark90_def]; rfl
@[simp] lemma withEntranceExit_flowNonneg (e x : Fin μ × Fin ν) (f : FlowAssignment μ ν) :
    (L.withEntranceExit e x).FlowNonneg f ↔ L.FlowNonneg f := by
  simp only [flowNonneg_def]; rfl
@[simp] lemma withEntranceExit_oneWayFlowDirectionBounds (e x : Fin μ × Fin ν)
    (f : FlowAssignment μ ν) (z : DirectionAssignment μ ν) (M : ℝ) :
    (L.withEntranceExit e x).OneWayFlowDirectionBounds f z M ↔
      L.OneWayFlowDirectionBounds f z M := by
  simp only [oneWayFlowDirectionBounds_def]; rfl
@[simp] lemma withEntranceExit_oneWayExitDirectionBounds (e x : Fin μ × Fin ν)
    (g : FlowAssignment μ ν) (z : DirectionAssignment μ ν) (M : ℝ) :
    (L.withEntranceExit e x).OneWayExitDirectionBounds g z M ↔
      L.OneWayExitDirectionBounds g z M := by
  simp only [oneWayExitDirectionBounds_def]; rfl
@[simp] lemma withEntranceExit_oneWayDirectionTail (e x : Fin μ × Fin ν)
    (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν) :
    (L.withEntranceExit e x).OneWayDirectionTail vars z ↔ L.OneWayDirectionTail vars z := by
  simp only [oneWayDirectionTail_def]; rfl
@[simp] lemma withEntranceExit_oneWayDirectionHead (e x : Fin μ × Fin ν)
    (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν) :
    (L.withEntranceExit e x).OneWayDirectionHead vars z ↔ L.OneWayDirectionHead vars z := by
  simp only [oneWayDirectionHead_def]; rfl
@[simp] lemma withEntranceExit_oneWayAntiParallel (e x : Fin μ × Fin ν)
    (z : DirectionAssignment μ ν) :
    (L.withEntranceExit e x).OneWayAntiParallel z ↔ L.OneWayAntiParallel z := by
  simp only [oneWayAntiParallel_def]; rfl
@[simp] lemma withEntranceExit_binaryDirection (e x : Fin μ × Fin ν)
    (z : DirectionAssignment μ ν) :
    (L.withEntranceExit e x).BinaryDirection z ↔ L.BinaryDirection z := by
  simp only [binaryDirection_def]; rfl

end TerminalUpdate

/-! ### 2. Remark 2: Optimizing entrance and exit locations -/

section Remark2Helpers

private lemma existsUnique_indicator_eq_one {α : Type*} {s : Finset α}
    {z : α → ℝ} (hz_bin : ∀ u ∈ s, z u = 0 ∨ z u = 1) (hz_sum : ∑ u ∈ s, z u = 1) :
    ∃! e, e ∈ s ∧ z e = 1 := by
  have hz_nn : ∀ u ∈ s, 0 ≤ z u := fun u hu ↦ by
    rcases hz_bin u hu with h | h <;> linarith
  have hex : ∃ e ∈ s, z e = 1 := by
    by_contra hnone; push Not at hnone
    have hsum0 : ∑ u ∈ s, z u = 0 := Finset.sum_eq_zero fun u hu ↦
      (hz_bin u hu).resolve_right (hnone u hu)
    linarith
  obtain ⟨e, he_s, he1⟩ := hex
  refine ⟨e, ⟨he_s, he1⟩, ?_⟩
  rintro u ⟨hu_s, hu1⟩
  by_contra hne
  linarith [Finset.add_le_sum hz_nn he_s hu_s (Ne.symm hne)]

private lemma indicator_eq_zero_of_ne {α : Type*} {s : Finset α}
    {z : α → ℝ} (hz_bin : ∀ u ∈ s, z u = 0 ∨ z u = 1) (hz_sum : ∑ u ∈ s, z u = 1)
    {e u : α} (he : e ∈ s) (he1 : z e = 1) (hu : u ∈ s) (hne : u ≠ e) : z u = 0 := by
  rcases hz_bin u hu with h0 | h1
  · exact h0
  · exact absurd ((existsUnique_indicator_eq_one hz_bin hz_sum).unique ⟨hu, h1⟩ ⟨he, he1⟩) hne

private lemma sum_excessAt_validDrive_eq_zero {μ ν : ℕ} (L : GridLot μ ν)
    (f : FlowAssignment μ ν) :
    ∑ u ∈ L.validDrive,
      ((∑ v ∈ L.driveAdjSet u, f.flow (u, v)) -
        ∑ v ∈ L.driveInAdjSet u, f.flow (v, u)) = 0 := by
  have hex_off : ∀ u ∉ L.validDrive, TauCeti.excessAt (L.toGridAssignment f) u = 0 := fun u hu ↦ by
    rw [excessAt_toGridAssignment]
    have h1 : ∑ v ∈ L.driveInAdjSet u, f.flow (v, u) = 0 := Finset.sum_eq_zero fun _ hv ↦
      False.elim (hu (driveDigraph_adj.mp (mem_driveInAdjSet.mp hv)).2.1)
    have h2 : ∑ v ∈ L.driveAdjSet u, f.flow (u, v) = 0 := Finset.sum_eq_zero fun _ hv ↦
      False.elim (hu (driveDigraph_adj.mp (mem_driveAdjSet.mp hv)).1)
    rw [h1, h2, sub_zero]
  have hex_valid : ∑ u ∈ L.validDrive, TauCeti.excessAt (L.toGridAssignment f) u = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ L.validDrive) fun u _ hu ↦ hex_off u hu]
    exact TauCeti.sum_excessAt _
  have hneg : ∑ u ∈ L.validDrive,
      ((∑ v ∈ L.driveAdjSet u, f.flow (u, v)) - ∑ v ∈ L.driveInAdjSet u, f.flow (v, u)) =
      - ∑ u ∈ L.validDrive, TauCeti.excessAt (L.toGridAssignment f) u := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [excessAt_toGridAssignment]; ring
  rw [hneg, hex_valid, neg_zero]

private lemma sum_neg_excessAt_eq_card_of_origin {μ ν : ℕ} {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {f : FlowAssignment μ ν} {S : Finset (Fin μ × Fin ν)}
    (hS_sub : S ⊆ L.activeDriveSet vars) (hno : L.entrance ∉ S)
    (horig : L.TwoWayFlowOrigin vars f) :
    ∑ w ∈ S, - TauCeti.excessAt (L.toGridAssignment f) w = (S.card : ℝ) := by
  rw [twoWayFlowOrigin_def] at horig
  have hterm : ∀ w ∈ S, - TauCeti.excessAt (L.toGridAssignment f) w = 1 := fun w hw ↦ by
    rw [excessAt_toGridAssignment]
    have hw_act := hS_sub hw
    have hbal := horig w (Finset.mem_sdiff.mpr ⟨(mem_activeDriveSet.mp hw_act).1,
      fun heq ↦ hno (Finset.mem_singleton.mp heq ▸ hw)⟩)
    linarith [(mem_activeDriveSet.mp hw_act).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma entranceConnected_of_twoWayOrigin {μ ν : ℕ} {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {f : FlowAssignment μ ν} {M : ℝ}
    (hb : L.BinaryLayout vars) (horig : L.TwoWayFlowOrigin vars f)
    (hhead : L.TwoWayFlowHead vars f M) (hnn : L.FlowNonneg f) :
    L.EntranceConnected vars := by
  classical
  rw [twoWayFlowHead_def (M := M)] at hhead
  rw [flowNonneg_def] at hnn
  rw [entranceConnected_def]
  intro u hu
  by_contra hnot
  let S := (L.activeDriveSet vars).filter fun w ↦
    ¬ ReflTransGen (L.activeDriveDigraph vars).Adj w L.entrance
  have hS_no : L.entrance ∉ S := fun h ↦ (Finset.mem_filter.mp h).2 ReflTransGen.refl
  have hcut : (S.card : ℝ) =
      TauCeti.arrowSum (L.toGridAssignment f) S Sᶜ -
        TauCeti.arrowSum (L.toGridAssignment f) Sᶜ S := by
    have h1 := sum_neg_excessAt_eq_card_of_origin (Finset.filter_subset _ _) hS_no horig
    rw [Finset.sum_neg_distrib, TauCeti.sum_excessAt_eq_arrowSum_sub] at h1
    linarith
  have hout0 : TauCeti.arrowSum (L.toGridAssignment f) S Sᶜ = 0 := by
    rw [TauCeti.arrowSum_def]
    refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb' ↦
      Finset.sum_eq_zero fun e _ ↦ ?_
    by_cases hb_act : b ∈ L.activeDriveSet vars
    · exfalso
      have hreach : ReflTransGen (L.activeDriveDigraph vars).Adj b L.entrance := by
        by_contra hr; exact Finset.mem_compl.mp hb' (Finset.mem_filter.mpr ⟨hb_act, hr⟩)
      exact (Finset.mem_filter.mp ha).2
        (ReflTransGen.head ⟨(Finset.mem_filter.mp ha).1, hb_act, e.down⟩ hreach)
    · have he_arc : (a, b) ∈ L.gridArcs := mem_gridArcs.mpr e.down
      have hbD : b ∈ L.validDrive := (driveDigraph_adj.mp e.down).2.1
      have hyb : vars.y b = 0 := by
        rcases ((L.binaryLayout_def vars).mp hb).2.2 b hbD with h0 | h1
        · exact h0
        · exact absurd (mem_activeDriveSet.mpr ⟨hbD, h1⟩) hb_act
      have hle := hhead (a, b) he_arc
      rw [hyb, mul_zero] at hle; rw [toGridAssignment_def]
      exact le_antisymm hle (hnn (a, b) he_arc)
  have hin_nn : 0 ≤ TauCeti.arrowSum (L.toGridAssignment f) Sᶜ S :=
    TauCeti.arrowSum_nonneg (fun a b e ↦ hnn (a, b) (mem_gridArcs.mpr e.down)) Sᶜ S
  have hS_pos : (0 : ℝ) < S.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hnot⟩⟩)
  linarith

private lemma oneWayDirectedConnected_of_origins {μ ν : ℕ} {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν}
    {M : ℝ} (hb : L.BinaryLayout vars) (hf_orig : L.TwoWayFlowOrigin vars f)
    (hg_orig : L.OneWayExitOrigin vars g) (hf_nn : L.FlowNonneg f) (hg_nn : L.FlowNonneg g)
    (hfz : L.OneWayFlowDirectionBounds f z M) (hgz : L.OneWayExitDirectionBounds g z M)
    (hzt : L.OneWayDirectionTail vars z) (hzh : L.OneWayDirectionHead vars z)
    (hbz : L.BinaryDirection z) :
    L.OneWayDirectedConnected vars z := by
  classical
  rw [oneWayExitOrigin_def] at hg_orig
  rw [flowNonneg_def] at hf_nn hg_nn
  rw [L.oneWayDirectedConnected_def vars z]
  intro u hu
  constructor
  · by_contra hnot
    let S := (L.activeDriveSet vars).filter fun w ↦
      ¬ ReflTransGen (L.zActiveDigraph z).Adj w L.entrance
    have hS_no : L.entrance ∉ S := fun h ↦ (Finset.mem_filter.mp h).2 ReflTransGen.refl
    have hcut : (S.card : ℝ) =
        TauCeti.arrowSum (L.toGridAssignment f) S Sᶜ -
          TauCeti.arrowSum (L.toGridAssignment f) Sᶜ S := by
      have h1 := sum_neg_excessAt_eq_card_of_origin (Finset.filter_subset _ _) hS_no hf_orig
      rw [Finset.sum_neg_distrib, TauCeti.sum_excessAt_eq_arrowSum_sub] at h1
      linarith
    have hout0 : TauCeti.arrowSum (L.toGridAssignment f) S Sᶜ = 0 := by
      rw [TauCeti.arrowSum_def]
      refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb' ↦
        Finset.sum_eq_zero fun e _ ↦ ?_
      have he : (a, b) ∈ L.gridArcs := mem_gridArcs.mpr e.down
      rcases ((L.binaryDirection_def z).mp hbz) (a, b) he with hz0 | hz1
      · have hle := ((L.oneWayFlowDirectionBounds_def f z M).mp hfz (a, b) he).2
        rw [hz0, mul_zero] at hle; rw [toGridAssignment_def]
        exact le_antisymm hle (hf_nn (a, b) he)
      · exfalso
        have hbD : b ∈ L.validDrive := (driveDigraph_adj.mp e.down).2.1
        have hyb1 : vars.y b = 1 := by
          have hle := (L.oneWayDirectionHead_def vars z).mp hzh (a, b) he
          rcases ((L.binaryLayout_def vars).mp hb).2.2 b hbD with h0 | h1 <;> linarith
        have hreach : ReflTransGen (L.zActiveDigraph z).Adj b L.entrance := by
          by_contra hr
          exact Finset.mem_compl.mp hb'
            (Finset.mem_filter.mpr ⟨mem_activeDriveSet.mpr ⟨hbD, hyb1⟩, hr⟩)
        exact (Finset.mem_filter.mp ha).2
          (ReflTransGen.head (zActiveDigraph_adj.mpr ⟨he, hz1⟩) hreach)
    have hin_nn : 0 ≤ TauCeti.arrowSum (L.toGridAssignment f) Sᶜ S :=
      TauCeti.arrowSum_nonneg (fun a b e ↦ hf_nn (a, b) (mem_gridArcs.mpr e.down)) Sᶜ S
    have hpos : (0 : ℝ) < S.card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hnot⟩⟩)
    linarith
  · by_contra hnot
    let S := (L.activeDriveSet vars).filter fun w ↦
      ¬ ReflTransGen (L.zActiveDigraph z).Adj L.exit w
    have hS_no : L.exit ∉ S := fun h ↦ (Finset.mem_filter.mp h).2 ReflTransGen.refl
    have hcut_eq : ∑ w ∈ S, TauCeti.excessAt (L.toGridAssignment g) w =
        TauCeti.arrowSum (L.toGridAssignment g) Sᶜ S -
          TauCeti.arrowSum (L.toGridAssignment g) S Sᶜ :=
      TauCeti.sum_excessAt_eq_arrowSum_sub _ _
    have hlhs : ∑ w ∈ S, TauCeti.excessAt (L.toGridAssignment g) w = (S.card : ℝ) := by
      have hterm : ∀ w ∈ S, TauCeti.excessAt (L.toGridAssignment g) w = 1 := fun w hw ↦ by
        rw [excessAt_toGridAssignment]
        have hw_act := (Finset.mem_filter.mp hw).1
        have hbal := hg_orig w (Finset.mem_sdiff.mpr ⟨(mem_activeDriveSet.mp hw_act).1,
          fun heq ↦ hS_no (Finset.mem_singleton.mp heq ▸ hw)⟩)
        linarith [(mem_activeDriveSet.mp hw_act).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hin0 : TauCeti.arrowSum (L.toGridAssignment g) Sᶜ S = 0 := by
      rw [TauCeti.arrowSum_def]
      refine Finset.sum_eq_zero fun a ha' ↦ Finset.sum_eq_zero fun b hbS ↦
        Finset.sum_eq_zero fun e _ ↦ ?_
      have he : (a, b) ∈ L.gridArcs := mem_gridArcs.mpr e.down
      rcases ((L.binaryDirection_def z).mp hbz) (a, b) he with hz0 | hz1
      · have hle := ((L.oneWayExitDirectionBounds_def g z M).mp hgz (a, b) he).2
        rw [hz0, mul_zero] at hle; rw [toGridAssignment_def]
        exact le_antisymm hle (hg_nn (a, b) he)
      · exfalso
        have haD : a ∈ L.validDrive := (driveDigraph_adj.mp e.down).1
        have hya1 : vars.y a = 1 := by
          have hle := (L.oneWayDirectionTail_def vars z).mp hzt (a, b) he
          rcases ((L.binaryLayout_def vars).mp hb).2.2 a haD with h0 | h1 <;> linarith
        have hreach : ReflTransGen (L.zActiveDigraph z).Adj L.exit a := by
          by_contra hr
          exact Finset.mem_compl.mp ha'
            (Finset.mem_filter.mpr ⟨mem_activeDriveSet.mpr ⟨haD, hya1⟩, hr⟩)
        exact (Finset.mem_filter.mp hbS).2
          (ReflTransGen.tail hreach (zActiveDigraph_adj.mpr ⟨he, hz1⟩))
    have hout_nn : 0 ≤ TauCeti.arrowSum (L.toGridAssignment g) S Sᶜ :=
      TauCeti.arrowSum_nonneg (fun a b e ↦ hg_nn (a, b) (mem_gridArcs.mpr e.down)) S Sᶜ
    have hpos : (0 : ℝ) < S.card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hnot⟩⟩)
    linarith

end Remark2Helpers

section Remark2TwoWay

variable {μ ν : ℕ} (L : GridLot μ ν)

/-- Two-way dummy super-sink formulation from Remark 2 (`main_v3.tex:623`): optimizes the
entrance/exit location over `B_in` using dummy arc flows `f_in` and binary indicators `z_in`. -/
def OptimizedEntranceTwoWay (B_in : Finset (Fin μ × Fin ν))
    (vars : LayoutAssignment μ ν) (f : FlowAssignment μ ν)
    (f_in z_in : Fin μ × Fin ν → ℝ) (M : ℝ := (L.validDrive.card : ℝ)) : Prop :=
  L.SinglePurpose vars ∧ L.Accessible vars ∧ L.BinaryLayout vars ∧
    (∀ u ∈ L.existingDrive, vars.y u = 1) ∧
    L.TwoWayFlowTail vars f M ∧ L.TwoWayFlowHead vars f M ∧ L.FlowNonneg f ∧
    (∀ u ∈ B_in, 0 ≤ f_in u ∧ f_in u ≤ M * z_in u ∧
      (z_in u = 0 ∨ z_in u = 1) ∧ z_in u ≤ vars.y u) ∧
    ∑ u ∈ B_in, z_in u = 1 ∧
    ∀ u ∈ L.validDrive,
      (∑ v ∈ L.driveAdjSet u, f.flow (u, v)) + (if u ∈ B_in then f_in u else 0) -
        (∑ v ∈ L.driveInAdjSet u, f.flow (v, u)) = vars.y u

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OptimizedEntranceTwoWay`. -/
lemma optimizedEntranceTwoWay_def (B_in : Finset (Fin μ × Fin ν))
    (vars : LayoutAssignment μ ν) (f : FlowAssignment μ ν)
    (f_in z_in : Fin μ × Fin ν → ℝ) (M : ℝ := (L.validDrive.card : ℝ)) :
    L.OptimizedEntranceTwoWay B_in vars f f_in z_in M ↔
      L.SinglePurpose vars ∧ L.Accessible vars ∧ L.BinaryLayout vars ∧
        (∀ u ∈ L.existingDrive, vars.y u = 1) ∧
        L.TwoWayFlowTail vars f M ∧ L.TwoWayFlowHead vars f M ∧ L.FlowNonneg f ∧
        (∀ u ∈ B_in, 0 ≤ f_in u ∧ f_in u ≤ M * z_in u ∧
          (z_in u = 0 ∨ z_in u = 1) ∧ z_in u ≤ vars.y u) ∧
        ∑ u ∈ B_in, z_in u = 1 ∧
        ∀ u ∈ L.validDrive,
          (∑ v ∈ L.driveAdjSet u, f.flow (u, v)) + (if u ∈ B_in then f_in u else 0) -
            (∑ v ∈ L.driveInAdjSet u, f.flow (v, u)) = vars.y u := Iff.rfl

/-- Total dummy super-sink inflow equals the total number of active driving fields when
`B_in ⊆ D`. -/
theorem optimizedEntranceTwoWay_sum_fin {L : GridLot μ ν}
    {B_in : Finset (Fin μ × Fin ν)} {vars : LayoutAssignment μ ν} {f : FlowAssignment μ ν}
    {f_in z_in : Fin μ × Fin ν → ℝ} {M : ℝ} (hB : B_in ⊆ L.validDrive)
    (hopt : L.OptimizedEntranceTwoWay B_in vars f f_in z_in M) :
    ∑ u ∈ B_in, f_in u = ∑ u ∈ L.validDrive, vars.y u := by
  have hsum :
      ∑ u ∈ L.validDrive,
        ((∑ v ∈ L.driveAdjSet u, f.flow (u, v)) + (if u ∈ B_in then f_in u else 0) -
          ∑ v ∈ L.driveInAdjSet u, f.flow (v, u)) =
        ∑ u ∈ L.validDrive, vars.y u :=
    Finset.sum_congr rfl fun u hu ↦ hopt.2.2.2.2.2.2.2.2.2 u hu
  have hsplit :
      ∑ u ∈ L.validDrive,
        ((∑ v ∈ L.driveAdjSet u, f.flow (u, v)) + (if u ∈ B_in then f_in u else 0) -
          ∑ v ∈ L.driveInAdjSet u, f.flow (v, u)) =
        (∑ u ∈ L.validDrive,
          ((∑ v ∈ L.driveAdjSet u, f.flow (u, v)) -
            ∑ v ∈ L.driveInAdjSet u, f.flow (v, u))) +
          ∑ u ∈ L.validDrive, (if u ∈ B_in then f_in u else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  have hite : ∑ u ∈ L.validDrive, (if u ∈ B_in then f_in u else 0) = ∑ u ∈ B_in, f_in u := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hB]
  rw [hsplit, sum_excessAt_validDrive_eq_zero, zero_add, hite] at hsum
  exact hsum

/-- Any feasible solution to the two-way super-sink formulation selects a unique entrance
`e ∈ B_in` with `z_in e = 1`, fixes `Q ∪ {e}` active, and induces two-way entrance connectivity.
-/
theorem optimizedEntranceTwoWay_exists_entrance_connected {L : GridLot μ ν}
    {B_in : Finset (Fin μ × Fin ν)} {vars : LayoutAssignment μ ν} {f : FlowAssignment μ ν}
    {f_in z_in : Fin μ × Fin ν → ℝ} {M : ℝ} (hB : B_in ⊆ L.validDrive)
    (hopt : L.OptimizedEntranceTwoWay B_in vars f f_in z_in M) :
    ∃! e, e ∈ B_in ∧ z_in e = 1 ∧
      (L.withEntrance e).FixedTwoWayDrive vars ∧
      (L.withEntrance e).EntranceConnected vars := by
  classical
  rcases hopt with ⟨-, -, hb, hQ, -, hhead, hfnn, hBin_spec, hsum1, hcons⟩
  have hz_bin : ∀ u ∈ B_in, z_in u = 0 ∨ z_in u = 1 := fun u hu ↦ (hBin_spec u hu).2.2.1
  obtain ⟨e, ⟨he_in, he1⟩, he_uniq⟩ := existsUnique_indicator_eq_one hz_bin hsum1
  have hfix : (L.withEntrance e).FixedTwoWayDrive vars := by
    rw [fixedTwoWayDrive_def]
    intro a ha
    rcases Finset.mem_union.mp ha with haQ | haE
    · exact hQ a haQ
    · rw [withEntrance_entrance, Finset.mem_singleton] at haE
      rw [haE]
      have hle : (1 : ℝ) ≤ vars.y e := he1 ▸ (hBin_spec e he_in).2.2.2
      rcases ((L.binaryLayout_def vars).mp hb).2.2 e (hB he_in) with h0 | h1 <;> linarith
  have horig : (L.withEntrance e).TwoWayFlowOrigin vars f := by
    rw [twoWayFlowOrigin_def]
    intro u hu
    rw [withEntrance_validDrive, withEntrance_entrance, Finset.mem_sdiff,
      Finset.mem_singleton] at hu
    have hcons_u := hcons u hu.1
    have hfin0 : (if u ∈ B_in then f_in u else 0) = 0 := by
      split_ifs with hu_in
      · have hz0 := indicator_eq_zero_of_ne hz_bin hsum1 he_in he1 hu_in hu.2
        have hspec := hBin_spec u hu_in
        rw [hz0, mul_zero] at hspec
        exact le_antisymm hspec.2.1 hspec.1
      · rfl
    rw [withEntrance_driveAdjSet, withEntrance_driveInAdjSet]
    linarith
  have hconn : (L.withEntrance e).EntranceConnected vars :=
    entranceConnected_of_twoWayOrigin ((withEntrance_binaryLayout L e vars).mpr hb) horig
      ((withEntrance_twoWayFlowHead L e vars f M).mpr hhead)
      ((withEntrance_flowNonneg L e f).mpr hfnn)
  refine ⟨e, ⟨he_in, he1, hfix, hconn⟩, ?_⟩
  rintro e' ⟨he'_in, he'1, -⟩
  exact he_uniq e' ⟨he'_in, he'1⟩

/-- When `M ≥ L.defaultBigM`, two-way super-sink feasibility yields a full two-way MIP feasible
flow for the selected entrance `e ∈ B_in`. -/
theorem optimizedEntranceTwoWay_exists_twoWayMIPFeasible {L : GridLot μ ν}
    {B_in : Finset (Fin μ × Fin ν)} {vars : LayoutAssignment μ ν} {f : FlowAssignment μ ν}
    {f_in z_in : Fin μ × Fin ν → ℝ} {M : ℝ} (hB : B_in ⊆ L.validDrive)
    (hM : L.defaultBigM ≤ M) (hopt : L.OptimizedEntranceTwoWay B_in vars f f_in z_in M) :
    ∃ e ∈ B_in, z_in e = 1 ∧ ∃ f', (L.withEntrance e).TwoWayMIPFeasible vars f' M := by
  obtain ⟨e, ⟨he_in, he1, hfix, hconn⟩, _⟩ :=
    optimizedEntranceTwoWay_exists_entrance_connected hB hopt
  obtain ⟨f', -, hf'⟩ := exists_integral_twoWayConnectivity_of_entranceConnected
    (L := L.withEntrance e) (hB he_in) ((withEntrance_binaryLayout L e vars).mpr hopt.2.2.1)
    hfix hconn (by simpa using hM)
  refine ⟨e, he_in, he1, f', ?_⟩
  rw [twoWayMIPFeasible_def (M := M)]
  exact ⟨(withEntrance_singlePurpose L e vars).mpr hopt.1,
    (withEntrance_accessible L e vars).mpr hopt.2.1, hf', hfix,
    (withEntrance_binaryLayout L e vars).mpr hopt.2.2.1⟩

private lemma withEntrance_fixedTwoWayDrive_iff {μ ν : ℕ} (L : GridLot μ ν)
    (e : Fin μ × Fin ν) (vars : LayoutAssignment μ ν) :
    (L.withEntrance e).FixedTwoWayDrive vars ↔
      ∀ a ∈ L.existingDrive ∪ {e}, vars.y a = 1 := by
  simp only [fixedTwoWayDrive_def, withEntrance_existingDrive, withEntrance_entrance]

/-- Converse direction for two-way entrance optimization: any fixed-entrance two-way MIP solution
at `e ∈ B_in` embeds into the super-sink formulation when `|D| ≤ M`. -/
theorem optimizedEntranceTwoWay_of_twoWayMIPFeasible {L : GridLot μ ν}
    {B_in : Finset (Fin μ × Fin ν)} {vars : LayoutAssignment μ ν} {f : FlowAssignment μ ν}
    {e : Fin μ × Fin ν} {M : ℝ} (hB : B_in ⊆ L.validDrive) (he : e ∈ B_in)
    (hM : (L.validDrive.card : ℝ) ≤ M)
    (hmip : (L.withEntrance e).TwoWayMIPFeasible vars f M) :
    ∃ f_in z_in, L.OptimizedEntranceTwoWay B_in vars f f_in z_in M := by
  classical
  rw [twoWayMIPFeasible_def (M := M)] at hmip
  rcases hmip with ⟨hsp, hacc, hconn, hfix, hb⟩
  have hbL : L.BinaryLayout vars := (withEntrance_binaryLayout L e vars).mp hb
  rw [twoWayConnectivity_def (M := M)] at hconn
  rcases hconn with ⟨horig, hdest, htail, hhead, hfnn⟩
  have hfix' : ∀ a ∈ L.existingDrive ∪ {e}, vars.y a = 1 :=
    (withEntrance_fixedTwoWayDrive_iff L e vars).mp hfix
  have hy_nn : ∀ w ∈ L.validDrive, 0 ≤ vars.y w := fun w hw ↦
    ((L.nonnegLayout_def vars).mp hbL.nonneg).2.2 w hw
  have hsum_nn : 0 ≤ ∑ w ∈ L.validDrive, vars.y w := Finset.sum_nonneg hy_nn
  have hsum_le : ∑ w ∈ L.validDrive, vars.y w ≤ (L.validDrive.card : ℝ) := by
    calc ∑ w ∈ L.validDrive, vars.y w
        ≤ ∑ _w ∈ L.validDrive, (1 : ℝ) := Finset.sum_le_sum fun w hw ↦ by
          rcases ((L.binaryLayout_def vars).mp hbL).2.2 w hw with h0 | h1 <;> linarith
      _ = (L.validDrive.card : ℝ) := by simp
  have hye : vars.y e = 1 := hfix' e (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  refine ⟨fun u ↦ if u = e then ∑ w ∈ L.validDrive, vars.y w else 0,
    fun u ↦ if u = e then 1 else 0, ?_⟩
  refine ⟨(withEntrance_singlePurpose L e vars).mp hsp,
    (withEntrance_accessible L e vars).mp hacc, hbL,
    fun u hu ↦ hfix' u (Finset.mem_union_left _ hu),
    (withEntrance_twoWayFlowTail L e vars f M).mp htail,
    (withEntrance_twoWayFlowHead L e vars f M).mp hhead,
    (withEntrance_flowNonneg L e f).mp hfnn, ?_, by simp [he], ?_⟩
  · intro u hu
    by_cases hue : u = e
    · rw [hue]; simp [hsum_nn, hsum_le.trans hM, hye]
    · simp [hue, hy_nn u (hB hu)]
  · intro u hu
    by_cases hue : u = e
    · rw [hue]
      have hout0 : ∑ v ∈ L.driveAdjSet e, f.flow (e, v) = 0 := by
        have h := outflow_entrance_eq_zero (L := L.withEntrance e)
          (by simpa using hB he) hfix horig hdest hfnn
        exact Finset.sum_eq_zero fun v hv ↦ h v (by simpa using hv)
      rw [twoWayFlowDest_def] at hdest
      have hdest' : ∑ v ∈ L.driveInAdjSet e, f.flow (v, e) =
          (∑ w ∈ L.validDrive, vars.y w) - 1 := by simpa using hdest
      simp [he, hout0, hdest', hye]
    · have horig_u := ((L.withEntrance e).twoWayFlowOrigin_def vars f).mp horig u
        (Finset.mem_sdiff.mpr ⟨by simpa using hu, by simpa [Finset.mem_singleton] using hue⟩)
      simp only [withEntrance_driveAdjSet, withEntrance_driveInAdjSet] at horig_u
      simp [hue, horig_u]

/-- Exact equivalence between the Remark 2 two-way super-sink formulation and fixed-entrance
two-way MIP feasibility over `e ∈ B_in` (when `B_in ⊆ D` and `|D| ≤ M`). -/
theorem exists_optimizedEntranceTwoWay_iff {L : GridLot μ ν}
    {B_in : Finset (Fin μ × Fin ν)} {vars : LayoutAssignment μ ν} {M : ℝ}
    (hB : B_in ⊆ L.validDrive) (hM : (L.validDrive.card : ℝ) ≤ M) :
    (∃ f f_in z_in, L.OptimizedEntranceTwoWay B_in vars f f_in z_in M) ↔
      ∃ e ∈ B_in, ∃ f, (L.withEntrance e).TwoWayMIPFeasible vars f M := by
  constructor
  · rintro ⟨f, f_in, z_in, hopt⟩
    have hM' : L.defaultBigM ≤ M := by rw [defaultBigM_def]; linarith
    obtain ⟨e, he_in, _, f', hmip⟩ :=
      optimizedEntranceTwoWay_exists_twoWayMIPFeasible hB hM' hopt
    exact ⟨e, he_in, f', hmip⟩
  · rintro ⟨e, he_in, f, hmip⟩
    obtain ⟨f_in, z_in, hopt⟩ :=
      optimizedEntranceTwoWay_of_twoWayMIPFeasible hB he_in hM hmip
    exact ⟨f, f_in, z_in, hopt⟩

end Remark2TwoWay

section Remark2OneWay

variable {μ ν : ℕ} (L : GridLot μ ν)

/-- One-way dummy super-sink and super-source formulation from Remark 2 (`main_v3.tex:625`):
selects one entrance anchor `e ∈ B_in` and one exit anchor `x ∈ B_out` with non-overlapping
driving-cell footprints. -/
def OptimizedEntranceExitOneWay (B_in B_out : Finset (Fin μ × Fin ν))
    (vars : LayoutAssignment μ ν) (f g : FlowAssignment μ ν)
    (z : DirectionAssignment μ ν) (f_in z_in g_out z_out : Fin μ × Fin ν → ℝ)
    (M : ℝ := (L.validDrive.card : ℝ)) : Prop :=
  L.SinglePurpose vars ∧ L.Accessible vars ∧ L.BinaryLayout vars ∧
    (∀ u ∈ L.existingDrive, vars.y u = 1) ∧
    L.FlowNonneg f ∧ L.FlowNonneg g ∧
    L.OneWayFlowDirectionBounds f z M ∧ L.OneWayExitDirectionBounds g z M ∧
    L.OneWayDirectionTail vars z ∧ L.OneWayDirectionHead vars z ∧
    L.OneWayAntiParallel z ∧ L.BinaryDirection z ∧
    (∀ u ∈ B_in, 0 ≤ f_in u ∧ f_in u ≤ M * z_in u ∧
      (z_in u = 0 ∨ z_in u = 1) ∧ z_in u ≤ vars.y u) ∧
    ∑ u ∈ B_in, z_in u = 1 ∧
    (∀ v ∈ B_out, 0 ≤ g_out v ∧ g_out v ≤ M * z_out v ∧
      (z_out v = 0 ∨ z_out v = 1) ∧ z_out v ≤ vars.y v) ∧
    ∑ v ∈ B_out, z_out v = 1 ∧
    (∀ u ∈ B_in, ∀ v ∈ B_out,
      ¬ Disjoint (L.driveCells u) (L.driveCells v) → z_in u + z_out v ≤ 1) ∧
    (∀ u ∈ L.validDrive,
      (∑ v ∈ L.driveAdjSet u, f.flow (u, v)) + (if u ∈ B_in then f_in u else 0) -
        (∑ v ∈ L.driveInAdjSet u, f.flow (v, u)) = vars.y u) ∧
    (∀ u ∈ L.validDrive,
      (∑ v ∈ L.driveInAdjSet u, g.flow (v, u)) + (if u ∈ B_out then g_out u else 0) -
        (∑ v ∈ L.driveAdjSet u, g.flow (u, v)) = vars.y u)

/-- Definitional unfolding of
`Papers.arxiv_2506_09961.GridLot.OptimizedEntranceExitOneWay`. -/
lemma optimizedEntranceExitOneWay_def (B_in B_out : Finset (Fin μ × Fin ν))
    (vars : LayoutAssignment μ ν) (f g : FlowAssignment μ ν)
    (z : DirectionAssignment μ ν) (f_in z_in g_out z_out : Fin μ × Fin ν → ℝ)
    (M : ℝ := (L.validDrive.card : ℝ)) :
    L.OptimizedEntranceExitOneWay B_in B_out vars f g z f_in z_in g_out z_out M ↔
      L.SinglePurpose vars ∧ L.Accessible vars ∧ L.BinaryLayout vars ∧
        (∀ u ∈ L.existingDrive, vars.y u = 1) ∧
        L.FlowNonneg f ∧ L.FlowNonneg g ∧
        L.OneWayFlowDirectionBounds f z M ∧ L.OneWayExitDirectionBounds g z M ∧
        L.OneWayDirectionTail vars z ∧ L.OneWayDirectionHead vars z ∧
        L.OneWayAntiParallel z ∧ L.BinaryDirection z ∧
        (∀ u ∈ B_in, 0 ≤ f_in u ∧ f_in u ≤ M * z_in u ∧
          (z_in u = 0 ∨ z_in u = 1) ∧ z_in u ≤ vars.y u) ∧
        ∑ u ∈ B_in, z_in u = 1 ∧
        (∀ v ∈ B_out, 0 ≤ g_out v ∧ g_out v ≤ M * z_out v ∧
          (z_out v = 0 ∨ z_out v = 1) ∧ z_out v ≤ vars.y v) ∧
        ∑ v ∈ B_out, z_out v = 1 ∧
        (∀ u ∈ B_in, ∀ v ∈ B_out,
          ¬ Disjoint (L.driveCells u) (L.driveCells v) → z_in u + z_out v ≤ 1) ∧
        (∀ u ∈ L.validDrive,
          (∑ v ∈ L.driveAdjSet u, f.flow (u, v)) + (if u ∈ B_in then f_in u else 0) -
            (∑ v ∈ L.driveInAdjSet u, f.flow (v, u)) = vars.y u) ∧
        (∀ u ∈ L.validDrive,
          (∑ v ∈ L.driveInAdjSet u, g.flow (v, u)) + (if u ∈ B_out then g_out u else 0) -
            (∑ v ∈ L.driveAdjSet u, g.flow (u, v)) = vars.y u) := Iff.rfl

/-- Any feasible solution to the one-way terminal optimization model selects disjoint entrance
`e ∈ B_in` and exit `x ∈ B_out` (with `e ≠ x`), fixes `Q ∪ {e, x}` active, and induces directed
`z`-connectivity. -/
theorem optimizedEntranceExitOneWay_exists_disjoint_terminals {L : GridLot μ ν}
    {B_in B_out : Finset (Fin μ × Fin ν)} {vars : LayoutAssignment μ ν}
    {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν}
    {f_in z_in g_out z_out : Fin μ × Fin ν → ℝ} {M : ℝ}
    (hBin : B_in ⊆ L.validDrive) (hBout : B_out ⊆ L.validDrive) (hdw : 0 < L.driveWidth)
    (hopt : L.OptimizedEntranceExitOneWay B_in B_out vars f g z f_in z_in g_out z_out M) :
    ∃ e ∈ B_in, ∃ x ∈ B_out, z_in e = 1 ∧ z_out x = 1 ∧
      Disjoint (L.driveCells e) (L.driveCells x) ∧ e ≠ x ∧
      (L.withEntranceExit e x).FixedOneWayDrive vars ∧
      (L.withEntranceExit e x).OneWayDirectedConnected vars z := by
  classical
  rcases hopt with ⟨-, -, hb, hQ, hf_nn, hg_nn, hfz, hgz, hzt, hzh, -, hbz,
    hBin_spec, hsum_in, hBout_spec, hsum_out, hnonov, hf_cons, hg_cons⟩
  have hzin_bin : ∀ u ∈ B_in, z_in u = 0 ∨ z_in u = 1 := fun u hu ↦ (hBin_spec u hu).2.2.1
  have hzout_bin : ∀ v ∈ B_out, z_out v = 0 ∨ z_out v = 1 := fun v hv ↦ (hBout_spec v hv).2.2.1
  obtain ⟨e, ⟨he_in, he1⟩, -⟩ := existsUnique_indicator_eq_one hzin_bin hsum_in
  obtain ⟨x, ⟨hx_out, hx1⟩, -⟩ := existsUnique_indicator_eq_one hzout_bin hsum_out
  have hdisj : Disjoint (L.driveCells e) (L.driveCells x) := by
    by_contra hnot; linarith [hnonov e he_in x hx_out hnot]
  have hne : e ≠ x := by
    intro heq; subst heq
    exact Finset.disjoint_left.mp hdisj (self_mem_rectCells hdw hdw) (self_mem_rectCells hdw hdw)
  have hfix : (L.withEntranceExit e x).FixedOneWayDrive vars := by
    rw [fixedOneWayDrive_def]
    intro a ha
    rcases Finset.mem_union.mp ha with haQ | haEX
    · exact hQ a haQ
    · rw [withEntranceExit_entrance, withEntranceExit_exit, Finset.mem_insert,
        Finset.mem_singleton] at haEX
      rcases haEX with ha_eq | ha_eq
      · rw [ha_eq]
        have hle : (1 : ℝ) ≤ vars.y e := he1 ▸ (hBin_spec e he_in).2.2.2
        rcases ((L.binaryLayout_def vars).mp hb).2.2 e (hBin he_in) with h0 | h1 <;> linarith
      · rw [ha_eq]
        have hle : (1 : ℝ) ≤ vars.y x := hx1 ▸ (hBout_spec x hx_out).2.2.2
        rcases ((L.binaryLayout_def vars).mp hb).2.2 x (hBout hx_out) with h0 | h1 <;> linarith
  have hf_orig : (L.withEntranceExit e x).TwoWayFlowOrigin vars f := by
    rw [twoWayFlowOrigin_def]
    intro u hu
    rw [withEntranceExit_validDrive, withEntranceExit_entrance, Finset.mem_sdiff,
      Finset.mem_singleton] at hu
    have hu_cons := hf_cons u hu.1
    have hfin0 : (if u ∈ B_in then f_in u else 0) = 0 := by
      split_ifs with hu_in
      · have hz0 := indicator_eq_zero_of_ne hzin_bin hsum_in he_in he1 hu_in hu.2
        have hspec := hBin_spec u hu_in
        rw [hz0, mul_zero] at hspec
        exact le_antisymm hspec.2.1 hspec.1
      · rfl
    rw [withEntranceExit_driveAdjSet, withEntranceExit_driveInAdjSet]
    linarith
  have hg_orig : (L.withEntranceExit e x).OneWayExitOrigin vars g := by
    rw [oneWayExitOrigin_def]
    intro u hu
    rw [withEntranceExit_validDrive, withEntranceExit_exit, Finset.mem_sdiff,
      Finset.mem_singleton] at hu
    have hu_cons := hg_cons u hu.1
    have hgout0 : (if u ∈ B_out then g_out u else 0) = 0 := by
      split_ifs with hu_out
      · have hz0 := indicator_eq_zero_of_ne hzout_bin hsum_out hx_out hx1 hu_out hu.2
        have hspec := hBout_spec u hu_out
        rw [hz0, mul_zero] at hspec
        exact le_antisymm hspec.2.1 hspec.1
      · rfl
    rw [withEntranceExit_driveInAdjSet, withEntranceExit_driveAdjSet]
    linarith
  have hconn := oneWayDirectedConnected_of_origins
    ((withEntranceExit_binaryLayout L e x vars).mpr hb) hf_orig hg_orig
    ((withEntranceExit_flowNonneg L e x f).mpr hf_nn)
    ((withEntranceExit_flowNonneg L e x g).mpr hg_nn)
    ((withEntranceExit_oneWayFlowDirectionBounds L e x f z M).mpr hfz)
    ((withEntranceExit_oneWayExitDirectionBounds L e x g z M).mpr hgz)
    ((withEntranceExit_oneWayDirectionTail L e x vars z).mpr hzt)
    ((withEntranceExit_oneWayDirectionHead L e x vars z).mpr hzh)
    ((withEntranceExit_binaryDirection L e x z).mpr hbz)
  exact ⟨e, he_in, x, hx_out, he1, hx1, hdisj, hne, hfix, hconn⟩

private lemma withEntranceExit_fixedOneWayDrive_iff {μ ν : ℕ} (L : GridLot μ ν)
    (e x : Fin μ × Fin ν) (vars : LayoutAssignment μ ν) :
    (L.withEntranceExit e x).FixedOneWayDrive vars ↔
      ∀ a ∈ L.existingDrive ∪ {e, x}, vars.y a = 1 := by
  simp only [fixedOneWayDrive_def, withEntranceExit_existingDrive,
    withEntranceExit_entrance, withEntranceExit_exit]

/-- Converse direction for one-way entrance/exit optimization: any fixed-terminal one-way MIP
solution at disjoint `e ∈ B_in` and `x ∈ B_out` embeds into `OptimizedEntranceExitOneWay` when
`|D| ≤ M`. -/
theorem optimizedEntranceExitOneWay_of_oneWayMIPFeasible {L : GridLot μ ν}
    {B_in B_out : Finset (Fin μ × Fin ν)} {vars : LayoutAssignment μ ν}
    {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {e x : Fin μ × Fin ν} {M : ℝ}
    (hBin : B_in ⊆ L.validDrive) (hBout : B_out ⊆ L.validDrive)
    (he : e ∈ B_in) (hx : x ∈ B_out) (hdisj : Disjoint (L.driveCells e) (L.driveCells x))
    (hM : (L.validDrive.card : ℝ) ≤ M)
    (hmip : (L.withEntranceExit e x).OneWayMIPFeasible vars f g z M) :
    ∃ f_in z_in g_out z_out,
      L.OptimizedEntranceExitOneWay B_in B_out vars f g z f_in z_in g_out z_out M := by
  classical
  rw [oneWayMIPFeasible_def (M := M)] at hmip
  rcases hmip with ⟨hsp, hacc, hconn, hfix, hb⟩
  have hbL : L.BinaryLayout vars := (withEntranceExit_binaryLayout L e x vars).mp hb
  have hfix' : ∀ a ∈ L.existingDrive ∪ {e, x}, vars.y a = 1 :=
    (withEntranceExit_fixedOneWayDrive_iff L e x vars).mp hfix
  have hconn' := ((L.withEntranceExit e x).oneWayConnectivity_def vars f g z M).mp hconn
  rcases hconn' with ⟨hf_orig, hf_dest, hf_nn, hg_dest, hg_orig, hg_nn,
    hfz, hgz, hzt, hzh, hanti, hbz⟩
  have hy_nn : ∀ w ∈ L.validDrive, 0 ≤ vars.y w := fun w hw ↦
    ((L.nonnegLayout_def vars).mp hbL.nonneg).2.2 w hw
  have hsum_nn : 0 ≤ ∑ w ∈ L.validDrive, vars.y w := Finset.sum_nonneg hy_nn
  have hsum_le : ∑ w ∈ L.validDrive, vars.y w ≤ (L.validDrive.card : ℝ) := by
    calc ∑ w ∈ L.validDrive, vars.y w
        ≤ ∑ _w ∈ L.validDrive, (1 : ℝ) := Finset.sum_le_sum fun w hw ↦ by
          rcases ((L.binaryLayout_def vars).mp hbL).2.2 w hw with h0 | h1 <;> linarith
      _ = (L.validDrive.card : ℝ) := by simp
  have hye : vars.y e = 1 :=
    hfix' e (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have hyx : vars.y x = 1 :=
    hfix' x (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  refine ⟨fun u ↦ if u = e then ∑ w ∈ L.validDrive, vars.y w else 0,
    fun u ↦ if u = e then 1 else 0,
    fun v ↦ if v = x then ∑ w ∈ L.validDrive, vars.y w else 0,
    fun v ↦ if v = x then 1 else 0, ?_⟩
  refine ⟨(withEntranceExit_singlePurpose L e x vars).mp hsp,
    (withEntranceExit_accessible L e x vars).mp hacc, hbL,
    fun u hu ↦ hfix' u (Finset.mem_union_left _ hu),
    (withEntranceExit_flowNonneg L e x f).mp hf_nn,
    (withEntranceExit_flowNonneg L e x g).mp hg_nn,
    (withEntranceExit_oneWayFlowDirectionBounds L e x f z M).mp hfz,
    (withEntranceExit_oneWayExitDirectionBounds L e x g z M).mp hgz,
    (withEntranceExit_oneWayDirectionTail L e x vars z).mp hzt,
    (withEntranceExit_oneWayDirectionHead L e x vars z).mp hzh,
    (withEntranceExit_oneWayAntiParallel L e x z).mp hanti,
    (withEntranceExit_binaryDirection L e x z).mp hbz,
    ?_, by simp [he], ?_, by simp [hx], ?_, ?_, ?_⟩
  · intro u hu
    by_cases hue : u = e
    · rw [hue]; simp [hsum_nn, hsum_le.trans hM, hye]
    · simp [hue, hy_nn u (hBin hu)]
  · intro v hv
    by_cases hvx : v = x
    · rw [hvx]; simp [hsum_nn, hsum_le.trans hM, hyx]
    · simp [hvx, hy_nn v (hBout hv)]
  · intro u _ v _ hnot
    by_cases hue : u = e
    · by_cases hvx : v = x
      · rw [hue, hvx] at hnot; exact absurd hdisj hnot
      · simp [hue, hvx]
    · by_cases hvx : v = x <;> simp [hue, hvx]
  · intro u hu
    by_cases hue : u = e
    · rw [hue]
      have hout0 : ∑ v ∈ L.driveAdjSet e, f.flow (e, v) = 0 := by
        have h := outflow_entrance_dir_eq_zero (L := L.withEntranceExit e x)
          (by simpa using hBin he) hfix hconn
        exact Finset.sum_eq_zero fun v hv ↦ (h v (by simpa using hv)).1
      rw [twoWayFlowDest_def] at hf_dest
      have hdest' : ∑ v ∈ L.driveInAdjSet e, f.flow (v, e) =
          (∑ w ∈ L.validDrive, vars.y w) - 1 := by simpa using hf_dest
      simp [he, hout0, hdest', hye]
    · have horig_u := ((L.withEntranceExit e x).twoWayFlowOrigin_def vars f).mp hf_orig u
        (Finset.mem_sdiff.mpr ⟨by simpa using hu, by simpa [Finset.mem_singleton] using hue⟩)
      simp only [withEntranceExit_driveAdjSet, withEntranceExit_driveInAdjSet] at horig_u
      simp [hue, horig_u]
  · intro u hu
    by_cases hux : u = x
    · rw [hux]
      have hin0 : ∑ v ∈ L.driveInAdjSet x, g.flow (v, x) = 0 := by
        have h := inflow_exit_dir_eq_zero (L := L.withEntranceExit e x)
          (by simpa using hBout hx) hfix hconn
        exact Finset.sum_eq_zero fun v hv ↦ (h v (by simpa using hv)).1
      rw [oneWayExitDest_def] at hg_dest
      have hdest' : ∑ v ∈ L.driveAdjSet x, g.flow (x, v) =
          (∑ w ∈ L.validDrive, vars.y w) - 1 := by simpa using hg_dest
      simp [hx, hin0, hdest', hyx]
    · have horig_u := ((L.withEntranceExit e x).oneWayExitOrigin_def vars g).mp hg_orig u
        (Finset.mem_sdiff.mpr ⟨by simpa using hu, by simpa [Finset.mem_singleton] using hux⟩)
      simp only [withEntranceExit_driveInAdjSet, withEntranceExit_driveAdjSet] at horig_u
      simp [hux, horig_u]

end Remark2OneWay

end GridLot

end Papers.arxiv_2506_09961
