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

public import Papers.arxiv_2506_09961.OneWayBranchCut
import Papers.arxiv_2506_09961.WitnessHelpers

import Mathlib.Tactic.Linarith

/-!
# Verified Counterexamples for Compiled-Source Discrepancies

This module constructs concrete admissible `GridLot` counterexamples witnessing each source
discrepancy recorded in `README.md` (`## Formalization Notes`) for Thomas and Rambha (2026),
*A Branch-and-Cut Algorithm for the Optimal Design of Parking Lots with One-way and Two-way Lanes*
(`arXiv:2506.09961v3`, `main_v3.tex`):

1. **Section 2.2 (`main_v3.tex:418–420`, omission of `(1)` from `(10)–(15)`, `(27)–(28)`,
   `F^{CCC}_{2W}`, `F^{CCC}_{1W}` at `main_v3.tex:489,593,752,1027`)**:
   `Papers.arxiv_2506_09961.section22_disagg_fails_singlePurposeZero` constructs an obstructed
   `4 × 4` lot simultaneously satisfying two-way and one-way admissibility and all literal MIP and
   branch-and-cut feasibility predicates (`TwoWayMIPFeasibleLit`,
   `TwoWayBranchCutFeasibleLit`, `OneWayMIPFeasibleLit`, `OneWayBranchCutFeasibleLit`) with
   overlapping `0°` and `90°` stalls at `(0, 3) ∈ L \ B` where `𝒟_{(0, 3)} = ∅`, violating `(1)`.
2. **Section 4.2 (`main_v3.tex:928`, prose claim on removing direct entrance–exit arcs)**:
   `Papers.arxiv_2506_09961.section42_directExitEntranceArc_needed` constructs a `2 × 3` one-way
   lot with a feasible solution using `(exit, entrance) = ((1, 0), (0, 0))` and achieving
   `stallCount = 2`, while `Papers.arxiv_2506_09961.section42_arcRemoval_forces_zeroStalls`
   proves that every branch-and-cut (and hence flow-MIP) feasible solution on this lot with
   `z.dir (L.exit, L.entrance) = 0` has `stallCount = 0`.
3. **Section 4.2.1 (`main_v3.tex:1044–1045`, `(40)` omitting terminals from `D`)**:
   `Papers.arxiv_2506_09961.section421_oneWayDeadEndZeroLit_false` exhibits an obstructed `3 × 4`
   one-way lot with `|(D_{entrance})| = 1` that admits a positive `OneWayMIPFeasible` layout
   satisfying repaired `OneWayDeadEndZero` (`stallCount = 2`), while `OneWayDeadEndZeroLit`
   contradicts `FixedOneWayDrive` everywhere on this lot.
4. **Section 4.2.2 (`main_v3.tex:1088,1093`, super-source/super-sink orientation)**:
   `Papers.arxiv_2506_09961.section422_reversedCutOrientation_fails` exhibits a `4 × 4`
   disconnected one-way layout satisfying all valid inequalities `(3)–(5), (12)–(14), (24)–(28),`
   `(29), (32), (40)–(43)` in which a single active arc bridges `D^{int}_{pq}` to `D^{int}_{rs}`,
   forcing every cut from the reversed terminal orientation of `main_v3.tex:1088` and
   `main_v3.tex:1093` to have weight `≥ M`, while repaired
   `GridLot.exists_minWeightedEdgeCut_entrance` and `GridLot.exists_minWeightedEdgeCut_exit`
   extract minimum cuts strictly below `M`. (Note: `v3` fixed the unbound `(i, j)` index in
   `(44)–(45)` at `main_v3.tex:1090,1095`, while the reversed super-source/super-sink orientation
   at `main_v3.tex:1088,1093` persists.)
-/

public section

namespace Papers.arxiv_2506_09961

open Finset Relation TauCeti
open Combinatorics.Grid

/-! ### 1. Section 2.2: `(3)` fails to enforce `(1)` when `|\mathcal{D}_{ij}| = 0` -/

private def sec22Lot : GridLot 4 4 :=
  { parkWidth := 1, parkLength := 2, driveWidth := 2
    blocked := {(1, 2)}, existingDrive := ∅, entrance := (0, 0), exit := (2, 2) }

private def sec22S0 : Finset (Fin 4 × Fin 4) := {(0, 2)}
private def sec22S90 : Finset (Fin 4 × Fin 4) := {(0, 3)}
private def sec22V : Fin 5 → Fin 4 × Fin 4 := ![(0, 0), (1, 0), (2, 0), (2, 1), (2, 2)]
private def sec22Sy : Finset (Fin 4 × Fin 4) := Finset.univ.image sec22V
private def sec22Vars : LayoutAssignment 4 4 := layoutOfFinsets sec22S0 sec22S90 sec22Sy

private lemma sec22_validDrive_eq : sec22Lot.validDrive = sec22Sy := by
  ext ⟨r, c⟩
  simp only [sec22Lot, GridLot.mem_validDrive, fitsRect_def, Finset.disjoint_singleton_right,
    GridLot.mem_driveCells, sec22Sy, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h
    have hrc : (r.1 = 0 ∧ c.1 = 0) ∨ (r.1 = 1 ∧ c.1 = 0) ∨ (r.1 = 2 ∧ c.1 = 0) ∨
        (r.1 = 2 ∧ c.1 = 1) ∨ (r.1 = 2 ∧ c.1 = 2) := by omega
    rcases hrc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨0, by ext <;> dsimp [sec22V] <;> omega⟩
    · exact ⟨1, by ext <;> dsimp [sec22V] <;> omega⟩
    · exact ⟨2, by ext <;> dsimp [sec22V] <;> omega⟩
    · exact ⟨3, by ext <;> dsimp [sec22V] <;> omega⟩
    · exact ⟨4, by ext <;> dsimp [sec22V] <;> omega⟩
  · rintro ⟨k, hk⟩
    have hr : r = (sec22V k).1 := (Prod.mk.inj hk).1.symm
    have hc : c = (sec22V k).2 := (Prod.mk.inj hk).2.symm
    subst hr hc; fin_cases k <;> decide

private lemma sec22_sp_acc :
    sec22Lot.SinglePurposeDisagg sec22Vars ∧ sec22Lot.Accessible sec22Vars := by
  have hvD : ∀ k : Fin 5, sec22V k ∈ sec22Lot.validDrive := fun k ↦
    sec22_validDrive_eq ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  have hb : sec22Lot.BinaryLayout sec22Vars :=
    binaryLayout_of_finsets sec22Lot sec22S0 sec22S90 sec22Sy
  have hnn := (GridLot.nonnegLayout_def sec22Lot sec22Vars).mp hb.nonneg
  rw [GridLot.singlePurposeDisagg_def, GridLot.accessible_def, GridLot.accessiblePark0_def,
    GridLot.accessiblePark90_def]
  refine ⟨fun c _ m hm ↦ ?_, ⟨fun a _ ↦ ?_, fun a _ ↦ ?_⟩⟩
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (sec22_validDrive_eq ▸ (GridLot.mem_invDrive.mp hm).1)
    have hmc := (GridLot.mem_invDrive.mp hm).2
    rw [GridLot.mem_driveCells] at hmc
    have hx0z : ∑ a ∈ sec22Lot.invPark0 c, sec22Vars.x0 a = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        by_cases ha0 : a ∈ sec22S0
        · exfalso; rw [Finset.mem_singleton.mp ha0] at ha
          have hac := (GridLot.mem_invPark0.mp ha).2
          rw [GridLot.mem_park0Cells] at hac
          fin_cases k <;> dsimp [sec22Lot, sec22V] at hmc hac <;> omega
        · simp [sec22Vars, ha0]
    have hx90z : ∑ a ∈ sec22Lot.invPark90 c, sec22Vars.x90 a = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        by_cases ha90 : a ∈ sec22S90
        · exfalso; rw [Finset.mem_singleton.mp ha90] at ha
          have hac := (GridLot.mem_invPark90.mp ha).2
          rw [GridLot.mem_park90Cells] at hac
          fin_cases k <;> dsimp [sec22Lot, sec22V] at hmc hac <;> omega
        · simp [sec22Vars, ha90]
    have hy_le : sec22Vars.y (sec22V k) ≤ 1 :=
      layoutOfFinsets_y_le_one sec22S0 sec22S90 sec22Sy (sec22V k)
    linarith
  · by_cases haS : a ∈ sec22S0
    · rw [Finset.mem_singleton.mp haS]
      have hnb : (0, 0) ∈ sec22Lot.park0Neighbors (0, 2) :=
        GridLot.mem_park0Neighbors.mpr ⟨hvD 0, by dsimp [sec22Lot, sec22V]; omega⟩
      have hle := Finset.single_le_sum (s := sec22Lot.park0Neighbors (0, 2)) (f := sec22Vars.y)
        (fun x hx ↦ hnn.2.2 x (GridLot.mem_park0Neighbors.mp hx).1) hnb
      have hy1 : sec22Vars.y (0, 0) = 1 :=
        layoutOfFinsets_y_eq_one (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
      have hx1 : sec22Vars.x0 (0, 2) = 1 := layoutOfFinsets_x0_eq_one (by simp [sec22S0])
      linarith
    · simp only [sec22Vars, layoutOfFinsets_x0_apply, haS, ↓reduceIte]
      exact Finset.sum_nonneg fun x _ ↦ layoutOfFinsets_y_nonneg sec22S0 sec22S90 sec22Sy x
  · by_cases haS : a ∈ sec22S90
    · rw [Finset.mem_singleton.mp haS]
      have hnb : (2, 2) ∈ sec22Lot.park90Neighbors (0, 3) :=
        GridLot.mem_park90Neighbors.mpr ⟨hvD 4, by dsimp [sec22Lot, sec22V]; omega⟩
      have hle := Finset.single_le_sum (s := sec22Lot.park90Neighbors (0, 3)) (f := sec22Vars.y)
        (fun x hx ↦ hnn.2.2 x (GridLot.mem_park90Neighbors.mp hx).1) hnb
      have hy1 : sec22Vars.y (2, 2) = 1 :=
        layoutOfFinsets_y_eq_one (Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩)
      have hx1 : sec22Vars.x90 (0, 3) = 1 := layoutOfFinsets_x90_eq_one (by simp [sec22S90])
      linarith
    · simp only [sec22Vars, layoutOfFinsets_x90_apply, haS, ↓reduceIte]
      exact Finset.sum_nonneg fun x _ ↦ layoutOfFinsets_y_nonneg sec22S0 sec22S90 sec22Sy x

/-- Counterexample for Section 2.2 (`main_v3.tex:418–420`, `arXiv:2506.09961v3`, cascading into
`(10)–(15)` at `main_v3.tex:489`, `(27)–(28)` at `main_v3.tex:593`, `F^{CCC}_{2W}` at
`main_v3.tex:752`, and `F^{CCC}_{1W}` at `main_v3.tex:1027`): on an obstructed `4 × 4` lot
(`ω = 1, ℓ = 2, δ = 2, B = {(1, 2)}, Q = ∅`) satisfying both `TwoWayAdmissible` and
`OneWayAdmissible`, `(3)` holds everywhere while `x⁰ (0, 2)` and `x⁹⁰ (0, 3)` overlap at cell
`(0, 3) ∈ L \ B` where `𝒟_{(0, 3)} = ∅`, satisfying `TwoWayMIPFeasibleLit`,
`TwoWayBranchCutFeasibleLit`, `OneWayMIPFeasibleLit`, and `OneWayBranchCutFeasibleLit` while
violating `(1)` (`SinglePurposeZero`). -/
theorem section22_disagg_fails_singlePurposeZero :
    ∃ (L : GridLot 4 4) (vars : LayoutAssignment 4 4)
      (f g : FlowAssignment 4 4) (z : DirectionAssignment 4 4),
      L.TwoWayAdmissible ∧ L.OneWayAdmissible ∧
        L.TwoWayMIPFeasibleLit vars f L.defaultBigM ∧
        L.TwoWayBranchCutFeasibleLit vars ∧
        L.OneWayMIPFeasibleLit vars f g z L.defaultBigM ∧
        L.OneWayBranchCutFeasibleLit vars z ∧
        ¬ L.SinglePurposeZero vars ∧
        ((0, 3) : Fin 4 × Fin 4) ∈ Finset.univ \ L.blocked ∧
        (L.invDrive (0, 3)).card = 0 ∧
        (∑ a ∈ L.invPark0 (0, 3), vars.x0 a) +
          ∑ a ∈ L.invPark90 (0, 3), vars.x90 a = 2 := by
  let f := chainFlowF sec22V
  let g := chainFlowG sec22V
  let z := dirOfArcs (chainArcs sec22V)
  have hv_inj : Function.Injective sec22V := by decide
  have hvD : ∀ k : Fin 5, sec22V k ∈ sec22Lot.validDrive := fun k ↦
    sec22_validDrive_eq ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  have hSyD : sec22Sy ⊆ sec22Lot.validDrive := sec22_validDrive_eq.symm.subset
  have hcard5 : sec22Sy.card = 5 := by
    rw [sec22Sy, Finset.card_image_of_injective _ hv_inj]; decide
  have hM4 : (4 : ℝ) ≤ sec22Lot.defaultBigM :=
    le_defaultBigM_of_card hSyD (m := 4) (by omega)
  have hM1 : (1 : ℝ) ≤ sec22Lot.defaultBigM := by linarith
  have hL_tw : sec22Lot.TwoWayAdmissible := by
    rw [GridLot.twoWayAdmissible_def]
    exact ⟨by decide, by decide, by decide, hvD 0, by simp [sec22Lot]⟩
  have hL_ow : sec22Lot.OneWayAdmissible :=
    GridLot.OneWayAdmissible.of_twoWay hL_tw (by decide) (hvD 4)
  have hL_tw' := (GridLot.twoWayAdmissible_def sec22Lot).mp hL_tw
  have hL_ow' := (GridLot.oneWayAdmissible_def sec22Lot).mp hL_ow
  have hb : sec22Lot.BinaryLayout sec22Vars :=
    binaryLayout_of_finsets sec22Lot sec22S0 sec22S90 sec22Sy
  have hinv3 : sec22Lot.invDrive (0, 3) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    have hm := GridLot.mem_invDrive.mp hd
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (sec22_validDrive_eq ▸ hm.1)
    have hdc := hm.2
    rw [GridLot.mem_driveCells] at hdc
    fin_cases k <;> dsimp [sec22Lot, sec22V] at hdc <;> omega
  have hfix_ow : sec22Lot.FixedOneWayDrive sec22Vars :=
    fixedOneWayDrive_empty sec22Lot sec22S0 sec22S90 sec22Sy rfl
      (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
      (Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩)
  have hfix_tw : sec22Lot.FixedTwoWayDrive sec22Vars :=
    fixedTwoWayDrive_empty sec22Lot sec22S0 sec22S90 sec22Sy rfl
      (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
  have hadj : ∀ i : Fin 4, sec22Lot.driveDigraph.Adj (sec22V i.succ) (sec22V i.castSucc) :=
    fun i ↦ (adj_iff_adjCoords sec22Lot _ _).mpr ⟨hvD i.succ, hvD i.castSucc,
      by fin_cases i <;> decide⟩
  have how_conn : sec22Lot.OneWayConnectivity sec22Vars f g z sec22Lot.defaultBigM :=
    (chain_oneWayConnectivity sec22Lot (n := 4) (by omega) sec22V hv_inj hvD rfl rfl hadj
      hM4 sec22S0 sec22S90).1
  have htw_mip : sec22Lot.TwoWayMIPFeasibleLit sec22Vars f sec22Lot.defaultBigM :=
    (GridLot.twoWayMIPFeasibleLit_def sec22Lot sec22Vars f sec22Lot.defaultBigM).mpr
      ⟨sec22_sp_acc.1, sec22_sp_acc.2,
        (GridLot.oneWayConnectivity_implies_flowTailHead (by linarith) how_conn).1,
        hfix_tw, hb⟩
  have htw_bc : sec22Lot.TwoWayBranchCutFeasibleLit sec22Vars :=
    (GridLot.twoWayBranchCutFeasibleLit_iff_exists_flow hL_tw'.2.2.2.1 le_rfl).mp ⟨f, htw_mip⟩
  have how_mip : sec22Lot.OneWayMIPFeasibleLit sec22Vars f g z sec22Lot.defaultBigM :=
    (GridLot.oneWayMIPFeasibleLit_def sec22Lot sec22Vars f g z sec22Lot.defaultBigM).mpr
      ⟨sec22_sp_acc.1, sec22_sp_acc.2, how_conn, hfix_ow, hb⟩
  have how_bc : sec22Lot.OneWayBranchCutFeasibleLit sec22Vars z :=
    GridLot.oneWayMIPFeasibleLit_implies_branchCutFeasibleLit hL_ow'.2.2.2.2.1 hL_ow'.2.2.2.2.2.1
      how_mip
  have h02_valid : ((0, 2) : Fin 4 × Fin 4) ∈ sec22Lot.validPark0 := by
    dsimp [sec22Lot]
    rw [GridLot.mem_validPark0, fitsRect_def, Finset.disjoint_singleton_right,
      GridLot.mem_park0Cells]
    dsimp [sec22Lot]; omega
  have h03_valid : ((0, 3) : Fin 4 × Fin 4) ∈ sec22Lot.validPark90 := by
    dsimp [sec22Lot]
    rw [GridLot.mem_validPark90, fitsRect_def, Finset.disjoint_singleton_right,
      GridLot.mem_park90Cells]
    dsimp [sec22Lot]; omega
  have hsum2 : (∑ a ∈ sec22Lot.invPark0 (0, 3), sec22Vars.x0 a) +
      ∑ a ∈ sec22Lot.invPark90 (0, 3), sec22Vars.x90 a = 2 := by
    have hi0 : ((0, 2) : Fin 4 × Fin 4) ∈ sec22Lot.invPark0 (0, 3) :=
      GridLot.mem_invPark0.mpr ⟨h02_valid, GridLot.mem_park0Cells.mpr (by dsimp [sec22Lot]; omega)⟩
    have hi90 : ((0, 3) : Fin 4 × Fin 4) ∈ sec22Lot.invPark90 (0, 3) :=
      GridLot.mem_invPark90.mpr
        ⟨h03_valid, GridLot.mem_park90Cells.mpr (by dsimp [sec22Lot]; omega)⟩
    have hs0 : ∑ a ∈ sec22Lot.invPark0 (0, 3), sec22Vars.x0 a = 1 := by
      rw [Finset.sum_eq_single (0, 2)]
      · exact layoutOfFinsets_x0_eq_one (by simp [sec22S0])
      · intro a _ hne; simp [sec22Vars, sec22S0, hne]
      · intro h; exact absurd hi0 h
    have hs90 : ∑ a ∈ sec22Lot.invPark90 (0, 3), sec22Vars.x90 a = 1 := by
      rw [Finset.sum_eq_single (0, 3)]
      · exact layoutOfFinsets_x90_eq_one (by simp [sec22S90])
      · intro a _ hne; simp [sec22Vars, sec22S90, hne]
      · intro h; exact absurd hi90 h
    linarith
  have hc_unb : ((0, 3) : Fin 4 × Fin 4) ∈ Finset.univ \ sec22Lot.blocked := by simp [sec22Lot]
  have hcard0 : (sec22Lot.invDrive (0, 3)).card = 0 := by rw [hinv3]; simp
  exact ⟨sec22Lot, sec22Vars, f, g, z, hL_tw, hL_ow, htw_mip, htw_bc, how_mip, how_bc,
    fun hsp0 ↦ by
      rw [GridLot.singlePurposeZero_def] at hsp0
      linarith [hsp0 (0, 3) hc_unb hcard0], hc_unb, hcard0, hsum2⟩

/-! ### 2. Section 4.2: direct `(exit, entrance)` arc needed when `|D^{act}| = 2` -/

/-- Counterexample for Section 4.2 (`main_v3.tex:928`, `arXiv:2506.09961v3`): on a `2 × 3` one-way
admissible lot (`ω = 1, ℓ = 2, δ = 1, B = ∅, Q = ∅`, entrance `(0, 0)`, exit `(1, 0)`), activating
arc `((1, 0), (0, 0))` yields a layout feasible for both `OneWayMIPFeasible` and
`OneWayBranchCutFeasible` with `stallCount = 2`. Together with
`Papers.arxiv_2506_09961.section42_arcRemoval_forces_zeroStalls`, removing `(L.exit, L.entrance)`
strictly suboptimizes the optimal stall count from `2` down to `0`. -/
theorem section42_directExitEntranceArc_needed :
    ∃ (L : GridLot 2 3) (vars : LayoutAssignment 2 3)
      (f g : FlowAssignment 2 3) (z : DirectionAssignment 2 3),
      L.OneWayAdmissible ∧ L.OneWayMIPFeasible vars f g z L.defaultBigM ∧
        L.OneWayBranchCutFeasible vars z ∧ z.dir (L.exit, L.entrance) = 1 ∧
        L.stallCount vars = 2 := by
  let L : GridLot 2 3 :=
    { parkWidth := 1, parkLength := 2, driveWidth := 1
      blocked := ∅, existingDrive := ∅, entrance := (0, 0), exit := (1, 0) }
  let S0 : Finset (Fin 2 × Fin 3) := {(0, 1), (1, 1)}
  let v : Fin 2 → Fin 2 × Fin 3 := ![(0, 0), (1, 0)]
  let Sy : Finset (Fin 2 × Fin 3) := Finset.univ.image v
  let vars := layoutOfFinsets S0 ∅ Sy
  let f := chainFlowF v
  let g := chainFlowG v
  let z := dirOfArcs (chainArcs v)
  have hv_inj : Function.Injective v := by decide
  have hd : ∀ k : Fin 2, ((v k).1 : ℕ) + L.driveWidth ≤ 2 ∧
      ((v k).2 : ℕ) + L.driveWidth ≤ 3 := fun k ↦ by
    fin_cases k <;> dsimp [L, v] <;> omega
  have hvD : ∀ k : Fin 2, v k ∈ L.validDrive :=
    fun k ↦ mem_validDrive_rect rfl (hd k).1 (hd k).2
  have hSyD : Sy ⊆ L.validDrive := fun _ hu ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu; exact hvD k
  have hcard2 : Sy.card = 2 := (Finset.card_image_of_injective _ hv_inj).trans (by decide)
  have hM1 : (1 : ℝ) ≤ L.defaultBigM := by
    simpa using le_defaultBigM_of_card hSyD (m := 1) (by omega)
  obtain ⟨-, -, hL, hbin, hsp, hfix, hconn, -, -, -, -, -, hstall⟩ :=
    oneWayChain_core L (n := 1) (by omega) S0 v 1 rfl rfl rfl (by decide) (by decide) (by decide)
      rfl rfl hv_inj hd (forall_mem_pair (by dsimp [L]; omega) (by dsimp [L]; omega))
      (forall_mem_pair rfl rfl) (fun k ↦ by fin_cases k <;> dsimp [L, v] <;> omega)
      (fun i ↦ by fin_cases i; decide) (by simpa using hM1)
  have hL' := (GridLot.oneWayAdmissible_def L).mp hL
  have hacc : L.Accessible vars := accessible0_sameRow L S0 Sy 1 0 (by decide)
    (forall_mem_pair rfl rfl) (by decide) <| forall_mem_pair
      ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hvD 0⟩
      ⟨Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩, hvD 1⟩
  have hmip : L.OneWayMIPFeasible vars f g z L.defaultBigM :=
    (GridLot.oneWayMIPFeasible_def L vars f g z L.defaultBigM).mpr
      ⟨hsp, hacc, hconn, hfix, hbin⟩
  have hbc : L.OneWayBranchCutFeasible vars z :=
    GridLot.oneWayMIPFeasible_implies_branchCutFeasible hL'.2.2.2.2.1 hL'.2.2.2.2.2.1 hmip
  have hz1 : z.dir (L.exit, L.entrance) = 1 :=
    dirOfArcs_eq_one (mem_chainArcs.mpr ⟨0, rfl⟩)
  have hstall2 : L.stallCount vars = 2 := by
    rw [hstall, show S0.card = 2 by decide]; norm_num
  exact ⟨L, vars, f, g, z, hL, hmip, hbc, hz1, hstall2⟩

/-- On the same `2 × 3` one-way lot as
`Papers.arxiv_2506_09961.section42_directExitEntranceArc_needed`, every `OneWayBranchCutFeasible`
(hence every `OneWayMIPFeasible`) solution with `z_{exit, entrance} = 0` has
`stallCount = 0 < 2`. -/
theorem section42_arcRemoval_forces_zeroStalls :
    let L : GridLot 2 3 :=
      { parkWidth := 1, parkLength := 2, driveWidth := 1
        blocked := ∅, existingDrive := ∅, entrance := (0, 0), exit := (1, 0) }
    ∀ (vars : LayoutAssignment 2 3) (z : DirectionAssignment 2 3),
      L.OneWayBranchCutFeasible vars z → z.dir (L.exit, L.entrance) = 0 →
      L.stallCount vars = 0 := by
  intro L vars z hbc hz0
  rcases (L.oneWayBranchCutFeasible_def vars z).mp hbc with
    ⟨hsp, hacc, hzt, hzh, hanti, hfix, hbz, hb, hcut_ent, hcut_exit⟩
  have hfix' := (L.fixedOneWayDrive_def vars).mp hfix
  have hbz' := (L.binaryDirection_def z).mp hbz
  have hb' := (L.binaryLayout_def vars).mp hb
  have hnn := (L.nonnegLayout_def vars).mp hb.nonneg
  have hzt' := (L.oneWayDirectionTail_def vars z).mp hzt
  have hzh' := (L.oneWayDirectionHead_def vars z).mp hzh
  have hsp2 := ((L.singlePurpose_def vars).mp hsp).2
  have hsp2' := (L.singlePurposeDisagg_def vars).mp hsp2
  have hacc90' := (L.accessiblePark90_def vars).mp ((L.accessible_def vars).mp hacc).2
  have hvD : ∀ u : Fin 2 × Fin 3, u ∈ L.validDrive := fun u ↦
    mem_validDrive_rect rfl (by dsimp [L]; omega) (by dsimp [L]; omega)
  have hentD : L.entrance ∈ L.validDrive := hvD L.entrance
  have hexitD : L.exit ∈ L.validDrive := hvD L.exit
  have hy00 : vars.y (0, 0) = 1 :=
    hfix' (0, 0) (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have hy10 : vars.y (1, 0) = 1 :=
    hfix' (1, 0) (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hpart00 : L.IsOneWayPartition L.entrance {(0, 0)} := by
    rw [GridLot.isOneWayPartition_def, GridLot.stronglyConnectedOn_def]
    exact ⟨Finset.singleton_subset_iff.mpr hentD, Finset.mem_singleton_self _, fun a ha b hb' ↦ by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb']⟩
  have h10_sdiff : ((1, 0) : Fin 2 × Fin 3) ∈ L.validDrive \ {(0, 0)} :=
    Finset.mem_sdiff.mpr ⟨hexitD, fun h ↦ by simp at h⟩
  have hcut00 := (L.oneWayEntranceEdgeCut_def vars z).mp hcut_ent {(0, 0)} hpart00 (1, 0) h10_sdiff
  have hz01_00 : z.dir ((0, 1), (0, 0)) = 1 := by
    have harc_sub :
        (L.gridArcs.filter fun e ↦ e.1 ∈ L.validDrive \ {(0, 0)} ∧ e.2 ∈ ({(0, 0)} : Finset _)) ⊆
          {((1, 0), (0, 0)), ((0, 1), (0, 0))} := by
      intro ⟨⟨r, c⟩, v⟩ he
      obtain ⟨heA, -, he2⟩ := Finset.mem_filter.mp he
      have h2 := Finset.mem_singleton.mp he2
      have hadj := GridLot.mem_gridArcs.mp heA
      rw [adj_iff_adjCoords] at hadj
      simp only [Fin.ext_iff] at hadj
      dsimp at h2 hadj; subst h2
      have hcases : ((r : ℕ) = 1 ∧ (c : ℕ) = 0) ∨ ((r : ℕ) = 0 ∧ (c : ℕ) = 1) := by
        simp only [Fin.val_zero] at hadj; omega
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hr : r = 1 := Fin.ext h1; have hc : c = 0 := Fin.ext h2; subst hr hc
        exact Finset.mem_insert_self _ _
      · have hr : r = 0 := Fin.ext h1; have hc : c = 1 := Fin.ext h2; subst hr hc
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hnn_z : ∀ e ∈ ({((1, 0), (0, 0)), ((0, 1), (0, 0))} : Finset _), 0 ≤ z.dir e :=
      forall_mem_pair
        ((hbz.bounds (GridLot.mem_gridArcs.mpr ((adj_iff_adjCoords L _ _).mpr
          ⟨hexitD, hentD, Or.inr ⟨rfl, by decide⟩⟩))).1)
        ((hbz.bounds (GridLot.mem_gridArcs.mpr ((adj_iff_adjCoords L _ _).mpr
          ⟨hvD (0, 1), hentD, Or.inl ⟨rfl, by decide⟩⟩))).1)
    have hsum_le :
        ∑ e ∈ L.gridArcs with e.1 ∈ L.validDrive \ {(0, 0)} ∧ e.2 ∈ ({(0, 0)} : Finset _),
          z.dir e ≤ z.dir ((1, 0), (0, 0)) + z.dir ((0, 1), (0, 0)) := by
      have hs := Finset.sum_le_sum_of_subset_of_nonneg harc_sub (fun e he _ ↦ hnn_z e he)
      rw [Finset.sum_pair (by decide)] at hs; exact hs
    dsimp [L] at hz0
    have harc01 : (((0, 1), (0, 0)) : (Fin 2 × Fin 3) × (Fin 2 × Fin 3)) ∈ L.gridArcs :=
      GridLot.mem_gridArcs.mpr ((adj_iff_adjCoords L _ _).mpr
        ⟨hvD (0, 1), hentD, Or.inl ⟨rfl, by decide⟩⟩)
    rcases hbz' ((0, 1), (0, 0)) harc01 with h | h
    · linarith
    · exact h
  have hy01 : vars.y (0, 1) = 1 := by
    have harc01 : (((0, 1), (0, 0)) : (Fin 2 × Fin 3) × (Fin 2 × Fin 3)) ∈ L.gridArcs :=
      GridLot.mem_gridArcs.mpr ((adj_iff_adjCoords L _ _).mpr
        ⟨hvD (0, 1), hentD, Or.inl ⟨rfl, by decide⟩⟩)
    rcases hb'.2.2 (0, 1) (hvD (0, 1)) with h0 | h1
    · linarith [hzt' ((0, 1), (0, 0)) harc01]
    · exact h1
  have hdir := (L.oneWayDirectedConnected_def vars z).mp
    ((GridLot.oneWayEdgeCuts_iff_directedConnected hentD hexitD hb hbz).mp ⟨hcut_ent, hcut_exit⟩)
  have hp_exit_01 := (hdir (0, 1) (GridLot.mem_activeDriveSet.mpr ⟨hvD (0, 1), hy01⟩)).2
  have hz10_11 : z.dir ((1, 0), (1, 1)) = 1 := by
    rcases ReflTransGen.cases_head hp_exit_01 with heq | ⟨⟨wr, wc⟩, hw, _⟩
    · simp [L] at heq
    · obtain ⟨hw_arc, hw1⟩ := GridLot.zActiveDigraph_adj.mp hw
      have hadj := GridLot.mem_gridArcs.mp hw_arc
      rw [adj_iff_adjCoords] at hadj
      dsimp [L] at hadj
      have hcases : (wr = 0 ∧ wc = 0) ∨ (wr = 1 ∧ wc = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (hz0 ▸ hw1) (by norm_num)
      · exact hw1
  have hy11 : vars.y (1, 1) = 1 := by
    have harc11 : (((1, 0), (1, 1)) : (Fin 2 × Fin 3) × (Fin 2 × Fin 3)) ∈ L.gridArcs :=
      GridLot.mem_gridArcs.mpr ((adj_iff_adjCoords L _ _).mpr
        ⟨hexitD, hvD (1, 1), Or.inl ⟨rfl, by decide⟩⟩)
    rcases hb'.2.2 (1, 1) (hvD (1, 1)) with h0 | h1
    · linarith [hzh' ((1, 0), (1, 1)) harc11]
    · exact h1
  have hx0_all0 : ∀ a ∈ L.validPark0, vars.x0 a = 0 := by
    intro ⟨r, c⟩ ha
    have hc2 : (c : ℕ) ≤ 1 := by
      rw [GridLot.mem_validPark0, fitsRect_def] at ha; dsimp [L] at ha; omega
    have ha_inv : (r, c) ∈ L.invDrive (r, c) :=
      GridLot.mem_invDrive.mpr ⟨hvD (r, c), GridLot.mem_driveCells.mpr (by dsimp [L]; omega)⟩
    have ha0_inv : (r, c) ∈ L.invPark0 (r, c) :=
      GridLot.mem_invPark0.mpr ⟨ha, GridLot.mem_park0Cells.mpr (by dsimp [L]; omega)⟩
    have hsp_rc := hsp2' (r, c) (by simp [L]) (r, c) ha_inv
    have hx0_le : vars.x0 (r, c) ≤ ∑ a ∈ L.invPark0 (r, c), vars.x0 a :=
      Finset.single_le_sum (fun u hu ↦ hnn.1 u (GridLot.mem_invPark0.mp hu).1) ha0_inv
    have h90_nn : 0 ≤ ∑ a ∈ L.invPark90 (r, c), vars.x90 a :=
      Finset.sum_nonneg fun u hu ↦ hnn.2.1 u (GridLot.mem_invPark90.mp hu).1
    have hy_rc : vars.y (r, c) = 1 := by
      fin_cases r <;> fin_cases c
      · exact hy00
      · exact hy01
      · simp at hc2
      · exact hy10
      · exact hy11
      · simp at hc2
    linarith [hnn.1 (r, c) ha]
  have hx90_all0 : ∀ a ∈ L.validPark90, vars.x90 a = 0 := by
    intro ⟨r, c⟩ ha
    have ha_bounds : (r : ℕ) + 2 ≤ 2 ∧ (c : ℕ) + 1 ≤ 3 := by
      rw [GridLot.mem_validPark90, fitsRect_def] at ha; dsimp [L] at ha; exact ha.1
    have hr0 : r = 0 := Fin.ext (by omega)
    subst hr0
    have hx90_at : ∀ c' : Fin 3, (0, c') ∈ L.validPark90 → vars.y (0, c') = 1 →
        vars.x90 (0, c') = 0 := fun c' ha' hy' ↦ by
      have ha_inv : ((0, c') : Fin 2 × Fin 3) ∈ L.invDrive (0, c') :=
        GridLot.mem_invDrive.mpr ⟨hvD (0, c'), GridLot.mem_driveCells.mpr (by dsimp [L]; omega)⟩
      have ha90_inv : ((0, c') : Fin 2 × Fin 3) ∈ L.invPark90 (0, c') :=
        GridLot.mem_invPark90.mpr ⟨ha', GridLot.mem_park90Cells.mpr (by dsimp [L]; omega)⟩
      have hsp_rc := hsp2' (0, c') (by simp [L]) (0, c') ha_inv
      have hx90_le : vars.x90 (0, c') ≤ ∑ a ∈ L.invPark90 (0, c'), vars.x90 a :=
        Finset.single_le_sum (fun u hu ↦ hnn.2.1 u (GridLot.mem_invPark90.mp hu).1) ha90_inv
      have h0_nn : 0 ≤ ∑ a ∈ L.invPark0 (0, c'), vars.x0 a :=
        Finset.sum_nonneg fun u hu ↦ hnn.1 u (GridLot.mem_invPark0.mp hu).1
      linarith [hnn.2.1 (0, c') ha']
    fin_cases c <;> dsimp
    · exact hx90_at 0 ha hy00
    · exact hx90_at 1 ha hy01
    · have hnb_empty : L.park90Neighbors (0, 2) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro b hb''
        have hm := (GridLot.mem_park90Neighbors.mp hb'').2
        dsimp [L] at hm
        omega
      have hacc90 := hacc90' (0, 2) ha
      rw [hnb_empty, Finset.sum_empty] at hacc90
      linarith [hnn.2.1 (0, 2) ha]
  rw [GridLot.stallCount_def, Finset.sum_eq_zero hx0_all0, Finset.sum_eq_zero hx90_all0, add_zero]

/-! ### 3. Section 4.2.1: literal `(40)` excludes valid entrances and exits -/

/-- Counterexample for Section 4.2.1 (`(40)`, `eq:one_neigbhor`, `main_v3.tex:1044–1045`,
`arXiv:2506.09961v3`): on a `3 × 4` one-way admissible lot
(`ω = 1, ℓ = 2, δ = 1, B = {(0, 1)}, Q = ∅`, entrance `(0, 0)`, exit `(2, 0)`), the entrance has
`|(D_{(0, 0)})| = 1`. The layout `(2, 0) → (1, 0) → (0, 0)` with two stalls is feasible for
`OneWayMIPFeasible`, `OneWayBranchCutFeasible`, and repaired `OneWayDeadEndZero`, yet violates
literal `OneWayDeadEndZeroLit` (which contradicts `FixedOneWayDrive` everywhere on this lot). -/
theorem section421_oneWayDeadEndZeroLit_false :
    ∃ (L : GridLot 3 4) (vars : LayoutAssignment 3 4)
      (f g : FlowAssignment 3 4) (z : DirectionAssignment 3 4),
      L.OneWayAdmissible ∧ (L.driveAdjSet L.entrance).card = 1 ∧
        L.OneWayMIPFeasible vars f g z L.defaultBigM ∧
        L.OneWayBranchCutFeasible vars z ∧ L.OneWayDeadEndZero vars ∧
        ¬ L.OneWayDeadEndZeroLit vars ∧ L.stallCount vars = 2 ∧
        (∀ vars' : LayoutAssignment 3 4,
          ¬ (L.FixedOneWayDrive vars' ∧ L.OneWayDeadEndZeroLit vars')) := by
  let L : GridLot 3 4 :=
    { parkWidth := 1, parkLength := 2, driveWidth := 1
      blocked := {(0, 1)}, existingDrive := ∅, entrance := (0, 0), exit := (2, 0) }
  let S0 : Finset (Fin 3 × Fin 4) := {(1, 1), (2, 1)}
  let v : Fin 3 → Fin 3 × Fin 4 := ![(0, 0), (1, 0), (2, 0)]
  let Sy : Finset (Fin 3 × Fin 4) := Finset.univ.image v
  let vars := layoutOfFinsets S0 ∅ Sy
  let f := chainFlowF v
  let g := chainFlowG v
  let z := dirOfArcs (chainArcs v)
  have hv_inj : Function.Injective v := by decide
  have hvD : ∀ k : Fin 3, v k ∈ L.validDrive := fun k ↦ by
    rw [GridLot.mem_validDrive, fitsRect_def, Finset.disjoint_singleton_right,
      GridLot.mem_driveCells]
    fin_cases k <;> dsimp [L, v] <;> omega
  have hSyD : Sy ⊆ L.validDrive := fun _ hu ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu; exact hvD k
  have hS0D : S0 ⊆ L.validPark0 := fun u hu ↦ by
    rw [GridLot.mem_validPark0, fitsRect_def, Finset.disjoint_singleton_right,
      GridLot.mem_park0Cells]
    simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> dsimp [L] <;> omega
  have hadj00 : L.driveAdjSet L.entrance = {(1, 0)} := by
    ext ⟨r, c⟩
    rw [GridLot.mem_driveAdjSet, adj_iff_adjCoords]
    dsimp [L]
    simp only [GridLot.mem_validDrive, fitsRect_def, Finset.disjoint_singleton_right,
      GridLot.mem_driveCells, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨-, ⟨-, hnot⟩, hcoord⟩
      rcases hcoord with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso; apply hnot; omega
      · omega
    · rintro ⟨h1, h2⟩
      have hr : r = 1 := Fin.ext h1
      have hc : c = 0 := Fin.ext h2
      subst hr hc
      exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, Or.inr ⟨rfl, by decide⟩⟩
  have hcard1 : (L.driveAdjSet L.entrance).card = 1 := by rw [hadj00]; simp
  have hacc : L.Accessible vars := accessible0_sameRow L S0 Sy 1 0 (by decide)
    (forall_mem_pair rfl rfl) (by decide) <| forall_mem_pair
      ⟨Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩, hvD 1⟩
      ⟨Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩, hvD 2⟩
  have hadj : ∀ i : Fin 2, L.driveDigraph.Adj (v i.succ) (v i.castSucc) := fun i ↦
    (adj_iff_adjCoords L _ _).mpr ⟨hvD i.succ, hvD i.castSucc, by fin_cases i <;> decide⟩
  have hcard3 : Sy.card = 3 := (Finset.card_image_of_injective _ hv_inj).trans (by decide)
  have hM2 : (2 : ℝ) ≤ L.defaultBigM := le_defaultBigM_of_card hSyD (m := 2) (by omega)
  obtain ⟨-, hL, hbin, hsp, hfix, hconn, -, -, -, -, -, hstall⟩ :=
    oneWayChain_of_valid L (n := 2) (by omega) S0 v 1 rfl rfl (by decide) (by decide) (by decide)
      rfl rfl hv_inj hvD hS0D (forall_mem_pair rfl rfl)
      (fun k ↦ by fin_cases k <;> dsimp [L, v] <;> omega) hadj hM2
  have hL' := (GridLot.oneWayAdmissible_def L).mp hL
  have hmip : L.OneWayMIPFeasible vars f g z L.defaultBigM :=
    (GridLot.oneWayMIPFeasible_def L vars f g z L.defaultBigM).mpr
      ⟨hsp, hacc, hconn, hfix, hbin⟩
  have hbc : L.OneWayBranchCutFeasible vars z :=
    GridLot.oneWayMIPFeasible_implies_branchCutFeasible hL'.2.2.2.2.1 hL'.2.2.2.2.2.1 hmip
  have hvi := GridLot.oneWay_validInequalities_of_branchCut hL'.2.2.2.2.1 hL'.2.2.2.2.2.1 hbc.toLit
  have hcontra : ∀ vars' : LayoutAssignment 3 4,
      ¬ (L.FixedOneWayDrive vars' ∧ L.OneWayDeadEndZeroLit vars') := by
    rintro vars' ⟨hf', hlit'⟩
    have hy1 := (L.fixedOneWayDrive_def vars').mp hf' L.entrance
      (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    have hy0 := (L.oneWayDeadEndZeroLit_def vars').mp hlit' L.entrance hL'.2.2.2.2.1 hcard1
    linarith
  have hstall2 : L.stallCount vars = 2 := by
    rw [hstall, show S0.card = 2 by decide]; norm_num
  exact ⟨L, vars, f, g, z, hL, hcard1, hmip, hbc, hvi.1, fun hlit ↦ hcontra vars ⟨hfix, hlit⟩,
    hstall2, hcontra⟩

/-! ### 4. Section 4.2.2: reversed super-source/super-sink orientation (`main_v3.tex:1088,1093`) -/

private def sec422Lot : GridLot 4 4 :=
  { parkWidth := 1, parkLength := 2, driveWidth := 1
    blocked := ∅, existingDrive := ∅, entrance := (0, 0), exit := (2, 0) }

private def sec422S0 : Finset (Fin 4 × Fin 4) := {(0, 2), (1, 2), (2, 2), (3, 2)}
private def sec422Top : Finset (Fin 4 × Fin 4) := {(0, 0), (0, 1), (1, 1), (1, 0)}
private def sec422Bot : Finset (Fin 4 × Fin 4) := {(2, 0), (2, 1), (3, 1), (3, 0)}
private def sec422Vs : Fin 8 → Fin 4 × Fin 4 :=
  ![(0, 0), (0, 1), (1, 1), (1, 0), (2, 0), (2, 1), (3, 1), (3, 0)]
private def sec422Sy : Finset (Fin 4 × Fin 4) := Finset.univ.image sec422Vs
private def sec422Es : Fin 9 → (Fin 4 × Fin 4) × (Fin 4 × Fin 4) :=
  ![((0, 0), (0, 1)), ((0, 1), (1, 1)), ((1, 1), (1, 0)), ((1, 0), (0, 0)),
    ((2, 0), (2, 1)), ((2, 1), (3, 1)), ((3, 1), (3, 0)), ((3, 0), (2, 0)),
    ((1, 0), (2, 0))]
private def sec422A : Finset ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) := Finset.univ.image sec422Es
private def sec422Vars : LayoutAssignment 4 4 := layoutOfFinsets sec422S0 ∅ sec422Sy
private def sec422Z : DirectionAssignment 4 4 := dirOfArcs sec422A

private lemma sec422_vs_mem (i : Fin 8) : sec422Vs i ∈ sec422Sy :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

private lemma sec422_es_mem (i : Fin 9) : sec422Es i ∈ sec422A :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

private lemma sec422_es1_mem (k : Fin 9) : (sec422Es k).1 ∈ sec422Sy := by
  fin_cases k <;>
    first | exact sec422_vs_mem 0 | exact sec422_vs_mem 1 | exact sec422_vs_mem 2 |
      exact sec422_vs_mem 3 | exact sec422_vs_mem 4 | exact sec422_vs_mem 5 |
      exact sec422_vs_mem 6 | exact sec422_vs_mem 7

private lemma sec422_es2_mem (k : Fin 9) : (sec422Es k).2 ∈ sec422Sy := by
  fin_cases k <;>
    first | exact sec422_vs_mem 0 | exact sec422_vs_mem 1 | exact sec422_vs_mem 2 |
      exact sec422_vs_mem 3 | exact sec422_vs_mem 4 | exact sec422_vs_mem 5 |
      exact sec422_vs_mem 6 | exact sec422_vs_mem 7

private lemma sec422_SyD : sec422Sy ⊆ sec422Lot.validDrive :=
  validDrive_of_decide rfl fun _ _ ↦ by dsimp [sec422Lot]; omega

private lemma sec422_S0D : sec422S0 ⊆ sec422Lot.validPark0 :=
  validPark0_of_decide rfl fun a ha ↦ by
    simp only [sec422S0, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> dsimp [sec422Lot] <;> omega

private lemma sec422_singlePurpose : sec422Lot.SinglePurpose sec422Vars :=
  singlePurpose0_of_colGap sec422Lot sec422S0 sec422Sy 2 rfl
    (fun a ha ↦ by
      simp only [sec422S0, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> rfl)
    (fun d hd ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hd
      fin_cases k <;> decide)

private lemma sec422_accessible : sec422Lot.Accessible sec422Vars :=
  accessible0_of sec422Lot sec422S0 sec422Sy fun a ha ↦ by
    simp only [sec422S0, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨sec422Vs 1, sec422_vs_mem 1, GridLot.mem_park0Neighbors.mpr
        ⟨sec422_SyD (sec422_vs_mem 1), by dsimp [sec422Lot, sec422Vs]; omega⟩⟩
    · exact ⟨sec422Vs 2, sec422_vs_mem 2, GridLot.mem_park0Neighbors.mpr
        ⟨sec422_SyD (sec422_vs_mem 2), by dsimp [sec422Lot, sec422Vs]; omega⟩⟩
    · exact ⟨sec422Vs 5, sec422_vs_mem 5, GridLot.mem_park0Neighbors.mpr
        ⟨sec422_SyD (sec422_vs_mem 5), by dsimp [sec422Lot, sec422Vs]; omega⟩⟩
    · exact ⟨sec422Vs 6, sec422_vs_mem 6, GridLot.mem_park0Neighbors.mpr
        ⟨sec422_SyD (sec422_vs_mem 6), by dsimp [sec422Lot, sec422Vs]; omega⟩⟩

private lemma sec422_dirTailHeadAnti :
    sec422Lot.OneWayDirectionTail sec422Vars sec422Z ∧
      sec422Lot.OneWayDirectionHead sec422Vars sec422Z ∧
      sec422Lot.OneWayAntiParallel sec422Z := by
  have hA_inv : ∀ e ∈ sec422A,
      (e.1.1 = e.2.1 ∧
        (((e.1.1 : ℕ) % 2 = 0 ∧ (e.1.2 : ℕ) < e.2.2) ∨
         ((e.1.1 : ℕ) % 2 = 1 ∧ (e.2.2 : ℕ) < e.1.2))) ∨
      (e.1.2 = e.2.2 ∧
        (((e.1.2 : ℕ) = 1 ∧ (e.1.1 : ℕ) < e.2.1) ∨
         ((e.1.2 : ℕ) = 0 ∧ (e.1.1 : ℕ) % 2 = 1 ∧ (e.2.1 : ℕ) % 2 = 0))) := fun e he ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    fin_cases i <;> decide
  have hanti : ∀ e ∈ sec422A, e.swap ∉ sec422A := fun e he hsw ↦ by
    have h1 := hA_inv e he
    have h2 := hA_inv e.swap hsw
    simp only [Prod.fst_swap, Prod.snd_swap] at h2
    rcases h1 with ⟨hr, hc⟩ | ⟨hc, hr⟩ <;> rcases h2 with ⟨hr', hc'⟩ | ⟨hc', hr'⟩
    · rcases hc with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> rcases hc' with ⟨_, hlt'⟩ | ⟨_, hlt'⟩ <;> omega
    · rw [← hc'] at hc; rcases hc with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> omega
    · rw [← hr'] at hr; rcases hr with ⟨_, hlt⟩ | ⟨_, _, _⟩ <;> omega
    · rcases hr with ⟨_, hlt⟩ | ⟨_, _, _⟩ <;> rcases hr' with ⟨_, hlt'⟩ | ⟨_, _, _⟩ <;> omega
  exact dirTailHeadAnti_ofArcs sec422Lot sec422S0 ∅ sec422Sy sec422A
    (fun _ he ↦ by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he; exact sec422_es1_mem k)
    (fun _ he ↦ by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he; exact sec422_es2_mem k)
    hanti

private lemma sec422_es_adj (k : Fin 9) :
    sec422Lot.driveDigraph.Adj (sec422Es k).1 (sec422Es k).2 :=
  (adj_iff_adjCoords sec422Lot _ _).mpr
    ⟨sec422_SyD (sec422_es1_mem k), sec422_SyD (sec422_es2_mem k), by fin_cases k <;> decide⟩

private lemma sec422_entranceConnected : sec422Lot.EntranceConnected sec422Vars := by
  have hfwd : ∀ k : Fin 9,
      (sec422Lot.activeDriveDigraph sec422Vars).Adj (sec422Es k).1 (sec422Es k).2 := fun k ↦
    activeDriveDigraph_adj_of_layoutOfFinsets sec422_SyD
      (sec422_es1_mem k) (sec422_es2_mem k) (sec422_es_adj k)
  have hrev : ∀ k : Fin 9,
      (sec422Lot.activeDriveDigraph sec422Vars).Adj (sec422Es k).2 (sec422Es k).1 := fun k ↦
    activeDriveDigraph_adj_of_layoutOfFinsets sec422_SyD
      (sec422_es2_mem k) (sec422_es1_mem k) (sec422Lot.isSymmetric_driveDigraph (sec422_es_adj k))
  have p10 := ReflTransGen.single (hfwd 3)
  have p20 := ReflTransGen.head (hrev 8) p10
  have p30 := ReflTransGen.head (hfwd 7) p20
  rw [GridLot.entranceConnected_def]
  intro u hu
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (mem_Sy_of_active hu)
  rw [← hk]
  change ReflTransGen (sec422Lot.activeDriveDigraph sec422Vars).Adj (sec422Vs k) (sec422Vs 0)
  fin_cases k <;> first
    | exact ReflTransGen.refl | exact ReflTransGen.single (hrev 0)
    | exact ReflTransGen.head (hrev 1) (ReflTransGen.single (hrev 0)) | exact p10 | exact p20
    | exact ReflTransGen.head (hrev 4) p20 | exact ReflTransGen.head (hfwd 6) p30 | exact p30

private lemma sec422_cyclePair (u : Fin 4 × Fin 4) (huS : u ∈ sec422Sy) :
    ∃ v₁ v₂, v₁ ∈ sec422Lot.driveAdjSet u ∧ v₂ ∈ sec422Lot.driveAdjSet u ∧ v₁ ≠ v₂ ∧
      sec422Vars.y v₁ = 1 ∧ sec422Vars.y v₂ = 1 ∧
      sec422Z.dir (u, v₁) = 1 ∧ sec422Z.dir (v₂, u) = 1 := by
  have mk_pair : ∀ (u : Fin 4 × Fin 4) (k₁ k₂ : Fin 9),
      (sec422Es k₁).1 = u → (sec422Es k₂).2 = u → (sec422Es k₁).2 ≠ (sec422Es k₂).1 →
      ∃ a b, a ∈ sec422Lot.driveAdjSet u ∧ b ∈ sec422Lot.driveAdjSet u ∧ a ≠ b ∧
        sec422Vars.y a = 1 ∧ sec422Vars.y b = 1 ∧
        sec422Z.dir (u, a) = 1 ∧ sec422Z.dir (b, u) = 1 := by
    intro u k₁ k₂ hk₁ hk₂ hne
    refine ⟨(sec422Es k₁).2, (sec422Es k₂).1,
      GridLot.mem_driveAdjSet.mpr (hk₁ ▸ sec422_es_adj k₁),
      GridLot.mem_driveAdjSet.mpr (sec422Lot.isSymmetric_driveDigraph (hk₂ ▸ sec422_es_adj k₂)),
      hne, layoutOfFinsets_y_eq_one (sec422_es2_mem k₁),
      layoutOfFinsets_y_eq_one (sec422_es1_mem k₂),
      dirOfArcs_eq_one ((Prod.ext hk₁.symm rfl : (u, (sec422Es k₁).2) = sec422Es k₁) ▸
        sec422_es_mem k₁),
      dirOfArcs_eq_one ((Prod.ext rfl hk₂.symm : ((sec422Es k₂).1, u) = sec422Es k₂) ▸
        sec422_es_mem k₂)⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp huS
  rw [← hi]
  fin_cases i <;> first
    | exact mk_pair (0, 0) 0 3 rfl rfl (by decide) | exact mk_pair (0, 1) 1 0 rfl rfl (by decide)
    | exact mk_pair (1, 1) 2 1 rfl rfl (by decide) | exact mk_pair (1, 0) 3 2 rfl rfl (by decide)
    | exact mk_pair (2, 0) 4 7 rfl rfl (by decide) | exact mk_pair (2, 1) 5 4 rfl rfl (by decide)
    | exact mk_pair (3, 1) 6 5 rfl rfl (by decide) | exact mk_pair (3, 0) 7 6 rfl rfl (by decide)

private lemma sec422_validInequalities :
    sec422Lot.OneWayDeadEndZero sec422Vars ∧
      sec422Lot.OneWayAtLeastTwoNeighbors sec422Vars ∧
      sec422Lot.OneWayOutflowCount sec422Vars sec422Z ∧
      sec422Lot.OneWayInflowCount sec422Vars sec422Z := by
  have hb := (GridLot.binaryLayout_def sec422Lot sec422Vars).mp
    (binaryLayout_of_finsets sec422Lot sec422S0 ∅ sec422Sy)
  rw [GridLot.oneWayDeadEndZero_def, GridLot.oneWayAtLeastTwoNeighbors_def,
    GridLot.oneWayOutflowCount_def, GridLot.oneWayInflowCount_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu hcard1
    have huD := (Finset.mem_sdiff.mp hu).1
    rcases hb.2.2 u huD with h0 | h1
    · exact h0
    · exfalso
      obtain ⟨v₁, v₂, hv₁, hv₂, hne12, -⟩ :=
        sec422_cyclePair u (mem_Sy_of_active (GridLot.mem_activeDriveSet.mpr ⟨huD, h1⟩))
      have hsub : ({v₁, v₂} : Finset (Fin 4 × Fin 4)) ⊆ sec422Lot.driveAdjSet u :=
        Finset.insert_subset_iff.mpr ⟨hv₁, Finset.singleton_subset_iff.mpr hv₂⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hne12, hcard1] at hc
      omega
  · intro u hu _
    have huD := (Finset.mem_sdiff.mp hu).1
    have hnn : ∀ v ∈ sec422Lot.driveAdjSet u, 0 ≤ sec422Vars.y v := fun v _ ↦
      layoutOfFinsets_y_nonneg sec422S0 ∅ sec422Sy v
    rcases hb.2.2 u huD with h0 | h1
    · rw [h0, mul_zero]; exact Finset.sum_nonneg hnn
    · rw [h1, mul_one]
      obtain ⟨v₁, v₂, hv₁, hv₂, hne12, hy₁, hy₂, -⟩ :=
        sec422_cyclePair u (mem_Sy_of_active (GridLot.mem_activeDriveSet.mpr ⟨huD, h1⟩))
      linarith [Finset.add_le_sum hnn hv₁ hv₂ hne12]
  · intro u hu
    have huD := (Finset.mem_sdiff.mp hu).1
    have hnn : ∀ v ∈ sec422Lot.driveAdjSet u, 0 ≤ sec422Z.dir (u, v) := fun v _ ↦
      dirOfArcs_nonneg sec422A (u, v)
    rcases hb.2.2 u huD with h0 | h1
    · rw [h0]; exact Finset.sum_nonneg hnn
    · rw [h1]
      obtain ⟨v₁, _, hv₁, _, _, _, _, hz1, _⟩ :=
        sec422_cyclePair u (mem_Sy_of_active (GridLot.mem_activeDriveSet.mpr ⟨huD, h1⟩))
      have hle : sec422Z.dir (u, v₁) ≤ ∑ v ∈ sec422Lot.driveAdjSet u, sec422Z.dir (u, v) :=
        Finset.single_le_sum (s := sec422Lot.driveAdjSet u)
          (f := fun v ↦ sec422Z.dir (u, v)) hnn hv₁
      linarith
  · intro u hu
    have huD := (Finset.mem_sdiff.mp hu).1
    have hnn : ∀ v ∈ sec422Lot.driveInAdjSet u, 0 ≤ sec422Z.dir (v, u) := fun v _ ↦
      dirOfArcs_nonneg sec422A (v, u)
    rcases hb.2.2 u huD with h0 | h1
    · rw [h0]; exact Finset.sum_nonneg hnn
    · rw [h1]
      obtain ⟨_, v₂, _, hv₂, _, _, _, _, hz2⟩ :=
        sec422_cyclePair u (mem_Sy_of_active (GridLot.mem_activeDriveSet.mpr ⟨huD, h1⟩))
      have hv₂_in : v₂ ∈ sec422Lot.driveInAdjSet u :=
        (GridLot.driveInAdjSet_eq_driveAdjSet sec422Lot u) ▸ hv₂
      have hle : sec422Z.dir (v₂, u) ≤ ∑ v ∈ sec422Lot.driveInAdjSet u, sec422Z.dir (v, u) :=
        Finset.single_le_sum (s := sec422Lot.driveInAdjSet u) (f := fun v ↦ sec422Z.dir (v, u))
          hnn hv₂_in
      linarith

private lemma sec422_z_step (k : Fin 9) :
    (sec422Lot.zActiveDigraph sec422Z).Adj (sec422Es k).1 (sec422Es k).2 :=
  zActiveDigraph_adj_of_dirOfArcs (sec422_es_adj k) (sec422_es_mem k)

private lemma sec422_z_reach_bot {u v : Fin 4 × Fin 4}
    (hp : ReflTransGen (sec422Lot.zActiveDigraph sec422Z).Adj u v) (hu : 2 ≤ (u.1 : ℕ)) :
    2 ≤ (v.1 : ℕ) := by
  induction hp with
  | refl => exact hu
  | @tail x y _ hxy ih =>
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (mem_A_of_zActive hxy)
    have hxk : (sec422Es k).1 = x := congrArg Prod.fst hk
    have hyk : (sec422Es k).2 = y := congrArg Prod.snd hk
    have hx : 2 ≤ ((sec422Es k).1.1 : ℕ) := hxk ▸ ih
    have hy : 2 ≤ ((sec422Es k).2.1 : ℕ) := by revert hx; fin_cases k <;> decide
    exact hyk ▸ hy

private lemma sec422_reachSets :
    sec422Lot.activeDriveSet sec422Vars = sec422Sy ∧
      sec422Lot.activeReachToEntrance sec422Vars sec422Z = sec422Top ∧
      sec422Lot.activeReachFromExit sec422Vars sec422Z = sec422Bot := by
  have hact : sec422Lot.activeDriveSet sec422Vars = sec422Sy :=
    activeDriveSet_layoutOfFinsets sec422S0 ∅ sec422_SyD
  refine ⟨hact, ?_, ?_⟩
  · ext u
    rw [GridLot.mem_activeReachToEntrance, hact]
    constructor
    · rintro ⟨huS, hp⟩
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp huS
      have hnot4 : ¬ (4 ≤ k.1) := fun hk4 ↦ by
        have hbot_k : 2 ≤ ((sec422Vs k).1 : ℕ) := by revert hk4; fin_cases k <;> decide
        exact absurd (sec422_z_reach_bot (hk ▸ hp) hbot_k) (by dsimp [sec422Lot]; decide)
      rw [← hk]; revert hnot4; fin_cases k <;> decide
    · intro hut
      have z1 := sec422_z_step 1; have z2 := sec422_z_step 2; have z3 := sec422_z_step 3
      simp only [sec422Top, Finset.mem_insert, Finset.mem_singleton] at hut
      rcases hut with rfl | rfl | rfl | rfl
      · exact ⟨sec422_vs_mem 0, ReflTransGen.refl⟩
      · exact ⟨sec422_vs_mem 1,
        ReflTransGen.head z1 (ReflTransGen.head z2 (ReflTransGen.single z3))⟩
      · exact ⟨sec422_vs_mem 2, ReflTransGen.head z2 (ReflTransGen.single z3)⟩
      · exact ⟨sec422_vs_mem 3, ReflTransGen.single z3⟩
  · ext u
    rw [GridLot.mem_activeReachFromExit, hact]
    constructor
    · rintro ⟨huS, hp⟩
      have h20 := sec422_z_reach_bot hp (by dsimp [sec422Lot]; decide)
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp huS
      rw [← hk]; have h2k : 2 ≤ ((sec422Vs k).1 : ℕ) := hk ▸ h20
      revert h2k; fin_cases k <;> decide
    · intro hub
      have z4 := sec422_z_step 4; have z5 := sec422_z_step 5; have z6 := sec422_z_step 6
      simp only [sec422Bot, Finset.mem_insert, Finset.mem_singleton] at hub
      rcases hub with rfl | rfl | rfl | rfl
      · exact ⟨sec422_vs_mem 4, ReflTransGen.refl⟩
      · exact ⟨sec422_vs_mem 5, ReflTransGen.single z4⟩
      · exact ⟨sec422_vs_mem 6, ReflTransGen.head z4 (ReflTransGen.single z5)⟩
      · exact ⟨sec422_vs_mem 7,
        ReflTransGen.head z4 (ReflTransGen.head z5 (ReflTransGen.single z6))⟩

private lemma sec422_bridge_cut_ge {R : Finset (Fin 4 × Fin 4)}
    (h10R : ((1, 0) : Fin 4 × Fin 4) ∈ R) (h20nR : ((2, 0) : Fin 4 × Fin 4) ∉ R) :
    (sec422Lot.gridArcs.card : ℝ) ≤
      TauCeti.arrowSum (sec422Lot.oneWaySepWeight sec422Z (sec422Lot.gridArcs.card : ℝ)) R Rᶜ := by
  have hadj_bridge : sec422Lot.driveDigraph.Adj (1, 0) (2, 0) :=
    (adj_iff_adjCoords sec422Lot _ _).mpr ⟨sec422_SyD (sec422_vs_mem 3),
      sec422_SyD (sec422_vs_mem 4),
      Or.inr ⟨rfl, by decide⟩⟩
  have hM_nn : (0 : ℝ) ≤ (sec422Lot.gridArcs.card : ℝ) := Nat.cast_nonneg _
  have hweight_nn : 0 ≤ sec422Lot.oneWaySepWeight sec422Z (sec422Lot.gridArcs.card : ℝ) :=
    fun u v _ ↦ by
      classical
      rw [GridLot.oneWaySepWeight_apply]
      split_ifs <;> [exact hM_nn; exact zero_le_one]
  let e' : sec422Lot.driveDigraph.AdjHom (1, 0) (2, 0) := ⟨hadj_bridge⟩
  have hle := TauCeti.apply_le_arrowSum hweight_nn h10R (Finset.mem_compl.mpr h20nR) e'
  have hz1 : sec422Z.dir ((1, 0), (2, 0)) = 1 := dirOfArcs_eq_one (sec422_es_mem 8)
  have hwt : sec422Lot.oneWaySepWeight sec422Z (sec422Lot.gridArcs.card : ℝ) e' =
      (sec422Lot.gridArcs.card : ℝ) := by
    classical
    rw [GridLot.oneWaySepWeight_apply, ite_eq_left hz1]
  linarith

/-- Counterexample for Section 4.2.2 (`main_v3.tex:1088,1093`, `arXiv:2506.09961v3`): on a `4 × 4`
one-way admissible lot (`ω = 1, ℓ = 2, δ = 1, B = ∅, Q = ∅`, entrance `(0, 0)`, exit `(2, 0)`),
consider two 4-cycles `(0, 0) → (0, 1) → (1, 1) → (1, 0) → (0, 0)` and
`(2, 0) → (2, 1) → (3, 1) → (3, 0) → (2, 0)` connected by a single forward active bridge
`((1, 0), (2, 0))`. This layout satisfies all valid inequalities
`(3)–(5), (12)–(14), (24)–(28), (29), (32), (40)–(43)` with `stallCount = 4`, yet is disconnected
(`¬ OneWayDirectedConnected`): `D^{int}_{pq} = D^{int} \ D^{int}_{rs}` is the top 4-cycle and
`D^{int} \ D^{int}_{pq} = D^{int}_{rs}` is the bottom 4-cycle. Because active arc `((1, 0), (2, 0))`
crosses from `D^{int}_{pq}` to `D^{int}_{rs}`, **every** separating cut `(R, Rᶜ)` under the
literal orientations of `main_v3.tex:1088` (`D^{int}_{pq} ⊆ R, Disjoint R (D^{int} \ D^{int}_{pq})`)
and `main_v3.tex:1093` (`D^{int} \ D^{int}_{rs} ⊆ R, Disjoint R D^{int}_{rs}`) has `M ≤ arrowSum`,
whereas repaired `GridLot.exists_minWeightedEdgeCut_entrance` and
`GridLot.exists_minWeightedEdgeCut_exit` find cuts strictly below `M` yielding violated `(44)` and
`(45)` cuts. (In `v3`, the unbound `(i, j)` index in `(44)–(45)` was fixed at
`main_v3.tex:1090,1095`, while this reversed super-source/super-sink orientation persists.) -/
theorem section422_reversedCutOrientation_fails :
    ∃ (L : GridLot 4 4) (vars : LayoutAssignment 4 4) (z : DirectionAssignment 4 4),
      let M : ℝ := (L.gridArcs.card : ℝ)
      let D_pq := L.activeReachToEntrance vars z
      let D_rs := L.activeReachFromExit vars z
      let D_int := L.activeDriveSet vars
      L.OneWayAdmissible ∧ L.SinglePurpose vars ∧ L.Accessible vars ∧
        L.FixedOneWayDrive vars ∧ L.BinaryLayout vars ∧ L.BinaryDirection z ∧
        L.OneWayDirectionTail vars z ∧ L.OneWayDirectionHead vars z ∧ L.OneWayAntiParallel z ∧
        L.TwoWayVertexCut vars ∧ L.ForwardHopInequality vars ∧ L.ReverseHopInequality vars ∧
        L.OneWayDeadEndZero vars ∧ L.OneWayAtLeastTwoNeighbors vars ∧
        L.OneWayOutflowCount vars z ∧ L.OneWayInflowCount vars z ∧
        L.stallCount vars = 4 ∧ ¬ L.OneWayDirectedConnected vars z ∧
        D_pq.card < D_int.card ∧ D_rs.card < D_int.card ∧
        (∀ R : Finset (Fin 4 × Fin 4), D_pq ⊆ R → Disjoint R (D_int \ D_pq) →
          M ≤ TauCeti.arrowSum (L.oneWaySepWeight z M) R Rᶜ) ∧
        (∀ R : Finset (Fin 4 × Fin 4), D_int \ D_rs ⊆ R → Disjoint R D_rs →
          M ≤ TauCeti.arrowSum (L.oneWaySepWeight z M) R Rᶜ) ∧
        (∃ R₁ W₁ R₂ W₂,
          TauCeti.arrowSum (L.oneWaySepWeight z M) R₁ R₁ᶜ < M ∧
          L.IsOneWayPartition L.entrance W₁ ∧
          (∀ m ∈ D_int \ D_pq, ¬ L.StrongOneWayEntranceEdgeCut vars z W₁ m m) ∧
          TauCeti.arrowSum (L.oneWaySepWeight z M) R₂ R₂ᶜ < M ∧
          L.IsOneWayPartition L.exit W₂ ∧
          (∀ m ∈ D_int \ D_rs, ¬ L.StrongOneWayExitEdgeCut vars z W₂ m m)) := by
  have hL_ow : sec422Lot.OneWayAdmissible := (GridLot.oneWayAdmissible_def sec422Lot).mpr
    ⟨by decide, by decide, by decide, by decide, sec422_SyD (sec422_vs_mem 0),
      sec422_SyD (sec422_vs_mem 4), by simp [sec422Lot]⟩
  have hL_ow' := (GridLot.oneWayAdmissible_def sec422Lot).mp hL_ow
  have hb : sec422Lot.BinaryLayout sec422Vars :=
    binaryLayout_of_finsets sec422Lot sec422S0 ∅ sec422Sy
  have hbz : sec422Lot.BinaryDirection sec422Z := binaryDirection_ofArcs sec422Lot sec422A
  have hfix : sec422Lot.FixedOneWayDrive sec422Vars :=
    fixedOneWayDrive_empty sec422Lot sec422S0 ∅ sec422Sy rfl
      (sec422_vs_mem 0) (sec422_vs_mem 4)
  have hfix_tw : sec422Lot.FixedTwoWayDrive sec422Vars :=
    fixedTwoWayDrive_empty sec422Lot sec422S0 ∅ sec422Sy rfl (sec422_vs_mem 0)
  have hvcut : sec422Lot.TwoWayVertexCut sec422Vars :=
    (GridLot.twoWayVertexCut_iff_entranceConnected hL_ow'.2.2.2.2.1 hb hfix_tw).mpr
      sec422_entranceConnected
  have hbc_tw : sec422Lot.TwoWayBranchCutFeasibleLit sec422Vars :=
    (GridLot.twoWayBranchCutFeasibleLit_def sec422Lot sec422Vars).mpr
      ⟨((GridLot.singlePurpose_def sec422Lot sec422Vars).mp sec422_singlePurpose).2,
        sec422_accessible, hfix_tw, hb, hvcut⟩
  obtain ⟨hact_eq, hDpq_eq, hDrs_eq⟩ := sec422_reachSets
  have hnot_dir : ¬ sec422Lot.OneWayDirectedConnected sec422Vars sec422Z := fun hdir ↦ by
    have hdir' := (GridLot.oneWayDirectedConnected_def sec422Lot sec422Vars sec422Z).mp hdir
    have h20_top := (hdir' (2, 0) (GridLot.mem_activeDriveSet.mpr
      ⟨sec422_SyD (sec422_vs_mem 4), layoutOfFinsets_y_eq_one (sec422_vs_mem 4)⟩)).1
    have h00 := sec422_z_reach_bot h20_top (by dsimp [sec422Lot]; decide)
    exact absurd h00 (by dsimp [sec422Lot]; decide)
  have hSy_inj : Function.Injective sec422Vs := by decide
  have hSy8 : sec422Sy.card = 8 := by
    rw [sec422Sy, Finset.card_image_of_injective _ hSy_inj]; decide
  have htop_lt : (sec422Lot.activeReachToEntrance sec422Vars sec422Z).card <
      (sec422Lot.activeDriveSet sec422Vars).card := by
    rw [hDpq_eq, hact_eq, hSy8]; decide
  have hbot_lt : (sec422Lot.activeReachFromExit sec422Vars sec422Z).card <
      (sec422Lot.activeDriveSet sec422Vars).card := by
    rw [hDrs_eq, hact_eq, hSy8]; decide
  have hrev_ent : ∀ R : Finset (Fin 4 × Fin 4),
      sec422Lot.activeReachToEntrance sec422Vars sec422Z ⊆ R →
      Disjoint R (sec422Lot.activeDriveSet sec422Vars \
        sec422Lot.activeReachToEntrance sec422Vars sec422Z) →
      (sec422Lot.gridArcs.card : ℝ) ≤
        TauCeti.arrowSum (sec422Lot.oneWaySepWeight sec422Z (sec422Lot.gridArcs.card : ℝ))
          R Rᶜ := fun R hR1 hR2 ↦
    sec422_bridge_cut_ge (hR1 (hDpq_eq ▸ by decide))
      (Finset.disjoint_right.mp hR2
        (Finset.mem_sdiff.mpr ⟨hact_eq ▸ sec422_vs_mem 4, hDpq_eq ▸ by decide⟩))
  have hrev_exit : ∀ R : Finset (Fin 4 × Fin 4),
      sec422Lot.activeDriveSet sec422Vars \
          sec422Lot.activeReachFromExit sec422Vars sec422Z ⊆ R →
      Disjoint R (sec422Lot.activeReachFromExit sec422Vars sec422Z) →
      (sec422Lot.gridArcs.card : ℝ) ≤
        TauCeti.arrowSum (sec422Lot.oneWaySepWeight sec422Z (sec422Lot.gridArcs.card : ℝ))
          R Rᶜ := fun R hR1 hR2 ↦
    sec422_bridge_cut_ge
      (hR1 (Finset.mem_sdiff.mpr ⟨hact_eq ▸ sec422_vs_mem 3, hDrs_eq ▸ by decide⟩))
      (Finset.disjoint_right.mp hR2 (hDrs_eq ▸ by decide))
  have hadj_bridge : sec422Lot.driveDigraph.Adj (1, 0) (2, 0) :=
    (adj_iff_adjCoords sec422Lot _ _).mpr ⟨sec422_SyD (sec422_vs_mem 3),
      sec422_SyD (sec422_vs_mem 4),
      Or.inr ⟨rfl, by decide⟩⟩
  have hM_half : (sec422Lot.gridArcs.card : ℝ) / 2 < (sec422Lot.gridArcs.card : ℝ) :=
    GridLot.half_gridArcs_lt_gridArcs_of_nonempty
      ⟨((1, 0), (2, 0)), GridLot.mem_gridArcs.mpr hadj_bridge⟩
  obtain ⟨R₁, W₁, _, _, _, hlt₁, hpart₁, _, _, hviol₁, _⟩ :=
    GridLot.exists_minWeightedEdgeCut_entrance hL_ow'.2.2.2.2.1 hb hfix
      sec422_dirTailHeadAnti.2.1 hbz hM_half
  obtain ⟨R₂, W₂, _, _, _, hlt₂, hpart₂, _, _, hviol₂, _⟩ :=
    GridLot.exists_minWeightedEdgeCut_exit hL_ow'.2.2.2.2.2.1 hb hfix
      sec422_dirTailHeadAnti.2.1 hbz hM_half
  have hstall : sec422Lot.stallCount sec422Vars = 4 := by
    rw [sec422Vars, stallCount_of_finsets0 sec422Lot sec422S0 sec422Sy sec422_S0D]
    have hc4 : sec422S0.card = 4 := by decide
    simp [hc4]
  exact ⟨sec422Lot, sec422Vars, sec422Z, hL_ow, sec422_singlePurpose, sec422_accessible,
    hfix, hb, hbz, sec422_dirTailHeadAnti.1, sec422_dirTailHeadAnti.2.1,
    sec422_dirTailHeadAnti.2.2, hvcut,
    GridLot.forwardHop_valid (by dsimp [sec422Lot]; decide) hbc_tw,
    GridLot.reverseHop_valid (by dsimp [sec422Lot]; decide) hbc_tw,
    sec422_validInequalities.1, sec422_validInequalities.2.1,
    sec422_validInequalities.2.2.1, sec422_validInequalities.2.2.2,
    hstall, hnot_dir, htop_lt, hbot_lt, hrev_ent, hrev_exit,
    ⟨R₁, W₁, R₂, W₂, hlt₁, hpart₁, hviol₁, hlt₂, hpart₂, hviol₂⟩⟩

end Papers.arxiv_2506_09961
