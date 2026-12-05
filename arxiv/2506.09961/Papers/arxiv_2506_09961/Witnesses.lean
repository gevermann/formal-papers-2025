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
public import Papers.arxiv_2506_09961.OneWayIntegrality

import Papers.arxiv_2506_09961.WitnessHelpers

import Mathlib.Tactic.Linarith

/-!
# Non-Vacuity Witnesses and Qualitative Separations for Sections 2–4

Concrete non-degenerate finite `GridLot` witnesses (`μ ≥ 2`, `ν ≥ 2`, `stallCount > 0`) for
Sections 2–4 of `arXiv:2506.09961v3` (Appendix B (`sec:practical_considerations`, formerly
Appendix A in `v1`) witnesses live in `Papers.arxiv_2506_09961.AppendixAWitnesses`):

1. **Core formulations, integrality, and obstructed/existing-drive witnesses**:
   `twoWay_nonvacuous`, `twoWayIntegrality_nonvacuous`, `oneWay_nonvacuous` (`3 ≤ |D^{act}|`,
   `f ≠ g`), `oneWayIntegrality_nonvacuous`, and
   `admissible_nonemptyBlockedAndExistingDrive_nonvacuous` (`B.Nonempty`, `Q.Nonempty`).
2. **Qualitative separations, cut separation, and direct arc removal**:
   `exists_accessible_singlePurpose_not_twoWayVertexCut`, `twoWayMengerSeparator_nonvacuous`,
   `exists_twoWayVertexCut_not_oneWayDirectedConnected`,
   `exists_oneWayBranchCutFeasible_not_oneWayMIPFeasible`, `oneWayWeightedEdgeCut_nonvacuous`,
   and `oneWayDirectArcRemoval_three_le_nonvacuous`.
-/

public section

namespace Papers.arxiv_2506_09961

open Finset Relation TauCeti
open Combinatorics.Grid

private lemma singleton_isOneWayPartition {μ ν : ℕ} (L : GridLot μ ν) {u : Fin μ × Fin ν}
    (hu : u ∈ L.validDrive) : L.IsOneWayPartition u {u} := by
  rw [GridLot.isOneWayPartition_def]
  refine ⟨Finset.singleton_subset_iff.mpr hu, Finset.mem_singleton_self _, ?_⟩
  rw [GridLot.stronglyConnectedOn_def]
  intro a ha b hb; rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]

private lemma mem_invDriveCut_self {μ ν : ℕ} (L : GridLot μ ν) (c : Fin μ × Fin ν)
    {W : Finset (Fin μ × Fin ν)} (hcD : c ∈ L.validDrive) (hcDC : c ∈ L.driveCells c)
    (hcW : c ∈ W) : c ∈ L.invDriveCut c W :=
  GridLot.mem_invDriveCut.mpr ⟨GridLot.mem_invDrive.mpr ⟨hcD, hcDC⟩, hcW⟩

private lemma arcVecOfFlow_mem_intPoints {μ ν : ℕ} (L : GridLot μ ν) {f : FlowAssignment μ ν}
    (hf : ∀ e, ∃ k : ℤ, f.flow e = k) : L.arcVecOfFlow f ∈ intPoints L.gridArcs :=
  mem_intPoints_iff.mpr fun e ↦
    let ⟨k, hk⟩ := hf e.1; ⟨k, by rw [GridLot.arcVecOfFlow_def, hk]⟩

/-! ### 1. Core non-vacuity, polyhedral integrality, and obstructed/existing-drive witnesses -/

private def lot2x5 : GridLot 2 5 where
  parkWidth := 1; parkLength := 2; driveWidth := 2
  blocked := ∅; existingDrive := ∅; entrance := (0, 0); exit := (0, 0)

private def lot2x5S0 : Finset (Fin 2 × Fin 5) := {(0, 3), (1, 3)}
private def lot2x5Sy : Finset (Fin 2 × Fin 5) := {(0, 0), (0, 1)}
private def lot2x5Vars : LayoutAssignment 2 5 := layoutOfFinsets lot2x5S0 ∅ lot2x5Sy

private lemma lot2x5_core :
    lot2x5.TwoWayAdmissible ∧ lot2x5.TwoWayBranchCutFeasible lot2x5Vars ∧
      lot2x5.gridArcs.Nonempty ∧ lot2x5.defaultBigM = ((3 : ℤ) : ℝ) ∧
      lot2x5.IsTwoWayVertexSep {(0, 1)} ∧
      (0, 3) ∈ lot2x5.twoWayPartitionComp {(0, 1)} ∧
      (0, 3) ∈ lot2x5.invDriveCut (0, 3) (lot2x5.twoWayPartitionComp {(0, 1)}) ∧
      lot2x5.StrongVertexCut lot2x5Vars {(0, 1)} (0, 3) (0, 3) ∧
      lot2x5.stallCount lot2x5Vars = 2 := by
  obtain ⟨hSyD, _, hL, hb, hsp, hacc, hfix, hstall⟩ := twoWayColGapConst_core lot2x5 lot2x5S0
    lot2x5Sy 3 (0, 1) rfl rfl rfl (by decide) (by decide) (by simp [lot2x5, lot2x5Sy])
    (by simp [lot2x5Sy]) (by dsimp [lot2x5]; decide) (by dsimp [lot2x5]; decide)
    (by decide) (by dsimp [lot2x5]; decide) (by dsimp [lot2x5]; decide)
  have he_adj : lot2x5.driveDigraph.Adj (0, 1) (0, 0) := (adj_iff_adjCoords lot2x5 _ _).mpr
    ⟨hSyD (by simp [lot2x5Sy]), hSyD (by simp [lot2x5Sy]), Or.inl ⟨rfl, by decide⟩⟩
  have hconn : lot2x5.EntranceConnected lot2x5Vars :=
    (GridLot.entranceConnected_def lot2x5 lot2x5Vars).mpr fun u hu ↦ by
      rcases Finset.mem_insert.mp (mem_Sy_of_active hu) with rfl | hu'
      · exact ReflTransGen.refl
      · rw [Finset.mem_singleton.mp hu']
        exact ReflTransGen.single (activeDriveDigraph_adj_of_layoutOfFinsets hSyD
          (by simp [lot2x5Sy]) (by simp [lot2x5, lot2x5Sy]) he_adj)
  have hentD : lot2x5.entrance ∈ lot2x5.validDrive := hSyD (by simp [lot2x5, lot2x5Sy])
  have hvcut := (GridLot.twoWayVertexCut_iff_entranceConnected hentD hb hfix).mpr hconn
  have hvd : lot2x5.validDrive = {(0, 0), (0, 1), (0, 2), (0, 3)} := by
    ext ⟨r, c⟩; fin_cases r <;> fin_cases c <;> decide
  have hM3 : lot2x5.defaultBigM = ((3 : ℤ) : ℝ) := by
    have hc4 : lot2x5.validDrive.card = 4 := by rw [hvd]; decide
    rw [GridLot.defaultBigM_def, hc4]; norm_num
  have h03D : ((0, 3) : Fin 2 × Fin 5) ∈ lot2x5.validDrive := hvd ▸ by simp
  have hsep : lot2x5.IsTwoWayVertexSep {(0, 1)} :=
    (GridLot.isTwoWayVertexSep_def lot2x5 {(0, 1)}).mpr
      ⟨Finset.singleton_subset_iff.mpr (hSyD (by simp [lot2x5Sy])), by decide⟩
  have h03_comp : ((0, 3) : Fin 2 × Fin 5) ∈ lot2x5.twoWayPartitionComp {(0, 1)} := by
    refine GridLot.mem_twoWayPartitionComp.mpr ⟨h03D, fun hside ↦ ?_, by decide⟩
    rw [GridLot.mem_twoWayPartitionSide, GridLot.reachableAvoidingEntrance_def] at hside
    rcases ReflTransGen.cases_head hside.2.2 with heq | ⟨b, ⟨_, hb01, hdig⟩, _⟩
    · exact absurd heq.symm (by decide : ((0, 3) : Fin 2 × Fin 5) ≠ (0, 0))
    · obtain ⟨_, hbD, hcoord⟩ := (adj_iff_adjCoords lot2x5 _ _).mp hdig
      rw [hvd] at hbD; dsimp [lot2x5] at hb01 hcoord
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbD
      rcases hbD with rfl | rfl | rfl | rfl <;>
        first | exact hb01 (Finset.mem_singleton_self _) | exact absurd hcoord (by decide)
  have h03_inv := mem_invDriveCut_self lot2x5 (0, 3) h03D
    (GridLot.mem_driveCells.mpr (by decide)) h03_comp
  have hsp' := (GridLot.singlePurpose_def lot2x5 lot2x5Vars).mp hsp
  have hstall2 : lot2x5.stallCount lot2x5Vars = 2 := by
    have hc2 : lot2x5S0.card = 2 := by decide
    change lot2x5.stallCount (layoutOfFinsets lot2x5S0 ∅ lot2x5Sy) = 2
    rw [hstall, hc2]; norm_num
  exact ⟨hL, (GridLot.twoWayBranchCutFeasible_def lot2x5 lot2x5Vars).mpr ⟨hsp, hacc, hfix, hb,
    hvcut⟩,
    ⟨((0, 1), (0, 0)), GridLot.mem_gridArcs.mpr he_adj⟩, hM3, hsep, h03_comp, h03_inv,
    GridLot.strongVertexCut_valid (by decide) hsp'.2 hacc hb hvcut hsep h03_comp h03_inv, hstall2⟩

/-- Non-degenerate non-vacuity witness for two-way MIP `(1), (3)–(9), (11)–(15)` and branch-and-cut
`(1), (3)–(5), (11)–(14), (29)`: a `2 × 5` lot (`ω = 1`, `ℓ = 2`, `δ = 2`) with overlapping active
driving fields `(0, 0)` and `(0, 1)`, positive arc flow `f`, and two accessible stalls
(`stallCount = 2`). -/
theorem twoWay_nonvacuous :
    ∃ (L : GridLot 2 5) (vars : LayoutAssignment 2 5) (f : FlowAssignment 2 5),
      L.TwoWayAdmissible ∧ L.TwoWayMIPFeasible vars f L.defaultBigM ∧
        L.TwoWayBranchCutFeasible vars ∧ L.stallCount vars = 2 := by
  obtain ⟨hL, hbc, _, _, _, _, _, _, hstall⟩ := lot2x5_core
  obtain ⟨f, hmip⟩ := (GridLot.twoWayBranchCutFeasible_iff_exists_flow
    ((GridLot.twoWayAdmissible_def lot2x5).mp hL).2.2.2.1 le_rfl).mpr hbc
  exact ⟨lot2x5, lot2x5Vars, f, hL, hmip, hbc, hstall⟩

/-- Non-degenerate non-vacuity witness for Section 2.4 total unimodularity and Hoffman–Kruskal
integer-hull exactness (`twoWayFlowMatrix_isTotallyUnimodular`,
`extremePoints_twoWayFlowPolyhedron_subset_intPoints`, `integerHull_twoWayFlowPolyhedron_eq`)
together with Section 4.1 strengthened vertex cut `(31)` (`StrongVertexCut`) on a `2 × 5` lot
with nonempty `gridArcs`, nonempty `twoWayFlowPolyhedron`, and `stallCount = 2`. -/
theorem twoWayIntegrality_nonvacuous :
    ∃ (L : GridLot 2 5) (vars : LayoutAssignment 2 5) (f : FlowAssignment 2 5) (M : ℤ),
      0 ≤ M ∧ L.TwoWayAdmissible ∧ L.gridArcs.Nonempty ∧
        L.TwoWayMIPFeasible vars f (M : ℝ) ∧
        L.twoWayFlowMatrix.IsTotallyUnimodular ∧
        L.arcVecOfFlow f ∈ L.twoWayFlowPolyhedron vars M ∧
        L.arcVecOfFlow f ∈ intPoints L.gridArcs ∧
        Set.extremePoints ℝ (L.twoWayFlowPolyhedron vars M) ⊆ intPoints L.gridArcs ∧
        integerHull (L.twoWayFlowPolyhedron vars M) = L.twoWayFlowPolyhedron vars M ∧
        L.IsTwoWayVertexSep {(0, 1)} ∧
        (0, 3) ∈ L.twoWayPartitionComp {(0, 1)} ∧
        (0, 3) ∈ L.invDriveCut (0, 3) (L.twoWayPartitionComp {(0, 1)}) ∧
        L.StrongVertexCut vars {(0, 1)} (0, 3) (0, 3) ∧
        L.stallCount vars = 2 := by
  obtain ⟨hL, hbc, harcs, hM3, hsep, h03_comp, h03_inv, hstrong, hstall⟩ := lot2x5_core
  rcases (GridLot.twoWayBranchCutFeasible_def lot2x5 lot2x5Vars).mp hbc with
    ⟨hsp, hacc, hfix, hb, hvcut⟩
  have hentD := ((GridLot.twoWayAdmissible_def lot2x5).mp hL).2.2.2.1
  obtain ⟨f, hf_int, hflow⟩ := GridLot.exists_integral_twoWayConnectivity_of_entranceConnected
    hentD hb hfix ((GridLot.twoWayVertexCut_iff_entranceConnected hentD hb hfix).mp hvcut)
    (by rw [hM3])
  exact ⟨lot2x5, lot2x5Vars, f, 3, by decide, hL, harcs,
    (GridLot.twoWayMIPFeasible_def lot2x5 lot2x5Vars f ((3 : ℤ) : ℝ)).mpr
      ⟨hsp, hacc, hflow, hfix, hb⟩,
    lot2x5.twoWayFlowMatrix_isTotallyUnimodular,
    (GridLot.twoWayConnectivity_iff_mem_twoWayFlowPolyhedron hentD hb (by decide)).mp hflow,
    arcVecOfFlow_mem_intPoints lot2x5 hf_int,
    lot2x5.extremePoints_twoWayFlowPolyhedron_subset_intPoints 3,
    lot2x5.integerHull_twoWayFlowPolyhedron_eq 3, hsep, h03_comp, h03_inv, hstrong, hstall⟩

private def lot3x3 : GridLot 3 3 where
  parkWidth := 1; parkLength := 2; driveWidth := 1
  blocked := ∅; existingDrive := ∅; entrance := (0, 0); exit := (2, 0)

private def lot3x3S0 : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 1), (2, 1)}
private def lot3x3V : Fin 3 → Fin 3 × Fin 3 := ![(0, 0), (1, 0), (2, 0)]
private def lot3x3Vars : LayoutAssignment 3 3 :=
  layoutOfFinsets lot3x3S0 ∅ (Finset.univ.image lot3x3V)

private lemma lot3x3_core :
    lot3x3.OneWayAdmissible ∧ lot3x3.gridArcs.Nonempty ∧
      3 ≤ (lot3x3.activeDriveSet lot3x3Vars).card ∧ chainFlowF lot3x3V ≠ chainFlowG lot3x3V ∧
      lot3x3.defaultBigM = ((8 : ℤ) : ℝ) ∧
      lot3x3.OneWayMIPFeasible lot3x3Vars (chainFlowF lot3x3V) (chainFlowG lot3x3V)
        (dirOfArcs (chainArcs lot3x3V)) ((8 : ℤ) : ℝ) ∧
      lot3x3.OneWayBranchCutFeasible lot3x3Vars (dirOfArcs (chainArcs lot3x3V)) ∧
      (∀ e, ∃ k : ℤ, (chainFlowF lot3x3V).flow e = k) ∧
      (∀ e, ∃ k : ℤ, (chainFlowG lot3x3V).flow e = k) ∧
      lot3x3.stallCount lot3x3Vars = 3 := by
  have hvd : lot3x3.validDrive = Finset.univ := Finset.eq_univ_iff_forall.mpr fun ⟨r, c⟩ ↦
    mem_validDrive_rect rfl (by dsimp [lot3x3]; omega) (by dsimp [lot3x3]; omega)
  have hM8 : lot3x3.defaultBigM = ((8 : ℤ) : ℝ) := by
    rw [GridLot.defaultBigM_def, hvd, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    norm_num
  obtain ⟨hSyD, _, hL, hb, hsp, hfix, hconn, hf_int, hg_int, hfg, harcs, hact, hstall⟩ :=
    oneWayChain_core lot3x3 (n := 2) (by decide) lot3x3S0 lot3x3V 1 rfl rfl rfl (by decide)
      (by decide) (by decide) rfl rfl (by decide) (fun k ↦ by fin_cases k <;> decide)
      (by decide) (by decide) (fun k ↦ by fin_cases k <;> decide)
      (fun i ↦ by fin_cases i <;> decide) (M := ((8 : ℤ) : ℝ)) (by norm_num)
  have hacc : lot3x3.Accessible lot3x3Vars := accessible0_sameRow lot3x3 lot3x3S0
    (Finset.univ.image lot3x3V) 1 0 (by decide) (by decide) rfl fun ⟨i, _⟩ _ ↦ by
      have hm : (i, (0 : Fin 3)) ∈ Finset.univ.image lot3x3V := by
        fin_cases i <;> [exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩;
          exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩;
          exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩]
      exact ⟨hm, hSyD hm⟩
  have hL' := (GridLot.oneWayAdmissible_def lot3x3).mp hL
  have hmip : lot3x3.OneWayMIPFeasible lot3x3Vars (chainFlowF lot3x3V) (chainFlowG lot3x3V)
      (dirOfArcs (chainArcs lot3x3V)) ((8 : ℤ) : ℝ) :=
    (GridLot.oneWayMIPFeasible_def lot3x3 lot3x3Vars _ _ _ ((8 : ℤ) : ℝ)).mpr
      ⟨hsp, hacc, hconn, hfix, hb⟩
  have hstall3 : lot3x3.stallCount lot3x3Vars = 3 := by
    have hc3 : lot3x3S0.card = 3 := by decide
    change lot3x3.stallCount (layoutOfFinsets lot3x3S0 ∅ (Finset.univ.image lot3x3V)) = 3
    rw [hstall, hc3]; norm_num
  have hact3 : 3 ≤ (lot3x3.activeDriveSet lot3x3Vars).card := by
    change 3 ≤ (lot3x3.activeDriveSet (layoutOfFinsets lot3x3S0 ∅ (Finset.univ.image lot3x3V))).card
    omega
  exact ⟨hL, harcs, hact3, hfg (by decide), hM8, hmip,
    GridLot.oneWayMIPFeasible_implies_branchCutFeasible hL'.2.2.2.2.1 hL'.2.2.2.2.2.1 hmip,
    hf_int, hg_int, hstall3⟩

/-- Non-degenerate non-vacuity witness for one-way MIP `(1), (3)–(7), (12)–(17), (20), (22)–(28)`,
one-way branch-and-cut `(34)–(35)`, and dead-end valid inequalities `(40)–(43)`: a `3 × 3` lot
(`ω = 1`, `ℓ = 2`, `δ = 1`) with 3 active driving cells `(2, 0) → (1, 0) → (0, 0)`, strictly
distinct flows `f ≠ g`, interior driving vertex `(1, 0)`, and three accessible stalls
(`stallCount = 3`). -/
theorem oneWay_nonvacuous :
    ∃ (L : GridLot 3 3) (vars : LayoutAssignment 3 3)
      (f g : FlowAssignment 3 3) (z : DirectionAssignment 3 3),
      L.OneWayAdmissible ∧ 3 ≤ (L.activeDriveSet vars).card ∧ f ≠ g ∧
        L.OneWayMIPFeasible vars f g z L.defaultBigM ∧
        L.OneWayBranchCutFeasible vars z ∧
        L.OneWayDeadEndZero vars ∧ L.OneWayAtLeastTwoNeighbors vars ∧
        L.OneWayOutflowCount vars z ∧ L.OneWayInflowCount vars z ∧
        L.stallCount vars = 3 := by
  obtain ⟨hL, _, hact3, hfg, hM8, hmip, hbc, _, _, hstall⟩ := lot3x3_core
  have hL' := (GridLot.oneWayAdmissible_def lot3x3).mp hL
  have hvi := GridLot.oneWay_validInequalities_of_branchCut hL'.2.2.2.2.1 hL'.2.2.2.2.2.1 hbc.toLit
  exact ⟨lot3x3, lot3x3Vars, chainFlowF lot3x3V, chainFlowG lot3x3V,
    dirOfArcs (chainArcs lot3x3V), hL, hact3, hfg, hM8 ▸ hmip, hbc, hvi.1, hvi.2.1, hvi.2.2.1,
    hvi.2.2.2, hstall⟩

/-- Non-degenerate non-vacuity witness for Section 3.2 total unimodularity, Hoffman–Kruskal
integer-hull exactness (`oneWayExitMatrix_isTotallyUnimodular`,
`integerHull_oneWayFlowDirPolyhedron_eq`, `integerHull_oneWayExitDirPolyhedron_eq`), Hoffman cut
conditions (`oneWayConnectivity_exists_iff_forall_cut`), Section 4.2.1 one-way bidirectional hops,
and Section 4.2.2 strengthened edge cuts `(44)–(45)` on a `3 × 3` lot with `stallCount = 3`. -/
theorem oneWayIntegrality_nonvacuous :
    ∃ (L : GridLot 3 3) (vars : LayoutAssignment 3 3)
      (f g : FlowAssignment 3 3) (z : DirectionAssignment 3 3) (M : ℤ),
      1 ≤ M ∧ L.OneWayAdmissible ∧ L.gridArcs.Nonempty ∧
        3 ≤ (L.activeDriveSet vars).card ∧ f ≠ g ∧
        L.OneWayMIPFeasible vars f g z (M : ℝ) ∧
        L.twoWayFlowMatrix.IsTotallyUnimodular ∧
        L.oneWayExitMatrix.IsTotallyUnimodular ∧
        L.arcVecOfFlow f ∈ L.oneWayFlowDirPolyhedron vars z M ∧
        L.arcVecOfFlow f ∈ intPoints L.gridArcs ∧
        L.arcVecOfFlow g ∈ L.oneWayExitDirPolyhedron vars z M ∧
        L.arcVecOfFlow g ∈ intPoints L.gridArcs ∧
        Set.extremePoints ℝ (L.oneWayFlowDirPolyhedron vars z M) ⊆ intPoints L.gridArcs ∧
        integerHull (L.oneWayFlowDirPolyhedron vars z M) = L.oneWayFlowDirPolyhedron vars z M ∧
        Set.extremePoints ℝ (L.oneWayExitDirPolyhedron vars z M) ⊆ intPoints L.gridArcs ∧
        integerHull (L.oneWayExitDirPolyhedron vars z M) = L.oneWayExitDirPolyhedron vars z M ∧
        (∀ v ∈ L.driveAdjSet L.entrance, z.dir (L.entrance, v) = 0) ∧
        (∀ u ∈ L.driveInAdjSet L.exit, z.dir (u, L.exit) = 0) ∧
        (∀ S : Finset (Fin 3 × Fin 3),
          (∑ u ∈ S, L.oneWayFlowSupply vars u) +
              TauCeti.arrowSum (L.oneWayDirLoAssign z) S Sᶜ ≤
            TauCeti.arrowSum (L.oneWayFlowHiAssign z (M : ℝ)) Sᶜ S) ∧
        (∀ S : Finset (Fin 3 × Fin 3),
          (∑ u ∈ S, L.oneWayExitSupply vars u) +
              TauCeti.arrowSum (L.oneWayDirLoAssign z) S Sᶜ ≤
            TauCeti.arrowSum (L.oneWayExitHiAssign z (M : ℝ)) Sᶜ S) ∧
        L.ForwardHopInequality vars ∧ L.ReverseHopInequality vars ∧
        L.IsOneWayPartition L.entrance {(0, 0)} ∧
        (2, 0) ∈ L.invDriveCut (2, 0) (L.validDrive \ {(0, 0)}) ∧
        L.StrongOneWayEntranceEdgeCut vars z {(0, 0)} (2, 0) (2, 0) ∧
        L.IsOneWayPartition L.exit {(2, 0)} ∧
        (0, 0) ∈ L.invDriveCut (0, 0) (L.validDrive \ {(2, 0)}) ∧
        L.StrongOneWayExitEdgeCut vars z {(2, 0)} (0, 0) (0, 0) ∧
        L.stallCount vars = 3 := by
  obtain ⟨hL, harcs, hact3, hfg, _, hmip, hbc, hf_int, hg_int, hstall⟩ := lot3x3_core
  have hL' := (GridLot.oneWayAdmissible_def lot3x3).mp hL
  have hentD := hL'.2.2.2.2.1; have hexitD := hL'.2.2.2.2.2.1
  rcases (GridLot.oneWayMIPFeasible_def lot3x3 lot3x3Vars _ _ _ ((8 : ℤ) : ℝ)).mp hmip with
    ⟨hsp, hacc, hconn, hfix, hb⟩
  rcases (GridLot.oneWayConnectivity_def lot3x3 lot3x3Vars _ _ _ ((8 : ℤ) : ℝ)).mp hconn with
    ⟨hf1, hf2, hf3, hg1, hg2, hg3, hfz, hgz, hzt, hzh, hanti, hbz⟩
  have hhoff := (GridLot.oneWayConnectivity_exists_iff_forall_cut hentD hexitD
    hb hfix hzt hzh hanti hbz (by norm_num)).mp ⟨_, _, hconn⟩
  rcases (GridLot.oneWayBranchCutFeasibleLit_def lot3x3 lot3x3Vars _).mp hbc.toLit with
    ⟨-, -, -, -, -, -, -, -, hcut_ent, hcut_exit⟩
  have hW_ent := singleton_isOneWayPartition lot3x3 hentD
  have hW_exit := singleton_isOneWayPartition lot3x3 hexitD
  have hm_ent : ((2, 0) : Fin 3 × Fin 3) ∈
      lot3x3.invDriveCut (2, 0) (lot3x3.validDrive \ {(0, 0)}) :=
    mem_invDriveCut_self lot3x3 (2, 0) hexitD (GridLot.mem_driveCells.mpr (by decide))
      (Finset.mem_sdiff.mpr ⟨hexitD, by decide⟩)
  have hm_exit : ((0, 0) : Fin 3 × Fin 3) ∈
      lot3x3.invDriveCut (0, 0) (lot3x3.validDrive \ {(2, 0)}) :=
    mem_invDriveCut_self lot3x3 (0, 0) hentD (GridLot.mem_driveCells.mpr (by decide))
      (Finset.mem_sdiff.mpr ⟨hentD, by decide⟩)
  have hsp2 := ((GridLot.singlePurpose_def lot3x3 lot3x3Vars).mp hsp).2
  exact ⟨lot3x3, lot3x3Vars, chainFlowF lot3x3V, chainFlowG lot3x3V, dirOfArcs (chainArcs lot3x3V),
    8, by decide, hL, harcs, hact3, hfg, hmip,
    lot3x3.twoWayFlowMatrix_isTotallyUnimodular, lot3x3.oneWayExitMatrix_isTotallyUnimodular,
    (GridLot.oneWayFlowDir_iff_mem_polyhedron hentD hb hbz).mp ⟨hf1, hf2, hf3, hfz⟩,
    arcVecOfFlow_mem_intPoints lot3x3 hf_int,
    (GridLot.oneWayExitDir_iff_mem_polyhedron hexitD hb hbz).mp ⟨hg1, hg2, hg3, hgz⟩,
    arcVecOfFlow_mem_intPoints lot3x3 hg_int,
    lot3x3.extremePoints_oneWayFlowDirPolyhedron_subset_intPoints _ _ 8,
    lot3x3.integerHull_oneWayFlowDirPolyhedron_eq _ _ 8,
    lot3x3.extremePoints_oneWayExitDirPolyhedron_subset_intPoints _ _ 8,
    lot3x3.integerHull_oneWayExitDirPolyhedron_eq _ _ 8,
    hhoff.1, hhoff.2.1, hhoff.2.2.1, hhoff.2.2.2,
    GridLot.oneWay_forwardHop_valid hL hbc.toLit, GridLot.oneWay_reverseHop_valid hL hbc.toLit,
    hW_ent, hm_ent, GridLot.strongOneWayEntranceEdgeCut_valid hsp2 hacc hb hbz hcut_ent hW_ent
      (by simp [lot3x3]) hm_ent,
    hW_exit, hm_exit, GridLot.strongOneWayExitEdgeCut_valid hsp2 hacc hb hbz hcut_exit hW_exit
      (by simp [lot3x3]) hm_exit, hstall⟩

/-- Joint non-vacuity witness on a `5 × 5` lot with nonempty blocked cells `B = {(4, 0)}` and
nonempty existing driveways `Q = {(0, 0)}`, simultaneously satisfying `TwoWayAdmissible`,
`OneWayAdmissible`, `TwoWayMIPFeasible`, and `OneWayMIPFeasible` with `stallCount = 2`. -/
theorem admissible_nonemptyBlockedAndExistingDrive_nonvacuous :
    ∃ (L : GridLot 5 5) (vars : LayoutAssignment 5 5)
      (f_tw f_ow g_ow : FlowAssignment 5 5) (z : DirectionAssignment 5 5),
      L.blocked.Nonempty ∧ L.existingDrive.Nonempty ∧
        L.TwoWayAdmissible ∧ L.OneWayAdmissible ∧
        L.TwoWayMIPFeasible vars f_tw L.defaultBigM ∧
        L.OneWayMIPFeasible vars f_ow g_ow z L.defaultBigM ∧
        L.stallCount vars = 2 := by
  let L : GridLot 5 5 :=
    { parkWidth := 1, parkLength := 2, driveWidth := 2
      blocked := {(4, 0)}, existingDrive := {(0, 0)}, entrance := (0, 0), exit := (2, 0) }
  let S0 : Finset (Fin 5 × Fin 5) := {(0, 2), (1, 2)}
  let v : Fin 3 → Fin 5 × Fin 5 := ![(0, 0), (1, 0), (2, 0)]
  let Sy : Finset (Fin 5 × Fin 5) := Finset.univ.image v
  let vars := layoutOfFinsets S0 ∅ Sy
  let f_ow := chainFlowF v; let g_ow := chainFlowG v; let z := dirOfArcs (chainArcs v)
  have hv_inj : Function.Injective v := by decide
  have hvD : ∀ k : Fin 3, v k ∈ L.validDrive := fun k ↦ by
    rw [GridLot.mem_validDrive, fitsRect_def, Finset.disjoint_singleton_right,
      GridLot.mem_driveCells]; fin_cases k <;> decide
  have hSyD : Sy ⊆ L.validDrive := fun _ hu ↦
    let ⟨k, _, hk⟩ := Finset.mem_image.mp hu; hk ▸ hvD k
  have hS0D : S0 ⊆ L.validPark0 := fun u hu ↦ by
    rw [GridLot.mem_validPark0, fitsRect_def, Finset.disjoint_singleton_right,
      GridLot.mem_park0Cells]; rcases Finset.mem_insert.mp hu with rfl | hu'
    · decide
    · rw [Finset.mem_singleton.mp hu']; decide
  have hL_tw : L.TwoWayAdmissible := (GridLot.twoWayAdmissible_def L).mpr
    ⟨by decide, by decide, by decide, hvD 0, Finset.singleton_subset_iff.mpr (hvD 0)⟩
  have hb := binaryLayout_of_finsets L S0 ∅ Sy
  have hsp := singlePurpose0_of_colGap L S0 Sy 2 rfl (forall_mem_pair rfl rfl) fun d hd ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hd; fin_cases k <;> decide
  have hacc := accessible0_const L S0 Sy (0, 0) (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
    (hvD 0) (forall_mem_pair (by decide) (by decide))
  have hfix_tw : L.FixedTwoWayDrive vars := (GridLot.fixedTwoWayDrive_def L vars).mpr fun a ha ↦ by
    rcases Finset.mem_union.mp ha with ha' | ha' <;> rw [Finset.mem_singleton.mp ha'] <;>
      exact layoutOfFinsets_y_eq_one (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
  have hfix_ow : L.FixedOneWayDrive vars := (GridLot.fixedOneWayDrive_def L vars).mpr fun a ha ↦ by
    simp only [L, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact layoutOfFinsets_y_eq_one (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
    · exact layoutOfFinsets_y_eq_one (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
    · exact layoutOfFinsets_y_eq_one (Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩)
  have hadj : ∀ i : Fin 2, L.driveDigraph.Adj (v i.succ) (v i.castSucc) := fun i ↦
    (adj_iff_adjCoords L _ _).mpr ⟨hvD i.succ, hvD i.castSucc, by fin_cases i <;> decide⟩
  have hcard3 : Sy.card = 3 := (Finset.card_image_of_injective _ hv_inj).trans (by decide)
  have hM2 : (2 : ℝ) ≤ L.defaultBigM := le_defaultBigM_of_card hSyD (m := 2) (by omega)
  have hconn_ow := (chain_oneWayConnectivity L (n := 2) (by omega) v hv_inj hvD rfl rfl hadj
    hM2 S0 ∅).1
  have hstall : L.stallCount vars = 2 := by
    rw [stallCount_of_finsets0 L S0 Sy hS0D]; have hc2 : S0.card = 2 := by decide
    rw [hc2]; norm_num
  exact ⟨L, vars, f_ow, f_ow, g_ow, z, ⟨(4, 0), Finset.mem_singleton_self _⟩,
    ⟨(0, 0), Finset.mem_singleton_self _⟩, hL_tw,
    GridLot.OneWayAdmissible.of_twoWay hL_tw (by decide) (hvD 2),
    (GridLot.twoWayMIPFeasible_def L vars f_ow L.defaultBigM).mpr ⟨hsp, hacc,
      (GridLot.oneWayConnectivity_implies_flowTailHead (by linarith) hconn_ow).1, hfix_tw, hb⟩,
    (GridLot.oneWayMIPFeasible_def L vars f_ow g_ow z L.defaultBigM).mpr
      ⟨hsp, hacc, hconn_ow, hfix_ow, hb⟩, hstall⟩

/-! ### 2. Qualitative separations, cut separation, and direct arc removal -/

private def lot2x7 : GridLot 2 7 where
  parkWidth := 1; parkLength := 2; driveWidth := 2
  blocked := ∅; existingDrive := ∅; entrance := (0, 0); exit := (0, 0)

private def lot2x7S0 : Finset (Fin 2 × Fin 7) := {(0, 5), (1, 5)}
private def lot2x7Sy : Finset (Fin 2 × Fin 7) := {(0, 0), (0, 3)}
private def lot2x7Vars : LayoutAssignment 2 7 := layoutOfFinsets lot2x7S0 ∅ lot2x7Sy

private lemma lot2x7_core :
    lot2x7Sy ⊆ lot2x7.validDrive ∧ lot2x7.TwoWayAdmissible ∧ lot2x7.SinglePurpose lot2x7Vars ∧
      lot2x7.Accessible lot2x7Vars ∧ lot2x7.FixedTwoWayDrive lot2x7Vars ∧
      lot2x7.BinaryLayout lot2x7Vars ∧ ¬ lot2x7.TwoWayVertexCut lot2x7Vars ∧
      lot2x7.stallCount lot2x7Vars = 2 := by
  obtain ⟨hSyD, _, hL, hb, hsp, hacc, hfix, hstall⟩ := twoWayColGapConst_core lot2x7 lot2x7S0
    lot2x7Sy 5 (0, 3) rfl rfl rfl (by decide) (by decide) (by simp [lot2x7, lot2x7Sy])
    (by simp [lot2x7Sy]) (by dsimp [lot2x7]; decide) (by dsimp [lot2x7]; decide)
    (by decide) (by dsimp [lot2x7]; decide) (by dsimp [lot2x7]; decide)
  have hnot : ¬ lot2x7.TwoWayVertexCut lot2x7Vars := fun hcut ↦ by
    have hconn := (GridLot.twoWayVertexCut_iff_entranceConnected
      (hSyD (by simp [lot2x7, lot2x7Sy])) hb hfix).mp hcut
    have hp := (GridLot.entranceConnected_def lot2x7 lot2x7Vars).mp hconn (0, 3)
      (GridLot.mem_activeDriveSet.mpr ⟨hSyD (by simp [lot2x7Sy]),
        layoutOfFinsets_y_eq_one (by simp [lot2x7Sy])⟩)
    rcases ReflTransGen.cases_head hp with heq | ⟨b, h, _⟩
    · exact absurd heq (by decide : ((0, 3) : Fin 2 × Fin 7) ≠ (0, 0))
    · obtain ⟨_, hb_act, hdig⟩ := GridLot.activeDriveDigraph_adj.mp h
      obtain ⟨_, _, hpadj⟩ := (adj_iff_adjCoords lot2x7 _ _).mp hdig
      rcases Finset.mem_insert.mp (mem_Sy_of_active hb_act) with rfl | hb'
      · simp at hpadj
      · obtain rfl := Finset.mem_singleton.mp hb'; simp at hpadj
  have hstall2 : lot2x7.stallCount lot2x7Vars = 2 := by
    have hc2 : lot2x7S0.card = 2 := by decide
    change lot2x7.stallCount (layoutOfFinsets lot2x7S0 ∅ lot2x7Sy) = 2
    rw [hstall, hc2]; norm_num
  exact ⟨hSyD, hL, hsp, hacc, hfix, hb, hnot, hstall2⟩

/-- Section 2.3 (`fig:parkdriveconstraints_c`): accessibility `(4)–(5)` together with
single-purpose `(1), (3)` and `(11)–(14)` does not imply two-way driveway connectivity `(29)`. -/
theorem exists_accessible_singlePurpose_not_twoWayVertexCut :
    ∃ (L : GridLot 2 7) (vars : LayoutAssignment 2 7),
      L.TwoWayAdmissible ∧ L.SinglePurpose vars ∧ L.Accessible vars ∧
        L.FixedTwoWayDrive vars ∧ L.BinaryLayout vars ∧ ¬ L.TwoWayVertexCut vars := by
  obtain ⟨_, hL, hsp, hacc, hfix, hb, hnot, _⟩ := lot2x7_core
  exact ⟨lot2x7, lot2x7Vars, hL, hsp, hacc, hfix, hb, hnot⟩

/-- Non-degenerate witness for Section 4.1.2 Menger minimum-cardinality vertex separator `(33)`
(`exists_minSeparator_separationCut`): on a `2 × 7` admissible lot with `stallCount = 2` and
disconnected active component `C = {(0, 3)}`, contraction yields `k ≥ 1` disjoint paths, a
nonempty separator `V` with `#V = k`, strict violation of `StrongVertexCut` on `vars`, and
universal validity of `(33)` for every feasible `vars'`. -/
theorem twoWayMengerSeparator_nonvacuous :
    ∃ (L : GridLot 2 7) (vars : LayoutAssignment 2 7) (C : Finset (Fin 2 × Fin 7))
      (k : ℕ) (P : Fin k → ArrowWalk (L.ContractedTwoWayHom vars C)
        (Sum.inr false) (Sum.inr true)) (V : Finset (Fin 2 × Fin 7)),
      L.TwoWayAdmissible ∧ L.SinglePurpose vars ∧ L.Accessible vars ∧
        L.FixedTwoWayDrive vars ∧ L.BinaryLayout vars ∧
        L.IsDisconnectedActiveComponent vars C ∧ 1 ≤ k ∧
        Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
        (Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) ∧
        V ⊆ L.validDrive \ L.activeDriveSet vars ∧ #V = k ∧
        L.IsTwoWayVertexSep V ∧ C ⊆ L.twoWayPartitionComp V ∧
        (∀ i ∈ C, ¬ L.StrongVertexCut vars V i i) ∧
        (∀ vars' : LayoutAssignment 2 7,
          L.SinglePurposeDisagg vars' → L.Accessible vars' → L.BinaryLayout vars' →
            L.TwoWayVertexCut vars' → ∀ i ∈ C, L.StrongVertexCut vars' V i i) ∧
        L.stallCount vars = 2 := by
  let C : Finset (Fin 2 × Fin 7) := {(0, 3)}
  obtain ⟨hSyD, hL, hsp, hacc, hfix, hb, _, hstall⟩ := lot2x7_core
  have hentD : lot2x7.entrance ∈ lot2x7.validDrive := hSyD (by simp [lot2x7, lot2x7Sy])
  have hC : lot2x7.IsDisconnectedActiveComponent lot2x7Vars C := by
    refine (GridLot.isDisconnectedActiveComponent_def lot2x7 lot2x7Vars C).mpr
      ⟨Finset.singleton_subset_iff.mpr (GridLot.mem_activeDriveSet.mpr
        ⟨hSyD (by simp [lot2x7Sy]), layoutOfFinsets_y_eq_one (by simp [lot2x7Sy])⟩),
        ⟨(0, 3), Finset.mem_singleton_self _⟩, by decide, fun a ha b _ hdig ↦ ?_⟩
    rw [Finset.mem_singleton.mp ha] at hdig
    rcases Finset.mem_insert.mp (mem_Sy_of_active (GridLot.activeDriveDigraph_adj.mp hdig).2.1)
      with rfl | hb'
    · have := (adj_iff_adjCoords lot2x7 _ _).mp (GridLot.activeDriveDigraph_adj.mp hdig).2.2
      simp at this
    · exact hb'
  obtain ⟨k, P, V, hP_inj, hP_path, hP_disj, hV_sub, hV_card, hV_sep, hC_sub, hviol, hvalid⟩ :=
    GridLot.exists_minSeparator_separationCut (by decide) hentD hb hfix hC
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hV_empty : V = ∅ := Finset.card_eq_zero.mp (by omega)
    have h01D : ((0, 1) : Fin 2 × Fin 7) ∈ lot2x7.validDrive :=
      mem_validDrive_rect rfl (by decide) (by decide)
    have h02D : ((0, 2) : Fin 2 × Fin 7) ∈ lot2x7.validDrive :=
      mem_validDrive_rect rfl (by decide) (by decide)
    have step : ∀ a b, a ∈ lot2x7.validDrive → b ∈ lot2x7.validDrive →
        (a.1 = b.1 ∧ ((a.2 : ℕ) + 1 = b.2 ∨ (b.2 : ℕ) + 1 = a.2)) →
        a ∉ (∅ : Finset (Fin 2 × Fin 7)) ∧ b ∉ (∅ : Finset (Fin 2 × Fin 7)) ∧
          lot2x7.driveDigraph.Adj a b := fun a b ha hb' hc ↦
      ⟨Finset.notMem_empty _, Finset.notMem_empty _,
        (adj_iff_adjCoords lot2x7 _ _).mpr ⟨ha, hb', Or.inl hc⟩⟩
    have hreach : lot2x7.ReachableAvoidingEntrance ∅ (0, 3) :=
      (GridLot.reachableAvoidingEntrance_def lot2x7 ∅ (0, 3)).mpr ⟨Finset.notMem_empty _,
        ReflTransGen.tail (ReflTransGen.tail
          (ReflTransGen.single (step lot2x7.entrance (0, 1) hentD h01D ⟨rfl, Or.inl rfl⟩))
          (step (0, 1) (0, 2) h01D h02D ⟨rfl, Or.inl rfl⟩))
          (step (0, 2) (0, 3) h02D (hSyD (by simp [lot2x7Sy])) ⟨rfl, Or.inl rfl⟩)⟩
    have hcomp := hC_sub (Finset.mem_singleton_self _)
    rw [hV_empty] at hcomp
    exact (GridLot.mem_twoWayPartitionComp.mp hcomp).2.1
      (GridLot.mem_twoWayPartitionSide.mpr ⟨hSyD (by simp [lot2x7Sy]), hreach⟩)
  exact ⟨lot2x7, lot2x7Vars, C, k, P, V, hL, hsp, hacc, hfix, hb, hC, hk1, hP_inj, hP_path,
    hP_disj, hV_sub, hV_card, hV_sep, hC_sub, hviol, hvalid, hstall⟩

private def lot2x6 : GridLot 2 6 where
  parkWidth := 1; parkLength := 2; driveWidth := 2
  blocked := ∅; existingDrive := ∅; entrance := (0, 0); exit := (0, 2)

private def lot2x6S0 : Finset (Fin 2 × Fin 6) := {(0, 4)}
private def lot2x6Sy : Finset (Fin 2 × Fin 6) := {(0, 0), (0, 1), (0, 2)}
private def lot2x6A : Finset ((Fin 2 × Fin 6) × (Fin 2 × Fin 6)) :=
  {((0, 0), (0, 1)), ((0, 2), (0, 1))}
private def lot2x6Vars : LayoutAssignment 2 6 := layoutOfFinsets lot2x6S0 ∅ lot2x6Sy
private def lot2x6Z : DirectionAssignment 2 6 := dirOfArcs lot2x6A

private lemma lot2x6_core :
    lot2x6Sy ⊆ lot2x6.validDrive ∧ lot2x6.TwoWayAdmissible ∧ lot2x6.OneWayAdmissible ∧
      lot2x6.SinglePurpose lot2x6Vars ∧ lot2x6.Accessible lot2x6Vars ∧
      lot2x6.FixedOneWayDrive lot2x6Vars ∧ lot2x6.BinaryLayout lot2x6Vars ∧
      lot2x6.BinaryDirection lot2x6Z ∧ lot2x6.OneWayDirectionTail lot2x6Vars lot2x6Z ∧
      lot2x6.OneWayDirectionHead lot2x6Vars lot2x6Z ∧ lot2x6.OneWayAntiParallel lot2x6Z ∧
      lot2x6.TwoWayVertexCut lot2x6Vars ∧ lot2x6.ForwardHopInequality lot2x6Vars ∧
      lot2x6.ReverseHopInequality lot2x6Vars ∧ ¬ lot2x6.OneWayDirectedConnected lot2x6Vars lot2x6Z ∧
      lot2x6.gridArcs.Nonempty ∧ lot2x6.stallCount lot2x6Vars = 1 := by
  obtain ⟨hSyD, _, hL_tw, hb, hsp, hacc, hfix_tw, hstall⟩ := twoWayColGapConst_core lot2x6 lot2x6S0
    lot2x6Sy 4 (0, 2) rfl rfl rfl (by decide) (by decide) (by simp [lot2x6, lot2x6Sy])
    (by simp [lot2x6Sy]) (by dsimp [lot2x6]; decide) (by dsimp [lot2x6]; decide)
    (by decide) (by dsimp [lot2x6]; decide) (by dsimp [lot2x6]; decide)
  have hentD : lot2x6.entrance ∈ lot2x6.validDrive := hSyD (by simp [lot2x6, lot2x6Sy])
  have hth := dirTailHeadAnti_ofArcs lot2x6 lot2x6S0 ∅ lot2x6Sy lot2x6A
    (forall_mem_pair (by simp [lot2x6Sy]) (by simp [lot2x6Sy]))
    (forall_mem_pair (by simp [lot2x6Sy]) (by simp [lot2x6Sy]))
    (forall_mem_pair (by simp [lot2x6A]) (by simp [lot2x6A]))
  have hact01 : lot2x6.driveDigraph.Adj (0, 1) (0, 0) := (adj_iff_adjCoords lot2x6 _ _).mpr
    ⟨hSyD (by simp [lot2x6Sy]), hSyD (by simp [lot2x6Sy]), Or.inl ⟨rfl, by decide⟩⟩
  have hact21 : lot2x6.driveDigraph.Adj (0, 2) (0, 1) := (adj_iff_adjCoords lot2x6 _ _).mpr
    ⟨hSyD (by simp [lot2x6Sy]), hSyD (by simp [lot2x6Sy]), Or.inl ⟨rfl, by decide⟩⟩
  have s01 := @activeDriveDigraph_adj_of_layoutOfFinsets 2 6 lot2x6 lot2x6S0 ∅ lot2x6Sy hSyD
    (0, 1) (0, 0) (by simp [lot2x6Sy]) (by simp [lot2x6Sy]) hact01
  have hent_conn : lot2x6.EntranceConnected lot2x6Vars :=
    (GridLot.entranceConnected_def lot2x6 lot2x6Vars).mpr fun u hu ↦ by
      rcases Finset.mem_insert.mp (mem_Sy_of_active hu) with rfl | hu'
      · exact ReflTransGen.refl
      · rcases Finset.mem_insert.mp hu' with rfl | hu''
        · exact ReflTransGen.single s01
        · rw [Finset.mem_singleton.mp hu'']
          exact ReflTransGen.head (@activeDriveDigraph_adj_of_layoutOfFinsets 2 6 lot2x6
            lot2x6S0 ∅ lot2x6Sy hSyD (0, 2) (0, 1) (by simp [lot2x6Sy]) (by simp [lot2x6Sy])
            hact21) (ReflTransGen.single s01)
  have hvcut := (GridLot.twoWayVertexCut_iff_entranceConnected hentD hb hfix_tw).mpr hent_conn
  have hbc_tw : lot2x6.TwoWayBranchCutFeasibleLit lot2x6Vars :=
    (GridLot.twoWayBranchCutFeasibleLit_def lot2x6 lot2x6Vars).mpr
      ⟨((GridLot.singlePurpose_def lot2x6 lot2x6Vars).mp hsp).2, hacc, hfix_tw, hb, hvcut⟩
  have hnot_dir : ¬ lot2x6.OneWayDirectedConnected lot2x6Vars lot2x6Z := fun hdir ↦ by
    have hp := ((GridLot.oneWayDirectedConnected_def lot2x6 lot2x6Vars lot2x6Z).mp hdir (0, 2)
      (GridLot.mem_activeDriveSet.mpr
        ⟨hSyD (by simp [lot2x6Sy]), layoutOfFinsets_y_eq_one (by simp [lot2x6Sy])⟩)).1
    rcases ReflTransGen.cases_head hp with heq | ⟨b, h1, hrest⟩
    · exact absurd heq (by decide : ((0, 2) : Fin 2 × Fin 6) ≠ (0, 0))
    · have hb01 : b = (0, 1) := by
        rcases Finset.mem_insert.mp (mem_A_of_zActive h1) with hm | hm
        · exact absurd (Prod.mk.injEq .. |>.mp hm).1 (by decide)
        · exact congrArg Prod.snd (Finset.mem_singleton.mp hm)
      subst hb01
      rcases ReflTransGen.cases_head hrest with heq' | ⟨_, h2, _⟩
      · exact absurd heq' (by decide : ((0, 1) : Fin 2 × Fin 6) ≠ (0, 0))
      · rcases Finset.mem_insert.mp (mem_A_of_zActive h2) with hm | hm
        · exact absurd (Prod.mk.injEq .. |>.mp hm).1 (by decide)
        · exact absurd hm (by simp)
  have hstall1 : lot2x6.stallCount lot2x6Vars = 1 := by
    have hc1 : lot2x6S0.card = 1 := by decide
    change lot2x6.stallCount (layoutOfFinsets lot2x6S0 ∅ lot2x6Sy) = 1
    rw [hstall, hc1, Nat.cast_one]
  exact ⟨hSyD, hL_tw,
    GridLot.OneWayAdmissible.of_twoWay hL_tw (by decide) (hSyD (by simp [lot2x6, lot2x6Sy])),
    hsp, hacc,
    fixedOneWayDrive_empty lot2x6 lot2x6S0 ∅ lot2x6Sy rfl
      (by simp [lot2x6, lot2x6Sy]) (by simp [lot2x6, lot2x6Sy]),
    hb, binaryDirection_ofArcs lot2x6 lot2x6A, hth.1, hth.2.1, hth.2.2, hvcut,
    GridLot.forwardHop_valid (by dsimp [lot2x6]; decide) hbc_tw,
    GridLot.reverseHop_valid (by dsimp [lot2x6]; decide) hbc_tw, hnot_dir,
    ⟨((0, 1), (0, 0)), GridLot.mem_gridArcs.mpr hact01⟩, hstall1⟩

/-- Section 4.2 (`fig:one_way_undirected`): satisfying two-way vertex cuts `(29)`, forward/reverse
hop inequalities `(32)`, `(24)–(26)`, and `(28)` does not guarantee one-way directed connectivity
(`OneWayDirectedConnected`). Here `L.exit = (0, 2)` and `L.entrance = (0, 0)` both point into
`(0, 1)`, so all two-way cuts hold (`TwoWayAdmissible` with `δ = 2, ω = 1, ℓ = 2` on `2 × 6`)
while `L.exit` has no directed `z`-path to `L.entrance`. -/
theorem exists_twoWayVertexCut_not_oneWayDirectedConnected :
    ∃ (L : GridLot 2 6) (vars : LayoutAssignment 2 6) (z : DirectionAssignment 2 6),
      L.TwoWayAdmissible ∧ L.OneWayAdmissible ∧
        L.SinglePurpose vars ∧ L.Accessible vars ∧
        L.FixedOneWayDrive vars ∧ L.BinaryLayout vars ∧ L.BinaryDirection z ∧
        L.OneWayDirectionTail vars z ∧ L.OneWayDirectionHead vars z ∧ L.OneWayAntiParallel z ∧
        L.TwoWayVertexCut vars ∧ L.ForwardHopInequality vars ∧ L.ReverseHopInequality vars ∧
        ¬ L.OneWayDirectedConnected vars z := by
  obtain ⟨_, hL_tw, hL_ow, hsp, hacc, hfix, hb, hbz, hzt, hzh, hanti, hvcut, hfwd, hrev, hnot, _,
    _⟩ := lot2x6_core
  exact ⟨lot2x6, lot2x6Vars, lot2x6Z, hL_tw, hL_ow, hsp, hacc, hfix, hb, hbz, hzt, hzh, hanti,
    hvcut, hfwd, hrev, hnot⟩

private def lot3x4 : GridLot 3 4 where
  parkWidth := 1; parkLength := 2; driveWidth := 1
  blocked := ∅; existingDrive := ∅; entrance := (0, 0); exit := (1, 0)

private def lot3x4S0 : Finset (Fin 3 × Fin 4) := {(0, 2), (1, 2), (2, 2)}
private def lot3x4V : Fin 6 → Fin 3 × Fin 4 :=
  ![(0, 0), (0, 1), (1, 1), (2, 1), (2, 0), (1, 0)]

/-- Strict relaxation of one-way branch-and-cut `(34)–(35)` over one-way flow-MIP feasibility: on a
`3 × 4` one-way admissible lot (`ω = 1, ℓ = 2, δ = 1`, entrance `(0, 0)`, exit `(1, 0)`), activating
the directed 6-cycle `(1, 0) → (2, 0) → (2, 1) → (1, 1) → (0, 1) → (0, 0) → (1, 0)` yields a
`OneWayBranchCutFeasible` layout with `stallCount = 3` that admits no flow pair `(f, g)`
satisfying `OneWayMIPFeasible` for any capacity `M` (as the cycle uses the forbidden outgoing
entrance arc `((0, 0), (1, 0))`). -/
theorem exists_oneWayBranchCutFeasible_not_oneWayMIPFeasible :
    ∃ (L : GridLot 3 4) (vars : LayoutAssignment 3 4) (z : DirectionAssignment 3 4),
      L.OneWayAdmissible ∧ L.OneWayBranchCutFeasible vars z ∧ L.stallCount vars = 3 ∧
        ∀ (f g : FlowAssignment 3 4) (M : ℝ), ¬ L.OneWayMIPFeasible vars f g z M := by
  let Sy : Finset (Fin 3 × Fin 4) := Finset.univ.image lot3x4V
  let e01 : (Fin 3 × Fin 4) × (Fin 3 × Fin 4) := ((0, 0), (1, 0))
  let A := insert e01 (chainArcs lot3x4V)
  let vars := layoutOfFinsets lot3x4S0 ∅ Sy; let z := dirOfArcs A
  have hvD : ∀ k : Fin 6, lot3x4V k ∈ lot3x4.validDrive := fun k ↦
    mem_validDrive_rect rfl (by fin_cases k <;> decide) (by fin_cases k <;> decide)
  have hS0D : lot3x4S0 ⊆ lot3x4.validPark0 := validPark0_of_decide rfl fun a ha ↦ by
    simp only [lot3x4S0, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hentD := hvD 0; have hexitD := hvD 5
  have hL : lot3x4.OneWayAdmissible := (GridLot.oneWayAdmissible_def lot3x4).mpr
    ⟨by decide, by decide, by decide, by decide, hentD, hexitD, by simp [lot3x4]⟩
  have hb := binaryLayout_of_finsets lot3x4 lot3x4S0 ∅ Sy
  have hbz := binaryDirection_ofArcs lot3x4 A
  have hcol : ∀ a ∈ lot3x4S0, (a.2 : ℕ) = 2 := fun a ha ↦ by
    simp only [lot3x4S0, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> rfl
  have hsp := singlePurpose0_of_colGap lot3x4 lot3x4S0 Sy 2 rfl hcol fun d hd ↦
    let ⟨k, _, hk⟩ := Finset.mem_image.mp hd; by subst hk; fin_cases k <;> decide
  have hacc := accessible0_sameRow lot3x4 lot3x4S0 Sy 2 1 (by decide) hcol rfl fun ⟨i, _⟩ _ ↦ by
    fin_cases i
    · exact ⟨Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩, hvD 1⟩
    · exact ⟨Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩, hvD 2⟩
    · exact ⟨Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩, hvD 3⟩
  have hfix := fixedOneWayDrive_empty lot3x4 lot3x4S0 ∅ Sy rfl
    (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
    (Finset.mem_image.mpr ⟨5, Finset.mem_univ _, rfl⟩)
  have hA1 : ∀ e ∈ A, e.1 ∈ Sy := fun e he ↦ by
    rcases Finset.mem_insert.mp he with rfl | hc
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    · obtain ⟨i, rfl⟩ := mem_chainArcs.mp hc
      exact Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, rfl⟩
  have hA2 : ∀ e ∈ A, e.2 ∈ Sy := fun e he ↦ by
    rcases Finset.mem_insert.mp he with rfl | hc
    · exact Finset.mem_image.mpr ⟨5, Finset.mem_univ _, rfl⟩
    · obtain ⟨i, rfl⟩ := mem_chainArcs.mp hc
      exact Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, rfl⟩
  have hanti : ∀ e ∈ A, e.swap ∉ A := fun e he hsw ↦ by
    rcases Finset.mem_insert.mp he with rfl | hc <;> rcases Finset.mem_insert.mp hsw with h0 | hc'
    · exact absurd h0 (by decide)
    · obtain ⟨j, hj⟩ := mem_chainArcs.mp hc'; fin_cases j <;> exact absurd hj (by decide)
    · obtain ⟨i, rfl⟩ := mem_chainArcs.mp hc; fin_cases i <;> exact absurd h0 (by decide)
    · obtain ⟨i, rfl⟩ := mem_chainArcs.mp hc; obtain ⟨j, hj⟩ := mem_chainArcs.mp hc'
      fin_cases i <;> fin_cases j <;> exact absurd hj (by decide)
  have hth := dirTailHeadAnti_ofArcs lot3x4 lot3x4S0 ∅ Sy A hA1 hA2 hanti
  have hz_step : ∀ i : Fin 5, (lot3x4.zActiveDigraph z).Adj (lot3x4V i.succ) (lot3x4V i.castSucc) :=
    fun i ↦ zActiveDigraph_adj_of_dirOfArcs
      ((adj_iff_adjCoords lot3x4 _ _).mpr ⟨hvD i.succ, hvD i.castSucc, by fin_cases i <;> decide⟩)
      (Finset.mem_insert_of_mem (mem_chainArcs.mpr ⟨i, rfl⟩))
  have hz05 : (lot3x4.zActiveDigraph z).Adj (lot3x4V 0) (lot3x4V 5) :=
    zActiveDigraph_adj_of_dirOfArcs
    ((adj_iff_adjCoords lot3x4 _ _).mpr ⟨hentD, hexitD, Or.inr ⟨rfl, by decide⟩⟩)
    (Finset.mem_insert_self _ _)
  have hdir : lot3x4.OneWayDirectedConnected vars z :=
    (GridLot.oneWayDirectedConnected_def lot3x4 vars z).mpr fun u hu ↦ by
      have p10 := ReflTransGen.single (hz_step 0)
      have p20 := ReflTransGen.head (hz_step 1) p10
      have p30 := ReflTransGen.head (hz_step 2) p20
      have p40 := ReflTransGen.head (hz_step 3) p30
      have p50 := ReflTransGen.head (hz_step 4) p40
      have q50 := ReflTransGen.tail p50 hz05
      have q54 := ReflTransGen.tail q50 (hz_step 4)
      have q53 := ReflTransGen.tail q54 (hz_step 3)
      have q52 := ReflTransGen.tail q53 (hz_step 2)
      have q51 := ReflTransGen.tail q52 (hz_step 1)
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (mem_Sy_of_active hu)
      fin_cases k
      · exact ⟨ReflTransGen.refl, p50⟩
      · exact ⟨p10, q51⟩
      · exact ⟨p20, q52⟩
      · exact ⟨p30, q53⟩
      · exact ⟨p40, q54⟩
      · exact ⟨p50, q50⟩
  obtain ⟨hcut_ent, hcut_exit⟩ :=
    (GridLot.oneWayEdgeCuts_iff_directedConnected hentD hexitD hb hbz).mpr hdir
  have hbc : lot3x4.OneWayBranchCutFeasible vars z :=
    (GridLot.oneWayBranchCutFeasible_def lot3x4 vars z).mpr
      ⟨hsp, hacc, hth.1, hth.2.1, hth.2.2, hfix, hbz, hb, hcut_ent, hcut_exit⟩
  have hstall : lot3x4.stallCount vars = 3 := by
    rw [stallCount_of_finsets0 lot3x4 lot3x4S0 Sy hS0D]
    have hc3 : lot3x4S0.card = 3 := by decide
    rw [hc3]; norm_num
  refine ⟨lot3x4, vars, z, hL, hbc, hstall, fun f g M hmip ↦ ?_⟩
  rcases (GridLot.oneWayMIPFeasible_def lot3x4 vars f g z M).mp hmip with ⟨-, -, hconn, -, -⟩
  have hmem : (1, 0) ∈ lot3x4.driveAdjSet lot3x4.entrance := GridLot.mem_driveAdjSet.mpr
    ((adj_iff_adjCoords lot3x4 _ _).mpr ⟨hentD, hexitD, Or.inr ⟨rfl, by decide⟩⟩)
  have hz0 := (GridLot.outflow_entrance_dir_eq_zero hentD hfix hconn (1, 0) hmem).2.1
  have hz1 : z.dir (lot3x4.entrance, (1, 0)) = 1 := dirOfArcs_eq_one (Finset.mem_insert_self e01 _)
  linarith

/-- Non-degenerate witness for Section 4.2.2 minimum-weighted edge-cut separation `(44)–(45)`
(`exists_minWeightedEdgeCut_entrance`, `exists_minWeightedEdgeCut_exit`): on the `2 × 6`
disconnected one-way layout with `stallCount = 1`, both terminal difference sets are nonempty,
minimum cuts `R₁, R₂` have non-zero weight `1 ≤ arrowSum < M`, partitions `W₁, W₂` violate
`(44)–(45)` on the disconnected anchors, and `(44)–(45)` hold for all feasible layouts. -/
theorem oneWayWeightedEdgeCut_nonvacuous :
    ∃ (L : GridLot 2 6) (vars : LayoutAssignment 2 6) (z : DirectionAssignment 2 6),
      let M : ℝ := (L.gridArcs.card : ℝ)
      let A_ent := L.activeDriveSet vars \ L.activeReachToEntrance vars z
      let B_ent := L.activeReachToEntrance vars z
      let A_exit := L.activeReachFromExit vars z
      let B_exit := L.activeDriveSet vars \ L.activeReachFromExit vars z
      L.OneWayAdmissible ∧ L.SinglePurpose vars ∧ L.Accessible vars ∧
        L.FixedOneWayDrive vars ∧ L.BinaryLayout vars ∧ L.BinaryDirection z ∧
        L.OneWayDirectionHead vars z ∧ L.TwoWayVertexCut vars ∧
        A_ent.Nonempty ∧ B_ent.Nonempty ∧ A_exit.Nonempty ∧ B_exit.Nonempty ∧
        L.stallCount vars = 1 ∧
        (∃ (R₁ W₁ R₂ W₂ : Finset (Fin 2 × Fin 6)),
          A_ent ⊆ R₁ ∧ Disjoint R₁ B_ent ∧
          TerminalCut.IsMinimum
            (fun T ↦ TauCeti.arrowSum (L.oneWaySepWeight z M) T Tᶜ) A_ent B_ent R₁ ∧
          1 ≤ TauCeti.arrowSum (L.oneWaySepWeight z M) R₁ R₁ᶜ ∧
          TauCeti.arrowSum (L.oneWaySepWeight z M) R₁ R₁ᶜ < M ∧
          L.IsOneWayPartition L.entrance W₁ ∧ A_ent ⊆ L.validDrive \ W₁ ∧
          (∀ e ∈ L.gridArcs, e.1 ∈ L.validDrive \ W₁ → e.2 ∈ W₁ → z.dir e = 0) ∧
          (∀ m ∈ A_ent, ¬ L.StrongOneWayEntranceEdgeCut vars z W₁ m m) ∧
          (∀ vars' : LayoutAssignment 2 6, ∀ z' : DirectionAssignment 2 6,
            L.SinglePurposeDisagg vars' → L.Accessible vars' → L.BinaryLayout vars' →
              L.BinaryDirection z' → L.OneWayEntranceEdgeCut vars' z' →
              ∀ c ∈ Finset.univ \ L.blocked, ∀ m ∈ L.invDriveCut c (L.validDrive \ W₁),
                L.StrongOneWayEntranceEdgeCut vars' z' W₁ c m) ∧
          A_exit ⊆ R₂ ∧ Disjoint R₂ B_exit ∧
          TerminalCut.IsMinimum
            (fun T ↦ TauCeti.arrowSum (L.oneWaySepWeight z M) T Tᶜ) A_exit B_exit R₂ ∧
          1 ≤ TauCeti.arrowSum (L.oneWaySepWeight z M) R₂ R₂ᶜ ∧
          TauCeti.arrowSum (L.oneWaySepWeight z M) R₂ R₂ᶜ < M ∧
          L.IsOneWayPartition L.exit W₂ ∧ B_exit ⊆ L.validDrive \ W₂ ∧
          (∀ e ∈ L.gridArcs, e.1 ∈ W₂ → e.2 ∈ L.validDrive \ W₂ → z.dir e = 0) ∧
          (∀ m ∈ B_exit, ¬ L.StrongOneWayExitEdgeCut vars z W₂ m m) ∧
          (∀ vars' : LayoutAssignment 2 6, ∀ z' : DirectionAssignment 2 6,
            L.SinglePurposeDisagg vars' → L.Accessible vars' → L.BinaryLayout vars' →
              L.BinaryDirection z' → L.OneWayExitEdgeCut vars' z' →
              ∀ c ∈ Finset.univ \ L.blocked, ∀ m ∈ L.invDriveCut c (L.validDrive \ W₂),
                L.StrongOneWayExitEdgeCut vars' z' W₂ c m)) := by
  obtain ⟨hSyD, _, hL_ow, hsp, hacc, hfix, hb, hbz, _, hzh, _, hvcut, _, _, _, harcs,
    hstall⟩ := lot2x6_core
  have hL_ow' := (GridLot.oneWayAdmissible_def lot2x6).mp hL_ow
  have hM_ge1 : (1 : ℝ) ≤ (lot2x6.gridArcs.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr harcs
  have hwt_ge1 : ∀ {u v} (e : lot2x6.driveDigraph.AdjHom u v),
      (1 : ℝ) ≤ lot2x6.oneWaySepWeight lot2x6Z (lot2x6.gridArcs.card : ℝ) e := fun e ↦ by
    classical rw [GridLot.oneWaySepWeight_apply]; split_ifs <;> [exact hM_ge1; exact le_rfl]
  have hwt_nn : 0 ≤ lot2x6.oneWaySepWeight lot2x6Z (lot2x6.gridArcs.card : ℝ) := fun _ _ e ↦
    le_trans zero_le_one (hwt_ge1 e)
  have mkAct : ∀ u ∈ lot2x6Sy, u ∈ lot2x6.activeDriveSet lot2x6Vars := fun u hu ↦
    GridLot.mem_activeDriveSet.mpr ⟨hSyD hu, layoutOfFinsets_y_eq_one hu⟩
  have h01_act := mkAct (0, 1) (by simp [lot2x6Sy])
  have h00_act := mkAct (0, 0) (by simp [lot2x6Sy])
  have hadj10 : lot2x6.driveDigraph.Adj (0, 1) (0, 0) := (adj_iff_adjCoords lot2x6 _ _).mpr
    ⟨hSyD (by simp [lot2x6Sy]), hSyD (by simp [lot2x6Sy]), Or.inl ⟨rfl, by decide⟩⟩
  have hadj21 : lot2x6.driveDigraph.Adj (0, 2) (0, 1) := (adj_iff_adjCoords lot2x6 _ _).mpr
    ⟨hSyD (by simp [lot2x6Sy]), hSyD (by simp [lot2x6Sy]), Or.inl ⟨rfl, by decide⟩⟩
  have h01_ent : ((0, 1) : Fin 2 × Fin 6) ∈
      lot2x6.activeDriveSet lot2x6Vars \ lot2x6.activeReachToEntrance lot2x6Vars lot2x6Z := by
    refine Finset.mem_sdiff.mpr ⟨h01_act, fun hr ↦ ?_⟩
    rcases ReflTransGen.cases_head (GridLot.mem_activeReachToEntrance.mp hr).2 with heq | ⟨_, h, _⟩
    · exact absurd heq (by decide : ((0, 1) : Fin 2 × Fin 6) ≠ (0, 0))
    · rcases Finset.mem_insert.mp (mem_A_of_zActive h) with hm | hm <;>
        simp only [Finset.mem_singleton, Prod.mk.injEq] at hm <;> exact absurd hm.1 (by decide)
  have h00_ent : ((0, 0) : Fin 2 × Fin 6) ∈ lot2x6.activeReachToEntrance lot2x6Vars lot2x6Z :=
    GridLot.mem_activeReachToEntrance.mpr ⟨h00_act, ReflTransGen.refl⟩
  have h01_exit : ((0, 1) : Fin 2 × Fin 6) ∈ lot2x6.activeReachFromExit lot2x6Vars lot2x6Z :=
    GridLot.mem_activeReachFromExit.mpr ⟨h01_act, ReflTransGen.single
      (zActiveDigraph_adj_of_dirOfArcs hadj21
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
  have h00_exit : ((0, 0) : Fin 2 × Fin 6) ∈
      lot2x6.activeDriveSet lot2x6Vars \ lot2x6.activeReachFromExit lot2x6Vars lot2x6Z := by
    refine Finset.mem_sdiff.mpr ⟨h00_act, fun hr ↦ ?_⟩
    rcases ReflTransGen.cases_tail (GridLot.mem_activeReachFromExit.mp hr).2 with heq | ⟨_, _, h⟩
    · exact absurd heq.symm (by decide : ((0, 2) : Fin 2 × Fin 6) ≠ (0, 0))
    · rcases Finset.mem_insert.mp (mem_A_of_zActive h) with hm | hm <;>
        simp only [Finset.mem_singleton, Prod.mk.injEq] at hm <;> exact absurd hm.2 (by decide)
  have hM_half := GridLot.half_gridArcs_lt_gridArcs_of_nonempty harcs
  obtain ⟨R₁, W₁, hR₁A, hR₁B, hmin₁, hlt₁, hpart₁, hsub₁, hcross₁, hviol₁, hval₁⟩ :=
    GridLot.exists_minWeightedEdgeCut_entrance hL_ow'.2.2.2.2.1 hb hfix hzh hbz hM_half
  obtain ⟨R₂, W₂, hR₂A, hR₂B, hmin₂, hlt₂, hpart₂, hsub₂, hcross₂, hviol₂, hval₂⟩ :=
    GridLot.exists_minWeightedEdgeCut_exit hL_ow'.2.2.2.2.2.1 hb hfix hzh hbz hM_half
  have hge₁ := (hwt_ge1 (⟨hadj10⟩ : lot2x6.driveDigraph.AdjHom (0, 1) (0, 0))).trans
    (TauCeti.apply_le_arrowSum hwt_nn (hR₁A h01_ent)
      (Finset.mem_compl.mpr (Finset.disjoint_right.mp hR₁B h00_ent)) ⟨hadj10⟩)
  have hge₂ := (hwt_ge1 (⟨hadj10⟩ : lot2x6.driveDigraph.AdjHom (0, 1) (0, 0))).trans
    (TauCeti.apply_le_arrowSum hwt_nn (hR₂A h01_exit)
      (Finset.mem_compl.mpr (Finset.disjoint_right.mp hR₂B h00_exit)) ⟨hadj10⟩)
  exact ⟨lot2x6, lot2x6Vars, lot2x6Z, hL_ow, hsp, hacc, hfix, hb, hbz, hzh, hvcut,
    ⟨_, h01_ent⟩, ⟨_, h00_ent⟩, ⟨_, h01_exit⟩, ⟨_, h00_exit⟩, hstall,
    ⟨R₁, W₁, R₂, W₂, hR₁A, hR₁B, hmin₁, hge₁, hlt₁, hpart₁, hsub₁, hcross₁, hviol₁, hval₁,
      hR₂A, hR₂B, hmin₂, hge₂, hlt₂, hpart₂, hsub₂, hcross₂, hviol₂, hval₂⟩⟩

private def lot2x4 : GridLot 2 4 where
  parkWidth := 1; parkLength := 2; driveWidth := 1
  blocked := ∅; existingDrive := ∅; entrance := (0, 0); exit := (1, 0)

private def lot2x4S0 : Finset (Fin 2 × Fin 4) := {(0, 2), (1, 2)}
private def lot2x4V : Fin 4 → Fin 2 × Fin 4 := ![(0, 0), (0, 1), (1, 1), (1, 0)]

/-- Non-degenerate witness for Section 4.2 direct entrance–exit arc elimination
(`z_exit_entrance_eq_zero_of_three_le_card`) when `(L.exit, L.entrance)` and `(L.entrance, L.exit)`
are adjacent in `L.gridArcs`: a `2 × 4` U-turn one-way lot with `4 = |D^{act}| ≥ 3`,
`z.dir (L.exit, L.entrance) = 0`, `z.dir (L.entrance, L.exit) = 0`, and `stallCount = 2`. -/
theorem oneWayDirectArcRemoval_three_le_nonvacuous :
    ∃ (L : GridLot 2 4) (vars : LayoutAssignment 2 4)
      (f g : FlowAssignment 2 4) (z : DirectionAssignment 2 4),
      L.OneWayAdmissible ∧ 3 ≤ (L.activeDriveSet vars).card ∧
        (L.entrance, L.exit) ∈ L.gridArcs ∧ (L.exit, L.entrance) ∈ L.gridArcs ∧
        L.OneWayMIPFeasible vars f g z L.defaultBigM ∧
        z.dir (L.entrance, L.exit) = 0 ∧ z.dir (L.exit, L.entrance) = 0 ∧
        L.stallCount vars = 2 := by
  have hv_inj : Function.Injective lot2x4V := by decide
  have hSyD_pre : Finset.univ.image lot2x4V ⊆ lot2x4.validDrive := validDrive_of_decide rfl
    fun a ha ↦ by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha; fin_cases k <;> decide
  have hcard4 : (Finset.univ.image lot2x4V).card = 4 :=
    (Finset.card_image_of_injective _ hv_inj).trans (by decide)
  have hM3 : (3 : ℝ) ≤ lot2x4.defaultBigM := le_defaultBigM_of_card hSyD_pre (m := 3) (by omega)
  obtain ⟨hSyD, _, hL, hb, hsp, hfix, hconn, _, _, _, _, hact, hstall⟩ :=
    oneWayChain_core lot2x4 (n := 3) (by decide) lot2x4S0 lot2x4V 2 rfl rfl rfl (by decide)
      (by decide) (by decide) rfl rfl hv_inj (fun k ↦ by fin_cases k <;> decide) (by decide)
      (by decide) (fun k ↦ by fin_cases k <;> decide) (fun i ↦ by fin_cases i <;> decide) hM3
  have hacc := accessible0_sameRow lot2x4 lot2x4S0 (Finset.univ.image lot2x4V) 2 1 (by decide)
    (by decide) rfl fun ⟨i, _⟩ _ ↦ by
      have hm : (i, (1 : Fin 4)) ∈ Finset.univ.image lot2x4V := by
        fin_cases i
        · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
      exact ⟨hm, hSyD hm⟩
  have hL' := (GridLot.oneWayAdmissible_def lot2x4).mp hL
  have hent_exit : (lot2x4.entrance, lot2x4.exit) ∈ lot2x4.gridArcs := GridLot.mem_gridArcs.mpr
    ((adj_iff_adjCoords lot2x4 _ _).mpr ⟨hL'.2.2.2.2.1, hL'.2.2.2.2.2.1, Or.inr ⟨rfl, by decide⟩⟩)
  have hexit_ent : (lot2x4.exit, lot2x4.entrance) ∈ lot2x4.gridArcs := GridLot.mem_gridArcs.mpr
    ((adj_iff_adjCoords lot2x4 _ _).mpr ⟨hL'.2.2.2.2.2.1, hL'.2.2.2.2.1, Or.inr ⟨rfl, by decide⟩⟩)
  have hzero := GridLot.z_exit_entrance_eq_zero_of_three_le_card hL'.2.2.2.1 hL'.2.2.2.2.1
    hL'.2.2.2.2.2.1 hb hfix hconn
  have hc2 : lot2x4S0.card = 2 := by decide
  rw [hc2] at hstall
  exact ⟨lot2x4, _, _, _, _, hL, by omega, hent_exit, hexit_ent,
    (GridLot.oneWayMIPFeasible_def lot2x4 _ _ _ _).mpr ⟨hsp, hacc, hconn, hfix, hb⟩,
    hzero.1 hent_exit, hzero.2 (by omega) hexit_ent, hstall⟩

end Papers.arxiv_2506_09961
