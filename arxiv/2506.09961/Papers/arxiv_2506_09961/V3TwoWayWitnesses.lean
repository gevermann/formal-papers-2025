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
public import Papers.arxiv_2506_09961.ObstaclePlacement
public import Papers.arxiv_2506_09961.TerminalOptimization
import Papers.arxiv_2506_09961.WitnessHelpers
import Mathlib.Tactic.Linarith

/-!
# Finite Witnesses and Counterexamples for `v3` Two-Way, Dual-Cone, Remark 2, and Appendix B

Concrete finite-grid witnesses and verified counterexamples for the `v3` additions of
Thomas and Rambha (2026) (`arXiv:2506.09961v3`), proved under standard Lean axioms:

- `appendixA_literalDual_weakDuality_fails` and `appendixA_correctedDual_not_in_cone_E1E2E3`:
  `2 × 5` counterexamples to weak duality under `GridLot.TwoWayDualConeLit` and completeness of
  `E₁ ∪ E₂ ∪ E₃` against `GridLot.twoWayDualRayE4`.
- `bendersTwoWay_nonvacuous`: joint non-vacuity on `2 × 5` for `TwoWayMIPFeasible`,
  `TwoWayCCCFeasible`, `TwoWayBendersSubproblem`, `TwoWayAggregateCut`, and `twoWayDualRayE3`.
- `remark2_optimizedEntranceTwoWay_nonvacuous` and
  `remark2_optimizedEntranceExitOneWay_nonvacuous`: non-vacuity for Remark 2 terminal
  optimization on `2 × 5` (two-way) and `3 × 3` (one-way) lots.
- `appendixB_corrals_and_canopy_nonvacuous`: `3 × 5` two-way witness combining shopping-cart
  corrals (`0 < netStallCount < stallCount`) with a fractional canopy/island assignment
  (`τ = 1`, `γ = 1 / 5`) and binarization via `GridLot.exists_binary_canopy_of_continuous`.
-/

public section

namespace Papers.arxiv_2506_09961

open Finset Relation TauCeti
open Combinatorics.Grid

/-! ### 1. Two-way `2 × 5` lot, Appendix A dual-cone counterexamples, Propositions 1–3, Remark 2 -/

private def v3Lot2x5 : GridLot 2 5 where
  parkWidth := 1; parkLength := 2; driveWidth := 2
  blocked := ∅; existingDrive := ∅; entrance := (0, 0); exit := (0, 0)

private def v3Lot2x5S0 : Finset (Fin 2 × Fin 5) := {(0, 3), (1, 3)}
private def v3Lot2x5Sy : Finset (Fin 2 × Fin 5) := {(0, 0), (0, 1)}
private def v3Lot2x5Vars : LayoutAssignment 2 5 := layoutOfFinsets v3Lot2x5S0 ∅ v3Lot2x5Sy

private lemma v3Lot2x5_validDrive_eq :
    v3Lot2x5.validDrive = {(0, 0), (0, 1), (0, 2), (0, 3)} := by
  ext ⟨r, c⟩; fin_cases r <;> fin_cases c <;> decide

private lemma v3Lot2x5_core :
    v3Lot2x5Sy ⊆ v3Lot2x5.validDrive ∧ v3Lot2x5.TwoWayAdmissible ∧
      v3Lot2x5.BinaryLayout v3Lot2x5Vars ∧ v3Lot2x5.SinglePurpose v3Lot2x5Vars ∧
      v3Lot2x5.Accessible v3Lot2x5Vars ∧ v3Lot2x5.FixedTwoWayDrive v3Lot2x5Vars ∧
      v3Lot2x5.TwoWayBranchCutFeasible v3Lot2x5Vars ∧
      v3Lot2x5.IsTwoWayVertexSep {(0, 1)} ∧
      (0, 3) ∈ v3Lot2x5.twoWayPartitionComp {(0, 1)} ∧
      (0, 1) ∈ v3Lot2x5.driveInAdjSet v3Lot2x5.entrance ∧
      ((0, 1), (0, 2)) ∈ v3Lot2x5.gridArcs ∧
      v3Lot2x5.defaultBigM = 3 ∧
      v3Lot2x5.stallCount v3Lot2x5Vars = 2 := by
  obtain ⟨hSyD, _, hL, hb, hsp, hacc, hfix, hstall⟩ := twoWayColGapConst_core v3Lot2x5 v3Lot2x5S0
    v3Lot2x5Sy 3 (0, 1) rfl rfl rfl (by decide) (by decide) (by simp [v3Lot2x5, v3Lot2x5Sy])
    (by simp [v3Lot2x5Sy]) (by dsimp [v3Lot2x5]; decide) (by dsimp [v3Lot2x5]; decide)
    (by decide) (by dsimp [v3Lot2x5]; decide) (by dsimp [v3Lot2x5]; decide)
  have hentD : v3Lot2x5.entrance ∈ v3Lot2x5.validDrive := hSyD (by simp [v3Lot2x5, v3Lot2x5Sy])
  have he_adj : v3Lot2x5.driveDigraph.Adj (0, 1) (0, 0) := (adj_iff_adjCoords v3Lot2x5 _ _).mpr
    ⟨hSyD (by simp [v3Lot2x5Sy]), hentD, Or.inl ⟨rfl, by decide⟩⟩
  have h12_adj : v3Lot2x5.driveDigraph.Adj (0, 1) (0, 2) := (adj_iff_adjCoords v3Lot2x5 _ _).mpr
    ⟨hSyD (by simp [v3Lot2x5Sy]), v3Lot2x5_validDrive_eq ▸ by simp, Or.inl ⟨rfl, by decide⟩⟩
  have hconn : v3Lot2x5.EntranceConnected v3Lot2x5Vars :=
    (GridLot.entranceConnected_def v3Lot2x5 v3Lot2x5Vars).mpr fun u hu ↦ by
      rcases Finset.mem_insert.mp (mem_Sy_of_active hu) with rfl | hu'
      · exact ReflTransGen.refl
      · rw [Finset.mem_singleton.mp hu']; exact ReflTransGen.single
          (activeDriveDigraph_adj_of_layoutOfFinsets hSyD (by simp [v3Lot2x5Sy])
            (by simp [v3Lot2x5, v3Lot2x5Sy]) he_adj)
  have hsep : v3Lot2x5.IsTwoWayVertexSep {(0, 1)} :=
    (GridLot.isTwoWayVertexSep_def v3Lot2x5 {(0, 1)}).mpr
      ⟨Finset.singleton_subset_iff.mpr (hSyD (by simp [v3Lot2x5Sy])), by decide⟩
  have h03_comp : ((0, 3) : Fin 2 × Fin 5) ∈ v3Lot2x5.twoWayPartitionComp {(0, 1)} := by
    refine GridLot.mem_twoWayPartitionComp.mpr
      ⟨v3Lot2x5_validDrive_eq ▸ by simp, fun hside ↦ ?_, by decide⟩
    rw [GridLot.mem_twoWayPartitionSide, GridLot.reachableAvoidingEntrance_def] at hside
    rcases ReflTransGen.cases_head hside.2.2 with heq | ⟨b, ⟨_, hb01, hdig⟩, _⟩
    · exact absurd heq.symm (by decide : ((0, 3) : Fin 2 × Fin 5) ≠ (0, 0))
    · obtain ⟨_, hbD, hcoord⟩ := (adj_iff_adjCoords v3Lot2x5 _ _).mp hdig
      rw [v3Lot2x5_validDrive_eq] at hbD; dsimp [v3Lot2x5] at hb01 hcoord
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbD
      rcases hbD with rfl | rfl | rfl | rfl <;>
        first | exact hb01 (Finset.mem_singleton_self _) | exact absurd hcoord (by decide)
  have hM3 : v3Lot2x5.defaultBigM = 3 := by
    have hc4 : v3Lot2x5.validDrive.card = 4 := by rw [v3Lot2x5_validDrive_eq]; decide
    rw [GridLot.defaultBigM_def, hc4]; norm_num
  have hstall2 : v3Lot2x5.stallCount v3Lot2x5Vars = 2 := by
    change v3Lot2x5.stallCount (layoutOfFinsets v3Lot2x5S0 ∅ v3Lot2x5Sy) = 2
    have hc2 : v3Lot2x5S0.card = 2 := by decide
    rw [hstall, hc2]; norm_num
  exact ⟨hSyD, hL, hb, hsp, hacc, hfix, (GridLot.twoWayBranchCutFeasible_def _ _).mpr ⟨hsp, hacc,
    hfix, hb, (GridLot.twoWayVertexCut_iff_entranceConnected hentD hb hfix).mpr hconn⟩, hsep,
    h03_comp, GridLot.mem_driveInAdjSet.mpr he_adj, GridLot.mem_gridArcs.mpr h12_adj, hM3, hstall2⟩

private lemma v3DualConeLit_fails_weakDuality_aux :
    let d : TwoWayDualAssignment 2 5 :=
      { alpha := fun u ↦ if u = (0, 1) then -1 else 0
        beta := fun e ↦ if e = ((0, 1), (0, 2)) then 1 else 0 }
    v3Lot2x5.TwoWayDualConeLit d ∧
      v3Lot2x5.twoWayDualObj v3Lot2x5Vars v3Lot2x5.defaultBigM d = -1 ∧
      ¬ v3Lot2x5.TwoWayDualCone d := by
  intro d
  have hlit : v3Lot2x5.TwoWayDualConeLit d := by
    rw [GridLot.twoWayDualConeLit_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he h1 h2
      dsimp [d]
      by_cases he1 : e.1 = (0, 1)
      · have hdig := (adj_iff_adjCoords v3Lot2x5 _ _).mp (GridLot.mem_gridArcs.mp he)
        have he2D := hdig.2.1
        rw [v3Lot2x5_validDrive_eq] at he2D
        have he2_eq : e.2 = (0, 2) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at he2D
          rcases he2D with h | h | h | h
          · exact absurd h h2
          · exact absurd (he1 ▸ h) (v3Lot2x5.isLoopless_driveDigraph.ne_of_adj
              (GridLot.mem_gridArcs.mp he)).symm
          · exact h
          · exfalso; rw [he1, h] at hdig; exact absurd hdig.2.2 (by decide)
        have hee : e = ((0, 1), (0, 2)) := Prod.ext he1 he2_eq
        rw [hee]; simp
      · split_ifs <;> norm_num
    · intro v _; dsimp [d, v3Lot2x5]; split_ifs <;> norm_num
    · intro u _; dsimp [d, v3Lot2x5]; split_ifs <;> norm_num
    · intro u _; dsimp [d, v3Lot2x5]; split_ifs <;> norm_num
    · dsimp [d, v3Lot2x5]; norm_num
    · intro e _; dsimp [d]; split_ifs <;> norm_num
  have hobj : v3Lot2x5.twoWayDualObj v3Lot2x5Vars v3Lot2x5.defaultBigM d = -1 := by
    rw [GridLot.twoWayDualObj_def, v3Lot2x5_validDrive_eq]
    have h1 :
        ∑ u ∈ ({(0, 0), (0, 1), (0, 2), (0, 3)} : Finset (Fin 2 × Fin 5)) \ {(0, 0)},
            v3Lot2x5Vars.y u * d.alpha u = -1 := by
      have hsdiff :
          ({(0, 0), (0, 1), (0, 2), (0, 3)} : Finset (Fin 2 × Fin 5)) \ {(0, 0)} =
            {(0, 1), (0, 2), (0, 3)} := by decide
      rw [hsdiff]; simp [d, v3Lot2x5Vars, v3Lot2x5Sy]
    have h2 :
        ((∑ u ∈ ({(0, 0), (0, 1), (0, 2), (0, 3)} : Finset (Fin 2 × Fin 5)),
            v3Lot2x5Vars.y u) - 1) * d.alpha v3Lot2x5.entrance = 0 := by
      simp [d, v3Lot2x5]
    have h3 :
        ∑ e ∈ v3Lot2x5.gridArcs, v3Lot2x5.defaultBigM * v3Lot2x5Vars.y e.2 * d.beta e = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      dsimp [d]
      split_ifs with he
      · rw [he]; simp [v3Lot2x5Vars, v3Lot2x5Sy]
      · ring
    dsimp [v3Lot2x5] at h1 h2 h3 ⊢; linarith
  have hnot : ¬ v3Lot2x5.TwoWayDualCone d := by
    intro hcone
    have h3 := ((v3Lot2x5.twoWayDualCone_def d).mp hcone).2.2.1 (0, 1)
      v3Lot2x5_core.2.2.2.2.2.2.2.2.2.1
    dsimp [d, v3Lot2x5] at h3; norm_num at h3
  exact ⟨hlit, hobj, hnot⟩

/-- Verified counterexample to weak duality under the literal Appendix A dual cone
`GridLot.TwoWayDualConeLit`: on an admissible `2 × 5` lot with a feasible two-way layout
`(vars, f)` achieving positive parking capacity and satisfying `TwoWayBendersSubproblem`, there
exists `d` satisfying `TwoWayDualConeLit d` whose dual objective equals `-1 < 0`, violating weak
duality and failing the repaired dual constraint `TwoWayDualCone`. -/
theorem appendixA_literalDual_weakDuality_fails :
    ∃ (L : GridLot 2 5) (vars : LayoutAssignment 2 5) (f : FlowAssignment 2 5)
      (d : TwoWayDualAssignment 2 5),
      L.TwoWayAdmissible ∧ L.TwoWayMIPFeasible vars f L.defaultBigM ∧
        L.TwoWayBendersSubproblem vars f L.defaultBigM ∧ 1 ≤ L.stallCount vars ∧
        L.TwoWayDualConeLit d ∧ L.twoWayDualObj vars L.defaultBigM d = -1 ∧
        ¬ L.TwoWayDualCone d := by
  obtain ⟨hSyD, hL, hb, _, _, hfix, hbc, _, _, _, _, hM3, hstall⟩ := v3Lot2x5_core
  have hentD : v3Lot2x5.entrance ∈ v3Lot2x5.validDrive := hSyD (by simp [v3Lot2x5, v3Lot2x5Sy])
  obtain ⟨f, hmip⟩ := (GridLot.twoWayBranchCutFeasible_iff_exists_flow hentD le_rfl).mpr hbc
  have hsub : v3Lot2x5.TwoWayBendersSubproblem v3Lot2x5Vars f v3Lot2x5.defaultBigM :=
    (GridLot.twoWayBendersSubproblem_iff_connectivity hentD hb hfix
      (by rw [hM3]; norm_num)).mpr ((v3Lot2x5.twoWayMIPFeasible_def v3Lot2x5Vars f _).mp hmip).2.2.1
  obtain ⟨hlit, hobj, hnot⟩ := v3DualConeLit_fails_weakDuality_aux
  exact ⟨v3Lot2x5, v3Lot2x5Vars, f,
    { alpha := fun u ↦ if u = (0, 1) then -1 else 0
      beta := fun e ↦ if e = ((0, 1), (0, 2)) then 1 else 0 },
    hL, hmip, hsub, by linarith, hlit, hobj, hnot⟩

private lemma twoWayDualRayE4_not_in_cone_E1E2E3_of_adj {μ ν : ℕ} (L : GridLot μ ν)
    (hadj_ne : (L.driveInAdjSet L.entrance).Nonempty) :
    let d := L.twoWayDualRayE4 (L.validDrive \ {L.entrance})
    L.TwoWayDualCone d ∧ d.alpha L.entrance = 1 ∧
      (∀ u ∈ L.validDrive \ {L.entrance}, d.alpha u = -1) ∧
      (∀ e ∈ L.gridArcs, d.beta e = 0) ∧
      ∀ (c₁ : ℝ) (c₂ : ((Fin μ × Fin ν) × (Fin μ × Fin ν)) → ℝ)
        (S_list : List (Finset (Fin μ × Fin ν))) (c₃ : Fin S_list.length → ℝ),
        0 ≤ c₁ → (∀ e, 0 ≤ c₂ e) → (∀ k, 0 ≤ c₃ k) →
        (∀ k : Fin S_list.length, S_list[k] ⊆ L.validDrive \ {L.entrance}) →
        (∀ u ∈ L.validDrive,
          d.alpha u = c₁ * L.twoWayDualRayE1.alpha u +
            (∑ e ∈ L.gridArcs, c₂ e * (L.twoWayDualRayE2 e).alpha u) +
            ∑ k : Fin S_list.length, c₃ k * (L.twoWayDualRayE3 S_list[k]).alpha u) →
        (∀ e ∈ L.gridArcs,
          d.beta e = c₁ * L.twoWayDualRayE1.beta e +
            (∑ e' ∈ L.gridArcs, c₂ e' * (L.twoWayDualRayE2 e').beta e) +
            ∑ k : Fin S_list.length, c₃ k * (L.twoWayDualRayE3 S_list[k]).beta e) →
        False := by
  intro d
  have hcone : L.TwoWayDualCone d := GridLot.twoWayDualRayE4_mem_cone
  have halpha_ent : d.alpha L.entrance = 1 := by simp [d]
  have halpha_sdiff : ∀ u ∈ L.validDrive \ {L.entrance}, d.alpha u = -1 := fun u hu ↦ by
    have hne : u ≠ L.entrance := fun h ↦ (Finset.mem_sdiff.mp hu).2 (Finset.mem_singleton.mpr h)
    simp [d, hne, hu]
  have hbeta_zero : ∀ e ∈ L.gridArcs, d.beta e = 0 := fun e _ ↦ by
    simp only [d, GridLot.twoWayDualRayE4_beta]
    split_ifs with h
    · exfalso
      obtain ⟨h2D, h2_ne⟩ := Finset.mem_sdiff.mp h.2.2
      exact (Finset.mem_sdiff.mp h2D).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h2D).1, h2_ne⟩)
    · rfl
  refine ⟨hcone, halpha_ent, halpha_sdiff, hbeta_zero, ?_⟩
  intro c₁ c₂ S_list c₃ _ hc₂ _ hS_sub hca hcb
  obtain ⟨u, hu_in⟩ := hadj_ne
  have hadj : L.driveDigraph.Adj u L.entrance := GridLot.mem_driveInAdjSet.mp hu_in
  have huD : u ∈ L.validDrive := (GridLot.driveDigraph_adj.mp hadj).1
  have hentD : L.entrance ∈ L.validDrive := (GridLot.driveDigraph_adj.mp hadj).2.1
  have hu_ne : u ≠ L.entrance := L.isLoopless_driveDigraph.ne_of_adj hadj
  have he_arc : (u, L.entrance) ∈ L.gridArcs := GridLot.mem_gridArcs.mpr hadj
  have ha_u := hca u huD
  rw [halpha_sdiff u (Finset.mem_sdiff.mpr ⟨huD, Finset.notMem_singleton.mpr hu_ne⟩)] at ha_u
  have hE1_a : L.twoWayDualRayE1.alpha u = 0 := by simp [hu_ne]
  have hE2_a : ∑ e ∈ L.gridArcs, c₂ e * (L.twoWayDualRayE2 e).alpha u = 0 := by
    simp [GridLot.twoWayDualRayE2_alpha]
  have hE3_a :
      ∑ k : Fin S_list.length, c₃ k * (L.twoWayDualRayE3 S_list[k]).alpha u =
        - ∑ k : Fin S_list.length, if u ∈ S_list[k] then c₃ k else 0 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [GridLot.twoWayDualRayE3_alpha]; split_ifs <;> ring
  rw [hE1_a, mul_zero, hE2_a, add_zero, zero_add, hE3_a] at ha_u
  have hb_e := hcb (u, L.entrance) he_arc
  rw [hbeta_zero (u, L.entrance) he_arc] at hb_e
  have hE2_b_nn : 0 ≤ ∑ e' ∈ L.gridArcs, c₂ e' * (L.twoWayDualRayE2 e').beta (u, L.entrance) := by
    refine Finset.sum_nonneg fun e' _ ↦ mul_nonneg (hc₂ e') ?_
    rw [GridLot.twoWayDualRayE2_beta]; split_ifs <;> norm_num
  have hE3_b :
      ∑ k : Fin S_list.length, c₃ k * (L.twoWayDualRayE3 S_list[k]).beta (u, L.entrance) =
        ∑ k : Fin S_list.length, if u ∈ S_list[k] then c₃ k else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hent_not : L.entrance ∉ S_list[k] := fun h ↦
      (Finset.mem_sdiff.mp (hS_sub k h)).2 (Finset.mem_singleton_self _)
    have hent_sdiff : L.entrance ∈ L.validDrive \ S_list[k] :=
      Finset.mem_sdiff.mpr ⟨hentD, hent_not⟩
    rw [GridLot.twoWayDualRayE3_beta]
    by_cases huk : u ∈ S_list[k]
    · simp only [he_arc, huk, hent_sdiff, and_self, ↓reduceIte, mul_one]
    · simp only [he_arc, huk, true_and, false_and, ↓reduceIte, mul_zero]
  rw [GridLot.twoWayDualRayE1_beta, mul_zero, zero_add, hE3_b] at hb_e
  linarith

/-- Verified counterexample to the Appendix A completeness claim `E = E₁ ∪ E₂ ∪ E₃`: on an
admissible `2 × 5` lot whose entrance has an incoming driving neighbor, the dual ray
`E₄(D \ {(p, q)})` satisfies the repaired dual cone `GridLot.TwoWayDualCone` but cannot be
expressed on `(D, A)` as any nonnegative linear combination of rays from `E₁ ∪ E₂ ∪ E₃`. -/
theorem appendixA_correctedDual_not_in_cone_E1E2E3 :
    ∃ (L : GridLot 2 5) (d : TwoWayDualAssignment 2 5),
      L.TwoWayAdmissible ∧ (L.driveInAdjSet L.entrance).Nonempty ∧
        L.TwoWayDualCone d ∧ d.alpha L.entrance = 1 ∧
        (∀ u ∈ L.validDrive \ {L.entrance}, d.alpha u = -1) ∧
        (∀ e ∈ L.gridArcs, d.beta e = 0) ∧
        ∀ (c₁ : ℝ) (c₂ : ((Fin 2 × Fin 5) × (Fin 2 × Fin 5)) → ℝ)
          (S_list : List (Finset (Fin 2 × Fin 5))) (c₃ : Fin S_list.length → ℝ),
          0 ≤ c₁ → (∀ e, 0 ≤ c₂ e) → (∀ k, 0 ≤ c₃ k) →
          (∀ k : Fin S_list.length, S_list[k] ⊆ L.validDrive \ {L.entrance}) →
          (∀ u ∈ L.validDrive,
            d.alpha u = c₁ * L.twoWayDualRayE1.alpha u +
              (∑ e ∈ L.gridArcs, c₂ e * (L.twoWayDualRayE2 e).alpha u) +
              ∑ k : Fin S_list.length, c₃ k * (L.twoWayDualRayE3 S_list[k]).alpha u) →
          (∀ e ∈ L.gridArcs,
            d.beta e = c₁ * L.twoWayDualRayE1.beta e +
              (∑ e' ∈ L.gridArcs, c₂ e' * (L.twoWayDualRayE2 e').beta e) +
              ∑ k : Fin S_list.length, c₃ k * (L.twoWayDualRayE3 S_list[k]).beta e) →
          False := by
  have hadj : (v3Lot2x5.driveInAdjSet v3Lot2x5.entrance).Nonempty :=
    ⟨(0, 1), v3Lot2x5_core.2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨hcone, ha_ent, ha_sdiff, hb0, hno⟩ :=
    twoWayDualRayE4_not_in_cone_E1E2E3_of_adj v3Lot2x5 hadj
  exact ⟨v3Lot2x5, v3Lot2x5.twoWayDualRayE4 (v3Lot2x5.validDrive \ {v3Lot2x5.entrance}),
    v3Lot2x5_core.2.1, hadj, hcone, ha_ent, ha_sdiff, hb0, hno⟩

/-- Non-vacuity witness for Propositions 1–3, formulation `F^{CCC}_{2W}`, Theorem 1, and Appendix A
Benders duality: exhibits an admissible `2 × 5` lot, feasible layout `vars`, flow `f`, vertex
separator `V` with nonempty `twoWayPartitionComp V`, simultaneous feasibility for
`TwoWayMIPFeasible`, `TwoWayCCCFeasible`, `TwoWayBendersSubproblem`, and `TwoWayAggregateCut`, and
dual feasibility with nonnegative dual objective for `twoWayDualRayE3 (twoWayPartitionComp V)`. -/
theorem bendersTwoWay_nonvacuous :
    ∃ (L : GridLot 2 5) (vars : LayoutAssignment 2 5) (f : FlowAssignment 2 5)
      (V : Finset (Fin 2 × Fin 5)),
      L.TwoWayAdmissible ∧ 1 ≤ L.stallCount vars ∧
        L.TwoWayMIPFeasible vars f L.defaultBigM ∧
        L.TwoWayCCCFeasible vars ∧
        L.TwoWayBendersSubproblem vars f L.defaultBigM ∧
        L.IsTwoWayVertexSep V ∧ (L.twoWayPartitionComp V).Nonempty ∧
        L.TwoWayAggregateCut vars L.defaultBigM V ∧
        L.TwoWayDualCone (L.twoWayDualRayE3 (L.twoWayPartitionComp V)) ∧
        0 ≤ L.twoWayDualObj vars L.defaultBigM (L.twoWayDualRayE3 (L.twoWayPartitionComp V)) := by
  obtain ⟨hSyD, hL, hb, _, _, hfix, hbc, hsep, h03_comp, _, _, hM3, hstall⟩ := v3Lot2x5_core
  have hentD : v3Lot2x5.entrance ∈ v3Lot2x5.validDrive := hSyD (by simp [v3Lot2x5, v3Lot2x5Sy])
  obtain ⟨f, hmip⟩ := (GridLot.twoWayBranchCutFeasible_iff_exists_flow hentD le_rfl).mpr hbc
  have hccc : v3Lot2x5.TwoWayCCCFeasible v3Lot2x5Vars :=
    (GridLot.twoWayCCCFeasible_iff_branchCutFeasible (by decide)).mpr hbc
  have hsub : v3Lot2x5.TwoWayBendersSubproblem v3Lot2x5Vars f v3Lot2x5.defaultBigM :=
    (GridLot.twoWayBendersSubproblem_iff_connectivity hentD hb hfix
      (by rw [hM3]; norm_num)).mpr ((v3Lot2x5.twoWayMIPFeasible_def v3Lot2x5Vars f _).mp hmip).2.2.1
  have hagg : v3Lot2x5.TwoWayAggregateCut v3Lot2x5Vars v3Lot2x5.defaultBigM {(0, 1)} :=
    GridLot.proposition1_twoWayAggregateCut_of_mip hsep hmip
  have hE3_cone :
      v3Lot2x5.TwoWayDualCone (v3Lot2x5.twoWayDualRayE3 (v3Lot2x5.twoWayPartitionComp {(0, 1)})) :=
    GridLot.twoWayDualRayE3_mem_cone (GridLot.twoWayPartitionComp_subset_sdiff_entrance
      ((v3Lot2x5.isTwoWayVertexSep_def {(0, 1)}).mp hsep).2)
  have hE3_obj :
      0 ≤ v3Lot2x5.twoWayDualObj v3Lot2x5Vars v3Lot2x5.defaultBigM
        (v3Lot2x5.twoWayDualRayE3 (v3Lot2x5.twoWayPartitionComp {(0, 1)})) :=
    GridLot.twoWayBenders_weakDuality hsub hE3_cone
  exact ⟨v3Lot2x5, v3Lot2x5Vars, f, {(0, 1)}, hL, by linarith, hmip, hccc, hsub, hsep,
    ⟨(0, 3), h03_comp⟩, hagg, hE3_cone, hE3_obj⟩

/-- Non-vacuity witness for Remark 2 two-way entrance optimization: on an admissible `2 × 5` lot
with `B_in = {(0, 0), (0, 1)}` (`card = 2`), exhibits `(vars, f, f_in, z_in)` satisfying
`OptimizedEntranceTwoWay`, `1 ≤ stallCount vars`, and an explicit chosen entrance `e ∈ B_in` with
`z_in e = 1`, `(L.withEntrance e).FixedTwoWayDrive vars`, and
`(L.withEntrance e).EntranceConnected vars`. -/
theorem remark2_optimizedEntranceTwoWay_nonvacuous :
    ∃ (L : GridLot 2 5) (B_in : Finset (Fin 2 × Fin 5))
      (vars : LayoutAssignment 2 5) (f : FlowAssignment 2 5)
      (f_in z_in : Fin 2 × Fin 5 → ℝ) (e : Fin 2 × Fin 5),
      L.TwoWayAdmissible ∧ B_in ⊆ L.validDrive ∧ 2 ≤ B_in.card ∧
        L.OptimizedEntranceTwoWay B_in vars f f_in z_in (L.validDrive.card : ℝ) ∧
        1 ≤ L.stallCount vars ∧ e ∈ B_in ∧ z_in e = 1 ∧
        (L.withEntrance e).FixedTwoWayDrive vars ∧
        (L.withEntrance e).EntranceConnected vars := by
  obtain ⟨hSyD, hL, hb, hsp, hacc, _, _, _, _, _, _, _, hstall⟩ := v3Lot2x5_core
  let B_in : Finset (Fin 2 × Fin 5) := {(0, 0), (0, 1)}
  let e₀ : Fin 2 × Fin 5 := (0, 1)
  have hB : B_in ⊆ v3Lot2x5.validDrive := hSyD
  have he₀ : e₀ ∈ B_in := by simp [B_in, e₀]
  have he₀S : (v3Lot2x5.withEntrance e₀).entrance ∈ v3Lot2x5Sy := by simp [e₀, v3Lot2x5Sy]
  have hent' : (v3Lot2x5.withEntrance e₀).entrance ∈ (v3Lot2x5.withEntrance e₀).validDrive := by
    simpa using hB he₀
  have hM_le : (v3Lot2x5.withEntrance e₀).defaultBigM ≤ (v3Lot2x5.validDrive.card : ℝ) := by
    rw [GridLot.withEntrance_defaultBigM, GridLot.defaultBigM_def]; linarith
  have hfix' : (v3Lot2x5.withEntrance e₀).FixedTwoWayDrive v3Lot2x5Vars :=
    fixedTwoWayDrive_empty _ v3Lot2x5S0 ∅ v3Lot2x5Sy rfl he₀S
  have he_adj : v3Lot2x5.driveDigraph.Adj (0, 0) (0, 1) := (adj_iff_adjCoords v3Lot2x5 _ _).mpr
    ⟨hSyD (by simp [v3Lot2x5Sy]), hSyD (by simp [v3Lot2x5Sy]), Or.inl ⟨rfl, by decide⟩⟩
  have hconn' : (v3Lot2x5.withEntrance e₀).EntranceConnected v3Lot2x5Vars :=
    (GridLot.entranceConnected_def _ _).mpr fun u hu ↦ by
      rw [GridLot.withEntrance_activeDriveSet] at hu
      dsimp [e₀]
      rcases Finset.mem_insert.mp (mem_Sy_of_active hu) with rfl | hu'
      · exact ReflTransGen.single (activeDriveDigraph_adj_of_layoutOfFinsets hSyD
          (by simp [v3Lot2x5Sy]) (by simp [v3Lot2x5Sy]) he_adj)
      · rw [Finset.mem_singleton.mp hu']
  have hbc' : (v3Lot2x5.withEntrance e₀).TwoWayBranchCutFeasible v3Lot2x5Vars :=
    (GridLot.twoWayBranchCutFeasible_def _ _).mpr
      ⟨(GridLot.withEntrance_singlePurpose v3Lot2x5 e₀ v3Lot2x5Vars).mpr hsp,
       (GridLot.withEntrance_accessible v3Lot2x5 e₀ v3Lot2x5Vars).mpr hacc,
       hfix',
       (GridLot.withEntrance_binaryLayout v3Lot2x5 e₀ v3Lot2x5Vars).mpr hb,
       (GridLot.twoWayVertexCut_iff_entranceConnected hent'
         ((GridLot.withEntrance_binaryLayout v3Lot2x5 e₀ v3Lot2x5Vars).mpr hb) hfix').mpr hconn'⟩
  obtain ⟨f, hmip'⟩ := (GridLot.twoWayBranchCutFeasible_iff_exists_flow hent' hM_le).mpr hbc'
  obtain ⟨f_in, z_in, hopt⟩ := GridLot.optimizedEntranceTwoWay_of_twoWayMIPFeasible
    hB he₀ le_rfl hmip'
  obtain ⟨e, ⟨he_in, he1, hfix_e, hconn_e⟩, _⟩ :=
    GridLot.optimizedEntranceTwoWay_exists_entrance_connected hB hopt
  exact ⟨v3Lot2x5, B_in, v3Lot2x5Vars, f, f_in, z_in, e, hL, hB, by decide, hopt,
    by linarith, he_in, he1, hfix_e, hconn_e⟩

/-! ### 2. Remark 2 one-way entrance and exit optimization witness on a `3 × 3` lot -/

private def v3Lot3x3 : GridLot 3 3 where
  parkWidth := 1; parkLength := 2; driveWidth := 1
  blocked := ∅; existingDrive := ∅; entrance := (0, 0); exit := (2, 0)

private def v3Lot3x3S0 : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 1), (2, 1)}
private def v3Lot3x3V : Fin 3 → Fin 3 × Fin 3 := ![(0, 0), (1, 0), (2, 0)]
private def v3Lot3x3Vars : LayoutAssignment 3 3 :=
  layoutOfFinsets v3Lot3x3S0 ∅ (Finset.univ.image v3Lot3x3V)

/-- Non-vacuity witness for Remark 2 one-way entrance and exit optimization: on an admissible
`3 × 3` one-way lot with candidate sets `B_in = {(0, 0), (1, 0)}` and `B_out = {(1, 0), (2, 0)}`,
exhibits `(vars, f, g, z, f_in, z_in, g_out, z_out)` satisfying `OptimizedEntranceExitOneWay` and
`1 ≤ stallCount vars`, together with spatially disjoint chosen terminals `e ∈ B_in` and
`x ∈ B_out`. -/
theorem remark2_optimizedEntranceExitOneWay_nonvacuous :
    ∃ (L : GridLot 3 3) (B_in B_out : Finset (Fin 3 × Fin 3))
      (vars : LayoutAssignment 3 3) (f g : FlowAssignment 3 3)
      (z : DirectionAssignment 3 3) (f_in z_in g_out z_out : Fin 3 × Fin 3 → ℝ)
      (e x : Fin 3 × Fin 3),
      L.OneWayAdmissible ∧ B_in ⊆ L.validDrive ∧ B_out ⊆ L.validDrive ∧
        2 ≤ B_in.card ∧ 2 ≤ B_out.card ∧
        L.OptimizedEntranceExitOneWay B_in B_out vars f g z f_in z_in g_out z_out
          (L.validDrive.card : ℝ) ∧
        1 ≤ L.stallCount vars ∧ e ∈ B_in ∧ x ∈ B_out ∧ z_in e = 1 ∧ z_out x = 1 ∧
        Disjoint (L.driveCells e) (L.driveCells x) ∧ e ≠ x ∧
        (L.withEntranceExit e x).FixedOneWayDrive vars ∧
        (L.withEntranceExit e x).OneWayDirectedConnected vars z := by
  have hvd : v3Lot3x3.validDrive = Finset.univ := Finset.eq_univ_iff_forall.mpr fun ⟨r, c⟩ ↦
    mem_validDrive_rect rfl (by dsimp [v3Lot3x3]; omega) (by dsimp [v3Lot3x3]; omega)
  have hM9 : (v3Lot3x3.validDrive.card : ℝ) = 9 := by
    rw [hvd, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; norm_num
  obtain ⟨hSyD, _, hL, hb, hsp, hfix, hconn, _, _, _, _, _, hstall⟩ :=
    oneWayChain_core v3Lot3x3 (n := 2) (by decide) v3Lot3x3S0 v3Lot3x3V 1 rfl rfl rfl (by decide)
      (by decide) (by decide) rfl rfl (by decide) (fun k ↦ by fin_cases k <;> decide)
      (by decide) (by decide) (fun k ↦ by fin_cases k <;> decide)
      (fun i ↦ by fin_cases i <;> decide) (M := (v3Lot3x3.validDrive.card : ℝ))
      (by rw [hM9]; norm_num)
  have hacc : v3Lot3x3.Accessible v3Lot3x3Vars := accessible0_sameRow v3Lot3x3 v3Lot3x3S0
    (Finset.univ.image v3Lot3x3V) 1 0 (by decide) (by decide) rfl fun ⟨i, _⟩ _ ↦ by
      have hm : (i, (0 : Fin 3)) ∈ Finset.univ.image v3Lot3x3V := by
        fin_cases i <;> [exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩;
          exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩;
          exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩]
      exact ⟨hm, hSyD hm⟩
  have hmip : v3Lot3x3.OneWayMIPFeasible v3Lot3x3Vars (chainFlowF v3Lot3x3V) (chainFlowG v3Lot3x3V)
      (dirOfArcs (chainArcs v3Lot3x3V)) (v3Lot3x3.validDrive.card : ℝ) :=
    (GridLot.oneWayMIPFeasible_def v3Lot3x3 v3Lot3x3Vars _ _ _ _).mpr ⟨hsp, hacc, hconn, hfix, hb⟩
  let B_in : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 0)}
  let B_out : Finset (Fin 3 × Fin 3) := {(1, 0), (2, 0)}
  have hBin : B_in ⊆ v3Lot3x3.validDrive := by rw [hvd]; exact Finset.subset_univ _
  have hBout : B_out ⊆ v3Lot3x3.validDrive := by rw [hvd]; exact Finset.subset_univ _
  have hdisj : Disjoint (v3Lot3x3.driveCells (0, 0)) (v3Lot3x3.driveCells (2, 0)) := by decide
  have hmip' : (v3Lot3x3.withEntranceExit (0, 0) (2, 0)).OneWayMIPFeasible v3Lot3x3Vars
      (chainFlowF v3Lot3x3V) (chainFlowG v3Lot3x3V) (dirOfArcs (chainArcs v3Lot3x3V))
      (v3Lot3x3.validDrive.card : ℝ) := hmip
  obtain ⟨f_in, z_in, g_out, z_out, hopt⟩ :=
    GridLot.optimizedEntranceExitOneWay_of_oneWayMIPFeasible hBin hBout (by decide) (by decide)
      hdisj le_rfl hmip'
  obtain ⟨e, he_in, x, hx_out, he1, hx1, hdisj_ex, hne, hfix_ex, hdir_ex⟩ :=
    GridLot.optimizedEntranceExitOneWay_exists_disjoint_terminals hBin hBout (by decide) hopt
  have hc3 : v3Lot3x3S0.card = 3 := by decide
  have hstall3 : v3Lot3x3.stallCount v3Lot3x3Vars = 3 := by
    change v3Lot3x3.stallCount (layoutOfFinsets v3Lot3x3S0 ∅ (Finset.univ.image v3Lot3x3V)) = 3
    rw [hstall, hc3]; norm_num
  exact ⟨v3Lot3x3, B_in, B_out, v3Lot3x3Vars, chainFlowF v3Lot3x3V, chainFlowG v3Lot3x3V,
    dirOfArcs (chainArcs v3Lot3x3V), f_in, z_in, g_out, z_out, e, x, hL, hBin, hBout,
    by decide, by decide, hopt, by linarith, he_in, hx_out, he1, hx1, hdisj_ex, hne,
    hfix_ex, hdir_ex⟩

/-! ### 3. Appendix B shopping cart corrals and tree canopy witness on a `3 × 5` lot -/

private def v3Lot3x5 : GridLot 3 5 where
  parkWidth := 1; parkLength := 2; driveWidth := 2
  blocked := ∅; existingDrive := ∅; entrance := (0, 0); exit := (0, 0)

private def v3Lot3x5S0 : Finset (Fin 3 × Fin 5) := {(1, 3), (2, 2)}
private def v3Lot3x5Sy : Finset (Fin 3 × Fin 5) := {(0, 0), (0, 1), (1, 0)}
private def v3Lot3x5Vars : LayoutAssignment 3 5 := layoutOfFinsets v3Lot3x5S0 ∅ v3Lot3x5Sy

private lemma v3Lot3x5_layout_core :
    v3Lot3x5.TwoWayAdmissible ∧ v3Lot3x5S0 ⊆ v3Lot3x5.validPark0 ∧
      v3Lot3x5Sy ⊆ v3Lot3x5.validDrive ∧ v3Lot3x5.BinaryLayout v3Lot3x5Vars ∧
      v3Lot3x5.SinglePurpose v3Lot3x5Vars ∧
      (∃ f : FlowAssignment 3 5, v3Lot3x5.TwoWayMIPFeasible v3Lot3x5Vars f v3Lot3x5.defaultBigM) ∧
      v3Lot3x5.stallCount v3Lot3x5Vars = 2 := by
  have hSyD : v3Lot3x5Sy ⊆ v3Lot3x5.validDrive := validDrive_of_decide rfl fun a ha ↦ by
    simp only [v3Lot3x5Sy, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> decide
  have hS0D : v3Lot3x5S0 ⊆ v3Lot3x5.validPark0 := validPark0_of_decide rfl fun a ha ↦ by
    simp only [v3Lot3x5S0, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> decide
  have hL : v3Lot3x5.TwoWayAdmissible := (GridLot.twoWayAdmissible_def v3Lot3x5).mpr
    ⟨by decide, by decide, by decide, hSyD (by simp [v3Lot3x5, v3Lot3x5Sy]), by simp [v3Lot3x5]⟩
  have hb := binaryLayout_of_finsets v3Lot3x5 v3Lot3x5S0 ∅ v3Lot3x5Sy
  have hsp : v3Lot3x5.SinglePurpose v3Lot3x5Vars := singlePurpose0_of_disjoint v3Lot3x5 v3Lot3x5S0
    v3Lot3x5Sy
    (fun a ha b hb hab ↦ by
      simp only [v3Lot3x5S0, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl hab | decide)
    (fun a ha d hd ↦ by
      simp only [v3Lot3x5S0, v3Lot3x5Sy, Finset.mem_insert, Finset.mem_singleton] at ha hd
      rcases ha with rfl | rfl <;> rcases hd with rfl | rfl | rfl <;> decide)
  have hacc : v3Lot3x5.Accessible v3Lot3x5Vars := accessible0_of v3Lot3x5 v3Lot3x5S0 v3Lot3x5Sy
    fun a ha ↦ by
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact ⟨(0, 1), by simp [v3Lot3x5Sy], GridLot.mem_park0Neighbors.mpr
          ⟨hSyD (by simp [v3Lot3x5Sy]), by decide, by decide, Or.inl (by decide)⟩⟩
      · rw [Finset.mem_singleton.mp ha']; exact ⟨(1, 0), by simp [v3Lot3x5Sy],
          GridLot.mem_park0Neighbors.mpr ⟨hSyD (by simp [v3Lot3x5Sy]), by decide, by decide,
            Or.inl (by decide)⟩⟩
  have hfix := fixedTwoWayDrive_empty v3Lot3x5 v3Lot3x5S0 ∅ v3Lot3x5Sy rfl
    (by simp [v3Lot3x5, v3Lot3x5Sy])
  have hentD : v3Lot3x5.entrance ∈ v3Lot3x5.validDrive := hSyD (by simp [v3Lot3x5, v3Lot3x5Sy])
  have he01 : v3Lot3x5.driveDigraph.Adj (0, 1) (0, 0) := (adj_iff_adjCoords v3Lot3x5 _ _).mpr
    ⟨hSyD (by simp [v3Lot3x5Sy]), hentD, Or.inl ⟨rfl, by decide⟩⟩
  have he10 : v3Lot3x5.driveDigraph.Adj (1, 0) (0, 0) := (adj_iff_adjCoords v3Lot3x5 _ _).mpr
    ⟨hSyD (by simp [v3Lot3x5Sy]), hentD, Or.inr ⟨rfl, by decide⟩⟩
  have hconn : v3Lot3x5.EntranceConnected v3Lot3x5Vars :=
    (GridLot.entranceConnected_def v3Lot3x5 v3Lot3x5Vars).mpr fun u hu ↦ by
      rcases Finset.mem_insert.mp (mem_Sy_of_active hu) with rfl | hu'
      · exact ReflTransGen.refl
      · rcases Finset.mem_insert.mp hu' with rfl | hu''
        · exact ReflTransGen.single (activeDriveDigraph_adj_of_layoutOfFinsets hSyD
            (by simp [v3Lot3x5Sy]) (by simp [v3Lot3x5, v3Lot3x5Sy]) he01)
        · rw [Finset.mem_singleton.mp hu'']; exact ReflTransGen.single
            (activeDriveDigraph_adj_of_layoutOfFinsets hSyD (by simp [v3Lot3x5Sy])
              (by simp [v3Lot3x5, v3Lot3x5Sy]) he10)
  have hbc : v3Lot3x5.TwoWayBranchCutFeasible v3Lot3x5Vars :=
    (GridLot.twoWayBranchCutFeasible_def v3Lot3x5 v3Lot3x5Vars).mpr ⟨hsp, hacc, hfix, hb,
      (GridLot.twoWayVertexCut_iff_entranceConnected hentD hb hfix).mpr hconn⟩
  have hstall : v3Lot3x5.stallCount v3Lot3x5Vars = 2 := by
    change v3Lot3x5.stallCount (layoutOfFinsets v3Lot3x5S0 ∅ v3Lot3x5Sy) = 2
    have hc2 : v3Lot3x5S0.card = 2 := by decide
    rw [stallCount_of_finsets0 v3Lot3x5 v3Lot3x5S0 v3Lot3x5Sy hS0D, hc2]; norm_num
  exact ⟨hL, hS0D, hSyD, hb, hsp,
    (GridLot.twoWayBranchCutFeasible_iff_exists_flow hentD le_rfl).mpr hbc, hstall⟩

private noncomputable def v3Lot3x5Canopy : CanopyAssignment 3 5 where
  a c :=
    if c ∈ v3Lot3x5.canopyNeighborhood 1 (0, 4) ∪ v3Lot3x5.canopyNeighborhood 1 (2, 4)
    then (1 / 2 : ℝ) else 0
  b c := if c = (0, 4) ∨ c = (2, 4) then (1 / 2 : ℝ) else 0

private lemma v3Lot3x5Canopy_union_eq :
    v3Lot3x5.canopyNeighborhood 1 (0, 4) ∪ v3Lot3x5.canopyNeighborhood 1 (2, 4) =
      {(0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4)} := by
  ext ⟨r, c⟩; fin_cases r <;> fin_cases c <;> decide

private lemma v3Lot3x5Canopy_nbr24_eq :
    v3Lot3x5.canopyNeighborhood 1 (2, 4) = {(1, 3), (1, 4), (2, 3), (2, 4)} := by
  ext ⟨r, c⟩; fin_cases r <;> fin_cases c <;> decide

private lemma v3Lot3x5Canopy_feasible :
    v3Lot3x5.CanopyUnitBox v3Lot3x5Canopy ∧
      v3Lot3x5.CanopyLowerBound 1 v3Lot3x5Canopy ∧
      v3Lot3x5.CanopyUpperBound 1 v3Lot3x5Canopy ∧
      v3Lot3x5.SinglePurposeObstacle v3Lot3x5Vars v3Lot3x5Canopy ∧
      v3Lot3x5.CanopyRegulatory (1 / 5) v3Lot3x5Canopy := by
  have hsp := v3Lot3x5_layout_core.2.2.2.2.1
  have hsp0 := (GridLot.singlePurposeZero_def v3Lot3x5 v3Lot3x5Vars).mp
    ((v3Lot3x5.singlePurpose_def v3Lot3x5Vars).mp hsp).1
  have hspD := (GridLot.singlePurposeDisagg_def v3Lot3x5 v3Lot3x5Vars).mp
    ((v3Lot3x5.singlePurpose_def v3Lot3x5Vars).mp hsp).2
  have huniv : (Finset.univ \ v3Lot3x5.blocked : Finset (Fin 3 × Fin 5)) = Finset.univ := by
    simp [v3Lot3x5]
  have hunit : v3Lot3x5.CanopyUnitBox v3Lot3x5Canopy := by
    rw [GridLot.canopyUnitBox_def]; intro c _
    dsimp [v3Lot3x5Canopy]; constructor <;> split_ifs <;> constructor <;> norm_num
  have hlo : v3Lot3x5.CanopyLowerBound 1 v3Lot3x5Canopy := by
    rw [GridLot.canopyLowerBound_def]; intro c hc k hk
    dsimp [v3Lot3x5Canopy]
    have hk_univ : k ∈ Finset.univ \ v3Lot3x5.blocked := huniv ▸ Finset.mem_univ k
    by_cases hk_eq : k = (0, 4) ∨ k = (2, 4)
    · have hck : c ∈ v3Lot3x5.canopyNeighborhood 1 k :=
        (GridLot.mem_canopyNeighborhood_symm hc hk_univ).mp hk
      have hmem : c ∈ v3Lot3x5.canopyNeighborhood 1 (0, 4) ∪ v3Lot3x5.canopyNeighborhood 1 (2, 4) :=
        by rcases hk_eq with rfl | rfl <;> simp [hck]
      simp [hk_eq, hmem]
    · simp only [hk_eq, ↓reduceIte]; split_ifs <;> norm_num
  have hhi : v3Lot3x5.CanopyUpperBound 1 v3Lot3x5Canopy := by
    rw [GridLot.canopyUpperBound_def]; intro c hc
    dsimp [v3Lot3x5Canopy]
    have hb_nn : ∀ k ∈ v3Lot3x5.canopyNeighborhood 1 c,
        0 ≤ (if k = (0, 4) ∨ k = (2, 4) then (1 / 2 : ℝ) else 0) :=
      fun k _ ↦ by split_ifs <;> norm_num
    by_cases hcU : c ∈ v3Lot3x5.canopyNeighborhood 1 (0, 4) ∪ v3Lot3x5.canopyNeighborhood 1 (2, 4)
    · simp only [hcU, ↓reduceIte]
      rcases Finset.mem_union.mp hcU with hc0 | hc2
      · have hle := Finset.single_le_sum hb_nn
          ((GridLot.mem_canopyNeighborhood_symm (huniv ▸ Finset.mem_univ _) hc).mp hc0)
        simpa using hle
      · have hle := Finset.single_le_sum hb_nn
          ((GridLot.mem_canopyNeighborhood_symm (huniv ▸ Finset.mem_univ _) hc).mp hc2)
        simpa using hle
    · simp only [hcU, ↓reduceIte]; exact Finset.sum_nonneg hb_nn
  have hzero_at : ∀ c : Fin 3 × Fin 5, c = (0, 4) ∨ c = (2, 4) →
      (∑ a ∈ v3Lot3x5.invPark0 c, v3Lot3x5Vars.x0 a) = 0 ∧
        (∑ a ∈ v3Lot3x5.invPark90 c, v3Lot3x5Vars.x90 a) = 0 ∧
        (∀ m ∈ v3Lot3x5.invDrive c, v3Lot3x5Vars.y m = 0) := fun c hc_eq ↦ by
    refine ⟨Finset.sum_eq_zero fun a ha ↦ ?_, Finset.sum_eq_zero fun a _ ↦ ?_, fun m hm ↦ ?_⟩
    · by_cases haS : a ∈ v3Lot3x5S0
      · exfalso; have hac := (GridLot.mem_invPark0.mp ha).2
        simp only [v3Lot3x5S0, Finset.mem_insert, Finset.mem_singleton] at haS
        rcases haS with rfl | rfl <;> rcases hc_eq with rfl | rfl <;> revert hac <;> decide
      · simp [v3Lot3x5Vars, haS]
    · simp [v3Lot3x5Vars]
    · by_cases hmS : m ∈ v3Lot3x5Sy
      · exfalso; have hmc := (GridLot.mem_invDrive.mp hm).2
        simp only [v3Lot3x5Sy, Finset.mem_insert, Finset.mem_singleton] at hmS
        rcases hmS with rfl | rfl | rfl <;> rcases hc_eq with rfl | rfl <;> revert hmc <;> decide
      · exact layoutOfFinsets_y_eq_zero hmS
  have hspo : v3Lot3x5.SinglePurposeObstacle v3Lot3x5Vars v3Lot3x5Canopy := by
    rw [GridLot.singlePurposeObstacle_def, GridLot.singlePurposeObstacleZero_def,
      GridLot.singlePurposeObstacleDisagg_def]
    refine ⟨fun c hc hcard ↦ ?_, fun c hc m hm ↦ ?_⟩
    · by_cases hc_eq : c = (0, 4) ∨ c = (2, 4)
      · obtain ⟨hx0, hx90, _⟩ := hzero_at c hc_eq
        dsimp [v3Lot3x5Canopy]; simp only [hc_eq, ↓reduceIte]; rw [hx0, hx90]; norm_num
      · have hbc : v3Lot3x5Canopy.b c = 0 := by dsimp [v3Lot3x5Canopy]; simp [hc_eq]
        rw [hbc, zero_add]; exact hsp0 c hc hcard
    · by_cases hc_eq : c = (0, 4) ∨ c = (2, 4)
      · obtain ⟨hx0, hx90, hym⟩ := hzero_at c hc_eq
        dsimp [v3Lot3x5Canopy]; simp only [hc_eq, ↓reduceIte]; rw [hym m hm, hx0, hx90]; norm_num
      · have hbc : v3Lot3x5Canopy.b c = 0 := by dsimp [v3Lot3x5Canopy]; simp [hc_eq]
        rw [hbc, zero_add]; exact hspD c hc m hm
  have hreg : v3Lot3x5.CanopyRegulatory (1 / 5) v3Lot3x5Canopy := by
    rw [GridLot.canopyRegulatory_def, huniv]
    let U := v3Lot3x5.canopyNeighborhood 1 (0, 4) ∪ v3Lot3x5.canopyNeighborhood 1 (2, 4)
    have hcard_U : U.card = 6 := by dsimp [U]; rw [v3Lot3x5Canopy_union_eq]; decide
    have hsum : ∑ c ∈ (Finset.univ : Finset (Fin 3 × Fin 5)), v3Lot3x5Canopy.a c =
        (U.card : ℝ) * (1 / 2 : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ U)]
      · rw [Finset.sum_congr rfl fun c hc ↦ ?_, Finset.sum_const, nsmul_eq_mul]
        dsimp [v3Lot3x5Canopy, U] at hc ⊢; simp [hc]
      · intro c _ hcU; dsimp [v3Lot3x5Canopy, U] at hcU ⊢; simp [hcU]
    have hcard_univ : (Finset.univ : Finset (Fin 3 × Fin 5)).card = 15 := by decide
    rw [hcard_univ, hsum, hcard_U]; norm_num
  exact ⟨hunit, hlo, hhi, hspo, hreg⟩

/-- Non-vacuity witness for Appendix B obstacle placement: on a `3 × 5` admissible two-way lot,
exhibits a feasible layout with shopping-cart corrals `C0 = {(1, 3)}` (`0 < netStallCount <
stallCount`) together with a strictly fractional continuous planting-island and tree-canopy
assignment (`τ = 1`, `γ = 1 / 5`, `canopy.b (2, 4) = 1 / 2`, `canopy.a (2, 4) = 1 / 2`), and
applies `GridLot.exists_binary_canopy_of_continuous` to extract a binary assignment `canopy'` with
`canopy'.b (2, 4) = 1`. -/
theorem appendixB_corrals_and_canopy_nonvacuous :
    ∃ (L : GridLot 3 5) (vars : LayoutAssignment 3 5) (f : FlowAssignment 3 5)
      (C0 : Finset (Fin 3 × Fin 5)) (canopy canopy' : CanopyAssignment 3 5)
      (c₀ : Fin 3 × Fin 5),
      L.TwoWayAdmissible ∧ L.TwoWayMIPFeasible vars f L.defaultBigM ∧
        1 ≤ L.stallCount vars ∧
        C0.Nonempty ∧ C0 ⊆ L.validPark0 ∧ L.FixedCorralStalls vars C0 ∅ ∧
        0 < L.netStallCount vars C0 ∅ ∧ L.netStallCount vars C0 ∅ < L.stallCount vars ∧
        c₀ ∈ Finset.univ \ L.blocked ∧
        canopy.b c₀ = 1 / 2 ∧ canopy.a c₀ = 1 / 2 ∧
        L.CanopyUnitBox canopy ∧ L.CanopyLowerBound 1 canopy ∧
        L.CanopyUpperBound 1 canopy ∧ L.SinglePurposeObstacle vars canopy ∧
        L.CanopyRegulatory (1 / 5) canopy ∧
        L.CanopyBinary canopy' ∧ L.CanopyLowerBound 1 canopy' ∧
        L.CanopyUpperBound 1 canopy' ∧ L.SinglePurposeObstacle vars canopy' ∧
        L.CanopyRegulatory (1 / 5) canopy' ∧ canopy'.b c₀ = 1 := by
  obtain ⟨hL, hS0D, _, hb, _, ⟨f, hmip⟩, hstall⟩ := v3Lot3x5_layout_core
  obtain ⟨hunit, hlo, hhi, hspo, hreg⟩ := v3Lot3x5Canopy_feasible
  obtain ⟨canopy', hbin', hlo', hhi', hspo', hreg', ha_le⟩ :=
    GridLot.exists_binary_canopy_of_continuous hb hunit hlo hhi hspo hreg
  let C0 : Finset (Fin 3 × Fin 5) := {(1, 3)}
  let c₀ : Fin 3 × Fin 5 := (2, 4)
  have hC0_sub : C0 ⊆ v3Lot3x5.validPark0 :=
    Finset.singleton_subset_iff.mpr (hS0D (by simp [v3Lot3x5S0]))
  have hfixC : v3Lot3x5.FixedCorralStalls v3Lot3x5Vars C0 ∅ :=
    (GridLot.fixedCorralStalls_def v3Lot3x5 v3Lot3x5Vars C0 ∅).mpr
      ⟨hC0_sub, Finset.empty_subset _,
       fun a ha ↦ by rw [Finset.mem_singleton.mp ha]; simp [v3Lot3x5Vars, v3Lot3x5S0],
       fun _ ha ↦ absurd ha (Finset.notMem_empty _)⟩
  have hnet_eq : v3Lot3x5.netStallCount v3Lot3x5Vars C0 ∅ = 1 := by
    have hc1 : C0.card = 1 := by decide
    rw [GridLot.netStallCount_def, hstall, hc1]; simp; norm_num
  have hc₀_mem : c₀ ∈ Finset.univ \ v3Lot3x5.blocked := by simp [v3Lot3x5, c₀]
  have ha0 : v3Lot3x5Canopy.a c₀ = 1 / 2 := by dsimp [v3Lot3x5Canopy, c₀]; simp [v3Lot3x5]
  have hb0 : v3Lot3x5Canopy.b c₀ = 1 / 2 := by simp [v3Lot3x5Canopy, c₀]
  rw [GridLot.canopyBinary_def] at hbin'
  rw [GridLot.canopyUpperBound_def] at hhi'
  have ha'_one : canopy'.a c₀ = 1 := by
    have hge : 1 / 2 ≤ canopy'.a c₀ := ha0 ▸ ha_le c₀ hc₀_mem
    rcases (hbin' c₀ hc₀_mem).1 with h0 | h1 <;> linarith
  have hb_zero_of_stall : ∀ k ∈ Finset.univ \ v3Lot3x5.blocked, ∀ a ∈ v3Lot3x5.validPark0,
      v3Lot3x5Vars.x0 a = 1 → k ∈ v3Lot3x5.park0Cells a → canopy'.b k = 0 :=
    fun k hk a ha hxa hka ↦ (hbin' k hk).2.resolve_right fun h1 ↦
      (GridLot.disjoint_plantIslands_of_singlePurposeObstacle hb hspo' hk
        (by linarith)).1 a ha hxa hka
  have hb13 := hb_zero_of_stall (1, 3) (by simp [v3Lot3x5]) (1, 3) (hS0D (by simp [v3Lot3x5S0]))
    (layoutOfFinsets_x0_eq_one (by simp [v3Lot3x5S0])) (by decide)
  have hb14 := hb_zero_of_stall (1, 4) (by simp [v3Lot3x5]) (1, 3) (hS0D (by simp [v3Lot3x5S0]))
    (layoutOfFinsets_x0_eq_one (by simp [v3Lot3x5S0])) (by decide)
  have hb23 := hb_zero_of_stall (2, 3) (by simp [v3Lot3x5]) (2, 2) (hS0D (by simp [v3Lot3x5S0]))
    (layoutOfFinsets_x0_eq_one (by simp [v3Lot3x5S0])) (by decide)
  have hup := hhi' c₀ hc₀_mem; dsimp [c₀] at hup; rw [v3Lot3x5Canopy_nbr24_eq] at hup
  have hsum_b : ∑ k ∈ ({(1, 3), (1, 4), (2, 3), (2, 4)} : Finset (Fin 3 × Fin 5)), canopy'.b k =
      canopy'.b (2, 4) := by simp [hb13, hb14, hb23]
  have hb'_one : canopy'.b c₀ = 1 := by
    rcases (hbin' c₀ hc₀_mem).2 with h0 | h1
    · exfalso; dsimp [c₀] at h0; linarith
    · exact h1
  exact ⟨v3Lot3x5, v3Lot3x5Vars, f, C0, v3Lot3x5Canopy, canopy', c₀, hL, hmip, by linarith,
    ⟨(1, 3), Finset.mem_singleton_self _⟩, hC0_sub, hfixC, by linarith, by linarith, hc₀_mem,
    hb0, ha0, hunit, hlo, hhi, hspo, hreg,
    (GridLot.canopyBinary_def _ _).mpr hbin', hlo',
    (GridLot.canopyUpperBound_def _ _ _).mpr hhi', hspo', hreg', hb'_one⟩

end Papers.arxiv_2506_09961
