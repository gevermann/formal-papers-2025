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

public import Papers.arxiv_2506_09961.MultiTerminal
public import Papers.arxiv_2506_09961.TurnRestrictions

import Papers.arxiv_2506_09961.WitnessHelpers

import Mathlib.Tactic.Linarith

/-!
# Appendix B Non-Vacuity Witnesses (`sec:practical_considerations`, formerly Appendix A in `v1`)

This module constructs concrete non-degenerate finite `GridLot` witnesses (with `μ ≥ 2`, `ν ≥ 2`,
and positive parking capacity) for the practical extensions in Appendix B (*Practical
considerations*, `sec:practical_considerations`, formerly Appendix A in `v1`) of
`arXiv:2506.09961v3`:

1. **Two-way and one-way turn restrictions (`TurnRestrictions`)**:
   - `Papers.arxiv_2506_09961.appendixA_twoWayTurns_nonvacuous`: `5 × 6` admissible two-way lot
     with `δ = 2 > 1` and active `.se` corner `((1, 1), (2, 1), (1, 2))` satisfying
     `TwoWayMIPFeasible`, `TwoWayTurnCornerBlock`, `TwoWayTurnDiagonal`, and `TwoWayTurnSharp`
     with `stallCount = 2`.
   - `Papers.arxiv_2506_09961.appendixA_oneWayTurns_nonvacuous`: `4 × 5` admissible one-way lot
     with `δ = 2 > 1`, `ℓ = 2 > 1`, and active `90°` turn `(2, 1) → (2, 0) → (1, 0)` satisfying
     `OneWayMIPFeasible`, `OneWayOppositeOverlap`, `OneWayOppositeOverlapLit`, and
     `OneWaySharpTurn` with `stallCount = 2`.
   - `Papers.arxiv_2506_09961.appendixA_deltaHop_oppositeOverlap_nonvacuous`: explicit `δ`-hop
     footprint disjointness and opposite-overlap cell intersections on the `5 × 6` and `4 × 5` lots.
2. **Multiple entrances and exits (`MultiTerminal`)**:
   - `Papers.arxiv_2506_09961.appendixA_multiConnected_twoWay_nonvacuous`: connected
     multi-terminal two-way lot (`2 × 6`, `stallCount = 2`).
   - `Papers.arxiv_2506_09961.appendixA_multiConnected_oneWay_nonvacuous`: connected
     multi-terminal one-way lot (`4 × 3`, `stallCount = 4`).
   - `Papers.arxiv_2506_09961.appendixA_multiDisconnected_twoWay_nonvacuous`: disconnected
     multi-terminal two-way lot (`2 × 7`, `stallCount = 2`) where `MultiDisconnectedTwoWayVertexCut`
     holds while `TwoWayVertexCut` fails.
   - `Papers.arxiv_2506_09961.appendixA_multiDisconnected_oneWay_nonvacuous`: disconnected
     multi-terminal one-way lot (`2 × 5`, `stallCount = 2`) where `MultiDisconnectedOneWayCut`,
     `OneWayDummyEntranceCut`, and `OneWayDummyExitCut` hold while `OneWayDirectedConnected` fails.
-/

public section

namespace Papers.arxiv_2506_09961

open Finset Relation

/-! ### 1. Appendix B (`sec:practical_considerations`, formerly Appendix A) local helper lemmas -/

private lemma fixedMultiDrive_of_sub {μ ν : ℕ} (L : GridLot μ ν)
    (S0 S90 Sy entrances exits : Finset (Fin μ × Fin ν)) (hq : L.existingDrive = ∅)
    (hsub : entrances ∪ exits ⊆ Sy) :
    L.FixedMultiDrive (layoutOfFinsets S0 S90 Sy) entrances exits := by
  rw [GridLot.fixedMultiDrive_def]; intro u hu
  rw [hq, Finset.empty_union] at hu
  exact layoutOfFinsets_y_eq_one (hsub hu)

private lemma four_distinct_sum_y_le_three {μ ν : ℕ} (S0 S90 Sy : Finset (Fin μ × Fin ν))
    (hSy : Sy.card ≤ 3) {x₁ x₂ x₃ x₄ : Fin μ × Fin ν}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) :
    (layoutOfFinsets S0 S90 Sy).y x₁ + (layoutOfFinsets S0 S90 Sy).y x₂ +
      (layoutOfFinsets S0 S90 Sy).y x₃ + (layoutOfFinsets S0 S90 Sy).y x₄ ≤ 3 := by
  have hle1 := layoutOfFinsets_y_le_one S0 S90 Sy x₁
  have hle2 := layoutOfFinsets_y_le_one S0 S90 Sy x₂
  have hle3 := layoutOfFinsets_y_le_one S0 S90 Sy x₃
  have hle4 := layoutOfFinsets_y_le_one S0 S90 Sy x₄
  by_cases h1 : x₁ ∈ Sy
  · by_cases h2 : x₂ ∈ Sy
    · by_cases h3 : x₃ ∈ Sy
      · by_cases h4 : x₄ ∈ Sy
        · exfalso
          have hsub : ({x₁, x₂, x₃, x₄} : Finset (Fin μ × Fin ν)) ⊆ Sy :=
            Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h2,
              Finset.insert_subset_iff.mpr ⟨h3, Finset.singleton_subset_iff.mpr h4⟩⟩⟩
          have h4card : ({x₁, x₂, x₃, x₄} : Finset (Fin μ × Fin ν)).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
              Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
          have hc := Finset.card_le_card hsub; omega
        · linarith [layoutOfFinsets_y_eq_zero (S0 := S0) (S90 := S90) h4]
      · linarith [layoutOfFinsets_y_eq_zero (S0 := S0) (S90 := S90) h3]
    · linarith [layoutOfFinsets_y_eq_zero (S0 := S0) (S90 := S90) h2]
  · linarith [layoutOfFinsets_y_eq_zero (S0 := S0) (S90 := S90) h1]

/-! ### 2. Two-way and one-way turn-restriction witnesses -/

private def lot5x6 : GridLot 5 6 where
  parkWidth := 1; parkLength := 2; driveWidth := 2
  blocked := ∅; existingDrive := ∅; entrance := (1, 1); exit := (1, 1)

private def lot5x6S0 : Finset (Fin 5 × Fin 6) := {(1, 4), (2, 4)}
private def lot5x6Sy : Finset (Fin 5 × Fin 6) := {(1, 1), (2, 1), (1, 2)}
private def lot5x6Vars : LayoutAssignment 5 6 := layoutOfFinsets lot5x6S0 ∅ lot5x6Sy

private lemma lot5x6_turns_core :
    ∃ f : FlowAssignment 5 6,
      1 < lot5x6.driveWidth ∧ lot5x6.TwoWayAdmissible ∧
        lot5x6.TwoWayMIPFeasible lot5x6Vars f lot5x6.defaultBigM ∧
        lot5x6.twoWayTurnCorner .se (1, 1) = some ((1, 1), (2, 1), (1, 2)) ∧
        lot5x6Vars.y (1, 1) = 1 ∧ lot5x6Vars.y (2, 1) = 1 ∧ lot5x6Vars.y (1, 2) = 1 ∧
        lot5x6.TwoWayTurnCornerBlock lot5x6Vars ∧ lot5x6.TwoWayTurnDiagonal lot5x6Vars ∧
        lot5x6.TwoWayTurnSharp lot5x6Vars ∧ lot5x6.stallCount lot5x6Vars = 2 := by
  obtain ⟨hSyD, _, hL, hb, hsp, hacc, hfix, hstall⟩ := twoWayColGapConst_core lot5x6 lot5x6S0
    lot5x6Sy 4 (1, 2) rfl rfl rfl (by decide) (by decide) (by simp [lot5x6, lot5x6Sy])
    (by simp [lot5x6Sy]) (by dsimp [lot5x6]; decide) (by dsimp [lot5x6]; decide)
    (by decide) (by dsimp [lot5x6]; decide) (by dsimp [lot5x6]; decide)
  have he₁_adj : lot5x6.driveDigraph.Adj (2, 1) (1, 1) :=
    (adj_iff_adjCoords lot5x6 _ _).mpr
      ⟨hSyD (by simp [lot5x6Sy]), hSyD (by simp [lot5x6Sy]), Or.inr ⟨rfl, by decide⟩⟩
  have he₂_adj : lot5x6.driveDigraph.Adj (1, 2) (1, 1) :=
    (adj_iff_adjCoords lot5x6 _ _).mpr
      ⟨hSyD (by simp [lot5x6Sy]), hSyD (by simp [lot5x6Sy]), Or.inl ⟨rfl, by decide⟩⟩
  have hconn : lot5x6.EntranceConnected lot5x6Vars :=
    (GridLot.entranceConnected_def lot5x6 lot5x6Vars).mpr fun u hu ↦ by
      have huS := mem_Sy_of_active hu
      simp only [lot5x6Sy, Finset.mem_insert, Finset.mem_singleton] at huS
      rcases huS with rfl | rfl | rfl
      · exact ReflTransGen.refl
      · exact ReflTransGen.single (activeDriveDigraph_adj_of_layoutOfFinsets hSyD
          (mem_Sy_of_active hu) (by simp [lot5x6, lot5x6Sy]) he₁_adj)
      · exact ReflTransGen.single (activeDriveDigraph_adj_of_layoutOfFinsets hSyD
          (mem_Sy_of_active hu) (by simp [lot5x6, lot5x6Sy]) he₂_adj)
  have hentD : lot5x6.entrance ∈ lot5x6.validDrive := hSyD (by simp [lot5x6, lot5x6Sy])
  have hbc : lot5x6.TwoWayBranchCutFeasible lot5x6Vars :=
    (GridLot.twoWayBranchCutFeasible_def lot5x6 lot5x6Vars).mpr
      ⟨hsp, hacc, hfix, hb, (GridLot.twoWayVertexCut_iff_entranceConnected hentD hb hfix).mpr hconn⟩
  obtain ⟨f, hmip⟩ := (GridLot.twoWayBranchCutFeasible_iff_exists_flow hentD le_rfl).mpr hbc
  have hcorner : lot5x6.twoWayTurnCorner .se (1, 1) = some ((1, 1), (2, 1), (1, 2)) :=
    GridLot.twoWayTurnCorner_eq_some_iff.mpr ⟨rfl, hSyD (by simp [lot5x6Sy]),
      shiftCell?_eq_some_iff.mpr ⟨by decide, by decide⟩, hSyD (by simp [lot5x6Sy]),
      shiftCell?_eq_some_iff.mpr ⟨by decide, by decide⟩, hSyD (by simp [lot5x6Sy])⟩
  have hc3 : lot5x6Sy.card ≤ 3 := by decide
  have hcb : lot5x6.TwoWayTurnCornerBlock lot5x6Vars := by
    rw [GridLot.twoWayTurnCornerBlock_def]
    intro q a a₁ a₂ hc k hk l hl t ht _
    obtain ⟨_, _, h1, _, h2, _⟩ := GridLot.twoWayTurnCorner_eq_some_iff.mp hc
    obtain ⟨hr1, hc1⟩ := shiftCell?_eq_some_iff.mp h1
    obtain ⟨hr2, hc2⟩ := shiftCell?_eq_some_iff.mp h2
    obtain ⟨hrt, hct⟩ := shiftCell?_eq_some_iff.mp ht
    have hkl : 1 ≤ k ∧ 1 ≤ l := ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hl).1⟩
    cases q <;> simp at hr1 hc1 hr2 hc2 hrt hct <;>
      refine four_distinct_sum_y_le_three lot5x6S0 ∅ lot5x6Sy hc3 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (intro he; simp [Prod.ext_iff, Fin.ext_iff] at he; omega)
  have hsharp : lot5x6.TwoWayTurnSharp lot5x6Vars := by
    rw [GridLot.twoWayTurnSharp_def]
    intro q a a₁ a₂ hc t ht _
    obtain ⟨_, _, h1, _, h2, _⟩ := GridLot.twoWayTurnCorner_eq_some_iff.mp hc
    obtain ⟨hr1, hc1⟩ := shiftCell?_eq_some_iff.mp h1
    obtain ⟨hr2, hc2⟩ := shiftCell?_eq_some_iff.mp h2
    rcases ht with ht' | ht' <;>
      · obtain ⟨hrt, hct⟩ := shiftCell?_eq_some_iff.mp ht'
        cases q <;> simp at hr1 hc1 hr2 hc2 hrt hct <;>
          refine four_distinct_sum_y_le_three lot5x6S0 ∅ lot5x6Sy hc3 ?_ ?_ ?_ ?_ ?_ ?_ <;>
          (intro he; simp [Prod.ext_iff, Fin.ext_iff] at he; omega)
  have hc2 : lot5x6S0.card = 2 := by decide
  rw [hc2] at hstall
  exact ⟨f, by dsimp [lot5x6]; decide, hL, hmip, hcorner,
    layoutOfFinsets_y_eq_one (by simp [lot5x6Sy]), layoutOfFinsets_y_eq_one (by simp [lot5x6Sy]),
    layoutOfFinsets_y_eq_one (by simp [lot5x6Sy]), hcb,
    GridLot.twoWayTurnDiagonal_of_cornerBlock hcb, hsharp, hstall⟩

/-- Non-vacuity witness for Appendix B (`sec:practical_considerations`, formerly Appendix A in `v1`)
two-way turn restrictions: on a `5 × 6` admissible lot with `δ = 2 > 1` and an active `.se` corner
`((1, 1), (2, 1), (1, 2))`, `TwoWayMIPFeasible`, `TwoWayTurnCornerBlock`, `TwoWayTurnDiagonal`,
and `TwoWayTurnSharp` all hold simultaneously with positive parking capacity `stallCount = 2`. -/
theorem appendixA_twoWayTurns_nonvacuous :
    ∃ (L : GridLot 5 6) (vars : LayoutAssignment 5 6) (f : FlowAssignment 5 6),
      1 < L.driveWidth ∧ L.TwoWayAdmissible ∧ L.TwoWayMIPFeasible vars f L.defaultBigM ∧
        L.twoWayTurnCorner .se (1, 1) = some ((1, 1), (2, 1), (1, 2)) ∧
        vars.y (1, 1) = 1 ∧ vars.y (2, 1) = 1 ∧ vars.y (1, 2) = 1 ∧
        L.TwoWayTurnCornerBlock vars ∧ L.TwoWayTurnDiagonal vars ∧ L.TwoWayTurnSharp vars ∧
        L.stallCount vars = 2 := by
  obtain ⟨f, hd, hL, hmip, hc, hy1, hy2, hy3, hcb, hdiag, hsharp, hstall⟩ := lot5x6_turns_core
  exact ⟨lot5x6, lot5x6Vars, f, hd, hL, hmip, hc, hy1, hy2, hy3, hcb, hdiag, hsharp, hstall⟩

private def lot4x5 : GridLot 4 5 where
  parkWidth := 1; parkLength := 2; driveWidth := 2
  blocked := ∅; existingDrive := ∅; entrance := (1, 0); exit := (2, 1)

private def lot4x5S0 : Finset (Fin 4 × Fin 5) := {(2, 3), (3, 3)}
private def lot4x5V : Fin 3 → Fin 4 × Fin 5 := ![(1, 0), (2, 0), (2, 1)]
private def lot4x5Vars : LayoutAssignment 4 5 :=
  layoutOfFinsets lot4x5S0 ∅ (Finset.univ.image lot4x5V)

private lemma lot4x5_turns_core :
    1 < lot4x5.driveWidth ∧ 1 < lot4x5.parkLength ∧ lot4x5.OneWayAdmissible ∧
      (dirOfArcs (chainArcs lot4x5V)).dir ((2, 1), (2, 0)) = 1 ∧
      (dirOfArcs (chainArcs lot4x5V)).dir ((2, 0), (1, 0)) = 1 ∧
      lot4x5.OneWayMIPFeasible lot4x5Vars (chainFlowF lot4x5V) (chainFlowG lot4x5V)
        (dirOfArcs (chainArcs lot4x5V)) lot4x5.defaultBigM ∧
      lot4x5.OneWayOppositeOverlap (dirOfArcs (chainArcs lot4x5V)) ∧
      lot4x5.OneWayOppositeOverlapLit (dirOfArcs (chainArcs lot4x5V)) ∧
      lot4x5.OneWaySharpTurn (dirOfArcs (chainArcs lot4x5V)) ∧
      lot4x5.stallCount lot4x5Vars = 2 := by
  let A := chainArcs lot4x5V
  let z := dirOfArcs A
  have hv_inj : Function.Injective lot4x5V := by decide
  have hSyD_pre : Finset.univ.image lot4x5V ⊆ lot4x5.validDrive :=
    validDrive_of_decide rfl fun a ha ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
      fin_cases k <;> dsimp [lot4x5, lot4x5V] <;> decide
  have hM2 : (2 : ℝ) ≤ lot4x5.defaultBigM := by
    refine le_defaultBigM_of_card hSyD_pre (m := 2) ?_
    rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨hSyD, _, hL, hb, hsp, hfix, hconn, _, _, _, _, _, hstall⟩ :=
    oneWayChain_core lot4x5 (n := 2) (by decide) lot4x5S0 lot4x5V 3 rfl rfl rfl (by decide)
      (by decide) (by decide) rfl rfl hv_inj
      (fun k ↦ by fin_cases k <;> dsimp [lot4x5, lot4x5V] <;> decide)
      (by dsimp [lot4x5]; decide) (by decide)
      (fun k ↦ by fin_cases k <;> dsimp [lot4x5, lot4x5V] <;> decide)
      (fun i ↦ by fin_cases i <;> dsimp [lot4x5V] <;> decide) hM2
  have hacc : lot4x5.Accessible lot4x5Vars := accessible0_const lot4x5 lot4x5S0
    (Finset.univ.image lot4x5V) (2, 1) (Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩)
    (hSyD (Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩)) (by dsimp [lot4x5]; decide)
  have hov : lot4x5.OneWayOppositeOverlap z := by
    rw [GridLot.oneWayOppositeOverlap_def]
    intro a b hab
    obtain ⟨_, _, _, _, hcase | hcase⟩ := (GridLot.oppositeOverlapArcs_def lot4x5 a b).mp hab <;>
      · by_cases ha : a ∈ A
        · by_cases hb' : b ∈ A
          · exfalso
            obtain ⟨ia, _, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨ib, _, rfl⟩ := Finset.mem_image.mp hb'
            fin_cases ia <;> fin_cases ib <;> simp [lot4x5V] at hcase
          · linarith [dirOfArcs_eq_zero hb', dirOfArcs_le_one A a]
        · linarith [dirOfArcs_eq_zero ha, dirOfArcs_le_one A b]
  have hsharp : lot4x5.OneWaySharpTurn z := by
    rw [GridLot.oneWaySharpTurn_def]
    intro u₀ d₁ d₂ hperp k hk u w p q hu hw hp _ _ _ _
    obtain ⟨hu1, hu2⟩ := shiftCell?_eq_some_iff.mp hu
    obtain ⟨hw1, hw2⟩ := shiftCell?_eq_some_iff.mp hw
    obtain ⟨hp1, hp2⟩ := shiftCell?_eq_some_iff.mp hp
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hpu : (u, u₀) ≠ (p, q) := by
      cases d₁ <;> cases d₂ <;> simp [GridDir.isPerp_def] at hperp hu1 hu2 hp1 hp2 <;>
        intro heq <;> simp [Prod.ext_iff, Fin.ext_iff] at heq <;> omega
    have hpw : (u₀, w) ≠ (p, q) := by
      cases d₁ <;> cases d₂ <;> simp [GridDir.isPerp_def] at hperp hw1 hw2 hp1 hp2 <;>
        intro heq <;> simp [Prod.ext_iff, Fin.ext_iff] at heq <;> omega
    have huv_w : (u, u₀) ≠ (u₀, w) := by
      cases d₁ <;> simp at hu1 hu2 hw1 hw2 <;>
        intro heq <;> simp [Prod.ext_iff, Fin.ext_iff] at heq <;> omega
    by_cases h1 : (u, u₀) ∈ A
    · by_cases h2 : (u₀, w) ∈ A
      · by_cases h3 : (p, q) ∈ A
        · exfalso
          have hsub : ({(u, u₀), (u₀, w), (p, q)} : Finset _) ⊆ A :=
            Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr
              ⟨h2, Finset.singleton_subset_iff.mpr h3⟩⟩
          have hc3 : ({(u, u₀), (u₀, w), (p, q)} : Finset _).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [huv_w, hpu]), Finset.card_pair hpw]
          have hcA : A.card ≤ 2 := Finset.card_image_le.trans (by simp)
          linarith [Finset.card_le_card hsub]
        · linarith [dirOfArcs_eq_zero h3, dirOfArcs_le_one A (u, u₀), dirOfArcs_le_one A (u₀, w)]
      · linarith [dirOfArcs_eq_zero h2, dirOfArcs_le_one A (u, u₀), dirOfArcs_le_one A (p, q)]
    · linarith [dirOfArcs_eq_zero h1, dirOfArcs_le_one A (u₀, w), dirOfArcs_le_one A (p, q)]
  have hz1 : z.dir ((2, 1), (2, 0)) = 1 :=
    dirOfArcs_eq_one (mem_chainArcs.mpr ⟨1, rfl⟩)
  have hz2 : z.dir ((2, 0), (1, 0)) = 1 :=
    dirOfArcs_eq_one (mem_chainArcs.mpr ⟨0, rfl⟩)
  have hc2 : lot4x5S0.card = 2 := by decide
  rw [hc2] at hstall
  have hmip : lot4x5.OneWayMIPFeasible lot4x5Vars (chainFlowF lot4x5V) (chainFlowG lot4x5V)
      (dirOfArcs (chainArcs lot4x5V)) lot4x5.defaultBigM :=
    (GridLot.oneWayMIPFeasible_def lot4x5 lot4x5Vars _ _ _).mpr ⟨hsp, hacc, hconn, hfix, hb⟩
  exact ⟨by dsimp [lot4x5]; decide, by dsimp [lot4x5]; decide, hL, hz1, hz2,
    hmip, hov, GridLot.oneWayOppositeOverlapLit_of_oppositeOverlap hov, hsharp, hstall⟩

/-- Non-vacuity witness for Appendix B (`sec:practical_considerations`, formerly Appendix A in `v1`)
one-way turn restrictions: on a `4 × 5` admissible lot with `ω = 1`, `ℓ = 2`, `δ = 2` and an
active `90°` turn `(2, 1) → (2, 0) → (1, 0)`, `OneWayMIPFeasible`, `OneWayOppositeOverlap`,
`OneWayOppositeOverlapLit`, and `OneWaySharpTurn` all hold simultaneously with `stallCount = 2`. -/
theorem appendixA_oneWayTurns_nonvacuous :
    ∃ (L : GridLot 4 5) (vars : LayoutAssignment 4 5)
      (f g : FlowAssignment 4 5) (z : DirectionAssignment 4 5),
      1 < L.driveWidth ∧ 1 < L.parkLength ∧ L.OneWayAdmissible ∧
        z.dir ((2, 1), (2, 0)) = 1 ∧ z.dir ((2, 0), (1, 0)) = 1 ∧
        L.OneWayMIPFeasible vars f g z L.defaultBigM ∧
        L.OneWayOppositeOverlap z ∧ L.OneWayOppositeOverlapLit z ∧
        L.OneWaySharpTurn z ∧ L.stallCount vars = 2 := by
  obtain ⟨hd, hl, hL, hz1, hz2, hmip, hov, hovlit, hsharp, hstall⟩ := lot4x5_turns_core
  exact ⟨lot4x5, lot4x5Vars, chainFlowF lot4x5V, chainFlowG lot4x5V,
    dirOfArcs (chainArcs lot4x5V), hd, hl, hL, hz1, hz2, hmip, hov, hovlit, hsharp, hstall⟩

/-- Non-vacuity witness for Appendix B (`sec:practical_considerations`, formerly Appendix A in `v1`)
`δ`-hop disjointness (`disjoint_driveCells_of_reachable_twoWayDeltaHopDigraph`) and one-way
opposite-overlap geometry (`driveCells_inter_nonempty_of_oppositeOverlap`,
`oneWayOppositeOverlap_eq_zero_of_one`) on the turn-restricted `5 × 6` and `4 × 5` admissible lots
(`stallCount = 2` each). -/
theorem appendixA_deltaHop_oppositeOverlap_nonvacuous :
    (∃ (L : GridLot 5 6) (vars : LayoutAssignment 5 6) (f : FlowAssignment 5 6),
      1 < L.driveWidth ∧ L.TwoWayAdmissible ∧ L.TwoWayMIPFeasible vars f L.defaultBigM ∧
        L.twoWayDeltaHopDigraph.Adj (1, 1) (3, 1) ∧ L.twoWayDeltaHopDigraph.Adj (1, 1) (1, 3) ∧
        Disjoint (L.driveCells (3, 1)) (L.driveCells (1, 3)) ∧ L.stallCount vars = 2) ∧
    (∃ (L : GridLot 4 5) (vars : LayoutAssignment 4 5)
      (f g : FlowAssignment 4 5) (z : DirectionAssignment 4 5),
      1 < L.driveWidth ∧ L.OneWayAdmissible ∧ L.OneWayMIPFeasible vars f g z L.defaultBigM ∧
        L.OneWayOppositeOverlap z ∧
        L.OppositeOverlapArcs ((2, 1), (2, 0)) ((1, 0), (1, 1)) ∧
        (L.driveCells (2, 1) ∩ L.driveCells (2, 0) ∩ L.driveCells (1, 0) ∩
          L.driveCells (1, 1)).Nonempty ∧
        z.dir ((1, 0), (1, 1)) = 0 ∧ L.stallCount vars = 2) := by
  constructor
  · obtain ⟨f, hd, hL, hmip, _, _, _, _, _, _, _, hstall⟩ := lot5x6_turns_core
    have h11 : ((1, 1) : Fin 5 × Fin 6) ∈ lot5x6.validDrive :=
      mem_validDrive_rect rfl (by dsimp [lot5x6]; decide) (by dsimp [lot5x6]; decide)
    have h31 : ((3, 1) : Fin 5 × Fin 6) ∈ lot5x6.validDrive :=
      mem_validDrive_rect rfl (by dsimp [lot5x6]; decide) (by dsimp [lot5x6]; decide)
    have h13 : ((1, 3) : Fin 5 × Fin 6) ∈ lot5x6.validDrive :=
      mem_validDrive_rect rfl (by dsimp [lot5x6]; decide) (by dsimp [lot5x6]; decide)
    have ha1 : lot5x6.twoWayDeltaHopDigraph.Adj (1, 1) (3, 1) :=
      GridLot.twoWayDeltaHopDigraph_adj.mpr ⟨h11, h31, Or.inr ⟨rfl, Or.inl rfl⟩⟩
    have ha2 : lot5x6.twoWayDeltaHopDigraph.Adj (1, 1) (1, 3) :=
      GridLot.twoWayDeltaHopDigraph_adj.mpr ⟨h11, h13, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    have hdisj := GridLot.disjoint_driveCells_of_reachable_twoWayDeltaHopDigraph
      (ReflTransGen.single ha1) (ReflTransGen.single ha2) (by decide)
    exact ⟨lot5x6, lot5x6Vars, f, hd, hL, hmip, ha1, ha2, hdisj, hstall⟩
  · obtain ⟨hd, _, hL, hz1, _, hmip, hov, _, _, hstall⟩ := lot4x5_turns_core
    have h21 : ((2, 1) : Fin 4 × Fin 5) ∈ lot4x5.validDrive :=
      mem_validDrive_rect rfl (by dsimp [lot4x5]; decide) (by dsimp [lot4x5]; decide)
    have h20 : ((2, 0) : Fin 4 × Fin 5) ∈ lot4x5.validDrive :=
      mem_validDrive_rect rfl (by dsimp [lot4x5]; decide) (by dsimp [lot4x5]; decide)
    have h10 : ((1, 0) : Fin 4 × Fin 5) ∈ lot4x5.validDrive :=
      mem_validDrive_rect rfl (by dsimp [lot4x5]; decide) (by dsimp [lot4x5]; decide)
    have h11 : ((1, 1) : Fin 4 × Fin 5) ∈ lot4x5.validDrive :=
      mem_validDrive_rect rfl (by dsimp [lot4x5]; decide) (by dsimp [lot4x5]; decide)
    have ha1 : (((2, 1), (2, 0)) : (Fin 4 × Fin 5) × (Fin 4 × Fin 5)) ∈ lot4x5.gridArcs :=
      GridLot.mem_gridArcs.mpr ((adj_iff_adjCoords lot4x5 _ _).mpr ⟨h21, h20, Or.inl ⟨rfl,
        by decide⟩⟩)
    have ha2 : (((1, 0), (1, 1)) : (Fin 4 × Fin 5) × (Fin 4 × Fin 5)) ∈ lot4x5.gridArcs :=
      GridLot.mem_gridArcs.mpr ((adj_iff_adjCoords lot4x5 _ _).mpr ⟨h10, h11, Or.inl ⟨rfl,
        by decide⟩⟩)
    have hopp : lot4x5.OppositeOverlapArcs ((2, 1), (2, 0)) ((1, 0), (1, 1)) :=
      (GridLot.oppositeOverlapArcs_def lot4x5 _ _).mpr
        ⟨ha1, ha2, 1, Finset.mem_Icc.mpr (by dsimp [lot4x5]; decide),
          Or.inr ⟨rfl, rfl, rfl, rfl, Or.inr (by decide)⟩⟩
    have hbz := binaryDirection_ofArcs lot4x5 (chainArcs lot4x5V)
    have hinter := GridLot.driveCells_inter_nonempty_of_oppositeOverlap hopp
    have hz0 := GridLot.oneWayOppositeOverlap_eq_zero_of_one hbz hov hopp hz1
    exact ⟨lot4x5, lot4x5Vars, chainFlowF lot4x5V, chainFlowG lot4x5V,
      dirOfArcs (chainArcs lot4x5V), hd, hL, hmip, hov, hopp, hinter, hz0, hstall⟩

/-! ### 3. Connected and disconnected multi-terminal witnesses -/

/-- Non-vacuity witness for Appendix B (`sec:practical_considerations`, formerly Appendix A in `v1`)
connected multi-terminal two-way lots: on a `2 × 6` lot with two disjoint entrance/exit terminal
sets `entrances = {(0, 0), (0, 2)}` and `exits = {(0, 1)}`, `MultiConnectedTwoWay` holds with
`stallCount = 2`. -/
theorem appendixA_multiConnected_twoWay_nonvacuous :
    ∃ (L : GridLot 2 6) (vars : LayoutAssignment 2 6) (f : FlowAssignment 2 6)
      (entrances exits : Finset (Fin 2 × Fin 6)),
      L.TwoWayAdmissible ∧ 2 ≤ entrances.card ∧ Disjoint entrances exits ∧
        entrances ∪ exits ⊆ L.validDrive ∧
        L.MultiConnectedTwoWay vars f entrances exits L.defaultBigM ∧
        L.stallCount vars = 2 := by
  let L : GridLot 2 6 :=
    { parkWidth := 1, parkLength := 2, driveWidth := 2
      blocked := ∅, existingDrive := ∅, entrance := (0, 0), exit := (0, 1) }
  let S0 : Finset (Fin 2 × Fin 6) := {(0, 4), (1, 4)}
  let Sy : Finset (Fin 2 × Fin 6) := {(0, 0), (0, 1), (0, 2)}
  let entrances : Finset (Fin 2 × Fin 6) := {(0, 0), (0, 2)}
  let exits : Finset (Fin 2 × Fin 6) := {(0, 1)}
  let vars := layoutOfFinsets S0 ∅ Sy
  obtain ⟨hSyD, _, hL, hb, hsp, hacc, hfix2, hstall⟩ := twoWayColGapConst_core L S0 Sy 4 (0, 2)
    rfl rfl rfl (by decide) (by decide) (by simp [L, Sy]) (by simp [Sy])
    (by dsimp [L]; decide) (by dsimp [L]; decide) (by decide) (by dsimp [L]; decide)
    (by dsimp [L]; decide)
  have he₁_adj : L.driveDigraph.Adj (0, 2) (0, 1) :=
    (adj_iff_adjCoords L _ _).mpr ⟨hSyD (by simp [Sy]), hSyD (by simp [Sy]), Or.inl ⟨rfl,
      by decide⟩⟩
  have he₂_adj : L.driveDigraph.Adj (0, 1) (0, 0) :=
    (adj_iff_adjCoords L _ _).mpr ⟨hSyD (by simp [Sy]), hSyD (by simp [Sy]), Or.inl ⟨rfl,
      by decide⟩⟩
  have hent_conn : L.EntranceConnected vars := (GridLot.entranceConnected_def L vars).mpr
    fun u hu ↦ by
      have huS := mem_Sy_of_active hu
      simp only [Sy, Finset.mem_insert, Finset.mem_singleton] at huS
      rcases huS with rfl | rfl | rfl
      · exact ReflTransGen.refl
      · exact ReflTransGen.single (activeDriveDigraph_adj_of_layoutOfFinsets hSyD
          (mem_Sy_of_active hu) (by simp [L, Sy]) he₂_adj)
      · exact ReflTransGen.head (activeDriveDigraph_adj_of_layoutOfFinsets hSyD
          (mem_Sy_of_active hu) (by simp [Sy]) he₁_adj)
          (ReflTransGen.single (activeDriveDigraph_adj_of_layoutOfFinsets hSyD
            (by simp [Sy]) (by simp [L, Sy]) he₂_adj))
  have hentD : L.entrance ∈ L.validDrive := hSyD (by simp [L, Sy])
  obtain ⟨f, hconn⟩ :=
    (GridLot.twoWayConnectivity_exists_iff_entranceConnected hentD hb hfix2 le_rfl).mpr hent_conn
  have hsub : entrances ∪ exits ⊆ Sy := by decide
  have hc2 : S0.card = 2 := by decide
  exact ⟨L, vars, f, entrances, exits, hL, by decide, by decide, hsub.trans hSyD,
    (GridLot.multiConnectedTwoWay_def L vars f entrances exits L.defaultBigM).mpr
      ⟨hsp, hacc, hconn, fixedMultiDrive_of_sub L S0 ∅ Sy entrances exits rfl hsub, hb,
       by simp [L, entrances]⟩, by simpa [hc2] using hstall⟩

/-- Non-vacuity witness for Appendix B (`sec:practical_considerations`, formerly Appendix A in `v1`)
connected multi-terminal one-way lots: on a `4 × 3` lot with two entrances `{(0, 0), (1, 0)}` and
two exits `{(2, 0), (3, 0)}`, `MultiConnectedOneWay` holds with `stallCount = 4`. -/
theorem appendixA_multiConnected_oneWay_nonvacuous :
    ∃ (L : GridLot 4 3) (vars : LayoutAssignment 4 3)
      (f g : FlowAssignment 4 3) (z : DirectionAssignment 4 3)
      (entrances exits : Finset (Fin 4 × Fin 3)),
      L.OneWayAdmissible ∧ 2 ≤ entrances.card ∧ 2 ≤ exits.card ∧ Disjoint entrances exits ∧
        entrances ∪ exits ⊆ L.validDrive ∧
        L.MultiConnectedOneWay vars f g z entrances exits L.defaultBigM ∧
        L.stallCount vars = 4 := by
  let L : GridLot 4 3 :=
    { parkWidth := 1, parkLength := 2, driveWidth := 1
      blocked := ∅, existingDrive := ∅, entrance := (0, 0), exit := (3, 0) }
  let S0 : Finset (Fin 4 × Fin 3) := {(0, 1), (1, 1), (2, 1), (3, 1)}
  let v : Fin 4 → Fin 4 × Fin 3 := ![(0, 0), (1, 0), (2, 0), (3, 0)]
  let Sy : Finset (Fin 4 × Fin 3) := Finset.univ.image v
  let entrances : Finset (Fin 4 × Fin 3) := {(0, 0), (1, 0)}
  let exits : Finset (Fin 4 × Fin 3) := {(2, 0), (3, 0)}
  have hv_inj : Function.Injective v := by decide
  have hSyD_pre : Sy ⊆ L.validDrive := validDrive_of_decide rfl fun a ha ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha; fin_cases k <;> dsimp [L, v] <;> decide
  have hM3 : (3 : ℝ) ≤ L.defaultBigM := by
    refine le_defaultBigM_of_card hSyD_pre (m := 3) ?_
    rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨hSyD, _, hL, hb, hsp, _, hconn, _, _, _, _, _, hstall⟩ :=
    oneWayChain_core L (n := 3) (by decide) S0 v 1 rfl rfl rfl (by decide) (by decide) (by decide)
      rfl rfl hv_inj (fun k ↦ by fin_cases k <;> dsimp [L, v] <;> decide)
      (by dsimp [L]; decide) (by decide) (fun k ↦ by fin_cases k <;> dsimp [L, v] <;> decide)
      (fun i ↦ by fin_cases i <;> dsimp [v] <;> decide) hM3
  have hacc : L.Accessible (layoutOfFinsets S0 ∅ Sy) := accessible0_sameRow L S0 Sy 1 0
    (by decide) (by decide) rfl fun ⟨i, _⟩ _ ↦ by
      have hm : (i, (0 : Fin 3)) ∈ Sy := by
        fin_cases i <;> [exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩;
          exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩;
          exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩;
          exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩]
      exact ⟨hm, hSyD hm⟩
  have hsub : entrances ∪ exits ⊆ Sy := by
    intro u hu; simp only [entrances, exits, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hu
    rcases hu with (rfl | rfl) | (rfl | rfl)
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩
  have hc4 : S0.card = 4 := by decide
  exact ⟨L, _, _, _, _, entrances, exits, hL, by decide, by decide, by decide, hsub.trans hSyD,
    (GridLot.multiConnectedOneWay_def L _ _ _ _ entrances exits L.defaultBigM).mpr
      ⟨hsp, hacc, hconn, fixedMultiDrive_of_sub L S0 ∅ Sy entrances exits rfl hsub, hb,
       by dsimp [L]; simp [entrances], by dsimp [L]; simp [exits]⟩, by simpa [hc4] using hstall⟩

private def lot2x7 : GridLot 2 7 where
  parkWidth := 1; parkLength := 2; driveWidth := 2
  blocked := ∅; existingDrive := ∅; entrance := (0, 0); exit := (0, 0)

private def lot2x7S0 : Finset (Fin 2 × Fin 7) := {(0, 5), (1, 5)}
private def lot2x7Sy : Finset (Fin 2 × Fin 7) := {(0, 0), (0, 3)}
private def lot2x7Vars : LayoutAssignment 2 7 := layoutOfFinsets lot2x7S0 ∅ lot2x7Sy

private lemma lot2x7_multi_core :
    lot2x7Sy ⊆ lot2x7.validDrive ∧ lot2x7.TwoWayAdmissible ∧ lot2x7.SinglePurpose lot2x7Vars ∧
      lot2x7.Accessible lot2x7Vars ∧ lot2x7.BinaryLayout lot2x7Vars ∧
      ¬ lot2x7.TwoWayVertexCut lot2x7Vars ∧ lot2x7.stallCount lot2x7Vars = 2 := by
  obtain ⟨hSyD, _, hL, hb, hsp, hacc, hfix, hstall⟩ := twoWayColGapConst_core lot2x7 lot2x7S0
    lot2x7Sy 5 (0, 3) rfl rfl rfl (by decide) (by decide) (by simp [lot2x7, lot2x7Sy])
    (by simp [lot2x7Sy]) (by dsimp [lot2x7]; decide) (by dsimp [lot2x7]; decide)
    (by decide) (by dsimp [lot2x7]; decide) (by dsimp [lot2x7]; decide)
  have hentD : lot2x7.entrance ∈ lot2x7.validDrive := hSyD (by simp [lot2x7, lot2x7Sy])
  have hnot : ¬ lot2x7.TwoWayVertexCut lot2x7Vars := fun hcut ↦ by
    have hconn := (GridLot.twoWayVertexCut_iff_entranceConnected hentD hb hfix).mp hcut
    rw [GridLot.entranceConnected_def] at hconn
    have hp := hconn (0, 3) (GridLot.mem_activeDriveSet.mpr ⟨hSyD (by simp [lot2x7Sy]),
      layoutOfFinsets_y_eq_one (by simp [lot2x7Sy])⟩)
    rcases ReflTransGen.cases_head hp with heq | ⟨b, h, _⟩
    · exact absurd heq (by decide : ((0, 3) : Fin 2 × Fin 7) ≠ (0, 0))
    · obtain ⟨_, hb_act, hdig⟩ := GridLot.activeDriveDigraph_adj.mp h
      obtain ⟨_, _, hpadj⟩ := (adj_iff_adjCoords lot2x7 _ _).mp hdig
      rcases Finset.mem_insert.mp (mem_Sy_of_active hb_act) with rfl | hb'
      · simp at hpadj
      · obtain rfl := Finset.mem_singleton.mp hb'; simp at hpadj
  have hc2 : lot2x7S0.card = 2 := by decide
  rw [hc2] at hstall
  exact ⟨hSyD, hL, hsp, hacc, hb, hnot, hstall⟩

/-- Non-vacuity witness for Appendix B (`sec:practical_considerations`, formerly Appendix A in `v1`)
disconnected multi-terminal two-way lots: on a `2 × 7` lot with disjoint components anchored at
terminals `{(0, 0), (0, 3)}`, `SinglePurpose`, `Accessible`, `MultiDisconnectedTwoWayVertexCut`,
and `stallCount = 2` hold while ordinary single-entrance `TwoWayVertexCut` fails. -/
theorem appendixA_multiDisconnected_twoWay_nonvacuous :
    ∃ (L : GridLot 2 7) (vars : LayoutAssignment 2 7) (terminals : Finset (Fin 2 × Fin 7)),
      L.TwoWayAdmissible ∧ 2 ≤ terminals.card ∧ L.entrance ∈ terminals ∧
        terminals ⊆ L.validDrive ∧ L.SinglePurpose vars ∧ L.Accessible vars ∧
        L.BinaryLayout vars ∧ L.MultiDisconnectedTwoWayVertexCut vars terminals ∧
        ¬ L.TwoWayVertexCut vars ∧ L.stallCount vars = 2 := by
  obtain ⟨hSyD, hL, hsp, hacc, hb, hnot, hstall⟩ := lot2x7_multi_core
  have hequiv := GridLot.multiTwoWayDummyVertexCut_iff_exists_terminal_path hSyD
    (by dsimp [lot2x7]; simp [lot2x7Sy]) hb (fun _ ht ↦ layoutOfFinsets_y_eq_one ht)
  have hreach : ∀ u ∈ lot2x7.activeDriveSet lot2x7Vars,
      ∃ t ∈ lot2x7Sy, ReflTransGen (lot2x7.activeDriveDigraph lot2x7Vars).Adj u t := fun u hu ↦
    ⟨u, mem_Sy_of_active hu, ReflTransGen.refl⟩
  exact ⟨lot2x7, lot2x7Vars, lot2x7Sy, hL, by decide, by dsimp [lot2x7]; simp [lot2x7Sy], hSyD,
    hsp, hacc, hb, hequiv.1.mpr (hequiv.2.mpr hreach), hnot, hstall⟩

/-- Non-vacuity witness for Appendix B (`sec:practical_considerations`, formerly Appendix A in `v1`)
disconnected multi-terminal one-way lots: on a `2 × 5` lot (`ω = 1`, `ℓ = 2`, `δ = 1`) with two
disjoint one-way lanes `(1, 0) → (0, 0)` and `(1, 2) → (0, 2)`, `SinglePurpose`, `Accessible`,
`FixedMultiDrive`, `MultiDisconnectedOneWayCut`, `OneWayDummyEntranceCut`, `OneWayDummyExitCut`,
and `stallCount = 2` all hold while single-terminal `OneWayDirectedConnected` fails. -/
theorem appendixA_multiDisconnected_oneWay_nonvacuous :
    ∃ (L : GridLot 2 5) (vars : LayoutAssignment 2 5) (z : DirectionAssignment 2 5)
      (entrances exits : Finset (Fin 2 × Fin 5)),
      L.OneWayAdmissible ∧ 2 ≤ entrances.card ∧ 2 ≤ exits.card ∧ Disjoint entrances exits ∧
        entrances ∪ exits ⊆ L.validDrive ∧ L.SinglePurpose vars ∧ L.Accessible vars ∧
        L.FixedMultiDrive vars entrances exits ∧ L.BinaryLayout vars ∧ L.BinaryDirection z ∧
        L.OneWayDirectionTail vars z ∧ L.OneWayDirectionHead vars z ∧ L.OneWayAntiParallel z ∧
        L.MultiDisconnectedOneWayCut vars entrances exits z ∧
        L.OneWayDummyEntranceCut vars entrances z ∧ L.OneWayDummyExitCut vars exits z ∧
        ¬ L.OneWayDirectedConnected vars z ∧ L.stallCount vars = 2 := by
  let L : GridLot 2 5 :=
    { parkWidth := 1, parkLength := 2, driveWidth := 1
      blocked := ∅, existingDrive := ∅, entrance := (0, 0), exit := (1, 0) }
  let S0 : Finset (Fin 2 × Fin 5) := {(0, 3), (1, 3)}
  let entrances : Finset (Fin 2 × Fin 5) := {(0, 0), (0, 2)}
  let exits : Finset (Fin 2 × Fin 5) := {(1, 0), (1, 2)}
  let Sy : Finset (Fin 2 × Fin 5) := {(0, 0), (1, 0), (0, 2), (1, 2)}
  let e₁ : (Fin 2 × Fin 5) × (Fin 2 × Fin 5) := ((1, 0), (0, 0))
  let e₂ : (Fin 2 × Fin 5) × (Fin 2 × Fin 5) := ((1, 2), (0, 2))
  let A : Finset ((Fin 2 × Fin 5) × (Fin 2 × Fin 5)) := {e₁, e₂}
  let vars := layoutOfFinsets S0 ∅ Sy
  let z := dirOfArcs A
  obtain ⟨hSyD, hS0D, hL, hb⟩ := oneWaySetup L S0 Sy rfl rfl
    (by dsimp [L]; decide) (by dsimp [L]; decide) (by dsimp [L]; decide)
  have hbz : L.BinaryDirection z := binaryDirection_ofArcs L A
  have hsp : L.SinglePurpose vars :=
    singlePurpose0_of_colGap L S0 Sy 3 rfl (by decide) (by dsimp [L]; decide)
  have hacc : L.Accessible vars := accessible0_sameRow L S0 Sy 3 2 (by decide)
    (forall_mem_pair rfl rfl) rfl
    (forall_mem_pair ⟨by simp [Sy], hSyD (by simp [Sy])⟩ ⟨by simp [Sy], hSyD (by simp [Sy])⟩)
  have hsub : entrances ∪ exits ⊆ Sy := by decide
  have hent_sub : entrances ⊆ L.validDrive :=
    Finset.Subset.trans Finset.subset_union_left (hsub.trans hSyD)
  have hexit_sub : exits ⊆ L.validDrive :=
    Finset.Subset.trans Finset.subset_union_right (hsub.trans hSyD)
  have he₁_dig : L.driveDigraph.Adj (1, 0) (0, 0) :=
    (adj_iff_adjCoords L _ _).mpr ⟨hSyD (by simp [Sy]), hSyD (by simp [Sy]), Or.inr ⟨rfl,
      by decide⟩⟩
  have he₂_dig : L.driveDigraph.Adj (1, 2) (0, 2) :=
    (adj_iff_adjCoords L _ _).mpr ⟨hSyD (by simp [Sy]), hSyD (by simp [Sy]), Or.inr ⟨rfl,
      by decide⟩⟩
  have hth := dirTailHeadAnti_ofArcs L S0 ∅ Sy A
    (forall_mem_pair (by simp [e₁, Sy]) (by simp [e₂, Sy]))
    (forall_mem_pair (by simp [e₁, Sy]) (by simp [e₂, Sy]))
    (forall_mem_pair (by simp [A, e₁, e₂]) (by simp [A, e₁, e₂]))
  have hreach : ∀ u ∈ L.activeDriveSet vars,
      (∃ e ∈ entrances, ReflTransGen (L.zActiveDigraph z).Adj u e) ∧
        (∃ x ∈ exits, ReflTransGen (L.zActiveDigraph z).Adj x u) := fun u hu ↦ by
    have hz1 : (L.zActiveDigraph z).Adj (1, 0) (0, 0) :=
      zActiveDigraph_adj_of_dirOfArcs he₁_dig (by simp [A, e₁])
    have hz2 : (L.zActiveDigraph z).Adj (1, 2) (0, 2) :=
      zActiveDigraph_adj_of_dirOfArcs he₂_dig (by simp [A, e₂])
    have huS := mem_Sy_of_active hu
    simp only [Sy, Finset.mem_insert, Finset.mem_singleton] at huS
    rcases huS with rfl | rfl | rfl | rfl
    · exact ⟨⟨(0, 0), by simp [entrances], ReflTransGen.refl⟩,
        ⟨(1, 0), by simp [exits], ReflTransGen.single hz1⟩⟩
    · exact ⟨⟨(0, 0), by simp [entrances], ReflTransGen.single hz1⟩,
        ⟨(1, 0), by simp [exits], ReflTransGen.refl⟩⟩
    · exact ⟨⟨(0, 2), by simp [entrances], ReflTransGen.refl⟩,
        ⟨(1, 2), by simp [exits], ReflTransGen.single hz2⟩⟩
    · exact ⟨⟨(0, 2), by simp [entrances], ReflTransGen.single hz2⟩,
        ⟨(1, 2), by simp [exits], ReflTransGen.refl⟩⟩
  have hmcut := (GridLot.multiOneWayDummy_connected_iff_exists_original hent_sub hexit_sub
    (by dsimp [L]; simp [entrances]) (by dsimp [L]; simp [exits]) hb hbz).1.mpr hreach
  have hdum := (GridLot.multiOneWayDummyCuts_iff_exists_original hent_sub hexit_sub
    (by dsimp [L]; simp [entrances]) (by dsimp [L]; simp [exits]) hb hbz).1.mpr hreach
  have hnot_dir : ¬ L.OneWayDirectedConnected vars z := fun hdir ↦ by
    rw [GridLot.oneWayDirectedConnected_def] at hdir
    have hp := (hdir (0, 2) (GridLot.mem_activeDriveSet.mpr
      ⟨hSyD (by simp [Sy]), layoutOfFinsets_y_eq_one (by simp [Sy])⟩)).1
    rcases ReflTransGen.cases_head hp with heq | ⟨_, h, _⟩
    · exact absurd heq (by decide : ((0, 2) : Fin 2 × Fin 5) ≠ (0, 0))
    · rcases Finset.mem_insert.mp (mem_A_of_zActive h) with hm | hm
      · simp only [e₁, Prod.mk.injEq] at hm; exact absurd hm.1 (by decide)
      · have hm' := Finset.mem_singleton.mp hm
        simp only [e₂, Prod.mk.injEq] at hm'; exact absurd hm'.1 (by decide)
  have hc2 : S0.card = 2 := by decide
  exact ⟨L, vars, z, entrances, exits, hL, by decide, by decide, by decide, hsub.trans hSyD,
    hsp, hacc, fixedMultiDrive_of_sub L S0 ∅ Sy entrances exits rfl hsub, hb, hbz, hth.1,
    hth.2.1, hth.2.2, hmcut, hdum.1, hdum.2, hnot_dir,
    by simpa [hc2] using stallCount_of_finsets0 L S0 Sy hS0D⟩

end Papers.arxiv_2506_09961
