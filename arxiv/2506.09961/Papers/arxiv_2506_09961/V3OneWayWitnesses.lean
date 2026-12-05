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

public import Papers.arxiv_2506_09961.BendersOneWayEquiv
public import Papers.arxiv_2506_09961.ObstaclePlacement

import Papers.arxiv_2506_09961.WitnessHelpers
import Mathlib.Tactic.Linarith

/-!
# Finite Witnesses and Counterexamples for `v3` One-Way Theorem 2, Appendix A, and Appendix B

Concrete finite-grid witnesses and verified counterexamples for `arXiv:2506.09961v3`
(`theorem2_literalOneWayEquiv_false`, `theorem2_literalOneWayEquiv_branchingExit_false`,
`bendersOneWay_nonvacuous`, `appendixA_oneWayLiteralDual_weakDuality_fails`,
`appendixA_oneWayCorrectedDual_not_in_cone_F1F2F3`, and
`appendixB_obstacleDisagg_fails_singlePurposeZero`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2506_09961

open Finset Relation TauCeti
open Combinatorics.Grid

private lemma oneWayDeadEndZeroLit_of_rect {μ ν : ℕ} (L : GridLot μ ν)
    (hμ : 2 ≤ μ) (hν : 2 ≤ ν) (hb : L.blocked = ∅) (hdw : L.driveWidth = 1)
    (vars : LayoutAssignment μ ν) : L.OneWayDeadEndZeroLit vars := by
  rw [GridLot.oneWayDeadEndZeroLit_def]; intro ⟨r, c⟩ _ hcard1; exfalso
  let r' : Fin μ := ⟨if r.1 = 0 then 1 else r.1 - 1, by split_ifs <;> omega⟩
  let c' : Fin ν := ⟨if c.1 = 0 then 1 else c.1 - 1, by split_ifs <;> omega⟩
  have hrD : (r, c) ∈ L.validDrive := mem_validDrive_rect hb (by dsimp; omega) (by dsimp; omega)
  have h1D : (r', c) ∈ L.validDrive :=
    mem_validDrive_rect hb (by dsimp [r']; split_ifs <;> omega) (by dsimp; omega)
  have h2D : (r, c') ∈ L.validDrive :=
    mem_validDrive_rect hb (by dsimp; omega) (by dsimp [c']; split_ifs <;> omega)
  have hv1 : (r', c) ∈ L.driveAdjSet (r, c) := GridLot.mem_driveAdjSet.mpr <|
    (adj_iff_adjCoords L _ _).mpr ⟨hrD, h1D, Or.inr ⟨rfl, by dsimp [r']; split_ifs <;> omega⟩⟩
  have hv2 : (r, c') ∈ L.driveAdjSet (r, c) := GridLot.mem_driveAdjSet.mpr <|
    (adj_iff_adjCoords L _ _).mpr ⟨hrD, h2D, Or.inl ⟨rfl, by dsimp [c']; split_ifs <;> omega⟩⟩
  have hne : (r', c) ≠ (r, c') := fun h ↦ by
    have h1 := congrArg (fun p : Fin μ × Fin ν ↦ (p.1 : ℕ)) h
    dsimp [r'] at h1; split_ifs at h1 <;> omega
  have hle := Finset.card_le_card (forall_mem_pair hv1 hv2)
  rw [Finset.card_pair hne, hcard1] at hle; omega

private lemma oneWayPartition_singleton {μ ν : ℕ} {L : GridLot μ ν} {u : Fin μ × Fin ν}
    (hu : u ∈ L.validDrive) : L.IsOneWayPartition u {u} := by
  rw [GridLot.isOneWayPartition_def, GridLot.stronglyConnectedOn_def]
  exact ⟨Finset.singleton_subset_iff.mpr hu, Finset.mem_singleton_self _,
    fun a ha b hb ↦ by rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]⟩

private lemma oneWayCCC_vi_ub_of_dir {μ ν : ℕ} {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} (hent : L.entrance ∈ L.validDrive)
    (hexit : L.exit ∈ L.validDrive) (hw : 0 < L.driveWidth) (hsp : L.SinglePurpose vars)
    (hacc : L.Accessible vars) (hzt : L.OneWayDirectionTail vars z)
    (hzh : L.OneWayDirectionHead vars z) (hanti : L.OneWayAntiParallel z)
    (hfix : L.FixedOneWayDrive vars) (hbz : L.BinaryDirection z) (hb : L.BinaryLayout vars)
    (hdir : L.OneWayDirectedConnected vars z) :
    L.OneWayCCCFeasible vars z ∧ L.OneWayDeadEndZero vars ∧ L.OneWayAtLeastTwoNeighbors vars ∧
      L.OneWayOutflowCount vars z ∧ L.OneWayInflowCount vars z ∧
      ∃ f g : FlowAssignment μ ν, L.OneWayMIPUBFeasible vars f g z L.defaultBigM := by
  obtain ⟨h1, h2⟩ := (GridLot.oneWayEdgeCuts_iff_directedConnected hent hexit hb hbz).mpr hdir
  have hbc : L.OneWayBranchCutFeasible vars z := (GridLot.oneWayBranchCutFeasible_def L vars z).mpr
    ⟨hsp, hacc, hzt, hzh, hanti, hfix, hbz, hb, h1, h2⟩
  have hccc := (GridLot.oneWayCCCFeasible_iff_branchCutFeasible hw).mpr hbc
  have hvi := GridLot.oneWay_validInequalities_of_branchCut hent hexit hbc.toLit
  exact ⟨hccc, hvi.1, hvi.2.1, hvi.2.2.1, hvi.2.2.2,
    (GridLot.theorem2_oneWayFlowUB_iff_oneWayCCC hent hexit hw le_rfl).mpr hccc⟩

/-! ### 1. Case-2 counterexamples to literal Theorem 2 (`F^{CCC}_{1W} ↔ F^{flow}_{1W}`) -/

private def v3CycleLot2x4 : GridLot 2 4 where
  parkWidth := 1; parkLength := 2; driveWidth := 1
  blocked := ∅; existingDrive := ∅; entrance := (0, 0); exit := (1, 1)
private def v3CycleS0 : Finset (Fin 2 × Fin 4) := {(0, 2), (1, 2)}
private def v3CycleV : Fin 4 → Fin 2 × Fin 4 := ![(0, 0), (1, 0), (1, 1), (0, 1)]
private def v3CycleSy : Finset (Fin 2 × Fin 4) := Finset.univ.image v3CycleV
private def v3CycleA : Finset ((Fin 2 × Fin 4) × (Fin 2 × Fin 4)) :=
  insert ((0, 0), (0, 1)) (chainArcs v3CycleV)
private def v3CycleVars : LayoutAssignment 2 4 := layoutOfFinsets v3CycleS0 ∅ v3CycleSy
private def v3CycleZ : DirectionAssignment 2 4 := dirOfArcs v3CycleA

/-- Counterexample to literal Theorem 2 (`F^{CCC}_{1W} ↔ F^{flow}_{1W}`): on an admissible `2 × 4`
one-way lot, a 4-cycle through `entrance = (0, 0)` and `exit = (1, 1)` satisfies
`OneWayCCCFeasible`, `(40)–(43)`, and `OneWayMIPUBFeasible`, while activating `(entrance, (0, 1))`
and admitting no `OneWayMIPFeasible` flow pair `(f, g)`. -/
theorem theorem2_literalOneWayEquiv_false :
    ∃ (L : GridLot 2 4) (vars : LayoutAssignment 2 4) (z : DirectionAssignment 2 4)
      (v : Fin 2 × Fin 4),
      L.OneWayAdmissible ∧ 1 ≤ L.stallCount vars ∧ L.OneWayCCCFeasible vars z ∧
        L.OneWayDeadEndZero vars ∧ L.OneWayDeadEndZeroLit vars ∧
        L.OneWayAtLeastTwoNeighbors vars ∧ L.OneWayOutflowCount vars z ∧
        L.OneWayInflowCount vars z ∧
        (∃ f g : FlowAssignment 2 4, L.OneWayMIPUBFeasible vars f g z L.defaultBigM) ∧
        v ∈ L.driveAdjSet L.entrance ∧ z.dir (L.entrance, v) = 1 ∧
        ∀ M : ℝ, ¬ ∃ f g : FlowAssignment 2 4, L.OneWayMIPFeasible vars f g z M := by
  have hvD : ∀ k : Fin 4, v3CycleV k ∈ v3CycleLot2x4.validDrive := fun k ↦
    mem_validDrive_rect rfl (by fin_cases k <;> decide) (by fin_cases k <;> decide)
  have hS0D : v3CycleS0 ⊆ v3CycleLot2x4.validPark0 :=
    validPark0_of_decide rfl (forall_mem_pair (by decide) (by decide))
  have hentD := hvD 0; have hexitD := hvD 2
  have hL : v3CycleLot2x4.OneWayAdmissible := (GridLot.oneWayAdmissible_def v3CycleLot2x4).mpr
    ⟨by decide, by decide, by decide, by decide, hentD, hexitD, by simp [v3CycleLot2x4]⟩
  have hsp := singlePurpose0_of_colGap v3CycleLot2x4 v3CycleS0 v3CycleSy 2 rfl
    (forall_mem_pair rfl rfl) fun d hd ↦
      let ⟨k, _, hk⟩ := Finset.mem_image.mp hd; hk ▸ by fin_cases k <;> decide
  have hacc := accessible0_sameRow v3CycleLot2x4 v3CycleS0 v3CycleSy 2 1 (by decide)
    (forall_mem_pair rfl rfl) rfl <| forall_mem_pair
      ⟨Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩, hvD 3⟩
      ⟨Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩, hvD 2⟩
  have hfix := fixedOneWayDrive_empty v3CycleLot2x4 v3CycleS0 ∅ v3CycleSy rfl
    (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
    (Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩)
  have hth := dirTailHeadAnti_ofArcs v3CycleLot2x4 v3CycleS0 ∅ v3CycleSy v3CycleA
    (fun e he ↦ by
      rcases Finset.mem_insert.mp he with rfl | hc
      · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      · obtain ⟨i, rfl⟩ := mem_chainArcs.mp hc
        exact Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, rfl⟩)
    (fun e he ↦ by
      rcases Finset.mem_insert.mp he with rfl | hc
      · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩
      · obtain ⟨i, rfl⟩ := mem_chainArcs.mp hc
        exact Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, rfl⟩)
    (fun e he hsw ↦ by
      rcases Finset.mem_insert.mp he with rfl | hc <;>
        rcases Finset.mem_insert.mp hsw with h0 | hc'
      · exact absurd h0 (by decide)
      · obtain ⟨j, hj⟩ := mem_chainArcs.mp hc'; fin_cases j <;> exact absurd hj (by decide)
      · obtain ⟨i, rfl⟩ := mem_chainArcs.mp hc; fin_cases i <;> exact absurd h0 (by decide)
      · obtain ⟨i, rfl⟩ := mem_chainArcs.mp hc; obtain ⟨j, hj⟩ := mem_chainArcs.mp hc'
        fin_cases i <;> fin_cases j <;> exact absurd hj (by decide))
  have hz_step : ∀ i : Fin 3, (v3CycleLot2x4.zActiveDigraph v3CycleZ).Adj
      (v3CycleV i.succ) (v3CycleV i.castSucc) := fun i ↦ zActiveDigraph_adj_of_dirOfArcs
    ((adj_iff_adjCoords v3CycleLot2x4 _ _).mpr ⟨hvD i.succ, hvD i.castSucc,
      by fin_cases i <;> decide⟩) (Finset.mem_insert_of_mem (mem_chainArcs.mpr ⟨i, rfl⟩))
  have hz03 : (v3CycleLot2x4.zActiveDigraph v3CycleZ).Adj (v3CycleV 0) (v3CycleV 3) :=
    zActiveDigraph_adj_of_dirOfArcs
      ((adj_iff_adjCoords v3CycleLot2x4 _ _).mpr ⟨hvD 0, hvD 3, Or.inl ⟨rfl, by decide⟩⟩)
      (Finset.mem_insert_self _ _)
  have hdir : v3CycleLot2x4.OneWayDirectedConnected v3CycleVars v3CycleZ :=
    (GridLot.oneWayDirectedConnected_def v3CycleLot2x4 v3CycleVars v3CycleZ).mpr fun u hu ↦ by
      have p10 := ReflTransGen.single (hz_step 0); have p20 := ReflTransGen.head (hz_step 1) p10
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (mem_Sy_of_active hu); fin_cases k
      · exact ⟨ReflTransGen.refl, p20⟩
      · exact ⟨p10, ReflTransGen.single (hz_step 1)⟩
      · exact ⟨p20, ReflTransGen.refl⟩
      · exact ⟨ReflTransGen.head (hz_step 2) p20, ReflTransGen.tail p20 hz03⟩
  obtain ⟨hccc, hd37, hd38, hd39, hd40, hub⟩ := oneWayCCC_vi_ub_of_dir hentD hexitD (by decide)
    hsp hacc hth.1 hth.2.1 hth.2.2 hfix (binaryDirection_ofArcs v3CycleLot2x4 v3CycleA)
    (binaryLayout_of_finsets v3CycleLot2x4 v3CycleS0 ∅ v3CycleSy) hdir
  have hstall : v3CycleLot2x4.stallCount v3CycleVars = 2 := by
    change v3CycleLot2x4.stallCount (layoutOfFinsets v3CycleS0 ∅ v3CycleSy) = 2
    rw [stallCount_of_finsets0 v3CycleLot2x4 v3CycleS0 v3CycleSy hS0D,
      show v3CycleS0.card = 2 by decide]; norm_num
  have h01_mem : (0, 1) ∈ v3CycleLot2x4.driveAdjSet v3CycleLot2x4.entrance :=
    GridLot.mem_driveAdjSet.mpr
      ((adj_iff_adjCoords v3CycleLot2x4 _ _).mpr ⟨hvD 0, hvD 3, Or.inl ⟨rfl, by decide⟩⟩)
  refine ⟨v3CycleLot2x4, v3CycleVars, v3CycleZ, (0, 1), hL, by linarith, hccc, hd37,
    oneWayDeadEndZeroLit_of_rect v3CycleLot2x4 (by decide) (by decide) rfl rfl v3CycleVars,
    hd38, hd39, hd40, hub, h01_mem, dirOfArcs_eq_one (Finset.mem_insert_self _ _),
    fun M ⟨f, g, hmip⟩ ↦ ?_⟩
  obtain ⟨-, -, hconn, -, -⟩ := (v3CycleLot2x4.oneWayMIPFeasible_def _ _ _ _ _).mp hmip
  have hz0 := (GridLot.outflow_entrance_dir_eq_zero hentD hfix hconn (0, 1) h01_mem).2.1
  have hz1 : v3CycleZ.dir (v3CycleLot2x4.entrance, (0, 1)) = 1 :=
    dirOfArcs_eq_one (Finset.mem_insert_self _ _)
  linarith

private def v3BranchLot3x4 : GridLot 3 4 where
  parkWidth := 1; parkLength := 2; driveWidth := 1
  blocked := ∅; existingDrive := ∅; entrance := (1, 2); exit := (1, 0)
private def v3BranchS0 : Finset (Fin 3 × Fin 4) := {(0, 2), (2, 2)}
private def v3BranchV : Fin 7 → Fin 3 × Fin 4 :=
  ![(1, 0), (0, 0), (2, 0), (0, 1), (2, 1), (1, 1), (1, 2)]
private def v3BranchSy : Finset (Fin 3 × Fin 4) := Finset.univ.image v3BranchV
private def v3BranchEs : Fin 7 → (Fin 3 × Fin 4) × (Fin 3 × Fin 4) :=
  ![((1, 0), (0, 0)), ((1, 0), (2, 0)), ((0, 0), (0, 1)), ((2, 0), (2, 1)),
    ((0, 1), (1, 1)), ((2, 1), (1, 1)), ((1, 1), (1, 2))]
private def v3BranchA : Finset ((Fin 3 × Fin 4) × (Fin 3 × Fin 4)) := Finset.univ.image v3BranchEs
private def v3BranchVars : LayoutAssignment 3 4 := layoutOfFinsets v3BranchS0 ∅ v3BranchSy
private def v3BranchZ : DirectionAssignment 3 4 := dirOfArcs v3BranchA
private lemma v3Branch_es_mem (i : Fin 7) : v3BranchEs i ∈ v3BranchA :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

/-- Second independent counterexample to literal Theorem 2 (`F^{CCC}_{1W} ↔ F^{flow}_{1W}`): on
an admissible `3 × 4` lot, a diamond orientation from `exit = (1, 0)` to `entrance = (1, 2)`
satisfies `OneWayCCCFeasible`, `(40)–(43)`, and `OneWayMIPUBFeasible`, with vanishing terminal
boundary arcs and `in_dir_entrance ≤ 1`, yet splits out of `exit` with degree `2`, violating
`out_dir_exit_le_one` and admitting no `OneWayMIPFeasible` flow pair `(f, g)`. -/
theorem theorem2_literalOneWayEquiv_branchingExit_false :
    ∃ (L : GridLot 3 4) (vars : LayoutAssignment 3 4) (z : DirectionAssignment 3 4),
      L.OneWayAdmissible ∧ 1 ≤ L.stallCount vars ∧ L.OneWayCCCFeasible vars z ∧
        L.OneWayDeadEndZero vars ∧ L.OneWayDeadEndZeroLit vars ∧
        L.OneWayAtLeastTwoNeighbors vars ∧ L.OneWayOutflowCount vars z ∧
        L.OneWayInflowCount vars z ∧
        (∃ f g : FlowAssignment 3 4, L.OneWayMIPUBFeasible vars f g z L.defaultBigM) ∧
        (∀ v : Fin 3 × Fin 4, z.dir (L.entrance, v) = 0) ∧
        (∀ u : Fin 3 × Fin 4, z.dir (u, L.exit) = 0) ∧
        ∑ u ∈ L.driveInAdjSet L.entrance, z.dir (u, L.entrance) ≤ 1 ∧
        2 ≤ ∑ v ∈ L.driveAdjSet L.exit, z.dir (L.exit, v) ∧
        ∀ M : ℝ, ¬ ∃ f g : FlowAssignment 3 4, L.OneWayMIPFeasible vars f g z M := by
  have hvD : ∀ k : Fin 7, v3BranchV k ∈ v3BranchLot3x4.validDrive := fun k ↦
    mem_validDrive_rect rfl (by fin_cases k <;> decide) (by fin_cases k <;> decide)
  have hS0D : v3BranchS0 ⊆ v3BranchLot3x4.validPark0 :=
    validPark0_of_decide rfl (forall_mem_pair (by decide) (by decide))
  have hentD := hvD 6; have hexitD := hvD 0
  have hL : v3BranchLot3x4.OneWayAdmissible := (GridLot.oneWayAdmissible_def v3BranchLot3x4).mpr
    ⟨by decide, by decide, by decide, by decide, hentD, hexitD, by simp [v3BranchLot3x4]⟩
  have hsp : v3BranchLot3x4.SinglePurpose v3BranchVars := singlePurpose0_of_disjoint
    v3BranchLot3x4 v3BranchS0 v3BranchSy
    (fun a ha b hb' hab ↦ by
      simp only [v3BranchS0, Finset.mem_insert, Finset.mem_singleton] at ha hb'
      rcases ha with rfl | rfl <;> rcases hb' with rfl | rfl <;>
        first | exact absurd rfl hab | decide)
    (fun a ha d hd ↦ by
      rw [Finset.disjoint_left]; intro c hca hcd
      rw [GridLot.mem_park0Cells] at hca; rw [GridLot.mem_driveCells] at hcd
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hd
      simp only [v3BranchS0, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> fin_cases k <;> dsimp [v3BranchLot3x4, v3BranchV] at hca hcd <;>
        omega)
  have hacc : v3BranchLot3x4.Accessible v3BranchVars := accessible0_of v3BranchLot3x4 v3BranchS0
    v3BranchSy fun a ha ↦ by
      simp only [v3BranchS0, Finset.mem_insert,
        Finset.mem_singleton] at ha; rcases ha with rfl | rfl
      · exact ⟨(0, 1), Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩,
          GridLot.mem_park0Neighbors.mpr ⟨hvD 3, by dsimp [v3BranchLot3x4]; omega⟩⟩
      · exact ⟨(2, 1), Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩,
          GridLot.mem_park0Neighbors.mpr ⟨hvD 4, by dsimp [v3BranchLot3x4]; omega⟩⟩
  have hfix := fixedOneWayDrive_empty v3BranchLot3x4 v3BranchS0 ∅ v3BranchSy rfl
    (Finset.mem_image.mpr ⟨6, Finset.mem_univ _, rfl⟩)
    (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
  have hth := dirTailHeadAnti_ofArcs v3BranchLot3x4 v3BranchS0 ∅ v3BranchSy v3BranchA
    (fun e he ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_image.mpr ⟨(![0, 0, 1, 2, 3, 4, 5] : Fin 7 → Fin 7) k,
        Finset.mem_univ _, by fin_cases k <;> rfl⟩)
    (fun e he ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_image.mpr ⟨(![1, 2, 3, 4, 5, 5, 6] : Fin 7 → Fin 7) k,
        Finset.mem_univ _, by fin_cases k <;> rfl⟩)
    (fun e he hsw ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hsw
      fin_cases i <;> fin_cases j <;> exact absurd hj (by decide))
  have hzAdj : ∀ i : Fin 7,
      (v3BranchLot3x4.zActiveDigraph v3BranchZ).Adj (v3BranchEs i).1 (v3BranchEs i).2 := fun i ↦
    zActiveDigraph_adj_of_dirOfArcs ((adj_iff_adjCoords v3BranchLot3x4 _ _).mpr
      ⟨mem_validDrive_rect rfl (by fin_cases i <;> decide) (by fin_cases i <;> decide),
       mem_validDrive_rect rfl (by fin_cases i <;> decide) (by fin_cases i <;> decide),
       by fin_cases i <;> decide⟩) (v3Branch_es_mem i)
  have hdir : v3BranchLot3x4.OneWayDirectedConnected v3BranchVars v3BranchZ :=
    (GridLot.oneWayDirectedConnected_def v3BranchLot3x4 v3BranchVars v3BranchZ).mpr fun u hu ↦ by
      have q01 := ReflTransGen.head (hzAdj 4) (ReflTransGen.single (hzAdj 6))
      have q21 := ReflTransGen.head (hzAdj 5) (ReflTransGen.single (hzAdj 6))
      have q00 := ReflTransGen.head (hzAdj 2) q01; have q20 := ReflTransGen.head (hzAdj 3) q21
      have p01 := ReflTransGen.tail (ReflTransGen.single (hzAdj 0)) (hzAdj 2)
      have p11 := ReflTransGen.tail p01 (hzAdj 4)
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (mem_Sy_of_active hu); fin_cases k
      · exact ⟨ReflTransGen.head (hzAdj 0) q00, ReflTransGen.refl⟩
      · exact ⟨q00, ReflTransGen.single (hzAdj 0)⟩
      · exact ⟨q20, ReflTransGen.single (hzAdj 1)⟩
      · exact ⟨q01, p01⟩
      · exact ⟨q21, ReflTransGen.tail (ReflTransGen.single (hzAdj 1)) (hzAdj 3)⟩
      · exact ⟨ReflTransGen.single (hzAdj 6), p11⟩
      · exact ⟨ReflTransGen.refl, ReflTransGen.tail p11 (hzAdj 6)⟩
  obtain ⟨hccc, hd37, hd38, hd39, hd40, hub⟩ := oneWayCCC_vi_ub_of_dir hentD hexitD (by decide)
    hsp hacc hth.1 hth.2.1 hth.2.2 hfix (binaryDirection_ofArcs v3BranchLot3x4 v3BranchA)
    (binaryLayout_of_finsets v3BranchLot3x4 v3BranchS0 ∅ v3BranchSy) hdir
  have hstall : v3BranchLot3x4.stallCount v3BranchVars = 2 := by
    change v3BranchLot3x4.stallCount (layoutOfFinsets v3BranchS0 ∅ v3BranchSy) = 2
    rw [stallCount_of_finsets0 v3BranchLot3x4 v3BranchS0 v3BranchSy hS0D,
      show v3BranchS0.card = 2 by decide]; norm_num
  have hent_out0 : ∀ v : Fin 3 × Fin 4, v3BranchZ.dir (v3BranchLot3x4.entrance, v) = 0 := fun v ↦
    dirOfArcs_eq_zero fun hm ↦ by
      obtain ⟨i, _, hi⟩ :=
        Finset.mem_image.mp hm; fin_cases i <;> simp [v3BranchEs, v3BranchLot3x4] at hi
  have hexit_in0 : ∀ u : Fin 3 × Fin 4, v3BranchZ.dir (u, v3BranchLot3x4.exit) = 0 := fun u ↦
    dirOfArcs_eq_zero fun hm ↦ by
      obtain ⟨i, _, hi⟩ :=
        Finset.mem_image.mp hm; fin_cases i <;> simp [v3BranchEs, v3BranchLot3x4] at hi
  have hin_ent : ∑ u ∈ v3BranchLot3x4.driveInAdjSet v3BranchLot3x4.entrance,
      v3BranchZ.dir (u, v3BranchLot3x4.entrance) ≤ 1 := by
    have h11 : (1, 1) ∈ v3BranchLot3x4.driveInAdjSet v3BranchLot3x4.entrance :=
      GridLot.mem_driveInAdjSet.mpr
        (GridLot.mem_gridArcs.mp (GridLot.zActiveDigraph_adj.mp (hzAdj 6)).1)
    rw [Finset.sum_eq_single (1, 1)]
    · exact (dirOfArcs_eq_one (v3Branch_es_mem 6)).le
    · intro u _ hne; refine dirOfArcs_eq_zero fun hm ↦ ?_
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      fin_cases i <;> simp [v3BranchEs, v3BranchLot3x4] at hi; exact hne hi.symm
    · exact fun h ↦ absurd h11 h
  have hout_exit : 2 ≤ ∑ v ∈ v3BranchLot3x4.driveAdjSet v3BranchLot3x4.exit,
      v3BranchZ.dir (v3BranchLot3x4.exit, v) := by
    have h00_mem : (0, 0) ∈ v3BranchLot3x4.driveAdjSet v3BranchLot3x4.exit :=
      GridLot.mem_driveAdjSet.mpr
        (GridLot.mem_gridArcs.mp (GridLot.zActiveDigraph_adj.mp (hzAdj 0)).1)
    have h20_mem : (2, 0) ∈ v3BranchLot3x4.driveAdjSet v3BranchLot3x4.exit :=
      GridLot.mem_driveAdjSet.mpr
        (GridLot.mem_gridArcs.mp (GridLot.zActiveDigraph_adj.mp (hzAdj 1)).1)
    have h0_nn : ∀ v ∈ v3BranchLot3x4.driveAdjSet v3BranchLot3x4.exit,
        0 ≤ v3BranchZ.dir (v3BranchLot3x4.exit, v) := fun v _ ↦ dirOfArcs_nonneg v3BranchA _
    have hadd := Finset.add_le_sum h0_nn h00_mem h20_mem (by decide)
    have h1 : v3BranchZ.dir (v3BranchLot3x4.exit, (0, 0)) = 1 :=
      dirOfArcs_eq_one (v3Branch_es_mem 0)
    have h2 : v3BranchZ.dir (v3BranchLot3x4.exit, (2, 0)) = 1 :=
      dirOfArcs_eq_one (v3Branch_es_mem 1)
    linarith
  refine ⟨v3BranchLot3x4, v3BranchVars, v3BranchZ, hL, by linarith, hccc, hd37,
    oneWayDeadEndZeroLit_of_rect v3BranchLot3x4 (by decide) (by decide) rfl rfl v3BranchVars,
    hd38, hd39, hd40, hub, hent_out0, hexit_in0, hin_ent, hout_exit, fun M ⟨f, g, hmip⟩ ↦ ?_⟩
  obtain ⟨-, -, hconn, -, -⟩ := (v3BranchLot3x4.oneWayMIPFeasible_def _ _ _ _ _).mp hmip
  linarith [GridLot.out_dir_exit_le_one (by decide : v3BranchLot3x4.entrance ≠ v3BranchLot3x4.exit)
    hexitD hfix hconn]

/-! ### 2. One-way `2 × 6` lot, standing non-vacuity, and Appendix A dual counterexamples -/

private def v3OneWay2x6 : GridLot 2 6 where
  parkWidth := 1; parkLength := 2; driveWidth := 2
  blocked := ∅; existingDrive := ∅; entrance := (0, 2); exit := (0, 0)
private def v3OneWay2x6S0 : Finset (Fin 2 × Fin 6) := {(0, 4), (1, 4)}
private def v3OneWay2x6V : Fin 3 → Fin 2 × Fin 6 := ![(0, 2), (0, 1), (0, 0)]
private def v3OneWay2x6Sy : Finset (Fin 2 × Fin 6) := Finset.univ.image v3OneWay2x6V
private def v3OneWay2x6Vars : LayoutAssignment 2 6 := layoutOfFinsets v3OneWay2x6S0 ∅ v3OneWay2x6Sy
private def v3OneWay2x6F : FlowAssignment 2 6 := chainFlowF v3OneWay2x6V
private def v3OneWay2x6G : FlowAssignment 2 6 := chainFlowG v3OneWay2x6V
private def v3OneWay2x6Z : DirectionAssignment 2 6 := dirOfArcs (chainArcs v3OneWay2x6V)

private lemma v3OneWay2x6_validDrive_eq :
    v3OneWay2x6.validDrive = {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)} := by
  ext ⟨r, c⟩
  simp only [v3OneWay2x6, GridLot.mem_validDrive, fitsRect_def, Finset.disjoint_empty_right,
    and_true, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
  dsimp; omega

private lemma v3OneWay2x6_core :
    v3OneWay2x6.OneWayAdmissible ∧ v3OneWay2x6.stallCount v3OneWay2x6Vars = 2 ∧
      v3OneWay2x6.OneWayMIPFeasible v3OneWay2x6Vars v3OneWay2x6F v3OneWay2x6G v3OneWay2x6Z
        v3OneWay2x6.defaultBigM ∧
      v3OneWay2x6.OneWayCCCFeasible v3OneWay2x6Vars v3OneWay2x6Z ∧
      v3OneWay2x6.OneWayEntranceBendersSubproblem v3OneWay2x6Vars v3OneWay2x6F v3OneWay2x6Z
        v3OneWay2x6.defaultBigM ∧
      v3OneWay2x6.OneWayExitBendersSubproblem v3OneWay2x6Vars v3OneWay2x6G v3OneWay2x6Z
        v3OneWay2x6.defaultBigM ∧
      ((0, 1) : Fin 2 × Fin 6) ∈ v3OneWay2x6.driveAdjSet v3OneWay2x6.exit := by
  have hM4 : v3OneWay2x6.defaultBigM = 4 := by
    have hc5 : v3OneWay2x6.validDrive.card = 5 := by rw [v3OneWay2x6_validDrive_eq]; decide
    rw [GridLot.defaultBigM_def, hc5]; norm_num
  obtain ⟨hSyD, _, hL, hb, hsp, hfix, hconn, _, _, _, _, _, hstall⟩ :=
    oneWayChain_core v3OneWay2x6 (n := 2) (by decide) v3OneWay2x6S0 v3OneWay2x6V 4 rfl rfl rfl
      (by decide) (by decide) (by decide) rfl rfl (by decide)
      (fun k ↦ by fin_cases k <;> dsimp [v3OneWay2x6, v3OneWay2x6V] <;> omega)
      (by dsimp [v3OneWay2x6]; decide) (by decide)
      (fun k ↦ by fin_cases k <;> dsimp [v3OneWay2x6, v3OneWay2x6V] <;> omega)
      (fun i ↦ by fin_cases i <;> decide) (M := v3OneWay2x6.defaultBigM) (by rw [hM4]; norm_num)
  have hacc : v3OneWay2x6.Accessible v3OneWay2x6Vars := accessible0_const v3OneWay2x6
    v3OneWay2x6S0 v3OneWay2x6Sy (0, 2) (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
    (hSyD (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)) (by dsimp [v3OneWay2x6]; decide)
  have hmip : v3OneWay2x6.OneWayMIPFeasible v3OneWay2x6Vars v3OneWay2x6F v3OneWay2x6G
      v3OneWay2x6Z v3OneWay2x6.defaultBigM :=
    (GridLot.oneWayMIPFeasible_def v3OneWay2x6 _ _ _ _ _).mpr ⟨hsp, hacc, hconn, hfix, hb⟩
  have hL' := (GridLot.oneWayAdmissible_def v3OneWay2x6).mp hL
  obtain ⟨hsub_ent, hsub_exit, _⟩ :=
    (GridLot.oneWayBendersSubproblems_iff_connectivityUB hL'.2.2.2.2.1 hL'.2.2.2.2.2.1 hfix).mpr
      hconn.toUB
  have hstall2 : v3OneWay2x6.stallCount v3OneWay2x6Vars = 2 := by
    change v3OneWay2x6.stallCount
      (layoutOfFinsets v3OneWay2x6S0 ∅ (Finset.univ.image v3OneWay2x6V)) = 2
    rw [hstall, show v3OneWay2x6S0.card = 2 by decide]; norm_num
  have h01 : ((0, 1) : Fin 2 × Fin 6) ∈ v3OneWay2x6.driveAdjSet v3OneWay2x6.exit :=
    GridLot.mem_driveAdjSet.mpr ((adj_iff_adjCoords v3OneWay2x6 _ _).mpr
      ⟨hL'.2.2.2.2.2.1, hSyD (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩),
        Or.inl ⟨rfl, by decide⟩⟩)
  exact ⟨hL, hstall2, hmip, GridLot.oneWayMIPFeasible_implies_oneWayCCCFeasible (by decide) hmip,
    hsub_ent, hsub_exit, h01⟩

/-- Joint non-vacuity witness for Proposition 4, `F^{CCC}_{1W}`, `F^{flow}_{1W}`,
`F^{flow, ub}_{1W}`, and Appendix A one-way Benders duality on `2 × 6` with `stallCount = 2`. -/
theorem bendersOneWay_nonvacuous :
    ∃ (L : GridLot 2 6) (vars : LayoutAssignment 2 6) (f g : FlowAssignment 2 6)
      (z : DirectionAssignment 2 6) (W_ent W_exit S : Finset (Fin 2 × Fin 6)),
      L.OneWayAdmissible ∧ 1 ≤ L.stallCount vars ∧
        L.OneWayMIPFeasible vars f g z L.defaultBigM ∧
        L.OneWayMIPUBFeasible vars f g z L.defaultBigM ∧ L.OneWayCCCFeasible vars z ∧
        L.IsOneWayPartition L.entrance W_ent ∧ (L.validDrive \ W_ent).Nonempty ∧
        L.OneWayAggregateEntranceCut vars z L.defaultBigM W_ent ∧
        L.IsOneWayPartition L.exit W_exit ∧ (L.validDrive \ W_exit).Nonempty ∧
        L.OneWayAggregateExitCut vars z L.defaultBigM W_exit ∧
        L.OneWayEntranceBendersSubproblem vars f z L.defaultBigM ∧
        L.OneWayExitBendersSubproblem vars g z L.defaultBigM ∧
        S.Nonempty ∧ S ⊆ L.validDrive \ {L.exit} ∧ L.TwoWayConnectedOn S ∧
        L.OneWayExitDualCone (L.oneWayExitDualRayF3 S) ∧
        0 ≤ L.oneWayExitDualObj vars z L.defaultBigM (L.oneWayExitDualRayF3 S) := by
  obtain ⟨hL, hstall, hmip, hccc, hsub_ent, hsub_exit, _⟩ := v3OneWay2x6_core
  have hL' := (GridLot.oneWayAdmissible_def v3OneWay2x6).mp hL
  obtain ⟨_, _, hconn, _, _⟩ := (v3OneWay2x6.oneWayMIPFeasible_def _ _ _ _ _).mp hmip
  rcases (v3OneWay2x6.oneWayConnectivity_def _ _ _ _ _).mp hconn with
    ⟨hf_orig, -, hf_nn, -, hg_orig, hg_nn, hfz, hgz, -, -, -, -⟩
  let S : Finset (Fin 2 × Fin 6) := {(0, 1), (0, 2)}
  have hpart_ent := oneWayPartition_singleton hL'.2.2.2.2.1
  have hpart_exit := oneWayPartition_singleton hL'.2.2.2.2.2.1
  have hS_sub : S ⊆ v3OneWay2x6.validDrive \ {v3OneWay2x6.exit} := by
    rw [v3OneWay2x6_validDrive_eq]; decide
  have h12 : v3OneWay2x6.driveDigraph.Adj (0, 1) (0, 2) := (adj_iff_adjCoords v3OneWay2x6 _ _).mpr
    ⟨v3OneWay2x6_validDrive_eq ▸ by simp, v3OneWay2x6_validDrive_eq ▸ by simp, Or.inl ⟨rfl,
      by decide⟩⟩
  have hS_conn : v3OneWay2x6.TwoWayConnectedOn S := by
    rw [GridLot.twoWayConnectedOn_def]; intro a ha b hb
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact ReflTransGen.refl
    · exact ReflTransGen.single ⟨by simp [S], by simp [S], h12⟩
    · exact ReflTransGen.single ⟨by simp [S], by simp [S], v3OneWay2x6.isSymmetric_driveDigraph h12⟩
    · exact ReflTransGen.refl
  have hF3_cone := GridLot.oneWayExitDualRayF3_mem_cone hS_sub
  exact ⟨v3OneWay2x6, v3OneWay2x6Vars, v3OneWay2x6F, v3OneWay2x6G, v3OneWay2x6Z,
    {v3OneWay2x6.entrance}, {v3OneWay2x6.exit}, S, hL, by linarith, hmip, hmip.toUB, hccc,
    hpart_ent, ⟨v3OneWay2x6.exit, Finset.mem_sdiff.mpr ⟨hL'.2.2.2.2.2.1,
      Finset.notMem_singleton.mpr hL'.2.2.2.1.symm⟩⟩,
    GridLot.oneWayAggregateEntranceCut_of_flow hpart_ent hf_orig hfz.toUpperBound hf_nn,
    hpart_exit, ⟨v3OneWay2x6.entrance, Finset.mem_sdiff.mpr ⟨hL'.2.2.2.2.1,
      Finset.notMem_singleton.mpr hL'.2.2.2.1⟩⟩,
    GridLot.oneWayAggregateExitCut_of_flow hpart_exit hg_orig hgz.toUpperBound hg_nn,
    hsub_ent, hsub_exit, ⟨(0, 1), by simp [S]⟩, hS_sub, hS_conn, hF3_cone,
    GridLot.oneWayExitBenders_weakDuality hsub_exit hF3_cone⟩

private lemma v3ExitDualLit_fails_aux :
    let d : TwoWayDualAssignment 2 6 :=
      { alpha := fun u ↦ if u = (0, 1) ∨ u = (0, 2) then -1 else 0
        beta := fun e ↦ if e = ((0, 3), (0, 2)) then 1 else 0 }
    v3OneWay2x6.OneWayExitDualConeLit d ∧
      v3OneWay2x6.oneWayExitDualObj v3OneWay2x6Vars v3OneWay2x6Z v3OneWay2x6.defaultBigM d = -2 ∧
      ¬ v3OneWay2x6.OneWayExitDualCone d := by
  intro d
  have hlit : v3OneWay2x6.OneWayExitDualConeLit d := by
    rw [GridLot.oneWayExitDualConeLit_def]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ⟨⟨r1, c1⟩, ⟨r2, c2⟩⟩ he h1 h2; dsimp [d]
      by_cases he2 : (r2, c2) = (0, 1) ∨ (r2, c2) = (0, 2)
      · have hdig := (adj_iff_adjCoords v3OneWay2x6 _ _).mp (GridLot.mem_gridArcs.mp he)
        have h1D := hdig.1; rw [v3OneWay2x6_validDrive_eq] at h1D
        have h1_lt : r1.1 = 0 ∧ c1.1 ≤ 4 := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff] at h1D
          rcases h1D with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> omega
        have hc := hdig.2.2; dsimp only at hc; simp only [Fin.ext_iff] at hc
        have h1ne : ¬ (r1.1 = 0 ∧ c1.1 = 0) :=
          fun h ↦ h1 (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
        have hr1' : r1 = 0 := Fin.ext h1_lt.1
        rcases he2 with h21 | h22
        · have hr2 : r2 = 0 := congrArg Prod.fst h21; have hc2 : c2 = 1 := congrArg Prod.snd h21
          subst hr1' hr2 hc2; have hc1' : c1 = 2 := Fin.ext (by omega); subst hc1'; simp
        · have hr2 : r2 = 0 := congrArg Prod.fst h22; have hc2 : c2 = 2 := congrArg Prod.snd h22
          subst hr1' hr2 hc2; rcases (by omega : c1.1 = 1 ∨ c1.1 = 3) with hc1 | hc1
          · have hc1' : c1 = 1 := Fin.ext hc1; subst hc1'; simp
          · have hc1' : c1 = 3 := Fin.ext hc1; subst hc1'; simp
      · simp only [he2, ↓reduceIte, add_zero]; split_ifs <;> norm_num
    · intro u _; dsimp [d]; split_ifs <;> norm_num
    · intro v _; dsimp [d, v3OneWay2x6]; norm_num
    · intro u _; dsimp [d, v3OneWay2x6]; split_ifs <;> norm_num
    · dsimp [d, v3OneWay2x6]; norm_num
    · intro e _; dsimp [d]; split_ifs <;> norm_num
  have hobj : v3OneWay2x6.oneWayExitDualObj v3OneWay2x6Vars v3OneWay2x6Z
      v3OneWay2x6.defaultBigM d = -2 := by
    rw [GridLot.oneWayExitDualObj_def, v3OneWay2x6_validDrive_eq]
    have h1 :
        ∑ u ∈ ({(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)} : Finset (Fin 2 × Fin 6)) \ {(0, 0)},
            v3OneWay2x6Vars.y u * d.alpha u = -2 := by
      have hy1 : v3OneWay2x6Vars.y (0, 1) = 1 :=
        layoutOfFinsets_y_eq_one (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩)
      have hy2 : v3OneWay2x6Vars.y (0, 2) = 1 :=
        layoutOfFinsets_y_eq_one (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
      rw [show ({(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)} : Finset (Fin 2 × Fin 6)) \ {(0, 0)} =
        {(0, 1), (0, 2), (0, 3), (0, 4)} by decide, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        hy1, hy2]
      simp [d]; norm_num
    have h2 : ((∑ u ∈ ({(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)} : Finset (Fin 2 × Fin 6)),
        v3OneWay2x6Vars.y u) - 1) * d.alpha v3OneWay2x6.exit = 0 := by simp [d, v3OneWay2x6]
    have h3 : ∑ e ∈ v3OneWay2x6.gridArcs,
        v3OneWay2x6.defaultBigM * v3OneWay2x6Z.dir e * d.beta e = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by
        dsimp [d]; split_ifs with he
        · rw [he]
          have hnot : (((0, 3), (0, 2)) : (Fin 2 × Fin 6) × (Fin 2 × Fin 6)) ∉
              chainArcs v3OneWay2x6V := fun hm ↦ by
            obtain ⟨i, hi⟩ := mem_chainArcs.mp hm; fin_cases i <;> exact absurd hi (by decide)
          rw [show v3OneWay2x6Z.dir ((0, 3), (0, 2)) = 0 from dirOfArcs_eq_zero hnot]; ring
        · ring
    dsimp [v3OneWay2x6] at h1 h2 h3 ⊢; linarith
  have hnot : ¬ v3OneWay2x6.OneWayExitDualCone d := fun hcone ↦ by
    have h3 := ((v3OneWay2x6.oneWayExitDualCone_def d).mp hcone).2.2.1 (0, 1)
      v3OneWay2x6_core.2.2.2.2.2.2
    dsimp [d, v3OneWay2x6] at h3; norm_num at h3
  exact ⟨hlit, hobj, hnot⟩

/-- Counterexample to weak duality under literal `GridLot.OneWayExitDualConeLit`: on an admissible
`2 × 6` lot with `OneWayExitBendersSubproblem`, `d` satisfies `OneWayExitDualConeLit d` with
dual objective `-2 < 0`, violating weak duality and failing `OneWayExitDualCone`. -/
theorem appendixA_oneWayLiteralDual_weakDuality_fails :
    ∃ (L : GridLot 2 6) (vars : LayoutAssignment 2 6) (f g : FlowAssignment 2 6)
      (z : DirectionAssignment 2 6) (M : ℝ) (d : TwoWayDualAssignment 2 6),
      L.OneWayAdmissible ∧ 1 ≤ L.stallCount vars ∧
        L.OneWayMIPFeasible vars f g z M ∧ L.OneWayExitBendersSubproblem vars g z M ∧
        L.OneWayExitDualConeLit d ∧ L.oneWayExitDualObj vars z M d = -2 ∧
        L.oneWayExitDualObj vars z M d < 0 ∧ ¬ L.OneWayExitDualCone d := by
  obtain ⟨hL, hstall, hmip, _, _, hsub_exit, _⟩ := v3OneWay2x6_core
  obtain ⟨hlit, hobj, hnot⟩ := v3ExitDualLit_fails_aux
  exact ⟨v3OneWay2x6, v3OneWay2x6Vars, v3OneWay2x6F, v3OneWay2x6G, v3OneWay2x6Z,
    v3OneWay2x6.defaultBigM,
    { alpha := fun u ↦ if u = (0, 1) ∨ u = (0, 2) then -1 else 0
      beta := fun e ↦ if e = ((0, 3), (0, 2)) then 1 else 0 },
    hL, by linarith, hmip, hsub_exit, hlit, hobj, by linarith, hnot⟩

/-- Counterexample to completeness of `F₁ ∪ F₂ ∪ F₃` for `OneWayExitDualCone`: on an admissible
`2 × 6` lot whose exit has an outgoing neighbor, `F₄(D \ {(r, s)})` lies in `OneWayExitDualCone`
but is not in the nonnegative cone generated by `F₁`, `F₂`, `F₃`. -/
theorem appendixA_oneWayCorrectedDual_not_in_cone_F1F2F3 :
    ∃ (L : GridLot 2 6) (S : Finset (Fin 2 × Fin 6)),
      let d := L.oneWayExitDualRayF4 S
      L.OneWayAdmissible ∧ S ⊆ L.validDrive \ {L.exit} ∧
        (L.driveAdjSet L.exit).Nonempty ∧
        L.OneWayExitDualCone d ∧ d.alpha L.exit = 1 ∧
        (∀ u ∈ L.validDrive \ {L.exit}, d.alpha u = -1) ∧
        (∀ e ∈ L.gridArcs, d.beta e = 0) ∧
        ∀ (c₁ : ℝ) (c₂ : ((Fin 2 × Fin 6) × (Fin 2 × Fin 6)) → ℝ)
          (S_list : List (Finset (Fin 2 × Fin 6))) (c₃ : Fin S_list.length → ℝ),
          0 ≤ c₁ → (∀ e, 0 ≤ c₂ e) → (∀ k, 0 ≤ c₃ k) →
          (∀ k : Fin S_list.length, S_list[k] ⊆ L.validDrive \ {L.exit}) →
          (∀ u ∈ L.validDrive,
            d.alpha u = c₁ * L.oneWayExitDualRayF1.alpha u +
              (∑ e ∈ L.gridArcs, c₂ e * (L.oneWayExitDualRayF2 e).alpha u) +
              ∑ k : Fin S_list.length, c₃ k * (L.oneWayExitDualRayF3 S_list[k]).alpha u) →
          (∀ e ∈ L.gridArcs,
            d.beta e = c₁ * L.oneWayExitDualRayF1.beta e +
              (∑ e' ∈ L.gridArcs, c₂ e' * (L.oneWayExitDualRayF2 e').beta e) +
              ∑ k : Fin S_list.length, c₃ k * (L.oneWayExitDualRayF3 S_list[k]).beta e) →
          False := by
  let S := v3OneWay2x6.validDrive \ {v3OneWay2x6.exit}
  let d := v3OneWay2x6.oneWayExitDualRayF4 S
  have halpha_sdiff : ∀ u ∈ S, d.alpha u = -1 := fun u hu ↦ by
    have hne : u ≠ v3OneWay2x6.exit :=
      fun h ↦ (Finset.mem_sdiff.mp hu).2 (Finset.mem_singleton.mpr h)
    simp [d, hne, hu]
  have hbeta_zero : ∀ e ∈ v3OneWay2x6.gridArcs, d.beta e = 0 := fun e _ ↦ by
    simp only [d, GridLot.oneWayExitDualRayF4_beta]; split_ifs with h
    · exfalso; obtain ⟨h1D, h1_ne⟩ := Finset.mem_sdiff.mp h.2.1
      exact (Finset.mem_sdiff.mp h1D).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h1D).1, h1_ne⟩)
    · rfl
  have hadj_ne : (v3OneWay2x6.driveAdjSet v3OneWay2x6.exit).Nonempty :=
    ⟨(0, 1), v3OneWay2x6_core.2.2.2.2.2.2⟩
  refine ⟨v3OneWay2x6, S, v3OneWay2x6_core.1, Subset.rfl, hadj_ne,
    GridLot.oneWayExitDualRayF4_mem_cone, by simp, halpha_sdiff, hbeta_zero, ?_⟩
  intro c₁ c₂ S_list c₃ _ hc₂ _ hS_sub hca hcb
  obtain ⟨v, hv_out⟩ := hadj_ne; have hadj := GridLot.mem_driveAdjSet.mp hv_out
  have hexitD : v3OneWay2x6.exit ∈ v3OneWay2x6.validDrive := (GridLot.driveDigraph_adj.mp hadj).1
  have hvD : v ∈ v3OneWay2x6.validDrive := (GridLot.driveDigraph_adj.mp hadj).2.1
  have hv_ne : v ≠ v3OneWay2x6.exit := (v3OneWay2x6.isLoopless_driveDigraph.ne_of_adj hadj).symm
  have he_arc : (v3OneWay2x6.exit, v) ∈ v3OneWay2x6.gridArcs := GridLot.mem_gridArcs.mpr hadj
  have ha_v := hca v hvD
  rw [halpha_sdiff v (Finset.mem_sdiff.mpr ⟨hvD, Finset.notMem_singleton.mpr hv_ne⟩)] at ha_v
  have hF3_a :
      ∑ k : Fin S_list.length, c₃ k * (v3OneWay2x6.oneWayExitDualRayF3 S_list[k]).alpha v =
        - ∑ k : Fin S_list.length, if v ∈ S_list[k] then c₃ k else 0 := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [GridLot.oneWayExitDualRayF3_alpha]; split_ifs <;> ring
  simp only [GridLot.oneWayExitDualRayF1_alpha, ite_eq_right hv_ne, mul_zero,
    GridLot.oneWayExitDualRayF2_alpha, Finset.sum_const_zero, add_zero, zero_add, hF3_a] at ha_v
  have hb_e := hcb (v3OneWay2x6.exit, v) he_arc
  rw [hbeta_zero _ he_arc, GridLot.oneWayExitDualRayF1_beta, mul_zero, zero_add] at hb_e
  have hF2_b_nn : 0 ≤ ∑ e' ∈ v3OneWay2x6.gridArcs,
      c₂ e' * (v3OneWay2x6.oneWayExitDualRayF2 e').beta (v3OneWay2x6.exit, v) :=
    Finset.sum_nonneg fun e' _ ↦
      mul_nonneg (hc₂ e') (by rw [GridLot.oneWayExitDualRayF2_beta]; split_ifs <;> norm_num)
  have hF3_b :
      ∑ k : Fin S_list.length,
          c₃ k * (v3OneWay2x6.oneWayExitDualRayF3 S_list[k]).beta (v3OneWay2x6.exit, v) =
        ∑ k : Fin S_list.length, if v ∈ S_list[k] then c₃ k else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by
      have hexit_sdiff : v3OneWay2x6.exit ∈ v3OneWay2x6.validDrive \ S_list[k] :=
        Finset.mem_sdiff.mpr ⟨hexitD, fun h ↦
          (Finset.mem_sdiff.mp (hS_sub k h)).2 (Finset.mem_singleton_self _)⟩
      rw [GridLot.oneWayExitDualRayF3_beta]
      by_cases hvk : v ∈ S_list[k]
      · rw [ite_eq_left ⟨he_arc, hexit_sdiff, hvk⟩, ite_eq_left hvk]; ring
      · rw [ite_eq_right (fun h ↦ hvk h.2.2), ite_eq_right hvk]; ring
  rw [hF3_b] at hb_e; linarith

/-! ### 3. Appendix B obstacle placement counterexample (`|𝒟_{ij}| = 0`) -/

private def v3ObsLot3x4 : GridLot 3 4 where
  parkWidth := 1; parkLength := 2; driveWidth := 2
  blocked := {(1, 2)}; existingDrive := ∅; entrance := (0, 0); exit := (0, 0)
private def v3ObsS0 : Finset (Fin 3 × Fin 4) := {(0, 2), (2, 2)}
private def v3ObsSy : Finset (Fin 3 × Fin 4) := {(0, 0), (1, 0)}
private def v3ObsVars : LayoutAssignment 3 4 := layoutOfFinsets v3ObsS0 ∅ v3ObsSy
private def v3ObsCanopy : CanopyAssignment 3 4 where
  a c := if c ∈ v3ObsLot3x4.canopyNeighborhood 1 (0, 3) then 1 else 0
  b c := if c = (0, 3) then 1 else 0

private lemma v3Obs_validDrive_eq : v3ObsLot3x4.validDrive = {(0, 0), (1, 0)} := by
  ext ⟨r, c⟩
  simp only [v3ObsLot3x4, GridLot.mem_validDrive, fitsRect_def, Finset.disjoint_singleton_right,
    GridLot.mem_driveCells, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
  dsimp; omega

private lemma v3Obs_nbr03_eq :
    v3ObsLot3x4.canopyNeighborhood 1 (0, 3) = {(0, 2), (0, 3), (1, 3)} := by
  ext ⟨r, c⟩
  simp only [v3ObsLot3x4, GridLot.mem_canopyNeighborhood, Finset.mem_sdiff, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
  dsimp; omega

/-- Counterexample for Appendix B obstacle placement on an obstructed `3 × 4` two-way lot:
`vars` and binary `canopy` satisfy all canopy constraints and `SinglePurposeObstacleDisagg`,
while `canopy.b (0, 3) = 1` overlaps `x⁰ (0, 2) = 1` at `(0, 3)` where
`(L.invDrive (0, 3)).card = 0`, violating `SinglePurposeObstacleZero`. -/
theorem appendixB_obstacleDisagg_fails_singlePurposeZero :
    ∃ (L : GridLot 3 4) (vars : LayoutAssignment 3 4) (f : FlowAssignment 3 4)
      (canopy : CanopyAssignment 3 4) (c₀ : Fin 3 × Fin 4),
      L.TwoWayAdmissible ∧ L.BinaryLayout vars ∧ 1 ≤ L.stallCount vars ∧
        L.TwoWayMIPFeasible vars f L.defaultBigM ∧
        L.CanopyBinary canopy ∧ L.CanopyUnitBox canopy ∧
        L.CanopyLowerBound 1 canopy ∧ L.CanopyUpperBound 1 canopy ∧
        L.CanopyRegulatory (1 / 4) canopy ∧
        L.SinglePurposeObstacleDisagg vars canopy ∧ ¬ L.SinglePurposeObstacleZero vars canopy ∧
        c₀ ∈ Finset.univ \ L.blocked ∧ (L.invDrive c₀).card = 0 ∧ canopy.b c₀ = 1 ∧
        (∑ a ∈ L.invPark0 c₀, vars.x0 a) + ∑ a ∈ L.invPark90 c₀, vars.x90 a = 1 ∧
        canopy.b c₀ + (∑ a ∈ L.invPark0 c₀, vars.x0 a) +
          ∑ a ∈ L.invPark90 c₀, vars.x90 a = 2 := by
  have hSyD : v3ObsSy ⊆ v3ObsLot3x4.validDrive := by rw [v3Obs_validDrive_eq]; exact Subset.rfl
  have hS0D : v3ObsS0 ⊆ v3ObsLot3x4.validPark0 := fun a ha ↦ by
    rw [GridLot.mem_validPark0, fitsRect_def]; dsimp [v3ObsLot3x4]
    rw [Finset.disjoint_singleton_right, GridLot.mem_park0Cells]
    simp only [v3ObsS0, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> dsimp [v3ObsLot3x4] <;> omega
  have hL : v3ObsLot3x4.TwoWayAdmissible := (GridLot.twoWayAdmissible_def v3ObsLot3x4).mpr
    ⟨by decide, by decide, by decide, hSyD (by simp [v3ObsLot3x4, v3ObsSy]), by simp [v3ObsLot3x4]⟩
  have hb := binaryLayout_of_finsets v3ObsLot3x4 v3ObsS0 ∅ v3ObsSy
  have hsp := singlePurpose0_of_colGap v3ObsLot3x4 v3ObsS0 v3ObsSy 2 rfl
    (forall_mem_pair rfl rfl) fun d hd ↦ by
      simp only [v3ObsSy, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> decide
  have hacc := accessible0_of v3ObsLot3x4 v3ObsS0 v3ObsSy fun a ha ↦ by
    simp only [v3ObsS0, Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl | rfl
    · exact ⟨(0, 0), by simp [v3ObsSy], GridLot.mem_park0Neighbors.mpr ⟨hSyD (by simp [v3ObsSy]),
      by decide⟩⟩
    · exact ⟨(1, 0), by simp [v3ObsSy], GridLot.mem_park0Neighbors.mpr ⟨hSyD (by simp [v3ObsSy]),
      by decide⟩⟩
  have hfix := fixedTwoWayDrive_empty v3ObsLot3x4 v3ObsS0 ∅ v3ObsSy rfl (by simp [v3ObsLot3x4,
    v3ObsSy])
  have hentD : v3ObsLot3x4.entrance ∈ v3ObsLot3x4.validDrive :=
    hSyD (by simp [v3ObsLot3x4, v3ObsSy])
  have h10 : v3ObsLot3x4.driveDigraph.Adj (1, 0) (0, 0) := (adj_iff_adjCoords v3ObsLot3x4 _ _).mpr
    ⟨hSyD (by simp [v3ObsSy]), hentD, Or.inr ⟨rfl, by decide⟩⟩
  have hconn : v3ObsLot3x4.EntranceConnected v3ObsVars :=
    (GridLot.entranceConnected_def v3ObsLot3x4 v3ObsVars).mpr fun u hu ↦ by
      rcases Finset.mem_insert.mp (mem_Sy_of_active hu) with rfl | hu'
      · exact ReflTransGen.refl
      · rw [Finset.mem_singleton.mp hu']; exact ReflTransGen.single
          (activeDriveDigraph_adj_of_layoutOfFinsets hSyD (by simp [v3ObsSy])
            (by simp [v3ObsLot3x4, v3ObsSy]) h10)
  have hbc : v3ObsLot3x4.TwoWayBranchCutFeasible v3ObsVars :=
    (GridLot.twoWayBranchCutFeasible_def v3ObsLot3x4 v3ObsVars).mpr ⟨hsp, hacc, hfix, hb,
      (GridLot.twoWayVertexCut_iff_entranceConnected hentD hb hfix).mpr hconn⟩
  obtain ⟨f, hmip⟩ := (GridLot.twoWayBranchCutFeasible_iff_exists_flow hentD le_rfl).mpr hbc
  have hstall : v3ObsLot3x4.stallCount v3ObsVars = 2 := by
    change v3ObsLot3x4.stallCount (layoutOfFinsets v3ObsS0 ∅ v3ObsSy) = 2
    rw [stallCount_of_finsets0 v3ObsLot3x4 v3ObsS0 v3ObsSy hS0D,
      show v3ObsS0.card = 2 by decide]; norm_num
  have hbin_c : v3ObsLot3x4.CanopyBinary v3ObsCanopy := by
    rw [GridLot.canopyBinary_def]; intro _ _; dsimp [v3ObsCanopy]
    constructor <;> split_ifs <;> simp
  have hc03 : ((0, 3) : Fin 3 × Fin 4) ∈ Finset.univ \ v3ObsLot3x4.blocked := by decide
  have hlo : v3ObsLot3x4.CanopyLowerBound 1 v3ObsCanopy := by
    rw [GridLot.canopyLowerBound_def]; intro c hc k hk; dsimp [v3ObsCanopy]
    by_cases hk03 : k = (0, 3)
    · simp [hk03, (GridLot.mem_canopyNeighborhood_symm hc hc03).mp (hk03 ▸ hk)]
    · simp only [hk03, ↓reduceIte]; split_ifs <;> norm_num
  have hhi : v3ObsLot3x4.CanopyUpperBound 1 v3ObsCanopy := by
    rw [GridLot.canopyUpperBound_def]; intro c hc; dsimp [v3ObsCanopy]
    have hb_nn : ∀ k ∈ v3ObsLot3x4.canopyNeighborhood 1 c, 0 ≤ if k = (0, 3) then (1 : ℝ) else 0 :=
      fun _ _ ↦ by split_ifs <;> norm_num
    by_cases hcU : c ∈ v3ObsLot3x4.canopyNeighborhood 1 (0, 3)
    · simpa [hcU] using Finset.single_le_sum hb_nn
        ((GridLot.mem_canopyNeighborhood_symm hc03 hc).mp hcU)
    · simp only [hcU, ↓reduceIte]; exact Finset.sum_nonneg hb_nn
  have hreg : v3ObsLot3x4.CanopyRegulatory (1 / 4) v3ObsCanopy := by
    rw [GridLot.canopyRegulatory_def]
    have hc11 : (Finset.univ \ v3ObsLot3x4.blocked : Finset (Fin 3 × Fin 4)).card = 11 := by
      have hs : (Finset.univ \ v3ObsLot3x4.blocked : Finset (Fin 3 × Fin 4)) =
          Finset.univ.erase (1, 2) := by ext x; simp [v3ObsLot3x4, Finset.mem_erase, and_comm]
      rw [hs, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; decide
    let U := v3ObsLot3x4.canopyNeighborhood 1 (0, 3)
    have hcard_U : U.card = 3 := by dsimp [U]; rw [v3Obs_nbr03_eq]; decide
    have hsum : ∑ c ∈ Finset.univ \ v3ObsLot3x4.blocked, v3ObsCanopy.a c = (U.card : ℝ) := by
      rw [← Finset.sum_subset (fun k hk ↦ (GridLot.mem_canopyNeighborhood.mp hk).1 :
        U ⊆ Finset.univ \ v3ObsLot3x4.blocked)]
      · rw [Finset.sum_congr rfl fun c hc ↦ ?_, Finset.sum_const, nsmul_eq_mul, mul_one]
        dsimp [v3ObsCanopy, U] at hc ⊢; simp [hc]
      · intro c _ hcU; dsimp [v3ObsCanopy, U] at hcU ⊢; simp [hcU]
    rw [hc11, hsum, hcard_U]; norm_num
  have hinvD03 : v3ObsLot3x4.invDrive (0, 3) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro m hm
    have hmD := (GridLot.mem_invDrive.mp hm).1; have hmc := (GridLot.mem_invDrive.mp hm).2
    rw [v3Obs_validDrive_eq, Finset.mem_insert, Finset.mem_singleton] at hmD
    rw [GridLot.mem_driveCells] at hmc
    rcases hmD with rfl | rfl <;> dsimp [v3ObsLot3x4] at hmc <;> omega
  have hdisagg : v3ObsLot3x4.SinglePurposeObstacleDisagg v3ObsVars v3ObsCanopy := by
    rw [GridLot.singlePurposeObstacleDisagg_def]; intro c hc m hm
    have hc_ne : c ≠ (0, 3) := fun heq ↦ by subst heq; exact absurd hm (hinvD03 ▸ notMem_empty m)
    rw [show v3ObsCanopy.b c = 0 from by simp [v3ObsCanopy, hc_ne], zero_add]
    exact (GridLot.singlePurposeDisagg_def _ _).mp
      ((v3ObsLot3x4.singlePurpose_def v3ObsVars).mp hsp).2 c hc m hm
  have hinv0_eq : v3ObsLot3x4.invPark0 (0, 3) = {(0, 2)} := by
    ext ⟨r, c⟩; simp only [v3ObsLot3x4, GridLot.mem_invPark0, GridLot.mem_validPark0, fitsRect_def,
      Finset.disjoint_singleton_right, GridLot.mem_park0Cells, Finset.mem_singleton, Prod.mk.injEq,
      Fin.ext_iff]; dsimp; omega
  have hsum1 : (∑ a ∈ v3ObsLot3x4.invPark0 (0, 3), v3ObsVars.x0 a) +
      ∑ a ∈ v3ObsLot3x4.invPark90 (0, 3), v3ObsVars.x90 a = 1 := by
    rw [hinv0_eq, Finset.sum_singleton, show ∑ a ∈ v3ObsLot3x4.invPark90 (0, 3),
      v3ObsVars.x90 a = 0 from by simp [v3ObsVars], add_zero]
    exact layoutOfFinsets_x0_eq_one (by simp [v3ObsS0])
  have hsum2 : v3ObsCanopy.b (0, 3) + (∑ a ∈ v3ObsLot3x4.invPark0 (0, 3), v3ObsVars.x0 a) +
      ∑ a ∈ v3ObsLot3x4.invPark90 (0, 3), v3ObsVars.x90 a = 2 := by
    rw [show v3ObsCanopy.b (0, 3) = 1 from by simp [v3ObsCanopy]]; linarith
  refine ⟨v3ObsLot3x4, v3ObsVars, f, v3ObsCanopy, (0, 3), hL, hb, by linarith, hmip, hbin_c,
    hbin_c.unitBox, hlo, hhi, hreg, hdisagg, fun hzero ↦ ?_, hc03,
    by rw [hinvD03, Finset.card_empty], by simp [v3ObsCanopy], hsum1, hsum2⟩
  linarith [(GridLot.singlePurposeObstacleZero_def v3ObsLot3x4 v3ObsVars v3ObsCanopy).mp hzero
    (0, 3) hc03 (by rw [hinvD03, Finset.card_empty])]

end Papers.arxiv_2506_09961
