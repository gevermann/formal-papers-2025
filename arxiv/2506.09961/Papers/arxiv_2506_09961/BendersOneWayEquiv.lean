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

public import Papers.arxiv_2506_09961.BendersOneWayDual

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Way Extreme Rays, Simplified-Cut Characterizations, and Repaired Theorem 2

This module completes the Appendix A one-way Benders equivalence and sharp repaired Theorem 2
(`main_v3.tex:1460–1526`) from Thomas and Rambha (2026), *A Branch-and-Cut Algorithm for the
Optimal Design of Parking Lots with One-way and Two-way Lanes* (`arXiv:2506.09961v3`), proved
under standard Lean axioms:

- **Extremality of `F₃(S)` (`main_v3.tex:1506–1516`)**: `GridLot.oneWayExitDualRayF3_isExtreme`.
- **Simplified-cut dual characterizations (`main_v3.tex:1477–1524`)**:
  `GridLot.oneWayEntranceDualObj_nonneg_iff_simplifiedCut`,
  `GridLot.oneWayExitDualObj_nonneg_iff_simplifiedCut`, and
  `GridLot.oneWaySimplifiedCuts_iff_edgeCuts`.
- **Directed connectivity & sharp repaired Theorem 2 (`main_v3.tex:1460–1526`)**:
  `GridLot.oneWayConnectivityUB_exists_iff_directedConnected`,
  `GridLot.theorem2_oneWayFlowUB_iff_oneWayCCC`, and
  `GridLot.theorem2_oneWayFlowUBLit_iff_oneWayCCCLit`.

## Formalization Notes

Theorem 2 (`main_v3.tex:1460–1462`) drops the lower bounds `z ≤ f` and `z ≤ g` from `(22)–(23)`
when forming the Appendix A Benders subproblems (`main_v3.tex:1469, 1490`). The sharp repaired
Theorem 2 establishes exact equivalence between `F^{flow, ub}_{1W}`
(`GridLot.OneWayMIPUBFeasible`) and `F^{CCC}_{1W}` (`GridLot.OneWayCCCFeasible`).
-/

public section

namespace Papers.arxiv_2506_09961

open Finset Relation TauCeti

namespace GridLot

section BendersOneWayEquiv

variable {μ ν : ℕ}

private lemma simplifiedCut_of_pointwiseCut {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} {M : ℝ} {root : Fin μ × Fin ν} (hroot : root ∈ L.validDrive)
    (hb : L.BinaryLayout vars) (hbz : L.BinaryDirection z) (hM : L.defaultBigM ≤ M)
    (E : Finset (Fin μ × Fin ν) → Finset ((Fin μ × Fin ν) × (Fin μ × Fin ν)))
    (hEA : ∀ S, E S ⊆ L.gridArcs)
    (hpt : ∀ S ⊆ L.validDrive \ {root}, ∀ m ∈ S, vars.y m ≤ ∑ e ∈ E S, z.dir e) :
    ∀ S ⊆ L.validDrive \ {root}, ∑ u ∈ S, vars.y u ≤ ∑ e ∈ E S, M * z.dir e := by
  intro S hS
  have hbin := ((L.binaryLayout_def vars).mp hb).2.2
  have hbz' := (L.binaryDirection_def z).mp hbz
  have hposD : 1 ≤ L.validDrive.card := Finset.card_pos.mpr ⟨root, hroot⟩
  have hM_nn : 0 ≤ M := by
    have h1 : (1 : ℝ) ≤ (L.validDrive.card : ℝ) := by exact_mod_cast hposD
    rw [defaultBigM_def] at hM; linarith
  have hnn_rhs : 0 ≤ ∑ e ∈ E S, M * z.dir e :=
    Finset.sum_nonneg fun e he ↦ mul_nonneg hM_nn (hbz.bounds (hEA S he)).1
  by_cases hact : ∃ m ∈ S, vars.y m = 1
  · obtain ⟨m, hmS, hm1⟩ := hact
    have hsum_z := hpt S hS m hmS; rw [hm1] at hsum_z
    obtain ⟨e₀, he₀, hz1⟩ : ∃ e ∈ E S, z.dir e = 1 := by
      by_contra hnone; push Not at hnone
      have h0 : ∑ e ∈ E S, z.dir e = 0 :=
        Finset.sum_eq_zero fun e he ↦ (hbz' e (hEA S he)).resolve_right (hnone e he)
      linarith
    have hM_le : M ≤ ∑ e ∈ E S, M * z.dir e := by
      have := Finset.single_le_sum (fun e he ↦ mul_nonneg hM_nn (hbz.bounds (hEA S he)).1) he₀
      rwa [hz1, mul_one] at this
    have hsum_le_card : ∑ u ∈ S, vars.y u ≤ (S.card : ℝ) := by
      calc ∑ u ∈ S, vars.y u ≤ ∑ _u ∈ S, (1 : ℝ) :=
            Finset.sum_le_sum fun u hu ↦ by
              rcases hbin u (Finset.mem_sdiff.mp (hS hu)).1 with h0 | h1 <;> linarith
        _ = (S.card : ℝ) := by simp
    have hsdiff : L.validDrive \ {root} = L.validDrive.erase root := by
      ext u; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
    have hcard_nat : S.card ≤ L.validDrive.card - 1 := by
      simpa [hsdiff, Finset.card_erase_of_mem hroot] using Finset.card_le_card hS
    have hcard_real : (S.card : ℝ) ≤ L.defaultBigM := by
      rw [defaultBigM_def]
      have hcast : (S.card : ℝ) ≤ ((L.validDrive.card - 1 : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      rwa [Nat.cast_sub hposD, Nat.cast_one] at hcast
    exact (hsum_le_card.trans (hcard_real.trans hM)).trans hM_le
  · push Not at hact
    have hlhs0 : ∑ u ∈ S, vars.y u = 0 := Finset.sum_eq_zero fun u hu ↦
      (hbin u (Finset.mem_sdiff.mp (hS hu)).1).resolve_right (hact u hu)
    linarith

/-- **Extreme ray property of `F₃(S)` (`main_v3.tex:1506–1516`)**: for any nonempty connected
subset `S ⊆ D \ {(r, s)}`, `oneWayExitDualRayF3 S` cannot be decomposed on `(D, A)` as a positive
conic combination of two non-proportional directions in `L.OneWayExitDualCone`. -/
theorem oneWayExitDualRayF3_isExtreme {L : GridLot μ ν} {S : Finset (Fin μ × Fin ν)}
    (hS : S ⊆ L.validDrive \ {L.exit}) (hne : S.Nonempty) (hconn : L.TwoWayConnectedOn S) :
    ¬ ∃ (lam₁ lam₂ : ℝ) (d₁ d₂ : TwoWayDualAssignment μ ν),
        0 < lam₁ ∧ 0 < lam₂ ∧ L.OneWayExitDualCone d₁ ∧ L.OneWayExitDualCone d₂ ∧
        ((∃ u ∈ L.validDrive, d₁.alpha u ≠ 0) ∨ (∃ e ∈ L.gridArcs, d₁.beta e ≠ 0)) ∧
        ((∃ u ∈ L.validDrive, d₂.alpha u ≠ 0) ∨ (∃ e ∈ L.gridArcs, d₂.beta e ≠ 0)) ∧
        (∀ u ∈ L.validDrive,
          (L.oneWayExitDualRayF3 S).alpha u = lam₁ * d₁.alpha u + lam₂ * d₂.alpha u) ∧
        (∀ e ∈ L.gridArcs,
          (L.oneWayExitDualRayF3 S).beta e = lam₁ * d₁.beta e + lam₂ * d₂.beta e) ∧
        ¬ ∃ c : ℝ, 0 < c ∧
          (∀ u ∈ L.validDrive, d₂.alpha u = c * d₁.alpha u) ∧
          (∀ e ∈ L.gridArcs, d₂.beta e = c * d₁.beta e) := by
  rintro ⟨lam₁, lam₂, d₁, d₂, hlam₁, hlam₂, hd₁, hd₂, hnz₁, hnz₂, hca, hcb, hnot⟩
  have hconn_rev : L.reverseLot.TwoWayConnectedOn S := by
    rw [twoWayConnectedOn_def] at hconn ⊢; rw [reverseLot_driveDigraph]; exact hconn
  refine twoWayDualRayE3_isExtreme (L := L.reverseLot) hS hne hconn_rev
    ⟨lam₁, lam₂, swapDual d₁, swapDual d₂, hlam₁, hlam₂,
      reverseLot_twoWayDualCone_iff.mpr hd₁, reverseLot_twoWayDualCone_iff.mpr hd₂,
      ?_, ?_, ?_, ?_, ?_⟩
  · rcases hnz₁ with ⟨u, hu, hne0⟩ | ⟨e, he, hne0⟩
    · exact Or.inl ⟨u, hu, hne0⟩
    · exact Or.inr ⟨e.swap, swap_mem_gridArcs_iff.mpr he,
        by simpa only [swapDual_beta, Prod.swap_swap] using hne0⟩
  · rcases hnz₂ with ⟨u, hu, hne0⟩ | ⟨e, he, hne0⟩
    · exact Or.inl ⟨u, hu, hne0⟩
    · exact Or.inr ⟨e.swap, swap_mem_gridArcs_iff.mpr he,
        by simpa only [swapDual_beta, Prod.swap_swap] using hne0⟩
  · intro u hu; rw [← swapDual_oneWayExitDualRayF3]; simp only [swapDual_alpha]; exact hca u hu
  · intro e he; rw [← swapDual_oneWayExitDualRayF3]; simp only [swapDual_beta]
    exact hcb e.swap (swap_mem_gridArcs_iff.mpr he)
  · rintro ⟨c, hc, hα, hβ⟩
    exact hnot ⟨c, hc, fun u hu ↦ hα u hu, fun e he ↦ by
      simpa only [swapDual_beta, Prod.swap_swap] using hβ e.swap (swap_mem_gridArcs_iff.mpr he)⟩

private noncomputable def oneWayRealSupply (L : GridLot μ ν) (vars : LayoutAssignment μ ν)
    (u : Fin μ × Fin ν) : ℝ :=
  if u = L.entrance then (∑ v ∈ L.validDrive, vars.y v) - 1
  else if u ∈ L.validDrive then -vars.y u else 0

private lemma exists_flow_of_oneWaySimplifiedCut {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (hent : L.entrance ∈ L.validDrive) (hnn : L.NonnegLayout vars)
    (hy_ent : vars.y L.entrance = 1) (hznn : ∀ e ∈ L.gridArcs, 0 ≤ z.dir e) (hM : 0 ≤ M)
    (hcut : ∀ S : Finset (Fin μ × Fin ν), S ⊆ L.validDrive \ {L.entrance} →
      ∑ u ∈ S, vars.y u ≤
        ∑ e ∈ L.gridArcs with e.1 ∈ S ∧ e.2 ∈ L.validDrive \ S, M * z.dir e) :
    ∃ f : FlowAssignment μ ν, L.TwoWayFlowOrigin vars f ∧ L.TwoWayFlowDest vars f ∧
      L.FlowNonneg f ∧ L.OneWayFlowUpperBound f z M := by
  classical
  have hnn_y := ((L.nonnegLayout_def vars).mp hnn).2.2
  let lo : TauCeti.Assignment L.driveDigraph.AdjHom ℝ := fun _ _ _ ↦ 0
  let hi : TauCeti.Assignment L.driveDigraph.AdjHom ℝ := L.oneWayFlowHiAssign z M
  let b : Fin μ × Fin ν → ℝ := L.oneWayRealSupply vars
  have hlo : lo ≤ hi := fun u v e ↦ by
    dsimp [lo, hi]; rw [oneWayFlowHiAssign_def]; split_ifs
    · exact le_rfl
    · exact mul_nonneg hM (hznn (u, v) (mem_gridArcs.mpr e.down))
  have hbalance : ∑ u : Fin μ × Fin ν, b u = 0 := by
    have hsub : ∑ u : Fin μ × Fin ν, b u = ∑ u ∈ L.validDrive, b u := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun u _ huD ↦ ?_
      have hne : u ≠ L.entrance := fun h ↦ huD (h ▸ hent)
      dsimp [b, oneWayRealSupply]; rw [ite_eq_right hne, ite_eq_right huD]
    rw [hsub, ← Finset.add_sum_erase L.validDrive b hent]
    have hhead : b L.entrance = (∑ v ∈ L.validDrive, vars.y v) - 1 := by
      dsimp [b, oneWayRealSupply]; rw [ite_eq_left rfl]
    have htail : ∑ u ∈ L.validDrive.erase L.entrance, b u =
        - ∑ u ∈ L.validDrive.erase L.entrance, vars.y u := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun u hu ↦ ?_
      obtain ⟨hne, huD⟩ := Finset.mem_erase.mp hu
      dsimp [b, oneWayRealSupply]; rw [ite_eq_right hne, ite_eq_left huD]
    linarith [Finset.add_sum_erase L.validDrive vars.y hent]
  have hhoffman : ∀ S : Finset (Fin μ × Fin ν),
      (∑ u ∈ S, b u) + TauCeti.arrowSum lo S Sᶜ ≤ TauCeti.arrowSum hi Sᶜ S := by
    intro S
    have hlo0 : TauCeti.arrowSum lo S Sᶜ = 0 := by rw [TauCeti.arrowSum_def]; simp [lo]
    have hhi_nn : 0 ≤ TauCeti.arrowSum hi Sᶜ S := TauCeti.arrowSum_nonneg hlo Sᶜ S
    rw [hlo0, add_zero]
    by_cases hentS : L.entrance ∈ S
    · have hbS : ∑ u ∈ S, b u = ∑ u ∈ L.validDrive \ S, vars.y u := by
        have hcomp := Finset.sum_add_sum_compl S b
        have hbSc : ∑ u ∈ Sᶜ, b u = - ∑ u ∈ L.validDrive \ S, vars.y u := by
          have hfilter : Sᶜ.filter (· ∈ L.validDrive) = L.validDrive \ S := by
            ext u; simp [Finset.mem_filter, Finset.mem_compl, Finset.mem_sdiff, and_comm]
          rw [← Finset.sum_neg_distrib, ← hfilter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hne : u ≠ L.entrance := fun h ↦ (Finset.mem_compl.mp hu) (h ▸ hentS)
          dsimp [b, oneWayRealSupply]; rw [ite_eq_right hne]
        linarith
      let T := L.validDrive \ S
      have hT_sub : T ⊆ L.validDrive \ {L.entrance} := fun u hu ↦ Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp hu).1, fun h ↦
          (Finset.mem_sdiff.mp hu).2 (Finset.mem_singleton.mp h ▸ hentS)⟩
      have harcs_eq :
          ∑ e ∈ L.gridArcs with e.1 ∈ Sᶜ ∧ e.2 ∈ S,
              (if e.1 = L.entrance then (0 : ℝ) else M * z.dir e) =
            ∑ e ∈ L.gridArcs with e.1 ∈ T ∧ e.2 ∈ L.validDrive \ T, M * z.dir e := by
        have hfilt_eq : L.gridArcs.filter (fun e ↦ e.1 ∈ Sᶜ ∧ e.2 ∈ S) =
            L.gridArcs.filter (fun e ↦ e.1 ∈ T ∧ e.2 ∈ L.validDrive \ T) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_sdiff, T]
          refine ⟨fun ⟨he, h1, h2⟩ ↦ ⟨he, ⟨(driveDigraph_adj.mp (mem_gridArcs.mp he)).1, h1⟩,
              ⟨(driveDigraph_adj.mp (mem_gridArcs.mp he)).2.1, fun h ↦ h.2 h2⟩⟩,
            fun ⟨he, h1, h2⟩ ↦ ⟨he, h1.2, by by_contra hno; exact h2.2 ⟨h2.1, hno⟩⟩⟩
        rw [hfilt_eq]; refine Finset.sum_congr rfl fun e he ↦ ?_
        have hne : e.1 ≠ L.entrance := fun h ↦
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).2.1).2 (h ▸ hentS)
        rw [ite_eq_right hne]
      have harcs_arrow :
          TauCeti.arrowSum hi Sᶜ S =
            ∑ e ∈ L.gridArcs with e.1 ∈ Sᶜ ∧ e.2 ∈ S,
              (if e.1 = L.entrance then (0 : ℝ) else M * z.dir e) := by
        have hhi_fn : hi =
            (fun u v (_ : L.driveDigraph.AdjHom u v) ↦
              (fun e ↦ if e.1 = L.entrance then (0 : ℝ) else M * z.dir e) (u, v) :
              TauCeti.Assignment L.driveDigraph.AdjHom ℝ) := rfl
        rw [hhi_fn]
        convert arrowSum_eq_sum_gridArcs
          (fun e ↦ if e.1 = L.entrance then (0 : ℝ) else M * z.dir e) Sᶜ S
      rw [hbS, harcs_arrow, harcs_eq]; exact hcut T hT_sub
    · have hb_le : ∑ u ∈ S, b u ≤ 0 := Finset.sum_nonpos fun u hu ↦ by
        have hne : u ≠ L.entrance := fun h ↦ hentS (h ▸ hu)
        dsimp [b, oneWayRealSupply]; rw [ite_eq_right hne]
        split_ifs with huD
        · exact neg_nonpos.mpr (hnn_y u huD)
        · exact le_rfl
      exact hb_le.trans hhi_nn
  obtain ⟨gf⟩ := (TauCeti.ExcessFlow.nonempty_iff hlo).mpr ⟨hbalance, hhoffman⟩
  let f : FlowAssignment μ ν :=
    { flow := fun e ↦ if h : L.driveDigraph.Adj e.1 e.2 then gf.val ⟨h⟩ else 0 }
  have hgrid_eq : L.toGridAssignment f = gf.val := by
    funext a c e; rw [toGridAssignment_def]; dsimp [f]; rw [dite_eq_left e.down]
  have hnn_f : ∀ e ∈ L.gridArcs, 0 ≤ f.flow e := fun ⟨u, v⟩ huv ↦ by
    have hadj := mem_gridArcs.mp huv; dsimp [f]; rw [dite_eq_left hadj]
    exact gf.mem_Icc.1 _ _ ⟨hadj⟩
  have hub_f : ∀ e ∈ L.gridArcs, f.flow e ≤ M * z.dir e := fun ⟨u, v⟩ huv ↦ by
    have hadj := mem_gridArcs.mp huv
    have hhi_e := gf.mem_Icc.2 _ _ ⟨hadj⟩; dsimp [hi] at hhi_e
    rw [oneWayFlowHiAssign_def] at hhi_e
    dsimp [f]; rw [dite_eq_left hadj]; split_ifs at hhi_e
    · exact hhi_e.trans (mul_nonneg hM (hznn (u, v) huv))
    · exact hhi_e
  refine ⟨f, (twoWayFlowOrigin_def L vars f).mpr fun u hu ↦ ?_,
    (twoWayFlowDest_def L vars f).mpr ?_, (flowNonneg_def L f).mpr hnn_f,
    (L.oneWayFlowUpperBound_def f z M).mpr hub_f⟩
  · obtain ⟨huD, hu_not⟩ := Finset.mem_sdiff.mp hu
    have hu_ne : u ≠ L.entrance := fun h ↦ hu_not (Finset.mem_singleton.mpr h)
    have hex_eq := gf.excessAt_eq u
    rw [← hgrid_eq, excessAt_toGridAssignment] at hex_eq
    dsimp [b, oneWayRealSupply] at hex_eq; rw [ite_eq_right hu_ne, ite_eq_left huD] at hex_eq
    linarith
  · have hex_eq := gf.excessAt_eq L.entrance
    rw [← hgrid_eq, excessAt_toGridAssignment] at hex_eq
    dsimp [b, oneWayRealSupply] at hex_eq; rw [ite_eq_left rfl] at hex_eq
    have hout0 : ∑ v ∈ L.driveAdjSet L.entrance, f.flow (L.entrance, v) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hadj := mem_driveAdjSet.mp hv
      have hhi_e := gf.mem_Icc.2 _ _ ⟨hadj⟩; dsimp [hi] at hhi_e
      rw [oneWayFlowHiAssign_def, ite_eq_left rfl] at hhi_e
      have hge := hnn_f (L.entrance, v) (mem_gridArcs.mpr hadj)
      have hle : f.flow (L.entrance, v) ≤ 0 := by dsimp [f]; rw [dite_eq_left hadj]; exact hhi_e
      linarith
    linarith

/-- **Benders dual characterization (`eq:simplified_cut_1w_a`, `main_v3.tex:1477–1484`)**:
for any `(vars, z)` with `vars ≥ 0`, `y_{pq} = 1`, `z ≥ 0` on `A`, and `0 ≤ M`, all entrance dual
cone points give nonnegative objective iff the simplified cut `eq:simplified_cut_1w_a` holds for
all `S ⊆ D \ {(p, q)}`. -/
theorem oneWayEntranceDualObj_nonneg_iff_simplifiedCut {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (hent : L.entrance ∈ L.validDrive) (hnn : L.NonnegLayout vars)
    (hy_ent : vars.y L.entrance = 1) (hznn : ∀ e ∈ L.gridArcs, 0 ≤ z.dir e) (hM : 0 ≤ M) :
    (∀ d : TwoWayDualAssignment μ ν, L.TwoWayDualCone d →
      0 ≤ L.oneWayEntranceDualObj vars z M d) ↔
      (∀ S : Finset (Fin μ × Fin ν), S ⊆ L.validDrive \ {L.entrance} →
        ∑ u ∈ S, vars.y u ≤
          ∑ e ∈ L.gridArcs with e.1 ∈ S ∧ e.2 ∈ L.validDrive \ S, M * z.dir e) := by
  constructor
  · intro hdual S hS
    have h0 := hdual (L.twoWayDualRayE3 S) (twoWayDualRayE3_mem_cone hS)
    rw [oneWayEntranceDualObj_def] at h0
    have hent_not : L.entrance ∉ S := fun h ↦
      (Finset.mem_sdiff.mp (hS h)).2 (Finset.mem_singleton_self _)
    have hterm2 : ((∑ u ∈ L.validDrive, vars.y u) - 1) *
        (L.twoWayDualRayE3 S).alpha L.entrance = 0 := by simp [twoWayDualRayE3_alpha, hent_not]
    have hsum1 : ∑ u ∈ L.validDrive \ {L.entrance}, vars.y u * (L.twoWayDualRayE3 S).alpha u =
        - ∑ u ∈ S, vars.y u := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_subset hS]
      · exact Finset.sum_congr rfl fun u hu ↦ by simp [twoWayDualRayE3_alpha, hu]
      · intro u _ huS; simp [twoWayDualRayE3_alpha, huS]
    have hsum3 : ∑ e ∈ L.gridArcs, M * z.dir e * (L.twoWayDualRayE3 S).beta e =
        ∑ e ∈ L.gridArcs with e.1 ∈ S ∧ e.2 ∈ L.validDrive \ S, M * z.dir e := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun e he ↦ ?_
      simp only [twoWayDualRayE3_beta, he, true_and]; split_ifs <;> ring
    linarith
  · intro hcut d hd
    obtain ⟨f, horig, hdest, hnn_f, hub_f⟩ :=
      exists_flow_of_oneWaySimplifiedCut hent hnn hy_ent hznn hM hcut
    have hsub : L.OneWayEntranceBendersSubproblem vars f z M :=
      (L.oneWayEntranceBendersSubproblem_def vars f z M).mpr
        ⟨fun u hu ↦ ((L.twoWayFlowOrigin_def vars f).mp horig u hu).symm.le,
         ((L.twoWayFlowDest_def vars f).mp hdest).le, hub_f, hnn_f⟩
    exact oneWayEntranceBenders_weakDuality hsub hd

/-- **Benders dual characterization (`eq:simplified_cut_1w_b`, `main_v3.tex:1517–1524`)**:
for any `(vars, z)` with `vars ≥ 0`, `y_{rs} = 1`, `z ≥ 0` on `A`, and `0 ≤ M`, all exit dual
cone points give nonnegative objective iff the simplified cut `eq:simplified_cut_1w_b` holds for
all `S ⊆ D \ {(r, s)}`. -/
theorem oneWayExitDualObj_nonneg_iff_simplifiedCut {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (hexit : L.exit ∈ L.validDrive) (hnn : L.NonnegLayout vars)
    (hy_exit : vars.y L.exit = 1) (hznn : ∀ e ∈ L.gridArcs, 0 ≤ z.dir e) (hM : 0 ≤ M) :
    (∀ d : TwoWayDualAssignment μ ν, L.OneWayExitDualCone d →
      0 ≤ L.oneWayExitDualObj vars z M d) ↔
      (∀ S : Finset (Fin μ × Fin ν), S ⊆ L.validDrive \ {L.exit} →
        ∑ u ∈ S, vars.y u ≤
          ∑ e ∈ L.gridArcs with e.1 ∈ L.validDrive \ S ∧ e.2 ∈ S, M * z.dir e) := by
  have hrev_dual :
      (∀ d : TwoWayDualAssignment μ ν, L.OneWayExitDualCone d →
          0 ≤ L.oneWayExitDualObj vars z M d) ↔
        (∀ d' : TwoWayDualAssignment μ ν, L.reverseLot.TwoWayDualCone d' →
          0 ≤ L.reverseLot.oneWayEntranceDualObj vars (swapDir z) M d') := by
    constructor
    · intro h d' hd'
      have h0 := h (swapDual d') (reverseLot_twoWayDualCone_iff.mp (swapDual_swapDual d' ▸ hd'))
      rwa [← reverseLot_oneWayEntranceDualObj_eq, swapDual_swapDual] at h0
    · intro h d hd
      rw [← reverseLot_oneWayEntranceDualObj_eq]
      exact h (swapDual d) (reverseLot_twoWayDualCone_iff.mpr hd)
  have hznn_rev : ∀ e ∈ L.reverseLot.gridArcs, 0 ≤ (swapDir z).dir e := fun e he ↦ by
    rw [reverseLot_gridArcs] at he; rw [swapDir_dir]
    exact hznn e.swap (swap_mem_gridArcs_iff.mpr he)
  rw [hrev_dual, oneWayEntranceDualObj_nonneg_iff_simplifiedCut (L := L.reverseLot) hexit
    (reverseLot_nonnegLayout_iff.mpr hnn) hy_exit hznn_rev hM]
  refine forall₂_congr fun S _ ↦ ?_
  rw [reverseLot_gridArcs, reverseLot_validDrive]; simp only [swapDir_dir]
  rw [sum_gridArcs_filter_swap_cut S (L.validDrive \ S) (fun e ↦ M * z.dir e)]

/-- Exact equivalence between the two simplified Benders cuts
(`eq:simplified_cut_1w_a`–`eq:simplified_cut_1w_b`) and the one-way edge-cut constraints
`(34)–(35)` on binary `(vars, z)` with `M ≥ L.defaultBigM`. -/
theorem oneWaySimplifiedCuts_iff_edgeCuts {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} {M : ℝ} (hent : L.entrance ∈ L.validDrive)
    (hexit : L.exit ∈ L.validDrive) (hb : L.BinaryLayout vars) (hbz : L.BinaryDirection z)
    (hM : L.defaultBigM ≤ M) :
    ((∀ S : Finset (Fin μ × Fin ν), S ⊆ L.validDrive \ {L.entrance} →
        ∑ u ∈ S, vars.y u ≤
          ∑ e ∈ L.gridArcs with e.1 ∈ S ∧ e.2 ∈ L.validDrive \ S, M * z.dir e) ∧
      (∀ S : Finset (Fin μ × Fin ν), S ⊆ L.validDrive \ {L.exit} →
        ∑ u ∈ S, vars.y u ≤
          ∑ e ∈ L.gridArcs with e.1 ∈ L.validDrive \ S ∧ e.2 ∈ S, M * z.dir e)) ↔
      (L.OneWayEntranceEdgeCut vars z ∧ L.OneWayExitEdgeCut vars z) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [oneWayEntranceEdgeCut_def]; intro W hW m hm
      obtain ⟨hW_sub, hW_root, -⟩ := (L.isOneWayPartition_def L.entrance W).mp hW
      have hS_sub : L.validDrive \ W ⊆ L.validDrive \ {L.entrance} := fun u hu ↦
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu).1, fun h ↦
          (Finset.mem_sdiff.mp hu).2 (Finset.mem_singleton.mp h ▸ hW_root)⟩
      have hcut := h1 (L.validDrive \ W) hS_sub
      rw [Finset.sdiff_sdiff_eq_self hW_sub] at hcut
      exact contrapositive_edgeCut_step hb hbz (Finset.filter_subset _ _) hcut
        Finset.sdiff_subset hm
    · rw [oneWayExitEdgeCut_def]; intro W hW m hm
      obtain ⟨hW_sub, hW_root, -⟩ := (L.isOneWayPartition_def L.exit W).mp hW
      have hS_sub : L.validDrive \ W ⊆ L.validDrive \ {L.exit} := fun u hu ↦
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu).1, fun h ↦
          (Finset.mem_sdiff.mp hu).2 (Finset.mem_singleton.mp h ▸ hW_root)⟩
      have hcut := h2 (L.validDrive \ W) hS_sub
      rw [Finset.sdiff_sdiff_eq_self hW_sub] at hcut
      exact contrapositive_edgeCut_step hb hbz (Finset.filter_subset _ _) hcut
        Finset.sdiff_subset hm
  · intro hcuts
    obtain ⟨hu1, hu2⟩ := (oneWayEdgeCuts_iff_unrestricted hent hexit hb hbz).mp hcuts
    refine ⟨simplifiedCut_of_pointwiseCut hent hb hbz hM
        (fun S ↦ L.gridArcs.filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ L.validDrive \ S)
        (fun _ ↦ Finset.filter_subset _ _) fun S hS m hmS ↦ ?_,
      simplifiedCut_of_pointwiseCut hexit hb hbz hM
        (fun S ↦ L.gridArcs.filter fun e ↦ e.1 ∈ L.validDrive \ S ∧ e.2 ∈ S)
        (fun _ ↦ Finset.filter_subset _ _) fun S hS m hmS ↦ ?_⟩
    · have hentW : L.entrance ∈ L.validDrive \ S := Finset.mem_sdiff.mpr
        ⟨hent, fun h ↦ (Finset.mem_sdiff.mp (hS h)).2 (Finset.mem_singleton_self _)⟩
      have hm_diff : m ∈ L.validDrive \ (L.validDrive \ S) := by
        rw [Finset.sdiff_sdiff_eq_self (hS.trans Finset.sdiff_subset)]; exact hmS
      have hsum_z := hu1 (L.validDrive \ S) Finset.sdiff_subset hentW m hm_diff
      rwa [Finset.sdiff_sdiff_eq_self (hS.trans Finset.sdiff_subset)] at hsum_z
    · have hexitW : L.exit ∈ L.validDrive \ S := Finset.mem_sdiff.mpr
        ⟨hexit, fun h ↦ (Finset.mem_sdiff.mp (hS h)).2 (Finset.mem_singleton_self _)⟩
      have hm_diff : m ∈ L.validDrive \ (L.validDrive \ S) := by
        rw [Finset.sdiff_sdiff_eq_self (hS.trans Finset.sdiff_subset)]; exact hmS
      have hsum_z := hu2 (L.validDrive \ S) Finset.sdiff_subset hexitW m hm_diff
      rwa [Finset.sdiff_sdiff_eq_self (hS.trans Finset.sdiff_subset)] at hsum_z

/-- Exact equivalence between existence of upper-bound-only one-way flows `(f, g)` for fixed
binary `(vars, z)` with `M ≥ L.defaultBigM` and active directed reachability
`L.OneWayDirectedConnected vars z`. -/
theorem oneWayConnectivityUB_exists_iff_directedConnected {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (hent : L.entrance ∈ L.validDrive) (hexit : L.exit ∈ L.validDrive)
    (hb : L.BinaryLayout vars) (hfix : L.FixedOneWayDrive vars)
    (hzt : L.OneWayDirectionTail vars z) (hzh : L.OneWayDirectionHead vars z)
    (hanti : L.OneWayAntiParallel z) (hbz : L.BinaryDirection z) (hM : L.defaultBigM ≤ M) :
    (∃ f g : FlowAssignment μ ν, L.OneWayConnectivityUB vars f g z M) ↔
      L.OneWayDirectedConnected vars z := by
  constructor
  · rintro ⟨f, g, hconn⟩
    rcases (L.oneWayConnectivityUB_def vars f g z M).mp hconn with
      ⟨hf_orig, -, hf_nn, -, hg_orig, hg_nn, hf_ub, hg_ub, -, -, -, -⟩
    exact (oneWayEdgeCuts_iff_directedConnected hent hexit hb hbz).mp
      (proposition4_oneWayEdgeCuts_of_flow hb hbz hf_orig hf_ub hf_nn hg_orig hg_ub hg_nn)
  · intro hdir
    obtain ⟨hcut_ent, hcut_exit⟩ := (oneWaySimplifiedCuts_iff_edgeCuts hent hexit hb hbz hM).mpr
      ((oneWayEdgeCuts_iff_directedConnected hent hexit hb hbz).mpr hdir)
    have hy_ent : vars.y L.entrance = 1 := (L.fixedOneWayDrive_def vars).mp hfix L.entrance
      (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    have hy_exit : vars.y L.exit = 1 := (L.fixedOneWayDrive_def vars).mp hfix L.exit
      (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hznn : ∀ e ∈ L.gridArcs, 0 ≤ z.dir e := fun e he ↦ (hbz.bounds he).1
    have hM_nn : 0 ≤ M := (defaultBigM_nonneg_of_entrance hent).trans hM
    obtain ⟨f, hf1, hf2, hf3, hf4⟩ :=
      exists_flow_of_oneWaySimplifiedCut hent hb.nonneg hy_ent hznn hM_nn hcut_ent
    have hcut_rev : ∀ S ⊆ L.reverseLot.validDrive \ {L.reverseLot.entrance},
        ∑ u ∈ S, vars.y u ≤
          ∑ e ∈ L.reverseLot.gridArcs with e.1 ∈ S ∧ e.2 ∈ L.reverseLot.validDrive \ S,
            M * (swapDir z).dir e := fun S hS ↦ by
      rw [reverseLot_gridArcs, reverseLot_validDrive]; simp only [swapDir_dir]
      rw [sum_gridArcs_filter_swap_cut S (L.validDrive \ S) (fun e ↦ M * z.dir e)]
      exact hcut_exit S (by simpa [reverseLot_validDrive, reverseLot_entrance] using hS)
    have hznn_rev : ∀ e ∈ L.reverseLot.gridArcs, 0 ≤ (swapDir z).dir e := fun e he ↦ by
      rw [reverseLot_gridArcs] at he; rw [swapDir_dir]
      exact hznn e.swap (swap_mem_gridArcs_iff.mpr he)
    obtain ⟨g', hg1, hg2, hg3, hg4⟩ := exists_flow_of_oneWaySimplifiedCut (L := L.reverseLot)
      hexit (reverseLot_nonnegLayout_iff.mpr hb.nonneg) hy_exit hznn_rev hM_nn hcut_rev
    let g := swapFlow g'
    exact ⟨f, g, (L.oneWayConnectivityUB_def vars f g z M).mpr
      ⟨hf1, hf2, hf3,
       reverseLot_twoWayFlowDest_iff.mp (by dsimp [g]; rw [swapFlow_swapFlow]; exact hg2),
       reverseLot_twoWayFlowOrigin_iff.mp (by dsimp [g]; rw [swapFlow_swapFlow]; exact hg1),
       reverseLot_flowNonneg_iff.mp (by dsimp [g]; rw [swapFlow_swapFlow]; exact hg3),
       hf4,
       reverseLot_flowUpperBound_iff.mp (by dsimp [g]; rw [swapFlow_swapFlow]; exact hg4),
       hzt, hzh, hanti, hbz⟩⟩

/-- **Sharp Repaired Theorem 2 (`main_v3.tex:1460–1526`)**: for `M ≥ L.defaultBigM` and
`0 < L.driveWidth`, the upper-bound-only one-way flow formulation `F^{flow, ub}_{1W}`
(`OneWayMIPUBFeasible`, matching the Appendix A Benders subproblems) and the strengthened cut
formulation `F^{CCC}_{1W}` (`OneWayCCCFeasible`) induce the exact same feasible `(vars, z)`. -/
theorem theorem2_oneWayFlowUB_iff_oneWayCCC {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} {M : ℝ} (hent : L.entrance ∈ L.validDrive)
    (hexit : L.exit ∈ L.validDrive) (hw : 0 < L.driveWidth) (hM : L.defaultBigM ≤ M) :
    (∃ f g : FlowAssignment μ ν, L.OneWayMIPUBFeasible vars f g z M) ↔
      L.OneWayCCCFeasible vars z := by
  rw [oneWayCCCFeasible_iff_branchCutFeasible hw]
  constructor
  · rintro ⟨f, g, hmip⟩
    obtain ⟨hcut1, hcut2⟩ := proposition4_oneWayEdgeCuts_of_mipUB hmip
    obtain ⟨hsp, hacc, hconn, hfix, hb⟩ := (L.oneWayMIPUBFeasible_def vars f g z M).mp hmip
    rcases (L.oneWayConnectivityUB_def vars f g z M).mp hconn with
      ⟨-, -, -, -, -, -, -, -, hzt, hzh, hanti, hbz⟩
    exact (L.oneWayBranchCutFeasible_def vars z).mpr
      ⟨hsp, hacc, hzt, hzh, hanti, hfix, hbz, hb, hcut1, hcut2⟩
  · intro hbc
    obtain ⟨hsp, hacc, hzt, hzh, hanti, hfix, hbz, hb, hcut1, hcut2⟩ :=
      (L.oneWayBranchCutFeasible_def vars z).mp hbc
    have hdir := (oneWayEdgeCuts_iff_directedConnected hent hexit hb hbz).mp ⟨hcut1, hcut2⟩
    obtain ⟨f, g, hconn⟩ := (oneWayConnectivityUB_exists_iff_directedConnected
      hent hexit hb hfix hzt hzh hanti hbz hM).mpr hdir
    exact ⟨f, g, (L.oneWayMIPUBFeasible_def vars f g z M).mpr ⟨hsp, hacc, hconn, hfix, hb⟩⟩

/-- Literal `(3)`-only counterpart of sharp repaired Theorem 2 between `OneWayMIPUBFeasibleLit`
and `OneWayCCCFeasibleLit`. -/
theorem theorem2_oneWayFlowUBLit_iff_oneWayCCCLit {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℝ}
    (hent : L.entrance ∈ L.validDrive) (hexit : L.exit ∈ L.validDrive)
    (hw : 0 < L.driveWidth) (hM : L.defaultBigM ≤ M) :
    (∃ f g : FlowAssignment μ ν, L.OneWayMIPUBFeasibleLit vars f g z M) ↔
      L.OneWayCCCFeasibleLit vars z := by
  rw [oneWayCCCFeasibleLit_iff_branchCutFeasibleLit hw]
  constructor
  · rintro ⟨f, g, hmip⟩
    obtain ⟨hcut1, hcut2⟩ := proposition4_oneWayEdgeCuts_of_mipUBLit hmip
    obtain ⟨hsp, hacc, hconn, hfix, hb⟩ := (L.oneWayMIPUBFeasibleLit_def vars f g z M).mp hmip
    rcases (L.oneWayConnectivityUB_def vars f g z M).mp hconn with
      ⟨-, -, -, -, -, -, -, -, hzt, hzh, hanti, hbz⟩
    exact (L.oneWayBranchCutFeasibleLit_def vars z).mpr
      ⟨hsp, hacc, hzt, hzh, hanti, hfix, hbz, hb, hcut1, hcut2⟩
  · intro hbc
    obtain ⟨hsp, hacc, hzt, hzh, hanti, hfix, hbz, hb, hcut1, hcut2⟩ :=
      (L.oneWayBranchCutFeasibleLit_def vars z).mp hbc
    have hdir := (oneWayEdgeCuts_iff_directedConnected hent hexit hb hbz).mp ⟨hcut1, hcut2⟩
    obtain ⟨f, g, hconn⟩ := (oneWayConnectivityUB_exists_iff_directedConnected
      hent hexit hb hfix hzt hzh hanti hbz hM).mpr hdir
    exact ⟨f, g, (L.oneWayMIPUBFeasibleLit_def vars f g z M).mpr ⟨hsp, hacc, hconn, hfix, hb⟩⟩

end BendersOneWayEquiv

end GridLot

end Papers.arxiv_2506_09961
