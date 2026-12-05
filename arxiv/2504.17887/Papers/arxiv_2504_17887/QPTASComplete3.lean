module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Searching in trees with
   $k$-up-modular cost functions", arXiv:2504.17887, https://arxiv.org/abs/2504.17887. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17887.QPTASComplete1

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-Decomposition Completeness: 2-Boundary Left-First Split Step

Proves step completeness `candSplit2LeftFirst_complete` for the asymmetric 2-boundary split
transition of the QPTAS dynamic program.

All proofs rely strictly on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_17887

open SimpleGraph Cslib.Algorithms.Lean

section Split2LeftFirstCompleteness

universe u

variable {V : Type u}

/-- Step completeness for `candSplit2LeftFirst` (`vFL ∈ P(a, m) \ {m}`, `vFR ∈ P(m, b)`). -/
theorem candSplit2LeftFirst_complete [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S L R M : Finset V} (hS : IsSubtreeSet T S) {D : SearchTree V} (hD : IsDecisionTree T S D)
    {w : V → ℕ} (hw : ∀ v, 1 ≤ w v) {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hW : W < K * Δ)
    (hcost : D.natCost w ≤ W) {a b m vFL vFR : V}
    (haS : a ∈ S) (hbS : b ∈ S) (hmS : m ∈ S) (hab : a ≠ b) (ham : a ≠ m) (hbm : b ≠ m)
    (hT_L : IsSubtreeSet T (insert a (insert m L)))
    (hT_R : IsSubtreeSet T (insert m (insert b R)))
    (hT_M : IsSubtreeSet T (insert m M))
    (haL : a ∉ L) (hmL : m ∉ L) (hbL : b ∉ L)
    (haR : a ∉ R) (hmR : m ∉ R) (hbR : b ∉ R)
    (haM : a ∉ M) (hmM : m ∉ M) (hbM : b ∉ M)
    (hdisjLR : Disjoint L R) (hdisjLM : Disjoint L M) (hdisjRM : Disjoint R M)
    (hvFL_P : vFL ∈ treePathVerts T hT a m) (hvFL_ne_m : vFL ≠ m)
    (hvFL_all : ∀ x ∈ treePathVerts T hT a b, x ≠ vFL → vFL ∈ D.strictAncestors x)
    (hvFR_P : vFR ∈ treePathVerts T hT m b)
    (hvFR_all : ∀ x ∈ treePathVerts T hT m b, x ≠ vFR → vFR ∈ D.strictAncestors x)
    {tL tR : DPTable2 V K W Δ} {tS : DPTable1 V K W Δ}
    {πL πR : Profile2 K W Δ} {πS : Profile1 K W Δ} {pL pR : Plan2 V K} {pS : Plan1 V K}
    (htL : tL πL = some pL) (htR : tR πR = some pR) (htS : tS πS = some pS)
    (hML : Profile2Matches D w hK L a m vFL πL) (hMR : Profile2Matches D w hK R m b vFR πR)
    (hMS : Profile1Matches D w hK M m πS) :
    ∃ π p, candSplit2LeftFirst w a b m tL tR tS (πL, πR, πS) = some (π, p) ∧
      Profile2Matches D w hK (insert m (L ∪ R ∪ M)) a b vFL π := by
  have hnd := hD.nodupVerts
  have haV : a ∈ D.verts := hD.verts_eq.symm ▸ haS
  have hbV : b ∈ D.verts := hD.verts_eq.symm ▸ hbS
  have hmV : m ∈ D.verts := hD.verts_eq.symm ▸ hmS
  have hPab_eq : treePathVerts T hT a b = treePathVerts T hT a m ∪ treePathVerts T hT m b :=
    treePathVerts_union_of_inter_singleton hT hT_L hT_R
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (fun x hx1 hx2 ↦ by
        rcases Finset.mem_insert.mp hx2 with rfl | hx2'
        · rfl
        · rcases Finset.mem_insert.mp hx2' with rfl | hxR
          · rcases Finset.mem_insert.mp hx1 with h1 | h1
            · exact absurd h1.symm hab
            · rcases Finset.mem_insert.mp h1 with h2 | h2
              · exact h2
              · exact absurd h2 hbL
          · rcases Finset.mem_insert.mp hx1 with rfl | hx1'
            · exact absurd hxR haR
            · rcases Finset.mem_insert.mp hx1' with rfl | hxL
              · rfl
              · exact absurd hxR (Finset.disjoint_left.mp hdisjLR hxL))
  have hvFL_in_L : vFL ∈ insert a L := by
    have h1 := treePathVerts_subset_of_isSubtreeSet hT hT_L
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hvFL_P
    rcases Finset.mem_insert.mp h1 with rfl | h1'
    · exact Finset.mem_insert_self _ _
    · rcases Finset.mem_insert.mp h1' with rfl | hL'
      · exact absurd rfl hvFL_ne_m
      · exact Finset.mem_insert_of_mem hL'
  have hvFR_in_R : vFR ∈ insert m (insert b R) :=
    treePathVerts_subset_of_isSubtreeSet hT hT_R
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hvFR_P
  have hvFL_ne_b : vFL ≠ b := fun h ↦ by
    subst h
    rcases Finset.mem_insert.mp hvFL_in_L with h1 | h1 <;> [exact hab h1.symm; exact hbL h1]
  have hvFL_not_R : vFL ∉ R := fun h ↦ by
    rcases Finset.mem_insert.mp hvFL_in_L with rfl | hL'
    · exact haR h
    · exact Finset.disjoint_left.mp hdisjLR hL' h
  have hvFL_not_M : vFL ∉ M := fun h ↦ by
    rcases Finset.mem_insert.mp hvFL_in_L with rfl | hL'
    · exact haM h
    · exact Finset.disjoint_left.mp hdisjLM hL' h
  have hvFL_ne_vFR : vFL ≠ vFR := fun h ↦ by
    subst h; rcases Finset.mem_insert.mp hvFR_in_R with h1 | h1'
    · exact hvFL_ne_m h1
    · rcases Finset.mem_insert.mp h1' with h2 | h2
      · exact hvFL_ne_b h2
      · exact hvFL_not_R h2
  have hvFL_anc_vFR : vFL ∈ D.strictAncestors vFR :=
    hvFL_all vFR (hPab_eq ▸ Finset.mem_union_right _ hvFR_P) hvFL_ne_vFR.symm
  have hvFL_anc_m : vFL ∈ D.strictAncestors m :=
    hvFL_all m (hPab_eq ▸ Finset.mem_union_left _ (right_mem_treePathVerts hT a m)) hvFL_ne_m.symm
  have hvFL_anc_b : vFL ∈ D.strictAncestors b :=
    hvFL_all b (right_mem_treePathVerts hT a b) hvFL_ne_b.symm
  have hvFL_V : vFL ∈ D.verts := SearchTree.strictAncestors_subset_verts D m hvFL_anc_m
  have hvFR_V : vFR ∈ D.verts := hD.verts_eq.symm ▸
    treePathVerts_subset_of_isSubtreeSet hT hS hmS hbS hvFR_P
  have hvFL_le_a : vFL = a ∨ vFL ∈ D.strictAncestors a := by
    by_cases h : vFL = a
    · exact Or.inl h
    · exact Or.inr (hvFL_all a (left_mem_treePathVerts hT a b) (Ne.symm h))
  have hvFR_le_m : vFR = m ∨ vFR ∈ D.strictAncestors m := by
    by_cases h : vFR = m
    · exact Or.inl h
    · exact Or.inr (hvFR_all m (left_mem_treePathVerts hT m b) (Ne.symm h))
  have hvFR_le_b : vFR = b ∨ vFR ∈ D.strictAncestors b := by
    by_cases h : vFR = b
    · exact Or.inl h
    · exact Or.inr (hvFR_all b (right_mem_treePathVerts hT m b) (Ne.symm h))
  obtain ⟨hmL_eq, hrAL, hrBL, hrFL, hfwL, hpreSL, hpreBL, hpASL, hpABL, hpBSL, hpBBL,
    hgtL, hltL, hbigL⟩ := hML
  obtain ⟨hmR_eq, hrAR, hrBR, hrFR, hfwR, hpreSR, hpreBR, hpASR, hpABR, hpBSR, hpBBR,
    hgtR, hltR, hbigR⟩ := hMR
  obtain ⟨hrAS, hSs, hSb⟩ := hMS
  set rM := πL.rB
  set rFL := πL.rFork
  set rFR := πR.rFork
  set fWL := πL.forkW.1
  set fWR := πR.forkW.1
  set isBigL := decide (Δ ≤ fWL)
  set C := insert m (L ∪ R ∪ M)
  -- Key separation facts for `R`, `M`, `L`!
  have hRM_sep_vFL : ∀ u ∈ R ∪ M, u ∈ D.strictAncestors a ↔ u ∈ D.strictAncestors vFL := by
    intro u hu
    have huv : u ≠ vFL := fun h ↦ by
      subst h
      rcases Finset.mem_union.mp hu with h1 | h1 <;> [exact hvFL_not_R h1; exact hvFL_not_M h1]
    have hP : vFL ∈ treePathVerts T hT a u := by
      rcases Finset.mem_union.mp hu with huR | huM
      · have hEq := treePathVerts_union_of_inter_singleton hT hT_L hT_R
          (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huR))
          (fun x hx1 hx2 ↦ by
            rcases Finset.mem_insert.mp hx2 with rfl | hx2'
            · rfl
            · rcases Finset.mem_insert.mp hx2' with rfl | hxR
              · rcases Finset.mem_insert.mp hx1 with h1 | h1
                · exact absurd h1.symm hab
                · rcases Finset.mem_insert.mp h1 with h2 | h2
                  · exact h2
                  · exact absurd h2 hbL
              · rcases Finset.mem_insert.mp hx1 with rfl | hx1'
                · exact absurd hxR haR
                · rcases Finset.mem_insert.mp hx1' with rfl | hxL
                  · rfl
                  · exact absurd hxR (Finset.disjoint_left.mp hdisjLR hxL))
        rw [hEq]; exact Finset.mem_union_left _ hvFL_P
      · have hEq := treePathVerts_union_of_inter_singleton hT hT_L hT_M
          (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem huM)
          (fun x hx1 hx2 ↦ by
            rcases Finset.mem_insert.mp hx2 with rfl | hxM
            · rfl
            · rcases Finset.mem_insert.mp hx1 with rfl | hx1'
              · exact absurd hxM haM
              · rcases Finset.mem_insert.mp hx1' with rfl | hxL
                · rfl
                · exact absurd hxM (Finset.disjoint_left.mp hdisjLM hxL))
        rw [hEq]; exact Finset.mem_union_left _ hvFL_P
    exact mem_strictAncestors_iff_of_path_sep hT hD hP huv hvFL_le_a
  have hLM_sep_vFR : ∀ u ∈ L ∪ M, u ∈ D.strictAncestors b ↔ u ∈ D.strictAncestors vFR := by
    intro u hu
    have hvFR_not_LM : vFR ∉ L ∪ M := fun h ↦ by
      rcases Finset.mem_insert.mp hvFR_in_R with rfl | h1
      · rcases Finset.mem_union.mp h with h2 | h2 <;> [exact hmL h2; exact hmM h2]
      · rcases Finset.mem_insert.mp h1 with rfl | hR'
        · rcases Finset.mem_union.mp h with h2 | h2 <;> [exact hbL h2; exact hbM h2]
        · rcases Finset.mem_union.mp h with h2 | h2
          · exact Finset.disjoint_left.mp hdisjLR h2 hR'
          · exact Finset.disjoint_left.mp hdisjRM hR' h2
    have huv : u ≠ vFR := fun h ↦ hvFR_not_LM (h ▸ hu)
    have hP : vFR ∈ treePathVerts T hT b u := by
      have hvFR_bm : vFR ∈ treePathVerts T hT b m := by rw [treePathVerts_symm hT]; exact hvFR_P
      have hT_R' : IsSubtreeSet T (insert b (insert m R)) := by rwa [Finset.insert_comm]
      rcases Finset.mem_union.mp hu with huL | huM
      · have hEq := treePathVerts_union_of_inter_singleton hT hT_R' hT_L
          (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huL))
          (fun x hx1 hx2 ↦ by
            rcases Finset.mem_insert.mp hx1 with rfl | hx1'
            · rcases Finset.mem_insert.mp hx2 with h1 | h1
              · exact absurd h1.symm hab
              · rcases Finset.mem_insert.mp h1 with h2 | h2
                · exact h2
                · exact absurd h2 hbL
            · rcases Finset.mem_insert.mp hx1' with rfl | hxR
              · rfl
              · rcases Finset.mem_insert.mp hx2 with rfl | hx2'
                · exact absurd hxR haR
                · rcases Finset.mem_insert.mp hx2' with rfl | hxL
                  · rfl
                  · exact absurd hxR (Finset.disjoint_left.mp hdisjLR hxL))
        rw [hEq]; exact Finset.mem_union_left _ hvFR_bm
      · have hEq := treePathVerts_union_of_inter_singleton hT hT_R' hT_M
          (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem huM)
          (fun x hx1 hx2 ↦ by
            rcases Finset.mem_insert.mp hx2 with rfl | hxM
            · rfl
            · rcases Finset.mem_insert.mp hx1 with rfl | hx1'
              · exact absurd hxM hbM
              · rcases Finset.mem_insert.mp hx1' with rfl | hxR
                · rfl
                · exact absurd hxM (Finset.disjoint_left.mp hdisjRM hxR))
        rw [hEq]; exact Finset.mem_union_left _ hvFR_bm
    exact mem_strictAncestors_iff_of_path_sep hT hD hP huv hvFR_le_b
  -- Basic slot/mode guards
  have hmL_ne : πL.mode ≠ .beforeB := by
    rw [hmL_eq]; by_cases ha : vFL = a <;> simp [ha, hvFL_ne_m]
  have hrRA : πR.rA = rM := hrAR.trans hrBL.symm
  have hrSA : πS.rA = rM := hrAS.trans hrBL.symm
  have hFL_FR : rFL.1 ≤ rFR.1 := by
    rw [hrFL, hrFR]; exact dtSlot_le_of_mem hnd hK hΔ hW hcost hvFR_V hvFL_anc_vFR
  have hFL_FR_b : Δ ≤ fWL → rFL.1 < rFR.1 := fun hb ↦ by
    rw [hrFL, hrFR]; exact dtSlot_lt_of_mem_big hnd hK hΔ hW hcost hvFR_V hvFL_anc_vFR (hfwL ▸ hb)
  have hFL_B : rFL.1 ≤ πR.rB.1 := by
    rw [hrFL, hrBR]; exact dtSlot_le_of_mem hnd hK hΔ hW hcost hbV hvFL_anc_b
  -- All subsets of `D.strictAncestors m`:
  have hLpre_sub_m : L ∩ D.strictAncestors vFL ⊆ D.strictAncestors m := fun u hu ↦
    SearchTree.strictAncestors_trans hnd hvFL_anc_m
      (Finset.mem_insert_of_mem (Finset.mem_inter.mp hu).2)
  have hRpre_sub_m : R ∩ D.strictAncestors vFR ⊆ D.strictAncestors m := fun u hu ↦ by
    rcases hvFR_le_m with rfl | hvm
    · exact (Finset.mem_inter.mp hu).2
    · exact SearchTree.strictAncestors_trans hnd hvm
        (Finset.mem_insert_of_mem (Finset.mem_inter.mp hu).2)
  have hLpost_sub_m : (L.erase vFL) ∩ (D.strictAncestors m \ D.strictAncestors vFL) ⊆
      D.strictAncestors m := fun u hu ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2).1
  have hRpostA_sub_m : (R.erase vFR) ∩ (D.strictAncestors m \ D.strictAncestors vFR) ⊆
      D.strictAncestors m := fun u hu ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2).1
  -- Disjointness of big vertices in `D.strictAncestors m`
  have hLS_pre : ∀ r : Fin K, r < rFL → (πL.preB r).1 = 0 ∨ (πS.b r).1 = 0 := fun r _ ↦ by
    rw [hpreBL r, hSb r]
    exact dtBig_disjoint_zero hnd hK hΔ hW hcost hLpre_sub_m Finset.inter_subset_right
      (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjLM) r
  have hLSR_pre : ∀ r : Fin K, r < rFL →
      ((πL.preB r).1 = 0 ∧ (πS.b r).1 = 0) ∨ (πR.preB r).1 = 0 := fun r _ ↦ by
    have hd1 : Disjoint (L ∩ D.strictAncestors vFL) (M ∩ D.strictAncestors m) :=
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjLM
    have hd2 : Disjoint ((L ∩ D.strictAncestors vFL) ∪ (M ∩ D.strictAncestors m))
        (R ∩ D.strictAncestors vFR) :=
      Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjLR,
         Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjRM.symm⟩
    rcases dtBig_disjoint_zero hnd hK hΔ hW hcost
        (Finset.union_subset hLpre_sub_m Finset.inter_subset_right) hRpre_sub_m hd2 r with h0 | h0
    · rw [dtBig_union D w K Δ hK hd1, ← hpreBL r, ← hSb r] at h0; left; omega
    · right; rw [hpreBR r, h0]
  have hLS_post : ∀ r : Fin K, rFL ≤ r → (πL.postBB r).1 = 0 ∨ (πS.b r).1 = 0 := fun r _ ↦ by
    rw [hpBBL r, hSb r]
    exact dtBig_disjoint_zero hnd hK hΔ hW hcost hLpost_sub_m Finset.inter_subset_right
      (Disjoint.mono (fun u hu ↦ Finset.erase_subset vFL L (Finset.mem_inter.mp hu).1)
        Finset.inter_subset_left hdisjLM) r
  have hR_post : ∀ r : Fin K, rFL ≤ r → r < rFR →
      (πR.preB r).1 = 0 ∨ ((πL.postBB r).1 = 0 ∧ (πS.b r).1 = 0) := fun r _ _ ↦ by
    have hd1 : Disjoint ((L.erase vFL) ∩ (D.strictAncestors m \ D.strictAncestors vFL))
        (M ∩ D.strictAncestors m) :=
      Disjoint.mono (fun u hu ↦ Finset.erase_subset vFL L (Finset.mem_inter.mp hu).1)
        Finset.inter_subset_left hdisjLM
    have hd2 : Disjoint (R ∩ D.strictAncestors vFR)
        (((L.erase vFL) ∩ (D.strictAncestors m \ D.strictAncestors vFL)) ∪
          (M ∩ D.strictAncestors m)) :=
      Finset.disjoint_union_right.mpr
        ⟨Disjoint.mono Finset.inter_subset_left
          (fun u hu ↦ Finset.erase_subset vFL L (Finset.mem_inter.mp hu).1) hdisjLR.symm,
         Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjRM⟩
    rcases dtBig_disjoint_zero hnd hK hΔ hW hcost hRpre_sub_m
        (Finset.union_subset hLpost_sub_m Finset.inter_subset_right) hd2 r with h0 | h0
    · left; rw [hpreBR r, h0]
    · rw [dtBig_union D w K Δ hK hd1, ← hpBBL r, ← hSb r] at h0; right; omega
  have hR_aft : ∀ r : Fin K, rFR ≤ r →
      (πR.postAB r).1 = 0 ∨ ((πL.postBB r).1 = 0 ∧ (πS.b r).1 = 0) := fun r _ ↦ by
    have hd1 : Disjoint ((L.erase vFL) ∩ (D.strictAncestors m \ D.strictAncestors vFL))
        (M ∩ D.strictAncestors m) :=
      Disjoint.mono (fun u hu ↦ Finset.erase_subset vFL L (Finset.mem_inter.mp hu).1)
        Finset.inter_subset_left hdisjLM
    have hd2 : Disjoint ((R.erase vFR) ∩ (D.strictAncestors m \ D.strictAncestors vFR))
        (((L.erase vFL) ∩ (D.strictAncestors m \ D.strictAncestors vFL)) ∪
          (M ∩ D.strictAncestors m)) :=
      Finset.disjoint_union_right.mpr
        ⟨Disjoint.mono (fun u hu ↦ Finset.erase_subset vFR R (Finset.mem_inter.mp hu).1)
          (fun u hu ↦ Finset.erase_subset vFL L (Finset.mem_inter.mp hu).1) hdisjLR.symm,
         Disjoint.mono (fun u hu ↦ Finset.erase_subset vFR R (Finset.mem_inter.mp hu).1)
          Finset.inter_subset_left hdisjRM⟩
    rcases dtBig_disjoint_zero hnd hK hΔ hW hcost hRpostA_sub_m
        (Finset.union_subset hLpost_sub_m Finset.inter_subset_right) hd2 r with h0 | h0
    · left; rw [hpABR r, h0]
    · rw [dtBig_union D w K Δ hK hd1, ← hpBBL r, ← hSb r] at h0; right; omega
  have hltB : Δ ≤ fWR → πR.mode ≠ .beforeB → rFR.1 < πR.rB.1 := fun hb hne ↦ by
    have hne_b : vFR ≠ b := fun h ↦ hne (by simp [hmR_eq, h, hbm])
    rw [hrFR, hrBR]
    exact dtSlot_lt_of_mem_big hnd hK hΔ hW hcost hbV
      (hvFR_all b (right_mem_treePathVerts hT m b) (Ne.symm hne_b)) (hfwR ▸ hb)
  have hltM : Δ ≤ fWR → πR.mode ≠ .beforeA → rFR.1 < rM.1 := fun hb hne ↦ by
    have hne_m : vFR ≠ m := fun h ↦ hne (by simp [hmR_eq, h])
    rw [hrFR, hrBL]
    exact dtSlot_lt_of_mem_big hnd hK hΔ hW hcost hmV
      (hvFR_all m (left_mem_treePathVerts hT m b) (Ne.symm hne_m)) (hfwR ▸ hb)
  have hLSbig_FR : Δ ≤ fWR → πR.mode ≠ .beforeA →
      (πL.postBB rFR).1 = 0 ∧ (πS.b rFR).1 = 0 := fun hb hne ↦ by
    have hne_m : vFR ≠ m := fun h ↦ hne (by simp [hmR_eq, h])
    have hvFR_anc_m : vFR ∈ D.strictAncestors m :=
      hvFR_all m (left_mem_treePathVerts hT m b) (Ne.symm hne_m)
    have hvFR_not_L : vFR ∉ L := fun h ↦ by
      rcases Finset.mem_insert.mp hvFR_in_R with h1 | h1
      · exact hne_m h1
      · rcases Finset.mem_insert.mp h1 with rfl | hR'
        · exact hbL h
        · exact Finset.disjoint_left.mp hdisjLR h hR'
    have hvFR_not_M : vFR ∉ M := fun h ↦ by
      rcases Finset.mem_insert.mp hvFR_in_R with h1 | h1
      · exact hne_m h1
      · rcases Finset.mem_insert.mp h1 with rfl | hR'
        · exact hbM h
        · exact Finset.disjoint_left.mp hdisjRM hR' h
    constructor
    · rw [hpBBL rFR]
      rcases dtBig_disjoint_zero hnd hK hΔ hW hcost hLpost_sub_m
          (Finset.singleton_subset_iff.mpr hvFR_anc_m)
          (by rw [Finset.disjoint_singleton_right]; exact fun h ↦
            hvFR_not_L (Finset.erase_subset vFL L (Finset.mem_inter.mp h).1)) rFR with h0 | h0
      · exact h0
      · rw [dtBig_singleton, ← hrFR] at h0
        simp only [show Δ ≤ w vFR from hfwR ▸ hb, and_self, ↓reduceIte] at h0
        have := hw vFR; omega
    · rw [hSb rFR]
      rcases dtBig_disjoint_zero hnd hK hΔ hW hcost Finset.inter_subset_right
          (Finset.singleton_subset_iff.mpr hvFR_anc_m)
          (by rw [Finset.disjoint_singleton_right]; exact fun h ↦
            hvFR_not_M (Finset.mem_inter.mp h).1) rFR with h0 | h0
      · exact h0
      · rw [dtBig_singleton, ← hrFR] at h0
        simp only [show Δ ≤ w vFR from hfwR ▸ hb, and_self, ↓reduceIte] at h0
        have := hw vFR; omega
  have hRprebig_FL : Δ ≤ fWL → (πR.preB rFL).1 = 0 := fun hb ↦ by
    rw [hpreBR rFL]
    rcases dtBig_disjoint_zero hnd hK hΔ hW hcost hRpre_sub_m
        (Finset.singleton_subset_iff.mpr hvFL_anc_m)
        (by rw [Finset.disjoint_singleton_right]; exact fun h ↦
          hvFL_not_R (Finset.mem_inter.mp h).1) rFL with h0 | h0
    · exact h0
    · rw [dtBig_singleton, ← hrFL] at h0
      simp only [show Δ ≤ w vFL from hfwL ▸ hb, and_self, ↓reduceIte] at h0
      have := hw vFL; omega
  have hSbig_FL : Δ ≤ fWL → (πS.b rFL).1 = 0 := fun hb ↦ by
    rw [hSb rFL]
    rcases dtBig_disjoint_zero hnd hK hΔ hW hcost Finset.inter_subset_right
        (Finset.singleton_subset_iff.mpr hvFL_anc_m)
        (by rw [Finset.disjoint_singleton_right]; exact fun h ↦
          hvFL_not_M (Finset.mem_inter.mp h).1) rFL with h0 | h0
    · exact h0
    · rw [dtBig_singleton, ← hrFL] at h0
      simp only [show Δ ≤ w vFL from hfwL ▸ hb, and_self, ↓reduceIte] at h0
      have := hw vFL; omega
  -- `m`-branch small and prefix bounds (`πR.mode ≠ .beforeA`)
  set A_m := ((R.erase vFR) ∪ (L.erase vFL) ∪ M) ∩ D.strictAncestors m
  have hdRL_m : Disjoint ((R.erase vFR) ∩ D.strictAncestors m)
      ((L.erase vFL) ∩ D.strictAncestors m) :=
    Disjoint.mono (fun u hu ↦ Finset.erase_subset vFR R (Finset.mem_inter.mp hu).1)
      (fun u hu ↦ Finset.erase_subset vFL L (Finset.mem_inter.mp hu).1) hdisjLR.symm
  have hdRLM_m : Disjoint (((R.erase vFR) ∩ D.strictAncestors m) ∪
      ((L.erase vFL) ∩ D.strictAncestors m)) (M ∩ D.strictAncestors m) :=
    Finset.disjoint_union_left.mpr
      ⟨Disjoint.mono (fun u hu ↦ Finset.erase_subset vFR R (Finset.mem_inter.mp hu).1)
        Finset.inter_subset_left hdisjRM,
       Disjoint.mono (fun u hu ↦ Finset.erase_subset vFL L (Finset.mem_inter.mp hu).1)
        Finset.inter_subset_left hdisjLM⟩
  have hAm_un : A_m = ((R.erase vFR) ∩ D.strictAncestors m) ∪
      ((L.erase vFL) ∩ D.strictAncestors m) ∪ (M ∩ D.strictAncestors m) := by
    simp only [A_m, Finset.union_inter_distrib_right]
  have hpostM_s_le : ∀ r : Fin K,
      (πR.postAS r).1 + suffixSmallWeights rFR (decide (Δ ≤ fWR))
        (fun j ↦ (πL.postBS j).1 + suffixSmallWeights rFL isBigL (fun i ↦ (πS.s i).1) j) r ≤
      dtSmall D w K Δ hK A_m r := fun r ↦ by
    rw [hAm_un, dtSmall_union D w K Δ hK hdRLM_m, dtSmall_union D w K Δ hK hdRL_m]
    have h1 : (πR.postAS r).1 ≤ dtSmall D w K Δ hK ((R.erase vFR) ∩ D.strictAncestors m) r :=
      le_trans (Nat.le_add_left _ _) (hpASR r)
    have h2 : (πL.postBS r).1 ≤ dtSmall D w K Δ hK ((L.erase vFL) ∩ D.strictAncestors m) r :=
      le_trans (Nat.le_add_left _ _) (hpBSL r)
    have h3 : suffixSmallWeights rFL isBigL (fun i ↦ (πS.s i).1) r ≤
        dtSmall D w K Δ hK (M ∩ D.strictAncestors m) r := by
      rw [suffixSmallWeights_apply]; split_ifs
      · exact hSs r
      · exact Nat.zero_le _
    have h4 : suffixSmallWeights rFR (decide (Δ ≤ fWR))
        (fun j ↦ (πL.postBS j).1 + suffixSmallWeights rFL isBigL (fun i ↦ (πS.s i).1) j) r ≤
        (πL.postBS r).1 + suffixSmallWeights rFL isBigL (fun i ↦ (πS.s i).1) r := by
      have hgen : ∀ (r₀ : Fin K) (b : Bool) (f : Fin K → ℕ) (r : Fin K),
          suffixSmallWeights r₀ b f r ≤ f r := fun r₀ b f r ↦ by
        rw [suffixSmallWeights_apply]; split_ifs <;> omega
      exact hgen _ _ _ _
    omega
  have hsm_lt : πR.mode ≠ .beforeA → ∀ r : Fin K,
      (πR.postAS r).1 + suffixSmallWeights rFR (decide (Δ ≤ fWR))
        (fun j ↦ (πL.postBS j).1 + suffixSmallWeights rFL isBigL (fun i ↦ (πS.s i).1) j) r <
        2 * Δ := fun _ r ↦ lt_of_le_of_lt (hpostM_s_le r)
    (dtSmall_lt_two_mul hnd hw hK hΔ hW hcost Finset.inter_subset_right r)
  have hpostM_b_eq : ∀ r : Fin K, rFR ≤ r →
      (πR.postAB r).1 + suffixBigWeights rFR
        (fun i ↦ (πL.postBB i).1 + suffixBigWeights rFL (fun l ↦ (πS.b l).1) i) r =
      dtBig D w K Δ hK A_m r := by
    intro r hr
    have hrFL_le_r : rFL ≤ r := le_trans hFL_FR hr
    simp only [suffixBigWeights_apply, hr, hrFL_le_r, ↓reduceIte]
    rw [hAm_un, dtBig_union D w K Δ hK hdRLM_m, dtBig_union D w K Δ hK hdRL_m,
      hpABR r, hpBBL r, hSb r]
    have hR_eq :
        dtBig D w K Δ hK ((R.erase vFR) ∩ (D.strictAncestors m \ D.strictAncestors vFR)) r =
        dtBig D w K Δ hK ((R.erase vFR) ∩ D.strictAncestors m) r := by
      rw [dtBig_eq_sum]; congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]
      refine ⟨fun ⟨⟨h1, h2, _⟩, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, h3, h4⟩,
        fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨⟨h1, h2, fun huv ↦ ?_⟩, h3, h4⟩⟩
      have hlt := dtSlot_lt_of_mem_big hnd hK hΔ hW hcost hvFR_V huv h3
      rw [h4, ← hrFR] at hlt; exact absurd hlt (not_lt.mpr hr)
    have hL_eq :
        dtBig D w K Δ hK ((L.erase vFL) ∩ (D.strictAncestors m \ D.strictAncestors vFL)) r =
        dtBig D w K Δ hK ((L.erase vFL) ∩ D.strictAncestors m) r := by
      rw [dtBig_eq_sum]; congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]
      refine ⟨fun ⟨⟨h1, h2, _⟩, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, h3, h4⟩,
        fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨⟨h1, h2, fun huv ↦ ?_⟩, h3, h4⟩⟩
      have hlt := dtSlot_lt_of_mem_big hnd hK hΔ hW hcost hvFL_V huv h3
      rw [h4, ← hrFL] at hlt; exact absurd hlt (not_lt.mpr hrFL_le_r)
    rw [hR_eq, hL_eq]; omega
  have hpref : πR.mode ≠ .beforeA → ∀ r : Fin K, rFR.1 ≤ r.1 → r.1 ≤ rM.1 →
      (Δ ≤ fWR → rFR.1 < r.1) →
      (0 < (πR.postAS r).1 + suffixSmallWeights rFR (decide (Δ ≤ fWR))
          (fun i ↦ (πL.postBS i).1 + suffixSmallWeights rFL isBigL (fun l ↦ (πS.s l).1) i) r ∨
       0 < (πR.postAB r).1 + suffixBigWeights rFR
          (fun i ↦ (πL.postBB i).1 + suffixBigWeights rFL (fun l ↦ (πS.b l).1) i) r ∨ r = rM) →
      (if Δ ≤ fWR then fWR else 0) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ rFR.1 ≤ j.1 ∧ j.1 < r.1),
          (((πR.postAS j).1 + suffixSmallWeights rFR (decide (Δ ≤ fWR))
              (fun i ↦ (πL.postBS i).1 +
                suffixSmallWeights rFL isBigL (fun l ↦ (πS.s l).1) i) j) +
           ((πR.postAB j).1 + suffixBigWeights rFR
              (fun i ↦ (πL.postBB i).1 +
                suffixBigWeights rFL (fun l ↦ (πS.b l).1) i) j))) < (r.1 - rFR.1 + 1) * Δ := by
    intro hne r hr1 hr2 hrbig hact
    have hne_m : vFR ≠ m := fun h ↦ hne (by simp [hmR_eq, h])
    have hv_in_m : vFR ∈ insert m (D.strictAncestors m) :=
      Finset.mem_insert_of_mem (hvFR_all m (left_mem_treePathVerts hT m b) (Ne.symm hne_m))
    have hv_not_Am : vFR ∉ A_m := fun h ↦ by
      have h1 := (Finset.mem_inter.mp h).1
      rcases Finset.mem_union.mp h1 with h2 | h2
      · rcases Finset.mem_union.mp h2 with h3 | h3
        · exact (Finset.mem_erase.mp h3).1 rfl
        · have hL' := Finset.erase_subset vFL L h3
          rcases Finset.mem_insert.mp hvFR_in_R with h4 | h4
          · exact hne_m h4
          · rcases Finset.mem_insert.mp h4 with rfl | hR'
            · exact hbL hL'
            · exact Finset.disjoint_left.mp hdisjLR hL' hR'
      · rcases Finset.mem_insert.mp hvFR_in_R with h4 | h4
        · exact hne_m h4
        · rcases Finset.mem_insert.mp h4 with rfl | hR'
          · exact hbM h2
          · exact Finset.disjoint_left.mp hdisjRM hR' h2
    let sEff : Fin K → ℕ := fun j ↦
      if rFR ≤ j then (πR.postAS j).1 + suffixSmallWeights rFR (decide (Δ ≤ fWR))
        (fun i ↦ (πL.postBS i).1 + suffixSmallWeights rFL isBigL (fun l ↦ (πS.s l).1) i) j
      else 0
    have hsEff_le : ∀ j, sEff j ≤ dtSmall D w K Δ hK A_m j := fun j ↦ by
      dsimp only [sEff]; split_ifs
      · exact hpostM_s_le j
      · exact Nat.zero_le _
    have hact' : 0 < sEff r ∨ 0 < dtBig D w K Δ hK A_m r ∨ r = dtSlot D w K Δ hK m := by
      rcases hact with h1 | h2 | h3
      · left; simp only [sEff, show rFR ≤ r from hr1, ↓reduceIte]; exact h1
      · right; left; rwa [← hpostM_b_eq r hr1]
      · right; right; exact h3.trans hrBL
    have hbound := dtPrefix_bound_of_active hnd hw hK hΔ hW hcost hmV hv_in_m
      Finset.inter_subset_right (fun _ ↦ hv_not_Am) hsEff_le (fun _ ↦ rfl)
      (hrFR ▸ hr1) (hrBL ▸ hr2) (fun h ↦ hrFR ▸ hrbig (hfwR.symm ▸ h)) hact'
    rw [← hrFR, ← hfwR] at hbound
    have hsum_eq :
        (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ rFR.1 ≤ j.1 ∧ j.1 < r.1),
          (sEff j + dtBig D w K Δ hK A_m j)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ rFR.1 ≤ j.1 ∧ j.1 < r.1),
          (((πR.postAS j).1 + suffixSmallWeights rFR (decide (Δ ≤ fWR))
              (fun i ↦ (πL.postBS i).1 +
                suffixSmallWeights rFL isBigL (fun l ↦ (πS.s l).1) i) j) +
           ((πR.postAB j).1 + suffixBigWeights rFR
              (fun i ↦ (πL.postBB i).1 +
                suffixBigWeights rFL (fun l ↦ (πS.b l).1) i) j)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : rFR ≤ j := (Finset.mem_filter.mp hj).2.1
      simp only [sEff, hj1, ↓reduceIte, hpostM_b_eq j hj1]
    rw [hsum_eq] at hbound; exact hbound
  -- Output profiles `outPreS/B` and `outPostBS/B`!
  let outPreS : Fin K → ℕ := fun r ↦
    (πL.preS r).1 + prefixSmallWeights rFL isBigL (fun j ↦ (πS.s j).1) r +
    prefixSmallWeights rFL isBigL (fun j ↦ (πR.preS j).1) r
  let outPreB : Fin K → ℕ := fun r ↦
    (πL.preB r).1 + prefixBigWeights rFL (fun j ↦ (πS.b j).1) r +
    prefixBigWeights rFL (fun j ↦ (πR.preB j).1) r
  let outPostBS := cluster1SplitOutS Δ πR.swap.mode rFR fWR
    (suffixSmallWeights rFL isBigL (fun j ↦ (πR.preS j).1)) (fun j ↦ (πR.postBS j).1)
    (fun j ↦ (πL.postBS j).1 + suffixSmallWeights rFL isBigL (fun i ↦ (πS.s i).1) j)
  let outPostBB := cluster1SplitOutB Δ πR.swap.mode rFR fWR
    (suffixBigWeights rFL (fun j ↦ (πR.preB j).1)) (fun j ↦ (πR.postBB j).1)
    (fun j ↦ (πL.postBB j).1 + suffixBigWeights rFL (fun i ↦ (πS.b i).1) j)
  -- Helper: `C ∩ D.strictAncestors vFL` splits into `L`, `M`, `R` (`m ∉ anc vFL`!)
  have hm_not_vFL : m ∉ D.strictAncestors vFL := SearchTree.strictAncestors_asymm hnd hvFL_anc_m
  have hC_anc_vFL : C ∩ D.strictAncestors vFL =
      (L ∩ D.strictAncestors vFL) ∪ (M ∩ D.strictAncestors vFL) ∪ (R ∩ D.strictAncestors vFL) := by
    ext x; simp only [C, Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | ((h1 | h1) | h1), hx⟩
      · exact absurd hx hm_not_vFL
      · exact Or.inl (Or.inl ⟨h1, hx⟩)
      · exact Or.inr ⟨h1, hx⟩
      · exact Or.inl (Or.inr ⟨h1, hx⟩)
    · rintro ((⟨h1, hx⟩ | ⟨h1, hx⟩) | ⟨h1, hx⟩)
      · exact ⟨Or.inr (Or.inl (Or.inl h1)), hx⟩
      · exact ⟨Or.inr (Or.inr h1), hx⟩
      · exact ⟨Or.inr (Or.inl (Or.inr h1)), hx⟩
  have hdLM_vFL : Disjoint (L ∩ D.strictAncestors vFL) (M ∩ D.strictAncestors vFL) :=
    Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjLM
  have hdLMR_vFL : Disjoint ((L ∩ D.strictAncestors vFL) ∪ (M ∩ D.strictAncestors vFL))
      (R ∩ D.strictAncestors vFL) :=
    Finset.disjoint_union_left.mpr
      ⟨Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjLR,
       Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjRM.symm⟩
  -- For `M ∩ anc(m)` and `R ∩ anc(vFR)`: slot `< rFL` (or `= rFL ∧ Δ ≤ w vFL`) forces `∈ anc(vFL)`!
  have hM_pre_eq : ∀ r : Fin K, (r < rFL ∨ (Δ ≤ w vFL ∧ r = rFL)) →
      dtSmall D w K Δ hK (M ∩ D.strictAncestors m) r =
        dtSmall D w K Δ hK (M ∩ D.strictAncestors vFL) r ∧
      dtBig D w K Δ hK (M ∩ D.strictAncestors m) r =
        dtBig D w K Δ hK (M ∩ D.strictAncestors vFL) r := by
    intro r hr
    have hflt : (M ∩ D.strictAncestors m).filter (fun u ↦ dtSlot D w K Δ hK u = r) =
        (M ∩ D.strictAncestors vFL).filter (fun u ↦ dtSlot D w K Δ hK u = r) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_inter]
      refine ⟨fun ⟨⟨huM, hum⟩, hsu⟩ ↦ ⟨⟨huM, ?_⟩, hsu⟩,
        fun ⟨⟨huM, huv⟩, hsu⟩ ↦ ⟨⟨huM, SearchTree.strictAncestors_trans hnd hvFL_anc_m
          (Finset.mem_insert_of_mem huv)⟩, hsu⟩⟩
      rcases hr with hlt | ⟨hbig, rfl⟩
      · exact mem_strictAncestors_of_slot_lt hnd hw hK hΔ hW hcost hmV hum
          (Finset.mem_insert_of_mem hvFL_anc_m) (by rw [hsu, ← hrFL]; exact hlt)
      · exact mem_strictAncestors_of_slot_le_big hnd hK hΔ hW hcost hum hvFL_anc_m
          (fun h ↦ hvFL_not_M (h ▸ huM)) hbig (by rw [hsu, ← hrFL])
    constructor
    · rw [dtSmall_eq_sum, dtSmall_eq_sum]
      have : ∀ X : Finset V, X.filter (fun u ↦ w u < Δ ∧ dtSlot D w K Δ hK u = r) =
          (X.filter (fun u ↦ dtSlot D w K Δ hK u = r)).filter (fun u ↦ w u < Δ) := fun X ↦ by
        ext u; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨h1, h2, h3⟩⟩
      rw [this, this, hflt]
    · rw [dtBig_eq_sum, dtBig_eq_sum]
      have : ∀ X : Finset V, X.filter (fun u ↦ Δ ≤ w u ∧ dtSlot D w K Δ hK u = r) =
          (X.filter (fun u ↦ dtSlot D w K Δ hK u = r)).filter (fun u ↦ Δ ≤ w u) := fun X ↦ by
        ext u; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨h1, h2, h3⟩⟩
      rw [this, this, hflt]
  have hR_pre_eq : ∀ r : Fin K, (r < rFL ∨ (Δ ≤ w vFL ∧ r = rFL)) →
      dtSmall D w K Δ hK (R ∩ D.strictAncestors vFR) r =
        dtSmall D w K Δ hK (R ∩ D.strictAncestors vFL) r ∧
      dtBig D w K Δ hK (R ∩ D.strictAncestors vFR) r =
        dtBig D w K Δ hK (R ∩ D.strictAncestors vFL) r := by
    intro r hr
    have hflt : (R ∩ D.strictAncestors vFR).filter (fun u ↦ dtSlot D w K Δ hK u = r) =
        (R ∩ D.strictAncestors vFL).filter (fun u ↦ dtSlot D w K Δ hK u = r) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_inter]
      refine ⟨fun ⟨⟨huR, hur⟩, hsu⟩ ↦ ⟨⟨huR, ?_⟩, hsu⟩,
        fun ⟨⟨huR, huv⟩, hsu⟩ ↦ ⟨⟨huR, SearchTree.strictAncestors_trans hnd hvFL_anc_vFR
          (Finset.mem_insert_of_mem huv)⟩, hsu⟩⟩
      rcases hr with hlt | ⟨hbig, rfl⟩
      · exact mem_strictAncestors_of_slot_lt hnd hw hK hΔ hW hcost hvFR_V hur
          (Finset.mem_insert_of_mem hvFL_anc_vFR) (by rw [hsu, ← hrFL]; exact hlt)
      · exact mem_strictAncestors_of_slot_le_big hnd hK hΔ hW hcost hur hvFL_anc_vFR
          (fun h ↦ hvFL_not_R (h ▸ huR)) hbig (by rw [hsu, ← hrFL])
    constructor
    · rw [dtSmall_eq_sum, dtSmall_eq_sum]
      have : ∀ X : Finset V, X.filter (fun u ↦ w u < Δ ∧ dtSlot D w K Δ hK u = r) =
          (X.filter (fun u ↦ dtSlot D w K Δ hK u = r)).filter (fun u ↦ w u < Δ) := fun X ↦ by
        ext u; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨h1, h2, h3⟩⟩
      rw [this, this, hflt]
    · rw [dtBig_eq_sum, dtBig_eq_sum]
      have : ∀ X : Finset V, X.filter (fun u ↦ Δ ≤ w u ∧ dtSlot D w K Δ hK u = r) =
          (X.filter (fun u ↦ dtSlot D w K Δ hK u = r)).filter (fun u ↦ Δ ≤ w u) := fun X ↦ by
        ext u; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨h1, h2, h3⟩⟩
      rw [this, this, hflt]
  -- 1. `outPreS r ≤ dtSmall (C ∩ anc vFL) r` and `outPreB r = dtBig (C ∩ anc vFL) r`!
  have houtPreS_le : ∀ r, outPreS r ≤ dtSmall D w K Δ hK (C ∩ D.strictAncestors vFL) r := fun r ↦ by
    rw [hC_anc_vFL, dtSmall_union D w K Δ hK hdLMR_vFL, dtSmall_union D w K Δ hK hdLM_vFL]
    dsimp only [outPreS]; simp only [prefixSmallWeights_apply]
    split_ifs with h1 h2
    · have h2 := (hM_pre_eq r (Or.inl h1)).1 ▸ hSs r
      have h3 := (hR_pre_eq r (Or.inl h1)).1 ▸ hpreSR r
      exact Nat.add_le_add (Nat.add_le_add (hpreSL r) h2) h3
    · have hbig : Δ ≤ w vFL := hfwL ▸ of_decide_eq_true ((Bool.and_eq_true _ _).mp h2).1
      have heq : r = rFL := of_decide_eq_true ((Bool.and_eq_true _ _).mp h2).2
      have hM := (hM_pre_eq r (Or.inr ⟨hbig, heq⟩)).1 ▸ hSs r
      have hR := (hR_pre_eq r (Or.inr ⟨hbig, heq⟩)).1 ▸ hpreSR r
      exact Nat.add_le_add (Nat.add_le_add (hpreSL r) hM) hR
    · exact le_trans (hpreSL r) (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))
  have houtPreB_eq : ∀ r, outPreB r = dtBig D w K Δ hK (C ∩ D.strictAncestors vFL) r := fun r ↦ by
    rw [hC_anc_vFL, dtBig_union D w K Δ hK hdLMR_vFL, dtBig_union D w K Δ hK hdLM_vFL]
    dsimp only [outPreB]; simp only [prefixBigWeights_apply]
    by_cases h1 : r < rFL
    · simp only [h1, ↓reduceIte]
      rw [hpreBL r, hSb r, hpreBR r, (hM_pre_eq r (Or.inl h1)).2, (hR_pre_eq r (Or.inl h1)).2]
    · simp only [h1, ↓reduceIte, add_zero]
      have hge : rFL ≤ r := not_lt.mp h1
      have hzero : ∀ X : Finset V, dtBig D w K Δ hK (X ∩ D.strictAncestors vFL) r = 0 := fun X ↦ by
        rw [dtBig_eq_sum]; rw [Finset.sum_eq_zero]; intro u hu
        simp only [Finset.mem_filter, Finset.mem_inter] at hu
        have hlt := dtSlot_lt_of_mem_big hnd hK hΔ hW hcost hvFL_V hu.1.2 hu.2.1
        rw [hu.2.2, ← hrFL] at hlt; exact absurd hlt (not_lt.mpr hge)
      rw [hpreBL r, hzero L, hzero M, hzero R]
  -- 2. `outPreS r + πL.postAS r ≤ dtSmall ((C.erase vFL) ∩ anc a) r`
  have hCer_eq : C.erase vFL = insert m ((L.erase vFL) ∪ R ∪ M) := by
    ext x; simp only [C, Finset.mem_erase, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨hx, rfl | ((h1 | h1) | h1)⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl ⟨hx, h1⟩))
      · exact Or.inr (Or.inl (Or.inr h1))
      · exact Or.inr (Or.inr h1)
    · rintro (rfl | ((⟨hx, h1⟩ | h1) | h1))
      · exact ⟨hvFL_ne_m.symm, Or.inl rfl⟩
      · exact ⟨hx, Or.inr (Or.inl (Or.inl h1))⟩
      · exact ⟨fun h ↦ hvFL_not_R (h ▸ h1), Or.inr (Or.inl (Or.inr h1))⟩
      · exact ⟨fun h ↦ hvFL_not_M (h ▸ h1), Or.inr (Or.inr h1)⟩
  have houtA_s_le : ∀ r, outPreS r + (πL.postAS r).1 ≤
      dtSmall D w K Δ hK ((C.erase vFL) ∩ D.strictAncestors a) r := fun r ↦ by
    have hLsub : (L.erase vFL) ∩ D.strictAncestors a ⊆ (C.erase vFL) ∩ D.strictAncestors a :=
      Finset.inter_subset_inter (fun x hx ↦ hCer_eq ▸ Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_union_left _ hx))) (Finset.Subset.refl _)
    have hMsub : M ∩ D.strictAncestors vFL ⊆ (C.erase vFL) ∩ D.strictAncestors a := fun x hx ↦ by
      simp only [Finset.mem_inter] at hx ⊢
      exact ⟨hCer_eq ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ hx.1),
        (hRM_sep_vFL x (Finset.mem_union_right _ hx.1)).mpr hx.2⟩
    have hRsub : R ∩ D.strictAncestors vFL ⊆ (C.erase vFL) ∩ D.strictAncestors a := fun x hx ↦ by
      simp only [Finset.mem_inter] at hx ⊢
      exact ⟨hCer_eq ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_right _ hx.1)), (hRM_sep_vFL x (Finset.mem_union_left _ hx.1)).mpr hx.2⟩
    have hd1 : Disjoint ((L.erase vFL) ∩ D.strictAncestors a) (M ∩ D.strictAncestors vFL) :=
      Disjoint.mono (fun x hx ↦ Finset.erase_subset vFL L (Finset.mem_inter.mp hx).1)
        Finset.inter_subset_left hdisjLM
    have hd2 : Disjoint (((L.erase vFL) ∩ D.strictAncestors a) ∪ (M ∩ D.strictAncestors vFL))
        (R ∩ D.strictAncestors vFL) :=
      Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono (fun x hx ↦ Finset.erase_subset vFL L (Finset.mem_inter.mp hx).1)
          Finset.inter_subset_left hdisjLR,
         Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjRM.symm⟩
    have hsum_le : dtSmall D w K Δ hK ((L.erase vFL) ∩ D.strictAncestors a) r +
        dtSmall D w K Δ hK (M ∩ D.strictAncestors vFL) r +
        dtSmall D w K Δ hK (R ∩ D.strictAncestors vFL) r ≤
        dtSmall D w K Δ hK ((C.erase vFL) ∩ D.strictAncestors a) r := by
      rw [← dtSmall_union D w K Δ hK hd1, ← dtSmall_union D w K Δ hK hd2]
      exact dtSmall_mono D w K Δ hK (Finset.union_subset (Finset.union_subset hLsub hMsub) hRsub) r
    dsimp only [outPreS]; simp only [prefixSmallWeights_apply]
    have hL_le := hpASL r
    split_ifs with h1 h2
    · have hM := (hM_pre_eq r (Or.inl h1)).1 ▸ hSs r
      have hR := (hR_pre_eq r (Or.inl h1)).1 ▸ hpreSR r
      omega
    · have hbig : Δ ≤ w vFL := hfwL ▸ of_decide_eq_true ((Bool.and_eq_true _ _).mp h2).1
      have heq : r = rFL := of_decide_eq_true ((Bool.and_eq_true _ _).mp h2).2
      have hM := (hM_pre_eq r (Or.inr ⟨hbig, heq⟩)).1 ▸ hSs r
      have hR := (hR_pre_eq r (Or.inr ⟨hbig, heq⟩)).1 ▸ hpreSR r
      omega
    · omega
  -- 3. `πL.postAB r = dtBig ((C.erase vFL) ∩ (anc a \ anc vFL)) r`
  have houtA_b_eq : ∀ r, (πL.postAB r).1 =
      dtBig D w K Δ hK ((C.erase vFL) ∩ (D.strictAncestors a \ D.strictAncestors vFL)) r := by
    intro r
    rw [hpABL r]; congr 1
    ext x; simp only [hCer_eq, Finset.mem_inter, Finset.mem_insert, Finset.mem_union,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨hxL, hxa, hxv⟩; exact ⟨Or.inr (Or.inl (Or.inl hxL)), hxa, hxv⟩
    · rintro ⟨rfl | ((hxL | hxR) | hxM), hxa, hxv⟩
      · have hP : vFL ∈ treePathVerts T hT a x := hvFL_P
        exact absurd
          ((mem_strictAncestors_iff_of_path_sep hT hD hP hvFL_ne_m.symm hvFL_le_a).mp hxa) hxv
      · exact ⟨hxL, hxa, hxv⟩
      · exact absurd ((hRM_sep_vFL x (Finset.mem_union_left _ hxR)).mp hxa) hxv
      · exact absurd ((hRM_sep_vFL x (Finset.mem_union_right _ hxM)).mp hxa) hxv
  -- 4. `outPreS r + outPostBS r ≤ dtSmall ((C.erase vFL) ∩ anc b) r` and
  --    `outPostBB r = dtBig ((C.erase vFL) ∩ (anc b \ anc vFL)) r`!
  -- Notice `outPostBS/B` is literally `cluster1SplitOutS/B` of `R.swap` (`b ↔ m`, fork `vFR`)
  -- combined with `LS := (L.erase vFL) ∪ M` (`postB_L` + `suffix(S)`), PLUS `outPreS`!
  have hLM_slot_lt : ∀ r : Fin K, r < rFR →
      (dtSmall D w K Δ hK ((L.erase vFL) ∩ D.strictAncestors m) r =
        dtSmall D w K Δ hK ((L.erase vFL) ∩ D.strictAncestors b) r ∧
       dtBig D w K Δ hK ((L.erase vFL) ∩ D.strictAncestors m) r =
        dtBig D w K Δ hK ((L.erase vFL) ∩ D.strictAncestors b) r) ∧
      (dtSmall D w K Δ hK (M ∩ D.strictAncestors m) r =
        dtSmall D w K Δ hK (M ∩ D.strictAncestors b) r ∧
       dtBig D w K Δ hK (M ∩ D.strictAncestors m) r =
        dtBig D w K Δ hK (M ∩ D.strictAncestors b) r) := by
    intro r hr
    have hgen : ∀ X : Finset V, X ⊆ L ∪ M →
        dtSmall D w K Δ hK (X ∩ D.strictAncestors m) r =
          dtSmall D w K Δ hK (X ∩ D.strictAncestors b) r ∧
        dtBig D w K Δ hK (X ∩ D.strictAncestors m) r =
          dtBig D w K Δ hK (X ∩ D.strictAncestors b) r := by
      intro X hX
      have hflt : (X ∩ D.strictAncestors m).filter (fun u ↦ dtSlot D w K Δ hK u = r) =
          (X ∩ D.strictAncestors b).filter (fun u ↦ dtSlot D w K Δ hK u = r) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_inter]
        constructor
        · rintro ⟨⟨huX, hum⟩, hsu⟩
          have hv_in_m : vFR ∈ insert m (D.strictAncestors m) := by
            rcases hvFR_le_m with rfl | hvm
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem hvm
          have huv := mem_strictAncestors_of_slot_lt hnd hw hK hΔ hW hcost hmV hum hv_in_m
            (by rw [hsu, ← hrFR]; exact hr)
          exact ⟨⟨huX, (hLM_sep_vFR u (hX huX)).mpr huv⟩, hsu⟩
        · rintro ⟨⟨huX, hub⟩, hsu⟩
          have huv := (hLM_sep_vFR u (hX huX)).mp hub
          have hum : u ∈ D.strictAncestors m := by
            rcases hvFR_le_m with rfl | hvm
            · exact huv
            · exact SearchTree.strictAncestors_trans hnd hvm (Finset.mem_insert_of_mem huv)
          exact ⟨⟨huX, hum⟩, hsu⟩
      constructor
      · rw [dtSmall_eq_sum, dtSmall_eq_sum]
        have : ∀ Y : Finset V, Y.filter (fun u ↦ w u < Δ ∧ dtSlot D w K Δ hK u = r) =
            (Y.filter (fun u ↦ dtSlot D w K Δ hK u = r)).filter (fun u ↦ w u < Δ) := fun Y ↦ by
          ext u; simp only [Finset.mem_filter]
          exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨h1, h2, h3⟩⟩
        rw [this, this, hflt]
      · rw [dtBig_eq_sum, dtBig_eq_sum]
        have : ∀ Y : Finset V, Y.filter (fun u ↦ Δ ≤ w u ∧ dtSlot D w K Δ hK u = r) =
            (Y.filter (fun u ↦ dtSlot D w K Δ hK u = r)).filter (fun u ↦ Δ ≤ w u) := fun Y ↦ by
          ext u; simp only [Finset.mem_filter]
          exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨h1, h2, h3⟩⟩
        rw [this, this, hflt]
    exact ⟨hgen (L.erase vFL) (fun x hx ↦ Finset.mem_union_left _ (Finset.erase_subset vFL L hx)),
      hgen M Finset.subset_union_right⟩
  have hLM_slot_big : Δ ≤ w vFR →
      dtSmall D w K Δ hK ((L.erase vFL) ∩ D.strictAncestors m) rFR =
        dtSmall D w K Δ hK ((L.erase vFL) ∩ D.strictAncestors b) rFR ∧
      dtSmall D w K Δ hK (M ∩ D.strictAncestors m) rFR =
        dtSmall D w K Δ hK (M ∩ D.strictAncestors b) rFR := by
    intro hbig
    have hgen : ∀ X : Finset V, X ⊆ L ∪ M →
        dtSmall D w K Δ hK (X ∩ D.strictAncestors m) rFR =
          dtSmall D w K Δ hK (X ∩ D.strictAncestors b) rFR := by
      intro X hX
      have hvFR_not_LM : vFR ∉ L ∪ M := fun h ↦ by
        rcases Finset.mem_insert.mp hvFR_in_R with rfl | h1
        · rcases Finset.mem_union.mp h with h2 | h2 <;> [exact hmL h2; exact hmM h2]
        · rcases Finset.mem_insert.mp h1 with rfl | hR'
          · rcases Finset.mem_union.mp h with h2 | h2 <;> [exact hbL h2; exact hbM h2]
          · rcases Finset.mem_union.mp h with h2 | h2
            · exact Finset.disjoint_left.mp hdisjLR h2 hR'
            · exact Finset.disjoint_left.mp hdisjRM hR' h2
      have hflt : (X ∩ D.strictAncestors m).filter (fun u ↦ dtSlot D w K Δ hK u = rFR) =
          (X ∩ D.strictAncestors b).filter (fun u ↦ dtSlot D w K Δ hK u = rFR) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_inter]
        constructor
        · rintro ⟨⟨huX, hum⟩, hsu⟩
          have huv : u ∈ D.strictAncestors vFR := by
            rcases hvFR_le_m with rfl | hvm
            · exact hum
            · exact mem_strictAncestors_of_slot_le_big hnd hK hΔ hW hcost hum hvm
                (fun h ↦ hvFR_not_LM (h ▸ hX huX)) hbig (by rw [hsu, ← hrFR])
          exact ⟨⟨huX, (hLM_sep_vFR u (hX huX)).mpr huv⟩, hsu⟩
        · rintro ⟨⟨huX, hub⟩, hsu⟩
          have huv := (hLM_sep_vFR u (hX huX)).mp hub
          have hum : u ∈ D.strictAncestors m := by
            rcases hvFR_le_m with rfl | hvm
            · exact huv
            · exact SearchTree.strictAncestors_trans hnd hvm (Finset.mem_insert_of_mem huv)
          exact ⟨⟨huX, hum⟩, hsu⟩
      rw [dtSmall_eq_sum, dtSmall_eq_sum]
      have : ∀ Y : Finset V, Y.filter (fun u ↦ w u < Δ ∧ dtSlot D w K Δ hK u = rFR) =
          (Y.filter (fun u ↦ dtSlot D w K Δ hK u = rFR)).filter (fun u ↦ w u < Δ) := fun Y ↦ by
        ext u; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨h1, h2, h3⟩⟩
      rw [this, this, hflt]
    exact ⟨hgen (L.erase vFL) (fun x hx ↦ Finset.mem_union_left _ (Finset.erase_subset vFL L hx)),
      hgen M Finset.subset_union_right⟩
  -- `L.erase vFL`, `R`, `M` are disjoint subsets of `(C.erase vFL) ∩ anc(b)`.
  have hCb_parts_le : ∀ r,
      dtSmall D w K Δ hK ((L.erase vFL) ∩ D.strictAncestors b) r +
      dtSmall D w K Δ hK (R ∩ D.strictAncestors b) r +
      dtSmall D w K Δ hK (M ∩ D.strictAncestors b) r ≤
      dtSmall D w K Δ hK ((C.erase vFL) ∩ D.strictAncestors b) r := fun r ↦ by
    have hd1 : Disjoint ((L.erase vFL) ∩ D.strictAncestors b) (R ∩ D.strictAncestors b) :=
      Disjoint.mono (fun x hx ↦ Finset.erase_subset vFL L (Finset.mem_inter.mp hx).1)
        Finset.inter_subset_left hdisjLR
    have hd2 : Disjoint (((L.erase vFL) ∩ D.strictAncestors b) ∪ (R ∩ D.strictAncestors b))
        (M ∩ D.strictAncestors b) :=
      Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono (fun x hx ↦ Finset.erase_subset vFL L (Finset.mem_inter.mp hx).1)
          Finset.inter_subset_left hdisjLM,
         Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjRM⟩
    rw [← dtSmall_union D w K Δ hK hd1, ← dtSmall_union D w K Δ hK hd2]
    refine dtSmall_mono D w K Δ hK ?_ r
    intro x hx
    simp only [hCer_eq, Finset.mem_union, Finset.mem_inter, Finset.mem_insert] at hx ⊢
    rcases hx with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact ⟨Or.inr (Or.inl (Or.inl h1)), h2⟩
    · exact ⟨Or.inr (Or.inl (Or.inr h1)), h2⟩
    · exact ⟨Or.inr (Or.inr h1), h2⟩
  have hLpre_sub_Ler_b : L ∩ D.strictAncestors vFL ⊆ (L.erase vFL) ∩ D.strictAncestors b := by
    intro x hx; simp only [Finset.mem_inter, Finset.mem_erase] at hx ⊢
    exact ⟨⟨fun h ↦ SearchTree.not_mem_strictAncestors_self hnd vFL (h ▸ hx.2), hx.1⟩,
      SearchTree.strictAncestors_trans hnd hvFL_anc_b (Finset.mem_insert_of_mem hx.2)⟩
  have hRpre_sub_b : R ∩ D.strictAncestors vFR ⊆ R ∩ D.strictAncestors b := fun x hx ↦ by
    simp only [Finset.mem_inter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rcases hvFR_le_b with rfl | hvb
    · exact hx.2
    · exact SearchTree.strictAncestors_trans hnd hvb (Finset.mem_insert_of_mem hx.2)
  have hM_vFL_sub_b : M ∩ D.strictAncestors vFL ⊆ M ∩ D.strictAncestors b := fun x hx ↦
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
      SearchTree.strictAncestors_trans hnd hvFL_anc_b
        (Finset.mem_insert_of_mem (Finset.mem_inter.mp hx).2)⟩
  have hR_vFL_sub_b : R ∩ D.strictAncestors vFL ⊆ R ∩ D.strictAncestors b := fun x hx ↦
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
      SearchTree.strictAncestors_trans hnd hvFL_anc_b
        (Finset.mem_insert_of_mem (Finset.mem_inter.mp hx).2)⟩
  -- Helper: `outPostBS r = 0` and `outPostBB r = 0` for `r < rFL` (and at `rFL` when `Δ ≤ fWL`)!
  have houtPostB_lt : ∀ r : Fin K, r < rFL → outPostBS r = 0 ∧ outPostBB r = 0 := fun r hr ↦ by
    have hlt_FR : r < rFR := lt_of_lt_of_le hr hFL_FR
    have hnotgt : ¬ rFL < r := not_lt.mpr (le_of_lt hr)
    have hnotle : ¬ rFL ≤ r := not_le.mpr hr
    have hne : r ≠ rFL := ne_of_lt hr
    have hL0 := hltL r hr
    constructor
    · dsimp only [outPostBS]; simp only [cluster1SplitOutS_apply, suffixSmallWeights_apply]
      cases πR.swap.mode <;> simp [hlt_FR, hnotgt, hne, hL0.2.2.1]
    · dsimp only [outPostBB]; simp only [cluster1SplitOutB_apply, suffixBigWeights_apply]
      cases πR.swap.mode <;> simp [hlt_FR, hnotle, hL0.2.2.2]
  have houtPostB_big : Δ ≤ w vFL → outPostBS rFL = 0 ∧ outPostBB rFL = 0 := fun hbig ↦ by
    have hlt_FR : rFL < rFR := hFL_FR_b (hfwL.symm ▸ hbig)
    have hdec : isBigL = true := decide_eq_true (hfwL.symm ▸ hbig)
    have hL0 := hbigL hbig
    have hR0 := hRprebig_FL (hfwL.symm ▸ hbig)
    have hS0 := hSbig_FL (hfwL.symm ▸ hbig)
    constructor
    · dsimp only [outPostBS]; simp only [cluster1SplitOutS_apply, suffixSmallWeights_apply]
      cases πR.swap.mode <;> simp [hlt_FR, hdec, hL0.2.2.2.1]
    · dsimp only [outPostBB]; simp only [cluster1SplitOutB_apply, suffixBigWeights_apply]
      cases πR.swap.mode <;> simp [hlt_FR, hL0.2.2.2.2, hR0, hS0]
  -- Now prove `outPreS r + outPostBS r ≤ dtSmall ((C.erase vFL) ∩ anc b) r`!
  have houtB_s_le : ∀ r, outPreS r + outPostBS r ≤
      dtSmall D w K Δ hK ((C.erase vFL) ∩ D.strictAncestors b) r := by
    intro r
    by_cases hltL' : r < rFL
    · rw [(houtPostB_lt r hltL').1, add_zero]
      exact le_trans (houtPreS_le r) (dtSmall_mono D w K Δ hK (fun x hx ↦ by
        simp only [Finset.mem_inter, Finset.mem_erase] at hx ⊢
        exact ⟨⟨fun h ↦ SearchTree.not_mem_strictAncestors_self hnd vFL (h ▸ hx.2), hx.1⟩,
          SearchTree.strictAncestors_trans hnd hvFL_anc_b (Finset.mem_insert_of_mem hx.2)⟩) r)
    · by_cases hbig_at : r = rFL ∧ Δ ≤ w vFL
      · rw [hbig_at.1, (houtPostB_big hbig_at.2).1, add_zero]
        exact le_trans (houtPreS_le rFL) (dtSmall_mono D w K Δ hK (fun x hx ↦ by
          simp only [Finset.mem_inter, Finset.mem_erase] at hx ⊢
          exact ⟨⟨fun h ↦ SearchTree.not_mem_strictAncestors_self hnd vFL (h ▸ hx.2), hx.1⟩,
            SearchTree.strictAncestors_trans hnd hvFL_anc_b (Finset.mem_insert_of_mem hx.2)⟩) rFL)
      · -- Either `r > rFL` or (`r = rFL ∧ w vFL < Δ`), so `outPreS r = πL.preS r`.
        have houtPre_eq : outPreS r = (πL.preS r).1 := by
          dsimp only [outPreS]; simp only [prefixSmallWeights_apply]
          by_cases heq : r = rFL
          · have hlt : w vFL < Δ := lt_of_not_ge (fun hb ↦ hbig_at ⟨heq, hb⟩)
            have hdec : isBigL = false := decide_eq_false (by rw [hfwL]; omega)
            simp [hltL', hdec]
          · have hgt : rFL < r := lt_of_le_of_ne (not_lt.mp hltL') (Ne.symm heq)
            simp [hltL', heq]
        have hsufR_le :
            suffixSmallWeights rFL isBigL (fun j ↦ (πR.preS j).1) r ≤ (πR.preS r).1 := by
          rw [suffixSmallWeights_apply]; split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
        have hsufS_le : suffixSmallWeights rFL isBigL (fun j ↦ (πS.s j).1) r ≤ (πS.s r).1 := by
          rw [suffixSmallWeights_apply]; split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
        rw [houtPre_eq]
        have hparts := hCb_parts_le r
        dsimp only [outPostBS]; rw [cluster1SplitOutS_apply]
        have hsw_mode : πR.swap.mode =
            (if vFR = b then .beforeA else if vFR = m then .beforeB else .splitInC) := by
          rw [Profile2.swap_mode, hmR_eq]
          by_cases hm' : vFR = m
          · subst hm'; simp [hbm.symm]
          · by_cases hb' : vFR = b
            · subst hb'; simp [hbm]
            · simp [hm', hb']
        cases hsm : πR.swap.mode with
        | beforeB =>
          -- `vFR = m`, so `m ∈ D.strictAncestors b`!
          have hvFR_m : vFR = m := by
            rw [hsm] at hsw_mode; by_cases hb' : vFR = b
            · simp [hb'] at hsw_mode
            · by_cases hm' : vFR = m
              · exact hm'
              · simp [hb', hm'] at hsw_mode
          subst hvFR_m
          have hmb_anc : vFR ∈ D.strictAncestors b :=
            hvFR_all b (right_mem_treePathVerts hT vFR b) hbm
          have hRer : R.erase vFR = R := Finset.erase_eq_of_notMem hmR
          have hL_m_sub_b : (L.erase vFL) ∩ D.strictAncestors vFR ⊆
              (L.erase vFL) ∩ D.strictAncestors b := fun x hx ↦
            Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
              SearchTree.strictAncestors_trans hnd hmb_anc
                (Finset.mem_insert_of_mem (Finset.mem_inter.mp hx).2)⟩
          have hM_m_sub_b : M ∩ D.strictAncestors vFR ⊆ M ∩ D.strictAncestors b := fun x hx ↦
            Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
              SearchTree.strictAncestors_trans hnd hmb_anc
                (Finset.mem_insert_of_mem (Finset.mem_inter.mp hx).2)⟩
          have hL_le := le_trans (hpBSL r) (dtSmall_mono D w K Δ hK hL_m_sub_b r)
          have hM_le := le_trans (hSs r) (dtSmall_mono D w K Δ hK hM_m_sub_b r)
          have hR_le : (πR.preS r).1 + (πR.postBS r).1 ≤
              dtSmall D w K Δ hK (R ∩ D.strictAncestors b) r := hRer ▸ hpBSR r
          by_cases h1 : r < rFR
          · simp only [h1, ↓reduceIte]; omega
          · by_cases h2 : r = rFR
            · subst h2; simp only [lt_irrefl, ↓reduceIte]
              by_cases h3 : fWR < Δ
              · simp only [h3, ↓reduceIte]
                have hdisj_m : Disjoint {vFR} (((L.erase vFL) ∪ R ∪ M) ∩ D.strictAncestors b) := by
                  rw [Finset.disjoint_singleton_left]; intro h
                  rcases Finset.mem_union.mp (Finset.mem_inter.mp h).1 with h4 | h4
                  · rcases Finset.mem_union.mp h4 with h5 | h5
                    · exact hmL (Finset.erase_subset vFL L h5)
                    · exact hmR h5
                  · exact hmM h4
                have hCb_eq : (C.erase vFL) ∩ D.strictAncestors b =
                    {vFR} ∪ (((L.erase vFL) ∪ R ∪ M) ∩ D.strictAncestors b) := by
                  ext x; simp only [hCer_eq, Finset.mem_inter, Finset.mem_insert,
                    Finset.mem_union, Finset.mem_singleton]
                  exact ⟨fun ⟨h4, h5⟩ ↦ h4.imp id (fun h6 ↦ ⟨h6, h5⟩),
                    fun h4 ↦ h4.elim (fun h5 ↦ ⟨Or.inl h5, h5 ▸ hmb_anc⟩)
                      (fun ⟨h5, h6⟩ ↦ ⟨Or.inr h5, h6⟩)⟩
                have hd1 : Disjoint ((L.erase vFL) ∩ D.strictAncestors b)
                    (R ∩ D.strictAncestors b) :=
                  Disjoint.mono (fun x hx ↦ Finset.erase_subset vFL L (Finset.mem_inter.mp hx).1)
                    Finset.inter_subset_left hdisjLR
                have hd2 : Disjoint (((L.erase vFL) ∩ D.strictAncestors b) ∪
                    (R ∩ D.strictAncestors b)) (M ∩ D.strictAncestors b) :=
                  Finset.disjoint_union_left.mpr
                    ⟨Disjoint.mono (fun x hx ↦ Finset.erase_subset vFL L (Finset.mem_inter.mp hx).1)
                      Finset.inter_subset_left hdisjLM,
                     Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjRM⟩
                have hsum_Cb : dtSmall D w K Δ hK ((C.erase vFL) ∩ D.strictAncestors b) rFR =
                    w vFR + dtSmall D w K Δ hK ((L.erase vFL) ∩ D.strictAncestors b) rFR +
                    dtSmall D w K Δ hK (R ∩ D.strictAncestors b) rFR +
                    dtSmall D w K Δ hK (M ∩ D.strictAncestors b) rFR := by
                  have hltw : w vFR < Δ := hfwR ▸ h3
                  rw [hCb_eq, dtSmall_union D w K Δ hK hdisj_m, dtSmall_singleton, ← hrFR,
                    Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
                    dtSmall_union D w K Δ hK hd2, dtSmall_union D w K Δ hK hd1]
                  simp only [hltw, and_self, ↓reduceIte]; omega
                rw [hsum_Cb, hfwR]; omega
              · simp only [h3, ↓reduceIte]; omega
            · simp only [h1, h2, ↓reduceIte]
              have hpreL_le := le_trans (hpreSL r) (dtSmall_mono D w K Δ hK hLpre_sub_Ler_b r)
              omega
        | splitInC =>
          have hvFR_ne_b : vFR ≠ b := by rw [hsm] at hsw_mode; intro h; simp [h] at hsw_mode
          have hvFR_ne_m : vFR ≠ m := by
            rw [hsm] at hsw_mode; intro h; subst h; simp [hbm.symm] at hsw_mode
          have hvFR_R : vFR ∈ R := by
            rcases Finset.mem_insert.mp hvFR_in_R with h1 | h1
            · exact absurd h1 hvFR_ne_m
            · rcases Finset.mem_insert.mp h1 with h2 | h2
              · exact absurd h2 hvFR_ne_b
              · exact h2
          have hvFR_anc_b : vFR ∈ D.strictAncestors b :=
            hvFR_all b (right_mem_treePathVerts hT m b) hvFR_ne_b.symm
          by_cases h1 : r < rFR
          · simp only [h1, ↓reduceIte]
            have hL_le := (hLM_slot_lt r h1).1.1 ▸ hpBSL r
            have hM_le := (hLM_slot_lt r h1).2.1 ▸ hSs r
            have hR_le := le_trans (hpreSR r) (dtSmall_mono D w K Δ hK hRpre_sub_b r)
            omega
          · by_cases h2 : r = rFR
            · subst h2; simp only [lt_irrefl, ↓reduceIte]
              by_cases h3 : fWR < Δ
              · simp only [h3, ↓reduceIte]
                have hR_split : R ∩ D.strictAncestors b =
                    insert vFR ((R.erase vFR) ∩ D.strictAncestors b) := by
                  ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
                  constructor
                  · intro ⟨hxR, hxb⟩
                    by_cases hxv : x = vFR
                    · exact Or.inl hxv
                    · exact Or.inr ⟨⟨hxv, hxR⟩, hxb⟩
                  · rintro (rfl | ⟨⟨_, hxR⟩, hxb⟩)
                    · exact ⟨hvFR_R, hvFR_anc_b⟩
                    · exact ⟨hxR, hxb⟩
                have hdisj_v : Disjoint {vFR} ((R.erase vFR) ∩ D.strictAncestors b) := by
                  rw [Finset.disjoint_singleton_left]; intro h
                  exact (Finset.mem_erase.mp (Finset.mem_inter.mp h).1).1 rfl
                have hR_sum : dtSmall D w K Δ hK (R ∩ D.strictAncestors b) rFR =
                    w vFR + dtSmall D w K Δ hK ((R.erase vFR) ∩ D.strictAncestors b) rFR := by
                  have hltw : w vFR < Δ := hfwR ▸ h3
                  rw [hR_split, ← Finset.singleton_union, dtSmall_union D w K Δ hK hdisj_v,
                    dtSmall_singleton, ← hrFR]
                  simp only [hltw, and_self, ↓reduceIte]
                have hL_le := le_trans (hpreSL rFR) (dtSmall_mono D w K Δ hK hLpre_sub_Ler_b rFR)
                have hR_le := hpBSR rFR
                rw [hfwR]; omega
              · simp only [h3, ↓reduceIte]
                have hbig : Δ ≤ w vFR := hfwR ▸ not_lt.mp h3
                have hL_le := (hLM_slot_big hbig).1 ▸ hpBSL rFR
                have hM_le := (hLM_slot_big hbig).2 ▸ hSs rFR
                have hR_le := le_trans (hpreSR rFR) (dtSmall_mono D w K Δ hK hRpre_sub_b rFR)
                omega
            · simp only [h1, h2, ↓reduceIte]
              have hL_le := le_trans (hpreSL r) (dtSmall_mono D w K Δ hK hLpre_sub_Ler_b r)
              have hR_le := le_trans (le_trans (Nat.le_add_left _ _) (hpBSR r))
                (dtSmall_mono D w K Δ hK (Finset.inter_subset_inter (Finset.erase_subset vFR R)
                  (Finset.Subset.refl _)) r)
              omega
        | beforeA =>
          have hvFR_b : vFR = b := by
            rw [hsm] at hsw_mode; by_cases hb' : vFR = b
            · exact hb'
            · by_cases hm' : vFR = m
              · subst hm'; simp [hbm.symm] at hsw_mode
              · simp [hb', hm'] at hsw_mode
          subst hvFR_b
          by_cases h1 : r < rFR
          · simp only [h1, ↓reduceIte]
            have hL_le := (hLM_slot_lt r h1).1.1 ▸ hpBSL r
            have hM_le := (hLM_slot_lt r h1).2.1 ▸ hSs r
            have hR_le := hpreSR r
            omega
          · by_cases h2 : r = rFR
            · subst h2; simp only [lt_irrefl, ↓reduceIte]
              by_cases h3 : fWR < Δ
              · simp only [h3, ↓reduceIte]
                have hL_le := le_trans (hpreSL rFR) (dtSmall_mono D w K Δ hK hLpre_sub_Ler_b rFR)
                have hR_le := hpreSR rFR
                omega
              · simp only [h3, ↓reduceIte]
                have hbig : Δ ≤ w vFR := hfwR ▸ not_lt.mp h3
                have hL_le := (hLM_slot_big hbig).1 ▸ hpBSL rFR
                have hM_le := (hLM_slot_big hbig).2 ▸ hSs rFR
                have hR_le := hpreSR rFR
                omega
            · simp only [h1, h2, ↓reduceIte, add_zero]
              have hL_le := le_trans (hpreSL r) (dtSmall_mono D w K Δ hK hLpre_sub_Ler_b r)
              omega
  -- Now prove `outPostBB r = dtBig ((C.erase vFL) ∩ (anc b \ anc vFL)) r`!
  have houtB_b_eq : ∀ r, outPostBB r =
      dtBig D w K Δ hK ((C.erase vFL) ∩ (D.strictAncestors b \ D.strictAncestors vFL)) r := by
    intro r
    by_cases hltL' : r < rFL
    · rw [(houtPostB_lt r hltL').2]
      symm; rw [dtBig_eq_sum]; rw [Finset.sum_eq_zero]; intro u hu
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff] at hu
      have huv := mem_strictAncestors_of_slot_lt hnd hw hK hΔ hW hcost hbV hu.1.2.1
        (Finset.mem_insert_of_mem hvFL_anc_b) (by rw [hu.2.2, ← hrFL]; exact hltL')
      exact absurd huv hu.1.2.2
    · have hgeL : rFL ≤ r := not_lt.mp hltL'
      -- For `r ≥ rFL`, every big vertex in `(C.erase vFL) ∩ anc(b)` lies outside `anc(vFL)`.
      have hsdiff_eq :
          dtBig D w K Δ hK ((C.erase vFL) ∩ (D.strictAncestors b \ D.strictAncestors vFL)) r =
          dtBig D w K Δ hK ((C.erase vFL) ∩ D.strictAncestors b) r := by
        rw [dtBig_eq_sum]; congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]
        refine ⟨fun ⟨⟨h1, h2, _⟩, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, h3, h4⟩,
          fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨⟨h1, h2, fun huv ↦ ?_⟩, h3, h4⟩⟩
        have hlt := dtSlot_lt_of_mem_big hnd hK hΔ hW hcost hvFL_V huv h3
        rw [h4, ← hrFL] at hlt; exact absurd hlt (not_lt.mpr hgeL)
      rw [hsdiff_eq]
      -- Split `(C.erase vFL) ∩ anc(b)` into `{m}` (if `vFR = m`), `L.erase vFL`, `R`, `M`!
      have hm_anc_b_iff : m ∈ D.strictAncestors b ↔ vFR = m := by
        constructor
        · intro hmb
          by_contra hne
          have hvm := hvFR_all m (left_mem_treePathVerts hT m b) (Ne.symm hne)
          rcases hvFR_le_b with rfl | hvb
          · exact SearchTree.strictAncestors_asymm hnd hmb hvm
          · exact not_mem_strictAncestors_of_sep hT hD
              (by rw [treePathVerts_symm hT]; exact hvFR_P) hvb hvm hmb
        · rintro rfl; exact hvFR_all b (right_mem_treePathVerts hT vFR b) hbm
      have hd1 : Disjoint ((L.erase vFL) ∩ D.strictAncestors b) (R ∩ D.strictAncestors b) :=
        Disjoint.mono (fun x hx ↦ Finset.erase_subset vFL L (Finset.mem_inter.mp hx).1)
          Finset.inter_subset_left hdisjLR
      have hd2 : Disjoint (((L.erase vFL) ∩ D.strictAncestors b) ∪ (R ∩ D.strictAncestors b))
          (M ∩ D.strictAncestors b) :=
        Finset.disjoint_union_left.mpr
          ⟨Disjoint.mono (fun x hx ↦ Finset.erase_subset vFL L (Finset.mem_inter.mp hx).1)
            Finset.inter_subset_left hdisjLM,
           Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjRM⟩
      have hCb_big : dtBig D w K Δ hK ((C.erase vFL) ∩ D.strictAncestors b) r =
          (if vFR = m then dtBig D w K Δ hK {m} r else 0) +
          dtBig D w K Δ hK ((L.erase vFL) ∩ D.strictAncestors b) r +
          dtBig D w K Δ hK (R ∩ D.strictAncestors b) r +
          dtBig D w K Δ hK (M ∩ D.strictAncestors b) r := by
        by_cases hvm : vFR = m
        · have hmb : m ∈ D.strictAncestors b := hm_anc_b_iff.mpr hvm
          have hdisj_m : Disjoint {m} (((L.erase vFL) ∪ R ∪ M) ∩ D.strictAncestors b) := by
            rw [Finset.disjoint_singleton_left]; intro h
            rcases Finset.mem_union.mp (Finset.mem_inter.mp h).1 with h1 | h1
            · rcases Finset.mem_union.mp h1 with h2 | h2
              · exact hmL (Finset.erase_subset vFL L h2)
              · exact hmR h2
            · exact hmM h1
          have hEq : (C.erase vFL) ∩ D.strictAncestors b =
              {m} ∪ (((L.erase vFL) ∪ R ∪ M) ∩ D.strictAncestors b) := by
            ext x; simp only [hCer_eq, Finset.mem_inter, Finset.mem_insert,
              Finset.mem_union, Finset.mem_singleton]
            exact ⟨fun ⟨h1, h2⟩ ↦ h1.imp id (fun h3 ↦ ⟨h3, h2⟩),
              fun h1 ↦ h1.elim (fun h2 ↦ ⟨Or.inl h2, h2 ▸ hmb⟩) (fun ⟨h2, h3⟩ ↦ ⟨Or.inr h2, h3⟩)⟩
          simp only [hvm, ↓reduceIte]
          rw [hEq, dtBig_union D w K Δ hK hdisj_m,
            Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
            dtBig_union D w K Δ hK hd2, dtBig_union D w K Δ hK hd1]; omega
        · have hmnb : m ∉ D.strictAncestors b := fun h ↦ hvm (hm_anc_b_iff.mp h)
          have hEq : (C.erase vFL) ∩ D.strictAncestors b =
              ((L.erase vFL) ∩ D.strictAncestors b) ∪ (R ∩ D.strictAncestors b) ∪
                (M ∩ D.strictAncestors b) := by
            ext x; simp only [hCer_eq, Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
            constructor
            · rintro ⟨rfl | ((h1 | h1) | h1), hxb⟩
              · exact absurd hxb hmnb
              · exact Or.inl (Or.inl ⟨h1, hxb⟩)
              · exact Or.inl (Or.inr ⟨h1, hxb⟩)
              · exact Or.inr ⟨h1, hxb⟩
            · rintro ((⟨h1, hxb⟩ | ⟨h1, hxb⟩) | ⟨h1, hxb⟩)
              · exact ⟨Or.inr (Or.inl (Or.inl h1)), hxb⟩
              · exact ⟨Or.inr (Or.inl (Or.inr h1)), hxb⟩
              · exact ⟨Or.inr (Or.inr h1), hxb⟩
          simp only [hvm, ↓reduceIte, zero_add]
          rw [hEq, dtBig_union D w K Δ hK hd2, dtBig_union D w K Δ hK hd1]
      -- Also note `πL.postBB r = dtBig ((L.erase vFL) ∩ anc m) r` (since `r ≥ rFL`)!
      have hLpost_m_eq : (πL.postBB r).1 =
          dtBig D w K Δ hK ((L.erase vFL) ∩ D.strictAncestors m) r := by
        rw [hpBBL r]; rw [dtBig_eq_sum]; congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]
        refine ⟨fun ⟨⟨h1, h2, _⟩, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, h3, h4⟩,
          fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨⟨h1, h2, fun huv ↦ ?_⟩, h3, h4⟩⟩
        have hlt := dtSlot_lt_of_mem_big hnd hK hΔ hW hcost hvFL_V huv h3
        rw [h4, ← hrFL] at hlt; exact absurd hlt (not_lt.mpr hgeL)
      have hLM_big_ge : rFR ≤ r →
          dtBig D w K Δ hK ((L.erase vFL) ∩ D.strictAncestors b) r = 0 ∧
          dtBig D w K Δ hK (M ∩ D.strictAncestors b) r = 0 := by
        intro hr
        have hgen : ∀ X : Finset V, X ⊆ L ∪ M →
            dtBig D w K Δ hK (X ∩ D.strictAncestors b) r = 0 := fun X hX ↦ by
          rw [dtBig_eq_sum]; rw [Finset.sum_eq_zero]; intro u hu
          simp only [Finset.mem_filter, Finset.mem_inter] at hu
          have huv := (hLM_sep_vFR u (hX hu.1.1)).mp hu.1.2
          have hlt := dtSlot_lt_of_mem_big hnd hK hΔ hW hcost hvFR_V huv hu.2.1
          rw [hu.2.2, ← hrFR] at hlt; exact absurd hlt (not_lt.mpr hr)
        exact ⟨hgen (L.erase vFL)
            (fun x hx ↦ Finset.mem_union_left _ (Finset.erase_subset vFL L hx)),
          hgen M Finset.subset_union_right⟩
      have hR_big_lt : r < rFR →
          dtBig D w K Δ hK (R ∩ D.strictAncestors b) r =
          dtBig D w K Δ hK (R ∩ D.strictAncestors vFR) r := fun hr ↦ by
        rw [dtBig_eq_sum]; congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_inter]
        refine ⟨fun ⟨⟨huR, hub⟩, hbu, hsu⟩ ↦ ⟨⟨huR, ?_⟩, hbu, hsu⟩,
          fun ⟨⟨huR, huv⟩, hbu, hsu⟩ ↦ ⟨⟨huR, (Finset.mem_inter.mp (hRpre_sub_b
            (Finset.mem_inter.mpr ⟨huR, huv⟩))).2⟩, hbu, hsu⟩⟩
        have hv_in_b : vFR ∈ insert b (D.strictAncestors b) := by
          rcases hvFR_le_b with rfl | hvb
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem hvb
        exact mem_strictAncestors_of_slot_lt hnd hw hK hΔ hW hcost hbV hub hv_in_b
          (by rw [hsu, ← hrFR]; exact hr)
      have hR_big_ge : rFR ≤ r →
          dtBig D w K Δ hK (R ∩ D.strictAncestors b) r =
          (if vFR ∈ R ∧ vFR ∈ D.strictAncestors b then dtBig D w K Δ hK {vFR} r else 0) +
          dtBig D w K Δ hK ((R.erase vFR) ∩ (D.strictAncestors b \ D.strictAncestors vFR)) r := by
        intro hr
        have hflt : (R ∩ D.strictAncestors b).filter (fun u ↦ Δ ≤ w u ∧ dtSlot D w K Δ hK u = r) =
            ((if vFR ∈ R ∧ vFR ∈ D.strictAncestors b then {vFR} else ∅) ∪
              ((R.erase vFR) ∩ (D.strictAncestors b \ D.strictAncestors vFR))).filter
              (fun u ↦ Δ ≤ w u ∧ dtSlot D w K Δ hK u = r) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_union,
            Finset.mem_sdiff, Finset.mem_erase]
          constructor
          · rintro ⟨⟨huR, hub⟩, hbu, hsu⟩
            refine ⟨?_, hbu, hsu⟩
            by_cases huv : u = vFR
            · subst huv; left; simp [huR, hub]
            · right; refine ⟨⟨huv, huR⟩, hub, fun huv_anc ↦ ?_⟩
              have hlt := dtSlot_lt_of_mem_big hnd hK hΔ hW hcost hvFR_V huv_anc hbu
              rw [hsu, ← hrFR] at hlt; exact absurd hlt (not_lt.mpr hr)
          · rintro ⟨h1, hbu, hsu⟩
            refine ⟨?_, hbu, hsu⟩
            rcases h1 with h1 | ⟨⟨_, huR⟩, hub, _⟩
            · split_ifs at h1 with hvRb
              · rw [Finset.mem_singleton.mp h1]; exact hvRb
              · simp at h1
            · exact ⟨huR, hub⟩
        have hd : Disjoint (if vFR ∈ R ∧ vFR ∈ D.strictAncestors b then ({vFR} : Finset V) else ∅)
            ((R.erase vFR) ∩ (D.strictAncestors b \ D.strictAncestors vFR)) := by
          split_ifs
          · rw [Finset.disjoint_singleton_left]; intro h
            exact (Finset.mem_erase.mp (Finset.mem_inter.mp h).1).1 rfl
          · exact Finset.disjoint_empty_left _
        rw [dtBig_eq_sum, dtBig_eq_sum]
        rw [hflt, Finset.filter_union, Finset.sum_union
          (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd)]
        congr 1; split_ifs <;> simp
      rw [hCb_big]
      have hsw_mode : πR.swap.mode =
          (if vFR = b then .beforeA else if vFR = m then .beforeB else .splitInC) := by
        rw [Profile2.swap_mode, hmR_eq]
        by_cases hm' : vFR = m
        · subst hm'; simp [hbm.symm]
        · by_cases hb' : vFR = b
          · subst hb'; simp [hbm]
          · simp [hm', hb']
      dsimp only [outPostBB]; simp only [cluster1SplitOutB_apply, suffixBigWeights_apply]
      simp only [hgeL, ↓reduceIte]
      cases hsm : πR.swap.mode with
      | beforeB =>
        have hvFR_m : vFR = m := by
          rw [hsm] at hsw_mode; by_cases hb' : vFR = b
          · simp [hb'] at hsw_mode
          · by_cases hm' : vFR = m
            · exact hm'
            · simp [hb', hm'] at hsw_mode
        subst hvFR_m
        simp only [↓reduceIte]
        by_cases h1 : r < rFR
        · simp only [h1, ↓reduceIte]
          have hne : rFR ≠ r := ne_of_gt h1
          rw [hpreBR r, hLpost_m_eq, hSb r, (hLM_slot_lt r h1).1.2, (hLM_slot_lt r h1).2.2,
            hR_big_lt h1, dtBig_singleton, ← hrFR]
          simp only [hne, and_false, ↓reduceIte, zero_add]; omega
        · by_cases h2 : r = rFR
          · subst h2; simp only [lt_irrefl, ↓reduceIte]
            rw [hR_big_ge le_rfl, (hLM_big_ge le_rfl).1, (hLM_big_ge le_rfl).2]
            simp only [hmR, false_and, ↓reduceIte, zero_add, add_zero]
            by_cases h3 : fWR < Δ
            · simp only [h3, ↓reduceIte]
              have hnb : ¬ Δ ≤ w vFR := by rw [← hfwR]; omega
              rw [hpBBR rFR, dtBig_singleton, ← hrFR]
              simp only [hnb, false_and, ↓reduceIte, zero_add]
            · simp only [h3, ↓reduceIte]
              have hbig : Δ ≤ w vFR := hfwR ▸ not_lt.mp h3
              have hpBB0 := (hbigR hbig).2.2.2.2
              rw [hpBBR rFR] at hpBB0
              rw [dtBig_singleton, ← hrFR, hpBB0]
              simp only [hbig, and_self, ↓reduceIte, add_zero, hfwR]
          · simp only [h1, h2, ↓reduceIte]
            have hge : rFR ≤ r := not_lt.mp h1
            have hne : rFR ≠ r := Ne.symm h2
            rw [hpBBR r, hR_big_ge hge, (hLM_big_ge hge).1, (hLM_big_ge hge).2,
              dtBig_singleton, ← hrFR]
            simp only [hmR, false_and, hne, and_false, ↓reduceIte, zero_add, add_zero]
      | splitInC =>
        have hvFR_ne_b : vFR ≠ b := by rw [hsm] at hsw_mode; intro h; simp [h] at hsw_mode
        have hvFR_ne_m : vFR ≠ m := by
          rw [hsm] at hsw_mode; intro h; subst h; simp [hbm.symm] at hsw_mode
        have hvFR_R : vFR ∈ R := by
          rcases Finset.mem_insert.mp hvFR_in_R with h1 | h1
          · exact absurd h1 hvFR_ne_m
          · rcases Finset.mem_insert.mp h1 with h2 | h2
            · exact absurd h2 hvFR_ne_b
            · exact h2
        have hvFR_anc_b : vFR ∈ D.strictAncestors b :=
          hvFR_all b (right_mem_treePathVerts hT m b) hvFR_ne_b.symm
        simp only [hvFR_ne_m, ↓reduceIte, zero_add]
        by_cases h1 : r < rFR
        · simp only [h1, ↓reduceIte]
          rw [hpreBR r, hLpost_m_eq, hSb r, (hLM_slot_lt r h1).1.2, (hLM_slot_lt r h1).2.2,
            hR_big_lt h1]; omega
        · by_cases h2 : r = rFR
          · subst h2; simp only [lt_irrefl, ↓reduceIte]
            rw [hR_big_ge le_rfl, (hLM_big_ge le_rfl).1, (hLM_big_ge le_rfl).2]
            simp only [hvFR_R, hvFR_anc_b, and_self, ↓reduceIte, zero_add, add_zero]
            by_cases h3 : fWR < Δ
            · simp only [h3, ↓reduceIte]
              have hnb : ¬ Δ ≤ w vFR := by rw [← hfwR]; omega
              rw [hpBBR rFR, dtBig_singleton, ← hrFR]
              simp only [hnb, false_and, ↓reduceIte, zero_add]
            · simp only [h3, ↓reduceIte]
              have hbig : Δ ≤ w vFR := hfwR ▸ not_lt.mp h3
              have hpBB0 := (hbigR hbig).2.2.2.2
              rw [hpBBR rFR] at hpBB0
              rw [dtBig_singleton, ← hrFR, hpBB0]
              simp only [hbig, and_self, ↓reduceIte, add_zero, hfwR]
          · simp only [h1, h2, ↓reduceIte]
            have hge : rFR ≤ r := not_lt.mp h1
            have hne : rFR ≠ r := Ne.symm h2
            rw [hpBBR r, hR_big_ge hge, (hLM_big_ge hge).1, (hLM_big_ge hge).2,
              dtBig_singleton, ← hrFR]
            simp only [hvFR_R, hvFR_anc_b, and_self, hne, and_false, ↓reduceIte, zero_add, add_zero]
      | beforeA =>
        have hvFR_b : vFR = b := by
          rw [hsm] at hsw_mode; by_cases hb' : vFR = b
          · exact hb'
          · by_cases hm' : vFR = m
            · subst hm'; simp [hbm.symm] at hsw_mode
            · simp [hb', hm'] at hsw_mode
        subst hvFR_b
        simp only [hbm, ↓reduceIte, zero_add]
        by_cases h1 : r < rFR
        · simp only [h1, ↓reduceIte]
          rw [hpreBR r, hLpost_m_eq, hSb r, (hLM_slot_lt r h1).1.2, (hLM_slot_lt r h1).2.2,
            hR_big_lt h1]; omega
        · simp only [h1, ↓reduceIte]
          have hge : rFR ≤ r := not_lt.mp h1
          rw [hR_big_ge hge, (hLM_big_ge hge).1, (hLM_big_ge hge).2, Finset.sdiff_self,
            Finset.inter_empty, dtBig_empty]
          simp only [SearchTree.not_mem_strictAncestors_self hnd vFR, and_false, ↓reduceIte,
            add_zero]
  -- Size bounds on `outPreS/B` and `outPostBS/B`
  have houtPreS_lt : ∀ r, outPreS r < 2 * Δ := fun r ↦
    lt_of_le_of_lt (houtPreS_le r)
      (dtSmall_lt_two_mul hnd hw hK hΔ hW hcost Finset.inter_subset_right r)
  have houtPreB_le : ∀ r, outPreB r ≤ W := fun r ↦ by
    rw [houtPreB_eq r]; exact dtBig_le_W hnd hK hΔ hW hcost Finset.inter_subset_right r
  have houtPostBS_lt : ∀ r, outPostBS r < 2 * Δ := fun r ↦
    lt_of_le_of_lt (le_trans (Nat.le_add_left _ _) (houtB_s_le r))
      (dtSmall_lt_two_mul hnd hw hK hΔ hW hcost Finset.inter_subset_right r)
  have houtPostBB_le : ∀ r, outPostBB r ≤ W := fun r ↦ by
    rw [houtB_b_eq r]
    exact dtBig_le_W hnd hK hΔ hW hcost
      (fun x hx ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).1) r
  let π_out : Profile2 K W Δ := ⟨πL.mode, πL.rA, πR.rB, rFL, πL.forkW,
    mkSmallVec outPreS houtPreS_lt, mkBigVec outPreB houtPreB_le,
    πL.postAS, πL.postAB,
    mkSmallVec outPostBS houtPostBS_lt, mkBigVec outPostBB houtPostBB_le⟩
  refine ⟨π_out, cluster2SplitPlan_leftFirst w Δ a b m pL pR pS, ?_, ?_⟩
  · rw [candSplit2LeftFirst_apply]; dsimp only; rw [htL, htR, htS]; dsimp only
    have hc : πL.mode ≠ .beforeB ∧ πR.rA = rM ∧ πS.rA = rM ∧
        rFL.1 ≤ rFR.1 ∧ (Δ ≤ fWL → rFL.1 < rFR.1) ∧ rFL.1 ≤ πR.rB.1 ∧
        (∀ r : Fin K, r < rFL → (πL.preB r).1 = 0 ∨ (πS.b r).1 = 0) ∧
        (∀ r : Fin K, r < rFL → ((πL.preB r).1 = 0 ∧ (πS.b r).1 = 0) ∨ (πR.preB r).1 = 0) ∧
        (∀ r : Fin K, rFL ≤ r → (πL.postBB r).1 = 0 ∨ (πS.b r).1 = 0) ∧
        (∀ r : Fin K, rFL ≤ r → r < rFR →
          (πR.preB r).1 = 0 ∨ ((πL.postBB r).1 = 0 ∧ (πS.b r).1 = 0)) ∧
        (∀ r : Fin K, rFR ≤ r →
          (πR.postAB r).1 = 0 ∨ ((πL.postBB r).1 = 0 ∧ (πS.b r).1 = 0)) ∧
        (Δ ≤ fWR → πR.mode ≠ .beforeB → rFR.1 < πR.rB.1) ∧
        (Δ ≤ fWR → πR.mode ≠ .beforeA → rFR.1 < rM.1) ∧
        (Δ ≤ fWR → πR.mode ≠ .beforeA → (πL.postBB rFR).1 = 0 ∧ (πS.b rFR).1 = 0) ∧
        (Δ ≤ fWL → (πR.preB rFL).1 = 0) ∧
        (Δ ≤ fWL → (πS.b rFL).1 = 0) ∧
        (πR.mode ≠ .beforeA → ∀ r : Fin K,
          (πR.postAS r).1 + suffixSmallWeights rFR (decide (Δ ≤ fWR))
            (fun j ↦ (πL.postBS j).1 + suffixSmallWeights rFL isBigL (fun i ↦ (πS.s i).1) j) r <
            2 * Δ) ∧
        (πR.mode ≠ .beforeA → ∀ r : Fin K, rFR.1 ≤ r.1 → r.1 ≤ rM.1 →
          (Δ ≤ fWR → rFR.1 < r.1) →
          (0 < (πR.postAS r).1 + suffixSmallWeights rFR (decide (Δ ≤ fWR))
              (fun i ↦ (πL.postBS i).1 +
                suffixSmallWeights rFL isBigL (fun l ↦ (πS.s l).1) i) r ∨
           0 < (πR.postAB r).1 + suffixBigWeights rFR
              (fun i ↦ (πL.postBB i).1 +
                suffixBigWeights rFL (fun l ↦ (πS.b l).1) i) r ∨ r = rM) →
          (if Δ ≤ fWR then fWR else 0) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ rFR.1 ≤ j.1 ∧ j.1 < r.1),
              (((πR.postAS j).1 + suffixSmallWeights rFR (decide (Δ ≤ fWR))
                  (fun i ↦ (πL.postBS i).1 +
                    suffixSmallWeights rFL isBigL (fun l ↦ (πS.s l).1) i) j) +
               ((πR.postAB j).1 + suffixBigWeights rFR
                  (fun i ↦ (πL.postBB i).1 +
                    suffixBigWeights rFL (fun l ↦ (πS.b l).1) i) j))) <
            (r.1 - rFR.1 + 1) * Δ) ∧
        (∀ r : Fin K, outPreS r < 2 * Δ) ∧ (∀ r : Fin K, outPreB r ≤ W) ∧
        (∀ r : Fin K, outPostBS r < 2 * Δ) ∧ (∀ r : Fin K, outPostBB r ≤ W) :=
      ⟨hmL_ne, hrRA, hrSA, hFL_FR, hFL_FR_b, hFL_B, hLS_pre, hLSR_pre, hLS_post, hR_post, hR_aft,
        hltB, hltM, hLSbig_FR, hRprebig_FL, hSbig_FL, hsm_lt, hpref,
        houtPreS_lt, houtPreB_le, houtPostBS_lt, houtPostBB_le⟩
    rw [dite_eq_left_of_eq_true (eq_true hc)]
  · refine ⟨?_, hrAL, hrBR, hrFL, hfwL, houtPreS_le, houtPreB_eq, houtA_s_le, houtA_b_eq,
      houtB_s_le, houtB_b_eq, fun r hr ↦ ?_,
      fun r hr ↦ ⟨(hltL r hr).1, (hltL r hr).2.1, (houtPostB_lt r hr).1, (houtPostB_lt r hr).2⟩,
      fun hbig ↦ ⟨?_, (hbigL hbig).2.1, (hbigL hbig).2.2.1,
        (houtPostB_big hbig).1, (houtPostB_big hbig).2⟩⟩
    · dsimp only [π_out]; rw [hmL_eq]
      by_cases ha : vFL = a
      · simp [ha]
      · simp [ha, hvFL_ne_m, hvFL_ne_b]
    · have hnotlt : ¬ r < rFL := not_lt.mpr (le_of_lt hr)
      have hne : r ≠ rFL := ne_of_gt hr
      have hL0 := hgtL r hr
      dsimp only [π_out]; simp only [mkSmallVec_val, mkBigVec_val, outPreS, outPreB,
        prefixSmallWeights_apply, prefixBigWeights_apply]
      simp [hnotlt, hne, hL0.1, hL0.2]
    · dsimp only [π_out]; simp only [mkBigVec_val, outPreB, prefixBigWeights_apply]
      simp [(hbigL hbig).1]

end Split2LeftFirstCompleteness

end Papers.arxiv_2504_17887
