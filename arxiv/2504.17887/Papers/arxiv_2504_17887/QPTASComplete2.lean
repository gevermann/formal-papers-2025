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
# Zero-Decomposition Completeness: 1-Boundary Split and 2-Boundary Mid-Fork Steps

Proves step completeness `candSplit1_complete` and `candSplit2MFork_complete` for the QPTAS
dynamic program.

All proofs rely strictly on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_17887

open SimpleGraph Cslib.Algorithms.Lean

section Split1AndMForkCompleteness

universe u

variable {V : Type u}

/-- Step completeness for `candSplit1` (`Cluster1.split a b mid rest`). -/
theorem candSplit1_complete [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S M R : Finset V} (hS : IsSubtreeSet T S) {D : SearchTree V} (hD : IsDecisionTree T S D)
    {w : V → ℕ} (hw : ∀ v, 1 ≤ w v) {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hW : W < K * Δ)
    (hcost : D.natCost w ≤ W) {a b vF : V}
    (haS : a ∈ S) (hbS : b ∈ S) (hab : a ≠ b)
    (hT_M : IsSubtreeSet T (insert a (insert b M))) (hT_R : IsSubtreeSet T (insert b R))
    (haM : a ∉ M) (hbM : b ∉ M) (haR : a ∉ R) (hbR : b ∉ R) (hdisjMR : Disjoint M R)
    (hvP : vF ∈ treePathVerts T hT a b)
    (hvall : ∀ x ∈ treePathVerts T hT a b, x ≠ vF → vF ∈ D.strictAncestors x)
    (hinter_vF : ∀ u, u ≠ vF →
      (u ∈ D.strictAncestors a ∧ u ∈ D.strictAncestors b ↔ u ∈ D.strictAncestors vF))
    {tM : DPTable2 V K W Δ} {tR : DPTable1 V K W Δ}
    {πM : Profile2 K W Δ} {πR : Profile1 K W Δ} {pM : Plan2 V K} {pR : Plan1 V K}
    (htM : tM πM = some pM) (htR : tR πR = some pR)
    (hMM : Profile2Matches D w hK M a b vF πM) (hMR : Profile1Matches D w hK R b πR) :
    ∃ π p, candSplit1 w a b tM tR (πM, πR) = some (π, p) ∧
      Profile1Matches D w hK (insert b (M ∪ R)) a π := by
  have hnd := hD.nodupVerts
  have haV : a ∈ D.verts := hD.verts_eq.symm ▸ haS
  have hbV : b ∈ D.verts := hD.verts_eq.symm ▸ hbS
  have hPsubM : treePathVerts T hT a b ⊆ insert a (insert b M) :=
    treePathVerts_subset_of_isSubtreeSet hT hT_M
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hv_in_M : vF ∈ insert a (insert b M) := hPsubM hvP
  have hvS : vF ∈ S := treePathVerts_subset_of_isSubtreeSet hT hS haS hbS hvP
  have hvV : vF ∈ D.verts := hD.verts_eq.symm ▸ hvS
  have hR_not_vF : vF ∉ R := fun h ↦ by
    rcases Finset.mem_insert.mp hv_in_M with rfl | h'
    · exact haR h
    · rcases Finset.mem_insert.mp h' with rfl | hM
      · exact hbR h
      · exact Finset.disjoint_left.mp hdisjMR hM h
  -- Key separation: for every `u ∈ R`, `vF ∈ treePathVerts T hT a u`, so
  -- `u ∈ D.strictAncestors a ↔ u ∈ D.strictAncestors vF`!
  have hR_sep : ∀ u ∈ R, u ∈ D.strictAncestors a ↔ u ∈ D.strictAncestors vF := by
    intro u huR
    have huv : u ≠ vF := fun h ↦ hR_not_vF (h ▸ huR)
    have hPau : treePathVerts T hT a u = treePathVerts T hT a b ∪ treePathVerts T hT b u :=
      treePathVerts_union_of_inter_singleton hT hT_M hT_R
        (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem huR) (fun x hx1 hx2 ↦ by
          rcases Finset.mem_insert.mp hx2 with rfl | hxR
          · rfl
          · rcases Finset.mem_insert.mp hx1 with rfl | hx1'
            · exact absurd hxR haR
            · rcases Finset.mem_insert.mp hx1' with rfl | hxM
              · rfl
              · exact absurd hxR (Finset.disjoint_left.mp hdisjMR hxM))
    have hv_au : vF ∈ treePathVerts T hT a u := hPau ▸ Finset.mem_union_left _ hvP
    have hva_or : vF = a ∨ vF ∈ D.strictAncestors a := by
      by_cases h : vF = a
      · exact Or.inl h
      · exact Or.inr (hvall a (left_mem_treePathVerts hT a b) (Ne.symm h))
    exact mem_strictAncestors_iff_of_path_sep hT hD hv_au huv hva_or
  obtain ⟨hmM, hrAM, hrBM, hrFM, hfwM, hpreS, hpreB, hpAS, hpAB, hpBS, hpBB, hgtM, hltM, hbigM⟩ :=
    hMM
  obtain ⟨hrR, hRs, hRb⟩ := hMR
  set rF := πM.rFork
  set fW := πM.forkW.1
  have hrR_eq : πR.rA = πM.rB := hrR.trans hrBM.symm
  have hv_le_b : vF = b ∨ vF ∈ D.strictAncestors b := by
    by_cases h : vF = b
    · exact Or.inl h
    · exact Or.inr (hvall b (right_mem_treePathVerts hT a b) (Ne.symm h))
  have hv_le_a : vF = a ∨ vF ∈ D.strictAncestors a := by
    by_cases h : vF = a
    · exact Or.inl h
    · exact Or.inr (hvall a (left_mem_treePathVerts hT a b) (Ne.symm h))
  have hM_anc_b : M ∩ D.strictAncestors vF ⊆ D.strictAncestors b := by
    intro u hu
    rcases hv_le_b with rfl | hvb
    · exact (Finset.mem_inter.mp hu).2
    · exact SearchTree.strictAncestors_trans hnd hvb
        (Finset.mem_insert_of_mem (Finset.mem_inter.mp hu).2)
  -- Big disjointness for `r < rF` and `r ≥ rF`
  have hbig_pre : ∀ r : Fin K, r < rF → (πM.preB r).1 = 0 ∨ (πR.b r).1 = 0 := by
    intro r _
    rw [hpreB r, hRb r]
    exact dtBig_disjoint_zero hnd hK hΔ hW hcost hM_anc_b Finset.inter_subset_right
      (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjMR) r
  have hbig_post : ∀ r : Fin K, rF ≤ r → (πM.postBB r).1 = 0 ∨ (πR.b r).1 = 0 := by
    intro r _
    rw [hpBB r, hRb r]
    exact dtBig_disjoint_zero hnd hK hΔ hW hcost
      (fun u hu ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2).1) Finset.inter_subset_right
      (Disjoint.mono (fun u hu ↦ Finset.erase_subset vF M (Finset.mem_inter.mp hu).1)
        Finset.inter_subset_left hdisjMR) r
  have hbig_lt_A : Δ ≤ fW → πM.mode ≠ .beforeA → rF.1 < πM.rA.1 := by
    intro hbig hne
    have hva : vF ≠ a := fun h ↦ hne (by simp [hmM, h])
    rw [hrFM, hrAM]
    exact dtSlot_lt_of_mem_big hnd hK hΔ hW hcost haV
      (hvall a (left_mem_treePathVerts hT a b) (Ne.symm hva)) (hfwM ▸ hbig)
  have hbig_lt_B : Δ ≤ fW → πM.mode ≠ .beforeB → rF.1 < πM.rB.1 := by
    intro hbig hne
    have hvb : vF ≠ b := fun h ↦ hne (by simp [hmM, h, hab.symm])
    rw [hrFM, hrBM]
    exact dtSlot_lt_of_mem_big hnd hK hΔ hW hcost hbV
      (hvall b (right_mem_treePathVerts hT a b) (Ne.symm hvb)) (hfwM ▸ hbig)
  have hRbigF : Δ ≤ fW → πM.mode ≠ .beforeB → (πR.b rF).1 = 0 := by
    intro hbig hne
    have hvb : vF ≠ b := fun h ↦ hne (by simp [hmM, h, hab.symm])
    have hv_anc_b : vF ∈ D.strictAncestors b :=
      hvall b (right_mem_treePathVerts hT a b) (Ne.symm hvb)
    rw [hRb rF]
    have hdisj_v : Disjoint (R ∩ D.strictAncestors b) {vF} := by
      rw [Finset.disjoint_singleton_right]; exact fun h ↦ hR_not_vF (Finset.mem_inter.mp h).1
    rcases dtBig_disjoint_zero hnd hK hΔ hW hcost Finset.inter_subset_right
        (Finset.singleton_subset_iff.mpr hv_anc_b) hdisj_v rF with h0 | h0
    · exact h0
    · rw [dtBig_singleton, hrFM] at h0
      simp only [hfwM ▸ hbig, and_self, ↓reduceIte] at h0
      have := hw vF; omega
  -- Small & prefix bounds on the `b`-branch when `πM.mode ≠ .beforeB`
  set A_b := ((M.erase vF) ∪ R) ∩ D.strictAncestors b
  have hdisj_MbR : Disjoint ((M.erase vF) ∩ D.strictAncestors b) (R ∩ D.strictAncestors b) :=
    Disjoint.mono (fun u hu ↦ Finset.erase_subset vF M (Finset.mem_inter.mp hu).1)
      Finset.inter_subset_left hdisjMR
  have hAb_union : A_b = ((M.erase vF) ∩ D.strictAncestors b) ∪ (R ∩ D.strictAncestors b) :=
    Finset.union_inter_distrib_right _ _ _
  have hpostB_s_le : ∀ r : Fin K,
      (πM.postBS r).1 + suffixSmallWeights rF (decide (Δ ≤ fW)) (fun j ↦ (πR.s j).1) r ≤
      dtSmall D w K Δ hK A_b r := by
    intro r
    rw [hAb_union, dtSmall_union D w K Δ hK hdisj_MbR r]
    have h1 : (πM.postBS r).1 ≤ dtSmall D w K Δ hK ((M.erase vF) ∩ D.strictAncestors b) r :=
      le_trans (Nat.le_add_left _ _) (hpBS r)
    have h2 : suffixSmallWeights rF (decide (Δ ≤ fW)) (fun j ↦ (πR.s j).1) r ≤
        dtSmall D w K Δ hK (R ∩ D.strictAncestors b) r := by
      rw [suffixSmallWeights_apply]; split_ifs
      · exact hRs r
      · exact Nat.zero_le _
    exact Nat.add_le_add h1 h2
  have hsmall_lt_B : πM.mode ≠ .beforeB → ∀ r : Fin K,
      (πM.postBS r).1 + suffixSmallWeights rF (decide (Δ ≤ fW)) (fun j ↦ (πR.s j).1) r < 2 * Δ :=
    fun _ r ↦ lt_of_le_of_lt (hpostB_s_le r)
      (dtSmall_lt_two_mul hnd hw hK hΔ hW hcost Finset.inter_subset_right r)
  -- For the `b`-branch prefix bound, use `A_b` directly: for `j ≥ rF`, no big vertex in
  -- `(M.erase vF) ∩ anc(vF)` can lie in slot `j ≥ rF` (by `dtSlot_lt_of_mem_big`), so
  -- `postBB j + suffixBigWeights rF bR j = dtBig A_b j`.
  have hpostB_b_eq : ∀ r : Fin K, rF ≤ r →
      (πM.postBB r).1 + suffixBigWeights rF (fun j ↦ (πR.b j).1) r = dtBig D w K Δ hK A_b r := by
    intro r hr
    rw [hAb_union, dtBig_union D w K Δ hK hdisj_MbR r, hpBB r]
    simp only [suffixBigWeights_apply, hr, ↓reduceIte, hRb r]
    congr 1
    rw [dtBig_eq_sum]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨h1, h2, _⟩, h3, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨h1, h2, fun huv ↦ ?_⟩, h3, h4⟩
      have hlt := dtSlot_lt_of_mem_big hnd hK hΔ hW hcost hvV huv h3
      rw [h4, ← hrFM] at hlt
      exact absurd hlt (not_lt.mpr hr)
  have hpref_B : πM.mode ≠ .beforeB → ∀ r : Fin K, rF.1 ≤ r.1 → r.1 ≤ πM.rB.1 →
      (Δ ≤ fW → rF.1 < r.1) →
      (0 < (πM.postBS r).1 + suffixSmallWeights rF (decide (Δ ≤ fW)) (fun i ↦ (πR.s i).1) r ∨
       0 < (πM.postBB r).1 + suffixBigWeights rF (fun i ↦ (πR.b i).1) r ∨ r = πM.rB) →
      (if Δ ≤ fW then fW else 0) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ rF.1 ≤ j.1 ∧ j.1 < r.1),
          (((πM.postBS j).1 +
              suffixSmallWeights rF (decide (Δ ≤ fW)) (fun i ↦ (πR.s i).1) j) +
           ((πM.postBB j).1 +
              suffixBigWeights rF (fun i ↦ (πR.b i).1) j))) < (r.1 - rF.1 + 1) * Δ := by
    intro hne r hr1 hr2 hrbig hact
    have hvb : vF ≠ b := fun h ↦ hne (by simp [hmM, h, hab.symm])
    have hv_in_b : vF ∈ insert b (D.strictAncestors b) :=
      Finset.mem_insert_of_mem (hvall b (right_mem_treePathVerts hT a b) (Ne.symm hvb))
    have hv_not_Ab : vF ∉ A_b := fun h ↦ by
      have h1 := (Finset.mem_inter.mp h).1
      rcases Finset.mem_union.mp h1 with h2 | h2
      · exact (Finset.mem_erase.mp h2).1 rfl
      · exact hR_not_vF h2
    -- Apply `dtPrefix_bound_of_active` with `sEff` and `b := dtBig A_b`.
    let sEff : Fin K → ℕ := fun j ↦
      if rF ≤ j then
        (πM.postBS j).1 + suffixSmallWeights rF (decide (Δ ≤ fW)) (fun i ↦ (πR.s i).1) j
      else 0
    have hsEff_le : ∀ j, sEff j ≤ dtSmall D w K Δ hK A_b j := fun j ↦ by
      dsimp only [sEff]; split_ifs
      · exact hpostB_s_le j
      · exact Nat.zero_le _
    have hact' : 0 < sEff r ∨ 0 < dtBig D w K Δ hK A_b r ∨ r = dtSlot D w K Δ hK b := by
      rcases hact with h1 | h2 | h3
      · left; simp only [sEff, show rF ≤ r from hr1, ↓reduceIte]; exact h1
      · right; left; rwa [← hpostB_b_eq r hr1]
      · right; right; exact h3.trans hrBM
    have hbound := dtPrefix_bound_of_active hnd hw hK hΔ hW hcost hbV hv_in_b
      Finset.inter_subset_right (fun _ ↦ hv_not_Ab) hsEff_le (fun _ ↦ rfl)
      (hrFM ▸ hr1) (hrBM ▸ hr2) (fun h ↦ hrFM ▸ hrbig (hfwM.symm ▸ h)) hact'
    rw [← hrFM, ← hfwM] at hbound
    have hsum_eq :
        (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ rF.1 ≤ j.1 ∧ j.1 < r.1),
          (sEff j + dtBig D w K Δ hK A_b j)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ rF.1 ≤ j.1 ∧ j.1 < r.1),
          (((πM.postBS j).1 +
              suffixSmallWeights rF (decide (Δ ≤ fW)) (fun i ↦ (πR.s i).1) j) +
           ((πM.postBB j).1 +
              suffixBigWeights rF (fun i ↦ (πR.b i).1) j)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : rF ≤ j := (Finset.mem_filter.mp hj).2.1
      simp only [sEff, hj1, ↓reduceIte, hpostB_b_eq j hj1]
    rw [hsum_eq] at hbound
    exact hbound
  -- Output weight vectors `fS`, `fB` match `(insert b (M ∪ R)) ∩ D.strictAncestors a`!
  set C_out := insert b (M ∪ R)
  set A_out := C_out ∩ D.strictAncestors a
  let fS := cluster1SplitOutS Δ πM.mode rF fW
    (fun r ↦ (πM.preS r).1) (fun r ↦ (πM.postAS r).1) (fun r ↦ (πR.s r).1)
  let fB := cluster1SplitOutB Δ πM.mode rF fW
    (fun r ↦ (πM.preB r).1) (fun r ↦ (πM.postAB r).1) (fun r ↦ (πR.b r).1)
  -- Helper: for `u ∈ R ∩ D.strictAncestors b`, if `slot u < rF` (or `slot u ≤ rF ∧ Δ ≤ w vF`),
  -- then `u ∈ R ∩ D.strictAncestors vF = R ∩ D.strictAncestors a`!
  have hR_slot_lt : ∀ r : Fin K, r < rF →
      dtSmall D w K Δ hK (R ∩ D.strictAncestors b) r =
        dtSmall D w K Δ hK (R ∩ D.strictAncestors a) r ∧
      dtBig D w K Δ hK (R ∩ D.strictAncestors b) r =
        dtBig D w K Δ hK (R ∩ D.strictAncestors a) r := by
    intro r hr
    have hflt_eq : (R ∩ D.strictAncestors b).filter (fun u ↦ dtSlot D w K Δ hK u = r) =
        (R ∩ D.strictAncestors a).filter (fun u ↦ dtSlot D w K Δ hK u = r) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨⟨huR, hub⟩, hsu⟩
        have hv_in_b : vF ∈ insert b (D.strictAncestors b) := by
          rcases hv_le_b with rfl | hvb
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem hvb
        have huv : u ∈ D.strictAncestors vF :=
          mem_strictAncestors_of_slot_lt hnd hw hK hΔ hW hcost hbV hub hv_in_b
            (by rw [hsu, ← hrFM]; exact hr)
        exact ⟨⟨huR, (hR_sep u huR).mpr huv⟩, hsu⟩
      · rintro ⟨⟨huR, hua⟩, hsu⟩
        have huv := (hR_sep u huR).mp hua
        have hub : u ∈ D.strictAncestors b := by
          rcases hv_le_b with rfl | hvb
          · exact huv
          · exact SearchTree.strictAncestors_trans hnd hvb (Finset.mem_insert_of_mem huv)
        exact ⟨⟨huR, hub⟩, hsu⟩
    constructor
    · rw [dtSmall_eq_sum, dtSmall_eq_sum]
      have : ∀ X : Finset V, X.filter (fun u ↦ w u < Δ ∧ dtSlot D w K Δ hK u = r) =
          (X.filter (fun u ↦ dtSlot D w K Δ hK u = r)).filter (fun u ↦ w u < Δ) := fun X ↦ by
        ext u; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨h1, h2, h3⟩⟩
      rw [this, this, hflt_eq]
    · rw [dtBig_eq_sum, dtBig_eq_sum]
      have : ∀ X : Finset V, X.filter (fun u ↦ Δ ≤ w u ∧ dtSlot D w K Δ hK u = r) =
          (X.filter (fun u ↦ dtSlot D w K Δ hK u = r)).filter (fun u ↦ Δ ≤ w u) := fun X ↦ by
        ext u; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨h1, h2, h3⟩⟩
      rw [this, this, hflt_eq]
  have hR_slot_big : Δ ≤ w vF →
      dtSmall D w K Δ hK (R ∩ D.strictAncestors b) rF =
        dtSmall D w K Δ hK (R ∩ D.strictAncestors a) rF := by
    intro hbig
    have hflt_eq : (R ∩ D.strictAncestors b).filter (fun u ↦ dtSlot D w K Δ hK u = rF) =
        (R ∩ D.strictAncestors a).filter (fun u ↦ dtSlot D w K Δ hK u = rF) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨⟨huR, hub⟩, hsu⟩
        have huv : u ∈ D.strictAncestors vF := by
          rcases hv_le_b with rfl | hvb
          · exact hub
          · exact mem_strictAncestors_of_slot_le_big hnd hK hΔ hW hcost hub hvb
              (fun h ↦ hR_not_vF (h ▸ huR)) hbig (by rw [hsu, ← hrFM])
        exact ⟨⟨huR, (hR_sep u huR).mpr huv⟩, hsu⟩
      · rintro ⟨⟨huR, hua⟩, hsu⟩
        have huv := (hR_sep u huR).mp hua
        have hub : u ∈ D.strictAncestors b := by
          rcases hv_le_b with rfl | hvb
          · exact huv
          · exact SearchTree.strictAncestors_trans hnd hvb (Finset.mem_insert_of_mem huv)
        exact ⟨⟨huR, hub⟩, hsu⟩
    rw [dtSmall_eq_sum, dtSmall_eq_sum]
    have : ∀ X : Finset V, X.filter (fun u ↦ w u < Δ ∧ dtSlot D w K Δ hK u = rF) =
        (X.filter (fun u ↦ dtSlot D w K Δ hK u = rF)).filter (fun u ↦ w u < Δ) := fun X ↦ by
      ext u; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨h1, h2, h3⟩⟩
    rw [this, this, hflt_eq]
  have hR_big_ge : ∀ r : Fin K, rF ≤ r →
      dtBig D w K Δ hK (R ∩ D.strictAncestors a) r = 0 := by
    intro r hr
    rw [dtBig_eq_sum]
    rw [Finset.sum_eq_zero]
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_inter] at hu
    have huv := (hR_sep u hu.1.1).mp hu.1.2
    have hlt := dtSlot_lt_of_mem_big hnd hK hΔ hW hcost hvV huv hu.2.1
    rw [hu.2.2, ← hrFM] at hlt
    exact absurd hlt (not_lt.mpr hr)
  -- Helper: `dtSmall/dtBig` decompositions of `A_out`
  have hM_sub_out : M ⊆ C_out := fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  have hR_sub_out : R ⊆ C_out := fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
  have hMR_disj_a : Disjoint (M ∩ D.strictAncestors a) (R ∩ D.strictAncestors a) :=
    Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjMR
  have hM_anc_vF_sub_a : M ∩ D.strictAncestors vF ⊆ M ∩ D.strictAncestors a := by
    intro u hu; simp only [Finset.mem_inter] at hu ⊢
    refine ⟨hu.1, ?_⟩
    rcases hv_le_a with rfl | hva
    · exact hu.2
    · exact SearchTree.strictAncestors_trans hnd hva (Finset.mem_insert_of_mem hu.2)
  have hMer_sub_M : (M.erase vF) ∩ D.strictAncestors a ⊆ M ∩ D.strictAncestors a :=
    Finset.inter_subset_inter (Finset.erase_subset vF M) (Finset.Subset.refl _)
  -- Prove `fS r ≤ dtSmall A_out r` and `fB r = dtBig A_out r` for all `r : Fin K`!
  have hfS_le : ∀ r : Fin K, fS r ≤ dtSmall D w K Δ hK A_out r := by
    intro r
    have hMR_le : dtSmall D w K Δ hK (M ∩ D.strictAncestors a) r +
        dtSmall D w K Δ hK (R ∩ D.strictAncestors a) r ≤ dtSmall D w K Δ hK A_out r := by
      rw [← dtSmall_union D w K Δ hK hMR_disj_a r]
      exact dtSmall_mono D w K Δ hK (Finset.union_subset
        (Finset.inter_subset_inter hM_sub_out (Finset.Subset.refl _))
        (Finset.inter_subset_inter hR_sub_out (Finset.Subset.refl _))) r
    dsimp only [fS]; rw [cluster1SplitOutS_apply]
    cases hm : πM.mode with
    | beforeB =>
      have hv_eq_b : vF = b := by
        rw [hm] at hmM; by_cases ha : vF = a
        · simp [ha] at hmM
        · by_cases hb : vF = b
          · exact hb
          · simp [ha, hb] at hmM
      subst hv_eq_b
      have hba : vF ∈ D.strictAncestors a := hvall a (left_mem_treePathVerts hT a vF) hab
      have hM_er : M.erase vF = M := Finset.erase_eq_of_notMem hbM
      have hdisj_bMR : Disjoint {vF} ((M ∪ R) ∩ D.strictAncestors a) := by
        rw [Finset.disjoint_singleton_left]
        intro h; rcases Finset.mem_union.mp (Finset.mem_inter.mp h).1 with h1 | h1
        · exact hbM h1
        · exact hbR h1
      have hAout_eq : A_out = insert vF ((M ∪ R) ∩ D.strictAncestors a) := by
        ext x; simp only [A_out, C_out, Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.imp id (fun h ↦ ⟨h, h2⟩),
          fun h ↦ h.elim (fun h1 ↦ ⟨Or.inl h1, h1 ▸ hba⟩) (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩)⟩
      by_cases h1 : r < rF
      · simp only [h1, ↓reduceIte]
        have h_pre := le_trans (hpreS r) (dtSmall_mono D w K Δ hK hM_anc_vF_sub_a r)
        have h_R := (hR_slot_lt r h1).1 ▸ hRs r
        omega
      · by_cases h2 : r = rF
        · subst h2; simp only [lt_irrefl, ↓reduceIte]
          have hR_le : (πR.s rF).1 ≤ dtSmall D w K Δ hK (R ∩ D.strictAncestors a) rF :=
            le_trans (hRs rF) (dtSmall_mono D w K Δ hK (fun u hu ↦
              Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1,
                (hR_sep u (Finset.mem_inter.mp hu).1).mpr (Finset.mem_inter.mp hu).2⟩) rF)
          by_cases h3 : fW < Δ
          · simp only [h3, ↓reduceIte]
            have hAout_sum : dtSmall D w K Δ hK A_out rF =
                w vF + dtSmall D w K Δ hK (M ∩ D.strictAncestors a) rF +
                  dtSmall D w K Δ hK (R ∩ D.strictAncestors a) rF := by
              have hltw : w vF < Δ := hfwM ▸ h3
              rw [hAout_eq, ← Finset.singleton_union, dtSmall_union D w K Δ hK hdisj_bMR,
                dtSmall_singleton, ← hrFM, Finset.union_inter_distrib_right,
                dtSmall_union D w K Δ hK hMR_disj_a]
              simp only [hltw, and_self, ↓reduceIte]
              omega
            have hM_le := hM_er ▸ hpAS rF
            rw [hAout_sum, hfwM]; omega
          · simp only [h3, ↓reduceIte]
            have h_pre := le_trans (hpreS rF) (dtSmall_mono D w K Δ hK hM_anc_vF_sub_a rF)
            omega
        · simp only [h1, h2, ↓reduceIte]
          have hM_le := le_trans (Nat.le_add_left _ _) (hM_er ▸ hpAS r)
          omega
    | splitInC =>
      have hva : vF ≠ a := by rw [hm] at hmM; intro h; simp [h] at hmM
      have hvb : vF ≠ b := by rw [hm] at hmM; intro h; subst h; simp [hab.symm] at hmM
      have hvM : vF ∈ M := by
        rcases Finset.mem_insert.mp hv_in_M with h1 | h1
        · exact absurd h1 hva
        · rcases Finset.mem_insert.mp h1 with h2 | h2
          · exact absurd h2 hvb
          · exact h2
      have hv_anc_a : vF ∈ D.strictAncestors a :=
        hvall a (left_mem_treePathVerts hT a b) (Ne.symm hva)
      by_cases h1 : r < rF
      · simp only [h1, ↓reduceIte]
        have h_pre := le_trans (hpreS r) (dtSmall_mono D w K Δ hK hM_anc_vF_sub_a r)
        have h_R := (hR_slot_lt r h1).1 ▸ hRs r
        omega
      · by_cases h2 : r = rF
        · subst h2; simp only [lt_irrefl, ↓reduceIte]
          by_cases h3 : fW < Δ
          · simp only [h3, ↓reduceIte]
            have hM_split : M ∩ D.strictAncestors a =
                insert vF ((M.erase vF) ∩ D.strictAncestors a) := by
              ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
              constructor
              · intro ⟨hxM, hxa⟩
                by_cases hxv : x = vF
                · exact Or.inl hxv
                · exact Or.inr ⟨⟨hxv, hxM⟩, hxa⟩
              · rintro (rfl | ⟨⟨_, hxM⟩, hxa⟩)
                · exact ⟨hvM, hv_anc_a⟩
                · exact ⟨hxM, hxa⟩
            have hdisj_v : Disjoint {vF} ((M.erase vF) ∩ D.strictAncestors a) := by
              rw [Finset.disjoint_singleton_left]; intro h
              exact (Finset.mem_erase.mp (Finset.mem_inter.mp h).1).1 rfl
            have hM_sum : dtSmall D w K Δ hK (M ∩ D.strictAncestors a) rF =
                w vF + dtSmall D w K Δ hK ((M.erase vF) ∩ D.strictAncestors a) rF := by
              have hltw : w vF < Δ := hfwM ▸ h3
              rw [hM_split, ← Finset.singleton_union, dtSmall_union D w K Δ hK hdisj_v,
                dtSmall_singleton, ← hrFM]
              simp only [hltw, and_self, ↓reduceIte]
            have := hpAS rF
            rw [hfwM]; omega
          · simp only [h3, ↓reduceIte]
            have hbig : Δ ≤ w vF := hfwM ▸ not_lt.mp h3
            have h_pre := le_trans (hpreS rF) (dtSmall_mono D w K Δ hK hM_anc_vF_sub_a rF)
            have h_R := hR_slot_big hbig ▸ hRs rF
            omega
        · simp only [h1, h2, ↓reduceIte]
          have hM_le := le_trans (le_trans (Nat.le_add_left _ _) (hpAS r))
            (dtSmall_mono D w K Δ hK hMer_sub_M r)
          omega
    | beforeA =>
      have hv_eq_a : vF = a := by
        rw [hm] at hmM; by_cases ha : vF = a
        · exact ha
        · by_cases hb : vF = b
          · subst hb; simp [hab.symm] at hmM
          · simp [ha, hb] at hmM
      subst hv_eq_a
      by_cases h1 : r < rF
      · simp only [h1, ↓reduceIte]
        have h_pre := hpreS r
        have h_R := (hR_slot_lt r h1).1 ▸ hRs r
        omega
      · by_cases h2 : r = rF
        · subst h2; simp only [lt_irrefl, ↓reduceIte]
          by_cases h3 : fW < Δ
          · simp only [h3, ↓reduceIte]
            exact le_trans (hpreS rF) (dtSmall_mono D w K Δ hK
              (Finset.inter_subset_inter hM_sub_out (Finset.Subset.refl _)) rF)
          · simp only [h3, ↓reduceIte]
            have hbig : Δ ≤ w vF := hfwM ▸ not_lt.mp h3
            have h_pre := hpreS rF
            have h_R := hR_slot_big hbig ▸ hRs rF
            omega
        · simp only [h1, h2, ↓reduceIte]; exact Nat.zero_le _
  have hfB_eq : ∀ r : Fin K, fB r = dtBig D w K Δ hK A_out r := by
    intro r
    -- First show: `A_out` big vertices come from `M`, `R`, and (only if `vF = b`) `{b}`!
    have hb_anc_iff : b ∈ D.strictAncestors a ↔ vF = b := by
      constructor
      · intro hba
        by_contra hne
        have hvb := hvall b (right_mem_treePathVerts hT a b) (Ne.symm hne)
        rcases hv_le_a with rfl | hva
        · exact SearchTree.strictAncestors_asymm hnd hba hvb
        · exact not_mem_strictAncestors_of_sep hT hD hvP hva hvb hba
      · rintro rfl; exact hvall a (left_mem_treePathVerts hT a vF) hab
    have hAout_big : dtBig D w K Δ hK A_out r =
        (if vF = b then dtBig D w K Δ hK {b} r else 0) +
        dtBig D w K Δ hK (M ∩ D.strictAncestors a) r +
        dtBig D w K Δ hK (R ∩ D.strictAncestors a) r := by
      by_cases hvb : vF = b
      · have hba : b ∈ D.strictAncestors a := hb_anc_iff.mpr hvb
        have hdisj_b : Disjoint {b} ((M ∪ R) ∩ D.strictAncestors a) := by
          rw [Finset.disjoint_singleton_left]
          intro h; rcases Finset.mem_union.mp (Finset.mem_inter.mp h).1 with h1 | h1
          · exact hbM h1
          · exact hbR h1
        have hAeq : A_out = {b} ∪ ((M ∪ R) ∩ D.strictAncestors a) := by
          ext x; simp only [A_out, C_out, Finset.mem_inter, Finset.mem_insert,
            Finset.mem_union, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.imp id (fun h ↦ ⟨h, h2⟩),
            fun h ↦ h.elim (fun h1 ↦ ⟨Or.inl h1, h1 ▸ hba⟩) (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩)⟩
        simp only [hvb, ↓reduceIte]
        rw [hAeq, dtBig_union D w K Δ hK hdisj_b,
          Finset.union_inter_distrib_right, dtBig_union D w K Δ hK hMR_disj_a]
        omega
      · have hbna : b ∉ D.strictAncestors a := fun h ↦ hvb (hb_anc_iff.mp h)
        have hAeq : A_out = (M ∩ D.strictAncestors a) ∪ (R ∩ D.strictAncestors a) := by
          ext x; simp only [A_out, C_out, Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
          constructor
          · rintro ⟨rfl | hMR, hxa⟩
            · exact absurd hxa hbna
            · exact hMR.imp (fun h ↦ ⟨h, hxa⟩) (fun h ↦ ⟨h, hxa⟩)
          · rintro (⟨hM, hxa⟩ | ⟨hR, hxa⟩)
            · exact ⟨Or.inr (Or.inl hM), hxa⟩
            · exact ⟨Or.inr (Or.inr hR), hxa⟩
        simp only [hvb, ↓reduceIte, zero_add]
        rw [hAeq, dtBig_union D w K Δ hK hMR_disj_a]
    -- Also for `M`, split `M ∩ anc(a)` into `vF` (if `vF ∈ M`), `M ∩ anc(vF)` (slot < rF),
    -- and `(M.erase vF) ∩ (anc(a) \ anc(vF))` (slot ≥ rF)!
    have hM_big_lt : r < rF →
        dtBig D w K Δ hK (M ∩ D.strictAncestors a) r =
        dtBig D w K Δ hK (M ∩ D.strictAncestors vF) r := by
      intro hr
      rw [dtBig_eq_sum]
      congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨⟨huM, hua⟩, hb, hsu⟩
        have hv_in_a : vF ∈ insert a (D.strictAncestors a) := by
          rcases hv_le_a with rfl | hva
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem hva
        exact ⟨⟨huM, mem_strictAncestors_of_slot_lt hnd hw hK hΔ hW hcost haV hua hv_in_a
          (by rw [hsu, ← hrFM]; exact hr)⟩, hb, hsu⟩
      · rintro ⟨⟨huM, huv⟩, hb, hsu⟩
        exact ⟨⟨huM, (Finset.mem_inter.mp (hM_anc_vF_sub_a (Finset.mem_inter.mpr ⟨huM, huv⟩))).2⟩,
          hb, hsu⟩
    have hM_big_ge : rF ≤ r →
        dtBig D w K Δ hK (M ∩ D.strictAncestors a) r =
        (if vF ∈ M ∧ vF ∈ D.strictAncestors a then dtBig D w K Δ hK {vF} r else 0) +
        dtBig D w K Δ hK ((M.erase vF) ∩ (D.strictAncestors a \ D.strictAncestors vF)) r := by
      intro hr
      have hflt_eq : (M ∩ D.strictAncestors a).filter (fun u ↦ Δ ≤ w u ∧ dtSlot D w K Δ hK u = r) =
          ((if vF ∈ M ∧ vF ∈ D.strictAncestors a then {vF} else ∅) ∪
            ((M.erase vF) ∩ (D.strictAncestors a \ D.strictAncestors vF))).filter
            (fun u ↦ Δ ≤ w u ∧ dtSlot D w K Δ hK u = r) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · rintro ⟨⟨huM, hua⟩, hbu, hsu⟩
          refine ⟨?_, hbu, hsu⟩
          by_cases huv : u = vF
          · subst huv; left; simp [huM, hua]
          · right
            refine ⟨⟨huv, huM⟩, hua, fun huv_anc ↦ ?_⟩
            have hlt := dtSlot_lt_of_mem_big hnd hK hΔ hW hcost hvV huv_anc hbu
            rw [hsu, ← hrFM] at hlt
            exact absurd hlt (not_lt.mpr hr)
        · rintro ⟨h1, hbu, hsu⟩
          refine ⟨?_, hbu, hsu⟩
          rcases h1 with h1 | ⟨⟨_, huM⟩, hua, _⟩
          · split_ifs at h1 with hvMa
            · rw [Finset.mem_singleton.mp h1]; exact hvMa
            · simp at h1
          · exact ⟨huM, hua⟩
      have hd : Disjoint (if vF ∈ M ∧ vF ∈ D.strictAncestors a then ({vF} : Finset V) else ∅)
          ((M.erase vF) ∩ (D.strictAncestors a \ D.strictAncestors vF)) := by
        split_ifs
        · rw [Finset.disjoint_singleton_left]; intro h
          exact (Finset.mem_erase.mp (Finset.mem_inter.mp h).1).1 rfl
        · exact Finset.disjoint_empty_left _
      rw [dtBig_eq_sum, dtBig_eq_sum]
      rw [hflt_eq, Finset.filter_union, Finset.sum_union
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd)]
      congr 1
      split_ifs <;> simp
    rw [hAout_big]
    dsimp only [fB]; rw [cluster1SplitOutB_apply]
    cases hm : πM.mode with
    | beforeB =>
      have hv_eq_b : vF = b := by
        rw [hm] at hmM; by_cases ha : vF = a
        · simp [ha] at hmM
        · by_cases hb : vF = b
          · exact hb
          · simp [ha, hb] at hmM
      subst hv_eq_b
      simp only [↓reduceIte]
      by_cases h1 : r < rF
      · simp only [h1, ↓reduceIte]
        have hnotr : rF ≠ r := ne_of_gt h1
        rw [hpreB r, hRb r, hM_big_lt h1, (hR_slot_lt r h1).2, dtBig_singleton, ← hrFM]
        simp [hnotr]
      · by_cases h2 : r = rF
        · subst h2; simp only [lt_irrefl, ↓reduceIte]
          rw [hM_big_ge le_rfl, hR_big_ge rF le_rfl]
          simp only [hbM, false_and, ↓reduceIte, zero_add, add_zero]
          by_cases h3 : fW < Δ
          · simp only [h3, ↓reduceIte]
            have hnb : ¬ Δ ≤ w vF := by rw [← hfwM]; omega
            rw [hpAB rF, dtBig_singleton, ← hrFM]
            simp only [hnb, false_and, ↓reduceIte, zero_add]
          · simp only [h3, ↓reduceIte]
            have hbig : Δ ≤ w vF := hfwM ▸ not_lt.mp h3
            have hpAB0 := (hbigM hbig).2.2.1
            rw [hpAB rF] at hpAB0
            rw [dtBig_singleton, ← hrFM, hpAB0]
            simp only [hbig, and_self, ↓reduceIte, add_zero, hfwM]
        · simp only [h1, h2, ↓reduceIte]
          have hge : rF ≤ r := not_lt.mp h1
          have hne : rF ≠ r := Ne.symm h2
          rw [hpAB r, hM_big_ge hge, hR_big_ge r hge, dtBig_singleton, ← hrFM]
          simp only [hbM, false_and, hne, and_false, ↓reduceIte, zero_add, add_zero]
    | splitInC =>
      have hva : vF ≠ a := by rw [hm] at hmM; intro h; simp [h] at hmM
      have hvb : vF ≠ b := by rw [hm] at hmM; intro h; subst h; simp [hab.symm] at hmM
      have hvM : vF ∈ M := by
        rcases Finset.mem_insert.mp hv_in_M with h1 | h1
        · exact absurd h1 hva
        · rcases Finset.mem_insert.mp h1 with h2 | h2
          · exact absurd h2 hvb
          · exact h2
      have hv_anc_a : vF ∈ D.strictAncestors a :=
        hvall a (left_mem_treePathVerts hT a b) (Ne.symm hva)
      simp only [hvb, ↓reduceIte, zero_add]
      by_cases h1 : r < rF
      · simp only [h1, ↓reduceIte]
        rw [hpreB r, hRb r, hM_big_lt h1, (hR_slot_lt r h1).2]
      · by_cases h2 : r = rF
        · subst h2; simp only [lt_irrefl, ↓reduceIte]
          rw [hM_big_ge le_rfl, hR_big_ge rF le_rfl]
          simp only [hvM, hv_anc_a, and_self, ↓reduceIte, add_zero]
          by_cases h3 : fW < Δ
          · simp only [h3, ↓reduceIte]
            have hnb : ¬ Δ ≤ w vF := by rw [← hfwM]; omega
            rw [hpAB rF, dtBig_singleton, ← hrFM]
            simp only [hnb, false_and, ↓reduceIte, zero_add]
          · simp only [h3, ↓reduceIte]
            have hbig : Δ ≤ w vF := hfwM ▸ not_lt.mp h3
            have hpAB0 := (hbigM hbig).2.2.1
            rw [hpAB rF] at hpAB0
            rw [dtBig_singleton, ← hrFM, hpAB0]
            simp only [hbig, and_self, ↓reduceIte, add_zero, hfwM]
        · simp only [h1, h2, ↓reduceIte]
          have hge : rF ≤ r := not_lt.mp h1
          have hne : rF ≠ r := Ne.symm h2
          rw [hpAB r, hM_big_ge hge, hR_big_ge r hge, dtBig_singleton, ← hrFM]
          simp only [hvM, hv_anc_a, and_self, hne, and_false, ↓reduceIte, zero_add, add_zero]
    | beforeA =>
      have hv_eq_a : vF = a := by
        rw [hm] at hmM; by_cases ha : vF = a
        · exact ha
        · by_cases hb : vF = b
          · subst hb; simp [hab.symm] at hmM
          · simp [ha, hb] at hmM
      subst hv_eq_a
      simp only [hab, ↓reduceIte, zero_add]
      by_cases h1 : r < rF
      · simp only [h1, ↓reduceIte]
        rw [hpreB r, hRb r, hM_big_lt h1, (hR_slot_lt r h1).2]
      · simp only [h1, ↓reduceIte]
        have hge : rF ≤ r := not_lt.mp h1
        rw [hM_big_ge hge, hR_big_ge r hge, Finset.sdiff_self, Finset.inter_empty, dtBig_empty]
        simp only [SearchTree.not_mem_strictAncestors_self hnd vF, and_false, ↓reduceIte, add_zero]
  have hfS_lt : ∀ r : Fin K, fS r < 2 * Δ := fun r ↦
    lt_of_le_of_lt (hfS_le r) (dtSmall_lt_two_mul hnd hw hK hΔ hW hcost Finset.inter_subset_right r)
  have hfB_le : ∀ r : Fin K, fB r ≤ W := fun r ↦ by
    rw [hfB_eq r]; exact dtBig_le_W hnd hK hΔ hW hcost Finset.inter_subset_right r
  let π_out : Profile1 K W Δ := ⟨πM.rA, mkSmallVec fS hfS_lt, mkBigVec fB hfB_le⟩
  refine ⟨π_out, cluster1SplitPlan w Δ a b pM pR, ?_, hrAM, hfS_le, hfB_eq⟩
  rw [candSplit1_apply]
  dsimp only
  rw [htM, htR]
  dsimp only
  have hc : πR.rA = πM.rB ∧
      (∀ r : Fin K, r < rF → (πM.preB r).1 = 0 ∨ (πR.b r).1 = 0) ∧
      (∀ r : Fin K, rF ≤ r → (πM.postBB r).1 = 0 ∨ (πR.b r).1 = 0) ∧
      (Δ ≤ fW → πM.mode ≠ .beforeA → rF.1 < πM.rA.1) ∧
      (Δ ≤ fW → πM.mode ≠ .beforeB → rF.1 < πM.rB.1) ∧
      (Δ ≤ fW → πM.mode ≠ .beforeB → (πR.b rF).1 = 0) ∧
      (πM.mode ≠ .beforeB → ∀ r : Fin K,
        (πM.postBS r).1 + suffixSmallWeights rF (decide (Δ ≤ fW)) (fun j ↦ (πR.s j).1) r <
          2 * Δ) ∧
      (πM.mode ≠ .beforeB → ∀ r : Fin K, rF.1 ≤ r.1 → r.1 ≤ πM.rB.1 →
        (Δ ≤ fW → rF.1 < r.1) →
        (0 < (πM.postBS r).1 + suffixSmallWeights rF (decide (Δ ≤ fW)) (fun i ↦ (πR.s i).1) r ∨
         0 < (πM.postBB r).1 + suffixBigWeights rF (fun i ↦ (πR.b i).1) r ∨ r = πM.rB) →
        (if Δ ≤ fW then fW else 0) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ rF.1 ≤ j.1 ∧ j.1 < r.1),
            (((πM.postBS j).1 +
                suffixSmallWeights rF (decide (Δ ≤ fW)) (fun i ↦ (πR.s i).1) j) +
             ((πM.postBB j).1 +
                suffixBigWeights rF (fun i ↦ (πR.b i).1) j))) < (r.1 - rF.1 + 1) * Δ) ∧
      (∀ r : Fin K, fS r < 2 * Δ) ∧ (∀ r : Fin K, fB r ≤ W) :=
    ⟨hrR_eq, hbig_pre, hbig_post, hbig_lt_A, hbig_lt_B, hRbigF, hsmall_lt_B, hpref_B,
      hfS_lt, hfB_le⟩
  rw [dite_eq_left_of_eq_true (eq_true hc)]

/-- Step completeness for `candSplit2MFork` (`vF = m`). -/
theorem candSplit2MFork_complete [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S L R M : Finset V} {D : SearchTree V} (hD : IsDecisionTree T S D)
    {w : V → ℕ} (hw : ∀ v, 1 ≤ w v) {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hW : W < K * Δ)
    (hcost : D.natCost w ≤ W) {a b m : V}
    (hmS : m ∈ S) (hab : a ≠ b) (ham : a ≠ m) (hbm : b ≠ m)
    (hmL : m ∉ L) (hmR : m ∉ R) (hmM : m ∉ M)
    (hdisjLR : Disjoint L R) (hdisjLM : Disjoint L M) (hdisjRM : Disjoint R M)
    (hT_L : IsSubtreeSet T (insert a (insert m L)))
    (hT_R : IsSubtreeSet T (insert m (insert b R)))
    (hT_M : IsSubtreeSet T (insert m M))
    (haR : a ∉ R) (haM : a ∉ M) (hbL : b ∉ L) (hbM : b ∉ M)
    (hma_anc : m ∈ D.strictAncestors a) (hmb_anc : m ∈ D.strictAncestors b)
    {tL tR : DPTable2 V K W Δ} {tS : DPTable1 V K W Δ}
    {πL πR : Profile2 K W Δ} {πS : Profile1 K W Δ} {pL pR : Plan2 V K} {pS : Plan1 V K}
    (htL : tL πL = some pL) (htR : tR πR = some pR) (htS : tS πS = some pS)
    (hML : Profile2Matches D w hK L a m m πL) (hMR : Profile2Matches D w hK R m b m πR)
    (hMS : Profile1Matches D w hK M m πS) :
    ∃ π p, candSplit2MFork w m tL tR tS (πL, πR, πS) = some (π, p) ∧
      Profile2Matches D w hK (insert m (L ∪ R ∪ M)) a b m π := by
  have hnd := hD.nodupVerts
  have hmV : m ∈ D.verts := hD.verts_eq.symm ▸ hmS
  obtain ⟨hmL_eq, hrAL, hrBL, hrFL, _, hpreSL, hpreBL, hpASL, hpABL, _, _, hgtL, hltL, hbigL⟩ := hML
  obtain ⟨hmR_eq, hrAR, hrBR, hrFR, _, hpreSR, hpreBR, _, _, hpBSR, hpBBR, hgtR, hltR, hbigR⟩ := hMR
  obtain ⟨hrAS, hSs, hSb⟩ := hMS
  set rM := πL.rB
  set C := insert m (L ∪ R ∪ M)
  have hCer : C.erase m = L ∪ R ∪ M := by
    ext x; simp only [C, Finset.mem_erase, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨hx, rfl | h⟩
      · exact absurd rfl hx
      · exact h
    · intro h
      refine ⟨fun hxm ↦ ?_, Or.inr h⟩
      subst hxm; rcases h with (h1 | h1) | h1
      · exact hmL h1
      · exact hmR h1
      · exact hmM h1
  have hC_anc_m : C ∩ D.strictAncestors m =
      (L ∩ D.strictAncestors m) ∪ (R ∩ D.strictAncestors m) ∪ (M ∩ D.strictAncestors m) := by
    ext x; simp only [C, Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | h, hxm⟩
      · exact absurd hxm (SearchTree.not_mem_strictAncestors_self hnd x)
      · rcases h with (h1 | h1) | h1
        · exact Or.inl (Or.inl ⟨h1, hxm⟩)
        · exact Or.inl (Or.inr ⟨h1, hxm⟩)
        · exact Or.inr ⟨h1, hxm⟩
    · rintro ((⟨h1, hxm⟩ | ⟨h1, hxm⟩) | ⟨h1, hxm⟩)
      · exact ⟨Or.inr (Or.inl (Or.inl h1)), hxm⟩
      · exact ⟨Or.inr (Or.inl (Or.inr h1)), hxm⟩
      · exact ⟨Or.inr (Or.inr h1), hxm⟩
  -- Separation: `R` and `M` vertices in `anc(a)` lie in `anc(m)`, and similarly for `L, M` & `b`.
  have hRM_sep_a : ∀ u ∈ R ∪ M, u ∈ D.strictAncestors a → u ∈ D.strictAncestors m := by
    intro u hu hua
    have hum : u ≠ m := fun h ↦ by
      subst h; rcases Finset.mem_union.mp hu with h1 | h1 <;> [exact hmR h1; exact hmM h1]
    have hP : m ∈ treePathVerts T hT a u := by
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
        rw [hEq]; exact Finset.mem_union_left _ (right_mem_treePathVerts hT a m)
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
        rw [hEq]; exact Finset.mem_union_left _ (right_mem_treePathVerts hT a m)
    exact (mem_strictAncestors_iff_of_path_sep hT hD hP hum (Or.inr hma_anc)).mp hua
  have hLM_sep_b : ∀ u ∈ L ∪ M, u ∈ D.strictAncestors b → u ∈ D.strictAncestors m := by
    intro u hu hub
    have hum : u ≠ m := fun h ↦ by
      subst h; rcases Finset.mem_union.mp hu with h1 | h1 <;> [exact hmL h1; exact hmM h1]
    have hP : m ∈ treePathVerts T hT b u := by
      rcases Finset.mem_union.mp hu with huL | huM
      · have hT_R' : IsSubtreeSet T (insert b (insert m R)) := by rwa [Finset.insert_comm]
        have hEq := treePathVerts_union_of_inter_singleton hT hT_R' hT_L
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
        rw [hEq]; exact Finset.mem_union_left _ (right_mem_treePathVerts hT b m)
      · have hT_R' : IsSubtreeSet T (insert b (insert m R)) := by rwa [Finset.insert_comm]
        have hEq := treePathVerts_union_of_inter_singleton hT hT_R' hT_M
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
        rw [hEq]; exact Finset.mem_union_left _ (right_mem_treePathVerts hT b m)
    exact (mem_strictAncestors_iff_of_path_sep hT hD hP hum (Or.inr hmb_anc)).mp hub
  have hdLR_m : Disjoint (L ∩ D.strictAncestors m) (R ∩ D.strictAncestors m) :=
    Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjLR
  have hdLRM_m : Disjoint ((L ∩ D.strictAncestors m) ∪ (R ∩ D.strictAncestors m))
      (M ∩ D.strictAncestors m) :=
    Finset.disjoint_union_left.mpr
      ⟨Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjLM,
       Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjRM⟩
  let preS : Fin K → ℕ := fun r ↦ (πL.preS r).1 + (πR.preS r).1 + (πS.s r).1
  let preB : Fin K → ℕ := fun r ↦ (πL.preB r).1 + (πR.preB r).1 + (πS.b r).1
  have hpreS_le : ∀ r, preS r ≤ dtSmall D w K Δ hK (C ∩ D.strictAncestors m) r := fun r ↦ by
    rw [hC_anc_m, dtSmall_union D w K Δ hK hdLRM_m, dtSmall_union D w K Δ hK hdLR_m]
    exact Nat.add_le_add (Nat.add_le_add (hpreSL r) (hpreSR r)) (hSs r)
  have hpreB_eq : ∀ r, preB r = dtBig D w K Δ hK (C ∩ D.strictAncestors m) r := fun r ↦ by
    dsimp only [preB]
    rw [hC_anc_m, dtBig_union D w K Δ hK hdLRM_m, dtBig_union D w K Δ hK hdLR_m,
      hpreBL r, hpreBR r, hSb r]
  have hpreS_lt : ∀ r, preS r < 2 * Δ := fun r ↦
    lt_of_le_of_lt (hpreS_le r)
      (dtSmall_lt_two_mul hnd hw hK hΔ hW hcost Finset.inter_subset_right r)
  have hpreB_le : ∀ r, preB r ≤ W := fun r ↦ by
    rw [hpreB_eq r]; exact dtBig_le_W hnd hK hΔ hW hcost Finset.inter_subset_right r
  have hwm_le : w m ≤ W := le_trans (Nat.le_add_left _ _)
    (le_trans (dtStartTime_add_weight_le hnd w hmV) hcost)
  have hLRb : ∀ r : Fin K, r < rM → (πL.preB r).1 = 0 ∨ (πR.preB r).1 = 0 := fun r _ ↦ by
    rw [hpreBL r, hpreBR r]
    exact dtBig_disjoint_zero hnd hK hΔ hW hcost Finset.inter_subset_right
      Finset.inter_subset_right hdLR_m r
  have hLRSb : ∀ r : Fin K, r < rM →
      ((πL.preB r).1 = 0 ∧ (πR.preB r).1 = 0) ∨ (πS.b r).1 = 0 := fun r _ ↦ by
    rcases dtBig_disjoint_zero hnd hK hΔ hW hcost
        (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
        Finset.inter_subset_right hdLRM_m r with h0 | h0
    · rw [dtBig_union D w K Δ hK hdLR_m, ← hpreBL r, ← hpreBR r] at h0
      left; omega
    · right; rw [hSb r, h0]
  have hmodeL : πL.mode = .beforeB := by rw [hmL_eq]; simp [ham.symm]
  have hmodeR : πR.mode = .beforeA := by rw [hmR_eq]; simp
  have hrFL_eq : πL.rFork = rM := hrFL.trans hrBL.symm
  have hrRA_eq : πR.rA = rM := hrAR.trans hrBL.symm
  have hrFR_eq : πR.rFork = rM := hrFR.trans hrBL.symm
  have hrSA_eq : πS.rA = rM := hrAS.trans hrBL.symm
  have hc : πL.mode = .beforeB ∧ πR.mode = .beforeA ∧
      πL.rFork = rM ∧ πR.rA = rM ∧ πR.rFork = rM ∧ πS.rA = rM ∧ w m ≤ W ∧
      (∀ r : Fin K, r < rM → (πL.preB r).1 = 0 ∨ (πR.preB r).1 = 0) ∧
      (∀ r : Fin K, r < rM → ((πL.preB r).1 = 0 ∧ (πR.preB r).1 = 0) ∨ (πS.b r).1 = 0) ∧
      (∀ r : Fin K, preS r < 2 * Δ) ∧ (∀ r : Fin K, preB r ≤ W) :=
    ⟨hmodeL, hmodeR, hrFL_eq, hrRA_eq, hrFR_eq, hrSA_eq, hwm_le, hLRb, hLRSb, hpreS_lt, hpreB_le⟩
  let π_out : Profile2 K W Δ := ⟨.splitInC, πL.rA, πR.rB, rM, ⟨w m, Nat.lt_succ_of_le hwm_le⟩,
    mkSmallVec preS hpreS_lt, mkBigVec preB hpreB_le, πL.postAS, πL.postAB, πR.postBS, πR.postBB⟩
  refine ⟨π_out, cluster2SplitPlan_mFork m pL pR pS, ?_, ?_⟩
  · rw [candSplit2MFork_apply]; dsimp only; rw [htL, htR, htS]; dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hc)]
  · have hLer : L.erase m = L := Finset.erase_eq_of_notMem hmL
    have hRer : R.erase m = R := Finset.erase_eq_of_notMem hmR
    have hpostA_eq : (C.erase m) ∩ (D.strictAncestors a \ D.strictAncestors m) =
        L ∩ (D.strictAncestors a \ D.strictAncestors m) := by
      ext x; simp only [hCer, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨(hxL | hxR) | hxM, hxa, hxm⟩
        · exact ⟨hxL, hxa, hxm⟩
        · exact absurd (hRM_sep_a x (Finset.mem_union_left _ hxR) hxa) hxm
        · exact absurd (hRM_sep_a x (Finset.mem_union_right _ hxM) hxa) hxm
      · rintro ⟨hxL, hxa, hxm⟩; exact ⟨Or.inl (Or.inl hxL), hxa, hxm⟩
    have hpostB_eq : (C.erase m) ∩ (D.strictAncestors b \ D.strictAncestors m) =
        R ∩ (D.strictAncestors b \ D.strictAncestors m) := by
      ext x; simp only [hCer, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨(hxL | hxR) | hxM, hxb, hxm⟩
        · exact absurd (hLM_sep_b x (Finset.mem_union_left _ hxL) hxb) hxm
        · exact ⟨hxR, hxb, hxm⟩
        · exact absurd (hLM_sep_b x (Finset.mem_union_right _ hxM) hxb) hxm
      · rintro ⟨hxR, hxb, hxm⟩; exact ⟨Or.inl (Or.inr hxR), hxb, hxm⟩
    have hR_m_sub_a : R ∩ D.strictAncestors m ⊆ R ∩ D.strictAncestors a := fun x hx ↦
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
        SearchTree.strictAncestors_trans hnd hma_anc
          (Finset.mem_insert_of_mem (Finset.mem_inter.mp hx).2)⟩
    have hM_m_sub_a : M ∩ D.strictAncestors m ⊆ M ∩ D.strictAncestors a := fun x hx ↦
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
        SearchTree.strictAncestors_trans hnd hma_anc
          (Finset.mem_insert_of_mem (Finset.mem_inter.mp hx).2)⟩
    have hL_m_sub_b : L ∩ D.strictAncestors m ⊆ L ∩ D.strictAncestors b := fun x hx ↦
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
        SearchTree.strictAncestors_trans hnd hmb_anc
          (Finset.mem_insert_of_mem (Finset.mem_inter.mp hx).2)⟩
    have hM_m_sub_b : M ∩ D.strictAncestors m ⊆ M ∩ D.strictAncestors b := fun x hx ↦
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
        SearchTree.strictAncestors_trans hnd hmb_anc
          (Finset.mem_insert_of_mem (Finset.mem_inter.mp hx).2)⟩
    refine ⟨by simp [π_out, ham.symm, hbm.symm], hrAL, hrBR, hrBL, rfl, hpreS_le, hpreB_eq,
      fun r ↦ ?_, fun r ↦ by rw [hpostA_eq, ← hLer]; exact hpABL r,
      fun r ↦ ?_, fun r ↦ by rw [hpostB_eq, ← hRer]; exact hpBBR r,
      fun r hr ↦ ?_,
      fun r hr ↦ ⟨(hltL r (hrFL_eq.symm ▸ hr)).1, (hltL r (hrFL_eq.symm ▸ hr)).2.1,
        (hltR r (hrFR_eq.symm ▸ hr)).2.2.1, (hltR r (hrFR_eq.symm ▸ hr)).2.2.2⟩,
      fun hb ↦ ?_⟩
    · dsimp only [π_out]; simp only [mkSmallVec_val, preS]
      have h1 : (πL.preS r).1 + (πL.postAS r).1 ≤ dtSmall D w K Δ hK (L ∩ D.strictAncestors a) r :=
        hLer ▸ hpASL r
      have h2 := le_trans (hpreSR r) (dtSmall_mono D w K Δ hK hR_m_sub_a r)
      have h3 := le_trans (hSs r) (dtSmall_mono D w K Δ hK hM_m_sub_a r)
      have hCa_un : (C.erase m) ∩ D.strictAncestors a =
          (L ∩ D.strictAncestors a) ∪ (R ∩ D.strictAncestors a) ∪ (M ∩ D.strictAncestors a) := by
        rw [hCer, Finset.union_inter_distrib_right, Finset.union_inter_distrib_right]
      have hd1 : Disjoint (L ∩ D.strictAncestors a) (R ∩ D.strictAncestors a) :=
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjLR
      have hd2 : Disjoint ((L ∩ D.strictAncestors a) ∪ (R ∩ D.strictAncestors a))
          (M ∩ D.strictAncestors a) :=
        Finset.disjoint_union_left.mpr
          ⟨Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjLM,
           Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjRM⟩
      rw [hCa_un, dtSmall_union D w K Δ hK hd2, dtSmall_union D w K Δ hK hd1]; omega
    · dsimp only [π_out]; simp only [mkSmallVec_val, preS]
      have h1 : (πR.preS r).1 + (πR.postBS r).1 ≤ dtSmall D w K Δ hK (R ∩ D.strictAncestors b) r :=
        hRer ▸ hpBSR r
      have h2 := le_trans (hpreSL r) (dtSmall_mono D w K Δ hK hL_m_sub_b r)
      have h3 := le_trans (hSs r) (dtSmall_mono D w K Δ hK hM_m_sub_b r)
      have hCb_un : (C.erase m) ∩ D.strictAncestors b =
          (L ∩ D.strictAncestors b) ∪ (R ∩ D.strictAncestors b) ∪ (M ∩ D.strictAncestors b) := by
        rw [hCer, Finset.union_inter_distrib_right, Finset.union_inter_distrib_right]
      have hd1 : Disjoint (L ∩ D.strictAncestors b) (R ∩ D.strictAncestors b) :=
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjLR
      have hd2 : Disjoint ((L ∩ D.strictAncestors b) ∪ (R ∩ D.strictAncestors b))
          (M ∩ D.strictAncestors b) :=
        Finset.disjoint_union_left.mpr
          ⟨Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjLM,
           Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjRM⟩
      rw [hCb_un, dtSmall_union D w K Δ hK hd2, dtSmall_union D w K Δ hK hd1]; omega
    · dsimp only [π_out]; simp only [mkSmallVec_val, mkBigVec_val, preS, preB]
      have hS0 : (πS.s r).1 = 0 ∧ (πS.b r).1 = 0 := by
        have hsm0 : dtSmall D w K Δ hK (M ∩ D.strictAncestors m) r = 0 := by
          rw [dtSmall_eq_sum]; rw [Finset.sum_eq_zero]; intro u hu
          simp only [Finset.mem_filter, Finset.mem_inter] at hu
          have hle := dtSlot_le_of_mem hnd hK hΔ hW hcost hmV hu.1.2
          rw [hu.2.2, ← hrBL] at hle; exact absurd hr (not_lt.mpr hle)
        have hbg0 : dtBig D w K Δ hK (M ∩ D.strictAncestors m) r = 0 := by
          rw [dtBig_eq_sum]; rw [Finset.sum_eq_zero]; intro u hu
          simp only [Finset.mem_filter, Finset.mem_inter] at hu
          have hle := dtSlot_le_of_mem hnd hK hΔ hW hcost hmV hu.1.2
          rw [hu.2.2, ← hrBL] at hle; exact absurd hr (not_lt.mpr hle)
        exact ⟨by have := hSs r; omega, by rw [hSb r, hbg0]⟩
      have hL0 := hgtL r (hrFL_eq.symm ▸ hr)
      have hR0 := hgtR r (hrFR_eq.symm ▸ hr)
      omega
    · dsimp only [π_out]; simp only [mkBigVec_val, preB]
      have hSb0 : (πS.b rM).1 = 0 := by
        rw [hSb rM]; rw [dtBig_eq_sum]; rw [Finset.sum_eq_zero]; intro u hu
        simp only [Finset.mem_filter, Finset.mem_inter] at hu
        have hlt := dtSlot_lt_of_mem_big hnd hK hΔ hW hcost hmV hu.1.2 hu.2.1
        rw [hu.2.2, ← hrBL] at hlt; exact absurd hlt (lt_irrefl _)
      have hL0 := hbigL hb
      have hR0 := hbigR hb
      rw [hrFL_eq] at hL0
      rw [hrFR_eq] at hR0
      exact ⟨by omega, hL0.2.1, hL0.2.2.1, hR0.2.2.2.1, hR0.2.2.2.2⟩

end Split1AndMForkCompleteness

end Papers.arxiv_2504_17887
