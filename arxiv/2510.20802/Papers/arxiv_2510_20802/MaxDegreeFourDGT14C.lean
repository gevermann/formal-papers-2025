module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, T. Devini de Mel, "A
   Classification of Long-Refinement Graphs for Colour Refinement", arXiv:2510.20802,
   https://arxiv.org/abs/2510.20802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2510_20802.MaxDegreeFourDGT14C2

/-!
# Section 5 Case `d = ℓ + 1`, Lemma 5.14 Singleton-Partner Branch (`MaxDegreeFourDGT14C`)

This module proves the `d = ℓ + 1, B_{j₀ - 1} = {s} ∈ E.singAtQ` branch of **Lemma 5.14**
(`main.tex:1408-1480`) under standard Lean axioms (`StandardEndData.lem_l12_triple_Pa1_d1_sing`),
dispatching `E.lp = 0` (`MaxDegreeFourDGT14C1`), `T.intr 0 = false` (`oddLR23_5 k`), and
`T.intr 0 = true` (`MaxDegreeFourDGT14C2`).
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DGT14C

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

include hmax in
/-- **Lemma 5.14** (`main.tex:1408-1480`), `d = ℓ + 1` singleton-partner branch
(`B_{j₀ - 1} = {s} ∈ E.singAtQ`): yields `oddLR23_5`, `sporadicDeg24 10`, `sporadicDeg24 13`,
and `sporadicDeg24 11`. -/
theorem StandardEndData.lem_l12_triple_Pa1_d1_sing (hd1 : E.d = T.ell + 1) (hb2 : T.b = T.a + 2)
    (hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell - 1) (E.chainClass 0) (T.pSet (T.a + 1)))
    (hK_pos : 0 < E.lp + E.t) (hstep0 : E.chainStepDeg 0 = 1)
    (hi_eq : T.intr T.a = T.intr 0 ∧ T.intr T.b = T.intr 0 ∧ T.intr (T.a + 1) = T.intr 0)
    {s : Fin T.nS} (hs_nq : E.singQ ≠ some s)
    (hsp_j1 : IsSplitPair T.toGraph (E.q - T.ell - 1 - 1) (E.chainClass 1) (T.singSet s))
    (hsp_s : T.sp s (T.a + 1) = true ∧ T.sp s 0 = false ∧ T.sp s T.a = false ∧ T.sp s T.b = false) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, hj0_ge1, hj0_lt, hchain0, _, _, hπ_j0⟩ :=
    E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let j₀ := E.q - T.ell - 1
  let U := E.chainClass 0 ∪ T.pSet (T.a + 1)
  have hch0_eq : E.chainClass 0 = T.pSet 0 ∪ T.c4 0 := by
    simpa [show E.d - 1 - T.ell = 0 by omega] using hchain0
  have hdisj_0_c4 : Disjoint (T.pSet 0) (T.c4 0) :=
    disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
  have hdisj_ch0_a1 : Disjoint (E.chainClass 0) (T.pSet (T.a + 1)) :=
    disjoint_of_mem_colorPartition hsp_j0.mem_left hsp_j0.mem_right hsp_j0.2.1
  have hU_no_sing : ∀ u : Fin T.nS, (.inr u : LRVertex T) ∉ U := fun u hm ↦ by
    simp only [U, hch0_eq, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr_14c, or_self] at hm
  have hch_j0 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph j₀ := fun k hk ↦ by
    rw [hπ_j0]
    by_cases hkl : k ≤ E.lp
    · exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨k, mem_Iic.2 hkl, rfl⟩
    · obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
      have hk_eq : k = E.lp + 1 := by have := E.ht; omega
      subst hk_eq
      exact mem_union_right _ (by
        simp [StandardEndData.chainClass_eq_ite, StandardEndData.mt_eq_cases,
          show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq])
  have hj0_ge2 : 2 ≤ j₀ := by have := hsp_j1.1; dsimp [j₀] at *; omega
  have hU_ne_univ : U ≠ univ := fun e ↦ hU_no_sing s (e ▸ mem_univ (Sum.inr s : LRVertex T))
  obtain ⟨_, _, hsame_U⟩ : 2 ≤ j₀ ∧ U ≠ univ ∧
      ∀ x ∈ U, ∀ y ∈ U, T.toGraph.degree x = T.toGraph.degree y := by
    rcases isSplitPair_dichotomy hT.isLR hj0_ge1 (by omega) hsp_j0 with
      ⟨_, hu, _⟩ | h
    · exact absurd hu hU_ne_univ
    · exact h
  have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, _, hCr_j1, hπ_j1⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj1_lt (by rw [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega]; exact hsp_j0)
  rw [Nat.add_sub_cancel, show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] at hπ_j1
  have hCr_j1' : splitClass hT.isLR (j₀ - 1) hj1_lt = U := by
    simpa only [Nat.add_sub_cancel] using hCr_j1
  have hU_j1 : U ∈ colorPartition T.toGraph (j₀ - 1) := by rw [hπ_j1]; exact mem_insert_self _ _
  -- Every `s' ≠ s` (`E.singQ ≠ some s'`) has `sp s' = false` on `U`:
  have hsp_other_U : ∀ s' : Fin T.nS, s' ≠ s → E.singQ ≠ some s' →
      T.sp s' 0 = false ∧ T.sp s' T.a = false ∧ T.sp s' T.b = false ∧ T.sp s' (T.a + 1) = false :=
    fun s' hne hnq ↦ by
      have hs'_j1 : T.singSet s' ∈ colorPartition T.toGraph (j₀ - 1) := by
        have hs'_j0 : T.singSet s' ∈ colorPartition T.toGraph j₀ := by
          rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
            mem_image.2 ⟨s', mem_filter.2 ⟨mem_univ s', hnq⟩, rfl⟩
        rw [hπ_j1]
        exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr_14c T s' _
            (by rw [← e]; exact mem_singleton_self _),
          mem_erase.2 ⟨fun e ↦ by
            have hc := congrArg Finset.card e
            have hge := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
            rw [T.card_singSet] at hc; omega, hs'_j0⟩⟩)
      have hbal : IsBalancedWrt T.toGraph U (T.singSet s') := by
        by_contra hnb
        have hu := (isBalancedWrt_or_isUnbalancedWrt
          ⟨(T.pSet_nonempty (m := T.a + 1) (by omega)).choose,
           mem_union_right _ (T.pSet_nonempty (m :=
             T.a + 1) (by omega)).choose_spec⟩ _).resolve_left hnb
        have hiff := ((lem_work_backwards hT.isLR hT.hcard_gt1 hj1_lt).2
          (by dsimp [j₀]; omega) hsp_j1).1 (T.singSet s') hs'_j1
        rw [hCr_j1'] at hiff
        rcases hiff.1 hu with e | e
        · have := congrArg Finset.card e; have := E.card_chainClass_ge_three (m := 1) hK_pos
          rw [T.card_singSet] at *; omega
        · exact hne (T.singSet_inj e)
      obtain ⟨_, d, fd⟩ := isBalancedWrt_iff.1 hbal
      obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
      obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := T.a) (by omega)
      obtain ⟨xb, hxb⟩ := T.pSet_nonempty (m := T.b) (by omega)
      obtain ⟨xa1, hxa1⟩ := T.pSet_nonempty (m := T.a + 1) (by omega)
      have e0 := (fd x0 (mem_union_left _ (hch0_eq ▸ mem_union_left _ hx0))).symm.trans
        ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
          0) (by omega) s').1).2 x0 hx0)
      have ea := (fd xa (mem_union_left _
        (hch0_eq ▸ mem_union_right _ (mem_union_left _ hxa)))).symm.trans
        ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
          T.a) (by omega) s').1).2 xa hxa)
      have eb := (fd xb (mem_union_left _
        (hch0_eq ▸ mem_union_right _ (mem_union_right _ hxb)))).symm.trans
        ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
          T.b) (by omega) s').1).2 xb hxb)
      have ea1 := (fd xa1 (mem_union_right _ hxa1)).symm.trans
        ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s').1).2
          xa1 hxa1)
      have hd0 : d = 0 := by
        by_contra hne0
        have hd1 : d = 1 := by cases b : T.sp s' 0 <;> simp [b] at e0 <;> omega
        have h0t : T.sp s' 0 = true := by cases b : T.sp s' 0 <;> simp [b, hd1] at e0 ⊢
        have hat : T.sp s' T.a = true := by cases b : T.sp s' T.a <;> simp [b, hd1] at ea ⊢
        have hbt : T.sp s' T.b = true := by cases b : T.sp s' T.b <;> simp [b, hd1] at eb ⊢
        have hsub : ({0, T.a, T.b} : Finset ℕ) ⊆ (range T.nP).filter (fun i ↦ T.sp s' i) := by
          intro i hi; simp only [mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl | rfl <;> exact mem_filter.2 ⟨mem_range.2 (by omega),
            by assumption⟩
        have hle := card_le_card hsub
        rw [card_insert_of_notMem (by simp; omega), card_pair (by omega)] at hle
        have hds := T.degree_sing_eq ha2 hab s'; have hm := hmax (.inr s')
        simp only [LRTemplate.singPairCount_eq_card] at hds; omega
      exact ⟨by cases b : T.sp s' 0 <;> simp [b, hd0] at e0 ⊢,
        by cases b : T.sp s' T.a <;> simp [b, hd0] at ea ⊢,
        by cases b : T.sp s' T.b <;> simp [b, hd0] at eb ⊢,
        by cases b : T.sp s' (T.a + 1) <;> simp [b, hd0] at ea1 ⊢⟩
  -- `M_1` (if `t = 1`) has `0` edges to `P_{a+1}`, so `spCount (a + 1) = 1` and `k22Count (a + 1) =
  -- 0`:
  have hPa1_end_zero : ∀ sq : Fin T.nS, E.singQ = some sq →
      T.sp sq (T.a + 1) = false ∧ T.k22 (T.a + 1) (E.c - 1) = false := fun sq hsq ↦ by
    have ht1 : E.t = 1 := (E.ht1_spec sq hsq).1
    have hM1_eq : E.chainClass (E.lp + 1) = T.pSet (E.c - 1) ∪ T.singSet sq := by
      simp [StandardEndData.chainClass_eq_ite, show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq]
    have gz := (E.chainClass_end_non_singleton_zero hmax (j := j₀) (by dsimp [j₀]; omega) ht1
      hch_j0 hsp_j0.mem_right (fun y hy ↦ by
        have hPa1_q1 : T.pSet (T.a + 1) ∈ colorPartition T.toGraph (E.q - 1) := by
          rw [E.partition_q_pred]
          exact mem_union_left _ <| mem_union_right _ <| mem_image.2 ⟨T.a + 1,
            mem_filter.2 ⟨mem_range.2 (by omega), Or.inr (by omega)⟩, rfl⟩
        rw [eq_colorClass_of_mem hPa1_q1 hy, T.card_pSet (by omega)])
      (fun e ↦ by
        have hc := congrArg Finset.card e
        have hge := E.card_chainClass_ge_three (m := E.lp) (by omega)
        rw [T.card_pSet (by omega)] at hc; omega)
      (fun e ↦ by
        have hc := congrArg Finset.card e
        have hge := E.card_chainClass_ge_three (m := E.lp + 1) (by omega)
        rw [T.card_pSet (by omega)] at hc; omega)).2
    rw [hM1_eq] at gz
    obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a + 1) (by omega)
    have h0 := (classDeg_eq_some_iff.1 gz).2 x hx
    rw [degInto_union (T.pSet_disjoint_singSet _ _),
      (classDeg_eq_some_iff.1 (T.classDeg_pSet_k22 ha2 hab (i := T.a + 1) (j := E.c - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega))).2 x hx,
      (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) sq).1).2
        x hx] at h0
    exact ⟨by cases b : T.sp sq (T.a + 1) <;> simp [b] at h0 ⊢,
      by cases b : T.k22 (T.a + 1) (E.c - 1) <;> simp [b] at h0 ⊢⟩
  have hspca1 : T.spCount (T.a + 1) = 1 := by
    have f : univ.filter (fun u : Fin T.nS ↦ T.sp u (T.a + 1)) = {s} :=
      eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp_s.1⟩, fun u hu ↦ by
        have hsp_u := (mem_filter.1 hu).2
        by_contra hne
        by_cases hnq : E.singQ = some u
        · rw [(hPa1_end_zero u hnq).1] at hsp_u; cases hsp_u
        · rw [(hsp_other_U u hne hnq).2.2.2] at hsp_u; cases hsp_u⟩
    simp only [LRTemplate.spCount_eq_card]; rw [f, card_singleton]
  have hkc_a1 : T.k22Count (T.a + 1) = 0 := (T.k22Count_eq_zero_iff (T.a + 1)).2 fun j ↦ by
    by_cases hj : j < T.nP
    · by_cases h0 : j = 0
      · exact h0 ▸ (hT.k22_zero_at_zero hmax (T.a + 1)).2
      · by_cases hab' : j = T.a ∨ j = T.a + 1 ∨ j = T.b
        · rcases hab' with rfl | rfl | rfl <;> exact T.k22_clean _ _ (Or.inl ⟨by omega, by omega⟩)
        · by_cases hc1 : E.t = 1 ∧ j = E.c - 1
          · obtain ⟨ht1, rfl⟩ := hc1; obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
            exact (hPa1_end_zero sq hsq).2
          · have h_in_c6 : ∃ h < E.lp, j = E.d - 1 - h ∨ j = E.c + h ∨ j = T.nP - 1 - h := by
              by_cases h1 : j < E.d
              · exact ⟨E.d - 1 - j, by omega, Or.inl (by omega)⟩
              · by_cases h2 : j < T.a
                · exact ⟨j - E.c, by have := E.ht; omega, Or.inr (Or.inl (by have := E.ht; omega))⟩
                · exact ⟨T.nP - 1 - j, by omega, Or.inr (Or.inr (by omega))⟩
            obtain ⟨h, hh, hcase⟩ := h_in_c6
            obtain ⟨k1, k2, k3⟩ := E.k22_c6_eq_false hmax hh (j := T.a + 1) (by omega)
            rcases hcase with rfl | rfl | rfl
            · exact (T.k22_symm _ _).trans k1
            · exact (T.k22_symm _ _).trans k2
            · exact (T.k22_symm _ _).trans k3
    · simp [LRTemplate.k22_eq_dite, hj]
  have hdeg_Pa1 : ∀ x ∈ T.pSet (T.a + 1), T.toGraph.degree x = 3 + (T.intr 0).toNat := fun x hx ↦ by
    rw [T.degree_of_mem_pSet ha2 hab hb (by omega) hx]
    simp only [LRTemplate.pairDegVal_eq_sum]
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show T.a + 1 + 1 < T.nP by omega, ↓reduceIte,
      show T.a + 1 ≠ T.a by omega, show T.a + 1 ≠ T.b by omega,
      or_self, hi_eq.2.2, hkc_a1, hspca1]; omega
  have hdeg_U : ∀ x ∈ U, T.toGraph.degree x = 3 + (T.intr 0).toNat := fun x hx ↦ by
    obtain ⟨xa1, hxa1⟩ := T.pSet_nonempty (m := T.a + 1) (by omega)
    exact (hsame_U x hx xa1 (mem_union_right _ hxa1)).trans (hdeg_Pa1 xa1 hxa1)
  have gch0_U : classDeg T.toGraph (E.chainClass 0) U = some (2 + (T.intr 0).toNat) := by
    rw [hch0_eq]
    refine classDeg_union_left ?_ ?_
    · have g1 : classDeg T.toGraph (T.pSet 0) (E.chainClass 0) = some (2 + (T.intr 0).toNat) := by
        rw [hch0_eq]
        have g := classDeg_union_right hdisj_0_c4
          (T.classDeg_pSet_self ha2 hab (i := 0) (by omega))
          (T.classDeg_P0_c4_zero ha2 hab hb).1
        convert g using 2; omega
      have g2 : classDeg T.toGraph (T.pSet 0) (T.pSet (T.a + 1)) = some 0 := by
        simpa [(hT.k22_zero_at_zero hmax (T.a + 1)).1] using
          T.classDeg_pSet_k22 ha2 hab (i := 0) (j := T.a + 1)
            (by omega) (by omega) (by omega) (by omega) (by omega)
      simpa only [Nat.add_zero] using classDeg_union_right hdisj_ch0_a1 g1 g2
    · have g1 : classDeg T.toGraph (T.c4 0) (E.chainClass 0) = some (1 + (T.intr 0).toNat) := by
        rw [hch0_eq]
        refine classDeg_union_left ?_ ?_
        · have g := classDeg_union_right hdisj_0_c4
            (T.classDeg_pSet_P0 ha2 hab hb (Or.inl rfl))
            (classDeg_union_right (T.pSet_disjoint (by omega))
              (T.classDeg_pSet_self ha2 hab (i := T.a) (by omega))
              (T.classDeg_pSet_k22 ha2 hab (i := T.a) (j := T.b)
                (by omega) (by omega) (by omega) (by omega) (by omega)))
          rw [hi_eq.1, (hT.k22_zero_at_a hmax T.b).1] at g
          rw [Nat.sub_zero]
          simpa only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] using g
        · have g := classDeg_union_right hdisj_0_c4
            (T.classDeg_pSet_P0 ha2 hab hb (Or.inr rfl))
            (classDeg_union_right (T.pSet_disjoint (by omega))
              (T.classDeg_pSet_k22 ha2 hab (i := T.b) (j := T.a)
                (by omega) (by omega) (by omega) (by omega) (by omega))
              (T.classDeg_pSet_self ha2 hab (i := T.b) (by omega)))
          rw [hi_eq.2.1, (hT.k22_zero_at_a hmax T.b).2] at g
          rw [Nat.add_zero]
          simpa only [Bool.toNat_false, Nat.mul_zero, Nat.zero_add] using g
      have g2 : classDeg T.toGraph (T.c4 0) (T.pSet (T.a + 1)) = some 1 :=
        classDeg_union_left
          (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl rfl))
          (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr (by omega)))
      have g := classDeg_union_right hdisj_ch0_a1 g1 g2
      convert g using 2; omega
  have gPa1_U : classDeg T.toGraph (T.pSet (T.a + 1)) U = some (2 + (T.intr 0).toNat) := by
    have g1 : classDeg T.toGraph (T.pSet (T.a + 1)) (E.chainClass 0) = some 2 := by
      rw [hch0_eq]
      simpa [(hT.k22_zero_at_zero hmax (T.a + 1)).2] using classDeg_union_right hdisj_0_c4
        (T.classDeg_pSet_k22 ha2 hab (i := T.a + 1) (j := 0)
          (by omega) (by omega) (by omega) (by omega) (by omega))
        (classDeg_union_right (T.pSet_disjoint (by omega))
          (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr rfl))
          (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl (by omega))))
    have g := classDeg_union_right hdisj_ch0_a1 g1
      (T.classDeg_pSet_self ha2 hab (i := T.a + 1) (by omega))
    rw [hi_eq.2.2] at g; exact g
  have hU_cl : ∀ x ∈ U, degInto T.toGraph (U ∪ E.chainClass 1 ∪ T.singSet s) x =
      3 + (T.intr 0).toNat := by
    have hdisj_U1 : Disjoint U (E.chainClass 1) :=
      disjoint_of_mem_colorPartition hU_j1 hsp_j1.mem_left (fun e ↦ by
        have := congrArg Finset.card e
        rw [card_union_of_disjoint hdisj_ch0_a1, E.chainClass_card (Nat.zero_le _),
          E.chainClass_card hK_pos, T.card_pSet (by omega)] at this
        split_ifs at this <;> omega)
    have hdisj_U1_s : Disjoint (U ∪ E.chainClass 1) (T.singSet s) :=
      disjoint_union_left.2 ⟨disjoint_singleton_right.2 (hU_no_sing s),
        disjoint_of_mem_colorPartition hsp_j1.mem_left hsp_j1.mem_right hsp_j1.2.1⟩
    intro x hx
    rw [degInto_union hdisj_U1_s, degInto_union hdisj_U1]
    rcases mem_union.1 hx with h0 | ha1
    · rw [(classDeg_eq_some_iff.1 gch0_U).2 x h0,
        (classDeg_eq_some_iff.1 (E.chainClass_consec hmax (m := 0) hK_pos).1).2 x h0, hstep0]
      have hs0 : degInto T.toGraph (T.singSet s) x = 0 := by
        rw [hch0_eq] at h0; rcases mem_union.1 h0 with hp0 | hc4
        · simpa [hsp_s.2.1] using (classDeg_eq_some_iff.1
            (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s).1).2 x hp0
        · rcases mem_union.1 hc4 with hpa | hpb
          · simpa [hsp_s.2.2.1] using (classDeg_eq_some_iff.1
              (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s).1).2 x hpa
          · simpa [hsp_s.2.2.2] using (classDeg_eq_some_iff.1
              (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s).1).2 x hpb
      omega
    · have h2 := (classDeg_eq_some_iff.1 gPa1_U).2 x ha1
      have h1 : degInto T.toGraph (T.singSet s) x = 1 := by
        simpa [hsp_s.1] using (classDeg_eq_some_iff.1
          (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s).1).2 x ha1
      have hle := degInto_le_degree (G := T.toGraph) (U ∪ E.chainClass 1 ∪ T.singSet s) x
      rw [degInto_union hdisj_U1_s, degInto_union hdisj_U1, h2, h1, hdeg_Pa1 x ha1] at hle
      omega
  -- Split on `E.lp = 0` vs `1 ≤ E.lp`!
  by_cases hlp0 : E.lp = 0
  · exact (E.l12_triple_Pa1_d1_sing_lp0 hmax hd1 hb2 hlp0 (by have := E.ht; omega) hstep0
      hs_nq hsp_j0 hsp_j1 hsp_s hsp_other_U).elim
  · -- **`1 ≤ E.lp`**: prove `deg(s) = deg(E.chainClass 1) = 2`!
    have hlp1 : 1 ≤ E.lp := by omega
    have hch1_c6 : E.chainClass 1 = T.c6 E.d E.c (E.lp - 1) := by
      simp [StandardEndData.chainClass_eq_ite, hlp1]
    have hsp_s_only : ∀ i < T.nP, T.sp s i = true → i = T.a + 1 := fun i hi hsi ↦ by
      by_contra hne
      by_cases h0 : i = 0
      · rw [h0, hsp_s.2.1] at hsi; cases hsi
      · by_cases ha' : i = T.a
        · rw [ha', hsp_s.2.2.1] at hsi; cases hsi
        · by_cases hb' : i = T.b
          · rw [hb', hsp_s.2.2.2] at hsi; cases hsi
          · by_cases hc1 : E.t = 1 ∧ i = E.c - 1
            · obtain ⟨ht1, rfl⟩ := hc1; obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
              have hspec := E.ht1_spec sq hsq
              have hM1_q : T.pSet (E.c - 1) ∪ T.singSet sq ∈ colorPartition T.toGraph E.q := by
                rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp)
              have hs_q1 : T.singSet s ∈ colorPartition T.toGraph (E.q - 1) := by
                rw [E.partition_q_pred]
                exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
                  mem_union_left _ <| mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hs_nq⟩, rfl⟩
              have he := eq_of_isBalancedWrt_of_subsets (isBalancedWrt_of_mem_succ
                (show T.pSet (E.c - 1) ∪ T.singSet sq ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
                  rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hs_q1)
                subset_union_left subset_union_right
                (T.classDeg_pSet_singSet ha2 hab (i := E.c - 1) (by omega) s).1
                (T.classDeg_singSet_singSet ha2 hab sq s)
              have hse : T.singEdge sq s = true := by
                cases b : T.singEdge sq s <;> simp [hsi, b] at he ⊢
              have hpc : 2 ≤ T.singPairCount s := by
                have hsub : ({E.c - 1, T.a +
                  1} : Finset ℕ) ⊆ (range T.nP).filter (fun m ↦ T.sp s m) := by
                  intro m hm; rcases mem_insert.1 hm with rfl | hm'
                  · exact mem_filter.2 ⟨mem_range.2 (by omega), hsi⟩
                  · rw [mem_singleton.1 hm']; exact mem_filter.2 ⟨mem_range.2 (by omega), hsp_s.1⟩
                have := card_le_card hsub; rw [card_pair (by omega)] at this; exact this
              have hss : 1 ≤ T.singSingCount s :=
                card_pos.2 ⟨sq, mem_filter.2 ⟨mem_univ _, (T.singEdge_symm s sq).trans hse⟩⟩
              have := T.degree_sing_eq ha2 hab s; have := hmax (.inr s); omega
            · have h_in_c6 : ∃ h < E.lp, i = E.d - 1 - h ∨ i = E.c + h ∨ i = T.nP - 1 - h := by
                by_cases h1 : i < E.d
                · exact ⟨E.d - 1 - i, by omega, Or.inl (by omega)⟩
                · by_cases h2 : i < T.a
                  · have hht := E.ht
                    exact ⟨i - E.c, by omega, Or.inr (Or.inl (by omega))⟩
                  · exact ⟨T.nP - 1 - i, by omega, Or.inr (Or.inr (by omega))⟩
              obtain ⟨h, hh, hcase⟩ := h_in_c6
              obtain ⟨r1, r2, r3⟩ := E.sp_c6_eq_false hmax hh s hs_nq
              rcases hcase with rfl | rfl | rfl
              · rw [r1] at hsi; cases hsi
              · rw [r2] at hsi; cases hsi
              · rw [r3] at hsi; cases hsi
    have hse_sq_s : ∀ sq : Fin T.nS, E.singQ = some sq → T.singEdge sq s = false := fun sq hsq ↦ by
      have hspec := E.ht1_spec sq hsq
      have hM1_q : T.pSet (E.c - 1) ∪ T.singSet sq ∈ colorPartition T.toGraph E.q := by
        rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp)
      have hs_q1 : T.singSet s ∈ colorPartition T.toGraph (E.q - 1) := by
        rw [E.partition_q_pred]
        exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
          mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hs_nq⟩, rfl⟩
      have he := eq_of_isBalancedWrt_of_subsets (isBalancedWrt_of_mem_succ
        (show T.pSet (E.c - 1) ∪ T.singSet sq ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
          rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hs_q1)
        subset_union_left subset_union_right
        (T.classDeg_pSet_singSet ha2 hab (i := E.c - 1) (by omega) s).1
        (T.classDeg_singSet_singSet ha2 hab sq s)
      have hsp_f : T.sp s (E.c - 1) = false := by
        cases b : T.sp s (E.c - 1)
        · rfl
        · exfalso; have := hsp_s_only (E.c - 1) (by omega) b; omega
      cases b : T.singEdge sq s <;> simp [hsp_f, b] at he ⊢
    have hch1s_ne_univ : E.chainClass 1 ∪ T.singSet s ≠ univ := fun e ↦ by
      obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
      rcases mem_union.1 (e ▸ mem_univ x0) with h1 | hs'
      · rw [hch1_c6] at h1; simp only [LRTemplate.c6_eq_union, mem_union] at h1
        rcases h1 with h | h | h
        · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 0 ≠ E.d - 1 - (E.lp - 1))) hx0 h
        · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 0 ≠ E.c + (E.lp - 1))) hx0 h
        · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 0 ≠
          T.nP - 1 - (E.lp - 1))) hx0 h
      · exact not_mem_pSet_inr_14c T s 0 (mem_singleton.1 hs' ▸ hx0)
    obtain ⟨hj0_ge3, _, hsame_1s⟩ : 3 ≤ j₀ ∧ E.chainClass 1 ∪ T.singSet s ≠ univ ∧
        ∀ x ∈ E.chainClass 1 ∪ T.singSet s, ∀ y ∈ E.chainClass 1 ∪ T.singSet s,
          T.toGraph.degree x = T.toGraph.degree y := by
      rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega)
          (by dsimp [j₀]; omega : j₀ - 1 < Fintype.card (LRVertex T)) hsp_j1 with
        ⟨_, hu, _⟩ | ⟨h2, hne, hsame⟩
      · exact absurd hu hch1s_ne_univ
      · exact ⟨by omega, hne, hsame⟩
    have hj2_lt : (j₀ - 2) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
    obtain ⟨_, _, hdisj_1s, hCr_j2, hπ_j2⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
      hj2_lt (by rw [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega]; exact hsp_j1)
    rw [Nat.add_sub_cancel, show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] at hπ_j2
    have hCr_j2' : splitClass hT.isLR (j₀ - 2) hj2_lt = E.chainClass 1 ∪ T.singSet s := by
      simpa only [Nat.add_sub_cancel] using hCr_j2
    have hU_j2 : U ∈ colorPartition T.toGraph (j₀ - 2) := by
      rw [hπ_j2]
      exact mem_insert_of_mem (mem_erase.2
        ⟨fun e ↦ hU_no_sing s (by rw [e]; exact mem_singleton_self _),
        mem_erase.2 ⟨fun e ↦ by
          have := congrArg Finset.card e
          rw [card_union_of_disjoint hdisj_ch0_a1, E.chainClass_card (Nat.zero_le _),
            E.chainClass_card hK_pos, T.card_pSet (by omega)] at this
          split_ifs at this <;> omega, hU_j1⟩⟩)
    have gch1_U : classDeg T.toGraph (E.chainClass 1) U = some 1 := by
      have g1 : classDeg T.toGraph (E.chainClass 1) (E.chainClass 0) = some 1 := by
        simpa [show 0 < E.lp by omega, hstep0] using (E.chainClass_consec hmax (m := 0) hK_pos).2
      have g2 : classDeg T.toGraph (E.chainClass 1) (T.pSet (T.a + 1)) = some 0 :=
        (E.chainClass_other_zero hmax (j := j₀) (by dsimp [j₀]; omega) hch_j0 le_rfl hlp1
          hsp_j0.mem_right
          (fun e ↦ by
            have hc := congrArg Finset.card e
            have hge := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
            rw [T.card_pSet (by omega), show 1 - 1 = 0 by decide] at hc; omega)
          (fun e ↦ by
            have hc := congrArg Finset.card e
            have hge := E.card_chainClass_ge_three (m := 1) hK_pos
            rw [T.card_pSet (by omega)] at hc; omega)
          (fun hlt e ↦ by
            have hc := congrArg Finset.card e
            have hge := E.card_chainClass_ge_three (m := 2) hlt
            rw [T.card_pSet (by omega), show 1 + 1 = 2 by decide] at hc; omega)).1
      exact classDeg_union_right hdisj_ch0_a1 g1 g2
    have gs_U : classDeg T.toGraph (T.singSet s) U = some 2 := by
      have g1 : classDeg T.toGraph (T.singSet s) (E.chainClass 0) = some 0 := by
        have gc4 : classDeg T.toGraph (T.singSet s) (T.c4 0) = some 0 := by
          rw [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
          have ga : classDeg T.toGraph (T.singSet s) (T.pSet T.a) = some 0 := by
            simpa [hsp_s.2.2.1] using (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s).2
          have gb : classDeg T.toGraph (T.singSet s) (T.pSet T.b) = some 0 := by
            simpa [hsp_s.2.2.2] using (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s).2
          exact classDeg_union_right (T.pSet_disjoint (by omega : T.a ≠ T.b)) ga gb
        have g0 : classDeg T.toGraph (T.singSet s) (T.pSet 0) = some 0 := by
          simpa [hsp_s.2.1] using (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s).2
        rw [hch0_eq]; exact classDeg_union_right hdisj_0_c4 g0 gc4
      have g2 : classDeg T.toGraph (T.singSet s) (T.pSet (T.a + 1)) = some 2 := by
        simpa [hsp_s.1] using (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s).2
      exact classDeg_union_right hdisj_ch0_a1 g1 g2
    have hu_U2 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt) U := by
      rw [hCr_j2']
      exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gch1_U gs_U (by decide)
    -- Prove `∀ s', T.singEdge s s' = false` (else `{s'}` and `U` BOTH have `s > chainClass 1`!):
    have hse_s0 : ∀ s' : Fin T.nS, T.singEdge s s' = false := fun s' ↦ by
      cases b : T.singEdge s s'
      · rfl
      · exfalso
        have hs'_ne_s : s' ≠ s := fun e ↦ by rw [e, T.singEdge_irrefl] at b; cases b
        have hs'_nq : E.singQ ≠ some s' := fun e ↦ by
          rw [T.singEdge_symm s s', hse_sq_s s' e] at b; cases b
        have hs'_j2 : T.singSet s' ∈ colorPartition T.toGraph (j₀ - 2) := by
          have hs'0 : T.singSet s' ∈ colorPartition T.toGraph j₀ := by
            rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
              mem_image.2 ⟨s', mem_filter.2 ⟨mem_univ s', hs'_nq⟩, rfl⟩
          have hs'1 : T.singSet s' ∈ colorPartition T.toGraph (j₀ - 1) := by
            rw [hπ_j1]
            exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr_14c T s' _
                (by rw [← e]; exact mem_singleton_self _),
              mem_erase.2 ⟨fun e ↦ by
                have hc := congrArg Finset.card e
                have hge := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
                rw [T.card_singSet] at hc; omega, hs'0⟩⟩)
          rw [hπ_j2]
          exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hs'_ne_s (T.singSet_inj e),
            mem_erase.2 ⟨fun e ↦ by
              have hc := congrArg Finset.card e
              have hge := E.card_chainClass_ge_three (m := 1) hK_pos
              rw [T.card_singSet] at hc; omega, hs'1⟩⟩)
        have gch1_s' : classDeg T.toGraph (E.chainClass 1) (T.singSet s') = some 0 := by
          rw [hch1_c6]; simp only [LRTemplate.c6_eq_union]
          obtain ⟨r1, r2, r3⟩ := E.sp_c6_eq_false hmax (by omega : E.lp - 1 < E.lp) s' hs'_nq
          exact classDeg_union_left
            (by simpa [r1] using
              (T.classDeg_pSet_singSet ha2 hab (i := E.d - 1 - (E.lp - 1)) (by omega) s').1)
            (classDeg_union_left
              (by simpa [r2] using
                (T.classDeg_pSet_singSet ha2 hab (i := E.c + (E.lp - 1)) (by omega) s').1)
              (by simpa [r3] using
                (T.classDeg_pSet_singSet ha2 hab (i := T.nP - 1 - (E.lp - 1)) (by omega) s').1))
        have gs_s' : classDeg T.toGraph (T.singSet s) (T.singSet s') = some 1 := by
          simpa [b] using T.classDeg_singSet_singSet ha2 hab s s'
        have hu_s' : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt)
            (T.singSet s') := by
          rw [hCr_j2']
          exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gch1_s' gs_s'
            (by decide)
        obtain ⟨hsp_j2, _, _⟩ := isSplitPair_of_two_unbalanced hT.isLR (by dsimp [j₀]; omega) hj2_lt
          hU_j2 hs'_j2 (fun e ↦ hU_no_sing s' (by rw [e]; exact mem_singleton_self _)) hu_U2 hu_s'
        have heq := (equal_opposite_deg_diff hT.isLR (by dsimp [j₀]; omega) hj2_lt hsp_j2
          (by simpa [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] using hsp_j1)
          gch1_U gch1_s' gs_U gs_s').1
        omega
    have hdeg_s2 : T.toGraph.degree (.inr s) = 2 := by
      have hspc1 : T.singPairCount s = 1 := by
        have f : (range T.nP).filter (fun i ↦ T.sp s i) = {T.a + 1} :=
          eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_range.2 (by omega), hsp_s.1⟩,
            fun i hi ↦ hsp_s_only i (mem_range.1 (mem_filter.1 hi).1) (mem_filter.1 hi).2⟩
        simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
      have hss0 : T.singSingCount s = 0 := by
        simp only [LRTemplate.singSingCount_eq_card]; rw [card_eq_zero, filter_eq_empty_iff]
        intro u _; simp [hse_s0 u]
      have := T.degree_sing_eq ha2 hab s; omega
    have hdeg_ch1_2 : ∀ y ∈ E.chainClass 1, T.toGraph.degree y = 2 := fun y hy ↦
      (hsame_1s y (mem_union_left _ hy) (.inr s)
        (mem_union_right _ (mem_singleton_self _))).trans hdeg_s2
    -- NOW SPLIT ON `cases hi0 : T.intr 0` (`false` → `oddLR23_5`, `true` → `sporadicDeg24 10, 13,
    -- 11`)!
    cases hi0 : T.intr 0
    · -- **`T.intr 0 = false`** (`deg(U) = 3`): apply `E.terminal_of_two_chain_deg3` at `j = j₀`!
      have hPa1_deg3 : ∀ x ∈ T.pSet (T.a + 1), T.toGraph.degree x = 3 := fun x hx ↦ by
        rw [hdeg_Pa1 x hx, hi0]; rfl
      have hs_j0 : T.singSet s ∈ colorPartition T.toGraph j₀ := by
        rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
          mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hs_nq⟩, rfl⟩
      have hs_cl_Pa1 : degInto T.toGraph (T.pSet (T.a + 1)) (.inr s) =
        T.toGraph.degree (.inr s) := by
        rw [(classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
          T.a + 1) (by omega) s).2).2
          (.inr s) (mem_singleton_self _), hsp_s.1, hdeg_s2]; rfl
      have hs_zero : ∀ C ∈ colorPartition T.toGraph j₀,
          C ≠ T.pSet (T.a + 1) → C ≠ T.singSet s →
          classDeg T.toGraph (T.singSet s) C = some 0 := fun C hC hnA _ ↦ by
        rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left]; congr 1
        exact (adj_mem_and_degInto_zero_of_degInto_eq_degree hs_cl_Pa1).2 C
          (disjoint_of_mem_colorPartition hsp_j0.mem_right hC hnA.symm)
      have hPa1_cl : ∀ x ∈ T.pSet (T.a + 1),
          degInto T.toGraph (E.chainClass 0 ∪ T.singSet s) x = 3 := fun x hx ↦ by
        have hdisj : Disjoint (E.chainClass 0) (T.singSet s) :=
          disjoint_of_mem_colorPartition hsp_j0.mem_left hs_j0 (fun e ↦ by
            have hc := congrArg Finset.card e
            have hge := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
            rw [T.card_singSet] at hc; omega)
        rw [degInto_union hdisj]
        have g1 : classDeg T.toGraph (T.pSet (T.a + 1)) (E.chainClass 0) = some 2 := by
          rw [hch0_eq]
          have gc4 : classDeg T.toGraph (T.pSet (T.a + 1)) (T.c4 0) = some 2 := by
            rw [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
            exact classDeg_union_right (T.pSet_disjoint (by omega))
              (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr rfl))
              (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl (by omega)))
          have g0 : classDeg T.toGraph (T.pSet (T.a + 1)) (T.pSet 0) = some 0 := by
            simpa [(hT.k22_zero_at_zero hmax (T.a + 1)).2] using
              T.classDeg_pSet_k22 ha2 hab (i := T.a + 1) (j := 0)
                (by omega) (by omega) (by omega) (by omega) (by omega)
          simpa only [Nat.zero_add] using classDeg_union_right hdisj_0_c4 g0 gc4
        rw [(classDeg_eq_some_iff.1 g1).2 x hx,
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s).1).2
            x hx, hsp_s.1]; rfl
      have hPa1_zero : ∀ C ∈ colorPartition T.toGraph j₀,
          C ≠ T.pSet (T.a + 1) → C ≠ T.singSet s → C ≠ E.chainClass 0 →
          classDeg T.toGraph (T.pSet (T.a + 1)) C = some 0 := fun C hC _ hnM hnB ↦
        classDeg_eq_some_iff.2 ⟨T.pSet_nonempty (by omega), fun x hx ↦
          (adj_mem_and_degInto_zero_of_degInto_eq_degree
            ((hPa1_cl x hx).trans (hPa1_deg3 x hx).symm)).2 C
            (disjoint_union_left.2 ⟨disjoint_of_mem_colorPartition hsp_j0.mem_left hC hnB.symm,
              disjoint_of_mem_colorPartition hs_j0 hC hnM.symm⟩)⟩
      have hB0_zero : ∀ C ∈ colorPartition T.toGraph j₀,
          C ≠ T.pSet (T.a + 1) → C ≠ E.chainClass 0 → C ≠ E.chainClass 1 →
          classDeg T.toGraph (E.chainClass 0) C = some 0 := fun C hC hnA hn0 hn1 ↦
        classDeg_eq_some_iff.2 ⟨E.chainClass_nonempty (Nat.zero_le _), fun x hx ↦ by
          have hd3 : T.toGraph.degree x = 3 := by rw [hdeg_U x (mem_union_left _ hx), hi0]; rfl
          have hcl : degInto T.toGraph (U ∪ E.chainClass 1) x = 3 := by
            have hdisj_U1 : Disjoint U (E.chainClass 1) :=
              disjoint_of_mem_colorPartition hU_j1 hsp_j1.mem_left (fun e ↦ by
                have := congrArg Finset.card e
                rw [card_union_of_disjoint hdisj_ch0_a1, E.chainClass_card (Nat.zero_le _),
                  E.chainClass_card hK_pos, T.card_pSet (by omega)] at this
                split_ifs at this <;> omega)
            rw [degInto_union hdisj_U1, (classDeg_eq_some_iff.1 gch0_U).2 x hx, hi0,
              (classDeg_eq_some_iff.1 (E.chainClass_consec hmax (m := 0) hK_pos).1).2 x hx,
              hstep0]; rfl
          exact (adj_mem_and_degInto_zero_of_degInto_eq_degree (hcl.trans hd3.symm)).2 C
            (disjoint_union_left.2 ⟨disjoint_union_left.2
              ⟨disjoint_of_mem_colorPartition hsp_j0.mem_left hC hn0.symm,
               disjoint_of_mem_colorPartition hsp_j0.mem_right hC hnA.symm⟩,
              disjoint_of_mem_colorPartition (hch_j0 1 hK_pos) hC hn1.symm⟩)⟩
      have hpairs : ∀ i < T.nP, T.pSet i ⊆
          E.twoD (T.singSet s) (E.lp + E.t - 1) ∪ E.twoE (T.pSet (T.a + 1)) (E.lp + E.t - 1) :=
        fun i hi x hx ↦ by
          simp only [StandardEndData.twoD_eq_union, StandardEndData.twoE_eq_union]
          by_cases h0 : i = 0
          · subst h0
            exact mem_union_right _ (mem_union_left _ (mem_union_right _
              (hch0_eq ▸ mem_union_left _ hx)))
          · by_cases hab' : i = T.a ∨ i = T.b
            · rcases hab' with rfl | rfl
              · exact mem_union_right _ (mem_union_left _ (mem_union_right _
                  (hch0_eq ▸ mem_union_right _ (by
                    rw [LRTemplate.c4_eq_union, Nat.sub_zero,
                      Nat.add_zero]; exact mem_union_left _ hx))))
              · exact mem_union_right _ (mem_union_left _ (mem_union_right _
                  (hch0_eq ▸ mem_union_right _ (by
                    rw [LRTemplate.c4_eq_union, Nat.sub_zero,
                      Nat.add_zero]; exact mem_union_right _ hx))))
            · by_cases ha1' : i = T.a + 1
              · subst ha1'; exact mem_union_right _ (mem_union_left _ (mem_union_left _ hx))
              · have h_in_ch : ∃ k, 1 ≤ k ∧ k ≤ E.lp + E.t ∧ x ∈ E.chainClass k := by
                  by_cases hc1 : E.t = 1 ∧ i = E.c - 1
                  · obtain ⟨ht1, rfl⟩ := hc1; obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
                    refine ⟨E.lp + 1, by omega, by omega, ?_⟩
                    rw [show E.chainClass (E.lp + 1) = T.pSet (E.c - 1) ∪ T.singSet sq by
                      simp [StandardEndData.chainClass_eq_ite, show ¬ (E.lp + 1 ≤
                        E.lp) by omega, hsq]]
                    exact mem_union_left _ hx
                  · have h_in_c6 : ∃ h < E.lp, x ∈ T.c6 E.d E.c h := by
                      have hht := E.ht
                      by_cases h1 : i < E.d
                      · refine ⟨E.d - 1 - i, by omega, mem_union_left _ ?_⟩
                        rwa [show E.d - 1 - (E.d - 1 - i) = i by omega]
                      · by_cases h2 : i < T.a
                        · refine ⟨i - E.c, by omega, mem_union_right _ (mem_union_left _ ?_)⟩
                          rwa [show E.c + (i - E.c) = i by omega]
                        · refine ⟨T.nP - 1 - i, by omega, mem_union_right _ (mem_union_right _ ?_)⟩
                          rwa [show T.nP - 1 - (T.nP - 1 - i) = i by omega]
                    obtain ⟨h, hh, hx6⟩ := h_in_c6
                    refine ⟨E.lp - h, by omega, by omega, ?_⟩
                    simpa [StandardEndData.chainClass_eq_ite, show E.lp - h ≤ E.lp by omega,
                      show E.lp - (E.lp - h) = h by omega] using hx6
                obtain ⟨k, hk1, hk2, hxk⟩ := h_in_ch
                by_cases hmod : (k - 1) % 3 = 0
                · exact mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨k - 1,
                    mem_filter.2 ⟨mem_Iic.2 (by omega), hmod⟩,
                    by rwa [show k - 1 + 1 = k by omega]⟩))
                · exact mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨k - 1,
                    mem_filter.2 ⟨mem_Iic.2 (by omega), hmod⟩,
                    by rwa [show k - 1 + 1 = k by omega]⟩))
      obtain ⟨ht0, _, hmod1, huniv, _, _, hic1, hic, hin, hkc_c1, hkc_c, hkc_n, hmid⟩ :=
        E.terminal_of_two_chain_deg3 hmax (j := j₀) (by dsimp [j₀]; omega) (by dsimp [j₀]; omega)
          hK_pos hsp_j0.mem_right hs_j0
          (fun e ↦ not_mem_pSet_inr_14c T s (T.a + 1) (by rw [e]; exact mem_singleton_self _))
          hch_j0
          (fun k hk e ↦ by
            have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three hk
            rw [T.card_pSet (by omega)] at hc; omega)
          (fun k hk e ↦ by
            have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three hk
            rw [T.card_singSet] at hc; omega)
          hsp_j0.symm
          (by simpa [hsp_s.1] using (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s).1)
          (by simpa [hsp_s.1] using (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s).2)
          hPa1_zero hs_zero hB0_zero (by rw [T.card_singSet]; decide) (fun _ ↦ T.card_singSet s)
          hPa1_deg3 (fun u hu ↦ not_mem_pSet_inr_14c T u (T.a + 1) hu) hpairs
      -- Build isomorphism to `oddLR23_5 k` (`E.lp = 3 * k + 1`)!
      let k := E.lp / 3
      have hlp_k : E.lp = 3 * k + 1 := by dsimp [k]; omega
      have hN : T.nP = 9 * k + 7 := by omega
      have ha_k : T.a = 6 * k + 3 := by omega
      have hb_k : T.b = 6 * k + 5 := by omega
      have hnS1 : T.nS = 1 := by
        have hpos := Fin.pos s
        by_contra hne1
        obtain ⟨s', hs'_ne⟩ : ∃ s' : Fin T.nS, s' ≠ s := by
          by_cases h0 : s.1 = 0
          · exact ⟨⟨1, by omega⟩, fun e ↦ by have := congrArg Fin.val e; simp [h0] at this⟩
          · exact ⟨⟨0, by omega⟩, fun e ↦ h0 (congrArg Fin.val e).symm⟩
        have hno_c6 : ∀ m ≤ E.lp, (.inr s' : LRVertex T) ∉ E.chainClass m := fun m hm hx ↦ by
          by_cases hm0 : m = 0
          · rw [hm0, hch0_eq] at hx
            simp only [LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr_14c, or_self] at hx
          · simp only [StandardEndData.chainClass_eq_ite, hm, ↓reduceIte, LRTemplate.c6_eq_union,
            mem_union,
              not_mem_pSet_inr_14c, or_self] at hx
        have hm := huniv ▸ mem_univ (.inr s' : LRVertex T)
        simp only [StandardEndData.twoD_eq_union, StandardEndData.twoE_eq_union] at hm
        rcases mem_union.1 hm with hD | hE
        · rcases mem_union.1 hD with hM | hC
          · exact hs'_ne (Sum.inr.inj (mem_singleton.1 hM))
          · obtain ⟨m, hm', hsm⟩ := mem_biUnion.1 hC
            exact hno_c6 (m + 1) (by rw [mem_filter, mem_Iic] at hm'; omega) hsm
        · rcases mem_union.1 hE with hAE | hC
          · rcases mem_union.1 hAE with hA | h0
            · exact not_mem_pSet_inr_14c T s' _ hA
            · exact hno_c6 0 (Nat.zero_le _) h0
          · obtain ⟨m, hm', hsm⟩ := mem_biUnion.1 hC
            exact hno_c6 (m + 1) (by rw [mem_filter, mem_Iic] at hm'; omega) hsm
      have hkc_all : ∀ i < 9 * k + 7, T.k22Count i = 0 := fun i hi ↦ by
        by_cases h0 : i = 0
        · exact h0 ▸ (T.k22Count_eq_zero_iff 0).2 fun j ↦ (hT.k22_zero_at_zero hmax j).1
        · by_cases ha' : i = T.a
          · exact ha' ▸ (T.k22Count_eq_zero_iff T.a).2 fun j ↦ (hT.k22_zero_at_a hmax j).1
          · by_cases ha1' : i = T.a + 1
            · exact ha1' ▸ hkc_a1
            · by_cases hb' : i = T.b
              · exact hb' ▸ (T.k22Count_eq_zero_iff T.b).2 fun j ↦
                  (hT.k22_zero_at_b_of_ell_pos hmax (by omega) j).1
              · by_cases hbot : i = E.c - 1 ∨ i = E.c ∨ i = T.nP - 1
                · rcases hbot with rfl | rfl | rfl; exacts [hkc_c1, hkc_c, hkc_n]
                · by_cases h1 : i < E.d - 1
                  · simpa [show E.d - 1 - (E.d - 1 - i) = i by omega] using
                      (hmid (E.d - 1 - i) (by omega) (by omega)).2.2.2.1
                  · by_cases h2 : i < T.a
                    · simpa [show E.c + (i - E.c) = i by omega] using
                        (hmid (i - E.c) (by omega) (by omega)).2.2.2.2.1
                    · simpa [show T.nP - 1 - (T.nP - 1 - i) = i by omega] using
                        (hmid (T.nP - 1 - i) (by omega) (by omega)).2.2.2.2.2.1
      refine IsClassifiedMax4.of_odd23 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k,
        rfl⟩)))))) ?_
      refine T.iso_oddString_of_spec (oddLR23_5_wordSpec k) hN hnS1 ha_k hb_k (fun i hi ↦ ?_)
        (fun i hi j _ ↦ (T.k22Count_eq_zero_iff i).1 (hkc_all i hi) j) (fun u i hi ↦ ?_)
      · simp only [oddLR23_5_sym_eq_ite]
        by_cases h0 : i = 0
        · subst h0; simp [hi0, LRSymbol.internalAt_eq_cases]
        · simp only [h0, ↓reduceIte]
          by_cases hX : i = 6 * k + 3 ∨ i = 6 * k + 5
          · simp only [hX, ↓reduceIte, LRSymbol.internalAt_eq_cases]
            rw [decide_eq_false (by omega)]
            rcases hX with rfl | rfl
            · exact ha_k ▸ (hi_eq.1.trans hi0)
            · exact hb_k ▸ (hi_eq.2.1.trans hi0)
          · simp only [hX, ↓reduceIte]
            by_cases ha1' : i = 6 * k + 4
            · simp only [ha1', ↓reduceIte, LRSymbol.internalAt_eq_cases]
              rw [decide_eq_false (by omega), show 6 * k + 4 = T.a + 1 by omega]
              exact hi_eq.2.2.trans hi0
            · simp only [ha1', ↓reduceIte]
              by_cases hc1 : i = 3 * k + 1
              · have hcond : (1 ≤ i ∧ i ≤ 3 * k + 1 ∧ (3 * k + 1 - i) % 3 = 0) ∨
                    (3 * k + 2 ≤ i ∧ i ≤ 6 * k + 2 ∧ (i - (3 * k + 2)) % 3 = 0) ∨
                    (6 * k + 6 ≤ i ∧ (9 * k + 6 - i) % 3 = 0) :=
                  Or.inl ⟨by omega, by omega, by omega⟩
                simp only [hcond, ↓reduceIte, LRSymbol.internalAt_eq_cases]
                rw [decide_eq_false (by omega), hc1, show 3 * k + 1 = E.c - 1 by omega]
                exact hic1
              · by_cases hc0 : i = 3 * k + 2
                · have hcond : (1 ≤ i ∧ i ≤ 3 * k + 1 ∧ (3 * k + 1 - i) % 3 = 0) ∨
                      (3 * k + 2 ≤ i ∧ i ≤ 6 * k + 2 ∧ (i - (3 * k + 2)) % 3 = 0) ∨
                      (6 * k + 6 ≤ i ∧ (9 * k + 6 - i) % 3 = 0) :=
                    Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
                  simp only [hcond, ↓reduceIte, LRSymbol.internalAt_eq_cases]
                  rw [decide_eq_false (by omega), hc0, show 3 * k + 2 = E.c by omega]
                  exact hic
                · by_cases hn' : i = 9 * k + 6
                  · have hcond : (1 ≤ i ∧ i ≤ 3 * k + 1 ∧ (3 * k + 1 - i) % 3 = 0) ∨
                        (3 * k + 2 ≤ i ∧ i ≤ 6 * k + 2 ∧ (i - (3 * k + 2)) % 3 = 0) ∨
                        (6 * k + 6 ≤ i ∧ (9 * k + 6 - i) % 3 = 0) :=
                      Or.inr (Or.inr ⟨by omega, by omega⟩)
                    simp only [hcond, ↓reduceIte, LRSymbol.internalAt_eq_cases]
                    rw [decide_eq_true (by omega), hn', show 9 * k + 6 = T.nP - 1 by omega]
                    exact hin
                  · by_cases h1 : i < 3 * k + 1
                    · have hm := (hmid (3 * k + 1 - i) (by omega) (by omega)).1
                      rw [show E.d - 1 - (3 * k + 1 - i) = i by omega] at hm; rw [hm]
                      have hcond : ((1 ≤ i ∧ i ≤ 3 * k + 1 ∧ (3 * k + 1 - i) % 3 = 0) ∨
                          (3 * k + 2 ≤ i ∧ i ≤ 6 * k + 2 ∧ (i - (3 * k + 2)) % 3 = 0) ∨
                          (6 * k + 6 ≤ i ∧ (9 * k + 6 - i) % 3 = 0)) ↔
                          (E.lp - (3 * k + 1 - i)) % 3 = 1 := by omega
                      by_cases hc : (E.lp - (3 * k + 1 - i)) % 3 = 1
                      · simp only [hcond.2 hc, ↓reduceIte, LRSymbol.internalAt_eq_cases]
                        rw [decide_eq_false (not_not.2 hc), decide_eq_false (by omega)]
                      · have hnc : ¬ ((1 ≤ i ∧ i ≤ 3 * k + 1 ∧ (3 * k + 1 - i) % 3 = 0) ∨
                            (3 * k + 2 ≤ i ∧ i ≤ 6 * k + 2 ∧ (i - (3 * k + 2)) % 3 = 0) ∨
                            (6 * k + 6 ≤ i ∧ (9 * k + 6 - i) % 3 = 0)) := fun h ↦ hc (hcond.1 h)
                        simp only [hnc, ↓reduceIte, LRSymbol.internalAt_eq_cases]
                        exact decide_eq_true hc
                    · by_cases h2 : i < 6 * k + 3
                      · have hm := (hmid (i - (3 * k + 2)) (by omega) (by omega)).2.1
                        rw [show E.c + (i - (3 * k + 2)) = i by omega] at hm; rw [hm]
                        have hcond : ((1 ≤ i ∧ i ≤ 3 * k + 1 ∧ (3 * k + 1 - i) % 3 = 0) ∨
                            (3 * k + 2 ≤ i ∧ i ≤ 6 * k + 2 ∧ (i - (3 * k + 2)) % 3 = 0) ∨
                            (6 * k + 6 ≤ i ∧ (9 * k + 6 - i) % 3 = 0)) ↔
                            (E.lp - (i - (3 * k + 2))) % 3 = 1 := by omega
                        by_cases hc : (E.lp - (i - (3 * k + 2))) % 3 = 1
                        · simp only [hcond.2 hc, ↓reduceIte, LRSymbol.internalAt_eq_cases]
                          rw [decide_eq_false (not_not.2 hc), decide_eq_false (by omega)]
                        · have hnc : ¬ ((1 ≤ i ∧ i ≤ 3 * k + 1 ∧ (3 * k + 1 - i) % 3 = 0) ∨
                              (3 * k + 2 ≤ i ∧ i ≤ 6 * k + 2 ∧ (i - (3 * k + 2)) % 3 = 0) ∨
                              (6 * k + 6 ≤ i ∧ (9 * k + 6 - i) % 3 = 0)) := fun h ↦ hc (hcond.1 h)
                          simp only [hnc, ↓reduceIte, LRSymbol.internalAt_eq_cases]
                          exact decide_eq_true hc
                      · have hm := (hmid (9 * k + 6 - i) (by omega) (by omega)).2.2.1
                        rw [show T.nP - 1 - (9 * k + 6 - i) = i by omega] at hm; rw [hm]
                        have hcond : ((1 ≤ i ∧ i ≤ 3 * k + 1 ∧ (3 * k + 1 - i) % 3 = 0) ∨
                            (3 * k + 2 ≤ i ∧ i ≤ 6 * k + 2 ∧ (i - (3 * k + 2)) % 3 = 0) ∨
                            (6 * k + 6 ≤ i ∧ (9 * k + 6 - i) % 3 = 0)) ↔
                            (E.lp - (9 * k + 6 - i)) % 3 = 1 := by omega
                        by_cases hc : (E.lp - (9 * k + 6 - i)) % 3 = 1
                        · simp only [hcond.2 hc, ↓reduceIte, LRSymbol.internalAt_eq_cases]
                          rw [decide_eq_false (not_not.2 hc), decide_eq_false (by omega)]
                        · have hnc : ¬ ((1 ≤ i ∧ i ≤ 3 * k + 1 ∧ (3 * k + 1 - i) % 3 = 0) ∨
                              (3 * k + 2 ≤ i ∧ i ≤ 6 * k + 2 ∧ (i - (3 * k + 2)) % 3 = 0) ∨
                              (6 * k + 6 ≤ i ∧ (9 * k + 6 - i) % 3 = 0)) := fun h ↦ hc (hcond.1 h)
                          simp only [hnc, ↓reduceIte, LRSymbol.internalAt_eq_cases]
                          exact decide_eq_true hc
      · have hu : u = s := Fin.ext (by have := u.2; have := s.2; omega)
        rw [hu]
        by_cases h4 : i = 6 * k + 4
        · rw [h4, show T.sp s (6 * k + 4) = true by
            rw [show 6 * k + 4 = T.a + 1 by omega]; exact hsp_s.1]
          simp
        · cases b : T.sp s i
          · simp [h4]
          · exfalso; exact h4 ((hsp_s_only i (by omega) b).trans (by omega))
    -- **`T.intr 0 = true`** (`deg(U) = 4`, `deg(E.chainClass 1) = deg(s) = 2`, `1 ≤ E.lp`):
    · exact E.l12_triple_Pa1_d1_sing_intr0_true hmax hd1 hb2 hsp_j0 hK_pos hlp1 hstep0 hi_eq hi0
        hs_nq hsp_j1 hsp_s hsp_other_U hsp_s_only hse_sq_s hkc_a1 hdeg_U hU_cl hdeg_s2 hdeg_ch1_2
        gch1_U gs_U

end DGT14C

end Papers.arxiv_2510_20802
