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

public import Papers.arxiv_2510_20802.MaxDegreeFourBase

/-!
# Classification of the Exceptional `c = 0` Branch (`ExceptionalEndData`) under `max deg ≤ 4`

This module proves `classify_exceptional_max4`, showing that under `max deg(G) ≤ 4`, the `c = 0`
(`b = a + 2`, `n_P = 2a + 3`) branch of Lemma 4.9 yields exclusively the six sporadic graphs
`sporadicDeg34 11..14` and `sporadicDeg24 14, 15` (`a ∈ {2, 3}`, `n_S ∈ {0, 1}`), under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

private lemma exceptional_a3_no_extra_sing {T : LRTemplate} (hT : ValidLRTemplate T)
    (ha_eq3 : T.a = 3) (hb_eq : T.b = T.a + 2)
    (hnP_eq : T.nP = 2 * T.a + 3)
    (hnot_all4 : ¬ (∀ i < T.nP, T.pairDegVal i = 4))
    (hdeg_M : ∀ x ∈ T.c4 0 ∪ T.pSet (T.a + 1), T.toGraph.degree x = 4)
    (hdeg_W4 : ∀ x ∈ T.c4 1 ∪ T.c4 T.a, T.toGraph.degree x = 4)
    (gW_c42 : classDeg T.toGraph (T.c4 1 ∪ T.c4 T.a) (T.c4 2) = some 1)
    {X₀ : Finset (LRVertex T)} (hM_sub : T.c4 0 ∪ T.pSet (T.a + 1) ⊆ X₀)
    (hX₀_ne : X₀.Nonempty) (hdisj_X₀W : Disjoint X₀ (T.c4 1 ∪ T.c4 T.a))
    (hdeg_X₀ : ∀ x ∈ X₀, T.toGraph.degree x = 4)
    (gX₀_c42 : classDeg T.toGraph X₀ (T.c4 2) = some 0)
    {j : ℕ} (hj2 : 2 ≤ j) (hj_lt : j + 1 < Fintype.card (LRVertex T))
    (hCr : splitClass hT.isLR j hj_lt = X₀ ∪ (T.c4 1 ∪ T.c4 T.a))
    (hm_U : X₀ ∪ (T.c4 1 ∪ T.c4 T.a) ∈ colorPartition T.toGraph j)
    (hm_c42 : T.c4 2 ∈ colorPartition T.toGraph j)
    (hzero_other : ∀ C ∈ colorPartition T.toGraph j,
      C ≠ X₀ ∪ (T.c4 1 ∪ T.c4 T.a) → C ≠ T.c4 2 →
      classDeg T.toGraph X₀ C = some 0 ∧ classDeg T.toGraph (T.c4 1 ∪ T.c4 T.a) C = some 0) :
    False := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  let W := T.c4 1 ∪ T.c4 T.a
  let U := X₀ ∪ W
  have hc41_eq : T.c4 1 = T.pSet 2 ∪ T.pSet 6 := by simp [LRTemplate.c4_eq_union, ha_eq3, hb_eq]
  have hc42_eq : T.c4 2 = T.pSet 1 ∪ T.pSet 7 := by simp [LRTemplate.c4_eq_union, ha_eq3, hb_eq]
  have hc43_eq : T.c4 T.a = T.pSet 0 ∪ T.pSet 8 := by
    simp [LRTemplate.c4_eq_union, ha_eq3, hb_eq]
  have hcard_c42 : (T.c4 2).card = 4 := by
    rw [hc42_eq, card_union_of_disjoint (T.pSet_disjoint (by omega)),
      T.card_pSet (by omega), T.card_pSet (by omega)]
  have hcard_W : W.card = 8 := by
    dsimp [W]; rw [hc41_eq, hc43_eq]
    rw [card_union_of_disjoint (disjoint_union_left.2
        ⟨disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩,
         disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩),
      card_union_of_disjoint (T.pSet_disjoint (by omega)),
      card_union_of_disjoint (T.pSet_disjoint (by omega)),
      T.card_pSet (by omega), T.card_pSet (by omega),
      T.card_pSet (by omega), T.card_pSet (by omega)]
  have hne_U2 : U ≠ T.c4 2 := fun e ↦ by
    have hc := congrArg Finset.card e
    rw [card_union_of_disjoint hdisj_X₀W, hcard_W, hcard_c42] at hc; omega
  have hsub_U : X₀ ⊆ splitClass hT.isLR j hj_lt ∧ W ⊆ splitClass hT.isLR j hj_lt := by
    rw [hCr]; exact ⟨subset_union_left, subset_union_right⟩
  have hu_Uc42 := isUnbalancedWrt_of_subsets hsub_U.1 hsub_U.2 gX₀_c42 gW_c42 (by decide)
  let S2 : Finset (Finset (LRVertex T)) := {U, T.c4 2}
  have hS2 : S2 ⊆ colorPartition T.toGraph j := by
    intro C hC; simp only [S2, mem_insert, mem_singleton] at hC
    rcases hC with rfl | rfl; exacts [hm_U, hm_c42]
  have gX₀_U : classDeg T.toGraph X₀ U = some 4 := by
    refine classDeg_eq_some_iff.2 ⟨hX₀_ne, fun x hx ↦ ?_⟩
    have hd_x := hdeg_X₀ x hx
    rw [degree_eq_sum_of_colorPartition_subset hS2 (fun C hC hnS ↦ by
      simp only [S2, mem_insert, mem_singleton, not_or] at hnS
      exact (classDeg_eq_some_iff.1 (hzero_other C hC hnS.1 hnS.2).1).2 x hx)] at hd_x
    dsimp [S2] at hd_x
    rw [sum_pair hne_U2, (classDeg_eq_some_iff.1 gX₀_c42).2 x hx] at hd_x
    omega
  have gW_U : classDeg T.toGraph W U = some 3 := by
    refine classDeg_eq_some_iff.2 ⟨(T.pSet_nonempty (m := 0) (by omega)).mono
      ((hc43_eq ▸ subset_union_left).trans subset_union_right), fun x hx ↦ ?_⟩
    have hd_x := hdeg_W4 x hx
    rw [degree_eq_sum_of_colorPartition_subset hS2 (fun C hC hnS ↦ by
      simp only [S2, mem_insert, mem_singleton, not_or] at hnS
      exact (classDeg_eq_some_iff.1 (hzero_other C hC hnS.1 hnS.2).2).2 x hx)] at hd_x
    dsimp [S2] at hd_x
    rw [sum_pair hne_U2, (classDeg_eq_some_iff.1 gW_c42).2 x hx] at hd_x
    omega
  have hu_UU := isUnbalancedWrt_of_subsets hsub_U.1 hsub_U.2 gX₀_U gW_U (by decide)
  have hsp_U2 := (isSplitPair_of_two_unbalanced hT.isLR (by omega) hj_lt
    hm_U hm_c42 hne_U2 hu_UU hu_Uc42).1
  rcases isSplitPair_dichotomy hT.isLR (by omega) (by omega) hsp_U2 with
    ⟨hr1, _⟩ | ⟨_, _, hsame⟩
  · omega
  · obtain ⟨x₀, hx₀⟩ := T.pSet_nonempty (m := T.a) (by omega)
    have hx₀U : x₀ ∈ U :=
      mem_union_left _ (hM_sub (mem_union_left _ (mem_union_left _ hx₀)))
    refine hnot_all4 fun i hi ↦ ?_
    obtain ⟨xi, hxi⟩ := T.pSet_nonempty hi
    rw [← T.degree_of_mem_pSet ha2 hab hb hi hxi]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hdeg_W4 xi (mem_union_right _ (hc43_eq ▸ mem_union_left _ hxi))
    · exact (hsame xi (mem_union_right _ (hc42_eq ▸ mem_union_left _ hxi))
        x₀ (mem_union_left _ hx₀U)).trans (hdeg_M x₀ (mem_union_left _ (mem_union_left _ hx₀)))
    · exact hdeg_W4 xi (mem_union_left _ (hc41_eq ▸ mem_union_left _ hxi))
    · exact hdeg_M xi (mem_union_left _
        (by simp only [LRTemplate.c4_eq_union]; rw [ha_eq3]; exact mem_union_left _ hxi))
    · exact hdeg_M xi (mem_union_right _ (by simpa [ha_eq3] using hxi))
    · exact hdeg_M xi (mem_union_left _
        (by simp only [LRTemplate.c4_eq_union]; rw [hb_eq, ha_eq3]; exact mem_union_right _ hxi))
    · exact hdeg_W4 xi (mem_union_left _ (hc41_eq ▸ mem_union_right _ hxi))
    · exact (hsame xi (mem_union_right _ (hc42_eq ▸ mem_union_right _ hxi))
        x₀ (mem_union_left _ hx₀U)).trans (hdeg_M x₀ (mem_union_left _ (mem_union_left _ hx₀)))
    · exact hdeg_W4 xi (mem_union_right _ (hc43_eq ▸ mem_union_right _ hxi))

private lemma classify_exceptional_a3_sing {T : LRTemplate} (hT : ValidLRTemplate T)
    (hmax : ∀ v, T.toGraph.degree v ≤ 4) (ha_eq3 : T.a = 3) (hb_eq : T.b = T.a + 2)
    (hnP_eq : T.nP = 2 * T.a + 3) (hi_a1 : T.intr (T.a + 1) = false)
    (hsp_a1 : ∀ s : Fin T.nS, T.sp s (T.a + 1) = false)
    (hsp_ab : ∀ s : Fin T.nS, T.sp s T.a = false ∧ T.sp s T.b = false)
    (hintr_ab : T.intr T.a = true ∧ T.intr T.b = true)
    (hnot_all4 : ¬ ∀ i < T.nP, T.pairDegVal i = 4)
    (hi17 : T.intr 1 = T.intr 7) (hi26 : T.intr 2 = T.intr 6)
    (hsp26 : ∀ s, T.sp s 2 = T.sp s 6) (hsp08 : ∀ s, T.sp s 0 = T.sp s 8)
    (hk_a1_other : ∀ j, j ≠ T.nP - 1 → T.k22 (T.a + 1) j = false)
    (hk48 : T.k22 4 8 = true) (hk84 : T.k22 8 4 = true)
    (hk8_other : ∀ j, j ≠ 4 → T.k22 8 j = false)
    (hk_07 : T.k22 0 7 = false) (hk_18 : T.k22 1 8 = false)
    (hk_27 : T.k22 2 7 = false) (hk_16 : T.k22 1 6 = false)
    (hsp_zero_of_eq : ∀ s : Fin T.nS, T.sp s 2 = T.sp s 0 →
      T.sp s 0 = false ∧ T.sp s 2 = false ∧ T.sp s 6 = false ∧ T.sp s 8 = false)
    (hdeg_M : ∀ x ∈ T.c4 0 ∪ T.pSet (T.a + 1), T.toGraph.degree x = 4)
    (gc41_M : classDeg T.toGraph (T.c4 1) (T.c4 0 ∪ T.pSet (T.a + 1)) = some 1)
    (gc4a_M : classDeg T.toGraph (T.c4 T.a) (T.c4 0 ∪ T.pSet (T.a + 1)) = some 2)
    (gp_a1_c41 : classDeg T.toGraph (T.pSet (T.a + 1)) (T.c4 1) = some 0)
    (gpa1_c4a : classDeg T.toGraph (T.pSet (T.a + 1)) (T.c4 T.a) = some 2)
    (gW_c42 : classDeg T.toGraph (T.c4 1 ∪ T.c4 T.a) (T.c4 2) = some 1)
    (gM_c42 : classDeg T.toGraph (T.c4 0 ∪ T.pSet (T.a + 1)) (T.c4 2) = some 0)
    {r : ℕ} (hr_val : r = T.a + 1 + T.nS) (hr_lt : r < Fintype.card (LRVertex T))
    (hπ_r2 : colorPartition T.toGraph (r - 2) =
      univ.image T.singSet ∪ (Icc 2 (T.a - 1)).image T.c4 ∪ {T.c4 0 ∪ T.pSet (T.a + 1)} ∪
        {T.c4 1 ∪ T.c4 T.a})
    (hsp_r1' : IsSplitPair T.toGraph ((r - 2) + 1) (T.c4 1) (T.c4 T.a))
    {s₀ : Fin T.nS}
    (hsp_MB₃ : IsSplitPair T.toGraph (r - 2) (T.c4 0 ∪ T.pSet (T.a + 1)) (T.singSet s₀)) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  let M_exc := T.c4 0 ∪ T.pSet (T.a + 1)
  let W := T.c4 1 ∪ T.c4 T.a
  have hc41_eq : T.c4 1 = T.pSet 2 ∪ T.pSet 6 := by simp [LRTemplate.c4_eq_union, ha_eq3, hb_eq]
  have hc42_eq : T.c4 2 = T.pSet 1 ∪ T.pSet 7 := by simp [LRTemplate.c4_eq_union, ha_eq3, hb_eq]
  have hc43_eq : T.c4 T.a = T.pSet 0 ∪ T.pSet 8 := by simp [LRTemplate.c4_eq_union, ha_eq3, hb_eq]
  have hcard_c4 : ∀ j ≤ T.a, (T.c4 j).card = 4 := fun j hj ↦ by
    simp only [LRTemplate.c4_eq_union]
    rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
      T.card_pSet (by omega), T.card_pSet (by omega)]
  have hcard_M : M_exc.card = 6 := by
    dsimp [M_exc]
    rw [card_union_of_disjoint (by
        simp only [LRTemplate.c4_eq_union]
        exact disjoint_union_left.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩),
      hcard_c4 0 (by omega), T.card_pSet (by omega)]
  have hdisj_c41_c43 : Disjoint (T.c4 1) (T.c4 T.a) := by
    rw [hc41_eq, hc43_eq]
    exact disjoint_union_left.2
      ⟨disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩,
       disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩
  have hcard_W : W.card = 8 := by
    dsimp [W]; rw [card_union_of_disjoint hdisj_c41_c43, hcard_c4 1 (by omega), hcard_c4 T.a le_rfl]
  have hr2_pos : 0 < r - 2 := by omega
  have hr2_lt : (r - 2) + 1 < Fintype.card (LRVertex T) := by omega
  have hr3_lt : (r - 3) + 1 < Fintype.card (LRVertex T) := by omega
  have hr3_add : (r - 3) + 1 = r - 2 := by omega
  have hm_W_r2 : W ∈ colorPartition T.toGraph (r - 2) := by
    rw [hπ_r2]; exact mem_union_right _ (mem_singleton_self _)
  have hm_c42_r2 : T.c4 2 ∈ colorPartition T.toGraph (r - 2) := by
    rw [hπ_r2]; exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
      mem_image.2 ⟨2, mem_Icc.2 ⟨le_rfl, by omega⟩, rfl⟩
  have hnS_pos : 1 ≤ T.nS := Fin.pos s₀
  have g1_s0 : classDeg T.toGraph (T.c4 1) (T.singSet s₀) = some (T.sp s₀ 2).toNat := by
    rw [hc41_eq]
    exact classDeg_union_left (T.classDeg_pSet_singSet ha2 hab (by omega) s₀).1
      ((hsp26 s₀) ▸ (T.classDeg_pSet_singSet ha2 hab (by omega) s₀).1)
  have ga_s0 : classDeg T.toGraph (T.c4 T.a) (T.singSet s₀) = some (T.sp s₀ 0).toNat := by
    rw [hc43_eq]
    exact classDeg_union_left (T.classDeg_pSet_singSet ha2 hab (by omega) s₀).1
      ((hsp08 s₀) ▸ (T.classDeg_pSet_singSet ha2 hab (by omega) s₀).1)
  have heod := (equal_opposite_deg_diff hT.isLR hr2_pos hr2_lt hsp_MB₃ hsp_r1'
    gc41_M g1_s0 gc4a_M ga_s0).1
  have hsp_s0_2 : T.sp s₀ 2 = true := by
    cases b1 : T.sp s₀ 2 <;> cases b2 : T.sp s₀ 0 <;> simp [b1, b2] at heod ⊢
  have hsp_s0_6 : T.sp s₀ 6 = true := (hsp26 s₀).symm.trans hsp_s0_2
  obtain ⟨hd_s0, hsp_s0_o, hse_s0⟩ :=
    hT.sing_full_of_two_pairs hmax (by decide) hsp_s0_2 hsp_s0_6
  have hk26 : T.k22 2 6 = false := by
    cases b : T.k22 2 6
    · rfl
    · exfalso
      have := (hT.interior_of_k22_eq_true hmax (by omega) (by omega) b).2.1 s₀
      rw [hsp_s0_2] at this; cases this
  obtain ⟨_, _, hdisj_Ms, hCr3, hπ_r3⟩ :=
    splitClass_eq_union_of_isSplitPair hT.isLR hr3_lt (hr3_add.symm ▸ hsp_MB₃)
  rw [Nat.add_sub_cancel, hr3_add] at hπ_r3
  have hCr3' : splitClass hT.isLR (r - 3) hr3_lt = M_exc ∪ T.singSet s₀ := by
    convert hCr3 using 2; omega
  have hsp_other_W : ∀ s' : Fin T.nS, s' ≠ s₀ →
      T.sp s' 0 = false ∧ T.sp s' 2 = false ∧ T.sp s' 6 = false ∧ T.sp s' 8 = false := by
    intro s' hne_s
    have hs_r3 : T.singSet s' ∈ colorPartition T.toGraph (r - 3) := by
      rw [hπ_r3, hπ_r2]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hne_s (T.singSet_inj e),
        mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
      · have hc := congrArg Finset.card e; rw [T.card_singSet, hcard_M] at hc; omega
      · exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
          mem_image.2 ⟨s', mem_univ s', rfl⟩
    have hbal := isBalancedWrt_of_mem_succ (hr3_add.symm ▸ hm_W_r2) hs_r3
    have he := eq_of_isBalancedWrt_of_subsets hbal
      (by dsimp [W]; rw [hc41_eq]; exact subset_union_left.trans subset_union_left)
      (by dsimp [W]; rw [hc43_eq]; exact subset_union_left.trans subset_union_right)
      (T.classDeg_pSet_singSet ha2 hab (i := 2) (by omega) s').1
      (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s').1
    exact hsp_zero_of_eq s' (by
      cases b1 : T.sp s' 2 <;> cases b2 : T.sp s' 0 <;> simp [b1, b2] at he ⊢)
  have hm_Ms_r3 : M_exc ∪ T.singSet s₀ ∈ colorPartition T.toGraph (r - 3) := by
    rw [hπ_r3]; exact mem_insert_self _ _
  have hm_W_r3 : W ∈ colorPartition T.toGraph (r - 3) := by
    rw [hπ_r3]
    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hm_W_r2⟩⟩)
    · have hc := congrArg Finset.card e; rw [hcard_W, T.card_singSet] at hc; omega
    · have hc := congrArg Finset.card e; rw [hcard_W, hcard_M] at hc; omega
  have hm_c42_r3 : T.c4 2 ∈ colorPartition T.toGraph (r - 3) := by
    rw [hπ_r3]
    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hm_c42_r2⟩⟩)
    · have hc := congrArg Finset.card e; rw [hcard_c4 2 (by omega), T.card_singSet] at hc; omega
    · have hc := congrArg Finset.card e; rw [hcard_c4 2 (by omega), hcard_M] at hc; omega
  have hsub_Ms : T.pSet 4 ⊆ splitClass hT.isLR (r - 3) hr3_lt ∧
      T.singSet s₀ ⊆ splitClass hT.isLR (r - 3) hr3_lt := by
    rw [hCr3']
    exact ⟨(show T.pSet 4 ⊆ M_exc by
        rw [show (4 : ℕ) = T.a + 1 by omega]; exact subset_union_right).trans
      subset_union_left, subset_union_right⟩
  have gp4_Ms : classDeg T.toGraph (T.pSet 4) (M_exc ∪ T.singSet s₀) = some 2 := by
    have gm : classDeg T.toGraph (T.pSet 4) M_exc = some 2 := by
      have gc : classDeg T.toGraph (T.pSet 4) (T.c4 0) = some 2 := by
        simp only [LRTemplate.c4_eq_union]
        simpa using classDeg_union_right (T.pSet_disjoint (by omega))
          (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr (by omega)))
          (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl (by omega)))
      have gp : classDeg T.toGraph (T.pSet 4) (T.pSet (T.a + 1)) = some 0 := by
        rw [show T.a + 1 = 4 by omega]
        simpa [show T.intr 4 = false by simpa [ha_eq3] using hi_a1] using
          T.classDeg_pSet_self ha2 hab (i := 4) (by omega)
      have dM : Disjoint (T.c4 0) (T.pSet (T.a + 1)) := by
        simp only [LRTemplate.c4_eq_union]
        exact disjoint_union_left.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
      simpa [M_exc] using classDeg_union_right dM gc gp
    have gs : classDeg T.toGraph (T.pSet 4) (T.singSet s₀) = some 0 := by
      simpa [hsp_s0_o 4 (by decide) (by decide)] using
        (T.classDeg_pSet_singSet ha2 hab (i := 4) (by omega) s₀).1
    exact classDeg_union_right hdisj_Ms gm gs
  have gs0_Ms : classDeg T.toGraph (T.singSet s₀) (M_exc ∪ T.singSet s₀) = some 0 := by
    have gm : classDeg T.toGraph (T.singSet s₀) M_exc = some 0 := by
      simp only [M_exc, LRTemplate.c4_eq_union]
      have d1 : Disjoint (T.pSet T.a ∪ T.pSet T.b) (T.pSet (T.a + 1)) :=
        disjoint_union_left.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
      exact classDeg_union_right d1
        (classDeg_union_right (T.pSet_disjoint (by omega))
          (by simpa [(hsp_ab s₀).1] using
            (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s₀).2)
          (by simpa [(hsp_ab s₀).2] using
            (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s₀).2))
        (by simpa [hsp_a1 s₀] using
          (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s₀).2)
    have gs : classDeg T.toGraph (T.singSet s₀) (T.singSet s₀) = some 0 := by
      rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left, degInto_singleton]; simp
    exact classDeg_union_right hdisj_Ms gm gs
  have gp4_W : classDeg T.toGraph (T.pSet 4) W = some 2 := by
    have g1 : classDeg T.toGraph (T.pSet 4) (T.c4 1) = some 0 := by
      simpa [ha_eq3] using gp_a1_c41
    have ga : classDeg T.toGraph (T.pSet 4) (T.c4 T.a) = some 2 := by
      simpa [ha_eq3] using gpa1_c4a
    simpa using classDeg_union_right hdisj_c41_c43 g1 ga
  have gs0_W : classDeg T.toGraph (T.singSet s₀) W = some 4 := by
    have g1 : classDeg T.toGraph (T.singSet s₀) (T.c4 1) = some 4 := by
      rw [hc41_eq]
      simpa [hsp_s0_2, hsp_s0_6] using classDeg_union_right (T.pSet_disjoint (by omega))
        (T.classDeg_pSet_singSet ha2 hab (i := 2) (by omega) s₀).2
        (T.classDeg_pSet_singSet ha2 hab (i := 6) (by omega) s₀).2
    have ga : classDeg T.toGraph (T.singSet s₀) (T.c4 T.a) = some 0 := by
      rw [hc43_eq]
      simpa [hsp_s0_o 0 (by decide) (by decide), hsp_s0_o 8 (by decide) (by decide)] using
        classDeg_union_right (T.pSet_disjoint (by omega))
          (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s₀).2
          (T.classDeg_pSet_singSet ha2 hab (i := 8) (by omega) s₀).2
    simpa using classDeg_union_right hdisj_c41_c43 g1 ga
  have hu_Ms1 := isUnbalancedWrt_of_subsets hsub_Ms.1 hsub_Ms.2 gp4_Ms gs0_Ms (by decide)
  have hu_Ms2 := isUnbalancedWrt_of_subsets hsub_Ms.1 hsub_Ms.2 gp4_W gs0_W (by decide)
  have hne_MsW : M_exc ∪ T.singSet s₀ ≠ W := fun e ↦ by
    have hc := congrArg Finset.card e
    rw [card_union_of_disjoint hdisj_Ms, hcard_M, T.card_singSet, hcard_W] at hc; omega
  obtain ⟨hsp_MsW, hCr4, hπ_r4⟩ := isSplitPair_of_two_unbalanced hT.isLR
    (by omega : 0 < r - 3) hr3_lt hm_Ms_r3 hm_W_r3 hne_MsW hu_Ms1 hu_Ms2
  have hdeg_W4 : ∀ x ∈ W, T.toGraph.degree x = 4 := by
    rcases isSplitPair_dichotomy hT.isLR (by omega)
        (by omega : r - 3 < Fintype.card (LRVertex T)) hsp_MsW with
      ⟨hr1, _⟩ | ⟨_, _, hsame⟩
    · omega
    · obtain ⟨x₀, hx₀⟩ := T.pSet_nonempty (m := T.a) (by omega)
      have hx₀M : x₀ ∈ M_exc ∪ T.singSet s₀ :=
        mem_union_left _ (mem_union_left _ (mem_union_left _ hx₀))
      exact fun x hx ↦ (hsame x (mem_union_right _ hx) x₀ (mem_union_left _ hx₀M)).trans
        (hdeg_M x₀ (mem_union_left _ (mem_union_left _ hx₀)))
  have hspc0_0 : T.spCount 0 = 0 := (T.spCount_eq_zero_iff 0).2 fun s ↦ by
    by_cases he : s = s₀
    · subst he; exact hsp_s0_o 0 (by decide) (by decide)
    · exact (hsp_other_W s he).1
  have hspc8_0 : T.spCount 8 = 0 := (T.spCount_eq_zero_iff 8).2 fun s ↦ by
    by_cases he : s = s₀
    · subst he; exact hsp_s0_o 8 (by decide) (by decide)
    · exact (hsp_other_W s he).2.2.2
  have hspc2_1 : T.spCount 2 = 1 := by
    have heq : univ.filter (fun s : Fin T.nS ↦ T.sp s 2) = {s₀} :=
      eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp_s0_2⟩, fun s hs ↦ by
        by_contra hne
        have := (hsp_other_W s hne).2.1
        rw [(mem_filter.1 hs).2] at this; cases this⟩
    simp only [LRTemplate.spCount_eq_card]; rw [heq, card_singleton]
  have hp0_4 : T.pairDegVal 0 = 4 := by
    obtain ⟨x, hx⟩ := T.pSet_nonempty (m := 0) (by omega)
    exact (T.degree_of_mem_pSet ha2 hab hb (by omega) hx).symm.trans
      (hdeg_W4 x (mem_union_right _ (hc43_eq ▸ mem_union_left _ hx)))
  have hp2_4 : T.pairDegVal 2 = 4 := by
    obtain ⟨x, hx⟩ := T.pSet_nonempty (m := 2) (by omega)
    exact (T.degree_of_mem_pSet ha2 hab hb (by omega) hx).symm.trans
      (hdeg_W4 x (mem_union_left _ (hc41_eq ▸ mem_union_left _ hx)))
  have hp8_4 : T.pairDegVal 8 = 4 := by
    obtain ⟨x, hx⟩ := T.pSet_nonempty (m := 8) (by omega)
    exact (T.degree_of_mem_pSet ha2 hab hb (by omega) hx).symm.trans
      (hdeg_W4 x (mem_union_right _ (hc43_eq ▸ mem_union_right _ hx)))
  have hkc2_0 : T.k22Count 2 = 0 := (T.k22Count_eq_zero_iff 2).2 fun j ↦ by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨
        9 ≤ j := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj9
    · exact (hT.k22_zero_at_zero hmax 2).2
    · exact T.k22_clean 2 1 (Or.inl ⟨by omega, by omega⟩)
    · exact T.k22_clean 2 2 (Or.inl ⟨by omega, by omega⟩)
    · exact T.k22_clean 2 3 (Or.inl ⟨by omega, by omega⟩)
    · exact (T.k22_symm 2 4).trans (by simpa [ha_eq3] using hk_a1_other 2 (by omega))
    · exact by simpa [hb_eq, ha_eq3] using
        (hT.k22_zero_at_b_of_ell_pos hmax (by simp only [LRTemplate.ell_eq_sub]; omega) 2).2
    · exact hk26
    · exact hk_27
    · exact (T.k22_symm 2 8).trans (hk8_other 2 (by decide))
    · simp [LRTemplate.k22_eq_dite, show ¬ (j < T.nP) by omega]
  have hkc8_1 : T.k22Count 8 = 1 := by
    have := (T.one_le_k22Count_of_k22 hk84).1
    have := hT.k22Count_le_one hmax 8; omega
  simp only [LRTemplate.pairDegVal_eq_sum] at hp0_4 hp2_4 hp8_4
  simp only [Nat.lt_irrefl, show 0 + 1 < T.nP by omega, ↓reduceIte,
    (T.k22Count_eq_zero_iff 0).2 (fun j ↦ (hT.k22_zero_at_zero hmax j).1), hspc0_0] at hp0_4
  simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 2 + 1 < T.nP by omega, ↓reduceIte,
    show 2 ≠ T.a by omega, show 2 ≠ T.b by omega, or_self, hkc2_0, hspc2_1] at hp2_4
  simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show ¬ (8 + 1 < T.nP) by omega, ↓reduceIte,
    show 8 ≠ T.a by omega, show 8 ≠ T.b by omega, or_self, hkc8_1, hspc8_0] at hp8_4
  have hi0 : T.intr 0 = true := by cases b : T.intr 0 <;> simp [b] at hp0_4 ⊢
  have hi2 : T.intr 2 = true := by cases b : T.intr 2 <;> simp [b] at hp2_4 ⊢
  have hi6 : T.intr 6 = true := hi26.symm.trans hi2
  have hi8 : T.intr 8 = true := by cases b : T.intr 8 <;> simp [b] at hp8_4 ⊢
  have hnS1 : T.nS = 1 := by
    by_contra hne1
    have hr4_lt : (r - 3 - 1) + 1 < Fintype.card (LRVertex T) := by omega
    have hCr4' : splitClass hT.isLR (r - 3 - 1) hr4_lt = (M_exc ∪ T.singSet s₀) ∪ W := by
      convert hCr4 using 2
    have hm_U : (M_exc ∪ T.singSet s₀) ∪ W ∈ colorPartition T.toGraph (r - 3 - 1) := by
      rw [hπ_r4]; exact mem_insert_self _ _
    have hdisj_MsW : Disjoint (M_exc ∪ T.singSet s₀) W :=
      disjoint_of_mem_colorPartition hm_Ms_r3 hm_W_r3 hne_MsW
    have hm_c42_r4 : T.c4 2 ∈ colorPartition T.toGraph (r - 3 - 1) := by
      rw [hπ_r4]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hm_c42_r3⟩⟩)
      · have hc := congrArg Finset.card e; rw [hcard_c4 2 (by omega), hcard_W] at hc; omega
      · have hc := congrArg Finset.card e
        rw [hcard_c4 2 (by omega), card_union_of_disjoint hdisj_Ms, hcard_M, T.card_singSet]
          at hc; omega
    have gs0_c42 : classDeg T.toGraph (T.singSet s₀) (T.c4 2) = some 0 := by
      rw [hc42_eq]
      simpa [hsp_s0_o 1 (by decide) (by decide), hsp_s0_o 7 (by decide) (by decide)] using
        classDeg_union_right (T.pSet_disjoint (by omega))
          (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s₀).2
          (T.classDeg_pSet_singSet ha2 hab (i := 7) (by omega) s₀).2
    exact exceptional_a3_no_extra_sing hT ha_eq3 hb_eq hnP_eq hnot_all4 hdeg_M hdeg_W4
      gW_c42 subset_union_left ((singleton_nonempty _).mono subset_union_right) hdisj_MsW
      (fun x hx ↦ (mem_union.1 hx).elim (hdeg_M x) (fun h2 ↦ (mem_singleton.1 h2) ▸ hd_s0))
      (classDeg_union_left gM_c42 gs0_c42) (by omega) hr4_lt hCr4' hm_U hm_c42_r4
      (fun C hC hn1 hn2 ↦ by
        rw [hπ_r4, mem_insert] at hC
        rcases hC with rfl | hCe
        · exact absurd rfl hn1
        · have hC3 := mem_erase.1 (mem_erase.1 hCe).2
          have hCm := hC3.2; rw [hπ_r3, mem_insert] at hCm
          rcases hCm with rfl | hCe2
          · exact absurd rfl hC3.1
          · have hC2 := mem_erase.1 (mem_erase.1 hCe2).2
            have hIcc2 : Icc 2 (T.a - 1) = {2} := by rw [ha_eq3]; rfl
            have hCm2 := hC2.2; rw [hπ_r2, hIcc2, image_singleton] at hCm2
            simp only [mem_union, mem_image, mem_univ, true_and, mem_singleton] at hCm2
            rcases hCm2 with ((⟨s', rfl⟩ | rfl) | rfl) | rfl
            · have hs'_ne : s' ≠ s₀ := fun e ↦ (mem_erase.1 hCe2).1 (e ▸ rfl)
              refine ⟨classDeg_union_left
                (classDeg_union_left
                  (classDeg_union_left
                    (by simpa [(hsp_ab s').1] using
                      (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s').1)
                    (by simpa [(hsp_ab s').2] using
                      (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s').1))
                  (by simpa [hsp_a1 s'] using
                    (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s').1))
                (by rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left, degInto_singleton]
                    simp [T.toGraph_adj_iff ha2 hab, LRTemplate.adjBool_eq_match, hse_s0 s']), ?_⟩
              rw [show T.c4 1 ∪ T.c4 T.a = (T.pSet 2 ∪ T.pSet 6) ∪ (T.pSet 0 ∪ T.pSet 8) by
                rw [hc41_eq, hc43_eq]]
              exact classDeg_union_left
                (classDeg_union_left
                  (by simpa [(hsp_other_W s' hs'_ne).2.1] using
                    (T.classDeg_pSet_singSet ha2 hab (i := 2) (by omega) s').1)
                  (by simpa [(hsp_other_W s' hs'_ne).2.2.1] using
                    (T.classDeg_pSet_singSet ha2 hab (i := 6) (by omega) s').1))
                (classDeg_union_left
                  (by simpa [(hsp_other_W s' hs'_ne).1] using
                    (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s').1)
                  (by simpa [(hsp_other_W s' hs'_ne).2.2.2] using
                    (T.classDeg_pSet_singSet ha2 hab (i := 8) (by omega) s').1))
            · exact absurd rfl hn2
            · exact absurd rfl hC2.1
            · exact absurd rfl (mem_erase.1 hCe).1)
  have hkc1_0 : T.k22 1 7 = false := by
    cases b : T.k22 1 7
    · rfl
    · exfalso
      obtain ⟨_, _, _, _, hd1_4⟩ := hT.interior_of_k22_eq_true hmax (by omega) (by omega) b
      obtain ⟨_, _, _, _, hd7_4⟩ :=
        hT.interior_of_k22_eq_true hmax (by omega) (by omega) ((T.k22_symm 7 1).trans b)
      refine hnot_all4 fun i hi ↦ ?_
      obtain ⟨xi, hxi⟩ := T.pSet_nonempty hi
      rw [← T.degree_of_mem_pSet ha2 hab hb hi hxi]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hdeg_W4 xi (mem_union_right _ (hc43_eq ▸ mem_union_left _ hxi))
      · exact (T.degree_of_mem_pSet ha2 hab hb hi hxi).trans hd1_4
      · exact hdeg_W4 xi (mem_union_left _ (hc41_eq ▸ mem_union_left _ hxi))
      · exact hdeg_M xi (mem_union_left _
          (by simp only [LRTemplate.c4_eq_union]; rw [ha_eq3]; exact mem_union_left _ hxi))
      · exact hdeg_M xi (mem_union_right _ (by simpa [ha_eq3] using hxi))
      · exact hdeg_M xi (mem_union_left _
          (by simp only [LRTemplate.c4_eq_union]; rw [hb_eq, ha_eq3]; exact mem_union_right _ hxi))
      · exact hdeg_W4 xi (mem_union_left _ (hc41_eq ▸ mem_union_right _ hxi))
      · exact (T.degree_of_mem_pSet ha2 hab hb hi hxi).trans hd7_4
      · exact hdeg_W4 xi (mem_union_right _ (hc43_eq ▸ mem_union_right _ hxi))
  have hk_all_15 : ∀ i < 9, ∀ j < 9,
      ¬ ((i ≤ j + 1 ∧ j ≤ i + 1) ∨ (i = 0 ∧ (j = 3 ∨ j = 5)) ∨ (j = 0 ∧ (i = 3 ∨ i = 5))) →
      T.k22 i j = decide ((i, j) ∈ [(4, 8)] ∨ (j, i) ∈ [(4, 8)]) := by
    intro i hi j hj hcl
    by_cases he : (i = 4 ∧ j = 8) ∨ (i = 8 ∧ j = 4)
    · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hk48, hk84]
    · have hkf : T.k22 i j = false := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hT.k22_zero_at_zero hmax j).1
        · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · exact by simpa [ha_eq3] using (hT.k22_zero_at_a hmax 1).2
          · exact (T.k22_symm 1 4).trans (by simpa [ha_eq3] using hk_a1_other 1 (by omega))
          · exact by simpa [hb_eq, ha_eq3] using
              (hT.k22_zero_at_b_of_ell_pos hmax (by simp only [LRTemplate.ell_eq_sub]; omega) 1).2
          · exact hk_16
          · exact hkc1_0
          · exact hk_18
        · exact (T.k22Count_eq_zero_iff 2).1 hkc2_0 j
        · exact by simpa [ha_eq3] using (hT.k22_zero_at_a hmax j).1
        · exact by simpa [ha_eq3] using hk_a1_other j (by omega)
        · exact by simpa [hb_eq, ha_eq3] using
            (hT.k22_zero_at_b_of_ell_pos hmax (by simp only [LRTemplate.ell_eq_sub]; omega) j).1
        · cases b : T.k22 6 j
          · rfl
          · exfalso
            have := (hT.interior_of_k22_eq_true hmax (by omega) (by omega) b).2.1 s₀
            rw [hsp_s0_6] at this; cases this
        · rw [T.k22_symm]
          have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hk_07
          · exact hkc1_0
          · exact hk_27
          · exact by simpa [ha_eq3] using (hT.k22_zero_at_a hmax 7).1
          · exact by simpa [ha_eq3] using hk_a1_other 7 (by omega)
          · exact by simpa [hb_eq, ha_eq3] using
              (hT.k22_zero_at_b_of_ell_pos hmax (by simp only [LRTemplate.ell_eq_sub]; omega) 7).1
          · cases b : T.k22 6 7
            · rfl
            · omega
          · omega
          · omega
        · exact hk8_other j (by omega)
      rw [hkf]; symm; rw [decide_eq_false_iff_not]; simp; omega
  have hsp_all_15 : ∀ (s : Fin T.nS) (i : ℕ), i < 9 →
      T.sp s i = decide (((finCongr hnS1 s).1, i) ∈ [(0, 2), (0, 6)]) := by
    intro s i hi
    have hs_eq : s = s₀ := Fin.ext (by have := s.2; have := s₀.2; omega)
    rw [hs_eq]; simp only [finCongr_apply, Fin.val_cast]
    have : s₀.1 = 0 := by have := s₀.2; omega
    rw [this]
    by_cases h26 : i = 2 ∨ i = 6
    · rcases h26 with rfl | rfl <;> simp [hsp_s0_2, hsp_s0_6]
    · rw [hsp_s0_o i (by omega) (by omega)]; simp; omega
  cases hi1_b : T.intr 1
  · have hi7 : T.intr 7 = false := hi17.symm.trans hi1_b
    refine IsClassifiedMax4.of_sporadic24 15 (by decide) ?_
    simp only [sporadicDeg24_eq_cases]
    exact T.iso_mkLRTemplate (by omega) ha_eq3 (by omega) (finCongr hnS1)
      (fun i hi ↦ by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp [hi0]
        · simp [hi1_b]
        · simp [hi2]
        · simpa [ha_eq3] using hintr_ab.1
        · simpa [ha_eq3] using hi_a1
        · simpa [hb_eq, ha_eq3] using hintr_ab.2
        · simp [hi6]
        · simp [hi7]
        · simp [hi8])
      hk_all_15 hsp_all_15
      (fun s₁ s₂ hne ↦ by exfalso; exact hne (Fin.ext (by have := s₁.2; have := s₂.2; omega)))
  · have hi7 : T.intr 7 = true := hi17.symm.trans hi1_b
    refine IsClassifiedMax4.of_sporadic34 14 (by decide) ?_
    simp only [sporadicDeg34_eq_cases]
    exact T.iso_mkLRTemplate (by omega) ha_eq3 (by omega) (finCongr hnS1)
      (fun i hi ↦ by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp [hi0]
        · simp [hi1_b]
        · simp [hi2]
        · simpa [ha_eq3] using hintr_ab.1
        · simpa [ha_eq3] using hi_a1
        · simpa [hb_eq, ha_eq3] using hintr_ab.2
        · simp [hi6]
        · simp [hi7]
        · simp [hi8])
      hk_all_15 hsp_all_15
      (fun s₁ s₂ hne ↦ by exfalso; exact hne (Fin.ext (by have := s₁.2; have := s₂.2; omega)))

/-- Under `max deg ≤ 4`, the exceptional `c = a - ℓ = 0` (`b = a + 2`, `n_P = 2a + 3`) branch of
Lemma 4.9 produces exclusively `sporadicDeg34 11..14` and `sporadicDeg24 14, 15` (`a ∈ {2, 3}`,
`n_S ∈ {0, 1}`). -/
theorem classify_exceptional_max4 {T : LRTemplate} (hT : ValidLRTemplate T)
    (hmax : ∀ v, T.toGraph.degree v ≤ 4) (hex : ExceptionalEndData T hT) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  have hell_eq := hex.hell_eq; have hb_eq := hex.hb_eq; have hnP_eq := hex.hnP_eq
  have hl42 : T.l42 = T.ell := hT.first_symmetry_end.2.1
  obtain ⟨hfn1, _⟩ := hT.first_symmetry_neighbours
  have hpr : pairRound hT.isLR = 2 * T.a + 2 + T.nS := by rw [hT.pairRound_eq, hnP_eq]; omega
  let r := pairRound hT.isLR - T.ell - 1
  have hr_val : r = T.a + 1 + T.nS := by dsimp [r]; omega
  have hr_lt : r < Fintype.card (LRVertex T) := by rw [T.card_vertex, hnP_eq]; omega
  have hk0_a1 : T.k22 0 (T.a + 1) = false := (hT.k22_zero_at_zero hmax _).1
  have hk_na : T.k22 (T.nP - 1) T.a = false := hex.hk22_end.1.trans hk0_a1
  have hk_nb : T.k22 (T.nP - 1) T.b = false := hex.hk22_end.2.1.trans hk0_a1
  have hk_a1n : T.k22 (T.a + 1) (T.nP - 1) = true := by rw [hex.hk22_end.2.2, hk0_a1]; rfl
  obtain ⟨hi_a1, hsp_a1, _, _, hdeg_a1⟩ :=
    hT.interior_of_k22_eq_true hmax (by omega) (by omega) hk_a1n
  let M_exc := T.c4 0 ∪ T.pSet (T.a + 1)
  have hcard_c4 : ∀ j ≤ T.a, (T.c4 j).card = 4 := fun j hj ↦ by
    simp only [LRTemplate.c4_eq_union]
    rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
      T.card_pSet (by omega), T.card_pSet (by omega)]
  have hcard_M : M_exc.card = 6 := by
    dsimp [M_exc]
    rw [card_union_of_disjoint (by
        simp only [LRTemplate.c4_eq_union]
        exact disjoint_union_left.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩),
      hcard_c4 0 (by omega), T.card_pSet (by omega)]
  have hc4_inj : ∀ i ≤ T.a, ∀ j ≤ T.a, T.c4 i = T.c4 j → i = j := by
    intro i hi j hj he
    by_contra hne
    obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a - i) (by omega)
    have hx' : x ∈ T.c4 j := he ▸ mem_union_left _ hx
    rcases mem_union.1 hx' with h1 | h2
    · exact Finset.disjoint_left.1 (T.pSet_disjoint (i := T.a - i) (j := T.a - j) (by omega)) hx h1
    · exact Finset.disjoint_left.1 (T.pSet_disjoint (i := T.a - i) (j := T.b + j) (by omega)) hx h2
  have hdeg_M : ∀ x ∈ M_exc, T.toGraph.degree x = 4 := by
    rcases isSplitPair_dichotomy hT.isLR (by omega) hr_lt hex.split_end with
      ⟨hr1, _⟩ | ⟨_, _, hsame⟩
    · omega
    · obtain ⟨x₀, hx₀⟩ := T.pSet_nonempty (m := T.a + 1) (by omega)
      exact fun x hx ↦ (hsame x hx x₀ (mem_union_right _ hx₀)).trans
        ((T.degree_of_mem_pSet ha2 hab hb (by omega) hx₀).trans hdeg_a1)
  have hdeg_pa : T.pairDegVal T.a = 4 := by
    obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a) (by omega)
    exact (T.degree_of_mem_pSet ha2 hab hb (by omega) hx).symm.trans
      (hdeg_M x (mem_union_left _ (mem_union_left _ hx)))
  have hr1_lt : (r - 1) + 1 < Fintype.card (LRVertex T) := by omega
  have hr1_add : (r - 1) + 1 = r := by omega
  obtain ⟨_, _, _, hCr1, _⟩ :=
    splitClass_eq_union_of_isSplitPair hT.isLR hr1_lt
      (show IsSplitPair T.toGraph ((r - 1) + 1) _ _ by rw [hr1_add]; exact hex.split_end)
  have hCr1' : splitClass hT.isLR (r - 1) hr1_lt = M_exc := by
    convert hCr1 using 2; omega
  have hsub_M : T.c4 0 ⊆ splitClass hT.isLR (r - 1) hr1_lt ∧
      T.pSet (T.a + 1) ⊆ splitClass hT.isLR (r - 1) hr1_lt := by
    rw [hCr1']; exact ⟨subset_union_left, subset_union_right⟩
  obtain ⟨_, _, gc4_01, gc4_10⟩ := hT.c4_zero_consec hmax (by omega)
  have hk_a1_other : ∀ j, j ≠ T.nP - 1 → T.k22 (T.a + 1) j = false := fun j hne ↦ by
    cases b : T.k22 (T.a + 1) j
    · rfl
    · exact absurd (hT.k22_unique hmax b hk_a1n) hne
  have gp_a1_c41 : classDeg T.toGraph (T.pSet (T.a + 1)) (T.c4 1) = some 0 := by
    have g1 := T.classDeg_pSet_k22 ha2 hab (i := T.a + 1) (j := T.a - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have g2 := T.classDeg_pSet_k22 ha2 hab (i := T.a + 1) (j := T.b + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hk_a1_other _ (by omega), Bool.toNat_false, mul_zero] at g1
    rw [hk_a1_other _ (by omega), Bool.toNat_false, mul_zero] at g2
    exact classDeg_union_right (T.pSet_disjoint (by omega)) g1 g2
  have hc4a_eq : T.c4 T.a = T.pSet 0 ∪ T.pSet (T.nP - 1) := by
    simp only [LRTemplate.c4_eq_union]; rw [Nat.sub_self, show T.b + T.a = T.nP - 1 by omega]
  have gc40_c4a : classDeg T.toGraph (T.c4 0) (T.c4 T.a) = some 1 := by
    rw [hc4a_eq]
    have gn : classDeg T.toGraph (T.c4 0) (T.pSet (T.nP - 1)) = some 0 := by
      have g1 := T.classDeg_pSet_k22 ha2 hab (i := T.a) (j := T.nP - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have g2 := T.classDeg_pSet_k22 ha2 hab (i := T.b) (j := T.nP - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [T.k22_symm, hk_na, Bool.toNat_false, mul_zero] at g1
      rw [T.k22_symm, hk_nb, Bool.toNat_false, mul_zero] at g2
      exact classDeg_union_left g1 g2
    simpa using classDeg_union_right (T.pSet_disjoint (by omega))
      (T.classDeg_P0_c4_zero ha2 hab hb).2 gn
  have gpa1_c4a : classDeg T.toGraph (T.pSet (T.a + 1)) (T.c4 T.a) = some 2 := by
    rw [hc4a_eq]
    have g0 := T.classDeg_pSet_k22 ha2 hab (i := T.a + 1) (j := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have gn := T.classDeg_pSet_k22 ha2 hab (i := T.a + 1) (j := T.nP - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [T.k22_symm, hk0_a1, Bool.toNat_false, mul_zero] at g0
    rw [hk_a1n, Bool.toNat_true, mul_one] at gn
    simpa using classDeg_union_right (T.pSet_disjoint (by omega)) g0 gn
  have hπ_r1 : colorPartition T.toGraph (r - 1) =
      univ.image T.singSet ∪ (Icc 1 T.a).image T.c4 ∪ {M_exc} := by
    simpa [show r - 1 = pairRound hT.isLR - T.ell - 2 by dsimp [r]; omega, hell_eq] using
      hex.partition_end
  have hm_c41_r1 : T.c4 1 ∈ colorPartition T.toGraph (r - 1) := by
    rw [hπ_r1]; exact mem_union_left _ <| mem_union_right _ <|
      mem_image.2 ⟨1, mem_Icc.2 ⟨le_rfl, by omega⟩, rfl⟩
  have hm_c4a_r1 : T.c4 T.a ∈ colorPartition T.toGraph (r - 1) := by
    rw [hπ_r1]; exact mem_union_left _ <| mem_union_right _ <|
      mem_image.2 ⟨T.a, mem_Icc.2 ⟨by omega, le_rfl⟩, rfl⟩
  have hu_c41 := isUnbalancedWrt_of_subsets hsub_M.1 hsub_M.2 gc4_01 gp_a1_c41 (by decide)
  have hu_c4a := isUnbalancedWrt_of_subsets hsub_M.1 hsub_M.2 gc40_c4a gpa1_c4a (by decide)
  have hne_1a : T.c4 1 ≠ T.c4 T.a := fun e ↦ by have := hc4_inj 1 (by omega) T.a le_rfl e; omega
  obtain ⟨hsp_r1, hCr2, hπ_r2_raw⟩ :=
    isSplitPair_of_two_unbalanced hT.isLR (by omega : 0 < r - 1) hr1_lt
      hm_c41_r1 hm_c4a_r1 hne_1a hu_c41 hu_c4a
  let W := T.c4 1 ∪ T.c4 T.a
  have hcard_W : W.card = 8 := by
    have hd : Disjoint (T.c4 1) (T.c4 T.a) := by
      simp only [LRTemplate.c4_eq_union]
      exact disjoint_union_left.2
        ⟨disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩,
         disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩
    dsimp [W]
    rw [card_union_of_disjoint hd, hcard_c4 1 (by omega), hcard_c4 T.a le_rfl]
  have hπ_r2 : colorPartition T.toGraph (r - 2) =
      univ.image T.singSet ∪ (Icc 2 (T.a - 1)).image T.c4 ∪ {M_exc} ∪ {W} := by
    have hr_sub : r - 1 - 1 = r - 2 := rfl
    rw [hr_sub] at hπ_r2_raw
    rw [hπ_r2_raw, hπ_r1]
    ext X
    simp only [mem_insert, mem_erase, mem_union, mem_image, mem_univ, true_and, mem_Icc,
      mem_singleton, W]
    constructor
    · rintro (rfl | ⟨hna, hn1, (⟨s, rfl⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩) | rfl⟩)
      · exact Or.inr rfl
      · exact Or.inl (Or.inl (Or.inl ⟨s, rfl⟩))
      · have j_ne1 : j ≠ 1 := fun e ↦ hn1 (e ▸ rfl)
        have j_nea : j ≠ T.a := fun e ↦ hna (e ▸ rfl)
        exact Or.inl (Or.inl (Or.inr ⟨j, ⟨by omega, by omega⟩, rfl⟩))
      · exact Or.inl (Or.inr rfl)
    · rintro (((⟨s, rfl⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩) | rfl) | rfl)
      · right; refine ⟨fun e ↦ ?_, fun e ↦ ?_, Or.inl (Or.inl ⟨s, rfl⟩)⟩ <;>
          (have hc := congrArg Finset.card e
           rw [T.card_singSet, hcard_c4 _ (by omega)] at hc; omega)
      · right; refine ⟨fun e ↦ by have := hc4_inj j (by omega) T.a le_rfl e; omega,
          fun e ↦ by have := hc4_inj j (by omega) 1 (by omega) e; omega,
          Or.inl (Or.inr ⟨j, ⟨by omega, by omega⟩, rfl⟩)⟩
      · right; refine ⟨fun e ↦ ?_, fun e ↦ ?_, Or.inr rfl⟩ <;>
          (have hc := congrArg Finset.card e
           rw [hcard_M, hcard_c4 _ (by omega)] at hc; omega)
      · exact Or.inl rfl
  have hsp_ab : ∀ s : Fin T.nS, T.sp s T.a = false ∧ T.sp s T.b = false := fun s ↦ by
    have hs_m : T.singSet s ∈ colorPartition T.toGraph (r - 2) := by
      rw [hπ_r2]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
        mem_image.2 ⟨s, mem_univ s, rfl⟩
    have hm_M_r1 : M_exc ∈ colorPartition T.toGraph (r - 1) := by
      rw [hπ_r1]; exact mem_union_right _ (mem_singleton_self _)
    have hbal := isBalancedWrt_of_mem_succ
      (show M_exc ∈ colorPartition T.toGraph ((r - 2) + 1) by
        rwa [show (r - 2) + 1 = r - 1 by omega]) hs_m
    have ga := (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s).1
    have gb := (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s).1
    have ga1 := (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s).1
    rw [hsp_a1 s, Bool.toNat_false] at ga1
    have ea := eq_of_isBalancedWrt_of_subsets hbal
      (subset_union_left.trans subset_union_left) subset_union_right ga ga1
    have eb := eq_of_isBalancedWrt_of_subsets hbal
      (subset_union_right.trans subset_union_left) subset_union_right gb ga1
    exact ⟨by cases b : T.sp s T.a <;> simp [b] at ea ⊢,
      by cases b : T.sp s T.b <;> simp [b] at eb ⊢⟩
  have hintr_ab : T.intr T.a = true ∧ T.intr T.b = true := by
    have hspc_a : T.spCount T.a = 0 := (T.spCount_eq_zero_iff _).2 (fun s ↦ (hsp_ab s).1)
    have hkc_a : T.k22Count T.a = 0 :=
      (T.k22Count_eq_zero_iff _).2 (fun j ↦ (hT.k22_zero_at_a hmax j).1)
    simp only [LRTemplate.pairDegVal_eq_sum] at hdeg_pa
    simp only [show 0 < T.a by omega, show T.a + 1 < T.nP by omega, ↓reduceIte,
      show T.a ≠ 0 by omega, true_or, hkc_a, hspc_a] at hdeg_pa
    have hia : T.intr T.a = true := by cases b : T.intr T.a <;> simp [b] at hdeg_pa ⊢
    have hib : T.intr T.b = true := by
      simpa using (hfn1 0 (by omega)).2.2.2.1.symm.trans hia
    exact ⟨hia, hib⟩
  have hsp_0n : ∀ s : Fin T.nS, T.sp s 0 = T.sp s (T.nP - 1) := fun s ↦ by
    have hs_m : T.singSet s ∈ colorPartition T.toGraph (r - 1) := by
      rw [hπ_r1]; exact mem_union_left _ <| mem_union_left _ <| mem_image.2 ⟨s, mem_univ s, rfl⟩
    have hc4a_r : T.c4 T.a ∈ colorPartition T.toGraph r := by
      have hπr := (hT.first_symmetry.1 T.ell (hl42 ▸ le_rfl)).2.2.2
      change T.c4 T.a ∈ colorPartition T.toGraph (pairRound hT.isLR - T.ell - 1)
      rw [hπr, hell_eq]
      exact mem_union_left _ <| mem_union_right _ <| mem_image.2 ⟨T.a, mem_Iic.2 le_rfl, rfl⟩
    have hbal := isBalancedWrt_of_mem_succ (hr1_add ▸ hc4a_r) hs_m
    rw [hc4a_eq] at hbal
    have he := eq_of_isBalancedWrt_of_subsets hbal subset_union_left subset_union_right
      (T.classDeg_pSet_singSet ha2 hab (by omega) s).1
      (T.classDeg_pSet_singSet ha2 hab (by omega) s).1
    cases b1 : T.sp s 0 <;> cases b2 : T.sp s (T.nP - 1) <;> simp [b1, b2] at he ⊢
  have hsp_sym_h : ∀ h, 1 ≤ h → h < T.a → ∀ s : Fin T.nS,
      T.sp s (T.a - h) = T.sp s (T.b + h) :=
    fun h _ hh s ↦ (hfn1 h (by omega)).2.2.2.2.2.1 s
  have hnot_all4 : ¬ (∀ i < T.nP, T.pairDegVal i = 4) :=
    hT.not_all_pairs_deg_four hmax (fun s i hi hspi ↦ by
      by_cases hi0 : i = 0
      · subst hi0; exact ⟨T.nP - 1, by omega, by omega, (hsp_0n s).symm.trans hspi⟩
      · by_cases hin : i = T.nP - 1
        · subst hin; exact ⟨0, by omega, by omega, (hsp_0n s).trans hspi⟩
        · by_cases hia : i < T.a
          · refine ⟨T.b + (T.a - i), by omega, by omega, ?_⟩
            have eq1 := hsp_sym_h (T.a - i) (by omega) (by omega) s
            rw [show T.a - (T.a - i) = i by omega] at eq1
            exact eq1.symm.trans hspi
          · by_cases hib : T.b < i
            · refine ⟨T.a - (i - T.b), by omega, by omega, ?_⟩
              have eq1 := (hsp_sym_h (i - T.b) (by omega) (by omega) s).symm
              rw [show T.b + (i - T.b) = i by omega] at eq1
              exact eq1.symm.trans hspi
            · exfalso
              have : i = T.a ∨ i = T.a + 1 ∨ i = T.b := by omega
              rcases this with rfl | rfl | rfl
              · rw [(hsp_ab s).1] at hspi; cases hspi
              · rw [hsp_a1 s] at hspi; cases hspi
              · rw [(hsp_ab s).2] at hspi; cases hspi)
  have gc41_M : classDeg T.toGraph (T.c4 1) M_exc = some 1 := by
    have gp : classDeg T.toGraph (T.c4 1) (T.pSet (T.a + 1)) = some 0 := by
      have g1 := T.classDeg_pSet_k22 ha2 hab (i := T.a - 1) (j := T.a + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have g2 := T.classDeg_pSet_k22 ha2 hab (i := T.b + 1) (j := T.a + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [T.k22_symm, hk_a1_other _ (by omega), Bool.toNat_false, mul_zero] at g1
      rw [T.k22_symm, hk_a1_other _ (by omega), Bool.toNat_false, mul_zero] at g2
      exact classDeg_union_left g1 g2
    have dM : Disjoint (T.c4 0) (T.pSet (T.a + 1)) := by
      simp only [LRTemplate.c4_eq_union]
      exact disjoint_union_left.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
    simpa [M_exc] using classDeg_union_right dM gc4_10 gp
  have gc4a_M : classDeg T.toGraph (T.c4 T.a) M_exc = some 2 := by
    rw [hc4a_eq]
    have dM : Disjoint (T.c4 0) (T.pSet (T.a + 1)) :=
      disjoint_union_left.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
    have g0 : classDeg T.toGraph (T.pSet 0) M_exc = some 2 := by
      have gp := T.classDeg_pSet_k22 ha2 hab (i := 0) (j := T.a + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [hk0_a1, Bool.toNat_false, mul_zero] at gp
      simpa using classDeg_union_right dM (T.classDeg_P0_c4_zero ha2 hab hb).1 gp
    have gn : classDeg T.toGraph (T.pSet (T.nP - 1)) M_exc = some 2 := by
      have gc : classDeg T.toGraph (T.pSet (T.nP - 1)) (T.c4 0) = some 0 := by
        have g1 := T.classDeg_pSet_k22 ha2 hab (i := T.nP - 1) (j := T.a)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        have g2 := T.classDeg_pSet_k22 ha2 hab (i := T.nP - 1) (j := T.b)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [hk_na, Bool.toNat_false, mul_zero] at g1
        rw [hk_nb, Bool.toNat_false, mul_zero] at g2
        exact classDeg_union_right (T.pSet_disjoint (by omega)) g1 g2
      have gp := T.classDeg_pSet_k22 ha2 hab (i := T.nP - 1) (j := T.a + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [T.k22_symm, hk_a1n, Bool.toNat_true, mul_one] at gp
      simpa using classDeg_union_right dM gc gp
    exact classDeg_union_left g0 gn
  have hr2_lt : (r - 2) + 1 < Fintype.card (LRVertex T) := by omega
  have hr2_pos : 0 < r - 2 := by omega
  have hCr2' : splitClass hT.isLR (r - 2) hr2_lt = W := by convert hCr2 using 2
  have hsub_W : T.c4 1 ⊆ splitClass hT.isLR (r - 2) hr2_lt ∧
      T.c4 T.a ⊆ splitClass hT.isLR (r - 2) hr2_lt := by
    rw [hCr2']; exact ⟨subset_union_left, subset_union_right⟩
  have hm_M_r2 : M_exc ∈ colorPartition T.toGraph (r - 2) := by
    rw [hπ_r2]; exact mem_union_left _ <| mem_union_right _ <| mem_singleton_self _
  have hu_WM := isUnbalancedWrt_of_subsets hsub_W.1 hsub_W.2 gc41_M gc4a_M (by decide)
  have ha_le3 : T.a ≤ 3 := by
    by_contra hgt3
    have hm_c42 : T.c4 2 ∈ colorPartition T.toGraph (r - 2) := by
      rw [hπ_r2]; exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨2, mem_Icc.2 ⟨le_rfl, by omega⟩, rfl⟩
    have hm_c4am1 : T.c4 (T.a - 1) ∈ colorPartition T.toGraph (r - 2) := by
      rw [hπ_r2]; exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨T.a - 1, mem_Icc.2 ⟨by omega, le_rfl⟩, rfl⟩
    have g1_2 := (hfn1 1 (by omega)).2.1
    have ga_2 : classDeg T.toGraph (T.c4 T.a) (T.c4 2) = some 0 := by
      rw [hc4a_eq]
      have hk0_b2 : T.k22 0 (T.b + 2) = false := (hT.k22_zero_at_zero hmax _).1
      have hk0_a2 : T.k22 0 (T.a - 2) = false := (hT.k22_zero_at_zero hmax _).1
      have hkn_sym := (hfn1 2 (by omega)).2.2.2.2.2.2.1 (T.nP - 1)
        (by omega) (by omega) (by omega) (by omega)
      have g0 : classDeg T.toGraph (T.pSet 0) (T.c4 2) = some 0 := by
        have p1 := T.classDeg_pSet_k22 ha2 hab (i := 0) (j := T.a - 2)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        have p2 := T.classDeg_pSet_k22 ha2 hab (i := 0) (j := T.b + 2)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [hk0_a2, Bool.toNat_false, mul_zero] at p1
        rw [hk0_b2, Bool.toNat_false, mul_zero] at p2
        exact classDeg_union_right (T.pSet_disjoint (by omega)) p1 p2
      have gn : classDeg T.toGraph (T.pSet (T.nP - 1)) (T.c4 2) = some 0 := by
        have p1 := T.classDeg_pSet_k22 ha2 hab (i := T.nP - 1) (j := T.a - 2)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        have p2 := T.classDeg_pSet_k22 ha2 hab (i := T.nP - 1) (j := T.b + 2)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [← hkn_sym] at p2
        cases b : T.k22 (T.nP - 1) (T.a - 2)
        · simp only [b, Bool.toNat_false, mul_zero] at p1 p2
          exact classDeg_union_right (T.pSet_disjoint (by omega)) p1 p2
        · exfalso
          have h4 := classDeg_union_right (T.pSet_disjoint (by omega)) p1 p2
          simp only [b, Bool.toNat_true, mul_one] at h4
          have hdisj : Disjoint (T.c4 2) (T.pSet (T.a + 1)) :=
            disjoint_union_left.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
          have gp := T.classDeg_pSet_k22 ha2 hab (i := T.nP - 1) (j := T.a + 1)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [T.k22_symm, hk_a1n, Bool.toNat_true, mul_one] at gp
          have := add_le_four_of_classDeg_disjoint hmax hdisj h4 gp
          omega
      exact classDeg_union_left g0 gn
    have g1_am1 := ((hfn1 (T.a - 1) (by omega)).2.2.2.2.2.2.2 1 (by omega)).2.2
    have ga_am1 : classDeg T.toGraph (T.c4 T.a) (T.c4 (T.a - 1)) = some 1 := by
      have g := (hfn1 (T.a - 1) (by omega)).2.2.1
      have hk_f : T.k22 (T.a - (T.a - 1)) (T.b + (T.a - 1) + 1) = false :=
        (hT.first_symmetry.2 (T.a - 1) (by omega)).trans
          (by rw [show T.a - (T.a - 1) - 1 = 0 by omega]; exact (hT.k22_zero_at_zero hmax _).1)
      simpa [show T.a - 1 + 1 = T.a by omega, hk_f] using g
    have hu2 := isUnbalancedWrt_of_subsets hsub_W.1 hsub_W.2 g1_2 ga_2 (by omega)
    have hu_am1 := isUnbalancedWrt_of_subsets hsub_W.1 hsub_W.2 g1_am1 ga_am1 (by omega)
    exact not_three_unbalanced hT.isLR hr2_pos hr2_lt hm_M_r2 hm_c42 hm_c4am1
      (fun e ↦ by
        have hc := congrArg Finset.card e; rw [hcard_M, hcard_c4 _ (by omega)] at hc; omega)
      (fun e ↦ by
        have hc := congrArg Finset.card e; rw [hcard_M, hcard_c4 _ (by omega)] at hc; omega)
      (fun e ↦ by have := hc4_inj 2 (by omega) (T.a - 1) (by omega) e; omega)
      hu_WM hu2 hu_am1
  rcases (by omega : T.a = 2 ∨ T.a = 3) with ha_eq2 | ha_eq3
  · have hdeg_W_lt4 : ∃ dW < 4, ∀ x ∈ W, T.toGraph.degree x = dW := by
      rcases isSplitPair_dichotomy hT.isLR (by omega) (by omega : r - 1 < Fintype.card (LRVertex T))
          hsp_r1 with ⟨hr1, _⟩ | ⟨_, _, hsame⟩
      · omega
      · obtain ⟨x₀, hx₀⟩ := T.pSet_nonempty (m := 0) (by omega)
        have hx₀W : x₀ ∈ W := mem_union_right _ (hc4a_eq ▸ mem_union_left _ hx₀)
        refine ⟨T.toGraph.degree x₀, ?_, fun x hx ↦ hsame x hx x₀ hx₀W⟩
        by_contra hge4
        have hd4 : T.toGraph.degree x₀ = 4 := by have := hmax x₀; omega
        refine hnot_all4 fun i hi ↦ ?_
        obtain ⟨xi, hxi⟩ := T.pSet_nonempty hi
        rw [← T.degree_of_mem_pSet ha2 hab hb hi hxi]
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hsame xi (mem_union_right _ (hc4a_eq ▸ mem_union_left _ hxi)) x₀ hx₀W).trans hd4
        · exact (hsame xi (mem_union_left _ (by
            simp only [LRTemplate.c4_eq_union]
            rw [ha_eq2]
            exact mem_union_left _ hxi)) x₀ hx₀W).trans hd4
        · exact hdeg_M xi (mem_union_left _
            (by simp only [LRTemplate.c4_eq_union]; rw [ha_eq2]; exact mem_union_left _ hxi))
        · exact hdeg_M xi (mem_union_right _ (by simpa [ha_eq2] using hxi))
        · exact hdeg_M xi (mem_union_left _ (by
            simp only [LRTemplate.c4_eq_union]
            rw [hb_eq, ha_eq2]
            exact mem_union_right _ hxi))
        · exact (hsame xi (mem_union_left _ (by
            simp only [LRTemplate.c4_eq_union]
            rw [hb_eq, ha_eq2]
            exact mem_union_right _ hxi))
            x₀ hx₀W).trans hd4
        · exact (hsame xi (mem_union_right _
            (hc4a_eq ▸ by simpa [hnP_eq, ha_eq2] using mem_union_right _ hxi)) x₀ hx₀W).trans hd4
    obtain ⟨dW, hdW_lt, hdeg_W⟩ := hdeg_W_lt4
    have hp0_val : T.pairDegVal 0 = dW := by
      obtain ⟨x, hx⟩ := T.pSet_nonempty (m := 0) (by omega)
      exact (T.degree_of_mem_pSet ha2 hab hb (by omega) hx).symm.trans
        (hdeg_W x (mem_union_right _ (hc4a_eq ▸ mem_union_left _ hx)))
    have hp6_val : T.pairDegVal 6 = dW := by
      obtain ⟨x, hx⟩ := T.pSet_nonempty (m := 6) (by omega)
      exact (T.degree_of_mem_pSet ha2 hab hb (by omega) hx).symm.trans
        (hdeg_W x (mem_union_right _
          (hc4a_eq ▸ by simpa [hnP_eq, ha_eq2] using mem_union_right _ hx)))
    have hp1_val : T.pairDegVal 1 = dW := by
      obtain ⟨x, hx⟩ := T.pSet_nonempty (m := 1) (by omega)
      exact (T.degree_of_mem_pSet ha2 hab hb (by omega) hx).symm.trans
        (hdeg_W x (mem_union_left _
          (by simp only [LRTemplate.c4_eq_union]; rw [ha_eq2]; exact mem_union_left _ hx)))
    simp only [LRTemplate.pairDegVal_eq_sum] at hp0_val hp6_val hp1_val
    simp only [Nat.lt_irrefl, show 0 + 1 < T.nP by omega, ↓reduceIte,
      (T.k22Count_eq_zero_iff 0).2 (fun j ↦ (hT.k22_zero_at_zero hmax j).1)] at hp0_val
    have hdW_eq3 : dW = 3 := by omega
    have hi0 : T.intr 0 = false := by cases b : T.intr 0 <;> simp [b] at hp0_val ⊢; omega
    have hspc0 : T.spCount 0 = 0 := by omega
    have hsp0_f : ∀ s, T.sp s 0 = false := (T.spCount_eq_zero_iff 0).1 hspc0
    have hsp6_f : ∀ s, T.sp s 6 = false := fun s ↦ by
      simpa [hnP_eq, ha_eq2] using (hsp_0n s).symm.trans (hsp0_f s)
    have hspc6 : T.spCount 6 = 0 := (T.spCount_eq_zero_iff 6).2 hsp6_f
    have hkc6_ge1 : 1 ≤ T.k22Count 6 := by
      have hk36 : T.k22 3 6 = true := by simpa [ha_eq2, hnP_eq] using hk_a1n
      exact (T.one_le_k22Count_of_k22 ((T.k22_symm 6 3).trans hk36)).1
    have hkc6_le1 := hT.k22Count_le_one hmax 6
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show ¬ (6 + 1 < T.nP) by omega, ↓reduceIte,
      show 6 ≠ T.a by omega, show 6 ≠ T.b by omega, or_self,
      hspc6, hdW_eq3] at hp6_val
    have hi6 : T.intr 6 = false := by cases b : T.intr 6 <;> simp [b] at hp6_val ⊢; omega
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 1 + 1 < T.nP by omega, ↓reduceIte,
      show 1 ≠ T.a by omega, show 1 ≠ T.b by omega, or_self,
      hdW_eq3] at hp1_val
    have hkc1 : T.k22Count 1 = 0 := by omega
    have hi15 : T.intr 1 = T.intr 5 := by
      simpa [ha_eq2, hb_eq] using (hfn1 1 (by omega)).2.2.2.1
    have hsp15 : ∀ s, T.sp s 1 = T.sp s 5 := fun s ↦ by
      simpa [ha_eq2, hb_eq] using hsp_sym_h 1 le_rfl (by omega) s
    have hk_all_a2 : ∀ i < 7, ∀ j < 7,
        ¬ ((i ≤ j + 1 ∧ j ≤ i + 1) ∨ (i = 0 ∧ (j = 2 ∨ j = 4)) ∨ (j = 0 ∧ (i = 2 ∨ i = 4))) →
        T.k22 i j = decide ((i, j) ∈ [(3, 6)] ∨ (j, i) ∈ [(3, 6)]) := by
      intro i hi j hj hcl
      have hk36 : T.k22 3 6 = true := by simpa [ha_eq2, hnP_eq] using hk_a1n
      have hk63 : T.k22 6 3 = true := (T.k22_symm 6 3).trans hk36
      by_cases he : (i = 3 ∧ j = 6) ∨ (i = 6 ∧ j = 3)
      · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hk36, hk63]
      · have hkf : T.k22 i j = false := by
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hT.k22_zero_at_zero hmax j).1
          · exact (T.k22Count_eq_zero_iff 1).1 hkc1 j
          · exact by simpa [ha_eq2] using (hT.k22_zero_at_a hmax j).1
          · exact by simpa [ha_eq2] using hk_a1_other j (by omega)
          · exact by simpa [hb_eq, ha_eq2] using
              (hT.k22_zero_at_b_of_ell_pos hmax (by omega) j).1
          · rw [T.k22_symm]
            have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact (hT.k22_zero_at_zero hmax 5).1
            · exact (T.k22Count_eq_zero_iff 1).1 hkc1 5
            · exact by simpa [ha_eq2] using (hT.k22_zero_at_a hmax 5).1
            · exact by simpa [ha_eq2] using hk_a1_other 5 (by omega)
            · omega
            · omega
            · omega
          · rw [T.k22_symm]
            by_contra hkt
            have ht : T.k22 j 6 = true := by
              cases b : T.k22 j 6
              · exact absurd b hkt
              · rfl
            have hj6 : T.k22 6 j = true := (T.k22_symm 6 j).trans ht
            have := hT.k22_unique hmax hj6 hk63; omega
        rw [hkf]; symm; rw [decide_eq_false_iff_not]; simp; omega
    by_cases hnS0 : T.nS = 0
    · have hspc1 : T.spCount 1 = 0 :=
        (T.spCount_eq_zero_iff 1).2 (fun s ↦ by exfalso; have := s.2; omega)
      have hi1 : T.intr 1 = true := by cases b : T.intr 1 <;> simp [b, hspc1, hkc1] at hp1_val ⊢
      have hi5 : T.intr 5 = true := hi15.symm.trans hi1
      refine IsClassifiedMax4.of_sporadic34 11 (by decide) ?_
      simp only [sporadicDeg34_eq_cases]
      exact T.iso_mkLRTemplate (by omega) ha_eq2 (by omega) (finCongr hnS0)
        (fun i hi ↦ by
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp [hi0]
          · simp [hi1]
          · simpa [ha_eq2] using hintr_ab.1
          · simpa [ha_eq2] using hi_a1
          · simpa [hb_eq, ha_eq2] using hintr_ab.2
          · simp [hi5]
          · simp [hi6])
        hk_all_a2
        (fun s ↦ by exfalso; have := s.2; omega)
        (fun s₁ ↦ by exfalso; have := s₁.2; omega)
    · have hspc1_pos : 0 < T.spCount 1 := by
        by_contra h0
        have hc0 : T.spCount 1 = 0 := by omega
        have hsp1_f := (T.spCount_eq_zero_iff 1).1 hc0
        exact hnS0 <| hT.nS_eq_zero_of_sp_false fun s i hi ↦ by
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hsp0_f s
          · exact hsp1_f s
          · exact by simpa [ha_eq2] using (hsp_ab s).1
          · exact by simpa [ha_eq2] using hsp_a1 s
          · exact by simpa [hb_eq, ha_eq2] using (hsp_ab s).2
          · exact (hsp15 s).symm.trans (hsp1_f s)
          · exact hsp6_f s
      have hspc1_eq1 : T.spCount 1 = 1 := by omega
      have hi1 : T.intr 1 = false := by
        cases b : T.intr 1 <;> simp [b, hspc1_eq1, hkc1] at hp1_val ⊢
      have hi5 : T.intr 5 = false := hi15.symm.trans hi1
      obtain ⟨s₀, hs₀⟩ :=
        card_pos.1 (by simp only [LRTemplate.spCount_eq_card] at hspc1_pos; exact hspc1_pos)
      have hsp_s0_1 : T.sp s₀ 1 = true := (mem_filter.1 hs₀).2
      have hsp_s0_5 : T.sp s₀ 5 = true := (hsp15 s₀).symm.trans hsp_s0_1
      obtain ⟨_, hsp_s0_o, hse_s0⟩ :=
        hT.sing_full_of_two_pairs hmax (by decide) hsp_s0_1 hsp_s0_5
      have hnS1 : T.nS = 1 := hT.nS_eq_one_of_unique_sing s₀
        (fun s hs i hi ↦ by
          have hs1_f : T.sp s 1 = false := by
            cases b : T.sp s 1
            · rfl
            · exact absurd (T.eq_of_spCount_eq_one hspc1_eq1 b hsp_s0_1) hs
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hsp0_f s
          · exact hs1_f
          · exact by simpa [ha_eq2] using (hsp_ab s).1
          · exact by simpa [ha_eq2] using hsp_a1 s
          · exact by simpa [hb_eq, ha_eq2] using (hsp_ab s).2
          · exact (hsp15 s).symm.trans hs1_f
          · exact hsp6_f s)
        (fun s' _ ↦ hse_s0 s')
      refine IsClassifiedMax4.of_sporadic34 12 (by decide) ?_
      simp only [sporadicDeg34_eq_cases]
      exact T.iso_mkLRTemplate (by omega) ha_eq2 (by omega) (finCongr hnS1)
        (fun i hi ↦ by
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp [hi0]
          · simp [hi1]
          · simpa [ha_eq2] using hintr_ab.1
          · simpa [ha_eq2] using hi_a1
          · simpa [hb_eq, ha_eq2] using hintr_ab.2
          · simp [hi5]
          · simp [hi6])
        hk_all_a2
        (fun s i hi ↦ by
          have hs_eq : s = s₀ := Fin.ext (by have := s.2; have := s₀.2; omega)
          rw [hs_eq]; simp only [finCongr_apply, Fin.val_cast]
          have : s₀.1 = 0 := by have := s₀.2; omega
          rw [this]
          by_cases h15 : i = 1 ∨ i = 5
          · rcases h15 with rfl | rfl <;> simp [hsp_s0_1, hsp_s0_5]
          · rw [hsp_s0_o i (by omega) (by omega)]; simp; omega)
        (fun s₁ s₂ hne ↦ by exfalso; exact hne (Fin.ext (by have := s₁.2; have := s₂.2; omega)))
  · have hm_c42_r2 : T.c4 2 ∈ colorPartition T.toGraph (r - 2) := by
      rw [hπ_r2]; exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨2, mem_Icc.2 ⟨le_rfl, by omega⟩, rfl⟩
    have hm_W_r2 : W ∈ colorPartition T.toGraph (r - 2) := by
      rw [hπ_r2]; exact mem_union_right _ (mem_singleton_self _)
    have g1_2 := (hfn1 1 (by omega)).2.1
    have hk_07 : T.k22 0 7 = false := (hT.k22_zero_at_zero hmax 7).1
    have hk_18 : T.k22 1 8 = false := by
      have e := hT.first_symmetry.2 2 (by omega)
      simp only [ha_eq3, hb_eq] at e
      exact e.trans hk_07
    have ga_2 : classDeg T.toGraph (T.c4 T.a) (T.c4 2) = some 1 := by
      have g := (hfn1 2 (by omega)).2.2.1
      simpa [ha_eq3, hb_eq, hk_18] using g
    have hk_27 : T.k22 2 7 = false := by
      cases b : T.k22 2 7
      · rfl
      · exfalso
        have g1_2' : classDeg T.toGraph (T.c4 1) (T.c4 2) = some 3 := by
          simpa [ha_eq3, hb_eq, b] using g1_2
        have hu2 := isUnbalancedWrt_of_subsets hsub_W.1 hsub_W.2 g1_2' ga_2 (by decide)
        have hne_M2 : M_exc ≠ T.c4 2 := fun e ↦ by
          have hc := congrArg Finset.card e; rw [hcard_M, hcard_c4 2 (by omega)] at hc; omega
        have hsp_bad := (isSplitPair_of_two_unbalanced hT.isLR hr2_pos hr2_lt
          hm_M_r2 hm_c42_r2 hne_M2 hu_WM hu2).1
        have hsp_r1' : IsSplitPair T.toGraph ((r - 2) + 1) (T.c4 1) (T.c4 T.a) := by
          convert hsp_r1 using 2; omega
        have heod := (equal_opposite_deg_diff hT.isLR hr2_pos hr2_lt hsp_bad hsp_r1'
          gc41_M g1_2' gc4a_M ga_2).1
        omega
    have hk_16 : T.k22 1 6 = false := by
      have e := (hT.first_symmetry.2 1 (by omega)).symm
      simp only [ha_eq3, hb_eq] at e
      exact e.trans hk_27
    have gW_c42 : classDeg T.toGraph W (T.c4 2) = some 1 := by
      have g1_2' : classDeg T.toGraph (T.c4 1) (T.c4 2) = some 1 := by
        simpa [ha_eq3, hb_eq, hk_27] using g1_2
      exact classDeg_union_left g1_2' ga_2
    have hr3_lt : (r - 3) + 1 < Fintype.card (LRVertex T) := by omega
    have hr3_add : (r - 3) + 1 = r - 2 := by omega
    obtain ⟨_, _, A'', B'', hsp_r2_raw, hA''m, hB''m, hdisj_AB, _, _, _⟩ :=
      splitClass_spec hT.isLR hr3_lt
    rw [hr3_add] at hsp_r2_raw hA''m hB''m
    have hsp_r1' : IsSplitPair T.toGraph ((r - 2) + 1) (T.c4 1) (T.c4 T.a) := by
      convert hsp_r1 using 2; omega
    obtain ⟨B₃, hB₃m, hB₃ne, hsp_MB₃⟩ : ∃ B₃ ∈ colorPartition T.toGraph (r - 2),
        B₃ ≠ M_exc ∧ IsSplitPair T.toGraph (r - 2) M_exc B₃ := by
      have hunb := ((lem_work_backwards hT.isLR hT.hcard_gt1 hr2_lt).2 hr2_pos hsp_r2_raw).1
      have hne_AB : A'' ≠ B'' := fun e ↦
        Finset.disjoint_left.1 hdisj_AB (nonempty_of_mem_colorPartition hA''m).choose_spec
          (e ▸ (nonempty_of_mem_colorPartition hA''m).choose_spec)
      rcases (hunb M_exc hm_M_r2).1 hu_WM with rfl | rfl
      · exact ⟨B'', hB''m, hne_AB.symm, hsp_r2_raw⟩
      · exact ⟨A'', hA''m, hne_AB, hsp_r2_raw.symm⟩
    have hu_WB₃ : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (r - 2) hr2_lt) B₃ :=
      (((lem_work_backwards hT.isLR hT.hcard_gt1 hr2_lt).2 hr2_pos hsp_MB₃).1 B₃ hB₃m).2
        (Or.inr rfl)
    have hB₃_cases : B₃ = W ∨ ∃ s₀ : Fin T.nS, B₃ = T.singSet s₀ := by
      have hIcc2 : Icc 2 (T.a - 1) = {2} := by rw [ha_eq3]; rfl
      rw [hπ_r2, hIcc2, image_singleton] at hB₃m
      simp only [mem_union, mem_image, mem_univ, true_and, mem_singleton] at hB₃m
      rcases hB₃m with ((⟨s₀, rfl⟩ | rfl) | rfl) | rfl
      · exact Or.inr ⟨s₀, rfl⟩
      · exfalso; rw [hCr2'] at hu_WB₃
        exact not_isBalancedWrt_of_isUnbalancedWrt hu_WB₃ (isBalancedWrt_of_classDeg_some gW_c42)
      · exact absurd rfl hB₃ne
      · exact Or.inl rfl
    have hi17 : T.intr 1 = T.intr 7 := by
      simpa [ha_eq3, hb_eq] using (hfn1 2 (by omega)).2.2.2.1
    have hi26 : T.intr 2 = T.intr 6 := by
      simpa [ha_eq3, hb_eq] using (hfn1 1 (by omega)).2.2.2.1
    have hsp26 : ∀ s, T.sp s 2 = T.sp s 6 := fun s ↦ by
      simpa [ha_eq3, hb_eq] using hsp_sym_h 1 le_rfl (by omega) s
    have hsp08 : ∀ s, T.sp s 0 = T.sp s 8 := fun s ↦ by
      simpa [hnP_eq, ha_eq3] using hsp_0n s
    have hc41_eq : T.c4 1 = T.pSet 2 ∪ T.pSet 6 := by simp [LRTemplate.c4_eq_union, ha_eq3, hb_eq]
    have hc42_eq : T.c4 2 = T.pSet 1 ∪ T.pSet 7 := by simp [LRTemplate.c4_eq_union, ha_eq3, hb_eq]
    have hc43_eq : T.c4 T.a = T.pSet 0 ∪ T.pSet 8 := by
      rw [hc4a_eq, show T.nP - 1 = 8 by omega]
    have hk48 : T.k22 4 8 = true := by simpa [ha_eq3, hnP_eq] using hk_a1n
    have hk84 : T.k22 8 4 = true := (T.k22_symm 8 4).trans hk48
    have hk8_other : ∀ j, j ≠ 4 → T.k22 8 j = false := fun j hne ↦ by
      cases b : T.k22 8 j
      · rfl
      · exact absurd (hT.k22_unique hmax b hk84) hne
    have hdisj_c41_c43 : Disjoint (T.c4 1) (T.c4 T.a) := by
      rw [hc41_eq, hc43_eq]
      exact disjoint_union_left.2
        ⟨disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩,
         disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩
    have gc41_c43 : classDeg T.toGraph (T.c4 1) (T.c4 T.a) = some 0 ∧
        classDeg T.toGraph (T.c4 T.a) (T.c4 1) = some 0 := by
      rw [hc41_eq, hc43_eq]
      have p20 := T.classDeg_pSet_k22 ha2 hab (i := 2) (j := 0)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have p28 := T.classDeg_pSet_k22 ha2 hab (i := 2) (j := 8)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have p60 := T.classDeg_pSet_k22 ha2 hab (i := 6) (j := 0)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have p68 := T.classDeg_pSet_k22 ha2 hab (i := 6) (j := 8)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have p02 := T.classDeg_pSet_k22 ha2 hab (i := 0) (j := 2)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have p06 := T.classDeg_pSet_k22 ha2 hab (i := 0) (j := 6)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have p82 := T.classDeg_pSet_k22 ha2 hab (i := 8) (j := 2)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have p86 := T.classDeg_pSet_k22 ha2 hab (i := 8) (j := 6)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [(hT.k22_zero_at_zero hmax 2).2, Bool.toNat_false, mul_zero] at p20
      rw [(hT.k22_zero_at_zero hmax 6).2, Bool.toNat_false, mul_zero] at p60
      rw [T.k22_symm, hk8_other 2 (by decide), Bool.toNat_false, mul_zero] at p28
      rw [T.k22_symm, hk8_other 6 (by decide), Bool.toNat_false, mul_zero] at p68
      rw [(hT.k22_zero_at_zero hmax 2).1, Bool.toNat_false, mul_zero] at p02
      rw [(hT.k22_zero_at_zero hmax 6).1, Bool.toNat_false, mul_zero] at p06
      rw [hk8_other 2 (by decide), Bool.toNat_false, mul_zero] at p82
      rw [hk8_other 6 (by decide), Bool.toNat_false, mul_zero] at p86
      exact ⟨classDeg_union_left
          (classDeg_union_right (T.pSet_disjoint (by omega)) p20 p28)
          (classDeg_union_right (T.pSet_disjoint (by omega)) p60 p68),
        classDeg_union_left
          (classDeg_union_right (T.pSet_disjoint (by omega)) p02 p06)
          (classDeg_union_right (T.pSet_disjoint (by omega)) p82 p86)⟩
    have gc41_W : classDeg T.toGraph (T.c4 1) W =
        some ((T.intr 2).toNat + 2 * (T.k22 2 6).toNat) := by
      have g_self := (hfn1 1 (by omega)).2.2.2.2.1
      simp only [ha_eq3, hb_eq, show ¬ (1 = 0 ∧ 5 = 3 + 1) by decide, ↓reduceIte] at g_self
      simpa using classDeg_union_right hdisj_c41_c43 g_self gc41_c43.1
    have gM_c42 : classDeg T.toGraph M_exc (T.c4 2) = some 0 := by
      rw [hc42_eq]
      have ga1 : classDeg T.toGraph (T.pSet (T.a + 1)) (T.pSet 1 ∪ T.pSet 7) = some 0 := by
        have g1 := T.classDeg_pSet_k22 ha2 hab (i := T.a + 1) (j := 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        have g2 := T.classDeg_pSet_k22 ha2 hab (i := T.a + 1) (j := 7)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [hk_a1_other 1 (by omega), Bool.toNat_false, mul_zero] at g1
        rw [hk_a1_other 7 (by omega), Bool.toNat_false, mul_zero] at g2
        exact classDeg_union_right (T.pSet_disjoint (by omega)) g1 g2
      have gc0 : classDeg T.toGraph (T.c4 0) (T.pSet 1 ∪ T.pSet 7) = some 0 := by
        simp only [LRTemplate.c4_eq_union]
        have a1 := T.classDeg_pSet_k22 ha2 hab (i := T.a) (j := 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        have a7 := T.classDeg_pSet_k22 ha2 hab (i := T.a) (j := 7)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        have b1 := T.classDeg_pSet_k22 ha2 hab (i := T.b) (j := 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        have b7 := T.classDeg_pSet_k22 ha2 hab (i := T.b) (j := 7)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [(hT.k22_zero_at_a hmax 1).1, Bool.toNat_false, mul_zero] at a1
        rw [(hT.k22_zero_at_a hmax 7).1, Bool.toNat_false, mul_zero] at a7
        rw [(hT.k22_zero_at_b_of_ell_pos hmax (by omega) 1).1, Bool.toNat_false, mul_zero] at b1
        rw [(hT.k22_zero_at_b_of_ell_pos hmax (by omega) 7).1, Bool.toNat_false, mul_zero] at b7
        exact classDeg_union_left
          (classDeg_union_right (T.pSet_disjoint (by omega)) a1 a7)
          (classDeg_union_right (T.pSet_disjoint (by omega)) b1 b7)
      exact classDeg_union_left gc0 ga1
    have hsp_zero_of_eq : ∀ s : Fin T.nS, T.sp s 2 = T.sp s 0 →
        T.sp s 0 = false ∧ T.sp s 2 = false ∧ T.sp s 6 = false ∧ T.sp s 8 = false := by
      intro s heq
      have h0f : T.sp s 0 = false := by
        cases b : T.sp s 0
        · rfl
        · exfalso
          have s2 : T.sp s 2 = true := heq.trans b
          have s6 : T.sp s 6 = true := (hsp26 s).symm.trans s2
          obtain ⟨_, ho, _⟩ := hT.sing_full_of_two_pairs hmax (by decide) b s2
          have := ho 6 (by decide) (by decide)
          rw [s6] at this; cases this
      have h2f := heq.trans h0f
      exact ⟨h0f, h2f, (hsp26 s).symm.trans h2f, (hsp08 s).symm.trans h0f⟩
    rcases hB₃_cases with rfl | ⟨s₀, rfl⟩
    · have hdeg_W4 : ∀ x ∈ W, T.toGraph.degree x = 4 := by
        rcases isSplitPair_dichotomy hT.isLR (by omega)
            (by omega : r - 2 < Fintype.card (LRVertex T)) hsp_MB₃ with
          ⟨hr1, _⟩ | ⟨_, _, hsame⟩
        · omega
        · obtain ⟨x₀, hx₀⟩ := T.pSet_nonempty (m := T.a) (by omega)
          have hx₀M : x₀ ∈ M_exc := mem_union_left _ (mem_union_left _ hx₀)
          exact fun x hx ↦ (hsame x (mem_union_right _ hx) x₀ (mem_union_left _ hx₀M)).trans
            (hdeg_M x₀ hx₀M)
      obtain ⟨_, _, hdisj_MW, hCr3, hπ_r3⟩ :=
        splitClass_eq_union_of_isSplitPair hT.isLR hr3_lt (hr3_add.symm ▸ hsp_MB₃)
      rw [Nat.add_sub_cancel, hr3_add] at hπ_r3
      have hCr3' : splitClass hT.isLR (r - 3) hr3_lt = M_exc ∪ W := by convert hCr3 using 2; omega
      have hsp_W_f : ∀ s : Fin T.nS,
          T.sp s 0 = false ∧ T.sp s 2 = false ∧ T.sp s 6 = false ∧ T.sp s 8 = false := by
        intro s
        have hs_r3 : T.singSet s ∈ colorPartition T.toGraph (r - 3) := by
          rw [hπ_r3, hπ_r2]
          refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
          · have hc := congrArg Finset.card e; rw [T.card_singSet, hcard_W] at hc; omega
          · have hc := congrArg Finset.card e; rw [T.card_singSet, hcard_M] at hc; omega
          · exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
              mem_image.2 ⟨s, mem_univ s, rfl⟩
        have hbal := isBalancedWrt_of_mem_succ (hr3_add.symm ▸ hm_W_r2) hs_r3
        have he := eq_of_isBalancedWrt_of_subsets hbal
          (by dsimp [W]; rw [hc41_eq]; exact subset_union_left.trans subset_union_left)
          (by dsimp [W]; rw [hc43_eq]; exact subset_union_left.trans subset_union_right)
          (T.classDeg_pSet_singSet ha2 hab (i := 2) (by omega) s).1
          (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s).1
        exact hsp_zero_of_eq s (by
          cases b1 : T.sp s 2 <;> cases b2 : T.sp s 0 <;> simp [b1, b2] at he ⊢)
      have hp0_4 : T.pairDegVal 0 = 4 := by
        obtain ⟨x, hx⟩ := T.pSet_nonempty (m := 0) (by omega)
        exact (T.degree_of_mem_pSet ha2 hab hb (by omega) hx).symm.trans
          (hdeg_W4 x (mem_union_right _ (hc43_eq ▸ mem_union_left _ hx)))
      have hp8_4 : T.pairDegVal 8 = 4 := by
        obtain ⟨x, hx⟩ := T.pSet_nonempty (m := 8) (by omega)
        exact (T.degree_of_mem_pSet ha2 hab hb (by omega) hx).symm.trans
          (hdeg_W4 x (mem_union_right _ (hc43_eq ▸ mem_union_right _ hx)))
      simp only [LRTemplate.pairDegVal_eq_sum] at hp0_4 hp8_4
      simp only [Nat.lt_irrefl, show 0 + 1 < T.nP by omega, ↓reduceIte,
        (T.k22Count_eq_zero_iff 0).2 (fun j ↦ (hT.k22_zero_at_zero hmax j).1),
        (T.spCount_eq_zero_iff 0).2 (fun s ↦ (hsp_W_f s).1)] at hp0_4
      have hi0 : T.intr 0 = true := by cases b : T.intr 0 <;> simp [b] at hp0_4 ⊢
      have hkc8_eq1 : T.k22Count 8 = 1 := by
        have := (T.one_le_k22Count_of_k22 hk84).1
        have := hT.k22Count_le_one hmax 8; omega
      simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show ¬ (8 + 1 < T.nP) by omega, ↓reduceIte,
        show 8 ≠ T.a by omega, show 8 ≠ T.b by omega, or_self,
        hkc8_eq1, (T.spCount_eq_zero_iff 8).2 (fun s ↦ (hsp_W_f s).2.2.2)] at hp8_4
      have hi8 : T.intr 8 = true := by cases b : T.intr 8 <;> simp [b] at hp8_4 ⊢
      have gc4a_W : classDeg T.toGraph (T.c4 T.a) W = some 1 := by
        have gc4a_self : classDeg T.toGraph (T.c4 T.a) (T.c4 T.a) = some 1 := by
          rw [hc43_eq]
          have p08 := T.classDeg_pSet_k22 ha2 hab (i := 0) (j := 8)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          have p80 := T.classDeg_pSet_k22 ha2 hab (i := 8) (j := 0)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [(hT.k22_zero_at_zero hmax 8).1, Bool.toNat_false, mul_zero] at p08
          rw [(hT.k22_zero_at_zero hmax 8).2, Bool.toNat_false, mul_zero] at p80
          have g0 : classDeg T.toGraph (T.pSet 0) (T.pSet 0 ∪ T.pSet 8) = some 1 := by
            simpa [hi0] using classDeg_union_right (T.pSet_disjoint (by omega))
              (T.classDeg_pSet_self ha2 hab (by omega)) p08
          have g8 : classDeg T.toGraph (T.pSet 8) (T.pSet 0 ∪ T.pSet 8) = some 1 := by
            simpa [hi8] using classDeg_union_right (T.pSet_disjoint (by omega))
              p80 (T.classDeg_pSet_self ha2 hab (by omega))
          exact classDeg_union_left g0 g8
        simpa using classDeg_union_right hdisj_c41_c43 gc41_c43.2 gc4a_self
      have heod := (equal_opposite_deg_diff hT.isLR hr2_pos hr2_lt hsp_MB₃ hsp_r1'
        gc41_M gc41_W gc4a_M gc4a_W).1
      have hk26 : T.k22 2 6 = true := by
        cases b1 : T.intr 2 <;> cases b2 : T.k22 2 6 <;> simp [b1, b2] at heod ⊢
      have hi2 : T.intr 2 = false := (hT.interior_of_k22_eq_true hmax (by omega) (by omega) hk26).1
      have hi6 : T.intr 6 = false := hi26.symm.trans hi2
      by_cases hnS0 : T.nS = 0
      · have hkc1_0 : T.k22 1 7 = false := by
          cases b : T.k22 1 7
          · rfl
          · exfalso
            obtain ⟨_, _, _, _, hd1_4⟩ := hT.interior_of_k22_eq_true hmax (by omega) (by omega) b
            obtain ⟨_, _, _, _, hd7_4⟩ :=
              hT.interior_of_k22_eq_true hmax (by omega) (by omega) ((T.k22_symm 7 1).trans b)
            refine hnot_all4 fun i hi ↦ ?_
            obtain ⟨xi, hxi⟩ := T.pSet_nonempty hi
            rw [← T.degree_of_mem_pSet ha2 hab hb hi hxi]
            have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
              omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hdeg_W4 xi (mem_union_right _ (hc43_eq ▸ mem_union_left _ hxi))
            · exact (T.degree_of_mem_pSet ha2 hab hb hi hxi).trans hd1_4
            · exact hdeg_W4 xi (mem_union_left _ (hc41_eq ▸ mem_union_left _ hxi))
            · exact hdeg_M xi (mem_union_left _
        (by simp only [LRTemplate.c4_eq_union]; rw [ha_eq3]; exact mem_union_left _ hxi))
            · exact hdeg_M xi (mem_union_right _ (by simpa [ha_eq3] using hxi))
            · exact hdeg_M xi (mem_union_left _
                (by simp only [LRTemplate.c4_eq_union]; rw [hb_eq,
                  ha_eq3]; exact mem_union_right _ hxi))
            · exact hdeg_W4 xi (mem_union_left _ (hc41_eq ▸ mem_union_right _ hxi))
            · exact (T.degree_of_mem_pSet ha2 hab hb hi hxi).trans hd7_4
            · exact hdeg_W4 xi (mem_union_right _ (hc43_eq ▸ mem_union_right _ hxi))
        have hk_all_14 : ∀ i < 9, ∀ j < 9,
            ¬ ((i ≤ j + 1 ∧ j ≤ i + 1) ∨ (i = 0 ∧ (j = 3 ∨ j = 5)) ∨ (j = 0 ∧ (i = 3 ∨ i = 5))) →
            T.k22 i j = decide ((i, j) ∈ [(2, 6), (4, 8)] ∨ (j, i) ∈ [(2, 6), (4, 8)]) := by
          intro i hi j hj hcl
          have hk62 : T.k22 6 2 = true := (T.k22_symm 6 2).trans hk26
          by_cases he : (i = 2 ∧ j = 6) ∨ (i = 6 ∧ j = 2) ∨ (i = 4 ∧ j = 8) ∨ (i = 8 ∧ j = 4)
          · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp [hk26, hk62, hk48, hk84]
          · have hkf : T.k22 i j = false := by
              have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
                omega
              rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact (hT.k22_zero_at_zero hmax j).1
              · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by
                  omega
                rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · exact by simpa [ha_eq3] using (hT.k22_zero_at_a hmax 1).2
                · exact (T.k22_symm 1 4).trans (by simpa [ha_eq3] using hk_a1_other 1 (by omega))
                · exact by simpa [hb_eq, ha_eq3] using
                    (hT.k22_zero_at_b_of_ell_pos hmax (by omega) 1).2
                · exact hk_16
                · exact hkc1_0
                · exact hk_18
              · cases b : T.k22 2 j
                · rfl
                · exact absurd (hT.k22_unique hmax b hk26) (by omega)
              · exact by simpa [ha_eq3] using (hT.k22_zero_at_a hmax j).1
              · exact by simpa [ha_eq3] using hk_a1_other j (by omega)
              · exact by simpa [hb_eq, ha_eq3] using
                  (hT.k22_zero_at_b_of_ell_pos hmax (by omega) j).1
              · cases b : T.k22 6 j
                · rfl
                · exact absurd (hT.k22_unique hmax b hk62) (by omega)
              · rw [T.k22_symm]
                have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by
                  omega
                rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact hk_07
                · exact hkc1_0
                · exact hk_27
                · exact by simpa [ha_eq3] using (hT.k22_zero_at_a hmax 7).1
                · exact by simpa [ha_eq3] using hk_a1_other 7 (by omega)
                · exact by simpa [hb_eq, ha_eq3] using
                    (hT.k22_zero_at_b_of_ell_pos hmax (by omega) 7).1
                · omega
                · omega
                · omega
              · exact hk8_other j (by omega)
            rw [hkf]; symm; rw [decide_eq_false_iff_not]; simp; omega
        cases hi1_b : T.intr 1
        · have hi7 : T.intr 7 = false := hi17.symm.trans hi1_b
          refine IsClassifiedMax4.of_sporadic24 14 (by decide) ?_
          simp only [sporadicDeg24_eq_cases]
          exact T.iso_mkLRTemplate (by omega) ha_eq3 (by omega) (finCongr hnS0)
            (fun i hi ↦ by
              have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
                omega
              rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · simp [hi0]
              · simp [hi1_b]
              · simp [hi2]
              · simpa [ha_eq3] using hintr_ab.1
              · simpa [ha_eq3] using hi_a1
              · simpa [hb_eq, ha_eq3] using hintr_ab.2
              · simp [hi6]
              · simp [hi7]
              · simp [hi8])
            hk_all_14
            (fun s ↦ by exfalso; have := s.2; omega)
            (fun s₁ ↦ by exfalso; have := s₁.2; omega)
        · have hi7 : T.intr 7 = true := hi17.symm.trans hi1_b
          refine IsClassifiedMax4.of_sporadic34 13 (by decide) ?_
          simp only [sporadicDeg34_eq_cases]
          exact T.iso_mkLRTemplate (by omega) ha_eq3 (by omega) (finCongr hnS0)
            (fun i hi ↦ by
              have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
                omega
              rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · simp [hi0]
              · simp [hi1_b]
              · simp [hi2]
              · simpa [ha_eq3] using hintr_ab.1
              · simpa [ha_eq3] using hi_a1
              · simpa [hb_eq, ha_eq3] using hintr_ab.2
              · simp [hi6]
              · simp [hi7]
              · simp [hi8])
            hk_all_14
            (fun s ↦ by exfalso; have := s.2; omega)
            (fun s₁ ↦ by exfalso; have := s₁.2; omega)
      · exfalso
        have hm_MW_r3 : M_exc ∪ W ∈ colorPartition T.toGraph (r - 3) := by
          rw [hπ_r3]; exact mem_insert_self _ _
        have hm_c42_r3 : T.c4 2 ∈ colorPartition T.toGraph (r - 3) := by
          rw [hπ_r3]
          refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hm_c42_r2⟩⟩)
          · have hc := congrArg Finset.card e; rw [hcard_c4 2 (by omega), hcard_W] at hc; omega
          · have hc := congrArg Finset.card e; rw [hcard_c4 2 (by omega), hcard_M] at hc; omega
        exact exceptional_a3_no_extra_sing hT ha_eq3 hb_eq hnP_eq hnot_all4 hdeg_M hdeg_W4
          gW_c42 Subset.rfl ((T.pSet_nonempty (m := T.a) (by omega)).mono
            (subset_union_left.trans subset_union_left)) hdisj_MW hdeg_M gM_c42
          (by omega) hr3_lt hCr3' hm_MW_r3 hm_c42_r3 (fun C hC hn1 hn2 ↦ by
            rw [hπ_r3, mem_insert] at hC
            rcases hC with rfl | hCe
            · exact absurd rfl hn1
            · have hC2 := mem_erase.1 (mem_erase.1 hCe).2
              have hIcc2 : Icc 2 (T.a - 1) = {2} := by rw [ha_eq3]; rfl
              have hCm := hC2.2; rw [hπ_r2, hIcc2, image_singleton] at hCm
              simp only [mem_union, mem_image, mem_univ, true_and, mem_singleton] at hCm
              rcases hCm with ((⟨s, rfl⟩ | rfl) | rfl) | rfl
              · refine ⟨classDeg_union_left
                  (classDeg_union_left
                    (by simpa [(hsp_ab s).1] using
                      (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s).1)
                    (by simpa [(hsp_ab s).2] using
                      (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s).1))
                  (by simpa [hsp_a1 s] using
                    (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s).1), ?_⟩
                rw [show T.c4 1 ∪ T.c4 T.a = (T.pSet 2 ∪ T.pSet 6) ∪ (T.pSet 0 ∪ T.pSet 8) by
                  rw [hc41_eq, hc43_eq]]
                exact classDeg_union_left
                  (classDeg_union_left
                    (by simpa [(hsp_W_f s).2.1] using
                      (T.classDeg_pSet_singSet ha2 hab (i := 2) (by omega) s).1)
                    (by simpa [(hsp_W_f s).2.2.1] using
                      (T.classDeg_pSet_singSet ha2 hab (i := 6) (by omega) s).1))
                  (classDeg_union_left
                    (by simpa [(hsp_W_f s).1] using
                      (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s).1)
                    (by simpa [(hsp_W_f s).2.2.2] using
                      (T.classDeg_pSet_singSet ha2 hab (i := 8) (by omega) s).1))
              · exact absurd rfl hn2
              · exact absurd rfl hC2.1
              · exact absurd rfl (mem_erase.1 hCe).1)
    · exact classify_exceptional_a3_sing hT hmax ha_eq3 hb_eq hnP_eq hi_a1 hsp_a1 hsp_ab hintr_ab
        hnot_all4 hi17 hi26 hsp26 hsp08 hk_a1_other hk48 hk84 hk8_other hk_07 hk_18 hk_27 hk_16
        hsp_zero_of_eq hdeg_M gc41_M gc4a_M gp_a1_c41 gpa1_c4a gW_c42 gM_c42 hr_val hr_lt hπ_r2
        hsp_r1' hsp_MB₃

end Papers.arxiv_2510_20802
