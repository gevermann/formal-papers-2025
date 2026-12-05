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

public import Papers.arxiv_2510_20802.MaxDegreeFourDLLayout4Consec

/-!
# Section 5 Case `d = ℓ`, Lemma 5.8 Layout 4, `b = a + 2, ℓ' = 0` (`MaxDegreeFourDLLayout4Mid0`)

This module formalizes the `b = a + 2, E.lp = 0, E.t = 1` impossibility branch of **Lemma 5.8,
Layout 4** (`main.tex:1251-1263`, Figure 7d) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DLLayout4Mid0

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

include hmax in
private lemma lem_d_eq_l_layout4_mid0_d4 (hd : E.d = T.ell) (hb2 : T.b = T.a + 2)
    (ha_3 : T.a = 3) (_hb_5 : T.b = 5) (hnP7 : T.nP = 7)
    {sq : Fin T.nS} (hsp_sq6 : T.sp sq 6 = true)
    (hsp_sq_other : ∀ i < 7, i ≠ 1 → i ≠ 6 → T.sp sq i = false)
    (hk14_sp4 : T.k22 1 4 = false ∧ T.sp sq 4 = false)
    (hkc_all7 : ∀ i < 7, ∀ j < 7, T.k22 i j = false)
    (hM1_bal_sing : ∀ s : Fin T.nS, s ≠ sq → T.sp s 1 = T.singEdge sq s)
    (hsp_singAtQ_U1 : ∀ s : Fin T.nS, s ≠ sq →
      T.sp s 0 = false ∧ T.sp s 2 = false ∧ T.sp s 3 = false ∧ T.sp s 5 = false ∧ T.sp s 6 = false)
    (hU1_no_sing : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∉ T.c4 0 ∪ E.chainClass 0)
    (hdisj_MM1 : Disjoint (T.pSet 4) (T.pSet 1 ∪ T.singSet sq))
    (hdisj_U1D0 : Disjoint (T.c4 0 ∪ E.chainClass 0) (T.pSet 4 ∪ (T.pSet 1 ∪ T.singSet sq)))
    (gM_U1 : classDeg T.toGraph (T.pSet 4) (T.c4 0 ∪ E.chainClass 0) = some 2)
    (gM1_U1 : classDeg T.toGraph (T.pSet 1 ∪ T.singSet sq) (T.c4 0 ∪ E.chainClass 0) = some 2)
    (gM_M1 : classDeg T.toGraph (T.pSet 4) (T.pSet 1 ∪ T.singSet sq) = some 0 ∧
      classDeg T.toGraph (T.pSet 1 ∪ T.singSet sq) (T.pSet 4) = some 0)
    (gM_D0 : classDeg T.toGraph (T.pSet 4) (T.pSet 4 ∪ (T.pSet 1 ∪ T.singSet sq)) =
      some (T.intr 4).toNat)
    (gM_s : ∀ s : Fin T.nS, classDeg T.toGraph (T.pSet 4) (T.singSet s) = some (T.sp s 4).toNat)
    (gM1_s : ∀ s : Fin T.nS, s ≠ sq →
      classDeg T.toGraph (T.pSet 1 ∪ T.singSet sq) (T.singSet s) = some (T.singEdge sq s).toNat)
    (hj2_pos : 0 < E.q - T.ell - 2) (hj2_lt : (E.q - T.ell - 2) + 1 < Fintype.card (LRVertex T))
    (hU1_mem_j2 : T.c4 0 ∪ E.chainClass 0 ∈ colorPartition T.toGraph (E.q - T.ell - 2))
    (hD0_mem_j2 : T.pSet 4 ∪ (T.pSet 1 ∪ T.singSet sq) ∈ colorPartition T.toGraph (E.q - T.ell - 2))
    (hD0_ne_U1 : T.pSet 4 ∪ (T.pSet 1 ∪ T.singSet sq) ≠ T.c4 0 ∪ E.chainClass 0)
    (hsing_mem_j2 : ∀ s : Fin T.nS, s ≠ sq →
      T.singSet s ∈ colorPartition T.toGraph (E.q - T.ell - 2))
    (hsing_ne_U1 : ∀ s : Fin T.nS, T.singSet s ≠ T.c4 0 ∪ E.chainClass 0)
    (hsing_ne_D0 : ∀ s : Fin T.nS, T.singSet s ≠ T.pSet 4 ∪ (T.pSet 1 ∪ T.singSet sq))
    (hsub_D0 : T.pSet 4 ⊆ splitClass hT.isLR (E.q - T.ell - 2) hj2_lt ∧
      T.pSet 1 ∪ T.singSet sq ⊆ splitClass hT.isLR (E.q - T.ell - 2) hj2_lt)
    (hdeg_D0 : ∀ x ∈ T.pSet 4 ∪ (T.pSet 1 ∪ T.singSet sq), T.toGraph.degree x = 4) :
    False := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨_, _, _, _, _, _, _, hchain0, _, _⟩ := E.d_eq_ell_setup hd
  let j₀ := E.q - T.ell
  let U₁ := T.c4 0 ∪ E.chainClass 0
  let M1 := T.pSet 1 ∪ T.singSet sq
  let D₀ := T.pSet 4 ∪ M1
  obtain ⟨x4, hx4⟩ := T.pSet_nonempty (m := 4) (by omega)
  have hd4 := (hdeg_D0 x4 (mem_union_left _ hx4)).symm.trans
    (T.degree_of_mem_pSet ha2 hab hb (by omega) hx4)
  simp only [LRTemplate.pairDegVal_eq_sum] at hd4
  simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 4 + 1 < T.nP by omega, ↓reduceIte,
    show 4 ≠ T.a by omega, show 4 ≠ T.b by omega, or_self,
    (T.k22Count_eq_zero_iff 4).2 (fun j ↦ by
      by_cases hj : j < 7
      · exact hkc_all7 4 (by decide) j hj
      · simp [LRTemplate.k22_eq_dite, show ¬ (j < T.nP) by omega])] at hd4
  cases hsp1 : T.sp sq 1
  · have hspc_sq1 : T.singPairCount sq = 1 := by
      have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {6} := by
        ext i; simp only [mem_filter, mem_range, mem_singleton]
        refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_sq6⟩⟩
        by_contra h6; by_cases h1 : i = 1
        · rw [h1, hsp1] at hs; cases hs
        · rw [hsp_sq_other i (by omega) h1 h6] at hs; cases hs
      simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
    have hss_sq2 : T.singSingCount sq = 2 := by
      have := T.degree_sing_eq ha2 hab sq
      have := hdeg_D0 (.inr sq) (mem_union_right _ (mem_union_right _ (mem_singleton_self _)))
      omega
    obtain ⟨t₁, t₂, ht₁, ht₂, ht12⟩ := one_lt_card_iff.1 (by
      simp only [LRTemplate.singSingCount_eq_card] at hss_sq2; omega :
      1 < (univ.filter (fun s : Fin T.nS ↦ T.singEdge sq s)).card)
    have ht_ok : ∀ t, T.singEdge sq t = true → t ≠ sq ∧ T.sp t 4 = false := fun t hse ↦ by
      have hnq : t ≠ sq := fun e ↦ by rw [e, T.singEdge_irrefl] at hse; cases hse
      have ht1 : T.sp t 1 = true := (hM1_bal_sing t hnq).trans hse
      refine ⟨hnq, ?_⟩
      cases b : T.sp t 4
      · rfl
      · exfalso
        have := (hT.sing_full_of_two_pairs hmax (by decide : (1 : ℕ) ≠ 4) ht1 b).2.2 sq
        rw [T.singEdge_symm, hse] at this; cases this
    obtain ⟨ht1_sq, ht1_4⟩ := ht_ok t₁ (mem_filter.1 ht₁).2
    obtain ⟨ht2_sq, ht2_4⟩ := ht_ok t₂ (mem_filter.1 ht₂).2
    have hspc4_pos : 1 ≤ T.spCount 4 := by
      cases b : T.intr 4 <;> simp [b] at hd4 <;> omega
    obtain ⟨s₄, hs₄⟩ := card_pos.1 (by
      simp only [LRTemplate.spCount_eq_card] at hspc4_pos; omega :
      0 < (univ.filter (fun s : Fin T.nS ↦ T.sp s 4)).card)
    have hsp_s4_4 : T.sp s₄ 4 = true := (mem_filter.1 hs₄).2
    have hs4_sq : s₄ ≠ sq := fun e ↦ by rw [e, hk14_sp4.2] at hsp_s4_4; cases hsp_s4_4
    have hs4_t1 : s₄ ≠ t₁ := fun e ↦ by rw [e, ht1_4] at hsp_s4_4; cases hsp_s4_4
    have hs4_t2 : s₄ ≠ t₂ := fun e ↦ by rw [e, ht2_4] at hsp_s4_4; cases hsp_s4_4
    have hse_sq_s4 : T.singEdge sq s₄ = false := by
      cases b : T.singEdge sq s₄
      · rfl
      · exact absurd ((ht_ok s₄ b).2.symm.trans hsp_s4_4) (by decide)
    have hu1 := isUnbalancedWrt_of_subsets hsub_D0.1 hsub_D0.2
      (by simpa [ht1_4] using gM_s t₁)
      (by simpa [(mem_filter.1 ht₁).2] using gM1_s t₁ ht1_sq) (by decide)
    have hu2 := isUnbalancedWrt_of_subsets hsub_D0.1 hsub_D0.2
      (by simpa [ht2_4] using gM_s t₂)
      (by simpa [(mem_filter.1 ht₂).2] using gM1_s t₂ ht2_sq) (by decide)
    have hu3 := isUnbalancedWrt_of_subsets hsub_D0.1 hsub_D0.2
      (by simpa [hsp_s4_4] using gM_s s₄)
      (by simpa [hse_sq_s4] using gM1_s s₄ hs4_sq) (by decide)
    exact not_three_unbalanced hT.isLR hj2_pos hj2_lt
      (hsing_mem_j2 t₁ ht1_sq) (hsing_mem_j2 t₂ ht2_sq) (hsing_mem_j2 s₄ hs4_sq)
      (fun e ↦ ht12 (T.singSet_inj e)) (fun e ↦ hs4_t1.symm (T.singSet_inj e))
      (fun e ↦ hs4_t2.symm (T.singSet_inj e)) hu1 hu2 hu3
  · obtain ⟨_, _, hse_sq0⟩ :=
      hT.sing_full_of_two_pairs hmax (by decide : (1 : ℕ) ≠ 6) hsp1 hsp_sq6
    have hsp_p1_o : ∀ s : Fin T.nS, s ≠ sq → T.sp s 1 = false := fun s hne ↦
      (hM1_bal_sing s hne).trans (hse_sq0 s)
    have hspc1_1 : T.spCount 1 = 1 := by
      have f : univ.filter (fun s : Fin T.nS ↦ T.sp s 1) = {sq} :=
        eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp1⟩, fun s hs ↦ by
          by_contra hne; simp [hsp_p1_o s hne] at hs⟩
      simp only [LRTemplate.spCount_eq_card]; rw [f, card_singleton]
    have hi1 : T.intr 1 = true := by
      obtain ⟨x₁, hx₁⟩ := T.pSet_nonempty (m := 1) (by omega)
      have hd1 := (hdeg_D0 x₁ (mem_union_right _ (mem_union_left _ hx₁))).symm.trans
        (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₁)
      simp only [LRTemplate.pairDegVal_eq_sum] at hd1
      simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 1 + 1 < T.nP by omega, ↓reduceIte,
        show 1 ≠ T.a by omega, show 1 ≠ T.b by omega, or_self,
        hspc1_1, (T.k22Count_eq_zero_iff 1).2 (fun j ↦ by
          by_cases hj : j < 7
          · exact hkc_all7 1 (by decide) j hj
          · simp [LRTemplate.k22_eq_dite, show ¬ (j < T.nP) by omega])] at hd1
      cases b : T.intr 1 <;> simp [b] at hd1 ⊢
    have gM1_D0 : classDeg T.toGraph M1 D₀ = some 2 := by
      have gM1_self : classDeg T.toGraph M1 M1 = some 2 := by
        dsimp [M1]
        refine classDeg_union_left ?_ ?_
        · simpa [hi1, hsp1] using classDeg_union_right (T.pSet_disjoint_singSet 1 sq)
            (T.classDeg_pSet_self ha2 hab (i := 1) (by omega))
            (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) sq).1
        · have gss : classDeg T.toGraph (T.singSet sq) (T.singSet sq) = some 0 := by
            rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left, degInto_singleton]; simp
          simpa [hsp1] using classDeg_union_right (T.pSet_disjoint_singSet 1 sq)
            (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) sq).2 gss
      simpa [D₀] using classDeg_union_right hdisj_MM1 gM_M1.2 gM1_self
    have hu_D0 := isUnbalancedWrt_of_subsets hsub_D0.1 hsub_D0.2 gM_D0 gM1_D0
      (by cases T.intr 4 <;> decide)
    cases hi4 : T.intr 4
    · have hspc4_2 : T.spCount 4 = 2 := by simp [hi4] at hd4; omega
      obtain ⟨s₁, s₂, hs₁, hs₂, hs12⟩ := one_lt_card_iff.1 (by
        simp only [LRTemplate.spCount_eq_card] at hspc4_2; omega :
        1 < (univ.filter (fun s : Fin T.nS ↦ T.sp s 4)).card)
      have hsp1_4 : T.sp s₁ 4 = true := (mem_filter.1 hs₁).2
      have hsp2_4 : T.sp s₂ 4 = true := (mem_filter.1 hs₂).2
      have hs1_sq : s₁ ≠ sq := fun e ↦ by rw [e, hk14_sp4.2] at hsp1_4; cases hsp1_4
      have hs2_sq : s₂ ≠ sq := fun e ↦ by rw [e, hk14_sp4.2] at hsp2_4; cases hsp2_4
      have hu1 := isUnbalancedWrt_of_subsets hsub_D0.1 hsub_D0.2
        (by simpa [hsp1_4] using gM_s s₁) (by simpa [hse_sq0 s₁] using gM1_s s₁ hs1_sq)
        (by decide)
      have hu2 := isUnbalancedWrt_of_subsets hsub_D0.1 hsub_D0.2
        (by simpa [hsp2_4] using gM_s s₂) (by simpa [hse_sq0 s₂] using gM1_s s₂ hs2_sq)
        (by decide)
      exact not_three_unbalanced hT.isLR hj2_pos hj2_lt
        hD0_mem_j2 (hsing_mem_j2 s₁ hs1_sq) (hsing_mem_j2 s₂ hs2_sq)
        (hsing_ne_D0 s₁).symm (hsing_ne_D0 s₂).symm (fun e ↦ hs12 (T.singSet_inj e))
        hu_D0 hu1 hu2
    · have hspc4_1 : T.spCount 4 = 1 := by simp [hi4] at hd4; omega
      obtain ⟨s₄, hs₄⟩ := card_pos.1 (by
        simp only [LRTemplate.spCount_eq_card] at hspc4_1; omega :
        0 < (univ.filter (fun s : Fin T.nS ↦ T.sp s 4)).card)
      have hsp_s4_4 : T.sp s₄ 4 = true := (mem_filter.1 hs₄).2
      have hs4_sq : s₄ ≠ sq := fun e ↦ by rw [e, hk14_sp4.2] at hsp_s4_4; cases hsp_s4_4
      have hu_s4 := isUnbalancedWrt_of_subsets hsub_D0.1 hsub_D0.2
        (by simpa [hsp_s4_4] using gM_s s₄) (by simpa [hse_sq0 s₄] using gM1_s s₄ hs4_sq)
        (by decide)
      obtain ⟨hsp_j2, hCr_j3, hπ_j3⟩ := isSplitPair_of_two_unbalanced hT.isLR hj2_pos hj2_lt
        hD0_mem_j2 (hsing_mem_j2 s₄ hs4_sq) (hsing_ne_D0 s₄).symm hu_D0 hu_s4
      have hdeg_s4_4 : T.toGraph.degree (.inr s₄) = 4 := by
        rcases isSplitPair_dichotomy hT.isLR hj2_pos
            (by dsimp [j₀]; omega : j₀ - 2 < Fintype.card (LRVertex T)) hsp_j2 with
          ⟨_, huniv, _⟩ | ⟨_, _, hsame⟩
        · exfalso
          obtain ⟨x₀, hx₀⟩ := E.chainClass_nonempty (m := 0) (Nat.zero_le _)
          have hm : x₀ ∈ D₀ ∪ T.singSet s₄ := huniv ▸ mem_univ x₀
          rcases mem_union.1 hm with hD | hs
          · exact Finset.disjoint_left.1 hdisj_U1D0 (mem_union_right _ hx₀) hD
          · exact hU1_no_sing s₄ (mem_singleton.1 hs ▸ mem_union_right _ hx₀)
        · exact (hsame (.inr s₄) (mem_union_right _ (mem_singleton_self _))
            (.inr sq) (mem_union_left _ (mem_union_right _ (mem_union_right _
              (mem_singleton_self _))))).trans
            (hdeg_D0 (.inr sq) (mem_union_right _ (mem_union_right _ (mem_singleton_self _))))
      have hspc_s4_1 : T.singPairCount s₄ = 1 := by
        have f : (range T.nP).filter (fun i ↦ T.sp s₄ i) = {4} := by
          ext i; simp only [mem_filter, mem_range, mem_singleton]
          refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_s4_4⟩⟩
          have ho := hsp_singAtQ_U1 s₄ hs4_sq
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [ho.1] at hs; cases hs
          · rw [hsp_p1_o s₄ hs4_sq] at hs; cases hs
          · rw [ho.2.1] at hs; cases hs
          · rw [ho.2.2.1] at hs; cases hs
          · rfl
          · rw [ho.2.2.2.1] at hs; cases hs
          · rw [ho.2.2.2.2] at hs; cases hs
        simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
      have hss_s4_2 : T.singSingCount s₄ = 2 := by have := T.degree_sing_eq ha2 hab s₄; omega
      obtain ⟨u₁, u₂, hu₁, hu₂, hu12⟩ := one_lt_card_iff.1 (by
        simp only [LRTemplate.singSingCount_eq_card] at hss_s4_2; omega :
        1 < (univ.filter (fun u : Fin T.nS ↦ T.singEdge s₄ u)).card)
      have hu_ok : ∀ u, T.singEdge s₄ u = true → u ≠ sq ∧ u ≠ s₄ ∧ T.sp u 4 = false :=
        fun u hse ↦ by
        have hnq : u ≠ sq := fun e ↦ by rw [e, T.singEdge_symm, hse_sq0 s₄] at hse; cases hse
        have hn4 : u ≠ s₄ := fun e ↦ by rw [e, T.singEdge_irrefl] at hse; cases hse
        refine ⟨hnq, hn4, ?_⟩
        cases b : T.sp u 4
        · rfl
        · exact absurd (T.eq_of_spCount_eq_one hspc4_1 b hsp_s4_4) hn4
      obtain ⟨hu1_sq, hu1_s4, hu1_4⟩ := hu_ok u₁ (mem_filter.1 hu₁).2
      obtain ⟨hu2_sq, hu2_s4, hu2_4⟩ := hu_ok u₂ (mem_filter.1 hu₂).2
      have hj3_lt : (j₀ - 3) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
      have hCr_j3' : splitClass hT.isLR (j₀ - 3) hj3_lt = D₀ ∪ T.singSet s₄ := by
        convert hCr_j3 using 2
      have hπ_j3' : colorPartition T.toGraph (j₀ - 3) =
          insert (D₀ ∪ T.singSet s₄)
            (((colorPartition T.toGraph (j₀ - 2)).erase D₀).erase (T.singSet s₄)) := by
        rw [show j₀ - 2 - 1 = j₀ - 3 from rfl] at hπ_j3; exact hπ_j3
      have hU1_mem_j3 : U₁ ∈ colorPartition T.toGraph (j₀ - 3) := by
        rw [hπ_j3']; exact mem_insert_of_mem (mem_erase.2 ⟨(hsing_ne_U1 s₄).symm,
          mem_erase.2 ⟨hD0_ne_U1.symm, hU1_mem_j2⟩⟩)
      have hu_mem_j3 : ∀ u : Fin T.nS, u ≠ sq → u ≠ s₄ →
          T.singSet u ∈ colorPartition T.toGraph (j₀ - 3) := fun u h1 h2 ↦ by
        rw [hπ_j3']; exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ h2 (T.singSet_inj e),
          mem_erase.2 ⟨hsing_ne_D0 u, hsing_mem_j2 u h1⟩⟩)
      have hj3_pos : 0 < j₀ - 3 := by
        by_contra h0
        have hsub2 : ({U₁, T.singSet u₁} : Finset _) ⊆ colorPartition T.toGraph (j₀ - 3) := by
          intro X hX; rcases mem_insert.1 hX with rfl | hX'
          · exact hU1_mem_j3
          · rw [mem_singleton.1 hX']; exact hu_mem_j3 u₁ hu1_sq hu1_s4
        have hle := card_le_card hsub2
        rw [card_pair (hsing_ne_U1 u₁).symm, show j₀ - 3 = 0 by omega,
          card_colorPartition_eq hT.isLR (by omega : 0 < Fintype.card (LRVertex T))] at hle
        omega
      have hsub_Ds : D₀ ⊆ splitClass hT.isLR (j₀ - 3) hj3_lt ∧
          T.singSet s₄ ⊆ splitClass hT.isLR (j₀ - 3) hj3_lt := by
        rw [hCr_j3']; exact ⟨subset_union_left, subset_union_right⟩
      have gs4_U1 : classDeg T.toGraph (T.singSet s₄) U₁ = some 0 := by
        refine classDeg_eq_some_iff.2 ⟨singleton_nonempty _, fun x hx ↦ ?_⟩
        rw [mem_singleton.1 hx]
        have hU := hsp_singAtQ_U1 s₄ hs4_sq
        rw [degInto_eq_card_inter, card_eq_zero, eq_empty_iff_forall_notMem]
        intro w hw; obtain ⟨hadj, hwU⟩ := mem_inter.1 hw
        rw [T.toGraph.mem_neighborFinset] at hadj
        have hwU' := hwU
        rw [show U₁ = T.c4 0 ∪ (T.pSet 0 ∪ T.c4 1) by simp [U₁, hchain0]] at hwU
        rcases w with ⟨i, β⟩ | s'
        · rw [T.toGraph_adj_iff ha2 hab] at hadj; simp only [LRTemplate.adjBool_eq_match] at hadj
          have hsp_i : T.sp s₄ i.1 = true := by simp [LRTemplate.sp_eq_dite, i.2, hadj]
          have hi_in : i.1 = 0 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 5 ∨ i.1 = 6 := by
            have hp_eq : ∀ m, (.inl (i, β) : LRVertex T) ∈ T.pSet m → i.1 = m := fun m hm ↦ by
              simp only [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at hm
              split_ifs at hm
              · simp only [mem_insert, mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at hm
                rcases hm with ⟨h, _⟩ | ⟨h, _⟩ <;> exact congrArg Fin.val h
              · simp at hm
            simp only [LRTemplate.c4_eq_union, mem_union] at hwU
            rcases hwU with (h | h) | (h | h | h) <;> (have := hp_eq _ h; omega)
          rcases hi_in with h | h | h | h | h <;> rw [h] at hsp_i <;> simp [hU] at hsp_i
        · exact hU1_no_sing s' hwU'
      have hu_U1 := isUnbalancedWrt_of_subsets hsub_Ds.1 hsub_Ds.2
        (classDeg_union_left gM_U1 gM1_U1) gs4_U1 (by decide)
      have hu_u1 := isUnbalancedWrt_of_subsets hsub_Ds.1 hsub_Ds.2
        (classDeg_union_left (by simpa [hu1_4] using gM_s u₁)
          (by simpa [hse_sq0 u₁] using gM1_s u₁ hu1_sq))
        (by simpa [(mem_filter.1 hu₁).2] using T.classDeg_singSet_singSet ha2 hab s₄ u₁)
        (by decide)
      have hu_u2 := isUnbalancedWrt_of_subsets hsub_Ds.1 hsub_Ds.2
        (classDeg_union_left (by simpa [hu2_4] using gM_s u₂)
          (by simpa [hse_sq0 u₂] using gM1_s u₂ hu2_sq))
        (by simpa [(mem_filter.1 hu₂).2] using T.classDeg_singSet_singSet ha2 hab s₄ u₂)
        (by decide)
      exact not_three_unbalanced hT.isLR hj3_pos hj3_lt hU1_mem_j3
        (hu_mem_j3 u₁ hu1_sq hu1_s4) (hu_mem_j3 u₂ hu2_sq hu2_s4)
        (hsing_ne_U1 u₁).symm (hsing_ne_U1 u₂).symm (fun e ↦ hu12 (T.singSet_inj e))
        hu_U1 hu_u1 hu_u2

private lemma lem_d_eq_l_layout4_mid0_d3_false_step2 (hd : E.d = T.ell) (hb2 : T.b = T.a + 2)
    (ha_3 : T.a = 3) (hnP7 : T.nP = 7) {sq s₄ s' t : Fin T.nS}
    (hsp_singAtQ_U1 : ∀ s : Fin T.nS, s ≠ sq →
      T.sp s 0 = false ∧ T.sp s 2 = false ∧ T.sp s 3 = false ∧ T.sp s 5 = false ∧ T.sp s 6 = false)
    (hU1_no_sing : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∉ T.c4 0 ∪ E.chainClass 0)
    (gM_U1 : classDeg T.toGraph (T.pSet 4) (T.c4 0 ∪ E.chainClass 0) = some 2)
    (gM1_U1 : classDeg T.toGraph (T.pSet 1 ∪ T.singSet sq) (T.c4 0 ∪ E.chainClass 0) = some 2)
    (gM_s : ∀ s : Fin T.nS, classDeg T.toGraph (T.pSet 4) (T.singSet s) = some (T.sp s 4).toNat)
    (gM1_s : ∀ s : Fin T.nS, s ≠ sq →
      classDeg T.toGraph (T.pSet 1 ∪ T.singSet sq) (T.singSet s) = some (T.singEdge sq s).toNat)
    (hD0_ne_U1 : T.pSet 4 ∪ (T.pSet 1 ∪ T.singSet sq) ≠ T.c4 0 ∪ E.chainClass 0)
    (hsing_ne_U1 : ∀ s : Fin T.nS, T.singSet s ≠ T.c4 0 ∪ E.chainClass 0)
    (hsing_ne_D0 : ∀ s : Fin T.nS, T.singSet s ≠ T.pSet 4 ∪ (T.pSet 1 ∪ T.singSet sq))
    (hdeg_D0 : ∀ x ∈ T.pSet 4 ∪ (T.pSet 1 ∪ T.singSet sq), T.toGraph.degree x = 3)
    (hother_zero_D0 : ∀ u : Fin T.nS, u ≠ sq → u ≠ s₄ → u ≠ s' →
      T.sp u 4 = false ∧ T.singEdge sq u = false ∧ T.sp u 1 = false)
    (hj3_lt : (E.q - T.ell - 3) + 1 < Fintype.card (LRVertex T))
    (hD0_mem_j3 : T.pSet 4 ∪ (T.pSet 1 ∪ T.singSet sq) ∈ colorPartition T.toGraph (E.q - T.ell - 3))
    (hU1_mem_j3 : T.c4 0 ∪ E.chainClass 0 ∈ colorPartition T.toGraph (E.q - T.ell - 3))
    (ht_mem_j3 : ∀ u : Fin T.nS, u ≠ sq → u ≠ s₄ → u ≠ s' →
      T.singSet u ∈ colorPartition T.toGraph (E.q - T.ell - 3))
    (hsub_S2 : T.singSet s₄ ⊆ splitClass hT.isLR (E.q - T.ell - 3) hj3_lt ∧
      T.singSet s' ⊆ splitClass hT.isLR (E.q - T.ell - 3) hj3_lt)
    (hu_S2_D0 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (E.q - T.ell - 3) hj3_lt)
      (T.pSet 4 ∪ (T.pSet 1 ∪ T.singSet sq)))
    (ht_sq : t ≠ sq) (ht_s4 : t ≠ s₄) (ht_s' : t ≠ s')
    (hse_s4_t : T.singEdge s₄ t = true) (hse_s'_t : T.singEdge s' t = false) :
    False := by
  have ha2 := hT.ha2; have hab := hT.hab
  obtain ⟨_, _, _, _, _, _, _, hchain0, _, _⟩ := E.d_eq_ell_setup hd
  set j₀ := E.q - T.ell
  set U₁ := T.c4 0 ∪ E.chainClass 0
  set M := T.pSet 4
  set M1 := T.pSet 1 ∪ T.singSet sq
  set D₀ := M ∪ M1
  have hu_S2_t := isUnbalancedWrt_of_subsets hsub_S2.1 hsub_S2.2
    (by simpa [hse_s4_t] using T.classDeg_singSet_singSet ha2 hab s₄ t)
    (by simpa [hse_s'_t] using T.classDeg_singSet_singSet ha2 hab s' t) (by decide)
  have hj3_pos : 0 < j₀ - 3 := by
    by_contra h0
    have hsub2 : ({U₁, D₀} : Finset _) ⊆ colorPartition T.toGraph (j₀ - 3) := by
      intro X hX; rcases mem_insert.1 hX with rfl | hX'
      · exact hU1_mem_j3
      · rw [mem_singleton.1 hX']; exact hD0_mem_j3
    have hle := card_le_card hsub2
    rw [card_pair hD0_ne_U1.symm, show j₀ - 3 = 0 by omega,
      card_colorPartition_eq hT.isLR (by omega : 0 < Fintype.card (LRVertex T))] at hle
    omega
  obtain ⟨hsp_j3, hCr_j4, hπ_j4⟩ := isSplitPair_of_two_unbalanced hT.isLR hj3_pos hj3_lt
    hD0_mem_j3 (ht_mem_j3 t ht_sq ht_s4 ht_s') (hsing_ne_D0 t).symm hu_S2_D0 hu_S2_t
  have hj3_ge2 : 2 ≤ j₀ - 3 := by
    by_contra hlt
    have hj3_1 : j₀ - 3 = 1 := by omega
    have hsub3 : ({U₁, D₀, T.singSet t} : Finset _) ⊆ colorPartition T.toGraph 1 := by
      intro X hX; simp only [mem_insert, mem_singleton] at hX; rw [← hj3_1]
      rcases hX with rfl | rfl | rfl
      exacts [hU1_mem_j3, hD0_mem_j3, ht_mem_j3 t ht_sq ht_s4 ht_s']
    have hle := card_le_card hsub3
    rw [card_insert_of_notMem (by simp [hD0_ne_U1.symm, (hsing_ne_U1 t).symm]),
      card_pair (hsing_ne_D0 t).symm, card_colorPartition_eq hT.isLR hT.hcard_gt1] at hle
    omega
  have hdeg_t3 : T.toGraph.degree (.inr t) = 3 := by
    rcases isSplitPair_dichotomy hT.isLR hj3_pos
        (by omega : j₀ - 3 < Fintype.card (LRVertex T)) hsp_j3 with ⟨h1, _, _⟩ | ⟨_, _, hsame⟩
    · omega
    · exact (hsame (.inr t) (mem_union_right _ (mem_singleton_self _))
        (.inr sq) (mem_union_left _ (mem_union_right _ (mem_union_right _
          (mem_singleton_self _))))).trans
        (hdeg_D0 (.inr sq) (mem_union_right _ (mem_union_right _ (mem_singleton_self _))))
  have hspc_t0 : T.singPairCount t = 0 := by
    simp only [LRTemplate.singPairCount_eq_card]
    rw [card_eq_zero, filter_eq_empty_iff]
    intro i hi; rw [mem_range] at hi
    have hU := hsp_singAtQ_U1 t ht_sq; have hD := hother_zero_D0 t ht_sq ht_s4 ht_s'
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2, hD.1, hD.2.2]
  have hss_t3 : T.singSingCount t = 3 := by have := T.degree_sing_eq ha2 hab t; omega
  have hfilt_ge2 : 2 ≤ ((univ.filter (fun u : Fin T.nS ↦ T.singEdge t u)).erase s₄).card := by
    have hm4 : s₄ ∈ univ.filter (fun u : Fin T.nS ↦ T.singEdge t u) :=
      mem_filter.2 ⟨mem_univ _, (T.singEdge_symm t s₄).trans hse_s4_t⟩
    rw [card_erase_of_mem hm4]
    simp only [LRTemplate.singSingCount_eq_card] at hss_t3; omega
  obtain ⟨u₁, u₂, hu₁, hu₂, hu12⟩ := one_lt_card_iff.1 (by omega :
    1 < ((univ.filter (fun u : Fin T.nS ↦ T.singEdge t u)).erase s₄).card)
  have hu_spec : ∀ u, u ∈ (univ.filter (fun u : Fin T.nS ↦ T.singEdge t u)).erase s₄ →
      T.singEdge t u = true ∧ u ≠ sq ∧ u ≠ s₄ ∧ u ≠ s' ∧ u ≠ t := fun u hu ↦ by
    obtain ⟨hn4, hf⟩ := mem_erase.1 hu
    have hse : T.singEdge t u = true := (mem_filter.1 hf).2
    refine ⟨hse, fun e ↦ ?_, hn4, fun e ↦ ?_, fun e ↦ ?_⟩
    · rw [e, T.singEdge_symm, (hother_zero_D0 t ht_sq ht_s4 ht_s').2.1] at hse; cases hse
    · rw [e, T.singEdge_symm, hse_s'_t] at hse; cases hse
    · rw [e, T.singEdge_irrefl] at hse; cases hse
  obtain ⟨hse_tu1, hu1_sq, hu1_s4, hu1_s', hu1_t⟩ := hu_spec u₁ hu₁
  obtain ⟨hse_tu2, hu2_sq, hu2_s4, hu2_s', hu2_t⟩ := hu_spec u₂ hu₂
  have hj4_lt : (j₀ - 4) + 1 < Fintype.card (LRVertex T) := by omega
  have hCr_j4' : splitClass hT.isLR (j₀ - 4) hj4_lt = D₀ ∪ T.singSet t := by
    convert hCr_j4 using 2
  have hπ_j4' : colorPartition T.toGraph (j₀ - 4) =
      insert (D₀ ∪ T.singSet t)
        (((colorPartition T.toGraph (j₀ - 3)).erase D₀).erase (T.singSet t)) := by
    rw [show j₀ - 3 - 1 = j₀ - 4 from rfl] at hπ_j4; exact hπ_j4
  have hU1_mem_j4 : U₁ ∈ colorPartition T.toGraph (j₀ - 4) := by
    rw [hπ_j4']; exact mem_insert_of_mem (mem_erase.2 ⟨(hsing_ne_U1 t).symm,
      mem_erase.2 ⟨hD0_ne_U1.symm, hU1_mem_j3⟩⟩)
  have hu_mem_j4 : ∀ u : Fin T.nS, u ≠ sq → u ≠ s₄ → u ≠ s' → u ≠ t →
      T.singSet u ∈ colorPartition T.toGraph (j₀ - 4) := fun u h1 h2 h3 h4 ↦ by
    rw [hπ_j4']; exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ h4 (T.singSet_inj e),
      mem_erase.2 ⟨hsing_ne_D0 u, ht_mem_j3 u h1 h2 h3⟩⟩)
  have hsub_Dt : D₀ ⊆ splitClass hT.isLR (j₀ - 4) hj4_lt ∧
      T.singSet t ⊆ splitClass hT.isLR (j₀ - 4) hj4_lt := by
    rw [hCr_j4']; exact ⟨subset_union_left, subset_union_right⟩
  have gt_U1 : classDeg T.toGraph (T.singSet t) U₁ = some 0 := by
    refine classDeg_eq_some_iff.2 ⟨singleton_nonempty _, fun x hx ↦ ?_⟩
    rw [mem_singleton.1 hx]
    have hU := hsp_singAtQ_U1 t ht_sq
    rw [degInto_eq_card_inter, card_eq_zero, eq_empty_iff_forall_notMem]
    intro w hw; obtain ⟨hadj, hwU⟩ := mem_inter.1 hw
    rw [T.toGraph.mem_neighborFinset] at hadj
    have hwU' := hwU
    rw [show U₁ = T.c4 0 ∪ (T.pSet 0 ∪ T.c4 1) by simp [U₁, hchain0]] at hwU
    rcases w with ⟨i, β⟩ | s'
    · rw [T.toGraph_adj_iff ha2 hab] at hadj; simp only [LRTemplate.adjBool_eq_match] at hadj
      have hsp_i : T.sp t i.1 = true := by simp [LRTemplate.sp_eq_dite, i.2, hadj]
      have hi_in : i.1 = 0 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 5 ∨ i.1 = 6 := by
        have hp_eq : ∀ m, (.inl (i, β) : LRVertex T) ∈ T.pSet m → i.1 = m := fun m hm ↦ by
          simp only [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at hm
          split_ifs at hm
          · simp only [mem_insert, mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at hm
            rcases hm with ⟨h, _⟩ | ⟨h, _⟩ <;> exact congrArg Fin.val h
          · simp at hm
        simp only [LRTemplate.c4_eq_union, mem_union] at hwU
        rcases hwU with (h | h) | (h | h | h) <;> (have := hp_eq _ h; omega)
      rcases hi_in with h | h | h | h | h <;> rw [h] at hsp_i <;> simp [hU] at hsp_i
    · exact hU1_no_sing s' hwU'
  have gD0_u0 : ∀ u : Fin T.nS, u ≠ sq → u ≠ s₄ → u ≠ s' →
      classDeg T.toGraph D₀ (T.singSet u) = some 0 := fun u h1 h2 h3 ↦ by
    have ho := hother_zero_D0 u h1 h2 h3
    exact classDeg_union_left (by simpa [ho.1] using gM_s u) (by simpa [ho.2.1] using gM1_s u h1)
  have hu_Dt_U1 := isUnbalancedWrt_of_subsets hsub_Dt.1 hsub_Dt.2
    (classDeg_union_left gM_U1 gM1_U1) gt_U1 (by decide)
  have hu_Dt_u1 := isUnbalancedWrt_of_subsets hsub_Dt.1 hsub_Dt.2
    (gD0_u0 u₁ hu1_sq hu1_s4 hu1_s')
    (by simpa [hse_tu1] using T.classDeg_singSet_singSet ha2 hab t u₁) (by decide)
  have hu_Dt_u2 := isUnbalancedWrt_of_subsets hsub_Dt.1 hsub_Dt.2
    (gD0_u0 u₂ hu2_sq hu2_s4 hu2_s')
    (by simpa [hse_tu2] using T.classDeg_singSet_singSet ha2 hab t u₂) (by decide)
  exact not_three_unbalanced hT.isLR (by omega) hj4_lt hU1_mem_j4
    (hu_mem_j4 u₁ hu1_sq hu1_s4 hu1_s' hu1_t) (hu_mem_j4 u₂ hu2_sq hu2_s4 hu2_s' hu2_t)
    (hsing_ne_U1 u₁).symm (hsing_ne_U1 u₂).symm (fun e ↦ hu12 (T.singSet_inj e))
    hu_Dt_U1 hu_Dt_u1 hu_Dt_u2

include hmax in
private lemma lem_d_eq_l_layout4_mid0_d3_false (hd : E.d = T.ell) (hb2 : T.b = T.a + 2)
    (ha_3 : T.a = 3) (_hb_5 : T.b = 5) (hnP7 : T.nP = 7)
    {sq : Fin T.nS} (hsp_sq6 : T.sp sq 6 = true)
    (hsp_sq_other : ∀ i < 7, i ≠ 1 → i ≠ 6 → T.sp sq i = false)
    (hk14_sp4 : T.k22 1 4 = false ∧ T.sp sq 4 = false)
    (hM1_bal_sing : ∀ s : Fin T.nS, s ≠ sq → T.sp s 1 = T.singEdge sq s)
    (hsp_singAtQ_U1 : ∀ s : Fin T.nS, s ≠ sq →
      T.sp s 0 = false ∧ T.sp s 2 = false ∧ T.sp s 3 = false ∧ T.sp s 5 = false ∧ T.sp s 6 = false)
    (hU1_no_sing : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∉ T.c4 0 ∪ E.chainClass 0)
    (hdisj_MM1 : Disjoint (T.pSet 4) (T.pSet 1 ∪ T.singSet sq))
    (gM_U1 : classDeg T.toGraph (T.pSet 4) (T.c4 0 ∪ E.chainClass 0) = some 2)
    (gM1_U1 : classDeg T.toGraph (T.pSet 1 ∪ T.singSet sq) (T.c4 0 ∪ E.chainClass 0) = some 2)
    (gM_s : ∀ s : Fin T.nS, classDeg T.toGraph (T.pSet 4) (T.singSet s) = some (T.sp s 4).toNat)
    (gM1_s : ∀ s : Fin T.nS, s ≠ sq →
      classDeg T.toGraph (T.pSet 1 ∪ T.singSet sq) (T.singSet s) = some (T.singEdge sq s).toNat)
    (hj2_pos : 0 < E.q - T.ell - 2) (hj2_lt : (E.q - T.ell - 2) + 1 < Fintype.card (LRVertex T))
    (hU1_mem_j2 : T.c4 0 ∪ E.chainClass 0 ∈ colorPartition T.toGraph (E.q - T.ell - 2))
    (hD0_mem_j2 : T.pSet 4 ∪ (T.pSet 1 ∪ T.singSet sq) ∈ colorPartition T.toGraph (E.q - T.ell - 2))
    (hD0_ne_U1 : T.pSet 4 ∪ (T.pSet 1 ∪ T.singSet sq) ≠ T.c4 0 ∪ E.chainClass 0)
    (hsing_mem_j2 : ∀ s : Fin T.nS, s ≠ sq →
      T.singSet s ∈ colorPartition T.toGraph (E.q - T.ell - 2))
    (hsing_ne_U1 : ∀ s : Fin T.nS, T.singSet s ≠ T.c4 0 ∪ E.chainClass 0)
    (hsing_ne_D0 : ∀ s : Fin T.nS, T.singSet s ≠ T.pSet 4 ∪ (T.pSet 1 ∪ T.singSet sq))
    (hsub_D0 : T.pSet 4 ⊆ splitClass hT.isLR (E.q - T.ell - 2) hj2_lt ∧
      T.pSet 1 ∪ T.singSet sq ⊆ splitClass hT.isLR (E.q - T.ell - 2) hj2_lt)
    (hdeg_D0 : ∀ x ∈ T.pSet 4 ∪ (T.pSet 1 ∪ T.singSet sq), T.toGraph.degree x = 3)
    (hspc4_1 : T.spCount 4 = 1) :
    False := by
  have ha2 := hT.ha2; have hab := hT.hab
  set j₀ := E.q - T.ell
  set U₁ := T.c4 0 ∪ E.chainClass 0
  set M := T.pSet 4
  set M1 := T.pSet 1 ∪ T.singSet sq
  set D₀ := M ∪ M1
  obtain ⟨s₄, hs₄⟩ := card_pos.1 (by
    simp only [LRTemplate.spCount_eq_card] at hspc4_1; omega :
    0 < (univ.filter (fun s : Fin T.nS ↦ T.sp s 4)).card)
  have hsp_s4_4 : T.sp s₄ 4 = true := (mem_filter.1 hs₄).2
  have hs4_ne_sq : s₄ ≠ sq := fun e ↦ by rw [e, hk14_sp4.2] at hsp_s4_4; cases hsp_s4_4
  have hsp_sq1_f : T.sp sq 1 = false := by
    cases b : T.sp sq 1
    · rfl
    · exfalso
      have := (hT.sing_full_of_two_pairs hmax (by decide : (1 : ℕ) ≠ 6) b hsp_sq6).1
      have := hdeg_D0 (.inr sq) (mem_union_right _ (mem_union_right _ (mem_singleton_self _)))
      omega
  have hss_sq1 : T.singSingCount sq = 1 := by
    have hspc_sq1 : T.singPairCount sq = 1 := by
      have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {6} := by
        ext i; simp only [mem_filter, mem_range, mem_singleton]
        refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_sq6⟩⟩
        by_contra h6; by_cases h1 : i = 1
        · rw [h1, hsp_sq1_f] at hs; cases hs
        · rw [hsp_sq_other i (by omega) h1 h6] at hs; cases hs
      simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
    have := T.degree_sing_eq ha2 hab sq
    have := hdeg_D0 (.inr sq) (mem_union_right _ (mem_union_right _ (mem_singleton_self _)))
    omega
  obtain ⟨s', hs'⟩ := card_pos.1 (by
    simp only [LRTemplate.singSingCount_eq_card] at hss_sq1; omega :
    0 < (univ.filter (fun s : Fin T.nS ↦ T.singEdge sq s)).card)
  have hse_sq_s' : T.singEdge sq s' = true := (mem_filter.1 hs').2
  have hs'_ne_sq : s' ≠ sq := fun e ↦ by rw [e, T.singEdge_irrefl] at hse_sq_s'; cases hse_sq_s'
  have hsp_s'_1 : T.sp s' 1 = true := (hM1_bal_sing s' hs'_ne_sq).trans hse_sq_s'
  have hs4_ne_s' : s₄ ≠ s' := fun e ↦ by
    subst e
    have := (hT.sing_full_of_two_pairs hmax (by decide : (1 : ℕ) ≠ 4) hsp_s'_1 hsp_s4_4).2.2 sq
    rw [T.singEdge_symm, hse_sq_s'] at this; cases this
  have hse_sq_s4 : T.singEdge sq s₄ = false := by
    cases b : T.singEdge sq s₄
    · rfl
    · exact absurd (by
        have f : univ.filter (fun s : Fin T.nS ↦ T.singEdge sq s) = {s'} := by
          obtain ⟨a, ha⟩ :=
            card_eq_one.1 (by
              simp only [LRTemplate.singSingCount_eq_card] at hss_sq1; exact hss_sq1)
          have hs'a : s' = a := mem_singleton.1 (ha ▸ hs')
          exact hs'a ▸ ha
        exact mem_singleton.1 (f ▸ mem_filter.2 ⟨mem_univ s₄, b⟩)) hs4_ne_s'
  have hsp_s'_4 : T.sp s' 4 = false := by
    cases b : T.sp s' 4
    · rfl
    · exact absurd (T.eq_of_spCount_eq_one hspc4_1 b hsp_s4_4) hs4_ne_s'.symm
  have hu_s4 := isUnbalancedWrt_of_subsets hsub_D0.1 hsub_D0.2
    (by simpa [hsp_s4_4] using gM_s s₄) (by simpa [hse_sq_s4] using gM1_s s₄ hs4_ne_sq)
    (by decide)
  have hu_s' := isUnbalancedWrt_of_subsets hsub_D0.1 hsub_D0.2
    (by simpa [hsp_s'_4] using gM_s s') (by simpa [hse_sq_s'] using gM1_s s' hs'_ne_sq)
    (by decide)
  obtain ⟨hsp_j2, hCr_j3, hπ_j3⟩ := isSplitPair_of_two_unbalanced hT.isLR hj2_pos hj2_lt
    (hsing_mem_j2 s₄ hs4_ne_sq) (hsing_mem_j2 s' hs'_ne_sq)
    (fun e ↦ hs4_ne_s' (T.singSet_inj e)) hu_s4 hu_s'
  have hj2_ge2 : 2 ≤ j₀ - 2 := by
    by_contra hlt
    have hj2_1 : j₀ - 2 = 1 := by omega
    have hsub3 : ({U₁, D₀, T.singSet s₄} : Finset _) ⊆ colorPartition T.toGraph 1 := by
      intro X hX; simp only [mem_insert, mem_singleton] at hX; rw [← hj2_1]
      rcases hX with rfl | rfl | rfl; exacts [hU1_mem_j2, hD0_mem_j2, hsing_mem_j2 s₄ hs4_ne_sq]
    have hle := card_le_card hsub3
    rw [card_insert_of_notMem (by simp [hD0_ne_U1.symm, (hsing_ne_U1 s₄).symm]),
      card_pair (hsing_ne_D0 s₄).symm, card_colorPartition_eq hT.isLR hT.hcard_gt1] at hle
    omega
  have hother_zero_D0 : ∀ t : Fin T.nS, t ≠ sq → t ≠ s₄ → t ≠ s' →
      T.sp t 4 = false ∧ T.singEdge sq t = false ∧ T.sp t 1 = false := fun t h1 h2 h3 ↦ by
    have ht4 : T.sp t 4 = false := by
      cases b : T.sp t 4
      · rfl
      · exact absurd (T.eq_of_spCount_eq_one hspc4_1 b hsp_s4_4) h2
    have htsq : T.singEdge sq t = false := by
      cases b : T.singEdge sq t
      · rfl
      · exfalso
        have f : univ.filter (fun s : Fin T.nS ↦ T.singEdge sq s) = {s'} := by
          obtain ⟨a, ha⟩ :=
            card_eq_one.1 (by
              simp only [LRTemplate.singSingCount_eq_card] at hss_sq1; exact hss_sq1)
          exact (mem_singleton.1 (ha ▸ hs')) ▸ ha
        exact h3 (mem_singleton.1 (f ▸ mem_filter.2 ⟨mem_univ t, b⟩))
    exact ⟨ht4, htsq, (hM1_bal_sing t h1).trans htsq⟩
  have hdeg_s_eq : T.toGraph.degree (.inr s₄) = T.toGraph.degree (.inr s') := by
    rcases isSplitPair_dichotomy hT.isLR hj2_pos (by omega : j₀ - 2 < Fintype.card (LRVertex T))
        hsp_j2 with ⟨h1, _, _⟩ | ⟨_, _, hsame⟩
    · omega
    · exact hsame (.inr s₄) (mem_union_left _ (mem_singleton_self _))
        (.inr s') (mem_union_right _ (mem_singleton_self _))
  have hsp_s4_1 : T.sp s₄ 1 = false := (hM1_bal_sing s₄ hs4_ne_sq).trans hse_sq_s4
  have hspc_s4_1 : T.singPairCount s₄ = 1 := by
    have f : (range T.nP).filter (fun i ↦ T.sp s₄ i) = {4} := by
      ext i; simp only [mem_filter, mem_range, mem_singleton]
      refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_s4_4⟩⟩
      have ho := hsp_singAtQ_U1 s₄ hs4_ne_sq
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [ho.1] at hs; cases hs
      · rw [hsp_s4_1] at hs; cases hs
      · rw [ho.2.1] at hs; cases hs
      · rw [ho.2.2.1] at hs; cases hs
      · rfl
      · rw [ho.2.2.2.1] at hs; cases hs
      · rw [ho.2.2.2.2] at hs; cases hs
    simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
  have hspc_s'_1 : T.singPairCount s' = 1 := by
    have f : (range T.nP).filter (fun i ↦ T.sp s' i) = {1} := by
      ext i; simp only [mem_filter, mem_range, mem_singleton]
      refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_s'_1⟩⟩
      have ho := hsp_singAtQ_U1 s' hs'_ne_sq
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [ho.1] at hs; cases hs
      · rfl
      · rw [ho.2.1] at hs; cases hs
      · rw [ho.2.2.1] at hs; cases hs
      · rw [hsp_s'_4] at hs; cases hs
      · rw [ho.2.2.2.1] at hs; cases hs
      · rw [ho.2.2.2.2] at hs; cases hs
    simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
  let S2 := T.singSet s₄ ∪ T.singSet s'
  have hj3_lt : (j₀ - 3) + 1 < Fintype.card (LRVertex T) := by omega
  have hCr_j3' : splitClass hT.isLR (j₀ - 3) hj3_lt = S2 := by convert hCr_j3 using 2
  have hπ_j3' : colorPartition T.toGraph (j₀ - 3) =
      insert S2 (((colorPartition T.toGraph (j₀ - 2)).erase (T.singSet s₄)).erase
        (T.singSet s')) := by
    rw [show j₀ - 2 - 1 = j₀ - 3 from rfl] at hπ_j3; exact hπ_j3
  have hD0_mem_j3 : D₀ ∈ colorPartition T.toGraph (j₀ - 3) := by
    rw [hπ_j3']; exact mem_insert_of_mem (mem_erase.2 ⟨(hsing_ne_D0 s').symm,
      mem_erase.2 ⟨(hsing_ne_D0 s₄).symm, hD0_mem_j2⟩⟩)
  have hU1_mem_j3 : U₁ ∈ colorPartition T.toGraph (j₀ - 3) := by
    rw [hπ_j3']; exact mem_insert_of_mem (mem_erase.2 ⟨(hsing_ne_U1 s').symm,
      mem_erase.2 ⟨(hsing_ne_U1 s₄).symm, hU1_mem_j2⟩⟩)
  have ht_mem_j3 : ∀ t : Fin T.nS, t ≠ sq → t ≠ s₄ → t ≠ s' →
      T.singSet t ∈ colorPartition T.toGraph (j₀ - 3) := fun t h1 h2 h3 ↦ by
    rw [hπ_j3']; exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ h3 (T.singSet_inj e),
      mem_erase.2 ⟨fun e ↦ h2 (T.singSet_inj e), hsing_mem_j2 t h1⟩⟩)
  have hsub_S2 : T.singSet s₄ ⊆ splitClass hT.isLR (j₀ - 3) hj3_lt ∧
      T.singSet s' ⊆ splitClass hT.isLR (j₀ - 3) hj3_lt := by
    rw [hCr_j3']; exact ⟨subset_union_left, subset_union_right⟩
  have gs4_D0 : classDeg T.toGraph (T.singSet s₄) D₀ = some 2 := by
    dsimp [D₀, M, M1]
    have g1 := (T.classDeg_pSet_singSet ha2 hab (i := 4) (by omega) s₄).2
    have g2 := (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s₄).2
    have g3 := T.classDeg_singSet_singSet ha2 hab s₄ sq
    rw [hsp_s4_4] at g1; rw [hsp_s4_1] at g2; rw [T.singEdge_symm, hse_sq_s4] at g3
    simpa using classDeg_union_right hdisj_MM1 g1
      (classDeg_union_right (T.pSet_disjoint_singSet _ _) g2 g3)
  have gs'_D0 : classDeg T.toGraph (T.singSet s') D₀ = some 3 := by
    dsimp [D₀, M, M1]
    have g1 := (T.classDeg_pSet_singSet ha2 hab (i := 4) (by omega) s').2
    have g2 := (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s').2
    have g3 := T.classDeg_singSet_singSet ha2 hab s' sq
    rw [hsp_s'_4] at g1; rw [hsp_s'_1] at g2; rw [T.singEdge_symm, hse_sq_s'] at g3
    simpa using classDeg_union_right hdisj_MM1 g1
      (classDeg_union_right (T.pSet_disjoint_singSet _ _) g2 g3)
  have hu_S2_D0 := isUnbalancedWrt_of_subsets hsub_S2.1 hsub_S2.2 gs4_D0 gs'_D0 (by decide)
  obtain ⟨t, ht_sq, ht_s4, ht_s', hse_s4_t, hse_s'_t⟩ :
      ∃ t : Fin T.nS, t ≠ sq ∧ t ≠ s₄ ∧ t ≠ s' ∧
        T.singEdge s₄ t = true ∧ T.singEdge s' t = false := by
    have hcard_lt : (univ.filter (fun u : Fin T.nS ↦ T.singEdge s' u ∧ u ≠ sq ∧ u ≠ s₄)).card <
        (univ.filter (fun u : Fin T.nS ↦ T.singEdge s₄ u ∧ u ≠ sq ∧ u ≠ s')).card := by
      have hss4 : T.singSingCount s₄ = T.toGraph.degree (.inr s₄) - 2 := by
        have := T.degree_sing_eq ha2 hab s₄; omega
      have hss' : T.singSingCount s' = T.toGraph.degree (.inr s') - 2 := by
        have := T.degree_sing_eq ha2 hab s'; omega
      have hss_eq : T.singSingCount s₄ = T.singSingCount s' := by rw [hss4, hss', hdeg_s_eq]
      have hf4 : univ.filter (fun u : Fin T.nS ↦ T.singEdge s₄ u) =
          univ.filter (fun u : Fin T.nS ↦ T.singEdge s₄ u ∧ u ≠ sq ∧ u ≠ s') ∪
          (if T.singEdge s₄ s' then {s'} else ∅) := by
        ext u; simp only [mem_filter, mem_univ, true_and, mem_union]
        split_ifs with hs4s'
        · simp only [mem_singleton]
          refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2 ▸ hs4s')⟩
          by_cases hu' : u = s'
          · exact Or.inr hu'
          · exact Or.inl ⟨h, fun e ↦ (by rw [e, T.singEdge_symm, hse_sq_s4] at h; cases h), hu'⟩
        · simp only [notMem_empty, or_false]
          refine ⟨fun h ↦ ⟨h, fun e ↦ (by rw [e, T.singEdge_symm, hse_sq_s4] at h; cases h),
            fun e ↦ hs4s' (e ▸ h)⟩, fun h ↦ h.1⟩
      have hf' : univ.filter (fun u : Fin T.nS ↦ T.singEdge s' u) =
          insert sq (univ.filter (fun u : Fin T.nS ↦ T.singEdge s' u ∧ u ≠ sq ∧ u ≠ s₄) ∪
          (if T.singEdge s' s₄ then {s₄} else ∅)) := by
        ext u; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_union]
        split_ifs with hs's4
        · simp only [mem_singleton]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · by_cases huq : u = sq
            · exact Or.inl huq
            · by_cases hu4 : u = s₄
              · exact Or.inr (Or.inr hu4)
              · exact Or.inr (Or.inl ⟨h, huq, hu4⟩)
          · rcases h with huq | ⟨h, _, _⟩ | hu4
            · exact huq ▸ (T.singEdge_symm s' sq).trans hse_sq_s'
            · exact h
            · exact hu4 ▸ hs's4
        · simp only [notMem_empty, or_false]
          refine ⟨fun h ↦ ?_,
            fun h ↦ h.elim (fun e ↦ e ▸ (T.singEdge_symm s' sq).trans hse_sq_s')
            (fun h1 ↦ h1.1)⟩
          by_cases huq : u = sq
          · exact Or.inl huq
          · exact Or.inr ⟨h, huq, fun e ↦ hs's4 (e ▸ h)⟩
      have hcf4 := congrArg Finset.card hf4
      have hcf' := congrArg Finset.card hf'
      have hd4_if : Disjoint (univ.filter (fun u : Fin T.nS ↦ T.singEdge s₄ u ∧ u ≠ sq ∧ u ≠ s'))
          (if T.singEdge s₄ s' then {s'} else ∅) := by
        split_ifs <;> simp
      have hd'_if : Disjoint (univ.filter (fun u : Fin T.nS ↦ T.singEdge s' u ∧ u ≠ sq ∧ u ≠ s₄))
          (if T.singEdge s' s₄ then {s₄} else ∅) := by
        split_ifs <;> simp
      have hsq_nm : sq ∉ univ.filter (fun u : Fin T.nS ↦ T.singEdge s' u ∧ u ≠ sq ∧ u ≠ s₄) ∪
          (if T.singEdge s' s₄ then {s₄} else ∅) := by
        simp only [mem_union, mem_filter, mem_univ, true_and]; split_ifs <;> simp [hs4_ne_sq.symm]
      rw [card_union_of_disjoint hd4_if] at hcf4
      rw [card_insert_of_notMem hsq_nm, card_union_of_disjoint hd'_if,
        T.singEdge_symm s' s₄] at hcf'
      simp only [LRTemplate.singSingCount_eq_card] at hss_eq
      rw [hcf4, hcf'] at hss_eq
      split_ifs at hss_eq <;> simp only [card_singleton, card_empty] at hss_eq <;> omega
    have hne_sub : ¬ (univ.filter (fun u : Fin T.nS ↦ T.singEdge s₄ u ∧ u ≠ sq ∧ u ≠ s') ⊆
        univ.filter (fun u : Fin T.nS ↦ T.singEdge s' u ∧ u ≠ sq ∧ u ≠ s₄)) :=
      fun hsub ↦ by have := card_le_card hsub; omega
    obtain ⟨t, ht4, hnt'⟩ := Finset.not_subset.1 hne_sub
    obtain ⟨hse4, hnq, hns'⟩ := (mem_filter.1 ht4).2
    have hns4 : t ≠ s₄ := fun e ↦ by rw [e, T.singEdge_irrefl] at hse4; cases hse4
    have hse' : T.singEdge s' t = false := by
      cases b : T.singEdge s' t
      · rfl
      · exact absurd (mem_filter.2 ⟨mem_univ _, b, hnq, hns4⟩) hnt'
    exact ⟨t, hnq, hns4, hns', hse4, hse'⟩
  exact lem_d_eq_l_layout4_mid0_d3_false_step2 E hd hb2 ha_3 hnP7 hsp_singAtQ_U1 hU1_no_sing
    gM_U1 gM1_U1 gM_s gM1_s hD0_ne_U1 hsing_ne_U1 hsing_ne_D0 hdeg_D0 hother_zero_D0 hj3_lt
    hD0_mem_j3 hU1_mem_j3 ht_mem_j3 hsub_S2 hu_S2_D0 ht_sq ht_s4 ht_s' hse_s4_t hse_s'_t

include hmax in
theorem StandardEndData.lem_d_eq_l_layout4_mid0 (hd : E.d = T.ell)
    (hsp_B₀ : IsSplitPair T.toGraph (E.q - T.ell) (T.c4 0) (E.chainClass 0))
    (hb2 : T.b = T.a + 2) (hlp0 : E.lp = 0) (ht1 : E.t = 1) (ha3 : 3 ≤ T.a)
    (hk_ab : T.k22 (T.a - 1) (T.b + 1) = false)
    (hi0 : T.intr 0 = false) (hia1 : T.intr (T.a - 1) = true)
    (hib1 : T.intr (T.b + 1) = true)
    (hspc0 : T.spCount 0 = 0) (hspca1 : T.spCount (T.a - 1) = 0)
    (hsp_b1_singAtQ : ∀ s : Fin T.nS, E.singQ ≠ some s → T.sp s (T.b + 1) = false)
    (hsp_sq2_f : T.ell = 1 → E.t = 1 → ∀ sq, E.singQ = some sq → T.sp sq 2 = false)
    (hdeg_B0 : ∀ x ∈ E.chainClass 0, T.toGraph.degree x = 3) :
    False := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hell_pos, hlp_eq, hc_eq, ha_eq, hj0_eq, hj0_ge1, hj0_lt, hchain0, _, hπ_j0⟩ :=
    E.d_eq_ell_setup hd
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hl1 : T.ell = 1 := by omega
  have ha_3 : T.a = 3 := by omega
  have hb_5 : T.b = 5 := by omega
  have hnP7 : T.nP = 7 := by omega
  have hc2 : E.c = 2 := by omega
  obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
  have hspec := E.ht1_spec sq hsq
  have hsp_sq2 : T.sp sq 2 = false := hsp_sq2_f hl1 ht1 sq hsq
  have hsp_sq6 : T.sp sq 6 = true := by
    have := hspec.2.2.2.2.2.1; rw [show T.nP - 1 = 6 by omega, hc2, hsp_sq2] at this; exact this
  have hk16 : T.k22 1 6 = false := by
    have := hspec.2.2.2.2.1
    simpa [show E.c - 1 = 1 by omega, show T.nP - 1 = 6 by omega, hc2, hsp_sq2] using this
  obtain ⟨hj0_ge2, hdeg_U1, hi_ab, hsp_ab, hkc_a1b1, hstep1, gc4_B0, gB0_U1, gB0_ch1, gc4_ch1,
      hB0_cl, hB0_zero⟩ :=
    E.layout4_base_degs hmax hd hsp_B₀ (by omega) ha3 hk_ab hi0 hia1 hib1 hsp_sq2_f hdeg_B0
  let j₀ := E.q - T.ell
  let U₁ := T.c4 0 ∪ E.chainClass 0
  let M := T.pSet 4
  let M1 := T.pSet 1 ∪ T.singSet sq
  have hch1_eq : E.chainClass 1 = M1 := by
    simp [StandardEndData.chainClass_eq_ite, hlp0, show E.c - 1 = 1 by omega, hsq, M1]
  rw [hch1_eq] at gB0_ch1 gc4_ch1 hB0_cl hB0_zero
  have d_c4_B0 : Disjoint (T.c4 0) (E.chainClass 0) :=
    disjoint_of_mem_colorPartition hsp_B₀.mem_left hsp_B₀.mem_right hsp_B₀.2.1
  have gc4_U1 : classDeg T.toGraph (T.c4 0) U₁ = some 2 := by
    have gc4_self : classDeg T.toGraph (T.c4 0) (T.c4 0) = some 0 := by
      simp only [LRTemplate.c4_eq_union]
      have gab := T.classDeg_pSet_k22 ha2 hab (i := T.a) (j := T.b)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have gba := T.classDeg_pSet_k22 ha2 hab (i := T.b) (j := T.a)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [(hT.k22_zero_at_a hmax T.b).1, Bool.toNat_false, mul_zero] at gab
      rw [(hT.k22_zero_at_a hmax T.b).2, Bool.toNat_false, mul_zero] at gba
      refine classDeg_union_left ?_ ?_
      · simpa [hi_ab.1] using classDeg_union_right (T.pSet_disjoint (by omega))
          (T.classDeg_pSet_self ha2 hab (by omega)) gab
      · simpa [hi_ab.2] using classDeg_union_right (T.pSet_disjoint (by omega))
          gba (T.classDeg_pSet_self ha2 hab (by omega))
    simpa using classDeg_union_right d_c4_B0 gc4_self gc4_B0
  have gc4_M : classDeg T.toGraph (T.c4 0) M = some 1 ∧ classDeg T.toGraph M (T.c4 0) = some 2 := by
    simp only [LRTemplate.c4_eq_union, M]
    refine ⟨classDeg_union_left
      (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl (by omega)))
      (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr (by omega))), ?_⟩
    simpa using classDeg_union_right (T.pSet_disjoint (by omega))
      (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr (by omega)))
      (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl (by omega)))
  have hM_mem_j0 : M ∈ colorPartition T.toGraph j₀ := by
    rw [hπ_j0]; exact mem_union_left _ <| mem_union_right _ (by simp [hb2, ha_3, M])
  have hM1_mem_j0 : M1 ∈ colorPartition T.toGraph j₀ := by
    rw [hπ_j0]; exact mem_union_right _ (by simp [StandardEndData.mt_eq_cases, hsq, show E.c - 1 =
      1 by omega, M1])
  have hM_ne_c4 : M ≠ T.c4 0 := fun e ↦ by
    have hc := congrArg Finset.card e; simp only [LRTemplate.c4_eq_union, M] at hc
    rw [T.card_pSet (by omega), card_union_of_disjoint (T.pSet_disjoint (by omega)),
      T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega
  have hM_ne_B0 : M ≠ E.chainClass 0 := fun e ↦ by
    have hc := congrArg Finset.card e
    rw [T.card_pSet (by omega), E.chainClass_card (Nat.zero_le _)] at hc; simp at hc
  have hM1_ne_c4 : M1 ≠ T.c4 0 := fun e ↦ by
    have hc := congrArg Finset.card e; simp only [LRTemplate.c4_eq_union, M1] at hc
    rw [card_union_of_disjoint (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega),
      T.card_singSet, card_union_of_disjoint (T.pSet_disjoint (by omega)),
      T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega
  have hM1_ne_B0 : M1 ≠ E.chainClass 0 := fun e ↦ by
    have hc := congrArg Finset.card e; dsimp [M1] at hc
    rw [card_union_of_disjoint (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega),
      T.card_singSet, E.chainClass_card (Nat.zero_le _)] at hc; simp at hc
  have hM_ne_M1 : M ≠ M1 := fun e ↦ by
    have hc := congrArg Finset.card e; dsimp [M, M1] at hc
    rw [T.card_pSet (by omega), card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
      T.card_pSet (by omega), T.card_singSet] at hc; omega
  have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by omega
  have hj1_add : (j₀ - 1) + 1 = j₀ := by omega
  obtain ⟨_, _, _, hCr_j1, hπ_j1⟩ :=
    splitClass_eq_union_of_isSplitPair hT.isLR hj1_lt (by simpa [hj1_add] using hsp_B₀)
  rw [Nat.add_sub_cancel, hj1_add] at hπ_j1
  have hCr_j1' : splitClass hT.isLR (j₀ - 1) hj1_lt = U₁ := by convert hCr_j1 using 2; omega
  have hU1_mem_j1 : U₁ ∈ colorPartition T.toGraph (j₀ - 1) := by
    rw [hπ_j1]; exact mem_insert_self _ _
  have hM_mem_j1 : M ∈ colorPartition T.toGraph (j₀ - 1) := by
    rw [hπ_j1]; exact mem_insert_of_mem (mem_erase.2 ⟨hM_ne_B0, mem_erase.2 ⟨hM_ne_c4, hM_mem_j0⟩⟩)
  have hM1_mem_j1 : M1 ∈ colorPartition T.toGraph (j₀ - 1) := by
    rw [hπ_j1]; exact mem_insert_of_mem (mem_erase.2 ⟨hM1_ne_B0, mem_erase.2 ⟨hM1_ne_c4,
      hM1_mem_j0⟩⟩)
  have hM_ne_U1 : M ≠ U₁ := fun e ↦ by
    have hc := congrArg Finset.card e; rw [card_union_of_disjoint d_c4_B0, T.card_pSet (by omega),
      E.chainClass_card (Nat.zero_le _)] at hc; simp at hc
  have hM1_ne_U1 : M1 ≠ U₁ := fun e ↦ by
    have hc := congrArg Finset.card e; rw [card_union_of_disjoint d_c4_B0,
      card_union_of_disjoint (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega),
      T.card_singSet, E.chainClass_card (Nat.zero_le _)] at hc; simp at hc
  have gB0_M : classDeg T.toGraph (E.chainClass 0) M = some 0 :=
    hB0_zero M hM_mem_j1 hM_ne_U1 hM_ne_M1
  have gM_B0 : classDeg T.toGraph M (E.chainClass 0) = some 0 :=
    classDeg_symm_zero (T.pSet_nonempty (by omega)) gB0_M
  have gM_U1 : classDeg T.toGraph M U₁ = some 2 := by
    simpa using classDeg_union_right d_c4_B0 gc4_M.2 gM_B0
  have gM1_B0 : classDeg T.toGraph M1 (E.chainClass 0) = some 2 := by
    have := hspec.2.2.2.2.2.2.2.2.2.1
    rw [show T.c6 E.d E.c 0 = E.chainClass 0 by simp [StandardEndData.chainClass_eq_ite, hlp0],
      show E.c - 1 = 1 by omega, hc2, hsp_sq2] at this
    simpa [M1] using this
  have gM1_c4 : classDeg T.toGraph M1 (T.c4 0) = some 0 :=
    classDeg_symm_zero ((singleton_nonempty _).mono subset_union_right) gc4_ch1
  have gM1_U1 : classDeg T.toGraph M1 U₁ = some 2 := by
    simpa using classDeg_union_right d_c4_B0 gM1_c4 gM1_B0
  have hsub_U1 : T.c4 0 ⊆ splitClass hT.isLR (j₀ - 1) hj1_lt ∧
      E.chainClass 0 ⊆ splitClass hT.isLR (j₀ - 1) hj1_lt := by
    rw [hCr_j1']; exact ⟨subset_union_left, subset_union_right⟩
  have hu_M := isUnbalancedWrt_of_subsets hsub_U1.1 hsub_U1.2 gc4_M.1 gB0_M (by decide)
  have hu_M1 := isUnbalancedWrt_of_subsets hsub_U1.1 hsub_U1.2 gc4_ch1 gB0_ch1 (by decide)
  obtain ⟨hsp_j1, hCr_j2, hπ_j2⟩ := isSplitPair_of_two_unbalanced hT.isLR (by omega) hj1_lt
    hM_mem_j1 hM1_mem_j1 hM_ne_M1 hu_M hu_M1
  let D₀ := M ∪ M1
  have hdisj_MM1 : Disjoint M M1 := disjoint_of_mem_colorPartition hM_mem_j1 hM1_mem_j1 hM_ne_M1
  have hdisj_U1D0 : Disjoint U₁ D₀ :=
    disjoint_union_right.2 ⟨disjoint_of_mem_colorPartition hU1_mem_j1 hM_mem_j1 hM_ne_U1.symm,
      disjoint_of_mem_colorPartition hU1_mem_j1 hM1_mem_j1 hM1_ne_U1.symm⟩
  have hU1_no_sing : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∉ U₁ := fun s hs ↦ by
    rw [show U₁ = T.c4 0 ∪ (T.pSet 0 ∪ T.c4 1) by simp [U₁, hchain0]] at hs
    have hnp : ∀ m, (.inr s : LRVertex T) ∉ T.pSet m := fun m hm' ↦ by
      simp only [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at hm'
      split_ifs at hm' <;> simp at hm'
    simp only [LRTemplate.c4_eq_union, mem_union, hnp, or_self] at hs
  have hU1_cl : ∀ x ∈ U₁, degInto T.toGraph (U₁ ∪ D₀) x = 3 := fun x hx ↦ by
    rcases mem_union.1 hx with hxc | hxb
    · have hge := degInto_mono (G := T.toGraph)
        (union_subset subset_union_left (subset_union_left.trans subset_union_right) :
          U₁ ∪ M ⊆ U₁ ∪ D₀) x
      rw [degInto_union (disjoint_of_mem_colorPartition hU1_mem_j1 hM_mem_j1 hM_ne_U1.symm),
        (classDeg_eq_some_iff.1 gc4_U1).2 x hxc, (classDeg_eq_some_iff.1 gc4_M.1).2 x hxc] at hge
      have hle := (degInto_le_degree (U₁ ∪ D₀) x).trans (hdeg_U1 x hx).le; omega
    · have hge := degInto_mono (G := T.toGraph)
        (union_subset subset_union_left (subset_union_right.trans subset_union_right) :
          U₁ ∪ M1 ⊆ U₁ ∪ D₀) x
      rw [hB0_cl x hxb] at hge
      have hle := (degInto_le_degree (U₁ ∪ D₀) x).trans (hdeg_U1 x hx).le; omega
  -- `k22 1 4 = false` and `sp sq 4 = false` (via balance of `M1` wrt `M` at round `E.q` + `max deg
  -- ≤ 4`)!
  have hk14_sp4 : T.k22 1 4 = false ∧ T.sp sq 4 = false := by
    have hM1_q : M1 ∈ colorPartition T.toGraph E.q := by
      rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp [show E.c - 1 = 1 by omega, M1])
    have hM_q1 : M ∈ colorPartition T.toGraph (E.q - 1) := by
      rw [E.partition_q_pred]
      exact mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨4, mem_filter.2 ⟨mem_range.2 (by omega), Or.inr (by omega)⟩, rfl⟩
    have hbal := isBalancedWrt_of_mem_succ
      (show M1 ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
        rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hM_q1
    have he := eq_of_isBalancedWrt_of_subsets hbal subset_union_left subset_union_right
      (T.classDeg_pSet_k22 ha2 hab (i := 1) (j := 4)
        (by omega) (by omega) (by omega) (by omega) (by omega))
      (T.classDeg_pSet_singSet ha2 hab (i := 4) (by omega) sq).2
    cases b1 : T.k22 1 4 <;> cases b2 : T.sp sq 4 <;> simp [b1, b2] at he
    · exact ⟨rfl, rfl⟩
    · exfalso
      obtain ⟨x4, hx4⟩ := T.pSet_nonempty (m := 4) (by omega)
      have hle := (T.degree_of_mem_pSet ha2 hab hb (by omega) hx4).symm.trans_le (hmax x4)
      simp only [LRTemplate.pairDegVal_eq_sum] at hle
      have hkc4 : 1 ≤ T.k22Count 4 := (T.one_le_k22Count_of_k22 ((T.k22_symm 4 1).trans b1)).1
      have hspc4 : 1 ≤ T.spCount 4 := card_pos.2 ⟨sq, mem_filter.2 ⟨mem_univ _, b2⟩⟩
      simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 4 + 1 < T.nP by omega,
        ↓reduceIte] at hle; omega
  have gM_M1 : classDeg T.toGraph M M1 = some 0 ∧ classDeg T.toGraph M1 M = some 0 := by
    have g1 : classDeg T.toGraph M M1 = some 0 := by
      dsimp [M, M1]
      have gp := T.classDeg_pSet_k22 ha2 hab (i := 4) (j := 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [T.k22_symm, hk14_sp4.1, Bool.toNat_false, mul_zero] at gp
      have gs := (T.classDeg_pSet_singSet ha2 hab (i := 4) (by omega) sq).1
      rw [hk14_sp4.2, Bool.toNat_false] at gs
      exact classDeg_union_right (T.pSet_disjoint_singSet _ _) gp gs
    exact ⟨g1, classDeg_symm_zero ((singleton_nonempty _).mono subset_union_right) g1⟩
  have hkc_all7 : ∀ i < 7, ∀ j < 7, T.k22 i j = false := fun i hi j hj ↦ by
    have hkc_base : ∀ m < 7, m ≠ 1 → m ≠ 4 → T.k22Count m = 0 := fun m hm hn1 hn4 ↦ by
      rcases (by omega : m = 0 ∨ m = 2 ∨ m = 3 ∨ m = 5 ∨ m = 6) with
        rfl | rfl | rfl | rfl | rfl
      · exact (T.k22Count_eq_zero_iff 0).2 fun j' ↦ (hT.k22_zero_at_zero hmax j').1
      · exact (show T.a - 1 = 2 by omega) ▸ hkc_a1b1.1
      · exact (T.k22Count_eq_zero_iff 3).2 fun j' ↦ ha_3 ▸ (hT.k22_zero_at_a hmax j').1
      · exact (T.k22Count_eq_zero_iff 5).2 fun j' ↦
          hb_5 ▸ (hT.k22_zero_at_b_of_ell_pos hmax hell_pos j').1
      · exact (show T.b + 1 = 6 by omega) ▸ hkc_a1b1.2
    by_cases h1 : i ≠ 1 ∧ i ≠ 4
    · exact (T.k22Count_eq_zero_iff i).1 (hkc_base i hi h1.1 h1.2) j
    · by_cases h2 : j ≠ 1 ∧ j ≠ 4
      · exact (T.k22_symm i j).trans ((T.k22Count_eq_zero_iff j).1 (hkc_base j hj h2.1 h2.2) i)
      · rcases (by omega : (i = 1 ∧ j = 1) ∨ (i = 4 ∧ j = 4) ∨ (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1))
          with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact T.k22_clean 1 1 (Or.inl ⟨by omega, by omega⟩)
        · exact T.k22_clean 4 4 (Or.inl ⟨by omega, by omega⟩)
        · exact hk14_sp4.1
        · exact (T.k22_symm 4 1).trans hk14_sp4.1
  have hsp_sq_other : ∀ i < 7, i ≠ 1 → i ≠ 6 → T.sp sq i = false := fun i hi hn1 hn6 ↦ by
    rcases (by omega : i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl
    · exact (T.spCount_eq_zero_iff 0).1 hspc0 sq
    · exact hsp_sq2
    · exact (T.spCount_eq_zero_iff 3).1 (ha_3 ▸ hsp_ab.1) sq
    · exact hk14_sp4.2
    · exact (T.spCount_eq_zero_iff 5).1 (hb_5 ▸ hsp_ab.2) sq
  have hsp_singAtQ_U1 : ∀ s : Fin T.nS, s ≠ sq →
      T.sp s 0 = false ∧ T.sp s 2 = false ∧ T.sp s 3 = false ∧ T.sp s 5 = false ∧
      T.sp s 6 = false := fun s hne ↦
    ⟨(T.spCount_eq_zero_iff 0).1 hspc0 s,
     (T.spCount_eq_zero_iff 2).1 ((show T.a - 1 = 2 by omega) ▸ hspca1) s,
     (T.spCount_eq_zero_iff 3).1 (ha_3 ▸ hsp_ab.1) s,
     (T.spCount_eq_zero_iff 5).1 (hb_5 ▸ hsp_ab.2) s,
     (show T.b + 1 = 6 by omega) ▸ hsp_b1_singAtQ s
       (fun e ↦ hne (Option.some.inj (hsq.symm.trans e)).symm)⟩
  have hM1_bal_sing : ∀ s : Fin T.nS, s ≠ sq → T.sp s 1 = T.singEdge sq s := fun s hne ↦ by
    have hM1_q : M1 ∈ colorPartition T.toGraph E.q := by
      rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp [show E.c - 1 = 1 by omega, M1])
    have hs_q1 : T.singSet s ∈ colorPartition T.toGraph (E.q - 1) := by
      rw [E.partition_q_pred]
      exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
        mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s,
          fun e ↦ hne (Option.some.inj (hsq.symm.trans e)).symm⟩, rfl⟩
    have hbal := isBalancedWrt_of_mem_succ
      (show M1 ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
        rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hs_q1
    have he := eq_of_isBalancedWrt_of_subsets hbal subset_union_left subset_union_right
      (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s).1
      (T.classDeg_singSet_singSet ha2 hab sq s)
    cases b1 : T.sp s 1 <;> cases b2 : T.singEdge sq s <;> simp [b1, b2] at he ⊢
  -- `j₀ - 1 = 1` is impossible (`U₁ ∪ D₀ = univ` is already balanced if `j₀ - 1 = 1`!).
  have hj1_ge2 : 2 ≤ j₀ - 1 := by
    by_contra hlt
    have hj1_eq1 : j₀ - 1 = 1 := by omega
    rcases isSplitPair_dichotomy hT.isLR (by omega) (by omega : j₀ - 1 < Fintype.card (LRVertex T))
        hsp_j1 with ⟨_, huniv, _⟩ | ⟨hge2, _, _⟩
    · have hcard_p1 : (colorPartition T.toGraph 1).card = 2 :=
        card_colorPartition_eq hT.isLR hT.hcard_gt1
      have hsub3 : ({U₁, M, M1} : Finset _) ⊆ colorPartition T.toGraph 1 := by
        intro X hX; simp only [mem_insert, mem_singleton] at hX
        rw [← hj1_eq1]
        rcases hX with rfl | rfl | rfl; exacts [hU1_mem_j1, hM_mem_j1, hM1_mem_j1]
      have hle := card_le_card hsub3
      rw [card_insert_of_notMem (by simp [hM_ne_U1.symm, hM1_ne_U1.symm]),
        card_pair hM_ne_M1, hcard_p1] at hle
      omega
    · omega
  -- So `2 ≤ j₀ - 1` (`1 ≤ j₀ - 2`) and `D₀ = M ∪ M1` has uniform degree `dD ∈ {2, 3, 4}`!
  have hdeg_D0_unif : ∃ dD, (dD = 2 ∨ dD = 3 ∨ dD = 4) ∧ ∀ y ∈ D₀, T.toGraph.degree y = dD := by
    rcases isSplitPair_dichotomy hT.isLR (by omega) (by omega : j₀ - 1 < Fintype.card (LRVertex T))
        hsp_j1 with ⟨h1, _, _⟩ | ⟨_, _, hsame⟩
    · omega
    · obtain ⟨x4, hx4⟩ := T.pSet_nonempty (m := 4) (by omega)
      have hge2 : 2 ≤ T.toGraph.degree x4 := by
        rw [T.degree_of_mem_pSet ha2 hab hb (by
          omega) hx4]; simp only [LRTemplate.pairDegVal_eq_sum]
        simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 4 + 1 < T.nP by omega,
          ↓reduceIte]; omega
      have hle4 := hmax x4
      exact ⟨T.toGraph.degree x4, by omega, fun y hy ↦ hsame y hy x4 (mem_union_left _ hx4)⟩
  obtain ⟨dD, hdD_cases, hdeg_D0⟩ := hdeg_D0_unif
  have hπ_j2' : colorPartition T.toGraph (j₀ - 2) =
      insert D₀ (((colorPartition T.toGraph (j₀ - 1)).erase M).erase M1) := by
    simpa [show j₀ - 1 - 1 = j₀ - 2 by rfl, D₀] using hπ_j2
  have hj2_lt : (j₀ - 2) + 1 < Fintype.card (LRVertex T) := by omega
  have hCr_j2' : splitClass hT.isLR (j₀ - 2) hj2_lt = D₀ := by convert hCr_j2 using 2
  have hD0_mem_j2 : D₀ ∈ colorPartition T.toGraph (j₀ - 2) := by
    rw [hπ_j2']; exact mem_insert_self _ _
  have hU1_mem_j2 : U₁ ∈ colorPartition T.toGraph (j₀ - 2) := by
    rw [hπ_j2']; exact mem_insert_of_mem (mem_erase.2 ⟨hM1_ne_U1.symm,
      mem_erase.2 ⟨hM_ne_U1.symm, hU1_mem_j1⟩⟩)
  have hsing_mem_j2 : ∀ s : Fin T.nS, s ≠ sq → T.singSet s ∈ colorPartition T.toGraph (j₀ - 2) :=
    fun s hne ↦ by
      have hs_j0 : T.singSet s ∈ colorPartition T.toGraph j₀ := by
        rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
          mem_union_left _ <| mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s,
            fun e ↦ hne (Option.some.inj (hsq.symm.trans e)).symm⟩, rfl⟩
      have hne_c4 : T.singSet s ≠ T.c4 0 := fun e ↦ by
        have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
        simp only [LRTemplate.c4_eq_union] at hc
        rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
          T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega
      have hne_B0 : T.singSet s ≠ E.chainClass 0 := fun e ↦ by
        have hc := congrArg Finset.card e
        rw [T.card_singSet, E.chainClass_card (Nat.zero_le _)] at hc; simp at hc
      have hne_M : T.singSet s ≠ M := fun e ↦ by
        have hc := congrArg Finset.card e; rw [T.card_singSet, T.card_pSet (by omega)] at hc; omega
      have hne_M1 : T.singSet s ≠ M1 := fun e ↦ by
        have hc := congrArg Finset.card e; dsimp [M1] at hc
        rw [T.card_singSet, card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
          T.card_pSet (by omega), T.card_singSet] at hc; omega
      rw [hπ_j2', hπ_j1]
      exact mem_insert_of_mem (mem_erase.2 ⟨hne_M1, mem_erase.2 ⟨hne_M,
        mem_insert_of_mem (mem_erase.2 ⟨hne_B0, mem_erase.2 ⟨hne_c4, hs_j0⟩⟩)⟩⟩)
  have hsing_ne_D0 : ∀ s : Fin T.nS, T.singSet s ≠ D₀ := fun s e ↦ by
    have hc := congrArg Finset.card e; dsimp [D₀, M, M1] at hc
    rw [T.card_singSet, card_union_of_disjoint hdisj_MM1, T.card_pSet (by omega),
      card_union_of_disjoint (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega),
      T.card_singSet] at hc; omega
  have hsing_ne_U1 : ∀ s : Fin T.nS, T.singSet s ≠ U₁ := fun s e ↦ by
    have hc := congrArg Finset.card e; rw [T.card_singSet, card_union_of_disjoint d_c4_B0,
      E.chainClass_card (Nat.zero_le _)] at hc; simp at hc
  have hD0_ne_U1 : D₀ ≠ U₁ := fun e ↦
    Finset.disjoint_left.1 hdisj_U1D0
      (mem_union_right _ (E.chainClass_nonempty (Nat.zero_le _)).choose_spec)
      (e.symm ▸ mem_union_right _ (E.chainClass_nonempty (Nat.zero_le _)).choose_spec)
  have hsub_D0 : M ⊆ splitClass hT.isLR (j₀ - 2) hj2_lt ∧
      M1 ⊆ splitClass hT.isLR (j₀ - 2) hj2_lt := by
    rw [hCr_j2']; exact ⟨subset_union_left, subset_union_right⟩
  have gM_D0 : classDeg T.toGraph M D₀ = some (T.intr 4).toNat := by
    simpa [D₀] using
      classDeg_union_right hdisj_MM1 (T.classDeg_pSet_self ha2 hab (by omega)) gM_M1.1
  have gM1_s : ∀ s : Fin T.nS, s ≠ sq →
      classDeg T.toGraph M1 (T.singSet s) = some (T.singEdge sq s).toNat := fun s hne ↦ by
    have h1 := (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s).1
    rw [hM1_bal_sing s hne] at h1
    exact classDeg_union_left h1 (T.classDeg_singSet_singSet ha2 hab sq s)
  have gM_s : ∀ s : Fin T.nS, classDeg T.toGraph M (T.singSet s) = some (T.sp s 4).toNat :=
    fun s ↦ (T.classDeg_pSet_singSet ha2 hab (i := 4) (by omega) s).1
  have hpairs_in_UD : ∀ i < T.nP, T.pSet i ⊆ U₁ ∪ D₀ := fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ((subset_union_left : T.pSet 0 ⊆ T.pSet 0 ∪ T.c4 1).trans
        (hchain0.symm ▸ Subset.rfl)).trans (subset_union_right.trans subset_union_left)
    · exact (subset_union_left.trans subset_union_right).trans subset_union_right
    · intro x hx
      exact mem_union_left _ (mem_union_right _
        (hchain0 ▸ mem_union_right _ (mem_union_left _ ((show (2 : ℕ) = T.a - 1 by omega) ▸ hx))))
    · rw [← ha_3]; exact (subset_union_left.trans subset_union_left).trans subset_union_left
    · exact subset_union_left.trans subset_union_right
    · rw [← hb_5]; exact (subset_union_right.trans subset_union_left).trans subset_union_left
    · intro x hx
      exact mem_union_left _ (mem_union_right _
        (hchain0 ▸ mem_union_right _ (mem_union_right _ ((show (6 : ℕ) = T.b + 1 by omega) ▸ hx))))
  rcases hdD_cases with rfl | rfl | rfl
  · -- **`dD = 2`**: `D₀` has `degInto U₁ = 2 = deg` everywhere, so `U₁ ∪ D₀` is closed → `univ`,
    -- and then `D₀` is balanced wrt BOTH `U₁` and `D₀`!
    have hD0_cl : ∀ y ∈ D₀, degInto T.toGraph (U₁ ∪ D₀) y = 2 := fun y hy ↦ by
      have h2 : degInto T.toGraph U₁ y = 2 := by
        rcases mem_union.1 hy with hM | hM1
        · exact (classDeg_eq_some_iff.1 gM_U1).2 y hM
        · exact (classDeg_eq_some_iff.1 gM1_U1).2 y hM1
      have hge := h2 ▸ degInto_mono (G := T.toGraph) (subset_union_left : U₁ ⊆ U₁ ∪ D₀) y
      have hle := (degInto_le_degree (U₁ ∪ D₀) y).trans (hdeg_D0 y hy).le; omega
    have hUD_univ : U₁ ∪ D₀ = univ := by
      by_contra hne
      exact not_degInto_eq_degree_of_isLongRefinement hT.isLR
        ⟨.inr sq, mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_singleton_self _)))⟩
        hne fun v hv ↦ (mem_union.1 hv).elim (fun h ↦ (hU1_cl v h).trans (hdeg_U1 v h).symm)
          (fun h ↦ (hD0_cl v h).trans (hdeg_D0 v h).symm)
    -- Now `colorPartition (j₀ - 2) = {U₁, D₀}` (`hUD_univ`), and `D₀` is balanced wrt BOTH `U₁` and
    -- `D₀`!
    have hD0_bal_D0 : classDeg T.toGraph D₀ D₀ = some 0 :=
      classDeg_eq_some_iff.2
        ⟨(singleton_nonempty _).mono (subset_union_right.trans subset_union_right),
        fun y hy ↦ by
          have h2 : degInto T.toGraph U₁ y = 2 := (mem_union.1 hy).elim
            ((classDeg_eq_some_iff.1 gM_U1).2 y) ((classDeg_eq_some_iff.1 gM1_U1).2 y)
          have htot := hD0_cl y hy; rw [degInto_union hdisj_U1D0, h2] at htot; omega⟩
    have hD0_bal_U1 : classDeg T.toGraph D₀ U₁ = some 2 := classDeg_union_left gM_U1 gM1_U1
    have hD0_all_bal : ∀ A' ∈ colorPartition T.toGraph (j₀ - 2), IsBalancedWrt T.toGraph D₀ A' := by
      intro A' hA'm
      have hA'_in : A' = U₁ ∨ A' = D₀ := by
        obtain ⟨v, hv⟩ := nonempty_of_mem_colorPartition hA'm
        have hv_in : v ∈ U₁ ∪ D₀ := hUD_univ ▸ mem_univ v
        rcases mem_union.1 hv_in with hvU | hvD
        · left
          exact (eq_colorClass_of_mem hA'm hv).symm.trans (eq_colorClass_of_mem hU1_mem_j2 hvU)
        · right
          exact (eq_colorClass_of_mem hA'm hv).symm.trans (eq_colorClass_of_mem hD0_mem_j2 hvD)
      rcases hA'_in with rfl | rfl
      · exact isBalancedWrt_of_classDeg_some hD0_bal_U1
      · exact isBalancedWrt_of_classDeg_some hD0_bal_D0
    have hunb_in : IsUnbalancedIn T.toGraph (j₀ - 2) D₀ :=
      ((lem_work_backwards hT.isLR hT.hcard_gt1 hj2_lt).1 D₀ hD0_mem_j2).2 hCr_j2'.symm
    exact (notMem_colorPartition_succ_iff hD0_mem_j2).2 hunb_in
      ((mem_colorPartition_succ_iff hD0_mem_j2).2 hD0_all_bal)
  · -- **`dD = 3`**: either `intr 4 = true` (`not_extra_sing_of_deg3_split_M1`) or `sp s 4 = true`.
    obtain ⟨x4, hx4⟩ := T.pSet_nonempty (m := 4) (by omega)
    have hd4 := (hdeg_D0 x4 (mem_union_left _ hx4)).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hx4)
    simp only [LRTemplate.pairDegVal_eq_sum] at hd4
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 4 + 1 < T.nP by omega, ↓reduceIte,
      show 4 ≠ T.a by omega, show 4 ≠ T.b by omega, or_self,
      (T.k22Count_eq_zero_iff 4).2 (fun j ↦ by
        by_cases hj : j < 7
        · exact hkc_all7 4 (by decide) j hj
        · simp [LRTemplate.k22_eq_dite, show ¬ (j < T.nP) by omega])] at hd4
    cases hi4 : T.intr 4
    · exact lem_d_eq_l_layout4_mid0_d3_false E hmax hd hb2 ha_3 hb_5 hnP7 hsp_sq6 hsp_sq_other
        hk14_sp4 hM1_bal_sing hsp_singAtQ_U1 hU1_no_sing hdisj_MM1 gM_U1 gM1_U1 gM_s gM1_s
        (by omega) hj2_lt hU1_mem_j2 hD0_mem_j2 hD0_ne_U1 hsing_mem_j2 hsing_ne_U1 hsing_ne_D0
        hsub_D0 hdeg_D0 (by simp [hi4] at hd4; omega)
    · -- `intr 4 = true`: `degInto (D₀ ∪ U₁) = 3` on `M` → `not_extra_sing_of_deg3_split_M1`!
      refine E.not_extra_sing_of_deg3_split_M1 hmax (r := j₀ - 2) (by omega) hj2_lt hsq
        (show IsSplitPair T.toGraph (j₀ - 2 + 1) M (T.pSet (E.c - 1) ∪ T.singSet sq) by
          rw [show j₀ - 2 + 1 = j₀ - 1 by omega, show E.c - 1 = 1 by omega]; exact hsp_j1)
        (Or.inr ⟨hU1_mem_j2, by simpa [show E.c - 1 = 1 by omega, D₀] using hD0_ne_U1.symm,
          Or.inl ⟨2, hdeg_U1, gM_U1, by simpa [show E.c - 1 = 1 by omega] using gM1_U1⟩⟩)
        (fun i hi ↦ by
          rw [union_comm, show E.c - 1 = 1 by omega]; exact hpairs_in_UD i hi)
        (fun s hs ↦ by
          rw [show E.c - 1 = 1 by omega] at hs
          rcases mem_union.1 hs with hM | hM1
          · simp [M, LRTemplate.pSet_eq_dite,
            LRTemplate.pairSet_eq_pair] at hM; split_ifs at hM <;> simp at hM
          · rcases mem_union.1 hM1 with hp | hss
            · simp [LRTemplate.pSet_eq_dite,
              LRTemplate.pairSet_eq_pair] at hp; split_ifs at hp <;> simp at hp
            · exact Sum.inr.inj (mem_singleton.1 hss))
        (fun s hs ↦ absurd hs (hU1_no_sing s))
        (fun y hy ↦ by rw [show E.c - 1 = 1 by omega] at hy; exact hdeg_D0 y hy)
        (fun u hu ↦ by
          rw [union_comm, show E.c - 1 = 1 by omega]
          have hge := degInto_mono (G := T.toGraph)
            (union_subset subset_union_left (subset_union_left.trans subset_union_right) :
              U₁ ∪ M ⊆ U₁ ∪ D₀) u
          rw [degInto_union (disjoint_of_mem_colorPartition hU1_mem_j1 hM_mem_j1 hM_ne_U1.symm),
            (classDeg_eq_some_iff.1 gM_U1).2 u hu,
            (classDeg_eq_some_iff.1 (T.classDeg_pSet_self ha2 hab (by omega))).2 u hu, hi4,
            Bool.toNat_true] at hge
          have hle := (degInto_le_degree (G := T.toGraph) (U₁ ∪ D₀) u).trans
            (hdeg_D0 u (mem_union_left _ hu)).le
          change degInto T.toGraph (U₁ ∪ D₀) u = 3
          omega)
        (fun z hz ↦ ⟨Or.inr (hdeg_U1 z hz), by
          rw [union_comm, show E.c - 1 = 1 by omega, hdeg_U1 z hz]; exact hU1_cl z hz⟩)
  · exact lem_d_eq_l_layout4_mid0_d4 E hmax hd hb2 ha_3 hb_5 hnP7 hsp_sq6 hsp_sq_other hk14_sp4
      hkc_all7 hM1_bal_sing hsp_singAtQ_U1 hU1_no_sing hdisj_MM1 hdisj_U1D0 gM_U1 gM1_U1 gM_M1
      gM_D0 gM_s gM1_s (by omega) hj2_lt hU1_mem_j2 hD0_mem_j2 hD0_ne_U1 hsing_mem_j2 hsing_ne_U1
      hsing_ne_D0 hsub_D0 hdeg_D0

end DLLayout4Mid0

end Papers.arxiv_2510_20802
