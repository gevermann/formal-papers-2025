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

public import Papers.arxiv_2510_20802.MaxDegreeFourDGT11Deg4

/-!
# Section 5 Case `d ∈ {ℓ + 1, ℓ + 2}`, Lemma 5.11 `deg = 4` `s₃ ≠ c` Refutation

This module refutes the `s₃ ≠ c` subbranch of Subcase 3 (`sp s₀ (a + 1) = false,
intr (a + 1) = false`) in the `deg(D₀) = 4` branch of **Lemma 5.11** (`lem:Pa+1sing`,
`main.tex:1314-1345`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DGT11Deg4S3NeC

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

private lemma not_mem_pSet_inr'' (T : LRTemplate) (s : Fin T.nS) (k : ℕ) :
    (.inr s : LRVertex T) ∉ T.pSet k := fun h ↦ by
  simp only [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at h
  split_ifs at h <;> simp at h

private lemma StandardEndData.dgt11_s3_ne_c_setup (hd2 : E.d = T.ell + 2) :
    2 ≤ T.a ∧ T.a < T.b ∧ T.b < T.nP ∧ E.lp = T.ell ∧ E.c = E.d + E.t ∧
      T.a = E.d + T.ell + E.t ∧ T.b + T.ell = T.nP - 1 ∧
      E.chainClass 0 = T.pSet (E.d - 1 - T.ell) ∪ T.c4 0 := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, _, hchain0, _, _, _⟩ := E.d_gt_ell_setup (by omega)
  exact ⟨ha2, hab, hb, hlp_eq, hc_eq, ha_eq, by simp only [LRTemplate.ell_eq_sub]; omega, hchain0⟩

include hmax in
private theorem StandardEndData.l12_Pa1_deg4_case3_s3_ne_c_lp0 (hd2 : E.d = T.ell + 2)
    (hb2 : T.b = T.a + 2) {s₀ c u v s₃ : Fin T.nS} (huv : u ≠ v) (hc0 : c ≠ s₀)
    (hcu : c ≠ u) (hcv : c ≠ v) (hs30 : s₃ ≠ s₀) (hs3c : s₃ ≠ c) (hs0_nq : E.singQ ≠ some s₀)
    (hcnq : E.singQ ≠ some c) (hunq : E.singQ ≠ some u) (hvnq : E.singQ ≠ some v)
    (hs3nq : E.singQ ≠ some s₃) (hsp_u : T.sp u (T.a + 1) = true)
    (hse_c : T.singEdge s₀ c = true) (hse_u : T.singEdge s₀ u = false)
    (hse_v : T.singEdge s₀ v = true) (hse_v3 : T.singEdge v s₃ = true)
    (ht1_props : E.t = 1 → ∀ sq, E.singQ = some sq →
      T.sp sq (T.a + 1) = false ∧ T.sp s₀ (E.c - 1) = false ∧ T.singEdge sq s₀ = false)
    (hM1_mod3 : ∀ sq : Fin T.nS, E.singQ = some sq → ∀ s : Fin T.nS, E.singQ ≠ some s →
      T.sp s (E.c - 1) = T.singEdge sq s ∧
      degInto T.toGraph (T.pSet (E.c - 1) ∪ T.singSet sq) (.inr s) =
        3 * (T.sp s (E.c - 1)).toNat)
    (hdeg_D0_4 : ∀ x ∈ T.pSet (T.a + 1) ∪ T.singSet s₀, T.toGraph.degree x = 4)
    (hc_se_only : ∀ s : Fin T.nS, T.singEdge c s = true → s = s₀ ∨ s = s₃)
    (hs3_se_only : ∀ s : Fin T.nS, T.singEdge s₃ s = true → s = v ∨ s = c)
    (hj0_ge6 : 6 ≤ E.q - T.ell - 1) (hj5_lt : (E.q - T.ell - 1 - 5) + 1 < Fintype.card (LRVertex T))
    (hdisj_D0_s3 : Disjoint (T.pSet (T.a + 1) ∪ T.singSet s₀) (T.singSet s₃))
    (hM_j4 : T.singSet u ∪ T.singSet v ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 4))
    (hsing_j4 : ∀ s : Fin T.nS, s ≠ s₀ → s ≠ u → s ≠ v → s ≠ s₃ → E.singQ ≠ some s →
      T.singSet s ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 4))
    (hU_deg4 : ∀ x ∈ E.chainClass 0 ∪ T.pSet 0, T.toGraph.degree x = 4)
    (hU_cl_step : ∀ x ∈ E.chainClass 0 ∪ T.pSet 0,
      degInto T.toGraph ((E.chainClass 0 ∪ T.pSet 0) ∪
        ((T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet s₃ ∪ T.singSet c) ∪
        if 0 < E.lp + E.t then E.chainClass 1 else ∅) x = 4)
    (hdeg_ch1 : ∀ x ∈ E.chainClass 1, T.toGraph.degree x = 4)
    (hUm4 : E.chainClass 0 ∪ T.pSet 0 ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 4))
    (hCr_j5' : splitClass hT.isLR (E.q - T.ell - 1 - 5) hj5_lt =
      (E.chainClass 0 ∪ T.pSet 0) ∪ E.chainClass 1)
    (hπ_j5 : colorPartition T.toGraph (E.q - T.ell - 1 - 5) =
      insert ((E.chainClass 0 ∪ T.pSet 0) ∪ E.chainClass 1)
        (((colorPartition T.toGraph (E.q - T.ell - 1 - 4)).erase (E.chainClass 0 ∪ T.pSet 0)).erase
          (E.chainClass 1)))
    (hUch1_j5 : (E.chainClass 0 ∪ T.pSet 0) ∪ E.chainClass 1 ∈
      colorPartition T.toGraph (E.q - T.ell - 1 - 5))
    (hDpart_j5 : (T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet s₃ ∈
      colorPartition T.toGraph (E.q - T.ell - 1 - 5))
    (gDpart_U1_0 : classDeg T.toGraph (E.chainClass 1)
      ((T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet s₃) = some 0)
    (hu_Dpart : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (E.q - T.ell - 1 - 5) hj5_lt)
      ((T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet s₃))
    (gU_Uch1 : classDeg T.toGraph (E.chainClass 0 ∪ T.pSet 0)
      ((E.chainClass 0 ∪ T.pSet 0) ∪ E.chainClass 1) = some 3)
    (hK_pos : 0 < E.lp + E.t) (hlp0 : E.lp = 0) (ht1 : E.t = 1) : False := by
  obtain ⟨ha2, hab, hb, hlp_eq, hc_eq, ha_eq, hbl, hchain0⟩ := E.dgt11_s3_ne_c_setup hd2
  let j₀ := E.q - T.ell - 1; let D₀ := T.pSet (T.a + 1) ∪ T.singSet s₀
  let D_part := D₀ ∪ T.singSet s₃; let D_all := D_part ∪ T.singSet c
  let M := T.singSet u ∪ T.singSet v; let U := E.chainClass 0 ∪ T.pSet 0
  obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
  have hspec := E.ht1_spec sq hsq
  let M1 := T.pSet (E.c - 1) ∪ T.singSet sq
  have hch1_eq : E.chainClass 1 = M1 := by simp [StandardEndData.chainClass_eq_ite, hlp0, hsq, M1]
  have hM1_all_in_U1 : T.sp sq E.c = true ∨ T.sp sq (E.c - 1) = true →
      ∀ y ∈ M1, degInto T.toGraph (U ∪ M1) y = 4 := by
    intro hcase y hy
    rcases hcase with h1B | h1A
    · have gM1_ch0 : classDeg T.toGraph M1 (E.chainClass 0) = some 4 := by
        have hch0_c6 : T.c6 E.d E.c 0 = E.chainClass 0 := by
          simp [StandardEndData.chainClass_eq_ite, hlp0]
        simpa [M1, hch0_c6, h1B] using hspec.2.2.2.2.2.2.2.2.2.1
      exact le_antisymm ((degInto_le_degree _ _).trans (hdeg_ch1 y (hch1_eq ▸ hy)).le)
        (((classDeg_eq_some_iff.1 gM1_ch0).2 y hy).ge.trans
          (degInto_mono (G := T.toGraph) (subset_union_left.trans subset_union_left) y))
    · by_cases h1B : T.sp sq E.c = true
      · have gM1_ch0 : classDeg T.toGraph M1 (E.chainClass 0) = some 4 := by
          have hch0_c6 : T.c6 E.d E.c 0 = E.chainClass 0 := by
            simp [StandardEndData.chainClass_eq_ite, hlp0]
          simpa [M1, hch0_c6, h1B] using hspec.2.2.2.2.2.2.2.2.2.1
        exact le_antisymm ((degInto_le_degree _ _).trans (hdeg_ch1 y (hch1_eq ▸ hy)).le)
          (((classDeg_eq_some_iff.1 gM1_ch0).2 y hy).ge.trans
            (degInto_mono (G := T.toGraph) (subset_union_left.trans subset_union_left) y))
      · have hsqc_f : T.sp sq E.c = false := Bool.eq_false_iff.2 h1B
        have hsqn_t : T.sp sq (T.nP - 1) = true := by
          have h := hspec.2.2.2.2.2.1; rw [hsqc_f] at h; exact h
        obtain ⟨_, _, hse_sq0⟩ := hT.sing_full_of_two_pairs hmax
          (by omega : E.c - 1 ≠ T.nP - 1) h1A hsqn_t
        have hspc_c1 : T.spCount (E.c - 1) = 1 := by
          have f : univ.filter (fun s : Fin T.nS ↦ T.sp s (E.c - 1)) = {sq} :=
            eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, h1A⟩, fun s hs ↦ by
              by_contra hne
              have hbe := (hM1_mod3 sq hsq s
                (fun e ↦ hne (Option.some.inj (hsq.symm.trans e)).symm)).1
              rw [hse_sq0 s] at hbe; rw [(mem_filter.1 hs).2] at hbe; cases hbe⟩
          simp only [LRTemplate.spCount_eq_card]; rw [f, card_singleton]
        refine (degInto_eq_degree_of_adj_mem fun w hadj ↦ ?_).trans (hdeg_ch1 y (hch1_eq ▸ hy))
        rcases w with ⟨j, β⟩ | s'
        · have hj : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = E.c - 1 ∨ j.1 = T.a ∨ j.1 = T.a + 1 ∨
              j.1 = T.b := by
            have := j.2; omega
          have hmj : (.inl (j, β) : LRVertex T) ∈ T.pSet j.1 := by
            cases β <;> simp [LRTemplate.pSet_eq_dite, j.2, LRTemplate.pairSet_eq_pair]
          rcases hj with h0 | h1 | h2 | ha' | ha1 | hb'
          · exact mem_union_left _ (mem_union_right _ (h0 ▸ hmj))
          · refine mem_union_left _ (mem_union_left _ ?_)
            rw [hchain0, show E.d - 1 - T.ell = 1 by omega]
            exact mem_union_left _ (h1 ▸ hmj)
          · exact mem_union_right _ (mem_union_left _ (h2 ▸ hmj))
          · refine mem_union_left _ (mem_union_left _ ?_)
            rw [hchain0, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
            exact mem_union_right _ (mem_union_left _ (ha' ▸ hmj))
          · exfalso
            have g0 := (classDeg_eq_some_iff.1 gDpart_U1_0).2 y (hch1_eq ▸ hy)
            exact (degInto_eq_zero_iff.1 g0) _
              (mem_union_left _ (mem_union_left _ (ha1 ▸ hmj))) hadj
          · refine mem_union_left _ (mem_union_left _ ?_)
            rw [hchain0, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
            exact mem_union_right _ (mem_union_right _ (hb' ▸ hmj))
        · rcases mem_union.1 hy with hp | hs
          · obtain ⟨β, hy_eq⟩ := (T.mem_pSet_iff (by omega)).1 hp
            rw [hy_eq, T.toGraph_adj_iff ha2 hab] at hadj
            simp only [LRTemplate.adjBool_eq_match] at hadj
            have hsp' : T.sp s' (E.c - 1) = true := by
              simpa [LRTemplate.sp_eq_dite, show E.c - 1 < T.nP by omega] using hadj
            exact mem_union_right _ (mem_union_right _
              ((T.eq_of_spCount_eq_one hspc_c1 hsp' h1A) ▸ mem_singleton_self _))
          · rw [mem_singleton.1 hs, T.toGraph_adj_iff ha2 hab] at hadj
            simp only [LRTemplate.adjBool_eq_match] at hadj; rw [hse_sq0 s'] at hadj; cases hadj
  by_cases hM1_cl : T.sp sq E.c = true ∨ T.sp sq (E.c - 1) = true
  · -- `M_1` has all 4 neighbors in `U ∪ M_1` → 3 unbalanced classes at `j₀ - 6`!
    have hM1_4 := hM1_all_in_U1 hM1_cl
    have hu_self : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 5) hj5_lt)
        (U ∪ E.chainClass 1) := by
      rw [hCr_j5']
      exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gU_Uch1
        (classDeg_eq_some_iff.2 ⟨E.chainClass_nonempty hK_pos, fun y hy ↦ by
          rw [hch1_eq]; exact hM1_4 y (hch1_eq ▸ hy)⟩) (by decide)
    have hsp_j5 : IsSplitPair T.toGraph (j₀ - 5) (U ∪ E.chainClass 1) D_part :=
      (isSplitPair_of_two_unbalanced hT.isLR (by omega) hj5_lt
        hUch1_j5 hDpart_j5 (fun e ↦ by
          have hm : (.inr s₀ : LRVertex T) ∈ U ∪ E.chainClass 1 := by
            rw [e]; exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
          rcases mem_union.1 hm with hU' | h1
          · simp only [U, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr'',
            or_self] at hU'
          · rw [hch1_eq] at h1; rcases mem_union.1 h1 with hp | hs
            · exact not_mem_pSet_inr'' T s₀ _ hp
            · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq))
        hu_self hu_Dpart).1
    have hUMD_ne_univ : (U ∪ E.chainClass 1) ∪ D_part ≠ univ := fun e ↦ by
      have hm : (.inr c : LRVertex T) ∈ (U ∪ E.chainClass 1) ∪ D_part := e ▸ mem_univ _
      simp only [mem_union, hch1_eq, U, hchain0, LRTemplate.c4_eq_union, M1, D_part, D₀,
        not_mem_pSet_inr'', or_self, false_or] at hm
      rcases hm with hsq' | (h0' | h3')
      · exact hcnq ((Sum.inr.inj (mem_singleton.1 hsq')) ▸ hsq)
      · exact hc0 (Sum.inr.inj (mem_singleton.1 h0'))
      · exact hs3c (Sum.inr.inj (mem_singleton.1 h3')).symm
    have hj0_ge7 : 7 ≤ j₀ := by
      rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega) (by dsimp [j₀]; omega) hsp_j5 with
        ⟨_, hu, _⟩ | ⟨h2, _, _⟩
      · exact absurd hu hUMD_ne_univ
      · omega
    have hj6_lt : (j₀ - 6) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
    obtain ⟨_, _, _, hCr_j6, hπ_j6⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
      hj6_lt (by rw [show (j₀ - 6) + 1 = j₀ - 5 by dsimp [j₀]; omega]; exact hsp_j5)
    rw [Nat.add_sub_cancel, show (j₀ - 6) + 1 = j₀ - 5 by dsimp [j₀]; omega] at hπ_j6
    have hCr_j6' : splitClass hT.isLR (j₀ - 6) hj6_lt = (U ∪ E.chainClass 1) ∪ D_part := by
      simpa only [Nat.add_sub_cancel] using hCr_j6
    have hUMD_j6 : (U ∪ E.chainClass 1) ∪ D_part ∈ colorPartition T.toGraph (j₀ - 6) := by
      rw [hπ_j6]; exact mem_insert_self _ _
    have hc_j6 : T.singSet c ∈ colorPartition T.toGraph (j₀ - 6) := by
      have hc_j5 : T.singSet c ∈ colorPartition T.toGraph (j₀ - 5) := by
        rw [hπ_j5]
        exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
          have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three (m := 1) hK_pos
          rw [T.card_singSet] at hc; omega,
          mem_erase.2 ⟨fun e ↦ by
            have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
            have hge := (E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)).trans
              (card_le_card (subset_union_left : E.chainClass 0 ⊆ U)); omega,
            hsing_j4 c hc0 hcu hcv hs3c.symm hcnq⟩⟩)
      rw [hπ_j6]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
        have hc := congrArg Finset.card e; rw [T.card_singSet, card_union_of_disjoint hdisj_D0_s3,
          card_union_of_disjoint (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega),
          T.card_singSet, T.card_singSet] at hc; omega,
        mem_erase.2 ⟨fun e ↦ by
          have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
          have hge := (E.card_chainClass_ge_three (m := 1) hK_pos).trans
            (card_le_card (subset_union_right : E.chainClass 1 ⊆ U ∪ E.chainClass 1)); omega,
          hc_j5⟩⟩)
    have hM_j6 : M ∈ colorPartition T.toGraph (j₀ - 6) := by
      have hM_j5 : M ∈ colorPartition T.toGraph (j₀ - 5) := by
        rw [hπ_j5]
        exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
          have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three (m := 1) hK_pos
          rw [card_union_of_disjoint (T.singSet_disjoint huv),
            T.card_singSet, T.card_singSet] at hc; omega,
          mem_erase.2 ⟨fun e ↦ by
            have hc := congrArg Finset.card e
            rw [card_union_of_disjoint (T.singSet_disjoint huv),
              T.card_singSet, T.card_singSet] at hc
            have hge := (E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)).trans
              (card_le_card (subset_union_left : E.chainClass 0 ⊆ U)); omega, hM_j4⟩⟩)
      rw [hπ_j6]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
        have hc := congrArg Finset.card e; rw [card_union_of_disjoint hdisj_D0_s3,
          card_union_of_disjoint (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega),
          T.card_singSet, T.card_singSet, card_union_of_disjoint (T.singSet_disjoint huv),
          T.card_singSet, T.card_singSet] at hc; omega,
        mem_erase.2 ⟨fun e ↦ by
          have hc := congrArg Finset.card e
          rw [card_union_of_disjoint (T.singSet_disjoint huv),
            T.card_singSet, T.card_singSet] at hc
          have hge := (E.card_chainClass_ge_three (m := 1) hK_pos).trans
            (card_le_card (subset_union_right : E.chainClass 1 ⊆ U ∪ E.chainClass 1)); omega,
          hM_j5⟩⟩)
    have hsq_in_Cr : (.inr sq : LRVertex T) ∈ (U ∪ E.chainClass 1) ∪ D_part :=
      mem_union_left _ (mem_union_right _ (hch1_eq ▸ mem_union_right _ (mem_singleton_self _)))
    have hs0_in_Cr : (.inr s₀ : LRVertex T) ∈ (U ∪ E.chainClass 1) ∪ D_part :=
      mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_singleton_self _)))
    have hsq_cl4 : degInto T.toGraph ((U ∪ E.chainClass 1) ∪ D_part) (.inr sq) = 4 := by
      have h4 := hM1_4 (.inr sq) (mem_union_right _ (mem_singleton_self _))
      rw [← hch1_eq] at h4
      exact le_antisymm ((degInto_le_degree _ _).trans (hdeg_ch1 _ (hch1_eq ▸ mem_union_right _
        (mem_singleton_self _))).le)
        (h4.ge.trans (degInto_mono (G := T.toGraph) subset_union_left (.inr sq)))
    have hUMD_ge3 : 3 ≤ ((U ∪ E.chainClass 1) ∪ D_part).card :=
      (E.card_chainClass_ge_three (m := 1) hK_pos).trans
        (card_le_card ((subset_union_right : E.chainClass 1 ⊆ U ∪ E.chainClass 1).trans
          subset_union_left))
    have hUMD_ne_c : (U ∪ E.chainClass 1) ∪ D_part ≠ T.singSet c := fun e ↦ by
      have hc := congrArg Finset.card e; rw [T.card_singSet] at hc; omega
    have hUMD_ne_M : (U ∪ E.chainClass 1) ∪ D_part ≠ M := fun e ↦ by
      have hc := congrArg Finset.card e
      rw [card_union_of_disjoint (T.singSet_disjoint huv), T.card_singSet, T.card_singSet] at hc
      omega
    have hsq_zero_c : degInto T.toGraph (T.singSet c) (.inr sq) = 0 :=
      (adj_mem_and_degInto_zero_of_degInto_eq_degree
        (hsq_cl4.trans (hdeg_ch1 _ (hch1_eq ▸ mem_union_right _
          (mem_singleton_self _))).symm)).2
        (T.singSet c) (disjoint_of_mem_colorPartition hUMD_j6 hc_j6 hUMD_ne_c)
    have hsq_zero_M : degInto T.toGraph M (.inr sq) = 0 :=
      (adj_mem_and_degInto_zero_of_degInto_eq_degree
        (hsq_cl4.trans (hdeg_ch1 _ (hch1_eq ▸ mem_union_right _
          (mem_singleton_self _))).symm)).2
        M (disjoint_of_mem_colorPartition hUMD_j6 hM_j6 hUMD_ne_M)
    have hs0_c : degInto T.toGraph (T.singSet c) (.inr s₀) = 1 := by
      simpa [hse_c] using (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₀ c)).2
        (.inr s₀) (mem_singleton_self _)
    have hs0_M : degInto T.toGraph M (.inr s₀) = 1 := by
      rw [degInto_union (T.singSet_disjoint huv),
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₀ u)).2
          (.inr s₀) (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₀ v)).2
          (.inr s₀) (mem_singleton_self _),
        hse_u, hse_v]; rfl
    have hs0_self : degInto T.toGraph ((U ∪ E.chainClass 1) ∪ D_part) (.inr s₀) ≤ 2 := by
      have hdisj_cM : Disjoint (T.singSet c) M :=
        disjoint_of_mem_colorPartition hc_j6 hM_j6 (fun e ↦ by
          have hc := congrArg Finset.card e
          rw [card_union_of_disjoint (T.singSet_disjoint huv),
            T.card_singSet, T.card_singSet, T.card_singSet] at hc; omega)
      have hdisj_cr : Disjoint ((U ∪ E.chainClass 1) ∪ D_part) (T.singSet c ∪ M) :=
        disjoint_union_right.2
          ⟨disjoint_of_mem_colorPartition hUMD_j6 hc_j6 hUMD_ne_c,
           disjoint_of_mem_colorPartition hUMD_j6 hM_j6 hUMD_ne_M⟩
      have hsum := degInto_le_degree (G := T.toGraph)
        (((U ∪ E.chainClass 1) ∪ D_part) ∪ (T.singSet c ∪ M)) (.inr s₀)
      rw [degInto_union hdisj_cr, degInto_union hdisj_cM, hs0_c, hs0_M,
        hdeg_D0_4 (.inr s₀) (mem_union_right _ (mem_singleton_self _))] at hsum; omega
    exact not_three_unbalanced hT.isLR (by dsimp [j₀]; omega) hj6_lt hUMD_j6 hc_j6 hM_j6
      hUMD_ne_c hUMD_ne_M
      (fun e ↦ by
        have hc := congrArg Finset.card e
        rw [card_union_of_disjoint (T.singSet_disjoint huv),
          T.card_singSet, T.card_singSet, T.card_singSet] at hc; omega)
      (by rw [hCr_j6', isUnbalancedWrt_iff]; exact ⟨(.inr sq : LRVertex T), hsq_in_Cr,
        (.inr s₀ : LRVertex T), hs0_in_Cr, by omega⟩)
      (by rw [hCr_j6', isUnbalancedWrt_iff]; exact ⟨(.inr sq : LRVertex T), hsq_in_Cr,
        (.inr s₀ : LRVertex T), hs0_in_Cr, by omega⟩)
      (by rw [hCr_j6', isUnbalancedWrt_iff]; exact ⟨(.inr sq : LRVertex T), hsq_in_Cr,
        (.inr s₀ : LRVertex T), hs0_in_Cr, by omega⟩)
  · -- Layout 1A (`sp sq (c - 1) = false`): `sq` has 2 singletons `r₁ ≠ r₂` → 3 unbalanced!
    push Not at hM1_cl
    have hsqc_f : T.sp sq E.c = false := Bool.eq_false_iff.2 hM1_cl.1
    have hsqc1_f : T.sp sq (E.c - 1) = false := Bool.eq_false_iff.2 hM1_cl.2
    have hsqn_t : T.sp sq (T.nP - 1) = true := by
      have h := hspec.2.2.2.2.2.1; rw [hsqc_f] at h; exact h
    have hsp_sq_o : ∀ i < T.nP, i ≠ T.nP - 1 → T.sp sq i = false := fun i hi hnn ↦ by
      have : i = 0 ∨ i = 1 ∨ i = E.c - 1 ∨ i = E.c ∨ i = T.a + 1 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · cases b : T.sp sq 0
        · rfl
        · exfalso
          have hM1_q : M1 ∈ colorPartition T.toGraph E.q := by
            rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp [M1])
          have hP0_q1 : T.pSet 0 ∈ colorPartition T.toGraph (E.q - 1) := by
            rw [E.partition_q_pred]
            exact mem_union_left _ <| mem_union_right _ <|
              mem_image.2 ⟨0, mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩, rfl⟩
          have he := eq_of_isBalancedWrt_of_subsets (isBalancedWrt_of_mem_succ
            (show M1 ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
              rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hP0_q1)
            subset_union_left subset_union_right
            (T.classDeg_pSet_k22 ha2 hab (i := E.c - 1) (j := 0)
              (by omega) (by omega) (by omega) (by omega) (by omega))
            (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) sq).2
          rw [(hT.k22_zero_at_zero hmax (E.c - 1)).2, b] at he; simp at he
      · have h := hspec.2.2.2.2.2.2.1; rw [show E.d - 1 = 1 by omega, hsqc_f] at h; exact h
      · exact hsqc1_f
      · exact hsqc_f
      · exact (ht1_props ht1 sq hsq).1
    have hspc_sq1 : T.singPairCount sq = 1 := by
      have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {T.nP - 1} := by
        ext i; simp only [mem_filter, mem_range, mem_singleton]
        refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsqn_t⟩⟩
        by_contra hnn; rw [hsp_sq_o i hi hnn] at hs; cases hs
      simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
    have hss_sq2 : T.singSingCount sq = 2 := by
      have hdeg := T.degree_sing_eq ha2 hab sq
      have h4 := hdeg_ch1 (.inr sq) (hch1_eq ▸ mem_union_right _ (mem_singleton_self _)); omega
    obtain ⟨r₁, r₂, hr₁, hr₂, hr12⟩ := one_lt_card_iff.1 (by
      simp only [LRTemplate.singSingCount_eq_card] at hss_sq2; omega :
      1 < (univ.filter (fun s : Fin T.nS ↦ T.singEdge sq s)).card)
    have hse1 : T.singEdge sq r₁ = true := (mem_filter.1 hr₁).2
    have hse2 : T.singEdge sq r₂ = true := (mem_filter.1 hr₂).2
    have hr_ok : ∀ r : Fin T.nS, T.singEdge sq r = true →
        r ≠ s₀ ∧ r ≠ c ∧ r ≠ u ∧ r ≠ v ∧ r ≠ s₃ ∧ r ≠ sq ∧ E.singQ ≠ some r := fun r hse ↦ by
      have hrsq : r ≠ sq := fun e ↦ by rw [e, T.singEdge_irrefl] at hse; cases hse
      have hrnq : E.singQ ≠ some r := fun e ↦ hrsq (Option.some.inj (hsq.symm.trans e)).symm
      have hr0 : r ≠ s₀ := fun e ↦ by rw [e, (ht1_props ht1 sq hsq).2.2] at hse; cases hse
      have hrc : r ≠ c := fun e ↦ by
        rcases hc_se_only sq ((T.singEdge_symm c sq).trans (e ▸ hse)) with h | h
        · exact absurd (h ▸ hsq) hs0_nq
        · exact absurd (h ▸ hsq) hs3nq
      have hr3 : r ≠ s₃ := fun e ↦ by
        rcases hs3_se_only sq ((T.singEdge_symm s₃ sq).trans (e ▸ hse)) with h | h
        · exact absurd (h ▸ hsq) hvnq
        · exact absurd (h ▸ hsq) hcnq
      have hru : r ≠ u := fun e ↦ by
        rw [e] at hse; obtain ⟨hbe, hd3⟩ := hM1_mod3 sq hsq u hunq
        rw [hse] at hbe; rw [hbe] at hd3
        have hdisj_Pa1_M1 : Disjoint (T.pSet (T.a + 1)) M1 :=
          disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint_singSet _ _⟩
        have hsum := degInto_le_degree (G := T.toGraph) (T.pSet (T.a + 1) ∪ M1) (.inr u)
        rw [degInto_union hdisj_Pa1_M1, hd3,
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega)
            u).2).2 (.inr u) (mem_singleton_self _), hsp_u] at hsum
        have hmax_u := hmax (.inr u); simp only [Bool.toNat_true] at hsum; omega
      have hrv : r ≠ v := fun e ↦ by
        rw [e] at hse; obtain ⟨hbe, hd3⟩ := hM1_mod3 sq hsq v hvnq
        rw [hse] at hbe; rw [hbe] at hd3
        have hdisj_03_M1 : Disjoint (T.singSet s₀ ∪ T.singSet s₃) M1 :=
          disjoint_union_left.2
            ⟨disjoint_union_right.2 ⟨(T.pSet_disjoint_singSet _ _).symm,
              T.singSet_disjoint (fun e ↦ hs0_nq (e ▸ hsq))⟩,
             disjoint_union_right.2 ⟨(T.pSet_disjoint_singSet _ _).symm,
              T.singSet_disjoint (fun e ↦ hs3nq (e ▸ hsq))⟩⟩
        have hsum := degInto_le_degree (G := T.toGraph)
          ((T.singSet s₀ ∪ T.singSet s₃) ∪ M1) (.inr v)
        rw [degInto_union hdisj_03_M1, hd3, degInto_union (T.singSet_disjoint hs30.symm),
          (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab v s₀)).2
            (.inr v) (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab v s₃)).2
            (.inr v) (mem_singleton_self _),
          (T.singEdge_symm v s₀).trans hse_v, hse_v3] at hsum
        have hmax_v := hmax (.inr v); simp only [Bool.toNat_true] at hsum; omega
      exact ⟨hr0, hrc, hru, hrv, hr3, hrsq, hrnq⟩
    have hr_j5 : ∀ r : Fin T.nS, T.singEdge sq r = true →
        T.singSet r ∈ colorPartition T.toGraph (j₀ - 5) := fun r hse ↦ by
      obtain ⟨h1, _, h3, h4, h5, _, hnq⟩ := hr_ok r hse
      rw [hπ_j5]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
        have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three (m := 1) hK_pos
        rw [T.card_singSet] at hc; omega,
        mem_erase.2 ⟨fun e ↦ by
          have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
          have hge := (E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)).trans
            (card_le_card (subset_union_left : E.chainClass 0 ⊆ U)); omega,
          hsing_j4 r h1 h3 h4 h5 hnq⟩⟩)
    have hu_r : ∀ r : Fin T.nS, T.singEdge sq r = true →
        IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 5) hj5_lt) (T.singSet r) :=
      fun r hse ↦ by
        obtain ⟨h1, h2, _, _, h5, h6, _⟩ := hr_ok r hse
        obtain ⟨u0, hu0'⟩ := nonempty_of_mem_colorPartition hUm4
        rw [hCr_j5', isUnbalancedWrt_iff]
        refine ⟨u0, mem_union_left _ hu0', (.inr sq : LRVertex T),
          mem_union_right _ (hch1_eq ▸ mem_union_right _ (mem_singleton_self _)), ?_⟩
        have hu0_0 : degInto T.toGraph (T.singSet r) u0 = 0 := by
          have hcl := hU_cl_step u0 hu0'; simp only [hK_pos, ↓reduceIte] at hcl
          exact (adj_mem_and_degInto_zero_of_degInto_eq_degree
            (hcl.trans (hU_deg4 u0 hu0').symm)).2 (T.singSet r)
            (disjoint_singleton_right.2 fun hm ↦ by
              simp only [mem_union, hch1_eq, hchain0, LRTemplate.c4_eq_union,
                M1, not_mem_pSet_inr'', or_self, false_or] at hm
              rcases hm with ((ha | hb) | hc) | hd
              · exact h1 (Sum.inr.inj (mem_singleton.1 ha))
              · exact h5 (Sum.inr.inj (mem_singleton.1 hb))
              · exact h2 (Sum.inr.inj (mem_singleton.1 hc))
              · exact h6 (Sum.inr.inj (mem_singleton.1 hd)))
        have hsq_1 : degInto T.toGraph (T.singSet r) (.inr sq) = 1 := by
          simpa [hse] using (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab sq r)).2
            (.inr sq) (mem_singleton_self _)
        omega
    exact not_three_unbalanced hT.isLR (by omega) hj5_lt
      hDpart_j5 (hr_j5 r₁ hse1) (hr_j5 r₂ hse2)
      (fun e ↦ by
        have hc := congrArg Finset.card e
        rw [T.card_singSet, card_union_of_disjoint hdisj_D0_s3,
          card_union_of_disjoint (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega),
          T.card_singSet, T.card_singSet] at hc; omega)
      (fun e ↦ by
        have hc := congrArg Finset.card e
        rw [T.card_singSet, card_union_of_disjoint hdisj_D0_s3,
          card_union_of_disjoint (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega),
          T.card_singSet, T.card_singSet] at hc; omega)
      (fun e ↦ hr12 (T.singSet_inj e)) hu_Dpart (hu_r r₁ hse1) (hu_r r₂ hse2)

include hmax in
private theorem StandardEndData.l12_Pa1_deg4_case3_s3_ne_c_lp1 (hd2 : E.d = T.ell + 2)
    (hb2 : T.b = T.a + 2) {s₀ c s₃ sq : Fin T.nS} (hs0_nq : E.singQ ≠ some s₀)
    (hs3nq : E.singQ ≠ some s₃) (hcnq : E.singQ ≠ some c) (hj0_ge6 : 6 ≤ E.q - T.ell - 1)
    (hj5_lt : (E.q - T.ell - 1 - 5) + 1 < Fintype.card (LRVertex T))
    (hch_j4 : ∀ k, 1 ≤ k → k ≤ E.lp + E.t →
      E.chainClass k ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 4))
    (hUm4 : E.chainClass 0 ∪ T.pSet 0 ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 4))
    (hch1m4 : E.chainClass 1 ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 4))
    (hdisj_U_ch1 : Disjoint (E.chainClass 0 ∪ T.pSet 0) (E.chainClass 1))
    (hπ_j5 : colorPartition T.toGraph (E.q - T.ell - 1 - 5) =
      insert ((E.chainClass 0 ∪ T.pSet 0) ∪ E.chainClass 1)
        (((colorPartition T.toGraph (E.q - T.ell - 1 - 4)).erase
          (E.chainClass 0 ∪ T.pSet 0)).erase (E.chainClass 1)))
    (hCr_j5' : splitClass hT.isLR (E.q - T.ell - 1 - 5) hj5_lt =
      (E.chainClass 0 ∪ T.pSet 0) ∪ E.chainClass 1)
    (hUch1_j5 : (E.chainClass 0 ∪ T.pSet 0) ∪ E.chainClass 1 ∈
      colorPartition T.toGraph (E.q - T.ell - 1 - 5))
    (hDpart_j5 : (T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet s₃ ∈
      colorPartition T.toGraph (E.q - T.ell - 1 - 5))
    (hU_deg4 : ∀ x ∈ E.chainClass 0 ∪ T.pSet 0, T.toGraph.degree x = 4)
    (hU_cl_step : ∀ x ∈ E.chainClass 0 ∪ T.pSet 0,
      degInto T.toGraph ((E.chainClass 0 ∪ T.pSet 0) ∪
        (((T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet s₃) ∪ T.singSet c) ∪
        if 0 < E.lp + E.t then E.chainClass 1 else ∅) x = 4)
    (hdeg_ch1 : ∀ x ∈ E.chainClass 1, T.toGraph.degree x = 4)
    (hu_Dpart : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (E.q - T.ell - 1 - 5) hj5_lt)
      ((T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet s₃))
    (gU_Uch1 : classDeg T.toGraph (E.chainClass 0 ∪ T.pSet 0)
      ((E.chainClass 0 ∪ T.pSet 0) ∪ E.chainClass 1) = some 3)
    (hK_pos : 0 < E.lp + E.t) (hlp1 : E.lp = 1) (hsq : E.singQ = some sq)
    (hsp_sqc : T.sp sq E.c = true) : False := by
  obtain ⟨ha2, hab, hb, hlp_eq, hc_eq, ha_eq, hbl, hchain0⟩ := E.dgt11_s3_ne_c_setup hd2
  let j₀ := E.q - T.ell - 1; let D₀ := T.pSet (T.a + 1) ∪ T.singSet s₀
  let D_part := D₀ ∪ T.singSet s₃; let D_all := D_part ∪ T.singSet c
  let U := E.chainClass 0 ∪ T.pSet 0; let M1 := T.pSet (E.c - 1) ∪ T.singSet sq
  have ht1 : E.t = 1 := (E.ht1_spec sq hsq).1
  have hch1_c60 : E.chainClass 1 = T.c6 E.d E.c 0 := by
    simp [StandardEndData.chainClass_eq_ite, hlp1]
  have hch2_M1 : E.chainClass 2 = M1 := by simp [StandardEndData.chainClass_eq_ite, hlp1, hsq, M1]
  have hM1_j5 : M1 ∈ colorPartition T.toGraph (j₀ - 5) := by
    have h2 := hch_j4 2 (by omega) (by omega); rw [hch2_M1] at h2
    rw [hπ_j5]
    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, h2⟩⟩)
    · have := E.chainClass_inj (by omega) (by omega) (hch2_M1.trans e); omega
    · have hm : (.inr sq : LRVertex T) ∈ U := by
        dsimp only [U]; rw [← e]; exact mem_union_right _ (mem_singleton_self _)
      simp only [U, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr'', or_self] at hm
  have gch1_M1 : classDeg T.toGraph (E.chainClass 1) M1 = some 2 := by
    rw [hch1_c60]
    simpa [M1, hsp_sqc] using (E.obs_degree_bottom6_t1 hmax (by omega) hsq).2.1
  have gU_M1 : classDeg T.toGraph U M1 = some 0 :=
    classDeg_eq_some_iff.2 ⟨nonempty_of_mem_colorPartition hUm4, fun x hx ↦ by
      have hcl := hU_cl_step x hx; simp only [hK_pos, ↓reduceIte] at hcl
      exact (adj_mem_and_degInto_zero_of_degInto_eq_degree (hcl.trans (hU_deg4 x hx).symm)).2 M1
        (disjoint_union_left.2
          ⟨disjoint_union_left.2
            ⟨disjoint_of_mem_colorPartition hUm4 (hch2_M1 ▸ hch_j4 2 (by omega) (by omega))
              (fun e ↦ by
                have hm : (.inr sq : LRVertex T) ∈ U := by
                  dsimp only [U]; rw [e]; exact mem_union_right _ (mem_singleton_self _)
                simp only [U, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr'',
                  or_self] at hm),
             Finset.disjoint_left.2 fun v hvD hvM ↦ by
               rcases v with ⟨j, β⟩ | s
               · have hj : j.1 = T.a + 1 := by
                   simp only [mem_union] at hvD
                   rcases hvD with ((hp | hs) | hs) | hs
                   · by_contra hne; exact Finset.disjoint_left.1 (T.pSet_disjoint hne)
                       (by cases β <;> simp [LRTemplate.pSet_eq_dite, j.2,
                         LRTemplate.pairSet_eq_pair]) hp
                   all_goals simp [LRTemplate.singSet_eq_singleton] at hs
                 rcases mem_union.1 hvM with hp | hs
                 · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : T.a + 1 ≠ E.c - 1))
                     (hj ▸ (by cases β <;> simp [LRTemplate.pSet_eq_dite, j.2,
                       LRTemplate.pairSet_eq_pair])) hp
                 · simp [LRTemplate.singSet_eq_singleton] at hs
               · rcases mem_union.1 hvM with hp | hs
                 · exact not_mem_pSet_inr'' T s _ hp
                 · have hsq_eq := Sum.inr.inj (mem_singleton.1 hs)
                   simp only [mem_union, not_mem_pSet_inr'', false_or] at hvD
                   rcases hvD with (h1 | h2) | h3
                   · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 h1)).symm.trans hsq_eq ▸ hsq)
                   · exact hs3nq ((Sum.inr.inj (mem_singleton.1 h2)).symm.trans hsq_eq ▸ hsq)
                   · exact hcnq ((Sum.inr.inj (mem_singleton.1 h3)).symm.trans hsq_eq ▸ hsq)⟩,
           disjoint_of_mem_colorPartition hch1m4 (hch2_M1 ▸ hch_j4 2 (by omega) (by omega))
             (fun e ↦ by
               have := E.chainClass_inj (by omega) (by omega)
                 (e.trans hch2_M1.symm); omega)⟩)⟩
  have gch1_Uch1 : classDeg T.toGraph (E.chainClass 1) (U ∪ E.chainClass 1) = some 2 := by
    refine classDeg_eq_some_iff.2 ⟨E.chainClass_nonempty hK_pos, fun y hy ↦ ?_⟩
    have hdisj_U1_M1 : Disjoint (U ∪ E.chainClass 1) M1 :=
      disjoint_of_mem_colorPartition hUch1_j5 hM1_j5 (fun e ↦ by
        have hc := congrArg Finset.card e
        rw [card_union_of_disjoint hdisj_U_ch1,
          card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
          T.card_pSet (by omega), T.card_singSet] at hc
        have hge1 := E.card_chainClass_ge_three (m := 1) hK_pos
        have hge0 := (E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)).trans
          (card_le_card (subset_union_left : E.chainClass 0 ⊆ U)); omega)
    have hcl_y : degInto T.toGraph ((U ∪ E.chainClass 1) ∪ M1) y = 4 := by
      refine (degInto_eq_degree_of_adj_mem fun w hadj ↦ ?_).trans (hdeg_ch1 y hy)
      have hmem := E.adj_mem_chainClass_neighbors hmax (k := 1) le_rfl (by omega) hy hadj
      simp only [show 1 < E.lp + E.t by omega, ↓reduceIte, mem_union] at hmem
      rcases hmem with (h0 | h1') | h2
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h0))
      · exact mem_union_left _ (mem_union_right _ h1')
      · exact mem_union_right _ (hch2_M1 ▸ h2)
    rw [degInto_union hdisj_U1_M1, (classDeg_eq_some_iff.1 gch1_M1).2 y hy] at hcl_y; omega
  have hu_self : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 5) hj5_lt)
      (U ∪ E.chainClass 1) := by
    rw [hCr_j5']; exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
      gU_Uch1 gch1_Uch1 (by decide)
  have hu_M1 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 5) hj5_lt) M1 := by
    rw [hCr_j5']; exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
      gU_M1 gch1_M1 (by decide)
  exact not_three_unbalanced hT.isLR (by omega) hj5_lt hDpart_j5 hUch1_j5 hM1_j5
    (fun e ↦ by
      have hm : (.inr s₀ : LRVertex T) ∈ U ∪ E.chainClass 1 := by
        rw [← e]; exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
      rcases mem_union.1 hm with hU' | h1
      · simp only [U, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr'',
        or_self] at hU'
      · rw [hch1_c60] at h1; simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr'',
        or_self] at h1)
    (fun e ↦ by
      have hm : (.inr s₀ : LRVertex T) ∈ M1 := by
        rw [← e]; exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
      rcases mem_union.1 hm with hp | hs
      · exact not_mem_pSet_inr'' T s₀ _ hp
      · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq))
    (fun e ↦ by
      have hc := congrArg Finset.card e
      rw [card_union_of_disjoint hdisj_U_ch1,
        card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
        T.card_pSet (by omega), T.card_singSet] at hc
      have hge1 := E.card_chainClass_ge_three (m := 1) hK_pos
      have hge0 := (E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)).trans
        (card_le_card (subset_union_left : E.chainClass 0 ⊆ U)); omega)
    hu_Dpart hu_self hu_M1


include hmax in
private theorem StandardEndData.l12_Pa1_deg4_case3_s3_ne_c_step5 (hd2 : E.d = T.ell + 2)
    (hb2 : T.b = T.a + 2) {s₀ c u v s₃ : Fin T.nS} (hcu : c ≠ u) (hcv : c ≠ v) (huv : u ≠ v)
    (hc0 : c ≠ s₀) (hs30 : s₃ ≠ s₀) (hs3c : s₃ ≠ c) (hs0_nq : E.singQ ≠ some s₀)
    (hcnq : E.singQ ≠ some c) (hunq : E.singQ ≠ some u) (hvnq : E.singQ ≠ some v)
    (hs3nq : E.singQ ≠ some s₃) (hkc_a1 : T.k22Count (T.a + 1) = 0)
    (hsp_s0_p : T.sp s₀ (E.d - 1 - T.ell) = true) (hsp_s0_a : T.sp s₀ T.a = false)
    (hsp_s0_b : T.sp s₀ T.b = false)
    (hsp_other_ch0 : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.sp s (E.d - 1 - T.ell) = false ∧ T.sp s T.a = false ∧ T.sp s T.b = false)
    (ht1_props : E.t = 1 → ∀ sq, E.singQ = some sq →
      T.sp sq (T.a + 1) = false ∧ T.sp s₀ (E.c - 1) = false ∧ T.singEdge sq s₀ = false)
    (gD0_ch0 : classDeg T.toGraph (T.pSet (T.a + 1) ∪ T.singSet s₀) (E.chainClass 0) = some 2)
    (hdeg_D0_4 : ∀ x ∈ T.pSet (T.a + 1) ∪ T.singSet s₀, T.toGraph.degree x = 4)
    (hsp_c : T.sp c (T.a + 1) = true) (hse_c : T.singEdge s₀ c = true)
    (hsp_u : T.sp u (T.a + 1) = true) (hse_u : T.singEdge s₀ u = false)
    (hse_v : T.singEdge s₀ v = true) (hse_v3 : T.singEdge v s₃ = true)
    (hsp_s3_0 : T.sp s₃ 0 = true) (hse_s3c : T.singEdge s₃ c = true)
    (hs3_deg4 : T.toGraph.degree (.inr s₃) = 4)
    (hc_se_only : ∀ s : Fin T.nS, T.singEdge c s = true → s = s₀ ∨ s = s₃)
    (hs3_se_only : ∀ s : Fin T.nS, T.singEdge s₃ s = true → s = v ∨ s = c)
    (hdisj_D0_s3 : Disjoint (T.pSet (T.a + 1) ∪ T.singSet s₀) (T.singSet s₃))
    (hj0_ge5 : 5 ≤ E.q - T.ell - 1)
    (hj4_lt : (E.q - T.ell - 1 - 4) + 1 < Fintype.card (LRVertex T))
    (hch_j4 : ∀ k, 1 ≤ k → k ≤ E.lp + E.t →
      E.chainClass k ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 4))
    (hDpart_j4 : (T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet s₃ ∈
      colorPartition T.toGraph (E.q - T.ell - 1 - 4))
    (hM_j4 : T.singSet u ∪ T.singSet v ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 4))
    (hsing_j4 : ∀ s : Fin T.nS, s ≠ s₀ → s ≠ u → s ≠ v → s ≠ s₃ → E.singQ ≠ some s →
      T.singSet s ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 4))
    (hsp_j3 : IsSplitPair T.toGraph (E.q - T.ell - 1 - 3) (E.chainClass 0) (T.pSet 0))
    (hM1_mod3 : ∀ sq : Fin T.nS, E.singQ = some sq → ∀ s : Fin T.nS, E.singQ ≠ some s →
      T.sp s (E.c - 1) = T.singEdge sq s ∧
      degInto T.toGraph (T.pSet (E.c - 1) ∪ T.singSet sq) (.inr s) =
        3 * (T.sp s (E.c - 1)).toNat) : False := by
  obtain ⟨ha2, hab, hb, hlp_eq, hc_eq, ha_eq, hbl, hchain0⟩ := E.dgt11_s3_ne_c_setup hd2
  let j₀ := E.q - T.ell - 1
  let D₀ := T.pSet (T.a + 1) ∪ T.singSet s₀
  let D_part := D₀ ∪ T.singSet s₃
  let D_all := D_part ∪ T.singSet c
  let M := T.singSet u ∪ T.singSet v
  let U := E.chainClass 0 ∪ T.pSet 0
  have hp1 : E.d - 1 - T.ell = 1 := by omega
  obtain ⟨hK_pos, hU_deg4, gU_Dpart, hU_Dall, hU_cl_step, hsp_j4⟩ :=
    E.l12_Pa1_U_chain_prep hmax hd2 hb2 hs3nq hkc_a1 (hp1 ▸ hsp_s0_p) hsp_s0_a hsp_s0_b
      (fun s h1 h2 ↦ by simpa [hp1] using hsp_other_ch0 s h1 h2) hsp_s3_0
      (D_part := D_part) (D_all := D_all) (r_u := j₀ - 4) (by dsimp [j₀]; omega) hj4_lt
      subset_union_left Subset.rfl
      (fun s hs ↦ by
        simp only [D_all, D_part, D₀, mem_union, not_mem_pSet_inr'', false_or] at hs
        rcases hs with (h1 | h2) | h3
        · exact (Sum.inr.inj (mem_singleton.1 h1)) ▸ hs0_nq
        · exact (Sum.inr.inj (mem_singleton.1 h2)) ▸ hs3nq
        · exact (Sum.inr.inj (mem_singleton.1 h3)) ▸ hcnq)
      (fun s hs hne0 ↦ by
        simp only [D_all, D_part, D₀, mem_union, not_mem_pSet_inr'', false_or] at hs
        rcases hs with (h1 | h2) | h3
        · exact absurd (Sum.inr.inj (mem_singleton.1 h1)) hne0
        · exact (Sum.inr.inj (mem_singleton.1 h2)) ▸ (hp1 ▸ hsp_other_ch0 s₃ hs30 hs3nq)
        · exact (Sum.inr.inj (mem_singleton.1 h3)) ▸ (hp1 ▸ hsp_other_ch0 c hc0 hcnq))
      (fun v hv i hi hvi ↦ by
        simp only [D_all, D_part, D₀, mem_union] at hv
        rcases hv with ((hp | hs) | hs) | hs
        · by_contra hne; exact Finset.disjoint_left.1 (T.pSet_disjoint hne) hvi hp
        · exact absurd (mem_singleton.1 hs ▸ hvi) (not_mem_pSet_inr'' T s₀ i)
        · exact absurd (mem_singleton.1 hs ▸ hvi) (not_mem_pSet_inr'' T s₃ i)
        · exact absurd (mem_singleton.1 hs ▸ hvi) (not_mem_pSet_inr'' T c i))
      (by rw [show (j₀ - 4) + 1 = j₀ - 3 by dsimp [j₀]; omega]; exact hsp_j3) (hch_j4 1 le_rfl)
  -- Unroll to `j₀ - 5`: `U ∪ E.chainClass 1` has uniform degree `4`!
  have hUch1_ne_univ : U ∪ E.chainClass 1 ≠ univ := fun e ↦ by
    have hm : (.inr s₀ : LRVertex T) ∈ U ∪ E.chainClass 1 := e ▸ mem_univ _
    rcases mem_union.1 hm with hU' | h1
    · simp only [U, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr'', or_self] at hU'
    · simp only [StandardEndData.chainClass_eq_ite] at h1; split_ifs at h1 with h1l
      · simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr'', or_self] at h1
      · cases hsq : E.singQ with
        | none => simp [hsq] at h1
        | some sq =>
          simp only [hsq, mem_union] at h1
          rcases h1 with hp | hs
          · exact not_mem_pSet_inr'' T s₀ _ hp
          · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
  obtain ⟨hj0_ge6, _, hsame_U1⟩ : 6 ≤ j₀ ∧ U ∪ E.chainClass 1 ≠ univ ∧
      ∀ x ∈ U ∪ E.chainClass 1, ∀ y ∈ U ∪ E.chainClass 1,
        T.toGraph.degree x = T.toGraph.degree y := by
    rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega) (by dsimp [j₀]; omega) hsp_j4 with
      ⟨_, hu, _⟩ | ⟨h2, hne, hsame⟩
    · exact absurd hu hUch1_ne_univ
    · exact ⟨by omega, hne, hsame⟩
  have hdeg_ch1 : ∀ x ∈ E.chainClass 1, T.toGraph.degree x = 4 := fun x hx ↦ by
    obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
    exact (hsame_U1 x (mem_union_right _ hx) x0 (mem_union_left _ (mem_union_right _ hx0))).trans
      (hU_deg4 x0 (mem_union_right _ hx0))
  have hj5_lt : (j₀ - 5) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨hUm4, hch1m4, hdisj_U_ch1, hCr_j5, hπ_j5⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj5_lt (by rw [show (j₀ - 5) + 1 = j₀ - 4 by dsimp [j₀]; omega]; exact hsp_j4)
  rw [Nat.add_sub_cancel, show (j₀ - 5) + 1 = j₀ - 4 by dsimp [j₀]; omega] at hπ_j5
  rw [show (j₀ - 5) + 1 = j₀ - 4 by dsimp [j₀]; omega] at hUm4 hch1m4
  have hCr_j5' : splitClass hT.isLR (j₀ - 5) hj5_lt = U ∪ E.chainClass 1 := by
    simpa only [Nat.add_sub_cancel] using hCr_j5
  have hUch1_j5 : U ∪ E.chainClass 1 ∈ colorPartition T.toGraph (j₀ - 5) := by
    rw [hπ_j5]; exact mem_insert_self _ _
  have hDpart_j5 : D_part ∈ colorPartition T.toGraph (j₀ - 5) := by
    rw [hπ_j5]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
      have hm : (.inr s₀ : LRVertex T) ∈ E.chainClass 1 := by
        rw [← e]; exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
      simp only [StandardEndData.chainClass_eq_ite] at hm; split_ifs at hm with h1l
      · simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr'', or_self] at hm
      · cases hsq : E.singQ with
        | none => simp [hsq] at hm
        | some sq =>
          simp only [hsq, mem_union] at hm
          rcases hm with hp | hs
          · exact not_mem_pSet_inr'' T s₀ _ hp
          · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq),
      mem_erase.2 ⟨fun e ↦ by
        have hm : (.inr s₀ : LRVertex T) ∈ U := by
          dsimp only [U]; rw [← e]
          exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
        simp only [U, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr'',
          or_self] at hm,
        hDpart_j4⟩⟩)
  -- `D_part` has `0` edges into `E.chainClass 1`:
  have gDpart_U1_0 : classDeg T.toGraph (E.chainClass 1) D_part = some 0 := by
    refine classDeg_eq_some_iff.2 ⟨E.chainClass_nonempty hK_pos, fun y hy ↦ ?_⟩
    refine degInto_eq_zero_iff.2 fun w hw hadj ↦ ?_
    have hw_in : w ∈ D_part := hw
    have hU_cl_w : degInto T.toGraph (U ∪ T.singSet c ∪ M) w = 4 := by
      have hdisj_U_cM : Disjoint U (T.singSet c ∪ M) :=
        disjoint_union_right.2 ⟨disjoint_singleton_right.2 fun hm ↦ by
          simp only [U, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr'',
            or_self] at hm,
          disjoint_of_mem_colorPartition hUm4 hM_j4 (fun e ↦ by
            have hm : (.inr u : LRVertex T) ∈ U := by
              rw [e]; exact mem_union_left _ (mem_singleton_self _)
            simp only [U, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr'',
              or_self] at hm)⟩
      have hdisj_c_M : Disjoint (T.singSet c) M :=
        disjoint_singleton_left.2 fun hm ↦ by
          rcases mem_union.1 hm with h1 | h2
          · exact hcu (Sum.inr.inj (mem_singleton.1 h1))
          · exact hcv (Sum.inr.inj (mem_singleton.1 h2))
      have h4_le : 4 ≤ degInto T.toGraph (U ∪ (T.singSet c ∪ M)) w := by
        rw [degInto_union hdisj_U_cM, degInto_union hdisj_c_M,
          degInto_union (T.singSet_disjoint huv)]
        simp only [D_part, D₀, mem_union] at hw_in
        rcases hw_in with (hp | hs0') | hs3'
        · have g1 : 2 ≤ degInto T.toGraph U w :=
            ((classDeg_eq_some_iff.1 gD0_ch0).2 w (mem_union_left _ hp)).ge.trans
              (degInto_mono (G := T.toGraph) subset_union_left w)
          have gc := (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1)
            (by omega) c).1).2 w hp
          have gu := (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1)
            (by omega) u).1).2 w hp
          rw [hsp_c] at gc; rw [hsp_u] at gu; simp only [Bool.toNat_true] at gc gu; omega
        · rw [mem_singleton.1 hs0']
          have g1 : 2 ≤ degInto T.toGraph U (.inr s₀) :=
            ((classDeg_eq_some_iff.1 gD0_ch0).2 (.inr s₀)
              (mem_union_right _ (mem_singleton_self _))).ge.trans
              (degInto_mono (G := T.toGraph) subset_union_left (.inr s₀))
          have gc := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₀ c)).2
            (.inr s₀) (mem_singleton_self _)
          have gv := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₀ v)).2
            (.inr s₀) (mem_singleton_self _)
          rw [hse_c] at gc; rw [hse_v] at gv; simp only [Bool.toNat_true] at gc gv; omega
        · rw [mem_singleton.1 hs3']
          have g1 : 2 ≤ degInto T.toGraph U (.inr s₃) := by
            have g0 := (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 0)
              (by omega) s₃).2).2 (.inr s₃) (mem_singleton_self _)
            rw [hsp_s3_0] at g0
            exact (by simpa only [Bool.toNat_true, Nat.mul_one] using g0.ge :
              2 ≤ degInto T.toGraph (T.pSet 0) (.inr s₃)).trans
              (degInto_mono (G := T.toGraph) subset_union_right (.inr s₃))
          have gc := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₃ c)).2
            (.inr s₃) (mem_singleton_self _)
          have gv := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₃ v)).2
            (.inr s₃) (mem_singleton_self _)
          rw [hse_s3c] at gc; rw [(T.singEdge_symm s₃ v).trans hse_v3] at gv
          simp only [Bool.toNat_true] at gc gv; omega
      have hd4 : T.toGraph.degree w = 4 := by
        rcases mem_union.1 hw_in with h0 | hs3'
        · exact hdeg_D0_4 w h0
        · rw [mem_singleton.1 hs3']; exact hs3_deg4
      have hle := (degInto_le_degree (G := T.toGraph) (U ∪ (T.singSet c ∪ M)) w).trans hd4.le
      simpa [union_assoc] using le_antisymm hle h4_le
    have hdw4 : T.toGraph.degree w = 4 := by
      rcases mem_union.1 hw_in with h0 | hs3'
      · exact hdeg_D0_4 w h0
      · rw [mem_singleton.1 hs3']; exact hs3_deg4
    have hmem := (adj_mem_and_degInto_zero_of_degInto_eq_degree
      (hU_cl_w.trans hdw4.symm)).1 y hadj.symm
    simp only [mem_union] at hmem
    rcases hmem with (hU' | hc') | hM'
    · exact Finset.disjoint_left.1 hdisj_U_ch1 hU' hy
    · rw [mem_singleton.1 hc'] at hy
      simp only [StandardEndData.chainClass_eq_ite] at hy; split_ifs at hy with h1l
      · simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr'', or_self] at hy
      · cases hsq : E.singQ with
        | none => simp [hsq] at hy
        | some sq =>
          simp only [hsq, mem_union] at hy
          rcases hy with hp | hs
          · exact not_mem_pSet_inr'' T c _ hp
          · exact hcnq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
    · exact Finset.disjoint_left.1 (disjoint_of_mem_colorPartition hM_j4 hch1m4 (fun e ↦ by
        have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three (m := 1) hK_pos
        rw [card_union_of_disjoint (T.singSet_disjoint huv),
          T.card_singSet, T.card_singSet] at hc; omega)) hM' hy
  have hu_Dpart : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 5) hj5_lt) D_part := by
    rw [hCr_j5']; exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
      gU_Dpart gDpart_U1_0 (by decide)
  -- `degInto (U ∪ E.chainClass 1) = 3` on `U`:
  have gU_Uch1 : classDeg T.toGraph U (U ∪ E.chainClass 1) = some 3 := by
    refine classDeg_eq_some_iff.2 ⟨nonempty_of_mem_colorPartition hUm4, fun x hx ↦ ?_⟩
    have hdisj_U1_Dall : Disjoint (U ∪ E.chainClass 1) D_all := by
      refine disjoint_union_left.2 ⟨disjoint_union_right.2
          ⟨disjoint_of_mem_colorPartition hUm4 hDpart_j4 (fun e ↦ by
            have hm : (.inr s₀ : LRVertex T) ∈ U := by
              rw [e]
              exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
            simp only [U, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr'',
              or_self] at hm),
           disjoint_singleton_right.2 fun hm ↦ by
             simp only [U, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr'',
               or_self] at hm⟩,
        disjoint_union_right.2
          ⟨disjoint_of_mem_colorPartition hch1m4 hDpart_j4 (fun e ↦ by
            have hm : (.inr s₀ : LRVertex T) ∈ E.chainClass 1 := by
              rw [e]; exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
            simp only [StandardEndData.chainClass_eq_ite] at hm; split_ifs at hm with h1l
            · simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr'', or_self] at hm
            · cases hsq : E.singQ with
              | none => simp [hsq] at hm
              | some sq =>
                simp only [hsq, mem_union] at hm
                rcases hm with hp | hs
                · exact not_mem_pSet_inr'' T s₀ _ hp
                · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)),
           disjoint_singleton_right.2 fun hm ↦ by
             simp only [StandardEndData.chainClass_eq_ite] at hm; split_ifs at hm with h1l
             · simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr'', or_self] at hm
             · cases hsq : E.singQ with
               | none => simp [hsq] at hm
               | some sq =>
                 simp only [hsq, mem_union] at hm
                 rcases hm with hp | hs
                 · exact not_mem_pSet_inr'' T c _ hp
                 · exact hcnq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)⟩⟩
    have h4 := hU_cl_step x hx
    simp only [hK_pos, ↓reduceIte] at h4
    have heq : (E.chainClass 0 ∪ T.pSet 0) ∪ D_all ∪ E.chainClass 1 =
        (U ∪ E.chainClass 1) ∪ D_all := union_right_comm U D_all (E.chainClass 1)
    rw [heq, degInto_union hdisj_U1_Dall, hU_Dall x hx] at h4
    exact Nat.succ.inj h4
  -- Dispatch `chainClass1_deg4_cases`:
  rcases E.chainClass1_deg4_cases hmax hK_pos hdeg_ch1 with
    ⟨hlp0, ht1⟩ | ⟨hlp1, _, sq, hsq, hsp_sqc, _, _, _, _⟩
  · exact E.l12_Pa1_deg4_case3_s3_ne_c_lp0 hmax hd2 hb2 huv hc0 hcu hcv hs30 hs3c hs0_nq hcnq
      hunq hvnq hs3nq hsp_u hse_c hse_u hse_v hse_v3 ht1_props hM1_mod3 hdeg_D0_4 hc_se_only
      hs3_se_only hj0_ge6 hj5_lt hdisj_D0_s3 hM_j4 hsing_j4 hU_deg4 hU_cl_step hdeg_ch1 hUm4
      hCr_j5' hπ_j5 hUch1_j5 hDpart_j5 gDpart_U1_0 hu_Dpart gU_Uch1 hK_pos hlp0 ht1
  · exact E.l12_Pa1_deg4_case3_s3_ne_c_lp1 hmax hd2 hb2 hs0_nq hs3nq hcnq hj0_ge6 hj5_lt hch_j4
      hUm4 hch1m4 hdisj_U_ch1 hπ_j5 hCr_j5' hUch1_j5 hDpart_j5 hU_deg4 hU_cl_step hdeg_ch1
      hu_Dpart gU_Uch1 hK_pos hlp1 hsq hsp_sqc

include hmax in
/-- Refutation of the `s₃ ≠ c` branch of Subcase 3 of **Lemma 5.11** (`main.tex:1314-1345`). -/
theorem StandardEndData.l12_Pa1_deg4_case3_s3_ne_c (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2)
    (hb2 : T.b = T.a + 2) {s₀ c u v s₃ : Fin T.nS} (hcu : c ≠ u) (hcv : c ≠ v) (huv : u ≠ v)
    (hc0 : c ≠ s₀) (hu0 : u ≠ s₀) (hv0 : v ≠ s₀) (hs30 : s₃ ≠ s₀) (hs3u : s₃ ≠ u)
    (hs3v : s₃ ≠ v) (hs3c : s₃ ≠ c) (hs0_nq : E.singQ ≠ some s₀) (hcnq : E.singQ ≠ some c)
    (hunq : E.singQ ≠ some u) (hvnq : E.singQ ≠ some v) (hs3nq : E.singQ ≠ some s₃)
    (hkc_a1 : T.k22Count (T.a + 1) = 0) (hsp_s0_p : T.sp s₀ (E.d - 1 - T.ell) = true)
    (hsp_s0_a : T.sp s₀ T.a = false) (hsp_s0_b : T.sp s₀ T.b = false)
    (hsp_other_ch0 : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.sp s (E.d - 1 - T.ell) = false ∧ T.sp s T.a = false ∧ T.sp s T.b = false)
    (ht1_props : E.t = 1 → ∀ sq, E.singQ = some sq →
      T.sp sq (T.a + 1) = false ∧ T.sp s₀ (E.c - 1) = false ∧ T.singEdge sq s₀ = false)
    (gD0_ch0 : classDeg T.toGraph (T.pSet (T.a + 1) ∪ T.singSet s₀) (E.chainClass 0) = some 2)
    (hdeg_D0_4 : ∀ x ∈ T.pSet (T.a + 1) ∪ T.singSet s₀, T.toGraph.degree x = 4)
    (hS_eq : univ.filter (fun s : Fin T.nS ↦ T.sp s (T.a + 1)) = {c, u})
    (hT_eq : univ.filter (fun s : Fin T.nS ↦ T.singEdge s₀ s) = {c, v})
    (hsp_c : T.sp c (T.a + 1) = true) (hse_c : T.singEdge s₀ c = true)
    (hsp_u : T.sp u (T.a + 1) = true) (hse_u : T.singEdge s₀ u = false)
    (hse_v : T.singEdge s₀ v = true) (hse_v3 : T.singEdge v s₃ = true)
    (hse_u3 : T.singEdge u s₃ = false) (hj0_ge3 : 3 ≤ E.q - T.ell - 1)
    (hπ_j1 : colorPartition T.toGraph (E.q - T.ell - 1 - 1) =
      insert (T.pSet (T.a + 1) ∪ T.singSet s₀)
        (((colorPartition T.toGraph (E.q - T.ell - 1)).erase
          (T.pSet (T.a + 1))).erase (T.singSet s₀)))
    (hπ_j2 : colorPartition T.toGraph (E.q - T.ell - 1 - 2) =
      insert (T.singSet u ∪ T.singSet v)
        (((colorPartition T.toGraph (E.q - T.ell - 1 - 1)).erase
          (T.singSet u)).erase (T.singSet v)))
    (hch_mem_j1 : ∀ k ≤ E.lp + E.t,
      E.chainClass k ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 1))
    (hsing_j1 : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.singSet s ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 1))
    (hsp_j2 : IsSplitPair T.toGraph (E.q - T.ell - 1 - 2)
      (T.pSet (T.a + 1) ∪ T.singSet s₀) (T.singSet s₃))
    (hM1_mod3 : ∀ sq : Fin T.nS, E.singQ = some sq → ∀ s : Fin T.nS, E.singQ ≠ some s →
      T.sp s (E.c - 1) = T.singEdge sq s ∧
      degInto T.toGraph (T.pSet (E.c - 1) ∪ T.singSet sq) (.inr s) =
        3 * (T.sp s (E.c - 1)).toNat) : False := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, hj0_lt, hchain0, _, _, _⟩ := E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let j₀ := E.q - T.ell - 1
  let D₀ := T.pSet (T.a + 1) ∪ T.singSet s₀
  have hsp_s3_a1 : T.sp s₃ (T.a + 1) = false := by
    cases b : T.sp s₃ (T.a + 1)
    · rfl
    · have hm : s₃ ∈ ({c, u} : Finset _) := hS_eq ▸ mem_filter.2 ⟨mem_univ _, b⟩
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl <;> contradiction
  have hse_s0_s3 : T.singEdge s₀ s₃ = false := by
    cases b : T.singEdge s₀ s₃
    · rfl
    · have hm : s₃ ∈ ({c, v} : Finset _) := hT_eq ▸ mem_filter.2 ⟨mem_univ _, b⟩
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl <;> contradiction
  let D_part := D₀ ∪ T.singSet s₃
  let M := T.singSet u ∪ T.singSet v
  have hDpart_ne_univ : D_part ≠ univ := fun e ↦ by
    have hm : (.inr c : LRVertex T) ∈ D_part := e ▸ mem_univ _
    simp only [D_part, D₀, mem_union, not_mem_pSet_inr'', false_or] at hm
    rcases hm with h1 | h2
    · exact hc0 (Sum.inr.inj (mem_singleton.1 h1))
    · exact hs3c (Sum.inr.inj (mem_singleton.1 h2)).symm
  obtain ⟨hj0_ge4, _, hsame_Dpart⟩ : 4 ≤ j₀ ∧ D_part ≠ univ ∧
      ∀ x ∈ D_part, ∀ y ∈ D_part, T.toGraph.degree x = T.toGraph.degree y := by
    rcases isSplitPair_dichotomy hT.isLR (by omega) (by omega) hsp_j2 with
      ⟨_, hu, _⟩ | ⟨h2, hne, hsame⟩
    · exact absurd hu hDpart_ne_univ
    · exact ⟨by omega, hne, hsame⟩
  have hj3_lt : (j₀ - 3) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, _, hCr_j3, hπ_j3⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj3_lt (by rw [show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega]; exact hsp_j2)
  rw [Nat.add_sub_cancel, show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega] at hπ_j3
  have hCr_j3' : splitClass hT.isLR (j₀ - 3) hj3_lt = D_part := by
    simpa only [Nat.add_sub_cancel] using hCr_j3
  have hch_j3 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph (j₀ - 3) :=
    fun k hk ↦ by
    have h2 : E.chainClass k ∈ colorPartition T.toGraph (j₀ - 2) := by
      rw [hπ_j2]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_,
        hch_mem_j1 k hk⟩⟩)
      · have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three (m := k) hk
        rw [T.card_singSet] at hc; omega
      · have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three (m := k) hk
        rw [T.card_singSet] at hc; omega
    rw [hπ_j3]
    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, h2⟩⟩)
    · have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three (m := k) hk
      rw [T.card_singSet] at hc; omega
    · have hm : (.inr s₀ : LRVertex T) ∈ E.chainClass k := by
        rw [e]; exact mem_union_right _ (mem_singleton_self _)
      simp only [StandardEndData.chainClass_eq_ite] at hm; split_ifs at hm with hkl
      · simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr'', or_self] at hm
      · cases hsq : E.singQ with
        | none => simp [hsq] at hm
        | some sq =>
          simp only [hsq, mem_union] at hm
          rcases hm with hp | hs
          · exact not_mem_pSet_inr'' T s₀ _ hp
          · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
  have hdisj_D0_s3 : Disjoint D₀ (T.singSet s₃) :=
    disjoint_singleton_right.2 fun hm ↦ by
      rcases mem_union.1 hm with hp | hs
      · exact not_mem_pSet_inr'' T s₃ _ hp
      · exact hs30 (Sum.inr.inj (mem_singleton.1 hs))
  obtain ⟨hd2, hsp_s3_0, hsp_j3⟩ := E.l12_Pa1_partner_P0 hmax hd12 hb2 hs3nq
    ht1_props (hsp_other_ch0 s₃ hs30 hs3nq) gD0_ch0 (r := j₀ - 3) (by dsimp [j₀]; omega) hj3_lt
    (by rw [show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega]; exact hsp_j2)
    (hch_j3 0 (Nat.zero_le _))
    (fun C hC ↦ by
      rw [hπ_j3] at hC; rcases mem_insert.1 hC with rfl | hCe3
      · exact Or.inl rfl
      · have hC2 := (mem_erase.1 (mem_erase.1 hCe3).2).2
        rw [hπ_j2] at hC2; rcases mem_insert.1 hC2 with rfl | hCe2
        · exact Or.inr (Or.inr ⟨v, u, by rw [union_comm], hs3v.symm, hs3u.symm, hv0, hu0,
            hse_v3, hse_u3⟩)
        · have hC1 := (mem_erase.1 (mem_erase.1 hCe2).2).2
          rw [hπ_j1] at hC1; rcases mem_insert.1 hC1 with rfl | hCe1
          · exact absurd rfl (mem_erase.1 (mem_erase.1 hCe3).2).1
          · exact Or.inr (Or.inl (mem_erase.1 (mem_erase.1 hCe1).2).2))
    (by
      rw [degInto_union hdisj_D0_s3, degInto_union hdisj_D0_s3,
        degInto_union (T.pSet_disjoint_singSet _ _), degInto_union (T.pSet_disjoint_singSet _ _),
        (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega)
          s₃).2).2 (.inr s₃) (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₃ s₀)).2 _
          (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₃ s₃)).2 _
          (mem_singleton_self _),
        hsp_s3_a1, (T.singEdge_symm s₃ s₀).trans hse_s0_s3, T.singEdge_irrefl]; simp)
  -- Balance of `D_part` wrt `{c} ∈ colorPartition (j₀ - 3)` forces `singEdge s₃ c = true`!
  have hsing_j3 : ∀ s : Fin T.nS, s ≠ s₀ → s ≠ u → s ≠ v → s ≠ s₃ → E.singQ ≠ some s →
      T.singSet s ∈ colorPartition T.toGraph (j₀ - 3) := fun s h1 h2 h3 h4 hnq ↦ by
    have h2' : T.singSet s ∈ colorPartition T.toGraph (j₀ - 2) := by
      rw [hπ_j2]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ h3 (T.singSet_inj e),
        mem_erase.2 ⟨fun e ↦ h2 (T.singSet_inj e), hsing_j1 s h1 hnq⟩⟩)
    rw [hπ_j3]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ h4 (T.singSet_inj e),
      mem_erase.2 ⟨fun e ↦ h1 (Sum.inr.inj (mem_singleton.1
        (show (.inr s₀ : LRVertex T) ∈ T.singSet s by
          rw [e]; exact mem_union_right _ (mem_singleton_self _)))).symm, h2'⟩⟩)
  have hse_s3c : T.singEdge s₃ c = true := by
    have hbal : IsBalancedWrt T.toGraph D_part (T.singSet c) := by
      by_contra hnb
      have hu := (isBalancedWrt_or_isUnbalancedWrt
        ⟨(.inr s₃ : LRVertex T), mem_union_right _ (mem_singleton_self _)⟩ _).resolve_left hnb
      have hiff := ((lem_work_backwards hT.isLR hT.hcard_gt1 hj3_lt).2
        (by dsimp [j₀]; omega) hsp_j3).1 _ (hsing_j3 c hc0 hcu hcv hs3c.symm hcnq)
      rw [hCr_j3'] at hiff
      rcases hiff.1 hu with e | e
      · have hc := congrArg Finset.card e
        have hge := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
        rw [T.card_singSet] at hc; omega
      · exact not_mem_pSet_inr'' T c 0 (by rw [← e]; exact mem_singleton_self _)
    have he := eq_of_isBalancedWrt_of_subsets hbal subset_union_left subset_union_right
      (classDeg_union_left
        (by simpa [hsp_c] using (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) c).1)
        (by simpa [hse_c] using T.classDeg_singSet_singSet ha2 hab s₀ c))
      (T.classDeg_singSet_singSet ha2 hab s₃ c)
    cases b : T.singEdge s₃ c <;> simp [b] at he ⊢
  -- Both `c` and `s₃` have `deg = 4` (full!):
  have hc_sub : ({s₀, s₃} : Finset (Fin T.nS)) ⊆ univ.filter (fun s ↦ T.singEdge c s) := by
    intro s hs; simp only [mem_insert, mem_singleton] at hs
    rcases hs with h | h <;> rw [h]
    · exact mem_filter.2 ⟨mem_univ _, (T.singEdge_symm c s₀).trans hse_c⟩
    · exact mem_filter.2 ⟨mem_univ _, (T.singEdge_symm c s₃).trans hse_s3c⟩
  have hc_counts : T.singPairCount c = 1 ∧ T.singSingCount c = 2 ∧
      T.toGraph.degree (.inr c) = 4 := by
    have hpc : 1 ≤ T.singPairCount c :=
      card_pos.2 ⟨T.a + 1, mem_filter.2 ⟨mem_range.2 (by omega), hsp_c⟩⟩
    have hss : 2 ≤ T.singSingCount c :=
      (card_pair hs30.symm).symm.le.trans (card_le_card hc_sub)
    have hdeg := T.degree_sing_eq ha2 hab c; have hle := hmax (.inr c)
    exact ⟨by omega, by omega, by omega⟩
  have hs3_sub : ({v, c} : Finset (Fin T.nS)) ⊆ univ.filter (fun s ↦ T.singEdge s₃ s) := by
    intro s hs; simp only [mem_insert, mem_singleton] at hs
    rcases hs with h | h <;> rw [h]
    · exact mem_filter.2 ⟨mem_univ _, (T.singEdge_symm s₃ v).trans hse_v3⟩
    · exact mem_filter.2 ⟨mem_univ _, hse_s3c⟩
  have hs3_counts : T.singPairCount s₃ = 1 ∧ T.singSingCount s₃ = 2 ∧
      T.toGraph.degree (.inr s₃) = 4 := by
    have hpc : 1 ≤ T.singPairCount s₃ :=
      card_pos.2 ⟨0, mem_filter.2 ⟨mem_range.2 (by omega), hsp_s3_0⟩⟩
    have hss : 2 ≤ T.singSingCount s₃ :=
      (card_pair hcv.symm).symm.le.trans (card_le_card hs3_sub)
    have hdeg := T.degree_sing_eq ha2 hab s₃; have hle := hmax (.inr s₃)
    exact ⟨by omega, by omega, by omega⟩
  have hc_se_only : ∀ s : Fin T.nS, T.singEdge c s = true → s = s₀ ∨ s = s₃ := fun s hs ↦ by
    have heq := (eq_of_subset_of_card_le hc_sub
      (by rw [card_pair hs30.symm]; exact hc_counts.2.1.le)).symm
    have hm : s ∈ ({s₀, s₃} : Finset _) := heq ▸ mem_filter.2 ⟨mem_univ _, hs⟩; simpa using hm
  have hs3_se_only : ∀ s : Fin T.nS, T.singEdge s₃ s = true → s = v ∨ s = c := fun s hs ↦ by
    have heq := (eq_of_subset_of_card_le hs3_sub
      (by rw [card_pair hcv.symm]; exact hs3_counts.2.1.le)).symm
    have hm : s ∈ ({v, c} : Finset _) := heq ▸ mem_filter.2 ⟨mem_univ _, hs⟩; simpa using hm
  -- Unroll to `j₀ - 4`: `U = E.chainClass 0 ∪ P_0` splits with `E.chainClass 1`!
  let U := E.chainClass 0 ∪ T.pSet 0
  let D_all := D_part ∪ T.singSet c
  have hU_ne_univ : U ≠ univ := fun e ↦ by
    have hm : (.inr s₀ : LRVertex T) ∈ U := e ▸ mem_univ _
    simp only [U, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr'', or_self] at hm
  have hj0_ge5 : 5 ≤ j₀ := by
    rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega) (by dsimp [j₀]; omega) hsp_j3 with
      ⟨_, hu, _⟩ | ⟨h2, _, _⟩
    · exact absurd hu hU_ne_univ
    · omega
  have hj4_lt : (j₀ - 4) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, _, _, hπ_j4⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj4_lt (by rw [show (j₀ - 4) + 1 = j₀ - 3 by dsimp [j₀]; omega]; exact hsp_j3)
  rw [Nat.add_sub_cancel, show (j₀ - 4) + 1 = j₀ - 3 by dsimp [j₀]; omega] at hπ_j4
  have hch_j4 : ∀ k, 1 ≤ k → k ≤ E.lp + E.t →
      E.chainClass k ∈ colorPartition T.toGraph (j₀ - 4) := fun k hk1 hk ↦ by
    rw [hπ_j4]
    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hch_j3 k hk⟩⟩)
    · have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three (m := k) hk
      rw [T.card_pSet (by omega)] at hc; omega
    · have := E.chainClass_inj hk (Nat.zero_le _) e; omega
  have hDpart_j4 : D_part ∈ colorPartition T.toGraph (j₀ - 4) := by
    rw [hπ_j4]
    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr'' T s₀ 0
      (by rw [← e]; exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))),
      mem_erase.2 ⟨fun e ↦ ?_, by rw [hπ_j3]; exact mem_insert_self _ _⟩⟩)
    have hm : (.inr s₀ : LRVertex T) ∈ E.chainClass 0 := by
      rw [← e]; exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
    simp only [hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr'', or_self] at hm
  have hM_j4 : M ∈ colorPartition T.toGraph (j₀ - 4) := by
    have hM_j3 : M ∈ colorPartition T.toGraph (j₀ - 3) := by
      rw [hπ_j3]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hs3u (Sum.inr.inj (mem_singleton.1
        (show (.inr u : LRVertex T) ∈ T.singSet s₃ by
          rw [← e]; exact mem_union_left _ (mem_singleton_self _)))).symm,
        mem_erase.2 ⟨fun e ↦ ?_, by rw [hπ_j2]; exact mem_insert_self _ _⟩⟩)
      have hm : (.inr u : LRVertex T) ∈ D₀ := by
        dsimp only [D₀]; rw [← e]; exact mem_union_left _ (mem_singleton_self _)
      rcases mem_union.1 hm with hp | hs
      · exact not_mem_pSet_inr'' T u _ hp
      · exact hu0 (Sum.inr.inj (mem_singleton.1 hs))
    rw [hπ_j4]
    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr'' T u 0
      (by rw [← e]; exact mem_union_left _ (mem_singleton_self _)),
      mem_erase.2 ⟨fun e ↦ ?_, hM_j3⟩⟩)
    have hm : (.inr u : LRVertex T) ∈ E.chainClass 0 := by
      rw [← e]; exact mem_union_left _ (mem_singleton_self _)
    simp only [hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr'', or_self] at hm
  have hsing_j4 : ∀ s : Fin T.nS, s ≠ s₀ → s ≠ u → s ≠ v → s ≠ s₃ → E.singQ ≠ some s →
      T.singSet s ∈ colorPartition T.toGraph (j₀ - 4) := fun s h1 h2 h3 h4 hnq ↦ by
    rw [hπ_j4]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr'' T s 0
      (by rw [← e]; exact mem_singleton_self _), mem_erase.2 ⟨fun e ↦ by
        have hc := congrArg Finset.card e
        have hge := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
        rw [T.card_singSet] at hc; omega, hsing_j3 s h1 h2 h3 h4 hnq⟩⟩)
  exact E.l12_Pa1_deg4_case3_s3_ne_c_step5 hmax hd2 hb2 hcu hcv huv hc0 hs30 hs3c hs0_nq hcnq
    hunq hvnq hs3nq hkc_a1 hsp_s0_p hsp_s0_a hsp_s0_b hsp_other_ch0 ht1_props gD0_ch0 hdeg_D0_4
    hsp_c hse_c hsp_u hse_u hse_v hse_v3 hsp_s3_0 hse_s3c hs3_counts.2.2 hc_se_only hs3_se_only
    hdisj_D0_s3 hj0_ge5 hj4_lt hch_j4 hDpart_j4 hM_j4 hsing_j4 hsp_j3 hM1_mod3

end DGT11Deg4S3NeC

end Papers.arxiv_2510_20802
