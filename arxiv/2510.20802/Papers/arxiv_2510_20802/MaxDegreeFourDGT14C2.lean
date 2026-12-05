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


public import Papers.arxiv_2510_20802.MaxDegreeFourDGT14C1

/-!
# Section 5 Case `d = ℓ + 1`, Lemma 5.14 Singleton-Partner `deg(U) = 4` (`MaxDegreeFourDGT14C2`)

Classifies the `T.intr 0 = true` (`deg(U) = 4`, `1 ≤ E.lp`) subcase of the `d = ℓ + 1`,
`B_{j₀ - 1} = {s}` branch of **Lemma 5.14** (`main.tex:1408-1480`) under standard Lean axioms,
yielding `sporadicDeg24 10`, `sporadicDeg24 13`, and `sporadicDeg24 11`.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DGT14C2

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

include hmax in
/-- Subcase `T.intr 0 = true` (`deg(U) = 4`, `1 ≤ E.lp`) of Lemma 5.14 singleton-partner branch. -/
theorem StandardEndData.l12_triple_Pa1_d1_sing_intr0_true (hd1 : E.d = T.ell + 1)
    (hb2 : T.b = T.a + 2)
    (hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell - 1) (E.chainClass 0) (T.pSet (T.a + 1)))
    (hK_pos : 0 < E.lp + E.t) (hlp1 : 1 ≤ E.lp) (hstep0 : E.chainStepDeg 0 = 1)
    (hi_eq : T.intr T.a = T.intr 0 ∧ T.intr T.b = T.intr 0 ∧ T.intr (T.a + 1) = T.intr 0)
    (hi0 : T.intr 0 = true)
    {s : Fin T.nS} (hs_nq : E.singQ ≠ some s)
    (hsp_j1 : IsSplitPair T.toGraph (E.q - T.ell - 1 - 1) (E.chainClass 1) (T.singSet s))
    (hsp_s : T.sp s (T.a + 1) = true ∧ T.sp s 0 = false ∧ T.sp s T.a = false ∧ T.sp s T.b = false)
    (hsp_other_U : ∀ s' : Fin T.nS, s' ≠ s → E.singQ ≠ some s' →
      T.sp s' 0 = false ∧ T.sp s' T.a = false ∧ T.sp s' T.b = false ∧
      T.sp s' (T.a + 1) = false)
    (hsp_s_only : ∀ i < T.nP, T.sp s i = true → i = T.a + 1)
    (hse_sq_s : ∀ sq : Fin T.nS, E.singQ = some sq → T.singEdge sq s = false)
    (hkc_a1 : T.k22Count (T.a + 1) = 0)
    (hdeg_U : ∀ x ∈ E.chainClass 0 ∪ T.pSet (T.a + 1),
      T.toGraph.degree x = 3 + (T.intr 0).toNat)
    (hU_cl : ∀ x ∈ E.chainClass 0 ∪ T.pSet (T.a + 1),
      degInto T.toGraph (E.chainClass 0 ∪ T.pSet (T.a + 1) ∪ E.chainClass 1 ∪ T.singSet s) x =
        3 + (T.intr 0).toNat)
    (hdeg_s2 : T.toGraph.degree (.inr s) = 2)
    (hdeg_ch1_2 : ∀ y ∈ E.chainClass 1, T.toGraph.degree y = 2)
    (gch1_U : classDeg T.toGraph (E.chainClass 1) (E.chainClass 0 ∪ T.pSet (T.a + 1)) = some 1)
    (gs_U : classDeg T.toGraph (T.singSet s) (E.chainClass 0 ∪ T.pSet (T.a + 1)) = some 2) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, hj0_ge1, hj0_lt, hchain0, _, _, hπ_j0⟩ :=
    E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let j₀ := E.q - T.ell - 1
  let U := E.chainClass 0 ∪ T.pSet (T.a + 1)
  have hch0_eq : E.chainClass 0 = T.pSet 0 ∪ T.c4 0 := by
    simpa [show E.d - 1 - T.ell = 0 by omega] using hchain0
  have hch1_c6 : E.chainClass 1 = T.c6 E.d E.c (E.lp - 1) := by
    simp [StandardEndData.chainClass_eq_ite, hlp1]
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
  have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, _, _, hπ_j1⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj1_lt (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0)
  rw [Nat.add_sub_cancel, show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] at hπ_j1
  have hU_j1 : U ∈ colorPartition T.toGraph (j₀ - 1) := by rw [hπ_j1]; exact mem_insert_self _ _
  have hch1s_ne_univ : E.chainClass 1 ∪ T.singSet s ≠ univ := fun e ↦ by
    obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
    rcases mem_union.1 (e ▸ mem_univ x0) with h1 | hs'
    · rw [hch1_c6] at h1; simp only [LRTemplate.c6_eq_union, mem_union] at h1
      rcases h1 with h | h | h
      · exact Finset.disjoint_left.1
          (T.pSet_disjoint (by omega : 0 ≠ E.d - 1 - (E.lp - 1))) hx0 h
      · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 0 ≠ E.c + (E.lp - 1))) hx0 h
      · exact Finset.disjoint_left.1
          (T.pSet_disjoint (by omega : 0 ≠ T.nP - 1 - (E.lp - 1))) hx0 h
    · exact not_mem_pSet_inr_14c T s 0 (mem_singleton.1 hs' ▸ hx0)
  have hj0_ge3 : 3 ≤ j₀ := by
    rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega)
        (by dsimp [j₀]; omega : j₀ - 1 < Fintype.card (LRVertex T)) hsp_j1 with
      ⟨_, hu, _⟩ | ⟨h2, _, _⟩
    · exact absurd hu hch1s_ne_univ
    · omega
  have hj2_lt : (j₀ - 2) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, hdisj_1s, hCr_j2, hπ_j2⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj2_lt (by simpa [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] using hsp_j1)
  rw [Nat.add_sub_cancel, show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] at hπ_j2
  have hCr_j2' : splitClass hT.isLR (j₀ - 2) hj2_lt = E.chainClass 1 ∪ T.singSet s := by
    convert hCr_j2 using 2; omega
  have hU_j2 : U ∈ colorPartition T.toGraph (j₀ - 2) := by
    rw [hπ_j2]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hU_no_sing s (e ▸ mem_singleton_self _),
      mem_erase.2 ⟨fun e ↦ by
        have := congrArg Finset.card e
        rw [card_union_of_disjoint hdisj_ch0_a1, E.chainClass_card (Nat.zero_le _),
          E.chainClass_card hK_pos, T.card_pSet (by omega)] at this
        split_ifs at this <;> omega, hU_j1⟩⟩)
  have hu_U2 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt) U := by
    rw [hCr_j2']
    exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gch1_U gs_U (by decide)
  have hdeg_U4 : ∀ x ∈ U, T.toGraph.degree x = 4 := fun x hx ↦ by rw [hdeg_U x hx, hi0]; rfl
  have hU_cl4 : ∀ x ∈ U, degInto T.toGraph (U ∪ E.chainClass 1 ∪ T.singSet s) x = 4 :=
    fun x hx ↦ by rw [hU_cl x hx, hi0]; rfl
  by_cases hlp_eq1 : E.lp = 1
  · rcases E.ht with ht0 | ht1
    · -- **`E.lp = 1, E.t = 0`** (`nP = 7, a = 3, b = 5`) → `sporadicDeg24 10`!
      have hnP7 : T.nP = 7 := by omega
      have ha_3 : T.a = 3 := by omega
      have hb_5 : T.b = 5 := by omega
      obtain ⟨gself, _, hic1, hic, hin, hkc1, hkc2, hkc6, _, _, _⟩ :=
        E.obs_degree_bottom6_t0 hmax hlp1 ht0
      -- `U ∪ (E.chainClass 1 ∪ {s})` is closed (`deg = 4` on `U`, `deg = 2` on `c6 0 ∪ {s}`):
      have hS_eq : U ∪ (E.chainClass 1 ∪ T.singSet s) = univ := by
        by_contra hne
        have hdisj_U1s : Disjoint U (E.chainClass 1 ∪ T.singSet s) :=
          disjoint_of_mem_colorPartition hU_j2 (by rw [hπ_j2]; exact mem_insert_self _ _)
            (fun e ↦ hU_no_sing s (e ▸ mem_union_right _ (mem_singleton_self _)))
        have hcl_all : ∀ x ∈ U ∪ (E.chainClass 1 ∪ T.singSet s),
            degInto T.toGraph (U ∪ (E.chainClass 1 ∪ T.singSet s)) x = T.toGraph.degree x := by
          intro x hx
          rcases mem_union.1 hx with hU' | h1s
          · rw [← union_assoc, hU_cl4 x hU', hdeg_U4 x hU']
          · rw [degInto_union hdisj_U1s]
            rcases mem_union.1 h1s with h1 | hs'
            · rw [(classDeg_eq_some_iff.1 gch1_U).2 x h1, degInto_union hdisj_1s,
                hch1_c6, show E.lp - 1 = 0 by omega,
                (classDeg_eq_some_iff.1 gself).2 x (by simpa [hch1_c6, hlp_eq1] using h1),
                hdeg_ch1_2 x h1]
              have hs0 : degInto T.toGraph (T.singSet s) x = 0 := by
                have hle := degInto_le_degree (G := T.toGraph)
                  (U ∪ (E.chainClass 1 ∪ T.singSet s)) x
                rw [degInto_union hdisj_U1s, (classDeg_eq_some_iff.1 gch1_U).2 x h1,
                  degInto_union hdisj_1s, hch1_c6, show E.lp - 1 = 0 by omega,
                  (classDeg_eq_some_iff.1 gself).2 x (by simpa [hch1_c6, hlp_eq1] using h1),
                  hdeg_ch1_2 x h1] at hle; omega
              omega
            · rw [(classDeg_eq_some_iff.1 gs_U).2 x hs', mem_singleton.1 hs', hdeg_s2]
              have hle := degInto_le_degree (G := T.toGraph)
                (U ∪ (E.chainClass 1 ∪ T.singSet s)) (.inr s)
              rw [degInto_union hdisj_U1s,
                (classDeg_eq_some_iff.1 gs_U).2 (.inr s) (mem_singleton_self _),
                hdeg_s2] at hle; omega
        exact not_degInto_eq_degree_of_isLongRefinement hT.isLR
          ⟨.inr s, mem_union_right _ (mem_union_right _ (mem_singleton_self _))⟩ hne hcl_all
      have hnS1 : T.nS = 1 := by
        have hpos := Fin.pos s
        by_contra hne1
        obtain ⟨s', hs'_ne⟩ : ∃ s' : Fin T.nS, s' ≠ s := by
          by_cases h0 : s.1 = 0
          · exact ⟨⟨1, by omega⟩, fun e ↦ by have := congrArg Fin.val e; simp [h0] at this⟩
          · exact ⟨⟨0, by omega⟩, fun e ↦ h0 (congrArg Fin.val e).symm⟩
        rcases mem_union.1 (hS_eq ▸ mem_univ (.inr s' : LRVertex T)) with hU' | h1s
        · exact hU_no_sing s' hU'
        · rcases mem_union.1 h1s with h1 | hs'
          · rw [hch1_c6] at h1; simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr_14c,
              or_self] at h1
          · exact hs'_ne (Sum.inr.inj (mem_singleton.1 hs'))
      have hkc_all7 : ∀ i < 7, ∀ j < 7, T.k22 i j = false := fun i hi j _ ↦ by
        have hk : T.k22Count i = 0 := by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact (T.k22Count_eq_zero_iff 0).2 fun m ↦ (hT.k22_zero_at_zero hmax m).1
          · exact (show E.c - 1 = 1 by omega) ▸ hkc1
          · exact (show E.c = 2 by omega) ▸ hkc2
          · exact ha_3 ▸ (T.k22Count_eq_zero_iff T.a).2 fun m ↦ (hT.k22_zero_at_a hmax m).1
          · exact (show T.a + 1 = 4 by omega) ▸ hkc_a1
          · exact hb_5 ▸ (T.k22Count_eq_zero_iff T.b).2 fun m ↦
              (hT.k22_zero_at_b_of_ell_pos hmax (by omega) m).1
          · exact (show T.nP - 1 = 6 by omega) ▸ hkc6
        exact (T.k22Count_eq_zero_iff i).1 hk j
      refine IsClassifiedMax4.of_sporadic24 10 (by decide) ?_
      simp only [sporadicDeg24_eq_cases]
      exact T.iso_mkLRTemplate hnP7 ha_3 hb_5 (finCongr hnS1)
        (fun i hi ↦ by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp [hi0]
          · simpa [show E.c - 1 = 1 by omega] using hic1
          · simpa [show E.c = 2 by omega] using hic
          · simpa [ha_3, hi0] using hi_eq.1
          · simpa [ha_3, hi0] using hi_eq.2.2
          · simpa [hb_5, hi0] using hi_eq.2.1
          · simpa [show T.nP - 1 = 6 by omega] using hin)
        (fun i hi j hj _ ↦ by simpa using hkc_all7 i hi j hj)
        (fun u i hi ↦ by
          have hu : u = s := Fin.ext (by have := u.2; have := s.2; omega)
          rw [hu]
          by_cases h4 : i = 4
          · rw [h4, (show (4 : ℕ) = T.a + 1 by omega), hsp_s.1]; simp
          · have hf : T.sp s i = false := by
              cases b : T.sp s i
              · rfl
              · exact absurd ((hsp_s_only i (by omega) b).trans (by omega)) h4
            rw [hf]; symm; rw [decide_eq_false_iff_not]; simp [h4])
        (fun s₁ s₂ hne ↦ by exfalso; exact hne (Fin.ext (by have := s₁.2; have := s₂.2; omega)))
    · -- **`E.lp = 1, E.t = 1`** (`nP = 8, a = 4, b = 6`) → `sporadicDeg24 13`!
      have hnP8 : T.nP = 8 := by omega
      have ha_4 : T.a = 4 := by omega
      have hb_6 : T.b = 6 := by omega
      have hc3 : E.c = 3 := by omega
      obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
      have hs_ne_sq : s ≠ sq := fun e ↦ hs_nq (e ▸ hsq)
      have hspec := E.ht1_spec sq hsq
      obtain ⟨gself, gM1, hdeg_b, hi13, hi73, hkc1, hkc3, hkc7, _, _, _, _⟩ :=
        E.obs_degree_bottom6_t1 hmax hlp1 hsq
      obtain ⟨y₀, hy₀⟩ := E.chainClass_nonempty (m := 1) hK_pos
      have hy₀6 : y₀ ∈ T.c6 E.d E.c 0 := by simpa [hch1_c6, hlp_eq1] using hy₀
      have h2eq := (hdeg_ch1_2 y₀ hy₀).symm.trans (hdeg_b y₀ hy₀6)
      have hic3 : T.intr 3 = false := by
        rw [hc3] at h2eq
        cases b : T.intr 3
        · rfl
        · simp only [b, Bool.toNat_true] at h2eq; omega
      have hsp_sq3 : T.sp sq 3 = false := by
        rw [hc3, hic3] at h2eq
        cases b : T.sp sq 3
        · rfl
        · simp only [b, Bool.toNat_false, Bool.toNat_true] at h2eq; omega
      have hi1_f : T.intr 1 = false := by
        have := hi13; rw [show E.d - 1 = 1 by omega, hc3, hic3] at this; exact this
      have hi7_f : T.intr 7 = false := by
        have := hi73; rw [show T.nP - 1 = 7 by omega, hc3, hic3] at this; exact this
      have hsp_sq1 : T.sp sq 1 = false := by
        have := hspec.2.2.2.2.2.2.1; rw [show E.d - 1 =
          1 by omega, hc3, hsp_sq3] at this; exact this
      have hsp_sq7 : T.sp sq 7 = true := by
        have := hspec.2.2.2.2.2.1; rw [show T.nP - 1 = 7 by omega, hc3, hsp_sq3] at this; exact this
      have hk27 : T.k22 2 7 = false := by
        have := hspec.2.2.2.2.1
        simpa [show E.c - 1 = 2 by omega, show T.nP - 1 = 7 by omega, hc3, hsp_sq3] using this
      let M1 := T.pSet 2 ∪ T.singSet sq
      have hch2_eq : E.chainClass 2 = M1 := by
        simp [StandardEndData.chainClass_eq_ite, hlp_eq1, show E.c - 1 = 2 by omega, hsq, M1]
      have hM1_j2 : M1 ∈ colorPartition T.toGraph (j₀ - 2) := by
        have hM1_j1 : M1 ∈ colorPartition T.toGraph (j₀ - 1) := by
          rw [hπ_j1]
          refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_,
            hch2_eq ▸ hch_j0 2 (by omega)⟩⟩)
          · have := congrArg Finset.card e
            rw [card_union_of_disjoint (T.pSet_disjoint_singSet 2 sq), T.card_pSet (by omega),
              T.card_singSet, T.card_pSet (by omega)] at this; omega
          · exact absurd (hch2_eq.trans e) (fun h ↦ by
              have := E.chainClass_inj (by omega : 2 ≤ E.lp + E.t) (Nat.zero_le _) h; omega)
        rw [hπ_j2]
        refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hM1_j1⟩⟩)
        · have := congrArg Finset.card e
          rw [card_union_of_disjoint (T.pSet_disjoint_singSet 2 sq), T.card_pSet (by omega),
            T.card_singSet, T.card_singSet] at this; omega
        · exact absurd (hch2_eq.trans e) (fun h ↦ by
            have := E.chainClass_inj (by omega : 2 ≤ E.lp + E.t) hK_pos h; omega)
      have gch1_M1 : classDeg T.toGraph (E.chainClass 1) M1 = some 1 := by
        simpa [hch1_c6, hlp_eq1, M1, show E.c - 1 = 2 by omega, hc3, hsp_sq3] using gM1
      have gs_M1 : classDeg T.toGraph (T.singSet s) M1 = some 0 := by
        rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left]; congr 1
        have hf2 : T.sp s 2 = false := by
          cases b : T.sp s 2
          · rfl
          · have := hsp_s_only 2 (by omega) b; omega
        rw [degInto_union (T.pSet_disjoint_singSet 2 sq),
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 2) (by omega) s).2).2
            (.inr s) (mem_singleton_self _), hf2,
          (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s sq)).2
            (.inr s) (mem_singleton_self _), (T.singEdge_symm s sq).trans (hse_sq_s sq hsq)]; rfl
      have hu_M1 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt) M1 := by
        rw [hCr_j2']
        exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gch1_M1 gs_M1
          (by decide)
      have hU_ne_M1 : U ≠ M1 := fun e ↦ hU_no_sing sq (e ▸ mem_union_right _ (mem_singleton_self _))
      obtain ⟨hsp_j2, _, _⟩ := isSplitPair_of_two_unbalanced hT.isLR (by dsimp [j₀]; omega) hj2_lt
        hU_j2 hM1_j2 hU_ne_M1 hu_U2 hu_M1
      have hUM1_ne_univ : U ∪ M1 ≠ univ := fun e ↦ by
        rcases mem_union.1 (e ▸ mem_univ (.inr s : LRVertex T)) with hU' | hM
        · exact hU_no_sing s hU'
        · rcases mem_union.1 hM with hp | hsq'
          · exact not_mem_pSet_inr_14c T s 2 hp
          · exact hs_ne_sq (Sum.inr.inj (mem_singleton.1 hsq'))
      obtain ⟨hj0_ge4, _, hsame_UM1⟩ : 4 ≤ j₀ ∧ U ∪ M1 ≠ univ ∧
          ∀ x ∈ U ∪ M1, ∀ y ∈ U ∪ M1, T.toGraph.degree x = T.toGraph.degree y := by
        rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega)
            (by dsimp [j₀]; omega : j₀ - 2 < Fintype.card (LRVertex T)) hsp_j2 with
          ⟨_, hu, _⟩ | ⟨h2, hne, hsame⟩
        · exact absurd hu hUM1_ne_univ
        · exact ⟨by omega, hne, hsame⟩
      have hdeg_M1_4 : ∀ y ∈ M1, T.toGraph.degree y = 4 := fun y hy ↦ by
        obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
        have hx0U : x0 ∈ U := mem_union_left _ (hch0_eq ▸ mem_union_left _ hx0)
        exact (hsame_UM1 y (mem_union_right _ hy) x0 (mem_union_left _ hx0U)).trans
          (hdeg_U4 x0 hx0U)
      -- `sp sq 0 = sp sq 4 = sp sq 5 = sp sq 6 = false` (since `U` is closed inside `U ∪ c6 0 ∪
      -- {s}`):
      have hsq_zero_U : T.sp sq 0 = false ∧ T.sp sq 4 = false ∧ T.sp sq 5 = false ∧
          T.sp sq 6 = false := by
        have hdisj_U1s_sq : Disjoint (U ∪ E.chainClass 1 ∪ T.singSet s) (T.singSet sq) :=
          disjoint_singleton_right.2 fun hm ↦ by
            simp only [mem_union] at hm
            rcases hm with (hU' | h1) | hs'
            · exact hU_no_sing sq hU'
            · rw [hch1_c6] at h1; simp only [LRTemplate.c6_eq_union, mem_union,
              not_mem_pSet_inr_14c,
                or_self] at h1
            · exact hs_ne_sq (Sum.inr.inj (mem_singleton.1 hs')).symm
        have hzero_i : ∀ i < 8, T.pSet i ⊆ U → T.sp sq i = false := fun i hi hsub ↦ by
          obtain ⟨x, hx⟩ := T.pSet_nonempty (by omega : i < T.nP)
          have h0 := (adj_mem_and_degInto_zero_of_degInto_eq_degree
            ((hU_cl4 x (hsub hx)).trans (hdeg_U4 x (hsub hx)).symm)).2
            (T.singSet sq) hdisj_U1s_sq
          rw [(classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (by omega) sq).1).2
            x hx] at h0
          cases b : T.sp sq i <;> simp [b] at h0 ⊢
        exact ⟨hzero_i 0 (by decide)
            (by dsimp [U]; rw [hch0_eq]; exact subset_union_left.trans subset_union_left),
          hzero_i 4 (by decide)
            (by dsimp [U]; rw [hch0_eq, LRTemplate.c4_eq_union, Nat.sub_zero, ha_4]
                exact (subset_union_left.trans subset_union_right).trans subset_union_left),
          hzero_i 5 (by decide)
            (by rw [show (5 : ℕ) = T.a + 1 by omega]; exact subset_union_right),
          hzero_i 6 (by decide)
            (by dsimp [U]; rw [hch0_eq, LRTemplate.c4_eq_union, Nat.add_zero, hb_6]
                exact (subset_union_right.trans subset_union_right).trans subset_union_left)⟩
      -- Prove `sp sq 2 = true` (else `singSingCount sq = 2` gives 3 unbalanced at `j₀ - 3`!):
      have hsp_sq2 : T.sp sq 2 = true := by
        cases b : T.sp sq 2
        · exfalso
          have hspc1 : T.singPairCount sq = 1 := by
            have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {7} := by
              ext i; simp only [mem_filter, mem_range, mem_singleton]
              refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_sq7⟩⟩
              rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · rw [hsq_zero_U.1] at hs; cases hs
              · rw [hsp_sq1] at hs; cases hs
              · rw [b] at hs; cases hs
              · rw [hsp_sq3] at hs; cases hs
              · rw [hsq_zero_U.2.1] at hs; cases hs
              · rw [hsq_zero_U.2.2.1] at hs; cases hs
              · rw [hsq_zero_U.2.2.2] at hs; cases hs
              · rfl
            simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
          have hss2 : T.singSingCount sq = 2 := by
            have := T.degree_sing_eq ha2 hab sq
            have := hdeg_M1_4 (.inr sq) (mem_union_right _ (mem_singleton_self _)); omega
          obtain ⟨t₁, t₂, ht₁, ht₂, ht12⟩ := one_lt_card_iff.1 (by
            simp only [LRTemplate.singSingCount_eq_card] at hss2; omega :
            1 < (univ.filter (fun u : Fin T.nS ↦ T.singEdge sq u)).card)
          have hse1 : T.singEdge sq t₁ = true := (mem_filter.1 ht₁).2
          have hse2 : T.singEdge sq t₂ = true := (mem_filter.1 ht₂).2
          have hj3_lt : (j₀ - 3) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
          obtain ⟨_, _, _, hCr_j3, hπ_j3⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
            hj3_lt (by simpa [show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega] using hsp_j2)
          rw [Nat.add_sub_cancel, show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega] at hπ_j3
          have hCr_j3' : splitClass hT.isLR (j₀ - 3) hj3_lt = U ∪ M1 := by
            convert hCr_j3 using 2; omega
          have h1s_j3 : E.chainClass 1 ∪ T.singSet s ∈ colorPartition T.toGraph (j₀ - 3) := by
            rw [hπ_j3]
            refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_,
              by rw [hπ_j2]; exact mem_insert_self _ _⟩⟩)
            · have := congrArg Finset.card e
              rw [card_union_of_disjoint hdisj_1s, E.chainClass_card hK_pos, T.card_singSet,
                card_union_of_disjoint (T.pSet_disjoint_singSet 2 sq), T.card_pSet (by omega),
                T.card_singSet] at this; simp [hlp_eq1] at this
            · exact hU_no_sing s (e.symm ▸ mem_union_right _ (mem_singleton_self _))
          have ht_ok : ∀ t, T.singEdge sq t = true → t ≠ s ∧ t ≠ sq := fun t hse ↦
            ⟨fun e ↦ (by rw [e, hse_sq_s sq hsq] at hse; cases hse),
             fun e ↦ by rw [e, T.singEdge_irrefl] at hse; cases hse⟩
          have ht_j3 : ∀ t, T.singEdge sq t = true →
              T.singSet t ∈ colorPartition T.toGraph (j₀ - 3) := fun t hse ↦ by
            obtain ⟨hns, hnq⟩ := ht_ok t hse
            have ht0 : T.singSet t ∈ colorPartition T.toGraph j₀ := by
              rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
                mem_image.2 ⟨t, mem_filter.2 ⟨mem_univ t,
                  fun e ↦ hnq (Option.some.inj (hsq.symm.trans e)).symm⟩, rfl⟩
            have ht1' : T.singSet t ∈ colorPartition T.toGraph (j₀ - 1) := by
              rw [hπ_j1]
              exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr_14c T t _
                  (by rw [← e]; exact mem_singleton_self _),
                mem_erase.2 ⟨fun e ↦ by
                  have hc := congrArg Finset.card e
                  have hge := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
                  rw [T.card_singSet] at hc; omega, ht0⟩⟩)
            have ht2' : T.singSet t ∈ colorPartition T.toGraph (j₀ - 2) := by
              rw [hπ_j2]
              exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hns (T.singSet_inj e),
                mem_erase.2 ⟨fun e ↦ by
                  have hc := congrArg Finset.card e
                  have hge := E.card_chainClass_ge_three (m := 1) hK_pos
                  rw [T.card_singSet] at hc; omega, ht1'⟩⟩)
            rw [hπ_j3]
            exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
              have hc := congrArg Finset.card e
              rw [card_union_of_disjoint (T.pSet_disjoint_singSet 2 sq), T.card_pSet (by omega),
                T.card_singSet, T.card_singSet] at hc; omega,
              mem_erase.2 ⟨fun e ↦ hU_no_sing t (by rw [← e]; exact mem_singleton_self _), ht2'⟩⟩)
          have hu_1s : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 3) hj3_lt)
              (E.chainClass 1 ∪ T.singSet s) := by
            rw [hCr_j3', isUnbalancedWrt_iff]
            obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
            have hx0U : x0 ∈ U := mem_union_left _ (hch0_eq ▸ mem_union_left _ hx0)
            refine ⟨x0, mem_union_left _ hx0U, .inr sq,
              mem_union_right _ (mem_union_right _ (mem_singleton_self _)), ?_⟩
            have h1 : degInto T.toGraph (E.chainClass 1 ∪ T.singSet s) x0 = 1 := by
              rw [degInto_union hdisj_1s,
                (classDeg_eq_some_iff.1 (E.chainClass_consec hmax (m := 0) hK_pos).1).2
                  x0 (hch0_eq ▸ mem_union_left _ hx0), hstep0,
                (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s).1).2
                  x0 hx0, hsp_s.2.1]; rfl
            have h2 : degInto T.toGraph (E.chainClass 1 ∪ T.singSet s) (.inr sq) = 2 := by
              rw [degInto_union hdisj_1s]
              have hc60 : T.c6 E.d E.c 0 = E.chainClass 1 := by simp [hch1_c6, hlp_eq1]
              have g1 := (classDeg_eq_some_iff.1 hspec.2.2.2.2.2.2.2.2.2.1).2
                (.inr sq) (mem_union_right _ (mem_singleton_self _))
              rw [hc60, hc3, hsp_sq3] at g1
              have g2 := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab sq s)).2
                (.inr sq) (mem_singleton_self _)
              rw [hse_sq_s sq hsq] at g2; simp at g1 g2; omega
            omega
          have hu_t : ∀ t, T.singEdge sq t = true →
              IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 3) hj3_lt) (T.singSet t) :=
            fun t hse ↦ by
              rw [hCr_j3', isUnbalancedWrt_iff]
              obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
              have hx0U : x0 ∈ U := mem_union_left _ (hch0_eq ▸ mem_union_left _ hx0)
              refine ⟨x0, mem_union_left _ hx0U, .inr sq,
                mem_union_right _ (mem_union_right _ (mem_singleton_self _)), ?_⟩
              have h0 : degInto T.toGraph (T.singSet t) x0 = 0 := by
                have ho := hsp_other_U t (ht_ok t hse).1 (fun e ↦ (ht_ok t hse).2
                  (Option.some.inj (hsq.symm.trans e)).symm)
                simpa [ho.1] using (classDeg_eq_some_iff.1
                  (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) t).1).2 x0 hx0
              have h1 : degInto T.toGraph (T.singSet t) (.inr sq) = 1 := by
                simpa [hse] using (classDeg_eq_some_iff.1
                  (T.classDeg_singSet_singSet ha2 hab sq t)).2 (.inr sq) (mem_singleton_self _)
              omega
          exact not_three_unbalanced hT.isLR (by dsimp [j₀]; omega) hj3_lt
            h1s_j3 (ht_j3 t₁ hse1) (ht_j3 t₂ hse2)
            (fun e ↦ by
              have := congrArg Finset.card e
              rw [card_union_of_disjoint hdisj_1s, E.chainClass_card hK_pos,
                T.card_singSet, T.card_singSet] at this; simp [hlp_eq1] at this)
            (fun e ↦ by
              have := congrArg Finset.card e
              rw [card_union_of_disjoint hdisj_1s, E.chainClass_card hK_pos,
                T.card_singSet, T.card_singSet] at this; simp [hlp_eq1] at this)
            (fun e ↦ ht12 (T.singSet_inj e)) hu_1s (hu_t t₁ hse1) (hu_t t₂ hse2)
        · rfl
      -- Now `sp sq 2 = true, sp sq 7 = true`: `singSingCount sq = 0`, `intr 2 = true`, `nS = 2`!
      obtain ⟨_, hsp_sq_o, hse_sq0⟩ :=
        hT.sing_full_of_two_pairs hmax (by decide : (2 : ℕ) ≠ 7) hsp_sq2 hsp_sq7
      have hS_eq : (U ∪ M1) ∪ (E.chainClass 1 ∪ T.singSet s) = univ := by
        by_contra hne
        have hdisj_UM1 : Disjoint U M1 := disjoint_of_mem_colorPartition hU_j2 hM1_j2 hU_ne_M1
        have hdisj_1s_UM1 : Disjoint (U ∪ M1) (E.chainClass 1 ∪ T.singSet s) :=
          disjoint_union_left.2
            ⟨disjoint_of_mem_colorPartition hU_j2 (by rw [hπ_j2]; exact mem_insert_self _ _)
              (fun e ↦ hU_no_sing s (e ▸ mem_union_right _ (mem_singleton_self _))),
             disjoint_of_mem_colorPartition hM1_j2 (by rw [hπ_j2]; exact mem_insert_self _ _)
              (fun e ↦ by
                have := congrArg Finset.card e
                rw [card_union_of_disjoint (T.pSet_disjoint_singSet 2 sq),
                  T.card_pSet (by omega), T.card_singSet, card_union_of_disjoint hdisj_1s,
                  E.chainClass_card hK_pos, T.card_singSet] at this; simp [hlp_eq1] at this)⟩
        have hM1_cl : ∀ y ∈ M1,
            degInto T.toGraph ((U ∪ M1) ∪ (E.chainClass 1 ∪ T.singSet s)) y = 4 := by
          -- `M1` has `degInto (c6 0) = 2`, `degInto M1 = 2` (`sq` has `P_2`, `P_2` has `sq + intr
          -- 2`!)
          have hP2_sp1 : T.spCount 2 = 1 := by
            have f : univ.filter (fun u : Fin T.nS ↦ T.sp u 2) = {sq} :=
              eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp_sq2⟩, fun u hu ↦ by
                by_contra hne'
                have hM1_q : M1 ∈ colorPartition T.toGraph E.q := by
                  rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp [M1, show E.c - 1 =
                    2 by omega])
                have hu_q1 : T.singSet u ∈ colorPartition T.toGraph (E.q - 1) := by
                  rw [E.partition_q_pred]
                  exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
                    mem_union_left _ <| mem_image.2 ⟨u, mem_filter.2 ⟨mem_univ u,
                      fun e ↦ hne' (Option.some.inj (hsq.symm.trans e)).symm⟩, rfl⟩
                have he := eq_of_isBalancedWrt_of_subsets (isBalancedWrt_of_mem_succ
                  (show M1 ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
                    rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hu_q1)
                  subset_union_left subset_union_right
                  (T.classDeg_pSet_singSet ha2 hab (i := 2) (by omega) u).1
                  (T.classDeg_singSet_singSet ha2 hab sq u)
                rw [(mem_filter.1 hu).2, hse_sq0 u] at he; simp at he⟩
            simp only [LRTemplate.spCount_eq_card]; rw [f, card_singleton]
          have hP2_k0 : T.k22Count 2 = 0 := (T.k22Count_eq_zero_iff 2).2 fun j ↦ by
            by_cases hj : j < 8
            · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact (hT.k22_zero_at_zero hmax 2).2
              · exact T.k22_clean 2 1 (Or.inl ⟨by decide, by decide⟩)
              · exact T.k22_clean 2 2 (Or.inl ⟨by decide, by decide⟩)
              · exact T.k22_clean 2 3 (Or.inl ⟨by decide, by decide⟩)
              · exact ha_4 ▸ (hT.k22_zero_at_a hmax 2).2
              · exact (T.k22_symm 2 5).trans ((show T.a + 1 = 5 by omega) ▸
                  (T.k22Count_eq_zero_iff (T.a + 1)).1 hkc_a1 2)
              · exact hb_6 ▸ (hT.k22_zero_at_b_of_ell_pos hmax (by omega) 2).2
              · exact hk27
            · simp [LRTemplate.k22_eq_dite, show ¬ (j < T.nP) by omega]
          have hi2_t : T.intr 2 = true := by
            obtain ⟨x2, hx2⟩ := T.pSet_nonempty (m := 2) (by omega)
            have hd := (hdeg_M1_4 x2 (mem_union_left _ hx2)).symm.trans
              (T.degree_of_mem_pSet ha2 hab hb (by omega) hx2)
            simp only [LRTemplate.pairDegVal_eq_sum] at hd
            simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 2 + 1 < T.nP by omega, ↓reduceIte,
              show (2 : ℕ) ≠ T.a by omega, show (2 : ℕ) ≠ T.b by omega, or_self,
              hP2_k0, hP2_sp1] at hd
            cases b : T.intr 2
            · simp only [b, Bool.toNat_false] at hd; omega
            · rfl
          intro y hy
          have hge : 4 ≤ degInto T.toGraph ((U ∪ M1) ∪ (E.chainClass 1 ∪ T.singSet s)) y := by
            have hsub : M1 ∪ E.chainClass 1 ⊆ (U ∪ M1) ∪ (E.chainClass 1 ∪ T.singSet s) :=
              union_subset (subset_union_right.trans subset_union_left)
                (subset_union_left.trans subset_union_right)
            have hle := degInto_mono (G := T.toGraph) hsub y
            have hdisj_M1_1 : Disjoint M1 (E.chainClass 1) :=
              Finset.disjoint_of_subset_left subset_union_right
                (Finset.disjoint_of_subset_right subset_union_left hdisj_1s_UM1)
            rw [degInto_union hdisj_M1_1] at hle
            have g1 : degInto T.toGraph (E.chainClass 1) y = 2 := by
              have hc60 : T.c6 E.d E.c 0 = E.chainClass 1 := by simp [hch1_c6, hlp_eq1]
              have g := hspec.2.2.2.2.2.2.2.2.2.1
              rw [hc60, show E.c - 1 = 2 by omega, hc3, hsp_sq3] at g
              exact (classDeg_eq_some_iff.1 g).2 y hy
            have g2 : degInto T.toGraph M1 y = 2 := by
              rw [degInto_union (T.pSet_disjoint_singSet 2 sq)]
              rcases mem_union.1 hy with hp2 | hsq'
              · rw [(classDeg_eq_some_iff.1 (T.classDeg_pSet_self ha2 hab (i := 2) (by omega))).2
                  y hp2, hi2_t,
                  (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
                    2) (by omega) sq).1).2
                    y hp2, hsp_sq2]; rfl
              · rw [mem_singleton.1 hsq',
                  (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
                    2) (by omega) sq).2).2
                    (.inr sq) (mem_singleton_self _), hsp_sq2,
                  (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab sq sq)).2
                    (.inr sq) (mem_singleton_self _), T.singEdge_irrefl]; rfl
            omega
          have hle := (degInto_le_degree (G := T.toGraph)
            ((U ∪ M1) ∪ (E.chainClass 1 ∪ T.singSet s)) y).trans (hdeg_M1_4 y hy).le
          omega
        have hcl_all : ∀ x ∈ (U ∪ M1) ∪ (E.chainClass 1 ∪ T.singSet s),
            degInto T.toGraph ((U ∪ M1) ∪ (E.chainClass 1 ∪ T.singSet s)) x =
              T.toGraph.degree x := fun x hx ↦ by
          rcases mem_union.1 hx with hUM | h1s
          · rcases mem_union.1 hUM with hU' | hM
            · have hge := degInto_mono (G := T.toGraph)
                (show U ∪ E.chainClass 1 ∪ T.singSet s ⊆
                  (U ∪ M1) ∪ (E.chainClass 1 ∪ T.singSet s) by
                    intro z hz; simp only [mem_union] at hz; rcases hz with (a | b) | c
                    · exact mem_union_left _ (mem_union_left _ a)
                    · exact mem_union_right _ (mem_union_left _ b)
                    · exact mem_union_right _ (mem_union_right _ c)) x
              rw [hU_cl4 x hU'] at hge
              have hle := (degInto_le_degree (G := T.toGraph)
                ((U ∪ M1) ∪ (E.chainClass 1 ∪ T.singSet s)) x).trans (hdeg_U4 x hU').le
              rw [hdeg_U4 x hU']; omega
            · rw [hM1_cl x hM, hdeg_M1_4 x hM]
          · rcases mem_union.1 h1s with h1 | hs'
            · let S := (U ∪ M1) ∪ (E.chainClass 1 ∪ T.singSet s)
              change degInto T.toGraph S x = T.toGraph.degree x
              have hge : 2 ≤ degInto T.toGraph S x := by
                have hle := degInto_mono (G := T.toGraph) (subset_union_left : U ∪ M1 ⊆ S) x
                rw [degInto_union hdisj_UM1, (classDeg_eq_some_iff.1 gch1_U).2 x h1,
                  (classDeg_eq_some_iff.1 gch1_M1).2 x h1] at hle; omega
              have hle := (degInto_le_degree (G := T.toGraph) S x).trans (hdeg_ch1_2 x h1).le
              rw [hdeg_ch1_2 x h1]; omega
            · let S := (U ∪ M1) ∪ (E.chainClass 1 ∪ T.singSet s)
              change degInto T.toGraph S x = T.toGraph.degree x
              have hge : 2 ≤ degInto T.toGraph S x := by
                have hle := degInto_mono (G := T.toGraph)
                  (subset_union_left.trans subset_union_left : U ⊆ S) x
                rw [(classDeg_eq_some_iff.1 gs_U).2 x hs'] at hle; omega
              rw [mem_singleton.1 hs'] at hge ⊢
              have hle := (degInto_le_degree (G := T.toGraph) S (.inr s)).trans hdeg_s2.le
              omega
        exact not_degInto_eq_degree_of_isLongRefinement hT.isLR
          ⟨.inr s, mem_union_right _ (mem_union_right _ (mem_singleton_self _))⟩ hne hcl_all
      have hcov2 : ∀ u : Fin T.nS, u = sq ∨ u = s := fun u ↦ by
        rcases mem_union.1 (hS_eq ▸ mem_univ (.inr u : LRVertex T)) with hUM | h1s
        · rcases mem_union.1 hUM with hU' | hM
          · exact absurd hU' (hU_no_sing u)
          · rcases mem_union.1 hM with hp | hsq'
            · exact absurd hp (not_mem_pSet_inr_14c T u 2)
            · exact Or.inl (Sum.inr.inj (mem_singleton.1 hsq'))
        · rcases mem_union.1 h1s with h1 | hs'
          · rw [hch1_c6] at h1; simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr_14c,
              or_self] at h1
          · exact Or.inr (Sum.inr.inj (mem_singleton.1 hs'))
      have hkc_all8 : ∀ i < 8, ∀ j < 8, T.k22 i j = false := fun i hi j hj ↦ by
        have hkc7_0 : T.k22Count 7 = 0 := by
          rw [show (7 : ℕ) = T.nP - 1 by omega, hkc7, hc3, hsp_sq3]; rfl
        have hk_not2 : ∀ m < 8, m ≠ 2 → T.k22Count m = 0 := fun m hm hne2 ↦ by
          rcases (by omega : m = 0 ∨ m = 1 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact (T.k22Count_eq_zero_iff 0).2 fun w ↦ (hT.k22_zero_at_zero hmax w).1
          · exact (show E.d - 1 = 1 by omega) ▸ hkc1
          · exact hc3 ▸ hkc3
          · exact ha_4 ▸ (T.k22Count_eq_zero_iff T.a).2 fun w ↦ (hT.k22_zero_at_a hmax w).1
          · exact (show T.a + 1 = 5 by omega) ▸ hkc_a1
          · exact hb_6 ▸ (T.k22Count_eq_zero_iff T.b).2 fun w ↦
              (hT.k22_zero_at_b_of_ell_pos hmax (by omega) w).1
          · exact hkc7_0
        by_cases h1 : i ≠ 2
        · exact (T.k22Count_eq_zero_iff i).1 (hk_not2 i hi h1) j
        · by_cases h2 : j ≠ 2
          · exact (T.k22_symm i j).trans ((T.k22Count_eq_zero_iff j).1 (hk_not2 j hj h2) i)
          · have hi2 : i = 2 := by omega
            have hj2 : j = 2 := by omega
            subst hi2; subst hj2; exact T.k22_clean 2 2 (Or.inl ⟨by decide, by decide⟩)
      have hi2_t : T.intr 2 = true := by
        obtain ⟨x2, hx2⟩ := T.pSet_nonempty (m := 2) (by omega)
        have hspc2 : T.spCount 2 = 1 := by
          have f : univ.filter (fun u : Fin T.nS ↦ T.sp u 2) = {sq} :=
            eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp_sq2⟩, fun u hu ↦ by
              rcases hcov2 u with rfl | rfl
              · rfl
              · have h := (mem_filter.1 hu).2; have := hsp_s_only 2 (by omega) h; omega⟩
          simp only [LRTemplate.spCount_eq_card]; rw [f, card_singleton]
        have hd := (hdeg_M1_4 x2 (mem_union_left _ hx2)).symm.trans
          (T.degree_of_mem_pSet ha2 hab hb (by omega) hx2)
        simp only [LRTemplate.pairDegVal_eq_sum] at hd
        simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 2 + 1 < T.nP by omega, ↓reduceIte,
          show (2 : ℕ) ≠ T.a by omega, show (2 : ℕ) ≠ T.b by omega, or_self, hspc2,
          (T.k22Count_eq_zero_iff 2).2 (fun j ↦ by
            by_cases hj : j < 8
            · exact hkc_all8 2 (by decide) j hj
            · simp [LRTemplate.k22_eq_dite, show ¬ (j < T.nP) by omega])] at hd
        cases b : T.intr 2
        · simp only [b, Bool.toNat_false] at hd; omega
        · rfl
      let σ : Fin T.nS ≃ Fin 2 :=
        { toFun := fun u ↦ if u = sq then 0 else 1
          invFun := fun i ↦ if i.1 = 0 then sq else s
          left_inv := fun u ↦ by rcases hcov2 u with rfl | rfl <;> simp [hs_ne_sq]
          right_inv := fun i ↦ by fin_cases i <;> simp [hs_ne_sq] }
      have hσ0 : (σ sq).1 = 0 := by simp [σ]
      have hσ1 : (σ s).1 = 1 := by simp [σ, hs_ne_sq]
      refine IsClassifiedMax4.of_sporadic24 13 (by decide) ?_
      simp only [sporadicDeg24_eq_cases]
      exact T.iso_mkLRTemplate hnP8 ha_4 hb_6 σ
        (fun i hi ↦ by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp [hi0]
          · simp [hi1_f]
          · simp [hi2_t]
          · simp [hic3]
          · simpa [ha_4, hi0] using hi_eq.1
          · simpa [ha_4, hi0] using hi_eq.2.2
          · simpa [hb_6, hi0] using hi_eq.2.1
          · simp [hi7_f])
        (fun i hi j hj _ ↦ by simpa using hkc_all8 i hi j hj)
        (fun u i hi ↦ by
          rcases hcov2 u with hu | hu
          · rw [hu, hσ0]
            by_cases h2 : i = 2
            · rw [h2, hsp_sq2]; rfl
            · by_cases h7 : i = 7
              · rw [h7, hsp_sq7]; rfl
              · rw [hsp_sq_o i h2 h7]; symm; rw [decide_eq_false_iff_not]; simp [h2, h7]
          · rw [hu, hσ1]
            by_cases h5 : i = 5
            · rw [h5, show T.sp s 5 = true by rw [show (5 : ℕ) = T.a + 1 by omega]; exact hsp_s.1]
              rfl
            · have hf : T.sp s i = false := by
                cases b : T.sp s i
                · rfl
                · exact absurd ((hsp_s_only i (by omega) b).trans (by omega)) h5
              rw [hf]; symm; rw [decide_eq_false_iff_not]; simp [h5])
        (fun s₁ s₂ hne ↦ by
          rcases hcov2 s₁ with h1 | h1 <;> rcases hcov2 s₂ with h2 | h2 <;> rw [h1, h2] at hne ⊢
          · exact absurd rfl hne
          · simp [hse_sq0 s]
          · simp [(T.singEdge_symm s sq).trans (hse_sq0 s)]
          · exact absurd rfl hne)
  · -- **`2 ≤ E.lp`**: `E.chainClass 1` is middle6 (`deg = 2`) → `IsSplitPair (j₀ - 2) U`
    -- `(E.chainClass 2)` → `deg(E.chainClass 2) = 4` → `E.lp = 2, E.t = 1` → `sporadicDeg24 11`!
    have hlp2 : 2 ≤ E.lp := by omega
    have hch2_j2 : E.chainClass 2 ∈ colorPartition T.toGraph (j₀ - 2) := by
      have hch2_j1 : E.chainClass 2 ∈ colorPartition T.toGraph (j₀ - 1) := by
        rw [hπ_j1]
        exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
          have hc := congrArg Finset.card e
          have hge := E.card_chainClass_ge_three (m := 2) (by omega)
          rw [T.card_pSet (by omega)] at hc; omega,
          mem_erase.2 ⟨fun e ↦ by
            have := E.chainClass_inj (by omega) (Nat.zero_le _) e; omega,
            hch_j0 2 (by omega)⟩⟩)
      rw [hπ_j2]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
        have hc := congrArg Finset.card e
        have hge := E.card_chainClass_ge_three (m := 2) (by omega)
        rw [T.card_singSet] at hc; omega,
        mem_erase.2 ⟨fun e ↦ by
          have := E.chainClass_inj (by omega) (by omega) e; omega, hch2_j1⟩⟩)
    have gch1_ch2 : classDeg T.toGraph (E.chainClass 1) (E.chainClass 2) = some 1 := by
      have := (E.chainClass_consec hmax (m := 1) (by omega)).1
      have h1 : E.chainStepDeg 1 = 1 := by
        simp [StandardEndData.chainStepDeg_eq_ite, show 1 < E.lp by omega]
      simpa [h1] using this
    have gs_ch2 : classDeg T.toGraph (T.singSet s) (E.chainClass 2) = some 0 := by
      have hch2_c6 : E.chainClass 2 = T.c6 E.d E.c (E.lp - 2) := by
        simp [StandardEndData.chainClass_eq_ite, hlp2]
      rw [hch2_c6]; simp only [LRTemplate.c6_eq_union]
      obtain ⟨r1, r2, r3⟩ := E.sp_c6_eq_false hmax (by omega : E.lp - 2 < E.lp) s hs_nq
      simpa [r1, r2, r3] using classDeg_union_right
        (disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩)
        (T.classDeg_pSet_singSet ha2 hab (i := E.d - 1 - (E.lp - 2)) (by omega) s).2
        (classDeg_union_right (T.pSet_disjoint (by omega))
          (T.classDeg_pSet_singSet ha2 hab (i := E.c + (E.lp - 2)) (by omega) s).2
          (T.classDeg_pSet_singSet ha2 hab (i := T.nP - 1 - (E.lp - 2)) (by omega) s).2)
    have hu_ch2 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt)
        (E.chainClass 2) := by
      rw [hCr_j2']
      exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gch1_ch2 gs_ch2
        (by decide)
    have hU_ne_ch2 : U ≠ E.chainClass 2 := fun e ↦ by
      have := congrArg Finset.card e
      rw [card_union_of_disjoint hdisj_ch0_a1, E.chainClass_card (Nat.zero_le _),
        E.chainClass_card (by omega), T.card_pSet (by omega)] at this
      split_ifs at this <;> omega
    obtain ⟨hsp_j2, _, _⟩ := isSplitPair_of_two_unbalanced hT.isLR (by dsimp [j₀]; omega) hj2_lt
      hU_j2 hch2_j2 hU_ne_ch2 hu_U2 hu_ch2
    have hU2_ne_univ : U ∪ E.chainClass 2 ≠ univ := fun e ↦ by
      rcases mem_union.1 (e ▸ mem_univ (.inr s : LRVertex T)) with hU' | h2
      · exact hU_no_sing s hU'
      · rw [show E.chainClass 2 = T.c6 E.d E.c (E.lp - 2) by
          simp [StandardEndData.chainClass_eq_ite, hlp2]] at h2
        simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr_14c, or_self] at h2
    obtain ⟨hj0_ge4, _, hsame_U2⟩ : 4 ≤ j₀ ∧ U ∪ E.chainClass 2 ≠ univ ∧
        ∀ x ∈ U ∪ E.chainClass 2, ∀ y ∈ U ∪ E.chainClass 2,
          T.toGraph.degree x = T.toGraph.degree y := by
      rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega)
          (by dsimp [j₀]; omega : j₀ - 2 < Fintype.card (LRVertex T)) hsp_j2 with
        ⟨_, hu, _⟩ | ⟨h2, hne, hsame⟩
      · exact absurd hu hU2_ne_univ
      · exact ⟨by omega, hne, hsame⟩
    have hdeg_ch2_4 : ∀ y ∈ E.chainClass 2, T.toGraph.degree y = 4 := fun y hy ↦ by
      obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
      have hx0U : x0 ∈ U := mem_union_left _ (hch0_eq ▸ mem_union_left _ hx0)
      exact (hsame_U2 y (mem_union_right _ hy) x0 (mem_union_left _ hx0U)).trans
        (hdeg_U4 x0 hx0U)
    -- `deg(c6 (E.lp - 2)) = 4` forces `E.lp = 2` AND `E.t = 1` Layout 1B!
    have hlp_eq2 : E.lp = 2 := by
      by_contra hne2
      obtain ⟨y, hy⟩ := E.chainClass_nonempty (m := 2) (by omega)
      have hy6 : y ∈ T.c6 E.d E.c (E.lp - 2) := by
        simpa [StandardEndData.chainClass_eq_ite, hlp2] using hy
      have hle := (E.obs_degree_middle6 hmax (by omega : 1 ≤ E.lp - 2) (by omega)).2.1 y hy6
      have hd4 := hdeg_ch2_4 y hy
      cases b : T.intr (E.c + (E.lp - 2))
      · simp only [b, Bool.toNat_false] at hle; omega
      · simp only [b, Bool.toNat_true] at hle; omega
    have ht1 : E.t = 1 := by
      rcases E.ht with ht0 | ht1
      · exfalso
        obtain ⟨y, hy⟩ := E.chainClass_nonempty (m := 2) (by omega)
        have hy6 : y ∈ T.c6 E.d E.c 0 := by
          simpa [StandardEndData.chainClass_eq_ite, hlp_eq2] using hy
        have hd2 := (E.obs_degree_bottom6_t0 hmax (by omega) ht0).2.1 y hy6
        have hd4 := hdeg_ch2_4 y hy; omega
      · exact ht1
    have hnP11 : T.nP = 11 := by omega
    have ha_6 : T.a = 6 := by omega
    have hb_8 : T.b = 8 := by omega
    have hc4 : E.c = 4 := by omega
    obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
    have hs_ne_sq : s ≠ sq := fun e ↦ hs_nq (e ▸ hsq)
    have hspec := E.ht1_spec sq hsq
    -- Extract middle6 (`h = 1`: `P_1, P_5, P_9`) flags from `deg = 2`:
    obtain ⟨_, hdeg_m1, hi15, hi95, hkc1, hkc5, hkc9, _, _, _⟩ :=
      E.obs_degree_middle6 hmax (h := 1) (by decide) (by omega)
    obtain ⟨y₁, hy₁⟩ := E.chainClass_nonempty (m := 1) hK_pos
    have hy₁6 : y₁ ∈ T.c6 E.d E.c 1 := by simpa [hch1_c6, hlp_eq2] using hy₁
    have hi5_f : T.intr 5 = false := by
      have h2 := (hdeg_ch1_2 y₁ hy₁).symm.trans (hdeg_m1 y₁ hy₁6)
      rw [show E.c + 1 = 5 by omega] at h2
      cases b : T.intr 5
      · rfl
      · simp only [b, Bool.toNat_true] at h2; omega
    have hi1_f : T.intr 1 = false := by
      have := hi15; rw [show E.d - 1 - 1 = 1 by omega, show E.c + 1 = 5 by omega, hi5_f] at this
      exact this
    have hi9_f : T.intr 9 = false := by
      have := hi95; rw [show T.nP - 1 - 1 = 9 by omega, show E.c + 1 = 5 by omega, hi5_f] at this
      exact this
    -- Extract bottom6 (`h = 0`: `P_2, P_4, P_10`) & Layout 1B (`M_1 = P_3 ∪ {sq}`) flags from `deg
    -- = 4`:
    obtain ⟨gself0, gM10, hdeg_b0, hi24, hi104, hkc2, hkc4, hkc10, _, _, _, h1B⟩ :=
      E.obs_degree_bottom6_t1 hmax (by omega) hsq
    obtain ⟨y₂, hy₂⟩ := E.chainClass_nonempty (m := 2) (by omega)
    have hy₂6 : y₂ ∈ T.c6 E.d E.c 0 := by
      simpa [StandardEndData.chainClass_eq_ite, hlp_eq2] using hy₂
    have h4eq := (hdeg_ch2_4 y₂ hy₂).symm.trans (hdeg_b0 y₂ hy₂6)
    have hsp_sq4 : T.sp sq 4 = true := by
      rw [hc4] at h4eq
      cases b1 : T.sp sq 4
      · cases b2 : T.intr 4
        · simp only [b1, b2, Bool.toNat_false] at h4eq; omega
        · simp only [b1, b2, Bool.toNat_false, Bool.toNat_true] at h4eq; omega
      · rfl
    have hi4_t : T.intr 4 = true := by
      rw [hc4, hsp_sq4] at h4eq
      cases b2 : T.intr 4
      · simp only [b2, Bool.toNat_false, Bool.toNat_true] at h4eq; omega
      · rfl
    have hi2_t : T.intr 2 = true := by
      have := hi24; rw [show E.d - 1 = 2 by omega, hc4, hi4_t] at this; exact this
    have hi10_t : T.intr 10 = true := by
      have := hi104; rw [show T.nP - 1 = 10 by omega, hc4, hi4_t] at this; exact this
    obtain ⟨hdeg_M1_4, hi3_f, hspc3, _, hsp_sq_o, hse_sq0⟩ := h1B (hc4.symm ▸ hsp_sq4)
    have hsp_sq2 : T.sp sq 2 = true := by
      have := hspec.2.2.2.2.2.2.1; rw [show E.d - 1 = 2 by omega, hc4, hsp_sq4] at this; exact this
    have hk310 : T.k22 3 10 = true := by
      have := hspec.2.2.2.2.1
      simpa [show E.c - 1 = 3 by omega, show T.nP - 1 = 10 by omega, hc4, hsp_sq4] using this
    -- Show `S = U ∪ c6 0 ∪ M_1 ∪ (c6 1 ∪ {s}) = univ`, so `T.nS = 2` (`{sq, s}`)!
    let M1 := T.pSet 3 ∪ T.singSet sq
    have hch2_c6 : E.chainClass 2 = T.c6 E.d E.c 0 := by
      simp [StandardEndData.chainClass_eq_ite, hlp_eq2]
    have hS_eq : (U ∪ E.chainClass 2 ∪ M1) ∪ (E.chainClass 1 ∪ T.singSet s) = univ := by
      by_contra hne
      have hdisj_U2 : Disjoint U (E.chainClass 2) :=
        disjoint_of_mem_colorPartition hU_j2 hch2_j2 hU_ne_ch2
      have hch2_cl : ∀ y ∈ E.chainClass 2,
          degInto T.toGraph ((U ∪ E.chainClass 2 ∪ M1) ∪ (E.chainClass 1 ∪ T.singSet s)) y = 4 := by
        intro y hy
        have hy6 : y ∈ T.c6 E.d E.c 0 := hch2_c6 ▸ hy
        have hsub : E.chainClass 2 ∪ M1 ∪ E.chainClass 1 ⊆
            (U ∪ E.chainClass 2 ∪ M1) ∪ (E.chainClass 1 ∪ T.singSet s) := by
          intro z hz; simp only [mem_union] at hz
          rcases hz with (a | b) | c
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _ a))
          · exact mem_union_left _ (mem_union_right _ b)
          · exact mem_union_right _ (mem_union_left _ c)
        have hdisj_2M : Disjoint (E.chainClass 2) M1 := by
          rw [hch2_c6]; simp only [LRTemplate.c6_eq_union, M1]
          refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
              disjoint_singleton_right.2 (not_mem_pSet_inr_14c T sq _)⟩,
            disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
                disjoint_singleton_right.2 (not_mem_pSet_inr_14c T sq _)⟩,
              disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
                disjoint_singleton_right.2 (not_mem_pSet_inr_14c T sq _)⟩⟩⟩
        have hdisj_2M_1 : Disjoint (E.chainClass 2 ∪ M1) (E.chainClass 1) := by
          refine disjoint_union_left.2
            ⟨disjoint_of_mem_colorPartition (hch_j0 2 (by omega)) (hch_j0 1 hK_pos)
              (fun e ↦ by have := E.chainClass_inj (by omega) (by omega) e; omega), ?_⟩
          rw [hch1_c6]; simp only [LRTemplate.c6_eq_union, M1]
          refine disjoint_union_left.2
            ⟨disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
              disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩,
             disjoint_singleton_left.2 (by simp [not_mem_pSet_inr_14c])⟩
        have hle := degInto_mono (G := T.toGraph) hsub y
        have gM10' : classDeg T.toGraph (E.chainClass 2) M1 = some 2 := by
          rw [hch2_c6]
          simpa [M1, show E.c - 1 = 3 by omega, hc4, hsp_sq4] using gM10
        rw [degInto_union hdisj_2M_1, degInto_union hdisj_2M,
          (classDeg_eq_some_iff.1 (hch2_c6.symm ▸ gself0)).2 y hy, hc4, hi4_t,
          (classDeg_eq_some_iff.1 gM10').2 y hy,
          (classDeg_eq_some_iff.1 (E.chainClass_consec hmax (m := 1) (by omega)).2).2 y hy,
          show E.chainStepDeg 1 = 1 by simp [StandardEndData.chainStepDeg_eq_ite, hlp_eq2]] at hle
        have hle2 := (degInto_le_degree (G := T.toGraph)
          ((U ∪ E.chainClass 2 ∪ M1) ∪ (E.chainClass 1 ∪ T.singSet s)) y).trans (hdeg_ch2_4 y hy).le
        simp only [Bool.toNat_true, show 1 < E.lp by omega, ↓reduceIte] at hle; omega
      have hM1_cl : ∀ y ∈ M1,
          degInto T.toGraph ((U ∪ E.chainClass 2 ∪ M1) ∪ (E.chainClass 1 ∪ T.singSet s)) y = 4 := by
        intro y hy
        let S := (U ∪ E.chainClass 2 ∪ M1) ∪ (E.chainClass 1 ∪ T.singSet s)
        change degInto T.toGraph S y = 4
        have hle := degInto_mono (G := T.toGraph)
          (subset_union_right.trans (subset_union_left.trans subset_union_left) :
            E.chainClass 2 ⊆ S) y
        have g := hspec.2.2.2.2.2.2.2.2.2.1
        rw [← hch2_c6, show E.c - 1 = 3 by omega, hc4, hsp_sq4] at g
        rw [(classDeg_eq_some_iff.1 g).2 y hy] at hle
        have hle2 := (degInto_le_degree (G := T.toGraph) S y).trans
          (hdeg_M1_4 y (by simpa [M1, show E.c - 1 = 3 by omega] using hy)).le
        simp only [Bool.toNat_true] at hle; omega
      have hcl_all : ∀ x ∈ (U ∪ E.chainClass 2 ∪ M1) ∪ (E.chainClass 1 ∪ T.singSet s),
          degInto T.toGraph ((U ∪ E.chainClass 2 ∪ M1) ∪ (E.chainClass 1 ∪ T.singSet s)) x =
            T.toGraph.degree x := fun x hx ↦ by
        let S := (U ∪ E.chainClass 2 ∪ M1) ∪ (E.chainClass 1 ∪ T.singSet s)
        change degInto T.toGraph S x = T.toGraph.degree x
        simp only [mem_union] at hx
        rcases hx with ((hU' | h2) | hM) | (h1 | hs')
        · have hge := degInto_mono (G := T.toGraph)
            (show U ∪ E.chainClass 1 ∪ T.singSet s ⊆ S by
              intro z hz; simp only [mem_union] at hz
              rcases hz with (a | b) | c
              · exact mem_union_left _ (mem_union_left _ (mem_union_left _ a))
              · exact mem_union_right _ (mem_union_left _ b)
              · exact mem_union_right _ (mem_union_right _ c)) x
          rw [hU_cl4 x hU'] at hge
          have hle := (degInto_le_degree (G := T.toGraph) S x).trans (hdeg_U4 x hU').le
          rw [hdeg_U4 x hU']; omega
        · rw [hch2_cl x h2, hdeg_ch2_4 x h2]
        · rw [hM1_cl x hM, hdeg_M1_4 x (by simpa [M1, show E.c - 1 = 3 by omega] using hM)]
        · have hge := degInto_mono (G := T.toGraph)
            (subset_union_left.trans subset_union_left : U ∪ E.chainClass 2 ⊆ S) x
          rw [degInto_union hdisj_U2, (classDeg_eq_some_iff.1 gch1_U).2 x h1,
            (classDeg_eq_some_iff.1 gch1_ch2).2 x h1] at hge
          have hle := (degInto_le_degree (G := T.toGraph) S x).trans (hdeg_ch1_2 x h1).le
          rw [hdeg_ch1_2 x h1]; omega
        · have hge := degInto_mono (G := T.toGraph)
            (subset_union_left.trans (subset_union_left.trans subset_union_left) : U ⊆ S) x
          rw [(classDeg_eq_some_iff.1 gs_U).2 x hs'] at hge
          rw [mem_singleton.1 hs'] at hge ⊢
          have hle := (degInto_le_degree (G := T.toGraph) S (.inr s)).trans hdeg_s2.le; omega
      exact not_degInto_eq_degree_of_isLongRefinement hT.isLR
        ⟨.inr s, mem_union_right _ (mem_union_right _ (mem_singleton_self _))⟩ hne hcl_all
    have hcov2 : ∀ u : Fin T.nS, u = sq ∨ u = s := fun u ↦ by
      have hm : (.inr u : LRVertex T) ∈
          (U ∪ E.chainClass 2 ∪ M1) ∪ (E.chainClass 1 ∪ T.singSet s) := hS_eq ▸ mem_univ _
      simp only [mem_union] at hm
      rcases hm with ((hU' | h2) | hM) | (h1 | hs')
      · exact absurd hU' (hU_no_sing u)
      · rw [hch2_c6] at h2; simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr_14c,
          or_self] at h2
      · rcases mem_union.1 hM with hp | hsq'
        · exact absurd hp (not_mem_pSet_inr_14c T u 3)
        · exact Or.inl (Sum.inr.inj (mem_singleton.1 hsq'))
      · rw [hch1_c6] at h1; simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr_14c,
          or_self] at h1
      · exact Or.inr (Sum.inr.inj (mem_singleton.1 hs'))
    have hkc_non310 : ∀ m < 11, m ≠ 3 → m ≠ 10 → T.k22Count m = 0 := fun m hm hn3 hn10 ↦ by
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (T.k22Count_eq_zero_iff 0).2 fun w ↦ (hT.k22_zero_at_zero hmax w).1
      · exact (show E.d - 1 - 1 = 1 by omega) ▸ hkc1
      · exact (show E.d - 1 = 2 by omega) ▸ hkc2
      · exact hc4 ▸ hkc4
      · exact (show E.c + 1 = 5 by omega) ▸ hkc5
      · exact ha_6 ▸ (T.k22Count_eq_zero_iff T.a).2 fun w ↦ (hT.k22_zero_at_a hmax w).1
      · exact (show T.a + 1 = 7 by omega) ▸ hkc_a1
      · exact hb_8 ▸ (T.k22Count_eq_zero_iff T.b).2 fun w ↦
          (hT.k22_zero_at_b_of_ell_pos hmax (by omega) w).1
      · exact (show T.nP - 1 - 1 = 9 by omega) ▸ hkc9
    let σ : Fin T.nS ≃ Fin 2 :=
      { toFun := fun u ↦ if u = sq then 0 else 1
        invFun := fun i ↦ if i.1 = 0 then sq else s
        left_inv := fun u ↦ by rcases hcov2 u with rfl | rfl <;> simp [hs_ne_sq]
        right_inv := fun i ↦ by fin_cases i <;> simp [hs_ne_sq] }
    have hσ0 : (σ sq).1 = 0 := by simp [σ]
    have hσ1 : (σ s).1 = 1 := by simp [σ, hs_ne_sq]
    refine IsClassifiedMax4.of_sporadic24 11 (by decide) ?_
    simp only [sporadicDeg24_eq_cases]
    exact T.iso_mkLRTemplate hnP11 ha_6 hb_8 σ
      (fun i hi ↦ by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
            i = 8 ∨ i = 9 ∨ i = 10) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp [hi0]
        · simp [hi1_f]
        · simp [hi2_t]
        · simpa [show E.c - 1 = 3 by omega] using hi3_f
        · simp [hi4_t]
        · simp [hi5_f]
        · simpa [ha_6, hi0] using hi_eq.1
        · simpa [ha_6, hi0] using hi_eq.2.2
        · simpa [hb_8, hi0] using hi_eq.2.1
        · simp [hi9_f]
        · simp [hi10_t])
      (fun i hi j hj _ ↦ by
        by_cases he : (i = 3 ∧ j = 10) ∨ (i = 10 ∧ j = 3)
        · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa using hk310
          · simpa using (T.k22_symm 10 3).trans hk310
        · have hkf : T.k22 i j = false := by
            by_cases h1 : i ≠ 3 ∧ i ≠ 10
            · exact (T.k22Count_eq_zero_iff i).1 (hkc_non310 i hi h1.1 h1.2) j
            · by_cases h2 : j ≠ 3 ∧ j ≠ 10
              · exact (T.k22_symm i j).trans ((T.k22Count_eq_zero_iff j).1
                  (hkc_non310 j hj h2.1 h2.2) i)
              · rcases (by omega : i = 3 ∧ j = 3 ∨ i = 10 ∧ j = 10) with
                  ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact T.k22_clean _ _ (Or.inl ⟨by omega, by omega⟩)
          rw [hkf]; symm; rw [decide_eq_false_iff_not]; simp; omega)
      (fun u i hi ↦ by
        rcases hcov2 u with hu | hu
        · rw [hu, hσ0]
          by_cases h2 : i = 2
          · rw [h2, hsp_sq2]; rfl
          · by_cases h4 : i = 4
            · rw [h4, hsp_sq4]; rfl
            · rw [hsp_sq_o i (by rw [show E.d - 1 = 2 by omega]; exact h2)
                (by rw [hc4]; exact h4)]
              symm; rw [decide_eq_false_iff_not]; simp [h2, h4]
        · rw [hu, hσ1]
          by_cases h7 : i = 7
          · rw [h7, show T.sp s 7 = true by rw [show (7 : ℕ) = T.a + 1 by omega]; exact hsp_s.1]
            rfl
          · have hf : T.sp s i = false := by
              cases b : T.sp s i
              · rfl
              · exact absurd ((hsp_s_only i (by omega) b).trans (by omega)) h7
            rw [hf]; symm; rw [decide_eq_false_iff_not]; simp [h7])
      (fun s₁ s₂ hne ↦ by
        rcases hcov2 s₁ with h1 | h1 <;> rcases hcov2 s₂ with h2 | h2 <;> rw [h1, h2] at hne ⊢
        · exact absurd rfl hne
        · simp [hse_sq0 s]
        · simp [(T.singEdge_symm s sq).trans (hse_sq0 s)]
        · exact absurd rfl hne)


end DGT14C2

end Papers.arxiv_2510_20802
