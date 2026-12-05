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

public import Papers.arxiv_2510_20802.MaxDegreeFourDGT14A

/-!
# Section 5 Case `d = ℓ + 2`, Lemma 5.14 Part B (`MaxDegreeFourDGT14B`)

This module proves the `d = ℓ + 2` branch of **Lemma 5.14** (`main.tex:1408-1480`) under standard
Lean axioms (`StandardEndData.lem_l12_triple_Pa1_d2`): when `E.d = T.ell + 2`, `T.b = T.a + 2`,
and `IsSplitPair (E.q - T.ell - 1) (E.chainClass 0) (P_{a+1})`, necessarily `E.lp = 0, E.t = 0`
(`nP = 5, a = 2, b = 4`) and `T.toGraph` is isomorphic to `sporadicDeg34 8` or `sporadicDeg34 9`.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DGT14B

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

private lemma not_mem_pSet_inr_14b (T : LRTemplate) (s : Fin T.nS) (k : ℕ) :
    (.inr s : LRVertex T) ∉ T.pSet k := fun h ↦ by
  simp only [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at h
  split_ifs at h <;> simp at h

private lemma lem_l12_triple_Pa1_d2_sing_branch
    (ha_2 : T.a = 2) (hnP5 : T.nP = 5) (hsq_none : E.singQ = none)
    (hj0_ge3 : 3 ≤ E.q - T.ell - 1) (hj0_lt : E.q - T.ell - 1 < Fintype.card (LRVertex T))
    {s s' : Fin T.nS} (hs'_ne : s' ≠ s) {dP0_B'' : ℕ}
    (hπ_j0 : colorPartition T.toGraph (E.q - T.ell - 1) =
      ((E.singAtQ ∪ (Iic E.lp).image E.chainClass) ∪
        ((range T.nP).filter
          (fun i ↦ i + T.ell + 1 < E.d ∨ (T.a < i ∧ i < T.b))).image T.pSet) ∪
        E.mt)
    (hπ_j1 : colorPartition T.toGraph (E.q - T.ell - 1 - 1) =
      insert (E.chainClass 0 ∪ T.pSet (T.a + 1))
        (((colorPartition T.toGraph (E.q - T.ell - 1)).erase (E.chainClass 0)).erase
          (T.pSet (T.a + 1))))
    (hπ_j2 : colorPartition T.toGraph (E.q - T.ell - 1 - 2) =
      insert (T.pSet 0 ∪ T.singSet s)
        (((colorPartition T.toGraph (E.q - T.ell - 1 - 1)).erase (T.pSet 0)).erase (T.singSet s)))
    (hU_no_sing : ∀ u : Fin T.nS, (.inr u : LRVertex T) ∉ E.chainClass 0 ∪ T.pSet (T.a + 1))
    (hch0_U_deg : classDeg T.toGraph (E.chainClass 0) (E.chainClass 0 ∪ T.pSet (T.a + 1)) =
      some (2 + (T.intr 2).toNat))
    (gP3_U : classDeg T.toGraph (T.pSet (T.a + 1)) (E.chainClass 0 ∪ T.pSet (T.a + 1)) =
      some (2 + (T.intr 3).toNat))
    (hi3_eq : T.intr 3 = T.intr 2)
    (hsp_other_U : ∀ u : Fin T.nS, u ≠ s →
      T.sp u 1 = false ∧ T.sp u 2 = false ∧ T.sp u 3 = false ∧ T.sp u 4 = false)
    (hdeg_U : ∀ x ∈ E.chainClass 0 ∪ T.pSet (T.a + 1),
      T.toGraph.degree x = 3 + (T.intr 2).toNat)
    (hU_cl_M : ∀ x ∈ E.chainClass 0 ∪ T.pSet (T.a + 1),
      degInto T.toGraph ((E.chainClass 0 ∪ T.pSet (T.a + 1)) ∪ (T.pSet 0 ∪ T.singSet s)) x =
        3 + (T.intr 2).toNat)
    (hsp_j2 : IsSplitPair T.toGraph (E.q - T.ell - 1 - 2)
      (E.chainClass 0 ∪ T.pSet (T.a + 1)) (T.singSet s'))
    (fP0_B'' : ∀ u ∈ T.pSet 0, degInto T.toGraph (T.singSet s') u = dP0_B'')
    (hdiff_B'' : degInto T.toGraph (T.singSet s') (.inr s) = dP0_B'' + 1) : False := by
  have ha2 := hT.ha2; have hab := hT.hab
  let j₀ := E.q - T.ell - 1
  let U := E.chainClass 0 ∪ T.pSet (T.a + 1)
  let M := T.pSet 0 ∪ T.singSet s
  have hse_ss' : T.singEdge s s' = true := by
    have gs := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s s')).2
      (.inr s) (mem_singleton_self _)
    cases b : T.singEdge s s'
    · exfalso; simp only [b, Bool.toNat_false] at gs; omega
    · rfl
  have hsp_s'0 : T.sp s' 0 = false := by
    obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
    have e0 := (fP0_B'' x0 hx0).symm.trans
      ((classDeg_eq_some_iff.1
        (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s').1).2 x0 hx0)
    have gs := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s s')).2
      (.inr s) (mem_singleton_self _)
    rw [hse_ss'] at gs; simp only [Bool.toNat_true] at gs
    cases b : T.sp s' 0
    · rfl
    · exfalso; simp only [b, Bool.toNat_true] at e0; omega
  have hUs'_ne_univ : U ∪ T.singSet s' ≠ univ := fun e ↦ by
    rcases mem_union.1 (e ▸ mem_univ (.inr s : LRVertex T)) with hU' | hs'
    · exact hU_no_sing s hU'
    · exact hs'_ne (Sum.inr.inj (mem_singleton.1 hs')).symm
  obtain ⟨hj0_ge4, _, hsame_Us'⟩ : 4 ≤ j₀ ∧ U ∪ T.singSet s' ≠ univ ∧
      ∀ x ∈ U ∪ T.singSet s', ∀ y ∈ U ∪ T.singSet s',
        T.toGraph.degree x = T.toGraph.degree y := by
    rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega)
        (by dsimp [j₀]; omega : j₀ - 2 < Fintype.card (LRVertex T)) hsp_j2 with
      ⟨_, hu, _⟩ | ⟨h2, hne, hsame⟩
    · exact absurd hu hUs'_ne_univ
    · exact ⟨by omega, hne, hsame⟩
  have hdeg_s' : T.toGraph.degree (.inr s') = 3 + (T.intr 2).toNat := by
    obtain ⟨x3, hx3⟩ := T.pSet_nonempty (m := 3) (by omega)
    exact (hsame_Us' (.inr s') (mem_union_right _ (mem_singleton_self _))
      x3 (mem_union_left _ (mem_union_right _
        ((show T.a + 1 = 3 by omega).symm ▸ hx3)))).trans
      (hdeg_U x3 (mem_union_right _ ((show T.a + 1 = 3 by omega).symm ▸ hx3)))
  have hspc_s'0 : T.singPairCount s' = 0 := by
    simp only [LRTemplate.singPairCount_eq_card]; rw [card_eq_zero, filter_eq_empty_iff]
    intro i hi; rw [mem_range] at hi
    have ho := hsp_other_U s' hs'_ne
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
      rfl | rfl | rfl | rfl | rfl
    · simp [hsp_s'0]
    · simp [ho.1]
    · simp [ho.2.1]
    · simp [ho.2.2.1]
    · simp [ho.2.2.2]
  have hss_s' : T.singSingCount s' = 3 + (T.intr 2).toNat := by
    have := T.degree_sing_eq ha2 hab s'; omega
  have hcard_er : 2 ≤
      ((univ.filter (fun u : Fin T.nS ↦ T.singEdge s' u)).erase s).card := by
    have hm : s ∈ univ.filter (fun u : Fin T.nS ↦ T.singEdge s' u) :=
      mem_filter.2 ⟨mem_univ _, (T.singEdge_symm s' s).trans hse_ss'⟩
    rw [card_erase_of_mem hm]
    simp only [LRTemplate.singSingCount_eq_card] at hss_s'; omega
  obtain ⟨t₁, t₂, ht₁, ht₂, ht12⟩ := one_lt_card_iff.1
    (by omega : 1 < ((univ.filter (fun u : Fin T.nS ↦ T.singEdge s' u)).erase s).card)
  have hf1 : t₁ ≠ s ∧ T.singEdge s' t₁ = true :=
    ⟨(mem_erase.1 ht₁).1, (mem_filter.1 (mem_erase.1 ht₁).2).2⟩
  have hf2 : t₂ ≠ s ∧ T.singEdge s' t₂ = true :=
    ⟨(mem_erase.1 ht₂).1, (mem_filter.1 (mem_erase.1 ht₂).2).2⟩
  have hj3_lt : (j₀ - 3) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, _, hCr_j3, hπ_j3⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj3_lt (by simpa [show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega] using hsp_j2)
  rw [Nat.add_sub_cancel, show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega] at hπ_j3
  have hCr_j3' : splitClass hT.isLR (j₀ - 3) hj3_lt = U ∪ T.singSet s' := by
    convert hCr_j3 using 2; omega
  have hUs'_j3 : U ∪ T.singSet s' ∈ colorPartition T.toGraph (j₀ - 3) := by
    rw [hπ_j3]; exact mem_insert_self _ _
  have ht_j3 : ∀ t : Fin T.nS, t ≠ s → T.singEdge s' t = true →
      T.singSet t ∈ colorPartition T.toGraph (j₀ - 3) := fun t hns hse ↦ by
    have hne_s' : t ≠ s' := fun e ↦ by rw [e, T.singEdge_irrefl] at hse; cases hse
    have ht0 : T.singSet t ∈ colorPartition T.toGraph j₀ := by
      rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
        mem_image.2 ⟨t, mem_filter.2 ⟨mem_univ t, by rw [hsq_none]; simp⟩, rfl⟩
    have ht1 : T.singSet t ∈ colorPartition T.toGraph (j₀ - 1) := by
      rw [hπ_j1]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr_14b T t _
          (by rw [← e]; exact mem_singleton_self _),
        mem_erase.2 ⟨fun e ↦ by
          have hc := congrArg Finset.card e
          have := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
          rw [T.card_singSet] at hc; omega, ht0⟩⟩)
    have ht2 : T.singSet t ∈ colorPartition T.toGraph (j₀ - 2) := by
      rw [hπ_j2]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hns (T.singSet_inj e),
        mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr_14b T t 0
          (by rw [← e]; exact mem_singleton_self _), ht1⟩⟩)
    rw [hπ_j3]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hne_s' (T.singSet_inj e),
      mem_erase.2 ⟨fun e ↦ hU_no_sing t (by rw [← e]; exact mem_singleton_self _), ht2⟩⟩)
  have hP3_sub_U : T.pSet 3 ⊆ U := by dsimp only [U]; rw [ha_2]; exact subset_union_right
  have hu_self : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 3) hj3_lt)
      (U ∪ T.singSet s') := by
    rw [hCr_j3']
    have hdisj_Us' : Disjoint U (T.singSet s') := disjoint_singleton_right.2 (hU_no_sing s')
    have g1 : classDeg T.toGraph U (U ∪ T.singSet s') = some (2 + (T.intr 2).toNat) := by
      have gU_s' : classDeg T.toGraph U (T.singSet s') = some 0 :=
        classDeg_eq_some_iff.2 ⟨(T.pSet_nonempty (m := 3) (by omega)).mono hP3_sub_U, fun x hx ↦
          (adj_mem_and_degInto_zero_of_degInto_eq_degree
            ((hU_cl_M x hx).trans (hdeg_U x hx).symm)).2 (T.singSet s')
            (disjoint_singleton_right.2 fun hm ↦ by
              rcases mem_union.1 hm with hU' | hM'
              · exact hU_no_sing s' hU'
              · rcases mem_union.1 hM' with hp | hs'
                · exact not_mem_pSet_inr_14b T s' 0 hp
                · exact hs'_ne (Sum.inr.inj (mem_singleton.1 hs')))⟩
      have gU_U : classDeg T.toGraph U U = some (2 + (T.intr 2).toNat) :=
        classDeg_union_left hch0_U_deg (hi3_eq ▸ gP3_U)
      simpa using classDeg_union_right hdisj_Us' gU_U gU_s'
    have g2 : classDeg T.toGraph (T.singSet s') (U ∪ T.singSet s') = some 0 := by
      have gs'_U : classDeg T.toGraph (T.singSet s') U = some 0 := by
        rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left]; congr 1
        refine degInto_eq_zero_iff.2 fun w hw hadj ↦ ?_
        have hcl := (adj_mem_and_degInto_zero_of_degInto_eq_degree
          ((hU_cl_M w hw).trans (hdeg_U w hw).symm)).1 (.inr s') hadj.symm
        rcases mem_union.1 hcl with hU' | hM'
        · exact hU_no_sing s' hU'
        · rcases mem_union.1 hM' with hp | hs'
          · exact not_mem_pSet_inr_14b T s' 0 hp
          · exact hs'_ne (Sum.inr.inj (mem_singleton.1 hs'))
      simpa [T.singEdge_irrefl] using classDeg_union_right hdisj_Us' gs'_U
        (T.classDeg_singSet_singSet ha2 hab s' s')
    exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right g1 g2 (by omega)
  have hu_t : ∀ t : Fin T.nS, t ≠ s → T.singEdge s' t = true →
      IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 3) hj3_lt) (T.singSet t) :=
    fun t hns hse ↦ by
      rw [hCr_j3']
      have g1 : classDeg T.toGraph U (T.singSet t) = some 0 :=
        classDeg_eq_some_iff.2 ⟨(T.pSet_nonempty (m := 3) (by omega)).mono hP3_sub_U, fun x hx ↦
          (adj_mem_and_degInto_zero_of_degInto_eq_degree
            ((hU_cl_M x hx).trans (hdeg_U x hx).symm)).2 (T.singSet t)
            (disjoint_singleton_right.2 fun hm ↦ by
              rcases mem_union.1 hm with hU' | hM'
              · exact hU_no_sing t hU'
              · rcases mem_union.1 hM' with hp | hs'
                · exact not_mem_pSet_inr_14b T t 0 hp
                · exact hns (Sum.inr.inj (mem_singleton.1 hs')))⟩
      have g2 : classDeg T.toGraph (T.singSet s') (T.singSet t) = some 1 := by
        simpa [hse] using T.classDeg_singSet_singSet ha2 hab s' t
      exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right g1 g2 (by decide)
  have h2_Us' : 2 ≤ (U ∪ T.singSet s').card :=
    (show 2 ≤ (T.pSet 3).card by rw [T.card_pSet (by omega)]).trans
      (card_le_card (hP3_sub_U.trans subset_union_left))
  exact not_three_unbalanced hT.isLR (by dsimp [j₀]; omega) hj3_lt
    hUs'_j3 (ht_j3 t₁ hf1.1 hf1.2) (ht_j3 t₂ hf2.1 hf2.2)
    (fun e ↦ by have hc := congrArg Finset.card e; rw [T.card_singSet] at hc; omega)
    (fun e ↦ by have hc := congrArg Finset.card e; rw [T.card_singSet] at hc; omega)
    (fun e ↦ ht12 (T.singSet_inj e))
    hu_self (hu_t t₁ hf1.1 hf1.2) (hu_t t₂ hf2.1 hf2.2)

include hmax in
/-- **Lemma 5.14** (`main.tex:1408-1480`), `d = ℓ + 2` branch: forces `E.lp = 0, E.t = 0` and
classifies `T.toGraph` into `sporadicDeg34 8` (`nS = 0`) or `sporadicDeg34 9` (`nS = 1`). -/
theorem StandardEndData.lem_l12_triple_Pa1_d2 (hd2 : E.d = T.ell + 2) (hb2 : T.b = T.a + 2)
    (hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell - 1) (E.chainClass 0) (T.pSet (T.a + 1))) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, hj0_ge1, hj0_lt, hchain0, hsp_j0_succ, _, hπ_j0⟩ :=
    E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let j₀ := E.q - T.ell - 1
  let U := E.chainClass 0 ∪ T.pSet (T.a + 1)
  have hp1 : E.d - 1 - T.ell = 1 := by omega
  have hch0_eq : E.chainClass 0 = T.pSet 1 ∪ T.c4 0 := by simpa [hp1] using hchain0
  have hdisj_1_c4 : Disjoint (T.pSet 1) (T.c4 0) :=
    disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
  have hdisj_ch0_a1 : Disjoint (E.chainClass 0) (T.pSet (T.a + 1)) :=
    disjoint_of_mem_colorPartition hsp_j0.mem_left hsp_j0.mem_right hsp_j0.2.1
  have hU_no_sing : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∉ U := fun s hm ↦ by
    simp only [U, hch0_eq, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr_14b, or_self] at hm
  have hP0_j0 : T.pSet 0 ∈ colorPartition T.toGraph j₀ := by
    rw [hπ_j0]; exact mem_union_left _ <| mem_union_right _ <|
      mem_image.2 ⟨0, mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩, rfl⟩
  have hU_ne_univ : U ≠ univ := fun e ↦ by
    obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
    have hm : x0 ∈ U := e ▸ mem_univ x0
    simp only [U, hch0_eq, LRTemplate.c4_eq_union, mem_union] at hm
    rcases hm with (h | h | h) | h
    · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 0 ≠ 1)) hx0 h
    · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 0 ≠ T.a)) hx0 h
    · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 0 ≠ T.b)) hx0 h
    · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 0 ≠ T.a + 1)) hx0 h
  obtain ⟨hj0_ge2, _, hsame_U⟩ : 2 ≤ j₀ ∧ U ≠ univ ∧
      ∀ x ∈ U, ∀ y ∈ U, T.toGraph.degree x = T.toGraph.degree y := by
    rcases isSplitPair_dichotomy hT.isLR hj0_ge1 (by omega) hsp_j0 with
      ⟨_, hu, _⟩ | ⟨h2, hne, hsame⟩
    · exact absurd hu hU_ne_univ
    · exact ⟨h2, hne, hsame⟩
  have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, _, hCr_j1, hπ_j1⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj1_lt (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0)
  rw [Nat.add_sub_cancel, show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] at hπ_j1
  have hCr_j1' : splitClass hT.isLR (j₀ - 1) hj1_lt = U := by convert hCr_j1 using 2; omega
  have hU_j1 : U ∈ colorPartition T.toGraph (j₀ - 1) := by rw [hπ_j1]; exact mem_insert_self _ _
  have hP0_j1 : T.pSet 0 ∈ colorPartition T.toGraph (j₀ - 1) := by
    rw [hπ_j1]
    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hP0_j0⟩⟩)
    · obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
      exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 0 ≠ T.a + 1)) hx0 (e ▸ hx0)
    · have hc := congrArg Finset.card e; have := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
      rw [T.card_pSet (by omega)] at hc; omega
  have gch0_P0 : classDeg T.toGraph (E.chainClass 0) (T.pSet 0) = some 1 := by
    rw [hch0_eq]
    exact classDeg_union_left
      (T.classDeg_pSet_consec ha2 hab (i := 1) (j := 0) (by omega) (by omega) (Or.inr rfl))
      (T.classDeg_P0_c4_zero ha2 hab hb).2
  have gPa1_P0 : classDeg T.toGraph (T.pSet (T.a + 1)) (T.pSet 0) = some 0 := by
    simpa [(hT.k22_zero_at_zero hmax (T.a + 1)).2] using
      T.classDeg_pSet_k22 ha2 hab (i := T.a + 1) (j := 0)
        (by omega) (by omega) (by omega) (by omega) (by omega)
  have hu_P0 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 1) hj1_lt) (T.pSet 0) := by
    rw [hCr_j1']
    exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gch0_P0 gPa1_P0
      (by decide)
  -- Rule out `0 < E.lp + E.t`: otherwise `E.chainClass 1` is also unbalanced with `ch0 > Pa1`!
  have hK0 : E.lp = 0 ∧ E.t = 0 := by
    by_contra hne
    have hK_pos : 0 < E.lp + E.t := by omega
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
    have hch1_j1 : E.chainClass 1 ∈ colorPartition T.toGraph (j₀ - 1) := by
      rw [hπ_j1]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_,
        hch_j0 1 hK_pos⟩⟩)
      · have hc := congrArg Finset.card e; have := E.card_chainClass_ge_three (m := 1) hK_pos
        rw [T.card_pSet (by omega)] at hc; omega
      · have := E.chainClass_inj hK_pos (Nat.zero_le _) e; omega
    have gPa1_ch1 : classDeg T.toGraph (T.pSet (T.a + 1)) (E.chainClass 1) = some 0 := by
      by_cases h1lp : 1 ≤ E.lp
      · exact (E.chainClass_other_zero hmax (j := j₀) (by dsimp [j₀]; omega) hch_j0 le_rfl h1lp
          hsp_j0.mem_right
          (fun e ↦ by
            have hc := congrArg Finset.card e
            have h3 : 3 ≤ (E.chainClass (1 - 1)).card :=
              E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
            rw [T.card_pSet (by omega)] at hc; omega)
          (fun e ↦ by
            have hc := congrArg Finset.card e; have := E.card_chainClass_ge_three (m := 1) hK_pos
            rw [T.card_pSet (by omega)] at hc; omega)
          (fun hlt e ↦ by
            have hc := congrArg Finset.card e
            have h3 : 3 ≤ (E.chainClass (1 + 1)).card := E.card_chainClass_ge_three (m := 2) hlt
            rw [T.card_pSet (by omega)] at hc; omega)).2
      · have hlp0 : E.lp = 0 := by omega
        have ht1 : E.t = 1 := by have := E.ht; omega
        simpa [hlp0] using (E.chainClass_end_non_singleton_zero hmax (j := j₀)
          (by dsimp [j₀]; omega) ht1
          hch_j0 hsp_j0.mem_right (fun y hy ↦ by
            have hPa1_q1 : T.pSet (T.a + 1) ∈ colorPartition T.toGraph (E.q - 1) := by
              rw [E.partition_q_pred]
              exact mem_union_left _ <| mem_union_right _ <| mem_image.2 ⟨T.a + 1,
                mem_filter.2 ⟨mem_range.2 (by omega), Or.inr (by omega)⟩, rfl⟩
            rw [eq_colorClass_of_mem hPa1_q1 hy, T.card_pSet (by omega)])
          (fun e ↦ by
            have hc := congrArg Finset.card e
            have := E.card_chainClass_ge_three (m := E.lp) (by omega)
            rw [T.card_pSet (by omega)] at hc; omega)
          (fun e ↦ by
            have hc := congrArg Finset.card e
            have := E.card_chainClass_ge_three (m := E.lp + 1) (by omega)
            rw [T.card_pSet (by omega)] at hc; omega)).2
    have hstep_pos : 1 ≤ E.chainStepDeg 0 := E.chainStepDeg_pos 0
    have hu_ch1 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 1) hj1_lt)
        (E.chainClass 1) := by
      rw [hCr_j1']
      exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
        (E.chainClass_consec hmax (m := 0) hK_pos).1 gPa1_ch1 (by omega)
    have hne_P0_ch1 : T.pSet 0 ≠ E.chainClass 1 := fun e ↦ by
      have hc := congrArg Finset.card e; have := E.card_chainClass_ge_three (m := 1) hK_pos
      rw [T.card_pSet (by omega)] at hc; omega
    obtain ⟨hsp_j1, _, _⟩ := isSplitPair_of_two_unbalanced hT.isLR (by dsimp [j₀]; omega) hj1_lt
      hP0_j1 hch1_j1 hne_P0_ch1 hu_P0 hu_ch1
    have heq := (equal_opposite_deg_diff hT.isLR (by dsimp [j₀]; omega) hj1_lt hsp_j1
      (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0)
      gch0_P0 (E.chainClass_consec hmax (m := 0) hK_pos).1 gPa1_P0 gPa1_ch1).1
    omega
  -- Now `E.lp = 0, E.t = 0`: `T.ell = 0, T.a = 2, T.b = 4, T.nP = 5`!
  obtain ⟨hlp0, ht0⟩ := hK0
  have hell0 : T.ell = 0 := by omega
  have ha_2 : T.a = 2 := by omega
  have hb_4 : T.b = 4 := by omega
  have hnP5 : T.nP = 5 := by omega
  have hsq_none : E.singQ = none := E.hsingQ.1 ht0
  have hk24_f : T.k22 2 4 = false := ha_2 ▸ (hT.k22_zero_at_a hmax 4).1
  have hch0_eq' : E.chainClass 0 = T.pSet 1 ∪ (T.pSet 2 ∪ T.pSet 4) := by
    simpa [LRTemplate.c4_eq_union, ha_2, hb_4] using hch0_eq
  -- Compute `degInto (E.chainClass 0)` on `P_1`, `P_2`, `P_4`, and prove `T.k22 1 3 = false`:
  have gP1_ch0 : classDeg T.toGraph (T.pSet 1) (E.chainClass 0) =
      some (1 + (T.intr 1).toNat + 2 * (T.k22 1 4).toNat) := by
    rw [hch0_eq']
    have g := classDeg_union_right (disjoint_union_right.2
        ⟨T.pSet_disjoint (by decide : 1 ≠ 2), T.pSet_disjoint (by decide : 1 ≠ 4)⟩)
      (T.classDeg_pSet_self ha2 hab (i := 1) (by omega))
      (classDeg_union_right (T.pSet_disjoint (by decide : 2 ≠ 4))
        (T.classDeg_pSet_consec ha2 hab (i := 1) (j := 2) (by omega) (by omega) (Or.inl rfl))
        (T.classDeg_pSet_k22 ha2 hab (i := 1) (j := 4)
          (by omega) (by omega) (by decide) (by omega) (by omega)))
    convert g using 2; omega
  have gP2_ch0 : classDeg T.toGraph (T.pSet 2) (E.chainClass 0) = some (1 + (T.intr 2).toNat) := by
    rw [hch0_eq']
    have g := classDeg_union_right (disjoint_union_right.2
        ⟨T.pSet_disjoint (by decide : 1 ≠ 2), T.pSet_disjoint (by decide : 1 ≠ 4)⟩)
      (T.classDeg_pSet_consec ha2 hab (i := 2) (j := 1) (by omega) (by omega) (Or.inr rfl))
      (classDeg_union_right (T.pSet_disjoint (by decide : 2 ≠ 4))
        (T.classDeg_pSet_self ha2 hab (i := 2) (by omega))
        (T.classDeg_pSet_k22 ha2 hab (i := 2) (j := 4)
          (by omega) (by omega) (by decide) (by omega) (by omega)))
    rw [hk24_f] at g
    simp only [Bool.toNat_false, mul_zero, add_zero] at g
    exact g
  have gP4_ch0 : classDeg T.toGraph (T.pSet 4) (E.chainClass 0) =
      some ((T.intr 4).toNat + 2 * (T.k22 1 4).toNat) := by
    rw [hch0_eq']
    have g := classDeg_union_right (disjoint_union_right.2
        ⟨T.pSet_disjoint (by decide : 1 ≠ 2), T.pSet_disjoint (by decide : 1 ≠ 4)⟩)
      (T.classDeg_pSet_k22 ha2 hab (i := 4) (j := 1)
        (by omega) (by omega) (by decide) (by omega) (by omega))
      (classDeg_union_right (T.pSet_disjoint (by decide : 2 ≠ 4))
        (T.classDeg_pSet_k22 ha2 hab (i := 4) (j := 2)
          (by omega) (by omega) (by decide) (by omega) (by omega))
        (T.classDeg_pSet_self ha2 hab (i := 4) (by omega)))
    rw [T.k22_symm 4 1, T.k22_symm 4 2, hk24_f] at g
    simp only [Bool.toNat_false, mul_zero, zero_add] at g
    convert g using 2; omega
  have hc4_bal_ch0 : IsBalancedWrt T.toGraph (T.c4 0) (E.chainClass 0) :=
    isBalancedWrt_of_mem_succ (by
      have h := hsp_j0_succ.mem_right
      rwa [show E.q - T.ell = j₀ + 1 by dsimp [j₀]; omega] at h) hsp_j0.mem_left
  have hP24_eq : 1 + (T.intr 2).toNat = (T.intr 4).toNat + 2 * (T.k22 1 4).toNat := by
    have he := eq_of_isBalancedWrt_of_subsets hc4_bal_ch0
      (show T.pSet 2 ⊆ T.c4 0 by
        simp only [LRTemplate.c4_eq_union]; rw [ha_2]; exact subset_union_left)
      (show T.pSet 4 ⊆ T.c4 0 by
        simp only [LRTemplate.c4_eq_union]; rw [hb_4]; exact subset_union_right)
      gP2_ch0 gP4_ch0
    exact he
  have gc4_ch0 : classDeg T.toGraph (T.c4 0) (E.chainClass 0) = some (1 + (T.intr 2).toNat) := by
    simp only [LRTemplate.c4_eq_union]; rw [ha_2, hb_4]
    exact classDeg_union_left gP2_ch0 (hP24_eq ▸ gP4_ch0)
  have gP1_P3 : classDeg T.toGraph (T.pSet 1) (T.pSet 3) = some (2 * (T.k22 1 3).toNat) :=
    T.classDeg_pSet_k22 ha2 hab (i := 1) (j := 3) (by omega) (by omega) (by decide) (by omega)
      (by omega)
  have gc4_P3 : classDeg T.toGraph (T.c4 0) (T.pSet 3) = some 1 := by
    simp only [LRTemplate.c4_eq_union]; rw [ha_2, hb_4]
    exact classDeg_union_left
      (T.classDeg_pSet_consec ha2 hab (i := 2) (j := 3) (by omega) (by omega) (Or.inl rfl))
      (T.classDeg_pSet_consec ha2 hab (i := 4) (j := 3) (by omega) (by omega) (Or.inr rfl))
  have heq_j0 := (equal_opposite_deg_diff hT.isLR hj0_ge1 (by omega) hsp_j0
    (by simpa [hp1, show E.q - T.ell = j₀ + 1 by dsimp [j₀]; omega] using hsp_j0_succ)
    gP1_ch0 (by simpa [ha_2] using gP1_P3) gc4_ch0 (by simpa [ha_2] using gc4_P3)).1
  have hk13_f : T.k22 1 3 = false := by
    cases b : T.k22 1 3
    · rfl
    · exfalso
      obtain ⟨hi1, _, _, _, hdeg1⟩ := hT.interior_of_k22_eq_true hmax (by omega) (by omega) b
      have hk14 : T.k22 1 4 = false := by
        cases b4 : T.k22 1 4
        · rfl
        · exfalso
          have hle := hT.k22Count_le_one hmax 1
          have hsub : ({3, 4} : Finset ℕ) ⊆ (range T.nP).filter (fun m ↦ T.k22 1 m) := by
            intro m hm; rcases mem_insert.1 hm with rfl | hm'
            · exact mem_filter.2 ⟨mem_range.2 (by omega), b⟩
            · rw [mem_singleton.1 hm']; exact mem_filter.2 ⟨mem_range.2 (by omega), b4⟩
          have := card_le_card hsub; rw [card_pair (by decide)] at this
          simp only [LRTemplate.k22Count_eq_card] at hle; omega
      rw [b, hi1, hk14] at heq_j0; rw [hk14] at hP24_eq
      cases b2 : T.intr 2 <;> cases b4 : T.intr 4 <;> simp [b2, b4] at heq_j0 hP24_eq
  rw [hk13_f] at heq_j0; simp only [Bool.toNat_false, mul_zero] at heq_j0
  -- Find partner `B' ∈ colorPartition (j₀ - 1)` of `P_0` at `j₀ - 1`:
  obtain ⟨_, _, A₁, B₁, hsp_j1_raw, hA1m, hB1m, hdisj_A1B1, _, _, _⟩ :=
    splitClass_spec hT.isLR (i := j₀ - 2) (by dsimp [j₀]; omega)
  rw [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] at hsp_j1_raw hA1m hB1m
  have hunb_j1 := ((lem_work_backwards hT.isLR hT.hcard_gt1 hj1_lt).2 (by dsimp [j₀]; omega)
    hsp_j1_raw).1
  have hP0_in : T.pSet 0 = A₁ ∨ T.pSet 0 = B₁ := (hunb_j1 _ hP0_j1).1 hu_P0
  obtain ⟨B', hB'm, hsp_j1, hne_P0_B'⟩ :
      ∃ B', B' ∈ colorPartition T.toGraph (j₀ - 1) ∧
        IsSplitPair T.toGraph (j₀ - 1) (T.pSet 0) B' ∧ T.pSet 0 ≠ B' := by
    rcases hP0_in with rfl | rfl
    · exact ⟨B₁, hB1m, hsp_j1_raw, fun e ↦ Finset.disjoint_left.1 hdisj_A1B1
        (nonempty_of_mem_colorPartition hA1m).choose_spec
        (e ▸ (nonempty_of_mem_colorPartition hA1m).choose_spec)⟩
    · exact ⟨A₁, hA1m, hsp_j1_raw.symm, fun e ↦ Finset.disjoint_left.1 hdisj_A1B1
        (nonempty_of_mem_colorPartition hA1m).choose_spec
        (e.symm ▸ (nonempty_of_mem_colorPartition hA1m).choose_spec)⟩
  obtain ⟨_, dch0_B', fch0_B'⟩ := isBalancedWrt_iff.1 (isBalancedWrt_of_mem_succ
    (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0.mem_left) hB'm)
  obtain ⟨_, dP3_B', fP3_B'⟩ := isBalancedWrt_iff.1 (isBalancedWrt_of_mem_succ
    (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0.mem_right) hB'm)
  have gch0_B' : classDeg T.toGraph (E.chainClass 0) B' = some dch0_B' :=
    classDeg_eq_some_iff.2 ⟨E.chainClass_nonempty (Nat.zero_le _), fch0_B'⟩
  have gPa1_B' : classDeg T.toGraph (T.pSet (T.a + 1)) B' = some dP3_B' :=
    classDeg_eq_some_iff.2 ⟨T.pSet_nonempty (by omega), fP3_B'⟩
  have hdiff_B' : dP3_B' = dch0_B' + 1 := by
    have heq := (equal_opposite_deg_diff hT.isLR (by dsimp [j₀]; omega) hj1_lt hsp_j1
      (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0)
      gch0_P0 gch0_B' gPa1_P0 gPa1_B').1
    omega
  -- Exact internal/k22 flags on `U`:
  have hch0_U_deg : classDeg T.toGraph (E.chainClass 0) U =
      some (2 + (T.intr 2).toNat) := by
    rw [hch0_eq]
    refine classDeg_union_left ?_ ?_
    · have g := classDeg_union_right hdisj_ch0_a1 gP1_ch0 (by simpa [ha_2, hk13_f] using gP1_P3)
      convert g using 2; omega
    · have g := classDeg_union_right hdisj_ch0_a1 gc4_ch0 (by simpa [ha_2] using gc4_P3)
      convert g using 2; omega
  have gP3_U : classDeg T.toGraph (T.pSet (T.a + 1)) U = some (2 + (T.intr 3).toNat) := by
    have g1 : classDeg T.toGraph (T.pSet 3) (E.chainClass 0) = some 2 := by
      rw [hch0_eq']
      have g := classDeg_union_right (disjoint_union_right.2
          ⟨T.pSet_disjoint (by decide : 1 ≠ 2), T.pSet_disjoint (by decide : 1 ≠ 4)⟩)
        (T.classDeg_pSet_k22 ha2 hab (i := 3) (j := 1)
          (by omega) (by omega) (by decide) (by omega) (by omega))
        (classDeg_union_right (T.pSet_disjoint (by decide : 2 ≠ 4))
          (T.classDeg_pSet_consec ha2 hab (i := 3) (j := 2) (by omega) (by omega) (Or.inr rfl))
          (T.classDeg_pSet_consec ha2 hab (i := 3) (j := 4) (by omega) (by omega) (Or.inl rfl)))
      rw [T.k22_symm 3 1, hk13_f] at g; exact g
    have g := classDeg_union_right hdisj_ch0_a1 (by simpa [ha_2] using g1)
      (T.classDeg_pSet_self ha2 hab (i := T.a + 1) (by omega))
    rw [show (T.intr (T.a + 1)).toNat = (T.intr 3).toNat by rw [ha_2]] at g
    exact g
  -- Also `k22 1 4 = false → intr 1 = true ∧ intr 2 = false ∧ intr 4 = true`;
  -- `k22 1 4 = true → intr 1 = false ∧ intr 2 = true ∧ intr 4 = false`!
  have hflags : (T.k22 1 4 = false ∧ T.intr 1 = true ∧ T.intr 2 = false ∧ T.intr 4 = true) ∨
      (T.k22 1 4 = true ∧ T.intr 1 = false ∧ T.intr 2 = true ∧ T.intr 4 = false) := by
    cases hk : T.k22 1 4
    · rw [hk] at heq_j0 hP24_eq
      cases b1 : T.intr 1 <;> cases b2 : T.intr 2 <;> cases b4 : T.intr 4 <;>
        simp [b1, b2, b4] at heq_j0 hP24_eq ⊢
    · obtain ⟨hi1, _⟩ := hT.interior_of_k22_eq_true hmax (by omega) (by omega) hk
      rw [hk, hi1] at heq_j0; rw [hk] at hP24_eq
      right; refine ⟨rfl, hi1, ?_, ?_⟩ <;>
        (cases b2 : T.intr 2 <;> cases b4 : T.intr 4 <;> simp [b2, b4] at heq_j0 hP24_eq ⊢)
  -- Classify `B' ∈ colorPartition (j₀ - 1) = {U, P_0} ∪ E.singAtQ`:
  have hB'm' := hB'm; rw [hπ_j1] at hB'm'
  rcases mem_insert.1 hB'm' with rfl | hBe1
  · -- **`B' = U`**: forces `k22 1 4 = false`, `intr 3 = true`, `nS = 0`, `intr 0 = true`
    -- (gives `sporadicDeg34 8`)!
    have hdU_ch0 : dch0_B' = 2 + (T.intr 2).toNat :=
      Option.some.inj (gch0_B'.symm.trans hch0_U_deg)
    have hdU_P3 : dP3_B' = 2 + (T.intr 3).toNat :=
      Option.some.inj (gPa1_B'.symm.trans gP3_U)
    have hi2_f : T.intr 2 = false := by
      cases b2 : T.intr 2
      · rfl
      · exfalso
        cases b3 : T.intr 3 <;>
          simp only [b2, b3, Bool.toNat_true, Bool.toNat_false] at hdU_ch0 hdU_P3 <;> omega
    have hi3_t : T.intr 3 = true := by
      cases b3 : T.intr 3
      · exfalso
        simp only [hi2_f, b3, Bool.toNat_false] at hdU_ch0 hdU_P3; omega
      · rfl
    obtain ⟨hk14_f, hi1_t, _, hi4_t⟩ : T.k22 1 4 = false ∧ T.intr 1 = true ∧
        T.intr 2 = false ∧ T.intr 4 = true := by
      rcases hflags with h | h
      · exact h
      · rw [hi2_f] at h; cases h.2.2.1
    have hdisj_UP0 : Disjoint U (T.pSet 0) :=
      disjoint_of_mem_colorPartition hU_j1 hP0_j1 hne_P0_B'.symm
    have hU_cl_P0 : ∀ x ∈ U, degInto T.toGraph (U ∪ T.pSet 0) x = 3 := fun x hx ↦ by
      rw [degInto_union hdisj_UP0]
      rcases mem_union.1 hx with h0 | ha1
      · rw [(classDeg_eq_some_iff.1 hch0_U_deg).2 x h0, hi2_f,
          (classDeg_eq_some_iff.1 gch0_P0).2 x h0]; rfl
      · rw [(classDeg_eq_some_iff.1 gP3_U).2 x ha1, hi3_t,
          (classDeg_eq_some_iff.1 gPa1_P0).2 x ha1]; rfl
    have hU_deg3 : ∀ x ∈ U, T.toGraph.degree x = 3 := by
      -- Every `s : Fin T.nS` has `sp s` equal on `U`, hence `0` (else `deg(s) ≥ 6`)!
      have hsp_zero_U : ∀ s : Fin T.nS, T.sp s 3 = false := fun s ↦ by
        have hs_j1 : T.singSet s ∈ colorPartition T.toGraph (j₀ - 1) := by
          have hs_j0 : T.singSet s ∈ colorPartition T.toGraph j₀ := by
            rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
              mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, by rw [hsq_none]; simp⟩, rfl⟩
          rw [hπ_j1]
          exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr_14b T s _
              (by rw [← e]; exact mem_singleton_self _),
            mem_erase.2 ⟨fun e ↦ by
              have hc := congrArg Finset.card e
              have := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
              rw [T.card_singSet] at hc; omega, hs_j0⟩⟩)
        have hbal : IsBalancedWrt T.toGraph U (T.singSet s) := by
          by_contra hnb
          have hu := (isBalancedWrt_or_isUnbalancedWrt
            ⟨(T.pSet_nonempty (m := T.a + 1) (by omega)).choose,
             mem_union_right _ (T.pSet_nonempty (m := T.a + 1) (by omega)).choose_spec⟩
            _).resolve_left hnb
          have hiff := ((lem_work_backwards hT.isLR hT.hcard_gt1 hj1_lt).2
            (by dsimp [j₀]; omega) hsp_j1).1 (T.singSet s) hs_j1
          rw [hCr_j1'] at hiff
          rcases hiff.1 hu with e | e
          · exact not_mem_pSet_inr_14b T s 0 (by rw [← e]; exact mem_singleton_self _)
          · exact hU_no_sing s (by dsimp only [U]; rw [← e]; exact mem_singleton_self _)
        obtain ⟨_, d, fd⟩ := isBalancedWrt_iff.1 hbal
        obtain ⟨x1, hx1⟩ := T.pSet_nonempty (m := 1) (by omega)
        obtain ⟨x2, hx2⟩ := T.pSet_nonempty (m := 2) (by omega)
        obtain ⟨x4, hx4⟩ := T.pSet_nonempty (m := 4) (by omega)
        obtain ⟨x3, hx3⟩ := T.pSet_nonempty (m := 3) (by omega)
        have e1 := (fd x1 (mem_union_left _ (hch0_eq' ▸ mem_union_left _ hx1))).symm.trans
          ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
            1) (by omega) s).1).2 x1 hx1)
        have e2 := (fd x2 (mem_union_left _ (hch0_eq' ▸ mem_union_right _
            (mem_union_left _ hx2)))).symm.trans
          ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
            2) (by omega) s).1).2 x2 hx2)
        have e4 := (fd x4 (mem_union_left _ (hch0_eq' ▸ mem_union_right _
            (mem_union_right _ hx4)))).symm.trans
          ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
            4) (by omega) s).1).2 x4 hx4)
        have e3 := (fd x3 (mem_union_right _ ((show T.a + 1 = 3 by omega).symm ▸ hx3))).symm.trans
          ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
            3) (by omega) s).1).2 x3 hx3)
        cases b3 : T.sp s 3
        · rfl
        · exfalso
          have hd1 : d = 1 := by simp only [b3, Bool.toNat_true] at e3; omega
          have h1t : T.sp s 1 = true := by cases b : T.sp s 1 <;> simp [b, hd1] at e1 ⊢
          have h2t : T.sp s 2 = true := by cases b : T.sp s 2 <;> simp [b, hd1] at e2 ⊢
          have h4t : T.sp s 4 = true := by cases b : T.sp s 4 <;> simp [b, hd1] at e4 ⊢
          have hsub : ({1, 2, 4} : Finset ℕ) ⊆ (range T.nP).filter (fun i ↦ T.sp s i) := by
            intro i hi; simp only [mem_insert, mem_singleton] at hi
            rcases hi with rfl | rfl | rfl <;>
              exact mem_filter.2 ⟨mem_range.2 (by omega), by assumption⟩
          have hle := card_le_card hsub
          rw [card_insert_of_notMem (by decide), card_pair (by decide)] at hle
          have hd_s := T.degree_sing_eq ha2 hab s; have := hmax (.inr s)
          simp only [LRTemplate.singPairCount_eq_card] at hd_s; omega
      have hspc3 : T.spCount 3 = 0 := (T.spCount_eq_zero_iff 3).2 hsp_zero_U
      have hkc3 : T.k22Count 3 = 0 := (T.k22Count_eq_zero_iff 3).2 fun j ↦ by
        by_cases hj : j < 5
        · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
            rfl | rfl | rfl | rfl | rfl
          · exact (hT.k22_zero_at_zero hmax 3).2
          · exact (T.k22_symm 3 1).trans hk13_f
          · exact T.k22_clean 3 2 (Or.inl ⟨by decide, by decide⟩)
          · exact T.k22_clean 3 3 (Or.inl ⟨by decide, by decide⟩)
          · exact T.k22_clean 3 4 (Or.inl ⟨by decide, by decide⟩)
        · simp [LRTemplate.k22_eq_dite, show ¬ (j < T.nP) by omega]
      obtain ⟨x3, hx3⟩ := T.pSet_nonempty (m := 3) (by omega)
      have hd3 : T.toGraph.degree x3 = 3 := by
        rw [T.degree_of_mem_pSet ha2 hab hb (by omega) hx3]
        simp only [LRTemplate.pairDegVal_eq_sum]
        simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 3 + 1 < T.nP by omega, ↓reduceIte,
          show (3 : ℕ) ≠ T.a by omega, show (3 : ℕ) ≠ T.b by omega, or_self,
          hi3_t, Bool.toNat_true, hkc3, hspc3]
      exact fun x hx ↦ (hsame_U x hx x3 (mem_union_right _
        ((show T.a + 1 = 3 by omega).symm ▸ hx3))).trans hd3
    rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega)
        (by dsimp [j₀]; omega : j₀ - 1 < Fintype.card (LRVertex T)) hsp_j1 with
      ⟨_, huniv, hdiff⟩ | ⟨_, _, hsame_P0U⟩
    · have hnS0 : T.nS = 0 := by
        by_contra hne0
        let s0 : Fin T.nS := ⟨0, by omega⟩
        have hm : (.inr s0 : LRVertex T) ∈ T.pSet 0 ∪ U := huniv ▸ mem_univ _
        rcases mem_union.1 hm with hp | hU'
        · exact not_mem_pSet_inr_14b T s0 0 hp
        · exact hU_no_sing s0 hU'
      have hi0_t : T.intr 0 = true := by
        obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
        obtain ⟨x3, hx3⟩ := T.pSet_nonempty (m := 3) (by omega)
        have hne := hdiff x0 hx0 x3 (mem_union_right _
          ((show T.a + 1 = 3 by omega).symm ▸ hx3))
        rw [hU_deg3 x3 (mem_union_right _ ((show T.a + 1 = 3 by omega).symm ▸ hx3)),
          T.degree_of_mem_pSet ha2 hab hb (by omega) hx0] at hne
        simp only [LRTemplate.pairDegVal_eq_sum] at hne
        simp only [Nat.lt_irrefl, show 0 + 1 < T.nP by omega, ↓reduceIte,
          (T.k22Count_eq_zero_iff 0).2 (fun j ↦ (hT.k22_zero_at_zero hmax j).1),
          (T.spCount_eq_zero_iff 0).2 (fun s ↦ by exfalso; have := s.2; omega)] at hne
        cases b : T.intr 0 <;> simp [b] at hne ⊢
      have hkc_all5 : ∀ i < 5, ∀ j < 5, T.k22 i j = false := fun i hi j hj ↦ by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
          rfl | rfl | rfl | rfl | rfl
        · exact (hT.k22_zero_at_zero hmax j).1
        · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
            rfl | rfl | rfl | rfl | rfl
          · exact (hT.k22_zero_at_zero hmax 1).2
          · exact T.k22_clean 1 1 (Or.inl ⟨by decide, by decide⟩)
          · exact T.k22_clean 1 2 (Or.inl ⟨by decide, by decide⟩)
          · exact hk13_f
          · exact hk14_f
        · exact ha_2 ▸ (hT.k22_zero_at_a hmax j).1
        · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
            rfl | rfl | rfl | rfl | rfl
          · exact (hT.k22_zero_at_zero hmax 3).2
          · exact (T.k22_symm 3 1).trans hk13_f
          · exact T.k22_clean 3 2 (Or.inl ⟨by decide, by decide⟩)
          · exact T.k22_clean 3 3 (Or.inl ⟨by decide, by decide⟩)
          · exact T.k22_clean 3 4 (Or.inl ⟨by decide, by decide⟩)
        · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
            rfl | rfl | rfl | rfl | rfl
          · exact (hT.k22_zero_at_zero hmax 4).2
          · exact (T.k22_symm 4 1).trans hk14_f
          · exact (T.k22_symm 4 2).trans hk24_f
          · exact T.k22_clean 4 3 (Or.inl ⟨by decide, by decide⟩)
          · exact T.k22_clean 4 4 (Or.inl ⟨by decide, by decide⟩)
      refine IsClassifiedMax4.of_sporadic34 8 (by decide) ?_
      simp only [sporadicDeg34_eq_cases]
      exact T.iso_mkLRTemplate hnP5 ha_2 hb_4 (finCongr hnS0)
        (fun i hi ↦ by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
            rfl | rfl | rfl | rfl | rfl
          · simp [hi0_t]
          · simp [hi1_t]
          · simp [hi2_f]
          · simp [hi3_t]
          · simp [hi4_t])
        (fun i hi j hj _ ↦ by simpa using hkc_all5 i hi j hj)
        (fun s ↦ by exfalso; have := s.2; omega)
        (fun s ↦ by exfalso; have := s.2; omega)
    · -- `T.pSet 0 ∪ U ≠ univ` → `deg(P_0) = 3` and `P_0 ∪ U` is 3-regular closed, contradiction!
      exfalso
      have hP0_deg3 : ∀ x ∈ T.pSet 0, T.toGraph.degree x = 3 := fun x hx ↦ by
        obtain ⟨x3, hx3⟩ := T.pSet_nonempty (m := 3) (by omega)
        exact (hsame_P0U x (mem_union_left _ hx) x3 (mem_union_right _
          (mem_union_right _ ((show T.a + 1 = 3 by omega).symm ▸ hx3)))).trans
          (hU_deg3 x3 (mem_union_right _ ((show T.a + 1 = 3 by omega).symm ▸ hx3)))
      have hP0_cl : ∀ x ∈ T.pSet 0, degInto T.toGraph (T.pSet 0 ∪ U) x = 3 := fun x hx ↦ by
        have hge : 3 ≤ degInto T.toGraph (T.pSet 0 ∪ U) x := by
          have gch : classDeg T.toGraph (T.pSet 0) (E.chainClass 0) = some 3 := by
            rw [hch0_eq]
            exact classDeg_union_right hdisj_1_c4
              (T.classDeg_pSet_consec ha2 hab (i := 0) (j := 1) (by omega) (by omega) (Or.inl rfl))
              (T.classDeg_P0_c4_zero ha2 hab hb).1
          have h3 := (classDeg_eq_some_iff.1 gch).2 x hx
          exact h3.symm.trans_le (degInto_mono (G := T.toGraph)
            (subset_union_left.trans subset_union_right) x)
        have hle := (degInto_le_degree (G := T.toGraph) (T.pSet 0 ∪ U) x).trans (hP0_deg3 x hx).le
        omega
      exact not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
        ((T.pSet_nonempty (m := 0) (by omega)).mono subset_union_left)
        (S := T.pSet 0 ∪ U) (d := 3) fun v hv ↦ by
          rcases mem_union.1 hv with h0 | hU'
          · exact ⟨hP0_cl v h0, hP0_deg3 v h0⟩
          · exact ⟨by rw [union_comm]; exact hU_cl_P0 v hU', hU_deg3 v hU'⟩
  · -- **`B' ≠ U`**: must be `{s} ∈ E.singAtQ`!
    have hB0 := (mem_erase.1 (mem_erase.1 hBe1).2).2
    rw [hπ_j0] at hB0
    simp only [show E.lp =
      0 by omega, Iic_zero, image_singleton, StandardEndData.mt_eq_cases, hsq_none,
      union_empty, mem_union] at hB0
    rcases hB0 with ((hSing | hCh0) | hP)
    · obtain ⟨s, _, rfl⟩ := mem_image.1 hSing
      have hsp_s_3 : T.sp s 3 = true := by
        obtain ⟨x3, hx3⟩ := T.pSet_nonempty (m := 3) (by omega)
        have e3 := (fP3_B' x3 ((show T.a + 1 = 3 by omega).symm ▸ hx3)).symm.trans
          ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 3) (by omega) s).1).2
            x3 hx3)
        cases b : T.sp s 3
        · exfalso; simp only [b, Bool.toNat_false] at e3; omega
        · rfl
      have hsp_s_ch0 : T.sp s 1 = false ∧ T.sp s 2 = false ∧ T.sp s 4 = false := by
        have hd0 : dch0_B' = 0 := by
          obtain ⟨x3, hx3⟩ := T.pSet_nonempty (m := 3) (by omega)
          have e3 := (fP3_B' x3 ((show T.a + 1 = 3 by omega).symm ▸ hx3)).symm.trans
            ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 3) (by omega) s).1).2
              x3 hx3)
          rw [hsp_s_3] at e3; simp only [Bool.toNat_true] at e3; omega
        obtain ⟨x1, hx1⟩ := T.pSet_nonempty (m := 1) (by omega)
        obtain ⟨x2, hx2⟩ := T.pSet_nonempty (m := 2) (by omega)
        obtain ⟨x4, hx4⟩ := T.pSet_nonempty (m := 4) (by omega)
        have e1 := (fch0_B' x1 (hch0_eq' ▸ mem_union_left _ hx1)).symm.trans
          ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
            1) (by omega) s).1).2 x1 hx1)
        have e2 := (fch0_B' x2 (hch0_eq' ▸ mem_union_right _ (mem_union_left _ hx2))).symm.trans
          ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
            2) (by omega) s).1).2 x2 hx2)
        have e4 := (fch0_B' x4 (hch0_eq' ▸ mem_union_right _ (mem_union_right _ hx4))).symm.trans
          ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
            4) (by omega) s).1).2 x4 hx4)
        exact ⟨by cases b : T.sp s 1 <;> simp [b, hd0] at e1 ⊢,
          by cases b : T.sp s 2 <;> simp [b, hd0] at e2 ⊢,
          by cases b : T.sp s 4 <;> simp [b, hd0] at e4 ⊢⟩
      -- `U` is balanced wrt `U` at `j₀ - 1`, so `T.intr 3 = T.intr 2`!
      have hi3_eq : T.intr 3 = T.intr 2 := by
        have hbal : IsBalancedWrt T.toGraph U U := by
          by_contra hnb
          have hu := (isBalancedWrt_or_isUnbalancedWrt
            ⟨(T.pSet_nonempty (m := T.a + 1) (by omega)).choose,
             mem_union_right _ (T.pSet_nonempty (m := T.a + 1) (by omega)).choose_spec⟩
            U).resolve_left hnb
          have hiff := ((lem_work_backwards hT.isLR hT.hcard_gt1 hj1_lt).2
            (by dsimp [j₀]; omega) hsp_j1).1 U hU_j1
          rw [hCr_j1'] at hiff
          rcases hiff.1 hu with e | e
          · obtain ⟨x3, hx3⟩ := T.pSet_nonempty (m := 3) (by omega)
            have hx3' : x3 ∈ U := mem_union_right _ (by rw [ha_2]; exact hx3)
            exact Finset.disjoint_left.1 (T.pSet_disjoint (by decide : 0 ≠ 3)) (e ▸ hx3') hx3
          · exact hU_no_sing s (by rw [e]; exact mem_singleton_self _)
        have he := eq_of_isBalancedWrt_of_subsets hbal subset_union_left subset_union_right
          hch0_U_deg gP3_U
        cases b2 : T.intr 2 <;> cases b3 : T.intr 3 <;> simp [b2, b3] at he ⊢
      -- Every other singleton `s' ≠ s` has `sp s' = false` on `U`!
      have hsp_other_U : ∀ s' : Fin T.nS, s' ≠ s →
          T.sp s' 1 = false ∧ T.sp s' 2 = false ∧ T.sp s' 3 = false ∧ T.sp s' 4 = false :=
        fun s' hne ↦ by
          have hs'_j1 : T.singSet s' ∈ colorPartition T.toGraph (j₀ - 1) := by
            have hs'_j0 : T.singSet s' ∈ colorPartition T.toGraph j₀ := by
              rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
                mem_image.2 ⟨s', mem_filter.2 ⟨mem_univ s', by rw [hsq_none]; simp⟩, rfl⟩
            rw [hπ_j1]
            exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr_14b T s' _
                (by rw [← e]; exact mem_singleton_self _),
              mem_erase.2 ⟨fun e ↦ by
                have hc := congrArg Finset.card e
                have := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
                rw [T.card_singSet] at hc; omega, hs'_j0⟩⟩)
          have hbal : IsBalancedWrt T.toGraph U (T.singSet s') := by
            by_contra hnb
            have hu := (isBalancedWrt_or_isUnbalancedWrt
              ⟨(T.pSet_nonempty (m := T.a + 1) (by omega)).choose,
               mem_union_right _ (T.pSet_nonempty (m := T.a + 1) (by omega)).choose_spec⟩
              _).resolve_left hnb
            have hiff := ((lem_work_backwards hT.isLR hT.hcard_gt1 hj1_lt).2
              (by dsimp [j₀]; omega) hsp_j1).1 (T.singSet s') hs'_j1
            rw [hCr_j1'] at hiff
            rcases hiff.1 hu with e | e
            · exact not_mem_pSet_inr_14b T s' 0 (by rw [← e]; exact mem_singleton_self _)
            · exact hne (T.singSet_inj e)
          obtain ⟨_, d, fd⟩ := isBalancedWrt_iff.1 hbal
          obtain ⟨x1, hx1⟩ := T.pSet_nonempty (m := 1) (by omega)
          obtain ⟨x2, hx2⟩ := T.pSet_nonempty (m := 2) (by omega)
          obtain ⟨x3, hx3⟩ := T.pSet_nonempty (m := 3) (by omega)
          obtain ⟨x4, hx4⟩ := T.pSet_nonempty (m := 4) (by omega)
          have e1 := (fd x1 (mem_union_left _ (hch0_eq' ▸ mem_union_left _ hx1))).symm.trans
            ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
              1) (by omega) s').1).2 x1 hx1)
          have e2 := (fd x2 (mem_union_left _ (hch0_eq' ▸ mem_union_right _
              (mem_union_left _ hx2)))).symm.trans
            ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
              2) (by omega) s').1).2 x2 hx2)
          have e3 := (fd x3 (mem_union_right _ ((show T.a + 1 = 3 by omega).symm ▸ hx3))).symm.trans
            ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
              3) (by omega) s').1).2 x3 hx3)
          have e4 := (fd x4 (mem_union_left _ (hch0_eq' ▸ mem_union_right _
              (mem_union_right _ hx4)))).symm.trans
            ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
              4) (by omega) s').1).2 x4 hx4)
          have hd0 : d = 0 := by
            by_contra hne0
            have hd1 : d = 1 := by
              cases b : T.sp s' 1 <;> simp only [b, Bool.toNat_false, Bool.toNat_true] at e1 <;>
                omega
            have h1t : T.sp s' 1 = true := by cases b : T.sp s' 1 <;> simp [b, hd1] at e1 ⊢
            have h2t : T.sp s' 2 = true := by cases b : T.sp s' 2 <;> simp [b, hd1] at e2 ⊢
            have h4t : T.sp s' 4 = true := by cases b : T.sp s' 4 <;> simp [b, hd1] at e4 ⊢
            have hsub : ({1, 2, 4} : Finset ℕ) ⊆ (range T.nP).filter (fun i ↦ T.sp s' i) := by
              intro i hi; simp only [mem_insert, mem_singleton] at hi
              rcases hi with rfl | rfl | rfl <;>
                exact mem_filter.2 ⟨mem_range.2 (by omega), by assumption⟩
            have hle := card_le_card hsub
            rw [card_insert_of_notMem (by decide), card_pair (by decide)] at hle
            have hd_s' := T.degree_sing_eq ha2 hab s'; have := hmax (.inr s')
            simp only [LRTemplate.singPairCount_eq_card] at hd_s'; omega
          exact ⟨by cases b : T.sp s' 1 <;> simp [b, hd0] at e1 ⊢,
            by cases b : T.sp s' 2 <;> simp [b, hd0] at e2 ⊢,
            by cases b : T.sp s' 3 <;> simp [b, hd0] at e3 ⊢,
            by cases b : T.sp s' 4 <;> simp [b, hd0] at e4 ⊢⟩
      have hdeg_U : ∀ x ∈ U, T.toGraph.degree x = 3 + (T.intr 2).toNat := by
        have hspc3 : T.spCount 3 = 1 := by
          have f : univ.filter (fun u : Fin T.nS ↦ T.sp u 3) = {s} :=
            eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp_s_3⟩, fun u hu ↦ by
              by_contra hne
              rw [mem_filter] at hu
              rw [(hsp_other_U u hne).2.2.1] at hu; simp at hu⟩
          simp only [LRTemplate.spCount_eq_card]; rw [f, card_singleton]
        have hkc3 : T.k22Count 3 = 0 := (T.k22Count_eq_zero_iff 3).2 fun j ↦ by
          by_cases hj : j < 5
          · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
              rfl | rfl | rfl | rfl | rfl
            · exact (hT.k22_zero_at_zero hmax 3).2
            · exact (T.k22_symm 3 1).trans hk13_f
            · exact T.k22_clean 3 2 (Or.inl ⟨by decide, by decide⟩)
            · exact T.k22_clean 3 3 (Or.inl ⟨by decide, by decide⟩)
            · exact T.k22_clean 3 4 (Or.inl ⟨by decide, by decide⟩)
          · simp [LRTemplate.k22_eq_dite, show ¬ (j < T.nP) by omega]
        obtain ⟨x3, hx3⟩ := T.pSet_nonempty (m := 3) (by omega)
        have hd3 : T.toGraph.degree x3 = 3 + (T.intr 2).toNat := by
          rw [T.degree_of_mem_pSet ha2 hab hb (by omega) hx3]
          simp only [LRTemplate.pairDegVal_eq_sum]
          simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 3 + 1 < T.nP by omega, ↓reduceIte,
            show (3 : ℕ) ≠ T.a by omega, show (3 : ℕ) ≠ T.b by omega, or_self,
            hi3_eq, hkc3, hspc3]; omega
        exact fun x hx ↦ (hsame_U x hx x3 (mem_union_right _
          ((show T.a + 1 = 3 by omega).symm ▸ hx3))).trans hd3
      -- Unroll to `j₀ - 2`: `M = P_0 ∪ {s}` is `splitClass (j₀ - 2)`!
      let M := T.pSet 0 ∪ T.singSet s
      have hM_ne_univ : M ≠ univ := fun e ↦ by
        obtain ⟨x3, hx3⟩ := T.pSet_nonempty (m := 3) (by omega)
        rcases mem_union.1 (e ▸ mem_univ x3) with hp | hs
        · exact Finset.disjoint_left.1 (T.pSet_disjoint (by decide : 3 ≠ 0)) hx3 hp
        · exact not_mem_pSet_inr_14b T s 3 (mem_singleton.1 hs ▸ hx3)
      obtain ⟨hj0_ge3, _, hsame_M⟩ : 3 ≤ j₀ ∧ M ≠ univ ∧
          ∀ x ∈ M, ∀ y ∈ M, T.toGraph.degree x = T.toGraph.degree y := by
        rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega)
            (by dsimp [j₀]; omega : j₀ - 1 < Fintype.card (LRVertex T)) hsp_j1 with
          ⟨_, hu, _⟩ | ⟨h2, hne, hsame⟩
        · exact absurd hu hM_ne_univ
        · exact ⟨by omega, hne, hsame⟩
      have hj2_lt : (j₀ - 2) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
      obtain ⟨_, _, _, hCr_j2, hπ_j2⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
        hj2_lt (by simpa [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] using hsp_j1)
      rw [Nat.add_sub_cancel, show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] at hπ_j2
      have hCr_j2' : splitClass hT.isLR (j₀ - 2) hj2_lt = M := by convert hCr_j2 using 2; omega
      have hM_j2 : M ∈ colorPartition T.toGraph (j₀ - 2) := by rw [hπ_j2]; exact mem_insert_self _ _
      have hU_j2 : U ∈ colorPartition T.toGraph (j₀ - 2) := by
        rw [hπ_j2]
        refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦
            hU_no_sing s (by rw [e]; exact mem_singleton_self _),
          mem_erase.2 ⟨fun e ↦ by
            obtain ⟨x3, hx3⟩ := T.pSet_nonempty (m := 3) (by omega)
            have hx3' : x3 ∈ U := mem_union_right _ (by rw [ha_2]; exact hx3)
            exact Finset.disjoint_left.1 (T.pSet_disjoint (by decide : 0 ≠ 3))
              (by rw [← e]; exact hx3') hx3, hU_j1⟩⟩)
      have gP0_U : classDeg T.toGraph (T.pSet 0) U = some 3 := by
        have gch : classDeg T.toGraph (T.pSet 0) (E.chainClass 0) = some 3 := by
          rw [hch0_eq]
          exact classDeg_union_right hdisj_1_c4
            (T.classDeg_pSet_consec ha2 hab (i := 0) (j := 1) (by omega) (by omega) (Or.inl rfl))
            (T.classDeg_P0_c4_zero ha2 hab hb).1
        have g3 : classDeg T.toGraph (T.pSet 0) (T.pSet (T.a + 1)) = some 0 := by
          simpa [(hT.k22_zero_at_zero hmax (T.a + 1)).1] using
            T.classDeg_pSet_k22 ha2 hab (i := 0) (j := T.a + 1)
              (by omega) (by omega) (by omega) (by omega) (by omega)
        exact classDeg_union_right hdisj_ch0_a1 gch g3
      have gs_U : classDeg T.toGraph (T.singSet s) U = some 2 := by
        have gch : classDeg T.toGraph (T.singSet s) (E.chainClass 0) = some 0 := by
          rw [hch0_eq']
          simpa [hsp_s_ch0.1, hsp_s_ch0.2.1, hsp_s_ch0.2.2] using classDeg_union_right
            (disjoint_union_right.2
              ⟨T.pSet_disjoint (by decide : 1 ≠ 2), T.pSet_disjoint (by decide : 1 ≠ 4)⟩)
            (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s).2
            (classDeg_union_right (T.pSet_disjoint (by decide : 2 ≠ 4))
              (T.classDeg_pSet_singSet ha2 hab (i := 2) (by omega) s).2
              (T.classDeg_pSet_singSet ha2 hab (i := 4) (by omega) s).2)
        have g3 : classDeg T.toGraph (T.singSet s) (T.pSet (T.a + 1)) = some 2 := by
          simpa [ha_2, hsp_s_3] using (T.classDeg_pSet_singSet ha2 hab (i := 3) (by omega) s).2
        exact classDeg_union_right hdisj_ch0_a1 gch g3
      have hu_U2 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt) U := by
        rw [hCr_j2']
        exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gP0_U gs_U (by decide)
      obtain ⟨_, _, A₂, B₂, hsp_j2_raw, hA2m, hB2m, hdisj_A2B2, _, _, _⟩ :=
        splitClass_spec hT.isLR (i := j₀ - 3) (by dsimp [j₀]; omega)
      rw [show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega] at hsp_j2_raw hA2m hB2m
      have hunb_j2 := ((lem_work_backwards hT.isLR hT.hcard_gt1 hj2_lt).2
        (by dsimp [j₀]; omega) hsp_j2_raw).1
      have hU_in : U = A₂ ∨ U = B₂ := (hunb_j2 U hU_j2).1 hu_U2
      obtain ⟨B'', hB''m, hsp_j2, hne_U_B''⟩ :
          ∃ B'', B'' ∈ colorPartition T.toGraph (j₀ - 2) ∧
            IsSplitPair T.toGraph (j₀ - 2) U B'' ∧ U ≠ B'' := by
        rcases hU_in with rfl | rfl
        · exact ⟨B₂, hB2m, hsp_j2_raw, fun e ↦ Finset.disjoint_left.1 hdisj_A2B2
            (nonempty_of_mem_colorPartition hA2m).choose_spec
            (e ▸ (nonempty_of_mem_colorPartition hA2m).choose_spec)⟩
        · exact ⟨A₂, hA2m, hsp_j2_raw.symm, fun e ↦ Finset.disjoint_left.1 hdisj_A2B2
            (nonempty_of_mem_colorPartition hA2m).choose_spec
            (e.symm ▸ (nonempty_of_mem_colorPartition hA2m).choose_spec)⟩
      obtain ⟨_, dP0_B'', fP0_B''⟩ := isBalancedWrt_iff.1 (isBalancedWrt_of_mem_succ
        (by simpa [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] using hP0_j1) hB''m)
      have gP0_B'' : classDeg T.toGraph (T.pSet 0) B'' = some dP0_B'' :=
        classDeg_eq_some_iff.2 ⟨T.pSet_nonempty (by omega), fP0_B''⟩
      have gs_B'' : classDeg T.toGraph (T.singSet s) B'' =
          some (degInto T.toGraph B'' (.inr s)) := by
        rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left]
      have hdiff_B'' : degInto T.toGraph B'' (.inr s) = dP0_B'' + 1 := by
        have heq := (equal_opposite_deg_diff hT.isLR (by dsimp [j₀]; omega) hj2_lt hsp_j2
          (by simpa [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] using hsp_j1)
          gP0_U gP0_B'' gs_U gs_B'').1
        omega
      -- `U` is closed inside `U ∪ M`:
      have hdisj_UM : Disjoint U M := disjoint_of_mem_colorPartition hU_j2 hM_j2 (fun e ↦
        hU_no_sing s (e ▸ mem_union_right _ (mem_singleton_self _)))
      have hU_cl_M : ∀ x ∈ U, degInto T.toGraph (U ∪ M) x = 3 + (T.intr 2).toNat := fun x hx ↦ by
        rw [degInto_union hdisj_UM]
        rcases mem_union.1 hx with h0 | ha1
        · rw [(classDeg_eq_some_iff.1 hch0_U_deg).2 x h0,
            degInto_union (T.pSet_disjoint_singSet 0 s),
            (classDeg_eq_some_iff.1 gch0_P0).2 x h0,
            (classDeg_eq_some_iff.1 (classDeg_eq_some_iff.2
              ⟨E.chainClass_nonempty (Nat.zero_le _), fun y hy ↦ by
                rw [hch0_eq'] at hy; rcases mem_union.1 hy with h1 | h24
                · simpa [hsp_s_ch0.1] using (classDeg_eq_some_iff.1
                    (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s).1).2 y h1
                · rcases mem_union.1 h24 with h2 | h4
                  · simpa [hsp_s_ch0.2.1] using (classDeg_eq_some_iff.1
                      (T.classDeg_pSet_singSet ha2 hab (i := 2) (by omega) s).1).2 y h2
                  · simpa [hsp_s_ch0.2.2] using (classDeg_eq_some_iff.1
                      (T.classDeg_pSet_singSet ha2 hab (i := 4) (by omega) s).1).2 y h4⟩)).2 x h0]
          omega
        · rw [(classDeg_eq_some_iff.1 gP3_U).2 x ha1, hi3_eq,
            degInto_union (T.pSet_disjoint_singSet 0 s),
            (classDeg_eq_some_iff.1 gPa1_P0).2 x ha1,
            (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
              T.a + 1) (by omega) s).1).2
              x ha1, show T.a + 1 = 3 by omega, hsp_s_3]
          simp only [Bool.toNat_true]; omega
      have hB''m' := hB''m; rw [hπ_j2] at hB''m'
      rcases mem_insert.1 hB''m' with rfl | hBe2
      · -- **`B'' = M = P_0 ∪ {s}`**: `sp s 0 = true, intr 0 = false`, `deg(M) = 4`
        -- (gives `sporadicDeg34 9`)!
        obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
        have hd0 : dP0_B'' = (T.intr 0).toNat + (T.sp s 0).toNat := by
          rw [← fP0_B'' x0 hx0, degInto_union (T.pSet_disjoint_singSet 0 s),
            (classDeg_eq_some_iff.1 (T.classDeg_pSet_self ha2 hab (i := 0) (by omega))).2 x0 hx0,
            (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s).1).2
              x0 hx0]
        have hds : degInto T.toGraph M (.inr s) = 2 * (T.sp s 0).toNat := by
          rw [degInto_union (T.pSet_disjoint_singSet 0 s),
            (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s).2).2
              (.inr s) (mem_singleton_self _),
            (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s s)).2
              (.inr s) (mem_singleton_self _), T.singEdge_irrefl]
          simp
        have hdiff_eq : 2 * (T.sp s 0).toNat = (T.intr 0).toNat + (T.sp s 0).toNat + 1 := by
          have h1 : degInto T.toGraph (T.pSet 0 ∪ T.singSet s) (.inr s) = 2 * (T.sp s 0).toNat :=
            hds
          omega
        have hsp_s0 : T.sp s 0 = true := by
          cases b0 : T.sp s 0
          · exfalso
            cases bi : T.intr 0 <;>
              simp only [b0, bi, Bool.toNat_false, Bool.toNat_true] at hdiff_eq <;> omega
          · rfl
        have hi0_f : T.intr 0 = false := by
          cases bi : T.intr 0
          · rfl
          · exfalso
            simp only [hsp_s0, bi, Bool.toNat_true] at hdiff_eq; omega
        have hM_deg4 : ∀ x ∈ M, T.toGraph.degree x = 4 := fun x hx ↦ by
          have hs4 := (hT.sing_full_of_two_pairs hmax (by decide : (0 : ℕ) ≠ 3) hsp_s0 hsp_s_3).1
          exact (hsame_M x hx (.inr s) (mem_union_right _ (mem_singleton_self _))).trans hs4
        have hUM_cl : ∀ x ∈ U ∪ M, degInto T.toGraph (U ∪ M) x = T.toGraph.degree x := fun x hx ↦ by
          rcases mem_union.1 hx with hU' | hM'
          · exact (hU_cl_M x hU').trans (hdeg_U x hU').symm
          · rw [hM_deg4 x hM', degInto_union hdisj_UM]
            rcases mem_union.1 hM' with h0 | hs
            · rw [(classDeg_eq_some_iff.1 gP0_U).2 x h0, fP0_B'' x h0, hd0, hi0_f, hsp_s0]; rfl
            · rw [mem_singleton.1 hs,
              (classDeg_eq_some_iff.1 gs_U).2 (.inr s) (mem_singleton_self _),
                hds, hsp_s0]; rfl
        have hUM_univ : U ∪ M = univ := by
          by_contra hne
          exact not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
            ⟨.inr s, mem_union_right _ (mem_union_right _ (mem_singleton_self _))⟩
            (S := U ∪ M) (d := 4) fun x hx ↦ by
              rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega)
                  (by dsimp [j₀]; omega : j₀ - 2 < Fintype.card (LRVertex T)) hsp_j2 with
                ⟨_, hu, _⟩ | ⟨_, _, hsame_UM⟩
              · exact absurd hu hne
              · have h4 : T.toGraph.degree x = 4 :=
                  (hsame_UM x hx (.inr s)
                    (mem_union_right _ (mem_union_right _ (mem_singleton_self _)))).trans
                    (hM_deg4 (.inr s) (mem_union_right _ (mem_singleton_self _)))
                exact ⟨(hUM_cl x hx).trans h4, h4⟩
        -- `U ∪ M = univ` forces `T.nS = 1`, `deg(U) ≠ deg(M) = 4`, so `T.intr 2 = false` →
        -- `sporadicDeg34 9`!
        have hnS1 : T.nS = 1 := by
          have hpos := Fin.pos s
          by_contra hne1
          obtain ⟨s', hs'_ne⟩ : ∃ s' : Fin T.nS, s' ≠ s := by
            by_cases h0 : s.1 = 0
            · exact ⟨⟨1, by omega⟩, fun e ↦ by have := congrArg Fin.val e; simp [h0] at this⟩
            · exact ⟨⟨0, by omega⟩, fun e ↦ h0 (congrArg Fin.val e).symm⟩
          rcases mem_union.1 (hUM_univ ▸ mem_univ (.inr s' : LRVertex T)) with hU' | hM'
          · exact hU_no_sing s' hU'
          · rcases mem_union.1 hM' with hp | hs'
            · exact not_mem_pSet_inr_14b T s' 0 hp
            · exact hs'_ne (Sum.inr.inj (mem_singleton.1 hs'))
        have hi2_f : T.intr 2 = false := by
          cases b2 : T.intr 2
          · rfl
          · exfalso
            exact not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
              ⟨.inr s, mem_union_right _ (mem_union_right _ (mem_singleton_self _))⟩
              (S := U ∪ M) (d := 4) fun x hx ↦ by
                have h4 : T.toGraph.degree x = 4 := by
                  rcases mem_union.1 hx with hU' | hM'
                  · rw [hdeg_U x hU', b2]; rfl
                  · exact hM_deg4 x hM'
                exact ⟨(hUM_cl x hx).trans h4, h4⟩
        obtain ⟨hk14_f, hi1_t, _, hi4_t⟩ : T.k22 1 4 = false ∧ T.intr 1 = true ∧
            T.intr 2 = false ∧ T.intr 4 = true := by
          rcases hflags with h | h
          · exact h
          · rw [hi2_f] at h; cases h.2.2.1
        have hi3_f : T.intr 3 = false := hi3_eq.trans hi2_f
        have hkc_all5 : ∀ i < 5, ∀ j < 5, T.k22 i j = false := fun i hi j hj ↦ by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
            rfl | rfl | rfl | rfl | rfl
          · exact (hT.k22_zero_at_zero hmax j).1
          · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
              rfl | rfl | rfl | rfl | rfl
            · exact (hT.k22_zero_at_zero hmax 1).2
            · exact T.k22_clean 1 1 (Or.inl ⟨by decide, by decide⟩)
            · exact T.k22_clean 1 2 (Or.inl ⟨by decide, by decide⟩)
            · exact hk13_f
            · exact hk14_f
          · exact ha_2 ▸ (hT.k22_zero_at_a hmax j).1
          · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
              rfl | rfl | rfl | rfl | rfl
            · exact (hT.k22_zero_at_zero hmax 3).2
            · exact (T.k22_symm 3 1).trans hk13_f
            · exact T.k22_clean 3 2 (Or.inl ⟨by decide, by decide⟩)
            · exact T.k22_clean 3 3 (Or.inl ⟨by decide, by decide⟩)
            · exact T.k22_clean 3 4 (Or.inl ⟨by decide, by decide⟩)
          · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
              rfl | rfl | rfl | rfl | rfl
            · exact (hT.k22_zero_at_zero hmax 4).2
            · exact (T.k22_symm 4 1).trans hk14_f
            · exact (T.k22_symm 4 2).trans hk24_f
            · exact T.k22_clean 4 3 (Or.inl ⟨by decide, by decide⟩)
            · exact T.k22_clean 4 4 (Or.inl ⟨by decide, by decide⟩)
        refine IsClassifiedMax4.of_sporadic34 9 (by decide) ?_
        simp only [sporadicDeg34_eq_cases]
        exact T.iso_mkLRTemplate hnP5 ha_2 hb_4 (finCongr hnS1)
          (fun i hi ↦ by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
              rfl | rfl | rfl | rfl | rfl
            · simp [hi0_f]
            · simp [hi1_t]
            · simp [hi2_f]
            · simp [hi3_f]
            · simp [hi4_t])
          (fun i hi j hj _ ↦ by simpa using hkc_all5 i hi j hj)
          (fun u i hi ↦ by
            have hu : u = s := Fin.ext (by have := u.2; have := s.2; omega); subst hu
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
              rfl | rfl | rfl | rfl | rfl
            · simp [hsp_s0]
            · simp [hsp_s_ch0.1]
            · simp [hsp_s_ch0.2.1]
            · simp [hsp_s_3]
            · simp [hsp_s_ch0.2.2])
          (fun s₁ s₂ hne ↦ by exfalso; exact hne (Fin.ext (by have := s₁.2; have := s₂.2; omega)))
      · -- **`B'' ≠ M`**: must be `{s'} ∈ E.singAtQ \ {{s}}`, refuted at `j₀ - 3`
        -- via `not_three_unbalanced`!
        exfalso
        have hB1 := (mem_erase.1 (mem_erase.1 hBe2).2).2
        rw [hπ_j1] at hB1
        rcases mem_insert.1 hB1 with rfl | hBe1'
        · exact hne_U_B'' rfl
        · have hB0' := (mem_erase.1 (mem_erase.1 hBe1').2).2
          rw [hπ_j0] at hB0'
          simp only [show E.lp = 0 by omega, Iic_zero, image_singleton, StandardEndData.mt_eq_cases,
            hsq_none, union_empty, mem_union] at hB0'
          rcases hB0' with ((hSing' | hCh0') | hP')
          · obtain ⟨s', _, rfl⟩ := mem_image.1 hSing'
            have hs'_ne : s' ≠ s := fun e ↦ (mem_erase.1 hBe2).1 (e ▸ rfl)
            exact lem_l12_triple_Pa1_d2_sing_branch E ha_2 hnP5 hsq_none
              hj0_ge3 (by omega) hs'_ne hπ_j0 hπ_j1 hπ_j2 hU_no_sing hch0_U_deg gP3_U hi3_eq
              hsp_other_U hdeg_U hU_cl_M hsp_j2 fP0_B'' hdiff_B''
          · exact (mem_erase.1 (mem_erase.1 hBe1').2).1 (mem_singleton.1 hCh0')
          · obtain ⟨i, hi_f, rfl⟩ := mem_image.1 hP'
            obtain ⟨hi_lt, hcond⟩ := mem_filter.1 hi_f; rw [mem_range] at hi_lt
            have : i = 0 ∨ i = 3 := by omega
            rcases this with rfl | rfl
            · exact (mem_erase.1 (mem_erase.1 hBe2).2).1 rfl
            · exact (mem_erase.1 hBe1').1 (by rw [ha_2])
    · exact False.elim ((mem_erase.1 (mem_erase.1 hBe1).2).1 (mem_singleton.1 hCh0))
    · obtain ⟨i, hi_f, rfl⟩ := mem_image.1 hP
      obtain ⟨hi_lt, hcond⟩ := mem_filter.1 hi_f; rw [mem_range] at hi_lt
      have : i = 0 ∨ i = 3 := by omega
      rcases this with rfl | rfl
      · exact False.elim (hne_P0_B' rfl)
      · exact False.elim ((mem_erase.1 hBe1).1 (by rw [ha_2]))

end DGT14B

end Papers.arxiv_2510_20802
