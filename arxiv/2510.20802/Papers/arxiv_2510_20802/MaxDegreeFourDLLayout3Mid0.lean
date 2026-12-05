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

public import Papers.arxiv_2510_20802.MaxDegreeFourDLLayout3Consec

/-!
# Section 5 Case `d = ℓ`, Lemma 5.8 Layout 3 (`b = a + 2`, `E.lp = 0`)

This module formalizes the `E.lp = 0, E.t = 1` (`ℓ = 1, t = 1`) subcase of **Lemma 5.8, Layout 3
(`b = a + 2`)** (`main.tex:1238`) under standard Lean axioms, yielding exclusively
`sporadicDeg34 3`.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DLLayout3Mid0

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

include hmax in
/-- Subcase `E.lp = 0, E.t = 1` (`T.ell = 1, T.a = 3, T.b = 5, T.nP = 7`) of **Lemma 5.8, Layout 3
(`b = a + 2`)** (`main.tex:1238`): yields exclusively `sporadicDeg34 3`. -/
theorem StandardEndData.lem_d_eq_l_layout3_mid_lp0 (hd : E.d = T.ell) (hb2 : T.b = T.a + 2)
    (hsp_B₀ : IsSplitPair T.toGraph (E.q - T.ell) (T.c4 0) (E.chainClass 0))
    (hlp0 : E.lp = 0) (ht1 : E.t = 1)
    (hk_ab : T.k22 (T.a - 1) (T.b + 1) = true)
    (hi0 : T.intr 0 = true) (hia1 : T.intr (T.a - 1) = false)
    (hib1 : T.intr (T.b + 1) = false)
    (hspc0 : T.spCount 0 = 0) (hspca1 : T.spCount (T.a - 1) = 0)
    (hsp_b1_singAtQ : ∀ s : Fin T.nS, E.singQ ≠ some s → T.sp s (T.b + 1) = false)
    (hsp_sq2_f : T.ell = 1 → E.t = 1 → ∀ sq, E.singQ = some sq → T.sp sq 2 = false)
    (hdeg_U1 : ∀ x ∈ T.c4 0 ∪ E.chainClass 0, T.toGraph.degree x = 4)
    (hB0_zero : ∀ C ∈ colorPartition T.toGraph (E.q - T.ell - 1),
      C ≠ T.c4 0 ∪ E.chainClass 0 → C ≠ E.chainClass 1 →
      classDeg T.toGraph (E.chainClass 0) C = some 0)
    (hsp_ab_0 : T.spCount T.a = 0 ∧ T.spCount T.b = 0)
    (hi_ab : T.intr T.a = true ∧ T.intr T.b = true)
    (hsp_j1 : IsSplitPair T.toGraph (E.q - T.ell - 1) (T.pSet (T.a + 1)) (E.chainClass 1)) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hell_pos, hlp_eq, hc_eq, ha_eq, hj0_eq, hj0_ge1, hj0_lt, hchain0, _, hπ_j0⟩ :=
    E.d_eq_ell_setup hd
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hl1 : T.ell = 1 := by omega
  have ha3 : T.a = 3 := by omega
  have hb5 : T.b = 5 := by omega
  have hnP7 : T.nP = 7 := by omega
  have hc2 : E.c = 2 := by omega
  obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
  have hspec := E.ht1_spec sq hsq
  have hsp_sq2 : T.sp sq 2 = false := hsp_sq2_f hl1 ht1 sq hsq
  have hsp_sq0 : T.sp sq 0 = false := by
    simpa [show E.d - 1 = 0 by omega, hc2, hsp_sq2] using hspec.2.2.2.2.2.2.1
  have hsp_sq6 : T.sp sq 6 = true := by
    have := hspec.2.2.2.2.2.1; rw [show T.nP - 1 = 6 by omega, hc2, hsp_sq2] at this; exact this
  have hk16 : T.k22 1 6 = false := by
    have := hspec.2.2.2.2.1
    simpa [show E.c - 1 = 1 by omega, show T.nP - 1 = 6 by omega, hc2, hsp_sq2] using this
  have hk26 : T.k22 2 6 = true := by simpa [ha3, hb5] using hk_ab
  let j₀ := E.q - T.ell
  let U₁ := T.c4 0 ∪ E.chainClass 0
  let M1 := T.pSet 1 ∪ T.singSet sq
  let D₀ := T.pSet 4 ∪ M1
  have hch1_eq : E.chainClass 1 = M1 := by
    simp [StandardEndData.chainClass_eq_ite, hlp0, show E.c - 1 = 1 by omega, hsq, M1]
  have hc60_eq : T.c6 E.d E.c 0 = E.chainClass 0 := by
    simp [StandardEndData.chainClass_eq_ite, hlp0]
  have hsp_j1' : IsSplitPair T.toGraph (j₀ - 1) (T.pSet 4) M1 := by
    simpa [j₀, ha3, hch1_eq] using hsp_j1
  -- `M_1` has `0` edges to `P_4` (`mt_non_singleton_zero`) and `0` to `c4 0`:
  have hM1_p4_zero : classDeg T.toGraph M1 (T.pSet 4) = some 0 ∧
      classDeg T.toGraph (T.pSet 4) M1 = some 0 := by
    have hp4_q1 : T.pSet 4 ∈ colorPartition T.toGraph (E.q - 1) := by
      rw [E.partition_q_pred]
      exact mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨4, mem_filter.2 ⟨mem_range.2 (by omega), Or.inr (by omega)⟩, rfl⟩
    simpa [show E.c - 1 = 1 by omega, M1] using
      E.mt_non_singleton_zero hmax hsq hp4_q1 (by rw [T.card_pSet (by omega)])
        (fun e ↦ by have hc := congrArg Finset.card e; rw [T.card_pSet (by omega),
          card_union_of_disjoint (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega),
          T.card_singSet] at hc; omega)
        (fun e ↦ by have hc := congrArg Finset.card e; rw [T.card_pSet (by omega),
          hc60_eq, E.chainClass_card (Nat.zero_le _)] at hc; simp at hc)
  have hk14 : T.k22 1 4 = false := by
    obtain ⟨x4, hx4⟩ := T.pSet_nonempty (m := 4) (by omega)
    have z := (classDeg_eq_some_iff.1 hM1_p4_zero.2).2 x4 hx4
    rw [degInto_union (T.pSet_disjoint_singSet _ _),
      (classDeg_eq_some_iff.1 (T.classDeg_pSet_k22 ha2 hab (i := 4) (j := 1)
        (by omega) (by omega) (by omega) (by omega) (by omega))).2 x4 hx4, T.k22_symm] at z
    cases b : T.k22 1 4 <;> simp [b] at z ⊢
  have hsp_sq4 : T.sp sq 4 = false := by
    obtain ⟨x4, hx4⟩ := T.pSet_nonempty (m := 4) (by omega)
    have z := (classDeg_eq_some_iff.1 hM1_p4_zero.2).2 x4 hx4
    rw [degInto_union (T.pSet_disjoint_singSet _ _),
      (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (by omega) sq).1).2 x4 hx4] at z
    cases b : T.sp sq 4 <;> simp [b] at z ⊢
  have hkc1_0 : T.k22Count 1 = 0 := (T.k22Count_eq_zero_iff 1).2 fun j ↦ by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ 7 ≤ j) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj7
    · exact (hT.k22_zero_at_zero hmax 1).2
    · exact T.k22_clean 1 1 (Or.inl ⟨by omega, by omega⟩)
    · exact T.k22_clean 1 2 (Or.inl ⟨by omega, by omega⟩)
    · exact ha3 ▸ (hT.k22_zero_at_a hmax 1).2
    · exact hk14
    · exact hb5 ▸ (hT.k22_zero_at_b_of_ell_pos hmax hell_pos 1).2
    · exact hk16
    · simp [LRTemplate.k22_eq_dite, show ¬ (j < T.nP) by omega]
  have hkc4_0 : T.k22Count 4 = 0 := (T.k22Count_eq_zero_iff 4).2 fun j ↦ by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ 7 ≤ j) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj7
    · exact (hT.k22_zero_at_zero hmax 4).2
    · exact (T.k22_symm 4 1).trans hk14
    · cases b : T.k22 4 2
      · rfl
      · exact absurd (hT.k22_unique hmax ((T.k22_symm 2 4).trans b) hk26) (by decide)
    · exact T.k22_clean 4 3 (Or.inl ⟨by omega, by omega⟩)
    · exact T.k22_clean 4 4 (Or.inl ⟨by omega, by omega⟩)
    · exact T.k22_clean 4 5 (Or.inl ⟨by omega, by omega⟩)
    · cases b : T.k22 4 6
      · rfl
      · exact absurd (hT.k22_unique hmax ((T.k22_symm 6 4).trans b)
          ((T.k22_symm 6 2).trans hk26)) (by decide)
    · simp [LRTemplate.k22_eq_dite, show ¬ (j < T.nP) by omega]
  have hsp_sq35 : T.sp sq 3 = false ∧ T.sp sq 5 = false :=
    ⟨(T.spCount_eq_zero_iff 3).1 (ha3 ▸ hsp_ab_0.1) sq,
     (T.spCount_eq_zero_iff 5).1 (hb5 ▸ hsp_ab_0.2) sq⟩
  -- `j₀ - 1 ≥ 2` and `deg(P_4) = deg(M_1)` because `U₁` is disjoint from `D₀ = P_4 ∪ M_1`:
  have hj1_ge1 : 1 ≤ j₀ - 1 := hsp_j1'.1
  have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by omega
  have hj1_add : (j₀ - 1) + 1 = j₀ := by omega
  obtain ⟨_, _, hdisj_c4B, _, hπ_j1⟩ :=
    splitClass_eq_union_of_isSplitPair hT.isLR hj1_lt (by simpa [hj1_add] using hsp_B₀)
  rw [Nat.add_sub_cancel, hj1_add] at hπ_j1
  have hU1_mem_j1 : U₁ ∈ colorPartition T.toGraph (j₀ - 1) := by
    rw [hπ_j1]; exact mem_insert_self _ _
  have hD0_ne_univ : D₀ ≠ univ := fun e ↦ by
    obtain ⟨x₀, hx₀⟩ := E.chainClass_nonempty (m := 0) (Nat.zero_le _)
    have hm : x₀ ∈ D₀ := e ▸ mem_univ x₀
    rcases mem_union.1 hm with h4 | hM
    · exact Finset.disjoint_left.1
        (disjoint_of_mem_colorPartition hU1_mem_j1 hsp_j1'.mem_left (fun eq ↦ by
          have hc := congrArg Finset.card eq
          rw [card_union_of_disjoint hdisj_c4B, E.chainClass_card (Nat.zero_le _),
            T.card_pSet (by omega)] at hc; simp at hc)) (mem_union_right _ hx₀) h4
    · exact Finset.disjoint_left.1
        (disjoint_of_mem_colorPartition hU1_mem_j1 hsp_j1'.mem_right (fun eq ↦ by
          have hc := congrArg Finset.card eq
          rw [card_union_of_disjoint hdisj_c4B, E.chainClass_card (Nat.zero_le _),
            card_union_of_disjoint (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega),
            T.card_singSet] at hc; simp at hc)) (mem_union_right _ hx₀) hM
  obtain ⟨hj1_ge2, _, hsame_D0⟩ : 2 ≤ j₀ - 1 ∧ _ ∧
      ∀ x ∈ D₀, ∀ y ∈ D₀, T.toGraph.degree x = T.toGraph.degree y := by
    rcases isSplitPair_dichotomy hT.isLR hj1_ge1 (by omega) hsp_j1' with
      ⟨_, huniv, _⟩ | h
    · exact absurd huniv hD0_ne_univ
    · exact h
  have hj2_lt : (j₀ - 2) + 1 < Fintype.card (LRVertex T) := by omega
  have hj2_add : (j₀ - 2) + 1 = j₀ - 1 := by omega
  obtain ⟨_, _, hdisj_p4M1, hCr_j2, hπ_j2⟩ :=
    splitClass_eq_union_of_isSplitPair hT.isLR hj2_lt (hj2_add.symm ▸ hsp_j1')
  rw [Nat.add_sub_cancel, hj2_add] at hπ_j2
  have hD0_mem_j2 : D₀ ∈ colorPartition T.toGraph (j₀ - 2) := by
    rw [hπ_j2]; exact mem_insert_self _ _
  have hU1_mem_j2 : U₁ ∈ colorPartition T.toGraph (j₀ - 2) := by
    rw [hπ_j2]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
      have hc := congrArg Finset.card e
      rw [card_union_of_disjoint hdisj_c4B, E.chainClass_card (Nat.zero_le _),
        card_union_of_disjoint (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega),
        T.card_singSet] at hc; simp at hc,
      mem_erase.2 ⟨fun e ↦ by
        have hc := congrArg Finset.card e
        rw [card_union_of_disjoint hdisj_c4B, E.chainClass_card (Nat.zero_le _),
          T.card_pSet (by omega)] at hc; simp at hc, hU1_mem_j1⟩⟩)
  have hsing_mem_j2 : ∀ s : Fin T.nS, s ≠ sq →
      T.singSet s ∈ colorPartition T.toGraph (j₀ - 2) := fun s hne ↦ by
    rw [hπ_j2]
    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
    · have hc := congrArg Finset.card e
      rw [T.card_singSet, card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
        T.card_pSet (by omega), T.card_singSet] at hc; omega
    · have hc := congrArg Finset.card e; rw [T.card_singSet, T.card_pSet (by omega)] at hc; omega
    · rw [hπ_j1]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
      · have hc := congrArg Finset.card e
        rw [T.card_singSet, E.chainClass_card (Nat.zero_le _)] at hc; simp at hc
      · have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
        simp only [LRTemplate.c4_eq_union] at hc
        rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
          T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega
      · rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
          mem_union_left _ <| mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s,
            fun e ↦ hne (Option.some.inj (hsq.symm.trans e)).symm⟩, rfl⟩
  have hsing_ne_D0 : ∀ s : Fin T.nS, T.singSet s ≠ D₀ := fun s e ↦ by
    have hc := congrArg Finset.card e
    rw [T.card_singSet, card_union_of_disjoint hdisj_p4M1, T.card_pSet (by omega)] at hc; omega
  have hsing_ne_U1 : ∀ s : Fin T.nS, T.singSet s ≠ U₁ := fun s e ↦ by
    have hc := congrArg Finset.card e
    rw [T.card_singSet, card_union_of_disjoint hdisj_c4B,
      E.chainClass_card (Nat.zero_le _)] at hc; simp at hc
  have hD0_ne_U1 : D₀ ≠ U₁ := fun e ↦ by
    have hc := congrArg Finset.card e
    rw [card_union_of_disjoint hdisj_p4M1, T.card_pSet (by omega),
      card_union_of_disjoint (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega),
      T.card_singSet, card_union_of_disjoint hdisj_c4B, E.chainClass_card (Nat.zero_le _)] at hc
    simp only [LRTemplate.c4_eq_union] at hc
    rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
      T.card_pSet (by omega), T.card_pSet (by omega)] at hc; simp at hc
  -- `classDeg P_4 U₁ = some 2` and `classDeg M_1 U₁ = some 2`!
  have gp4_U1 : classDeg T.toGraph (T.pSet 4) U₁ = some 2 := by
    have gp4_c4 : classDeg T.toGraph (T.pSet 4) (T.c4 0) = some 2 := by
      simpa [LRTemplate.c4_eq_union, ha3,
        hb5] using classDeg_union_right (T.pSet_disjoint (by omega))
        (T.classDeg_pSet_consec ha2 hab (i := 4) (j := 3) (by omega) (by omega) (Or.inr rfl))
        (T.classDeg_pSet_consec ha2 hab (i := 4) (j := 5) (by omega) (by omega) (Or.inl rfl))
    have gp4_B0 : classDeg T.toGraph (T.pSet 4) (E.chainClass 0) = some 0 :=
      classDeg_symm_zero (T.pSet_nonempty (by omega)) (hB0_zero (T.pSet 4) hsp_j1'.mem_left
        (fun e ↦ by have hc := congrArg Finset.card e; rw [T.card_pSet (by omega),
          card_union_of_disjoint hdisj_c4B, E.chainClass_card (Nat.zero_le _)] at hc; simp at hc)
        (hch1_eq.symm ▸ hsp_j1'.2.1))
    simpa using classDeg_union_right hdisj_c4B gp4_c4 gp4_B0
  have gM1_U1 : classDeg T.toGraph M1 U₁ = some 2 := by
    have gM1_c4 : classDeg T.toGraph M1 (T.c4 0) = some 0 := by
      have hc4_q1 : T.c4 0 ∈ colorPartition T.toGraph (E.q - 1) := by
        rw [E.partition_q_pred]
        exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
          mem_union_right _ <| mem_image.2 ⟨0, mem_range.2 hell_pos, rfl⟩
      have hcard4 : 2 ≤ (T.c4 0).card := by
        simp only [LRTemplate.c4_eq_union]
        rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
          T.card_pSet (by omega), T.card_pSet (by omega)]; decide
      simpa [show E.c - 1 = 1 by omega, M1] using
        (E.mt_non_singleton_zero hmax hsq hc4_q1 hcard4
          (fun e ↦ by have hc := congrArg Finset.card e; rw [card_union_of_disjoint
            (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega), T.card_singSet] at hc
                      simp only [LRTemplate.c4_eq_union] at hc
                      rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
                        T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega)
          (fun e ↦ by have hc := congrArg Finset.card e; rw [hc60_eq,
            E.chainClass_card (Nat.zero_le _)] at hc; simp only [LRTemplate.c4_eq_union] at hc
                      rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
                        T.card_pSet (by omega), T.card_pSet (by omega)] at hc; simp at hc)).1
    have gM1_B0 : classDeg T.toGraph M1 (E.chainClass 0) = some 2 := by
      have h := hspec.2.2.2.2.2.2.2.2.2.1
      rw [hc60_eq, show E.c - 1 = 1 by omega, hc2, hsp_sq2] at h
      exact h
    simpa using classDeg_union_right hdisj_c4B gM1_c4 gM1_B0
  have gD0_U1 : classDeg T.toGraph D₀ U₁ = some 2 := classDeg_union_left gp4_U1 gM1_U1
  -- Every vertex in `U₁` has `degInto (U₁ ∪ D₀) = 4` (so `0` edges outside `U₁ ∪ D₀`!):
  have hU1_cl_UD : ∀ x ∈ U₁, degInto T.toGraph (U₁ ∪ D₀) x = 4 := fun x hx ↦ by
    have hdx4 := hdeg_U1 x hx
    have hle := (degInto_le_degree (U₁ ∪ D₀) x).trans hdx4.le
    rcases mem_union.1 hx with hxc | hxb
    · rcases mem_union.1 hxc with hxa | hxb'
      · have hsub : T.pSet 0 ∪ (T.pSet 2 ∪ (T.pSet 3 ∪ T.pSet 4)) ⊆ U₁ ∪ D₀ :=
          union_subset
            (fun _ h ↦ mem_union_left _ (mem_union_right _ (hchain0 ▸ mem_union_left _ h)))
            (union_subset
              (fun _ h ↦ mem_union_left _ (mem_union_right _
                (hchain0 ▸ mem_union_right _ (mem_union_left _ (by simpa [ha3] using h)))))
              (union_subset
                (fun _ h ↦ mem_union_left _ (mem_union_left _ (mem_union_left _ (ha3 ▸ h))))
                (subset_union_left.trans subset_union_right)))
        have g30 : classDeg T.toGraph (T.pSet 3) (T.pSet 0) = some 1 := by
          simpa [ha3] using T.classDeg_pSet_P0 ha2 hab hb (Or.inl rfl)
        have g33 : classDeg T.toGraph (T.pSet 3) (T.pSet 3) = some 1 := by
          simpa [ha3 ▸ hi_ab.1] using T.classDeg_pSet_self ha2 hab (i := 3) (by omega)
        have g4 := classDeg_union_right
          (disjoint_union_right.2 ⟨T.pSet_disjoint (by decide),
            disjoint_union_right.2 ⟨T.pSet_disjoint (by decide), T.pSet_disjoint (by decide)⟩⟩)
          g30
          (classDeg_union_right
            (disjoint_union_right.2 ⟨T.pSet_disjoint (by decide), T.pSet_disjoint (by decide)⟩)
            (T.classDeg_pSet_consec ha2 hab (i := 3) (j := 2) (by omega) (by omega) (Or.inr rfl))
            (classDeg_union_right (T.pSet_disjoint (by decide)) g33
              (T.classDeg_pSet_consec ha2 hab (i := 3) (j := 4)
                (by omega) (by omega) (Or.inl rfl))))
        have h4 := (classDeg_eq_some_iff.1 g4).2 x (ha3 ▸ hxa)
        have hge := degInto_mono (G := T.toGraph) hsub x; omega
      · have hsub : T.pSet 0 ∪ (T.pSet 4 ∪ (T.pSet 5 ∪ T.pSet 6)) ⊆ U₁ ∪ D₀ :=
          union_subset
            (fun _ h ↦ mem_union_left _ (mem_union_right _ (hchain0 ▸ mem_union_left _ h)))
            (union_subset (subset_union_left.trans subset_union_right)
              (union_subset
                (fun _ h ↦ mem_union_left _ (mem_union_left _ (mem_union_right _ (hb5 ▸ h))))
                (fun _ h ↦ mem_union_left _ (mem_union_right _
                  (hchain0 ▸ mem_union_right _ (mem_union_right _ (by simpa [hb5] using h)))))))
        have g50 : classDeg T.toGraph (T.pSet 5) (T.pSet 0) = some 1 := by
          simpa [hb5] using T.classDeg_pSet_P0 ha2 hab hb (Or.inr rfl)
        have g55 : classDeg T.toGraph (T.pSet 5) (T.pSet 5) = some 1 := by
          simpa [hb5 ▸ hi_ab.2] using T.classDeg_pSet_self ha2 hab (i := 5) (by omega)
        have g4 := classDeg_union_right
          (disjoint_union_right.2 ⟨T.pSet_disjoint (by decide),
            disjoint_union_right.2 ⟨T.pSet_disjoint (by decide), T.pSet_disjoint (by decide)⟩⟩)
          g50
          (classDeg_union_right
            (disjoint_union_right.2 ⟨T.pSet_disjoint (by decide), T.pSet_disjoint (by decide)⟩)
            (T.classDeg_pSet_consec ha2 hab (i := 5) (j := 4) (by omega) (by omega) (Or.inr rfl))
            (classDeg_union_right (T.pSet_disjoint (by decide)) g55
              (T.classDeg_pSet_consec ha2 hab (i := 5) (j := 6)
                (by omega) (by omega) (Or.inl rfl))))
        have h4 := (classDeg_eq_some_iff.1 g4).2 x (hb5 ▸ hxb')
        have hge := degInto_mono (G := T.toGraph) hsub x; omega
    · have hsub : U₁ ∪ M1 ⊆ U₁ ∪ D₀ :=
        union_subset subset_union_left (subset_union_right.trans subset_union_right)
      have hdisj_U1M1 : Disjoint U₁ M1 :=
        disjoint_of_mem_colorPartition hU1_mem_j1 hsp_j1'.mem_right (fun e ↦ by
          have hc := congrArg Finset.card e
          rw [card_union_of_disjoint hdisj_c4B, E.chainClass_card (Nat.zero_le _),
            card_union_of_disjoint (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega),
            T.card_singSet] at hc; simp at hc)
      have gB0_U : degInto T.toGraph U₁ x = 3 := by
        have := (E.layout3_base_degs hmax hd hsp_B₀ (by omega) (by omega) hk_ab hi0 hia1 hib1
          hsp_sq2_f (fun y hy ↦ hdeg_U1 y (mem_union_right _ hy))).2.2.2.1
        exact (classDeg_eq_some_iff.1 this).2 x hxb
      have gB0_M : degInto T.toGraph M1 x = 1 := by
        have := (E.layout3_base_degs hmax hd hsp_B₀ (by omega) (by omega) hk_ab hi0 hia1 hib1
          hsp_sq2_f (fun y hy ↦ hdeg_U1 y (mem_union_right _ hy))).2.2.2.2.1
        rw [hch1_eq] at this; exact (classDeg_eq_some_iff.1 this).2 x hxb
      have hge := degInto_mono (G := T.toGraph) hsub x
      rw [degInto_union hdisj_U1M1, gB0_U, gB0_M] at hge; omega
  -- Inspect `d_D := deg(sq) ∈ {2, 3, 4}`:
  have hd_sq_cases : T.toGraph.degree (.inr sq) = 2 ∨ T.toGraph.degree (.inr sq) = 3 ∨
      T.toGraph.degree (.inr sq) = 4 := by
    have hge2 := (degInto_le_degree U₁ (.inr sq)).trans' (by
      rw [(classDeg_eq_some_iff.1 gM1_U1).2 (.inr sq) (mem_union_right _ (mem_singleton_self _))])
    have hle4 := hmax (.inr sq); omega
  rcases hd_sq_cases with hd2 | hd3 | hd4
  · -- `deg(D₀) = 2`: `D₀` is balanced wrt every class at `j₀ - 2`, contradicting `splitClass`!
    exfalso
    have hD0_deg2 : ∀ x ∈ D₀, T.toGraph.degree x = 2 := fun x hx ↦
      (hsame_D0 x hx (.inr sq) (mem_union_right _ (mem_union_right _ (mem_singleton_self _)))).trans
        hd2
    obtain ⟨_, _, C, B_u, hsp_u, hC_mem, _, _, _, _, _⟩ :=
      splitClass_spec hT.isLR (i := j₀ - 3) (by omega)
    have hsub32 : (j₀ - 3) + 1 = j₀ - 2 := by omega
    rw [hsub32] at hsp_u hC_mem
    have huC : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt) C :=
      (((lem_work_backwards hT.isLR hT.hcard_gt1 hj2_lt).2 (by omega) hsp_u).1 C hC_mem).2
        (Or.inl rfl)
    have hCr_j2' : splitClass hT.isLR (j₀ - 2) hj2_lt = D₀ := by convert hCr_j2 using 2; omega
    rw [hCr_j2'] at huC
    by_cases hCU : C = U₁
    · subst hCU
      exact not_isBalancedWrt_of_isUnbalancedWrt huC (isBalancedWrt_of_classDeg_some gD0_U1)
    · have hdisj_CU : Disjoint U₁ C :=
        disjoint_of_mem_colorPartition hU1_mem_j2 hC_mem (Ne.symm hCU)
      have g0 : classDeg T.toGraph D₀ C = some 0 :=
        classDeg_eq_some_iff.2 ⟨(singleton_nonempty _).mono
          (subset_union_right.trans subset_union_right), fun x hx ↦
          (adj_mem_and_degInto_zero_of_degInto_eq_degree
            (((classDeg_eq_some_iff.1 gD0_U1).2 x hx).trans (hD0_deg2 x hx).symm)).2 C hdisj_CU⟩
      exact not_isBalancedWrt_of_isUnbalancedWrt huC (isBalancedWrt_of_classDeg_some g0)
  · -- `deg(D₀) = 3` → unique `s₁` (`singEdge sq s₁ = true`, `sp s₁ 1 = true`) → `sporadicDeg34 3`!
    have hD0_deg3 : ∀ x ∈ D₀, T.toGraph.degree x = 3 := fun x hx ↦
      (hsame_D0 x hx (.inr sq) (mem_union_right _ (mem_union_right _ (mem_singleton_self _)))).trans
        hd3
    have hsq_counts : T.singPairCount sq = 1 ∧ T.singSingCount sq = 1 := by
      have h1 := T.degree_sing_eq ha2 hab sq
      have hge1 : 1 ≤ T.singPairCount sq :=
        card_pos.2 ⟨6, mem_filter.2 ⟨mem_range.2 (by omega), hsp_sq6⟩⟩
      omega
    have hsp_sq1 : T.sp sq 1 = false := by
      cases b : T.sp sq 1
      · rfl
      · exfalso
        have hsub : ({1, 6} : Finset ℕ) ⊆ (range T.nP).filter (fun i ↦ T.sp sq i) := by
          intro i hi; rcases mem_insert.1 hi with rfl | hi'
          · exact mem_filter.2 ⟨mem_range.2 (by omega), b⟩
          · rw [mem_singleton.1 hi']; exact mem_filter.2 ⟨mem_range.2 (by omega), hsp_sq6⟩
        have hle := card_le_card hsub; rw [card_pair (by decide)] at hle
        simp only [LRTemplate.singPairCount_eq_card] at hsq_counts; omega
    obtain ⟨s₁, hs₁_f⟩ := card_pos.1 (by
      simp only [LRTemplate.singSingCount_eq_card] at hsq_counts; omega :
      0 < (univ.filter (fun s' : Fin T.nS ↦ T.singEdge sq s')).card)
    have hse_sq_s1 : T.singEdge sq s₁ = true := (mem_filter.1 hs₁_f).2
    have hs1_ne_sq : s₁ ≠ sq := fun e ↦ by rw [e, T.singEdge_irrefl] at hse_sq_s1; cases hse_sq_s1
    have hs1_uniq : ∀ s', T.singEdge sq s' = true → s' = s₁ := fun s' hs' ↦ by
      by_contra hne
      have hsub : ({s₁, s'} : Finset (Fin T.nS)) ⊆ univ.filter (fun t ↦ T.singEdge sq t) := by
        intro t ht; rcases mem_insert.1 ht with rfl | ht'
        · exact hs₁_f
        · rw [mem_singleton.1 ht']; exact mem_filter.2 ⟨mem_univ _, hs'⟩
      have hle := card_le_card hsub; rw [card_pair (Ne.symm hne)] at hle
      simp only [LRTemplate.singSingCount_eq_card] at hsq_counts; omega
    -- Balance of `M_1` wrt `{s'}` (`s' ≠ sq`) at `E.q - 1` gives `sp s' 1 = singEdge sq s'`!
    have hsp_p1_iff : ∀ s' : Fin T.nS, s' ≠ sq → T.sp s' 1 = T.singEdge sq s' := by
      intro s' hne
      have hM1_q : M1 ∈ colorPartition T.toGraph E.q := by
        rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp [show E.c - 1 = 1 by omega, M1])
      have hs'_q1 : T.singSet s' ∈ colorPartition T.toGraph (E.q - 1) := by
        rw [E.partition_q_pred]
        exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
          mem_image.2 ⟨s', mem_filter.2 ⟨mem_univ s',
            fun e ↦ hne (Option.some.inj (hsq.symm.trans e)).symm⟩, rfl⟩
      have hbal := isBalancedWrt_of_mem_succ
        (show M1 ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
          rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hs'_q1
      have he := eq_of_isBalancedWrt_of_subsets hbal subset_union_left subset_union_right
        (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s').1
        (T.classDeg_singSet_singSet ha2 hab sq s')
      cases b1 : T.sp s' 1 <;> cases b2 : T.singEdge sq s' <;> simp [b1, b2] at he ⊢
    have hsp_s1_1 : T.sp s₁ 1 = true := (hsp_p1_iff s₁ hs1_ne_sq).trans hse_sq_s1
    have hsp_s1_4 : T.sp s₁ 4 = false := by
      cases b : T.sp s₁ 4
      · rfl
      · exfalso
        have hsub : ({1, 4} : Finset ℕ) ⊆ (range T.nP).filter (fun i ↦ T.sp s₁ i) := by
          intro i hi; rcases mem_insert.1 hi with rfl | hi'
          · exact mem_filter.2 ⟨mem_range.2 (by omega), hsp_s1_1⟩
          · rw [mem_singleton.1 hi']; exact mem_filter.2 ⟨mem_range.2 (by omega), b⟩
        have hle := card_le_card hsub; rw [card_pair (by decide)] at hle
        have hss1 : 1 ≤ T.singSingCount s₁ :=
          card_pos.2 ⟨sq, mem_filter.2 ⟨mem_univ _, (T.singEdge_symm _ _).trans hse_sq_s1⟩⟩
        have hd_s1 := T.degree_sing_eq ha2 hab s₁; have := hmax (.inr s₁)
        simp only [LRTemplate.singPairCount_eq_card] at hd_s1; omega
    have hspc1_1 : T.spCount 1 = 1 := by
      have f1 : univ.filter (fun s : Fin T.nS ↦ T.sp s 1) = {s₁} :=
        eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp_s1_1⟩, fun s hs ↦ by
          by_cases he : s = sq
          · subst he; simp [hsp_sq1] at hs
          · exact hs1_uniq s ((hsp_p1_iff s he).symm.trans (mem_filter.1 hs).2)⟩
      simp only [LRTemplate.spCount_eq_card]; rw [f1, card_singleton]
    have hi1 : T.intr 1 = false := by
      obtain ⟨x₁, hx₁⟩ := T.pSet_nonempty (m := 1) (by omega)
      have hd1 := (hD0_deg3 x₁ (mem_union_right _ (mem_union_left _ hx₁))).symm.trans
        (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₁)
      simp only [LRTemplate.pairDegVal_eq_sum] at hd1
      simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 1 + 1 < T.nP by omega, ↓reduceIte,
        show 1 ≠ T.a by omega, show 1 ≠ T.b by omega, or_self,
        hkc1_0, hspc1_1] at hd1
      cases b : T.intr 1 <;> simp [b] at hd1 ⊢
    have gM1_s1 : classDeg T.toGraph M1 (T.singSet s₁) = some 1 :=
      classDeg_union_left
        (by simpa [hsp_s1_1] using (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s₁).1)
        (by simpa [hse_sq_s1] using T.classDeg_singSet_singSet ha2 hab sq s₁)
    have gp4_s1 : classDeg T.toGraph (T.pSet 4) (T.singSet s₁) = some 0 := by
      simpa [hsp_s1_4] using (T.classDeg_pSet_singSet ha2 hab (i := 4) (by omega) s₁).1
    have gM1_D0 : classDeg T.toGraph M1 D₀ = some 0 := by
      have g1 : classDeg T.toGraph (T.pSet 1) M1 = some 0 := by
        simpa [hi1, hsp_sq1, M1] using classDeg_union_right (T.pSet_disjoint_singSet 1 sq)
          (T.classDeg_pSet_self ha2 hab (i := 1) (by omega))
          (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) sq).1
      have g2 : classDeg T.toGraph (T.singSet sq) M1 = some 0 := by
        simpa [hsp_sq1, M1] using classDeg_union_right (T.pSet_disjoint_singSet 1 sq)
          (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) sq).2
          (by rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left,
            degInto_singleton]; simp)
      have gM1_M1 : classDeg T.toGraph M1 M1 = some 0 := classDeg_union_left g1 g2
      simpa using classDeg_union_right hdisj_p4M1 hM1_p4_zero.1 gM1_M1
    have gM1_other_s : ∀ s' : Fin T.nS, s' ≠ sq → s' ≠ s₁ →
        classDeg T.toGraph M1 (T.singSet s') = some 0 := fun s' hnq hn1 ↦ by
      have hse_f : T.singEdge sq s' = false := by
        cases b : T.singEdge sq s'
        · rfl
        · exact absurd (hs1_uniq s' b) hn1
      have hsp_f : T.sp s' 1 = false := (hsp_p1_iff s' hnq).trans hse_f
      exact classDeg_union_left
        (by simpa [hsp_f] using (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s').1)
        (by simpa [hse_f] using T.classDeg_singSet_singSet ha2 hab sq s')
    have hCr_j2' : splitClass hT.isLR (j₀ - 2) hj2_lt = D₀ := by convert hCr_j2 using 2; omega
    have hsub_j2 : T.pSet 4 ⊆ splitClass hT.isLR (j₀ - 2) hj2_lt ∧
        M1 ⊆ splitClass hT.isLR (j₀ - 2) hj2_lt := by
      rw [hCr_j2']; exact ⟨subset_union_left, subset_union_right⟩
    have hu_s1 := isUnbalancedWrt_of_subsets hsub_j2.1 hsub_j2.2 gp4_s1 gM1_s1 (by decide)
    obtain ⟨B₂, hB₂_mem, hB₂_ne, _, hsp_j2, _, _⟩ :=
      exists_splitPair_partner hT.isLR (by omega : 0 < j₀ - 2) hj2_lt
        (hsing_mem_j2 s₁ hs1_ne_sq) hu_s1
    obtain ⟨_, d_p4, fd_p4⟩ := isBalancedWrt_iff.1
      (isBalancedWrt_of_mem_succ (hj2_add.symm ▸ hsp_j1'.mem_left) hB₂_mem)
    obtain ⟨_, d_M1, fd_M1⟩ := isBalancedWrt_iff.1
      (isBalancedWrt_of_mem_succ (hj2_add.symm ▸ hsp_j1'.mem_right) hB₂_mem)
    have heod := (equal_opposite_deg_diff hT.isLR (by omega : 0 < j₀ - 2) hj2_lt
      hsp_j2 (hj2_add.symm ▸ hsp_j1') gp4_s1
      (classDeg_eq_some_iff.2 ⟨T.pSet_nonempty (by omega), fd_p4⟩)
      gM1_s1 (classDeg_eq_some_iff.2 ⟨(singleton_nonempty _).mono subset_union_right, fd_M1⟩)).1
    -- Inspect `B₂ ∈ colorPartition (j₀ - 2) \ {{s₁}}`: either `B₂ = D₀` or `B₂ = {s₂}`!
    have hB2' := hB₂_mem; rw [hπ_j2, mem_insert] at hB2'
    rcases hB2' with rfl | hBe2
    · -- `B₂ = D₀` → `intr 4 = true`, `spCount 4 = 0`, `U₁ ∪ D₀ ∪ {s₁} = univ` → `sporadicDeg34 3`!
      have hd_M1_0 : d_M1 = 0 := by
        exact (fd_M1 (.inr sq) (mem_union_right _ (mem_singleton_self _))).symm.trans
          ((classDeg_eq_some_iff.1 gM1_D0).2 (.inr sq) (mem_union_right _ (mem_singleton_self _)))
      have hd_p4_1 : d_p4 = 1 := by omega
      have hi4 : T.intr 4 = true := by
        obtain ⟨x4, hx4⟩ := T.pSet_nonempty (m := 4) (by omega)
        have h1 := (fd_p4 x4 hx4).trans hd_p4_1
        rw [degInto_union hdisj_p4M1, (classDeg_eq_some_iff.1 hM1_p4_zero.2).2 x4 hx4,
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_self ha2 hab (i := 4) (by omega))).2 x4 hx4]
          at h1
        cases b : T.intr 4 <;> simp [b] at h1 ⊢
      have hspc4_0 : T.spCount 4 = 0 := by
        obtain ⟨x4, hx4⟩ := T.pSet_nonempty (m := 4) (by omega)
        have hd4 := (hD0_deg3 x4 (mem_union_left _ hx4)).symm.trans
          (T.degree_of_mem_pSet ha2 hab hb (by omega) hx4)
        simp only [LRTemplate.pairDegVal_eq_sum] at hd4
        simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 4 + 1 < T.nP by omega, ↓reduceIte,
          show 4 ≠ T.a by omega, show 4 ≠ T.b by omega, or_self,
          hi4, Bool.toNat_true, hkc4_0] at hd4
        omega
      -- `U₁` is disjoint from `{s₁} ∪ D₀`, so `deg(s₁) = deg(D₀) = 3`:
      have hd_s1_3 : T.toGraph.degree (.inr s₁) = 3 := by
        rcases isSplitPair_dichotomy hT.isLR (by omega)
            (by omega : j₀ - 2 < Fintype.card (LRVertex T)) hsp_j2 with
          ⟨_, huniv2, _⟩ | ⟨_, _, hsame2⟩
        · exfalso
          obtain ⟨x₀, hx₀⟩ := E.chainClass_nonempty (m := 0) (Nat.zero_le _)
          have hm : x₀ ∈ T.singSet s₁ ∪ D₀ := huniv2 ▸ mem_univ x₀
          rcases mem_union.1 hm with hs | hD
          · exact Finset.disjoint_left.1
              (disjoint_of_mem_colorPartition hU1_mem_j2 (hsing_mem_j2 s₁ hs1_ne_sq)
                (hsing_ne_U1 s₁).symm) (mem_union_right _ hx₀) hs
          · exact Finset.disjoint_left.1
              (disjoint_of_mem_colorPartition hU1_mem_j2 hD0_mem_j2 hD0_ne_U1.symm)
              (mem_union_right _ hx₀) hD
        · exact (hsame2 (.inr s₁) (mem_union_left _ (mem_singleton_self _)) (.inr sq)
            (mem_union_right _
              (mem_union_right _ (mem_union_right _ (mem_singleton_self _))))).trans hd3
      -- `S_all := U₁ ∪ D₀ ∪ {s₁}` is closed under adjacency → `S_all = univ` → `T.nS = 2`!
      let S_all := (U₁ ∪ D₀) ∪ T.singSet s₁
      have hS_univ : S_all = univ := by
        by_contra hne_u
        refine not_degInto_eq_degree_of_isLongRefinement hT.isLR
          ⟨.inr sq, mem_union_left _ (mem_union_right _ (mem_union_right _
            (mem_union_right _ (mem_singleton_self _))))⟩ hne_u fun v hv ↦ ?_
        change degInto T.toGraph ((U₁ ∪ D₀) ∪ T.singSet s₁) v = T.toGraph.degree v
        have hdisj_UD : Disjoint U₁ D₀ :=
          disjoint_of_mem_colorPartition hU1_mem_j2 hD0_mem_j2 hD0_ne_U1.symm
        have hdisj_UD_s1 : Disjoint (U₁ ∪ D₀) (T.singSet s₁) :=
          disjoint_union_left.2
            ⟨disjoint_of_mem_colorPartition hU1_mem_j2 (hsing_mem_j2 s₁ hs1_ne_sq)
               (hsing_ne_U1 s₁).symm,
             disjoint_of_mem_colorPartition hD0_mem_j2 (hsing_mem_j2 s₁ hs1_ne_sq)
               (hsing_ne_D0 s₁).symm⟩
        rcases mem_union.1 hv with hUD | hvs
        · rcases mem_union.1 hUD with hvU | hvD
          · have h4 := hU1_cl_UD v hvU
            have hge := degInto_mono (G := T.toGraph)
              (subset_union_left : U₁ ∪ D₀ ⊆ (U₁ ∪ D₀) ∪ T.singSet s₁) v
            have hle := degInto_le_degree (G := T.toGraph) ((U₁ ∪ D₀) ∪ T.singSet s₁) v
            rw [hdeg_U1 v hvU] at hle ⊢; omega
          · rw [hD0_deg3 v hvD, degInto_union hdisj_UD_s1, degInto_union hdisj_UD,
              (classDeg_eq_some_iff.1 gD0_U1).2 v hvD]
            rcases mem_union.1 hvD with hv4 | hvM
            · rw [fd_p4 v hv4, hd_p4_1, (classDeg_eq_some_iff.1 gp4_s1).2 v hv4]
            · rw [(classDeg_eq_some_iff.1 gM1_D0).2 v hvM, (classDeg_eq_some_iff.1 gM1_s1).2 v hvM]
        · rw [mem_singleton.1 hvs, hd_s1_3]
          have hge3 : 3 ≤ degInto T.toGraph ((U₁ ∪ D₀) ∪ T.singSet s₁) (.inr s₁) := by
            have g3 : classDeg T.toGraph (T.singSet s₁) M1 = some 3 := by
              simpa [hsp_s1_1, (T.singEdge_symm _ _).trans hse_sq_s1] using
                classDeg_union_right (T.pSet_disjoint_singSet 1 sq)
                  (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s₁).2
                  (T.classDeg_singSet_singSet ha2 hab s₁ sq)
            have h3 := (classDeg_eq_some_iff.1 g3).2 (.inr s₁) (mem_singleton_self _)
            have hm := degInto_mono (G := T.toGraph)
              (subset_union_right.trans (subset_union_right.trans subset_union_left) :
                M1 ⊆ (U₁ ∪ D₀) ∪ T.singSet s₁) (.inr s₁)
            omega
          have hle3 := (degInto_le_degree (G := T.toGraph) ((U₁ ∪ D₀) ∪ T.singSet s₁)
            (.inr s₁)).trans hd_s1_3.le
          omega
      have hnS2 : T.nS = 2 := by
        have hcard := congrArg Finset.card hS_univ
        rw [card_univ, T.card_vertex, hnP7] at hcard
        have hdisj_UD : Disjoint U₁ D₀ :=
          disjoint_of_mem_colorPartition hU1_mem_j2 hD0_mem_j2 hD0_ne_U1.symm
        have hdisj_UD_s1 : Disjoint (U₁ ∪ D₀) (T.singSet s₁) :=
          disjoint_union_left.2
            ⟨disjoint_of_mem_colorPartition hU1_mem_j2 (hsing_mem_j2 s₁ hs1_ne_sq)
               (hsing_ne_U1 s₁).symm,
             disjoint_of_mem_colorPartition hD0_mem_j2 (hsing_mem_j2 s₁ hs1_ne_sq)
               (hsing_ne_D0 s₁).symm⟩
        rw [card_union_of_disjoint hdisj_UD_s1, card_union_of_disjoint hdisj_UD,
          card_union_of_disjoint hdisj_c4B, E.chainClass_card (Nat.zero_le _),
          card_union_of_disjoint hdisj_p4M1, T.card_pSet (by omega),
          card_union_of_disjoint (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega),
          T.card_singSet, T.card_singSet] at hcard
        simp only [LRTemplate.c4_eq_union] at hcard
        rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
          T.card_pSet (by omega), T.card_pSet (by omega)] at hcard
        simp at hcard; omega
      -- Build singleton bijection `σ : Fin T.nS ≃ Fin 2` mapping `sq ↦ 0`, `s₁ ↦ 1`:
      let σ : Fin T.nS ≃ Fin 2 :=
        { toFun := fun s ↦ if s = sq then 0 else 1
          invFun := fun i ↦ if i = 0 then sq else s₁
          left_inv := fun s ↦ by
            by_cases h1 : s = sq
            · simp [h1]
            · have h2 : s = s₁ := by
                have hm : (.inr s : LRVertex T) ∈ S_all := hS_univ ▸ mem_univ _
                rcases mem_union.1 hm with hUD | hs
                · rcases mem_union.1 hUD with hU | hD
                  · exfalso
                    rw [show U₁ = T.c4 0 ∪ (T.pSet 0 ∪ T.c4 1) by simp [U₁, hchain0]] at hU
                    have hnp : ∀ m, (.inr s : LRVertex T) ∉ T.pSet m := fun m hm' ↦ by
                      simp only [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at hm'
                      split_ifs at hm' <;> simp at hm'
                    simp only [LRTemplate.c4_eq_union, mem_union, hnp, or_self] at hU
                  · rcases mem_union.1 hD with h4 | hM1
                    · simp only [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at h4
                      split_ifs at h4 <;> simp at h4
                    · rcases mem_union.1 hM1 with hp1 | hsq'
                      · simp only [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at hp1
                        split_ifs at hp1 <;> simp at hp1
                      · exact absurd (Sum.inr.inj (mem_singleton.1 hsq')) h1
                · exact Sum.inr.inj (mem_singleton.1 hs)
              simp [h2, hs1_ne_sq]
          right_inv := fun i ↦ by fin_cases i <;> simp [hs1_ne_sq] }
      refine IsClassifiedMax4.of_sporadic34 3 (by decide) ?_
      simp only [sporadicDeg34_eq_cases]
      exact T.iso_mkLRTemplate hnP7 ha3 hb5 σ
        (fun i hi ↦ by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp [hi0]
          · simp [hi1]
          · simp [(show T.a - 1 = 2 by omega) ▸ hia1]
          · simp [ha3 ▸ hi_ab.1]
          · simp [hi4]
          · simp [hb5 ▸ hi_ab.2]
          · simp [(show T.b + 1 = 6 by omega) ▸ hib1])
        (fun i hi j hj hcl ↦ by
          by_cases he : (i = 2 ∧ j = 6) ∨ (i = 6 ∧ j = 2)
          · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simpa using hk26
            · simpa using (T.k22_symm 6 2).trans hk26
          · have hkf : T.k22 i j = false := by
              rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
                rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact (hT.k22_zero_at_zero hmax j).1
              · exact (T.k22Count_eq_zero_iff 1).1 hkc1_0 j
              · cases b : T.k22 2 j
                · rfl
                · exact absurd (hT.k22_unique hmax b hk26) (by omega)
              · exact ha3 ▸ (hT.k22_zero_at_a hmax j).1
              · exact (T.k22Count_eq_zero_iff 4).1 hkc4_0 j
              · exact hb5 ▸ (hT.k22_zero_at_b_of_ell_pos hmax hell_pos j).1
              · cases b : T.k22 6 j
                · rfl
                · exact absurd (hT.k22_unique hmax b ((T.k22_symm 6 2).trans hk26)) (by omega)
            rw [hkf]; symm; rw [decide_eq_false_iff_not]; simp; omega)
        (fun s i hi ↦ by
          have hs_cases : s = sq ∨ s = s₁ := by
            by_cases h1 : s = sq
            · exact Or.inl h1
            · right; have := σ.left_inv s; simp [σ, h1] at this; exact this.symm
          rcases hs_cases with hs_eq | hs_eq
          · rw [hs_eq]
            have h0 : (σ sq).1 = 0 := by simp [σ]
            simp only [h0, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, true_and]
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · simp [hsp_sq0]
            · simp [hsp_sq1]
            · simp [hsp_sq2]
            · simp [hsp_sq35.1]
            · simp [hsp_sq4]
            · simp [hsp_sq35.2]
            · simp [hsp_sq6]
          · rw [hs_eq]
            have h1 : (σ s₁).1 = 1 := by simp [σ, hs1_ne_sq]
            simp only [h1, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, true_and]
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · simp [(T.spCount_eq_zero_iff 0).1 hspc0 s₁]
            · simp [hsp_s1_1]
            · simp [(T.spCount_eq_zero_iff 2).1 (show T.a - 1 = 2 by omega ▸ hspca1) s₁]
            · simp [(T.spCount_eq_zero_iff 3).1 (ha3 ▸ hsp_ab_0.1) s₁]
            · simp [hsp_s1_4]
            · simp [(T.spCount_eq_zero_iff 5).1 (hb5 ▸ hsp_ab_0.2) s₁]
            · simp [(show T.b + 1 = 6 by omega) ▸
                hsp_b1_singAtQ s₁ (fun e ↦ hs1_ne_sq (Option.some.inj (hsq.symm.trans e)).symm)])
        (fun t₁ t₂ hne ↦ by
          have ht12 : (t₁ = sq ∧ t₂ = s₁) ∨ (t₁ = s₁ ∧ t₂ = sq) := by
            have c1 : t₁ = sq ∨ t₁ = s₁ := by
              by_cases h : t₁ = sq
              · exact Or.inl h
              · right; have := σ.left_inv t₁; simp [σ, h] at this; exact this.symm
            have c2 : t₂ = sq ∨ t₂ = s₁ := by
              by_cases h : t₂ = sq
              · exact Or.inl h
              · right; have := σ.left_inv t₂; simp [σ, h] at this; exact this.symm
            rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2
            · exact absurd (h1.trans h2.symm) hne
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h2⟩
            · exact absurd (h1.trans h2.symm) hne
          rcases ht12 with ⟨ht1', ht2'⟩ | ⟨ht1', ht2'⟩
          · rw [ht1', ht2']; simp [σ, hs1_ne_sq, hse_sq_s1]
          · rw [ht1', ht2']; simp [σ, hs1_ne_sq, (T.singEdge_symm s₁ sq).trans hse_sq_s1])
    · -- `B₂ ≠ D₀`: must be a singleton `{s₂}` (`s₂ ∈ E.singAtQ \ {s₁}`)!
      exfalso
      have hB1' := (mem_erase.1 (mem_erase.1 hBe2).2).2
      rw [hπ_j1, mem_insert] at hB1'
      rcases hB1' with rfl | hBe1
      · -- `B₂ = U₁`: `d_p4 = 2 = d_M1`, contradicting `heod`!
        obtain ⟨x4, hx4⟩ := T.pSet_nonempty (m := 4) (by omega)
        have e1 := (fd_p4 x4 hx4).symm.trans ((classDeg_eq_some_iff.1 gp4_U1).2 x4 hx4)
        have e2 := (fd_M1 (.inr sq) (mem_union_right _ (mem_singleton_self _))).symm.trans
          ((classDeg_eq_some_iff.1 gM1_U1).2 (.inr sq) (mem_union_right _ (mem_singleton_self _)))
        omega
      · have hB0' := (mem_erase.1 (mem_erase.1 hBe1).2).2
        rw [hπ_j0, hlp0, Iic_zero, image_singleton] at hB0'
        simp only [hb2, ↓reduceIte, ha3, StandardEndData.mt_eq_cases, hsq, show E.c - 1 =
          1 by omega,
          mem_union, mem_singleton] at hB0'
        rcases hB0' with (((hSing | rfl) | rfl) | rfl) | hM1_eq
        · obtain ⟨s₂, hs₂_f, rfl⟩ := mem_image.1 hSing
          have hs2_ne_sq : s₂ ≠ sq :=
            fun e ↦ (mem_filter.1 hs₂_f).2 (e ▸ hsq)
          have hs2_ne_s1 : s₂ ≠ s₁ := fun e ↦ hB₂_ne (e ▸ rfl)
          have hd_M1_0 : d_M1 = 0 :=
            (fd_M1 (.inr sq) (mem_union_right _ (mem_singleton_self _))).symm.trans
              ((classDeg_eq_some_iff.1 (gM1_other_s s₂ hs2_ne_sq hs2_ne_s1)).2
                (.inr sq) (mem_union_right _ (mem_singleton_self _)))
          have hd_p4_1 : d_p4 = 1 := by omega
          have hsp_s2_4 : T.sp s₂ 4 = true := by
            obtain ⟨x4, hx4⟩ := T.pSet_nonempty (m := 4) (by omega)
            have e := (fd_p4 x4 hx4).symm.trans
              ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (by omega) s₂).1).2 x4 hx4)
            cases b : T.sp s₂ 4 <;> simp [b, hd_p4_1] at e ⊢
          have hspc4_1 : T.spCount 4 = 1 ∧ T.intr 4 = false := by
            obtain ⟨x4, hx4⟩ := T.pSet_nonempty (m := 4) (by omega)
            have hd4 := (hD0_deg3 x4 (mem_union_left _ hx4)).symm.trans
              (T.degree_of_mem_pSet ha2 hab hb (by omega) hx4)
            have hge1 := (T.one_le_spCount_of_sp hsp_s2_4).1
            simp only [LRTemplate.pairDegVal_eq_sum] at hd4
            simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 4 + 1 < T.nP by omega, ↓reduceIte,
              show 4 ≠ T.a by omega, show 4 ≠ T.b by omega, or_self, hkc4_0] at hd4
            exact ⟨by omega, by cases b : T.intr 4 <;> simp [b] at hd4 ⊢; omega⟩
          -- For every `s' ∉ {sq, s₁, s₂}`: `s'` has `0` edges to ALL pairs `0..6` and `0` to `sq`!
          have hsp_fresh_zero : ∀ s' : Fin T.nS, s' ≠ sq → s' ≠ s₁ → s' ≠ s₂ →
              T.singPairCount s' = 0 ∧ T.singEdge sq s' = false := fun s' hnq hn1 hn2 ↦ by
            have hse_f : T.singEdge sq s' = false := by
              cases b : T.singEdge sq s'
              · rfl
              · exact absurd (hs1_uniq s' b) hn1
            refine ⟨(T.singPairCount_eq_zero_iff s').2 fun i ↦ ?_, hse_f⟩
            by_cases hi : i < 7
            · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
                rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact (T.spCount_eq_zero_iff 0).1 hspc0 s'
              · exact (hsp_p1_iff s' hnq).trans hse_f
              · exact (T.spCount_eq_zero_iff 2).1 ((show T.a - 1 = 2 by omega) ▸ hspca1) s'
              · exact (T.spCount_eq_zero_iff 3).1 (ha3 ▸ hsp_ab_0.1) s'
              · cases b : T.sp s' 4
                · rfl
                · exfalso
                  have hsub : ({s₂, s'} : Finset (Fin T.nS)) ⊆ univ.filter (fun t ↦ T.sp t 4) := by
                    intro t ht; rcases mem_insert.1 ht with rfl | ht'
                    · exact mem_filter.2 ⟨mem_univ _, hsp_s2_4⟩
                    · rw [mem_singleton.1 ht']; exact mem_filter.2 ⟨mem_univ _, b⟩
                  have hle := card_le_card hsub; rw [card_pair hn2.symm] at hle
                  simp only [LRTemplate.spCount_eq_card] at hspc4_1; omega
              · exact (T.spCount_eq_zero_iff 5).1 (hb5 ▸ hsp_ab_0.2) s'
              · exact (show T.b + 1 = 6 by omega) ▸
                  hsp_b1_singAtQ s' (fun e ↦ hnq (Option.some.inj (hsq.symm.trans e)).symm)
            · simp [LRTemplate.sp_eq_dite, show ¬ (i < T.nP) by omega]
          -- `s₁, s₂` have `singPairCount = 1`, `degInto D₀`: `3` for `s₁`, `2` for `s₂`!
          have hs1_spc1 : T.singPairCount s₁ = 1 := by
            have f : (range T.nP).filter (fun i ↦ T.sp s₁ i) = {1} := by
              ext i; simp only [mem_filter, mem_range, mem_singleton]
              refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_s1_1⟩⟩
              rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
                rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · rw [(T.spCount_eq_zero_iff 0).1 hspc0 s₁] at hs; cases hs
              · rfl
              · rw [(T.spCount_eq_zero_iff 2).1 (show T.a - 1 = 2 by omega ▸ hspca1) s₁] at hs
                cases hs
              · rw [(T.spCount_eq_zero_iff 3).1 (ha3 ▸ hsp_ab_0.1) s₁] at hs; cases hs
              · rw [hsp_s1_4] at hs; cases hs
              · rw [(T.spCount_eq_zero_iff 5).1 (hb5 ▸ hsp_ab_0.2) s₁] at hs; cases hs
              · have h6 := hsp_b1_singAtQ s₁
                  (fun e ↦ hs1_ne_sq (Option.some.inj (hsq.symm.trans e)).symm)
                rw [show T.b + 1 = 6 by omega] at h6; rw [h6] at hs; cases hs
            simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
          have hs2_spc1 : T.singPairCount s₂ = 1 := by
            have f : (range T.nP).filter (fun i ↦ T.sp s₂ i) = {4} := by
              ext i; simp only [mem_filter, mem_range, mem_singleton]
              refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_s2_4⟩⟩
              rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
                rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · rw [(T.spCount_eq_zero_iff 0).1 hspc0 s₂] at hs; cases hs
              · have hse_f : T.singEdge sq s₂ = false := by
                  cases b : T.singEdge sq s₂
                  · rfl
                  · exact absurd (hs1_uniq s₂ b) hs2_ne_s1
                rw [(hsp_p1_iff s₂ hs2_ne_sq).trans hse_f] at hs; cases hs
              · rw [(T.spCount_eq_zero_iff 2).1 (show T.a - 1 = 2 by omega ▸ hspca1) s₂] at hs
                cases hs
              · rw [(T.spCount_eq_zero_iff 3).1 (ha3 ▸ hsp_ab_0.1) s₂] at hs; cases hs
              · rfl
              · rw [(T.spCount_eq_zero_iff 5).1 (hb5 ▸ hsp_ab_0.2) s₂] at hs; cases hs
              · have h6 := hsp_b1_singAtQ s₂
                  (fun e ↦ hs2_ne_sq (Option.some.inj (hsq.symm.trans e)).symm)
                rw [show T.b + 1 = 6 by omega] at h6; rw [h6] at hs; cases hs
            simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
          have hs1_D0_3 : degInto T.toGraph D₀ (.inr s₁) = 3 := by
            rw [degInto_union hdisj_p4M1, degInto_union (T.pSet_disjoint_singSet 1 sq)]
            have e4 := (classDeg_eq_some_iff.1
              (T.classDeg_pSet_singSet ha2 hab (i := 4) (by omega) s₁).2).2
              (.inr s₁) (mem_singleton_self _)
            have e1 := (classDeg_eq_some_iff.1
              (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s₁).2).2
              (.inr s₁) (mem_singleton_self _)
            have esq := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₁ sq)).2
              (.inr s₁) (mem_singleton_self _)
            rw [e4, e1, esq, hsp_s1_4, hsp_s1_1, (T.singEdge_symm s₁ sq).trans hse_sq_s1]; rfl
          have hs2_D0_2 : degInto T.toGraph D₀ (.inr s₂) = 2 := by
            rw [degInto_union hdisj_p4M1, degInto_union (T.pSet_disjoint_singSet 1 sq)]
            have hse_f : T.singEdge sq s₂ = false := by
              cases b : T.singEdge sq s₂
              · rfl
              · exact absurd (hs1_uniq s₂ b) hs2_ne_s1
            have e4 := (classDeg_eq_some_iff.1
              (T.classDeg_pSet_singSet ha2 hab (i := 4) (by omega) s₂).2).2
              (.inr s₂) (mem_singleton_self _)
            have e1 := (classDeg_eq_some_iff.1
              (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s₂).2).2
              (.inr s₂) (mem_singleton_self _)
            have esq := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₂ sq)).2
              (.inr s₂) (mem_singleton_self _)
            rw [e4, e1, esq, hsp_s2_4, (hsp_p1_iff s₂ hs2_ne_sq).trans hse_f,
              (T.singEdge_symm s₂ sq).trans hse_f]; rfl
          -- `IsSplitPair (j₀ - 2) {s₁} {s₂}` with `U₁` disjoint → `2 ≤ j₀ - 2` and `deg(s₁) =
          -- deg(s₂)`!
          obtain ⟨hj2_ge2, _, hsame_s12⟩ : 2 ≤ j₀ - 2 ∧ _ ∧
              ∀ x ∈ T.singSet s₁ ∪ T.singSet s₂, ∀ y ∈ T.singSet s₁ ∪ T.singSet s₂,
                T.toGraph.degree x = T.toGraph.degree y := by
            rcases isSplitPair_dichotomy hT.isLR (by omega)
                (by omega : j₀ - 2 < Fintype.card (LRVertex T)) hsp_j2 with
              ⟨_, huniv2, _⟩ | h
            · exfalso
              obtain ⟨x₀, hx₀⟩ := T.pSet_nonempty (m := 0) (by omega)
              obtain ⟨β, rfl⟩ := (T.mem_pSet_iff (by omega)).1 hx₀
              have hm : (.inl (⟨0, by omega⟩, β) : LRVertex T) ∈ T.singSet s₁ ∪ T.singSet s₂ :=
                huniv2 ▸ mem_univ _
              rcases mem_union.1 hm with h1 | h2
              · simp [LRTemplate.singSet_eq_singleton] at h1
              · simp [LRTemplate.singSet_eq_singleton] at h2
            · exact h
          have hj3_lt : (j₀ - 3) + 1 < Fintype.card (LRVertex T) := by omega
          have hj3_add : (j₀ - 3) + 1 = j₀ - 2 := by omega
          obtain ⟨_, _, _, hCr_j3, hπ_j3⟩ :=
            splitClass_eq_union_of_isSplitPair hT.isLR hj3_lt (hj3_add.symm ▸ hsp_j2)
          rw [Nat.add_sub_cancel, hj3_add] at hπ_j3
          have hCr_j3' : splitClass hT.isLR (j₀ - 3) hj3_lt = T.singSet s₁ ∪ T.singSet s₂ := by
            convert hCr_j3 using 2; omega
          have hD0_mem_j3 : D₀ ∈ colorPartition T.toGraph (j₀ - 3) := by
            rw [hπ_j3]
            exact mem_insert_of_mem (mem_erase.2 ⟨(hsing_ne_D0 s₂).symm,
              mem_erase.2 ⟨(hsing_ne_D0 s₁).symm, hD0_mem_j2⟩⟩)
          have hU1_mem_j3 : U₁ ∈ colorPartition T.toGraph (j₀ - 3) := by
            rw [hπ_j3]
            exact mem_insert_of_mem (mem_erase.2 ⟨(hsing_ne_U1 s₂).symm,
              mem_erase.2 ⟨(hsing_ne_U1 s₁).symm, hU1_mem_j2⟩⟩)
          have hu_D0_j3 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 3) hj3_lt) D₀ := by
            rw [hCr_j3']
            exact isUnbalancedWrt_iff.2 ⟨.inr s₁, mem_union_left _ (mem_singleton_self _),
              .inr s₂, mem_union_right _ (mem_singleton_self _), by omega⟩
          obtain ⟨B₃, hB₃_mem, hB₃_ne, _, hsp_j3, _, _⟩ :=
            exists_splitPair_partner hT.isLR (by omega : 0 < j₀ - 3) hj3_lt hD0_mem_j3 hu_D0_j3
          obtain ⟨_, d_s1, fd_s1⟩ := isBalancedWrt_iff.1
            (isBalancedWrt_of_mem_succ (hj3_add.symm ▸ hsp_j2.mem_left) hB₃_mem)
          obtain ⟨_, d_s2, fd_s2⟩ := isBalancedWrt_iff.1
            (isBalancedWrt_of_mem_succ (hj3_add.symm ▸ hsp_j2.mem_right) hB₃_mem)
          have heod3 := (equal_opposite_deg_diff hT.isLR (by omega : 0 < j₀ - 3) hj3_lt
            hsp_j3 (hj3_add.symm ▸ hsp_j2)
            (classDeg_eq_some_iff.2 ⟨singleton_nonempty _, fun x hx ↦ by
              rw [mem_singleton.1 hx, hs1_D0_3]⟩)
            (classDeg_eq_some_iff.2 ⟨singleton_nonempty _, fd_s1⟩)
            (classDeg_eq_some_iff.2 ⟨singleton_nonempty _, fun x hx ↦ by
              rw [mem_singleton.1 hx, hs2_D0_2]⟩)
            (classDeg_eq_some_iff.2 ⟨singleton_nonempty _, fd_s2⟩)).1
          -- `d_s2 = d_s1 + 1`, so `B₃` must be a fresh singleton `{s₃}` (`s₃ ∉ {sq, s₁, s₂}`)!
          have hB3_sing : ∃ s₃ : Fin T.nS, B₃ = T.singSet s₃ ∧ s₃ ≠ sq ∧ s₃ ≠ s₁ ∧ s₃ ≠ s₂ ∧
              T.singEdge s₂ s₃ = true ∧ T.singEdge s₁ s₃ = false := by
            have hB3' := hB₃_mem; rw [hπ_j3, mem_insert] at hB3'
            rcases hB3' with rfl | hBe3
            · -- `B₃ = {s₁, s₂}`: `degInto` is symmetric (`singEdge s₁ s₂`)!
              have e1 : degInto T.toGraph (T.singSet s₁ ∪ T.singSet s₂) (.inr s₁) =
                  (T.singEdge s₁ s₂).toNat := by
                rw [degInto_union (by simp [LRTemplate.singSet_eq_singleton, hs2_ne_s1.symm]),
                  LRTemplate.singSet_eq_singleton, degInto_singleton,
                    LRTemplate.singSet_eq_singleton, degInto_singleton]
                simp [T.toGraph_adj_iff ha2 hab, LRTemplate.adjBool_eq_match]
                cases T.singEdge s₁ s₂ <;> rfl
              have e2 : degInto T.toGraph (T.singSet s₁ ∪ T.singSet s₂) (.inr s₂) =
                  (T.singEdge s₁ s₂).toNat := by
                rw [degInto_union (by simp [LRTemplate.singSet_eq_singleton, hs2_ne_s1.symm]),
                  LRTemplate.singSet_eq_singleton, degInto_singleton,
                    LRTemplate.singSet_eq_singleton, degInto_singleton]
                simp [T.toGraph_adj_iff ha2 hab, LRTemplate.adjBool_eq_match, T.singEdge_symm]
                cases T.singEdge s₁ s₂ <;> rfl
              have := fd_s1 (.inr s₁) (mem_singleton_self _)
              have := fd_s2 (.inr s₂) (mem_singleton_self _); omega
            · have hB2'' := (mem_erase.1 (mem_erase.1 hBe3).2).2
              rw [hπ_j2, mem_insert] at hB2''
              rcases hB2'' with rfl | hBe2'
              · exact absurd rfl hB₃_ne
              · have hB1'' := (mem_erase.1 (mem_erase.1 hBe2').2).2
                rw [hπ_j1, mem_insert] at hB1''
                rcases hB1'' with rfl | hBe1'
                · -- `B₃ = U₁`: both `s₁, s₂` have `0` edges to `U₁` (`hU1_cl_UD`)!
                  have hz : ∀ s, s ≠ sq → degInto T.toGraph U₁ (.inr s) = 0 := fun s hnq ↦ by
                    have hsub : T.singSet s ⊆ univ := subset_univ _
                    have h0 : degInto T.toGraph (T.singSet s) = fun _ ↦ _ := rfl
                    by_contra hne0
                    obtain ⟨w, hw⟩ := card_pos.1 (Nat.pos_of_ne_zero hne0)
                    have hwu : w ∈ U₁ := (mem_inter.1 hw).2
                    have hadj : T.toGraph.Adj w (.inr s) :=
                      ((T.toGraph.mem_neighborFinset _ _).1 (mem_inter.1 hw).1).symm
                    have hmem := (adj_mem_and_degInto_zero_of_degInto_eq_degree
                      ((hU1_cl_UD w hwu).trans (hdeg_U1 w hwu).symm)).1 (.inr s) hadj
                    rcases mem_union.1 hmem with hU | hD
                    · exact Finset.disjoint_left.1
                        (disjoint_of_mem_colorPartition hU1_mem_j2 (hsing_mem_j2 s hnq)
                          (hsing_ne_U1 s).symm) hU (mem_singleton_self _)
                    · exact Finset.disjoint_left.1
                        (disjoint_of_mem_colorPartition hD0_mem_j2 (hsing_mem_j2 s hnq)
                          (hsing_ne_D0 s).symm) hD (mem_singleton_self _)
                  have := fd_s1 (.inr s₁) (mem_singleton_self _)
                  have := fd_s2 (.inr s₂) (mem_singleton_self _)
                  rw [hz s₁ hs1_ne_sq] at *; rw [hz s₂ hs2_ne_sq] at *; omega
                · have hB0'' := (mem_erase.1 (mem_erase.1 hBe1').2).2
                  rw [hπ_j0, hlp0, Iic_zero, image_singleton] at hB0''
                  simp only [hb2, ↓reduceIte, ha3, StandardEndData.mt_eq_cases, hsq,
                    show E.c - 1 = 1 by omega, mem_union, mem_singleton] at hB0''
                  rcases hB0'' with (((hSing' | rfl) | rfl) | rfl) | hM1_eq'
                  · obtain ⟨s₃, hs₃_f, rfl⟩ := mem_image.1 hSing'
                    have hs3_nq : s₃ ≠ sq := fun e ↦ (mem_filter.1 hs₃_f).2 (e ▸ hsq)
                    have hs3_n1 : s₃ ≠ s₁ := fun e ↦ (mem_erase.1 (mem_erase.1 hBe3).2).1 (e ▸ rfl)
                    have hs3_n2 : s₃ ≠ s₂ := fun e ↦ (mem_erase.1 hBe3).1 (e ▸ rfl)
                    have e1 := (fd_s1 (.inr s₁) (mem_singleton_self _)).symm.trans
                      ((classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₁ s₃)).2
                        (.inr s₁) (mem_singleton_self _))
                    have e2 := (fd_s2 (.inr s₂) (mem_singleton_self _)).symm.trans
                      ((classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₂ s₃)).2
                        (.inr s₂) (mem_singleton_self _))
                    have h23 : T.singEdge s₂ s₃ = true := by
                      cases b1 : T.singEdge s₁ s₃ <;> cases b2 : T.singEdge s₂ s₃ <;>
                        simp [b1, b2] at e1 e2 ⊢ <;> omega
                    have h13 : T.singEdge s₁ s₃ = false := by
                      cases b1 : T.singEdge s₁ s₃ <;> simp [b1, h23] at e1 e2 ⊢; omega
                    exact ⟨s₃, rfl, hs3_nq, hs3_n1, hs3_n2, h23, h13⟩
                  · exact absurd rfl (mem_erase.1 (mem_erase.1 hBe1').2).1
                  · exact absurd rfl (mem_erase.1 hBe1').1
                  · exact absurd rfl (mem_erase.1 (mem_erase.1 hBe2').2).1
                  · exact absurd (by simpa [M1] using hM1_eq') (mem_erase.1 hBe2').1
          obtain ⟨s₃, rfl, hs3_nq, hs3_n1, hs3_n2, hse23, hse13⟩ := hB3_sing
          -- `IsSplitPair (j₀ - 3) D₀ {s₃}` with `U₁` disjoint → `2 ≤ j₀ - 3` and `deg(s₃) = 3`!
          have hdeg_s3_3 : 2 ≤ j₀ - 3 ∧ T.toGraph.degree (.inr s₃) = 3 := by
            rcases isSplitPair_dichotomy hT.isLR (by omega)
                (by omega : j₀ - 3 < Fintype.card (LRVertex T)) hsp_j3 with
              ⟨_, huniv3, _⟩ | ⟨hj3_ge2, _, hsame3⟩
            · exfalso
              obtain ⟨x₀, hx₀⟩ := E.chainClass_nonempty (m := 0) (Nat.zero_le _)
              have hm : x₀ ∈ D₀ ∪ T.singSet s₃ := huniv3 ▸ mem_univ x₀
              rcases mem_union.1 hm with hD | hs3
              · exact Finset.disjoint_left.1
                  (disjoint_of_mem_colorPartition hU1_mem_j3 hD0_mem_j3 hD0_ne_U1.symm)
                  (mem_union_right _ hx₀) hD
              · exact Finset.disjoint_left.1
                  (disjoint_of_mem_colorPartition hU1_mem_j3 hB₃_mem (hsing_ne_U1 s₃).symm)
                  (mem_union_right _ hx₀) hs3
            · exact ⟨hj3_ge2, (hsame3 (.inr s₃) (mem_union_right _ (mem_singleton_self _))
                (.inr sq) (mem_union_left _ (mem_union_right _
                  (mem_union_right _ (mem_singleton_self _))))).trans hd3⟩
          -- `singPairCount s₃ = 0`, `singEdge s₃ sq = false`, `singEdge s₃ s₁ = false`,
          -- `singEdge s₃ s₂ = true`, so `deg(s₃) = 3` forces TWO other singletons `s₄ ≠ s₅`!
          obtain ⟨hspc_s3_0, hse_sq_s3⟩ := hsp_fresh_zero s₃ hs3_nq hs3_n1 hs3_n2
          have hss_s3_3 : T.singSingCount s₃ = 3 := by
            have := T.degree_sing_eq ha2 hab s₃; omega
          have hcard_other : 2 ≤
            ((univ.filter (fun s' : Fin T.nS ↦ T.singEdge s₃ s')).erase s₂).card := by
            have hm2 : s₂ ∈ univ.filter (fun s' : Fin T.nS ↦ T.singEdge s₃ s') :=
              mem_filter.2 ⟨mem_univ _, (T.singEdge_symm _ _).trans hse23⟩
            rw [card_erase_of_mem hm2]
            simp only [LRTemplate.singSingCount_eq_card] at hss_s3_3; omega
          obtain ⟨s₄, s₅, hs₄, hs₅, hs45⟩ := one_lt_card_iff.1
            (by omega : 1 < ((univ.filter (fun s' : Fin T.nS ↦ T.singEdge s₃ s')).erase s₂).card)
          have hf4 : s₄ ≠ s₂ ∧ T.singEdge s₃ s₄ = true :=
            ⟨(mem_erase.1 hs₄).1, (mem_filter.1 (mem_erase.1 hs₄).2).2⟩
          have hf5 : s₅ ≠ s₂ ∧ T.singEdge s₃ s₅ = true :=
            ⟨(mem_erase.1 hs₅).1, (mem_filter.1 (mem_erase.1 hs₅).2).2⟩
          have hnot_old : ∀ s', s' ≠ s₂ → T.singEdge s₃ s' = true →
              s' ≠ sq ∧ s' ≠ s₁ ∧ s' ≠ s₂ ∧ s' ≠ s₃ := fun s' hn2 hse ↦
            ⟨fun e ↦ (by rw [e, T.singEdge_symm, hse_sq_s3] at hse; cases hse),
             fun e ↦ (by rw [e, T.singEdge_symm, hse13] at hse; cases hse), hn2,
             fun e ↦ by rw [e, T.singEdge_irrefl] at hse; cases hse⟩
          -- At `j₀ - 4 ≥ 1`, `splitClass (j₀ - 4) = D₀ ∪ {s₃}` is unbalanced wrt `U₁`, `{s₄}`,
          -- `{s₅}`!
          have hj4_lt : (j₀ - 4) + 1 < Fintype.card (LRVertex T) := by omega
          have hj4_add : (j₀ - 4) + 1 = j₀ - 3 := by omega
          obtain ⟨_, _, _, hCr_j4, hπ_j4⟩ :=
            splitClass_eq_union_of_isSplitPair hT.isLR hj4_lt (hj4_add.symm ▸ hsp_j3)
          rw [Nat.add_sub_cancel, hj4_add] at hπ_j4
          have hU1_mem_j4 : U₁ ∈ colorPartition T.toGraph (j₀ - 4) := by
            rw [hπ_j4]
            exact mem_insert_of_mem (mem_erase.2 ⟨(hsing_ne_U1 s₃).symm,
              mem_erase.2 ⟨hD0_ne_U1.symm, hU1_mem_j3⟩⟩)
          have hsing_mem_j4 : ∀ s', s' ≠ sq → s' ≠ s₁ → s' ≠ s₂ → s' ≠ s₃ →
              T.singSet s' ∈ colorPartition T.toGraph (j₀ - 4) := fun s' hq h1 h2 h3 ↦ by
            rw [hπ_j4]
            exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ h3 (T.singSet_inj e),
              mem_erase.2 ⟨hsing_ne_D0 s', by
                rw [hπ_j3]
                exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ h2 (T.singSet_inj e),
                  mem_erase.2 ⟨fun e ↦ h1 (T.singSet_inj e), hsing_mem_j2 s' hq⟩⟩)⟩⟩)
          have hs3_U1_0 : degInto T.toGraph U₁ (.inr s₃) = 0 := by
            by_contra hne0
            obtain ⟨w, hw⟩ := card_pos.1 (Nat.pos_of_ne_zero hne0)
            have hwu : w ∈ U₁ := (mem_inter.1 hw).2
            have hadj : T.toGraph.Adj w (.inr s₃) :=
              ((T.toGraph.mem_neighborFinset _ _).1 (mem_inter.1 hw).1).symm
            have hmem := (adj_mem_and_degInto_zero_of_degInto_eq_degree
              ((hU1_cl_UD w hwu).trans (hdeg_U1 w hwu).symm)).1 (.inr s₃) hadj
            rcases mem_union.1 hmem with hU | hD
            · exact Finset.disjoint_left.1
                (disjoint_of_mem_colorPartition hU1_mem_j2 (hsing_mem_j2 s₃ hs3_nq)
                  (hsing_ne_U1 s₃).symm) hU (mem_singleton_self _)
            · exact Finset.disjoint_left.1
                (disjoint_of_mem_colorPartition hD0_mem_j2 (hsing_mem_j2 s₃ hs3_nq)
                  (hsing_ne_D0 s₃).symm) hD (mem_singleton_self _)
          have hsq_sf_0 : ∀ s', s' ≠ sq → s' ≠ s₁ → s' ≠ s₂ →
              degInto T.toGraph (T.singSet s') (.inr sq) = 0 := fun s' hq h1 h2 ↦ by
            rw [LRTemplate.singSet_eq_singleton, degInto_singleton]
            simp [T.toGraph_adj_iff ha2 hab, LRTemplate.adjBool_eq_match,
              (hsp_fresh_zero s' hq h1 h2).2]
          have hs3_sf_1 : ∀ s', T.singEdge s₃ s' = true →
              degInto T.toGraph (T.singSet s') (.inr s₃) = 1 := fun s' hse ↦ by
            rw [LRTemplate.singSet_eq_singleton, degInto_singleton]
            simp [T.toGraph_adj_iff ha2 hab, LRTemplate.adjBool_eq_match, hse]
          have h4n := hnot_old s₄ hf4.1 hf4.2
          have h5n := hnot_old s₅ hf5.1 hf5.2
          have hsq_D0 : (.inr sq : LRVertex T) ∈ D₀ ∪ T.singSet s₃ :=
            mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_singleton_self _)))
          have hs3_D0 : (.inr s₃ : LRVertex T) ∈ D₀ ∪ T.singSet s₃ :=
            mem_union_right _ (mem_singleton_self _)
          exact not_three_unbalanced hT.isLR (by omega) hj4_lt hU1_mem_j4
            (hsing_mem_j4 s₄ h4n.1 h4n.2.1 h4n.2.2.1 h4n.2.2.2)
            (hsing_mem_j4 s₅ h5n.1 h5n.2.1 h5n.2.2.1 h5n.2.2.2)
            (hsing_ne_U1 s₄).symm (hsing_ne_U1 s₅).symm (fun e ↦ hs45 (T.singSet_inj e))
            (hCr_j4 ▸ isUnbalancedWrt_iff.2 ⟨.inr sq, hsq_D0, .inr s₃, hs3_D0, by
              rw [(classDeg_eq_some_iff.1 gD0_U1).2 (.inr sq)
                (mem_union_right _ (mem_union_right _ (mem_singleton_self _))), hs3_U1_0]; decide⟩)
            (hCr_j4 ▸ isUnbalancedWrt_iff.2 ⟨.inr sq, hsq_D0, .inr s₃, hs3_D0, by
              rw [hsq_sf_0 s₄ h4n.1 h4n.2.1 h4n.2.2.1, hs3_sf_1 s₄ hf4.2]; decide⟩)
            (hCr_j4 ▸ isUnbalancedWrt_iff.2 ⟨.inr sq, hsq_D0, .inr s₃, hs3_D0, by
              rw [hsq_sf_0 s₅ h5n.1 h5n.2.1 h5n.2.2.1, hs3_sf_1 s₅ hf5.2]; decide⟩)
        · exact (mem_erase.1 (mem_erase.1 hBe1).2).1 rfl
        · exact (mem_erase.1 hBe1).1 rfl
        · exact (mem_erase.1 (mem_erase.1 hBe2).2).1 rfl
        · exact (mem_erase.1 hBe2).1 (by simpa [M1] using hM1_eq)
  · -- `deg(D₀) = 4`: impossible!
    exfalso
    have hD0_deg4 : ∀ x ∈ D₀, T.toGraph.degree x = 4 := fun x hx ↦
      (hsame_D0 x hx (.inr sq) (mem_union_right _ (mem_union_right _ (mem_singleton_self _)))).trans
        hd4
    obtain ⟨x4, hx4⟩ := T.pSet_nonempty (m := 4) (by omega)
    have hd4_p4 := (hD0_deg4 x4 (mem_union_left _ hx4)).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hx4)
    simp only [LRTemplate.pairDegVal_eq_sum] at hd4_p4
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 4 + 1 < T.nP by omega, ↓reduceIte,
      show 4 ≠ T.a by omega, show 4 ≠ T.b by omega, or_self,
      hkc4_0] at hd4_p4
    have hspc4_ge1 : 1 ≤ T.spCount 4 := by
      cases b : T.intr 4 <;> simp only [b, Bool.toNat_false, Bool.toNat_true] at hd4_p4 <;> omega
    obtain ⟨s₄, hs₄_f⟩ := card_pos.1 hspc4_ge1
    have hsp_s4_4 : T.sp s₄ 4 = true := (mem_filter.1 hs₄_f).2
    have hs4_ne_sq : s₄ ≠ sq := fun e ↦ by rw [e, hsp_sq4] at hsp_s4_4; cases hsp_s4_4
    by_cases hsp_sq1 : T.sp sq 1 = true
    · -- `sp sq 1 = true` → `singEdge sq _ = false`, `sp s' 1 = false` (`s' ≠ sq`), `degInto D₀` is
      -- `2` on `M_1` vs `≤ 1` on `P_4`!
      obtain ⟨_, _, hse_sq0⟩ := hT.sing_full_of_two_pairs hmax (by decide) hsp_sq1 hsp_sq6
      have hsp_p1_o : ∀ s' : Fin T.nS, s' ≠ sq → T.sp s' 1 = false := by
        intro s' hne
        have hM1_q : M1 ∈ colorPartition T.toGraph E.q := by
          rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp [show E.c - 1 = 1 by omega, M1])
        have hs'_q1 : T.singSet s' ∈ colorPartition T.toGraph (E.q - 1) := by
          rw [E.partition_q_pred]
          exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
            mem_image.2 ⟨s', mem_filter.2 ⟨mem_univ s',
              fun e ↦ hne (Option.some.inj (hsq.symm.trans e)).symm⟩, rfl⟩
        have hbal := isBalancedWrt_of_mem_succ
          (show M1 ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
            rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hs'_q1
        have he := eq_of_isBalancedWrt_of_subsets hbal subset_union_left subset_union_right
          (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s').1
          (T.classDeg_singSet_singSet ha2 hab sq s')
        rw [hse_sq0 s'] at he; cases b : T.sp s' 1 <;> simp [b] at he ⊢
      have hspc1_1 : T.spCount 1 = 1 := by
        have f1 : univ.filter (fun s : Fin T.nS ↦ T.sp s 1) = {sq} :=
          eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp_sq1⟩, fun s hs ↦ by
            by_contra hne; simp [hsp_p1_o s hne] at hs⟩
        simp only [LRTemplate.spCount_eq_card]; rw [f1, card_singleton]
      have hi1 : T.intr 1 = true := by
        obtain ⟨x₁, hx₁⟩ := T.pSet_nonempty (m := 1) (by omega)
        have hd1 := (hD0_deg4 x₁ (mem_union_right _ (mem_union_left _ hx₁))).symm.trans
          (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₁)
        simp only [LRTemplate.pairDegVal_eq_sum] at hd1
        simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 1 + 1 < T.nP by omega, ↓reduceIte,
          show 1 ≠ T.a by omega, show 1 ≠ T.b by omega, or_self,
          hkc1_0, hspc1_1] at hd1
        cases b : T.intr 1 <;> simp [b] at hd1 ⊢
      have gM1_D0 : classDeg T.toGraph M1 D₀ = some 2 := by
        have g1 : classDeg T.toGraph (T.pSet 1) M1 = some 2 := by
          simpa [hi1, hsp_sq1, M1] using classDeg_union_right (T.pSet_disjoint_singSet 1 sq)
            (T.classDeg_pSet_self ha2 hab (i := 1) (by omega))
            (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) sq).1
        have gss : classDeg T.toGraph (T.singSet sq) (T.singSet sq) = some 0 := by
          rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left, degInto_singleton]; simp
        have g2 : classDeg T.toGraph (T.singSet sq) M1 = some 2 := by
          simpa [hsp_sq1, M1] using classDeg_union_right (T.pSet_disjoint_singSet 1 sq)
            (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) sq).2 gss
        have gM1_M1 : classDeg T.toGraph M1 M1 = some 2 := classDeg_union_left g1 g2
        simpa using classDeg_union_right hdisj_p4M1 hM1_p4_zero.1 gM1_M1
      have gp4_D0 : classDeg T.toGraph (T.pSet 4) D₀ = some (T.intr 4).toNat := by
        simpa using classDeg_union_right hdisj_p4M1
          (T.classDeg_pSet_self ha2 hab (i := 4) (by omega)) hM1_p4_zero.2
      have gM1_s : ∀ s' : Fin T.nS, s' ≠ sq → classDeg T.toGraph M1 (T.singSet s') = some 0 :=
        fun s' hne ↦ classDeg_union_left
          (by simpa [hsp_p1_o s' hne] using
            (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s').1)
          (by simpa [hse_sq0 s'] using T.classDeg_singSet_singSet ha2 hab sq s')
      have gp4_s4 : classDeg T.toGraph (T.pSet 4) (T.singSet s₄) = some 1 := by
        simpa [hsp_s4_4] using (T.classDeg_pSet_singSet ha2 hab (i := 4) (by omega) s₄).1
      have hCr_j2' : splitClass hT.isLR (j₀ - 2) hj2_lt = D₀ := by convert hCr_j2 using 2; omega
      have hsub_j2 : T.pSet 4 ⊆ splitClass hT.isLR (j₀ - 2) hj2_lt ∧
          M1 ⊆ splitClass hT.isLR (j₀ - 2) hj2_lt := by
        rw [hCr_j2']; exact ⟨subset_union_left, subset_union_right⟩
      have hu_D0 := isUnbalancedWrt_of_subsets hsub_j2.1 hsub_j2.2 gp4_D0 gM1_D0 (by
        cases T.intr 4 <;> decide)
      have hu_s4 := isUnbalancedWrt_of_subsets hsub_j2.1 hsub_j2.2 gp4_s4 (gM1_s s₄ hs4_ne_sq)
        (by decide)
      obtain ⟨hsp_j2, hCr_j3, hπ_j3⟩ := isSplitPair_of_two_unbalanced hT.isLR
        (by omega : 0 < j₀ - 2) hj2_lt hD0_mem_j2 (hsing_mem_j2 s₄ hs4_ne_sq)
        (hsing_ne_D0 s₄).symm hu_D0 hu_s4
      -- `spCount 4 = 1` (`intr 4 = true`): else a second singleton `s₅` gives 3 unbalanced classes!
      have hi4_t : T.intr 4 = true ∧ T.spCount 4 = 1 := by
        cases b : T.intr 4
        · exfalso
          have hspc4_2 : T.spCount 4 = 2 := by
            simp only [b, Bool.toNat_false] at hd4_p4; omega
          obtain ⟨t₁, t₂, ht₁, ht₂, ht12⟩ := one_lt_card_iff.1 (by
            simp only [LRTemplate.spCount_eq_card] at hspc4_2; omega :
            1 < (univ.filter (fun s : Fin T.nS ↦ T.sp s 4)).card)
          have hq1 : t₁ ≠ sq := fun e ↦ by subst e; simp [hsp_sq4] at ht₁
          have hq2 : t₂ ≠ sq := fun e ↦ by subst e; simp [hsp_sq4] at ht₂
          exact not_three_unbalanced hT.isLR (by omega) hj2_lt hD0_mem_j2
            (hsing_mem_j2 t₁ hq1) (hsing_mem_j2 t₂ hq2)
            (hsing_ne_D0 t₁).symm (hsing_ne_D0 t₂).symm (fun e ↦ ht12 (T.singSet_inj e))
            hu_D0
            (isUnbalancedWrt_of_subsets hsub_j2.1 hsub_j2.2
              (by simpa [(mem_filter.1 ht₁).2] using
                (T.classDeg_pSet_singSet ha2 hab (i := 4) (by omega) t₁).1)
              (gM1_s t₁ hq1) (by decide))
            (isUnbalancedWrt_of_subsets hsub_j2.1 hsub_j2.2
              (by simpa [(mem_filter.1 ht₂).2] using
                (T.classDeg_pSet_singSet ha2 hab (i := 4) (by omega) t₂).1)
              (gM1_s t₂ hq2) (by decide))
        · exact ⟨rfl, by simp only [b, Bool.toNat_true] at hd4_p4; omega⟩
      -- `deg(s₄) = 4` (since `U₁` is disjoint from `D₀ ∪ {s₄}`), `singPairCount s₄ = 1` → 2 fresh
      -- singleton neighbors `t₁, t₂` → `D₀ ∪ {s₄}` unbalanced wrt `U₁`, `{t₁}`, `{t₂}`!
      obtain ⟨hj2_ge2, hd_s4_4⟩ : 2 ≤ j₀ - 2 ∧ T.toGraph.degree (.inr s₄) = 4 := by
        rcases isSplitPair_dichotomy hT.isLR (by omega)
            (by omega : j₀ - 2 < Fintype.card (LRVertex T)) hsp_j2 with
          ⟨_, huniv2, _⟩ | ⟨hj2_ge2, _, hsame2⟩
        · exfalso
          obtain ⟨x₀, hx₀⟩ := E.chainClass_nonempty (m := 0) (Nat.zero_le _)
          have hm : x₀ ∈ D₀ ∪ T.singSet s₄ := huniv2 ▸ mem_univ x₀
          rcases mem_union.1 hm with hD | hs
          · exact Finset.disjoint_left.1
              (disjoint_of_mem_colorPartition hU1_mem_j2 hD0_mem_j2 hD0_ne_U1.symm)
              (mem_union_right _ hx₀) hD
          · exact Finset.disjoint_left.1
              (disjoint_of_mem_colorPartition hU1_mem_j2 (hsing_mem_j2 s₄ hs4_ne_sq)
                (hsing_ne_U1 s₄).symm) (mem_union_right _ hx₀) hs
        · exact ⟨hj2_ge2, (hsame2 (.inr s₄) (mem_union_right _ (mem_singleton_self _))
            (.inr sq) (mem_union_left _ (mem_union_right _
              (mem_union_right _ (mem_singleton_self _))))).trans hd4⟩
      have hspc_s4_1 : T.singPairCount s₄ = 1 := by
        have f : (range T.nP).filter (fun i ↦ T.sp s₄ i) = {4} := by
          ext i; simp only [mem_filter, mem_range, mem_singleton]
          refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_s4_4⟩⟩
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [(T.spCount_eq_zero_iff 0).1 hspc0 s₄] at hs; cases hs
          · rw [hsp_p1_o s₄ hs4_ne_sq] at hs; cases hs
          · rw [(T.spCount_eq_zero_iff 2).1 (show T.a - 1 = 2 by omega ▸ hspca1) s₄] at hs; cases hs
          · rw [(T.spCount_eq_zero_iff 3).1 (ha3 ▸ hsp_ab_0.1) s₄] at hs; cases hs
          · rfl
          · rw [(T.spCount_eq_zero_iff 5).1 (hb5 ▸ hsp_ab_0.2) s₄] at hs; cases hs
          · have h6 := hsp_b1_singAtQ s₄
              (fun e ↦ hs4_ne_sq (Option.some.inj (hsq.symm.trans e)).symm)
            rw [show T.b + 1 = 6 by omega] at h6; rw [h6] at hs; cases hs
        simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
      have hss_s4_2 : T.singSingCount s₄ = 2 := by
        have := T.degree_sing_eq ha2 hab s₄; omega
      obtain ⟨t₁, t₂, ht₁, ht₂, ht12⟩ := one_lt_card_iff.1 (by
        simp only [LRTemplate.singSingCount_eq_card] at hss_s4_2; omega :
        1 < (univ.filter (fun s' : Fin T.nS ↦ T.singEdge s₄ s')).card)
      have ht_ok : ∀ t, T.singEdge s₄ t = true → t ≠ sq ∧ t ≠ s₄ := fun t hse ↦
        ⟨fun e ↦ (by rw [e, T.singEdge_symm, hse_sq0 s₄] at hse; cases hse),
         fun e ↦ by rw [e, T.singEdge_irrefl] at hse; cases hse⟩
      have hj3_lt : (j₀ - 3) + 1 < Fintype.card (LRVertex T) := by omega
      have hCr_j3' : splitClass hT.isLR (j₀ - 3) hj3_lt = D₀ ∪ T.singSet s₄ := by
        convert hCr_j3 using 2
      have hU1_mem_j3 : U₁ ∈ colorPartition T.toGraph (j₀ - 3) := by
        rw [show j₀ - 3 = j₀ - 2 - 1 by rfl, hπ_j3]
        exact mem_insert_of_mem (mem_erase.2 ⟨(hsing_ne_U1 s₄).symm,
          mem_erase.2 ⟨hD0_ne_U1.symm, hU1_mem_j2⟩⟩)
      have ht_mem_j3 : ∀ t, T.singEdge s₄ t = true →
          T.singSet t ∈ colorPartition T.toGraph (j₀ - 3) := fun t hse ↦ by
        rw [show j₀ - 3 = j₀ - 2 - 1 by rfl, hπ_j3]
        exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ (ht_ok t hse).2 (T.singSet_inj e),
          mem_erase.2 ⟨hsing_ne_D0 t, hsing_mem_j2 t (ht_ok t hse).1⟩⟩)
      have hs4_U1_0 : degInto T.toGraph U₁ (.inr s₄) = 0 := by
        by_contra hne0
        obtain ⟨w, hw⟩ := card_pos.1 (Nat.pos_of_ne_zero hne0)
        have hwu : w ∈ U₁ := (mem_inter.1 hw).2
        have hadj : T.toGraph.Adj w (.inr s₄) :=
          ((T.toGraph.mem_neighborFinset _ _).1 (mem_inter.1 hw).1).symm
        have hmem := (adj_mem_and_degInto_zero_of_degInto_eq_degree
          ((hU1_cl_UD w hwu).trans (hdeg_U1 w hwu).symm)).1 (.inr s₄) hadj
        rcases mem_union.1 hmem with hU | hD
        · exact Finset.disjoint_left.1
            (disjoint_of_mem_colorPartition hU1_mem_j2 (hsing_mem_j2 s₄ hs4_ne_sq)
              (hsing_ne_U1 s₄).symm) hU (mem_singleton_self _)
        · exact Finset.disjoint_left.1
            (disjoint_of_mem_colorPartition hD0_mem_j2 (hsing_mem_j2 s₄ hs4_ne_sq)
              (hsing_ne_D0 s₄).symm) hD (mem_singleton_self _)
      have hsq_in : (.inr sq : LRVertex T) ∈ D₀ ∪ T.singSet s₄ :=
        mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_singleton_self _)))
      have hs4_in : (.inr s₄ : LRVertex T) ∈ D₀ ∪ T.singSet s₄ :=
        mem_union_right _ (mem_singleton_self _)
      exact not_three_unbalanced hT.isLR (by omega) hj3_lt hU1_mem_j3
        (ht_mem_j3 t₁ (mem_filter.1 ht₁).2) (ht_mem_j3 t₂ (mem_filter.1 ht₂).2)
        (hsing_ne_U1 t₁).symm (hsing_ne_U1 t₂).symm (fun e ↦ ht12 (T.singSet_inj e))
        (hCr_j3' ▸ isUnbalancedWrt_iff.2 ⟨.inr sq, hsq_in, .inr s₄, hs4_in, by
          rw [(classDeg_eq_some_iff.1 gD0_U1).2 (.inr sq)
            (mem_union_right _ (mem_union_right _ (mem_singleton_self _))), hs4_U1_0]; decide⟩)
        (hCr_j3' ▸ isUnbalancedWrt_iff.2 ⟨.inr sq, hsq_in, .inr s₄, hs4_in, by
          rw [(classDeg_eq_some_iff.1 (gM1_s t₁ (ht_ok t₁ (mem_filter.1 ht₁).2).1)).2
            (.inr sq) (mem_union_right _ (mem_singleton_self _)),
            LRTemplate.singSet_eq_singleton, degInto_singleton]
          simp [T.toGraph_adj_iff ha2 hab, LRTemplate.adjBool_eq_match, (mem_filter.1 ht₁).2]⟩)
        (hCr_j3' ▸ isUnbalancedWrt_iff.2 ⟨.inr sq, hsq_in, .inr s₄, hs4_in, by
          rw [(classDeg_eq_some_iff.1 (gM1_s t₂ (ht_ok t₂ (mem_filter.1 ht₂).2).1)).2
            (.inr sq) (mem_union_right _ (mem_singleton_self _)),
            LRTemplate.singSet_eq_singleton, degInto_singleton]
          simp [T.toGraph_adj_iff ha2 hab, LRTemplate.adjBool_eq_match, (mem_filter.1 ht₂).2]⟩)
    · -- `sp sq 1 = false` → `singSingCount sq = 2` (`t₁ ≠ t₂`), distinct from `s₄` → 3 unbalanced!
      have hsp_sq1f : T.sp sq 1 = false := Bool.eq_false_iff.2 hsp_sq1
      have hspc_sq1 : T.singPairCount sq = 1 := by
        have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {6} := by
          ext i; simp only [mem_filter, mem_range, mem_singleton]
          refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_sq6⟩⟩
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hsp_sq0] at hs; cases hs
          · rw [hsp_sq1f] at hs; cases hs
          · rw [hsp_sq2] at hs; cases hs
          · rw [hsp_sq35.1] at hs; cases hs
          · rw [hsp_sq4] at hs; cases hs
          · rw [hsp_sq35.2] at hs; cases hs
          · rfl
        simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
      have hss_sq2 : T.singSingCount sq = 2 := by
        have := T.degree_sing_eq ha2 hab sq; omega
      obtain ⟨t₁, t₂, ht₁, ht₂, ht12⟩ := one_lt_card_iff.1 (by
        simp only [LRTemplate.singSingCount_eq_card] at hss_sq2; omega :
        1 < (univ.filter (fun s' : Fin T.nS ↦ T.singEdge sq s')).card)
      have hse1 : T.singEdge sq t₁ = true := (mem_filter.1 ht₁).2
      have hse2 : T.singEdge sq t₂ = true := (mem_filter.1 ht₂).2
      have ht_nq : ∀ t, T.singEdge sq t = true → t ≠ sq := fun t hse e ↦ by
        rw [e, T.singEdge_irrefl] at hse; cases hse
      have hsp_p1_iff : ∀ s' : Fin T.nS, s' ≠ sq → T.sp s' 1 = T.singEdge sq s' := by
        intro s' hne
        have hM1_q : M1 ∈ colorPartition T.toGraph E.q := by
          rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp [show E.c - 1 = 1 by omega, M1])
        have hs'_q1 : T.singSet s' ∈ colorPartition T.toGraph (E.q - 1) := by
          rw [E.partition_q_pred]
          exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
            mem_image.2 ⟨s', mem_filter.2 ⟨mem_univ s',
              fun e ↦ hne (Option.some.inj (hsq.symm.trans e)).symm⟩, rfl⟩
        have hbal := isBalancedWrt_of_mem_succ
          (show M1 ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
            rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hs'_q1
        have he := eq_of_isBalancedWrt_of_subsets hbal subset_union_left subset_union_right
          (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s').1
          (T.classDeg_singSet_singSet ha2 hab sq s')
        cases b1 : T.sp s' 1 <;> cases b2 : T.singEdge sq s' <;> simp [b1, b2] at he ⊢
      have ht_no4 : ∀ t, T.singEdge sq t = true → T.sp t 4 = false := fun t hse ↦ by
        cases b : T.sp t 4
        · rfl
        · exfalso
          have hsp1 : T.sp t 1 = true := (hsp_p1_iff t (ht_nq t hse)).trans hse
          have hsub : ({1, 4} : Finset ℕ) ⊆ (range T.nP).filter (fun i ↦ T.sp t i) := by
            intro i hi; rcases mem_insert.1 hi with rfl | hi'
            · exact mem_filter.2 ⟨mem_range.2 (by omega), hsp1⟩
            · rw [mem_singleton.1 hi']; exact mem_filter.2 ⟨mem_range.2 (by omega), b⟩
          have hle := card_le_card hsub; rw [card_pair (by decide)] at hle
          have hss1 : 1 ≤ T.singSingCount t :=
            card_pos.2 ⟨sq, mem_filter.2 ⟨mem_univ _, (T.singEdge_symm _ _).trans hse⟩⟩
          have hd_t := T.degree_sing_eq ha2 hab t; have := hmax (.inr t)
          simp only [LRTemplate.singPairCount_eq_card] at hd_t; omega
      have hs4_n1 : s₄ ≠ t₁ := fun e ↦ by rw [e, ht_no4 t₁ hse1] at hsp_s4_4; cases hsp_s4_4
      have hs4_n2 : s₄ ≠ t₂ := fun e ↦ by rw [e, ht_no4 t₂ hse2] at hsp_s4_4; cases hsp_s4_4
      have hse_sq_s4 : T.singEdge sq s₄ = false := by
        cases b : T.singEdge sq s₄
        · rfl
        · rw [ht_no4 s₄ b] at hsp_s4_4; cases hsp_s4_4
      have hCr_j2' : splitClass hT.isLR (j₀ - 2) hj2_lt = D₀ := by convert hCr_j2 using 2; omega
      have hsub_j2 : T.pSet 4 ⊆ splitClass hT.isLR (j₀ - 2) hj2_lt ∧
          M1 ⊆ splitClass hT.isLR (j₀ - 2) hj2_lt := by
        rw [hCr_j2']; exact ⟨subset_union_left, subset_union_right⟩
      exact not_three_unbalanced hT.isLR (by omega) hj2_lt
        (hsing_mem_j2 t₁ (ht_nq t₁ hse1)) (hsing_mem_j2 t₂ (ht_nq t₂ hse2))
        (hsing_mem_j2 s₄ hs4_ne_sq)
        (fun e ↦ ht12 (T.singSet_inj e))
        (fun e ↦ hs4_n1.symm (T.singSet_inj e)) (fun e ↦ hs4_n2.symm (T.singSet_inj e))
        (isUnbalancedWrt_of_subsets hsub_j2.1 hsub_j2.2
          (by simpa [ht_no4 t₁ hse1] using
            (T.classDeg_pSet_singSet ha2 hab (i := 4) (by omega) t₁).1)
          (classDeg_union_left
            (by simpa [(hsp_p1_iff t₁ (ht_nq t₁ hse1)).trans hse1] using
              (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) t₁).1)
            (by simpa [hse1] using T.classDeg_singSet_singSet ha2 hab sq t₁)) (by decide))
        (isUnbalancedWrt_of_subsets hsub_j2.1 hsub_j2.2
          (by simpa [ht_no4 t₂ hse2] using
            (T.classDeg_pSet_singSet ha2 hab (i := 4) (by omega) t₂).1)
          (classDeg_union_left
            (by simpa [(hsp_p1_iff t₂ (ht_nq t₂ hse2)).trans hse2] using
              (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) t₂).1)
            (by simpa [hse2] using T.classDeg_singSet_singSet ha2 hab sq t₂)) (by decide))
        (isUnbalancedWrt_of_subsets hsub_j2.1 hsub_j2.2
          (by simpa [hsp_s4_4] using
            (T.classDeg_pSet_singSet ha2 hab (i := 4) (by omega) s₄).1)
          (classDeg_union_left
            (by simpa [(hsp_p1_iff s₄ hs4_ne_sq).trans hse_sq_s4] using
              (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s₄).1)
            (by simpa [hse_sq_s4] using T.classDeg_singSet_singSet ha2 hab sq s₄)) (by decide))

end DLLayout3Mid0

end Papers.arxiv_2510_20802
