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

public import Papers.arxiv_2510_20802.MaxDegreeFourDL1

/-!
# Section 5 Case `d = ℓ`, Lemma 5.8 Layout 4, `b = a + 1` (`MaxDegreeFourDLLayout4Consec`)

This module formalizes **Lemma 5.8, Layout 4** (`main.tex:1251-1263`, Figure 7d) under standard
Lean axioms:
* `b = a + 1`: yields `evenLR23_4` (`t = 0`), `oddLR23_4` (`t = 1`, `deg(M_1) = 2`), `table1Col1`
  (`t = 1`, Layout 1B), and `table1Col2` (`t = 1`, Layout 1A + `K_3`).
* `b = a + 2`: yields `evenLR23_6` (`t = 0`, `E.lp % 3 = 1`), and rules out `t = 1`.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DLLayout4

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

include hmax in
theorem StandardEndData.layout4_base_degs (hd : E.d = T.ell)
    (hsp_B₀ : IsSplitPair T.toGraph (E.q - T.ell) (T.c4 0) (E.chainClass 0))
    (hK_pos : 0 < E.lp + E.t) (ha3 : 3 ≤ T.a)
    (hk_ab : T.k22 (T.a - 1) (T.b + 1) = false)
    (hi0 : T.intr 0 = false) (hia1 : T.intr (T.a - 1) = true)
    (hib1 : T.intr (T.b + 1) = true)
    (hsp_sq2_f : T.ell = 1 → E.t = 1 → ∀ sq, E.singQ = some sq → T.sp sq 2 = false)
    (hdeg_B0 : ∀ x ∈ E.chainClass 0, T.toGraph.degree x = 3) :
    let j₀ := E.q - T.ell
    let U₁ := T.c4 0 ∪ E.chainClass 0
    2 ≤ j₀ ∧
    (∀ x ∈ U₁, T.toGraph.degree x = 3) ∧
    (T.intr T.a = false ∧ T.intr T.b = false) ∧
    (T.spCount T.a = 0 ∧ T.spCount T.b = 0) ∧
    (T.k22Count (T.a - 1) = 0 ∧ T.k22Count (T.b + 1) = 0) ∧
    E.chainStepDeg 0 = 1 ∧
    classDeg T.toGraph (T.c4 0) (E.chainClass 0) = some 2 ∧
    classDeg T.toGraph (E.chainClass 0) U₁ = some 2 ∧
    classDeg T.toGraph (E.chainClass 0) (E.chainClass 1) = some 1 ∧
    classDeg T.toGraph (T.c4 0) (E.chainClass 1) = some 0 ∧
    (∀ x ∈ E.chainClass 0, degInto T.toGraph (U₁ ∪ E.chainClass 1) x = 3) ∧
    (∀ C ∈ colorPartition T.toGraph (j₀ - 1),
      C ≠ U₁ → C ≠ E.chainClass 1 → classDeg T.toGraph (E.chainClass 0) C = some 0) := by
  dsimp only []
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt; have hbd := hT.hb_dist
  obtain ⟨hell_pos, hlp_eq, hc_eq, ha_eq, hj0_eq, hj0_ge1, hj0_lt, hchain0, _, hπ_j0⟩ :=
    E.d_eq_ell_setup hd
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let j₀ := E.q - T.ell
  let U₁ := T.c4 0 ∪ E.chainClass 0
  have hch1_mem_j0 : E.chainClass 1 ∈ colorPartition T.toGraph j₀ := by
    rw [hπ_j0]
    by_cases h1lp : 1 ≤ E.lp
    · exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨1, mem_Iic.2 h1lp, rfl⟩
    · obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
      exact mem_union_right _ (by
        simp [StandardEndData.chainClass_eq_ite, StandardEndData.mt_eq_cases, h1lp, hsq])
  have hch1_ne_c4 : E.chainClass 1 ≠ T.c4 0 := fun e ↦ by
    have hc := congrArg Finset.card e
    rw [E.chainClass_card hK_pos] at hc; simp only [LRTemplate.c4_eq_union] at hc
    rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
      T.card_pSet (by omega), T.card_pSet (by omega)] at hc
    split_ifs at hc <;> omega
  have hch1_ne_ch0 : E.chainClass 1 ≠ E.chainClass 0 := fun e ↦ by
    have := E.chainClass_inj hK_pos (Nat.zero_le _) e; omega
  have hU1_ne_univ : U₁ ≠ univ := fun e ↦ by
    obtain ⟨z, hz⟩ := E.chainClass_nonempty (m := 1) hK_pos
    have hm : z ∈ U₁ := e ▸ mem_univ z
    rcases mem_union.1 hm with hzc | hzb
    · exact Finset.disjoint_left.1
        (disjoint_of_mem_colorPartition hch1_mem_j0 hsp_B₀.mem_left hch1_ne_c4) hz hzc
    · exact Finset.disjoint_left.1
        (disjoint_of_mem_colorPartition hch1_mem_j0 hsp_B₀.mem_right hch1_ne_ch0) hz hzb
  obtain ⟨hj0_ge2, hdeg_U1⟩ : 2 ≤ j₀ ∧ ∀ x ∈ U₁, T.toGraph.degree x = 3 := by
    rcases isSplitPair_dichotomy hT.isLR hj0_ge1 (by omega) hsp_B₀ with
      ⟨_, huniv, _⟩ | ⟨hge2, _, hsame⟩
    · exact absurd huniv hU1_ne_univ
    · obtain ⟨x₀, hx₀⟩ := E.chainClass_nonempty (m := 0) (Nat.zero_le _)
      exact ⟨hge2, fun x hx ↦
        (hsame x hx x₀ (mem_union_right _ hx₀)).trans (hdeg_B0 x₀ hx₀)⟩
  have hstep1 : E.chainStepDeg 0 = 1 := by
    simp only [StandardEndData.chainStepDeg_eq_ite]
    by_cases h0lp : 0 < E.lp
    · simp only [h0lp, ↓reduceIte]
    · simp only [h0lp, ↓reduceIte]
      have ht1 : E.t = 1 := by have := E.ht; omega
      obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
      simp only [hsq]
      have h2f := hsp_sq2_f (by omega) ht1 sq hsq
      rw [show E.c = 2 by omega, h2f]; rfl
  have hkc_a : T.k22Count T.a = 0 :=
    (T.k22Count_eq_zero_iff T.a).2 fun j ↦ (hT.k22_zero_at_a hmax j).1
  have hkc_b : T.k22Count T.b = 0 :=
    (T.k22Count_eq_zero_iff T.b).2 fun j ↦ (hT.k22_zero_at_b_of_ell_pos hmax hell_pos j).1
  have hi_sp_ab : (T.intr T.a = false ∧ T.intr T.b = false) ∧
      (T.spCount T.a = 0 ∧ T.spCount T.b = 0) := by
    obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := T.a) (by omega)
    obtain ⟨xb, hxb⟩ := T.pSet_nonempty (m := T.b) (by omega)
    have hda := (hdeg_U1 xa (mem_union_left _ (mem_union_left _ hxa))).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hxa)
    have hdb := (hdeg_U1 xb (mem_union_left _ (mem_union_right _ hxb))).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hxb)
    simp only [LRTemplate.pairDegVal_eq_sum] at hda hdb
    simp only [show 0 < T.a by omega, show T.a + 1 < T.nP by omega,
      show 0 < T.b by omega, show T.b + 1 < T.nP by omega, ↓reduceIte,
      show T.a ≠ 0 by omega, show T.b ≠ 0 by omega, true_or, or_true, hkc_a, hkc_b] at hda hdb
    exact ⟨⟨by cases b : T.intr T.a <;> simp [b] at hda ⊢; omega,
            by cases b : T.intr T.b <;> simp [b] at hdb ⊢; omega⟩,
           ⟨by omega, by omega⟩⟩
  have hkc_a1b1 : T.k22Count (T.a - 1) = 0 ∧ T.k22Count (T.b + 1) = 0 := by
    obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := T.a - 1) (by omega)
    obtain ⟨xb, hxb⟩ := T.pSet_nonempty (m := T.b + 1) (by omega)
    have hda := (hdeg_B0 xa (hchain0 ▸ mem_union_right _ (mem_union_left _ hxa))).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hxa)
    have hdb := (hdeg_B0 xb (hchain0 ▸ mem_union_right _ (mem_union_right _ hxb))).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hxb)
    simp only [LRTemplate.pairDegVal_eq_sum] at hda hdb
    simp only [show 0 < T.a - 1 by omega, show T.a - 1 + 1 < T.nP by omega, ↓reduceIte,
      show T.a - 1 ≠ 0 by omega, show T.a - 1 ≠ T.a by omega, show T.a - 1 ≠ T.b by omega,
      show T.b + 1 ≠ T.a by omega, show T.b + 1 ≠ T.b by omega,
      or_self, hia1, hib1, Bool.toNat_true] at hda hdb
    refine ⟨by omega, ?_⟩
    by_cases hbn : T.b + 1 + 1 < T.nP
    · simp only [hbn, ↓reduceIte] at hdb; omega
    · have hl1 : T.ell = 1 := by omega
      have hlp0 : E.lp = 0 := by omega
      have ht1 : E.t = 1 := by have := E.ht; omega
      obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
      have hsp_b1 : T.sp sq (T.b + 1) = true := by
        have := (E.ht1_spec sq hsq).2.2.2.2.2.1
        rw [show E.c = 2 by omega, hsp_sq2_f hl1 ht1 sq hsq, show T.nP - 1 = T.b + 1 by omega]
          at this
        exact this
      have hspc_ge1 : 1 ≤ T.spCount (T.b + 1) :=
        card_pos.2 ⟨sq, mem_filter.2 ⟨mem_univ _, hsp_b1⟩⟩
      simp only [hbn, ↓reduceIte] at hdb; omega
  have d_c4_B0 : Disjoint (T.c4 0) (E.chainClass 0) :=
    disjoint_of_mem_colorPartition hsp_B₀.mem_left hsp_B₀.mem_right hsp_B₀.2.1
  have gc4_B0 : classDeg T.toGraph (T.c4 0) (E.chainClass 0) = some 2 := by
    rw [hchain0]
    have d01 : Disjoint (T.pSet 0) (T.c4 1) :=
      disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
    simpa using classDeg_union_right d01 (T.classDeg_P0_c4_zero ha2 hab hb).2
      (E.c4_all_consec_false hmax hell_pos).2.2.1
  have gB0_U1 : classDeg T.toGraph (E.chainClass 0) U₁ = some 2 := by
    have gB0_self : classDeg T.toGraph (T.pSet 0) (E.chainClass 0) = some 0 ∧
        classDeg T.toGraph (T.c4 1) (E.chainClass 0) = some 1 := by
      have d01 : Disjoint (T.pSet 0) (T.c4 1) :=
        disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
      have d_a1b1 : Disjoint (T.pSet (T.a - 1)) (T.pSet (T.b + 1)) := T.pSet_disjoint (by omega)
      have g0a1 : classDeg T.toGraph (T.pSet 0) (T.pSet (T.a - 1)) = some 0 ∧
          classDeg T.toGraph (T.pSet (T.a - 1)) (T.pSet 0) = some 0 :=
        ⟨by simpa [(hT.k22_zero_at_zero hmax (T.a - 1)).1] using
            T.classDeg_pSet_k22 ha2 hab (i := 0) (j := T.a - 1)
              (by omega) (by omega) (by omega) (by omega) (by omega),
         by simpa [(hT.k22_zero_at_zero hmax (T.a - 1)).2] using
            T.classDeg_pSet_k22 ha2 hab (i := T.a - 1) (j := 0)
              (by omega) (by omega) (by omega) (by omega) (by omega)⟩
      have g0b1 : classDeg T.toGraph (T.pSet 0) (T.pSet (T.b + 1)) = some 0 ∧
          classDeg T.toGraph (T.pSet (T.b + 1)) (T.pSet 0) = some 0 :=
        ⟨by simpa [(hT.k22_zero_at_zero hmax (T.b + 1)).1] using
            T.classDeg_pSet_k22 ha2 hab (i := 0) (j := T.b + 1)
              (by omega) (by omega) (by omega) (by omega) (by omega),
         by simpa [(hT.k22_zero_at_zero hmax (T.b + 1)).2] using
            T.classDeg_pSet_k22 ha2 hab (i := T.b + 1) (j := 0)
              (by omega) (by omega) (by omega) (by omega) (by omega)⟩
      refine ⟨?_, ?_⟩
      · rw [hchain0]
        simpa [hi0] using classDeg_union_right d01 (T.classDeg_pSet_self ha2 hab (by omega))
          (classDeg_union_right d_a1b1 g0a1.1 g0b1.1)
      · rw [hchain0]
        refine classDeg_union_left ?_ ?_
        · simpa [hia1, hk_ab] using classDeg_union_right d01 g0a1.2
            (classDeg_union_right d_a1b1 (T.classDeg_pSet_self ha2 hab (by omega))
              (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega)))
        · have gk := T.classDeg_pSet_k22 ha2 hab (i := T.b + 1) (j := T.a - 1)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [T.k22_symm, hk_ab] at gk
          simpa [hib1] using classDeg_union_right d01 g0b1.2
            (classDeg_union_right d_a1b1 gk (T.classDeg_pSet_self ha2 hab (by omega)))
    rw [hchain0]
    refine classDeg_union_left ?_ ?_
    · simpa [U₁] using classDeg_union_right d_c4_B0
        (T.classDeg_P0_c4_zero ha2 hab hb).1 gB0_self.1
    · simpa [U₁] using classDeg_union_right d_c4_B0
        (E.c4_all_consec_false hmax hell_pos).2.2.2 gB0_self.2
  have gB0_ch1 : classDeg T.toGraph (E.chainClass 0) (E.chainClass 1) = some 1 := by
    have := (E.chainClass_consec hmax (m := 0) hK_pos).1
    rwa [hstep1] at this
  have hdisj_U1_ch1 : Disjoint U₁ (E.chainClass 1) :=
    disjoint_union_left.2
      ⟨disjoint_of_mem_colorPartition hsp_B₀.mem_left hch1_mem_j0 hch1_ne_c4.symm,
       disjoint_of_mem_colorPartition hsp_B₀.mem_right hch1_mem_j0 hch1_ne_ch0.symm⟩
  have hB0_cl : ∀ x ∈ E.chainClass 0, degInto T.toGraph (U₁ ∪ E.chainClass 1) x = 3 := fun x hx ↦ by
    rw [degInto_union hdisj_U1_ch1, (classDeg_eq_some_iff.1 gB0_U1).2 x hx,
      (classDeg_eq_some_iff.1 gB0_ch1).2 x hx]
  have gc4_ch1 : classDeg T.toGraph (T.c4 0) (E.chainClass 1) = some 0 := by
    by_cases h1lp : 1 ≤ E.lp
    · have hch_all : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph j₀ := by
        intro k hk; rw [hπ_j0]
        by_cases hkl : k ≤ E.lp
        · exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
            mem_image.2 ⟨k, mem_Iic.2 hkl, rfl⟩
        · have ht1 : E.t = 1 := by have := E.ht; omega
          obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
          have hk_eq : k = E.lp + 1 := by omega
          subst hk_eq
          exact mem_union_right _ (by
            simp [StandardEndData.chainClass_eq_ite, StandardEndData.mt_eq_cases,
              show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq])
      exact (E.chainClass_other_zero hmax (j := j₀) (by dsimp [j₀]; omega) hch_all
        le_rfl h1lp hsp_B₀.mem_left (fun e ↦ hsp_B₀.2.1 e) hch1_ne_c4.symm
        (fun hlt e ↦ by
          have hc := congrArg Finset.card e; simp only [LRTemplate.c4_eq_union] at hc
          rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
            T.card_pSet (by omega), T.card_pSet (by omega), E.chainClass_card (by omega)] at hc
          split_ifs at hc <;> omega)).2
    · obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
      have hch1_eq : E.chainClass 1 = T.pSet (E.c - 1) ∪ T.singSet sq := by
        simp [StandardEndData.chainClass_eq_ite, h1lp, hsq]
      rw [hch1_eq]; simp only [LRTemplate.c4_eq_union]
      have hdisj_ps := T.pSet_disjoint_singSet (E.c - 1) sq
      refine classDeg_union_left ?_ ?_
      · have gp := T.classDeg_pSet_k22 ha2 hab (i := T.a) (j := E.c - 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [(hT.k22_zero_at_a hmax _).1, Bool.toNat_false, mul_zero] at gp
        have gs := (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) sq).1
        rw [(T.spCount_eq_zero_iff T.a).1 hi_sp_ab.2.1 sq, Bool.toNat_false] at gs
        exact classDeg_union_right hdisj_ps gp gs
      · have gp := T.classDeg_pSet_k22 ha2 hab (i := T.b) (j := E.c - 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [(hT.k22_zero_at_b_of_ell_pos hmax hell_pos _).1, Bool.toNat_false, mul_zero] at gp
        have gs := (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) sq).1
        rw [(T.spCount_eq_zero_iff T.b).1 hi_sp_ab.2.2 sq, Bool.toNat_false] at gs
        exact classDeg_union_right hdisj_ps gp gs
  have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by omega
  have hj1_add : (j₀ - 1) + 1 = j₀ := by omega
  obtain ⟨_, _, _, _, hπ_j1⟩ :=
    splitClass_eq_union_of_isSplitPair hT.isLR hj1_lt (by simpa [hj1_add] using hsp_B₀)
  rw [hj1_add] at hπ_j1
  have hU1_mem_j1 : U₁ ∈ colorPartition T.toGraph (j₀ - 1) := by
    rw [hπ_j1]; exact mem_insert_self _ _
  have hch1_mem_j1 : E.chainClass 1 ∈ colorPartition T.toGraph (j₀ - 1) := by
    rw [hπ_j1]
    exact mem_insert_of_mem (mem_erase.2 ⟨hch1_ne_ch0, mem_erase.2 ⟨hch1_ne_c4, hch1_mem_j0⟩⟩)
  have hB0_zero : ∀ C ∈ colorPartition T.toGraph (j₀ - 1),
      C ≠ U₁ → C ≠ E.chainClass 1 → classDeg T.toGraph (E.chainClass 0) C = some 0 := by
    intro C hC hnU hn1
    refine classDeg_eq_some_iff.2 ⟨E.chainClass_nonempty (Nat.zero_le _), fun x hx ↦ ?_⟩
    exact (adj_mem_and_degInto_zero_of_degInto_eq_degree
      ((hB0_cl x hx).trans (hdeg_B0 x hx).symm)).2 C
      (disjoint_union_left.2 ⟨disjoint_of_mem_colorPartition hU1_mem_j1 hC hnU.symm,
        disjoint_of_mem_colorPartition hch1_mem_j1 hC hn1.symm⟩)
  exact ⟨hj0_ge2, hdeg_U1, hi_sp_ab.1, hi_sp_ab.2, hkc_a1b1, hstep1, gc4_B0, gB0_U1, gB0_ch1,
    gc4_ch1, hB0_cl, hB0_zero⟩

private lemma StandardEndData.layout4_consec_t1_arith (hd : E.d = T.ell) (hb1 : T.b = T.a + 1)
    (ht1 : E.t = 1) :
    let n := E.lp
    2 ≤ T.a ∧ T.a < T.b ∧ T.b < T.nP ∧ E.lp = T.ell - 1 ∧ E.c = E.d + E.t ∧
      T.a = E.d + T.ell + E.t ∧ T.b + T.ell = T.nP - 1 ∧
      T.nP = 3 * n + 6 ∧ T.a = 2 * n + 3 ∧ T.b = 2 * n + 4 ∧
      E.d - 1 = n ∧ E.c - 1 = n + 1 ∧ E.c = n + 2 ∧ T.nP - 1 = 3 * n + 5 := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hell_pos, hlp_eq, hc_eq, ha_eq, _, _, _, _, _, _⟩ := E.d_eq_ell_setup hd
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  refine ⟨ha2, hab, hb, hlp_eq, by omega, by omega, hbl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

include hmax in
private lemma StandardEndData.layout4_consec_t1_lp_pos_deg2 (hd : E.d = T.ell) (hb1 : T.b = T.a + 1)
    (hlp1 : 1 ≤ E.lp) (ht1 : E.t = 1) {sq : Fin T.nS} (hsq : E.singQ = some sq)
    (hnS1 : T.nS = 1) (hi0 : T.intr 0 = false) (hia1 : T.intr (T.a - 1) = true)
    (hib1 : T.intr (T.b + 1) = true) (hi_ab : T.intr T.a = false ∧ T.intr T.b = false)
    (hmid : ∀ h, 1 ≤ h → h < E.lp →
      T.intr (E.d - 1 - h) = true ∧ T.intr (E.c + h) = true ∧ T.intr (T.nP - 1 - h) = true ∧
      T.k22Count (E.d - 1 - h) = 0 ∧ T.k22Count (E.c + h) = 0 ∧
      T.k22Count (T.nP - 1 - h) = 0 ∧
      T.spCount (E.d - 1 - h) = 0 ∧ T.spCount (E.c + h) = 0 ∧
      T.spCount (T.nP - 1 - h) = 0)
    (hsp_zero_nonbot : ∀ i < 3 * E.lp + 6,
      i ≠ E.lp → i ≠ E.lp + 1 → i ≠ E.lp + 2 → i ≠ 3 * E.lp + 5 → T.sp sq i = false)
    (hkc_zero_nonc1 : ∀ i < 3 * E.lp + 6, i ≠ E.lp + 1 → i ≠ 3 * E.lp + 5 →
      T.k22Count i = 0)
    (hM1_2 : ∀ y ∈ T.pSet (E.c - 1) ∪ T.singSet sq, T.toGraph.degree y = 2)
    (hic : T.intr E.c = !T.sp sq E.c) (hid1 : T.intr (E.d - 1) = !T.sp sq E.c)
    (hin : T.intr (T.nP - 1) = !T.sp sq E.c) :
    IsClassifiedMax4 T.toGraph := by
  let n := E.lp
  obtain ⟨ha2, hab, hb, hlp_eq, hc_eq, ha_eq, hbl, hN, ha_n, hb_n, hd1_n, hc1_n, hc_n, _⟩ :=
    E.layout4_consec_t1_arith hd hb1 ht1
  have hspec := E.ht1_spec sq hsq
  have hnP_n : T.nP - 1 = 3 * n + 5 := by dsimp [n]; omega
  have hsp_sq_d1 : T.sp sq n = T.sp sq (n + 2) := by
    have h := hspec.2.2.2.2.2.2.1; rw [hd1_n, hc_n] at h; exact h
  have hsp_sq_nP : T.sp sq (3 * n + 5) = !T.sp sq (n + 2) := by
    have h := hspec.2.2.2.2.2.1; rw [hnP_n, hc_n] at h; exact h
  have hk_c1_nP : T.k22 (n + 1) (3 * n + 5) = T.sp sq (n + 2) := by
    have h := hspec.2.2.2.2.1; rw [hc1_n, hnP_n, hc_n] at h; exact h
  have hsp_c_f : T.sp sq (n + 2) = false := by
    cases b : T.sp sq (n + 2)
    · rfl
    · exfalso
      have hd4 := (hT.sing_full_of_two_pairs hmax (by omega : n ≠ n + 2)
        (hsp_sq_d1.trans b) b).1
      have := hM1_2 (.inr sq) (mem_union_right _ (mem_singleton_self _)); omega
  have hsp_d1_f : T.sp sq n = false := hsp_sq_d1.trans hsp_c_f
  have hsp_nP_t : T.sp sq (3 * n + 5) = true := by rw [hsp_sq_nP, hsp_c_f]; rfl
  have hsp_c1_f : T.sp sq (n + 1) = false := by
    cases b : T.sp sq (n + 1)
    · rfl
    · exfalso
      have hd4 := (hT.sing_full_of_two_pairs hmax (by omega : n + 1 ≠ 3 * n + 5)
        b hsp_nP_t).1
      have := hM1_2 (.inr sq) (mem_union_right _ (mem_singleton_self _)); omega
  have hkc_all : ∀ i < 3 * n + 6, ∀ j < 3 * n + 6, T.k22 i j = false := fun i hi j hj ↦ by
    by_cases h1 : i ≠ n + 1 ∧ i ≠ 3 * n + 5
    · exact (T.k22Count_eq_zero_iff i).1 (hkc_zero_nonc1 i hi h1.1 h1.2) j
    · by_cases h2 : j ≠ n + 1 ∧ j ≠ 3 * n + 5
      · exact (T.k22_symm i j).trans ((T.k22Count_eq_zero_iff j).1
          (hkc_zero_nonc1 j hj h2.1 h2.2) i)
      · rcases (by omega : (i = n + 1 ∧ j = n + 1) ∨ (i = 3 * n + 5 ∧ j = 3 * n + 5) ∨
          (i = n + 1 ∧ j = 3 * n + 5) ∨ (i = 3 * n + 5 ∧ j = n + 1)) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact T.k22_clean _ _ (Or.inl ⟨by omega, by omega⟩)
        · exact T.k22_clean _ _ (Or.inl ⟨by omega, by omega⟩)
        · exact hk_c1_nP.trans hsp_c_f
        · exact (T.k22_symm _ _).trans (hk_c1_nP.trans hsp_c_f)
  have hi_c1 : T.intr (n + 1) = false := by
    obtain ⟨xc, hxc⟩ := T.pSet_nonempty (m := n + 1) (by omega)
    have hdc := (hM1_2 xc (mem_union_left _ ((show E.c - 1 = n + 1 by dsimp [n]; omega) ▸
      hxc))).symm.trans (T.degree_of_mem_pSet ha2 hab hb (by omega) hxc)
    simp only [LRTemplate.pairDegVal_eq_sum] at hdc
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show n + 1 + 1 < T.nP by omega,
      ↓reduceIte] at hdc
    cases b : T.intr (n + 1) <;> simp [b] at hdc ⊢; omega
  refine IsClassifiedMax4.of_odd23 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n,
    rfl⟩)))))) ?_
  refine T.iso_oddString_of_spec (oddLR23_4_wordSpec n) hN hnS1 ha_n hb_n (fun i hi ↦ ?_)
    hkc_all (fun s i hi ↦ ?_)
  · simp only [oddLR23_4_sym_eq_ite]
    split_ifs with h0 hc1 hX h5
    · subst h0; exact hi0
    · subst hc1
      rw [show LRSymbol.internalAt .d0 (n + 1) (3 * n + 6) = false by
        simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false_iff_not]; omega]
      exact hi_c1
    · rcases hX with rfl | rfl
      · rw [show LRSymbol.internalAt .X (2 * n + 3) (3 * n + 6) = false by
          simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false_iff_not]; omega]
        exact ha_n ▸ hi_ab.1
      · rw [show LRSymbol.internalAt .X (2 * n + 4) (3 * n + 6) = false by
          simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false_iff_not]; omega]
        exact hb_n ▸ hi_ab.2
    · subst h5
      rw [show LRSymbol.internalAt .d1_2 (3 * n + 5) (3 * n + 6) = true by
          simp only [LRSymbol.internalAt_eq_cases]; rfl,
        ← hnP_n, hin, hc_n, hsp_c_f]; rfl
    · change T.intr i = true
      by_cases ha1' : i = T.a - 1
      · exact ha1' ▸ hia1
      · by_cases hb1' : i = T.b + 1
        · exact hb1' ▸ hib1
        · by_cases hd1' : i = E.d - 1
          · rw [hd1', hid1, hc_n, hsp_c_f]; rfl
          · by_cases hc' : i = E.c
            · rw [hc', hic, hc_n, hsp_c_f]; rfl
            · by_cases h1 : i < E.d - 1
              · simpa [show E.d - 1 - (E.d - 1 - i) = i by omega] using
                  (hmid (E.d - 1 - i) (by omega) (by omega)).1
              · by_cases h2 : i < T.a - 1
                · simpa [show E.c + (i - E.c) = i by omega] using
                    (hmid (i - E.c) (by omega) (by omega)).2.1
                · simpa [show T.nP - 1 - (T.nP - 1 - i) = i by omega] using
                    (hmid (T.nP - 1 - i) (by omega) (by omega)).2.2.1
  · have hs : s = sq := Fin.ext (by have := s.2; have := sq.2; omega); subst hs
    by_cases h5 : i = 3 * n + 5
    · rw [h5, hsp_nP_t]; simp
    · by_cases hn' : i = n
      · rw [hn', hsp_d1_f]; symm; rw [decide_eq_false_iff_not]; omega
      · by_cases hn1' : i = n + 1
        · rw [hn1', hsp_c1_f]; symm; rw [decide_eq_false_iff_not]; omega
        · by_cases hn2' : i = n + 2
          · rw [hn2', hsp_c_f]; symm; rw [decide_eq_false_iff_not]; omega
          · rw [hsp_zero_nonbot i hi hn' hn1' hn2' h5]; symm; rw [decide_eq_false_iff_not]; exact h5

include hmax in
private lemma StandardEndData.layout4_consec_t1_lp_pos_deg4_true (hd : E.d = T.ell)
    (hb1 : T.b = T.a + 1) (hlp1 : 1 ≤ E.lp) (ht1 : E.t = 1)
    {sq : Fin T.nS} (hsq : E.singQ = some sq) (hnS1 : T.nS = 1)
    (hi0 : T.intr 0 = false) (hia1 : T.intr (T.a - 1) = true)
    (hib1 : T.intr (T.b + 1) = true) (hi_ab : T.intr T.a = false ∧ T.intr T.b = false)
    (hmid : ∀ h, 1 ≤ h → h < E.lp →
      T.intr (E.d - 1 - h) = true ∧ T.intr (E.c + h) = true ∧ T.intr (T.nP - 1 - h) = true ∧
      T.k22Count (E.d - 1 - h) = 0 ∧ T.k22Count (E.c + h) = 0 ∧
      T.k22Count (T.nP - 1 - h) = 0 ∧
      T.spCount (E.d - 1 - h) = 0 ∧ T.spCount (E.c + h) = 0 ∧
      T.spCount (T.nP - 1 - h) = 0)
    (hkc_zero_nonc1 : ∀ i < 3 * E.lp + 6, i ≠ E.lp + 1 → i ≠ 3 * E.lp + 5 →
      T.k22Count i = 0)
    (hic : T.intr E.c = !T.sp sq E.c) (hid1 : T.intr (E.d - 1) = !T.sp sq E.c)
    (hin : T.intr (T.nP - 1) = !T.sp sq E.c)
    (hsp_c : T.sp sq (E.lp + 2) = true) :
    IsClassifiedMax4 T.toGraph := by
  let n := E.lp
  obtain ⟨ha2, hab, hb, hlp_eq, hc_eq, ha_eq, hbl, hN, ha_n, hb_n, hd1_n, hc1_n, hc_n, hnP_n⟩ :=
    E.layout4_consec_t1_arith hd hb1 ht1
  have hspec := E.ht1_spec sq hsq
  have hsp_sq_d1 : T.sp sq n = T.sp sq (n + 2) := by
    have h := hspec.2.2.2.2.2.2.1; rw [hd1_n, hc_n] at h; exact h
  have hk_c1_nP : T.k22 (n + 1) (3 * n + 5) = T.sp sq (n + 2) := by
    have h := hspec.2.2.2.2.1; rw [hc1_n, hnP_n, hc_n] at h; exact h
  have hsp_d1_t : T.sp sq n = true := hsp_sq_d1.trans hsp_c
  obtain ⟨_, hsp_sq_o, _⟩ :=
    hT.sing_full_of_two_pairs hmax (by omega : n ≠ n + 2) hsp_d1_t hsp_c
  have hk_t : T.k22 (n + 1) (3 * n + 5) = true := hk_c1_nP.trans hsp_c
  have hi_c1 : T.intr (n + 1) = false :=
    (hT.interior_of_k22_eq_true hmax (by omega) (by omega) hk_t).1
  let k := n - 1
  have hn_eq : k + 1 = n := by dsimp [k, n]; omega
  refine IsClassifiedMax4.of_infinite34 (Or.inl ⟨k, rfl⟩) ?_
  simp only [table1Col1_eq_mk]; rw [hn_eq]
  exact T.iso_mkLRTemplate hN ha_n hb_n (finCongr hnS1)
    (fun i hi ↦ by
      simp only [List.mem_append, List.mem_range'_1]
      by_cases h0 : i = 0
      · subst h0; rw [hi0]; symm; rw [decide_eq_false_iff_not]; omega
      · by_cases hspec_f : i = n ∨ i = n + 1 ∨ i = n + 2 ∨ i = 2 * n + 3 ∨
            i = 2 * n + 4 ∨ i = 3 * n + 5
        · have hif : T.intr i = false := by
            rcases hspec_f with rfl | rfl | rfl | rfl | rfl | rfl
            · dsimp only [n]; rw [← hd1_n, hid1, hc_n, hsp_c]; rfl
            · exact hi_c1
            · dsimp only [n]; rw [← hc_n, hic, hc_n, hsp_c]; rfl
            · dsimp only [n]; rw [← ha_n]; exact hi_ab.1
            · dsimp only [n]; rw [← hb_n]; exact hi_ab.2
            · dsimp only [n]; rw [← hnP_n, hin, hc_n, hsp_c]; rfl
          rw [hif]; symm; rw [decide_eq_false_iff_not]; omega
        · have hit : T.intr i = true := by
            by_cases ha1' : i = T.a - 1
            · exact ha1' ▸ hia1
            · by_cases hb1' : i = T.b + 1
              · exact hb1' ▸ hib1
              · by_cases h1 : i < E.d - 1
                · have hm := (hmid (E.d - 1 - i) (by omega) (by omega)).1
                  rw [show E.d - 1 - (E.d - 1 - i) = i by omega] at hm; exact hm
                · by_cases h2 : i < T.a - 1
                  · have hm := (hmid (i - E.c) (by omega) (by omega)).2.1
                    rw [show E.c + (i - E.c) = i by omega] at hm; exact hm
                  · have hm := (hmid (T.nP - 1 - i) (by omega) (by omega)).2.2.1
                    rw [show T.nP - 1 - (T.nP - 1 - i) = i by omega] at hm; exact hm
          rw [hit]; symm; rw [decide_eq_true_iff]; omega)
    (fun i hi j hj _ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      by_cases he : (i = n + 1 ∧ j = 3 * n + 5) ∨ (i = 3 * n + 5 ∧ j = n + 1)
      · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hk_t]; symm; rw [decide_eq_true_iff]; left; exact ⟨rfl, rfl⟩
        · rw [(T.k22_symm _ _).trans hk_t]; symm; rw [decide_eq_true_iff]; right; exact ⟨rfl, rfl⟩
      · have hkf : T.k22 i j = false := by
          by_cases h1 : i ≠ n + 1 ∧ i ≠ 3 * n + 5
          · exact (T.k22Count_eq_zero_iff i).1 (hkc_zero_nonc1 i hi h1.1 h1.2) j
          · by_cases h2 : j ≠ n + 1 ∧ j ≠ 3 * n + 5
            · exact (T.k22_symm i j).trans ((T.k22Count_eq_zero_iff j).1
                (hkc_zero_nonc1 j hj h2.1 h2.2) i)
            · rcases (by omega : i = n + 1 ∧ j = n + 1 ∨
                i = 3 * n + 5 ∧ j = 3 * n + 5) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                exact T.k22_clean _ _ (Or.inl ⟨by omega, by omega⟩)
        rw [hkf]; symm; rw [decide_eq_false_iff_not]; omega)
    (fun s i hi ↦ by
      have hs : s = sq := Fin.ext (by have := s.2; have := sq.2; omega); subst hs
      have h0 : ((finCongr hnS1) s).1 = 0 := by have := ((finCongr hnS1) s).2; omega
      simp only [h0, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, true_and]
      by_cases h1 : i = n
      · rw [h1, hsp_d1_t]; simp
      · by_cases h2 : i = n + 2
        · rw [h2, hsp_c]; simp
        · rw [hsp_sq_o i h1 h2]; symm; rw [decide_eq_false_iff_not]; exact fun h ↦ h.elim h1 h2)
    (fun s₁ s₂ hne ↦ by exfalso; exact hne (Fin.ext (by have := s₁.2; have := s₂.2; omega)))

include hmax in
private lemma StandardEndData.layout4_consec_t1_lp_pos_deg4 (hd : E.d = T.ell) (hb1 : T.b = T.a + 1)
    (hlp1 : 1 ≤ E.lp) (ht1 : E.t = 1) {sq : Fin T.nS} (hsq : E.singQ = some sq)
    (hnS1 : T.nS = 1) (hi0 : T.intr 0 = false) (hia1 : T.intr (T.a - 1) = true)
    (hib1 : T.intr (T.b + 1) = true) (hi_ab : T.intr T.a = false ∧ T.intr T.b = false)
    (hmid : ∀ h, 1 ≤ h → h < E.lp →
      T.intr (E.d - 1 - h) = true ∧ T.intr (E.c + h) = true ∧ T.intr (T.nP - 1 - h) = true ∧
      T.k22Count (E.d - 1 - h) = 0 ∧ T.k22Count (E.c + h) = 0 ∧
      T.k22Count (T.nP - 1 - h) = 0 ∧
      T.spCount (E.d - 1 - h) = 0 ∧ T.spCount (E.c + h) = 0 ∧
      T.spCount (T.nP - 1 - h) = 0)
    (hsp_zero_nonbot : ∀ i < 3 * E.lp + 6,
      i ≠ E.lp → i ≠ E.lp + 1 → i ≠ E.lp + 2 → i ≠ 3 * E.lp + 5 → T.sp sq i = false)
    (hkc_zero_nonc1 : ∀ i < 3 * E.lp + 6, i ≠ E.lp + 1 → i ≠ 3 * E.lp + 5 →
      T.k22Count i = 0)
    (hM1_4 : ∀ y ∈ T.pSet (E.c - 1) ∪ T.singSet sq, T.toGraph.degree y = 4)
    (hic : T.intr E.c = !T.sp sq E.c) (hid1 : T.intr (E.d - 1) = !T.sp sq E.c)
    (hin : T.intr (T.nP - 1) = !T.sp sq E.c) :
    IsClassifiedMax4 T.toGraph := by
  let n := E.lp
  obtain ⟨ha2, hab, hb, hlp_eq, hc_eq, ha_eq, hbl, hN, ha_n, hb_n, hd1_n, hc1_n, hc_n, hnP_n⟩ :=
    E.layout4_consec_t1_arith hd hb1 ht1
  have hspec := E.ht1_spec sq hsq
  have hss_sq0 : T.singSingCount sq = 0 := by
    simp only [LRTemplate.singSingCount_eq_card]
    rw [card_eq_zero, filter_eq_empty_iff]
    intro s' _; have : s' = sq := Fin.ext (by have := s'.2; have := sq.2; omega)
    subst this; simp [T.singEdge_irrefl]
  have hsp_sq_d1 : T.sp sq n = T.sp sq (n + 2) := by
    have h := hspec.2.2.2.2.2.2.1; rw [hd1_n, hc_n] at h; exact h
  have hsp_sq_nP : T.sp sq (3 * n + 5) = !T.sp sq (n + 2) := by
    have h := hspec.2.2.2.2.2.1; rw [hnP_n, hc_n] at h; exact h
  have hk_c1_nP : T.k22 (n + 1) (3 * n + 5) = T.sp sq (n + 2) := by
    have h := hspec.2.2.2.2.1; rw [hc1_n, hnP_n, hc_n] at h; exact h
  cases hsp_c : T.sp sq (n + 2)
  · -- `sp sq (n + 2) = false` → `table1Col2 n`!
    have hsp_d1_f : T.sp sq n = false := hsp_sq_d1.trans hsp_c
    have hsp_nP_t : T.sp sq (3 * n + 5) = true := by rw [hsp_sq_nP, hsp_c]; rfl
    have hsp_c1_t : T.sp sq (n + 1) = true := by
      cases b : T.sp sq (n + 1)
      · exfalso
        have hspc_sq1 : T.singPairCount sq = 1 := by
          have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {3 * n + 5} := by
            ext i; simp only [mem_filter, mem_range, mem_singleton]
            refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_nP_t⟩⟩
            by_contra h5
            by_cases h1 : i = n
            · rw [h1, hsp_d1_f] at hs; cases hs
            · by_cases h2 : i = n + 1
              · rw [h2, b] at hs; cases hs
              · by_cases h3 : i = n + 2
                · rw [h3, hsp_c] at hs; cases hs
                · rw [hsp_zero_nonbot i (by omega) h1 h2 h3 h5] at hs; cases hs
          simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
        have := T.degree_sing_eq ha2 hab sq
        have := hM1_4 (.inr sq) (mem_union_right _ (mem_singleton_self _)); omega
      · rfl
    have hkc_all : ∀ i < 3 * n + 6, ∀ j < 3 * n + 6, T.k22 i j = false := fun i hi j hj ↦ by
      by_cases h1 : i ≠ n + 1 ∧ i ≠ 3 * n + 5
      · exact (T.k22Count_eq_zero_iff i).1 (hkc_zero_nonc1 i hi h1.1 h1.2) j
      · by_cases h2 : j ≠ n + 1 ∧ j ≠ 3 * n + 5
        · exact (T.k22_symm i j).trans ((T.k22Count_eq_zero_iff j).1
            (hkc_zero_nonc1 j hj h2.1 h2.2) i)
        · rcases (by omega : (i = n + 1 ∧ j = n + 1) ∨ (i = 3 * n + 5 ∧ j = 3 * n + 5) ∨
            (i = n + 1 ∧ j = 3 * n + 5) ∨ (i = 3 * n + 5 ∧ j = n + 1)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact T.k22_clean _ _ (Or.inl ⟨by omega, by omega⟩)
          · exact T.k22_clean _ _ (Or.inl ⟨by omega, by omega⟩)
          · exact hk_c1_nP.trans hsp_c
          · exact (T.k22_symm _ _).trans (hk_c1_nP.trans hsp_c)
    have hspc_c1_1 : T.spCount (n + 1) = 1 := by
      have f : univ.filter (fun s : Fin T.nS ↦ T.sp s (n + 1)) = {sq} :=
        eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp_c1_t⟩,
          fun s _ ↦ Fin.ext (by have := s.2; have := sq.2; omega)⟩
      simp only [LRTemplate.spCount_eq_card]; rw [f, card_singleton]
    have hi_c1 : T.intr (n + 1) = true := by
      obtain ⟨xc, hxc⟩ := T.pSet_nonempty (m := n + 1) (by omega)
      have hdc := (hM1_4 xc (mem_union_left _ ((show E.c - 1 = n + 1 by dsimp [n]; omega) ▸
        hxc))).symm.trans (T.degree_of_mem_pSet ha2 hab hb (by omega) hxc)
      simp only [LRTemplate.pairDegVal_eq_sum] at hdc
      simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show n + 1 + 1 < T.nP by omega, ↓reduceIte,
        show n + 1 ≠ T.a by omega, show n + 1 ≠ T.b by omega,
        or_self, hspc_c1_1,
        (T.k22Count_eq_zero_iff (n + 1)).2 (fun j ↦ by
          by_cases hj : j < 3 * n + 6
          · exact hkc_all (n + 1) (by omega) j hj
          · simp [LRTemplate.k22_eq_dite, show ¬ (j < T.nP) by omega])] at hdc
      cases b : T.intr (n + 1) <;> simp [b] at hdc ⊢
    refine IsClassifiedMax4.of_infinite34 (Or.inr (Or.inl ⟨n, rfl⟩)) ?_
    simp only [table1Col2_eq_mk]
    exact T.iso_mkLRTemplate hN ha_n hb_n (finCongr hnS1)
      (fun i hi ↦ by
        simp only [List.mem_append, List.mem_range'_1]
        by_cases h0 : i = 0
        · subst h0; rw [hi0]; symm; rw [decide_eq_false_iff_not]; omega
        · by_cases hX : i = 2 * n + 3 ∨ i = 2 * n + 4
          · rcases hX with rfl | rfl
            · rw [← ha_n, hi_ab.1]; symm; rw [decide_eq_false_iff_not]; omega
            · rw [← hb_n, hi_ab.2]; symm; rw [decide_eq_false_iff_not]; omega
          · have hit : T.intr i = true := by
              by_cases ha1' : i = T.a - 1
              · exact ha1' ▸ hia1
              · by_cases hb1' : i = T.b + 1
                · exact hb1' ▸ hib1
                · by_cases hc1' : i = n + 1
                  · exact hc1' ▸ hi_c1
                  · by_cases hd1' : i = E.d - 1
                    · rw [hd1', hid1, hc_n, hsp_c]; rfl
                    · by_cases hc' : i = E.c
                      · rw [hc', hic, hc_n, hsp_c]; rfl
                      · by_cases hn' : i = T.nP - 1
                        · rw [hn', hin, hc_n, hsp_c]; rfl
                        · by_cases h1 : i < E.d - 1
                          · simpa [show E.d - 1 - (E.d - 1 - i) = i by omega] using
                              (hmid (E.d - 1 - i) (by omega) (by omega)).1
                          · by_cases h2 : i < T.a - 1
                            · simpa [show E.c + (i - E.c) = i by omega] using
                                (hmid (i - E.c) (by omega) (by omega)).2.1
                            · simpa [show T.nP - 1 - (T.nP - 1 - i) = i by omega] using
                                (hmid (T.nP - 1 - i) (by omega) (by omega)).2.2.1
            rw [hit]; symm; rw [decide_eq_true_iff]; omega)
      (fun i hi j hj _ ↦ by simpa using hkc_all i hi j hj)
      (fun s i hi ↦ by
        have hs : s = sq := Fin.ext (by have := s.2; have := sq.2; omega); subst hs
        have h0 : ((finCongr hnS1) s).1 = 0 := by have := ((finCongr hnS1) s).2; omega
        simp only [h0, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, true_and]
        by_cases h1 : i = n + 1
        · rw [h1, hsp_c1_t]; simp
        · by_cases h5 : i = 3 * n + 5
          · rw [h5, hsp_nP_t]; simp
          · by_cases hn' : i = n
            · rw [hn', hsp_d1_f]; symm; rw [decide_eq_false_iff_not]; omega
            · by_cases hn2' : i = n + 2
              · rw [hn2', hsp_c]; symm; rw [decide_eq_false_iff_not]; omega
              · rw [hsp_zero_nonbot i hi hn' h1 hn2' h5]; symm; rw [decide_eq_false_iff_not]
                exact fun h ↦ h.elim h1 h5)
      (fun s₁ s₂ hne ↦ by exfalso; exact hne (Fin.ext (by have := s₁.2; have := s₂.2; omega)))
  · -- `sp sq (n + 2) = true` → `table1Col1 (n - 1)`!
    exact E.layout4_consec_t1_lp_pos_deg4_true hmax hd hb1 hlp1 ht1 hsq hnS1 hi0 hia1 hib1 hi_ab
      hmid hkc_zero_nonc1 hic hid1 hin hsp_c

include hmax in
private lemma StandardEndData.layout4_consec_t1_lp_pos (hd : E.d = T.ell) (hb1 : T.b = T.a + 1)
    (hlp1 : 1 ≤ E.lp) (ht1 : E.t = 1) {sq : Fin T.nS} (hsq : E.singQ = some sq)
    (hnS1 : T.nS = 1) (hi0 : T.intr 0 = false) (hia1 : T.intr (T.a - 1) = true)
    (hib1 : T.intr (T.b + 1) = true) (hi_ab : T.intr T.a = false ∧ T.intr T.b = false)
    (hspc0 : T.spCount 0 = 0) (hspca1 : T.spCount (T.a - 1) = 0)
    (hsp_ab : T.spCount T.a = 0 ∧ T.spCount T.b = 0)
    (hkc_a1b1 : T.k22Count (T.a - 1) = 0 ∧ T.k22Count (T.b + 1) = 0)
    (hkc_all_p : ∀ i < T.nP, i = 0 ∨ i = T.a - 1 ∨ i = T.a ∨ i = T.b ∨ i = T.b + 1 →
      T.k22Count i = 0)
    (hdeg_B0 : ∀ x ∈ E.chainClass 0, T.toGraph.degree x = 3)
    (hmid : ∀ h, 1 ≤ h → h < E.lp →
      T.intr (E.d - 1 - h) = true ∧ T.intr (E.c + h) = true ∧ T.intr (T.nP - 1 - h) = true ∧
      T.k22Count (E.d - 1 - h) = 0 ∧ T.k22Count (E.c + h) = 0 ∧
      T.k22Count (T.nP - 1 - h) = 0 ∧
      T.spCount (E.d - 1 - h) = 0 ∧ T.spCount (E.c + h) = 0 ∧
      T.spCount (T.nP - 1 - h) = 0)
    (hM1_deg24 : (∀ y ∈ T.pSet (E.c - 1) ∪ T.singSet sq, T.toGraph.degree y = 2) ∨
      (∀ y ∈ T.pSet (E.c - 1) ∪ T.singSet sq, T.toGraph.degree y = 4))
    (hic : T.intr E.c = !T.sp sq E.c) (hid1 : T.intr (E.d - 1) = !T.sp sq E.c)
    (hin : T.intr (T.nP - 1) = !T.sp sq E.c)
    (hkc_d1 : T.k22Count (E.d - 1) = 0) (hkc_c : T.k22Count E.c = 0) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨_, hlp_eq, hc_eq, ha_eq, _, _, _, hchain0, _, _⟩ := E.d_eq_ell_setup hd
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let n := E.lp
  have hsp_zero_nonbot : ∀ i < 3 * n + 6,
      i ≠ n → i ≠ n + 1 → i ≠ n + 2 → i ≠ 3 * n + 5 → T.sp sq i = false := by
    intro i hi hnn hnn1 hnn2 hnn5
    by_cases h0 : i = 0
    · exact h0 ▸ (T.spCount_eq_zero_iff 0).1 hspc0 sq
    · by_cases ha1' : i = T.a - 1
      · exact ha1' ▸ (T.spCount_eq_zero_iff _).1 hspca1 sq
      · by_cases hab' : i = T.a ∨ i = T.b
        · rcases hab' with rfl | rfl
          · exact (T.spCount_eq_zero_iff T.a).1 hsp_ab.1 sq
          · exact (T.spCount_eq_zero_iff T.b).1 hsp_ab.2 sq
        · by_cases hb1' : i = T.b + 1
          · obtain ⟨xb, hxb⟩ := T.pSet_nonempty (m := T.b + 1) (by omega)
            have hdb := (hdeg_B0 xb (hchain0 ▸ mem_union_right _
              (mem_union_right _ hxb))).symm.trans
              (T.degree_of_mem_pSet ha2 hab hb (by omega) hxb)
            simp only [LRTemplate.pairDegVal_eq_sum] at hdb
            simp only [show 0 < T.b + 1 by omega, show T.b + 1 + 1 < T.nP by omega,
              show T.b + 1 ≠ 0 by omega, ↓reduceIte, show T.b + 1 ≠ T.a by omega,
              show T.b + 1 ≠ T.b by omega, or_self, hib1, Bool.toNat_true, hkc_a1b1.2] at hdb
            exact hb1' ▸ (T.spCount_eq_zero_iff _).1 (by omega) sq
          · by_cases h1 : i < E.d - 1
            · have hsc := (hmid (E.d - 1 - i) (by omega) (by omega)).2.2.2.2.2.2.1
              rw [show E.d - 1 - (E.d - 1 - i) = i by omega] at hsc
              exact (T.spCount_eq_zero_iff i).1 hsc sq
            · by_cases h2 : i < T.a - 1
              · have hsc := (hmid (i - E.c) (by omega) (by omega)).2.2.2.2.2.2.2.1
                rw [show E.c + (i - E.c) = i by omega] at hsc
                exact (T.spCount_eq_zero_iff i).1 hsc sq
              · have hsc := (hmid (T.nP - 1 - i) (by omega) (by omega)).2.2.2.2.2.2.2.2
                rw [show T.nP - 1 - (T.nP - 1 - i) = i by omega] at hsc
                exact (T.spCount_eq_zero_iff i).1 hsc sq
  have hkc_zero_nonc1 : ∀ i < 3 * n + 6, i ≠ n + 1 → i ≠ 3 * n + 5 →
      T.k22Count i = 0 := fun i hi hn1 hnn5 ↦ by
    by_cases h0 : i = 0 ∨ i = T.a - 1 ∨ i = T.a ∨ i = T.b ∨ i = T.b + 1
    · exact hkc_all_p i (by omega) h0
    · by_cases hb' : i = E.d - 1 ∨ i = E.c
      · rcases hb' with rfl | rfl; exacts [hkc_d1, hkc_c]
      · by_cases h1 : i < E.d - 1
        · simpa [show E.d - 1 - (E.d - 1 - i) = i by omega] using
            (hmid (E.d - 1 - i) (by omega) (by omega)).2.2.2.1
        · by_cases h2 : i < T.a - 1
          · simpa [show E.c + (i - E.c) = i by omega] using
              (hmid (i - E.c) (by omega) (by omega)).2.2.2.2.1
          · simpa [show T.nP - 1 - (T.nP - 1 - i) = i by omega] using
              (hmid (T.nP - 1 - i) (by omega) (by omega)).2.2.2.2.2.1
  rcases hM1_deg24 with hM1_2 | hM1_4
  · exact E.layout4_consec_t1_lp_pos_deg2 hmax hd hb1 hlp1 ht1 hsq hnS1 hi0 hia1 hib1 hi_ab
      hmid hsp_zero_nonbot hkc_zero_nonc1 hM1_2 hic hid1 hin
  · exact E.layout4_consec_t1_lp_pos_deg4 hmax hd hb1 hlp1 ht1 hsq hnS1 hi0 hia1 hib1 hi_ab
      hmid hsp_zero_nonbot hkc_zero_nonc1 hM1_4 hic hid1 hin

include hmax in
theorem StandardEndData.lem_d_eq_l_layout4_consec (hd : E.d = T.ell)
    (hsp_B₀ : IsSplitPair T.toGraph (E.q - T.ell) (T.c4 0) (E.chainClass 0))
    (hb1 : T.b = T.a + 1) (hK_pos : 0 < E.lp + E.t) (ha3 : 3 ≤ T.a)
    (hk_ab : T.k22 (T.a - 1) (T.b + 1) = false)
    (hi0 : T.intr 0 = false) (hia1 : T.intr (T.a - 1) = true)
    (hib1 : T.intr (T.b + 1) = true)
    (hspc0 : T.spCount 0 = 0) (hspca1 : T.spCount (T.a - 1) = 0)
    (hsp_sq2_f : T.ell = 1 → E.t = 1 → ∀ sq, E.singQ = some sq → T.sp sq 2 = false)
    (hdeg_B0 : ∀ x ∈ E.chainClass 0, T.toGraph.degree x = 3) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hell_pos, hlp_eq, hc_eq, ha_eq, hj0_eq, hj0_ge1, hj0_lt, hchain0, _, hπ_j0⟩ :=
    E.d_eq_ell_setup hd
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨hj0_ge2, hdeg_U1, hi_ab, hsp_ab, hkc_a1b1, hstep1, gc4_B0, gB0_U1, gB0_ch1, gc4_ch1,
      hB0_cl, hB0_zero⟩ :=
    E.layout4_base_degs hmax hd hsp_B₀ hK_pos ha3 hk_ab hi0 hia1 hib1 hsp_sq2_f hdeg_B0
  let j₀ := E.q - T.ell
  let U₁ := T.c4 0 ∪ E.chainClass 0
  have d_c4_B0 : Disjoint (T.c4 0) (E.chainClass 0) :=
    disjoint_of_mem_colorPartition hsp_B₀.mem_left hsp_B₀.mem_right hsp_B₀.2.1
  have gc4_U1 : classDeg T.toGraph (T.c4 0) U₁ = some 3 := by
    have gc4_self : classDeg T.toGraph (T.c4 0) (T.c4 0) = some 1 := by
      simp only [LRTemplate.c4_eq_union]
      refine classDeg_union_left ?_ ?_
      · simpa [hi_ab.1] using classDeg_union_right (T.pSet_disjoint (by omega))
          (T.classDeg_pSet_self ha2 hab (by omega))
          (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl hb1.symm))
      · simpa [hi_ab.2] using classDeg_union_right (T.pSet_disjoint (by omega))
          (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr hb1.symm))
          (T.classDeg_pSet_self ha2 hab (by omega))
    simpa using classDeg_union_right d_c4_B0 gc4_self gc4_B0
  have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by omega
  have hj1_add : (j₀ - 1) + 1 = j₀ := by omega
  obtain ⟨_, _, _, hCr_j1, hπ_j1⟩ :=
    splitClass_eq_union_of_isSplitPair hT.isLR hj1_lt (by simpa [hj1_add] using hsp_B₀)
  rw [hj1_add] at hπ_j1
  have hCr_j1' : splitClass hT.isLR (j₀ - 1) hj1_lt = U₁ := by convert hCr_j1 using 2; omega
  have hU1_mem : U₁ ∈ colorPartition T.toGraph (j₀ - 1) := by rw [hπ_j1]; exact mem_insert_self _ _
  have hch_mem_j0 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph j₀ := by
    intro k hk; rw [hπ_j0]
    by_cases hkl : k ≤ E.lp
    · exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨k, mem_Iic.2 hkl, rfl⟩
    · have ht1 : E.t = 1 := by have := E.ht; omega
      obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
      have hk_eq : k = E.lp + 1 := by omega
      subst hk_eq
      exact mem_union_right _ (by
        simp [StandardEndData.chainClass_eq_ite, StandardEndData.mt_eq_cases,
          show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq])
  have hch_mem_j1 : ∀ k, 1 ≤ k → k ≤ E.lp + E.t →
      E.chainClass k ∈ colorPartition T.toGraph (j₀ - 1) := fun k hk1 hk2 ↦ by
    rw [hπ_j1]
    refine mem_insert_of_mem (mem_erase.2
      ⟨fun e ↦ (by have := E.chainClass_inj hk2 (Nat.zero_le _) e; omega),
      mem_erase.2 ⟨fun e ↦ ?_, hch_mem_j0 k hk2⟩⟩)
    have hc := congrArg Finset.card e; rw [E.chainClass_card hk2] at hc
    simp only [LRTemplate.c4_eq_union] at hc
    rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
      T.card_pSet (by omega), T.card_pSet (by omega)] at hc
    split_ifs at hc <;> omega
  have hU1_ne_ch : ∀ k, 1 ≤ k → k ≤ E.lp + E.t → U₁ ≠ E.chainClass k := fun k hk1 hk2 e ↦ by
    have hc := congrArg Finset.card e
    rw [card_union_of_disjoint d_c4_B0, E.chainClass_card (Nat.zero_le _),
      E.chainClass_card hk2] at hc
    simp only [LRTemplate.c4_eq_union] at hc
    rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
      T.card_pSet (by omega), T.card_pSet (by omega)] at hc
    split_ifs at hc <;> omega
  have hsub_U1 : T.c4 0 ⊆ splitClass hT.isLR (j₀ - 1) hj1_lt ∧
      E.chainClass 0 ⊆ splitClass hT.isLR (j₀ - 1) hj1_lt := by
    rw [hCr_j1']; exact ⟨subset_union_left, subset_union_right⟩
  have hu_U1 := isUnbalancedWrt_of_subsets hsub_U1.1 hsub_U1.2 gc4_U1 gB0_U1 (by decide)
  have hu_ch1 := isUnbalancedWrt_of_subsets hsub_U1.1 hsub_U1.2 gc4_ch1 gB0_ch1 (by decide)
  have hsp_j1 : IsSplitPair T.toGraph (j₀ - 1) U₁ (E.chainClass 1) :=
    (isSplitPair_of_two_unbalanced hT.isLR (by omega) hj1_lt
      hU1_mem (hch_mem_j1 1 le_rfl hK_pos) (hU1_ne_ch 1 le_rfl hK_pos) hu_U1 hu_ch1).1
  have hU1_zero : ∀ C ∈ colorPartition T.toGraph (j₀ - 1),
      C ≠ U₁ → C ≠ E.chainClass 1 → classDeg T.toGraph U₁ C = some 0 := fun C hC hnU hn1 ↦ by
    have gc4_C : classDeg T.toGraph (T.c4 0) C = some 0 :=
      classDeg_eq_some_iff.2 ⟨nonempty_of_mem_colorPartition hsp_B₀.mem_left, fun x hx ↦
        (adj_mem_and_degInto_zero_of_degInto_eq_degree
          (((classDeg_eq_some_iff.1 gc4_U1).2 x hx).trans
            (hdeg_U1 x (mem_union_left _ hx)).symm)).2 C
          (disjoint_of_mem_colorPartition hU1_mem hC hnU.symm)⟩
    exact classDeg_union_left gc4_C (hB0_zero C hC hnU hn1)
  have hU1_no_sing : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∉ U₁ := fun s hs ↦ by
    rw [show U₁ = T.c4 0 ∪ (T.pSet 0 ∪ T.c4 1) by simp [U₁, hchain0]] at hs
    simp only [LRTemplate.c4_eq_union] at hs; simp only [mem_union] at hs
    rcases hs with (h | h) | (h | h | h) <;>
      (simp only [LRTemplate.pSet_eq_dite,
        LRTemplate.pairSet_eq_pair] at h; split_ifs at h <;> simp at h)
  have hkc_all_p : ∀ i < T.nP, i = 0 ∨ i = T.a - 1 ∨ i = T.a ∨ i = T.b ∨ i = T.b + 1 →
      T.k22Count i = 0 := fun i _ h ↦ by
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact (T.k22Count_eq_zero_iff 0).2 fun j ↦ (hT.k22_zero_at_zero hmax j).1
    · exact hkc_a1b1.1
    · exact (T.k22Count_eq_zero_iff T.a).2 fun j ↦ (hT.k22_zero_at_a hmax j).1
    · exact (T.k22Count_eq_zero_iff T.b).2 fun j ↦ (hT.k22_zero_at_b_of_ell_pos hmax hell_pos j).1
    · exact hkc_a1b1.2
  by_cases hlp0 : E.lp = 0
  · -- **`E.lp = 0, E.t = 1`** (`ell = 1, a = 3, b = 4, nP = 6`) → `oddLR23_4 0` / `table1Col2 0`
    have ht1 : E.t = 1 := by have := E.ht; omega
    have hl1 : T.ell = 1 := by omega
    have ha_3 : T.a = 3 := by omega
    have hb_4 : T.b = 4 := by omega
    have hnP6 : T.nP = 6 := by omega
    have hc2 : E.c = 2 := by omega
    obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
    have hspec := E.ht1_spec sq hsq
    have hsp_sq2 : T.sp sq 2 = false := hsp_sq2_f hl1 ht1 sq hsq
    have hsp_sq5 : T.sp sq 5 = true := by
      have := hspec.2.2.2.2.2.1; rw [show T.nP - 1 = 5 by omega, hc2, hsp_sq2] at this; exact this
    have hk15 : T.k22 1 5 = false := by
      have := hspec.2.2.2.2.1
      simpa [show E.c - 1 = 1 by omega, show T.nP - 1 = 5 by omega, hc2, hsp_sq2] using this
    let M1 := T.pSet 1 ∪ T.singSet sq
    have hch1_eq : E.chainClass 1 = M1 := by
      simp [StandardEndData.chainClass_eq_ite, hlp0, show E.c - 1 = 1 by omega, hsq, M1]
    rw [hch1_eq] at hsp_j1 hB0_cl
    rcases isSplitPair_dichotomy hT.isLR (by omega) (by omega : j₀ - 1 < Fintype.card (LRVertex T))
        hsp_j1 with ⟨_, huniv, hdiff⟩ | ⟨hj1_ge2, _, hsame⟩
    · -- `U₁ ∪ M1 = univ` → `T.nS = 1`, `deg(M1) ∈ {2, 4}`!
      have hnS1 : T.nS = 1 := by
        have hpos := Fin.pos sq
        by_contra hne1
        obtain ⟨s', hs'_ne⟩ : ∃ s' : Fin T.nS, s' ≠ sq := by
          by_cases h0 : sq.1 = 0
          · exact ⟨⟨1, by omega⟩, fun e ↦ by have := congrArg Fin.val e; simp [h0] at this⟩
          · exact ⟨⟨0, by omega⟩, fun e ↦ h0 (congrArg Fin.val e).symm⟩
        have hm : (.inr s' : LRVertex T) ∈ U₁ ∪ M1 := huniv ▸ mem_univ _
        rcases mem_union.1 hm with hU | hM
        · exact hU1_no_sing s' hU
        · rcases mem_union.1 hM with hp | hs
          · simp [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at hp
            split_ifs at hp <;> simp at hp
          · exact hs'_ne (Sum.inr.inj (mem_singleton.1 hs))
      have hM1_deg : ∀ y ∈ M1, T.toGraph.degree y = T.toGraph.degree (.inr sq) := fun y hy ↦ by
        obtain ⟨x₀, hx₀⟩ := E.chainClass_nonempty (m := 0) (Nat.zero_le _)
        have hsq_M1 : (.inr sq : LRVertex T) ∈ M1 := mem_union_right _ (mem_singleton_self _)
        have hd_y_ne3 : T.toGraph.degree y ≠ 3 := fun e ↦
          hdiff x₀ (mem_union_right _ hx₀) y hy ((hdeg_B0 x₀ hx₀).trans e.symm)
        have hd_sq_ne3 : T.toGraph.degree (.inr sq) ≠ 3 := fun e ↦
          hdiff x₀ (mem_union_right _ hx₀) (.inr sq) hsq_M1 ((hdeg_B0 x₀ hx₀).trans e.symm)
        have hle_y := hmax y
        have hle_sq := hmax (.inr sq)
        have hge_y : 2 ≤ T.toGraph.degree y := by
          rcases mem_union.1 hy with hp | hs
          · rw [T.degree_of_mem_pSet ha2 hab hb (by omega) hp]
            simp only [LRTemplate.pairDegVal_eq_sum]
            simp only [show 0 < 1 by decide, show 1 + 1 < T.nP by omega,
              show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; omega
          · rw [mem_singleton.1 hs, T.degree_sing_eq ha2 hab sq]
            have : 1 ≤ T.singPairCount sq := card_pos.2 ⟨5, mem_filter.2 ⟨mem_range.2 (by omega),
              hsp_sq5⟩⟩
            omega
        have hge_sq : 2 ≤ T.toGraph.degree (.inr sq) := by
          rw [T.degree_sing_eq ha2 hab sq]
          have : 1 ≤ T.singPairCount sq := card_pos.2 ⟨5, mem_filter.2 ⟨mem_range.2 (by omega),
            hsp_sq5⟩⟩
          omega
        by_contra hne
        exact not_three_degrees_of_isLongRefinement hT.isLR (u₁ := x₀) (u₂ := y) (u₃ := .inr sq)
          (by rw [hdeg_B0 x₀ hx₀]; exact hd_y_ne3.symm)
          (by rw [hdeg_B0 x₀ hx₀]; exact hd_sq_ne3.symm) hne
      have hsp_sq_other : ∀ i < 6, i ≠ 1 → i ≠ 5 → T.sp sq i = false := fun i hi hn1 hn5 ↦ by
        rcases (by omega : i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl
        · exact (T.spCount_eq_zero_iff 0).1 hspc0 sq
        · exact hsp_sq2
        · exact (T.spCount_eq_zero_iff 3).1 (ha_3 ▸ hsp_ab.1) sq
        · exact (T.spCount_eq_zero_iff 4).1 (hb_4 ▸ hsp_ab.2) sq
      have hkc_all6 : ∀ i < 6, ∀ j < 6, T.k22 i j = false := fun i hi j hj ↦ by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl
        · exact (T.k22Count_eq_zero_iff 0).1 (hkc_all_p 0 (by omega) (Or.inl rfl)) j
        · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
            rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hT.k22_zero_at_zero hmax 1).2
          · exact T.k22_clean 1 1 (Or.inl ⟨by omega, by omega⟩)
          · exact T.k22_clean 1 2 (Or.inl ⟨by omega, by omega⟩)
          · exact ha_3 ▸ (hT.k22_zero_at_a hmax 1).2
          · exact hb_4 ▸ (hT.k22_zero_at_b_of_ell_pos hmax hell_pos 1).2
          · exact hk15
        · exact (T.k22Count_eq_zero_iff 2).1
            (hkc_all_p 2 (by omega) (Or.inr (Or.inl (by omega)))) j
        · exact (T.k22Count_eq_zero_iff 3).1
            (hkc_all_p 3 (by omega) (Or.inr (Or.inr (Or.inl (by omega))))) j
        · exact (T.k22Count_eq_zero_iff 4).1
            (hkc_all_p 4 (by omega) (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) j
        · exact (T.k22Count_eq_zero_iff 5).1
            (hkc_all_p 5 (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))) j
      have hss_sq0 : T.singSingCount sq = 0 := by
        simp only [LRTemplate.singSingCount_eq_card]
        rw [card_eq_zero, filter_eq_empty_iff]
        intro s' _; have : s' = sq := Fin.ext (by have := s'.2; have := sq.2; omega)
        subst this; simp [T.singEdge_irrefl]
      obtain ⟨x₁, hx₁⟩ := T.pSet_nonempty (m := 1) (by omega)
      have hd1_eq : T.toGraph.degree x₁ = T.toGraph.degree (.inr sq) :=
        hM1_deg x₁ (mem_union_left _ hx₁)
      rw [T.degree_of_mem_pSet ha2 hab hb (by omega) hx₁, T.degree_sing_eq ha2 hab sq,
        hss_sq0, add_zero] at hd1_eq
      simp only [LRTemplate.pairDegVal_eq_sum] at hd1_eq
      simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 1 + 1 < T.nP by omega, ↓reduceIte,
        show 1 ≠ T.a by omega, show 1 ≠ T.b by omega, or_self,
        (T.k22Count_eq_zero_iff 1).2 (fun j ↦ by
          by_cases hj : j < 6
          · exact hkc_all6 1 (by decide) j hj
          · simp [LRTemplate.k22_eq_dite, show ¬ (j < T.nP) by omega])] at hd1_eq
      cases hsp1 : T.sp sq 1
      · -- `sp sq 1 = false` → `oddLR23_4 0`!
        have hspc_sq1 : T.singPairCount sq = 1 := by
          have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {5} := by
            ext i; simp only [mem_filter, mem_range, mem_singleton]
            refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_sq5⟩⟩
            by_contra hn5
            by_cases h1 : i = 1
            · rw [h1, hsp1] at hs; cases hs
            · rw [hsp_sq_other i (by omega) h1 hn5] at hs; cases hs
          simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
        have hspc1_0 : T.spCount 1 = 0 := (T.spCount_eq_zero_iff 1).2 fun s ↦ by
          have : s = sq := Fin.ext (by have := s.2; have := sq.2; omega); subst this; exact hsp1
        have hi1 : T.intr 1 = false := by
          cases b : T.intr 1 <;> simp [b, hspc_sq1, hspc1_0] at hd1_eq ⊢
        refine IsClassifiedMax4.of_odd23 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0,
          rfl⟩)))))) ?_
        exact T.iso_oddString_of_spec (oddLR23_4_wordSpec 0) hnP6 hnS1 ha_3 hb_4
          (fun i hi ↦ by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
              rfl | rfl | rfl | rfl | rfl | rfl
            · simp [hi0, oddLR23_4_sym_eq_ite, LRSymbol.internalAt_eq_cases]
            · simp [hi1, oddLR23_4_sym_eq_ite, LRSymbol.internalAt_eq_cases]
            · simp [(show T.a - 1 =
              2 by omega) ▸ hia1, oddLR23_4_sym_eq_ite, LRSymbol.internalAt_eq_cases]
            · simp [ha_3 ▸ hi_ab.1, oddLR23_4_sym_eq_ite, LRSymbol.internalAt_eq_cases]
            · simp [hb_4 ▸ hi_ab.2, oddLR23_4_sym_eq_ite, LRSymbol.internalAt_eq_cases]
            · simp [(show T.b + 1 =
              5 by omega) ▸ hib1, oddLR23_4_sym_eq_ite, LRSymbol.internalAt_eq_cases])
          hkc_all6
          (fun s i hi ↦ by
            have hs : s = sq := Fin.ext (by have := s.2; have := sq.2; omega); subst hs
            by_cases h5 : i = 5
            · simp [h5, hsp_sq5]
            · by_cases h1 : i = 1
              · simp [h1, hsp1]
              · simp [h5, hsp_sq_other i hi h1 h5])
      · -- `sp sq 1 = true` → `table1Col2 0`!
        have hspc_sq2 : T.singPairCount sq = 2 := by
          have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {1, 5} := by
            ext i; simp only [mem_filter, mem_range, mem_insert, mem_singleton]
            refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp [hnP6, hsp1,
              hsp_sq5]⟩
            by_contra hn; push Not at hn
            rw [hsp_sq_other i (by omega) hn.1 hn.2] at hs; cases hs
          simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_pair (by decide)]
        have hspc1_1 : T.spCount 1 = 1 := by
          have f : univ.filter (fun s : Fin T.nS ↦ T.sp s 1) = {sq} :=
            eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp1⟩,
              fun s _ ↦ Fin.ext (by have := s.2; have := sq.2; omega)⟩
          simp only [LRTemplate.spCount_eq_card]; rw [f, card_singleton]
        have hi1 : T.intr 1 = true := by
          cases b : T.intr 1 <;> simp [b, hspc_sq2, hspc1_1] at hd1_eq ⊢
        refine IsClassifiedMax4.of_infinite34 (Or.inr (Or.inl ⟨0, rfl⟩)) ?_
        simp only [table1Col2_eq_mk]
        exact T.iso_mkLRTemplate hnP6 ha_3 hb_4 (finCongr hnS1)
          (fun i hi ↦ by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
              rfl | rfl | rfl | rfl | rfl | rfl
            · simp [hi0]
            · simp [hi1]
            · simp [(show T.a - 1 = 2 by omega) ▸ hia1]
            · simp [ha_3 ▸ hi_ab.1]
            · simp [hb_4 ▸ hi_ab.2]
            · simp [(show T.b + 1 = 5 by omega) ▸ hib1])
          (fun i hi j hj _ ↦ by simpa using hkc_all6 i hi j hj)
          (fun s i hi ↦ by
            have hs : s = sq := Fin.ext (by have := s.2; have := sq.2; omega); subst hs
            have h0 : ((finCongr hnS1) s).1 = 0 := by have := ((finCongr hnS1) s).2; omega
            simp only [h0, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, true_and]
            by_cases h1 : i = 1
            · simp [h1, hsp1]
            · by_cases h5 : i = 5
              · simp [h5, hsp_sq5]
              · simp [h1, h5, hsp_sq_other i hi h1 h5])
          (fun s₁ s₂ hne ↦ by exfalso; exact hne (Fin.ext (by have := s₁.2; have := s₂.2; omega)))
    · -- `U₁ ∪ M1 ≠ univ`, `deg(M1) = 3` → refuted by `not_extra_sing_of_deg3_split_M1`!
      exfalso
      obtain ⟨x₀, hx₀⟩ := E.chainClass_nonempty (m := 0) (Nat.zero_le _)
      have hdeg_Cr : ∀ x ∈ U₁ ∪ M1, T.toGraph.degree x = 3 := fun x hx ↦
        (hsame x hx x₀ (mem_union_left _ (mem_union_right _ hx₀))).trans (hdeg_B0 x₀ hx₀)
      refine E.not_extra_sing_of_deg3_split_M1 hmax (r := j₀ - 2) (by omega) (by omega) hsq
        (show IsSplitPair T.toGraph (j₀ - 2 + 1) U₁ (T.pSet (E.c - 1) ∪ T.singSet sq) by
          rw [show j₀ - 2 + 1 = j₀ - 1 by omega, show E.c - 1 = 1 by omega]; exact hsp_j1)
        (Or.inl rfl)
        (fun i hi ↦ by
          rw [union_empty, show E.c - 1 = 1 by omega]
          intro x hx
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
            rfl | rfl | rfl | rfl | rfl | rfl
          · exact mem_union_left _ (mem_union_right _ (hchain0 ▸ mem_union_left _ hx))
          · exact mem_union_right _ (mem_union_left _ hx)
          · exact mem_union_left _ (mem_union_right _ (hchain0 ▸ mem_union_right _
              (mem_union_left _ (by rwa [show T.a - 1 = 2 by omega]))))
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (ha_3 ▸ hx)))
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (hb_4 ▸ hx)))
          · exact mem_union_left _ (mem_union_right _ (hchain0 ▸ mem_union_right _
              (mem_union_right _ (by rwa [show T.b + 1 = 5 by omega])))))
        (fun s hs ↦ by
          rw [show E.c - 1 = 1 by omega] at hs
          rcases mem_union.1 hs with hU | hM
          · exact absurd hU (hU1_no_sing s)
          · rcases mem_union.1 hM with hp | hss
            · simp [LRTemplate.pSet_eq_dite,
              LRTemplate.pairSet_eq_pair] at hp; split_ifs at hp <;> simp at hp
            · exact Sum.inr.inj (mem_singleton.1 hss))
        (fun s hs ↦ absurd hs (notMem_empty _))
        (by simpa [M1, show E.c - 1 = 1 by omega] using hdeg_Cr)
        (fun u hu ↦ by
          rw [union_empty, show E.c - 1 = 1 by omega]
          rcases mem_union.1 hu with huc | hub
          · have hge := degInto_mono (G := T.toGraph) (subset_union_left : U₁ ⊆ U₁ ∪ M1) u
            rw [(classDeg_eq_some_iff.1 gc4_U1).2 u huc] at hge
            have hle := (degInto_le_degree (U₁ ∪ M1) u).trans (hdeg_U1 u hu).le
            dsimp [M1] at hge hle; omega
          · exact hB0_cl u hub)
        (fun z hz ↦ absurd hz (notMem_empty _))
  · -- **`1 ≤ E.lp`** (`T.b = T.a + 1`): apply `E.terminal_of_one_chain` at `j = j₀ - 1, m₀ = 1`!
    have hlp1 : 1 ≤ E.lp := by omega
    have hBm1_zero : 1 < E.lp + E.t → ∀ C ∈ colorPartition T.toGraph (j₀ - 1),
        C ≠ U₁ → C ≠ E.chainClass 1 → C ≠ E.chainClass 2 →
        classDeg T.toGraph (E.chainClass 1) C = some 0 := fun hlt C hC hnU hn1 hn2 ↦ by
      have hC_j0 : C ∈ colorPartition T.toGraph j₀ := by
        rw [hπ_j1, mem_insert] at hC
        rcases hC with rfl | hCe
        · exact absurd rfl hnU
        · exact (mem_erase.1 (mem_erase.1 hCe).2).2
      have hne0 : C ≠ E.chainClass 0 := by
        rw [hπ_j1, mem_insert] at hC
        rcases hC with rfl | hCe
        · exact absurd rfl hnU
        · exact (mem_erase.1 hCe).1
      exact (E.chainClass_other_zero hmax (j := j₀) (by dsimp [j₀]; omega) hch_mem_j0
        le_rfl hlp1 hC_j0 hne0 hn1 (fun _ ↦ hn2)).1
    have hpairs : ∀ i < T.nP, T.pSet i ⊆ E.oneChainSet U₁ 1 (E.lp + E.t) := fun i hi x hx ↦ by
      by_cases hi0' : i = 0
      · subst hi0'; exact mem_union_left _ (mem_union_right _ (hchain0 ▸ mem_union_left _ hx))
      · by_cases hi_ab : i = T.a ∨ i = T.b
        · rcases hi_ab with rfl | rfl
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hx))
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hx))
        · by_cases hi_a1b1 : i = T.a - 1 ∨ i = T.b + 1
          · rcases hi_a1b1 with rfl | rfl
            · exact mem_union_left _ (mem_union_right _
                (hchain0 ▸ mem_union_right _ (mem_union_left _ hx)))
            · exact mem_union_left _ (mem_union_right _
                (hchain0 ▸ mem_union_right _ (mem_union_right _ hx)))
          · by_cases hi_c1 : E.t = 1 ∧ i = E.c - 1
            · obtain ⟨ht1, rfl⟩ := hi_c1
              obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
              have hch_end : E.chainClass (E.lp + 1) = T.pSet (E.c - 1) ∪ T.singSet sq := by
                simp [StandardEndData.chainClass_eq_ite, show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq]
              exact mem_union_right _ (mem_biUnion.2 ⟨E.lp + 1, mem_Icc.2 ⟨by omega, by omega⟩,
                hch_end ▸ mem_union_left _ hx⟩)
            · have h_in_c6 : ∃ h < E.lp, x ∈ T.c6 E.d E.c h := by
                by_cases h1 : i < E.d
                · refine ⟨E.d - 1 - i, by omega, ?_⟩
                  exact mem_union_left _ (by rwa [show E.d - 1 - (E.d - 1 - i) = i by omega])
                · by_cases h2 : i < T.a - 1
                  · refine ⟨i - E.c, by have := E.ht; omega, ?_⟩
                    exact mem_union_right _ (mem_union_left _
                      (by rwa [show E.c + (i - E.c) = i by have := E.ht; omega]))
                  · refine ⟨T.nP - 1 - i, by omega, ?_⟩
                    exact mem_union_right _ (mem_union_right _
                      (by rwa [show T.nP - 1 - (T.nP - 1 - i) = i by omega]))
              obtain ⟨h, hh, hx6⟩ := h_in_c6
              have hm_eq : E.chainClass (E.lp - h) = T.c6 E.d E.c h := by
                simp [StandardEndData.chainClass_eq_ite, show E.lp - h ≤ E.lp by omega,
                  show E.lp - (E.lp - h) = h by omega]
              exact mem_union_right _ (mem_biUnion.2 ⟨E.lp - h, mem_Icc.2 ⟨by omega, by omega⟩,
                hm_eq ▸ hx6⟩)
    obtain ⟨hmid, hterm⟩ := E.terminal_of_one_chain hmax (j := j₀ - 1) (m₀ := 1)
      (by dsimp [j₀]; omega) (by dsimp [j₀]; omega) le_rfl hlp1 hK_pos
      hU1_mem hch_mem_j1 hU1_ne_ch hsp_j1 hU1_zero hBm1_zero hdeg_U1 hU1_no_sing hpairs
    rcases hterm with
      ⟨ht0, _, hnS0, _, hic1, hic, hin, hkc_c1, hkc_c, hkc_n⟩ |
      ⟨ht1, sq, hsq, hnS1, _, hM1_deg24, hbot⟩
    · -- **`E.t = 0`** → `evenLR23_4 (E.lp - 1)`!
      let k := E.lp - 1
      have hN : T.nP = 3 * k + 8 := by dsimp [k]; omega
      have ha_k : T.a = 2 * k + 4 := by dsimp [k]; omega
      have hb_k : T.b = 2 * k + 5 := by dsimp [k]; omega
      have hkc_all : ∀ i < 3 * k + 8, T.k22Count i = 0 := fun i hi ↦ by
        by_cases h0 : i = 0 ∨ i = T.a - 1 ∨ i = T.a ∨ i = T.b ∨ i = T.b + 1
        · exact hkc_all_p i (by omega) h0
        · by_cases hb' : i = E.c - 1 ∨ i = E.c ∨ i = T.nP - 1
          · rcases hb' with rfl | rfl | rfl; exacts [hkc_c1, hkc_c, hkc_n]
          · by_cases h1 : i < E.d - 1
            · simpa [show E.d - 1 - (E.d - 1 - i) = i by omega] using
                (hmid (E.d - 1 - i) (by omega) (by omega)).2.2.2.1
            · by_cases h2 : i < T.a - 1
              · simpa [show E.c + (i - E.c) = i by omega] using
                  (hmid (i - E.c) (by omega) (by omega)).2.2.2.2.1
              · simpa [show T.nP - 1 - (T.nP - 1 - i) = i by omega] using
                  (hmid (T.nP - 1 - i) (by omega) (by omega)).2.2.2.2.2.1
      refine IsClassifiedMax4.of_even23 (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩)))) ?_
      refine T.iso_evenString_of_spec (evenLR23_4_wordSpec k) hN hnS0 ha_k hb_k (fun i hi ↦ ?_)
        (fun i hi j _ ↦ (T.k22Count_eq_zero_iff i).1 (hkc_all i hi) j)
      simp only [evenLR23_4_sym_eq_ite]
      split_ifs with h0 h0s hX
      · subst h0; exact hi0
      · rcases h0s with rfl | rfl | rfl
        · rw [show LRSymbol.internalAt .d0 (k + 1) (3 * k + 8) = false by
            simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false_iff_not]; omega]
          exact (show E.c - 1 = k + 1 by dsimp [k]; omega) ▸ hic1
        · rw [show LRSymbol.internalAt .d0 (k + 2) (3 * k + 8) = false by
            simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false_iff_not]; omega]
          exact (show E.c = k + 2 by dsimp [k]; omega) ▸ hic
        · rw [show LRSymbol.internalAt .d0 (3 * k + 7) (3 * k + 8) = true by
            simp only [LRSymbol.internalAt_eq_cases]; rfl]
          exact (show T.nP - 1 = 3 * k + 7 by dsimp [k]; omega) ▸ hin
      · rcases hX with rfl | rfl
        · rw [show LRSymbol.internalAt .X (2 * k + 4) (3 * k + 8) = false by
            simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false_iff_not]; omega]
          exact ha_k ▸ hi_ab.1
        · rw [show LRSymbol.internalAt .X (2 * k + 5) (3 * k + 8) = false by
            simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false_iff_not]; omega]
          exact hb_k ▸ hi_ab.2
      · change T.intr i = true
        by_cases ha1' : i = T.a - 1
        · exact ha1' ▸ hia1
        · by_cases hb1' : i = T.b + 1
          · exact hb1' ▸ hib1
          · by_cases h1 : i < E.d - 1
            · simpa [show E.d - 1 - (E.d - 1 - i) = i by omega] using
                (hmid (E.d - 1 - i) (by omega) (by omega)).1
            · by_cases h2 : i < T.a - 1
              · simpa [show E.c + (i - E.c) = i by omega] using
                  (hmid (i - E.c) (by omega) (by omega)).2.1
              · simpa [show T.nP - 1 - (T.nP - 1 - i) = i by omega] using
                  (hmid (T.nP - 1 - i) (by omega) (by omega)).2.2.1
    · -- **`E.t = 1, 1 ≤ E.lp`** → `oddLR23_4 E.lp`, `table1Col1 (E.lp - 1)`, or `table1Col2 E.lp`!
      obtain ⟨hic, hid1, hin, hkc_d1, hkc_c, _, _, _, _⟩ := hbot hlp1
      exact E.layout4_consec_t1_lp_pos hmax hd hb1 hlp1 ht1 hsq hnS1 hi0 hia1 hib1 hi_ab
        hspc0 hspca1 hsp_ab hkc_a1b1 hkc_all_p hdeg_B0 hmid hM1_deg24 hic hid1 hin hkc_d1 hkc_c

end DLLayout4

end Papers.arxiv_2510_20802
