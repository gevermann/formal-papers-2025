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

public import Papers.arxiv_2510_20802.MaxDegreeFourDLLayout4Mid0

/-!
# Section 5 Case `d = ℓ`, Lemma 5.8 Layout 4 (`MaxDegreeFourDLLayout4`)

This module completes **Lemma 5.8, Layout 4** (`main.tex:1251-1263`, Figure 7d) under standard
Lean axioms (`b = a + 2, 1 ≤ E.lp` yielding `evenLR23_6` and ruling out `t = 1`), and dispatches
all Layout 4 cases via `StandardEndData.lem_d_eq_l_layout4`.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

private lemma evenLR23_6_sym_d0_of {k i : ℕ} (h0 : i ≠ 0)
    (hX : ¬ (i = 6 * k + 4 ∨ i = 6 * k + 6))
    (hd0 : i = 6 * k + 5 ∨ (1 ≤ i ∧ i ≤ 3 * k + 1 ∧ (3 * k + 1 - i) % 3 = 0) ∨
      (3 * k + 2 ≤ i ∧ i ≤ 6 * k + 2 ∧ (i - (3 * k + 2)) % 3 = 0) ∨
      (6 * k + 8 ≤ i ∧ (9 * k + 8 - i) % 3 = 0)) :
    evenLR23_6_sym k i = .d0 := by
  simp only [evenLR23_6_sym_eq_ite, h0, hX, hd0, ↓reduceIte]

private lemma evenLR23_6_sym_d1_of {k i : ℕ} (h0 : i ≠ 0)
    (hX : ¬ (i = 6 * k + 4 ∨ i = 6 * k + 6))
    (hd0 : ¬ (i = 6 * k + 5 ∨ (1 ≤ i ∧ i ≤ 3 * k + 1 ∧ (3 * k + 1 - i) % 3 = 0) ∨
      (3 * k + 2 ≤ i ∧ i ≤ 6 * k + 2 ∧ (i - (3 * k + 2)) % 3 = 0) ∨
      (6 * k + 8 ≤ i ∧ (9 * k + 8 - i) % 3 = 0))) :
    evenLR23_6_sym k i = .d1 := by
  simp only [evenLR23_6_sym_eq_ite, h0, hX, hd0, ↓reduceIte]

section DLLayout4

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

include hmax in
private lemma lem_d_eq_l_layout4_mid (hd : E.d = T.ell)
    (hsp_B₀ : IsSplitPair T.toGraph (E.q - T.ell) (T.c4 0) (E.chainClass 0))
    (hb2 : T.b = T.a + 2) (hlp1 : 1 ≤ E.lp) (ha3 : 3 ≤ T.a)
    (hk_ab : T.k22 (T.a - 1) (T.b + 1) = false)
    (hi0 : T.intr 0 = false) (hia1 : T.intr (T.a - 1) = true)
    (hib1 : T.intr (T.b + 1) = true)
    (hsp_sq2_f : T.ell = 1 → E.t = 1 → ∀ sq, E.singQ = some sq → T.sp sq 2 = false)
    (hdeg_B0 : ∀ x ∈ E.chainClass 0, T.toGraph.degree x = 3) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hell_pos, hlp_eq, hc_eq, ha_eq, hj0_eq, hj0_ge1, hj0_lt, hchain0, _, hπ_j0⟩ :=
    E.d_eq_ell_setup hd
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hK_pos : 0 < E.lp + E.t := by omega
  obtain ⟨hj0_ge2, hdeg_U1, hi_ab, hsp_ab, hkc_a1b1, hstep1, gc4_B0, gB0_U1, gB0_ch1, gc4_ch1,
      hB0_cl, hB0_zero⟩ :=
    E.layout4_base_degs hmax hd hsp_B₀ hK_pos ha3 hk_ab hi0 hia1 hib1 hsp_sq2_f hdeg_B0
  let j₀ := E.q - T.ell
  let U₁ := T.c4 0 ∪ E.chainClass 0
  let M := T.pSet (T.a + 1)
  have d_c4_B0 : Disjoint (T.c4 0) (E.chainClass 0) :=
    disjoint_of_mem_colorPartition hsp_B₀.mem_left hsp_B₀.mem_right hsp_B₀.2.1
  have hch_mem_j0 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph j₀ := by
    intro k hk; rw [hπ_j0]
    by_cases hkl : k ≤ E.lp
    · exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨k, mem_Iic.2 hkl, rfl⟩
    · obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
      have hk_eq : k = E.lp + 1 := by have := E.ht; omega
      subst hk_eq
      exact mem_union_right _ (by
        simp [StandardEndData.chainClass_eq_ite, StandardEndData.mt_eq_cases,
          show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq])
  have hM_mem_j0 : M ∈ colorPartition T.toGraph j₀ := by
    rw [hπ_j0]; exact mem_union_left _ <| mem_union_right _ (by simp [hb2, M])
  have hc4_ne_M : T.c4 0 ≠ M := fun e ↦ by
    have hc := congrArg Finset.card e; simp only [LRTemplate.c4_eq_union, M] at hc
    rw [card_union_of_disjoint (T.pSet_disjoint (by omega)), T.card_pSet (by omega),
      T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega
  have hc4_ne_ch : ∀ k ≤ E.lp + E.t, T.c4 0 ≠ E.chainClass k := fun k hk e ↦ by
    have hc := congrArg Finset.card e; simp only [LRTemplate.c4_eq_union] at hc
    rw [card_union_of_disjoint (T.pSet_disjoint (by omega)), T.card_pSet (by omega),
      T.card_pSet (by omega), E.chainClass_card hk] at hc
    split_ifs at hc <;> omega
  have hM_ne_ch : ∀ k ≤ E.lp + E.t, M ≠ E.chainClass k := fun k hk e ↦ by
    have hc := congrArg Finset.card e; rw [T.card_pSet (by omega), E.chainClass_card hk] at hc
    split_ifs at hc <;> omega
  have gc4_M : classDeg T.toGraph (T.c4 0) M = some 1 ∧ classDeg T.toGraph M (T.c4 0) = some 2 := by
    simp only [LRTemplate.c4_eq_union, M]
    refine ⟨classDeg_union_left
      (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl rfl))
      (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr (by omega))), ?_⟩
    simpa using classDeg_union_right (T.pSet_disjoint (by omega))
      (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr rfl))
      (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl (by omega)))
  have hdisj_B0M : Disjoint (E.chainClass 0) M :=
    disjoint_of_mem_colorPartition hsp_B₀.mem_right hM_mem_j0 (hM_ne_ch 0 (Nat.zero_le _)).symm
  have hc4_cl : ∀ x ∈ T.c4 0, degInto T.toGraph (E.chainClass 0 ∪ M) x = 3 := fun x hx ↦ by
    rw [degInto_union hdisj_B0M, (classDeg_eq_some_iff.1 gc4_B0).2 x hx,
      (classDeg_eq_some_iff.1 gc4_M.1).2 x hx]
  have hc4_zero : ∀ C ∈ colorPartition T.toGraph j₀,
      C ≠ T.c4 0 → C ≠ M → C ≠ E.chainClass 0 → classDeg T.toGraph (T.c4 0) C = some 0 :=
    fun C hC _ hnM hnB ↦
      classDeg_eq_some_iff.2 ⟨nonempty_of_mem_colorPartition hsp_B₀.mem_left, fun x hx ↦
        (adj_mem_and_degInto_zero_of_degInto_eq_degree
          ((hc4_cl x hx).trans (hdeg_U1 x (mem_union_left _ hx)).symm)).2 C
          (disjoint_union_left.2 ⟨disjoint_of_mem_colorPartition hsp_B₀.mem_right hC hnB.symm,
            disjoint_of_mem_colorPartition hM_mem_j0 hC hnM.symm⟩)⟩
  -- Prove `hM_zero`: `classDeg M C = some 0` for all `C ∈ colorPartition j₀` outside `{T.c4 0, M}`!
  have hM_zero : ∀ C ∈ colorPartition T.toGraph j₀,
      C ≠ T.c4 0 → C ≠ M → classDeg T.toGraph M C = some 0 := by
    have hM_zero_non_sing : ∀ C ∈ colorPartition T.toGraph j₀,
        C ≠ T.c4 0 → C ≠ M → C ∉ E.singAtQ → classDeg T.toGraph M C = some 0 := by
      intro C hC hn_c4 hnM hns
      have hC' := hC; rw [hπ_j0] at hC'
      simp only [mem_union] at hC'
      rcases hC' with (((hS | hC4) | hCh) | hMid) | hMt
      · exact absurd hS hns
      · exact absurd (mem_singleton.1 hC4) hn_c4
      · obtain ⟨k, hk, rfl⟩ := mem_image.1 hCh; rw [mem_Iic] at hk
        by_cases hk0 : k = 0
        · subst hk0
          have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by omega
          have hj1_add : (j₀ - 1) + 1 = j₀ := by omega
          obtain ⟨_, _, _, _, hπ_j1⟩ :=
            splitClass_eq_union_of_isSplitPair hT.isLR hj1_lt (by simpa [hj1_add] using hsp_B₀)
          rw [hj1_add] at hπ_j1
          have hM_j1 : M ∈ colorPartition T.toGraph (j₀ - 1) := by
            rw [hπ_j1]; exact mem_insert_of_mem (mem_erase.2 ⟨hM_ne_ch 0 (Nat.zero_le _),
              mem_erase.2 ⟨hc4_ne_M.symm, hM_mem_j0⟩⟩)
          have hM_ne_U1 : M ≠ U₁ := fun e ↦ by
            have hc := congrArg Finset.card e
            rw [T.card_pSet (by omega), card_union_of_disjoint d_c4_B0,
              E.chainClass_card (Nat.zero_le _)] at hc; simp at hc
          exact classDeg_symm_zero (T.pSet_nonempty (by omega))
            (hB0_zero M hM_j1 hM_ne_U1 (hM_ne_ch 1 hK_pos))
        · exact (E.chainClass_other_zero hmax (j := j₀) (by dsimp [j₀]; omega) hch_mem_j0
            (by omega) hk hM_mem_j0 (hM_ne_ch (k - 1) (by omega)) (hM_ne_ch k (by omega))
            (fun hlt ↦ hM_ne_ch (k + 1) hlt)).2
      · simp only [hb2, ↓reduceIte, mem_singleton] at hMid; exact absurd hMid hnM
      · simp only [StandardEndData.mt_eq_cases] at hMt
        cases hsq : E.singQ with
        | none => simp [hsq] at hMt
        | some sq =>
          simp only [hsq, mem_singleton] at hMt; subst hMt
          have ht1 : E.t = 1 := (E.ht1_spec sq hsq).1
          have hend_eq : E.chainClass (E.lp + 1) = T.pSet (E.c - 1) ∪ T.singSet sq := by
            simp [StandardEndData.chainClass_eq_ite, show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq]
          rw [← hend_eq]
          exact (E.chainClass_end_non_singleton_zero hmax (by dsimp [j₀]; omega) ht1 hch_mem_j0
            hM_mem_j0 (fun y hy ↦ by
              have hM_q1 : M ∈ colorPartition T.toGraph (E.q - 1) := by
                rw [E.partition_q_pred]
                exact mem_union_left _ <| mem_union_right _ <|
                  mem_image.2 ⟨T.a +
                    1, mem_filter.2 ⟨mem_range.2 (by omega), Or.inr (by omega)⟩, rfl⟩
              rw [eq_colorClass_of_mem hM_q1 hy, T.card_pSet (by omega)])
            (hM_ne_ch E.lp (by omega)) (hM_ne_ch (E.lp + 1) (by omega))).2
    -- Now rule out `M` adjacent to any `s ∈ E.singAtQ` using the split `M ∪ E.chainClass 1` at `j₀
    -- - 1`!
    have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by omega
    have hj1_add : (j₀ - 1) + 1 = j₀ := by omega
    obtain ⟨_, _, _, hCr_j1, hπ_j1⟩ :=
      splitClass_eq_union_of_isSplitPair hT.isLR hj1_lt (by simpa [hj1_add] using hsp_B₀)
    rw [hj1_add] at hπ_j1
    have hCr_j1' : splitClass hT.isLR (j₀ - 1) hj1_lt = U₁ := by convert hCr_j1 using 2; omega
    have hU1_mem_j1 : U₁ ∈ colorPartition T.toGraph (j₀ - 1) := by
      rw [hπ_j1]; exact mem_insert_self _ _
    have hM_mem_j1 : M ∈ colorPartition T.toGraph (j₀ - 1) := by
      rw [hπ_j1]; exact mem_insert_of_mem (mem_erase.2 ⟨hM_ne_ch 0 (Nat.zero_le _),
        mem_erase.2 ⟨hc4_ne_M.symm, hM_mem_j0⟩⟩)
    have hch1_mem_j1 : E.chainClass 1 ∈ colorPartition T.toGraph (j₀ - 1) := by
      rw [hπ_j1]; exact mem_insert_of_mem (mem_erase.2
        ⟨fun e ↦ by have := E.chainClass_inj hK_pos (Nat.zero_le _) e; omega,
         mem_erase.2 ⟨(hc4_ne_ch 1 hK_pos).symm, hch_mem_j0 1 hK_pos⟩⟩)
    have hM_ne_U1 : M ≠ U₁ := fun e ↦ by
      have hc := congrArg Finset.card e
      rw [T.card_pSet (by omega), card_union_of_disjoint d_c4_B0,
        E.chainClass_card (Nat.zero_le _)] at hc; simp at hc
    have hch1_ne_U1 : E.chainClass 1 ≠ U₁ := fun e ↦ by
      have hc := congrArg Finset.card e
      rw [E.chainClass_card hK_pos, card_union_of_disjoint d_c4_B0,
        E.chainClass_card (Nat.zero_le _)] at hc
      simp only [LRTemplate.c4_eq_union] at hc
      rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
        T.card_pSet (by omega), T.card_pSet (by omega)] at hc
      split_ifs at hc <;> omega
    have gB0_M : classDeg T.toGraph (E.chainClass 0) M = some 0 :=
      hB0_zero M hM_mem_j1 hM_ne_U1 (hM_ne_ch 1 hK_pos)
    have hsub_U1 : T.c4 0 ⊆ splitClass hT.isLR (j₀ - 1) hj1_lt ∧
        E.chainClass 0 ⊆ splitClass hT.isLR (j₀ - 1) hj1_lt := by
      rw [hCr_j1']; exact ⟨subset_union_left, subset_union_right⟩
    have hu_M := isUnbalancedWrt_of_subsets hsub_U1.1 hsub_U1.2 gc4_M.1 gB0_M (by decide)
    have hu_ch1 := isUnbalancedWrt_of_subsets hsub_U1.1 hsub_U1.2 gc4_ch1 gB0_ch1 (by decide)
    obtain ⟨hsp_j1, hCr_j2, hπ_j2⟩ := isSplitPair_of_two_unbalanced hT.isLR (by omega) hj1_lt
      hM_mem_j1 hch1_mem_j1 (hM_ne_ch 1 hK_pos) hu_M hu_ch1
    intro C hC hn_c4 hnM
    by_cases hC_s : C ∈ E.singAtQ
    · obtain ⟨s, hs_flt, rfl⟩ := mem_image.1 hC_s
      have hs_j1 : T.singSet s ∈ colorPartition T.toGraph (j₀ - 1) := by
        rw [hπ_j1]
        refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hC⟩⟩)
        · have hc := congrArg Finset.card e
          rw [T.card_singSet, E.chainClass_card (Nat.zero_le _)] at hc; simp at hc
        · have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
          simp only [LRTemplate.c4_eq_union] at hc
          rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
            T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega
      have hs_ne_M : T.singSet s ≠ M := fun e ↦ by
        have hc := congrArg Finset.card e; rw [T.card_singSet, T.card_pSet (by omega)] at hc; omega
      have hs_ne_ch1 : T.singSet s ≠ E.chainClass 1 := fun e ↦ by
        have hc := congrArg Finset.card e
        rw [T.card_singSet, E.chainClass_card hK_pos] at hc; split_ifs at hc <;> omega
      have hs_ne_U1 : T.singSet s ≠ U₁ := fun e ↦ by
        have hc := congrArg Finset.card e
        rw [T.card_singSet, card_union_of_disjoint d_c4_B0,
          E.chainClass_card (Nat.zero_le _)] at hc; simp at hc
      have hj1_ge2 : 2 ≤ j₀ - 1 := by
        have hsub3 : ({U₁, M, T.singSet s} : Finset _) ⊆ colorPartition T.toGraph (j₀ - 1) := by
          intro X hX; simp only [mem_insert, mem_singleton] at hX
          rcases hX with rfl | rfl | rfl; exacts [hU1_mem_j1, hM_mem_j1, hs_j1]
        have hle := card_le_card hsub3
        rw [card_insert_of_notMem (by simp [hM_ne_U1.symm, hs_ne_U1.symm]),
          card_pair hs_ne_M.symm, card_colorPartition_eq hT.isLR (by omega)] at hle
        omega
      by_cases hK2 : 2 ≤ E.lp + E.t
      · -- `not_three_unbalanced` at `j₀ - 2` (`U₁`, `E.chainClass 2`, `{s}`)!
        have hch2_mem_j1 : E.chainClass 2 ∈ colorPartition T.toGraph (j₀ - 1) := by
          rw [hπ_j1]
          refine mem_insert_of_mem (mem_erase.2
            ⟨fun e ↦ by have := E.chainClass_inj hK2 (Nat.zero_le _) e; omega,
             mem_erase.2 ⟨(hc4_ne_ch 2 hK2).symm, hch_mem_j0 2 hK2⟩⟩)
        have hch2_ne_M : E.chainClass 2 ≠ M := (hM_ne_ch 2 hK2).symm
        have hch2_ne_ch1 : E.chainClass 2 ≠ E.chainClass 1 := fun e ↦ by
          have := E.chainClass_inj hK2 hK_pos e; omega
        have hch2_ne_U1 : E.chainClass 2 ≠ U₁ := fun e ↦ by
          have hc := congrArg Finset.card e
          rw [E.chainClass_card hK2, card_union_of_disjoint d_c4_B0,
            E.chainClass_card (Nat.zero_le _)] at hc
          simp only [LRTemplate.c4_eq_union] at hc
          rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
            T.card_pSet (by omega), T.card_pSet (by omega)] at hc
          split_ifs at hc <;> omega
        have hch2_ne_s : E.chainClass 2 ≠ T.singSet s := fun e ↦ by
          have hc := congrArg Finset.card e
          rw [E.chainClass_card hK2, T.card_singSet] at hc; split_ifs at hc <;> omega
        have hj2_lt : (j₀ - 2) + 1 < Fintype.card (LRVertex T) := by omega
        have hCr_j2' : splitClass hT.isLR (j₀ - 2) hj2_lt = M ∪ E.chainClass 1 := by
          convert hCr_j2 using 2
        have hπ_j2' : colorPartition T.toGraph (j₀ - 2) =
            insert (M ∪ E.chainClass 1)
              (((colorPartition T.toGraph (j₀ - 1)).erase M).erase (E.chainClass 1)) := by
          simpa [show j₀ - 1 - 1 = j₀ - 2 by rfl] using hπ_j2
        have hU1_j2 : U₁ ∈ colorPartition T.toGraph (j₀ - 2) := by
          rw [hπ_j2']; exact mem_insert_of_mem (mem_erase.2 ⟨hch1_ne_U1.symm,
            mem_erase.2 ⟨hM_ne_U1.symm, hU1_mem_j1⟩⟩)
        have hch2_j2 : E.chainClass 2 ∈ colorPartition T.toGraph (j₀ - 2) := by
          rw [hπ_j2']; exact mem_insert_of_mem (mem_erase.2 ⟨hch2_ne_ch1,
            mem_erase.2 ⟨hch2_ne_M, hch2_mem_j1⟩⟩)
        have hs_j2 : T.singSet s ∈ colorPartition T.toGraph (j₀ - 2) := by
          rw [hπ_j2']; exact mem_insert_of_mem (mem_erase.2 ⟨hs_ne_ch1,
            mem_erase.2 ⟨hs_ne_M, hs_j1⟩⟩)
        have hsub_D0 : M ⊆ splitClass hT.isLR (j₀ - 2) hj2_lt ∧
            E.chainClass 1 ⊆ splitClass hT.isLR (j₀ - 2) hj2_lt := by
          rw [hCr_j2']; exact ⟨subset_union_left, subset_union_right⟩
        have gM_U1 : classDeg T.toGraph M U₁ = some 2 := by
          simpa using classDeg_union_right d_c4_B0 gc4_M.2
            (classDeg_symm_zero (T.pSet_nonempty (by omega)) gB0_M)
        have gch1_U1 : classDeg T.toGraph (E.chainClass 1) U₁ = some 1 := by
          have gch1_B0 : classDeg T.toGraph (E.chainClass 1) (E.chainClass 0) = some 1 := by
            have := (E.chainClass_consec hmax (m := 0) hK_pos).2
            simpa [show 0 < E.lp by omega] using this
          simpa using classDeg_union_right d_c4_B0
            (classDeg_symm_zero (E.chainClass_nonempty hK_pos) gc4_ch1) gch1_B0
        have gM_ch2 : classDeg T.toGraph M (E.chainClass 2) = some 0 :=
          hM_zero_non_sing _ (hch_mem_j0 2 hK2) (hc4_ne_ch 2 hK2).symm hch2_ne_M (fun hm ↦ by
            obtain ⟨s', _, he⟩ := mem_image.1 hm
            have hc := congrArg Finset.card he
            rw [T.card_singSet, E.chainClass_card hK2] at hc; split_ifs at hc <;> omega)
        have gch1_ch2 : classDeg T.toGraph (E.chainClass 1) (E.chainClass 2) =
            some (E.chainStepDeg 1) := (E.chainClass_consec hmax hK2).1
        have gch1_s : classDeg T.toGraph (E.chainClass 1) (T.singSet s) = some 0 :=
          (E.chainClass_other_zero hmax (j := j₀) (by dsimp [j₀]; omega) hch_mem_j0
            le_rfl hlp1 hC (fun e ↦ by
              have hc := congrArg Finset.card e
              rw [T.card_singSet, E.chainClass_card (Nat.zero_le _)] at hc; simp at hc)
            hs_ne_ch1 (fun _ ↦ hch2_ne_s.symm)).1
        have hu1 := isUnbalancedWrt_of_subsets hsub_D0.1 hsub_D0.2 gM_U1 gch1_U1 (by decide)
        have hu2 := isUnbalancedWrt_of_subsets hsub_D0.1 hsub_D0.2 gM_ch2 gch1_ch2
          (by have := E.chainStepDeg_pos 1; omega)
        have hsp_s_f : T.sp s (T.a + 1) = false := by
          cases b : T.sp s (T.a + 1)
          · rfl
          · exfalso
            have hu3 := isUnbalancedWrt_of_subsets hsub_D0.1 hsub_D0.2
              (by simpa [b] using (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s).1)
              gch1_s (by decide)
            exact not_three_unbalanced hT.isLR (by omega) hj2_lt hU1_j2 hch2_j2 hs_j2
              hch2_ne_U1.symm hs_ne_U1.symm hch2_ne_s hu1 hu2 hu3
        simpa [M, hsp_s_f] using (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s).1
      · -- `E.lp = 1, E.t = 0`: `deg(c6 0) = 2` → `deg(M) = 2` → `M` has `0` edges outside `T.c4 0`!
        have ht0 : E.t = 0 := by omega
        have hlp_eq1 : E.lp = 1 := by omega
        obtain ⟨_, hdeg_b0, _, _, _, _, _, _, _, _, _⟩ := E.obs_degree_bottom6_t0 hmax hlp1 ht0
        have hdeg_M2 : ∀ x ∈ M, T.toGraph.degree x = 2 := by
          rcases isSplitPair_dichotomy hT.isLR (by omega)
              (by omega : j₀ - 1 < Fintype.card (LRVertex T)) hsp_j1 with
            ⟨h1, _, _⟩ | ⟨_, _, hsame⟩
          · omega
          · obtain ⟨y₀, hy₀⟩ := E.chainClass_nonempty (m := 1) hK_pos
            have hy0_c6 : y₀ ∈ T.c6 E.d E.c 0 := by
              simpa [StandardEndData.chainClass_eq_ite, hlp_eq1] using hy₀
            exact fun x hx ↦ (hsame x (mem_union_left _ hx) y₀ (mem_union_right _ hy₀)).trans
              (hdeg_b0 y₀ hy0_c6)
        exact classDeg_eq_some_iff.2 ⟨T.pSet_nonempty (by omega), fun x hx ↦
          (adj_mem_and_degInto_zero_of_degInto_eq_degree
            (((classDeg_eq_some_iff.1 gc4_M.2).2 x hx).trans (hdeg_M2 x hx).symm)).2
            (T.singSet s) (disjoint_of_mem_colorPartition hsp_B₀.mem_left hC hn_c4.symm)⟩
    · exact hM_zero_non_sing C hC hn_c4 hnM hC_s
  -- Now invoke `E.terminal_of_two_chain_deg3` at `j = j₀, A_j = T.c4 0, M = T.pSet (T.a + 1)`!
  have hBm0_zero : ∀ C ∈ colorPartition T.toGraph j₀,
      C ≠ T.c4 0 → C ≠ E.chainClass 0 → C ≠ E.chainClass 1 →
      classDeg T.toGraph (E.chainClass 0) C = some 0 := fun C hC hn_c4 hnB hn1 ↦ by
    have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by omega
    have hj1_add : (j₀ - 1) + 1 = j₀ := by omega
    obtain ⟨_, _, _, _, hπ_j1⟩ :=
      splitClass_eq_union_of_isSplitPair hT.isLR hj1_lt (by simpa [hj1_add] using hsp_B₀)
    rw [hj1_add] at hπ_j1
    have hC_j1 : C ∈ colorPartition T.toGraph (j₀ - 1) := by
      rw [hπ_j1]; exact mem_insert_of_mem (mem_erase.2 ⟨hnB, mem_erase.2 ⟨hn_c4, hC⟩⟩)
    have hC_ne_U1 : C ≠ U₁ := fun e ↦
      Finset.disjoint_left.1 (disjoint_of_mem_colorPartition hC hsp_B₀.mem_left hn_c4)
        (e ▸ mem_union_left _ (nonempty_of_mem_colorPartition hsp_B₀.mem_left).choose_spec)
        (nonempty_of_mem_colorPartition hsp_B₀.mem_left).choose_spec
    exact hB0_zero C hC_j1 hC_ne_U1 hn1
  have hc4_deg3 : ∀ x ∈ T.c4 0, T.toGraph.degree x = 3 := fun x hx ↦ hdeg_U1 x (mem_union_left _ hx)
  have hc4_no_sing : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∉ T.c4 0 := fun s hs ↦ by
    rcases mem_union.1 hs with h | h <;>
      (simp only [LRTemplate.pSet_eq_dite,
        LRTemplate.pairSet_eq_pair] at h; split_ifs at h <;> simp at h)
  have hM_no_sing : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∉ M := fun s hs ↦ by
    simp only [M, LRTemplate.pSet_eq_dite,
      LRTemplate.pairSet_eq_pair] at hs; split_ifs at hs <;> simp at hs
  have hpairs : ∀ i < T.nP,
      T.pSet i ⊆ E.twoD M (E.lp + E.t - 1) ∪ E.twoE (T.c4 0) (E.lp + E.t - 1) := fun i hi ↦ by
    simp only [StandardEndData.twoD_eq_union, StandardEndData.twoE_eq_union]
    by_cases h0 : i = 0
    · subst h0
      exact (show T.pSet 0 ⊆ E.chainClass 0 by rw [hchain0]; exact subset_union_left).trans
        (subset_union_right.trans (subset_union_left.trans subset_union_right))
    · by_cases hab' : i = T.a ∨ i = T.b
      · rcases hab' with rfl | rfl
        · exact (show T.pSet T.a ⊆ T.c4 0 from subset_union_left).trans
            (subset_union_left.trans (subset_union_left.trans subset_union_right))
        · exact (show T.pSet T.b ⊆ T.c4 0 from subset_union_right).trans
            (subset_union_left.trans (subset_union_left.trans subset_union_right))
      · by_cases hm : i = T.a + 1
        · exact hm ▸ subset_union_left.trans subset_union_left
        · by_cases ha1b1 : i = T.a - 1 ∨ i = T.b + 1
          · rcases ha1b1 with rfl | rfl
            · exact (show T.pSet (T.a - 1) ⊆ T.c4 1 from subset_union_left).trans
                ((show T.c4 1 ⊆ E.chainClass 0 by rw [hchain0]; exact subset_union_right).trans
                  (subset_union_right.trans (subset_union_left.trans subset_union_right)))
            · exact (show T.pSet (T.b + 1) ⊆ T.c4 1 from subset_union_right).trans
                ((show T.c4 1 ⊆ E.chainClass 0 by rw [hchain0]; exact subset_union_right).trans
                  (subset_union_right.trans (subset_union_left.trans subset_union_right)))
          · have hch_sub : ∀ k, 1 ≤ k → k ≤ E.lp + E.t →
                E.chainClass k ⊆
                  (M ∪ ((Iic (E.lp + E.t - 1)).filter (fun m ↦ m % 3 = 0)).biUnion
                    (fun m ↦ E.chainClass (m + 1))) ∪
                  ((T.c4 0 ∪ E.chainClass 0) ∪
                    ((Iic (E.lp + E.t - 1)).filter (fun m ↦ m % 3 ≠ 0)).biUnion
                      (fun m ↦ E.chainClass (m + 1))) :=
              fun k hk1 hk2 ↦ by
                rw [show k = (k - 1) + 1 by omega]
                by_cases hm3 : (k - 1) % 3 = 0
                · have hmem : k - 1 ∈ (Iic (E.lp + E.t - 1)).filter (fun m ↦ m % 3 = 0) :=
                    mem_filter.2 ⟨mem_Iic.2 (by omega), hm3⟩
                  exact (subset_biUnion_of_mem (fun m ↦ E.chainClass (m + 1)) hmem).trans
                    (subset_union_right.trans subset_union_left)
                · have hmem : k - 1 ∈ (Iic (E.lp + E.t - 1)).filter (fun m ↦ m % 3 ≠ 0) :=
                    mem_filter.2 ⟨mem_Iic.2 (by omega), hm3⟩
                  exact (subset_biUnion_of_mem (fun m ↦ E.chainClass (m + 1)) hmem).trans
                    (subset_union_right.trans subset_union_right)
            by_cases hc1 : E.t = 1 ∧ i = E.c - 1
            · obtain ⟨ht1, rfl⟩ := hc1
              obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
              have hend : E.chainClass (E.lp + 1) = T.pSet (E.c - 1) ∪ T.singSet sq := by
                simp [StandardEndData.chainClass_eq_ite, show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq]
              exact subset_union_left.trans (hend ▸ hch_sub (E.lp + 1) (by omega) (by omega))
            · have h_in_c6 : ∃ h < E.lp, T.pSet i ⊆ T.c6 E.d E.c h := by
                have := E.ht
                by_cases h1 : i < E.d
                · refine ⟨E.d - 1 - i, by omega, ?_⟩
                  simp only [LRTemplate.c6_eq_union]
                  rw [show E.d - 1 - (E.d - 1 - i) = i by omega]; exact subset_union_left
                · by_cases h2 : i < T.a - 1
                  · refine ⟨i - E.c, by omega, ?_⟩
                    simp only [LRTemplate.c6_eq_union]
                    rw [show E.c + (i - E.c) = i by omega]
                    exact subset_union_left.trans subset_union_right
                  · refine ⟨T.nP - 1 - i, by omega, ?_⟩
                    simp only [LRTemplate.c6_eq_union]
                    rw [show T.nP - 1 - (T.nP - 1 - i) = i by omega]
                    exact subset_union_right.trans subset_union_right
              obtain ⟨h, hh, hsub⟩ := h_in_c6
              have hm_eq : E.chainClass (E.lp - h) = T.c6 E.d E.c h := by
                simp [StandardEndData.chainClass_eq_ite, show E.lp - h ≤ E.lp by omega,
                  show E.lp - (E.lp - h) = h by omega]
              exact hsub.trans (hm_eq ▸ hch_sub (E.lp - h) (by omega) (by omega))
  obtain ⟨ht0, _, hlp_mod1, hDE_univ, hdeg_D2, _, hic1, hic, hin, hkc_c1, hkc_c, hkc_n, hmid⟩ :=
    E.terminal_of_two_chain_deg3 hmax (j := j₀) (by dsimp [j₀]; omega) (by dsimp [j₀]; omega)
      hK_pos hsp_B₀.mem_left hM_mem_j0 hc4_ne_M hch_mem_j0 hc4_ne_ch hM_ne_ch hsp_B₀
      gc4_M.1 gc4_M.2 hc4_zero hM_zero hBm0_zero
      (by rw [T.card_pSet (by omega)])
      (fun ⟨s, hs⟩ ↦ absurd hs (hM_no_sing s))
      hc4_deg3 hc4_no_sing hpairs
  -- Now `E.t = 0`, `E.lp = 3k + 1` → `evenLR23_6 k`!
  let k := E.lp / 3
  have hlp_eq3k : E.lp = 3 * k + 1 := by dsimp [k]; omega
  have hN : T.nP = 9 * k + 9 := by omega
  have ha_k : T.a = 6 * k + 4 := by omega
  have hb_k : T.b = 6 * k + 6 := by omega
  have hnS0 : T.nS = 0 := by
    by_contra hne0
    let s : Fin T.nS := ⟨0, Nat.pos_of_ne_zero hne0⟩
    have hm : (.inr s : LRVertex T) ∈ E.twoD M (E.lp - 1) ∪ E.twoE (T.c4 0) (E.lp - 1) :=
      hDE_univ ▸ mem_univ _
    have hno_c6 : ∀ m ≤ E.lp, (.inr s : LRVertex T) ∉ E.chainClass m := fun m hm' hs ↦ by
      have hcm : E.chainClass m = T.c6 E.d E.c (E.lp - m) := by
        simp [StandardEndData.chainClass_eq_ite, hm']
      rw [hcm] at hs
      have hnp : ∀ k, (.inr s : LRVertex T) ∉ T.pSet k := fun k hk ↦ by
        simp only [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at hk
        split_ifs at hk <;> simp at hk
      simp only [LRTemplate.c6_eq_union, mem_union, hnp, or_self] at hs
    rcases mem_union.1 hm with hD | hE
    · rcases mem_union.1 hD with hM' | hC
      · exact hM_no_sing s hM'
      · obtain ⟨m, hm', hsm⟩ := mem_biUnion.1 hC
        exact hno_c6 (m + 1) (by rw [mem_filter, mem_Iic] at hm'; omega) hsm
    · simp only [StandardEndData.twoE_eq_union] at hE
      simp only [mem_union] at hE
      rcases hE with (hA | h0) | hC
      · exact hc4_no_sing s hA
      · exact hno_c6 0 (Nat.zero_le _) h0
      · obtain ⟨m, hm', hsm⟩ := mem_biUnion.1 hC
        exact hno_c6 (m + 1) (by rw [mem_filter, mem_Iic] at hm'; omega) hsm
  have hM_deg2 : ∀ x ∈ M, T.toGraph.degree x = 2 := fun x hx ↦
    hdeg_D2 x (mem_union_left _ hx)
  have hM_intr_k22 : T.intr (T.a + 1) = false ∧ T.k22Count (T.a + 1) = 0 := by
    obtain ⟨xm, hxm⟩ := T.pSet_nonempty (m := T.a + 1) (by omega)
    have hdm := (hM_deg2 xm hxm).symm.trans (T.degree_of_mem_pSet ha2 hab hb (by omega) hxm)
    simp only [LRTemplate.pairDegVal_eq_sum] at hdm
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show T.a + 1 + 1 < T.nP by omega,
      ↓reduceIte] at hdm
    exact ⟨by cases b : T.intr (T.a + 1) <;> simp [b] at hdm ⊢; omega, by omega⟩
  have hkc_all : ∀ i < 9 * k + 9, T.k22Count i = 0 := fun i hi ↦ by
    by_cases h0 : i = 0
    · exact h0 ▸ (T.k22Count_eq_zero_iff 0).2 fun j ↦ (hT.k22_zero_at_zero hmax j).1
    · by_cases ha1' : i = T.a - 1
      · exact ha1' ▸ hkc_a1b1.1
      · by_cases ha' : i = T.a
        · exact ha' ▸ (T.k22Count_eq_zero_iff T.a).2 fun j ↦ (hT.k22_zero_at_a hmax j).1
        · by_cases ha1p : i = T.a + 1
          · exact ha1p ▸ hM_intr_k22.2
          · by_cases hb' : i = T.b
            · exact hb' ▸ (T.k22Count_eq_zero_iff T.b).2 fun j ↦
                (hT.k22_zero_at_b_of_ell_pos hmax hell_pos j).1
            · by_cases hb1' : i = T.b + 1
              · exact hb1' ▸ hkc_a1b1.2
              · by_cases hbot : i = E.c - 1 ∨ i = E.c ∨ i = T.nP - 1
                · rcases hbot with rfl | rfl | rfl; exacts [hkc_c1, hkc_c, hkc_n]
                · by_cases h1 : i < E.d - 1
                  · simpa [show E.d - 1 - (E.d - 1 - i) = i by omega] using
                      (hmid (E.d - 1 - i) (by omega) (by omega)).2.2.2.1
                  · by_cases h2 : i < T.a - 1
                    · simpa [show E.c + (i - E.c) = i by omega] using
                        (hmid (i - E.c) (by omega) (by omega)).2.2.2.2.1
                    · simpa [show T.nP - 1 - (T.nP - 1 - i) = i by omega] using
                        (hmid (T.nP - 1 - i) (by omega) (by omega)).2.2.2.2.2.1
  refine IsClassifiedMax4.of_even23 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))))) ?_
  refine T.iso_evenString_of_spec (evenLR23_6_wordSpec k) hN hnS0 ha_k hb_k (fun i hi ↦ ?_)
    (fun i hi j _ ↦ (T.k22Count_eq_zero_iff i).1 (hkc_all i hi) j)
  by_cases h0 : i = 0
  · subst h0; simp [evenLR23_6_sym_eq_ite, LRSymbol.internalAt_eq_cases, hi0]
  · by_cases hX : i = 6 * k + 4 ∨ i = 6 * k + 6
    · rw [show evenLR23_6_sym k i = .X by simp only [evenLR23_6_sym_eq_ite]; split_ifs; rfl]
      simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false (by omega)]
      rcases hX with rfl | rfl
      · exact ha_k ▸ hi_ab.1
      · exact hb_k ▸ hi_ab.2
    · by_cases hM' : i = 6 * k + 5
      · subst hM'
        rw [evenLR23_6_sym_d0_of (by omega) (by omega) (Or.inl rfl)]
        simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false (by omega)]
        exact (show T.a + 1 = 6 * k + 5 by omega) ▸ hM_intr_k22.1
      · by_cases ha1' : i = 6 * k + 3
        · subst ha1'
          rw [evenLR23_6_sym_d1_of (by omega) (by omega) (by omega)]
          exact (show T.a - 1 = 6 * k + 3 by omega) ▸ hia1
        · by_cases hb1' : i = 6 * k + 7
          · subst hb1'
            rw [evenLR23_6_sym_d1_of (by omega) (by omega) (by omega)]
            exact (show T.b + 1 = 6 * k + 7 by omega) ▸ hib1
          · by_cases hc1 : i = 3 * k + 1
            · subst hc1
              rw [evenLR23_6_sym_d0_of (by omega) (by omega)
                (Or.inr (Or.inl ⟨by omega, le_rfl, by simp⟩))]
              simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false (by omega)]
              exact (show E.c - 1 = 3 * k + 1 by omega) ▸ hic1
            · by_cases hc0 : i = 3 * k + 2
              · subst hc0
                rw [evenLR23_6_sym_d0_of (by omega) (by omega)
                  (Or.inr (Or.inr (Or.inl ⟨le_rfl, by omega, by simp⟩)))]
                simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false (by omega)]
                exact (show E.c = 3 * k + 2 by omega) ▸ hic
              · by_cases hn' : i = 9 * k + 8
                · subst hn'
                  rw [evenLR23_6_sym_d0_of (by omega) (by omega)
                    (Or.inr (Or.inr (Or.inr ⟨by omega, by simp⟩)))]
                  simp only [LRSymbol.internalAt_eq_cases, decide_true]
                  exact (show T.nP - 1 = 9 * k + 8 by omega) ▸ hin
                · -- Interior chain pair (`1 ≤ h < E.lp = 3 * k + 1`):
                  by_cases h1 : i < 3 * k + 1
                  · have hm := (hmid (3 * k + 1 - i) (by omega) (by omega)).1
                    rw [show E.d - 1 - (3 * k + 1 - i) = i by omega] at hm; rw [hm]
                    by_cases hc : (E.lp - (3 * k + 1 - i)) % 3 = 1
                    · rw [evenLR23_6_sym_d0_of h0 hX
                        (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))]
                      simp only [LRSymbol.internalAt_eq_cases]
                      rw [decide_eq_false (by omega), decide_eq_false (by omega)]
                    · rw [evenLR23_6_sym_d1_of h0 hX (by omega)]
                      simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_true hc]
                  · by_cases h2 : i < 6 * k + 3
                    · have hm := (hmid (i - (3 * k + 2)) (by omega) (by omega)).2.1
                      rw [show E.c + (i - (3 * k + 2)) = i by omega] at hm; rw [hm]
                      by_cases hc : (E.lp - (i - (3 * k + 2))) % 3 = 1
                      · rw [evenLR23_6_sym_d0_of h0 hX
                          (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))]
                        simp only [LRSymbol.internalAt_eq_cases]
                        rw [decide_eq_false (by omega), decide_eq_false (by omega)]
                      · rw [evenLR23_6_sym_d1_of h0 hX (by omega)]
                        simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_true hc]
                    · have hm := (hmid (9 * k + 8 - i) (by omega) (by omega)).2.2.1
                      rw [show T.nP - 1 - (9 * k + 8 - i) = i by omega] at hm; rw [hm]
                      by_cases hc : (E.lp - (9 * k + 8 - i)) % 3 = 1
                      · rw [evenLR23_6_sym_d0_of h0 hX
                          (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))]
                        simp only [LRSymbol.internalAt_eq_cases]
                        rw [decide_eq_false (by omega), decide_eq_false (by omega)]
                      · rw [evenLR23_6_sym_d1_of h0 hX (by omega)]
                        simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_true hc]

include hmax in
/-- **Lemma 5.8, Layout 4** (`main.tex:1251-1263`, Figure 7d): when `E.d = T.ell` and
`deg(B₀) = 3` (`k22 (a - 1) (b + 1) = false`, `intr 0 = false`, `intr (a - 1) = intr (b + 1)`
equal to `true`),
`T.toGraph` is isomorphic to `evenLR23_4`, `oddLR23_4`, `table1Col1`, `table1Col2` (`b = a + 1`),
or `evenLR23_6` (`b = a + 2`). -/
theorem StandardEndData.lem_d_eq_l_layout4 (hd : E.d = T.ell)
    (hsp_B₀ : IsSplitPair T.toGraph (E.q - T.ell) (T.c4 0) (E.chainClass 0))
    (hK_pos : 0 < E.lp + E.t) (ha3 : 3 ≤ T.a)
    (hk_ab : T.k22 (T.a - 1) (T.b + 1) = false)
    (hi0 : T.intr 0 = false) (hia1 : T.intr (T.a - 1) = true)
    (hib1 : T.intr (T.b + 1) = true)
    (hspc0 : T.spCount 0 = 0) (hspca1 : T.spCount (T.a - 1) = 0)
    (hsp_b1_singAtQ : ∀ s : Fin T.nS, E.singQ ≠ some s → T.sp s (T.b + 1) = false)
    (hsp_sq2_f : T.ell = 1 → E.t = 1 → ∀ sq, E.singQ = some sq → T.sp sq 2 = false)
    (hdeg_B0 : ∀ x ∈ E.chainClass 0, T.toGraph.degree x = 3) :
    IsClassifiedMax4 T.toGraph := by
  rcases hT.hb_dist with hb1 | hb2
  · exact E.lem_d_eq_l_layout4_consec hmax hd hsp_B₀ hb1 hK_pos ha3 hk_ab hi0 hia1 hib1 hspc0
      hspca1 hsp_sq2_f hdeg_B0
  · by_cases hlp0 : E.lp = 0
    · exfalso
      exact E.lem_d_eq_l_layout4_mid0 hmax hd hsp_B₀ hb2 hlp0 (by have := E.ht; omega) ha3 hk_ab
        hi0 hia1 hib1 hspc0 hspca1 hsp_b1_singAtQ hsp_sq2_f hdeg_B0
    · exact lem_d_eq_l_layout4_mid E hmax hd hsp_B₀ hb2 (by omega) ha3 hk_ab hi0 hia1 hib1
        hsp_sq2_f hdeg_B0

end DLLayout4

end Papers.arxiv_2510_20802
