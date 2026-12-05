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

public import Papers.arxiv_2510_20802.MaxDegreeFourL34D3
public import Papers.arxiv_2510_20802.MaxDegreeFourL34D4Lp0

/-!
# Section 5 Case `d = ℓ + 4`, `0 < ℓ + t` (`MaxDegreeFourL34B`)

Proves the `d = ℓ + 4, 0 < ℓ + t` case of **Lemma 5.15** (`main.tex:1491-1576`) under standard
Lean axioms: `StandardEndData.lem_l34_d4_pos` rules out singletons adjacent to `P_1` (delegating
`ℓ = 0, t = 1` to `MaxDegreeFourL34D4Lp0`) and applies `terminal_of_two_chain_deg3` at
`j = j₀ - 1, A_j = U₀, M = P_1` to yield `evenLR23_5`.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section L34B

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

include hmax in
private theorem StandardEndData.l34_d4_sp1_false (hd4 : E.d = T.ell + 4) (hK : 0 < E.lp + E.t)
    (hj0_ge3 : 3 ≤ E.q - T.ell - 1) (hj0_lt : E.q - T.ell - 1 + 1 < Fintype.card (LRVertex T))
    (hchain0 : E.chainClass 0 = T.pSet 3 ∪ T.c4 0)
    (hπ_j0 : colorPartition T.toGraph (E.q - T.ell - 1) =
      E.singAtQ ∪ image E.chainClass (Iic E.lp) ∪
      image T.pSet ({i ∈ range T.nP | i + T.ell + 1 < E.d ∨ T.a < i ∧ i < T.b}) ∪ E.mt)
    (hπ_j1 : colorPartition T.toGraph (E.q - T.ell - 1 - 1) =
      insert (T.pSet 0 ∪ T.pSet 2)
        (((colorPartition T.toGraph (E.q - T.ell - 1)).erase (T.pSet 0)).erase (T.pSet 2)))
    (hsp_j1 : IsSplitPair T.toGraph (E.q - T.ell - 1 - 1)
      (T.pSet 0 ∪ T.pSet 2) (E.chainClass 0))
    (hM_j1 : T.pSet 1 ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 1))
    (hch_j1 : ∀ k ≤ E.lp + E.t,
      E.chainClass k ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 1))
    (hU0_ne_M : T.pSet 0 ∪ T.pSet 2 ≠ T.pSet 1)
    (hU0_ne_ch : ∀ k ≤ E.lp + E.t, T.pSet 0 ∪ T.pSet 2 ≠ E.chainClass k)
    (hM_ne_ch : ∀ k ≤ E.lp + E.t, T.pSet 1 ≠ E.chainClass k)
    (hdisj_02 : Disjoint (T.pSet 0) (T.pSet 2))
    (hdisj_3_c4 : Disjoint (T.pSet 3) (T.c4 0))
    (hdisj_U0ch0 : Disjoint (T.pSet 0 ∪ T.pSet 2) (E.chainClass 0))
    (gU0_M : classDeg T.toGraph (T.pSet 0 ∪ T.pSet 2) (T.pSet 1) = some 1)
    (gM_U0 : classDeg T.toGraph (T.pSet 1) (T.pSet 0 ∪ T.pSet 2) = some 2)
    (hU0_zero : ∀ C ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 1),
      C ≠ T.pSet 0 ∪ T.pSet 2 → C ≠ T.pSet 1 → C ≠ E.chainClass 0 →
      classDeg T.toGraph (T.pSet 0 ∪ T.pSet 2) C = some 0)
    (hB0_zero : ∀ C ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 1),
      C ≠ T.pSet 0 ∪ T.pSet 2 → C ≠ E.chainClass 0 → C ≠ E.chainClass 1 →
      classDeg T.toGraph (E.chainClass 0) C = some 0)
    (hstep0 : E.chainStepDeg 0 = 1)
    (hia_sp_k : T.intr T.a = false ∧ T.spCount T.a = 0 ∧ T.k22Count T.a = 0)
    (hsp_singAtQ_ch0 : ∀ s : Fin T.nS, E.singQ ≠ some s → T.sp s 3 = false)
    (hM_mt_zero : ∀ sq : Fin T.nS, E.singQ = some sq →
      T.k22 1 (E.c - 1) = false ∧ T.sp sq 1 = false)
    (hkc1_0 : T.k22Count 1 = 0)
    {s : Fin T.nS} (hsq : E.singQ ≠ some s) (hs1 : T.sp s 1 = true) : False := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, _, _, _, _, _⟩ := E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let j₀ := E.q - T.ell - 1
  let U₀ := T.pSet 0 ∪ T.pSet 2
  let M := T.pSet 1
  let E₀ := U₀ ∪ E.chainClass 0
  have hj2_lt : (j₀ - 2) + 1 < Fintype.card (LRVertex T) := by clear * - hj0_lt; dsimp [j₀]; omega
  have hj2_eq : (j₀ - 2) + 1 = j₀ - 1 := by clear * - hj0_ge3; dsimp [j₀]; omega
  obtain ⟨_, _, _, hCr_j2, hπ_j2⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj2_lt (by rw [hj2_eq]; exact hsp_j1)
  rw [Nat.add_sub_cancel, hj2_eq] at hπ_j2
  have hCr_j2' : splitClass hT.isLR (j₀ - 2) hj2_lt = E₀ := by
    simpa only [Nat.add_sub_cancel] using hCr_j2
  have hE0_j2 : E₀ ∈ colorPartition T.toGraph (j₀ - 2) := by
    rw [hπ_j2]; exact mem_insert_self _ _
  have hM_j2 : M ∈ colorPartition T.toGraph (j₀ - 2) := by
    rw [hπ_j2]
    exact mem_insert_of_mem (mem_erase.2 ⟨hM_ne_ch 0 (Nat.zero_le _),
      mem_erase.2 ⟨hU0_ne_M.symm, hM_j1⟩⟩)
  have hch1_j2 : E.chainClass 1 ∈ colorPartition T.toGraph (j₀ - 2) := by
    rw [hπ_j2]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
      have := E.chainClass_inj hK (Nat.zero_le _) e; omega,
      mem_erase.2 ⟨(hU0_ne_ch 1 hK).symm, hch_j1 1 hK⟩⟩)
  have gU0_1 : classDeg T.toGraph U₀ (E.chainClass 1) = some 0 :=
    hU0_zero _ (hch_j1 1 hK) (hU0_ne_ch 1 hK).symm (hM_ne_ch 1 hK).symm
      (fun e ↦ by have := E.chainClass_inj hK (Nat.zero_le _) e; omega)
  have gB0_M : classDeg T.toGraph (E.chainClass 0) M = some 0 :=
    hB0_zero M hM_j1 hU0_ne_M.symm (hM_ne_ch 0 (Nat.zero_le _)) (hM_ne_ch 1 hK)
  obtain ⟨hsp_j2, _, _⟩ := isSplitPair_of_two_unbalanced hT.isLR
    (by clear * - hj0_ge3; dsimp [j₀]; omega) hj2_lt hM_j2 hch1_j2 (hM_ne_ch 1 hK)
    (by
      rw [hCr_j2']
      exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
        gU0_M gB0_M (by decide))
    (by
      rw [hCr_j2']
      exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
        gU0_1 (E.chainClass_consec hmax (m := 0) hK).1 (by clear * - hstep0; omega))
  have hD1_ne_univ : M ∪ E.chainClass 1 ≠ univ := fun e ↦ by
    obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
    rcases mem_union.1 (e ▸ mem_univ x0) with hM' | h1
    · exact Finset.disjoint_left.1
        (disjoint_of_mem_colorPartition hE0_j2 hM_j2 (fun eq ↦ by
          have hc := congrArg Finset.card eq; rw [T.card_pSet (by omega),
            card_union_of_disjoint hdisj_U0ch0, card_union_of_disjoint hdisj_02,
            T.card_pSet (by omega), T.card_pSet (by omega)] at hc; clear * - hc; omega))
        (mem_union_left _ (mem_union_left _ hx0)) hM'
    · exact Finset.disjoint_left.1
        (disjoint_of_mem_colorPartition hE0_j2 hch1_j2 (fun eq ↦ by
          have hc := congrArg Finset.card eq; rw [card_union_of_disjoint hdisj_U0ch0,
            card_union_of_disjoint hdisj_02, T.card_pSet (by omega), T.card_pSet (by omega),
            hchain0, card_union_of_disjoint hdisj_3_c4, LRTemplate.c4_eq_union, Nat.sub_zero,
              Nat.add_zero,
            T.card_pSet (by omega), card_union_of_disjoint (T.pSet_disjoint (by omega)),
            T.card_pSet (by omega), T.card_pSet (by omega), E.chainClass_card hK] at hc
          split_ifs at hc <;> omega))
        (mem_union_left _ (mem_union_left _ hx0)) h1
  obtain ⟨hj0_ge4, _, hsame_D1⟩ : 4 ≤ j₀ ∧ M ∪ E.chainClass 1 ≠ univ ∧
      ∀ x ∈ M ∪ E.chainClass 1, ∀ y ∈ M ∪ E.chainClass 1,
        T.toGraph.degree x = T.toGraph.degree y := by
    rcases isSplitPair_dichotomy hT.isLR (by clear * - hj0_ge3; dsimp [j₀]; omega)
        (by clear * - hj0_lt; dsimp [j₀]; omega) hsp_j2 with ⟨_, hu, _⟩ | ⟨h2, hne, hs⟩
    · exact absurd hu hD1_ne_univ
    · exact ⟨by clear * - h2 hj0_ge3; dsimp [j₀] at h2 ⊢; omega, hne, hs⟩
  have hM_deg_ge3 : ∀ x ∈ M, 3 ≤ T.toGraph.degree x := fun x hx ↦ by
    rw [T.degree_of_mem_pSet ha2 hab hb (by omega) hx]
    have hspc1_ge1 : 1 ≤ T.spCount 1 := card_pos.2 ⟨s, mem_filter.2 ⟨mem_univ _, hs1⟩⟩
    simp only [LRTemplate.pairDegVal_eq_sum]
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 1 + 1 < T.nP by omega, ↓reduceIte,
      show 1 ≠ T.a by omega, show 1 ≠ T.b by omega, or_self]; omega
  have hj3_lt : (j₀ - 3) + 1 < Fintype.card (LRVertex T) := by clear * - hj0_lt; dsimp [j₀]; omega
  have hj3_eq : (j₀ - 3) + 1 = j₀ - 2 := by clear * - hj0_ge4; dsimp [j₀]; omega
  obtain ⟨_, _, hdisj_M1, hCr_j3, hπ_j3⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj3_lt (by rw [hj3_eq]; exact hsp_j2)
  rw [Nat.add_sub_cancel, hj3_eq] at hπ_j3
  have hCr_j3' : splitClass hT.isLR (j₀ - 3) hj3_lt = M ∪ E.chainClass 1 := by
    simpa only [Nat.add_sub_cancel] using hCr_j3
  have hE0_j3 : E₀ ∈ colorPartition T.toGraph (j₀ - 3) := by
    rw [hπ_j3]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
      have hc := congrArg Finset.card e; rw [card_union_of_disjoint hdisj_U0ch0,
        card_union_of_disjoint hdisj_02, T.card_pSet (by omega), T.card_pSet (by omega),
        hchain0, card_union_of_disjoint hdisj_3_c4, LRTemplate.c4_eq_union, Nat.sub_zero,
          Nat.add_zero,
        T.card_pSet (by omega), card_union_of_disjoint (T.pSet_disjoint (by omega)),
        T.card_pSet (by omega), T.card_pSet (by omega), E.chainClass_card hK] at hc
      split_ifs at hc <;> omega,
      mem_erase.2 ⟨fun e ↦ by
        have hc := congrArg Finset.card e; rw [card_union_of_disjoint hdisj_U0ch0,
          card_union_of_disjoint hdisj_02, T.card_pSet (by omega), T.card_pSet (by omega),
          T.card_pSet (by omega)] at hc; clear * - hc; omega, hE0_j2⟩⟩)
  have hE0_no_sing : ∀ u : Fin T.nS, (.inr u : LRVertex T) ∉ E₀ := fun u hm ↦ by
    rcases mem_union.1 hm with hU | hc
    · rcases mem_union.1 hU with h0 | h2 <;> exact not_mem_pSet_inr_l34 T u _ ‹_›
    · rw [hchain0] at hc; simp only [LRTemplate.c4_eq_union, mem_union] at hc
      rcases hc with h | h | h <;> exact not_mem_pSet_inr_l34 T u _ ‹_›
  have hu_j3 : ∀ u : Fin T.nS, E.singQ ≠ some u →
      T.singSet u ∈ colorPartition T.toGraph (j₀ - 3) := fun u hnu ↦ by
    have hu0 : T.singSet u ∈ colorPartition T.toGraph j₀ := by
      rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
        mem_image.2 ⟨u, mem_filter.2 ⟨mem_univ u, hnu⟩, rfl⟩
    have hu1 : T.singSet u ∈ colorPartition T.toGraph (j₀ - 1) := by
      rw [hπ_j1]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr_l34 T u _
        (by rw [← e]; exact mem_singleton_self _), mem_erase.2 ⟨fun e ↦
          not_mem_pSet_inr_l34 T u _ (by rw [← e]; exact mem_singleton_self _), hu0⟩⟩)
    have hu2 : T.singSet u ∈ colorPartition T.toGraph (j₀ - 2) := by
      rw [hπ_j2]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
        have hc := congrArg Finset.card e
        have hge := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
        rw [T.card_singSet] at hc; clear * - hc hge; omega,
        mem_erase.2 ⟨fun e ↦ by
          have hc := congrArg Finset.card e
          rw [T.card_singSet, card_union_of_disjoint hdisj_02, T.card_pSet (by omega),
            T.card_pSet (by omega)] at hc; clear * - hc; omega, hu1⟩⟩)
    rw [hπ_j3]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
      have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three (m := 1) hK
      rw [T.card_singSet] at hc; clear * - hc hge; omega,
      mem_erase.2 ⟨fun e ↦
        not_mem_pSet_inr_l34 T u 1 (by dsimp only [M] at e; rw [← e]; exact mem_singleton_self _),
        hu2⟩⟩)
  by_cases hlp1 : 1 ≤ E.lp
  · by_cases h10 : E.lp = 1 ∧ E.t = 0
    · obtain ⟨_, hdeg2, _, _, _, _, _, _, _, _, _⟩ :=
        E.obs_degree_bottom6_t0 hmax (by omega) h10.2
      have h1 : E.chainClass 1 = T.c6 E.d E.c 0 := by
        simp [StandardEndData.chainClass_eq_ite, h10.1]
      obtain ⟨x1, hx1⟩ := T.pSet_nonempty (m := 1) (by omega)
      obtain ⟨y, hy⟩ := E.chainClass_nonempty (m := 1) hK
      have h_eq := hsame_D1 x1 (mem_union_left _ hx1) y (mem_union_right _ hy)
      have h_ge := hM_deg_ge3 x1 hx1; have h_2 := hdeg2 y (h1 ▸ hy); clear * - h_eq h_ge h_2; omega
    · have h2_le : 2 ≤ E.lp + E.t := by have := E.ht; clear * - hlp1 h10 this; omega
      have hch2_j3 : E.chainClass 2 ∈ colorPartition T.toGraph (j₀ - 3) := by
        have hch2_j2 : E.chainClass 2 ∈ colorPartition T.toGraph (j₀ - 2) := by
          rw [hπ_j2]
          exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
            have := E.chainClass_inj h2_le (Nat.zero_le _) e; omega,
            mem_erase.2 ⟨(hU0_ne_ch 2 h2_le).symm, hch_j1 2 h2_le⟩⟩)
        rw [hπ_j3]
        exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
          have := E.chainClass_inj h2_le hK e; omega,
          mem_erase.2 ⟨(hM_ne_ch 2 h2_le).symm, hch2_j2⟩⟩)
      have gM_E0 : classDeg T.toGraph M E₀ = some 2 := by
        simpa only [Nat.add_zero] using classDeg_union_right hdisj_U0ch0 gM_U0
          (classDeg_symm_zero (T.pSet_nonempty (by omega)) gB0_M)
      have g1_E0 : classDeg T.toGraph (E.chainClass 1) E₀ = some 1 := by
        have g1U : classDeg T.toGraph (E.chainClass 1) U₀ = some 0 :=
          classDeg_symm_zero (E.chainClass_nonempty hK) gU0_1
        have g10 : classDeg T.toGraph (E.chainClass 1) (E.chainClass 0) = some 1 := by
          simpa [show 0 < E.lp by omega, hstep0] using (E.chainClass_consec hmax (m := 0) hK).2
        simpa only [Nat.zero_add] using classDeg_union_right hdisj_U0ch0 g1U g10
      have gM_s : classDeg T.toGraph M (T.singSet s) = some 1 := by
        simpa [hs1] using (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s).1
      have g1_s : classDeg T.toGraph (E.chainClass 1) (T.singSet s) = some 0 := by
        have h1 : E.chainClass 1 = T.c6 E.d E.c (E.lp - 1) := by
          simp [StandardEndData.chainClass_eq_ite, hlp1]
        rw [h1]; simp only [LRTemplate.c6_eq_union]
        obtain ⟨r1, r2, r3⟩ := E.sp_c6_eq_false hmax (by omega : E.lp - 1 < E.lp) s hsq
        exact classDeg_union_left
          (by simpa [r1] using
            (T.classDeg_pSet_singSet ha2 hab (i := E.d - 1 - (E.lp - 1)) (by omega) s).1)
          (classDeg_union_left
            (by simpa [r2] using
              (T.classDeg_pSet_singSet ha2 hab (i := E.c + (E.lp - 1)) (by omega) s).1)
            (by simpa [r3] using
              (T.classDeg_pSet_singSet ha2 hab (i := T.nP - 1 - (E.lp - 1)) (by omega) s).1))
      have gM_2 : classDeg T.toGraph M (E.chainClass 2) = some 0 := by
        by_cases h2l : 2 ≤ E.lp
        · have h2 : E.chainClass 2 = T.c6 E.d E.c (E.lp - 2) := by
            simp [StandardEndData.chainClass_eq_ite, h2l]
          rw [h2]; simp only [LRTemplate.c6_eq_union]
          have hk1 := fun j ↦ (T.k22Count_eq_zero_iff 1).1 hkc1_0 j
          have ga : classDeg T.toGraph M (T.pSet (E.d - 1 - (E.lp - 2))) = some 0 := by
            simpa [hk1 (E.d - 1 - (E.lp - 2))] using
              T.classDeg_pSet_k22 ha2 hab (i := 1) (j := E.d - 1 - (E.lp - 2))
                (by omega) (by omega) (by omega) (by omega) (by omega)
          have gb : classDeg T.toGraph M (T.pSet (E.c + (E.lp - 2))) = some 0 := by
            simpa [hk1 (E.c + (E.lp - 2))] using
              T.classDeg_pSet_k22 ha2 hab (i := 1) (j := E.c + (E.lp - 2))
                (by omega) (by omega) (by omega) (by omega) (by omega)
          have gc : classDeg T.toGraph M (T.pSet (T.nP - 1 - (E.lp - 2))) = some 0 := by
            simpa [hk1 (T.nP - 1 - (E.lp - 2))] using
              T.classDeg_pSet_k22 ha2 hab (i := 1) (j := T.nP - 1 - (E.lp - 2))
                (by omega) (by omega) (by omega) (by omega) (by omega)
          exact classDeg_union_right
            (disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩) ga
            (classDeg_union_right (T.pSet_disjoint (by omega)) gb gc)
        · obtain ⟨sq, hsq'⟩ := E.hsingQ.2 (by have := E.ht; omega)
          have h2 : E.chainClass 2 = T.pSet (E.c - 1) ∪ T.singSet sq := by
            simp [StandardEndData.chainClass_eq_ite, h2l, hsq']
          rw [h2]
          simpa [(hM_mt_zero sq hsq').1, (hM_mt_zero sq hsq').2] using
            classDeg_union_right (T.pSet_disjoint_singSet _ _)
              (T.classDeg_pSet_k22 ha2 hab (i := 1) (j := E.c - 1)
                (by omega) (by omega) (by omega) (by omega) (by omega))
              (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) sq).1
      exact not_three_unbalanced hT.isLR (by clear * - hj0_ge4; dsimp [j₀]; omega) hj3_lt
        hE0_j3 (hu_j3 s hsq) hch2_j3
        (fun e ↦ hE0_no_sing s (by rw [e]; exact mem_singleton_self _))
        (fun e ↦ by
          have hc := congrArg Finset.card e; rw [card_union_of_disjoint hdisj_U0ch0,
            card_union_of_disjoint hdisj_02, T.card_pSet (by omega), T.card_pSet (by omega),
            hchain0, card_union_of_disjoint hdisj_3_c4, LRTemplate.c4_eq_union, Nat.sub_zero,
              Nat.add_zero,
            T.card_pSet (by omega), card_union_of_disjoint (T.pSet_disjoint (by omega)),
            T.card_pSet (by omega), T.card_pSet (by omega), E.chainClass_card h2_le] at hc
          split_ifs at hc <;> omega)
        (fun e ↦ by
          have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three (m := 2) h2_le
          rw [T.card_singSet] at hc; clear * - hc hge; omega)
        (by
          rw [hCr_j3']
          exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
            gM_E0 g1_E0 (by decide))
        (by
          rw [hCr_j3']
          exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
            gM_s g1_s (by decide))
        (by
          rw [hCr_j3']
          exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
            gM_2 (E.chainClass_consec hmax (m := 1) h2_le).1
            (by have := E.chainStepDeg_pos 1; clear * - this; omega))
  · exact E.l34_d4_no_sp1_lp0 hmax hd4 (by omega) (by have := E.ht; omega) hsq hs1 hstep0
      hia_sp_k hsp_singAtQ_ch0 hM_mt_zero hkc1_0 hsp_j2 hj0_ge4 hsame_D1 hM_deg_ge3

include hmax in
private theorem StandardEndData.l34_d4_iso_evenLR23_5 (hd4 : E.d = T.ell + 4) (hb1 : T.b = T.a + 1)
    (hchain0 : E.chainClass 0 = T.pSet 3 ∪ T.c4 0)
    (hi0 : T.intr 0 = false) (hi2_raw : T.intr 2 = true) (hkc2_raw : T.k22Count 2 = 0)
    (hia_sp_k : T.intr T.a = false ∧ T.spCount T.a = 0 ∧ T.k22Count T.a = 0)
    (hib_k : T.intr T.b = false ∧ T.k22Count T.b = 0)
    (hi3_k3 : T.intr 3 = true ∧ T.k22Count 3 = 0)
    (hkc1_0 : T.k22Count 1 = 0) (hspc1_0 : T.spCount 1 = 0)
    (ht0 : E.t = 0) (_ : 1 ≤ E.lp) (hlp_mod1 : E.lp % 3 = 1)
    (hDE_univ : E.twoD (T.pSet 1) (E.lp - 1) ∪ E.twoE (T.pSet 0 ∪ T.pSet 2) (E.lp - 1) = univ)
    (hD_deg2 : ∀ x ∈ E.twoD (T.pSet 1) (E.lp - 1), T.toGraph.degree x = 2)
    (hic1 : T.intr (E.c - 1) = false) (hic : T.intr E.c = false) (hin : T.intr (T.nP - 1) = true)
    (hkc_c1 : T.k22Count (E.c - 1) = 0) (hkc_c : T.k22Count E.c = 0)
    (hkc_n : T.k22Count (T.nP - 1) = 0)
    (hmid : ∀ h, 1 ≤ h → h < E.lp →
      T.intr (E.d - 1 - h) = decide ((E.lp - h) % 3 ≠ 1) ∧
      T.intr (E.c + h) = decide ((E.lp - h) % 3 ≠ 1) ∧
      T.intr (T.nP - 1 - h) = decide ((E.lp - h) % 3 ≠ 1) ∧
      T.k22Count (E.d - 1 - h) = 0 ∧ T.k22Count (E.c + h) = 0 ∧
      T.k22Count (T.nP - 1 - h) = 0 ∧
      T.spCount (E.d - 1 - h) = 0 ∧ T.spCount (E.c + h) = 0 ∧
      T.spCount (T.nP - 1 - h) = 0) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, _, _, _, _, _⟩ := E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let U₀ := T.pSet 0 ∪ T.pSet 2
  let M := T.pSet 1
  have hnS0 : T.nS = 0 := by
    by_contra hne
    have hmem : (.inr ⟨0, by omega⟩ : LRVertex T) ∈
        E.twoD M (E.lp - 1) ∪ E.twoE U₀ (E.lp - 1) := hDE_univ ▸ mem_univ _
    simp only [StandardEndData.twoD_eq_union, StandardEndData.twoE_eq_union] at hmem
    have hno_c6 : ∀ k ≤ E.lp, (.inr ⟨0, by omega⟩ : LRVertex T) ∉ E.chainClass k := fun k hk hm ↦ by
      by_cases hk0 : k = 0
      · rw [hk0, hchain0] at hm; simp only [LRTemplate.c4_eq_union, mem_union] at hm
        rcases hm with h | h | h <;> exact not_mem_pSet_inr_l34 T _ _ ‹_›
      · have he : E.chainClass k = T.c6 E.d E.c (E.lp - k) := by
          simp [StandardEndData.chainClass_eq_ite, hk]
        rw [he] at hm; simp only [LRTemplate.c6_eq_union, mem_union] at hm
        rcases hm with h | h | h <;> exact not_mem_pSet_inr_l34 T _ _ ‹_›
    rcases mem_union.1 hmem with hD | hE
    · rcases mem_union.1 hD with hM' | hC
      · exact not_mem_pSet_inr_l34 T _ 1 hM'
      · obtain ⟨i, hi, hmi⟩ := mem_biUnion.1 hC
        exact hno_c6 (i + 1) (by rw [mem_filter, mem_Iic] at hi; omega) hmi
    · rcases mem_union.1 hE with hU0' | hC
      · rcases mem_union.1 hU0' with hU | h0
        · rcases mem_union.1 hU with h0' | h2' <;> exact not_mem_pSet_inr_l34 T _ _ ‹_›
        · exact hno_c6 0 (Nat.zero_le _) h0
      · obtain ⟨i, hi, hmi⟩ := mem_biUnion.1 hC
        exact hno_c6 (i + 1) (by rw [mem_filter, mem_Iic] at hi; omega) hmi
  have hi1_f : T.intr 1 = false := by
    obtain ⟨x1, hx1⟩ := T.pSet_nonempty (m := 1) (by omega)
    have hd := (hD_deg2 x1 (subset_union_left hx1)).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hx1)
    simp only [LRTemplate.pairDegVal_eq_sum] at hd
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 1 + 1 < T.nP by omega, ↓reduceIte,
      show 1 ≠ T.a by omega, show 1 ≠ T.b by omega, or_self, hkc1_0, hspc1_0] at hd
    cases b : T.intr 1 <;> simp [b] at hd ⊢
  let k := E.lp / 3
  have hlp_k : E.lp = 3 * k + 1 := by dsimp [k]; omega
  have hN_k : T.nP = 9 * k + 9 := by omega
  have ha_k : T.a = 6 * k + 6 := by omega
  have hb_k : T.b = 6 * k + 7 := by omega
  refine IsClassifiedMax4.of_even23 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))))) ?_
  refine T.iso_evenString_of_spec (evenLR23_5_wordSpec k) hN_k hnS0 ha_k hb_k (fun i hi ↦ ?_)
    (fun i hi j _ ↦ ?_)
  · simp only [evenLR23_5_sym_eq_ite]
    by_cases h0 : i = 0
    · subst h0; simp [hi0, LRSymbol.internalAt_eq_cases]
    · simp only [h0, ↓reduceIte]
      by_cases hX : i = 6 * k + 6 ∨ i = 6 * k + 7
      · simp only [hX, ↓reduceIte]
        rcases hX with rfl | rfl
        · rw [show LRSymbol.internalAt .X (6 * k + 6) (9 * k + 9) = false by
              simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false_iff_not]; omega, ← ha_k]
          exact hia_sp_k.1
        · rw [show LRSymbol.internalAt .X (6 * k + 7) (9 * k + 9) = false by
              simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false_iff_not]; omega, ← hb_k]
          exact hib_k.1
      · simp only [hX, ↓reduceIte]
        by_cases h1 : i = 1
        · subst h1; simp [hi1_f, LRSymbol.internalAt_eq_cases]
        · by_cases h2 : i = 2
          · subst h2; simp [hi2_raw, LRSymbol.internalAt_eq_cases]
          · by_cases h3 : i = 3
            · subst h3; simp [hi3_k3.1, LRSymbol.internalAt_eq_cases]
            · by_cases hc1' : i = 3 * k + 4
              · subst hc1'
                have hcond : 3 * k + 4 = 1 ∨
                    (4 ≤ 3 * k + 4 ∧ 3 * k + 4 ≤ 3 * k + 4 ∧ (3 * k + 4 - (3 * k + 4)) % 3 = 0) ∨
                    (3 * k + 5 ≤ 3 * k + 4 ∧ 3 * k + 4 ≤ 6 * k + 5 ∧
                      (3 * k + 4 - (3 * k + 5)) % 3 = 0) ∨
                    (6 * k + 8 ≤ 3 * k + 4 ∧ (9 * k + 8 - (3 * k + 4)) % 3 = 0) :=
                  Or.inr (Or.inl ⟨by omega, le_rfl, by simp⟩)
                simp only [hcond, ↓reduceIte]
                rw [show LRSymbol.internalAt .d0 (3 * k + 4) (9 * k + 9) = false by
                    simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false_iff_not]; omega,
                  show 3 * k + 4 = E.c - 1 by omega]; exact hic1
              · by_cases hc' : i = 3 * k + 5
                · subst hc'
                  have hcond : 3 * k + 5 = 1 ∨
                      (4 ≤ 3 * k + 5 ∧ 3 * k + 5 ≤ 3 * k + 4 ∧
                        (3 * k + 4 - (3 * k + 5)) % 3 = 0) ∨
                      (3 * k + 5 ≤ 3 * k + 5 ∧ 3 * k + 5 ≤ 6 * k + 5 ∧
                        (3 * k + 5 - (3 * k + 5)) % 3 = 0) ∨
                      (6 * k + 8 ≤ 3 * k + 5 ∧ (9 * k + 8 - (3 * k + 5)) % 3 = 0) :=
                    Or.inr (Or.inr (Or.inl ⟨le_rfl, by omega, by simp⟩))
                  simp only [hcond, ↓reduceIte]
                  rw [show LRSymbol.internalAt .d0 (3 * k + 5) (9 * k + 9) = false by
                      simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false_iff_not]; omega,
                    show 3 * k + 5 = E.c by omega]; exact hic
                · by_cases hn' : i = 9 * k + 8
                  · subst hn'
                    have hcond : 9 * k + 8 = 1 ∨
                        (4 ≤ 9 * k + 8 ∧ 9 * k + 8 ≤ 3 * k + 4 ∧
                          (3 * k + 4 - (9 * k + 8)) % 3 = 0) ∨
                        (3 * k + 5 ≤ 9 * k + 8 ∧ 9 * k + 8 ≤ 6 * k + 5 ∧
                          (9 * k + 8 - (3 * k + 5)) % 3 = 0) ∨
                        (6 * k + 8 ≤ 9 * k + 8 ∧ (9 * k + 8 - (9 * k + 8)) % 3 = 0) :=
                      Or.inr (Or.inr (Or.inr ⟨by omega, by simp⟩))
                    simp only [hcond, ↓reduceIte]
                    rw [show LRSymbol.internalAt .d0 (9 * k + 8) (9 * k + 9) = true by
                        simp only [LRSymbol.internalAt_eq_cases]; rfl,
                      show 9 * k + 8 = T.nP - 1 by omega]; exact hin
                  · by_cases hL : i < 3 * k + 4
                    · have hm := (hmid (3 * k + 4 - i) (by omega) (by omega)).1
                      rw [show E.d - 1 - (3 * k + 4 - i) = i by omega] at hm; rw [hm]
                      have hcond : (i = 1 ∨ (4 ≤ i ∧ i ≤ 3 * k + 4 ∧ (3 * k + 4 - i) % 3 = 0) ∨
                          (3 * k + 5 ≤ i ∧ i ≤ 6 * k + 5 ∧ (i - (3 * k + 5)) % 3 = 0) ∨
                          (6 * k + 8 ≤ i ∧ (9 * k + 8 - i) % 3 = 0)) ↔
                          (E.lp - (3 * k + 4 - i)) % 3 = 1 := by omega
                      by_cases hc : (E.lp - (3 * k + 4 - i)) % 3 = 1
                      · simp only [hcond.2 hc, ↓reduceIte, LRSymbol.internalAt_eq_cases]
                        rw [decide_eq_false (not_not.2 hc), decide_eq_false (by omega)]
                      · have hnc : ¬ (i = 1 ∨ (4 ≤ i ∧ i ≤ 3 * k + 4 ∧ (3 * k + 4 - i) % 3 = 0) ∨
                            (3 * k + 5 ≤ i ∧ i ≤ 6 * k + 5 ∧ (i - (3 * k + 5)) % 3 = 0) ∨
                            (6 * k + 8 ≤ i ∧ (9 * k + 8 - i) % 3 = 0)) := fun h ↦ hc (hcond.1 h)
                        simp only [hnc, ↓reduceIte, LRSymbol.internalAt_eq_cases]
                        exact decide_eq_true hc
                    · by_cases hM' : i < 6 * k + 6
                      · have hm := (hmid (i - (3 * k + 5)) (by omega) (by omega)).2.1
                        rw [show E.c + (i - (3 * k + 5)) = i by omega] at hm; rw [hm]
                        have hcond : (i = 1 ∨ (4 ≤ i ∧ i ≤ 3 * k + 4 ∧ (3 * k + 4 - i) % 3 = 0) ∨
                            (3 * k + 5 ≤ i ∧ i ≤ 6 * k + 5 ∧ (i - (3 * k + 5)) % 3 = 0) ∨
                            (6 * k + 8 ≤ i ∧ (9 * k + 8 - i) % 3 = 0)) ↔
                            (E.lp - (i - (3 * k + 5))) % 3 = 1 := by omega
                        by_cases hc : (E.lp - (i - (3 * k + 5))) % 3 = 1
                        · simp only [hcond.2 hc, ↓reduceIte, LRSymbol.internalAt_eq_cases]
                          rw [decide_eq_false (not_not.2 hc), decide_eq_false (by omega)]
                        · have hnc : ¬ (i = 1 ∨
                              (4 ≤ i ∧ i ≤ 3 * k + 4 ∧ (3 * k + 4 - i) % 3 = 0) ∨
                              (3 * k + 5 ≤ i ∧ i ≤ 6 * k + 5 ∧ (i - (3 * k + 5)) % 3 = 0) ∨
                              (6 * k + 8 ≤ i ∧ (9 * k + 8 - i) % 3 = 0)) := fun h ↦ hc (hcond.1 h)
                          simp only [hnc, ↓reduceIte, LRSymbol.internalAt_eq_cases]
                          exact decide_eq_true hc
                      · have hm := (hmid (9 * k + 8 - i) (by omega) (by omega)).2.2.1
                        rw [show T.nP - 1 - (9 * k + 8 - i) = i by omega] at hm; rw [hm]
                        have hcond : (i = 1 ∨ (4 ≤ i ∧ i ≤ 3 * k + 4 ∧ (3 * k + 4 - i) % 3 = 0) ∨
                            (3 * k + 5 ≤ i ∧ i ≤ 6 * k + 5 ∧ (i - (3 * k + 5)) % 3 = 0) ∨
                            (6 * k + 8 ≤ i ∧ (9 * k + 8 - i) % 3 = 0)) ↔
                            (E.lp - (9 * k + 8 - i)) % 3 = 1 := by omega
                        by_cases hc : (E.lp - (9 * k + 8 - i)) % 3 = 1
                        · simp only [hcond.2 hc, ↓reduceIte, LRSymbol.internalAt_eq_cases]
                          rw [decide_eq_false (not_not.2 hc), decide_eq_false (by omega)]
                        · have hnc : ¬ (i = 1 ∨
                              (4 ≤ i ∧ i ≤ 3 * k + 4 ∧ (3 * k + 4 - i) % 3 = 0) ∨
                              (3 * k + 5 ≤ i ∧ i ≤ 6 * k + 5 ∧ (i - (3 * k + 5)) % 3 = 0) ∨
                              (6 * k + 8 ≤ i ∧ (9 * k + 8 - i) % 3 = 0)) := fun h ↦ hc (hcond.1 h)
                          simp only [hnc, ↓reduceIte, LRSymbol.internalAt_eq_cases]
                          exact decide_eq_true hc
  · have hkci : T.k22Count i = 0 := by
      by_cases h0 : i = 0
      · exact h0 ▸ (T.k22Count_eq_zero_iff 0).2 fun m ↦ (hT.k22_zero_at_zero hmax m).1
      · by_cases h1 : i = 1
        · exact h1 ▸ hkc1_0
        · by_cases h2 : i = 2
          · exact h2 ▸ hkc2_raw
          · by_cases h3 : i = 3
            · exact h3 ▸ hi3_k3.2
            · by_cases ha' : i = T.a
              · exact ha' ▸ hia_sp_k.2.2
              · by_cases hb' : i = T.b
                · exact hb' ▸ hib_k.2
                · by_cases hc1' : i = E.c - 1
                  · exact hc1' ▸ hkc_c1
                  · by_cases hc' : i = E.c
                    · exact hc' ▸ hkc_c
                    · by_cases hn' : i = T.nP - 1
                      · exact hn' ▸ hkc_n
                      · by_cases hL : i < E.d - 1
                        · have hm := (hmid (E.d - 1 - i) (by omega) (by omega)).2.2.2.1
                          rw [show E.d - 1 - (E.d - 1 - i) = i by omega] at hm; exact hm
                        · by_cases hM' : i < T.a
                          · have hm := (hmid (i - E.c) (by omega) (by omega)).2.2.2.2.1
                            rw [show E.c + (i - E.c) = i by omega] at hm; exact hm
                          · have hm := (hmid (T.nP - 1 - i) (by omega) (by omega)).2.2.2.2.2.1
                            rw [show T.nP - 1 - (T.nP - 1 - i) = i by omega] at hm; exact hm
    exact (T.k22Count_eq_zero_iff i).1 hkci j

include hmax in
private theorem StandardEndData.l34_d4_finish (hd4 : E.d = T.ell + 4) (hK : 0 < E.lp + E.t)
    (hb1 : T.b = T.a + 1) (hj0_ge3 : 3 ≤ E.q - T.ell - 1)
    (hj0_lt : E.q - T.ell - 1 + 1 < Fintype.card (LRVertex T))
    (hchain0 : E.chainClass 0 = T.pSet 3 ∪ T.c4 0)
    (hsp_j1 : IsSplitPair T.toGraph (E.q - T.ell - 1 - 1)
      (T.pSet 0 ∪ T.pSet 2) (E.chainClass 0))
    (hU0_j1 : T.pSet 0 ∪ T.pSet 2 ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 1))
    (hM_j1 : T.pSet 1 ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 1))
    (hch_j1 : ∀ k ≤ E.lp + E.t,
      E.chainClass k ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 1))
    (hU0_ne_M : T.pSet 0 ∪ T.pSet 2 ≠ T.pSet 1)
    (hU0_ne_ch : ∀ k ≤ E.lp + E.t, T.pSet 0 ∪ T.pSet 2 ≠ E.chainClass k)
    (hM_ne_ch : ∀ k ≤ E.lp + E.t, T.pSet 1 ≠ E.chainClass k)
    (hdisj_U0M : Disjoint (T.pSet 0 ∪ T.pSet 2) (T.pSet 1))
    (gU0_M : classDeg T.toGraph (T.pSet 0 ∪ T.pSet 2) (T.pSet 1) = some 1)
    (gM_U0 : classDeg T.toGraph (T.pSet 1) (T.pSet 0 ∪ T.pSet 2) = some 2)
    (hU0_zero : ∀ C ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 1),
      C ≠ T.pSet 0 ∪ T.pSet 2 → C ≠ T.pSet 1 → C ≠ E.chainClass 0 →
      classDeg T.toGraph (T.pSet 0 ∪ T.pSet 2) C = some 0)
    (hB0_zero : ∀ C ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 1),
      C ≠ T.pSet 0 ∪ T.pSet 2 → C ≠ E.chainClass 0 → C ≠ E.chainClass 1 →
      classDeg T.toGraph (E.chainClass 0) C = some 0)
    (hdeg_U0_3 : ∀ x ∈ T.pSet 0 ∪ T.pSet 2, T.toGraph.degree x = 3)
    (hi0 : T.intr 0 = false) (hi2_raw : T.intr 2 = true) (hkc2_raw : T.k22Count 2 = 0)
    (hia_sp_k : T.intr T.a = false ∧ T.spCount T.a = 0 ∧ T.k22Count T.a = 0)
    (hib_k : T.intr T.b = false ∧ T.k22Count T.b = 0)
    (hi3_k3 : T.intr 3 = true ∧ T.k22Count 3 = 0)
    (hkc1_0 : T.k22Count 1 = 0) (hspc1_0 : T.spCount 1 = 0) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, _, _, _, _, _⟩ := E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let j₀ := E.q - T.ell - 1
  let U₀ := T.pSet 0 ∪ T.pSet 2
  let M := T.pSet 1
  have hM_cl : ∀ x ∈ M, degInto T.toGraph (U₀ ∪ M) x = T.toGraph.degree x := fun x hx ↦ by
    rw [degInto_union hdisj_U0M, (classDeg_eq_some_iff.1 gM_U0).2 x hx,
      (classDeg_eq_some_iff.1 (T.classDeg_pSet_self ha2 hab (i := 1) (by omega))).2 x hx,
      T.degree_of_mem_pSet ha2 hab hb (by omega) hx]
    simp only [LRTemplate.pairDegVal_eq_sum]
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 1 + 1 < T.nP by omega, ↓reduceIte,
      show 1 ≠ T.a by omega, show 1 ≠ T.b by omega, or_self, hkc1_0, hspc1_0]; omega
  have hM_zero : ∀ C ∈ colorPartition T.toGraph (j₀ - 1),
      C ≠ U₀ → C ≠ M → classDeg T.toGraph M C = some 0 := fun C hC hnU hnM ↦
    classDeg_eq_some_iff.2 ⟨T.pSet_nonempty (by omega), fun x hx ↦
      (adj_mem_and_degInto_zero_of_degInto_eq_degree (hM_cl x hx)).2 C
        (disjoint_union_left.2 ⟨disjoint_of_mem_colorPartition hU0_j1 hC hnU.symm,
          disjoint_of_mem_colorPartition hM_j1 hC hnM.symm⟩)⟩
  have hpairs : ∀ i < T.nP,
      T.pSet i ⊆ E.twoD M (E.lp + E.t - 1) ∪ E.twoE U₀ (E.lp + E.t - 1) := fun i hi ↦ by
    simp only [StandardEndData.twoD_eq_union, StandardEndData.twoE_eq_union]
    have hch_sub : ∀ k ≤ E.lp + E.t,
        E.chainClass k ⊆
          (M ∪ ((Iic (E.lp + E.t - 1)).filter (fun m ↦ m % 3 = 0)).biUnion
            (fun m ↦ E.chainClass (m + 1))) ∪
          ((U₀ ∪ E.chainClass 0) ∪ ((Iic (E.lp + E.t - 1)).filter (fun m ↦ m % 3 ≠ 0)).biUnion
            (fun m ↦ E.chainClass (m + 1))) := fun k hk ↦ by
      by_cases hk0 : k = 0
      · subst hk0; exact (subset_union_right.trans subset_union_left).trans subset_union_right
      · rw [show k = (k - 1) + 1 by omega]
        by_cases hmod : (k - 1) % 3 = 0
        · have hmem : k - 1 ∈ (Iic (E.lp + E.t - 1)).filter (fun m ↦ m % 3 = 0) :=
            mem_filter.2 ⟨mem_Iic.2 (by omega), hmod⟩
          exact (subset_biUnion_of_mem (fun m ↦ E.chainClass (m + 1)) hmem).trans
            (subset_union_right.trans subset_union_left)
        · have hmem : k - 1 ∈ (Iic (E.lp + E.t - 1)).filter (fun m ↦ m % 3 ≠ 0) :=
            mem_filter.2 ⟨mem_Iic.2 (by omega), hmod⟩
          exact (subset_biUnion_of_mem (fun m ↦ E.chainClass (m + 1)) hmem).trans
            (subset_union_right.trans subset_union_right)
    by_cases h02 : i = 0 ∨ i = 2
    · rcases h02 with rfl | rfl
      · exact ((subset_union_left.trans subset_union_left).trans subset_union_left).trans
          subset_union_right
      · exact ((subset_union_right.trans subset_union_left).trans subset_union_left).trans
          subset_union_right
    · by_cases h1 : i = 1
      · subst h1; exact subset_union_left.trans subset_union_left
      · by_cases hch0 : i = 3 ∨ i = T.a ∨ i = T.b
        · refine subset_trans ?_ (hch_sub 0 (Nat.zero_le _))
          rw [hchain0, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
          rcases hch0 with rfl | rfl | rfl
          · exact subset_union_left
          · exact subset_union_left.trans subset_union_right
          · exact subset_union_right.trans subset_union_right
        · by_cases hc1 : E.t = 1 ∧ i = E.c - 1
          · obtain ⟨ht1, rfl⟩ := hc1; obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
            have hm : E.chainClass (E.lp + 1) = T.pSet (E.c - 1) ∪ T.singSet sq := by
              simp [StandardEndData.chainClass_eq_ite, show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq]
            exact (hm ▸ subset_union_left).trans (hch_sub (E.lp + 1) (by omega))
          · have h_in_c6 : ∃ h < E.lp, i = E.d - 1 - h ∨ i = E.c + h ∨ i = T.nP - 1 - h := by
              by_cases h1' : i < E.d
              · exact ⟨E.d - 1 - i, by omega, Or.inl (by omega)⟩
              · by_cases h2' : i < T.a
                · exact ⟨i - E.c, by have := E.ht; omega,
                    Or.inr (Or.inl (by have := E.ht; omega))⟩
                · exact ⟨T.nP - 1 - i, by omega, Or.inr (Or.inr (by omega))⟩
            obtain ⟨h, hh, hcase⟩ := h_in_c6
            have hm : E.chainClass (E.lp - h) = T.c6 E.d E.c h := by
              simp [StandardEndData.chainClass_eq_ite, show E.lp - h ≤ E.lp by omega,
                show E.lp - (E.lp - h) = h by omega]
            refine subset_trans ?_ (hm ▸ hch_sub (E.lp - h) (by omega))
            simp only [LRTemplate.c6_eq_union]
            rcases hcase with rfl | rfl | rfl
            · exact subset_union_left
            · exact subset_union_left.trans subset_union_right
            · exact subset_union_right.trans subset_union_right
  obtain ⟨ht0, hlp_pos, hlp_mod1, hDE_univ, hD_deg2, _, hic1, hic, hin, hkc_c1, hkc_c, hkc_n,
      hmid⟩ := E.terminal_of_two_chain_deg3 hmax (j := j₀ - 1)
    (by dsimp [j₀]; omega) (by dsimp [j₀]; omega)
    hK hU0_j1 hM_j1 hU0_ne_M hch_j1 hU0_ne_ch hM_ne_ch
    hsp_j1 gU0_M gM_U0 hU0_zero hM_zero hB0_zero (by rw [T.card_pSet (by omega)])
    (fun ⟨s, hs⟩ ↦ absurd hs (not_mem_pSet_inr_l34 T s 1))
    hdeg_U0_3
    (fun s hm ↦ by rcases mem_union.1 hm with h0 | h2 <;> exact not_mem_pSet_inr_l34 T s _ ‹_›)
    hpairs
  exact E.l34_d4_iso_evenLR23_5 hmax hd4 hb1 hchain0 hi0 hi2_raw hkc2_raw hia_sp_k hib_k hi3_k3
    hkc1_0 hspc1_0 ht0 hlp_pos hlp_mod1 hDE_univ hD_deg2 hic1 hic hin hkc_c1 hkc_c hkc_n hmid

include hmax in
/-- **Lemma 5.15 (`d = ℓ + 4, 0 < ℓ + t`)**: proves `T.spCount 1 = 0`, applies
`terminal_of_two_chain_deg3` at `j = j₀ - 1, A_j = U₀, M = P_1`, and constructs an isomorphism
to `evenLR23_5 k`. -/
theorem StandardEndData.lem_l34_d4_pos (hd4 : E.d = T.ell + 4) (hK : 0 < E.lp + E.t) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, hj0_ge1, hj0_lt, hchain0, _, hCr_eq, hπ_j0⟩ :=
    E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨hb1, hk_2b, hsp_j0, hj0_ge2, hsp_j1, hi0, hi2_raw, hspc0, hspc2_raw, hkc2_raw,
      hdeg_U0_3⟩ := E.l34_setup hmax (Or.inr hd4)
  have hp3 : E.d - 1 - T.ell = 3 := by omega
  have hpm2 : E.d - 1 - T.ell - 1 = 2 := by omega
  rw [hpm2] at hk_2b hsp_j0 hsp_j1 hi2_raw hspc2_raw hkc2_raw hdeg_U0_3
  rw [hp3] at hchain0
  let j₀ := E.q - T.ell - 1
  let U₀ := T.pSet 0 ∪ T.pSet 2
  let M := T.pSet 1
  let E₀ := U₀ ∪ E.chainClass 0
  have hdisj_02 : Disjoint (T.pSet 0) (T.pSet 2) := T.pSet_disjoint (by decide)
  have hdisj_3_c4 : Disjoint (T.pSet 3) (T.c4 0) :=
    disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
  have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, _, _, hπ_j1⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj1_lt (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0)
  rw [Nat.add_sub_cancel, show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] at hπ_j1
  have hU0_j1 : U₀ ∈ colorPartition T.toGraph (j₀ - 1) := by rw [hπ_j1]; exact mem_insert_self _ _
  have hM_j0 : M ∈ colorPartition T.toGraph j₀ := by
    rw [hπ_j0]; exact mem_union_left _ <| mem_union_right _ <|
      mem_image.2 ⟨1, mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩, rfl⟩
  have hM_j1 : M ∈ colorPartition T.toGraph (j₀ - 1) := by
    rw [hπ_j1]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦
      Finset.disjoint_left.1 (T.pSet_disjoint (by decide : (1 : ℕ) ≠ 2))
        (T.pSet_nonempty (m := 1) (by omega)).choose_spec
        (show _ ∈ T.pSet 2 by rw [← e]; exact (T.pSet_nonempty (m := 1) (by omega)).choose_spec),
      mem_erase.2 ⟨fun e ↦
        Finset.disjoint_left.1 (T.pSet_disjoint (by decide : (1 : ℕ) ≠ 0))
          (T.pSet_nonempty (m := 1) (by omega)).choose_spec
          (show _ ∈ T.pSet 0 by rw [← e]; exact (T.pSet_nonempty (m := 1) (by omega)).choose_spec),
        hM_j0⟩⟩)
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
  have hch_j1 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph (j₀ - 1) :=
    fun k hk ↦ by
      rw [hπ_j1]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
        have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three hk
        rw [T.card_pSet (by omega)] at hc; omega,
        mem_erase.2 ⟨fun e ↦ by
          have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three hk
          rw [T.card_pSet (by omega)] at hc; omega, hch_j0 k hk⟩⟩)
  have hU0_ne_M : U₀ ≠ M := fun e ↦ by
    have := congrArg Finset.card e
    rw [card_union_of_disjoint hdisj_02, T.card_pSet (by omega), T.card_pSet (by omega),
      T.card_pSet (by omega)] at this; omega
  have hU0_ne_ch : ∀ k ≤ E.lp + E.t, U₀ ≠ E.chainClass k := fun k hk e ↦ by
    have := congrArg Finset.card e
    rw [card_union_of_disjoint hdisj_02, T.card_pSet (by omega), T.card_pSet (by omega),
      E.chainClass_card hk] at this
    split_ifs at this <;> omega
  have hM_ne_ch : ∀ k ≤ E.lp + E.t, M ≠ E.chainClass k := fun k hk e ↦ by
    have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three hk
    rw [T.card_pSet (by omega)] at hc; omega
  have hE0_ne_univ : E₀ ≠ univ := fun e ↦ by
    obtain ⟨x1, hx1⟩ := T.pSet_nonempty (m := 1) (by omega)
    rcases mem_union.1 (e ▸ mem_univ x1) with hU | hc
    · exact Finset.disjoint_left.1
        (disjoint_of_mem_colorPartition hU0_j1 hM_j1 hU0_ne_M) hU hx1
    · exact Finset.disjoint_left.1
        (disjoint_of_mem_colorPartition (hch_j1 0 (Nat.zero_le _)) hM_j1
          (hM_ne_ch 0 (Nat.zero_le _)).symm) hc hx1
  obtain ⟨hj0_ge3, _, hsame_E0⟩ : 3 ≤ j₀ ∧ E₀ ≠ univ ∧
      ∀ x ∈ E₀, ∀ y ∈ E₀, T.toGraph.degree x = T.toGraph.degree y := by
    rcases isSplitPair_dichotomy hT.isLR (by omega) (by omega) hsp_j1 with
      ⟨_, hu, _⟩ | ⟨h2, hne, hs⟩
    · exact absurd hu hE0_ne_univ
    · exact ⟨by dsimp [j₀]; omega, hne, hs⟩
  have hdeg_E0_3 : ∀ x ∈ E₀, T.toGraph.degree x = 3 := fun x hx ↦ by
    obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
    exact (hsame_E0 x hx x0 (mem_union_left _ (mem_union_left _ hx0))).trans
      (hdeg_U0_3 x0 (mem_union_left _ hx0))
  have gU0_M : classDeg T.toGraph U₀ M = some 1 :=
    classDeg_union_left
      (T.classDeg_pSet_consec ha2 hab (i := 0) (j := 1) (by omega) (by omega) (Or.inl rfl))
      (T.classDeg_pSet_consec ha2 hab (i := 2) (j := 1) (by omega) (by omega) (Or.inr rfl))
  have gM_U0 : classDeg T.toGraph M U₀ = some 2 := by
    simpa using classDeg_union_right hdisj_02
      (T.classDeg_pSet_consec ha2 hab (i := 1) (j := 0) (by omega) (by omega) (Or.inr rfl))
      (T.classDeg_pSet_consec ha2 hab (i := 1) (j := 2) (by omega) (by omega) (Or.inl rfl))
  have hdisj_U0M : Disjoint U₀ M := disjoint_of_mem_colorPartition hU0_j1 hM_j1 hU0_ne_M
  have hdisj_U0ch0 : Disjoint U₀ (E.chainClass 0) :=
    disjoint_of_mem_colorPartition hU0_j1 (hch_j1 0 (Nat.zero_le _)) (hU0_ne_ch 0 (Nat.zero_le _))
  have hdisj_E0M : Disjoint E₀ M := disjoint_union_left.2
    ⟨hdisj_U0M, disjoint_of_mem_colorPartition (hch_j1 0 (Nat.zero_le _)) hM_j1
      (hM_ne_ch 0 (Nat.zero_le _)).symm⟩
  have hU0_cl_E0M : ∀ x ∈ U₀, degInto T.toGraph (E₀ ∪ M) x = 3 := fun x hx ↦ by
    rw [degInto_union hdisj_E0M, degInto_union hdisj_U0ch0,
      (classDeg_eq_some_iff.1 gU0_M).2 x hx]
    rcases mem_union.1 hx with h0 | h2
    · have g0U : degInto T.toGraph U₀ x = 0 := by
        rw [degInto_union hdisj_02,
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_self ha2 hab (i := 0) (by omega))).2 x h0, hi0,
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_k22 ha2 hab (i := 0) (j := 2)
            (by omega) (by omega) (by omega) (by omega) (by omega))).2 x h0,
          (hT.k22_zero_at_zero hmax 2).1]; rfl
      have g0c : degInto T.toGraph (E.chainClass 0) x = 2 := by
        rw [hchain0, degInto_union hdisj_3_c4,
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_k22 ha2 hab (i := 0) (j := 3)
            (by omega) (by omega) (by omega) (by omega) (by omega))).2 x h0,
          (hT.k22_zero_at_zero hmax 3).1,
          (classDeg_eq_some_iff.1 (T.classDeg_P0_c4_zero ha2 hab hb).1).2 x h0]; rfl
      omega
    · have g2U : degInto T.toGraph U₀ x = 1 := by
        rw [degInto_union hdisj_02,
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_k22 ha2 hab (i := 2) (j := 0)
            (by omega) (by omega) (by omega) (by omega) (by omega))).2 x h2,
          (hT.k22_zero_at_zero hmax 2).2,
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_self ha2 hab (i := 2) (by omega))).2 x h2,
          hi2_raw]; rfl
      have g2c : degInto T.toGraph (E.chainClass 0) x = 1 := by
        rw [hchain0, degInto_union hdisj_3_c4, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero,
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (i := 2) (j := 3)
            (by omega) (by omega) (Or.inl rfl))).2 x h2,
          degInto_union (T.pSet_disjoint (by omega)),
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_k22 ha2 hab (i := 2) (j := T.a)
            (by omega) (by omega) (by omega) (by omega) (by omega))).2 x h2,
          (hT.k22_zero_at_a hmax 2).2,
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_k22 ha2 hab (i := 2) (j := T.b)
            (by omega) (by omega) (by omega) (by omega) (by omega))).2 x h2, hk_2b]; rfl
      omega
  have hU0_zero : ∀ C ∈ colorPartition T.toGraph (j₀ - 1),
      C ≠ U₀ → C ≠ M → C ≠ E.chainClass 0 → classDeg T.toGraph U₀ C = some 0 :=
    fun C hC hnU hnM hnc ↦
      classDeg_eq_some_iff.2 ⟨(T.pSet_nonempty (by omega)).mono subset_union_left, fun x hx ↦
        (adj_mem_and_degInto_zero_of_degInto_eq_degree
          ((hU0_cl_E0M x hx).trans (hdeg_U0_3 x hx).symm)).2 C
          (disjoint_union_left.2 ⟨disjoint_union_left.2
            ⟨disjoint_of_mem_colorPartition hU0_j1 hC hnU.symm,
             disjoint_of_mem_colorPartition (hch_j1 0 (Nat.zero_le _)) hC hnc.symm⟩,
            disjoint_of_mem_colorPartition hM_j1 hC hnM.symm⟩)⟩
  -- Deduce `E.chainStepDeg 0 = 1`, `intr 3 = true`, `intr a = intr b = false`, and `hB0_zero`.
  have hstep0 : E.chainStepDeg 0 = 1 := by
    obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := T.a) (by omega)
    have hxa_ch0 : xa ∈ E.chainClass 0 := hchain0 ▸ mem_union_right _ (mem_union_left _ hxa)
    have hdisj : Disjoint (T.pSet 0 ∪ T.pSet T.b) (E.chainClass 1) :=
      disjoint_union_left.2
        ⟨(disjoint_of_mem_colorPartition hU0_j1 (hch_j1 1 hK) (hU0_ne_ch 1 hK)).mono_left
           subset_union_left,
         (disjoint_of_mem_colorPartition (hch_j1 0 (Nat.zero_le _)) (hch_j1 1 hK)
           (fun e ↦ by have := E.chainClass_inj (Nat.zero_le _) hK e; omega)).mono_left
           (hchain0 ▸ (subset_union_right.trans subset_union_right))⟩
    have hle := (degInto_le_degree (G := T.toGraph) ((T.pSet 0 ∪ T.pSet T.b) ∪ E.chainClass 1)
      xa).trans (hdeg_E0_3 xa (mem_union_right _ hxa_ch0)).le
    rw [degInto_union hdisj, degInto_union (T.pSet_disjoint (by omega)),
      (classDeg_eq_some_iff.1 (T.classDeg_pSet_P0 ha2 hab hb (Or.inl rfl))).2 xa hxa,
      (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (by omega) (by omega)
        (Or.inl hb1.symm))).2 xa hxa,
      (classDeg_eq_some_iff.1 (E.chainClass_consec hmax (m := 0) hK).1).2 xa hxa_ch0] at hle
    have := E.chainStepDeg_pos 0; omega
  have hia_sp_k : T.intr T.a = false ∧ T.spCount T.a = 0 ∧ T.k22Count T.a = 0 := by
    obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := T.a) (by omega)
    have hd := (hdeg_E0_3 xa (mem_union_right _ (hchain0 ▸ mem_union_right _
      (mem_union_left _ hxa)))).symm.trans (T.degree_of_mem_pSet ha2 hab hb (by omega) hxa)
    simp only [LRTemplate.pairDegVal_eq_sum] at hd
    simp only [show 0 < T.a by omega, show T.a + 1 < T.nP by omega, show T.a ≠ 0 by omega,
      ↓reduceIte, true_or] at hd
    refine ⟨by cases b : T.intr T.a <;> simp [b] at hd ⊢; omega, by omega, by omega⟩
  have hib_k : T.intr T.b = false ∧ T.k22Count T.b = 0 := by
    obtain ⟨xb, hxb⟩ := T.pSet_nonempty (m := T.b) (by omega)
    have hd := (hdeg_E0_3 xb (mem_union_right _ (hchain0 ▸ mem_union_right _
      (mem_union_right _ hxb)))).symm.trans (T.degree_of_mem_pSet ha2 hab hb (by omega) hxb)
    simp only [LRTemplate.pairDegVal_eq_sum] at hd
    by_cases hl0 : E.lp = 0
    · obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
      have hsp_sqc : T.sp sq E.c = false := by
        simp only [StandardEndData.chainStepDeg_eq_ite] at hstep0
        simp only [hl0, lt_irrefl, ↓reduceIte, hsq] at hstep0
        cases b : T.sp sq E.c <;> simp [b] at hstep0 ⊢
      have hsp_sqb : T.sp sq T.b = true := by
        have h := (E.ht1_spec sq hsq).2.2.2.2.2.1
        rw [show T.nP - 1 = T.b by omega, hsp_sqc] at h; exact h
      have hspb_ge1 : 1 ≤ T.spCount T.b :=
        card_pos.2 ⟨sq, mem_filter.2 ⟨mem_univ _, hsp_sqb⟩⟩
      simp only [show 0 < T.b by omega, show ¬ (T.b + 1 < T.nP) by omega, show T.b ≠ 0 by omega,
        ↓reduceIte, or_true] at hd
      exact ⟨by cases b : T.intr T.b <;> simp [b] at hd ⊢; omega, by omega⟩
    · simp only [show 0 < T.b by omega, show T.b + 1 < T.nP by omega, show T.b ≠ 0 by omega,
        ↓reduceIte, or_true] at hd
      exact ⟨by cases b : T.intr T.b <;> simp [b] at hd ⊢; omega, by omega⟩
  have hsp_singAtQ_ch0 : ∀ s : Fin T.nS, E.singQ ≠ some s → T.sp s 3 = false := fun s hnq ↦ by
    have hs_j0 : T.singSet s ∈ colorPartition T.toGraph j₀ := by
      rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
        mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hnq⟩, rfl⟩
    have hbal : IsBalancedWrt T.toGraph (E.chainClass 0) (T.singSet s) := by
      by_contra hnb
      have hu := (isBalancedWrt_or_isUnbalancedWrt
        (E.chainClass_nonempty (Nat.zero_le _)) _).resolve_left hnb
      have hm := (((lem_work_backwards hT.isLR hT.hcard_gt1 hj0_lt).2
        hj0_ge1 hsp_j0).1 _ hs_j0).1 (by rwa [hCr_eq hj0_lt])
      rcases hm with e | e <;>
        exact not_mem_pSet_inr_l34 T s _ (by rw [← e]; exact mem_singleton_self _)
    have he := eq_of_isBalancedWrt_of_subsets hbal (hchain0 ▸ subset_union_left)
      (hchain0 ▸ (subset_union_left.trans subset_union_right))
      (T.classDeg_pSet_singSet ha2 hab (i := 3) (by omega) s).1
      (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s).1
    have hsa : T.sp s T.a = false := (T.spCount_eq_zero_iff T.a).1 hia_sp_k.2.1 s
    cases b : T.sp s 3 <;> simp [b, hsa] at he ⊢
  have hi3_k3 : T.intr 3 = true ∧ T.k22Count 3 = 0 := by
    obtain ⟨x3, hx3⟩ := T.pSet_nonempty (m := 3) (by omega)
    have hd := (hdeg_E0_3 x3 (mem_union_right _ (hchain0 ▸ mem_union_left _ hx3))).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hx3)
    have hspc3 : T.spCount 3 = 0 := (T.spCount_eq_zero_iff 3).2 fun s ↦ by
      by_cases hsq : E.singQ = some s
      · by_cases hl0 : E.lp = 0
        · have hsp_sqc : T.sp s E.c = false := by
            simp only [StandardEndData.chainStepDeg_eq_ite] at hstep0
            simp only [hl0, lt_irrefl, ↓reduceIte, hsq] at hstep0
            cases b : T.sp s E.c <;> simp [b] at hstep0 ⊢
          have h := (E.ht1_spec s hsq).2.2.2.2.2.2.1
          rw [show E.d - 1 = 3 by omega] at h; exact h.trans hsp_sqc
        · have hP3_q1 : T.pSet 3 ∈ colorPartition T.toGraph (E.q - 1) := by
            rw [E.partition_q_pred]
            exact mem_union_left _ <| mem_union_right _ <|
              mem_image.2 ⟨3, mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩, rfl⟩
          have g := (E.mt_non_singleton_zero hmax hsq hP3_q1 (by rw [T.card_pSet (by omega)])
            (fun e ↦ by
              have := congrArg Finset.card e
              rw [T.card_pSet (by omega), card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
                T.card_pSet (by omega), T.card_singSet] at this; omega)
            (fun e ↦ by
              have := congrArg Finset.card e; rw [T.card_pSet (by omega)] at this
              have h6 : (T.c6 E.d E.c 0).card = 6 := by
                have := E.chainClass_card (m := E.lp) (by omega)
                simpa [StandardEndData.chainClass_eq_ite] using this
              omega)).1
          have h0 := (classDeg_eq_some_iff.1 g).2 (.inr s)
            (mem_union_right _ (mem_singleton_self _))
          have hs := (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 3)
            (by omega) s).2).2 (.inr s) (mem_singleton_self _)
          cases b : T.sp s 3
          · rfl
          · simp [b] at hs; omega
      · exact hsp_singAtQ_ch0 s hsq
    simp only [LRTemplate.pairDegVal_eq_sum] at hd
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 3 + 1 < T.nP by omega, ↓reduceIte,
      show 3 ≠ T.a by omega, show 3 ≠ T.b by omega, or_self, hspc3] at hd
    exact ⟨by cases b : T.intr 3 <;> simp [b] at hd ⊢; omega, by omega⟩
  have hB0_cl : ∀ x ∈ E.chainClass 0, degInto T.toGraph (E₀ ∪ E.chainClass 1) x = 3 := fun x hx ↦ by
    have hdisj_E01 : Disjoint E₀ (E.chainClass 1) := disjoint_union_left.2
      ⟨disjoint_of_mem_colorPartition hU0_j1 (hch_j1 1 hK) (hU0_ne_ch 1 hK),
       disjoint_of_mem_colorPartition (hch_j1 0 (Nat.zero_le _)) (hch_j1 1 hK)
         (fun e ↦ by have := E.chainClass_inj (Nat.zero_le _) hK e; omega)⟩
    rw [degInto_union hdisj_E01,
      (classDeg_eq_some_iff.1 (E.chainClass_consec hmax (m := 0) hK).1).2 x hx, hstep0]
    have h2 : degInto T.toGraph E₀ x = 2 := by
      have hsub2 : ∀ y ∈ E.chainClass 0, 2 ≤ degInto T.toGraph E₀ y := fun y hy ↦ by
        rw [hchain0] at hy; simp only [LRTemplate.c4_eq_union, mem_union] at hy
        rcases hy with h3 | ha' | hb'
        · have hsub : T.pSet 2 ∪ T.pSet 3 ⊆ E₀ := union_subset
            (subset_union_right.trans subset_union_left)
            ((hchain0 ▸ subset_union_left).trans subset_union_right)
          have g2 : degInto T.toGraph (T.pSet 2 ∪ T.pSet 3) y = 2 := by
            rw [degInto_union (T.pSet_disjoint (by decide)),
              (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (i := 3) (j := 2)
                (by omega) (by omega) (Or.inr rfl))).2 y h3,
              (classDeg_eq_some_iff.1 (T.classDeg_pSet_self ha2 hab (i := 3) (by omega))).2 y h3,
              hi3_k3.1]; rfl
          exact g2 ▸ degInto_mono (G := T.toGraph) hsub y
        · have hsub : T.pSet 0 ∪ T.pSet T.b ⊆ E₀ := union_subset
            (subset_union_left.trans subset_union_left)
            ((hchain0 ▸ (subset_union_right.trans subset_union_right)).trans subset_union_right)
          have g2 : degInto T.toGraph (T.pSet 0 ∪ T.pSet T.b) y = 2 := by
            rw [degInto_union (T.pSet_disjoint (by omega)),
              (classDeg_eq_some_iff.1 (T.classDeg_pSet_P0 ha2 hab hb (Or.inl rfl))).2 y ha',
              (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (by omega) (by omega)
                (Or.inl hb1.symm))).2 y ha']
          exact g2 ▸ degInto_mono (G := T.toGraph) hsub y
        · have hsub : T.pSet 0 ∪ T.pSet T.a ⊆ E₀ := union_subset
            (subset_union_left.trans subset_union_left)
            ((hchain0 ▸ (subset_union_left.trans subset_union_right)).trans subset_union_right)
          have g2 : degInto T.toGraph (T.pSet 0 ∪ T.pSet T.a) y = 2 := by
            rw [degInto_union (T.pSet_disjoint (by omega)),
              (classDeg_eq_some_iff.1 (T.classDeg_pSet_P0 ha2 hab hb (Or.inr rfl))).2 y hb',
              (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (by omega) (by omega)
                (Or.inr hb1.symm))).2 y hb']
          exact g2 ▸ degInto_mono (G := T.toGraph) hsub y
      have hge := hsub2 x hx
      have hle := (degInto_le_degree (G := T.toGraph) (E₀ ∪ E.chainClass 1) x).trans
        (hdeg_E0_3 x (mem_union_right _ hx)).le
      rw [degInto_union hdisj_E01,
        (classDeg_eq_some_iff.1 (E.chainClass_consec hmax (m := 0) hK).1).2 x hx, hstep0] at hle
      omega
    omega
  have hB0_zero : ∀ C ∈ colorPartition T.toGraph (j₀ - 1),
      C ≠ U₀ → C ≠ E.chainClass 0 → C ≠ E.chainClass 1 →
      classDeg T.toGraph (E.chainClass 0) C = some 0 := fun C hC hnU hn0 hn1 ↦
    classDeg_eq_some_iff.2 ⟨E.chainClass_nonempty (Nat.zero_le _), fun x hx ↦
      (adj_mem_and_degInto_zero_of_degInto_eq_degree
        ((hB0_cl x hx).trans (hdeg_E0_3 x (mem_union_right _ hx)).symm)).2 C
        (disjoint_union_left.2 ⟨disjoint_union_left.2
          ⟨disjoint_of_mem_colorPartition hU0_j1 hC hnU.symm,
           disjoint_of_mem_colorPartition (hch_j1 0 (Nat.zero_le _)) hC hn0.symm⟩,
          disjoint_of_mem_colorPartition (hch_j1 1 hK) hC hn1.symm⟩)⟩
  -- Prove `T.k22Count 1 = 0` and `T.spCount 1 = 0`, which gives `hM_zero`!
  have hM_mt_zero : ∀ sq : Fin T.nS, E.singQ = some sq →
      T.k22 1 (E.c - 1) = false ∧ T.sp sq 1 = false := fun sq hsq ↦ by
    have hP1_q1 : T.pSet 1 ∈ colorPartition T.toGraph (E.q - 1) := by
      rw [E.partition_q_pred]
      exact mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨1, mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩, rfl⟩
    have g := E.mt_non_singleton_zero hmax hsq hP1_q1 (by rw [T.card_pSet (by omega)])
      (fun e ↦ by
        have := congrArg Finset.card e
        rw [T.card_pSet (by omega), card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
          T.card_pSet (by omega), T.card_singSet] at this; omega)
      (fun e ↦ by
        have := congrArg Finset.card e; rw [T.card_pSet (by omega)] at this
        have h6 : (T.c6 E.d E.c 0).card = 6 := by
          have := E.chainClass_card (m := E.lp) (by omega)
          simpa [StandardEndData.chainClass_eq_ite] using this
        omega)
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := T.pSet_nonempty (m := E.c - 1) (by omega)
      have h0 := (classDeg_eq_some_iff.1 g.1).2 x (mem_union_left _ hx)
      have hk := (classDeg_eq_some_iff.1 (T.classDeg_pSet_k22 ha2 hab (i := E.c - 1) (j := 1)
        (by omega) (by omega) (by omega) (by omega) (by omega))).2 x hx
      rw [T.k22_symm 1 (E.c - 1)]
      cases b : T.k22 (E.c - 1) 1
      · rfl
      · simp [b] at hk; omega
    · have h0 := (classDeg_eq_some_iff.1 g.1).2 (.inr sq) (mem_union_right _ (mem_singleton_self _))
      have hs := (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 1)
        (by omega) sq).2).2 (.inr sq) (mem_singleton_self _)
      cases b : T.sp sq 1
      · rfl
      · simp [b] at hs; omega
  have hkc1_0 : T.k22Count 1 = 0 := (T.k22Count_eq_zero_iff 1).2 fun j ↦ by
    by_cases hj : j < T.nP
    · by_cases h0 : j = 0
      · exact h0 ▸ (hT.k22_zero_at_zero hmax 1).2
      · by_cases h12 : j = 1 ∨ j = 2
        · exact T.k22_clean 1 j (Or.inl ⟨by omega, by omega⟩)
        · by_cases h3 : j = 3
          · exact h3 ▸ (T.k22_symm 1 3).trans ((T.k22Count_eq_zero_iff 3).1 hi3_k3.2 1)
          · by_cases ha' : j = T.a
            · exact ha' ▸ (hT.k22_zero_at_a hmax 1).2
            · by_cases hb' : j = T.b
              · exact hb' ▸ (T.k22_symm 1 T.b).trans ((T.k22Count_eq_zero_iff T.b).1 hib_k.2 1)
              · by_cases hc1 : E.t = 1 ∧ j = E.c - 1
                · obtain ⟨ht1, rfl⟩ := hc1; obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
                  exact (hM_mt_zero sq hsq).1
                · have h_in_c6 : ∃ h < E.lp, j = E.d - 1 - h ∨ j = E.c + h ∨ j = T.nP - 1 - h := by
                    by_cases h1' : j < E.d
                    · exact ⟨E.d - 1 - j, by omega, Or.inl (by omega)⟩
                    · by_cases h2' : j < T.a
                      · exact ⟨j - E.c, by have := E.ht; omega,
                          Or.inr (Or.inl (by have := E.ht; omega))⟩
                      · exact ⟨T.nP - 1 - j, by omega, Or.inr (Or.inr (by omega))⟩
                  obtain ⟨h, hh, hcase⟩ := h_in_c6
                  obtain ⟨f1, f2, f3⟩ := E.k22_c6_eq_false hmax hh (j := 1) (by omega)
                  rcases hcase with rfl | rfl | rfl
                  · exact (T.k22_symm _ _).trans f1
                  · exact (T.k22_symm _ _).trans f2
                  · exact (T.k22_symm _ _).trans f3
    · simp [LRTemplate.k22_eq_dite, hj]
  -- Prove `T.spCount 1 = 0`: unroll 1 step to `j₀ - 2` (`IsSplitPair (j₀ - 2) M (chainClass 1)`).
  have hspc1_0 : T.spCount 1 = 0 := (T.spCount_eq_zero_iff 1).2 fun s ↦ by
    by_cases hsq : E.singQ = some s
    · exact (hM_mt_zero s hsq).2
    · cases hs1 : T.sp s 1
      · rfl
      · exact (E.l34_d4_sp1_false hmax hd4 hK hj0_ge3 hj0_lt hchain0 hπ_j0 hπ_j1 hsp_j1
          hM_j1 hch_j1 hU0_ne_M hU0_ne_ch hM_ne_ch hdisj_02 hdisj_3_c4 hdisj_U0ch0 gU0_M gM_U0
          hU0_zero hB0_zero hstep0 hia_sp_k hsp_singAtQ_ch0 hM_mt_zero hkc1_0 hsq hs1).elim
  exact E.l34_d4_finish hmax hd4 hK hb1 hj0_ge3 hj0_lt hchain0 hsp_j1 hU0_j1 hM_j1 hch_j1
    hU0_ne_M hU0_ne_ch hM_ne_ch hdisj_U0M gU0_M gM_U0 hU0_zero hB0_zero hdeg_U0_3 hi0 hi2_raw
    hkc2_raw hia_sp_k hib_k hi3_k3 hkc1_0 hspc1_0

end L34B

end Papers.arxiv_2510_20802
