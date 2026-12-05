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

public import Papers.arxiv_2510_20802.MaxDegreeFourDGT11Prep

/-!
# Section 5 Case `d ∈ {ℓ + 1, ℓ + 2}`, Lemma 5.11 `deg = 4` Cases 1–2

This module refutes Subcases 1 (`sp s₀ (a + 1) = true`) and 2
(`sp s₀ (a + 1) = false, intr (a + 1) = true`) of the `deg(D₀) = 4` branch of **Lemma 5.11**
(`lem:Pa+1sing`, `main.tex:1314-1345`) under standard Lean axioms:
* `StandardEndData.lem_l12_Pa1_deg4_case12`: refutes Subcases 1 and 2 of `deg(D₀) = 4`.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DGT11Deg4

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

private lemma not_mem_pSet_inr' (T : LRTemplate) (s : Fin T.nS) (k : ℕ) :
    (.inr s : LRVertex T) ∉ T.pSet k := fun h ↦ by
  simp only [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at h
  split_ifs at h <;> simp at h

include hmax in
private theorem StandardEndData.not_Pa1_deg4_chain_end_at_ru (hd2 : E.d = T.ell + 2)
    (hb2 : T.b = T.a + 2) {r_u : ℕ} (hru1 : 1 ≤ r_u)
    (hru_lt : r_u + 1 < Fintype.card (LRVertex T)) {U D_all D_part : Finset (LRVertex T)}
    (hU_eq : U = E.chainClass 0 ∪ T.pSet 0) (hD_sub : D_part ⊆ D_all)
    (hPa1_sub : T.pSet (T.a + 1) ⊆ D_all) (hU_deg4 : ∀ x ∈ U, T.toGraph.degree x = 4)
    (hD_deg4 : ∀ x ∈ D_all, T.toGraph.degree x = 4)
    (hD_cl : ∀ x ∈ D_all, degInto T.toGraph (U ∪ D_all) x = 4)
    (hD_no_sq : ∀ sq : Fin T.nS, E.singQ = some sq → (.inr sq : LRVertex T) ∉ D_all)
    (hD_sing_no_sq : ∀ sq : Fin T.nS, E.singQ = some sq → ∀ s : Fin T.nS,
      (.inr s : LRVertex T) ∈ D_all → T.singEdge sq s = false)
    (hU_Dpart : classDeg T.toGraph U D_part = some 1)
    (hU_Dall : ∀ x ∈ U, degInto T.toGraph D_all x = 1)
    (hDpart_ru : D_part ∈ colorPartition T.toGraph r_u)
    (h0_not_D : (.inl (⟨0, by have := hT.ha2; have := hT.hab; have := hT.hb_lt; omega⟩, false) :
      LRVertex T) ∉ D_part)
    {s₀ : Fin T.nS} (hs0_D : (.inr s₀ : LRVertex T) ∈ D_part) (hs0_nq : E.singQ ≠ some s₀)
    (hU_cl_step : ∀ x ∈ U,
      degInto T.toGraph (U ∪ D_all ∪ if 0 < E.lp + E.t then E.chainClass 1 else ∅) x = 4)
    (hK_pos : 0 < E.lp + E.t) (hsp_ru : IsSplitPair T.toGraph r_u U (E.chainClass 1))
    (hsing_ru : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∉ D_all → E.singQ ≠ some s →
      T.singSet s ∈ colorPartition T.toGraph r_u) : False := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨_, _, _, _, _, hchain0, _, _, _⟩ := E.d_gt_ell_setup (by omega)
  have hU_no_s : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∉ U := fun s hm ↦ by
    simp only [hU_eq, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr', or_self] at hm
  have hch1_no_s0 : (.inr s₀ : LRVertex T) ∉ E.chainClass 1 := fun hm ↦ by
    simp only [StandardEndData.chainClass_eq_ite] at hm; split_ifs at hm with h1l
    · simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr', or_self] at hm
    · cases hsq : E.singQ with
      | none => simp [hsq] at hm
      | some sq =>
        simp only [hsq, mem_union] at hm
        rcases hm with hp | hs
        · exact not_mem_pSet_inr' T s₀ _ hp
        · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
  have hU1_ne_univ : U ∪ E.chainClass 1 ≠ univ := fun e ↦ by
    rcases mem_union.1 (e ▸ mem_univ (.inr s₀ : LRVertex T)) with h | h
    · exact hU_no_s s₀ h
    · exact hch1_no_s0 h
  have hru2 : 2 ≤ r_u := by
    rcases isSplitPair_dichotomy hT.isLR hru1 (by omega) hsp_ru with ⟨_, hu, _⟩ | ⟨h2, _, _⟩
    · exact absurd hu hU1_ne_univ
    · exact h2
  have hr_lt : (r_u - 1) + 1 < Fintype.card (LRVertex T) := by omega
  obtain ⟨_, _, _, _, hπ_r⟩ := splitClass_eq_union_of_isSplitPair hT.isLR hr_lt
    (by rw [show (r_u - 1) + 1 = r_u by omega]; exact hsp_ru)
  rw [Nat.add_sub_cancel, show (r_u - 1) + 1 = r_u by omega] at hπ_r
  refine E.not_Pa1_deg4_chain_end hmax hd2 hb2 (r := r_u - 1) (by omega) hr_lt hU_eq hD_sub
    hPa1_sub hU_deg4 hD_deg4 hD_cl hD_no_sq hD_sing_no_sq hU_Dpart hU_Dall ?_ ?_ hU_cl_step
    (fun _ ↦ by rw [show (r_u - 1) + 1 = r_u by omega]; exact hsp_ru) ?_
  · rw [hπ_r]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hch1_no_s0 (e ▸ hs0_D),
      mem_erase.2 ⟨fun e ↦ hU_no_s s₀ (e ▸ hs0_D), hDpart_ru⟩⟩)
  · intro Y e
    exact h0_not_D (by
      rw [e, hU_eq]; exact mem_union_left _ (mem_union_right _
        (by simp [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair, show 0 < T.nP by omega])))
  · intro s hnotD hnq; rw [hπ_r]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
      have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three (m := 1) hK_pos
      rw [T.card_singSet] at hc; omega,
      mem_erase.2 ⟨fun e ↦ hU_no_s s (by rw [← e]; exact mem_singleton_self _),
        hsing_ru s hnotD hnq⟩⟩)

include hmax in
private theorem StandardEndData.l12_Pa1_deg4_case2_finish (hd2 : E.d = T.ell + 2)
    (hb2 : T.b = T.a + 2) {s₀ s₁ s₂ : Fin T.nS} (hs0_nq : E.singQ ≠ some s₀)
    (hs1_nq : E.singQ ≠ some s₁) (hs2_nq : E.singQ ≠ some s₂)
    (hs1_ne0 : s₁ ≠ s₀) (hs2_ne0 : s₂ ≠ s₀) (hs12 : s₁ ≠ s₂)
    (hkc_a1 : T.k22Count (T.a + 1) = 0) (hsp_s0_p : T.sp s₀ (E.d - 1 - T.ell) = true)
    (hsp_s0_a : T.sp s₀ T.a = false) (hsp_s0_b : T.sp s₀ T.b = false)
    (hsp_other_ch0 : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.sp s (E.d - 1 - T.ell) = false ∧ T.sp s T.a = false ∧ T.sp s T.b = false)
    (ht1_props : E.t = 1 → ∀ sq, E.singQ = some sq →
      T.sp sq (T.a + 1) = false ∧ T.sp s₀ (E.c - 1) = false ∧ T.singEdge sq s₀ = false)
    (gD0_ch0 : classDeg T.toGraph (T.pSet (T.a + 1) ∪ T.singSet s₀) (E.chainClass 0) = some 2)
    (hi_a1 : T.intr (T.a + 1) = true) (hsp_s1 : T.sp s₁ (T.a + 1) = true)
    (hsp_s2_0 : T.sp s₂ 0 = true) (hse_s0s1 : T.singEdge s₀ s₁ = true)
    (hse_s0s2 : T.singEdge s₀ s₂ = true) (hse_s2s1 : T.singEdge s₂ s₁ = true)
    (hs1_deg4 : T.toGraph.degree (.inr s₁) = 4) (hs2_deg4 : T.toGraph.degree (.inr s₂) = 4)
    (hs1_se_only : ∀ s : Fin T.nS, T.singEdge s₁ s = true → s = s₀ ∨ s = s₂)
    (hs2_se_only : ∀ s : Fin T.nS, T.singEdge s₂ s = true → s = s₀ ∨ s = s₁)
    (hdeg_D0_4 : ∀ x ∈ T.pSet (T.a + 1) ∪ T.singSet s₀, T.toGraph.degree x = 4)
    (hj0_ge3 : 3 ≤ E.q - T.ell - 1)
    (hπ_j2 : colorPartition T.toGraph (E.q - T.ell - 1 - 2) =
      insert ((T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet s₂)
        (((colorPartition T.toGraph (E.q - T.ell - 1 - 1)).erase
          (T.pSet (T.a + 1) ∪ T.singSet s₀)).erase (T.singSet s₂)))
    (hch_j2 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 2))
    (hsing_j1 : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.singSet s ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 1))
    (hdisj_D0_s2 : Disjoint (T.pSet (T.a + 1) ∪ T.singSet s₀) (T.singSet s₂))
    (hsp_j2 : IsSplitPair T.toGraph (E.q - T.ell - 1 - 2) (E.chainClass 0) (T.pSet 0)) :
    False := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, hj0_lt, hchain0, _, _, _⟩ := E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let j₀ := E.q - T.ell - 1
  let D₀ := T.pSet (T.a + 1) ∪ T.singSet s₀
  let D_part := D₀ ∪ T.singSet s₂
  let U := E.chainClass 0 ∪ T.pSet 0
  let D_all := D_part ∪ T.singSet s₁
  have hU_ne_univ : U ≠ univ := fun e ↦ by
    have hm : (.inr s₀ : LRVertex T) ∈ U := e ▸ mem_univ _
    simp only [U, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr', or_self] at hm
  have hj0_ge4 : 4 ≤ j₀ := by
    rcases isSplitPair_dichotomy hT.isLR (by omega) (by omega) hsp_j2 with
      ⟨_, hu, _⟩ | ⟨h2, _, _⟩
    · exact absurd hu hU_ne_univ
    · omega
  have hj3_lt : (j₀ - 3) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, _, _, hπ_j3⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj3_lt (by rw [show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega]; exact hsp_j2)
  rw [Nat.add_sub_cancel, show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega] at hπ_j3
  have hch1_j3 : 0 < E.lp + E.t → E.chainClass 1 ∈ colorPartition T.toGraph (j₀ - 3) :=
    fun hK ↦ by
    rw [hπ_j3]
    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hch_j2 1 hK⟩⟩)
    · have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three (m := 1) hK
      rw [T.card_pSet (by omega)] at hc; omega
    · have := E.chainClass_inj hK (Nat.zero_le _) e; omega
  have hDpart_j3 : D_part ∈ colorPartition T.toGraph (j₀ - 3) := by
    rw [hπ_j3]
    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr' T s₀ 0
      (by rw [← e]; exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))),
      mem_erase.2 ⟨fun e ↦ ?_, by rw [hπ_j2]; exact mem_insert_self _ _⟩⟩)
    have hm : (.inr s₀ : LRVertex T) ∈ E.chainClass 0 := by
      rw [← e]; exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
    simp only [hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr', or_self] at hm
  have hp1 : E.d - 1 - T.ell = 1 := by omega
  obtain ⟨hK_pos, hU_deg4, gU_Dpart, hU_Dall, hU_cl_step, hsp_j3⟩ :=
    E.l12_Pa1_U_chain_prep hmax hd2 hb2 hs2_nq hkc_a1 (hp1 ▸ hsp_s0_p) hsp_s0_a hsp_s0_b
      (fun s h1 h2 ↦ by simpa [hp1] using hsp_other_ch0 s h1 h2) hsp_s2_0
      (D_part := D_part) (D_all := D_all) (r_u := j₀ - 3) (by dsimp [j₀]; omega) hj3_lt
      subset_union_left Subset.rfl
      (fun s hs ↦ by
        simp only [D_all, D_part, D₀, mem_union, not_mem_pSet_inr', false_or] at hs
        rcases hs with (h1 | h2) | h3
        · exact (Sum.inr.inj (mem_singleton.1 h1)) ▸ hs0_nq
        · exact (Sum.inr.inj (mem_singleton.1 h2)) ▸ hs2_nq
        · exact (Sum.inr.inj (mem_singleton.1 h3)) ▸ hs1_nq)
      (fun s hs hne0 ↦ by
        simp only [D_all, D_part, D₀, mem_union, not_mem_pSet_inr', false_or] at hs
        rcases hs with (h1 | h2) | h3
        · exact absurd (Sum.inr.inj (mem_singleton.1 h1)) hne0
        · exact (Sum.inr.inj (mem_singleton.1 h2)) ▸ (hp1 ▸ hsp_other_ch0 s₂ hs2_ne0 hs2_nq)
        · exact (Sum.inr.inj (mem_singleton.1 h3)) ▸ (hp1 ▸ hsp_other_ch0 s₁ hs1_ne0 hs1_nq))
      (fun v hv i hi hvi ↦ by
        simp only [D_all, D_part, D₀, mem_union] at hv
        rcases hv with ((hp | hs) | hs) | hs
        · by_contra hne; exact Finset.disjoint_left.1 (T.pSet_disjoint hne) hvi hp
        · exact absurd (mem_singleton.1 hs ▸ hvi) (not_mem_pSet_inr' T s₀ i)
        · exact absurd (mem_singleton.1 hs ▸ hvi) (not_mem_pSet_inr' T s₂ i)
        · exact absurd (mem_singleton.1 hs ▸ hvi) (not_mem_pSet_inr' T s₁ i))
      (by rw [show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega]; exact hsp_j2) hch1_j3
  have hDall_deg4 : ∀ x ∈ D_all, T.toGraph.degree x = 4 := fun x hx ↦ by
    simp only [D_all, D_part, mem_union] at hx
    rcases hx with (h0 | h2) | h1
    · exact hdeg_D0_4 x h0
    · rw [mem_singleton.1 h2]; exact hs2_deg4
    · rw [mem_singleton.1 h1]; exact hs1_deg4
  have hDall_cl : ∀ x ∈ D_all, degInto T.toGraph (U ∪ D_all) x = 4 := fun x hx ↦ by
    have hdisj_UD : Disjoint U D_all := by
      refine Finset.disjoint_left.2 fun v hvU hvD ↦ ?_
      rcases v with ⟨j, β⟩ | s
      · have hj : j.1 = T.a + 1 := by
          simp only [D_all, D_part, D₀, mem_union] at hvD
          rcases hvD with ((hp | hs) | hs) | hs
          · by_contra hne; exact Finset.disjoint_left.1 (T.pSet_disjoint hne)
              (by cases β <;> simp [LRTemplate.pSet_eq_dite, j.2, LRTemplate.pairSet_eq_pair]) hp
          all_goals simp [LRTemplate.singSet_eq_singleton] at hs
        have hv1 : (.inl (j, β) : LRVertex T) ∈ T.pSet (T.a + 1) :=
          hj ▸ (by cases β <;> simp [LRTemplate.pSet_eq_dite, j.2, LRTemplate.pairSet_eq_pair])
        simp only [U, hchain0, hp1, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero,
          mem_union] at hvU
        rcases hvU with (h | (h | h)) | h <;>
          exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega)) hv1 h
      · simp only [U, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr', or_self] at hvU
    have hdisj_Dpart_s1 : Disjoint D_part (T.singSet s₁) :=
      disjoint_singleton_right.2 fun hm ↦ by
        simp only [D_part, D₀, mem_union, not_mem_pSet_inr', false_or] at hm
        rcases hm with h1 | h2
        · exact hs1_ne0 (Sum.inr.inj (mem_singleton.1 h1))
        · exact hs12 (Sum.inr.inj (mem_singleton.1 h2))
    have h4_le : 4 ≤ degInto T.toGraph (U ∪ D_all) x := by
      rw [degInto_union hdisj_UD, degInto_union hdisj_Dpart_s1, degInto_union hdisj_D0_s2,
        degInto_union (T.pSet_disjoint_singSet _ _)]
      simp only [D_all, D_part, D₀, mem_union] at hx
      rcases hx with ((hp | hs0') | hs2') | hs1'
      · have g1 : 2 ≤ degInto T.toGraph U x :=
          ((classDeg_eq_some_iff.1 gD0_ch0).2 x (mem_union_left _ hp)).ge.trans
            (degInto_mono (G := T.toGraph) subset_union_left x)
        have g2 := (classDeg_eq_some_iff.1 (T.classDeg_pSet_self ha2 hab (i :=
          T.a + 1) (by omega))).2 x hp
        have g3 := (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
          T.a + 1) (by omega) s₁).1).2 x hp
        rw [hi_a1] at g2; rw [hsp_s1] at g3; simp only [Bool.toNat_true] at g2 g3; omega
      · rw [mem_singleton.1 hs0']
        have g1 : 2 ≤ degInto T.toGraph U (.inr s₀) :=
          ((classDeg_eq_some_iff.1 gD0_ch0).2 (.inr s₀)
            (mem_union_right _ (mem_singleton_self _))).ge.trans
            (degInto_mono (G := T.toGraph) subset_union_left (.inr s₀))
        have g2 := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₀ s₂)).2
          (.inr s₀) (mem_singleton_self _)
        have g3 := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₀ s₁)).2
          (.inr s₀) (mem_singleton_self _)
        rw [hse_s0s2] at g2; rw [hse_s0s1] at g3; simp only [Bool.toNat_true] at g2 g3; omega
      · rw [mem_singleton.1 hs2']
        have g1 : 2 ≤ degInto T.toGraph U (.inr s₂) := by
          have g0 := (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
            0) (by omega) s₂).2).2 (.inr s₂) (mem_singleton_self _)
          rw [hsp_s2_0] at g0
          exact (by simpa only [Bool.toNat_true, Nat.mul_one] using g0.ge :
            2 ≤ degInto T.toGraph (T.pSet 0) (.inr s₂)).trans
            (degInto_mono (G := T.toGraph) subset_union_right (.inr s₂))
        have g2 := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₂ s₀)).2
          (.inr s₂) (mem_singleton_self _)
        have g3 := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₂ s₁)).2
          (.inr s₂) (mem_singleton_self _)
        rw [(T.singEdge_symm s₂ s₀).trans hse_s0s2] at g2; rw [hse_s2s1] at g3
        simp only [Bool.toNat_true] at g2 g3; omega
      · rw [mem_singleton.1 hs1']
        have g1 := (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
          T.a + 1) (by omega) s₁).2).2 (.inr s₁) (mem_singleton_self _)
        have g2 := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₁ s₀)).2
          (.inr s₁) (mem_singleton_self _)
        have g3 := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₁ s₂)).2
          (.inr s₁) (mem_singleton_self _)
        rw [hsp_s1] at g1; rw [(T.singEdge_symm s₁ s₀).trans hse_s0s1] at g2
        rw [(T.singEdge_symm s₁ s₂).trans hse_s2s1] at g3
        simp only [Bool.toNat_true] at g1 g2 g3; omega
    have hle := (degInto_le_degree (G := T.toGraph) (U ∪ D_all) x).trans (hDall_deg4 x hx).le
    omega
  exact E.not_Pa1_deg4_chain_end_at_ru hmax hd2 hb2 (r_u := j₀ - 3) (by dsimp [j₀]; omega) hj3_lt
    (U := U) (D_all := D_all) (D_part := D_part) rfl subset_union_left
    (subset_union_left.trans (subset_union_left.trans subset_union_left))
    hU_deg4 hDall_deg4 hDall_cl
    (fun sq hsq hm ↦ by
      simp only [D_all, D_part, D₀, mem_union, not_mem_pSet_inr', false_or] at hm
      rcases hm with (h1 | h2) | h3
      · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 h1)) ▸ hsq)
      · exact hs2_nq ((Sum.inr.inj (mem_singleton.1 h2)) ▸ hsq)
      · exact hs1_nq ((Sum.inr.inj (mem_singleton.1 h3)) ▸ hsq))
    (fun sq hsq s hs ↦ by
      simp only [D_all, D_part, D₀, mem_union, not_mem_pSet_inr', false_or] at hs
      rcases hs with (h1 | h2) | h3
      · rw [Sum.inr.inj (mem_singleton.1 h1)]; exact (ht1_props (E.ht1_spec sq hsq).1 sq hsq).2.2
      · rw [Sum.inr.inj (mem_singleton.1 h2)]
        cases b : T.singEdge sq s₂
        · rfl
        · rcases hs2_se_only sq ((T.singEdge_symm s₂ sq).trans b) with rfl | rfl
          · exact absurd hsq hs0_nq
          · exact absurd hsq hs1_nq
      · rw [Sum.inr.inj (mem_singleton.1 h3)]
        cases b : T.singEdge sq s₁
        · rfl
        · rcases hs1_se_only sq ((T.singEdge_symm s₁ sq).trans b) with rfl | rfl
          · exact absurd hsq hs0_nq
          · exact absurd hsq hs2_nq)
    gU_Dpart hU_Dall hDpart_j3
    (fun hm ↦ by
      simp only [D_part, D₀, mem_union] at hm
      rcases hm with (hp | hs) | hs
      · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 0 ≠ T.a + 1))
          (by simp [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair, show 0 < T.nP by omega]) hp
      all_goals simp [LRTemplate.singSet_eq_singleton] at hs)
    (mem_union_left _ (mem_union_right _ (mem_singleton_self _))) hs0_nq
    hU_cl_step hK_pos hsp_j3
    (fun s hnotD hnq ↦ by
      have hs_ne0 : s ≠ s₀ := fun e ↦ by
        subst e; exact hnotD (mem_union_left _ (mem_union_left _
          (mem_union_right _ (mem_singleton_self _))))
      have hs_ne2 : s ≠ s₂ := fun e ↦ by
        subst e; exact hnotD (mem_union_left _ (mem_union_right _ (mem_singleton_self _)))
      have hs_j2 : T.singSet s ∈ colorPartition T.toGraph (j₀ - 2) := by
        rw [hπ_j2]
        exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hs_ne2 (T.singSet_inj e),
          mem_erase.2 ⟨fun e ↦ hs_ne0 (Sum.inr.inj (mem_singleton.1
            (show (.inr s₀ : LRVertex T) ∈ T.singSet s by
              rw [e]; exact mem_union_right _ (mem_singleton_self _)))).symm,
            hsing_j1 s hs_ne0 hnq⟩⟩)
      rw [hπ_j3]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr' T s 0
        (by rw [← e]; exact mem_singleton_self _), mem_erase.2 ⟨fun e ↦ by
          have hc := congrArg Finset.card e
          have hge := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
          rw [T.card_singSet] at hc; omega, hs_j2⟩⟩))

include hmax in
private theorem StandardEndData.l12_Pa1_deg4_case2 (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2)
    (hb2 : T.b = T.a + 2) {s₀ : Fin T.nS} (hs0_nq : E.singQ ≠ some s₀)
    (hkc_a1 : T.k22Count (T.a + 1) = 0) (hsp_s0_p : T.sp s₀ (E.d - 1 - T.ell) = true)
    (hsp_s0_a : T.sp s₀ T.a = false) (hsp_s0_b : T.sp s₀ T.b = false)
    (hsp_other_ch0 : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.sp s (E.d - 1 - T.ell) = false ∧ T.sp s T.a = false ∧ T.sp s T.b = false)
    (hsp_s0_0 : E.d = T.ell + 2 → T.sp s₀ 0 = false)
    (ht1_props : E.t = 1 → ∀ sq, E.singQ = some sq →
      T.sp sq (T.a + 1) = false ∧ T.sp s₀ (E.c - 1) = false ∧ T.singEdge sq s₀ = false)
    (gD0_ch0 : classDeg T.toGraph (T.pSet (T.a + 1) ∪ T.singSet s₀) (E.chainClass 0) = some 2)
    (hj0_ge2 : 2 ≤ E.q - T.ell - 1)
    (hj1_lt : (E.q - T.ell - 1 - 1) + 1 < Fintype.card (LRVertex T))
    (hCr_j1' : splitClass hT.isLR (E.q - T.ell - 1 - 1) hj1_lt = T.pSet (T.a + 1) ∪ T.singSet s₀)
    (hπ_j1 : colorPartition T.toGraph (E.q - T.ell - 1 - 1) =
      insert (T.pSet (T.a + 1) ∪ T.singSet s₀)
        (((colorPartition T.toGraph (E.q - T.ell - 1)).erase
          (T.pSet (T.a + 1))).erase (T.singSet s₀)))
    (hD0_mem_j1 : T.pSet (T.a + 1) ∪ T.singSet s₀ ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 1))
    (hch_mem_j1 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 1))
    (hsing_j1 : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.singSet s ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 1))
    (hdeg_D0_4 : ∀ x ∈ T.pSet (T.a + 1) ∪ T.singSet s₀, T.toGraph.degree x = 4)
    (hPa1_deg_eq : (T.intr (T.a + 1)).toNat + T.spCount (T.a + 1) = 2)
    (hsp_a1_nq : ∀ s : Fin T.nS, T.sp s (T.a + 1) = true → E.singQ ≠ some s)
    (hsp0a1 : T.sp s₀ (T.a + 1) = false) (hi_a1 : T.intr (T.a + 1) = true) : False := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, _, hchain0, _, _, _⟩ := E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let j₀ := E.q - T.ell - 1
  let p := E.d - 1 - T.ell
  let D₀ := T.pSet (T.a + 1) ∪ T.singSet s₀
  have hspc_a1_1 : T.spCount (T.a + 1) = 1 := by
    simp only [hi_a1, Bool.toNat_true] at hPa1_deg_eq; omega
  obtain ⟨s₁, hs₁_f⟩ := card_pos.1 (by simp only [LRTemplate.spCount_eq_card] at hspc_a1_1; omega :
    0 < (univ.filter (fun s : Fin T.nS ↦ T.sp s (T.a + 1))).card)
  have hsp_s1 : T.sp s₁ (T.a + 1) = true := (mem_filter.1 hs₁_f).2
  have hs1_ne0 : s₁ ≠ s₀ := fun e ↦ by rw [e, hsp0a1] at hsp_s1; cases hsp_s1
  have hs1_nq : E.singQ ≠ some s₁ := hsp_a1_nq s₁ hsp_s1
  have hs1_uniq : ∀ s : Fin T.nS, T.sp s (T.a + 1) = true → s = s₁ := fun s hs ↦
    T.eq_of_spCount_eq_one hspc_a1_1 hs hsp_s1
  have hspc_s0_1 : T.singPairCount s₀ = 1 := by
    have f : (range T.nP).filter (fun i ↦ T.sp s₀ i) = {p} := by
      ext i; simp only [mem_filter, mem_range, mem_singleton]
      refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_s0_p⟩⟩
      by_contra hnp
      by_cases h0 : i = 0
      · subst h0; have hd2 : E.d = T.ell + 2 := by dsimp [p] at hnp; omega
        rw [hsp_s0_0 hd2] at hs; cases hs
      · by_cases ha' : i = T.a
        · rw [ha', hsp_s0_a] at hs; cases hs
        · by_cases ha1 : i = T.a + 1
          · rw [ha1, hsp0a1] at hs; cases hs
          · by_cases hb' : i = T.b
            · rw [hb', hsp_s0_b] at hs; cases hs
            · by_cases hc1 : E.t = 1 ∧ i = E.c - 1
              · obtain ⟨ht1, rfl⟩ := hc1; obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
                rw [(ht1_props ht1 sq hsq).2.1] at hs; cases hs
              · have hlp_pos : 0 < E.lp := by have := E.ht; dsimp only [p] at hnp; omega
                have hi_c6 : ∃ h < E.lp,
                    i = E.d - 1 - h ∨ i = E.c + h ∨ i = T.nP - 1 - h := by
                  by_cases h1 : i < E.d
                  · exact ⟨E.d - 1 - i, by omega, Or.inl (by omega)⟩
                  · by_cases h2 : i < T.a
                    · exact ⟨i - E.c, by have := E.ht; omega,
                        Or.inr (Or.inl (by have := E.ht; omega))⟩
                    · exact ⟨T.nP - 1 - i, by omega, Or.inr (Or.inr (by omega))⟩
                obtain ⟨h, hh_lt, hcase'⟩ := hi_c6
                obtain ⟨r1, r2, r3⟩ := E.sp_c6_eq_false hmax hh_lt s₀ hs0_nq
                rcases hcase' with rfl | rfl | rfl
                · rw [r1] at hs; cases hs
                · rw [r2] at hs; cases hs
                · rw [r3] at hs; cases hs
    simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
  have hss_s0_2 : T.singSingCount s₀ = 2 := by
    have h1 := T.degree_sing_eq ha2 hab s₀
    have h2 := hdeg_D0_4 (.inr s₀) (mem_union_right _ (mem_singleton_self _)); omega
  obtain ⟨t₁, t₂, ht₁, ht₂, ht12⟩ := one_lt_card_iff.1 (by
    simp only [LRTemplate.singSingCount_eq_card] at hss_s0_2; omega :
    1 < (univ.filter (fun s : Fin T.nS ↦ T.singEdge s₀ s)).card)
  have hse_t1 : T.singEdge s₀ t₁ = true := (mem_filter.1 ht₁).2
  have hse_t2 : T.singEdge s₀ t₂ = true := (mem_filter.1 ht₂).2
  have ht_ne : ∀ t, T.singEdge s₀ t = true → t ≠ s₀ ∧ E.singQ ≠ some t := fun t hse ↦
    ⟨fun e ↦ (by rw [e, T.singEdge_irrefl] at hse; cases hse),
     fun e ↦ by
       have ht1 := (E.ht1_spec t e).1
       rw [T.singEdge_symm s₀ t, (ht1_props ht1 t e).2.2] at hse; cases hse⟩
  have hu_D0_self : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 1) hj1_lt) D₀ := by
    rw [hCr_j1']
    have g1 : classDeg T.toGraph (T.pSet (T.a + 1)) D₀ = some 1 := by
      have g := classDeg_union_right (T.pSet_disjoint_singSet (T.a + 1) s₀)
        (T.classDeg_pSet_self ha2 hab (i := T.a + 1) (by omega))
        (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s₀).1
      simpa [hi_a1, hsp0a1] using g
    have g2 : classDeg T.toGraph (T.singSet s₀) D₀ = some 0 := by
      have g := classDeg_union_right (T.pSet_disjoint_singSet (T.a + 1) s₀)
        (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s₀).2
        (T.classDeg_singSet_singSet ha2 hab s₀ s₀)
      simpa [hsp0a1, T.singEdge_irrefl] using g
    exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right g1 g2 (by decide)
  have hD0_unb_t : ∀ t : Fin T.nS, t ≠ s₁ → T.singEdge s₀ t = true →
      IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 1) hj1_lt) (T.singSet t) :=
    fun t hne1 hse ↦ by
      have hsp_f : T.sp t (T.a + 1) = false := by
        cases b : T.sp t (T.a + 1)
        · rfl
        · exact absurd (hs1_uniq t b) hne1
      rw [hCr_j1']
      have g1 : classDeg T.toGraph (T.pSet (T.a + 1)) (T.singSet t) = some 0 := by
        simpa [hsp_f] using (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) t).1
      have g2 : classDeg T.toGraph (T.singSet s₀) (T.singSet t) = some 1 := by
        simpa [hse] using T.classDeg_singSet_singSet ha2 hab s₀ t
      exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right g1 g2 (by decide)
  -- Necessarily `s₁ = t₁ ∨ s₁ = t₂` (else `D₀, {t₁}, {t₂}` are 3 unbalanced classes!):
  obtain ⟨s₂, hs12, hse_s0s1, hse_s0s2, hs2_ne0, hs2_nq, hT_s0⟩ :
      ∃ s₂ : Fin T.nS, s₁ ≠ s₂ ∧ T.singEdge s₀ s₁ = true ∧ T.singEdge s₀ s₂ = true ∧
        s₂ ≠ s₀ ∧ E.singQ ≠ some s₂ ∧
        (univ.filter (fun s : Fin T.nS ↦ T.singEdge s₀ s)) = {s₁, s₂} := by
    have hT_eq : univ.filter (fun s : Fin T.nS ↦ T.singEdge s₀ s) = {t₁, t₂} :=
      (eq_of_subset_of_card_le (by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl; exacts [ht₁, ht₂])
        (by rw [card_pair ht12]; exact hss_s0_2.le)).symm
    by_cases h1 : s₁ = t₁
    · exact ⟨t₂, h1 ▸ ht12, h1 ▸ hse_t1, hse_t2, (ht_ne t₂ hse_t2).1, (ht_ne t₂ hse_t2).2,
        h1 ▸ hT_eq⟩
    · by_cases h2 : s₁ = t₂
      · exact ⟨t₁, h2 ▸ ht12.symm, h2 ▸ hse_t2, hse_t1, (ht_ne t₁ hse_t1).1, (ht_ne t₁ hse_t1).2,
          by rw [hT_eq, pair_comm, ← h2]⟩
      · exfalso
        exact not_three_unbalanced hT.isLR (by omega) hj1_lt
          hD0_mem_j1 (hsing_j1 t₁ (ht_ne t₁ hse_t1).1 (ht_ne t₁ hse_t1).2)
          (hsing_j1 t₂ (ht_ne t₂ hse_t2).1 (ht_ne t₂ hse_t2).2)
          (fun e ↦ (ht_ne t₁ hse_t1).1 (Sum.inr.inj (mem_singleton.1
            (show (.inr s₀ : LRVertex T) ∈ T.singSet t₁ by
              rw [← e]; exact mem_union_right _ (mem_singleton_self _)))).symm)
          (fun e ↦ (ht_ne t₂ hse_t2).1 (Sum.inr.inj (mem_singleton.1
            (show (.inr s₀ : LRVertex T) ∈ T.singSet t₂ by
              rw [← e]; exact mem_union_right _ (mem_singleton_self _)))).symm)
          (fun e ↦ ht12 (T.singSet_inj e))
          hu_D0_self (hD0_unb_t t₁ (Ne.symm h1) hse_t1) (hD0_unb_t t₂ (Ne.symm h2) hse_t2)
  have hsp_s2_a1 : T.sp s₂ (T.a + 1) = false := by
    cases b : T.sp s₂ (T.a + 1)
    · rfl
    · exact absurd (hs1_uniq s₂ b) hs12.symm
  have hsp_j1 : IsSplitPair T.toGraph (j₀ - 1) D₀ (T.singSet s₂) :=
    (isSplitPair_of_two_unbalanced hT.isLR (by omega) hj1_lt
      hD0_mem_j1 (hsing_j1 s₂ hs2_ne0 hs2_nq)
      (fun e ↦ hs2_ne0 (Sum.inr.inj (mem_singleton.1
        (show (.inr s₀ : LRVertex T) ∈ T.singSet s₂ by
          rw [← e]; exact mem_union_right _ (mem_singleton_self _)))).symm)
      hu_D0_self (hD0_unb_t s₂ hs12.symm hse_s0s2)).1
  let D_part := D₀ ∪ T.singSet s₂
  have hDpart_ne_univ : D_part ≠ univ := fun e ↦ by
    have hm : (.inr s₁ : LRVertex T) ∈ D_part := e ▸ mem_univ _
    simp only [D_part, D₀, mem_union, not_mem_pSet_inr', false_or] at hm
    rcases hm with h1 | h2
    · exact hs1_ne0 (Sum.inr.inj (mem_singleton.1 h1))
    · exact hs12 (Sum.inr.inj (mem_singleton.1 h2))
  obtain ⟨hj0_ge3, _, hsame_Dpart⟩ : 3 ≤ j₀ ∧ D_part ≠ univ ∧
      ∀ x ∈ D_part, ∀ y ∈ D_part, T.toGraph.degree x = T.toGraph.degree y := by
    rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega) (by dsimp [j₀]; omega) hsp_j1 with
      ⟨_, hu, _⟩ | ⟨h2, hne, hsame⟩
    · exact absurd hu hDpart_ne_univ
    · exact ⟨by omega, hne, hsame⟩
  have hj2_lt : (j₀ - 2) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, _, hCr_j2, hπ_j2⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj2_lt (by rw [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega]; exact hsp_j1)
  rw [Nat.add_sub_cancel, show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] at hπ_j2
  have hCr_j2' : splitClass hT.isLR (j₀ - 2) hj2_lt = D_part := by
    simpa only [Nat.add_sub_cancel] using hCr_j2
  have hch_j2 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph (j₀ - 2) :=
    fun k hk ↦ by
      rw [hπ_j2]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_,
        hch_mem_j1 k hk⟩⟩)
      · have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three (m := k) hk
        rw [T.card_singSet] at hc; omega
      · have hm : (.inr s₀ : LRVertex T) ∈ E.chainClass k := by
          rw [e]; exact mem_union_right _ (mem_singleton_self _)
        simp only [StandardEndData.chainClass_eq_ite] at hm; split_ifs at hm with hkl
        · simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr', or_self] at hm
        · cases hsq : E.singQ with
          | none => simp [hsq] at hm
          | some sq =>
            simp only [hsq, mem_union] at hm
            rcases hm with hp | hs
            · exact not_mem_pSet_inr' T s₀ _ hp
            · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
  have hdisj_D0_s2 : Disjoint D₀ (T.singSet s₂) :=
    disjoint_singleton_right.2 fun hm ↦ by
      rcases mem_union.1 hm with hp | hs
      · exact not_mem_pSet_inr' T s₂ _ hp
      · exact hs2_ne0 (Sum.inr.inj (mem_singleton.1 hs))
  obtain ⟨hd2, hsp_s2_0, hsp_j2⟩ := E.l12_Pa1_partner_P0 hmax hd12 hb2 hs2_nq
    ht1_props (hsp_other_ch0 s₂ hs2_ne0 hs2_nq) gD0_ch0 (r :=
      j₀ - 2) (by dsimp [j₀]; omega) hj2_lt
    (by rw [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega]; exact hsp_j1)
    (hch_j2 0 (Nat.zero_le _))
    (fun C hC ↦ by
      rw [hπ_j2] at hC; rcases mem_insert.1 hC with rfl | hCe2
      · exact Or.inl rfl
      · have hC1 := (mem_erase.1 (mem_erase.1 hCe2).2).2
        rw [hπ_j1] at hC1; rcases mem_insert.1 hC1 with rfl | hCe1
        · exact absurd rfl (mem_erase.1 (mem_erase.1 hCe2).2).1
        · exact Or.inr (Or.inl (mem_erase.1 (mem_erase.1 hCe1).2).2))
    (by
      rw [degInto_union hdisj_D0_s2, degInto_union hdisj_D0_s2,
        degInto_union (T.pSet_disjoint_singSet _ _), degInto_union (T.pSet_disjoint_singSet _ _),
        (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s₂).2).2
          (.inr s₂) (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₂ s₀)).2 _
          (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₂ s₂)).2 _
          (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s₀).2).2
          (.inr s₀) (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₀ s₀)).2 _
          (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₀ s₂)).2 _
          (mem_singleton_self _),
        hsp_s2_a1, hsp0a1, T.singEdge_irrefl, T.singEdge_irrefl,
        (T.singEdge_symm s₂ s₀).trans hse_s0s2, hse_s0s2]; decide)
  -- Balance of `D_part` wrt `{s₁} ∈ colorPartition (j₀ - 2)` forces `singEdge s₂ s₁ = true`!
  have hs1_j2 : T.singSet s₁ ∈ colorPartition T.toGraph (j₀ - 2) := by
    rw [hπ_j2]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hs12 (T.singSet_inj e),
      mem_erase.2 ⟨fun e ↦ hs1_ne0 (Sum.inr.inj (mem_singleton.1
        (show (.inr s₀ : LRVertex T) ∈ T.singSet s₁ by
          rw [e]; exact mem_union_right _ (mem_singleton_self _)))).symm,
        hsing_j1 s₁ hs1_ne0 hs1_nq⟩⟩)
  have hse_s2s1 : T.singEdge s₂ s₁ = true := by
    have hbal : IsBalancedWrt T.toGraph D_part (T.singSet s₁) := by
      by_contra hnb
      have hu := (isBalancedWrt_or_isUnbalancedWrt
        ⟨(.inr s₂ : LRVertex T), mem_union_right _ (mem_singleton_self _)⟩ _).resolve_left hnb
      have hiff := ((lem_work_backwards hT.isLR hT.hcard_gt1 hj2_lt).2
        (by dsimp [j₀]; omega) hsp_j2).1 _ hs1_j2
      rw [hCr_j2'] at hiff
      rcases hiff.1 hu with e | e
      · have hc := congrArg Finset.card e
        have hge := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
        rw [T.card_singSet] at hc; omega
      · exact not_mem_pSet_inr' T s₁ 0 (by rw [← e]; exact mem_singleton_self _)
    have he := eq_of_isBalancedWrt_of_subsets hbal subset_union_left subset_union_right
      (classDeg_union_left
        (by simpa [hsp_s1] using (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s₁).1)
        (by simpa [hse_s0s1] using T.classDeg_singSet_singSet ha2 hab s₀ s₁))
      (T.classDeg_singSet_singSet ha2 hab s₂ s₁)
    cases b : T.singEdge s₂ s₁ <;> simp [b] at he ⊢
  -- Both `s₁` and `s₂` are now `4`-regular and full inside `U ∪ (D_part ∪ {s₁})`!
  have hs1_sub : ({s₀, s₂} : Finset (Fin T.nS)) ⊆ univ.filter (fun s ↦ T.singEdge s₁ s) := by
    intro s hs; simp only [mem_insert, mem_singleton] at hs
    rcases hs with h | h <;> rw [h]
    · exact mem_filter.2 ⟨mem_univ _, (T.singEdge_symm s₁ s₀).trans hse_s0s1⟩
    · exact mem_filter.2 ⟨mem_univ _, (T.singEdge_symm s₁ s₂).trans hse_s2s1⟩
  have hs1_counts : T.singPairCount s₁ = 1 ∧ T.singSingCount s₁ = 2 ∧
      T.toGraph.degree (.inr s₁) = 4 := by
    have hpc : 1 ≤ T.singPairCount s₁ :=
      card_pos.2 ⟨T.a + 1, mem_filter.2 ⟨mem_range.2 (by omega), hsp_s1⟩⟩
    have hss : 2 ≤ T.singSingCount s₁ :=
      (card_pair hs2_ne0.symm).symm.le.trans (card_le_card hs1_sub)
    have hdeg := T.degree_sing_eq ha2 hab s₁; have hle := hmax (.inr s₁)
    exact ⟨by omega, by omega, by omega⟩
  have hs2_sub : ({s₀, s₁} : Finset (Fin T.nS)) ⊆ univ.filter (fun s ↦ T.singEdge s₂ s) := by
    intro s hs; simp only [mem_insert, mem_singleton] at hs
    rcases hs with h | h <;> rw [h]
    · exact mem_filter.2 ⟨mem_univ _, (T.singEdge_symm s₂ s₀).trans hse_s0s2⟩
    · exact mem_filter.2 ⟨mem_univ _, hse_s2s1⟩
  have hs2_counts : T.singPairCount s₂ = 1 ∧ T.singSingCount s₂ = 2 ∧
      T.toGraph.degree (.inr s₂) = 4 := by
    have hpc : 1 ≤ T.singPairCount s₂ :=
      card_pos.2 ⟨0, mem_filter.2 ⟨mem_range.2 (by omega), hsp_s2_0⟩⟩
    have hss : 2 ≤ T.singSingCount s₂ :=
      (card_pair hs1_ne0.symm).symm.le.trans (card_le_card hs2_sub)
    have hdeg := T.degree_sing_eq ha2 hab s₂; have hle := hmax (.inr s₂)
    exact ⟨by omega, by omega, by omega⟩
  have hs1_se_only : ∀ s : Fin T.nS, T.singEdge s₁ s = true → s = s₀ ∨ s = s₂ := fun s hs ↦ by
    have heq := (eq_of_subset_of_card_le hs1_sub
      (by rw [card_pair hs2_ne0.symm]; exact hs1_counts.2.1.le)).symm
    have hm : s ∈ ({s₀, s₂} : Finset _) := heq ▸ mem_filter.2 ⟨mem_univ _, hs⟩; simpa using hm
  have hs2_se_only : ∀ s : Fin T.nS, T.singEdge s₂ s = true → s = s₀ ∨ s = s₁ := fun s hs ↦ by
    have heq := (eq_of_subset_of_card_le hs2_sub
      (by rw [card_pair hs1_ne0.symm]; exact hs2_counts.2.1.le)).symm
    have hm : s ∈ ({s₀, s₁} : Finset _) := heq ▸ mem_filter.2 ⟨mem_univ _, hs⟩; simpa using hm
  exact E.l12_Pa1_deg4_case2_finish hmax hd2 hb2 hs0_nq hs1_nq hs2_nq hs1_ne0 hs2_ne0 hs12 hkc_a1
    hsp_s0_p hsp_s0_a hsp_s0_b hsp_other_ch0 ht1_props gD0_ch0 hi_a1 hsp_s1 hsp_s2_0 hse_s0s1
    hse_s0s2 hse_s2s1 hs1_counts.2.2 hs2_counts.2.2 hs1_se_only hs2_se_only hdeg_D0_4 hj0_ge3
    hπ_j2 hch_j2 hsing_j1 hdisj_D0_s2 hsp_j2

include hmax in
private theorem StandardEndData.l12_Pa1_deg4_case1 (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2)
    (hb2 : T.b = T.a + 2) {s₀ : Fin T.nS} (hs0_nq : E.singQ ≠ some s₀)
    (hkc_a1 : T.k22Count (T.a + 1) = 0) (hsp_s0_p : T.sp s₀ (E.d - 1 - T.ell) = true)
    (hsp_s0_a : T.sp s₀ T.a = false) (hsp_s0_b : T.sp s₀ T.b = false)
    (hsp_other_ch0 : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.sp s (E.d - 1 - T.ell) = false ∧ T.sp s T.a = false ∧ T.sp s T.b = false)
    (ht1_props : E.t = 1 → ∀ sq, E.singQ = some sq →
      T.sp sq (T.a + 1) = false ∧ T.sp s₀ (E.c - 1) = false ∧ T.singEdge sq s₀ = false)
    (gD0_ch0 : classDeg T.toGraph (T.pSet (T.a + 1) ∪ T.singSet s₀) (E.chainClass 0) = some 2)
    (hj0_ge2 : 2 ≤ E.q - T.ell - 1)
    (hj1_lt : (E.q - T.ell - 1 - 1) + 1 < Fintype.card (LRVertex T))
    (hCr_j1' : splitClass hT.isLR (E.q - T.ell - 1 - 1) hj1_lt = T.pSet (T.a + 1) ∪ T.singSet s₀)
    (hπ_j1 : colorPartition T.toGraph (E.q - T.ell - 1 - 1) =
      insert (T.pSet (T.a + 1) ∪ T.singSet s₀)
        (((colorPartition T.toGraph (E.q - T.ell - 1)).erase
          (T.pSet (T.a + 1))).erase (T.singSet s₀)))
    (hD0_mem_j1 : T.pSet (T.a + 1) ∪ T.singSet s₀ ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 1))
    (hch_mem_j1 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 1))
    (hsing_j1 : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.singSet s ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 1))
    (hdeg_D0_4 : ∀ x ∈ T.pSet (T.a + 1) ∪ T.singSet s₀, T.toGraph.degree x = 4)
    (hPa1_deg_eq : (T.intr (T.a + 1)).toNat + T.spCount (T.a + 1) = 2)
    (hsp_a1_nq : ∀ s : Fin T.nS, T.sp s (T.a + 1) = true → E.singQ ≠ some s)
    (hsp0a1 : T.sp s₀ (T.a + 1) = true) : False := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, _, hchain0, _, _, _⟩ := E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let j₀ := E.q - T.ell - 1
  let p := E.d - 1 - T.ell
  let D₀ := T.pSet (T.a + 1) ∪ T.singSet s₀
  obtain ⟨hdeg_s0, hsp_s0_o, hse_s0⟩ :=
    hT.sing_full_of_two_pairs hmax (by omega : p ≠ T.a + 1) hsp_s0_p hsp0a1
  cases hi_a1 : T.intr (T.a + 1)
  · -- `intr (a+1) = false`: `spCount (a+1) = 2` (`s₀` and unique `s₁ ≠ s₀`)!
    have hspc_a1_2 : T.spCount (T.a + 1) = 2 := by
      simp only [hi_a1, Bool.toNat_false, zero_add] at hPa1_deg_eq; exact hPa1_deg_eq
    obtain ⟨s₁, s₂, hs₁, hs₂, hs12⟩ := one_lt_card_iff.1 (by
      simp only [LRTemplate.spCount_eq_card] at hspc_a1_2; omega :
      1 < (univ.filter (fun s : Fin T.nS ↦ T.sp s (T.a + 1))).card)
    obtain ⟨s', hs'_sp, hs'_ne0⟩ : ∃ s' : Fin T.nS, T.sp s' (T.a + 1) = true ∧ s' ≠ s₀ := by
      by_cases h1 : s₁ = s₀
      · exact ⟨s₂, (mem_filter.1 hs₂).2, fun e ↦ hs12 (h1.trans e.symm)⟩
      · exact ⟨s₁, (mem_filter.1 hs₁).2, h1⟩
    have hs'_nq : E.singQ ≠ some s' := hsp_a1_nq s' hs'_sp
    have hu_D0_self : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 1) hj1_lt) D₀ := by
      rw [hCr_j1']
      have g1 : classDeg T.toGraph (T.pSet (T.a + 1)) D₀ = some 1 := by
        have g := classDeg_union_right (T.pSet_disjoint_singSet (T.a + 1) s₀)
          (T.classDeg_pSet_self ha2 hab (i := T.a + 1) (by omega))
          (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s₀).1
        simpa [hi_a1, hsp0a1] using g
      have g2 : classDeg T.toGraph (T.singSet s₀) D₀ = some 2 := by
        have g := classDeg_union_right (T.pSet_disjoint_singSet (T.a + 1) s₀)
          (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s₀).2
          (T.classDeg_singSet_singSet ha2 hab s₀ s₀)
        simpa [hsp0a1, T.singEdge_irrefl] using g
      exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right g1 g2 (by decide)
    have hu_s' : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ -
      1) hj1_lt) (T.singSet s') := by
      rw [hCr_j1']
      have g1 : classDeg T.toGraph (T.pSet (T.a + 1)) (T.singSet s') = some 1 := by
        simpa [hs'_sp] using (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s').1
      have g2 : classDeg T.toGraph (T.singSet s₀) (T.singSet s') = some 0 := by
        simpa [hse_s0 s'] using T.classDeg_singSet_singSet ha2 hab s₀ s'
      exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right g1 g2 (by decide)
    have hsp_j1 : IsSplitPair T.toGraph (j₀ - 1) D₀ (T.singSet s') :=
      (isSplitPair_of_two_unbalanced hT.isLR (by omega) hj1_lt
        hD0_mem_j1 (hsing_j1 s' hs'_ne0 hs'_nq)
        (fun e ↦ hs'_ne0 (Sum.inr.inj (mem_singleton.1
          (show (.inr s₀ : LRVertex T) ∈ T.singSet s' by
            rw [← e]; exact mem_union_right _ (mem_singleton_self _)))).symm)
        hu_D0_self hu_s').1
    let D_part := D₀ ∪ T.singSet s'
    have hDpart_ne_univ : D_part ≠ univ := fun e ↦ by
      obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a) (by omega)
      have hm : x ∈ D_part := e ▸ mem_univ x
      simp only [D_part, D₀, mem_union] at hm
      rcases hm with (hp | hs) | hs
      · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : T.a ≠ T.a + 1)) hx hp
      · exact not_mem_pSet_inr' T s₀ T.a (mem_singleton.1 hs ▸ hx)
      · exact not_mem_pSet_inr' T s' T.a (mem_singleton.1 hs ▸ hx)
    have hj0_ge3 : 3 ≤ j₀ := by
      rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega)
        (by dsimp [j₀]; omega) hsp_j1 with
        ⟨_, hu, _⟩ | ⟨h2, _, _⟩
      · exact absurd hu hDpart_ne_univ
      · omega
    have hj2_lt : (j₀ - 2) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
    obtain ⟨_, _, _, _, hπ_j2⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
      hj2_lt (by rw [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega]; exact hsp_j1)
    rw [Nat.add_sub_cancel, show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] at hπ_j2
    have hch_j2 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph (j₀ - 2) :=
      fun k hk ↦ by
        rw [hπ_j2]
        refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_,
          hch_mem_j1 k hk⟩⟩)
        · have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three (m := k) hk
          rw [T.card_singSet] at hc; omega
        · have hm : (.inr s₀ : LRVertex T) ∈ E.chainClass k := by
            rw [e]; exact mem_union_right _ (mem_singleton_self _)
          simp only [StandardEndData.chainClass_eq_ite] at hm; split_ifs at hm with hkl
          · simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr', or_self] at hm
          · cases hsq : E.singQ with
            | none => simp [hsq] at hm
            | some sq =>
              simp only [hsq, mem_union] at hm
              rcases hm with hp | hs
              · exact not_mem_pSet_inr' T s₀ _ hp
              · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
    have hdisj_D0_s' : Disjoint D₀ (T.singSet s') :=
      disjoint_singleton_right.2 fun hm ↦ by
        rcases mem_union.1 hm with hp | hs
        · exact not_mem_pSet_inr' T s' _ hp
        · exact hs'_ne0 (Sum.inr.inj (mem_singleton.1 hs))
    obtain ⟨hd2, hs'_0, hsp_j2⟩ := E.l12_Pa1_partner_P0 hmax hd12 hb2 hs'_nq
      ht1_props (hsp_other_ch0 s' hs'_ne0 hs'_nq) gD0_ch0 (r :=
        j₀ - 2) (by dsimp [j₀]; omega) hj2_lt
      (by rw [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega]; exact hsp_j1)
      (hch_j2 0 (Nat.zero_le _))
      (fun C hC ↦ by
        rw [hπ_j2] at hC; rcases mem_insert.1 hC with rfl | hCe2
        · exact Or.inl rfl
        · have hC1 := (mem_erase.1 (mem_erase.1 hCe2).2).2
          rw [hπ_j1] at hC1; rcases mem_insert.1 hC1 with rfl | hCe1
          · exact absurd rfl (mem_erase.1 (mem_erase.1 hCe2).2).1
          · exact Or.inr (Or.inl (mem_erase.1 (mem_erase.1 hCe1).2).2))
      (by
        rw [degInto_union hdisj_D0_s', degInto_union hdisj_D0_s',
          degInto_union (T.pSet_disjoint_singSet _ _), degInto_union (T.pSet_disjoint_singSet _ _),
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega)
            s').2).2 (.inr s') (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s' s₀)).2 _
            (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s' s')).2 _
            (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega)
            s₀).2).2 (.inr s₀) (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₀ s₀)).2 _
            (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₀ s')).2 _
            (mem_singleton_self _),
          hs'_sp, hsp0a1, T.singEdge_irrefl, T.singEdge_irrefl,
          (T.singEdge_symm s' s₀).trans (hse_s0 s'), hse_s0 s']; decide)
    obtain ⟨hdeg_s', _, hse_s'⟩ :=
      hT.sing_full_of_two_pairs hmax (by omega : 0 ≠ T.a + 1) hs'_0 hs'_sp
    let U := E.chainClass 0 ∪ T.pSet 0
    have hU_ne_univ : U ≠ univ := fun e ↦ by
      have hm : (.inr s₀ : LRVertex T) ∈ U := e ▸ mem_univ _
      simp only [U, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr', or_self] at hm
    have hj0_ge4 : 4 ≤ j₀ := by
      rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega)
        (by dsimp [j₀]; omega) hsp_j2 with
        ⟨_, hu, _⟩ | ⟨h2, _, _⟩
      · exact absurd hu hU_ne_univ
      · omega
    have hj3_lt : (j₀ - 3) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
    obtain ⟨_, _, _, _, hπ_j3⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
      hj3_lt (by rw [show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega]; exact hsp_j2)
    rw [Nat.add_sub_cancel, show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega] at hπ_j3
    have hch1_j3 : 0 < E.lp + E.t → E.chainClass 1 ∈ colorPartition T.toGraph (j₀ - 3) :=
      fun hK ↦ by
      rw [hπ_j3]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hch_j2 1 hK⟩⟩)
      · have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three (m := 1) hK
        rw [T.card_pSet (by omega)] at hc; omega
      · have := E.chainClass_inj hK (Nat.zero_le _) e; omega
    have hDpart_j3 : D_part ∈ colorPartition T.toGraph (j₀ - 3) := by
      rw [hπ_j3]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr' T s₀ 0
        (by rw [← e]; exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))),
        mem_erase.2 ⟨fun e ↦ ?_, by rw [hπ_j2]; exact mem_insert_self _ _⟩⟩)
      have hm : (.inr s₀ : LRVertex T) ∈ E.chainClass 0 := by
        rw [← e]; exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
      simp only [hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr', or_self] at hm
    have hp1 : E.d - 1 - T.ell = 1 := by omega
    obtain ⟨hK_pos, hU_deg4, gU_Dpart, hU_Dall, hU_cl_step, hsp_j3⟩ :=
      E.l12_Pa1_U_chain_prep hmax hd2 hb2 hs'_nq hkc_a1 (hp1 ▸ hsp_s0_p) hsp_s0_a hsp_s0_b
        (fun s h1 h2 ↦ by simpa [hp1] using hsp_other_ch0 s h1 h2) hs'_0
        (D_part := D_part) (D_all := D_part) (r_u := j₀ - 3) (by dsimp [j₀]; omega) hj3_lt
        Subset.rfl Subset.rfl
        (fun s hs ↦ by
          simp only [D_part, D₀, mem_union, not_mem_pSet_inr', false_or] at hs
          rcases hs with h1 | h2
          · exact (Sum.inr.inj (mem_singleton.1 h1)) ▸ hs0_nq
          · exact (Sum.inr.inj (mem_singleton.1 h2)) ▸ hs'_nq)
        (fun s hs hne0 ↦ by
          simp only [D_part, D₀, mem_union, not_mem_pSet_inr', false_or] at hs
          rcases hs with h1 | h2
          · exact absurd (Sum.inr.inj (mem_singleton.1 h1)) hne0
          · exact (Sum.inr.inj (mem_singleton.1 h2)) ▸ (hp1 ▸ hsp_other_ch0 s' hs'_ne0 hs'_nq))
        (fun v hv i hi hvi ↦ by
          simp only [D_part, D₀, mem_union] at hv
          rcases hv with (hp | hs) | hs
          · by_contra hne; exact Finset.disjoint_left.1 (T.pSet_disjoint hne) hvi hp
          · exact absurd (mem_singleton.1 hs ▸ hvi) (not_mem_pSet_inr' T s₀ i)
          · exact absurd (mem_singleton.1 hs ▸ hvi) (not_mem_pSet_inr' T s' i))
        (by rw [show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega]; exact hsp_j2) hch1_j3
    have hDpart_deg4 : ∀ x ∈ D_part, T.toGraph.degree x = 4 := fun x hx ↦ by
      rcases mem_union.1 hx with h0 | hs'
      · exact hdeg_D0_4 x h0
      · rw [mem_singleton.1 hs']; exact hdeg_s'
    have hDpart_cl : ∀ x ∈ D_part, degInto T.toGraph (U ∪ D_part) x = 4 := fun x hx ↦ by
      have hdisj_UD : Disjoint U D_part :=
        disjoint_of_mem_colorPartition (by rw [hπ_j3]; exact mem_insert_self _ _) hDpart_j3
          (fun e ↦ by
            have hm : (.inr s₀ : LRVertex T) ∈ U := by
              rw [e]; exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
            simp only [U, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr',
              or_self] at hm)
      have h4_le : 4 ≤ degInto T.toGraph (U ∪ D_part) x := by
        rw [degInto_union hdisj_UD, degInto_union hdisj_D0_s',
          degInto_union (T.pSet_disjoint_singSet _ _)]
        simp only [D_part, D₀, mem_union] at hx
        rcases hx with (hp | hs0') | hs'
        · have g1 : 2 ≤ degInto T.toGraph U x :=
            ((classDeg_eq_some_iff.1 gD0_ch0).2 x (mem_union_left _ hp)).ge.trans
              (degInto_mono (G := T.toGraph) subset_union_left x)
          have g2 := (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1)
            (by omega) s₀).1).2 x hp
          have g3 := (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1)
            (by omega) s').1).2 x hp
          rw [hsp0a1] at g2; rw [hs'_sp] at g3; simp only [Bool.toNat_true] at g2 g3; omega
        · rw [mem_singleton.1 hs0']
          have g1 : 2 ≤ degInto T.toGraph U (.inr s₀) :=
            ((classDeg_eq_some_iff.1 gD0_ch0).2 (.inr s₀)
              (mem_union_right _ (mem_singleton_self _))).ge.trans
              (degInto_mono (G := T.toGraph) subset_union_left (.inr s₀))
          have g2 := (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1)
            (by omega) s₀).2).2 (.inr s₀) (mem_singleton_self _)
          rw [hsp0a1] at g2; simp only [Bool.toNat_true] at g2; omega
        · rw [mem_singleton.1 hs']
          have g1 : 2 ≤ degInto T.toGraph U (.inr s') := by
            have g0 := (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 0)
              (by omega) s').2).2 (.inr s') (mem_singleton_self _)
            rw [hs'_0] at g0
            exact (by simpa only [Bool.toNat_true, Nat.mul_one] using g0.ge :
              2 ≤ degInto T.toGraph (T.pSet 0) (.inr s')).trans
              (degInto_mono (G := T.toGraph) subset_union_right (.inr s'))
          have g2 := (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1)
            (by omega) s').2).2 (.inr s') (mem_singleton_self _)
          rw [hs'_sp] at g2; simp only [Bool.toNat_true] at g2; omega
      have hle := (degInto_le_degree (G := T.toGraph) (U ∪ D_part) x).trans (hDpart_deg4 x hx).le
      omega
    exact E.not_Pa1_deg4_chain_end_at_ru hmax hd2 hb2 (r_u := j₀ - 3) (by dsimp [j₀]; omega) hj3_lt
      (U := U) (D_all := D_part) (D_part := D_part) rfl Subset.rfl
      (subset_union_left.trans subset_union_left) hU_deg4 hDpart_deg4 hDpart_cl
      (fun sq hsq hm ↦ by
        simp only [D_part, D₀, mem_union, not_mem_pSet_inr', false_or] at hm
        rcases hm with h1 | h2
        · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 h1)) ▸ hsq)
        · exact hs'_nq ((Sum.inr.inj (mem_singleton.1 h2)) ▸ hsq))
      (fun sq hsq s hs ↦ by
        simp only [D_part, D₀, mem_union, not_mem_pSet_inr', false_or] at hs
        rcases hs with h1 | h2
        · rw [Sum.inr.inj (mem_singleton.1 h1), T.singEdge_symm]; exact hse_s0 sq
        · rw [Sum.inr.inj (mem_singleton.1 h2), T.singEdge_symm]; exact hse_s' sq)
      gU_Dpart hU_Dall hDpart_j3
      (fun hm ↦ by
        simp only [D_part, D₀, mem_union] at hm
        rcases hm with (hp | hs) | hs
        · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 0 ≠ T.a + 1))
            (by simp [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair,
              show 0 < T.nP by omega]) hp
        all_goals simp [LRTemplate.singSet_eq_singleton] at hs)
      (mem_union_left _ (mem_union_right _ (mem_singleton_self _))) hs0_nq
      hU_cl_step hK_pos hsp_j3
      (fun s hnotD hnq ↦ by
        have hs_ne0 : s ≠ s₀ := fun e ↦ by
          subst e; exact hnotD (mem_union_left _ (mem_union_right _ (mem_singleton_self _)))
        have hs_ne' : s ≠ s' := fun e ↦ by
          subst e; exact hnotD (mem_union_right _ (mem_singleton_self _))
        have hs_j2 : T.singSet s ∈ colorPartition T.toGraph (j₀ - 2) := by
          rw [hπ_j2]
          exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hs_ne' (T.singSet_inj e),
            mem_erase.2 ⟨fun e ↦ hs_ne0 (Sum.inr.inj (mem_singleton.1
              (show (.inr s₀ : LRVertex T) ∈ T.singSet s by
                rw [e]; exact mem_union_right _ (mem_singleton_self _)))).symm,
              hsing_j1 s hs_ne0 hnq⟩⟩)
        rw [hπ_j3]
        exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr' T s 0
          (by rw [← e]; exact mem_singleton_self _), mem_erase.2 ⟨fun e ↦ by
            have hc := congrArg Finset.card e
            have hge := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
            rw [T.card_singSet] at hc; omega, hs_j2⟩⟩))
  · -- `intr (a+1) = true`: `D₀` is balanced wrt every class in `colorPartition (j₀ - 1)`.
    have gD0_D0 : classDeg T.toGraph D₀ D₀ = some 2 := by
      have g1 : classDeg T.toGraph (T.pSet (T.a + 1)) D₀ = some 2 := by
        have g := classDeg_union_right (T.pSet_disjoint_singSet (T.a + 1) s₀)
          (T.classDeg_pSet_self ha2 hab (i := T.a + 1) (by omega))
          (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s₀).1
        simpa [hi_a1, hsp0a1] using g
      have g2 : classDeg T.toGraph (T.singSet s₀) D₀ = some 2 := by
        have g := classDeg_union_right (T.pSet_disjoint_singSet (T.a + 1) s₀)
          (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s₀).2
          (T.classDeg_singSet_singSet ha2 hab s₀ s₀)
        simpa [hsp0a1, T.singEdge_irrefl] using g
      exact classDeg_union_left g1 g2
    have hdisj_D0_ch0 : Disjoint D₀ (E.chainClass 0) :=
      disjoint_of_mem_colorPartition hD0_mem_j1 (hch_mem_j1 0 (Nat.zero_le _)) (fun e ↦ by
        have hm : (.inr s₀ : LRVertex T) ∈ E.chainClass 0 := by
          rw [← e]; exact mem_union_right _ (mem_singleton_self _)
        simp only [hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr', or_self] at hm)
    have hbal_all : ∀ C ∈ colorPartition T.toGraph (j₀ - 1), IsBalancedWrt T.toGraph D₀ C := by
      intro C hC
      by_cases hC1 : C = D₀
      · rw [hC1]; exact isBalancedWrt_of_classDeg_some gD0_D0
      · by_cases hC2 : C = E.chainClass 0
        · rw [hC2]; exact isBalancedWrt_of_classDeg_some gD0_ch0
        · refine isBalancedWrt_iff.2 ⟨⟨(.inr s₀ : LRVertex T),
            mem_union_right _ (mem_singleton_self _)⟩, 0, fun v hv ↦ ?_⟩
          have hd4 : degInto T.toGraph (D₀ ∪ E.chainClass 0) v = T.toGraph.degree v := by
            rw [degInto_union hdisj_D0_ch0, (classDeg_eq_some_iff.1 gD0_D0).2 v hv,
              (classDeg_eq_some_iff.1 gD0_ch0).2 v hv, hdeg_D0_4 v hv]
          exact (adj_mem_and_degInto_zero_of_degInto_eq_degree hd4).2 C
            (disjoint_union_left.2
              ⟨disjoint_of_mem_colorPartition hD0_mem_j1 hC (Ne.symm hC1),
               disjoint_of_mem_colorPartition (hch_mem_j1 0 (Nat.zero_le _)) hC (Ne.symm hC2)⟩)
    obtain ⟨_, _, A₁, _, hsp_j1, hA₁m, _, _, _, _, _⟩ :=
      splitClass_spec hT.isLR (i := j₀ - 2) (by dsimp [j₀]; omega)
    rw [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] at hsp_j1 hA₁m
    have hu_A1 := (((lem_work_backwards hT.isLR hT.hcard_gt1 hj1_lt).2
      (by omega) hsp_j1).1 A₁ hA₁m).2 (Or.inl rfl)
    rw [hCr_j1'] at hu_A1
    exact not_isBalancedWrt_of_isUnbalancedWrt hu_A1 (hbal_all A₁ hA₁m)

include hmax in
/-- Refutation of Subcases 1 (`sp s₀ (a+1) = true`) and 2 (`sp s₀ (a+1) = false, intr (a+1) = true`)
of the `deg(D₀) = 4` branch of **Lemma 5.11** (`main.tex:1314-1345`). -/
theorem StandardEndData.lem_l12_Pa1_deg4_case12 (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2)
    (hb2 : T.b = T.a + 2) {s₀ : Fin T.nS} (hs₀_q : T.singSet s₀ ∈ E.singAtQ)
    (hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell - 1) (T.pSet (T.a + 1)) (T.singSet s₀))
    (hdeg_D0_4 : ∀ x ∈ T.pSet (T.a + 1) ∪ T.singSet s₀, T.toGraph.degree x = 4)
    (hcase : T.sp s₀ (T.a + 1) = true ∨ T.intr (T.a + 1) = true) :
    False := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, hj0_ge1, hj0_lt, hchain0, _, _, hπ_j0⟩ :=
    E.d_gt_ell_setup (by omega)
  obtain ⟨hj0_ge2, hs0_nq, hkc_a1, hsp_s0_p, hsp_s0_a, hsp_s0_b, hsp_other_ch0,
      hsp_s0_0, ht1_props, _, _, gD0_ch0, _⟩ :=
    E.l12_Pa1_setup hmax hd12 hb2 hs₀_q hsp_j0
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let j₀ := E.q - T.ell - 1
  let D₀ := T.pSet (T.a + 1) ∪ T.singSet s₀
  have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, _, hCr_j1, hπ_j1⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj1_lt (by rw [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega]; exact hsp_j0)
  rw [Nat.add_sub_cancel, show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] at hπ_j1
  have hCr_j1' : splitClass hT.isLR (j₀ - 1) hj1_lt = D₀ := by
    simpa only [Nat.add_sub_cancel] using hCr_j1
  have hD0_mem_j1 : D₀ ∈ colorPartition T.toGraph (j₀ - 1) := by
    rw [hπ_j1]; exact mem_insert_self _ _
  have hch_mem_j0 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph j₀ := fun k hk ↦ by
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
  have hch_mem_j1 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph (j₀ - 1) :=
    fun k hk ↦ by
      rw [hπ_j1]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hch_mem_j0 k hk⟩⟩)
      · have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three (m := k) hk
        rw [T.card_singSet] at hc; omega
      · have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three (m := k) hk
        rw [T.card_pSet (by omega)] at hc; omega
  have hsing_j1 : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.singSet s ∈ colorPartition T.toGraph (j₀ - 1) := fun s hne hnq ↦ by
    have hs_j0 : T.singSet s ∈ colorPartition T.toGraph j₀ := by
      rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
        mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hnq⟩, rfl⟩
    rw [hπ_j1]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hne (T.singSet_inj e),
      mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr' T s _ (by rw [← e]; exact mem_singleton_self _),
        hs_j0⟩⟩)
  have hPa1_deg_eq : (T.intr (T.a + 1)).toNat + T.spCount (T.a + 1) = 2 := by
    obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a + 1) (by omega)
    have hd4 := hdeg_D0_4 x (mem_union_left _ hx)
    rw [T.degree_of_mem_pSet ha2 hab hb (by omega) hx] at hd4
    simp only [LRTemplate.pairDegVal_eq_sum] at hd4
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show T.a + 1 + 1 < T.nP by omega,
      show ¬ (T.a + 1 = T.a ∨ T.a + 1 = T.b) by omega, ↓reduceIte, hkc_a1] at hd4
    omega
  have hsp_a1_nq : ∀ s : Fin T.nS, T.sp s (T.a + 1) = true → E.singQ ≠ some s := fun s hs e ↦ by
    have ht1 : E.t = 1 := (E.ht1_spec s e).1
    rw [(ht1_props ht1 s e).1] at hs; cases hs
  cases hsp0a1 : T.sp s₀ (T.a + 1)
  · exact E.l12_Pa1_deg4_case2 hmax hd12 hb2 hs0_nq hkc_a1 hsp_s0_p hsp_s0_a hsp_s0_b
      hsp_other_ch0 hsp_s0_0 ht1_props gD0_ch0 hj0_ge2 hj1_lt hCr_j1' hπ_j1 hD0_mem_j1 hch_mem_j1
      hsing_j1 hdeg_D0_4 hPa1_deg_eq hsp_a1_nq hsp0a1 (hcase.resolve_left (by simp [hsp0a1]))
  · exact E.l12_Pa1_deg4_case1 hmax hd12 hb2 hs0_nq hkc_a1 hsp_s0_p hsp_s0_a hsp_s0_b
      hsp_other_ch0 ht1_props gD0_ch0 hj0_ge2 hj1_lt hCr_j1' hπ_j1 hD0_mem_j1 hch_mem_j1
      hsing_j1 hdeg_D0_4 hPa1_deg_eq hsp_a1_nq hsp0a1

end DGT11Deg4

end Papers.arxiv_2510_20802
