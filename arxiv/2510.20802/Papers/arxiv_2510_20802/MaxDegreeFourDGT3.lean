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

public import Papers.arxiv_2510_20802.MaxDegreeFourDGT1

/-!
# Section 5 Case `d ∈ {ℓ + 1, ℓ + 2}`: Lemma 5.13 (`MaxDegreeFourDGT3`)

This module formalizes **Lemma 5.13** (`lem_l12_singleton_adj_Pdl`, `main.tex:1388-1403`) under
standard Lean axioms: when `d ∈ {ℓ + 1, ℓ + 2}`, `A_{j₀} = E.chainClass 0`, and
`B_{j₀} = {s₀} ∈ E.singAtQ` with `s₀` adjacent to `P_{d - 1 - ℓ}`, no long-refinement graph exists.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DGT3

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

include hmax in
private lemma lem_l12_singleton_adj_Pdl_d2_sp0_true (hd2 : E.d = T.ell + 2) (hb1 : T.b = T.a + 1)
    {s₀ : Fin T.nS} (hs0_nq : E.singQ ≠ some s₀)
    (hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell - 1) (E.chainClass 0) (T.singSet s₀))
    (hsp_p : T.sp s₀ 1 = true) (hsp0 : T.sp s₀ 0 = true) (hK_pos : 0 < E.lp + E.t)
    (hj0_ge2 : 2 ≤ E.q - T.ell - 1)
    (hsame_U : ∀ x ∈ E.chainClass 0 ∪ T.singSet s₀, ∀ y ∈ E.chainClass 0 ∪ T.singSet s₀,
      T.toGraph.degree x = T.toGraph.degree y)
    (hj1_lt : (E.q - T.ell - 1 - 1) + 1 < Fintype.card (LRVertex T))
    (hCr_j1' : splitClass hT.isLR (E.q - T.ell - 1 - 1) hj1_lt = E.chainClass 0 ∪ T.singSet s₀)
    (hπ_j1 : colorPartition T.toGraph (E.q - T.ell - 1 - 1) =
      insert (E.chainClass 0 ∪ T.singSet s₀)
        (((colorPartition T.toGraph (E.q - T.ell - 1)).erase (E.chainClass 0)).erase
          (T.singSet s₀)))
    (hP0_j1 : T.pSet 0 ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 1))
    (hch1_j1 : E.chainClass 1 ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 1))
    (hP0_ne_ch1 : T.pSet 0 ≠ E.chainClass 1)
    (hdisj_ch0_s0 : Disjoint (E.chainClass 0) (T.singSet s₀))
    (hdisj_p_c4 : Disjoint (T.pSet 1) (T.c4 0))
    (gch0_P0 : classDeg T.toGraph (E.chainClass 0) (T.pSet 0) = some 1)
    (gch0_ch1 : classDeg T.toGraph (E.chainClass 0) (E.chainClass 1) = some (E.chainStepDeg 0))
    (hstep_pos : 1 ≤ E.chainStepDeg 0)
    (gs0_ch1_zero : classDeg T.toGraph (T.singSet s₀) (E.chainClass 1) = some 0)
    (gs0_U : classDeg T.toGraph (T.singSet s₀) (E.chainClass 0 ∪ T.singSet s₀) = some 2) :
    False := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, _, hchain0, _, _, hπ_j0⟩ := E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  rw [show E.d - 1 - T.ell = 1 by omega] at hchain0
  let j₀ := E.q - T.ell - 1
  let U := E.chainClass 0 ∪ T.singSet s₀
  obtain ⟨hdeg_s0, _, hse_s0⟩ :=
    hT.sing_full_of_two_pairs hmax (by decide : (0 : ℕ) ≠ 1) hsp0 hsp_p
  have hdeg_U4 : ∀ x ∈ U, T.toGraph.degree x = 4 := fun x hx ↦
    (hsame_U x hx (.inr s₀) (mem_union_right _ (mem_singleton_self _))).trans hdeg_s0
  have gs0_P0 : classDeg T.toGraph (T.singSet s₀) (T.pSet 0) = some 2 := by
    simpa [hsp0] using (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s₀).2
  have hu_P0 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 1) hj1_lt) (T.pSet 0) := by
    rw [hCr_j1']
    exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gch0_P0 gs0_P0
      (by decide)
  have hu_ch1 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 1) hj1_lt)
      (E.chainClass 1) := by
    rw [hCr_j1']
    exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gch0_ch1
      gs0_ch1_zero (by omega)
  have hsp_j1 : IsSplitPair T.toGraph (j₀ - 1) (T.pSet 0) (E.chainClass 1) :=
    (isSplitPair_of_two_unbalanced hT.isLR (by omega) hj1_lt
      hP0_j1 hch1_j1 hP0_ne_ch1 hu_P0 hu_ch1).1
  have hstep1 : E.chainStepDeg 0 = 1 := by
    have heq := (equal_opposite_deg_diff hT.isLR (by omega) hj1_lt hsp_j1
      (by rw [show (j₀ - 1) + 1 = j₀ by omega]; exact hsp_j0)
      gch0_P0 gch0_ch1 gs0_P0 gs0_ch1_zero).1
    omega
  have hdeg_P0_4 : ∀ x ∈ T.pSet 0, T.toGraph.degree x = 4 := fun x hx ↦ by
    have h4 : degInto T.toGraph U x = 4 := by
      rw [degInto_union hdisj_ch0_s0]
      have gch : classDeg T.toGraph (T.pSet 0) (E.chainClass 0) = some 3 := by
        rw [hchain0]
        exact classDeg_union_right hdisj_p_c4
          (T.classDeg_pSet_consec ha2 hab (i := 0) (j := 1) (by omega) (by omega) (Or.inl rfl))
          (T.classDeg_P0_c4_zero ha2 hab hb).1
      rw [(classDeg_eq_some_iff.1 gch).2 x hx,
        (classDeg_eq_some_iff.1
          (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s₀).1).2 x hx, hsp0]
      rfl
    have := degInto_le_degree (G := T.toGraph) U x; have := hmax x; omega
  have hP0_cl_U : ∀ x ∈ T.pSet 0, degInto T.toGraph U x = 4 := fun x hx ↦ by
    rw [degInto_union hdisj_ch0_s0]
    have gch : classDeg T.toGraph (T.pSet 0) (E.chainClass 0) = some 3 := by
      rw [hchain0]
      exact classDeg_union_right hdisj_p_c4
        (T.classDeg_pSet_consec ha2 hab (i := 0) (j := 1) (by omega) (by omega) (Or.inl rfl))
        (T.classDeg_P0_c4_zero ha2 hab hb).1
    rw [(classDeg_eq_some_iff.1 gch).2 x hx,
      (classDeg_eq_some_iff.1
        (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s₀).1).2 x hx, hsp0]
    rfl
  have hP01_ne_univ : T.pSet 0 ∪ E.chainClass 1 ≠ univ := fun e ↦ by
    have hm : (.inr s₀ : LRVertex T) ∈ T.pSet 0 ∪ E.chainClass 1 := e ▸ mem_univ _
    rcases mem_union.1 hm with hp | h1
    · simp [LRTemplate.pSet_eq_dite,
      LRTemplate.pairSet_eq_pair] at hp; split_ifs at hp <;> simp at hp
    · simp only [StandardEndData.chainClass_eq_ite] at h1; split_ifs at h1 with h1l
      · simp only [LRTemplate.c6_eq_union, LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair,
        mem_union] at h1
        rcases h1 with h | h | h <;> (split_ifs at h <;> simp at h)
      · cases hsq : E.singQ with
        | none => simp [hsq] at h1
        | some sq =>
          simp only [hsq, mem_union] at h1
          rcases h1 with hp | hs
          · simp [LRTemplate.pSet_eq_dite,
            LRTemplate.pairSet_eq_pair] at hp; split_ifs at hp <;> simp at hp
          · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
  obtain ⟨hj0_ge3, _, hsame_P01⟩ :
      2 ≤ j₀ - 1 ∧ T.pSet 0 ∪ E.chainClass 1 ≠ univ ∧
      ∀ x ∈ T.pSet 0 ∪ E.chainClass 1, ∀ y ∈ T.pSet 0 ∪ E.chainClass 1,
        T.toGraph.degree x = T.toGraph.degree y := by
    rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega)
      (by dsimp [j₀]; omega) hsp_j1 with
      ⟨_, hu, _⟩ | h
    · exact absurd hu hP01_ne_univ
    · exact h
  have hdeg_ch1 : ∀ y ∈ E.chainClass 1, T.toGraph.degree y = 4 := fun y hy ↦ by
    obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
    exact (hsame_P01 y (mem_union_right _ hy) x0 (mem_union_left _ hx0)).trans (hdeg_P0_4 x0 hx0)
  have hU_cl : ∀ x ∈ U, degInto T.toGraph (U ∪ T.pSet 0 ∪ E.chainClass 1) x = 4 := by
    have hdisj_U_P0 : Disjoint U (T.pSet 0) :=
      disjoint_of_mem_colorPartition (by rw [hπ_j1]; exact mem_insert_self _ _) hP0_j1
        (fun e ↦ by
          have hm : (.inr s₀ : LRVertex T) ∈ T.pSet 0 :=
            e ▸ mem_union_right _ (mem_singleton_self _)
          simp [LRTemplate.pSet_eq_dite,
            LRTemplate.pairSet_eq_pair] at hm; split_ifs at hm <;> simp at hm)
    have hdisj_U_ch1 : Disjoint U (E.chainClass 1) :=
      disjoint_of_mem_colorPartition (by rw [hπ_j1]; exact mem_insert_self _ _) hch1_j1
        (fun e ↦ by
          have hm : (.inr s₀ : LRVertex T) ∈ E.chainClass 1 :=
            e ▸ mem_union_right _ (mem_singleton_self _)
          simp only [StandardEndData.chainClass_eq_ite] at hm; split_ifs at hm with h1l
          · simp only [LRTemplate.c6_eq_union, LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair,
            mem_union] at hm
            rcases hm with h | h | h <;> (split_ifs at h <;> simp at h)
          · cases hsq : E.singQ with
            | none => simp [hsq] at hm
            | some sq =>
              simp only [hsq, mem_union] at hm
              rcases hm with hp | hs
              · simp [LRTemplate.pSet_eq_dite,
                LRTemplate.pairSet_eq_pair] at hp; split_ifs at hp <;> simp at hp
              · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq))
    have hdisj_P0_ch1 : Disjoint (T.pSet 0) (E.chainClass 1) :=
      disjoint_of_mem_colorPartition hP0_j1 hch1_j1 hP0_ne_ch1
    have hbal_U_U : IsBalancedWrt T.toGraph U U := by
      by_contra hnb
      have hu_UU := (isBalancedWrt_or_isUnbalancedWrt
        ⟨.inr s₀, mem_union_right _ (mem_singleton_self _)⟩ U).resolve_left hnb
      have hU_m1 : U ∈ colorPartition T.toGraph (j₀ - 1) := by
        rw [hπ_j1]; exact mem_insert_self _ _
      have hmem := (((lem_work_backwards hT.isLR hT.hcard_gt1 hj1_lt).2
        (by omega) hsp_j1).1 U hU_m1).1 (by rw [hCr_j1']; exact hu_UU)
      rcases hmem with e | e
      · exact Finset.disjoint_left.1 hdisj_U_P0 (mem_union_right _ (mem_singleton_self _))
          (e ▸ mem_union_right _ (mem_singleton_self _))
      · exact Finset.disjoint_left.1 hdisj_U_ch1 (mem_union_right _ (mem_singleton_self _))
          (e ▸ mem_union_right _ (mem_singleton_self _))
    obtain ⟨_, dU, fdU⟩ := isBalancedWrt_iff.1 hbal_U_U
    have hdU2 : dU = 2 :=
      (fdU (.inr s₀) (mem_union_right _ (mem_singleton_self _))).symm.trans
      ((classDeg_eq_some_iff.1 gs0_U).2 (.inr s₀) (mem_singleton_self _))
    intro x hx
    rw [degInto_union (disjoint_union_left.2 ⟨hdisj_U_ch1, hdisj_P0_ch1⟩),
      degInto_union hdisj_U_P0, fdU x hx, hdU2]
    rcases mem_union.1 hx with hc | hs
    · rw [(classDeg_eq_some_iff.1 gch0_P0).2 x hc,
        (classDeg_eq_some_iff.1 gch0_ch1).2 x hc, hstep1]
    · rw [(classDeg_eq_some_iff.1 gs0_P0).2 x hs,
        (classDeg_eq_some_iff.1 gs0_ch1_zero).2 x hs]
  rcases E.chainClass1_deg4_cases hmax hK_pos hdeg_ch1 with
    ⟨hlp0, ht1⟩ | ⟨hlp1, ht1, sq, hsq, hsp_sqc, _, _, _, hdeg_M1⟩
  · -- `E.lp = 0, E.t = 1`: `E.chainClass 1 = M_1 = P_2 ∪ {sq}` (`nP = 5, a = 3, b = 4`)
    obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
    have hspec := E.ht1_spec sq hsq
    have hsp_sqc : T.sp sq E.c = false := by
      simp only [StandardEndData.chainStepDeg_eq_ite] at hstep1
      simp only [hlp0, lt_irrefl, ↓reduceIte, hsq] at hstep1
      cases b : T.sp sq E.c <;> simp [b] at hstep1 ⊢
    have hsp_sqn : T.sp sq (T.nP - 1) = true := by
      have := hspec.2.2.2.2.2.1; rw [hsp_sqc] at this; exact this
    let M1 := T.pSet (E.c - 1) ∪ T.singSet sq
    have hch1_eq : E.chainClass 1 = M1 := by simp [StandardEndData.chainClass_eq_ite, hlp0, hsq, M1]
    rw [hch1_eq] at hdeg_ch1 hU_cl hsp_j1
    have hM1_bal_sing : ∀ s : Fin T.nS, s ≠ sq → T.sp s (E.c - 1) = T.singEdge sq s :=
      fun s hne ↦ by
      have hM1_q : M1 ∈ colorPartition T.toGraph E.q := by
        rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp [M1])
      have hs_q1 : T.singSet s ∈ colorPartition T.toGraph (E.q - 1) := by
        rw [E.partition_q_pred]
        exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
          mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s,
            fun e ↦ hne (Option.some.inj (hsq.symm.trans e)).symm⟩, rfl⟩
      have hbal := isBalancedWrt_of_mem_succ
        (show M1 ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
          rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hs_q1
      have he := eq_of_isBalancedWrt_of_subsets hbal subset_union_left subset_union_right
        (T.classDeg_pSet_singSet ha2 hab (i := E.c - 1) (by omega) s).1
        (T.classDeg_singSet_singSet ha2 hab sq s)
      cases b1 : T.sp s (E.c - 1) <;> cases b2 : T.singEdge sq s <;> simp [b1, b2] at he ⊢
    have hsp_sq_o : ∀ i < T.nP, i ≠ E.c - 1 → i ≠ T.nP - 1 → T.sp sq i = false :=
      fun i hi hn1 hnn ↦ by
      have : i = 0 ∨ i = 1 ∨ i = E.c := by omega
      rcases this with rfl | rfl | rfl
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
      · have := hspec.2.2.2.2.2.2.1
        rw [show E.d - 1 = 1 by omega, hsp_sqc] at this; exact this
      · exact hsp_sqc
    cases hsp1 : T.sp sq (E.c - 1)
    · -- `sp sq (c - 1) = false`: `sq` has 2 singletons `t₁ ≠ t₂` → 3 unbalanced!
      have hspc_sq1 : T.singPairCount sq = 1 := by
        have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {T.nP - 1} := by
          ext i; simp only [mem_filter, mem_range, mem_singleton]
          refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_sqn⟩⟩
          by_contra hnn; by_cases h1 : i = E.c - 1
          · rw [h1, hsp1] at hs; cases hs
          · rw [hsp_sq_o i hi h1 hnn] at hs; cases hs
        simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
      have hss_sq2 : T.singSingCount sq = 2 := by
        have := T.degree_sing_eq ha2 hab sq
        have := hdeg_ch1 (.inr sq) (mem_union_right _ (mem_singleton_self _)); omega
      obtain ⟨t₁, t₂, ht₁, ht₂, ht12⟩ := one_lt_card_iff.1 (by
        simp only [LRTemplate.singSingCount_eq_card] at hss_sq2; omega :
        1 < (univ.filter (fun s : Fin T.nS ↦ T.singEdge sq s)).card)
      have hse1 : T.singEdge sq t₁ = true := (mem_filter.1 ht₁).2
      have hse2 : T.singEdge sq t₂ = true := (mem_filter.1 ht₂).2
      have ht_ne : ∀ t, T.singEdge sq t = true → t ≠ sq ∧ t ≠ s₀ := fun t hse ↦
        ⟨fun e ↦ (by rw [e, T.singEdge_irrefl] at hse; cases hse),
         fun e ↦ (by rw [e, T.singEdge_symm, hse_s0 sq] at hse; cases hse)⟩
      have hj2_lt : (j₀ - 2) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
      obtain ⟨_, _, _, hCr_j2, hπ_j2⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
        hj2_lt (by simpa [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] using hsp_j1)
      rw [Nat.add_sub_cancel, show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] at hπ_j2
      have hCr_j2' : splitClass hT.isLR (j₀ - 2) hj2_lt = T.pSet 0 ∪ M1 := by
        convert hCr_j2 using 2; omega
      have hU_j2 : U ∈ colorPartition T.toGraph (j₀ - 2) := by
        rw [hπ_j2]
        refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_,
          by rw [hπ_j1]; exact mem_insert_self _ _⟩⟩)
        · have hm : (.inr s₀ : LRVertex T) ∈ M1 := e ▸ mem_union_right _ (mem_singleton_self _)
          rcases mem_union.1 hm with hp | hs
          · simp [LRTemplate.pSet_eq_dite,
            LRTemplate.pairSet_eq_pair] at hp; split_ifs at hp <;> simp at hp
          · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
        · have hm : (.inr s₀ : LRVertex T) ∈ T.pSet 0 :=
            e ▸ mem_union_right _ (mem_singleton_self _)
          simp [LRTemplate.pSet_eq_dite,
            LRTemplate.pairSet_eq_pair] at hm; split_ifs at hm <;> simp at hm
      have ht_j2 : ∀ t, T.singEdge sq t = true →
          T.singSet t ∈ colorPartition T.toGraph (j₀ - 2) := fun t hse ↦ by
        obtain ⟨hnq, hn0⟩ := ht_ne t hse
        have ht_j0 : T.singSet t ∈ colorPartition T.toGraph j₀ := by
          rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
            mem_image.2 ⟨t, mem_filter.2 ⟨mem_univ t,
              fun e ↦ hnq (Option.some.inj (hsq.symm.trans e)).symm⟩, rfl⟩
        have ht_j1 : T.singSet t ∈ colorPartition T.toGraph (j₀ - 1) := by
          rw [hπ_j1]
          refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hn0 (T.singSet_inj e),
            mem_erase.2 ⟨fun e ↦ ?_, ht_j0⟩⟩)
          have hc := congrArg Finset.card e
          have h3 := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
          rw [T.card_singSet] at hc; omega
        rw [hπ_j2]
        refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, ht_j1⟩⟩)
        · have hc := congrArg Finset.card e
          have h3 : M1.card = 3 := by
            rw [card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
              T.card_pSet (by omega), T.card_singSet]
          rw [T.card_singSet] at hc; omega
        · have hc := congrArg Finset.card e; rw [T.card_singSet,
            T.card_pSet (by omega)] at hc; omega
      have hu_U2 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt) U := by
        rw [hCr_j2', isUnbalancedWrt_iff]
        obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
        refine ⟨x0, mem_union_left _ hx0, .inr sq,
          mem_union_right _ (mem_union_right _ (mem_singleton_self _)), ?_⟩
        rw [hP0_cl_U x0 hx0]
        have hsq_U : degInto T.toGraph U (.inr sq) = 2 := by
          rw [degInto_union hdisj_ch0_s0]
          have g1 : degInto T.toGraph (E.chainClass 0) (.inr sq) = 2 := by
            have hc6 : T.c6 E.d E.c 0 = E.chainClass 0 := by
              simp [StandardEndData.chainClass_eq_ite, hlp0]
            have g := hspec.2.2.2.2.2.2.2.2.2.1; rw [hc6, hsp_sqc] at g
            exact (classDeg_eq_some_iff.1 g).2 (.inr sq)
              (mem_union_right _ (mem_singleton_self _))
          have g2 : degInto T.toGraph (T.singSet s₀) (.inr sq) = 0 := by
            have g := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab sq s₀)).2
              (.inr sq) (mem_singleton_self _)
            simpa [(T.singEdge_symm sq s₀).trans (hse_s0 sq)] using g
          omega
        omega
      have hu_t : ∀ t, T.singEdge sq t = true →
          IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt) (T.singSet t) :=
            fun t hse ↦ by
        rw [hCr_j2', isUnbalancedWrt_iff]
        obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
        refine ⟨x0, mem_union_left _ hx0, .inr sq,
          mem_union_right _ (mem_union_right _ (mem_singleton_self _)), ?_⟩
        have h0 : degInto T.toGraph (T.singSet t) x0 = 0 := by
          have hd := (hP0_cl_U x0 hx0).trans (hdeg_P0_4 x0 hx0).symm
          exact (adj_mem_and_degInto_zero_of_degInto_eq_degree hd).2 (T.singSet t)
            (disjoint_singleton_right.2 fun hm ↦ by
              rcases mem_union.1 hm with h0' | hs
              · rw [hchain0] at h0'
                simp only [LRTemplate.c4_eq_union, LRTemplate.pSet_eq_dite,
                  LRTemplate.pairSet_eq_pair, mem_union] at h0'
                rcases h0' with h | h | h <;> (split_ifs at h <;> simp at h)
              · exact (ht_ne t hse).2 (Sum.inr.inj (mem_singleton.1 hs)))
        have h1 : degInto T.toGraph (T.singSet t) (.inr sq) = 1 := by
          simpa [hse] using
            (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab sq t)).2
              (.inr sq) (mem_singleton_self _)
        omega
      exact not_three_unbalanced hT.isLR (by dsimp [j₀]; omega) hj2_lt hU_j2
        (ht_j2 t₁ hse1) (ht_j2 t₂ hse2)
        (fun e ↦ (ht_ne t₁ hse1).2 (by
          have hm : (.inr s₀ : LRVertex T) ∈ T.singSet t₁ :=
            e ▸ mem_union_right _ (mem_singleton_self _)
          exact (Sum.inr.inj (mem_singleton.1 hm)).symm))
        (fun e ↦ (ht_ne t₂ hse2).2 (by
          have hm : (.inr s₀ : LRVertex T) ∈ T.singSet t₂ :=
            e ▸ mem_union_right _ (mem_singleton_self _)
          exact (Sum.inr.inj (mem_singleton.1 hm)).symm))
        (fun e ↦ ht12 (T.singSet_inj e)) hu_U2 (hu_t t₁ hse1) (hu_t t₂ hse2)
    · -- `sp sq (c - 1) = true`: `U ∪ P_0 ∪ M1` is `4`-regular closed!
      obtain ⟨_, _, hse_sq0⟩ := hT.sing_full_of_two_pairs hmax (by omega : E.c - 1 ≠ T.nP - 1)
        hsp1 hsp_sqn
      have hspc_c1 : T.spCount (E.c - 1) = 1 := by
        have f : univ.filter (fun s : Fin T.nS ↦ T.sp s (E.c - 1)) = {sq} :=
          eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp1⟩, fun s hs ↦ by
            by_contra hne; have := (hM1_bal_sing s hne).trans (hse_sq0 s)
            rw [(mem_filter.1 hs).2] at this; cases this⟩
        simp only [LRTemplate.spCount_eq_card]; rw [f, card_singleton]
      let S := U ∪ T.pSet 0 ∪ M1
      have hM1_cl : ∀ y ∈ M1, degInto T.toGraph S y = 4 := fun y hy ↦ by
        refine (degInto_eq_degree_of_adj_mem fun w hadj ↦ ?_).trans (hdeg_ch1 y hy)
        rcases w with ⟨j, β⟩ | s'
        · have hj : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = E.c - 1 ∨ j.1 = T.a ∨ j.1 = T.b := by
            have := j.2; omega
          have hmj : (.inl (j, β) : LRVertex T) ∈ T.pSet j.1 := by
            cases β <;> simp [LRTemplate.pSet_eq_dite, j.2, LRTemplate.pairSet_eq_pair]
          rcases hj with h0 | h1 | h2 | ha' | hb'
          · exact mem_union_left _ (mem_union_right _ (h0 ▸ hmj))
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _
              (hchain0 ▸ mem_union_left _ (h1 ▸ hmj))))
          · exact mem_union_right _ (mem_union_left _ (h2 ▸ hmj))
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _
              (hchain0 ▸ mem_union_right _ (mem_union_left _ (ha' ▸ hmj)))))
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _
              (hchain0 ▸ mem_union_right _ (mem_union_right _ (hb' ▸ hmj)))))
        · rcases mem_union.1 hy with hp | hs
          · obtain ⟨β, rfl⟩ := (T.mem_pSet_iff (by omega)).1 hp
            rw [T.toGraph_adj_iff ha2 hab] at hadj; simp only [LRTemplate.adjBool_eq_match] at hadj
            have hsp' : T.sp s' (E.c - 1) = true := by
              simpa [LRTemplate.sp_eq_dite, show E.c - 1 < T.nP by omega] using hadj
            exact mem_union_right _ (mem_union_right _
              ((T.eq_of_spCount_eq_one hspc_c1 hsp' hsp1) ▸ mem_singleton_self _))
          · rw [mem_singleton.1 hs, T.toGraph_adj_iff ha2 hab] at hadj
            simp only [LRTemplate.adjBool_eq_match] at hadj; rw [hse_sq0 s'] at hadj; cases hadj
      exact not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
        ⟨.inr sq, mem_union_right _ (mem_union_right _ (mem_singleton_self _))⟩
        (S := S) (d := 4) fun v hv ↦ by
          rcases mem_union.1 hv with hU0 | hM
          · rcases mem_union.1 hU0 with hU | hp0
            · exact ⟨hU_cl v hU, hdeg_U4 v hU⟩
            · exact ⟨le_antisymm ((degInto_le_degree _ _).trans (hdeg_P0_4 v hp0).le)
                ((hP0_cl_U v hp0).ge.trans
                  (degInto_mono (G := T.toGraph)
                    (subset_union_left.trans subset_union_left) v)),
                hdeg_P0_4 v hp0⟩
          · exact ⟨hM1_cl v hM, hdeg_ch1 v hM⟩
  · -- `E.lp = 1, E.t = 1, Layout 1B`: `U ∪ P_0 ∪ E.chainClass 1 ∪ M1` is `4`-regular closed!
    let M1 := T.pSet (E.c - 1) ∪ T.singSet sq
    let S := U ∪ T.pSet 0 ∪ E.chainClass 1 ∪ M1
    have hch1_eq : E.chainClass 1 = T.c6 E.d E.c 0 := by
      simp [StandardEndData.chainClass_eq_ite, hlp1]
    have hch2_eq : E.chainClass 2 = M1 := by simp [StandardEndData.chainClass_eq_ite, hlp1, hsq, M1]
    have gM1_ch1 : classDeg T.toGraph M1 (E.chainClass 1) = some 4 := by
      rw [hch1_eq]; simpa [M1, hsp_sqc] using (E.ht1_spec sq hsq).2.2.2.2.2.2.2.2.2.1
    exact not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
      ⟨.inr sq, mem_union_right _ (mem_union_right _ (mem_singleton_self _))⟩
      (S := S) (d := 4) fun v hv ↦ by
        rcases mem_union.1 hv with hU01 | hM
        · rcases mem_union.1 hU01 with hU0 | h1
          · rcases mem_union.1 hU0 with hU | hp0
            · exact ⟨le_antisymm ((degInto_le_degree _ _).trans (hdeg_U4 v hU).le)
                ((hU_cl v hU).ge.trans (degInto_mono (G := T.toGraph) subset_union_left v)),
                hdeg_U4 v hU⟩
            · exact ⟨le_antisymm ((degInto_le_degree _ _).trans (hdeg_P0_4 v hp0).le)
                ((hP0_cl_U v hp0).ge.trans (degInto_mono (G := T.toGraph)
                  ((subset_union_left.trans subset_union_left).trans subset_union_left) v)),
                hdeg_P0_4 v hp0⟩
          · refine ⟨(degInto_eq_degree_of_adj_mem fun w hadj ↦ ?_).trans (hdeg_ch1 v h1),
              hdeg_ch1 v h1⟩
            have hmem := E.adj_mem_chainClass_neighbors hmax (k := 1) le_rfl (by omega) h1 hadj
            simp only [show 1 < E.lp + E.t by omega, ↓reduceIte] at hmem
            rcases mem_union.1 hmem with h01 | h2
            · rcases mem_union.1 h01 with h0 | h1'
              · exact mem_union_left _
                  (mem_union_left _ (mem_union_left _ (mem_union_left _ h0)))
              · exact mem_union_left _ (mem_union_right _ h1')
            · exact mem_union_right _ (hch2_eq ▸ h2)
        · refine ⟨le_antisymm ((degInto_le_degree _ _).trans (hdeg_M1 v hM).le) ?_, hdeg_M1 v hM⟩
          exact ((classDeg_eq_some_iff.1 gM1_ch1).2 v hM).ge.trans
            (degInto_mono (G := T.toGraph) (subset_union_right.trans subset_union_left) v)

include hmax in
/-- **Lemma 5.13** (`main.tex:1388-1403`): When `d ∈ {ℓ + 1, ℓ + 2}`, there is no long-refinement
graph with `A_{q(t) - ℓ - 1} = E.chainClass 0`, `B_{q(t) - ℓ - 1} = {s₀} ∈ E.singAtQ`, and `s₀`
adjacent to `P_{d - 1 - ℓ}`. -/
theorem StandardEndData.lem_l12_singleton_adj_Pdl (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2)
    {s₀ : Fin T.nS} (hs₀_q : T.singSet s₀ ∈ E.singAtQ)
    (hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell - 1) (E.chainClass 0) (T.singSet s₀))
    (hsp_p : T.sp s₀ (E.d - 1 - T.ell) = true) :
    False := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt; have hbd := hT.hb_dist
  obtain ⟨hlp_eq, hc_eq, ha_eq, hj0_ge1, hj0_lt, hchain0, hsp_j0_succ, hCr_eq, hπ_j0⟩ :=
    E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let j₀ := E.q - T.ell - 1
  let p := E.d - 1 - T.ell
  have hs0_nq : E.singQ ≠ some s₀ := fun e ↦ by
    simp only [StandardEndData.singAtQ_eq_image] at hs₀_q
    obtain ⟨s', hs', he⟩ := mem_image.1 hs₀_q
    exact (mem_filter.1 hs').2 ((T.singSet_inj he) ▸ e)
  have hb1 : T.b = T.a + 1 := by
    by_contra hne
    have hb2 : T.b = T.a + 2 := by omega
    obtain ⟨A, B, hsp_AB, _, _, _, _, _, _, hPa1⟩ := E.lem_l12_AB hmax hd12
    have hpair := IsSplitPair.unique hsp_AB hsp_j0
    have hne_ch0 : T.pSet (T.a + 1) ≠ E.chainClass 0 := fun e ↦ by
      have hc := congrArg Finset.card e
      have h3 := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
      rw [T.card_pSet (by omega)] at hc; omega
    have hne_s0 : T.pSet (T.a + 1) ≠ T.singSet s₀ := fun e ↦ by
      have hc := congrArg Finset.card e
      rw [T.card_pSet (by omega), T.card_singSet] at hc; omega
    rcases hPa1 hb2 with hA | hB
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne_ch0 hA.symm
      · exact hne_s0 hA.symm
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne_s0 hB.symm
      · exact hne_ch0 hB.symm
  have hsp_ab_eq : T.sp s₀ T.a = T.sp s₀ T.b := by
    have hc4_m : T.c4 0 ∈ colorPartition T.toGraph (j₀ + 1) := by
      have := hsp_j0_succ.mem_right; rwa [show j₀ + 1 = E.q - T.ell by dsimp [j₀]; omega]
    have hs_m : T.singSet s₀ ∈ colorPartition T.toGraph j₀ := by
      rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| hs₀_q
    have he := eq_of_isBalancedWrt_of_subsets (isBalancedWrt_of_mem_succ hc4_m hs_m)
      subset_union_left subset_union_right
      (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s₀).1
      (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s₀).1
    cases b1 : T.sp s₀ T.a <;> cases b2 : T.sp s₀ T.b <;> simp [b1, b2] at he ⊢
  have hsp_a : T.sp s₀ T.a = false := by
    cases b : T.sp s₀ T.a
    · rfl
    · exfalso
      have hsp_b : T.sp s₀ T.b = true := hsp_ab_eq.symm.trans b
      have := (hT.sing_full_of_two_pairs hmax (by omega : T.a ≠ T.b) b hsp_b).2.1 p
        (by omega) (by omega)
      rw [hsp_p] at this; cases this
  have hsp_b : T.sp s₀ T.b = false := hsp_ab_eq.symm.trans hsp_a
  have hdisj_p_c4 : Disjoint (T.pSet p) (T.c4 0) :=
    disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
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
  let U := E.chainClass 0 ∪ T.singSet s₀
  have gs0_ch0 : classDeg T.toGraph (T.singSet s₀) (E.chainClass 0) = some 2 := by
    rw [hchain0]
    simpa [LRTemplate.c4_eq_union, p, hsp_p, hsp_a, hsp_b] using classDeg_union_right hdisj_p_c4
      (T.classDeg_pSet_singSet ha2 hab (i := p) (by omega) s₀).2
      (classDeg_union_right (T.pSet_disjoint (by omega))
        (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s₀).2
        (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s₀).2)
  have hdisj_ch0_s0 : Disjoint (E.chainClass 0) (T.singSet s₀) := by
    rw [hchain0]
    exact disjoint_union_left.2 ⟨T.pSet_disjoint_singSet _ _,
      disjoint_union_left.2 ⟨T.pSet_disjoint_singSet _ _, T.pSet_disjoint_singSet _ _⟩⟩
  have gs0_U : classDeg T.toGraph (T.singSet s₀) U = some 2 := by
    simpa [T.singEdge_irrefl] using classDeg_union_right hdisj_ch0_s0 gs0_ch0
      (T.classDeg_singSet_singSet ha2 hab s₀ s₀)
  -- Helper: whenever `0 < E.lp + E.t`, `classDeg {s₀} (E.chainClass 1) = some 0`!
  have gs0_ch1_zero : 0 < E.lp + E.t →
    classDeg T.toGraph (T.singSet s₀) (E.chainClass 1) = some 0 :=
    fun hK_pos ↦ by
      rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left]; congr 1
      by_cases hlp0 : E.lp = 0
      · obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
        have hspec := E.ht1_spec sq hsq
        have hch1_eq : E.chainClass 1 = T.pSet (E.c - 1) ∪ T.singSet sq := by
          simp [StandardEndData.chainClass_eq_ite, hlp0, hsq]
        rw [hch1_eq, degInto_union (T.pSet_disjoint_singSet _ _)]
        have hbal_M1 : T.sp s₀ (E.c - 1) = T.singEdge sq s₀ := by
          have hM1_q : T.pSet (E.c - 1) ∪ T.singSet sq ∈ colorPartition T.toGraph E.q := by
            rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp)
          have hs_q1 : T.singSet s₀ ∈ colorPartition T.toGraph (E.q - 1) := by
            rw [E.partition_q_pred]
            exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
              mem_image.2 ⟨s₀, mem_filter.2 ⟨mem_univ s₀, hs0_nq⟩, rfl⟩
          have hbal := isBalancedWrt_of_mem_succ
            (show T.pSet (E.c - 1) ∪ T.singSet sq ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
              rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hs_q1
          have he := eq_of_isBalancedWrt_of_subsets hbal subset_union_left subset_union_right
            (T.classDeg_pSet_singSet ha2 hab (i := E.c - 1) (by omega) s₀).1
            (T.classDeg_singSet_singSet ha2 hab sq s₀)
          cases b1 : T.sp s₀ (E.c - 1) <;> cases b2 : T.singEdge sq s₀ <;> simp [b1, b2] at he ⊢
        have hsp_c1 : T.sp s₀ (E.c - 1) = false := by
          cases b : T.sp s₀ (E.c - 1)
          · rfl
          · exfalso
            have hse := (hT.sing_full_of_two_pairs hmax (by omega : p ≠ E.c - 1) hsp_p b).2.2 sq
            rw [T.singEdge_symm, hse] at hbal_M1; rw [b] at hbal_M1; cases hbal_M1
        have hse_f : T.singEdge sq s₀ = false := hbal_M1.symm.trans hsp_c1
        have g1 := (classDeg_eq_some_iff.1
          (T.classDeg_pSet_singSet ha2 hab (i := E.c - 1) (by omega) s₀).2).2
          (.inr s₀) (mem_singleton_self _)
        have g2 := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₀ sq)).2
          (.inr s₀) (mem_singleton_self _)
        rw [T.singEdge_symm s₀ sq] at g2; simp [hsp_c1, hse_f] at g1 g2; omega
      · have h1_le : 1 ≤ E.lp := by omega
        have hch1_eq : E.chainClass 1 = T.c6 E.d E.c (E.lp - 1) := by
          simp [StandardEndData.chainClass_eq_ite, h1_le]
        rw [hch1_eq]; simp only [LRTemplate.c6_eq_union]
        have hsp_f : T.sp s₀ (E.d - 1 - (E.lp - 1)) = false ∧
            T.sp s₀ (E.c + (E.lp - 1)) = false ∧ T.sp s₀ (T.nP - 1 - (E.lp - 1)) = false :=
          E.sp_c6_eq_false hmax (by omega) s₀ hs0_nq
        have d1 : Disjoint (T.pSet (E.d - 1 - (E.lp - 1)))
            (T.pSet (E.c + (E.lp - 1)) ∪ T.pSet (T.nP - 1 - (E.lp - 1))) :=
          disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
        have g := classDeg_union_right d1
          (T.classDeg_pSet_singSet ha2 hab (i := E.d - 1 - (E.lp - 1)) (by omega) s₀).2
          (classDeg_union_right (T.pSet_disjoint (by omega))
            (T.classDeg_pSet_singSet ha2 hab (i := E.c + (E.lp - 1)) (by omega) s₀).2
            (T.classDeg_pSet_singSet ha2 hab (i := T.nP - 1 - (E.lp - 1)) (by omega) s₀).2)
        simpa [hsp_f.1, hsp_f.2.1, hsp_f.2.2] using
          (classDeg_eq_some_iff.1 g).2 (.inr s₀) (mem_singleton_self _)
  -- Split on `E.d = T.ell + 1` vs `E.d = T.ell + 2`!
  rcases hd12 with hd1 | hd2
  · -- **`E.d = T.ell + 1`** (`p = 0`): `0 < E.lp + E.t`, `E.chainClass 0` beats `{s₀}`!
    have hp0 : p = 0 := by dsimp [p]; omega
    have hp0' : E.d - 1 - T.ell = 0 := by omega
    rw [hp0'] at hsp_p hchain0 hsp_j0_succ
    rw [hp0] at hdisj_p_c4
    have hK_pos : 0 < E.lp + E.t := by omega
    have g0_ch0 : classDeg T.toGraph (T.pSet 0) (E.chainClass 0) = some ((T.intr 0).toNat + 2) := by
      rw [hchain0]
      exact classDeg_union_right hdisj_p_c4 (T.classDeg_pSet_self ha2 hab (i := 0) (by omega))
        (T.classDeg_P0_c4_zero ha2 hab hb).1
    have ga_ch0 : classDeg T.toGraph (T.pSet T.a) (E.chainClass 0) =
        some (1 + ((T.intr T.a).toNat + 1)) := by
      rw [hchain0]; simp only [LRTemplate.c4_eq_union]
      exact classDeg_union_right hdisj_p_c4 (T.classDeg_pSet_P0 ha2 hab hb (Or.inl rfl))
        (classDeg_union_right (T.pSet_disjoint (by omega))
          (T.classDeg_pSet_self ha2 hab (i := T.a) (by omega))
          (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl hb1.symm)))
    have gb_ch0 : classDeg T.toGraph (T.pSet T.b) (E.chainClass 0) =
        some (1 + (1 + (T.intr T.b).toNat)) := by
      rw [hchain0]; simp only [LRTemplate.c4_eq_union]
      exact classDeg_union_right hdisj_p_c4 (T.classDeg_pSet_P0 ha2 hab hb (Or.inr rfl))
        (classDeg_union_right (T.pSet_disjoint (by omega))
          (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr hb1.symm))
          (T.classDeg_pSet_self ha2 hab (i := T.b) (by omega)))
    have hi_ab_eq : T.intr T.a = T.intr T.b := by
      have hc4_m : T.c4 0 ∈ colorPartition T.toGraph (j₀ + 1) := by
        have := hsp_j0_succ.mem_right; rwa [show j₀ + 1 = E.q - T.ell by dsimp [j₀]; omega]
      have he := eq_of_isBalancedWrt_of_subsets
        (isBalancedWrt_of_mem_succ hc4_m (hch_mem_j0 0 (Nat.zero_le _)))
        subset_union_left subset_union_right ga_ch0 gb_ch0
      cases b1 : T.intr T.a <;> cases b2 : T.intr T.b <;> simp [b1, b2] at he ⊢
    have gc4_ch0 : classDeg T.toGraph (T.c4 0) (E.chainClass 0) =
      some ((T.intr T.a).toNat + 2) := by
      simp only [LRTemplate.c4_eq_union]
      exact classDeg_union_left (by convert ga_ch0 using 2; omega)
        (by convert gb_ch0 using 2; rw [hi_ab_eq]; omega)
    have g0_s0 : classDeg T.toGraph (T.pSet 0) (T.singSet s₀) = some 1 := by
      simpa [hsp_p] using (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s₀).1
    have gc4_s0 : classDeg T.toGraph (T.c4 0) (T.singSet s₀) = some 0 := by
      simp only [LRTemplate.c4_eq_union]
      exact classDeg_union_left
        (by simpa [hsp_a] using (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s₀).1)
        (by simpa [hsp_b] using (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s₀).1)
    have heq_i := (equal_opposite_deg_diff hT.isLR hj0_ge1 hj0_lt hsp_j0
      (by rw [show j₀ + 1 = E.q - T.ell by dsimp [j₀]; omega]; exact hsp_j0_succ)
      g0_ch0 g0_s0 gc4_ch0 gc4_s0).1
    have hi0 : T.intr 0 = false := by
      cases b0 : T.intr 0 <;> cases ba : T.intr T.a <;> simp [b0, ba] at heq_i ⊢
    have hia : T.intr T.a = true := by
      cases ba : T.intr T.a <;> simp [hi0, ba] at heq_i ⊢
    have gch0_U : classDeg T.toGraph (E.chainClass 0) U = some 3 := by
      rw [hchain0]
      refine classDeg_union_left ?_ ?_
      · simpa [hi0] using classDeg_union_right hdisj_ch0_s0 g0_ch0 g0_s0
      · simpa [hia] using classDeg_union_right hdisj_ch0_s0 gc4_ch0 gc4_s0
    have gch0_ch1 := (E.chainClass_consec hmax (m := 0) hK_pos).1
    have hstep_pos : 1 ≤ E.chainStepDeg 0 := E.chainStepDeg_pos 0
    have hU_ne_univ : U ≠ univ := fun e ↦ by
      obtain ⟨y, hy⟩ := E.chainClass_nonempty (m := 1) hK_pos
      rcases mem_union.1 (e ▸ mem_univ y) with h0 | hs
      · exact Finset.disjoint_left.1 (disjoint_of_mem_colorPartition (hch_mem_j0 0 (Nat.zero_le _))
          (hch_mem_j0 1 hK_pos) (fun h ↦ by
            have := E.chainClass_inj (Nat.zero_le _) hK_pos h; omega)) h0 hy
      · have hs_m : T.singSet s₀ ∈ colorPartition T.toGraph j₀ := by
          rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| hs₀_q
        exact Finset.disjoint_left.1 (disjoint_of_mem_colorPartition hs_m (hch_mem_j0 1 hK_pos)
          (fun h ↦ by
            have hc := congrArg Finset.card h; have h3 := E.card_chainClass_ge_three (m := 1) hK_pos
            rw [T.card_singSet] at hc; omega)) hs hy
    have hj0_ge2 : 2 ≤ j₀ := by
      rcases isSplitPair_dichotomy hT.isLR hj0_ge1 (by omega) hsp_j0 with
        ⟨_, hu, _⟩ | ⟨h2, _, _⟩
      · exact absurd hu hU_ne_univ
      · omega
    have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
    obtain ⟨_, _, _, hCr_j1, hπ_j1⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
      hj1_lt (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0)
    rw [Nat.add_sub_cancel, show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] at hπ_j1
    have hCr_j1' : splitClass hT.isLR (j₀ - 1) hj1_lt = U := by convert hCr_j1 using 2; omega
    have hU_mem_j1 : U ∈ colorPartition T.toGraph (j₀ - 1) := by
      rw [hπ_j1]; exact mem_insert_self _ _
    have hch1_mem_j1 : E.chainClass 1 ∈ colorPartition T.toGraph (j₀ - 1) := by
      rw [hπ_j1]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_,
        hch_mem_j0 1 hK_pos⟩⟩)
      · have hc := congrArg Finset.card e; have h3 := E.card_chainClass_ge_three (m := 1) hK_pos
        rw [T.card_singSet] at hc; omega
      · have := E.chainClass_inj hK_pos (Nat.zero_le _) e; omega
    have hU_ne_ch1 : U ≠ E.chainClass 1 := fun e ↦ by
      have hm : (.inr s₀ : LRVertex T) ∈ E.chainClass 1 :=
        e ▸ mem_union_right _ (mem_singleton_self _)
      simp only [StandardEndData.chainClass_eq_ite] at hm; split_ifs at hm with h1l
      · simp only [LRTemplate.c6_eq_union, LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair,
        mem_union] at hm
        rcases hm with h | h | h <;> (split_ifs at h <;> simp at h)
      · cases hsq : E.singQ with
        | none => simp [hsq] at hm
        | some sq =>
          simp only [hsq, mem_union] at hm
          rcases hm with hp | hs
          · simp [LRTemplate.pSet_eq_dite,
            LRTemplate.pairSet_eq_pair] at hp; split_ifs at hp <;> simp at hp
          · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
    have hu_U : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 1) hj1_lt) U := by
      rw [hCr_j1']
      exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gch0_U gs0_U (by decide)
    have hu_ch1 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 1) hj1_lt)
        (E.chainClass 1) := by
      rw [hCr_j1']
      exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gch0_ch1
        (gs0_ch1_zero hK_pos) (by omega)
    have hsp_j1 := (isSplitPair_of_two_unbalanced hT.isLR (by dsimp [j₀]; omega) hj1_lt
      hU_mem_j1 hch1_mem_j1 hU_ne_ch1 hu_U hu_ch1).1
    have hbad := (equal_opposite_deg_diff hT.isLR (by dsimp [j₀]; omega) hj1_lt hsp_j1
      (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0)
      gch0_U gch0_ch1 gs0_U (gs0_ch1_zero hK_pos)).1
    omega
  · -- **`E.d = T.ell + 2`** (`p = 1`)
    have hp1 : p = 1 := by dsimp [p]; omega
    have hp1' : E.d - 1 - T.ell = 1 := by omega
    rw [hp1'] at hsp_p hchain0 hsp_j0_succ
    rw [hp1] at hdisj_p_c4
    have hP0_j0 : T.pSet 0 ∈ colorPartition T.toGraph j₀ := by
      rw [hπ_j0]; exact mem_union_left _ <| mem_union_right _ <| mem_image.2 ⟨0,
        mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩, rfl⟩
    have hU_ne_univ : U ≠ univ := fun e ↦ by
      obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
      have hm : x0 ∈ U := e ▸ mem_univ x0
      rcases mem_union.1 hm with h0 | hs
      · exact Finset.disjoint_left.1 (disjoint_of_mem_colorPartition (hch_mem_j0 0 (Nat.zero_le _))
          hP0_j0 (fun h ↦ by
            have hc := congrArg Finset.card h; have h3 := E.card_chainClass_ge_three (m :=
              0) (Nat.zero_le _)
            rw [T.card_pSet (by omega)] at hc; omega)) h0 hx0
      · obtain ⟨β, rfl⟩ :=
        (T.mem_pSet_iff (by omega)).1 hx0; simp [LRTemplate.singSet_eq_singleton] at hs
    obtain ⟨hj0_ge2, _, hsame_U⟩ : 2 ≤ j₀ ∧ U ≠ univ ∧
        ∀ x ∈ U, ∀ y ∈ U, T.toGraph.degree x = T.toGraph.degree y := by
      rcases isSplitPair_dichotomy hT.isLR hj0_ge1 (by omega) hsp_j0 with
        ⟨_, hu, _⟩ | h
      · exact absurd hu hU_ne_univ
      · exact h
    have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
    obtain ⟨_, _, _, hCr_j1, hπ_j1⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
      hj1_lt (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0)
    rw [Nat.add_sub_cancel, show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] at hπ_j1
    have hCr_j1' : splitClass hT.isLR (j₀ - 1) hj1_lt = U := by convert hCr_j1 using 2; omega
    have hP0_j1 : T.pSet 0 ∈ colorPartition T.toGraph (j₀ - 1) := by
      rw [hπ_j1]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hP0_j0⟩⟩)
      · have hc := congrArg Finset.card e; rw [T.card_pSet (by omega), T.card_singSet] at hc; omega
      · have hc := congrArg Finset.card e; have h3 := E.card_chainClass_ge_three (m :=
        0) (Nat.zero_le _)
        rw [T.card_pSet (by omega)] at hc; omega
    have gch0_P0 : classDeg T.toGraph (E.chainClass 0) (T.pSet 0) = some 1 := by
      rw [hchain0]
      exact classDeg_union_left
        (T.classDeg_pSet_consec ha2 hab (i := 1) (j := 0) (by omega) (by omega) (Or.inr rfl))
        (T.classDeg_P0_c4_zero ha2 hab hb).2
    have hkc1_0 : T.k22Count 1 = 0 := by
      by_contra hne
      obtain ⟨j, hj⟩ := card_pos.1 (Nat.pos_of_ne_zero hne)
      obtain ⟨_, hk1⟩ := mem_filter.1 hj
      have := (hT.interior_of_k22_eq_true hmax (by decide) (by omega) hk1).2.1 s₀
      rw [hsp_p] at this; cases this
    have hk1a : T.k22 1 T.a = false := (T.k22Count_eq_zero_iff 1).1 hkc1_0 T.a
    have hk1b : T.k22 1 T.b = false := (T.k22Count_eq_zero_iff 1).1 hkc1_0 T.b
    by_cases hK : E.lp + E.t = 0
    · -- **`E.lp = 0, E.t = 0`**: `nP = 4, a = 2, b = 3`, `deg(U) = 3`, diff-`2` contradiction!
      have ha_eq2 : T.a = 2 := by omega
      have hb_eq3 : T.b = 3 := by omega
      have hnP4 : T.nP = 4 := by omega
      have g1_ch0 : classDeg T.toGraph (T.pSet 1) (E.chainClass 0) =
        some ((T.intr 1).toNat + 1) := by
        rw [hchain0]
        have g1 := T.classDeg_pSet_self ha2 hab (i := 1) (by omega)
        have ga := T.classDeg_pSet_consec ha2 hab (i := 1) (j :=
          T.a) (by omega) (by omega) (Or.inl (by omega))
        have gb := T.classDeg_pSet_k22 ha2 hab (i := 1) (j :=
          T.b) (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [hk1b, Bool.toNat_false, mul_zero] at gb
        have gc4 : classDeg T.toGraph (T.pSet 1) (T.c4 0) = some 1 := by
          simpa [LRTemplate.c4_eq_union] using
            classDeg_union_right (T.pSet_disjoint (by omega)) ga gb
        simpa using classDeg_union_right hdisj_p_c4 g1 gc4
      have ga_ch0 : classDeg T.toGraph (T.pSet T.a) (E.chainClass 0) =
          some (1 + ((T.intr T.a).toNat + 1)) := by
        rw [hchain0]; simp only [LRTemplate.c4_eq_union]
        exact classDeg_union_right hdisj_p_c4
          (T.classDeg_pSet_consec ha2 hab (i := T.a) (j :=
            1) (by omega) (by omega) (Or.inr (by omega)))
          (classDeg_union_right (T.pSet_disjoint (by omega))
            (T.classDeg_pSet_self ha2 hab (i := T.a) (by omega))
            (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl hb1.symm)))
      have gb_ch0 : classDeg T.toGraph (T.pSet T.b) (E.chainClass 0) =
          some (0 + (1 + (T.intr T.b).toNat)) := by
        rw [hchain0]; simp only [LRTemplate.c4_eq_union]
        have g1 := T.classDeg_pSet_k22 ha2 hab (i := T.b) (j :=
          1) (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [(T.k22_symm T.b 1).trans hk1b, Bool.toNat_false, mul_zero] at g1
        exact classDeg_union_right hdisj_p_c4 g1
          (classDeg_union_right (T.pSet_disjoint (by omega))
            (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr hb1.symm))
            (T.classDeg_pSet_self ha2 hab (i := T.b) (by omega)))
      have hc4_bal : T.intr T.a = false ∧ T.intr T.b = true := by
        have hc4_m : T.c4 0 ∈ colorPartition T.toGraph (j₀ + 1) := by
          have := hsp_j0_succ.mem_right; rwa [show j₀ + 1 = E.q - T.ell by dsimp [j₀]; omega]
        have he := eq_of_isBalancedWrt_of_subsets
          (isBalancedWrt_of_mem_succ hc4_m (hch_mem_j0 0 (Nat.zero_le _)))
          subset_union_left subset_union_right ga_ch0 gb_ch0
        cases b1 : T.intr T.a <;> cases b2 : T.intr T.b <;> simp [b1, b2] at he ⊢
      have gc4_ch0 : classDeg T.toGraph (T.c4 0) (E.chainClass 0) = some 2 := by
        simp only [LRTemplate.c4_eq_union]
        exact classDeg_union_left (by simpa [hc4_bal.1] using ga_ch0)
          (by simpa [hc4_bal.2] using gb_ch0)
      have g1_s0 : classDeg T.toGraph (T.pSet 1) (T.singSet s₀) = some 1 := by
        simpa [hsp_p] using (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s₀).1
      have gc4_s0 : classDeg T.toGraph (T.c4 0) (T.singSet s₀) = some 0 := by
        simp only [LRTemplate.c4_eq_union]
        exact classDeg_union_left
          (by simpa [hsp_a] using (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s₀).1)
          (by simpa [hsp_b] using (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s₀).1)
      have heq1 := (equal_opposite_deg_diff hT.isLR hj0_ge1 hj0_lt hsp_j0
        (by rw [show j₀ + 1 = E.q - T.ell by dsimp [j₀]; omega]; exact hsp_j0_succ)
        g1_ch0 g1_s0 gc4_ch0 gc4_s0).1
      have hi1 : T.intr 1 = false := by cases b : T.intr 1 <;> simp [b] at heq1 ⊢
      -- Any singleton `s ≠ s₀` has `sp s 1 = sp s 2 = sp s 3 = false` (else `deg(s) ≥ 6`)!
      have hsp_other_ch0 : ∀ s : Fin T.nS, s ≠ s₀ →
          T.sp s 1 = false ∧ T.sp s 2 = false ∧ T.sp s 3 = false := fun s hne ↦ by
        have hs_j0 : T.singSet s ∈ colorPartition T.toGraph j₀ := by
          rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
            mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s,
              fun e ↦ by have := (E.ht1_spec s e).1; omega⟩, rfl⟩
        have hbal : IsBalancedWrt T.toGraph (E.chainClass 0) (T.singSet s) := by
          by_contra hnb
          have hu :=
            (isBalancedWrt_or_isUnbalancedWrt
              (E.chainClass_nonempty (Nat.zero_le _)) _).resolve_left hnb
          have hm :=
            (((lem_work_backwards hT.isLR hT.hcard_gt1 hj0_lt).2 hj0_ge1 hsp_j0).1 _ hs_j0).1
              (by rwa [hCr_eq hj0_lt])
          rcases hm with e | e
          · have hc := congrArg Finset.card e; have h3 := E.card_chainClass_ge_three (m :=
            0) (Nat.zero_le _)
            rw [T.card_singSet] at hc; omega
          · exact hne (T.singSet_inj e)
        have e12 := eq_of_isBalancedWrt_of_subsets hbal (hchain0 ▸ subset_union_left)
          (hchain0 ▸ (subset_union_left.trans subset_union_right))
          (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s).1
          (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s).1
        have e23 := eq_of_isBalancedWrt_of_subsets hbal
          (hchain0 ▸ (subset_union_left.trans subset_union_right))
          (hchain0 ▸ (subset_union_right.trans subset_union_right))
          (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s).1
          (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s).1
        rw [ha_eq2] at e12 e23
        rw [hb_eq3] at e23
        cases b1 : T.sp s 1 <;> cases b2 : T.sp s 2 <;> cases b3 : T.sp s 3
        · exact ⟨rfl, rfl, rfl⟩
        · exfalso; simp [b2, b3] at e23
        · exfalso; simp [b1, b2] at e12
        · exfalso; simp [b1, b2] at e12
        · exfalso; simp [b1, b2] at e12
        · exfalso; simp [b1, b2] at e12
        · exfalso; simp [b2, b3] at e23
        · exfalso
          have hd := T.degree_sing_eq ha2 hab s
          have h3 : 3 ≤ T.singPairCount s := by
            have hsub : ({1, 2, 3} : Finset ℕ) ⊆ (range T.nP).filter (fun i ↦ T.sp s i) := by
              intro i hi; simp only [mem_insert, mem_singleton] at hi
              rcases hi with rfl | rfl | rfl <;> exact mem_filter.2 ⟨mem_range.2 (by omega),
                by assumption⟩
            simpa [LRTemplate.singPairCount_eq_card] using card_le_card hsub
          have := hmax (.inr s); omega
      have hspc1 : T.spCount 1 = 1 := by
        have f : univ.filter (fun s : Fin T.nS ↦ T.sp s 1) = {s₀} :=
          eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp_p⟩, fun s hs ↦ by
            by_contra hne; rw [mem_filter] at hs; rw [(hsp_other_ch0 s hne).1] at hs; simp at hs⟩
        simp only [LRTemplate.spCount_eq_card]; rw [f, card_singleton]
      have hdeg_U3 : ∀ x ∈ U, T.toGraph.degree x = 3 := by
        obtain ⟨x1, hx1⟩ := T.pSet_nonempty (m := 1) (by omega)
        have hd1 : T.toGraph.degree x1 = 3 := by
          rw [T.degree_of_mem_pSet ha2 hab hb (by omega) hx1]
          simp only [LRTemplate.pairDegVal_eq_sum]
          simp only [show 1 + 1 < T.nP by omega, ↓reduceIte,
            show 1 ≠ T.a by omega, show 1 ≠ T.b by omega, or_self, hi1, hkc1_0, hspc1]
          rfl
        exact fun x hx ↦
          (hsame_U x hx x1 (mem_union_left _ (hchain0 ▸ mem_union_left _ hx1))).trans hd1
      have hdeg_s0_3 : T.toGraph.degree (.inr s₀) = 3 :=
        hdeg_U3 (.inr s₀) (mem_union_right _ (mem_singleton_self _))
      have hsp_s0_0 : T.sp s₀ 0 = false := by
        cases b : T.sp s₀ 0
        · rfl
        · have := (hT.sing_full_of_two_pairs hmax (by decide : (0 : ℕ) ≠ 1) b hsp_p).1; omega
      have hss_s0_1 : T.singSingCount s₀ = 1 := by
        have hpc1 : T.singPairCount s₀ = 1 := by
          have f : (range T.nP).filter (fun i ↦ T.sp s₀ i) = {1} := by
            ext i; simp only [mem_filter, mem_range, mem_singleton]
            refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_p⟩⟩
            have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
            rcases this with rfl | rfl | rfl | rfl
            · rw [hsp_s0_0] at hs; cases hs
            · rfl
            · rw [← ha_eq2, hsp_a] at hs; cases hs
            · rw [← hb_eq3, hsp_b] at hs; cases hs
          simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
        have := T.degree_sing_eq ha2 hab s₀; omega
      obtain ⟨s', hs'_mem⟩ :=
        card_pos.1 (by simp only [LRTemplate.singSingCount_eq_card] at hss_s0_1; omega :
        0 < (univ.filter (fun s : Fin T.nS ↦ T.singEdge s₀ s)).card)
      have hse_s' : T.singEdge s₀ s' = true := (mem_filter.1 hs'_mem).2
      have hs'_ne : s' ≠ s₀ := fun e ↦ by rw [e, T.singEdge_irrefl] at hse_s'; cases hse_s'
      have hs'_j1 : T.singSet s' ∈ colorPartition T.toGraph (j₀ - 1) := by
        have hs'_j0 : T.singSet s' ∈ colorPartition T.toGraph j₀ := by
          rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
            mem_image.2 ⟨s', mem_filter.2 ⟨mem_univ s',
              fun e ↦ by have := (E.ht1_spec s' e).1; omega⟩, rfl⟩
        rw [hπ_j1]
        refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hs'_ne (T.singSet_inj e),
          mem_erase.2 ⟨fun e ↦ ?_, hs'_j0⟩⟩)
        have hc := congrArg Finset.card e; have h3 := E.card_chainClass_ge_three (m :=
          0) (Nat.zero_le _)
        rw [T.card_singSet] at hc; omega
      have gs0_P0 : classDeg T.toGraph (T.singSet s₀) (T.pSet 0) = some 0 := by
        simpa [hsp_s0_0] using (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s₀).2
      have gch0_s' : classDeg T.toGraph (E.chainClass 0) (T.singSet s') = some 0 := by
        obtain ⟨f1, f2, f3⟩ := hsp_other_ch0 s' hs'_ne
        rw [hchain0]; simp only [LRTemplate.c4_eq_union]
        exact classDeg_union_left
          (by simpa [f1] using (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s').1)
          (classDeg_union_left
            (by simpa [ha_eq2, f2] using (T.classDeg_pSet_singSet ha2 hab (i :=
              T.a) (by omega) s').1)
            (by simpa [hb_eq3, f3] using (T.classDeg_pSet_singSet ha2 hab (i :=
              T.b) (by omega) s').1))
      have gs0_s' : classDeg T.toGraph (T.singSet s₀) (T.singSet s') = some 1 := by
        simpa [hse_s'] using T.classDeg_singSet_singSet ha2 hab s₀ s'
      have hP0_ne_s' : T.pSet 0 ≠ T.singSet s' := fun e ↦ by
        have hc := congrArg Finset.card e; rw [T.card_pSet (by omega), T.card_singSet] at hc; omega
      have hu_P0 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 1) hj1_lt) (T.pSet 0) := by
        rw [hCr_j1']
        exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gch0_P0 gs0_P0
          (by decide)
      have hu_s' : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ -
        1) hj1_lt) (T.singSet s') := by
        rw [hCr_j1']
        exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gch0_s' gs0_s'
          (by decide)
      have hsp_j1 : IsSplitPair T.toGraph (j₀ - 1) (T.pSet 0) (T.singSet s') :=
        (isSplitPair_of_two_unbalanced hT.isLR (by dsimp [j₀]; omega) hj1_lt
          hP0_j1 hs'_j1 hP0_ne_s' hu_P0 hu_s').1
      -- Now at `j₀ - 2`, `P_0 ∪ {s'}` has `degInto U`: `3` on `P_0` vs `1` on `s'` (diff `2`!),
      -- impossible!
      have hP0s'_ne_univ : T.pSet 0 ∪ T.singSet s' ≠ univ := fun e ↦ by
        have hm : (.inr s₀ : LRVertex T) ∈ T.pSet 0 ∪ T.singSet s' := e ▸ mem_univ _
        rcases mem_union.1 hm with hp | hs
        · simp [LRTemplate.pSet_eq_dite,
          LRTemplate.pairSet_eq_pair] at hp; split_ifs at hp <;> simp at hp
        · exact hs'_ne (Sum.inr.inj (mem_singleton.1 hs)).symm
      have hj0_ge3 : 3 ≤ j₀ := by
        rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega)
          (by dsimp [j₀]; omega) hsp_j1 with
          ⟨_, hu, _⟩ | ⟨h2, _, _⟩
        · exact absurd hu hP0s'_ne_univ
        · omega
      have hj2_lt : (j₀ - 2) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
      obtain ⟨_, _, _, hCr_j2, hπ_j2⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
        hj2_lt (by simpa [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] using hsp_j1)
      rw [Nat.add_sub_cancel, show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] at hπ_j2
      have hCr_j2' : splitClass hT.isLR (j₀ - 2) hj2_lt = T.pSet 0 ∪ T.singSet s' := by
        convert hCr_j2 using 2; omega
      have hU_j2 : U ∈ colorPartition T.toGraph (j₀ - 2) := by
        have hU_j1 : U ∈ colorPartition T.toGraph (j₀ - 1) := by
          rw [hπ_j1]; exact mem_insert_self _ _
        rw [hπ_j2]
        refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hU_j1⟩⟩)
        · have hm : (.inr s₀ : LRVertex T) ∈ T.singSet s' :=
          e ▸ mem_union_right _ (mem_singleton_self _)
          exact hs'_ne (Sum.inr.inj (mem_singleton.1 hm)).symm
        · have hm : (.inr s₀ : LRVertex T) ∈ T.pSet 0 :=
          e ▸ mem_union_right _ (mem_singleton_self _)
          simp [LRTemplate.pSet_eq_dite,
            LRTemplate.pairSet_eq_pair] at hm; split_ifs at hm <;> simp at hm
      have gP0_U : classDeg T.toGraph (T.pSet 0) U = some 3 := by
        have gch : classDeg T.toGraph (T.pSet 0) (E.chainClass 0) = some 3 := by
          rw [hchain0]
          exact classDeg_union_right hdisj_p_c4
            (T.classDeg_pSet_consec ha2 hab (i := 0) (j := 1) (by omega) (by omega) (Or.inl rfl))
            (T.classDeg_P0_c4_zero ha2 hab hb).1
        have gs0 : classDeg T.toGraph (T.pSet 0) (T.singSet s₀) = some 0 := by
          simpa [hsp_s0_0] using (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s₀).1
        exact classDeg_union_right hdisj_ch0_s0 gch gs0
      have gs'_U : classDeg T.toGraph (T.singSet s') U = some 1 := by
        obtain ⟨f1, f2, f3⟩ := hsp_other_ch0 s' hs'_ne
        have gch : classDeg T.toGraph (T.singSet s') (E.chainClass 0) = some 0 := by
          rw [hchain0]
          have gc4 : classDeg T.toGraph (T.singSet s') (T.c4 0) = some 0 := by
            simpa [LRTemplate.c4_eq_union, ha_eq2, hb_eq3, f2, f3] using
              classDeg_union_right (T.pSet_disjoint (by omega))
                (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s').2
                (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s').2
          simpa [f1] using classDeg_union_right hdisj_p_c4
            (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s').2 gc4
        have gs0 : classDeg T.toGraph (T.singSet s') (T.singSet s₀) = some 1 := by
          simpa [(T.singEdge_symm s' s₀).trans hse_s'] using
            T.classDeg_singSet_singSet ha2 hab s' s₀
        exact classDeg_union_right hdisj_ch0_s0 gch gs0
      have hu_U2 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt) U := by
        rw [hCr_j2']
        exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gP0_U gs'_U
          (by decide)
      obtain ⟨_, _, A₂, B₂, hsp_j2_raw, hA2m, hB2m, hdisj_2, _, _, _⟩ :=
        splitClass_spec hT.isLR (i := j₀ - 3) (by dsimp [j₀]; omega)
      rw [show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega] at hsp_j2_raw hA2m hB2m
      have hunb2 := ((lem_work_backwards hT.isLR hT.hcard_gt1 hj2_lt).2
        (by dsimp [j₀]; omega) hsp_j2_raw).1
      have hU_in : U = A₂ ∨ U = B₂ := (hunb2 U hU_j2).1 hu_U2
      obtain ⟨B', hB'm, hsp_j2, hU_ne_B'⟩ :
          ∃ B', B' ∈ colorPartition T.toGraph (j₀ - 2) ∧
            IsSplitPair T.toGraph (j₀ - 2) U B' ∧ U ≠ B' := by
        rcases hU_in with rfl | rfl
        · exact ⟨B₂, hB2m, hsp_j2_raw, fun e ↦ Finset.disjoint_left.1 hdisj_2
            (nonempty_of_mem_colorPartition hA2m).choose_spec
            (e ▸ (nonempty_of_mem_colorPartition hA2m).choose_spec)⟩
        · exact ⟨A₂, hA2m, hsp_j2_raw.symm, fun e ↦ Finset.disjoint_left.1 hdisj_2
            (nonempty_of_mem_colorPartition hA2m).choose_spec
            (e.symm ▸ (nonempty_of_mem_colorPartition hA2m).choose_spec)⟩
      obtain ⟨_, dP0_B', fP0⟩ := isBalancedWrt_iff.1 (isBalancedWrt_of_mem_succ
        (by rw [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega]; exact hP0_j1) hB'm)
      have gP0_B' : classDeg T.toGraph (T.pSet 0) B' = some dP0_B' :=
        classDeg_eq_some_iff.2 ⟨T.pSet_nonempty (by omega), fP0⟩
      have gs'_B' : classDeg T.toGraph (T.singSet s') B' =
        some (degInto T.toGraph B' (.inr s')) := by
        rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left]
      have heq_diff := (equal_opposite_deg_diff hT.isLR (by dsimp [j₀]; omega) hj2_lt hsp_j2
        (by simpa [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] using hsp_j1)
        gP0_U gP0_B' gs'_U gs'_B').1
      -- `degInto B' (.inr s') = dP0_B' + 2`: check every `B' ∈ colorPartition (j₀ - 2)`!
      rw [hπ_j2] at hB'm
      rcases mem_insert.1 hB'm with rfl | hBe2
      · -- `B' = P_0 ∪ {s'}`: `dP0_B' = intr 0 + sp s' 0`, `degInto B' s' = 2 * sp s' 0`!
        obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
        have hd0 : dP0_B' = (T.intr 0).toNat + (T.sp s' 0).toNat := by
          rw [← fP0 x0 hx0, degInto_union (T.pSet_disjoint_singSet _ _),
            (classDeg_eq_some_iff.1 (T.classDeg_pSet_self ha2 hab (i := 0) (by omega))).2 x0 hx0,
            (classDeg_eq_some_iff.1
              (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s').1).2 x0 hx0]
        have hds' : degInto T.toGraph (T.pSet 0 ∪ T.singSet s') (.inr s') =
          2 * (T.sp s' 0).toNat := by
          rw [degInto_union (T.pSet_disjoint_singSet _ _),
            (classDeg_eq_some_iff.1
              (T.classDeg_pSet_singSet ha2 hab (i :=
                0) (by omega) s').2).2 (.inr s') (mem_singleton_self _),
            (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s' s')).2
              (.inr s') (mem_singleton_self _), T.singEdge_irrefl]
          simp
        cases b0 : T.intr 0 <;> cases bs : T.sp s' 0 <;> simp [b0, bs] at hd0 hds' <;> omega
      · have hB1 := (mem_erase.1 (mem_erase.1 hBe2).2).2
        rw [hπ_j1] at hB1
        rcases mem_insert.1 hB1 with rfl | hBe1
        · exact hU_ne_B' rfl
        · have hB0 := (mem_erase.1 (mem_erase.1 hBe1).2).2
          rw [hπ_j0] at hB0
          simp only [mem_union] at hB0
          rcases hB0 with ((hSing | hCh) | hP) | hMt
          · obtain ⟨u, _, rfl⟩ := mem_image.1 hSing
            have := degInto_le_card (G := T.toGraph) (T.singSet u) (.inr s')
            rw [T.card_singSet] at this; omega
          · obtain ⟨k, hk, rfl⟩ := mem_image.1 hCh; rw [mem_Iic] at hk
            have hk0 : k = 0 := by omega
            exact (mem_erase.1 (mem_erase.1 hBe1).2).1 (hk0 ▸ rfl)
          · obtain ⟨i, hi_f, rfl⟩ := mem_image.1 hP
            obtain ⟨hi_lt, hcond⟩ := mem_filter.1 hi_f; rw [mem_range] at hi_lt
            have hi0 : i = 0 := by omega
            exact (mem_erase.1 (mem_erase.1 hBe2).2).1 (hi0 ▸ rfl)
          · simp only [StandardEndData.mt_eq_cases] at hMt
            cases hsq : E.singQ with
            | none => simp [hsq] at hMt
            | some sq => have := (E.ht1_spec sq hsq).1; omega
    · -- **`0 < E.lp + E.t` and `E.d = T.ell + 2`**:
      have hK_pos : 0 < E.lp + E.t := by omega
      have hch1_j1 : E.chainClass 1 ∈ colorPartition T.toGraph (j₀ - 1) := by
        rw [hπ_j1]
        refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_,
          hch_mem_j0 1 hK_pos⟩⟩)
        · have hc := congrArg Finset.card e; have h3 := E.card_chainClass_ge_three (m := 1) hK_pos
          rw [T.card_singSet] at hc; omega
        · have := E.chainClass_inj hK_pos (Nat.zero_le _) e; omega
      have gch0_ch1 := (E.chainClass_consec hmax (m := 0) hK_pos).1
      have hstep_pos : 1 ≤ E.chainStepDeg 0 := E.chainStepDeg_pos 0
      have hP0_ne_ch1 : T.pSet 0 ≠ E.chainClass 1 := fun e ↦ by
        have hc := congrArg Finset.card e; have h3 := E.card_chainClass_ge_three (m := 1) hK_pos
        rw [T.card_pSet (by omega)] at hc; omega
      cases hsp0 : T.sp s₀ 0
      · -- `sp s₀ 0 = false`: `E.chainClass 0` beats `{s₀}` on BOTH `P_0` and `E.chainClass 1`!
        have gs0_P0 : classDeg T.toGraph (T.singSet s₀) (T.pSet 0) = some 0 := by
          simpa [hsp0] using (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s₀).2
        have hu_P0 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 1) hj1_lt) (T.pSet 0) := by
          rw [hCr_j1']
          exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gch0_P0 gs0_P0
            (by decide)
        have hu_ch1 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ -
          1) hj1_lt) (E.chainClass 1) := by
          rw [hCr_j1']
          exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gch0_ch1
            (gs0_ch1_zero hK_pos) (by omega)
        have hsp_j1 := (isSplitPair_of_two_unbalanced hT.isLR (by dsimp [j₀]; omega) hj1_lt
          hP0_j1 hch1_j1 hP0_ne_ch1 hu_P0 hu_ch1).1
        have hbad := (equal_opposite_deg_diff hT.isLR (by dsimp [j₀]; omega) hj1_lt hsp_j1
          (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0)
          gch0_P0 gch0_ch1 gs0_P0 (gs0_ch1_zero hK_pos)).1
        omega
      · exact lem_l12_singleton_adj_Pdl_d2_sp0_true E hmax hd2 hb1 hs0_nq hsp_j0 hsp_p hsp0 hK_pos
          hj0_ge2 hsame_U hj1_lt hCr_j1' hπ_j1 hP0_j1 hch1_j1 hP0_ne_ch1 hdisj_ch0_s0 hdisj_p_c4
          gch0_P0 gch0_ch1 hstep_pos (gs0_ch1_zero hK_pos) gs0_U

end DGT3

end Papers.arxiv_2510_20802
