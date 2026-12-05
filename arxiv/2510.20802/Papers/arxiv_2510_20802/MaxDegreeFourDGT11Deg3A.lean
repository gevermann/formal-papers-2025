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


public import Papers.arxiv_2510_20802.MaxDegreeFourDGT11Deg4S3

/-!
# Section 5 Case `d ∈ {ℓ + 1, ℓ + 2}`, Lemma 5.11 `deg = 3` Helper & Subcase A2

This module provides the chain-case helper and refutation of Subcase A2 (`intr (a + 1) = false`)
for the `deg(D₀) = 3` branch of **Lemma 5.11** (`lem:Pa+1sing`, `main.tex:1314-1345`).
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DGT11Deg3A

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

theorem not_mem_pSet_inr_11 (T : LRTemplate) (s : Fin T.nS) (k : ℕ) :
    (.inr s : LRVertex T) ∉ T.pSet k := fun h ↦ by
  simp only [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at h
  split_ifs at h <;> simp at h


include hmax in
/-- Helper for Lemma 5.11 `deg = 3` (both Subcase A1 and Subcase A2): if `0 < E.lp + E.t`,
`E.d = T.ell + 2`, `T.b = T.a + 2`, `U = E.chainClass 0 ∪ P_0` has `deg = 4`,
`IsSplitPair (r + 1) U (E.chainClass 1)`, `D_part` is a `colorPartition r` class with `deg = 3`,
`classDeg U D_part = some 1`, and `D_part` is closed inside `U ∪ D_part ∪ W` (with `W` containing
no pairs and no `sq`, and no vertex of `W` adjacent to `sq`), then `E.lp = 0, E.t = 1`, and in
`M1 = P_2 ∪ {sq}` either Layout 1B holds (`sp sq 3 = true`) or Layout 1A with `sp sq 2 = true`. -/
theorem l12_Pa1_deg3_chain_cases (hd2 : E.d = T.ell + 2) (hb2 : T.b = T.a + 2)
    (hK_pos : 0 < E.lp + E.t)
    {r : ℕ} (hr1 : 1 ≤ r) (hr_lt : r + 1 < Fintype.card (LRVertex T))
    {D_part W : Finset (LRVertex T)} {s₀ : Fin T.nS}
    (hs0_in_D : (.inr s₀ : LRVertex T) ∈ D_part) (hs0_nq : E.singQ ≠ some s₀)
    (hsp_U1 : IsSplitPair T.toGraph (r + 1) (E.chainClass 0 ∪ T.pSet 0) (E.chainClass 1))
    (hU_deg4 : ∀ x ∈ E.chainClass 0 ∪ T.pSet 0, T.toGraph.degree x = 4)
    (hD_deg3 : ∀ v ∈ D_part, T.toGraph.degree v = 3)
    (hU_Dpart : classDeg T.toGraph (E.chainClass 0 ∪ T.pSet 0) D_part = some 1)
    (hU_cl_step : ∀ x ∈ E.chainClass 0 ∪ T.pSet 0,
      degInto T.toGraph ((E.chainClass 0 ∪ T.pSet 0) ∪ D_part ∪ E.chainClass 1) x = 4)
    (hD_cl : ∀ v ∈ D_part,
      degInto T.toGraph ((E.chainClass 0 ∪ T.pSet 0) ∪ D_part ∪ W) v = 3)
    (hDpart_mem : D_part ∈ colorPartition T.toGraph r)
    (hch_mem_r : ∀ k ≤ E.lp + E.t, 2 ≤ k → E.chainClass k ∈ colorPartition T.toGraph r)
    (hsing_mem_r : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∉ D_part ∪ W → E.singQ ≠ some s →
      T.singSet s ∈ colorPartition T.toGraph r)
    (hDW_no_sq : ∀ sq : Fin T.nS, E.singQ = some sq → (.inr sq : LRVertex T) ∉ D_part ∪ W)
    (hDW_no_sq_edge : ∀ sq : Fin T.nS, E.singQ = some sq → ∀ s : Fin T.nS,
      (.inr s : LRVertex T) ∈ D_part ∪ W → T.singEdge sq s = false)
    (hD_only_Pa1 : ∀ v ∈ D_part, ∀ i < T.nP, v ∈ T.pSet i → i = T.a + 1)
    (hW_no_pair : ∀ v ∈ W, ∀ i < T.nP, v ∉ T.pSet i)
    (hPa1_sub : T.pSet (T.a + 1) ⊆ D_part)
    (hsp_s1_0 : ∃ s₁ : Fin T.nS, (.inr s₁ : LRVertex T) ∈ D_part ∧
      s₁ ≠ s₀ ∧ T.sp s₁ 0 = true) :
    E.lp = 0 ∧ E.t = 1 ∧ ∃ sq : Fin T.nS, E.singQ = some sq ∧
      (∀ y ∈ T.pSet 2 ∪ T.singSet sq, T.toGraph.degree y = 4) ∧
      ((T.sp sq 3 = false ∧ T.sp sq 2 = true ∧ T.sp sq 5 = true ∧ T.k22 2 5 = false ∧
        ∀ s : Fin T.nS, T.singEdge sq s = false) ∨
       (T.sp sq 3 = true ∧ T.sp sq 1 = true ∧ T.sp sq 5 = false ∧ T.k22 2 5 = true ∧
        ∀ s : Fin T.nS, T.singEdge sq s = false)) := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, _, hchain0, _, _, _⟩ := E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let U := E.chainClass 0 ∪ T.pSet 0
  have hU_no_sing : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∉ U := fun s hm ↦ by
    simp only [U, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr_11, or_self] at hm
  obtain ⟨hUm, hch1m, hdisj_U1, hCr, _⟩ :=
    splitClass_eq_union_of_isSplitPair hT.isLR hr_lt hsp_U1
  have hCr_r : splitClass hT.isLR r hr_lt = U ∪ E.chainClass 1 := by
    simpa only [Nat.add_sub_cancel] using hCr
  have hU1_mem_r : U ∪ E.chainClass 1 ∈ colorPartition T.toGraph r :=
    hCr_r ▸ (splitClass_spec hT.isLR hr_lt).1
  have hU1_ne_univ : U ∪ E.chainClass 1 ≠ univ := fun e ↦ by
    have hm : (.inr s₀ : LRVertex T) ∈ U ∪ E.chainClass 1 := e ▸ mem_univ _
    rcases mem_union.1 hm with hU | h1
    · exact hU_no_sing s₀ hU
    · by_cases h1l : 1 ≤ E.lp
      · rw [show E.chainClass 1 = T.c6 E.d E.c (E.lp - 1) by
          simp [StandardEndData.chainClass_eq_ite, h1l]] at h1
        simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr_11, or_self] at h1
      · obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
        rw [show E.chainClass 1 = T.pSet (E.c - 1) ∪ T.singSet sq by
          simp [StandardEndData.chainClass_eq_ite, h1l, hsq]] at h1
        rcases mem_union.1 h1 with hp | hs
        · exact not_mem_pSet_inr_11 T s₀ _ hp
        · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
  have hdeg_ch1 : ∀ y ∈ E.chainClass 1, T.toGraph.degree y = 4 := by
    rcases isSplitPair_dichotomy hT.isLR (by omega) hr_lt hsp_U1 with
      ⟨_, huniv, _⟩ | ⟨_, _, hsame⟩
    · exact absurd huniv hU1_ne_univ
    · obtain ⟨u₀, hu₀⟩ := nonempty_of_mem_colorPartition hUm
      exact fun y hy ↦ (hsame y (mem_union_right _ hy) u₀ (mem_union_left _ hu₀)).trans
        (hU_deg4 u₀ hu₀)
  rcases E.chainClass1_deg4_cases hmax hK_pos hdeg_ch1 with
    ⟨hlp0, ht1⟩ | ⟨hlp1, ht1, sq, hsq, hsp_sqc, _, _, _, _⟩
  · -- **`E.lp = 0, E.t = 1`**: `T.ell = 0, E.d = 2, E.c = 3, T.a = 3, T.b = 5, T.nP = 6`.
    obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
    have hspec := E.ht1_spec sq hsq
    have hnP6 : T.nP = 6 := by omega
    have ha3 : T.a = 3 := by omega
    have hb5 : T.b = 5 := by omega
    have hc3 : E.c = 3 := by omega
    let M1 := T.pSet 2 ∪ T.singSet sq
    have hch1_eq : E.chainClass 1 = M1 := by
      simp [StandardEndData.chainClass_eq_ite, hlp0, show E.c - 1 = 2 by omega, hsq, M1]
    have hM1_deg4 : ∀ y ∈ M1, T.toGraph.degree y = 4 := fun y hy ↦ hdeg_ch1 y (hch1_eq ▸ hy)
    have hsp_sq_3_or : T.sp sq 3 = false ∨ T.sp sq 3 = true := by cases T.sp sq 3 <;> simp
    rcases hsp_sq_3_or with hsp_sq3 | hsp_sq3
    · -- Layout 1A (`T.sp sq 3 = false`):
      have hsp_sq5 : T.sp sq 5 = true := by
        have h := hspec.2.2.2.2.2.1; rw [show T.nP - 1 = 5 by omega, hc3, hsp_sq3] at h; exact h
      have hsp_sq1 : T.sp sq 1 = false := by
        have h := hspec.2.2.2.2.2.2.1; rw [show E.d - 1 = 1 by omega, hc3, hsp_sq3] at h; exact h
      have hk25 : T.k22 2 5 = false := by
        have h := hspec.2.2.2.2.1
        rw [show E.c - 1 = 2 by omega, show T.nP - 1 = 5 by omega, hc3, hsp_sq3] at h; exact h
      have hsp_sq4 : T.sp sq 4 = false := by
        cases b : T.sp sq 4
        · rfl
        · exfalso
          obtain ⟨x4, hx4⟩ := T.pSet_nonempty (m := 4) (by omega)
          have h4m : x4 ∈ D_part := hPa1_sub (by simpa [ha3] using hx4)
          have hcl := (adj_mem_and_degInto_zero_of_degInto_eq_degree
            ((hD_cl x4 h4m).trans (hD_deg3 x4 h4m).symm)).1 (.inr sq)
          have hadj : T.toGraph.Adj x4 (.inr sq) := by
            obtain ⟨β, rfl⟩ := (T.mem_pSet_iff (by omega)).1 hx4
            rw [T.toGraph_adj_iff ha2 hab]; simp only [LRTemplate.adjBool_eq_match]
            simpa [LRTemplate.sp_eq_dite, show 4 < T.nP by omega] using b
          rcases mem_union.1 (hcl hadj) with hUD | hW'
          · rcases mem_union.1 hUD with hU' | hD'
            · exact hU_no_sing sq hU'
            · exact hDW_no_sq sq hsq (mem_union_left _ hD')
          · exact hDW_no_sq sq hsq (mem_union_right _ hW')
      have hsp_sq0 : T.sp sq 0 = false := by
        cases b : T.sp sq 0
        · rfl
        · exfalso
          obtain ⟨s₁, hs1_in, _, hs1_0⟩ := hsp_s1_0
          have hne_sq1 : sq ≠ s₁ := fun e ↦ hDW_no_sq sq hsq (mem_union_left _ (e ▸ hs1_in))
          have hspc0 : 2 ≤ T.spCount 0 := by
            have hsub : ({sq, s₁} : Finset (Fin T.nS)) ⊆ univ.filter (fun s ↦ T.sp s 0) := by
              intro s hs; simp only [mem_insert, mem_singleton] at hs
              rcases hs with rfl | rfl <;> exact mem_filter.2 ⟨mem_univ _, by assumption⟩
            have hle := card_le_card hsub; rw [card_pair hne_sq1] at hle; exact hle
          obtain ⟨x₀, hx₀⟩ := T.pSet_nonempty (m := 0) (by omega)
          have hd0 := (hU_deg4 x₀ (mem_union_right _ hx₀)).symm.trans
            (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₀)
          simp only [LRTemplate.pairDegVal_eq_sum] at hd0
          simp only [Nat.lt_irrefl, show 0 + 1 < T.nP by omega, ↓reduceIte] at hd0; omega
      cases hsp_sq2 : T.sp sq 2
      · -- `sp sq 2 = false` → `singSingCount sq = 2` (`t₁ ≠ t₂`) → 3 unbalanced classes!
        exfalso
        have hspc_sq1 : T.singPairCount sq = 1 := by
          have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {5} := by
            ext i; simp only [mem_filter, mem_range, mem_singleton]
            refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_sq5⟩⟩
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
              rfl | rfl | rfl | rfl | rfl | rfl
            · rw [hsp_sq0] at hs; cases hs
            · rw [hsp_sq1] at hs; cases hs
            · rw [hsp_sq2] at hs; cases hs
            · rw [hsp_sq3] at hs; cases hs
            · rw [hsp_sq4] at hs; cases hs
            · rfl
          simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
        have hss_sq2 : T.singSingCount sq = 2 := by
          have h1 := T.degree_sing_eq ha2 hab sq
          have h2 := hM1_deg4 (.inr sq) (mem_union_right _ (mem_singleton_self _)); omega
        obtain ⟨t₁, t₂, ht₁, ht₂, ht12⟩ := one_lt_card_iff.1 (by
          simp only [LRTemplate.singSingCount_eq_card] at hss_sq2; omega :
          1 < (univ.filter (fun s : Fin T.nS ↦ T.singEdge sq s)).card)
        have hse1 : T.singEdge sq t₁ = true := (mem_filter.1 ht₁).2
        have hse2 : T.singEdge sq t₂ = true := (mem_filter.1 ht₂).2
        have ht_ok : ∀ t, T.singEdge sq t = true →
            t ≠ sq ∧ (.inr t : LRVertex T) ∉ D_part ∪ W := fun t hse ↦
          ⟨fun e ↦ (by rw [e, T.singEdge_irrefl] at hse; cases hse),
           fun hm ↦ (by rw [hDW_no_sq_edge sq hsq t hm] at hse; cases hse)⟩
        have ht_mem : ∀ t, T.singEdge sq t = true → T.singSet t ∈ colorPartition T.toGraph r :=
          fun t hse ↦ hsing_mem_r t (ht_ok t hse).2
            (fun e ↦ (ht_ok t hse).1 (Option.some.inj (hsq.symm.trans e)).symm)
        obtain ⟨u₀, hu₀⟩ := nonempty_of_mem_colorPartition hUm
        have hsq_M1 : (.inr sq : LRVertex T) ∈ E.chainClass 1 :=
          hch1_eq ▸ mem_union_right _ (mem_singleton_self _)
        have hu_Dpart : IsUnbalancedWrt T.toGraph (splitClass hT.isLR r hr_lt) D_part := by
          rw [hCr_r, isUnbalancedWrt_iff]
          refine ⟨u₀, mem_union_left _ hu₀, .inr sq, mem_union_right _ hsq_M1, ?_⟩
          rw [(classDeg_eq_some_iff.1 hU_Dpart).2 u₀ hu₀]
          have h0 : degInto T.toGraph D_part (.inr sq) = 0 := by
            refine degInto_eq_zero_iff.2 fun w hw hadj ↦ ?_
            have hcl := (adj_mem_and_degInto_zero_of_degInto_eq_degree
              ((hD_cl w hw).trans (hD_deg3 w hw).symm)).1 (.inr sq) hadj.symm
            rcases mem_union.1 hcl with hUD | hW'
            · rcases mem_union.1 hUD with hU' | hD'
              · exact hU_no_sing sq hU'
              · exact hDW_no_sq sq hsq (mem_union_left _ hD')
            · exact hDW_no_sq sq hsq (mem_union_right _ hW')
          omega
        have hu_t : ∀ t, T.singEdge sq t = true →
            IsUnbalancedWrt T.toGraph (splitClass hT.isLR r hr_lt) (T.singSet t) := fun t hse ↦ by
          rw [hCr_r, isUnbalancedWrt_iff]
          refine ⟨u₀, mem_union_left _ hu₀, .inr sq, mem_union_right _ hsq_M1, ?_⟩
          have hu0_0 : degInto T.toGraph (T.singSet t) u₀ = 0 :=
            (adj_mem_and_degInto_zero_of_degInto_eq_degree
              ((hU_cl_step u₀ hu₀).trans (hU_deg4 u₀ hu₀).symm)).2 (T.singSet t)
              (disjoint_singleton_right.2 fun hm ↦ by
                rcases mem_union.1 hm with hUD | h1
                · rcases mem_union.1 hUD with hU' | hD'
                  · exact hU_no_sing t hU'
                  · exact (ht_ok t hse).2 (mem_union_left _ hD')
                · rw [hch1_eq] at h1
                  rcases mem_union.1 h1 with hp | hs
                  · exact not_mem_pSet_inr_11 T t _ hp
                  · exact (ht_ok t hse).1 (Sum.inr.inj (mem_singleton.1 hs)))
          have hsq_1 : degInto T.toGraph (T.singSet t) (.inr sq) = 1 := by
            simpa [hse] using (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab sq t)).2
              (.inr sq) (mem_singleton_self _)
          omega
        exact not_three_unbalanced hT.isLR (by omega) hr_lt hDpart_mem
          (ht_mem t₁ hse1) (ht_mem t₂ hse2)
          (fun e ↦ (ht_ok t₁ hse1).2 (mem_union_left _ (by rw [e]; exact mem_singleton_self _)))
          (fun e ↦ (ht_ok t₂ hse2).2 (mem_union_left _ (by rw [e]; exact mem_singleton_self _)))
          (fun e ↦ ht12 (T.singSet_inj e)) hu_Dpart (hu_t t₁ hse1) (hu_t t₂ hse2)
      · -- `sp sq 2 = true`: Layout 1A complete!
        obtain ⟨_, _, hse_sq0⟩ :=
          hT.sing_full_of_two_pairs hmax (by decide : (2 : ℕ) ≠ 5) hsp_sq2 hsp_sq5
        exact ⟨hlp0, ht1, sq, hsq, hM1_deg4, Or.inl ⟨hsp_sq3, hsp_sq2, hsp_sq5, hk25, hse_sq0⟩⟩
    · -- Layout 1B (`T.sp sq 3 = true`):
      have hsp_sq1 : T.sp sq 1 = true := by
        have h := hspec.2.2.2.2.2.2.1; rw [show E.d - 1 = 1 by omega, hc3, hsp_sq3] at h; exact h
      have hsp_sq5 : T.sp sq 5 = false := by
        have h := hspec.2.2.2.2.2.1; rw [show T.nP - 1 = 5 by omega, hc3, hsp_sq3] at h; exact h
      have hk25 : T.k22 2 5 = true := by
        have h := hspec.2.2.2.2.1
        rw [show E.c - 1 = 2 by omega, show T.nP - 1 = 5 by omega, hc3, hsp_sq3] at h; exact h
      obtain ⟨_, _, hse_sq0⟩ :=
        hT.sing_full_of_two_pairs hmax (by decide : (1 : ℕ) ≠ 3) hsp_sq1 hsp_sq3
      exact ⟨hlp0, ht1, sq, hsq, hM1_deg4, Or.inr ⟨hsp_sq3, hsp_sq1, hsp_sq5, hk25, hse_sq0⟩⟩
  · -- **`E.lp = 1, E.t = 1, Layout 1B`**: 3 unbalanced classes (`D_part, U ∪ ch1, M1`)!
    exfalso
    let M1 := T.pSet (E.c - 1) ∪ T.singSet sq
    have hch1_c60 : E.chainClass 1 = T.c6 E.d E.c 0 := by
      simp [StandardEndData.chainClass_eq_ite, hlp1]
    have hch2_M1 : E.chainClass 2 = M1 := by simp [StandardEndData.chainClass_eq_ite, hlp1, hsq, M1]
    have hM1_r : M1 ∈ colorPartition T.toGraph r := hch2_M1 ▸ hch_mem_r 2 (by omega) le_rfl
    have gM1_ch1 : classDeg T.toGraph M1 (E.chainClass 1) = some 4 := by
      have g := (E.ht1_spec sq hsq).2.2.2.2.2.2.2.2.2.1; rw [← hch1_c60] at g
      simpa [M1, hsp_sqc] using g
    have gch1_M1 : classDeg T.toGraph (E.chainClass 1) M1 = some 2 := by
      have h := (E.chainClass_consec hmax (m := 1) (by omega)).1
      rw [hch2_M1] at h
      have hstep : E.chainStepDeg 1 = 2 := by
        simp only [StandardEndData.chainStepDeg_eq_ite]
        simp only [show ¬ (1 < E.lp) by omega, ↓reduceIte, hsq, hsp_sqc, Bool.toNat_true]
      rwa [hstep] at h
    have gch1_D : classDeg T.toGraph (E.chainClass 1) D_part = some 0 :=
      classDeg_eq_some_iff.2 ⟨E.chainClass_nonempty hK_pos, fun y hy ↦
        degInto_eq_zero_iff.2 fun w hw hadj ↦ by
          have hcl := (adj_mem_and_degInto_zero_of_degInto_eq_degree
            ((hD_cl w hw).trans (hD_deg3 w hw).symm)).1 y hadj.symm
          have hy6 : y ∈ T.c6 E.d E.c 0 := hch1_c60 ▸ hy
          have hpair : ∃ i < T.nP, i ∈ ({E.d - 1, E.c, T.nP - 1} : Finset ℕ) ∧ y ∈ T.pSet i := by
            simp only [LRTemplate.c6_eq_union] at hy6; simp only [mem_union] at hy6
            rcases hy6 with h1 | h2 | h3
            · exact ⟨E.d - 1, by omega, by simp, h1⟩
            · exact ⟨E.c, by omega, by simp, h2⟩
            · exact ⟨T.nP - 1, by omega, by simp, h3⟩
          obtain ⟨i, hi, hi_mem, hyi⟩ := hpair
          rcases mem_union.1 hcl with hUD | hW'
          · rcases mem_union.1 hUD with hU' | hD'
            · exact Finset.disjoint_left.1 hdisj_U1 hU' hy
            · have hi_a1 := hD_only_Pa1 y hD' i hi hyi
              simp only [mem_insert, mem_singleton] at hi_mem; omega
          · exact hW_no_pair y hW' i hi hyi⟩
    have gU_U1 : classDeg T.toGraph U (U ∪ E.chainClass 1) = some 3 := by
      refine classDeg_eq_some_iff.2 ⟨nonempty_of_mem_colorPartition hUm, fun x hx ↦ ?_⟩
      have hdisj_UD : Disjoint U D_part :=
        disjoint_of_mem_colorPartition hU1_mem_r hDpart_mem (fun e ↦ by
          have hm : (.inr s₀ : LRVertex T) ∈ U ∪ E.chainClass 1 := e ▸ hs0_in_D
          rcases mem_union.1 hm with hU' | h1
          · exact hU_no_sing s₀ hU'
          · rw [hch1_c60] at h1
            simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr_11, or_self] at h1)
          |> Disjoint.mono_left subset_union_left
      have hdisj_U1_D : Disjoint (U ∪ E.chainClass 1) D_part :=
        disjoint_of_mem_colorPartition hU1_mem_r hDpart_mem (fun e ↦ by
          have hm : (.inr s₀ : LRVertex T) ∈ U ∪ E.chainClass 1 := e ▸ hs0_in_D
          rcases mem_union.1 hm with hU' | h1
          · exact hU_no_sing s₀ hU'
          · rw [hch1_c60] at h1
            simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr_11, or_self] at h1)
      have h4 := hU_cl_step x hx
      rw [union_right_comm U D_part (E.chainClass 1),
        degInto_union hdisj_U1_D, (classDeg_eq_some_iff.1 hU_Dpart).2 x hx] at h4
      omega
    have gU_M1 : classDeg T.toGraph U M1 = some 0 :=
      classDeg_eq_some_iff.2 ⟨nonempty_of_mem_colorPartition hUm, fun x hx ↦
        (adj_mem_and_degInto_zero_of_degInto_eq_degree
          ((hU_cl_step x hx).trans (hU_deg4 x hx).symm)).2 M1
          (disjoint_union_left.2 ⟨disjoint_union_left.2
            ⟨(disjoint_of_mem_colorPartition hU1_mem_r hM1_r (fun e ↦ by
                have hc := congrArg Finset.card e
                rw [card_union_of_disjoint hdisj_U1,
                  card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
                  T.card_pSet (by omega), T.card_singSet] at hc
                have h1 := E.card_chainClass_ge_three (m := 1) hK_pos
                have h0 := (E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)).trans
                  (card_le_card (subset_union_left : E.chainClass 0 ⊆ U)); omega)).mono_left
              subset_union_left,
             disjoint_of_mem_colorPartition hDpart_mem hM1_r (fun e ↦
               hDW_no_sq sq hsq (mem_union_left _
                 (by rw [e]; exact mem_union_right _ (mem_singleton_self _))))⟩,
            (disjoint_of_mem_colorPartition hU1_mem_r hM1_r (fun e ↦ by
              have hc := congrArg Finset.card e
              rw [card_union_of_disjoint hdisj_U1,
                card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
                T.card_pSet (by omega), T.card_singSet] at hc
              have h1 := E.card_chainClass_ge_three (m := 1) hK_pos
              have h0 := (E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)).trans
                (card_le_card (subset_union_left : E.chainClass 0 ⊆ U)); omega)).mono_left
              subset_union_right⟩)⟩
    have gch1_U1 : classDeg T.toGraph (E.chainClass 1) (U ∪ E.chainClass 1) = some 2 := by
      refine classDeg_eq_some_iff.2 ⟨E.chainClass_nonempty hK_pos, fun y hy ↦ ?_⟩
      have hdisj_U1_M1 : Disjoint (U ∪ E.chainClass 1) M1 :=
        disjoint_of_mem_colorPartition hU1_mem_r hM1_r (fun e ↦ by
          have hc := congrArg Finset.card e
          rw [card_union_of_disjoint hdisj_U1,
            card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
            T.card_pSet (by omega), T.card_singSet] at hc
          have h1 := E.card_chainClass_ge_three (m := 1) hK_pos
          have h0 := (E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)).trans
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
    have hu_D : IsUnbalancedWrt T.toGraph (splitClass hT.isLR r hr_lt) D_part := by
      rw [hCr_r]; exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
        hU_Dpart gch1_D (by decide)
    have hu_self : IsUnbalancedWrt T.toGraph (splitClass hT.isLR r hr_lt) (U ∪ E.chainClass 1) := by
      rw [hCr_r]; exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
        gU_U1 gch1_U1 (by decide)
    have hu_M1 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR r hr_lt) M1 := by
      rw [hCr_r]; exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
        gU_M1 gch1_M1 (by decide)
    exact not_three_unbalanced hT.isLR (by omega) hr_lt hDpart_mem hU1_mem_r hM1_r
      (fun e ↦ by
        have hm : (.inr s₀ : LRVertex T) ∈ U ∪ E.chainClass 1 := e ▸ hs0_in_D
        rcases mem_union.1 hm with hU' | h1
        · exact hU_no_sing s₀ hU'
        · rw [hch1_c60] at h1
          simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr_11, or_self] at h1)
      (fun e ↦ hDW_no_sq sq hsq (mem_union_left _
        (by rw [e]; exact mem_union_right _ (mem_singleton_self _))))
      (fun e ↦ by
        have hc := congrArg Finset.card e
        rw [card_union_of_disjoint hdisj_U1,
          card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
          T.card_pSet (by omega), T.card_singSet] at hc
        have h1 := E.card_chainClass_ge_three (m := 1) hK_pos
        have h0 := (E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)).trans
          (card_le_card (subset_union_left : E.chainClass 0 ⊆ U)); omega)
      hu_D hu_self hu_M1


include hmax in
private theorem StandardEndData.l12_Pa1_deg3_intr_false_B2_sing
    (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2)
    {s₀ s₁ s₂ : Fin T.nS} {B₂ : Finset (LRVertex T)}
    (hs21 : s₂ ≠ s₁) (hs1_ne_s0 : s₁ ≠ s₀) (hs2_ne_s0 : s₂ ≠ s₀)
    (hs1_nq : E.singQ ≠ some s₁) (hs2_nq : E.singQ ≠ some s₂)
    (hsp_other_ch0 : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.sp s (E.d - 1 - T.ell) = false ∧ T.sp s T.a = false ∧ T.sp s T.b = false)
    (hπ_j1 : colorPartition T.toGraph (E.q - T.ell - 1 - 1) =
      insert (T.pSet (T.a + 1) ∪ T.singSet s₀)
        (((colorPartition T.toGraph (E.q - T.ell - 1)).erase
          (T.pSet (T.a + 1))).erase (T.singSet s₀)))
    (hπ_j2 : colorPartition T.toGraph (E.q - T.ell - 1 - 2) =
      insert (T.singSet s₂ ∪ T.singSet s₁)
        (((colorPartition T.toGraph (E.q - T.ell - 1 - 1)).erase
          (T.singSet s₂)).erase (T.singSet s₁)))
    (hB2m : B₂ ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 2))
    (hB2ne : B₂ ≠ T.pSet (T.a + 1) ∪ T.singSet s₀)
    (hdiff_B2 : degInto T.toGraph B₂ (.inr s₁) = degInto T.toGraph B₂ (.inr s₂) + 1) :
    ∃ s₃ : Fin T.nS, s₃ ≠ s₀ ∧ s₃ ≠ s₂ ∧ s₃ ≠ s₁ ∧ E.singQ ≠ some s₃ ∧
      B₂ = T.singSet s₃ ∧ T.singEdge s₁ s₃ = true ∧ T.singEdge s₂ s₃ = false := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, _, hchain0, _, _, hπ_j0⟩ := E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let p := E.d - 1 - T.ell
  let W₁ := T.singSet s₂ ∪ T.singSet s₁
  have hB2' := hB2m; rw [hπ_j2] at hB2'
  rcases mem_insert.1 hB2' with rfl | hBe2
  · exfalso
    have d2 : degInto T.toGraph W₁ (.inr s₂) = (T.singEdge s₂ s₁).toNat := by
      rw [degInto_union (T.singSet_disjoint hs21),
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₂ s₂)).2 (.inr s₂)
          (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₂ s₁)).2 (.inr s₂)
          (mem_singleton_self _), T.singEdge_irrefl]; simp
    have d1 : degInto T.toGraph W₁ (.inr s₁) = (T.singEdge s₂ s₁).toNat := by
      rw [degInto_union (T.singSet_disjoint hs21),
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₁ s₂)).2 (.inr s₁)
          (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₁ s₁)).2 (.inr s₁)
          (mem_singleton_self _), T.singEdge_irrefl, T.singEdge_symm s₁ s₂]; simp
    dsimp only [W₁] at d1 d2; omega
  · have hB1 := (mem_erase.1 (mem_erase.1 hBe2).2).2
    rw [hπ_j1] at hB1
    rcases mem_insert.1 hB1 with rfl | hBe1
    · exact absurd rfl hB2ne
    · have hB0 := (mem_erase.1 (mem_erase.1 hBe1).2).2
      rw [hπ_j0] at hB0; simp only [mem_union] at hB0
      rcases hB0 with ((hSing | hCh) | hP) | hMt
      · obtain ⟨s₃, hs3_f, rfl⟩ := mem_image.1 hSing
        have hnq3 : E.singQ ≠ some s₃ := (mem_filter.1 hs3_f).2
        have hne0 : s₃ ≠ s₀ := fun e ↦ (mem_erase.1 hBe1).1 (e ▸ rfl)
        have hne2 : s₃ ≠ s₂ := fun e ↦ (mem_erase.1 (mem_erase.1 hBe2).2).1 (e ▸ rfl)
        have hne1 : s₃ ≠ s₁ := fun e ↦ (mem_erase.1 hBe2).1 (e ▸ rfl)
        have g2 := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₂ s₃)).2
          (.inr s₂) (mem_singleton_self _)
        have g1 := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₁ s₃)).2
          (.inr s₁) (mem_singleton_self _)
        have h13 : T.singEdge s₁ s₃ = true := by
          cases b1 : T.singEdge s₂ s₃ <;> cases b2 : T.singEdge s₁ s₃ <;>
            simp only [b1, b2, Bool.toNat_true, Bool.toNat_false] at g1 g2 <;>
              first | rfl | omega
        have h23 : T.singEdge s₂ s₃ = false := by
          cases b1 : T.singEdge s₂ s₃ <;>
            simp only [b1, h13, Bool.toNat_true, Bool.toNat_false] at g1 g2 <;>
              first | rfl | omega
        exact ⟨s₃, hne0, hne2, hne1, hnq3, rfl, h13, h23⟩
      · exfalso
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hCh; rw [mem_Iic] at hk
        have hz : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
            degInto T.toGraph (E.chainClass k) (.inr s) = 0 := fun s hns hnq ↦ by
          by_cases hk0 : k = 0
          · subst hk0; rw [hchain0, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
            obtain ⟨f1, f2, f3⟩ := hsp_other_ch0 s hns hnq
            have d1 : Disjoint (T.pSet p) (T.pSet T.a ∪ T.pSet T.b) :=
              disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
            have g := classDeg_union_right d1
              (T.classDeg_pSet_singSet ha2 hab (i := p) (by omega) s).2
              (classDeg_union_right (T.pSet_disjoint (by omega))
                (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s).2
                (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s).2)
            simpa [p, f1, f2,
              f3] using (classDeg_eq_some_iff.1 g).2 (.inr s) (mem_singleton_self _)
          · have hch_eq : E.chainClass k = T.c6 E.d E.c (E.lp - k) := by
              simp [StandardEndData.chainClass_eq_ite, hk]
            rw [hch_eq]; simp only [LRTemplate.c6_eq_union]
            have d1 : Disjoint (T.pSet (E.d - 1 - (E.lp - k)))
                (T.pSet (E.c + (E.lp - k)) ∪ T.pSet (T.nP - 1 - (E.lp - k))) :=
              disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
            have hsp_f : T.sp s (E.d - 1 - (E.lp - k)) = false ∧
                T.sp s (E.c + (E.lp - k)) = false ∧ T.sp s (T.nP - 1 - (E.lp - k)) = false :=
              E.sp_c6_eq_false hmax (by omega) s hnq
            have g := classDeg_union_right d1
              (T.classDeg_pSet_singSet ha2 hab (i := E.d - 1 - (E.lp - k)) (by omega) s).2
              (classDeg_union_right (T.pSet_disjoint (by omega))
                (T.classDeg_pSet_singSet ha2 hab (i := E.c + (E.lp - k)) (by omega) s).2
                (T.classDeg_pSet_singSet ha2 hab (i := T.nP - 1 - (E.lp - k)) (by omega) s).2)
            simpa [hsp_f.1, hsp_f.2.1, hsp_f.2.2] using
              (classDeg_eq_some_iff.1 g).2 (.inr s) (mem_singleton_self _)
        have h1 := hz s₁ hs1_ne_s0 hs1_nq; have h2 := hz s₂ hs2_ne_s0 hs2_nq; omega
      · exfalso
        obtain ⟨i, hi_f, rfl⟩ := mem_image.1 hP
        have hi_lt : i < T.nP := mem_range.1 (mem_filter.1 hi_f).1
        have d1 := (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := i)
          hi_lt s₁).2).2 (.inr s₁) (mem_singleton_self _)
        have d2 := (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := i)
          hi_lt s₂).2).2 (.inr s₂) (mem_singleton_self _)
        omega
      · exfalso
        simp only [StandardEndData.mt_eq_cases] at hMt
        cases hsq : E.singQ with
        | none => simp [hsq] at hMt
        | some sq =>
          simp only [hsq, mem_singleton] at hMt; subst hMt
          have hspec := E.ht1_spec sq hsq
          have hM1_mod3 : ∀ s : Fin T.nS, E.singQ ≠ some s →
              degInto T.toGraph (T.pSet (E.c - 1) ∪ T.singSet sq) (.inr s) =
              3 * (T.sp s (E.c - 1)).toNat := fun s hnq ↦ by
            have hM1_q : T.pSet (E.c - 1) ∪ T.singSet sq ∈ colorPartition T.toGraph E.q := by
              rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp)
            have hs_q1 : T.singSet s ∈ colorPartition T.toGraph (E.q - 1) := by
              rw [E.partition_q_pred]
              exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
                mem_union_left _ <| mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hnq⟩, rfl⟩
            have he := eq_of_isBalancedWrt_of_subsets (isBalancedWrt_of_mem_succ
              (show T.pSet (E.c - 1) ∪ T.singSet sq ∈ colorPartition T.toGraph ((E.q - 1) +
                1) by
                rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hs_q1)
              subset_union_left subset_union_right
              (T.classDeg_pSet_singSet ha2 hab (i := E.c - 1) (by omega) s).1
              (T.classDeg_singSet_singSet ha2 hab sq s)
            rw [degInto_union (T.pSet_disjoint_singSet _ _),
              (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := E.c - 1)
                (by omega) s).2).2 (.inr s) (mem_singleton_self _),
              (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s sq)).2
                (.inr s) (mem_singleton_self _), T.singEdge_symm s sq]
            cases b1 : T.sp s (E.c - 1) <;> cases b2 : T.singEdge sq s <;> simp [b1, b2] at he ⊢
          have h1 := hM1_mod3 s₁ hs1_nq; have h2 := hM1_mod3 s₂ hs2_nq; omega

private theorem StandardEndData.l12_Pa1_deg3_intr_false_close
    (hd2 : E.d = T.ell + 2) (hb2 : T.b = T.a + 2)
    {s₀ s₁ s₂ s₃ sq : Fin T.nS} (hlp0 : E.lp = 0) (hsq : E.singQ = some sq)
    (hs1_ne_s0 : s₁ ≠ s₀) (hs3_ne_s1 : s₃ ≠ s₁)
    (hs0_nq : E.singQ ≠ some s₀) (hs1_nq : E.singQ ≠ some s₁)
    (hs2_nq : E.singQ ≠ some s₂) (hs3_nq : E.singQ ≠ some s₃)
    (hdeg_s0_3 : T.toGraph.degree (.inr s₀) = 3)
    (hU_deg4 : ∀ x ∈ E.chainClass 0 ∪ T.pSet 0, T.toGraph.degree x = 4)
    (hDpart_deg3 : ∀ v ∈ (T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet s₃,
      T.toGraph.degree v = 3)
    (gU_Dpart : classDeg T.toGraph (E.chainClass 0 ∪ T.pSet 0)
      ((T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet s₃) = some 1)
    (hU_cl_step : ∀ x ∈ E.chainClass 0 ∪ T.pSet 0,
      degInto T.toGraph ((E.chainClass 0 ∪ T.pSet 0) ∪
        ((T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet s₃) ∪ E.chainClass 1) x = 4)
    (hD_cl_W1 : ∀ v ∈ (T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet s₃,
      degInto T.toGraph ((E.chainClass 0 ∪ T.pSet 0) ∪
        ((T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet s₃) ∪
        (T.singSet s₂ ∪ T.singSet s₁)) v = 3)
    (hM1_deg4 : ∀ y ∈ T.pSet 2 ∪ T.singSet sq, T.toGraph.degree y = 4)
    (hM1_case : (T.sp sq 3 = false ∧ T.sp sq 2 = true ∧ T.sp sq 5 = true ∧
        T.k22 2 5 = false ∧ ∀ s : Fin T.nS, T.singEdge sq s = false) ∨
      (T.sp sq 3 = true ∧ T.sp sq 1 = true ∧ T.sp sq 5 = false ∧
        T.k22 2 5 = true ∧ ∀ s : Fin T.nS, T.singEdge sq s = false))
    (hj0_ge6 : 2 ≤ E.q - T.ell - 1 - 4)
    (hj5_lt : (E.q - T.ell - 1 - 5) + 1 < Fintype.card (LRVertex T))
    (hsp_U1 : IsSplitPair T.toGraph (E.q - T.ell - 1 - 4)
      (E.chainClass 0 ∪ T.pSet 0) (E.chainClass 1))
    (hCr_j5 : splitClass hT.isLR ((E.q - T.ell - 1 - 5) + 1 - 1) hj5_lt =
      (E.chainClass 0 ∪ T.pSet 0) ∪ E.chainClass 1)
    (hπ_j5 : colorPartition T.toGraph (E.q - T.ell - 1 - 5) =
      insert ((E.chainClass 0 ∪ T.pSet 0) ∪ E.chainClass 1)
        (((colorPartition T.toGraph (E.q - T.ell - 1 - 4)).erase
          (E.chainClass 0 ∪ T.pSet 0)).erase (E.chainClass 1)))
    (hDpart_j4 : (T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet s₃ ∈
      colorPartition T.toGraph (E.q - T.ell - 1 - 4)) : False := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, hj0_lt, hchain0, _, _, _⟩ := E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have ht1 : E.t = 1 := (E.ht1_spec sq hsq).1
  let D₀ := T.pSet (T.a + 1) ∪ T.singSet s₀
  let D_part := D₀ ∪ T.singSet s₃
  let U := E.chainClass 0 ∪ T.pSet 0
  let M1 := T.pSet 2 ∪ T.singSet sq
  have hch1_eq : E.chainClass 1 = M1 := by
    simp [StandardEndData.chainClass_eq_ite, hlp0, show E.c - 1 = 2 by omega, hsq, M1]
  have hM1_cl : ∀ y ∈ M1, degInto T.toGraph (U ∪ M1) y = 4 := fun y hy ↦ by
    rcases hM1_case with ⟨_, hsp_sq2, _, _, hse_sq0⟩ | ⟨hsp_sq3, _, _, _, _⟩
    · have hM1_bal : ∀ s' : Fin T.nS, s' ≠ sq → T.sp s' 2 = false := fun s' hne ↦ by
        have hspec := E.ht1_spec sq hsq
        have hM1_q : M1 ∈ colorPartition T.toGraph E.q := by
          rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp [show E.c - 1 = 2 by omega, M1])
        have hs'_q1 : T.singSet s' ∈ colorPartition T.toGraph (E.q - 1) := by
          rw [E.partition_q_pred]
          exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
            mem_image.2 ⟨s', mem_filter.2 ⟨mem_univ s',
              fun e ↦ hne (Option.some.inj (hsq.symm.trans e)).symm⟩, rfl⟩
        have he := eq_of_isBalancedWrt_of_subsets (isBalancedWrt_of_mem_succ
          (show M1 ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
            rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hs'_q1)
          subset_union_left subset_union_right
          (T.classDeg_pSet_singSet ha2 hab (i := 2) (by omega) s').1
          (T.classDeg_singSet_singSet ha2 hab sq s')
        rw [hse_sq0 s'] at he; cases b : T.sp s' 2 <;> simp [b] at he ⊢
      have hspc2_1 : T.spCount 2 = 1 := by
        have f : univ.filter (fun s : Fin T.nS ↦ T.sp s 2) = {sq} :=
          eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp_sq2⟩, fun s hs ↦ by
            simp only [mem_filter, mem_univ, true_and] at hs
            by_contra hne; rw [hM1_bal s hne] at hs; cases hs⟩
        simp only [LRTemplate.spCount_eq_card]; rw [f, card_singleton]
      refine (degInto_eq_degree_of_adj_mem fun w hadj ↦ ?_).trans (hM1_deg4 y hy)
      rcases w with ⟨j, β⟩ | s'
      · have hj : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4 ∨ j.1 = 5 := by
          have := j.2; omega
        have hmj : (.inl (j, β) : LRVertex T) ∈ T.pSet j.1 := by
          cases β <;> simp [LRTemplate.pSet_eq_dite, j.2, LRTemplate.pairSet_eq_pair]
        rcases hj with h0 | h1 | h2 | h3 | h4 | h5
        · exact mem_union_left _ (mem_union_right _ (h0 ▸ hmj))
        · exact mem_union_left _ (mem_union_left _ (by
            rw [hchain0]; exact mem_union_left _
              (by rwa [show E.d - 1 - T.ell = 1 by omega, ← h1])))
        · exact mem_union_right _ (mem_union_left _ (h2 ▸ hmj))
        · exact mem_union_left _ (mem_union_left _ (by
            rw [hchain0, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
            exact mem_union_right _ (mem_union_left _
              (by rwa [show T.a = 3 by omega, ← h3]))))
        · exfalso
          have h4m : (.inl (j, β) : LRVertex T) ∈ D_part :=
            mem_union_left _ (mem_union_left _ (by rwa [show T.a + 1 = 4 by omega, ← h4]))
          have hcl := (adj_mem_and_degInto_zero_of_degInto_eq_degree
            ((hD_cl_W1 _ h4m).trans (hDpart_deg3 _ h4m).symm)).1 y hadj.symm
          rcases mem_union.1 hcl with hUD | hW'
          · rcases mem_union.1 hUD with hU' | hD'
            · rcases mem_union.1 hy with hp | hs
              · exact Finset.disjoint_left.1
                  (disjoint_of_mem_colorPartition hsp_U1.mem_left hsp_U1.mem_right hsp_U1.2.1)
                  hU' (hch1_eq ▸ hy)
              · rw [mem_singleton.1 hs] at hU'
                simp only [hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr_11,
                  or_self] at hU'
            · rcases mem_union.1 hy with hp | hs
              · simp only [mem_union] at hD'
                rcases hD' with (hp' | hs0') | hs3'
                · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 2 ≠ T.a + 1)) hp hp'
                · rw [mem_singleton.1 hs0'] at hp; exact not_mem_pSet_inr_11 T s₀ 2 hp
                · rw [mem_singleton.1 hs3'] at hp; exact not_mem_pSet_inr_11 T s₃ 2 hp
              · rw [mem_singleton.1 hs] at hD'
                simp only [mem_union, not_mem_pSet_inr_11, false_or] at hD'
                rcases hD' with h0 | h3
                · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 h0)) ▸ hsq)
                · exact hs3_nq ((Sum.inr.inj (mem_singleton.1 h3)) ▸ hsq)
          · rcases mem_union.1 hy with hp | hs
            · exact not_mem_pSet_inr_11 T s₂ 2
                (by rcases mem_union.1 hW' with h2' | h1'
                    · rw [mem_singleton.1 h2'] at hp; exact hp
                    · rw [mem_singleton.1 h1'] at hp
                      exact absurd hp (not_mem_pSet_inr_11 T s₁ 2))
            · rw [mem_singleton.1 hs] at hW'
              rcases mem_union.1 hW' with h2' | h1'
              · exact hs2_nq ((Sum.inr.inj (mem_singleton.1 h2')) ▸ hsq)
              · exact hs1_nq ((Sum.inr.inj (mem_singleton.1 h1')) ▸ hsq)
        · exact mem_union_left _ (mem_union_left _ (by
            rw [hchain0, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
            exact mem_union_right _ (mem_union_right _
              (by rwa [show T.b = 5 by omega, ← h5]))))
      · rcases mem_union.1 hy with hp | hs
        · obtain ⟨β, hy_eq⟩ := (T.mem_pSet_iff (by omega)).1 hp
          rw [hy_eq, T.toGraph_adj_iff ha2 hab] at hadj
          simp only [LRTemplate.adjBool_eq_match] at hadj
          have hsp' : T.sp s' 2 = true := by
            simpa [LRTemplate.sp_eq_dite, show 2 < T.nP by omega] using hadj
          exact mem_union_right _ (mem_union_right _
            (by rw [T.eq_of_spCount_eq_one hspc2_1 hsp' hsp_sq2]; exact mem_singleton_self _))
        · rw [mem_singleton.1 hs, T.toGraph_adj_iff ha2 hab] at hadj
          simp only [LRTemplate.adjBool_eq_match] at hadj; rw [hse_sq0 s'] at hadj; cases hadj
    · have gM1_ch0 : classDeg T.toGraph M1 (E.chainClass 0) = some 4 := by
        have g := (E.ht1_spec sq hsq).2.2.2.2.2.2.2.2.2.1
        have h0 : T.c6 E.d E.c 0 = E.chainClass 0 := by
          simp [StandardEndData.chainClass_eq_ite, hlp0]
        rw [h0] at g
        simpa [M1, show E.c - 1 = 2 by omega, show E.c = 3 by omega, hsp_sq3] using g
      exact le_antisymm ((degInto_le_degree _ _).trans (hM1_deg4 y hy).le)
        (((classDeg_eq_some_iff.1 gM1_ch0).2 y hy).ge.trans
          (degInto_mono (G := T.toGraph) (subset_union_left.trans subset_union_left) y))
  have hCr_j5' : splitClass hT.isLR (E.q - T.ell - 1 - 5) hj5_lt = U ∪ M1 := by
    rw [← hch1_eq]; simpa only [Nat.add_sub_cancel] using hCr_j5
  have hUM_j5 : U ∪ M1 ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 5) :=
    hCr_j5' ▸ (splitClass_spec hT.isLR hj5_lt).1
  have hDpart_j5 : D_part ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 5) := by
    rw [hπ_j5]
    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hDpart_j4⟩⟩)
    · have hm : (.inr s₀ : LRVertex T) ∈ M1 := by
        rw [← hch1_eq, ← e]; exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
      rcases mem_union.1 hm with hp | hs
      · exact not_mem_pSet_inr_11 T s₀ _ hp
      · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
    · have hm : (.inr s₀ : LRVertex T) ∈ U := by
        dsimp only [U]; rw [← e]; exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
      simp only [U, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr_11, or_self] at hm
  have hne_UM_D : U ∪ M1 ≠ D_part := fun e ↦ by
    have hm : (.inr s₀ : LRVertex T) ∈ U ∪ M1 := by
      rw [e]; exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
    rcases mem_union.1 hm with hU' | hM
    · simp only [U, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr_11, or_self] at hU'
    · rcases mem_union.1 hM with hp | hs
      · exact not_mem_pSet_inr_11 T s₀ _ hp
      · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
  have gU_UM : classDeg T.toGraph U (U ∪ M1) = some 3 := by
    refine classDeg_eq_some_iff.2 ⟨nonempty_of_mem_colorPartition hsp_U1.mem_left, fun x hx ↦ ?_⟩
    have hdisj := disjoint_of_mem_colorPartition hUM_j5 hDpart_j5 hne_UM_D
    have h4 := hU_cl_step x hx
    rw [hch1_eq, union_right_comm U D_part M1,
      degInto_union hdisj, (classDeg_eq_some_iff.1 gU_Dpart).2 x hx] at h4; exact Nat.succ.inj h4
  have gM1_UM : classDeg T.toGraph M1 (U ∪ M1) = some 4 :=
    classDeg_eq_some_iff.2 ⟨⟨(.inr sq : LRVertex T),
      mem_union_right _ (mem_singleton_self _)⟩, hM1_cl⟩
  have gM1_D : classDeg T.toGraph M1 D_part = some 0 :=
    classDeg_eq_some_iff.2 ⟨⟨(.inr sq : LRVertex T),
      mem_union_right _ (mem_singleton_self _)⟩, fun y hy ↦
      (adj_mem_and_degInto_zero_of_degInto_eq_degree
        ((hM1_cl y hy).trans (hM1_deg4 y hy).symm)).2 D_part
        (disjoint_of_mem_colorPartition hUM_j5 hDpart_j5 hne_UM_D)⟩
  have hu_UM : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (E.q - T.ell - 1 - 5) hj5_lt)
      (U ∪ M1) := by
    rw [hCr_j5']; exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
      gU_UM gM1_UM (by decide)
  have hu_D : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (E.q - T.ell - 1 - 5) hj5_lt)
      D_part := by
    rw [hCr_j5']; exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
      gU_Dpart gM1_D (by decide)
  obtain ⟨hsp_j5, _, _⟩ := isSplitPair_of_two_unbalanced hT.isLR (by omega) hj5_lt
    hUM_j5 hDpart_j5 hne_UM_D hu_UM hu_D
  rcases isSplitPair_dichotomy hT.isLR (by omega) (by omega) hsp_j5 with
    ⟨_, huniv, _⟩ | ⟨_, _, hsame⟩
  · have hm : (.inr s₁ : LRVertex T) ∈ (U ∪ M1) ∪ D_part := huniv ▸ mem_univ _
    simp only [U, hchain0, LRTemplate.c4_eq_union, M1, D_part, D₀, mem_union, not_mem_pSet_inr_11,
      false_or, or_false] at hm
    rcases hm with hsq_e | (h0 | h3)
    · exact hs1_nq ((Sum.inr.inj (mem_singleton.1 hsq_e)) ▸ hsq)
    · exact hs1_ne_s0 (Sum.inr.inj (mem_singleton.1 h0))
    · exact hs3_ne_s1.symm (Sum.inr.inj (mem_singleton.1 h3))
  · obtain ⟨x₀, hx₀⟩ := T.pSet_nonempty (m := 0) (by omega)
    have h4 := hU_deg4 x₀ (mem_union_right _ hx₀)
    have heq := hsame x₀ (mem_union_left _ (mem_union_left _ (mem_union_right _ hx₀)))
      (.inr s₀) (mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_singleton_self _))))
    omega

include hmax in
private theorem StandardEndData.l12_Pa1_deg3_intr_false_step5
    (hd2 : E.d = T.ell + 2) (hb2 : T.b = T.a + 2) (hK_pos : 0 < E.lp + E.t)
    {s₀ s₁ s₂ s₃ : Fin T.nS}
    (hs1_ne_s0 : s₁ ≠ s₀) (hs3_ne_s0 : s₃ ≠ s₀) (hs3_ne_s1 : s₃ ≠ s₁)
    (hs0_nq : E.singQ ≠ some s₀) (hs1_nq : E.singQ ≠ some s₁)
    (hs2_nq : E.singQ ≠ some s₂) (hs3_nq : E.singQ ≠ some s₃)
    (hdeg_s0_3 : T.toGraph.degree (.inr s₀) = 3)
    (hsp_s0_p : T.sp s₀ (E.d - 1 - T.ell) = true) (hse_s0_s1 : T.singEdge s₀ s₁ = true)
    (hsp_s2_a1 : T.sp s₂ (T.a + 1) = true) (hse_s1_s3 : T.singEdge s₁ s₃ = true)
    (hsp_s3_0 : T.sp s₃ 0 = true)
    (ht1_props : E.t = 1 → ∀ sq : Fin T.nS, E.singQ = some sq →
      T.sp sq (T.a + 1) = false ∧ T.sp s₀ (E.c - 1) = false ∧ T.singEdge sq s₀ = false)
    (hU_deg4 : ∀ x ∈ E.chainClass 0 ∪ T.pSet 0, T.toGraph.degree x = 4)
    (hDpart_deg3 : ∀ v ∈ (T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet s₃,
      T.toGraph.degree v = 3)
    (gU_Dpart : classDeg T.toGraph (E.chainClass 0 ∪ T.pSet 0)
      ((T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet s₃) = some 1)
    (hU_cl_step : ∀ x ∈ E.chainClass 0 ∪ T.pSet 0,
      degInto T.toGraph ((E.chainClass 0 ∪ T.pSet 0) ∪
        ((T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet s₃) ∪ E.chainClass 1) x = 4)
    (hj0_ge6 : 2 ≤ E.q - T.ell - 1 - 4)
    (hj5_lt : (E.q - T.ell - 1 - 5) + 1 < Fintype.card (LRVertex T))
    (hsp_U : IsSplitPair T.toGraph (E.q - T.ell - 1 - 3) (E.chainClass 0) (T.pSet 0))
    (hsp_U1 : IsSplitPair T.toGraph (E.q - T.ell - 1 - 4)
      (E.chainClass 0 ∪ T.pSet 0) (E.chainClass 1))
    (hCr_j5 : splitClass hT.isLR ((E.q - T.ell - 1 - 5) + 1 - 1) hj5_lt =
      (E.chainClass 0 ∪ T.pSet 0) ∪ E.chainClass 1)
    (hπ_j2 : colorPartition T.toGraph (E.q - T.ell - 1 - 2) =
      insert (T.singSet s₂ ∪ T.singSet s₁)
        (((colorPartition T.toGraph (E.q - T.ell - 1 - 1)).erase
          (T.singSet s₂)).erase (T.singSet s₁)))
    (hπ_j3 : colorPartition T.toGraph (E.q - T.ell - 1 - 3) =
      insert ((T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet s₃)
        (((colorPartition T.toGraph (E.q - T.ell - 1 - 2)).erase
          (T.pSet (T.a + 1) ∪ T.singSet s₀)).erase (T.singSet s₃)))
    (hπ_j4 : colorPartition T.toGraph (E.q - T.ell - 1 - 4) =
      insert (E.chainClass 0 ∪ T.pSet 0)
        (((colorPartition T.toGraph (E.q - T.ell - 1 - 3)).erase
          (E.chainClass 0)).erase (T.pSet 0)))
    (hπ_j5 : colorPartition T.toGraph (E.q - T.ell - 1 - 5) =
      insert ((E.chainClass 0 ∪ T.pSet 0) ∪ E.chainClass 1)
        (((colorPartition T.toGraph (E.q - T.ell - 1 - 4)).erase
          (E.chainClass 0 ∪ T.pSet 0)).erase (E.chainClass 1)))
    (hDpart_j4 : (T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet s₃ ∈
      colorPartition T.toGraph (E.q - T.ell - 1 - 4))
    (hch_j3 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 3))
    (hch_j4 : ∀ k ≤ E.lp + E.t, 1 ≤ k →
      E.chainClass k ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 4))
    (hsing_j1 : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.singSet s ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 1)) : False := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, _, hchain0, _, _, _⟩ := E.d_gt_ell_setup (by omega)
  let D₀ := T.pSet (T.a + 1) ∪ T.singSet s₀
  let D_part := D₀ ∪ T.singSet s₃
  let U := E.chainClass 0 ∪ T.pSet 0
  let W₁ := T.singSet s₂ ∪ T.singSet s₁
  have hp1 : E.d - 1 - T.ell = 1 := by omega
  have hsp_s0_1 : T.sp s₀ 1 = true := hp1 ▸ hsp_s0_p
  have hj5_add : (E.q - T.ell - 1 - 5) + 1 = E.q - T.ell - 1 - 4 := by omega
  have hD_cl_W1 : ∀ v ∈ D_part, degInto T.toGraph (U ∪ D_part ∪ W₁) v = 3 := fun v hv ↦ by
    refine le_antisymm ((degInto_le_degree _ _).trans (hDpart_deg3 v hv).le) ?_
    simp only [D_part, D₀, mem_union] at hv
    rcases hv with (hpa | hs0) | hs3
    · have hsub : (T.pSet T.a ∪ T.pSet T.b) ∪ T.singSet s₂ ⊆ U ∪ D_part ∪ W₁ :=
        union_subset (fun _ h ↦ mem_union_left _ (mem_union_left _ (mem_union_left _
            (by rw [hchain0, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
                exact mem_union_right _ h))))
          (subset_union_left.trans subset_union_right)
      have hge := degInto_mono (G := T.toGraph) hsub v
      rw [degInto_union (disjoint_union_left.2 ⟨T.pSet_disjoint_singSet _ _,
          T.pSet_disjoint_singSet _ _⟩),
        degInto_union (T.pSet_disjoint (by omega)),
        (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (i := T.a + 1) (j := T.a)
          (by omega) (by omega) (Or.inr rfl))).2 v hpa,
        (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (i := T.a + 1) (j := T.b)
          (by omega) (by omega) (Or.inl (by omega)))).2 v hpa,
        (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1)
          (by omega) s₂).1).2 v hpa, hsp_s2_a1] at hge
      simp only [Bool.toNat_true] at hge; omega
    · rw [mem_singleton.1 hs0]
      have hsub : T.pSet 1 ∪ T.singSet s₁ ⊆ U ∪ D_part ∪ W₁ :=
        union_subset (fun _ h ↦ mem_union_left _ (mem_union_left _ (mem_union_left _
            (by rw [hchain0, hp1]; exact mem_union_left _ h))))
          (subset_union_right.trans subset_union_right)
      have hge := degInto_mono (G := T.toGraph) hsub (.inr s₀)
      rw [degInto_union (T.pSet_disjoint_singSet _ _),
        (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 1)
          (by omega) s₀).2).2 (.inr s₀) (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₀ s₁)).2
          (.inr s₀) (mem_singleton_self _), hsp_s0_1, hse_s0_s1] at hge
      simp only [Bool.toNat_true] at hge; omega
    · rw [mem_singleton.1 hs3]
      have hsub : T.pSet 0 ∪ T.singSet s₁ ⊆ U ∪ D_part ∪ W₁ :=
        union_subset (subset_union_right.trans (subset_union_left.trans subset_union_left))
          (subset_union_right.trans subset_union_right)
      have hge := degInto_mono (G := T.toGraph) hsub (.inr s₃)
      rw [degInto_union (T.pSet_disjoint_singSet _ _),
        (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 0)
          (by omega) s₃).2).2 (.inr s₃) (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₃ s₁)).2
          (.inr s₃) (mem_singleton_self _), hsp_s3_0,
        T.singEdge_symm s₃ s₁, hse_s1_s3] at hge
      simp only [Bool.toNat_true] at hge; omega
  have hDW_no_sq_edge : ∀ sq : Fin T.nS, E.singQ = some sq → ∀ s : Fin T.nS,
      (.inr s : LRVertex T) ∈ D_part ∪ W₁ → T.singEdge sq s = false := fun sq hsq s hs ↦ by
    have hspec := E.ht1_spec sq hsq
    have hM1_bal : T.sp s (E.c - 1) = T.singEdge sq s := by
      have hnq : E.singQ ≠ some s := by
        simp only [D_part, D₀, W₁, mem_union, not_mem_pSet_inr_11, false_or] at hs
        rcases hs with (h0 | h3) | (h2 | h1)
        · exact (Sum.inr.inj (mem_singleton.1 h0)) ▸ hs0_nq
        · exact (Sum.inr.inj (mem_singleton.1 h3)) ▸ hs3_nq
        · exact (Sum.inr.inj (mem_singleton.1 h2)) ▸ hs2_nq
        · exact (Sum.inr.inj (mem_singleton.1 h1)) ▸ hs1_nq
      have hM1_q : T.pSet (E.c - 1) ∪ T.singSet sq ∈ colorPartition T.toGraph E.q := by
        rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp)
      have hs_q1 : T.singSet s ∈ colorPartition T.toGraph (E.q - 1) := by
        rw [E.partition_q_pred]
        exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
          mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hnq⟩, rfl⟩
      have he := eq_of_isBalancedWrt_of_subsets (isBalancedWrt_of_mem_succ
        (show T.pSet (E.c - 1) ∪ T.singSet sq ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
          rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hs_q1)
        subset_union_left subset_union_right
        (T.classDeg_pSet_singSet ha2 hab (i := E.c - 1) (by omega) s).1
        (T.classDeg_singSet_singSet ha2 hab sq s)
      cases b1 : T.sp s (E.c - 1) <;> cases b2 : T.singEdge sq s <;> simp [b1, b2] at he ⊢
    simp only [D_part, D₀, W₁, mem_union, not_mem_pSet_inr_11, false_or] at hs
    rcases hs with (h0 | h3) | (h2 | h1)
    · rw [Sum.inr.inj (mem_singleton.1 h0)]; exact (ht1_props hspec.1 sq hsq).2.2
    · rw [Sum.inr.inj (mem_singleton.1 h3)]
      cases b : T.singEdge sq s₃
      · rfl
      · exfalso
        have hsp_c1 : T.sp s₃ (E.c - 1) = true := by
          rw [Sum.inr.inj (mem_singleton.1 h3)] at hM1_bal; exact hM1_bal.trans b
        have hge2 : 2 ≤ T.singPairCount s₃ := by
          have hsub : ({0, E.c - 1} : Finset ℕ) ⊆ (range T.nP).filter (fun k ↦ T.sp s₃ k) := by
            intro k hk; simp only [mem_insert, mem_singleton] at hk
            rcases hk with rfl | rfl <;>
              exact mem_filter.2 ⟨mem_range.2 (by omega), by assumption⟩
          have hle := card_le_card hsub; rw [card_pair (by omega)] at hle; exact hle
        have h1 := T.degree_sing_eq ha2 hab s₃
        have h2 := hDpart_deg3 (.inr s₃) (mem_union_right _ (mem_singleton_self _)); omega
    · rw [Sum.inr.inj (mem_singleton.1 h2)]
      cases b : T.singEdge sq s₂
      · rfl
      · exfalso
        have hsp_c1 : T.sp s₂ (E.c - 1) = true := by
          rw [Sum.inr.inj (mem_singleton.1 h2)] at hM1_bal; exact hM1_bal.trans b
        have hge2 : 2 ≤ T.singPairCount s₂ := by
          have hsub : ({T.a + 1, E.c - 1} : Finset ℕ) ⊆
              (range T.nP).filter (fun k ↦ T.sp s₂ k) := by
            intro k hk; simp only [mem_insert, mem_singleton] at hk
            rcases hk with rfl | rfl <;>
              exact mem_filter.2 ⟨mem_range.2 (by omega), by assumption⟩
          have hle := card_le_card hsub; rw [card_pair (by omega)] at hle; exact hle
        have hss1 : 1 ≤ T.singSingCount s₂ :=
          card_pos.2 ⟨sq, mem_filter.2 ⟨mem_univ _, (T.singEdge_symm s₂ sq).trans b⟩⟩
        have h1 := T.degree_sing_eq ha2 hab s₂; have h2 := hmax (.inr s₂); omega
    · rw [Sum.inr.inj (mem_singleton.1 h1)]
      cases b : T.singEdge sq s₁
      · rfl
      · exfalso
        have hsp_c1 : T.sp s₁ (E.c - 1) = true := by
          rw [Sum.inr.inj (mem_singleton.1 h1)] at hM1_bal; exact hM1_bal.trans b
        have hge1 : 1 ≤ T.singPairCount s₁ :=
          card_pos.2 ⟨E.c - 1, mem_filter.2 ⟨mem_range.2 (by omega), hsp_c1⟩⟩
        have hne_s0_sq : s₀ ≠ sq := fun e ↦ hs0_nq (e ▸ hsq)
        have hne_s3_sq : s₃ ≠ sq := fun e ↦ hs3_nq (e ▸ hsq)
        have hss3 : 3 ≤ T.singSingCount s₁ := by
          have hsub : ({s₀, s₃, sq} : Finset (Fin T.nS)) ⊆
              univ.filter (fun u ↦ T.singEdge s₁ u) := by
            intro u hu; simp only [mem_insert, mem_singleton] at hu
            rcases hu with h | h | h <;> rw [h]
            · exact mem_filter.2 ⟨mem_univ _, (T.singEdge_symm s₁ s₀).trans hse_s0_s1⟩
            · exact mem_filter.2 ⟨mem_univ _, hse_s1_s3⟩
            · exact mem_filter.2 ⟨mem_univ _, (T.singEdge_symm s₁ sq).trans b⟩
          have hle := card_le_card hsub
          rw [card_insert_of_notMem (by simp [hs3_ne_s0.symm, hne_s0_sq]),
            card_pair hne_s3_sq] at hle
          exact hle
        have h1 := T.degree_sing_eq ha2 hab s₁; have h2 := hmax (.inr s₁); omega
  obtain ⟨hlp0, _, sq, hsq, hM1_deg4, hM1_case⟩ :=
    l12_Pa1_deg3_chain_cases E hmax hd2 hb2 hK_pos (r := E.q - T.ell - 1 - 5) (by omega) hj5_lt
      (D_part := D_part) (W := W₁) (s₀ := s₀)
      (mem_union_left _ (mem_union_right _ (mem_singleton_self _))) hs0_nq
      (hj5_add.symm ▸ hsp_U1) hU_deg4 hDpart_deg3 gU_Dpart hU_cl_step hD_cl_W1
      (by rw [hπ_j5]; refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_,
            mem_erase.2 ⟨fun e ↦ ?_, hDpart_j4⟩⟩)
          · have hm : (.inr s₀ : LRVertex T) ∈ E.chainClass 1 := by
              rw [← e]; exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
            by_cases h1l : 1 ≤ E.lp
            · rw [show E.chainClass 1 = T.c6 E.d E.c (E.lp - 1) by
                simp [StandardEndData.chainClass_eq_ite, h1l]] at hm
              simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr_11, or_self] at hm
            · obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
              rw [show E.chainClass 1 = T.pSet (E.c - 1) ∪ T.singSet sq by
                simp [StandardEndData.chainClass_eq_ite, h1l, hsq]] at hm
              rcases mem_union.1 hm with hp | hs
              · exact not_mem_pSet_inr_11 T s₀ _ hp
              · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
          · have hm : (.inr s₀ : LRVertex T) ∈ U := by
              dsimp only [U]; rw [← e]
              exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
            simp only [U, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr_11,
              or_self] at hm)
      (fun k hk hk2 ↦ by
        rw [hπ_j5]
        refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
            have := E.chainClass_inj hk hK_pos e; omega,
          mem_erase.2 ⟨fun e ↦ ?_, hch_j4 k hk (by omega)⟩⟩)
        have hc := congrArg Finset.card e
        rw [card_union_of_disjoint (disjoint_of_mem_colorPartition (hch_j3 0 (Nat.zero_le _))
            hsp_U.mem_right (fun e' ↦ by
              have hc' := congrArg Finset.card e'; rw [T.card_pSet (by omega)] at hc'
              have := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _); omega)),
          T.card_pSet (by omega), E.chainClass_card (Nat.zero_le _), E.chainClass_card hk] at hc
        split_ifs at hc <;> omega)
      (fun s hs hnq ↦ by
        have hns0 : s ≠ s₀ := fun e ↦ hs (mem_union_left _ (mem_union_left _
          (mem_union_right _ (by subst e; exact mem_singleton_self _))))
        have hns3 : s ≠ s₃ := fun e ↦ hs (mem_union_left _ (mem_union_right _
          (by subst e; exact mem_singleton_self _)))
        have hns2 : s ≠ s₂ := fun e ↦ hs (mem_union_right _ (mem_union_left _
          (by subst e; exact mem_singleton_self _)))
        have hns1 : s ≠ s₁ := fun e ↦ hs (mem_union_right _ (mem_union_right _
          (by subst e; exact mem_singleton_self _)))
        rw [hπ_j5]
        refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
            have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
            have := E.card_chainClass_ge_three (m := 1) hK_pos; omega,
          mem_erase.2 ⟨fun e ↦ by
            have hm : (.inr s : LRVertex T) ∈ U := by
              dsimp only [U]; rw [← e]; exact mem_singleton_self _
            simp only [U, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr_11,
              or_self] at hm,
          by rw [hπ_j4]; refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦
              not_mem_pSet_inr_11 T s _ (by rw [← e]; exact mem_singleton_self _),
            mem_erase.2 ⟨fun e ↦ by
              have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
              have := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _); omega,
            by rw [hπ_j3]; refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hns3 (T.singSet_inj e),
              mem_erase.2 ⟨fun e ↦ by
                have hc := congrArg Finset.card e
                rw [T.card_singSet, card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
                  T.card_pSet (by omega), T.card_singSet] at hc; omega,
              by rw [hπ_j2]
                 refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hns1 (T.singSet_inj e),
                   mem_erase.2 ⟨fun e ↦ hns2 (T.singSet_inj e),
                     hsing_j1 s hns0 hnq⟩⟩)⟩⟩)⟩⟩)⟩⟩))
      (fun sq hsq hm ↦ by
        simp only [D_part, D₀, W₁, mem_union, not_mem_pSet_inr_11, false_or] at hm
        rcases hm with (h0 | h3) | (h2 | h1)
        · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 h0)) ▸ hsq)
        · exact hs3_nq ((Sum.inr.inj (mem_singleton.1 h3)) ▸ hsq)
        · exact hs2_nq ((Sum.inr.inj (mem_singleton.1 h2)) ▸ hsq)
        · exact hs1_nq ((Sum.inr.inj (mem_singleton.1 h1)) ▸ hsq))
      hDW_no_sq_edge
      (fun v hv i hi hvi ↦ by
        simp only [D_part, D₀, mem_union] at hv
        rcases hv with (hp | hs0) | hs3
        · by_contra hne; exact Finset.disjoint_left.1 (T.pSet_disjoint hne) hvi hp
        · rw [mem_singleton.1 hs0] at hvi; exact absurd hvi (not_mem_pSet_inr_11 T s₀ i)
        · rw [mem_singleton.1 hs3] at hvi; exact absurd hvi (not_mem_pSet_inr_11 T s₃ i))
      (fun v hv i _ hvi ↦ by
        simp only [W₁, mem_union] at hv
        rcases hv with h2 | h1
        · rw [mem_singleton.1 h2] at hvi; exact absurd hvi (not_mem_pSet_inr_11 T s₂ i)
        · rw [mem_singleton.1 h1] at hvi; exact absurd hvi (not_mem_pSet_inr_11 T s₁ i))
      (subset_union_left.trans subset_union_left)
      ⟨s₃, mem_union_right _ (mem_singleton_self _), hs3_ne_s0, hsp_s3_0⟩
  exact E.l12_Pa1_deg3_intr_false_close hd2 hb2 hlp0 hsq hs1_ne_s0 hs3_ne_s1 hs0_nq hs1_nq hs2_nq
    hs3_nq hdeg_s0_3 hU_deg4 hDpart_deg3 gU_Dpart hU_cl_step hD_cl_W1 hM1_deg4 hM1_case hj0_ge6
    hj5_lt hsp_U1 hCr_j5 hπ_j5 hDpart_j4

include hmax in
private theorem StandardEndData.l12_Pa1_deg3_intr_false_step34
    (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2) (hb2 : T.b = T.a + 2)
    {s₀ s₁ s₂ s₃ : Fin T.nS} (hs1_ne_s0 : s₁ ≠ s₀) (hs2_ne_s0 : s₂ ≠ s₀)
    (hs3_ne_s0 : s₃ ≠ s₀) (hs3_ne_s2 : s₃ ≠ s₂) (hs3_ne_s1 : s₃ ≠ s₁)
    (hs0_nq : E.singQ ≠ some s₀) (hs1_nq : E.singQ ≠ some s₁)
    (hs2_nq : E.singQ ≠ some s₂) (hs3_nq : E.singQ ≠ some s₃)
    (hkc_a1 : T.k22Count (T.a + 1) = 0) (hdeg_s0_3 : T.toGraph.degree (.inr s₀) = 3)
    (hsp_s0_p : T.sp s₀ (E.d - 1 - T.ell) = true) (hsp_s0_a : T.sp s₀ T.a = false)
    (hsp_s0_b : T.sp s₀ T.b = false)
    (hsp_other_ch0 : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.sp s (E.d - 1 - T.ell) = false ∧ T.sp s T.a = false ∧ T.sp s T.b = false)
    (ht1_props : E.t = 1 → ∀ sq : Fin T.nS, E.singQ = some sq →
      T.sp sq (T.a + 1) = false ∧ T.sp s₀ (E.c - 1) = false ∧ T.singEdge sq s₀ = false)
    (gD0_ch0 : classDeg T.toGraph (T.pSet (T.a + 1) ∪ T.singSet s₀) (E.chainClass 0) = some 2)
    (hse_s0_s1 : T.singEdge s₀ s₁ = true) (hsp_s2_a1 : T.sp s₂ (T.a + 1) = true)
    (hse_s1_s3 : T.singEdge s₁ s₃ = true) (hse_s2_s3 : T.singEdge s₂ s₃ = false)
    (hsp_s3_a1 : T.sp s₃ (T.a + 1) = false) (hse_s0_s3 : T.singEdge s₀ s₃ = false)
    (hj0_ge3 : 2 ≤ E.q - T.ell - 1 - 1)
    (hsp_j2 : IsSplitPair T.toGraph (E.q - T.ell - 1 - 2)
      (T.pSet (T.a + 1) ∪ T.singSet s₀) (T.singSet s₃))
    (hπ_j1 : colorPartition T.toGraph (E.q - T.ell - 1 - 1) =
      insert (T.pSet (T.a + 1) ∪ T.singSet s₀)
        (((colorPartition T.toGraph (E.q - T.ell - 1)).erase
          (T.pSet (T.a + 1))).erase (T.singSet s₀)))
    (hπ_j2 : colorPartition T.toGraph (E.q - T.ell - 1 - 2) =
      insert (T.singSet s₂ ∪ T.singSet s₁)
        (((colorPartition T.toGraph (E.q - T.ell - 1 - 1)).erase
          (T.singSet s₂)).erase (T.singSet s₁)))
    (hch_j1 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 1))
    (hsing_j1 : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.singSet s ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 1)) : False := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨_, _, _, _, hj0_lt, hchain0, _, _, _⟩ := E.d_gt_ell_setup (by omega)
  let j₀ := E.q - T.ell - 1
  let D₀ := T.pSet (T.a + 1) ∪ T.singSet s₀
  let D_part := D₀ ∪ T.singSet s₃
  have hDpart_ne_univ : D_part ≠ univ := fun e ↦ by
    obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a) (by omega)
    have hm : x ∈ D_part := e ▸ mem_univ x
    rcases mem_union.1 hm with hD | hs
    · rcases mem_union.1 hD with hp | hs0
      · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : T.a ≠ T.a + 1)) hx hp
      · obtain ⟨β, rfl⟩ :=
        (T.mem_pSet_iff (by omega)).1 hx; simp [LRTemplate.singSet_eq_singleton] at hs0
    · obtain ⟨β, rfl⟩ :=
      (T.mem_pSet_iff (by omega)).1 hx; simp [LRTemplate.singSet_eq_singleton] at hs
  obtain ⟨hj0_ge4, _, hsame_Dpart⟩ : 2 ≤ j₀ - 2 ∧ D_part ≠ univ ∧
      ∀ u ∈ D_part, ∀ v ∈ D_part, T.toGraph.degree u = T.toGraph.degree v := by
    rcases isSplitPair_dichotomy hT.isLR (by clear *- hj0_ge3; omega)
        (by clear *- hj0_ge3 hj0_lt; omega) hsp_j2 with ⟨_, hu, _⟩ | h
    · exact absurd hu hDpart_ne_univ
    · exact h
  have hDpart_deg3 : ∀ v ∈ D_part, T.toGraph.degree v = 3 := fun v hv ↦
    (hsame_Dpart v hv (.inr s₀)
      (mem_union_left _ (mem_union_right _ (mem_singleton_self _)))).trans hdeg_s0_3
  have hj3_lt : (j₀ - 3) + 1 < Fintype.card (LRVertex T) := by
    clear *- hj0_ge4 hj0_lt; dsimp [j₀]; omega
  have hj3_add : (j₀ - 3) + 1 = j₀ - 2 := by clear *- hj0_ge4; omega
  obtain ⟨_, _, _, _, hπ_j3⟩ :=
    splitClass_eq_union_of_isSplitPair hT.isLR hj3_lt (by rw [hj3_add]; exact hsp_j2)
  rw [Nat.add_sub_cancel, hj3_add] at hπ_j3
  have hch_j2 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph (j₀ - 2) :=
    fun k hk ↦ by
      rw [hπ_j2]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hch_j1 k hk⟩⟩)
      · have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
        have := E.card_chainClass_ge_three (m := k) hk; omega
      · have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
        have := E.card_chainClass_ge_three (m := k) hk; omega
  have hch_j3 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph (j₀ - 3) :=
    fun k hk ↦ by
      rw [hπ_j3]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hch_j2 k hk⟩⟩)
      · have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
        have := E.card_chainClass_ge_three (m := k) hk; omega
      · have hm : (.inr s₀ : LRVertex T) ∈ E.chainClass k := by
          rw [e]; exact mem_union_right _ (mem_singleton_self _)
        by_cases hkl : k ≤ E.lp
        · rw [show E.chainClass k = T.c6 E.d E.c (E.lp - k) by
            simp [StandardEndData.chainClass_eq_ite, hkl]] at hm
          simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr_11, or_self] at hm
        · obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
          rw [show E.chainClass k = T.pSet (E.c - 1) ∪ T.singSet sq by
            simp [StandardEndData.chainClass_eq_ite, hkl, hsq]] at hm
          rcases mem_union.1 hm with hp | hs
          · exact not_mem_pSet_inr_11 T s₀ _ hp
          · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
  have hsend_self : degInto T.toGraph D_part (.inr s₃) ≤
      degInto T.toGraph D_part (.inr s₀) + 1 := by
    have hd3 : degInto T.toGraph D_part (.inr s₃) = 0 := by
      have d1 : Disjoint D₀ (T.singSet s₃) := disjoint_singleton_right.2 fun hm ↦ by
        rcases mem_union.1 hm with hp | hs
        · exact not_mem_pSet_inr_11 T s₃ _ hp
        · exact hs3_ne_s0 (Sum.inr.inj (mem_singleton.1 hs))
      rw [degInto_union d1, degInto_union (T.pSet_disjoint_singSet _ _),
        (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1)
          (by omega) s₃).2).2 (.inr s₃) (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₃ s₀)).2
          (.inr s₃) (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₃ s₃)).2
          (.inr s₃) (mem_singleton_self _),
        hsp_s3_a1, T.singEdge_symm s₃ s₀, hse_s0_s3, T.singEdge_irrefl]; rfl
    omega
  obtain ⟨hd2, hsp_s3_0, hsp_U⟩ := E.l12_Pa1_partner_P0 hmax hd12 hb2 hs3_nq
    ht1_props (hsp_other_ch0 s₃ hs3_ne_s0 hs3_nq) gD0_ch0
    (r := j₀ - 3) (by clear *- hj0_ge4; omega) hj3_lt (by rw [hj3_add]; exact hsp_j2)
    (hch_j3 0 (Nat.zero_le _))
    (fun C hC ↦ by
      rw [hπ_j3] at hC
      rcases mem_insert.1 hC with rfl | hCe3
      · exact Or.inl rfl
      · have hC2 := (mem_erase.1 (mem_erase.1 hCe3).2).2
        rw [hπ_j2] at hC2
        rcases mem_insert.1 hC2 with rfl | hCe2
        · exact Or.inr (Or.inr ⟨s₁, s₂, union_comm _ _, hs3_ne_s1.symm, hs3_ne_s2.symm,
            hs1_ne_s0, hs2_ne_s0, hse_s1_s3, hse_s2_s3⟩)
        · have hC1 := (mem_erase.1 (mem_erase.1 hCe2).2).2
          rw [hπ_j1] at hC1
          rcases mem_insert.1 hC1 with rfl | hCe1
          · exact absurd rfl (mem_erase.1 (mem_erase.1 hCe3).2).1
          · exact Or.inr (Or.inl (mem_erase.1 (mem_erase.1 hCe1).2).2))
    hsend_self
  let U := E.chainClass 0 ∪ T.pSet 0
  have hU_ne_univ : U ≠ univ := fun e ↦ by
    have hm : (.inr s₀ : LRVertex T) ∈ U := e ▸ mem_univ _
    simp only [U, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr_11, or_self] at hm
  have hj0_ge5 : 2 ≤ j₀ - 3 := by
    rcases isSplitPair_dichotomy hT.isLR (by clear *- hj0_ge4; omega)
        (by clear *- hj0_ge4 hj0_lt; dsimp [j₀]; omega) hsp_U with ⟨_, hu, _⟩ | ⟨h2, _, _⟩
    · exact absurd hu hU_ne_univ
    · exact h2
  have hj4_lt : (j₀ - 4) + 1 < Fintype.card (LRVertex T) := by
    clear *- hj0_ge5 hj0_lt; dsimp [j₀]; omega
  have hj4_add : (j₀ - 4) + 1 = j₀ - 3 := by clear *- hj0_ge5; omega
  obtain ⟨_, _, _, _, hπ_j4⟩ :=
    splitClass_eq_union_of_isSplitPair hT.isLR hj4_lt (hj4_add.symm ▸ hsp_U)
  rw [Nat.add_sub_cancel, hj4_add] at hπ_j4
  have hch_j4 : ∀ k ≤ E.lp + E.t, 1 ≤ k → E.chainClass k ∈ colorPartition T.toGraph (j₀ - 4) :=
    fun k hk hk1 ↦ by
      rw [hπ_j4]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hch_j3 k hk⟩⟩)
      · have hc := congrArg Finset.card e; rw [T.card_pSet (by omega)] at hc
        have := E.card_chainClass_ge_three (m := k) hk; omega
      · have := E.chainClass_inj hk (Nat.zero_le _) e; omega
  have hDpart_j4 : D_part ∈ colorPartition T.toGraph (j₀ - 4) := by
    rw [hπ_j4]
    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr_11 T s₀ _
        (by rw [← e]; exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))),
      mem_erase.2 ⟨fun e ↦ ?_, by rw [hπ_j3]; exact mem_insert_self _ _⟩⟩)
    have hm : (.inr s₀ : LRVertex T) ∈ E.chainClass 0 := by
      rw [← e]; exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
    rw [hchain0] at hm; simp only [LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr_11,
      or_self] at hm
  have hp1 : E.d - 1 - T.ell = 1 := by omega
  obtain ⟨hK_pos, hU_deg4, gU_Dpart, _, hU_cl_step_raw, hsp_U1⟩ :=
    E.l12_Pa1_U_chain_prep hmax hd2 hb2 hs3_nq hkc_a1
      (hp1 ▸ hsp_s0_p) hsp_s0_a hsp_s0_b
      (fun s hns hnq ↦ by simpa [hp1] using hsp_other_ch0 s hns hnq) hsp_s3_0
      (D_part := D_part) (D_all := D_part) (r_u := j₀ - 4) (by clear *- hj0_ge5; omega) hj4_lt
      Subset.rfl Subset.rfl
      (fun s hs ↦ by
        simp only [D_part, D₀, mem_union, not_mem_pSet_inr_11, false_or] at hs
        rcases hs with h0 | h3
        · exact (Sum.inr.inj (mem_singleton.1 h0)) ▸ hs0_nq
        · exact (Sum.inr.inj (mem_singleton.1 h3)) ▸ hs3_nq)
      (fun s hs hns0 ↦ by
        simp only [D_part, D₀, mem_union, not_mem_pSet_inr_11, false_or] at hs
        rcases hs with h0 | h3
        · exact absurd (Sum.inr.inj (mem_singleton.1 h0)) hns0
        · exact (Sum.inr.inj (mem_singleton.1 h3)) ▸
            (by simpa [hp1] using hsp_other_ch0 s₃ hs3_ne_s0 hs3_nq))
      (fun v hv i hi hvi ↦ by
        simp only [D_part, D₀, mem_union] at hv
        rcases hv with (hp | hs0) | hs3
        · by_contra hne; exact Finset.disjoint_left.1 (T.pSet_disjoint hne) hvi hp
        · rw [mem_singleton.1 hs0] at hvi; exact absurd hvi (not_mem_pSet_inr_11 T s₀ i)
        · rw [mem_singleton.1 hs3] at hvi; exact absurd hvi (not_mem_pSet_inr_11 T s₃ i))
      (hj4_add.symm ▸ hsp_U) (fun hK ↦ hch_j4 1 hK le_rfl)
  have hU_cl_step : ∀ x ∈ U, degInto T.toGraph (U ∪ D_part ∪ E.chainClass 1) x = 4 :=
    fun x hx ↦ by simpa [U, hK_pos] using hU_cl_step_raw x hx
  have hU1_ne_univ : U ∪ E.chainClass 1 ≠ univ := fun e ↦ by
    have hm : (.inr s₀ : LRVertex T) ∈ U ∪ E.chainClass 1 := e ▸ mem_univ _
    rcases mem_union.1 hm with hU' | h1
    · simp only [U, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr_11, or_self] at hU'
    · by_cases h1l : 1 ≤ E.lp
      · rw [show E.chainClass 1 = T.c6 E.d E.c (E.lp - 1) by
          simp [StandardEndData.chainClass_eq_ite, h1l]] at h1
        simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr_11, or_self] at h1
      · obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
        rw [show E.chainClass 1 = T.pSet (E.c - 1) ∪ T.singSet sq by
          simp [StandardEndData.chainClass_eq_ite, h1l, hsq]] at h1
        rcases mem_union.1 h1 with hp | hs
        · exact not_mem_pSet_inr_11 T s₀ _ hp
        · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
  have hj0_ge6 : 2 ≤ j₀ - 4 := by
    rcases isSplitPair_dichotomy hT.isLR (by clear *- hj0_ge5; omega)
        (by clear *- hj0_ge5 hj0_lt; dsimp [j₀]; omega) hsp_U1 with ⟨_, hu, _⟩ | ⟨h2, _, _⟩
    · exact absurd hu hU1_ne_univ
    · exact h2
  have hj5_lt : (j₀ - 5) + 1 < Fintype.card (LRVertex T) := by
    clear *- hj0_ge6 hj0_lt; dsimp [j₀]; omega
  have hj5_add : (j₀ - 5) + 1 = j₀ - 4 := by clear *- hj0_ge6; omega
  obtain ⟨_, _, _, hCr_j5, hπ_j5⟩ :=
    splitClass_eq_union_of_isSplitPair hT.isLR hj5_lt (hj5_add.symm ▸ hsp_U1)
  rw [Nat.add_sub_cancel, hj5_add] at hπ_j5
  exact E.l12_Pa1_deg3_intr_false_step5 hmax hd2 hb2 hK_pos hs1_ne_s0 hs3_ne_s0 hs3_ne_s1
    hs0_nq hs1_nq hs2_nq hs3_nq hdeg_s0_3 hsp_s0_p hse_s0_s1 hsp_s2_a1 hse_s1_s3 hsp_s3_0
    ht1_props hU_deg4 hDpart_deg3 gU_Dpart hU_cl_step hj0_ge6 hj5_lt hsp_U hsp_U1 hCr_j5
    hπ_j2 hπ_j3 hπ_j4 hπ_j5 hDpart_j4 hch_j3 hch_j4 hsing_j1

include hmax in
/-- Subcase A2 (`intr (a + 1) = false`) of the `deg(D₀) = 3` branch of **Lemma 5.11**: refuted. -/
theorem StandardEndData.lem_l12_Pa1_deg3_intr_false (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2)
    (hb2 : T.b = T.a + 2) {s₀ : Fin T.nS} (hs₀_q : T.singSet s₀ ∈ E.singAtQ)
    (hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell - 1) (T.pSet (T.a + 1)) (T.singSet s₀))
    (hdeg_D0_3 : ∀ x ∈ T.pSet (T.a + 1) ∪ T.singSet s₀, T.toGraph.degree x = 3)
    (hi_a1 : T.intr (T.a + 1) = false) :
    False := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, hj0_ge1, hj0_lt, hchain0, _, _, hπ_j0⟩ :=
    E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨hj0_ge2, hs0_nq, hkc_a1, hsp_s0_p, hsp_s0_a, hsp_s0_b, hsp_other_ch0, _, ht1_props,
    _, _, gD0_ch0, hunb_cls⟩ := E.l12_Pa1_setup hmax hd12 hb2 hs₀_q hsp_j0
  let j₀ := E.q - T.ell - 1
  let p := E.d - 1 - T.ell
  let D₀ := T.pSet (T.a + 1) ∪ T.singSet s₀
  have hdeg_s0_3 : T.toGraph.degree (.inr s₀) = 3 :=
    hdeg_D0_3 (.inr s₀) (mem_union_right _ (mem_singleton_self _))
  have hspc_s0_ge1 : 1 ≤ T.singPairCount s₀ :=
    card_pos.2 ⟨p, mem_filter.2 ⟨mem_range.2 (by omega), hsp_s0_p⟩⟩
  have hspc_s0_1 : T.singPairCount s₀ = 1 := by
    have := T.degree_sing_eq ha2 hab s₀; omega
  have hss_s0_1 : T.singSingCount s₀ = 1 := by
    have := T.degree_sing_eq ha2 hab s₀; omega
  have hsp_s0_other : ∀ i < T.nP, i ≠ p → T.sp s₀ i = false := fun i hi hnp ↦ by
    cases b : T.sp s₀ i
    · rfl
    · exfalso
      have hsub : ({p, i} : Finset ℕ) ⊆ (range T.nP).filter (fun k ↦ T.sp s₀ k) := by
        intro k hk; simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl <;> exact mem_filter.2 ⟨mem_range.2 (by omega), by assumption⟩
      have hle := card_le_card hsub; rw [card_pair hnp.symm] at hle
      simp only [LRTemplate.singPairCount_eq_card] at hspc_s0_1; omega
  have hsp_s0_a1 : T.sp s₀ (T.a + 1) = false := hsp_s0_other (T.a + 1) (by omega) (by omega)
  obtain ⟨s₁, hs1_uniq⟩ :=
    card_eq_one.1 (by simp only [LRTemplate.singSingCount_eq_card] at hss_s0_1; exact hss_s0_1)
  have hse_s0_s1 : T.singEdge s₀ s₁ = true :=
    (mem_filter.1 (show s₁ ∈ univ.filter (fun s' : Fin T.nS ↦ T.singEdge s₀ s' = true) by
      rw [hs1_uniq]; exact mem_singleton_self s₁)).2
  have hse_s0_other : ∀ s' : Fin T.nS, s' ≠ s₁ → T.singEdge s₀ s' = false := fun s' hne ↦ by
    cases b : T.singEdge s₀ s'
    · rfl
    · exfalso
      have hm : s' ∈ ({s₁} : Finset (Fin T.nS)) := hs1_uniq ▸ mem_filter.2 ⟨mem_univ _, b⟩
      exact hne (mem_singleton.1 hm)
  have hs1_ne_s0 : s₁ ≠ s₀ := fun e ↦ by rw [e, T.singEdge_irrefl] at hse_s0_s1; cases hse_s0_s1
  have hs1_nq : E.singQ ≠ some s₁ := fun e ↦ by
    have ht1 : E.t = 1 := by
      rcases E.ht with ht0 | ht1
      · rw [E.hsingQ.1 ht0] at e; cases e
      · exact ht1
    have h := (ht1_props ht1 s₁ e).2.2
    rw [T.singEdge_symm s₁ s₀, hse_s0_s1] at h; cases h
  have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  have hj1_add : (j₀ - 1) + 1 = j₀ := by dsimp [j₀]; omega
  obtain ⟨_, _, _, hCr_j1, hπ_j1⟩ :=
    splitClass_eq_union_of_isSplitPair hT.isLR hj1_lt (by rw [hj1_add]; exact hsp_j0)
  rw [Nat.add_sub_cancel, hj1_add] at hπ_j1
  have hCr_j1' : splitClass hT.isLR (j₀ - 1) hj1_lt = D₀ := by
    simpa only [Nat.add_sub_cancel] using hCr_j1
  have hD0_j1 : D₀ ∈ colorPartition T.toGraph (j₀ - 1) := by
    rw [hπ_j1]; exact mem_insert_self _ _
  have hsing_j1 : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.singSet s ∈ colorPartition T.toGraph (j₀ - 1) := fun s hne hnq ↦ by
    rw [hπ_j1]
    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hne (T.singSet_inj e),
      mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr_11 T s _ (by rw [← e]; exact mem_singleton_self _),
        ?_⟩⟩)
    rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
      mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hnq⟩, rfl⟩
  have hch_j0 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph j₀ := fun k hk ↦ by
    rw [hπ_j0]
    by_cases hkl : k ≤ E.lp
    · exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨k, mem_Iic.2 hkl, rfl⟩
    · obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
      have hke : k = E.lp + 1 := by have := E.ht; omega
      subst hke; exact mem_union_right _ (by
        simp [StandardEndData.chainClass_eq_ite, StandardEndData.mt_eq_cases,
          show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq])
  have hch_j1 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph (j₀ - 1) :=
    fun k hk ↦ by
      rw [hπ_j1]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hch_j0 k hk⟩⟩)
      · have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
        have := E.card_chainClass_ge_three (m := k) hk; omega
      · have hc := congrArg Finset.card e; rw [T.card_pSet (by omega)] at hc
        have := E.card_chainClass_ge_three (m := k) hk; omega
  have hdeg_Pa1_eq : (T.intr (T.a + 1)).toNat + T.spCount (T.a + 1) = 1 := by
    obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a + 1) (by omega)
    have hd := (hdeg_D0_3 x (mem_union_left _ hx)).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hx)
    simp only [LRTemplate.pairDegVal_eq_sum] at hd
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show T.a + 1 + 1 < T.nP by omega, ↓reduceIte,
      show T.a + 1 ≠ T.a by omega, show T.a + 1 ≠ T.b by omega, or_self, hkc_a1] at hd
    omega
  have hspc_a1_1 : T.spCount (T.a + 1) = 1 := by simp [hi_a1] at hdeg_Pa1_eq; omega
  obtain ⟨s₂, hs2_uniq⟩ :=
    card_eq_one.1 (by simp only [LRTemplate.spCount_eq_card] at hspc_a1_1; exact hspc_a1_1)
  have hsp_s2_a1 : T.sp s₂ (T.a + 1) = true :=
    (mem_filter.1 (show s₂ ∈ univ.filter (fun s' : Fin T.nS ↦ T.sp s' (T.a + 1) = true) by
      rw [hs2_uniq]; exact mem_singleton_self s₂)).2
  have hsp_a1_other : ∀ s' : Fin T.nS, s' ≠ s₂ → T.sp s' (T.a + 1) = false := fun s' hne ↦ by
    cases b : T.sp s' (T.a + 1)
    · rfl
    · exfalso
      have hm : s' ∈ ({s₂} : Finset (Fin T.nS)) := hs2_uniq ▸ mem_filter.2 ⟨mem_univ _, b⟩
      exact hne (mem_singleton.1 hm)
  have hs2_ne_s0 : s₂ ≠ s₀ := fun e ↦ by rw [e, hsp_s0_a1] at hsp_s2_a1; cases hsp_s2_a1
  have hs2_nq : E.singQ ≠ some s₂ := fun e ↦ by
    have ht1 : E.t = 1 := by
      rcases E.ht with ht0 | ht1
      · rw [E.hsingQ.1 ht0] at e; cases e
      · exact ht1
    have h := (ht1_props ht1 s₂ e).1; rw [hsp_s2_a1] at h; cases h
  by_cases hs21 : s₂ = s₁
  · -- `s₂ = s₁`: `D₀` is balanced wrt every class in `colorPartition (j₀ - 1)` → contradiction!
    subst hs21
    obtain ⟨_, _, A₁, B₁, hsp_j1, hA₁m, _, _, _, _, _⟩ :=
      splitClass_spec hT.isLR (i := j₀ - 2) (by dsimp [j₀]; omega)
    have hj1_sub : (j₀ - 2) + 1 = j₀ - 1 := by dsimp [j₀]; omega
    rw [hj1_sub] at hsp_j1 hA₁m
    have hu_A1 := ((lem_work_backwards hT.isLR hT.hcard_gt1 hj1_lt).2
      (by dsimp [j₀]; omega) hsp_j1).1 A₁ hA₁m |>.2 (Or.inl rfl)
    rw [hCr_j1'] at hu_A1
    have gD_self : classDeg T.toGraph D₀ D₀ = some 0 := by
      have g1 : classDeg T.toGraph (T.pSet (T.a + 1)) D₀ = some 0 := by
        simpa [hi_a1, hsp_s0_a1] using classDeg_union_right (T.pSet_disjoint_singSet _ _)
          (T.classDeg_pSet_self ha2 hab (i := T.a + 1) (by omega))
          (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s₀).1
      have g2 : classDeg T.toGraph (T.singSet s₀) D₀ = some 0 := by
        simpa [hsp_s0_a1, T.singEdge_irrefl] using classDeg_union_right
          (T.pSet_disjoint_singSet _ _)
          (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s₀).2
          (T.classDeg_singSet_singSet ha2 hab s₀ s₀)
      exact classDeg_union_left g1 g2
    rcases hunb_cls A₁ hA₁m hu_A1 with rfl | ⟨s, hns0, _, rfl⟩
    · exact not_isBalancedWrt_of_isUnbalancedWrt hu_A1 (isBalancedWrt_of_classDeg_some gD_self)
    · by_cases hs2 : s = s₂
      · subst hs2
        have g1 : classDeg T.toGraph D₀ (T.singSet s) = some 1 :=
          classDeg_union_left
            (by simpa [hsp_s2_a1] using
              (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s).1)
            (by simpa [hse_s0_s1] using T.classDeg_singSet_singSet ha2 hab s₀ s)
        exact not_isBalancedWrt_of_isUnbalancedWrt hu_A1 (isBalancedWrt_of_classDeg_some g1)
      · have g0 : classDeg T.toGraph D₀ (T.singSet s) = some 0 :=
          classDeg_union_left
            (by simpa [hsp_a1_other s hs2] using
              (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s).1)
            (by simpa [hse_s0_other s hs2] using T.classDeg_singSet_singSet ha2 hab s₀ s)
        exact not_isBalancedWrt_of_isUnbalancedWrt hu_A1 (isBalancedWrt_of_classDeg_some g0)
  · -- `s₂ ≠ s₁`: `IsSplitPair (j₀ - 1) {s₂} {s₁}`, then `IsSplitPair (j₀ - 2) D₀ {s₃}`!
    have hu_s2 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 1) hj1_lt) (T.singSet s₂) := by
      rw [hCr_j1']
      exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
        (by simpa [hsp_s2_a1] using
          (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s₂).1)
        (by simpa [hse_s0_other s₂ hs21] using T.classDeg_singSet_singSet ha2 hab s₀ s₂)
        (by decide)
    have hu_s1 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 1) hj1_lt) (T.singSet s₁) := by
      rw [hCr_j1']
      exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
        (by simpa [hsp_a1_other s₁ (Ne.symm hs21)] using
          (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s₁).1)
        (by simpa [hse_s0_s1] using T.classDeg_singSet_singSet ha2 hab s₀ s₁)
        (by decide)
    obtain ⟨hsp_j1, _, _⟩ := isSplitPair_of_two_unbalanced hT.isLR (by dsimp [j₀]; omega) hj1_lt
      (hsing_j1 s₂ hs2_ne_s0 hs2_nq) (hsing_j1 s₁ hs1_ne_s0 hs1_nq)
      (fun e ↦ hs21 (T.singSet_inj e)) hu_s2 hu_s1
    let W₁ := T.singSet s₂ ∪ T.singSet s₁
    have hW1_ne_univ : W₁ ≠ univ := fun e ↦ by
      obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a) (by omega)
      have hm : x ∈ W₁ := e ▸ mem_univ x
      obtain ⟨β, rfl⟩ :=
        (T.mem_pSet_iff (by omega)).1 hx; simp [W₁, LRTemplate.singSet_eq_singleton] at hm
    obtain ⟨hj0_ge3, _, _⟩ : 2 ≤ j₀ - 1 ∧ W₁ ≠ univ ∧
        ∀ u ∈ W₁, ∀ v ∈ W₁, T.toGraph.degree u = T.toGraph.degree v := by
      rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega) (by dsimp [j₀]; omega) hsp_j1 with
        ⟨_, hu, _⟩ | h
      · exact absurd hu hW1_ne_univ
      · exact h
    have hj2_lt : (j₀ - 2) + 1 < Fintype.card (LRVertex T) := by
      clear *- hj0_ge3 hj0_lt; dsimp [j₀]; omega
    have hj2_add : (j₀ - 2) + 1 = j₀ - 1 := by clear *- hj0_ge3; omega
    obtain ⟨_, _, _, hCr_j2, hπ_j2⟩ :=
      splitClass_eq_union_of_isSplitPair hT.isLR hj2_lt (hj2_add.symm ▸ hsp_j1)
    rw [Nat.add_sub_cancel, hj2_add] at hπ_j2
    have hCr_j2' : splitClass hT.isLR (j₀ - 2) hj2_lt = W₁ := by
      simpa only [Nat.add_sub_cancel] using hCr_j2
    have hD0_j2 : D₀ ∈ colorPartition T.toGraph (j₀ - 2) := by
      rw [hπ_j2]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hD0_j1⟩⟩)
      · have hc := congrArg Finset.card e
        rw [card_union_of_disjoint (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega),
          T.card_singSet, T.card_singSet] at hc; omega
      · have hc := congrArg Finset.card e
        rw [card_union_of_disjoint (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega),
          T.card_singSet, T.card_singSet] at hc; omega
    have gs2_D0 : classDeg T.toGraph (T.singSet s₂) D₀ = some 2 := by
      simpa [hsp_s2_a1, (T.singEdge_symm s₂ s₀).trans (hse_s0_other s₂ hs21)] using
        classDeg_union_right (T.pSet_disjoint_singSet _ _)
          (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s₂).2
          (T.classDeg_singSet_singSet ha2 hab s₂ s₀)
    have gs1_D0 : classDeg T.toGraph (T.singSet s₁) D₀ = some 1 := by
      simpa [hsp_a1_other s₁ (Ne.symm hs21), (T.singEdge_symm s₁ s₀).trans hse_s0_s1] using
        classDeg_union_right (T.pSet_disjoint_singSet _ _)
          (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s₁).2
          (T.classDeg_singSet_singSet ha2 hab s₁ s₀)
    have hu_D0_j2 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt) D₀ := by
      rw [hCr_j2']; exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
        gs2_D0 gs1_D0 (by decide)
    obtain ⟨B₂, hB2m, hB2ne, _, hsp_j2, _, _⟩ :=
      exists_splitPair_partner hT.isLR (by clear *- hj0_ge3; omega) hj2_lt hD0_j2 hu_D0_j2
    have hdiff_B2 : degInto T.toGraph B₂ (.inr s₁) = degInto T.toGraph B₂ (.inr s₂) + 1 := by
      have gs2_B : classDeg T.toGraph (T.singSet s₂) B₂ =
          some (degInto T.toGraph B₂ (.inr s₂)) := by
            rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left]
      have gs1_B : classDeg T.toGraph (T.singSet s₁) B₂ =
          some (degInto T.toGraph B₂ (.inr s₁)) := by
            rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left]
      have heq := (equal_opposite_deg_diff hT.isLR (by clear *- hj0_ge3; omega) hj2_lt hsp_j2
        (hj2_add.symm ▸ hsp_j1) gs2_D0 gs2_B gs1_D0 gs1_B).1
      clear *- heq; omega
    -- Show `B₂ = T.singSet s₃` with `s₃ ∉ {s₀, s₁, s₂}`, `E.singQ ≠ some s₃`,
    -- `T.singEdge s₁ s₃ = true`, `T.singEdge s₂ s₃ = false`:
    obtain ⟨s₃, hs3_ne_s0, hs3_ne_s2, hs3_ne_s1, hs3_nq, rfl, hse_s1_s3, hse_s2_s3⟩ :=
      E.l12_Pa1_deg3_intr_false_B2_sing hmax hd12 hs21 hs1_ne_s0 hs2_ne_s0 hs1_nq hs2_nq
        hsp_other_ch0 hπ_j1 hπ_j2 hB2m hB2ne hdiff_B2
    exact E.l12_Pa1_deg3_intr_false_step34 hmax hd12 hb2 hs1_ne_s0 hs2_ne_s0 hs3_ne_s0 hs3_ne_s2
      hs3_ne_s1 hs0_nq hs1_nq hs2_nq hs3_nq hkc_a1 hdeg_s0_3 hsp_s0_p hsp_s0_a hsp_s0_b
      hsp_other_ch0 ht1_props gD0_ch0 hse_s0_s1 hsp_s2_a1 hse_s1_s3 hse_s2_s3
      (hsp_a1_other s₃ hs3_ne_s2) (hse_s0_other s₃ hs3_ne_s1) hj0_ge3 hsp_j2 hπ_j1 hπ_j2
      hch_j1 hsing_j1

end DGT11Deg3A

end Papers.arxiv_2510_20802
