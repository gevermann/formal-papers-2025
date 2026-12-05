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

public import Papers.arxiv_2510_20802.MaxDegreeFourDGT11S3C

/-!
# Section 5 Case `d ∈ {ℓ + 1, ℓ + 2}`, Lemma 5.11 Shared Preparation Helpers

This module provides the shared backward-tracking helpers for **Lemma 5.11** (`lem:Pa+1sing`,
`main.tex:1314-1345`) under standard Lean axioms:
* `StandardEndData.l12_Pa1_partner_P0`: forces `E.d = T.ell + 2`, `T.sp s_end 0 = true`, and
  `IsSplitPair r (E.chainClass 0) (T.pSet 0)` after `D₀` merges with `s_end`.
* `StandardEndData.l12_Pa1_U_chain_prep`: establishes `deg(U) = 4`, `0 < E.lp + E.t`, and
  `IsSplitPair r_u U (E.chainClass 1)` for `U = E.chainClass 0 ∪ P_0`.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DGT11Prep

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

private lemma not_mem_pSet_inr' (T : LRTemplate) (s : Fin T.nS) (k : ℕ) :
    (.inr s : LRVertex T) ∉ T.pSet k := fun h ↦ by
  simp only [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at h
  split_ifs at h <;> simp at h

include hmax in
/-- Common helper for Lemma 5.11 (`deg = 3` and `deg = 4` branches): whenever `D₀ = P_{a+1} ∪ {s₀}`
merges with a singleton `s_end` (`D_part = D₀ ∪ {s_end}`) having `0` edges into `E.chainClass 0`,
the split pair of `D_part` at `r` must be `(E.chainClass 0, T.pSet 0)` with `E.d = T.ell + 2` and
`T.sp s_end 0 = true`. -/
theorem StandardEndData.l12_Pa1_partner_P0 (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2)
    (hb2 : T.b = T.a + 2) {s₀ s_end : Fin T.nS} (hsend_nq : E.singQ ≠ some s_end)
    (ht1_props : E.t = 1 → ∀ sq, E.singQ = some sq →
      T.sp sq (T.a + 1) = false ∧ T.sp s₀ (E.c - 1) = false ∧ T.singEdge sq s₀ = false)
    (hsp_send_ch0 : T.sp s_end (E.d - 1 - T.ell) = false ∧
      T.sp s_end T.a = false ∧ T.sp s_end T.b = false)
    (gD0_ch0 : classDeg T.toGraph (T.pSet (T.a + 1) ∪ T.singSet s₀) (E.chainClass 0) = some 2)
    {r : ℕ} (hr1 : 1 ≤ r) (hr_lt : r + 1 < Fintype.card (LRVertex T))
    (hsp_r : IsSplitPair T.toGraph (r + 1) (T.pSet (T.a + 1) ∪ T.singSet s₀) (T.singSet s_end))
    (hch0_mem : E.chainClass 0 ∈ colorPartition T.toGraph r)
    (hsub_part : ∀ C ∈ colorPartition T.toGraph r,
      C = (T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet s_end ∨
      C ∈ colorPartition T.toGraph (E.q - T.ell - 1) ∨
      (∃ u v : Fin T.nS, C = T.singSet u ∪ T.singSet v ∧ u ≠ s_end ∧ v ≠ s_end ∧
        u ≠ s₀ ∧ v ≠ s₀ ∧ T.singEdge u s_end = true ∧ T.singEdge v s_end = false))
    (hsend_ne_D0_self :
      degInto T.toGraph ((T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet s_end) (.inr s_end) ≤
      degInto T.toGraph ((T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet s_end) (.inr s₀) + 1) :
    E.d = T.ell + 2 ∧ T.sp s_end 0 = true ∧
      IsSplitPair T.toGraph r (E.chainClass 0) (T.pSet 0) := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, _, hchain0, _, _, hπ_j0⟩ := E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let p := E.d - 1 - T.ell
  let D₀ := T.pSet (T.a + 1) ∪ T.singSet s₀
  obtain ⟨hD0m, hsm, _, hCr, _⟩ := splitClass_eq_union_of_isSplitPair hT.isLR hr_lt hsp_r
  have hCr_r : splitClass hT.isLR r hr_lt = D₀ ∪ T.singSet s_end := by
    simpa only [Nat.add_sub_cancel] using hCr
  have gsend_ch0 : classDeg T.toGraph (T.singSet s_end) (E.chainClass 0) = some 0 := by
    rw [hchain0]; simp only [LRTemplate.c4_eq_union]; rw [Nat.sub_zero, Nat.add_zero]
    have d1 : Disjoint (T.pSet (E.d - 1 - T.ell)) (T.pSet T.a ∪ T.pSet T.b) :=
      disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
    have g1 : classDeg T.toGraph (T.singSet s_end) (T.pSet (E.d - 1 - T.ell)) = some 0 := by
      simpa [hsp_send_ch0.1] using
        (T.classDeg_pSet_singSet ha2 hab (i := E.d - 1 - T.ell) (by omega) s_end).2
    have g2 : classDeg T.toGraph (T.singSet s_end) (T.pSet T.a) = some 0 := by
      simpa [hsp_send_ch0.2.1] using
        (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s_end).2
    have g3 : classDeg T.toGraph (T.singSet s_end) (T.pSet T.b) = some 0 := by
      simpa [hsp_send_ch0.2.2] using
        (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s_end).2
    exact classDeg_union_right d1 g1 (classDeg_union_right (T.pSet_disjoint (by omega)) g2 g3)
  have hu_ch0 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR r hr_lt) (E.chainClass 0) := by
    rw [hCr_r]; exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
      gD0_ch0 gsend_ch0 (by decide)
  obtain ⟨B, hBm, hBne, _, hsp_B, _, _⟩ :=
    exists_splitPair_partner hT.isLR (by omega : 0 < r) hr_lt hch0_mem hu_ch0
  obtain ⟨_, dD, fdD⟩ := isBalancedWrt_iff.1 (isBalancedWrt_of_mem_succ hD0m hBm)
  have gD_B : classDeg T.toGraph D₀ B = some dD :=
    classDeg_eq_some_iff.2 ⟨⟨.inr s₀, mem_union_right _ (mem_singleton_self _)⟩, fdD⟩
  have gs_B : classDeg T.toGraph (T.singSet s_end) B = some (degInto T.toGraph B (.inr s_end)) := by
    rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left]
  have heq := (equal_opposite_deg_diff hT.isLR (by omega : 0 < r) hr_lt hsp_B hsp_r
    gD0_ch0 gD_B gsend_ch0 gs_B).1
  have hdiff2 : degInto T.toGraph B (.inr s_end) = dD + 2 := by omega
  rcases hsub_part B hBm with rfl | hBj0 | ⟨u, v, rfl, _, _, _, _, _, hvf⟩
  · exfalso
    have hs0_eq := fdD (.inr s₀) (mem_union_right _ (mem_singleton_self _))
    omega
  · rw [hπ_j0] at hBj0
    simp only [mem_union] at hBj0
    rcases hBj0 with ((hSing | hCh) | hP) | hMt
    · exfalso
      obtain ⟨s', _, rfl⟩ := mem_image.1 hSing
      have := degInto_le_card (G := T.toGraph) (T.singSet s') (.inr s_end)
      rw [T.card_singSet] at this; omega
    · exfalso
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hCh; rw [mem_Iic] at hk
      by_cases hk0 : k = 0
      · exact hBne (hk0 ▸ rfl)
      · have hch_eq : E.chainClass k = T.c6 E.d E.c (E.lp - k) := by
          simp [StandardEndData.chainClass_eq_ite, hk]
        have hsp_f : T.sp s_end (E.d - 1 - (E.lp - k)) = false ∧
            T.sp s_end (E.c + (E.lp - k)) = false ∧
            T.sp s_end (T.nP - 1 - (E.lp - k)) = false :=
          E.sp_c6_eq_false hmax (by omega) s_end hsend_nq
        have h0 : degInto T.toGraph (E.chainClass k) (.inr s_end) = 0 := by
          rw [hch_eq]; simp only [LRTemplate.c6_eq_union]
          have d1 : Disjoint (T.pSet (E.d - 1 - (E.lp - k)))
              (T.pSet (E.c + (E.lp - k)) ∪ T.pSet (T.nP - 1 - (E.lp - k))) :=
            disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
          have g := classDeg_union_right d1
            (T.classDeg_pSet_singSet ha2 hab (i := E.d - 1 - (E.lp - k)) (by omega) s_end).2
            (classDeg_union_right (T.pSet_disjoint (by omega))
              (T.classDeg_pSet_singSet ha2 hab (i := E.c + (E.lp - k)) (by omega) s_end).2
              (T.classDeg_pSet_singSet ha2 hab (i := T.nP - 1 - (E.lp - k)) (by omega) s_end).2)
          simpa [hsp_f.1, hsp_f.2.1, hsp_f.2.2] using
            (classDeg_eq_some_iff.1 g).2 (.inr s_end) (mem_singleton_self _)
        omega
    · obtain ⟨i, hi_f, rfl⟩ := mem_image.1 hP
      obtain ⟨hi_lt, hcond⟩ := mem_filter.1 hi_f; rw [mem_range] at hi_lt
      rcases hcond with hi0 | ⟨hia, hib⟩
      · have hd2 : E.d = T.ell + 2 := by omega
        have hi_eq : i = 0 := by omega
        subst hi_eq
        have g0 := (classDeg_eq_some_iff.1
          (T.classDeg_pSet_singSet ha2 hab (i := 0) hi_lt s_end).2).2
          (.inr s_end) (mem_singleton_self _)
        have hsp0 : T.sp s_end 0 = true := by
          cases b : T.sp s_end 0
          · simp only [b, Bool.toNat_false, Nat.mul_zero] at g0; omega
          · rfl
        exact ⟨hd2, hsp0, hsp_B⟩
      · exfalso
        have hi_eq : i = T.a + 1 := by omega
        subst hi_eq
        have hdisj : Disjoint (D₀ ∪ T.singSet s_end) (T.pSet (T.a + 1)) :=
          disjoint_of_mem_colorPartition (hCr_r ▸ (splitClass_spec hT.isLR hr_lt).1) hBm
            (fun e ↦ not_mem_pSet_inr' T s₀ (T.a + 1)
              (by rw [← e]; exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))))
        obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a + 1) (by omega)
        exact Finset.disjoint_left.1 hdisj (mem_union_left _ (mem_union_left _ hx)) hx
    · exfalso
      simp only [StandardEndData.mt_eq_cases] at hMt
      cases hsq : E.singQ with
      | none => simp [hsq] at hMt
      | some sq =>
        simp only [hsq, mem_singleton] at hMt; subst hMt
        have hspec := E.ht1_spec sq hsq
        have ht1 : E.t = 1 := hspec.1
        obtain ⟨hsq_a1, hs0_c1, hse_sq0⟩ := ht1_props ht1 sq hsq
        have hdD0 : dD = 0 := by
          have g0 : classDeg T.toGraph (T.singSet s₀) (T.pSet (E.c - 1) ∪ T.singSet sq) =
            some 0 := by
            simpa [hs0_c1, (T.singEdge_symm s₀ sq).trans hse_sq0] using
              classDeg_union_right (T.pSet_disjoint_singSet _ _)
                (T.classDeg_pSet_singSet ha2 hab (i := E.c - 1) (by omega) s₀).2
                (T.classDeg_singSet_singSet ha2 hab s₀ sq)
          have h1 := (classDeg_eq_some_iff.1 g0).2 (.inr s₀) (mem_singleton_self _)
          have h2 := fdD (.inr s₀) (mem_union_right _ (mem_singleton_self _)); omega
        have hM1_q : T.pSet (E.c - 1) ∪ T.singSet sq ∈ colorPartition T.toGraph E.q := by
          rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp)
        have hs_q1 : T.singSet s_end ∈ colorPartition T.toGraph (E.q - 1) := by
          rw [E.partition_q_pred]
          exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
            mem_image.2 ⟨s_end, mem_filter.2 ⟨mem_univ s_end, hsend_nq⟩, rfl⟩
        have he := eq_of_isBalancedWrt_of_subsets (isBalancedWrt_of_mem_succ
          (show T.pSet (E.c - 1) ∪ T.singSet sq ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
            rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hs_q1)
          subset_union_left subset_union_right
          (T.classDeg_pSet_singSet ha2 hab (i := E.c - 1) (by omega) s_end).1
          (T.classDeg_singSet_singSet ha2 hab sq s_end)
        have hd3 : degInto T.toGraph (T.pSet (E.c - 1) ∪ T.singSet sq) (.inr s_end) =
            3 * (T.sp s_end (E.c - 1)).toNat := by
          rw [degInto_union (T.pSet_disjoint_singSet _ _),
            (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := E.c - 1) (by omega)
              s_end).2).2 (.inr s_end) (mem_singleton_self _),
            (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s_end sq)).2
              (.inr s_end) (mem_singleton_self _), T.singEdge_symm s_end sq]
          cases b1 : T.sp s_end (E.c -
            1) <;> cases b2 : T.singEdge sq s_end <;> simp [b1, b2] at he ⊢
        cases b : T.sp s_end (E.c - 1) <;>
          simp only [b, Bool.toNat_false, Bool.toNat_true] at hd3 <;> omega
  · exfalso
    have hle1 : degInto T.toGraph (T.singSet u ∪ T.singSet v) (.inr s_end) ≤ 1 := by
      have hsub : degInto T.toGraph (T.singSet u ∪ T.singSet v) (.inr s_end) ≤
          degInto T.toGraph (T.singSet u) (.inr s_end) +
          degInto T.toGraph (T.singSet v) (.inr s_end) := by
        by_cases huv : u = v
        · subst huv; rw [union_idempotent]; omega
        · exact (degInto_union (T.singSet_disjoint huv) (.inr s_end)).le
      have gu : degInto T.toGraph (T.singSet u) (.inr s_end) ≤ 1 := by
        have := degInto_le_card (G := T.toGraph) (T.singSet u) (.inr s_end)
        rwa [T.card_singSet] at this
      have gv : degInto T.toGraph (T.singSet v) (.inr s_end) = 0 := by
        have g := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s_end v)).2
          (.inr s_end) (mem_singleton_self _)
        rw [T.singEdge_symm s_end v, hvf] at g; exact g
      omega
    omega

include hmax in
/-- Shared `U = E.chainClass 0 ∪ P_0` chain-step preparation for Lemma 5.11 `deg(D₀) = 4`:
given `IsSplitPair (r_u + 1) (E.chainClass 0) (T.pSet 0)` with `E.d = T.ell + 2`, proves
`deg(U) = 4`, `classDeg U D_part = some 1`, `degInto D_all = 1` on `U`, `0 < E.lp + E.t`,
`degInto (U ∪ D_all ∪ E.chainClass 1) = 4` on `U`, and `IsSplitPair r_u U (E.chainClass 1)`. -/
theorem StandardEndData.l12_Pa1_U_chain_prep (hd2 : E.d = T.ell + 2) (hb2 : T.b = T.a + 2)
    {s₀ s_end : Fin T.nS} (hsend_nq : E.singQ ≠ some s_end)
    (hkc_a1 : T.k22Count (T.a + 1) = 0)
    (hsp_s0_1 : T.sp s₀ 1 = true) (hsp_s0_a : T.sp s₀ T.a = false)
    (hsp_s0_b : T.sp s₀ T.b = false)
    (hsp_other_ch0 : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.sp s 1 = false ∧ T.sp s T.a = false ∧ T.sp s T.b = false)
    (hsend_0 : T.sp s_end 0 = true)
    {D_part D_all : Finset (LRVertex T)} {r_u : ℕ} (hru1 : 1 ≤ r_u)
    (hru_lt : r_u + 1 < Fintype.card (LRVertex T))
    (hDsub : D_part ⊆ D_all)
    (hD3sub : T.pSet (T.a + 1) ∪ T.singSet s₀ ∪ T.singSet s_end ⊆ D_part)
    (hD_nq : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∈ D_all → E.singQ ≠ some s)
    (hD_ch0 : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∈ D_all → s ≠ s₀ →
      T.sp s 1 = false ∧ T.sp s T.a = false ∧ T.sp s T.b = false)
    (hD_only_Pa1 : ∀ v ∈ D_all, ∀ i < T.nP, v ∈ T.pSet i → i = T.a + 1)
    (hsp_U : IsSplitPair T.toGraph (r_u + 1) (E.chainClass 0) (T.pSet 0))
    (hch1_ru : 0 < E.lp + E.t → E.chainClass 1 ∈ colorPartition T.toGraph r_u) :
    let U := E.chainClass 0 ∪ T.pSet 0
    0 < E.lp + E.t ∧
    (∀ x ∈ U, T.toGraph.degree x = 4) ∧
    classDeg T.toGraph U D_part = some 1 ∧
    (∀ x ∈ U, degInto T.toGraph D_all x = 1) ∧
    (∀ x ∈ U, degInto T.toGraph (U ∪ D_all ∪ if 0 < E.lp + E.t then E.chainClass 1 else ∅) x = 4) ∧
    IsSplitPair T.toGraph r_u U (E.chainClass 1) := by
  dsimp only []
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, _, hchain0, _, _, hπ_j0⟩ := E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hch0_eq : E.chainClass 0 = T.pSet 1 ∪ T.c4 0 := by
    simpa [show E.d - 1 - T.ell = 1 by omega] using hchain0
  let U := E.chainClass 0 ∪ T.pSet 0
  have hch_mem_j0 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph (E.q - T.ell - 1) :=
    fun k hk ↦ by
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
  have hdisj_ch0_P0 : Disjoint (E.chainClass 0) (T.pSet 0) := by
    rw [hch0_eq, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
    exact disjoint_union_left.2 ⟨T.pSet_disjoint (by omega),
      disjoint_union_left.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩
  have hU_ne_univ : U ≠ univ := fun e ↦ by
    have hm : (.inr s₀ : LRVertex T) ∈ U := e ▸ mem_univ _
    simp only [U, hch0_eq, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr', or_self] at hm
  obtain ⟨hch0_m1, hP0_m1, _, hCr_u, _⟩ := splitClass_eq_union_of_isSplitPair hT.isLR hru_lt hsp_U
  have hCr_u' : splitClass hT.isLR r_u hru_lt = U := by
    simpa only [Nat.add_sub_cancel] using hCr_u
  have hU_mem_ru : U ∈ colorPartition T.toGraph r_u := hCr_u' ▸ (splitClass_spec hT.isLR hru_lt).1
  obtain ⟨_, _, hsame_U⟩ : 2 ≤ r_u + 1 ∧ U ≠ univ ∧
      ∀ x ∈ U, ∀ y ∈ U, T.toGraph.degree x = T.toGraph.degree y := by
    rcases isSplitPair_dichotomy hT.isLR (by omega) hru_lt hsp_U with ⟨_, hu, _⟩ | h
    · exact absurd hu hU_ne_univ
    · exact h
  have hP0_cl_base : ∀ x ∈ T.pSet 0, degInto T.toGraph (E.chainClass 0 ∪ T.singSet s_end) x = 4 :=
    fun x hx ↦ by
      rw [degInto_union (by
        rw [hch0_eq, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
        exact disjoint_union_left.2 ⟨T.pSet_disjoint_singSet _ _,
          disjoint_union_left.2 ⟨T.pSet_disjoint_singSet _ _, T.pSet_disjoint_singSet _ _⟩⟩)]
      have gch : classDeg T.toGraph (T.pSet 0) (E.chainClass 0) = some 3 := by
        rw [hch0_eq]
        have d1 : Disjoint (T.pSet 1) (T.c4 0) := by
          rw [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
          exact disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
        exact classDeg_union_right d1
          (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl rfl))
          (T.classDeg_P0_c4_zero ha2 hab hb).1
      rw [(classDeg_eq_some_iff.1 gch).2 x hx,
        (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
          0) (by omega) s_end).1).2 x hx,
        hsend_0]; rfl
  have hdeg_P0 : ∀ x ∈ T.pSet 0, T.toGraph.degree x = 4 := fun x hx ↦ by
    have h1 := hP0_cl_base x hx ▸ degInto_le_degree (G :=
      T.toGraph) (E.chainClass 0 ∪ T.singSet s_end) x
    have h2 := hmax x; omega
  have hdeg_U4 : ∀ x ∈ U, T.toGraph.degree x = 4 := fun x hx ↦ by
    obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
    exact (hsame_U x hx x0 (mem_union_right _ hx0)).trans (hdeg_P0 x0 hx0)
  have hU_D_1 : ∀ (X : Finset (LRVertex T)),
      T.pSet (T.a + 1) ∪ T.singSet s₀ ∪ T.singSet s_end ⊆ X → X ⊆ D_all →
      ∀ x ∈ U, degInto T.toGraph X x = 1 := fun X hX_lo hX_hi x hx ↦ by
    have hge1 : 1 ≤ degInto T.toGraph X x := by
      rcases mem_union.1 hx with hc | hp0
      · rw [hch0_eq] at hc
        rcases mem_union.1 hc with h1 | hc4
        · have h1s := (classDeg_eq_some_iff.1
            (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s₀).1).2 x h1
          rw [hsp_s0_1] at h1s
          have hsub : T.singSet s₀ ⊆ X := (subset_union_right.trans subset_union_left).trans hX_lo
          exact (by simpa using h1s.ge : 1 ≤ degInto T.toGraph (T.singSet s₀) x).trans
            (degInto_mono (G := T.toGraph) hsub x)
        · rw [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero] at hc4
          rcases mem_union.1 hc4 with ha' | hb'
          · have ha1 := (classDeg_eq_some_iff.1
              (T.classDeg_pSet_consec ha2 hab (i := T.a) (j := T.a + 1) (by omega) (by omega)
                (Or.inl rfl))).2 x ha'
            have hsub : T.pSet (T.a + 1) ⊆ X :=
              (subset_union_left.trans subset_union_left).trans hX_lo
            exact (by omega : 1 ≤ degInto T.toGraph (T.pSet (T.a + 1)) x).trans
              (degInto_mono (G := T.toGraph) hsub x)
          · have hb1' := (classDeg_eq_some_iff.1
              (T.classDeg_pSet_consec ha2 hab (i := T.b) (j := T.a + 1) (by omega) (by omega)
                (Or.inr (by omega)))).2 x hb'
            have hsub : T.pSet (T.a + 1) ⊆ X :=
              (subset_union_left.trans subset_union_left).trans hX_lo
            exact (by omega : 1 ≤ degInto T.toGraph (T.pSet (T.a + 1)) x).trans
              (degInto_mono (G := T.toGraph) hsub x)
      · have h0s := (classDeg_eq_some_iff.1
          (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s_end).1).2 x hp0
        rw [hsend_0] at h0s
        have hsub : T.singSet s_end ⊆ X := subset_union_right.trans hX_lo
        exact (by simpa using h0s.ge : 1 ≤ degInto T.toGraph (T.singSet s_end) x).trans
          (degInto_mono (G := T.toGraph) hsub x)
    have hle1 : degInto T.toGraph D_all x ≤ 1 := by
      rcases mem_union.1 hx with hc | hp0
      · rw [hch0_eq] at hc
        rcases mem_union.1 hc with h1 | hc4
        · have hsub : T.toGraph.neighborFinset x ∩ D_all ⊆ {.inr s₀} := fun w hw ↦ by
            obtain ⟨hadj, hwD⟩ := mem_inter.1 hw
            rw [SimpleGraph.mem_neighborFinset] at hadj
            rcases w with ⟨j, β⟩ | s
            · exfalso
              have hj := hD_only_Pa1 _ hwD j.1 j.2 (by cases β <;> simp [LRTemplate.pSet_eq_dite,
                j.2,
                LRTemplate.pairSet_eq_pair])
              have g0 := (classDeg_eq_some_iff.1
                (T.classDeg_pSet_k22 ha2 hab (i := 1) (j := T.a + 1)
                  (by omega) (by omega) (by omega) (by omega) (by omega))).2 x h1
              rw [(T.k22_symm 1 (T.a + 1)).trans ((T.k22Count_eq_zero_iff (T.a + 1)).1 hkc_a1 1)]
                at g0
              have hpos : 0 < degInto T.toGraph (T.pSet (T.a + 1)) x :=
                card_pos.2 ⟨.inl (j, β), mem_inter.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 hadj,
                  hj ▸ (by cases β <;> simp [LRTemplate.pSet_eq_dite, j.2,
                    LRTemplate.pairSet_eq_pair])⟩⟩
              simp only [Bool.toNat_false, Nat.mul_zero] at g0; omega
            · by_cases hs : s = s₀
              · exact mem_singleton.2 (hs ▸ rfl)
              · exfalso
                obtain ⟨α, hx_eq⟩ := (T.mem_pSet_iff (by omega)).1 h1
                rw [hx_eq, T.toGraph_adj_iff ha2 hab] at hadj
                simp only [LRTemplate.adjBool_eq_match] at hadj
                have : T.sp s 1 = true := by
                  simpa [LRTemplate.sp_eq_dite, show 1 < T.nP by omega] using hadj
                rw [(hD_ch0 s hwD hs).1] at this; cases this
          exact (card_le_card hsub).trans (by simp)
        · rw [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero] at hc4
          have hsub : T.toGraph.neighborFinset x ∩ D_all ⊆
              T.toGraph.neighborFinset x ∩ T.pSet (T.a + 1) :=
            fun w hw ↦ by
              obtain ⟨hadj, hwD⟩ := mem_inter.1 hw
              rw [SimpleGraph.mem_neighborFinset] at hadj
              rcases w with ⟨j, β⟩ | s
              · have hj := hD_only_Pa1 _ hwD j.1 j.2 (by cases β <;> simp [LRTemplate.pSet_eq_dite,
                j.2,
                  LRTemplate.pairSet_eq_pair])
                exact mem_inter.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 hadj,
                  hj ▸ (by cases β <;> simp [LRTemplate.pSet_eq_dite, j.2,
                    LRTemplate.pairSet_eq_pair])⟩
              · exfalso
                have hsp_f : T.sp s T.a = false ∧ T.sp s T.b = false := by
                  by_cases hs : s = s₀
                  · exact hs ▸ ⟨hsp_s0_a, hsp_s0_b⟩
                  · exact ⟨(hD_ch0 s hwD hs).2.1, (hD_ch0 s hwD hs).2.2⟩
                rcases mem_union.1 hc4 with ha' | hb'
                · obtain ⟨α, hx_eq⟩ := (T.mem_pSet_iff (by omega)).1 ha'
                  rw [hx_eq, T.toGraph_adj_iff ha2 hab] at hadj
                  simp only [LRTemplate.adjBool_eq_match] at hadj
                  have : T.sp s T.a = true := by
                    simpa [LRTemplate.sp_eq_dite, show T.a < T.nP by omega] using hadj
                  rw [hsp_f.1] at this; cases this
                · obtain ⟨α, hx_eq⟩ := (T.mem_pSet_iff (by omega)).1 hb'
                  rw [hx_eq, T.toGraph_adj_iff ha2 hab] at hadj
                  simp only [LRTemplate.adjBool_eq_match] at hadj
                  have : T.sp s T.b = true := by
                    simpa [LRTemplate.sp_eq_dite, show T.b < T.nP by omega] using hadj
                  rw [hsp_f.2] at this; cases this
          have h1 : degInto T.toGraph (T.pSet (T.a + 1)) x = 1 := by
            rcases mem_union.1 hc4 with ha' | hb'
            · exact (classDeg_eq_some_iff.1
                (T.classDeg_pSet_consec ha2 hab (i := T.a) (j := T.a + 1) (by omega) (by omega)
                  (Or.inl rfl))).2 x ha'
            · exact (classDeg_eq_some_iff.1
                (T.classDeg_pSet_consec ha2 hab (i := T.b) (j := T.a + 1) (by omega) (by omega)
                  (Or.inr (by omega)))).2 x hb'
          exact (card_le_card hsub).trans h1.le
      · have hsub : T.toGraph.neighborFinset x ∩ D_all ⊆ {.inr s_end} := fun w hw ↦ by
          obtain ⟨hadj, hwD⟩ := mem_inter.1 hw
          rw [SimpleGraph.mem_neighborFinset] at hadj
          have hcl := (adj_mem_and_degInto_zero_of_degInto_eq_degree
            ((hP0_cl_base x hp0).trans (hdeg_P0 x hp0).symm)).1 w hadj
          rcases mem_union.1 hcl with h0 | hs
          · exfalso
            rcases w with ⟨j, β⟩ | s
            · have hj := hD_only_Pa1 _ hwD j.1 j.2 (by cases β <;> simp [LRTemplate.pSet_eq_dite,
              j.2,
                LRTemplate.pairSet_eq_pair])
              rw [hch0_eq] at h0
              rcases mem_union.1 h0 with h1 | hc4
              · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : T.a + 1 ≠ 1))
                  (hj ▸ (by cases β <;> simp [LRTemplate.pSet_eq_dite, j.2,
                    LRTemplate.pairSet_eq_pair])) h1
              · rw [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero] at hc4
                rcases mem_union.1 hc4 with ha' | hb'
                · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : T.a + 1 ≠ T.a))
                    (hj ▸ (by cases β <;> simp [LRTemplate.pSet_eq_dite, j.2,
                      LRTemplate.pairSet_eq_pair])) ha'
                · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : T.a + 1 ≠ T.b))
                    (hj ▸ (by cases β <;> simp [LRTemplate.pSet_eq_dite, j.2,
                      LRTemplate.pairSet_eq_pair])) hb'
            · rw [hch0_eq] at h0
              simp only [LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr', or_self] at h0
          · exact hs
        exact (card_le_card hsub).trans (by simp)
    exact le_antisymm ((degInto_mono (G := T.toGraph) hX_hi x).trans hle1) hge1
  have gU_Dpart : classDeg T.toGraph U D_part = some 1 :=
    classDeg_eq_some_iff.2 ⟨(T.pSet_nonempty (m := 0) (by omega)).mono subset_union_right,
      hU_D_1 D_part hD3sub hDsub⟩
  have hU_Dall := hU_D_1 D_all (hD3sub.trans hDsub) Subset.rfl
  have hK_pos_all : 0 < E.lp + E.t := by
    by_contra hK0
    have hK0' : E.lp + E.t = 0 := by omega
    have ha2' : T.a = 2 := by omega
    have hb4 : T.b = 4 := by omega
    have hnP5 : T.nP = 5 := by omega
    have hspc4 : T.spCount 4 = 0 := (T.spCount_eq_zero_iff 4).2 fun s ↦ by
      by_cases hs : s = s₀
      · exact hs ▸ hb4 ▸ hsp_s0_b
      · exact hb4 ▸ (hsp_other_ch0 s hs (fun e ↦ by have := (E.ht1_spec s e).1; omega)).2.2
    obtain ⟨x4, hx4⟩ := T.pSet_nonempty (m := 4) (by omega)
    have h4_mem : x4 ∈ U := by
      refine mem_union_left _ ?_
      rw [hch0_eq, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
      exact mem_union_right _ (mem_union_right _ (hb4.symm ▸ hx4))
    have hd4 := hdeg_U4 x4 h4_mem
    rw [T.degree_of_mem_pSet ha2 hab hb (by omega) hx4] at hd4
    simp only [LRTemplate.pairDegVal_eq_sum] at hd4
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show ¬ (4 + 1 < T.nP) by omega,
      show 4 = T.a ∨ 4 = T.b from Or.inr hb4.symm, ↓reduceIte, hspc4] at hd4
    have hkc4 : T.k22Count 4 = 1 := by
      cases b : T.intr 4 <;> simp only [b, Bool.toNat_false, Bool.toNat_true] at hd4 <;> omega
    obtain ⟨j, hj⟩ := card_pos.1 (by omega : 0 < T.k22Count 4)
    obtain ⟨hj_lt, hk4j⟩ := mem_filter.1 hj; rw [mem_range] at hj_lt
    have hj1 : j = 1 := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · rw [(hT.k22_zero_at_zero hmax 4).2] at hk4j; cases hk4j
      · rfl
      · rw [← ha2', (hT.k22_zero_at_a hmax 4).2] at hk4j; cases hk4j
      · rw [T.k22_clean 4 3 (Or.inl ⟨by decide, by decide⟩)] at hk4j; cases hk4j
      · rw [T.k22_clean 4 4 (Or.inl ⟨by decide, by decide⟩)] at hk4j; cases hk4j
    subst hj1
    have := (hT.interior_of_k22_eq_true hmax (by decide) (by omega)
      ((T.k22_symm 1 4).trans hk4j)).2.1 s₀
    rw [hsp_s0_1] at this; cases this
  have hP0_U : classDeg T.toGraph (T.pSet 0) U = some 3 := by
    refine classDeg_eq_some_iff.2 ⟨T.pSet_nonempty (by omega), fun x hx ↦ ?_⟩
    rw [degInto_union hdisj_ch0_P0]
    have gch : classDeg T.toGraph (T.pSet 0) (E.chainClass 0) = some 3 := by
      rw [hch0_eq]
      have d1 : Disjoint (T.pSet 1) (T.c4 0) := by
        rw [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
        exact disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
      exact classDeg_union_right d1
        (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl rfl))
        (T.classDeg_P0_c4_zero ha2 hab hb).1
    have h0 : degInto T.toGraph (T.pSet 0) x = 0 :=
      (adj_mem_and_degInto_zero_of_degInto_eq_degree
        ((hP0_cl_base x hx).trans (hdeg_P0 x hx).symm)).2 (T.pSet 0)
        (disjoint_union_left.2 ⟨hdisj_ch0_P0, T.pSet_disjoint_singSet _ _ |>.symm⟩)
    rw [(classDeg_eq_some_iff.1 gch).2 x hx, h0]
  have hP0_ch1 : classDeg T.toGraph (T.pSet 0) (E.chainClass 1) = some 0 := by
    refine classDeg_eq_some_iff.2 ⟨T.pSet_nonempty (by omega), fun x hx ↦ ?_⟩
    have hdisj : Disjoint (E.chainClass 0 ∪ T.singSet s_end) (E.chainClass 1) := by
      refine disjoint_union_left.2
        ⟨disjoint_of_mem_colorPartition (hch_mem_j0 0 (Nat.zero_le _)) (hch_mem_j0 1 hK_pos_all)
          (fun e ↦ by have := E.chainClass_inj (Nat.zero_le _) hK_pos_all e; omega),
         disjoint_singleton_left.2 fun hm ↦ ?_⟩
      simp only [StandardEndData.chainClass_eq_ite] at hm; split_ifs at hm with h1l
      · simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr', or_self] at hm
      · cases hsq : E.singQ with
        | none => simp [hsq] at hm
        | some sq =>
          simp only [hsq, mem_union] at hm
          rcases hm with hp | hs
          · exact not_mem_pSet_inr' T s_end _ hp
          · exact hsend_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
    exact (adj_mem_and_degInto_zero_of_degInto_eq_degree
      ((hP0_cl_base x hx).trans (hdeg_P0 x hx).symm)).2 _ hdisj
  have gch0_ch1 := (E.chainClass_consec hmax (m := 0) hK_pos_all).1
  have hstep_pos : 1 ≤ E.chainStepDeg 0 := E.chainStepDeg_pos 0
  have hU_ne_ch1 : U ≠ E.chainClass 1 := fun e ↦ by
    have h0m : (.inl (⟨0, by omega⟩, false) : LRVertex T) ∈ T.pSet 0 := by
      simp [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair, show 0 < T.nP by omega]
    have hm : (.inl (⟨0, by omega⟩, false) : LRVertex T) ∈ E.chainClass 1 := by
      rw [← e]; exact mem_union_right _ h0m
    simp only [StandardEndData.chainClass_eq_ite] at hm; split_ifs at hm with h1l
    · simp only [LRTemplate.c6_eq_union, mem_union] at hm
      rcases hm with h | h | h <;> exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega)) h0m h
    · cases hsq : E.singQ with
      | none => simp [hsq] at hm
      | some sq =>
        simp only [hsq, mem_union] at hm
        rcases hm with hp | hs
        · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega)) h0m hp
        · simp [LRTemplate.singSet_eq_singleton] at hs
  have hdisj_U_ch1 : Disjoint U (E.chainClass 1) :=
    disjoint_of_mem_colorPartition hU_mem_ru (hch1_ru hK_pos_all) hU_ne_ch1
  have hdisj_U_Dall : Disjoint U D_all := by
    refine Finset.disjoint_left.2 fun v hvU hvD ↦ ?_
    rcases v with ⟨j, β⟩ | s
    · have hj := hD_only_Pa1 _ hvD j.1 j.2 (by cases β <;> simp [LRTemplate.pSet_eq_dite, j.2,
        LRTemplate.pairSet_eq_pair])
      rcases mem_union.1 hvU with hc | hp0
      · rw [hch0_eq] at hc
        rcases mem_union.1 hc with h1 | hc4
        · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : T.a + 1 ≠ 1))
            (hj ▸ (by cases β <;> simp [LRTemplate.pSet_eq_dite, j.2,
              LRTemplate.pairSet_eq_pair])) h1
        · rw [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero] at hc4
          rcases mem_union.1 hc4 with ha' | hb'
          · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : T.a + 1 ≠ T.a))
              (hj ▸ (by cases β <;> simp [LRTemplate.pSet_eq_dite, j.2,
                LRTemplate.pairSet_eq_pair])) ha'
          · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : T.a + 1 ≠ T.b))
              (hj ▸ (by cases β <;> simp [LRTemplate.pSet_eq_dite, j.2,
                LRTemplate.pairSet_eq_pair])) hb'
      · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : T.a + 1 ≠ 0))
          (hj ▸ (by cases β <;> simp [LRTemplate.pSet_eq_dite, j.2,
            LRTemplate.pairSet_eq_pair])) hp0
    · simp only [U, hch0_eq, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr', or_self] at hvU
  have hdisj_Dall_ch1 : Disjoint D_all (E.chainClass 1) := by
    refine Finset.disjoint_left.2 fun v hvD hv1 ↦ ?_
    rcases v with ⟨j, β⟩ | s
    · have hj := hD_only_Pa1 _ hvD j.1 j.2 (by cases β <;> simp [LRTemplate.pSet_eq_dite, j.2,
        LRTemplate.pairSet_eq_pair])
      have hvPa1 : (.inl (j, β) : LRVertex T) ∈ T.pSet (T.a + 1) :=
        hj ▸ (by cases β <;> simp [LRTemplate.pSet_eq_dite, j.2, LRTemplate.pairSet_eq_pair])
      simp only [StandardEndData.chainClass_eq_ite] at hv1; split_ifs at hv1 with h1l
      · simp only [LRTemplate.c6_eq_union, mem_union] at hv1
        rcases hv1 with h | h | h <;>
          exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega)) hvPa1 h
      · cases hsq : E.singQ with
        | none => simp [hsq] at hv1
        | some sq =>
          simp only [hsq, mem_union] at hv1
          rcases hv1 with hp | hs
          · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega)) hvPa1 hp
          · simp [LRTemplate.singSet_eq_singleton] at hs
    · simp only [StandardEndData.chainClass_eq_ite] at hv1; split_ifs at hv1 with h1l
      · simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr', or_self] at hv1
      · cases hsq : E.singQ with
        | none => simp [hsq] at hv1
        | some sq =>
          simp only [hsq, mem_union] at hv1
          rcases hv1 with hp | hs
          · exact not_mem_pSet_inr' T s _ hp
          · exact hD_nq s hvD ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
  obtain ⟨_, dch0_U, fdch0_U⟩ := isBalancedWrt_iff.1 (isBalancedWrt_of_mem_succ hch0_m1 hU_mem_ru)
  have gch0_U : classDeg T.toGraph (E.chainClass 0) U = some dch0_U :=
    classDeg_eq_some_iff.2 ⟨E.chainClass_nonempty (Nat.zero_le _), fdch0_U⟩
  have hdch0_lt3 : dch0_U ≤ 3 - E.chainStepDeg 0 := by
    obtain ⟨x0, hx0⟩ := E.chainClass_nonempty (m := 0) (Nat.zero_le _)
    have hsum := degInto_le_degree (G := T.toGraph) (U ∪ D_all ∪ E.chainClass 1) x0
    rw [degInto_union (disjoint_union_left.2 ⟨hdisj_U_ch1, hdisj_Dall_ch1⟩),
      degInto_union hdisj_U_Dall, fdch0_U x0 hx0, hU_Dall x0 (mem_union_left _ hx0),
      (classDeg_eq_some_iff.1 gch0_ch1).2 x0 hx0, hdeg_U4 x0 (mem_union_left _ hx0)] at hsum
    omega
  have hu_U : IsUnbalancedWrt T.toGraph (splitClass hT.isLR r_u hru_lt) U := by
    rw [hCr_u']
    exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gch0_U hP0_U (by omega)
  have hu_ch1 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR r_u hru_lt) (E.chainClass 1) := by
    rw [hCr_u']
    exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
      gch0_ch1 hP0_ch1 (by omega)
  have hsp_ru : IsSplitPair T.toGraph r_u U (E.chainClass 1) :=
    (isSplitPair_of_two_unbalanced hT.isLR (by omega) hru_lt hU_mem_ru (hch1_ru hK_pos_all)
      hU_ne_ch1 hu_U hu_ch1).1
  have hdch0_eq : dch0_U + E.chainStepDeg 0 = 3 := by
    have heq := (equal_opposite_deg_diff hT.isLR (by omega) hru_lt hsp_ru hsp_U
      gch0_U gch0_ch1 hP0_U hP0_ch1).1
    omega
  have hU_cl_step : ∀ x ∈ U,
      degInto T.toGraph (U ∪ D_all ∪ if 0 < E.lp + E.t then E.chainClass 1 else ∅) x = 4 := by
    intro x hx
    simp only [hK_pos_all, ↓reduceIte]
    rw [degInto_union (disjoint_union_left.2 ⟨hdisj_U_ch1, hdisj_Dall_ch1⟩),
      degInto_union hdisj_U_Dall, hU_Dall x hx]
    rcases mem_union.1 hx with hc | hp0
    · rw [fdch0_U x hc, (classDeg_eq_some_iff.1 gch0_ch1).2 x hc]; omega
    · rw [(classDeg_eq_some_iff.1 hP0_U).2 x hp0, (classDeg_eq_some_iff.1 hP0_ch1).2 x hp0]
  exact ⟨hK_pos_all, hdeg_U4, gU_Dpart, hU_Dall, hU_cl_step, hsp_ru⟩

end DGT11Prep

end Papers.arxiv_2510_20802
