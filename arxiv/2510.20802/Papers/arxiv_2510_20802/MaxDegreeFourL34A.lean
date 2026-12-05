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


public import Papers.arxiv_2510_20802.MaxDegreeFourL34Setup2

/-!
# Section 5 Case `d ∈ {ℓ + 3, ℓ + 4}`: `ℓ + t = 0` Cases (`MaxDegreeFourL34A`)

Proves `StandardEndData.lem_l34_lp0_t0` for **Lemma 5.15** (`main.tex:1491-1576`) under standard
Lean axioms:
* `E.d = 3, E.lp = 0, E.t = 0` → `sporadicDeg34 10`.
* `E.d = 4, E.lp = 0, E.t = 0` → `evenLR23_1`, `oddLR23_1`, and `graphDeg13`.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section L34A

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

include hmax in
private lemma lem_l34_lp0_t0_sp_ch0 (hd34 : E.d = T.ell + 3 ∨ E.d = T.ell + 4)
    (hlp0 : E.lp = 0) (ht0 : E.t = 0) :
    ∀ s : Fin T.nS,
      T.sp s (E.d - 1 - T.ell) = false ∧ T.sp s T.a = false ∧ T.sp s T.b = false := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, hj0_ge1, hj0_lt, hchain0, _, hCr_eq, hπ_j0⟩ :=
    E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨_, _, hsp_j0, _, _, _, _, _, _, _, _⟩ := E.l34_setup hmax hd34
  let j₀ := E.q - T.ell - 1
  let p := E.d - 1 - T.ell
  have hsq_n : E.singQ = none := E.hsingQ.1 ht0
  intro s
  have hs_j0 : T.singSet s ∈ colorPartition T.toGraph j₀ := by
    rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
      mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, by simp [hsq_n]⟩, rfl⟩
  have hbal : IsBalancedWrt T.toGraph (E.chainClass 0) (T.singSet s) := by
    by_contra hnb
    have hu := (isBalancedWrt_or_isUnbalancedWrt
      (E.chainClass_nonempty (Nat.zero_le _)) _).resolve_left hnb
    have hm := (((lem_work_backwards hT.isLR hT.hcard_gt1 hj0_lt).2
      hj0_ge1 hsp_j0).1 _ hs_j0).1 (by rwa [hCr_eq hj0_lt])
    rcases hm with e | e <;>
      exact not_mem_pSet_inr_l34 T s _ (by rw [← e]; exact mem_singleton_self _)
  have e1 := eq_of_isBalancedWrt_of_subsets hbal (hchain0 ▸ subset_union_left)
    (hchain0 ▸ (subset_union_left.trans subset_union_right))
    (T.classDeg_pSet_singSet ha2 hab (i := p) (by omega) s).1
    (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s).1
  have e2 := eq_of_isBalancedWrt_of_subsets hbal
    (hchain0 ▸ (subset_union_left.trans subset_union_right))
    (hchain0 ▸ (subset_union_right.trans subset_union_right))
    (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s).1
    (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s).1
  cases bp : T.sp s p <;> cases ba : T.sp s T.a <;> cases bb : T.sp s T.b
  · exact ⟨rfl, rfl, rfl⟩
  · simp only [bp, ba, bb, Bool.toNat_false, Bool.toNat_true] at e1 e2; omega
  · simp only [bp, ba, bb, Bool.toNat_false, Bool.toNat_true] at e1 e2; omega
  · simp only [bp, ba, bb, Bool.toNat_false, Bool.toNat_true] at e1 e2; omega
  · simp only [bp, ba, bb, Bool.toNat_false, Bool.toNat_true] at e1 e2; omega
  · simp only [bp, ba, bb, Bool.toNat_false, Bool.toNat_true] at e1 e2; omega
  · simp only [bp, ba, bb, Bool.toNat_false, Bool.toNat_true] at e1 e2; omega
  · exfalso
    have hsub : ({p, T.a, T.b} : Finset ℕ) ⊆ (range T.nP).filter (fun i ↦ T.sp s i) := by
      intro i hi; simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact mem_filter.2 ⟨mem_range.2 (by omega), bp⟩
      · exact mem_filter.2 ⟨mem_range.2 (by omega), ba⟩
      · exact mem_filter.2 ⟨mem_range.2 (by omega), bb⟩
    have hle := card_le_card hsub
    rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
      card_pair (by omega)] at hle
    have hd_s := T.degree_sing_eq ha2 hab s
    have hle4 := hmax (.inr s)
    simp only [LRTemplate.singPairCount_eq_card] at hd_s
    omega

include hmax in
private lemma lem_l34_lp0_t0_d3 (hd3 : E.d = T.ell + 3) (hlp0 : E.lp = 0) (ht0 : E.t = 0) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, hj0_ge1, hj0_lt, hchain0, _, hCr_eq, hπ_j0⟩ :=
    E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨hb1, hk_pm_b, hsp_j0, hj0_ge2, hsp_j1, hi0, hipm, hspc0, hspcm, hkcm, hdeg_U0_3⟩ :=
    E.l34_setup hmax (Or.inl hd3)
  have hsp_ch0_0 := lem_l34_lp0_t0_sp_ch0 E hmax (Or.inl hd3) hlp0 ht0
  let j₀ := E.q - T.ell - 1
  let p := E.d - 1 - T.ell
  let U₀ := T.pSet 0 ∪ T.pSet (p - 1)
  let W := U₀ ∪ E.chainClass 0
  have hp2 : p = 2 := by dsimp [p]; omega
  have hnP5 : T.nP = 5 := by omega
  have ha3 : T.a = 3 := by omega
  have hb4 : T.b = 4 := by omega
  have hipm1 : T.intr 1 = true := by
    simpa [show E.d - 1 - T.ell - 1 = 1 by dsimp [p] at hp2; omega] using hipm
  have hkcm1 : T.k22Count 1 = 0 := by
    simpa [show E.d - 1 - T.ell - 1 = 1 by dsimp [p] at hp2; omega] using hkcm
  have hW_all_pairs : ∀ i < 5, T.pSet i ⊆ W := fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · exact subset_union_left.trans subset_union_left
    · rw [show (1 : ℕ) = p - 1 by omega]; exact subset_union_right.trans subset_union_left
    · rw [show (2 : ℕ) = E.d - 1 - T.ell by dsimp [p] at hp2; omega]
      exact (show T.pSet (E.d - 1 - T.ell) ⊆ E.chainClass 0 by
        rw [hchain0]; exact subset_union_left).trans subset_union_right
    · rw [← ha3]
      exact ((show T.pSet T.a ⊆ T.c4 0 from subset_union_left).trans
        (by rw [hchain0]; exact subset_union_right)).trans subset_union_right
    · rw [← hb4]
      exact ((show T.pSet T.b ⊆ T.c4 0 from subset_union_right).trans
        (by rw [hchain0]; exact subset_union_right)).trans subset_union_right
  have hW_cl : ∀ x ∈ W, degInto T.toGraph W x = T.toGraph.degree x := fun x hx ↦
    degInto_eq_degree_of_adj_mem fun w hadj ↦ by
      rcases w with ⟨j, β⟩ | s
      · exact hW_all_pairs j.1 (hnP5 ▸ j.2)
          (by cases β <;> simp [LRTemplate.pSet_eq_dite, j.2, LRTemplate.pairSet_eq_pair])
      · exfalso
        rcases mem_union.1 hx with hU | hc
        · rcases mem_union.1 hU with h0 | h1
          · obtain ⟨β, rfl⟩ := (T.mem_pSet_iff (by omega)).1 h0
            rw [T.toGraph_adj_iff ha2 hab] at hadj
            have : T.sp s 0 = true := by
              simpa [LRTemplate.adjBool_eq_match, LRTemplate.sp_eq_dite,
                show 0 < T.nP by omega] using hadj
            rw [(T.spCount_eq_zero_iff 0).1 hspc0 s] at this; cases this
          · obtain ⟨β, rfl⟩ := (T.mem_pSet_iff (by omega)).1 h1
            rw [T.toGraph_adj_iff ha2 hab] at hadj
            have : T.sp s (p - 1) = true := by
              simpa [LRTemplate.adjBool_eq_match, LRTemplate.sp_eq_dite, show p -
                1 < T.nP by omega] using hadj
            rw [(T.spCount_eq_zero_iff (p - 1)).1 hspcm s] at this; cases this
        · rw [hchain0] at hc; simp only [LRTemplate.c4_eq_union, mem_union] at hc
          rcases hc with h2 | h3 | h4
          · obtain ⟨β, rfl⟩ := (T.mem_pSet_iff (by omega)).1 h2
            rw [T.toGraph_adj_iff ha2 hab] at hadj
            have : T.sp s p = true := by
              simpa [LRTemplate.adjBool_eq_match, LRTemplate.sp_eq_dite,
                show p < T.nP by omega] using hadj
            rw [(hsp_ch0_0 s).1] at this; cases this
          · obtain ⟨β, rfl⟩ := (T.mem_pSet_iff (by omega)).1 h3
            rw [T.toGraph_adj_iff ha2 hab] at hadj
            have : T.sp s T.a = true := by
              simpa [LRTemplate.adjBool_eq_match, LRTemplate.sp_eq_dite,
                show T.a < T.nP by omega] using hadj
            rw [(hsp_ch0_0 s).2.1] at this; cases this
          · obtain ⟨β, rfl⟩ := (T.mem_pSet_iff (by omega)).1 h4
            rw [T.toGraph_adj_iff ha2 hab] at hadj
            have : T.sp s T.b = true := by
              simpa [LRTemplate.adjBool_eq_match, LRTemplate.sp_eq_dite,
                show T.b < T.nP by omega] using hadj
            rw [(hsp_ch0_0 s).2.2] at this; cases this
  have hW_univ : W = univ := by
    by_contra hne
    exact not_degInto_eq_degree_of_isLongRefinement hT.isLR
      ⟨(T.pSet_nonempty (m := 0) (by omega)).choose,
       mem_union_left _ (mem_union_left _ (T.pSet_nonempty (m := 0) (by omega)).choose_spec)⟩
      hne hW_cl
  have hnS0 : T.nS = 0 := by
    by_contra hne
    have hmem : (.inr ⟨0, by omega⟩ : LRVertex T) ∈ W := hW_univ ▸ mem_univ _
    rcases mem_union.1 hmem with hU | hc
    · rcases mem_union.1 hU with h0 | h1 <;> exact not_mem_pSet_inr_l34 T _ _ ‹_›
    · rw [hchain0] at hc; simp only [LRTemplate.c4_eq_union, mem_union] at hc
      rcases hc with h | h | h <;> exact not_mem_pSet_inr_l34 T _ _ ‹_›
  have hch0_deg_ne3 : ∃ x ∈ E.chainClass 0, T.toGraph.degree x ≠ 3 := by
    by_contra hall; push Not at hall
    exact not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
      ⟨(T.pSet_nonempty (m := 0) (by omega)).choose, mem_univ _⟩ (S := univ) (d := 3) fun v _ ↦ by
        have hv : v ∈ W := hW_univ ▸ mem_univ v
        have hd3' : T.toGraph.degree v = 3 := by
          rcases mem_union.1 hv with hU | hc; exacts [hdeg_U0_3 v hU, hall v hc]
        exact ⟨by rw [degInto_univ]; exact hd3', hd3'⟩
  have hdeg_ch0_same : ∀ x ∈ E.chainClass 0, ∀ y ∈ E.chainClass 0,
      T.toGraph.degree x = T.toGraph.degree y := fun x hx y hy ↦
    degree_eq_of_mem_colorPartition (by omega) hsp_j1.mem_right hx hy
  have hdeg_ch0_4 : ∀ x ∈ E.chainClass 0, T.toGraph.degree x = 4 := fun x hx ↦ by
    obtain ⟨x3, hx3⟩ := T.pSet_nonempty (m := 3) (by omega)
    have hx3_ch0 : x3 ∈ E.chainClass 0 :=
      hchain0 ▸ mem_union_right _ (mem_union_left _ (ha3 ▸ hx3))
    have hge3 : 3 ≤ T.toGraph.degree x3 := by
      rw [T.degree_of_mem_pSet ha2 hab hb (by omega) hx3]
      simp only [LRTemplate.pairDegVal_eq_sum]
      simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show (3 : ℕ) + 1 < T.nP by omega, ↓reduceIte,
        ha3, true_or]
      omega
    obtain ⟨y, hy, hne3⟩ := hch0_deg_ne3
    have hxy := hdeg_ch0_same x hx y hy
    have hx3y := hdeg_ch0_same x3 hx3_ch0 y hy
    have := hmax y; omega
  have hk24 : T.k22 2 4 = true := by
    cases b : T.k22 2 4
    · exfalso
      obtain ⟨x2, hx2⟩ := T.pSet_nonempty (m := 2) (by omega)
      have hx2' : x2 ∈ E.chainClass 0 := hchain0 ▸ mem_union_left _
        (by rw [show E.d - 1 - T.ell = 2 by dsimp [p] at hp2; omega]; exact hx2)
      have hd2 := (hdeg_ch0_4 x2 hx2').symm.trans
        (T.degree_of_mem_pSet ha2 hab hb (by omega) hx2)
      have hkc2 : T.k22Count 2 = 0 := by
        rw [T.k22Count_eq_zero_iff]; intro j
        by_cases hj : j < 5
        · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨
            j = 4) with rfl | rfl | rfl | rfl | rfl
          · exact (hT.k22_zero_at_zero hmax 2).2
          · exact T.k22_clean 2 1 (Or.inl ⟨by omega, by omega⟩)
          · exact T.k22_clean 2 2 (Or.inl ⟨by omega, by omega⟩)
          · exact T.k22_clean 2 3 (Or.inl ⟨by omega, by omega⟩)
          · exact b
        · simp [LRTemplate.k22_eq_dite, show ¬ (j < T.nP) by omega]
      simp only [LRTemplate.pairDegVal_eq_sum] at hd2
      simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 2 + 1 < T.nP by omega, ↓reduceIte,
        show 2 ≠ T.a by omega, show 2 ≠ T.b by omega, or_self, hkc2,
        (T.spCount_eq_zero_iff 2).2 fun s ↦ by exact absurd s.2 (by omega)] at hd2
      cases b2 : T.intr 2 <;> simp only [b2, Bool.toNat_false, Bool.toNat_true] at hd2 <;> omega
    · rfl
  have hi2 : T.intr 2 = false := (hT.interior_of_k22_eq_true hmax (by omega) (by omega) hk24).1
  have hi4 : T.intr 4 = false := by
    obtain ⟨x4, hx4⟩ := T.pSet_nonempty (m := 4) (by omega)
    have hx4_ch0 : x4 ∈ E.chainClass 0 :=
      hchain0 ▸ mem_union_right _ (mem_union_right _ (hb4 ▸ hx4))
    have hd4 := (hdeg_ch0_4 x4 hx4_ch0).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hx4)
    have hkc4 : 1 ≤ T.k22Count 4 := by
      simp only [LRTemplate.k22Count_eq_card]
      exact card_pos.2 ⟨2, mem_filter.2 ⟨mem_range.2 (by omega),
        (T.k22_symm 4 2).trans hk24⟩⟩
    simp only [LRTemplate.pairDegVal_eq_sum] at hd4
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show ¬ (4 + 1 < T.nP) by omega, ↓reduceIte,
      hb4, or_true] at hd4
    cases b4 : T.intr 4
    · rfl
    · simp only [b4, Bool.toNat_true] at hd4; omega
  have hi3 : T.intr 3 = true := by
    obtain ⟨x3, hx3⟩ := T.pSet_nonempty (m := 3) (by omega)
    have hd3' := (hdeg_ch0_4 x3 (hchain0 ▸ mem_union_right _
      (mem_union_left _ (ha3 ▸ hx3)))).symm.trans (T.degree_of_mem_pSet ha2 hab hb (by omega) hx3)
    simp only [LRTemplate.pairDegVal_eq_sum] at hd3'
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 3 + 1 < T.nP by omega, ↓reduceIte,
      ha3, true_or, (T.spCount_eq_zero_iff 3).2 fun s ↦ by exact absurd s.2 (by omega),
      (T.k22Count_eq_zero_iff 3).2 fun j ↦ (ha3 ▸ hT.k22_zero_at_a hmax j).1] at hd3'
    cases b : T.intr 3
    · simp only [b, Bool.toNat_false] at hd3'; omega
    · rfl
  refine IsClassifiedMax4.of_sporadic34 10 (by decide) ?_
  simp only [sporadicDeg34_eq_cases]
  exact T.iso_mkLRTemplate hnP5 ha3 hb4 (finCongr hnS0)
    (fun i hi ↦ by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
      · simp [hi0]
      · simp [hipm1]
      · simp [hi2]
      · simp [hi3]
      · simp [hi4])
    (fun i hi j hj _ ↦ by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨
        i = 4) with rfl | rfl | rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨
        j = 4) with rfl | rfl | rfl | rfl | rfl <;>
      first
      | (rw [(hT.k22_zero_at_zero hmax _).1]; decide)
      | (rw [(hT.k22_zero_at_zero hmax _).2]; decide)
      | (rw [(T.k22Count_eq_zero_iff 1).1 hkcm1 _]; decide)
      | (rw [(T.k22_symm _ 1).trans ((T.k22Count_eq_zero_iff 1).1 hkcm1 _)]; decide)
      | (rw [hk24]; decide)
      | (rw [(T.k22_symm 4 2).trans hk24]; decide)
      | (rw [T.k22_clean _ _ (Or.inl ⟨by omega, by omega⟩)]; decide))
    (fun s _ _ ↦ absurd s.2 (by omega))
    (fun s _ _ ↦ absurd s.2 (by omega))

include hT in
private lemma lem_l34_lp0_t0_d4_deg13 {j₀ : ℕ}
    {P_all W : Finset (LRVertex T)} {s : Fin T.nS}
    (hnP6 : T.nP = 6) (ha4 : T.a = 4) (hb5 : T.b = 5)
    (hi0 : T.intr 0 = false) (hi1 : T.intr 1 = false) (hipm2 : T.intr 2 = true)
    (hi_W : T.intr 3 = true ∧ T.intr 4 = false ∧ T.intr 5 = true)
    (hkc_all : ∀ i < 6, T.k22Count i = 0)
    (hsp_s1 : T.sp s 1 = true)
    (hs_uniq : ∀ u : Fin T.nS, T.sp u 1 = true → u = s)
    (hsp_all_f : ∀ u : Fin T.nS, ∀ i < 6, i ≠ 1 → T.sp u i = false)
    (hPall_eq : P_all = W ∪ T.pSet 1) (hdisj_WP1 : Disjoint W (T.pSet 1))
    (hP_all_pairs : ∀ i < 6, T.pSet i ⊆ P_all)
    (hPall_no_sing : ∀ u : Fin T.nS, (.inr u : LRVertex T) ∉ P_all)
    (hdeg_Pall3 : ∀ x ∈ P_all, T.toGraph.degree x = 3)
    (hPall_cl_Ps : ∀ x ∈ P_all, degInto T.toGraph (P_all ∪ T.singSet s) x = 3)
    (gW_s : classDeg T.toGraph W (T.singSet s) = some 0)
    (hj0_lt : j₀ < Fintype.card (LRVertex T)) (hj3_ge2 : 2 ≤ j₀ - 3)
    (hsp_j3 : IsSplitPair T.toGraph (j₀ - 3) P_all (T.singSet s))
    (hu_j3 : ∀ u : Fin T.nS, T.singSet u ∈ colorPartition T.toGraph (j₀ - 3))
    (hsame_Ps : ∀ x ∈ P_all ∪ T.singSet s, ∀ y ∈ P_all ∪ T.singSet s,
      T.toGraph.degree x = T.toGraph.degree y) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab
  have hdeg_s3 : T.toGraph.degree (.inr s) = 3 := by
    obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
    exact (hsame_Ps (.inr s) (mem_union_right _ (mem_singleton_self _)) x0
      (mem_union_left _ (hP_all_pairs 0 (by decide) hx0))).trans
      (hdeg_Pall3 x0 (hP_all_pairs 0 (by decide) hx0))
  have hspc_s1 : T.singPairCount s = 1 := by
    have f : (range T.nP).filter (fun i ↦ T.sp s i) = {1} :=
      eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_range.2 (by omega), hsp_s1⟩,
        fun i hi ↦ by
          by_contra h1
          have hf := hsp_all_f s i (by have := mem_range.1 (mem_filter.1 hi).1; omega) h1
          have ht := (mem_filter.1 hi).2
          rw [hf] at ht; cases ht⟩
    simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
  have hss_s1 : T.singSingCount s = 1 := by
    have := T.degree_sing_eq ha2 hab s; omega
  obtain ⟨s', hs'_f⟩ := card_pos.1 (by
    simp only [LRTemplate.singSingCount_eq_card] at hss_s1; omega :
    0 < (univ.filter (fun u : Fin T.nS ↦ T.singEdge s u)).card)
  have hse_ss' : T.singEdge s s' = true := (mem_filter.1 hs'_f).2
  have hs'_ne_s : s' ≠ s := fun e ↦ by rw [e, T.singEdge_irrefl] at hse_ss'; cases hse_ss'
  have hs'_uniq : ∀ u : Fin T.nS, T.singEdge s u = true → u = s' := fun u hu ↦ by
    by_contra hne
    have hsub : ({s', u} : Finset (Fin T.nS)) ⊆ univ.filter (fun t ↦ T.singEdge s t) := by
      intro t ht; rcases mem_insert.1 ht with rfl | ht'
      · exact hs'_f
      · rw [mem_singleton.1 ht']; exact mem_filter.2 ⟨mem_univ _, hu⟩
    have hle := card_le_card hsub; rw [card_pair (Ne.symm hne)] at hle
    simp only [LRTemplate.singSingCount_eq_card] at hss_s1; omega
  have hj4_lt : (j₀ - 4) + 1 < Fintype.card (LRVertex T) := by omega
  obtain ⟨_, _, hdisj_Ps, hCr_j4, hπ_j4⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj4_lt (by simpa [show (j₀ - 4) + 1 = j₀ - 3 by omega] using hsp_j3)
  rw [Nat.add_sub_cancel, show (j₀ - 4) + 1 = j₀ - 3 by omega] at hπ_j4
  have hCr_j4' : splitClass hT.isLR (j₀ - 4) hj4_lt = P_all ∪ T.singSet s := by
    convert hCr_j4 using 2; omega
  have hPs_j4 : P_all ∪ T.singSet s ∈ colorPartition T.toGraph (j₀ - 4) := by
    rw [hπ_j4]; exact mem_insert_self _ _
  have hu_j4 : ∀ u : Fin T.nS, u ≠ s →
      T.singSet u ∈ colorPartition T.toGraph (j₀ - 4) := fun u hns ↦ by
    rw [hπ_j4]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hns (T.singSet_inj e),
      mem_erase.2 ⟨fun e ↦ hPall_no_sing u (by rw [← e]; exact mem_singleton_self _), hu_j3 u⟩⟩)
  have gs_Ps : classDeg T.toGraph (T.singSet s) (P_all ∪ T.singSet s) = some 2 := by
    have gs_P : classDeg T.toGraph (T.singSet s) P_all = some 2 := by
      rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left]; congr 1
      have h2 : degInto T.toGraph (T.pSet 1) (.inr s) = 2 := by
        simpa [hsp_s1] using (classDeg_eq_some_iff.1
          (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s).2).2
          (.inr s) (mem_singleton_self _)
      have h0 : degInto T.toGraph W (.inr s) = 0 :=
        (classDeg_eq_some_iff.1 (classDeg_symm_zero (singleton_nonempty _) gW_s)).2
          (.inr s) (mem_singleton_self _)
      rw [hPall_eq, degInto_union hdisj_WP1, h0, h2]
    have gs_s : classDeg T.toGraph (T.singSet s) (T.singSet s) = some 0 := by
      rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left, degInto_singleton]; simp
    simpa using classDeg_union_right hdisj_Ps gs_P gs_s
  have gPall_s' : classDeg T.toGraph P_all (T.singSet s') = some 0 :=
    classDeg_eq_some_iff.2 ⟨(T.pSet_nonempty (by omega)).mono
      (hP_all_pairs 0 (by decide)), fun x hx ↦
      (adj_mem_and_degInto_zero_of_degInto_eq_degree
        ((hPall_cl_Ps x hx).trans (hdeg_Pall3 x hx).symm)).2 _
        (disjoint_union_left.2 ⟨disjoint_singleton_right.2 (hPall_no_sing s'),
          by simp [LRTemplate.singSet_eq_singleton, hs'_ne_s.symm]⟩)⟩
  have gs_s' : classDeg T.toGraph (T.singSet s) (T.singSet s') = some 1 := by
    simpa [hse_ss'] using T.classDeg_singSet_singSet ha2 hab s s'
  have hPs_ne_s' : P_all ∪ T.singSet s ≠ T.singSet s' := fun e ↦ by
    have hm : (.inr s' : LRVertex T) ∈ P_all ∪ T.singSet s := by rw [e]; exact mem_singleton_self _
    rcases mem_union.1 hm with hP | hs'
    · exact hPall_no_sing s' hP
    · exact hs'_ne_s (Sum.inr.inj (mem_singleton.1 hs'))
  have hu_Ps : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 4) hj4_lt)
      (P_all ∪ T.singSet s) := by
    rw [hCr_j4']
    exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
      (classDeg_eq_some_iff.2 ⟨(T.pSet_nonempty (by omega)).mono (hP_all_pairs 0 (by decide)),
        hPall_cl_Ps⟩) gs_Ps (by decide)
  have hu_s' : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 4) hj4_lt) (T.singSet s') := by
    rw [hCr_j4']
    exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gPall_s' gs_s' (by decide)
  obtain ⟨hsp_j4, _, _⟩ := isSplitPair_of_two_unbalanced hT.isLR (by omega) hj4_lt
    hPs_j4 (hu_j4 s' hs'_ne_s) hPs_ne_s' hu_Ps hu_s'
  -- Prove `(P_all ∪ {s}) ∪ {s'} = univ`: if not, `deg(s') = 3` gives `2` more singletons
  -- `t₁ ≠ t₂` adjacent to `s'`, yielding 3 unbalanced classes at `j₀ - 5`!
  have hPss'_univ : (P_all ∪ T.singSet s) ∪ T.singSet s' = univ := by
    rcases isSplitPair_dichotomy hT.isLR (by omega) (by omega) hsp_j4 with
      ⟨_, hu, _⟩ | ⟨hj4_ge2, _, hsame_Pss'⟩
    · exact hu
    · exfalso
      have hdeg_s'3 : T.toGraph.degree (.inr s') = 3 :=
        (hsame_Pss' (.inr s') (mem_union_right _ (mem_singleton_self _)) (.inr s)
          (mem_union_left _ (mem_union_right _ (mem_singleton_self _)))).trans hdeg_s3
      have hspc_s'0 : T.singPairCount s' = 0 := by
        simp only [LRTemplate.singPairCount_eq_card]; rw [card_eq_zero, filter_eq_empty_iff]
        intro i hi; rw [mem_range] at hi
        by_cases h1 : i = 1
        · cases b : T.sp s' 1
          · simp [h1, b]
          · exact absurd (hs_uniq s' b) hs'_ne_s
        · simp [hsp_all_f s' i (by omega) h1]
      have hss_s'3 : T.singSingCount s' = 3 := by
        have := T.degree_sing_eq ha2 hab s'; omega
      have hgt1 : 1 < ((univ.filter (fun u : Fin T.nS ↦ T.singEdge s' u)).erase s).card := by
        have hmem : s ∈ univ.filter (fun u : Fin T.nS ↦ T.singEdge s' u) :=
          mem_filter.2 ⟨mem_univ _, (T.singEdge_symm s' s).trans hse_ss'⟩
        rw [card_erase_of_mem hmem]; simp only [LRTemplate.singSingCount_eq_card] at hss_s'3; omega
      obtain ⟨t₁, ht₁, t₂, ht₂, ht12⟩ := one_lt_card.1 hgt1
      have ht1_ns : t₁ ≠ s := (mem_erase.1 ht₁).1
      have ht2_ns : t₂ ≠ s := (mem_erase.1 ht₂).1
      have hse_t1 : T.singEdge s' t₁ = true := (mem_filter.1 (mem_erase.1 ht₁).2).2
      have hse_t2 : T.singEdge s' t₂ = true := (mem_filter.1 (mem_erase.1 ht₂).2).2
      have ht1_ns' : t₁ ≠ s' := fun e ↦ by rw [e, T.singEdge_irrefl] at hse_t1; cases hse_t1
      have ht2_ns' : t₂ ≠ s' := fun e ↦ by rw [e, T.singEdge_irrefl] at hse_t2; cases hse_t2
      have hj5_lt : (j₀ - 5) + 1 < Fintype.card (LRVertex T) := by omega
      obtain ⟨_, _, _, hCr_j5, hπ_j5⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
        hj5_lt (by simpa [show (j₀ - 5) + 1 = j₀ - 4 by omega] using hsp_j4)
      rw [Nat.add_sub_cancel, show (j₀ - 5) + 1 = j₀ - 4 by omega] at hπ_j5
      have hCr_j5' : splitClass hT.isLR (j₀ - 5) hj5_lt =
          (P_all ∪ T.singSet s) ∪ T.singSet s' := by convert hCr_j5 using 2; omega
      have hPss'_j5 : (P_all ∪ T.singSet s) ∪ T.singSet s' ∈
          colorPartition T.toGraph (j₀ - 5) := by rw [hπ_j5]; exact mem_insert_self _ _
      have ht_j5 : ∀ t, t ≠ s → t ≠ s' →
          T.singSet t ∈ colorPartition T.toGraph (j₀ - 5) := fun t hns hns' ↦ by
        rw [hπ_j5]
        exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hns' (T.singSet_inj e),
          mem_erase.2 ⟨fun e ↦ by
            have hm : (.inr t : LRVertex T) ∈ P_all ∪ T.singSet s := by
              rw [← e]; exact mem_singleton_self _
            rcases mem_union.1 hm with hP | hs''
            · exact hPall_no_sing t hP
            · exact hns (Sum.inr.inj (mem_singleton.1 hs'')), hu_j4 t hns⟩⟩)
      have hPs_cl_Pss' : ∀ x ∈ P_all ∪ T.singSet s,
          degInto T.toGraph ((P_all ∪ T.singSet s) ∪ T.singSet s') x = 3 := fun x hx ↦ by
        have hdisj : Disjoint (P_all ∪ T.singSet s) (T.singSet s') :=
          disjoint_union_left.2 ⟨disjoint_singleton_right.2 (hPall_no_sing s'),
            by simp [LRTemplate.singSet_eq_singleton, hs'_ne_s.symm]⟩
        rw [degInto_union hdisj]
        rcases mem_union.1 hx with hP | hs''
        · rw [hPall_cl_Ps x hP, (classDeg_eq_some_iff.1 gPall_s').2 x hP]
        · rw [(classDeg_eq_some_iff.1 gs_Ps).2 x hs'', (classDeg_eq_some_iff.1 gs_s').2 x hs'']
      have hs'_in_Pss' : degInto T.toGraph ((P_all ∪ T.singSet s) ∪ T.singSet s') (.inr s') =
          1 := by
        have hdisj : Disjoint (P_all ∪ T.singSet s) (T.singSet s') :=
          disjoint_union_left.2 ⟨disjoint_singleton_right.2 (hPall_no_sing s'),
            by simp [LRTemplate.singSet_eq_singleton, hs'_ne_s.symm]⟩
        rw [degInto_union hdisj, degInto_union hdisj_Ps,
          (classDeg_eq_some_iff.1 (classDeg_symm_zero (singleton_nonempty _) gPall_s')).2
            (.inr s') (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s' s)).2
            (.inr s') (mem_singleton_self _),
          (T.singEdge_symm s' s).trans hse_ss', LRTemplate.singSet_eq_singleton,
            degInto_singleton]; simp
      have hu_self : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 5) hj5_lt)
          ((P_all ∪ T.singSet s) ∪ T.singSet s') := by
        rw [hCr_j5']
        refine isUnbalancedWrt_iff.2 ⟨.inr s, mem_union_left _ (mem_union_right _
          (mem_singleton_self _)), .inr s', mem_union_right _ (mem_singleton_self _), ?_⟩
        rw [hPs_cl_Pss' (.inr s) (mem_union_right _ (mem_singleton_self _)), hs'_in_Pss']
        decide
      have hu_t : ∀ t, t ≠ s → t ≠ s' → T.singEdge s' t = true →
          IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 5) hj5_lt) (T.singSet t) :=
        fun t hns hns' hset ↦ by
          rw [hCr_j5']
          refine isUnbalancedWrt_iff.2 ⟨.inr s, mem_union_left _ (mem_union_right _
            (mem_singleton_self _)), .inr s', mem_union_right _ (mem_singleton_self _), ?_⟩
          have h0 : degInto T.toGraph (T.singSet t) (.inr s) = 0 := by
            have hse_f : T.singEdge s t = false := by
              cases b : T.singEdge s t
              · rfl
              · exact absurd (hs'_uniq t b) hns'
            simpa [hse_f] using (classDeg_eq_some_iff.1
              (T.classDeg_singSet_singSet ha2 hab s t)).2 (.inr s) (mem_singleton_self _)
          have h1 : degInto T.toGraph (T.singSet t) (.inr s') = 1 := by
            simpa [hset] using (classDeg_eq_some_iff.1
              (T.classDeg_singSet_singSet ha2 hab s' t)).2 (.inr s') (mem_singleton_self _)
          omega
      exact not_three_unbalanced hT.isLR (by omega) hj5_lt
        hPss'_j5 (ht_j5 t₁ ht1_ns ht1_ns') (ht_j5 t₂ ht2_ns ht2_ns')
        (fun e ↦ by
          have hm : (.inr t₁ : LRVertex T) ∈ (P_all ∪ T.singSet s) ∪ T.singSet s' := by
            rw [e]; exact mem_singleton_self _
          rcases mem_union.1 hm with hPs | hs'
          · rcases mem_union.1 hPs with hP | hs''
            · exact hPall_no_sing t₁ hP
            · exact ht1_ns (Sum.inr.inj (mem_singleton.1 hs''))
          · exact ht1_ns' (Sum.inr.inj (mem_singleton.1 hs')))
        (fun e ↦ by
          have hm : (.inr t₂ : LRVertex T) ∈ (P_all ∪ T.singSet s) ∪ T.singSet s' := by
            rw [e]; exact mem_singleton_self _
          rcases mem_union.1 hm with hPs | hs'
          · rcases mem_union.1 hPs with hP | hs''
            · exact hPall_no_sing t₂ hP
            · exact ht2_ns (Sum.inr.inj (mem_singleton.1 hs''))
          · exact ht2_ns' (Sum.inr.inj (mem_singleton.1 hs')))
        (fun e ↦ ht12 (T.singSet_inj e))
        hu_self (hu_t t₁ ht1_ns ht1_ns' hse_t1) (hu_t t₂ ht2_ns ht2_ns' hse_t2)
  have hcov2 : ∀ u : Fin T.nS, u = s ∨ u = s' := fun u ↦ by
    have hm : (.inr u : LRVertex T) ∈ (P_all ∪ T.singSet s) ∪ T.singSet s' :=
      hPss'_univ ▸ mem_univ _
    rcases mem_union.1 hm with hPs | hs'''
    · rcases mem_union.1 hPs with hP | hs''
      · exact absurd hP (hPall_no_sing u)
      · exact Or.inl (Sum.inr.inj (mem_singleton.1 hs''))
    · exact Or.inr (Sum.inr.inj (mem_singleton.1 hs'''))
  let σ : Fin T.nS ≃ Fin 2 :=
    { toFun := fun x ↦ if x = s then 0 else 1
      invFun := fun i ↦ match i.1 with | 0 => s | _ => s'
      left_inv := fun x ↦ by rcases hcov2 x with rfl | rfl <;> simp [hs'_ne_s]
      right_inv := fun i ↦ by fin_cases i <;> simp [hs'_ne_s] }
  have hσs : (σ s).1 = 0 := by simp [σ]
  have hσs' : (σ s').1 = 1 := by simp [σ, hs'_ne_s]
  refine IsClassifiedMax4.of_deg13 ?_
  simp only [graphDeg13_eq_mk]
  exact T.iso_mkLRTemplate hnP6 ha4 hb5 σ
    (fun i hi ↦ by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hi0]
      · simp [hi1]
      · simp [hipm2]
      · simp [hi_W.1]
      · simp [hi_W.2.1]
      · simp [hi_W.2.2])
    (fun i hi j hj _ ↦ by
      simpa using (T.k22Count_eq_zero_iff i).1 (hkc_all i hi) j)
    (fun u i hi ↦ by
      rcases hcov2 u with hu | hu
      · rw [hu]
        by_cases h1 : i = 1
        · rw [h1, hsp_s1]; simp [hσs]
        · rw [hsp_all_f s i hi h1]; simp [hσs, h1]
      · rw [hu]
        have hf : T.sp s' i = false := by
          by_cases hi1' : i = 1
          · rw [hi1']
            cases b : T.sp s' 1
            · rfl
            · exact absurd (hs_uniq s' b) hs'_ne_s
          · exact hsp_all_f s' i hi hi1'
        rw [hf]; simp [hσs'])
    (fun s₁ s₂ hne ↦ by
      rcases hcov2 s₁ with h1 | h1 <;> rcases hcov2 s₂ with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1, h2, hse_ss']; simp [hσs, hσs']
      · rw [h1, h2, (T.singEdge_symm s' s).trans hse_ss']; simp [hσs, hσs']
      · exact absurd (h1.trans h2.symm) hne)

include hmax in
private lemma lem_l34_lp0_t0_d4 (hd4 : E.d = T.ell + 4) (hlp0 : E.lp = 0) (ht0 : E.t = 0) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, hj0_ge1, hj0_lt, hchain0, _, hCr_eq, hπ_j0⟩ :=
    E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨hb1, hk_pm_b, hsp_j0, hj0_ge2, hsp_j1, hi0, hipm, hspc0, hspcm, hkcm, hdeg_U0_3⟩ :=
    E.l34_setup hmax (Or.inr hd4)
  have hsp_ch0_0 := lem_l34_lp0_t0_sp_ch0 E hmax (Or.inr hd4) hlp0 ht0
  let j₀ := E.q - T.ell - 1
  let p := E.d - 1 - T.ell
  let U₀ := T.pSet 0 ∪ T.pSet (p - 1)
  let W := U₀ ∪ E.chainClass 0
  have hsq_n : E.singQ = none := E.hsingQ.1 ht0
  have hdisj_0m : Disjoint (T.pSet 0) (T.pSet (p - 1)) := T.pSet_disjoint (by omega)
  have hdisj_p_c4 : Disjoint (T.pSet p) (T.c4 0) :=
    disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
  -- `E.d = 4, E.lp = 0, E.t = 0` (`nP = 6, a = 4, b = 5`, `p = 3`):
  -- yields `evenLR23_1`, `oddLR23_1`, or `graphDeg13`.
  have hp3 : p = 3 := by dsimp [p]; omega
  have hnP6 : T.nP = 6 := by omega
  have ha4 : T.a = 4 := by omega
  have hb5 : T.b = 5 := by omega
  have hipm2 : T.intr 2 = true := by
    simpa [show E.d - 1 - T.ell - 1 = 2 by dsimp [p] at hp3; omega] using hipm
  have hkcm2 : T.k22Count 2 = 0 := by
    simpa [show E.d - 1 - T.ell - 1 = 2 by dsimp [p] at hp3; omega] using hkcm
  have hspcm2 : T.spCount 2 = 0 := by
    simpa [show E.d - 1 - T.ell - 1 = 2 by dsimp [p] at hp3; omega] using hspcm
  have hW_ne_univ : W ≠ univ := fun e ↦ by
    obtain ⟨x1, hx1⟩ := T.pSet_nonempty (m := 1) (by omega)
    rcases mem_union.1 (e ▸ mem_univ x1) with hU | hc
    · rcases mem_union.1 hU with h0 | h2
      · exact Finset.disjoint_left.1 (T.pSet_disjoint (by decide : (1 : ℕ) ≠ 0)) hx1 h0
      · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 1 ≠ p - 1)) hx1 h2
    · rw [hchain0] at hc; simp only [LRTemplate.c4_eq_union, mem_union] at hc
      rcases hc with h3 | h4 | h5
      · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 1 ≠ p)) hx1 h3
      · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 1 ≠ T.a)) hx1 h4
      · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 1 ≠ T.b)) hx1 h5
  obtain ⟨hj0_ge3, _, hsame_W⟩ : 3 ≤ j₀ ∧ W ≠ univ ∧
      ∀ x ∈ W, ∀ y ∈ W, T.toGraph.degree x = T.toGraph.degree y := by
    rcases isSplitPair_dichotomy hT.isLR (by omega) (by omega) hsp_j1 with
      ⟨_, hu, _⟩ | ⟨h2, hne, hsame⟩
    · exact absurd hu hW_ne_univ
    · exact ⟨by dsimp [j₀]; omega, hne, hsame⟩
  have hdeg_W3 : ∀ x ∈ W, T.toGraph.degree x = 3 := fun x hx ↦ by
    obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
    exact (hsame_W x hx x0 (mem_union_left _ (mem_union_left _ hx0))).trans
      (hdeg_U0_3 x0 (mem_union_left _ hx0))
  have hmem_W_3 : ∀ x ∈ T.pSet 3, x ∈ W := fun x hx ↦
    mem_union_right _ (hchain0 ▸ mem_union_left _
      (by rw [show E.d - 1 - T.ell = 3 by dsimp [p] at hp3; omega]; exact hx))
  have hkc_all : ∀ i < 6, T.k22Count i = 0 := fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact (T.k22Count_eq_zero_iff 0).2 fun j ↦ (hT.k22_zero_at_zero hmax j).1
    · rw [T.k22Count_eq_zero_iff]; intro j
      by_cases hj : j < 6
      · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hT.k22_zero_at_zero hmax 1).2
        · exact T.k22_clean 1 1 (Or.inl ⟨by omega, by omega⟩)
        · exact T.k22_clean 1 2 (Or.inl ⟨by omega, by omega⟩)
        · obtain ⟨x3, hx3⟩ := T.pSet_nonempty (m := 3) (by omega)
          have hd := (hdeg_W3 x3 (hmem_W_3 x3 hx3)).symm.trans
            (T.degree_of_mem_pSet ha2 hab hb (by omega) hx3)
          simp only [LRTemplate.pairDegVal_eq_sum] at hd
          simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 3 + 1 < T.nP by omega, ↓reduceIte,
            show 3 ≠ T.a by omega, show 3 ≠ T.b by omega, or_self] at hd
          have hk3 : T.k22Count 3 = 0 := by omega
          exact (T.k22_symm 1 3).trans ((T.k22Count_eq_zero_iff 3).1 hk3 1)
        · exact (ha4 ▸ hT.k22_zero_at_a hmax 1).2
        · obtain ⟨x5, hx5⟩ := T.pSet_nonempty (m := 5) (by omega)
          have hd := (hdeg_W3 x5 (mem_union_right _
            (hchain0 ▸ mem_union_right _ (mem_union_right _ (hb5 ▸ hx5))))).symm.trans
            (T.degree_of_mem_pSet ha2 hab hb (by omega) hx5)
          simp only [LRTemplate.pairDegVal_eq_sum] at hd
          simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show ¬ (5 + 1 < T.nP) by omega,
            ↓reduceIte, hb5, or_true] at hd
          have hk5 : T.k22Count 5 = 0 := by omega
          exact (T.k22_symm 1 5).trans ((T.k22Count_eq_zero_iff 5).1 hk5 1)
      · simp [LRTemplate.k22_eq_dite, show ¬ (j < T.nP) by omega]
    · exact hkcm2
    · obtain ⟨x3, hx3⟩ := T.pSet_nonempty (m := 3) (by omega)
      have hd := (hdeg_W3 x3 (hmem_W_3 x3 hx3)).symm.trans
        (T.degree_of_mem_pSet ha2 hab hb (by omega) hx3)
      simp only [LRTemplate.pairDegVal_eq_sum] at hd
      simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 3 + 1 < T.nP by omega, ↓reduceIte,
        show 3 ≠ T.a by omega, show 3 ≠ T.b by omega, or_self] at hd; omega
    · exact (T.k22Count_eq_zero_iff 4).2 fun j ↦ (ha4 ▸ hT.k22_zero_at_a hmax j).1
    · obtain ⟨x5, hx5⟩ := T.pSet_nonempty (m := 5) (by omega)
      have hd := (hdeg_W3 x5 (mem_union_right _
        (hchain0 ▸ mem_union_right _ (mem_union_right _ (hb5 ▸ hx5))))).symm.trans
        (T.degree_of_mem_pSet ha2 hab hb (by omega) hx5)
      simp only [LRTemplate.pairDegVal_eq_sum] at hd
      simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show ¬ (5 + 1 < T.nP) by omega, ↓reduceIte,
        hb5, or_true] at hd; omega
  have hi_W : T.intr 3 = true ∧ T.intr 4 = false ∧ T.intr 5 = true := by
    have hspc_ch0 : T.spCount 3 = 0 ∧ T.spCount 4 = 0 ∧ T.spCount 5 = 0 :=
      ⟨(T.spCount_eq_zero_iff 3).2 fun s ↦ by
         simpa [show E.d - 1 - T.ell = 3 by dsimp [p] at hp3; omega] using (hsp_ch0_0 s).1,
       (T.spCount_eq_zero_iff 4).2 fun s ↦ ha4 ▸ (hsp_ch0_0 s).2.1,
       (T.spCount_eq_zero_iff 5).2 fun s ↦ hb5 ▸ (hsp_ch0_0 s).2.2⟩
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨x3, hx3⟩ := T.pSet_nonempty (m := 3) (by omega)
      have hd := (hdeg_W3 x3 (hmem_W_3 x3 hx3)).symm.trans
        (T.degree_of_mem_pSet ha2 hab hb (by omega) hx3)
      simp only [LRTemplate.pairDegVal_eq_sum] at hd
      simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 3 + 1 < T.nP by omega, ↓reduceIte,
        show 3 ≠ T.a by omega, show 3 ≠ T.b by omega, or_self, hkc_all 3 (by decide),
        hspc_ch0.1] at hd
      cases b : T.intr 3
      · simp only [b, Bool.toNat_false] at hd; omega
      · rfl
    · obtain ⟨x4, hx4⟩ := T.pSet_nonempty (m := 4) (by omega)
      have hd := (hdeg_W3 x4 (mem_union_right _
        (hchain0 ▸ mem_union_right _ (mem_union_left _ (ha4 ▸ hx4))))).symm.trans
        (T.degree_of_mem_pSet ha2 hab hb (by omega) hx4)
      simp only [LRTemplate.pairDegVal_eq_sum] at hd
      simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 4 + 1 < T.nP by omega, ↓reduceIte,
        ha4, true_or, hkc_all 4 (by decide), hspc_ch0.2.1] at hd
      cases b : T.intr 4
      · rfl
      · simp only [b, Bool.toNat_true] at hd; omega
    · obtain ⟨x5, hx5⟩ := T.pSet_nonempty (m := 5) (by omega)
      have hd := (hdeg_W3 x5 (mem_union_right _
        (hchain0 ▸ mem_union_right _ (mem_union_right _ (hb5 ▸ hx5))))).symm.trans
        (T.degree_of_mem_pSet ha2 hab hb (by omega) hx5)
      simp only [LRTemplate.pairDegVal_eq_sum] at hd
      simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show ¬ (5 + 1 < T.nP) by omega, ↓reduceIte,
        hb5, or_true, hkc_all 5 (by decide), hspc_ch0.2.2] at hd
      cases b : T.intr 5
      · simp only [b, Bool.toNat_false] at hd; omega
      · rfl
  -- Unroll to `j₀ - 2`: `W` is closed inside `W ∪ P_1`, so `IsSplitPair (j₀ - 2) W (T.pSet 1)`.
  have hj2_lt : (j₀ - 2) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, hdisj_U0ch0, hCr_j2, hπ_j2⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj2_lt (by simpa [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] using hsp_j1)
  rw [Nat.add_sub_cancel, show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] at hπ_j2
  have hCr_j2' : splitClass hT.isLR (j₀ - 2) hj2_lt = W := by convert hCr_j2 using 2; omega
  have hW_j2 : W ∈ colorPartition T.toGraph (j₀ - 2) := by rw [hπ_j2]; exact mem_insert_self _ _
  have hP1_j2 : T.pSet 1 ∈ colorPartition T.toGraph (j₀ - 2) := by
    have hP1_j0 : T.pSet 1 ∈ colorPartition T.toGraph j₀ := by
      rw [hπ_j0]; exact mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨1, mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩, rfl⟩
    have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
    obtain ⟨_, _, _, _, hπ_j1⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
      hj1_lt (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0)
    rw [Nat.add_sub_cancel, show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] at hπ_j1
    have hP1_j1 : T.pSet 1 ∈ colorPartition T.toGraph (j₀ - 1) := by
      rw [hπ_j1]
      obtain ⟨x1, hx1⟩ := T.pSet_nonempty (m := 1) (by omega)
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦
        Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 1 ≠ p - 1)) hx1 (e ▸ hx1),
        mem_erase.2 ⟨fun e ↦
          Finset.disjoint_left.1 (T.pSet_disjoint (by decide : (1 : ℕ) ≠ 0)) hx1 (e ▸ hx1),
          hP1_j0⟩⟩)
    rw [hπ_j2]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
      have hc := congrArg Finset.card e
      have hge := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
      rw [T.card_pSet (by omega)] at hc; omega,
      mem_erase.2 ⟨fun e ↦ by
        have hc := congrArg Finset.card e
        rw [T.card_pSet (by omega), card_union_of_disjoint hdisj_0m, T.card_pSet (by omega),
          T.card_pSet (by omega)] at hc; omega, hP1_j1⟩⟩)
  have gU0_W : classDeg T.toGraph U₀ W = some 2 := by
    have hk02 : T.k22 0 (p - 1) = false := (hT.k22_zero_at_zero hmax (p - 1)).1
    have hk20 : T.k22 (p - 1) 0 = false := (hT.k22_zero_at_zero hmax (p - 1)).2
    have g0U : classDeg T.toGraph (T.pSet 0) U₀ = some 0 := by
      simpa [hi0, hk02] using
        classDeg_union_right hdisj_0m (T.classDeg_pSet_self ha2 hab (i := 0) (by omega))
          (T.classDeg_pSet_k22 ha2 hab (i := 0) (j := p - 1)
            (by omega) (by omega) (by omega) (by omega) (by omega))
    have gmU : classDeg T.toGraph (T.pSet (p - 1)) U₀ = some 1 := by
      have hipm' : T.intr (p - 1) = true := hipm
      simpa [hipm', hk20] using
        classDeg_union_right hdisj_0m
          (T.classDeg_pSet_k22 ha2 hab (i := p - 1) (j := 0)
            (by omega) (by omega) (by omega) (by omega) (by omega))
          (T.classDeg_pSet_self ha2 hab (i := p - 1) (by omega))
    have g0c : classDeg T.toGraph (T.pSet 0) (E.chainClass 0) = some 2 := by
      rw [hchain0, show E.d - 1 - T.ell = p from rfl]
      simpa [(hT.k22_zero_at_zero hmax p).1] using classDeg_union_right hdisj_p_c4
        (T.classDeg_pSet_k22 ha2 hab (i := 0) (j := p)
          (by omega) (by omega) (by omega) (by omega) (by omega))
        (T.classDeg_P0_c4_zero ha2 hab hb).1
    have gmc : classDeg T.toGraph (T.pSet (p - 1)) (E.chainClass 0) = some 1 := by
      rw [hchain0, show E.d - 1 - T.ell = p from rfl]
      have ga : classDeg T.toGraph (T.pSet (p - 1)) (T.pSet T.a) = some 0 := by
        simpa [(hT.k22_zero_at_a hmax (p - 1)).2] using
          T.classDeg_pSet_k22 ha2 hab (i := p - 1) (j := T.a)
            (by omega) (by omega) (by omega) (by omega) (by omega)
      have gb : classDeg T.toGraph (T.pSet (p - 1)) (T.pSet T.b) = some 0 := by
        have hkf : T.k22 (p - 1) T.b = false := hk_pm_b
        simpa [hkf] using T.classDeg_pSet_k22 ha2 hab (i := p - 1) (j := T.b)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      have gc0 : classDeg T.toGraph (T.pSet (p - 1)) (T.c4 0) = some 0 :=
        classDeg_union_right (T.pSet_disjoint (by omega)) ga gb
      simpa using classDeg_union_right hdisj_p_c4
        (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl (by omega))) gc0
    exact classDeg_union_left (classDeg_union_right hdisj_U0ch0 g0U g0c)
      (classDeg_union_right hdisj_U0ch0 gmU gmc)
  have gU0_P1 : classDeg T.toGraph U₀ (T.pSet 1) = some 1 :=
    classDeg_union_left
      (T.classDeg_pSet_consec ha2 hab (i := 0) (j := 1) (by omega) (by omega) (Or.inl rfl))
      (T.classDeg_pSet_consec ha2 hab (i := p - 1) (j := 1)
        (by omega) (by omega) (Or.inr (by omega)))
  have gch0_P1 : classDeg T.toGraph (E.chainClass 0) (T.pSet 1) = some 0 := by
    rw [hchain0, show E.d - 1 - T.ell = p from rfl]; simp only [LRTemplate.c4_eq_union]
    have hk1 : ∀ j < 6, T.k22 j 1 = false := fun j hj ↦
      (T.k22_symm j 1).trans ((T.k22Count_eq_zero_iff 1).1 (hkc_all 1 (by decide)) j)
    have gp1 : classDeg T.toGraph (T.pSet p) (T.pSet 1) = some 0 := by
      simpa [hk1 p (by omega)] using T.classDeg_pSet_k22 ha2 hab (i := p) (j := 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    have ga1 : classDeg T.toGraph (T.pSet T.a) (T.pSet 1) = some 0 := by
      simpa [hk1 T.a (by omega)] using T.classDeg_pSet_k22 ha2 hab (i := T.a) (j := 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    have gb1 : classDeg T.toGraph (T.pSet T.b) (T.pSet 1) = some 0 := by
      simpa [hk1 T.b (by omega)] using T.classDeg_pSet_k22 ha2 hab (i := T.b) (j := 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    exact classDeg_union_left gp1 (classDeg_union_left ga1 gb1)
  have hch0_cl_W : ∀ x ∈ E.chainClass 0, degInto T.toGraph W x = 3 := fun x hx ↦
    (degInto_eq_degree_of_adj_mem fun w hadj ↦ by
      rcases w with ⟨j, β⟩ | s
      · have hj : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4 ∨ j.1 = 5 := by
          have := j.2; omega
        have hmj : (.inl (j, β) : LRVertex T) ∈ T.pSet j.1 := by
          cases β <;> simp [LRTemplate.pSet_eq_dite, j.2, LRTemplate.pairSet_eq_pair]
        rcases hj with h0 | h1 | h2 | h3 | h4 | h5
        · exact mem_union_left _ (mem_union_left _ (h0 ▸ hmj))
        · exfalso
          have h0 := (classDeg_eq_some_iff.1 gch0_P1).2 x hx
          have hpos : 0 < degInto T.toGraph (T.pSet 1) x :=
            card_pos.2 ⟨.inl (j, β), mem_inter.2
              ⟨(T.toGraph.mem_neighborFinset _ _).2 hadj, h1 ▸ hmj⟩⟩
          omega
        · exact mem_union_left _ (mem_union_right _
            (by rw [show p - 1 = 2 by omega]; exact h2 ▸ hmj))
        · exact hmem_W_3 _ (h3 ▸ hmj)
        · exact mem_union_right _ (hchain0 ▸ mem_union_right _
            (mem_union_left _ (by rw [ha4]; exact h4 ▸ hmj)))
        · exact mem_union_right _ (hchain0 ▸ mem_union_right _
            (mem_union_right _ (by rw [hb5]; exact h5 ▸ hmj)))
      · exfalso
        rw [hchain0] at hx; simp only [LRTemplate.c4_eq_union, mem_union] at hx
        rcases hx with h3 | h4 | h5
        · obtain ⟨β, rfl⟩ := (T.mem_pSet_iff (by omega)).1 h3
          rw [T.toGraph_adj_iff ha2 hab] at hadj
          have : T.sp s p = true := by
            simpa [LRTemplate.adjBool_eq_match, LRTemplate.sp_eq_dite,
              show p < T.nP by omega] using hadj
          rw [(hsp_ch0_0 s).1] at this; cases this
        · obtain ⟨β, rfl⟩ := (T.mem_pSet_iff (by omega)).1 h4
          rw [T.toGraph_adj_iff ha2 hab] at hadj
          have : T.sp s T.a = true := by
            simpa [LRTemplate.adjBool_eq_match, LRTemplate.sp_eq_dite,
              show T.a < T.nP by omega] using hadj
          rw [(hsp_ch0_0 s).2.1] at this; cases this
        · obtain ⟨β, rfl⟩ := (T.mem_pSet_iff (by omega)).1 h5
          rw [T.toGraph_adj_iff ha2 hab] at hadj
          have : T.sp s T.b = true := by
            simpa [LRTemplate.adjBool_eq_match, LRTemplate.sp_eq_dite,
              show T.b < T.nP by omega] using hadj
          rw [(hsp_ch0_0 s).2.2] at this; cases this).trans (hdeg_W3 x (mem_union_right _ hx))
  have gch0_W : classDeg T.toGraph (E.chainClass 0) W = some 3 :=
    classDeg_eq_some_iff.2 ⟨E.chainClass_nonempty (Nat.zero_le _), hch0_cl_W⟩
  have hW_ne_P1 : W ≠ T.pSet 1 := fun e ↦ by
    have hc := congrArg Finset.card e
    rw [card_union_of_disjoint hdisj_U0ch0, card_union_of_disjoint hdisj_0m,
      T.card_pSet (by omega), T.card_pSet (by omega), T.card_pSet (by omega)] at hc
    omega
  have hu_W : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt) W := by
    rw [hCr_j2']
    exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gU0_W gch0_W (by decide)
  have hu_P1 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt) (T.pSet 1) := by
    rw [hCr_j2']
    exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gU0_P1 gch0_P1 (by decide)
  obtain ⟨hsp_j2, _, _⟩ := isSplitPair_of_two_unbalanced hT.isLR (by dsimp [j₀]; omega) hj2_lt
    hW_j2 hP1_j2 hW_ne_P1 hu_W hu_P1
  let P_all := W ∪ T.pSet 1
  have hP_all_pairs : ∀ i < 6, T.pSet i ⊆ P_all := fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact (subset_union_left.trans subset_union_left).trans subset_union_left
    · exact subset_union_right
    · rw [show (2 : ℕ) = p - 1 by omega]
      exact (subset_union_right.trans subset_union_left).trans subset_union_left
    · exact fun x hx ↦ mem_union_left _ (hmem_W_3 x hx)
    · rw [← ha4]
      exact (((show T.pSet T.a ⊆ T.c4 0 from subset_union_left).trans
        (by rw [hchain0]; exact subset_union_right)).trans subset_union_right).trans
          subset_union_left
    · rw [← hb5]
      exact (((show T.pSet T.b ⊆ T.c4 0 from subset_union_right).trans
        (by rw [hchain0]; exact subset_union_right)).trans subset_union_right).trans
          subset_union_left
  have hW_cl_Pall : ∀ x ∈ W, degInto T.toGraph P_all x = 3 := fun x hx ↦ by
    have hdisj : Disjoint W (T.pSet 1) := disjoint_of_mem_colorPartition hW_j2 hP1_j2 hW_ne_P1
    rw [degInto_union hdisj]
    rcases mem_union.1 hx with hU' | hc'
    · rw [(classDeg_eq_some_iff.1 gU0_W).2 x hU', (classDeg_eq_some_iff.1 gU0_P1).2 x hU']
    · rw [hch0_cl_W x hc', (classDeg_eq_some_iff.1 gch0_P1).2 x hc']
  rcases isSplitPair_dichotomy hT.isLR (by omega) (by omega) hsp_j2 with
    ⟨_, hPall_univ, _⟩ | ⟨hj2_ge2, hPall_ne, hsame_Pall⟩
  · -- **`P_all = univ`**: `T.nS = 0`, `deg(P_1) = 2` (`intr 1 = false`) → **`evenLR23_1`**!
    have hPall_univ' : P_all = univ := hPall_univ
    have hnS0 : T.nS = 0 := by
      by_contra hne
      have hm : (.inr ⟨0, by omega⟩ : LRVertex T) ∈ P_all := hPall_univ' ▸ mem_univ _
      rcases mem_union.1 hm with hW' | h1
      · rcases mem_union.1 hW' with hU' | hc'
        · rcases mem_union.1 hU' with h0 | h2 <;> exact not_mem_pSet_inr_l34 T _ _ ‹_›
        · rw [hchain0] at hc'; simp only [LRTemplate.c4_eq_union, mem_union] at hc'
          rcases hc' with h | h | h <;> exact not_mem_pSet_inr_l34 T _ _ ‹_›
      · exact not_mem_pSet_inr_l34 T _ _ h1
    have hi1 : T.intr 1 = false := by
      cases b : T.intr 1
      · rfl
      · exfalso
        exact not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
          ⟨(T.pSet_nonempty (m := 0) (by omega)).choose, mem_univ _⟩ (S := univ) (d := 3)
          fun v _ ↦ by
            have hv : v ∈ P_all := hPall_univ' ▸ mem_univ v
            have hd : T.toGraph.degree v = 3 := by
              rcases mem_union.1 hv with hW' | h1
              · exact hdeg_W3 v hW'
              · rw [T.degree_of_mem_pSet ha2 hab hb (by omega) h1]
                simp only [LRTemplate.pairDegVal_eq_sum]
                simp [show 1 + 1 < T.nP by omega, show 1 ≠ T.a by omega, show 1 ≠ T.b by omega,
                  b, hkc_all 1 (by decide),
                  (T.spCount_eq_zero_iff 1).2 fun s ↦ absurd s.2 (by omega)]
            exact ⟨by rw [degInto_univ]; exact hd, hd⟩
    refine IsClassifiedMax4.of_even23 (Or.inl rfl) ?_
    exact ⟨T.isoOfNoSing (by rw [hnP6]; decide) hnS0
      (by decide) (by rw [ha4]; decide) (by rw [hb5]; decide)
      (fun i hi ↦ by
        have hi6 : i < 6 := hnP6 ▸ hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hi0]; rfl
        · rw [hi1]; rfl
        · rw [hipm2]; rfl
        · rw [hi_W.1]; rfl
        · rw [hi_W.2.1]; rfl
        · rw [hi_W.2.2]; rfl)
      (fun i hi j hj ↦ by
        rw [(T.k22Count_eq_zero_iff i).1 (hkc_all i (hnP6 ▸ hi)) j]
        simp only [LRTemplate.k22_eq_dite]; split_ifs <;> rfl)⟩
  · -- **`P_all ≠ univ`**: `deg(P_1) = 3`, `intr 1 = false`, unique `s` with `sp s 1 = true`!
    have hdeg_Pall3 : ∀ x ∈ P_all, T.toGraph.degree x = 3 := fun x hx ↦ by
      obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
      have hx0P : x0 ∈ P_all := hP_all_pairs 0 (by decide) hx0
      exact (hsame_Pall x hx x0 hx0P).trans (hdeg_W3 x0 (mem_union_left _ (mem_union_left _ hx0)))
    have hi1_sp1 : T.intr 1 = false ∧ T.spCount 1 = 1 := by
      obtain ⟨x1, hx1⟩ := T.pSet_nonempty (m := 1) (by omega)
      have hd1 := (hdeg_Pall3 x1 (mem_union_right _ hx1)).symm.trans
        (T.degree_of_mem_pSet ha2 hab hb (by omega) hx1)
      simp only [LRTemplate.pairDegVal_eq_sum] at hd1
      simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 1 + 1 < T.nP by omega, ↓reduceIte,
        show 1 ≠ T.a by omega, show 1 ≠ T.b by omega, or_self, hkc_all 1 (by decide)] at hd1
      cases b : T.intr 1
      · simp only [b, Bool.toNat_false] at hd1; exact ⟨rfl, by omega⟩
      · exfalso
        simp only [b, Bool.toNat_true] at hd1
        have hPall_cl : ∀ x ∈ P_all, degInto T.toGraph P_all x = 3 := fun x hx ↦ by
          rcases mem_union.1 hx with hW' | h1
          · exact hW_cl_Pall x hW'
          · have h3 : degInto T.toGraph (T.pSet 0 ∪ (T.pSet 1 ∪ T.pSet 2)) x = 3 := by
              rw [degInto_union (disjoint_union_right.2
                  ⟨T.pSet_disjoint (by decide), T.pSet_disjoint (by decide)⟩),
                degInto_union (T.pSet_disjoint (by decide)),
                (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (i := 1) (j := 0)
                  (by omega) (by omega) (Or.inr rfl))).2 x h1,
                (classDeg_eq_some_iff.1 (T.classDeg_pSet_self ha2 hab (i := 1)
                  (by omega))).2 x h1,
                (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (i := 1) (j := 2)
                  (by omega) (by omega) (Or.inl rfl))).2 x h1, b]; rfl
            have hsub : T.pSet 0 ∪ (T.pSet 1 ∪ T.pSet 2) ⊆ P_all := union_subset
              (hP_all_pairs 0 (by decide))
              (union_subset (hP_all_pairs 1 (by decide)) (hP_all_pairs 2 (by decide)))
            exact le_antisymm
              ((degInto_le_degree (G := T.toGraph) P_all x).trans
                (hdeg_Pall3 x (mem_union_right _ h1)).le)
              (h3.ge.trans (degInto_mono (G := T.toGraph) hsub x))
        exact not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
          ⟨x1, mem_union_right _ hx1⟩ (S := P_all) (d := 3)
          fun v hv ↦ ⟨hPall_cl v hv, hdeg_Pall3 v hv⟩
    obtain ⟨s, hs_f⟩ := card_pos.1 (by
      simp only [LRTemplate.spCount_eq_card] at hi1_sp1; omega :
      0 < (univ.filter (fun s : Fin T.nS ↦ T.sp s 1)).card)
    have hsp_s1 : T.sp s 1 = true := (mem_filter.1 hs_f).2
    have hs_uniq : ∀ u : Fin T.nS, T.sp u 1 = true → u = s := fun u hu ↦ by
      by_contra hne
      have hsub : ({s, u} : Finset (Fin T.nS)) ⊆ univ.filter (fun t ↦ T.sp t 1) := by
        intro t ht; rcases mem_insert.1 ht with rfl | ht'
        · exact hs_f
        · rw [mem_singleton.1 ht']; exact mem_filter.2 ⟨mem_univ _, hu⟩
      have hle := card_le_card hsub; rw [card_pair (Ne.symm hne)] at hle
      simp only [LRTemplate.spCount_eq_card] at hi1_sp1; omega
    have hsp_all_f : ∀ u : Fin T.nS, ∀ i < 6, i ≠ 1 → T.sp u i = false := fun u i hi h1 ↦ by
      rcases (by omega : i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl
      · exact (T.spCount_eq_zero_iff 0).1 hspc0 u
      · exact (T.spCount_eq_zero_iff 2).1 hspcm2 u
      · simpa [show E.d - 1 - T.ell = 3 by dsimp [p] at hp3; omega] using (hsp_ch0_0 u).1
      · exact ha4 ▸ (hsp_ch0_0 u).2.1
      · exact hb5 ▸ (hsp_ch0_0 u).2.2
    have hPall_no_sing : ∀ u : Fin T.nS, (.inr u : LRVertex T) ∉ P_all := fun u hm ↦ by
      rcases mem_union.1 hm with hW' | h1
      · rcases mem_union.1 hW' with hU' | hc'
        · rcases mem_union.1 hU' with h0 | h2 <;> exact not_mem_pSet_inr_l34 T u _ ‹_›
        · rw [hchain0] at hc'; simp only [LRTemplate.c4_eq_union, mem_union] at hc'
          rcases hc' with h | h | h <;> exact not_mem_pSet_inr_l34 T u _ ‹_›
      · exact not_mem_pSet_inr_l34 T u _ h1
    -- Unroll to `j₀ - 3`: `IsSplitPair (j₀ - 3) P_all (T.singSet s)`!
    have hj3_lt : (j₀ - 3) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
    obtain ⟨_, _, hdisj_WP1, hCr_j3, hπ_j3⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
      hj3_lt (by simpa [show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega] using hsp_j2)
    rw [Nat.add_sub_cancel, show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega] at hπ_j3
    have hCr_j3' : splitClass hT.isLR (j₀ - 3) hj3_lt = P_all := by convert hCr_j3 using 2; omega
    have hPall_j3 : P_all ∈ colorPartition T.toGraph (j₀ - 3) := by
      rw [hπ_j3]; exact mem_insert_self _ _
    have hu_j3 : ∀ u : Fin T.nS, T.singSet u ∈ colorPartition T.toGraph (j₀ - 3) := fun u ↦ by
      have hu0 : T.singSet u ∈ colorPartition T.toGraph j₀ := by
        rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
          mem_image.2 ⟨u, mem_filter.2 ⟨mem_univ u, by simp [hsq_n]⟩, rfl⟩
      have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
      obtain ⟨_, _, _, _, hπ_j1⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
        hj1_lt (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0)
      rw [Nat.add_sub_cancel, show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] at hπ_j1
      have hu1 : T.singSet u ∈ colorPartition T.toGraph (j₀ - 1) := by
        rw [hπ_j1]
        exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr_l34 T u _
          (by rw [← e]; exact mem_singleton_self _), mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr_l34 T u _
            (by rw [← e]; exact mem_singleton_self _), hu0⟩⟩)
      have hu2 : T.singSet u ∈ colorPartition T.toGraph (j₀ - 2) := by
        rw [hπ_j2]
        exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
          have hc := congrArg Finset.card e
          have hge := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
          rw [T.card_singSet] at hc; omega,
          mem_erase.2 ⟨fun e ↦ by
            have hc := congrArg Finset.card e
            rw [T.card_singSet, card_union_of_disjoint hdisj_0m, T.card_pSet (by omega),
              T.card_pSet (by omega)] at hc; omega, hu1⟩⟩)
      rw [hπ_j3]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr_l34 T u 1
        (by rw [← e]; exact mem_singleton_self _), mem_erase.2 ⟨fun e ↦ hPall_no_sing u
          (mem_union_left _ (by rw [← e]; exact mem_singleton_self _)), hu2⟩⟩)
    have gW_Pall : classDeg T.toGraph W P_all = some 3 :=
      classDeg_eq_some_iff.2 ⟨(T.pSet_nonempty (by omega)).mono
        (subset_union_left.trans subset_union_left), hW_cl_Pall⟩
    have gP1_Pall : classDeg T.toGraph (T.pSet 1) P_all = some 2 := by
      have g1W : classDeg T.toGraph (T.pSet 1) W = some 2 := by
        have g1U : classDeg T.toGraph (T.pSet 1) U₀ = some 2 := by
          simpa using classDeg_union_right hdisj_0m
            (T.classDeg_pSet_consec ha2 hab (i := 1) (j := 0) (by omega) (by omega) (Or.inr rfl))
            (T.classDeg_pSet_consec ha2 hab (i := 1) (j := p - 1)
              (by omega) (by omega) (Or.inl (by omega)))
        have g1c : classDeg T.toGraph (T.pSet 1) (E.chainClass 0) = some 0 :=
          classDeg_symm_zero (T.pSet_nonempty (by omega)) gch0_P1
        exact classDeg_union_right hdisj_U0ch0 g1U g1c
      have g11 : classDeg T.toGraph (T.pSet 1) (T.pSet 1) = some 0 := by
        simpa [hi1_sp1.1] using T.classDeg_pSet_self ha2 hab (i := 1) (by omega)
      simpa using classDeg_union_right hdisj_WP1 g1W g11
    have gW_s : classDeg T.toGraph W (T.singSet s) = some 0 :=
      classDeg_eq_some_iff.2 ⟨(T.pSet_nonempty (by omega)).mono
        (subset_union_left.trans subset_union_left), fun x hx ↦
        (adj_mem_and_degInto_zero_of_degInto_eq_degree
          ((hW_cl_Pall x hx).trans (hdeg_W3 x hx).symm)).2 _
          (disjoint_singleton_right.2 (hPall_no_sing s))⟩
    have gP1_s : classDeg T.toGraph (T.pSet 1) (T.singSet s) = some 1 := by
      simpa [hsp_s1] using (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s).1
    have hu_Pall : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 3) hj3_lt) P_all := by
      rw [hCr_j3']
      exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
        gW_Pall gP1_Pall (by decide)
    have hu_s : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 3) hj3_lt) (T.singSet s) := by
      rw [hCr_j3']
      exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gW_s gP1_s (by decide)
    obtain ⟨hsp_j3, _, _⟩ := isSplitPair_of_two_unbalanced hT.isLR (by dsimp [j₀]; omega) hj3_lt
      hPall_j3 (hu_j3 s) (fun e ↦ hPall_no_sing s (by rw [e]; exact mem_singleton_self _))
      hu_Pall hu_s
    have hdisj_Ps : Disjoint P_all (T.singSet s) := disjoint_singleton_right.2 (hPall_no_sing s)
    have hPall_cl_Ps : ∀ x ∈ P_all, degInto T.toGraph (P_all ∪ T.singSet s) x = 3 := fun x hx ↦ by
      rw [degInto_union hdisj_Ps]
      rcases mem_union.1 hx with hW' | h1
      · rw [hW_cl_Pall x hW', (classDeg_eq_some_iff.1 gW_s).2 x hW']
      · rw [(classDeg_eq_some_iff.1 gP1_Pall).2 x h1, (classDeg_eq_some_iff.1 gP1_s).2 x h1]
    rcases isSplitPair_dichotomy hT.isLR (by omega) (by omega) hsp_j3 with
      ⟨_, hPs_univ, _⟩ | ⟨hj3_ge2, _, hsame_Ps⟩
    · -- **`P_all ∪ {s} = univ`**: `T.nS = 1`, `deg(s) = 2` → **`oddLR23_1`**!
      have hnS1 : T.nS = 1 := by
        have hcov : ∀ u : Fin T.nS, u = s := fun u ↦ by
          rcases mem_union.1 (hPs_univ ▸ mem_univ (.inr u : LRVertex T)) with hP | hs'
          · exact absurd hP (hPall_no_sing u)
          · exact Sum.inr.inj (mem_singleton.1 hs')
        have h0 : 0 < T.nS := Nat.pos_of_ne_zero (fun e ↦ absurd s.2 (by omega))
        by_contra hne
        have h1 := hcov ⟨0, by omega⟩; have h2 := hcov ⟨1, by omega⟩
        have : (⟨0, by omega⟩ : Fin T.nS) = ⟨1, by omega⟩ := h1.trans h2.symm
        simp at this
      refine IsClassifiedMax4.of_odd23 (Or.inl rfl) ?_
      exact ⟨T.isoOfOneSing (by rw [hnP6]; decide) hnS1
        (by decide) (by rw [ha4]; decide) (by rw [hb5]; decide)
        (fun i hi ↦ by
          have hi6 : i < 6 := hnP6 ▸ hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
            rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hi0]; rfl
          · rw [hi1_sp1.1]; rfl
          · rw [hipm2]; rfl
          · rw [hi_W.1]; rfl
          · rw [hi_W.2.1]; rfl
          · rw [hi_W.2.2]; rfl)
        (fun i hi j hj ↦ by
          rw [(T.k22Count_eq_zero_iff i).1 (hkc_all i (hnP6 ▸ hi)) j]
          simp only [LRTemplate.k22_eq_dite]; split_ifs <;> rfl)
        (fun i hi ↦ by
          have hi6 : i < 6 := hnP6 ▸ hi
          have hs0 : (⟨0, by omega⟩ : Fin T.nS) = s := Fin.ext (by have := s.2; omega)
          rw [hs0]
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
            rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hsp_all_f s 0 (by decide) (by decide)]; rfl
          · rw [hsp_s1]; rfl
          · rw [hsp_all_f s 2 (by decide) (by decide)]; rfl
          · rw [hsp_all_f s 3 (by decide) (by decide)]; rfl
          · rw [hsp_all_f s 4 (by decide) (by decide)]; rfl
          · rw [hsp_all_f s 5 (by decide) (by decide)]; rfl)⟩
    · exact lem_l34_lp0_t0_d4_deg13 (hT := hT) hnP6 ha4 hb5 hi0 hi1_sp1.1 hipm2 hi_W hkc_all
        hsp_s1 hs_uniq hsp_all_f rfl hdisj_WP1 hP_all_pairs hPall_no_sing hdeg_Pall3
        hPall_cl_Ps gW_s (by dsimp [j₀]; omega) hj3_ge2 hsp_j3 hu_j3 hsame_Ps

include hmax in
/-- **Lemma 5.15 (`E.lp = 0, E.t = 0`)**: classifies `d = 3` → `sporadicDeg34 10` and
`d = 4` → `evenLR23_1`, `oddLR23_1`, `graphDeg13`. -/
theorem StandardEndData.lem_l34_lp0_t0 (hd34 : E.d = T.ell + 3 ∨ E.d = T.ell + 4)
    (hlp0 : E.lp = 0) (ht0 : E.t = 0) : IsClassifiedMax4 T.toGraph := by
  rcases hd34 with hd3 | hd4
  · exact lem_l34_lp0_t0_d3 E hmax hd3 hlp0 ht0
  · exact lem_l34_lp0_t0_d4 E hmax hd4 hlp0 ht0

end L34A

end Papers.arxiv_2510_20802
