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

public import Papers.arxiv_2510_20802.MaxDegreeFourL34A

/-!
# Section 5 Case `d = ℓ + 4`, `ℓ = 0, t = 1` Singleton Exclusion (`MaxDegreeFourL34D4Lp0`)

Rules out any singleton `s` (distinct from `singQ`) adjacent to `P_1` in the `d = ℓ + 4, ℓ = 0,
t = 1` subcase of **Lemma 5.15** (`main.tex:1575`).
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section L34D4Lp0

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

include hmax in
private lemma StandardEndData.l34_d4_no_sp1_lp0_deg3 (hd4 : E.d = T.ell + 4) (hlp0 : E.lp = 0)
    (ht1 : E.t = 1) (hb1 : T.b = T.a + 1) {s sq : Fin T.nS} (hsq : E.singQ ≠ some s)
    (hsq' : E.singQ = some sq) (hs1 : T.sp s 1 = true) (hstep0 : E.chainStepDeg 0 = 1)
    (hia_sp_k : T.intr T.a = false ∧ T.spCount T.a = 0 ∧ T.k22Count T.a = 0)
    (hsp_singAtQ_ch0 : ∀ u : Fin T.nS, E.singQ ≠ some u → T.sp u 3 = false)
    (hkc1_0 : T.k22Count 1 = 0) (hspc0 : T.spCount 0 = 0) (hspc2_raw : T.spCount 2 = 0)
    (hj0_ge1 : 1 ≤ E.q - T.ell - 1) (hj0_ge4 : 4 ≤ E.q - T.ell - 1)
    (hj0_lt : E.q - T.ell - 1 + 1 < Fintype.card (LRVertex T))
    (hchain0 : E.chainClass 0 = T.pSet 3 ∪ T.c4 0)
    (hCr_eq : ∀ hlt : E.q - T.ell - 1 + 1 < Fintype.card (LRVertex T),
      splitClass hT.isLR (E.q - T.ell - 1) hlt = E.chainClass 0)
    (hπ_j0 : colorPartition T.toGraph (E.q - T.ell - 1) =
      E.singAtQ ∪ (Iic E.lp).image E.chainClass ∪
        ((range T.nP).filter (fun i ↦ i + T.ell + 1 < E.d ∨ T.a < i ∧ i < T.b)).image T.pSet ∪
        E.mt)
    (hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell - 1) (T.pSet 0) (T.pSet 2))
    (hdisj_02 : Disjoint (T.pSet 0) (T.pSet 2))
    (hdisj_3_c4 : Disjoint (T.pSet 3) (T.c4 0))
    (hdisj_U0ch0 : Disjoint (T.pSet 0 ∪ T.pSet 2) (E.chainClass 0))
    (hdisj_M1 : Disjoint (T.pSet 1) (E.chainClass 1))
    (hj3_lt : (E.q - T.ell - 1 - 3) + 1 < Fintype.card (LRVertex T))
    (hπ_j1 : colorPartition T.toGraph (E.q - T.ell - 1 - 1) =
      insert (T.pSet 0 ∪ T.pSet 2)
        (((colorPartition T.toGraph (E.q - T.ell - 1)).erase (T.pSet 0)).erase (T.pSet 2)))
    (hπ_j2 : colorPartition T.toGraph (E.q - T.ell - 1 - 2) =
      insert ((T.pSet 0 ∪ T.pSet 2) ∪ E.chainClass 0)
        (((colorPartition T.toGraph (E.q - T.ell - 1 - 1)).erase
          (T.pSet 0 ∪ T.pSet 2)).erase (E.chainClass 0)))
    (hπ_j3 : colorPartition T.toGraph (E.q - T.ell - 1 - 3) =
      insert (T.pSet 1 ∪ E.chainClass 1)
        (((colorPartition T.toGraph (E.q - T.ell - 1 - 2)).erase
          (T.pSet 1)).erase (E.chainClass 1)))
    (hCr_j3' : splitClass hT.isLR (E.q - T.ell - 1 - 3) hj3_lt = T.pSet 1 ∪ E.chainClass 1)
    (hE0_j3 : (T.pSet 0 ∪ T.pSet 2) ∪ E.chainClass 0 ∈
      colorPartition T.toGraph (E.q - T.ell - 1 - 3))
    (hE0_no_sing : ∀ u : Fin T.nS, (.inr u : LRVertex T) ∉
      (T.pSet 0 ∪ T.pSet 2) ∪ E.chainClass 0)
    (hu_j3 : ∀ u : Fin T.nS, E.singQ ≠ some u →
      T.singSet u ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 3))
    (hch1_M1 : E.chainClass 1 = T.pSet 4 ∪ T.singSet sq)
    (hsq_M1 : (.inr sq : LRVertex T) ∈ E.chainClass 1)
    (hsp_sq6 : T.sp sq 6 = true)
    (hM1_bal_s : ∀ u : Fin T.nS, E.singQ ≠ some u → T.sp u 4 = T.singEdge sq u)
    (hse_sq_s : T.singEdge sq s = false)
    (hs_M1_0 : classDeg T.toGraph (E.chainClass 1) (T.singSet s) = some 0)
    (hM_s1 : classDeg T.toGraph (T.pSet 1) (T.singSet s) = some 1)
    (hD1_j3 : T.pSet 1 ∪ E.chainClass 1 ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 3))
    (hD1_no_sing : ∀ u : Fin T.nS, E.singQ ≠ some u →
      (.inr u : LRVertex T) ∉ T.pSet 1 ∪ E.chainClass 1)
    (hsame_D1 : ∀ x ∈ T.pSet 1 ∪ E.chainClass 1, ∀ y ∈ T.pSet 1 ∪ E.chainClass 1,
      T.toGraph.degree x = T.toGraph.degree y)
    (hd3' : T.toGraph.degree (.inr sq) = 3) :
    False := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, _, _, _, _, _⟩ := E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hK : 0 < E.lp + E.t := by omega
  let j₀ := E.q - T.ell - 1
  let U₀ := T.pSet 0 ∪ T.pSet 2
  let M := T.pSet 1
  let E₀ := U₀ ∪ E.chainClass 0
  have hD1_deg3 : ∀ x ∈ M ∪ E.chainClass 1, T.toGraph.degree x = 3 := fun x hx ↦
    (hsame_D1 x hx (.inr sq) (mem_union_right _ hsq_M1)).trans hd3'
  have hsp_sq4 : T.sp sq 4 = false := by
    cases b : T.sp sq 4
    · rfl
    · exfalso
      have hsub : ({4, 6} : Finset ℕ) ⊆ (range T.nP).filter (fun i ↦ T.sp sq i) := by
        intro i hi; rcases mem_insert.1 hi with rfl | hi'
        · exact mem_filter.2 ⟨mem_range.2 (by omega), b⟩
        · rw [mem_singleton.1 hi']; exact mem_filter.2 ⟨mem_range.2 (by omega), hsp_sq6⟩
      have hle := card_le_card hsub; rw [card_pair (by decide)] at hle
      have hd := T.degree_sing_eq ha2 hab sq
      simp only [LRTemplate.singPairCount_eq_card] at hd; omega
  have hsq_counts : T.singPairCount sq = 1 ∧ T.singSingCount sq = 1 := by
    have h1 : 1 ≤ T.singPairCount sq :=
      card_pos.2 ⟨6, mem_filter.2 ⟨mem_range.2 (by omega), hsp_sq6⟩⟩
    have := T.degree_sing_eq ha2 hab sq; omega
  obtain ⟨s', hs'_f⟩ := card_pos.1 (by
    simp only [LRTemplate.singSingCount_eq_card] at hsq_counts; omega :
    0 < (univ.filter (fun u : Fin T.nS ↦ T.singEdge sq u)).card)
  have hse_sq_s' : T.singEdge sq s' = true := (mem_filter.1 hs'_f).2
  have hs'_nq : E.singQ ≠ some s' := fun e ↦ by
    have : s' = sq := Option.some.inj (hsq'.symm.trans e).symm
    rw [this, T.singEdge_irrefl] at hse_sq_s'; cases hse_sq_s'
  have hs'_ne_s : s' ≠ s := fun e ↦ by rw [e, hse_sq_s] at hse_sq_s'; cases hse_sq_s'
  have hs'_uniq : ∀ u, T.singEdge sq u = true → u = s' := fun u hu ↦ by
    by_contra hne
    have hsub : ({s', u} : Finset (Fin T.nS)) ⊆ univ.filter (fun t ↦ T.singEdge sq t) := by
      intro t ht; rcases mem_insert.1 ht with rfl | ht'
      · exact hs'_f
      · rw [mem_singleton.1 ht']; exact mem_filter.2 ⟨mem_univ _, hu⟩
    have hle := card_le_card hsub; rw [card_pair (Ne.symm hne)] at hle
    simp only [LRTemplate.singSingCount_eq_card] at hsq_counts; omega
  have hsp_s'4 : T.sp s' 4 = true := (hM1_bal_s s' hs'_nq).trans hse_sq_s'
  have hsp_s'1 : T.sp s' 1 = false := by
    cases b : T.sp s' 1
    · rfl
    · exfalso
      have hpc : 2 ≤ T.singPairCount s' := by
        have hsub : ({1, 4} : Finset ℕ) ⊆ (range T.nP).filter (fun i ↦ T.sp s' i) := by
          intro i hi; rcases mem_insert.1 hi with rfl | hi'
          · exact mem_filter.2 ⟨mem_range.2 (by omega), b⟩
          · rw [mem_singleton.1 hi']; exact mem_filter.2 ⟨mem_range.2 (by omega), hsp_s'4⟩
        have := card_le_card hsub; rw [card_pair (by decide)] at this; exact this
      have hss : 1 ≤ T.singSingCount s' :=
        card_pos.2 ⟨sq, mem_filter.2 ⟨mem_univ _, (T.singEdge_symm s' sq).trans hse_sq_s'⟩⟩
      have := T.degree_sing_eq ha2 hab s'; have := hmax (.inr s'); omega
  have hM1_s' : classDeg T.toGraph (E.chainClass 1) (T.singSet s') = some 1 := by
    rw [hch1_M1]
    exact classDeg_union_left
      (by simpa [hsp_s'4] using (T.classDeg_pSet_singSet ha2 hab (i := 4) (by omega) s').1)
      (by simpa [hse_sq_s'] using T.classDeg_singSet_singSet ha2 hab sq s')
  have hM_s' : classDeg T.toGraph M (T.singSet s') = some 0 := by
    simpa [hsp_s'1] using (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s').1
  have hu_s : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 3) hj3_lt) (T.singSet s) := by
    rw [hCr_j3']
    exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
      hM_s1 hs_M1_0 (by decide)
  have hu_s' : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 3) hj3_lt) (T.singSet s') := by
    rw [hCr_j3']
    exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
      hM_s' hM1_s' (by decide)
  obtain ⟨hsp_j3, _, _⟩ := isSplitPair_of_two_unbalanced hT.isLR (by clear * - hj0_ge4; omega)
    hj3_lt (hu_j3 s hsq) (hu_j3 s' hs'_nq) (fun e ↦ hs'_ne_s (T.singSet_inj e).symm) hu_s hu_s'
  have hS1_ne_univ : T.singSet s ∪ T.singSet s' ≠ univ := fun e ↦ by
    obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
    obtain ⟨β, rfl⟩ := (T.mem_pSet_iff (by omega)).1 hx0
    have hm : (.inl (⟨0, by omega⟩, β) : LRVertex T) ∈ T.singSet s ∪ T.singSet s' :=
      e ▸ mem_univ _
    rcases mem_union.1 hm with h1 | h1 <;> simp [LRTemplate.singSet_eq_singleton] at h1
  obtain ⟨hj0_ge5, _, _⟩ : 5 ≤ j₀ ∧ T.singSet s ∪ T.singSet s' ≠ univ ∧
      ∀ x ∈ T.singSet s ∪ T.singSet s', ∀ y ∈ T.singSet s ∪ T.singSet s',
        T.toGraph.degree x = T.toGraph.degree y := by
    rcases isSplitPair_dichotomy hT.isLR (by clear * - hj0_ge4; omega)
        (by clear * - hj0_lt; omega) hsp_j3 with ⟨_, hu, _⟩ | ⟨h2, hne, hs⟩
    · exact absurd hu hS1_ne_univ
    · exact ⟨by clear * - h2 hj0_ge4; omega, hne, hs⟩
  have hj4_lt : (j₀ - 4) + 1 < Fintype.card (LRVertex T) := by clear * - hj0_lt hj0_ge5; omega
  obtain ⟨_, _, _, hCr_j4, hπ_j4⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj4_lt (by simpa [show (j₀ - 4) + 1 = j₀ - 3 by clear * - hj0_ge5; omega] using hsp_j3)
  rw [Nat.add_sub_cancel, show (j₀ - 4) + 1 = j₀ - 3 by clear * - hj0_ge5; omega] at hπ_j4
  have hCr_j4' : splitClass hT.isLR (j₀ - 4) hj4_lt = T.singSet s ∪ T.singSet s' := by
    convert hCr_j4 using 2; clear * - hj0_ge5; omega
  have hD1_j4 : M ∪ E.chainClass 1 ∈ colorPartition T.toGraph (j₀ - 4) := by
    rw [hπ_j4]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hD1_no_sing s' hs'_nq
      (by rw [e]; exact mem_singleton_self _), mem_erase.2 ⟨fun e ↦ hD1_no_sing s hsq
        (by rw [e]; exact mem_singleton_self _), hD1_j3⟩⟩)
  have hE0_j4 : E₀ ∈ colorPartition T.toGraph (j₀ - 4) := by
    rw [hπ_j4]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hE0_no_sing s'
      (by dsimp [E₀, U₀] at e; rw [e]; exact mem_singleton_self _),
      mem_erase.2 ⟨fun e ↦ hE0_no_sing s
        (by dsimp [E₀, U₀] at e; rw [e]; exact mem_singleton_self _), hE0_j3⟩⟩)
  have gs_D1 : classDeg T.toGraph (T.singSet s) (M ∪ E.chainClass 1) = some 2 := by
    have gs1 : classDeg T.toGraph (T.singSet s) M = some 2 := by
      simpa [hs1] using (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s).2
    have gs2 : classDeg T.toGraph (T.singSet s) (E.chainClass 1) = some 0 :=
      classDeg_symm_zero (singleton_nonempty _) hs_M1_0
    exact classDeg_union_right hdisj_M1 gs1 gs2
  have gs'_D1 : classDeg T.toGraph (T.singSet s') (M ∪ E.chainClass 1) = some 3 := by
    have g1 : classDeg T.toGraph (T.singSet s') M = some 0 :=
      classDeg_symm_zero (singleton_nonempty _) hM_s'
    have g2 : classDeg T.toGraph (T.singSet s') (E.chainClass 1) = some 3 := by
      rw [hch1_M1]
      simpa [hsp_s'4, (T.singEdge_symm s' sq).trans hse_sq_s'] using
        classDeg_union_right (T.pSet_disjoint_singSet 4 sq)
          (T.classDeg_pSet_singSet ha2 hab (i := 4) (by omega) s').2
          (T.classDeg_singSet_singSet ha2 hab s' sq)
    exact classDeg_union_right hdisj_M1 g1 g2
  have hu_D1 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 4) hj4_lt)
      (M ∪ E.chainClass 1) := by
    rw [hCr_j4']
    exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gs_D1 gs'_D1
      (by decide)
  obtain ⟨B₄, hB₄_j4, hB₄_ne, _, hsp_j4, _, _⟩ :=
    exists_splitPair_partner hT.isLR (by clear * - hj0_ge5; omega) hj4_lt hD1_j4 hu_D1
  have hs_B4 := classDeg_singleton_left (G := T.toGraph) (s := .inr s) (C' := B₄)
  have hs'_B4 := classDeg_singleton_left (G := T.toGraph) (s := .inr s') (C' := B₄)
  have heq4 := (equal_opposite_deg_diff hT.isLR (by clear * - hj0_ge5; omega) hj4_lt hsp_j4
    (by simpa [show (j₀ - 4) + 1 = j₀ - 3 by clear * - hj0_ge5; omega] using hsp_j3)
    gs_D1 (by rw [LRTemplate.singSet_eq_singleton]; exact hs_B4)
    gs'_D1 (by rw [LRTemplate.singSet_eq_singleton]; exact hs'_B4)).1
  have hB4_sing : ∃ t : Fin T.nS, B₄ = T.singSet t ∧ E.singQ ≠ some t ∧ t ≠ s ∧
      t ≠ s' ∧ T.singEdge s t = true ∧ T.singEdge s' t = false := by
    have hB4m := hB₄_j4; rw [hπ_j4] at hB4m
    rcases mem_insert.1 hB4m with rfl | hBe4
    · exfalso
      have hdss' : Disjoint (T.singSet s) (T.singSet s') :=
        disjoint_singleton.2 (fun e ↦ hs'_ne_s (Sum.inr.inj e).symm)
      have d1 : degInto T.toGraph (T.singSet s ∪ T.singSet s') (.inr s) =
          (T.singEdge s s').toNat := by
        rw [degInto_union hdss',
          (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s s)).2
            (.inr s) (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s s')).2
            (.inr s) (mem_singleton_self _), T.singEdge_irrefl]
        simp
      have d2 : degInto T.toGraph (T.singSet s ∪ T.singSet s') (.inr s') =
          (T.singEdge s s').toNat := by
        rw [degInto_union hdss',
          (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s' s)).2
            (.inr s') (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s' s')).2
            (.inr s') (mem_singleton_self _), T.singEdge_irrefl, T.singEdge_symm]
        simp
      clear * - d1 d2 heq4; omega
    · have hB3m := (mem_erase.1 (mem_erase.1 hBe4).2).2; rw [hπ_j3] at hB3m
      rcases mem_insert.1 hB3m with rfl | hBe3
      · exact absurd rfl hB₄_ne
      · have hB2m := (mem_erase.1 (mem_erase.1 hBe3).2).2; rw [hπ_j2] at hB2m
        rcases mem_insert.1 hB2m with rfl | hBe2
        · exfalso
          have hz : ∀ u : Fin T.nS, E.singQ ≠ some u →
              degInto T.toGraph E₀ (.inr u) = 0 := fun u hnu ↦ by
            have h0 : degInto T.toGraph U₀ (.inr u) = 0 := by
              rw [degInto_union hdisj_02,
                (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 0)
                  (by omega) u).2).2 (.inr u) (mem_singleton_self _),
                (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 2)
                  (by omega) u).2).2 (.inr u) (mem_singleton_self _),
                (T.spCount_eq_zero_iff 0).1 hspc0 u,
                (T.spCount_eq_zero_iff 2).1 hspc2_raw u]; rfl
            have hc : degInto T.toGraph (E.chainClass 0) (.inr u) = 0 := by
              rw [hchain0, degInto_union hdisj_3_c4, LRTemplate.c4_eq_union, Nat.sub_zero,
                Nat.add_zero,
                degInto_union (T.pSet_disjoint (by omega)),
                (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 3)
                  (by omega) u).2).2 (.inr u) (mem_singleton_self _),
                (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.a)
                  (by omega) u).2).2 (.inr u) (mem_singleton_self _),
                (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.b)
                  (by omega) u).2).2 (.inr u) (mem_singleton_self _),
                hsp_singAtQ_ch0 u hnu, (T.spCount_eq_zero_iff T.a).1 hia_sp_k.2.1 u]
              have hbu : T.sp u T.b = false := by
                have hu_j0 : T.singSet u ∈ colorPartition T.toGraph j₀ := by
                  rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <|
                    mem_union_left _ <| mem_image.2 ⟨u, mem_filter.2 ⟨mem_univ u, hnu⟩, rfl⟩
                have hbal : IsBalancedWrt T.toGraph (E.chainClass 0) (T.singSet u) := by
                  by_contra hnb
                  have hu' := (isBalancedWrt_or_isUnbalancedWrt
                    (E.chainClass_nonempty (Nat.zero_le _)) _).resolve_left hnb
                  have hm := (((lem_work_backwards hT.isLR hT.hcard_gt1 hj0_lt).2
                    hj0_ge1 hsp_j0).1 _ hu_j0).1 (by rwa [hCr_eq hj0_lt])
                  rcases hm with e | e <;>
                    exact not_mem_pSet_inr_l34 T u _ (by rw [← e]; exact mem_singleton_self _)
                have he := eq_of_isBalancedWrt_of_subsets hbal
                  (by rw [hchain0,
                    LRTemplate.c4_eq_union]; exact subset_union_left.trans subset_union_right)
                  (by rw [hchain0, LRTemplate.c4_eq_union]
                      exact subset_union_right.trans subset_union_right)
                  (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) u).1
                  (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) u).1
                have hua := (T.spCount_eq_zero_iff T.a).1 hia_sp_k.2.1 u
                cases b : T.sp u T.b <;> simp [b, hua] at he ⊢
              rw [hbu]; rfl
            rw [degInto_union hdisj_U0ch0, h0, hc]
          rw [hz s hsq, hz s' hs'_nq] at heq4; clear * - heq4; omega
        · have hB1m := (mem_erase.1 (mem_erase.1 hBe2).2).2; rw [hπ_j1] at hB1m
          rcases mem_insert.1 hB1m with rfl | hBe1
          · exact absurd rfl (mem_erase.1 (mem_erase.1 hBe2).2).1
          · have hB0m := (mem_erase.1 (mem_erase.1 hBe1).2).2
            rw [hπ_j0, hlp0, Iic_zero, image_singleton] at hB0m
            simp only [StandardEndData.mt_eq_cases, hsq', show E.c - 1 = 4 by omega, mem_union,
              mem_singleton] at hB0m
            rcases hB0m with ((hSing | rfl) | hP) | hMt
            · obtain ⟨t, ht_f, rfl⟩ := mem_image.1 hSing
              have ht_nq : E.singQ ≠ some t := (mem_filter.1 ht_f).2
              have ht_ns : t ≠ s := fun e ↦ (mem_erase.1 (mem_erase.1 hBe4).2).1 (by rw [e])
              have ht_ns' : t ≠ s' := fun e ↦ (mem_erase.1 hBe4).1 (by rw [e])
              have e1 := (classDeg_eq_some_iff.1
                (T.classDeg_singSet_singSet ha2 hab s t)).2 (.inr s) (mem_singleton_self _)
              have e2 := (classDeg_eq_some_iff.1
                (T.classDeg_singSet_singSet ha2 hab s' t)).2 (.inr s') (mem_singleton_self _)
              rw [e1, e2] at heq4
              have hst : T.singEdge s t = true := by
                cases b1 : T.singEdge s t
                · cases b2 : T.singEdge s' t
                  · simp only [b1, b2, Bool.toNat_false] at heq4; clear * - heq4; omega
                  · simp only [b1, b2, Bool.toNat_false, Bool.toNat_true] at heq4
                    clear * - heq4; omega
                · rfl
              have hs't : T.singEdge s' t = false := by
                cases b2 : T.singEdge s' t
                · rfl
                · simp only [hst, b2, Bool.toNat_true] at heq4; clear * - heq4; omega
              exact ⟨t, rfl, ht_nq, ht_ns, ht_ns', hst, hs't⟩
            · exact absurd rfl (mem_erase.1 hBe2).1
            · obtain ⟨i, hi_f, rfl⟩ := mem_image.1 hP
              obtain ⟨hi_lt, hcond⟩ := mem_filter.1 hi_f; rw [mem_range] at hi_lt
              have hi1' : i = 1 := by
                have hn0 : i ≠ 0 := fun e ↦ (mem_erase.1 (mem_erase.1 hBe1).2).1 (by rw [e])
                have hn2 : i ≠ 2 := fun e ↦ (mem_erase.1 hBe1).1 (by rw [e])
                clear * - hi_lt hcond hn0 hn2 hd4 hb1; omega
              exact absurd (by rw [hi1']) (mem_erase.1 (mem_erase.1 hBe3).2).1
            · exact absurd (hMt.trans hch1_M1.symm) (mem_erase.1 hBe3).1
  obtain ⟨t, rfl, ht_nq, ht_ns, ht_ns', hse_st, hse_s't⟩ := hB4_sing
  have hD1t_ne_univ : (M ∪ E.chainClass 1) ∪ T.singSet t ≠ univ := fun e ↦ by
    obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
    rcases mem_union.1 (e ▸ mem_univ x0) with hD | ht'
    · exact Finset.disjoint_left.1 (disjoint_of_mem_colorPartition hE0_j4 hD1_j4
        (fun eq ↦ hE0_no_sing sq (by
          dsimp [E₀, U₀] at eq; rw [eq]; exact mem_union_right _ hsq_M1)))
        (mem_union_left _ (mem_union_left _ hx0)) hD
    · exact not_mem_pSet_inr_l34 T t 0 (mem_singleton.1 ht' ▸ hx0)
  obtain ⟨hj0_ge6, _, hsame_D1t⟩ : 6 ≤ j₀ ∧ (M ∪ E.chainClass 1) ∪ T.singSet t ≠ univ ∧
      ∀ x ∈ (M ∪ E.chainClass 1) ∪ T.singSet t,
      ∀ y ∈ (M ∪ E.chainClass 1) ∪ T.singSet t,
        T.toGraph.degree x = T.toGraph.degree y := by
    rcases isSplitPair_dichotomy hT.isLR (by clear * - hj0_ge5; omega)
        (by clear * - hj0_lt; omega) hsp_j4 with ⟨_, hu, _⟩ | ⟨h2, hne, hs⟩
    · exact absurd hu hD1t_ne_univ
    · exact ⟨by clear * - h2 hj0_ge5; omega, hne, hs⟩
  have hdeg_t3 : T.toGraph.degree (.inr t) = 3 :=
    (hsame_D1t (.inr t) (mem_union_right _ (mem_singleton_self _)) (.inr sq)
      (mem_union_left _ (mem_union_right _ hsq_M1))).trans hd3'
  have hsp_t_all0 : T.singPairCount t = 0 := (T.singPairCount_eq_zero_iff t).2 fun i ↦ by
    by_cases hi : i < 7
    · rcases (by clear * - hi; omega :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (T.spCount_eq_zero_iff 0).1 hspc0 t
      · obtain ⟨x1, hx1⟩ := T.pSet_nonempty (m := 1) (by omega)
        have hd1 := (hD1_deg3 x1 (mem_union_left _ hx1)).symm.trans
          (T.degree_of_mem_pSet ha2 hab hb (by omega) hx1)
        simp only [LRTemplate.pairDegVal_eq_sum] at hd1
        simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 1 + 1 < T.nP by omega, ↓reduceIte,
          show 1 ≠ T.a by omega, show 1 ≠ T.b by omega, or_self, hkc1_0] at hd1
        have hsp1_le1 : T.spCount 1 ≤ 1 := by clear * - hd1; omega
        cases bt : T.sp t 1
        · rfl
        · exfalso
          have hsub : ({s, t} : Finset (Fin T.nS)) ⊆ univ.filter (fun u ↦ T.sp u 1) := by
            intro u hu; rcases mem_insert.1 hu with rfl | hu'
            · exact mem_filter.2 ⟨mem_univ _, hs1⟩
            · rw [mem_singleton.1 hu']; exact mem_filter.2 ⟨mem_univ _, bt⟩
          have hle := card_le_card hsub; rw [card_pair ht_ns.symm] at hle
          simp only [LRTemplate.spCount_eq_card] at hsp1_le1; clear * - hle hsp1_le1; omega
      · exact (T.spCount_eq_zero_iff 2).1 hspc2_raw t
      · exact hsp_singAtQ_ch0 t ht_nq
      · have hse_f : T.singEdge sq t = false := by
          cases b : T.singEdge sq t
          · rfl
          · exact absurd (hs'_uniq t b) ht_ns'
        exact (hM1_bal_s t ht_nq).trans hse_f
      · rw [show (5 : ℕ) = T.a by omega]
        exact (T.spCount_eq_zero_iff T.a).1 hia_sp_k.2.1 t
      · have ht_j0 : T.singSet t ∈ colorPartition T.toGraph j₀ := by
          rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
            mem_image.2 ⟨t, mem_filter.2 ⟨mem_univ t, ht_nq⟩, rfl⟩
        have hbal : IsBalancedWrt T.toGraph (E.chainClass 0) (T.singSet t) := by
          by_contra hnb
          have hu' := (isBalancedWrt_or_isUnbalancedWrt
            (E.chainClass_nonempty (Nat.zero_le _)) _).resolve_left hnb
          have hm := (((lem_work_backwards hT.isLR hT.hcard_gt1 hj0_lt).2
            hj0_ge1 hsp_j0).1 _ ht_j0).1 (by rwa [hCr_eq hj0_lt])
          rcases hm with e | e <;>
            exact not_mem_pSet_inr_l34 T t _ (by rw [← e]; exact mem_singleton_self _)
        have he := eq_of_isBalancedWrt_of_subsets hbal
          (by rw [hchain0,
            LRTemplate.c4_eq_union]; exact subset_union_left.trans subset_union_right)
          (by rw [hchain0,
            LRTemplate.c4_eq_union]; exact subset_union_right.trans subset_union_right)
          (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) t).1
          (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) t).1
        have hta := (T.spCount_eq_zero_iff T.a).1 hia_sp_k.2.1 t
        rw [show T.b = 6 by omega] at he
        cases b : T.sp t 6 <;> simp [b, hta] at he ⊢
    · simp [LRTemplate.sp_eq_dite, show ¬ (i < T.nP) by omega]
  have hss_t3 : T.singSingCount t = 3 := by
    have hdt := T.degree_sing_eq ha2 hab t; clear * - hdt hdeg_t3 hsp_t_all0; omega
  have hgt1 : 1 < ((univ.filter (fun u : Fin T.nS ↦ T.singEdge t u)).erase s).card := by
    have hm : s ∈ univ.filter (fun u : Fin T.nS ↦ T.singEdge t u) :=
      mem_filter.2 ⟨mem_univ _, (T.singEdge_symm t s).trans hse_st⟩
    rw [card_erase_of_mem hm]; simp only [LRTemplate.singSingCount_eq_card] at hss_t3
    clear * - hss_t3; omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := one_lt_card.1 hgt1
  have hu_ok : ∀ u ∈ (univ.filter (fun w : Fin T.nS ↦ T.singEdge t w)).erase s,
      E.singQ ≠ some u ∧ u ≠ s ∧ u ≠ s' ∧ u ≠ t ∧ T.singEdge t u = true := fun u hu ↦ by
    have hns : u ≠ s := (mem_erase.1 hu).1
    have htu : T.singEdge t u = true := (mem_filter.1 (mem_erase.1 hu).2).2
    refine ⟨fun e ↦ ?_, hns, fun e ↦ ?_, fun e ↦ ?_, htu⟩
    · have huq : u = sq := Option.some.inj (hsq'.symm.trans e).symm
      rw [huq, T.singEdge_symm] at htu; exact ht_ns' (hs'_uniq t htu)
    · rw [e, T.singEdge_symm, hse_s't] at htu; cases htu
    · rw [e, T.singEdge_irrefl] at htu; cases htu
  obtain ⟨hu1_nq, hu1_ns, hu1_ns', hu1_nt, htu1⟩ := hu_ok u₁ hu₁
  obtain ⟨hu2_nq, hu2_ns, hu2_ns', hu2_nt, htu2⟩ := hu_ok u₂ hu₂
  have hj5_lt : (j₀ - 5) + 1 < Fintype.card (LRVertex T) := by clear * - hj0_lt hj0_ge6; omega
  obtain ⟨_, _, _, hCr_j5, hπ_j5⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj5_lt (by simpa [show (j₀ - 5) + 1 = j₀ - 4 by clear * - hj0_ge6; omega] using hsp_j4)
  rw [Nat.add_sub_cancel, show (j₀ - 5) + 1 = j₀ - 4 by clear * - hj0_ge6; omega] at hπ_j5
  have hCr_j5' : splitClass hT.isLR (j₀ - 5) hj5_lt =
      (M ∪ E.chainClass 1) ∪ T.singSet t := by convert hCr_j5 using 2; clear * - hj0_ge6; omega
  have hE0_j5 : E₀ ∈ colorPartition T.toGraph (j₀ - 5) := by
    rw [hπ_j5]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hE0_no_sing t
      (by dsimp [E₀, U₀] at e; rw [e]; exact mem_singleton_self _),
      mem_erase.2 ⟨fun e ↦ hE0_no_sing sq
        (by dsimp [E₀, U₀] at e; rw [e]; exact mem_union_right _ hsq_M1), hE0_j4⟩⟩)
  have hu_j5 : ∀ u, E.singQ ≠ some u → u ≠ s → u ≠ s' → u ≠ t →
      T.singSet u ∈ colorPartition T.toGraph (j₀ - 5) := fun u hnq hns hns' hnt ↦ by
    have hu4 : T.singSet u ∈ colorPartition T.toGraph (j₀ - 4) := by
      rw [hπ_j4]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hns' (T.singSet_inj e),
        mem_erase.2 ⟨fun e ↦ hns (T.singSet_inj e), hu_j3 u hnq⟩⟩)
    rw [hπ_j5]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hnt (T.singSet_inj e),
      mem_erase.2 ⟨fun e ↦ hD1_no_sing u hnq (by rw [← e]; exact mem_singleton_self _), hu4⟩⟩)
  have hu_E0_5 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 5) hj5_lt) E₀ := by
    rw [hCr_j5']
    refine isUnbalancedWrt_iff.2 ⟨.inr sq, mem_union_left _ (mem_union_right _ hsq_M1),
      .inr t, mem_union_right _ (mem_singleton_self _), ?_⟩
    have h1 : degInto T.toGraph E₀ (.inr sq) = 2 := by
      have h2 := (classDeg_eq_some_iff.1 (E.chainClass_consec hmax (m := 0) hK).2).2
        (.inr sq) hsq_M1
      simp only [show ¬ (0 < E.lp) by clear * - hlp0; omega, ↓reduceIte, hstep0] at h2
      rw [degInto_union hdisj_U0ch0, h2, degInto_union hdisj_02,
        (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 0)
          (by omega) sq).2).2 (.inr sq) (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 2)
          (by omega) sq).2).2 (.inr sq) (mem_singleton_self _),
        (T.spCount_eq_zero_iff 0).1 hspc0 sq, (T.spCount_eq_zero_iff 2).1 hspc2_raw sq]
      rfl
    have h2 : degInto T.toGraph E₀ (.inr t) = 0 := by
      rw [degInto_union hdisj_U0ch0, degInto_union hdisj_02,
        hchain0, degInto_union hdisj_3_c4, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero,
        degInto_union (T.pSet_disjoint (by omega)),
        (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 0)
          (by omega) t).2).2 (.inr t) (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 2)
          (by omega) t).2).2 (.inr t) (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 3)
          (by omega) t).2).2 (.inr t) (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.a)
          (by omega) t).2).2 (.inr t) (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.b)
          (by omega) t).2).2 (.inr t) (mem_singleton_self _),
        (T.singPairCount_eq_zero_iff t).1 hsp_t_all0 0,
        (T.singPairCount_eq_zero_iff t).1 hsp_t_all0 2,
        (T.singPairCount_eq_zero_iff t).1 hsp_t_all0 3,
        (T.singPairCount_eq_zero_iff t).1 hsp_t_all0 T.a,
        (T.singPairCount_eq_zero_iff t).1 hsp_t_all0 T.b]; rfl
    clear * - h1 h2; omega
  have hu_u_5 : ∀ u, u ≠ s' → T.singEdge t u = true →
      IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 5) hj5_lt) (T.singSet u) :=
    fun u hns' htu ↦ by
      rw [hCr_j5']
      refine isUnbalancedWrt_iff.2 ⟨.inr sq, mem_union_left _ (mem_union_right _ hsq_M1),
        .inr t, mem_union_right _ (mem_singleton_self _), ?_⟩
      have h0 : degInto T.toGraph (T.singSet u) (.inr sq) = 0 := by
        have hse_f : T.singEdge sq u = false := by
          cases b : T.singEdge sq u
          · rfl
          · exact absurd (hs'_uniq u b) hns'
        simpa [hse_f] using (classDeg_eq_some_iff.1
          (T.classDeg_singSet_singSet ha2 hab sq u)).2 (.inr sq) (mem_singleton_self _)
      have h1 : degInto T.toGraph (T.singSet u) (.inr t) = 1 := by
        simpa [htu] using (classDeg_eq_some_iff.1
          (T.classDeg_singSet_singSet ha2 hab t u)).2 (.inr t) (mem_singleton_self _)
      clear * - h0 h1; omega
  exact not_three_unbalanced hT.isLR (by clear * - hj0_ge6; omega) hj5_lt
    hE0_j5 (hu_j5 u₁ hu1_nq hu1_ns hu1_ns' hu1_nt) (hu_j5 u₂ hu2_nq hu2_ns hu2_ns' hu2_nt)
    (fun e ↦ hE0_no_sing u₁ (by dsimp [E₀, U₀] at e; rw [e]; exact mem_singleton_self _))
    (fun e ↦ hE0_no_sing u₂ (by dsimp [E₀, U₀] at e; rw [e]; exact mem_singleton_self _))
    (fun e ↦ hu12 (T.singSet_inj e))
    hu_E0_5 (hu_u_5 u₁ hu1_ns' htu1) (hu_u_5 u₂ hu2_ns' htu2)

include hmax in
private lemma StandardEndData.l34_d4_no_sp1_lp0_deg4 (hd4 : E.d = T.ell + 4) (hlp0 : E.lp = 0)
    (ht1 : E.t = 1) (hb1 : T.b = T.a + 1) {s sq : Fin T.nS} (hsq : E.singQ ≠ some s)
    (hsq' : E.singQ = some sq) (hs1 : T.sp s 1 = true) (hstep0 : E.chainStepDeg 0 = 1)
    (hia_sp_k : T.intr T.a = false ∧ T.spCount T.a = 0 ∧ T.k22Count T.a = 0)
    (hsp_singAtQ_ch0 : ∀ u : Fin T.nS, E.singQ ≠ some u → T.sp u 3 = false)
    (hM_mt_zero : T.k22 1 (E.c - 1) = false ∧ T.sp sq 1 = false)
    (hspc0 : T.spCount 0 = 0) (hspc2_raw : T.spCount 2 = 0) (hkc2_raw : T.k22Count 2 = 0)
    (hj0_ge1 : 1 ≤ E.q - T.ell - 1) (hj0_ge4 : 4 ≤ E.q - T.ell - 1)
    (hj0_lt : E.q - T.ell - 1 + 1 < Fintype.card (LRVertex T))
    (hchain0 : E.chainClass 0 = T.pSet 3 ∪ T.c4 0)
    (hCr_eq : ∀ hlt : E.q - T.ell - 1 + 1 < Fintype.card (LRVertex T),
      splitClass hT.isLR (E.q - T.ell - 1) hlt = E.chainClass 0)
    (hπ_j0 : colorPartition T.toGraph (E.q - T.ell - 1) =
      E.singAtQ ∪ (Iic E.lp).image E.chainClass ∪
        ((range T.nP).filter (fun i ↦ i + T.ell + 1 < E.d ∨ T.a < i ∧ i < T.b)).image T.pSet ∪
        E.mt)
    (hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell - 1) (T.pSet 0) (T.pSet 2))
    (hdisj_02 : Disjoint (T.pSet 0) (T.pSet 2))
    (hdisj_3_c4 : Disjoint (T.pSet 3) (T.c4 0))
    (hdisj_U0ch0 : Disjoint (T.pSet 0 ∪ T.pSet 2) (E.chainClass 0))
    (hdisj_M1 : Disjoint (T.pSet 1) (E.chainClass 1))
    (hj3_lt : (E.q - T.ell - 1 - 3) + 1 < Fintype.card (LRVertex T))
    (hCr_j3' : splitClass hT.isLR (E.q - T.ell - 1 - 3) hj3_lt = T.pSet 1 ∪ E.chainClass 1)
    (hE0_j3 : (T.pSet 0 ∪ T.pSet 2) ∪ E.chainClass 0 ∈
      colorPartition T.toGraph (E.q - T.ell - 1 - 3))
    (hE0_no_sing : ∀ u : Fin T.nS, (.inr u : LRVertex T) ∉
      (T.pSet 0 ∪ T.pSet 2) ∪ E.chainClass 0)
    (hu_j3 : ∀ u : Fin T.nS, E.singQ ≠ some u →
      T.singSet u ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 3))
    (hch1_M1 : E.chainClass 1 = T.pSet 4 ∪ T.singSet sq)
    (hsq_M1 : (.inr sq : LRVertex T) ∈ E.chainClass 1)
    (hsp_sqc : T.sp sq E.c = false) (hsp_sq6 : T.sp sq 6 = true)
    (hsp_sq_other : ∀ i < 7, i ≠ 4 → i ≠ 6 → T.sp sq i = false)
    (hM1_bal_s : ∀ u : Fin T.nS, E.singQ ≠ some u → T.sp u 4 = T.singEdge sq u)
    (hse_sq_s : T.singEdge sq s = false)
    (hs_M1_0 : classDeg T.toGraph (E.chainClass 1) (T.singSet s) = some 0)
    (hM_s1 : classDeg T.toGraph (T.pSet 1) (T.singSet s) = some 1)
    (hD1_j3 : T.pSet 1 ∪ E.chainClass 1 ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 3))
    (hD1_no_sing : ∀ u : Fin T.nS, E.singQ ≠ some u →
      (.inr u : LRVertex T) ∉ T.pSet 1 ∪ E.chainClass 1)
    (hsame_D1 : ∀ x ∈ T.pSet 1 ∪ E.chainClass 1, ∀ y ∈ T.pSet 1 ∪ E.chainClass 1,
      T.toGraph.degree x = T.toGraph.degree y)
    (hd4' : T.toGraph.degree (.inr sq) = 4) :
    False := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, _, _, _, _, _⟩ := E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hK : 0 < E.lp + E.t := by omega
  have hspec := E.ht1_spec sq hsq'
  let j₀ := E.q - T.ell - 1
  let U₀ := T.pSet 0 ∪ T.pSet 2
  let M := T.pSet 1
  let E₀ := U₀ ∪ E.chainClass 0
  have hD1_deg4 : ∀ x ∈ M ∪ E.chainClass 1, T.toGraph.degree x = 4 := fun x hx ↦
    (hsame_D1 x hx (.inr sq) (mem_union_right _ hsq_M1)).trans hd4'
  have hu_s3 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 3) hj3_lt) (T.singSet s) := by
    rw [hCr_j3']
    exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
      hM_s1 hs_M1_0 (by decide)
  cases hsp_sq4 : T.sp sq 4
  · have hspc1 : T.singPairCount sq = 1 := by
      have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {6} :=
        eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_range.2 (by omega), hsp_sq6⟩,
          fun i hi ↦ by
            by_contra h6
            have hti := (mem_filter.1 hi).2
            by_cases h4 : i = 4
            · rw [h4, hsp_sq4] at hti; cases hti
            · rw [hsp_sq_other i (by have := mem_range.1 (mem_filter.1 hi).1; omega)
                h4 h6] at hti; cases hti⟩
      simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
    have hss2 : T.singSingCount sq = 2 := by
      have hds := T.degree_sing_eq ha2 hab sq; clear * - hds hd4' hspc1; omega
    obtain ⟨t₁, ht₁, t₂, ht₂, ht12⟩ := one_lt_card.1 (by
      simp only [LRTemplate.singSingCount_eq_card] at hss2; clear * - hss2; omega :
      1 < (univ.filter (fun u : Fin T.nS ↦ T.singEdge sq u)).card)
    have ht_ok : ∀ t, T.singEdge sq t = true →
        E.singQ ≠ some t ∧ t ≠ s ∧ T.sp t 1 = false ∧ T.sp t 4 = true := fun t hse ↦ by
      have hnq : E.singQ ≠ some t := fun e ↦ by
        have : t = sq := Option.some.inj (hsq'.symm.trans e).symm
        rw [this, T.singEdge_irrefl] at hse; cases hse
      have hns : t ≠ s := fun e ↦ by rw [e, hse_sq_s] at hse; cases hse
      have ht4 : T.sp t 4 = true := (hM1_bal_s t hnq).trans hse
      have ht1' : T.sp t 1 = false := by
        cases b : T.sp t 1
        · rfl
        · exfalso
          have hpc : 2 ≤ T.singPairCount t := by
            have hsub : ({1, 4} : Finset ℕ) ⊆ (range T.nP).filter (fun i ↦ T.sp t i) := by
              intro i hi; rcases mem_insert.1 hi with rfl | hi'
              · exact mem_filter.2 ⟨mem_range.2 (by omega), b⟩
              · rw [mem_singleton.1 hi']; exact mem_filter.2 ⟨mem_range.2 (by omega), ht4⟩
            have := card_le_card hsub; rw [card_pair (by decide)] at this; exact this
          have hss : 1 ≤ T.singSingCount t :=
            card_pos.2 ⟨sq, mem_filter.2 ⟨mem_univ _, (T.singEdge_symm t sq).trans hse⟩⟩
          have hdt := T.degree_sing_eq ha2 hab t; have hm := hmax (.inr t)
          clear * - hdt hm hpc hss; omega
      exact ⟨hnq, hns, ht1', ht4⟩
    obtain ⟨ht1_nq, ht1_ns, ht1_1, ht1_4⟩ := ht_ok t₁ (mem_filter.1 ht₁).2
    obtain ⟨ht2_nq, ht2_ns, ht2_1, ht2_4⟩ := ht_ok t₂ (mem_filter.1 ht₂).2
    have hu_t : ∀ t, T.singEdge sq t = true → T.sp t 1 = false → T.sp t 4 = true →
        IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 3) hj3_lt) (T.singSet t) :=
      fun t hse h1 h4 ↦ by
        have hM_t : classDeg T.toGraph M (T.singSet t) = some 0 := by
          simpa [h1] using (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) t).1
        have hM1_t : classDeg T.toGraph (E.chainClass 1) (T.singSet t) = some 1 := by
          rw [hch1_M1]
          exact classDeg_union_left
            (by simpa [h4] using (T.classDeg_pSet_singSet ha2 hab (i := 4) (by omega) t).1)
            (by simpa [hse] using T.classDeg_singSet_singSet ha2 hab sq t)
        rw [hCr_j3']
        exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right hM_t hM1_t (by decide)
    exact not_three_unbalanced hT.isLR (by clear * - hj0_ge4; omega) hj3_lt
      (hu_j3 s hsq) (hu_j3 t₁ ht1_nq) (hu_j3 t₂ ht2_nq)
      (fun e ↦ ht1_ns (T.singSet_inj e).symm)
      (fun e ↦ ht2_ns (T.singSet_inj e).symm) (fun e ↦ ht12 (T.singSet_inj e))
      hu_s3 (hu_t t₁ (mem_filter.1 ht₁).2 ht1_1 ht1_4)
      (hu_t t₂ (mem_filter.1 ht₂).2 ht2_1 ht2_4)
  · obtain ⟨_, _, hse_sq0⟩ := hT.sing_full_of_two_pairs hmax (by decide : (4 : ℕ) ≠ 6)
      hsp_sq4 hsp_sq6
    have hk14 : T.k22 1 4 = false := by
      rw [show (4 : ℕ) = E.c - 1 by omega]; exact hM_mt_zero.1
    have hM1_in_D1 : classDeg T.toGraph (E.chainClass 1) (M ∪ E.chainClass 1) = some 2 := by
      have hM1_M0 : classDeg T.toGraph (E.chainClass 1) M = some 0 := by
        rw [hch1_M1]
        have g41 : classDeg T.toGraph (T.pSet 4) M = some 0 := by
          simpa [(T.k22_symm 4 1).trans hk14] using
            T.classDeg_pSet_k22 ha2 hab (i := 4) (j := 1)
              (by omega) (by omega) (by omega) (by omega) (by omega)
        have gsq1 : classDeg T.toGraph (T.singSet sq) M = some 0 := by
          simpa [hM_mt_zero.2] using
            (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) sq).2
        exact classDeg_union_left g41 gsq1
      have hhi4 : T.intr 4 = true := by
        obtain ⟨x4, hx4⟩ := T.pSet_nonempty (m := 4) (by omega)
        have hd4'' := (hD1_deg4 x4 (mem_union_right _ (by
          rw [hch1_M1]; exact mem_union_left _ hx4))).symm.trans
          (T.degree_of_mem_pSet ha2 hab hb (by omega) hx4)
        have hkc4 : T.k22Count 4 = 0 := (T.k22Count_eq_zero_iff 4).2 fun j ↦ by
          by_cases hj : j < 7
          · rcases (by clear * - hj; omega :
              j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact (hT.k22_zero_at_zero hmax 4).2
            · exact (T.k22_symm 4 1).trans hk14
            · exact (T.k22_symm 4 2).trans ((T.k22Count_eq_zero_iff 2).1 hkc2_raw 4)
            · exact T.k22_clean 4 3 (Or.inl ⟨by omega, by omega⟩)
            · exact T.k22_clean 4 4 (Or.inl ⟨by omega, by omega⟩)
            · exact T.k22_clean 4 5 (Or.inl ⟨by omega, by omega⟩)
            · have h := hspec.2.2.2.2.1
              rw [show E.c - 1 = 4 by omega, show T.nP - 1 = 6 by omega] at h
              exact h.trans hsp_sqc
          · simp [LRTemplate.k22_eq_dite, show ¬ (j < T.nP) by omega]
        have hspc4 : T.spCount 4 = 1 := by
          have f : univ.filter (fun u : Fin T.nS ↦ T.sp u 4) = {sq} :=
            eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp_sq4⟩,
              fun u hu ↦ by
                by_contra hnu
                have hnq : E.singQ ≠ some u := fun e ↦
                  hnu (Option.some.inj (hsq'.symm.trans e)).symm
                have h0 := (hM1_bal_s u hnq).trans (hse_sq0 u)
                have htu := (mem_filter.1 hu).2; rw [h0] at htu; cases htu⟩
          simp only [LRTemplate.spCount_eq_card]; rw [f, card_singleton]
        simp only [LRTemplate.pairDegVal_eq_sum] at hd4''
        simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 4 + 1 < T.nP by omega, ↓reduceIte,
          show 4 ≠ T.a by omega, show 4 ≠ T.b by omega, or_self, hkc4, hspc4] at hd4''
        cases b : T.intr 4
        · simp only [b, Bool.toNat_false] at hd4''; clear * - hd4''; omega
        · rfl
      have hM1_M1 : classDeg T.toGraph (E.chainClass 1) (E.chainClass 1) = some 2 := by
        rw [hch1_M1]
        have g1 : classDeg T.toGraph (T.pSet 4) (T.pSet 4 ∪ T.singSet sq) = some 2 := by
          simpa [hhi4, hsp_sq4] using classDeg_union_right (T.pSet_disjoint_singSet 4 sq)
            (T.classDeg_pSet_self ha2 hab (i := 4) (by omega))
            (T.classDeg_pSet_singSet ha2 hab (i := 4) (by omega) sq).1
        have gss : classDeg T.toGraph (T.singSet sq) (T.singSet sq) = some 0 := by
          simpa [T.singEdge_irrefl] using T.classDeg_singSet_singSet ha2 hab sq sq
        have g2 : classDeg T.toGraph (T.singSet sq) (T.pSet 4 ∪ T.singSet sq) = some 2 := by
          simpa [hsp_sq4] using classDeg_union_right (T.pSet_disjoint_singSet 4 sq)
            (T.classDeg_pSet_singSet ha2 hab (i := 4) (by omega) sq).2 gss
        exact classDeg_union_left g1 g2
      exact classDeg_union_right hdisj_M1 hM1_M0 hM1_M1
    have hM_in_D1 : classDeg T.toGraph M (M ∪ E.chainClass 1) = some (T.intr 1).toNat := by
      have hM_M1 : classDeg T.toGraph M (E.chainClass 1) = some 0 := by
        rw [hch1_M1]
        simpa [hk14, hM_mt_zero.2] using
          classDeg_union_right (T.pSet_disjoint_singSet 4 sq)
            (T.classDeg_pSet_k22 ha2 hab (i := 1) (j := 4)
              (by omega) (by omega) (by omega) (by omega) (by omega))
            (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) sq).1
      exact classDeg_union_right hdisj_M1
        (T.classDeg_pSet_self ha2 hab (i := 1) (by omega)) hM_M1
    have hu_D1_self : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 3) hj3_lt)
        (M ∪ E.chainClass 1) := by
      rw [hCr_j3']
      exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
        hM_in_D1 hM1_in_D1 (by cases T.intr 1 <;> decide)
    obtain ⟨hsp_j3, _, _⟩ := isSplitPair_of_two_unbalanced hT.isLR (by clear * - hj0_ge4; omega)
      hj3_lt hD1_j3 (hu_j3 s hsq)
      (fun e ↦ hD1_no_sing s hsq (by rw [e]; exact mem_singleton_self _))
      hu_D1_self hu_s3
    have hD1s_ne_univ : (M ∪ E.chainClass 1) ∪ T.singSet s ≠ univ := fun e ↦ by
      obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
      rcases mem_union.1 (e ▸ mem_univ x0) with hD | hs'
      · exact Finset.disjoint_left.1 (disjoint_of_mem_colorPartition hE0_j3 hD1_j3
          (fun eq ↦ hE0_no_sing sq (by rw [eq]; exact mem_union_right _ hsq_M1)))
          (mem_union_left _ (mem_union_left _ hx0)) hD
      · exact not_mem_pSet_inr_l34 T s 0 (mem_singleton.1 hs' ▸ hx0)
    obtain ⟨hj0_ge5, _, hsame_D1s⟩ : 5 ≤ j₀ ∧ (M ∪ E.chainClass 1) ∪ T.singSet s ≠ univ ∧
        ∀ x ∈ (M ∪ E.chainClass 1) ∪ T.singSet s,
        ∀ y ∈ (M ∪ E.chainClass 1) ∪ T.singSet s,
          T.toGraph.degree x = T.toGraph.degree y := by
      rcases isSplitPair_dichotomy hT.isLR (by clear * - hj0_ge4; omega)
          (by clear * - hj0_lt; omega) hsp_j3 with ⟨_, hu, _⟩ | ⟨h2, hne, hs⟩
      · exact absurd hu hD1s_ne_univ
      · exact ⟨by clear * - h2 hj0_ge4; omega, hne, hs⟩
    have hdeg_s4 : T.toGraph.degree (.inr s) = 4 :=
      (hsame_D1s (.inr s) (mem_union_right _ (mem_singleton_self _)) (.inr sq)
        (mem_union_left _ (mem_union_right _ hsq_M1))).trans hd4'
    have hspc_s1 : T.singPairCount s = 1 := by
      have f : (range T.nP).filter (fun i ↦ T.sp s i) = {1} :=
        eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_range.2 (by omega), hs1⟩,
          fun i hi ↦ by
            have hi7 : i < 7 := by have := mem_range.1 (mem_filter.1 hi).1; omega
            have hti := (mem_filter.1 hi).2
            rcases (by clear * - hi7; omega :
              i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [(T.spCount_eq_zero_iff 0).1 hspc0 s] at hti; cases hti
            · rfl
            · rw [(T.spCount_eq_zero_iff 2).1 hspc2_raw s] at hti; cases hti
            · rw [hsp_singAtQ_ch0 s hsq] at hti; cases hti
            · rw [(hM1_bal_s s hsq).trans (hse_sq0 s)] at hti; cases hti
            · rw [show (5 : ℕ) = T.a by omega,
                (T.spCount_eq_zero_iff T.a).1 hia_sp_k.2.1 s] at hti; cases hti
            · have hs_j0 : T.singSet s ∈ colorPartition T.toGraph j₀ := by
                rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <|
                  mem_union_left _ <| mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hsq⟩, rfl⟩
              have hbal : IsBalancedWrt T.toGraph (E.chainClass 0) (T.singSet s) := by
                by_contra hnb
                have hu' := (isBalancedWrt_or_isUnbalancedWrt
                  (E.chainClass_nonempty (Nat.zero_le _)) _).resolve_left hnb
                have hm := (((lem_work_backwards hT.isLR hT.hcard_gt1 hj0_lt).2
                  hj0_ge1 hsp_j0).1 _ hs_j0).1 (by rwa [hCr_eq hj0_lt])
                rcases hm with e | e <;>
                  exact not_mem_pSet_inr_l34 T s _ (by rw [← e]; exact mem_singleton_self _)
              have he := eq_of_isBalancedWrt_of_subsets hbal
                (by rw [hchain0,
                  LRTemplate.c4_eq_union]; exact subset_union_left.trans subset_union_right)
                (by rw [hchain0,
                  LRTemplate.c4_eq_union]; exact subset_union_right.trans subset_union_right)
                (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s).1
                (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s).1
              have hsa := (T.spCount_eq_zero_iff T.a).1 hia_sp_k.2.1 s
              rw [show T.b = 6 by omega] at he
              have h6 : T.sp s 6 = false := by
                cases b : T.sp s 6 <;> simp [b, hsa] at he ⊢
              rw [h6] at hti; cases hti⟩
      simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
    have hss_s2 : T.singSingCount s = 2 := by
      have hds := T.degree_sing_eq ha2 hab s; clear * - hds hdeg_s4 hspc_s1; omega
    obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := one_lt_card.1 (by
      simp only [LRTemplate.singSingCount_eq_card] at hss_s2; clear * - hss_s2; omega :
      1 < (univ.filter (fun u : Fin T.nS ↦ T.singEdge s u)).card)
    have hu_ok : ∀ u, T.singEdge s u = true → E.singQ ≠ some u ∧ u ≠ s := fun u hse ↦
      ⟨(fun e ↦ by
        have huq : u = sq := Option.some.inj (hsq'.symm.trans e).symm
        rw [huq, T.singEdge_symm, hse_sq0 s] at hse; cases hse),
       (fun e ↦ by rw [e, T.singEdge_irrefl] at hse; cases hse)⟩
    obtain ⟨hu1_nq, hu1_ns⟩ := hu_ok u₁ (mem_filter.1 hu₁).2
    obtain ⟨hu2_nq, hu2_ns⟩ := hu_ok u₂ (mem_filter.1 hu₂).2
    have hj4_lt : (j₀ - 4) + 1 < Fintype.card (LRVertex T) := by clear * - hj0_lt hj0_ge5; omega
    obtain ⟨_, _, _, hCr_j4, hπ_j4⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
      hj4_lt (by simpa [show (j₀ - 4) + 1 = j₀ - 3 by clear * - hj0_ge5; omega] using hsp_j3)
    rw [Nat.add_sub_cancel, show (j₀ - 4) + 1 = j₀ - 3 by clear * - hj0_ge5; omega] at hπ_j4
    have hCr_j4' : splitClass hT.isLR (j₀ - 4) hj4_lt =
        (M ∪ E.chainClass 1) ∪ T.singSet s := by convert hCr_j4 using 2; clear * - hj0_ge5; omega
    have hE0_j4 : E₀ ∈ colorPartition T.toGraph (j₀ - 4) := by
      rw [hπ_j4]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hE0_no_sing s
        (by dsimp [E₀, U₀] at e; rw [e]; exact mem_singleton_self _),
        mem_erase.2 ⟨fun e ↦ hE0_no_sing sq
          (by dsimp [E₀, U₀] at e; rw [e]; exact mem_union_right _ hsq_M1), hE0_j3⟩⟩)
    have hu_j4 : ∀ u, E.singQ ≠ some u → u ≠ s →
        T.singSet u ∈ colorPartition T.toGraph (j₀ - 4) := fun u hnq hns ↦ by
      rw [hπ_j4]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hns (T.singSet_inj e),
        mem_erase.2 ⟨fun e ↦ hD1_no_sing u hnq (by rw [← e]; exact mem_singleton_self _),
          hu_j3 u hnq⟩⟩)
    have hu_E0_4 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 4) hj4_lt) E₀ := by
      rw [hCr_j4']
      refine isUnbalancedWrt_iff.2 ⟨.inr sq, mem_union_left _ (mem_union_right _ hsq_M1),
        .inr s, mem_union_right _ (mem_singleton_self _), ?_⟩
      have h1 : degInto T.toGraph E₀ (.inr sq) = 2 := by
        have h2 := (classDeg_eq_some_iff.1 (E.chainClass_consec hmax (m := 0) hK).2).2
          (.inr sq) hsq_M1
        simp only [show ¬ (0 < E.lp) by clear * - hlp0; omega, ↓reduceIte, hstep0] at h2
        rw [degInto_union hdisj_U0ch0, h2, degInto_union hdisj_02,
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 0)
            (by omega) sq).2).2 (.inr sq) (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 2)
            (by omega) sq).2).2 (.inr sq) (mem_singleton_self _),
          (T.spCount_eq_zero_iff 0).1 hspc0 sq, (T.spCount_eq_zero_iff 2).1 hspc2_raw sq]
        rfl
      have h2 : degInto T.toGraph E₀ (.inr s) = 0 := by
        have h0 : ∀ i ∈ ({0, 2, 3, T.a, T.b} : Finset ℕ), T.sp s i = false := fun i hi ↦ by
          have hne1 : i ≠ 1 := by simp only [mem_insert, mem_singleton] at hi; omega
          cases b : T.sp s i
          · rfl
          · exfalso
            have hsub : ({1, i} : Finset ℕ) ⊆ (range T.nP).filter (fun m ↦ T.sp s m) := by
              intro m hm; rcases mem_insert.1 hm with rfl | hm'
              · exact mem_filter.2 ⟨mem_range.2 (by omega), hs1⟩
              · rw [mem_singleton.1 hm']
                have hi_lt : i < T.nP := by simp only [mem_insert, mem_singleton] at hi; omega
                exact mem_filter.2 ⟨mem_range.2 hi_lt, b⟩
            have hle := card_le_card hsub; rw [card_pair hne1.symm] at hle
            simp only [LRTemplate.singPairCount_eq_card] at hspc_s1; clear * - hle hspc_s1; omega
        rw [degInto_union hdisj_U0ch0, degInto_union hdisj_02,
          hchain0, degInto_union hdisj_3_c4, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero,
          degInto_union (T.pSet_disjoint (by omega)),
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 0)
            (by omega) s).2).2 (.inr s) (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 2)
            (by omega) s).2).2 (.inr s) (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 3)
            (by omega) s).2).2 (.inr s) (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.a)
            (by omega) s).2).2 (.inr s) (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.b)
            (by omega) s).2).2 (.inr s) (mem_singleton_self _),
          h0 0 (by simp), h0 2 (by simp), h0 3 (by simp), h0 T.a (by simp),
          h0 T.b (by simp)]; rfl
      clear * - h1 h2; omega
    have hu_u_4 : ∀ u, T.singEdge s u = true →
        IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 4) hj4_lt) (T.singSet u) :=
      fun u hsu ↦ by
        rw [hCr_j4']
        refine isUnbalancedWrt_iff.2 ⟨.inr sq, mem_union_left _ (mem_union_right _ hsq_M1),
          .inr s, mem_union_right _ (mem_singleton_self _), ?_⟩
        have h0 : degInto T.toGraph (T.singSet u) (.inr sq) = 0 := by
          simpa [hse_sq0 u] using (classDeg_eq_some_iff.1
            (T.classDeg_singSet_singSet ha2 hab sq u)).2 (.inr sq) (mem_singleton_self _)
        have h1 : degInto T.toGraph (T.singSet u) (.inr s) = 1 := by
          simpa [hsu] using (classDeg_eq_some_iff.1
            (T.classDeg_singSet_singSet ha2 hab s u)).2 (.inr s) (mem_singleton_self _)
        clear * - h0 h1; omega
    exact not_three_unbalanced hT.isLR (by clear * - hj0_ge5; omega) hj4_lt
      hE0_j4 (hu_j4 u₁ hu1_nq hu1_ns) (hu_j4 u₂ hu2_nq hu2_ns)
      (fun e ↦ hE0_no_sing u₁ (by dsimp [E₀, U₀] at e; rw [e]; exact mem_singleton_self _))
      (fun e ↦ hE0_no_sing u₂ (by dsimp [E₀, U₀] at e; rw [e]; exact mem_singleton_self _))
      (fun e ↦ hu12 (T.singSet_inj e))
      hu_E0_4 (hu_u_4 u₁ (mem_filter.1 hu₁).2) (hu_u_4 u₂ (mem_filter.1 hu₂).2)

include hmax in
/-- In **Lemma 5.15** (`d = ℓ + 4, ℓ = 0, t = 1`), no singleton `s ≠ singQ` is adjacent to `P_1`. -/
theorem StandardEndData.l34_d4_no_sp1_lp0 (hd4 : E.d = T.ell + 4) (hlp0 : E.lp = 0)
    (ht1 : E.t = 1) {s : Fin T.nS} (hsq : E.singQ ≠ some s) (hs1 : T.sp s 1 = true)
    (hstep0 : E.chainStepDeg 0 = 1)
    (hia_sp_k : T.intr T.a = false ∧ T.spCount T.a = 0 ∧ T.k22Count T.a = 0)
    (hsp_singAtQ_ch0 : ∀ u : Fin T.nS, E.singQ ≠ some u → T.sp u 3 = false)
    (hM_mt_zero : ∀ sq : Fin T.nS, E.singQ = some sq →
      T.k22 1 (E.c - 1) = false ∧ T.sp sq 1 = false)
    (hkc1_0 : T.k22Count 1 = 0)
    (hsp_j2 : IsSplitPair T.toGraph (E.q - T.ell - 1 - 2) (T.pSet 1) (E.chainClass 1))
    (hj0_ge4 : 4 ≤ E.q - T.ell - 1)
    (hsame_D1 : ∀ x ∈ T.pSet 1 ∪ E.chainClass 1, ∀ y ∈ T.pSet 1 ∪ E.chainClass 1,
      T.toGraph.degree x = T.toGraph.degree y)
    (hM_deg_ge3 : ∀ x ∈ T.pSet 1, 3 ≤ T.toGraph.degree x) :
    False := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, hj0_ge1, hj0_lt, hchain0, _, hCr_eq, hπ_j0⟩ :=
    E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨hb1, _, hsp_j0, _, hsp_j1, _, _, hspc0, hspc2_raw, hkc2_raw, _⟩ :=
    E.l34_setup hmax (Or.inr hd4)
  have hp3 : E.d - 1 - T.ell = 3 := by omega
  have hpm2 : E.d - 1 - T.ell - 1 = 2 := by omega
  rw [hpm2] at hsp_j0 hsp_j1 hspc2_raw hkc2_raw
  rw [hp3] at hchain0
  have hK : 0 < E.lp + E.t := by omega
  let j₀ := E.q - T.ell - 1
  let U₀ := T.pSet 0 ∪ T.pSet 2
  let M := T.pSet 1
  let E₀ := U₀ ∪ E.chainClass 0
  have hdisj_02 : Disjoint (T.pSet 0) (T.pSet 2) := T.pSet_disjoint (by decide)
  have hdisj_3_c4 : Disjoint (T.pSet 3) (T.c4 0) :=
    disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
  have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by clear * - hj0_lt hj0_ge1; omega
  obtain ⟨_, _, _, _, hπ_j1⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj1_lt (by simpa [show (j₀ - 1) + 1 = j₀ by clear * - hj0_ge1; omega] using hsp_j0)
  rw [Nat.add_sub_cancel, show (j₀ - 1) + 1 = j₀ by clear * - hj0_ge1; omega] at hπ_j1
  have hU0_j1 : U₀ ∈ colorPartition T.toGraph (j₀ - 1) := by rw [hπ_j1]; exact mem_insert_self _ _
  have hch0_j1 : E.chainClass 0 ∈ colorPartition T.toGraph (j₀ - 1) := by
    have h0 : E.chainClass 0 ∈ colorPartition T.toGraph j₀ := by
      rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨0, mem_Iic.2 (Nat.zero_le _), rfl⟩
    rw [hπ_j1]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
      have hc := congrArg Finset.card e
      have hge := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
      rw [T.card_pSet (by omega)] at hc; omega,
      mem_erase.2 ⟨fun e ↦ by
        have hc := congrArg Finset.card e
        have hge := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
        rw [T.card_pSet (by omega)] at hc; omega, h0⟩⟩)
  have hdisj_U0ch0 : Disjoint U₀ (E.chainClass 0) :=
    disjoint_of_mem_colorPartition hU0_j1 hch0_j1 (fun e ↦ by
      have hc := congrArg Finset.card e
      rw [card_union_of_disjoint hdisj_02, T.card_pSet (by omega), T.card_pSet (by omega),
        E.chainClass_card (m := 0) (Nat.zero_le _)] at hc
      split_ifs at hc <;> omega)
  have hj2_lt : (j₀ - 2) + 1 < Fintype.card (LRVertex T) := by clear * - hj0_lt hj0_ge4; omega
  obtain ⟨_, _, _, _, hπ_j2⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj2_lt (by simpa [show (j₀ - 2) + 1 = j₀ - 1 by clear * - hj0_ge4; omega] using hsp_j1)
  rw [Nat.add_sub_cancel, show (j₀ - 2) + 1 = j₀ - 1 by clear * - hj0_ge4; omega] at hπ_j2
  have hE0_j2 : E₀ ∈ colorPartition T.toGraph (j₀ - 2) := by rw [hπ_j2]; exact mem_insert_self _ _
  have hj3_lt : (j₀ - 3) + 1 < Fintype.card (LRVertex T) := by clear * - hj0_lt hj0_ge4; omega
  obtain ⟨_, _, hdisj_M1, hCr_j3, hπ_j3⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj3_lt (by simpa [show (j₀ - 3) + 1 = j₀ - 2 by clear * - hj0_ge4; omega] using hsp_j2)
  rw [Nat.add_sub_cancel, show (j₀ - 3) + 1 = j₀ - 2 by clear * - hj0_ge4; omega] at hπ_j3
  have hCr_j3' : splitClass hT.isLR (j₀ - 3) hj3_lt = M ∪ E.chainClass 1 := by
    convert hCr_j3 using 2; clear * - hj0_ge4; omega
  have hE0_j3 : E₀ ∈ colorPartition T.toGraph (j₀ - 3) := by
    rw [hπ_j3]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
      have hc := congrArg Finset.card e; rw [card_union_of_disjoint hdisj_U0ch0,
        card_union_of_disjoint hdisj_02, T.card_pSet (by omega), T.card_pSet (by omega),
        hchain0, card_union_of_disjoint hdisj_3_c4, LRTemplate.c4_eq_union, T.card_pSet (by omega),
        card_union_of_disjoint (T.pSet_disjoint (by omega)), T.card_pSet (by omega),
        T.card_pSet (by omega), E.chainClass_card hK] at hc
      split_ifs at hc <;> omega,
      mem_erase.2 ⟨fun e ↦ by
        have hc := congrArg Finset.card e; rw [card_union_of_disjoint hdisj_U0ch0,
          card_union_of_disjoint hdisj_02, T.card_pSet (by omega), T.card_pSet (by omega),
          T.card_pSet (by omega)] at hc; omega, hE0_j2⟩⟩)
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
          rw [T.card_singSet, card_union_of_disjoint hdisj_02, T.card_pSet (by omega),
            T.card_pSet (by omega)] at hc; omega, hu1⟩⟩)
    rw [hπ_j3]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
      have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three (m := 1) hK
      rw [T.card_singSet] at hc; omega,
      mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr_l34 T u 1
        (by rw [← e]; exact mem_singleton_self _), hu2⟩⟩)
  obtain ⟨sq, hsq'⟩ := E.hsingQ.2 ht1
  have hch1_M1 : E.chainClass 1 = T.pSet 4 ∪ T.singSet sq := by
    simp [StandardEndData.chainClass_eq_ite, hlp0, show E.c - 1 = 4 by omega, hsq']
  have hsq_M1 : (.inr sq : LRVertex T) ∈ E.chainClass 1 := by
    rw [hch1_M1]; exact mem_union_right _ (mem_singleton_self _)
  have hspec := E.ht1_spec sq hsq'
  have hsp_sqc : T.sp sq E.c = false := by
    simp only [StandardEndData.chainStepDeg_eq_ite] at hstep0
    simp only [hlp0, lt_irrefl, ↓reduceIte, hsq'] at hstep0
    cases b : T.sp sq E.c <;> simp [b] at hstep0 ⊢
  have hsp_sq6 : T.sp sq 6 = true := by
    have h := hspec.2.2.2.2.2.1; rw [show T.nP - 1 = 6 by omega, hsp_sqc] at h; exact h
  have hsp_sq_other : ∀ i < 7, i ≠ 4 → i ≠ 6 → T.sp sq i = false := fun i hi hn4 hn6 ↦ by
    rcases (by clear * - hi hn4 hn6; omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl
    · exact (T.spCount_eq_zero_iff 0).1 hspc0 sq
    · exact (hM_mt_zero sq hsq').2
    · exact (T.spCount_eq_zero_iff 2).1 hspc2_raw sq
    · have h := hspec.2.2.2.2.2.2.1; rw [show E.d - 1 = 3 by omega] at h
      exact h.trans hsp_sqc
    · rw [show (5 : ℕ) = E.c by omega]; exact hsp_sqc
  have hM1_bal_s : ∀ u : Fin T.nS, E.singQ ≠ some u →
      T.sp u 4 = T.singEdge sq u := fun u hnu ↦ by
    have hM1_q : T.pSet 4 ∪ T.singSet sq ∈ colorPartition T.toGraph E.q := by
      rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp [show E.c - 1 = 4 by omega])
    have hu_q1 : T.singSet u ∈ colorPartition T.toGraph (E.q - 1) := by
      rw [E.partition_q_pred]
      exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
        mem_union_left _ <| mem_image.2 ⟨u, mem_filter.2 ⟨mem_univ u, hnu⟩, rfl⟩
    have he := eq_of_isBalancedWrt_of_subsets (isBalancedWrt_of_mem_succ
      (show T.pSet 4 ∪ T.singSet sq ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
        rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hu_q1)
      subset_union_left subset_union_right
      (T.classDeg_pSet_singSet ha2 hab (i := 4) (by omega) u).1
      (T.classDeg_singSet_singSet ha2 hab sq u)
    cases b1 : T.sp u 4 <;> cases b2 : T.singEdge sq u <;> simp [b1, b2] at he ⊢
  have hse_sq_s : T.singEdge sq s = false := by
    cases b : T.singEdge sq s
    · rfl
    · exfalso
      have hs4 : T.sp s 4 = true := (hM1_bal_s s hsq).trans b
      have hpc : 2 ≤ T.singPairCount s := by
        have hsub : ({1, 4} : Finset ℕ) ⊆ (range T.nP).filter (fun i ↦ T.sp s i) := by
          intro i hi; rcases mem_insert.1 hi with rfl | hi'
          · exact mem_filter.2 ⟨mem_range.2 (by omega), hs1⟩
          · rw [mem_singleton.1 hi']; exact mem_filter.2 ⟨mem_range.2 (by omega), hs4⟩
        have := card_le_card hsub; rw [card_pair (by decide)] at this; exact this
      have hss : 1 ≤ T.singSingCount s :=
        card_pos.2 ⟨sq, mem_filter.2 ⟨mem_univ _, (T.singEdge_symm s sq).trans b⟩⟩
      have := T.degree_sing_eq ha2 hab s; have := hmax (.inr s); omega
  have hs_M1_0 : classDeg T.toGraph (E.chainClass 1) (T.singSet s) = some 0 := by
    rw [hch1_M1]
    exact classDeg_union_left
      (by simpa [(hM1_bal_s s hsq).trans hse_sq_s] using
        (T.classDeg_pSet_singSet ha2 hab (i := 4) (by omega) s).1)
      (by simpa [hse_sq_s] using T.classDeg_singSet_singSet ha2 hab sq s)
  have hM_s1 : classDeg T.toGraph M (T.singSet s) = some 1 := by
    simpa [hs1] using (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s).1
  have hdeg_D1_34 : T.toGraph.degree (.inr sq) = 3 ∨ T.toGraph.degree (.inr sq) = 4 := by
    obtain ⟨x1, hx1⟩ := T.pSet_nonempty (m := 1) (by omega)
    have h1 := hsame_D1 x1 (mem_union_left _ hx1) (.inr sq) (mem_union_right _ hsq_M1)
    have h2 := hM_deg_ge3 x1 hx1; have h3 := hmax (.inr sq); clear * - h1 h2 h3; omega
  have hD1_j3 : M ∪ E.chainClass 1 ∈ colorPartition T.toGraph (j₀ - 3) := by
    rw [hπ_j3]; exact mem_insert_self _ _
  have hD1_no_sing : ∀ u : Fin T.nS, E.singQ ≠ some u →
      (.inr u : LRVertex T) ∉ M ∪ E.chainClass 1 := fun u hnu hm ↦ by
    rcases mem_union.1 hm with hM' | h1
    · exact not_mem_pSet_inr_l34 T u 1 hM'
    · rw [hch1_M1] at h1; rcases mem_union.1 h1 with h4 | hsq''
      · exact not_mem_pSet_inr_l34 T u 4 h4
      · exact hnu ((Sum.inr.inj (mem_singleton.1 hsq'')) ▸ hsq')
  rcases hdeg_D1_34 with hd3' | hd4'
  · exact E.l34_d4_no_sp1_lp0_deg3 hmax hd4 hlp0 ht1 hb1 hsq hsq' hs1 hstep0 hia_sp_k
      hsp_singAtQ_ch0 hkc1_0 hspc0 hspc2_raw hj0_ge1 hj0_ge4 hj0_lt hchain0 hCr_eq hπ_j0 hsp_j0
      hdisj_02 hdisj_3_c4 hdisj_U0ch0 hdisj_M1 hj3_lt hπ_j1 hπ_j2 hπ_j3 hCr_j3' hE0_j3
      hE0_no_sing hu_j3 hch1_M1 hsq_M1 hsp_sq6 hM1_bal_s hse_sq_s hs_M1_0 hM_s1 hD1_j3
      hD1_no_sing hsame_D1 hd3'
  · exact E.l34_d4_no_sp1_lp0_deg4 hmax hd4 hlp0 ht1 hb1 hsq hsq' hs1 hstep0 hia_sp_k
      hsp_singAtQ_ch0 (hM_mt_zero sq hsq') hspc0 hspc2_raw hkc2_raw hj0_ge1 hj0_ge4 hj0_lt
      hchain0 hCr_eq hπ_j0 hsp_j0 hdisj_02 hdisj_3_c4 hdisj_U0ch0 hdisj_M1 hj3_lt hCr_j3'
      hE0_j3 hE0_no_sing hu_j3 hch1_M1 hsq_M1 hsp_sqc hsp_sq6 hsp_sq_other hM1_bal_s hse_sq_s
      hs_M1_0 hM_s1 hD1_j3 hD1_no_sing hsame_D1 hd4'

end L34D4Lp0

end Papers.arxiv_2510_20802
