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


public import Papers.arxiv_2510_20802.MaxDegreeFourL34Setup

/-!
# Section 5 Case `d ∈ {ℓ + 3, ℓ + 4}`: Singleton Exclusion & Degree-3 Setup

Step 4 of **Lemma 5.15** (`main.tex:1528-1563`) under standard Lean axioms: excludes any singleton
adjacent to `U₀ = P_0 ∪ P_{p-1}` and establishes uniform degree `3` on `U₀` (`l34_setup`).
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section L34Setup2

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

include hmax in
/-- Shared setup for **Lemma 5.15** (`d ∈ {ℓ + 3, ℓ + 4}`, `main.tex:1528-1563`):
establishes `T.b = T.a + 1`, `IsSplitPair j₀ P_0 P_{p-1}`, `IsSplitPair (j₀ - 1) U₀ (chainClass 0)`,
`intr 0 = false`, `intr (p - 1) = true`, `spCount 0 = spCount (p - 1) = k22Count (p - 1) = 0`, and
uniform degree `3` on `U₀ = P_0 ∪ P_{p-1}`. -/
theorem StandardEndData.l34_setup (hd34 : E.d = T.ell + 3 ∨ E.d = T.ell + 4) :
    let j₀ := E.q - T.ell - 1
    let p := E.d - 1 - T.ell
    let U₀ := T.pSet 0 ∪ T.pSet (p - 1)
    T.b = T.a + 1 ∧
    T.k22 (p - 1) T.b = false ∧
    IsSplitPair T.toGraph j₀ (T.pSet 0) (T.pSet (p - 1)) ∧
    2 ≤ j₀ ∧
    IsSplitPair T.toGraph (j₀ - 1) U₀ (E.chainClass 0) ∧
    T.intr 0 = false ∧ T.intr (p - 1) = true ∧
    T.spCount 0 = 0 ∧ T.spCount (p - 1) = 0 ∧ T.k22Count (p - 1) = 0 ∧
    (∀ x ∈ U₀, T.toGraph.degree x = 3) := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, hj0_ge1, hj0_lt, hchain0, _, hCr_eq, hπ_j0⟩ :=
    E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨hb1, hk_pm_b, hsp_j0, hj0_ge2, hsame_U0, hsp_j1, hi0_f, hipm_t⟩ :=
    E.l34_split_base hmax hd34
  have hi0_im : T.intr 0 = false ∧ T.intr (E.d - 1 - T.ell - 1) = true := ⟨hi0_f, hipm_t⟩
  let j₀ := E.q - T.ell - 1
  let p := E.d - 1 - T.ell
  let U₀ := T.pSet 0 ∪ T.pSet (p - 1)
  have hp_cases : p = 2 ∨ p = 3 := by dsimp [p]; omega
  have hdisj_0m : Disjoint (T.pSet 0) (T.pSet (p - 1)) := T.pSet_disjoint (by omega)
  have hdisj_p_c4 : Disjoint (T.pSet p) (T.c4 0) :=
    disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
  have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, _, hCr_j1, hπ_j1⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj1_lt (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0)
  rw [Nat.add_sub_cancel, show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] at hπ_j1
  have hCr_j1' : splitClass hT.isLR (j₀ - 1) hj1_lt = U₀ := by convert hCr_j1 using 2; omega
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
        have hc := congrArg Finset.card e; have := E.card_chainClass_ge_three hk
        rw [T.card_pSet (by omega)] at hc; omega,
        mem_erase.2 ⟨fun e ↦ by
          have hc := congrArg Finset.card e; have := E.card_chainClass_ge_three hk
          rw [T.card_pSet (by omega)] at hc; omega, hch_j0 k hk⟩⟩)
  have gP0_ch0 : classDeg T.toGraph (T.pSet 0) (E.chainClass 0) = some 2 := by
    rw [hchain0]
    simpa [(hT.k22_zero_at_zero hmax p).1] using classDeg_union_right hdisj_p_c4
      (T.classDeg_pSet_k22 ha2 hab (i := 0) (j := p)
        (by omega) (by omega) (by omega) (by omega) (by omega))
      (T.classDeg_P0_c4_zero ha2 hab hb).1
  have gPm_ch0 : classDeg T.toGraph (T.pSet (p - 1)) (E.chainClass 0) = some 1 := by
    rw [hchain0, show E.d - 1 - T.ell = p from rfl]
    have gc0 : classDeg T.toGraph (T.pSet (p - 1)) (T.c4 0) = some 0 := by
      simp only [LRTemplate.c4_eq_union]
      have ga : classDeg T.toGraph (T.pSet (p - 1)) (T.pSet T.a) = some 0 := by
        simpa [(hT.k22_zero_at_a hmax (p - 1)).2] using
          T.classDeg_pSet_k22 ha2 hab (i := p - 1) (j := T.a)
            (by omega) (by omega) (by omega) (by omega) (by omega)
      have gb : classDeg T.toGraph (T.pSet (p - 1)) (T.pSet T.b) = some 0 := by
        have h := T.classDeg_pSet_k22 ha2 hab (i := p - 1) (j := T.b)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        have hkf : T.k22 (p - 1) T.b = false := hk_pm_b
        simpa [hkf] using h
      exact classDeg_union_right (T.pSet_disjoint (by omega)) ga gb
    simpa using classDeg_union_right hdisj_p_c4
      (T.classDeg_pSet_consec ha2 hab (i := p - 1) (j := p) (by omega) (by omega)
        (Or.inl (by omega))) gc0
  -- Step 4: Prove `T.spCount 0 = 0` and `T.spCount (p - 1) = 0`.
  have hsp_sq_0m : ∀ sq : Fin T.nS, E.singQ = some sq →
      T.sp sq 0 = false ∧ T.sp sq (p - 1) = false := fun sq hsq ↦ by
    have hP_q1 : ∀ m < p, T.pSet m ∈ colorPartition T.toGraph (E.q - 1) := fun m hm ↦ by
      rw [E.partition_q_pred]
      exact mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨m, mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩, rfl⟩
    have hzero : ∀ m < p, T.sp sq m = false := fun m hm ↦ by
      have g := (E.mt_non_singleton_zero hmax hsq (hP_q1 m hm)
        (by rw [T.card_pSet (by omega)])
        (fun e ↦ by
          have := congrArg Finset.card e
          rw [T.card_pSet (by omega), card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
            T.card_pSet (by omega), T.card_singSet] at this; omega)
        (fun e ↦ by
          have hc := congrArg Finset.card e; rw [T.card_pSet (by omega)] at hc
          have h6 : (T.c6 E.d E.c 0).card = 6 := by
            simpa [StandardEndData.chainClass_eq_ite] using E.chainClass_card (m := E.lp) (by omega)
          omega)).1
      have h0 := (classDeg_eq_some_iff.1 g).2 (.inr sq) (mem_union_right _ (mem_singleton_self _))
      have hs := (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := m)
        (by omega) sq).2).2 (.inr sq) (mem_singleton_self _)
      cases b : T.sp sq m
      · rfl
      · exfalso; simp only [b, Bool.toNat_true] at hs; omega
    exact ⟨hzero 0 (by omega), hzero (p - 1) (by omega)⟩
  have hsp_0m : ∀ s : Fin T.nS, T.sp s 0 = false ∧ T.sp s (p - 1) = false := fun s ↦ by
    by_cases hsq : E.singQ = some s
    · exact hsp_sq_0m s hsq
    · have hs_j1 : T.singSet s ∈ colorPartition T.toGraph (j₀ - 1) := by
        have hs_j0 : T.singSet s ∈ colorPartition T.toGraph j₀ := by
          rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
            mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hsq⟩, rfl⟩
        rw [hπ_j1]
        exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr_l34 T s _
          (by rw [← e]; exact mem_singleton_self _), mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr_l34 T s _
            (by rw [← e]; exact mem_singleton_self _), hs_j0⟩⟩)
      have hbal_U0_s : IsBalancedWrt T.toGraph U₀ (T.singSet s) := by
        by_contra hnb
        have hu := (isBalancedWrt_or_isUnbalancedWrt
          ⟨(T.pSet_nonempty (m := 0) (by omega)).choose,
           mem_union_left _ (T.pSet_nonempty (m := 0) (by omega)).choose_spec⟩ _).resolve_left hnb
        have hmem := (((lem_work_backwards hT.isLR hT.hcard_gt1 hj1_lt).2
          (by dsimp [j₀]; omega) hsp_j1).1 _ hs_j1).1 (by rwa [hCr_j1'])
        rcases hmem with e | e
        · have hc := congrArg Finset.card e
          rw [T.card_singSet, card_union_of_disjoint hdisj_0m, T.card_pSet (by omega),
            T.card_pSet (by omega)] at hc; omega
        · have hc := congrArg Finset.card e
          have := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
          rw [T.card_singSet] at hc; omega
      have he := eq_of_isBalancedWrt_of_subsets hbal_U0_s subset_union_left subset_union_right
        (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s).1
        (T.classDeg_pSet_singSet ha2 hab (i := p - 1) (by omega) s).1
      cases b0 : T.sp s 0
      · exact ⟨rfl, by cases b1 : T.sp s (p - 1) <;> simp [b0, b1] at he ⊢⟩
      · exfalso
        have bm : T.sp s (p - 1) = true := by
          cases b1 : T.sp s (p - 1) <;> simp [b0, b1] at he ⊢
        obtain ⟨hdeg_s4, hsp_so, hse_s0⟩ :=
          hT.sing_full_of_two_pairs hmax (by omega : 0 ≠ p - 1) b0 bm
        -- Now `U₀` has degree `4` (`P_0` has `P_1, P_a, P_b, s`), so `W = U₀ ∪ ch0` also has `deg =
        -- 4`!
        let W := U₀ ∪ E.chainClass 0
        have hW_no_sing : ∀ u : Fin T.nS, (.inr u : LRVertex T) ∉ W := fun u hm ↦ by
          rcases mem_union.1 hm with hU | hc
          · rcases mem_union.1 hU with h0 | hm' <;> exact not_mem_pSet_inr_l34 T u _ ‹_›
          · rw [hchain0] at hc; simp only [LRTemplate.c4_eq_union, mem_union] at hc
            rcases hc with h | h | h <;> exact not_mem_pSet_inr_l34 T u _ ‹_›
        have hW_ne_univ : W ≠ univ := fun e ↦ hW_no_sing s (e ▸ mem_univ (.inr s : LRVertex T))
        obtain ⟨hj0_ge3, _, hsame_W⟩ : 3 ≤ j₀ ∧ W ≠ univ ∧
            ∀ x ∈ W, ∀ y ∈ W, T.toGraph.degree x = T.toGraph.degree y := by
          rcases isSplitPair_dichotomy hT.isLR (by omega) (by omega) hsp_j1 with
            ⟨_, hu, _⟩ | ⟨h2, hne, hsame⟩
          · exact absurd hu hW_ne_univ
          · exact ⟨by dsimp [j₀]; omega, hne, hsame⟩
        have hdeg_P0_4 : ∀ x ∈ T.pSet 0, T.toGraph.degree x = 4 := fun x hx ↦ by
          have h4 : degInto T.toGraph ((T.pSet 1 ∪ T.c4 0) ∪ T.singSet s) x = 4 := by
            have hd1 : Disjoint (T.pSet 1 ∪ T.c4 0) (T.singSet s) :=
              disjoint_union_left.2 ⟨T.pSet_disjoint_singSet _ _,
                disjoint_union_left.2 ⟨T.pSet_disjoint_singSet _ _, T.pSet_disjoint_singSet _ _⟩⟩
            have hd2 : Disjoint (T.pSet 1) (T.c4 0) :=
              disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
            rw [degInto_union hd1, degInto_union hd2,
              (classDeg_eq_some_iff.1
                (T.classDeg_pSet_consec ha2 hab (i := 0) (j := 1)
                  (by omega) (by omega) (Or.inl rfl))).2 x hx,
              (classDeg_eq_some_iff.1 (T.classDeg_P0_c4_zero ha2 hab hb).1).2 x hx,
              (classDeg_eq_some_iff.1
                (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s).1).2 x hx, b0]; rfl
          have := degInto_le_degree (G := T.toGraph) ((T.pSet 1 ∪ T.c4 0) ∪ T.singSet s) x
          have := hmax x; omega
        have hdeg_W4 : ∀ x ∈ W, T.toGraph.degree x = 4 := fun x hx ↦ by
          obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
          exact (hsame_W x hx x0 (mem_union_left _ (mem_union_left _ hx0))).trans (hdeg_P0_4 x0 hx0)
        have hj2_lt : (j₀ - 2) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
        obtain ⟨_, _, hdisj_U0ch0, hCr_j2, hπ_j2⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
          hj2_lt (by simpa [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] using hsp_j1)
        rw [Nat.add_sub_cancel, show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] at hπ_j2
        have hCr_j2' : splitClass hT.isLR (j₀ - 2) hj2_lt = W := by convert hCr_j2 using 2; omega
        have hW_j2 : W ∈ colorPartition T.toGraph (j₀ - 2) := by
          rw [hπ_j2]; exact mem_insert_self _ _
        have hcard_W : W.card = 10 := by
          have hc0 : (E.chainClass 0).card = 6 := by
            simpa using E.chainClass_card (m := 0) (Nat.zero_le _)
          rw [card_union_of_disjoint hdisj_U0ch0, card_union_of_disjoint hdisj_0m,
            T.card_pSet (by omega), T.card_pSet (by omega), hc0]
        have hs_j2 : T.singSet s ∈ colorPartition T.toGraph (j₀ - 2) := by
          rw [hπ_j2]
          exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
            have hc := congrArg Finset.card e
            have := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
            rw [T.card_singSet] at hc; omega,
            mem_erase.2 ⟨fun e ↦ by
              have hc := congrArg Finset.card e
              rw [T.card_singSet, card_union_of_disjoint hdisj_0m, T.card_pSet (by omega),
                T.card_pSet (by omega)] at hc; omega, hs_j1⟩⟩)
        have gU0_s : classDeg T.toGraph U₀ (T.singSet s) = some 1 :=
          classDeg_union_left
            (by simpa [b0] using (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s).1)
            (by simpa [bm] using (T.classDeg_pSet_singSet ha2 hab (i := p - 1) (by omega) s).1)
        have gch0_s : classDeg T.toGraph (E.chainClass 0) (T.singSet s) = some 0 := by
          rw [hchain0, show E.d - 1 - T.ell = p from rfl]; simp only [LRTemplate.c4_eq_union]
          exact classDeg_union_left
            (by simpa [hsp_so p (by omega) (by omega)] using
              (T.classDeg_pSet_singSet ha2 hab (i := p) (by omega) s).1)
            (classDeg_union_left
              (by simpa [hsp_so T.a (by omega) (by omega)] using
                (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s).1)
              (by simpa [hsp_so T.b (by omega) (by omega)] using
                (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s).1))
        have hu_s : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ -
          2) hj2_lt) (T.singSet s) := by
          rw [hCr_j2']
          exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gU0_s gch0_s
            (by decide)
        have gU0_W : classDeg T.toGraph U₀ W = some (if p = 2 then 3 else 2) := by
          have g0 : classDeg T.toGraph (T.pSet 0) W = some (if p = 2 then 3 else 2) := by
            have g0U : classDeg T.toGraph (T.pSet 0) U₀ = some (if p = 2 then 1 else 0) := by
              have g00 : classDeg T.toGraph (T.pSet 0) (T.pSet 0) = some 0 := by
                simpa [hi0_im.1] using T.classDeg_pSet_self ha2 hab (i := 0) (by omega)
              have g0m : classDeg T.toGraph (T.pSet 0) (T.pSet (p - 1)) =
                  some (if p = 2 then 1 else 0) := by
                rcases hp_cases with hp2 | hp3
                · simpa [hp2] using T.classDeg_pSet_consec ha2 hab (i := 0) (j := 1)
                    (by omega) (by omega) (Or.inl rfl)
                · simpa [hp3, (hT.k22_zero_at_zero hmax 2).1] using
                    T.classDeg_pSet_k22 ha2 hab (i := 0) (j := 2)
                      (by omega) (by omega) (by omega) (by omega) (by omega)
              simpa using classDeg_union_right hdisj_0m g00 g0m
            have g := classDeg_union_right hdisj_U0ch0 g0U gP0_ch0
            split_ifs at g ⊢ <;> exact g
          have gm : classDeg T.toGraph (T.pSet (p - 1)) W = some (if p = 2 then 3 else 2) := by
            have gmU : classDeg T.toGraph (T.pSet (p - 1)) U₀ = some (if p = 2 then 2 else 1) := by
              have gmm : classDeg T.toGraph (T.pSet (p - 1)) (T.pSet (p - 1)) = some 1 := by
                have hipm : T.intr (p - 1) = true := hi0_im.2
                simpa [hipm] using T.classDeg_pSet_self ha2 hab (i := p - 1) (by omega)
              have gm0 : classDeg T.toGraph (T.pSet (p - 1)) (T.pSet 0) =
                  some (if p = 2 then 1 else 0) := by
                rcases hp_cases with hp2 | hp3
                · simpa [hp2] using T.classDeg_pSet_consec ha2 hab (i := 1) (j := 0)
                    (by omega) (by omega) (Or.inr rfl)
                · simpa [hp3, (hT.k22_zero_at_zero hmax 2).2] using
                    T.classDeg_pSet_k22 ha2 hab (i := 2) (j := 0)
                      (by omega) (by omega) (by omega) (by omega) (by omega)
              have g := classDeg_union_right hdisj_0m gm0 gmm
              split_ifs at g ⊢ <;> exact g
            have g := classDeg_union_right hdisj_U0ch0 gmU gPm_ch0
            split_ifs at g ⊢ <;> exact g
          exact classDeg_union_left g0 gm
        -- Any `u ≠ s` (`E.singQ ≠ some u`) has `sp u = false` on `E.chainClass 0`:
        -- (not needed if we look directly at `p = 3` vs `p = 2`!)
        rcases hp_cases with hp2 | hp3
        · -- `p = 2`: `U₀ = P_0 ∪ P_1` is closed inside `W ∪ {s}`!
          have hdisj_Ws0 : Disjoint W (T.singSet s) := disjoint_singleton_right.2 (hW_no_sing s)
          have hU0_cl_Ws : ∀ x ∈ U₀, degInto T.toGraph (W ∪ T.singSet s) x = 4 := fun x hx ↦ by
            rw [degInto_union hdisj_Ws0,
              (classDeg_eq_some_iff.1 gU0_W).2 x hx, (classDeg_eq_some_iff.1 gU0_s).2 x hx,
              show (if p = 2 then 3 else 2) = 3 by simp [hp2]]
          have hs_cl_Ws : degInto T.toGraph (W ∪ T.singSet s) (.inr s) = 4 := by
            have h4 : degInto T.toGraph U₀ (.inr s) = 4 := by
              rw [degInto_union hdisj_0m,
                (classDeg_eq_some_iff.1
                  (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s).2).2
                  (.inr s) (mem_singleton_self _),
                (classDeg_eq_some_iff.1
                  (T.classDeg_pSet_singSet ha2 hab (i := p - 1) (by omega) s).2).2
                  (.inr s) (mem_singleton_self _), b0, bm]; rfl
            exact le_antisymm ((degInto_le_degree (G := T.toGraph) _ _).trans hdeg_s4.le)
              (h4.ge.trans (degInto_mono (G := T.toGraph)
                (subset_union_left.trans subset_union_left) _))
          by_cases hK : E.lp + E.t = 0
          · -- `lp = 0, t = 0, p = 2`: `nP = 5, a = 3, b = 4`, so `W ∪ {s}` is `4`-regular closed!
            have ha_eq3 : T.a = 3 := by dsimp [p] at hp2; omega
            have hb_eq4 : T.b = 4 := by omega
            have hnP5 : T.nP = 5 := by omega
            have hch0_cl : ∀ x ∈ E.chainClass 0, degInto T.toGraph (W ∪ T.singSet s) x = 4 :=
              fun x hx ↦ by
                refine (degInto_eq_degree_of_adj_mem fun w hadj ↦ ?_).trans
                  (hdeg_W4 x (mem_union_right _ hx))
                rcases w with ⟨j, β⟩ | u
                · have hj : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4 := by
                    have := j.2; omega
                  have hmj : (.inl (j, β) : LRVertex T) ∈ T.pSet j.1 := by
                    cases β <;> simp [LRTemplate.pSet_eq_dite, j.2, LRTemplate.pairSet_eq_pair]
                  rcases hj with h0 | h1 | h2 | h3 | h4
                  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (h0 ▸ hmj)))
                  · exact mem_union_left _ (mem_union_left _
                      (mem_union_right _ (by rw [show p - 1 = 1 by omega]; exact h1 ▸ hmj)))
                  · exact mem_union_left _ (mem_union_right _
                      (hchain0 ▸ mem_union_left _
                        (by rw [show E.d - 1 - T.ell = 2 by dsimp [p] at hp2; omega]
                            exact h2 ▸ hmj)))
                  · exact mem_union_left _ (mem_union_right _
                      (hchain0 ▸ mem_union_right _ (mem_union_left _ (ha_eq3.symm ▸ h3 ▸ hmj))))
                  · exact mem_union_left _ (mem_union_right _
                      (hchain0 ▸ mem_union_right _ (mem_union_right _ (hb_eq4.symm ▸ h4 ▸ hmj))))
                · by_cases hus : u = s
                  · exact mem_union_right _ (hus ▸ mem_singleton_self _)
                  · exfalso
                    have hu_j0 : T.singSet u ∈ colorPartition T.toGraph j₀ := by
                      rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <|
                        mem_union_left _ <| mem_image.2 ⟨u, mem_filter.2 ⟨mem_univ u, fun e ↦ by
                          have := (E.ht1_spec u e).1; omega⟩, rfl⟩
                    have hbal_u : IsBalancedWrt T.toGraph (E.chainClass 0) (T.singSet u) := by
                      by_contra hnb
                      have hu' := (isBalancedWrt_or_isUnbalancedWrt
                        (E.chainClass_nonempty (Nat.zero_le _)) _).resolve_left hnb
                      have hm := (((lem_work_backwards hT.isLR hT.hcard_gt1 hj0_lt).2
                        hj0_ge1 hsp_j0).1 _ hu_j0).1 (by rwa [hCr_eq hj0_lt])
                      rcases hm with e | e <;>
                        exact not_mem_pSet_inr_l34 T u _ (by rw [← e]; exact mem_singleton_self _)
                    have e23 := eq_of_isBalancedWrt_of_subsets hbal_u
                      (hchain0 ▸ subset_union_left)
                      (hchain0 ▸ (subset_union_left.trans subset_union_right))
                      (T.classDeg_pSet_singSet ha2 hab (i := p) (by omega) u).1
                      (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) u).1
                    have e34 := eq_of_isBalancedWrt_of_subsets hbal_u
                      (hchain0 ▸ (subset_union_left.trans subset_union_right))
                      (hchain0 ▸ (subset_union_right.trans subset_union_right))
                      (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) u).1
                      (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) u).1
                    have hu_ch0_f : T.sp u p = false ∧ T.sp u T.a = false ∧ T.sp u T.b = false := by
                      cases bp : T.sp u p <;> cases ba : T.sp u T.a <;> cases bb : T.sp u T.b
                      · exact ⟨rfl, rfl, rfl⟩
                      · simp only [bp, ba, bb, Bool.toNat_false, Bool.toNat_true] at e23 e34; omega
                      · simp only [bp, ba, bb, Bool.toNat_false, Bool.toNat_true] at e23 e34; omega
                      · simp only [bp, ba, bb, Bool.toNat_false, Bool.toNat_true] at e23 e34; omega
                      · simp only [bp, ba, bb, Bool.toNat_false, Bool.toNat_true] at e23 e34; omega
                      · simp only [bp, ba, bb, Bool.toNat_false, Bool.toNat_true] at e23 e34; omega
                      · simp only [bp, ba, bb, Bool.toNat_false, Bool.toNat_true] at e23 e34; omega
                      · exfalso
                        have hsub : ({p, T.a, T.b} : Finset ℕ) ⊆
                            (range T.nP).filter (fun i ↦ T.sp u i) := by
                          intro i hi; simp only [mem_insert, mem_singleton] at hi
                          rcases hi with rfl | rfl | rfl <;>
                            exact mem_filter.2 ⟨mem_range.2 (by omega), by assumption⟩
                        have hle := card_le_card hsub
                        rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
                          card_pair (by omega)] at hle
                        have hd_u := T.degree_sing_eq ha2 hab u; have := hmax (.inr u)
                        simp only [LRTemplate.singPairCount_eq_card] at hd_u; omega
                    rw [hchain0] at hx; simp only [LRTemplate.c4_eq_union, mem_union] at hx
                    rcases hx with h2 | h3 | h4
                    · obtain ⟨β, rfl⟩ := (T.mem_pSet_iff (by omega)).1 h2
                      rw [T.toGraph_adj_iff ha2 hab] at hadj
                      have : T.sp u p = true := by
                        simpa [LRTemplate.adjBool_eq_match, LRTemplate.sp_eq_dite,
                          show p < T.nP by omega] using hadj
                      rw [hu_ch0_f.1] at this; cases this
                    · obtain ⟨β, rfl⟩ := (T.mem_pSet_iff (by omega)).1 h3
                      rw [T.toGraph_adj_iff ha2 hab] at hadj
                      have : T.sp u T.a = true := by
                        simpa [LRTemplate.adjBool_eq_match, LRTemplate.sp_eq_dite,
                          show T.a < T.nP by omega] using
                          hadj
                      rw [hu_ch0_f.2.1] at this; cases this
                    · obtain ⟨β, rfl⟩ := (T.mem_pSet_iff (by omega)).1 h4
                      rw [T.toGraph_adj_iff ha2 hab] at hadj
                      have : T.sp u T.b = true := by
                        simpa [LRTemplate.adjBool_eq_match, LRTemplate.sp_eq_dite,
                          show T.b < T.nP by omega] using
                          hadj
                      rw [hu_ch0_f.2.2] at this; cases this
            exact not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
              ⟨.inr s, mem_union_right _ (mem_singleton_self _)⟩ (S := W ∪ T.singSet s) (d := 4)
              fun v hv ↦ by
                rcases mem_union.1 hv with hW' | hs'
                · rcases mem_union.1 hW' with hU' | hc'
                  · exact ⟨hU0_cl_Ws v hU', hdeg_W4 v (mem_union_left _ hU')⟩
                  · exact ⟨hch0_cl v hc', hdeg_W4 v (mem_union_right _ hc')⟩
                · rw [mem_singleton.1 hs']; exact ⟨hs_cl_Ws, hdeg_s4⟩
          · -- `0 < E.lp + E.t, p = 2`: `E.chainClass 1` is also unbalanced wrt `W`!
            have hK_pos : 0 < E.lp + E.t := by omega
            have hch1_j2 : E.chainClass 1 ∈ colorPartition T.toGraph (j₀ - 2) := by
              rw [hπ_j2]
              exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
                have := E.chainClass_inj hK_pos (Nat.zero_le _) e; omega,
                mem_erase.2 ⟨fun e ↦ by
                  have := congrArg Finset.card e
                  rw [card_union_of_disjoint hdisj_0m, T.card_pSet (by omega),
                    T.card_pSet (by omega), E.chainClass_card hK_pos] at this
                  split_ifs at this <;> omega, hch_j1 1 hK_pos⟩⟩)
            have gU0_ch1 : classDeg T.toGraph U₀ (E.chainClass 1) = some 0 :=
              classDeg_eq_some_iff.2 ⟨(T.pSet_nonempty (by omega)).mono subset_union_left,
                fun x hx ↦ (adj_mem_and_degInto_zero_of_degInto_eq_degree
                  ((hU0_cl_Ws x hx).trans (hdeg_W4 x (mem_union_left _ hx)).symm)).2 _
                  (disjoint_union_left.2
                    ⟨disjoint_of_mem_colorPartition hW_j2 hch1_j2 (fun e ↦ by
                      have hc := congrArg Finset.card e
                      rw [hcard_W, E.chainClass_card hK_pos] at hc; split_ifs at hc <;> omega),
                     disjoint_of_mem_colorPartition hs_j2 hch1_j2 (fun e ↦ by
                      have hc := congrArg Finset.card e
                      have := E.card_chainClass_ge_three (m := 1) hK_pos
                      rw [T.card_singSet] at hc; omega)⟩)⟩
            have gch0_ch1 := (E.chainClass_consec hmax (m := 0) hK_pos).1
            have hu_ch1 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt)
                (E.chainClass 1) := by
              rw [hCr_j2']
              exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gU0_ch1
                gch0_ch1 (by have := E.chainStepDeg_pos 0; omega)
            have hch1_ne_s : E.chainClass 1 ≠ T.singSet s := fun e ↦ by
              have hc := congrArg Finset.card e
              have := E.card_chainClass_ge_three (m := 1) hK_pos
              rw [T.card_singSet] at hc; omega
            obtain ⟨hsp_j2, _, _⟩ := isSplitPair_of_two_unbalanced hT.isLR (by dsimp [j₀]; omega)
              hj2_lt hch1_j2 hs_j2 hch1_ne_s hu_ch1 hu_s
            have hstep0 : E.chainStepDeg 0 = 1 := by
              have heq := (equal_opposite_deg_diff hT.isLR (by dsimp [j₀]; omega) hj2_lt hsp_j2
                (by simpa [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] using hsp_j1)
                gU0_ch1 gU0_s gch0_ch1 gch0_s).1
              omega
            -- `W` must be balanced wrt `W`, so `classDeg ch0 W = 3`, hence `W` is closed inside
            -- `W ∪ (ch1 ∪ {s})`, and `ch1` has `deg = 4`!
            have hch0_W : classDeg T.toGraph (E.chainClass 0) W = some 3 := by
              have hbal : IsBalancedWrt T.toGraph W W := by
                by_contra hnb
                have huW := (isBalancedWrt_or_isUnbalancedWrt
                  ((T.pSet_nonempty (by omega)).mono (subset_union_left.trans subset_union_left))
                  W).resolve_left hnb
                exact not_three_unbalanced hT.isLR (by dsimp [j₀]; omega) hj2_lt hW_j2 hch1_j2 hs_j2
                  (fun e ↦ by
                    have hc := congrArg Finset.card e
                    rw [hcard_W, E.chainClass_card hK_pos] at hc; split_ifs at hc <;> omega)
                  (fun e ↦ hW_no_sing s (by rw [e]; exact mem_singleton_self _))
                  hch1_ne_s (by rw [hCr_j2']; exact huW) hu_ch1 hu_s
              obtain ⟨_, dW, fdW⟩ := isBalancedWrt_iff.1 hbal
              obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
              have hd3 : dW = 3 := (fdW x0 (mem_union_left _ (mem_union_left _ hx0))).symm.trans
                (by simpa [hp2] using (classDeg_eq_some_iff.1 gU0_W).2 x0 (mem_union_left _ hx0))
              exact classDeg_eq_some_iff.2 ⟨E.chainClass_nonempty (Nat.zero_le _),
                fun x hx ↦ (fdW x (mem_union_right _ hx)).trans hd3⟩
            have hX1_ne_univ : E.chainClass 1 ∪ T.singSet s ≠ univ := fun e ↦ by
              obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
              rcases mem_union.1 (e ▸ mem_univ x0) with h1 | hs'
              · exact Finset.disjoint_left.1
                  (disjoint_of_mem_colorPartition hW_j2 hch1_j2 (fun eq ↦ by
                    have hc := congrArg Finset.card eq
                    rw [hcard_W, E.chainClass_card hK_pos] at hc; split_ifs at hc <;> omega))
                  (mem_union_left _ (mem_union_left _ hx0)) h1
              · exact not_mem_pSet_inr_l34 T s 0 (mem_singleton.1 hs' ▸ hx0)
            obtain ⟨hj0_ge4, _, hsame_X1⟩ : 4 ≤ j₀ ∧ E.chainClass 1 ∪ T.singSet s ≠ univ ∧
                ∀ x ∈ E.chainClass 1 ∪ T.singSet s, ∀ y ∈ E.chainClass 1 ∪ T.singSet s,
                  T.toGraph.degree x = T.toGraph.degree y := by
              rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega) (by dsimp [j₀]; omega)
                  hsp_j2 with ⟨_, hu, _⟩ | ⟨h2, hne, hsame⟩
              · exact absurd hu hX1_ne_univ
              · exact ⟨by omega, hne, hsame⟩
            have hdeg_ch1_4 : ∀ y ∈ E.chainClass 1, T.toGraph.degree y = 4 := fun y hy ↦
              (hsame_X1 y (mem_union_left _ hy) (.inr s)
                (mem_union_right _ (mem_singleton_self _))).trans hdeg_s4
            by_cases hlp0 : E.lp = 0
            · -- `E.lp = 0, E.t = 1`: `W ∪ M_1 ∪ {s}` is `4`-regular closed!
              obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
              have hch1_M1 : E.chainClass 1 = T.pSet (E.c - 1) ∪ T.singSet sq := by
                simp [StandardEndData.chainClass_eq_ite, hlp0, hsq]
              have hdisj_Ws : Disjoint W (T.singSet s) :=
                disjoint_singleton_right.2 (hW_no_sing s)
              have hdisj_W1 : Disjoint W (E.chainClass 1) :=
                disjoint_of_mem_colorPartition hW_j2 hch1_j2 (fun e ↦ by
                  have hc := congrArg Finset.card e
                  rw [hcard_W, E.chainClass_card hK_pos] at hc; split_ifs at hc <;> omega)
              have hW_cl_all : ∀ x ∈ W,
                  degInto T.toGraph (W ∪ (E.chainClass 1 ∪ T.singSet s)) x = 4 := fun x hx ↦ by
                have hdisj_1s : Disjoint (E.chainClass 1) (T.singSet s) :=
                  disjoint_of_mem_colorPartition hch1_j2 hs_j2 hch1_ne_s
                rw [degInto_union (disjoint_union_right.2 ⟨hdisj_W1, hdisj_Ws⟩),
                  degInto_union hdisj_1s]
                rcases mem_union.1 hx with hU' | hc'
                · rw [(classDeg_eq_some_iff.1 gU0_W).2 x hU',
                    show (if p = 2 then 3 else 2) = 3 by simp [hp2],
                    (classDeg_eq_some_iff.1 gU0_ch1).2 x hU',
                    (classDeg_eq_some_iff.1 gU0_s).2 x hU']
                · rw [(classDeg_eq_some_iff.1 hch0_W).2 x hc',
                    (classDeg_eq_some_iff.1 gch0_ch1).2 x hc', hstep0,
                    (classDeg_eq_some_iff.1 gch0_s).2 x hc']
              have hM1_cl : ∀ y ∈ E.chainClass 1,
                  degInto T.toGraph (W ∪ (E.chainClass 1 ∪ T.singSet s)) y = 4 := fun y hy ↦ by
                have hsp_sqc : T.sp sq E.c = false := by
                  simp only [StandardEndData.chainStepDeg_eq_ite] at hstep0
                  simp only [hlp0, lt_irrefl, ↓reduceIte, hsq] at hstep0
                  cases b : T.sp sq E.c <;> simp [b] at hstep0 ⊢
                have hspec := E.ht1_spec sq hsq
                have hdeg_sq4 := hdeg_ch1_4 (.inr sq)
                  (hch1_M1 ▸ mem_union_right _ (mem_singleton_self _))
                -- Since `P_{c-1} = P_3`, `ch0 = P_2 ∪ P_4 ∪ P_5` (`nP = 6, a = 4, b = 5`)!
                have hsp_sq5 : T.sp sq (T.nP - 1) = true := by
                  rw [hspec.2.2.2.2.2.1, hsp_sqc]; rfl
                have hsp_sq_other : ∀ i < T.nP, i ≠ E.c - 1 → i ≠ T.nP - 1 → T.sp sq i = false :=
                  fun i hi hnc1 hnn ↦ by
                    by_cases h0 : i = 0
                    · exact h0 ▸ (hsp_sq_0m sq hsq).1
                    · by_cases h1 : i = 1
                      · exact h1 ▸ (show p - 1 = 1 by omega) ▸ (hsp_sq_0m sq hsq).2
                      · by_cases h2 : i = 2
                        · have h := hspec.2.2.2.2.2.2.1
                          rw [show E.d - 1 = 2 by omega] at h; exact h2 ▸ h.trans hsp_sqc
                        · have : i = E.c := by omega
                          exact this ▸ hsp_sqc
                -- `sq` has `degInto ch0 = 2`, so `sq` needs `2` more edges: either `P_{c-1}`
                -- (`sp sq (c-1) = true`) or two other singletons (giving 3 unbalanced at `j₀-3`!).
                have hM1_sub : E.chainClass 1 ⊆ W ∪ (E.chainClass 1 ∪ T.singSet s) :=
                  subset_union_left.trans subset_union_right
                have hch0_sub : E.chainClass 0 ⊆ W ∪ (E.chainClass 1 ∪ T.singSet s) :=
                  subset_union_right.trans subset_union_left
                by_cases hsp_sqc1 : T.sp sq (E.c - 1) = true
                · have hdisj_01 : Disjoint (E.chainClass 0) (E.chainClass 1) :=
                    hdisj_W1.mono_left subset_union_right
                  have hsq_in : degInto T.toGraph (E.chainClass 0 ∪ E.chainClass 1) (.inr sq) =
                    4 := by
                    rw [degInto_union hdisj_01]
                    have g1 := (classDeg_eq_some_iff.1
                      (E.chainClass_consec hmax (m := 0) hK_pos).2).2 (.inr sq)
                      (hch1_M1 ▸ mem_union_right _ (mem_singleton_self _))
                    rw [show (if 0 < E.lp then 1 else 2 * E.chainStepDeg 0) =
                        2 * E.chainStepDeg 0 by simp [hlp0], hstep0] at g1
                    rw [g1, hch1_M1, degInto_union (T.pSet_disjoint_singSet _ _),
                      (classDeg_eq_some_iff.1
                        (T.classDeg_pSet_singSet ha2 hab (i := E.c - 1) (by omega) sq).2).2
                        (.inr sq) (mem_singleton_self _), hsp_sqc1,
                      LRTemplate.singSet_eq_singleton, degInto_singleton]; simp
                  -- Also every `x ∈ P_{c-1}` has `degInto (ch0 ∪ M_1) x = 4` (`P_2, P_4, sq,
                  -- intr`!):
                  have hintr_c1 : T.intr (E.c - 1) = true := by
                    obtain ⟨xc, hxc⟩ := T.pSet_nonempty (m := E.c - 1) (by omega)
                    have hdc := (hdeg_ch1_4 xc (hch1_M1 ▸ mem_union_left _ hxc)).symm.trans
                      (T.degree_of_mem_pSet ha2 hab hb (by omega) hxc)
                    have hkc1 : T.k22Count (E.c - 1) = 0 := by
                      rw [T.k22Count_eq_zero_iff]; intro j
                      by_cases hj : j < T.nP
                      · by_cases h0 : j = 0
                        · exact h0 ▸ (hT.k22_zero_at_zero hmax _).2
                        · by_cases h1 : j = 1
                          · obtain ⟨x1, hx1⟩ := T.pSet_nonempty (m := 1) (by omega)
                            have h1c : degInto T.toGraph (E.chainClass 1) x1 = 0 :=
                              (classDeg_eq_some_iff.1 gU0_ch1).2 x1
                                (mem_union_right _ (by rw [show p - 1 = 1 by omega]; exact hx1))
                            have h1p : degInto T.toGraph (T.pSet (E.c - 1)) x1 = 0 := by
                              have := degInto_mono (G := T.toGraph)
                                (hch1_M1 ▸ subset_union_left) x1
                              omega
                            have gk := (classDeg_eq_some_iff.1 (T.classDeg_pSet_k22 ha2 hab
                              (i := 1) (j := E.c - 1) (by omega) (by omega)
                              (by omega) (by omega) (by omega))).2 x1 hx1
                            rw [h1, T.k22_symm]
                            cases b : T.k22 1 (E.c - 1)
                            · rfl
                            · exfalso; simp only [b, Bool.toNat_true] at gk; omega
                          · by_cases h5 : j = T.nP - 1
                            · rw [h5, hspec.2.2.2.2.1, hsp_sqc]
                            · exact T.k22_clean _ _ (Or.inl ⟨by omega, by omega⟩)
                      · simp [LRTemplate.k22_eq_dite, hj]
                    have hsp_c1 : T.spCount (E.c - 1) = 1 := by
                      have f : univ.filter (fun u : Fin T.nS ↦ T.sp u (E.c - 1)) = {sq} :=
                        eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp_sqc1⟩,
                          fun u hu ↦ by
                            by_contra hnu
                            have hM1_q : T.pSet (E.c - 1) ∪ T.singSet sq ∈
                                colorPartition T.toGraph E.q := by
                              rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp)
                            have hu_q1 : T.singSet u ∈ colorPartition T.toGraph (E.q - 1) := by
                              rw [E.partition_q_pred]
                              exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
                                mem_union_left _ <| mem_image.2 ⟨u, mem_filter.2 ⟨mem_univ u,
                                  fun e ↦ hnu (Option.some.inj (hsq.symm.trans e)).symm⟩, rfl⟩
                            have he := eq_of_isBalancedWrt_of_subsets (isBalancedWrt_of_mem_succ
                              (show T.pSet (E.c - 1) ∪ T.singSet sq ∈
                                  colorPartition T.toGraph ((E.q - 1) + 1) by
                                rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]
                                exact hM1_q) hu_q1) subset_union_left subset_union_right
                              (T.classDeg_pSet_singSet ha2 hab (i := E.c - 1) (by omega) u).1
                              (T.classDeg_singSet_singSet ha2 hab sq u)
                            have hse : T.singEdge sq u = true := by
                              have htu := (mem_filter.1 hu).2
                              cases b : T.singEdge sq u <;> simp [htu, b] at he ⊢
                            have hpc : 2 ≤ T.singPairCount sq := by
                              have hsub : ({E.c - 1, T.nP - 1} : Finset ℕ) ⊆
                                  (range T.nP).filter (fun i ↦ T.sp sq i) := by
                                intro i hi; rcases mem_insert.1 hi with rfl | hi'
                                · exact mem_filter.2 ⟨mem_range.2 (by omega), hsp_sqc1⟩
                                · rw [mem_singleton.1 hi']
                                  exact mem_filter.2 ⟨mem_range.2 (by omega), hsp_sq5⟩
                              have := card_le_card hsub; rw [card_pair (by omega)] at this
                              exact this
                            have hss : 1 ≤ T.singSingCount sq :=
                              card_pos.2 ⟨u, mem_filter.2 ⟨mem_univ _, hse⟩⟩
                            have := T.degree_sing_eq ha2 hab sq; omega⟩
                      simp only [LRTemplate.spCount_eq_card]; rw [f, card_singleton]
                    simp only [LRTemplate.pairDegVal_eq_sum] at hdc
                    simp only [show 0 < E.c - 1 by omega, show E.c - 1 + 1 < T.nP by omega,
                      show E.c - 1 ≠ 0 by omega, show E.c - 1 ≠ T.a by omega,
                      show E.c - 1 ≠ T.b by omega, or_self, ↓reduceIte, hkc1, hsp_c1] at hdc
                    cases b : T.intr (E.c - 1)
                    · exfalso; simp only [b, Bool.toNat_false] at hdc; omega
                    · rfl
                  rw [hch1_M1] at hy
                  rcases mem_union.1 hy with hyp | hys
                  · have h4 : degInto T.toGraph (E.chainClass 0 ∪ E.chainClass 1) y = 4 := by
                      rw [degInto_union hdisj_01]
                      have g1 := (classDeg_eq_some_iff.1
                        (E.chainClass_consec hmax (m := 0) hK_pos).2).2 y
                        (hch1_M1 ▸ mem_union_left _ hyp)
                      rw [show (if 0 < E.lp then 1 else 2 * E.chainStepDeg 0) =
                          2 * E.chainStepDeg 0 by simp [hlp0], hstep0] at g1
                      rw [g1, hch1_M1, degInto_union (T.pSet_disjoint_singSet _ _),
                        (classDeg_eq_some_iff.1
                          (T.classDeg_pSet_self ha2 hab (i := E.c - 1) (by omega))).2 y hyp,
                        (classDeg_eq_some_iff.1
                          (T.classDeg_pSet_singSet ha2 hab (i := E.c - 1) (by omega) sq).1).2 y hyp,
                        hintr_c1, hsp_sqc1]; rfl
                    exact le_antisymm ((degInto_le_degree (G := T.toGraph) _ _).trans
                      (hdeg_ch1_4 y (hch1_M1 ▸ mem_union_left _ hyp)).le)
                      (h4.ge.trans (degInto_mono (G := T.toGraph)
                        (union_subset hch0_sub hM1_sub) y))
                  · rw [mem_singleton.1 hys]
                    exact le_antisymm ((degInto_le_degree (G := T.toGraph) _ _).trans hdeg_sq4.le)
                      (hsq_in.ge.trans (degInto_mono (G := T.toGraph)
                        (union_subset hch0_sub hM1_sub) _))
                · exfalso
                  -- `sp sq (E.c - 1) = false`: `singPairCount sq = 1`, `singSingCount sq = 2`,
                  -- yielding two singletons `t₁ ≠ t₂` adjacent to `sq`, hence 3 unbalanced classes
                  -- (`W`, `{t₁}`, `{t₂}`) at `j₀ - 3`!
                  have hspc1 : T.singPairCount sq = 1 := by
                    have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {T.nP - 1} :=
                      eq_singleton_iff_unique_mem.2
                        ⟨mem_filter.2 ⟨mem_range.2 (by omega), hsp_sq5⟩, fun i hi ↦ by
                          by_contra hnn
                          by_cases hc1' : i = E.c - 1
                          · exact hsp_sqc1 (hc1' ▸ (mem_filter.1 hi).2)
                          · have h0 := hsp_sq_other i (mem_range.1 (mem_filter.1 hi).1) hc1' hnn
                            have hti := (mem_filter.1 hi).2
                            rw [h0] at hti; cases hti⟩
                    simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
                  have hss2 : T.singSingCount sq = 2 := by
                    have := T.degree_sing_eq ha2 hab sq; omega
                  obtain ⟨t₁, ht₁, t₂, ht₂, ht12⟩ := one_lt_card.1 (by
                    simp only [LRTemplate.singSingCount_eq_card] at hss2; omega :
                    1 < (univ.filter (fun t : Fin T.nS ↦ T.singEdge sq t)).card)
                  have hse1 : T.singEdge sq t₁ = true := (mem_filter.1 ht₁).2
                  have hse2 : T.singEdge sq t₂ = true := (mem_filter.1 ht₂).2
                  have ht_nq : ∀ t, T.singEdge sq t = true → t ≠ sq := fun t hse e ↦ by
                    rw [e, T.singEdge_irrefl] at hse; cases hse
                  have ht_ns : ∀ t, T.singEdge sq t = true → t ≠ s := fun t hse e ↦ by
                    rw [e, T.singEdge_symm sq s, hse_s0 sq] at hse; cases hse
                  have hj3_lt : (j₀ - 3) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
                  obtain ⟨_, _, _, hCr_j3, hπ_j3⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
                    hj3_lt (by simpa [show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega] using hsp_j2)
                  rw [Nat.add_sub_cancel, show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega] at hπ_j3
                  have hCr_j3' : splitClass hT.isLR (j₀ - 3) hj3_lt =
                      E.chainClass 1 ∪ T.singSet s := by convert hCr_j3 using 2; omega
                  have hW_j3 : W ∈ colorPartition T.toGraph (j₀ - 3) := by
                    rw [hπ_j3]
                    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hW_no_sing s
                      (by rw [e]; exact mem_singleton_self _), mem_erase.2 ⟨fun e ↦ by
                        have hc := congrArg Finset.card e
                        rw [hcard_W, E.chainClass_card hK_pos] at hc; split_ifs at hc <;> omega,
                        hW_j2⟩⟩)
                  have ht_j3 : ∀ t, T.singEdge sq t = true →
                      T.singSet t ∈ colorPartition T.toGraph (j₀ - 3) := fun t hse ↦ by
                    have hnq : E.singQ ≠ some t := fun e ↦
                      ht_nq t hse (Option.some.inj (hsq.symm.trans e)).symm
                    have ht0 : T.singSet t ∈ colorPartition T.toGraph j₀ := by
                      rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <|
                        mem_union_left _ <| mem_image.2 ⟨t, mem_filter.2 ⟨mem_univ t, hnq⟩, rfl⟩
                    have ht1' : T.singSet t ∈ colorPartition T.toGraph (j₀ - 1) := by
                      rw [hπ_j1]
                      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr_l34 T t _
                        (by rw [← e]; exact mem_singleton_self _),
                        mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr_l34 T t _
                          (by rw [← e]; exact mem_singleton_self _), ht0⟩⟩)
                    have ht2' : T.singSet t ∈ colorPartition T.toGraph (j₀ - 2) := by
                      rw [hπ_j2]
                      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
                        have hc := congrArg Finset.card e
                        have := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
                        rw [T.card_singSet] at hc; omega,
                        mem_erase.2 ⟨fun e ↦ by
                          have hc := congrArg Finset.card e
                          rw [T.card_singSet, card_union_of_disjoint hdisj_0m,
                            T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega, ht1'⟩⟩)
                    rw [hπ_j3]
                    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ht_ns t hse (T.singSet_inj e),
                      mem_erase.2 ⟨fun e ↦ by
                        have hc := congrArg Finset.card e
                        have := E.card_chainClass_ge_three (m := 1) hK_pos
                        rw [T.card_singSet] at hc; omega, ht2'⟩⟩)
                  have hu_W3 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ -
                    3) hj3_lt) W := by
                    rw [hCr_j3']
                    refine isUnbalancedWrt_iff.2 ⟨.inr sq, mem_union_left _
                      (hch1_M1 ▸ mem_union_right _ (mem_singleton_self _)),
                      .inr s, mem_union_right _ (mem_singleton_self _), ?_⟩
                    have h1 : degInto T.toGraph W (.inr sq) = 2 := by
                      rw [degInto_union hdisj_U0ch0]
                      have h0 : degInto T.toGraph U₀ (.inr sq) = 0 := by
                        rw [degInto_union hdisj_0m,
                          (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 0)
                            (by omega) sq).2).2 (.inr sq) (mem_singleton_self _),
                          (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := p - 1)
                            (by omega) sq).2).2 (.inr sq) (mem_singleton_self _),
                          (hsp_sq_0m sq hsq).1, (hsp_sq_0m sq hsq).2]; rfl
                      have hc := (classDeg_eq_some_iff.1
                        (E.chainClass_consec hmax (m := 0) hK_pos).2).2 (.inr sq)
                        (hch1_M1 ▸ mem_union_right _ (mem_singleton_self _))
                      rw [show (if 0 < E.lp then 1 else 2 * E.chainStepDeg 0) =
                          2 * E.chainStepDeg 0 by simp [hlp0], hstep0] at hc
                      dsimp only [U₀, p] at h0; rw [h0, hc]
                    have h2 : degInto T.toGraph W (.inr s) = 4 := by
                      have hsub : U₀ ⊆ W := subset_union_left
                      have h4 : degInto T.toGraph U₀ (.inr s) = 4 := by
                        rw [degInto_union hdisj_0m,
                          (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 0)
                            (by omega) s).2).2 (.inr s) (mem_singleton_self _),
                          (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := p - 1)
                            (by omega) s).2).2 (.inr s) (mem_singleton_self _), b0, bm]; rfl
                      exact le_antisymm ((degInto_le_degree (G := T.toGraph) _ _).trans hdeg_s4.le)
                        (h4.ge.trans (degInto_mono (G := T.toGraph) hsub _))
                    omega
                  have hu_t3 : ∀ t, T.singEdge sq t = true →
                      IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 3) hj3_lt)
                        (T.singSet t) := fun t hse ↦ by
                    rw [hCr_j3']
                    refine isUnbalancedWrt_iff.2 ⟨.inr sq, mem_union_left _
                      (hch1_M1 ▸ mem_union_right _ (mem_singleton_self _)),
                      .inr s, mem_union_right _ (mem_singleton_self _), ?_⟩
                    have h1 := (classDeg_eq_some_iff.1
                      (T.classDeg_singSet_singSet ha2 hab sq t)).2 (.inr sq) (mem_singleton_self _)
                    have h2 := (classDeg_eq_some_iff.1
                      (T.classDeg_singSet_singSet ha2 hab s t)).2 (.inr s) (mem_singleton_self _)
                    rw [hse] at h1; rw [hse_s0 t] at h2
                    simp only [Bool.toNat_true, Bool.toNat_false] at h1 h2; omega
                  exact not_three_unbalanced hT.isLR (by dsimp [j₀]; omega) hj3_lt
                    hW_j3 (ht_j3 t₁ hse1) (ht_j3 t₂ hse2)
                    (fun e ↦ hW_no_sing t₁ (e ▸ mem_singleton_self _))
                    (fun e ↦ hW_no_sing t₂ (e ▸ mem_singleton_self _))
                    (fun e ↦ ht12 (T.singSet_inj e)) hu_W3 (hu_t3 t₁ hse1) (hu_t3 t₂ hse2)
              exact not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
                ⟨.inr s, mem_union_right _ (mem_union_right _ (mem_singleton_self _))⟩
                (S := W ∪ (E.chainClass 1 ∪ T.singSet s)) (d := 4) fun v hv ↦ by
                  rcases mem_union.1 hv with hW' | h1s
                  · exact ⟨hW_cl_all v hW', hdeg_W4 v hW'⟩
                  · rcases mem_union.1 h1s with h1 | hs'
                    · exact ⟨hM1_cl v h1, hdeg_ch1_4 v h1⟩
                    · rw [mem_singleton.1 hs']
                      exact ⟨le_antisymm ((degInto_le_degree (G := T.toGraph) _ _).trans hdeg_s4.le)
                        (hs_cl_Ws.ge.trans (degInto_mono (G := T.toGraph)
                          (union_subset subset_union_left
                            (subset_union_right.trans subset_union_right)) _)), hdeg_s4⟩
            · -- `1 ≤ E.lp`: if `E.lp = 1, E.t = 0` then `deg(c6 0) = 2 ≠ 4`;
              -- otherwise 3 unbalanced at `j₀ - 3`!
              by_cases h10 : E.lp = 1 ∧ E.t = 0
              · obtain ⟨_, hdeg2, _, _, _, _, _, _, _, _, _⟩ :=
                  E.obs_degree_bottom6_t0 hmax (by omega) h10.2
                have h1 : E.chainClass 1 = T.c6 E.d E.c 0 := by
                  simp [StandardEndData.chainClass_eq_ite, h10.1]
                obtain ⟨y, hy⟩ := E.chainClass_nonempty (m := 1) hK_pos
                have := hdeg_ch1_4 y hy; have := hdeg2 y (h1 ▸ hy); omega
              · have h2_le : 2 ≤ E.lp + E.t := by have := E.ht; omega
                have hj3_lt : (j₀ - 3) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
                obtain ⟨_, _, hdisj_1s, hCr_j3, hπ_j3⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
                  hj3_lt (by simpa [show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega] using hsp_j2)
                rw [Nat.add_sub_cancel, show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega] at hπ_j3
                have hCr_j3' : splitClass hT.isLR (j₀ - 3) hj3_lt =
                    E.chainClass 1 ∪ T.singSet s := by convert hCr_j3 using 2; omega
                let X₁ := E.chainClass 1 ∪ T.singSet s
                have hX1_j3 : X₁ ∈ colorPartition T.toGraph (j₀ - 3) := by
                  rw [hπ_j3]; exact mem_insert_self _ _
                have hW_j3 : W ∈ colorPartition T.toGraph (j₀ - 3) := by
                  rw [hπ_j3]
                  exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hW_no_sing s
                    (by rw [e]; exact mem_singleton_self _), mem_erase.2 ⟨fun e ↦ by
                      have hc := congrArg Finset.card e
                      rw [hcard_W, E.chainClass_card hK_pos] at hc; split_ifs at hc <;> omega,
                      hW_j2⟩⟩)
                have hch2_j3 : E.chainClass 2 ∈ colorPartition T.toGraph (j₀ - 3) := by
                  have hch2_j2 : E.chainClass 2 ∈ colorPartition T.toGraph (j₀ - 2) := by
                    rw [hπ_j2]
                    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
                      have := E.chainClass_inj h2_le (Nat.zero_le _) e; omega,
                      mem_erase.2 ⟨fun e ↦ by
                        have := congrArg Finset.card e
                        rw [card_union_of_disjoint hdisj_0m, T.card_pSet (by omega),
                          T.card_pSet (by omega), E.chainClass_card h2_le] at this
                        split_ifs at this <;> omega, hch_j1 2 h2_le⟩⟩)
                  rw [hπ_j3]
                  exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
                    have hc := congrArg Finset.card e; have := E.card_chainClass_ge_three h2_le
                    rw [T.card_singSet] at hc; omega,
                    mem_erase.2 ⟨fun e ↦ by
                      have := E.chainClass_inj h2_le hK_pos e; omega, hch2_j2⟩⟩)
                have hch1_c6 : E.chainClass 1 = T.c6 E.d E.c (E.lp - 1) := by
                  simp [StandardEndData.chainClass_eq_ite, show 1 ≤ E.lp by omega]
                have gs_W : classDeg T.toGraph (T.singSet s) W = some 4 := by
                  refine classDeg_eq_some_iff.2 ⟨singleton_nonempty _, fun x hx ↦ ?_⟩
                  rw [mem_singleton.1 hx]
                  have h4 : degInto T.toGraph U₀ (.inr s) = 4 := by
                    rw [degInto_union hdisj_0m,
                      (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 0)
                        (by omega) s).2).2 (.inr s) (mem_singleton_self _),
                      (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := p - 1)
                        (by omega) s).2).2 (.inr s) (mem_singleton_self _), b0, bm]; rfl
                  exact le_antisymm ((degInto_le_degree (G := T.toGraph) _ _).trans hdeg_s4.le)
                    (h4.ge.trans (degInto_mono (G := T.toGraph) subset_union_left _))
                have gs_zero : ∀ C ∈ colorPartition T.toGraph (j₀ - 3),
                    C ≠ W → classDeg T.toGraph (T.singSet s) C = some 0 := fun C hC hne ↦ by
                  refine classDeg_eq_some_iff.2 ⟨singleton_nonempty _, fun x hx ↦ ?_⟩
                  rw [mem_singleton.1 hx]
                  exact (adj_mem_and_degInto_zero_of_degInto_eq_degree
                    (((classDeg_eq_some_iff.1 gs_W).2 _ (mem_singleton_self _)).trans
                      hdeg_s4.symm)).2 C (disjoint_of_mem_colorPartition hW_j3 hC hne.symm)
                have gch1_W : classDeg T.toGraph (E.chainClass 1) W = some 1 := by
                  have g0 : classDeg T.toGraph (E.chainClass 1) U₀ = some 0 :=
                    classDeg_symm_zero (E.chainClass_nonempty hK_pos) gU0_ch1
                  have g1 : classDeg T.toGraph (E.chainClass 1) (E.chainClass 0) = some 1 := by
                    simpa [show 0 < E.lp by omega, hstep0] using
                      (E.chainClass_consec hmax (m := 0) hK_pos).2
                  have h := classDeg_union_right hdisj_U0ch0 g0 g1
                  simpa only [zero_add] using h
                have gch1_ch2 := (E.chainClass_consec hmax (m := 1) h2_le).1
                have gch1_X1 : classDeg T.toGraph (E.chainClass 1) X₁ =
                    some (3 - E.chainStepDeg 1) ∧ E.chainStepDeg 1 ≤ 2 := by
                  have hle2 : E.chainStepDeg 1 ≤ 2 := by
                    simp only [StandardEndData.chainStepDeg_eq_ite]; split_ifs
                    · omega
                    · cases E.singQ with
                      | none => simp
                      | some sq => dsimp only []; cases T.sp sq E.c <;> decide
                  have hsum : ∀ y ∈ E.chainClass 1, degInto T.toGraph X₁ y =
                      3 - E.chainStepDeg 1 := fun y hy ↦ by
                    have hsub3 : ({W, X₁, E.chainClass 2} : Finset (Finset (LRVertex T))) ⊆
                        colorPartition T.toGraph (j₀ - 3) := by
                      intro C hC; simp only [mem_insert, mem_singleton] at hC
                      rcases hC with rfl | rfl | rfl; exacts [hW_j3, hX1_j3, hch2_j3]
                    have hne_WX : W ≠ X₁ := fun e ↦ hW_no_sing s
                      (by rw [e]; exact mem_union_right _ (mem_singleton_self _))
                    have hne_W2 : W ≠ E.chainClass 2 := fun e ↦ by
                      have hc := congrArg Finset.card e
                      rw [hcard_W, E.chainClass_card h2_le] at hc; split_ifs at hc <;> omega
                    have hne_X2 : X₁ ≠ E.chainClass 2 := fun e ↦ by
                      have := congrArg Finset.card e
                      rw [card_union_of_disjoint hdisj_1s, T.card_singSet, E.chainClass_card hK_pos,
                        E.chainClass_card h2_le] at this
                      split_ifs at this <;> omega
                    have hdy := hdeg_ch1_4 y hy
                    rw [degree_eq_sum_of_colorPartition_subset hsub3 (fun C hC hnS ↦ by
                      simp only [mem_insert, mem_singleton, not_or] at hnS
                      refine degInto_eq_zero_iff.2 fun w hw hadj ↦ ?_
                      have hnb := E.adj_mem_chainClass_neighbors hmax le_rfl (by omega) hy hadj
                      simp only [show 1 < E.lp + E.t by omega, ↓reduceIte, mem_union] at hnb
                      rcases hnb with (h0 | h1) | h2
                      · exact Finset.disjoint_left.1
                          (disjoint_of_mem_colorPartition hW_j3 hC (Ne.symm hnS.1))
                          (mem_union_right _ h0) hw
                      · exact Finset.disjoint_left.1
                          (disjoint_of_mem_colorPartition hX1_j3 hC (Ne.symm hnS.2.1))
                          (mem_union_left _ h1) hw
                      · exact Finset.disjoint_left.1
                          (disjoint_of_mem_colorPartition hch2_j3 hC (Ne.symm hnS.2.2))
                          h2 hw)] at hdy
                    rw [sum_insert (by simp [hne_WX, hne_W2]), sum_pair hne_X2,
                      (classDeg_eq_some_iff.1 gch1_W).2 y hy,
                      (classDeg_eq_some_iff.1 gch1_ch2).2 y hy] at hdy
                    omega
                  exact ⟨classDeg_eq_some_iff.2 ⟨E.chainClass_nonempty hK_pos, hsum⟩, hle2⟩
                have hne_WX : W ≠ X₁ := fun e ↦ hW_no_sing s
                  (by rw [e]; exact mem_union_right _ (mem_singleton_self _))
                have hne_W2 : W ≠ E.chainClass 2 := fun e ↦ by
                  have hc := congrArg Finset.card e
                  rw [hcard_W, E.chainClass_card h2_le] at hc; split_ifs at hc <;> omega
                have hne_X2 : X₁ ≠ E.chainClass 2 := fun e ↦ by
                  have := congrArg Finset.card e
                  rw [card_union_of_disjoint hdisj_1s, T.card_singSet, E.chainClass_card hK_pos,
                    E.chainClass_card h2_le] at this
                  split_ifs at this <;> omega
                have hu_W3 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 3) hj3_lt) W := by
                  rw [hCr_j3']
                  exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gch1_W gs_W
                    (by decide)
                have hu_X3 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 3) hj3_lt) X₁ := by
                  rw [hCr_j3']
                  exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gch1_X1.1
                    (gs_zero X₁ hX1_j3 hne_WX.symm) (by have := gch1_X1.2; omega)
                have hu_23 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 3) hj3_lt)
                    (E.chainClass 2) := by
                  rw [hCr_j3']
                  exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gch1_ch2
                    (gs_zero _ hch2_j3 hne_W2.symm) (by have := E.chainStepDeg_pos 1; omega)
                exact not_three_unbalanced hT.isLR (by dsimp [j₀]; omega) hj3_lt
                  hW_j3 hX1_j3 hch2_j3 hne_WX hne_W2 hne_X2 hu_W3 hu_X3 hu_23
        · -- `p = 3`: `T.pSet 1` is ALSO unbalanced wrt `W` (`U₀` has `1`, `ch0` has `0`)!
          have hP1_j0 : T.pSet 1 ∈ colorPartition T.toGraph j₀ := by
            rw [hπ_j0]; exact mem_union_left _ <| mem_union_right _ <|
              mem_image.2 ⟨1, mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩, rfl⟩
          have hP1_j2 : T.pSet 1 ∈ colorPartition T.toGraph (j₀ - 2) := by
            have hP1_j1 : T.pSet 1 ∈ colorPartition T.toGraph (j₀ - 1) := by
              rw [hπ_j1]
              exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
                obtain ⟨x1, hx1⟩ := T.pSet_nonempty (m := 1) (by omega)
                exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 1 ≠ p - 1)) hx1
                  (e ▸ hx1),
                mem_erase.2 ⟨fun e ↦ by
                  obtain ⟨x1, hx1⟩ := T.pSet_nonempty (m := 1) (by omega)
                  exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : (1 : ℕ) ≠ 0)) hx1
                    (e ▸ hx1), hP1_j0⟩⟩)
            rw [hπ_j2]
            exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
              have hc := congrArg Finset.card e
              have := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
              rw [T.card_pSet (by omega)] at hc; omega,
              mem_erase.2 ⟨fun e ↦ by
                have hc := congrArg Finset.card e
                rw [T.card_pSet (by omega), card_union_of_disjoint hdisj_0m, T.card_pSet (by omega),
                  T.card_pSet (by omega)] at hc; omega, hP1_j1⟩⟩)
          have hU0_cl_W1s : ∀ x ∈ U₀,
              degInto T.toGraph (W ∪ T.pSet 1 ∪ T.singSet s) x = 4 := fun x hx ↦ by
            have hd1 : Disjoint (W ∪ T.pSet 1) (T.singSet s) :=
              disjoint_union_left.2 ⟨disjoint_singleton_right.2 (hW_no_sing s),
                T.pSet_disjoint_singSet _ _⟩
            have hd2 : Disjoint W (T.pSet 1) :=
              disjoint_of_mem_colorPartition hW_j2 hP1_j2 (fun e ↦ by
                have hc := congrArg Finset.card e
                rw [hcard_W, T.card_pSet (by omega)] at hc; omega)
            rw [degInto_union hd1, degInto_union hd2, (classDeg_eq_some_iff.1 gU0_W).2 x hx,
              show (if p = 2 then 3 else 2) = 2 by simp [hp3],
              (classDeg_eq_some_iff.1 gU0_s).2 x hx]
            have gU0_1 : classDeg T.toGraph U₀ (T.pSet 1) = some 1 :=
              classDeg_union_left
                (T.classDeg_pSet_consec ha2 hab (i := 0) (j :=
                  1) (by omega) (by omega) (Or.inl rfl))
                (T.classDeg_pSet_consec ha2 hab (i := p - 1) (j := 1)
                  (by omega) (by omega) (Or.inr (by omega)))
            rw [(classDeg_eq_some_iff.1 gU0_1).2 x hx]
          have gU0_P1 : classDeg T.toGraph U₀ (T.pSet 1) = some 1 :=
            classDeg_union_left
              (T.classDeg_pSet_consec ha2 hab (i := 0) (j := 1) (by omega) (by omega) (Or.inl rfl))
              (T.classDeg_pSet_consec ha2 hab (i := p - 1) (j := 1)
                (by omega) (by omega) (Or.inr (by omega)))
          have gch0_P1 : classDeg T.toGraph (E.chainClass 0) (T.pSet 1) = some 0 := by
            have hbal : IsBalancedWrt T.toGraph (E.chainClass 0) (T.pSet 1) := by
              by_contra hnb
              have hu' := (isBalancedWrt_or_isUnbalancedWrt
                (E.chainClass_nonempty (Nat.zero_le _)) _).resolve_left hnb
              have hm := (((lem_work_backwards hT.isLR hT.hcard_gt1 hj0_lt).2
                hj0_ge1 hsp_j0).1 _ hP1_j0).1 (by rwa [hCr_eq hj0_lt])
              rcases hm with e | e
              · obtain ⟨x1, hx1⟩ := T.pSet_nonempty (m := 1) (by omega)
                exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : (1 : ℕ) ≠ 0)) hx1
                  (e ▸ hx1)
              · obtain ⟨x1, hx1⟩ := T.pSet_nonempty (m := 1) (by omega)
                exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 1 ≠ p - 1)) hx1
                  (e ▸ hx1)
            obtain ⟨_, d1', fd1'⟩ := isBalancedWrt_iff.1 hbal
            obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := T.a) (by omega)
            have h0 : d1' = 0 :=
              (fd1' xa (hchain0 ▸ mem_union_right _ (mem_union_left _ hxa))).symm.trans
              (by simpa [(hT.k22_zero_at_a hmax 1).1] using
                (classDeg_eq_some_iff.1 (T.classDeg_pSet_k22 ha2 hab (i := T.a) (j := 1)
                  (by omega) (by omega) (by omega) (by omega) (by omega))).2 xa hxa)
            exact classDeg_eq_some_iff.2 ⟨E.chainClass_nonempty (Nat.zero_le _),
              fun x hx ↦ (fd1' x hx).trans h0⟩
          have hu_P1 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt)
              (T.pSet 1) := by
            rw [hCr_j2']
            exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gU0_P1 gch0_P1
              (by decide)
          have hP1_ne_s : T.pSet 1 ≠ T.singSet s := fun e ↦
            not_mem_pSet_inr_l34 T s 1 (e ▸ mem_singleton_self _)
          by_cases hK : E.lp + E.t = 0
          · -- `lp = 0, t = 0, p = 3`: `T.a = 4`, so `deg(P_4, W) ≥ 3 > 2 = deg(U₀, W)`
            -- (gives 3 unbalanced)!
            have ha4 : T.a = 4 := by dsimp [p] at hp3; omega
            have hu_W : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt) W := by
              rw [hCr_j2']
              obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
              obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := T.a) (by omega)
              refine isUnbalancedWrt_iff.2 ⟨x0, mem_union_left _ (mem_union_left _ hx0),
                xa, mem_union_right _ (hchain0 ▸ mem_union_right _ (mem_union_left _ hxa)), ?_⟩
              have h2 : degInto T.toGraph W x0 = 2 := by
                simpa [hp3] using (classDeg_eq_some_iff.1 gU0_W).2 x0 (mem_union_left _ hx0)
              have h3 : 3 ≤ degInto T.toGraph W xa := by
                have hsub3 : T.pSet 3 ⊆ W := by
                  rw [show (3 : ℕ) = E.d - 1 - T.ell by dsimp [p] at hp3; omega]
                  exact (show T.pSet (E.d - 1 - T.ell) ⊆ E.chainClass 0 by
                    rw [hchain0]; exact subset_union_left).trans subset_union_right
                have hsub5 : T.pSet 5 ⊆ W := by
                  rw [show (5 : ℕ) = T.b by omega]
                  exact ((show T.pSet T.b ⊆ T.c4 0 from subset_union_right).trans
                    (by rw [hchain0]; exact subset_union_right)).trans subset_union_right
                have hsub : T.pSet 0 ∪ (T.pSet 3 ∪ T.pSet 5) ⊆ W := union_subset
                  (subset_union_left.trans subset_union_left) (union_subset hsub3 hsub5)
                have g3 : degInto T.toGraph (T.pSet 0 ∪ (T.pSet 3 ∪ T.pSet 5)) xa = 3 := by
                  rw [degInto_union (disjoint_union_right.2
                      ⟨T.pSet_disjoint (by decide), T.pSet_disjoint (by decide)⟩),
                    degInto_union (T.pSet_disjoint (by decide)),
                    (classDeg_eq_some_iff.1 (T.classDeg_pSet_P0 ha2 hab hb (Or.inl rfl))).2 xa hxa,
                    (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (i := T.a) (j := 3)
                      (by omega) (by omega) (Or.inr (by omega)))).2 xa hxa,
                    (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (i := T.a) (j := 5)
                      (by omega) (by omega) (Or.inl (by omega)))).2 xa hxa]
                exact g3 ▸ degInto_mono (G := T.toGraph) hsub xa
              omega
            exact not_three_unbalanced hT.isLR (by dsimp [j₀]; omega) hj2_lt
              hW_j2 hP1_j2 hs_j2
              (fun e ↦ by
                have hc := congrArg Finset.card e
                rw [hcard_W, T.card_pSet (by omega)] at hc; omega)
              (fun e ↦ hW_no_sing s (by rw [e]; exact mem_singleton_self _))
              hP1_ne_s hu_W hu_P1 hu_s
          · -- `0 < E.lp + E.t, p = 3`: `P_1`, `{s}`, `E.chainClass 1` are 3 unbalanced classes!
            have hK_pos : 0 < E.lp + E.t := by omega
            have hch1_j2 : E.chainClass 1 ∈ colorPartition T.toGraph (j₀ - 2) := by
              rw [hπ_j2]
              exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
                have := E.chainClass_inj hK_pos (Nat.zero_le _) e; omega,
                mem_erase.2 ⟨fun e ↦ by
                  have := congrArg Finset.card e
                  rw [card_union_of_disjoint hdisj_0m, T.card_pSet (by omega),
                    T.card_pSet (by omega), E.chainClass_card hK_pos] at this
                  split_ifs at this <;> omega, hch_j1 1 hK_pos⟩⟩)
            have hne_W1 : W ≠ E.chainClass 1 := fun e ↦ by
              have hc := congrArg Finset.card e
              rw [hcard_W, E.chainClass_card hK_pos] at hc; split_ifs at hc <;> omega
            have hne_P1_1 : T.pSet 1 ≠ E.chainClass 1 := fun e ↦ by
              have hc := congrArg Finset.card e
              have := E.card_chainClass_ge_three (m := 1) hK_pos
              rw [T.card_pSet (by omega)] at hc; omega
            have hne_s_1 : T.singSet s ≠ E.chainClass 1 := fun e ↦ by
              have hc := congrArg Finset.card e
              have := E.card_chainClass_ge_three (m := 1) hK_pos
              rw [T.card_singSet] at hc; omega
            have gU0_ch1 : classDeg T.toGraph U₀ (E.chainClass 1) = some 0 :=
              classDeg_eq_some_iff.2 ⟨(T.pSet_nonempty (by omega)).mono subset_union_left,
                fun x hx ↦ (adj_mem_and_degInto_zero_of_degInto_eq_degree
                  ((hU0_cl_W1s x hx).trans (hdeg_W4 x (mem_union_left _ hx)).symm)).2 _
                  (disjoint_union_left.2 ⟨disjoint_union_left.2
                    ⟨disjoint_of_mem_colorPartition hW_j2 hch1_j2 hne_W1,
                     disjoint_of_mem_colorPartition hP1_j2 hch1_j2 hne_P1_1⟩,
                    disjoint_of_mem_colorPartition hs_j2 hch1_j2 hne_s_1⟩)⟩
            have hu_ch1 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt)
                (E.chainClass 1) := by
              rw [hCr_j2']
              exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gU0_ch1
                (E.chainClass_consec hmax (m := 0) hK_pos).1
                (by have := E.chainStepDeg_pos 0; omega)
            exact not_three_unbalanced hT.isLR (by dsimp [j₀]; omega) hj2_lt
              hP1_j2 hs_j2 hch1_j2 hP1_ne_s hne_P1_1 hne_s_1 hu_P1 hu_s hu_ch1
  have hspc0 : T.spCount 0 = 0 := (T.spCount_eq_zero_iff 0).2 fun s ↦ (hsp_0m s).1
  have hspcm : T.spCount (p - 1) = 0 := (T.spCount_eq_zero_iff (p - 1)).2 fun s ↦ (hsp_0m s).2
  have hdeg_P0_3 : ∀ x ∈ T.pSet 0, T.toGraph.degree x = 3 := fun x hx ↦ by
    rw [T.degree_of_mem_pSet ha2 hab hb (by omega) hx]
    simp only [LRTemplate.pairDegVal_eq_sum]
    simp [hi0_im.1, hspc0, (T.k22Count_eq_zero_iff 0).2 fun j ↦ (hT.k22_zero_at_zero hmax j).1,
      show 1 < T.nP by omega]
  have hdeg_U0_3 : ∀ x ∈ U₀, T.toGraph.degree x = 3 := fun x hx ↦ by
    obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
    exact (hsame_U0 x hx x0 (mem_union_left _ hx0)).trans (hdeg_P0_3 x0 hx0)
  have hkcm : T.k22Count (p - 1) = 0 := by
    obtain ⟨xm, hxm⟩ := T.pSet_nonempty (m := p - 1) (by omega)
    have hdm := (hdeg_U0_3 xm (mem_union_right _ hxm)).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hxm)
    simp only [LRTemplate.pairDegVal_eq_sum] at hdm
    simp only [show 0 < p - 1 by omega, show p - 1 + 1 < T.nP by omega, ↓reduceIte,
      show p - 1 ≠ T.a by omega, show p - 1 ≠ T.b by omega, or_self, hspcm] at hdm
    omega
  exact ⟨hb1, hk_pm_b, hsp_j0, hj0_ge2, hsp_j1, hi0_im.1, hi0_im.2, hspc0, hspcm, hkcm, hdeg_U0_3⟩

end L34Setup2

end Papers.arxiv_2510_20802
