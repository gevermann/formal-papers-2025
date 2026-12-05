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
# Section 5 Case `d ∈ {ℓ + 1, ℓ + 2}`, Lemma 5.11 Setup & `deg = 4` (`MaxDegreeFourDGT11Base`)

This module provides the shared setup for **Lemma 5.11** (`lem:Pa+1sing`, `main.tex:1314-1345`)
under standard Lean axioms:
* `StandardEndData.l12_Pa1_setup`: proves `T.k22Count (T.a + 1) = 0`,
  `T.sp s₀ (E.d - 1 - T.ell) = true`, `T.sp s₀ T.a = T.sp s₀ T.b = false`, `T.sp s₀ 0 = false`
  (when `E.d = T.ell + 2`), and shows that `D₀ = T.pSet (T.a + 1) ∪ T.singSet s₀` is balanced wrt
  `E.chainClass k` (`0 ≤ k ≤ E.lp + E.t`) and `T.pSet 0` (so its split pair at `j₀ - 1` lies in
  `{D₀} ∪ (E.singAtQ \ {{s₀}})`).
* `StandardEndData.lem_l12_Pa1_deg4`: rules out every `deg(D₀) = 4` configuration.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DGT11Base

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

include hmax in
/-- Shared structural setup for **Lemma 5.11** (`main.tex:1325-1341`): whenever
`d ∈ {ℓ + 1, ℓ + 2}`, `T.b = T.a + 2`, and `IsSplitPair (E.q - T.ell - 1) (P_{a+1}) {s₀}` with
`{s₀} ∈ E.singAtQ`, we have `k22Count (a+1) = 0`, `sp s₀ p = true`, `sp s₀ a = sp s₀ b = false`,
`deg(D₀) ∈ {3, 4}`, and `D₀ = P_{a+1} ∪ {s₀}` is balanced wrt every `E.chainClass k` and `P_0`. -/
theorem StandardEndData.l12_Pa1_setup (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2)
    (hb2 : T.b = T.a + 2) {s₀ : Fin T.nS} (hs₀_q : T.singSet s₀ ∈ E.singAtQ)
    (hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell - 1) (T.pSet (T.a + 1)) (T.singSet s₀)) :
    let j₀ := E.q - T.ell - 1
    let p := E.d - 1 - T.ell
    let D₀ := T.pSet (T.a + 1) ∪ T.singSet s₀
    2 ≤ j₀ ∧
    E.singQ ≠ some s₀ ∧
    T.k22Count (T.a + 1) = 0 ∧
    T.sp s₀ p = true ∧ T.sp s₀ T.a = false ∧ T.sp s₀ T.b = false ∧
    (∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.sp s p = false ∧ T.sp s T.a = false ∧ T.sp s T.b = false) ∧
    (E.d = T.ell + 2 → T.sp s₀ 0 = false) ∧
    (E.t = 1 → ∀ sq, E.singQ = some sq →
      T.sp sq (T.a + 1) = false ∧ T.sp s₀ (E.c - 1) = false ∧ T.singEdge sq s₀ = false) ∧
    (∀ x ∈ D₀, ∀ y ∈ D₀, T.toGraph.degree x = T.toGraph.degree y) ∧
    (∀ x ∈ D₀, T.toGraph.degree x = 3 ∨ T.toGraph.degree x = 4) ∧
    classDeg T.toGraph D₀ (E.chainClass 0) = some 2 ∧
    (∀ C ∈ colorPartition T.toGraph (j₀ - 1),
      IsUnbalancedWrt T.toGraph D₀ C →
      C = D₀ ∨ ∃ s : Fin T.nS, s ≠ s₀ ∧ E.singQ ≠ some s ∧ C = T.singSet s) := by
  dsimp only []
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, hj0_ge1, hj0_lt, hchain0, hsp_j0_succ, hCr_eq, hπ_j0⟩ :=
    E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let j₀ := E.q - T.ell - 1
  let p := E.d - 1 - T.ell
  let D₀ := T.pSet (T.a + 1) ∪ T.singSet s₀
  have hs0_nq : E.singQ ≠ some s₀ := fun e ↦ by
    simp only [StandardEndData.singAtQ_eq_image] at hs₀_q
    obtain ⟨s', hs', he⟩ := mem_image.1 hs₀_q
    exact (mem_filter.1 hs').2 ((T.singSet_inj he) ▸ e)
  have hD0_ne_univ : D₀ ≠ univ := fun e ↦ by
    obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a) (by omega)
    have hm : x ∈ D₀ := e ▸ mem_univ x
    rcases mem_union.1 hm with hp | hs
    · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : T.a ≠ T.a + 1)) hx hp
    · obtain ⟨β, rfl⟩ :=
      (T.mem_pSet_iff (by omega)).1 hx; simp [LRTemplate.singSet_eq_singleton] at hs
  obtain ⟨hj0_ge2, _, hsame_D0⟩ : 2 ≤ j₀ ∧ D₀ ≠ univ ∧
      ∀ x ∈ D₀, ∀ y ∈ D₀, T.toGraph.degree x = T.toGraph.degree y := by
    rcases isSplitPair_dichotomy hT.isLR hj0_ge1 (by omega) hsp_j0 with
      ⟨_, hu, _⟩ | h
    · exact absurd hu hD0_ne_univ
    · exact h
  have hsp_s0_ab : T.sp s₀ T.a = T.sp s₀ T.b := by
    have hc4_m : T.c4 0 ∈ colorPartition T.toGraph (j₀ + 1) := by
      have := hsp_j0_succ.mem_right; rwa [show j₀ + 1 = E.q - T.ell by dsimp [j₀]; omega]
    have hs_m : T.singSet s₀ ∈ colorPartition T.toGraph j₀ := by
      rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| hs₀_q
    have he := eq_of_isBalancedWrt_of_subsets (isBalancedWrt_of_mem_succ hc4_m hs_m)
      subset_union_left subset_union_right
      (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s₀).1
      (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s₀).1
    cases b1 : T.sp s₀ T.a <;> cases b2 : T.sp s₀ T.b <;> simp [b1, b2] at he ⊢
  have gp_Pa1 : classDeg T.toGraph (T.pSet p) (T.pSet (T.a + 1)) =
      some (2 * (T.k22 p (T.a + 1)).toNat) :=
    T.classDeg_pSet_k22 ha2 hab (i := p) (j := T.a + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have gc4_Pa1 : classDeg T.toGraph (T.c4 0) (T.pSet (T.a + 1)) = some 1 := by
    simp only [LRTemplate.c4_eq_union]
    exact classDeg_union_left
      (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl rfl))
      (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr (by omega)))
  have gc4_s0 : classDeg T.toGraph (T.c4 0) (T.singSet s₀) = some (T.sp s₀ T.a).toNat := by
    simp only [LRTemplate.c4_eq_union]
    exact classDeg_union_left
      (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s₀).1
      (by simpa [hsp_s0_ab] using (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s₀).1)
  have heq_j0 := equal_opposite_deg_diff hT.isLR hj0_ge1 hj0_lt hsp_j0
    (by rw [show j₀ + 1 = E.q - T.ell by dsimp [j₀]; omega]; exact hsp_j0_succ)
    gp_Pa1 (T.classDeg_pSet_singSet ha2 hab (i := p) (by omega) s₀).1 gc4_Pa1 gc4_s0
  -- First rule out `T.k22 p (T.a + 1) = true`!
  have hkp_a1 : T.k22 p (T.a + 1) = false := by
    cases bk : T.k22 p (T.a + 1)
    · rfl
    · exfalso
      have hsp_p_f : T.sp s₀ p = false := by
        cases bp : T.sp s₀ p <;> cases ba : T.sp s₀ T.a <;> simp [bk, bp, ba] at heq_j0 ⊢
      have hsp_a_t : T.sp s₀ T.a = true := by
        cases ba : T.sp s₀ T.a <;> simp [bk, hsp_p_f, ba] at heq_j0 ⊢
      have hsp_b_t : T.sp s₀ T.b = true := hsp_s0_ab.symm.trans hsp_a_t
      have hPa1_cl : ∀ x ∈ T.pSet (T.a + 1), degInto T.toGraph (E.chainClass 0) x = 4 :=
        fun x hx ↦ by
        rw [hchain0, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero,
          degInto_union (disjoint_union_right.2
            ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩),
          degInto_union (T.pSet_disjoint (by omega))]
        have g1 := (classDeg_eq_some_iff.1 (T.classDeg_pSet_k22 ha2 hab (i := T.a + 1) (j := p)
          (by omega) (by omega) (by omega) (by omega) (by omega))).2 x hx
        rw [T.k22_symm, bk] at g1
        have ga := (classDeg_eq_some_iff.1
          (T.classDeg_pSet_consec ha2 hab (i := T.a + 1) (j :=
            T.a) (by omega) (by omega) (Or.inr rfl))).2 x hx
        have gb := (classDeg_eq_some_iff.1
          (T.classDeg_pSet_consec ha2 hab (i := T.a + 1) (j :=
            T.b) (by omega) (by omega) (Or.inl (by omega)))).2 x hx
        simp at g1; dsimp only [p] at g1; omega
      have hs0_cl : degInto T.toGraph (E.chainClass 0) (.inr s₀) = 4 := by
        rw [hchain0, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero,
          degInto_union (disjoint_union_right.2
            ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩),
          degInto_union (T.pSet_disjoint (by omega)),
          (classDeg_eq_some_iff.1
            (T.classDeg_pSet_singSet ha2 hab (i := E.d - 1 - T.ell) (by omega) s₀).2).2
            (.inr s₀) (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s₀).2).2
            (.inr s₀) (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s₀).2).2
            (.inr s₀) (mem_singleton_self _), hsp_p_f, hsp_a_t, hsp_b_t]
        rfl
      have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
      obtain ⟨_, _, _, hCr_j1, hπ_j1⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
        hj1_lt (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0)
      have hCr_j1' : splitClass hT.isLR (j₀ - 1) hj1_lt = D₀ := by convert hCr_j1 using 2; omega
      have hch0_j1 : E.chainClass 0 ∈ colorPartition T.toGraph (j₀ - 1) := by
        rw [Nat.add_sub_cancel, show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] at hπ_j1
        have hch0_j0 : E.chainClass 0 ∈ colorPartition T.toGraph j₀ := by
          rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
            mem_image.2 ⟨0, mem_Iic.2 (Nat.zero_le _), rfl⟩
        rw [hπ_j1]
        refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hch0_j0⟩⟩)
        · have hc := congrArg Finset.card e; have h3 := E.card_chainClass_ge_three (m :=
          0) (Nat.zero_le _)
          rw [T.card_singSet] at hc; omega
        · have hc := congrArg Finset.card e; have h3 := E.card_chainClass_ge_three (m :=
          0) (Nat.zero_le _)
          rw [T.card_pSet (by omega)] at hc; omega
      have hD0_all_bal : ∀ C ∈ colorPartition T.toGraph (j₀ - 1), IsBalancedWrt T.toGraph D₀ C := by
        intro C hC
        by_cases hC0 : C = E.chainClass 0
        · subst hC0
          refine isBalancedWrt_iff.2 ⟨⟨.inr s₀, mem_union_right _ (mem_singleton_self _)⟩, 4,
            fun v hv ↦ ?_⟩
          rcases mem_union.1 hv with hp | hs
          · exact hPa1_cl v hp
          · rw [mem_singleton.1 hs]; exact hs0_cl
        · refine isBalancedWrt_iff.2 ⟨⟨.inr s₀, mem_union_right _ (mem_singleton_self _)⟩, 0,
          fun v hv ↦ ?_⟩
          have hd4 : degInto T.toGraph (E.chainClass 0) v = T.toGraph.degree v := by
            have h4 : degInto T.toGraph (E.chainClass 0) v = 4 := by
              rcases mem_union.1 hv with hp | hs
              · exact hPa1_cl v hp
              · rw [mem_singleton.1 hs]; exact hs0_cl
            have := degInto_le_degree (G := T.toGraph) (E.chainClass 0) v; have := hmax v; omega
          exact (adj_mem_and_degInto_zero_of_degInto_eq_degree hd4).2 C
            (disjoint_of_mem_colorPartition hch0_j1 hC (Ne.symm hC0))
      have hD0_j1 : D₀ ∈ colorPartition T.toGraph (j₀ - 1) :=
        hCr_j1' ▸ (splitClass_spec hT.isLR hj1_lt).1
      have hunb := ((lem_work_backwards hT.isLR hT.hcard_gt1 hj1_lt).1 D₀ hD0_j1).2 hCr_j1'.symm
      exact (notMem_colorPartition_succ_iff hD0_j1).2 hunb
        ((mem_colorPartition_succ_iff hD0_j1).2 hD0_all_bal)
  have hsp_s0_p : T.sp s₀ p = true := by
    cases bp : T.sp s₀ p <;> cases ba : T.sp s₀ T.a <;> simp [hkp_a1, bp, ba] at heq_j0 ⊢
  have hsp_s0_a : T.sp s₀ T.a = false := by
    cases ba : T.sp s₀ T.a <;> simp [hkp_a1, hsp_s0_p, ba] at heq_j0 ⊢
  have hsp_s0_b : T.sp s₀ T.b = false := hsp_s0_ab.symm.trans hsp_s0_a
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
  -- Any singleton `s ≠ s₀` with `E.singQ ≠ some s` has `sp s p = sp s a = sp s b = false`:
  have hsp_other_ch0 : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.sp s p = false ∧ T.sp s T.a = false ∧ T.sp s T.b = false := fun s hne hnq ↦ by
    have hs_j0 : T.singSet s ∈ colorPartition T.toGraph j₀ := by
      rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
        mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hnq⟩, rfl⟩
    have hbal : IsBalancedWrt T.toGraph (E.chainClass 0) (T.singSet s) := by
      by_contra hnb
      have hu :=
        (isBalancedWrt_or_isUnbalancedWrt
          (E.chainClass_nonempty (Nat.zero_le _)) _).resolve_left hnb
      have hm := (((lem_work_backwards hT.isLR hT.hcard_gt1 hj0_lt).2 hj0_ge1 hsp_j0).1 _ hs_j0).1
        (by rwa [hCr_eq hj0_lt])
      rcases hm with e | e
      · have hc := congrArg Finset.card e; rw [T.card_singSet, T.card_pSet (by omega)] at hc; omega
      · exact hne (T.singSet_inj e)
    exact hT.sp_false_of_three_pairs_balanced hmax (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (hchain0 ▸ subset_union_left)
      (hchain0 ▸ (subset_union_left.trans subset_union_right))
      (hchain0 ▸ (subset_union_right.trans subset_union_right)) hbal
  -- `T.k22Count (T.a + 1) = 0` and `t = 1` properties:
  have ht1_props : E.t = 1 → ∀ sq, E.singQ = some sq →
      T.sp sq (T.a + 1) = false ∧ T.sp s₀ (E.c - 1) = false ∧ T.singEdge sq s₀ = false := by
    intro ht1 sq hsq
    have hspec := E.ht1_spec sq hsq
    have hM1_q : T.pSet (E.c - 1) ∪ T.singSet sq ∈ colorPartition T.toGraph E.q := by
      rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp)
    have hPa1_q1 : T.pSet (T.a + 1) ∈ colorPartition T.toGraph (E.q - 1) := by
      rw [E.partition_q_pred]
      exact mem_union_left _ <| mem_union_right _ <| mem_image.2 ⟨T.a + 1,
        mem_filter.2 ⟨mem_range.2 (by omega), Or.inr ⟨by omega, by omega⟩⟩, rfl⟩
    have hs0_q1 : T.singSet s₀ ∈ colorPartition T.toGraph (E.q - 1) := by
      rw [E.partition_q_pred]
      exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
        mem_image.2 ⟨s₀, mem_filter.2 ⟨mem_univ s₀, hs0_nq⟩, rfl⟩
    have hbal_P := isBalancedWrt_of_mem_succ
      (show T.pSet (E.c - 1) ∪ T.singSet sq ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
        rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hPa1_q1
    have heP := eq_of_isBalancedWrt_of_subsets hbal_P subset_union_left subset_union_right
      (T.classDeg_pSet_k22 ha2 hab (i := E.c - 1) (j := T.a + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega))
      (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) sq).2
    have hsp_sq_a1 : T.sp sq (T.a + 1) = false := by
      cases b : T.sp sq (T.a + 1)
      · rfl
      · exfalso
        have hk_t : T.k22 (E.c - 1) (T.a + 1) = true := by
          cases ck : T.k22 (E.c - 1) (T.a + 1) <;> simp [ck, b] at heP ⊢
        have := (hT.interior_of_k22_eq_true hmax (by omega) (by omega)
          ((T.k22_symm (T.a + 1) (E.c - 1)).trans hk_t)).2.1 sq
        rw [b] at this; cases this
    have hbal_s := isBalancedWrt_of_mem_succ
      (show T.pSet (E.c - 1) ∪ T.singSet sq ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
        rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hs0_q1
    have hes := eq_of_isBalancedWrt_of_subsets hbal_s subset_union_left subset_union_right
      (T.classDeg_pSet_singSet ha2 hab (i := E.c - 1) (by omega) s₀).1
      (T.classDeg_singSet_singSet ha2 hab sq s₀)
    have hsp_c1_f : T.sp s₀ (E.c - 1) = false := by
      cases b : T.sp s₀ (E.c - 1)
      · rfl
      · exfalso
        have hse := (hT.sing_full_of_two_pairs hmax (by omega : p ≠ E.c - 1) hsp_s0_p b).2.2 sq
        rw [T.singEdge_symm sq s₀, hse, b] at hes; simp at hes
    have hse_f : T.singEdge sq s₀ = false := by
      cases b : T.singEdge sq s₀ <;> simp [hsp_c1_f, b] at hes ⊢
    exact ⟨hsp_sq_a1, hsp_c1_f, hse_f⟩
  have hkc_a1 : T.k22Count (T.a + 1) = 0 := by
    refine (T.k22Count_eq_zero_iff (T.a + 1)).2 fun j ↦ ?_
    by_cases hj_lt : j < T.nP
    · by_cases h0 : j = 0
      · exact h0 ▸ (hT.k22_zero_at_zero hmax (T.a + 1)).2
      · by_cases hp : j = p
        · exact hp ▸ (T.k22_symm (T.a + 1) p).trans hkp_a1
        · by_cases hab' : j = T.a ∨ j = T.a + 1 ∨ j = T.b
          · exact T.k22_clean _ _ (Or.inl (by omega))
          · by_cases hc1 : E.t = 1 ∧ j = E.c - 1
            · obtain ⟨ht1, rfl⟩ := hc1
              obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
              have hspec := E.ht1_spec sq hsq
              have hM1_q : T.pSet (E.c - 1) ∪ T.singSet sq ∈ colorPartition T.toGraph E.q := by
                rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp)
              have hPa1_q1 : T.pSet (T.a + 1) ∈ colorPartition T.toGraph (E.q - 1) := by
                rw [E.partition_q_pred]
                exact mem_union_left _ <| mem_union_right _ <| mem_image.2 ⟨T.a + 1,
                  mem_filter.2 ⟨mem_range.2 (by omega), Or.inr ⟨by omega, by omega⟩⟩, rfl⟩
              have heP := eq_of_isBalancedWrt_of_subsets (isBalancedWrt_of_mem_succ
                (show T.pSet (E.c - 1) ∪ T.singSet sq ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
                  rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hPa1_q1)
                subset_union_left subset_union_right
                (T.classDeg_pSet_k22 ha2 hab (i := E.c - 1) (j := T.a + 1)
                  (by omega) (by omega) (by omega) (by omega) (by omega))
                (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) sq).2
              rw [(ht1_props ht1 sq hsq).1] at heP
              have hf : T.k22 (E.c - 1) (T.a + 1) = false := by
                cases b : T.k22 (E.c - 1) (T.a + 1) <;> simp [b] at heP ⊢
              exact (T.k22_symm _ _).trans hf
            · -- Otherwise `j` lies in some `T.c6 E.d E.c h` with `0 ≤ h < E.lp`:
              have hlp_pos : 0 < E.lp := by have := E.ht; omega
              have hj_c6 : ∃ h < E.lp,
                  j = E.d - 1 - h ∨ j = E.c + h ∨ j = T.nP - 1 - h := by
                have := E.ht
                by_cases h1 : j < E.d
                · exact ⟨E.d - 1 - j, by omega, Or.inl (by omega)⟩
                · by_cases h2 : j < T.a
                  · exact ⟨j - E.c, by omega, Or.inr (Or.inl (by omega))⟩
                  · exact ⟨T.nP - 1 - j, by omega, Or.inr (Or.inr (by omega))⟩
              obtain ⟨h, hh_lt, hcase⟩ := hj_c6
              obtain ⟨k1, k2, k3⟩ := E.k22_c6_eq_false hmax hh_lt (j := T.a + 1) (by omega)
              rcases hcase with rfl | rfl | rfl
              · exact (T.k22_symm _ _).trans k1
              · exact (T.k22_symm _ _).trans k2
              · exact (T.k22_symm _ _).trans k3
    · simp [LRTemplate.k22_eq_dite, hj_lt]
  -- `classDeg D₀ (E.chainClass 0) = some 2`:
  have hdisj_p_c4 : Disjoint (T.pSet p) (T.c4 0) :=
    disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
  have gD0_ch0 : classDeg T.toGraph D₀ (E.chainClass 0) = some 2 := by
    refine classDeg_union_left ?_ ?_
    · rw [hchain0]
      have g1 := T.classDeg_pSet_k22 ha2 hab (i := T.a + 1) (j := p)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [T.k22_symm, hkp_a1, Bool.toNat_false, mul_zero] at g1
      have h := classDeg_union_right hdisj_p_c4 g1
        (classDeg_union_right (T.pSet_disjoint (by omega))
          (T.classDeg_pSet_consec ha2 hab (i := T.a + 1) (j :=
            T.a) (by omega) (by omega) (Or.inr rfl))
          (T.classDeg_pSet_consec ha2 hab (i := T.a + 1) (j :=
            T.b) (by omega) (by omega) (Or.inl (by omega))))
      simpa [LRTemplate.c4_eq_union] using h
    · rw [hchain0]
      simpa [LRTemplate.c4_eq_union, hsp_s0_p, hsp_s0_a,
        hsp_s0_b] using classDeg_union_right hdisj_p_c4
        (T.classDeg_pSet_singSet ha2 hab (i := p) (by omega) s₀).2
        (classDeg_union_right (T.pSet_disjoint (by omega))
          (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s₀).2
          (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s₀).2)
  -- `D₀` has zero edges to `E.chainClass k` (`1 ≤ k ≤ E.lp + E.t`):
  have gD0_ch_zero : ∀ k, 1 ≤ k → k ≤ E.lp + E.t →
      classDeg T.toGraph D₀ (E.chainClass k) = some 0 := fun k hk1 hkle ↦ by
    by_cases hkl : k ≤ E.lp
    · have hch_eq : E.chainClass k = T.c6 E.d E.c (E.lp - k) := by
        simp [StandardEndData.chainClass_eq_ite, hkl]
      rw [hch_eq]; simp only [LRTemplate.c6_eq_union]
      have d1 : Disjoint (T.pSet (E.d - 1 - (E.lp - k)))
          (T.pSet (E.c + (E.lp - k)) ∪ T.pSet (T.nP - 1 - (E.lp - k))) :=
        disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
      have hsp_f : T.sp s₀ (E.d - 1 - (E.lp - k)) = false ∧
          T.sp s₀ (E.c + (E.lp - k)) = false ∧ T.sp s₀ (T.nP - 1 - (E.lp - k)) = false :=
        E.sp_c6_eq_false hmax (by omega) s₀ hs0_nq
      refine classDeg_union_left ?_ ?_
      · have k1 := (T.k22Count_eq_zero_iff (T.a + 1)).1 hkc_a1 (E.d - 1 - (E.lp - k))
        have k2 := (T.k22Count_eq_zero_iff (T.a + 1)).1 hkc_a1 (E.c + (E.lp - k))
        have k3 := (T.k22Count_eq_zero_iff (T.a + 1)).1 hkc_a1 (T.nP - 1 - (E.lp - k))
        simpa [k1, k2, k3] using classDeg_union_right d1
          (T.classDeg_pSet_k22 ha2 hab (i := T.a + 1) (j := E.d - 1 - (E.lp - k))
            (by omega) (by omega) (by omega) (by omega) (by omega))
          (classDeg_union_right (T.pSet_disjoint (by omega))
            (T.classDeg_pSet_k22 ha2 hab (i := T.a + 1) (j := E.c + (E.lp - k))
              (by omega) (by omega) (by omega) (by omega) (by omega))
            (T.classDeg_pSet_k22 ha2 hab (i := T.a + 1) (j := T.nP - 1 - (E.lp - k))
              (by omega) (by omega) (by omega) (by omega) (by omega)))
      · simpa [hsp_f.1, hsp_f.2.1, hsp_f.2.2] using classDeg_union_right d1
          (T.classDeg_pSet_singSet ha2 hab (i := E.d - 1 - (E.lp - k)) (by omega) s₀).2
          (classDeg_union_right (T.pSet_disjoint (by omega))
            (T.classDeg_pSet_singSet ha2 hab (i := E.c + (E.lp - k)) (by omega) s₀).2
            (T.classDeg_pSet_singSet ha2 hab (i := T.nP - 1 - (E.lp - k)) (by omega) s₀).2)
    · have ht1 : E.t = 1 := by have := E.ht; omega
      obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
      obtain ⟨hsq_a1, hs0_c1, hse_sq0⟩ := ht1_props ht1 sq hsq
      have hch_eq : E.chainClass k = T.pSet (E.c - 1) ∪ T.singSet sq := by
        simp [StandardEndData.chainClass_eq_ite, show ¬ k ≤ E.lp by omega, hsq]
      rw [hch_eq]
      refine classDeg_union_left ?_ ?_
      · have k1 := (T.k22Count_eq_zero_iff (T.a + 1)).1 hkc_a1 (E.c - 1)
        simpa [k1, hsq_a1] using classDeg_union_right (T.pSet_disjoint_singSet _ _)
          (T.classDeg_pSet_k22 ha2 hab (i := T.a + 1) (j := E.c - 1)
            (by omega) (by omega) (by omega) (by omega) (by omega))
          (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) sq).1
      · simpa [hs0_c1, (T.singEdge_symm s₀ sq).trans hse_sq0] using
          classDeg_union_right (T.pSet_disjoint_singSet _ _)
            (T.classDeg_pSet_singSet ha2 hab (i := E.c - 1) (by omega) s₀).2
            (T.classDeg_singSet_singSet ha2 hab s₀ sq)
  -- Check `j₀ - 1` partition and rule out `T.pSet 0` being unbalanced wrt `D₀` (also forcing `sp s₀
  -- 0 = false`!):
  have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, _, hCr_j1, hπ_j1⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj1_lt (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0)
  rw [Nat.add_sub_cancel, show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] at hπ_j1
  have hCr_j1' : splitClass hT.isLR (j₀ - 1) hj1_lt = D₀ := by convert hCr_j1 using 2; omega
  have hsp_s0_0 : E.d = T.ell + 2 → T.sp s₀ 0 = false := fun hd2 ↦ by
    cases b0 : T.sp s₀ 0
    · rfl
    · exfalso
      have hp1 : p = 1 := by dsimp [p]; omega
      obtain ⟨hdeg_s0, hsp_s0_o, hse_s0⟩ :=
        hT.sing_full_of_two_pairs hmax (by decide : (0 : ℕ) ≠ 1) b0 (hp1 ▸ hsp_s0_p)
      have hP0_j1 : T.pSet 0 ∈ colorPartition T.toGraph (j₀ - 1) := by
        have hP0_j0 : T.pSet 0 ∈ colorPartition T.toGraph j₀ := by
          rw [hπ_j0]; exact mem_union_left _ <| mem_union_right _ <| mem_image.2 ⟨0,
            mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩, rfl⟩
        rw [hπ_j1]
        refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hP0_j0⟩⟩)
        · have hc := congrArg Finset.card e; rw [T.card_pSet (by omega),
          T.card_singSet] at hc; omega
        · obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
          exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 0 ≠ T.a + 1)) hx0 (e ▸ hx0)
      have gPa1_P0 : classDeg T.toGraph (T.pSet (T.a + 1)) (T.pSet 0) = some 0 := by
        simpa [(hT.k22_zero_at_zero hmax (T.a + 1)).2] using
          T.classDeg_pSet_k22 ha2 hab (i := T.a + 1) (j := 0)
            (by omega) (by omega) (by omega) (by omega) (by omega)
      have gs0_P0 : classDeg T.toGraph (T.singSet s₀) (T.pSet 0) = some 2 := by
        simpa [b0] using (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s₀).2
      have hu_P0 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 1) hj1_lt) (T.pSet 0) := by
        rw [hCr_j1']
        exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gPa1_P0 gs0_P0
          (by decide)
      obtain ⟨B₁, hB1m, hB1ne, huB1, hsp_j1, _, _⟩ :=
        exists_splitPair_partner hT.isLR (by omega : 0 < j₀ - 1) hj1_lt hP0_j1 hu_P0
      have gs0_B1 : classDeg T.toGraph (T.singSet s₀) B₁ = some 0 := by
        rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left]; congr 1
        have hd4 : degInto T.toGraph (T.pSet 0 ∪ E.chainClass 0) (.inr s₀) =
            T.toGraph.degree (.inr s₀) := by
          have hp1' : E.d - 1 - T.ell = 1 := by omega
          have hdisj0 : Disjoint (T.pSet 0) (E.chainClass 0) := by
            rw [hchain0, hp1', LRTemplate.c4_eq_union]
            exact disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
              disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩
          rw [degInto_union hdisj0,
            (classDeg_eq_some_iff.1 gs0_P0).2 (.inr s₀) (mem_singleton_self _),
            (classDeg_eq_some_iff.1 gD0_ch0).2 (.inr s₀) (mem_union_right _ (mem_singleton_self _)),
              hdeg_s0]
        have hch0_j1 : E.chainClass 0 ∈ colorPartition T.toGraph (j₀ - 1) := by
          rw [hπ_j1]
          refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_,
            hch_mem_j0 0 (Nat.zero_le _)⟩⟩)
          · have hc := congrArg Finset.card e; have h3 := E.card_chainClass_ge_three (m :=
            0) (Nat.zero_le _)
            rw [T.card_singSet] at hc; omega
          · have hc := congrArg Finset.card e; have h3 := E.card_chainClass_ge_three (m :=
            0) (Nat.zero_le _)
            rw [T.card_pSet (by omega)] at hc; omega
        have hB1_ne_ch0 : B₁ ≠ E.chainClass 0 := fun e ↦
          not_isBalancedWrt_of_isUnbalancedWrt (hCr_j1' ▸ e ▸ huB1)
            (isBalancedWrt_of_classDeg_some gD0_ch0)
        exact (adj_mem_and_degInto_zero_of_degInto_eq_degree hd4).2 B₁
          (disjoint_union_left.2 ⟨disjoint_of_mem_colorPartition hP0_j1 hB1m hB1ne.symm,
            disjoint_of_mem_colorPartition hch0_j1 hB1m hB1_ne_ch0.symm⟩)
      have hj1_eq : (j₀ - 1) + 1 = j₀ := by dsimp [j₀]; omega
      obtain ⟨_, dP, fdP⟩ := isBalancedWrt_iff.1
        (isBalancedWrt_of_mem_succ (by simpa [hj1_eq] using hsp_j0.mem_left) hB1m)
      have gPa1_B1 : classDeg T.toGraph (T.pSet (T.a + 1)) B₁ = some dP :=
        classDeg_eq_some_iff.2 ⟨T.pSet_nonempty (by omega), fdP⟩
      have heq := (equal_opposite_deg_diff hT.isLR (by omega : 0 < j₀ - 1) hj1_lt hsp_j1
        (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0)
        gPa1_P0 gPa1_B1 gs0_P0 gs0_B1).1
      -- `dP = 2`! Check every `B₁ ∈ colorPartition (j₀ - 1)` — IMPOSSIBLE!
      have hdP2 : dP = 2 := by omega
      rw [hπ_j1] at hB1m
      rcases mem_insert.1 hB1m with rfl | hBe
      · -- `B₁ = D₀`: `P_{a+1}` has `intr (a+1) + sp s₀ (a+1) ≤ 1` (`sp s₀ (a+1) = false`), `< 2`!
        obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a + 1) (by omega)
        have hle1 : degInto T.toGraph D₀ x ≤ 1 := by
          rw [degInto_union (T.pSet_disjoint_singSet _ _),
            (classDeg_eq_some_iff.1 (T.classDeg_pSet_self ha2 hab (i :=
              T.a + 1) (by omega))).2 x hx,
            (classDeg_eq_some_iff.1
              (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s₀).1).2 x hx,
            hsp_s0_o (T.a + 1) (by omega) (by omega)]
          cases T.intr (T.a + 1) <;> decide
        dsimp only [D₀] at hle1; have := fdP x hx; omega
      · have hB0 := (mem_erase.1 (mem_erase.1 hBe).2).2
        rw [hπ_j0] at hB0
        simp only [mem_union] at hB0
        rcases hB0 with ((hSing | hCh) | hP) | hMt
        · obtain ⟨s, _, rfl⟩ := mem_image.1 hSing
          obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a + 1) (by omega)
          have := degInto_le_card (G := T.toGraph) (T.singSet s) x
          rw [T.card_singSet, fdP x hx] at this; omega
        · obtain ⟨k, hk, rfl⟩ := mem_image.1 hCh; rw [mem_Iic] at hk
          by_cases hk0 : k = 0
          · exact not_isBalancedWrt_of_isUnbalancedWrt (hCr_j1' ▸ hk0 ▸ huB1)
              (isBalancedWrt_of_classDeg_some gD0_ch0)
          · exact not_isBalancedWrt_of_isUnbalancedWrt (hCr_j1' ▸ huB1)
              (isBalancedWrt_of_classDeg_some (gD0_ch_zero k (by omega) (by omega)))
        · obtain ⟨i, hi_f, rfl⟩ := mem_image.1 hP
          obtain ⟨hi_lt, hcond⟩ := mem_filter.1 hi_f; rw [mem_range] at hi_lt
          rcases hcond with hi0 | ⟨hia, hib⟩
          · exact hB1ne (show i = 0 by omega ▸ rfl)
          · exact (mem_erase.1 (mem_erase.1 hBe).2).1 (show i = T.a + 1 by omega ▸ rfl)
        · simp only [StandardEndData.mt_eq_cases] at hMt
          cases hsq : E.singQ with
          | none => simp [hsq] at hMt
          | some sq =>
            simp only [hsq, mem_singleton] at hMt; subst hMt
            have ht1 : E.t = 1 := (E.ht1_spec sq hsq).1
            have hm_eq : E.chainClass (E.lp + 1) = T.pSet (E.c - 1) ∪ T.singSet sq := by
              simp [StandardEndData.chainClass_eq_ite, show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq]
            exact not_isBalancedWrt_of_isUnbalancedWrt (hCr_j1' ▸ huB1)
              (isBalancedWrt_of_classDeg_some (hm_eq ▸ gD0_ch_zero (E.lp +
                1) (by omega) (by omega)))
  -- Classify all classes `C ∈ colorPartition (j₀ - 1)` unbalanced wrt `D₀`:
  have hunb_cls : ∀ C ∈ colorPartition T.toGraph (j₀ - 1),
      IsUnbalancedWrt T.toGraph D₀ C →
      C = D₀ ∨ ∃ s : Fin T.nS, s ≠ s₀ ∧ E.singQ ≠ some s ∧ C = T.singSet s := by
    intro C hC huC
    rw [hπ_j1] at hC
    rcases mem_insert.1 hC with rfl | hCe
    · exact Or.inl rfl
    · have hC0 := (mem_erase.1 (mem_erase.1 hCe).2).2
      rw [hπ_j0] at hC0
      simp only [mem_union] at hC0
      rcases hC0 with ((hSing | hCh) | hP) | hMt
      · obtain ⟨s, hs_f, rfl⟩ := mem_image.1 hSing
        have hnq : E.singQ ≠ some s := (mem_filter.1 hs_f).2
        have hns0 : s ≠ s₀ := fun e ↦ (mem_erase.1 hCe).1 (e ▸ rfl)
        exact Or.inr ⟨s, hns0, hnq, rfl⟩
      · exfalso
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hCh; rw [mem_Iic] at hk
        by_cases hk0 : k = 0
        · exact not_isBalancedWrt_of_isUnbalancedWrt (hk0 ▸ huC)
            (isBalancedWrt_of_classDeg_some gD0_ch0)
        · exact not_isBalancedWrt_of_isUnbalancedWrt huC
            (isBalancedWrt_of_classDeg_some (gD0_ch_zero k (by omega) (by omega)))
      · exfalso
        obtain ⟨i, hi_f, rfl⟩ := mem_image.1 hP
        obtain ⟨hi_lt, hcond⟩ := mem_filter.1 hi_f; rw [mem_range] at hi_lt
        rcases hcond with hi0 | ⟨hia, hib⟩
        · have hd2 : E.d = T.ell + 2 := by omega
          have hi_eq : i = 0 := by omega
          subst hi_eq
          have g0 : classDeg T.toGraph D₀ (T.pSet 0) = some 0 := by
            refine classDeg_union_left ?_ ?_
            · simpa [(hT.k22_zero_at_zero hmax (T.a + 1)).2] using
                T.classDeg_pSet_k22 ha2 hab (i := T.a + 1) (j := 0)
                  (by omega) (by omega) (by omega) (by omega) (by omega)
            · simpa [hsp_s0_0 hd2] using
                (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s₀).2
          exact not_isBalancedWrt_of_isUnbalancedWrt huC (isBalancedWrt_of_classDeg_some g0)
        · exact (mem_erase.1 (mem_erase.1 hCe).2).1 ((show i = T.a + 1 by omega) ▸ rfl)
      · exfalso
        simp only [StandardEndData.mt_eq_cases] at hMt
        cases hsq : E.singQ with
        | none => simp [hsq] at hMt
        | some sq =>
          simp only [hsq, mem_singleton] at hMt; subst hMt
          have ht1 : E.t = 1 := (E.ht1_spec sq hsq).1
          have hm_eq : E.chainClass (E.lp + 1) = T.pSet (E.c - 1) ∪ T.singSet sq := by
            simp [StandardEndData.chainClass_eq_ite, show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq]
          exact not_isBalancedWrt_of_isUnbalancedWrt huC
            (isBalancedWrt_of_classDeg_some (hm_eq ▸ gD0_ch_zero (E.lp + 1) (by omega) (by omega)))
  -- Finally prove `deg(D₀) ∈ {3, 4}` (since `deg = 2` would make `D₀` balanced wrt all classes in
  -- `{D₀} ∪ sing`):
  have hdeg_D0_34 : ∀ x ∈ D₀, T.toGraph.degree x = 3 ∨ T.toGraph.degree x = 4 := by
    obtain ⟨x₀, hx₀⟩ := T.pSet_nonempty (m := T.a + 1) (by omega)
    have hge2 : 2 ≤ T.toGraph.degree x₀ := by
      have := (classDeg_eq_some_iff.1 gD0_ch0).2 x₀ (mem_union_left _ hx₀)
      have := degInto_le_degree (G := T.toGraph) (E.chainClass 0) x₀; omega
    have hne2 : T.toGraph.degree x₀ ≠ 2 := fun hd2 ↦ by
      have hbal_all : ∀ C ∈ colorPartition T.toGraph (j₀ - 1), IsBalancedWrt T.toGraph D₀ C := by
        intro C hC
        by_contra hnb
        have huC := (isBalancedWrt_or_isUnbalancedWrt
          ⟨x₀, mem_union_left _ hx₀⟩ C).resolve_left hnb
        have hD0_2 : ∀ v ∈ D₀, degInto T.toGraph (E.chainClass 0) v = T.toGraph.degree v :=
          fun v hv ↦
          ((classDeg_eq_some_iff.1 gD0_ch0).2 v hv).trans
            ((hsame_D0 v hv x₀ (mem_union_left _ hx₀)).trans hd2).symm
        have hch0_j1 : E.chainClass 0 ∈ colorPartition T.toGraph (j₀ - 1) := by
          rw [hπ_j1]
          refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_,
            hch_mem_j0 0 (Nat.zero_le _)⟩⟩)
          · have hc := congrArg Finset.card e; have h3 := E.card_chainClass_ge_three (m :=
            0) (Nat.zero_le _)
            rw [T.card_singSet] at hc; omega
          · have hc := congrArg Finset.card e; have h3 := E.card_chainClass_ge_three (m :=
            0) (Nat.zero_le _)
            rw [T.card_pSet (by omega)] at hc; omega
        have hne_ch0 : C ≠ E.chainClass 0 := fun e ↦
          not_isBalancedWrt_of_isUnbalancedWrt (e ▸ huC) (isBalancedWrt_of_classDeg_some gD0_ch0)
        exact not_isBalancedWrt_of_isUnbalancedWrt huC
          (isBalancedWrt_iff.2 ⟨⟨x₀, mem_union_left _ hx₀⟩, 0, fun v hv ↦
            (adj_mem_and_degInto_zero_of_degInto_eq_degree (hD0_2 v hv)).2 C
              (disjoint_of_mem_colorPartition hch0_j1 hC (Ne.symm hne_ch0))⟩)
      have hD0_j1 : D₀ ∈ colorPartition T.toGraph (j₀ - 1) :=
        hCr_j1' ▸ (splitClass_spec hT.isLR hj1_lt).1
      have hunb := ((lem_work_backwards hT.isLR hT.hcard_gt1 hj1_lt).1 D₀ hD0_j1).2 hCr_j1'.symm
      exact (notMem_colorPartition_succ_iff hD0_j1).2 hunb
        ((mem_colorPartition_succ_iff hD0_j1).2 hbal_all)
    have hle4 := hmax x₀
    exact fun x hx ↦ by
      have := hsame_D0 x hx x₀ (mem_union_left _ hx₀); omega
  exact ⟨hj0_ge2, hs0_nq, hkc_a1, hsp_s0_p, hsp_s0_a, hsp_s0_b, hsp_other_ch0,
    hsp_s0_0, ht1_props, hsame_D0, hdeg_D0_34, gD0_ch0, hunb_cls⟩

include hmax in
/-- Helper for **Lemma 5.11**: when `E.d = T.ell + 2`, `T.b = T.a + 2`, `U = P_0 ∪ E.chainClass 0`
has uniform degree `4`, `D_all` (`deg = 4`, containing `P_{a+1}`) has `degInto D_all = 1` on `U`
and `degInto (U ∪ D_all) = 4` on `D_all`, and `U` splits with `E.chainClass 1` when `0 < E.lp + E.t`
(with `P_i ⊆ U ∪ D_all ∪ E.chainClass 1` when `E.lp = 0, E.t = 1`), we reach a contradiction
(`4`-regular closed set or `3` unbalanced classes). -/
theorem StandardEndData.not_Pa1_deg4_chain_end (hd2 : E.d = T.ell + 2) (hb2 : T.b = T.a + 2)
    {r : ℕ} (hr1 : 1 ≤ r) (hr_lt : r + 1 < Fintype.card (LRVertex T))
    {U D_all D_part : Finset (LRVertex T)}
    (hU_eq : U = E.chainClass 0 ∪ T.pSet 0)
    (hD_sub : D_part ⊆ D_all) (hPa1_sub : T.pSet (T.a + 1) ⊆ D_all)
    (hU_deg4 : ∀ x ∈ U, T.toGraph.degree x = 4)
    (hD_deg4 : ∀ x ∈ D_all, T.toGraph.degree x = 4)
    (hD_cl : ∀ x ∈ D_all, degInto T.toGraph (U ∪ D_all) x = 4)
    (hD_no_sq : ∀ sq : Fin T.nS, E.singQ = some sq → (.inr sq : LRVertex T) ∉ D_all)
    (hD_sing_no_sq : ∀ sq : Fin T.nS, E.singQ = some sq → ∀ s : Fin T.nS,
      (.inr s : LRVertex T) ∈ D_all → T.singEdge sq s = false)
    (hU_Dpart : classDeg T.toGraph U D_part = some 1)
    (_hU_Dall : ∀ x ∈ U, degInto T.toGraph D_all x = 1)
    (hDpart_mem : D_part ∈ colorPartition T.toGraph r)
    (_hDpart_ne_U : ∀ Y, D_part ≠ U ∪ Y)
    (hU_cl_step : ∀ x ∈ U,
      degInto T.toGraph (U ∪ D_all ∪ if 0 < E.lp + E.t then E.chainClass 1 else ∅) x = 4)
    (hsp_pos : 0 < E.lp + E.t → IsSplitPair T.toGraph (r + 1) U (E.chainClass 1))
    (hsing_mem : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∉ D_all → E.singQ ≠ some s →
      T.singSet s ∈ colorPartition T.toGraph r) :
    False := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, _, hchain0, _, _, _⟩ := E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  by_cases hK : E.lp + E.t = 0
  · exact not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
      ((T.pSet_nonempty (m :=
        0) (by omega)).mono (hU_eq ▸ subset_union_right.trans subset_union_left))
      (S := U ∪ D_all) (d := 4) fun v hv ↦ by
        rcases mem_union.1 hv with hU | hD
        · exact ⟨by simpa [hK] using hU_cl_step v hU, hU_deg4 v hU⟩
        · exact ⟨hD_cl v hD, hD_deg4 v hD⟩
  · have hK_pos : 0 < E.lp + E.t := by omega
    have hsp := hsp_pos hK_pos
    obtain ⟨hUm, hch1m, hdisj_U1, hCr, hπr⟩ := splitClass_eq_union_of_isSplitPair hT.isLR hr_lt hsp
    have hCr_r : splitClass hT.isLR r hr_lt = U ∪ E.chainClass 1 := by convert hCr using 2; omega
    have hU_no_sing : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∉ U := fun s hm ↦ by
      rw [hU_eq] at hm
      rcases mem_union.1 hm with hc | hp0
      · rw [hchain0] at hc
        have hnp : ∀ m, (.inr s : LRVertex T) ∉ T.pSet m := fun m hm' ↦ by
          simp only [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at hm'
          split_ifs at hm' <;> simp at hm'
        simp only [LRTemplate.c4_eq_union, mem_union, hnp, or_self] at hc
      · simp only [LRTemplate.pSet_eq_dite,
        LRTemplate.pairSet_eq_pair] at hp0; split_ifs at hp0 <;> simp at hp0
    have hU1_ne_univ : U ∪ E.chainClass 1 ≠ univ := fun e ↦ by
      obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a + 1) (by omega)
      have hm : x ∈ U ∪ E.chainClass 1 := e ▸ mem_univ x
      rcases mem_union.1 hm with hU | h1
      · rw [hU_eq] at hU
        rcases mem_union.1 hU with hc | hp0
        · rw [hchain0] at hc
          rcases mem_union.1 hc with h1' | hc4
          · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : T.a + 1 ≠
            E.d - 1 - T.ell)) hx h1'
          · rcases mem_union.1 hc4 with ha' | hb'
            · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : T.a + 1 ≠ T.a)) hx ha'
            · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : T.a + 1 ≠ T.b)) hx hb'
        · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : T.a + 1 ≠ 0)) hx hp0
      · simp only [StandardEndData.chainClass_eq_ite] at h1; split_ifs at h1 with h1l
        · rcases mem_union.1 h1 with hp1 | h23
          · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega)) hx hp1
          · rcases mem_union.1 h23 with hp2 | hp3
            · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega)) hx hp2
            · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega)) hx hp3
        · cases hsq : E.singQ with
          | none => simp [hsq] at h1
          | some sq =>
            simp only [hsq, mem_union] at h1
            rcases h1 with hp | hs
            · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega)) hx hp
            · obtain ⟨β, rfl⟩ :=
              (T.mem_pSet_iff (by omega)).1 hx; simp [LRTemplate.singSet_eq_singleton] at hs
    have hdeg_ch1 : ∀ y ∈ E.chainClass 1, T.toGraph.degree y = 4 := by
      rcases isSplitPair_dichotomy hT.isLR (by omega) hr_lt hsp with ⟨_, hu, _⟩ | ⟨_, _, hsame⟩
      · exact absurd hu hU1_ne_univ
      · obtain ⟨u₀, hu₀⟩ := nonempty_of_mem_colorPartition hUm
        exact fun y hy ↦
          (hsame y (mem_union_right _ hy) u₀ (mem_union_left _ hu₀)).trans (hU_deg4 u₀ hu₀)
    rcases E.chainClass1_deg4_cases hmax hK_pos hdeg_ch1 with
      ⟨hlp0, ht1⟩ | ⟨hlp1, ht1, sq, hsq, hsp_sqc, _, _, _, hdeg_M1⟩
    · -- **`E.lp = 0, E.t = 1`**: `E.chainClass 1 = M_1 = P_2 ∪ {sq}` (`nP = 6, a = 3, b = 5`)!
      obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
      have hspec := E.ht1_spec sq hsq
      let M1 := T.pSet (E.c - 1) ∪ T.singSet sq
      have hch1_eq : E.chainClass 1 = M1 := by
        simp [StandardEndData.chainClass_eq_ite, hlp0, hsq, M1]
      rw [hch1_eq] at hdeg_ch1 hCr_r hU_cl_step
      have hch0_eq : T.c6 E.d E.c 0 = E.chainClass 0 := by
        simp [StandardEndData.chainClass_eq_ite, hlp0]
      cases hsp_sqc : T.sp sq E.c
      · -- Layout 1A (`sp sq c = false, sp sq (nP - 1) = true`):
        have hsp_sqn : T.sp sq (T.nP - 1) = true := by
          have := hspec.2.2.2.2.2.1; rw [hsp_sqc] at this; exact this
        have hM1_bal_sing : ∀ s : Fin T.nS, s ≠ sq → T.sp s (E.c - 1) = T.singEdge sq s :=
          fun s hne ↦ by
          have hM1_q : M1 ∈ colorPartition T.toGraph E.q := by
            rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp [M1])
          have hs_q1 : T.singSet s ∈ colorPartition T.toGraph (E.q - 1) := by
            rw [E.partition_q_pred]
            exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
              mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s,
                fun e ↦ hne (Option.some.inj (hsq.symm.trans e)).symm⟩, rfl⟩
          have he := eq_of_isBalancedWrt_of_subsets (isBalancedWrt_of_mem_succ
            (show M1 ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
              rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hs_q1)
            subset_union_left subset_union_right
            (T.classDeg_pSet_singSet ha2 hab (i := E.c - 1) (by omega) s).1
            (T.classDeg_singSet_singSet ha2 hab sq s)
          cases b1 : T.sp s (E.c - 1) <;> cases b2 : T.singEdge sq s <;> simp [b1, b2] at he ⊢
        have hsp_sq_o : ∀ i < T.nP, i ≠ E.c - 1 → i ≠ T.nP - 1 → T.sp sq i = false :=
          fun i hi hn1 hnn ↦ by
          have : i = 0 ∨ i = 1 ∨ i = E.c ∨ i = T.a + 1 := by omega
          rcases this with rfl | rfl | rfl | rfl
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
          · have := hspec.2.2.2.2.2.2.1; rw [show E.d - 1 = 1 by omega, hsp_sqc] at this; exact this
          · exact hsp_sqc
          · cases b : T.sp sq (T.a + 1)
            · rfl
            · exfalso
              have hM1_q : M1 ∈ colorPartition T.toGraph E.q := by
                rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp [M1])
              have hPa1_q1 : T.pSet (T.a + 1) ∈ colorPartition T.toGraph (E.q - 1) := by
                rw [E.partition_q_pred]
                exact mem_union_left _ <| mem_union_right _ <| mem_image.2 ⟨T.a + 1,
                  mem_filter.2 ⟨mem_range.2 (by omega), Or.inr ⟨by omega, by omega⟩⟩, rfl⟩
              have he := eq_of_isBalancedWrt_of_subsets (isBalancedWrt_of_mem_succ
                (show M1 ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
                  rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hPa1_q1)
                subset_union_left subset_union_right
                (T.classDeg_pSet_k22 ha2 hab (i := E.c - 1) (j := T.a + 1)
                  (by omega) (by omega) (by omega) (by omega) (by omega))
                (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) sq).2
              have hk_t : T.k22 (E.c - 1) (T.a + 1) = true := by
                cases c : T.k22 (E.c - 1) (T.a + 1) <;> simp [c, b] at he ⊢
              have := (hT.interior_of_k22_eq_true hmax (by omega) (by omega)
                ((T.k22_symm (T.a + 1) (E.c - 1)).trans hk_t)).2.1 sq
              rw [b] at this; cases this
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
          have ht_ok : ∀ t, T.singEdge sq t = true → t ≠ sq ∧ (.inr t : LRVertex T) ∉ D_all :=
            fun t hse ↦
            ⟨fun e ↦ (by rw [e, T.singEdge_irrefl] at hse; cases hse),
             fun hm ↦ by rw [hD_sing_no_sq sq hsq t hm] at hse; cases hse⟩
          have ht_mem : ∀ t, T.singEdge sq t = true → T.singSet t ∈ colorPartition T.toGraph r :=
            fun t hse ↦
            hsing_mem t (ht_ok t hse).2
              (fun e ↦ (ht_ok t hse).1 (Option.some.inj (hsq.symm.trans e)).symm)
          obtain ⟨u₀, hu₀⟩ := nonempty_of_mem_colorPartition hUm
          have hsq_M1 : (.inr sq : LRVertex T) ∈ M1 := mem_union_right _ (mem_singleton_self _)
          have hu_Dpart : IsUnbalancedWrt T.toGraph (splitClass hT.isLR r hr_lt) D_part := by
            rw [hCr_r, isUnbalancedWrt_iff]
            refine ⟨u₀, mem_union_left _ hu₀, .inr sq, mem_union_right _ hsq_M1, ?_⟩
            rw [(classDeg_eq_some_iff.1 hU_Dpart).2 u₀ hu₀]
            have h0 : degInto T.toGraph D_part (.inr sq) = 0 := by
              refine (degInto_eq_zero_iff).2 fun w hw hadj ↦ ?_
              have hwD := hD_sub hw
              have hcl := (adj_mem_and_degInto_zero_of_degInto_eq_degree
                ((hD_cl w hwD).trans (hD_deg4 w hwD).symm)).1 (.inr sq) hadj.symm
              rcases mem_union.1 hcl with hU | hD'
              · exact hU_no_sing sq hU
              · exact hD_no_sq sq hsq hD'
            omega
          have hu_t : ∀ t, T.singEdge sq t = true →
              IsUnbalancedWrt T.toGraph (splitClass hT.isLR r hr_lt) (T.singSet t) := fun t hse ↦ by
            rw [hCr_r, isUnbalancedWrt_iff]
            refine ⟨u₀, mem_union_left _ hu₀, .inr sq, mem_union_right _ hsq_M1, ?_⟩
            have hu0_0 : degInto T.toGraph (T.singSet t) u₀ = 0 := by
              have hcl := hU_cl_step u₀ hu₀
              simp only [hK_pos, ↓reduceIte] at hcl
              exact (adj_mem_and_degInto_zero_of_degInto_eq_degree
                (hcl.trans (hU_deg4 u₀ hu₀).symm)).2 (T.singSet t)
                (disjoint_singleton_right.2 fun hm ↦ by
                  rcases mem_union.1 hm with hUD | hM
                  · rcases mem_union.1 hUD with hU | hD
                    · exact hU_no_sing t hU
                    · exact (ht_ok t hse).2 hD
                  · rcases mem_union.1 hM with hp | hs
                    · simp [LRTemplate.pSet_eq_dite,
                      LRTemplate.pairSet_eq_pair] at hp; split_ifs at hp <;> simp at hp
                    · exact (ht_ok t hse).1 (Sum.inr.inj (mem_singleton.1 hs)))
            have hsq_1 : degInto T.toGraph (T.singSet t) (.inr sq) = 1 := by
              simpa [hse] using (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab sq t)).2
                (.inr sq) (mem_singleton_self _)
            omega
          exact not_three_unbalanced hT.isLR (by omega) hr_lt hDpart_mem
            (ht_mem t₁ hse1) (ht_mem t₂ hse2)
            (fun e ↦ (ht_ok t₁ hse1).2 (hD_sub (e ▸ mem_singleton_self _)))
            (fun e ↦ (ht_ok t₂ hse2).2 (hD_sub (e ▸ mem_singleton_self _)))
            (fun e ↦ ht12 (T.singSet_inj e)) hu_Dpart (hu_t t₁ hse1) (hu_t t₂ hse2)
        · -- `sp sq (c - 1) = true`: `U ∪ D_all ∪ M1` is `4`-regular closed!
          obtain ⟨_, _, hse_sq0⟩ := hT.sing_full_of_two_pairs hmax (by omega : E.c - 1 ≠ T.nP - 1)
            hsp1 hsp_sqn
          have hspc_c1 : T.spCount (E.c - 1) = 1 := by
            have f : univ.filter (fun s : Fin T.nS ↦ T.sp s (E.c - 1)) = {sq} :=
              eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp1⟩, fun s hs ↦ by
                by_contra hne; have := (hM1_bal_sing s hne).trans (hse_sq0 s)
                rw [(mem_filter.1 hs).2] at this; cases this⟩
            simp only [LRTemplate.spCount_eq_card]; rw [f, card_singleton]
          let S := U ∪ D_all ∪ M1
          have hM1_cl : ∀ y ∈ M1, degInto T.toGraph S y = 4 := fun y hy ↦ by
            refine (degInto_eq_degree_of_adj_mem fun w hadj ↦ ?_).trans (hdeg_ch1 y hy)
            rcases w with ⟨j, β⟩ | s'
            · have hj : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = E.c - 1 ∨ j.1 = T.a ∨ j.1 = T.a + 1 ∨
              j.1 = T.b := by
                have := j.2; omega
              have hmj : (.inl (j, β) : LRVertex T) ∈ T.pSet j.1 := by
                cases β <;> simp [LRTemplate.pSet_eq_dite, j.2, LRTemplate.pairSet_eq_pair]
              rcases hj with h0 | h1 | h2 | ha' | ha1 | hb'
              · exact mem_union_left _ (mem_union_left _ (hU_eq ▸ mem_union_right _ (h0 ▸ hmj)))
              · exact mem_union_left _ (mem_union_left _ (hU_eq ▸ mem_union_left _
                  (hchain0 ▸ mem_union_left _ ((show j.1 = E.d - 1 - T.ell by omega) ▸ hmj))))
              · exact mem_union_right _ (mem_union_left _ (h2 ▸ hmj))
              · exact mem_union_left _ (mem_union_left _ (hU_eq ▸ mem_union_left _
                  (hchain0 ▸ mem_union_right _ (mem_union_left _ (ha' ▸ hmj)))))
              · exact mem_union_left _ (mem_union_right _ (hPa1_sub (ha1 ▸ hmj)))
              · exact mem_union_left _ (mem_union_left _ (hU_eq ▸ mem_union_left _
                  (hchain0 ▸ mem_union_right _ (mem_union_right _ (hb' ▸ hmj)))))
            · rcases mem_union.1 hy with hp | hs
              · obtain ⟨β, rfl⟩ := (T.mem_pSet_iff (by omega)).1 hp
                rw [T.toGraph_adj_iff ha2 hab] at hadj
                simp only [LRTemplate.adjBool_eq_match] at hadj
                have hsp' : T.sp s' (E.c - 1) = true := by
                  simpa [LRTemplate.sp_eq_dite, show E.c - 1 < T.nP by omega] using hadj
                exact mem_union_right _ (mem_union_right _
                  ((T.eq_of_spCount_eq_one hspc_c1 hsp' hsp1) ▸ mem_singleton_self _))
              · rw [mem_singleton.1 hs, T.toGraph_adj_iff ha2 hab] at hadj
                simp only [LRTemplate.adjBool_eq_match] at hadj; rw [hse_sq0 s'] at hadj; cases hadj
          have hch1_M1 : E.chainClass 1 = M1 := by
            simp [StandardEndData.chainClass_eq_ite, hlp0, hsq, M1]
          exact not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
            ⟨.inr sq, mem_union_right _ (mem_union_right _ (mem_singleton_self _))⟩
            (S := S) (d := 4) fun v hv ↦ by
              rcases mem_union.1 hv with hUD | hM
              · rcases mem_union.1 hUD with hU | hD
                · exact ⟨by simpa [S, hK_pos, hch1_M1] using hU_cl_step v hU, hU_deg4 v hU⟩
                · exact ⟨le_antisymm ((degInto_le_degree _ _).trans (hD_deg4 v hD).le)
                    ((hD_cl v hD).ge.trans (degInto_mono (G := T.toGraph) subset_union_left v)),
                    hD_deg4 v hD⟩
              · exact ⟨hM1_cl v hM, hdeg_ch1 v hM⟩
      · -- Layout 1B (`sp sq c = true`): `M_1` has ALL 4 neighbors inside `E.chainClass 0 ⊆ U`!
        -- So `U ∪ D_all ∪ M_1` is `4`-regular closed!
        have gM1_ch0 : classDeg T.toGraph M1 (E.chainClass 0) = some 4 := by
          have g := hspec.2.2.2.2.2.2.2.2.2.1; rw [hch0_eq] at g
          simpa [M1, hsp_sqc] using g
        have hch1_M1 : E.chainClass 1 = M1 := by
          simp [StandardEndData.chainClass_eq_ite, hlp0, hsq, M1]
        let S := U ∪ D_all ∪ M1
        exact not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
          ⟨.inr sq, mem_union_right _ (mem_union_right _ (mem_singleton_self _))⟩
          (S := S) (d := 4) fun v hv ↦ by
            rcases mem_union.1 hv with hUD | hM
            · rcases mem_union.1 hUD with hU | hD
              · exact ⟨by simpa [S, hK_pos, hch1_M1] using hU_cl_step v hU, hU_deg4 v hU⟩
              · exact ⟨le_antisymm ((degInto_le_degree _ _).trans (hD_deg4 v hD).le)
                  ((hD_cl v hD).ge.trans (degInto_mono (G := T.toGraph) subset_union_left v)),
                  hD_deg4 v hD⟩
            · refine ⟨le_antisymm ((degInto_le_degree _ _).trans (hdeg_ch1 v hM).le) ?_,
              hdeg_ch1 v hM⟩
              exact ((classDeg_eq_some_iff.1 gM1_ch0).2 v hM).ge.trans
                (degInto_mono (G := T.toGraph)
                  ((hU_eq ▸ subset_union_left).trans (subset_union_left.trans subset_union_left)) v)
    · -- **`E.lp = 1, E.t = 1, Layout 1B`**: `U ∪ D_all ∪ chainClass 1 ∪ M1` is `4`-regular closed!
      let M1 := T.pSet (E.c - 1) ∪ T.singSet sq
      let S := U ∪ D_all ∪ E.chainClass 1 ∪ M1
      have hch1_eq : E.chainClass 1 = T.c6 E.d E.c 0 := by
        simp [StandardEndData.chainClass_eq_ite, hlp1]
      have hch2_eq : E.chainClass 2 = M1 := by
        simp [StandardEndData.chainClass_eq_ite, hlp1, hsq, M1]
      have gM1_ch1 : classDeg T.toGraph M1 (E.chainClass 1) = some 4 := by
        have g := (E.ht1_spec sq hsq).2.2.2.2.2.2.2.2.2.1; rw [← hch1_eq] at g
        simpa [M1, hsp_sqc] using g
      exact not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
        ⟨.inr sq, mem_union_right _ (mem_union_right _ (mem_singleton_self _))⟩
        (S := S) (d := 4) fun v hv ↦ by
          rcases mem_union.1 hv with hUD1 | hM
          · rcases mem_union.1 hUD1 with hUD | h1
            · rcases mem_union.1 hUD with hU | hD
              · have hcl : degInto T.toGraph (U ∪ D_all ∪ E.chainClass 1) v = 4 := by
                  simpa [hK_pos] using hU_cl_step v hU
                exact ⟨le_antisymm ((degInto_le_degree _ _).trans (hU_deg4 v hU).le)
                  (hcl.ge.trans (degInto_mono (G := T.toGraph) subset_union_left v)),
                  hU_deg4 v hU⟩
              · exact ⟨le_antisymm ((degInto_le_degree _ _).trans (hD_deg4 v hD).le)
                  ((hD_cl v hD).ge.trans
                    (degInto_mono (G := T.toGraph) (subset_union_left.trans subset_union_left) v)),
                  hD_deg4 v hD⟩
            · refine ⟨(degInto_eq_degree_of_adj_mem fun w hadj ↦ ?_).trans (hdeg_ch1 v h1),
              hdeg_ch1 v h1⟩
              have hmem := E.adj_mem_chainClass_neighbors hmax (k := 1) le_rfl (by omega) h1 hadj
              simp only [show 1 < E.lp + E.t by omega, ↓reduceIte] at hmem
              rcases mem_union.1 hmem with h01 | h2
              · rcases mem_union.1 h01 with h0 | h1'
                · exact mem_union_left _ (mem_union_left _ (mem_union_left _
                    (hU_eq ▸ mem_union_left _ h0)))
                · exact mem_union_left _ (mem_union_right _ h1')
              · exact mem_union_right _ (hch2_eq ▸ h2)
          · refine ⟨le_antisymm ((degInto_le_degree _ _).trans (hdeg_M1 v hM).le) ?_, hdeg_M1 v hM⟩
            exact ((classDeg_eq_some_iff.1 gM1_ch1).2 v hM).ge.trans
              (degInto_mono (G := T.toGraph) (subset_union_right.trans subset_union_left) v)

end DGT11Base

end Papers.arxiv_2510_20802
