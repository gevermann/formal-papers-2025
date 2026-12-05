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
# Section 5 Case `d ∈ {ℓ + 1, ℓ + 2}`: Lemma 5.12 (`MaxDegreeFourDGT2`)

This module formalizes **Lemma 5.12** (`lem_l12_singleton_adj_XX`, `main.tex:1351-1386`) and
**Lemma 5.13** (`lem_l12_singleton_adj_Pdl`, `main.tex:1388-1403`) under standard Lean axioms:
* `A_{j₀} = E.chainClass 0`, `B_{j₀} = {s₀} ∈ E.singAtQ` with `s₀` adjacent to `P_a ∪ P_b` yields
  exclusively `sporadicDeg24 8` and `sporadicDeg24 9`.
* `A_{j₀} = E.chainClass 0`, `B_{j₀} = {s₀} ∈ E.singAtQ` with `s₀` adjacent to `P_{d - 1 - ℓ}`
  yields no long-refinement graphs.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DGT2

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

include hmax in
/-- **Lemma 5.12** (`lem:d=l+1-singleton-adjXX`, `main.tex:1351-1386`): When `d ∈ {ℓ + 1, ℓ + 2}`,
`A_{q(t) - ℓ - 1} = E.chainClass 0`, `B_{q(t) - ℓ - 1} = {s₀} ∈ E.singAtQ`, and `s₀` is adjacent to
`P_a ∪ P_b`, `T.toGraph` is isomorphic to `sporadicDeg24 8` or `sporadicDeg24 9`. -/
theorem StandardEndData.lem_l12_singleton_adj_XX (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2)
    {s₀ : Fin T.nS} (hs₀_q : T.singSet s₀ ∈ E.singAtQ)
    (hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell - 1) (E.chainClass 0) (T.singSet s₀))
    (hsp_a : T.sp s₀ T.a = true) :
    IsClassifiedMax4 T.toGraph := by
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
  have hsp_b : T.sp s₀ T.b = true := by
    have hc4_m : T.c4 0 ∈ colorPartition T.toGraph (j₀ + 1) := by
      have := hsp_j0_succ.mem_right; rwa [show j₀ + 1 = E.q - T.ell by dsimp [j₀]; omega]
    have hs_m : T.singSet s₀ ∈ colorPartition T.toGraph j₀ := by
      rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| hs₀_q
    have hbal := isBalancedWrt_of_mem_succ hc4_m hs_m
    have he := eq_of_isBalancedWrt_of_subsets hbal subset_union_left subset_union_right
      (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s₀).1
      (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s₀).1
    rw [hsp_a] at he; cases b : T.sp s₀ T.b <;> simp [b] at he ⊢
  obtain ⟨hdeg_s0, hsp_s0_o, hse_s0⟩ :=
    hT.sing_full_of_two_pairs hmax (by omega : T.a ≠ T.b) hsp_a hsp_b
  have hsp_p : T.sp s₀ p = false := hsp_s0_o p (by omega) (by omega)
  have hdisj_p_c4 : Disjoint (T.pSet p) (T.c4 0) :=
    disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
  have hkc_b0 : T.k22Count T.b = 0 := by
    by_contra hne
    have hpos : 0 < T.k22Count T.b := Nat.pos_of_ne_zero hne
    obtain ⟨j, hj⟩ := card_pos.1 hpos
    obtain ⟨hj_lt, hkb⟩ := mem_filter.1 hj; rw [mem_range] at hj_lt
    rcases (by omega : j = 0 ∨ 1 ≤ j) with rfl | hj1
    · rw [(hT.k22_zero_at_zero hmax T.b).2] at hkb; cases hkb
    · by_cases hjb : T.b < T.nP - 1
      · have := (hT.interior_of_k22_eq_true hmax (by omega) (by omega) hkb).2.1 s₀
        rw [hsp_b] at this; cases this
      · -- `T.b = T.nP - 1` (`T.ell = 0`): `k22 j b = true`, `j < T.a` (`j ≠ 0, T.a`)!
        have hspc_b : 1 ≤ T.spCount T.b :=
          card_pos.2 ⟨s₀, mem_filter.2 ⟨mem_univ _, hsp_b⟩⟩
        have hkc_b : 1 ≤ T.k22Count T.b := hpos
        obtain ⟨xb, hxb⟩ := T.pSet_nonempty (m := T.b) (by omega)
        have hle4 := (T.degree_of_mem_pSet ha2 hab hb (by omega) hxb).symm.trans_le (hmax xb)
        simp only [LRTemplate.pairDegVal_eq_sum] at hle4
        simp [show 0 < T.b by omega, show ¬ (T.b + 1 < T.nP) by omega,
          show T.b ≠ 0 by omega] at hle4
        omega
  -- Prove `E.d = T.ell + 1` (`p = 0`) using `equal_opposite_deg_diff` at `j₀`!
  have hd1 : E.d = T.ell + 1 := by
    rcases hd12 with hd1 | hd2
    · exact hd1
    · exfalso
      have hp1 : p = 1 := by dsimp [p]; omega
      have hp1' : E.d - 1 - T.ell = 1 := by omega
      have hk1a : T.k22 1 T.a = false := (hT.k22_zero_at_a hmax 1).2
      have hk1b : T.k22 1 T.b = false :=
        (T.k22_symm 1 T.b).trans ((T.k22Count_eq_zero_iff T.b).1 hkc_b0 1)
      have g_p_s0 : classDeg T.toGraph (T.pSet 1) (T.singSet s₀) = some 0 := by
        simpa [hp1 ▸ hsp_p] using (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s₀).1
      have g_c4_s0 : classDeg T.toGraph (T.c4 0) (T.singSet s₀) = some 1 := by
        simp only [LRTemplate.c4_eq_union]
        exact classDeg_union_left
          (by simpa [hsp_a] using (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s₀).1)
          (by simpa [hsp_b] using (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s₀).1)
      have hbal_c4 : IsBalancedWrt T.toGraph (T.c4 0) (E.chainClass 0) := by
        have hc4_m : T.c4 0 ∈ colorPartition T.toGraph (j₀ + 1) := by
          have := hsp_j0_succ.mem_right; rwa [show j₀ + 1 = E.q - T.ell by dsimp [j₀]; omega]
        have hch0_m : E.chainClass 0 ∈ colorPartition T.toGraph j₀ := by
          rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
            mem_image.2 ⟨0, mem_Iic.2 (Nat.zero_le _), rfl⟩
        exact isBalancedWrt_of_mem_succ hc4_m hch0_m
      obtain ⟨_, dc4, fdc4⟩ := isBalancedWrt_iff.1 hbal_c4
      have gc4_ch0 : classDeg T.toGraph (T.c4 0) (E.chainClass 0) = some dc4 :=
        classDeg_eq_some_iff.2 ⟨(T.pSet_nonempty (m :=
          T.a) (by omega)).mono subset_union_left, fdc4⟩
      obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := T.a) (by omega)
      have hdc4_eq : dc4 = degInto T.toGraph (E.chainClass 0) xa :=
        (fdc4 xa (mem_union_left _ hxa)).symm
      by_cases hK : E.lp + E.t = 0
      · have ha_eq2 : T.a = 2 := by omega
        have gp_ch0 : classDeg T.toGraph (T.pSet 1) (E.chainClass 0) =
            some ((T.intr 1).toNat + 1) := by
          rw [hchain0, hp1']
          have g1 := T.classDeg_pSet_self ha2 hab (i := 1) (by omega)
          have ga := T.classDeg_pSet_consec ha2 hab (i := 1) (j := T.a)
            (by omega) (by omega) (Or.inl (by omega))
          have gb := T.classDeg_pSet_k22 ha2 hab (i := 1) (j := T.b)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [hk1b, Bool.toNat_false, mul_zero] at gb
          simpa [LRTemplate.c4_eq_union] using classDeg_union_right (hp1 ▸ hdisj_p_c4) g1
            (classDeg_union_right (T.pSet_disjoint (by omega)) ga gb)
        have hdc4_ge2 : 2 ≤ dc4 := by
          rw [hdc4_eq, hchain0, hp1', degInto_union (hp1 ▸ hdisj_p_c4),
            LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero,
              degInto_union (T.pSet_disjoint (by omega)),
            (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (i := T.a) (j := 1)
              (by omega) (by omega) (Or.inr (by omega)))).2 xa hxa,
            (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (i := T.a) (j := T.b)
              (by omega) (by omega) (Or.inl hb1.symm))).2 xa hxa]
          omega
        have heq := (equal_opposite_deg_diff hT.isLR hj0_ge1 hj0_lt hsp_j0
          (by rw [show j₀ + 1 = E.q - T.ell by dsimp [j₀]; omega]; exact hp1' ▸ hsp_j0_succ)
          gp_ch0 g_p_s0 gc4_ch0 g_c4_s0).1
        cases b : T.intr 1 <;>
          simp only [b, Bool.toNat_false, Bool.toNat_true] at heq <;> omega
      · have ha_ge3 : 3 ≤ T.a := by omega
        have gp_ch0 : classDeg T.toGraph (T.pSet 1) (E.chainClass 0) = some (T.intr 1).toNat := by
          rw [hchain0, hp1']
          have g1 := T.classDeg_pSet_self ha2 hab (i := 1) (by omega)
          have ga := T.classDeg_pSet_k22 ha2 hab (i := 1) (j := T.a)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          have gb := T.classDeg_pSet_k22 ha2 hab (i := 1) (j := T.b)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [hk1a, Bool.toNat_false, mul_zero] at ga
          rw [hk1b, Bool.toNat_false, mul_zero] at gb
          simpa [LRTemplate.c4_eq_union] using classDeg_union_right (hp1 ▸ hdisj_p_c4) g1
            (classDeg_union_right (T.pSet_disjoint (by omega)) ga gb)
        have hdc4_ge1 : 1 ≤ dc4 := by
          rw [hdc4_eq, hchain0, hp1', degInto_union (hp1 ▸ hdisj_p_c4),
            LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero,
              degInto_union (T.pSet_disjoint (by omega)),
            (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (i := T.a) (j := T.b)
              (by omega) (by omega) (Or.inl hb1.symm))).2 xa hxa]
          omega
        have heq := (equal_opposite_deg_diff hT.isLR hj0_ge1 hj0_lt hsp_j0
          (by rw [show j₀ + 1 = E.q - T.ell by dsimp [j₀]; omega]; exact hp1' ▸ hsp_j0_succ)
          gp_ch0 g_p_s0 gc4_ch0 g_c4_s0).1
        cases b : T.intr 1 <;>
          simp only [b, Bool.toNat_false, Bool.toNat_true] at heq <;> omega
  -- Now `E.d = T.ell + 1`, `p = 0`, `0 < E.lp + E.t`, `intr 0 = true`, `intr a = intr b = false`!
  have hp0 : p = 0 := by dsimp [p]; omega
  have hp0' : E.d - 1 - T.ell = 0 := by omega
  rw [hp0'] at hchain0 hsp_j0_succ
  rw [hp0] at hsp_p hdisj_p_c4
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
    have hch0_m : E.chainClass 0 ∈ colorPartition T.toGraph j₀ := by
      rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨0, mem_Iic.2 (Nat.zero_le _), rfl⟩
    have he := eq_of_isBalancedWrt_of_subsets (isBalancedWrt_of_mem_succ hc4_m hch0_m)
      subset_union_left subset_union_right ga_ch0 gb_ch0
    cases b1 : T.intr T.a <;> cases b2 : T.intr T.b <;> simp [b1, b2] at he ⊢
  have gc4_ch0 : classDeg T.toGraph (T.c4 0) (E.chainClass 0) = some ((T.intr T.a).toNat + 2) := by
    simp only [LRTemplate.c4_eq_union]
    exact classDeg_union_left (by convert ga_ch0 using 2; omega)
      (by convert gb_ch0 using 2; rw [hi_ab_eq]; omega)
  have g0_s0 : classDeg T.toGraph (T.pSet 0) (T.singSet s₀) = some 0 := by
    simpa [hsp_p] using (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s₀).1
  have gc4_s0 : classDeg T.toGraph (T.c4 0) (T.singSet s₀) = some 1 := by
    simp only [LRTemplate.c4_eq_union]
    exact classDeg_union_left
      (by simpa [hsp_a] using (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s₀).1)
      (by simpa [hsp_b] using (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s₀).1)
  have heq_intr := (equal_opposite_deg_diff hT.isLR hj0_ge1 hj0_lt hsp_j0
    (by rw [show j₀ + 1 = E.q - T.ell by dsimp [j₀]; omega]; exact hsp_j0_succ)
    g0_ch0 g0_s0 gc4_ch0 gc4_s0).1
  have hi0 : T.intr 0 = true := by
    cases b0 : T.intr 0 <;> cases ba : T.intr T.a <;> simp [b0, ba] at heq_intr ⊢
  have hia : T.intr T.a = false := by
    cases ba : T.intr T.a <;> simp [hi0, ba] at heq_intr ⊢
  have hib : T.intr T.b = false := hi_ab_eq.symm.trans hia
  -- At `j₀ - 1`, `U = E.chainClass 0 ∪ {s₀}` has uniform degree `4` and splits with `E.chainClass
  -- 1`!
  let U := E.chainClass 0 ∪ T.singSet s₀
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
  have hU_ne_univ : U ≠ univ := fun e ↦ by
    obtain ⟨y, hy⟩ := E.chainClass_nonempty (m := 1) hK_pos
    have hm : y ∈ U := e ▸ mem_univ y
    rcases mem_union.1 hm with h0 | hs
    · exact Finset.disjoint_left.1
        (disjoint_of_mem_colorPartition (hch_mem_j0 0 (Nat.zero_le _)) (hch_mem_j0 1 hK_pos)
          (fun h ↦ by have := E.chainClass_inj (Nat.zero_le _) hK_pos h; omega)) h0 hy
    · have hs0_mem : T.singSet s₀ ∈ colorPartition T.toGraph j₀ := by
        rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| hs₀_q
      exact Finset.disjoint_left.1
        (disjoint_of_mem_colorPartition hs0_mem (hch_mem_j0 1 hK_pos) (fun h ↦ by
          have hc := congrArg Finset.card h
          have h3 := E.card_chainClass_ge_three (m := 1) hK_pos
          rw [T.card_singSet] at hc; omega)) hs hy
  obtain ⟨hj0_ge2, _, hsame_U⟩ : 2 ≤ j₀ ∧ U ≠ univ ∧
      ∀ x ∈ U, ∀ y ∈ U, T.toGraph.degree x = T.toGraph.degree y := by
    rcases isSplitPair_dichotomy hT.isLR hj0_ge1 (by omega) hsp_j0 with
      ⟨_, hu, _⟩ | h
    · exact absurd hu hU_ne_univ
    · exact h
  have hdeg_U4 : ∀ x ∈ U, T.toGraph.degree x = 4 := fun x hx ↦
    (hsame_U x hx (.inr s₀) (mem_union_right _ (mem_singleton_self _))).trans hdeg_s0
  have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, hdisj_ch0_s0, hCr_j1, hπ_j1⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj1_lt (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0)
  rw [Nat.add_sub_cancel, show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] at hπ_j1
  have hCr_j1' : splitClass hT.isLR (j₀ - 1) hj1_lt = U := by convert hCr_j1 using 2; omega
  have hU_mem_j1 : U ∈ colorPartition T.toGraph (j₀ - 1) := by rw [hπ_j1]; exact mem_insert_self _ _
  have hch1_mem_j1 : E.chainClass 1 ∈ colorPartition T.toGraph (j₀ - 1) := by
    rw [hπ_j1]
    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_,
      hch_mem_j0 1 hK_pos⟩⟩)
    · have hc := congrArg Finset.card e
      have h3 := E.card_chainClass_ge_three (m := 1) hK_pos
      rw [T.card_singSet] at hc; omega
    · have := E.chainClass_inj hK_pos (Nat.zero_le _) e; omega
  have hstep1 : E.chainStepDeg 0 = 1 := by
    by_cases hlp0 : E.lp = 0
    · obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
      have hsp_sqc : T.sp sq E.c = false := by
        cases b : T.sp sq E.c
        · rfl
        · exfalso
          have hc_eq_a : E.c = T.a := by omega
          have hsq_ne_s0 : sq ≠ s₀ := fun e ↦ hs0_nq (e ▸ hsq)
          obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := T.a) (by omega)
          have h5 : degInto T.toGraph
              ((T.pSet 0 ∪ T.pSet (T.a - 1) ∪ T.pSet T.b) ∪ (T.singSet s₀ ∪ T.singSet sq)) xa =
                5 := by
            rw [degInto_union (disjoint_union_right.2 ⟨disjoint_union_left.2 ⟨disjoint_union_left.2
                  ⟨T.pSet_disjoint_singSet _ _, T.pSet_disjoint_singSet _ _⟩,
                  T.pSet_disjoint_singSet _ _⟩, disjoint_union_left.2 ⟨disjoint_union_left.2
                  ⟨T.pSet_disjoint_singSet _ _, T.pSet_disjoint_singSet _ _⟩,
                  T.pSet_disjoint_singSet _ _⟩⟩),
              degInto_union (disjoint_union_left.2
                ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩),
              degInto_union (T.pSet_disjoint (by omega)),
              LRTemplate.singSet_eq_singleton, LRTemplate.singSet_eq_singleton,
              degInto_union (disjoint_singleton.2 (fun e ↦ hsq_ne_s0 (Sum.inr.inj e).symm)),
              (classDeg_eq_some_iff.1 (T.classDeg_pSet_P0 ha2 hab hb (Or.inl rfl))).2 xa hxa,
              (classDeg_eq_some_iff.1
                (T.classDeg_pSet_consec ha2 hab (by omega) (by omega)
                  (Or.inr (by omega)))).2 xa hxa,
              (classDeg_eq_some_iff.1
                (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl hb1.symm))).2 xa hxa,
              ← LRTemplate.singSet_eq_singleton, ← LRTemplate.singSet_eq_singleton,
              (classDeg_eq_some_iff.1
                (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s₀).1).2 xa hxa,
              (classDeg_eq_some_iff.1
                (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) sq).1).2 xa hxa,
              hsp_a, ← hc_eq_a, b]
            rfl
          have := degInto_le_degree (G := T.toGraph)
            ((T.pSet 0 ∪ T.pSet (T.a - 1) ∪ T.pSet T.b) ∪ (T.singSet s₀ ∪ T.singSet sq)) xa
          have := hmax xa; omega
      simp [StandardEndData.chainStepDeg_eq_ite, hlp0, hsq, hsp_sqc]
    · simp [StandardEndData.chainStepDeg_eq_ite, show 0 < E.lp by omega]
  have gch0_U : classDeg T.toGraph (E.chainClass 0) U = some 3 := by
    rw [hchain0]
    refine classDeg_union_left ?_ ?_
    · simpa [hi0] using classDeg_union_right hdisj_ch0_s0 g0_ch0 g0_s0
    · simpa [hia] using classDeg_union_right hdisj_ch0_s0 gc4_ch0 gc4_s0
  have gs0_U : classDeg T.toGraph (T.singSet s₀) U = some 4 := by
    have g1 : classDeg T.toGraph (T.singSet s₀) (E.chainClass 0) = some 4 := by
      rw [hchain0]
      simpa [hsp_p, hsp_a, hsp_b] using classDeg_union_right hdisj_p_c4
        (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s₀).2
        (classDeg_union_right (T.pSet_disjoint (by omega))
          (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s₀).2
          (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s₀).2)
    have g2 : classDeg T.toGraph (T.singSet s₀) (T.singSet s₀) = some 0 := by
      simpa [T.singEdge_irrefl] using T.classDeg_singSet_singSet ha2 hab s₀ s₀
    exact classDeg_union_right hdisj_ch0_s0 g1 g2
  have gch0_ch1 : classDeg T.toGraph (E.chainClass 0) (E.chainClass 1) = some 1 := by
    simpa [hstep1] using (E.chainClass_consec hmax (m := 0) hK_pos).1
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
  have hdisj_U_ch1 : Disjoint U (E.chainClass 1) :=
    disjoint_of_mem_colorPartition hU_mem_j1 hch1_mem_j1 hU_ne_ch1
  have gs0_ch1 : classDeg T.toGraph (T.singSet s₀) (E.chainClass 1) = some 0 := by
    rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left]; congr 1
    have hd4 : degInto T.toGraph U (.inr s₀) = T.toGraph.degree (.inr s₀) :=
      ((classDeg_eq_some_iff.1 gs0_U).2 (.inr s₀) (mem_singleton_self _)).trans hdeg_s0.symm
    exact (adj_mem_and_degInto_zero_of_degInto_eq_degree hd4).2 _ hdisj_U_ch1
  have hu_U : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 1) hj1_lt) U := by
    rw [hCr_j1']
    exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gch0_U gs0_U (by decide)
  have hu_ch1 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ -
    1) hj1_lt) (E.chainClass 1) := by
    rw [hCr_j1']
    exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gch0_ch1 gs0_ch1
      (by decide)
  have hsp_j1 : IsSplitPair T.toGraph (j₀ - 1) U (E.chainClass 1) :=
    (isSplitPair_of_two_unbalanced hT.isLR (by dsimp [j₀]; omega) hj1_lt
      hU_mem_j1 hch1_mem_j1 hU_ne_ch1 hu_U hu_ch1).1
  by_cases huniv : U ∪ E.chainClass 1 = univ
  · -- **`U ∪ chainClass 1 = univ`**: `(1, 0)` → `sporadicDeg24 8` or `(0, 1)` → `sporadicDeg24 9`!
    have hsum1 : E.lp + E.t = 1 := by
      by_contra hne
      have hge2 : 2 ≤ E.lp + E.t := by omega
      obtain ⟨y, hy⟩ := E.chainClass_nonempty (m := 2) hge2
      have hm : y ∈ U ∪ E.chainClass 1 := huniv ▸ mem_univ y
      rcases mem_union.1 hm with hU | h1
      · rcases mem_union.1 hU with h0 | hs
        · exact Finset.disjoint_left.1
            (disjoint_of_mem_colorPartition (hch_mem_j0 0 (Nat.zero_le _))
            (hch_mem_j0 2 hge2) (fun h ↦ by
              have := E.chainClass_inj (Nat.zero_le _) hge2 h; omega)) h0 hy
        · have hs_m : T.singSet s₀ ∈ colorPartition T.toGraph j₀ := by
            rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| hs₀_q
          exact Finset.disjoint_left.1 (disjoint_of_mem_colorPartition hs_m (hch_mem_j0 2 hge2)
            (fun h ↦ by
              have hc := congrArg Finset.card h; have h3 := E.card_chainClass_ge_three (m := 2) hge2
              rw [T.card_singSet] at hc; omega)) hs hy
      · exact Finset.disjoint_left.1 (disjoint_of_mem_colorPartition (hch_mem_j0 1 hK_pos)
          (hch_mem_j0 2 hge2) (fun h ↦ by have := E.chainClass_inj hK_pos hge2 h; omega)) h1 hy
    rcases E.ht with ht0 | ht1
    · -- **`E.lp = 1, E.t = 0`**: `nP = 6, nS = 1, a = 3, b = 4` → **`sporadicDeg24 8`**!
      have hlp1 : E.lp = 1 := by omega
      have hnP6 : T.nP = 6 := by omega
      have ha3 : T.a = 3 := by omega
      have hb4 : T.b = 4 := by omega
      have hnS1 : T.nS = 1 := by
        by_contra hne
        have hgt1 : 1 < T.nS := by have := s₀.2; omega
        obtain ⟨s', hs'_ne⟩ : ∃ s' : Fin T.nS, s' ≠ s₀ := by
          by_cases h0 : s₀.1 = 0
          · exact ⟨⟨1, hgt1⟩, fun e ↦ by have := congrArg Fin.val e; simp [h0] at this⟩
          · exact ⟨⟨0, by omega⟩, fun e ↦ h0 (congrArg Fin.val e).symm⟩
        have hm : (.inr s' : LRVertex T) ∈ U ∪ E.chainClass 1 := huniv ▸ mem_univ _
        rcases mem_union.1 hm with hU | h1
        · rcases mem_union.1 hU with h0 | hs
          · rw [hchain0] at h0
            simp only [LRTemplate.c4_eq_union, LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair,
              mem_union] at h0
            rcases h0 with h | h | h <;> (split_ifs at h <;> simp at h)
          · exact hs'_ne (Sum.inr.inj (mem_singleton.1 hs))
        · simp only [StandardEndData.chainClass_eq_ite, show 1 ≤ E.lp by omega, ↓reduceIte,
            LRTemplate.c6_eq_union, LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair,
              mem_union] at h1
          rcases h1 with h | h | h <;> (split_ifs at h <;> simp at h)
      obtain ⟨_, _, hi1, hi2, hi5, hk1, hk2, hk5, _, _, _⟩ :=
        E.obs_degree_bottom6_t0 hmax (by omega) ht0
      have hi1' : T.intr 1 = false := by simpa [show E.c - 1 = 1 by omega] using hi1
      have hi2' : T.intr 2 = false := by simpa [show E.c = 2 by omega] using hi2
      have hi5' : T.intr 5 = true := by simpa [show T.nP - 1 = 5 by omega] using hi5
      have hk1' : T.k22Count 1 = 0 := by simpa [show E.c - 1 = 1 by omega] using hk1
      have hk2' : T.k22Count 2 = 0 := by simpa [show E.c = 2 by omega] using hk2
      have hk5' : T.k22Count 5 = 0 := by simpa [show T.nP - 1 = 5 by omega] using hk5
      refine IsClassifiedMax4.of_sporadic24 8 (by decide) ?_
      simp only [sporadicDeg24_eq_cases]
      exact T.iso_mkLRTemplate hnP6 ha3 hb4 (finCongr hnS1)
        (fun i hi ↦ by
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl
          · simpa using hi0
          · simpa using hi1'
          · simpa using hi2'
          · simpa [ha3] using hia
          · simpa [hb4] using hib
          · simpa using hi5')
        (fun i hi j hj _ ↦ by
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl
          · simpa using (hT.k22_zero_at_zero hmax j).1
          · simpa using (T.k22Count_eq_zero_iff 1).1 hk1' j
          · simpa using (T.k22Count_eq_zero_iff 2).1 hk2' j
          · simpa using (ha3 ▸ (hT.k22_zero_at_a hmax j).1)
          · simpa using (T.k22Count_eq_zero_iff 4).1 (hb4 ▸ hkc_b0) j
          · simpa using (T.k22Count_eq_zero_iff 5).1 hk5' j)
        (fun s i hi ↦ by
          have hs : s = s₀ := Fin.ext (by have := s.2; have := s₀.2; omega)
          rw [hs]
          have h0 : ((finCongr hnS1) s₀).1 = 0 := by have := ((finCongr hnS1) s₀).2; omega
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
            rfl | rfl | rfl | rfl | rfl | rfl
          · simpa [h0] using hsp_s0_o 0 (by omega) (by omega)
          · simpa [h0] using hsp_s0_o 1 (by omega) (by omega)
          · simpa [h0] using hsp_s0_o 2 (by omega) (by omega)
          · simpa [h0, ha3] using hsp_a
          · simpa [h0, hb4] using hsp_b
          · simpa [h0] using hsp_s0_o 5 (by omega) (by omega))
        (fun s₁ s₂ hne ↦ absurd (Fin.ext (by have := s₁.2; have := s₂.2; omega)) hne)
    · -- **`E.lp = 0, E.t = 1`**: `nP = 4, nS = 2, a = 2, b = 3` → **`sporadicDeg24 9`**!
      have hlp0 : E.lp = 0 := by omega
      obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
      have hspec := E.ht1_spec sq hsq
      have hsp_sqc : T.sp sq E.c = false := by
        simp only [StandardEndData.chainStepDeg_eq_ite] at hstep1
        simp only [hlp0, lt_irrefl, ↓reduceIte, hsq] at hstep1
        cases b : T.sp sq E.c <;> simp [b] at hstep1 ⊢
      have hsp_sq3 : T.sp sq 3 = true := by
        have := hspec.2.2.2.2.2.1; rw [hsp_sqc, show T.nP - 1 = 3 by omega] at this; exact this
      have hsq_ne_s0 : sq ≠ s₀ := fun e ↦ hs0_nq (e ▸ hsq)
      have hnP4 : T.nP = 4 := by omega
      have ha2' : T.a = 2 := by omega
      have hb3 : T.b = 3 := by omega
      have hch1_eq : E.chainClass 1 = T.pSet 1 ∪ T.singSet sq := by
        simp [StandardEndData.chainClass_eq_ite, hlp0, hsq, show E.c - 1 = 1 by omega]
      have hnS2 : T.nS = 2 := by
        have hsub : ({sq, s₀} : Finset (Fin T.nS)) = univ := by
          ext s; simp only [mem_insert, mem_singleton, mem_univ, iff_true]
          have hm : (.inr s : LRVertex T) ∈ U ∪ E.chainClass 1 := huniv ▸ mem_univ _
          rcases mem_union.1 hm with hU | h1
          · rcases mem_union.1 hU with h0 | hs
            · rw [hchain0] at h0
              simp only [LRTemplate.c4_eq_union, LRTemplate.pSet_eq_dite,
                LRTemplate.pairSet_eq_pair, mem_union] at h0
              rcases h0 with h | h | h <;> (split_ifs at h <;> simp at h)
            · exact Or.inr (Sum.inr.inj (mem_singleton.1 hs))
          · rw [hch1_eq] at h1
            rcases mem_union.1 h1 with hp | hs
            · simp [LRTemplate.pSet_eq_dite,
              LRTemplate.pairSet_eq_pair] at hp; split_ifs at hp <;> simp at hp
            · exact Or.inl (Sum.inr.inj (mem_singleton.1 hs))
        have hc := congrArg Finset.card hsub
        rw [card_pair hsq_ne_s0, card_univ, Fintype.card_fin] at hc; exact hc.symm
      -- `deg(M_1) ≠ 4` (from `isSplitPair_dichotomy` when `U ∪ M_1 = univ`), and `P_1` has `1 (P_0)
      -- + 1 (P_2) = 2`,
      -- while `sq` has `2 (P_3) + 2*(sp sq 1) + singEdge sq s₀`: since `singEdge sq s₀ = false`,
      -- `deg(sq) ∈ {2, 4}`,
      -- so `deg(M_1) = 2`!
      have hse_sq_s0 : T.singEdge sq s₀ = false := (T.singEdge_symm sq s₀).trans (hse_s0 sq)
      have hdeg_M1_ne4 : T.toGraph.degree (.inr sq) ≠ 4 := by
        rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega)
          (by dsimp [j₀]; omega) hsp_j1 with
          ⟨_, _, hdiff⟩ | ⟨hr2, _, _⟩
        · exact fun h4 ↦ hdiff (.inr s₀) (mem_union_right _ (mem_singleton_self _))
            (.inr sq) (hch1_eq ▸ mem_union_right _ (mem_singleton_self _)) (hdeg_s0.trans h4.symm)
        · exfalso
          have hπ_j2 := (splitClass_eq_union_of_isSplitPair hT.isLR
            (by dsimp [j₀]; omega : j₀ - 1 < Fintype.card (LRVertex T)) hsp_j1).2.2.2.2
          have hu_mem : univ ∈ colorPartition T.toGraph (j₀ - 2) := by
            rw [show j₀ - 2 = j₀ - 1 - 1 from rfl, hπ_j2, ← huniv]
            exact mem_insert_self _ _
          have hcard1 : (colorPartition T.toGraph (j₀ - 2)).card = 1 := by
            have h := eq_singleton_iff_unique_mem.2 ⟨hu_mem, fun X hX ↦ ?_⟩
            · rw [h, card_singleton]
            by_contra hne
            have hdisj := disjoint_of_mem_colorPartition hu_mem hX (Ne.symm hne)
            obtain ⟨z, hz⟩ := nonempty_of_mem_colorPartition hX
            exact Finset.disjoint_left.1 hdisj (mem_univ z) hz
          have hcard_eq := card_colorPartition_eq hT.isLR
            (by omega : j₀ - 2 < Fintype.card (LRVertex T))
          omega
      have hsp_sq0 : T.sp sq 0 = false := by
        have := hspec.2.2.2.2.2.2.1; rw [show E.d - 1 = 0 by omega, hsp_sqc] at this; exact this
      have hsp_sq2 : T.sp sq 2 = false := by simpa [show E.c = 2 by omega] using hsp_sqc
      have hsp_sq1 : T.sp sq 1 = false := by
        cases b : T.sp sq 1
        · rfl
        · exfalso
          have := (hT.sing_full_of_two_pairs hmax (by decide : (1 : ℕ) ≠ 3) b hsp_sq3).1
          exact hdeg_M1_ne4 this
      have hmem_s2 : ∀ s : Fin T.nS, s = sq ∨ s = s₀ := fun s ↦ by
        have hc : ({sq, s₀} : Finset (Fin T.nS)) = univ := by
          refine eq_of_subset_of_card_le (subset_univ _) ?_
          rw [card_pair hsq_ne_s0, card_univ, Fintype.card_fin, hnS2]
        have hs_in : s ∈ ({sq, s₀} : Finset (Fin T.nS)) := by rw [hc]; exact mem_univ s
        simpa [mem_insert, mem_singleton] using hs_in
      have hdeg_sq2 : T.toGraph.degree (.inr sq) = 2 := by
        rw [T.degree_sing_eq ha2 hab sq]
        have hpc : T.singPairCount sq = 1 := by
          have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {3} := by
            ext i; simp only [mem_filter, mem_range, mem_singleton]
            refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_sq3⟩⟩
            have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
            rcases this with rfl | rfl | rfl | rfl
            · rw [hsp_sq0] at hs; cases hs
            · rw [hsp_sq1] at hs; cases hs
            · rw [hsp_sq2] at hs; cases hs
            · rfl
          simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
        have hss : T.singSingCount sq = 0 := by
          have f : univ.filter (fun s : Fin T.nS ↦ T.singEdge sq s) = ∅ := by
            refine eq_empty_iff_forall_notMem.2 fun s hs ↦ ?_
            have hse := (mem_filter.1 hs).2
            rcases hmem_s2 s with rfl | rfl
            · rw [T.singEdge_irrefl] at hse; cases hse
            · rw [hse_sq_s0] at hse; cases hse
          simp only [LRTemplate.singSingCount_eq_card]; rw [f, card_empty]
        omega
      have hi1_f : T.intr 1 = false := by
        obtain ⟨x1, hx1⟩ := T.pSet_nonempty (m := 1) (by omega)
        have hd_eq : T.toGraph.degree x1 = 2 :=
          (degree_eq_of_mem_colorPartition (by dsimp [j₀]; omega) hch1_mem_j1
            (hch1_eq ▸ mem_union_left _ hx1)
              (hch1_eq ▸ mem_union_right _ (mem_singleton_self _))).trans
            hdeg_sq2
        have h3 : degInto T.toGraph (T.pSet 0 ∪ T.pSet 1 ∪ T.pSet 2) x1 = 2 + (T.intr 1).toNat := by
          rw [degInto_union (disjoint_union_left.2
                ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩),
            degInto_union (T.pSet_disjoint (by omega)),
            (classDeg_eq_some_iff.1
              (T.classDeg_pSet_consec ha2 hab (i := 1) (j :=
                0) (by omega) (by omega) (Or.inr rfl))).2
              x1 hx1,
            (classDeg_eq_some_iff.1 (T.classDeg_pSet_self ha2 hab (i := 1) (by omega))).2 x1 hx1,
            (classDeg_eq_some_iff.1
              (T.classDeg_pSet_consec ha2 hab (i := 1) (j :=
                2) (by omega) (by omega) (Or.inl rfl))).2
              x1 hx1]
          omega
        have := degInto_le_degree (G := T.toGraph) (T.pSet 0 ∪ T.pSet 1 ∪ T.pSet 2) x1
        cases b : T.intr 1
        · rfl
        · exfalso; simp only [b, Bool.toNat_true] at h3; omega
      let σ : Fin T.nS ≃ Fin 2 :=
        { toFun := fun s ↦ if s = sq then ⟨0, by decide⟩ else ⟨1, by decide⟩
          invFun := fun i ↦ if i.1 = 0 then sq else s₀
          left_inv := fun s ↦ by
            by_cases h : s = sq
            · simp [h]
            · have hs0 : s = s₀ := (hmem_s2 s).resolve_left h
              simp [hs0, hsq_ne_s0.symm]
          right_inv := fun i ↦ by fin_cases i <;> simp [hsq_ne_s0.symm] }
      refine IsClassifiedMax4.of_sporadic24 9 (by decide) ?_
      simp only [sporadicDeg24_eq_cases]
      exact T.iso_mkLRTemplate hnP4 ha2' hb3 σ
        (fun i hi ↦ by
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl
          · simpa using hi0
          · simpa using hi1_f
          · simpa [ha2'] using hia
          · simpa [hb3] using hib)
        (fun i hi j hj _ ↦ by
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl
          · simpa using (hT.k22_zero_at_zero hmax j).1
          · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
            · simpa using (hT.k22_zero_at_zero hmax 1).2
            · simpa using T.k22_clean 1 1 (Or.inl ⟨by omega, by omega⟩)
            · simpa using T.k22_clean 1 2 (Or.inl ⟨by omega, by omega⟩)
            · simpa using (T.k22_symm 1 3).trans ((T.k22Count_eq_zero_iff 3).1 (hb3 ▸ hkc_b0) 1)
          · simpa using (ha2' ▸ (hT.k22_zero_at_a hmax j).1)
          · simpa using (T.k22Count_eq_zero_iff 3).1 (hb3 ▸ hkc_b0) j)
        (fun s i hi ↦ by
          by_cases h : s = sq
          · rw [h]
            have h0 : (σ sq).1 = 0 := by simp [σ]
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
            · simpa [h0] using hsp_sq0
            · simpa [h0] using hsp_sq1
            · simpa [h0] using hsp_sq2
            · simpa [h0] using hsp_sq3
          · have hs0 : s = s₀ := (hmem_s2 s).resolve_left h
            rw [hs0]
            have h1 : (σ s₀).1 = 1 := by simp [σ, hsq_ne_s0.symm]
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
            · simpa [h1] using hsp_p
            · simpa [h1] using hsp_s0_o 1 (by omega) (by omega)
            · simpa [h1, ha2'] using hsp_a
            · simpa [h1, hb3] using hsp_b)
        (fun s₁ s₂ hne ↦ by
          have hse_s0_sq : T.singEdge s₀ sq = false := hse_s0 sq
          rcases hmem_s2 s₁ with rfl | rfl <;> rcases hmem_s2 s₂ with rfl | rfl
          · exact absurd rfl hne
          · simpa using hse_sq_s0
          · simpa using hse_s0_sq
          · exact absurd rfl hne)
  · -- **`U ∪ E.chainClass 1 ≠ univ`**: killed by `not_deg4_split_chainClass1` (`W = ∅`)!
    exfalso
    have hj0_ge3 : 3 ≤ j₀ := by
      rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega) (by dsimp [j₀]; omega) hsp_j1 with
        ⟨_, hu, _⟩ | ⟨h2, _, _⟩
      · exact absurd hu huniv
      · omega
    have hj2_lt : (j₀ - 2) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
    obtain ⟨_, _, _, _, hπ_j2⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
      hj2_lt (by simpa [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] using hsp_j1)
    rw [Nat.add_sub_cancel, show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] at hπ_j2
    have hU_cl_self : ∀ x ∈ U, degInto T.toGraph (U ∪ E.chainClass 1) x = 4 := fun x hx ↦ by
      rw [degInto_union hdisj_U_ch1]
      rcases mem_union.1 hx with hc | hs
      · rw [(classDeg_eq_some_iff.1 gch0_U).2 x hc, (classDeg_eq_some_iff.1 gch0_ch1).2 x hc]
      · rw [(classDeg_eq_some_iff.1 gs0_U).2 x hs, (classDeg_eq_some_iff.1 gs0_ch1).2 x hs]
    exact E.not_deg4_split_chainClass1 hmax (by omega) hb1 hK_pos hstep1 (r := j₀ - 2)
      (by dsimp [j₀]; omega) hj2_lt
      (by simpa [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] using hsp_j1)
      subset_union_left hdeg_U4
      (fun x hx ↦ by rw [union_empty]; exact hU_cl_self x hx)
      (fun x hx ↦ by rw [hU_cl_self x hx]; decide)
      (fun _ hw ↦ absurd hw (notMem_empty _))
      huniv
      (fun s hs_out hsnq ↦ by
        have hns0 : s ≠ s₀ := fun e ↦
          hs_out (mem_union_left _ (mem_union_right _ (e ▸ mem_singleton_self _)))
        have hs_j0 : T.singSet s ∈ colorPartition T.toGraph j₀ := by
          rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
            mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hsnq⟩, rfl⟩
        have hs_j1 : T.singSet s ∈ colorPartition T.toGraph (j₀ - 1) := by
          rw [hπ_j1]
          refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hns0 (T.singSet_inj e),
            mem_erase.2 ⟨fun e ↦ ?_, hs_j0⟩⟩)
          have hc := congrArg Finset.card e
          have h3 := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
          rw [T.card_singSet] at hc; omega
        rw [hπ_j2]
        refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hs_j1⟩⟩)
        · have hc := congrArg Finset.card e
          have h3 := E.card_chainClass_ge_three (m := 1) hK_pos
          rw [T.card_singSet] at hc; omega
        · exact hns0 (by
            have hm : (.inr s : LRVertex T) ∈ U := e ▸ mem_singleton_self _
            rcases mem_union.1 hm with h0 | hs
            · exfalso; rw [hchain0] at h0
              simp only [LRTemplate.c4_eq_union, LRTemplate.pSet_eq_dite,
                LRTemplate.pairSet_eq_pair, mem_union] at h0
              rcases h0 with h | h | h <;> (split_ifs at h <;> simp at h)
            · exact Sum.inr.inj (mem_singleton.1 hs)))
      (fun sq hsq hm ↦ by
        rcases mem_union.1 hm with hU | hw
        · rcases mem_union.1 hU with h0 | hs
          · rw [hchain0] at h0
            simp only [LRTemplate.c4_eq_union, LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair,
              mem_union] at h0
            rcases h0 with h | h | h <;> (split_ifs at h <;> simp at h)
          · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
        · exact notMem_empty _ hw)
      (fun sq _ s hm ↦ by
        rcases mem_union.1 hm with hU | hw
        · rcases mem_union.1 hU with h0 | hs
          · exfalso; rw [hchain0] at h0
            simp only [LRTemplate.c4_eq_union, LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair,
              mem_union] at h0
            rcases h0 with h | h | h <;> (split_ifs at h <;> simp at h)
          · rw [Sum.inr.inj (mem_singleton.1 hs), T.singEdge_symm]; exact hse_s0 sq
        · exact absurd hw (notMem_empty _))
      (fun i hi hcond ↦ by
        rcases hcond with hlt0 | h0 | ha' | hb'
        · omega
        · have hi0 : i = 0 := by omega
          subst hi0
          exact (hchain0 ▸ subset_union_left).trans subset_union_left
        · subst ha'
          exact (hchain0 ▸ (subset_union_left.trans subset_union_right)).trans subset_union_left
        · subst hb'
          exact (hchain0 ▸ (subset_union_right.trans subset_union_right)).trans subset_union_left)

end DGT2

end Papers.arxiv_2510_20802
