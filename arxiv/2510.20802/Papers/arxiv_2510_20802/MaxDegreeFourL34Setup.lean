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
# Section 5 Case `d ∈ {ℓ + 3, ℓ + 4}`: Base Split Setup (`MaxDegreeFourL34Setup`)

Steps 1–3 of **Lemma 5.15** (`main.tex:1528-1563`) under standard Lean axioms: proves
`T.b = T.a + 1`, `IsSplitPair j₀ P_0 P_{p-1}`, `IsSplitPair (j₀ - 1) U₀ (chainClass 0)`,
`T.intr 0 = false`, and `T.intr (p - 1) = true`.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section L34Setup

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

lemma not_mem_pSet_inr_l34 (T : LRTemplate) (s : Fin T.nS) (k : ℕ) :
    (.inr s : LRVertex T) ∉ T.pSet k := fun h ↦ by
  simp only [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at h
  split_ifs at h <;> simp at h

/-- Explicit equivalence `Fin n ≃ Fin 2` for a two-element `Fin n` covered by `{a, b}`. -/
def equivFin2_l34 {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (hcov : ∀ x : Fin n, x = a ∨ x = b) : Fin n ≃ Fin 2 where
  toFun x := if x = a then 0 else 1
  invFun i := match i.1 with | 0 => a | _ => b
  left_inv x := by rcases hcov x with rfl | rfl <;> simp [hab.symm]
  right_inv i := by fin_cases i <;> simp [hab.symm]

include hmax in
/-- Shared setup for **Lemma 5.15** (`d ∈ {ℓ + 3, ℓ + 4}`, `main.tex:1528-1563`):
establishes `T.b = T.a + 1`, `IsSplitPair j₀ P_0 P_{p-1}`, `IsSplitPair (j₀ - 1) U₀ (chainClass 0)`,
`intr 0 = false`, `intr (p - 1) = true`, `spCount 0 = spCount (p - 1) = k22Count (p - 1) = 0`, and
uniform degree `3` on `U₀ = P_0 ∪ P_{p-1}`. -/
theorem StandardEndData.l34_split_base (hd34 : E.d = T.ell + 3 ∨ E.d = T.ell + 4) :
    let j₀ := E.q - T.ell - 1
    let p := E.d - 1 - T.ell
    let U₀ := T.pSet 0 ∪ T.pSet (p - 1)
    T.b = T.a + 1 ∧
    T.k22 (p - 1) T.b = false ∧
    IsSplitPair T.toGraph j₀ (T.pSet 0) (T.pSet (p - 1)) ∧
    2 ≤ j₀ ∧
    (∀ x ∈ U₀, ∀ y ∈ U₀, T.toGraph.degree x = T.toGraph.degree y) ∧
    IsSplitPair T.toGraph (j₀ - 1) U₀ (E.chainClass 0) ∧
    T.intr 0 = false ∧ T.intr (p - 1) = true := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  have hb1 : T.b = T.a + 1 := by
    rcases hT.hb_dist with h | h
    · exact h
    · have := E.value_of_d.2.2 h; omega
  obtain ⟨hlp_eq, hc_eq, ha_eq, hj0_ge1, hj0_lt, hchain0, hsp_j0_succ, hCr_eq, hπ_j0⟩ :=
    E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let j₀ := E.q - T.ell - 1
  let p := E.d - 1 - T.ell
  let U₀ := T.pSet 0 ∪ T.pSet (p - 1)
  have hp_cases : p = 2 ∨ p = 3 := by dsimp [p]; omega
  have hP0_j0 : T.pSet 0 ∈ colorPartition T.toGraph j₀ := by
    rw [hπ_j0]; exact mem_union_left _ <| mem_union_right _ <|
      mem_image.2 ⟨0, mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩, rfl⟩
  have hPm_j0 : T.pSet (p - 1) ∈ colorPartition T.toGraph j₀ := by
    rw [hπ_j0]; exact mem_union_left _ <| mem_union_right _ <|
      mem_image.2 ⟨p - 1, mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩, rfl⟩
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
  -- Step 1: `T.k22 (p - 1) T.b = false` and `IsSplitPair j₀ P_0 P_{p-1}`.
  have hk_pm_b : T.k22 (p - 1) T.b = false := by
    by_cases hl : 0 < T.ell
    · exact (hT.k22_zero_at_b_of_ell_pos hmax hl (p - 1)).2
    · have hc4_bal : IsBalancedWrt T.toGraph (T.c4 0) (T.pSet (p - 1)) :=
        isBalancedWrt_of_mem_succ (by
          have h := hsp_j0_succ.mem_right
          rwa [show E.q - T.ell = j₀ + 1 by dsimp [j₀]; omega] at h) hPm_j0
      have ga : classDeg T.toGraph (T.pSet T.a) (T.pSet (p - 1)) = some 0 := by
        simpa [(hT.k22_zero_at_a hmax (p - 1)).1] using
          T.classDeg_pSet_k22 ha2 hab (i := T.a) (j := p - 1)
            (by omega) (by omega) (by omega) (by omega) (by omega)
      have gb := T.classDeg_pSet_k22 ha2 hab (i := T.b) (j := p - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have he := eq_of_isBalancedWrt_of_subsets hc4_bal subset_union_left subset_union_right ga gb
      rw [T.k22_symm (p - 1) T.b]
      cases b : T.k22 T.b (p - 1) <;> simp [b] at he ⊢
  have gPp_P0 : classDeg T.toGraph (T.pSet p) (T.pSet 0) = some 0 := by
    simpa [(hT.k22_zero_at_zero hmax p).2] using
      T.classDeg_pSet_k22 ha2 hab (i := p) (j := 0)
        (by omega) (by omega) (by omega) (by omega) (by omega)
  have gc4_P0 : classDeg T.toGraph (T.c4 0) (T.pSet 0) = some 1 :=
    (T.classDeg_P0_c4_zero ha2 hab hb).2
  have gPp_Pm : classDeg T.toGraph (T.pSet p) (T.pSet (p - 1)) = some 1 :=
    T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr (by omega))
  have gc4_Pm : classDeg T.toGraph (T.c4 0) (T.pSet (p - 1)) = some 0 := by
    refine classDeg_union_left ?_ ?_
    · simpa [(hT.k22_zero_at_a hmax (p - 1)).1] using
        T.classDeg_pSet_k22 ha2 hab (i := T.a) (j := p - 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
    · simpa [(T.k22_symm T.b (p - 1)).trans hk_pm_b] using
        T.classDeg_pSet_k22 ha2 hab (i := T.b) (j := p - 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
  have hsub_ch0 : T.pSet p ⊆ splitClass hT.isLR j₀ hj0_lt ∧
      T.c4 0 ⊆ splitClass hT.isLR j₀ hj0_lt := by
    rw [hCr_eq hj0_lt, hchain0]; exact ⟨subset_union_left, subset_union_right⟩
  have hP0_ne_Pm : T.pSet 0 ≠ T.pSet (p - 1) := fun e ↦ by
    obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
    exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : (0 : ℕ) ≠ p - 1)) hx0 (e ▸ hx0)
  obtain ⟨hsp_j0, _, _⟩ := isSplitPair_of_two_unbalanced hT.isLR hj0_ge1 hj0_lt hP0_j0 hPm_j0
    hP0_ne_Pm
    (isUnbalancedWrt_of_subsets hsub_ch0.1 hsub_ch0.2 gPp_P0 gc4_P0 (by decide))
    (isUnbalancedWrt_of_subsets hsub_ch0.1 hsub_ch0.2 gPp_Pm gc4_Pm (by decide))
  -- Step 2: Unroll to `j₀ - 1`: `U₀ = splitClass (j₀ - 1)`, find partner `B'` of `chainClass 0`.
  have hU0_ne_univ : U₀ ≠ univ := fun e ↦ by
    obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := T.a) (by omega)
    rcases mem_union.1 (e ▸ mem_univ xa) with h0 | hm
    · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : T.a ≠ 0)) hxa h0
    · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : T.a ≠ p - 1)) hxa hm
  obtain ⟨hj0_ge2, _, hsame_U0⟩ : 2 ≤ j₀ ∧ U₀ ≠ univ ∧
      ∀ x ∈ U₀, ∀ y ∈ U₀, T.toGraph.degree x = T.toGraph.degree y := by
    rcases isSplitPair_dichotomy hT.isLR hj0_ge1 (by omega) hsp_j0 with ⟨_, hu, _⟩ | h
    · exact absurd hu hU0_ne_univ
    · exact h
  have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, hdisj_0m, hCr_j1, hπ_j1⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj1_lt (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0)
  rw [Nat.add_sub_cancel, show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] at hπ_j1
  have hCr_j1' : splitClass hT.isLR (j₀ - 1) hj1_lt = U₀ := by convert hCr_j1 using 2; omega
  have hU0_j1 : U₀ ∈ colorPartition T.toGraph (j₀ - 1) := by rw [hπ_j1]; exact mem_insert_self _ _
  have hch_j1 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph (j₀ - 1) :=
    fun k hk ↦ by
      rw [hπ_j1]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
        have hc := congrArg Finset.card e; have h3 := E.card_chainClass_ge_three hk
        rw [T.card_pSet (by omega)] at hc; omega,
        mem_erase.2 ⟨fun e ↦ by
          have hc := congrArg Finset.card e; have h3 := E.card_chainClass_ge_three hk
          rw [T.card_pSet (by omega)] at hc; omega, hch_j0 k hk⟩⟩)
  have hdisj_p_c4 : Disjoint (T.pSet p) (T.c4 0) :=
    disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
  have gP0_ch0 : classDeg T.toGraph (T.pSet 0) (E.chainClass 0) = some 2 := by
    rw [hchain0]
    have g0p : classDeg T.toGraph (T.pSet 0) (T.pSet p) = some 0 :=
      classDeg_symm_zero (T.pSet_nonempty (by omega)) gPp_P0
    simpa using classDeg_union_right hdisj_p_c4 g0p (T.classDeg_P0_c4_zero ha2 hab hb).1
  have gPm_ch0 : classDeg T.toGraph (T.pSet (p - 1)) (E.chainClass 0) = some 1 := by
    rw [hchain0]
    have gmp : classDeg T.toGraph (T.pSet (p - 1)) (T.pSet p) = some 1 :=
      T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl (by omega))
    have gmc : classDeg T.toGraph (T.pSet (p - 1)) (T.c4 0) = some 0 :=
      classDeg_symm_zero (T.pSet_nonempty (by omega)) gc4_Pm
    simpa using classDeg_union_right hdisj_p_c4 gmp gmc
  have hu_ch0 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ -
    1) hj1_lt) (E.chainClass 0) := by
    rw [hCr_j1']
    exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gP0_ch0 gPm_ch0
      (by decide)
  obtain ⟨B', hB'_j1, hB'_ne, _, hsp_B', _, _⟩ :=
    exists_splitPair_partner hT.isLR (by dsimp [j₀]; omega) hj1_lt (hch_j1 0 (Nat.zero_le _)) hu_ch0
  obtain ⟨_, d0, fd0⟩ := isBalancedWrt_iff.1 (isBalancedWrt_of_mem_succ
    (show T.pSet 0 ∈ colorPartition T.toGraph ((j₀ - 1) + 1) by
      rw [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega]; exact hP0_j0) hB'_j1)
  obtain ⟨_, d1, fd1⟩ := isBalancedWrt_iff.1 (isBalancedWrt_of_mem_succ
    (show T.pSet (p - 1) ∈ colorPartition T.toGraph ((j₀ - 1) + 1) by
      rw [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega]; exact hPm_j0) hB'_j1)
  have gP0_B' : classDeg T.toGraph (T.pSet 0) B' = some d0 :=
    classDeg_eq_some_iff.2 ⟨T.pSet_nonempty (by omega), fd0⟩
  have gPm_B' : classDeg T.toGraph (T.pSet (p - 1)) B' = some d1 :=
    classDeg_eq_some_iff.2 ⟨T.pSet_nonempty (by omega), fd1⟩
  have hd1_eq : d1 = d0 + 1 := by
    have heq := (equal_opposite_deg_diff hT.isLR (by dsimp [j₀]; omega) hj1_lt hsp_B'
      (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0)
      gP0_ch0 gP0_B' gPm_ch0 gPm_B').1
    omega
  -- Prove `B' = U₀` by eliminating every other class in `colorPartition (j₀ - 1)`.
  have hB'_eq_U0 : B' = U₀ := by
    have hB'm := hB'_j1; rw [hπ_j1] at hB'm
    rcases mem_insert.1 hB'm with rfl | hBe
    · rfl
    · exfalso
      have hB0 := (mem_erase.1 (mem_erase.1 hBe).2).2
      rw [hπ_j0] at hB0; simp only [mem_union] at hB0
      rcases hB0 with ((hSing | hCh) | hP) | hMt
      · -- `B' = T.singSet s` (`s ∈ E.singAtQ`): `sp s 0 = false, sp s (p-1) = true`.
        obtain ⟨s, hs_flt, rfl⟩ := mem_image.1 hSing
        have hs_nq : E.singQ ≠ some s := (mem_filter.1 hs_flt).2
        have h0s : d0 = (T.sp s 0).toNat := by
          obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
          exact (fd0 x0 hx0).symm.trans ((classDeg_eq_some_iff.1
            (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s).1).2 x0 hx0)
        have hms : d1 = (T.sp s (p - 1)).toNat := by
          obtain ⟨xm, hxm⟩ := T.pSet_nonempty (m := p - 1) (by omega)
          exact (fd1 xm hxm).symm.trans ((classDeg_eq_some_iff.1
            (T.classDeg_pSet_singSet ha2 hab (i := p - 1) (by omega) s).1).2 xm hxm)
        have hsp_s0 : T.sp s 0 = false := by
          cases b0 : T.sp s 0 <;> cases b1 : T.sp s (p - 1) <;>
            simp [b0, b1] at h0s hms ⊢ <;> omega
        have hsp_sm : T.sp s (p - 1) = true := by
          cases b0 : T.sp s 0 <;> cases b1 : T.sp s (p - 1) <;>
            simp [b0, b1] at h0s hms ⊢ <;> omega
        -- `chainClass 0` is balanced wrt `{s}` at `j₀`, so `sp s p = sp s a = sp s b = false`.
        have hs_j0 : T.singSet s ∈ colorPartition T.toGraph j₀ := by
          rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
            mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hs_nq⟩, rfl⟩
        have hbal_ch0_s : IsBalancedWrt T.toGraph (E.chainClass 0) (T.singSet s) := by
          by_contra hnb
          have hu := (isBalancedWrt_or_isUnbalancedWrt
            (E.chainClass_nonempty (Nat.zero_le _)) _).resolve_left hnb
          have hmem := (((lem_work_backwards hT.isLR hT.hcard_gt1 hj0_lt).2
            hj0_ge1 hsp_j0).1 _ hs_j0).1 (by rwa [hCr_eq hj0_lt])
          rcases hmem with e | e <;>
            exact not_mem_pSet_inr_l34 T s _ (by rw [← e]; exact mem_singleton_self _)
        have ep := eq_of_isBalancedWrt_of_subsets hbal_ch0_s (hchain0 ▸ subset_union_left)
          (hchain0 ▸ (subset_union_left.trans subset_union_right))
          (T.classDeg_pSet_singSet ha2 hab (i := p) (by omega) s).1
          (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s).1
        have eb := eq_of_isBalancedWrt_of_subsets hbal_ch0_s
          (hchain0 ▸ (subset_union_left.trans subset_union_right))
          (hchain0 ▸ (subset_union_right.trans subset_union_right))
          (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s).1
          (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s).1
        have hsp_s_ch0 : T.sp s p = false ∧ T.sp s T.a = false ∧ T.sp s T.b = false := by
          cases bp : T.sp s p <;> cases ba : T.sp s T.a <;> cases bb : T.sp s T.b
          · exact ⟨rfl, rfl, rfl⟩
          · exfalso; simp [ba, bb] at eb
          · exfalso; simp [bp, ba] at ep
          · exfalso; simp [bp, ba] at ep
          · exfalso; simp [bp, ba] at ep
          · exfalso; simp [bp, ba] at ep
          · exfalso; simp [ba, bb] at eb
          · exfalso
            have hsub : ({p - 1, p, T.a} : Finset ℕ) ⊆ (range T.nP).filter (fun i ↦ T.sp s i) := by
              intro i hi; simp only [mem_insert, mem_singleton] at hi
              rcases hi with rfl | rfl | rfl <;>
                exact mem_filter.2 ⟨mem_range.2 (by omega), by assumption⟩
            have hle := card_le_card hsub
            rw [card_insert_of_notMem (by simp; omega), card_pair (by omega)] at hle
            have hd_s := T.degree_sing_eq ha2 hab s; have := hmax (.inr s)
            simp only [LRTemplate.singPairCount_eq_card] at hd_s; omega
        let V₁ := E.chainClass 0 ∪ T.singSet s
        have hV1_ne_univ : V₁ ≠ univ := fun e ↦ by
          obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
          rcases mem_union.1 (e ▸ mem_univ x0) with hc | hs'
          · rw [hchain0] at hc; simp only [LRTemplate.c4_eq_union, mem_union] at hc
            rcases hc with h | h | h
            · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 0 ≠ p)) hx0 h
            · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 0 ≠ T.a)) hx0 h
            · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 0 ≠ T.b)) hx0 h
          · exact not_mem_pSet_inr_l34 T s 0 (mem_singleton.1 hs' ▸ hx0)
        have hj0_ge3 : 3 ≤ j₀ := by
          rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega) (by dsimp [j₀]; omega)
              hsp_B' with ⟨_, hu, _⟩ | ⟨h2, _, _⟩
          · exact absurd hu hV1_ne_univ
          · omega
        have hj2_lt : (j₀ - 2) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
        obtain ⟨_, _, hdisj_ch0_s, hCr_j2, hπ_j2⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
          hj2_lt (by simpa [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] using hsp_B')
        rw [Nat.add_sub_cancel, show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] at hπ_j2
        have hCr_j2' : splitClass hT.isLR (j₀ - 2) hj2_lt = V₁ := by convert hCr_j2 using 2; omega
        have hV1_j2 : V₁ ∈ colorPartition T.toGraph (j₀ - 2) := by
          rw [hπ_j2]; exact mem_insert_self _ _
        have hU0_j2 : U₀ ∈ colorPartition T.toGraph (j₀ - 2) := by
          rw [hπ_j2]
          exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
            have hc := congrArg Finset.card e
            rw [card_union_of_disjoint hdisj_0m, T.card_pSet (by omega), T.card_pSet (by omega),
              T.card_singSet] at hc; omega,
            mem_erase.2 ⟨fun e ↦ by
              have hc := congrArg Finset.card e
              rw [card_union_of_disjoint hdisj_0m, T.card_pSet (by omega), T.card_pSet (by omega),
                hchain0, card_union_of_disjoint hdisj_p_c4, T.card_pSet (by omega),
                  LRTemplate.c4_eq_union,
                card_union_of_disjoint (T.pSet_disjoint (by omega)), T.card_pSet (by omega),
                T.card_pSet (by omega)] at hc; omega, hU0_j1⟩⟩)
        have hU0_ne_V1 : U₀ ≠ V₁ := fun e ↦ by
          have hm : (.inr s : LRVertex T) ∈ U₀ :=
            e ▸ mem_union_right _ (mem_singleton_self _)
          rcases mem_union.1 hm with h0 | hm' <;> exact not_mem_pSet_inr_l34 T s _ ‹_›
        have gch0_U0 : classDeg T.toGraph (E.chainClass 0) U₀ = some 1 := by
          rw [hchain0]
          have gp : classDeg T.toGraph (T.pSet p) U₀ = some 1 := by
            simpa using classDeg_union_right hdisj_0m gPp_P0 gPp_Pm
          have gc : classDeg T.toGraph (T.c4 0) U₀ = some 1 := by
            simpa using classDeg_union_right hdisj_0m gc4_P0 gc4_Pm
          exact classDeg_union_left gp gc
        have gs_U0 : classDeg T.toGraph (T.singSet s) U₀ = some 2 := by
          simpa [hsp_s0, hsp_sm] using classDeg_union_right hdisj_0m
            (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s).2
            (T.classDeg_pSet_singSet ha2 hab (i := p - 1) (by omega) s).2
        have gs_V1 : classDeg T.toGraph (T.singSet s) V₁ = some 0 := by
          have g0 : classDeg T.toGraph (T.singSet s) (E.chainClass 0) = some 0 := by
            rw [hchain0]
            simpa [LRTemplate.c4_eq_union, hsp_s_ch0.1, hsp_s_ch0.2.1, hsp_s_ch0.2.2] using
              classDeg_union_right hdisj_p_c4
                (T.classDeg_pSet_singSet ha2 hab (i := p) (by omega) s).2
                (classDeg_union_right (T.pSet_disjoint (by omega))
                  (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s).2
                  (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s).2)
          have g1 : classDeg T.toGraph (T.singSet s) (T.singSet s) = some 0 := by
            rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left, degInto_singleton]; simp
          simpa using classDeg_union_right hdisj_ch0_s g0 g1
        have hbal_ch0_V1 : IsBalancedWrt T.toGraph (E.chainClass 0) V₁ :=
          isBalancedWrt_of_mem_succ (by
            rw [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega]; exact hch_j1 0 (Nat.zero_le _))
            hV1_j2
        obtain ⟨_, dV1, fdV1⟩ := isBalancedWrt_iff.1 hbal_ch0_V1
        have gch0_V1 : classDeg T.toGraph (E.chainClass 0) V₁ = some dV1 :=
          classDeg_eq_some_iff.2 ⟨E.chainClass_nonempty (Nat.zero_le _), fdV1⟩
        obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := T.a) (by omega)
        have hxa_ch0 : xa ∈ E.chainClass 0 := hchain0 ▸ mem_union_right _ (mem_union_left _ hxa)
        have hdV1_ge1 : 1 ≤ dV1 := by
          have hsub : T.pSet T.b ⊆ V₁ :=
            (hchain0 ▸ (subset_union_right.trans subset_union_right)).trans subset_union_left
          have h1 := (classDeg_eq_some_iff.1
            (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl hb1.symm))).2 xa hxa
          have hle := degInto_mono (G := T.toGraph) hsub xa
          rw [fdV1 xa hxa_ch0, h1] at hle; omega
        have hu_U0 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt) U₀ := by
          rw [hCr_j2']
          exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gch0_U0 gs_U0
            (by decide)
        have hu_V1 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt) V₁ := by
          rw [hCr_j2']
          exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gch0_V1 gs_V1
            (by omega)
        by_cases hK : E.lp + E.t = 0
        · -- `E.lp = 0, E.t = 0`: `T.a = p + 1`, so `dV1 ≥ 2`, violating `equal_opposite_deg_diff`.
          have hpa : p + 1 = T.a := by dsimp [p]; omega
          have hdV1_ge2 : 2 ≤ dV1 := by
            have hsub : T.pSet p ∪ T.pSet T.b ⊆ V₁ := union_subset
              ((hchain0 ▸ subset_union_left).trans subset_union_left)
              ((hchain0 ▸ (subset_union_right.trans subset_union_right)).trans subset_union_left)
            have h2 : degInto T.toGraph (T.pSet p ∪ T.pSet T.b) xa = 2 := by
              rw [degInto_union (T.pSet_disjoint (by omega)),
                (classDeg_eq_some_iff.1
                  (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr hpa))).2 xa hxa,
                (classDeg_eq_some_iff.1
                  (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl hb1.symm))).2
                  xa hxa]
            have hle := degInto_mono (G := T.toGraph) hsub xa
            rw [fdV1 xa hxa_ch0, h2] at hle; omega
          obtain ⟨hsp_j2, _, _⟩ := isSplitPair_of_two_unbalanced hT.isLR (by dsimp [j₀]; omega)
            hj2_lt hU0_j2 hV1_j2 hU0_ne_V1 hu_U0 hu_V1
          have heq := (equal_opposite_deg_diff hT.isLR (by dsimp [j₀]; omega) hj2_lt hsp_j2
            (by simpa [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] using hsp_B')
            gch0_U0 gch0_V1 gs_U0 gs_V1).1
          omega
        · -- `0 < E.lp + E.t`: `U₀`, `V₁`, `E.chainClass 1` are 3 unbalanced classes at `j₀ - 2`!
          have hK_pos : 0 < E.lp + E.t := by omega
          have hch1_j2 : E.chainClass 1 ∈ colorPartition T.toGraph (j₀ - 2) := by
            rw [hπ_j2]
            exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
              have hc := congrArg Finset.card e
              have h3 : 3 ≤ (E.chainClass 1).card := E.card_chainClass_ge_three hK_pos
              rw [T.card_singSet] at hc; omega,
              mem_erase.2 ⟨fun e ↦ by have := E.chainClass_inj hK_pos (Nat.zero_le _) e; omega,
                hch_j1 1 hK_pos⟩⟩)
          have hU0_ne_ch1 : U₀ ≠ E.chainClass 1 := fun e ↦ by
            have := congrArg Finset.card e
            rw [card_union_of_disjoint hdisj_0m, T.card_pSet (by omega), T.card_pSet (by omega),
              E.chainClass_card hK_pos] at this
            split_ifs at this <;> omega
          have hV1_ne_ch1 : V₁ ≠ E.chainClass 1 := fun e ↦ by
            have hc := congrArg Finset.card e
            rw [card_union_of_disjoint hdisj_ch0_s, T.card_singSet,
              hchain0, card_union_of_disjoint hdisj_p_c4, T.card_pSet (by omega),
                LRTemplate.c4_eq_union,
              card_union_of_disjoint (T.pSet_disjoint (by omega)), T.card_pSet (by omega),
              T.card_pSet (by omega), E.chainClass_card hK_pos] at hc
            split_ifs at hc <;> omega
          have gch0_ch1 := (E.chainClass_consec hmax (m := 0) hK_pos).1
          have gs_ch1 : classDeg T.toGraph (T.singSet s) (E.chainClass 1) = some 0 := by
            by_cases hlp1 : 1 ≤ E.lp
            · have h1 : E.chainClass 1 = T.c6 E.d E.c (E.lp - 1) := by
                simp [StandardEndData.chainClass_eq_ite, hlp1]
              rw [h1]; simp only [LRTemplate.c6_eq_union]
              obtain ⟨r1, r2, r3⟩ := E.sp_c6_eq_false hmax (by omega : E.lp - 1 < E.lp) s hs_nq
              simpa [r1, r2, r3] using classDeg_union_right
                (disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩)
                (T.classDeg_pSet_singSet ha2 hab (i := E.d - 1 - (E.lp - 1)) (by omega) s).2
                (classDeg_union_right (T.pSet_disjoint (by omega))
                  (T.classDeg_pSet_singSet ha2 hab (i := E.c + (E.lp - 1)) (by omega) s).2
                  (T.classDeg_pSet_singSet ha2 hab (i := T.nP - 1 - (E.lp - 1)) (by omega) s).2)
            · obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
              have h1 : E.chainClass 1 = T.pSet (E.c - 1) ∪ T.singSet sq := by
                simp [StandardEndData.chainClass_eq_ite, show ¬ (1 ≤ E.lp) by omega, hsq]
              have hspec := E.ht1_spec sq hsq
              have hM1_q : T.pSet (E.c - 1) ∪ T.singSet sq ∈ colorPartition T.toGraph E.q := by
                rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp)
              have hs_q1 : T.singSet s ∈ colorPartition T.toGraph (E.q - 1) := by
                rw [E.partition_q_pred]
                exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
                  mem_union_left _ <| mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hs_nq⟩, rfl⟩
              have he := eq_of_isBalancedWrt_of_subsets (isBalancedWrt_of_mem_succ
                (show T.pSet (E.c - 1) ∪ T.singSet sq ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
                  rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hs_q1)
                subset_union_left subset_union_right
                (T.classDeg_pSet_singSet ha2 hab (i := E.c - 1) (by omega) s).1
                (T.classDeg_singSet_singSet ha2 hab sq s)
              have hboth : T.sp s (E.c - 1) = false ∧ T.singEdge sq s = false := by
                cases b1 : T.sp s (E.c - 1) <;> cases b2 : T.singEdge sq s
                · exact ⟨rfl, rfl⟩
                · exfalso; simp [b1, b2] at he
                · exfalso; simp [b1, b2] at he
                · exfalso
                  have hpc : 2 ≤ T.singPairCount s := by
                    have hsub : ({p - 1, E.c - 1} : Finset ℕ) ⊆
                        (range T.nP).filter (fun i ↦ T.sp s i) := by
                      intro i hi; rcases mem_insert.1 hi with rfl | hi'
                      · exact mem_filter.2 ⟨mem_range.2 (by omega), hsp_sm⟩
                      · rw [mem_singleton.1 hi']; exact mem_filter.2 ⟨mem_range.2 (by omega), b1⟩
                    have := card_le_card hsub; rw [card_pair (by omega)] at this; exact this
                  have hss : 1 ≤ T.singSingCount s :=
                    card_pos.2 ⟨sq, mem_filter.2 ⟨mem_univ _, (T.singEdge_symm s sq).trans b2⟩⟩
                  have := T.degree_sing_eq ha2 hab s; have := hmax (.inr s); omega
              rw [h1]
              simpa [hboth.1, (T.singEdge_symm s sq).trans hboth.2] using
                classDeg_union_right (T.pSet_disjoint_singSet _ _)
                  (T.classDeg_pSet_singSet ha2 hab (i := E.c - 1) (by omega) s).2
                  (T.classDeg_singSet_singSet ha2 hab s sq)
          have hu_ch1 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt)
              (E.chainClass 1) := by
            rw [hCr_j2']
            exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gch0_ch1 gs_ch1
              (by have := E.chainStepDeg_pos 0; omega)
          exact not_three_unbalanced hT.isLR (by dsimp [j₀]; omega) hj2_lt hU0_j2 hV1_j2 hch1_j2
            hU0_ne_V1 hU0_ne_ch1 hV1_ne_ch1 hu_U0 hu_V1 hu_ch1
      · -- `B' = E.chainClass k` (`1 ≤ k ≤ E.lp`): `d0 = 0 = d1`, contradicting `d1 = d0 + 1`.
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hCh; rw [mem_Iic] at hk
        by_cases hk0 : k = 0
        · exact hB'_ne (hk0 ▸ rfl)
        · have hk_eq : E.chainClass k = T.c6 E.d E.c (E.lp - k) := by
            simp [StandardEndData.chainClass_eq_ite, hk]
          have hhh : E.lp - k < E.lp := by omega
          have g0 : classDeg T.toGraph (T.pSet 0) (E.chainClass k) = some 0 := by
            rw [hk_eq]; simp only [LRTemplate.c6_eq_union]
            have f1 := (hT.k22_zero_at_zero hmax (E.d - 1 - (E.lp - k))).1
            have f2 := (hT.k22_zero_at_zero hmax (E.c + (E.lp - k))).1
            have f3 := (hT.k22_zero_at_zero hmax (T.nP - 1 - (E.lp - k))).1
            simpa [f1, f2, f3] using classDeg_union_right
              (disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩)
              (T.classDeg_pSet_k22 ha2 hab (i := 0) (j := E.d - 1 - (E.lp - k))
                (by omega) (by omega) (by omega) (by omega) (by omega))
              (classDeg_union_right (T.pSet_disjoint (by omega))
                (T.classDeg_pSet_k22 ha2 hab (i := 0) (j := E.c + (E.lp - k))
                  (by omega) (by omega) (by omega) (by omega) (by omega))
                (T.classDeg_pSet_k22 ha2 hab (i := 0) (j := T.nP - 1 - (E.lp - k))
                  (by omega) (by omega) (by omega) (by omega) (by omega)))
          have g1 : classDeg T.toGraph (T.pSet (p - 1)) (E.chainClass k) = some 0 := by
            rw [hk_eq]; simp only [LRTemplate.c6_eq_union]
            obtain ⟨f1, f2, f3⟩ := E.k22_c6_eq_false hmax hhh (j := p - 1) (by omega)
            simpa [(T.k22_symm _ _).trans f1, (T.k22_symm _ _).trans f2,
              (T.k22_symm _ _).trans f3] using classDeg_union_right
              (disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩)
              (T.classDeg_pSet_k22 ha2 hab (i := p - 1) (j := E.d - 1 - (E.lp - k))
                (by omega) (by omega) (by omega) (by omega) (by omega))
              (classDeg_union_right (T.pSet_disjoint (by omega))
                (T.classDeg_pSet_k22 ha2 hab (i := p - 1) (j := E.c + (E.lp - k))
                  (by omega) (by omega) (by omega) (by omega) (by omega))
                (T.classDeg_pSet_k22 ha2 hab (i := p - 1) (j := T.nP - 1 - (E.lp - k))
                  (by omega) (by omega) (by omega) (by omega) (by omega)))
          have e0 := Option.some.inj (gP0_B'.symm.trans g0)
          have e1 := Option.some.inj (gPm_B'.symm.trans g1)
          omega
      · -- `B' = T.pSet i` (`i = 1` when `p = 3`): `d0 = 1 = d1`, contradicting `d1 = d0 + 1`.
        obtain ⟨i, hi_flt, rfl⟩ := mem_image.1 hP
        obtain ⟨hi_lt, hcond⟩ := mem_filter.1 hi_flt; rw [mem_range] at hi_lt
        have hi_ne0 : i ≠ 0 := fun e ↦ (mem_erase.1 (mem_erase.1 hBe).2).1 (e ▸ rfl)
        have hi_nem : i ≠ p - 1 := fun e ↦ (mem_erase.1 hBe).1 (e ▸ rfl)
        have hp3 : p = 3 := by omega
        have hi1 : i = 1 := by omega
        subst hi1
        have g0 := T.classDeg_pSet_consec ha2 hab (i := 0) (j := 1)
          (by omega) (by omega) (Or.inl rfl)
        have g1 := T.classDeg_pSet_consec ha2 hab (i := p - 1) (j := 1)
          (by omega) (by omega) (Or.inr (by omega))
        have e0 := Option.some.inj (gP0_B'.symm.trans g0)
        have e1 := Option.some.inj (gPm_B'.symm.trans g1)
        omega
      · -- `B' = M_1 = P_{c-1} ∪ {sq}`: `mt_non_singleton_zero` gives `d0 = 0 = d1`!
        simp only [StandardEndData.mt_eq_cases] at hMt
        cases hsq : E.singQ with
        | none => simp [hsq] at hMt
        | some sq =>
          simp only [hsq, mem_singleton] at hMt; subst hMt
          have hP_q1 : ∀ m < p, T.pSet m ∈ colorPartition T.toGraph (E.q - 1) := fun m hm ↦ by
            rw [E.partition_q_pred]
            exact mem_union_left _ <| mem_union_right _ <|
              mem_image.2 ⟨m, mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩, rfl⟩
          have hcard2 : ∀ m < p, 2 ≤ (T.pSet m).card := fun m hm ↦ by
            rw [T.card_pSet (by omega)]
          have hne_M1 : ∀ m < p, T.pSet m ≠ T.pSet (E.c - 1) ∪ T.singSet sq := fun m hm e ↦ by
            have := congrArg Finset.card e
            rw [T.card_pSet (by omega), card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
              T.card_pSet (by omega), T.card_singSet] at this; omega
          have hne_c6 : ∀ m < p, T.pSet m ≠ T.c6 E.d E.c 0 := fun m hm e ↦ by
            have := congrArg Finset.card e; rw [T.card_pSet (by omega)] at this
            have h6 : (T.c6 E.d E.c 0).card = 6 := by
              simpa [StandardEndData.chainClass_eq_ite] using E.chainClass_card (m :=
                E.lp) (by omega)
            omega
          have g0 := (E.mt_non_singleton_zero hmax hsq (hP_q1 0 (by omega)) (hcard2 0 (by omega))
            (hne_M1 0 (by omega)) (hne_c6 0 (by omega))).2
          have g1 := (E.mt_non_singleton_zero hmax hsq (hP_q1 (p - 1) (by omega))
            (hcard2 (p - 1) (by omega)) (hne_M1 (p - 1) (by omega)) (hne_c6 (p - 1) (by omega))).2
          have e0 := Option.some.inj (gP0_B'.symm.trans g0)
          have e1 := Option.some.inj (gPm_B'.symm.trans g1)
          omega
  subst hB'_eq_U0
  have hsp_j1 : IsSplitPair T.toGraph (j₀ - 1) U₀ (E.chainClass 0) := hsp_B'.symm
  -- Step 3: Deduce `T.intr 0 = false` and `T.intr (p - 1) = true` from `d1 = d0 + 1`.
  have hi0_im : T.intr 0 = false ∧ T.intr (p - 1) = true := by
    have g0 : classDeg T.toGraph (T.pSet 0) U₀ =
        some ((T.intr 0).toNat + if p = 2 then 1 else 0) := by
      have g00 := T.classDeg_pSet_self ha2 hab (i := 0) (by omega)
      have g0m : classDeg T.toGraph (T.pSet 0) (T.pSet (p - 1)) =
          some (if p = 2 then 1 else 0) := by
        rcases hp_cases with hp2 | hp3
        · simpa [hp2] using T.classDeg_pSet_consec ha2 hab (i := 0) (j := 1)
            (by omega) (by omega) (Or.inl rfl)
        · simpa [hp3, (hT.k22_zero_at_zero hmax 2).1] using
            T.classDeg_pSet_k22 ha2 hab (i := 0) (j := 2)
              (by omega) (by omega) (by omega) (by omega) (by omega)
      exact classDeg_union_right hdisj_0m g00 g0m
    have gm : classDeg T.toGraph (T.pSet (p - 1)) U₀ =
        some ((if p = 2 then 1 else 0) + (T.intr (p - 1)).toNat) := by
      have gmm := T.classDeg_pSet_self ha2 hab (i := p - 1) (by omega)
      have gm0 : classDeg T.toGraph (T.pSet (p - 1)) (T.pSet 0) =
          some (if p = 2 then 1 else 0) := by
        rcases hp_cases with hp2 | hp3
        · simpa [hp2] using T.classDeg_pSet_consec ha2 hab (i := 1) (j := 0)
            (by omega) (by omega) (Or.inr rfl)
        · simpa [hp3, (hT.k22_zero_at_zero hmax 2).2] using
            T.classDeg_pSet_k22 ha2 hab (i := 2) (j := 0)
              (by omega) (by omega) (by omega) (by omega) (by omega)
      exact classDeg_union_right hdisj_0m gm0 gmm
    have e0 := Option.some.inj (gP0_B'.symm.trans g0)
    have e1 := Option.some.inj (gPm_B'.symm.trans gm)
    cases b0 : T.intr 0 <;> cases b1 : T.intr (p - 1) <;>
      simp [b0, b1] at e0 e1 ⊢ <;> omega
  exact ⟨hb1, hk_pm_b, hsp_j0, hj0_ge2, hsame_U0, hsp_j1, hi0_im.1, hi0_im.2⟩

end L34Setup

end Papers.arxiv_2510_20802
