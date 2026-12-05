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

public import Papers.arxiv_2510_20802.MaxDegreeFourDGT2
public import Papers.arxiv_2510_20802.MaxDegreeFourDGT3
public import Papers.arxiv_2510_20802.MaxDegreeFourDGT11
public import Papers.arxiv_2510_20802.MaxDegreeFourDGT14C

/-!
# Section 5 Case `d ∈ {ℓ + 1, ℓ + 2}`: Lemma 5.14 & Full Aggregator (`MaxDegreeFourDGT14`)

This module finishes **Lemma 5.14** (`StandardEndData.lem_l12_triple_Pa1`, `main.tex:1408-1480`)
and aggregates **Lemmas 5.9–5.14** (`main.tex:1266-1481`) into
`StandardEndData.classify_d_eq_ell_add_12` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DGT14

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

include hmax in
/-- **Lemma 5.14** (`main.tex:1408-1480`): complete classification when `d ∈ {ℓ + 1, ℓ + 2}`,
`T.b = T.a + 2`, and `IsSplitPair (E.q - T.ell - 1) (E.chainClass 0) (P_{a+1})`. -/
theorem StandardEndData.lem_l12_triple_Pa1 (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2)
    (hb2 : T.b = T.a + 2)
    (hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell - 1) (E.chainClass 0) (T.pSet (T.a + 1))) :
    IsClassifiedMax4 T.toGraph := by
  rcases hd12 with hd1 | hd2
  · -- **`E.d = T.ell + 1`**: deduce `0 < E.lp + E.t`, `intr a = intr b = intr 0`,
    -- `E.chainStepDeg 0 = 1`, and split on partner `B'` of `E.chainClass 1` at `j₀ - 1`!
    have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
    obtain ⟨hlp_eq, hc_eq, ha_eq, hj0_ge1, hj0_lt, hchain0, hsp_j0_succ, _, hπ_j0⟩ :=
      E.d_gt_ell_setup (by omega)
    have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
    let j₀ := E.q - T.ell - 1
    let U := E.chainClass 0 ∪ T.pSet (T.a + 1)
    have hp0 : E.d - 1 - T.ell = 0 := by omega
    have hch0_eq : E.chainClass 0 = T.pSet 0 ∪ T.c4 0 := by simpa [hp0] using hchain0
    have hK_pos : 0 < E.lp + E.t := by omega
    have hdisj_0_c4 : Disjoint (T.pSet 0) (T.c4 0) := by
      rw [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
      exact disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
    have hdisj_ch0_a1 : Disjoint (E.chainClass 0) (T.pSet (T.a + 1)) :=
      disjoint_of_mem_colorPartition hsp_j0.mem_left hsp_j0.mem_right hsp_j0.2.1
    -- Derive `T.intr T.a = T.intr 0` and `T.intr T.b = T.intr 0` from `j₀` split!
    have gP0_ch0 : classDeg T.toGraph (T.pSet 0) (E.chainClass 0) =
      some (2 + (T.intr 0).toNat) := by
      rw [hch0_eq]
      have g := classDeg_union_right hdisj_0_c4
        (T.classDeg_pSet_self ha2 hab (i := 0) (by omega))
        (T.classDeg_P0_c4_zero ha2 hab hb).1
      convert g using 2; omega
    have gPa_ch0 : classDeg T.toGraph (T.pSet T.a) (E.chainClass 0) =
        some (1 + (T.intr T.a).toNat) := by
      rw [hch0_eq]
      have g := classDeg_union_right hdisj_0_c4
        (T.classDeg_pSet_P0 ha2 hab hb (Or.inl rfl))
        (by
          rw [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
          exact classDeg_union_right (T.pSet_disjoint (by omega))
            (T.classDeg_pSet_self ha2 hab (i := T.a) (by omega))
            (T.classDeg_pSet_k22 ha2 hab (i := T.a) (j := T.b)
              (by omega) (by omega) (by omega) (by omega) (by omega)))
      rw [(hT.k22_zero_at_a hmax T.b).1] at g; simp only [Bool.toNat_false] at g
      convert g using 2
    have gPb_ch0 : classDeg T.toGraph (T.pSet T.b) (E.chainClass 0) =
        some (1 + (T.intr T.b).toNat) := by
      rw [hch0_eq]
      have g := classDeg_union_right hdisj_0_c4
        (T.classDeg_pSet_P0 ha2 hab hb (Or.inr rfl))
        (by
          rw [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
          exact classDeg_union_right (T.pSet_disjoint (by omega))
            (T.classDeg_pSet_k22 ha2 hab (i := T.b) (j := T.a)
              (by omega) (by omega) (by omega) (by omega) (by omega))
            (T.classDeg_pSet_self ha2 hab (i := T.b) (by omega)))
      rw [(hT.k22_zero_at_a hmax T.b).2] at g; simp only [Bool.toNat_false] at g
      convert g using 2; omega
    have hc4_bal_ch0 : IsBalancedWrt T.toGraph (T.c4 0) (E.chainClass 0) :=
      isBalancedWrt_of_mem_succ (by
        have h := hsp_j0_succ.mem_right
        rwa [show E.q - T.ell = j₀ + 1 by dsimp [j₀]; omega] at h) hsp_j0.mem_left
    have hi_ab_eq : T.intr T.a = T.intr T.b := by
      rw [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero] at hc4_bal_ch0
      have he := eq_of_isBalancedWrt_of_subsets hc4_bal_ch0 subset_union_left subset_union_right
        gPa_ch0 gPb_ch0
      cases b1 : T.intr T.a <;> cases b2 : T.intr T.b <;> simp [b1, b2] at he ⊢
    have gc4_ch0 : classDeg T.toGraph (T.c4 0) (E.chainClass 0) =
        some (1 + (T.intr T.a).toNat) := by
      rw [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
      exact classDeg_union_left gPa_ch0 (hi_ab_eq ▸ gPb_ch0)
    have gP0_Pa1 : classDeg T.toGraph (T.pSet 0) (T.pSet (T.a + 1)) = some 0 := by
      simpa [(hT.k22_zero_at_zero hmax (T.a + 1)).1] using
        T.classDeg_pSet_k22 ha2 hab (i := 0) (j := T.a + 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
    have gc4_Pa1 : classDeg T.toGraph (T.c4 0) (T.pSet (T.a + 1)) = some 1 := by
      rw [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
      exact classDeg_union_left
        (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl rfl))
        (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr (by omega)))
    have hia_eq : T.intr T.a = T.intr 0 := by
      have heq := (equal_opposite_deg_diff hT.isLR hj0_ge1 (by omega) hsp_j0
        (by simpa [hp0, show E.q - T.ell = j₀ + 1 by dsimp [j₀]; omega] using hsp_j0_succ)
        gP0_ch0 gP0_Pa1 gc4_ch0 gc4_Pa1).1
      cases b1 : T.intr T.a <;> cases b0 : T.intr 0 <;> simp [b1, b0] at heq ⊢
    have hib_eq : T.intr T.b = T.intr 0 := hi_ab_eq.symm.trans hia_eq
    -- Unroll to `j₀ - 1`: `U = splitClass (j₀ - 1)` is unbalanced wrt `E.chainClass 1`!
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
    have hU_ne_univ : U ≠ univ := fun e ↦ by
      obtain ⟨z, hz⟩ := E.chainClass_nonempty (m := 1) hK_pos
      rcases mem_union.1 (e ▸ mem_univ z) with h0 | ha1
      · exact Finset.disjoint_left.1
          (disjoint_of_mem_colorPartition (hch_j0 1 hK_pos) hsp_j0.mem_left
            (fun h ↦ by have := E.chainClass_inj hK_pos (Nat.zero_le _) h; omega)) hz h0
      · exact Finset.disjoint_left.1
          (disjoint_of_mem_colorPartition (hch_j0 1 hK_pos) hsp_j0.mem_right (fun h ↦ by
            have hc := congrArg Finset.card h
            have hge := E.card_chainClass_ge_three (m := 1) hK_pos
            rw [T.card_pSet (by omega)] at hc; omega)) hz ha1
    have hj0_ge2 : 2 ≤ j₀ := by
      rcases isSplitPair_dichotomy hT.isLR hj0_ge1 (by omega) hsp_j0 with
        ⟨_, hu, _⟩ | ⟨h2, _, _⟩
      · exact absurd hu hU_ne_univ
      · exact h2
    have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
    obtain ⟨_, _, _, hCr_j1, hπ_j1⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
      hj1_lt (by rw [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega]; exact hsp_j0)
    rw [Nat.add_sub_cancel, show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] at hπ_j1
    have hCr_j1' : splitClass hT.isLR (j₀ - 1) hj1_lt = U := by
      simpa only [Nat.add_sub_cancel] using hCr_j1
    have hU_j1 : U ∈ colorPartition T.toGraph (j₀ - 1) := by rw [hπ_j1]; exact mem_insert_self _ _
    have hch1_j1 : E.chainClass 1 ∈ colorPartition T.toGraph (j₀ - 1) := by
      rw [hπ_j1]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
        have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three (m := 1) hK_pos
        rw [T.card_pSet (by omega)] at hc; omega,
        mem_erase.2 ⟨fun e ↦ by have := E.chainClass_inj hK_pos (Nat.zero_le _) e; omega,
          hch_j0 1 hK_pos⟩⟩)
    have gPa1_ch : ∀ k, 1 ≤ k → k ≤ E.lp + E.t →
        classDeg T.toGraph (T.pSet (T.a + 1)) (E.chainClass k) = some 0 := fun k hk1 hk2 ↦ by
      by_cases hkl : k ≤ E.lp
      · exact (E.chainClass_other_zero hmax (j := j₀) (by dsimp [j₀]; omega) hch_j0 hk1 hkl
          hsp_j0.mem_right
          (fun e ↦ by
            have hc := congrArg Finset.card e
            have hge := E.card_chainClass_ge_three (m := k - 1) (by omega)
            rw [T.card_pSet (by omega)] at hc; omega)
          (fun e ↦ by
            have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three hk2
            rw [T.card_pSet (by omega)] at hc; omega)
          (fun hlt e ↦ by
            have hc := congrArg Finset.card e
            have hge := E.card_chainClass_ge_three (m := k + 1) (by omega)
            rw [T.card_pSet (by omega)] at hc; omega)).2
      · have ht1 : E.t = 1 := by have := E.ht; omega
        have hk_eq : k = E.lp + 1 := by omega
        subst hk_eq
        exact (E.chainClass_end_non_singleton_zero hmax (j := j₀) (by dsimp [j₀]; omega) ht1
          hch_j0 hsp_j0.mem_right (fun y hy ↦ by
            have hPa1_q1 : T.pSet (T.a + 1) ∈ colorPartition T.toGraph (E.q - 1) := by
              rw [E.partition_q_pred]
              exact mem_union_left _ <| mem_union_right _ <| mem_image.2 ⟨T.a + 1,
                mem_filter.2 ⟨mem_range.2 (by omega), Or.inr (by omega)⟩, rfl⟩
            rw [eq_colorClass_of_mem hPa1_q1 hy, T.card_pSet (by omega)])
          (fun e ↦ by
            have hc := congrArg Finset.card e
            have hge := E.card_chainClass_ge_three (m := E.lp) (by omega)
            rw [T.card_pSet (by omega)] at hc; omega)
          (fun e ↦ by
            have hc := congrArg Finset.card e
            have hge := E.card_chainClass_ge_three (m := E.lp + 1) (by omega)
            rw [T.card_pSet (by omega)] at hc; omega)).2
    have hstep_pos : 1 ≤ E.chainStepDeg 0 := E.chainStepDeg_pos 0
    have hu_ch1 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 1) hj1_lt)
        (E.chainClass 1) := by
      rw [hCr_j1']
      exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
        (E.chainClass_consec hmax (m := 0) hK_pos).1 (gPa1_ch 1 le_rfl hK_pos) (by omega)
    obtain ⟨_, _, A₁, B₁, hsp_j1_raw, hA1m, hB1m, hdisj_A1B1, _, _, _⟩ :=
      splitClass_spec hT.isLR (i := j₀ - 2) (by dsimp [j₀]; omega)
    rw [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] at hsp_j1_raw hA1m hB1m
    have hunb_j1 := ((lem_work_backwards hT.isLR hT.hcard_gt1 hj1_lt).2
      (by dsimp [j₀]; omega) hsp_j1_raw).1
    have hch1_in : E.chainClass 1 = A₁ ∨ E.chainClass 1 = B₁ := (hunb_j1 _ hch1_j1).1 hu_ch1
    obtain ⟨B', hB'm, hsp_j1, hne_ch1_B'⟩ :
        ∃ B', B' ∈ colorPartition T.toGraph (j₀ - 1) ∧
          IsSplitPair T.toGraph (j₀ - 1) (E.chainClass 1) B' ∧ E.chainClass 1 ≠ B' := by
      rcases hch1_in with rfl | rfl
      · exact ⟨B₁, hB1m, hsp_j1_raw, fun e ↦ Finset.disjoint_left.1 hdisj_A1B1
          (nonempty_of_mem_colorPartition hA1m).choose_spec
          (e ▸ (nonempty_of_mem_colorPartition hA1m).choose_spec)⟩
      · exact ⟨A₁, hA1m, hsp_j1_raw.symm, fun e ↦ Finset.disjoint_left.1 hdisj_A1B1
          (nonempty_of_mem_colorPartition hA1m).choose_spec
          (e.symm ▸ (nonempty_of_mem_colorPartition hA1m).choose_spec)⟩
    obtain ⟨_, dch0_B', fch0_B'⟩ := isBalancedWrt_iff.1 (isBalancedWrt_of_mem_succ
      (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0.mem_left) hB'm)
    obtain ⟨_, dPa1_B', fPa1_B'⟩ := isBalancedWrt_iff.1 (isBalancedWrt_of_mem_succ
      (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0.mem_right) hB'm)
    have gch0_B' : classDeg T.toGraph (E.chainClass 0) B' = some dch0_B' :=
      classDeg_eq_some_iff.2 ⟨E.chainClass_nonempty (Nat.zero_le _), fch0_B'⟩
    have gPa1_B' : classDeg T.toGraph (T.pSet (T.a + 1)) B' = some dPa1_B' :=
      classDeg_eq_some_iff.2 ⟨T.pSet_nonempty (by omega), fPa1_B'⟩
    have hdiff_B' : dPa1_B' = dch0_B' + E.chainStepDeg 0 := by
      have heq := (equal_opposite_deg_diff hT.isLR (by dsimp [j₀]; omega) hj1_lt hsp_j1
        (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0)
        (E.chainClass_consec hmax (m := 0) hK_pos).1 gch0_B'
        (gPa1_ch 1 le_rfl hK_pos) gPa1_B').1
      omega
    have gch0_U : classDeg T.toGraph (E.chainClass 0) U = some (2 + (T.intr 0).toNat) := by
      rw [hch0_eq]
      refine classDeg_union_left ?_ ?_
      · simpa using classDeg_union_right hdisj_ch0_a1 gP0_ch0 gP0_Pa1
      · have g := classDeg_union_right hdisj_ch0_a1 (hia_eq ▸ gc4_ch0) gc4_Pa1
        convert g using 2; omega
    have gPa1_U : classDeg T.toGraph (T.pSet (T.a + 1)) U =
        some (2 + (T.intr (T.a + 1)).toNat) := by
      have g1 : classDeg T.toGraph (T.pSet (T.a + 1)) (E.chainClass 0) = some 2 := by
        rw [hch0_eq]
        simpa [(hT.k22_zero_at_zero hmax (T.a + 1)).2] using classDeg_union_right hdisj_0_c4
          (T.classDeg_pSet_k22 ha2 hab (i := T.a + 1) (j := 0)
            (by omega) (by omega) (by omega) (by omega) (by omega))
          (by
            rw [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
            exact classDeg_union_right (T.pSet_disjoint (by omega))
              (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr rfl))
              (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl (by omega))))
      exact classDeg_union_right hdisj_ch0_a1 g1
        (T.classDeg_pSet_self ha2 hab (i := T.a + 1) (by omega))
    -- Classify `B' ∈ colorPartition (j₀ - 1)`: must be `U` or `{s} ∈ E.singAtQ`!
    have hB'm' := hB'm; rw [hπ_j1] at hB'm'
    rcases mem_insert.1 hB'm' with rfl | hBe1
    · -- **`B' = U`**: forces `E.chainStepDeg 0 = 1`, `intr 0 = intr a = intr b = false`,
      -- `intr (a+1) = true`!
      have hd0 := Option.some.inj (gch0_B'.symm.trans gch0_U)
      have hda1 := Option.some.inj (gPa1_B'.symm.trans gPa1_U)
      have hstep0 : E.chainStepDeg 0 = 1 := by
        cases b0 : T.intr 0 <;> cases b1 : T.intr (T.a + 1) <;>
          simp only [b0, b1, Bool.toNat_true, Bool.toNat_false] at hd0 hda1 <;> omega
      have hi0 : T.intr 0 = false := by
        cases b0 : T.intr 0 <;> cases b1 : T.intr (T.a + 1) <;>
          simp only [b0, b1, Bool.toNat_true, Bool.toNat_false] at hd0 hda1 <;>
            first | rfl | omega
      have hia1 : T.intr (T.a + 1) = true := by
        cases b1 : T.intr (T.a + 1) <;>
          simp only [hi0, b1, Bool.toNat_true, Bool.toNat_false] at hd0 hda1 <;>
            first | rfl | omega
      exact E.lem_l12_triple_Pa1_d1_self hmax hd1 hb2 hsp_j0 hK_pos hstep0 hi0
        (hia_eq.trans hi0) (hib_eq.trans hi0) hia1 hsp_j1.symm
    · have hB0 := (mem_erase.1 (mem_erase.1 hBe1).2).2
      rw [hπ_j0] at hB0
      simp only [mem_union] at hB0
      rcases hB0 with ((hSing | hCh) | hP) | hMt
      · -- **`B' = {s} ∈ E.singAtQ`**: forces `E.chainStepDeg 0 = 1`, `intr (a+1) = intr 0`,
        -- `sp s (a+1) = true`!
        obtain ⟨s, hs_f, rfl⟩ := mem_image.1 hSing
        have hs_nq : E.singQ ≠ some s := (mem_filter.1 hs_f).2
        obtain ⟨xa1, hxa1⟩ := T.pSet_nonempty (m := T.a + 1) (by omega)
        have hda1_le : dPa1_B' = (T.sp s (T.a + 1)).toNat :=
          (fPa1_B' xa1 hxa1).symm.trans
            ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
              T.a + 1) (by omega) s).1).2
              xa1 hxa1)
        have hstep0 : E.chainStepDeg 0 = 1 := by
          cases b : T.sp s (T.a + 1) <;>
            simp only [b, Bool.toNat_true, Bool.toNat_false] at hda1_le <;> omega
        have hsp_sa1 : T.sp s (T.a + 1) = true := by
          cases b : T.sp s (T.a + 1) <;>
            simp only [b, Bool.toNat_true, Bool.toNat_false] at hda1_le <;> first | rfl | omega
        have hdch0_0 : dch0_B' = 0 := by
          rw [hsp_sa1] at hda1_le; simp only [Bool.toNat_true] at hda1_le; omega
        have hsp_s_ch0 : T.sp s 0 = false ∧ T.sp s T.a = false ∧ T.sp s T.b = false := by
          obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
          obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := T.a) (by omega)
          obtain ⟨xb, hxb⟩ := T.pSet_nonempty (m := T.b) (by omega)
          have e0 := (fch0_B' x0 (hch0_eq ▸ mem_union_left _ hx0)).symm.trans
            ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
              0) (by omega) s).1).2 x0 hx0)
          have ea := (fch0_B' xa (by
              rw [hch0_eq, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
              exact mem_union_right _ (mem_union_left _ hxa))).symm.trans
            ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
              T.a) (by omega) s).1).2 xa hxa)
          have eb := (fch0_B' xb (by
              rw [hch0_eq, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
              exact mem_union_right _ (mem_union_right _ hxb))).symm.trans
            ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
              T.b) (by omega) s).1).2 xb hxb)
          exact ⟨by cases b : T.sp s 0 <;> simp [b, hdch0_0] at e0 ⊢,
            by cases b : T.sp s T.a <;> simp [b, hdch0_0] at ea ⊢,
            by cases b : T.sp s T.b <;> simp [b, hdch0_0] at eb ⊢⟩
        have hia1_eq : T.intr (T.a + 1) = T.intr 0 := by
          have hbal : IsBalancedWrt T.toGraph U U := by
            by_contra hnb
            have hu := (isBalancedWrt_or_isUnbalancedWrt ⟨xa1,
              mem_union_right _ hxa1⟩ U).resolve_left hnb
            have hiff := ((lem_work_backwards hT.isLR hT.hcard_gt1 hj1_lt).2
              (by dsimp [j₀]; omega) hsp_j1).1 U hU_j1
            rw [hCr_j1'] at hiff
            rcases hiff.1 hu with e | e
            · have := congrArg Finset.card e
              rw [card_union_of_disjoint hdisj_ch0_a1, E.chainClass_card (Nat.zero_le _),
                E.chainClass_card hK_pos, T.card_pSet (by omega)] at this
              split_ifs at this <;> omega
            · have := congrArg Finset.card e
              rw [card_union_of_disjoint hdisj_ch0_a1, E.chainClass_card (Nat.zero_le _),
                T.card_pSet (by omega), T.card_singSet] at this; omega
          have he := eq_of_isBalancedWrt_of_subsets hbal subset_union_left subset_union_right
            gch0_U gPa1_U
          cases b1 : T.intr (T.a + 1) <;> cases b0 : T.intr 0 <;> simp [b1, b0] at he ⊢
        exact E.lem_l12_triple_Pa1_d1_sing hmax hd1 hb2 hsp_j0 hK_pos hstep0
          ⟨hia_eq, hib_eq, hia1_eq⟩ hs_nq hsp_j1
          ⟨hsp_sa1, hsp_s_ch0.1, hsp_s_ch0.2.1, hsp_s_ch0.2.2⟩
      · -- `B' = E.chainClass k`: `gPa1_ch` gives `dPa1_B' = 0`, contradicting `hdiff_B'`!
        exfalso
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hCh; rw [mem_Iic] at hk
        by_cases hk0 : k = 0
        · exact (mem_erase.1 (mem_erase.1 hBe1).2).1 (hk0 ▸ rfl)
        · have h0 := Option.some.inj (gPa1_B'.symm.trans (gPa1_ch k (by omega) (by omega))); omega
      · -- `B' = T.pSet i`: must be `i = T.a + 1`, erased!
        exfalso
        obtain ⟨i, hi_f, rfl⟩ := mem_image.1 hP
        obtain ⟨hi_lt, hcond⟩ := mem_filter.1 hi_f; rw [mem_range] at hi_lt
        have hi : i = T.a + 1 := by omega
        exact (mem_erase.1 hBe1).1 (hi ▸ rfl)
      · -- `B' ∈ E.mt`: `E.chainClass (E.lp + 1)` has `gPa1_ch = some 0`, contradiction!
        exfalso
        simp only [StandardEndData.mt_eq_cases] at hMt
        cases hsq : E.singQ with
        | none => simp [hsq] at hMt
        | some sq =>
          simp only [hsq, mem_singleton] at hMt; subst hMt
          have ht1 : E.t = 1 := (E.ht1_spec sq hsq).1
          have hch_end : E.chainClass (E.lp + 1) = T.pSet (E.c - 1) ∪ T.singSet sq := by
            simp [StandardEndData.chainClass_eq_ite, show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq]
          have h0 := Option.some.inj (gPa1_B'.symm.trans (hch_end ▸ gPa1_ch (E.lp + 1)
            (by omega) (by omega)))
          omega
  · exact E.lem_l12_triple_Pa1_d2 hmax hd2 hb2 hsp_j0

include hmax in
/-- Complete classification of the `d ∈ {ℓ + 1, ℓ + 2}` branch of Section 5 (Lemmas 5.9–5.14,
`main.tex:1266-1481`) under `max deg ≤ 4`. -/
theorem StandardEndData.classify_d_eq_ell_add_12 (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, hj0_ge1, hj0_lt, hchain0, hsp_j0_succ, _, _⟩ :=
    E.d_gt_ell_setup (by omega)
  let j₀ := E.q - T.ell - 1
  obtain ⟨A, B, hsp, hAm, hBm, hne, hunb, hA, hB, _⟩ := E.lem_l12_AB hmax hd12
  -- Helper: dispatch `IsSplitPair j₀ (E.chainClass 0) {s₀}` via Lemma 5.12 or Lemma 5.13!
  have hdispatch_ch0_sing : ∀ {s₀ : Fin T.nS}, T.singSet s₀ ∈ E.singAtQ →
      IsSplitPair T.toGraph j₀ (E.chainClass 0) (T.singSet s₀) →
      IsUnbalancedWrt T.toGraph (E.chainClass 0) (T.singSet s₀) →
      IsClassifiedMax4 T.toGraph := fun {s₀} hs₀_q hsp_cs hu_cs ↦ by
    have hp_lt : E.d - 1 - T.ell < T.nP := by omega
    cases hspa : T.sp s₀ T.a
    · cases hspp : T.sp s₀ (E.d - 1 - T.ell)
      · -- Both `sp s₀ a = false` and `sp s₀ p = false`: check `sp s₀ b` via `c4 0` balance!
        exfalso
        have hbal_c4 : IsBalancedWrt T.toGraph (T.c4 0) (T.singSet s₀) :=
          isBalancedWrt_of_mem_succ (by
            have h := hsp_j0_succ.mem_right
            rwa [show E.q - T.ell = j₀ + 1 by dsimp [j₀]; omega] at h) hsp_cs.mem_right
        rw [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero] at hbal_c4
        have he := eq_of_isBalancedWrt_of_subsets hbal_c4 subset_union_left subset_union_right
          (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s₀).1
          (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s₀).1
        have hspb : T.sp s₀ T.b = false := by
          cases b : T.sp s₀ T.b <;> simp [hspa, b] at he ⊢
        have g0 : classDeg T.toGraph (E.chainClass 0) (T.singSet s₀) = some 0 := by
          rw [hchain0, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
          exact classDeg_union_left
            (by simpa [hspp] using
              (T.classDeg_pSet_singSet ha2 hab (i := E.d - 1 - T.ell) hp_lt s₀).1)
            (classDeg_union_left
              (by simpa [hspa] using (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s₀).1)
              (by simpa [hspb] using (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s₀).1))
        exact not_isBalancedWrt_of_isUnbalancedWrt hu_cs (isBalancedWrt_of_classDeg_some g0)
      · exact (E.lem_l12_singleton_adj_Pdl hmax hd12 hs₀_q hsp_cs hspp).elim
    · exact E.lem_l12_singleton_adj_XX hmax hd12 hs₀_q hsp_cs hspa
  rcases hA with rfl | ⟨hb2, rfl⟩ | hAs
  · rcases hB with hB0 | ⟨hb2, rfl⟩ | hBs
    · exact absurd hB0.symm hne
    · exact E.lem_l12_triple_Pa1 hmax hd12 hb2 hsp
    · obtain ⟨s₀, _, rfl⟩ := mem_image.1 hBs
      exact hdispatch_ch0_sing hBs hsp ((hunb _ hBm).2 (Or.inr rfl))
  · rcases hB with rfl | ⟨_, hBp⟩ | hBs
    · exact E.lem_l12_triple_Pa1 hmax hd12 hb2 hsp.symm
    · exact absurd hBp.symm hne
    · obtain ⟨s₀, _, rfl⟩ := mem_image.1 hBs
      exact E.lem_l12_Pa1_singleton hmax hd12 hb2 hBs hsp
  · obtain ⟨s₁, _, rfl⟩ := mem_image.1 hAs
    rcases hB with rfl | ⟨hb2, rfl⟩ | hBs
    · exact hdispatch_ch0_sing hAs hsp.symm ((hunb _ hAm).2 (Or.inl rfl))
    · exact E.lem_l12_Pa1_singleton hmax hd12 hb2 hAs hsp.symm
    · obtain ⟨s₂, _, rfl⟩ := mem_image.1 hBs
      exact (E.lem_l12_two_singletons hmax hd12 hAs hBs hsp).elim

end DGT14

end Papers.arxiv_2510_20802
