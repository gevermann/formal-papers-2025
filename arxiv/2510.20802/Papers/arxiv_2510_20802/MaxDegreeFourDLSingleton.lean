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


public import Papers.arxiv_2510_20802.MaxDegreeFourDL1

/-!
# Section 5 Case `d = ℓ`, Lemma 5.7 (`MaxDegreeFourDLSingleton`)

This module formalizes **Lemma 5.7** (`lem:dldegnot23`, `main.tex:1044-1084`) under standard
Lean axioms: when `E.d = T.ell` and `B₀ ∈ E.singAtQ`, `T.toGraph` is isomorphic to
`sporadicDeg34 0`, `sporadicDeg24 0`, or `sporadicDeg24 1`.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DLSingleton

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

include hmax in
theorem StandardEndData.lem_d_eq_l_singleton (hd : E.d = T.ell) {B₀ : Finset (LRVertex T)}
    (hB₀_sing : B₀ ∈ E.singAtQ)
    (hsp_B₀ : IsSplitPair T.toGraph (E.q - T.ell) (T.c4 0) B₀)
    (hdiff : ∃ d₀, classDeg T.toGraph (T.pSet 0) B₀ = some d₀ ∧
      classDeg T.toGraph (T.c4 1) B₀ = some (d₀ + 1)) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt; have hbd := hT.hb_dist
  obtain ⟨hell_pos, hlp_eq, hc_eq, ha_eq, hj0_eq, hj0_ge1, hj0_lt, hchain0, hsp_j0, hπ_j0⟩ :=
    E.d_eq_ell_setup hd
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨s₀, hs₀_flt, rfl⟩ := mem_image.1 hB₀_sing
  have hs₀_ne_sq : E.singQ ≠ some s₀ := (mem_filter.1 hs₀_flt).2
  obtain ⟨d₀, gp0_s0, gc41_s0⟩ := hdiff
  have hd0_eq : d₀ = (T.sp s₀ 0).toNat :=
    Option.some.inj (gp0_s0.symm.trans (T.classDeg_pSet_singSet ha2 hab (by omega) s₀).1)
  have hd1_a1 : d₀ + 1 = (T.sp s₀ (T.a - 1)).toNat := by
    obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a - 1) (by omega)
    exact ((classDeg_eq_some_iff.1 gc41_s0).2 x (mem_union_left _ hx)).symm.trans
      ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (by omega) s₀).1).2 x hx)
  have hd1_b1 : d₀ + 1 = (T.sp s₀ (T.b + 1)).toNat := by
    obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.b + 1) (by omega)
    exact ((classDeg_eq_some_iff.1 gc41_s0).2 x (mem_union_right _ hx)).symm.trans
      ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (by omega) s₀).1).2 x hx)
  have hsp_s0_0 : T.sp s₀ 0 = false := by
    cases b : T.sp s₀ 0 <;> cases c : T.sp s₀ (T.a - 1) <;> simp [b, c] at hd0_eq hd1_a1 ⊢; omega
  have hsp_s0_a1 : T.sp s₀ (T.a - 1) = true := by
    cases c : T.sp s₀ (T.a - 1) <;> simp [hsp_s0_0, c] at hd0_eq hd1_a1 ⊢
  have hsp_s0_b1 : T.sp s₀ (T.b + 1) = true := by
    cases c : T.sp s₀ (T.b + 1) <;> simp [hsp_s0_0, c] at hd0_eq hd1_b1 ⊢
  obtain ⟨hdeg_s0, hsp_s0_other, hse_s0⟩ :=
    hT.sing_full_of_two_pairs hmax (by omega : T.a - 1 ≠ T.b + 1) hsp_s0_a1 hsp_s0_b1
  let j₀ := E.q - T.ell
  have hj0_ge2 : 2 ≤ j₀ := by
    have hm1 : T.c4 0 ∈ colorPartition T.toGraph j₀ := hsp_B₀.mem_left
    have hm2 : T.singSet s₀ ∈ colorPartition T.toGraph j₀ := by
      rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
        mem_union_left _ <| mem_image_of_mem _ hs₀_flt
    have hm3 : E.chainClass 0 ∈ colorPartition T.toGraph j₀ := by
      rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨0, mem_Iic.2 (Nat.zero_le _), rfl⟩
    have hcard_c4 : (T.c4 0).card = 4 := by
      simp only [LRTemplate.c4_eq_union]; rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
        T.card_pSet (by omega), T.card_pSet (by omega)]
    have ne12 : T.c4 0 ≠ T.singSet s₀ := fun e ↦ by
      have hc := congrArg Finset.card e; rw [hcard_c4, T.card_singSet] at hc; omega
    have ne13 : T.c4 0 ≠ E.chainClass 0 := fun e ↦ by
      have hc := congrArg Finset.card e
      rw [hcard_c4, E.chainClass_card (Nat.zero_le _)] at hc; simp at hc
    have ne23 : T.singSet s₀ ≠ E.chainClass 0 := fun e ↦ by
      have hc := congrArg Finset.card e
      rw [T.card_singSet, E.chainClass_card (Nat.zero_le _)] at hc; simp at hc
    have hsub : ({T.c4 0, T.singSet s₀, E.chainClass 0} : Finset _) ⊆
        colorPartition T.toGraph j₀ := by
      intro X hX; simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl | rfl; exacts [hm1, hm2, hm3]
    have hle := card_le_card hsub
    rw [card_insert_of_notMem (by simp [ne12, ne13]), card_pair ne23,
      card_colorPartition_eq hT.isLR (by omega)] at hle
    omega
  have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by omega
  have hj1_add : (j₀ - 1) + 1 = j₀ := by omega
  obtain ⟨_, _, hdisj_c4s, hCr_j1, hπ_j1⟩ :=
    splitClass_eq_union_of_isSplitPair hT.isLR hj1_lt (by simpa [hj1_add] using hsp_B₀)
  rw [hj1_add] at hπ_j1
  let Cs := T.c4 0 ∪ T.singSet s₀
  have hCs_mem : Cs ∈ colorPartition T.toGraph (j₀ - 1) := by
    rw [hπ_j1]; exact mem_insert_self _ _
  have hdeg_Cs4 : ∀ x ∈ Cs, T.toGraph.degree x = 4 := fun x hx ↦
    (degree_eq_of_mem_colorPartition (by omega) hCs_mem hx
      (mem_union_right _ (mem_singleton_self _))).trans hdeg_s0
  have gc40_ch0 : classDeg T.toGraph (T.c4 0) (E.chainClass 0) = some 2 := by
    rw [hchain0]
    have hd_p0_c41 : Disjoint (T.pSet 0) (T.c4 1) :=
      disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
    exact classDeg_union_right hd_p0_c41 (T.classDeg_P0_c4_zero ha2 hab hb).2
      (E.c4_all_consec_false hmax hell_pos).2.2.1
  have gs0_ch0 : classDeg T.toGraph (T.singSet s₀) (E.chainClass 0) = some 4 := by
    rw [hchain0]; simp only [LRTemplate.c4_eq_union]
    have d1 : Disjoint (T.pSet 0) (T.pSet (T.a - 1) ∪ T.pSet (T.b + 1)) :=
      disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
    have d2 : Disjoint (T.pSet (T.a - 1)) (T.pSet (T.b + 1)) := T.pSet_disjoint (by omega)
    simpa [hsp_s0_0, hsp_s0_a1, hsp_s0_b1] using
      classDeg_union_right d1 (T.classDeg_pSet_singSet ha2 hab (by omega) s₀).2
        (classDeg_union_right d2 (T.classDeg_pSet_singSet ha2 hab (by omega) s₀).2
          (T.classDeg_pSet_singSet ha2 hab (by omega) s₀).2)
  have hch0_mem_j1 : E.chainClass 0 ∈ colorPartition T.toGraph (j₀ - 1) := by
    rw [hπ_j1]
    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
    · have hc := congrArg Finset.card e
      rw [E.chainClass_card (Nat.zero_le _), T.card_singSet] at hc; simp at hc
    · have hc := congrArg Finset.card e
      rw [E.chainClass_card (Nat.zero_le _)] at hc
      simp only [LRTemplate.c4_eq_union] at hc
      rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
        T.card_pSet (by omega), T.card_pSet (by omega)] at hc; simp at hc
    · rw [hπ_j0]
      exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨0, mem_Iic.2 (Nat.zero_le _), rfl⟩
  have hCr_j1' : splitClass hT.isLR (j₀ - 1) hj1_lt = Cs := by convert hCr_j1 using 2; omega
  have hsub_j1 : T.c4 0 ⊆ splitClass hT.isLR (j₀ - 1) hj1_lt ∧
      T.singSet s₀ ⊆ splitClass hT.isLR (j₀ - 1) hj1_lt := by
    rw [hCr_j1']; exact ⟨subset_union_left, subset_union_right⟩
  have hu_ch0 := isUnbalancedWrt_of_subsets hsub_j1.1 hsub_j1.2 gc40_ch0 gs0_ch0 (by decide)
  obtain ⟨B₁, hB₁_mem, hB₁_ne, _, hsp_B1, _, _⟩ :=
    exists_splitPair_partner hT.isLR (by omega : 0 < j₀ - 1) hj1_lt hch0_mem_j1 hu_ch0
  have hs0_zero_ext : ∀ C ∈ colorPartition T.toGraph (j₀ - 1), C ≠ E.chainClass 0 →
      classDeg T.toGraph (T.singSet s₀) C = some 0 := fun C hC hne ↦ by
    have hd_cl : degInto T.toGraph (E.chainClass 0) (.inr s₀) = T.toGraph.degree (.inr s₀) :=
      ((classDeg_eq_some_iff.1 gs0_ch0).2 (.inr s₀) (mem_singleton_self _)).trans hdeg_s0.symm
    exact classDeg_eq_some_iff.2 ⟨singleton_nonempty _, fun x hx ↦ by
      rw [mem_singleton.1 hx]
      exact (adj_mem_and_degInto_zero_of_degInto_eq_degree hd_cl).2 C
        (disjoint_of_mem_colorPartition hch0_mem_j1 hC hne.symm)⟩
  obtain ⟨_, dc4_B1, fdc4_B1⟩ := isBalancedWrt_iff.1
    (isBalancedWrt_of_mem_succ (by simpa [hj1_add] using hsp_B₀.mem_left) hB₁_mem)
  have gc40_B1_raw : classDeg T.toGraph (T.c4 0) B₁ = some dc4_B1 :=
    classDeg_eq_some_iff.2 ⟨nonempty_of_mem_colorPartition hsp_B₀.mem_left, fdc4_B1⟩
  have gs0_B1 := hs0_zero_ext B₁ hB₁_mem hB₁_ne
  have heod1 := (equal_opposite_deg_diff hT.isLR (by omega : 0 < j₀ - 1) hj1_lt
    hsp_B1 (by simpa [hj1_add] using hsp_B₀) gc40_ch0 gc40_B1_raw gs0_ch0 gs0_B1).1
  have gc40_B1 : classDeg T.toGraph (T.c4 0) B₁ = some 2 := by
    have : dc4_B1 = 2 := by omega
    exact this ▸ gc40_B1_raw
  have hc40_closed : ∀ x ∈ T.c4 0,
      degInto T.toGraph (E.chainClass 0 ∪ B₁) x = T.toGraph.degree x := fun x hx ↦ by
    rw [degInto_union (disjoint_of_mem_colorPartition hch0_mem_j1 hB₁_mem hB₁_ne.symm),
      (classDeg_eq_some_iff.1 gc40_ch0).2 x hx,
      (classDeg_eq_some_iff.1 gc40_B1).2 x hx, hdeg_Cs4 x (mem_union_left _ hx)]
  have hb_eq : T.b = T.a + 1 := by
    rcases hbd with hb1 | hb2
    · exact hb1
    · exfalso
      have ha1_mem_j1 : T.pSet (T.a + 1) ∈ colorPartition T.toGraph (j₀ - 1) := by
        rw [hπ_j1]
        refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
        · have hc := congrArg Finset.card e; rw [T.card_pSet (by omega), T.card_singSet] at hc
          omega
        · have hc := congrArg Finset.card e; rw [T.card_pSet (by omega)] at hc
          simp only [LRTemplate.c4_eq_union] at hc
          rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
            T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega
        · rw [hπ_j0]; simp [hb2]
      have gc40_a1 : classDeg T.toGraph (T.c4 0) (T.pSet (T.a + 1)) = some 1 :=
        classDeg_union_left
          (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl rfl))
          (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr (by omega)))
      by_cases heB : T.pSet (T.a + 1) = B₁
      · rw [heB] at gc40_a1; have := gc40_a1.symm.trans gc40_B1; simp at this
      · have hne0 : T.pSet (T.a + 1) ≠ E.chainClass 0 := fun e ↦ by
          have hc := congrArg Finset.card e
          rw [T.card_pSet (by omega), E.chainClass_card (Nat.zero_le _)] at hc; simp at hc
        obtain ⟨x₀, hx₀⟩ := nonempty_of_mem_colorPartition hsp_B₀.mem_left
        have g0 := (adj_mem_and_degInto_zero_of_degInto_eq_degree (hc40_closed x₀ hx₀)).2
          (T.pSet (T.a + 1)) (disjoint_union_left.2
            ⟨disjoint_of_mem_colorPartition hch0_mem_j1 ha1_mem_j1 hne0.symm,
             disjoint_of_mem_colorPartition hB₁_mem ha1_mem_j1 (Ne.symm heB)⟩)
        have g1 := (classDeg_eq_some_iff.1 gc40_a1).2 x₀ hx₀
        omega
  have gc40_Cs : classDeg T.toGraph (T.c4 0) Cs = some (1 + (T.intr T.a).toNat) := by
    have gc40_self := (hT.first_symmetry_neighbours.1 0
      (by rw [hT.first_symmetry_end.2.1]; omega)).2.2.2.2.1
    simp only [Nat.sub_zero, hb_eq, and_self, ↓reduceIte] at gc40_self
    have gc40_s0 : classDeg T.toGraph (T.c4 0) (T.singSet s₀) = some 0 :=
      classDeg_union_left
        (by simpa [hsp_s0_other T.a (by omega) (by omega)] using
          (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s₀).1)
        (by simpa [hsp_s0_other T.b (by omega) (by omega)] using
          (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s₀).1)
    simpa [hb_eq, Nat.add_comm] using classDeg_union_right hdisj_c4s gc40_self gc40_s0
  have hB₁_eq : B₁ = Cs := by
    by_contra hne_Cs
    obtain ⟨x₀, hx₀⟩ := nonempty_of_mem_colorPartition hsp_B₀.mem_left
    have hne_ch_Cs : Cs ≠ E.chainClass 0 := fun e ↦ by
      have hc := congrArg Finset.card e
      rw [card_union_of_disjoint hdisj_c4s, T.card_singSet, E.chainClass_card (Nat.zero_le _)] at hc
      simp only [LRTemplate.c4_eq_union] at hc
      rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
        T.card_pSet (by omega), T.card_pSet (by omega)] at hc; simp at hc
    have g0 := (adj_mem_and_degInto_zero_of_degInto_eq_degree (hc40_closed x₀ hx₀)).2 Cs
      (disjoint_union_left.2
        ⟨disjoint_of_mem_colorPartition hch0_mem_j1 hCs_mem hne_ch_Cs.symm,
         disjoint_of_mem_colorPartition hB₁_mem hCs_mem hne_Cs⟩)
    have g1 := (classDeg_eq_some_iff.1 gc40_Cs).2 x₀ hx₀
    omega
  subst hB₁_eq
  have hi_a : T.intr T.a = true := by
    have := Option.some.inj (gc40_Cs.symm.trans gc40_B1)
    cases b : T.intr T.a <;> simp [b] at this ⊢
  have hi_b : T.intr T.b = true := by
    have := (hT.first_symmetry_neighbours.1 0
      (by rw [hT.first_symmetry_end.2.1]; omega)).2.2.2.1
    simpa [hi_a] using this.symm
  have hspc_ab : T.spCount T.a = 0 ∧ T.spCount T.b = 0 := by
    obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := T.a) (by omega)
    obtain ⟨xb, hxb⟩ := T.pSet_nonempty (m := T.b) (by omega)
    have hda := (hdeg_Cs4 xa (mem_union_left _ (mem_union_left _ hxa))).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hxa)
    have hdb := (hdeg_Cs4 xb (mem_union_left _ (mem_union_right _ hxb))).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hxb)
    simp only [LRTemplate.pairDegVal_eq_sum] at hda hdb
    simp only [show 0 < T.a by omega, show T.a + 1 < T.nP by omega,
      show 0 < T.b by omega, show T.b + 1 < T.nP by omega, ↓reduceIte,
      show T.a ≠ 0 by omega, show T.b ≠ 0 by omega, true_or, or_true, hi_a, hi_b,
      Bool.toNat_true,
      (T.k22Count_eq_zero_iff T.a).2 (fun j ↦ (hT.k22_zero_at_a hmax j).1),
      (T.k22Count_eq_zero_iff T.b).2 (fun j ↦ (hT.k22_zero_at_b_of_ell_pos hmax hell_pos j).1)]
      at hda hdb
    exact ⟨by omega, by omega⟩
  have hsp_sing_ch0_zero : ∀ s' : Fin T.nS, s' ≠ s₀ → E.singQ ≠ some s' →
      T.sp s' 0 = false ∧ T.sp s' (T.a - 1) = false ∧ T.sp s' (T.b + 1) = false := by
    intro s' hs'_ne hsq_ne
    have hs'_j0 : T.singSet s' ∈ colorPartition T.toGraph j₀ := by
      rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
        mem_union_left _ <| mem_image.2 ⟨s', mem_filter.2 ⟨mem_univ s', hsq_ne⟩, rfl⟩
    have hs'_j1 : T.singSet s' ∈ colorPartition T.toGraph (j₀ - 1) := by
      rw [hπ_j1]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hs'_ne (T.singSet_inj e),
        mem_erase.2 ⟨fun e ↦ ?_, hs'_j0⟩⟩)
      have hc := congrArg Finset.card e
      rw [T.card_singSet] at hc; simp only [LRTemplate.c4_eq_union] at hc
      rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
        T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega
    have hbal := isBalancedWrt_of_mem_succ (hj1_add.symm ▸ (by
      rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨0, mem_Iic.2 (Nat.zero_le _), rfl⟩ :
      E.chainClass 0 ∈ colorPartition T.toGraph j₀)) hs'_j1
    exact hT.sp_false_of_three_pairs_balanced hmax (i₁ := 0) (i₂ := T.a - 1) (i₃ := T.b + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (hchain0 ▸ subset_union_left)
      (hchain0 ▸ subset_union_left.trans subset_union_right)
      (hchain0 ▸ subset_union_right.trans subset_union_right) hbal
  rcases isSplitPair_dichotomy hT.isLR (by omega) (by omega) hsp_B1 with
    ⟨hj1_eq1, huniv0, hdiff_deg0⟩ | ⟨hj1_ge2, _, hsame0⟩
  · -- Subcase A: `j₀ - 1 = 1`, `E.chainClass 0 ∪ Cs = univ` → `sporadicDeg34 0`!
    have hl1_t0 : T.ell = 1 ∧ E.t = 0 := by
      by_contra hnt
      have hK : 1 ≤ E.lp + E.t := by omega
      obtain ⟨y, hy⟩ := E.chainClass_nonempty (m := 1) hK
      have hm_in : y ∈ E.chainClass 0 ∪ Cs := huniv0 ▸ mem_univ y
      have hch1_mem : E.chainClass 1 ∈ colorPartition T.toGraph (j₀ - 1) := by
        rw [hπ_j1]
        refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
        · have hc := congrArg Finset.card e
          rw [E.chainClass_card hK, T.card_singSet] at hc; split_ifs at hc <;> omega
        · have hc := congrArg Finset.card e; rw [E.chainClass_card hK] at hc
          simp only [LRTemplate.c4_eq_union] at hc
          rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
            T.card_pSet (by omega), T.card_pSet (by omega)] at hc; split_ifs at hc <;> omega
        · rw [hπ_j0]
          by_cases h1lp : 1 ≤ E.lp
          · exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
              mem_image.2 ⟨1, mem_Iic.2 h1lp, rfl⟩
          · have ht1 : E.t = 1 := by have := E.ht; omega
            obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
            exact mem_union_right _ (by
              simp [StandardEndData.chainClass_eq_ite, StandardEndData.mt_eq_cases, h1lp, hsq])
      rcases mem_union.1 hm_in with hy0 | hyCs
      · exact Finset.disjoint_left.1
          (disjoint_of_mem_colorPartition hch1_mem hch0_mem_j1
            (fun e ↦ by have := E.chainClass_inj hK (by omega) e; omega)) hy hy0
      · exact Finset.disjoint_left.1
          (disjoint_of_mem_colorPartition hch1_mem hCs_mem (fun e ↦ by
            have hc := congrArg Finset.card e
            rw [E.chainClass_card hK, card_union_of_disjoint hdisj_c4s, T.card_singSet] at hc
            simp only [LRTemplate.c4_eq_union] at hc
            rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
              T.card_pSet (by omega), T.card_pSet (by omega)] at hc
            split_ifs at hc <;> omega)) hy hyCs
    obtain ⟨hl1, ht0⟩ := hl1_t0
    have hnP5 : T.nP = 5 := by omega
    have ha_2 : T.a = 2 := by omega
    have hb_3 : T.b = 3 := by omega
    have hnS1 : T.nS = 1 := by
      by_contra hne1
      have hp := Fin.pos s₀
      obtain ⟨s', hs'_ne⟩ : ∃ s' : Fin T.nS, s' ≠ s₀ := by
        by_cases h0 : s₀.1 = 0
        · exact ⟨⟨1, by omega⟩, fun e ↦ by have := congrArg Fin.val e; simp [h0] at this⟩
        · exact ⟨⟨0, by omega⟩, fun e ↦ h0 (congrArg Fin.val e).symm⟩
      have hm : (.inr s' : LRVertex T) ∈ E.chainClass 0 ∪ Cs := huniv0 ▸ mem_univ _
      rw [hchain0] at hm; simp only [Cs, LRTemplate.c4_eq_union] at hm; simp only [mem_union] at hm
      rcases hm with (h1 | h2 | h3) | ((h4 | h5) | h6)
      · simp [LRTemplate.pSet_eq_dite, hnP5, LRTemplate.pairSet_eq_pair] at h1
      · simp [LRTemplate.pSet_eq_dite, ha_2, hnP5, LRTemplate.pairSet_eq_pair] at h2
      · simp [LRTemplate.pSet_eq_dite, hb_3, hnP5, LRTemplate.pairSet_eq_pair] at h3
      · simp [LRTemplate.pSet_eq_dite, ha_2, hnP5, LRTemplate.pairSet_eq_pair] at h4
      · simp [LRTemplate.pSet_eq_dite, hb_3, hnP5, LRTemplate.pairSet_eq_pair] at h5
      · exact hs'_ne (Sum.inr.inj (mem_singleton.1 h6))
    obtain ⟨x₀, hx₀⟩ := T.pSet_nonempty (m := 0) (by omega)
    have hx₀_ch : x₀ ∈ E.chainClass 0 := hchain0 ▸ mem_union_left _ hx₀
    have hd_ch_ne4 : T.toGraph.degree x₀ ≠ 4 := fun e ↦
      hdiff_deg0 x₀ hx₀_ch (.inr s₀) (mem_union_right _ (mem_singleton_self _))
        (e.trans hdeg_s0.symm)
    have hspc0_0 : T.spCount 0 = 0 := (T.spCount_eq_zero_iff 0).2 fun s ↦ by
      have : s = s₀ := Fin.ext (by have := s.2; have := s₀.2; omega)
      exact this ▸ hsp_s0_0
    have hp0_deg := T.degree_of_mem_pSet ha2 hab hb (by omega) hx₀
    simp only [LRTemplate.pairDegVal_eq_sum] at hp0_deg
    simp only [Nat.lt_irrefl, show 0 + 1 < T.nP by omega, ↓reduceIte,
      (T.k22Count_eq_zero_iff 0).2 (fun j ↦ (hT.k22_zero_at_zero hmax j).1), hspc0_0] at hp0_deg
    have hi0 : T.intr 0 = false := by
      cases b : T.intr 0
      · rfl
      · rw [b, Bool.toNat_true] at hp0_deg
        exact absurd (by omega : T.toGraph.degree x₀ = 4) hd_ch_ne4
    have hdeg_ch3 : ∀ x ∈ E.chainClass 0, T.toGraph.degree x = 3 := fun x hx ↦
      (degree_eq_of_mem_colorPartition (by omega) hch0_mem_j1 hx hx₀_ch).trans
        (by simp [hp0_deg, hi0])
    obtain ⟨x₁, hx₁⟩ := T.pSet_nonempty (m := 1) (by omega)
    obtain ⟨x₄, hx₄⟩ := T.pSet_nonempty (m := 4) (by omega)
    have hx₁_ch : x₁ ∈ E.chainClass 0 :=
      hchain0 ▸ mem_union_right _ (mem_union_left _ (by simpa [ha_2] using hx₁))
    have hx₄_ch : x₄ ∈ E.chainClass 0 :=
      hchain0 ▸ mem_union_right _ (mem_union_right _ (by simpa [hb_3] using hx₄))
    have hspc1_1 : T.spCount 1 = 1 ∧ T.spCount 4 = 1 := by
      have f1 : univ.filter (fun s : Fin T.nS ↦ T.sp s 1) = {s₀} :=
        eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _,
          by rw [← show T.a - 1 = 1 by omega]; exact hsp_s0_a1⟩,
          fun s _ ↦ Fin.ext (by have := s.2; have := s₀.2; omega)⟩
      have f4 : univ.filter (fun s : Fin T.nS ↦ T.sp s 4) = {s₀} :=
        eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _,
          by rw [← show T.b + 1 = 4 by omega]; exact hsp_s0_b1⟩,
          fun s _ ↦ Fin.ext (by have := s.2; have := s₀.2; omega)⟩
      exact ⟨by simp only [LRTemplate.spCount_eq_card]; rw [f1, card_singleton],
        by simp only [LRTemplate.spCount_eq_card]; rw [f4, card_singleton]⟩
    have hd1 := (hdeg_ch3 x₁ hx₁_ch).symm.trans (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₁)
    have hd4 := (hdeg_ch3 x₄ hx₄_ch).symm.trans (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₄)
    simp only [LRTemplate.pairDegVal_eq_sum] at hd1 hd4
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 1 + 1 < T.nP by omega,
      show ¬ (4 + 1 < T.nP) by omega, ↓reduceIte,
      show 1 ≠ T.a by omega, show 1 ≠ T.b by omega,
      show 4 ≠ T.a by omega, show 4 ≠ T.b by omega, or_self,
      hspc1_1.1, hspc1_1.2] at hd1 hd4
    have hi1 : T.intr 1 = false := by cases b : T.intr 1 <;> simp [b] at hd1 ⊢; omega
    have hkc1 : T.k22Count 1 = 0 := by omega
    have hi4 : T.intr 4 = true := by cases b : T.intr 4 <;> simp [b] at hd4 ⊢; omega
    have hkc4 : T.k22Count 4 = 0 := by omega
    refine IsClassifiedMax4.of_sporadic34 0 (by decide) ?_
    simp only [sporadicDeg34_eq_cases]
    exact T.iso_mkLRTemplate hnP5 ha_2 hb_3 (finCongr hnS1)
      (fun i hi ↦ by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
          rfl | rfl | rfl | rfl | rfl
        · simp [hi0]
        · simp [hi1]
        · simpa [ha_2] using hi_a
        · simpa [hb_3] using hi_b
        · simp [hi4])
      (fun i hi j hj hcl ↦ by
        have hkf : T.k22 i j = false := by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
            rfl | rfl | rfl | rfl | rfl
          · exact (hT.k22_zero_at_zero hmax j).1
          · exact (T.k22Count_eq_zero_iff 1).1 hkc1 j
          · exact ha_2 ▸ (hT.k22_zero_at_a hmax j).1
          · exact hb_3 ▸ (hT.k22_zero_at_b_of_ell_pos hmax hell_pos j).1
          · exact (T.k22Count_eq_zero_iff 4).1 hkc4 j
        rw [hkf]; simp)
      (fun s i hi ↦ by
        have hs : s = s₀ := Fin.ext (by have := s.2; have := s₀.2; omega)
        subst s
        have h0 : ((finCongr hnS1) s₀).1 = 0 := by have := ((finCongr hnS1) s₀).2; omega
        simp only [h0]
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
          rfl | rfl | rfl | rfl | rfl
        · simp [hsp_s0_0]
        · simpa [ha_2] using hsp_s0_a1
        · simp [hsp_s0_other 2 (by omega) (by omega)]
        · simp [hsp_s0_other 3 (by omega) (by omega)]
        · simpa [hb_3] using hsp_s0_b1)
      (fun s₁ s₂ hne ↦ by exfalso; exact hne (Fin.ext (by have := s₁.2; have := s₂.2; omega)))
  · -- Subcase B: `2 ≤ j₀ - 1`, `U₀ := E.chainClass 0 ∪ Cs` has uniform degree `4`!
    let U₀ := E.chainClass 0 ∪ Cs
    have hdeg_U0 : ∀ x ∈ U₀, T.toGraph.degree x = 4 := fun x hx ↦
      (hsame0 x hx (.inr s₀) (mem_union_right _ (mem_union_right _ (mem_singleton_self _)))).trans
        hdeg_s0
    have hj2_lt : (j₀ - 2) + 1 < Fintype.card (LRVertex T) := by omega
    have hj2_add : (j₀ - 2) + 1 = j₀ - 1 := by omega
    obtain ⟨_, _, hdisj_ch0_Cs, hCr_j2, hπ_j2⟩ :=
      splitClass_eq_union_of_isSplitPair hT.isLR hj2_lt (hj2_add.symm ▸ hsp_B1)
    rw [hj2_add] at hπ_j2
    have hCr_j2' : splitClass hT.isLR (j₀ - 2) hj2_lt = U₀ := by convert hCr_j2 using 2; omega
    have hU0_mem : U₀ ∈ colorPartition T.toGraph (j₀ - 2) := by
      rw [show j₀ - 2 = j₀ - 1 - 1 by omega, hπ_j2]; exact mem_insert_self _ _
    have hCs_cl_U0 : ∀ x ∈ Cs, degInto T.toGraph U₀ x = 4 := fun x hx ↦ by
      rcases mem_union.1 hx with hxc | hxs
      · exact hc40_closed x hxc ▸ hdeg_Cs4 x hx
      · rw [mem_singleton.1 hxs, degInto_union hdisj_ch0_Cs,
          (classDeg_eq_some_iff.1 gs0_ch0).2 (.inr s₀) (mem_singleton_self _)]
        have g_s0_Cs : degInto T.toGraph Cs (.inr s₀) = 0 :=
          (classDeg_eq_some_iff.1 (hs0_zero_ext Cs hCs_mem
            (fun e ↦ Finset.disjoint_left.1 hdisj_ch0_Cs (e ▸ hx) hx))).2
            (.inr s₀) (mem_singleton_self _)
        omega
    -- Every singleton `s' ∈ E.singAtQ \ {s₀}` has `0` edges to `U₀`.
    have hsing_U0_zero : ∀ s' : Fin T.nS, s' ≠ s₀ → E.singQ ≠ some s' →
        classDeg T.toGraph U₀ (T.singSet s') = some 0 := fun s' hs'_ne hsq_ne ↦ by
      obtain ⟨sp0, spa1, spb1⟩ := hsp_sing_ch0_zero s' hs'_ne hsq_ne
      have g_ch : classDeg T.toGraph (E.chainClass 0) (T.singSet s') = some 0 := by
        rw [hchain0]; simp only [LRTemplate.c4_eq_union]
        exact classDeg_union_left
          (by simpa [sp0] using (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s').1)
          (classDeg_union_left
            (by simpa [spa1] using (T.classDeg_pSet_singSet ha2 hab (i := T.a - 1) (by omega) s').1)
            (by simpa [spb1] using (T.classDeg_pSet_singSet ha2 hab (i :=
              T.b + 1) (by omega) s').1))
      have g_Cs : classDeg T.toGraph Cs (T.singSet s') = some 0 := by
        have hs'_j1 : T.singSet s' ∈ colorPartition T.toGraph (j₀ - 1) := by
          rw [hπ_j1]
          refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hs'_ne (T.singSet_inj e),
            mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
          · have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
            simp only [LRTemplate.c4_eq_union] at hc
            rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
              T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega
          · rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
              mem_union_left _ <| mem_image.2 ⟨s', mem_filter.2 ⟨mem_univ s', hsq_ne⟩, rfl⟩
        exact classDeg_eq_some_iff.2 ⟨(singleton_nonempty _).mono subset_union_right, fun x hx ↦
          (adj_mem_and_degInto_zero_of_degInto_eq_degree
            ((hCs_cl_U0 x hx).trans (hdeg_Cs4 x hx).symm)).2 (T.singSet s')
            (disjoint_union_left.2
              ⟨disjoint_of_mem_colorPartition hch0_mem_j1 hs'_j1 (fun e ↦ by
                 have hc := congrArg Finset.card e
                 rw [E.chainClass_card (Nat.zero_le _), T.card_singSet] at hc; simp at hc),
               disjoint_of_mem_colorPartition hCs_mem hs'_j1 (fun e ↦ by
                 have hc := congrArg Finset.card e
                 rw [card_union_of_disjoint hdisj_c4s, T.card_singSet, T.card_singSet] at hc
                 simp only [LRTemplate.c4_eq_union] at hc
                 rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
                   T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega)⟩)⟩
      exact classDeg_union_left g_ch g_Cs
    have hK_pos : 1 ≤ E.lp + E.t := by
      by_contra hK0
      have hl1 : T.ell = 1 := by omega
      have ht0 : E.t = 0 := by omega
      refine not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
        ⟨.inr s₀, mem_union_right _ (mem_union_right _ (mem_singleton_self _))⟩ (d := 4)
        fun u hu ↦ ⟨?_, hdeg_U0 u hu⟩
      refine (degInto_eq_degree_of_partition_zero_outside (j := j₀ - 2) hu
        fun C hC hnsub ↦ ?_).trans (hdeg_U0 u hu)
      have hneU : C ≠ U₀ := fun e ↦ hnsub (e ▸ Subset.rfl)
      rw [show j₀ - 2 = j₀ - 1 - 1 by omega, hπ_j2, mem_insert] at hC
      rcases hC with rfl | hCe
      · exact absurd rfl hneU
      · have hC1 := (mem_erase.1 (mem_erase.1 hCe).2).2
        rw [hπ_j1, mem_insert] at hC1
        rcases hC1 with rfl | hCe2
        · exact absurd rfl (mem_erase.1 hCe).1
        · have hC0 := (mem_erase.1 (mem_erase.1 hCe2).2).2
          have hsq_n : E.singQ = none := E.hsingQ.1 ht0
          rw [hπ_j0] at hC0
          simp only [show ¬ (T.b = T.a + 2) by omega, ↓reduceIte, union_empty,
            StandardEndData.mt_eq_cases, StandardEndData.singAtQ_eq_image, hsq_n, show E.lp =
              0 by omega, Iic_zero,
            image_singleton, mem_union, mem_singleton, mem_image, mem_filter, mem_univ,
            true_and] at hC0
          rcases hC0 with (⟨s', hsq_ne, rfl⟩ | rfl) | rfl
          · exact hsing_U0_zero s' (fun e ↦ (mem_erase.1 hCe2).1 (e ▸ rfl))
              (hsq_n.symm ▸ hsq_ne)
          · exact absurd rfl (mem_erase.1 (mem_erase.1 hCe2).2).1
          · exact absurd rfl (mem_erase.1 (mem_erase.1 hCe).2).1
    have hch1_mem_j2 : E.chainClass 1 ∈ colorPartition T.toGraph (j₀ - 2) := by
      rw [show j₀ - 2 = j₀ - 1 - 1 by omega, hπ_j2]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
      · have hc := congrArg Finset.card e
        rw [E.chainClass_card hK_pos, card_union_of_disjoint hdisj_c4s, T.card_singSet] at hc
        simp only [LRTemplate.c4_eq_union] at hc
        rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
          T.card_pSet (by omega), T.card_pSet (by omega)] at hc
        split_ifs at hc <;> omega
      · have := E.chainClass_inj hK_pos (by omega) e; omega
      · rw [hπ_j1]
        refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
        · have hc := congrArg Finset.card e
          rw [E.chainClass_card hK_pos, T.card_singSet] at hc; split_ifs at hc <;> omega
        · have hc := congrArg Finset.card e; rw [E.chainClass_card hK_pos] at hc
          simp only [LRTemplate.c4_eq_union] at hc
          rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
            T.card_pSet (by omega), T.card_pSet (by omega)] at hc; split_ifs at hc <;> omega
        · rw [hπ_j0]
          by_cases h1lp : 1 ≤ E.lp
          · exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
              mem_image.2 ⟨1, mem_Iic.2 h1lp, rfl⟩
          · have ht1 : E.t = 1 := by have := E.ht; omega
            obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
            exact mem_union_right _ (by
              simp [StandardEndData.chainClass_eq_ite, StandardEndData.mt_eq_cases, h1lp, hsq])
    have gCs_ch1 : classDeg T.toGraph Cs (E.chainClass 1) = some 0 :=
      classDeg_eq_some_iff.2 ⟨(singleton_nonempty _).mono subset_union_right, fun x hx ↦
        (adj_mem_and_degInto_zero_of_degInto_eq_degree
          ((hCs_cl_U0 x hx).trans (hdeg_Cs4 x hx).symm)).2 (E.chainClass 1)
          (disjoint_of_mem_colorPartition hU0_mem hch1_mem_j2 (fun e ↦ by
            have hc := congrArg Finset.card e
            rw [card_union_of_disjoint hdisj_ch0_Cs, E.chainClass_card (Nat.zero_le _),
              E.chainClass_card hK_pos] at hc
            have : 1 ≤ Cs.card := card_pos.2 ⟨.inr s₀, mem_union_right _ (mem_singleton_self _)⟩
            split_ifs at hc <;> omega))⟩
    have gch0_ch1 := (E.chainClass_consec hmax (m := 0) hK_pos).1
    have hU0_zero_other : ∀ C ∈ colorPartition T.toGraph (j₀ - 2),
        C ≠ U₀ → C ≠ E.chainClass 1 → classDeg T.toGraph U₀ C = some 0 := by
      intro C hC hnU hn1
      have hC_j0 : C ∈ colorPartition T.toGraph j₀ ∧ C ≠ T.c4 0 ∧ C ≠ T.singSet s₀ ∧
          C ≠ E.chainClass 0 ∧ C ≠ E.chainClass 1 := by
        rw [show j₀ - 2 = j₀ - 1 - 1 by omega, hπ_j2, mem_insert] at hC
        rcases hC with rfl | hCe
        · exact absurd rfl hnU
        · obtain ⟨h1, hCe'⟩ := mem_erase.1 hCe
          obtain ⟨h2, hC1⟩ := mem_erase.1 hCe'
          rw [hπ_j1, mem_insert] at hC1
          rcases hC1 with rfl | hCe2
          · exact absurd rfl h1
          · exact ⟨(mem_erase.1 (mem_erase.1 hCe2).2).2,
              (mem_erase.1 (mem_erase.1 hCe2).2).1, (mem_erase.1 hCe2).1, h2, hn1⟩
      have hCm := hC_j0.1; rw [hπ_j0] at hCm
      simp only [show ¬ (T.b = T.a + 2) by omega, ↓reduceIte, union_empty,
        mem_union, mem_singleton, mem_image, mem_Iic] at hCm
      rcases hCm with ((hSing | rfl) | ⟨k, hk, rfl⟩) | hMt
      · obtain ⟨s', hs'f, rfl⟩ := mem_image.1 hSing
        exact hsing_U0_zero s' (fun e ↦ hC_j0.2.2.1 (e ▸ rfl)) (mem_filter.1 hs'f).2
      · exact absurd rfl hC_j0.2.1
      · have hk2 : 2 ≤ k := by
          have k0 : k ≠ 0 := fun e ↦ hC_j0.2.2.2.1 (e ▸ rfl)
          have k1 : k ≠ 1 := fun e ↦ hC_j0.2.2.2.2 (e ▸ rfl)
          omega
        have g_ch : classDeg T.toGraph (E.chainClass 0) (E.chainClass k) = some 0 := by
          have hchain_all : ∀ m ≤ E.lp + E.t, E.chainClass m ∈ colorPartition T.toGraph j₀ := by
            intro m hm; rw [hπ_j0]
            by_cases hml : m ≤ E.lp
            · exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
                mem_image.2 ⟨m, mem_Iic.2 hml, rfl⟩
            · obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
              have hm_eq : m = E.lp + 1 := by have := E.ht; omega
              subst hm_eq
              exact mem_union_right _ (by
                simp [StandardEndData.chainClass_eq_ite, StandardEndData.mt_eq_cases,
                  show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq])
          exact (E.chainClass_other_zero hmax hj0_eq.symm.le hchain_all (by omega) hk
            (hchain_all 0 (by omega))
            (fun e ↦ by have := E.chainClass_inj (by omega) (by omega) e; omega)
            (fun e ↦ by have := E.chainClass_inj (by omega) (by omega) e; omega)
            (fun _ e ↦ by have := E.chainClass_inj (by omega) (by omega) e; omega)).2
        have g_Cs : classDeg T.toGraph Cs (E.chainClass k) = some 0 :=
          classDeg_eq_some_iff.2 ⟨(singleton_nonempty _).mono subset_union_right, fun x hx ↦
            (adj_mem_and_degInto_zero_of_degInto_eq_degree
              ((hCs_cl_U0 x hx).trans (hdeg_Cs4 x hx).symm)).2 (E.chainClass k)
              (disjoint_of_mem_colorPartition hU0_mem hC hnU.symm)⟩
        exact classDeg_union_left g_ch g_Cs
      · simp only [StandardEndData.mt_eq_cases] at hMt
        cases hsq : E.singQ with
        | none => simp [hsq] at hMt
        | some sq =>
          simp only [hsq, mem_singleton] at hMt
          have ht1 : E.t = 1 := (E.ht1_spec sq hsq).1
          have hend_eq : E.chainClass (E.lp + 1) = T.pSet (E.c - 1) ∪ T.singSet sq := by
            simp [StandardEndData.chainClass_eq_ite, show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq]
          have hlp_ge1 : 1 ≤ E.lp := by
            by_contra h0
            have : E.lp + 1 = 1 := by omega
            exact hC_j0.2.2.2.2 (hMt.trans (hend_eq.symm.trans (congrArg E.chainClass this)))
          have hchain_all : ∀ m ≤ E.lp + E.t, E.chainClass m ∈ colorPartition T.toGraph j₀ := by
            intro m hm; rw [hπ_j0]
            by_cases hml : m ≤ E.lp
            · exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
                mem_image.2 ⟨m, mem_Iic.2 hml, rfl⟩
            · have hm_eq : m = E.lp + 1 := by omega
              subst hm_eq
              exact mem_union_right _ (by simp [StandardEndData.mt_eq_cases, hsq, hend_eq])
          have g_ch := (E.chainClass_end_non_singleton_zero hmax (by dsimp [j₀]; omega) ht1
            hchain_all (hchain_all 0 (by omega))
            (fun y hy ↦ by
              have hy' : y ∈ T.pSet 0 ∪ T.c4 1 := hchain0 ▸ hy
              have hp0_q1 : T.pSet 0 ∈ colorPartition T.toGraph (E.q - 1) := by
                rw [E.partition_q_pred]
                exact mem_union_left _ <| mem_union_right _ <|
                  mem_image.2 ⟨0, mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩, rfl⟩
              have hc41_q1 : T.c4 1 ∈ colorPartition T.toGraph (E.q - 1) := by
                rw [E.partition_q_pred]
                exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
                  mem_union_right _ <| mem_image.2 ⟨1, mem_range.2 (by omega), rfl⟩
              rcases mem_union.1 hy' with hy0 | hy1
              · rw [eq_colorClass_of_mem hp0_q1 hy0, T.card_pSet (by omega)]
              · rw [eq_colorClass_of_mem hc41_q1 hy1]; simp only [LRTemplate.c4_eq_union]
                rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
                  T.card_pSet (by omega), T.card_pSet (by omega)]; decide)
            (fun e ↦ by have := E.chainClass_inj (by omega) (by omega) e; omega)
            (fun e ↦ by have := E.chainClass_inj (by omega) (by omega) e; omega)).2
          rw [hMt, ← hend_eq]
          exact classDeg_union_left g_ch
            (classDeg_eq_some_iff.2 ⟨(singleton_nonempty _).mono subset_union_right, fun x hx ↦
              (adj_mem_and_degInto_zero_of_degInto_eq_degree
                ((hCs_cl_U0 x hx).trans (hdeg_Cs4 x hx).symm)).2 (E.chainClass (E.lp + 1))
                (disjoint_of_mem_colorPartition hU0_mem hC hnU.symm |> fun h ↦ by
                  rwa [hMt, ← hend_eq] at h)⟩)
    have hne_U0_ch1 : U₀ ≠ E.chainClass 1 := fun e ↦ by
      have hc := congrArg Finset.card e
      rw [card_union_of_disjoint hdisj_ch0_Cs, E.chainClass_card (Nat.zero_le _),
        E.chainClass_card hK_pos] at hc
      have : 1 ≤ Cs.card := card_pos.2 ⟨.inr s₀, mem_union_right _ (mem_singleton_self _)⟩
      split_ifs at hc <;> omega
    have gch0_U0 : classDeg T.toGraph (E.chainClass 0) U₀ = some (4 - E.chainStepDeg 0) ∧
        E.chainStepDeg 0 ≤ 4 := by
      let S2 : Finset (Finset (LRVertex T)) := {U₀, E.chainClass 1}
      have hS2 : S2 ⊆ colorPartition T.toGraph (j₀ - 2) := by
        intro C hC; simp only [S2, mem_insert, mem_singleton] at hC
        rcases hC with rfl | rfl; exacts [hU0_mem, hch1_mem_j2]
      obtain ⟨x₀, hx₀⟩ := E.chainClass_nonempty (m := 0) (Nat.zero_le _)
      have hsum : ∀ x ∈ E.chainClass 0, degInto T.toGraph U₀ x + E.chainStepDeg 0 = 4 := by
        intro x hx
        have hdx := hdeg_U0 x (mem_union_left _ hx)
        rw [degree_eq_sum_of_colorPartition_subset hS2 (fun C hC hnS ↦ by
          simp only [S2, mem_insert, mem_singleton, not_or] at hnS
          exact (classDeg_eq_some_iff.1 (hU0_zero_other C hC hnS.1 hnS.2)).2 x
            (mem_union_left _ hx))] at hdx
        dsimp [S2] at hdx
        rw [sum_pair hne_U0_ch1, (classDeg_eq_some_iff.1 gch0_ch1).2 x hx] at hdx
        omega
      exact ⟨classDeg_eq_some_iff.2 ⟨⟨x₀, hx₀⟩, fun x hx ↦ by have := hsum x hx; omega⟩,
        by have := hsum x₀ hx₀; omega⟩
    have gCs_U0 : classDeg T.toGraph Cs U₀ = some 4 :=
      classDeg_eq_some_iff.2 ⟨(singleton_nonempty _).mono subset_union_right, hCs_cl_U0⟩
    have hsub_j2 : E.chainClass 0 ⊆ splitClass hT.isLR (j₀ - 2) hj2_lt ∧
        Cs ⊆ splitClass hT.isLR (j₀ - 2) hj2_lt := by
      rw [hCr_j2']; exact ⟨subset_union_left, subset_union_right⟩
    have hu_U0_self := isUnbalancedWrt_of_subsets hsub_j2.1 hsub_j2.2 gch0_U0.1 gCs_U0
      (by have := E.chainStepDeg_pos 0; omega)
    have hu_U0_ch1 := isUnbalancedWrt_of_subsets hsub_j2.1 hsub_j2.2 gch0_ch1 gCs_ch1
      (by have := E.chainStepDeg_pos 0; omega)
    obtain ⟨hsp_j2, hCr_j3, hπ_j3⟩ := isSplitPair_of_two_unbalanced hT.isLR
      (by omega : 0 < j₀ - 2) hj2_lt hU0_mem hch1_mem_j2 hne_U0_ch1 hu_U0_self hu_U0_ch1
    -- `deg(E.chainClass 1) = 4` is impossible!
    have hnot_ch1_deg4 : ¬ (∀ y ∈ E.chainClass 1, T.toGraph.degree y = 4) := by
      intro hall4
      by_cases h1_lt : 1 < E.lp
      · obtain ⟨_, hdeg_mid, _⟩ := E.obs_degree_middle6 hmax (h := E.lp - 1) (by omega) (by omega)
        obtain ⟨y₀, hy₀⟩ := E.chainClass_nonempty (m := 1) hK_pos
        have hm6 : y₀ ∈ T.c6 E.d E.c (E.lp - 1) := by
          simpa [StandardEndData.chainClass_eq_ite, show 1 ≤ E.lp by omega] using hy₀
        have := (hall4 y₀ hy₀).symm.trans (hdeg_mid y₀ hm6)
        cases b : T.intr (E.c + (E.lp - 1)) <;> simp [b] at this
      · by_cases hlp1 : E.lp = 1
        · obtain ⟨y₀, hy₀⟩ := E.chainClass_nonempty (m := 1) hK_pos
          have hm6 : y₀ ∈ T.c6 E.d E.c 0 := by
            simpa [StandardEndData.chainClass_eq_ite, hlp1] using hy₀
          rcases E.ht with ht0 | ht1
          · have hd2 := (E.obs_degree_bottom6_t0 hmax (by omega) ht0).2.1 y₀ hm6
            have := hall4 y₀ hy₀; omega
          · obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
            have hbot := E.obs_degree_bottom6_t1 hmax (by omega) hsq
            have he4 := (hall4 y₀ hy₀).symm.trans (hbot.2.2.1 y₀ hm6)
            have hsp_t : T.sp sq E.c = true := by
              cases b1 : T.intr E.c <;> cases b2 : T.sp sq E.c <;> simp [b1, b2] at he4 ⊢
            obtain ⟨hdeg_M1, _, _, _, _, _⟩ := hbot.2.2.2.2.2.2.2.2.2.2.2 hsp_t
            let M1 := T.pSet (E.c - 1) ∪ T.singSet sq
            let S_reg := U₀ ∪ E.chainClass 1 ∪ M1
            refine not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
              ⟨y₀, mem_union_left _ (mem_union_right _ hy₀)⟩ (S := S_reg) (d := 4) fun v hv ↦ ?_
            have hdv4 : T.toGraph.degree v = 4 := by
              simp only [S_reg, mem_union] at hv
              rcases hv with (hvU | hv1) | hvM
              · exact hdeg_U0 v hvU
              · exact hall4 v hv1
              · exact hdeg_M1 v hvM
            refine ⟨?_, hdv4⟩; rw [← hdv4]
            simp only [S_reg, mem_union] at hv
            rcases hv with (hvU | hv1) | hvM
            · exact degInto_eq_degree_of_partition_zero_outside hvU fun C hC hnsub ↦
                hU0_zero_other C hC
                  (fun e ↦ hnsub (e ▸ subset_union_left.trans subset_union_left))
                  (fun e ↦ hnsub (e ▸ subset_union_right.trans subset_union_left))
            · refine degInto_eq_degree_of_adj_mem fun w hadj ↦ ?_
              have hmem := E.adj_mem_chainClass_neighbors hmax le_rfl (by omega) hv1 hadj
              simp only [mem_union] at hmem
              rcases hmem with (hp | hc) | hn
              · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hp))
              · exact mem_union_left _ (mem_union_right _ hc)
              · simp only [show 1 < E.lp + E.t by omega, ↓reduceIte] at hn
                have : E.chainClass 2 = M1 := by
                  simp [StandardEndData.chainClass_eq_ite, hlp1, hsq, M1]
                exact mem_union_right _ (this ▸ hn)
            · have r_M1 := (E.ht1_spec sq hsq).2.2.2.2.2.2.2.2.2.1
              rw [hsp_t] at r_M1
              have hd_c6_4 : degInto T.toGraph (E.chainClass 1) v = 4 := by
                have e1 : E.chainClass 1 = T.c6 E.d E.c 0 := by
                  simp [StandardEndData.chainClass_eq_ite, hlp1]
                rw [e1]; exact (classDeg_eq_some_iff.1 r_M1).2 v hvM
              have hsub_1 : E.chainClass 1 ⊆ S_reg := subset_union_right.trans subset_union_left
              have hle := degInto_mono (G := T.toGraph) hsub_1 v
              have hge := degInto_le_degree (G := T.toGraph) S_reg v
              omega
        · -- `E.lp = 0`, `E.t = 1` (`T.ell = 1, E.d = 1, E.c = 2, T.a = 3, T.b = 4, T.nP = 6`)
          have hlp0 : E.lp = 0 := by omega
          have ht1 : E.t = 1 := by have := E.ht; omega
          obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
          let M1 := T.pSet 1 ∪ T.singSet sq
          have hch1_eq : E.chainClass 1 = M1 := by
            simp [StandardEndData.chainClass_eq_ite, hlp0, show E.c - 1 = 1 by omega, hsq, M1]
          have hspec := E.ht1_spec sq hsq
          have hc60_eq : T.c6 E.d E.c 0 = E.chainClass 0 := by
            simp [StandardEndData.chainClass_eq_ite, hlp0]
          cases hsp_sq : T.sp sq E.c
          · -- Layout 1A (`sp sq 2 = false`):
            have hsp_sq_0 : T.sp sq 0 = false :=
              (show E.d - 1 = 0 by omega) ▸ hspec.2.2.2.2.2.2.1.trans hsp_sq
            have hsp_sq_5 : T.sp sq 5 = true := by
              have := hspec.2.2.2.2.2.1; rw [show T.nP - 1 = 5 by omega] at this
              rw [this, hsp_sq]; rfl
            have hsp_sq_34 : T.sp sq 3 = false ∧ T.sp sq 4 = false :=
              ⟨(T.spCount_eq_zero_iff 3).1 ((show T.a = 3 by omega) ▸ hspc_ab.1) sq,
               (T.spCount_eq_zero_iff 4).1 ((show T.b = 4 by omega) ▸ hspc_ab.2) sq⟩
            by_cases hsp_sq_1 : T.sp sq 1 = true
            · obtain ⟨_, _, hse_sq0⟩ := hT.sing_full_of_two_pairs hmax (by decide) hsp_sq_1 hsp_sq_5
              have hspc1_1 : T.spCount 1 = 1 := by
                have f1 : univ.filter (fun s : Fin T.nS ↦ T.sp s 1) = {sq} :=
                  eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp_sq_1⟩, fun s hs ↦ by
                    by_contra hne_sq
                    by_cases he0 : s = s₀
                    · subst he0
                      have := hsp_s0_other 1 (by omega) (by omega)
                      rw [(mem_filter.1 hs).2] at this; cases this
                    · -- Could `s ∉ {s₀, sq}` have `sp s 1 = true`? `M1` is balanced wrt `{s}`!
                      have hs_j1 : T.singSet s ∈ colorPartition T.toGraph (j₀ - 1) := by
                        rw [hπ_j1]
                        refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ he0 (T.singSet_inj e),
                          mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
                        · have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
                          simp only [LRTemplate.c4_eq_union] at hc
                          rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
                            T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega
                        · rw [hπ_j0]
                          exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
                            mem_union_left _ <| mem_image.2 ⟨s, mem_filter.2
                              ⟨mem_univ s,
                                fun e ↦ hne_sq (Option.some.inj (hsq.symm.trans e)).symm⟩,
                              rfl⟩
                      have hM1_j0 : M1 ∈ colorPartition T.toGraph j₀ := by
                        rw [hπ_j0]; exact mem_union_right _ (by
                          simp [StandardEndData.mt_eq_cases, hsq, M1, show E.c - 1 = 1 by omega])
                      have hbal := isBalancedWrt_of_mem_succ (hj1_add.symm ▸ hM1_j0) hs_j1
                      have he := eq_of_isBalancedWrt_of_subsets hbal
                        subset_union_left subset_union_right
                        (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s).1
                        (T.classDeg_singSet_singSet ha2 hab sq s)
                      rw [(mem_filter.1 hs).2, hse_sq0 s] at he; simp at he⟩
                simp only [LRTemplate.spCount_eq_card]; rw [f1, card_singleton]
              have hk15 : T.k22 1 5 = false := by
                have := hspec.2.2.2.2.1
                simpa [show E.c - 1 = 1 by omega, show T.nP - 1 = 5 by omega, hsp_sq] using this
              have hkc1_0 : T.k22Count 1 = 0 := (T.k22Count_eq_zero_iff 1).2 fun j ↦ by
                rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ 6 ≤ j) with
                  rfl | rfl | rfl | rfl | rfl | rfl | hj6
                · exact (hT.k22_zero_at_zero hmax 1).2
                · exact T.k22_clean 1 1 (Or.inl ⟨by omega, by omega⟩)
                · exact T.k22_clean 1 2 (Or.inl ⟨by omega, by omega⟩)
                · exact (show T.a = 3 by omega) ▸ (hT.k22_zero_at_a hmax 1).2
                · exact (show T.b = 4 by omega) ▸
                    (hT.k22_zero_at_b_of_ell_pos hmax hell_pos 1).2
                · exact hk15
                · simp [LRTemplate.k22_eq_dite, show ¬ (j < T.nP) by omega]
              obtain ⟨x₁, hx₁⟩ := T.pSet_nonempty (m := 1) (by omega)
              have hd1 := (hall4 x₁ (hch1_eq ▸ mem_union_left _ hx₁)).symm.trans
                (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₁)
              simp only [LRTemplate.pairDegVal_eq_sum] at hd1
              simp only [show 1 + 1 < T.nP by omega, ↓reduceIte,
                show 1 ≠ T.a by omega, show 1 ≠ T.b by omega, or_self,
                hkc1_0, hspc1_1] at hd1
              have hi1 : T.intr 1 = true := by cases b : T.intr 1 <;> simp [b] at hd1 ⊢
              -- Now `U₀ ∪ M1` is `4`-regular closed!
              refine not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
                ⟨x₁, mem_union_right _ (by rw [hch1_eq]; exact mem_union_left _ hx₁)⟩
                (S := U₀ ∪ E.chainClass 1) (d := 4) fun v hv ↦ ?_
              have hdv4 : T.toGraph.degree v = 4 :=
                (mem_union.1 hv).elim (hdeg_U0 v) (hall4 v)
              refine ⟨?_, hdv4⟩
              rcases mem_union.1 hv with hvU | hvM
              · exact (degInto_eq_degree_of_partition_zero_outside hvU (fun C hC hnsub ↦
                  hU0_zero_other C hC (fun e ↦ hnsub (by rw [e]; exact subset_union_left))
                    (fun e ↦ hnsub (by rw [e]; exact subset_union_right)))).trans hdv4
              · rw [hch1_eq] at hvM
                have hd_ch0 : degInto T.toGraph (E.chainClass 0) v = 2 := by
                  have r := hspec.2.2.2.2.2.2.2.2.2.1
                  rw [hc60_eq, hsp_sq] at r
                  exact (classDeg_eq_some_iff.1
                    (by simpa [show E.c - 1 = 1 by omega] using r)).2 v hvM
                have hd_M1 : degInto T.toGraph M1 v = 2 := by
                  rcases mem_union.1 hvM with hvp | hvs
                  · have g := classDeg_union_right (T.pSet_disjoint_singSet 1 sq)
                      (T.classDeg_pSet_self ha2 hab (i := 1) (by omega))
                      (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) sq).1
                    simpa [hi1, hsp_sq_1, M1] using (classDeg_eq_some_iff.1 g).2 v hvp
                  · rw [mem_singleton.1 hvs]
                    have g := classDeg_union_right (T.pSet_disjoint_singSet 1 sq).symm
                      (by simpa [T.singEdge_irrefl] using T.classDeg_singSet_singSet ha2 hab sq sq)
                      (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) sq).2
                    simpa [hsp_sq_1, union_comm, M1] using (classDeg_eq_some_iff.1 g).2
                      (.inr sq) (mem_singleton_self _)
                have hd_U_M : Disjoint U₀ (E.chainClass 1) :=
                  disjoint_of_mem_colorPartition hU0_mem hch1_mem_j2 hne_U0_ch1
                have hge : 4 ≤ degInto T.toGraph (U₀ ∪ E.chainClass 1) v := by
                  rw [degInto_union hd_U_M, hch1_eq]
                  have hmono : degInto T.toGraph (E.chainClass 0) v ≤ degInto T.toGraph U₀ v :=
                    degInto_mono (G := T.toGraph) (subset_union_left : E.chainClass 0 ⊆ U₀) v
                  omega
                have hle := (degInto_le_degree (U₀ ∪ E.chainClass 1) v).trans hdv4.le
                omega
            · -- `sp sq 1 = false`: `singPairCount sq = 1`, `singSingCount sq = 2`!
              have hsp_sq_1f : T.sp sq 1 = false := Bool.eq_false_iff.2 hsp_sq_1
              have hspc_sq1 : T.singPairCount sq = 1 := by
                have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {5} := by
                  ext i; simp only [mem_filter, mem_range, mem_singleton]
                  refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_sq_5⟩⟩
                  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
                    rfl | rfl | rfl | rfl | rfl | rfl
                  · rw [hsp_sq_0] at hs; cases hs
                  · rw [hsp_sq_1f] at hs; cases hs
                  · rw [show (2 : ℕ) = E.c by omega, hsp_sq] at hs; cases hs
                  · rw [hsp_sq_34.1] at hs; cases hs
                  · rw [hsp_sq_34.2] at hs; cases hs
                  · rfl
                simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
              have hd_sq4 : T.toGraph.degree (.inr sq) = 4 :=
                hall4 (.inr sq) (hch1_eq ▸ mem_union_right _ (mem_singleton_self _))
              have hss_sq2 : T.singSingCount sq = 2 := by
                have := T.degree_sing_eq ha2 hab sq; omega
              obtain ⟨s₁, s₂, hs₁, hs₂, hs12_ne⟩ := one_lt_card_iff.1 (by
                simp only [LRTemplate.singSingCount_eq_card] at hss_sq2; omega :
                1 < (univ.filter (fun s' : Fin T.nS ↦ T.singEdge sq s')).card)
              have hse1 : T.singEdge sq s₁ = true := (mem_filter.1 hs₁).2
              have hse2 : T.singEdge sq s₂ = true := (mem_filter.1 hs₂).2
              have hs_ne0 : ∀ s', T.singEdge sq s' = true → s' ≠ s₀ ∧ s' ≠ sq := fun s' hse ↦
                ⟨(fun e ↦ by rw [e, T.singEdge_symm, hse_s0 sq] at hse; cases hse),
                 (fun e ↦ by rw [e, T.singEdge_irrefl] at hse; cases hse)⟩
              -- At `j₀ - 3 ≥ 1` (since `s₁, s₂` are outside `U₀ ∪ M1`), `U₀ ∪ M1` is unbalanced wrt
              -- `U₀ ∪ M1`, `{s₁}`, and `{s₂}`!
              have hj3_ge1 : 1 ≤ j₀ - 3 := by
                have hm_s1 : T.singSet s₁ ∈ colorPartition T.toGraph (j₀ - 2) := by
                  rw [show j₀ - 2 = j₀ - 1 - 1 by omega, hπ_j2]
                  refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
                  · have hc := congrArg Finset.card e
                    rw [T.card_singSet, card_union_of_disjoint hdisj_c4s, T.card_singSet] at hc
                    simp only [LRTemplate.c4_eq_union] at hc
                    rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
                      T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega
                  · have hc := congrArg Finset.card e
                    rw [T.card_singSet, E.chainClass_card (Nat.zero_le _)] at hc; simp at hc
                  · rw [hπ_j1]
                    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦
                      (hs_ne0 s₁ hse1).1 (T.singSet_inj e), mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
                    · have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
                      simp only [LRTemplate.c4_eq_union] at hc
                      rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
                        T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega
                    · rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
                        mem_union_left _ <| mem_image.2 ⟨s₁, mem_filter.2 ⟨mem_univ s₁,
                          fun e ↦ (hs_ne0 s₁ hse1).2 (Option.some.inj (hsq.symm.trans e)).symm⟩,
                            rfl⟩
                have hS3 : ({U₀, E.chainClass 1, T.singSet s₁} : Finset _) ⊆
                    colorPartition T.toGraph (j₀ - 2) := by
                  intro X hX; simp only [mem_insert, mem_singleton] at hX
                  rcases hX with rfl | rfl | rfl; exacts [hU0_mem, hch1_mem_j2, hm_s1]
                have ne_Us1 : U₀ ≠ T.singSet s₁ := fun e ↦ by
                  have hc := congrArg Finset.card e
                  rw [card_union_of_disjoint hdisj_ch0_Cs, E.chainClass_card (Nat.zero_le _),
                    T.card_singSet] at hc; simp at hc; omega
                have ne_1s1 : E.chainClass 1 ≠ T.singSet s₁ := fun e ↦ by
                  have hc := congrArg Finset.card e
                  rw [E.chainClass_card hK_pos, T.card_singSet] at hc; split_ifs at hc <;> omega
                have hle := card_le_card hS3
                rw [card_insert_of_notMem (by simp [hne_U0_ch1, ne_Us1]), card_pair ne_1s1,
                  card_colorPartition_eq hT.isLR (by omega)] at hle
                omega
              have hj3_lt : (j₀ - 3) + 1 < Fintype.card (LRVertex T) := by omega
              have hCr_j3' : splitClass hT.isLR (j₀ - 3) hj3_lt = U₀ ∪ E.chainClass 1 := by
                convert hCr_j3 using 2
              have hm_UM : U₀ ∪ E.chainClass 1 ∈ colorPartition T.toGraph (j₀ - 3) := by
                rw [show j₀ - 3 = j₀ - 2 - 1 by rfl, hπ_j3]; exact mem_insert_self _ _
              have hm_sing_j3 : ∀ s', T.singEdge sq s' = true →
                  T.singSet s' ∈ colorPartition T.toGraph (j₀ - 3) := fun s' hse ↦ by
                rw [show j₀ - 3 = j₀ - 2 - 1 by rfl, hπ_j3]
                refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
                · have hc := congrArg Finset.card e
                  rw [T.card_singSet, E.chainClass_card hK_pos] at hc; split_ifs at hc <;> omega
                · have hc := congrArg Finset.card e
                  rw [T.card_singSet, card_union_of_disjoint hdisj_ch0_Cs,
                    E.chainClass_card (Nat.zero_le _)] at hc; simp at hc; omega
                · rw [show j₀ - 2 = j₀ - 1 - 1 by omega, hπ_j2]
                  refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
                  · have hc := congrArg Finset.card e
                    rw [T.card_singSet, card_union_of_disjoint hdisj_c4s, T.card_singSet] at hc
                    simp only [LRTemplate.c4_eq_union] at hc
                    rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
                      T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega
                  · have hc := congrArg Finset.card e
                    rw [T.card_singSet, E.chainClass_card (Nat.zero_le _)] at hc; simp at hc
                  · rw [hπ_j1]
                    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦
                      (hs_ne0 s' hse).1 (T.singSet_inj e), mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
                    · have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
                      simp only [LRTemplate.c4_eq_union] at hc
                      rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
                        T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega
                    · rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
                        mem_union_left _ <| mem_image.2 ⟨s', mem_filter.2 ⟨mem_univ s',
                          fun e ↦ (hs_ne0 s' hse).2 (Option.some.inj (hsq.symm.trans e)).symm⟩, rfl⟩
              have hs0_UM_4 : degInto T.toGraph (U₀ ∪ E.chainClass 1) (.inr s₀) = 4 := by
                have hdeg_eq : degInto T.toGraph (U₀ ∪ E.chainClass 1) (.inr s₀) =
                    T.toGraph.degree (.inr s₀) :=
                  degInto_eq_degree_of_partition_zero_outside
                    (mem_union_right _ (mem_union_right _ (mem_singleton_self (Sum.inr s₀))) :
                      (.inr s₀) ∈ U₀)
                    (fun C hC hnsub ↦ hU0_zero_other C hC
                      (fun e ↦ hnsub (by rw [e]; exact subset_union_left))
                      (fun e ↦ hnsub (by rw [e]; exact subset_union_right)))
                exact hdeg_eq.trans hdeg_s0
              have hs0_s1 : degInto T.toGraph (T.singSet s₁) (.inr s₀) = 0 := by
                rw [LRTemplate.singSet_eq_singleton, degInto_singleton]
                simp [T.toGraph_adj_iff ha2 hab, LRTemplate.adjBool_eq_match, hse_s0 s₁]
              have hs0_s2 : degInto T.toGraph (T.singSet s₂) (.inr s₀) = 0 := by
                rw [LRTemplate.singSet_eq_singleton, degInto_singleton]
                simp [T.toGraph_adj_iff ha2 hab, LRTemplate.adjBool_eq_match, hse_s0 s₂]
              have hsq_s1 : degInto T.toGraph (T.singSet s₁) (.inr sq) = 1 := by
                rw [LRTemplate.singSet_eq_singleton, degInto_singleton]
                simp [T.toGraph_adj_iff ha2 hab, LRTemplate.adjBool_eq_match, hse1]
              have hsq_s2 : degInto T.toGraph (T.singSet s₂) (.inr sq) = 1 := by
                rw [LRTemplate.singSet_eq_singleton, degInto_singleton]
                simp [T.toGraph_adj_iff ha2 hab, LRTemplate.adjBool_eq_match, hse2]
              have hsq_UM_le2 : degInto T.toGraph (U₀ ∪ E.chainClass 1) (.inr sq) ≤ 2 := by
                have hd1 : Disjoint (U₀ ∪ E.chainClass 1) (T.singSet s₁ ∪ T.singSet s₂) :=
                  disjoint_union_right.2
                    ⟨disjoint_of_mem_colorPartition hm_UM (hm_sing_j3 s₁ hse1) (fun e ↦ by
                       have hc := congrArg Finset.card e
                       rw [card_union_of_disjoint
                         (disjoint_of_mem_colorPartition hU0_mem hch1_mem_j2 hne_U0_ch1),
                         E.chainClass_card hK_pos, T.card_singSet] at hc
                       split_ifs at hc <;> omega),
                     disjoint_of_mem_colorPartition hm_UM (hm_sing_j3 s₂ hse2) (fun e ↦ by
                       have hc := congrArg Finset.card e
                       rw [card_union_of_disjoint
                         (disjoint_of_mem_colorPartition hU0_mem hch1_mem_j2 hne_U0_ch1),
                         E.chainClass_card hK_pos, T.card_singSet] at hc
                       split_ifs at hc <;> omega)⟩
                have hle := (degInto_le_degree ((U₀ ∪ E.chainClass 1) ∪
                  (T.singSet s₁ ∪ T.singSet s₂)) (.inr sq)).trans hd_sq4.le
                rw [degInto_union hd1, degInto_union (T.singSet_disjoint hs12_ne),
                  hsq_s1, hsq_s2] at hle
                omega
              have hsq_in_UM : (.inr sq : LRVertex T) ∈ U₀ ∪ E.chainClass 1 :=
                mem_union_right _ (hch1_eq ▸ mem_union_right _ (mem_singleton_self _))
              have hs0_in_UM : (.inr s₀ : LRVertex T) ∈ U₀ ∪ E.chainClass 1 :=
                mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_singleton_self _)))
              exact not_three_unbalanced hT.isLR hj3_ge1 hj3_lt
                hm_UM (hm_sing_j3 s₁ hse1) (hm_sing_j3 s₂ hse2)
                (fun e ↦ by
                  have hc := congrArg Finset.card e
                  rw [card_union_of_disjoint
                    (disjoint_of_mem_colorPartition hU0_mem hch1_mem_j2 hne_U0_ch1),
                    E.chainClass_card hK_pos, T.card_singSet] at hc; split_ifs at hc <;> omega)
                (fun e ↦ by
                  have hc := congrArg Finset.card e
                  rw [card_union_of_disjoint
                    (disjoint_of_mem_colorPartition hU0_mem hch1_mem_j2 hne_U0_ch1),
                    E.chainClass_card hK_pos, T.card_singSet] at hc; split_ifs at hc <;> omega)
                (fun e ↦ hs12_ne (T.singSet_inj e))
                (by rw [hCr_j3', isUnbalancedWrt_iff]; exact ⟨.inr s₀, hs0_in_UM, .inr sq,
                  hsq_in_UM, by omega⟩)
                (by rw [hCr_j3', isUnbalancedWrt_iff]; exact ⟨.inr s₀, hs0_in_UM, .inr sq,
                  hsq_in_UM, by omega⟩)
                (by rw [hCr_j3', isUnbalancedWrt_iff]; exact ⟨.inr s₀, hs0_in_UM, .inr sq,
                  hsq_in_UM, by omega⟩)
          · -- Layout 1B (`sp sq 2 = true`): `U₀ ∪ M1` is `4`-regular closed!
            have r4 : classDeg T.toGraph M1 (E.chainClass 0) = some 4 := by
              have r := hspec.2.2.2.2.2.2.2.2.2.1
              simpa [hc60_eq, hsp_sq, show E.c - 1 = 1 by omega, M1] using r
            refine not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
              ⟨.inr s₀, mem_union_left _ (mem_union_right _
                (mem_union_right _ (mem_singleton_self _)))⟩ (d := 4) (S := U₀ ∪ E.chainClass 1)
              fun v hv ↦ ?_
            have hdv4 : T.toGraph.degree v = 4 := (mem_union.1 hv).elim (hdeg_U0 v) (hall4 v)
            refine ⟨?_, hdv4⟩
            rcases mem_union.1 hv with hvU | hvM
            · exact (degInto_eq_degree_of_partition_zero_outside hvU (fun C hC hnsub ↦
                hU0_zero_other C hC (fun e ↦ hnsub (by rw [e]; exact subset_union_left))
                  (fun e ↦ hnsub (by rw [e]; exact subset_union_right)))).trans hdv4
            · rw [hch1_eq] at hvM
              have hd4 := (classDeg_eq_some_iff.1 r4).2 v hvM
              have hge : 4 ≤ degInto T.toGraph (U₀ ∪ E.chainClass 1) v := by
                have := degInto_mono (G := T.toGraph)
                  (subset_union_left.trans subset_union_left :
                    E.chainClass 0 ⊆ U₀ ∪ E.chainClass 1) v
                omega
              have hle := (degInto_le_degree (U₀ ∪ E.chainClass 1) v).trans hdv4.le
              omega
    -- By `isSplitPair_dichotomy`, `j₀ - 2 = 1` and `U₀ ∪ E.chainClass 1 = univ`!
    rcases isSplitPair_dichotomy hT.isLR (by omega) (by omega) hsp_j2 with
      ⟨_, huniv1, hdiff_deg1⟩ | ⟨_, _, hsame1⟩
    · have hl_t_cases : (T.ell = 2 ∧ E.t = 0) ∨ (T.ell = 1 ∧ E.t = 1) := by
        by_contra hnc
        have hK2 : 2 ≤ E.lp + E.t := by have := E.ht; omega
        obtain ⟨z, hz⟩ := E.chainClass_nonempty (m := 2) hK2
        have hm_in : z ∈ U₀ ∪ E.chainClass 1 := huniv1 ▸ mem_univ z
        have hch2_j2 : E.chainClass 2 ∈ colorPartition T.toGraph (j₀ - 2) := by
          rw [show j₀ - 2 = j₀ - 1 - 1 by omega, hπ_j2]
          refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
          · have hc := congrArg Finset.card e
            rw [E.chainClass_card hK2, card_union_of_disjoint hdisj_c4s, T.card_singSet] at hc
            simp only [LRTemplate.c4_eq_union] at hc
            rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
              T.card_pSet (by omega), T.card_pSet (by omega)] at hc
            split_ifs at hc <;> omega
          · have := E.chainClass_inj hK2 (by omega) e; omega
          · rw [hπ_j1]
            refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
            · have hc := congrArg Finset.card e
              rw [E.chainClass_card hK2, T.card_singSet] at hc; split_ifs at hc <;> omega
            · have hc := congrArg Finset.card e; rw [E.chainClass_card hK2] at hc
              simp only [LRTemplate.c4_eq_union] at hc
              rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
                T.card_pSet (by omega), T.card_pSet (by omega)] at hc; split_ifs at hc <;> omega
            · rw [hπ_j0]
              by_cases h2lp : 2 ≤ E.lp
              · exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
                  mem_image.2 ⟨2, mem_Iic.2 h2lp, rfl⟩
              · have ht1 : E.t = 1 := by have := E.ht; omega
                obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
                have : E.lp + 1 = 2 := by omega
                rw [← this]
                exact mem_union_right _ (by
                  simp [StandardEndData.chainClass_eq_ite, StandardEndData.mt_eq_cases,
                    show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq])
        rcases mem_union.1 hm_in with hzU | hz1
        · exact Finset.disjoint_left.1
            (disjoint_of_mem_colorPartition hch2_j2 hU0_mem (fun e ↦ by
              have hc := congrArg Finset.card e
              rw [E.chainClass_card hK2, card_union_of_disjoint hdisj_ch0_Cs,
                E.chainClass_card (Nat.zero_le _)] at hc
              have : 1 ≤ Cs.card := card_pos.2 ⟨.inr s₀, mem_union_right _ (mem_singleton_self _)⟩
              split_ifs at hc <;> omega)) hz hzU
        · exact Finset.disjoint_left.1
            (disjoint_of_mem_colorPartition hch2_j2 hch1_mem_j2
              (fun e ↦ by have := E.chainClass_inj hK2 hK_pos e; omega)) hz hz1
      -- Common degree-4 deductions on `P_0`, `P_{a-1}`, `P_{b+1}` in `E.chainClass 0`:
      rcases hl_t_cases with ⟨hl2, ht0⟩ | ⟨hl1, ht1⟩
      · -- `T.ell = 2, E.t = 0`: `sporadicDeg24 0`!
        have hnP8 : T.nP = 8 := by omega
        have ha_4 : T.a = 4 := by omega
        have hb_5 : T.b = 5 := by omega
        have hlp1 : E.lp = 1 := by omega
        have hnS1 : T.nS = 1 := by
          by_contra hne1
          have hp := Fin.pos s₀
          obtain ⟨s', hs'_ne⟩ : ∃ s' : Fin T.nS, s' ≠ s₀ := by
            by_cases h0 : s₀.1 = 0
            · exact ⟨⟨1, by omega⟩, fun e ↦ by have := congrArg Fin.val e; simp [h0] at this⟩
            · exact ⟨⟨0, by omega⟩, fun e ↦ h0 (congrArg Fin.val e).symm⟩
          have hm : (.inr s' : LRVertex T) ∈ U₀ ∪ E.chainClass 1 := huniv1 ▸ mem_univ _
          dsimp [U₀, Cs] at hm; rw [hchain0] at hm; simp only [LRTemplate.c4_eq_union] at hm
          simp only [mem_union] at hm
          rcases hm with ((h0 | h3 | h6) | ((h4 | h5) | hs)) | hch1
          · exact disjoint_left.1 (T.pSet_disjoint_singSet _ _) h0 (mem_singleton_self _)
          · exact disjoint_left.1 (T.pSet_disjoint_singSet _ _) h3 (mem_singleton_self _)
          · exact disjoint_left.1 (T.pSet_disjoint_singSet _ _) h6 (mem_singleton_self _)
          · exact disjoint_left.1 (T.pSet_disjoint_singSet _ _) h4 (mem_singleton_self _)
          · exact disjoint_left.1 (T.pSet_disjoint_singSet _ _) h5 (mem_singleton_self _)
          · exact hs'_ne (Sum.inr.inj (mem_singleton.1 hs))
          · rw [StandardEndData.chainClass_eq_ite] at hch1
            simp only [hlp1, le_refl, ↓reduceIte, LRTemplate.c6_eq_union, mem_union] at hch1
            rcases hch1 with h | h | h <;>
              exact disjoint_left.1 (T.pSet_disjoint_singSet _ _) h (mem_singleton_self _)
        obtain ⟨_, _, hi1, hi2, hi7, k1, k2, k7, sp1, sp2, sp7⟩ :=
          E.obs_degree_bottom6_t0 hmax (by omega) ht0
        simp only [show E.c = 2 by omega, hnP8] at hi1 hi2 hi7 k1 k2 k7 sp1 sp2 sp7
        have hspc0_0 : T.spCount 0 = 0 := (T.spCount_eq_zero_iff 0).2 fun s ↦ by
          have : s = s₀ := Fin.ext (by have := s.2; have := s₀.2; omega)
          exact this ▸ hsp_s0_0
        have hspc3_1 : T.spCount 3 = 1 ∧ T.spCount 6 = 1 := by
          have f3 : univ.filter (fun s : Fin T.nS ↦ T.sp s 3) = {s₀} :=
            eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _,
              by rw [← show T.a - 1 = 3 by omega]; exact hsp_s0_a1⟩,
              fun s _ ↦ Fin.ext (by have := s.2; have := s₀.2; omega)⟩
          have f6 : univ.filter (fun s : Fin T.nS ↦ T.sp s 6) = {s₀} :=
            eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _,
              by rw [← show T.b + 1 = 6 by omega]; exact hsp_s0_b1⟩,
              fun s _ ↦ Fin.ext (by have := s.2; have := s₀.2; omega)⟩
          exact ⟨by simp only [LRTemplate.spCount_eq_card]; rw [f3, card_singleton],
            by simp only [LRTemplate.spCount_eq_card]; rw [f6, card_singleton]⟩
        obtain ⟨x₀, hx₀⟩ := T.pSet_nonempty (m := 0) (by omega)
        obtain ⟨x₃, hx₃⟩ := T.pSet_nonempty (m := 3) (by omega)
        obtain ⟨x₆, hx₆⟩ := T.pSet_nonempty (m := 6) (by omega)
        have hd0 := (hdeg_U0 x₀ (mem_union_left _ (hchain0 ▸ mem_union_left _ hx₀))).symm.trans
          (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₀)
        have hd3 := (hdeg_U0 x₃ (mem_union_left _ (hchain0 ▸ mem_union_right _
          (mem_union_left _ (by simpa [ha_4] using hx₃))))).symm.trans
          (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₃)
        have hd6 := (hdeg_U0 x₆ (mem_union_left _ (hchain0 ▸ mem_union_right _
          (mem_union_right _ (by simpa [hb_5] using hx₆))))).symm.trans
          (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₆)
        simp only [LRTemplate.pairDegVal_eq_sum] at hd0 hd3 hd6
        simp only [Nat.lt_irrefl, Nat.zero_lt_succ, Nat.succ_ne_zero, show 0 + 1 < T.nP by omega,
          show 3 + 1 < T.nP by omega, show 6 + 1 < T.nP by omega, ↓reduceIte,
          show 3 ≠ T.a by omega, show 3 ≠ T.b by omega,
          show 6 ≠ T.a by omega, show 6 ≠ T.b by omega, or_self,
          (T.k22Count_eq_zero_iff 0).2 (fun j ↦ (hT.k22_zero_at_zero hmax j).1),
          hspc0_0, hspc3_1.1, hspc3_1.2] at hd0 hd3 hd6
        have hi0 : T.intr 0 = true := by cases b : T.intr 0 <;> simp [b] at hd0 ⊢
        have hi3 : T.intr 3 = true := by cases b : T.intr 3 <;> simp [b] at hd3 ⊢; omega
        have hkc3 : T.k22Count 3 = 0 := by omega
        have hi6 : T.intr 6 = true := by cases b : T.intr 6 <;> simp [b] at hd6 ⊢; omega
        have hkc6 : T.k22Count 6 = 0 := by omega
        refine IsClassifiedMax4.of_sporadic24 0 (by decide) ?_
        simp only [sporadicDeg24_eq_cases]
        exact T.iso_mkLRTemplate hnP8 ha_4 hb_5 (finCongr hnS1)
          (fun i hi ↦ by
            rcases (by omega :
              i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · simp [hi0]
            · simp [hi1]
            · simp [hi2]
            · simp [hi3]
            · simpa [ha_4] using hi_a
            · simpa [hb_5] using hi_b
            · simp [hi6]
            · simp [hi7])
          (fun i hi j hj hcl ↦ by
            have hkf : T.k22 i j = false := by
              rcases (by omega :
                i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact (hT.k22_zero_at_zero hmax j).1
              · exact (T.k22Count_eq_zero_iff 1).1 k1 j
              · exact (T.k22Count_eq_zero_iff 2).1 k2 j
              · exact (T.k22Count_eq_zero_iff 3).1 hkc3 j
              · exact ha_4 ▸ (hT.k22_zero_at_a hmax j).1
              · exact hb_5 ▸ (hT.k22_zero_at_b_of_ell_pos hmax hell_pos j).1
              · exact (T.k22Count_eq_zero_iff 6).1 hkc6 j
              · exact (T.k22Count_eq_zero_iff 7).1 k7 j
            rw [hkf]; simp)
          (fun s i hi ↦ by
            have hs : s = s₀ := Fin.ext (by have := s.2; have := s₀.2; omega)
            subst s
            have h0 : ((finCongr hnS1) s₀).1 = 0 := by have := ((finCongr hnS1) s₀).2; omega
            simp only [h0]
            rcases (by omega :
              i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · simp [hsp_s0_0]
            · simp [hsp_s0_other 1 (by omega) (by omega)]
            · simp [hsp_s0_other 2 (by omega) (by omega)]
            · simpa [ha_4] using hsp_s0_a1
            · simp [hsp_s0_other 4 (by omega) (by omega)]
            · simp [hsp_s0_other 5 (by omega) (by omega)]
            · simpa [hb_5] using hsp_s0_b1
            · simp [hsp_s0_other 7 (by omega) (by omega)])
          (fun s₁ s₂ hne ↦ by exfalso; exact hne (Fin.ext (by have := s₁.2; have := s₂.2; omega)))
      · -- `T.ell = 1, E.t = 1`: `sporadicDeg24 1`!
        have hnP6 : T.nP = 6 := by omega
        have ha_3 : T.a = 3 := by omega
        have hb_4 : T.b = 4 := by omega
        have hlp0 : E.lp = 0 := by omega
        obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
        have hsq_ne_s0 : sq ≠ s₀ := fun e ↦ hs₀_ne_sq (e ▸ hsq)
        have hch1_eq : E.chainClass 1 = T.pSet 1 ∪ T.singSet sq := by
          simp [StandardEndData.chainClass_eq_ite, hlp0, show E.c - 1 = 1 by omega, hsq]
        have hs_in_pair : ∀ s : Fin T.nS, s = sq ∨ s = s₀ := fun s ↦ by
          have hm : (.inr s : LRVertex T) ∈ U₀ ∪ E.chainClass 1 := huniv1 ▸ mem_univ _
          dsimp [U₀, Cs] at hm; rw [hchain0,
            hch1_eq] at hm; simp only [LRTemplate.c4_eq_union] at hm
          simp only [mem_union] at hm
          rcases hm with ((h0 | h2 | h5) | ((h3 | h4) | hs)) | (h1 | hsq_m)
          · exact (disjoint_left.1 (T.pSet_disjoint_singSet _ _) h0 (mem_singleton_self _)).elim
          · exact (disjoint_left.1 (T.pSet_disjoint_singSet _ _) h2 (mem_singleton_self _)).elim
          · exact (disjoint_left.1 (T.pSet_disjoint_singSet _ _) h5 (mem_singleton_self _)).elim
          · exact (disjoint_left.1 (T.pSet_disjoint_singSet _ _) h3 (mem_singleton_self _)).elim
          · exact (disjoint_left.1 (T.pSet_disjoint_singSet _ _) h4 (mem_singleton_self _)).elim
          · exact Or.inr (Sum.inr.inj (mem_singleton.1 hs))
          · exact (disjoint_left.1 (T.pSet_disjoint_singSet _ _) h1 (mem_singleton_self _)).elim
          · exact Or.inl (Sum.inr.inj (mem_singleton.1 hsq_m))
        have hnS2 : T.nS = 2 := by
          have hsub2 : ({sq, s₀} : Finset (Fin T.nS)) = univ := by
            ext s; simp [hs_in_pair s]
          have hc := congrArg Finset.card hsub2
          rw [card_pair hsq_ne_s0, card_univ, Fintype.card_fin] at hc
          exact hc.symm
        have hspec := E.ht1_spec sq hsq
        have hdeg_sq_ne4 : T.toGraph.degree (.inr sq) ≠ 4 := fun e ↦
          hdiff_deg1 (.inr s₀) (mem_union_right _ (mem_union_right _ (mem_singleton_self _)))
            (.inr sq) (hch1_eq ▸ mem_union_right _ (mem_singleton_self _)) (hdeg_s0.trans e.symm)
        have hsp_sq_c : T.sp sq 2 = false := by
          cases b : T.sp sq 2
          · rfl
          · exfalso
            have r4 := hspec.2.2.2.2.2.2.2.2.2.1
            rw [show E.c = 2 by omega, b] at r4
            have hd4 := (classDeg_eq_some_iff.1 r4).2 (.inr sq)
              (mem_union_right _ (mem_singleton_self _))
            simp only [Bool.toNat_true] at hd4
            have hle := degInto_le_degree (G := T.toGraph) (T.c6 E.d 2 0) (.inr sq)
            have hle4 := hmax (.inr sq)
            omega
        have hsp_sq_0 : T.sp sq 0 = false := by
          have := hspec.2.2.2.2.2.2.1
          simpa [show E.d - 1 = 0 by omega, show E.c = 2 by omega, hsp_sq_c] using this
        have hsp_sq_5 : T.sp sq 5 = true := by
          have := hspec.2.2.2.2.2.1
          simpa [show T.nP - 1 = 5 by omega, show E.c = 2 by omega, hsp_sq_c] using this
        have hsp_sq_1 : T.sp sq 1 = false := by
          cases b : T.sp sq 1
          · rfl
          · exfalso
            exact hdeg_sq_ne4 (hT.sing_full_of_two_pairs hmax (by decide) b hsp_sq_5).1
        have hsp_sq_34 : T.sp sq 3 = false ∧ T.sp sq 4 = false :=
          ⟨(T.spCount_eq_zero_iff 3).1 (ha_3 ▸ hspc_ab.1) sq,
           (T.spCount_eq_zero_iff 4).1 (hb_4 ▸ hspc_ab.2) sq⟩
        have hse_sq_all : ∀ s' : Fin T.nS, T.singEdge sq s' = false := fun s' ↦ by
          rcases hs_in_pair s' with h | h
          · rw [h]; exact T.singEdge_irrefl sq
          · rw [h]; exact (T.singEdge_symm sq s₀).trans (hse_s0 sq)
        have hdeg_sq_2 : T.toGraph.degree (.inr sq) = 2 := by
          rw [T.degree_sing_eq ha2 hab sq]
          have hspc1 : T.singPairCount sq = 1 := by
            have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {5} := by
              ext i; simp only [mem_filter, mem_range, mem_singleton]
              refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_sq_5⟩⟩
              rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
                rfl | rfl | rfl | rfl | rfl | rfl
              · rw [hsp_sq_0] at hs; cases hs
              · rw [hsp_sq_1] at hs; cases hs
              · rw [hsp_sq_c] at hs; cases hs
              · rw [hsp_sq_34.1] at hs; cases hs
              · rw [hsp_sq_34.2] at hs; cases hs
              · rfl
            simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
          rw [hspc1, (T.singSingCount_eq_zero_iff sq).2 hse_sq_all]
        obtain ⟨x₀, hx₀⟩ := T.pSet_nonempty (m := 0) (by omega)
        obtain ⟨x₁, hx₁⟩ := T.pSet_nonempty (m := 1) (by omega)
        obtain ⟨x₂, hx₂⟩ := T.pSet_nonempty (m := 2) (by omega)
        have hdeg_x1_2 : T.toGraph.degree x₁ = 2 :=
          (degree_eq_of_mem_colorPartition (by omega) hch1_mem_j2
            (hch1_eq ▸ mem_union_left _ hx₁)
            (hch1_eq ▸ mem_union_right _ (mem_singleton_self _))).trans hdeg_sq_2
        have hd0 := (hdeg_U0 x₀ (mem_union_left _ (hchain0 ▸ mem_union_left _ hx₀))).symm.trans
          (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₀)
        have hd1 := hdeg_x1_2.symm.trans (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₁)
        have hd2 := (hdeg_U0 x₂ (mem_union_left _ (hchain0 ▸ mem_union_right _
          (mem_union_left _ (by simpa [ha_3] using hx₂))))).symm.trans
          (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₂)
        have hspc0_0 : T.spCount 0 = 0 := (T.spCount_eq_zero_iff 0).2 fun s ↦ by
          rcases hs_in_pair s with rfl | rfl; exacts [hsp_sq_0, hsp_s0_0]
        have hspc1_0 : T.spCount 1 = 0 := (T.spCount_eq_zero_iff 1).2 fun s ↦ by
          rcases hs_in_pair s with rfl | rfl
          · exact hsp_sq_1
          · exact hsp_s0_other 1 (by omega) (by omega)
        have hspc2_1 : T.spCount 2 = 1 := by
          have f2 : univ.filter (fun s : Fin T.nS ↦ T.sp s 2) = {s₀} := by
            ext s; simp only [mem_filter, mem_univ, true_and, mem_singleton]
            rcases hs_in_pair s with rfl | rfl
            · simp [hsp_sq_c, hsq_ne_s0]
            · simpa [ha_3] using hsp_s0_a1
          simp only [LRTemplate.spCount_eq_card]; rw [f2, card_singleton]
        simp only [LRTemplate.pairDegVal_eq_sum] at hd0 hd1 hd2
        simp only [Nat.lt_irrefl, Nat.zero_lt_succ, Nat.succ_ne_zero, show 0 + 1 < T.nP by omega,
          show 1 + 1 < T.nP by omega, show 2 + 1 < T.nP by omega, ↓reduceIte,
          show 1 ≠ T.a by omega, show 1 ≠ T.b by omega,
          show 2 ≠ T.a by omega, show 2 ≠ T.b by omega, or_self,
          (T.k22Count_eq_zero_iff 0).2 (fun j ↦ (hT.k22_zero_at_zero hmax j).1),
          hspc0_0, hspc1_0, hspc2_1] at hd0 hd1 hd2
        have hi0 : T.intr 0 = true := by cases b : T.intr 0 <;> simp [b] at hd0 ⊢
        have hi1 : T.intr 1 = false := by cases b : T.intr 1 <;> simp [b] at hd1 ⊢; omega
        have hkc1 : T.k22Count 1 = 0 := by omega
        have hi2 : T.intr 2 = true := by cases b : T.intr 2 <;> simp [b] at hd2 ⊢; omega
        have hkc2 : T.k22Count 2 = 0 := by omega
        have hi5 : T.intr 5 = true := by
          have := hspec.2.2.2.2.2.2.2.1
          simpa [show E.c = 2 by omega, show T.nP - 1 = 5 by omega, hi2] using this.symm
        let σ : Fin T.nS ≃ Fin 2 :=
          { toFun := fun s ↦ if s = sq then ⟨0, by decide⟩ else ⟨1, by decide⟩
            invFun := fun i ↦ if i.1 = 0 then sq else s₀
            left_inv := fun s ↦ by
              rcases hs_in_pair s with rfl | rfl <;> simp [hsq_ne_s0.symm]
            right_inv := fun i ↦ by fin_cases i <;> simp [hsq_ne_s0.symm] }
        refine IsClassifiedMax4.of_sporadic24 1 (by decide) ?_
        simp only [sporadicDeg24_eq_cases]
        exact T.iso_mkLRTemplate hnP6 ha_3 hb_4 σ
          (fun i hi ↦ by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
              rfl | rfl | rfl | rfl | rfl | rfl
            · simp [hi0]
            · simp [hi1]
            · simp [hi2]
            · simpa [ha_3] using hi_a
            · simpa [hb_4] using hi_b
            · simp [hi5])
          (fun i hi j hj hcl ↦ by
            have hkf : T.k22 i j = false := by
              rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
                rfl | rfl | rfl | rfl | rfl | rfl
              · exact (hT.k22_zero_at_zero hmax j).1
              · exact (T.k22Count_eq_zero_iff 1).1 hkc1 j
              · exact (T.k22Count_eq_zero_iff 2).1 hkc2 j
              · exact ha_3 ▸ (hT.k22_zero_at_a hmax j).1
              · exact hb_4 ▸ (hT.k22_zero_at_b_of_ell_pos hmax hell_pos j).1
              · rw [T.k22_symm]
                rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
                  rfl | rfl | rfl | rfl | rfl | rfl
                · exact (hT.k22_zero_at_zero hmax 5).1
                · exact (T.k22Count_eq_zero_iff 1).1 hkc1 5
                · exact (T.k22Count_eq_zero_iff 2).1 hkc2 5
                · exact ha_3 ▸ (hT.k22_zero_at_a hmax 5).1
                · exact hb_4 ▸ (hT.k22_zero_at_b_of_ell_pos hmax hell_pos 5).1
                · exact T.k22_clean 5 5 (Or.inl ⟨by omega, by omega⟩)
            rw [hkf]; simp)
          (fun s i hi ↦ by
            rcases hs_in_pair s with rfl | rfl
            · simp only [σ, Equiv.coe_fn_mk, ↓reduceIte]
              rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
                rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [hsp_sq_0, hsp_sq_1, hsp_sq_c, hsp_sq_34.1, hsp_sq_34.2, hsp_sq_5]
            · simp only [σ, Equiv.coe_fn_mk, hsq_ne_s0.symm, ↓reduceIte]
              rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
                rfl | rfl | rfl | rfl | rfl | rfl
              · simp [hsp_s0_0]
              · simp [hsp_s0_other 1 (by omega) (by omega)]
              · simpa [ha_3] using hsp_s0_a1
              · simp [hsp_s0_other 3 (by omega) (by omega)]
              · simp [hsp_s0_other 4 (by omega) (by omega)]
              · simpa [hb_4] using hsp_s0_b1)
          (fun s₁ s₂ hne ↦ by
            rcases hs_in_pair s₁ with rfl | rfl <;> rcases hs_in_pair s₂ with rfl | rfl
            · exact absurd rfl hne
            · simp [hse_sq_all]
            · simp [hse_s0]
            · exact absurd rfl hne)
    · exfalso
      exact hnot_ch1_deg4 fun y hy ↦
        (hsame1 y (mem_union_right _ hy) (.inr s₀)
          (mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_singleton_self _))))).trans
          hdeg_s0


end DLSingleton

end Papers.arxiv_2510_20802
