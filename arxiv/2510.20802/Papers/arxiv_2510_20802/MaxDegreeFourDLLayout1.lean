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
# Section 5 Case `d = ℓ`, Lemma 5.8 Layout 1 (`MaxDegreeFourDLLayout1`)

This module formalizes **Lemma 5.8, Layout 1** (`main.tex:1224-1231`, Figure 7a) under standard
Lean axioms: when `E.d = T.ell`, `T.a = 2`, and `B₀ = E.chainClass 0`, `T.toGraph` is
isomorphic to `sporadicDeg34 1`, `sporadicDeg24 2`, `sporadicDeg34 2`, or `sporadicDeg24 12`.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DLLayout1

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

include hmax in
/-- **Lemma 5.8, Layout 1** (`main.tex:1224-1231`, Figure 7a): `T.ell = 1`, `E.t = 0` (`T.a = 2`)
yields exclusively `sporadicDeg34 1`, `sporadicDeg24 2`, `sporadicDeg34 2`,
  and `sporadicDeg24 12`. -/
theorem StandardEndData.lem_d_eq_l_layout1 (hd : E.d = T.ell)
    (hsp_B₀ : IsSplitPair T.toGraph (E.q - T.ell) (T.c4 0) (E.chainClass 0))
    (hl1 : T.ell = 1) (ht0 : E.t = 0) (ha_2 : T.a = 2)
    (hk1n : T.k22 1 (T.nP - 1) = true) (hi0 : T.intr 0 = true) (hi1 : T.intr 1 = false)
    (hin : T.intr (T.nP - 1) = true) (hspc0 : T.spCount 0 = 0) (hspc1 : T.spCount 1 = 0)
    (hspcn : T.spCount (T.nP - 1) = 0) (hdeg_B0 : ∀ x ∈ E.chainClass 0, T.toGraph.degree x = 4) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt; have hbd := hT.hb_dist
  obtain ⟨hell_pos, hlp_eq, hc_eq, ha_eq, hj0_eq, hj0_ge1, hj0_lt, hchain0, _, hπ_j0⟩ :=
    E.d_eq_ell_setup hd
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hsq_n : E.singQ = none := E.hsingQ.1 ht0
  have hmt_empty : E.mt = ∅ := by simp [StandardEndData.mt_eq_cases, hsq_n]
  have hlp0 : E.lp = 0 := by omega
  have hk_1_other : ∀ j, j ≠ T.nP - 1 → T.k22 1 j = false := fun j hne ↦ by
    cases b : T.k22 1 j
    · rfl
    · exact absurd (hT.k22_unique hmax b hk1n) hne
  have hkn_other : ∀ j, j ≠ 1 → T.k22 (T.nP - 1) j = false := fun j hne ↦ by
    cases b : T.k22 (T.nP - 1) j
    · rfl
    · exact absurd (hT.k22_unique hmax b ((T.k22_symm _ _).trans hk1n)) hne
  rcases isSplitPair_dichotomy hT.isLR hj0_ge1 (by omega) hsp_B₀ with
    ⟨_, huniv0, hdiff0⟩ | ⟨hj0_ge2, _, hsame0⟩
  · -- `T.c4 0 ∪ E.chainClass 0 = univ`: `T.b = 3`, `T.nP = 5`, `T.nS = 0` → `sporadicDeg34 1`
    have hb_3 : T.b = 3 := by
      rcases hbd with hb1 | hb2
      · omega
      · exfalso
        obtain ⟨x, hx⟩ := T.pSet_nonempty (m := 3) (by omega)
        have hm : x ∈ T.c4 0 ∪ E.chainClass 0 := huniv0 ▸ mem_univ x
        rw [hchain0] at hm; simp only [LRTemplate.c4_eq_union] at hm; simp only [mem_union] at hm
        rcases hm with (h1 | h2) | (h3 | h4 | h5)
        · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 3 ≠ T.a)) hx h1
        · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 3 ≠ T.b)) hx h2
        · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 3 ≠ 0)) hx h3
        · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 3 ≠ T.a - 1)) hx h4
        · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 3 ≠ T.b + 1)) hx h5
    have hnP5 : T.nP = 5 := by omega
    have hnS0 : T.nS = 0 := by
      by_contra hne0
      let s : Fin T.nS := ⟨0, Nat.pos_of_ne_zero hne0⟩
      have hm : (.inr s : LRVertex T) ∈ T.c4 0 ∪ E.chainClass 0 := huniv0 ▸ mem_univ _
      rw [hchain0] at hm; simp only [LRTemplate.c4_eq_union] at hm; simp only [mem_union] at hm
      rcases hm with (h | h) | (h | h | h) <;>
        (simp only [LRTemplate.pSet_eq_dite,
          LRTemplate.pairSet_eq_pair] at h; split_ifs at h <;> simp at h)
    obtain ⟨x₂, hx₂⟩ := T.pSet_nonempty (m := 2) (by omega)
    obtain ⟨x₃, hx₃⟩ := T.pSet_nonempty (m := 3) (by omega)
    obtain ⟨x₀, hx₀⟩ := T.pSet_nonempty (m := 0) (by omega)
    have hne4_2 : T.toGraph.degree x₂ ≠ 4 := fun e ↦
      hdiff0 x₂ (mem_union_left _ (ha_2 ▸ hx₂)) x₀ (hchain0 ▸ mem_union_left _ hx₀)
        (e.trans (hdeg_B0 x₀ (hchain0 ▸ mem_union_left _ hx₀)).symm)
    have hne4_3 : T.toGraph.degree x₃ ≠ 4 := fun e ↦
      hdiff0 x₃ (mem_union_right _ (hb_3 ▸ hx₃)) x₀ (hchain0 ▸ mem_union_left _ hx₀)
        (e.trans (hdeg_B0 x₀ (hchain0 ▸ mem_union_left _ hx₀)).symm)
    have hd2 := T.degree_of_mem_pSet ha2 hab hb (by omega) hx₂
    have hd3 := T.degree_of_mem_pSet ha2 hab hb (by omega) hx₃
    simp only [LRTemplate.pairDegVal_eq_sum] at hd2 hd3
    simp only [show 2 + 1 < T.nP by omega, show 3 + 1 < T.nP by omega, ↓reduceIte,
      ha_2, hb_3, true_or, or_true,
      (T.k22Count_eq_zero_iff 2).2 (fun j ↦ ha_2 ▸ (hT.k22_zero_at_a hmax j).1),
      (T.k22Count_eq_zero_iff 3).2 (fun j ↦ hb_3 ▸ (hT.k22_zero_at_b_of_ell_pos hmax hell_pos j).1),
      (T.spCount_eq_zero_iff 2).2 (fun s ↦ by exfalso; have := s.2; omega),
      (T.spCount_eq_zero_iff 3).2 (fun s ↦ by exfalso; have := s.2; omega)] at hd2 hd3
    have hi2 : T.intr 2 = false := by
      cases b : T.intr 2
      · rfl
      · exfalso; rw [b] at hd2; exact hne4_2 (by simpa using hd2)
    have hi3 : T.intr 3 = false := by
      cases b : T.intr 3
      · rfl
      · exfalso; rw [b] at hd3; exact hne4_3 (by simpa using hd3)
    refine IsClassifiedMax4.of_sporadic34 1 (by decide) ?_
    simp only [sporadicDeg34_eq_cases]
    exact T.iso_mkLRTemplate hnP5 ha_2 hb_3 (finCongr hnS0)
      (fun i hi ↦ by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
          rfl | rfl | rfl | rfl | rfl
        · simp [hi0]
        · simp [hi1]
        · simp [hi2]
        · simp [hi3]
        · simpa [hnP5] using hin)
      (fun i hi j hj hcl ↦ by
        by_cases he : (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1)
        · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa [hnP5] using hk1n
          · rw [T.k22_symm]; simpa [hnP5] using hk1n
        · have hkf : T.k22 i j = false := by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
              rfl | rfl | rfl | rfl | rfl
            · exact (hT.k22_zero_at_zero hmax j).1
            · exact hk_1_other j (by omega)
            · exact ha_2 ▸ (hT.k22_zero_at_a hmax j).1
            · exact hb_3 ▸ (hT.k22_zero_at_b_of_ell_pos hmax hell_pos j).1
            · rw [← show T.nP - 1 = 4 by omega]; exact hkn_other j (by omega)
          rw [hkf]; symm; rw [decide_eq_false_iff_not]; simp; omega)
      (fun s ↦ by exfalso; have := s.2; omega)
      (fun s ↦ by exfalso; have := s.2; omega)
  · -- `2 ≤ E.q - 1`, `U₁ := T.c4 0 ∪ E.chainClass 0` has uniform degree `4`!
    let j₀ := E.q - T.ell
    let U₁ := T.c4 0 ∪ E.chainClass 0
    obtain ⟨x₀, hx₀⟩ := T.pSet_nonempty (m := 0) (by omega)
    have hdeg_U1 : ∀ x ∈ U₁, T.toGraph.degree x = 4 := fun x hx ↦
      (hsame0 x hx x₀ (mem_union_right _ (hchain0 ▸ mem_union_left _ hx₀))).trans
        (hdeg_B0 x₀ (hchain0 ▸ mem_union_left _ hx₀))
    have hB0_cl_U1 : ∀ x ∈ E.chainClass 0, degInto T.toGraph U₁ x = 4 := fun x hx ↦ by
      refine (degInto_eq_degree_of_adj_mem fun w hadj ↦ ?_).trans (hdeg_B0 x hx)
      rcases w with ⟨j, β⟩ | s
      · have hne_mid : j.1 ≠ T.a + 1 ∨ T.b = T.a + 1 := by
          by_cases hbm : T.b = T.a + 2
          · left; intro ej
            have hj_m : (.inl (j, β) : LRVertex T) ∈ T.pSet (T.a + 1) := by
              rw [← ej]; cases β <;> simp [LRTemplate.pSet_eq_dite, j.2, LRTemplate.pairSet_eq_pair]
            rw [hchain0] at hx; simp only [LRTemplate.c4_eq_union] at hx
            simp only [mem_union] at hx
            rcases hx with h0 | h1 | hn
            · have g := (classDeg_eq_some_iff.1 (T.classDeg_pSet_k22 ha2 hab (i := 0) (j := T.a + 1)
                (by omega) (by omega) (by omega) (by omega) (by omega))).2 x h0
              rw [(hT.k22_zero_at_zero hmax (T.a + 1)).1] at g; simp at g
              have hp : 0 < degInto T.toGraph (T.pSet (T.a + 1)) x :=
                card_pos.2 ⟨_, mem_inter.2 ⟨(T.toGraph.mem_neighborFinset x _).2 hadj, hj_m⟩⟩
              omega
            · have g := (classDeg_eq_some_iff.1 (T.classDeg_pSet_k22 ha2 hab (i := 1) (j := T.a + 1)
                (by omega) (by omega) (by omega) (by omega) (by omega))).2 x
                (by rwa [show T.a - 1 = 1 by omega] at h1)
              rw [hk_1_other (T.a + 1) (by omega)] at g; simp at g
              have hp : 0 < degInto T.toGraph (T.pSet (T.a + 1)) x :=
                card_pos.2 ⟨_, mem_inter.2 ⟨(T.toGraph.mem_neighborFinset x _).2 hadj, hj_m⟩⟩
              omega
            · have g := (classDeg_eq_some_iff.1 (T.classDeg_pSet_k22 ha2 hab (i := T.nP - 1)
                (j := T.a + 1) (by omega) (by omega) (by omega) (by omega) (by omega))).2 x
                (by rwa [show T.b + 1 = T.nP - 1 by omega] at hn)
              rw [hkn_other (T.a + 1) (by omega)] at g; simp at g
              have hp : 0 < degInto T.toGraph (T.pSet (T.a + 1)) x :=
                card_pos.2 ⟨_, mem_inter.2 ⟨(T.toGraph.mem_neighborFinset x _).2 hadj, hj_m⟩⟩
              omega
          · exact Or.inr (by omega)
        have : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = T.a ∨ j.1 = T.b ∨ j.1 = T.b + 1 := by
          have := j.2; omega
        have hj_in : (.inl (j, β) : LRVertex T) ∈ T.pSet j.1 := by
          cases β <;> simp [LRTemplate.pSet_eq_dite, j.2, LRTemplate.pairSet_eq_pair]
        rcases this with e | e | e | e | e
        · exact mem_union_right _ (hchain0 ▸ mem_union_left _ (e ▸ hj_in))
        · exact mem_union_right _ (hchain0 ▸ mem_union_right _
            (mem_union_left _ (by rwa [show T.a - 1 = j.1 by omega])))
        · exact mem_union_left _ (mem_union_left _ (e ▸ hj_in))
        · exact mem_union_left _ (mem_union_right _ (e ▸ hj_in))
        · exact mem_union_right _ (hchain0 ▸ mem_union_right _
            (mem_union_right _ (e ▸ hj_in)))
      · exfalso
        rw [hchain0] at hx; simp only [LRTemplate.c4_eq_union] at hx; simp only [mem_union] at hx
        rcases hx with h0 | h1 | hn
        · have g := (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 0)
            (by omega) s).1).2 x h0
          rw [(T.spCount_eq_zero_iff 0).1 hspc0 s] at g; simp at g
          have hp : 0 < degInto T.toGraph (T.singSet s) x :=
            card_pos.2 ⟨_, mem_inter.2 ⟨(T.toGraph.mem_neighborFinset x _).2 hadj,
              mem_singleton_self _⟩⟩
          omega
        · have g := (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 1)
            (by omega) s).1).2 x (by rwa [show T.a - 1 = 1 by omega] at h1)
          rw [(T.spCount_eq_zero_iff 1).1 hspc1 s] at g; simp at g
          have hp : 0 < degInto T.toGraph (T.singSet s) x :=
            card_pos.2 ⟨_, mem_inter.2 ⟨(T.toGraph.mem_neighborFinset x _).2 hadj,
              mem_singleton_self _⟩⟩
          omega
        · have g := (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.nP - 1)
            (by omega) s).1).2 x (by rwa [show T.b + 1 = T.nP - 1 by omega] at hn)
          rw [(T.spCount_eq_zero_iff (T.nP - 1)).1 hspcn s] at g; simp at g
          have hp : 0 < degInto T.toGraph (T.singSet s) x :=
            card_pos.2 ⟨_, mem_inter.2 ⟨(T.toGraph.mem_neighborFinset x _).2 hadj,
              mem_singleton_self _⟩⟩
          omega
    have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by omega
    have hj1_add : (j₀ - 1) + 1 = j₀ := by omega
    obtain ⟨_, _, hdisj_c4B, hCr_j1, hπ_j1⟩ :=
      splitClass_eq_union_of_isSplitPair hT.isLR hj1_lt (by simpa [hj1_add] using hsp_B₀)
    rw [hj1_add] at hπ_j1
    have hCr_j1' : splitClass hT.isLR (j₀ - 1) hj1_lt = U₁ := by convert hCr_j1 using 2; omega
    have hU1_mem : U₁ ∈ colorPartition T.toGraph (j₀ - 1) := by
      rw [hπ_j1]; exact mem_insert_self _ _
    have hB0_zero_ext : ∀ C ∈ colorPartition T.toGraph (j₀ - 1), C ≠ U₁ →
        classDeg T.toGraph (E.chainClass 0) C = some 0 := fun C hC hne ↦
      classDeg_eq_some_iff.2 ⟨E.chainClass_nonempty (Nat.zero_le _), fun x hx ↦
        (adj_mem_and_degInto_zero_of_degInto_eq_degree
          ((hB0_cl_U1 x hx).trans (hdeg_B0 x hx).symm)).2 C
          (disjoint_of_mem_colorPartition hU1_mem hC hne.symm)⟩
    -- `U₁` cannot be closed, so `c4 0` has `degInto U₁ < 4`, making `U₁` unbalanced wrt `U₁`!
    obtain ⟨u_out, hu_out, w_out, hadj_out, hw_not_U1⟩ :
        ∃ u ∈ T.c4 0, ∃ w, T.toGraph.Adj u w ∧ w ∉ U₁ := by
      by_contra hnone; push Not at hnone
      refine not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
        ⟨x₀, mem_union_right _ (hchain0 ▸ mem_union_left _ hx₀)⟩ (S := U₁) (d := 4) fun v hv ↦ ?_
      refine ⟨?_, hdeg_U1 v hv⟩
      rcases mem_union.1 hv with hvc | hvb
      · exact (degInto_eq_degree_of_adj_mem (hnone v hvc)).trans (hdeg_U1 v hv)
      · exact hB0_cl_U1 v hvb
    have hB0_U1 : classDeg T.toGraph (E.chainClass 0) U₁ = some 4 :=
      classDeg_eq_some_iff.2 ⟨E.chainClass_nonempty (Nat.zero_le _), hB0_cl_U1⟩
    have hc4_U1_lt4 : degInto T.toGraph U₁ u_out < 4 := by
      have hss : T.toGraph.neighborFinset u_out ∩ U₁ ⊂ T.toGraph.neighborFinset u_out :=
        Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun e ↦ hw_not_U1
          (mem_inter.1 (e.symm ▸ (T.toGraph.mem_neighborFinset _ _).2 hadj_out)).2⟩
      have hlt := card_lt_card hss
      rw [T.toGraph.card_neighborFinset_eq_degree, hdeg_U1 u_out (mem_union_left _ hu_out)] at hlt
      exact hlt
    have hu_U1_self : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 1) hj1_lt) U₁ := by
      rw [hCr_j1']
      exact isUnbalancedWrt_iff.2 ⟨u_out, mem_union_left _ hu_out,
        x₀, mem_union_right _ (hchain0 ▸ mem_union_left _ hx₀), by
          rw [hB0_cl_U1 x₀ (hchain0 ▸ mem_union_left _ hx₀)]; omega⟩
    obtain ⟨B₁, hB₁_mem, hB₁_ne, hu_B1, hsp_j1, _, _⟩ :=
      exists_splitPair_partner hT.isLR (by omega : 0 < j₀ - 1) hj1_lt hU1_mem hu_U1_self
    -- `B₁` cannot be a singleton (otherwise `U₁ ∪ {s}` is `4`-regular closed!).
    have hB₁_not_sing : ∀ s : Fin T.nS, B₁ ≠ T.singSet s := by
      intro s he; subst he
      obtain ⟨_, d_s, fd_s⟩ := isBalancedWrt_iff.1
        (isBalancedWrt_of_mem_succ (by simpa [hj1_add] using hsp_B₀.mem_left) hB₁_mem)
      have hd_s_pos : 0 < d_s := by
        by_contra hz
        have hc4_0 : classDeg T.toGraph (T.c4 0) (T.singSet s) = some 0 :=
          classDeg_eq_some_iff.2 ⟨nonempty_of_mem_colorPartition hsp_B₀.mem_left,
            fun u hu ↦ (fd_s u hu).trans (by omega)⟩
        exact not_isBalancedWrt_of_isUnbalancedWrt hu_B1
          (isBalancedWrt_of_classDeg_some (hCr_j1 ▸ classDeg_union_left hc4_0
            (hB0_zero_ext _ hB₁_mem hB₁_ne)))
      have hsp_sa : T.sp s T.a = true := by
        obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := T.a) (by omega)
        have e := (fd_s xa (mem_union_left _ hxa)).symm.trans
          ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (by omega) s).1).2 xa hxa)
        cases b : T.sp s T.a <;> simp [b] at e ⊢; omega
      have hsp_sb : T.sp s T.b = true := by
        obtain ⟨xb, hxb⟩ := T.pSet_nonempty (m := T.b) (by omega)
        have e := (fd_s xb (mem_union_right _ hxb)).symm.trans
          ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (by omega) s).1).2 xb hxb)
        cases b : T.sp s T.b <;> simp [b] at e ⊢; omega
      obtain ⟨hd_s4, hsp_s_o, hse_s0⟩ :=
        hT.sing_full_of_two_pairs hmax (by omega : T.a ≠ T.b) hsp_sa hsp_sb
      have hsp_s_ab_1 : d_s = 1 := by
        obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := T.a) (by omega)
        have := (fd_s xa (mem_union_left _ hxa)).symm.trans
          ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (by omega) s).1).2 xa hxa)
        simpa [hsp_sa] using this
      obtain ⟨_, dc4_U1, fdc4_U1⟩ := isBalancedWrt_iff.1
        (isBalancedWrt_of_mem_succ (by simpa [hj1_add] using hsp_B₀.mem_left) hU1_mem)
      have heod := (equal_opposite_deg_diff hT.isLR (by omega : 0 < j₀ - 1) hj1_lt
        hsp_j1 (by simpa [hj1_add] using hsp_B₀)
        (classDeg_eq_some_iff.2 ⟨nonempty_of_mem_colorPartition hsp_B₀.mem_left, fdc4_U1⟩)
        (classDeg_eq_some_iff.2 ⟨nonempty_of_mem_colorPartition hsp_B₀.mem_left,
          fun u hu ↦ (fd_s u hu).trans hsp_s_ab_1⟩)
        hB0_U1 (hB0_zero_ext _ hB₁_mem hB₁_ne)).1
      have hdisj_Us : Disjoint U₁ (T.singSet s) :=
        disjoint_of_mem_colorPartition hU1_mem hB₁_mem hB₁_ne.symm
      refine not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
        ⟨.inr s, mem_union_right _ (mem_singleton_self _)⟩ (S := U₁ ∪ T.singSet s) (d := 4)
        fun v hv ↦ ?_
      simp only [U₁, mem_union] at hv
      rcases hv with (hvc | hvb) | hvs
      · rw [degInto_union hdisj_Us, fdc4_U1 v hvc, fd_s v hvc, hdeg_U1 v (mem_union_left _ hvc)]
        omega
      · have h0 := (classDeg_eq_some_iff.1 (hB0_zero_ext _ hB₁_mem hB₁_ne)).2 v hvb
        rw [degInto_union hdisj_Us, hB0_cl_U1 v hvb, h0, hdeg_B0 v hvb]; omega
      · rw [mem_singleton.1 hvs]
        refine ⟨(degInto_eq_degree_of_adj_mem fun w hadj ↦ ?_).trans hd_s4, hd_s4⟩
        rcases w with ⟨j, β⟩ | s'
        · rw [T.toGraph_adj_iff ha2 hab] at hadj; simp only [LRTemplate.adjBool_eq_match] at hadj
          have hsp_j : T.sp s j.1 = true := by simp [LRTemplate.sp_eq_dite, j.2, hadj]
          have : j.1 = T.a ∨ j.1 = T.b := by
            by_contra hn; push Not at hn
            rw [hsp_s_o j.1 hn.1 hn.2] at hsp_j; cases hsp_j
          have hj_in : (.inl (j, β) : LRVertex T) ∈ T.pSet j.1 := by
            cases β <;> simp [LRTemplate.pSet_eq_dite, j.2, LRTemplate.pairSet_eq_pair]
          rcases this with e | e
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (e ▸ hj_in)))
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (e ▸ hj_in)))
        · rw [T.toGraph_adj_iff ha2 hab] at hadj; simp only [LRTemplate.adjBool_eq_match] at hadj
          rw [hse_s0 s'] at hadj; cases hadj
    -- Hence `T.b = 4` (`T.nP = 6`) and `B₁ = T.pSet 3`!
    have hb_4_and_B1 : T.b = 4 ∧ B₁ = T.pSet 3 := by
      have hB1' := hB₁_mem; rw [hπ_j1, mem_insert] at hB1'
      rcases hB1' with rfl | hBe
      · exact absurd rfl hB₁_ne
      · have hB0' := (mem_erase.1 (mem_erase.1 hBe).2).2
        rw [hπ_j0, hmt_empty, union_empty, hlp0, Iic_zero, image_singleton] at hB0'
        simp only [mem_union, mem_singleton, StandardEndData.singAtQ_eq_image, hsq_n, ne_eq,
          reduceCtorEq, not_false_eq_true, filter_true, mem_image, mem_univ, true_and] at hB0'
        rcases hB0' with ((⟨s, rfl⟩ | rfl) | rfl) | hMid
        · exact absurd rfl (hB₁_not_sing s)
        · exact absurd rfl (mem_erase.1 (mem_erase.1 hBe).2).1
        · exact absurd rfl (mem_erase.1 hBe).1
        · by_cases hb2 : T.b = T.a + 2
          · simp only [hb2, ↓reduceIte, mem_singleton] at hMid
            exact ⟨by omega, by simpa [ha_2] using hMid⟩
          · simp [hb2] at hMid
    obtain ⟨hb_4, rfl⟩ := hb_4_and_B1
    have hnP6 : T.nP = 6 := by omega
    have gc4_p3 : classDeg T.toGraph (T.c4 0) (T.pSet 3) = some 1 :=
      classDeg_union_left
        (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl (by omega)))
        (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr (by omega)))
    obtain ⟨_, dc4_U1, fdc4_U1⟩ := isBalancedWrt_iff.1
      (isBalancedWrt_of_mem_succ (by simpa [hj1_add] using hsp_B₀.mem_left) hU1_mem)
    have heod := (equal_opposite_deg_diff hT.isLR (by omega : 0 < j₀ - 1) hj1_lt
      hsp_j1 (by simpa [hj1_add] using hsp_B₀)
      (classDeg_eq_some_iff.2 ⟨nonempty_of_mem_colorPartition hsp_B₀.mem_left, fdc4_U1⟩)
      gc4_p3 hB0_U1 (hB0_zero_ext _ hB₁_mem hB₁_ne)).1
    have hdc4_U1_3 : dc4_U1 = 3 := by omega
    have hdisj_U1_p3 : Disjoint U₁ (T.pSet 3) :=
      disjoint_of_mem_colorPartition hU1_mem hB₁_mem hB₁_ne.symm
    have hU1_cl_all : ∀ x ∈ U₁, degInto T.toGraph (U₁ ∪ T.pSet 3) x = 4 := fun x hx ↦ by
      rw [degInto_union hdisj_U1_p3]
      rcases mem_union.1 hx with hxc | hxb
      · rw [fdc4_U1 x hxc, hdc4_U1_3, (classDeg_eq_some_iff.1 gc4_p3).2 x hxc]
      · rw [hB0_cl_U1 x hxb,
          (classDeg_eq_some_iff.1 (hB0_zero_ext _ hB₁_mem hB₁_ne)).2 x hxb]
    have hsp_ab_0 : T.spCount 2 = 0 ∧ T.spCount 4 = 0 := by
      refine ⟨(T.spCount_eq_zero_iff 2).2 fun s ↦ ?_, (T.spCount_eq_zero_iff 4).2 fun s ↦ ?_⟩
      · obtain ⟨x₂, hx₂⟩ := T.pSet_nonempty (m := 2) (by omega)
        have hx₂_U : x₂ ∈ U₁ := mem_union_left _ (mem_union_left _ (ha_2 ▸ hx₂))
        have hz := (adj_mem_and_degInto_zero_of_degInto_eq_degree
          ((hU1_cl_all x₂ hx₂_U).trans (hdeg_U1 x₂ hx₂_U).symm)).2 (T.singSet s)
          (disjoint_union_left.2 ⟨disjoint_union_left.2
            ⟨disjoint_union_left.2 ⟨T.pSet_disjoint_singSet _ _, T.pSet_disjoint_singSet _ _⟩,
             hchain0 ▸ disjoint_union_left.2 ⟨T.pSet_disjoint_singSet _ _,
               disjoint_union_left.2 ⟨T.pSet_disjoint_singSet _ _, T.pSet_disjoint_singSet _ _⟩⟩⟩,
            T.pSet_disjoint_singSet _ _⟩)
        have g := (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (by omega) s).1).2 x₂ hx₂
        rw [hz] at g; cases b : T.sp s 2 <;> simp [b] at g ⊢
      · obtain ⟨x₄, hx₄⟩ := T.pSet_nonempty (m := 4) (by omega)
        have hx₄_U : x₄ ∈ U₁ := mem_union_left _ (mem_union_right _ (hb_4 ▸ hx₄))
        have hz := (adj_mem_and_degInto_zero_of_degInto_eq_degree
          ((hU1_cl_all x₄ hx₄_U).trans (hdeg_U1 x₄ hx₄_U).symm)).2 (T.singSet s)
          (disjoint_union_left.2 ⟨disjoint_union_left.2
            ⟨disjoint_union_left.2 ⟨T.pSet_disjoint_singSet _ _, T.pSet_disjoint_singSet _ _⟩,
             hchain0 ▸ disjoint_union_left.2 ⟨T.pSet_disjoint_singSet _ _,
               disjoint_union_left.2 ⟨T.pSet_disjoint_singSet _ _, T.pSet_disjoint_singSet _ _⟩⟩⟩,
            T.pSet_disjoint_singSet _ _⟩)
        have g := (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (by omega) s).1).2 x₄ hx₄
        rw [hz] at g; cases b : T.sp s 4 <;> simp [b] at g ⊢
    have hi24 : T.intr 2 = true ∧ T.intr 4 = true := by
      obtain ⟨x₂, hx₂⟩ := T.pSet_nonempty (m := 2) (by omega)
      obtain ⟨x₄, hx₄⟩ := T.pSet_nonempty (m := 4) (by omega)
      have hd2 := (hdeg_U1 x₂ (mem_union_left _ (mem_union_left _ (ha_2 ▸ hx₂)))).symm.trans
        (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₂)
      have hd4 := (hdeg_U1 x₄ (mem_union_left _ (mem_union_right _ (hb_4 ▸ hx₄)))).symm.trans
        (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₄)
      simp only [LRTemplate.pairDegVal_eq_sum] at hd2 hd4
      simp only [show 2 + 1 < T.nP by omega, show 4 + 1 < T.nP by omega, ↓reduceIte,
        ha_2, hb_4, true_or, or_true,
        (T.k22Count_eq_zero_iff 2).2 (fun j ↦ ha_2 ▸ (hT.k22_zero_at_a hmax j).1),
        (T.k22Count_eq_zero_iff 4).2 (fun j ↦ hb_4 ▸
          (hT.k22_zero_at_b_of_ell_pos hmax hell_pos j).1), hsp_ab_0.1, hsp_ab_0.2] at hd2 hd4
      exact ⟨by cases b : T.intr 2 <;> simp [b] at hd2 ⊢,
        by cases b : T.intr 4 <;> simp [b] at hd4 ⊢⟩
    have hkc3_0 : T.k22Count 3 = 0 := (T.k22Count_eq_zero_iff 3).2 fun j ↦ by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ 6 ≤ j) with
        rfl | rfl | rfl | rfl | rfl | rfl | hj6
      · exact (hT.k22_zero_at_zero hmax 3).2
      · exact (T.k22_symm 3 1).trans (hk_1_other 3 (by omega))
      · exact T.k22_clean 3 2 (Or.inl ⟨by omega, by omega⟩)
      · exact T.k22_clean 3 3 (Or.inl ⟨by omega, by omega⟩)
      · exact T.k22_clean 3 4 (Or.inl ⟨by omega, by omega⟩)
      · exact (T.k22_symm 3 5).trans (by
          rw [← show T.nP - 1 = 5 by omega]; exact hkn_other 3 (by decide))
      · simp [LRTemplate.k22_eq_dite, show ¬ (j < T.nP) by omega]
    have hk_all_6 : ∀ i < 6, ∀ j < 6,
        ¬ ((i ≤ j + 1 ∧ j ≤ i + 1) ∨ (i = 0 ∧ (j = 2 ∨ j = 4)) ∨ (j = 0 ∧ (i = 2 ∨ i = 4))) →
        T.k22 i j = decide ((i, j) ∈ [(1, 5)] ∨ (j, i) ∈ [(1, 5)]) := by
      intro i hi j hj hcl
      by_cases he : (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1)
      · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [hnP6] using hk1n
        · rw [T.k22_symm]; simpa [hnP6] using hk1n
      · have hkf : T.k22 i j = false := by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
            rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hT.k22_zero_at_zero hmax j).1
          · exact hk_1_other j (by omega)
          · exact ha_2 ▸ (hT.k22_zero_at_a hmax j).1
          · exact (T.k22Count_eq_zero_iff 3).1 hkc3_0 j
          · exact hb_4 ▸ (hT.k22_zero_at_b_of_ell_pos hmax hell_pos j).1
          · rw [← show T.nP - 1 = 5 by omega]; exact hkn_other j (by omega)
        rw [hkf]; symm; rw [decide_eq_false_iff_not]; simp; omega
    -- Apply `isSplitPair_dichotomy` to `hsp_j1 : IsSplitPair (j₀ - 1) U₁ (T.pSet 3)`:
    rcases isSplitPair_dichotomy hT.isLR (by omega) (by omega) hsp_j1 with
      ⟨_, huniv1, _⟩ | ⟨hj1_ge2, _, hsame1⟩
    · -- `U₁ ∪ P_3 = univ`: `T.nS = 0` → `sporadicDeg24 2` (`intr 3 = false`) or `sporadicDeg34 2`!
      have hnS0 : T.nS = 0 := by
        by_contra hne0
        let s : Fin T.nS := ⟨0, Nat.pos_of_ne_zero hne0⟩
        have hm : (.inr s : LRVertex T) ∈ U₁ ∪ T.pSet 3 := huniv1 ▸ mem_univ _
        rw [show U₁ = T.c4 0 ∪ (T.pSet 0 ∪ T.c4 1) by simp [U₁, hchain0]] at hm
        simp only [LRTemplate.c4_eq_union] at hm; simp only [mem_union] at hm
        rcases hm with ((h | h) | (h | h | h)) | h <;>
          (simp only [LRTemplate.pSet_eq_dite,
            LRTemplate.pairSet_eq_pair] at h; split_ifs at h <;> simp at h)
      cases hi3_b : T.intr 3
      · refine IsClassifiedMax4.of_sporadic24 2 (by decide) ?_
        simp only [sporadicDeg24_eq_cases]
        exact T.iso_mkLRTemplate hnP6 ha_2 hb_4 (finCongr hnS0)
          (fun i hi ↦ by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
              rfl | rfl | rfl | rfl | rfl | rfl
            · simp [hi0]
            · simp [hi1]
            · simp [hi24.1]
            · simp [hi3_b]
            · simp [hi24.2]
            · simpa [hnP6] using hin)
          hk_all_6 (fun s ↦ by exfalso; have := s.2; omega)
          (fun s ↦ by exfalso; have := s.2; omega)
      · refine IsClassifiedMax4.of_sporadic34 2 (by decide) ?_
        simp only [sporadicDeg34_eq_cases]
        exact T.iso_mkLRTemplate hnP6 ha_2 hb_4 (finCongr hnS0)
          (fun i hi ↦ by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
              rfl | rfl | rfl | rfl | rfl | rfl
            · simp [hi0]
            · simp [hi1]
            · simp [hi24.1]
            · simp [hi3_b]
            · simp [hi24.2]
            · simpa [hnP6] using hin)
          hk_all_6 (fun s ↦ by exfalso; have := s.2; omega)
          (fun s ↦ by exfalso; have := s.2; omega)
    · -- `2 ≤ j₀ - 1`, `deg(P_3) = 4` → `intr 3 = true`, `spCount 3 = 1` → `sporadicDeg24 12`!
      let U₂ := U₁ ∪ T.pSet 3
      have hdeg_U2 : ∀ x ∈ U₂, T.toGraph.degree x = 4 := fun x hx ↦
        (hsame1 x hx x₀ (mem_union_left _ (mem_union_right _
          (hchain0 ▸ mem_union_left _ hx₀)))).trans (hdeg_B0 x₀ (hchain0 ▸ mem_union_left _ hx₀))
      obtain ⟨x₃, hx₃⟩ := T.pSet_nonempty (m := 3) (by omega)
      have hd3 := (hdeg_U2 x₃ (mem_union_right _ hx₃)).symm.trans
        (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₃)
      simp only [LRTemplate.pairDegVal_eq_sum] at hd3
      simp only [show 3 + 1 < T.nP by omega, ↓reduceIte,
        show 3 ≠ T.a by omega, show 3 ≠ T.b by omega, or_self,
        hkc3_0] at hd3
      have hspc3_ge1 : 1 ≤ T.spCount 3 := by cases b : T.intr 3 <;> simp [b] at hd3 <;> omega
      obtain ⟨s₀, hs₀_flt⟩ := card_pos.1 hspc3_ge1
      have hsp_s0_3 : T.sp s₀ 3 = true := (mem_filter.1 hs₀_flt).2
      have hsp_not3 : ∀ (s : Fin T.nS) (i : ℕ), i < 6 → i ≠ 3 → T.sp s i = false := by
        intro s i hi hn3
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl
        · exact (T.spCount_eq_zero_iff 0).1 hspc0 s
        · exact (T.spCount_eq_zero_iff 1).1 hspc1 s
        · exact (T.spCount_eq_zero_iff 2).1 hsp_ab_0.1 s
        · exact (T.spCount_eq_zero_iff 4).1 hsp_ab_0.2 s
        · exact (T.spCount_eq_zero_iff 5).1 (by rw [← show T.nP - 1 = 5 by omega]; exact hspcn) s
      have hj2_lt : (j₀ - 2) + 1 < Fintype.card (LRVertex T) := by omega
      have hj2_add : (j₀ - 2) + 1 = j₀ - 1 := by omega
      obtain ⟨_, _, _, hCr_j2, hπ_j2⟩ :=
        splitClass_eq_union_of_isSplitPair hT.isLR hj2_lt (hj2_add.symm ▸ hsp_j1)
      rw [hj2_add] at hπ_j2
      have hCr_j2' : splitClass hT.isLR (j₀ - 2) hj2_lt = U₂ := by convert hCr_j2 using 2; omega
      have hU2_mem : U₂ ∈ colorPartition T.toGraph (j₀ - 2) := by
        rw [show j₀ - 2 = j₀ - 1 - 1 by omega, hπ_j2]; exact mem_insert_self _ _
      have hsing_j2 : ∀ s : Fin T.nS, T.singSet s ∈ colorPartition T.toGraph (j₀ - 2) := fun s ↦ by
        rw [show j₀ - 2 = j₀ - 1 - 1 by omega, hπ_j2]
        refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
        · have hc := congrArg Finset.card e; rw [T.card_singSet,
          T.card_pSet (by omega)] at hc; omega
        · have hc := congrArg Finset.card e
          rw [T.card_singSet, card_union_of_disjoint hdisj_c4B, E.chainClass_card (Nat.zero_le _)]
            at hc; simp at hc
        · rw [hπ_j1]
          refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
          · have hc := congrArg Finset.card e
            rw [T.card_singSet, E.chainClass_card (Nat.zero_le _)] at hc; simp at hc
          · have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
            simp only [LRTemplate.c4_eq_union] at hc
            rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
              T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega
          · rw [hπ_j0]
            exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
              mem_union_left _ <| mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, by simp [hsq_n]⟩, rfl⟩
      have hU1_s_zero : ∀ s : Fin T.nS, classDeg T.toGraph U₁ (T.singSet s) = some 0 := fun s ↦
        classDeg_eq_some_iff.2 ⟨⟨x₀, mem_union_right _ (hchain0 ▸ mem_union_left _ hx₀)⟩,
          fun x hx ↦ (adj_mem_and_degInto_zero_of_degInto_eq_degree
            ((hU1_cl_all x hx).trans (hdeg_U1 x hx).symm)).2 (T.singSet s)
            (disjoint_of_mem_colorPartition hU2_mem (hsing_j2 s) (fun e ↦ by
              have hc := congrArg Finset.card e
              rw [card_union_of_disjoint hdisj_U1_p3, T.card_pSet (by omega), T.card_singSet] at hc
              omega))⟩
      have gp3_s0 : classDeg T.toGraph (T.pSet 3) (T.singSet s₀) = some 1 := by
        simpa [hsp_s0_3] using (T.classDeg_pSet_singSet ha2 hab (i := 3) (by omega) s₀).1
      have hsub_j2 : U₁ ⊆ splitClass hT.isLR (j₀ - 2) hj2_lt ∧
          T.pSet 3 ⊆ splitClass hT.isLR (j₀ - 2) hj2_lt := by
        rw [hCr_j2']; exact ⟨subset_union_left, subset_union_right⟩
      have hu_s0 := isUnbalancedWrt_of_subsets hsub_j2.1 hsub_j2.2 (hU1_s_zero s₀) gp3_s0
        (by decide)
      -- Could `spCount 3 = 2` (`intr 3 = false`)? Then `U₂` is unbalanced wrt `U₂`, `{s₀}`, `{s₁}`!
      have hi3 : T.intr 3 = true := by
        cases hi3_b : T.intr 3
        · exfalso
          have hspc3_2 : T.spCount 3 = 2 := by simp [hi3_b] at hd3; omega
          obtain ⟨s₁, s₂, hs₁, hs₂, hs12⟩ := one_lt_card_iff.1 (by
            simp only [LRTemplate.spCount_eq_card] at hspc3_2; omega :
            1 < (univ.filter (fun s : Fin T.nS ↦ T.sp s 3)).card)
          have gp3_s1 : classDeg T.toGraph (T.pSet 3) (T.singSet s₁) = some 1 := by
            simpa [(mem_filter.1 hs₁).2] using
              (T.classDeg_pSet_singSet ha2 hab (i := 3) (by omega) s₁).1
          have gp3_s2 : classDeg T.toGraph (T.pSet 3) (T.singSet s₂) = some 1 := by
            simpa [(mem_filter.1 hs₂).2] using
              (T.classDeg_pSet_singSet ha2 hab (i := 3) (by omega) s₂).1
          have gU1_U2 : classDeg T.toGraph U₁ U₂ = some 4 :=
            classDeg_eq_some_iff.2 ⟨⟨x₀, mem_union_right _ (hchain0 ▸ mem_union_left _ hx₀)⟩,
              hU1_cl_all⟩
          have gp3_U2 : classDeg T.toGraph (T.pSet 3) U₂ = some 2 := by
            refine classDeg_eq_some_iff.2 ⟨T.pSet_nonempty (by omega), fun x hx ↦ ?_⟩
            have hd_x := hdeg_U2 x (mem_union_right _ hx)
            have hle := (degInto_le_degree (U₂ ∪ (T.singSet s₁ ∪ T.singSet s₂)) x).trans hd_x.le
            have hd_s1 : Disjoint U₂ (T.singSet s₁) :=
              disjoint_of_mem_colorPartition hU2_mem (hsing_j2 s₁) (fun e ↦ by
                have hc := congrArg Finset.card e
                rw [card_union_of_disjoint hdisj_U1_p3, T.card_pSet (by omega),
                  T.card_singSet] at hc; omega)
            have hd_s2 : Disjoint U₂ (T.singSet s₂) :=
              disjoint_of_mem_colorPartition hU2_mem (hsing_j2 s₂) (fun e ↦ by
                have hc := congrArg Finset.card e
                rw [card_union_of_disjoint hdisj_U1_p3, T.card_pSet (by omega),
                  T.card_singSet] at hc; omega)
            rw [degInto_union (disjoint_union_right.2 ⟨hd_s1, hd_s2⟩),
              degInto_union (T.singSet_disjoint hs12),
              (classDeg_eq_some_iff.1 gp3_s1).2 x hx,
              (classDeg_eq_some_iff.1 gp3_s2).2 x hx] at hle
            have hge2 : 2 ≤ degInto T.toGraph U₂ x := by
              have hc : degInto T.toGraph (T.c4 0) x = 2 := by
                have g := classDeg_union_right (T.pSet_disjoint (by omega))
                  (T.classDeg_pSet_consec ha2 hab (i := 3) (j := 2)
                    (by omega) (by omega) (Or.inr rfl))
                  (T.classDeg_pSet_consec ha2 hab (i := 3) (j := 4)
                    (by omega) (by omega) (Or.inl rfl))
                exact (classDeg_eq_some_iff.1 (by simpa [LRTemplate.c4_eq_union, ha_2,
                  hb_4] using g)).2
                  x hx
              have := degInto_mono (G := T.toGraph) (subset_union_left.trans subset_union_left :
                T.c4 0 ⊆ U₂) x
              omega
            omega
          exact not_three_unbalanced hT.isLR (by omega) hj2_lt hU2_mem (hsing_j2 s₁) (hsing_j2 s₂)
            (fun e ↦ by
              have hc := congrArg Finset.card e
              rw [card_union_of_disjoint hdisj_U1_p3, T.card_pSet (by omega),
                T.card_singSet] at hc; omega)
            (fun e ↦ by
              have hc := congrArg Finset.card e
              rw [card_union_of_disjoint hdisj_U1_p3, T.card_pSet (by omega),
                T.card_singSet] at hc; omega)
            (fun e ↦ hs12 (T.singSet_inj e))
            (isUnbalancedWrt_of_subsets hsub_j2.1 hsub_j2.2 gU1_U2 gp3_U2 (by decide))
            (isUnbalancedWrt_of_subsets hsub_j2.1 hsub_j2.2 (hU1_s_zero s₁) gp3_s1 (by decide))
            (isUnbalancedWrt_of_subsets hsub_j2.1 hsub_j2.2 (hU1_s_zero s₂) gp3_s2 (by decide))
        · rfl
      have hspc3_1 : T.spCount 3 = 1 := by simp [hi3] at hd3; omega
      have hsp_s0_uniq : ∀ s : Fin T.nS, T.sp s 3 = true → s = s₀ := fun s hs ↦
        T.eq_of_spCount_eq_one hspc3_1 hs hsp_s0_3
      have gU1_U2 : classDeg T.toGraph U₁ U₂ = some 4 :=
        classDeg_eq_some_iff.2 ⟨⟨x₀, mem_union_right _ (hchain0 ▸ mem_union_left _ hx₀)⟩,
          hU1_cl_all⟩
      have gp3_U2 : classDeg T.toGraph (T.pSet 3) U₂ = some 3 := by
        refine classDeg_eq_some_iff.2 ⟨T.pSet_nonempty (by omega), fun x hx ↦ ?_⟩
        have hd_x := hdeg_U2 x (mem_union_right _ hx)
        have hdisj_U2s0 : Disjoint U₂ (T.singSet s₀) :=
          disjoint_of_mem_colorPartition hU2_mem (hsing_j2 s₀) (fun e ↦ by
            have hc := congrArg Finset.card e
            rw [card_union_of_disjoint hdisj_U1_p3, T.card_pSet (by omega), T.card_singSet] at hc
            omega)
        have hcl : degInto T.toGraph (U₂ ∪ T.singSet s₀) x = 4 := by
          refine (degInto_eq_degree_of_adj_mem fun w hadj ↦ ?_).trans hd_x
          rcases w with ⟨j, β⟩ | s
          · have hj_in : (.inl (j, β) : LRVertex T) ∈ T.pSet j.1 := by
              cases β <;> simp [LRTemplate.pSet_eq_dite, j.2, LRTemplate.pairSet_eq_pair]
            rcases (by have := j.2; omega :
              j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4 ∨ j.1 = 5) with
              e | e | e | e | e | e
            · exact mem_union_left _ (mem_union_left _ (mem_union_right _
                (hchain0 ▸ mem_union_left _ (e ▸ hj_in))))
            · exact mem_union_left _ (mem_union_left _ (mem_union_right _
                (hchain0 ▸ mem_union_right _ (mem_union_left _
                  (by rwa [show T.a - 1 = j.1 by omega])))))
            · exact mem_union_left _ (mem_union_left _ (mem_union_left _
                (mem_union_left _ (by rwa [show T.a = j.1 by omega]))))
            · exact mem_union_left _ (mem_union_right _ (e ▸ hj_in))
            · exact mem_union_left _ (mem_union_left _ (mem_union_left _
                (mem_union_right _ (by rwa [show T.b = j.1 by omega]))))
            · exact mem_union_left _ (mem_union_left _ (mem_union_right _
                (hchain0 ▸ mem_union_right _ (mem_union_right _
                  (by rwa [show T.b + 1 = j.1 by omega])))))
          · obtain ⟨β', hxe⟩ := (T.mem_pSet_iff (by omega)).1 hx
            rw [hxe, T.toGraph_adj_iff ha2 hab] at hadj
            simp only [LRTemplate.adjBool_eq_match] at hadj
            have hsp_t : T.sp s 3 = true := by simp [LRTemplate.sp_eq_dite, hnP6, hadj]
            rw [hsp_s0_uniq s hsp_t]
            exact mem_union_right _ (mem_singleton_self _)
        rw [degInto_union hdisj_U2s0, (classDeg_eq_some_iff.1 gp3_s0).2 x hx] at hcl
        omega
      have hu_U2_self := isUnbalancedWrt_of_subsets hsub_j2.1 hsub_j2.2 gU1_U2 gp3_U2 (by decide)
      have hne_U2_s0 : U₂ ≠ T.singSet s₀ := fun e ↦ by
        have hc := congrArg Finset.card e
        rw [card_union_of_disjoint hdisj_U1_p3, T.card_pSet (by omega), T.card_singSet] at hc; omega
      obtain ⟨hsp_j2, _, _⟩ := isSplitPair_of_two_unbalanced hT.isLR (by omega : 0 < j₀ - 2)
        hj2_lt hU2_mem (hsing_j2 s₀) hne_U2_s0 hu_U2_self hu_s0
      rcases isSplitPair_dichotomy hT.isLR (by omega) (by omega) hsp_j2 with
        ⟨_, huniv2, _⟩ | ⟨hj2_ge2, _, hsame2⟩
      · -- `U₂ ∪ {s₀} = univ`: `T.nS = 1` → `sporadicDeg24 12`!
        have hnS1 : T.nS = 1 := by
          by_contra hne1
          have hp := Fin.pos s₀
          obtain ⟨s', hs'_ne⟩ : ∃ s' : Fin T.nS, s' ≠ s₀ := by
            by_cases h0 : s₀.1 = 0
            · exact ⟨⟨1, by omega⟩, fun e ↦ by have := congrArg Fin.val e; simp [h0] at this⟩
            · exact ⟨⟨0, by omega⟩, fun e ↦ h0 (congrArg Fin.val e).symm⟩
          have hm : (.inr s' : LRVertex T) ∈ U₂ ∪ T.singSet s₀ := huniv2 ▸ mem_univ _
          rw [show U₂ = (T.c4 0 ∪ (T.pSet 0 ∪ T.c4 1)) ∪ T.pSet 3 by
            simp [U₂, U₁, hchain0]] at hm
          simp only [LRTemplate.c4_eq_union] at hm; simp only [mem_union] at hm
          rcases hm with (((h | h) | (h | h | h)) | h) | hs
          · simp [LRTemplate.pSet_eq_dite, ha_2, hnP6, LRTemplate.pairSet_eq_pair] at h
          · simp [LRTemplate.pSet_eq_dite, hb_4, hnP6, LRTemplate.pairSet_eq_pair] at h
          · simp [LRTemplate.pSet_eq_dite, hnP6, LRTemplate.pairSet_eq_pair] at h
          · simp [LRTemplate.pSet_eq_dite, ha_2, hnP6, LRTemplate.pairSet_eq_pair] at h
          · simp [LRTemplate.pSet_eq_dite, hb_4, hnP6, LRTemplate.pairSet_eq_pair] at h
          · simp [LRTemplate.pSet_eq_dite, hnP6, LRTemplate.pairSet_eq_pair] at h
          · exact hs'_ne (Sum.inr.inj (mem_singleton.1 hs))
        refine IsClassifiedMax4.of_sporadic24 12 (by decide) ?_
        simp only [sporadicDeg24_eq_cases]
        exact T.iso_mkLRTemplate hnP6 ha_2 hb_4 (finCongr hnS1)
          (fun i hi ↦ by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
              rfl | rfl | rfl | rfl | rfl | rfl
            · simp [hi0]
            · simp [hi1]
            · simp [hi24.1]
            · simp [hi3]
            · simp [hi24.2]
            · simpa [hnP6] using hin)
          hk_all_6
          (fun s i hi ↦ by
            have hs : s = s₀ := Fin.ext (by have := s.2; have := s₀.2; omega)
            have h0 : ((finCongr hnS1) s).1 = 0 := by have := ((finCongr hnS1) s).2; omega
            simp only [h0, List.mem_singleton, Prod.mk.injEq, true_and]
            by_cases hi3_eq : i = 3
            · subst hi3_eq; simp [hs, hsp_s0_3]
            · rw [hsp_not3 s i hi hi3_eq]; simp [hi3_eq])
          (fun s₁ s₂ hne ↦ by exfalso; exact hne (Fin.ext (by have := s₁.2; have := s₂.2; omega)))
      · -- `2 ≤ j₀ - 2`, `deg(s₀) = 4`: refuted by `not_split_of_deg4_closed_union_sing`!
        exfalso
        have hdisj_U2s0 : Disjoint U₂ (T.singSet s₀) :=
          disjoint_of_mem_colorPartition hU2_mem (hsing_j2 s₀) hne_U2_s0
        have hU2_cl : ∀ u ∈ U₂, T.toGraph.degree u = 4 ∧
          degInto T.toGraph (U₂ ∪ T.singSet s₀) u = 4 := by
          intro u hu; refine ⟨hdeg_U2 u hu, ?_⟩
          rw [degInto_union hdisj_U2s0]
          rcases mem_union.1 hu with hu1 | hu3
          · rw [hU1_cl_all u hu1, (classDeg_eq_some_iff.1 (hU1_s_zero s₀)).2 u hu1]
          · rw [(classDeg_eq_some_iff.1 gp3_U2).2 u hu3, (classDeg_eq_some_iff.1 gp3_s0).2 u hu3]
        have hs0_deg4 : T.toGraph.degree (.inr s₀) = 4 :=
          (hsame2 (.inr s₀) (mem_union_right _ (mem_singleton_self _)) x₃
            (mem_union_left _ (mem_union_right _ hx₃))).trans
            (hdeg_U2 x₃ (mem_union_right _ hx₃))
        have hs0_spc1 : T.singPairCount s₀ = 1 := by
          have f : (range T.nP).filter (fun i ↦ T.sp s₀ i) = {3} := by
            ext i; simp only [mem_filter, mem_range, mem_singleton]
            refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_s0_3⟩⟩
            by_contra hne3; rw [hsp_not3 s₀ i (by omega) hne3] at hs; cases hs
          simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
        have hno_sing_U2 : ∀ s' : Fin T.nS, (.inr s' : LRVertex T) ∈ U₂ →
          T.singEdge s₀ s' = false := by
          intro s' hm; exfalso
          rw [show U₂ = (T.c4 0 ∪ (T.pSet 0 ∪ T.c4 1)) ∪ T.pSet 3 by
            simp [U₂, U₁, hchain0]] at hm
          simp only [LRTemplate.c4_eq_union] at hm; simp only [mem_union] at hm
          rcases hm with (((h | h) | (h | h | h)) | h) <;>
            (simp only [LRTemplate.pSet_eq_dite,
              LRTemplate.pairSet_eq_pair] at h; split_ifs at h <;> simp at h)
        have hj3_lt : (j₀ - 3) + 1 < Fintype.card (LRVertex T) := by omega
        have hj3_add : (j₀ - 3) + 1 = j₀ - 2 := by omega
        obtain ⟨_, _, _, _, hπ_j3⟩ :=
          splitClass_eq_union_of_isSplitPair hT.isLR hj3_lt (hj3_add.symm ▸ hsp_j2)
        rw [hj3_add] at hπ_j3
        exact hT.not_split_of_deg4_closed_union_sing (r := j₀ - 3) (by omega) hj3_lt
          (hj3_add.symm ▸ hsp_j2) hU2_cl hs0_deg4 hs0_spc1 hno_sing_U2 fun s' hs'_out ↦ by
            rw [show j₀ - 3 = j₀ - 2 - 1 by omega, hπ_j3]
            refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hs'_out (mem_union_right _
              (e ▸ mem_singleton_self _)), mem_erase.2 ⟨fun e ↦ ?_, hsing_j2 s'⟩⟩)
            have hc := congrArg Finset.card e
            rw [T.card_singSet, card_union_of_disjoint hdisj_U1_p3, T.card_pSet (by omega)] at hc
            omega


end DLLayout1

end Papers.arxiv_2510_20802
