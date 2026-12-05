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
# Section 5 Case `d = ℓ`, Lemma 5.8 Layout 3 (`b = a + 1`)

This module formalizes the `b = a + 1` branch of **Lemma 5.8, Layout 3** (`main.tex:1243-1249`,
Figure 7c) under standard Lean axioms, together with the shared `classDeg (chainClass 0) U₁` and
`deg(chainClass 1) ≠ 4` helpers reused in the `b = a + 2` branch:
* When `E.d = T.ell`, `T.b = T.a + 1`, and Layout 3 holds, `T.toGraph` is isomorphic to
  `sporadicDeg24 3` (`ℓ = 1, t = 1`, order `13`) or `sporadicDeg24 4` (`ℓ = 2, t = 0`, order `16`).
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DLLayout3Consec

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

private lemma StandardEndData.layout3_consec_preamble (hd : E.d = T.ell) :
    2 ≤ T.a ∧ T.a < T.b ∧ T.b < T.nP ∧ 0 < T.ell ∧ E.lp = T.ell - 1 ∧
      E.c = T.ell + E.t ∧ T.a = 2 * T.ell + E.t ∧ E.q - E.lp - 1 = E.q - T.ell ∧
      1 ≤ E.q - T.ell ∧ E.q - T.ell + 1 < Fintype.card (LRVertex T) ∧
      E.chainClass 0 = T.pSet 0 ∪ T.c4 1 ∧ T.b + T.ell = T.nP - 1 ∧
      colorPartition T.toGraph (E.q - T.ell) =
        (E.singAtQ ∪ {T.c4 0} ∪ (Iic E.lp).image E.chainClass ∪
          if T.b = T.a + 2 then {T.pSet (T.a + 1)} else ∅) ∪ E.mt := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hell_pos, hlp_eq, hc_eq, ha_eq, hj0_eq, hj0_ge1, hj0_lt, hchain0, _, hπ_j0⟩ :=
    E.d_eq_ell_setup hd
  exact ⟨ha2, hab, hb, hell_pos, hlp_eq, hc_eq, ha_eq, hj0_eq, hj0_ge1, hj0_lt, hchain0,
    by simp only [LRTemplate.ell_eq_sub]; omega, hπ_j0⟩

include hmax in
private lemma StandardEndData.classDeg_c4_zero_mt_zero (hd : E.d = T.ell)
    {sq : Fin T.nS} (hsq : E.singQ = some sq) :
    classDeg T.toGraph (T.c4 0) (T.pSet (E.c - 1) ∪ T.singSet sq) = some 0 := by
  obtain ⟨ha2, hab, hb, hell_pos, _, hc_eq, ha_eq, _, _, _, _, hbl, _⟩ :=
    E.layout3_consec_preamble hd
  have ht1 : E.t = 1 := (E.ht1_spec sq hsq).1
  have hc4_q1 : T.c4 0 ∈ colorPartition T.toGraph (E.q - 1) := by
    rw [E.partition_q_pred]
    exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
      mem_union_right _ <| mem_image.2 ⟨0, mem_range.2 hell_pos, rfl⟩
  have hcard4 : (T.c4 0).card = 4 := by
    simp only [LRTemplate.c4_eq_union]
    rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
      T.card_pSet (by omega), T.card_pSet (by omega)]
  exact (E.mt_non_singleton_zero hmax hsq hc4_q1 (by omega)
    (fun e ↦ by
      have hc := congrArg Finset.card e
      rw [card_union_of_disjoint (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega),
        T.card_singSet, hcard4] at hc; omega)
    (fun e ↦ by
      have hc := congrArg Finset.card e
      have hc6 : (T.c6 E.d E.c 0).card = 6 := by
        simp only [LRTemplate.c6_eq_union]
        rw [card_union_of_disjoint (disjoint_union_right.2
            ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩),
          card_union_of_disjoint (T.pSet_disjoint (by omega)),
          T.card_pSet (by omega), T.card_pSet (by omega), T.card_pSet (by omega)]
      rw [hc6, hcard4] at hc; omega)).2

include hmax in
/-- In **Lemma 5.8, Layout 3** (`E.d = T.ell`, `3 ≤ T.a`, `k22 (a - 1) (b + 1) = true`),
`E.chainClass 0` has `classDeg` `some 3` into `U₁ := T.c4 0 ∪ E.chainClass 0`, `some 1` into
`E.chainClass 1`, and `some 0` into every other class of `colorPartition (E.q - T.ell)` and
`colorPartition (E.q - T.ell - 1)`; and `T.c4 0` has `classDeg` `some 0` into `E.chainClass 1`. -/
theorem StandardEndData.layout3_base_degs (hd : E.d = T.ell)
    (hsp_B₀ : IsSplitPair T.toGraph (E.q - T.ell) (T.c4 0) (E.chainClass 0))
    (hK_pos : 0 < E.lp + E.t) (ha3 : 3 ≤ T.a)
    (hk_ab : T.k22 (T.a - 1) (T.b + 1) = true)
    (hi0 : T.intr 0 = true) (hia1 : T.intr (T.a - 1) = false)
    (hib1 : T.intr (T.b + 1) = false)
    (hsp_sq2_f : T.ell = 1 → E.t = 1 → ∀ sq, E.singQ = some sq → T.sp sq 2 = false)
    (hdeg_B0 : ∀ x ∈ E.chainClass 0, T.toGraph.degree x = 4) :
    let j₀ := E.q - T.ell
    let U₁ := T.c4 0 ∪ E.chainClass 0
    2 ≤ j₀ ∧
    (∀ x ∈ U₁, T.toGraph.degree x = 4) ∧
    E.chainStepDeg 0 = 1 ∧
    classDeg T.toGraph (E.chainClass 0) U₁ = some 3 ∧
    classDeg T.toGraph (E.chainClass 0) (E.chainClass 1) = some 1 ∧
    classDeg T.toGraph (T.c4 0) (E.chainClass 1) = some 0 ∧
    (∀ x ∈ E.chainClass 0, degInto T.toGraph (U₁ ∪ E.chainClass 1) x = 4) ∧
    (∀ C ∈ colorPartition T.toGraph (j₀ - 1),
      C ≠ U₁ → C ≠ E.chainClass 1 → classDeg T.toGraph (E.chainClass 0) C = some 0) := by
  dsimp only []
  obtain ⟨ha2, hab, hb, hell_pos, hlp_eq, hc_eq, ha_eq, hj0_eq, hj0_ge1, hj0_lt, hchain0, hbl,
    hπ_j0⟩ := E.layout3_consec_preamble hd
  let j₀ := E.q - T.ell
  let U₁ := T.c4 0 ∪ E.chainClass 0
  have hch1_mem_j0 : E.chainClass 1 ∈ colorPartition T.toGraph j₀ := by
    rw [hπ_j0]
    by_cases h1lp : 1 ≤ E.lp
    · exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨1, mem_Iic.2 h1lp, rfl⟩
    · obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
      exact mem_union_right _ (by
        simp [StandardEndData.chainClass_eq_ite, StandardEndData.mt_eq_cases, h1lp, hsq])
  have hch1_ne_c4 : E.chainClass 1 ≠ T.c4 0 := fun e ↦ by
    have hc := congrArg Finset.card e
    rw [E.chainClass_card hK_pos] at hc; simp only [LRTemplate.c4_eq_union] at hc
    rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
      T.card_pSet (by omega), T.card_pSet (by omega)] at hc
    split_ifs at hc <;> omega
  have hch1_ne_ch0 : E.chainClass 1 ≠ E.chainClass 0 := fun e ↦ by
    have := E.chainClass_inj hK_pos (Nat.zero_le _) e; omega
  have hU1_ne_univ : U₁ ≠ univ := fun e ↦ by
    obtain ⟨z, hz⟩ := E.chainClass_nonempty (m := 1) hK_pos
    have hm : z ∈ U₁ := e ▸ mem_univ z
    rcases mem_union.1 hm with hzc | hzb
    · exact Finset.disjoint_left.1
        (disjoint_of_mem_colorPartition hch1_mem_j0 hsp_B₀.mem_left hch1_ne_c4) hz hzc
    · exact Finset.disjoint_left.1
        (disjoint_of_mem_colorPartition hch1_mem_j0 hsp_B₀.mem_right hch1_ne_ch0) hz hzb
  have hstep1 : E.chainStepDeg 0 = 1 := by
    simp only [StandardEndData.chainStepDeg_eq_ite]
    by_cases h1lp : 1 ≤ E.lp
    · simp [show 0 < E.lp by omega]
    · simp only [show ¬ (0 < E.lp) by omega, ↓reduceIte]
      have hl1 : T.ell = 1 := by omega
      have ht1 : E.t = 1 := by have := E.ht; omega
      obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
      have hc2 : E.c = 2 := by omega
      simp [hsq, hc2, hsp_sq2_f hl1 ht1 sq hsq]
  have gB0_ch1 : classDeg T.toGraph (E.chainClass 0) (E.chainClass 1) = some 1 := by
    simpa [hstep1] using (E.chainClass_consec hmax (m := 0) hK_pos).1
  have gc4_ch1 : classDeg T.toGraph (T.c4 0) (E.chainClass 1) = some 0 := by
    by_cases h1lp : 1 ≤ E.lp
    · have hch_all : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph j₀ := by
        intro k hk; rw [hπ_j0]
        by_cases hkl : k ≤ E.lp
        · exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
            mem_image.2 ⟨k, mem_Iic.2 hkl, rfl⟩
        · have ht1 : E.t = 1 := by have := E.ht; omega
          obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
          have hke : k = E.lp + 1 := by omega
          subst hke; exact mem_union_right _ (by
            simp [StandardEndData.chainClass_eq_ite, StandardEndData.mt_eq_cases,
              show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq])
      have hne_ch : ∀ m ≤ E.lp + E.t, T.c4 0 ≠ E.chainClass m := fun m hm e ↦ by
        have hc := congrArg Finset.card e
        rw [E.chainClass_card hm] at hc; simp only [LRTemplate.c4_eq_union] at hc
        rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
          T.card_pSet (by omega), T.card_pSet (by omega)] at hc
        split_ifs at hc <;> omega
      exact (E.chainClass_other_zero hmax hj0_eq.symm.le hch_all le_rfl h1lp hsp_B₀.mem_left
        (hne_ch 0 (by omega)) (hne_ch 1 hK_pos) (fun h2 ↦ hne_ch 2 h2)).2
    · have ht1 : E.t = 1 := by have := E.ht; omega
      obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
      have hch1_eq : E.chainClass 1 = T.pSet (E.c - 1) ∪ T.singSet sq := by
        simp [StandardEndData.chainClass_eq_ite, h1lp, hsq]
      rw [hch1_eq]
      exact E.classDeg_c4_zero_mt_zero hmax hd hsq
  have gB0_U1 : classDeg T.toGraph (E.chainClass 0) U₁ = some 3 := by
    have hdisj_c4B : Disjoint (T.c4 0) (E.chainClass 0) :=
      disjoint_of_mem_colorPartition hsp_B₀.mem_left hsp_B₀.mem_right hsp_B₀.2.1
    have hd_0_c41 : Disjoint (T.pSet 0) (T.c4 1) :=
      disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
    have hd_a1_b1 : Disjoint (T.pSet (T.a - 1)) (T.pSet (T.b + 1)) := T.pSet_disjoint (by omega)
    have gp0_B0 : classDeg T.toGraph (T.pSet 0) (E.chainClass 0) = some 1 := by
      rw [hchain0]
      have g1 := T.classDeg_pSet_k22 ha2 hab (i := 0) (j := T.a - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have g2 := T.classDeg_pSet_k22 ha2 hab (i := 0) (j := T.b + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [(hT.k22_zero_at_zero hmax (T.a - 1)).1] at g1
      rw [(hT.k22_zero_at_zero hmax (T.b + 1)).1] at g2
      simpa [hi0] using classDeg_union_right hd_0_c41 (T.classDeg_pSet_self ha2 hab (by omega))
        (classDeg_union_right hd_a1_b1 g1 g2)
    have ga1_B0 : classDeg T.toGraph (T.pSet (T.a - 1)) (E.chainClass 0) = some 2 := by
      rw [hchain0]
      have g0 := T.classDeg_pSet_k22 ha2 hab (i := T.a - 1) (j := 0)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have gb := T.classDeg_pSet_k22 ha2 hab (i := T.a - 1) (j := T.b + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [(hT.k22_zero_at_zero hmax (T.a - 1)).2] at g0; rw [hk_ab] at gb
      simpa [hia1] using classDeg_union_right hd_0_c41 g0
        (classDeg_union_right hd_a1_b1 (T.classDeg_pSet_self ha2 hab (by omega)) gb)
    have gb1_B0 : classDeg T.toGraph (T.pSet (T.b + 1)) (E.chainClass 0) = some 2 := by
      rw [hchain0]
      have g0 := T.classDeg_pSet_k22 ha2 hab (i := T.b + 1) (j := 0)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have ga := T.classDeg_pSet_k22 ha2 hab (i := T.b + 1) (j := T.a - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [(hT.k22_zero_at_zero hmax (T.b + 1)).2] at g0; rw [T.k22_symm, hk_ab] at ga
      simpa [hib1] using classDeg_union_right hd_0_c41 g0
        (classDeg_union_right hd_a1_b1 ga (T.classDeg_pSet_self ha2 hab (by omega)))
    have g0_U : classDeg T.toGraph (T.pSet 0) U₁ = some 3 := by
      simpa using classDeg_union_right hdisj_c4B (T.classDeg_P0_c4_zero ha2 hab hb).1 gp0_B0
    have gc41_U : classDeg T.toGraph (T.c4 1) U₁ = some 3 := by
      simpa using classDeg_union_right hdisj_c4B (E.c4_all_consec_false hmax hell_pos).2.2.2
        (classDeg_union_left ga1_B0 gb1_B0)
    rw [hchain0]; exact classDeg_union_left g0_U gc41_U
  rcases isSplitPair_dichotomy hT.isLR hj0_ge1 (by omega) hsp_B₀ with
    ⟨_, huniv, _⟩ | ⟨hj0_ge2, _, hsame⟩
  · exact absurd huniv hU1_ne_univ
  · obtain ⟨x₀, hx₀⟩ := E.chainClass_nonempty (m := 0) (Nat.zero_le _)
    have hdeg_U1 : ∀ x ∈ U₁, T.toGraph.degree x = 4 := fun x hx ↦
      (hsame x hx x₀ (mem_union_right _ hx₀)).trans (hdeg_B0 x₀ hx₀)
    have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by omega
    have hj1_add : (j₀ - 1) + 1 = j₀ := by omega
    obtain ⟨_, _, _, _, hπ_j1⟩ :=
      splitClass_eq_union_of_isSplitPair hT.isLR hj1_lt (by simpa [hj1_add] using hsp_B₀)
    rw [hj1_add] at hπ_j1
    have hU1_mem : U₁ ∈ colorPartition T.toGraph (j₀ - 1) := by
      rw [hπ_j1]; exact mem_insert_self _ _
    have hch1_mem_j1 : E.chainClass 1 ∈ colorPartition T.toGraph (j₀ - 1) := by
      rw [hπ_j1]
      exact mem_insert_of_mem (mem_erase.2 ⟨hch1_ne_ch0, mem_erase.2 ⟨hch1_ne_c4, hch1_mem_j0⟩⟩)
    have hdisj_U1_ch1 : Disjoint U₁ (E.chainClass 1) :=
      disjoint_of_mem_colorPartition hU1_mem hch1_mem_j1 (fun e ↦
        Finset.disjoint_left.1
          (disjoint_of_mem_colorPartition hsp_B₀.mem_right hch1_mem_j0 hch1_ne_ch0.symm)
          hx₀ (e ▸ mem_union_right _ hx₀))
    have hB0_cl : ∀ x ∈ E.chainClass 0, degInto T.toGraph (U₁ ∪ E.chainClass 1) x = 4 :=
      fun x hx ↦ by
      rw [degInto_union hdisj_U1_ch1, (classDeg_eq_some_iff.1 gB0_U1).2 x hx,
        (classDeg_eq_some_iff.1 gB0_ch1).2 x hx]
    have hB0_zero : ∀ C ∈ colorPartition T.toGraph (j₀ - 1), C ≠ U₁ → C ≠ E.chainClass 1 →
        classDeg T.toGraph (E.chainClass 0) C = some 0 := fun C hC hnU hn1 ↦
      classDeg_eq_some_iff.2 ⟨⟨x₀, hx₀⟩, fun x hx ↦
        (adj_mem_and_degInto_zero_of_degInto_eq_degree
          ((hB0_cl x hx).trans (hdeg_B0 x hx).symm)).2 C
          (disjoint_union_left.2
            ⟨disjoint_of_mem_colorPartition hU1_mem hC hnU.symm,
             disjoint_of_mem_colorPartition hch1_mem_j1 hC hn1.symm⟩)⟩
    exact ⟨hj0_ge2, hdeg_U1, hstep1, gB0_U1, gB0_ch1, gc4_ch1, hB0_cl, hB0_zero⟩

include hmax in
/-- In **Lemma 5.8, Layout 3** (`b = a + 1`), if `U₁` is closed inside `U₁ ∪ E.chainClass 1 ∪ Extra`
(where `Extra = ∅` or `Extra = {s}` with `s` having all `4` neighbors in `c4 0`) and
`E.chainClass 1` is also uniform degree `4`, we reach `False` via `4`-regular closure or
`not_three_unbalanced` on `M_1`. -/
private lemma layout3_consec_not_ch1_deg4 (hd : E.d = T.ell) (hb1 : T.b = T.a + 1)
    (hsp_B₀ : IsSplitPair T.toGraph (E.q - T.ell) (T.c4 0) (E.chainClass 0))
    (hK_pos : 0 < E.lp + E.t) (ha3 : 3 ≤ T.a)
    (hsp_sq2_f : T.ell = 1 → E.t = 1 → ∀ sq, E.singQ = some sq → T.sp sq 2 = false)
    (hdeg_U1 : ∀ x ∈ T.c4 0 ∪ E.chainClass 0, T.toGraph.degree x = 4)
    {Extra : Finset (LRVertex T)}
    (hExtra_spec : Extra = ∅ ∨
      ∃ s : Fin T.nS, Extra = T.singSet s ∧ E.singQ ≠ some s ∧
        T.toGraph.degree (.inr s) = 4 ∧
        degInto T.toGraph (T.c4 0) (.inr s) = 4 ∧
        (∀ s' : Fin T.nS, T.singEdge s s' = false))
    (hsp_j1 : IsSplitPair T.toGraph (E.q - T.ell - 1)
      (E.chainClass 1) (if Extra = ∅ then T.c4 0 ∪ E.chainClass 0 else Extra))
    (hU1_cl : ∀ x ∈ T.c4 0 ∪ E.chainClass 0,
      degInto T.toGraph (((T.c4 0 ∪ E.chainClass 0) ∪ Extra) ∪ E.chainClass 1) x = 4)
    (hch1_deg4 : ∀ y ∈ E.chainClass 1, T.toGraph.degree y = 4) :
    False := by
  obtain ⟨ha2, hab, hb, hell_pos, hlp_eq, hc_eq, ha_eq, hj0_eq, hj0_ge1, hj0_lt, hchain0, hbl,
    hπ_j0⟩ := E.layout3_consec_preamble hd
  let j₀ := E.q - T.ell
  let U₁ := T.c4 0 ∪ E.chainClass 0
  have hExtra_cl : ∀ v ∈ Extra, T.toGraph.degree v = 4 ∧
      degInto T.toGraph ((U₁ ∪ Extra) ∪ E.chainClass 1) v = 4 := fun v hv ↦ by
    rcases hExtra_spec with rfl | ⟨s, rfl, _, hd4, hc4_4, _⟩
    · exact absurd hv (notMem_empty _)
    · rw [mem_singleton.1 hv]
      have hge := degInto_mono (G := T.toGraph)
        (subset_union_left.trans (subset_union_left.trans subset_union_left) :
          T.c4 0 ⊆ (U₁ ∪ T.singSet s) ∪ E.chainClass 1) (.inr s)
      have hle := (degInto_le_degree ((U₁ ∪ T.singSet s) ∪ E.chainClass 1) (.inr s)).trans hd4.le
      exact ⟨hd4, by omega⟩
  by_cases h1_lt : 1 < E.lp
  · obtain ⟨_, hdeg_mid, _⟩ := E.obs_degree_middle6 hmax (h := E.lp - 1) (by omega) (by omega)
    obtain ⟨y₀, hy₀⟩ := E.chainClass_nonempty (m := 1) hK_pos
    have hm6 : y₀ ∈ T.c6 E.d E.c (E.lp - 1) := by
      simpa [StandardEndData.chainClass_eq_ite, show 1 ≤ E.lp by omega] using hy₀
    have := (hch1_deg4 y₀ hy₀).symm.trans (hdeg_mid y₀ hm6)
    cases b : T.intr (E.c + (E.lp - 1)) <;> simp [b] at this
  · by_cases hlp1 : E.lp = 1
    · obtain ⟨y₀, hy₀⟩ := E.chainClass_nonempty (m := 1) hK_pos
      have hm6 : y₀ ∈ T.c6 E.d E.c 0 := by
        simpa [StandardEndData.chainClass_eq_ite, hlp1] using hy₀
      rcases E.ht with ht0 | ht1
      · have hd2 := (E.obs_degree_bottom6_t0 hmax (by omega) ht0).2.1 y₀ hm6
        have := hch1_deg4 y₀ hy₀; omega
      · obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
        have hbot := E.obs_degree_bottom6_t1 hmax (by omega) hsq
        have he4 := (hch1_deg4 y₀ hy₀).symm.trans (hbot.2.2.1 y₀ hm6)
        have hsp_t : T.sp sq E.c = true := by
          cases b1 : T.intr E.c <;> cases b2 : T.sp sq E.c <;> simp [b1, b2] at he4 ⊢
        obtain ⟨hdeg_M1, _, _, _, _, _⟩ := hbot.2.2.2.2.2.2.2.2.2.2.2 hsp_t
        let M1 := T.pSet (E.c - 1) ∪ T.singSet sq
        let S_reg := ((U₁ ∪ Extra) ∪ E.chainClass 1) ∪ M1
        refine not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
          ⟨y₀, mem_union_left _ (mem_union_right _ hy₀)⟩ (S := S_reg) (d := 4) fun v hv ↦ ?_
        have hdv4 : T.toGraph.degree v = 4 := by
          simp only [S_reg, mem_union] at hv
          rcases hv with ((hvU | hvE) | hv1) | hvM
          · exact hdeg_U1 v hvU
          · exact (hExtra_cl v hvE).1
          · exact hch1_deg4 v hv1
          · exact hdeg_M1 v hvM
        refine ⟨?_, hdv4⟩
        simp only [S_reg, mem_union] at hv
        rcases hv with ((hvU | hvE) | hv1) | hvM
        · exact le_antisymm ((degInto_le_degree S_reg v).trans hdv4.le)
            ((hU1_cl v hvU).ge.trans (degInto_mono (G := T.toGraph) subset_union_left v))
        · exact le_antisymm ((degInto_le_degree S_reg v).trans hdv4.le)
            ((hExtra_cl v hvE).2.ge.trans (degInto_mono (G := T.toGraph) subset_union_left v))
        · rw [← hdv4]
          refine degInto_eq_degree_of_adj_mem fun w hadj ↦ ?_
          have hmem := E.adj_mem_chainClass_neighbors hmax le_rfl (by omega) hv1 hadj
          simp only [mem_union] at hmem
          rcases hmem with (hp | hc) | hn
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hp)))
          · exact mem_union_left _ (mem_union_right _ hc)
          · simp only [show 1 < E.lp + E.t by omega, ↓reduceIte] at hn
            have : E.chainClass 2 = M1 := by simp [StandardEndData.chainClass_eq_ite, hlp1, hsq, M1]
            exact mem_union_right _ (this ▸ hn)
        · have r_M1 := (E.ht1_spec sq hsq).2.2.2.2.2.2.2.2.2.1
          rw [hsp_t] at r_M1
          have e1 : E.chainClass 1 = T.c6 E.d E.c 0 := by
            simp [StandardEndData.chainClass_eq_ite, hlp1]
          have hd4 : degInto T.toGraph (E.chainClass 1) v = 4 :=
            e1 ▸ (classDeg_eq_some_iff.1 r_M1).2 v hvM
          have hge := degInto_mono (G := T.toGraph)
            (subset_union_right.trans subset_union_left : E.chainClass 1 ⊆ S_reg) v
          have hle := (degInto_le_degree S_reg v).trans hdv4.le; omega
    · -- `E.lp = 0, E.t = 1` (`T.ell = 1, E.d = 1, E.c = 2, T.a = 3, T.b = 4, T.nP = 6`)
      have hlp0 : E.lp = 0 := by omega
      have ht1 : E.t = 1 := by have := E.ht; omega
      obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
      have hspec := E.ht1_spec sq hsq
      have hsp_sq2 : T.sp sq 2 = false := hsp_sq2_f (by omega) ht1 sq hsq
      have hsp_sq0 : T.sp sq 0 = false := by
        simpa [show E.d - 1 = 0 by omega, show E.c = 2 by omega, hsp_sq2] using
          hspec.2.2.2.2.2.2.1
      have hsp_sq5 : T.sp sq 5 = true := by
        have := hspec.2.2.2.2.2.1
        rw [show T.nP - 1 = 5 by omega, show E.c = 2 by omega, hsp_sq2] at this; exact this
      have hk15 : T.k22 1 5 = false := by
        have := hspec.2.2.2.2.1
        simpa [show E.c - 1 = 1 by omega, show T.nP - 1 = 5 by omega, show E.c = 2 by omega,
          hsp_sq2] using this
      let M1 := T.pSet 1 ∪ T.singSet sq
      have hch1_eq : E.chainClass 1 = M1 := by
        simp [StandardEndData.chainClass_eq_ite, hlp0, show E.c - 1 = 1 by omega, hsq, M1]
      have hM1_deg4 : ∀ y ∈ M1, T.toGraph.degree y = 4 := fun y hy ↦ hch1_deg4 y (hch1_eq ▸ hy)
      have hc60_eq : T.c6 E.d E.c 0 = E.chainClass 0 := by
        simp [StandardEndData.chainClass_eq_ite, hlp0]
      have hsp_sq34 : T.sp sq 3 = false ∧ T.sp sq 4 = false := by
        have gc4_M1 : classDeg T.toGraph (T.c4 0) M1 = some 0 := by
          simpa [show E.c - 1 = 1 by omega, M1] using E.classDeg_c4_zero_mt_zero hmax hd hsq
        have f : ∀ u, u = 3 ∨ u = 4 → T.sp sq u = false := fun u hu ↦ by
          obtain ⟨xu, hxu⟩ := T.pSet_nonempty (m := u) (by omega)
          have hxu_c4 : xu ∈ T.c4 0 := by
            rcases hu with rfl | rfl
            · exact mem_union_left _ (show T.a = 3 by omega ▸ hxu)
            · exact mem_union_right _ (show T.b = 4 by omega ▸ hxu)
          have z := (classDeg_eq_some_iff.1 gc4_M1).2 xu hxu_c4
          rw [degInto_union (T.pSet_disjoint_singSet _ _),
            (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (by omega) sq).1).2 xu hxu]
            at z
          cases b : T.sp sq u <;> simp [b] at z ⊢
        exact ⟨f 3 (Or.inl rfl), f 4 (Or.inr rfl)⟩
      by_cases hsp_sq1 : T.sp sq 1 = true
      · -- `sp sq 1 = true`: `((U₁ ∪ Extra) ∪ M1)` is `4`-regular closed!
        obtain ⟨_, _, hse_sq0⟩ := hT.sing_full_of_two_pairs hmax (by decide) hsp_sq1 hsp_sq5
        have hsp_p1_o : ∀ s' : Fin T.nS, s' ≠ sq → T.sp s' 1 = false := by
          intro s' hne_sq
          have hs'_q1 : T.singSet s' ∈ colorPartition T.toGraph (E.q - 1) := by
            rw [E.partition_q_pred]
            exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
              mem_image.2 ⟨s', mem_filter.2 ⟨mem_univ s',
                fun e ↦ hne_sq (Option.some.inj (hsq.symm.trans e)).symm⟩, rfl⟩
          have hbal := isBalancedWrt_of_mem_succ
            (show M1 ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
              rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega, hspec.2.2.2.1]
              exact mem_union_right _ (by simp [show E.c - 1 = 1 by omega, M1])) hs'_q1
          have he := eq_of_isBalancedWrt_of_subsets hbal subset_union_left subset_union_right
            (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s').1
            (T.classDeg_singSet_singSet ha2 hab sq s')
          rw [hse_sq0 s'] at he; cases b : T.sp s' 1 <;> simp [b] at he ⊢
        have hspc1_1 : T.spCount 1 = 1 := by
          have f1 : univ.filter (fun s : Fin T.nS ↦ T.sp s 1) = {sq} :=
            eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp_sq1⟩, fun s hs ↦ by
              by_contra hne; have := hsp_p1_o s hne; rw [(mem_filter.1 hs).2] at this; cases this⟩
          simp only [LRTemplate.spCount_eq_card]; rw [f1, card_singleton]
        have hkc1_0 : T.k22Count 1 = 0 := (T.k22Count_eq_zero_iff 1).2 fun j ↦ by
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ 6 ≤ j) with
            rfl | rfl | rfl | rfl | rfl | rfl | hj6
          · exact (hT.k22_zero_at_zero hmax 1).2
          · exact T.k22_clean 1 1 (Or.inl ⟨by omega, by omega⟩)
          · exact T.k22_clean 1 2 (Or.inl ⟨by omega, by omega⟩)
          · exact (show T.a = 3 by omega) ▸ (hT.k22_zero_at_a hmax 1).2
          · exact (show T.b = 4 by omega) ▸ (hT.k22_zero_at_b_of_ell_pos hmax hell_pos 1).2
          · exact hk15
          · simp [LRTemplate.k22_eq_dite, show ¬ (j < T.nP) by omega]
        obtain ⟨x₁, hx₁⟩ := T.pSet_nonempty (m := 1) (by omega)
        have hd1 := (hM1_deg4 x₁ (mem_union_left _ hx₁)).symm.trans
          (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₁)
        simp only [LRTemplate.pairDegVal_eq_sum] at hd1
        simp only [show 1 + 1 < T.nP by omega, ↓reduceIte,
          show 1 ≠ T.a by omega, show 1 ≠ T.b by omega, or_self,
          hkc1_0, hspc1_1] at hd1
        have hi1 : T.intr 1 = true := by cases b : T.intr 1 <;> simp [b] at hd1 ⊢
        let S_reg := (U₁ ∪ Extra) ∪ M1
        refine not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
          ⟨x₁, mem_union_right _ (mem_union_left _ hx₁)⟩ (S := S_reg) (d := 4) fun v hv ↦ ?_
        have hdv4 : T.toGraph.degree v = 4 := by
          simp only [S_reg, mem_union] at hv
          rcases hv with (hvU | hvE) | hvM
          · exact hdeg_U1 v hvU
          · exact (hExtra_cl v hvE).1
          · exact hM1_deg4 v hvM
        refine ⟨?_, hdv4⟩
        simp only [S_reg, mem_union] at hv
        rcases hv with (hvU | hvE) | hvM
        · dsimp [S_reg]; rw [← hch1_eq]; exact hU1_cl v hvU
        · dsimp [S_reg]; rw [← hch1_eq]; exact (hExtra_cl v hvE).2
        · have hd_B0 : degInto T.toGraph (E.chainClass 0) v = 2 := by
            have r := hspec.2.2.2.2.2.2.2.2.2.1
            rw [hc60_eq, show E.c - 1 = 1 by omega, show E.c = 2 by omega, hsp_sq2] at r
            exact (classDeg_eq_some_iff.1 r).2 v hvM
          have hd_M1 : degInto T.toGraph M1 v = 2 := by
            rcases mem_union.1 hvM with hvp | hvs
            · have g := classDeg_union_right (T.pSet_disjoint_singSet 1 sq)
                (T.classDeg_pSet_self ha2 hab (i := 1) (by omega))
                (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) sq).1
              simpa [hi1, hsp_sq1, M1] using (classDeg_eq_some_iff.1 g).2 v hvp
            · rw [mem_singleton.1 hvs]
              have g := classDeg_union_right (T.pSet_disjoint_singSet 1 sq).symm
                (by simpa [T.singEdge_irrefl] using T.classDeg_singSet_singSet ha2 hab sq sq)
                (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) sq).2
              simpa [hsp_sq1, union_comm, M1] using
                (classDeg_eq_some_iff.1 g).2 (.inr sq) (mem_singleton_self _)
          have hdisj_B0_M1 : Disjoint (E.chainClass 0) M1 := by
            rw [hchain0]
            refine disjoint_union_left.2 ⟨disjoint_union_right.2
              ⟨T.pSet_disjoint (by omega), T.pSet_disjoint_singSet _ _⟩,
              disjoint_union_left.2 ⟨disjoint_union_right.2
                ⟨T.pSet_disjoint (by omega), T.pSet_disjoint_singSet _ _⟩,
                disjoint_union_right.2
                  ⟨T.pSet_disjoint (by omega), T.pSet_disjoint_singSet _ _⟩⟩⟩
          have hsub_BM : E.chainClass 0 ∪ M1 ⊆ S_reg :=
            union_subset (subset_union_right.trans (subset_union_left.trans subset_union_left))
              subset_union_right
          have hge := degInto_mono (G := T.toGraph) hsub_BM v
          rw [degInto_union hdisj_B0_M1, hd_B0, hd_M1] at hge
          have hle := (degInto_le_degree S_reg v).trans hdv4.le; omega
      · -- `sp sq 1 = false`: `singPairCount sq = 1`, `singSingCount sq = 2` → 3 unbalanced!
        have hsp_sq1f : T.sp sq 1 = false := Bool.eq_false_iff.2 hsp_sq1
        have hspc_sq1 : T.singPairCount sq = 1 := by
          have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {5} := by
            ext i; simp only [mem_filter, mem_range, mem_singleton]
            refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_sq5⟩⟩
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
              rfl | rfl | rfl | rfl | rfl | rfl
            · rw [hsp_sq0] at hs; cases hs
            · rw [hsp_sq1f] at hs; cases hs
            · rw [hsp_sq2] at hs; cases hs
            · rw [hsp_sq34.1] at hs; cases hs
            · rw [hsp_sq34.2] at hs; cases hs
            · rfl
          simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
        have hd_sq4 : T.toGraph.degree (.inr sq) = 4 :=
          hM1_deg4 (.inr sq) (mem_union_right _ (mem_singleton_self _))
        have hss_sq2 : T.singSingCount sq = 2 := by
          have := T.degree_sing_eq ha2 hab sq; omega
        obtain ⟨s₁, s₂, hs₁, hs₂, hs12⟩ := one_lt_card_iff.1 (by
          simp only [LRTemplate.singSingCount_eq_card] at hss_sq2; omega :
          1 < (univ.filter (fun s' : Fin T.nS ↦ T.singEdge sq s')).card)
        have hse1 : T.singEdge sq s₁ = true := (mem_filter.1 hs₁).2
        have hse2 : T.singEdge sq s₂ = true := (mem_filter.1 hs₂).2
        have hs_ne_sq : ∀ s', T.singEdge sq s' = true → s' ≠ sq := fun s' hse e ↦ by
          rw [e, T.singEdge_irrefl] at hse; cases hse
        have hs_not_Extra : ∀ s', T.singEdge sq s' = true → (.inr s' : LRVertex T) ∉ Extra := by
          intro s' hse hm
          rcases hExtra_spec with rfl | ⟨s, rfl, _, _, _, hse_s⟩
          · exact notMem_empty _ hm
          · have hes : s' = s := Sum.inr.inj (mem_singleton.1 hm)
            rw [hes, T.singEdge_symm, hse_s] at hse; cases hse
        have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by omega
        have hj1_add : (j₀ - 1) + 1 = j₀ := by omega
        obtain ⟨_, _, _, _, hπ_j1⟩ :=
          splitClass_eq_union_of_isSplitPair hT.isLR hj1_lt (by simpa [hj1_add] using hsp_B₀)
        rw [hj1_add] at hπ_j1
        have hj2_lt : (j₀ - 2) + 1 < Fintype.card (LRVertex T) := by omega
        have hj2_add : (j₀ - 2) + 1 = j₀ - 1 := by
          have := hsp_j1.1; dsimp [j₀] at *; omega
        obtain ⟨_, hP2_m, hdisj_j1, hCr_j2, hπ_j2⟩ :=
          splitClass_eq_union_of_isSplitPair hT.isLR hj2_lt (hj2_add.symm ▸ hsp_j1)
        rw [hj2_add] at hπ_j2
        let P₂ := if Extra = ∅ then U₁ else Extra
        let Cr2 := E.chainClass 1 ∪ P₂
        have hCr2_mem : Cr2 ∈ colorPartition T.toGraph (j₀ - 2) := by
          rw [show j₀ - 2 = j₀ - 1 - 1 by omega, hπ_j2]; exact mem_insert_self _ _
        have hm_sing_j2 : ∀ s', T.singEdge sq s' = true →
            T.singSet s' ∈ colorPartition T.toGraph (j₀ - 2) := fun s' hse ↦ by
          rw [show j₀ - 2 = j₀ - 1 - 1 by omega, hπ_j2]
          refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
          · rcases hExtra_spec with rfl | ⟨s, rfl, _, _, _, _⟩
            · simp only [↓reduceIte] at e
              have hc := congrArg Finset.card e
              rw [T.card_singSet, card_union_of_disjoint
                (disjoint_of_mem_colorPartition hsp_B₀.mem_left hsp_B₀.mem_right hsp_B₀.2.1),
                E.chainClass_card (Nat.zero_le _)] at hc; simp at hc
            · simp only [LRTemplate.singSet_eq_singleton, singleton_ne_empty, ↓reduceIte] at e
              exact hs_not_Extra s' hse (by
                rw [LRTemplate.singSet_eq_singleton, ← e]; exact mem_singleton_self _)
          · have hc := congrArg Finset.card e
            rw [T.card_singSet, E.chainClass_card hK_pos] at hc; split_ifs at hc <;> omega
          · rw [hπ_j1]
            refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
            · have hc := congrArg Finset.card e
              rw [T.card_singSet, E.chainClass_card (Nat.zero_le _)] at hc; simp at hc
            · have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
              simp only [LRTemplate.c4_eq_union] at hc
              rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
                T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega
            · rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
                mem_union_left _ <| mem_image.2 ⟨s', mem_filter.2 ⟨mem_univ s',
                  fun e ↦ hs_ne_sq s' hse (Option.some.inj (hsq.symm.trans e)).symm⟩, rfl⟩
        have hj2_ge1 : 1 ≤ j₀ - 2 := by
          have hS3 : ({Cr2, T.singSet s₁, T.singSet s₂} : Finset _) ⊆
              colorPartition T.toGraph (j₀ - 2) := by
            intro X hX; simp only [mem_insert, mem_singleton] at hX
            rcases hX with rfl | rfl | rfl; exacts [hCr2_mem, hm_sing_j2 s₁ hse1,
              hm_sing_j2 s₂ hse2]
          have hne_Cr : ∀ s', T.singEdge sq s' = true → Cr2 ≠ T.singSet s' := fun s' _ e ↦ by
            have hc := congrArg Finset.card e
            rw [card_union_of_disjoint hdisj_j1, E.chainClass_card hK_pos, T.card_singSet] at hc
            split_ifs at hc <;> omega
          have hle := card_le_card hS3
          rw [card_insert_of_notMem (by simp [hne_Cr s₁ hse1, hne_Cr s₂ hse2]),
            card_pair (fun e ↦ hs12 (T.singSet_inj e)),
            card_colorPartition_eq hT.isLR (by omega)] at hle
          omega
        -- Pick `p ∈ P₂` (closed inside `(U₁ ∪ Extra) ∪ M1`, hence `0` to `{s₁}, {s₂}`) and `sq ∈
        -- M1`:
        obtain ⟨p, hp⟩ : P₂.Nonempty := nonempty_of_mem_colorPartition hP2_m
        have hp_zero_s : ∀ s', T.singEdge sq s' = true →
            degInto T.toGraph (T.singSet s') p = 0 := fun s' hse ↦ by
          have hcl_p : degInto T.toGraph ((U₁ ∪ Extra) ∪ E.chainClass 1) p =
            T.toGraph.degree p := by
            rcases hExtra_spec with rfl | ⟨s, rfl, _, _, _, _⟩
            · simp only [P₂, ↓reduceIte] at hp; exact (hU1_cl p hp).trans (hdeg_U1 p hp).symm
            · simp only [P₂, LRTemplate.singSet_eq_singleton, singleton_ne_empty, ↓reduceIte] at hp
              exact (hExtra_cl p hp).2.trans (hExtra_cl p hp).1.symm
          refine (adj_mem_and_degInto_zero_of_degInto_eq_degree hcl_p).2 (T.singSet s') ?_
          refine disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨?_, ?_⟩, ?_⟩
          · refine disjoint_union_left.2 ⟨disjoint_union_left.2
              ⟨T.pSet_disjoint_singSet _ _, T.pSet_disjoint_singSet _ _⟩,
              hchain0 ▸ disjoint_union_left.2 ⟨T.pSet_disjoint_singSet _ _,
                disjoint_union_left.2 ⟨T.pSet_disjoint_singSet _ _, T.pSet_disjoint_singSet _ _⟩⟩⟩
          · rcases hExtra_spec with rfl | ⟨s, rfl, _, _, _, _⟩
            · exact Finset.disjoint_empty_left _
            · exact T.singSet_disjoint (fun e ↦ hs_not_Extra s' hse (e ▸ mem_singleton_self _))
          · rw [hch1_eq]
            exact disjoint_union_left.2 ⟨T.pSet_disjoint_singSet _ _,
              T.singSet_disjoint (hs_ne_sq s' hse).symm⟩
        have hsq_s1 : degInto T.toGraph (T.singSet s₁) (.inr sq) = 1 := by
          rw [LRTemplate.singSet_eq_singleton, degInto_singleton]
          simp [T.toGraph_adj_iff ha2 hab, LRTemplate.adjBool_eq_match, hse1]
        have hsq_s2 : degInto T.toGraph (T.singSet s₂) (.inr sq) = 1 := by
          rw [LRTemplate.singSet_eq_singleton, degInto_singleton]
          simp [T.toGraph_adj_iff ha2 hab, LRTemplate.adjBool_eq_match, hse2]
        have hsq_Cr2_le2 : degInto T.toGraph Cr2 (.inr sq) ≤ 2 := by
          have hne_Cr : ∀ s', T.singEdge sq s' = true → Cr2 ≠ T.singSet s' := fun s' _ e ↦ by
            have hc := congrArg Finset.card e
            rw [card_union_of_disjoint hdisj_j1, E.chainClass_card hK_pos, T.card_singSet] at hc
            split_ifs at hc <;> omega
          have hd_s12 : Disjoint Cr2 (T.singSet s₁ ∪ T.singSet s₂) :=
            disjoint_union_right.2
              ⟨disjoint_of_mem_colorPartition hCr2_mem (hm_sing_j2 s₁ hse1) (hne_Cr s₁ hse1),
               disjoint_of_mem_colorPartition hCr2_mem (hm_sing_j2 s₂ hse2) (hne_Cr s₂ hse2)⟩
          have hle := (degInto_le_degree (Cr2 ∪ (T.singSet s₁ ∪ T.singSet s₂)) (.inr sq)).trans
            hd_sq4.le
          rw [degInto_union hd_s12, degInto_union (T.singSet_disjoint hs12),
            hsq_s1, hsq_s2] at hle
          omega
        -- Compare `p` and `sq` on `Cr2` (if `Extra = ∅`, `degInto Cr2 p = 4` vs `≤ 2`; if
        -- `Extra = {s}`, compare `p` and `sq` on `U₁ ∈ colorPartition (j₀ - 2)`: `4` vs `2`!)
        rcases hExtra_spec with rfl | ⟨s, hE_eq, hsq_ne_s, hd_s4, hc4_s4, _⟩
        · have hp_Cr2_4 : degInto T.toGraph Cr2 p = 4 := by
            have hCr2_eq : Cr2 = (U₁ ∪ ∅) ∪ E.chainClass 1 := by
              simp [Cr2, P₂, union_comm]
            rw [hCr2_eq]; exact hU1_cl p (by simp only [P₂, ↓reduceIte] at hp; exact hp)
          have hne_Cr : ∀ s', T.singEdge sq s' = true → Cr2 ≠ T.singSet s' := fun s' _ e ↦ by
            have hc := congrArg Finset.card e
            rw [card_union_of_disjoint hdisj_j1, E.chainClass_card hK_pos, T.card_singSet] at hc
            split_ifs at hc <;> omega
          exact not_three_unbalanced hT.isLR hj2_ge1 hj2_lt hCr2_mem
            (hm_sing_j2 s₁ hse1) (hm_sing_j2 s₂ hse2)
            (hne_Cr s₁ hse1) (hne_Cr s₂ hse2) (fun e ↦ hs12 (T.singSet_inj e))
            (hCr_j2 ▸ isUnbalancedWrt_iff.2 ⟨p, mem_union_right _ hp,
              .inr sq, mem_union_left _ (hch1_eq ▸ mem_union_right _ (mem_singleton_self _)),
              by omega⟩)
            (hCr_j2 ▸ isUnbalancedWrt_iff.2 ⟨p, mem_union_right _ hp,
              .inr sq, mem_union_left _ (hch1_eq ▸ mem_union_right _ (mem_singleton_self _)),
              by rw [hp_zero_s s₁ hse1, hsq_s1]; decide⟩)
            (hCr_j2 ▸ isUnbalancedWrt_iff.2 ⟨p, mem_union_right _ hp,
              .inr sq, mem_union_left _ (hch1_eq ▸ mem_union_right _ (mem_singleton_self _)),
              by rw [hp_zero_s s₂ hse2, hsq_s2]; decide⟩)
        · subst hE_eq
          have hU1_mem_j2 : U₁ ∈ colorPartition T.toGraph (j₀ - 2) := by
            rw [show j₀ - 2 = j₀ - 1 - 1 by omega, hπ_j2]
            refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
            · simp only [LRTemplate.singSet_eq_singleton, singleton_ne_empty, ↓reduceIte] at e
              have hc := congrArg Finset.card e
              rw [card_union_of_disjoint
                (disjoint_of_mem_colorPartition hsp_B₀.mem_left hsp_B₀.mem_right hsp_B₀.2.1),
                E.chainClass_card (Nat.zero_le _), card_singleton] at hc; simp at hc
            · have hc := congrArg Finset.card e
              rw [card_union_of_disjoint
                (disjoint_of_mem_colorPartition hsp_B₀.mem_left hsp_B₀.mem_right hsp_B₀.2.1),
                E.chainClass_card (Nat.zero_le _), E.chainClass_card hK_pos] at hc
              split_ifs at hc <;> omega
            · rw [hπ_j1]; exact mem_insert_self _ _
          have hp_eq_s : p = .inr s := by
            simp only [P₂, LRTemplate.singSet_eq_singleton, singleton_ne_empty, ↓reduceIte] at hp
            exact mem_singleton.1 hp
          have hp_U1_4 : degInto T.toGraph U₁ p = 4 := by
            rw [hp_eq_s]
            exact le_antisymm ((degInto_le_degree U₁ _).trans hd_s4.le)
              (hc4_s4.ge.trans (degInto_mono (G := T.toGraph)
                (subset_union_left : T.c4 0 ⊆ U₁) (.inr s)))
          have hsq_U1_le2 : degInto T.toGraph U₁ (.inr sq) ≤ 2 := by
            have hne_U : ∀ s', T.singEdge sq s' = true → U₁ ≠ T.singSet s' := fun s' _ e ↦ by
              have hc := congrArg Finset.card e
              rw [card_union_of_disjoint
                (disjoint_of_mem_colorPartition hsp_B₀.mem_left hsp_B₀.mem_right hsp_B₀.2.1),
                E.chainClass_card (Nat.zero_le _), T.card_singSet] at hc; simp at hc
            have hd_s12 : Disjoint U₁ (T.singSet s₁ ∪ T.singSet s₂) :=
              disjoint_union_right.2
                ⟨disjoint_of_mem_colorPartition hU1_mem_j2 (hm_sing_j2 s₁ hse1) (hne_U s₁ hse1),
                 disjoint_of_mem_colorPartition hU1_mem_j2 (hm_sing_j2 s₂ hse2) (hne_U s₂ hse2)⟩
            have hle := (degInto_le_degree (U₁ ∪ (T.singSet s₁ ∪ T.singSet s₂)) (.inr sq)).trans
              hd_sq4.le
            rw [degInto_union hd_s12, degInto_union (T.singSet_disjoint hs12),
              hsq_s1, hsq_s2] at hle
            omega
          have hne_U : ∀ s', T.singEdge sq s' = true → U₁ ≠ T.singSet s' := fun s' _ e ↦ by
            have hc := congrArg Finset.card e
            rw [card_union_of_disjoint
              (disjoint_of_mem_colorPartition hsp_B₀.mem_left hsp_B₀.mem_right hsp_B₀.2.1),
              E.chainClass_card (Nat.zero_le _), T.card_singSet] at hc; simp at hc
          exact not_three_unbalanced hT.isLR hj2_ge1 hj2_lt hU1_mem_j2
            (hm_sing_j2 s₁ hse1) (hm_sing_j2 s₂ hse2)
            (hne_U s₁ hse1) (hne_U s₂ hse2) (fun e ↦ hs12 (T.singSet_inj e))
            (hCr_j2 ▸ isUnbalancedWrt_iff.2 ⟨p, mem_union_right _ hp,
              .inr sq, mem_union_left _ (hch1_eq ▸ mem_union_right _ (mem_singleton_self _)),
              by omega⟩)
            (hCr_j2 ▸ isUnbalancedWrt_iff.2 ⟨p, mem_union_right _ hp,
              .inr sq, mem_union_left _ (hch1_eq ▸ mem_union_right _ (mem_singleton_self _)),
              by rw [hp_zero_s s₁ hse1, hsq_s1]; decide⟩)
            (hCr_j2 ▸ isUnbalancedWrt_iff.2 ⟨p, mem_union_right _ hp,
              .inr sq, mem_union_left _ (hch1_eq ▸ mem_union_right _ (mem_singleton_self _)),
              by rw [hp_zero_s s₂ hse2, hsq_s2]; decide⟩)

include hmax in
/-- **Lemma 5.8, Layout 3 (`b = a + 1`)** (`main.tex:1243-1249`): when `E.d = T.ell`,
`T.b = T.a + 1`, and Layout 3 holds, `T.toGraph` is isomorphic to `sporadicDeg24 3` (`ℓ = 1, t = 1`)
or `sporadicDeg24 4` (`ℓ = 2, t = 0`). -/
theorem StandardEndData.lem_d_eq_l_layout3_consec (hd : E.d = T.ell) (hb1 : T.b = T.a + 1)
    (hsp_B₀ : IsSplitPair T.toGraph (E.q - T.ell) (T.c4 0) (E.chainClass 0))
    (hK_pos : 0 < E.lp + E.t) (ha3 : 3 ≤ T.a)
    (hk_ab : T.k22 (T.a - 1) (T.b + 1) = true)
    (hi0 : T.intr 0 = true) (hia1 : T.intr (T.a - 1) = false)
    (hib1 : T.intr (T.b + 1) = false)
    (_hspc0 : T.spCount 0 = 0) (_hspca1 : T.spCount (T.a - 1) = 0)
    (_hsp_b1_singAtQ : ∀ s : Fin T.nS, E.singQ ≠ some s → T.sp s (T.b + 1) = false)
    (hsp_sq2_f : T.ell = 1 → E.t = 1 → ∀ sq, E.singQ = some sq → T.sp sq 2 = false)
    (hdeg_B0 : ∀ x ∈ E.chainClass 0, T.toGraph.degree x = 4) :
    IsClassifiedMax4 T.toGraph := by
  obtain ⟨ha2, hab, hb, hell_pos, hlp_eq, hc_eq, ha_eq, hj0_eq, hj0_ge1, hj0_lt, hchain0, hbl,
    hπ_j0⟩ := E.layout3_consec_preamble hd
  let j₀ := E.q - T.ell
  let U₁ := T.c4 0 ∪ E.chainClass 0
  obtain ⟨hj0_ge2, hdeg_U1, _, gB0_U1, gB0_ch1, gc4_ch1, hB0_cl, hB0_zero⟩ :=
    E.layout3_base_degs hmax hd hsp_B₀ hK_pos ha3 hk_ab hi0 hia1 hib1 hsp_sq2_f hdeg_B0
  have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by omega
  have hj1_add : (j₀ - 1) + 1 = j₀ := by omega
  obtain ⟨_, _, hdisj_c4B, hCr_j1, hπ_j1⟩ :=
    splitClass_eq_union_of_isSplitPair hT.isLR hj1_lt (by simpa [hj1_add] using hsp_B₀)
  rw [hj1_add] at hπ_j1
  have hU1_mem : U₁ ∈ colorPartition T.toGraph (j₀ - 1) := by rw [hπ_j1]; exact mem_insert_self _ _
  have hch1_mem_j0 : E.chainClass 1 ∈ colorPartition T.toGraph j₀ := by
    rw [hπ_j0]
    by_cases h1lp : 1 ≤ E.lp
    · exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨1, mem_Iic.2 h1lp, rfl⟩
    · obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
      exact mem_union_right _ (by
        simp [StandardEndData.chainClass_eq_ite, StandardEndData.mt_eq_cases, h1lp, hsq])
  have hch1_ne_c4 : E.chainClass 1 ≠ T.c4 0 := fun e ↦ by
    have hc := congrArg Finset.card e
    rw [E.chainClass_card hK_pos] at hc; simp only [LRTemplate.c4_eq_union] at hc
    rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
      T.card_pSet (by omega), T.card_pSet (by omega)] at hc
    split_ifs at hc <;> omega
  have hch1_ne_ch0 : E.chainClass 1 ≠ E.chainClass 0 := fun e ↦ by
    have := E.chainClass_inj hK_pos (Nat.zero_le _) e; omega
  have hch1_mem_j1 : E.chainClass 1 ∈ colorPartition T.toGraph (j₀ - 1) := by
    rw [hπ_j1]
    exact mem_insert_of_mem (mem_erase.2 ⟨hch1_ne_ch0, mem_erase.2 ⟨hch1_ne_c4, hch1_mem_j0⟩⟩)
  have hCr_j1' : splitClass hT.isLR (j₀ - 1) hj1_lt = U₁ := by convert hCr_j1 using 2; omega
  have hsub_j1 : T.c4 0 ⊆ splitClass hT.isLR (j₀ - 1) hj1_lt ∧
      E.chainClass 0 ⊆ splitClass hT.isLR (j₀ - 1) hj1_lt := by
    rw [hCr_j1']; exact ⟨subset_union_left, subset_union_right⟩
  have hu_ch1 := isUnbalancedWrt_of_subsets hsub_j1.1 hsub_j1.2 gc4_ch1 gB0_ch1 (by decide)
  obtain ⟨B₁, hB₁_mem, hB₁_ne, hu_B1, hsp_j1, _, _⟩ :=
    exists_splitPair_partner hT.isLR (by omega : 0 < j₀ - 1) hj1_lt hch1_mem_j1 hu_ch1
  obtain ⟨_, d_c4, fd_c4⟩ := isBalancedWrt_iff.1
    (isBalancedWrt_of_mem_succ (by simpa [hj1_add] using hsp_B₀.mem_left) hB₁_mem)
  obtain ⟨_, d_B0, fd_B0⟩ := isBalancedWrt_iff.1
    (isBalancedWrt_of_mem_succ (by simpa [hj1_add] using hsp_B₀.mem_right) hB₁_mem)
  have heod := (equal_opposite_deg_diff hT.isLR (by omega : 0 < j₀ - 1) hj1_lt
    hsp_j1 (by simpa [hj1_add] using hsp_B₀) gc4_ch1
    (classDeg_eq_some_iff.2 ⟨nonempty_of_mem_colorPartition hsp_B₀.mem_left, fd_c4⟩)
    gB0_ch1 (classDeg_eq_some_iff.2 ⟨E.chainClass_nonempty (Nat.zero_le _), fd_B0⟩)).1
  -- Show `B₁ = U₁` by ruling out singletons, other `chainClass k`, and `M_1`!
  have hB₁_eq_U1 : B₁ = U₁ := by
    have hB1' := hB₁_mem; rw [hπ_j1, mem_insert] at hB1'
    rcases hB1' with rfl | hBe
    · rfl
    · exfalso
      have hB0_B1 : d_B0 = 0 := by
        obtain ⟨x₀, hx₀⟩ := E.chainClass_nonempty (m := 0) (Nat.zero_le _)
        have hneU : B₁ ≠ U₁ := fun e ↦ by
          rw [e] at hBe
          have hB0' := (mem_erase.1 (mem_erase.1 hBe).2).2
          have hcard_U : U₁.card = 10 := by
            rw [card_union_of_disjoint hdisj_c4B, E.chainClass_card (Nat.zero_le _)]
            simp only [Nat.zero_le, ↓reduceIte, LRTemplate.c4_eq_union]
            rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
              T.card_pSet (by omega), T.card_pSet (by omega)]
          rw [hπ_j0] at hB0'
          simp only [show ¬ (T.b = T.a + 2) by omega, ↓reduceIte, union_empty,
            mem_union, mem_singleton, mem_image, mem_Iic] at hB0'
          rcases hB0' with ((hSing | hec) | ⟨k, hk, hek⟩) | hMt
          · obtain ⟨s, _, hes⟩ := mem_image.1 hSing
            have := congrArg Finset.card hes; rw [T.card_singSet, hcard_U] at this; omega
          · exact (mem_erase.1 (mem_erase.1 hBe).2).1 hec
          · have := congrArg Finset.card hek
            rw [E.chainClass_card (by omega), hcard_U] at this; split_ifs at this <;> omega
          · simp only [StandardEndData.mt_eq_cases] at hMt
            cases hsq : E.singQ with
            | none => simp [hsq] at hMt
            | some sq =>
              simp only [hsq, mem_singleton] at hMt
              have := congrArg Finset.card hMt
              rw [hcard_U, card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
                T.card_pSet (by omega), T.card_singSet] at this; omega
        exact (fd_B0 x₀ hx₀).symm.trans
          ((classDeg_eq_some_iff.1 (hB0_zero B₁ hB₁_mem hneU hB₁_ne)).2 x₀ hx₀)
      have hd_c4_1 : d_c4 = 1 := by omega
      have hB0' := (mem_erase.1 (mem_erase.1 hBe).2).2
      rw [hπ_j0] at hB0'
      simp only [show ¬ (T.b = T.a + 2) by omega, ↓reduceIte, union_empty,
        mem_union, mem_singleton, mem_image, mem_Iic] at hB0'
      rcases hB0' with ((hSing | hec) | ⟨k, hk, rfl⟩) | hMt
      · obtain ⟨s, hs_f, rfl⟩ := mem_image.1 hSing
        have hsq_ne : E.singQ ≠ some s := (mem_filter.1 hs_f).2
        have hsp_sa : T.sp s T.a = true := by
          obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := T.a) (by omega)
          have e := (fd_c4 xa (mem_union_left _ hxa)).symm.trans
            ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (by omega) s).1).2 xa hxa)
          cases b : T.sp s T.a <;> simp [b, hd_c4_1] at e ⊢
        have hsp_sb : T.sp s T.b = true := by
          obtain ⟨xb, hxb⟩ := T.pSet_nonempty (m := T.b) (by omega)
          have e := (fd_c4 xb (mem_union_right _ hxb)).symm.trans
            ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (by omega) s).1).2 xb hxb)
          cases b : T.sp s T.b <;> simp [b, hd_c4_1] at e ⊢
        obtain ⟨hd_s4, _, hse_s0⟩ :=
          hT.sing_full_of_two_pairs hmax (by omega : T.a ≠ T.b) hsp_sa hsp_sb
        have hc4_s4 : degInto T.toGraph (T.c4 0) (.inr s) = 4 := by
          have g := classDeg_union_right (T.pSet_disjoint (by omega))
            (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s).2
            (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s).2
          simpa [LRTemplate.c4_eq_union, hsp_sa, hsp_sb] using
            (classDeg_eq_some_iff.1 g).2 (.inr s) (mem_singleton_self _)
        have hU1_cl : ∀ x ∈ U₁,
            degInto T.toGraph ((U₁ ∪ T.singSet s) ∪ E.chainClass 1) x = 4 := fun x hx ↦ by
          have hdx4 := hdeg_U1 x hx
          have hle := (degInto_le_degree ((U₁ ∪ T.singSet s) ∪ E.chainClass 1) x).trans hdx4.le
          rcases mem_union.1 hx with hxc | hxb
          · have hge4 : 4 ≤ degInto T.toGraph ((U₁ ∪ T.singSet s) ∪ E.chainClass 1) x := by
              have hdisj_Us : Disjoint U₁ (T.singSet s) :=
                disjoint_of_mem_colorPartition hU1_mem hB₁_mem (fun e ↦ by
                  have hc := congrArg Finset.card e
                  rw [card_union_of_disjoint hdisj_c4B, E.chainClass_card (Nat.zero_le _),
                    T.card_singSet] at hc; simp at hc)
              have h1 := degInto_mono (G := T.toGraph)
                (subset_union_left : U₁ ∪ T.singSet s ⊆ (U₁ ∪ T.singSet s) ∪ E.chainClass 1) x
              rw [degInto_union hdisj_Us, fd_c4 x hxc, hd_c4_1] at h1
              -- `degInto U₁ x ≥ 3` because `P_0, P_{a-1}, P_b ⊆ U₁` (for `x ∈ P_a`) and
              -- `P_0, P_a, P_{b+1} ⊆ U₁` (for `x ∈ P_b`)!
              have hc4_U1_ge3 : 3 ≤ degInto T.toGraph U₁ x := by
                have h0_1 : degInto T.toGraph (T.pSet 0) x = 1 :=
                  (classDeg_eq_some_iff.1 (T.classDeg_P0_c4_zero ha2 hab hb).2).2 x hxc
                rcases mem_union.1 hxc with hxa | hxb'
                · have hsub3 : T.pSet 0 ∪ (T.pSet (T.a - 1) ∪ T.pSet T.b) ⊆ U₁ :=
                    union_subset (fun _ h ↦ mem_union_right _ (hchain0 ▸ mem_union_left _ h))
                      (union_subset
                        (fun _ h ↦ mem_union_right _
                          (hchain0 ▸ mem_union_right _ (mem_union_left _ h)))
                        (subset_union_right.trans subset_union_left))
                  have h3 := degInto_mono (G := T.toGraph) hsub3 x
                  rw [degInto_union (disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
                      T.pSet_disjoint (by omega)⟩),
                    degInto_union (T.pSet_disjoint (by omega)), h0_1,
                    (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (i := T.a)
                      (j := T.a - 1) (by omega) (by omega) (Or.inr (by omega)))).2 x hxa,
                    (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (i := T.a)
                      (j := T.b) (by omega) (by omega) (Or.inl (by omega)))).2 x hxa] at h3
                  omega
                · have hsub3 : T.pSet 0 ∪ (T.pSet T.a ∪ T.pSet (T.b + 1)) ⊆ U₁ :=
                    union_subset (fun _ h ↦ mem_union_right _ (hchain0 ▸ mem_union_left _ h))
                      (union_subset (subset_union_left.trans subset_union_left)
                        (fun _ h ↦ mem_union_right _
                          (hchain0 ▸ mem_union_right _ (mem_union_right _ h))))
                  have h3 := degInto_mono (G := T.toGraph) hsub3 x
                  rw [degInto_union (disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
                      T.pSet_disjoint (by omega)⟩),
                    degInto_union (T.pSet_disjoint (by omega)), h0_1,
                    (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (i := T.b)
                      (j := T.a) (by omega) (by omega) (Or.inr (by omega)))).2 x hxb',
                    (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (i := T.b)
                      (j := T.b + 1) (by omega) (by omega) (Or.inl (by omega)))).2 x hxb'] at h3
                  omega
              omega
            omega
          · exact le_antisymm hle ((hB0_cl x hxb).ge.trans (degInto_mono (G := T.toGraph)
              (union_subset (subset_union_left.trans subset_union_left) subset_union_right) x))
        -- `E.chainClass 1 ∪ {s} ≠ univ` since `U₁` is disjoint, so `deg(E.chainClass 1) = 4`!
        have hch1_deg4 : ∀ y ∈ E.chainClass 1, T.toGraph.degree y = 4 := by
          rcases isSplitPair_dichotomy hT.isLR (by omega) (by dsimp [j₀]; omega) hsp_j1 with
            ⟨_, huniv1, _⟩ | ⟨_, _, hsame1⟩
          · exfalso
            obtain ⟨x₀, hx₀⟩ := E.chainClass_nonempty (m := 0) (Nat.zero_le _)
            have hm : x₀ ∈ E.chainClass 1 ∪ T.singSet s := huniv1 ▸ mem_univ x₀
            rcases mem_union.1 hm with h1 | h2
            · exact Finset.disjoint_left.1
                (disjoint_of_mem_colorPartition hsp_B₀.mem_right hch1_mem_j0 hch1_ne_ch0.symm)
                hx₀ h1
            · exact Finset.disjoint_left.1
                (disjoint_of_mem_colorPartition hU1_mem hB₁_mem (fun e ↦ by
                  have hc := congrArg Finset.card e
                  rw [card_union_of_disjoint hdisj_c4B, E.chainClass_card (Nat.zero_le _),
                    T.card_singSet] at hc; simp at hc)) (mem_union_right _ hx₀) h2
          · exact fun y hy ↦ (hsame1 y (mem_union_left _ hy) (.inr s)
              (mem_union_right _ (mem_singleton_self _))).trans hd_s4
        exact layout3_consec_not_ch1_deg4 E hmax hd hb1 hsp_B₀ hK_pos ha3 hsp_sq2_f
          hdeg_U1 (Or.inr ⟨s, rfl, hsq_ne, hd_s4, hc4_s4, hse_s0⟩)
          (by simpa [LRTemplate.singSet_eq_singleton,
            singleton_ne_empty] using hsp_j1) hU1_cl hch1_deg4
      · exact (mem_erase.1 (mem_erase.1 hBe).2).1 hec
      · have hk2 : 2 ≤ k := by
          have k0 : k ≠ 0 := fun e ↦ (mem_erase.1 hBe).1 (e ▸ rfl)
          have k1 : k ≠ 1 := fun e ↦ hB₁_ne (e ▸ rfl)
          omega
        have hch_all : ∀ m ≤ E.lp + E.t, E.chainClass m ∈ colorPartition T.toGraph j₀ := by
          intro m hm; rw [hπ_j0]
          by_cases hml : m ≤ E.lp
          · exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
              mem_image.2 ⟨m, mem_Iic.2 hml, rfl⟩
          · obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
            have hme : m = E.lp + 1 := by have := E.ht; omega
            subst hme; exact mem_union_right _ (by
              simp [StandardEndData.chainClass_eq_ite, StandardEndData.mt_eq_cases,
                show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq])
        have hne_ch : ∀ m ≤ E.lp + E.t, T.c4 0 ≠ E.chainClass m := fun m hm e ↦ by
          have hc := congrArg Finset.card e
          rw [E.chainClass_card hm] at hc; simp only [LRTemplate.c4_eq_union] at hc
          rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
            T.card_pSet (by omega), T.card_pSet (by omega)] at hc
          split_ifs at hc <;> omega
        have g0 := (E.chainClass_other_zero hmax hj0_eq.symm.le hch_all (by omega) hk
          hsp_B₀.mem_left (hne_ch (k - 1) (by omega)) (hne_ch k (by omega))
          (fun h ↦ hne_ch (k + 1) h)).2
        obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := T.a) (by omega)
        have e0 := (fd_c4 xa (mem_union_left _ hxa)).symm.trans
          ((classDeg_eq_some_iff.1 g0).2 xa (mem_union_left _ hxa))
        omega
      · simp only [StandardEndData.mt_eq_cases] at hMt
        cases hsq : E.singQ with
        | none => simp [hsq] at hMt
        | some sq =>
          simp only [hsq, mem_singleton] at hMt; subst hMt
          have g0 := E.classDeg_c4_zero_mt_zero hmax hd hsq
          obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := T.a) (by omega)
          have e0 := (fd_c4 xa (mem_union_left _ hxa)).symm.trans
            ((classDeg_eq_some_iff.1 g0).2 xa (mem_union_left _ hxa))
          omega
  subst hB₁_eq_U1
  -- Now `IsSplitPair (j₀ - 1) (E.chainClass 1) U₁`, with `d_B0 = 3`, `d_c4 = 4`!
  have hd_B0_3 : d_B0 = 3 := by
    obtain ⟨x₀, hx₀⟩ := E.chainClass_nonempty (m := 0) (Nat.zero_le _)
    exact (fd_B0 x₀ hx₀).symm.trans ((classDeg_eq_some_iff.1 gB0_U1).2 x₀ hx₀)
  have hd_c4_4 : d_c4 = 4 := by omega
  have hU1_cl : ∀ x ∈ U₁, degInto T.toGraph ((U₁ ∪ ∅) ∪ E.chainClass 1) x = 4 := fun x hx ↦ by
    simp only [union_empty]
    rcases mem_union.1 hx with hxc | hxb
    · have h4 := (fd_c4 x hxc).trans hd_c4_4
      have hge := degInto_mono (G := T.toGraph) (subset_union_left : U₁ ⊆ U₁ ∪ E.chainClass 1) x
      have hle := (degInto_le_degree (U₁ ∪ E.chainClass 1) x).trans (hdeg_U1 x hx).le; omega
    · exact hB0_cl x hxb
  rcases isSplitPair_dichotomy hT.isLR (by omega) (by omega) hsp_j1 with
    ⟨_, huniv1, hdiff1⟩ | ⟨_, _, hsame1⟩
  · -- `E.chainClass 1 ∪ U₁ = univ`: forces `E.lp + E.t = 1` and `E.singAtQ = ∅`!
    have hK_eq1 : E.lp + E.t = 1 := by
      by_contra hne1
      have hK2 : 2 ≤ E.lp + E.t := by omega
      obtain ⟨z, hz⟩ := E.chainClass_nonempty (m := 2) hK2
      have hch2_j0 : E.chainClass 2 ∈ colorPartition T.toGraph j₀ := by
        rw [hπ_j0]
        by_cases h2lp : 2 ≤ E.lp
        · exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
            mem_image.2 ⟨2, mem_Iic.2 h2lp, rfl⟩
        · obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
          have h2eq : (2 : ℕ) = E.lp + 1 := by have := E.ht; omega
          rw [h2eq]; exact mem_union_right _ (by
            simp [StandardEndData.chainClass_eq_ite, StandardEndData.mt_eq_cases,
              show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq])
      have hm : z ∈ E.chainClass 1 ∪ U₁ := huniv1 ▸ mem_univ z
      simp only [U₁, mem_union] at hm
      rcases hm with h1 | h2 | h3
      · exact Finset.disjoint_left.1
          (disjoint_of_mem_colorPartition hch2_j0 hch1_mem_j0 (fun e ↦ by
            have := E.chainClass_inj hK2 hK_pos e; omega)) hz h1
      · exact Finset.disjoint_left.1
          (disjoint_of_mem_colorPartition hch2_j0 hsp_B₀.mem_left (fun e ↦ by
            have hc := congrArg Finset.card e
            rw [E.chainClass_card hK2] at hc; simp only [LRTemplate.c4_eq_union] at hc
            rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
              T.card_pSet (by omega), T.card_pSet (by omega)] at hc
            split_ifs at hc <;> omega)) hz h2
      · exact Finset.disjoint_left.1
          (disjoint_of_mem_colorPartition hch2_j0 hsp_B₀.mem_right (fun e ↦ by
            have := E.chainClass_inj hK2 (Nat.zero_le _) e; omega)) hz h3
    have hno_singAtQ : ∀ s : Fin T.nS, E.singQ = some s := by
      intro s; by_contra hne
      have hs_j0 : T.singSet s ∈ colorPartition T.toGraph j₀ := by
        rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
          mem_union_left _ <| mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hne⟩, rfl⟩
      have hm : (.inr s : LRVertex T) ∈ E.chainClass 1 ∪ U₁ := huniv1 ▸ mem_univ _
      simp only [U₁, mem_union] at hm
      rcases hm with h1 | h2 | h3
      · exact Finset.disjoint_left.1
          (disjoint_of_mem_colorPartition hs_j0 hch1_mem_j0 (fun e ↦ by
            have hc := congrArg Finset.card e
            rw [T.card_singSet, E.chainClass_card hK_pos] at hc; split_ifs at hc <;> omega))
          (mem_singleton_self _) h1
      · exact Finset.disjoint_left.1
          (disjoint_of_mem_colorPartition hs_j0 hsp_B₀.mem_left (fun e ↦ by
            have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
            simp only [LRTemplate.c4_eq_union] at hc
            rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
              T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega))
          (mem_singleton_self _) h2
      · exact Finset.disjoint_left.1
          (disjoint_of_mem_colorPartition hs_j0 hsp_B₀.mem_right (fun e ↦ by
            have hc := congrArg Finset.card e
            rw [T.card_singSet, E.chainClass_card (Nat.zero_le _)] at hc; simp at hc))
          (mem_singleton_self _) h3
    -- `c4 0` is closed inside `U₁`, so `spCount a = spCount b = 0` and `intr a = intr b = true`!
    have hsp_ab_0 : T.spCount T.a = 0 ∧ T.spCount T.b = 0 := by
      have f : ∀ u, (u = T.a ∨ u = T.b) → T.spCount u = 0 := fun u hu ↦
        (T.spCount_eq_zero_iff u).2 fun s ↦ by
          obtain ⟨xu, hxu⟩ := T.pSet_nonempty (m := u) (by omega)
          have hxu_c4 : xu ∈ T.c4 0 := hu.elim (fun e ↦ mem_union_left _ (e ▸ hxu))
            (fun e ↦ mem_union_right _ (e ▸ hxu))
          have hz := (adj_mem_and_degInto_zero_of_degInto_eq_degree
            (((fd_c4 xu hxu_c4).trans hd_c4_4).trans (hdeg_U1 xu (mem_union_left _ hxu_c4)).symm)).2
            (T.singSet s)
            (disjoint_union_left.2 ⟨disjoint_union_left.2
              ⟨T.pSet_disjoint_singSet _ _, T.pSet_disjoint_singSet _ _⟩,
              hchain0 ▸ disjoint_union_left.2 ⟨T.pSet_disjoint_singSet _ _,
                disjoint_union_left.2 ⟨T.pSet_disjoint_singSet _ _, T.pSet_disjoint_singSet _ _⟩⟩⟩)
          have g := (classDeg_eq_some_iff.1
            (T.classDeg_pSet_singSet ha2 hab (by omega) s).1).2 xu hxu
          rw [hz] at g; cases b : T.sp s u <;> simp [b] at g ⊢
      exact ⟨f T.a (Or.inl rfl), f T.b (Or.inr rfl)⟩
    have hi_ab : T.intr T.a = true ∧ T.intr T.b = true := by
      have f : ∀ u, (u = T.a ∨ u = T.b) → T.intr u = true := fun u hu ↦ by
        obtain ⟨xu, hxu⟩ := T.pSet_nonempty (m := u) (by omega)
        have hxu_c4 : xu ∈ T.c4 0 := hu.elim (fun e ↦ mem_union_left _ (e ▸ hxu))
          (fun e ↦ mem_union_right _ (e ▸ hxu))
        have hdu := (hdeg_U1 xu (mem_union_left _ hxu_c4)).symm.trans
          (T.degree_of_mem_pSet ha2 hab hb (by omega) hxu)
        have hk0 : T.k22Count u = 0 := (T.k22Count_eq_zero_iff u).2 fun j ↦
          hu.elim (fun e ↦ e ▸ (hT.k22_zero_at_a hmax j).1)
            (fun e ↦ e ▸ (hT.k22_zero_at_b_of_ell_pos hmax hell_pos j).1)
        have hsp0 : T.spCount u = 0 := hu.elim (fun e ↦ e ▸ hsp_ab_0.1) (fun e ↦ e ▸ hsp_ab_0.2)
        simp only [LRTemplate.pairDegVal_eq_sum] at hdu
        simp only [show 0 < u by omega, show u + 1 < T.nP by omega, ↓reduceIte,
          show u ≠ 0 by omega, hu, hk0, hsp0] at hdu
        cases b : T.intr u <;> simp [b] at hdu ⊢
      exact ⟨f T.a (Or.inl rfl), f T.b (Or.inr rfl)⟩
    rcases E.ht with ht0 | ht1
    · -- `E.lp = 1, E.t = 0`: `T.ell = 2, T.a = 4, T.b = 5, T.nP = 8, T.nS = 0` → `sporadicDeg24 4`!
      have hlp1 : E.lp = 1 := by omega
      have hsq_n : E.singQ = none := E.hsingQ.1 ht0
      have hnS0 : T.nS = 0 := by
        by_contra hne0
        have := hno_singAtQ ⟨0, Nat.pos_of_ne_zero hne0⟩; rw [hsq_n] at this; cases this
      have ha4 : T.a = 4 := by omega
      have hb5 : T.b = 5 := by omega
      have hnP8 : T.nP = 8 := by omega
      have hc2 : E.c = 2 := by omega
      obtain ⟨_, _, hi1, hi2, hi7, hk1, hk2, hk7, _, _, _⟩ :=
        E.obs_degree_bottom6_t0 hmax (by omega) ht0
      rw [hc2] at hi2 hk2
      rw [show E.c - 1 = 1 by omega] at hi1 hk1
      rw [show T.nP - 1 = 7 by omega] at hi7 hk7
      have hk36 : T.k22 3 6 = true := by simpa [ha4, hb5] using hk_ab
      refine IsClassifiedMax4.of_sporadic24 4 (by decide) ?_
      simp only [sporadicDeg24_eq_cases]
      exact T.iso_mkLRTemplate hnP8 ha4 hb5 (finCongr hnS0)
        (fun i hi ↦ by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp [hi0]
          · simp [hi1]
          · simp [hi2]
          · simp [(show T.a - 1 = 3 by omega) ▸ hia1]
          · simp [ha4 ▸ hi_ab.1]
          · simp [hb5 ▸ hi_ab.2]
          · simp [(show T.b + 1 = 6 by omega) ▸ hib1]
          · simp [hi7])
        (fun i hi j hj hcl ↦ by
          by_cases he : (i = 3 ∧ j = 6) ∨ (i = 6 ∧ j = 3)
          · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simpa using hk36
            · simpa using (T.k22_symm 6 3).trans hk36
          · have hkf : T.k22 i j = false := by
              rcases (by omega :
                i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact (hT.k22_zero_at_zero hmax j).1
              · exact (T.k22Count_eq_zero_iff 1).1 hk1 j
              · exact (T.k22Count_eq_zero_iff 2).1 hk2 j
              · cases b : T.k22 3 j
                · rfl
                · exact absurd (hT.k22_unique hmax b hk36) (by omega)
              · exact ha4 ▸ (hT.k22_zero_at_a hmax j).1
              · exact hb5 ▸ (hT.k22_zero_at_b_of_ell_pos hmax hell_pos j).1
              · cases b : T.k22 6 j
                · rfl
                · exact absurd (hT.k22_unique hmax b ((T.k22_symm 6 3).trans hk36)) (by omega)
              · exact (T.k22Count_eq_zero_iff 7).1 hk7 j
            rw [hkf]; symm; rw [decide_eq_false_iff_not]; simp; omega)
        (fun s ↦ by exfalso; have := s.2; omega)
        (fun s ↦ by exfalso; have := s.2; omega)
    · -- `E.lp = 0, E.t = 1`: `T.ell = 1, T.a = 3, T.b = 4, T.nP = 6, T.nS = 1` → `sporadicDeg24 3`!
      have hlp0 : E.lp = 0 := by omega
      obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
      have hspec := E.ht1_spec sq hsq
      have ha3' : T.a = 3 := by omega
      have hb4 : T.b = 4 := by omega
      have hnP6 : T.nP = 6 := by omega
      have hc2 : E.c = 2 := by omega
      have hnS1 : T.nS = 1 := by
        have hpos := Fin.pos sq
        by_contra hne1
        have hgt1 : 1 < T.nS := by omega
        obtain ⟨s', hs'_ne⟩ : ∃ s' : Fin T.nS, s' ≠ sq := by
          by_cases h0 : sq.1 = 0
          · exact ⟨⟨1, hgt1⟩, fun e ↦ by have := congrArg Fin.val e; simp [h0] at this⟩
          · exact ⟨⟨0, by omega⟩, fun e ↦ h0 (congrArg Fin.val e).symm⟩
        exact hs'_ne (Option.some.inj (hsq.symm.trans (hno_singAtQ s')).symm)
      have hsp_sq2 : T.sp sq 2 = false := hsp_sq2_f (by omega) ht1 sq hsq
      have hsp_sq0 : T.sp sq 0 = false := by
        simpa [show E.d - 1 = 0 by omega, hc2, hsp_sq2] using hspec.2.2.2.2.2.2.1
      have hsp_sq5 : T.sp sq 5 = true := by
        have := hspec.2.2.2.2.2.1; rw [show T.nP - 1 = 5 by omega, hc2, hsp_sq2] at this; exact this
      have hk15 : T.k22 1 5 = false := by
        have := hspec.2.2.2.2.1
        simpa [show E.c - 1 = 1 by omega, show T.nP - 1 = 5 by omega, hc2, hsp_sq2] using this
      have hk25 : T.k22 2 5 = true := by simpa [ha3', hb4] using hk_ab
      have hch1_eq : E.chainClass 1 = T.pSet 1 ∪ T.singSet sq := by
        simp [StandardEndData.chainClass_eq_ite, hlp0, show E.c - 1 = 1 by omega, hsq]
      obtain ⟨x₀, hx₀⟩ := E.chainClass_nonempty (m := 0) (Nat.zero_le _)
      have hd_sq_ne4 : T.toGraph.degree (.inr sq) ≠ 4 := fun e ↦
        hdiff1 (.inr sq) (hch1_eq ▸ mem_union_right _ (mem_singleton_self _))
          x₀ (mem_union_right _ hx₀) (e.trans (hdeg_B0 x₀ hx₀).symm)
      have hss_sq0 : T.singSingCount sq = 0 := (T.singSingCount_eq_zero_iff sq).2 fun s' ↦ by
        have hs' : s' = sq := Fin.ext (by have := s'.2; have := sq.2; omega)
        rw [hs']; exact T.singEdge_irrefl sq
      have hd_sq2 : T.toGraph.degree (.inr sq) = 2 := by
        have heq := T.degree_sing_eq ha2 hab sq
        have hge1 : 1 ≤ T.singPairCount sq :=
          card_pos.2 ⟨5, mem_filter.2 ⟨mem_range.2 (by omega), hsp_sq5⟩⟩
        have hle4 := hmax (.inr sq); omega
      have hspc_sq1 : T.singPairCount sq = 1 := by
        have := T.degree_sing_eq ha2 hab sq; omega
      have hsp_sq1 : T.sp sq 1 = false := by
        cases b : T.sp sq 1
        · rfl
        · exfalso
          have hsub : ({1, 5} : Finset ℕ) ⊆ (range T.nP).filter (fun i ↦ T.sp sq i) := by
            intro i hi; rcases mem_insert.1 hi with rfl | hi'
            · exact mem_filter.2 ⟨mem_range.2 (by omega), b⟩
            · rw [mem_singleton.1 hi']; exact mem_filter.2 ⟨mem_range.2 (by omega), hsp_sq5⟩
          have hle := card_le_card hsub; rw [card_pair (by decide)] at hle
          simp only [LRTemplate.singPairCount_eq_card] at hspc_sq1; omega
      have hdeg_p1_2 : ∀ x ∈ T.pSet 1, T.toGraph.degree x = 2 := fun x hx ↦
        (degree_eq_of_mem_colorPartition (by omega) hch1_mem_j1
          (hch1_eq ▸ mem_union_left _ hx)
            (hch1_eq ▸ mem_union_right _ (mem_singleton_self _))).trans
          hd_sq2
      have hkc1_0 : T.k22Count 1 = 0 := (T.k22Count_eq_zero_iff 1).2 fun j ↦ by
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ 6 ≤ j) with
          rfl | rfl | rfl | rfl | rfl | rfl | hj6
        · exact (hT.k22_zero_at_zero hmax 1).2
        · exact T.k22_clean 1 1 (Or.inl ⟨by omega, by omega⟩)
        · exact T.k22_clean 1 2 (Or.inl ⟨by omega, by omega⟩)
        · exact ha3' ▸ (hT.k22_zero_at_a hmax 1).2
        · exact hb4 ▸ (hT.k22_zero_at_b_of_ell_pos hmax hell_pos 1).2
        · exact hk15
        · simp [LRTemplate.k22_eq_dite, show ¬ (j < T.nP) by omega]
      have hi1 : T.intr 1 = false := by
        obtain ⟨x₁, hx₁⟩ := T.pSet_nonempty (m := 1) (by omega)
        have hd1 := (hdeg_p1_2 x₁ hx₁).symm.trans (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₁)
        simp only [LRTemplate.pairDegVal_eq_sum] at hd1
        simp only [show 1 + 1 < T.nP by omega, ↓reduceIte,
          show 1 ≠ T.a by omega, show 1 ≠ T.b by omega, or_self,
          hkc1_0] at hd1
        cases b : T.intr 1 <;> simp [b] at hd1 ⊢; omega
      refine IsClassifiedMax4.of_sporadic24 3 (by decide) ?_
      simp only [sporadicDeg24_eq_cases]
      exact T.iso_mkLRTemplate hnP6 ha3' hb4 (finCongr hnS1)
        (fun i hi ↦ by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
            rfl | rfl | rfl | rfl | rfl | rfl
          · simp [hi0]
          · simp [hi1]
          · simp [(show T.a - 1 = 2 by omega) ▸ hia1]
          · simp [ha3' ▸ hi_ab.1]
          · simp [hb4 ▸ hi_ab.2]
          · simp [(show T.b + 1 = 5 by omega) ▸ hib1])
        (fun i hi j hj hcl ↦ by
          by_cases he : (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2)
          · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simpa using hk25
            · simpa using (T.k22_symm 5 2).trans hk25
          · have hkf : T.k22 i j = false := by
              rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
                rfl | rfl | rfl | rfl | rfl | rfl
              · exact (hT.k22_zero_at_zero hmax j).1
              · exact (T.k22Count_eq_zero_iff 1).1 hkc1_0 j
              · cases b : T.k22 2 j
                · rfl
                · exact absurd (hT.k22_unique hmax b hk25) (by omega)
              · exact ha3' ▸ (hT.k22_zero_at_a hmax j).1
              · exact hb4 ▸ (hT.k22_zero_at_b_of_ell_pos hmax hell_pos j).1
              · cases b : T.k22 5 j
                · rfl
                · exact absurd (hT.k22_unique hmax b ((T.k22_symm 5 2).trans hk25)) (by omega)
            rw [hkf]; symm; rw [decide_eq_false_iff_not]; simp; omega)
        (fun s i hi ↦ by
          have hs_eq : s = sq := Fin.ext (by have := s.2; have := sq.2; omega)
          subst hs_eq
          have h0 : ((finCongr hnS1) s).1 = 0 := by have := ((finCongr hnS1) s).2; omega
          simp only [h0, List.mem_singleton, Prod.mk.injEq, true_and]
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
            rfl | rfl | rfl | rfl | rfl | rfl
          · simp [hsp_sq0]
          · simp [hsp_sq1]
          · simp [hsp_sq2]
          · simp [(T.spCount_eq_zero_iff 3).1 (ha3' ▸ hsp_ab_0.1) s]
          · simp [(T.spCount_eq_zero_iff 4).1 (hb4 ▸ hsp_ab_0.2) s]
          · simp [hsp_sq5])
        (fun s₁ s₂ hne ↦ by exfalso; exact hne (Fin.ext (by have := s₁.2; have := s₂.2; omega)))
  · -- `E.chainClass 1 ∪ U₁ ≠ univ`: `deg(E.chainClass 1) = 4`, ruled out by helper!
    obtain ⟨x₀, hx₀⟩ := E.chainClass_nonempty (m := 0) (Nat.zero_le _)
    have hch1_deg4 : ∀ y ∈ E.chainClass 1, T.toGraph.degree y = 4 := fun y hy ↦
      (hsame1 y (mem_union_left _ hy) x₀ (mem_union_right _ (mem_union_right _ hx₀))).trans
        (hdeg_B0 x₀ hx₀)
    exact absurd (layout3_consec_not_ch1_deg4 E hmax hd hb1 hsp_B₀ hK_pos ha3 hsp_sq2_f
      hdeg_U1 (Or.inl rfl) (by simpa using hsp_j1) hU1_cl hch1_deg4) id

end DLLayout3Consec

end Papers.arxiv_2510_20802
