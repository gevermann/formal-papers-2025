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

public import Papers.arxiv_2510_20802.MaxDegreeFourDLLayout3Mid0

/-!
# Section 5 Case `d = ℓ`, Lemma 5.8 Layout 3 (`b = a + 2`)

This module formalizes the `b = a + 2` branch of **Lemma 5.8, Layout 3** (`main.tex:1234-1241`,
Figure 7c) under standard Lean axioms:
* `ℓ = 1, t = 1` (`E.lp = 0`): `sporadicDeg34 3` (`order 16`).
* `ℓ = 2, t = 0` (`E.lp = 1, t = 0`): `sporadicDeg24 5` (`order 18`).
* `ℓ = 2, t = 1` (`E.lp = 1, t = 1`): `sporadicDeg24 6` and `sporadicDeg34 4` (`order 21`).
* `ℓ = 3, t = 1` (`E.lp = 2, t = 1`): `sporadicDeg24 7` and `sporadicDeg34 5` (`order 27`).
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DLLayout3Mid

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

private lemma pSet_union_singSet_ne_c4 (T : LRTemplate) {k i : ℕ} (hk : k < T.nP)
    (hia : T.a - i ≠ T.b + i) (ha_lt : T.a - i < T.nP) (hb_lt : T.b + i < T.nP)
    (s : Fin T.nS) : T.pSet k ∪ T.singSet s ≠ T.c4 i := fun e ↦ by
  have hc := congrArg Finset.card e
  rw [card_union_of_disjoint (T.pSet_disjoint_singSet _ _), T.card_pSet hk, T.card_singSet,
    LRTemplate.c4_eq_union, card_union_of_disjoint (T.pSet_disjoint hia),
    T.card_pSet ha_lt, T.card_pSet hb_lt] at hc; omega

include hmax in
private lemma lem_d_eq_l_layout3_mid_10 (hd : E.d = T.ell) (hb2 : T.b = T.a + 2)
    (hsp_B₀ : IsSplitPair T.toGraph (E.q - T.ell) (T.c4 0) (E.chainClass 0))
    (hk_ab : T.k22 (T.a - 1) (T.b + 1) = true)
    (hi0 : T.intr 0 = true) (hia1 : T.intr (T.a - 1) = false) (hib1 : T.intr (T.b + 1) = false)
    (hi_ab : T.intr T.a = true ∧ T.intr T.b = true)
    (hdeg_U1 : ∀ x ∈ T.c4 0 ∪ E.chainClass 0, T.toGraph.degree x = 4)
    (_hstep1 : E.chainStepDeg 0 = 1)
    (hB0_cl : ∀ x ∈ E.chainClass 0,
      degInto T.toGraph ((T.c4 0 ∪ E.chainClass 0) ∪ E.chainClass 1) x = 4)
    (gM_c4 : classDeg T.toGraph (T.pSet (T.a + 1)) (T.c4 0) = some 2)
    (hchain_mem_j0 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph (E.q - T.ell))
    (hAj_zero : ∀ C ∈ colorPartition T.toGraph (E.q - T.ell),
      C ≠ T.c4 0 → C ≠ T.pSet (T.a + 1) → C ≠ E.chainClass 0 →
      classDeg T.toGraph (T.c4 0) C = some 0)
    (hM_k22_sp_0 : T.k22Count (T.a + 1) = 0 ∧ T.spCount (T.a + 1) = 0)
    (hlp_1 : E.lp = 1) (ht0 : E.t = 0)
    (hr_end1 : 1 ≤ E.q - T.ell - 2 - (E.lp + E.t - 1))
    (hD_mem : E.twoD (T.pSet (T.a + 1)) (E.lp + E.t - 1) ∈
      colorPartition T.toGraph (E.q - T.ell - 2 - (E.lp + E.t - 1)))
    (hdeg_E : ∀ x ∈ E.twoE (T.c4 0) (E.lp + E.t - 1), T.toGraph.degree x = 4) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hell_pos, hlp_eq, hc_eq, ha_eq, _, _, _, hchain0, _, _⟩ := E.d_eq_ell_setup hd
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  set U₁ := T.c4 0 ∪ E.chainClass 0
  set M := T.pSet (T.a + 1)
  set j_last := E.lp + E.t - 1
  set D_end := E.twoD M j_last
  set E_end := E.twoE (T.c4 0) j_last
  have hK_pos : 0 < E.lp + E.t := by omega
  have ha4 : T.a = 4 := by omega
  have hb6 : T.b = 6 := by omega
  have hnP9 : T.nP = 9 := by omega
  have hc2 : E.c = 2 := by omega
  obtain ⟨g_c60_self, hdeg_c60, hi1, hi2, hi8, hk1, hk2, hk8, _, _, _⟩ :=
    E.obs_degree_bottom6_t0 hmax (by omega) ht0
  simp only [hc2, show T.nP - 1 = 8 by omega]
    at hi1 hi2 hi8 hk1 hk2 hk8
  have hch1_c60 : E.chainClass 1 = T.c6 E.d E.c 0 := by
    simp [StandardEndData.chainClass_eq_ite, hlp_1]
  have hD_eq : D_end = M ∪ T.c6 E.d E.c 0 := by
    simp only [D_end, StandardEndData.twoD_eq_union, j_last]
    rw [show E.lp + E.t - 1 = 0 by omega, Iic_zero, filter_singleton]; simp [hch1_c60]
  have hE_eq : E_end = U₁ := by
    simp only [E_end, StandardEndData.twoE_eq_union, j_last]
    rw [show E.lp + E.t - 1 = 0 by omega, Iic_zero, filter_singleton]; simp [U₁]
  obtain ⟨y₀, hy₀⟩ := E.chainClass_nonempty (m := 1) hK_pos
  have hD_deg2 : ∀ x ∈ D_end, T.toGraph.degree x = 2 := fun x hx ↦
    (degree_eq_of_mem_colorPartition hr_end1 hD_mem hx
      (hD_eq ▸ mem_union_right _ (hch1_c60 ▸ hy₀))).trans (hdeg_c60 y₀ (hch1_c60 ▸ hy₀))
  have hi5 : T.intr 5 = false := by
    obtain ⟨x5, hx5⟩ := T.pSet_nonempty (m := 5) (by omega)
    have hx5M : x5 ∈ M := by dsimp only [M]; rw [show T.a + 1 = 5 by omega]; exact hx5
    have hd5 := (hD_deg2 x5 (hD_eq ▸ mem_union_left _ hx5M)).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hx5)
    simp only [LRTemplate.pairDegVal_eq_sum] at hd5
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 5 + 1 < T.nP by omega, ↓reduceIte,
      show 5 ≠ T.a by omega, show 5 ≠ T.b by omega, or_self,
      (show T.a + 1 = 5 by omega) ▸ hM_k22_sp_0.1,
      (show T.a + 1 = 5 by omega) ▸ hM_k22_sp_0.2] at hd5
    cases b : T.intr 5 <;> simp [b] at hd5 ⊢
  have hDE_univ : D_end ∪ E_end = univ := by
    by_contra hne_u
    refine not_degInto_eq_degree_of_isLongRefinement hT.isLR
      ⟨y₀, mem_union_left _ (hD_eq ▸ mem_union_right _ (hch1_c60 ▸ hy₀))⟩ hne_u fun v hv ↦ ?_
    have hE_sub : U₁ ⊆ D_end ∪ E_end := hE_eq ▸ subset_union_right
    have hD_sub : M ∪ T.c6 E.d E.c 0 ⊆ D_end ∪ E_end := hD_eq ▸ subset_union_left
    rcases mem_union.1 hv with hvD | hvE
    · rw [hD_deg2 v hvD]
      rw [hD_eq] at hvD
      rcases mem_union.1 hvD with hvM | hvc6
      · have h2 := (classDeg_eq_some_iff.1 gM_c4).2 v hvM
        have hge := degInto_mono (G := T.toGraph)
          (subset_union_left.trans hE_sub : T.c4 0 ⊆ D_end ∪ E_end) v
        have hle := (degInto_le_degree (D_end ∪ E_end) v).trans (hD_deg2 v (hD_eq ▸
          mem_union_left _ hvM)).le; omega
      · have g1_B0 : classDeg T.toGraph (T.c6 E.d E.c 0) (E.chainClass 0) = some 1 := by
          have := (E.chainClass_consec hmax (m := 0) hK_pos).2
          simpa [hch1_c60, show 0 < E.lp by omega] using this
        have hdisj_c6B : Disjoint (T.c6 E.d E.c 0) (E.chainClass 0) :=
          disjoint_of_mem_colorPartition (hch1_c60 ▸ hchain_mem_j0 1 hK_pos) hsp_B₀.mem_right
            (fun e ↦ by have :=
              E.chainClass_inj hK_pos (Nat.zero_le _) (hch1_c60.trans e); omega)
        have hge := degInto_mono (G := T.toGraph)
          (union_subset (subset_union_right.trans hD_sub) (subset_union_right.trans hE_sub) :
            T.c6 E.d E.c 0 ∪ E.chainClass 0 ⊆ D_end ∪ E_end) v
        rw [degInto_union hdisj_c6B, (classDeg_eq_some_iff.1 g_c60_self).2 v hvc6,
          (classDeg_eq_some_iff.1 g1_B0).2 v hvc6] at hge
        have hle := (degInto_le_degree (D_end ∪ E_end) v).trans
          (hD_deg2 v (hD_eq ▸ mem_union_right _ hvc6)).le; omega
    · rw [hdeg_E v hvE]
      rw [hE_eq] at hvE
      rcases mem_union.1 hvE with hvc | hvb
      · have hge4 : 4 ≤ degInto T.toGraph (D_end ∪ E_end) v := by
          have hcl := degInto_eq_degree_of_partition_zero_outside (S := D_end ∪ E_end) hvc
            fun C hC hnsub ↦
            hAj_zero C hC
              (fun e ↦ hnsub (by rw [e]; exact subset_union_left.trans hE_sub))
              (fun e ↦ hnsub (by rw [e]; exact subset_union_left.trans hD_sub))
              (fun e ↦ hnsub (by rw [e]; exact subset_union_right.trans hE_sub))
          rw [hcl, hdeg_U1 v (mem_union_left _ hvc)]
        have hle := (degInto_le_degree (D_end ∪ E_end) v).trans
          (hdeg_U1 v (mem_union_left _ hvc)).le; omega
      · have h4 := hB0_cl v hvb
        have hge := degInto_mono (G := T.toGraph)
          (union_subset hE_sub (hch1_c60 ▸ subset_union_right.trans hD_sub) :
            U₁ ∪ E.chainClass 1 ⊆ D_end ∪ E_end) v
        have hle := (degInto_le_degree (D_end ∪ E_end) v).trans
          (hdeg_U1 v (mem_union_right _ hvb)).le; omega
  have hnS0 : T.nS = 0 := by
    by_contra hne0
    let s : Fin T.nS := ⟨0, Nat.pos_of_ne_zero hne0⟩
    have hm : (.inr s : LRVertex T) ∈ D_end ∪ E_end := hDE_univ ▸ mem_univ _
    rw [hD_eq, hE_eq, show U₁ = T.c4 0 ∪ (T.pSet 0 ∪ T.c4 1) by simp [U₁, hchain0]] at hm
    have hnp : ∀ m, (.inr s : LRVertex T) ∉ T.pSet m := fun m hm' ↦ by
      simp only [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at hm'
      split_ifs at hm' <;> simp at hm'
    simp only [M, LRTemplate.c4_eq_union, LRTemplate.c6_eq_union, mem_union, hnp, or_self] at hm
  have hk37 : T.k22 3 7 = true := by simpa [ha4, hb6] using hk_ab
  refine IsClassifiedMax4.of_sporadic24 5 (by decide) ?_
  simp only [sporadicDeg24_eq_cases]
  exact T.iso_mkLRTemplate hnP9 ha4 hb6 (finCongr hnS0)
    (fun i hi ↦ by
      rcases (by omega :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hi0]
      · simp [hi1]
      · simp [hi2]
      · simp [(show T.a - 1 = 3 by omega) ▸ hia1]
      · simp [ha4 ▸ hi_ab.1]
      · simp [hi5]
      · simp [hb6 ▸ hi_ab.2]
      · simp [(show T.b + 1 = 7 by omega) ▸ hib1]
      · simp [hi8])
    (fun i hi j hj hcl ↦ by
      by_cases he : (i = 3 ∧ j = 7) ∨ (i = 7 ∧ j = 3)
      · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa using hk37
        · simpa using (T.k22_symm 7 3).trans hk37
      · have hkf : T.k22 i j = false := by
          rcases (by omega :
            i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hT.k22_zero_at_zero hmax j).1
          · exact (T.k22Count_eq_zero_iff 1).1 hk1 j
          · exact (T.k22Count_eq_zero_iff 2).1 hk2 j
          · cases b : T.k22 3 j
            · rfl
            · exact absurd (hT.k22_unique hmax b hk37) (by omega)
          · exact ha4 ▸ (hT.k22_zero_at_a hmax j).1
          · exact (T.k22Count_eq_zero_iff 5).1 ((show T.a + 1 = 5 by omega) ▸ hM_k22_sp_0.1) j
          · exact hb6 ▸ (hT.k22_zero_at_b_of_ell_pos hmax hell_pos j).1
          · cases b : T.k22 7 j
            · rfl
            · exact absurd (hT.k22_unique hmax b ((T.k22_symm 7 3).trans hk37)) (by omega)
          · exact (T.k22Count_eq_zero_iff 8).1 hk8 j
        rw [hkf]; symm; rw [decide_eq_false_iff_not]; simp; omega)
    (fun s ↦ by exfalso; have := s.2; omega)
    (fun s ↦ by exfalso; have := s.2; omega)

include hmax in
private lemma lem_d_eq_l_layout3_mid_11 (hd : E.d = T.ell) (hb2 : T.b = T.a + 2)
    (hk_ab : T.k22 (T.a - 1) (T.b + 1) = true)
    (hi0 : T.intr 0 = true) (hia1 : T.intr (T.a - 1) = false) (hib1 : T.intr (T.b + 1) = false)
    (hspc0 : T.spCount 0 = 0) (hspca1 : T.spCount (T.a - 1) = 0)
    (hsp_ab_0 : T.spCount T.a = 0 ∧ T.spCount T.b = 0)
    (hi_ab : T.intr T.a = true ∧ T.intr T.b = true)
    (hdeg_U1 : ∀ x ∈ T.c4 0 ∪ E.chainClass 0, T.toGraph.degree x = 4)
    (hB0_cl : ∀ x ∈ E.chainClass 0,
      degInto T.toGraph ((T.c4 0 ∪ E.chainClass 0) ∪ E.chainClass 1) x = 4)
    (hB0_zero : ∀ C ∈ colorPartition T.toGraph (E.q - T.ell - 1),
      C ≠ T.c4 0 ∪ E.chainClass 0 → C ≠ E.chainClass 1 →
      classDeg T.toGraph (E.chainClass 0) C = some 0)
    (hdisj_c4B : Disjoint (T.c4 0) (E.chainClass 0))
    (hπ_j1 : colorPartition T.toGraph (E.q - T.ell - 1) = insert (T.c4 0 ∪ E.chainClass 0)
      (((colorPartition T.toGraph (E.q - T.ell)).erase (T.c4 0)).erase (E.chainClass 0)))
    (hchain_mem_j0 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph (E.q - T.ell))
    (hM_mem_j0 : T.pSet (T.a + 1) ∈ colorPartition T.toGraph (E.q - T.ell))
    (hM_ne_ch : ∀ k ≤ E.lp + E.t, T.pSet (T.a + 1) ≠ E.chainClass k)
    (hM_zero : ∀ C ∈ colorPartition T.toGraph (E.q - T.ell),
      C ≠ T.c4 0 → C ≠ T.pSet (T.a + 1) → classDeg T.toGraph (T.pSet (T.a + 1)) C = some 0)
    (hAj_zero : ∀ C ∈ colorPartition T.toGraph (E.q - T.ell),
      C ≠ T.c4 0 → C ≠ T.pSet (T.a + 1) → C ≠ E.chainClass 0 →
      classDeg T.toGraph (T.c4 0) C = some 0)
    (hM_k22_sp_0 : T.k22Count (T.a + 1) = 0 ∧ T.spCount (T.a + 1) = 0)
    (hlp_1 : E.lp = 1) (ht1 : E.t = 1)
    (hr_end1 : 1 ≤ E.q - T.ell - 2 - (E.lp + E.t - 1))
    (hCr_end : ∀ hlt : E.q - T.ell - 2 - (E.lp + E.t - 1) + 1 < Fintype.card (LRVertex T),
      splitClass hT.isLR (E.q - T.ell - 2 - (E.lp + E.t - 1)) hlt =
        if (E.lp + E.t - 1) % 3 = 0 then E.twoD (T.pSet (T.a + 1)) (E.lp + E.t - 1)
        else E.twoE (T.c4 0) (E.lp + E.t - 1))
    (hπ_end : colorPartition T.toGraph (E.q - T.ell - 2 - (E.lp + E.t - 1)) =
      insert (E.twoD (T.pSet (T.a + 1)) (E.lp + E.t - 1))
        (insert (E.twoE (T.c4 0) (E.lp + E.t - 1))
          ((colorPartition T.toGraph (E.q - T.ell)).filter fun C ↦
            C ≠ T.c4 0 ∧ C ≠ T.pSet (T.a + 1) ∧
              ∀ k ≤ E.lp + E.t - 1 + 1, C ≠ E.chainClass k)))
    (hsp_false_end : (E.lp + E.t - 1) + 1 = E.lp + E.t → E.t = 1 → E.lp % 3 ≠ 2 →
      ∀ sq, E.singQ = some sq → T.sp sq E.c = false)
    (hm1_end : (E.lp + E.t - 1) % 3 = 1 →
      classDeg T.toGraph (E.twoD (T.pSet (T.a + 1)) (E.lp + E.t - 1))
        (E.twoE (T.c4 0) (E.lp + E.t - 1)) = some 2 ∧
      classDeg T.toGraph (E.twoE (T.c4 0) (E.lp + E.t - 1 - 1))
        (E.twoD (T.pSet (T.a + 1)) (E.lp + E.t - 1)) = some 1 ∧
      classDeg T.toGraph (E.chainClass (E.lp + E.t - 1 + 1))
        (E.twoD (T.pSet (T.a + 1)) (E.lp + E.t - 1)) =
        some (if E.lp + E.t - 1 < E.lp then 1 else 2 * E.chainStepDeg (E.lp + E.t - 1)))
    (hD_mem : E.twoD (T.pSet (T.a + 1)) (E.lp + E.t - 1) ∈
      colorPartition T.toGraph (E.q - T.ell - 2 - (E.lp + E.t - 1)))
    (hdeg_E : ∀ x ∈ E.twoE (T.c4 0) (E.lp + E.t - 1), T.toGraph.degree x = 4) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hell_pos, hlp_eq, hc_eq, ha_eq, _, _, hj0_lt, hchain0, _, hπ_j0⟩ := E.d_eq_ell_setup hd
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  set j₀ := E.q - T.ell
  set U₁ := T.c4 0 ∪ E.chainClass 0
  set M := T.pSet (T.a + 1)
  set j_last := E.lp + E.t - 1
  set r_end := j₀ - 2 - j_last
  set D_end := E.twoD M j_last
  set E_end := E.twoE (T.c4 0) j_last
  have hK_pos : 0 < E.lp + E.t := by omega
  have ha5 : T.a = 5 := by omega
  have hb7 : T.b = 7 := by omega
  have hnP10 : T.nP = 10 := by omega
  have hc3 : E.c = 3 := by omega
  obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
  have hspec := E.ht1_spec sq hsq
  have hsp_sq3 : T.sp sq 3 = false := by
    simpa [hc3] using hsp_false_end (by omega) ht1 (by omega) sq hsq
  obtain ⟨g_c60_self, g_c60_M1, hdeg_c60, hi1, hi9, hk1, hk3, hk9, hsp1, hsp3, hsp9, _⟩ :=
    E.obs_degree_bottom6_t1 hmax (by omega) hsq
  simp only [show E.d - 1 = 1 by omega, hc3, show T.nP - 1 = 9 by omega, hsp_sq3]
    at g_c60_self g_c60_M1 hdeg_c60 hi1 hi9 hk1 hk3 hk9 hsp1 hsp3 hsp9
  have hsp_sq9 : T.sp sq 9 = true := by
    have := hspec.2.2.2.2.2.1; rw [show T.nP - 1 = 9 by omega, hc3, hsp_sq3] at this; exact this
  have hk29 : T.k22 2 9 = false := by
    have := hspec.2.2.2.2.1
    simpa [show E.c - 1 = 2 by omega, show T.nP - 1 = 9 by omega, hc3, hsp_sq3] using this
  let M1 := T.pSet 2 ∪ T.singSet sq
  have hch1_c60 : E.chainClass 1 = T.c6 E.d E.c 0 := by
    simp [StandardEndData.chainClass_eq_ite, hlp_1]
  have hch2_M1 : E.chainClass 2 = M1 := by
    simp [StandardEndData.chainClass_eq_ite, hlp_1, show E.c - 1 = 2 by omega, hsq, M1]
  have hD_eq : D_end = M ∪ T.c6 E.d E.c 0 := by
    simp only [D_end, StandardEndData.twoD_eq_union, j_last]
    rw [show E.lp + E.t - 1 = 1 by omega]
    have hf : (Iic 1).filter (fun i ↦ i % 3 = 0) = {0} := by decide
    rw [hf, singleton_biUnion, hch1_c60]
  have hE_eq : E_end = U₁ ∪ M1 := by
    simp only [E_end, StandardEndData.twoE_eq_union, j_last]
    rw [show E.lp + E.t - 1 = 1 by omega]
    have hf : (Iic 1).filter (fun i ↦ i % 3 ≠ 0) = {1} := by decide
    rw [hf, singleton_biUnion, hch2_M1]
  have hM1_deg4 : ∀ y ∈ M1, T.toGraph.degree y = 4 := fun y hy ↦
    hdeg_E y (hE_eq ▸ mem_union_right _ hy)
  have hsp_sq_other_p : ∀ i, i < 10 → i ≠ 2 → i ≠ 9 → T.sp sq i = false := fun i hi hn2 hn9 ↦ by
    rcases (by omega :
      i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (T.spCount_eq_zero_iff 0).1 hspc0 sq
    · exact (T.spCount_eq_zero_iff 1).1 (by simpa using hsp1) sq
    · exact hsp_sq3
    · exact (T.spCount_eq_zero_iff 4).1 ((show T.a - 1 = 4 by omega) ▸ hspca1) sq
    · exact (T.spCount_eq_zero_iff 5).1 (ha5 ▸ hsp_ab_0.1) sq
    · exact (T.spCount_eq_zero_iff 6).1 ((show T.a + 1 = 6 by omega) ▸ hM_k22_sp_0.2) sq
    · exact (T.spCount_eq_zero_iff 7).1 (hb7 ▸ hsp_ab_0.2) sq
    · have hc41_q1 : T.c4 1 ∈ colorPartition T.toGraph (E.q - 1) := by
        rw [E.partition_q_pred]
        exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
          mem_union_right _ <| mem_image.2 ⟨1, mem_range.2 (by omega), rfl⟩
      have g0 := (E.mt_non_singleton_zero hmax hsq hc41_q1 (by
        simp only [LRTemplate.c4_eq_union]
        rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
          T.card_pSet (by omega), T.card_pSet (by omega)]; decide)
        (pSet_union_singSet_ne_c4 T (by omega) (by omega) (by omega) (by omega) _).symm
        (fun e ↦ by have hc := congrArg Finset.card e; rw [← hch1_c60,
          E.chainClass_card hK_pos] at hc; simp only [LRTemplate.c4_eq_union] at hc
                    rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
                      T.card_pSet (by omega), T.card_pSet (by omega)] at hc; simp [hlp_1] at hc)).2
      obtain ⟨x8, hx8⟩ := T.pSet_nonempty (m := 8) (by omega)
      have z := (classDeg_eq_some_iff.1 g0).2 x8
        (mem_union_right _ ((show T.b + 1 = 8 by omega) ▸ hx8))
      rw [degInto_union (T.pSet_disjoint_singSet _ _),
        (classDeg_eq_some_iff.1
          (T.classDeg_pSet_singSet ha2 hab (by omega) sq).1).2 x8 hx8] at z
      cases b : T.sp sq 8 <;> simp [b] at z ⊢
  have hsp_sq2 : T.sp sq 2 = true := by
    cases hsp2 : T.sp sq 2
    · exfalso
      have hspc_sq1 : T.singPairCount sq = 1 := by
        have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {9} := by
          ext i; simp only [mem_filter, mem_range, mem_singleton]
          refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_sq9⟩⟩
          by_cases h2 : i = 2
          · rw [h2, hsp2] at hs; cases hs
          · by_cases h9 : i = 9
            · exact h9
            · rw [hsp_sq_other_p i (by omega) h2 h9] at hs; cases hs
        simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
      have hss_sq2 : T.singSingCount sq = 2 := by
        have := T.degree_sing_eq ha2 hab sq
        have := hM1_deg4 (.inr sq) (mem_union_right _ (mem_singleton_self _)); omega
      obtain ⟨t₁, t₂, ht₁, ht₂, ht12⟩ := one_lt_card_iff.1 (by
        simp only [LRTemplate.singSingCount_eq_card] at hss_sq2; omega :
        1 < (univ.filter (fun s' : Fin T.nS ↦ T.singEdge sq s')).card)
      have ht_nq : ∀ t, T.singEdge sq t = true → t ≠ sq := fun t hse e ↦ by
        rw [e, T.singEdge_irrefl] at hse; cases hse
      have hse1 : T.singEdge sq t₁ = true := (mem_filter.1 ht₁).2
      have hse2 : T.singEdge sq t₂ = true := (mem_filter.1 ht₂).2
      have ht_mem_r : ∀ t, T.singEdge sq t = true →
          T.singSet t ∈ colorPartition T.toGraph r_end := fun t hse ↦ by
        rw [hπ_end]
        refine mem_insert_of_mem (mem_insert_of_mem (mem_filter.2 ⟨?_, ?_, ?_,
          fun k hk e ↦ ?_⟩))
        · rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
            mem_union_left _ <| mem_image.2 ⟨t, mem_filter.2 ⟨mem_univ t,
              fun e ↦ ht_nq t hse (Option.some.inj (hsq.symm.trans e)).symm⟩, rfl⟩
        · intro e; have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
          simp only [LRTemplate.c4_eq_union] at hc
          rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
            T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega
        · intro e; have hc := congrArg Finset.card e
          rw [T.card_singSet, T.card_pSet (by omega)] at hc; omega
        · have hc := congrArg Finset.card e
          rw [T.card_singSet, E.chainClass_card (by omega)] at hc
          split_ifs at hc <;> omega
      have hr_lt : r_end + 1 < Fintype.card (LRVertex T) := by dsimp [r_end, j_last]; omega
      have hCr_E : splitClass hT.isLR r_end hr_lt = E_end := by
        rw [hCr_end hr_lt]; simp [j_last, hlp_1, ht1]
      obtain ⟨_, gU1_D, gM1_D⟩ := hm1_end (by omega)
      have htwoE0 : E.twoE (T.c4 0) (j_last - 1) = U₁ := by
        simp only [StandardEndData.twoE_eq_union, j_last]
        rw [show E.lp + E.t - 1 - 1 = 0 by omega, Iic_zero, filter_singleton]; simp [U₁]
      rw [htwoE0] at gU1_D
      rw [show j_last + 1 = 2 by omega, hch2_M1] at gM1_D
      have hgM1_D2 : classDeg T.toGraph M1 D_end = some 2 := by
        have hstep_1 : E.chainStepDeg 1 = 1 := by
          simp [StandardEndData.chainStepDeg_eq_ite, hlp_1, hsq, hc3, hsp_sq3]
        simpa [hlp_1, show j_last = 1 by dsimp [j_last]; omega, hstep_1] using gM1_D
      obtain ⟨x₀, hx₀⟩ := E.chainClass_nonempty (m := 0) (Nat.zero_le _)
      have hx0_in : x₀ ∈ E_end := hE_eq ▸ mem_union_left _ (mem_union_right _ hx₀)
      have hsq_in : (.inr sq : LRVertex T) ∈ E_end :=
        hE_eq ▸ mem_union_right _ (mem_union_right _ (mem_singleton_self _))
      have hx0_t0 : ∀ t, T.singEdge sq t = true → degInto T.toGraph (T.singSet t) x₀ = 0 :=
        fun t hse ↦ by
          have ht_j1 : T.singSet t ∈ colorPartition T.toGraph (j₀ - 1) := by
            rw [hπ_j1]
            refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
            · have hc := congrArg Finset.card e
              rw [T.card_singSet, E.chainClass_card (Nat.zero_le _)] at hc; simp at hc
            · have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
              simp only [LRTemplate.c4_eq_union] at hc
              rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
                T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega
            · rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
                mem_union_left _ <| mem_image.2 ⟨t, mem_filter.2 ⟨mem_univ t,
                  fun e ↦ ht_nq t hse (Option.some.inj (hsq.symm.trans e)).symm⟩, rfl⟩
          exact (classDeg_eq_some_iff.1 (hB0_zero _ ht_j1
            (fun e ↦ by have hc := congrArg Finset.card e; rw [T.card_singSet,
              card_union_of_disjoint hdisj_c4B, E.chainClass_card (Nat.zero_le _)] at hc
                        simp at hc)
            (fun e ↦ by have hc := congrArg Finset.card e
                        rw [T.card_singSet, E.chainClass_card hK_pos] at hc
                        split_ifs at hc <;> omega))).2 x₀ hx₀
      have hne_Dt : ∀ t, D_end ≠ T.singSet t := fun t e ↦ by
        have hc := congrArg Finset.card e; rw [hD_eq, card_union_of_disjoint
          (disjoint_of_mem_colorPartition hM_mem_j0 (hch1_c60 ▸ hchain_mem_j0 1 hK_pos)
            (hch1_c60 ▸ hM_ne_ch 1 hK_pos)), T.card_pSet (by omega), T.card_singSet] at hc
        omega
      exact not_three_unbalanced hT.isLR hr_end1 hr_lt hD_mem (ht_mem_r t₁ hse1)
        (ht_mem_r t₂ hse2) (hne_Dt t₁) (hne_Dt t₂) (fun e ↦ ht12 (T.singSet_inj e))
        (hCr_E ▸ isUnbalancedWrt_iff.2 ⟨x₀, hx0_in, .inr sq, hsq_in, by
          rw [(classDeg_eq_some_iff.1 gU1_D).2 x₀ (mem_union_right _ hx₀),
            (classDeg_eq_some_iff.1 hgM1_D2).2 (.inr sq) (mem_union_right _
              (mem_singleton_self _))]; decide⟩)
        (hCr_E ▸ isUnbalancedWrt_iff.2 ⟨x₀, hx0_in, .inr sq, hsq_in, by
          rw [hx0_t0 t₁ hse1, LRTemplate.singSet_eq_singleton, degInto_singleton]
          simp [T.toGraph_adj_iff ha2 hab, LRTemplate.adjBool_eq_match, hse1]⟩)
        (hCr_E ▸ isUnbalancedWrt_iff.2 ⟨x₀, hx0_in, .inr sq, hsq_in, by
          rw [hx0_t0 t₂ hse2, LRTemplate.singSet_eq_singleton, degInto_singleton]
          simp [T.toGraph_adj_iff ha2 hab, LRTemplate.adjBool_eq_match, hse2]⟩)
    · rfl
  obtain ⟨_, _, hse_sq0⟩ := hT.sing_full_of_two_pairs hmax (by decide) hsp_sq2 hsp_sq9
  have hsp_p2_o : ∀ s' : Fin T.nS, s' ≠ sq → T.sp s' 2 = false := by
    intro s' hne
    have hM1_q : M1 ∈ colorPartition T.toGraph E.q := by
      rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp [show E.c - 1 = 2 by omega, M1])
    have hs'_q1 : T.singSet s' ∈ colorPartition T.toGraph (E.q - 1) := by
      rw [E.partition_q_pred]
      exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
        mem_image.2 ⟨s', mem_filter.2 ⟨mem_univ s',
          fun e ↦ hne (Option.some.inj (hsq.symm.trans e)).symm⟩, rfl⟩
    have hbal := isBalancedWrt_of_mem_succ
      (show M1 ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
        rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hs'_q1
    have he := eq_of_isBalancedWrt_of_subsets hbal subset_union_left subset_union_right
      (T.classDeg_pSet_singSet ha2 hab (i := 2) (by omega) s').1
      (T.classDeg_singSet_singSet ha2 hab sq s')
    rw [hse_sq0 s'] at he; cases b : T.sp s' 2 <;> simp [b] at he ⊢
  have hspc2_1 : T.spCount 2 = 1 := by
    have f2 : univ.filter (fun s : Fin T.nS ↦ T.sp s 2) = {sq} :=
      eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp_sq2⟩, fun s hs ↦ by
        by_contra hne; rw [mem_filter] at hs; rw [hsp_p2_o s hne] at hs; simp at hs⟩
    simp only [LRTemplate.spCount_eq_card]; rw [f2, card_singleton]
  have hk48 : T.k22 4 8 = true := by simpa [ha5, hb7] using hk_ab
  have hkc2_0 : T.k22Count 2 = 0 := (T.k22Count_eq_zero_iff 2).2 fun j ↦ by
    rcases (by omega :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
      10 ≤ j) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj10
    · exact (hT.k22_zero_at_zero hmax 2).2
    · exact T.k22_clean 2 1 (Or.inl ⟨by omega, by omega⟩)
    · exact T.k22_clean 2 2 (Or.inl ⟨by omega, by omega⟩)
    · exact T.k22_clean 2 3 (Or.inl ⟨by omega, by omega⟩)
    · cases b : T.k22 2 4
      · rfl
      · exact absurd (hT.k22_unique hmax ((T.k22_symm 4 2).trans b) hk48) (by decide)
    · exact ha5 ▸ (hT.k22_zero_at_a hmax 2).2
    · exact (T.k22_symm 2 6).trans ((T.k22Count_eq_zero_iff 6).1
        ((show T.a + 1 = 6 by omega) ▸ hM_k22_sp_0.1) 2)
    · exact hb7 ▸ (hT.k22_zero_at_b_of_ell_pos hmax hell_pos 2).2
    · cases b : T.k22 2 8
      · rfl
      · exact absurd (hT.k22_unique hmax ((T.k22_symm 8 2).trans b)
          ((T.k22_symm 8 4).trans hk48)) (by decide)
    · exact hk29
    · simp [LRTemplate.k22_eq_dite, show ¬ (j < T.nP) by omega]
  have hi2 : T.intr 2 = true := by
    obtain ⟨x₂, hx₂⟩ := T.pSet_nonempty (m := 2) (by omega)
    have hd2' := (hM1_deg4 x₂ (mem_union_left _ hx₂)).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₂)
    simp only [LRTemplate.pairDegVal_eq_sum] at hd2'
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 2 + 1 < T.nP by omega, ↓reduceIte,
      show 2 ≠ T.a by omega, show 2 ≠ T.b by omega, or_self,
      hkc2_0, hspc2_1] at hd2'
    cases b : T.intr 2 <;> simp [b] at hd2' ⊢
  obtain ⟨y₀, hy₀⟩ := E.chainClass_nonempty (m := 1) hK_pos
  have hD_deg : ∀ x ∈ D_end, T.toGraph.degree x = 2 + (T.intr 3).toNat := fun x hx ↦
    (degree_eq_of_mem_colorPartition hr_end1 hD_mem hx
      (hD_eq ▸ mem_union_right _ (hch1_c60 ▸ hy₀))).trans (by
      simpa using hdeg_c60 y₀ (by rw [← hc3, ← hch1_c60]; exact hy₀))
  have hi6 : T.intr 6 = T.intr 3 := by
    obtain ⟨x6, hx6⟩ := T.pSet_nonempty (m := 6) (by omega)
    have hx6M : x6 ∈ M := by dsimp only [M]; rw [show T.a + 1 = 6 by omega]; exact hx6
    have hd6 := (hD_deg x6 (hD_eq ▸ mem_union_left _ hx6M)).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hx6)
    simp only [LRTemplate.pairDegVal_eq_sum] at hd6
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 6 + 1 < T.nP by omega, ↓reduceIte,
      show 6 ≠ T.a by omega, show 6 ≠ T.b by omega, or_self,
      (show T.a + 1 = 6 by omega) ▸ hM_k22_sp_0.1,
      (show T.a + 1 = 6 by omega) ▸ hM_k22_sp_0.2] at hd6
    cases b1 : T.intr 6 <;> cases b2 : T.intr 3 <;> simp [b1, b2] at hd6 ⊢
  have hDE_univ : D_end ∪ E_end = univ := by
    by_contra hne_u
    refine not_degInto_eq_degree_of_isLongRefinement hT.isLR
      ⟨y₀, mem_union_left _ (hD_eq ▸ mem_union_right _ (hch1_c60 ▸ hy₀))⟩ hne_u fun v hv ↦ ?_
    have hD_sub : M ∪ T.c6 E.d E.c 0 ⊆ D_end ∪ E_end := hD_eq ▸ subset_union_left
    have hE_sub : U₁ ∪ M1 ⊆ D_end ∪ E_end := hE_eq ▸ subset_union_right
    rcases mem_union.1 hv with hvD | hvE
    · rw [hD_eq] at hvD
      rcases mem_union.1 hvD with hvM | hvc6
      · refine degInto_eq_degree_of_partition_zero_outside hvM fun C hC hnsub ↦
          hM_zero C hC
            (fun e ↦ hnsub (by
              rw [e]; exact subset_union_left.trans (subset_union_left.trans hE_sub)))
            (fun e ↦ hnsub (by rw [e]; exact subset_union_left.trans hD_sub))
      · refine degInto_eq_degree_of_adj_mem fun w hadj ↦ ?_
        have hmem := E.adj_mem_chainClass_neighbors hmax le_rfl (by omega)
          (hch1_c60 ▸ hvc6) hadj
        simp only [show 1 < E.lp + E.t by omega, ↓reduceIte] at hmem
        simp only [mem_union] at hmem
        rcases hmem with (hp | hc) | hn
        · exact mem_union_right _ (hE_eq ▸ mem_union_left _ (mem_union_right _ hp))
        · exact mem_union_left _ (hD_eq ▸ mem_union_right _ (hch1_c60 ▸ hc))
        · exact mem_union_right _ (hE_eq ▸ mem_union_right _ (hch2_M1 ▸ hn))
    · rw [hdeg_E v hvE]; rw [hE_eq] at hvE
      simp only [U₁, mem_union] at hvE
      rcases hvE with (hvc | hvb) | hvM
      · have hcl := degInto_eq_degree_of_partition_zero_outside (S := D_end ∪ E_end) hvc
          fun C hC hnsub ↦
          hAj_zero C hC
            (fun e ↦ hnsub (by
              rw [e]; exact subset_union_left.trans (subset_union_left.trans hE_sub)))
            (fun e ↦ hnsub (by rw [e]; exact subset_union_left.trans hD_sub))
            (fun e ↦ hnsub (by
              rw [e]; exact subset_union_right.trans (subset_union_left.trans hE_sub)))
        exact hcl.trans (hdeg_U1 v (mem_union_left _ hvc))
      · have h4 := hB0_cl v hvb
        have hge := degInto_mono (G := T.toGraph)
          (union_subset (subset_union_left.trans hE_sub)
            (hch1_c60 ▸ subset_union_right.trans hD_sub) :
            U₁ ∪ E.chainClass 1 ⊆ D_end ∪ E_end) v
        have hle := (degInto_le_degree (D_end ∪ E_end) v).trans
          (hdeg_U1 v (mem_union_right _ hvb)).le; omega
      · have hd_c6 : degInto T.toGraph (T.c6 E.d E.c 0) v = 2 := by
          simpa [hc3, hsp_sq3] using
            (classDeg_eq_some_iff.1 hspec.2.2.2.2.2.2.2.2.2.1).2 v
              (by simpa [show E.c - 1 = 2 by omega, M1] using hvM)
        have hd_M1 : degInto T.toGraph M1 v = 2 := by
          rcases mem_union.1 hvM with hvp | hvs
          · have g := classDeg_union_right (T.pSet_disjoint_singSet 2 sq)
              (T.classDeg_pSet_self ha2 hab (i := 2) (by omega))
              (T.classDeg_pSet_singSet ha2 hab (i := 2) (by omega) sq).1
            simpa [hi2, hsp_sq2, M1] using (classDeg_eq_some_iff.1 g).2 v hvp
          · rw [mem_singleton.1 hvs]
            have gss : classDeg T.toGraph (T.singSet sq) (T.singSet sq) = some 0 := by
              rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left, degInto_singleton]; simp
            have g := classDeg_union_right (T.pSet_disjoint_singSet 2 sq).symm gss
              (T.classDeg_pSet_singSet ha2 hab (i := 2) (by omega) sq).2
            simpa [hsp_sq2, union_comm, M1] using
              (classDeg_eq_some_iff.1 g).2 (.inr sq) (mem_singleton_self _)
        have hdisj_c6M : Disjoint (T.c6 E.d E.c 0) M1 :=
          disjoint_of_mem_colorPartition (hch1_c60 ▸ hchain_mem_j0 1 hK_pos)
            (hch2_M1 ▸ hchain_mem_j0 2 (by omega))
            (fun e ↦ by have := E.chainClass_inj hK_pos (by omega)
                          (hch1_c60.trans (e.trans hch2_M1.symm)); omega)
        have hge := degInto_mono (G := T.toGraph)
          (union_subset (subset_union_right.trans hD_sub) (subset_union_right.trans hE_sub) :
            T.c6 E.d E.c 0 ∪ M1 ⊆ D_end ∪ E_end) v
        rw [degInto_union hdisj_c6M, hd_c6, hd_M1] at hge
        have hle := (degInto_le_degree (D_end ∪ E_end) v).trans (hM1_deg4 v hvM).le; omega
  have hnS1 : T.nS = 1 := by
    have hpos := Fin.pos sq
    by_contra hne1
    have hgt1 : 1 < T.nS := by omega
    obtain ⟨s', hs'_ne⟩ : ∃ s' : Fin T.nS, s' ≠ sq := by
      by_cases h0 : sq.1 = 0
      · exact ⟨⟨1, hgt1⟩, fun e ↦ by have := congrArg Fin.val e; simp [h0] at this⟩
      · exact ⟨⟨0, by omega⟩, fun e ↦ h0 (congrArg Fin.val e).symm⟩
    have hm : (.inr s' : LRVertex T) ∈ D_end ∪ E_end := hDE_univ ▸ mem_univ _
    rw [hD_eq, hE_eq, show U₁ = T.c4 0 ∪ (T.pSet 0 ∪ T.c4 1) by simp [U₁, hchain0]] at hm
    have hnp : ∀ m, (.inr s' : LRVertex T) ∉ T.pSet m := fun m hm' ↦ by
      simp only [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at hm'
      split_ifs at hm' <;> simp at hm'
    simp only [M, M1, LRTemplate.c4_eq_union, LRTemplate.c6_eq_union,
      LRTemplate.singSet_eq_singleton, mem_union, mem_singleton,
      hnp, or_self, false_or] at hm
    exact hs'_ne (Sum.inr.inj hm)
  have hk_all_10 : ∀ i < 10, ∀ j < 10,
      ¬ ((i ≤ j + 1 ∧ j ≤ i + 1) ∨ (i = 0 ∧ (j = 5 ∨ j = 7)) ∨ (j = 0 ∧ (i = 5 ∨ i = 7))) →
      T.k22 i j = decide ((i, j) ∈ [(4, 8)] ∨ (j, i) ∈ [(4, 8)]) := by
    intro i hi j hj hcl
    by_cases he : (i = 4 ∧ j = 8) ∨ (i = 8 ∧ j = 4)
    · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa using hk48
      · simpa using (T.k22_symm 8 4).trans hk48
    · have hkf : T.k22 i j = false := by
        rcases (by omega :
          i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hT.k22_zero_at_zero hmax j).1
        · exact (T.k22Count_eq_zero_iff 1).1 hk1 j
        · exact (T.k22Count_eq_zero_iff 2).1 hkc2_0 j
        · exact (T.k22Count_eq_zero_iff 3).1 hk3 j
        · cases b : T.k22 4 j
          · rfl
          · exact absurd (hT.k22_unique hmax b hk48) (by omega)
        · exact ha5 ▸ (hT.k22_zero_at_a hmax j).1
        · exact (T.k22Count_eq_zero_iff 6).1 ((show T.a + 1 = 6 by omega) ▸ hM_k22_sp_0.1) j
        · exact hb7 ▸ (hT.k22_zero_at_b_of_ell_pos hmax hell_pos j).1
        · cases b : T.k22 8 j
          · rfl
          · exact absurd (hT.k22_unique hmax b ((T.k22_symm 8 4).trans hk48)) (by omega)
        · exact (T.k22Count_eq_zero_iff 9).1 (by simpa using hk9) j
      rw [hkf]; symm; rw [decide_eq_false_iff_not]; simp; omega
  have hsp_all_10 : ∀ (s : Fin T.nS) (i : ℕ), i < 10 →
      T.sp s i = decide ((((finCongr hnS1) s).1, i) ∈ [(0, 2), (0, 9)]) := fun s i hi ↦ by
    have hs_eq : s = sq := Fin.ext (by have := s.2; have := sq.2; omega)
    subst hs_eq
    have h0 : ((finCongr hnS1) s).1 = 0 := by have := ((finCongr hnS1) s).2; omega
    simp only [h0, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, true_and]
    by_cases h2 : i = 2
    · simp [h2, hsp_sq2]
    · by_cases h9 : i = 9
      · simp [h9, hsp_sq9]
      · simp [h2, h9, hsp_sq_other_p i hi h2 h9]
  have hi_all_10 : ∀ b : Bool, T.intr 3 = b → ∀ i < 10, T.intr i =
      decide (i ∈ if b then [0, 1, 2, 3, 5, 6, 7, 9] else [0, 2, 5, 7]) := by
    intro b hb i hi
    rcases (by omega :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases b <;>
      simp [hi0, hi1, hi2, hi6, hi9, hb, (show T.a - 1 = 4 by omega) ▸ hia1,
        ha5 ▸ hi_ab.1, hb7 ▸ hi_ab.2, (show T.b + 1 = 8 by omega) ▸ hib1]
  cases hi3_b : T.intr 3
  · refine IsClassifiedMax4.of_sporadic24 6 (by decide) ?_
    simp only [sporadicDeg24_eq_cases]
    exact T.iso_mkLRTemplate hnP10 ha5 hb7 (finCongr hnS1) (hi_all_10 false hi3_b)
      hk_all_10 hsp_all_10
      (fun s₁ s₂ hne ↦ by exfalso; exact hne (Fin.ext (by have := s₁.2; have := s₂.2; omega)))
  · refine IsClassifiedMax4.of_sporadic34 4 (by decide) ?_
    simp only [sporadicDeg34_eq_cases]
    exact T.iso_mkLRTemplate hnP10 ha5 hb7 (finCongr hnS1) (hi_all_10 true hi3_b)
      hk_all_10 hsp_all_10
      (fun s₁ s₂ hne ↦ by exfalso; exact hne (Fin.ext (by have := s₁.2; have := s₂.2; omega)))

include hmax in
private lemma lem_d_eq_l_layout3_mid_21 (hd : E.d = T.ell) (hb2 : T.b = T.a + 2)
    (hk_ab : T.k22 (T.a - 1) (T.b + 1) = true)
    (hi0 : T.intr 0 = true) (hia1 : T.intr (T.a - 1) = false) (hib1 : T.intr (T.b + 1) = false)
    (hi_ab : T.intr T.a = true ∧ T.intr T.b = true)
    (hdeg_U1 : ∀ x ∈ T.c4 0 ∪ E.chainClass 0, T.toGraph.degree x = 4)
    (hB0_cl : ∀ x ∈ E.chainClass 0,
      degInto T.toGraph ((T.c4 0 ∪ E.chainClass 0) ∪ E.chainClass 1) x = 4)
    (hM_zero : ∀ C ∈ colorPartition T.toGraph (E.q - T.ell),
      C ≠ T.c4 0 → C ≠ T.pSet (T.a + 1) → classDeg T.toGraph (T.pSet (T.a + 1)) C = some 0)
    (hAj_zero : ∀ C ∈ colorPartition T.toGraph (E.q - T.ell),
      C ≠ T.c4 0 → C ≠ T.pSet (T.a + 1) → C ≠ E.chainClass 0 →
      classDeg T.toGraph (T.c4 0) C = some 0)
    (hM_k22_sp_0 : T.k22Count (T.a + 1) = 0 ∧ T.spCount (T.a + 1) = 0)
    (hlp_2 : E.lp = 2) (ht1 : E.t = 1)
    (hr_end1 : 1 ≤ E.q - T.ell - 2 - (E.lp + E.t - 1))
    (hD_mem : E.twoD (T.pSet (T.a + 1)) (E.lp + E.t - 1) ∈
      colorPartition T.toGraph (E.q - T.ell - 2 - (E.lp + E.t - 1)))
    (hdeg_E : ∀ x ∈ E.twoE (T.c4 0) (E.lp + E.t - 1), T.toGraph.degree x = 4) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hell_pos, hlp_eq, hc_eq, ha_eq, _, _, _, hchain0, _, _⟩ := E.d_eq_ell_setup hd
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  set U₁ := T.c4 0 ∪ E.chainClass 0
  set M := T.pSet (T.a + 1)
  set j_last := E.lp + E.t - 1
  set D_end := E.twoD M j_last
  set E_end := E.twoE (T.c4 0) j_last
  have hK_pos : 0 < E.lp + E.t := by omega
  have ha7 : T.a = 7 := by omega
  have hb9 : T.b = 9 := by omega
  have hnP13 : T.nP = 13 := by omega
  have hc4 : E.c = 4 := by omega
  obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
  have hspec := E.ht1_spec sq hsq
  let M1 := T.pSet 3 ∪ T.singSet sq
  have hch1_c61 : E.chainClass 1 = T.c6 E.d E.c 1 := by
    simp [StandardEndData.chainClass_eq_ite, hlp_2]
  have hch2_c60 : E.chainClass 2 = T.c6 E.d E.c 0 := by
    simp [StandardEndData.chainClass_eq_ite, hlp_2]
  have hch3_M1 : E.chainClass 3 = M1 := by
    simp [StandardEndData.chainClass_eq_ite, hlp_2, show E.c - 1 = 3 by omega, hsq, M1]
  have hD_eq : D_end = M ∪ T.c6 E.d E.c 1 := by
    simp only [D_end, StandardEndData.twoD_eq_union, j_last]
    rw [show E.lp + E.t - 1 = 2 by omega]
    have hf : (Iic 2).filter (fun i ↦ i % 3 = 0) = {0} := by decide
    rw [hf, singleton_biUnion, hch1_c61]
  have hE_eq : E_end = U₁ ∪ (T.c6 E.d E.c 0 ∪ M1) := by
    simp only [E_end, StandardEndData.twoE_eq_union, j_last]
    rw [show E.lp + E.t - 1 = 2 by omega]
    have hf : (Iic 2).filter (fun i ↦ i % 3 ≠ 0) = {1, 2} := by decide
    rw [hf, biUnion_insert, singleton_biUnion, hch2_c60, hch3_M1]
  obtain ⟨_, hdeg_c61, hi1, hi11, hk1, hk5, hk11, _, _, _⟩ :=
    E.obs_degree_middle6 hmax (h := 1) (by omega) (by omega)
  simp only [show E.d - 1 - 1 = 1 by omega, show E.c + 1 = 5 by omega,
    show T.nP - 1 - 1 = 11 by omega] at hi1 hi11 hk1 hk5 hk11
  obtain ⟨_, _, hdeg_c60, hi2, hi12, hk2, hk4, hk12, _, _, _, h1B⟩ :=
    E.obs_degree_bottom6_t1 hmax (by omega) hsq
  simp only [show E.d - 1 = 2 by omega, hc4, show T.nP - 1 = 12 by omega]
    at hdeg_c60 hi2 hi12 hk2 hk4 hk12
  obtain ⟨y₂, hy₂⟩ := E.chainClass_nonempty (m := 2) (by omega)
  have h4_c60 :=
    (hdeg_E y₂ (hE_eq ▸ mem_union_right _ (mem_union_left _ (hch2_c60 ▸ hy₂)))).symm.trans
      (hdeg_c60 y₂ (by rw [← hc4, ← hch2_c60]; exact hy₂))
  have hsp_sq4_t : T.sp sq 4 = true := by
    cases b1 : T.intr 4 <;> cases b2 : T.sp sq 4 <;> simp [b1, b2] at h4_c60 ⊢
  have hi4 : T.intr 4 = true := by
    cases b1 : T.intr 4 <;> simp [b1, hsp_sq4_t] at h4_c60 ⊢
  obtain ⟨hdeg_M1, hi3, _, _, hsp_sq_o, _⟩ := h1B (hc4 ▸ hsp_sq4_t)
  simp only [show E.d - 1 = 2 by omega, hc4] at hdeg_M1 hi3 hsp_sq_o
  have hsp_sq2_t : T.sp sq 2 = true := by
    simpa [show E.d - 1 = 2 by omega, hc4, hsp_sq4_t] using hspec.2.2.2.2.2.2.1
  have hk3_12 : T.k22 3 12 = true := by
    simpa [show E.c - 1 = 3 by omega, show T.nP - 1 = 12 by omega, hc4, hsp_sq4_t] using
      hspec.2.2.2.2.1
  have hk6_10 : T.k22 6 10 = true := by simpa [ha7, hb9] using hk_ab
  obtain ⟨y₁, hy₁⟩ := E.chainClass_nonempty (m := 1) hK_pos
  have hD_deg : ∀ x ∈ D_end, T.toGraph.degree x = 2 + (T.intr 5).toNat := fun x hx ↦
    (degree_eq_of_mem_colorPartition hr_end1 hD_mem hx
      (hD_eq ▸ mem_union_right _ (hch1_c61 ▸ hy₁))).trans (by
      simpa [show E.c + 1 = 5 by omega] using hdeg_c61 y₁ (hch1_c61 ▸ hy₁))
  have hi8 : T.intr 8 = T.intr 5 := by
    obtain ⟨x8, hx8⟩ := T.pSet_nonempty (m := 8) (by omega)
    have hx8M : x8 ∈ M := by dsimp only [M]; rw [show T.a + 1 = 8 by omega]; exact hx8
    have hd8 := (hD_deg x8 (hD_eq ▸ mem_union_left _ hx8M)).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hx8)
    simp only [LRTemplate.pairDegVal_eq_sum] at hd8
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 8 + 1 < T.nP by omega, ↓reduceIte,
      show 8 ≠ T.a by omega, show 8 ≠ T.b by omega, or_self,
      (show T.a + 1 = 8 by omega) ▸ hM_k22_sp_0.1,
      (show T.a + 1 = 8 by omega) ▸ hM_k22_sp_0.2] at hd8
    cases b1 : T.intr 8 <;> cases b2 : T.intr 5 <;> simp [b1, b2] at hd8 ⊢
  have hDE_univ : D_end ∪ E_end = univ := by
    by_contra hne_u
    refine not_degInto_eq_degree_of_isLongRefinement hT.isLR
      ⟨y₁, mem_union_left _ (hD_eq ▸ mem_union_right _ (hch1_c61 ▸ hy₁))⟩ hne_u fun v hv ↦ ?_
    have hD_sub : M ∪ T.c6 E.d E.c 1 ⊆ D_end ∪ E_end := hD_eq ▸ subset_union_left
    have hE_sub : U₁ ∪ (T.c6 E.d E.c 0 ∪ M1) ⊆ D_end ∪ E_end := hE_eq ▸ subset_union_right
    rcases mem_union.1 hv with hvD | hvE
    · rw [hD_eq] at hvD
      rcases mem_union.1 hvD with hvM | hvc61
      · refine degInto_eq_degree_of_partition_zero_outside hvM fun C hC hnsub ↦
          hM_zero C hC
            (fun e ↦ hnsub (by
              rw [e]; exact subset_union_left.trans (subset_union_left.trans hE_sub)))
            (fun e ↦ hnsub (by rw [e]; exact subset_union_left.trans hD_sub))
      · refine degInto_eq_degree_of_adj_mem fun w hadj ↦ ?_
        have hmem := E.adj_mem_chainClass_neighbors hmax le_rfl (by omega)
          (hch1_c61 ▸ hvc61) hadj
        simp only [show 1 < E.lp + E.t by omega, ↓reduceIte] at hmem
        simp only [mem_union] at hmem
        rcases hmem with (hp | hc) | hn
        · exact mem_union_right _ (hE_eq ▸ mem_union_left _ (mem_union_right _ hp))
        · exact mem_union_left _ (hD_eq ▸ mem_union_right _ (hch1_c61 ▸ hc))
        · exact mem_union_right _ (hE_eq ▸ mem_union_right _ (mem_union_left _ (hch2_c60 ▸ hn)))
    · rw [hE_eq] at hvE
      simp only [U₁, mem_union] at hvE
      rcases hvE with (hvc | hvb) | (hvc60 | hvM)
      · exact degInto_eq_degree_of_partition_zero_outside hvc fun C hC hnsub ↦
          hAj_zero C hC
            (fun e ↦ hnsub (by
              rw [e]; exact subset_union_left.trans (subset_union_left.trans hE_sub)))
            (fun e ↦ hnsub (by rw [e]; exact subset_union_left.trans hD_sub))
            (fun e ↦ hnsub (by
              rw [e]; exact subset_union_right.trans (subset_union_left.trans hE_sub)))
      · have h4 := hB0_cl v hvb
        have hge := degInto_mono (G := T.toGraph)
          (union_subset (subset_union_left.trans hE_sub)
            (hch1_c61 ▸ subset_union_right.trans hD_sub) :
            U₁ ∪ E.chainClass 1 ⊆ D_end ∪ E_end) v
        have hle := degInto_le_degree (G := T.toGraph) (D_end ∪ E_end) v
        rw [hdeg_U1 v (mem_union_right _ hvb)] at hle ⊢; omega
      · refine degInto_eq_degree_of_adj_mem fun w hadj ↦ ?_
        have hmem := E.adj_mem_chainClass_neighbors hmax (by omega) (by omega)
          (hch2_c60 ▸ hvc60) hadj
        simp only [show 2 < E.lp + E.t by omega, ↓reduceIte] at hmem
        simp only [mem_union] at hmem
        rcases hmem with (hp | hc) | hn
        · exact mem_union_left _ (hD_eq ▸ mem_union_right _ (hch1_c61 ▸ hp))
        · exact mem_union_right _ (hE_eq ▸ mem_union_right _ (mem_union_left _ (hch2_c60 ▸ hc)))
        · exact mem_union_right _ (hE_eq ▸ mem_union_right _ (mem_union_right _ (hch3_M1 ▸ hn)))
      · have hd4 : degInto T.toGraph (T.c6 E.d E.c 0) v = 4 := by
          simpa [hc4, hsp_sq4_t] using
            (classDeg_eq_some_iff.1 hspec.2.2.2.2.2.2.2.2.2.1).2 v
              (by simpa [show E.c - 1 = 3 by omega, M1] using hvM)
        have hge := degInto_mono (G := T.toGraph)
          (subset_union_left.trans (subset_union_right.trans hE_sub) :
            T.c6 E.d E.c 0 ⊆ D_end ∪ E_end) v
        have hle := degInto_le_degree (G := T.toGraph) (D_end ∪ E_end) v
        rw [hdeg_M1 v (by simpa [show E.c - 1 = 3 by omega, M1] using hvM)] at hle ⊢; omega
  have hnS1 : T.nS = 1 := by
    have hpos := Fin.pos sq
    by_contra hne1
    have hgt1 : 1 < T.nS := by omega
    obtain ⟨s', hs'_ne⟩ : ∃ s' : Fin T.nS, s' ≠ sq := by
      by_cases h0 : sq.1 = 0
      · exact ⟨⟨1, hgt1⟩, fun e ↦ by have := congrArg Fin.val e; simp [h0] at this⟩
      · exact ⟨⟨0, by omega⟩, fun e ↦ h0 (congrArg Fin.val e).symm⟩
    have hm : (.inr s' : LRVertex T) ∈ D_end ∪ E_end := hDE_univ ▸ mem_univ _
    rw [hD_eq, hE_eq, show U₁ = T.c4 0 ∪ (T.pSet 0 ∪ T.c4 1) by simp [U₁, hchain0]] at hm
    have hnp : ∀ m, (.inr s' : LRVertex T) ∉ T.pSet m := fun m hm' ↦ by
      simp only [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at hm'
      split_ifs at hm' <;> simp at hm'
    simp only [M, M1, LRTemplate.c4_eq_union, LRTemplate.c6_eq_union,
      LRTemplate.singSet_eq_singleton, mem_union, mem_singleton,
      hnp, or_self, false_or] at hm
    exact hs'_ne (Sum.inr.inj hm)
  have hk_all_13 : ∀ i < 13, ∀ j < 13,
      ¬ ((i ≤ j + 1 ∧ j ≤ i + 1) ∨ (i = 0 ∧ (j = 7 ∨ j = 9)) ∨ (j = 0 ∧ (i = 7 ∨ i = 9))) →
      T.k22 i j = decide ((i, j) ∈ [(3, 12), (6, 10)] ∨ (j, i) ∈ [(3, 12), (6, 10)]) := by
    intro i hi j hj hcl
    by_cases he : (i = 3 ∧ j = 12) ∨ (i = 12 ∧ j = 3) ∨ (i = 6 ∧ j = 10) ∨ (i = 10 ∧ j = 6)
    · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa using hk3_12
      · simpa using (T.k22_symm 12 3).trans hk3_12
      · simpa using hk6_10
      · simpa using (T.k22_symm 10 6).trans hk6_10
    · have hkf : T.k22 i j = false := by
        rcases (by omega :
          i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
          i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hT.k22_zero_at_zero hmax j).1
        · exact (T.k22Count_eq_zero_iff 1).1 hk1 j
        · exact (T.k22Count_eq_zero_iff 2).1 hk2 j
        · cases b : T.k22 3 j
          · rfl
          · exact absurd (hT.k22_unique hmax b hk3_12) (by omega)
        · exact (T.k22Count_eq_zero_iff 4).1 hk4 j
        · exact (T.k22Count_eq_zero_iff 5).1 hk5 j
        · cases b : T.k22 6 j
          · rfl
          · exact absurd (hT.k22_unique hmax b hk6_10) (by omega)
        · exact ha7 ▸ (hT.k22_zero_at_a hmax j).1
        · exact (T.k22Count_eq_zero_iff 8).1 ((show T.a + 1 = 8 by omega) ▸ hM_k22_sp_0.1) j
        · exact hb9 ▸ (hT.k22_zero_at_b_of_ell_pos hmax hell_pos j).1
        · cases b : T.k22 10 j
          · rfl
          · exact absurd (hT.k22_unique hmax b ((T.k22_symm 10 6).trans hk6_10)) (by omega)
        · exact (T.k22Count_eq_zero_iff 11).1 hk11 j
        · cases b : T.k22 12 j
          · rfl
          · exact absurd (hT.k22_unique hmax b ((T.k22_symm 12 3).trans hk3_12)) (by omega)
      rw [hkf]; symm; rw [decide_eq_false_iff_not]; simp; omega
  have hsp_all_13 : ∀ (s : Fin T.nS) (i : ℕ), i < 13 →
      T.sp s i = decide ((((finCongr hnS1) s).1, i) ∈ [(0, 2), (0, 4)]) := fun s i hi ↦ by
    have hs_eq : s = sq := Fin.ext (by have := s.2; have := sq.2; omega)
    subst hs_eq
    have h0 : ((finCongr hnS1) s).1 = 0 := by have := ((finCongr hnS1) s).2; omega
    simp only [h0, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, true_and]
    by_cases h2 : i = 2
    · simp [h2, hsp_sq2_t]
    · by_cases h4 : i = 4
      · simp [h4, hsp_sq4_t]
      · simp [h2, h4, hsp_sq_o i h2 h4]
  have hi_all_13 : ∀ b : Bool, T.intr 5 = b → ∀ i < 13, T.intr i =
      decide (i ∈ if b then [0, 1, 2, 4, 5, 7, 8, 9, 11, 12] else [0, 2, 4, 7, 9, 12]) := by
    intro b hb i hi
    rcases (by omega :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases b <;>
      simp [hi0, hi1, hi2, hi3, hi4, hi8, hi11, hi12, hb, (show T.a - 1 = 6 by omega) ▸ hia1,
        ha7 ▸ hi_ab.1, hb9 ▸ hi_ab.2, (show T.b + 1 = 10 by omega) ▸ hib1]
  cases hi5_b : T.intr 5
  · refine IsClassifiedMax4.of_sporadic24 7 (by decide) ?_
    simp only [sporadicDeg24_eq_cases]
    exact T.iso_mkLRTemplate hnP13 ha7 hb9 (finCongr hnS1) (hi_all_13 false hi5_b)
      hk_all_13 hsp_all_13
      (fun s₁ s₂ hne ↦ by exfalso; exact hne (Fin.ext (by have := s₁.2; have := s₂.2; omega)))
  · refine IsClassifiedMax4.of_sporadic34 5 (by decide) ?_
    simp only [sporadicDeg34_eq_cases]
    exact T.iso_mkLRTemplate hnP13 ha7 hb9 (finCongr hnS1) (hi_all_13 true hi5_b)
      hk_all_13 hsp_all_13
      (fun s₁ s₂ hne ↦ by exfalso; exact hne (Fin.ext (by have := s₁.2; have := s₂.2; omega)))

include hmax in
private lemma lem_layout3_mid_M_k22_sp_0 (hd : E.d = T.ell) (hb2 : T.b = T.a + 2)
    (hchain_mem_j0 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph (E.q - T.ell))
    (hc4_ne_ch : ∀ k ≤ E.lp + E.t, T.c4 0 ≠ E.chainClass k)
    (hM_ne_ch : ∀ k ≤ E.lp + E.t, T.pSet (T.a + 1) ≠ E.chainClass k)
    (hM_zero : ∀ C ∈ colorPartition T.toGraph (E.q - T.ell),
      C ≠ T.c4 0 → C ≠ T.pSet (T.a + 1) → classDeg T.toGraph (T.pSet (T.a + 1)) C = some 0) :
    T.k22Count (T.a + 1) = 0 ∧ T.spCount (T.a + 1) = 0 := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt; have hEt := E.ht
  obtain ⟨_, hlp_eq, hc_eq, ha_eq, _, _, _, _, _, hπ_j0⟩ := E.d_eq_ell_setup hd
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let j₀ := E.q - T.ell
  have hsp0 : T.spCount (T.a + 1) = 0 := (T.spCount_eq_zero_iff _).2 fun s ↦ by
    by_cases hsq : E.singQ = some s
    · have g0 := hM_zero (T.pSet (E.c - 1) ∪ T.singSet s)
        (by rw [hπ_j0]; exact mem_union_right _ (by simp [StandardEndData.mt_eq_cases, hsq]))
        (pSet_union_singSet_ne_c4 T (by omega) (by omega) (by omega) (by omega) _)
        (fun e ↦ by have hc := congrArg Finset.card e; rw [card_union_of_disjoint
          (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega), T.card_singSet,
          T.card_pSet (by omega)] at hc; omega)
      obtain ⟨xm, hxm⟩ := T.pSet_nonempty (m := T.a + 1) (by omega)
      have z := (classDeg_eq_some_iff.1 g0).2 xm hxm
      rw [degInto_union (T.pSet_disjoint_singSet _ _),
        (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (by omega) s).1).2 xm hxm] at z
      cases b : T.sp s (T.a + 1) <;> simp [b] at z ⊢
    · have hs_j0 : T.singSet s ∈ colorPartition T.toGraph j₀ := by
        rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
          mem_union_left _ <| mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hsq⟩, rfl⟩
      have g0 := hM_zero (T.singSet s) hs_j0
        (fun e ↦ by have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
                    simp only [LRTemplate.c4_eq_union] at hc
                    rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
                      T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega)
        (fun e ↦ by have hc := congrArg Finset.card e
                    rw [T.card_singSet, T.card_pSet (by omega)] at hc; omega)
      obtain ⟨xm, hxm⟩ := T.pSet_nonempty (m := T.a + 1) (by omega)
      have z := (classDeg_eq_some_iff.1 g0).2 xm hxm
      rw [(classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (by omega) s).1).2 xm hxm]
        at z
      cases b : T.sp s (T.a + 1) <;> simp [b] at z ⊢
  have hk0 : T.k22Count (T.a + 1) = 0 := (T.k22Count_eq_zero_iff _).2 fun j ↦ by
    by_cases hj : j < T.nP
    · by_cases hcl : (T.a + 1 ≤ j + 1 ∧ j ≤ T.a + 1 + 1) ∨
          (T.a + 1 = 0 ∧ (j = T.a ∨ j = T.b)) ∨ (j = 0 ∧ (T.a + 1 = T.a ∨ T.a + 1 = T.b))
      · exact T.k22_clean (T.a + 1) j hcl
      · obtain ⟨xm, hxm⟩ := T.pSet_nonempty (m := T.a + 1) (by omega)
        by_cases hj0 : j = 0
        · subst hj0; exact (hT.k22_zero_at_zero hmax (T.a + 1)).2
        · by_cases hj_c : j = E.c - 1 ∧ E.t = 1
          · obtain ⟨sq, hsq⟩ := E.hsingQ.2 hj_c.2
            have g0 := hM_zero (T.pSet (E.c - 1) ∪ T.singSet sq)
              (by rw [hπ_j0]; exact mem_union_right _ (by simp [StandardEndData.mt_eq_cases, hsq]))
              (pSet_union_singSet_ne_c4 T (by omega) (by omega) (by omega) (by omega) _)
              (fun e ↦ by have hc := congrArg Finset.card e; rw [card_union_of_disjoint
                (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega), T.card_singSet,
                T.card_pSet (by omega)] at hc; omega)
            have z := (classDeg_eq_some_iff.1 g0).2 xm hxm
            rw [degInto_union (T.pSet_disjoint_singSet _ _), ← hj_c.1,
              (classDeg_eq_some_iff.1 (T.classDeg_pSet_k22 ha2 hab (by omega) hj
                (by omega) (by omega) (by omega))).2 xm hxm] at z
            cases b : T.k22 (T.a + 1) j <;> simp [b] at z ⊢
          · have hex : ∃ k ≤ E.lp, T.pSet j ⊆ E.chainClass k := by
              by_cases h1 : j < E.d
              · refine ⟨E.lp - (E.d - 1 - j), by omega, ?_⟩
                simp only [StandardEndData.chainClass_eq_ite, show E.lp - (E.d - 1 - j) ≤
                  E.lp by omega,
                  ↓reduceIte, show E.lp - (E.lp - (E.d - 1 - j)) = E.d - 1 - j by omega,
                  LRTemplate.c6_eq_union, show E.d - 1 - (E.d - 1 - j) = j by omega]
                exact subset_union_left
              · by_cases h2 : j < T.a
                · refine ⟨E.lp - (j - E.c), by omega, ?_⟩
                  simp only [StandardEndData.chainClass_eq_ite, show E.lp - (j - E.c) ≤
                    E.lp by omega,
                    ↓reduceIte, show E.lp - (E.lp - (j - E.c)) = j - E.c by omega,
                    LRTemplate.c6_eq_union, show E.c + (j - E.c) = j by omega]
                  exact subset_union_left.trans subset_union_right
                · refine ⟨E.lp - (T.nP - 1 - j), by omega, ?_⟩
                  simp only [StandardEndData.chainClass_eq_ite,
                    show E.lp - (T.nP - 1 - j) ≤ E.lp by omega, ↓reduceIte,
                    show E.lp - (E.lp - (T.nP - 1 - j)) = T.nP - 1 - j by omega,
                    LRTemplate.c6_eq_union, show T.nP - 1 - (T.nP - 1 - j) = j by omega]
                  exact subset_union_right.trans subset_union_right
            obtain ⟨k, hk, hsub⟩ := hex
            have g0 := hM_zero (E.chainClass k) (hchain_mem_j0 k (by omega))
              (hc4_ne_ch k (by omega)).symm (hM_ne_ch k (by omega)).symm
            have hle := degInto_mono (G := T.toGraph) hsub xm
            rw [(classDeg_eq_some_iff.1 g0).2 xm hxm,
              (classDeg_eq_some_iff.1 (T.classDeg_pSet_k22 ha2 hab (by omega) hj
                (by omega) (by omega) (by omega))).2 xm hxm] at hle
            cases b : T.k22 (T.a + 1) j <;> simp [b] at hle ⊢
    · simp [LRTemplate.k22_eq_dite, hj]
  exact ⟨hk0, hsp0⟩

include hmax in
/-- **Lemma 5.8, Layout 3 (`b = a + 2`)** (`main.tex:1234-1241`): when `E.d = T.ell`,
`T.b = T.a + 2`, and Layout 3 holds, `T.toGraph` is isomorphic to `sporadicDeg34 3`,
`sporadicDeg24 5`, `sporadicDeg24 6`, `sporadicDeg34 4`, `sporadicDeg24 7`, or
`sporadicDeg34 5`. -/
theorem StandardEndData.lem_d_eq_l_layout3_mid (hd : E.d = T.ell) (hb2 : T.b = T.a + 2)
    (hsp_B₀ : IsSplitPair T.toGraph (E.q - T.ell) (T.c4 0) (E.chainClass 0))
    (hK_pos : 0 < E.lp + E.t) (ha3 : 3 ≤ T.a)
    (hk_ab : T.k22 (T.a - 1) (T.b + 1) = true)
    (hi0 : T.intr 0 = true) (hia1 : T.intr (T.a - 1) = false)
    (hib1 : T.intr (T.b + 1) = false)
    (hspc0 : T.spCount 0 = 0) (hspca1 : T.spCount (T.a - 1) = 0)
    (hsp_b1_singAtQ : ∀ s : Fin T.nS, E.singQ ≠ some s → T.sp s (T.b + 1) = false)
    (hsp_sq2_f : T.ell = 1 → E.t = 1 → ∀ sq, E.singQ = some sq → T.sp sq 2 = false)
    (hdeg_B0 : ∀ x ∈ E.chainClass 0, T.toGraph.degree x = 4) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hell_pos, hlp_eq, hc_eq, ha_eq, hj0_eq, hj0_ge1, hj0_lt, hchain0, _, hπ_j0⟩ :=
    E.d_eq_ell_setup hd
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let j₀ := E.q - T.ell
  let U₁ := T.c4 0 ∪ E.chainClass 0
  let M := T.pSet (T.a + 1)
  obtain ⟨hj0_ge2, hdeg_U1, hstep1, gB0_U1, gB0_ch1, gc4_ch1, hB0_cl, hB0_zero⟩ :=
    E.layout3_base_degs hmax hd hsp_B₀ hK_pos ha3 hk_ab hi0 hia1 hib1 hsp_sq2_f hdeg_B0
  have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by omega
  have hj1_add : (j₀ - 1) + 1 = j₀ := by omega
  obtain ⟨_, _, hdisj_c4B, hCr_j1, hπ_j1⟩ :=
    splitClass_eq_union_of_isSplitPair hT.isLR hj1_lt (by simpa [hj1_add] using hsp_B₀)
  rw [Nat.add_sub_cancel, hj1_add] at hπ_j1
  have hchain_mem_j0 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph j₀ := by
    intro k hk; rw [hπ_j0]
    by_cases hkl : k ≤ E.lp
    · exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨k, mem_Iic.2 hkl, rfl⟩
    · obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
      have hke : k = E.lp + 1 := by have := E.ht; omega
      subst hke; exact mem_union_right _ (by
        simp [StandardEndData.chainClass_eq_ite, StandardEndData.mt_eq_cases,
          show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq])
  have hM_mem_j0 : M ∈ colorPartition T.toGraph j₀ := by
    rw [hπ_j0]; exact mem_union_left _ <| mem_union_right _ <| by simp [hb2, M]
  have hM_ne_c4 : M ≠ T.c4 0 := fun e ↦ by
    have hc := congrArg Finset.card e; rw [T.card_pSet (by omega)] at hc
    simp only [LRTemplate.c4_eq_union] at hc
    rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
      T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega
  have hM_ne_ch : ∀ k ≤ E.lp + E.t, M ≠ E.chainClass k := fun k hk e ↦ by
    have hc := congrArg Finset.card e
    rw [T.card_pSet (by omega), E.chainClass_card hk] at hc; split_ifs at hc <;> omega
  have hc4_ne_ch : ∀ k ≤ E.lp + E.t, T.c4 0 ≠ E.chainClass k := fun k hk e ↦ by
    have hc := congrArg Finset.card e
    rw [E.chainClass_card hk] at hc; simp only [LRTemplate.c4_eq_union] at hc
    rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
      T.card_pSet (by omega), T.card_pSet (by omega)] at hc; split_ifs at hc <;> omega
  have hM_mem_j1 : M ∈ colorPartition T.toGraph (j₀ - 1) := by
    rw [hπ_j1]
    exact mem_insert_of_mem (mem_erase.2 ⟨hM_ne_ch 0 (Nat.zero_le _),
      mem_erase.2 ⟨hM_ne_c4, hM_mem_j0⟩⟩)
  have hch1_mem_j1 : E.chainClass 1 ∈ colorPartition T.toGraph (j₀ - 1) := by
    rw [hπ_j1]
    exact mem_insert_of_mem (mem_erase.2 ⟨(fun e ↦ by
        have := E.chainClass_inj hK_pos (Nat.zero_le _) e; omega),
      mem_erase.2 ⟨(hc4_ne_ch 1 hK_pos).symm, hchain_mem_j0 1 hK_pos⟩⟩)
  have gc4_M : classDeg T.toGraph (T.c4 0) M = some 1 :=
    classDeg_union_left
      (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl rfl))
      (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr (by omega)))
  have gM_c4 : classDeg T.toGraph M (T.c4 0) = some 2 :=
    classDeg_union_right (T.pSet_disjoint (by omega))
      (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr rfl))
      (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl (by omega)))
  have hM_ne_U1 : M ≠ U₁ := fun e ↦ by
    have hc := congrArg Finset.card e
    rw [T.card_pSet (by omega), card_union_of_disjoint hdisj_c4B,
      E.chainClass_card (Nat.zero_le _)] at hc; simp at hc
  have gB0_M : classDeg T.toGraph (E.chainClass 0) M = some 0 :=
    hB0_zero M hM_mem_j1 hM_ne_U1 (hM_ne_ch 1 hK_pos)
  have hCr_j1' : splitClass hT.isLR (j₀ - 1) hj1_lt = T.c4 0 ∪ E.chainClass 0 := by
    convert hCr_j1 using 2; omega
  have hsub_j1 : T.c4 0 ⊆ splitClass hT.isLR (j₀ - 1) hj1_lt ∧
      E.chainClass 0 ⊆ splitClass hT.isLR (j₀ - 1) hj1_lt := by
    rw [hCr_j1']; exact ⟨subset_union_left, subset_union_right⟩
  have hu_M := isUnbalancedWrt_of_subsets hsub_j1.1 hsub_j1.2 gc4_M gB0_M (by decide)
  have hu_ch1 := isUnbalancedWrt_of_subsets hsub_j1.1 hsub_j1.2 gc4_ch1 gB0_ch1 (by decide)
  obtain ⟨hsp_j1, hCr_j2, hπ_j2⟩ := isSplitPair_of_two_unbalanced hT.isLR
    (by omega : 0 < j₀ - 1) hj1_lt hM_mem_j1 hch1_mem_j1 (hM_ne_ch 1 hK_pos) hu_M hu_ch1
  -- No singleton attaches to `P_a` or `P_b` (`not_three_unbalanced` at `j₀ - 1` +
  -- `mt_non_singleton_zero`):
  have hsp_ab_0 : T.spCount T.a = 0 ∧ T.spCount T.b = 0 := by
    have f : ∀ s : Fin T.nS, T.sp s T.a = false ∧ T.sp s T.b = false := fun s ↦ by
      by_cases hsq : E.singQ = some s
      · have hc4_q1 : T.c4 0 ∈ colorPartition T.toGraph (E.q - 1) := by
          rw [E.partition_q_pred]
          exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
            mem_union_right _ <| mem_image.2 ⟨0, mem_range.2 hell_pos, rfl⟩
        have hcard4 : 2 ≤ (T.c4 0).card := by
          simp only [LRTemplate.c4_eq_union]
          rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
            T.card_pSet (by omega), T.card_pSet (by omega)]; decide
        have g0 := (E.mt_non_singleton_zero hmax hsq hc4_q1 hcard4
          (pSet_union_singSet_ne_c4 T (by omega) (by omega) (by omega) (by omega) _).symm
          (fun e ↦ by have hc := congrArg Finset.card e
                      have : (T.c6 E.d E.c 0).card = 6 := by
                        simp only [LRTemplate.c6_eq_union]
                        rw [card_union_of_disjoint (disjoint_union_right.2
                            ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩),
                          card_union_of_disjoint (T.pSet_disjoint (by omega)),
                          T.card_pSet (by omega), T.card_pSet (by omega),
                          T.card_pSet (by omega)]
                      rw [this] at hc; simp only [LRTemplate.c4_eq_union] at hc
                      rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
                        T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega)).2
        have fa : ∀ u, (u = T.a ∨ u = T.b) → T.sp s u = false := fun u hu ↦ by
          obtain ⟨xu, hxu⟩ := T.pSet_nonempty (m := u) (by omega)
          have hxu_c4 : xu ∈ T.c4 0 :=
            hu.elim (fun e ↦ mem_union_left _ (e ▸ hxu)) (fun e ↦ mem_union_right _ (e ▸ hxu))
          have z := (classDeg_eq_some_iff.1 g0).2 xu hxu_c4
          rw [degInto_union (T.pSet_disjoint_singSet _ _),
            (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (by omega) s).1).2 xu hxu]
            at z
          cases b : T.sp s u <;> simp [b] at z ⊢
        exact ⟨fa T.a (Or.inl rfl), fa T.b (Or.inr rfl)⟩
      · have hs_j1 : T.singSet s ∈ colorPartition T.toGraph (j₀ - 1) := by
          rw [hπ_j1]
          refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
          · have hc := congrArg Finset.card e
            rw [T.card_singSet, E.chainClass_card (Nat.zero_le _)] at hc; simp at hc
          · have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
            simp only [LRTemplate.c4_eq_union] at hc
            rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
              T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega
          · rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
              mem_union_left _ <| mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hsq⟩, rfl⟩
        have hbal_c4 : IsBalancedWrt T.toGraph (T.c4 0) (T.singSet s) :=
          isBalancedWrt_of_mem_succ (by simpa [hj1_add] using hsp_B₀.mem_left) hs_j1
        obtain ⟨_, ds, fds⟩ := isBalancedWrt_iff.1 hbal_c4
        have gB0_s := hB0_zero (T.singSet s) hs_j1
          (fun e ↦ by have hc := congrArg Finset.card e; rw [T.card_singSet,
            card_union_of_disjoint hdisj_c4B, E.chainClass_card (Nat.zero_le _)] at hc; simp at hc)
          (fun e ↦ by have hc := congrArg Finset.card e; rw [T.card_singSet,
            E.chainClass_card hK_pos] at hc; split_ifs at hc <;> omega)
        have hds0 : ds = 0 := by
          by_contra hnz
          exact not_three_unbalanced hT.isLR (by omega) hj1_lt hM_mem_j1 hch1_mem_j1 hs_j1
            (hM_ne_ch 1 hK_pos)
            (fun e ↦ by have hc := congrArg Finset.card e
                        rw [T.card_pSet (by omega), T.card_singSet] at hc; omega)
            (fun e ↦ by have hc := congrArg Finset.card e
                        rw [E.chainClass_card hK_pos,
                          T.card_singSet] at hc; split_ifs at hc <;> omega)
            hu_M hu_ch1
            (isUnbalancedWrt_of_subsets hsub_j1.1 hsub_j1.2
              (classDeg_eq_some_iff.2 ⟨nonempty_of_mem_colorPartition hsp_B₀.mem_left,
                fds⟩) gB0_s hnz)
        obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := T.a) (by omega)
        obtain ⟨xb, hxb⟩ := T.pSet_nonempty (m := T.b) (by omega)
        have ea := ((fds xa (mem_union_left _ hxa)).trans hds0).symm.trans
          ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (by omega) s).1).2 xa hxa)
        have eb := ((fds xb (mem_union_right _ hxb)).trans hds0).symm.trans
          ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (by omega) s).1).2 xb hxb)
        exact ⟨by cases b : T.sp s T.a <;> simp [b] at ea ⊢,
          by cases b : T.sp s T.b <;> simp [b] at eb ⊢⟩
    exact ⟨(T.spCount_eq_zero_iff _).2 (fun s ↦ (f s).1),
      (T.spCount_eq_zero_iff _).2 (fun s ↦ (f s).2)⟩
  have hi_ab : T.intr T.a = true ∧ T.intr T.b = true := by
    have f : ∀ u, (u = T.a ∨ u = T.b) → T.intr u = true := fun u hu ↦ by
      obtain ⟨xu, hxu⟩ := T.pSet_nonempty (m := u) (by omega)
      have hxu_c4 : xu ∈ T.c4 0 :=
        hu.elim (fun e ↦ mem_union_left _ (e ▸ hxu)) (fun e ↦ mem_union_right _ (e ▸ hxu))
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
  -- Dispatch `E.lp = 0` (`T.ell = 1, E.t = 1`) vs `1 ≤ E.lp` (`T.ell ≥ 2`):
  by_cases hlp0 : E.lp = 0
  · exact E.lem_d_eq_l_layout3_mid_lp0 hmax hd hb2 hsp_B₀ hlp0 (by have := E.ht; omega) hk_ab hi0
      hia1 hib1 hspc0 hspca1 hsp_b1_singAtQ hsp_sq2_f hdeg_U1 hB0_zero hsp_ab_0 hi_ab hsp_j1
  · have hlp1 : 1 ≤ E.lp := by omega
    have hU1_mem_j1 : U₁ ∈ colorPartition T.toGraph (j₀ - 1) := by
      rw [hπ_j1]; exact mem_insert_self _ _
    have hD0_ne_univ : M ∪ E.chainClass 1 ≠ univ := fun e ↦ by
      obtain ⟨x₀, hx₀⟩ := E.chainClass_nonempty (m := 0) (Nat.zero_le _)
      have hm : x₀ ∈ M ∪ E.chainClass 1 := e ▸ mem_univ x₀
      rcases mem_union.1 hm with hM | h1
      · exact Finset.disjoint_left.1
          (disjoint_of_mem_colorPartition hU1_mem_j1 hM_mem_j1 hM_ne_U1.symm)
          (mem_union_right _ hx₀) hM
      · exact Finset.disjoint_left.1
          (disjoint_of_mem_colorPartition hsp_B₀.mem_right (hchain_mem_j0 1 hK_pos) (fun eq ↦ by
            have := E.chainClass_inj (Nat.zero_le _) hK_pos eq; omega)) hx₀ h1
    obtain ⟨hj1_ge2, _, hsame_D0⟩ : 2 ≤ j₀ - 1 ∧ M ∪ E.chainClass 1 ≠ univ ∧
        ∀ x ∈ M ∪ E.chainClass 1, ∀ y ∈ M ∪ E.chainClass 1,
          T.toGraph.degree x = T.toGraph.degree y := by
      rcases isSplitPair_dichotomy hT.isLR (by omega)
          (by omega : j₀ - 1 < Fintype.card (LRVertex T)) hsp_j1 with
        ⟨_, huniv, _⟩ | h
      · exact absurd huniv hD0_ne_univ
      · exact h
    -- Prove `hM_zero`: `M = P_{a+1}` has `0` edges to every class in `colorPartition j₀ \ {c4 0,
    -- M}`!
    have hM_zero : ∀ C ∈ colorPartition T.toGraph j₀,
        C ≠ T.c4 0 → C ≠ M → classDeg T.toGraph M C = some 0 := by
      -- First prove `T.spCount (T.a + 1) = 0`:
      have hsp_M_singAtQ : ∀ s : Fin T.nS, E.singQ ≠ some s → T.sp s (T.a + 1) = false := by
        intro s hsq_ne
        by_cases hK1 : E.lp + E.t = 1
        · have ht0 : E.t = 0 := by omega
          have hch1_c60 : E.chainClass 1 = T.c6 E.d E.c 0 := by
            simp [StandardEndData.chainClass_eq_ite, show E.lp = 1 by omega]
          obtain ⟨y₀, hy₀⟩ := E.chainClass_nonempty (m := 1) hK_pos
          have hy0_deg2 := (E.obs_degree_bottom6_t0 hmax (by omega) ht0).2.1 y₀ (hch1_c60 ▸ hy₀)
          obtain ⟨xm, hxm⟩ := T.pSet_nonempty (m := T.a + 1) (by omega)
          have hdm2 :=
            (hsame_D0 xm (mem_union_left _ hxm) y₀ (mem_union_right _ hy₀)).trans hy0_deg2
          have hd_eq := hdm2.symm.trans (T.degree_of_mem_pSet ha2 hab hb (by omega) hxm)
          simp only [LRTemplate.pairDegVal_eq_sum] at hd_eq
          simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show T.a + 1 + 1 < T.nP by omega,
            ↓reduceIte,
            show T.a + 1 ≠ T.a by omega, show T.a + 1 ≠ T.b by omega, or_self] at hd_eq
          exact (T.spCount_eq_zero_iff _).1 (by omega) s
        · have hK2 : 2 ≤ E.lp + E.t := by omega
          cases b : T.sp s (T.a + 1)
          · rfl
          · exfalso
            have hj2_lt : (j₀ - 2) + 1 < Fintype.card (LRVertex T) := by omega
            have hCr_j2' : splitClass hT.isLR (j₀ - 2) hj2_lt = M ∪ E.chainClass 1 := by
              convert hCr_j2 using 2
            have hU1_j2 : U₁ ∈ colorPartition T.toGraph (j₀ - 2) := by
              rw [show j₀ - 2 = j₀ - 1 - 1 by rfl, hπ_j2]
              exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
                have hc := congrArg Finset.card e
                rw [card_union_of_disjoint hdisj_c4B, E.chainClass_card (Nat.zero_le _),
                  E.chainClass_card hK_pos] at hc
                simp only [LRTemplate.c4_eq_union] at hc
                rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
                  T.card_pSet (by omega), T.card_pSet (by omega)] at hc
                split_ifs at hc <;> omega,
                mem_erase.2 ⟨hM_ne_U1.symm, hU1_mem_j1⟩⟩)
            have hch2_j2 : E.chainClass 2 ∈ colorPartition T.toGraph (j₀ - 2) := by
              rw [show j₀ - 2 = j₀ - 1 - 1 by rfl, hπ_j2]
              exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
                have := E.chainClass_inj hK2 hK_pos e; omega,
                mem_erase.2 ⟨(hM_ne_ch 2 hK2).symm, by
                  rw [hπ_j1]; exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
                    have := E.chainClass_inj hK2 (Nat.zero_le _) e; omega,
                    mem_erase.2 ⟨(hc4_ne_ch 2 hK2).symm, hchain_mem_j0 2 hK2⟩⟩)⟩⟩)
            have hs_j2 : T.singSet s ∈ colorPartition T.toGraph (j₀ - 2) := by
              rw [show j₀ - 2 = j₀ - 1 - 1 by rfl, hπ_j2]
              refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
              · have hc := congrArg Finset.card e
                rw [T.card_singSet, E.chainClass_card hK_pos] at hc; split_ifs at hc <;> omega
              · have hc := congrArg Finset.card e
                rw [T.card_singSet, T.card_pSet (by omega)] at hc; omega
              · rw [hπ_j1]
                refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, ?_⟩⟩)
                · have hc := congrArg Finset.card e
                  rw [T.card_singSet, E.chainClass_card (Nat.zero_le _)] at hc; simp at hc
                · have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
                  simp only [LRTemplate.c4_eq_union] at hc
                  rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
                    T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega
                · rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
                    mem_union_left _ <| mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hsq_ne⟩, rfl⟩
            have gM_U1 : classDeg T.toGraph M U₁ = some 2 := by
              simpa using classDeg_union_right hdisj_c4B gM_c4
                (classDeg_symm_zero (T.pSet_nonempty (by omega)) gB0_M)
            have gch1_U1 : classDeg T.toGraph (E.chainClass 1) U₁ = some 1 := by
              have g1_B0 : classDeg T.toGraph (E.chainClass 1) (E.chainClass 0) = some 1 := by
                have := (E.chainClass_consec hmax (m := 0) hK_pos).2
                simpa [show 0 < E.lp by omega, hstep1] using this
              have g1_c4 : classDeg T.toGraph (E.chainClass 1) (T.c4 0) = some 0 :=
                classDeg_symm_zero (E.chainClass_nonempty hK_pos) gc4_ch1
              simpa using classDeg_union_right hdisj_c4B g1_c4 g1_B0
            have gM_ch2 : classDeg T.toGraph M (E.chainClass 2) = some 0 := by
              by_cases h2lp : 2 ≤ E.lp
              · exact (E.chainClass_other_zero hmax hj0_eq.symm.le hchain_mem_j0 (by omega) h2lp
                  hM_mem_j0 (hM_ne_ch 1 hK_pos) (hM_ne_ch 2 hK2)
                  (fun h3 ↦ hM_ne_ch 3 h3)).2
              · have ht1 : E.t = 1 := by have := E.ht; omega
                obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
                have h2eq : E.chainClass 2 = T.pSet (E.c - 1) ∪ T.singSet sq := by
                  simp [StandardEndData.chainClass_eq_ite, h2lp, hsq]
                rw [h2eq]
                have hM_q1 : M ∈ colorPartition T.toGraph (E.q - 1) := by
                  rw [E.partition_q_pred]
                  exact mem_union_left _ <| mem_union_right _ <|
                    mem_image.2 ⟨T.a + 1, mem_filter.2 ⟨mem_range.2 (by omega),
                      Or.inr (by omega)⟩, rfl⟩
                exact (E.mt_non_singleton_zero hmax hsq hM_q1 (by rw [T.card_pSet (by omega)])
                  (fun e ↦ by have hc := congrArg Finset.card e; rw [T.card_pSet (by omega),
                    card_union_of_disjoint (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega),
                    T.card_singSet] at hc; omega)
                  (fun e ↦ by have hc := congrArg Finset.card e
                              have : (T.c6 E.d E.c 0).card = 6 := by
                                simp only [LRTemplate.c6_eq_union]
                                rw [card_union_of_disjoint (disjoint_union_right.2
                                    ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩),
                                  card_union_of_disjoint (T.pSet_disjoint (by omega)),
                                  T.card_pSet (by omega), T.card_pSet (by omega),
                                  T.card_pSet (by omega)]
                              rw [T.card_pSet (by omega), this] at hc; omega)).2
            have gch1_ch2 := (E.chainClass_consec hmax (m := 1) hK2).1
            have gch1_s : classDeg T.toGraph (E.chainClass 1) (T.singSet s) = some 0 := by
              have hs_j0 : T.singSet s ∈ colorPartition T.toGraph j₀ := by
                rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
                  mem_union_left _ <| mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hsq_ne⟩, rfl⟩
              have hns : ∀ k ≤ E.lp + E.t, T.singSet s ≠ E.chainClass k := fun k hk e ↦ by
                have hc := congrArg Finset.card e
                rw [T.card_singSet, E.chainClass_card hk] at hc; split_ifs at hc <;> omega
              exact (E.chainClass_other_zero hmax hj0_eq.symm.le hchain_mem_j0 le_rfl hlp1 hs_j0
                (hns 0 (Nat.zero_le _)) (hns 1 hK_pos) (fun h2 ↦ hns 2 h2)).1
            have gM_s : classDeg T.toGraph M (T.singSet s) = some 1 := by
              simpa [b] using (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s).1
            have hsub_j2 : M ⊆ splitClass hT.isLR (j₀ - 2) hj2_lt ∧
                E.chainClass 1 ⊆ splitClass hT.isLR (j₀ - 2) hj2_lt := by
              rw [hCr_j2']; exact ⟨subset_union_left, subset_union_right⟩
            exact not_three_unbalanced hT.isLR (by omega) hj2_lt hU1_j2 hch2_j2 hs_j2
              (fun e ↦ by have hc := congrArg Finset.card e
                          rw [card_union_of_disjoint hdisj_c4B, E.chainClass_card (Nat.zero_le _),
                            E.chainClass_card hK2] at hc
                          simp only [LRTemplate.c4_eq_union] at hc
                          rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
                            T.card_pSet (by omega), T.card_pSet (by omega)] at hc
                          split_ifs at hc <;> omega)
              (fun e ↦ by have hc := congrArg Finset.card e
                          rw [card_union_of_disjoint hdisj_c4B, E.chainClass_card (Nat.zero_le _),
                            T.card_singSet] at hc; simp at hc)
              (fun e ↦ by have hc := congrArg Finset.card e
                          rw [E.chainClass_card hK2,
                            T.card_singSet] at hc; split_ifs at hc <;> omega)
              (isUnbalancedWrt_of_subsets hsub_j2.1 hsub_j2.2 gM_U1 gch1_U1 (by decide))
              (isUnbalancedWrt_of_subsets hsub_j2.1 hsub_j2.2 gM_ch2 gch1_ch2
                (by have := E.chainStepDeg_pos 1; omega))
              (isUnbalancedWrt_of_subsets hsub_j2.1 hsub_j2.2 gM_s gch1_s (by decide))
      intro C hC hn_c4 hn_M
      have hC' := hC; rw [hπ_j0] at hC'
      simp only [hb2, ↓reduceIte, mem_union, mem_singleton, mem_image, mem_Iic] at hC'
      rcases hC' with (((hSing | rfl) | ⟨k, hk, rfl⟩) | rfl) | hMt
      · obtain ⟨s, hs_f, rfl⟩ := mem_image.1 hSing
        simpa [hsp_M_singAtQ s (mem_filter.1 hs_f).2] using
          (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s).1
      · exact absurd rfl hn_c4
      · by_cases hk0 : k = 0
        · subst hk0; exact classDeg_symm_zero (T.pSet_nonempty (by omega)) gB0_M
        · exact (E.chainClass_other_zero hmax hj0_eq.symm.le hchain_mem_j0 (by omega) hk
            hM_mem_j0 (hM_ne_ch (k - 1) (by omega)) (hM_ne_ch k (by omega))
            (fun h ↦ hM_ne_ch (k + 1) h)).2
      · exact absurd rfl hn_M
      · simp only [StandardEndData.mt_eq_cases] at hMt
        cases hsq : E.singQ with
        | none => simp [hsq] at hMt
        | some sq =>
          simp only [hsq, mem_singleton] at hMt; subst hMt
          have hM_q1 : M ∈ colorPartition T.toGraph (E.q - 1) := by
            rw [E.partition_q_pred]
            exact mem_union_left _ <| mem_union_right _ <|
              mem_image.2 ⟨T.a + 1, mem_filter.2 ⟨mem_range.2 (by omega),
                Or.inr (by omega)⟩, rfl⟩
          exact (E.mt_non_singleton_zero hmax hsq hM_q1 (by rw [T.card_pSet (by omega)])
            (fun e ↦ by have hc := congrArg Finset.card e; rw [T.card_pSet (by omega),
              card_union_of_disjoint (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega),
              T.card_singSet] at hc; omega)
            (fun e ↦ by have hc := congrArg Finset.card e
                        have : (T.c6 E.d E.c 0).card = 6 := by
                          simp only [LRTemplate.c6_eq_union]
                          rw [card_union_of_disjoint (disjoint_union_right.2
                              ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩),
                            card_union_of_disjoint (T.pSet_disjoint (by omega)),
                            T.card_pSet (by omega), T.card_pSet (by omega),
                            T.card_pSet (by omega)]
                        rw [T.card_pSet (by omega), this] at hc; omega)).2
    -- Prove `hAj_zero` for `A_j = T.c4 0`:
    have hAj_zero : ∀ C ∈ colorPartition T.toGraph j₀,
        C ≠ T.c4 0 → C ≠ M → C ≠ E.chainClass 0 → classDeg T.toGraph (T.c4 0) C = some 0 := by
      intro C hC hn_c4 hn_M hn_B0
      have hdisj_C : Disjoint (U₁ ∪ M) C :=
        disjoint_union_left.2 ⟨disjoint_union_left.2
          ⟨disjoint_of_mem_colorPartition hsp_B₀.mem_left hC hn_c4.symm,
           disjoint_of_mem_colorPartition hsp_B₀.mem_right hC hn_B0.symm⟩,
          disjoint_of_mem_colorPartition hM_mem_j0 hC hn_M.symm⟩
      refine classDeg_eq_some_iff.2 ⟨nonempty_of_mem_colorPartition hsp_B₀.mem_left, fun x hx ↦ ?_⟩
      have hcl : degInto T.toGraph (U₁ ∪ M) x = T.toGraph.degree x := by
        have hdx4 := hdeg_U1 x (mem_union_left _ hx)
        have hle := (degInto_le_degree (U₁ ∪ M) x).trans hdx4.le
        rw [hdx4]
        rcases mem_union.1 hx with hxa | hxb
        · have hsub : T.pSet 0 ∪ (T.pSet (T.a - 1) ∪ (T.pSet T.a ∪ M)) ⊆ U₁ ∪ M :=
            union_subset
              (fun _ h ↦ mem_union_left _ (mem_union_right _ (hchain0 ▸ mem_union_left _ h)))
              (union_subset
                (fun _ h ↦ mem_union_left _ (mem_union_right _
                  (hchain0 ▸ mem_union_right _ (mem_union_left _ h))))
                (union_subset (subset_union_left.trans (subset_union_left.trans subset_union_left))
                  subset_union_right))
          have g4 : classDeg T.toGraph (T.pSet T.a)
              (T.pSet 0 ∪ (T.pSet (T.a - 1) ∪ (T.pSet T.a ∪ M))) = some 4 := by
            dsimp only [M]
            have h1 := T.classDeg_pSet_P0 ha2 hab hb (Or.inl rfl)
            have h2 := T.classDeg_pSet_consec ha2 hab (i := T.a) (j := T.a - 1)
              (by omega) (by omega) (Or.inr (by omega))
            have h3 : classDeg T.toGraph (T.pSet T.a) (T.pSet T.a) = some 1 := by
              simpa [hi_ab.1] using T.classDeg_pSet_self ha2 hab (i := T.a) (by omega)
            have h4 := T.classDeg_pSet_consec ha2 hab (i := T.a) (j := T.a + 1)
              (by omega) (by omega) (Or.inl rfl)
            have h34 := classDeg_union_right (T.pSet_disjoint (by omega : T.a ≠ T.a + 1)) h3 h4
            have h234 := classDeg_union_right
              (disjoint_union_right.2 ⟨T.pSet_disjoint (by omega : T.a - 1 ≠ T.a),
                T.pSet_disjoint (by omega : T.a - 1 ≠ T.a + 1)⟩) h2 h34
            exact classDeg_union_right
              (disjoint_union_right.2 ⟨T.pSet_disjoint (by omega : 0 ≠ T.a - 1),
                disjoint_union_right.2 ⟨T.pSet_disjoint (by omega : 0 ≠ T.a),
                  T.pSet_disjoint (by omega : 0 ≠ T.a + 1)⟩⟩) h1 h234
          have h4 := (classDeg_eq_some_iff.1 g4).2 x hxa
          have hge := degInto_mono (G := T.toGraph) hsub x; omega
        · have hsub : T.pSet 0 ∪ (M ∪ (T.pSet T.b ∪ T.pSet (T.b + 1))) ⊆ U₁ ∪ M :=
            union_subset
              (fun _ h ↦ mem_union_left _ (mem_union_right _ (hchain0 ▸ mem_union_left _ h)))
              (union_subset subset_union_right
                (union_subset
                  (subset_union_right.trans (subset_union_left.trans subset_union_left))
                  (fun _ h ↦ mem_union_left _ (mem_union_right _
                    (hchain0 ▸ mem_union_right _ (mem_union_right _ h))))))
          have g4 : classDeg T.toGraph (T.pSet T.b)
              (T.pSet 0 ∪ (M ∪ (T.pSet T.b ∪ T.pSet (T.b + 1)))) = some 4 := by
            dsimp only [M]
            have h1 := T.classDeg_pSet_P0 ha2 hab hb (Or.inr rfl)
            have h2 := T.classDeg_pSet_consec ha2 hab (i := T.b) (j := T.a + 1)
              (by omega) (by omega) (Or.inr (by omega))
            have h3 : classDeg T.toGraph (T.pSet T.b) (T.pSet T.b) = some 1 := by
              simpa [hi_ab.2] using T.classDeg_pSet_self ha2 hab (i := T.b) (by omega)
            have h4 := T.classDeg_pSet_consec ha2 hab (i := T.b) (j := T.b + 1)
              (by omega) (by omega) (Or.inl rfl)
            have h34 := classDeg_union_right (T.pSet_disjoint (by omega : T.b ≠ T.b + 1)) h3 h4
            have h234 := classDeg_union_right
              (disjoint_union_right.2 ⟨T.pSet_disjoint (by omega : T.a + 1 ≠ T.b),
                T.pSet_disjoint (by omega : T.a + 1 ≠ T.b + 1)⟩) h2 h34
            exact classDeg_union_right
              (disjoint_union_right.2 ⟨T.pSet_disjoint (by omega : 0 ≠ T.a + 1),
                disjoint_union_right.2 ⟨T.pSet_disjoint (by omega : 0 ≠ T.b),
                  T.pSet_disjoint (by omega : 0 ≠ T.b + 1)⟩⟩) h1 h234
          have h4 := (classDeg_eq_some_iff.1 g4).2 x hxb
          have hge := degInto_mono (G := T.toGraph) hsub x; omega
      exact (adj_mem_and_degInto_zero_of_degInto_eq_degree hcl).2 C hdisj_C
    -- Prove `hB0_zero_j0`:
    have hB0_zero_j0 : ∀ C ∈ colorPartition T.toGraph j₀,
        C ≠ T.c4 0 → C ≠ E.chainClass 0 → C ≠ E.chainClass 1 →
        classDeg T.toGraph (E.chainClass 0) C = some 0 := fun C hC hn_c4 hn_0 hn_1 ↦ by
      have hC_j1 : C ∈ colorPartition T.toGraph (j₀ - 1) := by
        rw [hπ_j1]; exact mem_insert_of_mem (mem_erase.2 ⟨hn_0, mem_erase.2 ⟨hn_c4, hC⟩⟩)
      have hn_U : C ≠ U₁ := fun e ↦ by
        obtain ⟨x₀, hx₀⟩ := E.chainClass_nonempty (m := 0) (Nat.zero_le _)
        exact Finset.disjoint_left.1 (disjoint_of_mem_colorPartition hsp_B₀.mem_right hC hn_0.symm)
          hx₀ (e ▸ mem_union_right _ hx₀)
      exact hB0_zero C hC_j1 hn_U hn_1
    -- Invoke **Lemma 5.5** (`lem_two_classes_getting_bigger`)!
    obtain ⟨hj_bd, htwo⟩ := E.lem_two_classes_getting_bigger hmax (j := j₀) (by omega)
      hj0_eq.symm.le hK_pos
      hsp_B₀.mem_left hM_mem_j0 hM_ne_c4.symm hchain_mem_j0 hc4_ne_ch hM_ne_ch hsp_B₀
      gc4_M gM_c4 hAj_zero hM_zero hB0_zero_j0
    let j_last := E.lp + E.t - 1
    obtain ⟨hr_end1, hDE_ne, hCr_end, _, hπ_end, hsp_false_end, _, hm1_end, _⟩ :=
      htwo j_last (by dsimp [j_last]; omega)
    let r_end := j₀ - 2 - j_last
    let D_end := E.twoD M j_last
    let E_end := E.twoE (T.c4 0) j_last
    have hD_mem : D_end ∈ colorPartition T.toGraph r_end := by
      rw [hπ_end]; exact mem_insert_self _ _
    have hE_mem : E_end ∈ colorPartition T.toGraph r_end := by
      rw [hπ_end]; exact mem_insert_of_mem (mem_insert_self _ _)
    have hdeg_E : ∀ x ∈ E_end, T.toGraph.degree x = 4 := fun x hx ↦ by
      obtain ⟨x₀, hx₀⟩ := E.chainClass_nonempty (m := 0) (Nat.zero_le _)
      exact (degree_eq_of_mem_colorPartition hr_end1 hE_mem hx
        (mem_union_left _ (mem_union_right _ hx₀))).trans (hdeg_B0 x₀ hx₀)
    -- `E.lp ≤ 2` (if `3 ≤ E.lp`, `E.chainClass 2 = c6 (E.lp - 2) ⊆ E_end` has `deg ≤ 3 < 4`!):
    have hlp_le2 : E.lp ≤ 2 := by
      by_contra hgt2
      have hsub : E.chainClass 2 ⊆ E_end :=
        (subset_biUnion_of_mem (fun i ↦ E.chainClass (i + 1))
          (mem_filter.2 ⟨mem_Iic.2 (by dsimp [j_last]; omega), by decide⟩)).trans
          subset_union_right
      obtain ⟨y, hy⟩ := E.chainClass_nonempty (m := 2) (by omega)
      have hy_c6 : y ∈ T.c6 E.d E.c (E.lp - 2) := by
        simpa [StandardEndData.chainClass_eq_ite, show 2 ≤ E.lp by omega] using hy
      have hd4 := hdeg_E y (hsub hy)
      have hmid := (E.obs_degree_middle6 hmax (h := E.lp - 2) (by omega) (by omega)).2.1 y hy_c6
      cases b : T.intr (E.c + (E.lp - 2)) <;> simp [b] at hmid <;> omega
    have hM_k22_sp_0 : T.k22Count (T.a + 1) = 0 ∧ T.spCount (T.a + 1) = 0 :=
      lem_layout3_mid_M_k22_sp_0 E hmax hd hb2 hchain_mem_j0 hc4_ne_ch hM_ne_ch hM_zero
    -- Now case split on `(E.lp, E.t) ∈ {(1, 0), (1, 1), (2, 0), (2, 1)}`:
    have hcases : (E.lp = 1 ∧ E.t = 0) ∨ (E.lp = 1 ∧ E.t = 1) ∨
        (E.lp = 2 ∧ E.t = 0) ∨ (E.lp = 2 ∧ E.t = 1) := by rcases E.ht with h | h <;> omega
    rcases hcases with ⟨hlp_1, ht0⟩ | ⟨hlp_1, ht1⟩ | ⟨hlp_2, ht0⟩ | ⟨hlp_2, ht1⟩
    · exact lem_d_eq_l_layout3_mid_10 E hmax hd hb2 hsp_B₀ hk_ab hi0 hia1 hib1 hi_ab hdeg_U1
        hstep1 hB0_cl gM_c4 hchain_mem_j0 hAj_zero hM_k22_sp_0 hlp_1 ht0 hr_end1 hD_mem hdeg_E
    · exact lem_d_eq_l_layout3_mid_11 E hmax hd hb2 hk_ab hi0 hia1 hib1 hspc0 hspca1 hsp_ab_0
        hi_ab hdeg_U1 hB0_cl hB0_zero hdisj_c4B hπ_j1 hchain_mem_j0 hM_mem_j0 hM_ne_ch hM_zero
        hAj_zero hM_k22_sp_0 hlp_1 ht1 hr_end1 hCr_end hπ_end hsp_false_end hm1_end hD_mem hdeg_E
    · -- **`E.lp = 2, E.t = 0`**: `c6 0 = E.chainClass 2 ⊆ E_end` has `deg = 2 ≠ 4`, impossible!
      exfalso
      have hsub : E.chainClass 2 ⊆ E_end :=
        (subset_biUnion_of_mem (fun i ↦ E.chainClass (i + 1))
          (mem_filter.2 ⟨mem_Iic.2 (by dsimp [j_last]; omega), by decide⟩)).trans subset_union_right
      obtain ⟨y, hy⟩ := E.chainClass_nonempty (m := 2) (by omega)
      have hy_c6 : y ∈ T.c6 E.d E.c 0 := by
        simpa [StandardEndData.chainClass_eq_ite, hlp_2] using hy
      have := hdeg_E y (hsub hy)
      have := (E.obs_degree_bottom6_t0 hmax (by omega) ht0).2.1 y hy_c6
      omega
    · exact lem_d_eq_l_layout3_mid_21 E hmax hd hb2 hk_ab hi0 hia1 hib1 hi_ab hdeg_U1 hB0_cl
        hM_zero hAj_zero hM_k22_sp_0 hlp_2 ht1 hr_end1 hD_mem hdeg_E

end DLLayout3Mid

end Papers.arxiv_2510_20802
