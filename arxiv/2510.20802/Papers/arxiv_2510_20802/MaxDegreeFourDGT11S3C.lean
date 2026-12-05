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


public import Papers.arxiv_2510_20802.MaxDegreeFourDGT11S3CCase1

/-!
# Section 5 Case `d ∈ {ℓ + 1, ℓ + 2}`, Lemma 5.11 `s₃ = c` Classification (`MaxDegreeFourDGT11S3C`)

This module classifies the `deg(D₀) = 4, sp s₀ (a + 1) = false, intr (a + 1) = false, s₃ = c`
subcase of **Lemma 5.11** (`lem:Pa+1sing`, `main.tex:1314-1345`) under standard Lean axioms,
showing that every long-refinement graph arising here is isomorphic to one of the six sporadic
templates `sporadicDeg24 16, 17, 18` or `sporadicDeg34 15, 16, 17`.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DGT11S3C

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

include hmax in
private theorem StandardEndData.lem_l12_Pa1_deg4_s3_eq_c_lp1_t0
    (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2) (hb2 : T.b = T.a + 2)
    {s₀ c u v : Fin T.nS} (hs₀_q : T.singSet s₀ ∈ E.singAtQ)
    (hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell - 1) (T.pSet (T.a + 1)) (T.singSet s₀))
    (hdeg_D0_4 : ∀ x ∈ T.pSet (T.a + 1) ∪ T.singSet s₀, T.toGraph.degree x = 4)
    (hsp0a1 : T.sp s₀ (T.a + 1) = false) (hi_a1 : T.intr (T.a + 1) = false)
    (hcu : c ≠ u) (hcv : c ≠ v) (huv : u ≠ v) (hc0 : c ≠ s₀) (hu0 : u ≠ s₀) (hv0 : v ≠ s₀)
    (hcnq : E.singQ ≠ some c) (hunq : E.singQ ≠ some u) (hvnq : E.singQ ≠ some v)
    (hS_eq : univ.filter (fun s : Fin T.nS ↦ T.sp s (T.a + 1)) = {c, u})
    (hT_eq : univ.filter (fun s : Fin T.nS ↦ T.singEdge s₀ s) = {c, v})
    (hsp_c : T.sp c (T.a + 1) = true) (hse_c : T.singEdge s₀ c = true)
    (hsp_u : T.sp u (T.a + 1) = true) (hse_u : T.singEdge s₀ u = false)
    (hsp_v : T.sp v (T.a + 1) = false) (hse_v : T.singEdge s₀ v = true)
    (hse_vc : T.singEdge v c = true) (hse_uc : T.singEdge u c = false)
    (hj0_ge3 : 3 ≤ E.q - T.ell - 1)
    (hsp_j1 : IsSplitPair T.toGraph (E.q - T.ell - 1 - 1) (T.singSet u) (T.singSet v))
    (hsp_j2 : IsSplitPair T.toGraph (E.q - T.ell - 1 - 2)
      (T.pSet (T.a + 1) ∪ T.singSet s₀) (T.singSet c))
    (hlp1 : E.lp = 1) (ht0 : E.t = 0) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, _, _, _, _, _⟩ := E.d_gt_ell_setup (by omega)
  obtain ⟨_, _, hkc_a1, hsp_s0_p, hsp_s0_a, hsp_s0_b, hsp_other_ch0,
      _, _, _, _, _, _⟩ := E.l12_Pa1_setup hmax hd12 hb2 hs₀_q hsp_j0
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let D₀ := T.pSet (T.a + 1) ∪ T.singSet s₀
  let M := T.singSet u ∪ T.singSet v
  let D₁ := D₀ ∪ T.singSet c
  let W := D₁ ∪ E.chainClass 0
  obtain ⟨hd1, hK_pos, _, hch0_eq, _, hi0, hi_ab_k,
      _, hc_sp_only, _, _, _, hdeg_W, _, hW_cl,
      _, _, hdisj_WM, _, _, _, _, _, _,
      _, _, _, gM_W, gM_M, _, _, _, _,
      hsame_Mch1, _, _, _, _, _, _, _, _⟩ :=
    E.l12_Pa1_deg4_s3_eq_c_setup hmax hd12 hb2 hs₀_q hsp_j0 hdeg_D0_4 hsp0a1 hi_a1
      hcu hcv huv hc0 hu0 hv0 hcnq hunq hvnq hS_eq hT_eq hsp_c hse_c hsp_u hse_u hsp_v hse_v
      hse_vc hse_uc hj0_ge3 hsp_j1 hsp_j2
  have hp0 : E.d - 1 - T.ell = 0 := by omega
  have hse_cs0 : T.singEdge c s₀ = true := (T.singEdge_symm c s₀).trans hse_c
  have hse_cv : T.singEdge c v = true := (T.singEdge_symm c v).trans hse_vc
  have hse_cu : T.singEdge c u = false := (T.singEdge_symm c u).trans hse_uc
  obtain ⟨_, hdeg_c6, hi1, hi2, hi6, hk1, hk2, hk6, hsp1, hsp2, hsp6⟩ :=
    E.obs_degree_bottom6_t0 hmax (by omega) ht0
  have hch1_c60 : E.chainClass 1 = T.c6 E.d E.c 0 := by
    simp [StandardEndData.chainClass_eq_ite, hlp1]
  have hdeg_M2 : ∀ x ∈ M, T.toGraph.degree x = 2 := fun x hx ↦ by
    obtain ⟨y, hy⟩ := E.chainClass_nonempty (m := 1) hK_pos
    exact (hsame_Mch1 x (mem_union_left _ hx) y (mem_union_right _ hy)).trans
      (hdeg_c6 y (hch1_c60 ▸ hy))
  have huv_f : T.singEdge u v = false := by
    have hsum := degInto_le_degree (G := T.toGraph) (W ∪ M) (.inr u)
    rw [degInto_union hdisj_WM,
      (classDeg_eq_some_iff.1 gM_W).2 _ (mem_union_left _ (mem_singleton_self _)),
      (classDeg_eq_some_iff.1 gM_M).2 _ (mem_union_left _ (mem_singleton_self _)),
      hdeg_M2 _ (mem_union_left _ (mem_singleton_self _))] at hsum
    cases b : T.singEdge u v <;> simp [b] at hsum ⊢
  let S_all := W ∪ M ∪ E.chainClass 1
  have hS_univ : S_all = univ := by
    by_contra hne
    refine not_degInto_eq_degree_of_isLongRefinement hT.isLR
      ⟨.inr u, mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_singleton_self _)))⟩
      hne fun x hx ↦ ?_
    rcases mem_union.1 hx with hWM | hx1
    · rcases mem_union.1 hWM with hxW | hxM
      · exact (hW_cl x hxW).trans (hdeg_W x hxW).symm
      · exact le_antisymm (degInto_le_degree _ _)
          ((((classDeg_eq_some_iff.1 gM_W).2 x hxM).trans (hdeg_M2 x hxM).symm).ge.trans
            (degInto_mono (G := T.toGraph) (subset_union_left.trans subset_union_left) x))
    · refine degInto_eq_degree_of_adj_mem fun w hadj ↦ ?_
      have hmem := E.adj_mem_chainClass_neighbors hmax (k := 1) le_rfl (by omega) hx1 hadj
      simp only [show ¬ (1 < E.lp + E.t) by omega, ↓reduceIte, union_empty] at hmem
      rcases mem_union.1 hmem with h0 | h1'
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h0))
      · exact mem_union_right _ h1'
  have hcov : ∀ s : Fin T.nS, s = s₀ ∨ s = c ∨ s = u ∨ s = v := fun s ↦ by
    have hm : (.inr s : LRVertex T) ∈ S_all := hS_univ ▸ mem_univ _
    simp only [S_all, W, D₁, D₀, hch0_eq, LRTemplate.c4_eq_union, M, hch1_c60,
      LRTemplate.c6_eq_union,
      mem_union, not_mem_pSet_inr, or_self, false_or, or_false] at hm
    rcases hm with (h | h) | (h | h)
    · exact Or.inl (Sum.inr.inj (mem_singleton.1 h))
    · exact Or.inr (Or.inl (Sum.inr.inj (mem_singleton.1 h)))
    · exact Or.inr (Or.inr (Or.inl (Sum.inr.inj (mem_singleton.1 h))))
    · exact Or.inr (Or.inr (Or.inr (Sum.inr.inj (mem_singleton.1 h))))
  let σ : Fin T.nS ≃ Fin 4 :=
    { toFun := fun s ↦ if s = s₀ then 0 else if s = c then 1 else if s = u then 2 else 3
      invFun := fun i ↦ if i.1 = 0 then s₀ else if i.1 = 1 then c else if i.1 = 2 then u else v
      left_inv := fun s ↦ by
        rcases hcov s with rfl | rfl | rfl | rfl <;>
          simp [hc0, hu0, hv0, hcu.symm, hcv.symm, huv.symm]
      right_inv := fun i ↦ by
        fin_cases i <;> simp [hc0, hu0, hv0, hcu.symm, hcv.symm, huv.symm] }
  have hσ : σ s₀ = 0 ∧ σ c = 1 ∧ σ u = 2 ∧ σ v = 3 :=
    ⟨by simp [σ], by simp [σ, hc0], by simp [σ, hu0, hcu.symm],
      by simp [σ, hv0, hcv.symm, huv.symm]⟩
  have hnP7 : T.nP = 7 := by omega
  have ha3 : T.a = 3 := by omega
  have hb5 : T.b = 5 := by omega
  have hsp_c_ne : ∀ k < 7, k ≠ 4 → T.sp c k = false := fun k hk hne ↦ by
    cases b : T.sp c k
    · rfl
    · exact absurd ((hc_sp_only k (by omega) b).trans (by omega)) hne
  have hsp_u_all : ∀ i < 7, T.sp u i = decide (i = 4) := fun i hi ↦ by
    obtain ⟨u0, ua, ub⟩ := hsp_other_ch0 u hu0 hunq
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using hp0 ▸ u0
    · simpa using (T.spCount_eq_zero_iff _).1 ((show E.c - 1 = 1 by omega) ▸ hsp1) u
    · simpa using (T.spCount_eq_zero_iff _).1 ((show E.c = 2 by omega) ▸ hsp2) u
    · simpa using ha3 ▸ ua
    · simpa using (show T.a + 1 = 4 by omega) ▸ hsp_u
    · simpa using hb5 ▸ ub
    · simpa using (T.spCount_eq_zero_iff _).1 ((show T.nP - 1 = 6 by omega) ▸ hsp6) u
  have hsp_v_all : ∀ i < 7, T.sp v i = false := fun i hi ↦ by
    obtain ⟨v0, va, vb⟩ := hsp_other_ch0 v hv0 hvnq
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hp0 ▸ v0
    · exact (T.spCount_eq_zero_iff _).1 ((show E.c - 1 = 1 by omega) ▸ hsp1) v
    · exact (T.spCount_eq_zero_iff _).1 ((show E.c = 2 by omega) ▸ hsp2) v
    · exact ha3 ▸ va
    · exact (show T.a + 1 = 4 by omega) ▸ hsp_v
    · exact hb5 ▸ vb
    · exact (T.spCount_eq_zero_iff _).1 ((show T.nP - 1 = 6 by omega) ▸ hsp6) v
  have hsp_s0_all : ∀ i < 7, T.sp s₀ i = decide (i = 0) := fun i hi ↦ by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using hp0 ▸ hsp_s0_p
    · simpa using (T.spCount_eq_zero_iff _).1 ((show E.c - 1 = 1 by omega) ▸ hsp1) s₀
    · simpa using (T.spCount_eq_zero_iff _).1 ((show E.c = 2 by omega) ▸ hsp2) s₀
    · simpa using ha3 ▸ hsp_s0_a
    · simpa using (show T.a + 1 = 4 by omega) ▸ hsp0a1
    · simpa using hb5 ▸ hsp_s0_b
    · simpa using (T.spCount_eq_zero_iff _).1 ((show T.nP - 1 = 6 by omega) ▸ hsp6) s₀
  have hkc_all : ∀ i < 7, ∀ j < 7, T.k22 i j = false := fun i hi j hj ↦ by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hT.k22_zero_at_zero hmax j).1
    · exact (T.k22Count_eq_zero_iff _).1 ((show E.c - 1 = 1 by omega) ▸ hk1) j
    · exact (T.k22Count_eq_zero_iff _).1 ((show E.c = 2 by omega) ▸ hk2) j
    · exact ha3 ▸ (hT.k22_zero_at_a hmax j).1
    · exact (show T.a + 1 = 4 by omega) ▸ (T.k22Count_eq_zero_iff (T.a + 1)).1 hkc_a1 j
    · exact hb5 ▸ (hT.k22_zero_at_b_of_ell_pos hmax (by omega) j).1
    · exact (T.k22Count_eq_zero_iff _).1 ((show T.nP - 1 = 6 by omega) ▸ hk6) j
  have hse_us0 : T.singEdge u s₀ = false := (T.singEdge_symm u s₀).trans hse_u
  have hse_vs0 : T.singEdge v s₀ = true := (T.singEdge_symm v s₀).trans hse_v
  have hse_vu : T.singEdge v u = false := (T.singEdge_symm v u).trans huv_f
  refine IsClassifiedMax4.of_sporadic24 16 (by decide) ?_
  simp only [sporadicDeg24_eq_cases]
  refine T.iso_mkLRTemplate hnP7 ha3 hb5 σ ?_ (fun i hi j hj _ ↦ by
    rw [hkc_all i hi j hj]; simp) ?_ ?_
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [hi0]
    · simp [(show E.c - 1 = 1 by omega) ▸ hi1]
    · simp [(show E.c = 2 by omega) ▸ hi2]
    · simp [ha3 ▸ hi_ab_k.1]
    · simp [(show T.a + 1 = 4 by omega) ▸ hi_a1]
    · simp [hb5 ▸ hi_ab_k.2.1]
    · simp [(show T.nP - 1 = 6 by omega) ▸ hi6]
  · intro s i hi
    rcases hcov s with hs | hs | hs | hs
    · rw [hs, hσ.1, hsp_s0_all i hi]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rw [hs, hσ.2.1]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hsp_c_ne 0 (by omega) (by decide)]
      · simp [hsp_c_ne 1 (by omega) (by decide)]
      · simp [hsp_c_ne 2 (by omega) (by decide)]
      · simp [hsp_c_ne 3 (by omega) (by decide)]
      · simp [(show T.a + 1 = 4 by omega) ▸ hsp_c]
      · simp [hsp_c_ne 5 (by omega) (by decide)]
      · simp [hsp_c_ne 6 (by omega) (by decide)]
    · rw [hs, hσ.2.2.1, hsp_u_all i hi]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rw [hs, hσ.2.2.2, hsp_v_all i hi]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro s₁ s₂ hne
    rcases hcov s₁ with h1 | h1 | h1 | h1 <;> rcases hcov s₂ with h2 | h2 | h2 | h2 <;>
      rw [h1, h2] at hne ⊢
    all_goals first
      | exact absurd rfl hne
      | simp [hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2, hse_c, hse_cs0, hse_u, hse_us0,
          hse_v, hse_vs0, hse_cu, hse_uc, hse_cv, hse_vc, huv_f, hse_vu]

private theorem lem_l12_Pa1_deg4_s3_eq_c_lp1_t1_iso {T : LRTemplate}
    {s₀ c u v sq : Fin T.nS} (σ : Fin T.nS ≃ Fin 5)
    (hcov : ∀ s : Fin T.nS, s = s₀ ∨ s = c ∨ s = u ∨ s = v ∨ s = sq)
    (hσ : σ s₀ = 0 ∧ σ c = 1 ∧ σ u = 2 ∧ σ v = 3 ∧ σ sq = 4)
    (hnP8 : T.nP = 8) (ha4 : T.a = 4) (hb6 : T.b = 6)
    (huv_eq : T.singEdge u v = T.intr 3)
    (hi0 : T.intr 0 = false) (hi1 : T.intr 1 = T.intr 3) (hi2 : T.intr 2 = true)
    (hi4 : T.intr 4 = true) (hi5 : T.intr 5 = false) (hi6 : T.intr 6 = true)
    (hi7 : T.intr 7 = T.intr 3)
    (hkc_all : ∀ i < 8, ∀ j < 8, T.k22 i j = false)
    (hsp_common : ∀ (s : Fin T.nS) (i : ℕ), i < 8 →
      T.sp s i = decide (((σ s).1, i) ∈ [(0, 0), (1, 5), (2, 5), (4, 2), (4, 7)]))
    (hse_c : T.singEdge s₀ c = true) (hse_u : T.singEdge s₀ u = false)
    (hse_v : T.singEdge s₀ v = true) (hse_vc : T.singEdge v c = true)
    (hse_uc : T.singEdge u c = false) (hse_sq0 : ∀ s, T.singEdge sq s = false) :
    IsClassifiedMax4 T.toGraph := by
  have hse_cs0 : T.singEdge c s₀ = true := (T.singEdge_symm c s₀).trans hse_c
  have hse_cv : T.singEdge c v = true := (T.singEdge_symm c v).trans hse_vc
  have hse_cu : T.singEdge c u = false := (T.singEdge_symm c u).trans hse_uc
  have hse_us0 : T.singEdge u s₀ = false := (T.singEdge_symm u s₀).trans hse_u
  have hse_vs0 : T.singEdge v s₀ = true := (T.singEdge_symm v s₀).trans hse_v
  have hse_vu : T.singEdge v u = T.singEdge u v := T.singEdge_symm v u
  have hse_to_sq : ∀ s, T.singEdge s sq = false := fun s ↦ (T.singEdge_symm s sq).trans (hse_sq0 s)
  cases huv_b : T.singEdge u v
  · have hi3 : T.intr 3 = false := huv_eq.symm.trans huv_b
    refine IsClassifiedMax4.of_sporadic24 17 (by decide) ?_
    simp only [sporadicDeg24_eq_cases]
    refine T.iso_mkLRTemplate hnP8 ha4 hb6 σ ?_ (fun i hi j hj _ ↦ by
      rw [hkc_all i hi j hj]; simp) hsp_common ?_
    · intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hi0]
      · simp [hi1, hi3]
      · simp [hi2]
      · simp [hi3]
      · simp [hi4]
      · simp [hi5]
      · simp [hi6]
      · simp [hi7, hi3]
    · intro s₁ s₂ hne
      rcases hcov s₁ with h1 | h1 | h1 | h1 | h1 <;>
        rcases hcov s₂ with h2 | h2 | h2 | h2 | h2 <;>
        rw [h1, h2] at hne ⊢
      all_goals first
        | exact absurd rfl hne
        | simp [hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2.1, hσ.2.2.2.2, hse_c, hse_cs0, hse_u, hse_us0,
            hse_v, hse_vs0, hse_cu, hse_uc, hse_cv, hse_vc, hse_vu, huv_b, hse_sq0, hse_to_sq]
  · have hi3 : T.intr 3 = true := huv_eq.symm.trans huv_b
    refine IsClassifiedMax4.of_sporadic34 16 (by decide) ?_
    simp only [sporadicDeg34_eq_cases]
    refine T.iso_mkLRTemplate hnP8 ha4 hb6 σ ?_ (fun i hi j hj _ ↦ by
      rw [hkc_all i hi j hj]; simp) hsp_common ?_
    · intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hi0]
      · simp [hi1, hi3]
      · simp [hi2]
      · simp [hi3]
      · simp [hi4]
      · simp [hi5]
      · simp [hi6]
      · simp [hi7, hi3]
    · intro s₁ s₂ hne
      rcases hcov s₁ with h1 | h1 | h1 | h1 | h1 <;>
        rcases hcov s₂ with h2 | h2 | h2 | h2 | h2 <;>
        rw [h1, h2] at hne ⊢
      all_goals first
        | exact absurd rfl hne
        | simp [hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2.1, hσ.2.2.2.2, hse_c, hse_cs0, hse_u, hse_us0,
            hse_v, hse_vs0, hse_cu, hse_uc, hse_cv, hse_vc, hse_vu, huv_b, hse_sq0, hse_to_sq]

include hmax in
private theorem StandardEndData.lem_l12_Pa1_deg4_s3_eq_c_lp1_t1
    (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2) (hb2 : T.b = T.a + 2)
    {s₀ c u v : Fin T.nS} (hs₀_q : T.singSet s₀ ∈ E.singAtQ)
    (hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell - 1) (T.pSet (T.a + 1)) (T.singSet s₀))
    (hdeg_D0_4 : ∀ x ∈ T.pSet (T.a + 1) ∪ T.singSet s₀, T.toGraph.degree x = 4)
    (hsp0a1 : T.sp s₀ (T.a + 1) = false) (hi_a1 : T.intr (T.a + 1) = false)
    (hcu : c ≠ u) (hcv : c ≠ v) (huv : u ≠ v) (hc0 : c ≠ s₀) (hu0 : u ≠ s₀) (hv0 : v ≠ s₀)
    (hcnq : E.singQ ≠ some c) (hunq : E.singQ ≠ some u) (hvnq : E.singQ ≠ some v)
    (hS_eq : univ.filter (fun s : Fin T.nS ↦ T.sp s (T.a + 1)) = {c, u})
    (hT_eq : univ.filter (fun s : Fin T.nS ↦ T.singEdge s₀ s) = {c, v})
    (hsp_c : T.sp c (T.a + 1) = true) (hse_c : T.singEdge s₀ c = true)
    (hsp_u : T.sp u (T.a + 1) = true) (hse_u : T.singEdge s₀ u = false)
    (hsp_v : T.sp v (T.a + 1) = false) (hse_v : T.singEdge s₀ v = true)
    (hse_vc : T.singEdge v c = true) (hse_uc : T.singEdge u c = false)
    (hj0_ge3 : 3 ≤ E.q - T.ell - 1)
    (hsp_j1 : IsSplitPair T.toGraph (E.q - T.ell - 1 - 1) (T.singSet u) (T.singSet v))
    (hsp_j2 : IsSplitPair T.toGraph (E.q - T.ell - 1 - 2)
      (T.pSet (T.a + 1) ∪ T.singSet s₀) (T.singSet c))
    (hlp1 : E.lp = 1) (ht1 : E.t = 1) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, hj0_lt, _, _, _, _⟩ := E.d_gt_ell_setup (by omega)
  obtain ⟨_, hs0_nq, hkc_a1, hsp_s0_p, hsp_s0_a, hsp_s0_b, hsp_other_ch0,
      _, ht1_props, _, _, _, _⟩ := E.l12_Pa1_setup hmax hd12 hb2 hs₀_q hsp_j0
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let j₀ := E.q - T.ell - 1
  let D₀ := T.pSet (T.a + 1) ∪ T.singSet s₀
  let M := T.singSet u ∪ T.singSet v
  let D₁ := D₀ ∪ T.singSet c
  let W := D₁ ∪ E.chainClass 0
  obtain ⟨hd1, hK_pos, hj0_ge6, hch0_eq, _, hi0, hi_ab_k,
      hc_counts, hc_sp_only, hc_se_only, _, hdeg_D1_4, hdeg_W, hD1_cl_WM, hW_cl,
      hdisj_D1_ch0, hdisj_uv, hdisj_WM, hdisj_M_ch1, hW_j4, hM_j4, hch_j4, hch1_ne_W, hch1_ne_M,
      hsp_j4, gD1_M, gD1_ch1, gM_W, gM_M, hM1_mod3, hM_zero_M1, hM_zero_c6, _,
      hsame_Mch1, hW_j5, hMch1_j5, hsing_j5, _, _, _, _, hπ_j5⟩ :=
    E.l12_Pa1_deg4_s3_eq_c_setup hmax hd12 hb2 hs₀_q hsp_j0 hdeg_D0_4 hsp0a1 hi_a1
      hcu hcv huv hc0 hu0 hv0 hcnq hunq hvnq hS_eq hT_eq hsp_c hse_c hsp_u hse_u hsp_v hse_v
      hse_vc hse_uc hj0_ge3 hsp_j1 hsp_j2
  have hp0 : E.d - 1 - T.ell = 0 := by clear * - hd1; omega
  have hj5_lt : (j₀ - 5) + 1 < Fintype.card (LRVertex T) := by clear * - hj0_lt; dsimp [j₀]; omega
  obtain ⟨_, _, _, hCr_j5, _⟩ := splitClass_eq_union_of_isSplitPair hT.isLR hj5_lt
    (by rw [show (j₀ - 5) + 1 = j₀ - 4 by clear * - hj0_ge6; dsimp [j₀]; omega]; exact hsp_j4)
  have hCr_j5' : splitClass hT.isLR (j₀ - 5) hj5_lt = M ∪ E.chainClass 1 := by
    simpa only [Nat.add_sub_cancel] using hCr_j5
  have gch1_W : classDeg T.toGraph (E.chainClass 1) W = some 1 := by
    have gD : classDeg T.toGraph (E.chainClass 1) D₁ = some 0 :=
      classDeg_eq_some_iff.2 ⟨E.chainClass_nonempty hK_pos, fun y hy ↦
        degInto_eq_zero_iff.2 fun w hw hadj ↦ by
          have hw' := (adj_mem_and_degInto_zero_of_degInto_eq_degree
            ((hD1_cl_WM w hw).trans (hdeg_D1_4 w hw).symm)).1 y hadj.symm
          exact Finset.disjoint_left.1 (disjoint_union_left.2
            ⟨disjoint_of_mem_colorPartition hW_j4 (hch_j4 1 le_rfl hK_pos) hch1_ne_W.symm,
             disjoint_of_mem_colorPartition hM_j4 (hch_j4 1 le_rfl hK_pos) hch1_ne_M.symm⟩)
            hw' hy⟩
    have g0 : classDeg T.toGraph (E.chainClass 1) (E.chainClass 0) = some 1 := by
      have := (E.chainClass_consec hmax (m := 0) hK_pos).2
      simpa [hlp1] using this
    simpa only [Nat.zero_add] using classDeg_union_right hdisj_D1_ch0 gD g0
  have hu_Mch1_W : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 5) hj5_lt) W := by
    rw [hCr_j5']; exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
      gM_W gch1_W (by decide)
  have gM_ch1 := hM_zero_c6 1 le_rfl (by omega)
  have gch1_M : classDeg T.toGraph (E.chainClass 1) M = some 0 :=
    classDeg_eq_some_iff.2 ⟨E.chainClass_nonempty hK_pos, fun y hy ↦
      degInto_eq_zero_iff.2 fun w hw hadj ↦ by
        have g0 := (classDeg_eq_some_iff.1 gM_ch1).2 w hw
        have hm : y ∈ T.toGraph.neighborFinset w ∩ E.chainClass 1 :=
          mem_inter.2 ⟨(T.toGraph.mem_neighborFinset w y).2 hadj.symm, hy⟩
        have := card_pos.2 ⟨y, hm⟩; rw [degInto_eq_card_inter] at g0; omega⟩
  obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
  have hspec := E.ht1_spec sq hsq
  let M1 := T.pSet (E.c - 1) ∪ T.singSet sq
  have hch1_c60 : E.chainClass 1 = T.c6 E.d E.c 0 := by
    simp [StandardEndData.chainClass_eq_ite, hlp1]
  have hch2_M1 : E.chainClass 2 = M1 := by simp [StandardEndData.chainClass_eq_ite, hlp1, hsq, M1]
  obtain ⟨g_self, g_M1, hdeg_c6, hi1, hi7, hk1, hk3, hk7, hspc1, hspc3, hspc7, _⟩ :=
    E.obs_degree_bottom6_t1 hmax (by omega) hsq
  obtain ⟨hsp_u2, hse_squ, hsp_v2, hse_sqv, gM_M1⟩ := hM_zero_M1 sq hsq
  have hM1_j5 : M1 ∈ colorPartition T.toGraph (j₀ - 5) := by
    have h2_j4 := hch_j4 2 (by omega) (by omega)
    rw [hch2_M1] at h2_j4
    rw [hπ_j5]
    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, h2_j4⟩⟩)
    · have := E.chainClass_inj (by omega) (by omega) (hch2_M1.trans e); omega
    · have := congrArg Finset.card e
      rw [card_union_of_disjoint (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega),
        T.card_singSet, card_union_of_disjoint hdisj_uv, T.card_singSet,
        T.card_singSet] at this
      omega
  have hW_ne_M1 : W ≠ M1 := fun e ↦ by
    have hm : (.inr c : LRVertex T) ∈ M1 :=
      e ▸ mem_union_left _ (mem_union_right _ (mem_singleton_self _))
    rcases mem_union.1 hm with hp | hs
    · exact not_mem_pSet_inr T c _ hp
    · exact hcnq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
  have hu_Mch1_M1 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 5) hj5_lt) M1 := by
    rw [hCr_j5']; exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
      gM_M1 (hch1_c60.symm ▸ g_M1) (by omega)
  obtain ⟨hsp_j5, _, _⟩ := isSplitPair_of_two_unbalanced hT.isLR
    (by clear * - hj0_ge6; dsimp [j₀]; omega) hj5_lt hW_j5 hM1_j5 hW_ne_M1 hu_Mch1_W hu_Mch1_M1
  have hsp_sqc : T.sp sq E.c = false := by
    have heq := (equal_opposite_deg_diff hT.isLR (by clear * - hj0_ge6; dsimp [j₀]; omega) hj5_lt
      hsp_j5 (by simpa [show (j₀ - 5) + 1 = j₀ - 4 by clear * - hj0_ge6; dsimp [j₀]; omega] using
        hsp_j4) gM_W gM_M1 gch1_W (hch1_c60.symm ▸ g_M1)).1
    cases b : T.sp sq E.c <;> simp [b] at heq ⊢
  have hsp_sqn : T.sp sq (T.nP - 1) = true := by
    have := hspec.2.2.2.2.2.1; rw [hsp_sqc] at this; exact this
  have hsq_ne : sq ≠ s₀ ∧ sq ≠ c ∧ sq ≠ u ∧ sq ≠ v :=
    ⟨fun e ↦ hs0_nq (e ▸ hsq), fun e ↦ hcnq (e ▸ hsq),
     fun e ↦ hunq (e ▸ hsq), fun e ↦ hvnq (e ▸ hsq)⟩
  have huv_eq_i3 : T.singEdge u v = T.intr E.c := by
    have hbal : IsBalancedWrt T.toGraph (M ∪ E.chainClass 1) (M ∪ E.chainClass 1) := by
      by_contra hnb
      have hu := (isBalancedWrt_or_isUnbalancedWrt
        ⟨(Sum.inr u : LRVertex T), mem_union_left _ (mem_union_left _ (mem_singleton_self _))⟩
        _).resolve_left hnb
      have hiff := ((lem_work_backwards hT.isLR hT.hcard_gt1 hj5_lt).2
        (by clear * - hj0_ge6; dsimp [j₀]; omega) hsp_j5).1 _ hMch1_j5
      rw [hCr_j5'] at hiff
      rcases hiff.1 hu with e | e
      · exact Finset.disjoint_left.1 hdisj_WM
          (e ▸ mem_union_left _ (mem_union_left _ (mem_singleton_self _)))
          (mem_union_left _ (mem_singleton_self _))
      · have := congrArg Finset.card e
        rw [card_union_of_disjoint hdisj_M_ch1, card_union_of_disjoint hdisj_uv,
          T.card_singSet, T.card_singSet, hch1_c60] at this
        have hc6 : (T.c6 E.d E.c 0).card = 6 := by
          simp only [LRTemplate.c6_eq_union]
          rw [card_union_of_disjoint (disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
            T.pSet_disjoint (by omega)⟩), card_union_of_disjoint (T.pSet_disjoint (by omega)),
            T.card_pSet (by omega), T.card_pSet (by omega), T.card_pSet (by omega)]
        rw [hc6, card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
          T.card_pSet (by omega), T.card_singSet] at this; omega
    have he := eq_of_isBalancedWrt_of_subsets hbal subset_union_left subset_union_right
      (classDeg_union_right hdisj_M_ch1 gM_M gM_ch1)
      (classDeg_union_right hdisj_M_ch1 gch1_M (hch1_c60.symm ▸ g_self))
    cases b1 : T.singEdge u v <;> cases b2 : T.intr E.c <;> simp [b1, b2] at he ⊢
  have hWM1_ne_univ : W ∪ M1 ≠ univ := fun e ↦ by
    have hm : (.inr u : LRVertex T) ∈ W ∪ M1 := e ▸ mem_univ _
    rcases mem_union.1 hm with hW' | hM1'
    · exact Finset.disjoint_left.1 hdisj_WM hW' (mem_union_left _ (mem_singleton_self _))
    · rcases mem_union.1 hM1' with hp | hs
      · exact not_mem_pSet_inr T u _ hp
      · exact hsq_ne.2.2.1 (Sum.inr.inj (mem_singleton.1 hs)).symm
  obtain ⟨hj0_ge7, _, hsame_WM1⟩ : 7 ≤ j₀ ∧ W ∪ M1 ≠ univ ∧
      ∀ x ∈ W ∪ M1, ∀ y ∈ W ∪ M1, T.toGraph.degree x = T.toGraph.degree y := by
    rcases isSplitPair_dichotomy hT.isLR (by clear * - hj0_ge6; dsimp [j₀]; omega)
      (by clear * - hj0_lt; dsimp [j₀]; omega) hsp_j5 with
      ⟨_, hu, _⟩ | ⟨h2, hne, hsame⟩
    · exact absurd hu hWM1_ne_univ
    · exact ⟨by clear * - h2 hj0_ge6; dsimp [j₀] at h2 ⊢; omega, hne, hsame⟩
  have hdeg_M1_4 : ∀ x ∈ M1, T.toGraph.degree x = 4 := fun x hx ↦
    (hsame_WM1 x (mem_union_right _ hx) (.inr c)
      (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_singleton_self _))))).trans
      hc_counts.2.2
  have hnP8 : T.nP = 8 := by clear * - hd1 hlp1 ht1 hlp_eq hc_eq ha_eq hb2 hbl; omega
  have ha4 : T.a = 4 := by clear * - hd1 hlp1 ht1 hlp_eq hc_eq ha_eq; omega
  have hb6 : T.b = 6 := by clear * - ha4 hb2; omega
  have hc3 : E.c = 3 := by clear * - hd1 hlp1 ht1 hlp_eq hc_eq; omega
  have hc1_2 : E.c - 1 = 2 := by clear * - hc3; omega
  have hsp_sq_other : ∀ i < 8, i ≠ 2 → i ≠ 7 → T.sp sq i = false := fun i hi hn2 hn7 ↦ by
    have : i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · have h0 := hspec.2.2.2.2.2.2.1
      rw [show E.d - 1 = 1 by clear * - hd1 hlp1 hlp_eq; omega, hsp_sqc] at h0
      cases b : T.sp sq 0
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
    · have := hspec.2.2.2.2.2.2.1
      rw [show E.d - 1 = 1 by clear * - hd1 hlp1 hlp_eq; omega, hsp_sqc] at this; exact this
    · exact hc3 ▸ hsp_sqc
    · obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := T.a) (by omega)
      have hd := (hdeg_W xa (mem_union_right _ (hch0_eq ▸ mem_union_right _
        (mem_union_left _ hxa)))).symm.trans (T.degree_of_mem_pSet ha2 hab hb (by omega) hxa)
      simp only [LRTemplate.pairDegVal_eq_sum] at hd
      simp [show 0 < T.a by omega, show T.a + 1 < T.nP by omega, show T.a ≠ 0 by omega,
        hi_ab_k.1] at hd
      have hsp0 : T.spCount T.a = 0 := by omega
      rw [ha4] at hsp0
      exact (T.spCount_eq_zero_iff 4).1 hsp0 sq
    · exact (show T.a + 1 = 5 by clear * - ha4; omega) ▸ (ht1_props ht1 sq hsq).1
    · obtain ⟨xb, hxb⟩ := T.pSet_nonempty (m := T.b) (by omega)
      have hd := (hdeg_W xb (mem_union_right _ (hch0_eq ▸ mem_union_right _
        (mem_union_right _ hxb)))).symm.trans (T.degree_of_mem_pSet ha2 hab hb (by omega) hxb)
      simp only [LRTemplate.pairDegVal_eq_sum] at hd
      simp [show 0 < T.b by omega, show T.b + 1 < T.nP by omega, show T.b ≠ 0 by omega,
        hi_ab_k.2.1] at hd
      have hsp0 : T.spCount T.b = 0 := by omega
      rw [hb6] at hsp0
      exact (T.spCount_eq_zero_iff 6).1 hsp0 sq
  have hsp_sq2 : T.sp sq 2 = true := by
    cases b2 : T.sp sq 2
    · exfalso
      have hspc1 : T.singPairCount sq = 1 := by
        have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {7} := by
          ext i; simp only [mem_filter, mem_range, mem_singleton]
          refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by clear * - h hnP8; omega,
            h ▸ (show T.nP - 1 = 7 by clear * - hnP8; omega) ▸ hsp_sqn⟩⟩
          by_contra h7; by_cases h2 : i = 2
          · rw [h2, b2] at hs; cases hs
          · rw [hsp_sq_other i (by clear * - hi hnP8; omega) h2 h7] at hs; cases hs
        simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
      have hss2 : T.singSingCount sq = 2 := by
        have hdeg_s := T.degree_sing_eq ha2 hab sq
        have hdeg_4 := hdeg_M1_4 (.inr sq) (mem_union_right _ (mem_singleton_self _))
        clear * - hdeg_s hdeg_4 hspc1; omega
      obtain ⟨t₁, t₂, ht₁, ht₂, ht12⟩ := one_lt_card_iff.1 (by
        simp only [LRTemplate.singSingCount_eq_card] at hss2; clear * - hss2; omega :
        1 < (univ.filter (fun s : Fin T.nS ↦ T.singEdge sq s)).card)
      have hse1 : T.singEdge sq t₁ = true := (mem_filter.1 ht₁).2
      have hse2 : T.singEdge sq t₂ = true := (mem_filter.1 ht₂).2
      have ht_ok : ∀ t : Fin T.nS, T.singEdge sq t = true →
          t ≠ s₀ ∧ t ≠ c ∧ t ≠ u ∧ t ≠ v ∧ t ≠ sq ∧ E.singQ ≠ some t := fun t hse ↦ by
        have htsq : t ≠ sq := fun e ↦ by rw [e, T.singEdge_irrefl] at hse; cases hse
        refine ⟨fun e ↦ (by rw [e, (ht1_props ht1 sq hsq).2.2] at hse; cases hse),
          fun e ↦ (by
            rcases hc_se_only sq ((T.singEdge_symm c sq).trans (e ▸ hse)) with h | h
            · exact hsq_ne.1 h
            · exact hsq_ne.2.2.2 h),
          fun e ↦ (by rw [e, hse_squ] at hse; cases hse),
          fun e ↦ (by rw [e, hse_sqv] at hse; cases hse), htsq,
          fun e ↦ htsq (Option.some.inj (hsq.symm.trans e)).symm⟩
      have hj6_lt : (j₀ - 6) + 1 < Fintype.card (LRVertex T) := by
        clear * - hj0_lt; dsimp [j₀]; omega
      have hj6_eq : (j₀ - 6) + 1 = j₀ - 5 := by clear * - hj0_ge7; dsimp [j₀] at hj0_ge7 ⊢; omega
      obtain ⟨_, _, _, hCr_j6, hπ_j6⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
        hj6_lt (by rw [hj6_eq]; exact hsp_j5)
      rw [Nat.add_sub_cancel, hj6_eq] at hπ_j6
      have hCr_j6' : splitClass hT.isLR (j₀ - 6) hj6_lt = W ∪ M1 := by
        simpa only [Nat.add_sub_cancel] using hCr_j6
      have hMch1_j6 : M ∪ E.chainClass 1 ∈ colorPartition T.toGraph (j₀ - 6) := by
        rw [hπ_j6]
        exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
          have hm : (.inr u : LRVertex T) ∈ M1 :=
            e ▸ mem_union_left _ (mem_union_left _ (mem_singleton_self _))
          rcases mem_union.1 hm with hp | hs
          · exact not_mem_pSet_inr T u _ hp
          · exact hsq_ne.2.2.1 (Sum.inr.inj (mem_singleton.1 hs)).symm,
          mem_erase.2 ⟨fun e ↦ Finset.disjoint_left.1 hdisj_WM
            (e ▸ mem_union_left _ (mem_union_left _ (mem_singleton_self _)))
            (mem_union_left _ (mem_singleton_self _)), hMch1_j5⟩⟩)
      have ht_j6 : ∀ t : Fin T.nS, T.singEdge sq t = true →
          T.singSet t ∈ colorPartition T.toGraph (j₀ - 6) := fun t hse ↦ by
        obtain ⟨h1, h2, h3, h4, _, hnq⟩ := ht_ok t hse
        rw [hπ_j6]
        exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
          have hc := congrArg Finset.card e
          rw [T.card_singSet, card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
            T.card_pSet (by clear * - hc1_2 hnP8; omega), T.card_singSet] at hc
          clear * - hc; omega,
          mem_erase.2 ⟨fun e ↦ by
            have hc : 1 = #W := by rw [← T.card_singSet t, e]
            have hge : 3 ≤ #W := (E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)).trans
              (card_le_card (subset_union_right : E.chainClass 0 ⊆ W))
            clear * - hc hge; omega,
            hsing_j5 t h1 h2 h3 h4 hnq⟩⟩)
      have hu_Mch1 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 6) hj6_lt)
          (M ∪ E.chainClass 1) := by
        rw [hCr_j6', isUnbalancedWrt_iff]
        refine ⟨.inr c,
          mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_singleton_self _))),
          .inr sq, mem_union_right _ (mem_union_right _ (mem_singleton_self _)), ?_⟩
        rw [degInto_union hdisj_M_ch1, degInto_union hdisj_M_ch1,
          (classDeg_eq_some_iff.1 gD1_M).2 (.inr c)
            (mem_union_right _ (mem_singleton_self _)),
          (classDeg_eq_some_iff.1 gD1_ch1).2 (.inr c)
            (mem_union_right _ (mem_singleton_self _))]
        have hsq_M : degInto T.toGraph M (.inr sq) = 0 := by
          rw [degInto_union hdisj_uv,
            (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab sq u)).2
              _ (mem_singleton_self _),
            (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab sq v)).2
              _ (mem_singleton_self _),
            hse_squ, hse_sqv]; rfl
        have hsq_ch1 : degInto T.toGraph (E.chainClass 1) (.inr sq) = 2 := by
          rw [hch1_c60]
          have := hspec.2.2.2.2.2.2.2.2.2.1; rw [hsp_sqc] at this
          exact (classDeg_eq_some_iff.1 this).2 (.inr sq)
            (mem_union_right _ (mem_singleton_self _))
        rw [hsq_M, hsq_ch1]; decide
      have hu_t : ∀ t : Fin T.nS, T.singEdge sq t = true →
          IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 6) hj6_lt) (T.singSet t) :=
        fun t hse ↦ by
          obtain ⟨h1, h2, h3, h4, h5, _⟩ := ht_ok t hse
          rw [hCr_j6', isUnbalancedWrt_iff]
          refine ⟨.inr c,
            mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_singleton_self _))),
            .inr sq, mem_union_right _ (mem_union_right _ (mem_singleton_self _)), ?_⟩
          have hc_t : T.singEdge c t = false := by
            cases b : T.singEdge c t
            · rfl
            · rcases hc_se_only t b with rfl | rfl <;> contradiction
          rw [(classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab c t)).2
              _ (mem_singleton_self _),
            (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab sq t)).2
              _ (mem_singleton_self _),
            hc_t, hse]; decide
      exact not_three_unbalanced hT.isLR (by clear * - hj0_ge7; dsimp [j₀] at hj0_ge7 ⊢; omega)
        hj6_lt hMch1_j6 (ht_j6 t₁ hse1) (ht_j6 t₂ hse2)
        (fun e ↦ by
          have hc := congrArg Finset.card e
          rw [T.card_singSet, card_union_of_disjoint hdisj_M_ch1,
            card_union_of_disjoint hdisj_uv, T.card_singSet, T.card_singSet] at hc
          clear * - hc; omega)
        (fun e ↦ by
          have hc := congrArg Finset.card e
          rw [T.card_singSet, card_union_of_disjoint hdisj_M_ch1,
            card_union_of_disjoint hdisj_uv, T.card_singSet, T.card_singSet] at hc
          clear * - hc; omega)
        (fun e ↦ ht12 (T.singSet_inj e)) hu_Mch1 (hu_t t₁ hse1) (hu_t t₂ hse2)
    · rfl
  obtain ⟨_, _, hse_sq0⟩ := hT.sing_full_of_two_pairs hmax (by decide : (2 : ℕ) ≠ 7)
    hsp_sq2 ((show T.nP - 1 = 7 by clear * - hnP8; omega) ▸ hsp_sqn)
  have hi2 : T.intr 2 = true := by
    obtain ⟨x2, hx2⟩ := T.pSet_nonempty (m := 2) (by omega)
    have hd4 := hdeg_M1_4 x2 (mem_union_left _ (by simpa [hc1_2] using hx2))
    rw [T.degree_of_mem_pSet ha2 hab hb (by omega) hx2] at hd4
    simp only [LRTemplate.pairDegVal_eq_sum] at hd4
    have hspc2_1 : T.spCount 2 = 1 := by
      have f : univ.filter (fun s : Fin T.nS ↦ T.sp s 2) = {sq} :=
        eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp_sq2⟩, fun s hs ↦ by
          by_contra hne
          have hbe := (hM1_mod3 sq hsq s
            (fun e ↦ hne (Option.some.inj (hsq.symm.trans e)).symm)).1
          rw [hc1_2, hse_sq0 s] at hbe
          rw [(mem_filter.1 hs).2] at hbe; cases hbe⟩
      simp only [LRTemplate.spCount_eq_card]; rw [f, card_singleton]
    have hkc2_0 : T.k22Count 2 = 0 := by
      have hkc2_le := hT.k22Count_le_one hmax 2
      simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 2 + 1 < T.nP by omega,
        show (2 : ℕ) ≠ T.a by omega,
        show (2 : ℕ) ≠ T.b by omega, or_self, ↓reduceIte, hspc2_1] at hd4
      clear * - hd4 hkc2_le; omega
    simp only [show 2 + 1 < T.nP by omega, show (2 : ℕ) ≠ T.a by omega,
      show (2 : ℕ) ≠ T.b by omega, or_self, ↓reduceIte, hspc2_1, hkc2_0] at hd4
    cases b : T.intr 2 <;> simp [b] at hd4 ⊢
  let S_all := W ∪ M ∪ E.chainClass 1 ∪ M1
  have hM_deg_eq : ∀ x ∈ M, T.toGraph.degree x = 2 + (T.singEdge u v).toNat := fun x hx ↦ by
    obtain ⟨y, hy⟩ := E.chainClass_nonempty (m := 1) hK_pos
    have := (hsame_Mch1 x (mem_union_left _ hx) y (mem_union_right _ hy)).trans
      (hdeg_c6 y (hch1_c60 ▸ hy))
    rw [hsp_sqc, ← huv_eq_i3] at this; simpa using this
  have hS_univ : S_all = univ := by
    by_contra hne
    refine not_degInto_eq_degree_of_isLongRefinement hT.isLR
      ⟨.inr sq, mem_union_right _ (mem_union_right _ (mem_singleton_self _))⟩ hne fun x hx ↦ ?_
    rcases mem_union.1 hx with hWM1 | hxM1
    · rcases mem_union.1 hWM1 with hWM | hx1
      · rcases mem_union.1 hWM with hxW | hxM
        · exact le_antisymm (degInto_le_degree _ _)
            (((hW_cl x hxW).trans (hdeg_W x hxW).symm).ge.trans
              (degInto_mono (G := T.toGraph) subset_union_left x))
        · have hd : degInto T.toGraph (W ∪ M) x = 2 + (T.singEdge u v).toNat := by
            rw [degInto_union hdisj_WM, (classDeg_eq_some_iff.1 gM_W).2 x hxM,
              (classDeg_eq_some_iff.1 gM_M).2 x hxM]
          exact le_antisymm (degInto_le_degree _ _)
            ((hd.trans (hM_deg_eq x hxM).symm).ge.trans
              (degInto_mono (G := T.toGraph) (subset_union_left.trans subset_union_left) x))
      · refine degInto_eq_degree_of_adj_mem fun w hadj ↦ ?_
        have hmem := E.adj_mem_chainClass_neighbors hmax (k := 1) le_rfl (by omega) hx1 hadj
        simp only [show 1 < E.lp + E.t by omega, ↓reduceIte, mem_union] at hmem
        rcases hmem with (h0 | h1') | h2
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ h0)))
        · exact mem_union_left _ (mem_union_right _ h1')
        · exact mem_union_right _ (by
            have h := hch2_M1; simp only [M1,
              LRTemplate.singSet_eq_singleton] at h; rw [← h]; exact h2)
    · have hdisj_ch1_M1 : Disjoint (E.chainClass 1) M1 :=
        disjoint_of_mem_colorPartition (hch_j4 1 le_rfl hK_pos)
          (hch2_M1 ▸ hch_j4 2 (by omega) (by omega))
          (fun e ↦ by
            have := E.chainClass_inj (by omega) (by omega) (e.trans hch2_M1.symm); omega)
      have gM1_self : classDeg T.toGraph M1 M1 = some 2 := by
        have g1 : classDeg T.toGraph (T.pSet (E.c - 1)) M1 = some 2 := by
          have h := classDeg_union_right (T.pSet_disjoint_singSet (E.c - 1) sq)
            (T.classDeg_pSet_self ha2 hab (i := E.c - 1) (by omega))
            (T.classDeg_pSet_singSet ha2 hab (i := E.c - 1) (by omega) sq).1
          rwa [show (T.intr (E.c - 1)).toNat + (T.sp sq (E.c - 1)).toNat = 2 by
            rw [hc1_2, hi2, hsp_sq2]; rfl] at h
        have g2 : classDeg T.toGraph (T.singSet sq) M1 = some 2 := by
          have h := classDeg_union_right (T.pSet_disjoint_singSet (E.c - 1) sq)
            (T.classDeg_pSet_singSet ha2 hab (i := E.c - 1) (by omega) sq).2
            (T.classDeg_singSet_singSet ha2 hab sq sq)
          rwa [show 2 * (T.sp sq (E.c - 1)).toNat + (T.singEdge sq sq).toNat = 2 by
            rw [hc1_2, hsp_sq2, T.singEdge_irrefl]; rfl] at h
        exact classDeg_union_left g1 g2
      have gM1_ch1 : classDeg T.toGraph M1 (E.chainClass 1) = some 2 := by
        rw [hch1_c60]; simpa [M1, hsp_sqc] using hspec.2.2.2.2.2.2.2.2.2.1
      have h4 : degInto T.toGraph (E.chainClass 1 ∪ M1) x = 4 := by
        rw [degInto_union hdisj_ch1_M1, (classDeg_eq_some_iff.1 gM1_ch1).2 x hxM1,
          (classDeg_eq_some_iff.1 gM1_self).2 x hxM1]
      exact le_antisymm (degInto_le_degree _ _)
        ((h4.trans (hdeg_M1_4 x hxM1).symm).ge.trans
          (degInto_mono (G := T.toGraph) (union_subset (subset_union_right.trans
            subset_union_left) subset_union_right) x))
  have hcov : ∀ s : Fin T.nS, s = s₀ ∨ s = c ∨ s = u ∨ s = v ∨ s = sq := fun s ↦ by
    have hm : (.inr s : LRVertex T) ∈ S_all := hS_univ ▸ mem_univ _
    simp only [S_all, W, D₁, D₀, hch0_eq, LRTemplate.c4_eq_union, M, hch1_c60,
      LRTemplate.c6_eq_union, M1,
      mem_union, not_mem_pSet_inr, or_self, false_or, or_false] at hm
    rcases hm with (((h | h) | (h | h)) | h)
    · exact Or.inl (Sum.inr.inj (mem_singleton.1 h))
    · exact Or.inr (Or.inl (Sum.inr.inj (mem_singleton.1 h)))
    · exact Or.inr (Or.inr (Or.inl (Sum.inr.inj (mem_singleton.1 h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Sum.inr.inj (mem_singleton.1 h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Sum.inr.inj (mem_singleton.1 h)))))
  let σ : Fin T.nS ≃ Fin 5 :=
    { toFun := fun s ↦ if s = s₀ then 0 else if s = c then 1 else if s = u then 2 else
        if s = v then 3 else 4
      invFun := fun i ↦ if i.1 = 0 then s₀ else if i.1 = 1 then c else if i.1 = 2 then u else
        if i.1 = 3 then v else sq
      left_inv := fun s ↦ by
        rcases hcov s with rfl | rfl | rfl | rfl | rfl <;>
          simp [hc0, hu0, hv0, hsq_ne.1, hcu.symm, hcv.symm, hsq_ne.2.1, huv.symm,
            hsq_ne.2.2.1, hsq_ne.2.2.2]
      right_inv := fun i ↦ by
        fin_cases i <;>
          simp [hc0, hu0, hv0, hsq_ne.1, hcu.symm, hcv.symm, hsq_ne.2.1, huv.symm,
            hsq_ne.2.2.1, hsq_ne.2.2.2] }
  have hσ : σ s₀ = 0 ∧ σ c = 1 ∧ σ u = 2 ∧ σ v = 3 ∧ σ sq = 4 :=
    ⟨by simp [σ], by simp [σ, hc0], by simp [σ, hu0, hcu.symm],
      by simp [σ, hv0, hcv.symm, huv.symm],
      by simp [σ, hsq_ne.1, hsq_ne.2.1, hsq_ne.2.2.1, hsq_ne.2.2.2]⟩
  have hsp_c_ne : ∀ k < 8, k ≠ 5 → T.sp c k = false := fun k hk hne ↦ by
    cases b : T.sp c k
    · rfl
    · exact absurd ((hc_sp_only k (by omega) b).trans (by omega)) hne
  have hkc_all : ∀ i < 8, ∀ j < 8, T.k22 i j = false := fun i hi j hj ↦ by
    have hkc2 : T.k22Count 2 = 0 := by
      obtain ⟨x2, hx2⟩ := T.pSet_nonempty (m := 2) (by omega)
      have hd4 := hdeg_M1_4 x2 (mem_union_left _ (by simpa [hc1_2] using hx2))
      rw [T.degree_of_mem_pSet ha2 hab hb (by omega) hx2] at hd4
      simp only [LRTemplate.pairDegVal_eq_sum] at hd4
      have h1 := (T.one_le_spCount_of_sp hsp_sq2).1
      simp [show 2 + 1 < T.nP by omega, show (2 : ℕ) ≠ T.a by omega,
        show (2 : ℕ) ≠ T.b by omega, hi2] at hd4; omega
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hT.k22_zero_at_zero hmax j).1
    · exact (T.k22Count_eq_zero_iff _).1 ((show E.d - 1 = 1 by omega) ▸ hk1) j
    · exact (T.k22Count_eq_zero_iff 2).1 hkc2 j
    · exact (T.k22Count_eq_zero_iff _).1 (hc3 ▸ hk3) j
    · exact ha4 ▸ (hT.k22_zero_at_a hmax j).1
    · exact (show T.a + 1 = 5 by omega) ▸ (T.k22Count_eq_zero_iff (T.a + 1)).1 hkc_a1 j
    · exact hb6 ▸ (hT.k22_zero_at_b_of_ell_pos hmax (by omega) j).1
    · exact (T.k22Count_eq_zero_iff _).1 (by
        simpa [show T.nP - 1 = 7 by omega, hsp_sqc] using hk7) j
  have hsp_common : ∀ (s : Fin T.nS) (i : ℕ), i < 8 →
      T.sp s i = decide (((σ s).1, i) ∈ [(0, 0), (1, 5), (2, 5), (4, 2), (4, 7)]) := by
    intro s i hi
    have hsp_137_f : ∀ t : Fin T.nS, t ≠ sq → T.sp t 1 = false ∧ T.sp t 3 = false ∧
        T.sp t 7 = false := fun t hne ↦ by
      have h1 := (T.spCount_eq_zero_iff 1).1 (by
        simpa [show E.d - 1 = 1 by omega, hsp_sqc] using hspc1) t
      have h3 := (T.spCount_eq_zero_iff 3).1
        (by have h := hspc3; rw [hsp_sqc, hc3] at h; exact h) t
      have h7 : T.sp t 7 = false := by
        cases b : T.sp t 7
        · rfl
        · exact absurd (T.eq_of_spCount_eq_one (by
            simpa [show T.nP - 1 = 7 by omega, hsp_sqc] using hspc7) b
            ((show T.nP - 1 = 7 by omega) ▸ hsp_sqn)) hne
      exact ⟨h1, h3, h7⟩
    have hsp_t2_f : ∀ t : Fin T.nS, t ≠ sq → T.sp t 2 = false := fun t hne ↦ by
      have hbe := (hM1_mod3 sq hsq t (fun e ↦ hne (Option.some.inj (hsq.symm.trans e)).symm)).1
      rw [hc1_2, hse_sq0 t] at hbe; exact hbe
    rcases hcov s with hs | hs | hs | hs | hs
    · rw [hs, hσ.1]; obtain ⟨f1, f3, f7⟩ := hsp_137_f s₀ hsq_ne.1.symm
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp0 ▸ hsp_s0_p]
      · simp [f1]
      · simp [hsp_t2_f s₀ hsq_ne.1.symm]
      · simp [f3]
      · simp [ha4 ▸ hsp_s0_a]
      · simp [(show T.a + 1 = 5 by omega) ▸ hsp0a1]
      · simp [hb6 ▸ hsp_s0_b]
      · simp [f7]
    · rw [hs, hσ.2.1]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hsp_c_ne 0 (by omega) (by decide)]
      · simp [hsp_c_ne 1 (by omega) (by decide)]
      · simp [hsp_c_ne 2 (by omega) (by decide)]
      · simp [hsp_c_ne 3 (by omega) (by decide)]
      · simp [hsp_c_ne 4 (by omega) (by decide)]
      · simp [(show T.a + 1 = 5 by omega) ▸ hsp_c]
      · simp [hsp_c_ne 6 (by omega) (by decide)]
      · simp [hsp_c_ne 7 (by omega) (by decide)]
    · rw [hs, hσ.2.2.1]; obtain ⟨f1, f3, f7⟩ := hsp_137_f u hsq_ne.2.2.1.symm
      obtain ⟨u0, ua, ub⟩ := hsp_other_ch0 u hu0 hunq
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp0 ▸ u0]
      · simp [f1]
      · simp [hsp_t2_f u hsq_ne.2.2.1.symm]
      · simp [f3]
      · simp [ha4 ▸ ua]
      · simp [(show T.a + 1 = 5 by omega) ▸ hsp_u]
      · simp [hb6 ▸ ub]
      · simp [f7]
    · rw [hs, hσ.2.2.2.1]; obtain ⟨f1, f3, f7⟩ := hsp_137_f v hsq_ne.2.2.2.symm
      obtain ⟨v0, va, vb⟩ := hsp_other_ch0 v hv0 hvnq
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp0 ▸ v0]
      · simp [f1]
      · simp [hsp_t2_f v hsq_ne.2.2.2.symm]
      · simp [f3]
      · simp [ha4 ▸ va]
      · simp [(show T.a + 1 = 5 by omega) ▸ hsp_v]
      · simp [hb6 ▸ vb]
      · simp [f7]
    · rw [hs, hσ.2.2.2.2]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hsp_sq_other 0 (by omega) (by decide) (by decide)]
      · simp [hsp_sq_other 1 (by omega) (by decide) (by decide)]
      · simp [hsp_sq2]
      · simp [hsp_sq_other 3 (by omega) (by decide) (by decide)]
      · simp [hsp_sq_other 4 (by omega) (by decide) (by decide)]
      · simp [hsp_sq_other 5 (by omega) (by decide) (by decide)]
      · simp [hsp_sq_other 6 (by omega) (by decide) (by decide)]
      · simp [(show T.nP - 1 = 7 by omega) ▸ hsp_sqn]
  exact lem_l12_Pa1_deg4_s3_eq_c_lp1_t1_iso σ hcov hσ hnP8 ha4 hb6 (hc3 ▸ huv_eq_i3)
    hi0 (by rw [show (1 : ℕ) = E.d - 1 by omega, ← hc3]; exact hi1) hi2
    (ha4 ▸ hi_ab_k.1) ((show T.a + 1 = 5 by omega) ▸ hi_a1) (hb6 ▸ hi_ab_k.2.1)
    (by rw [show (7 : ℕ) = T.nP - 1 by omega, ← hc3]; exact hi7)
    hkc_all hsp_common hse_c hse_u hse_v hse_vc hse_uc hse_sq0

include hmax in
private theorem StandardEndData.lem_l12_Pa1_deg4_s3_eq_c_lp2
    (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2) (hb2 : T.b = T.a + 2)
    {s₀ c u v : Fin T.nS} (hs₀_q : T.singSet s₀ ∈ E.singAtQ)
    (hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell - 1) (T.pSet (T.a + 1)) (T.singSet s₀))
    (hdeg_D0_4 : ∀ x ∈ T.pSet (T.a + 1) ∪ T.singSet s₀, T.toGraph.degree x = 4)
    (hsp0a1 : T.sp s₀ (T.a + 1) = false) (hi_a1 : T.intr (T.a + 1) = false)
    (hcu : c ≠ u) (hcv : c ≠ v) (huv : u ≠ v) (hc0 : c ≠ s₀) (hu0 : u ≠ s₀) (hv0 : v ≠ s₀)
    (hcnq : E.singQ ≠ some c) (hunq : E.singQ ≠ some u) (hvnq : E.singQ ≠ some v)
    (hS_eq : univ.filter (fun s : Fin T.nS ↦ T.sp s (T.a + 1)) = {c, u})
    (hT_eq : univ.filter (fun s : Fin T.nS ↦ T.singEdge s₀ s) = {c, v})
    (hsp_c : T.sp c (T.a + 1) = true) (hse_c : T.singEdge s₀ c = true)
    (hsp_u : T.sp u (T.a + 1) = true) (hse_u : T.singEdge s₀ u = false)
    (hsp_v : T.sp v (T.a + 1) = false) (hse_v : T.singEdge s₀ v = true)
    (hse_vc : T.singEdge v c = true) (hse_uc : T.singEdge u c = false)
    (hj0_ge3 : 3 ≤ E.q - T.ell - 1)
    (hsp_j1 : IsSplitPair T.toGraph (E.q - T.ell - 1 - 1) (T.singSet u) (T.singSet v))
    (hsp_j2 : IsSplitPair T.toGraph (E.q - T.ell - 1 - 2)
      (T.pSet (T.a + 1) ∪ T.singSet s₀) (T.singSet c))
    (hlp2 : 2 ≤ E.lp) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, hj0_lt, _, _, _, _⟩ := E.d_gt_ell_setup (by omega)
  obtain ⟨_, hs0_nq, hkc_a1, hsp_s0_p, hsp_s0_a, hsp_s0_b, hsp_other_ch0,
      _, _, _, _, _, _⟩ := E.l12_Pa1_setup hmax hd12 hb2 hs₀_q hsp_j0
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let j₀ := E.q - T.ell - 1
  let D₀ := T.pSet (T.a + 1) ∪ T.singSet s₀
  let M := T.singSet u ∪ T.singSet v
  let D₁ := D₀ ∪ T.singSet c
  let W := D₁ ∪ E.chainClass 0
  obtain ⟨hd1, hK_pos, hj0_ge6, hch0_eq, _, hi0, hi_ab_k,
      hc_counts, hc_sp_only, _, _, hdeg_D1_4, hdeg_W, hD1_cl_WM, hW_cl,
      hdisj_D1_ch0, hdisj_uv, hdisj_WM, hdisj_M_ch1, hW_j4, hM_j4, hch_j4, hch1_ne_W, hch1_ne_M,
      hsp_j4, _, _, gM_W, gM_M, _, _, hM_zero_c6, _,
      hsame_Mch1, hW_j5, hMch1_j5, _, _, _, _, _, hπ_j5⟩ :=
    E.l12_Pa1_deg4_s3_eq_c_setup hmax hd12 hb2 hs₀_q hsp_j0 hdeg_D0_4 hsp0a1 hi_a1
      hcu hcv huv hc0 hu0 hv0 hcnq hunq hvnq hS_eq hT_eq hsp_c hse_c hsp_u hse_u hsp_v hse_v
      hse_vc hse_uc hj0_ge3 hsp_j1 hsp_j2
  have hp0 : E.d - 1 - T.ell = 0 := by clear * - hd1; omega
  have hse_cs0 : T.singEdge c s₀ = true := (T.singEdge_symm c s₀).trans hse_c
  have hse_cv : T.singEdge c v = true := (T.singEdge_symm c v).trans hse_vc
  have hse_cu : T.singEdge c u = false := (T.singEdge_symm c u).trans hse_uc
  have hj5_lt : (j₀ - 5) + 1 < Fintype.card (LRVertex T) := by clear * - hj0_lt; dsimp [j₀]; omega
  obtain ⟨_, _, _, hCr_j5, _⟩ := splitClass_eq_union_of_isSplitPair hT.isLR hj5_lt
    (by rw [show (j₀ - 5) + 1 = j₀ - 4 by clear * - hj0_ge6; dsimp [j₀]; omega]; exact hsp_j4)
  have hCr_j5' : splitClass hT.isLR (j₀ - 5) hj5_lt = M ∪ E.chainClass 1 := by
    simpa only [Nat.add_sub_cancel] using hCr_j5
  have gch1_W : classDeg T.toGraph (E.chainClass 1) W = some 1 := by
    have gD : classDeg T.toGraph (E.chainClass 1) D₁ = some 0 :=
      classDeg_eq_some_iff.2 ⟨E.chainClass_nonempty hK_pos, fun y hy ↦
        degInto_eq_zero_iff.2 fun w hw hadj ↦ by
          have hw' := (adj_mem_and_degInto_zero_of_degInto_eq_degree
            ((hD1_cl_WM w hw).trans (hdeg_D1_4 w hw).symm)).1 y hadj.symm
          exact Finset.disjoint_left.1 (disjoint_union_left.2
            ⟨disjoint_of_mem_colorPartition hW_j4 (hch_j4 1 le_rfl hK_pos) hch1_ne_W.symm,
             disjoint_of_mem_colorPartition hM_j4 (hch_j4 1 le_rfl hK_pos) hch1_ne_M.symm⟩)
            hw' hy⟩
    have g0 : classDeg T.toGraph (E.chainClass 1) (E.chainClass 0) = some 1 := by
      have := (E.chainClass_consec hmax (m := 0) hK_pos).2
      simpa [show 0 < E.lp by omega] using this
    simpa only [Nat.zero_add] using classDeg_union_right hdisj_D1_ch0 gD g0
  have hu_Mch1_W : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 5) hj5_lt) W := by
    rw [hCr_j5']; exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
      gM_W gch1_W (by decide)
  have gM_ch1 := hM_zero_c6 1 le_rfl (by omega)
  have gch1_M : classDeg T.toGraph (E.chainClass 1) M = some 0 :=
    classDeg_eq_some_iff.2 ⟨E.chainClass_nonempty hK_pos, fun y hy ↦
      degInto_eq_zero_iff.2 fun w hw hadj ↦ by
        have g0 := (classDeg_eq_some_iff.1 gM_ch1).2 w hw
        have hm : y ∈ T.toGraph.neighborFinset w ∩ E.chainClass 1 :=
          mem_inter.2 ⟨(T.toGraph.mem_neighborFinset w y).2 hadj.symm, hy⟩
        have := card_pos.2 ⟨y, hm⟩; rw [degInto_eq_card_inter] at g0; omega⟩
  have hch1_c6 : E.chainClass 1 = T.c6 E.d E.c (E.lp - 1) := by
    simp [StandardEndData.chainClass_eq_ite, show 1 ≤ E.lp by omega]
  have hch2_c6 : E.chainClass 2 = T.c6 E.d E.c (E.lp - 2) := by
    simp [StandardEndData.chainClass_eq_ite, hlp2]
  obtain ⟨g1_self, hdeg_ch1, hi_d1, hi_n1, hk_d1, hk_c1, hk_n1, hsp_d1, hsp_c1, hsp_n1⟩ :=
    E.obs_degree_middle6 hmax (h := E.lp - 1) (by omega) (by omega)
  have gM_ch2 := hM_zero_c6 2 (by omega) hlp2
  have gch1_ch2 : classDeg T.toGraph (E.chainClass 1) (E.chainClass 2) = some 1 := by
    have := (E.chainClass_consec hmax (m := 1) (by omega)).1
    have hstep1 : E.chainStepDeg 1 = 1 := by
      simp [StandardEndData.chainStepDeg_eq_ite, show 1 < E.lp by omega]
    simpa [hstep1] using this
  have hch2_j5 : E.chainClass 2 ∈ colorPartition T.toGraph (j₀ - 5) := by
    rw [hπ_j5]
    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_,
      hch_j4 2 (by omega) (by omega)⟩⟩)
    · have := E.chainClass_inj (by omega) (by omega) e; omega
    · have := congrArg Finset.card e; have := E.card_chainClass_ge_three (m := 2) (by omega)
      rw [card_union_of_disjoint hdisj_uv, T.card_singSet, T.card_singSet] at *; omega
  have hW_ne_ch2 : W ≠ E.chainClass 2 := fun e ↦ by
    have hm : (.inr c : LRVertex T) ∈ E.chainClass 2 :=
      e ▸ mem_union_left _ (mem_union_right _ (mem_singleton_self _))
    rw [hch2_c6] at hm
    simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr, or_self] at hm
  have hu_Mch1_ch2 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 5) hj5_lt)
      (E.chainClass 2) := by
    rw [hCr_j5']; exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
      gM_ch2 gch1_ch2 (by decide)
  obtain ⟨hsp_j5, _, _⟩ := isSplitPair_of_two_unbalanced hT.isLR
    (by clear * - hj0_ge6; dsimp [j₀]; omega) hj5_lt hW_j5 hch2_j5 hW_ne_ch2 hu_Mch1_W hu_Mch1_ch2
  have huv_eq_im : T.singEdge u v = T.intr (E.c + (E.lp - 1)) := by
    have hbal : IsBalancedWrt T.toGraph (M ∪ E.chainClass 1) (M ∪ E.chainClass 1) := by
      by_contra hnb
      have hu := (isBalancedWrt_or_isUnbalancedWrt
        ⟨(Sum.inr u : LRVertex T), mem_union_left _ (mem_union_left _ (mem_singleton_self _))⟩
        _).resolve_left hnb
      have hiff := ((lem_work_backwards hT.isLR hT.hcard_gt1 hj5_lt).2
        (by clear * - hj0_ge6; dsimp [j₀]; omega) hsp_j5).1 _ hMch1_j5
      rw [hCr_j5'] at hiff
      rcases hiff.1 hu with e | e
      · exact Finset.disjoint_left.1 hdisj_WM
          (e ▸ mem_union_left _ (mem_union_left _ (mem_singleton_self _)))
          (mem_union_left _ (mem_singleton_self _))
      · have hm : (.inr u : LRVertex T) ∈ E.chainClass 2 :=
          e ▸ mem_union_left _ (mem_union_left _ (mem_singleton_self _))
        rw [hch2_c6] at hm
        simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr, or_self] at hm
    have he := eq_of_isBalancedWrt_of_subsets hbal subset_union_left subset_union_right
      (classDeg_union_right hdisj_M_ch1 gM_M gM_ch1)
      (classDeg_union_right hdisj_M_ch1 gch1_M (hch1_c6.symm ▸ g1_self))
    cases b1 : T.singEdge u v <;> cases b2 : T.intr (E.c + (E.lp - 1)) <;> simp [b1, b2] at he ⊢
  have hWch2_ne_univ : W ∪ E.chainClass 2 ≠ univ := fun e ↦ by
    have hm : (.inr u : LRVertex T) ∈ W ∪ E.chainClass 2 := e ▸ mem_univ _
    rcases mem_union.1 hm with hW' | h2
    · exact Finset.disjoint_left.1 hdisj_WM hW' (mem_union_left _ (mem_singleton_self _))
    · rw [hch2_c6] at h2; simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr,
      or_self] at h2
  have hdeg_ch2_4 : ∀ x ∈ E.chainClass 2, T.toGraph.degree x = 4 := by
    rcases isSplitPair_dichotomy hT.isLR (by clear * - hj0_ge6; dsimp [j₀]; omega)
      (by clear * - hj0_lt; dsimp [j₀]; omega) hsp_j5 with
      ⟨_, hu, _⟩ | ⟨_, _, hsame⟩
    · exact absurd hu hWch2_ne_univ
    · exact fun x hx ↦ (hsame x (mem_union_right _ hx) (.inr c)
        (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_singleton_self _))))).trans
        hc_counts.2.2
  have hlp_eq2 : E.lp = 2 := by
    by_contra hne2
    obtain ⟨y, hy⟩ := E.chainClass_nonempty (m := 2) (by omega)
    have hle := (E.obs_degree_middle6 hmax (h := E.lp - 2) (by omega) (by omega)).2.1 y
      (hch2_c6 ▸ hy)
    have h4 := hdeg_ch2_4 y hy
    cases b : T.intr (E.c + (E.lp - 2)) <;> simp [b] at hle <;> omega
  have ht1 : E.t = 1 := by
    rcases E.ht with ht0 | ht1
    · exfalso
      obtain ⟨y, hy⟩ := E.chainClass_nonempty (m := 2) (by omega)
      have hy6 : y ∈ T.c6 E.d E.c (E.lp - 2) := hch2_c6 ▸ hy
      have h2 := (E.obs_degree_bottom6_t0 hmax (by omega) ht0).2.1 y
        (by simpa [hlp_eq2] using hy6)
      have h4 := hdeg_ch2_4 y hy; omega
    · exact ht1
  obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
  have hspec := E.ht1_spec sq hsq
  let M1 := T.pSet (E.c - 1) ∪ T.singSet sq
  have hch2_c60 : E.chainClass 2 = T.c6 E.d E.c 0 := by simpa [hlp_eq2] using hch2_c6
  have hch3_M1 : E.chainClass 3 = M1 := by
    simp [StandardEndData.chainClass_eq_ite, hlp_eq2, hsq, M1]
  obtain ⟨_, _, hdeg_b, hi_d0, hi_n0, hk_d0, hk_c0, hk_n0, hsp_d0, hsp_c0, hsp_n0, h1B⟩ :=
    E.obs_degree_bottom6_t1 hmax (by omega) hsq
  obtain ⟨y0, hy0⟩ := E.chainClass_nonempty (m := 2) (by omega)
  have h4_y0 := (hdeg_ch2_4 y0 hy0).symm.trans (hdeg_b y0 (hch2_c60 ▸ hy0))
  have hsp_sqc : T.sp sq E.c = true := by
    cases b1 : T.sp sq E.c <;> cases b2 : T.intr E.c <;> simp [b1, b2] at h4_y0 ⊢
  have hic_t : T.intr E.c = true := by
    cases b2 : T.intr E.c <;> simp [hsp_sqc, b2] at h4_y0 ⊢
  obtain ⟨hdeg_M1, hi_cm1, hspc_cm1, _, hsp_sq_o, hse_sq0⟩ := h1B hsp_sqc
  have hsp_sqd : T.sp sq (E.d - 1) = true := hspec.2.2.2.2.2.2.1.trans hsp_sqc
  have hnP11 : T.nP = 11 := by clear * - hd1 hlp_eq2 ht1 hlp_eq hc_eq ha_eq hb2 hbl; omega
  have ha6 : T.a = 6 := by clear * - hd1 hlp_eq2 ht1 hlp_eq hc_eq ha_eq; omega
  have hb8 : T.b = 8 := by clear * - ha6 hb2; omega
  have hc4 : E.c = 4 := by clear * - hd1 hlp_eq2 ht1 hlp_eq hc_eq; omega
  have hd_m1 : E.d - 1 = 2 := by clear * - hd1 hlp_eq2 hlp_eq; omega
  have hd_m2 : E.d - 1 - (E.lp - 1) = 1 := by clear * - hd_m1 hlp_eq2; omega
  have hc_m1 : E.c - 1 = 3 := by clear * - hc4; omega
  have hc_p1 : E.c + (E.lp - 1) = 5 := by clear * - hc4 hlp_eq2; omega
  have hn_m1 : T.nP - 1 = 10 := by clear * - hnP11; omega
  have hn_m2 : T.nP - 1 - (E.lp - 1) = 9 := by clear * - hn_m1 hlp_eq2; omega
  have hk_310 : T.k22 3 10 = true := by
    have := hspec.2.2.2.2.1; rw [hc_m1, hn_m1, hsp_sqc] at this; exact this
  have hM_deg_eq : ∀ x ∈ M, T.toGraph.degree x = 2 + (T.singEdge u v).toNat := fun x hx ↦ by
    obtain ⟨y, hy⟩ := E.chainClass_nonempty (m := 1) hK_pos
    have := (hsame_Mch1 x (mem_union_left _ hx) y (mem_union_right _ hy)).trans
      (hdeg_ch1 y (hch1_c6 ▸ hy))
    rw [← huv_eq_im] at this; exact this
  let S_all := W ∪ M ∪ E.chainClass 1 ∪ E.chainClass 2 ∪ M1
  have hS_univ : S_all = univ := by
    by_contra hne
    refine not_degInto_eq_degree_of_isLongRefinement hT.isLR
      ⟨.inr sq, mem_union_right _ (mem_union_right _ (mem_singleton_self _))⟩ hne fun x hx ↦ ?_
    rcases mem_union.1 hx with h12 | hxM1
    · rcases mem_union.1 h12 with h1 | hx2
      · rcases mem_union.1 h1 with hWM | hx1
        · rcases mem_union.1 hWM with hxW | hxM
          · exact le_antisymm (degInto_le_degree _ _)
              (((hW_cl x hxW).trans (hdeg_W x hxW).symm).ge.trans
                (degInto_mono (G := T.toGraph) (subset_union_left.trans subset_union_left) x))
          · have hd : degInto T.toGraph (W ∪ M) x = 2 + (T.singEdge u v).toNat := by
              rw [degInto_union hdisj_WM, (classDeg_eq_some_iff.1 gM_W).2 x hxM,
                (classDeg_eq_some_iff.1 gM_M).2 x hxM]
            exact le_antisymm (degInto_le_degree _ _)
              ((hd.trans (hM_deg_eq x hxM).symm).ge.trans
                (degInto_mono (G := T.toGraph)
                  (subset_union_left.trans (subset_union_left.trans subset_union_left)) x))
        · refine degInto_eq_degree_of_adj_mem fun w hadj ↦ ?_
          have hmem := E.adj_mem_chainClass_neighbors hmax (k := 1) le_rfl (by omega) hx1 hadj
          simp only [show 1 < E.lp + E.t by omega, ↓reduceIte, mem_union] at hmem
          rcases hmem with (h0 | h1') | h2
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
              (mem_union_right _ h0))))
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h1'))
          · exact mem_union_left _ (mem_union_right _ h2)
      · refine degInto_eq_degree_of_adj_mem fun w hadj ↦ ?_
        have hmem := E.adj_mem_chainClass_neighbors hmax (k := 2) (by omega) (by omega) hx2 hadj
        simp only [show 2 < E.lp + E.t by omega, ↓reduceIte, mem_union] at hmem
        rcases hmem with (h1' | h2') | h3
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h1'))
        · exact mem_union_left _ (mem_union_right _ h2')
        · exact mem_union_right _ (by
            have h := hch3_M1; simp only [M1,
              LRTemplate.singSet_eq_singleton] at h; rw [← h]; exact h3)
    · have gM1_ch2 : classDeg T.toGraph M1 (E.chainClass 2) = some 4 := by
        rw [hch2_c60]; simpa [M1, hsp_sqc] using hspec.2.2.2.2.2.2.2.2.2.1
      exact le_antisymm (degInto_le_degree _ _)
        ((((classDeg_eq_some_iff.1 gM1_ch2).2 x hxM1).trans (hdeg_M1 x hxM1).symm).ge.trans
          (degInto_mono (G := T.toGraph) (subset_union_right.trans subset_union_left) x))
  have hsq_ne : sq ≠ s₀ ∧ sq ≠ c ∧ sq ≠ u ∧ sq ≠ v :=
    ⟨fun e ↦ hs0_nq (e ▸ hsq), fun e ↦ hcnq (e ▸ hsq),
     fun e ↦ hunq (e ▸ hsq), fun e ↦ hvnq (e ▸ hsq)⟩
  have hcov : ∀ s : Fin T.nS, s = s₀ ∨ s = c ∨ s = u ∨ s = v ∨ s = sq := fun s ↦ by
    have hm : (.inr s : LRVertex T) ∈ S_all := hS_univ ▸ mem_univ _
    simp only [S_all, W, D₁, D₀, hch0_eq, LRTemplate.c4_eq_union, M, hch1_c6, hch2_c60,
      LRTemplate.c6_eq_union,
      M1, mem_union, not_mem_pSet_inr, or_self, false_or, or_false] at hm
    rcases hm with (((h | h) | (h | h)) | h)
    · exact Or.inl (Sum.inr.inj (mem_singleton.1 h))
    · exact Or.inr (Or.inl (Sum.inr.inj (mem_singleton.1 h)))
    · exact Or.inr (Or.inr (Or.inl (Sum.inr.inj (mem_singleton.1 h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Sum.inr.inj (mem_singleton.1 h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Sum.inr.inj (mem_singleton.1 h)))))
  let σ : Fin T.nS ≃ Fin 5 :=
    { toFun := fun s ↦ if s = s₀ then 0 else if s = c then 1 else if s = u then 2 else
        if s = v then 3 else 4
      invFun := fun i ↦ if i.1 = 0 then s₀ else if i.1 = 1 then c else if i.1 = 2 then u else
        if i.1 = 3 then v else sq
      left_inv := fun s ↦ by
        rcases hcov s with rfl | rfl | rfl | rfl | rfl <;>
          simp [hc0, hu0, hv0, hsq_ne.1, hcu.symm, hcv.symm, hsq_ne.2.1, huv.symm,
            hsq_ne.2.2.1, hsq_ne.2.2.2]
      right_inv := fun i ↦ by
        fin_cases i <;>
          simp [hc0, hu0, hv0, hsq_ne.1, hcu.symm, hcv.symm, hsq_ne.2.1, huv.symm,
            hsq_ne.2.2.1, hsq_ne.2.2.2] }
  have hσ : σ s₀ = 0 ∧ σ c = 1 ∧ σ u = 2 ∧ σ v = 3 ∧ σ sq = 4 :=
    ⟨by simp [σ], by simp [σ, hc0], by simp [σ, hu0, hcu.symm],
      by simp [σ, hv0, hcv.symm, huv.symm],
      by simp [σ, hsq_ne.1, hsq_ne.2.1, hsq_ne.2.2.1, hsq_ne.2.2.2]⟩
  have hsp_c_ne : ∀ k < 11, k ≠ 7 → T.sp c k = false := fun k hk hne ↦ by
    cases b : T.sp c k
    · rfl
    · exact absurd ((hc_sp_only k (by omega) b).trans (by omega)) hne
  have hkc_common : ∀ i < 11, ∀ j < 11,
      ¬ ((i ≤ j + 1 ∧ j ≤ i + 1) ∨ (i = 0 ∧ (j = 6 ∨ j = 8)) ∨ (j = 0 ∧ (i = 6 ∨ i = 8))) →
      T.k22 i j = decide ((i, j) ∈ [(3, 10)] ∨ (j, i) ∈ [(3, 10)]) := fun i hi j hj hnc ↦ by
    have hkc10_only : ∀ m < 11, T.k22 10 m = true → m = 3 := fun m hm hk ↦ by
      have hk10_1 : T.k22Count 10 = 1 := by simpa [hn_m1, hsp_sqc] using hk_n0
      by_contra hne3
      have hsub : ({3, m} : Finset ℕ) ⊆ (range T.nP).filter (fun k ↦ T.k22 10 k) := by
        intro k hk'; simp only [mem_insert, mem_singleton] at hk'
        rcases hk' with rfl | rfl
        · exact mem_filter.2 ⟨mem_range.2 (by omega), (T.k22_symm 10 3).trans hk_310⟩
        · exact mem_filter.2 ⟨mem_range.2 (by omega), hk⟩
      have := card_le_card hsub; rw [card_pair (Ne.symm hne3)] at this
      simp only [LRTemplate.k22Count_eq_card] at hk10_1; omega
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
      i = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [(hT.k22_zero_at_zero hmax j).1]; simp
    · rw [(T.k22Count_eq_zero_iff _).1 (hd_m2 ▸ hk_d1) j]; simp
    · rw [(T.k22Count_eq_zero_iff _).1 (hd_m1 ▸ hk_d0) j]; simp
    · by_cases hj10 : j = 10
      · subst hj10; simp [hk_310]
      · have hkf : T.k22 3 j = false := by
          cases b : T.k22 3 j
          · rfl
          · exfalso
            have hkc3_le := hT.k22Count_le_one hmax 3
            have hsub : ({10, j} : Finset ℕ) ⊆ (range T.nP).filter (fun k ↦ T.k22 3 k) := by
              intro k hk'; simp only [mem_insert, mem_singleton] at hk'
              rcases hk' with rfl | rfl
              · exact mem_filter.2 ⟨mem_range.2 (by omega), hk_310⟩
              · exact mem_filter.2 ⟨mem_range.2 (by omega), b⟩
            have := card_le_card hsub; rw [card_pair (Ne.symm hj10)] at this
            simp only [LRTemplate.k22Count_eq_card] at hkc3_le; omega
        rw [hkf]; simp [hj10]
    · rw [(T.k22Count_eq_zero_iff _).1 (hc4 ▸ hk_c0) j]; simp
    · rw [(T.k22Count_eq_zero_iff _).1 (hc_p1 ▸ hk_c1) j]; simp
    · rw [show T.k22 6 j = false by rw [← ha6]; exact (hT.k22_zero_at_a hmax j).1]; simp
    · rw [show T.k22 7 j = false by
        rw [show (7 : ℕ) = T.a + 1 by omega]; exact (T.k22Count_eq_zero_iff (T.a + 1)).1 hkc_a1 j]
      simp
    · rw [show T.k22 8 j = false by
        rw [← hb8]; exact (hT.k22_zero_at_b_of_ell_pos hmax (by omega) j).1]
      simp
    · rw [(T.k22Count_eq_zero_iff _).1 (hn_m2 ▸ hk_n1) j]; simp
    · by_cases hj3 : j = 3
      · subst hj3; simp [(T.k22_symm 10 3).trans hk_310]
      · have hkf : T.k22 10 j = false := by
          cases b : T.k22 10 j
          · rfl
          · exact absurd (hkc10_only j hj b) hj3
        rw [hkf]; simp [hj3]
  have hsp_common : ∀ (s : Fin T.nS) (i : ℕ), i < 11 →
      T.sp s i = decide (((σ s).1, i) ∈ [(0, 0), (1, 7), (2, 7), (4, 2), (4, 4)]) := by
    intro s i hi
    have hsp_other_f : ∀ t : Fin T.nS, t ≠ sq →
        T.sp t 1 = false ∧ T.sp t 2 = false ∧ T.sp t 3 = false ∧ T.sp t 4 = false ∧
        T.sp t 5 = false ∧ T.sp t 9 = false ∧ T.sp t 10 = false := fun t hne ↦ by
      refine ⟨(T.spCount_eq_zero_iff _).1 (hd_m2 ▸ hsp_d1) t,
        ?_, (T.spCount_eq_zero_iff _).1 (hc_m1 ▸ hspc_cm1) t, ?_,
        (T.spCount_eq_zero_iff _).1 (hc_p1 ▸ hsp_c1) t,
        (T.spCount_eq_zero_iff _).1 (hn_m2 ▸ hsp_n1) t,
        (T.spCount_eq_zero_iff _).1 (by simpa [hn_m1, hsp_sqc] using hsp_n0) t⟩
      · cases b : T.sp t 2
        · rfl
        · exact absurd (T.eq_of_spCount_eq_one (by simpa [hd_m1, hsp_sqc] using hsp_d0) b
            (hd_m1 ▸ hsp_sqd)) hne
      · cases b : T.sp t 4
        · rfl
        · exact absurd (T.eq_of_spCount_eq_one
            (by have h := hsp_c0; rw [hsp_sqc, hc4] at h; exact h) b (hc4 ▸ hsp_sqc)) hne
    rcases hcov s with hs | hs | hs | hs | hs
    · rw [hs, hσ.1]; obtain ⟨f1, f2, f3, f4, f5, f9, f10⟩ := hsp_other_f s₀ hsq_ne.1.symm
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
        i = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp0 ▸ hsp_s0_p]
      · simp [f1]
      · simp [f2]
      · simp [f3]
      · simp [f4]
      · simp [f5]
      · simp [ha6 ▸ hsp_s0_a]
      · simp [(show T.a + 1 = 7 by omega) ▸ hsp0a1]
      · simp [hb8 ▸ hsp_s0_b]
      · simp [f9]
      · simp [f10]
    · rw [hs, hσ.2.1]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
        i = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hsp_c_ne 0 (by omega) (by decide)]
      · simp [hsp_c_ne 1 (by omega) (by decide)]
      · simp [hsp_c_ne 2 (by omega) (by decide)]
      · simp [hsp_c_ne 3 (by omega) (by decide)]
      · simp [hsp_c_ne 4 (by omega) (by decide)]
      · simp [hsp_c_ne 5 (by omega) (by decide)]
      · simp [hsp_c_ne 6 (by omega) (by decide)]
      · simp [(show T.a + 1 = 7 by omega) ▸ hsp_c]
      · simp [hsp_c_ne 8 (by omega) (by decide)]
      · simp [hsp_c_ne 9 (by omega) (by decide)]
      · simp [hsp_c_ne 10 (by omega) (by decide)]
    · rw [hs, hσ.2.2.1]; obtain ⟨f1, f2, f3, f4, f5, f9, f10⟩ := hsp_other_f u hsq_ne.2.2.1.symm
      obtain ⟨u0, ua, ub⟩ := hsp_other_ch0 u hu0 hunq
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
        i = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp0 ▸ u0]
      · simp [f1]
      · simp [f2]
      · simp [f3]
      · simp [f4]
      · simp [f5]
      · simp [ha6 ▸ ua]
      · simp [(show T.a + 1 = 7 by omega) ▸ hsp_u]
      · simp [hb8 ▸ ub]
      · simp [f9]
      · simp [f10]
    · rw [hs, hσ.2.2.2.1]; obtain ⟨f1, f2, f3, f4, f5, f9, f10⟩ := hsp_other_f v hsq_ne.2.2.2.symm
      obtain ⟨v0, va, vb⟩ := hsp_other_ch0 v hv0 hvnq
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
        i = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp0 ▸ v0]
      · simp [f1]
      · simp [f2]
      · simp [f3]
      · simp [f4]
      · simp [f5]
      · simp [ha6 ▸ va]
      · simp [(show T.a + 1 = 7 by omega) ▸ hsp_v]
      · simp [hb8 ▸ vb]
      · simp [f9]
      · simp [f10]
    · rw [hs, hσ.2.2.2.2]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
        i = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hsp_sq_o 0 (by omega) (by omega)]
      · simp [hsp_sq_o 1 (by omega) (by omega)]
      · simp [hd_m1 ▸ hsp_sqd]
      · simp [hsp_sq_o 3 (by omega) (by omega)]
      · simp [hc4 ▸ hsp_sqc]
      · simp [hsp_sq_o 5 (by omega) (by omega)]
      · simp [hsp_sq_o 6 (by omega) (by omega)]
      · simp [hsp_sq_o 7 (by omega) (by omega)]
      · simp [hsp_sq_o 8 (by omega) (by omega)]
      · simp [hsp_sq_o 9 (by omega) (by omega)]
      · simp [hsp_sq_o 10 (by omega) (by omega)]
  have hse_us0 : T.singEdge u s₀ = false := (T.singEdge_symm u s₀).trans hse_u
  have hse_vs0 : T.singEdge v s₀ = true := (T.singEdge_symm v s₀).trans hse_v
  have hse_vu : T.singEdge v u = T.singEdge u v := T.singEdge_symm v u
  have hse_to_sq : ∀ s, T.singEdge s sq = false := fun s ↦ (T.singEdge_symm s sq).trans (hse_sq0 s)
  cases huv_b : T.singEdge u v
  · have hi5 : T.intr 5 = false := by
      have := huv_eq_im; rw [huv_b, hc_p1] at this; exact this.symm
    refine IsClassifiedMax4.of_sporadic24 18 (by decide) ?_
    simp only [sporadicDeg24_eq_cases]
    refine T.iso_mkLRTemplate hnP11 ha6 hb8 σ ?_ hkc_common hsp_common ?_
    · intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
        i = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hi0]
      · simp [hd_m2 ▸ hi_d1, hc_p1, hi5]
      · simp [hd_m1 ▸ hi_d0, hic_t]
      · simp [hc_m1 ▸ hi_cm1]
      · simp [hc4 ▸ hic_t]
      · simp [hi5]
      · simp [ha6 ▸ hi_ab_k.1]
      · simp [(show T.a + 1 = 7 by omega) ▸ hi_a1]
      · simp [hb8 ▸ hi_ab_k.2.1]
      · simp [hn_m2 ▸ hi_n1, hc_p1, hi5]
      · simp [hn_m1 ▸ hi_n0, hic_t]
    · intro s₁ s₂ hne
      rcases hcov s₁ with h1 | h1 | h1 | h1 | h1 <;>
        rcases hcov s₂ with h2 | h2 | h2 | h2 | h2 <;>
        rw [h1, h2] at hne ⊢
      all_goals first
        | exact absurd rfl hne
        | simp [hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2.1, hσ.2.2.2.2, hse_c, hse_cs0, hse_u, hse_us0,
            hse_v, hse_vs0, hse_cu, hse_uc, hse_cv, hse_vc, hse_vu, huv_b, hse_sq0, hse_to_sq]
  · have hi5 : T.intr 5 = true := by
      have := huv_eq_im; rw [huv_b, hc_p1] at this; exact this.symm
    refine IsClassifiedMax4.of_sporadic34 17 (by decide) ?_
    simp only [sporadicDeg34_eq_cases]
    refine T.iso_mkLRTemplate hnP11 ha6 hb8 σ ?_ hkc_common hsp_common ?_
    · intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
        i = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hi0]
      · simp [hd_m2 ▸ hi_d1, hc_p1, hi5]
      · simp [hd_m1 ▸ hi_d0, hic_t]
      · simp [hc_m1 ▸ hi_cm1]
      · simp [hc4 ▸ hic_t]
      · simp [hi5]
      · simp [ha6 ▸ hi_ab_k.1]
      · simp [(show T.a + 1 = 7 by omega) ▸ hi_a1]
      · simp [hb8 ▸ hi_ab_k.2.1]
      · simp [hn_m2 ▸ hi_n1, hc_p1, hi5]
      · simp [hn_m1 ▸ hi_n0, hic_t]
    · intro s₁ s₂ hne
      rcases hcov s₁ with h1 | h1 | h1 | h1 | h1 <;>
        rcases hcov s₂ with h2 | h2 | h2 | h2 | h2 <;>
        rw [h1, h2] at hne ⊢
      all_goals first
        | exact absurd rfl hne
        | simp [hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2.1, hσ.2.2.2.2, hse_c, hse_cs0, hse_u, hse_us0,
            hse_v, hse_vs0, hse_cu, hse_uc, hse_cv, hse_vc, hse_vu, huv_b, hse_sq0, hse_to_sq]

include hmax in
/-- Positive-`E.lp` subcase (`1 ≤ E.lp`) of the `s₃ = c` classification in **Lemma 5.11**. -/
theorem StandardEndData.lem_l12_Pa1_deg4_s3_eq_c_lp_pos
    (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2) (hb2 : T.b = T.a + 2)
    {s₀ c u v : Fin T.nS} (hs₀_q : T.singSet s₀ ∈ E.singAtQ)
    (hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell - 1) (T.pSet (T.a + 1)) (T.singSet s₀))
    (hdeg_D0_4 : ∀ x ∈ T.pSet (T.a + 1) ∪ T.singSet s₀, T.toGraph.degree x = 4)
    (hsp0a1 : T.sp s₀ (T.a + 1) = false) (hi_a1 : T.intr (T.a + 1) = false)
    (hcu : c ≠ u) (hcv : c ≠ v) (huv : u ≠ v) (hc0 : c ≠ s₀) (hu0 : u ≠ s₀) (hv0 : v ≠ s₀)
    (hcnq : E.singQ ≠ some c) (hunq : E.singQ ≠ some u) (hvnq : E.singQ ≠ some v)
    (hS_eq : univ.filter (fun s : Fin T.nS ↦ T.sp s (T.a + 1)) = {c, u})
    (hT_eq : univ.filter (fun s : Fin T.nS ↦ T.singEdge s₀ s) = {c, v})
    (hsp_c : T.sp c (T.a + 1) = true) (hse_c : T.singEdge s₀ c = true)
    (hsp_u : T.sp u (T.a + 1) = true) (hse_u : T.singEdge s₀ u = false)
    (hsp_v : T.sp v (T.a + 1) = false) (hse_v : T.singEdge s₀ v = true)
    (hse_vc : T.singEdge v c = true) (hse_uc : T.singEdge u c = false)
    (hj0_ge3 : 3 ≤ E.q - T.ell - 1)
    (hsp_j1 : IsSplitPair T.toGraph (E.q - T.ell - 1 - 1) (T.singSet u) (T.singSet v))
    (hsp_j2 : IsSplitPair T.toGraph (E.q - T.ell - 1 - 2)
      (T.pSet (T.a + 1) ∪ T.singSet s₀) (T.singSet c))
    (hlp_pos : 1 ≤ E.lp) :
    IsClassifiedMax4 T.toGraph := by
  by_cases hlp1 : E.lp = 1
  · rcases E.ht with ht0 | ht1
    · exact E.lem_l12_Pa1_deg4_s3_eq_c_lp1_t0 hmax hd12 hb2 hs₀_q hsp_j0 hdeg_D0_4 hsp0a1 hi_a1
        hcu hcv huv hc0 hu0 hv0 hcnq hunq hvnq hS_eq hT_eq hsp_c hse_c hsp_u hse_u hsp_v hse_v
        hse_vc hse_uc hj0_ge3 hsp_j1 hsp_j2 hlp1 ht0
    · exact E.lem_l12_Pa1_deg4_s3_eq_c_lp1_t1 hmax hd12 hb2 hs₀_q hsp_j0 hdeg_D0_4 hsp0a1 hi_a1
        hcu hcv huv hc0 hu0 hv0 hcnq hunq hvnq hS_eq hT_eq hsp_c hse_c hsp_u hse_u hsp_v hse_v
        hse_vc hse_uc hj0_ge3 hsp_j1 hsp_j2 hlp1 ht1
  · exact E.lem_l12_Pa1_deg4_s3_eq_c_lp2 hmax hd12 hb2 hs₀_q hsp_j0 hdeg_D0_4 hsp0a1 hi_a1
      hcu hcv huv hc0 hu0 hv0 hcnq hunq hvnq hS_eq hT_eq hsp_c hse_c hsp_u hse_u hsp_v hse_v
      hse_vc hse_uc hj0_ge3 hsp_j1 hsp_j2 (by omega)

include hmax in
/-- Complete classification of the `deg(D₀) = 4, sp s₀ (a+1) = false, intr (a+1) = false, s₃ = c`
subcase of **Lemma 5.11** (`lem:Pa+1sing`, `main.tex:1314-1345`), yielding `sporadicDeg24 16..18`
and `sporadicDeg34 15..17`. -/
theorem StandardEndData.lem_l12_Pa1_deg4_s3_eq_c
    (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2) (hb2 : T.b = T.a + 2)
    {s₀ c u v : Fin T.nS} (hs₀_q : T.singSet s₀ ∈ E.singAtQ)
    (hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell - 1) (T.pSet (T.a + 1)) (T.singSet s₀))
    (hdeg_D0_4 : ∀ x ∈ T.pSet (T.a + 1) ∪ T.singSet s₀, T.toGraph.degree x = 4)
    (hsp0a1 : T.sp s₀ (T.a + 1) = false) (hi_a1 : T.intr (T.a + 1) = false)
    (hcu : c ≠ u) (hcv : c ≠ v) (huv : u ≠ v) (hc0 : c ≠ s₀) (hu0 : u ≠ s₀) (hv0 : v ≠ s₀)
    (hcnq : E.singQ ≠ some c) (hunq : E.singQ ≠ some u) (hvnq : E.singQ ≠ some v)
    (hS_eq : univ.filter (fun s : Fin T.nS ↦ T.sp s (T.a + 1)) = {c, u})
    (hT_eq : univ.filter (fun s : Fin T.nS ↦ T.singEdge s₀ s) = {c, v})
    (hsp_c : T.sp c (T.a + 1) = true) (hse_c : T.singEdge s₀ c = true)
    (hsp_u : T.sp u (T.a + 1) = true) (hse_u : T.singEdge s₀ u = false)
    (hsp_v : T.sp v (T.a + 1) = false) (hse_v : T.singEdge s₀ v = true)
    (hse_vc : T.singEdge v c = true) (hse_uc : T.singEdge u c = false)
    (hj0_ge3 : 3 ≤ E.q - T.ell - 1)
    (hsp_j1 : IsSplitPair T.toGraph (E.q - T.ell - 1 - 1) (T.singSet u) (T.singSet v))
    (hsp_j2 : IsSplitPair T.toGraph (E.q - T.ell - 1 - 2)
      (T.pSet (T.a + 1) ∪ T.singSet s₀) (T.singSet c)) :
    IsClassifiedMax4 T.toGraph := by
  by_cases hlp0 : E.lp = 0
  · exact E.lem_l12_Pa1_deg4_s3_eq_c_lp0 hmax hd12 hb2 hs₀_q hsp_j0 hdeg_D0_4 hsp0a1 hi_a1
      hcu hcv huv hc0 hu0 hv0 hcnq hunq hvnq hS_eq hT_eq hsp_c hse_c hsp_u hse_u hsp_v hse_v
      hse_vc hse_uc hj0_ge3 hsp_j1 hsp_j2 hlp0
  · exact E.lem_l12_Pa1_deg4_s3_eq_c_lp_pos hmax hd12 hb2 hs₀_q hsp_j0 hdeg_D0_4 hsp0a1 hi_a1
      hcu hcv huv hc0 hu0 hv0 hcnq hunq hvnq hS_eq hT_eq hsp_c hse_c hsp_u hse_u hsp_v hse_v
      hse_vc hse_uc hj0_ge3 hsp_j1 hsp_j2 (by omega)

end DGT11S3C

end Papers.arxiv_2510_20802
