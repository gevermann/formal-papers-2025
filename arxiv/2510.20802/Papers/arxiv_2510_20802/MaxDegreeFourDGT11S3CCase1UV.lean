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

public import Papers.arxiv_2510_20802.MaxDegreeFourDGT11S3CBase

/-!
# Section 5 Lemma 5.11 `s₃ = c` Case 1 Degree & Edge Reductions (`MaxDegreeFourDGT11S3CCase1UV`)

Proves `deg(M ∪ M₁) ≠ 4` and `singEdge u v = true` in the `E.lp = 0, E.t = 1` branch of the
`deg(D₀) = 4, s₃ = c` subcase of **Lemma 5.11** (`lem:Pa+1sing`, `main.tex:1314-1345`).
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DGT11S3CCase1UV

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

private lemma lt5_cases {i : ℕ} (hi : i < 5) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega

include hmax in
/-- Rules out `deg(M ∪ M₁) = 4` in Lemma 5.11 (`s₃ = c`, `E.lp = 0, E.t = 1`). -/
theorem lem_l12_Pa1_deg4_s3_eq_c_lp0_ne4
    {s₀ c u v sq : Fin T.nS} {j₀ : ℕ} {W M M1 : Finset (LRVertex T)}
    (ht1 : E.t = 1)
    (hnp5 : T.nP = 5) (ha_2 : T.a = 2) (hb_4 : T.b = 4) (hc2 : E.c = 2)
    (hp0 : E.d - 1 - T.ell = 0)
    (hM_eq : M = T.singSet u ∪ T.singSet v)
    (hM1_eq : M1 = T.pSet 1 ∪ T.singSet sq)
    (hsq : E.singQ = some sq) (hsq_ne : sq ≠ s₀ ∧ sq ≠ c ∧ sq ≠ u ∧ sq ≠ v)
    (huv : u ≠ v) (hu0 : u ≠ s₀) (hv0 : v ≠ s₀) (hunq : E.singQ ≠ some u)
    (hsp_a1_iff : ∀ s : Fin T.nS, T.sp s (T.a + 1) = true ↔ s = c ∨ s = u)
    (hse_s0_iff : ∀ s : Fin T.nS, T.singEdge s₀ s = true ↔ s = c ∨ s = v)
    (hsp_u : T.sp u (T.a + 1) = true) (hse_u : T.singEdge s₀ u = false)
    (hse_uc : T.singEdge u c = false)
    (hsp_other_ch0 : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.sp s (E.d - 1 - T.ell) = false ∧ T.sp s T.a = false ∧ T.sp s T.b = false)
    (ht1_props : E.t = 1 → ∀ sq' : Fin T.nS, E.singQ = some sq' →
      T.sp sq' (T.a + 1) = false ∧ T.sp s₀ (E.c - 1) = false ∧ T.singEdge sq' s₀ = false)
    (hc_se_only : ∀ s : Fin T.nS, T.singEdge c s = true → s = s₀ ∨ s = v)
    (hM_bal_sing : ∀ s : Fin T.nS, s ≠ s₀ → s ≠ c → s ≠ u → s ≠ v → E.singQ ≠ some s →
      T.singEdge u s = T.singEdge v s)
    (hW_card : 3 ≤ W.card) (hc_in_W : (.inr c : LRVertex T) ∈ W)
    (hW_no_sing : ∀ s : Fin T.nS, s ≠ s₀ → s ≠ c → (.inr s : LRVertex T) ∉ W)
    (hdeg_W : ∀ x ∈ W, T.toGraph.degree x = 4)
    (hW_cl : ∀ x ∈ W, degInto T.toGraph (W ∪ M ∪ M1) x = 4)
    (hdisj_uv : Disjoint (T.singSet u) (T.singSet v))
    (hdisj_WM : Disjoint W M) (hdisj_MM1 : Disjoint M M1)
    (gM_W : classDeg T.toGraph M W = some 2)
    (gM_M : classDeg T.toGraph M M = some (T.singEdge u v).toNat)
    (hM1_mod3 : ∀ sq' : Fin T.nS, E.singQ = some sq' → ∀ s : Fin T.nS, E.singQ ≠ some s →
      T.sp s (E.c - 1) = T.singEdge sq' s ∧
      degInto T.toGraph (T.pSet (E.c - 1) ∪ T.singSet sq') (.inr s) =
        3 * (T.sp s (E.c - 1)).toNat)
    (hsp_sq_0 : T.sp sq 0 = false) (hsp_sq_2 : T.sp sq 2 = false)
    (hsp_sq_3 : T.sp sq 3 = false) (hsp_sq_4 : T.sp sq 4 = true)
    (hsp_u1 : T.sp u 1 = false) (hse_squ : T.singEdge sq u = false)
    (hse_sqv : T.singEdge sq v = false)
    (gM_M1 : classDeg T.toGraph M M1 = some 0) (gM1_M : classDeg T.toGraph M1 M = some 0)
    (hj0_ge6 : 6 ≤ j₀) (hj5_lt : (j₀ - 5) + 1 < Fintype.card (LRVertex T))
    (hCr_j5' : splitClass hT.isLR (j₀ - 5) hj5_lt = M ∪ M1)
    (hW_j5 : W ∈ colorPartition T.toGraph (j₀ - 5))
    (hMM1_j5 : M ∪ M1 ∈ colorPartition T.toGraph (j₀ - 5))
    (hsing_j5 : ∀ s : Fin T.nS, s ≠ s₀ → s ≠ c → s ≠ u → s ≠ v → E.singQ ≠ some s →
      T.singSet s ∈ colorPartition T.toGraph (j₀ - 5))
    (hdeg_MM1_all : ∀ x ∈ M ∪ M1, T.toGraph.degree x = T.toGraph.degree (.inr sq))
    (hd4 : T.toGraph.degree (.inr sq) = 4) : False := by
  have ha2 := hT.ha2; have hab := hT.hab
  have hu_M : (.inr u : LRVertex T) ∈ M := by
    rw [hM_eq]; exact mem_union_left _ (mem_singleton_self _)
  have hsq_M1 : (.inr sq : LRVertex T) ∈ M1 := by
    rw [hM1_eq]; exact mem_union_right _ (mem_singleton_self _)
  have hMM1_card : 2 ≤ (M ∪ M1).card := by
    rw [card_union_of_disjoint hdisj_MM1, hM_eq, card_union_of_disjoint hdisj_uv,
      T.card_singSet, T.card_singSet]; omega
  have hdeg_M4 : ∀ x ∈ M, T.toGraph.degree x = 4 := fun x hx ↦
    (hdeg_MM1_all x (mem_union_left _ hx)).trans hd4
  have hM1_mod3' : ∀ s : Fin T.nS, E.singQ ≠ some s →
      T.sp s 1 = T.singEdge sq s ∧ degInto T.toGraph M1 (.inr s) = 3 * (T.sp s 1).toNat := by
    intro s hnq
    have h := hM1_mod3 sq hsq s hnq
    rw [show E.c - 1 = 1 by omega] at h
    rwa [hM1_eq]
  have hsq_sing_no_M : ∀ t : Fin T.nS, T.singEdge sq t = true →
      t ≠ s₀ ∧ t ≠ c ∧ t ≠ u ∧ t ≠ v ∧ t ≠ sq ∧ E.singQ ≠ some t ∧
      T.singEdge u t = false ∧ T.singEdge v t = false := fun t hse ↦ by
    have htsq : t ≠ sq := fun e ↦ by rw [e, T.singEdge_irrefl] at hse; cases hse
    have hnq : E.singQ ≠ some t := fun e ↦ htsq (Option.some.inj (hsq.symm.trans e)).symm
    have ht0 : t ≠ s₀ := fun e ↦ by rw [e, (ht1_props ht1 sq hsq).2.2] at hse; cases hse
    have htc : t ≠ c := fun e ↦ by
      rw [e] at hse
      rcases hc_se_only sq ((T.singEdge_symm c sq).trans hse) with h | h
      · exact hsq_ne.1 h
      · exact hsq_ne.2.2.2 h
    have htu : t ≠ u := fun e ↦ by rw [e, hse_squ] at hse; cases hse
    have htv : t ≠ v := fun e ↦ by rw [e, hse_sqv] at hse; cases hse
    have hbal := hM_bal_sing t ht0 htc htu htv hnq
    obtain ⟨hbe, hd3⟩ := hM1_mod3' t hnq
    rw [hse] at hbe; rw [hbe] at hd3
    have huf : T.singEdge u t = false := by
      cases bu : T.singEdge u t
      · rfl
      · exfalso
        have hv_t : T.singEdge v t = true := hbal.symm.trans bu
        have hsum := degInto_le_degree (G := T.toGraph) (M ∪ M1) (.inr t)
        rw [degInto_union hdisj_MM1, hd3, hM_eq, degInto_union hdisj_uv,
          (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab t u)).2
            (.inr t) (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab t v)).2
            (.inr t) (mem_singleton_self _),
          T.singEdge_symm t u, T.singEdge_symm t v, bu, hv_t] at hsum
        have hle4 := hmax (.inr t)
        simp only [Bool.toNat_true] at hsum; omega
    exact ⟨ht0, htc, htu, htv, htsq, hnq, huf, hbal.symm.trans huf⟩
  have hu_pc1 : T.singPairCount u = 1 := by
    have f : (range T.nP).filter (fun i ↦ T.sp u i) = {3} := by
      ext i; simp only [mem_filter, mem_range, mem_singleton]
      refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ (show T.a + 1 = 3 by omega) ▸ hsp_u⟩⟩
      obtain ⟨u0, ua, ub⟩ := hsp_other_ch0 u hu0 hunq
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · rw [hp0] at u0; rw [u0] at hs; cases hs
      · rw [hsp_u1] at hs; cases hs
      · rw [ha_2] at ua; rw [ua] at hs; cases hs
      · rfl
      · rw [hb_4] at ub; rw [ub] at hs; cases hs
    simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
  have hu_ss2 : T.singSingCount u = 2 := by
    have hdu := T.degree_sing_eq ha2 hab u
    have h4u := hdeg_M4 (.inr u) hu_M; omega
  have hu_sing_ok : ∀ t : Fin T.nS, T.singEdge u t = true →
      t ≠ s₀ ∧ t ≠ c ∧ t ≠ u ∧ t ≠ sq ∧ E.singQ ≠ some t := fun t hse ↦
    ⟨fun e ↦ (by rw [e, (T.singEdge_symm u s₀).trans hse_u] at hse; cases hse),
     fun e ↦ (by rw [e, hse_uc] at hse; cases hse),
     fun e ↦ (by rw [e, T.singEdge_irrefl] at hse; cases hse),
     fun e ↦ (by rw [e, (T.singEdge_symm u sq).trans hse_squ] at hse; cases hse),
     fun e ↦ by
       have he := Option.some.inj (hsq.symm.trans e)
       rw [← he, (T.singEdge_symm u sq).trans hse_squ] at hse; cases hse⟩
  cases hsp_sq1 : T.sp sq 1
  · -- `sp sq 1 = false`: `singPairCount sq = 1`, `singSingCount sq = 2` (`t₁ ≠ t₂`).
    have hspc1 : T.singPairCount sq = 1 := by
      have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {4} := by
        ext i; simp only [mem_filter, mem_range, mem_singleton]
        refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_sq_4⟩⟩
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl
        · rw [hsp_sq_0] at hs; cases hs
        · rw [hsp_sq1] at hs; cases hs
        · rw [hsp_sq_2] at hs; cases hs
        · rw [hsp_sq_3] at hs; cases hs
        · rfl
      simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
    have hss2 : T.singSingCount sq = 2 := by
      have := T.degree_sing_eq ha2 hab sq; omega
    obtain ⟨t₁, t₂, ht₁, ht₂, ht12⟩ := one_lt_card_iff.1 (by
      simp only [LRTemplate.singSingCount_eq_card] at hss2; omega :
      1 < (univ.filter (fun s : Fin T.nS ↦ T.singEdge sq s)).card)
    have hse1 : T.singEdge sq t₁ = true := (mem_filter.1 ht₁).2
    have hse2 : T.singEdge sq t₂ = true := (mem_filter.1 ht₂).2
    obtain ⟨h10, h1c, h1u, h1v, _, h1nq, h1uf, h1vf⟩ := hsq_sing_no_M t₁ hse1
    obtain ⟨h20, h2c, h2u, h2v, _, h2nq, h2uf, h2vf⟩ := hsq_sing_no_M t₂ hse2
    have hu_t : ∀ t : Fin T.nS, T.singEdge sq t = true →
        T.singEdge u t = false → T.singEdge v t = false →
        IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 5) hj5_lt) (T.singSet t) :=
      fun t hse huf _ ↦ by
        rw [hCr_j5', isUnbalancedWrt_iff]
        refine ⟨.inr u, mem_union_left _ hu_M, .inr sq, mem_union_right _ hsq_M1, ?_⟩
        rw [(classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab u t)).2
            (.inr u) (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab sq t)).2
            (.inr sq) (mem_singleton_self _), huf, hse]; decide
    cases huv_b : T.singEdge u v
    · obtain ⟨s', hs'⟩ :=
      card_pos.1 (by simp only [LRTemplate.singSingCount_eq_card] at hu_ss2; omega :
        0 < (univ.filter (fun s : Fin T.nS ↦ T.singEdge u s)).card)
      have hse_us' : T.singEdge u s' = true := (mem_filter.1 hs').2
      obtain ⟨hs'0, hs'c, hs'u, _, hs'nq⟩ := hu_sing_ok s' hse_us'
      have hs'v : s' ≠ v := fun e ↦ by rw [e, huv_b] at hse_us'; cases hse_us'
      have hs't1 : s' ≠ t₁ := fun e ↦ by rw [e, h1uf] at hse_us'; cases hse_us'
      have hs't2 : s' ≠ t₂ := fun e ↦ by rw [e, h2uf] at hse_us'; cases hse_us'
      have hsq_s'_f : T.singEdge sq s' = false := by
        cases b : T.singEdge sq s'
        · rfl
        · rw [(hsq_sing_no_M s' b).2.2.2.2.2.2.1] at hse_us'; cases hse_us'
      have hu_s' : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 5) hj5_lt)
          (T.singSet s') := by
        rw [hCr_j5', isUnbalancedWrt_iff]
        refine ⟨.inr u, mem_union_left _ hu_M, .inr sq, mem_union_right _ hsq_M1, ?_⟩
        rw [(classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab u s')).2
            (.inr u) (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab sq s')).2
            (.inr sq) (mem_singleton_self _), hse_us', hsq_s'_f]; decide
      exact not_three_unbalanced hT.isLR (by clear * - hj0_ge6; omega) hj5_lt
        (hsing_j5 t₁ h10 h1c h1u h1v h1nq) (hsing_j5 t₂ h20 h2c h2u h2v h2nq)
        (hsing_j5 s' hs'0 hs'c hs'u hs'v hs'nq)
        (fun e ↦ ht12 (T.singSet_inj e)) (fun e ↦ hs't1 (T.singSet_inj e).symm)
        (fun e ↦ hs't2 (T.singSet_inj e).symm)
        (hu_t t₁ hse1 h1uf h1vf) (hu_t t₂ hse2 h2uf h2vf) hu_s'
    · -- `singEdge u v = true`: `M ∪ M1` unbalanced wrt `{t₁}`, `{t₂}`, and `M ∪ M1`!
      have hu_self : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 5) hj5_lt) (M ∪ M1) := by
        rw [hCr_j5', isUnbalancedWrt_iff]
        refine ⟨.inr u, mem_union_left _ hu_M, .inr sq, mem_union_right _ hsq_M1, ?_⟩
        rw [degInto_union hdisj_MM1, degInto_union hdisj_MM1,
          (classDeg_eq_some_iff.1 gM_M).2 (.inr u) hu_M,
          (classDeg_eq_some_iff.1 gM_M1).2 (.inr u) hu_M,
          (classDeg_eq_some_iff.1 gM1_M).2 (.inr sq) hsq_M1, hM1_eq,
          degInto_union (T.pSet_disjoint_singSet 1 sq),
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 1)
            (by omega) sq).2).2 (.inr sq) (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab sq sq)).2
            (.inr sq) (mem_singleton_self _), hsp_sq1, huv_b, T.singEdge_irrefl]; decide
      exact not_three_unbalanced hT.isLR (by clear * - hj0_ge6; omega) hj5_lt
        (hsing_j5 t₁ h10 h1c h1u h1v h1nq) (hsing_j5 t₂ h20 h2c h2u h2v h2nq) hMM1_j5
        (fun e ↦ ht12 (T.singSet_inj e))
        (fun e ↦ by have hc := congrArg Finset.card e; rw [T.card_singSet] at hc; omega)
        (fun e ↦ by have hc := congrArg Finset.card e; rw [T.card_singSet] at hc; omega)
        (hu_t t₁ hse1 h1uf h1vf) (hu_t t₂ hse2 h2uf h2vf) hu_self
  · -- `sp sq 1 = true`: `sq` is full (`2 (P_4) + 2 (P_1) = 4`), so `M1` sends `2` into `M ∪ M1`!
    obtain ⟨_, _, hse_sq0⟩ := hT.sing_full_of_two_pairs hmax (by decide : (1 : ℕ) ≠ 4)
      hsp_sq1 hsp_sq_4
    have hu_self : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 5) hj5_lt) (M ∪ M1) := by
      rw [hCr_j5', isUnbalancedWrt_iff]
      refine ⟨.inr u, mem_union_left _ hu_M, .inr sq, mem_union_right _ hsq_M1, ?_⟩
      rw [degInto_union hdisj_MM1, degInto_union hdisj_MM1,
        (classDeg_eq_some_iff.1 gM_M).2 (.inr u) hu_M,
        (classDeg_eq_some_iff.1 gM_M1).2 (.inr u) hu_M,
        (classDeg_eq_some_iff.1 gM1_M).2 (.inr sq) hsq_M1, hM1_eq,
        degInto_union (T.pSet_disjoint_singSet 1 sq),
        (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 1)
          (by omega) sq).2).2 (.inr sq) (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab sq sq)).2
          (.inr sq) (mem_singleton_self _), hsp_sq1, T.singEdge_irrefl]
      cases T.singEdge u v <;> decide
    cases huv_b : T.singEdge u v
    · -- `singEdge u v = false`: `u` has 2 distinct singletons `t₁ ≠ t₂` → 3 unbalanced!
      obtain ⟨t₁, t₂, ht₁, ht₂, ht12⟩ := one_lt_card_iff.1 (by
        simp only [LRTemplate.singSingCount_eq_card] at hu_ss2; omega :
        1 < (univ.filter (fun s : Fin T.nS ↦ T.singEdge u s)).card)
      have hse1 : T.singEdge u t₁ = true := (mem_filter.1 ht₁).2
      have hse2 : T.singEdge u t₂ = true := (mem_filter.1 ht₂).2
      obtain ⟨h10, h1c, h1u, _, h1nq⟩ := hu_sing_ok t₁ hse1
      obtain ⟨h20, h2c, h2u, _, h2nq⟩ := hu_sing_ok t₂ hse2
      have h1v : t₁ ≠ v := fun e ↦ by rw [e, huv_b] at hse1; cases hse1
      have h2v : t₂ ≠ v := fun e ↦ by rw [e, huv_b] at hse2; cases hse2
      have hu_t : ∀ t : Fin T.nS, T.singEdge u t = true →
          IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 5) hj5_lt) (T.singSet t) :=
        fun t hse ↦ by
          rw [hCr_j5', isUnbalancedWrt_iff]
          refine ⟨.inr u, mem_union_left _ hu_M, .inr sq, mem_union_right _ hsq_M1, ?_⟩
          rw [(classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab u t)).2
              (.inr u) (mem_singleton_self _),
            (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab sq t)).2
              (.inr sq) (mem_singleton_self _), hse, hse_sq0 t]; decide
      exact not_three_unbalanced hT.isLR (by clear * - hj0_ge6; omega) hj5_lt
        (hsing_j5 t₁ h10 h1c h1u h1v h1nq) (hsing_j5 t₂ h20 h2c h2u h2v h2nq) hMM1_j5
        (fun e ↦ ht12 (T.singSet_inj e))
        (fun e ↦ by have hc := congrArg Finset.card e; rw [T.card_singSet] at hc; omega)
        (fun e ↦ by have hc := congrArg Finset.card e; rw [T.card_singSet] at hc; omega)
        (hu_t t₁ hse1) (hu_t t₂ hse2) hu_self
    · -- `singEdge u v = true`: `u` has 1 more singleton `t ≠ v`, giving
      -- `IsSplitPair (j₀ - 5) (M ∪ M1) {t}`!
      obtain ⟨t₁, t₂, ht₁, ht₂, ht12⟩ := one_lt_card_iff.1 (by
        simp only [LRTemplate.singSingCount_eq_card] at hu_ss2; omega :
        1 < (univ.filter (fun s : Fin T.nS ↦ T.singEdge u s)).card)
      obtain ⟨t, ht_se, htv⟩ : ∃ t : Fin T.nS, T.singEdge u t = true ∧ t ≠ v := by
        by_cases h1 : t₁ = v
        · exact ⟨t₂, (mem_filter.1 ht₂).2, fun e ↦ ht12 (h1.trans e.symm)⟩
        · exact ⟨t₁, (mem_filter.1 ht₁).2, h1⟩
      obtain ⟨ht0, htc, htu, htsq, htnq⟩ := hu_sing_ok t ht_se
      have ht_se_v : T.singEdge v t = true :=
        (hM_bal_sing t ht0 htc htu htv htnq).symm.trans ht_se
      have hu_t : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 5) hj5_lt)
          (T.singSet t) := by
        rw [hCr_j5', isUnbalancedWrt_iff]
        refine ⟨.inr u, mem_union_left _ hu_M, .inr sq, mem_union_right _ hsq_M1, ?_⟩
        rw [(classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab u t)).2
            (.inr u) (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab sq t)).2
            (.inr sq) (mem_singleton_self _), ht_se, hse_sq0 t]; decide
      have hsp_j5 : IsSplitPair T.toGraph (j₀ - 5) (M ∪ M1) (T.singSet t) :=
        (isSplitPair_of_two_unbalanced hT.isLR (by clear * - hj0_ge6; omega) hj5_lt hMM1_j5
          (hsing_j5 t ht0 htc htu htv htnq)
          (fun e ↦ by
            have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
            clear * - hc hMM1_card; omega)
          hu_self hu_t).1
      have hMM1t_ne_univ : (M ∪ M1) ∪ T.singSet t ≠ univ := fun e ↦ by
        have hm : (.inr s₀ : LRVertex T) ∈ (M ∪ M1) ∪ T.singSet t := e ▸ mem_univ _
        rcases mem_union.1 hm with hMM | ht'
        · rcases mem_union.1 hMM with hM' | hM1'
          · rw [hM_eq] at hM'
            rcases mem_union.1 hM' with h1 | h2
            · exact hu0 (Sum.inr.inj (mem_singleton.1 h1)).symm
            · exact hv0 (Sum.inr.inj (mem_singleton.1 h2)).symm
          · rw [hM1_eq] at hM1'
            rcases mem_union.1 hM1' with hp | hs
            · exact not_mem_pSet_inr T s₀ _ hp
            · exact hsq_ne.1 (Sum.inr.inj (mem_singleton.1 hs)).symm
        · exact ht0 (Sum.inr.inj (mem_singleton.1 ht')).symm
      obtain ⟨hj0_ge7, _, hsame_j6⟩ : 7 ≤ j₀ ∧ (M ∪ M1) ∪ T.singSet t ≠ univ ∧
          ∀ x ∈ (M ∪ M1) ∪ T.singSet t, ∀ y ∈ (M ∪ M1) ∪ T.singSet t,
            T.toGraph.degree x = T.toGraph.degree y := by
        rcases isSplitPair_dichotomy hT.isLR (by clear * - hj0_ge6; omega)
          (by clear * - hj5_lt; omega) hsp_j5 with ⟨_, hu, _⟩ | ⟨h2, hne, hsame⟩
        · exact absurd hu hMM1t_ne_univ
        · exact ⟨by clear * - h2; omega, hne, hsame⟩
      have hdeg_t4 : T.toGraph.degree (.inr t) = 4 :=
        (hsame_j6 (.inr t) (mem_union_right _ (mem_singleton_self _)) (.inr sq)
          (mem_union_left _ (mem_union_right _ hsq_M1))).trans hd4
      have ht_pc0 : T.singPairCount t = 0 := by
        refine card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun i hi ↦ ?_)
        obtain ⟨hi_lt, hsp_ti⟩ := mem_filter.1 hi; rw [mem_range] at hi_lt
        obtain ⟨f0, fa, fb⟩ := hsp_other_ch0 t ht0 htnq
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by clear * - hi_lt hnp5; omega
        rcases this with rfl | rfl | rfl | rfl | rfl
        · rw [hp0] at f0; rw [f0] at hsp_ti; cases hsp_ti
        · have hbe := (hM1_mod3' t htnq).1
          rw [hse_sq0 t] at hbe; rw [hbe] at hsp_ti; cases hsp_ti
        · rw [ha_2] at fa; rw [fa] at hsp_ti; cases hsp_ti
        · rcases (hsp_a1_iff t).1 ((show T.a + 1 = 3 by omega) ▸ hsp_ti) with rfl | rfl
          · exact htc rfl
          · exact htu rfl
        · rw [hb_4] at fb; rw [fb] at hsp_ti; cases hsp_ti
      have ht_ss4 : T.singSingCount t = 4 := by
        have := T.degree_sing_eq ha2 hab t; omega
      have hsub_t : ({u, v} : Finset (Fin T.nS)) ⊆ univ.filter (fun s ↦ T.singEdge t s) := by
        intro s hs; simp only [mem_insert, mem_singleton] at hs
        rcases hs with h | h
        · rw [h]; exact mem_filter.2 ⟨mem_univ _, (T.singEdge_symm t u).trans ht_se⟩
        · rw [h]; exact mem_filter.2 ⟨mem_univ _, (T.singEdge_symm t v).trans ht_se_v⟩
      have hcard_rem :
          1 < ((univ.filter (fun s : Fin T.nS ↦ T.singEdge t s)) \ {u, v}).card := by
        rw [card_sdiff_of_subset hsub_t, card_pair huv]
        simp only [LRTemplate.singSingCount_eq_card] at ht_ss4; omega
      obtain ⟨r₁, r₂, hr₁, hr₂, hr12⟩ := one_lt_card_iff.1 hcard_rem
      have hr_ok : ∀ r : Fin T.nS, r ∈ (univ.filter (fun s ↦ T.singEdge t s)) \ {u, v} →
          T.singEdge t r = true ∧ r ≠ s₀ ∧ r ≠ c ∧ r ≠ u ∧ r ≠ v ∧ r ≠ sq ∧ r ≠ t ∧
          E.singQ ≠ some r ∧ T.singEdge u r = false ∧ T.singEdge v r = false := fun r hr ↦ by
        obtain ⟨hrf, hrn⟩ := mem_sdiff.1 hr
        have htr : T.singEdge t r = true := (mem_filter.1 hrf).2
        simp only [mem_insert, mem_singleton, not_or] at hrn
        have hrt : r ≠ t := fun e ↦ by rw [e, T.singEdge_irrefl] at htr; cases htr
        have hrsq : r ≠ sq :=
          fun e ↦ by rw [e, (T.singEdge_symm t sq).trans (hse_sq0 t)] at htr; cases htr
        have hrnq : E.singQ ≠ some r := fun e ↦ hrsq (Option.some.inj (hsq.symm.trans e)).symm
        have hr0 : r ≠ s₀ := fun e ↦ by
          rcases (hse_s0_iff t).1 ((T.singEdge_symm s₀ t).trans (e ▸ htr)) with h | h
          · exact htc h
          · exact htv h
        have hrc : r ≠ c := fun e ↦ by
          rcases hc_se_only t ((T.singEdge_symm c t).trans (e ▸ htr)) with h | h
          · exact ht0 h
          · exact htv h
        have huf : T.singEdge u r = false := by
          cases bu : T.singEdge u r
          · rfl
          · exfalso
            have heq : univ.filter (fun s : Fin T.nS ↦ T.singEdge u s) = {v, t} :=
              (eq_of_subset_of_card_le (by
                intro s hs; simp only [mem_insert, mem_singleton] at hs
                rcases hs with rfl | rfl <;> exact mem_filter.2 ⟨mem_univ _, by assumption⟩)
                (by rw [card_pair htv.symm]; exact hu_ss2.le)).symm
            have hm : r ∈ ({v, t} : Finset _) := heq ▸ mem_filter.2 ⟨mem_univ _, bu⟩
            simp only [mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl
            · exact hrn.2 rfl
            · exact hrt rfl
        exact ⟨htr, hr0, hrc, hrn.1, hrn.2, hrsq, hrt, hrnq, huf,
          (hM_bal_sing r hr0 hrc hrn.1 hrn.2 hrnq).symm.trans huf⟩
      obtain ⟨htr1, hr10, hr1c, hr1u, hr1v, _, hr1t, hr1nq, hr1uf, _⟩ := hr_ok r₁ hr₁
      obtain ⟨htr2, hr20, hr2c, hr2u, hr2v, _, hr2t, hr2nq, hr2uf, _⟩ := hr_ok r₂ hr₂
      have hj6_lt : (j₀ - 6) + 1 < Fintype.card (LRVertex T) := by clear * - hj5_lt hj0_ge7; omega
      obtain ⟨_, _, _, hCr_j6, hπ_j6⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
        hj6_lt (by simpa [show (j₀ - 6) + 1 = j₀ - 5 by clear * - hj0_ge7; omega] using hsp_j5)
      rw [Nat.add_sub_cancel, show (j₀ - 6) + 1 = j₀ - 5 by clear * - hj0_ge7; omega] at hπ_j6
      have hCr_j6' : splitClass hT.isLR (j₀ - 6) hj6_lt = (M ∪ M1) ∪ T.singSet t := by
        convert hCr_j6 using 2; clear * - hj0_ge7; omega
      have hW_j6 : W ∈ colorPartition T.toGraph (j₀ - 6) := by
        rw [hπ_j6]
        exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
          have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
          clear * - hc hW_card; omega,
          mem_erase.2 ⟨fun e ↦ Finset.disjoint_left.1 hdisj_WM hc_in_W
            (by
              have hm : (.inr c : LRVertex T) ∈ M ∪ M1 := e ▸ hc_in_W
              rcases mem_union.1 hm with hM' | hM1'
              · exact hM'
              · exfalso; rw [hM1_eq] at hM1'
                rcases mem_union.1 hM1' with hp | hs
                · exact not_mem_pSet_inr T c _ hp
                · exact hsq_ne.2.1 (Sum.inr.inj (mem_singleton.1 hs)).symm), hW_j5⟩⟩)
      have hr_j6 : ∀ r : Fin T.nS, r ≠ s₀ → r ≠ c → r ≠ u → r ≠ v → r ≠ t → E.singQ ≠ some r →
          T.singSet r ∈ colorPartition T.toGraph (j₀ - 6) := fun r h1 h2 h3 h4 h5 hnq ↦ by
        rw [hπ_j6]
        exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ h5 (T.singSet_inj e),
          mem_erase.2 ⟨fun e ↦ by
            have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
            clear * - hc hMM1_card; omega,
            hsing_j5 r h1 h2 h3 h4 hnq⟩⟩)
      have hu_W_j6 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 6) hj6_lt) W := by
        rw [hCr_j6', isUnbalancedWrt_iff]
        refine ⟨.inr u, mem_union_left _ (mem_union_left _ hu_M),
          .inr t, mem_union_right _ (mem_singleton_self _), ?_⟩
        rw [(classDeg_eq_some_iff.1 gM_W).2 (.inr u) hu_M]
        have h0 : degInto T.toGraph W (.inr t) = 0 :=
          degInto_eq_zero_iff.2 fun w hw hadj ↦ by
            have hcl := (adj_mem_and_degInto_zero_of_degInto_eq_degree
              ((hW_cl w hw).trans (hdeg_W w hw).symm)).1 (.inr t) hadj.symm
            rcases mem_union.1 hcl with hWM | hM1'
            · rcases mem_union.1 hWM with hW' | hM'
              · exact hW_no_sing t ht0 htc hW'
              · rw [hM_eq] at hM'
                rcases mem_union.1 hM' with h1 | h2
                · exact htu (Sum.inr.inj (mem_singleton.1 h1))
                · exact htv (Sum.inr.inj (mem_singleton.1 h2))
            · rw [hM1_eq] at hM1'
              rcases mem_union.1 hM1' with hp | hs
              · exact not_mem_pSet_inr T t _ hp
              · exact htsq (Sum.inr.inj (mem_singleton.1 hs))
        rw [h0]; decide
      have hu_r_j6 : ∀ r : Fin T.nS, T.singEdge t r = true → T.singEdge u r = false →
          IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 6) hj6_lt) (T.singSet r) :=
        fun r htr huf ↦ by
          rw [hCr_j6', isUnbalancedWrt_iff]
          refine ⟨.inr u, mem_union_left _ (mem_union_left _ hu_M),
            .inr t, mem_union_right _ (mem_singleton_self _), ?_⟩
          rw [(classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab u r)).2
              (.inr u) (mem_singleton_self _),
            (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab t r)).2
              (.inr t) (mem_singleton_self _), huf, htr]; decide
      exact not_three_unbalanced hT.isLR (by clear * - hj0_ge7; omega) hj6_lt
        hW_j6 (hr_j6 r₁ hr10 hr1c hr1u hr1v hr1t hr1nq)
        (hr_j6 r₂ hr20 hr2c hr2u hr2v hr2t hr2nq)
        (fun e ↦ by
          have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
          clear * - hc hW_card; omega)
        (fun e ↦ by
          have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
          clear * - hc hW_card; omega)
        (fun e ↦ hr12 (T.singSet_inj e)) hu_W_j6 (hu_r_j6 r₁ htr1 hr1uf) (hu_r_j6 r₂ htr2 hr2uf)

/-- Forces `singEdge u v = true` in Lemma 5.11 (`s₃ = c`, `E.lp = 0, E.t = 1`, `deg = 3`). -/
theorem lem_l12_Pa1_deg4_s3_eq_c_lp0_uv
    {s₀ c u v sq s₅ : Fin T.nS} {j₀ : ℕ} {W M M1 : Finset (LRVertex T)}
    (hnp5 : T.nP = 5) (ha_2 : T.a = 2) (hb_4 : T.b = 4) (hc2 : E.c = 2)
    (hp0 : E.d - 1 - T.ell = 0)
    (hM_eq : M = T.singSet u ∪ T.singSet v)
    (hM1_eq : M1 = T.pSet 1 ∪ T.singSet sq)
    (hsq : E.singQ = some sq) (hsq_ne : sq ≠ s₀ ∧ sq ≠ c ∧ sq ≠ u ∧ sq ≠ v)
    (hs5_ne : s₅ ≠ s₀ ∧ s₅ ≠ c ∧ s₅ ≠ u ∧ s₅ ≠ v ∧ s₅ ≠ sq ∧ E.singQ ≠ some s₅)
    (hu0 : u ≠ s₀) (hv0 : v ≠ s₀)
    (hsp_a1_iff : ∀ s : Fin T.nS, T.sp s (T.a + 1) = true ↔ s = c ∨ s = u)
    (hse_s0_iff : ∀ s : Fin T.nS, T.singEdge s₀ s = true ↔ s = c ∨ s = v)
    (hse_u : T.singEdge s₀ u = false) (hse_uc : T.singEdge u c = false)
    (hsp_other_ch0 : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.sp s (E.d - 1 - T.ell) = false ∧ T.sp s T.a = false ∧ T.sp s T.b = false)
    (hc_se_only : ∀ s : Fin T.nS, T.singEdge c s = true → s = s₀ ∨ s = v)
    (hM_bal_sing : ∀ s : Fin T.nS, s ≠ s₀ → s ≠ c → s ≠ u → s ≠ v → E.singQ ≠ some s →
      T.singEdge u s = T.singEdge v s)
    (hW_card : 3 ≤ W.card) (hc_in_W : (.inr c : LRVertex T) ∈ W)
    (hW_no_sing : ∀ s : Fin T.nS, s ≠ s₀ → s ≠ c → (.inr s : LRVertex T) ∉ W)
    (hdeg_W : ∀ x ∈ W, T.toGraph.degree x = 4)
    (hW_cl : ∀ x ∈ W, degInto T.toGraph (W ∪ M ∪ M1) x = 4)
    (hdisj_uv : Disjoint (T.singSet u) (T.singSet v))
    (hdisj_WM : Disjoint W M) (hdisj_MM1 : Disjoint M M1)
    (gM_W : classDeg T.toGraph M W = some 2)
    (hM1_mod3 : ∀ sq' : Fin T.nS, E.singQ = some sq' → ∀ s : Fin T.nS, E.singQ ≠ some s →
      T.sp s (E.c - 1) = T.singEdge sq' s ∧
      degInto T.toGraph (T.pSet (E.c - 1) ∪ T.singSet sq') (.inr s) =
        3 * (T.sp s (E.c - 1)).toNat)
    (hse_squ : T.singEdge sq u = false)
    (hsp_s5_1 : T.sp s₅ 1 = true)
    (hs5_uniq : ∀ s : Fin T.nS, T.singEdge sq s = true → s = s₅)
    (hs5_no_M : T.singEdge u s₅ = false ∧ T.singEdge v s₅ = false)
    (hdeg_sq3 : T.toGraph.degree (.inr sq) = 3)
    (hu_ss1 : T.singSingCount u = 1)
    (hj0_ge6 : 6 ≤ j₀) (hj5_lt : (j₀ - 5) + 1 < Fintype.card (LRVertex T))
    (hCr_j5' : splitClass hT.isLR (j₀ - 5) hj5_lt = M ∪ M1)
    (hW_j5 : W ∈ colorPartition T.toGraph (j₀ - 5))
    (hMM1_j5 : M ∪ M1 ∈ colorPartition T.toGraph (j₀ - 5))
    (hsing_j5 : ∀ s : Fin T.nS, s ≠ s₀ → s ≠ c → s ≠ u → s ≠ v → E.singQ ≠ some s →
      T.singSet s ∈ colorPartition T.toGraph (j₀ - 5))
    (hpart_j5 : ∀ B ∈ colorPartition T.toGraph (j₀ - 5),
      B = M ∪ M1 ∨ B = W ∨ ∃ s' : Fin T.nS,
        s' ≠ s₀ ∧ s' ≠ c ∧ s' ≠ u ∧ s' ≠ v ∧ s' ≠ sq ∧ E.singQ ≠ some s' ∧ B = T.singSet s')
    (hu_s5 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 5) hj5_lt) (T.singSet s₅)) :
    T.singEdge u v = true := by
  have ha2 := hT.ha2; have hab := hT.hab
  have hu_M : (.inr u : LRVertex T) ∈ M := by
    rw [hM_eq]; exact mem_union_left _ (mem_singleton_self _)
  have hsq_M1 : (.inr sq : LRVertex T) ∈ M1 := by
    rw [hM1_eq]; exact mem_union_right _ (mem_singleton_self _)
  have hMM1_card : 2 ≤ (M ∪ M1).card := by
    rw [card_union_of_disjoint hdisj_MM1, hM_eq, card_union_of_disjoint hdisj_uv,
      T.card_singSet, T.card_singSet]; omega
  have hM1_mod3' : ∀ s : Fin T.nS, E.singQ ≠ some s →
      T.sp s 1 = T.singEdge sq s ∧ degInto T.toGraph M1 (.inr s) = 3 * (T.sp s 1).toNat := by
    intro s hnq
    have h := hM1_mod3 sq hsq s hnq
    rw [show E.c - 1 = 1 by omega] at h
    rwa [hM1_eq]
  cases huv_b : T.singEdge u v
  · exfalso
    obtain ⟨s₆, hs₆_f⟩ :=
      card_pos.1 (by simp only [LRTemplate.singSingCount_eq_card] at hu_ss1; omega :
      0 < (univ.filter (fun s : Fin T.nS ↦ T.singEdge u s)).card)
    have hse_us6 : T.singEdge u s₆ = true := (mem_filter.1 hs₆_f).2
    have hs6_ne : s₆ ≠ s₀ ∧ s₆ ≠ c ∧ s₆ ≠ u ∧ s₆ ≠ v ∧ s₆ ≠ sq ∧ s₆ ≠ s₅ ∧
      E.singQ ≠ some s₆ := by
      have h6sq : s₆ ≠ sq :=
        fun e ↦ by rw [e, (T.singEdge_symm u sq).trans hse_squ] at hse_us6; cases hse_us6
      refine ⟨fun e ↦ (by rw [e, (T.singEdge_symm u s₀).trans hse_u] at hse_us6; cases hse_us6),
        fun e ↦ (by rw [e, hse_uc] at hse_us6; cases hse_us6),
        fun e ↦ (by rw [e, T.singEdge_irrefl] at hse_us6; cases hse_us6),
        fun e ↦ (by rw [e, huv_b] at hse_us6; cases hse_us6), h6sq,
        fun e ↦ (by rw [e, hs5_no_M.1] at hse_us6; cases hse_us6),
        fun e ↦ h6sq (Option.some.inj (hsq.symm.trans e)).symm⟩
    have hse_vs6 : T.singEdge v s₆ = true :=
      (hM_bal_sing s₆ hs6_ne.1 hs6_ne.2.1 hs6_ne.2.2.1 hs6_ne.2.2.2.1
        hs6_ne.2.2.2.2.2.2).symm.trans hse_us6
    have hse_sqs6 : T.singEdge sq s₆ = false := by
      cases b : T.singEdge sq s₆
      · rfl
      · exact absurd (hs5_uniq s₆ b) hs6_ne.2.2.2.2.2.1
    have hu_s6 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 5) hj5_lt)
        (T.singSet s₆) := by
      rw [hCr_j5', isUnbalancedWrt_iff]
      refine ⟨.inr u, mem_union_left _ hu_M, .inr sq, mem_union_right _ hsq_M1, ?_⟩
      rw [(classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab u s₆)).2
          (.inr u) (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab sq s₆)).2
          (.inr sq) (mem_singleton_self _), hse_us6, hse_sqs6]; decide
    have hsp_j5 : IsSplitPair T.toGraph (j₀ - 5) (T.singSet s₅) (T.singSet s₆) :=
      (isSplitPair_of_two_unbalanced hT.isLR (by clear * - hj0_ge6; omega) hj5_lt
        (hsing_j5 s₅ hs5_ne.1 hs5_ne.2.1 hs5_ne.2.2.1 hs5_ne.2.2.2.1 hs5_ne.2.2.2.2.2)
        (hsing_j5 s₆ hs6_ne.1 hs6_ne.2.1 hs6_ne.2.2.1 hs6_ne.2.2.2.1 hs6_ne.2.2.2.2.2.2)
        (fun e ↦ hs6_ne.2.2.2.2.2.1 (T.singSet_inj e).symm) hu_s5 hu_s6).1
    have hs56_ne_univ : T.singSet s₅ ∪ T.singSet s₆ ≠ univ := fun e ↦ by
      have hm : (.inr s₀ : LRVertex T) ∈ T.singSet s₅ ∪ T.singSet s₆ := e ▸ mem_univ _
      rcases mem_union.1 hm with h1 | h2
      · exact hs5_ne.1 (Sum.inr.inj (mem_singleton.1 h1)).symm
      · exact hs6_ne.1 (Sum.inr.inj (mem_singleton.1 h2)).symm
    obtain ⟨hj0_ge7, _, _⟩ : 7 ≤ j₀ ∧ T.singSet s₅ ∪ T.singSet s₆ ≠ univ ∧
        ∀ x ∈ T.singSet s₅ ∪ T.singSet s₆, ∀ y ∈ T.singSet s₅ ∪ T.singSet s₆,
          T.toGraph.degree x = T.toGraph.degree y := by
      rcases isSplitPair_dichotomy hT.isLR (by clear * - hj0_ge6; omega)
        (by clear * - hj5_lt; omega) hsp_j5 with ⟨_, hu, _⟩ | ⟨h2, hne, hsame⟩
      · exact absurd hu hs56_ne_univ
      · exact ⟨by clear * - h2; omega, hne, hsame⟩
    have hj6_lt : (j₀ - 6) + 1 < Fintype.card (LRVertex T) := by clear * - hj5_lt hj0_ge7; omega
    obtain ⟨_, _, _, hCr_j6, hπ_j6⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
      hj6_lt (by simpa [show (j₀ - 6) + 1 = j₀ - 5 by clear * - hj0_ge7; omega] using hsp_j5)
    rw [Nat.add_sub_cancel, show (j₀ - 6) + 1 = j₀ - 5 by clear * - hj0_ge7; omega] at hπ_j6
    have hCr_j6' : splitClass hT.isLR (j₀ - 6) hj6_lt = T.singSet s₅ ∪ T.singSet s₆ := by
      convert hCr_j6 using 2; clear * - hj0_ge7; omega
    have hMM1_j6 : M ∪ M1 ∈ colorPartition T.toGraph (j₀ - 6) := by
      rw [hπ_j6]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
        have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
        clear * - hc hMM1_card; omega,
        mem_erase.2 ⟨fun e ↦ by
          have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
          clear * - hc hMM1_card; omega, hMM1_j5⟩⟩)
    have gs5_MM1 : classDeg T.toGraph (T.singSet s₅) (M ∪ M1) = some 3 := by
      rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left]; congr 1
      rw [degInto_union hdisj_MM1, hM_eq, degInto_union hdisj_uv,
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₅ u)).2
          (.inr s₅) (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₅ v)).2
          (.inr s₅) (mem_singleton_self _),
        T.singEdge_symm s₅ u, T.singEdge_symm s₅ v, hs5_no_M.1, hs5_no_M.2,
        (hM1_mod3' s₅ hs5_ne.2.2.2.2.2).2, hsp_s5_1]; rfl
    have gs6_MM1 : classDeg T.toGraph (T.singSet s₆) (M ∪ M1) = some 2 := by
      rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left]; congr 1
      rw [degInto_union hdisj_MM1, hM_eq, degInto_union hdisj_uv,
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₆ u)).2
          (.inr s₆) (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₆ v)).2
          (.inr s₆) (mem_singleton_self _),
        T.singEdge_symm s₆ u, T.singEdge_symm s₆ v, hse_us6, hse_vs6,
        (hM1_mod3' s₆ hs6_ne.2.2.2.2.2.2).2, (hM1_mod3' s₆ hs6_ne.2.2.2.2.2.2).1, hse_sqs6]; rfl
    have hu_MM1_j6 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 6) hj6_lt) (M ∪ M1) := by
      rw [hCr_j6']; exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
        gs5_MM1 gs6_MM1 (by decide)
    obtain ⟨B, hBm, hBne, _, hsp_j6, _, _⟩ :=
      exists_splitPair_partner hT.isLR (by clear * - hj0_ge7; omega) hj6_lt hMM1_j6 hu_MM1_j6
    have heq6 := (equal_opposite_deg_diff hT.isLR (by clear * - hj0_ge7; omega) hj6_lt hsp_j6
      (by simpa [show (j₀ - 6) + 1 = j₀ - 5 by clear * - hj0_ge7; omega] using hsp_j5)
      gs5_MM1 (by rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left] :
        classDeg T.toGraph (T.singSet s₅) B = some (degInto T.toGraph B (.inr s₅)))
      gs6_MM1 (by rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left] :
        classDeg T.toGraph (T.singSet s₆) B = some (degInto T.toGraph B (.inr s₆)))).1
    have hB_sing : ∃ s₇ : Fin T.nS, s₇ ≠ s₀ ∧ s₇ ≠ c ∧ s₇ ≠ u ∧ s₇ ≠ v ∧ s₇ ≠ sq ∧
        s₇ ≠ s₅ ∧ s₇ ≠ s₆ ∧ E.singQ ≠ some s₇ ∧ B = T.singSet s₇ ∧
        T.singEdge s₆ s₇ = true ∧ T.singEdge s₅ s₇ = false := by
      have hBm' := hBm; rw [hπ_j6] at hBm'
      rcases mem_insert.1 hBm' with rfl | hBe6
      · exfalso
        have hd56 : Disjoint (T.singSet s₅) (T.singSet s₆) :=
          disjoint_singleton.2 (fun e ↦ hs6_ne.2.2.2.2.2.1 (Sum.inr.inj e).symm)
        have d5 : degInto T.toGraph (T.singSet s₅ ∪ T.singSet s₆) (.inr s₅) =
            (T.singEdge s₅ s₆).toNat := by
          rw [degInto_union hd56,
            (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₅ s₅)).2
              _ (mem_singleton_self _),
            (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₅ s₆)).2
              _ (mem_singleton_self _), T.singEdge_irrefl]; simp
        have d6 : degInto T.toGraph (T.singSet s₅ ∪ T.singSet s₆) (.inr s₆) =
            (T.singEdge s₅ s₆).toNat := by
          rw [degInto_union hd56,
            (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₆ s₅)).2
              _ (mem_singleton_self _),
            (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₆ s₆)).2
              _ (mem_singleton_self _), T.singEdge_irrefl, T.singEdge_symm s₆ s₅]; simp
        omega
      · have hB5 := (mem_erase.1 (mem_erase.1 hBe6).2).2
        rcases hpart_j5 B hB5 with hBM | hBW | ⟨s₇, h70, h7c, h7u, h7v, h7sq, h7nq, rfl⟩
        · exact absurd hBM hBne
        · exfalso
          have hz : ∀ s : Fin T.nS, s ≠ s₀ → s ≠ c → s ≠ u → s ≠ v → s ≠ sq →
              degInto T.toGraph W (.inr s) = 0 := fun s h1 h2 h3 h4 h5 ↦
            degInto_eq_zero_iff.2 fun w hw hadj ↦ by
              have hcl := (adj_mem_and_degInto_zero_of_degInto_eq_degree
                ((hW_cl w hw).trans (hdeg_W w hw).symm)).1 (.inr s) hadj.symm
              rcases mem_union.1 hcl with hWM | hM1'
              · rcases mem_union.1 hWM with hW' | hM'
                · exact hW_no_sing s h1 h2 hW'
                · rw [hM_eq] at hM'
                  rcases mem_union.1 hM' with ha | hb
                  · exact h3 (Sum.inr.inj (mem_singleton.1 ha))
                  · exact h4 (Sum.inr.inj (mem_singleton.1 hb))
              · rw [hM1_eq] at hM1'
                rcases mem_union.1 hM1' with hp | hs
                · exact not_mem_pSet_inr T s _ hp
                · exact h5 (Sum.inr.inj (mem_singleton.1 hs))
          rw [hBW, hz s₅ hs5_ne.1 hs5_ne.2.1 hs5_ne.2.2.1 hs5_ne.2.2.2.1 hs5_ne.2.2.2.2.1,
            hz s₆ hs6_ne.1 hs6_ne.2.1 hs6_ne.2.2.1 hs6_ne.2.2.2.1 hs6_ne.2.2.2.2.1] at heq6
          clear * - heq6; omega
        · have h75 : s₇ ≠ s₅ := fun e ↦ (mem_erase.1 (mem_erase.1 hBe6).2).1 (e ▸ rfl)
          have h76 : s₇ ≠ s₆ := fun e ↦ (mem_erase.1 hBe6).1 (e ▸ rfl)
          have g5 := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₅ s₇)).2
            (.inr s₅) (mem_singleton_self _)
          have g6 := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₆ s₇)).2
            (.inr s₆) (mem_singleton_self _)
          have h67 : T.singEdge s₆ s₇ = true := by
            cases b1 : T.singEdge s₅ s₇ <;> cases b2 : T.singEdge s₆ s₇
            · simp only [b1, b2, Bool.toNat_false] at g5 g6; omega
            · rfl
            · simp only [b1, b2, Bool.toNat_false, Bool.toNat_true] at g5 g6; omega
            · rfl
          have h57 : T.singEdge s₅ s₇ = false := by
            cases b1 : T.singEdge s₅ s₇
            · rfl
            · simp only [b1, h67, Bool.toNat_true] at g5 g6; omega
          exact ⟨s₇, h70, h7c, h7u, h7v, h7sq, h75, h76, h7nq, rfl, h67, h57⟩
    obtain ⟨s₇, h70, h7c, h7u, h7v, h7sq, h75, h76, h7nq, rfl, hse_67, hse_57⟩ := hB_sing
    have hMM17_ne_univ : (M ∪ M1) ∪ T.singSet s₇ ≠ univ := fun e ↦ by
      have hm : (.inr s₀ : LRVertex T) ∈ (M ∪ M1) ∪ T.singSet s₇ := e ▸ mem_univ _
      rcases mem_union.1 hm with hMM | h7
      · rcases mem_union.1 hMM with hM' | hM1'
        · rw [hM_eq] at hM'
          rcases mem_union.1 hM' with h1 | h2
          · exact hu0 (Sum.inr.inj (mem_singleton.1 h1)).symm
          · exact hv0 (Sum.inr.inj (mem_singleton.1 h2)).symm
        · rw [hM1_eq] at hM1'
          rcases mem_union.1 hM1' with hp | hs
          · exact not_mem_pSet_inr T s₀ _ hp
          · exact hsq_ne.1 (Sum.inr.inj (mem_singleton.1 hs)).symm
      · exact h70 (Sum.inr.inj (mem_singleton.1 h7)).symm
    obtain ⟨hj0_ge8, _, hsame_j7⟩ : 8 ≤ j₀ ∧ (M ∪ M1) ∪ T.singSet s₇ ≠ univ ∧
        ∀ x ∈ (M ∪ M1) ∪ T.singSet s₇, ∀ y ∈ (M ∪ M1) ∪ T.singSet s₇,
          T.toGraph.degree x = T.toGraph.degree y := by
      rcases isSplitPair_dichotomy hT.isLR (by clear * - hj0_ge7; omega)
        (by clear * - hj6_lt; omega) hsp_j6 with ⟨_, hu, _⟩ | ⟨h2, hne, hsame⟩
      · exact absurd hu hMM17_ne_univ
      · exact ⟨by clear * - h2; omega, hne, hsame⟩
    have hdeg_s7_3 : T.toGraph.degree (.inr s₇) = 3 :=
      (hsame_j7 (.inr s₇) (mem_union_right _ (mem_singleton_self _)) (.inr sq)
        (mem_union_left _ (mem_union_right _ hsq_M1))).trans hdeg_sq3
    have hse_sqs7 : T.singEdge sq s₇ = false := by
      cases b : T.singEdge sq s₇
      · rfl
      · exact absurd (hs5_uniq s₇ b) h75
    have hs7_pc0 : T.singPairCount s₇ = 0 := by
      refine card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun i hi ↦ ?_)
      obtain ⟨hi_lt, hs⟩ := mem_filter.1 hi; rw [mem_range] at hi_lt
      obtain ⟨f0, fa, fb⟩ := hsp_other_ch0 s₇ h70 h7nq
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by clear * - hi_lt hnp5; omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · rw [hp0] at f0; rw [f0] at hs; cases hs
      · have hbe := (hM1_mod3' s₇ h7nq).1
        rw [hse_sqs7] at hbe; rw [hbe] at hs; cases hs
      · rw [ha_2] at fa; rw [fa] at hs; cases hs
      · rcases (hsp_a1_iff s₇).1 ((show T.a + 1 = 3 by clear * - ha_2; omega) ▸ hs) with rfl | rfl
        · exact h7c rfl
        · exact h7u rfl
      · rw [hb_4] at fb; rw [fb] at hs; cases hs
    have hs7_ss3 : T.singSingCount s₇ = 3 := by
      have := T.degree_sing_eq ha2 hab s₇; omega
    have hsub7 : ({s₆} : Finset (Fin T.nS)) ⊆ univ.filter (fun s ↦ T.singEdge s₇ s) := by
      intro s hs; rw [mem_singleton.1 hs]
      exact mem_filter.2 ⟨mem_univ _, (T.singEdge_symm s₇ s₆).trans hse_67⟩
    have hcard7 : 1 < ((univ.filter (fun s : Fin T.nS ↦ T.singEdge s₇ s)) \ {s₆}).card := by
      rw [card_sdiff_of_subset hsub7, card_singleton]
      simp only [LRTemplate.singSingCount_eq_card] at hs7_ss3; omega
    obtain ⟨r₁, r₂, hr₁, hr₂, hr12⟩ := one_lt_card_iff.1 hcard7
    have hr_ok : ∀ r : Fin T.nS, r ∈ (univ.filter (fun s ↦ T.singEdge s₇ s)) \ {s₆} →
        T.singEdge s₇ r = true ∧ r ≠ s₀ ∧ r ≠ c ∧ r ≠ u ∧ r ≠ v ∧ r ≠ sq ∧ r ≠ s₅ ∧
        r ≠ s₆ ∧ r ≠ s₇ ∧ E.singQ ≠ some r ∧ T.singEdge u r = false := fun r hr ↦ by
      obtain ⟨hrf, hrn⟩ := mem_sdiff.1 hr
      have h7r : T.singEdge s₇ r = true := (mem_filter.1 hrf).2
      have hr6 : r ≠ s₆ := fun e ↦ hrn (mem_singleton.2 e)
      have hr7 : r ≠ s₇ := fun e ↦ by rw [e, T.singEdge_irrefl] at h7r; cases h7r
      have hr5 : r ≠ s₅ :=
        fun e ↦ by rw [e, (T.singEdge_symm s₇ s₅).trans hse_57] at h7r; cases h7r
      have hrsq : r ≠ sq :=
        fun e ↦ by rw [e, (T.singEdge_symm s₇ sq).trans hse_sqs7] at h7r; cases h7r
      have hrnq : E.singQ ≠ some r := fun e ↦ hrsq (Option.some.inj (hsq.symm.trans e)).symm
      have hr0 : r ≠ s₀ := fun e ↦ by
        rcases (hse_s0_iff s₇).1 ((T.singEdge_symm s₀ s₇).trans (e ▸ h7r)) with h | h
        · exact h7c h
        · exact h7v h
      have hrc : r ≠ c := fun e ↦ by
        rcases hc_se_only s₇ ((T.singEdge_symm c s₇).trans (e ▸ h7r)) with h | h
        · exact h70 h
        · exact h7v h
      have hu_uniq : ∀ s : Fin T.nS, T.singEdge u s = true → s = s₆ := fun s hs ↦ by
        by_contra hne
        have hsub : ({s₆, s} : Finset (Fin T.nS)) ⊆ univ.filter (fun t ↦ T.singEdge u t) := by
          intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl <;> exact mem_filter.2 ⟨mem_univ _, by assumption⟩
        have hle := card_le_card hsub; rw [card_pair (Ne.symm hne)] at hle
        simp only [LRTemplate.singSingCount_eq_card] at hu_ss1; omega
      have hru : r ≠ u := fun e ↦ h76 (hu_uniq s₇ ((T.singEdge_symm u s₇).trans (e ▸ h7r)))
      have hrv : r ≠ v := fun e ↦ by
        have hv7 : T.singEdge v s₇ = true := (T.singEdge_symm v s₇).trans (e ▸ h7r)
        have hu7 : T.singEdge u s₇ = true := (hM_bal_sing s₇ h70 h7c h7u h7v h7nq).trans hv7
        exact h76 (hu_uniq s₇ hu7)
      have huf : T.singEdge u r = false := by
        cases bu : T.singEdge u r
        · rfl
        · exact absurd (hu_uniq r bu) hr6
      exact ⟨h7r, hr0, hrc, hru, hrv, hrsq, hr5, hr6, hr7, hrnq, huf⟩
    obtain ⟨h7r1, hr10, hr1c, hr1u, hr1v, _, hr15, hr16, hr17, hr1nq, hr1uf⟩ := hr_ok r₁ hr₁
    obtain ⟨h7r2, hr20, hr2c, hr2u, hr2v, _, hr25, hr26, hr27, hr2nq, hr2uf⟩ := hr_ok r₂ hr₂
    have hj7_lt : (j₀ - 7) + 1 < Fintype.card (LRVertex T) := by clear * - hj6_lt hj0_ge8; omega
    obtain ⟨_, _, _, hCr_j7, hπ_j7⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
      hj7_lt (by simpa [show (j₀ - 7) + 1 = j₀ - 6 by clear * - hj0_ge8; omega] using hsp_j6)
    rw [Nat.add_sub_cancel, show (j₀ - 7) + 1 = j₀ - 6 by clear * - hj0_ge8; omega] at hπ_j7
    have hCr_j7' : splitClass hT.isLR (j₀ - 7) hj7_lt = (M ∪ M1) ∪ T.singSet s₇ := by
      convert hCr_j7 using 2; clear * - hj0_ge8; omega
    have hW_j7 : W ∈ colorPartition T.toGraph (j₀ - 7) := by
      have hW_j6 : W ∈ colorPartition T.toGraph (j₀ - 6) := by
        rw [hπ_j6]
        exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
          have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
          clear * - hc hW_card; omega,
          mem_erase.2 ⟨fun e ↦ by
            have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
            clear * - hc hW_card; omega, hW_j5⟩⟩)
      rw [hπ_j7]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
        have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
        clear * - hc hW_card; omega,
        mem_erase.2 ⟨fun e ↦ Finset.disjoint_left.1 hdisj_WM hc_in_W
          (by
            have hm : (.inr c : LRVertex T) ∈ M ∪ M1 := e ▸ hc_in_W
            rcases mem_union.1 hm with hM' | hM1'
            · exact hM'
            · exfalso; rw [hM1_eq] at hM1'
              rcases mem_union.1 hM1' with hp | hs
              · exact not_mem_pSet_inr T c _ hp
              · exact hsq_ne.2.1 (Sum.inr.inj (mem_singleton.1 hs)).symm), hW_j6⟩⟩)
    have hr_j7 : ∀ r : Fin T.nS, r ≠ s₀ → r ≠ c → r ≠ u → r ≠ v → r ≠ s₅ → r ≠ s₆ → r ≠ s₇ →
        E.singQ ≠ some r → T.singSet r ∈ colorPartition T.toGraph (j₀ - 7) :=
      fun r h1 h2 h3 h4 h5 h6 h7 hnq ↦ by
        have hr6' : T.singSet r ∈ colorPartition T.toGraph (j₀ - 6) := by
          rw [hπ_j6]
          exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ h6 (T.singSet_inj e),
            mem_erase.2 ⟨fun e ↦ h5 (T.singSet_inj e), hsing_j5 r h1 h2 h3 h4 hnq⟩⟩)
        rw [hπ_j7]
        exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ h7 (T.singSet_inj e),
          mem_erase.2 ⟨fun e ↦ by
            have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
            clear * - hc hMM1_card; omega, hr6'⟩⟩)
    have hu_W_j7 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 7) hj7_lt) W := by
      rw [hCr_j7', isUnbalancedWrt_iff]
      refine ⟨.inr u, mem_union_left _ (mem_union_left _ hu_M),
        .inr s₇, mem_union_right _ (mem_singleton_self _), ?_⟩
      rw [(classDeg_eq_some_iff.1 gM_W).2 (.inr u) hu_M]
      have h0 : degInto T.toGraph W (.inr s₇) = 0 :=
        degInto_eq_zero_iff.2 fun w hw hadj ↦ by
          have hcl := (adj_mem_and_degInto_zero_of_degInto_eq_degree
            ((hW_cl w hw).trans (hdeg_W w hw).symm)).1 (.inr s₇) hadj.symm
          rcases mem_union.1 hcl with hWM | hM1'
          · rcases mem_union.1 hWM with hW' | hM'
            · exact hW_no_sing s₇ h70 h7c hW'
            · rw [hM_eq] at hM'
              rcases mem_union.1 hM' with ha | hb
              · exact h7u (Sum.inr.inj (mem_singleton.1 ha))
              · exact h7v (Sum.inr.inj (mem_singleton.1 hb))
          · rw [hM1_eq] at hM1'
            rcases mem_union.1 hM1' with hp | hs
            · exact not_mem_pSet_inr T s₇ _ hp
            · exact h7sq (Sum.inr.inj (mem_singleton.1 hs))
      rw [h0]; decide
    have hu_r_j7 : ∀ r : Fin T.nS, T.singEdge s₇ r = true → T.singEdge u r = false →
        IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 7) hj7_lt) (T.singSet r) :=
      fun r h7r huf ↦ by
        rw [hCr_j7', isUnbalancedWrt_iff]
        refine ⟨.inr u, mem_union_left _ (mem_union_left _ hu_M),
          .inr s₇, mem_union_right _ (mem_singleton_self _), ?_⟩
        rw [(classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab u r)).2
            (.inr u) (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₇ r)).2
            (.inr s₇) (mem_singleton_self _), huf, h7r]; decide
    exact not_three_unbalanced hT.isLR (by clear * - hj0_ge8; omega) hj7_lt
      hW_j7 (hr_j7 r₁ hr10 hr1c hr1u hr1v hr15 hr16 hr17 hr1nq)
      (hr_j7 r₂ hr20 hr2c hr2u hr2v hr25 hr26 hr27 hr2nq)
      (fun e ↦ by
        have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
        clear * - hc hW_card; omega)
      (fun e ↦ by
        have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
        clear * - hc hW_card; omega)
      (fun e ↦ hr12 (T.singSet_inj e)) hu_W_j7 (hu_r_j7 r₁ h7r1 hr1uf) (hu_r_j7 r₂ h7r2 hr2uf)
  · rfl


end DGT11S3CCase1UV

end Papers.arxiv_2510_20802
