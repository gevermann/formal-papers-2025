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

public import Papers.arxiv_2510_20802.MaxDegreeFourDGT11Deg4S3NeC

/-!
# Section 5 Case `d ∈ {ℓ + 1, ℓ + 2}`, Lemma 5.11 `deg = 4` Complete Classification

This module completes the `deg(D₀) = 4` branch of **Lemma 5.11** (`lem:Pa+1sing`,
`main.tex:1314-1345`) under standard Lean axioms by handling Subcase 3 (`sp s₀ (a + 1) = false,
intr (a + 1) = false`, dispatching `s₃ = c` to `lem_l12_Pa1_deg4_s3_eq_c` and refuting `s₃ ≠ c`)
and assembling `StandardEndData.lem_l12_Pa1_deg4`.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DGT11Deg4S3

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

private lemma not_mem_pSet_inr'' (T : LRTemplate) (s : Fin T.nS) (k : ℕ) :
    (.inr s : LRVertex T) ∉ T.pSet k := fun h ↦ by
  simp only [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at h
  split_ifs at h <;> simp at h


include hmax in
private theorem StandardEndData.l12_Pa1_deg4_case3_cuv
    (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2) (hb2 : T.b = T.a + 2) {s₀ : Fin T.nS}
    (hs0_nq : E.singQ ≠ some s₀) (hkc_a1 : T.k22Count (T.a + 1) = 0)
    (hsp_s0_p : T.sp s₀ (E.d - 1 - T.ell) = true) (hsp_s0_a : T.sp s₀ T.a = false)
    (hsp_s0_b : T.sp s₀ T.b = false) (hsp_s0_0 : E.d = T.ell + 2 → T.sp s₀ 0 = false)
    (ht1_props : E.t = 1 → ∀ sq : Fin T.nS, E.singQ = some sq →
      T.sp sq (T.a + 1) = false ∧ T.sp s₀ (E.c - 1) = false ∧ T.singEdge sq s₀ = false)
    (hunb_cls : ∀ C ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 1),
      IsUnbalancedWrt T.toGraph (T.pSet (T.a + 1) ∪ T.singSet s₀) C →
        C = T.pSet (T.a + 1) ∪ T.singSet s₀ ∨
          ∃ s : Fin T.nS, s ≠ s₀ ∧ E.singQ ≠ some s ∧ C = T.singSet s)
    (hdeg_D0_4 : ∀ x ∈ T.pSet (T.a + 1) ∪ T.singSet s₀, T.toGraph.degree x = 4)
    (hsp0a1 : T.sp s₀ (T.a + 1) = false) (hi_a1 : T.intr (T.a + 1) = false)
    (hj0_ge2 : 2 ≤ E.q - T.ell - 1)
    (hj1_lt : (E.q - T.ell - 1 - 1) + 1 < Fintype.card (LRVertex T))
    (hCr_j1' : splitClass hT.isLR (E.q - T.ell - 1 - 1) hj1_lt =
      T.pSet (T.a + 1) ∪ T.singSet s₀)
    (hsing_j1 : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.singSet s ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 1))
    (hD0_unb_sing : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.sp s (T.a + 1) ≠ T.singEdge s₀ s →
        IsUnbalancedWrt T.toGraph (splitClass hT.isLR (E.q - T.ell - 1 - 1) hj1_lt)
          (T.singSet s)) :
    ∃ c u v : Fin T.nS,
      c ≠ u ∧ c ≠ v ∧ u ≠ v ∧ c ≠ s₀ ∧ u ≠ s₀ ∧ v ≠ s₀ ∧
      E.singQ ≠ some c ∧ E.singQ ≠ some u ∧ E.singQ ≠ some v ∧
      (univ.filter (fun s : Fin T.nS ↦ T.sp s (T.a + 1))) = {c, u} ∧
      (univ.filter (fun s : Fin T.nS ↦ T.singEdge s₀ s)) = {c, v} ∧
      T.sp c (T.a + 1) = true ∧ T.singEdge s₀ c = true ∧
      T.sp u (T.a + 1) = true ∧ T.singEdge s₀ u = false ∧
      T.sp v (T.a + 1) = false ∧ T.singEdge s₀ v = true := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, _, _, _, _, _⟩ := E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let j₀ := E.q - T.ell - 1
  let p := E.d - 1 - T.ell
  let D₀ := T.pSet (T.a + 1) ∪ T.singSet s₀
  have hsp_a1_nq : ∀ s : Fin T.nS, T.sp s (T.a + 1) = true → E.singQ ≠ some s := fun s hs e ↦ by
    have ht1 : E.t = 1 := (E.ht1_spec s e).1
    rw [(ht1_props ht1 s e).1] at hs; cases hs
  have hspc_a1_2 : T.spCount (T.a + 1) = 2 := by
    obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a + 1) (by omega)
    have hd4 := hdeg_D0_4 x (mem_union_left _ hx)
    rw [T.degree_of_mem_pSet ha2 hab hb (by omega) hx] at hd4
    simp only [LRTemplate.pairDegVal_eq_sum] at hd4
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show T.a + 1 + 1 < T.nP by omega,
      show ¬ (T.a + 1 = T.a ∨ T.a + 1 = T.b) by omega, ↓reduceIte, hkc_a1, hi_a1,
      Bool.toNat_false] at hd4; omega
  have hspc_s0_1 : T.singPairCount s₀ = 1 := by
    have f : (range T.nP).filter (fun i ↦ T.sp s₀ i) = {p} := by
      ext i; simp only [mem_filter, mem_range, mem_singleton]
      refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_s0_p⟩⟩
      by_contra hnp
      by_cases h0 : i = 0
      · subst h0; have hd2 : E.d = T.ell + 2 := by dsimp [p] at hnp; omega
        rw [hsp_s0_0 hd2] at hs; cases hs
      · by_cases ha' : i = T.a
        · rw [ha', hsp_s0_a] at hs; cases hs
        · by_cases ha1 : i = T.a + 1
          · rw [ha1, hsp0a1] at hs; cases hs
          · by_cases hb' : i = T.b
            · rw [hb', hsp_s0_b] at hs; cases hs
            · by_cases hc1 : E.t = 1 ∧ i = E.c - 1
              · obtain ⟨ht1, rfl⟩ := hc1; obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
                rw [(ht1_props ht1 sq hsq).2.1] at hs; cases hs
              · have hlp_pos : 0 < E.lp := by have := E.ht; dsimp only [p] at hnp; omega
                have hi_c6 : ∃ h < E.lp,
                    i = E.d - 1 - h ∨ i = E.c + h ∨ i = T.nP - 1 - h := by
                  by_cases h1 : i < E.d
                  · exact ⟨E.d - 1 - i, by omega, Or.inl (by omega)⟩
                  · by_cases h2 : i < T.a
                    · exact ⟨i - E.c, by have := E.ht; omega,
                        Or.inr (Or.inl (by have := E.ht; omega))⟩
                    · exact ⟨T.nP - 1 - i, by omega, Or.inr (Or.inr (by omega))⟩
                obtain ⟨h, hh_lt, hcase'⟩ := hi_c6
                obtain ⟨r1, r2, r3⟩ := E.sp_c6_eq_false hmax hh_lt s₀ hs0_nq
                rcases hcase' with rfl | rfl | rfl
                · rw [r1] at hs; cases hs
                · rw [r2] at hs; cases hs
                · rw [r3] at hs; cases hs
    simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
  have hss_s0_2 : T.singSingCount s₀ = 2 := by
    have h1 := T.degree_sing_eq ha2 hab s₀
    have h2 := hdeg_D0_4 (.inr s₀) (mem_union_right _ (mem_singleton_self _)); omega
  obtain ⟨s₁, s₂, hs₁, hs₂, hs12⟩ := one_lt_card_iff.1 (by
    simp only [LRTemplate.spCount_eq_card] at hspc_a1_2; omega :
    1 < (univ.filter (fun s : Fin T.nS ↦ T.sp s (T.a + 1))).card)
  obtain ⟨t₁, t₂, ht₁, ht₂, ht12⟩ := one_lt_card_iff.1 (by
    simp only [LRTemplate.singSingCount_eq_card] at hss_s0_2; omega :
    1 < (univ.filter (fun s : Fin T.nS ↦ T.singEdge s₀ s)).card)
  have hsp_s1 : T.sp s₁ (T.a + 1) = true := (mem_filter.1 hs₁).2
  have hsp_s2 : T.sp s₂ (T.a + 1) = true := (mem_filter.1 hs₂).2
  have hse_t1 : T.singEdge s₀ t₁ = true := (mem_filter.1 ht₁).2
  have hse_t2 : T.singEdge s₀ t₂ = true := (mem_filter.1 ht₂).2
  have hs_ne0 : ∀ s, T.sp s (T.a + 1) = true → s ≠ s₀ ∧ E.singQ ≠ some s := fun s hs ↦
    ⟨fun e ↦ (by rw [e, hsp0a1] at hs; cases hs), hsp_a1_nq s hs⟩
  have ht_ne : ∀ t, T.singEdge s₀ t = true → t ≠ s₀ ∧ E.singQ ≠ some t := fun t hse ↦
    ⟨fun e ↦ (by rw [e, T.singEdge_irrefl] at hse; cases hse),
     fun e ↦ by
       have ht1 := (E.ht1_spec t e).1
       rw [T.singEdge_symm s₀ t, (ht1_props ht1 t e).2.2] at hse; cases hse⟩
  have hS_eq : univ.filter (fun s : Fin T.nS ↦ T.sp s (T.a + 1)) = {s₁, s₂} :=
    (eq_of_subset_of_card_le (by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with h | h <;> rw [h]; exacts [hs₁, hs₂])
      (by rw [card_pair hs12]; exact hspc_a1_2.le)).symm
  have hT_eq : univ.filter (fun s : Fin T.nS ↦ T.singEdge s₀ s) = {t₁, t₂} :=
    (eq_of_subset_of_card_le (by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with h | h <;> rw [h]; exacts [ht₁, ht₂])
      (by rw [card_pair ht12]; exact hss_s0_2.le)).symm
  have hmem_S : ∀ x, T.sp x (T.a + 1) = true ↔ x = s₁ ∨ x = s₂ := fun x ↦ by
    have : x ∈ univ.filter (fun s : Fin T.nS ↦ T.sp s (T.a + 1)) ↔
        x ∈ ({s₁, s₂} : Finset _) := by rw [hS_eq]
    simpa using this
  have hmem_T : ∀ x, T.singEdge s₀ x = true ↔ x = t₁ ∨ x = t₂ := fun x ↦ by
    have : x ∈ univ.filter (fun s : Fin T.nS ↦ T.singEdge s₀ s) ↔
        x ∈ ({t₁, t₂} : Finset _) := by rw [hT_eq]
    simpa using this
  have hall_eq_false : (∀ x, T.sp x (T.a + 1) = T.singEdge s₀ x) → False := fun heq ↦ by
    obtain ⟨_, _, C, _, hsp_j1, hCm, _, _, _, _, _⟩ :=
      splitClass_spec hT.isLR (i := j₀ - 2) (by dsimp [j₀]; omega)
    rw [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] at hsp_j1 hCm
    have huC := (((lem_work_backwards hT.isLR hT.hcard_gt1 hj1_lt).2
      (by omega) hsp_j1).1 C hCm).2 (Or.inl rfl)
    rw [hCr_j1'] at huC
    rcases hunb_cls C hCm huC with rfl | ⟨s, _, _, rfl⟩
    · have g1 : classDeg T.toGraph (T.pSet (T.a + 1)) D₀ = some 0 := by
        have g := classDeg_union_right (T.pSet_disjoint_singSet (T.a + 1) s₀)
          (T.classDeg_pSet_self ha2 hab (i := T.a + 1) (by omega))
          (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s₀).1
        simpa [hi_a1, hsp0a1] using g
      have g2 : classDeg T.toGraph (T.singSet s₀) D₀ = some 0 := by
        have g := classDeg_union_right (T.pSet_disjoint_singSet (T.a + 1) s₀)
          (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s₀).2
          (T.classDeg_singSet_singSet ha2 hab s₀ s₀)
        simpa [hsp0a1, T.singEdge_irrefl] using g
      exact not_isBalancedWrt_of_isUnbalancedWrt huC
        (isBalancedWrt_of_classDeg_some (classDeg_union_left g1 g2))
    · exact not_isBalancedWrt_of_isUnbalancedWrt huC (isBalancedWrt_of_classDeg_some
        (classDeg_union_left (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s).1
          (by simpa [heq s] using T.classDeg_singSet_singSet ha2 hab s₀ s)))
  by_cases h11 : s₁ = t₁
  · by_cases h22 : s₂ = t₂
    · exfalso; refine hall_eq_false fun s ↦ ?_
      cases b1 : T.sp s (T.a + 1) <;> cases b2 : T.singEdge s₀ s
      · rfl
      · rcases (hmem_T s).1 b2 with rfl | rfl
        · rw [← h11, hsp_s1] at b1; cases b1
        · rw [← h22, hsp_s2] at b1; cases b1
      · rcases (hmem_S s).1 b1 with rfl | rfl
        · rw [h11, hse_t1] at b2; cases b2
        · rw [h22, hse_t2] at b2; cases b2
      · rfl
    · refine ⟨s₁, s₂, t₂, hs12, fun e ↦ ht12 (h11.symm.trans e), h22,
        (hs_ne0 s₁ hsp_s1).1, (hs_ne0 s₂ hsp_s2).1, (ht_ne t₂ hse_t2).1,
        (hs_ne0 s₁ hsp_s1).2, (hs_ne0 s₂ hsp_s2).2, (ht_ne t₂ hse_t2).2,
        hS_eq, h11 ▸ hT_eq, hsp_s1, h11 ▸ hse_t1, hsp_s2, ?_, ?_, hse_t2⟩
      · cases b : T.singEdge s₀ s₂
        · rfl
        · rcases (hmem_T s₂).1 b with e | e
          · exact absurd (e.trans h11.symm) hs12.symm
          · exact absurd e h22
      · cases b : T.sp t₂ (T.a + 1)
        · rfl
        · rcases (hmem_S t₂).1 b with e | e
          · exact absurd (h11.symm.trans e.symm) ht12
          · exact absurd e.symm h22
  · by_cases h12' : s₁ = t₂
    · by_cases h21 : s₂ = t₁
      · exfalso; refine hall_eq_false fun s ↦ ?_
        cases b1 : T.sp s (T.a + 1) <;> cases b2 : T.singEdge s₀ s
        · rfl
        · rcases (hmem_T s).1 b2 with rfl | rfl
          · rw [← h21, hsp_s2] at b1; cases b1
          · rw [← h12', hsp_s1] at b1; cases b1
        · rcases (hmem_S s).1 b1 with rfl | rfl
          · rw [h12', hse_t2] at b2; cases b2
          · rw [h21, hse_t1] at b2; cases b2
        · rfl
      · refine ⟨s₁, s₂, t₁, hs12, fun e ↦ ht12 (e.symm.trans h12'), h21,
          (hs_ne0 s₁ hsp_s1).1, (hs_ne0 s₂ hsp_s2).1, (ht_ne t₁ hse_t1).1,
          (hs_ne0 s₁ hsp_s1).2, (hs_ne0 s₂ hsp_s2).2, (ht_ne t₁ hse_t1).2,
          hS_eq, by rw [hT_eq, pair_comm, ← h12'], hsp_s1, h12' ▸ hse_t2, hsp_s2, ?_, ?_, hse_t1⟩
        · cases b : T.singEdge s₀ s₂
          · rfl
          · rcases (hmem_T s₂).1 b with e | e
            · exact absurd e h21
            · exact absurd (e.trans h12'.symm) hs12.symm
        · cases b : T.sp t₁ (T.a + 1)
          · rfl
          · rcases (hmem_S t₁).1 b with e | e
            · exact absurd e.symm h11
            · exact absurd e.symm h21
    · by_cases h21 : s₂ = t₁
      · refine ⟨s₂, s₁, t₂, hs12.symm, fun e ↦ ht12 (h21.symm.trans e), h12',
          (hs_ne0 s₂ hsp_s2).1, (hs_ne0 s₁ hsp_s1).1, (ht_ne t₂ hse_t2).1,
          (hs_ne0 s₂ hsp_s2).2, (hs_ne0 s₁ hsp_s1).2, (ht_ne t₂ hse_t2).2,
          by rw [hS_eq, pair_comm], h21 ▸ hT_eq, hsp_s2, h21 ▸ hse_t1, hsp_s1, ?_, ?_, hse_t2⟩
        · cases b : T.singEdge s₀ s₁
          · rfl
          · rcases (hmem_T s₁).1 b with e | e
            · exact absurd e h11
            · exact absurd e h12'
        · cases b : T.sp t₂ (T.a + 1)
          · rfl
          · rcases (hmem_S t₂).1 b with e | e
            · exact absurd e.symm h12'
            · exact absurd (h21.symm.trans e.symm) ht12
      · by_cases h22 : s₂ = t₂
        · refine ⟨s₂, s₁, t₁, hs12.symm, fun e ↦ ht12 (e.symm.trans h22), h11,
            (hs_ne0 s₂ hsp_s2).1, (hs_ne0 s₁ hsp_s1).1, (ht_ne t₁ hse_t1).1,
            (hs_ne0 s₂ hsp_s2).2, (hs_ne0 s₁ hsp_s1).2, (ht_ne t₁ hse_t1).2,
            by rw [hS_eq, pair_comm], by rw [hT_eq, pair_comm, ← h22],
            hsp_s2, h22 ▸ hse_t2, hsp_s1, ?_, ?_, hse_t1⟩
          · cases b : T.singEdge s₀ s₁
            · rfl
            · rcases (hmem_T s₁).1 b with e | e
              · exact absurd e h11
              · exact absurd e h12'
          · cases b : T.sp t₁ (T.a + 1)
            · rfl
            · rcases (hmem_S t₁).1 b with e | e
              · exact absurd e.symm h11
              · exact absurd e.symm h21
        · exfalso
          have hse_s1_f : T.singEdge s₀ s₁ = false := by
            cases b : T.singEdge s₀ s₁
            · rfl
            · rcases (hmem_T s₁).1 b with e | e
              · exact absurd e h11
              · exact absurd e h12'
          have hse_s2_f : T.singEdge s₀ s₂ = false := by
            cases b : T.singEdge s₀ s₂
            · rfl
            · rcases (hmem_T s₂).1 b with e | e
              · exact absurd e h21
              · exact absurd e h22
          have hsp_t1_f : T.sp t₁ (T.a + 1) = false := by
            cases b : T.sp t₁ (T.a + 1)
            · rfl
            · rcases (hmem_S t₁).1 b with e | e
              · exact absurd e.symm h11
              · exact absurd e.symm h21
          exact not_three_unbalanced hT.isLR (by omega) hj1_lt
            (hsing_j1 s₁ (hs_ne0 s₁ hsp_s1).1 (hs_ne0 s₁ hsp_s1).2)
            (hsing_j1 s₂ (hs_ne0 s₂ hsp_s2).1 (hs_ne0 s₂ hsp_s2).2)
            (hsing_j1 t₁ (ht_ne t₁ hse_t1).1 (ht_ne t₁ hse_t1).2)
            (fun e ↦ hs12 (T.singSet_inj e)) (fun e ↦ h11 (T.singSet_inj e))
            (fun e ↦ h21 (T.singSet_inj e))
            (hD0_unb_sing s₁ (hs_ne0 s₁ hsp_s1).1 (hs_ne0 s₁ hsp_s1).2 (by simp [hsp_s1,
              hse_s1_f]))
            (hD0_unb_sing s₂ (hs_ne0 s₂ hsp_s2).1 (hs_ne0 s₂ hsp_s2).2 (by simp [hsp_s2,
              hse_s2_f]))
            (hD0_unb_sing t₁ (ht_ne t₁ hse_t1).1 (ht_ne t₁ hse_t1).2 (by simp [hsp_t1_f, hse_t1]))

include hmax in
private theorem StandardEndData.l12_Pa1_deg4_case3_B2_sing
    (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2)
    {s₀ u v : Fin T.nS} {B₂ : Finset (LRVertex T)}
    (huv : u ≠ v) (hu0 : u ≠ s₀) (hv0 : v ≠ s₀)
    (hunq : E.singQ ≠ some u) (hvnq : E.singQ ≠ some v)
    (hsp_other_ch0 : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.sp s (E.d - 1 - T.ell) = false ∧ T.sp s T.a = false ∧ T.sp s T.b = false)
    (hπ_j1 : colorPartition T.toGraph (E.q - T.ell - 1 - 1) =
      insert (T.pSet (T.a + 1) ∪ T.singSet s₀)
        (((colorPartition T.toGraph (E.q - T.ell - 1)).erase
          (T.pSet (T.a + 1))).erase (T.singSet s₀)))
    (hπ_j2 : colorPartition T.toGraph (E.q - T.ell - 1 - 2) =
      insert (T.singSet u ∪ T.singSet v)
        (((colorPartition T.toGraph (E.q - T.ell - 1 - 1)).erase
          (T.singSet u)).erase (T.singSet v)))
    (hB2m : B₂ ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 2))
    (hB2ne : B₂ ≠ T.pSet (T.a + 1) ∪ T.singSet s₀)
    (heq_j2 : 2 + degInto T.toGraph B₂ (.inr u) = 1 + degInto T.toGraph B₂ (.inr v))
    (hM1_mod3 : ∀ sq : Fin T.nS, E.singQ = some sq → ∀ s : Fin T.nS, E.singQ ≠ some s →
      T.sp s (E.c - 1) = T.singEdge sq s ∧
        degInto T.toGraph (T.pSet (E.c - 1) ∪ T.singSet sq) (.inr s) =
          3 * (T.sp s (E.c - 1)).toNat) :
    ∃ s₃ : Fin T.nS, s₃ ≠ s₀ ∧ s₃ ≠ u ∧ s₃ ≠ v ∧ E.singQ ≠ some s₃ ∧
      B₂ = T.singSet s₃ ∧ T.singEdge v s₃ = true ∧ T.singEdge u s₃ = false := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, _, hchain0, _, _, hπ_j0⟩ := E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hB2m' := hB2m; rw [hπ_j2] at hB2m'
  rcases mem_insert.1 hB2m' with rfl | hBe2
  · exfalso
    have d1 : degInto T.toGraph (T.singSet u ∪ T.singSet v) (.inr u) =
      (T.singEdge u v).toNat := by
      rw [degInto_union (T.singSet_disjoint huv),
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab u u)).2 (.inr u)
          (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab u v)).2 (.inr u)
          (mem_singleton_self _),
        T.singEdge_irrefl]; simp
    have d2 : degInto T.toGraph (T.singSet u ∪ T.singSet v) (.inr v) =
      (T.singEdge u v).toNat := by
      rw [degInto_union (T.singSet_disjoint huv),
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab v u)).2 (.inr v)
          (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab v v)).2 (.inr v)
          (mem_singleton_self _),
        T.singEdge_irrefl, T.singEdge_symm v u]; simp
    omega
  · have hB1 := (mem_erase.1 (mem_erase.1 hBe2).2).2
    rw [hπ_j1] at hB1
    rcases mem_insert.1 hB1 with rfl | hBe1
    · exact absurd rfl hB2ne
    · have hB0 := (mem_erase.1 (mem_erase.1 hBe1).2).2
      rw [hπ_j0] at hB0
      simp only [mem_union] at hB0
      rcases hB0 with ((hSing | hCh) | hP) | hMt
      · obtain ⟨s₃, hs3_f, rfl⟩ := mem_image.1 hSing
        have hnq3 : E.singQ ≠ some s₃ := (mem_filter.1 hs3_f).2
        have hne0 : s₃ ≠ s₀ := fun e ↦ (mem_erase.1 hBe1).1 (e ▸ rfl)
        have hneu : s₃ ≠ u := fun e ↦ (mem_erase.1 (mem_erase.1 hBe2).2).1 (e ▸ rfl)
        have hnev : s₃ ≠ v := fun e ↦ (mem_erase.1 hBe2).1 (e ▸ rfl)
        have gu3 := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab u s₃)).2
          (.inr u) (mem_singleton_self _)
        have gv3 := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab v s₃)).2
          (.inr v) (mem_singleton_self _)
        have hse_v3 : T.singEdge v s₃ = true := by
          cases b1 : T.singEdge u s₃ <;> cases b2 : T.singEdge v s₃
          · simp only [b1, b2, Bool.toNat_false] at gu3 gv3; omega
          · rfl
          · simp only [b1, b2, Bool.toNat_false, Bool.toNat_true] at gu3 gv3; omega
          · rfl
        have hse_u3 : T.singEdge u s₃ = false := by
          cases b1 : T.singEdge u s₃
          · rfl
          · simp only [b1, hse_v3, Bool.toNat_true] at gu3 gv3; omega
        exact ⟨s₃, hne0, hneu, hnev, hnq3, rfl, hse_v3, hse_u3⟩
      · exfalso
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hCh; rw [mem_Iic] at hk
        have hz : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
            degInto T.toGraph (E.chainClass k) (.inr s) = 0 := fun s hns hnq ↦ by
          by_cases hk0 : k = 0
          · subst hk0; rw [hchain0]; simp only [LRTemplate.c4_eq_union]; rw [Nat.sub_zero,
            Nat.add_zero]
            obtain ⟨f1, f2, f3⟩ := hsp_other_ch0 s hns hnq
            have d1 : Disjoint (T.pSet (E.d - 1 - T.ell)) (T.pSet T.a ∪ T.pSet T.b) :=
              disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
            have g1 : classDeg T.toGraph (T.singSet s) (T.pSet (E.d - 1 - T.ell)) = some 0 := by
              simpa [f1] using
                (T.classDeg_pSet_singSet ha2 hab (i := E.d - 1 - T.ell) (by omega) s).2
            have g2 : classDeg T.toGraph (T.singSet s) (T.pSet T.a) = some 0 := by
              simpa [f2] using (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s).2
            have g3 : classDeg T.toGraph (T.singSet s) (T.pSet T.b) = some 0 := by
              simpa [f3] using (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s).2
            have g := classDeg_union_right d1 g1
              (classDeg_union_right (T.pSet_disjoint (by omega)) g2 g3)
            exact (classDeg_eq_some_iff.1 g).2 (.inr s) (mem_singleton_self _)
          · have hch_eq : E.chainClass k = T.c6 E.d E.c (E.lp - k) := by
              simp [StandardEndData.chainClass_eq_ite, hk]
            rw [hch_eq]; simp only [LRTemplate.c6_eq_union]
            have d1 : Disjoint (T.pSet (E.d - 1 - (E.lp - k)))
                (T.pSet (E.c + (E.lp - k)) ∪ T.pSet (T.nP - 1 - (E.lp - k))) :=
              disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
            have hsp_f : T.sp s (E.d - 1 - (E.lp - k)) = false ∧
                T.sp s (E.c + (E.lp - k)) = false ∧ T.sp s (T.nP - 1 - (E.lp - k)) = false :=
              E.sp_c6_eq_false hmax (by omega) s hnq
            have g := classDeg_union_right d1
              (T.classDeg_pSet_singSet ha2 hab (i := E.d - 1 - (E.lp - k)) (by omega) s).2
              (classDeg_union_right (T.pSet_disjoint (by omega))
                (T.classDeg_pSet_singSet ha2 hab (i := E.c + (E.lp - k)) (by omega) s).2
                (T.classDeg_pSet_singSet ha2 hab (i := T.nP - 1 - (E.lp - k)) (by omega) s).2)
            simpa [hsp_f.1, hsp_f.2.1, hsp_f.2.2] using
              (classDeg_eq_some_iff.1 g).2 (.inr s) (mem_singleton_self _)
        have h1 := hz u hu0 hunq; have h2 := hz v hv0 hvnq; omega
      · exfalso
        obtain ⟨i, hi_f, rfl⟩ := mem_image.1 hP
        have hi_lt : i < T.nP := mem_range.1 (mem_filter.1 hi_f).1
        have du := (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := i) hi_lt u).2).2
          (.inr u) (mem_singleton_self _)
        have dv := (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := i) hi_lt v).2).2
          (.inr v) (mem_singleton_self _)
        omega
      · exfalso
        simp only [StandardEndData.mt_eq_cases] at hMt
        cases hsq : E.singQ with
        | none => simp [hsq] at hMt
        | some sq =>
          simp only [hsq, mem_singleton] at hMt; subst hMt
          have hu3 := (hM1_mod3 sq hsq u hunq).2; have hv3 := (hM1_mod3 sq hsq v hvnq).2
          cases b1 : T.sp u (E.c - 1) <;> cases b2 : T.sp v (E.c - 1) <;>
            simp only [b1, b2, Bool.toNat_false, Bool.toNat_true] at hu3 hv3 <;> omega

private lemma StandardEndData.l12_Pa1_m1_mod3 (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2)
    (sq : Fin T.nS) (hsq : E.singQ = some sq) (s : Fin T.nS) (hnq : E.singQ ≠ some s) :
    T.sp s (E.c - 1) = T.singEdge sq s ∧
      degInto T.toGraph (T.pSet (E.c - 1) ∪ T.singSet sq) (.inr s) =
        3 * (T.sp s (E.c - 1)).toNat := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨_, hc_eq, ha_eq, _, _, _, _, _, _⟩ := E.d_gt_ell_setup (by omega)
  have hspec := E.ht1_spec sq hsq
  have hM1_q : T.pSet (E.c - 1) ∪ T.singSet sq ∈ colorPartition T.toGraph E.q := by
    rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp)
  have hs_q1 : T.singSet s ∈ colorPartition T.toGraph (E.q - 1) := by
    rw [E.partition_q_pred]
    exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
      mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hnq⟩, rfl⟩
  have he := eq_of_isBalancedWrt_of_subsets (isBalancedWrt_of_mem_succ
    (show T.pSet (E.c - 1) ∪ T.singSet sq ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
      rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hs_q1)
    subset_union_left subset_union_right
    (T.classDeg_pSet_singSet ha2 hab (i := E.c - 1) (by omega) s).1
    (T.classDeg_singSet_singSet ha2 hab sq s)
  have hbe : T.sp s (E.c - 1) = T.singEdge sq s := by
    cases b1 : T.sp s (E.c - 1) <;> cases b2 : T.singEdge sq s <;> simp [b1, b2] at he ⊢
  refine ⟨hbe, ?_⟩
  rw [degInto_union (T.pSet_disjoint_singSet _ _),
    (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := E.c - 1) (by omega) s).2).2
      (.inr s) (mem_singleton_self _),
    (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s sq)).2
      (.inr s) (mem_singleton_self _), T.singEdge_symm s sq, ← hbe]
  cases T.sp s (E.c - 1) <;> rfl

include hmax in
/-- Complete classification of Subcase 3 (`sp s₀ (a+1) = false, intr (a+1) = false`) of the
`deg(D₀) = 4` branch of **Lemma 5.11** (`main.tex:1314-1345`). -/
theorem StandardEndData.lem_l12_Pa1_deg4_case3 (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2)
    (hb2 : T.b = T.a + 2) {s₀ : Fin T.nS} (hs₀_q : T.singSet s₀ ∈ E.singAtQ)
    (hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell - 1) (T.pSet (T.a + 1)) (T.singSet s₀))
    (hdeg_D0_4 : ∀ x ∈ T.pSet (T.a + 1) ∪ T.singSet s₀, T.toGraph.degree x = 4)
    (hsp0a1 : T.sp s₀ (T.a + 1) = false) (hi_a1 : T.intr (T.a + 1) = false) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨_, _, _, _, hj0_lt, _, _, _, hπ_j0⟩ := E.d_gt_ell_setup (by omega)
  obtain ⟨hj0_ge2, hs0_nq, hkc_a1, hsp_s0_p, hsp_s0_a, hsp_s0_b, hsp_other_ch0,
      hsp_s0_0, ht1_props, _, _, gD0_ch0, hunb_cls⟩ :=
    E.l12_Pa1_setup hmax hd12 hb2 hs₀_q hsp_j0
  let j₀ := E.q - T.ell - 1
  let D₀ := T.pSet (T.a + 1) ∪ T.singSet s₀
  have hj1_eq : (j₀ - 1) + 1 = j₀ := Nat.sub_add_cancel (by clear *- hj0_ge2; dsimp [j₀]; omega)
  have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by
    clear *- hj0_ge2 hj0_lt; dsimp [j₀]; omega
  obtain ⟨_, _, _, hCr_j1, hπ_j1⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj1_lt (by rw [hj1_eq]; exact hsp_j0)
  rw [Nat.add_sub_cancel, hj1_eq] at hπ_j1
  have hCr_j1' : splitClass hT.isLR (j₀ - 1) hj1_lt = D₀ := by
    simpa only [Nat.add_sub_cancel] using hCr_j1
  have hD0_mem_j1 : D₀ ∈ colorPartition T.toGraph (j₀ - 1) := by
    rw [hπ_j1]; exact mem_insert_self _ _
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
  have hch_mem_j1 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph (j₀ - 1) :=
    fun k hk ↦ by
      rw [hπ_j1]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hch_mem_j0 k hk⟩⟩)
      · have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three (m := k) hk
        rw [T.card_singSet] at hc; omega
      · have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three (m := k) hk
        rw [T.card_pSet (by omega)] at hc; omega
  have hsing_j1 : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.singSet s ∈ colorPartition T.toGraph (j₀ - 1) := fun s hne hnq ↦ by
    have hs_j0 : T.singSet s ∈ colorPartition T.toGraph j₀ := by
      rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
        mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hnq⟩, rfl⟩
    rw [hπ_j1]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hne (T.singSet_inj e),
      mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr'' T s _ (by rw [← e]; exact mem_singleton_self _),
        hs_j0⟩⟩)
  have hD0_unb_sing : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      (T.sp s (T.a + 1) ≠ T.singEdge s₀ s →
        IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 1) hj1_lt) (T.singSet s)) :=
    fun s _ _ hne ↦ by
      rw [hCr_j1']
      exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
        (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s).1
        (T.classDeg_singSet_singSet ha2 hab s₀ s)
        (by cases b1 : T.sp s (T.a + 1) <;> cases b2 : T.singEdge s₀ s <;> simp [b1, b2] at hne ⊢)
  obtain ⟨c, u, v, hcu, hcv, huv, hc0, hu0, hv0, hcnq, hunq, hvnq, hS_eq, hT_eq,
      hsp_c, hse_c, hsp_u, hse_u, hsp_v, hse_v⟩ :=
    E.l12_Pa1_deg4_case3_cuv hmax hd12 hb2 hs0_nq hkc_a1 hsp_s0_p hsp_s0_a hsp_s0_b hsp_s0_0
      ht1_props hunb_cls hdeg_D0_4 hsp0a1 hi_a1 hj0_ge2 hj1_lt hCr_j1' hsing_j1 hD0_unb_sing
  have hsp_j1 : IsSplitPair T.toGraph (j₀ - 1) (T.singSet u) (T.singSet v) :=
    (isSplitPair_of_two_unbalanced hT.isLR (by clear *- hj0_ge2; dsimp [j₀]; omega) hj1_lt
      (hsing_j1 u hu0 hunq) (hsing_j1 v hv0 hvnq) (fun e ↦ huv (T.singSet_inj e))
      (hD0_unb_sing u hu0 hunq (by simp [hsp_u, hse_u]))
      (hD0_unb_sing v hv0 hvnq (by simp [hsp_v, hse_v]))).1
  have huv_ne_univ : T.singSet u ∪ T.singSet v ≠ univ := fun e ↦ by
    have hm : (.inr s₀ : LRVertex T) ∈ T.singSet u ∪ T.singSet v := e ▸ mem_univ _
    rcases mem_union.1 hm with h1 | h2
    · exact hu0 (Sum.inr.inj (mem_singleton.1 h1)).symm
    · exact hv0 (Sum.inr.inj (mem_singleton.1 h2)).symm
  have hj0_ge3 : 3 ≤ j₀ := by
    rcases isSplitPair_dichotomy hT.isLR (by clear *- hj0_ge2; dsimp [j₀]; omega)
        (by clear *- hj0_ge2 hj0_lt; dsimp [j₀]; omega) hsp_j1 with
      ⟨_, hu, _⟩ | ⟨h2, _, _⟩
    · exact absurd hu huv_ne_univ
    · clear *- h2; omega
  have hj2_eq : (j₀ - 2) + 1 = j₀ - 1 := by clear *- hj0_ge3; omega
  have hj2_lt : (j₀ - 2) + 1 < Fintype.card (LRVertex T) := by
    clear *- hj0_ge3 hj0_lt; dsimp [j₀]; omega
  obtain ⟨_, _, _, hCr_j2, hπ_j2⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj2_lt (hj2_eq.symm ▸ hsp_j1)
  rw [Nat.add_sub_cancel, hj2_eq] at hπ_j2
  have hCr_j2' : splitClass hT.isLR (j₀ - 2) hj2_lt = T.singSet u ∪ T.singSet v := by
    simpa only [Nat.add_sub_cancel] using hCr_j2
  have hD0_j2 : D₀ ∈ colorPartition T.toGraph (j₀ - 2) := by
    rw [hπ_j2]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hv0 (Sum.inr.inj (mem_singleton.1
      (show (.inr s₀ : LRVertex T) ∈ T.singSet v by
        rw [← e]; exact mem_union_right _ (mem_singleton_self _)))).symm,
      mem_erase.2 ⟨fun e ↦ hu0 (Sum.inr.inj (mem_singleton.1
        (show (.inr s₀ : LRVertex T) ∈ T.singSet u by
          rw [← e]; exact mem_union_right _ (mem_singleton_self _)))).symm, hD0_mem_j1⟩⟩)
  have gu_D0 : classDeg T.toGraph (T.singSet u) D₀ = some 2 := by
    simpa [hsp_u, (T.singEdge_symm u s₀).trans hse_u] using
      classDeg_union_right (T.pSet_disjoint_singSet _ _)
        (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) u).2
        (T.classDeg_singSet_singSet ha2 hab u s₀)
  have gv_D0 : classDeg T.toGraph (T.singSet v) D₀ = some 1 := by
    simpa [hsp_v, (T.singEdge_symm v s₀).trans hse_v] using
      classDeg_union_right (T.pSet_disjoint_singSet _ _)
        (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) v).2
        (T.classDeg_singSet_singSet ha2 hab v s₀)
  have hu_D0_j2 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt) D₀ := by
    rw [hCr_j2']; exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gu_D0 gv_D0
      (by decide)
  obtain ⟨B₂, hB2m, hB2ne, _, hsp_j2, _, _⟩ :=
    exists_splitPair_partner hT.isLR (by clear *- hj0_ge3; omega) hj2_lt hD0_j2 hu_D0_j2
  have gu_B2 : classDeg T.toGraph (T.singSet u) B₂ = some (degInto T.toGraph B₂ (.inr u)) := by
    rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left]
  have gv_B2 : classDeg T.toGraph (T.singSet v) B₂ = some (degInto T.toGraph B₂ (.inr v)) := by
    rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left]
  have heq_j2 := (equal_opposite_deg_diff hT.isLR (by clear *- hj0_ge3; omega) hj2_lt hsp_j2
    (hj2_eq.symm ▸ hsp_j1) gu_D0 gu_B2 gv_D0 gv_B2).1
  obtain ⟨s₃, hs30, hs3u, hs3v, hs3nq, rfl, hse_v3, hse_u3⟩ :=
    E.l12_Pa1_deg4_case3_B2_sing hmax hd12 huv hu0 hv0 hunq hvnq hsp_other_ch0 hπ_j1 hπ_j2
      hB2m hB2ne (by clear *- heq_j2; omega) (E.l12_Pa1_m1_mod3 hd12)
  by_cases hs3c : s₃ = c
  · subst hs3c
    exact E.lem_l12_Pa1_deg4_s3_eq_c hmax hd12 hb2 hs₀_q hsp_j0 hdeg_D0_4 hsp0a1 hi_a1
      hcu hcv huv hc0 hu0 hv0 hcnq hunq hvnq hS_eq hT_eq hsp_c hse_c hsp_u hse_u hsp_v hse_v
      hse_v3 hse_u3 hj0_ge3 hsp_j1 hsp_j2
  · exact False.elim (E.l12_Pa1_deg4_case3_s3_ne_c hmax hd12 hb2 hcu hcv huv hc0 hu0 hv0 hs30 hs3u
      hs3v hs3c hs0_nq hcnq hunq hvnq hs3nq hkc_a1 hsp_s0_p hsp_s0_a hsp_s0_b hsp_other_ch0
      ht1_props gD0_ch0 hdeg_D0_4 hS_eq hT_eq hsp_c hse_c hsp_u hse_u hse_v hse_v3 hse_u3 hj0_ge3
      hπ_j1 hπ_j2 hch_mem_j1 hsing_j1 hsp_j2 (E.l12_Pa1_m1_mod3 hd12))

include hmax in
/-- Complete classification of the `deg(D₀) = 4` branch of **Lemma 5.11** (`main.tex:1314-1345`). -/
theorem StandardEndData.lem_l12_Pa1_deg4 (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2)
    (hb2 : T.b = T.a + 2) {s₀ : Fin T.nS} (hs₀_q : T.singSet s₀ ∈ E.singAtQ)
    (hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell - 1) (T.pSet (T.a + 1)) (T.singSet s₀))
    (hdeg_D0_4 : ∀ x ∈ T.pSet (T.a + 1) ∪ T.singSet s₀, T.toGraph.degree x = 4) :
    IsClassifiedMax4 T.toGraph := by
  cases hsp : T.sp s₀ (T.a + 1)
  · cases hi : T.intr (T.a + 1)
    · exact E.lem_l12_Pa1_deg4_case3 hmax hd12 hb2 hs₀_q hsp_j0 hdeg_D0_4 hsp hi
    · exact False.elim (E.lem_l12_Pa1_deg4_case12 hmax hd12 hb2 hs₀_q hsp_j0 hdeg_D0_4 (Or.inr hi))
  · exact False.elim (E.lem_l12_Pa1_deg4_case12 hmax hd12 hb2 hs₀_q hsp_j0 hdeg_D0_4 (Or.inl hsp))

end DGT11Deg4S3

end Papers.arxiv_2510_20802
