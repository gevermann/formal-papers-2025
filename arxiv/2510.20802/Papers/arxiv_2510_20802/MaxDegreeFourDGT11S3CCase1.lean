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
import Papers.arxiv_2510_20802.MaxDegreeFourDGT11S3CCase1UV

/-!
# Section 5 Lemma 5.11 `s₃ = c` Case 1 (`E.lp = 0`, `MaxDegreeFourDGT11S3CCase1`)

Classifies the `E.lp = 0, E.t = 1` branch of the `deg(D₀) = 4, s₃ = c` subcase of
**Lemma 5.11** (`lem:Pa+1sing`, `main.tex:1314-1345`), yielding `sporadicDeg34 15`.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DGT11S3CCase1

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

private lemma lt5_cases {i : ℕ} (hi : i < 5) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega


include hmax in
private lemma lem_l12_Pa1_deg4_s3_eq_c_lp0_iso
    {s₀ c u v sq s₅ : Fin T.nS}
    (ht1 : E.t = 1) (hnP5 : T.nP = 5) (ha2' : T.a = 2) (hb4 : T.b = 4) (hc2 : E.c = 2)
    (hp0 : E.d - 1 - T.ell = 0) (hsq : E.singQ = some sq)
    (hcu : c ≠ u) (hcv : c ≠ v) (huv : u ≠ v) (hc0 : c ≠ s₀) (hu0 : u ≠ s₀) (hv0 : v ≠ s₀)
    (hunq : E.singQ ≠ some u) (hvnq : E.singQ ≠ some v)
    (hsq_ne : sq ≠ s₀ ∧ sq ≠ c ∧ sq ≠ u ∧ sq ≠ v)
    (hs5_ne : s₅ ≠ s₀ ∧ s₅ ≠ c ∧ s₅ ≠ u ∧ s₅ ≠ v ∧ s₅ ≠ sq ∧ E.singQ ≠ some s₅)
    (hcov : ∀ s : Fin T.nS, s = s₀ ∨ s = c ∨ s = u ∨ s = v ∨ s = sq ∨ s = s₅)
    (hi0 : T.intr 0 = false) (hi1 : T.intr 1 = false) (hi_a1 : T.intr (T.a + 1) = false)
    (hi_ab_k : T.intr T.a = true ∧ T.intr T.b = true ∧ T.k22 T.a T.b = false)
    (hkc_a1 : T.k22Count (T.a + 1) = 0) (hk_14 : T.k22 1 4 = false)
    (hsp_s0_p : T.sp s₀ (E.d - 1 - T.ell) = true)
    (hsp_s0_a : T.sp s₀ T.a = false) (hsp_s0_b : T.sp s₀ T.b = false)
    (hsp0a1 : T.sp s₀ (T.a + 1) = false) (hsp_c : T.sp c (T.a + 1) = true)
    (hsp_u : T.sp u (T.a + 1) = true) (hsp_v : T.sp v (T.a + 1) = false)
    (hsp_u1 : T.sp u 1 = false) (hsp_v1 : T.sp v 1 = false)
    (hsp_sq_0 : T.sp sq 0 = false) (hsp_sq1 : T.sp sq 1 = false)
    (hsp_sq_2 : T.sp sq 2 = false) (hsp_sq_3 : T.sp sq 3 = false) (hsp_sq_4 : T.sp sq 4 = true)
    (hsp_s5_1 : T.sp s₅ 1 = true)
    (hsp_a1_iff : ∀ s : Fin T.nS, T.sp s (T.a + 1) = true ↔ s = c ∨ s = u)
    (hsp_other_ch0 : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.sp s (E.d - 1 - T.ell) = false ∧ T.sp s T.a = false ∧ T.sp s T.b = false)
    (ht1_props : E.t = 1 → ∀ sq' : Fin T.nS, E.singQ = some sq' →
      T.sp sq' (T.a + 1) = false ∧ T.sp s₀ (E.c - 1) = false ∧ T.singEdge sq' s₀ = false)
    (hc_sp_only : ∀ i < T.nP, T.sp c i = true → i = T.a + 1)
    (hse_c : T.singEdge s₀ c = true) (hse_cs0 : T.singEdge c s₀ = true)
    (hse_v : T.singEdge s₀ v = true) (hse_vc : T.singEdge v c = true)
    (hse_cv : T.singEdge c v = true) (huv_t : T.singEdge u v = true)
    (hse_sqs5 : T.singEdge sq s₅ = true) (hs5_no_M2 : T.singEdge v s₅ = false)
    (hse_s0_iff : ∀ s : Fin T.nS, T.singEdge s₀ s = true ↔ s = c ∨ s = v)
    (hc_se_only : ∀ s : Fin T.nS, T.singEdge c s = true → s = s₀ ∨ s = v)
    (hs5_uniq : ∀ s : Fin T.nS, T.singEdge sq s = true → s = s₅)
    (hu_ss1 : T.singSingCount u = 1) :
    IsClassifiedMax4 T.toGraph := by
  have ha13 : T.a + 1 = 3 := by clear * - ha2'; omega
  have hc1 : E.c - 1 = 1 := by clear * - hc2; omega
  have hkc_all : ∀ i < 5, ∀ j < 5, T.k22 i j = false := fun i hi j hj ↦ by
    rcases lt5_cases hi with rfl | rfl | rfl | rfl | rfl
    · exact (hT.k22_zero_at_zero hmax j).1
    · rcases lt5_cases hj with rfl | rfl | rfl | rfl | rfl
      · exact (hT.k22_zero_at_zero hmax 1).2
      · exact T.k22_clean 1 1 (Or.inl ⟨by decide, by decide⟩)
      · exact T.k22_clean 1 2 (Or.inl ⟨by decide, by decide⟩)
      · exact (T.k22_symm 1 3).trans (ha13 ▸ (T.k22Count_eq_zero_iff (T.a + 1)).1 hkc_a1 1)
      · exact hk_14
    · exact ha2' ▸ (hT.k22_zero_at_a hmax j).1
    · exact ha13 ▸ (T.k22Count_eq_zero_iff (T.a + 1)).1 hkc_a1 j
    · rcases lt5_cases hj with rfl | rfl | rfl | rfl | rfl
      · exact (hT.k22_zero_at_zero hmax 4).2
      · exact (T.k22_symm 4 1).trans hk_14
      · exact ha2' ▸ (hT.k22_zero_at_a hmax 4).2
      · exact T.k22_clean 4 3 (Or.inl ⟨by decide, by decide⟩)
      · exact T.k22_clean 4 4 (Or.inl ⟨by decide, by decide⟩)
  have hsp_v_all : ∀ i < 5, T.sp v i = false := fun i hi ↦ by
    obtain ⟨v0, va, vb⟩ := hsp_other_ch0 v hv0 hvnq
    rcases lt5_cases hi with rfl | rfl | rfl | rfl | rfl
    · exact hp0 ▸ v0
    · exact hsp_v1
    · exact ha2' ▸ va
    · exact ha13 ▸ hsp_v
    · exact hb4 ▸ vb
  have hsp_s5_all : ∀ i < 5, T.sp s₅ i = decide (i = 1) := fun i hi ↦ by
    obtain ⟨f0, fa, fb⟩ := hsp_other_ch0 s₅ hs5_ne.1 hs5_ne.2.2.2.2.2
    rcases lt5_cases hi with rfl | rfl | rfl | rfl | rfl
    · simpa using hp0 ▸ f0
    · simpa using hsp_s5_1
    · simpa using ha2' ▸ fa
    · simp only [show ¬ (3 = 1) by decide, decide_false]
      cases b : T.sp s₅ 3
      · rfl
      · rcases (hsp_a1_iff s₅).1 (ha13 ▸ b) with rfl | rfl
        · exact absurd rfl hs5_ne.2.1
        · exact absurd rfl hs5_ne.2.2.1
    · simpa using hb4 ▸ fb
  have hse_u_only : ∀ s : Fin T.nS, T.singEdge u s = true → s = v := fun s hs ↦ by
    by_contra hne
    have hsub : ({v, s} : Finset (Fin T.nS)) ⊆ univ.filter (fun t ↦ T.singEdge u t) := by
      intro t ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl <;> exact mem_filter.2 ⟨mem_univ _, by assumption⟩
    have hle := card_le_card hsub; rw [card_pair (Ne.symm hne)] at hle
    simp only [LRTemplate.singSingCount_eq_card] at hu_ss1; clear * - hle hu_ss1; omega
  let f : Fin T.nS → Fin 6 := fun s ↦
    if s = s₀ then 0 else if s = c then 1 else if s = u then 2
    else if s = v then 3 else if s = sq then 4 else 5
  let g : Fin 6 → Fin T.nS := fun i ↦
    match i.1 with | 0 => s₀ | 1 => c | 2 => u | 3 => v | 4 => sq | _ => s₅
  let σ : Fin T.nS ≃ Fin 6 :=
    { toFun := f, invFun := g
      left_inv := fun s ↦ by
        rcases hcov s with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [f, g, hc0, hu0, hv0, hsq_ne.1, hs5_ne.1, hcu.symm, hcv.symm,
            hsq_ne.2.1, hs5_ne.2.1, huv.symm, hsq_ne.2.2.1, hs5_ne.2.2.1,
            hsq_ne.2.2.2, hs5_ne.2.2.2.1, hs5_ne.2.2.2.2.1]
      right_inv := fun i ↦ by
        fin_cases i <;>
          simp [f, g, hc0, hu0, hv0, hsq_ne.1, hs5_ne.1, hcu.symm, hcv.symm,
            hsq_ne.2.1, hs5_ne.2.1, huv.symm, hsq_ne.2.2.1, hs5_ne.2.2.1,
            hsq_ne.2.2.2, hs5_ne.2.2.2.1, hs5_ne.2.2.2.2.1] }
  have hσ0 : σ s₀ = 0 := by simp [σ, f]
  have hσ1 : σ c = 1 := by simp [σ, f, hc0]
  have hσ2 : σ u = 2 := by simp [σ, f, hu0, hcu.symm]
  have hσ3 : σ v = 3 := by simp [σ, f, hv0, hcv.symm, huv.symm]
  have hσ4 : σ sq = 4 := by simp [σ, f, hsq_ne.1, hsq_ne.2.1, hsq_ne.2.2.1, hsq_ne.2.2.2]
  have hσ5 : σ s₅ = 5 := by
    simp [σ, f, hs5_ne.1, hs5_ne.2.1, hs5_ne.2.2.1, hs5_ne.2.2.2.1, hs5_ne.2.2.2.2.1]
  refine IsClassifiedMax4.of_sporadic34 15 (by decide) ?_
  simp only [sporadicDeg34_eq_cases]
  refine T.iso_mkLRTemplate hnP5 ha2' hb4 σ ?_ (fun i hi j hj _ ↦ by
    rw [hkc_all i hi j hj]; simp) ?_ ?_
  · intro i hi
    rcases lt5_cases hi with rfl | rfl | rfl | rfl | rfl
    · simp [hi0]
    · simp [hi1]
    · simp [ha2' ▸ hi_ab_k.1]
    · simp [ha13 ▸ hi_a1]
    · simp [hb4 ▸ hi_ab_k.2.1]
  · intro s i hi
    have hcf : ∀ j < 5, j ≠ 3 → T.sp c j = false := fun j hj h3 ↦ by
      cases b : T.sp c j
      · rfl
      · have hja := hc_sp_only j (hnP5 ▸ hj) b; clear * - hja ha13 h3; omega
    rcases hcov s with hs | hs | hs | hs | hs | hs
    · rw [hs, hσ0]; rcases lt5_cases hi with rfl | rfl | rfl | rfl | rfl
      · simp [hp0 ▸ hsp_s0_p]
      · simp [hc1 ▸ (ht1_props ht1 sq hsq).2.1]
      · simp [ha2' ▸ hsp_s0_a]
      · simp [ha13 ▸ hsp0a1]
      · simp [hb4 ▸ hsp_s0_b]
    · rw [hs, hσ1]; rcases lt5_cases hi with rfl | rfl | rfl | rfl | rfl
      · simp [hcf 0 (by decide) (by decide)]
      · simp [hcf 1 (by decide) (by decide)]
      · simp [hcf 2 (by decide) (by decide)]
      · simp [ha13 ▸ hsp_c]
      · simp [hcf 4 (by decide) (by decide)]
    · rw [hs, hσ2]; obtain ⟨u0, ua, ub⟩ := hsp_other_ch0 u hu0 hunq
      rcases lt5_cases hi with rfl | rfl | rfl | rfl | rfl
      · simp [hp0 ▸ u0]
      · simp [hsp_u1]
      · simp [ha2' ▸ ua]
      · simp [ha13 ▸ hsp_u]
      · simp [hb4 ▸ ub]
    · rw [hs, hσ3, hsp_v_all i hi]
      rcases lt5_cases hi with rfl | rfl | rfl | rfl | rfl <;> decide
    · rw [hs, hσ4]; rcases lt5_cases hi with rfl | rfl | rfl | rfl | rfl
      · simp [hsp_sq_0]
      · simp [hsp_sq1]
      · simp [hsp_sq_2]
      · simp [hsp_sq_3]
      · simp [hsp_sq_4]
    · rw [hs, hσ5, hsp_s5_all i hi]
      rcases lt5_cases hi with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro s₁ s₂ hne
    have hs0_f : ∀ s : Fin T.nS, s ≠ c → s ≠ v → T.singEdge s₀ s = false := fun s h1 h2 ↦ by
      cases b : T.singEdge s₀ s
      · rfl
      · rcases (hse_s0_iff s).1 b with rfl | rfl <;> contradiction
    have hc_f : ∀ s : Fin T.nS, s ≠ s₀ → s ≠ v → T.singEdge c s = false := fun s h1 h2 ↦ by
      cases b : T.singEdge c s
      · rfl
      · rcases hc_se_only s b with rfl | rfl <;> contradiction
    have hu_f : ∀ s : Fin T.nS, s ≠ v → T.singEdge u s = false := fun s h1 ↦ by
      cases b : T.singEdge u s
      · rfl
      · exact absurd (hse_u_only s b) h1
    have hsq_f : ∀ s : Fin T.nS, s ≠ s₅ → T.singEdge sq s = false := fun s h1 ↦ by
      cases b : T.singEdge sq s
      · rfl
      · exact absurd (hs5_uniq s b) h1
    have e0u : T.singEdge s₀ u = false := hs0_f u hcu.symm huv
    have e0q : T.singEdge s₀ sq = false := hs0_f sq hsq_ne.2.1 hsq_ne.2.2.2
    have e05 : T.singEdge s₀ s₅ = false := hs0_f s₅ hs5_ne.2.1 hs5_ne.2.2.2.1
    have ecu : T.singEdge c u = false := hc_f u hu0 huv
    have ecq : T.singEdge c sq = false := hc_f sq hsq_ne.1 hsq_ne.2.2.2
    have ec5 : T.singEdge c s₅ = false := hc_f s₅ hs5_ne.1 hs5_ne.2.2.2.1
    have euq : T.singEdge u sq = false := hu_f sq hsq_ne.2.2.2
    have eu5 : T.singEdge u s₅ = false := hu_f s₅ hs5_ne.2.2.2.1
    have evq : T.singEdge v sq = false := (T.singEdge_symm v sq).trans (hsq_f v hs5_ne.2.2.2.1.symm)
    rcases hcov s₁ with h1 | h1 | h1 | h1 | h1 | h1 <;>
      rcases hcov s₂ with h2 | h2 | h2 | h2 | h2 | h2 <;>
      (rw [h1, h2] at hne ⊢
       first
       | exact absurd rfl hne
       | (rw [hσ0, hσ1, hse_c]; decide)
       | (rw [hσ1, hσ0, hse_cs0]; decide)
       | (rw [hσ0, hσ2, e0u]; decide)
       | (rw [hσ2, hσ0, (T.singEdge_symm u s₀).trans e0u]; decide)
       | (rw [hσ0, hσ3, hse_v]; decide)
       | (rw [hσ3, hσ0, (T.singEdge_symm v s₀).trans hse_v]; decide)
       | (rw [hσ0, hσ4, e0q]; decide)
       | (rw [hσ4, hσ0, (T.singEdge_symm sq s₀).trans e0q]; decide)
       | (rw [hσ0, hσ5, e05]; decide)
       | (rw [hσ5, hσ0, (T.singEdge_symm s₅ s₀).trans e05]; decide)
       | (rw [hσ1, hσ2, ecu]; decide)
       | (rw [hσ2, hσ1, (T.singEdge_symm u c).trans ecu]; decide)
       | (rw [hσ1, hσ3, hse_cv]; decide)
       | (rw [hσ3, hσ1, hse_vc]; decide)
       | (rw [hσ1, hσ4, ecq]; decide)
       | (rw [hσ4, hσ1, (T.singEdge_symm sq c).trans ecq]; decide)
       | (rw [hσ1, hσ5, ec5]; decide)
       | (rw [hσ5, hσ1, (T.singEdge_symm s₅ c).trans ec5]; decide)
       | (rw [hσ2, hσ3, huv_t]; decide)
       | (rw [hσ3, hσ2, (T.singEdge_symm v u).trans huv_t]; decide)
       | (rw [hσ2, hσ4, euq]; decide)
       | (rw [hσ4, hσ2, (T.singEdge_symm sq u).trans euq]; decide)
       | (rw [hσ2, hσ5, eu5]; decide)
       | (rw [hσ5, hσ2, (T.singEdge_symm s₅ u).trans eu5]; decide)
       | (rw [hσ3, hσ4, evq]; decide)
       | (rw [hσ4, hσ3, (T.singEdge_symm sq v).trans evq]; decide)
       | (rw [hσ3, hσ5, hs5_no_M2]; decide)
       | (rw [hσ5, hσ3, (T.singEdge_symm s₅ v).trans hs5_no_M2]; decide)
       | (rw [hσ4, hσ5, hse_sqs5]; decide)
       | (rw [hσ5, hσ4, (T.singEdge_symm s₅ sq).trans hse_sqs5]; decide))

include hmax in
private lemma lem_l12_Pa1_deg4_s3_eq_c_lp0_deg3
    {s₀ c u v sq : Fin T.nS} {j₀ : ℕ} {W M M1 : Finset (LRVertex T)}
    (ht1 : E.t = 1) (hnP5 : T.nP = 5) (ha2' : T.a = 2) (hb4 : T.b = 4) (hc2 : E.c = 2)
    (hp0 : E.d - 1 - T.ell = 0) (hsq : E.singQ = some sq)
    (hcu : c ≠ u) (hcv : c ≠ v) (huv : u ≠ v) (hc0 : c ≠ s₀) (hu0 : u ≠ s₀) (hv0 : v ≠ s₀)
    (hunq : E.singQ ≠ some u) (hvnq : E.singQ ≠ some v)
    (hsq_ne : sq ≠ s₀ ∧ sq ≠ c ∧ sq ≠ u ∧ sq ≠ v)
    (hM_eq : M = T.singSet u ∪ T.singSet v) (hM1_eq : M1 = T.pSet 1 ∪ T.singSet sq)
    (hW_no_sing : ∀ s : Fin T.nS, s ≠ s₀ → s ≠ c → (.inr s : LRVertex T) ∉ W)
    (hW_cov_sing : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∈ W → s = s₀ ∨ s = c)
    (hW_card : 3 ≤ W.card) (hc_in_W : (.inr c : LRVertex T) ∈ W)
    (hdeg_W : ∀ x ∈ W, T.toGraph.degree x = 4)
    (hW_cl' : ∀ x ∈ W, degInto T.toGraph (W ∪ M ∪ M1) x = 4)
    (hdisj_uv : Disjoint (T.singSet u) (T.singSet v))
    (hdisj_WM : Disjoint W M) (hdisj_MM1 : Disjoint M M1)
    (gM_W : classDeg T.toGraph M W = some 2)
    (gM_M : classDeg T.toGraph M M = some (T.singEdge u v).toNat)
    (gM_M1 : classDeg T.toGraph M M1 = some 0)
    (gM1_M : classDeg T.toGraph M1 M = some 0)
    (gM1_W : classDeg T.toGraph M1 W = some 2)
    (hM1_mod3 : ∀ sq' : Fin T.nS, E.singQ = some sq' → ∀ s : Fin T.nS, E.singQ ≠ some s →
      T.sp s (E.c - 1) = T.singEdge sq' s ∧
        degInto T.toGraph (T.pSet (E.c - 1) ∪ T.singSet sq') (.inr s) =
          3 * (T.sp s (E.c - 1)).toNat)
    (hM_bal_sing : ∀ s : Fin T.nS, s ≠ s₀ → s ≠ c → s ≠ u → s ≠ v → E.singQ ≠ some s →
      T.singEdge u s = T.singEdge v s)
    (hi0 : T.intr 0 = false) (hi_a1 : T.intr (T.a + 1) = false)
    (hi_ab_k : T.intr T.a = true ∧ T.intr T.b = true ∧ T.k22 T.a T.b = false)
    (hkc_a1 : T.k22Count (T.a + 1) = 0) (hk_14 : T.k22 1 4 = false)
    (hsp_s0_p : T.sp s₀ (E.d - 1 - T.ell) = true)
    (hsp_s0_a : T.sp s₀ T.a = false) (hsp_s0_b : T.sp s₀ T.b = false)
    (hsp0a1 : T.sp s₀ (T.a + 1) = false) (hsp_c : T.sp c (T.a + 1) = true)
    (hsp_u : T.sp u (T.a + 1) = true) (hsp_v : T.sp v (T.a + 1) = false)
    (hsp_u1 : T.sp u 1 = false) (hsp_v1 : T.sp v 1 = false)
    (hse_squ : T.singEdge sq u = false) (hse_sqv : T.singEdge sq v = false)
    (hsp_sq_0 : T.sp sq 0 = false) (hsp_sq_2 : T.sp sq 2 = false)
    (hsp_sq_3 : T.sp sq 3 = false) (hsp_sq_4 : T.sp sq 4 = true)
    (hsp_a1_iff : ∀ s : Fin T.nS, T.sp s (T.a + 1) = true ↔ s = c ∨ s = u)
    (hsp_other_ch0 : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.sp s (E.d - 1 - T.ell) = false ∧ T.sp s T.a = false ∧ T.sp s T.b = false)
    (ht1_props : E.t = 1 → ∀ sq' : Fin T.nS, E.singQ = some sq' →
      T.sp sq' (T.a + 1) = false ∧ T.sp s₀ (E.c - 1) = false ∧ T.singEdge sq' s₀ = false)
    (hc_sp_only : ∀ i < T.nP, T.sp c i = true → i = T.a + 1)
    (hse_c : T.singEdge s₀ c = true) (hse_cs0 : T.singEdge c s₀ = true)
    (hse_u : T.singEdge s₀ u = false) (hse_uc : T.singEdge u c = false)
    (hse_v : T.singEdge s₀ v = true) (hse_vc : T.singEdge v c = true)
    (hse_cv : T.singEdge c v = true)
    (hse_s0_iff : ∀ s : Fin T.nS, T.singEdge s₀ s = true ↔ s = c ∨ s = v)
    (hc_se_only : ∀ s : Fin T.nS, T.singEdge c s = true → s = s₀ ∨ s = v)
    (hj0_ge6 : 6 ≤ j₀) (hj5_lt : (j₀ - 5) + 1 < Fintype.card (LRVertex T))
    (hCr_j5' : splitClass hT.isLR (j₀ - 5) hj5_lt = M ∪ M1)
    (hW_j5 : W ∈ colorPartition T.toGraph (j₀ - 5))
    (hMM1_j5 : M ∪ M1 ∈ colorPartition T.toGraph (j₀ - 5))
    (hsing_j5 : ∀ s : Fin T.nS, s ≠ s₀ → s ≠ c → s ≠ u → s ≠ v → E.singQ ≠ some s →
      T.singSet s ∈ colorPartition T.toGraph (j₀ - 5))
    (hpart_j5 : ∀ B ∈ colorPartition T.toGraph (j₀ - 5),
      B = M ∪ M1 ∨ B = W ∨ ∃ s' : Fin T.nS,
        s' ≠ s₀ ∧ s' ≠ c ∧ s' ≠ u ∧ s' ≠ v ∧ s' ≠ sq ∧ E.singQ ≠ some s' ∧ B = T.singSet s')
    (hdeg_MM1_all : ∀ x ∈ M ∪ M1, T.toGraph.degree x = T.toGraph.degree (.inr sq))
    (hdeg_sq3 : T.toGraph.degree (.inr sq) = 3) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  have hdeg_MM1_3 : ∀ x ∈ M ∪ M1, T.toGraph.degree x = 3 := fun x hx ↦
    (hdeg_MM1_all x hx).trans hdeg_sq3
  have hsp_sq1 : T.sp sq 1 = false := by
    cases b : T.sp sq 1
    · rfl
    · exfalso
      have hpc : 2 ≤ T.singPairCount sq := by
        have hsub : ({1, 4} : Finset ℕ) ⊆ (range T.nP).filter (fun i ↦ T.sp sq i) := by
          intro i hi; simp only [mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl
          · exact mem_filter.2 ⟨mem_range.2 (by clear * - hnP5; omega), b⟩
          · exact mem_filter.2 ⟨mem_range.2 (by clear * - hnP5; omega), hsp_sq_4⟩
        have hle := card_le_card hsub; rw [card_pair (by decide)] at hle; exact hle
      have hds := T.degree_sing_eq ha2 hab sq; clear * - hds hpc hdeg_sq3; omega
  have hspc_sq1 : T.singPairCount sq = 1 := by
    have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {4} := by
      ext i; simp only [mem_filter, mem_range, mem_singleton]
      refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by clear * - h hnP5; omega, h ▸ hsp_sq_4⟩⟩
      rcases lt5_cases (hnP5 ▸ hi) with rfl | rfl | rfl | rfl | rfl
      · rw [hsp_sq_0] at hs; cases hs
      · rw [hsp_sq1] at hs; cases hs
      · rw [hsp_sq_2] at hs; cases hs
      · rw [hsp_sq_3] at hs; cases hs
      · rfl
    simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
  have hss_sq1 : T.singSingCount sq = 1 := by
    have hds := T.degree_sing_eq ha2 hab sq; clear * - hds hdeg_sq3 hspc_sq1; omega
  obtain ⟨s₅, hs₅_f⟩ := card_pos.1 (by
    simp only [LRTemplate.singSingCount_eq_card] at hss_sq1; clear * - hss_sq1; omega :
    0 < (univ.filter (fun s : Fin T.nS ↦ T.singEdge sq s)).card)
  have hse_sqs5 : T.singEdge sq s₅ = true := (mem_filter.1 hs₅_f).2
  have hs5_uniq : ∀ s : Fin T.nS, T.singEdge sq s = true → s = s₅ := fun s hs ↦ by
    by_contra hne
    have hsub : ({s₅, s} : Finset (Fin T.nS)) ⊆ univ.filter (fun t ↦ T.singEdge sq t) := by
      intro t ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl <;> exact mem_filter.2 ⟨mem_univ _, by assumption⟩
    have hle := card_le_card hsub; rw [card_pair (Ne.symm hne)] at hle
    simp only [LRTemplate.singSingCount_eq_card] at hss_sq1; clear * - hle hss_sq1; omega
  have hs5_ne : s₅ ≠ s₀ ∧ s₅ ≠ c ∧ s₅ ≠ u ∧ s₅ ≠ v ∧ s₅ ≠ sq ∧ E.singQ ≠ some s₅ := by
    have h5sq : s₅ ≠ sq := fun e ↦ by rw [e, T.singEdge_irrefl] at hse_sqs5; cases hse_sqs5
    have h5nq : E.singQ ≠ some s₅ := fun e ↦ h5sq (Option.some.inj (hsq.symm.trans e)).symm
    refine ⟨fun e ↦ (by rw [e, (ht1_props ht1 sq hsq).2.2] at hse_sqs5; cases hse_sqs5),
      fun e ↦ (by
        rcases hc_se_only sq ((T.singEdge_symm c sq).trans (e ▸ hse_sqs5)) with h | h
        · exact hsq_ne.1 h
        · exact hsq_ne.2.2.2 h),
      fun e ↦ (by rw [e, hse_squ] at hse_sqs5; cases hse_sqs5),
      fun e ↦ (by rw [e, hse_sqv] at hse_sqs5; cases hse_sqs5), h5sq, h5nq⟩
  have hsp_s5_1 : T.sp s₅ 1 = true := by
    have hbe := (hM1_mod3 sq hsq s₅ hs5_ne.2.2.2.2.2).1
    rw [show E.c - 1 = 1 by clear * - hc2; omega, hse_sqs5] at hbe; exact hbe
  have hs5_no_M : T.singEdge u s₅ = false ∧ T.singEdge v s₅ = false := by
    have hbal := hM_bal_sing s₅ hs5_ne.1 hs5_ne.2.1 hs5_ne.2.2.1 hs5_ne.2.2.2.1 hs5_ne.2.2.2.2.2
    have huf : T.singEdge u s₅ = false := by
      cases bu : T.singEdge u s₅
      · rfl
      · exfalso
        have hsum := degInto_le_degree (G := T.toGraph) (M ∪ M1) (.inr s₅)
        have hmod := (hM1_mod3 sq hsq s₅ hs5_ne.2.2.2.2.2).2
        rw [show E.c - 1 = 1 by clear * - hc2; omega, hsp_s5_1] at hmod
        rw [degInto_union hdisj_MM1, hM1_eq, hmod, hM_eq, degInto_union hdisj_uv,
          (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₅ u)).2
            (.inr s₅) (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₅ v)).2
            (.inr s₅) (mem_singleton_self _),
          T.singEdge_symm s₅ u, T.singEdge_symm s₅ v, bu, hbal.symm.trans bu] at hsum
        have hle4 := hmax (.inr s₅)
        simp only [Bool.toNat_true] at hsum; clear * - hsum hle4; omega
    exact ⟨huf, hbal.symm.trans huf⟩
  have hi1 : T.intr 1 = false := by
    obtain ⟨x1, hx1⟩ := T.pSet_nonempty (m := 1) (by clear * - hnP5; omega)
    have hd3 := hdeg_MM1_3 x1 (mem_union_right _ (hM1_eq ▸ mem_union_left _ hx1))
    rw [T.degree_of_mem_pSet ha2 hab hb (by clear * - hnP5; omega) hx1] at hd3
    simp only [LRTemplate.pairDegVal_eq_sum] at hd3
    have hspc1 : 1 ≤ T.spCount 1 := by
      simp only [LRTemplate.spCount_eq_card]
      exact card_pos.2 ⟨s₅, mem_filter.2 ⟨mem_univ _, hsp_s5_1⟩⟩
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 1 + 1 < T.nP by clear * - hnP5; omega,
      ↓reduceIte,
      show (1 : ℕ) ≠ T.a by clear * - ha2'; omega,
      show (1 : ℕ) ≠ T.b by clear * - hb4; omega, or_self] at hd3
    cases b : T.intr 1
    · rfl
    · simp only [b, Bool.toNat_true] at hd3; clear * - hd3 hspc1; omega
  have gM1_M1 : classDeg T.toGraph M1 M1 = some 0 := by
    rw [hM1_eq]
    refine classDeg_union_left ?_ ?_
    · simpa [hi1, hsp_sq1] using
        classDeg_union_right (T.pSet_disjoint_singSet 1 sq)
          (T.classDeg_pSet_self ha2 hab (i := 1) (by clear * - hnP5; omega))
          (T.classDeg_pSet_singSet ha2 hab (i := 1) (by clear * - hnP5; omega) sq).1
    · simpa [hsp_sq1, T.singEdge_irrefl] using
        classDeg_union_right (T.pSet_disjoint_singSet 1 sq)
          (T.classDeg_pSet_singSet ha2 hab (i := 1) (by clear * - hnP5; omega) sq).2
          (T.classDeg_singSet_singSet ha2 hab sq sq)
  have hu_s5 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 5) hj5_lt) (T.singSet s₅) := by
    rw [hCr_j5', isUnbalancedWrt_iff]
    refine ⟨.inr u, mem_union_left _ (hM_eq ▸ mem_union_left _ (mem_singleton_self _)),
      .inr sq, mem_union_right _ (hM1_eq ▸ mem_union_right _ (mem_singleton_self _)), ?_⟩
    rw [(classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab u s₅)).2
        (.inr u) (mem_singleton_self _),
      (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab sq s₅)).2
        (.inr sq) (mem_singleton_self _), hs5_no_M.1, hse_sqs5]; decide
  have hu_pc1 : T.singPairCount u = 1 := by
    have f : (range T.nP).filter (fun i ↦ T.sp u i) = {3} := by
      ext i; simp only [mem_filter, mem_range, mem_singleton]
      refine ⟨fun ⟨hi, hs⟩ ↦ ?_,
        fun h ↦ ⟨by clear * - h hnP5; omega,
          h ▸ (show T.a + 1 = 3 by clear * - ha2'; omega) ▸ hsp_u⟩⟩
      obtain ⟨u0, ua, ub⟩ := hsp_other_ch0 u hu0 hunq
      rcases lt5_cases (hnP5 ▸ hi) with rfl | rfl | rfl | rfl | rfl
      · rw [hp0] at u0; rw [u0] at hs; cases hs
      · rw [hsp_u1] at hs; cases hs
      · rw [ha2'] at ua; rw [ua] at hs; cases hs
      · rfl
      · rw [hb4] at ub; rw [ub] at hs; cases hs
    simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
  have hu_ss1 : T.singSingCount u = 1 := by
    have hdu := T.degree_sing_eq ha2 hab u
    have h3u := hdeg_MM1_3 (.inr u)
      (mem_union_left _ (hM_eq ▸ mem_union_left _ (mem_singleton_self _)))
    clear * - hdu h3u hu_pc1; omega
  have huv_t : T.singEdge u v = true :=
    lem_l12_Pa1_deg4_s3_eq_c_lp0_uv E hnP5 ha2' hb4 hc2 hp0 hM_eq hM1_eq hsq hsq_ne hs5_ne hu0 hv0
      hsp_a1_iff hse_s0_iff hse_u hse_uc hsp_other_ch0 hc_se_only hM_bal_sing hW_card hc_in_W
      hW_no_sing hdeg_W hW_cl' hdisj_uv hdisj_WM hdisj_MM1 gM_W hM1_mod3 hse_squ hsp_s5_1
      hs5_uniq hs5_no_M hdeg_sq3 hu_ss1 hj0_ge6 hj5_lt hCr_j5' hW_j5 hMM1_j5 hsing_j5 hpart_j5 hu_s5
  have hu_self : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 5) hj5_lt) (M ∪ M1) := by
    rw [hCr_j5', isUnbalancedWrt_iff]
    refine ⟨.inr u, mem_union_left _ (hM_eq ▸ mem_union_left _ (mem_singleton_self _)),
      .inr sq, mem_union_right _ (hM1_eq ▸ mem_union_right _ (mem_singleton_self _)), ?_⟩
    rw [degInto_union hdisj_MM1, degInto_union hdisj_MM1,
      (classDeg_eq_some_iff.1 gM_M).2 (.inr u) (hM_eq ▸ mem_union_left _ (mem_singleton_self _)),
      (classDeg_eq_some_iff.1 gM_M1).2 (.inr u) (hM_eq ▸ mem_union_left _ (mem_singleton_self _)),
      (classDeg_eq_some_iff.1 gM1_M).2 (.inr sq)
        (hM1_eq ▸ mem_union_right _ (mem_singleton_self _)),
      (classDeg_eq_some_iff.1 gM1_M1).2 (.inr sq)
        (hM1_eq ▸ mem_union_right _ (mem_singleton_self _)),
      huv_t]; decide
  have hsp_j5 : IsSplitPair T.toGraph (j₀ - 5) (M ∪ M1) (T.singSet s₅) :=
    (isSplitPair_of_two_unbalanced hT.isLR (by clear * - hj0_ge6; omega) hj5_lt hMM1_j5
      (hsing_j5 s₅ hs5_ne.1 hs5_ne.2.1 hs5_ne.2.2.1 hs5_ne.2.2.2.1 hs5_ne.2.2.2.2.2)
      (fun e ↦ by
        have hc := congrArg Finset.card e
        rw [T.card_singSet, card_union_of_disjoint hdisj_MM1, hM_eq,
          card_union_of_disjoint hdisj_uv, T.card_singSet, T.card_singSet] at hc
        clear * - hc; omega)
      hu_self hu_s5).1
  have hMM15_ne_univ : (M ∪ M1) ∪ T.singSet s₅ ≠ univ := fun e ↦ by
    have hm : (.inr s₀ : LRVertex T) ∈ (M ∪ M1) ∪ T.singSet s₅ := e ▸ mem_univ _
    rcases mem_union.1 hm with hMM | h5
    · rcases mem_union.1 hMM with hM' | hM1'
      · rw [hM_eq] at hM'
        rcases mem_union.1 hM' with h1 | h2
        · exact hu0 (Sum.inr.inj (mem_singleton.1 h1)).symm
        · exact hv0 (Sum.inr.inj (mem_singleton.1 h2)).symm
      · rw [hM1_eq] at hM1'
        rcases mem_union.1 hM1' with hp | hs
        · exact not_mem_pSet_inr T s₀ _ hp
        · exact hsq_ne.1 (Sum.inr.inj (mem_singleton.1 hs)).symm
    · exact hs5_ne.1 (Sum.inr.inj (mem_singleton.1 h5)).symm
  have hdeg_s5_3 : T.toGraph.degree (.inr s₅) = 3 := by
    rcases isSplitPair_dichotomy hT.isLR (by clear * - hj0_ge6; omega)
        (by clear * - hj5_lt; omega) hsp_j5 with ⟨_, hu, _⟩ | ⟨_, _, hsame⟩
    · exact absurd hu hMM15_ne_univ
    · exact (hsame (.inr s₅) (mem_union_right _ (mem_singleton_self _)) (.inr sq)
        (mem_union_left _ (mem_union_right _ (hM1_eq ▸ mem_union_right _
          (mem_singleton_self _))))).trans hdeg_sq3
  let S_all := W ∪ M ∪ M1 ∪ T.singSet s₅
  have hS_univ : S_all = univ := by
    by_contra hne
    refine not_degInto_eq_degree_of_isLongRefinement hT.isLR
      ⟨.inr s₅, mem_union_right _ (mem_singleton_self _)⟩ hne fun x hx ↦ ?_
    simp only [mem_union] at hx
    rcases hx with ((hxW | hxM) | hxM1) | hxs5
    · exact le_antisymm (degInto_le_degree (G := T.toGraph) S_all x)
        (((hW_cl' x hxW).trans (hdeg_W x hxW).symm).ge.trans
          (degInto_mono (G := T.toGraph) subset_union_left x))
    · have h3 : degInto T.toGraph (W ∪ M) x = 3 := by
        rw [degInto_union hdisj_WM, (classDeg_eq_some_iff.1 gM_W).2 x hxM,
          (classDeg_eq_some_iff.1 gM_M).2 x hxM, huv_t]; rfl
      exact le_antisymm (degInto_le_degree (G := T.toGraph) S_all x)
        ((h3.trans (hdeg_MM1_3 x (mem_union_left _ hxM)).symm).ge.trans
          (degInto_mono (G := T.toGraph) (subset_union_left.trans subset_union_left) x))
    · have hdisj_W_s5 : Disjoint W (T.singSet s₅) :=
        disjoint_singleton_right.2 (hW_no_sing s₅ hs5_ne.1 hs5_ne.2.1)
      have gM1_s5 : classDeg T.toGraph M1 (T.singSet s₅) = some 1 := by
        rw [hM1_eq]
        exact classDeg_union_left
          (by simpa [hsp_s5_1] using
            (T.classDeg_pSet_singSet ha2 hab (i := 1) (by clear * - hnP5; omega) s₅).1)
          (by simpa [hse_sqs5] using T.classDeg_singSet_singSet ha2 hab sq s₅)
      have h3 : degInto T.toGraph (W ∪ T.singSet s₅) x = 3 := by
        rw [degInto_union hdisj_W_s5, (classDeg_eq_some_iff.1 gM1_W).2 x hxM1,
          (classDeg_eq_some_iff.1 gM1_s5).2 x hxM1]
      exact le_antisymm (degInto_le_degree (G := T.toGraph) S_all x)
        ((h3.trans (hdeg_MM1_3 x (mem_union_right _ hxM1)).symm).ge.trans
          (degInto_mono (G := T.toGraph) (union_subset (subset_union_left.trans
            (subset_union_left.trans subset_union_left)) subset_union_right) x))
    · rw [mem_singleton.1 hxs5, hdeg_s5_3]
      have h3 := (hM1_mod3 sq hsq s₅ hs5_ne.2.2.2.2.2).2
      rw [show E.c - 1 = 1 by clear * - hc2; omega, hsp_s5_1] at h3
      exact le_antisymm ((degInto_le_degree (G := T.toGraph) S_all (.inr s₅)).trans hdeg_s5_3.le)
        ((by rw [hM1_eq]; exact h3.ge : 3 ≤ degInto T.toGraph M1 (.inr s₅)).trans
          (degInto_mono (G := T.toGraph) (subset_union_right.trans subset_union_left) (.inr s₅)))
  have hcov : ∀ s : Fin T.nS, s = s₀ ∨ s = c ∨ s = u ∨ s = v ∨ s = sq ∨ s = s₅ := fun s ↦ by
    have hm : (.inr s : LRVertex T) ∈ S_all := hS_univ ▸ mem_univ _
    simp only [S_all, mem_union] at hm
    rcases hm with ((hW | hM) | hM1) | h5
    · rcases hW_cov_sing s hW with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rw [hM_eq] at hM; rcases mem_union.1 hM with hu' | hv'
      · exact Or.inr (Or.inr (Or.inl (Sum.inr.inj (mem_singleton.1 hu'))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Sum.inr.inj (mem_singleton.1 hv')))))
    · rw [hM1_eq] at hM1; rcases mem_union.1 hM1 with hp | hq
      · exact absurd hp (not_mem_pSet_inr T s 1)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Sum.inr.inj (mem_singleton.1 hq))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Sum.inr.inj (mem_singleton.1 h5))))))
  exact lem_l12_Pa1_deg4_s3_eq_c_lp0_iso E hmax ht1 hnP5 ha2' hb4 hc2 hp0 hsq hcu hcv huv hc0 hu0
    hv0 hunq hvnq hsq_ne hs5_ne hcov hi0 hi1 hi_a1 hi_ab_k hkc_a1 hk_14 hsp_s0_p hsp_s0_a hsp_s0_b
    hsp0a1 hsp_c hsp_u hsp_v hsp_u1 hsp_v1 hsp_sq_0 hsp_sq1 hsp_sq_2 hsp_sq_3 hsp_sq_4 hsp_s5_1
    hsp_a1_iff hsp_other_ch0 ht1_props hc_sp_only hse_c hse_cs0 hse_v hse_vc hse_cv huv_t hse_sqs5
    hs5_no_M.2 hse_s0_iff hc_se_only hs5_uniq hu_ss1

include hmax in
theorem StandardEndData.lem_l12_Pa1_deg4_s3_eq_c_lp0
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
    (hlp0 : E.lp = 0) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, hj0_ge1, hj0_lt, hchain0, _, _, hπ_j0⟩ :=
    E.d_gt_ell_setup (by omega)
  obtain ⟨hj0_ge2, hs0_nq, hkc_a1, hsp_s0_p, hsp_s0_a, hsp_s0_b, hsp_other_ch0,
      hsp_s0_0, ht1_props, _, _, gD0_ch0, _⟩ :=
    E.l12_Pa1_setup hmax hd12 hb2 hs₀_q hsp_j0
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let j₀ := E.q - T.ell - 1
  let D₀ := T.pSet (T.a + 1) ∪ T.singSet s₀
  let M := T.singSet u ∪ T.singSet v
  let D₁ := D₀ ∪ T.singSet c
  let W := D₁ ∪ E.chainClass 0
  obtain ⟨hd1, hK_pos, hj0_ge6, hch0_eq, hstep0, hi0, hi_ab_k,
      hc_counts, hc_sp_only, hc_se_only, hM_bal_sing, hdeg_D1_4, hdeg_W, hD1_cl_WM, hW_cl,
      hdisj_D1_ch0, hdisj_uv, hdisj_WM, hdisj_M_ch1, hW_j4, hM_j4, hch_j4, hch1_ne_W, hch1_ne_M,
      hsp_j4, gD1_M, gD1_ch1, gM_W, gM_M, hM1_mod3, hM_zero_M1, hM_zero_c6, hM1_ne_univ,
      hsame_Mch1, hW_j5, hMch1_j5, hsing_j5, hπ_j1, hπ_j2, hπ_j3, hπ_j4, hπ_j5⟩ :=
    E.l12_Pa1_deg4_s3_eq_c_setup hmax hd12 hb2 hs₀_q hsp_j0 hdeg_D0_4 hsp0a1 hi_a1
      hcu hcv huv hc0 hu0 hv0 hcnq hunq hvnq hS_eq hT_eq hsp_c hse_c hsp_u hse_u hsp_v hse_v
      hse_vc hse_uc hj0_ge3 hsp_j1 hsp_j2
  have hp0 : E.d - 1 - T.ell = 0 := by omega
  have ht1 : E.t = 1 := by have := E.ht; omega
  have hnP5 : T.nP = 5 := by omega
  have ha2' : T.a = 2 := by omega
  have hb4 : T.b = 4 := by omega
  have hc2 : E.c = 2 := by omega
  have hsp_a1_iff : ∀ s : Fin T.nS, T.sp s (T.a + 1) = true ↔ s = c ∨ s = u := fun s ↦ by
    have : s ∈ univ.filter (fun t : Fin T.nS ↦ T.sp t (T.a + 1)) ↔ s ∈ ({c, u} : Finset _) := by
      rw [hS_eq]
    simpa using this
  have hse_s0_iff : ∀ s : Fin T.nS, T.singEdge s₀ s = true ↔ s = c ∨ s = v := fun s ↦ by
    have : s ∈ univ.filter (fun t : Fin T.nS ↦ T.singEdge s₀ t) ↔ s ∈ ({c, v} : Finset _) := by
      rw [hT_eq]
    simpa using this
  have hse_cs0 : T.singEdge c s₀ = true := (T.singEdge_symm c s₀).trans hse_c
  have hse_cv : T.singEdge c v = true := (T.singEdge_symm c v).trans hse_vc
  have hse_cu : T.singEdge c u = false := (T.singEdge_symm c u).trans hse_uc
  have hj5_lt : (j₀ - 5) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, _, hCr_j5, _⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj5_lt (by simpa [show (j₀ - 5) + 1 = j₀ - 4 by dsimp [j₀]; omega] using hsp_j4)
  obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
  have hspec := E.ht1_spec sq hsq
  let M1 := T.pSet 1 ∪ T.singSet sq
  have hch1_eq : E.chainClass 1 = M1 := by
    simp [StandardEndData.chainClass_eq_ite, hlp0, show E.c - 1 = 1 by omega, hsq, M1]
  have hCr_j5' : splitClass hT.isLR (j₀ - 5) hj5_lt = M ∪ M1 := by
    rw [← hch1_eq]; convert hCr_j5 using 2; omega
  have hdisj_MM1 : Disjoint M M1 := hch1_eq ▸ hdisj_M_ch1
  have hMM1_j5 : M ∪ M1 ∈ colorPartition T.toGraph (j₀ - 5) := hch1_eq ▸ hMch1_j5
  have hW_cl' : ∀ x ∈ W, degInto T.toGraph (W ∪ M ∪ M1) x = 4 := fun x hx ↦ by
    rw [← hch1_eq]; exact hW_cl x hx
  have hW_card : 3 ≤ W.card :=
    (E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)).trans (card_le_card subset_union_right)
  have hc_in_W : (.inr c : LRVertex T) ∈ W :=
    mem_union_left _ (mem_union_right _ (mem_singleton_self _))
  have hW_no_sing : ∀ s : Fin T.nS, s ≠ s₀ → s ≠ c → (.inr s : LRVertex T) ∉ W :=
    fun s h1 h2 hm ↦ by
      simp only [W, D₁, D₀, hch0_eq, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr,
        or_self, false_or, or_false] at hm
      rcases hm with ha | hb
      · exact h1 (Sum.inr.inj (mem_singleton.1 ha))
      · exact h2 (Sum.inr.inj (mem_singleton.1 hb))
  have hsp_sqc : T.sp sq E.c = false := by
    cases b : T.sp sq E.c
    · rfl
    · simp [StandardEndData.chainStepDeg_eq_ite, hlp0, hsq, b] at hstep0
  have hsp_sqn : T.sp sq (T.nP - 1) = true := by
    have := hspec.2.2.2.2.2.1; rw [hsp_sqc] at this; exact this
  have hk_14 : T.k22 1 4 = false := by
    have := hspec.2.2.2.2.1; rw [show E.c - 1 = 1 by omega, show T.nP - 1 = 4 by omega,
      hsp_sqc] at this; exact this
  have hsp_sq_0 : T.sp sq 0 = false := by
    have := hspec.2.2.2.2.2.2.1; rw [show E.d - 1 = 0 by omega, hsp_sqc] at this; exact this
  have hsp_sq_2 : T.sp sq 2 = false := by simpa [hc2] using hsp_sqc
  have hsp_sq_3 : T.sp sq 3 = false := by
    simpa [show T.a + 1 = 3 by omega] using (ht1_props ht1 sq hsq).1
  have hsp_sq_4 : T.sp sq 4 = true := by simpa [show T.nP - 1 = 4 by omega] using hsp_sqn
  obtain ⟨hsp_u1_raw, hse_squ, hsp_v1_raw, hse_sqv, gM_M1_raw⟩ := hM_zero_M1 sq hsq
  have hsp_u1 : T.sp u 1 = false := by simpa [show E.c - 1 = 1 by omega] using hsp_u1_raw
  have hsp_v1 : T.sp v 1 = false := by simpa [show E.c - 1 = 1 by omega] using hsp_v1_raw
  have gM_M1 : classDeg T.toGraph M M1 = some 0 := by
    simpa [M1, show E.c - 1 = 1 by omega] using gM_M1_raw
  have gM1_M : classDeg T.toGraph M1 M = some 0 := by
    refine classDeg_union_left ?_ ?_
    · simpa [hsp_u1, hsp_v1] using classDeg_union_right hdisj_uv
        (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) u).1
        (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) v).1
    · simpa [hse_squ, hse_sqv] using classDeg_union_right hdisj_uv
        (T.classDeg_singSet_singSet ha2 hab sq u) (T.classDeg_singSet_singSet ha2 hab sq v)
  have gM1_W : classDeg T.toGraph M1 W = some 2 := by
    have gD : classDeg T.toGraph M1 D₁ = some 0 :=
      classDeg_eq_some_iff.2 ⟨⟨.inr sq, mem_union_right _ (mem_singleton_self _)⟩, fun y hy ↦ by
        refine degInto_eq_zero_iff.2 fun w hw hadj ↦ ?_
        have hw' := (adj_mem_and_degInto_zero_of_degInto_eq_degree
          ((hD1_cl_WM w hw).trans (hdeg_D1_4 w hw).symm)).1 y hadj.symm
        exact Finset.disjoint_left.1 (disjoint_union_left.2
          ⟨disjoint_of_mem_colorPartition hW_j4 (hch_j4 1 le_rfl hK_pos) hch1_ne_W.symm,
           disjoint_of_mem_colorPartition hM_j4 (hch_j4 1 le_rfl hK_pos) hch1_ne_M.symm⟩)
          hw' (hch1_eq ▸ hy)⟩
    have g0 : classDeg T.toGraph M1 (E.chainClass 0) = some 2 := by
      have hch0_c6 : T.c6 E.d E.c 0 = E.chainClass 0 := by
        simp [StandardEndData.chainClass_eq_ite, hlp0]
      have g := hspec.2.2.2.2.2.2.2.2.2.1
      rw [hch0_c6] at g
      simpa [M1, show E.c - 1 = 1 by omega, hsp_sqc] using g
    exact classDeg_union_right hdisj_D1_ch0 gD g0
  have hdeg_MM1_ge2 : 2 ≤ T.toGraph.degree (.inr sq) := by
    have h2 := (classDeg_eq_some_iff.1 gM1_W).2 (.inr sq) (mem_union_right _ (mem_singleton_self _))
    have hle := degInto_le_degree (G := T.toGraph) W (.inr sq); omega
  have hdeg_MM1_all : ∀ x ∈ M ∪ M1, T.toGraph.degree x = T.toGraph.degree (.inr sq) := fun x hx ↦
    hsame_Mch1 x (hch1_eq ▸ hx) (.inr sq) (hch1_eq ▸ mem_union_right _
      (mem_union_right _ (mem_singleton_self _)))
  have hsq_ne : sq ≠ s₀ ∧ sq ≠ c ∧ sq ≠ u ∧ sq ≠ v :=
    ⟨fun e ↦ hs0_nq (e ▸ hsq), fun e ↦ hcnq (e ▸ hsq),
     fun e ↦ hunq (e ▸ hsq), fun e ↦ hvnq (e ▸ hsq)⟩
  have hdeg_sq_ne2 : T.toGraph.degree (.inr sq) ≠ 2 := fun hd2 ↦ by
    have gMM1_W : classDeg T.toGraph (M ∪ M1) W = some 2 := classDeg_union_left gM_W gM1_W
    have hbal_all : ∀ C ∈ colorPartition T.toGraph (j₀ - 5),
        IsBalancedWrt T.toGraph (M ∪ M1) C := by
      intro C hC
      by_cases hCW : C = W
      · exact hCW ▸ isBalancedWrt_of_classDeg_some gMM1_W
      · refine isBalancedWrt_iff.2 ⟨⟨.inr sq, mem_union_right _
            (mem_union_right _ (mem_singleton_self _))⟩, 0, fun x hx ↦ ?_⟩
        have hd : degInto T.toGraph W x = T.toGraph.degree x :=
          ((classDeg_eq_some_iff.1 gMM1_W).2 x hx).trans ((hdeg_MM1_all x hx).trans hd2).symm
        exact (adj_mem_and_degInto_zero_of_degInto_eq_degree hd).2 C
          (disjoint_of_mem_colorPartition hW_j5 hC (Ne.symm hCW))
    obtain ⟨_, _, A₅, B₅, hsp_j5, hA5m, _, _, _, _, _⟩ :=
      splitClass_spec hT.isLR (i := j₀ - 6) (by dsimp [j₀]; omega)
    rw [show (j₀ - 6) + 1 = j₀ - 5 by dsimp [j₀]; omega] at hsp_j5 hA5m
    have hu := (((lem_work_backwards hT.isLR hT.hcard_gt1 hj5_lt).2
      (by dsimp [j₀]; omega) hsp_j5).1 A₅ hA5m).2 (Or.inl rfl)
    rw [hCr_j5'] at hu
    exact not_isBalancedWrt_of_isUnbalancedWrt hu (hbal_all A₅ hA5m)
  have hdeg_sq_ne4 : T.toGraph.degree (.inr sq) ≠ 4 := fun hd4 ↦
    lem_l12_Pa1_deg4_s3_eq_c_lp0_ne4 E hmax ht1 hnP5 ha2' hb4 hc2 hp0 rfl rfl hsq hsq_ne
      huv hu0 hv0 hunq hsp_a1_iff hse_s0_iff hsp_u hse_u hse_uc hsp_other_ch0 ht1_props hc_se_only
      hM_bal_sing hW_card hc_in_W hW_no_sing hdeg_W hW_cl' hdisj_uv hdisj_WM hdisj_MM1 gM_W gM_M
      hM1_mod3 hsp_sq_0 hsp_sq_2 hsp_sq_3 hsp_sq_4 hsp_u1 hse_squ hse_sqv gM_M1 gM1_M hj0_ge6
      hj5_lt hCr_j5' hW_j5 hMM1_j5 hsing_j5 hdeg_MM1_all hd4
  have hdeg_sq3 : T.toGraph.degree (.inr sq) = 3 := by
    have h4 := hmax (.inr sq); clear * - h4 hdeg_MM1_ge2 hdeg_sq_ne2 hdeg_sq_ne4; omega
  have hW_cov_sing : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∈ W → s = s₀ ∨ s = c := fun s hm ↦ by
    simp only [W, D₁, D₀, hch0_eq, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr,
      or_self, false_or, or_false] at hm
    rcases hm with h1 | h2
    · exact Or.inl (Sum.inr.inj (mem_singleton.1 h1))
    · exact Or.inr (Sum.inr.inj (mem_singleton.1 h2))
  have hpart_j5 : ∀ B ∈ colorPartition T.toGraph (j₀ - 5),
      B = M ∪ M1 ∨ B = W ∨ ∃ s' : Fin T.nS,
        s' ≠ s₀ ∧ s' ≠ c ∧ s' ≠ u ∧ s' ≠ v ∧ s' ≠ sq ∧ E.singQ ≠ some s' ∧ B = T.singSet s' := by
    intro B hB5; rw [hπ_j5] at hB5
    rcases mem_insert.1 hB5 with rfl | hBe5
    · exact Or.inl (by rw [hch1_eq])
    · have hB4 := (mem_erase.1 (mem_erase.1 hBe5).2).2; rw [hπ_j4] at hB4
      rcases mem_insert.1 hB4 with rfl | hBe4
      · exact Or.inr (Or.inl rfl)
      · have hB3 := (mem_erase.1 (mem_erase.1 hBe4).2).2; rw [hπ_j3] at hB3
        rcases mem_insert.1 hB3 with rfl | hBe3
        · exact absurd rfl (mem_erase.1 (mem_erase.1 hBe4).2).1
        · have hB2 := (mem_erase.1 (mem_erase.1 hBe3).2).2; rw [hπ_j2] at hB2
          rcases mem_insert.1 hB2 with rfl | hBe2
          · exact absurd rfl (mem_erase.1 (mem_erase.1 hBe5).2).1
          · have hB1 := (mem_erase.1 (mem_erase.1 hBe2).2).2; rw [hπ_j1] at hB1
            rcases mem_insert.1 hB1 with rfl | hBe1
            · exact absurd rfl (mem_erase.1 (mem_erase.1 hBe3).2).1
            · have hB0 := (mem_erase.1 (mem_erase.1 hBe1).2).2; rw [hπ_j0] at hB0
              simp only [mem_union] at hB0
              rcases hB0 with ((hSing | hCh) | hP) | hMt
              · obtain ⟨s', hs'_f, rfl⟩ := mem_image.1 hSing
                have hnq' : E.singQ ≠ some s' := (mem_filter.1 hs'_f).2
                exact Or.inr (Or.inr ⟨s',
                  fun e ↦ (mem_erase.1 hBe1).1 (e ▸ rfl),
                  fun e ↦ (mem_erase.1 hBe3).1 (e ▸ rfl),
                  fun e ↦ (mem_erase.1 (mem_erase.1 hBe2).2).1 (e ▸ rfl),
                  fun e ↦ (mem_erase.1 hBe2).1 (e ▸ rfl),
                  fun e ↦ hnq' (e ▸ hsq), hnq', rfl⟩)
              · obtain ⟨k, hk, rfl⟩ := mem_image.1 hCh; rw [mem_Iic] at hk
                exact absurd ((show k = 0 by clear * - hk hlp0; omega) ▸ rfl) (mem_erase.1 hBe4).1
              · obtain ⟨i, hi_f, rfl⟩ := mem_image.1 hP
                obtain ⟨hi_lt, hcond⟩ := mem_filter.1 hi_f; rw [mem_range] at hi_lt
                rcases hcond with hi0' | ⟨hia, hib⟩
                · clear * - hi0' hd1; omega
                · exact absurd ((show i = T.a + 1 by clear * - hia hib hb2; omega) ▸ rfl)
                    (mem_erase.1 (mem_erase.1 hBe1).2).1
              · simp only [StandardEndData.mt_eq_cases] at hMt; rw [hsq] at hMt
                rw [mem_singleton.1 hMt] at hBe5
                have hM1_eq' : T.pSet (E.c - 1) ∪ T.singSet sq = E.chainClass 1 := by
                  rw [hch1_eq, show E.c - 1 = 1 by clear * - hc2; omega]
                exact absurd hM1_eq' (mem_erase.1 hBe5).1
  exact lem_l12_Pa1_deg4_s3_eq_c_lp0_deg3 E hmax ht1 hnP5 ha2' hb4 hc2 hp0 hsq hcu hcv huv hc0 hu0
    hv0 hunq hvnq hsq_ne rfl rfl hW_no_sing hW_cov_sing hW_card hc_in_W hdeg_W hW_cl' hdisj_uv
    hdisj_WM hdisj_MM1 gM_W gM_M gM_M1 gM1_M gM1_W hM1_mod3 hM_bal_sing hi0 hi_a1 hi_ab_k hkc_a1
    hk_14 hsp_s0_p hsp_s0_a hsp_s0_b hsp0a1 hsp_c hsp_u hsp_v hsp_u1 hsp_v1 hse_squ hse_sqv hsp_sq_0
    hsp_sq_2 hsp_sq_3 hsp_sq_4 hsp_a1_iff hsp_other_ch0 ht1_props hc_sp_only hse_c hse_cs0 hse_u
    hse_uc hse_v hse_vc hse_cv hse_s0_iff hc_se_only hj0_ge6 hj5_lt hCr_j5' hW_j5 hMM1_j5 hsing_j5
    hpart_j5 hdeg_MM1_all hdeg_sq3

end DGT11S3CCase1

end Papers.arxiv_2510_20802
