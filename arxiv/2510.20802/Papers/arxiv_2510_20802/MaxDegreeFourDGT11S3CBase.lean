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


public import Papers.arxiv_2510_20802.MaxDegreeFourDGT11Base

/-!
# Section 5 Lemma 5.11 `s₃ = c` Shared Setup (`MaxDegreeFourDGT11S3CBase`)

Shared bijection helpers and `j₀ → j₀ - 5` unrolling setup for the `deg(D₀) = 4`, `s₃ = c`
subcase of **Lemma 5.11** (`lem:Pa+1sing`, `main.tex:1314-1345`).
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DGT11S3CBase

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

/-- Helper: build a bijection `Fin n ≃ Fin 4` from 4 distinct elements covering `Fin n`. -/
def equivFin4 {n : ℕ} (a b c d : Fin n) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ x : Fin n, x = a ∨ x = b ∨ x = c ∨ x = d) : Fin n ≃ Fin 4 where
  toFun x := if x = a then 0 else if x = b then 1 else if x = c then 2 else 3
  invFun i := match i.1 with | 0 => a | 1 => b | 2 => c | _ => d
  left_inv x := by
    rcases hcov x with rfl | rfl | rfl | rfl <;>
      simp [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
  right_inv i := by
    fin_cases i <;> simp [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]

/-- Helper: build a bijection `Fin n ≃ Fin 5` from 5 distinct elements covering `Fin n`. -/
def equivFin5 {n : ℕ} (a b c d e : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hcov : ∀ x : Fin n, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e) : Fin n ≃ Fin 5 where
  toFun x :=
    if x = a then 0 else if x = b then 1 else if x = c then 2 else if x = d then 3 else 4
  invFun i := match i.1 with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e
  left_inv x := by
    rcases hcov x with rfl | rfl | rfl | rfl | rfl <;>
      simp [hab.symm, hac.symm, had.symm, hae.symm, hbc.symm, hbd.symm, hbe.symm,
        hcd.symm, hce.symm, hde.symm]
  right_inv i := by
    fin_cases i <;>
      simp [hab.symm, hac.symm, had.symm, hae.symm, hbc.symm, hbd.symm, hbe.symm,
        hcd.symm, hce.symm, hde.symm]

/-- Helper: build a bijection `Fin n ≃ Fin 6` from 6 distinct elements covering `Fin n`. -/
def equivFin6 {n : ℕ} (a b c d e f : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (hcov : ∀ x : Fin n, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e ∨ x = f) : Fin n ≃ Fin 6 where
  toFun x :=
    if x = a then 0 else if x = b then 1 else if x = c then 2
    else if x = d then 3 else if x = e then 4 else 5
  invFun i := match i.1 with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f
  left_inv x := by
    rcases hcov x with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hab.symm, hac.symm, had.symm, hae.symm, haf.symm, hbc.symm, hbd.symm, hbe.symm,
        hbf.symm, hcd.symm, hce.symm, hcf.symm, hde.symm, hdf.symm, hef.symm]
  right_inv i := by
    fin_cases i <;>
      simp [hab.symm, hac.symm, had.symm, hae.symm, haf.symm, hbc.symm, hbd.symm, hbe.symm,
        hbf.symm, hcd.symm, hce.symm, hcf.symm, hde.symm, hdf.symm, hef.symm]

theorem not_mem_pSet_inr (T : LRTemplate) (s : Fin T.nS) (k : ℕ) :
    (.inr s : LRVertex T) ∉ T.pSet k := fun h ↦ by
  simp only [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at h
  split_ifs at h <;> simp at h

include hmax in
private lemma l12_Pa1_deg4_s3_eq_c_not_d2 (hd2 : E.d = T.ell + 2) (hb2 : T.b = T.a + 2)
    (hlp_eq : E.lp = T.ell) (hc_eq : E.c = E.d + E.t) (ha_eq : T.a = E.d + T.ell + E.t)
    (hbl : T.b + T.ell = T.nP - 1)
    {s₀ c u v : Fin T.nS} (hcnq : E.singQ ≠ some c)
    (hdisj_uv : Disjoint (T.singSet u) (T.singSet v))
    (hchain0 : E.chainClass 0 = T.pSet (E.d - 1 - T.ell) ∪ T.c4 0)
    (hsp_s0_p : T.sp s₀ (E.d - 1 - T.ell) = true) (hsp_s0_b : T.sp s₀ T.b = false)
    (hsp_other_ch0 : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.sp s (E.d - 1 - T.ell) = false ∧ T.sp s T.a = false ∧ T.sp s T.b = false)
    (hj0_ge5 : 5 ≤ E.q - T.ell - 1)
    (hj4_lt : (E.q - T.ell - 1 - 4) + 1 < Fintype.card (LRVertex T))
    (hπ_j0 : colorPartition T.toGraph (E.q - T.ell - 1) =
      ((E.singAtQ ∪ (Iic E.lp).image E.chainClass) ∪
        ((range T.nP).filter
          (fun i ↦ i + T.ell + 1 < E.d ∨ (T.a < i ∧ i < T.b))).image T.pSet) ∪
        E.mt)
    (hπ_j1 : colorPartition T.toGraph (E.q - T.ell - 1 - 1) =
      insert (T.pSet (T.a + 1) ∪ T.singSet s₀)
        (((colorPartition T.toGraph (E.q - T.ell - 1)).erase (T.pSet (T.a + 1))).erase
          (T.singSet s₀)))
    (hπ_j2 : colorPartition T.toGraph (E.q - T.ell - 1 - 2) =
      insert (T.singSet u ∪ T.singSet v)
        (((colorPartition T.toGraph (E.q - T.ell - 1 - 1)).erase (T.singSet u)).erase
          (T.singSet v)))
    (hπ_j3 : colorPartition T.toGraph (E.q - T.ell - 1 - 3) =
      insert ((T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet c)
        (((colorPartition T.toGraph (E.q - T.ell - 1 - 2)).erase
          (T.pSet (T.a + 1) ∪ T.singSet s₀)).erase (T.singSet c)))
    (hπ_j4 : colorPartition T.toGraph (E.q - T.ell - 1 - 4) =
      insert (((T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet c) ∪ E.chainClass 0)
        (((colorPartition T.toGraph (E.q - T.ell - 1 - 3)).erase
          ((T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet c)).erase (E.chainClass 0)))
    (hCr_j4' : splitClass hT.isLR (E.q - T.ell - 1 - 4) hj4_lt =
      ((T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet c) ∪ E.chainClass 0)
    (hW_j4 : ((T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet c) ∪ E.chainClass 0 ∈
      colorPartition T.toGraph (E.q - T.ell - 1 - 4))
    (hM_j4 : T.singSet u ∪ T.singSet v ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 4))
    (hch_j4 : ∀ k, 1 ≤ k → k ≤ E.lp + E.t →
      E.chainClass k ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 4))
    (hdeg_W : ∀ x ∈ ((T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet c) ∪ E.chainClass 0,
      T.toGraph.degree x = 4)
    (gD1_zero_outside : ∀ C : Finset (LRVertex T),
      Disjoint ((((T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet c) ∪ E.chainClass 0) ∪
        (T.singSet u ∪ T.singSet v)) C →
      classDeg T.toGraph ((T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet c) C = some 0)
    (hu_W_M : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (E.q - T.ell - 1 - 4) hj4_lt)
      (T.singSet u ∪ T.singSet v)) : False := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  let j₀ := E.q - T.ell - 1
  let D₀ := T.pSet (T.a + 1) ∪ T.singSet s₀
  let M := T.singSet u ∪ T.singSet v
  let D₁ := D₀ ∪ T.singSet c
  let W := D₁ ∪ E.chainClass 0
  by_cases hK0 : E.lp + E.t = 0
  · have ha2' : T.a = 2 := by omega
    have hb4 : T.b = 4 := by omega
    have hnP5 : T.nP = 5 := by omega
    have hspc4 : T.spCount 4 = 0 := (T.spCount_eq_zero_iff 4).2 fun s ↦ by
      by_cases hs : s = s₀
      · exact hs ▸ hb4 ▸ hsp_s0_b
      · exact hb4 ▸ (hsp_other_ch0 s hs (fun e ↦ by have := (E.ht1_spec s e).1; omega)).2.2
    obtain ⟨x4, hx4⟩ := T.pSet_nonempty (m := 4) (by omega)
    have hd4 := hdeg_W x4 (mem_union_right _
      (hchain0 ▸ mem_union_right _ (mem_union_right _ (hb4.symm ▸ hx4))))
    rw [T.degree_of_mem_pSet ha2 hab hb (by omega) hx4] at hd4
    simp only [LRTemplate.pairDegVal_eq_sum] at hd4
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show ¬ (4 + 1 < T.nP) by omega,
      show (4 : ℕ) = T.a ∨ (4 : ℕ) = T.b from Or.inr hb4.symm, ↓reduceIte, hspc4] at hd4
    have hkc4 : T.k22Count 4 = 1 := by
      cases b : T.intr 4 <;> simp only [b, Bool.toNat_false, Bool.toNat_true] at hd4 <;> omega
    obtain ⟨j, hj⟩ := card_pos.1 (by omega : 0 < T.k22Count 4)
    obtain ⟨hj_lt, hk4j⟩ := mem_filter.1 hj; rw [mem_range] at hj_lt
    have hj1 : j = 1 := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · rw [(hT.k22_zero_at_zero hmax 4).2] at hk4j; cases hk4j
      · rfl
      · rw [← ha2', (hT.k22_zero_at_a hmax 4).2] at hk4j; cases hk4j
      · rw [T.k22_clean 4 3 (Or.inl ⟨by decide, by decide⟩)] at hk4j; cases hk4j
      · rw [T.k22_clean 4 4 (Or.inl ⟨by decide, by decide⟩)] at hk4j; cases hk4j
    subst hj1
    have hsp1f := (hT.interior_of_k22_eq_true hmax (by decide) (by omega)
      ((T.k22_symm 1 4).trans hk4j)).2.1 s₀
    have hsp1t : T.sp s₀ 1 = true := by
      simpa [show E.d - 1 - T.ell = 1 by omega] using hsp_s0_p
    rw [hsp1t] at hsp1f; cases hsp1f
  · have hK_pos : 0 < E.lp + E.t := by omega
    have hP0_j0 : T.pSet 0 ∈ colorPartition T.toGraph j₀ := by
      rw [hπ_j0]; exact mem_union_left _ <| mem_union_right _ <| mem_image.2 ⟨0,
        mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩, rfl⟩
    have hP0_j4 : T.pSet 0 ∈ colorPartition T.toGraph (j₀ - 4) := by
      have hP0_j1 : T.pSet 0 ∈ colorPartition T.toGraph (j₀ - 1) := by
        rw [hπ_j1]
        refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr T s₀ 0
          (by rw [e]; exact mem_singleton_self _), mem_erase.2 ⟨fun e ↦ ?_, hP0_j0⟩⟩)
        obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
        exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : 0 ≠ T.a + 1)) hx0 (e ▸ hx0)
      have hP0_j2 : T.pSet 0 ∈ colorPartition T.toGraph (j₀ - 2) := by
        rw [hπ_j2]
        exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr T v 0
          (by rw [e]; exact mem_singleton_self _), mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr T u 0
          (by rw [e]; exact mem_singleton_self _), hP0_j1⟩⟩)
      have hP0_j3 : T.pSet 0 ∈ colorPartition T.toGraph (j₀ - 3) := by
        rw [hπ_j3]
        exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr T c 0
          (by rw [e]; exact mem_singleton_self _), mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr T s₀ 0
          (by rw [e]; exact mem_union_right _ (mem_singleton_self _)), hP0_j2⟩⟩)
      rw [hπ_j4]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦
        not_mem_pSet_inr T c 0 (by rw [e]; exact mem_union_right _ (mem_singleton_self _)),
        hP0_j3⟩⟩)
      have hc := congrArg Finset.card e
      have := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
      rw [T.card_pSet (by omega)] at hc; omega
    have hP0_ne_W : T.pSet 0 ≠ W := fun e ↦
      not_mem_pSet_inr T c 0
        (by rw [e]; exact mem_union_left _ (mem_union_right _ (mem_singleton_self _)))
    have hP0_ne_M : T.pSet 0 ≠ M := fun e ↦
      not_mem_pSet_inr T u 0 (by rw [e]; exact mem_union_left _ (mem_singleton_self _))
    have hch1_ne_W : E.chainClass 1 ≠ W := fun e ↦ by
      have hm : (.inr c : LRVertex T) ∈ E.chainClass 1 := by
        rw [e]; exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
      simp only [StandardEndData.chainClass_eq_ite] at hm; split_ifs at hm with h1l
      · simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr, or_self] at hm
      · cases hsq : E.singQ with
        | none => simp [hsq] at hm
        | some sq =>
          simp only [hsq, mem_union] at hm
          rcases hm with hp | hs
          · exact not_mem_pSet_inr T c _ hp
          · exact hcnq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
    have hch1_ne_M : E.chainClass 1 ≠ M := fun e ↦ by
      have hc := congrArg Finset.card e; have := E.card_chainClass_ge_three (m := 1) hK_pos
      rw [card_union_of_disjoint hdisj_uv, T.card_singSet, T.card_singSet] at hc; omega
    have hch1_ne_P0 : E.chainClass 1 ≠ T.pSet 0 := fun e ↦ by
      have hc := congrArg Finset.card e; have := E.card_chainClass_ge_three (m := 1) hK_pos
      rw [T.card_pSet (by omega)] at hc; omega
    have gch0_P0 : classDeg T.toGraph (E.chainClass 0) (T.pSet 0) = some 1 := by
      rw [hchain0, show E.d - 1 - T.ell = 1 by omega]
      exact classDeg_union_left
        (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr rfl))
        (T.classDeg_P0_c4_zero ha2 hab hb).2
    have gD1_P0 : classDeg T.toGraph D₁ (T.pSet 0) = some 0 :=
      gD1_zero_outside (T.pSet 0) (disjoint_union_left.2
        ⟨disjoint_of_mem_colorPartition hW_j4 hP0_j4 hP0_ne_W.symm,
         disjoint_of_mem_colorPartition hM_j4 hP0_j4 hP0_ne_M.symm⟩)
    have gD1_ch1 : classDeg T.toGraph D₁ (E.chainClass 1) = some 0 :=
      gD1_zero_outside (E.chainClass 1) (disjoint_union_left.2
        ⟨disjoint_of_mem_colorPartition hW_j4 (hch_j4 1 le_rfl hK_pos) hch1_ne_W.symm,
         disjoint_of_mem_colorPartition hM_j4 (hch_j4 1 le_rfl hK_pos) hch1_ne_M.symm⟩)
    have hstep_pos : 1 ≤ E.chainStepDeg 0 := E.chainStepDeg_pos 0
    have hu_P0 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 4) hj4_lt) (T.pSet 0) := by
      rw [hCr_j4']
      exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gD1_P0 gch0_P0
        (by decide)
    have hu_ch1 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 4) hj4_lt)
        (E.chainClass 1) := by
      rw [hCr_j4']
      exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gD1_ch1
        (E.chainClass_consec hmax (m := 0) hK_pos).1 (by omega)
    exact not_three_unbalanced hT.isLR (by omega) hj4_lt
      hM_j4 hP0_j4 (hch_j4 1 le_rfl hK_pos) hP0_ne_M.symm hch1_ne_M.symm hch1_ne_P0.symm
      hu_W_M hu_P0 hu_ch1

include hmax in
private lemma l12_Pa1_deg4_s3_eq_c_M_zero (hd1 : E.d = T.ell + 1)
    (hlp_eq : E.lp = T.ell) (hc_eq : E.c = E.d + E.t) (ha_eq : T.a = E.d + T.ell + E.t)
    (hbl : T.b + T.ell = T.nP - 1)
    {s₀ c u v : Fin T.nS} (hcnq : E.singQ ≠ some c) (hunq : E.singQ ≠ some u)
    (hvnq : E.singQ ≠ some v)
    (hW_j4 : ((T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet c) ∪ E.chainClass 0 ∈
      colorPartition T.toGraph (E.q - T.ell - 1 - 4))
    (hch_j4 : ∀ k, 1 ≤ k → k ≤ E.lp + E.t →
      E.chainClass k ∈ colorPartition T.toGraph (E.q - T.ell - 1 - 4))
    (gM_W : classDeg T.toGraph (T.singSet u ∪ T.singSet v)
      (((T.pSet (T.a + 1) ∪ T.singSet s₀) ∪ T.singSet c) ∪ E.chainClass 0) = some 2) :
    let M := T.singSet u ∪ T.singSet v
    (∀ sq : Fin T.nS, E.singQ = some sq → ∀ s : Fin T.nS, E.singQ ≠ some s →
      T.sp s (E.c - 1) = T.singEdge sq s ∧
      degInto T.toGraph (T.pSet (E.c - 1) ∪ T.singSet sq) (.inr s) =
        3 * (T.sp s (E.c - 1)).toNat) ∧
    (∀ sq : Fin T.nS, E.singQ = some sq →
      T.sp u (E.c - 1) = false ∧ T.singEdge sq u = false ∧
      T.sp v (E.c - 1) = false ∧ T.singEdge sq v = false ∧
      classDeg T.toGraph M (T.pSet (E.c - 1) ∪ T.singSet sq) = some 0) ∧
    (∀ k, 1 ≤ k → k ≤ E.lp → classDeg T.toGraph M (E.chainClass k) = some 0) := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  let D₀ := T.pSet (T.a + 1) ∪ T.singSet s₀
  let M := T.singSet u ∪ T.singSet v
  let D₁ := D₀ ∪ T.singSet c
  let W := D₁ ∪ E.chainClass 0
  have hM1_mod3 : ∀ sq : Fin T.nS, E.singQ = some sq → ∀ s : Fin T.nS, E.singQ ≠ some s →
      T.sp s (E.c - 1) = T.singEdge sq s ∧
      degInto T.toGraph (T.pSet (E.c - 1) ∪ T.singSet sq) (.inr s) =
        3 * (T.sp s (E.c - 1)).toNat := fun sq hsq s hnq ↦ by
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
  have hM_zero_M1 : ∀ sq : Fin T.nS, E.singQ = some sq →
      T.sp u (E.c - 1) = false ∧ T.singEdge sq u = false ∧
      T.sp v (E.c - 1) = false ∧ T.singEdge sq v = false ∧
      classDeg T.toGraph M (T.pSet (E.c - 1) ∪ T.singSet sq) = some 0 := fun sq hsq ↦ by
    have hdisj_W_M1 : Disjoint W (T.pSet (E.c - 1) ∪ T.singSet sq) := by
      have ht1 : E.t = 1 := (E.ht1_spec sq hsq).1
      have hm_eq : E.chainClass (E.lp + 1) = T.pSet (E.c - 1) ∪ T.singSet sq := by
        simp [StandardEndData.chainClass_eq_ite, show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq]
      exact hm_eq ▸ disjoint_of_mem_colorPartition hW_j4 (hch_j4 (E.lp + 1) (by omega) (by omega))
        (fun e ↦ by
          have hm : (.inr c : LRVertex T) ∈ E.chainClass (E.lp + 1) :=
            e.symm ▸ mem_union_left _ (mem_union_right _ (mem_singleton_self _))
          rw [hm_eq] at hm
          rcases mem_union.1 hm with hp | hs
          · exact not_mem_pSet_inr T c _ hp
          · exact hcnq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq))
    have h0 : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∈ M → E.singQ ≠ some s →
        T.sp s (E.c - 1) = false ∧ T.singEdge sq s = false := fun s hsM hnq ↦ by
      obtain ⟨hbe, hd3⟩ := hM1_mod3 sq hsq s hnq
      have hsum := degInto_le_degree (G := T.toGraph)
        (W ∪ (T.pSet (E.c - 1) ∪ T.singSet sq)) (.inr s)
      rw [degInto_union hdisj_W_M1, (classDeg_eq_some_iff.1 gM_W).2 (.inr s) hsM, hd3] at hsum
      have := hmax (.inr s)
      have hf : T.sp s (E.c - 1) = false := by
        cases b : T.sp s (E.c - 1)
        · rfl
        · exfalso; simp only [b, Bool.toNat_true] at hsum; omega
      exact ⟨hf, hbe.symm.trans hf⟩
    obtain ⟨hu1, hu2⟩ := h0 u (mem_union_left _ (mem_singleton_self _)) hunq
    obtain ⟨hv1, hv2⟩ := h0 v (mem_union_right _ (mem_singleton_self _)) hvnq
    refine ⟨hu1, hu2, hv1, hv2, classDeg_union_left ?_ ?_⟩
    · rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left, (hM1_mod3 sq hsq u hunq).2,
      hu1]; rfl
    · rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left, (hM1_mod3 sq hsq v hvnq).2,
      hv1]; rfl
  have hM_zero_c6 : ∀ k, 1 ≤ k → k ≤ E.lp → classDeg T.toGraph M (E.chainClass k) = some 0 :=
    fun k hk1 hkl ↦ by
      have hch_eq : E.chainClass k = T.c6 E.d E.c (E.lp - k) := by
        simp [StandardEndData.chainClass_eq_ite, hkl]
      have hsp_f : ∀ s : Fin T.nS, E.singQ ≠ some s →
          T.sp s (E.d - 1 - (E.lp - k)) = false ∧
          T.sp s (E.c + (E.lp - k)) = false ∧ T.sp s (T.nP - 1 - (E.lp - k)) = false :=
        fun s hnq ↦ E.sp_c6_eq_false hmax (by omega) s hnq
      rw [hch_eq]; simp only [LRTemplate.c6_eq_union]
      have d1 : Disjoint (T.pSet (E.d - 1 - (E.lp - k)))
          (T.pSet (E.c + (E.lp - k)) ∪ T.pSet (T.nP - 1 - (E.lp - k))) :=
        disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
      refine classDeg_union_left ?_ ?_
      · obtain ⟨f1, f2, f3⟩ := hsp_f u hunq
        simpa [f1, f2, f3] using classDeg_union_right d1
          (T.classDeg_pSet_singSet ha2 hab (i := E.d - 1 - (E.lp - k)) (by omega) u).2
          (classDeg_union_right (T.pSet_disjoint (by omega))
            (T.classDeg_pSet_singSet ha2 hab (i := E.c + (E.lp - k)) (by omega) u).2
            (T.classDeg_pSet_singSet ha2 hab (i := T.nP - 1 - (E.lp - k)) (by omega) u).2)
      · obtain ⟨f1, f2, f3⟩ := hsp_f v hvnq
        simpa [f1, f2, f3] using classDeg_union_right d1
          (T.classDeg_pSet_singSet ha2 hab (i := E.d - 1 - (E.lp - k)) (by omega) v).2
          (classDeg_union_right (T.pSet_disjoint (by omega))
            (T.classDeg_pSet_singSet ha2 hab (i := E.c + (E.lp - k)) (by omega) v).2
            (T.classDeg_pSet_singSet ha2 hab (i := T.nP - 1 - (E.lp - k)) (by omega) v).2)
  exact ⟨hM1_mod3, hM_zero_M1, hM_zero_c6⟩


include hmax in
theorem StandardEndData.l12_Pa1_deg4_s3_eq_c_setup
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
    let j₀ := E.q - T.ell - 1
    let D₀ := T.pSet (T.a + 1) ∪ T.singSet s₀
    let M := T.singSet u ∪ T.singSet v
    let D₁ := D₀ ∪ T.singSet c
    let W := D₁ ∪ E.chainClass 0
    E.d = T.ell + 1 ∧ 0 < E.lp + E.t ∧ 6 ≤ j₀ ∧
    E.chainClass 0 = T.pSet 0 ∪ T.c4 0 ∧ E.chainStepDeg 0 = 1 ∧
    T.intr 0 = false ∧ (T.intr T.a = true ∧ T.intr T.b = true ∧ T.k22 T.a T.b = false) ∧
    (T.singPairCount c = 1 ∧ T.singSingCount c = 2 ∧ T.toGraph.degree (.inr c) = 4) ∧
    (∀ i < T.nP, T.sp c i = true → i = T.a + 1) ∧
    (∀ s : Fin T.nS, T.singEdge c s = true → s = s₀ ∨ s = v) ∧
    (∀ s : Fin T.nS, s ≠ s₀ → s ≠ c → s ≠ u → s ≠ v → E.singQ ≠ some s →
      T.singEdge u s = T.singEdge v s) ∧
    (∀ x ∈ D₁, T.toGraph.degree x = 4) ∧ (∀ x ∈ W, T.toGraph.degree x = 4) ∧
    (∀ x ∈ D₁, degInto T.toGraph (W ∪ M) x = 4) ∧
    (∀ x ∈ W, degInto T.toGraph (W ∪ M ∪ E.chainClass 1) x = 4) ∧
    Disjoint D₁ (E.chainClass 0) ∧ Disjoint (T.singSet u) (T.singSet v) ∧
    Disjoint W M ∧ Disjoint M (E.chainClass 1) ∧
    W ∈ colorPartition T.toGraph (j₀ - 4) ∧ M ∈ colorPartition T.toGraph (j₀ - 4) ∧
    (∀ k, 1 ≤ k → k ≤ E.lp + E.t → E.chainClass k ∈ colorPartition T.toGraph (j₀ - 4)) ∧
    E.chainClass 1 ≠ W ∧ E.chainClass 1 ≠ M ∧
    IsSplitPair T.toGraph (j₀ - 4) M (E.chainClass 1) ∧
    classDeg T.toGraph D₁ M = some 1 ∧ classDeg T.toGraph D₁ (E.chainClass 1) = some 0 ∧
    classDeg T.toGraph M W = some 2 ∧
    classDeg T.toGraph M M = some (T.singEdge u v).toNat ∧
    (∀ sq : Fin T.nS, E.singQ = some sq → ∀ s : Fin T.nS, E.singQ ≠ some s →
      T.sp s (E.c - 1) = T.singEdge sq s ∧
      degInto T.toGraph (T.pSet (E.c - 1) ∪ T.singSet sq) (.inr s) =
        3 * (T.sp s (E.c - 1)).toNat) ∧
    (∀ sq : Fin T.nS, E.singQ = some sq →
      T.sp u (E.c - 1) = false ∧ T.singEdge sq u = false ∧
      T.sp v (E.c - 1) = false ∧ T.singEdge sq v = false ∧
      classDeg T.toGraph M (T.pSet (E.c - 1) ∪ T.singSet sq) = some 0) ∧
    (∀ k, 1 ≤ k → k ≤ E.lp → classDeg T.toGraph M (E.chainClass k) = some 0) ∧
    M ∪ E.chainClass 1 ≠ univ ∧
    (∀ x ∈ M ∪ E.chainClass 1, ∀ y ∈ M ∪ E.chainClass 1,
      T.toGraph.degree x = T.toGraph.degree y) ∧
    W ∈ colorPartition T.toGraph (j₀ - 5) ∧
    M ∪ E.chainClass 1 ∈ colorPartition T.toGraph (j₀ - 5) ∧
    (∀ s : Fin T.nS, s ≠ s₀ → s ≠ c → s ≠ u → s ≠ v → E.singQ ≠ some s →
      T.singSet s ∈ colorPartition T.toGraph (j₀ - 5)) ∧
    colorPartition T.toGraph (j₀ - 1) =
      insert D₀ ((colorPartition T.toGraph j₀).erase (T.pSet (T.a + 1)) |>.erase (T.singSet s₀)) ∧
    colorPartition T.toGraph (j₀ - 2) =
      insert M ((colorPartition T.toGraph (j₀ - 1)).erase (T.singSet u) |>.erase (T.singSet v)) ∧
    colorPartition T.toGraph (j₀ - 3) =
      insert D₁ ((colorPartition T.toGraph (j₀ - 2)).erase D₀ |>.erase (T.singSet c)) ∧
    colorPartition T.toGraph (j₀ - 4) =
      insert W ((colorPartition T.toGraph (j₀ - 3)).erase D₁ |>.erase (E.chainClass 0)) ∧
    colorPartition T.toGraph (j₀ - 5) =
      insert (M ∪ E.chainClass 1)
        ((colorPartition T.toGraph (j₀ - 4)).erase M |>.erase (E.chainClass 1)) := by
  dsimp only []
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, hj0_ge1, hj0_lt, hchain0, _, _, hπ_j0⟩ :=
    E.d_gt_ell_setup (by omega)
  obtain ⟨hj0_ge2, hs0_nq, hkc_a1, hsp_s0_p, hsp_s0_a, hsp_s0_b, hsp_other_ch0,
      hsp_s0_0, ht1_props, _, _, gD0_ch0, _⟩ :=
    E.l12_Pa1_setup hmax hd12 hb2 hs₀_q hsp_j0
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let j₀ := E.q - T.ell - 1
  let p := E.d - 1 - T.ell
  let D₀ := T.pSet (T.a + 1) ∪ T.singSet s₀
  let M := T.singSet u ∪ T.singSet v
  let D₁ := D₀ ∪ T.singSet c
  let W := D₁ ∪ E.chainClass 0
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
  -- Full neighborhood of `c`: `deg(c) = 4` (`P_{a+1}`, `s₀`, `v` only).
  have hc_counts : T.singPairCount c = 1 ∧ T.singSingCount c = 2 ∧
      T.toGraph.degree (.inr c) = 4 := by
    have hpc : 1 ≤ T.singPairCount c :=
      card_pos.2 ⟨T.a + 1, mem_filter.2 ⟨mem_range.2 (by omega), hsp_c⟩⟩
    have hss : 2 ≤ T.singSingCount c := by
      have hsub : ({s₀, v} : Finset (Fin T.nS)) ⊆ univ.filter (fun s ↦ T.singEdge c s) := by
        intro s hs; simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl <;> exact mem_filter.2 ⟨mem_univ _, by assumption⟩
      have := card_le_card hsub; rw [card_pair hv0.symm] at this; exact this
    have hd := T.degree_sing_eq ha2 hab c
    have hm := hmax (.inr c)
    exact ⟨by omega, by omega, by omega⟩
  have hc_sp_only : ∀ i < T.nP, T.sp c i = true → i = T.a + 1 := fun i hi hs ↦ by
    by_contra hne
    have hsub : ({T.a + 1, i} : Finset ℕ) ⊆ (range T.nP).filter (fun j ↦ T.sp c j) := by
      intro j hj; simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact mem_filter.2 ⟨mem_range.2 (by omega), hsp_c⟩
      · exact mem_filter.2 ⟨mem_range.2 hi, hs⟩
    have := card_le_card hsub; rw [card_pair (Ne.symm hne)] at this
    simp only [LRTemplate.singPairCount_eq_card] at hc_counts; omega
  have hc_se_only : ∀ s : Fin T.nS, T.singEdge c s = true → s = s₀ ∨ s = v := fun s hs ↦ by
    have heq : univ.filter (fun t : Fin T.nS ↦ T.singEdge c t) = {s₀, v} :=
      (eq_of_subset_of_card_le (by
        intro t ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl <;> exact mem_filter.2 ⟨mem_univ _, by assumption⟩)
        (by rw [card_pair hv0.symm]; exact hc_counts.2.1.le)).symm
    have hm : s ∈ ({s₀, v} : Finset _) := heq ▸ mem_filter.2 ⟨mem_univ s, hs⟩
    simpa using hm
  have hdeg_D1_4 : ∀ x ∈ D₁, T.toGraph.degree x = 4 := fun x hx ↦ by
    rcases mem_union.1 hx with h0 | hc'
    · exact hdeg_D0_4 x h0
    · rw [mem_singleton.1 hc']; exact hc_counts.2.2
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
  -- Unroll `j₀ → j₀ - 1 → j₀ - 2 → j₀ - 3`:
  have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, _, hCr_j1, hπ_j1⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj1_lt (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0)
  rw [Nat.add_sub_cancel, show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] at hπ_j1
  have hj2_lt : (j₀ - 2) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, _, hCr_j2, hπ_j2⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj2_lt (by simpa [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] using hsp_j1)
  rw [Nat.add_sub_cancel, show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] at hπ_j2
  have hCr_j2' : splitClass hT.isLR (j₀ - 2) hj2_lt = M := by convert hCr_j2 using 2; omega
  -- Balance of `M` wrt every singleton `s ∉ {s₀, c, u, v}` (with `E.singQ ≠ some s`) at `j₀ - 2`:
  have hM_bal_sing : ∀ s : Fin T.nS, s ≠ s₀ → s ≠ c → s ≠ u → s ≠ v → E.singQ ≠ some s →
      T.singEdge u s = T.singEdge v s := fun s hs0 hsc hsu hsv hnq ↦ by
    have hs_j0 : T.singSet s ∈ colorPartition T.toGraph j₀ := by
      rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
        mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hnq⟩, rfl⟩
    have hs_j1 : T.singSet s ∈ colorPartition T.toGraph (j₀ - 1) := by
      rw [hπ_j1]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hs0 (T.singSet_inj e),
        mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr T s (T.a + 1) (e ▸ mem_singleton_self _), hs_j0⟩⟩)
    have hs_j2 : T.singSet s ∈ colorPartition T.toGraph (j₀ - 2) := by
      rw [hπ_j2]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hsv (T.singSet_inj e),
        mem_erase.2 ⟨fun e ↦ hsu (T.singSet_inj e), hs_j1⟩⟩)
    have hbal : IsBalancedWrt T.toGraph M (T.singSet s) := by
      by_contra hnb
      have hu := (isBalancedWrt_or_isUnbalancedWrt
        ⟨(.inr u : LRVertex T), mem_union_left _ (mem_singleton_self _)⟩ _).resolve_left hnb
      have hiff := ((lem_work_backwards hT.isLR hT.hcard_gt1 hj2_lt).2
        (by dsimp [j₀]; omega) hsp_j2).1 (T.singSet s) hs_j2
      rw [hCr_j2'] at hiff
      rcases hiff.1 hu with e | e
      · have hc := congrArg Finset.card e
        rw [T.card_singSet, card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
          T.card_pSet (by omega), T.card_singSet] at hc; omega
      · exact hsc (T.singSet_inj e)
    have he := eq_of_isBalancedWrt_of_subsets hbal subset_union_left subset_union_right
      (T.classDeg_singSet_singSet ha2 hab u s) (T.classDeg_singSet_singSet ha2 hab v s)
    cases b1 : T.singEdge u s <;> cases b2 : T.singEdge v s <;> simp [b1, b2] at he ⊢
  have hD1_ne_univ : D₁ ≠ univ := fun e ↦ by
    have hm : (.inr u : LRVertex T) ∈ D₁ := e ▸ mem_univ _
    simp only [D₁, D₀, mem_union] at hm
    rcases hm with (hp | hs) | hc'
    · exact not_mem_pSet_inr T u (T.a + 1) hp
    · exact hu0 (Sum.inr.inj (mem_singleton.1 hs))
    · exact hcu (Sum.inr.inj (mem_singleton.1 hc')).symm
  have hj0_ge4 : 4 ≤ j₀ := by
    rcases isSplitPair_dichotomy hT.isLR (by omega) (by omega) hsp_j2 with
      ⟨_, hu, _⟩ | ⟨h2, _, _⟩
    · exact absurd hu hD1_ne_univ
    · omega
  have hj3_lt : (j₀ - 3) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, _, hCr_j3, hπ_j3⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj3_lt (by simpa [show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega] using hsp_j2)
  rw [Nat.add_sub_cancel, show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega] at hπ_j3
  have hCr_j3' : splitClass hT.isLR (j₀ - 3) hj3_lt = D₁ := by convert hCr_j3 using 2; omega
  have hD1_j3 : D₁ ∈ colorPartition T.toGraph (j₀ - 3) := by rw [hπ_j3]; exact mem_insert_self _ _
  have hch_j1 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph (j₀ - 1) :=
    fun k hk ↦ by
    rw [hπ_j1]
    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hch_mem_j0 k hk⟩⟩)
    · have := congrArg Finset.card e; have := E.card_chainClass_ge_three (m := k) hk
      rw [T.card_singSet] at *; omega
    · have := congrArg Finset.card e; have := E.card_chainClass_ge_three (m := k) hk
      rw [T.card_pSet (by omega)] at *; omega
  have hch_j2 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph (j₀ - 2) :=
    fun k hk ↦ by
    rw [hπ_j2]
    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hch_j1 k hk⟩⟩)
    · have := congrArg Finset.card e; have := E.card_chainClass_ge_three (m := k) hk
      rw [T.card_singSet] at *; omega
    · have := congrArg Finset.card e; have := E.card_chainClass_ge_three (m := k) hk
      rw [T.card_singSet] at *; omega
  have hch_j3 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph (j₀ - 3) :=
    fun k hk ↦ by
    rw [hπ_j3]
    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hch_j2 k hk⟩⟩)
    · have := congrArg Finset.card e; have := E.card_chainClass_ge_three (m := k) hk
      rw [T.card_singSet] at *; omega
    · have hm : (.inr s₀ : LRVertex T) ∈ E.chainClass k :=
        e ▸ mem_union_right _ (mem_singleton_self _)
      simp only [StandardEndData.chainClass_eq_ite] at hm; split_ifs at hm with hkl
      · simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr, or_self] at hm
      · cases hsq : E.singQ with
        | none => simp [hsq] at hm
        | some sq =>
          simp only [hsq, mem_union] at hm
          rcases hm with hp | hs
          · exact not_mem_pSet_inr T s₀ _ hp
          · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
  -- At `j₀ - 3`, `D₁` is unbalanced wrt `D₁` (`1` vs `3`) and `E.chainClass 0` (`2` vs `0`):
  have hdisj_D0_c : Disjoint D₀ (T.singSet c) :=
    disjoint_singleton_right.2 fun hm ↦ by
      rcases mem_union.1 hm with hp | hs
      · exact not_mem_pSet_inr T c _ hp
      · exact hc0 (Sum.inr.inj (mem_singleton.1 hs))
  have gD0_D1 : classDeg T.toGraph D₀ D₁ = some 1 := by
    refine classDeg_union_left ?_ ?_
    · simpa [hi_a1, hsp0a1, hsp_c] using classDeg_union_right hdisj_D0_c
        (classDeg_union_right (T.pSet_disjoint_singSet _ _)
          (T.classDeg_pSet_self ha2 hab (i := T.a + 1) (by omega))
          (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s₀).1)
        (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) c).1
    · simpa [hsp0a1, T.singEdge_irrefl, hse_c] using classDeg_union_right hdisj_D0_c
        (classDeg_union_right (T.pSet_disjoint_singSet _ _)
          (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s₀).2
          (T.classDeg_singSet_singSet ha2 hab s₀ s₀))
        (T.classDeg_singSet_singSet ha2 hab s₀ c)
  have gc_D1 : classDeg T.toGraph (T.singSet c) D₁ = some 3 := by
    simpa [hsp_c, hse_cs0, T.singEdge_irrefl] using classDeg_union_right hdisj_D0_c
      (classDeg_union_right (T.pSet_disjoint_singSet _ _)
        (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) c).2
        (T.classDeg_singSet_singSet ha2 hab c s₀))
      (T.classDeg_singSet_singSet ha2 hab c c)
  have gc_ch0 : classDeg T.toGraph (T.singSet c) (E.chainClass 0) = some 0 := by
    rw [hchain0]; simp only [LRTemplate.c4_eq_union]
    obtain ⟨f1, f2, f3⟩ := hsp_other_ch0 c hc0 hcnq
    have d1 : Disjoint (T.pSet (E.d - 1 - T.ell)) (T.pSet T.a ∪ T.pSet T.b) :=
      disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
    simpa [f1, f2, f3] using classDeg_union_right d1
      (T.classDeg_pSet_singSet ha2 hab (i := E.d - 1 - T.ell) (by omega) c).2
      (classDeg_union_right (T.pSet_disjoint (by omega))
        (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) c).2
        (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) c).2)
  have hD1_ne_ch0 : D₁ ≠ E.chainClass 0 := fun e ↦ by
    have hm : (.inr s₀ : LRVertex T) ∈ E.chainClass 0 :=
      e ▸ mem_union_left _ (mem_union_right _ (mem_singleton_self _))
    rw [hchain0] at hm
    simp only [LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr, or_self] at hm
  have hu_D1_D1 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 3) hj3_lt) D₁ := by
    rw [hCr_j3']
    exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gD0_D1 gc_D1 (by decide)
  have hu_D1_ch0 :
      IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 3) hj3_lt) (E.chainClass 0) := by
    rw [hCr_j3']
    exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gD0_ch0 gc_ch0
      (by decide)
  have hsp_j3 : IsSplitPair T.toGraph (j₀ - 3) D₁ (E.chainClass 0) :=
    (isSplitPair_of_two_unbalanced hT.isLR (by dsimp [j₀]; omega) hj3_lt
      hD1_j3 (hch_j3 0 (Nat.zero_le _)) hD1_ne_ch0 hu_D1_D1 hu_D1_ch0).1
  -- Unroll to `j₀ - 4`: `W = D₁ ∪ E.chainClass 0` has uniform degree `4`!
  have hW_ne_univ : W ≠ univ := fun e ↦ by
    have hm : (.inr u : LRVertex T) ∈ W := e ▸ mem_univ _
    simp only [W, D₁, D₀, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr, or_self,
      false_or, or_false] at hm
    rcases hm with (h1 | h2)
    · exact hu0 (Sum.inr.inj (mem_singleton.1 h1))
    · exact hcu (Sum.inr.inj (mem_singleton.1 h2)).symm
  obtain ⟨hj0_ge5, _, hsame_W⟩ : 5 ≤ j₀ ∧ W ≠ univ ∧
      ∀ x ∈ W, ∀ y ∈ W, T.toGraph.degree x = T.toGraph.degree y := by
    rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega) (by dsimp [j₀]; omega) hsp_j3 with
      ⟨_, hu, _⟩ | ⟨h2, hne, hsame⟩
    · exact absurd hu hW_ne_univ
    · exact ⟨by omega, hne, hsame⟩
  have hdeg_W : ∀ x ∈ W, T.toGraph.degree x = 4 := fun x hx ↦
    (hsame_W x hx (.inr c) (mem_union_left _ (mem_union_right _ (mem_singleton_self _)))).trans
      hc_counts.2.2
  have hj4_lt : (j₀ - 4) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, hdisj_D1_ch0, hCr_j4, hπ_j4⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj4_lt (by simpa [show (j₀ - 4) + 1 = j₀ - 3 by dsimp [j₀]; omega] using hsp_j3)
  rw [Nat.add_sub_cancel, show (j₀ - 4) + 1 = j₀ - 3 by dsimp [j₀]; omega] at hπ_j4
  have hCr_j4' : splitClass hT.isLR (j₀ - 4) hj4_lt = W := by convert hCr_j4 using 2; omega
  have hW_j4 : W ∈ colorPartition T.toGraph (j₀ - 4) := by rw [hπ_j4]; exact mem_insert_self _ _
  have hM_j3 : M ∈ colorPartition T.toGraph (j₀ - 3) := by
    rw [hπ_j3]
    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_,
      by rw [hπ_j2]; exact mem_insert_self _ _⟩⟩)
    · have hm : (.inr u : LRVertex T) ∈ T.singSet c := by
        rw [← e]; exact mem_union_left _ (mem_singleton_self _)
      exact hcu (Sum.inr.inj (mem_singleton.1 hm)).symm
    · have hm : (.inr u : LRVertex T) ∈ T.pSet (T.a + 1) ∪ T.singSet s₀ := by
        rw [← e]; exact mem_union_left _ (mem_singleton_self _)
      rcases mem_union.1 hm with hp | hs
      · exact not_mem_pSet_inr T u _ hp
      · exact hu0 (Sum.inr.inj (mem_singleton.1 hs))
  have hM_j4 : M ∈ colorPartition T.toGraph (j₀ - 4) := by
    rw [hπ_j4]
    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hM_j3⟩⟩)
    · have hm : (.inr u : LRVertex T) ∈ E.chainClass 0 :=
        e ▸ mem_union_left _ (mem_singleton_self _)
      rw [hchain0] at hm
      simp only [LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr, or_self] at hm
    · have hm : (.inr u : LRVertex T) ∈ D₁ := e ▸ mem_union_left _ (mem_singleton_self _)
      simp only [D₁, D₀, mem_union, not_mem_pSet_inr, false_or] at hm
      rcases hm with h1 | h2
      · exact hu0 (Sum.inr.inj (mem_singleton.1 h1))
      · exact hcu (Sum.inr.inj (mem_singleton.1 h2)).symm
  have hch_j4 : ∀ k, 1 ≤ k → k ≤ E.lp + E.t → E.chainClass k ∈ colorPartition T.toGraph (j₀ - 4) :=
    fun k hk1 hk ↦ by
      rw [hπ_j4]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hch_j3 k hk⟩⟩)
      · have := E.chainClass_inj hk (Nat.zero_le _) e; omega
      · have hm : (.inr s₀ : LRVertex T) ∈ E.chainClass k :=
          e ▸ mem_union_left _ (mem_union_right _ (mem_singleton_self _))
        simp only [StandardEndData.chainClass_eq_ite] at hm; split_ifs at hm with hkl
        · simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr, or_self] at hm
        · cases hsq : E.singQ with
          | none => simp [hsq] at hm
          | some sq =>
            simp only [hsq, mem_union] at hm
            rcases hm with hp | hs
            · exact not_mem_pSet_inr T s₀ _ hp
            · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
  -- `D₁` has `degInto W = 3` and `degInto M = 1` (hence ALL 4 neighbors lie in `W ∪ M`!):
  have hdisj_uv : Disjoint (T.singSet u) (T.singSet v) :=
    disjoint_singleton.2 (fun e ↦ huv (Sum.inr.inj e))
  have gD1_W : classDeg T.toGraph D₁ W = some 3 := by
    refine classDeg_union_left ?_ ?_
    · exact classDeg_union_right hdisj_D1_ch0 gD0_D1 gD0_ch0
    · exact classDeg_union_right hdisj_D1_ch0 gc_D1 gc_ch0
  have gD1_M : classDeg T.toGraph D₁ M = some 1 := by
    refine classDeg_union_left (classDeg_union_left ?_ ?_) ?_
    · simpa [hsp_u, hsp_v] using classDeg_union_right hdisj_uv
        (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) u).1
        (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) v).1
    · simpa [hse_u, hse_v] using classDeg_union_right hdisj_uv
        (T.classDeg_singSet_singSet ha2 hab s₀ u)
        (T.classDeg_singSet_singSet ha2 hab s₀ v)
    · simpa [hse_cu, hse_cv] using classDeg_union_right hdisj_uv
        (T.classDeg_singSet_singSet ha2 hab c u)
        (T.classDeg_singSet_singSet ha2 hab c v)
  have hdisj_WM : Disjoint W M :=
    disjoint_of_mem_colorPartition hW_j4 hM_j4 (fun e ↦ by
      have hm : (.inr s₀ : LRVertex T) ∈ M :=
        e ▸ mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_singleton_self _)))
      rcases mem_union.1 hm with h1 | h2
      · exact hu0 (Sum.inr.inj (mem_singleton.1 h1)).symm
      · exact hv0 (Sum.inr.inj (mem_singleton.1 h2)).symm)
  have hD1_cl_WM : ∀ x ∈ D₁, degInto T.toGraph (W ∪ M) x = 4 := fun x hx ↦ by
    rw [degInto_union hdisj_WM, (classDeg_eq_some_iff.1 gD1_W).2 x hx,
      (classDeg_eq_some_iff.1 gD1_M).2 x hx]
  have gD1_zero_outside : ∀ C : Finset (LRVertex T), Disjoint (W ∪ M) C →
      classDeg T.toGraph D₁ C = some 0 := fun C hdisj ↦
    classDeg_eq_some_iff.2 ⟨⟨.inr c, mem_union_right _ (mem_singleton_self _)⟩, fun x hx ↦
      (adj_mem_and_degInto_zero_of_degInto_eq_degree
        ((hD1_cl_WM x hx).trans (hdeg_D1_4 x hx).symm)).2 C hdisj⟩
  have gch0_M : classDeg T.toGraph (E.chainClass 0) M = some 0 := by
    rw [hchain0]; simp only [LRTemplate.c4_eq_union]
    obtain ⟨u1, u2, u3⟩ := hsp_other_ch0 u hu0 hunq
    obtain ⟨v1, v2, v3⟩ := hsp_other_ch0 v hv0 hvnq
    refine classDeg_union_left ?_ (classDeg_union_left ?_ ?_)
    · simpa [p, u1, v1] using classDeg_union_right hdisj_uv
        (T.classDeg_pSet_singSet ha2 hab (i := p) (by omega) u).1
        (T.classDeg_pSet_singSet ha2 hab (i := p) (by omega) v).1
    · simpa [u2, v2] using classDeg_union_right hdisj_uv
        (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) u).1
        (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) v).1
    · simpa [u3, v3] using classDeg_union_right hdisj_uv
        (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) u).1
        (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) v).1
  have hu_W_M : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 4) hj4_lt) M := by
    rw [hCr_j4']; exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
      gD1_M gch0_M (by decide)
  -- Rule out `E.d = T.ell + 2`!
  have hd1 : E.d = T.ell + 1 := by
    rcases hd12 with h1 | hd2
    · exact h1
    · exact False.elim (l12_Pa1_deg4_s3_eq_c_not_d2 E hmax hd2 hb2 hlp_eq hc_eq ha_eq hbl hcnq
        hdisj_uv hchain0 hsp_s0_p hsp_s0_b hsp_other_ch0 hj0_ge5 hj4_lt
        hπ_j0 hπ_j1 hπ_j2 hπ_j3 hπ_j4 hCr_j4' hW_j4 hM_j4 hch_j4 hdeg_W gD1_zero_outside hu_W_M)
  -- Now `E.d = T.ell + 1`, `p = 0`, `0 < E.lp + E.t`!
  have hp0 : p = 0 := by dsimp [p]; omega
  have hK_pos : 0 < E.lp + E.t := by omega
  have hch0_eq : E.chainClass 0 = T.pSet 0 ∪ T.c4 0 := by
    simpa [show E.d - 1 - T.ell = 0 by omega] using hchain0
  have hch1_ne_W : E.chainClass 1 ≠ W := fun e ↦ by
    have hm : (.inr c : LRVertex T) ∈ E.chainClass 1 :=
      e ▸ mem_union_left _ (mem_union_right _ (mem_singleton_self _))
    simp only [StandardEndData.chainClass_eq_ite] at hm; split_ifs at hm with h1l
    · simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr, or_self] at hm
    · cases hsq : E.singQ with
      | none => simp [hsq] at hm
      | some sq =>
        simp only [hsq, mem_union] at hm
        rcases hm with hp | hs
        · exact not_mem_pSet_inr T c _ hp
        · exact hcnq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
  have hch1_ne_M : E.chainClass 1 ≠ M := fun e ↦ by
    have hc := congrArg Finset.card e; have := E.card_chainClass_ge_three (m := 1) hK_pos
    rw [card_union_of_disjoint hdisj_uv, T.card_singSet, T.card_singSet] at hc; omega
  have gD1_ch1 : classDeg T.toGraph D₁ (E.chainClass 1) = some 0 :=
    gD1_zero_outside (E.chainClass 1) (disjoint_union_left.2
      ⟨disjoint_of_mem_colorPartition hW_j4 (hch_j4 1 le_rfl hK_pos) hch1_ne_W.symm,
       disjoint_of_mem_colorPartition hM_j4 (hch_j4 1 le_rfl hK_pos) hch1_ne_M.symm⟩)
  have hstep_pos : 1 ≤ E.chainStepDeg 0 := E.chainStepDeg_pos 0
  have hu_W_ch1 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 4) hj4_lt)
      (E.chainClass 1) := by
    rw [hCr_j4']; exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
      gD1_ch1 (E.chainClass_consec hmax (m := 0) hK_pos).1 (by omega)
  obtain ⟨hsp_j4, _, _⟩ := isSplitPair_of_two_unbalanced hT.isLR (by dsimp [j₀]; omega) hj4_lt
    hM_j4 (hch_j4 1 le_rfl hK_pos) hch1_ne_M.symm hu_W_M hu_W_ch1
  have hstep0 : E.chainStepDeg 0 = 1 := by
    have heq := (equal_opposite_deg_diff hT.isLR (by dsimp [j₀]; omega) hj4_lt hsp_j4
      (by simpa [show (j₀ - 4) + 1 = j₀ - 3 by dsimp [j₀]; omega] using hsp_j3)
      gD1_M gD1_ch1 gch0_M (E.chainClass_consec hmax (m := 0) hK_pos).1).1
    omega
  -- Exact internal/k22/sp flags on `E.chainClass 0 = P_0 ∪ P_a ∪ P_b` and closure of `W`:
  have hch0_W : classDeg T.toGraph (E.chainClass 0) W = some 3 := by
    have hbal : IsBalancedWrt T.toGraph W W := by
      by_contra hnb
      have hu := (isBalancedWrt_or_isUnbalancedWrt
        ⟨.inr c, mem_union_left _ (mem_union_right _ (mem_singleton_self _))⟩ W).resolve_left hnb
      have hiff := ((lem_work_backwards hT.isLR hT.hcard_gt1 hj4_lt).2
        (by dsimp [j₀]; omega) hsp_j4).1 W hW_j4
      rw [hCr_j4'] at hiff
      rcases hiff.1 hu with e | e
      · exact hW_ne_univ (by
          exfalso; exact Finset.disjoint_left.1 hdisj_WM
            (mem_union_left _ (mem_union_right _ (mem_singleton_self _)))
            (e ▸ mem_union_left _ (mem_union_right _ (mem_singleton_self _))))
      · exact hch1_ne_W e.symm
    obtain ⟨_, d, fd⟩ := isBalancedWrt_iff.1 hbal
    have hd3 : d = 3 :=
      (fd (.inr c) (mem_union_left _ (mem_union_right _ (mem_singleton_self _)))).symm.trans
        ((classDeg_eq_some_iff.1 gD1_W).2 (.inr c) (mem_union_right _ (mem_singleton_self _)))
    exact classDeg_eq_some_iff.2 ⟨E.chainClass_nonempty (Nat.zero_le _), fun x hx ↦
      (fd x (mem_union_right _ hx)).trans hd3⟩
  have hW_cl : ∀ x ∈ W, degInto T.toGraph (W ∪ M ∪ E.chainClass 1) x = 4 := fun x hx ↦ by
    have hdisj_WM_ch1 : Disjoint (W ∪ M) (E.chainClass 1) :=
      disjoint_union_left.2
        ⟨disjoint_of_mem_colorPartition hW_j4 (hch_j4 1 le_rfl hK_pos) hch1_ne_W.symm,
         disjoint_of_mem_colorPartition hM_j4 (hch_j4 1 le_rfl hK_pos) hch1_ne_M.symm⟩
    rw [degInto_union hdisj_WM_ch1, degInto_union hdisj_WM]
    rcases mem_union.1 hx with hD | h0
    · rw [(classDeg_eq_some_iff.1 gD1_W).2 x hD, (classDeg_eq_some_iff.1 gD1_M).2 x hD,
        (classDeg_eq_some_iff.1 gD1_ch1).2 x hD]
    · rw [(classDeg_eq_some_iff.1 hch0_W).2 x h0, (classDeg_eq_some_iff.1 gch0_M).2 x h0,
        (classDeg_eq_some_iff.1 (E.chainClass_consec hmax (m := 0) hK_pos).1).2 x h0, hstep0]
  have hi0 : T.intr 0 = false := by
    obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
    have h3 := (classDeg_eq_some_iff.1 hch0_W).2 x0 (hch0_eq ▸ mem_union_left _ hx0)
    have hdisj_D1_0 : Disjoint D₁ (T.pSet 0) :=
      Finset.disjoint_of_subset_right (hch0_eq ▸ subset_union_left) hdisj_D1_ch0
    have hdisj_D1_c4 : Disjoint D₁ (T.c4 0) :=
      Finset.disjoint_of_subset_right (hch0_eq ▸ subset_union_right) hdisj_D1_ch0
    have hdisj_0_c4 : Disjoint (T.pSet 0) (T.c4 0) :=
      disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
    rw [degInto_union hdisj_D1_ch0, hch0_eq, degInto_union hdisj_0_c4,
      (classDeg_eq_some_iff.1 (T.classDeg_pSet_self ha2 hab (i := 0) (by omega))).2 x0 hx0,
      (classDeg_eq_some_iff.1 (T.classDeg_P0_c4_zero ha2 hab hb).1).2 x0 hx0] at h3
    have hge1 : 1 ≤ degInto T.toGraph D₁ x0 := by
      have h1 := (classDeg_eq_some_iff.1
        (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s₀).1).2 x0 hx0
      have hs0_0 : T.sp s₀ 0 = true := by
        simpa [show E.d - 1 - T.ell = 0 by omega] using hsp_s0_p
      rw [hs0_0] at h1
      have h1' : degInto T.toGraph (T.singSet s₀) x0 = 1 := by simpa using h1
      exact h1'.ge.trans
        (degInto_mono (G := T.toGraph) (subset_union_right.trans subset_union_left) x0)
    cases b : T.intr 0
    · rfl
    · exfalso; simp only [b, Bool.toNat_true] at h3; omega
  have hi_ab_k : T.intr T.a = true ∧ T.intr T.b = true ∧ T.k22 T.a T.b = false := by
    have hdisj_0_c4 : Disjoint (T.pSet 0) (T.c4 0) :=
      disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
    have hsub_a : ∀ i ∈ ({T.a, T.b} : Finset ℕ),
        (T.intr i).toNat + 2 * (T.k22 T.a T.b).toNat = 1 := fun i hi ↦ by
      simp only [mem_insert, mem_singleton] at hi
      have hi_lt : i < T.nP := by rcases hi with rfl | rfl <;> omega
      obtain ⟨xi, hxi⟩ := T.pSet_nonempty hi_lt
      have hxi_c4 : xi ∈ T.c4 0 := by
        rcases hi with rfl | rfl
        · exact mem_union_left _ hxi
        · exact mem_union_right _ hxi
      have h3 := (classDeg_eq_some_iff.1 hch0_W).2 xi (hch0_eq ▸ mem_union_right _ hxi_c4)
      rw [degInto_union hdisj_D1_ch0, hch0_eq, degInto_union hdisj_0_c4,
        (classDeg_eq_some_iff.1 (T.classDeg_P0_c4_zero ha2 hab hb).2).2 xi hxi_c4] at h3
      have hD1_1 : degInto T.toGraph D₁ xi = 1 := by
        rw [degInto_union hdisj_D0_c, degInto_union (T.pSet_disjoint_singSet _ _)]
        have g1 : degInto T.toGraph (T.pSet (T.a + 1)) xi = 1 := by
          rcases hi with rfl | rfl
          · exact (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (i := T.a) (j := T.a + 1)
              (by omega) (by omega) (Or.inl rfl))).2 xi hxi
          · exact (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (i := T.b) (j := T.a + 1)
              (by omega) (by omega) (Or.inr (by omega)))).2 xi hxi
        have g2 : degInto T.toGraph (T.singSet s₀) xi = 0 := by
          rcases hi with rfl | rfl
          · simpa [hsp_s0_a] using (classDeg_eq_some_iff.1
              (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s₀).1).2 xi hxi
          · simpa [hsp_s0_b] using (classDeg_eq_some_iff.1
              (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s₀).1).2 xi hxi
        have g3 : degInto T.toGraph (T.singSet c) xi = 0 := by
          obtain ⟨_, fa, fb⟩ := hsp_other_ch0 c hc0 hcnq
          rcases hi with rfl | rfl
          · simpa [fa] using (classDeg_eq_some_iff.1
              (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) c).1).2 xi hxi
          · simpa [fb] using (classDeg_eq_some_iff.1
              (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) c).1).2 xi hxi
        omega
      have hc4_val : degInto T.toGraph (T.c4 0) xi =
          (T.intr i).toNat + 2 * (T.k22 T.a T.b).toNat := by
        simp only [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
        rw [degInto_union (T.pSet_disjoint (by omega))]
        rcases hi with rfl | rfl
        · rw [(classDeg_eq_some_iff.1 (T.classDeg_pSet_self ha2 hab (i :=
          T.a) (by omega))).2 xi hxi,
            (classDeg_eq_some_iff.1 (T.classDeg_pSet_k22 ha2 hab (i := T.a) (j := T.b)
              (by omega) (by omega) (by omega) (by omega) (by omega))).2 xi hxi]
        · rw [(classDeg_eq_some_iff.1 (T.classDeg_pSet_k22 ha2 hab (i := T.b) (j := T.a)
              (by omega) (by omega) (by omega) (by omega) (by omega))).2 xi hxi,
            T.k22_symm T.b T.a,
            (classDeg_eq_some_iff.1 (T.classDeg_pSet_self ha2 hab (i := T.b) (by omega))).2 xi hxi]
          omega
      omega
    have ha1 := hsub_a T.a (mem_insert_self _ _)
    have hb1 := hsub_a T.b (mem_insert_of_mem (mem_singleton_self _))
    exact ⟨by cases b1 : T.intr T.a <;> cases bk : T.k22 T.a T.b <;> simp [b1, bk] at ha1 ⊢,
      by cases b2 : T.intr T.b <;> cases bk : T.k22 T.a T.b <;> simp [b2, bk] at hb1 ⊢,
      by cases b1 : T.intr T.a <;> cases bk : T.k22 T.a T.b <;> simp [b1, bk] at ha1 ⊢⟩
  -- `classDeg M W = some 2`:
  have gM_W : classDeg T.toGraph M W = some 2 := by
    refine classDeg_union_left ?_ ?_
    · rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left]; congr 1
      rw [degInto_union hdisj_D1_ch0, degInto_union hdisj_D0_c,
        degInto_union (T.pSet_disjoint_singSet _ _)]
      have g1 := (classDeg_eq_some_iff.1
        (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) u).2).2
        (.inr u) (mem_singleton_self _)
      have g2 := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab u s₀)).2
        (.inr u) (mem_singleton_self _)
      have g3 := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab u c)).2
        (.inr u) (mem_singleton_self _)
      have g4 : degInto T.toGraph (E.chainClass 0) (.inr u) = 0 := by
        rw [hch0_eq]; simp only [LRTemplate.c4_eq_union]
        obtain ⟨f0, fa, fb⟩ := hsp_other_ch0 u hu0 hunq
        have f0' : T.sp u 0 = false := by
          simpa [show E.d - 1 - T.ell = 0 by omega] using f0
        have d1 : Disjoint (T.pSet 0) (T.pSet T.a ∪ T.pSet T.b) :=
          disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
        simpa [f0', fa, fb] using (classDeg_eq_some_iff.1 (classDeg_union_right d1
          (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) u).2
          (classDeg_union_right (T.pSet_disjoint (by omega))
            (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) u).2
            (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) u).2))).2
          (.inr u) (mem_singleton_self _)
      rw [g1, g2, g3, g4, hsp_u, (T.singEdge_symm u s₀).trans hse_u, hse_uc]; rfl
    · rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left]; congr 1
      rw [degInto_union hdisj_D1_ch0, degInto_union hdisj_D0_c,
        degInto_union (T.pSet_disjoint_singSet _ _)]
      have g1 := (classDeg_eq_some_iff.1
        (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) v).2).2
        (.inr v) (mem_singleton_self _)
      have g2 := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab v s₀)).2
        (.inr v) (mem_singleton_self _)
      have g3 := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab v c)).2
        (.inr v) (mem_singleton_self _)
      have g4 : degInto T.toGraph (E.chainClass 0) (.inr v) = 0 := by
        rw [hch0_eq]; simp only [LRTemplate.c4_eq_union]
        obtain ⟨f0, fa, fb⟩ := hsp_other_ch0 v hv0 hvnq
        have f0' : T.sp v 0 = false := by
          simpa [show E.d - 1 - T.ell = 0 by omega] using f0
        have d1 : Disjoint (T.pSet 0) (T.pSet T.a ∪ T.pSet T.b) :=
          disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
        simpa [f0', fa, fb] using (classDeg_eq_some_iff.1 (classDeg_union_right d1
          (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) v).2
          (classDeg_union_right (T.pSet_disjoint (by omega))
            (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) v).2
            (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) v).2))).2
          (.inr v) (mem_singleton_self _)
      rw [g1, g2, g3, g4, hsp_v, (T.singEdge_symm v s₀).trans hse_v, hse_vc]; rfl
  -- `M` has `0` edges into `M_1` (when `E.t = 1`) and into every `c6 h` (`0 ≤ h < E.lp`):
  obtain ⟨hM1_mod3, hM_zero_M1, hM_zero_c6⟩ :=
    l12_Pa1_deg4_s3_eq_c_M_zero E hmax hd1 hlp_eq hc_eq ha_eq hbl hcnq hunq hvnq hW_j4 hch_j4 gM_W
  -- Unroll to `j₀ - 5`: `M ∪ E.chainClass 1` is `splitClass (j₀ - 5)`!
  have hM1_ne_univ : M ∪ E.chainClass 1 ≠ univ := fun e ↦ by
    have hm : (.inr s₀ : LRVertex T) ∈ M ∪ E.chainClass 1 := e ▸ mem_univ _
    rcases mem_union.1 hm with hM | h1
    · rcases mem_union.1 hM with h1 | h2
      · exact hu0 (Sum.inr.inj (mem_singleton.1 h1)).symm
      · exact hv0 (Sum.inr.inj (mem_singleton.1 h2)).symm
    · simp only [StandardEndData.chainClass_eq_ite] at h1; split_ifs at h1 with h1l
      · simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr, or_self] at h1
      · cases hsq : E.singQ with
        | none => simp [hsq] at h1
        | some sq =>
          simp only [hsq, mem_union] at h1
          rcases h1 with hp | hs
          · exact not_mem_pSet_inr T s₀ _ hp
          · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
  obtain ⟨hj0_ge6, _, hsame_Mch1⟩ : 6 ≤ j₀ ∧ M ∪ E.chainClass 1 ≠ univ ∧
      ∀ x ∈ M ∪ E.chainClass 1, ∀ y ∈ M ∪ E.chainClass 1,
        T.toGraph.degree x = T.toGraph.degree y := by
    rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega) (by dsimp [j₀]; omega) hsp_j4 with
      ⟨_, hu, _⟩ | ⟨h2, hne, hsame⟩
    · exact absurd hu hM1_ne_univ
    · exact ⟨by omega, hne, hsame⟩
  have hj5_lt : (j₀ - 5) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, hdisj_M_ch1, hCr_j5, hπ_j5⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj5_lt (by simpa [show (j₀ - 5) + 1 = j₀ - 4 by dsimp [j₀]; omega] using hsp_j4)
  rw [Nat.add_sub_cancel, show (j₀ - 5) + 1 = j₀ - 4 by dsimp [j₀]; omega] at hπ_j5
  have hCr_j5' : splitClass hT.isLR (j₀ - 5) hj5_lt = M ∪ E.chainClass 1 := by
    convert hCr_j5 using 2; omega
  have hW_j5 : W ∈ colorPartition T.toGraph (j₀ - 5) := by
    rw [hπ_j5]
    exact mem_insert_of_mem (mem_erase.2 ⟨hch1_ne_W.symm, mem_erase.2 ⟨fun e ↦
      Finset.disjoint_left.1 hdisj_WM (mem_union_left _ (mem_union_right _ (mem_singleton_self _)))
        (e ▸ mem_union_left _ (mem_union_right _ (mem_singleton_self _))), hW_j4⟩⟩)
  have hMch1_j5 : M ∪ E.chainClass 1 ∈ colorPartition T.toGraph (j₀ - 5) := by
    rw [hπ_j5]; exact mem_insert_self _ _
  have hsing_j5 : ∀ s : Fin T.nS, s ≠ s₀ → s ≠ c → s ≠ u → s ≠ v → E.singQ ≠ some s →
      T.singSet s ∈ colorPartition T.toGraph (j₀ - 5) := fun s h1 h2 h3 h4 hnq ↦ by
    have hs0 : T.singSet s ∈ colorPartition T.toGraph j₀ := by
      rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
        mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hnq⟩, rfl⟩
    have hs1 : T.singSet s ∈ colorPartition T.toGraph (j₀ - 1) := by
      rw [hπ_j1]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ h1 (T.singSet_inj e),
        mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr T s _ (by rw [← e]; exact mem_singleton_self _),
          hs0⟩⟩)
    have hs2 : T.singSet s ∈ colorPartition T.toGraph (j₀ - 2) := by
      rw [hπ_j2]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ h4 (T.singSet_inj e),
        mem_erase.2 ⟨fun e ↦ h3 (T.singSet_inj e), hs1⟩⟩)
    have hs3 : T.singSet s ∈ colorPartition T.toGraph (j₀ - 3) := by
      rw [hπ_j3]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ h2 (T.singSet_inj e),
        mem_erase.2 ⟨fun e ↦ h1 (Sum.inr.inj (mem_singleton.1 (show (.inr s₀ : LRVertex T) ∈
          T.singSet s by rw [e]; exact mem_union_right _ (mem_singleton_self _)))).symm, hs2⟩⟩)
    have hs4 : T.singSet s ∈ colorPartition T.toGraph (j₀ - 4) := by
      rw [hπ_j4]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
        have hc := congrArg Finset.card e
        have := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
        rw [T.card_singSet] at hc; omega,
        mem_erase.2 ⟨fun e ↦ h2 (Sum.inr.inj (mem_singleton.1 (show (.inr c : LRVertex T) ∈
          T.singSet s by rw [e]; exact mem_union_right _ (mem_singleton_self _)))).symm, hs3⟩⟩)
    rw [hπ_j5]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
      have hc := congrArg Finset.card e; have := E.card_chainClass_ge_three (m := 1) hK_pos
      rw [T.card_singSet] at hc; omega,
      mem_erase.2 ⟨fun e ↦ h3 (Sum.inr.inj (mem_singleton.1 (show (.inr u : LRVertex T) ∈
        T.singSet s by rw [e]; exact mem_union_left _ (mem_singleton_self _)))).symm, hs4⟩⟩)
  -- Helper: `classDeg M M = some (singEdge u v).toNat`:
  have gM_M : classDeg T.toGraph M M = some (T.singEdge u v).toNat := by
    refine classDeg_union_left ?_ ?_
    · simpa [T.singEdge_irrefl] using classDeg_union_right hdisj_uv
        (T.classDeg_singSet_singSet ha2 hab u u) (T.classDeg_singSet_singSet ha2 hab u v)
    · simpa [T.singEdge_irrefl, T.singEdge_symm v u] using classDeg_union_right hdisj_uv
        (T.classDeg_singSet_singSet ha2 hab v u) (T.classDeg_singSet_singSet ha2 hab v v)
  -- =========================================================================
  exact ⟨by dsimp [p] at hp0; omega, hK_pos, hj0_ge6, hch0_eq, hstep0, hi0, hi_ab_k,
    hc_counts, hc_sp_only, hc_se_only, hM_bal_sing, hdeg_D1_4, hdeg_W, hD1_cl_WM, hW_cl,
    hdisj_D1_ch0, hdisj_uv, hdisj_WM, hdisj_M_ch1, hW_j4, hM_j4, hch_j4, hch1_ne_W, hch1_ne_M,
    hsp_j4, gD1_M, gD1_ch1, gM_W, gM_M, hM1_mod3, hM_zero_M1, hM_zero_c6, hM1_ne_univ,
    hsame_Mch1, hW_j5, hMch1_j5, hsing_j5, hπ_j1, hπ_j2, hπ_j3, hπ_j4, hπ_j5⟩

end DGT11S3CBase

end Papers.arxiv_2510_20802
