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


public import Papers.arxiv_2510_20802.MaxDegreeFourDGT11Deg3A
import Papers.arxiv_2510_20802.FamiliesSporadic
import Papers.arxiv_2510_20802.FamiliesForwardTables

/-!
# Section 5 Case `d ∈ {ℓ + 1, ℓ + 2}`, Lemma 5.11 (`deg = 3` Branch & Full Lemma)

This module completes **Lemma 5.11** (`lem:Pa+1sing`, `main.tex:1314-1345`) under standard Lean
axioms:
* `StandardEndData.lem_l12_Pa1_deg3`: classifies the `deg(D₀) = 3` branch into `sporadicDeg34 6`
  (`fig:d=l+2-deg34-15`) and its Layout-1B twin `sporadicDeg34 7`, refuting `intr (a + 1) = false`.
* `StandardEndData.lem_l12_Pa1_singleton`: combines `lem_l12_Pa1_deg3` and `lem_l12_Pa1_deg4` to
  classify every configuration of Lemma 5.11.
* `counterexample_lem_Pa1_sing_s3_eq_c`: verifies that the `s₃ = c` sporadic graphs
  `sporadicDeg24 16` (`{2, 4}`, order `18`) and `sporadicDeg34 15` (`{3, 4}`, order `16`) are
  long-refinement graphs not isomorphic to any originally printed `{2, 4}` or `{3, 4}` graph in
  `arXiv:2510.20802`.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DGT11

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)


/-- Private isomorphism invariant: existence of a triangle `{x, y, z}` with `deg(x) = d` and
`deg(y) = deg(z) = 4`. -/
private abbrev HasLowDegTri44 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  ∃ x y z : V, G.degree x = d ∧ G.degree y = 4 ∧ G.degree z = 4 ∧
    G.Adj x y ∧ G.Adj x z ∧ G.Adj y z

private lemma HasLowDegTri44.of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {d : ℕ} (e : G ≃g H)
    (h : HasLowDegTri44 G d) : HasLowDegTri44 H d := by
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := h
  exact ⟨e x, e y, e z, by rwa [e.degree_eq], by rwa [e.degree_eq], by rwa [e.degree_eq],
    e.map_adj_iff.2 hxy, e.map_adj_iff.2 hxz, e.map_adj_iff.2 hyz⟩

private lemma card_deg_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (d : ℕ) :
    (univ.filter (fun v : V ↦ G.degree v = d)).card =
    (univ.filter (fun w : W ↦ H.degree w = d)).card := by
  refine Finset.card_bij (fun v _ ↦ e v) (fun v hv ↦ ?_)
    (fun v₁ _ v₂ _ h ↦ e.injective h) (fun w hw ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and] at hv ⊢
    rwa [e.degree_eq]
  · refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    rwa [← e.degree_eq, e.apply_symm_apply]


include hT hmax in
private theorem l12_Pa1_deg3_sp6 (hnP6 : T.nP = 6) (ha3 : T.a = 3) (hb5 : T.b = 5)
    {s₀ s₁ sq : Fin T.nS} (hsq_ne_s0 : sq ≠ s₀) (hsq_ne_s1 : sq ≠ s₁) (hs1_ne_s0 : s₁ ≠ s₀)
    (hs_in_3 : ∀ s : Fin T.nS, s = sq ∨ s = s₁ ∨ s = s₀)
    (hsp_s0_1 : T.sp s₀ 1 = true) (hsp_s0_other : ∀ i < T.nP, i ≠ 1 → T.sp s₀ i = false)
    (hsp_s1_0 : T.sp s₁ 0 = true) (hsp_s1_other : ∀ i < T.nP, i ≠ 0 → T.sp s₁ i = false)
    (hse_s0_s1 : T.singEdge s₀ s₁ = true) (hi_a1 : T.intr (T.a + 1) = true)
    (hkc_0 : T.k22Count 0 = 0) (hkc_3 : T.k22Count 3 = 0) (hkc_4 : T.k22Count 4 = 0)
    (hdeg0 : 4 = T.pairDegVal 0) (hdeg1 : 4 = T.pairDegVal 1) (hdeg2 : 4 = T.pairDegVal 2)
    (hdeg3 : 4 = T.pairDegVal 3) (hdeg5 : 4 = T.pairDegVal 5)
    (hsp_sq3 : T.sp sq 3 = false) (hsp_sq2 : T.sp sq 2 = true) (hsp_sq5 : T.sp sq 5 = true)
    (hse_sq0 : ∀ s : Fin T.nS, T.singEdge sq s = false) : IsClassifiedMax4 T.toGraph := by
  let σ : Fin T.nS ≃ Fin 3 :=
    { toFun := fun s ↦ if s = sq then ⟨0, by decide⟩
        else if s = s₁ then ⟨1, by decide⟩ else ⟨2, by decide⟩
      invFun := fun i ↦ if i.1 = 0 then sq else if i.1 = 1 then s₁ else s₀
      left_inv := fun s ↦ by
        rcases hs_in_3 s with h | h | h <;>
          simp [h, hsq_ne_s1.symm, hsq_ne_s0.symm, hs1_ne_s0.symm]
      right_inv := fun i ↦ by
        fin_cases i <;> simp [hsq_ne_s1.symm, hsq_ne_s0.symm, hs1_ne_s0.symm] }
  obtain ⟨_, hsp_sq_o, _⟩ :=
    hT.sing_full_of_two_pairs hmax (by decide : (2 : ℕ) ≠ 5) hsp_sq2 hsp_sq5
  have hspc_0 : T.spCount 0 = 1 := by
    have f : univ.filter (fun s : Fin T.nS ↦ T.sp s 0) = {s₁} :=
      eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp_s1_0⟩, fun s hs ↦ by
        simp only [mem_filter, mem_univ, true_and] at hs
        rcases hs_in_3 s with h | h | h
        · rw [h, hsp_sq_o 0 (by decide) (by decide)] at hs; cases hs
        · exact h
        · rw [h, hsp_s0_other 0 (by omega) (by omega)] at hs; cases hs⟩
    simp only [LRTemplate.spCount_eq_card]; rw [f, card_singleton]
  have hspc_1 : T.spCount 1 = 1 := by
    have f : univ.filter (fun s : Fin T.nS ↦ T.sp s 1) = {s₀} :=
      eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp_s0_1⟩, fun s hs ↦ by
        simp only [mem_filter, mem_univ, true_and] at hs
        rcases hs_in_3 s with h | h | h
        · rw [h, hsp_sq_o 1 (by decide) (by decide)] at hs; cases hs
        · rw [h, hsp_s1_other 1 (by omega) (by omega)] at hs; cases hs
        · exact h⟩
    simp only [LRTemplate.spCount_eq_card]; rw [f, card_singleton]
  have hspc_2 : T.spCount 2 = 1 := by
    have f : univ.filter (fun s : Fin T.nS ↦ T.sp s 2) = {sq} :=
      eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp_sq2⟩, fun s hs ↦ by
        simp only [mem_filter, mem_univ, true_and] at hs
        rcases hs_in_3 s with h | h | h
        · exact h
        · rw [h, hsp_s1_other 2 (by omega) (by omega)] at hs; cases hs
        · rw [h, hsp_s0_other 2 (by omega) (by omega)] at hs; cases hs⟩
    simp only [LRTemplate.spCount_eq_card]; rw [f, card_singleton]
  have hspc_3 : T.spCount 3 = 0 := (T.spCount_eq_zero_iff 3).2 fun s ↦ by
    rcases hs_in_3 s with h | h | h <;> rw [h]
    · exact hsp_sq3
    · exact hsp_s1_other 3 (by omega) (by omega)
    · exact hsp_s0_other 3 (by omega) (by omega)
  have hspc_5 : T.spCount 5 = 1 := by
    have f : univ.filter (fun s : Fin T.nS ↦ T.sp s 5) = {sq} :=
      eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp_sq5⟩, fun s hs ↦ by
        simp only [mem_filter, mem_univ, true_and] at hs
        rcases hs_in_3 s with h | h | h
        · exact h
        · rw [h, hsp_s1_other 5 (by omega) (by omega)] at hs; cases hs
        · rw [h, hsp_s0_other 5 (by omega) (by omega)] at hs; cases hs⟩
    simp only [LRTemplate.spCount_eq_card]; rw [f, card_singleton]
  simp only [LRTemplate.pairDegVal_eq_sum] at hdeg0 hdeg1 hdeg2 hdeg3 hdeg5
  simp only [Nat.lt_irrefl, Nat.zero_lt_succ, Nat.succ_ne_zero, show 0 + 1 < T.nP by omega,
    show 1 + 1 < T.nP by omega,
    show 2 + 1 < T.nP by omega, show 3 + 1 < T.nP by omega,
    show ¬ (5 + 1 < T.nP) by omega, ha3, hb5,
    show ¬ (1 = 3 ∨ 1 = 5) by decide, show ¬ (2 = 3 ∨ 2 = 5) by decide,
    ↓reduceIte, true_or, or_true,
    hkc_0, hkc_3, hspc_0, hspc_1, hspc_2, hspc_3, hspc_5] at hdeg0 hdeg1 hdeg2 hdeg3 hdeg5
  have hi0 : T.intr 0 = false := by
    cases b : T.intr 0 <;> simp only [b, Bool.toNat_true, Bool.toNat_false] at hdeg0 ⊢; omega
  have hi1 : T.intr 1 = true := by
    cases b : T.intr 1 <;> simp only [b, Bool.toNat_true, Bool.toNat_false] at hdeg1 ⊢; omega
  have hkc1 : T.k22Count 1 = 0 := by omega
  have hi2 : T.intr 2 = true := by
    cases b : T.intr 2 <;> simp only [b, Bool.toNat_true, Bool.toNat_false] at hdeg2 ⊢; omega
  have hkc2 : T.k22Count 2 = 0 := by omega
  have hi3 : T.intr 3 = true := by
    cases b : T.intr 3 <;> simp only [b, Bool.toNat_true, Bool.toNat_false] at hdeg3 ⊢; omega
  have hi5 : T.intr 5 = true := by
    cases b : T.intr 5 <;> simp only [b, Bool.toNat_true, Bool.toNat_false] at hdeg5 ⊢; omega
  have hkc5 : T.k22Count 5 = 0 := by omega
  refine IsClassifiedMax4.of_sporadic34 6 (by decide) ?_
  simp only [sporadicDeg34_eq_cases]
  exact T.iso_mkLRTemplate hnP6 ha3 hb5 σ
    (fun i hi ↦ by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hi0]
      · simp [hi1]
      · simp [hi2]
      · simp [hi3]
      · simpa [ha3] using hi_a1
      · simp [hi5])
    (fun i hi j hj _ ↦ by
      have hkf : T.k22 i j = false := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl
        · exact (T.k22Count_eq_zero_iff 0).1 hkc_0 j
        · exact (T.k22Count_eq_zero_iff 1).1 hkc1 j
        · exact (T.k22Count_eq_zero_iff 2).1 hkc2 j
        · exact (T.k22Count_eq_zero_iff 3).1 hkc_3 j
        · exact (T.k22Count_eq_zero_iff 4).1 hkc_4 j
        · exact (T.k22Count_eq_zero_iff 5).1 hkc5 j
      rw [hkf]; simp)
    (fun s i hi ↦ by
      rcases hs_in_3 s with h | h | h <;> rw [h]
      · have h0 : (σ sq).1 = 0 := by simp [σ]
        simp only [h0]
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hsp_sq2, hsp_sq5, hsp_sq_o 0 (by decide) (by decide),
            hsp_sq_o 1 (by decide) (by decide), hsp_sq3, hsp_sq_o 4 (by decide) (by decide)]
      · have h1 : (σ s₁).1 = 1 := by simp [σ, hsq_ne_s1.symm]
        simp only [h1]
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl
        · simp [hsp_s1_0]
        · simp [hsp_s1_other 1 (by omega) (by omega)]
        · simp [hsp_s1_other 2 (by omega) (by omega)]
        · simp [hsp_s1_other 3 (by omega) (by omega)]
        · simp [hsp_s1_other 4 (by omega) (by omega)]
        · simp [hsp_s1_other 5 (by omega) (by omega)]
      · have h2 : (σ s₀).1 = 2 := by simp [σ, hsq_ne_s0.symm, hs1_ne_s0.symm]
        simp only [h2]
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl
        · simp [hsp_s0_other 0 (by omega) (by omega)]
        · simp [hsp_s0_1]
        · simp [hsp_s0_other 2 (by omega) (by omega)]
        · simp [hsp_s0_other 3 (by omega) (by omega)]
        · simp [hsp_s0_other 4 (by omega) (by omega)]
        · simp [hsp_s0_other 5 (by omega) (by omega)])
    (fun a b hne ↦ by
      rcases hs_in_3 a with ha | ha | ha <;> rcases hs_in_3 b with hb | hb | hb <;>
        rw [ha, hb] at hne ⊢
      · exact absurd rfl hne
      · simp [σ, hsq_ne_s1.symm, hse_sq0]
      · simp [σ, hsq_ne_s0.symm, hs1_ne_s0.symm, hse_sq0]
      · simp [σ, hsq_ne_s1.symm, (T.singEdge_symm s₁ sq).trans (hse_sq0 s₁)]
      · exact absurd rfl hne
      · simp [σ, hsq_ne_s1.symm, hsq_ne_s0.symm, hs1_ne_s0.symm,
          (T.singEdge_symm s₁ s₀).trans hse_s0_s1]
      · simp [σ, hsq_ne_s0.symm, hs1_ne_s0.symm, (T.singEdge_symm s₀ sq).trans (hse_sq0 s₀)]
      · simp [σ, hsq_ne_s1.symm, hsq_ne_s0.symm, hs1_ne_s0.symm, hse_s0_s1]
      · exact absurd rfl hne)

include hT hmax in
private theorem l12_Pa1_deg3_sp7 (hnP6 : T.nP = 6) (ha3 : T.a = 3) (hb5 : T.b = 5)
    {s₀ s₁ sq : Fin T.nS} (hsq_ne_s0 : sq ≠ s₀) (hsq_ne_s1 : sq ≠ s₁) (hs1_ne_s0 : s₁ ≠ s₀)
    (hs_in_3 : ∀ s : Fin T.nS, s = sq ∨ s = s₁ ∨ s = s₀)
    (hsp_s0_1 : T.sp s₀ 1 = true) (hsp_s0_other : ∀ i < T.nP, i ≠ 1 → T.sp s₀ i = false)
    (hsp_s1_0 : T.sp s₁ 0 = true) (hsp_s1_other : ∀ i < T.nP, i ≠ 0 → T.sp s₁ i = false)
    (hse_s0_s1 : T.singEdge s₀ s₁ = true) (hi_a1 : T.intr (T.a + 1) = true)
    (hkc_0 : T.k22Count 0 = 0) (hkc_3 : T.k22Count 3 = 0) (hkc_4 : T.k22Count 4 = 0)
    (hdeg0 : 4 = T.pairDegVal 0) (hdeg1 : 4 = T.pairDegVal 1) (hdeg2 : 4 = T.pairDegVal 2)
    (hdeg3 : 4 = T.pairDegVal 3) (hdeg5 : 4 = T.pairDegVal 5)
    (hsp_sq3 : T.sp sq 3 = true) (hsp_sq1 : T.sp sq 1 = true) (hsp_sq5 : T.sp sq 5 = false)
    (hk25 : T.k22 2 5 = true) (hse_sq0 : ∀ s : Fin T.nS, T.singEdge sq s = false) :
    IsClassifiedMax4 T.toGraph := by
  let σ : Fin T.nS ≃ Fin 3 :=
    { toFun := fun s ↦ if s = sq then ⟨0, by decide⟩
        else if s = s₁ then ⟨1, by decide⟩ else ⟨2, by decide⟩
      invFun := fun i ↦ if i.1 = 0 then sq else if i.1 = 1 then s₁ else s₀
      left_inv := fun s ↦ by
        rcases hs_in_3 s with h | h | h <;>
          simp [h, hsq_ne_s1.symm, hsq_ne_s0.symm, hs1_ne_s0.symm]
      right_inv := fun i ↦ by
        fin_cases i <;> simp [hsq_ne_s1.symm, hsq_ne_s0.symm, hs1_ne_s0.symm] }
  obtain ⟨_, hsp_sq_o, _⟩ :=
    hT.sing_full_of_two_pairs hmax (by decide : (1 : ℕ) ≠ 3) hsp_sq1 hsp_sq3
  have hspc_0 : T.spCount 0 = 1 := by
    have f : univ.filter (fun s : Fin T.nS ↦ T.sp s 0) = {s₁} :=
      eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp_s1_0⟩, fun s hs ↦ by
        simp only [mem_filter, mem_univ, true_and] at hs
        rcases hs_in_3 s with h | h | h
        · rw [h, hsp_sq_o 0 (by decide) (by decide)] at hs; cases hs
        · exact h
        · rw [h, hsp_s0_other 0 (by omega) (by omega)] at hs; cases hs⟩
    simp only [LRTemplate.spCount_eq_card]; rw [f, card_singleton]
  have hspc_1 : T.spCount 1 = 2 := by
    have f : univ.filter (fun s : Fin T.nS ↦ T.sp s 1) = {sq, s₀} := by
      ext s; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      rcases hs_in_3 s with h | h | h <;> rw [h]
      · simp [hsp_sq1]
      · simp [hsp_s1_other 1 (by omega) (by omega), hsq_ne_s1.symm, hs1_ne_s0]
      · simp [hsp_s0_1]
    simp only [LRTemplate.spCount_eq_card]; rw [f, card_pair hsq_ne_s0]
  have hspc_2 : T.spCount 2 = 0 := (T.spCount_eq_zero_iff 2).2 fun s ↦ by
    rcases hs_in_3 s with h | h | h <;> rw [h]
    · exact hsp_sq_o 2 (by decide) (by decide)
    · exact hsp_s1_other 2 (by omega) (by omega)
    · exact hsp_s0_other 2 (by omega) (by omega)
  have hspc_3 : T.spCount 3 = 1 := by
    have f : univ.filter (fun s : Fin T.nS ↦ T.sp s 3) = {sq} :=
      eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp_sq3⟩, fun s hs ↦ by
        simp only [mem_filter, mem_univ, true_and] at hs
        rcases hs_in_3 s with h | h | h
        · exact h
        · rw [h, hsp_s1_other 3 (by omega) (by omega)] at hs; cases hs
        · rw [h, hsp_s0_other 3 (by omega) (by omega)] at hs; cases hs⟩
    simp only [LRTemplate.spCount_eq_card]; rw [f, card_singleton]
  have hspc_5 : T.spCount 5 = 0 := (T.spCount_eq_zero_iff 5).2 fun s ↦ by
    rcases hs_in_3 s with h | h | h <;> rw [h]
    · exact hsp_sq5
    · exact hsp_s1_other 5 (by omega) (by omega)
    · exact hsp_s0_other 5 (by omega) (by omega)
  have hkc2_ge1 : 1 ≤ T.k22Count 2 :=
    card_pos.2 ⟨5, mem_filter.2 ⟨mem_range.2 (by omega), hk25⟩⟩
  have hkc5_ge1 : 1 ≤ T.k22Count 5 :=
    card_pos.2 ⟨2, mem_filter.2 ⟨mem_range.2 (by omega), (T.k22_symm 5 2).trans hk25⟩⟩
  simp only [LRTemplate.pairDegVal_eq_sum] at hdeg0 hdeg1 hdeg2 hdeg3 hdeg5
  simp only [Nat.lt_irrefl, Nat.zero_lt_succ, Nat.succ_ne_zero, show 0 + 1 < T.nP by omega,
    show 1 + 1 < T.nP by omega,
    show 2 + 1 < T.nP by omega, show 3 + 1 < T.nP by omega,
    show ¬ (5 + 1 < T.nP) by omega, ha3, hb5,
    show ¬ (1 = 3 ∨ 1 = 5) by decide, show ¬ (2 = 3 ∨ 2 = 5) by decide,
    ↓reduceIte, true_or, or_true,
    hkc_0, hkc_3, hspc_0, hspc_1, hspc_2, hspc_3, hspc_5] at hdeg0 hdeg1 hdeg2 hdeg3 hdeg5
  have hi0 : T.intr 0 = false := by
    cases b : T.intr 0 <;> simp only [b, Bool.toNat_true, Bool.toNat_false] at hdeg0 ⊢; omega
  have hi1 : T.intr 1 = false := by
    cases b : T.intr 1 <;> simp only [b, Bool.toNat_true, Bool.toNat_false] at hdeg1 ⊢; omega
  have hkc1 : T.k22Count 1 = 0 := by omega
  have hi2 : T.intr 2 = false := by
    cases b : T.intr 2 <;> simp only [b, Bool.toNat_true, Bool.toNat_false] at hdeg2 ⊢; omega
  have hkc2 : T.k22Count 2 = 1 := by omega
  have hi3 : T.intr 3 = false := by
    cases b : T.intr 3 <;> simp only [b, Bool.toNat_true, Bool.toNat_false] at hdeg3 ⊢; omega
  have hi5 : T.intr 5 = false := by
    cases b : T.intr 5 <;> simp only [b, Bool.toNat_true, Bool.toNat_false] at hdeg5 ⊢; omega
  have hkc5 : T.k22Count 5 = 1 := by omega
  have hk2_other : ∀ j, j ≠ 5 → T.k22 2 j = false := fun j hne ↦ by
    cases b : T.k22 2 j
    · rfl
    · exfalso
      by_cases hj : j < T.nP
      · have hsub : ({5, j} : Finset ℕ) ⊆ (range T.nP).filter (fun k ↦ T.k22 2 k) := by
          intro k hk; simp only [mem_insert, mem_singleton] at hk
          rcases hk with rfl | rfl <;> exact mem_filter.2 ⟨mem_range.2 (by omega),
            by assumption⟩
        have hle := card_le_card hsub; rw [card_pair hne.symm] at hle
        simp only [LRTemplate.k22Count_eq_card] at hkc2; omega
      · simp [LRTemplate.k22_eq_dite, hj] at b
  have hk5_other : ∀ j, j ≠ 2 → T.k22 5 j = false := fun j hne ↦ by
    cases b : T.k22 5 j
    · rfl
    · exfalso
      by_cases hj : j < T.nP
      · have hsub : ({2, j} : Finset ℕ) ⊆ (range T.nP).filter (fun k ↦ T.k22 5 k) := by
          intro k hk; simp only [mem_insert, mem_singleton] at hk
          rcases hk with rfl | rfl <;>
            exact mem_filter.2 ⟨mem_range.2 (by omega),
              by first | exact b | exact (T.k22_symm 5 2).trans hk25⟩
        have hle := card_le_card hsub; rw [card_pair hne.symm] at hle
        simp only [LRTemplate.k22Count_eq_card] at hkc5; omega
      · simp [LRTemplate.k22_eq_dite, hj] at b
  refine IsClassifiedMax4.of_sporadic34 7 (by decide) ?_
  simp only [sporadicDeg34_eq_cases]
  exact T.iso_mkLRTemplate hnP6 ha3 hb5 σ
    (fun i hi ↦ by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hi0]
      · simp [hi1]
      · simp [hi2]
      · simp [hi3]
      · simpa [ha3] using hi_a1
      · simp [hi5])
    (fun i hi j hj _ ↦ by
      by_cases he : (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2)
      · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa using hk25
        · simpa using (T.k22_symm 5 2).trans hk25
      · have hkf : T.k22 i j = false := by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
            rfl | rfl | rfl | rfl | rfl | rfl
          · exact (T.k22Count_eq_zero_iff 0).1 hkc_0 j
          · exact (T.k22Count_eq_zero_iff 1).1 hkc1 j
          · exact hk2_other j (by omega)
          · exact (T.k22Count_eq_zero_iff 3).1 hkc_3 j
          · exact (T.k22Count_eq_zero_iff 4).1 hkc_4 j
          · exact hk5_other j (by omega)
        rw [hkf]; symm; rw [decide_eq_false_iff_not]; simp; omega)
    (fun s i hi ↦ by
      rcases hs_in_3 s with h | h | h <;> rw [h]
      · have h0 : (σ sq).1 = 0 := by simp [σ]
        simp only [h0]
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hsp_sq1, hsp_sq3, hsp_sq_o 0 (by decide) (by decide),
            hsp_sq_o 2 (by decide) (by decide), hsp_sq_o 4 (by decide) (by decide), hsp_sq5]
      · have h1 : (σ s₁).1 = 1 := by simp [σ, hsq_ne_s1.symm]
        simp only [h1]
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl
        · simp [hsp_s1_0]
        · simp [hsp_s1_other 1 (by omega) (by omega)]
        · simp [hsp_s1_other 2 (by omega) (by omega)]
        · simp [hsp_s1_other 3 (by omega) (by omega)]
        · simp [hsp_s1_other 4 (by omega) (by omega)]
        · simp [hsp_s1_other 5 (by omega) (by omega)]
      · have h2 : (σ s₀).1 = 2 := by simp [σ, hsq_ne_s0.symm, hs1_ne_s0.symm]
        simp only [h2]
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl
        · simp [hsp_s0_other 0 (by omega) (by omega)]
        · simp [hsp_s0_1]
        · simp [hsp_s0_other 2 (by omega) (by omega)]
        · simp [hsp_s0_other 3 (by omega) (by omega)]
        · simp [hsp_s0_other 4 (by omega) (by omega)]
        · simp [hsp_s0_other 5 (by omega) (by omega)])
    (fun a b hne ↦ by
      rcases hs_in_3 a with ha | ha | ha <;> rcases hs_in_3 b with hb | hb | hb <;>
        rw [ha, hb] at hne ⊢
      · exact absurd rfl hne
      · simp [σ, hsq_ne_s1.symm, hse_sq0]
      · simp [σ, hsq_ne_s0.symm, hs1_ne_s0.symm, hse_sq0]
      · simp [σ, hsq_ne_s1.symm, (T.singEdge_symm s₁ sq).trans (hse_sq0 s₁)]
      · exact absurd rfl hne
      · simp [σ, hsq_ne_s1.symm, hsq_ne_s0.symm, hs1_ne_s0.symm,
          (T.singEdge_symm s₁ s₀).trans hse_s0_s1]
      · simp [σ, hsq_ne_s0.symm, hs1_ne_s0.symm, (T.singEdge_symm s₀ sq).trans (hse_sq0 s₀)]
      · simp [σ, hsq_ne_s1.symm, hsq_ne_s0.symm, hs1_ne_s0.symm, hse_s0_s1]
      · exact absurd rfl hne)

include hmax in
/-- Complete classification of the `deg(D₀) = 3` branch of **Lemma 5.11** (`main.tex:1314-1345`):
produces `sporadicDeg34 6` (`fig:d=l+2-deg34-15`) and its Layout-1B twin `sporadicDeg34 7`, while
refuting `T.intr (T.a + 1) = false`. -/
theorem StandardEndData.lem_l12_Pa1_deg3 (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2)
    (hb2 : T.b = T.a + 2) {s₀ : Fin T.nS} (hs₀_q : T.singSet s₀ ∈ E.singAtQ)
    (hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell - 1) (T.pSet (T.a + 1)) (T.singSet s₀))
    (hdeg_D0_3 : ∀ x ∈ T.pSet (T.a + 1) ∪ T.singSet s₀, T.toGraph.degree x = 3) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, hj0_ge1, hj0_lt, hchain0, _, _, hπ_j0⟩ :=
    E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨hj0_ge2, hs0_nq, hkc_a1, hsp_s0_p, hsp_s0_a, hsp_s0_b, hsp_other_ch0, _, ht1_props,
    _, _, gD0_ch0, hunb_cls⟩ := E.l12_Pa1_setup hmax hd12 hb2 hs₀_q hsp_j0
  let j₀ := E.q - T.ell - 1
  let p := E.d - 1 - T.ell
  let D₀ := T.pSet (T.a + 1) ∪ T.singSet s₀
  have hdeg_s0_3 : T.toGraph.degree (.inr s₀) = 3 :=
    hdeg_D0_3 (.inr s₀) (mem_union_right _ (mem_singleton_self _))
  have hspc_s0_ge1 : 1 ≤ T.singPairCount s₀ :=
    card_pos.2 ⟨p, mem_filter.2 ⟨mem_range.2 (by omega), hsp_s0_p⟩⟩
  have hspc_s0_1 : T.singPairCount s₀ = 1 := by
    have := T.degree_sing_eq ha2 hab s₀; omega
  have hss_s0_1 : T.singSingCount s₀ = 1 := by
    have := T.degree_sing_eq ha2 hab s₀; omega
  have hsp_s0_other : ∀ i < T.nP, i ≠ p → T.sp s₀ i = false := fun i hi hnp ↦ by
    cases b : T.sp s₀ i
    · rfl
    · exfalso
      have hsub : ({p, i} : Finset ℕ) ⊆ (range T.nP).filter (fun k ↦ T.sp s₀ k) := by
        intro k hk; simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl <;> exact mem_filter.2 ⟨mem_range.2 (by omega), by assumption⟩
      have hle := card_le_card hsub; rw [card_pair hnp.symm] at hle
      simp only [LRTemplate.singPairCount_eq_card] at hspc_s0_1; omega
  have hsp_s0_a1 : T.sp s₀ (T.a + 1) = false := hsp_s0_other (T.a + 1) (by omega) (by omega)
  obtain ⟨s₁, hs1_uniq⟩ :=
    card_eq_one.1 (by simp only [LRTemplate.singSingCount_eq_card] at hss_s0_1; exact hss_s0_1)
  have hse_s0_s1 : T.singEdge s₀ s₁ = true :=
    (mem_filter.1 (show s₁ ∈ univ.filter (fun s' : Fin T.nS ↦ T.singEdge s₀ s' = true) by
      rw [hs1_uniq]; exact mem_singleton_self s₁)).2
  have hse_s0_other : ∀ s' : Fin T.nS, s' ≠ s₁ → T.singEdge s₀ s' = false := fun s' hne ↦ by
    cases b : T.singEdge s₀ s'
    · rfl
    · exfalso
      have hm : s' ∈ ({s₁} : Finset (Fin T.nS)) := hs1_uniq ▸ mem_filter.2 ⟨mem_univ _, b⟩
      exact hne (mem_singleton.1 hm)
  have hs1_ne_s0 : s₁ ≠ s₀ := fun e ↦ by rw [e, T.singEdge_irrefl] at hse_s0_s1; cases hse_s0_s1
  have hs1_nq : E.singQ ≠ some s₁ := fun e ↦ by
    have ht1 : E.t = 1 := by
      rcases E.ht with ht0 | ht1
      · rw [E.hsingQ.1 ht0] at e; cases e
      · exact ht1
    have h := (ht1_props ht1 s₁ e).2.2
    rw [T.singEdge_symm s₁ s₀, hse_s0_s1] at h; cases h
  have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  have hj1_add : (j₀ - 1) + 1 = j₀ := by dsimp [j₀]; omega
  obtain ⟨_, _, _, hCr_j1, hπ_j1⟩ :=
    splitClass_eq_union_of_isSplitPair hT.isLR hj1_lt (by rw [hj1_add]; exact hsp_j0)
  rw [Nat.add_sub_cancel, hj1_add] at hπ_j1
  have hCr_j1' : splitClass hT.isLR (j₀ - 1) hj1_lt = D₀ := by
    simpa only [Nat.add_sub_cancel] using hCr_j1
  have hD0_j1 : D₀ ∈ colorPartition T.toGraph (j₀ - 1) := by
    rw [hπ_j1]; exact mem_insert_self _ _
  have hsing_j1 : ∀ s : Fin T.nS, s ≠ s₀ → E.singQ ≠ some s →
      T.singSet s ∈ colorPartition T.toGraph (j₀ - 1) := fun s hne hnq ↦ by
    rw [hπ_j1]
    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hne (T.singSet_inj e),
      mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr_11 T s _ (by rw [← e]; exact mem_singleton_self _),
        ?_⟩⟩)
    rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
      mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hnq⟩, rfl⟩
  have hch_j0 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph j₀ := fun k hk ↦ by
    rw [hπ_j0]
    by_cases hkl : k ≤ E.lp
    · exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨k, mem_Iic.2 hkl, rfl⟩
    · obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
      have hke : k = E.lp + 1 := by have := E.ht; omega
      subst hke; exact mem_union_right _ (by
        simp [StandardEndData.chainClass_eq_ite, StandardEndData.mt_eq_cases,
          show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq])
  have hch_j1 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph (j₀ - 1) :=
    fun k hk ↦ by
      rw [hπ_j1]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hch_j0 k hk⟩⟩)
      · have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
        have := E.card_chainClass_ge_three (m := k) hk; omega
      · have hc := congrArg Finset.card e; rw [T.card_pSet (by omega)] at hc
        have := E.card_chainClass_ge_three (m := k) hk; omega
  have hdeg_Pa1_eq : (T.intr (T.a + 1)).toNat + T.spCount (T.a + 1) = 1 := by
    obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a + 1) (by omega)
    have hd := (hdeg_D0_3 x (mem_union_left _ hx)).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hx)
    simp only [LRTemplate.pairDegVal_eq_sum] at hd
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show T.a + 1 + 1 < T.nP by omega, ↓reduceIte,
      show T.a + 1 ≠ T.a by omega, show T.a + 1 ≠ T.b by omega, or_self, hkc_a1] at hd
    omega
  cases hi_a1 : T.intr (T.a + 1)
  · exact (E.lem_l12_Pa1_deg3_intr_false hmax hd12 hb2 hs₀_q hsp_j0 hdeg_D0_3 hi_a1).elim
  · -- **Subcase A1 (`intr (a + 1) = true`, `spCount (a + 1) = 0`)**: `sporadicDeg34 6` or `7`!
    have hspc_a1_0 : T.spCount (T.a + 1) = 0 := by simp [hi_a1] at hdeg_Pa1_eq; omega
    have hsp_a1_all : ∀ s : Fin T.nS, T.sp s (T.a + 1) = false :=
      (T.spCount_eq_zero_iff (T.a + 1)).1 hspc_a1_0
    have hu_self : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 1) hj1_lt) D₀ := by
      rw [hCr_j1']
      have g1 : classDeg T.toGraph (T.pSet (T.a + 1)) D₀ = some 1 := by
        simpa [hi_a1, hsp_s0_a1] using classDeg_union_right (T.pSet_disjoint_singSet _ _)
          (T.classDeg_pSet_self ha2 hab (i := T.a + 1) (by omega))
          (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s₀).1
      have g2 : classDeg T.toGraph (T.singSet s₀) D₀ = some 0 := by
        simpa [hsp_s0_a1, T.singEdge_irrefl] using classDeg_union_right
          (T.pSet_disjoint_singSet _ _)
          (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s₀).2
          (T.classDeg_singSet_singSet ha2 hab s₀ s₀)
      exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right g1 g2 (by decide)
    have hu_s1 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 1) hj1_lt) (T.singSet s₁) := by
      rw [hCr_j1']
      exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
        (by simpa [hsp_a1_all s₁] using
          (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s₁).1)
        (by simpa [hse_s0_s1] using T.classDeg_singSet_singSet ha2 hab s₀ s₁)
        (by decide)
    have hne_D0_s1 : D₀ ≠ T.singSet s₁ := fun e ↦ by
      have hc := congrArg Finset.card e
      rw [card_union_of_disjoint (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega),
        T.card_singSet, T.card_singSet] at hc; omega
    obtain ⟨hsp_j1, _, _⟩ := isSplitPair_of_two_unbalanced hT.isLR (by dsimp [j₀]; omega) hj1_lt
      hD0_j1 (hsing_j1 s₁ hs1_ne_s0 hs1_nq) hne_D0_s1 hu_self hu_s1
    let D_part := D₀ ∪ T.singSet s₁
    have hDpart_ne_univ : D_part ≠ univ := fun e ↦ by
      obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a) (by omega)
      have hm : x ∈ D_part := e ▸ mem_univ x
      rcases mem_union.1 hm with hD | hs
      · rcases mem_union.1 hD with hp | hs0
        · exact Finset.disjoint_left.1 (T.pSet_disjoint (by omega : T.a ≠ T.a + 1)) hx hp
        · obtain ⟨β, rfl⟩ :=
          (T.mem_pSet_iff (by omega)).1 hx; simp [LRTemplate.singSet_eq_singleton] at hs0
      · obtain ⟨β, rfl⟩ :=
        (T.mem_pSet_iff (by omega)).1 hx; simp [LRTemplate.singSet_eq_singleton] at hs
    obtain ⟨hj0_ge3, _, hsame_Dpart⟩ : 2 ≤ j₀ - 1 ∧ D_part ≠ univ ∧
        ∀ u ∈ D_part, ∀ v ∈ D_part, T.toGraph.degree u = T.toGraph.degree v := by
      rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega) (by dsimp [j₀]; omega) hsp_j1 with
        ⟨_, hu, _⟩ | h
      · exact absurd hu hDpart_ne_univ
      · exact h
    have hDpart_deg3 : ∀ v ∈ D_part, T.toGraph.degree v = 3 := fun v hv ↦
      (hsame_Dpart v hv (.inr s₀)
        (mem_union_left _ (mem_union_right _ (mem_singleton_self _)))).trans
        hdeg_s0_3
    have hj2_lt : (j₀ - 2) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
    have hj2_add : (j₀ - 2) + 1 = j₀ - 1 := by dsimp [j₀]; omega
    obtain ⟨_, _, _, _, hπ_j2⟩ :=
      splitClass_eq_union_of_isSplitPair hT.isLR hj2_lt (hj2_add.symm ▸ hsp_j1)
    rw [Nat.add_sub_cancel, hj2_add] at hπ_j2
    have hch_j2 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph (j₀ - 2) :=
      fun k hk ↦ by
        rw [hπ_j2]
        refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hch_j1 k hk⟩⟩)
        · have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
          have := E.card_chainClass_ge_three (m := k) hk; omega
        · have hm : (.inr s₀ : LRVertex T) ∈ E.chainClass k := by
            rw [e]; exact mem_union_right _ (mem_singleton_self _)
          by_cases hkl : k ≤ E.lp
          · rw [show E.chainClass k = T.c6 E.d E.c (E.lp - k) by
              simp [StandardEndData.chainClass_eq_ite, hkl]] at hm
            simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr_11, or_self] at hm
          · obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
            rw [show E.chainClass k = T.pSet (E.c - 1) ∪ T.singSet sq by
              simp [StandardEndData.chainClass_eq_ite, hkl, hsq]] at hm
            rcases mem_union.1 hm with hp | hs
            · exact not_mem_pSet_inr_11 T s₀ _ hp
            · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
    have hsend_self : degInto T.toGraph D_part (.inr s₁) ≤
        degInto T.toGraph D_part (.inr s₀) + 1 := by
      have d1 : Disjoint D₀ (T.singSet s₁) := disjoint_singleton_right.2 fun hm ↦ by
        rcases mem_union.1 hm with hp | hs
        · exact not_mem_pSet_inr_11 T s₁ _ hp
        · exact hs1_ne_s0 (Sum.inr.inj (mem_singleton.1 hs))
      have hd1 : degInto T.toGraph D_part (.inr s₁) = 1 := by
        rw [degInto_union d1, degInto_union (T.pSet_disjoint_singSet _ _),
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1)
            (by omega) s₁).2).2 (.inr s₁) (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₁ s₀)).2
            (.inr s₁) (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₁ s₁)).2
            (.inr s₁) (mem_singleton_self _),
          hsp_a1_all s₁, T.singEdge_symm s₁ s₀, hse_s0_s1, T.singEdge_irrefl]; rfl
      omega
    obtain ⟨hd2, hsp_s1_0, hsp_U⟩ := E.l12_Pa1_partner_P0 hmax hd12 hb2 hs1_nq
      ht1_props (hsp_other_ch0 s₁ hs1_ne_s0 hs1_nq) gD0_ch0
      (r := j₀ - 2) (by dsimp [j₀]; omega) hj2_lt (hj2_add.symm ▸ hsp_j1)
      (hch_j2 0 (Nat.zero_le _))
      (fun C hC ↦ by
        rw [hπ_j2] at hC
        rcases mem_insert.1 hC with rfl | hCe2
        · exact Or.inl rfl
        · have hC1 := (mem_erase.1 (mem_erase.1 hCe2).2).2
          rw [hπ_j1] at hC1
          rcases mem_insert.1 hC1 with rfl | hCe1
          · exact absurd rfl (mem_erase.1 (mem_erase.1 hCe2).2).1
          · exact Or.inr (Or.inl (mem_erase.1 (mem_erase.1 hCe1).2).2))
      hsend_self
    let U := E.chainClass 0 ∪ T.pSet 0
    have hU_ne_univ : U ≠ univ := fun e ↦ by
      have hm : (.inr s₀ : LRVertex T) ∈ U := e ▸ mem_univ _
      simp only [U, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr_11, or_self] at hm
    have hj0_ge4 : 2 ≤ j₀ - 2 := by
      rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega) (by dsimp [j₀]; omega) hsp_U with
        ⟨_, hu, _⟩ | ⟨h2, _, _⟩
      · exact absurd hu hU_ne_univ
      · exact h2
    have hj3_lt : (j₀ - 3) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
    have hj3_add : (j₀ - 3) + 1 = j₀ - 2 := by dsimp [j₀]; omega
    obtain ⟨_, _, _, _, hπ_j3⟩ :=
      splitClass_eq_union_of_isSplitPair hT.isLR hj3_lt (hj3_add.symm ▸ hsp_U)
    rw [Nat.add_sub_cancel, hj3_add] at hπ_j3
    have hch_j3 : ∀ k ≤ E.lp + E.t, 1 ≤ k → E.chainClass k ∈ colorPartition T.toGraph (j₀ - 3) :=
      fun k hk hk1 ↦ by
        rw [hπ_j3]
        refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hch_j2 k hk⟩⟩)
        · have hc := congrArg Finset.card e; rw [T.card_pSet (by omega)] at hc
          have := E.card_chainClass_ge_three (m := k) hk; omega
        · have := E.chainClass_inj hk (Nat.zero_le _) e; omega
    have hDpart_j3 : D_part ∈ colorPartition T.toGraph (j₀ - 3) := by
      rw [hπ_j3]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr_11 T s₀ _
          (by rw [← e]; exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))),
        mem_erase.2 ⟨fun e ↦ ?_, by rw [hπ_j2]; exact mem_insert_self _ _⟩⟩)
      have hm : (.inr s₀ : LRVertex T) ∈ E.chainClass 0 := by
        rw [← e]; exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
      rw [hchain0] at hm; simp only [LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr_11,
        or_self] at hm
    have hp1 : E.d - 1 - T.ell = 1 := by omega
    obtain ⟨hK_pos, hU_deg4, gU_Dpart, _, hU_cl_step_raw, hsp_U1⟩ :=
      E.l12_Pa1_U_chain_prep hmax hd2 hb2 hs1_nq hkc_a1
        (hp1 ▸ hsp_s0_p) hsp_s0_a hsp_s0_b
        (fun s hns hnq ↦ by simpa [hp1] using hsp_other_ch0 s hns hnq) hsp_s1_0
        (D_part := D_part) (D_all := D_part) (r_u := j₀ - 3) (by dsimp [j₀]; omega) hj3_lt
        Subset.rfl Subset.rfl
        (fun s hs ↦ by
          simp only [D_part, D₀, mem_union, not_mem_pSet_inr_11, false_or] at hs
          rcases hs with h0 | h1
          · exact (Sum.inr.inj (mem_singleton.1 h0)) ▸ hs0_nq
          · exact (Sum.inr.inj (mem_singleton.1 h1)) ▸ hs1_nq)
        (fun s hs hns0 ↦ by
          simp only [D_part, D₀, mem_union, not_mem_pSet_inr_11, false_or] at hs
          rcases hs with h0 | h1
          · exact absurd (Sum.inr.inj (mem_singleton.1 h0)) hns0
          · exact (Sum.inr.inj (mem_singleton.1 h1)) ▸
              (by simpa [hp1] using hsp_other_ch0 s₁ hs1_ne_s0 hs1_nq))
        (fun v hv i hi hvi ↦ by
          simp only [D_part, D₀, mem_union] at hv
          rcases hv with (hp | hs0) | hs1
          · by_contra hne; exact Finset.disjoint_left.1 (T.pSet_disjoint hne) hvi hp
          · rw [mem_singleton.1 hs0] at hvi; exact absurd hvi (not_mem_pSet_inr_11 T s₀ i)
          · rw [mem_singleton.1 hs1] at hvi; exact absurd hvi (not_mem_pSet_inr_11 T s₁ i))
        (hj3_add.symm ▸ hsp_U) (fun hK ↦ hch_j3 1 hK le_rfl)
    have hU_cl_step : ∀ x ∈ U, degInto T.toGraph (U ∪ D_part ∪ E.chainClass 1) x = 4 :=
      fun x hx ↦ by simpa [U, hK_pos] using hU_cl_step_raw x hx
    have hU1_ne_univ : U ∪ E.chainClass 1 ≠ univ := fun e ↦ by
      have hm : (.inr s₀ : LRVertex T) ∈ U ∪ E.chainClass 1 := e ▸ mem_univ _
      rcases mem_union.1 hm with hU' | h1
      · simp only [U, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr_11,
        or_self] at hU'
      · by_cases h1l : 1 ≤ E.lp
        · rw [show E.chainClass 1 = T.c6 E.d E.c (E.lp - 1) by
            simp [StandardEndData.chainClass_eq_ite, h1l]] at h1
          simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr_11, or_self] at h1
        · obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
          rw [show E.chainClass 1 = T.pSet (E.c - 1) ∪ T.singSet sq by
            simp [StandardEndData.chainClass_eq_ite, h1l, hsq]] at h1
          rcases mem_union.1 h1 with hp | hs
          · exact not_mem_pSet_inr_11 T s₀ _ hp
          · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
    have hj0_ge5 : 2 ≤ j₀ - 3 := by
      rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega) (by dsimp [j₀]; omega) hsp_U1 with
        ⟨_, hu, _⟩ | ⟨h2, _, _⟩
      · exact absurd hu hU1_ne_univ
      · exact h2
    have hj4_lt : (j₀ - 4) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
    have hj4_add : (j₀ - 4) + 1 = j₀ - 3 := by dsimp [j₀]; omega
    obtain ⟨_, _, _, _, hπ_j4⟩ :=
      splitClass_eq_union_of_isSplitPair hT.isLR hj4_lt (hj4_add.symm ▸ hsp_U1)
    rw [Nat.add_sub_cancel, hj4_add] at hπ_j4
    have hD_cl_0 : ∀ v ∈ D_part, degInto T.toGraph (U ∪ D_part ∪ ∅) v = 3 := fun v hv ↦ by
      rw [union_empty]
      refine le_antisymm ((degInto_le_degree _ _).trans (hDpart_deg3 v hv).le) ?_
      simp only [D_part, D₀, mem_union] at hv
      rcases hv with (hpa | hs0) | hs1
      · have hsub : (T.pSet T.a ∪ T.pSet T.b) ∪ T.pSet (T.a + 1) ⊆ U ∪ D_part :=
          union_subset (fun _ h ↦ mem_union_left _ (mem_union_left _ (by
              rw [hchain0, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
              exact mem_union_right _ h)))
            (subset_union_left.trans (subset_union_left.trans subset_union_right))
        have hge := degInto_mono (G := T.toGraph) hsub v
        rw [degInto_union (disjoint_union_left.2 ⟨T.pSet_disjoint (by omega),
            T.pSet_disjoint (by omega)⟩),
          degInto_union (T.pSet_disjoint (by omega)),
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (i := T.a + 1) (j := T.a)
            (by omega) (by omega) (Or.inr rfl))).2 v hpa,
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (i := T.a + 1) (j := T.b)
            (by omega) (by omega) (Or.inl (by omega)))).2 v hpa,
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_self ha2 hab (i := T.a + 1) (by omega))).2 v hpa,
          hi_a1] at hge
        simp only [Bool.toNat_true] at hge; omega
      · rw [mem_singleton.1 hs0]
        have hsub : T.pSet 1 ∪ T.singSet s₁ ⊆ U ∪ D_part :=
          union_subset (fun _ h ↦ mem_union_left _ (mem_union_left _ (by
              rw [hchain0, hp1]; exact mem_union_left _ h)))
            (subset_union_right.trans subset_union_right)
        have hge := degInto_mono (G := T.toGraph) hsub (.inr s₀)
        have hsp_s0_1' : T.sp s₀ 1 = true := hp1 ▸ hsp_s0_p
        rw [degInto_union (T.pSet_disjoint_singSet _ _),
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 1)
            (by omega) s₀).2).2 (.inr s₀) (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₀ s₁)).2
            (.inr s₀) (mem_singleton_self _), hsp_s0_1', hse_s0_s1] at hge
        simp only [Bool.toNat_true] at hge; omega
      · rw [mem_singleton.1 hs1]
        have hsub : T.pSet 0 ∪ T.singSet s₀ ⊆ U ∪ D_part :=
          union_subset (subset_union_right.trans subset_union_left)
            (subset_union_right.trans (subset_union_left.trans subset_union_right))
        have hge := degInto_mono (G := T.toGraph) hsub (.inr s₁)
        rw [degInto_union (T.pSet_disjoint_singSet _ _),
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 0)
            (by omega) s₁).2).2 (.inr s₁) (mem_singleton_self _),
          (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₁ s₀)).2
            (.inr s₁) (mem_singleton_self _), hsp_s1_0,
          T.singEdge_symm s₁ s₀, hse_s0_s1] at hge
        simp only [Bool.toNat_true] at hge; omega
    have hs1_spc1 : T.singPairCount s₁ = 1 := by
      have hge1 : 1 ≤ T.singPairCount s₁ :=
        card_pos.2 ⟨0, mem_filter.2 ⟨mem_range.2 (by omega), hsp_s1_0⟩⟩
      have hss1 : 1 ≤ T.singSingCount s₁ :=
        card_pos.2 ⟨s₀, mem_filter.2 ⟨mem_univ _, (T.singEdge_symm s₁ s₀).trans hse_s0_s1⟩⟩
      have h1 := T.degree_sing_eq ha2 hab s₁
      have h2 := hDpart_deg3 (.inr s₁) (mem_union_right _ (mem_singleton_self _)); omega
    have hs1_ss1 : T.singSingCount s₁ = 1 := by
      have h1 := T.degree_sing_eq ha2 hab s₁
      have h2 := hDpart_deg3 (.inr s₁) (mem_union_right _ (mem_singleton_self _)); omega
    have hsp_s1_other : ∀ i < T.nP, i ≠ 0 → T.sp s₁ i = false := fun i hi hn0 ↦ by
      cases b : T.sp s₁ i
      · rfl
      · exfalso
        have hsub : ({0, i} : Finset ℕ) ⊆ (range T.nP).filter (fun k ↦ T.sp s₁ k) := by
          intro k hk; simp only [mem_insert, mem_singleton] at hk
          rcases hk with rfl | rfl <;> exact mem_filter.2 ⟨mem_range.2 (by omega), by assumption⟩
        have hle := card_le_card hsub; rw [card_pair hn0.symm] at hle
        simp only [LRTemplate.singPairCount_eq_card] at hs1_spc1; omega
    have hse_s1_other : ∀ s' : Fin T.nS, s' ≠ s₀ → T.singEdge s₁ s' = false := fun s' hne ↦ by
      cases b : T.singEdge s₁ s'
      · rfl
      · exfalso
        have hsub : ({s₀, s'} : Finset (Fin T.nS)) ⊆ univ.filter (fun u ↦ T.singEdge s₁ u) := by
          intro u hu; simp only [mem_insert, mem_singleton] at hu
          rcases hu with h | h <;> rw [h]
          · exact mem_filter.2 ⟨mem_univ _, (T.singEdge_symm s₁ s₀).trans hse_s0_s1⟩
          · exact mem_filter.2 ⟨mem_univ _, b⟩
        have hle := card_le_card hsub; rw [card_pair hne.symm] at hle
        simp only [LRTemplate.singSingCount_eq_card] at hs1_ss1; omega
    obtain ⟨hlp0, ht1, sq, hsq, hM1_deg4, hM1_case⟩ :=
      l12_Pa1_deg3_chain_cases E hmax hd2 hb2 hK_pos (r := j₀ - 4) (by dsimp [j₀]; omega) hj4_lt
        (D_part := D_part) (W := ∅) (s₀ := s₀)
        (mem_union_left _ (mem_union_right _ (mem_singleton_self _))) hs0_nq
        (hj4_add.symm ▸ hsp_U1) hU_deg4 hDpart_deg3 gU_Dpart hU_cl_step hD_cl_0
        (by rw [hπ_j4]; refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_,
              mem_erase.2 ⟨fun e ↦ ?_, hDpart_j3⟩⟩)
            · have hm : (.inr s₀ : LRVertex T) ∈ E.chainClass 1 := by
                rw [← e]; exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
              by_cases h1l : 1 ≤ E.lp
              · rw [show E.chainClass 1 = T.c6 E.d E.c (E.lp - 1) by
                  simp [StandardEndData.chainClass_eq_ite, h1l]] at hm
                simp only [LRTemplate.c6_eq_union, mem_union, not_mem_pSet_inr_11, or_self] at hm
              · obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
                rw [show E.chainClass 1 = T.pSet (E.c - 1) ∪ T.singSet sq by
                  simp [StandardEndData.chainClass_eq_ite, h1l, hsq]] at hm
                rcases mem_union.1 hm with hp | hs
                · exact not_mem_pSet_inr_11 T s₀ _ hp
                · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
            · have hm : (.inr s₀ : LRVertex T) ∈ U := by
                dsimp only [U]; rw [← e]
                exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
              simp only [U, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr_11,
                or_self] at hm)
        (fun k hk hk2 ↦ by
          rw [hπ_j4]
          refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
              have := E.chainClass_inj hk hK_pos e; omega,
            mem_erase.2 ⟨fun e ↦ ?_, hch_j3 k hk (by omega)⟩⟩)
          have hc := congrArg Finset.card e
          rw [card_union_of_disjoint (disjoint_of_mem_colorPartition (hch_j2 0 (Nat.zero_le _))
              hsp_U.mem_right (fun e' ↦ by
                have hc' := congrArg Finset.card e'; rw [T.card_pSet (by omega)] at hc'
                have := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _); omega)),
            T.card_pSet (by omega), E.chainClass_card (Nat.zero_le _), E.chainClass_card hk] at hc
          split_ifs at hc <;> omega)
        (fun s hs hnq ↦ by
          rw [union_empty] at hs
          have hns0 : s ≠ s₀ := fun e ↦ hs (mem_union_left _ (mem_union_right _
            (by subst e; exact mem_singleton_self _)))
          have hns1 : s ≠ s₁ := fun e ↦ hs (mem_union_right _
            (by subst e; exact mem_singleton_self _))
          rw [hπ_j4]
          refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
              have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
              have := E.card_chainClass_ge_three (m := 1) hK_pos; omega,
            mem_erase.2 ⟨fun e ↦ by
              have hm : (.inr s : LRVertex T) ∈ U := by
                dsimp only [U]; rw [← e]; exact mem_singleton_self _
              simp only [U, hchain0, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr_11,
                or_self] at hm,
            by rw [hπ_j3]; refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦
                not_mem_pSet_inr_11 T s _ (by rw [← e]; exact mem_singleton_self _),
              mem_erase.2 ⟨fun e ↦ by
                have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
                have := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _); omega,
              by rw [hπ_j2]; refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hns1 (T.singSet_inj e),
                mem_erase.2 ⟨fun e ↦ by
                  have hc := congrArg Finset.card e
                  rw [T.card_singSet, card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
                    T.card_pSet (by omega), T.card_singSet] at hc; omega,
                  hsing_j1 s hns0 hnq⟩⟩)⟩⟩)⟩⟩))
        (fun sq hsq hm ↦ by
          rw [union_empty] at hm
          simp only [D_part, D₀, mem_union, not_mem_pSet_inr_11, false_or] at hm
          rcases hm with h0 | h1
          · exact hs0_nq ((Sum.inr.inj (mem_singleton.1 h0)) ▸ hsq)
          · exact hs1_nq ((Sum.inr.inj (mem_singleton.1 h1)) ▸ hsq))
        (fun sq hsq s hm ↦ by
          rw [union_empty] at hm
          simp only [D_part, D₀, mem_union, not_mem_pSet_inr_11, false_or] at hm
          rcases hm with h0 | h1
          · rw [Sum.inr.inj (mem_singleton.1 h0)]
            exact (ht1_props (E.ht1_spec sq hsq).1 sq hsq).2.2
          · rw [Sum.inr.inj (mem_singleton.1 h1), T.singEdge_symm sq s₁]
            exact hse_s1_other sq (fun e ↦ hs0_nq (e ▸ hsq)))
        (fun v hv i hi hvi ↦ by
          simp only [D_part, D₀, mem_union] at hv
          rcases hv with (hp | hs0) | hs1
          · by_contra hne; exact Finset.disjoint_left.1 (T.pSet_disjoint hne) hvi hp
          · rw [mem_singleton.1 hs0] at hvi; exact absurd hvi (not_mem_pSet_inr_11 T s₀ i)
          · rw [mem_singleton.1 hs1] at hvi; exact absurd hvi (not_mem_pSet_inr_11 T s₁ i))
        (fun _ hv _ _ _ ↦ absurd hv (notMem_empty _))
        (subset_union_left.trans subset_union_left)
        ⟨s₁, mem_union_right _ (mem_singleton_self _), hs1_ne_s0, hsp_s1_0⟩
    -- Now `T.ell = 0, E.d = 2, E.c = 3, T.a = 3, T.b = 5, T.nP = 6`, `M1 = P_2 ∪ {sq}`!
    have hnP6 : T.nP = 6 := by omega
    have ha3 : T.a = 3 := by omega
    have hb5 : T.b = 5 := by omega
    have hc3 : E.c = 3 := by omega
    let M1 := T.pSet 2 ∪ T.singSet sq
    have hch1_eq : E.chainClass 1 = M1 := by
      simp [StandardEndData.chainClass_eq_ite, hlp0, show E.c - 1 = 2 by omega, hsq, M1]
    have hsq_ne_s0 : sq ≠ s₀ := fun e ↦ hs0_nq (e ▸ hsq)
    have hsq_ne_s1 : sq ≠ s₁ := fun e ↦ hs1_nq (e ▸ hsq)
    -- Show `S := U ∪ D_part ∪ M1` is closed, hence `S = univ`, so `T.nS = 3` (`{sq, s₁, s₀}`)!
    let S := U ∪ D_part ∪ M1
    have hM1_cl_S : ∀ y ∈ M1, degInto T.toGraph S y = 4 := fun y hy ↦ by
      rcases hM1_case with ⟨_, hsp_sq2, _, _, hse_sq0⟩ | ⟨hsp_sq3, _, _, _, _⟩
      · have hM1_bal : ∀ s' : Fin T.nS, s' ≠ sq → T.sp s' 2 = false := fun s' hne ↦ by
          have hspec := E.ht1_spec sq hsq
          have hM1_q : M1 ∈ colorPartition T.toGraph E.q := by
            rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp [show E.c - 1 = 2 by omega, M1])
          have hs'_q1 : T.singSet s' ∈ colorPartition T.toGraph (E.q - 1) := by
            rw [E.partition_q_pred]
            exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
              mem_image.2 ⟨s', mem_filter.2 ⟨mem_univ s',
                fun e ↦ hne (Option.some.inj (hsq.symm.trans e)).symm⟩, rfl⟩
          have he := eq_of_isBalancedWrt_of_subsets (isBalancedWrt_of_mem_succ
            (show M1 ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
              rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hs'_q1)
            subset_union_left subset_union_right
            (T.classDeg_pSet_singSet ha2 hab (i := 2) (by omega) s').1
            (T.classDeg_singSet_singSet ha2 hab sq s')
          rw [hse_sq0 s'] at he; cases b : T.sp s' 2 <;> simp [b] at he ⊢
        have hspc2_1 : T.spCount 2 = 1 := by
          have f : univ.filter (fun s : Fin T.nS ↦ T.sp s 2) = {sq} :=
            eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp_sq2⟩, fun s hs ↦ by
              simp only [mem_filter, mem_univ, true_and] at hs
              by_contra hne; rw [hM1_bal s hne] at hs; cases hs⟩
          simp only [LRTemplate.spCount_eq_card]; rw [f, card_singleton]
        refine (degInto_eq_degree_of_adj_mem fun w hadj ↦ ?_).trans (hM1_deg4 y hy)
        rcases w with ⟨j, β⟩ | s'
        · have hj : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4 ∨ j.1 = 5 := by
            have := j.2; omega
          have hmj : (.inl (j, β) : LRVertex T) ∈ T.pSet j.1 := by
            cases β <;> simp [LRTemplate.pSet_eq_dite, j.2, LRTemplate.pairSet_eq_pair]
          rcases hj with h0 | h1 | h2 | h3 | h4 | h5
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (h0 ▸ hmj)))
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (by
              rw [hchain0]; exact mem_union_left _
                (by rwa [show E.d - 1 - T.ell = 1 by omega, ← h1]))))
          · exact mem_union_right _ (mem_union_left _ (h2 ▸ hmj))
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (by
              rw [hchain0, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
              exact mem_union_right _ (mem_union_left _
                (by rwa [show T.a = 3 by omega, ← h3])))))
          · exact mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_union_left _
              (by rwa [show T.a + 1 = 4 by omega, ← h4]))))
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (by
              rw [hchain0, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
              exact mem_union_right _ (mem_union_right _
                (by rwa [show T.b = 5 by omega, ← h5])))))
        · rcases mem_union.1 hy with hp | hs
          · obtain ⟨β, hy_eq⟩ := (T.mem_pSet_iff (by omega)).1 hp
            rw [hy_eq, T.toGraph_adj_iff ha2 hab] at hadj
            simp only [LRTemplate.adjBool_eq_match] at hadj
            have hsp' : T.sp s' 2 = true := by
              simpa [LRTemplate.sp_eq_dite, show 2 < T.nP by omega] using hadj
            exact mem_union_right _ (mem_union_right _
              (by rw [T.eq_of_spCount_eq_one hspc2_1 hsp' hsp_sq2]; exact mem_singleton_self _))
          · rw [mem_singleton.1 hs, T.toGraph_adj_iff ha2 hab] at hadj
            simp only [LRTemplate.adjBool_eq_match] at hadj; rw [hse_sq0 s'] at hadj; cases hadj
      · have gM1_ch0 : classDeg T.toGraph M1 (E.chainClass 0) = some 4 := by
          have g := (E.ht1_spec sq hsq).2.2.2.2.2.2.2.2.2.1
          have h0 : T.c6 E.d E.c 0 = E.chainClass 0 := by
            simp [StandardEndData.chainClass_eq_ite, hlp0]
          rw [h0] at g
          simpa [M1, show E.c - 1 = 2 by omega, show E.c = 3 by omega, hsp_sq3] using g
        exact le_antisymm ((degInto_le_degree _ _).trans (hM1_deg4 y hy).le)
          (((classDeg_eq_some_iff.1 gM1_ch0).2 y hy).ge.trans
            (degInto_mono (G := T.toGraph)
              (subset_union_left.trans (subset_union_left.trans subset_union_left)) y))
    have hS_univ : S = univ := by
      have hcl_S : ∀ v ∈ S, ∀ w, T.toGraph.Adj v w → w ∈ S := fun v hv w hadj ↦ by
        have hdeg_eq : degInto T.toGraph S v = T.toGraph.degree v := by
          rcases mem_union.1 hv with hUD | hM
          · rcases mem_union.1 hUD with hU' | hD'
            · exact (hch1_eq ▸ hU_cl_step v hU').trans (hU_deg4 v hU').symm
            · have h3 : degInto T.toGraph (U ∪ D_part) v = T.toGraph.degree v := by
                rw [union_empty] at hD_cl_0
                exact (hD_cl_0 v hD').trans (hDpart_deg3 v hD').symm
              exact le_antisymm (degInto_le_degree S v)
                (h3.ge.trans (degInto_mono (G := T.toGraph) subset_union_left v))
          · exact (hM1_cl_S v hM).trans (hM1_deg4 v hM).symm
        exact (adj_mem_and_degInto_zero_of_degInto_eq_degree hdeg_eq).1 w hadj
      by_contra hne
      exact not_closed_subset_of_isLongRefinement hT.isLR
        ⟨.inr sq, mem_union_right _ (mem_union_right _ (mem_singleton_self _))⟩ hne hcl_S
    have hs_in_3 : ∀ s : Fin T.nS, s = sq ∨ s = s₁ ∨ s = s₀ := fun s ↦ by
      have hm : (.inr s : LRVertex T) ∈ S := hS_univ ▸ mem_univ _
      simp only [S, U, hchain0, LRTemplate.c4_eq_union, D_part, D₀, M1, mem_union,
        not_mem_pSet_inr_11,
        false_or, or_false] at hm
      rcases hm with (h0 | h1) | hq
      · exact Or.inr (Or.inr (Sum.inr.inj (mem_singleton.1 h0)))
      · exact Or.inr (Or.inl (Sum.inr.inj (mem_singleton.1 h1)))
      · exact Or.inl (Sum.inr.inj (mem_singleton.1 hq))
    have hsp_s0_1 : T.sp s₀ 1 = true := hp1 ▸ hsp_s0_p
    have hkc_0 : T.k22Count 0 = 0 :=
      (T.k22Count_eq_zero_iff 0).2 fun j ↦ (hT.k22_zero_at_zero hmax j).1
    have hkc_3 : T.k22Count 3 = 0 :=
      (T.k22Count_eq_zero_iff 3).2 fun j ↦ ha3 ▸ (hT.k22_zero_at_a hmax j).1
    have hkc_4 : T.k22Count 4 = 0 := (show T.a + 1 = 4 by omega) ▸ hkc_a1
    obtain ⟨x₀, hx₀⟩ := T.pSet_nonempty (m := 0) (by omega)
    obtain ⟨x₁, hx₁⟩ := T.pSet_nonempty (m := 1) (by omega)
    obtain ⟨x₂, hx₂⟩ := T.pSet_nonempty (m := 2) (by omega)
    obtain ⟨x₃, hx₃⟩ := T.pSet_nonempty (m := 3) (by omega)
    obtain ⟨x₅, hx₅⟩ := T.pSet_nonempty (m := 5) (by omega)
    have hdeg0 := (hU_deg4 x₀ (mem_union_right _ hx₀)).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₀)
    have hdeg1 := (hU_deg4 x₁ (mem_union_left _ (by
      rw [hchain0]; exact mem_union_left _
        (by simpa [show E.d - 1 - T.ell = 1 by omega] using hx₁)))).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₁)
    have hdeg2 := (hM1_deg4 x₂ (mem_union_left _ hx₂)).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₂)
    have hdeg3 := (hU_deg4 x₃ (mem_union_left _ (by
      rw [hchain0, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
      exact mem_union_right _ (mem_union_left _ (ha3 ▸ hx₃))))).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₃)
    have hdeg5 := (hU_deg4 x₅ (mem_union_left _ (by
      rw [hchain0, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
      exact mem_union_right _ (mem_union_right _ (hb5 ▸ hx₅))))).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₅)
    rcases hM1_case with ⟨hsp_sq3, hsp_sq2, hsp_sq5, _, hse_sq0⟩ |
        ⟨hsp_sq3, hsp_sq1, hsp_sq5, hk25, hse_sq0⟩
    · exact l12_Pa1_deg3_sp6 (hT := hT) hmax hnP6 ha3 hb5 hsq_ne_s0 hsq_ne_s1 hs1_ne_s0 hs_in_3
        hsp_s0_1 (fun i hi h1 ↦ hsp_s0_other i hi (by dsimp [p]; omega)) hsp_s1_0 hsp_s1_other
        hse_s0_s1 hi_a1 hkc_0 hkc_3 hkc_4 hdeg0 hdeg1 hdeg2 hdeg3 hdeg5
        hsp_sq3 hsp_sq2 hsp_sq5 hse_sq0
    · exact l12_Pa1_deg3_sp7 (hT := hT) hmax hnP6 ha3 hb5 hsq_ne_s0 hsq_ne_s1 hs1_ne_s0 hs_in_3
        hsp_s0_1 (fun i hi h1 ↦ hsp_s0_other i hi (by dsimp [p]; omega)) hsp_s1_0 hsp_s1_other
        hse_s0_s1 hi_a1 hkc_0 hkc_3 hkc_4 hdeg0 hdeg1 hdeg2 hdeg3 hdeg5
        hsp_sq3 hsp_sq1 hsp_sq5 hk25 hse_sq0

include hmax in
/-- **Lemma 5.11** (`lem:Pa+1sing`, `main.tex:1314-1345`, repaired): when `d ∈ {ℓ + 1, ℓ + 2}`,
`T.b = T.a + 2`, and `IsSplitPair (E.q - T.ell - 1) (P_{a+1}) {s₀}` with `{s₀} ∈ E.singAtQ`,
`T.toGraph` is classified in `IsClassifiedMax4` (specifically `sporadicDeg34 6`, `sporadicDeg34 7`,
`sporadicDeg24 16..18`, or `sporadicDeg34 15..17`). -/
theorem StandardEndData.lem_l12_Pa1_singleton (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2)
    (hb2 : T.b = T.a + 2) {s₀ : Fin T.nS} (hs₀_q : T.singSet s₀ ∈ E.singAtQ)
    (hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell - 1) (T.pSet (T.a + 1)) (T.singSet s₀)) :
    IsClassifiedMax4 T.toGraph := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hsame, h34, _, _⟩ :=
    E.l12_Pa1_setup hmax hd12 hb2 hs₀_q hsp_j0
  rcases h34 (.inr s₀) (mem_union_right _ (mem_singleton_self _)) with h3 | h4
  · exact E.lem_l12_Pa1_deg3 hmax hd12 hb2 hs₀_q hsp_j0 fun x hx ↦
      (hsame x hx (.inr s₀) (mem_union_right _ (mem_singleton_self _))).trans h3
  · exact E.lem_l12_Pa1_deg4 hmax hd12 hb2 hs₀_q hsp_j0 fun x hx ↦
      (hsame x hx (.inr s₀) (mem_union_right _ (mem_singleton_self _))).trans h4

end DGT11

/-- Witness for `## Formalization Notes`: the `s₃ = c` subcase of **Lemma 5.11** (`lem:Pa+1sing`,
`main.tex:1314-1345`) admits genuine long-refinement graphs (`sporadicDeg24 16` of order `18` with
`deg = {2, 4}` and `sporadicDeg34 15` of order `16` with `deg = {3, 4}`) that are not isomorphic to
any of the originally printed `{2, 4}` (`sporadicDeg24 i`, `i < 16`) or `{3, 4}` (`sporadicDeg34 i`,
`i < 15`, or `IsInfiniteDeg34Template`) graphs in `arXiv:2510.20802`. -/
theorem counterexample_lem_Pa1_sing_s3_eq_c :
    IsLongRefinement (sporadicDeg24 16).toGraph ∧
    degreeSet (sporadicDeg24 16).toGraph = {2, 4} ∧
    (∀ i : Fin 19, i.1 < 16 → IsEmpty ((sporadicDeg24 16).toGraph ≃g (sporadicDeg24 i).toGraph)) ∧
    IsLongRefinement (sporadicDeg34 15).toGraph ∧
    degreeSet (sporadicDeg34 15).toGraph = {3, 4} ∧
    (∀ i : Fin 18, i.1 < 15 → IsEmpty ((sporadicDeg34 15).toGraph ≃g (sporadicDeg34 i).toGraph)) ∧
    (∀ T : LRTemplate, IsInfiniteDeg34Template T →
      IsEmpty ((sporadicDeg34 15).toGraph ≃g T.toGraph)) := by
  refine ⟨sporadicDeg24_16_spec.1, sporadicDeg24_16_spec.2, fun i hi ↦ ⟨fun e ↦ ?_⟩,
    sporadicDeg34_15_spec.1, sporadicDeg34_15_spec.2, fun i hi ↦ ⟨fun e ↦ ?_⟩,
    fun T hinf ↦ ⟨fun e ↦ ?_⟩⟩
  · have hcard : Fintype.card (LRVertex (sporadicDeg24 16)) =
        Fintype.card (LRVertex (sporadicDeg24 i)) := Fintype.card_congr e.toEquiv
    fin_cases i
    all_goals first
      | (exfalso; dsimp at hi; omega)
      | (revert hcard; decide)
      | (have htri : HasLowDegTri44 (sporadicDeg24 16).toGraph 2 := by decide
         have htri' := htri.of_iso e
         exact (by decide : ¬ HasLowDegTri44 (sporadicDeg24 5).toGraph 2) htri')
      | (have htri : HasLowDegTri44 (sporadicDeg24 16).toGraph 2 := by decide
         have htri' := htri.of_iso e
         exact (by decide : ¬ HasLowDegTri44 (sporadicDeg24 14).toGraph 2) htri')
      | (have hd2 := card_deg_eq_of_iso e 2
         revert hd2; decide)
  · have hcard : Fintype.card (LRVertex (sporadicDeg34 15)) =
        Fintype.card (LRVertex (sporadicDeg34 i)) := Fintype.card_congr e.toEquiv
    fin_cases i
    all_goals first
      | (exfalso; dsimp at hi; omega)
      | (revert hcard; decide)
      | (have htri : HasLowDegTri44 (sporadicDeg34 15).toGraph 3 := by decide
         have htri' := htri.of_iso e
         exact (by decide : ¬ HasLowDegTri44 (sporadicDeg34 3).toGraph 3) htri')
  · have hcard : Fintype.card (LRVertex (sporadicDeg34 15)) = Fintype.card (LRVertex T) :=
      Fintype.card_congr e.toEquiv
    have h16 : Fintype.card (LRVertex (sporadicDeg34 15)) = 16 := by decide
    rw [h16, T.card_vertex] at hcard
    rcases hinf with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
      (simp only [table1Col1_eq_mk, table1Col2_eq_mk, table2Col1_eq_mk, table2Col2_eq_mk,
        table3Col1_eq_mk, table3Col2_eq_mk, mkLRTemplate_nP, mkLRTemplate_nS] at hcard; omega)

end Papers.arxiv_2510_20802
