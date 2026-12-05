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

public import Papers.arxiv_2510_20802.MaxDegreeFourL34A

/-!
# Section 5 Case `d = ℓ + 3`, `0 < ℓ + t` (`MaxDegreeFourL34D3`)

Proves the `d = ℓ + 3, 0 < ℓ + t` case of **Lemma 5.15** (`main.tex:1491-1576`) under standard
Lean axioms: `StandardEndData.lem_l34_d3_pos` applies `terminal_of_one_chain` at
`j = j₀ - 1, m₀ = 0, A_j = U₀` to yield `evenLR23_3`, `oddLR23_3_base`, `oddLR23_3`,
`table3Col2`, and `table3Col1`.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section L34D3

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

private lemma StandardEndData.l34_d3_t1_arith (hd3 : E.d = T.ell + 3) (hb1 : T.b = T.a + 1)
    (ht1 : E.t = 1) :
    let l := E.lp
    2 ≤ T.a ∧ T.a < T.b ∧ T.b < T.nP ∧ E.lp = T.ell ∧ E.c = E.d + E.t ∧
      T.a = E.d + T.ell + E.t ∧ T.b + T.ell = T.nP - 1 ∧
      T.nP = 3 * l + 6 ∧ T.a = 2 * l + 4 ∧ T.b = 2 * l + 5 ∧
      E.d - 1 = l + 2 ∧ E.c - 1 = l + 3 ∧ E.c = l + 4 ∧ T.nP - 1 = 3 * l + 5 := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, _, _, _, _, _⟩ := E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  refine ⟨ha2, hab, hb, hlp_eq, hc_eq, ha_eq, hbl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

include hmax in
private lemma StandardEndData.l34_d3_t1_deg4_true (hd3 : E.d = T.ell + 3) (hb1 : T.b = T.a + 1)
    (hlp1 : 1 ≤ E.lp) (ht1 : E.t = 1) {sq : Fin T.nS} (hsq : E.singQ = some sq)
    (hnS1 : T.nS = 1) (hi0 : T.intr 0 = false) (hi1 : T.intr 1 = true)
    (hi2 : T.intr 2 = true) (hia : T.intr T.a = false) (hib : T.intr T.b = false)
    (hmid : ∀ h, 1 ≤ h → h < E.lp →
      T.intr (E.d - 1 - h) = true ∧ T.intr (E.c + h) = true ∧ T.intr (T.nP - 1 - h) = true ∧
      T.k22Count (E.d - 1 - h) = 0 ∧ T.k22Count (E.c + h) = 0 ∧
      T.k22Count (T.nP - 1 - h) = 0 ∧
      T.spCount (E.d - 1 - h) = 0 ∧ T.spCount (E.c + h) = 0 ∧
      T.spCount (T.nP - 1 - h) = 0)
    (hkc_zero : ∀ i < 3 * E.lp + 6, i ≠ E.lp + 3 → i ≠ 3 * E.lp + 5 → T.k22Count i = 0)
    (hic : T.intr E.c = !T.sp sq E.c) (hid1 : T.intr (E.d - 1) = !T.sp sq E.c)
    (hin : T.intr (T.nP - 1) = !T.sp sq E.c) (hsp_c : T.sp sq (E.lp + 4) = true) :
    IsClassifiedMax4 T.toGraph := by
  let l := E.lp
  obtain ⟨ha2, hab, hb, hlp_eq, hc_eq, ha_eq, hbl, hN, ha_l, hb_l, hd1_l, hc1_l, hc_l, hnP_l⟩ :=
    E.l34_d3_t1_arith hd3 hb1 ht1
  have hspec := E.ht1_spec sq hsq
  have hsp_d1 : T.sp sq (l + 2) = true := by
    have h := hspec.2.2.2.2.2.2.1; rw [hd1_l, hc_l] at h; exact h.trans hsp_c
  obtain ⟨_, hsp_sq_o, _⟩ :=
    hT.sing_full_of_two_pairs hmax (by omega : l + 2 ≠ l + 4) hsp_d1 hsp_c
  have hk_t : T.k22 (l + 3) (3 * l + 5) = true := by
    have h := hspec.2.2.2.2.1; rw [hc1_l, hnP_l, hc_l] at h; exact h.trans hsp_c
  have hi_c1 : T.intr (l + 3) = false :=
    (hT.interior_of_k22_eq_true hmax (by omega) (by omega) hk_t).1
  let k := l - 1
  have hl_eq : k + 1 = l := by dsimp [k, l]; omega
  refine IsClassifiedMax4.of_infinite34 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))))) ?_
  simp only [table3Col1_eq_mk]; rw [hl_eq]
  exact T.iso_mkLRTemplate hN ha_l hb_l (finCongr hnS1)
    (fun i hi ↦ by
      simp only [List.mem_append, List.mem_range'_1]
      by_cases h0 : i = 0
      · subst h0; rw [hi0]; symm; rw [decide_eq_false_iff_not]; omega
      · by_cases hsf : i = l + 2 ∨ i = l + 3 ∨ i = l + 4 ∨ i = 2 * l + 4 ∨
            i = 2 * l + 5 ∨ i = 3 * l + 5
        · have hif : T.intr i = false := by
            rcases hsf with rfl | rfl | rfl | rfl | rfl | rfl
            · rw [← hd1_l, hid1, hc_l, hsp_c]; rfl
            · exact hi_c1
            · rw [← hc_l, hic, hc_l, hsp_c]; rfl
            · rw [← ha_l]; exact hia
            · rw [← hb_l]; exact hib
            · rw [← hnP_l, hin, hc_l, hsp_c]; rfl
          rw [hif]; symm; rw [decide_eq_false_iff_not]; omega
        · have hit : T.intr i = true := by
            by_cases h1 : i = 1
            · exact h1 ▸ hi1
            · by_cases h2 : i = 2
              · exact h2 ▸ hi2
              · by_cases h3 : i < E.d - 1
                · have hm := (hmid (E.d - 1 - i) (by omega) (by omega)).1
                  rw [show E.d - 1 - (E.d - 1 - i) = i by omega] at hm; exact hm
                · by_cases h4 : i < T.a
                  · have hm := (hmid (i - E.c) (by omega) (by omega)).2.1
                    rw [show E.c + (i - E.c) = i by omega] at hm; exact hm
                  · have hm := (hmid (T.nP - 1 - i) (by omega) (by omega)).2.2.1
                    rw [show T.nP - 1 - (T.nP - 1 - i) = i by omega] at hm; exact hm
          rw [hit]; symm; rw [decide_eq_true_iff]; omega)
    (fun i hi j hj _ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      by_cases he : (i = l + 3 ∧ j = 3 * l + 5) ∨ (i = 3 * l + 5 ∧ j = l + 3)
      · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hk_t]; symm; rw [decide_eq_true_iff]; left; exact ⟨rfl, rfl⟩
        · rw [(T.k22_symm _ _).trans hk_t]; symm; rw [decide_eq_true_iff]; right; exact ⟨rfl, rfl⟩
      · have hkf : T.k22 i j = false := by
          by_cases h1 : i ≠ l + 3 ∧ i ≠ 3 * l + 5
          · exact (T.k22Count_eq_zero_iff i).1 (hkc_zero i hi h1.1 h1.2) j
          · by_cases h2 : j ≠ l + 3 ∧ j ≠ 3 * l + 5
            · exact (T.k22_symm i j).trans ((T.k22Count_eq_zero_iff j).1
                (hkc_zero j hj h2.1 h2.2) i)
            · rcases (by omega : i = l + 3 ∧ j = l + 3 ∨
                i = 3 * l + 5 ∧ j = 3 * l + 5) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                exact T.k22_clean _ _ (Or.inl ⟨by omega, by omega⟩)
        rw [hkf]; symm; rw [decide_eq_false_iff_not]; omega)
    (fun s i hi ↦ by
      have hs : s = sq := Fin.ext (by have := s.2; have := sq.2; omega); subst hs
      have h0 : ((finCongr hnS1) s).1 = 0 := by have := ((finCongr hnS1) s).2; omega
      simp only [h0, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, true_and]
      by_cases h1 : i = l + 2
      · rw [h1, hsp_d1]; simp
      · by_cases h2 : i = l + 4
        · rw [h2, hsp_c]; simp
        · rw [hsp_sq_o i h1 h2]; symm; rw [decide_eq_false_iff_not]; omega)
    (fun s₁ s₂ hne ↦ by exfalso; exact hne (Fin.ext (by have := s₁.2; have := s₂.2; omega)))

private lemma StandardEndData.l34_d3_t1_deg4_false (hd3 : E.d = T.ell + 3) (hb1 : T.b = T.a + 1)
    (ht1 : E.t = 1) {sq : Fin T.nS} (hsq : E.singQ = some sq)
    (hnS1 : T.nS = 1) (hi0 : T.intr 0 = false) (hi1 : T.intr 1 = true)
    (hi2 : T.intr 2 = true) (hia : T.intr T.a = false) (hib : T.intr T.b = false)
    (hmid : ∀ h, 1 ≤ h → h < E.lp →
      T.intr (E.d - 1 - h) = true ∧ T.intr (E.c + h) = true ∧ T.intr (T.nP - 1 - h) = true ∧
      T.k22Count (E.d - 1 - h) = 0 ∧ T.k22Count (E.c + h) = 0 ∧
      T.k22Count (T.nP - 1 - h) = 0 ∧
      T.spCount (E.d - 1 - h) = 0 ∧ T.spCount (E.c + h) = 0 ∧
      T.spCount (T.nP - 1 - h) = 0)
    (hsp_nonbot : ∀ i < 3 * E.lp + 6,
      i ≠ E.lp + 2 → i ≠ E.lp + 3 → i ≠ E.lp + 4 → i ≠ 3 * E.lp + 5 → T.sp sq i = false)
    (hkc_zero : ∀ i < 3 * E.lp + 6, i ≠ E.lp + 3 → i ≠ 3 * E.lp + 5 → T.k22Count i = 0)
    (hM1_4 : ∀ y ∈ T.pSet (E.c - 1) ∪ T.singSet sq, T.toGraph.degree y = 4)
    (hbot : 0 < E.lp → T.intr E.c = !T.sp sq E.c ∧ T.intr (E.d - 1) = !T.sp sq E.c ∧
      T.intr (T.nP - 1) = !T.sp sq E.c)
    (hsp_c : T.sp sq (E.lp + 4) = false) :
    IsClassifiedMax4 T.toGraph := by
  let l := E.lp
  obtain ⟨ha2, hab, hb, hlp_eq, hc_eq, ha_eq, hbl, hN, ha_l, hb_l, hd1_l, hc1_l, hc_l, hnP_l⟩ :=
    E.l34_d3_t1_arith hd3 hb1 ht1
  have hspec := E.ht1_spec sq hsq
  have hsp_d1_f : T.sp sq (l + 2) = false := by
    have h := hspec.2.2.2.2.2.2.1; rw [hd1_l, hc_l] at h; exact h.trans hsp_c
  have hsp_nP_t : T.sp sq (3 * l + 5) = true := by
    have h := hspec.2.2.2.2.2.1; rw [hnP_l, hc_l] at h; rw [h, hsp_c]; rfl
  have hss_sq0 : T.singSingCount sq = 0 := by
    simp only [LRTemplate.singSingCount_eq_card]; rw [card_eq_zero, filter_eq_empty_iff]
    intro s' _; have : s' = sq := Fin.ext (by have := s'.2; have := sq.2; omega)
    subst this; simp [T.singEdge_irrefl]
  have hsp_c1_t : T.sp sq (l + 3) = true := by
    cases b : T.sp sq (l + 3)
    · exfalso
      have hspc1 : T.singPairCount sq = 1 := by
        have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {3 * l + 5} :=
          eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_range.2 (by omega), hsp_nP_t⟩,
            fun i hi ↦ by
              by_contra h5
              have hti := (mem_filter.1 hi).2
              by_cases h1 : i = l + 2
              · rw [h1, hsp_d1_f] at hti; cases hti
              · by_cases h2 : i = l + 3
                · rw [h2, b] at hti; cases hti
                · by_cases h3 : i = l + 4
                  · rw [h3, hsp_c] at hti; cases hti
                  · rw [hsp_nonbot i (by have := mem_range.1 (mem_filter.1 hi).1; omega)
                      h1 h2 h3 h5] at hti; cases hti⟩
        simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
      have := T.degree_sing_eq ha2 hab sq
      have := hM1_4 (.inr sq) (mem_union_right _ (mem_singleton_self _)); omega
    · rfl
  have hk_all : ∀ i < 3 * l + 6, ∀ j < 3 * l + 6, T.k22 i j = false := fun i hi j hj ↦ by
    by_cases h1 : i ≠ l + 3 ∧ i ≠ 3 * l + 5
    · exact (T.k22Count_eq_zero_iff i).1 (hkc_zero i hi h1.1 h1.2) j
    · by_cases h2 : j ≠ l + 3 ∧ j ≠ 3 * l + 5
      · exact (T.k22_symm i j).trans ((T.k22Count_eq_zero_iff j).1
          (hkc_zero j hj h2.1 h2.2) i)
      · have hk_f : T.k22 (l + 3) (3 * l + 5) = false := by
          have h := hspec.2.2.2.2.1; rw [hc1_l, hnP_l, hc_l] at h; exact h.trans hsp_c
        rcases (by omega : (i = l + 3 ∧ j = l + 3) ∨ (i = 3 * l + 5 ∧ j = 3 * l + 5) ∨
            (i = l + 3 ∧ j = 3 * l + 5) ∨ (i = 3 * l + 5 ∧ j = l + 3)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact T.k22_clean _ _ (Or.inl ⟨by omega, by omega⟩)
        · exact T.k22_clean _ _ (Or.inl ⟨by omega, by omega⟩)
        · exact hk_f
        · exact (T.k22_symm _ _).trans hk_f
  have hspc_c1_1 : T.spCount (l + 3) = 1 := by
    have f : univ.filter (fun s : Fin T.nS ↦ T.sp s (l + 3)) = {sq} :=
      eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp_c1_t⟩,
        fun s _ ↦ Fin.ext (by have := s.2; have := sq.2; omega)⟩
    simp only [LRTemplate.spCount_eq_card]; rw [f, card_singleton]
  have hi_c1 : T.intr (l + 3) = true := by
    obtain ⟨xc, hxc⟩ := T.pSet_nonempty (m := l + 3) (by omega)
    have hdc := (hM1_4 xc (mem_union_left _ (hc1_l.symm ▸ hxc))).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hxc)
    simp only [LRTemplate.pairDegVal_eq_sum] at hdc
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show l + 3 + 1 < T.nP by omega, ↓reduceIte,
      show l + 3 ≠ T.a by omega, show l + 3 ≠ T.b by omega, or_self, hspc_c1_1,
      (T.k22Count_eq_zero_iff (l + 3)).2 (fun j ↦ by
        by_cases hj : j < 3 * l + 6
        · exact hk_all (l + 3) (by omega) j hj
        · simp [LRTemplate.k22_eq_dite, show ¬ (j < T.nP) by omega])] at hdc
    cases b : T.intr (l + 3)
    · simp only [b, Bool.toNat_false] at hdc; omega
    · rfl
  refine IsClassifiedMax4.of_infinite34 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩))))) ?_
  simp only [table3Col2_eq_mk]
  exact T.iso_mkLRTemplate hN ha_l hb_l (finCongr hnS1)
    (fun i hi ↦ by
      simp only [List.mem_append, List.mem_range'_1]
      by_cases h0 : i = 0
      · subst h0; rw [hi0]; symm; rw [decide_eq_false_iff_not]; omega
      · by_cases hX : i = 2 * l + 4 ∨ i = 2 * l + 5
        · rcases hX with rfl | rfl
          · rw [← ha_l, hia]; symm; rw [decide_eq_false_iff_not]; omega
          · rw [← hb_l, hib]; symm; rw [decide_eq_false_iff_not]; omega
        · have hit : T.intr i = true := by
            by_cases h1 : i = 1
            · exact h1 ▸ hi1
            · by_cases h2 : i = 2
              · exact h2 ▸ hi2
              · by_cases hc1' : i = l + 3
                · exact hc1' ▸ hi_c1
                · have hl_pos : 0 < E.lp := by dsimp [l] at *; omega
                  obtain ⟨hic, hid1, hin⟩ := hbot hl_pos
                  by_cases hd1' : i = E.d - 1
                  · rw [hd1', hid1, hc_l, hsp_c]; rfl
                  · by_cases hc' : i = E.c
                    · rw [hc', hic, hc_l, hsp_c]; rfl
                    · by_cases hn' : i = T.nP - 1
                      · rw [hn', hin, hc_l, hsp_c]; rfl
                      · by_cases h3 : i < E.d - 1
                        · have hm := (hmid (E.d - 1 - i) (by omega) (by omega)).1
                          rw [show E.d - 1 - (E.d - 1 - i) = i by omega] at hm; exact hm
                        · by_cases h4 : i < T.a
                          · have hm := (hmid (i - E.c) (by omega) (by omega)).2.1
                            rw [show E.c + (i - E.c) = i by omega] at hm; exact hm
                          · have hm := (hmid (T.nP - 1 - i) (by omega) (by omega)).2.2.1
                            rw [show T.nP - 1 - (T.nP - 1 - i) = i by omega] at hm; exact hm
          rw [hit]; symm; rw [decide_eq_true_iff]; omega)
    (fun i hi j hj _ ↦ by simpa using hk_all i hi j hj)
    (fun s i hi ↦ by
      have hs : s = sq := Fin.ext (by have := s.2; have := sq.2; omega); subst hs
      have h0 : ((finCongr hnS1) s).1 = 0 := by have := ((finCongr hnS1) s).2; omega
      simp only [h0, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, true_and]
      by_cases h1 : i = l + 3
      · rw [h1, hsp_c1_t]; simp
      · by_cases h5 : i = 3 * l + 5
        · rw [h5, hsp_nP_t]; simp
        · by_cases hd1' : i = l + 2
          · rw [hd1', hsp_d1_f]; symm; rw [decide_eq_false_iff_not]; omega
          · by_cases hc' : i = l + 4
            · rw [hc', hsp_c]; symm; rw [decide_eq_false_iff_not]; omega
            · rw [hsp_nonbot i hi hd1' h1 hc' h5]; symm; rw [decide_eq_false_iff_not]; omega)
    (fun s₁ s₂ hne ↦ by exfalso; exact hne (Fin.ext (by have := s₁.2; have := s₂.2; omega)))

include hmax in
private lemma StandardEndData.l34_d3_t0_even (hd3 : E.d = T.ell + 3) (hb1 : T.b = T.a + 1)
    (ht0 : E.t = 0) (hlp_pos : 0 < E.lp) (hnS0 : T.nS = 0)
    (hi0 : T.intr 0 = false) (hi1_raw : T.intr 1 = true) (hi2 : T.intr 2 = true)
    (hia : T.intr T.a = false) (hib : T.intr T.b = false)
    (hkc1_raw : T.k22Count 1 = 0) (hkc2 : T.k22Count 2 = 0)
    (hkca : T.k22Count T.a = 0) (hkcb : T.k22Count T.b = 0)
    (hic1 : T.intr (E.c - 1) = false) (hic : T.intr E.c = false)
    (hin : T.intr (T.nP - 1) = true)
    (hkc_c1 : T.k22Count (E.c - 1) = 0) (hkc_c : T.k22Count E.c = 0)
    (hkc_n : T.k22Count (T.nP - 1) = 0)
    (hmid : ∀ h, 1 ≤ h → h < E.lp →
      T.intr (E.d - 1 - h) = true ∧ T.intr (E.c + h) = true ∧ T.intr (T.nP - 1 - h) = true ∧
      T.k22Count (E.d - 1 - h) = 0 ∧ T.k22Count (E.c + h) = 0 ∧
      T.k22Count (T.nP - 1 - h) = 0 ∧
      T.spCount (E.d - 1 - h) = 0 ∧ T.spCount (E.c + h) = 0 ∧
      T.spCount (T.nP - 1 - h) = 0) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, _, _, _, _, _⟩ := E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let k := E.lp - 1
  have hN : T.nP = 3 * k + 8 := by dsimp [k]; omega
  have ha_k : T.a = 2 * k + 5 := by dsimp [k]; omega
  have hb_k : T.b = 2 * k + 6 := by dsimp [k]; omega
  refine IsClassifiedMax4.of_even23 (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))) ?_
  refine T.iso_evenString_of_spec (evenLR23_3_wordSpec k) hN hnS0 ha_k hb_k (fun i hi ↦ ?_)
    (fun i hi j _ ↦ ?_)
  · simp only [evenLR23_3_sym_eq_ite]
    split_ifs with h0 h0s hX
    · subst h0; exact hi0
    · rcases h0s with rfl | rfl | rfl
      · rw [show LRSymbol.internalAt .d0 (k + 3) (3 * k + 8) = false by
            simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false_iff_not]; omega,
          show k + 3 = E.c - 1 by dsimp [k]; omega]; exact hic1
      · rw [show LRSymbol.internalAt .d0 (k + 4) (3 * k + 8) = false by
            simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false_iff_not]; omega,
          show k + 4 = E.c by dsimp [k]; omega]; exact hic
      · rw [show LRSymbol.internalAt .d0 (3 * k + 7) (3 * k + 8) = true by
            simp only [LRSymbol.internalAt_eq_cases]; rfl,
          show 3 * k + 7 = T.nP - 1 by omega]; exact hin
    · rcases hX with rfl | rfl
      · rw [show LRSymbol.internalAt .X (2 * k + 5) (3 * k + 8) = false by
            simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false_iff_not]; omega,
              ← ha_k]; exact hia
      · rw [show LRSymbol.internalAt .X (2 * k + 6) (3 * k + 8) = false by
            simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false_iff_not]; omega,
              ← hb_k]; exact hib
    · change T.intr i = true
      by_cases h1 : i = 1
      · exact h1 ▸ hi1_raw
      · by_cases h2 : i = 2
        · exact h2 ▸ hi2
        · by_cases h3 : i < E.d - 1
          · have hm := (hmid (E.d - 1 - i) (by omega) (by omega)).1
            rw [show E.d - 1 - (E.d - 1 - i) = i by omega] at hm; exact hm
          · by_cases h4 : i < T.a
            · have hm := (hmid (i - E.c) (by omega) (by omega)).2.1
              rw [show E.c + (i - E.c) = i by omega] at hm; exact hm
            · have hm := (hmid (T.nP - 1 - i) (by omega) (by omega)).2.2.1
              rw [show T.nP - 1 - (T.nP - 1 - i) = i by omega] at hm; exact hm
  · have hkci : T.k22Count i = 0 := by
      by_cases h0 : i = 0
      · exact h0 ▸ (T.k22Count_eq_zero_iff 0).2 fun m ↦ (hT.k22_zero_at_zero hmax m).1
      · by_cases h1 : i = 1
        · exact h1 ▸ hkc1_raw
        · by_cases h2 : i = 2
          · exact h2 ▸ hkc2
          · by_cases ha' : i = T.a
            · exact ha' ▸ hkca
            · by_cases hb' : i = T.b
              · exact hb' ▸ hkcb
              · by_cases hc1' : i = E.c - 1
                · exact hc1' ▸ hkc_c1
                · by_cases hc' : i = E.c
                  · exact hc' ▸ hkc_c
                  · by_cases hn' : i = T.nP - 1
                    · exact hn' ▸ hkc_n
                    · by_cases h3 : i < E.d - 1
                      · have hm := (hmid (E.d - 1 - i) (by omega) (by omega)).2.2.2.1
                        rw [show E.d - 1 - (E.d - 1 - i) = i by omega] at hm; exact hm
                      · by_cases h4 : i < T.a
                        · have hm := (hmid (i - E.c) (by omega) (by omega)).2.2.2.2.1
                          rw [show E.c + (i - E.c) = i by omega] at hm; exact hm
                        · have hm := (hmid (T.nP - 1 - i) (by omega) (by omega)).2.2.2.2.2.1
                          rw [show T.nP - 1 - (T.nP - 1 - i) = i by omega] at hm; exact hm
    exact (T.k22Count_eq_zero_iff i).1 hkci j

private lemma StandardEndData.l34_d3_t1_deg2 (hd3 : E.d = T.ell + 3) (hb1 : T.b = T.a + 1)
    (ht1 : E.t = 1) {sq : Fin T.nS} (hsq : E.singQ = some sq) (hnS1 : T.nS = 1)
    (hi0 : T.intr 0 = false) (hi1_raw : T.intr 1 = true) (hi2 : T.intr 2 = true)
    (hia : T.intr T.a = false) (hib : T.intr T.b = false)
    (hspc0 : T.spCount 0 = 0) (hspc1_raw : T.spCount 1 = 0)
    (hmid : ∀ h, 1 ≤ h → h < E.lp →
      T.intr (E.d - 1 - h) = true ∧ T.intr (E.c + h) = true ∧ T.intr (T.nP - 1 - h) = true ∧
      T.k22Count (E.d - 1 - h) = 0 ∧ T.k22Count (E.c + h) = 0 ∧
      T.k22Count (T.nP - 1 - h) = 0 ∧
      T.spCount (E.d - 1 - h) = 0 ∧ T.spCount (E.c + h) = 0 ∧
      T.spCount (T.nP - 1 - h) = 0)
    (hsp_nonbot : ∀ i < 3 * E.lp + 6,
      i ≠ E.lp + 2 → i ≠ E.lp + 3 → i ≠ E.lp + 4 → i ≠ 3 * E.lp + 5 → T.sp sq i = false)
    (hkc_zero : ∀ i < 3 * E.lp + 6, i ≠ E.lp + 3 → i ≠ 3 * E.lp + 5 → T.k22Count i = 0)
    (hM1_2 : ∀ y ∈ T.pSet (E.c - 1) ∪ T.singSet sq, T.toGraph.degree y = 2)
    (hbot : 0 < E.lp → T.intr E.c = !T.sp sq E.c ∧ T.intr (E.d - 1) = !T.sp sq E.c ∧
      T.intr (T.nP - 1) = !T.sp sq E.c) :
    IsClassifiedMax4 T.toGraph := by
  let l := E.lp
  obtain ⟨ha2, hab, hb, hlp_eq, hc_eq, ha_eq, hbl, hN, ha_l, hb_l, _, _, _, _⟩ :=
    E.l34_d3_t1_arith hd3 hb1 ht1
  have hspec := E.ht1_spec sq hsq
  have hsp_c_f : T.sp sq E.c = false := by
    cases b : T.sp sq E.c
    · rfl
    · exfalso
      have h4 := (classDeg_eq_some_iff.1 hspec.2.2.2.2.2.2.2.2.2.1).2 (.inr sq)
        (mem_union_right _ (mem_singleton_self _))
      rw [b] at h4; simp only [Bool.toNat_true] at h4
      have hle := degInto_le_degree (G := T.toGraph) (T.c6 E.d E.c 0) (.inr sq)
      have hd2 := hM1_2 (.inr sq) (mem_union_right _ (mem_singleton_self _))
      clear * - h4 hle hd2; omega
  have hsp_nP_t : T.sp sq (3 * l + 5) = true := by
    have h := hspec.2.2.2.2.2.1; rw [show T.nP - 1 = 3 * l + 5 by omega, hsp_c_f] at h; exact h
  have hsp_d1_f : T.sp sq (l + 2) = false := by
    have h := hspec.2.2.2.2.2.2.1; rw [show E.d - 1 = l + 2 by omega] at h
    exact h.trans hsp_c_f
  have hsp_c1_f : T.sp sq (l + 3) = false := by
    cases b : T.sp sq (l + 3)
    · rfl
    · exfalso
      have hsub : ({l + 3, 3 * l + 5} : Finset ℕ) ⊆ (range T.nP).filter (fun i ↦ T.sp sq i) := by
        intro i hi; rcases mem_insert.1 hi with rfl | hi'
        · exact mem_filter.2 ⟨mem_range.2 (by omega), b⟩
        · rw [mem_singleton.1 hi']; exact mem_filter.2 ⟨mem_range.2 (by omega), hsp_nP_t⟩
      have hle := card_le_card hsub; rw [card_pair (by omega)] at hle
      have hd := T.degree_sing_eq ha2 hab sq
      have := hM1_2 (.inr sq) (mem_union_right _ (mem_singleton_self _))
      simp only [LRTemplate.singPairCount_eq_card] at hd; omega
  have hk_all : ∀ i < 3 * l + 6, ∀ j < 3 * l + 6, T.k22 i j = false := fun i hi j hj ↦ by
    by_cases h1 : i ≠ l + 3 ∧ i ≠ 3 * l + 5
    · exact (T.k22Count_eq_zero_iff i).1 (hkc_zero i hi h1.1 h1.2) j
    · by_cases h2 : j ≠ l + 3 ∧ j ≠ 3 * l + 5
      · exact (T.k22_symm i j).trans ((T.k22Count_eq_zero_iff j).1
          (hkc_zero j hj h2.1 h2.2) i)
      · have hkf : T.k22 (l + 3) (3 * l + 5) = false := by
          have h := hspec.2.2.2.2.1
          rw [show E.c - 1 = l + 3 by omega, show T.nP - 1 = 3 * l + 5 by omega] at h
          exact h.trans hsp_c_f
        rcases (by omega : (i = l + 3 ∧ j = l + 3) ∨ (i = 3 * l + 5 ∧ j = 3 * l + 5) ∨
            (i = l + 3 ∧ j = 3 * l + 5) ∨ (i = 3 * l + 5 ∧ j = l + 3)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact T.k22_clean _ _ (Or.inl ⟨by omega, by omega⟩)
        · exact T.k22_clean _ _ (Or.inl ⟨by omega, by omega⟩)
        · exact hkf
        · exact (T.k22_symm _ _).trans hkf
  have hi_c1 : T.intr (l + 3) = false := by
    obtain ⟨xc, hxc⟩ := T.pSet_nonempty (m := l + 3) (by omega)
    have hd := (hM1_2 xc (mem_union_left _ ((show E.c - 1 = l + 3 by omega) ▸ hxc))).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hxc)
    simp only [LRTemplate.pairDegVal_eq_sum] at hd
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show l + 3 + 1 < T.nP by omega, ↓reduceIte] at hd
    cases b : T.intr (l + 3)
    · rfl
    · simp only [b, Bool.toNat_true] at hd; omega
  by_cases hl0 : l = 0
  · have hN6 : T.nP = 6 := by omega
    have ha4 : T.a = 4 := by omega
    have hb5 : T.b = 5 := by omega
    refine IsClassifiedMax4.of_odd23 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) ?_
    exact ⟨T.isoOfOneSing (by rw [hN6]; decide) hnS1
      (by decide) (by rw [ha4]; decide) (by rw [hb5]; decide)
      (fun i hi ↦ by
        have hi6 : i < 6 := hN6 ▸ hi
        rcases (by clear * - hi6; omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hi0]; rfl
        · rw [hi1_raw]; rfl
        · rw [hi2]; rfl
        · rw [show T.intr 3 = false by rw [show (3 : ℕ) = l + 3 by omega]; exact hi_c1]; rfl
        · rw [show T.intr 4 = false by rw [← ha4]; exact hia]; rfl
        · rw [show T.intr 5 = false by rw [← hb5]; exact hib]; rfl)
      (fun i hi j hj ↦ by
        rw [hk_all i (by omega) j (by omega)]
        simp only [LRTemplate.k22_eq_dite]; split_ifs <;> rfl)
      (fun i hi ↦ by
        have hi6 : i < 6 := hN6 ▸ hi
        have hs0 : (⟨0, by omega⟩ : Fin T.nS) = sq := Fin.ext (by have := sq.2; omega)
        rw [hs0]
        rcases (by clear * - hi6; omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl
        · rw [(T.spCount_eq_zero_iff 0).1 hspc0 sq]; rfl
        · rw [(T.spCount_eq_zero_iff 1).1 hspc1_raw sq]; rfl
        · rw [show T.sp sq 2 = false by rw [show (2 : ℕ) = l + 2 by omega]; exact hsp_d1_f]; rfl
        · rw [show T.sp sq 3 = false by rw [show (3 : ℕ) = l + 3 by omega]; exact hsp_c1_f]; rfl
        · rw [show T.sp sq 4 = false by rw [show (4 : ℕ) = E.c by omega]; exact hsp_c_f]; rfl
        · rw [show T.sp sq 5 = true by
            rw [show (5 : ℕ) = 3 * l + 5 by omega]; exact hsp_nP_t]; rfl)⟩
  · let k := l - 1
    have hl_eq : k + 1 = l := by dsimp [k, l]; omega
    have hN_k : T.nP = 3 * k + 9 := by omega
    have ha_k : T.a = 2 * k + 6 := by omega
    have hb_k : T.b = 2 * k + 7 := by omega
    obtain ⟨hic, hid1, hin⟩ := hbot (by dsimp [l] at *; omega)
    refine IsClassifiedMax4.of_odd23 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))))) ?_
    refine T.iso_oddString_of_spec (oddLR23_3_wordSpec k) hN_k hnS1 ha_k hb_k (fun i hi ↦ ?_)
      (fun i hi j hj ↦ hk_all i (by omega) j (by omega)) (fun s i hi ↦ ?_)
    · simp only [oddLR23_3_sym_eq_ite]
      split_ifs with h0 hc1 hX h5
      · subst h0; exact hi0
      · subst hc1
        rw [show LRSymbol.internalAt .d0 (k + 4) (3 * k + 9) = false by
            simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false_iff_not]; omega,
          show k + 4 = l + 3 by omega]; exact hi_c1
      · rcases hX with rfl | rfl
        · rw [show LRSymbol.internalAt .X (2 * k + 6) (3 * k + 9) = false by
              simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false_iff_not]; omega, ← ha_k]
          exact hia
        · rw [show LRSymbol.internalAt .X (2 * k + 7) (3 * k + 9) = false by
              simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false_iff_not]; omega, ← hb_k]
          exact hib
      · subst h5
        rw [show LRSymbol.internalAt .d1_2 (3 * k + 8) (3 * k + 9) = true by
            simp only [LRSymbol.internalAt_eq_cases]; rfl,
          show 3 * k + 8 = T.nP - 1 by omega, hin, hsp_c_f]; rfl
      · change T.intr i = true
        by_cases h1 : i = 1
        · exact h1 ▸ hi1_raw
        · by_cases h2 : i = 2
          · exact h2 ▸ hi2
          · by_cases hd1' : i = E.d - 1
            · rw [hd1', hid1, hsp_c_f]; rfl
            · by_cases hc' : i = E.c
              · rw [hc', hic, hsp_c_f]; rfl
              · by_cases h3 : i < E.d - 1
                · have hm := (hmid (E.d - 1 - i) (by omega) (by omega)).1
                  rw [show E.d - 1 - (E.d - 1 - i) = i by omega] at hm; exact hm
                · by_cases h4 : i < T.a
                  · have hm := (hmid (i - E.c) (by omega) (by omega)).2.1
                    rw [show E.c + (i - E.c) = i by omega] at hm; exact hm
                  · have hm := (hmid (T.nP - 1 - i) (by omega) (by omega)).2.2.1
                    rw [show T.nP - 1 - (T.nP - 1 - i) = i by omega] at hm; exact hm
    · have hs : s = sq := Fin.ext (by have := s.2; have := sq.2; omega); subst hs
      by_cases h5 : i = 3 * k + 8
      · rw [h5, show 3 * k + 8 = 3 * l + 5 by omega, hsp_nP_t]; simp
      · by_cases hd1' : i = l + 2
        · rw [hd1', hsp_d1_f]; symm; rw [decide_eq_false_iff_not]; omega
        · by_cases hc1' : i = l + 3
          · rw [hc1', hsp_c1_f]; symm; rw [decide_eq_false_iff_not]; omega
          · by_cases hc' : i = l + 4
            · rw [hc', show l + 4 = E.c by dsimp [l]; omega, hsp_c_f]
              symm; rw [decide_eq_false_iff_not]; omega
            · rw [hsp_nonbot i (by omega) hd1' hc1' hc' (by omega)]
              symm; rw [decide_eq_false_iff_not]; omega

include hmax in
private lemma StandardEndData.l34_d3_t1 (hd3 : E.d = T.ell + 3) (hb1 : T.b = T.a + 1)
    (ht1 : E.t = 1) {sq : Fin T.nS} (hsq : E.singQ = some sq) (hnS1 : T.nS = 1)
    (hi0 : T.intr 0 = false) (hi1_raw : T.intr 1 = true) (hi2_k2 : T.intr 2 = true ∧
      T.k22Count 2 = 0 ∧ (0 < E.lp → T.spCount 2 = 0))
    (hia_sp_k : T.intr T.a = false ∧ T.spCount T.a = 0 ∧ T.k22Count T.a = 0)
    (hib_k : T.intr T.b = false ∧ T.k22Count T.b = 0)
    (hspc0 : T.spCount 0 = 0) (hspc1_raw : T.spCount 1 = 0) (hkc1_raw : T.k22Count 1 = 0)
    (hdeg_b3 : ∀ x ∈ T.pSet T.b, T.toGraph.degree x = 3)
    (hmid : ∀ h, 1 ≤ h → h < E.lp →
      T.intr (E.d - 1 - h) = true ∧ T.intr (E.c + h) = true ∧ T.intr (T.nP - 1 - h) = true ∧
      T.k22Count (E.d - 1 - h) = 0 ∧ T.k22Count (E.c + h) = 0 ∧
      T.k22Count (T.nP - 1 - h) = 0 ∧
      T.spCount (E.d - 1 - h) = 0 ∧ T.spCount (E.c + h) = 0 ∧
      T.spCount (T.nP - 1 - h) = 0)
    (hM1_deg24 : (∀ y ∈ T.pSet (E.c - 1) ∪ T.singSet sq, T.toGraph.degree y = 2) ∨
      (∀ y ∈ T.pSet (E.c - 1) ∪ T.singSet sq, T.toGraph.degree y = 4))
    (hbot : 0 < E.lp →
      T.intr E.c = !T.sp sq E.c ∧ T.intr (E.d - 1) = !T.sp sq E.c ∧
      T.intr (T.nP - 1) = !T.sp sq E.c ∧
      T.k22Count (E.d - 1) = 0 ∧ T.k22Count E.c = 0 ∧
      T.k22Count (T.nP - 1) = (T.sp sq E.c).toNat ∧
      T.spCount (E.d - 1) = (T.sp sq E.c).toNat ∧ T.spCount E.c = (T.sp sq E.c).toNat ∧
      T.spCount (T.nP - 1) = (!T.sp sq E.c).toNat) :
    IsClassifiedMax4 T.toGraph := by
  let l := E.lp
  obtain ⟨ha2, hab, hb, hlp_eq, hc_eq, ha_eq, hbl, hN, ha_l, hb_l, _, _, _, _⟩ :=
    E.l34_d3_t1_arith hd3 hb1 ht1
  have hsp_nonbot : ∀ i < 3 * l + 6,
      i ≠ l + 2 → i ≠ l + 3 → i ≠ l + 4 → i ≠ 3 * l + 5 → T.sp sq i = false := by
    intro i hi h1 h2 h3 h4
    by_cases hi0' : i = 0
    · exact hi0' ▸ (T.spCount_eq_zero_iff 0).1 hspc0 sq
    · by_cases hi1' : i = 1
      · exact hi1' ▸ (T.spCount_eq_zero_iff 1).1 hspc1_raw sq
      · by_cases hi2' : i = 2
        · have hl_pos : 0 < E.lp := by dsimp [l] at *; omega
          exact hi2' ▸ (T.spCount_eq_zero_iff 2).1 (hi2_k2.2.2 hl_pos) sq
        · by_cases hia' : i = T.a
          · exact hia' ▸ (T.spCount_eq_zero_iff T.a).1 hia_sp_k.2.1 sq
          · by_cases hib' : i = T.b
            · have hl_pos : 0 < E.lp := by dsimp [l] at *; omega
              obtain ⟨xb, hxb⟩ := T.pSet_nonempty (m := T.b) (by omega)
              have hd := (hdeg_b3 xb hxb).symm.trans
                (T.degree_of_mem_pSet ha2 hab hb (by omega) hxb)
              simp only [LRTemplate.pairDegVal_eq_sum] at hd
              simp only [show 0 < T.b by omega, show T.b ≠ 0 by omega,
                show T.b + 1 < T.nP by omega, ↓reduceIte,
                or_true, hib_k.1, Bool.toNat_false, hib_k.2] at hd
              exact hib' ▸ (T.spCount_eq_zero_iff T.b).1 (by clear * - hd; omega) sq
            · by_cases h5 : i < E.d - 1
              · have hm := (hmid (E.d - 1 - i) (by omega) (by omega)).2.2.2.2.2.2.1
                rw [show E.d - 1 - (E.d - 1 - i) = i by omega] at hm
                exact (T.spCount_eq_zero_iff i).1 hm sq
              · by_cases h6 : i < T.a
                · have hm := (hmid (i - E.c) (by omega) (by omega)).2.2.2.2.2.2.2.1
                  rw [show E.c + (i - E.c) = i by omega] at hm
                  exact (T.spCount_eq_zero_iff i).1 hm sq
                · have hm := (hmid (T.nP - 1 - i) (by omega) (by omega)).2.2.2.2.2.2.2.2
                  rw [show T.nP - 1 - (T.nP - 1 - i) = i by omega] at hm
                  exact (T.spCount_eq_zero_iff i).1 hm sq
  have hkc_zero : ∀ i < 3 * l + 6, i ≠ l + 3 → i ≠ 3 * l + 5 → T.k22Count i = 0 := by
    intro i hi h1 h2
    by_cases hi0' : i = 0
    · exact hi0' ▸ (T.k22Count_eq_zero_iff 0).2 fun j ↦ (hT.k22_zero_at_zero hmax j).1
    · by_cases hi1' : i = 1
      · exact hi1' ▸ hkc1_raw
      · by_cases hi2' : i = 2
        · exact hi2' ▸ hi2_k2.2.1
        · by_cases hia' : i = T.a
          · exact hia' ▸ hia_sp_k.2.2
          · by_cases hib' : i = T.b
            · exact hib' ▸ hib_k.2
            · have hl_pos : 0 < E.lp := by dsimp [l] at *; omega
              obtain ⟨_, _, _, hkc_d1, hkc_c, _, _, _, _⟩ := hbot hl_pos
              by_cases hd1' : i = E.d - 1
              · exact hd1' ▸ hkc_d1
              · by_cases hc' : i = E.c
                · exact hc' ▸ hkc_c
                · by_cases h5 : i < E.d - 1
                  · have hm := (hmid (E.d - 1 - i) (by omega) (by omega)).2.2.2.1
                    rw [show E.d - 1 - (E.d - 1 - i) = i by omega] at hm; exact hm
                  · by_cases h6 : i < T.a
                    · have hm := (hmid (i - E.c) (by omega) (by omega)).2.2.2.2.1
                      rw [show E.c + (i - E.c) = i by omega] at hm; exact hm
                    · have hm := (hmid (T.nP - 1 - i) (by omega) (by omega)).2.2.2.2.2.1
                      rw [show T.nP - 1 - (T.nP - 1 - i) = i by omega] at hm; exact hm
  rcases hM1_deg24 with hM1_2 | hM1_4
  · exact E.l34_d3_t1_deg2 hd3 hb1 ht1 hsq hnS1 hi0 hi1_raw hi2_k2.1
      hia_sp_k.1 hib_k.1 hspc0 hspc1_raw hmid hsp_nonbot hkc_zero hM1_2
      (fun hp ↦ let h := hbot hp; ⟨h.1, h.2.1, h.2.2.1⟩)
  · cases hsp_c : T.sp sq (l + 4)
    · exact E.l34_d3_t1_deg4_false hd3 hb1 ht1 hsq hnS1 hi0 hi1_raw hi2_k2.1
        hia_sp_k.1 hib_k.1 hmid hsp_nonbot hkc_zero hM1_4
        (fun hp ↦ let h := hbot hp; ⟨h.1, h.2.1, h.2.2.1⟩) hsp_c
    · have hlp1 : 1 ≤ E.lp := by
        by_contra h0
        have hl0 : E.lp = 0 := by omega
        have hc_eq_a : E.c = T.a := by omega
        have hsp_sq_a : T.sp sq T.a = true := by
          rw [← hc_eq_a, show E.c = l + 4 by dsimp [l]; omega]; exact hsp_c
        have := (T.spCount_eq_zero_iff T.a).1 hia_sp_k.2.1 sq
        rw [hsp_sq_a] at this; cases this
      obtain ⟨hic, hid1, hin, _, _, _, _, _, _⟩ := hbot hlp1
      exact E.l34_d3_t1_deg4_true hmax hd3 hb1 hlp1 ht1 hsq hnS1 hi0 hi1_raw hi2_k2.1
        hia_sp_k.1 hib_k.1 hmid hkc_zero hic hid1 hin hsp_c

include hmax in
/-- **Lemma 5.15 (`d = ℓ + 3, 0 < ℓ + t`)**: classifies via `terminal_of_one_chain` at
`j = j₀ - 1, m₀ = 0, A_j = U₀`, yielding `evenLR23_3`, `oddLR23_3_base`, `oddLR23_3`,
`table3Col2`, and `table3Col1`. -/
theorem StandardEndData.lem_l34_d3_pos (hd3 : E.d = T.ell + 3) (hK : 0 < E.lp + E.t) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, hj0_ge1, hj0_lt, hchain0, _, hCr_eq, hπ_j0⟩ :=
    E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨hb1, hk_1b, hsp_j0, hj0_ge2, hsp_j1, hi0, hi1_raw, hspc0, hspc1_raw, hkc1_raw,
      hdeg_U0_3⟩ := E.l34_setup hmax (Or.inl hd3)
  have hp2 : E.d - 1 - T.ell = 2 := by omega
  have hpm1 : E.d - 1 - T.ell - 1 = 1 := by omega
  rw [hpm1] at hk_1b hsp_j0 hsp_j1 hi1_raw hspc1_raw hkc1_raw hdeg_U0_3
  rw [hp2] at hchain0
  let j₀ := E.q - T.ell - 1
  let U₀ := T.pSet 0 ∪ T.pSet 1
  let W := U₀ ∪ E.chainClass 0
  have hdisj_01 : Disjoint (T.pSet 0) (T.pSet 1) := T.pSet_disjoint (by decide)
  have hdisj_2_c4 : Disjoint (T.pSet 2) (T.c4 0) :=
    disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
  have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, _, _, hπ_j1⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj1_lt (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0)
  rw [Nat.add_sub_cancel, show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] at hπ_j1
  have hU0_j1 : U₀ ∈ colorPartition T.toGraph (j₀ - 1) := by rw [hπ_j1]; exact mem_insert_self _ _
  have hch_j0 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph j₀ := fun k hk ↦ by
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
  have hch_j1 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph (j₀ - 1) :=
    fun k hk ↦ by
      rw [hπ_j1]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
        have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three hk
        rw [T.card_pSet (by omega)] at hc; omega,
        mem_erase.2 ⟨fun e ↦ by
          have hc := congrArg Finset.card e; have hge := E.card_chainClass_ge_three hk
          rw [T.card_pSet (by omega)] at hc; omega, hch_j0 k hk⟩⟩)
  have hU0_ne_ch : ∀ k ≤ E.lp + E.t, U₀ ≠ E.chainClass k := fun k hk e ↦ by
    have := congrArg Finset.card e
    rw [card_union_of_disjoint hdisj_01, T.card_pSet (by omega), T.card_pSet (by omega),
      E.chainClass_card hk] at this
    split_ifs at this <;> omega
  have hW_ne_univ : W ≠ univ := fun e ↦ by
    obtain ⟨y, hy⟩ := E.chainClass_nonempty (m := 1) hK
    rcases mem_union.1 (e ▸ mem_univ y) with hU | hc
    · exact Finset.disjoint_left.1
        (disjoint_of_mem_colorPartition hU0_j1 (hch_j1 1 hK) (hU0_ne_ch 1 hK)) hU hy
    · exact Finset.disjoint_left.1
        (disjoint_of_mem_colorPartition (hch_j1 0 (Nat.zero_le _)) (hch_j1 1 hK)
          (fun eq ↦ by have := E.chainClass_inj (Nat.zero_le _) hK eq; omega)) hc hy
  have hdeg_W3 : ∀ x ∈ W, T.toGraph.degree x = 3 := by
    rcases isSplitPair_dichotomy hT.isLR (by omega) (by omega) hsp_j1 with
      ⟨_, hu, _⟩ | ⟨_, _, hsame⟩
    · exact absurd hu hW_ne_univ
    · intro x hx
      obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
      exact (hsame x hx x0 (mem_union_left _ (mem_union_left _ hx0))).trans
        (hdeg_U0_3 x0 (mem_union_left _ hx0))
  -- Establish `U₀` closed in `W`, `E.chainClass 0` closed in `W ∪ E.chainClass 1`, `intr 2 = true`,
  -- `intr a = intr b = false`, and `k22Count 2 = k22Count a = k22Count b = 0`.
  have hdisj_U0ch0 : Disjoint U₀ (E.chainClass 0) :=
    disjoint_of_mem_colorPartition hU0_j1 (hch_j1 0 (Nat.zero_le _)) (hU0_ne_ch 0 (Nat.zero_le _))
  have hU0_cl_W : ∀ x ∈ U₀, degInto T.toGraph W x = 3 := fun x hx ↦ by
    rw [degInto_union hdisj_U0ch0]
    rcases mem_union.1 hx with h0 | h1
    · have g0U : degInto T.toGraph U₀ x = 1 := by
        rw [degInto_union hdisj_01,
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_self ha2 hab (i := 0) (by omega))).2 x h0, hi0,
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (i := 0) (j := 1)
            (by omega) (by omega) (Or.inl rfl))).2 x h0]; rfl
      have g0c : degInto T.toGraph (E.chainClass 0) x = 2 := by
        rw [hchain0, degInto_union hdisj_2_c4,
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_k22 ha2 hab (i := 0) (j := 2)
            (by omega) (by omega) (by omega) (by omega) (by omega))).2 x h0,
          (hT.k22_zero_at_zero hmax 2).1,
          (classDeg_eq_some_iff.1 (T.classDeg_P0_c4_zero ha2 hab hb).1).2 x h0]; rfl
      omega
    · have g1U : degInto T.toGraph U₀ x = 2 := by
        rw [degInto_union hdisj_01,
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (i := 1) (j := 0)
            (by omega) (by omega) (Or.inr rfl))).2 x h1,
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_self ha2 hab (i := 1) (by omega))).2 x h1,
          hi1_raw]; rfl
      have g1c : degInto T.toGraph (E.chainClass 0) x = 1 := by
        rw [hchain0, degInto_union hdisj_2_c4,
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (i := 1) (j := 2)
            (by omega) (by omega) (Or.inl rfl))).2 x h1,
          LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero,
            degInto_union (T.pSet_disjoint (by omega)),
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_k22 ha2 hab (i := 1) (j := T.a)
            (by omega) (by omega) (by omega) (by omega) (by omega))).2 x h1,
          (hT.k22_zero_at_a hmax 1).2,
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_k22 ha2 hab (i := 1) (j := T.b)
            (by omega) (by omega) (by omega) (by omega) (by omega))).2 x h1, hk_1b]; rfl
      omega
  have hU0_zero : ∀ C ∈ colorPartition T.toGraph (j₀ - 1),
      C ≠ U₀ → C ≠ E.chainClass 0 → classDeg T.toGraph U₀ C = some 0 := fun C hC hnU hnc ↦
    classDeg_eq_some_iff.2 ⟨(T.pSet_nonempty (by omega)).mono subset_union_left, fun x hx ↦
      (adj_mem_and_degInto_zero_of_degInto_eq_degree
        ((hU0_cl_W x hx).trans (hdeg_U0_3 x hx).symm)).2 C
        (disjoint_union_left.2 ⟨disjoint_of_mem_colorPartition hU0_j1 hC hnU.symm,
          disjoint_of_mem_colorPartition (hch_j1 0 (Nat.zero_le _)) hC hnc.symm⟩)⟩
  have hstep0 : E.chainStepDeg 0 = 1 := by
    obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := T.a) (by omega)
    have hxa_ch0 : xa ∈ E.chainClass 0 := hchain0 ▸ mem_union_right _ (mem_union_left _ hxa)
    have hdisj : Disjoint (T.pSet 0 ∪ T.pSet T.b) (E.chainClass 1) :=
      disjoint_union_left.2
        ⟨(disjoint_of_mem_colorPartition hU0_j1 (hch_j1 1 hK) (hU0_ne_ch 1 hK)).mono_left
           subset_union_left,
         (disjoint_of_mem_colorPartition (hch_j1 0 (Nat.zero_le _)) (hch_j1 1 hK)
           (fun e ↦ by have := E.chainClass_inj (Nat.zero_le _) hK e; omega)).mono_left
           (hchain0 ▸ (subset_union_right.trans subset_union_right))⟩
    have hle := (degInto_le_degree (G := T.toGraph) ((T.pSet 0 ∪ T.pSet T.b) ∪ E.chainClass 1)
      xa).trans (hdeg_W3 xa (mem_union_right _ hxa_ch0)).le
    rw [degInto_union hdisj, degInto_union (T.pSet_disjoint (by omega)),
      (classDeg_eq_some_iff.1 (T.classDeg_pSet_P0 ha2 hab hb (Or.inl rfl))).2 xa hxa,
      (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (by omega) (by omega)
        (Or.inl hb1.symm))).2 xa hxa,
      (classDeg_eq_some_iff.1 (E.chainClass_consec hmax (m := 0) hK).1).2 xa hxa_ch0] at hle
    have := E.chainStepDeg_pos 0; omega
  have hia_sp_k : T.intr T.a = false ∧ T.spCount T.a = 0 ∧ T.k22Count T.a = 0 := by
    obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := T.a) (by omega)
    have hd := (hdeg_W3 xa (mem_union_right _ (hchain0 ▸ mem_union_right _
      (mem_union_left _ hxa)))).symm.trans (T.degree_of_mem_pSet ha2 hab hb (by omega) hxa)
    simp only [LRTemplate.pairDegVal_eq_sum] at hd
    simp only [show 0 < T.a by omega, show T.a ≠ 0 by omega, show T.a + 1 < T.nP by omega,
      ↓reduceIte, true_or] at hd
    have hia : T.intr T.a = false := by
      cases b : T.intr T.a
      · rfl
      · simp only [b, Bool.toNat_true] at hd; omega
    simp only [hia, Bool.toNat_false] at hd
    exact ⟨hia, by omega, by omega⟩
  have hib_k : T.intr T.b = false ∧ T.k22Count T.b = 0 := by
    obtain ⟨xb, hxb⟩ := T.pSet_nonempty (m := T.b) (by omega)
    have hd := (hdeg_W3 xb (mem_union_right _ (hchain0 ▸ mem_union_right _
      (mem_union_right _ hxb)))).symm.trans (T.degree_of_mem_pSet ha2 hab hb (by omega) hxb)
    simp only [LRTemplate.pairDegVal_eq_sum] at hd
    by_cases hl0 : E.lp = 0
    · obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
      have hsp_sqc : T.sp sq E.c = false := by
        simp only [StandardEndData.chainStepDeg_eq_ite] at hstep0
        simp only [hl0, lt_irrefl, ↓reduceIte, hsq] at hstep0
        cases b : T.sp sq E.c <;> simp [b] at hstep0 ⊢
      have hsp_sqb : T.sp sq T.b = true := by
        have h := (E.ht1_spec sq hsq).2.2.2.2.2.1
        rw [show T.nP - 1 = T.b by omega, hsp_sqc] at h; exact h
      have hspb_ge1 : 1 ≤ T.spCount T.b :=
        card_pos.2 ⟨sq, mem_filter.2 ⟨mem_univ _, hsp_sqb⟩⟩
      simp only [show 0 < T.b by omega, show T.b ≠ 0 by omega,
        show ¬ (T.b + 1 < T.nP) by omega, ↓reduceIte, or_true] at hd
      have hib : T.intr T.b = false := by
        cases b : T.intr T.b
        · rfl
        · simp only [b, Bool.toNat_true] at hd; omega
      simp only [hib, Bool.toNat_false] at hd
      exact ⟨hib, by omega⟩
    · simp only [show 0 < T.b by omega, show T.b ≠ 0 by omega,
        show T.b + 1 < T.nP by omega, ↓reduceIte, or_true] at hd
      have hib : T.intr T.b = false := by
        cases b : T.intr T.b
        · rfl
        · simp only [b, Bool.toNat_true] at hd; omega
      simp only [hib, Bool.toNat_false] at hd
      exact ⟨hib, by omega⟩
  have hsp_singAtQ_ch0 : ∀ s : Fin T.nS, E.singQ ≠ some s → T.sp s 2 = false := fun s hnq ↦ by
    have hs_j0 : T.singSet s ∈ colorPartition T.toGraph j₀ := by
      rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
        mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hnq⟩, rfl⟩
    have hbal : IsBalancedWrt T.toGraph (E.chainClass 0) (T.singSet s) := by
      by_contra hnb
      have hu := (isBalancedWrt_or_isUnbalancedWrt
        (E.chainClass_nonempty (Nat.zero_le _)) _).resolve_left hnb
      have hm := (((lem_work_backwards hT.isLR hT.hcard_gt1 hj0_lt).2
        hj0_ge1 hsp_j0).1 _ hs_j0).1 (by rwa [hCr_eq hj0_lt])
      rcases hm with e | e <;>
        exact not_mem_pSet_inr_l34 T s _ (by rw [← e]; exact mem_singleton_self _)
    have he := eq_of_isBalancedWrt_of_subsets hbal (hchain0 ▸ subset_union_left)
      (hchain0 ▸ (subset_union_left.trans subset_union_right))
      (T.classDeg_pSet_singSet ha2 hab (i := 2) (by omega) s).1
      (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s).1
    have hsa : T.sp s T.a = false := (T.spCount_eq_zero_iff T.a).1 hia_sp_k.2.1 s
    cases b : T.sp s 2 <;> simp [b, hsa] at he ⊢
  have hi2_k2 : T.intr 2 = true ∧ T.k22Count 2 = 0 ∧
      (0 < E.lp → T.spCount 2 = 0) := by
    obtain ⟨x2, hx2⟩ := T.pSet_nonempty (m := 2) (by omega)
    have hd := (hdeg_W3 x2 (mem_union_right _ (hchain0 ▸ mem_union_left _ hx2))).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hx2)
    have hspc2 : T.spCount 2 = 0 := (T.spCount_eq_zero_iff 2).2 fun s ↦ by
      by_cases hsq : E.singQ = some s
      · by_cases hl0 : E.lp = 0
        · have hsp_sqc : T.sp s E.c = false := by
            simp only [StandardEndData.chainStepDeg_eq_ite] at hstep0
            simp only [hl0, lt_irrefl, ↓reduceIte, hsq] at hstep0
            cases b : T.sp s E.c <;> simp [b] at hstep0 ⊢
          have h := (E.ht1_spec s hsq).2.2.2.2.2.2.1
          rw [show E.d - 1 = 2 by omega] at h; exact h.trans hsp_sqc
        · have hP2_q1 : T.pSet 2 ∈ colorPartition T.toGraph (E.q - 1) := by
            rw [E.partition_q_pred]
            exact mem_union_left _ <| mem_union_right _ <|
              mem_image.2 ⟨2, mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩, rfl⟩
          have g := (E.mt_non_singleton_zero hmax hsq hP2_q1 (by rw [T.card_pSet (by omega)])
            (fun e ↦ by
              have := congrArg Finset.card e
              rw [T.card_pSet (by omega), card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
                T.card_pSet (by omega), T.card_singSet] at this; omega)
            (fun e ↦ by
              have := congrArg Finset.card e; rw [T.card_pSet (by omega)] at this
              have h6 : (T.c6 E.d E.c 0).card = 6 := by
                have hc := E.chainClass_card (m := E.lp) (by omega)
                simp only [StandardEndData.chainClass_eq_ite, le_refl, ↓reduceIte,
                  Nat.sub_self] at hc
                exact hc
              omega)).1
          have h0 := (classDeg_eq_some_iff.1 g).2 (.inr s)
            (mem_union_right _ (mem_singleton_self _))
          have hs := (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 2)
            (by omega) s).2).2 (.inr s) (mem_singleton_self _)
          cases b : T.sp s 2
          · rfl
          · simp only [b, Bool.toNat_true] at hs; omega
      · exact hsp_singAtQ_ch0 s hsq
    simp only [LRTemplate.pairDegVal_eq_sum] at hd
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 2 + 1 < T.nP by omega, ↓reduceIte,
      show 2 ≠ T.a by omega, show 2 ≠ T.b by omega, or_self, hspc2] at hd
    have hi2 : T.intr 2 = true := by
      cases b : T.intr 2
      · simp only [b, Bool.toNat_false] at hd; omega
      · rfl
    simp only [hi2, Bool.toNat_true] at hd
    exact ⟨hi2, by omega, fun _ ↦ hspc2⟩
  have hB0_cl : ∀ x ∈ E.chainClass 0, degInto T.toGraph (W ∪ E.chainClass 1) x = 3 := fun x hx ↦ by
    have hdisj_W1 : Disjoint W (E.chainClass 1) := disjoint_union_left.2
      ⟨disjoint_of_mem_colorPartition hU0_j1 (hch_j1 1 hK) (hU0_ne_ch 1 hK),
       disjoint_of_mem_colorPartition (hch_j1 0 (Nat.zero_le _)) (hch_j1 1 hK)
         (fun e ↦ by have := E.chainClass_inj (Nat.zero_le _) hK e; omega)⟩
    rw [degInto_union hdisj_W1,
      (classDeg_eq_some_iff.1 (E.chainClass_consec hmax (m := 0) hK).1).2 x hx, hstep0]
    have h2 : degInto T.toGraph W x = 2 := by
      have hsub2 : ∀ y ∈ E.chainClass 0, 2 ≤ degInto T.toGraph W y := fun y hy ↦ by
        rw [hchain0] at hy; simp only [LRTemplate.c4_eq_union, mem_union] at hy
        rcases hy with h2 | ha' | hb'
        · have hsub : T.pSet 1 ∪ T.pSet 2 ⊆ W := union_subset
            (subset_union_right.trans subset_union_left)
            ((hchain0 ▸ subset_union_left).trans subset_union_right)
          have g2 : degInto T.toGraph (T.pSet 1 ∪ T.pSet 2) y = 2 := by
            rw [degInto_union (T.pSet_disjoint (by decide)),
              (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (i := 2) (j := 1)
                (by omega) (by omega) (Or.inr rfl))).2 y h2,
              (classDeg_eq_some_iff.1 (T.classDeg_pSet_self ha2 hab (i := 2) (by omega))).2 y h2,
              hi2_k2.1]; rfl
          exact g2 ▸ degInto_mono (G := T.toGraph) hsub y
        · have hsub : T.pSet 0 ∪ T.pSet T.b ⊆ W := union_subset
            (subset_union_left.trans subset_union_left)
            ((hchain0 ▸ (subset_union_right.trans subset_union_right)).trans subset_union_right)
          have g2 : degInto T.toGraph (T.pSet 0 ∪ T.pSet T.b) y = 2 := by
            rw [degInto_union (T.pSet_disjoint (by omega)),
              (classDeg_eq_some_iff.1 (T.classDeg_pSet_P0 ha2 hab hb (Or.inl rfl))).2 y ha',
              (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (by omega) (by omega)
                (Or.inl hb1.symm))).2 y ha']
          exact g2 ▸ degInto_mono (G := T.toGraph) hsub y
        · have hsub : T.pSet 0 ∪ T.pSet T.a ⊆ W := union_subset
            (subset_union_left.trans subset_union_left)
            ((hchain0 ▸ (subset_union_left.trans subset_union_right)).trans subset_union_right)
          have g2 : degInto T.toGraph (T.pSet 0 ∪ T.pSet T.a) y = 2 := by
            rw [degInto_union (T.pSet_disjoint (by omega)),
              (classDeg_eq_some_iff.1 (T.classDeg_pSet_P0 ha2 hab hb (Or.inr rfl))).2 y hb',
              (classDeg_eq_some_iff.1 (T.classDeg_pSet_consec ha2 hab (by omega) (by omega)
                (Or.inr hb1.symm))).2 y hb']
          exact g2 ▸ degInto_mono (G := T.toGraph) hsub y
      have hge := hsub2 x hx
      have hle := (degInto_le_degree (G := T.toGraph) (W ∪ E.chainClass 1) x).trans
        (hdeg_W3 x (mem_union_right _ hx)).le
      rw [degInto_union hdisj_W1,
        (classDeg_eq_some_iff.1 (E.chainClass_consec hmax (m := 0) hK).1).2 x hx, hstep0] at hle
      omega
    omega
  have hB0_zero : 0 < E.lp + E.t → ∀ C ∈ colorPartition T.toGraph (j₀ - 1),
      C ≠ U₀ → C ≠ E.chainClass 0 → C ≠ E.chainClass 1 →
      classDeg T.toGraph (E.chainClass 0) C = some 0 := fun _ C hC hnU hn0 hn1 ↦
    classDeg_eq_some_iff.2 ⟨E.chainClass_nonempty (Nat.zero_le _), fun x hx ↦
      (adj_mem_and_degInto_zero_of_degInto_eq_degree
        ((hB0_cl x hx).trans (hdeg_W3 x (mem_union_right _ hx)).symm)).2 C
        (disjoint_union_left.2 ⟨disjoint_union_left.2
          ⟨disjoint_of_mem_colorPartition hU0_j1 hC hnU.symm,
           disjoint_of_mem_colorPartition (hch_j1 0 (Nat.zero_le _)) hC hn0.symm⟩,
          disjoint_of_mem_colorPartition (hch_j1 1 hK) hC hn1.symm⟩)⟩
  have hpairs : ∀ i < T.nP, T.pSet i ⊆ E.oneChainSet U₀ 0 (E.lp + E.t) := fun i hi ↦ by
    simp only [StandardEndData.oneChainSet_eq_union]
    by_cases h01 : i = 0 ∨ i = 1
    · rcases h01 with rfl | rfl
      · exact subset_union_left.trans subset_union_left
      · exact subset_union_right.trans subset_union_left
    · by_cases hch0 : i = 2 ∨ i = T.a ∨ i = T.b
      · refine subset_trans ?_ ((subset_biUnion_of_mem E.chainClass
          (mem_Icc.2 ⟨le_rfl, Nat.zero_le _⟩)).trans subset_union_right)
        rw [hchain0]
        rcases hch0 with rfl | rfl | rfl
        · exact subset_union_left
        · exact subset_union_left.trans subset_union_right
        · exact subset_union_right.trans subset_union_right
      · by_cases hc1 : E.t = 1 ∧ i = E.c - 1
        · obtain ⟨ht1, rfl⟩ := hc1; obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
          have hm : E.chainClass (E.lp + 1) = T.pSet (E.c - 1) ∪ T.singSet sq := by
            simp [StandardEndData.chainClass_eq_ite, show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq]
          exact (hm ▸ subset_union_left).trans ((subset_biUnion_of_mem E.chainClass
            (mem_Icc.2 ⟨Nat.zero_le _, by omega⟩)).trans subset_union_right)
        · have h_in_c6 : ∃ h < E.lp, i = E.d - 1 - h ∨ i = E.c + h ∨ i = T.nP - 1 - h := by
            by_cases h1 : i < E.d
            · exact ⟨E.d - 1 - i, by omega, Or.inl (by omega)⟩
            · by_cases h2 : i < T.a
              · exact ⟨i - E.c, by have := E.ht; omega, Or.inr (Or.inl (by have := E.ht; omega))⟩
              · exact ⟨T.nP - 1 - i, by omega, Or.inr (Or.inr (by omega))⟩
          obtain ⟨h, hh, hcase⟩ := h_in_c6
          have hm : E.chainClass (E.lp - h) = T.c6 E.d E.c h := by
            simp [StandardEndData.chainClass_eq_ite, show E.lp - h ≤ E.lp by omega,
              show E.lp - (E.lp - h) = h by omega]
          refine subset_trans ?_ ((hm ▸ subset_biUnion_of_mem E.chainClass
            (mem_Icc.2 ⟨Nat.zero_le _, by omega⟩)).trans subset_union_right)
          simp only [LRTemplate.c6_eq_union]
          rcases hcase with rfl | rfl | rfl
          · exact subset_union_left
          · exact subset_union_left.trans subset_union_right
          · exact subset_union_right.trans subset_union_right
  -- Apply `E.terminal_of_one_chain` at `j = j₀ - 1, m₀ = 0, A_j = U₀`!
  obtain ⟨hmid, ht_cases⟩ := E.terminal_of_one_chain hmax (j := j₀ - 1) (m₀ := 0)
    (by dsimp [j₀]; omega) (by dsimp [j₀]; omega) (by decide) (Nat.zero_le _) hK
    hU0_j1 (fun k _ hk ↦ hch_j1 k hk) (fun k _ hk ↦ hU0_ne_ch k hk) hsp_j1
    hU0_zero hB0_zero hdeg_U0_3
    (fun s hm ↦ by rcases mem_union.1 hm with h0 | h1 <;> exact not_mem_pSet_inr_l34 T s _ ‹_›)
    hpairs
  rcases ht_cases with
    ⟨ht0, hlp_pos, hnS0, _, hic1, hic, hin, hkc_c1, hkc_c, hkc_n⟩ |
    ⟨ht1, sq, hsq, hnS1, _, hM1_deg24, hbot⟩
  · exact E.l34_d3_t0_even hmax hd3 hb1 ht0 hlp_pos hnS0 hi0 hi1_raw hi2_k2.1
      hia_sp_k.1 hib_k.1 hkc1_raw hi2_k2.2.1 hia_sp_k.2.2 hib_k.2
      hic1 hic hin hkc_c1 hkc_c hkc_n hmid
  · exact E.l34_d3_t1 hmax hd3 hb1 ht1 hsq hnS1 hi0 hi1_raw hi2_k2 hia_sp_k hib_k
      hspc0 hspc1_raw hkc1_raw
      (fun x hx ↦ hdeg_W3 x (mem_union_right _ (hchain0 ▸ mem_union_right _
        (mem_union_right _ hx))))
      hmid hM1_deg24 hbot


end L34D3

end Papers.arxiv_2510_20802
