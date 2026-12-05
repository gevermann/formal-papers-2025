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

public import Papers.arxiv_2510_20802.MaxDegreeFourDGT1

/-!
# Section 5 Case `d ∈ {ℓ + 1, ℓ + 2}`, Lemma 5.14 Part A (`MaxDegreeFourDGT14A`)

This module proves the first two parts of **Lemma 5.14** (`main.tex:1408-1480`) under standard
Lean axioms, where `A_{j₀} = E.chainClass 0` and `B_{j₀} = P_{a+1}` (`b = a + 2`):
* `StandardEndData.lem_l12_triple_Pa1_d2`: classifies `d = ℓ + 2` into `sporadicDeg34 8` and
  `sporadicDeg34 9` (showing `E.lp = 0, E.t = 0`).
* `StandardEndData.lem_l12_triple_Pa1_d1_self`: classifies `d = ℓ + 1` with `B_{j₀ - 1} = U` into
  `evenLR23_2`, `oddLR23_2_base`, `oddLR23_2`, `table2Col1`, and `table2Col2`.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DGT14A

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

private lemma not_mem_pSet_inr_14 (T : LRTemplate) (s : Fin T.nS) (k : ℕ) :
    (.inr s : LRVertex T) ∉ T.pSet k := fun h ↦ by
  simp only [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at h
  split_ifs at h <;> simp at h

private lemma l12_triple_Pa1_d1_self_t1_deg4_false {l : ℕ}
    (hlp1 : 1 ≤ l) {sq : Fin T.nS} (hnS1 : T.nS = 1)
    (hN : T.nP = 3 * l + 5) (ha_l : T.a = 2 * l + 2) (hb_l : T.b = 2 * l + 4)
    (hd1_l : E.d - 1 = l) (hc1_l : E.c - 1 = l + 1) (hc_l : E.c = l + 2)
    (hnP_l : T.nP - 1 = 3 * l + 4)
    (hi0 : T.intr 0 = false) (hia : T.intr T.a = false) (hib : T.intr T.b = false)
    (hia1 : T.intr (T.a + 1) = true)
    (hmid : ∀ h, 1 ≤ h → h < l →
      T.intr (E.d - 1 - h) = true ∧ T.intr (E.c + h) = true ∧ T.intr (T.nP - 1 - h) = true ∧
      T.k22Count (E.d - 1 - h) = 0 ∧ T.k22Count (E.c + h) = 0 ∧
      T.k22Count (T.nP - 1 - h) = 0 ∧
      T.spCount (E.d - 1 - h) = 0 ∧ T.spCount (E.c + h) = 0 ∧
      T.spCount (T.nP - 1 - h) = 0)
    (hic : T.intr E.c = !T.sp sq E.c) (hid1 : T.intr (E.d - 1) = !T.sp sq E.c)
    (hin : T.intr (T.nP - 1) = !T.sp sq E.c)
    (hsp_sq_d1 : T.sp sq l = T.sp sq (l + 2))
    (hsp_sq_nP : T.sp sq (3 * l + 4) = !T.sp sq (l + 2))
    (hk_c1_nP : T.k22 (l + 1) (3 * l + 4) = T.sp sq (l + 2))
    (hss_sq0 : T.singSingCount sq = 0)
    (hsp_zero_nonbot : ∀ i < 3 * l + 5,
      i ≠ l → i ≠ l + 1 → i ≠ l + 2 → i ≠ 3 * l + 4 → T.sp sq i = false)
    (hkc_zero_nonc1 : ∀ i < 3 * l + 5, i ≠ l + 1 → i ≠ 3 * l + 4 → T.k22Count i = 0)
    (hM1_4 : ∀ y ∈ T.pSet (E.c - 1) ∪ T.singSet sq, T.toGraph.degree y = 4)
    (hsp_c : T.sp sq (l + 2) = false) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  have hsp_d1_f : T.sp sq l = false := hsp_sq_d1.trans hsp_c
  have hsp_nP_t : T.sp sq (3 * l + 4) = true := by rw [hsp_sq_nP, hsp_c]; rfl
  have hsp_c1_t : T.sp sq (l + 1) = true := by
    cases b : T.sp sq (l + 1)
    · exfalso
      have hspc_sq1 : T.singPairCount sq = 1 := by
        have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {3 * l + 4} := by
          ext i; simp only [mem_filter, mem_range, mem_singleton]
          refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_nP_t⟩⟩
          by_contra h4
          by_cases h1 : i = l
          · rw [h1, hsp_d1_f] at hs; cases hs
          · by_cases h2 : i = l + 1
            · rw [h2, b] at hs; cases hs
            · by_cases h3 : i = l + 2
              · rw [h3, hsp_c] at hs; cases hs
              · rw [hsp_zero_nonbot i (by omega) h1 h2 h3 h4] at hs; cases hs
        simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
      have := T.degree_sing_eq ha2 hab sq
      have := hM1_4 (.inr sq) (mem_union_right _ (mem_singleton_self _)); omega
    · rfl
  have hkc_all : ∀ i < 3 * l + 5, ∀ j < 3 * l + 5, T.k22 i j = false := fun i hi j hj ↦ by
    by_cases h1 : i ≠ l + 1 ∧ i ≠ 3 * l + 4
    · exact (T.k22Count_eq_zero_iff i).1 (hkc_zero_nonc1 i hi h1.1 h1.2) j
    · by_cases h2 : j ≠ l + 1 ∧ j ≠ 3 * l + 4
      · exact (T.k22_symm i j).trans ((T.k22Count_eq_zero_iff j).1
          (hkc_zero_nonc1 j hj h2.1 h2.2) i)
      · rcases (by omega : (i = l + 1 ∧ j = l + 1) ∨ (i = 3 * l + 4 ∧ j = 3 * l + 4) ∨
          (i = l + 1 ∧ j = 3 * l + 4) ∨ (i = 3 * l + 4 ∧ j = l + 1)) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact T.k22_clean _ _ (Or.inl ⟨by omega, by omega⟩)
        · exact T.k22_clean _ _ (Or.inl ⟨by omega, by omega⟩)
        · exact hk_c1_nP.trans hsp_c
        · exact (T.k22_symm _ _).trans (hk_c1_nP.trans hsp_c)
  have hspc_c1_1 : T.spCount (l + 1) = 1 := by
    have f : univ.filter (fun s : Fin T.nS ↦ T.sp s (l + 1)) = {sq} :=
      eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp_c1_t⟩,
        fun s _ ↦ Fin.ext (by have := s.2; have := sq.2; omega)⟩
    simp only [LRTemplate.spCount_eq_card]; rw [f, card_singleton]
  have hi_c1 : T.intr (l + 1) = true := by
    obtain ⟨xc, hxc⟩ := T.pSet_nonempty (m := l + 1) (by omega)
    have hdc := (hM1_4 xc (mem_union_left _ (hc1_l.symm ▸ hxc))).symm.trans
      (T.degree_of_mem_pSet ha2 hab hb (by omega) hxc)
    simp only [LRTemplate.pairDegVal_eq_sum] at hdc
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show l + 1 + 1 < T.nP by omega, ↓reduceIte,
      show l + 1 ≠ T.a by omega, show l + 1 ≠ T.b by omega,
      or_self, hspc_c1_1,
      (T.k22Count_eq_zero_iff (l + 1)).2 (fun j ↦ by
        by_cases hj : j < 3 * l + 5
        · exact hkc_all (l + 1) (by omega) j hj
        · simp [LRTemplate.k22_eq_dite, show ¬ (j < T.nP) by omega])] at hdc
    cases b : T.intr (l + 1) <;> simp [b] at hdc ⊢
  refine IsClassifiedMax4.of_infinite34 (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))) ?_
  simp only [table2Col2_eq_mk]
  exact T.iso_mkLRTemplate hN ha_l hb_l (finCongr hnS1)
    (fun i hi ↦ by
      simp only [List.mem_append, List.mem_range'_1, List.mem_singleton]
      by_cases h0 : i = 0
      · subst h0; simp [hi0]
      · by_cases hX : i = 2 * l + 2 ∨ i = 2 * l + 4
        · rcases hX with rfl | rfl
          · rw [← ha_l, hia]; symm; rw [decide_eq_false_iff_not]; omega
          · rw [← hb_l, hib]; symm; rw [decide_eq_false_iff_not]; omega
        · have hit : T.intr i = true := by
            by_cases ha1' : i = T.a + 1
            · exact ha1' ▸ hia1
            · by_cases hc1' : i = l + 1
              · exact hc1' ▸ hi_c1
              · by_cases hd1' : i = E.d - 1
                · rw [hd1', hid1, hc_l, hsp_c]; rfl
                · by_cases hc' : i = E.c
                  · rw [hc', hic, hc_l, hsp_c]; rfl
                  · by_cases hn' : i = T.nP - 1
                    · rw [hn', hin, hc_l, hsp_c]; rfl
                    · by_cases h1 : i < E.d - 1
                      · simpa [show E.d - 1 - (E.d - 1 - i) = i by omega] using
                          (hmid (E.d - 1 - i) (by omega) (by omega)).1
                      · by_cases h2 : i < T.a
                        · simpa [show E.c + (i - E.c) = i by omega] using
                            (hmid (i - E.c) (by omega) (by omega)).2.1
                        · simpa [show T.nP - 1 - (T.nP - 1 - i) = i by omega] using
                            (hmid (T.nP - 1 - i) (by omega) (by omega)).2.2.1
          rw [hit]; symm; rw [decide_eq_true_iff]; omega)
    (fun i hi j hj _ ↦ by simpa using hkc_all i hi j hj)
    (fun s i hi ↦ by
      have hs : s = sq := Fin.ext (by have := s.2; have := sq.2; omega); subst hs
      have h0 : ((finCongr hnS1) s).1 = 0 := by have := ((finCongr hnS1) s).2; omega
      simp only [h0, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, true_and]
      by_cases h1 : i = l + 1
      · simp [h1, hsp_c1_t]
      · by_cases h4 : i = 3 * l + 4
        · simp [h4, hsp_nP_t]
        · by_cases hl' : i = l
          · rw [hl', hsp_d1_f]; symm; rw [decide_eq_false_iff_not]; omega
          · by_cases hl2' : i = l + 2
            · rw [hl2', hsp_c]; symm; rw [decide_eq_false_iff_not]; omega
            · simp [h1, h4, hsp_zero_nonbot i hi hl' h1 hl2' h4])
    (fun s₁ s₂ hne ↦ by exfalso; exact hne (Fin.ext (by have := s₁.2; have := s₂.2; omega)))

include hmax in
private lemma l12_triple_Pa1_d1_self_t1_deg4_true {l : ℕ}
    (hlp1 : 1 ≤ l) {sq : Fin T.nS} (hnS1 : T.nS = 1)
    (hN : T.nP = 3 * l + 5) (ha_l : T.a = 2 * l + 2) (hb_l : T.b = 2 * l + 4)
    (hd1_l : E.d - 1 = l) (hc_l : E.c = l + 2) (hnP_l : T.nP - 1 = 3 * l + 4)
    (hi0 : T.intr 0 = false) (hia : T.intr T.a = false) (hib : T.intr T.b = false)
    (hia1 : T.intr (T.a + 1) = true)
    (hmid : ∀ h, 1 ≤ h → h < l →
      T.intr (E.d - 1 - h) = true ∧ T.intr (E.c + h) = true ∧ T.intr (T.nP - 1 - h) = true ∧
      T.k22Count (E.d - 1 - h) = 0 ∧ T.k22Count (E.c + h) = 0 ∧
      T.k22Count (T.nP - 1 - h) = 0 ∧
      T.spCount (E.d - 1 - h) = 0 ∧ T.spCount (E.c + h) = 0 ∧
      T.spCount (T.nP - 1 - h) = 0)
    (hic : T.intr E.c = !T.sp sq E.c) (hid1 : T.intr (E.d - 1) = !T.sp sq E.c)
    (hin : T.intr (T.nP - 1) = !T.sp sq E.c)
    (hsp_sq_d1 : T.sp sq l = T.sp sq (l + 2))
    (hk_c1_nP : T.k22 (l + 1) (3 * l + 4) = T.sp sq (l + 2))
    (hkc_zero_nonc1 : ∀ i < 3 * l + 5, i ≠ l + 1 → i ≠ 3 * l + 4 → T.k22Count i = 0)
    (hsp_c : T.sp sq (l + 2) = true) :
    IsClassifiedMax4 T.toGraph := by
  have hsp_d1_t : T.sp sq l = true := hsp_sq_d1.trans hsp_c
  obtain ⟨_, hsp_sq_o, _⟩ :=
    hT.sing_full_of_two_pairs hmax (by omega : l ≠ l + 2) hsp_d1_t hsp_c
  have hk_t : T.k22 (l + 1) (3 * l + 4) = true := hk_c1_nP.trans hsp_c
  have hi_c1 : T.intr (l + 1) = false :=
    (hT.interior_of_k22_eq_true hmax (by omega) (by omega) hk_t).1
  let k := l - 1
  have hl_eq : k + 1 = l := by dsimp [k]; omega
  refine IsClassifiedMax4.of_infinite34 (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))) ?_
  simp only [table2Col1_eq_mk]; rw [hl_eq]
  exact T.iso_mkLRTemplate hN ha_l hb_l (finCongr hnS1)
    (fun i hi ↦ by
      simp only [List.mem_append, List.mem_range'_1, List.mem_singleton]
      by_cases h0 : i = 0
      · subst h0; simp [hi0]
      · by_cases hspec_f : i = l ∨ i = l + 1 ∨ i = l + 2 ∨ i = 2 * l + 2 ∨
            i = 2 * l + 4 ∨ i = 3 * l + 4
        · have hif : T.intr i = false := by
            rcases hspec_f with rfl | rfl | rfl | rfl | rfl | rfl
            · rw [← hd1_l, hid1, hc_l, hsp_c]; rfl
            · exact hi_c1
            · rw [← hc_l, hic, hc_l, hsp_c]; rfl
            · exact ha_l ▸ hia
            · exact hb_l ▸ hib
            · rw [← hnP_l, hin, hc_l, hsp_c]; rfl
          rw [hif]; symm; rw [decide_eq_false_iff_not]; omega
        · have hit : T.intr i = true := by
            by_cases ha1' : i = T.a + 1
            · exact ha1' ▸ hia1
            · by_cases h1 : i < E.d - 1
              · simpa [show E.d - 1 - (E.d - 1 - i) = i by omega] using
                  (hmid (E.d - 1 - i) (by omega) (by omega)).1
              · by_cases h2 : i < T.a
                · simpa [show E.c + (i - E.c) = i by omega] using
                    (hmid (i - E.c) (by omega) (by omega)).2.1
                · simpa [show T.nP - 1 - (T.nP - 1 - i) = i by omega] using
                    (hmid (T.nP - 1 - i) (by omega) (by omega)).2.2.1
          rw [hit]; symm; rw [decide_eq_true_iff]; omega)
    (fun i hi j hj _ ↦ by
      by_cases he : (i = l + 1 ∧ j = 3 * l + 4) ∨ (i = 3 * l + 4 ∧ j = l + 1)
      · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa using hk_t
        · simpa using (T.k22_symm _ _).trans hk_t
      · have hkf : T.k22 i j = false := by
          by_cases h1 : i ≠ l + 1 ∧ i ≠ 3 * l + 4
          · exact (T.k22Count_eq_zero_iff i).1 (hkc_zero_nonc1 i hi h1.1 h1.2) j
          · by_cases h2 : j ≠ l + 1 ∧ j ≠ 3 * l + 4
            · exact (T.k22_symm i j).trans ((T.k22Count_eq_zero_iff j).1
                (hkc_zero_nonc1 j hj h2.1 h2.2) i)
            · rcases (by omega : i = l + 1 ∧ j = l + 1 ∨
                i = 3 * l + 4 ∧ j = 3 * l + 4) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                exact T.k22_clean _ _ (Or.inl ⟨by omega, by omega⟩)
        rw [hkf]; symm; rw [decide_eq_false_iff_not]; simp; omega)
    (fun s i hi ↦ by
      have hs : s = sq := Fin.ext (by have := s.2; have := sq.2; omega); subst hs
      have h0 : ((finCongr hnS1) s).1 = 0 := by have := ((finCongr hnS1) s).2; omega
      simp only [h0, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, true_and]
      by_cases h1 : i = l
      · simp [h1, hsp_d1_t]
      · by_cases h2 : i = l + 2
        · simp [h2, hsp_c]
        · simp [h1, h2, hsp_sq_o i h1 h2])
    (fun s₁ s₂ hne ↦ by exfalso; exact hne (Fin.ext (by have := s₁.2; have := s₂.2; omega)))

include hmax in
/-- Helper for Lemma 5.14 (`d = ℓ + 1, B_{j₀ - 1} = U, E.t = 1, 1 ≤ E.lp`): maps the terminal
`terminal_of_one_chain` output to `oddLR23_2`, `table2Col1`, or `table2Col2`. -/
private lemma l12_triple_Pa1_d1_self_t1 (hd1 : E.d = T.ell + 1) (hb2 : T.b = T.a + 2)
    (hlp1 : 1 ≤ E.lp) (ht1 : E.t = 1) {sq : Fin T.nS} (hsq : E.singQ = some sq)
    (hnS1 : T.nS = 1)
    (hi0 : T.intr 0 = false) (hia : T.intr T.a = false) (hib : T.intr T.b = false)
    (hia1 : T.intr (T.a + 1) = true)
    (hspc0 : T.spCount 0 = 0) (hspca : T.spCount T.a = 0) (hspcb : T.spCount T.b = 0)
    (hspca1 : T.spCount (T.a + 1) = 0) (hkc_a1 : T.k22Count (T.a + 1) = 0)
    (hmid : ∀ h, 1 ≤ h → h < E.lp →
      T.intr (E.d - 1 - h) = true ∧ T.intr (E.c + h) = true ∧ T.intr (T.nP - 1 - h) = true ∧
      T.k22Count (E.d - 1 - h) = 0 ∧ T.k22Count (E.c + h) = 0 ∧
      T.k22Count (T.nP - 1 - h) = 0 ∧
      T.spCount (E.d - 1 - h) = 0 ∧ T.spCount (E.c + h) = 0 ∧
      T.spCount (T.nP - 1 - h) = 0)
    (hM1_deg24 : (∀ y ∈ T.pSet (E.c - 1) ∪ T.singSet sq, T.toGraph.degree y = 2) ∨
      (∀ y ∈ T.pSet (E.c - 1) ∪ T.singSet sq, T.toGraph.degree y = 4))
    (hic : T.intr E.c = !T.sp sq E.c) (hid1 : T.intr (E.d - 1) = !T.sp sq E.c)
    (hin : T.intr (T.nP - 1) = !T.sp sq E.c)
    (hkc_d1 : T.k22Count (E.d - 1) = 0) (hkc_c : T.k22Count E.c = 0) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, _, _, _, _, _⟩ := E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let l := E.lp
  have hN : T.nP = 3 * l + 5 := by dsimp [l]; omega
  have ha_l : T.a = 2 * l + 2 := by dsimp [l]; omega
  have hb_l : T.b = 2 * l + 4 := by dsimp [l]; omega
  have hd1_l : E.d - 1 = l := by dsimp [l]; omega
  have hc1_l : E.c - 1 = l + 1 := by dsimp [l]; omega
  have hc_l : E.c = l + 2 := by dsimp [l]; omega
  have hnP_l : T.nP - 1 = 3 * l + 4 := by dsimp [l]; omega
  have hspec := E.ht1_spec sq hsq
  have hsp_sq_d1 : T.sp sq l = T.sp sq (l + 2) := by
    have h := hspec.2.2.2.2.2.2.1; rw [hd1_l, hc_l] at h; exact h
  have hsp_sq_nP : T.sp sq (3 * l + 4) = !T.sp sq (l + 2) := by
    have h := hspec.2.2.2.2.2.1; rw [hnP_l, hc_l] at h; exact h
  have hk_c1_nP : T.k22 (l + 1) (3 * l + 4) = T.sp sq (l + 2) := by
    have h := hspec.2.2.2.2.1; rw [hc1_l, hnP_l, hc_l] at h; exact h
  have hss_sq0 : T.singSingCount sq = 0 := by
    simp only [LRTemplate.singSingCount_eq_card]
    rw [card_eq_zero, filter_eq_empty_iff]
    intro s' _; have : s' = sq := Fin.ext (by have := s'.2; have := sq.2; omega)
    subst this; simp [T.singEdge_irrefl]
  have hsp_zero_nonbot : ∀ i < 3 * l + 5,
      i ≠ l → i ≠ l + 1 → i ≠ l + 2 → i ≠ 3 * l + 4 → T.sp sq i = false := by
    intro i hi h1 h2 h3 h4
    by_cases h0 : i = 0
    · exact h0 ▸ (T.spCount_eq_zero_iff 0).1 hspc0 sq
    · by_cases ha' : i = T.a
      · exact ha' ▸ (T.spCount_eq_zero_iff T.a).1 hspca sq
      · by_cases ha1' : i = T.a + 1
        · exact ha1' ▸ (T.spCount_eq_zero_iff (T.a + 1)).1 hspca1 sq
        · by_cases hb' : i = T.b
          · exact hb' ▸ (T.spCount_eq_zero_iff T.b).1 hspcb sq
          · by_cases hl1 : i < E.d - 1
            · have hsc := (hmid (E.d - 1 - i) (by omega) (by omega)).2.2.2.2.2.2.1
              rw [show E.d - 1 - (E.d - 1 - i) = i by omega] at hsc
              exact (T.spCount_eq_zero_iff i).1 hsc sq
            · by_cases hl2 : i < T.a
              · have hsc := (hmid (i - E.c) (by omega) (by omega)).2.2.2.2.2.2.2.1
                rw [show E.c + (i - E.c) = i by omega] at hsc
                exact (T.spCount_eq_zero_iff i).1 hsc sq
              · have hsc := (hmid (T.nP - 1 - i) (by omega) (by omega)).2.2.2.2.2.2.2.2
                rw [show T.nP - 1 - (T.nP - 1 - i) = i by omega] at hsc
                exact (T.spCount_eq_zero_iff i).1 hsc sq
  have hkc_zero_nonc1 : ∀ i < 3 * l + 5, i ≠ l + 1 → i ≠ 3 * l + 4 →
      T.k22Count i = 0 := fun i hi hn1 hn4 ↦ by
    by_cases h0 : i = 0
    · exact h0 ▸ (T.k22Count_eq_zero_iff 0).2 fun j ↦ (hT.k22_zero_at_zero hmax j).1
    · by_cases ha' : i = T.a
      · exact ha' ▸ (T.k22Count_eq_zero_iff T.a).2 fun j ↦ (hT.k22_zero_at_a hmax j).1
      · by_cases ha1' : i = T.a + 1
        · exact ha1' ▸ hkc_a1
        · by_cases hb' : i = T.b
          · exact hb' ▸ (T.k22Count_eq_zero_iff T.b).2 fun j ↦
              (hT.k22_zero_at_b_of_ell_pos hmax (by omega) j).1
          · by_cases hbot : i = E.d - 1 ∨ i = E.c
            · rcases hbot with rfl | rfl; exacts [hkc_d1, hkc_c]
            · by_cases h1 : i < E.d - 1
              · simpa [show E.d - 1 - (E.d - 1 - i) = i by omega] using
                  (hmid (E.d - 1 - i) (by omega) (by omega)).2.2.2.1
              · by_cases h2 : i < T.a
                · simpa [show E.c + (i - E.c) = i by omega] using
                    (hmid (i - E.c) (by omega) (by omega)).2.2.2.2.1
                · simpa [show T.nP - 1 - (T.nP - 1 - i) = i by omega] using
                    (hmid (T.nP - 1 - i) (by omega) (by omega)).2.2.2.2.2.1
  rcases hM1_deg24 with hM1_2 | hM1_4
  · -- **`deg(M1) = 2`** → `oddLR23_2 (l - 1)`!
    have hsp_c_f : T.sp sq (l + 2) = false := by
      cases b : T.sp sq (l + 2)
      · rfl
      · exfalso
        have hd4 := (hT.sing_full_of_two_pairs hmax (by omega : l ≠ l + 2)
          (hsp_sq_d1.trans b) b).1
        have := hM1_2 (.inr sq) (mem_union_right _ (mem_singleton_self _)); omega
    have hsp_d1_f : T.sp sq l = false := hsp_sq_d1.trans hsp_c_f
    have hsp_nP_t : T.sp sq (3 * l + 4) = true := by rw [hsp_sq_nP, hsp_c_f]; rfl
    have hsp_c1_f : T.sp sq (l + 1) = false := by
      cases b : T.sp sq (l + 1)
      · rfl
      · exfalso
        have hd4 := (hT.sing_full_of_two_pairs hmax (by omega : l + 1 ≠ 3 * l + 4)
          b hsp_nP_t).1
        have := hM1_2 (.inr sq) (mem_union_right _ (mem_singleton_self _)); omega
    have hkc_all : ∀ i < 3 * l + 5, ∀ j < 3 * l + 5, T.k22 i j = false := fun i hi j hj ↦ by
      by_cases h1 : i ≠ l + 1 ∧ i ≠ 3 * l + 4
      · exact (T.k22Count_eq_zero_iff i).1 (hkc_zero_nonc1 i hi h1.1 h1.2) j
      · by_cases h2 : j ≠ l + 1 ∧ j ≠ 3 * l + 4
        · exact (T.k22_symm i j).trans ((T.k22Count_eq_zero_iff j).1
            (hkc_zero_nonc1 j hj h2.1 h2.2) i)
        · rcases (by omega : (i = l + 1 ∧ j = l + 1) ∨ (i = 3 * l + 4 ∧ j = 3 * l + 4) ∨
            (i = l + 1 ∧ j = 3 * l + 4) ∨ (i = 3 * l + 4 ∧ j = l + 1)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact T.k22_clean _ _ (Or.inl ⟨by omega, by omega⟩)
          · exact T.k22_clean _ _ (Or.inl ⟨by omega, by omega⟩)
          · exact hk_c1_nP.trans hsp_c_f
          · exact (T.k22_symm _ _).trans (hk_c1_nP.trans hsp_c_f)
    have hi_c1 : T.intr (l + 1) = false := by
      obtain ⟨xc, hxc⟩ := T.pSet_nonempty (m := l + 1) (by omega)
      have hdc := (hM1_2 xc (mem_union_left _ (hc1_l.symm ▸ hxc))).symm.trans
        (T.degree_of_mem_pSet ha2 hab hb (by omega) hxc)
      simp only [LRTemplate.pairDegVal_eq_sum] at hdc
      simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show l + 1 + 1 < T.nP by omega,
        ↓reduceIte] at hdc
      cases b : T.intr (l + 1) <;> simp [b] at hdc ⊢; omega
    let k := l - 1
    have hl_eq : k + 1 = l := by dsimp [k, l]; omega
    have hNk : T.nP = 3 * k + 8 := by omega
    have hak : T.a = 2 * k + 4 := by omega
    have hbk : T.b = 2 * k + 6 := by omega
    refine IsClassifiedMax4.of_odd23 (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))) ?_
    refine T.iso_oddString_of_spec (oddLR23_2_wordSpec k) hNk hnS1 hak hbk (fun i hi ↦ ?_)
      (fun i hi j hj ↦ hkc_all i (by omega) j (by omega)) (fun s i hi ↦ ?_)
    · simp only [oddLR23_2_sym_eq_ite]
      split_ifs with h0 hc1 hX h4
      · subst h0; exact hi0
      · subst hc1
        rw [show LRSymbol.internalAt .d0 (k + 2) (3 * k + 8) = false by
          simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false_iff_not]; omega]
        exact (show l + 1 = k + 2 by omega) ▸ hi_c1
      · rcases hX with rfl | rfl
        · rw [show LRSymbol.internalAt .X (2 * k + 4) (3 * k + 8) = false by
            simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false_iff_not]; omega]
          exact hak ▸ hia
        · rw [show LRSymbol.internalAt .X (2 * k + 6) (3 * k + 8) = false by
            simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false_iff_not]; omega]
          exact hbk ▸ hib
      · subst h4
        rw [show LRSymbol.internalAt .d1_2 (3 * k + 7) (3 * k + 8) = true by
            simp only [LRSymbol.internalAt_eq_cases]; rfl,
          show 3 * k + 7 = T.nP - 1 by omega, hin, hc_l, hsp_c_f]; rfl
      · change T.intr i = true
        by_cases ha1' : i = T.a + 1
        · exact ha1' ▸ hia1
        · by_cases hd1' : i = E.d - 1
          · rw [hd1', hid1, hc_l, hsp_c_f]; rfl
          · by_cases hc' : i = E.c
            · rw [hc', hic, hc_l, hsp_c_f]; rfl
            · by_cases h1 : i < E.d - 1
              · simpa [show E.d - 1 - (E.d - 1 - i) = i by omega] using
                  (hmid (E.d - 1 - i) (by omega) (by omega)).1
              · by_cases h2 : i < T.a
                · simpa [show E.c + (i - E.c) = i by omega] using
                    (hmid (i - E.c) (by omega) (by omega)).2.1
                · simpa [show T.nP - 1 - (T.nP - 1 - i) = i by omega] using
                    (hmid (T.nP - 1 - i) (by omega) (by omega)).2.2.1
    · have hs : s = sq := Fin.ext (by have := s.2; have := sq.2; omega); subst hs
      have h34 : 3 * k + 7 = 3 * l + 4 := by omega
      rw [h34]
      by_cases h4 : i = 3 * l + 4
      · simp [h4, hsp_nP_t]
      · by_cases hl' : i = l
        · simp [hl', show ¬ (l = 3 * l + 4) by omega, hsp_d1_f]
        · by_cases hl1' : i = l + 1
          · rw [hl1', decide_eq_false (by omega)]; exact hsp_c1_f
          · by_cases hl2' : i = l + 2
            · rw [hl2', decide_eq_false (by omega)]; exact hsp_c_f
            · simp [h4, hsp_zero_nonbot i (by omega) hl' hl1' hl2' h4]
  · cases hsp_c : T.sp sq (l + 2)
    · exact l12_triple_Pa1_d1_self_t1_deg4_false E hlp1 hnS1 hN ha_l hb_l hd1_l hc1_l hc_l
        hnP_l hi0 hia hib hia1 hmid hic hid1 hin hsp_sq_d1 hsp_sq_nP hk_c1_nP hss_sq0
        hsp_zero_nonbot hkc_zero_nonc1 hM1_4 hsp_c
    · exact l12_triple_Pa1_d1_self_t1_deg4_true E hmax hlp1 hnS1 hN ha_l hb_l hd1_l hc_l
        hnP_l hi0 hia hib hia1 hmid hic hid1 hin hsp_sq_d1 hk_c1_nP hkc_zero_nonc1 hsp_c

include hmax in
/-- **Lemma 5.14** (`main.tex:1408-1480`), `d = ℓ + 1` self-split branch (`B_{j₀ - 1} = U`):
classifies `T.toGraph` into `evenLR23_2`, `oddLR23_2_base`, `oddLR23_2`, `table2Col1`, or
`table2Col2`. -/
theorem StandardEndData.lem_l12_triple_Pa1_d1_self (hd1 : E.d = T.ell + 1) (hb2 : T.b = T.a + 2)
    (hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell - 1) (E.chainClass 0) (T.pSet (T.a + 1)))
    (hK_pos : 0 < E.lp + E.t)
    (hstep0 : E.chainStepDeg 0 = 1)
    (hi0 : T.intr 0 = false) (hia : T.intr T.a = false) (hib : T.intr T.b = false)
    (hia1 : T.intr (T.a + 1) = true)
    (hsp_j1 : IsSplitPair T.toGraph (E.q - T.ell - 1 - 1)
      (E.chainClass 0 ∪ T.pSet (T.a + 1)) (E.chainClass 1)) :
    IsClassifiedMax4 T.toGraph := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, hj0_ge1, hj0_lt, hchain0, _, _, hπ_j0⟩ :=
    E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let j₀ := E.q - T.ell - 1
  let U := E.chainClass 0 ∪ T.pSet (T.a + 1)
  have hp0 : E.d - 1 - T.ell = 0 := by omega
  have hch0_eq : E.chainClass 0 = T.pSet 0 ∪ T.c4 0 := by simpa [hp0] using hchain0
  have hU_no_sing : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∉ U := fun s hm ↦ by
    simp only [U, hch0_eq, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr_14, or_self] at hm
  have hdisj_0_c4 : Disjoint (T.pSet 0) (T.c4 0) :=
    disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
  have hdisj_ch0_a1 : Disjoint (E.chainClass 0) (T.pSet (T.a + 1)) :=
    disjoint_of_mem_colorPartition hsp_j0.mem_left hsp_j0.mem_right hsp_j0.2.1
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
  have hU_ne_univ : U ≠ univ := fun e ↦ by
    obtain ⟨z, hz⟩ := E.chainClass_nonempty (m := 1) hK_pos
    have hm : z ∈ U := e ▸ mem_univ z
    rcases mem_union.1 hm with h0 | ha1
    · exact Finset.disjoint_left.1
        (disjoint_of_mem_colorPartition (hch_j0 1 hK_pos) hsp_j0.mem_left
          (fun h ↦ by have := E.chainClass_inj hK_pos (Nat.zero_le _) h; omega)) hz h0
    · exact Finset.disjoint_left.1
        (disjoint_of_mem_colorPartition (hch_j0 1 hK_pos) hsp_j0.mem_right (fun h ↦ by
          have hc := congrArg Finset.card h; have := E.card_chainClass_ge_three (m := 1) hK_pos
          rw [T.card_pSet (by omega)] at hc; omega)) hz ha1
  obtain ⟨hj0_ge2, _, hsame_U⟩ : 2 ≤ j₀ ∧ U ≠ univ ∧
      ∀ x ∈ U, ∀ y ∈ U, T.toGraph.degree x = T.toGraph.degree y := by
    rcases isSplitPair_dichotomy hT.isLR hj0_ge1 (by omega) hsp_j0 with
      ⟨_, hu, _⟩ | ⟨h2, hne, hsame⟩
    · exact absurd hu hU_ne_univ
    · exact ⟨h2, hne, hsame⟩
  have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, _, hCr_j1, hπ_j1⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj1_lt (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0)
  rw [Nat.add_sub_cancel, show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] at hπ_j1
  have hCr_j1' : splitClass hT.isLR (j₀ - 1) hj1_lt = U := by convert hCr_j1 using 2; omega
  have hU_mem : U ∈ colorPartition T.toGraph (j₀ - 1) := by rw [hπ_j1]; exact mem_insert_self _ _
  have hch_mem_j1 : ∀ k, 1 ≤ k → k ≤ E.lp + E.t →
      E.chainClass k ∈ colorPartition T.toGraph (j₀ - 1) := fun k hk1 hk2 ↦ by
    rw [hπ_j1]
    refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hch_j0 k hk2⟩⟩)
    · have hc := congrArg Finset.card e; have := E.card_chainClass_ge_three (m := k) hk2
      rw [T.card_pSet (by omega)] at hc; omega
    · have := E.chainClass_inj hk2 (Nat.zero_le _) e; omega
  have hU_ne_ch : ∀ k, 1 ≤ k → k ≤ E.lp + E.t → U ≠ E.chainClass k := fun k hk1 hk2 e ↦ by
    have hc := congrArg Finset.card e
    rw [card_union_of_disjoint hdisj_ch0_a1, E.chainClass_card (Nat.zero_le _),
      E.chainClass_card hk2, T.card_pSet (by omega)] at hc
    split_ifs at hc <;> omega
  -- Prove `spCount (a + 1) = 0`, `k22Count (a + 1) = 0`, and `deg(U) = 3`!
  have hsp_zero_U : ∀ s : Fin T.nS, E.singQ ≠ some s →
      T.sp s 0 = false ∧ T.sp s T.a = false ∧ T.sp s T.b = false ∧
      T.sp s (T.a + 1) = false := fun s hnq ↦ by
    have hs_j1 : T.singSet s ∈ colorPartition T.toGraph (j₀ - 1) := by
      have hs_j0 : T.singSet s ∈ colorPartition T.toGraph j₀ := by
        rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
          mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hnq⟩, rfl⟩
      rw [hπ_j1]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr_14 T s (T.a + 1)
          (e ▸ mem_singleton_self _),
        mem_erase.2 ⟨fun e ↦ by
          have hc := congrArg Finset.card e; have := E.card_chainClass_ge_three (m :=
            0) (Nat.zero_le _)
          rw [T.card_singSet] at hc; omega, hs_j0⟩⟩)
    have hbal : IsBalancedWrt T.toGraph U (T.singSet s) := by
      by_contra hnb
      have hu := (isBalancedWrt_or_isUnbalancedWrt
        ⟨(T.pSet_nonempty (m := T.a + 1) (by omega)).choose,
         mem_union_right _ (T.pSet_nonempty (m :=
           T.a + 1) (by omega)).choose_spec⟩ _).resolve_left hnb
      have hiff := ((lem_work_backwards hT.isLR hT.hcard_gt1 hj1_lt).2
        (by dsimp [j₀]; omega) hsp_j1).1 (T.singSet s) hs_j1
      rw [hCr_j1'] at hiff
      rcases hiff.1 hu with e | e
      · exact hU_no_sing s (by dsimp only [U]; rw [← e]; exact mem_singleton_self _)
      · have hc := congrArg Finset.card e; have := E.card_chainClass_ge_three (m := 1) hK_pos
        rw [T.card_singSet] at hc; omega
    obtain ⟨_, d, fd⟩ := isBalancedWrt_iff.1 hbal
    obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
    obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := T.a) (by omega)
    obtain ⟨xb, hxb⟩ := T.pSet_nonempty (m := T.b) (by omega)
    obtain ⟨xa1, hxa1⟩ := T.pSet_nonempty (m := T.a + 1) (by omega)
    have e0 := (fd x0 (mem_union_left _ (hch0_eq ▸ mem_union_left _ hx0))).symm.trans
      ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s).1).2 x0 hx0)
    have ea :=
      (fd xa (mem_union_left _ (hch0_eq ▸ mem_union_right _ (mem_union_left _ hxa)))).symm.trans
        ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
          T.a) (by omega) s).1).2 xa hxa)
    have eb :=
      (fd xb (mem_union_left _ (hch0_eq ▸ mem_union_right _ (mem_union_right _ hxb)))).symm.trans
        ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i :=
          T.b) (by omega) s).1).2 xb hxb)
    have ea1 := (fd xa1 (mem_union_right _ hxa1)).symm.trans
      ((classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s).1).2
        xa1 hxa1)
    have hd0 : d = 0 := by
      by_contra hne
      have hd1 : d = 1 := by cases b : T.sp s 0 <;> simp [b] at e0 <;> omega
      have h0t : T.sp s 0 = true := by cases b : T.sp s 0 <;> simp [b, hd1] at e0 ⊢
      have hat : T.sp s T.a = true := by cases b : T.sp s T.a <;> simp [b, hd1] at ea ⊢
      have hbt : T.sp s T.b = true := by cases b : T.sp s T.b <;> simp [b, hd1] at eb ⊢
      have hsub : ({0, T.a, T.b} : Finset ℕ) ⊆ (range T.nP).filter (fun i ↦ T.sp s i) := by
        intro i hi; simp only [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> exact mem_filter.2 ⟨mem_range.2 (by omega),
          by assumption⟩
      have hle := card_le_card hsub
      rw [card_insert_of_notMem (by simp; omega), card_pair (by omega)] at hle
      have hd_s := T.degree_sing_eq ha2 hab s; have := hmax (.inr s)
      simp only [LRTemplate.singPairCount_eq_card] at hd_s; omega
    exact ⟨by cases b : T.sp s 0 <;> simp [b, hd0] at e0 ⊢,
      by cases b : T.sp s T.a <;> simp [b, hd0] at ea ⊢,
      by cases b : T.sp s T.b <;> simp [b, hd0] at eb ⊢,
      by cases b : T.sp s (T.a + 1) <;> simp [b, hd0] at ea1 ⊢⟩
  have hsp_sq_a1 : ∀ sq : Fin T.nS, E.singQ = some sq → T.sp sq (T.a + 1) = false := fun sq hsq ↦ by
    have ht1 : E.t = 1 := (E.ht1_spec sq hsq).1
    have hM1_eq : E.chainClass (E.lp + 1) = T.pSet (E.c - 1) ∪ T.singSet sq := by
      simp [StandardEndData.chainClass_eq_ite, show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq]
    have hne_end : T.pSet (T.a + 1) ≠ E.chainClass (E.lp + 1) := fun e ↦ by
      have hc := congrArg Finset.card e; have := E.card_chainClass_ge_three (m :=
        E.lp + 1) (by omega)
      rw [T.card_pSet (by omega)] at hc; omega
    have hne_lp : T.pSet (T.a + 1) ≠ E.chainClass E.lp := fun e ↦ by
      have hc := congrArg Finset.card e; have := E.card_chainClass_ge_three (m := E.lp) (by omega)
      rw [T.card_pSet (by omega)] at hc; omega
    have gz := (E.chainClass_end_non_singleton_zero hmax (j := j₀) (by dsimp [j₀]; omega) ht1
      hch_j0 hsp_j0.mem_right (fun y hy ↦ by
        have hPa1_q1 : T.pSet (T.a + 1) ∈ colorPartition T.toGraph (E.q - 1) := by
          rw [E.partition_q_pred]
          exact mem_union_left _ <| mem_union_right _ <| mem_image.2 ⟨T.a + 1,
            mem_filter.2 ⟨mem_range.2 (by omega), Or.inr (by omega)⟩, rfl⟩
        rw [eq_colorClass_of_mem hPa1_q1 hy, T.card_pSet (by omega)])
      hne_lp hne_end).2
    rw [hM1_eq] at gz
    obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a + 1) (by omega)
    have h0 := (classDeg_eq_some_iff.1 gz).2 x hx
    rw [degInto_union (T.pSet_disjoint_singSet _ _),
      (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) sq).1).2
        x hx] at h0
    cases b : T.sp sq (T.a + 1) <;> simp [b] at h0 ⊢
  have hspca1 : T.spCount (T.a + 1) = 0 := (T.spCount_eq_zero_iff (T.a + 1)).2 fun s ↦ by
    by_cases hnq : E.singQ = some s
    · exact hsp_sq_a1 s hnq
    · exact (hsp_zero_U s hnq).2.2.2
  have hkc_a1 : T.k22Count (T.a + 1) = 0 := by
    obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a + 1) (by omega)
    have hd := (T.degree_of_mem_pSet ha2 hab hb (by omega) hx).symm.trans_le (hmax x)
    simp only [LRTemplate.pairDegVal_eq_sum] at hd
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show T.a + 1 + 1 < T.nP by omega, ↓reduceIte,
      show T.a + 1 ≠ T.a by omega, show T.a + 1 ≠ T.b by omega,
      or_self, hia1, Bool.toNat_true, hspca1] at hd
    omega
  have hdeg_Pa1 : ∀ x ∈ T.pSet (T.a + 1), T.toGraph.degree x = 3 := fun x hx ↦ by
    rw [T.degree_of_mem_pSet ha2 hab hb (by omega) hx]
    simp only [LRTemplate.pairDegVal_eq_sum]
    simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show T.a + 1 + 1 < T.nP by omega, ↓reduceIte,
      show T.a + 1 ≠ T.a by omega, show T.a + 1 ≠ T.b by omega,
      or_self, hia1, Bool.toNat_true, hkc_a1, hspca1]
  have hdeg_U : ∀ x ∈ U, T.toGraph.degree x = 3 := fun x hx ↦ by
    obtain ⟨xa1, hxa1⟩ := T.pSet_nonempty (m := T.a + 1) (by omega)
    exact (hsame_U x hx xa1 (mem_union_right _ hxa1)).trans (hdeg_Pa1 xa1 hxa1)
  have hU_cl : ∀ x ∈ U, degInto T.toGraph (U ∪ E.chainClass 1) x = 3 := fun x hx ↦ by
    have hdisj_U1 : Disjoint U (E.chainClass 1) :=
      disjoint_of_mem_colorPartition hU_mem (hch_mem_j1 1 le_rfl hK_pos) (hU_ne_ch 1 le_rfl hK_pos)
    rw [degInto_union hdisj_U1]
    rcases mem_union.1 hx with h0 | ha1
    · have gch0_U : classDeg T.toGraph (E.chainClass 0) U = some 2 := by
        rw [hch0_eq]
        refine classDeg_union_left ?_ ?_
        · have g1 : classDeg T.toGraph (T.pSet 0) (E.chainClass 0) = some 2 := by
            rw [hch0_eq]; simpa [hi0] using classDeg_union_right hdisj_0_c4
              (T.classDeg_pSet_self ha2 hab (i := 0) (by omega))
              (T.classDeg_P0_c4_zero ha2 hab hb).1
          have g2 : classDeg T.toGraph (T.pSet 0) (T.pSet (T.a + 1)) = some 0 := by
            simpa [(hT.k22_zero_at_zero hmax (T.a + 1)).1] using
              T.classDeg_pSet_k22 ha2 hab (i := 0) (j := T.a + 1)
                (by omega) (by omega) (by omega) (by omega) (by omega)
          exact classDeg_union_right hdisj_ch0_a1 g1 g2
        · have g1 : classDeg T.toGraph (T.c4 0) (E.chainClass 0) = some 1 := by
            rw [hch0_eq]
            refine classDeg_union_left ?_ ?_
            · simpa [hia, (hT.k22_zero_at_a hmax T.b).1] using classDeg_union_right hdisj_0_c4
                (T.classDeg_pSet_P0 ha2 hab hb (Or.inl rfl))
                (classDeg_union_right (T.pSet_disjoint (by omega))
                  (T.classDeg_pSet_self ha2 hab (i := T.a) (by omega))
                  (T.classDeg_pSet_k22 ha2 hab (i := T.a) (j := T.b)
                    (by omega) (by omega) (by omega) (by omega) (by omega)))
            · simpa [hib, (hT.k22_zero_at_a hmax T.b).2] using classDeg_union_right hdisj_0_c4
                (T.classDeg_pSet_P0 ha2 hab hb (Or.inr rfl))
                (classDeg_union_right (T.pSet_disjoint (by omega))
                  (T.classDeg_pSet_k22 ha2 hab (i := T.b) (j := T.a)
                    (by omega) (by omega) (by omega) (by omega) (by omega))
                  (T.classDeg_pSet_self ha2 hab (i := T.b) (by omega)))
          have g2 : classDeg T.toGraph (T.c4 0) (T.pSet (T.a + 1)) = some 1 :=
            classDeg_union_left
              (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl rfl))
              (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr (by omega)))
          exact classDeg_union_right hdisj_ch0_a1 g1 g2
      rw [(classDeg_eq_some_iff.1 gch0_U).2 x h0,
        (classDeg_eq_some_iff.1 (E.chainClass_consec hmax (m := 0) hK_pos).1).2 x h0, hstep0]
    · have g_a1_U : classDeg T.toGraph (T.pSet (T.a + 1)) U = some 3 := by
        have g1 : classDeg T.toGraph (T.pSet (T.a + 1)) (E.chainClass 0) = some 2 := by
          rw [hch0_eq]
          simpa [(hT.k22_zero_at_zero hmax (T.a + 1)).2] using classDeg_union_right hdisj_0_c4
            (T.classDeg_pSet_k22 ha2 hab (i := T.a + 1) (j := 0)
              (by omega) (by omega) (by omega) (by omega) (by omega))
            (classDeg_union_right (T.pSet_disjoint (by omega))
              (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr rfl))
              (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl (by omega))))
        simpa [hia1] using classDeg_union_right hdisj_ch0_a1 g1
          (T.classDeg_pSet_self ha2 hab (i := T.a + 1) (by omega))
      have h3 := (classDeg_eq_some_iff.1 g_a1_U).2 x ha1
      have hle := degInto_le_degree (G := T.toGraph) (U ∪ E.chainClass 1) x
      rw [degInto_union hdisj_U1, h3] at hle
      have := hdeg_Pa1 x ha1; omega
  have hU_zero : ∀ C ∈ colorPartition T.toGraph (j₀ - 1),
      C ≠ U → C ≠ E.chainClass 1 → classDeg T.toGraph U C = some 0 := fun C hC hnU hn1 ↦
    classDeg_eq_some_iff.2 ⟨(T.pSet_nonempty (m := T.a + 1) (by omega)).mono subset_union_right,
      fun x hx ↦ (adj_mem_and_degInto_zero_of_degInto_eq_degree
        ((hU_cl x hx).trans (hdeg_U x hx).symm)).2 C
        (disjoint_union_left.2 ⟨disjoint_of_mem_colorPartition hU_mem hC hnU.symm,
          disjoint_of_mem_colorPartition (hch_mem_j1 1 le_rfl hK_pos) hC hn1.symm⟩)⟩
  by_cases hlp0 : E.lp = 0
  · -- **`E.lp = 0, E.t = 1`** (`T.ell = 0, a = 2, b = 4, nP = 5`) → `oddLR23_2_base`/`table2Col2 0`
    have ht1 : E.t = 1 := by have := E.ht; omega
    have hnP5 : T.nP = 5 := by omega
    have ha_2 : T.a = 2 := by omega
    have hb_4 : T.b = 4 := by omega
    have hc2 : E.c = 2 := by omega
    obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
    have hspec := E.ht1_spec sq hsq
    have hsp_sq2 : T.sp sq 2 = false := by
      cases b : T.sp sq 2
      · rfl
      · simp [StandardEndData.chainStepDeg_eq_ite, hlp0, hsq, hc2, b] at hstep0
    have hsp_sq4 : T.sp sq 4 = true := by
      have := hspec.2.2.2.2.2.1; rw [show T.nP - 1 = 4 by omega, hc2, hsp_sq2] at this; exact this
    have hsp_sq0 : T.sp sq 0 = false := by
      have := hspec.2.2.2.2.2.2.1; rw [show E.d - 1 = 0 by omega, hc2, hsp_sq2] at this; exact this
    have hk14 : T.k22 1 4 = false := by
      have := hspec.2.2.2.2.1
      simpa [show E.c - 1 = 1 by omega, show T.nP - 1 = 4 by omega, hc2, hsp_sq2] using this
    let M1 := T.pSet 1 ∪ T.singSet sq
    have hch1_eq : E.chainClass 1 = M1 := by
      simp [StandardEndData.chainClass_eq_ite, hlp0, show E.c - 1 = 1 by omega, hsq, M1]
    rw [hch1_eq] at hsp_j1 hU_cl
    rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega)
        (by dsimp [j₀]; omega : j₀ - 1 < Fintype.card (LRVertex T)) hsp_j1 with
      ⟨_, huniv, hdiff⟩ | ⟨hj1_ge2, _, hsame⟩
    · have hnS1 : T.nS = 1 := by
        have hpos := Fin.pos sq
        by_contra hne1
        obtain ⟨s', hs'_ne⟩ : ∃ s' : Fin T.nS, s' ≠ sq := by
          by_cases h0 : sq.1 = 0
          · exact ⟨⟨1, by omega⟩, fun e ↦ by have := congrArg Fin.val e; simp [h0] at this⟩
          · exact ⟨⟨0, by omega⟩, fun e ↦ h0 (congrArg Fin.val e).symm⟩
        have hm : (.inr s' : LRVertex T) ∈ U ∪ M1 := huniv ▸ mem_univ _
        rcases mem_union.1 hm with hU' | hM
        · exact hU_no_sing s' hU'
        · rcases mem_union.1 hM with hp | hs
          · exact not_mem_pSet_inr_14 T s' _ hp
          · exact hs'_ne (Sum.inr.inj (mem_singleton.1 hs))
      have hss_sq0 : T.singSingCount sq = 0 := by
        simp only [LRTemplate.singSingCount_eq_card]
        rw [card_eq_zero, filter_eq_empty_iff]
        intro s' _; have : s' = sq := Fin.ext (by have := s'.2; have := sq.2; omega)
        subst this; simp [T.singEdge_irrefl]
      have hM1_deg : ∀ y ∈ M1, T.toGraph.degree y = T.toGraph.degree (.inr sq) := fun y hy ↦ by
        obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
        have hx0U : x0 ∈ U := mem_union_left _ (hch0_eq ▸ mem_union_left _ hx0)
        have hsq_M1 : (.inr sq : LRVertex T) ∈ M1 := mem_union_right _ (mem_singleton_self _)
        have hdy : T.toGraph.degree y ≠ 3 := fun e ↦
          hdiff x0 hx0U y hy ((hdeg_U x0 hx0U).trans e.symm)
        have hdsq : T.toGraph.degree (.inr sq) ≠ 3 := fun e ↦
          hdiff x0 hx0U (.inr sq) hsq_M1 ((hdeg_U x0 hx0U).trans e.symm)
        have hle_y := hmax y; have hle_sq := hmax (.inr sq)
        have hge_y : 2 ≤ T.toGraph.degree y := by
          rcases mem_union.1 hy with hp | hs
          · rw [T.degree_of_mem_pSet ha2 hab hb (by omega) hp]
            simp only [LRTemplate.pairDegVal_eq_sum]
            simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 1 + 1 < T.nP by omega,
              ↓reduceIte]; omega
          · rw [mem_singleton.1 hs, T.degree_sing_eq ha2 hab sq]
            have : 1 ≤ T.singPairCount sq := card_pos.2 ⟨4, mem_filter.2 ⟨mem_range.2 (by omega),
              hsp_sq4⟩⟩
            omega
        have hge_sq : 2 ≤ T.toGraph.degree (.inr sq) := by
          rw [T.degree_sing_eq ha2 hab sq]
          have : 1 ≤ T.singPairCount sq := card_pos.2 ⟨4, mem_filter.2 ⟨mem_range.2 (by omega),
            hsp_sq4⟩⟩
          omega
        by_contra hne
        exact not_three_degrees_of_isLongRefinement hT.isLR (u₁ := x0) (u₂ := y) (u₃ := .inr sq)
          (by rw [hdeg_U x0 hx0U]; exact hdy.symm)
          (by rw [hdeg_U x0 hx0U]; exact hdsq.symm) hne
      have hkc_all5 : ∀ i < 5, ∀ j < 5, T.k22 i j = false := fun i hi j hj ↦ by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
          rfl | rfl | rfl | rfl | rfl
        · exact (hT.k22_zero_at_zero hmax j).1
        · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
            rfl | rfl | rfl | rfl | rfl
          · exact (hT.k22_zero_at_zero hmax 1).2
          · exact T.k22_clean 1 1 (Or.inl ⟨by omega, by omega⟩)
          · exact T.k22_clean 1 2 (Or.inl ⟨by omega, by omega⟩)
          · exact (T.k22_symm 1 3).trans
              ((T.k22Count_eq_zero_iff 3).1 ((show T.a + 1 = 3 by omega) ▸ hkc_a1) 1)
          · exact hk14
        · exact ha_2 ▸ (hT.k22_zero_at_a hmax j).1
        · exact (T.k22Count_eq_zero_iff 3).1 ((show T.a + 1 = 3 by omega) ▸ hkc_a1) j
        · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
            rfl | rfl | rfl | rfl | rfl
          · exact (hT.k22_zero_at_zero hmax 4).2
          · exact (T.k22_symm 4 1).trans hk14
          · exact ha_2 ▸ (hT.k22_zero_at_a hmax 4).2
          · exact (T.k22_symm 4 3).trans
              ((T.k22Count_eq_zero_iff 3).1 ((show T.a + 1 = 3 by omega) ▸ hkc_a1) 4)
          · exact T.k22_clean 4 4 (Or.inl ⟨by omega, by omega⟩)
      obtain ⟨x₁, hx₁⟩ := T.pSet_nonempty (m := 1) (by omega)
      have hd1_eq : T.toGraph.degree x₁ = T.toGraph.degree (.inr sq) :=
        hM1_deg x₁ (mem_union_left _ hx₁)
      rw [T.degree_of_mem_pSet ha2 hab hb (by omega) hx₁, T.degree_sing_eq ha2 hab sq,
        hss_sq0, add_zero] at hd1_eq
      simp only [LRTemplate.pairDegVal_eq_sum] at hd1_eq
      simp only [Nat.zero_lt_succ, Nat.succ_ne_zero, show 1 + 1 < T.nP by omega, ↓reduceIte,
        show 1 ≠ T.a by omega, show 1 ≠ T.b by omega, or_self,
        (T.k22Count_eq_zero_iff 1).2 (fun j ↦ by
          by_cases hj : j < 5
          · exact hkc_all5 1 (by decide) j hj
          · simp [LRTemplate.k22_eq_dite, show ¬ (j < T.nP) by omega])] at hd1_eq
      cases hsp1 : T.sp sq 1
      · -- `sp sq 1 = false` → `oddLR23_2_base` (`S 0 X 1 X_2`)!
        have hspc_sq1 : T.singPairCount sq = 1 := by
          have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {4} := by
            ext i; simp only [mem_filter, mem_range, mem_singleton]
            refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_sq4⟩⟩
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
              rfl | rfl | rfl | rfl | rfl
            · rw [hsp_sq0] at hs; cases hs
            · rw [hsp1] at hs; cases hs
            · rw [hsp_sq2] at hs; cases hs
            · rw [show (3 : ℕ) = T.a + 1 by omega, hsp_sq_a1 sq hsq] at hs; cases hs
            · rfl
          simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
        have hspc_1_0 : T.spCount 1 = 0 := (T.spCount_eq_zero_iff 1).2 fun s ↦ by
          have : s = sq := Fin.ext (by have := s.2; have := sq.2; omega); exact this ▸ hsp1
        have hi1 : T.intr 1 = false := by
          rw [hspc_sq1, hspc_1_0] at hd1_eq
          cases b : T.intr 1 <;> simp [b] at hd1_eq ⊢
        refine IsClassifiedMax4.of_odd23 (Or.inr (Or.inl rfl)) ?_
        refine ⟨T.isoOfOneSing (by rw [hnP5]; decide) hnS1
          (by decide) (by rw [ha_2]; decide) (by rw [hb_4]; decide) (fun i hi ↦ ?_)
          (fun i hi j hj ↦ ?_) (fun i hi ↦ ?_)⟩
        · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl
          · rw [hi0]; rfl
          · rw [hi1]; rfl
          · rw [show T.intr 2 = false from ha_2 ▸ hia]; rfl
          · rw [show T.intr 3 = true from (show T.a + 1 = 3 by omega) ▸ hia1]; rfl
          · rw [show T.intr 4 = false from hb_4 ▸ hib]; rfl
        · rw [hkc_all5 i (by omega) j (by omega)]
          simp only [LRTemplate.k22_eq_dite]
          split_ifs <;> rfl
        · have h0sq : (⟨0, by omega⟩ : Fin T.nS) = sq := Fin.ext (by have := sq.2; omega)
          rw [h0sq]
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl
          · rw [hsp_sq0]; rfl
          · rw [hsp1]; rfl
          · rw [hsp_sq2]; rfl
          · rw [show T.sp sq 3 = false from (show T.a + 1 = 3 by omega) ▸ hsp_sq_a1 sq hsq]; rfl
          · rw [hsp_sq4]; rfl
      · -- `sp sq 1 = true` → `table2Col2 0`!
        have hspc_sq2 : T.singPairCount sq = 2 := by
          have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {1, 4} := by
            ext i; simp only [mem_filter, mem_range, mem_insert, mem_singleton]
            refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ?_⟩
            · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
                rfl | rfl | rfl | rfl | rfl
              · rw [hsp_sq0] at hs; cases hs
              · exact Or.inl rfl
              · rw [hsp_sq2] at hs; cases hs
              · rw [show (3 : ℕ) = T.a + 1 by omega, hsp_sq_a1 sq hsq] at hs; cases hs
              · exact Or.inr rfl
            · rcases h with rfl | rfl; exacts [⟨by omega, hsp1⟩, ⟨by omega, hsp_sq4⟩]
          simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_pair (by decide)]
        have hspc_1_1 : T.spCount 1 = 1 := by
          have f : univ.filter (fun s : Fin T.nS ↦ T.sp s 1) = {sq} :=
            eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp1⟩,
              fun s _ ↦ Fin.ext (by have := s.2; have := sq.2; omega)⟩
          simp only [LRTemplate.spCount_eq_card]; rw [f, card_singleton]
        have hi1 : T.intr 1 = true := by
          rw [hspc_sq2, hspc_1_1] at hd1_eq
          cases b : T.intr 1 <;> simp [b] at hd1_eq ⊢
        refine IsClassifiedMax4.of_infinite34 (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, rfl⟩)))) ?_
        simp only [table2Col2_eq_mk]
        exact T.iso_mkLRTemplate hnP5 ha_2 hb_4 (finCongr hnS1)
          (fun i hi ↦ by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
              rfl | rfl | rfl | rfl | rfl
            · simp [hi0]
            · simp [hi1]
            · simpa [ha_2] using hia
            · simpa [ha_2] using hia1
            · simpa [hb_4] using hib)
          (fun i hi j hj _ ↦ by simpa using hkc_all5 i hi j hj)
          (fun s i hi ↦ by
            have hs : s = sq := Fin.ext (by have := s.2; have := sq.2; omega); subst hs
            have h0 : ((finCongr hnS1) s).1 = 0 := by have := ((finCongr hnS1) s).2; omega
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
              rfl | rfl | rfl | rfl | rfl
            · simp [hsp_sq0]
            · simp [hsp1]
            · simp [hsp_sq2]
            · rw [show (3 : ℕ) = T.a + 1 by omega, hsp_sq_a1 s hsq]; simp [ha_2]
            · simp [hsp_sq4])
          (fun s₁ s₂ hne ↦ by exfalso; exact hne (Fin.ext (by have := s₁.2; have := s₂.2; omega)))
    · -- `U ∪ M1 ≠ univ` → `deg(M1) = 3`, refuted by `not_extra_sing_of_deg3_split_M1`!
      exfalso
      have hdeg_Cr : ∀ x ∈ U ∪ M1, T.toGraph.degree x = 3 := fun x hx ↦ by
        obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
        exact (hsame x hx x0 (mem_union_left _ (mem_union_left _
          (hch0_eq ▸ mem_union_left _ hx0)))).trans
          (hdeg_U x0 (mem_union_left _ (hch0_eq ▸ mem_union_left _ hx0)))
      exact E.not_extra_sing_of_deg3_split_M1 hmax (r := j₀ - 2) (by dsimp [j₀]; omega)
        (by dsimp [j₀]; omega) hsq (Other := ∅)
        (by simpa [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega, show E.c - 1 = 1 by omega]
          using hsp_j1)
        (Or.inl rfl)
        (fun i hi x hx ↦ by
          rw [union_empty]
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
            rfl | rfl | rfl | rfl | rfl
          · exact mem_union_left _ (mem_union_left _ (hch0_eq ▸ mem_union_left _ hx))
          · exact mem_union_right _ (mem_union_left _ (by rwa [show E.c - 1 = 1 by omega]))
          · exact mem_union_left _ (mem_union_left _ (hch0_eq ▸ mem_union_right _
              (mem_union_left _ (ha_2.symm ▸ hx))))
          · exact mem_union_left _ (mem_union_right _ ((show T.a + 1 = 3 by omega).symm ▸ hx))
          · exact mem_union_left _ (mem_union_left _ (hch0_eq ▸ mem_union_right _
              (mem_union_right _ (hb_4.symm ▸ hx)))))
        (fun s hs ↦ by
          rcases mem_union.1 hs with hU' | hM
          · exact absurd hU' (hU_no_sing s)
          · rcases mem_union.1 hM with hp | hss
            · exact absurd hp (not_mem_pSet_inr_14 T s _)
            · exact Sum.inr.inj (mem_singleton.1 hss))
        (fun s hs ↦ absurd hs (notMem_empty _))
        (fun x hx ↦ by rw [show E.c - 1 = 1 by omega] at hx; exact hdeg_Cr x hx)
        (fun u hu ↦ by rw [union_empty, show E.c - 1 = 1 by omega]; exact hU_cl u hu)
        (fun z hz ↦ absurd hz (notMem_empty _))
  · -- **`1 ≤ E.lp`**: apply `E.terminal_of_one_chain` at `j = j₀ - 1, m₀ = 1, A_j = U`!
    have hlp1 : 1 ≤ E.lp := by omega
    have hBm1_zero : 1 < E.lp + E.t → ∀ C ∈ colorPartition T.toGraph (j₀ - 1),
        C ≠ U → C ≠ E.chainClass 1 → C ≠ E.chainClass 2 →
        classDeg T.toGraph (E.chainClass 1) C = some 0 := fun hlt C hC hnU hn1 hn2 ↦ by
      have hC_j0 : C ∈ colorPartition T.toGraph j₀ := by
        rw [hπ_j1, mem_insert] at hC
        rcases hC with rfl | hCe
        · exact absurd rfl hnU
        · exact (mem_erase.1 (mem_erase.1 hCe).2).2
      have hne0 : C ≠ E.chainClass 0 := by
        rw [hπ_j1, mem_insert] at hC
        rcases hC with rfl | hCe
        · exact absurd rfl hnU
        · exact (mem_erase.1 (mem_erase.1 hCe).2).1
      exact (E.chainClass_other_zero hmax (j := j₀) (by dsimp [j₀]; omega) hch_j0
        le_rfl hlp1 hC_j0 hne0 hn1 (fun _ ↦ hn2)).1
    have hpairs : ∀ i < T.nP, T.pSet i ⊆ E.oneChainSet U 1 (E.lp + E.t) := fun i hi x hx ↦ by
      by_cases h0 : i = 0
      · subst h0; exact mem_union_left _ (mem_union_left _ (hch0_eq ▸ mem_union_left _ hx))
      · by_cases hab' : i = T.a ∨ i = T.b
        · rcases hab' with rfl | rfl
          · exact mem_union_left _ (mem_union_left _ (hch0_eq ▸ mem_union_right _
              (mem_union_left _ hx)))
          · exact mem_union_left _ (mem_union_left _ (hch0_eq ▸ mem_union_right _
              (mem_union_right _ hx)))
        · by_cases ha1' : i = T.a + 1
          · subst ha1'; exact mem_union_left _ (mem_union_right _ hx)
          · by_cases hc1 : E.t = 1 ∧ i = E.c - 1
            · obtain ⟨ht1, rfl⟩ := hc1
              obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
              have hch_end : E.chainClass (E.lp + 1) = T.pSet (E.c - 1) ∪ T.singSet sq := by
                simp [StandardEndData.chainClass_eq_ite, show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq]
              exact mem_union_right _ (mem_biUnion.2 ⟨E.lp + 1, mem_Icc.2 ⟨by omega, by omega⟩,
                hch_end ▸ mem_union_left _ hx⟩)
            · have h_in_c6 : ∃ h < E.lp, x ∈ T.c6 E.d E.c h := by
                by_cases h1 : i < E.d
                · refine ⟨E.d - 1 - i, by omega, ?_⟩
                  exact mem_union_left _ (by rwa [show E.d - 1 - (E.d - 1 - i) = i by omega])
                · by_cases h2 : i < T.a
                  · refine ⟨i - E.c, by have := E.ht; omega, ?_⟩
                    exact mem_union_right _ (mem_union_left _
                      (by rwa [show E.c + (i - E.c) = i by have := E.ht; omega]))
                  · refine ⟨T.nP - 1 - i, by omega, ?_⟩
                    exact mem_union_right _ (mem_union_right _
                      (by rwa [show T.nP - 1 - (T.nP - 1 - i) = i by omega]))
              obtain ⟨h, hh, hx6⟩ := h_in_c6
              have hm_eq : E.chainClass (E.lp - h) = T.c6 E.d E.c h := by
                simp [StandardEndData.chainClass_eq_ite, show E.lp - h ≤ E.lp by omega,
                  show E.lp - (E.lp - h) = h by omega]
              exact mem_union_right _ (mem_biUnion.2 ⟨E.lp - h, mem_Icc.2 ⟨by omega, by omega⟩,
                hm_eq ▸ hx6⟩)
    obtain ⟨hmid, hterm⟩ := E.terminal_of_one_chain hmax (j := j₀ - 1) (m₀ := 1)
      (by dsimp [j₀]; omega) (by dsimp [j₀]; omega) le_rfl hlp1 hK_pos
      hU_mem hch_mem_j1 hU_ne_ch hsp_j1 hU_zero hBm1_zero hdeg_U hU_no_sing hpairs
    rcases hterm with
      ⟨ht0, _, hnS0, _, hic1, hic, hin, hkc_c1, hkc_c, hkc_n⟩ |
      ⟨ht1, sq, hsq, hnS1, _, hM1_deg24, hbot⟩
    · -- **`E.t = 0`** → `evenLR23_2 (E.lp - 1)`!
      let k := E.lp - 1
      have hN : T.nP = 3 * k + 7 := by dsimp [k]; omega
      have ha_k : T.a = 2 * k + 3 := by dsimp [k]; omega
      have hb_k : T.b = 2 * k + 5 := by dsimp [k]; omega
      have hkc_all : ∀ i < 3 * k + 7, T.k22Count i = 0 := fun i hi ↦ by
        by_cases h0 : i = 0
        · exact h0 ▸ (T.k22Count_eq_zero_iff 0).2 fun j ↦ (hT.k22_zero_at_zero hmax j).1
        · by_cases ha' : i = T.a
          · exact ha' ▸ (T.k22Count_eq_zero_iff T.a).2 fun j ↦ (hT.k22_zero_at_a hmax j).1
          · by_cases ha1' : i = T.a + 1
            · exact ha1' ▸ hkc_a1
            · by_cases hb' : i = T.b
              · exact hb' ▸ (T.k22Count_eq_zero_iff T.b).2 fun j ↦
                  (hT.k22_zero_at_b_of_ell_pos hmax (by omega) j).1
              · by_cases hb0 : i = E.c - 1 ∨ i = E.c ∨ i = T.nP - 1
                · rcases hb0 with rfl | rfl | rfl; exacts [hkc_c1, hkc_c, hkc_n]
                · by_cases h1 : i < E.d - 1
                  · simpa [show E.d - 1 - (E.d - 1 - i) = i by omega] using
                      (hmid (E.d - 1 - i) (by omega) (by omega)).2.2.2.1
                  · by_cases h2 : i < T.a
                    · simpa [show E.c + (i - E.c) = i by omega] using
                        (hmid (i - E.c) (by omega) (by omega)).2.2.2.2.1
                    · simpa [show T.nP - 1 - (T.nP - 1 - i) = i by omega] using
                        (hmid (T.nP - 1 - i) (by omega) (by omega)).2.2.2.2.2.1
      refine IsClassifiedMax4.of_even23 (Or.inr (Or.inl ⟨k, rfl⟩)) ?_
      refine T.iso_evenString_of_spec (evenLR23_2_wordSpec k) hN hnS0 ha_k hb_k (fun i hi ↦ ?_)
        (fun i hi j _ ↦ (T.k22Count_eq_zero_iff i).1 (hkc_all i hi) j)
      simp only [evenLR23_2_sym_eq_ite]
      split_ifs with h0 h0s hX
      · subst h0; exact hi0
      · rcases h0s with rfl | rfl | rfl
        · rw [show LRSymbol.internalAt .d0 (k + 1) (3 * k + 7) = false by
            simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false_iff_not]; omega]
          exact (show E.c - 1 = k + 1 by dsimp [k]; omega) ▸ hic1
        · rw [show LRSymbol.internalAt .d0 (k + 2) (3 * k + 7) = false by
            simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false_iff_not]; omega]
          exact (show E.c = k + 2 by dsimp [k]; omega) ▸ hic
        · rw [show LRSymbol.internalAt .d0 (3 * k + 6) (3 * k + 7) = true by
            simp only [LRSymbol.internalAt_eq_cases]; rfl]
          exact (show T.nP - 1 = 3 * k + 6 by dsimp [k]; omega) ▸ hin
      · rcases hX with rfl | rfl
        · rw [show LRSymbol.internalAt .X (2 * k + 3) (3 * k + 7) = false by
            simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false_iff_not]; omega]
          exact ha_k ▸ hia
        · rw [show LRSymbol.internalAt .X (2 * k + 5) (3 * k + 7) = false by
            simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_false_iff_not]; omega]
          exact hb_k ▸ hib
      · change T.intr i = true
        by_cases ha1' : i = T.a + 1
        · exact ha1' ▸ hia1
        · by_cases h1 : i < E.d - 1
          · simpa [show E.d - 1 - (E.d - 1 - i) = i by omega] using
              (hmid (E.d - 1 - i) (by omega) (by omega)).1
          · by_cases h2 : i < T.a
            · simpa [show E.c + (i - E.c) = i by omega] using
                (hmid (i - E.c) (by omega) (by omega)).2.1
            · simpa [show T.nP - 1 - (T.nP - 1 - i) = i by omega] using
                (hmid (T.nP - 1 - i) (by omega) (by omega)).2.2.1
    · -- **`E.t = 1`** → `oddLR23_2`, `table2Col1`, or `table2Col2`!
      obtain ⟨hic, hid1, hin, hkc_d1, hkc_c, _, _, _, _⟩ := hbot hlp1
      have hspc_U : T.spCount 0 = 0 ∧ T.spCount T.a = 0 ∧ T.spCount T.b = 0 := by
        have hM1_eq : E.chainClass (E.lp + 1) = T.pSet (E.c - 1) ∪ T.singSet sq := by
          simp [StandardEndData.chainClass_eq_ite, show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq]
        have gU_M1 : classDeg T.toGraph U (E.chainClass (E.lp + 1)) = some 0 :=
          hU_zero _ (hch_mem_j1 (E.lp + 1) (by omega) (by omega))
            (hU_ne_ch (E.lp + 1) (by omega) (by omega)).symm
            (fun e ↦ by have := E.chainClass_inj (by omega) (by omega) e; omega)
        have hsq_p : ∀ i, T.pSet i ⊆ U → i < T.nP → T.sp sq i = false := fun i hsub hi ↦ by
          obtain ⟨x, hx⟩ := T.pSet_nonempty hi
          have h0 := (classDeg_eq_some_iff.1 gU_M1).2 x (hsub hx)
          rw [hM1_eq, degInto_union (T.pSet_disjoint_singSet _ _),
            (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab hi sq).1).2 x hx] at h0
          cases b : T.sp sq i <;> simp [b] at h0 ⊢
        have hzero : ∀ i, T.pSet i ⊆ U → i < T.nP → T.spCount i = 0 := fun i hsub hi ↦
          (T.spCount_eq_zero_iff i).2 fun s ↦ by
            have : s = sq := Fin.ext (by have := s.2; have := sq.2; omega)
            exact this ▸ hsq_p i hsub hi
        exact ⟨hzero 0 (fun _ hx ↦ mem_union_left _ (hch0_eq ▸ mem_union_left _ hx)) (by omega),
          hzero T.a (fun _ hx ↦ mem_union_left _
            (hch0_eq ▸ mem_union_right _ (mem_union_left _ hx))) (by omega),
          hzero T.b (fun _ hx ↦ mem_union_left _
            (hch0_eq ▸ mem_union_right _ (mem_union_right _ hx))) (by omega)⟩
      exact l12_triple_Pa1_d1_self_t1 E hmax hd1 hb2 hlp1 ht1 hsq hnS1 hi0 hia hib hia1
        hspc_U.1 hspc_U.2.1 hspc_U.2.2 hspca1 hkc_a1 hmid hM1_deg24 hic hid1 hin hkc_d1 hkc_c

end DGT14A

end Papers.arxiv_2510_20802
