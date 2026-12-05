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

public import Papers.arxiv_2510_20802.FamiliesForwardTripleEngine

/-!
# Forward Proofs for Even `(0 1 1)^k` Families (`evenLR23_5` and `evenLR23_6`)

This module instantiates `TriplePeelSpec` on `evenLR23_5` and `evenLR23_6`, proving
`evenLR23_5_spec_with_deg2_card`, `evenLR23_5_spec`, and `evenLR23_6_spec` under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

private lemma evenLR23_5_d0_iff (k j : ℕ) :
    evenLR23_5_sym k j = .d0 ↔
      j ≠ 0 ∧ ¬ (j = 6 * k + 6 ∨ j = 6 * k + 7) ∧
      (j = 1 ∨ (4 ≤ j ∧ j ≤ 3 * k + 4 ∧ (3 * k + 4 - j) % 3 = 0) ∨
        (3 * k + 5 ≤ j ∧ j ≤ 6 * k + 5 ∧ (j - (3 * k + 5)) % 3 = 0) ∨
        (6 * k + 8 ≤ j ∧ (9 * k + 8 - j) % 3 = 0)) := by
  simp only [evenLR23_5_sym_eq_ite]
  split_ifs with h0 hX hd0
  · simp [h0]
  · simp [hX]
  · simp [h0, hX, hd0]
  · simp [hd0]

private lemma evenLR23_5_eq_d1 (k j : ℕ) (h0 : j ≠ 0) (hX : ¬ (j = 6 * k + 6 ∨ j = 6 * k + 7))
    (hd0 : evenLR23_5_sym k j ≠ .d0) : evenLR23_5_sym k j = .d1 := by
  simp only [evenLR23_5_sym_eq_ite] at hd0 ⊢
  simp only [h0, hX, ↓reduceIte] at hd0 ⊢
  split_ifs at hd0 ⊢
  · exact absurd rfl hd0
  · rfl

private lemma evenLR23_6_d0_iff (k j : ℕ) :
    evenLR23_6_sym k j = .d0 ↔
      j ≠ 0 ∧ ¬ (j = 6 * k + 4 ∨ j = 6 * k + 6) ∧
      (j = 6 * k + 5 ∨ (1 ≤ j ∧ j ≤ 3 * k + 1 ∧ (3 * k + 1 - j) % 3 = 0) ∨
        (3 * k + 2 ≤ j ∧ j ≤ 6 * k + 2 ∧ (j - (3 * k + 2)) % 3 = 0) ∨
        (6 * k + 8 ≤ j ∧ (9 * k + 8 - j) % 3 = 0)) := by
  simp only [evenLR23_6_sym_eq_ite]
  split_ifs with h0 hX hd0
  · simp [h0]
  · simp [hX]
  · simp [h0, hX, hd0]
  · simp [hd0]

private lemma evenLR23_6_eq_d1 (k j : ℕ) (h0 : j ≠ 0) (hX : ¬ (j = 6 * k + 4 ∨ j = 6 * k + 6))
    (hd0 : evenLR23_6_sym k j ≠ .d0) : evenLR23_6_sym k j = .d1 := by
  simp only [evenLR23_6_sym_eq_ite] at hd0 ⊢
  simp only [h0, hX, ↓reduceIte] at hd0 ⊢
  split_ifs at hd0 ⊢
  · exact absurd rfl hd0
  · rfl

private lemma evenLR23_5_tripleSpec (k : ℕ) (T : LRTemplate)
    (hT_def : T = stringTemplate (evenLR23_5 k)) :
    TriplePeelSpec T (T.pSet 1) (some 1) (3 * k + 5) k := by
  have hw := evenLR23_5_wordSpec k
  have hw_deg : ∀ {i : ℕ} (hi : i < 9 * k + 9) {x : LRVertex T}, x ∈ T.pSet i →
      T.toGraph.degree x =
        ((evenLR23_5_sym k i).internalAt i (9 * k + 9)).toNat +
          (if 0 < i then 1 else 0) + (if i + 1 < 9 * k + 9 then 1 else 0) +
          (if i = 0 then 2 else if i = 6 * k + 6 ∨ i = 6 * k + 7 then 1 else 0) := by
    subst hT_def; intro i hi x hx; exact hw.degree_pSet hi hx
  obtain ⟨hP, hS, ha, hb, hintr, hk22⟩ :
      T.nP = 9 * k + 9 ∧ T.nS = 0 ∧ T.a = 6 * k + 6 ∧ T.b = 6 * k + 7 ∧
      (∀ i < 9 * k + 9, T.intr i = (evenLR23_5_sym k i).internalAt i (9 * k + 9)) ∧
      (∀ i j, T.k22 i j = false) := hT_def ▸ hw.params
  clear hT_def hw
  have hell : T.ell = 3 * k + 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨DIdx, hDIdx_def⟩ :
      ∃ DIdx, DIdx = (range (9 * k + 9)).filter (fun j ↦ evenLR23_5_sym k j = .d0) := ⟨_, rfl⟩
  have hmemD : ∀ j, j ∈ DIdx ↔ j = 1 ∨
      ∃ m ≤ k, j = 3 * k + 4 - 3 * m ∨ j = 3 * k + 5 + 3 * m ∨ j = 9 * k + 8 - 3 * m := by
    intro j
    rw [hDIdx_def, mem_filter, mem_range, evenLR23_5_d0_iff]
    constructor
    · rintro ⟨hj, _, _, rfl | ⟨_, _, hm⟩ | ⟨_, _, hm⟩ | ⟨_, hm⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨(3 * k + 4 - j) / 3, by omega, Or.inl (by omega)⟩
      · exact Or.inr ⟨(j - (3 * k + 5)) / 3, by omega, Or.inr (Or.inl (by omega))⟩
      · exact Or.inr ⟨(9 * k + 8 - j) / 3, by omega, Or.inr (Or.inr (by omega))⟩
    · rintro (rfl | ⟨m, hm, rfl | rfl | rfl⟩)
      · exact ⟨by omega, by omega, by omega, Or.inl rfl⟩
      · exact ⟨by omega, by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
      · exact ⟨by omega, by omega, by omega,
          Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩
      · exact ⟨by omega, by omega, by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩
  have hD_eq : T.tripleD (T.pSet 1) (3 * k + 5) k 0 = DIdx.biUnion T.pSet := by
    ext x; simp only [LRTemplate.tripleD_eq_union, LRTemplate.c6_eq_union, hP, mem_union,
      mem_biUnion, mem_Icc,
      zero_le, true_and, hmemD]
    constructor
    · rintro (hx1 | ⟨m, hm, hx1 | hx2 | hx3⟩)
      · exact ⟨1, Or.inl rfl, hx1⟩
      · exact ⟨3 * k + 4 - 3 * m, Or.inr ⟨m, hm, Or.inl rfl⟩, by convert hx1 using 2; omega⟩
      · exact ⟨3 * k + 5 + 3 * m, Or.inr ⟨m, hm, Or.inr (Or.inl rfl)⟩, hx2⟩
      · exact ⟨9 * k + 8 - 3 * m, Or.inr ⟨m, hm, Or.inr (Or.inr rfl)⟩,
          by convert hx3 using 2; omega⟩
    · rintro ⟨j, rfl | ⟨m, hm, rfl | rfl | rfl⟩, hxj⟩
      · exact Or.inl hxj
      · exact Or.inr ⟨m, hm, Or.inl (by convert hxj using 2; omega)⟩
      · exact Or.inr ⟨m, hm, Or.inr (Or.inl hxj)⟩
      · exact Or.inr ⟨m, hm, Or.inr (Or.inr (by convert hxj using 2; omega))⟩
  have hEIdx_eq : T.tripleEIdx (some 1) (3 * k + 5) k 0 0 =
      (range (9 * k + 9)).filter (fun j ↦ evenLR23_5_sym k j ≠ .d0) := by
    ext j; simp only [LRTemplate.tripleEIdx_eq_filter, hP, Nat.add_zero, mem_filter, mem_range]
    refine ⟨fun ⟨hj, _, hne1, hnj⟩ ↦ ⟨hj, fun hd0 ↦ ?_⟩, fun ⟨hj, hnd0⟩ ↦ ?_⟩
    · have hmj : j ∈ DIdx := by rw [hDIdx_def]; exact mem_filter.2 ⟨mem_range.2 hj, hd0⟩
      rcases (hmemD j).1 hmj with rfl | ⟨m, hm, h⟩
      · exact hne1 rfl
      · have := hnj m (Nat.zero_le m) hm; omega
    · have hnm : j ∉ DIdx := fun hm ↦ hnd0 (by rw [hDIdx_def] at hm; exact (mem_filter.1 hm).2)
      rw [hmemD] at hnm
      refine ⟨hj, by omega, fun e ↦ hnm (Or.inl (Option.some.inj e).symm), fun m _ hm ↦ ?_⟩
      exact ⟨fun e ↦ hnm (Or.inr ⟨m, hm, Or.inl (by omega)⟩),
        fun e ↦ hnm (Or.inr ⟨m, hm, Or.inr (Or.inl e)⟩),
        fun e ↦ hnm (Or.inr ⟨m, hm, Or.inr (Or.inr e)⟩)⟩
  refine
    { ha2 := by omega
      hab := by omega
      hb := by omega
      hc_eq := by omega
      hc_ge := by omega
      hell_gt := by omega
      k22_zero := hk22
      X_nonempty := T.pSet_nonempty (by omega)
      xp_ne_zero := by simp
      X_disj_pSet := fun i _ hne ↦ T.pSet_disjoint (fun e ↦ hne (congrArg some e))
      xp_not_c6 := fun r hr ↦ by simp; omega
      X_zero_c6 := fun r hr ↦ by
        have z1 := T.classDeg_pSet_c6_zero (by omega) (by omega) (by omega) (d := 3 * k + 5)
          (c := 3 * k + 5) (m := r) (j := 1) (by omega) (by omega) le_rfl (by omega) (by omega)
          (by omega) (hk22 _ _) (hk22 _ _) (hk22 _ _)
        have g1 := T.classDeg_pSet_k22 (by omega) (by omega) (i := 3 * k + 5 - 1 - r) (j := 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        have g2 := T.classDeg_pSet_k22 (by omega) (by omega) (i := 3 * k + 5 + r) (j := 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        have g3 := T.classDeg_pSet_k22 (by omega) (by omega) (i := T.nP - 1 - r) (j := 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [hk22, Bool.toNat_false, mul_zero] at g1 g2 g3
        exact ⟨z1, classDeg_union_left g1 (classDeg_union_left g2 g3)⟩
      X_self_zero := by
        have hi1 : T.intr 1 = false := by
          rw [hintr 1 (by omega), (evenLR23_5_d0_iff k 1).2 ⟨by omega, by omega, Or.inl rfl⟩]
          simp only [LRSymbol.internalAt_eq_cases]; exact decide_eq_false (by omega)
        simpa [hi1] using T.classDeg_pSet_self (by omega) (by omega) (i := 1) (by omega)
      univ_eq0 := by
        rw [hD_eq, hDIdx_def, LRTemplate.tripleE_eq_biUnion, hEIdx_eq]
        ext x; simp only [mem_univ, true_iff, mem_union, mem_biUnion, mem_filter, mem_range]
        rcases x with ⟨i, β⟩ | s
        · have hi : i.1 < 9 * k + 9 := hP ▸ i.2
          by_cases hd0 : evenLR23_5_sym k i.1 = .d0
          · exact Or.inl ⟨i.1, ⟨hi, hd0⟩,
              by cases β <;> simp [LRTemplate.pSet_eq_dite, i.2, LRTemplate.pairSet_eq_pair]⟩
          · exact Or.inr ⟨i.1, ⟨hi, hd0⟩,
              by cases β <;> simp [LRTemplate.pSet_eq_dite, i.2, LRTemplate.pairSet_eq_pair]⟩
        · exfalso; have := s.2; omega
      deg_D0 := fun x hx ↦ by
        rw [hD_eq, hDIdx_def] at hx; obtain ⟨j, hj, hxj⟩ := mem_biUnion.1 hx
        obtain ⟨hj_lt, hsym⟩ := mem_filter.1 hj; rw [mem_range] at hj_lt
        obtain ⟨hn0, hnX, _⟩ := (evenLR23_5_d0_iff k j).1 hsym
        rw [hw_deg hj_lt hxj, hsym]
        simp only [LRSymbol.internalAt_eq_cases]; rw [toNat_decide]
        split_ifs <;> omega
      deg_E0 := fun x hx ↦ by
        rw [LRTemplate.tripleE_eq_biUnion, hEIdx_eq] at hx; obtain ⟨j, hj, hxj⟩ := mem_biUnion.1 hx
        obtain ⟨hj_lt, hsym⟩ := mem_filter.1 hj; rw [mem_range] at hj_lt
        have hne_end : j ≠ 9 * k + 8 := fun e ↦ hsym (e ▸ (evenLR23_5_d0_iff k (9 * k + 8)).2
          ⟨by omega, by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by simp⟩))⟩)
        rw [hw_deg hj_lt hxj]
        by_cases hj0 : j = 0
        · subst hj0; simp [evenLR23_5_sym_eq_ite, LRSymbol.internalAt_eq_cases]
        · by_cases hjX : j = 6 * k + 6 ∨ j = 6 * k + 7
          · have hsymX : evenLR23_5_sym k j = .X := by simp [evenLR23_5_sym_eq_ite, hj0, hjX]
            rw [hsymX]; simp only [LRSymbol.internalAt_eq_cases]
            rw [decide_eq_false (by omega), Bool.toNat_false]; split_ifs <;> omega
          · rw [evenLR23_5_eq_d1 k j hj0 hjX hsym]
            simp only [LRSymbol.internalAt_eq_cases, Bool.toNat_true]
            split_ifs <;> omega
      degInto_E0_D0 := fun x hx ↦ by
        rw [LRTemplate.tripleE_eq_biUnion, hEIdx_eq] at hx; obtain ⟨i, hi, hxi⟩ := mem_biUnion.1 hx
        obtain ⟨hi_lt, hsym⟩ := mem_filter.1 hi; rw [mem_range] at hi_lt
        have h0_nD : 0 ∉ DIdx := by
          rw [hDIdx_def, mem_filter, evenLR23_5_d0_iff]; simp
        have ha_nD : T.a ∉ DIdx := by
          rw [ha, hDIdx_def, mem_filter, evenLR23_5_d0_iff]; simp
        have hb_nD : T.b ∉ DIdx := by
          rw [hb, hDIdx_def, mem_filter, evenLR23_5_d0_iff]; simp
        have hi_nD : i ∉ DIdx := fun hm ↦ hsym (by rw [hDIdx_def] at hm; exact (mem_filter.1 hm).2)
        rw [hD_eq, degInto_biUnion_pSet_of_k22_zero T (by omega) (by omega) (by omega) hk22
          (fun j hj ↦ by rw [hDIdx_def] at hj; exact hP ▸ mem_range.1 (mem_filter.1 hj).1)
          h0_nD ha_nD hb_nD (hP ▸ hi_lt) hi_nD hxi]
        have hno_both : ¬ ((0 < i ∧ i - 1 ∈ DIdx) ∧ i + 1 ∈ DIdx) := by
          rintro ⟨⟨hi0, hL⟩, hR⟩
          rw [hDIdx_def, mem_filter, evenLR23_5_d0_iff] at hL hR
          rcases hL.2.2.2 with h1 | h1 | h1 | h1 <;> rcases hR.2.2.2 with h2 | h2 | h2 | h2 <;>
            omega
        have hcov : (0 < i ∧ i - 1 ∈ DIdx) ∨ i + 1 ∈ DIdx := by
          have mem_of : ∀ j < 9 * k + 9,
              (j = 1 ∨ (4 ≤ j ∧ j ≤ 3 * k + 4 ∧ (3 * k + 4 - j) % 3 = 0) ∨
               (3 * k + 5 ≤ j ∧ j ≤ 6 * k + 5 ∧ (j - (3 * k + 5)) % 3 = 0) ∨
               (6 * k + 8 ≤ j ∧ (9 * k + 8 - j) % 3 = 0)) → j ∈ DIdx := fun j hj h ↦ by
            rw [hDIdx_def, mem_filter, mem_range, evenLR23_5_d0_iff]
            exact ⟨hj, by omega, by omega, h⟩
          by_cases hle3 : i ≤ 3
          · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
            rcases this with rfl | rfl | rfl | rfl
            · exact Or.inr (mem_of 1 (by omega) (Or.inl rfl))
            · exact absurd (mem_of 1 (by omega) (Or.inl rfl)) hi_nD
            · exact Or.inl ⟨by omega, mem_of 1 (by omega) (Or.inl rfl)⟩
            · exact Or.inr (mem_of 4 (by omega) (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
          · by_cases hle1 : i ≤ 3 * k + 4
            · have : (3 * k + 4 - i) % 3 = 0 ∨ (3 * k + 4 - i) % 3 = 1 ∨
                  (3 * k + 4 - i) % 3 = 2 := by omega
              rcases this with hr | hr | hr
              · exact absurd (mem_of i hi_lt (Or.inr (Or.inl ⟨by omega, hle1, hr⟩))) hi_nD
              · exact Or.inr (mem_of (i + 1) (by omega)
                  (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
              · exact Or.inl ⟨by omega, mem_of (i - 1) (by omega)
                  (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩
            · by_cases hle2 : i ≤ 6 * k + 5
              · have : (i - (3 * k + 5)) % 3 = 0 ∨ (i - (3 * k + 5)) % 3 = 1 ∨
                    (i - (3 * k + 5)) % 3 = 2 := by omega
                rcases this with hr | hr | hr
                · exact absurd (mem_of i hi_lt
                    (Or.inr (Or.inr (Or.inl ⟨by omega, hle2, hr⟩)))) hi_nD
                · exact Or.inl ⟨by omega, mem_of (i - 1) (by omega)
                    (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))⟩
                · exact Or.inr (mem_of (i + 1) (by omega)
                    (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))
              · by_cases hleX : i ≤ 6 * k + 7
                · have : i = 6 * k + 6 ∨ i = 6 * k + 7 := by omega
                  rcases this with rfl | rfl
                  · exact Or.inl ⟨by omega, mem_of (6 * k + 5) (by omega)
                      (Or.inr (Or.inr (Or.inl ⟨by omega, le_rfl, by omega⟩)))⟩
                  · exact Or.inr (mem_of (6 * k + 8) (by omega)
                      (Or.inr (Or.inr (Or.inr ⟨le_rfl, by omega⟩))))
                · have : (9 * k + 8 - i) % 3 = 0 ∨ (9 * k + 8 - i) % 3 = 1 ∨
                      (9 * k + 8 - i) % 3 = 2 := by omega
                  rcases this with hr | hr | hr
                  · exact absurd (mem_of i hi_lt
                      (Or.inr (Or.inr (Or.inr ⟨by omega, hr⟩)))) hi_nD
                  · exact Or.inr (mem_of (i + 1) (by omega)
                      (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
                  · exact Or.inl ⟨by omega, mem_of (i - 1) (by omega)
                      (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))⟩
        rcases hcov with hL | hR
        · have hR' : i + 1 ∉ DIdx := fun hR ↦ hno_both ⟨hL, hR⟩
          simp [hL, hR']
        · have hL' : ¬ (0 < i ∧ i - 1 ∈ DIdx) := fun hL ↦ hno_both ⟨hL, hR⟩
          simp [hL', hR]
      intr_c6_zero := by
        refine ⟨?_, ?_, ?_⟩
        · rw [hintr _ (by omega), (evenLR23_5_d0_iff k (3 * k + 5 - 1)).2
            ⟨by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega, by simp⟩)⟩]
          simp only [LRSymbol.internalAt_eq_cases]; exact decide_eq_false (by omega)
        · rw [hintr _ (by omega), (evenLR23_5_d0_iff k (3 * k + 5)).2
            ⟨by omega, by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by simp⟩))⟩]
          simp only [LRSymbol.internalAt_eq_cases]; exact decide_eq_false (by omega)
        · rw [hP, hintr _ (by omega), (evenLR23_5_d0_iff k (9 * k + 9 - 1)).2
            ⟨by omega, by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by simp⟩))⟩]
          simp only [LRSymbol.internalAt_eq_cases]; exact decide_eq_true (by omega)
      intr_c6_mod := fun r hr1 hr2 ↦ by
        refine ⟨?_, ?_, ?_⟩
        · rw [hintr _ (by omega)]
          by_cases hr3 : r % 3 = 0
          · rw [(evenLR23_5_d0_iff k (3 * k + 5 - 1 - r)).2
              ⟨by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩]
            simp only [LRSymbol.internalAt_eq_cases]
            rw [decide_eq_false (by omega), decide_eq_false (by omega)]
          · have hnd : evenLR23_5_sym k (3 * k + 5 - 1 - r) = .d1 :=
              evenLR23_5_eq_d1 k _ (by omega) (by omega) fun hd0 ↦ by
                rcases ((evenLR23_5_d0_iff k _).1 hd0).2.2 with h | ⟨_, _, hm⟩ | ⟨_, _, hm⟩ | ⟨_,
                  hm⟩
                · omega
                · rw [show 3 * k + 4 - (3 * k + 5 - 1 - r) = r by omega] at hm; exact hr3 hm
                · omega
                · omega
            rw [hnd, decide_eq_true hr3]; rfl
        · rw [hintr _ (by omega)]
          by_cases hr3 : r % 3 = 0
          · rw [(evenLR23_5_d0_iff k (3 * k + 5 + r)).2
              ⟨by omega, by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩]
            simp only [LRSymbol.internalAt_eq_cases]
            rw [decide_eq_false (by omega), decide_eq_false (by omega)]
          · have hnd : evenLR23_5_sym k (3 * k + 5 + r) = .d1 :=
              evenLR23_5_eq_d1 k _ (by omega) (by omega) fun hd0 ↦ by
                rcases ((evenLR23_5_d0_iff k _).1 hd0).2.2 with h | ⟨_, _, hm⟩ | ⟨_, _, hm⟩ | ⟨_,
                  hm⟩
                · omega
                · omega
                · rw [show 3 * k + 5 + r - (3 * k + 5) = r by omega] at hm; exact hr3 hm
                · omega
            rw [hnd, decide_eq_true hr3]; rfl
        · rw [hP, hintr _ (by omega)]
          by_cases hr3 : r % 3 = 0
          · rw [(evenLR23_5_d0_iff k (9 * k + 9 - 1 - r)).2
              ⟨by omega, by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩]
            simp only [LRSymbol.internalAt_eq_cases]
            rw [decide_eq_false (by omega), decide_eq_false (by omega)]
          · have hnd : evenLR23_5_sym k (9 * k + 9 - 1 - r) = .d1 :=
              evenLR23_5_eq_d1 k _ (by omega) (by omega) fun hd0 ↦ by
                rcases ((evenLR23_5_d0_iff k _).1 hd0).2.2 with h | ⟨_, _, hm⟩ | ⟨_, _, hm⟩ | ⟨_,
                  hm⟩
                · omega
                · omega
                · omega
                · rw [show 9 * k + 8 - (9 * k + 9 - 1 - r) = r by omega] at hm; exact hr3 hm
            rw [hnd, decide_eq_true hr3]; rfl }

private lemma evenLR23_5_spec_aux (k : ℕ) (T : LRTemplate)
    (hT_def : T = stringTemplate (evenLR23_5 k)) :
    ValidLRString (evenLR23_5 k) ∧
    IsLongRefinement T.toGraph ∧
    degreeSet T.toGraph = {2, 3} ∧
    (univ.filter (fun v : LRVertex T ↦ T.toGraph.degree v = 2)).card = 6 * k + 8 := by
  have hw := evenLR23_5_wordSpec k
  have hval : ValidLRString (evenLR23_5 k) := hw.valid
  have hts : TriplePeelSpec T (T.pSet 1) (some 1) (3 * k + 5) k :=
    evenLR23_5_tripleSpec k T hT_def
  obtain ⟨hP, hS, ha, hb, hintr, hk22⟩ :
      T.nP = 9 * k + 9 ∧ T.nS = 0 ∧ T.a = 6 * k + 6 ∧ T.b = 6 * k + 7 ∧
      (∀ i < 9 * k + 9, T.intr i = (evenLR23_5_sym k i).internalAt i (9 * k + 9)) ∧
      (∀ i j, T.k22 i j = false) := hT_def ▸ hw.params
  clear hT_def hw
  have hell : T.ell = 3 * k + 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨hdeg, hs_end, hπ_end⟩ := hts.peel_to_end
  have hU2 : univ.filter (fun v ↦ T.toGraph.degree v = 2) =
      T.tripleD (T.pSet 1) (3 * k + 5) k 0 := by
    ext x; simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hts.deg_D0 x hx⟩
    rcases mem_union.1 (hts.univ_eq0 ▸ mem_univ x) with h2 | h3
    · exact h2
    · have := hts.deg_E0 x h3; omega
  have hcard2 : (univ.filter (fun v ↦ T.toGraph.degree v = 2)).card = 6 * k + 8 := by
    rw [hU2, LRTemplate.tripleD_eq_union,
      card_union_of_disjoint ((disjoint_biUnion_right _ _ _).2 fun j hj ↦ by
      rw [mem_Icc] at hj
      exact disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
        disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩),
      T.card_pSet (by omega), card_biUnion (fun j₁ hj₁ j₂ hj₂ hne ↦ by
        rw [mem_coe, mem_Icc] at hj₁ hj₂
        exact disjoint_union_left.2
          ⟨disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
            disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩,
           disjoint_union_left.2
            ⟨disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
              disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩,
             disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
              disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
                T.pSet_disjoint (by omega)⟩⟩⟩⟩),
      sum_const_nat (fun j hj ↦ by
        rw [mem_Icc] at hj; simp only [LRTemplate.c6_eq_union]
        rw [card_union_of_disjoint (disjoint_union_right.2
            ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩),
          card_union_of_disjoint (T.pSet_disjoint (by omega)),
          T.card_pSet (by omega), T.card_pSet (by omega), T.card_pSet (by omega)])]
    simp; omega
  have hEk_eq : T.tripleE (some 1) (3 * k + 5) k k (3 * k) =
      (T.pSet 0 ∪ T.pSet 2) ∪ (T.pSet 3 ∪ T.c4 0) := by
    ext x
    simp only [LRTemplate.tripleE_eq_biUnion, LRTemplate.tripleEIdx_eq_filter,
      LRTemplate.c4_eq_union, Nat.sub_zero,
      Nat.add_zero, hP, ha, hb, mem_union, mem_biUnion, mem_filter, mem_range]
    constructor
    · rintro ⟨i, ⟨hi, hbound, hne1, hnj⟩, hxi⟩
      have hnk := hnj k le_rfl le_rfl
      have : i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 6 * k + 6 ∨ i = 6 * k + 7 := by
        have : i ≠ 1 := fun e ↦ hne1 (congrArg some e.symm); omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl hxi)
      · exact Or.inl (Or.inr hxi)
      · exact Or.inr (Or.inl hxi)
      · exact Or.inr (Or.inr (Or.inl hxi))
      · exact Or.inr (Or.inr (Or.inr hxi))
    · rintro ((hx | hx) | hx | hx | hx)
      · exact ⟨0, ⟨by omega, Or.inl (by omega), by simp,
          fun j _ _ ↦ ⟨by omega, by omega, by omega⟩⟩, hx⟩
      · exact ⟨2, ⟨by omega, Or.inl (by omega), by simp,
          fun j _ _ ↦ ⟨by omega, by omega, by omega⟩⟩, hx⟩
      · exact ⟨3, ⟨by omega, Or.inl (by omega), by simp,
          fun j _ _ ↦ ⟨by omega, by omega, by omega⟩⟩, hx⟩
      · exact ⟨6 * k + 6, ⟨by omega, Or.inr ⟨by omega, by omega⟩, by simp,
          fun j _ _ ↦ ⟨by omega, by omega, by omega⟩⟩, hx⟩
      · exact ⟨6 * k + 7, ⟨by omega, Or.inr ⟨by omega, by omega⟩, by simp,
          fun j _ _ ↦ ⟨by omega, by omega, by omega⟩⟩, hx⟩
  have hd02 : Disjoint (T.pSet 0) (T.pSet 2) := T.pSet_disjoint (by omega)
  have hd3c4 : Disjoint (T.pSet 3) (T.c4 0) :=
    disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
  have hd_split1 : Disjoint (T.pSet 0 ∪ T.pSet 2) (T.pSet 3 ∪ T.c4 0) :=
    disjoint_union_left.2
      ⟨disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
          disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩,
       disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
          disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩⟩
  have hEk_mem : T.tripleE (some 1) (3 * k + 5) k k (3 * k) ∈
      colorPartition T.toGraph (3 * k + 2) := by
    rw [hπ_end]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
  have hdA1 :
      classDeg T.toGraph (T.pSet 0 ∪ T.pSet 2) (T.c6 (3 * k + 5) (3 * k + 5) (3 * k)) =
      some 0 :=
    classDeg_union_left
      (T.classDeg_pSet_c6_zero (by omega) (by omega) (by omega) (d := 3 * k + 5)
        (c := 3 * k + 5) (m := 3 * k) (j := 0) (by omega) (by omega) le_rfl
        (by omega) (by omega) (by omega) (hk22 _ _) (hk22 _ _) (hk22 _ _))
      (T.classDeg_pSet_c6_zero (by omega) (by omega) (by omega) (d := 3 * k + 5)
        (c := 3 * k + 5) (m := 3 * k) (j := 2) (by omega) (by omega) le_rfl
        (by omega) (by omega) (by omega) (hk22 _ _) (hk22 _ _) (hk22 _ _))
  have hdc6k1 : Disjoint (T.pSet (3 * k + 5 - 1 - 3 * k))
      (T.pSet (3 * k + 5 + 3 * k) ∪ T.pSet (T.nP - 1 - 3 * k)) :=
    disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
  have hdc6k2 : Disjoint (T.pSet (3 * k + 5 + 3 * k)) (T.pSet (T.nP - 1 - 3 * k)) :=
    T.pSet_disjoint (by omega)
  have hdB1 : classDeg T.toGraph (T.pSet 3 ∪ T.c4 0) (T.c6 (3 * k + 5) (3 * k + 5) (3 * k)) =
      some 1 := by
    have p3 : classDeg T.toGraph (T.pSet 3) (T.c6 (3 * k + 5) (3 * k + 5) (3 * k)) =
        some (1 + (0 + 0)) := by
      simp only [LRTemplate.c6_eq_union]
      refine classDeg_union_right hdc6k1
        (T.classDeg_pSet_consec (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)))
        (classDeg_union_right hdc6k2 ?_ ?_)
      · have g := T.classDeg_pSet_k22 (by omega) (by omega) (i := 3) (j := 3 * k + 5 + 3 * k)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rwa [hk22, Bool.toNat_false, mul_zero] at g
      · have g := T.classDeg_pSet_k22 (by omega) (by omega) (i := 3) (j := T.nP - 1 - 3 * k)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rwa [hk22, Bool.toNat_false, mul_zero] at g
    have pa : classDeg T.toGraph (T.pSet T.a) (T.c6 (3 * k + 5) (3 * k + 5) (3 * k)) =
        some (0 + (1 + 0)) := by
      simp only [LRTemplate.c6_eq_union]
      refine classDeg_union_right hdc6k1 ?_
        (classDeg_union_right hdc6k2
          (T.classDeg_pSet_consec (by omega) (by omega) (by omega) (by omega)
            (Or.inr (by omega))) ?_)
      · have g := T.classDeg_pSet_k22 (by omega) (by omega) (i := T.a)
          (j := 3 * k + 5 - 1 - 3 * k) (by omega) (by omega) (by omega) (by omega) (by omega)
        rwa [hk22, Bool.toNat_false, mul_zero] at g
      · have g := T.classDeg_pSet_k22 (by omega) (by omega) (i := T.a) (j := T.nP - 1 - 3 * k)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rwa [hk22, Bool.toNat_false, mul_zero] at g
    have pb : classDeg T.toGraph (T.pSet T.b) (T.c6 (3 * k + 5) (3 * k + 5) (3 * k)) =
        some (0 + (0 + 1)) := by
      simp only [LRTemplate.c6_eq_union]
      refine classDeg_union_right hdc6k1 ?_
        (classDeg_union_right hdc6k2 ?_
          (T.classDeg_pSet_consec (by omega) (by omega) (by omega) (by omega)
            (Or.inl (by omega))))
      · have g := T.classDeg_pSet_k22 (by omega) (by omega) (i := T.b)
          (j := 3 * k + 5 - 1 - 3 * k) (by omega) (by omega) (by omega) (by omega) (by omega)
        rwa [hk22, Bool.toNat_false, mul_zero] at g
      · have g := T.classDeg_pSet_k22 (by omega) (by omega) (i := T.b) (j := 3 * k + 5 + 3 * k)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rwa [hk22, Bool.toNat_false, mul_zero] at g
    have p3' : classDeg T.toGraph (T.pSet 3) (T.c6 (3 * k + 5) (3 * k + 5) (3 * k)) = some 1 := by
      simpa using p3
    have pa' : classDeg T.toGraph (T.pSet T.a) (T.c6 (3 * k + 5) (3 * k + 5) (3 * k)) = some 1 := by
      simpa using pa
    have pb' : classDeg T.toGraph (T.pSet T.b) (T.c6 (3 * k + 5) (3 * k + 5) (3 * k)) = some 1 := by
      simpa using pb
    exact classDeg_union_left p3' (classDeg_union_left pa' pb')
  obtain ⟨hs1, hπ1⟩ := hs_end.next hEk_mem hEk_eq hd_split1 hdA1 hdB1 (by decide)
    (fun X hX hXne ↦ by
      rw [hπ_end, mem_insert, mem_insert, mem_insert, mem_image] at hX
      rcases hX with rfl | rfl | rfl | ⟨r, hr, rfl⟩
      · exact hts.c6_self_bal le_rfl
      · exact isBalancedWrt_of_classDeg_some (hts.X_zero_c6 (3 * k) le_rfl).1
      · exact absurd rfl hXne
      · rw [mem_range] at hr
        by_cases hcon : r + 1 = 3 * k
        · exact isBalancedWrt_of_classDeg_some
            (T.classDeg_c6_consec_one (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) le_rfl (by omega) (Or.inl hcon) (fun _ _ _ _ _ ↦ hk22 _ _))
        · exact isBalancedWrt_of_classDeg_some (hts.c6_far (by omega) le_rfl (by omega)))
  obtain ⟨u0, hu0⟩ := T.pSet_nonempty (m := 0) (by omega)
  have hu0_not_c6 : ∀ r ≤ 3 * k, u0 ∉ T.c6 (3 * k + 5) (3 * k + 5) r := fun r hr hmem ↦ by
    rcases mem_union.1 hmem with h1 | h2
    · exact Finset.disjoint_left.1
        (T.pSet_disjoint (i := 0) (j := 3 * k + 5 - 1 - r) (by omega)) hu0 h1
    · rcases mem_union.1 h2 with h2a | h2b
      · exact Finset.disjoint_left.1
          (T.pSet_disjoint (i := 0) (j := 3 * k + 5 + r) (by omega)) hu0 h2a
      · exact Finset.disjoint_left.1
          (T.pSet_disjoint (i := 0) (j := T.nP - 1 - r) (by omega)) hu0 h2b
  have hu0_Ek : u0 ∈ T.tripleE (some 1) (3 * k + 5) k k (3 * k) :=
    hEk_eq ▸ mem_union_left _ (mem_union_left _ hu0)
  have hEk_ne1 : T.c6 (3 * k + 5) (3 * k + 5) (3 * k) ≠
      T.tripleE (some 1) (3 * k + 5) k k (3 * k) :=
    fun e ↦ hu0_not_c6 (3 * k) le_rfl (e.symm ▸ hu0_Ek)
  have hEk_ne2 : T.pSet 1 ≠ T.tripleE (some 1) (3 * k + 5) k k (3 * k) :=
    fun e ↦ Finset.disjoint_left.1 (T.pSet_disjoint (i := 0) (j := 1) (by omega)) hu0
      (e.symm ▸ hu0_Ek)
  have hEk_not : T.tripleE (some 1) (3 * k + 5) k k (3 * k) ∉
      (range (3 * k)).image (T.c6 (3 * k + 5) (3 * k + 5)) := by
    simp only [mem_image, mem_range, not_exists, not_and]
    exact fun r hr e ↦ hu0_not_c6 r (by omega) (e ▸ hu0_Ek)
  rw [hπ_end, erase_insert_of_ne hEk_ne1, erase_insert_of_ne hEk_ne2, erase_insert hEk_not] at hπ1
  have h02_mem : T.pSet 0 ∪ T.pSet 2 ∈ colorPartition T.toGraph (3 * k + 2 + 1) := by
    rw [hπ1]; exact mem_insert_self _ _
  have hd0_02 : classDeg T.toGraph (T.pSet 0) (T.pSet 0 ∪ T.pSet 2) = some (0 + 0) := by
    refine classDeg_union_right hd02 ?_ ?_
    · have hi0 : T.intr 0 = false := by rw [hintr 0 (by omega)]; rfl
      simpa [hi0] using T.classDeg_pSet_self (by omega) (by omega) (i := 0) (by omega)
    · have g := T.classDeg_pSet_k22 (by omega) (by omega) (i := 0) (j := 2)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rwa [hk22, Bool.toNat_false, mul_zero] at g
  have hd2_02 : classDeg T.toGraph (T.pSet 2) (T.pSet 0 ∪ T.pSet 2) = some (0 + 1) := by
    refine classDeg_union_right hd02 ?_ ?_
    · have g := T.classDeg_pSet_k22 (by omega) (by omega) (i := 2) (j := 0)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rwa [hk22, Bool.toNat_false, mul_zero] at g
    · have hi2 : T.intr 2 = true := by
        rw [hintr 2 (by omega),
          evenLR23_5_eq_d1 k 2 (by omega) (by omega)
            (mt (evenLR23_5_d0_iff k 2).1 (by omega))]
        rfl
      simpa [hi2] using T.classDeg_pSet_self (by omega) (by omega) (i := 2) (by omega)
  have hc6_zero_02 : ∀ r ≤ 3 * k,
      classDeg T.toGraph (T.c6 (3 * k + 5) (3 * k + 5) r) (T.pSet 0) = some 0 ∧
      classDeg T.toGraph (T.c6 (3 * k + 5) (3 * k + 5) r) (T.pSet 2) = some 0 := fun r hr ↦ by
    have f : ∀ j, (j = 0 ∨ j = 2) →
        classDeg T.toGraph (T.c6 (3 * k + 5) (3 * k + 5) r) (T.pSet j) = some 0 := by
      intro j hj
      have g1 := T.classDeg_pSet_k22 (by omega) (by omega) (i := 3 * k + 5 - 1 - r) (j := j)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have g2 := T.classDeg_pSet_k22 (by omega) (by omega) (i := 3 * k + 5 + r) (j := j)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have g3 := T.classDeg_pSet_k22 (by omega) (by omega) (i := T.nP - 1 - r) (j := j)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [hk22, Bool.toNat_false, mul_zero] at g1 g2 g3
      exact classDeg_union_left g1 (classDeg_union_left g2 g3)
    exact ⟨f 0 (Or.inl rfl), f 2 (Or.inr rfl)⟩
  obtain ⟨hs2, hπ2⟩ := hs1.next h02_mem rfl hd02 hd0_02 hd2_02 (by decide)
    (fun X hX hXne ↦ by
      rw [hπ1, mem_insert, mem_insert, mem_insert, mem_insert, mem_image] at hX
      rcases hX with rfl | rfl | rfl | rfl | ⟨r, hr, rfl⟩
      · exact absurd rfl hXne
      · have g3 : classDeg T.toGraph (T.pSet 3) (T.pSet 0 ∪ T.pSet 2) = some 1 := by
          have z := T.classDeg_pSet_k22 (by omega) (by omega) (i := 3) (j := 0)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [hk22, Bool.toNat_false, mul_zero] at z
          simpa using classDeg_union_right hd02 z
            (T.classDeg_pSet_consec (by omega) (by omega) (by omega) (by omega) (Or.inr rfl))
        have gc4 : classDeg T.toGraph (T.c4 0) (T.pSet 0 ∪ T.pSet 2) = some 1 := by
          have za := T.classDeg_pSet_k22 (by omega) (by omega) (i := T.a) (j := 2)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          have zb := T.classDeg_pSet_k22 (by omega) (by omega) (i := T.b) (j := 2)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [hk22, Bool.toNat_false, mul_zero] at za zb
          simpa using classDeg_union_right hd02
            (T.classDeg_P0_c4_zero (by omega) (by omega) (by omega)).2 (classDeg_union_left za zb)
        exact isBalancedWrt_of_classDeg_some (classDeg_union_left g3 gc4)
      · exact isBalancedWrt_of_classDeg_some (classDeg_union_right hd02
          (hc6_zero_02 (3 * k) le_rfl).1 (hc6_zero_02 (3 * k) le_rfl).2)
      · exact isBalancedWrt_of_classDeg_some (classDeg_union_right hd02
          (T.classDeg_pSet_consec (by omega) (by omega) (by omega) (by omega) (Or.inr rfl))
          (T.classDeg_pSet_consec (by omega) (by omega) (by omega) (by omega) (Or.inl rfl)))
      · rw [mem_range] at hr
        exact isBalancedWrt_of_classDeg_some (classDeg_union_right hd02
          (hc6_zero_02 r (by omega)).1 (hc6_zero_02 r (by omega)).2))
  have h02_not : T.pSet 0 ∪ T.pSet 2 ∉
      insert (T.pSet 3 ∪ T.c4 0)
        (insert (T.c6 (3 * k + 5) (3 * k + 5) (3 * k))
          (insert (T.pSet 1) ((range (3 * k)).image (T.c6 (3 * k + 5) (3 * k + 5))))) := by
    simp only [mem_insert, mem_image, mem_range, not_or, not_exists, not_and]
    exact ⟨fun e ↦ Finset.disjoint_left.1 hd_split1
        (mem_union_left _ hu0) (e ▸ mem_union_left _ hu0),
      fun e ↦ hu0_not_c6 (3 * k) le_rfl (e ▸ mem_union_left _ hu0),
      fun e ↦ Finset.disjoint_left.1 (T.pSet_disjoint (i := 0) (j := 1) (by omega)) hu0
        (e ▸ mem_union_left _ hu0),
      fun r hr e ↦ hu0_not_c6 r (by omega) (e ▸ mem_union_left _ hu0)⟩
  rw [hπ1, erase_insert h02_not] at hπ2
  have h3c4_mem : T.pSet 3 ∪ T.c4 0 ∈ colorPartition T.toGraph (3 * k + 2 + 1 + 1) := by
    rw [hπ2]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
  have hd3_0 : classDeg T.toGraph (T.pSet 3) (T.pSet 0) = some 0 := by
    have g := T.classDeg_pSet_k22 (by omega) (by omega) (i := 3) (j := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rwa [hk22, Bool.toNat_false, mul_zero] at g
  obtain ⟨hs3, hπ3⟩ := hs2.next h3c4_mem rfl hd3c4 hd3_0
    (T.classDeg_P0_c4_zero (by omega) (by omega) (by omega)).2 (by decide)
    (fun X hX hXne ↦ by
      rw [hπ2, mem_insert, mem_insert, mem_insert, mem_insert, mem_insert, mem_image] at hX
      rcases hX with rfl | rfl | rfl | rfl | rfl | ⟨r, hr, rfl⟩
      · exact isBalancedWrt_of_classDeg_some (T.classDeg_pSet_self (by omega) (by omega) (by omega))
      · exact T.isBalancedWrt_pSet_of_pos (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact absurd rfl hXne
      · exact isBalancedWrt_of_classDeg_some (hc6_zero_02 (3 * k) le_rfl).1
      · exact T.isBalancedWrt_pSet_of_pos (by omega) (by omega) (by omega) (by omega) (by omega)
      · rw [mem_range] at hr
        exact isBalancedWrt_of_classDeg_some (hc6_zero_02 r (by omega)).1)
  obtain ⟨u3p, hu3p⟩ := T.pSet_nonempty (m := 3) (by omega)
  obtain ⟨u2p, hu2p⟩ := T.pSet_nonempty (m := 2) (by omega)
  have hu3_not_c6 : ∀ r ≤ 3 * k, u3p ∉ T.c6 (3 * k + 5) (3 * k + 5) r := fun r hr hmem ↦ by
    rcases mem_union.1 hmem with h1 | h2
    · exact Finset.disjoint_left.1
        (T.pSet_disjoint (i := 3) (j := 3 * k + 5 - 1 - r) (by omega)) hu3p h1
    · rcases mem_union.1 h2 with h2a | h2b
      · exact Finset.disjoint_left.1
          (T.pSet_disjoint (i := 3) (j := 3 * k + 5 + r) (by omega)) hu3p h2a
      · exact Finset.disjoint_left.1
          (T.pSet_disjoint (i := 3) (j := T.nP - 1 - r) (by omega)) hu3p h2b
  have h3c4_ne0 : T.pSet 0 ≠ T.pSet 3 ∪ T.c4 0 :=
    fun e ↦ Finset.disjoint_left.1 hd_split1 (mem_union_left _ hu0) (e ▸ hu0)
  have h3c4_ne2 : T.pSet 2 ≠ T.pSet 3 ∪ T.c4 0 :=
    fun e ↦ Finset.disjoint_left.1 hd_split1 (mem_union_right _ hu2p) (e ▸ hu2p)
  have h3c4_not : T.pSet 3 ∪ T.c4 0 ∉
      insert (T.c6 (3 * k + 5) (3 * k + 5) (3 * k))
        (insert (T.pSet 1) ((range (3 * k)).image (T.c6 (3 * k + 5) (3 * k + 5)))) := by
    simp only [mem_insert, mem_image, mem_range, not_or, not_exists, not_and]
    exact ⟨fun e ↦ hu3_not_c6 (3 * k) le_rfl (e ▸ mem_union_left _ hu3p),
      fun e ↦ Finset.disjoint_left.1 (T.pSet_disjoint (i := 3) (j := 1) (by omega)) hu3p
        (e.symm ▸ mem_union_left _ hu3p),
      fun r hr e ↦ hu3_not_c6 r (by omega) (e ▸ mem_union_left _ hu3p)⟩
  rw [hπ2, erase_insert_of_ne h3c4_ne0, erase_insert_of_ne h3c4_ne2, erase_insert h3c4_not] at hπ3
  refine ⟨hval, T.isLongRefinement_of_midpoint_t0 (by omega) (by omega) (by omega)
    (by omega) (by omega) (fun i _ j _ ↦ hk22 i j) ?_ ?_, hdeg, hcard2⟩
  · have e1 : T.nP + T.nS - 1 - T.ell - 1 - min T.ell (T.a - T.ell - 1) =
        3 * k + 2 + 1 + 1 + 1 := by omega
    have e2 : T.a - T.ell - 1 - min T.ell (T.a - T.ell - 1) = 3 := by omega
    have e3 : T.ell - min T.ell (T.a - T.ell - 1) = 0 := by omega
    rw [e1, e2, e3]; exact hs3
  · have e1 : T.nP + T.nS - 1 - T.ell - 1 - min T.ell (T.a - T.ell - 1) =
        3 * k + 2 + 1 + 1 + 1 := by omega
    rw [e1, hπ3]
    have hsing0 : (univ : Finset (Fin T.nS)).image T.singSet = ∅ := by
      ext S; simp only [mem_image, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨s, _⟩; have := s.2; omega
    simp only [LRTemplate.c6FwdPart_eq_union]
    simp only [↓reduceIte, hsing0, empty_union, Nat.sub_zero, Nat.add_zero]
    rw [show T.a - T.ell = 3 * k + 5 by omega,
      show min T.ell (3 * k + 5 - 1) = 3 * k + 1 by omega,
      show 3 * k + 5 - (3 * k + 1) = 4 by omega,
      hell, Icc_self, image_singleton, Nat.sub_self]
    have ht1f : ¬ ((0 : ℕ) = 1 ∧ 0 < T.nS) := by simp
    simp only [ht1f, ↓reduceDIte, union_empty]
    ext X
    simp only [mem_insert, mem_union, mem_image, mem_filter, mem_range, mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | ⟨r, hr, rfl⟩)
      · exact Or.inl (Or.inl ⟨3, ⟨by omega, Or.inl (by omega)⟩, rfl⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inl (Or.inl ⟨0, ⟨by omega, Or.inl (by omega)⟩, rfl⟩)
      · exact Or.inl (Or.inl ⟨2, ⟨by omega, Or.inl (by omega)⟩, rfl⟩)
      · exact Or.inr ⟨3 * k, by omega, rfl⟩
      · exact Or.inl (Or.inl ⟨1, ⟨by omega, Or.inl (by omega)⟩, rfl⟩)
      · exact Or.inr ⟨r, by omega, rfl⟩
    · rintro ((⟨i, ⟨hi, hcond⟩, rfl⟩ | rfl) | ⟨r, hr, rfl⟩)
      · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · by_cases hrk : r = 3 * k
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hrk ▸ rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, by omega, rfl⟩)))))

/-- Forward specification of `evenLR23_5 k`, including the exact degree-`2` vertex count `6k + 8`
used in **Observation 3.3**. -/
theorem evenLR23_5_spec_with_deg2_card (k : ℕ) :
    ValidLRString (evenLR23_5 k) ∧
    IsLongRefinement (stringGraph (evenLR23_5 k)) ∧
    degreeSet (stringGraph (evenLR23_5 k)) = {2, 3} ∧
    (univ.filter (fun v : LRVertex (stringTemplate (evenLR23_5 k)) ↦
      (stringGraph (evenLR23_5 k)).degree v = 2)).card = 6 * k + 8 :=
  evenLR23_5_spec_aux k (stringTemplate (evenLR23_5 k)) rfl

theorem evenLR23_5_spec (k : ℕ) :
    ValidLRString (evenLR23_5 k) ∧
    IsLongRefinement (stringGraph (evenLR23_5 k)) ∧
    degreeSet (stringGraph (evenLR23_5 k)) = {2, 3} :=
  let ⟨h1, h2, h3, _⟩ := evenLR23_5_spec_with_deg2_card k; ⟨h1, h2, h3⟩

private lemma evenLR23_6_tripleSpec (k : ℕ) (T : LRTemplate)
    (hT_def : T = stringTemplate (evenLR23_6 k)) :
    TriplePeelSpec T (T.pSet (6 * k + 5)) (some (6 * k + 5)) (3 * k + 2) k := by
  have hw := evenLR23_6_wordSpec k
  have hw_deg : ∀ {i : ℕ} (hi : i < 9 * k + 9) {x : LRVertex T}, x ∈ T.pSet i →
      T.toGraph.degree x =
        ((evenLR23_6_sym k i).internalAt i (9 * k + 9)).toNat +
          (if 0 < i then 1 else 0) + (if i + 1 < 9 * k + 9 then 1 else 0) +
          (if i = 0 then 2 else if i = 6 * k + 4 ∨ i = 6 * k + 6 then 1 else 0) := by
    subst hT_def; intro i hi x hx; exact hw.degree_pSet hi hx
  obtain ⟨hP, hS, ha, hb, hintr, hk22⟩ :
      T.nP = 9 * k + 9 ∧ T.nS = 0 ∧ T.a = 6 * k + 4 ∧ T.b = 6 * k + 6 ∧
      (∀ i < 9 * k + 9, T.intr i = (evenLR23_6_sym k i).internalAt i (9 * k + 9)) ∧
      (∀ i j, T.k22 i j = false) := hT_def ▸ hw.params
  clear hT_def hw
  have hell : T.ell = 3 * k + 2 := by simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨DIdx, hDIdx_def⟩ :
      ∃ DIdx, DIdx = (range (9 * k + 9)).filter (fun j ↦ evenLR23_6_sym k j = .d0) := ⟨_, rfl⟩
  have hmemD : ∀ j, j ∈ DIdx ↔ j = 6 * k + 5 ∨
      ∃ m ≤ k, j = 3 * k + 1 - 3 * m ∨ j = 3 * k + 2 + 3 * m ∨ j = 9 * k + 8 - 3 * m := by
    intro j
    rw [hDIdx_def, mem_filter, mem_range, evenLR23_6_d0_iff]
    constructor
    · rintro ⟨hj, _, _, rfl | ⟨_, _, hm⟩ | ⟨_, _, hm⟩ | ⟨_, hm⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨(3 * k + 1 - j) / 3, by omega, Or.inl (by omega)⟩
      · exact Or.inr ⟨(j - (3 * k + 2)) / 3, by omega, Or.inr (Or.inl (by omega))⟩
      · exact Or.inr ⟨(9 * k + 8 - j) / 3, by omega, Or.inr (Or.inr (by omega))⟩
    · rintro (rfl | ⟨m, hm, rfl | rfl | rfl⟩)
      · exact ⟨by omega, by omega, by omega, Or.inl rfl⟩
      · exact ⟨by omega, by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
      · exact ⟨by omega, by omega, by omega,
          Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩
      · exact ⟨by omega, by omega, by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩
  have hD_eq : T.tripleD (T.pSet (6 * k + 5)) (3 * k + 2) k 0 = DIdx.biUnion T.pSet := by
    ext x; simp only [LRTemplate.tripleD_eq_union, LRTemplate.c6_eq_union, hP, mem_union,
      mem_biUnion, mem_Icc,
      zero_le, true_and, hmemD]
    constructor
    · rintro (hx1 | ⟨m, hm, hx1 | hx2 | hx3⟩)
      · exact ⟨6 * k + 5, Or.inl rfl, hx1⟩
      · exact ⟨3 * k + 1 - 3 * m, Or.inr ⟨m, hm, Or.inl rfl⟩, by convert hx1 using 2; omega⟩
      · exact ⟨3 * k + 2 + 3 * m, Or.inr ⟨m, hm, Or.inr (Or.inl rfl)⟩, hx2⟩
      · exact ⟨9 * k + 8 - 3 * m, Or.inr ⟨m, hm, Or.inr (Or.inr rfl)⟩,
          by convert hx3 using 2; omega⟩
    · rintro ⟨j, rfl | ⟨m, hm, rfl | rfl | rfl⟩, hxj⟩
      · exact Or.inl hxj
      · exact Or.inr ⟨m, hm, Or.inl (by convert hxj using 2; omega)⟩
      · exact Or.inr ⟨m, hm, Or.inr (Or.inl hxj)⟩
      · exact Or.inr ⟨m, hm, Or.inr (Or.inr (by convert hxj using 2; omega))⟩
  have hEIdx_eq : T.tripleEIdx (some (6 * k + 5)) (3 * k + 2) k 0 0 =
      (range (9 * k + 9)).filter (fun j ↦ evenLR23_6_sym k j ≠ .d0) := by
    ext j; simp only [LRTemplate.tripleEIdx_eq_filter, hP, Nat.add_zero, mem_filter, mem_range]
    refine ⟨fun ⟨hj, _, hne1, hnj⟩ ↦ ⟨hj, fun hd0 ↦ ?_⟩, fun ⟨hj, hnd0⟩ ↦ ?_⟩
    · have hmj : j ∈ DIdx := by rw [hDIdx_def]; exact mem_filter.2 ⟨mem_range.2 hj, hd0⟩
      rcases (hmemD j).1 hmj with rfl | ⟨m, hm, h⟩
      · exact hne1 rfl
      · have := hnj m (Nat.zero_le m) hm; omega
    · have hnm : j ∉ DIdx := fun hm ↦ hnd0 (by rw [hDIdx_def] at hm; exact (mem_filter.1 hm).2)
      rw [hmemD] at hnm
      refine ⟨hj, by omega, fun e ↦ hnm (Or.inl (Option.some.inj e).symm), fun m _ hm ↦ ?_⟩
      exact ⟨fun e ↦ hnm (Or.inr ⟨m, hm, Or.inl (by omega)⟩),
        fun e ↦ hnm (Or.inr ⟨m, hm, Or.inr (Or.inl e)⟩),
        fun e ↦ hnm (Or.inr ⟨m, hm, Or.inr (Or.inr e)⟩)⟩
  refine
    { ha2 := by omega
      hab := by omega
      hb := by omega
      hc_eq := by omega
      hc_ge := by omega
      hell_gt := by omega
      k22_zero := hk22
      X_nonempty := T.pSet_nonempty (by omega)
      xp_ne_zero := by simp
      X_disj_pSet := fun i _ hne ↦ T.pSet_disjoint (fun e ↦ hne (congrArg some e))
      xp_not_c6 := fun r hr ↦ by simp; omega
      X_zero_c6 := fun r hr ↦ by
        have z1 := T.classDeg_pSet_c6_zero (by omega) (by omega) (by omega) (d := 3 * k + 2)
          (c := 3 * k + 2) (m := r) (j := 6 * k + 5) (by omega) (by omega) le_rfl (by omega)
          (by omega) (by omega) (hk22 _ _) (hk22 _ _) (hk22 _ _)
        have g1 := T.classDeg_pSet_k22 (by omega) (by omega) (i := 3 * k + 2 - 1 - r)
          (j := 6 * k + 5) (by omega) (by omega) (by omega) (by omega) (by omega)
        have g2 := T.classDeg_pSet_k22 (by omega) (by omega) (i := 3 * k + 2 + r)
          (j := 6 * k + 5) (by omega) (by omega) (by omega) (by omega) (by omega)
        have g3 := T.classDeg_pSet_k22 (by omega) (by omega) (i := T.nP - 1 - r)
          (j := 6 * k + 5) (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [hk22, Bool.toNat_false, mul_zero] at g1 g2 g3
        exact ⟨z1, classDeg_union_left g1 (classDeg_union_left g2 g3)⟩
      X_self_zero := by
        have hi : T.intr (6 * k + 5) = false := by
          rw [hintr _ (by omega), (evenLR23_6_d0_iff k (6 * k +
            5)).2 ⟨by omega, by omega, Or.inl rfl⟩]
          simp only [LRSymbol.internalAt_eq_cases]; exact decide_eq_false (by omega)
        simpa [hi] using T.classDeg_pSet_self (by omega) (by omega) (i := 6 * k + 5) (by omega)
      univ_eq0 := by
        rw [hD_eq, hDIdx_def, LRTemplate.tripleE_eq_biUnion, hEIdx_eq]
        ext x; simp only [mem_univ, true_iff, mem_union, mem_biUnion, mem_filter, mem_range]
        rcases x with ⟨i, β⟩ | s
        · have hi : i.1 < 9 * k + 9 := hP ▸ i.2
          by_cases hd0 : evenLR23_6_sym k i.1 = .d0
          · exact Or.inl ⟨i.1, ⟨hi, hd0⟩,
              by cases β <;> simp [LRTemplate.pSet_eq_dite, i.2, LRTemplate.pairSet_eq_pair]⟩
          · exact Or.inr ⟨i.1, ⟨hi, hd0⟩,
              by cases β <;> simp [LRTemplate.pSet_eq_dite, i.2, LRTemplate.pairSet_eq_pair]⟩
        · exfalso; have := s.2; omega
      deg_D0 := fun x hx ↦ by
        rw [hD_eq, hDIdx_def] at hx; obtain ⟨j, hj, hxj⟩ := mem_biUnion.1 hx
        obtain ⟨hj_lt, hsym⟩ := mem_filter.1 hj; rw [mem_range] at hj_lt
        obtain ⟨hn0, hnX, _⟩ := (evenLR23_6_d0_iff k j).1 hsym
        rw [hw_deg hj_lt hxj, hsym]
        simp only [LRSymbol.internalAt_eq_cases]; rw [toNat_decide]
        split_ifs <;> omega
      deg_E0 := fun x hx ↦ by
        rw [LRTemplate.tripleE_eq_biUnion, hEIdx_eq] at hx; obtain ⟨j, hj, hxj⟩ := mem_biUnion.1 hx
        obtain ⟨hj_lt, hsym⟩ := mem_filter.1 hj; rw [mem_range] at hj_lt
        have hne_end : j ≠ 9 * k + 8 := fun e ↦ hsym (e ▸ (evenLR23_6_d0_iff k (9 * k + 8)).2
          ⟨by omega, by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by simp⟩))⟩)
        rw [hw_deg hj_lt hxj]
        by_cases hj0 : j = 0
        · subst hj0; simp [evenLR23_6_sym_eq_ite, LRSymbol.internalAt_eq_cases]
        · by_cases hjX : j = 6 * k + 4 ∨ j = 6 * k + 6
          · have hsymX : evenLR23_6_sym k j = .X := by simp [evenLR23_6_sym_eq_ite, hj0, hjX]
            rw [hsymX]; simp only [LRSymbol.internalAt_eq_cases]
            rw [decide_eq_false (by omega), Bool.toNat_false]; split_ifs <;> omega
          · rw [evenLR23_6_eq_d1 k j hj0 hjX hsym]
            simp only [LRSymbol.internalAt_eq_cases, Bool.toNat_true]
            split_ifs <;> omega
      degInto_E0_D0 := fun x hx ↦ by
        rw [LRTemplate.tripleE_eq_biUnion, hEIdx_eq] at hx; obtain ⟨i, hi, hxi⟩ := mem_biUnion.1 hx
        obtain ⟨hi_lt, hsym⟩ := mem_filter.1 hi; rw [mem_range] at hi_lt
        have h0_nD : 0 ∉ DIdx := by
          rw [hDIdx_def, mem_filter, evenLR23_6_d0_iff]; simp
        have ha_nD : T.a ∉ DIdx := by
          rw [ha, hDIdx_def, mem_filter, evenLR23_6_d0_iff]; simp
        have hb_nD : T.b ∉ DIdx := by
          rw [hb, hDIdx_def, mem_filter, evenLR23_6_d0_iff]; simp
        have hi_nD : i ∉ DIdx := fun hm ↦ hsym (by rw [hDIdx_def] at hm; exact (mem_filter.1 hm).2)
        rw [hD_eq, degInto_biUnion_pSet_of_k22_zero T (by omega) (by omega) (by omega) hk22
          (fun j hj ↦ by rw [hDIdx_def] at hj; exact hP ▸ mem_range.1 (mem_filter.1 hj).1)
          h0_nD ha_nD hb_nD (hP ▸ hi_lt) hi_nD hxi]
        have hno_both : ¬ ((0 < i ∧ i - 1 ∈ DIdx) ∧ i + 1 ∈ DIdx) := by
          rintro ⟨⟨hi0, hL⟩, hR⟩
          rw [hDIdx_def, mem_filter, evenLR23_6_d0_iff] at hL hR
          rcases hL.2.2.2 with h1 | h1 | h1 | h1 <;> rcases hR.2.2.2 with h2 | h2 | h2 | h2 <;>
            omega
        have hcov : (0 < i ∧ i - 1 ∈ DIdx) ∨ i + 1 ∈ DIdx := by
          have mem_of : ∀ j < 9 * k + 9,
              (j = 6 * k + 5 ∨ (1 ≤ j ∧ j ≤ 3 * k + 1 ∧ (3 * k + 1 - j) % 3 = 0) ∨
               (3 * k + 2 ≤ j ∧ j ≤ 6 * k + 2 ∧ (j - (3 * k + 2)) % 3 = 0) ∨
               (6 * k + 8 ≤ j ∧ (9 * k + 8 - j) % 3 = 0)) → j ∈ DIdx := fun j hj h ↦ by
            rw [hDIdx_def, mem_filter, mem_range, evenLR23_6_d0_iff]
            exact ⟨hj, by omega, by omega, h⟩
          by_cases hi0 : i = 0
          · subst hi0
            exact Or.inr (mem_of 1 (by omega) (Or.inr (Or.inl ⟨le_rfl, by omega, by omega⟩)))
          · by_cases hle1 : i ≤ 3 * k + 1
            · have : (3 * k + 1 - i) % 3 = 0 ∨ (3 * k + 1 - i) % 3 = 1 ∨
                  (3 * k + 1 - i) % 3 = 2 := by omega
              rcases this with hr | hr | hr
              · exact absurd (mem_of i hi_lt (Or.inr (Or.inl ⟨by omega, hle1, hr⟩))) hi_nD
              · exact Or.inr (mem_of (i + 1) (by omega)
                  (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
              · exact Or.inl ⟨by omega, mem_of (i - 1) (by omega)
                  (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩
            · by_cases hle2 : i ≤ 6 * k + 2
              · have : (i - (3 * k + 2)) % 3 = 0 ∨ (i - (3 * k + 2)) % 3 = 1 ∨
                    (i - (3 * k + 2)) % 3 = 2 := by omega
                rcases this with hr | hr | hr
                · exact absurd (mem_of i hi_lt
                    (Or.inr (Or.inr (Or.inl ⟨by omega, hle2, hr⟩)))) hi_nD
                · exact Or.inl ⟨by omega, mem_of (i - 1) (by omega)
                    (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))⟩
                · exact Or.inr (mem_of (i + 1) (by omega)
                    (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))
              · by_cases hleX : i ≤ 6 * k + 7
                · have : i = 6 * k + 3 ∨ i = 6 * k + 4 ∨ i = 6 * k + 5 ∨ i = 6 * k + 6 ∨
                      i = 6 * k + 7 := by omega
                  rcases this with rfl | rfl | rfl | rfl | rfl
                  · exact Or.inl ⟨by omega, mem_of (6 * k + 2) (by omega)
                      (Or.inr (Or.inr (Or.inl ⟨by omega, le_rfl, by omega⟩)))⟩
                  · exact Or.inr (mem_of (6 * k + 5) (by omega) (Or.inl rfl))
                  · exact absurd (mem_of (6 * k + 5) (by omega) (Or.inl rfl)) hi_nD
                  · exact Or.inl ⟨by omega, mem_of (6 * k + 5) (by omega) (Or.inl rfl)⟩
                  · exact Or.inr (mem_of (6 * k + 8) (by omega)
                      (Or.inr (Or.inr (Or.inr ⟨le_rfl, by omega⟩))))
                · have : (9 * k + 8 - i) % 3 = 0 ∨ (9 * k + 8 - i) % 3 = 1 ∨
                      (9 * k + 8 - i) % 3 = 2 := by omega
                  rcases this with hr | hr | hr
                  · exact absurd (mem_of i hi_lt
                      (Or.inr (Or.inr (Or.inr ⟨by omega, hr⟩)))) hi_nD
                  · exact Or.inr (mem_of (i + 1) (by omega)
                      (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
                  · exact Or.inl ⟨by omega, mem_of (i - 1) (by omega)
                      (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))⟩
        rcases hcov with hL | hR
        · have hR' : i + 1 ∉ DIdx := fun hR ↦ hno_both ⟨hL, hR⟩
          simp [hL, hR']
        · have hL' : ¬ (0 < i ∧ i - 1 ∈ DIdx) := fun hL ↦ hno_both ⟨hL, hR⟩
          simp [hL', hR]
      intr_c6_zero := by
        refine ⟨?_, ?_, ?_⟩
        · rw [hintr _ (by omega), (evenLR23_6_d0_iff k (3 * k + 2 - 1)).2
            ⟨by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega, by simp⟩)⟩]
          simp only [LRSymbol.internalAt_eq_cases]; exact decide_eq_false (by omega)
        · rw [hintr _ (by omega), (evenLR23_6_d0_iff k (3 * k + 2)).2
            ⟨by omega, by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by simp⟩))⟩]
          simp only [LRSymbol.internalAt_eq_cases]; exact decide_eq_false (by omega)
        · rw [hP, hintr _ (by omega), (evenLR23_6_d0_iff k (9 * k + 9 - 1)).2
            ⟨by omega, by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by simp⟩))⟩]
          simp only [LRSymbol.internalAt_eq_cases]; exact decide_eq_true (by omega)
      intr_c6_mod := fun r hr1 hr2 ↦ by
        refine ⟨?_, ?_, ?_⟩
        · rw [hintr _ (by omega)]
          by_cases hr3 : r % 3 = 0
          · rw [(evenLR23_6_d0_iff k (3 * k + 2 - 1 - r)).2
              ⟨by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩]
            simp only [LRSymbol.internalAt_eq_cases]
            rw [decide_eq_false (by omega), decide_eq_false (by omega)]
          · have hnd : evenLR23_6_sym k (3 * k + 2 - 1 - r) = .d1 :=
              evenLR23_6_eq_d1 k _ (by omega) (by omega) fun hd0 ↦ by
                rcases ((evenLR23_6_d0_iff k _).1 hd0).2.2 with h | ⟨_, _, hm⟩ | ⟨_, _, hm⟩ | ⟨_,
                  hm⟩
                · omega
                · rw [show 3 * k + 1 - (3 * k + 2 - 1 - r) = r by omega] at hm; exact hr3 hm
                · omega
                · omega
            rw [hnd, decide_eq_true hr3]; rfl
        · rw [hintr _ (by omega)]
          by_cases hr3 : r % 3 = 0
          · rw [(evenLR23_6_d0_iff k (3 * k + 2 + r)).2
              ⟨by omega, by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩]
            simp only [LRSymbol.internalAt_eq_cases]
            rw [decide_eq_false (by omega), decide_eq_false (by omega)]
          · have hnd : evenLR23_6_sym k (3 * k + 2 + r) = .d1 :=
              evenLR23_6_eq_d1 k _ (by omega) (by omega) fun hd0 ↦ by
                rcases ((evenLR23_6_d0_iff k _).1 hd0).2.2 with h | ⟨_, _, hm⟩ | ⟨_, _, hm⟩ | ⟨_,
                  hm⟩
                · omega
                · omega
                · rw [show 3 * k + 2 + r - (3 * k + 2) = r by omega] at hm; exact hr3 hm
                · omega
            rw [hnd, decide_eq_true hr3]; rfl
        · rw [hP, hintr _ (by omega)]
          by_cases hr3 : r % 3 = 0
          · rw [(evenLR23_6_d0_iff k (9 * k + 9 - 1 - r)).2
              ⟨by omega, by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩]
            simp only [LRSymbol.internalAt_eq_cases]
            rw [decide_eq_false (by omega), decide_eq_false (by omega)]
          · have hnd : evenLR23_6_sym k (9 * k + 9 - 1 - r) = .d1 :=
              evenLR23_6_eq_d1 k _ (by omega) (by omega) fun hd0 ↦ by
                rcases ((evenLR23_6_d0_iff k _).1 hd0).2.2 with h | ⟨_, _, hm⟩ | ⟨_, _, hm⟩ | ⟨_,
                  hm⟩
                · omega
                · omega
                · omega
                · rw [show 9 * k + 8 - (9 * k + 9 - 1 - r) = r by omega] at hm; exact hr3 hm
            rw [hnd, decide_eq_true hr3]; rfl }

private lemma evenLR23_6_spec_aux (k : ℕ) (T : LRTemplate)
    (hT_def : T = stringTemplate (evenLR23_6 k)) :
    ValidLRString (evenLR23_6 k) ∧
    IsLongRefinement T.toGraph ∧
    degreeSet T.toGraph = {2, 3} := by
  have hw := evenLR23_6_wordSpec k
  have hval : ValidLRString (evenLR23_6 k) := hw.valid
  have hts : TriplePeelSpec T (T.pSet (6 * k + 5)) (some (6 * k + 5)) (3 * k + 2) k :=
    evenLR23_6_tripleSpec k T hT_def
  obtain ⟨hP, hS, ha, hb, hintr, hk22⟩ :
      T.nP = 9 * k + 9 ∧ T.nS = 0 ∧ T.a = 6 * k + 4 ∧ T.b = 6 * k + 6 ∧
      (∀ i < 9 * k + 9, T.intr i = (evenLR23_6_sym k i).internalAt i (9 * k + 9)) ∧
      (∀ i j, T.k22 i j = false) := hT_def ▸ hw.params
  clear hT_def hw
  have hell : T.ell = 3 * k + 2 := by simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨hdeg, hs_end, hπ_end⟩ := hts.peel_to_end
  have hEk_eq : T.tripleE (some (6 * k + 5)) (3 * k + 2) k k (3 * k) =
      T.c4 0 ∪ (T.pSet 0 ∪ T.c4 1) := by
    ext x
    simp only [LRTemplate.tripleE_eq_biUnion, LRTemplate.tripleEIdx_eq_filter,
      LRTemplate.c4_eq_union, Nat.sub_zero,
      Nat.add_zero, hP, ha, hb, mem_union, mem_biUnion, mem_filter, mem_range]
    constructor
    · rintro ⟨i, ⟨hi, hbound, hne, hnj⟩, hxi⟩
      have hnk := hnj k le_rfl le_rfl
      have hne' : i ≠ 6 * k + 5 := fun e ↦ hne (congrArg some e.symm)
      have : i = 0 ∨ i = 6 * k + 4 - 1 ∨ i = 6 * k + 4 ∨ i = 6 * k + 6 ∨
          i = 6 * k + 6 + 1 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl hxi)
      · exact Or.inr (Or.inr (Or.inl hxi))
      · exact Or.inl (Or.inl hxi)
      · exact Or.inl (Or.inr hxi)
      · exact Or.inr (Or.inr (Or.inr hxi))
    · rintro ((hx | hx) | hx | hx | hx)
      · exact ⟨6 * k + 4, ⟨by omega, Or.inr ⟨by omega, by omega⟩, by simp,
          fun j _ _ ↦ ⟨by omega, by omega, by omega⟩⟩, hx⟩
      · exact ⟨6 * k + 6, ⟨by omega, Or.inr ⟨by omega, by omega⟩, by simp,
          fun j _ _ ↦ ⟨by omega, by omega, by omega⟩⟩, hx⟩
      · exact ⟨0, ⟨by omega, Or.inl (by omega), by simp,
          fun j _ _ ↦ ⟨by omega, by omega, by omega⟩⟩, hx⟩
      · exact ⟨6 * k + 4 - 1, ⟨by omega, Or.inr ⟨by omega, by omega⟩, by simp,
          fun j _ _ ↦ ⟨by omega, by omega, by omega⟩⟩, hx⟩
      · exact ⟨6 * k + 6 + 1, ⟨by omega, Or.inr ⟨by omega, by omega⟩, by simp,
          fun j _ _ ↦ ⟨by omega, by omega, by omega⟩⟩, hx⟩
  have hdc40 : Disjoint (T.pSet T.a) (T.pSet T.b) := T.pSet_disjoint (by omega)
  have hd_split1 : Disjoint (T.c4 0) (T.pSet 0 ∪ T.c4 1) :=
    disjoint_union_left.2
      ⟨disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
          disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩,
       disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
          disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩⟩
  have hEk_mem : T.tripleE (some (6 * k + 5)) (3 * k + 2) k k (3 * k) ∈
      colorPartition T.toGraph (3 * k + 2) := by
    rw [hπ_end]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
  have hdA1 : classDeg T.toGraph (T.c4 0) (T.pSet (6 * k + 5)) = some 1 :=
    classDeg_union_left
      (T.classDeg_pSet_consec (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)))
      (T.classDeg_pSet_consec (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)))
  have hdB1 : classDeg T.toGraph (T.pSet 0 ∪ T.c4 1) (T.pSet (6 * k + 5)) = some 0 := by
    have z0 := T.classDeg_pSet_k22 (by omega) (by omega) (i := 0) (j := 6 * k + 5)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have za := T.classDeg_pSet_k22 (by omega) (by omega) (i := T.a - 1) (j := 6 * k + 5)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have zb := T.classDeg_pSet_k22 (by omega) (by omega) (i := T.b + 1) (j := 6 * k + 5)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hk22, Bool.toNat_false, mul_zero] at z0 za zb
    exact classDeg_union_left z0 (classDeg_union_left za zb)
  obtain ⟨hs1, hπ1⟩ := hs_end.symm.next hEk_mem hEk_eq hd_split1 hdA1 hdB1 (by decide)
    (fun X hX hXne ↦ by
      rw [hπ_end, mem_insert, mem_insert, mem_insert, mem_image] at hX
      rcases hX with rfl | rfl | rfl | ⟨r, hr, rfl⟩
      · exact isBalancedWrt_of_classDeg_some (hts.X_zero_c6 (3 * k) le_rfl).2
      · exact isBalancedWrt_of_classDeg_some hts.X_self_zero
      · exact absurd rfl hXne
      · exact isBalancedWrt_of_classDeg_some
          (hts.X_zero_c6 r (by rw [mem_range] at hr; omega)).2)
  obtain ⟨u0, hu0⟩ := T.pSet_nonempty (m := 0) (by omega)
  have hu0_not_c6 : ∀ r ≤ 3 * k, u0 ∉ T.c6 (3 * k + 2) (3 * k + 2) r := fun r hr hmem ↦ by
    rcases mem_union.1 hmem with h1 | h2
    · exact Finset.disjoint_left.1
        (T.pSet_disjoint (i := 0) (j := 3 * k + 2 - 1 - r) (by omega)) hu0 h1
    · rcases mem_union.1 h2 with h2a | h2b
      · exact Finset.disjoint_left.1
          (T.pSet_disjoint (i := 0) (j := 3 * k + 2 + r) (by omega)) hu0 h2a
      · exact Finset.disjoint_left.1
          (T.pSet_disjoint (i := 0) (j := T.nP - 1 - r) (by omega)) hu0 h2b
  have hu0_Ek : u0 ∈ T.tripleE (some (6 * k + 5)) (3 * k + 2) k k (3 * k) :=
    hEk_eq ▸ mem_union_right _ (mem_union_left _ hu0)
  have hEk_ne1 : T.c6 (3 * k + 2) (3 * k + 2) (3 * k) ≠
      T.tripleE (some (6 * k + 5)) (3 * k + 2) k k (3 * k) :=
    fun e ↦ hu0_not_c6 (3 * k) le_rfl (e.symm ▸ hu0_Ek)
  have hEk_ne2 : T.pSet (6 * k + 5) ≠
      T.tripleE (some (6 * k + 5)) (3 * k + 2) k k (3 * k) :=
    fun e ↦ Finset.disjoint_left.1 (T.pSet_disjoint (i := 0) (j := 6 * k + 5) (by omega)) hu0
      (e.symm ▸ hu0_Ek)
  have hEk_not : T.tripleE (some (6 * k + 5)) (3 * k + 2) k k (3 * k) ∉
      (range (3 * k)).image (T.c6 (3 * k + 2) (3 * k + 2)) := by
    simp only [mem_image, mem_range, not_exists, not_and]
    exact fun r hr e ↦ hu0_not_c6 r (by omega) (e ▸ hu0_Ek)
  rw [hπ_end, erase_insert_of_ne hEk_ne1, erase_insert_of_ne hEk_ne2, erase_insert hEk_not] at hπ1
  have h0c41_mem : T.pSet 0 ∪ T.c4 1 ∈ colorPartition T.toGraph (3 * k + 2 + 1) := by
    rw [hπ1]; exact mem_insert_of_mem (mem_insert_self _ _)
  have hd0_c41 : Disjoint (T.pSet 0) (T.c4 1) :=
    disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
  have hdc41_c40 : classDeg T.toGraph (T.c4 1) (T.c4 0) = some 1 := by
    have za := T.classDeg_pSet_k22 (by omega) (by omega) (i := T.a - 1) (j := T.b)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have zb := T.classDeg_pSet_k22 (by omega) (by omega) (i := T.b + 1) (j := T.a)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hk22, Bool.toNat_false, mul_zero] at za zb
    have ga : classDeg T.toGraph (T.pSet (T.a - 1)) (T.c4 0) = some 1 := by
      simp only [LRTemplate.c4_eq_union]
      simpa using classDeg_union_right hdc40
        (T.classDeg_pSet_consec (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))) za
    have gb : classDeg T.toGraph (T.pSet (T.b + 1)) (T.c4 0) = some 1 := by
      simp only [LRTemplate.c4_eq_union]
      simpa using classDeg_union_right hdc40 zb
        (T.classDeg_pSet_consec (by omega) (by omega) (by omega) (by omega) (Or.inr rfl))
    exact classDeg_union_left ga gb
  have hc6_zero_c40 : ∀ r ≤ 3 * k,
      classDeg T.toGraph (T.c6 (3 * k + 2) (3 * k + 2) r) (T.c4 0) = some 0 := fun r hr ↦ by
    have f : ∀ j, (j = T.a ∨ j = T.b) →
        classDeg T.toGraph (T.c6 (3 * k + 2) (3 * k + 2) r) (T.pSet j) = some 0 := by
      intro j hj
      have g1 := T.classDeg_pSet_k22 (by omega) (by omega) (i := 3 * k + 2 - 1 - r) (j := j)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have g2 := T.classDeg_pSet_k22 (by omega) (by omega) (i := 3 * k + 2 + r) (j := j)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have g3 := T.classDeg_pSet_k22 (by omega) (by omega) (i := T.nP - 1 - r) (j := j)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [hk22, Bool.toNat_false, mul_zero] at g1 g2 g3
      exact classDeg_union_left g1 (classDeg_union_left g2 g3)
    simp only [LRTemplate.c4_eq_union]
    simpa using classDeg_union_right hdc40 (f T.a (Or.inl rfl)) (f T.b (Or.inr rfl))
  obtain ⟨hs2, hπ2⟩ := hs1.next h0c41_mem rfl hd0_c41
    (T.classDeg_P0_c4_zero (by omega) (by omega) (by omega)).1 hdc41_c40 (by decide)
    (fun X hX hXne ↦ by
      rw [hπ1, mem_insert, mem_insert, mem_insert, mem_insert, mem_image] at hX
      rcases hX with rfl | rfl | rfl | rfl | ⟨r, hr, rfl⟩
      · have hia : T.intr T.a = false := by
          rw [ha, hintr _ (by omega)]
          have hsym_a : evenLR23_6_sym k (6 * k + 4) = .X := by simp [evenLR23_6_sym_eq_ite]
          rw [hsym_a]; simp only [LRSymbol.internalAt_eq_cases]; exact decide_eq_false (by omega)
        have hib : T.intr T.b = false := by
          rw [hb, hintr _ (by omega)]
          have hsym_b : evenLR23_6_sym k (6 * k + 6) = .X := by simp [evenLR23_6_sym_eq_ite]
          rw [hsym_b]; simp only [LRSymbol.internalAt_eq_cases]; exact decide_eq_false (by omega)
        have ga_s : classDeg T.toGraph (T.pSet T.a) (T.pSet T.a) = some 0 := by
          simpa [hia] using T.classDeg_pSet_self (by omega) (by omega) (i := T.a) (by omega)
        have gb_s : classDeg T.toGraph (T.pSet T.b) (T.pSet T.b) = some 0 := by
          simpa [hib] using T.classDeg_pSet_self (by omega) (by omega) (i := T.b) (by omega)
        have za := T.classDeg_pSet_k22 (by omega) (by omega) (i := T.a) (j := T.b)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        have zb := T.classDeg_pSet_k22 (by omega) (by omega) (i := T.b) (j := T.a)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [hk22, Bool.toNat_false, mul_zero] at za zb
        simp only [LRTemplate.c4_eq_union]
        exact isBalancedWrt_of_classDeg_some (classDeg_union_left
          (classDeg_union_right hdc40 ga_s za) (classDeg_union_right hdc40 zb gb_s))
      · exact absurd rfl hXne
      · exact isBalancedWrt_of_classDeg_some (hc6_zero_c40 (3 * k) le_rfl)
      · simp only [LRTemplate.c4_eq_union]
        exact isBalancedWrt_of_classDeg_some (classDeg_union_right hdc40
          (T.classDeg_pSet_consec (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)))
          (T.classDeg_pSet_consec (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))))
      · rw [mem_range] at hr
        exact isBalancedWrt_of_classDeg_some (hc6_zero_c40 r (by omega)))
  have hc40_ne : T.c4 0 ≠ T.pSet 0 ∪ T.c4 1 :=
    fun e ↦ Finset.disjoint_left.1 hd_split1 (e.symm ▸ mem_union_left _ hu0) (mem_union_left _ hu0)
  have h0c41_not : T.pSet 0 ∪ T.c4 1 ∉
      insert (T.c6 (3 * k + 2) (3 * k + 2) (3 * k))
        (insert (T.pSet (6 * k + 5)) ((range (3 * k)).image (T.c6 (3 * k + 2) (3 * k + 2)))) := by
    simp only [mem_insert, mem_image, mem_range, not_or, not_exists, not_and]
    exact ⟨fun e ↦ hu0_not_c6 (3 * k) le_rfl (e ▸ mem_union_left _ hu0),
      fun e ↦ Finset.disjoint_left.1 (T.pSet_disjoint (i := 0) (j := 6 * k + 5) (by omega)) hu0
        (e.symm ▸ mem_union_left _ hu0),
      fun r hr e ↦ hu0_not_c6 r (by omega) (e ▸ mem_union_left _ hu0)⟩
  rw [hπ1, erase_insert_of_ne hc40_ne, erase_insert h0c41_not] at hπ2
  refine ⟨hval, T.isLongRefinement_of_midpoint_t0 (by omega) (by omega) (by omega)
    (by omega) (by omega) (fun i _ j _ ↦ hk22 i j) ?_ ?_, hdeg⟩
  · have e1 : T.nP + T.nS - 1 - T.ell - 1 - min T.ell (T.a - T.ell - 1) = 3 * k + 2 + 1 + 1 := by
      omega
    have e2 : T.a - T.ell - 1 - min T.ell (T.a - T.ell - 1) = 0 := by omega
    have e3 : T.ell - min T.ell (T.a - T.ell - 1) = 1 := by omega
    rw [e1, e2, e3]; exact hs2
  · have e1 : T.nP + T.nS - 1 - T.ell - 1 - min T.ell (T.a - T.ell - 1) = 3 * k + 2 + 1 + 1 := by
      omega
    rw [e1, hπ2]
    have hsing0 : (univ : Finset (Fin T.nS)).image T.singSet = ∅ := by
      ext S; simp only [mem_image, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨s, _⟩; have := s.2; omega
    simp only [LRTemplate.c6FwdPart_eq_union]
    simp only [↓reduceIte, hsing0, empty_union, Nat.sub_zero, Nat.add_zero]
    rw [show T.a - T.ell = 3 * k + 2 by omega,
      show min T.ell (3 * k + 2 - 1) = 3 * k + 1 by omega,
      show 3 * k + 2 - (3 * k + 1) = 1 by omega, hell]
    have ht1f : ¬ ((0 : ℕ) = 1 ∧ 0 < T.nS) := by simp
    simp only [ht1f, ↓reduceDIte, union_empty]
    ext X
    simp only [mem_insert, mem_union, mem_image, mem_filter, mem_range, mem_Icc]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | ⟨r, hr, rfl⟩)
      · exact Or.inl (Or.inl ⟨0, ⟨by omega, Or.inl (by omega)⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨3 * k + 1, ⟨le_rfl, by omega⟩, by congr 1; omega⟩)
      · exact Or.inl (Or.inr ⟨3 * k + 2, ⟨by omega, le_rfl⟩, by simp⟩)
      · exact Or.inr ⟨3 * k, by omega, rfl⟩
      · exact Or.inl (Or.inl ⟨6 * k + 5, ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩, rfl⟩)
      · exact Or.inr ⟨r, by omega, rfl⟩
    · rintro ((⟨i, ⟨hi, hcond⟩, rfl⟩ | ⟨i, ⟨hi1, hi2⟩, rfl⟩) | ⟨r, hr, rfl⟩)
      · have : i = 0 ∨ i = 6 * k + 5 := by omega
        rcases this with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · have : i = 3 * k + 1 ∨ i = 3 * k + 2 := by omega
        rcases this with rfl | rfl
        · exact Or.inr (Or.inl (by congr 1; omega))
        · exact Or.inr (Or.inr (Or.inl (by simp)))
      · by_cases hrk : r = 3 * k
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hrk ▸ rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, by omega, rfl⟩))))

theorem evenLR23_6_spec (k : ℕ) :
    ValidLRString (evenLR23_6 k) ∧
    IsLongRefinement (stringGraph (evenLR23_6 k)) ∧
    degreeSet (stringGraph (evenLR23_6 k)) = {2, 3} :=
  evenLR23_6_spec_aux k (stringTemplate (evenLR23_6 k)) rfl

end Papers.arxiv_2510_20802
