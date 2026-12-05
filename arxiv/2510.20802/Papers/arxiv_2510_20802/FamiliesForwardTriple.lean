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

public import Papers.arxiv_2510_20802.FamiliesForwardTripleEven

/-!
# Forward Proofs for `oddLR23_5`, All `{2, 3}` String Families, and Observation 3.3

This module instantiates `TriplePeelSpec` on `oddLR23_5`, completes `isEvenLR23String_spec`,
`isOddLR23String_spec`, and `isLR23String_spec`, and proves **Observation 3.3**
(`obs_infinite_degreeSets_with_three`, `main.tex:515-521`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

private lemma oddLR23_5_d0_iff (k j : ℕ) :
    oddLR23_5_sym k j = .d0 ↔
      j ≠ 0 ∧ ¬ (j = 6 * k + 3 ∨ j = 6 * k + 5) ∧ j ≠ 6 * k + 4 ∧
      ((1 ≤ j ∧ j ≤ 3 * k + 1 ∧ (3 * k + 1 - j) % 3 = 0) ∨
        (3 * k + 2 ≤ j ∧ j ≤ 6 * k + 2 ∧ (j - (3 * k + 2)) % 3 = 0) ∨
        (6 * k + 6 ≤ j ∧ (9 * k + 6 - j) % 3 = 0)) := by
  simp only [oddLR23_5_sym_eq_ite]
  split_ifs with h0 hX hs hd0
  · simp [h0]
  · simp [hX]
  · simp [hs]
  · simp [h0, hX, hs, hd0]
  · simp [hd0]

private lemma oddLR23_5_eq_d1 (k j : ℕ) (h0 : j ≠ 0) (hX : ¬ (j = 6 * k + 3 ∨ j = 6 * k + 5))
    (hs : j ≠ 6 * k + 4) (hd0 : oddLR23_5_sym k j ≠ .d0) : oddLR23_5_sym k j = .d1 := by
  simp only [oddLR23_5_sym_eq_ite] at hd0 ⊢
  simp only [h0, hX, hs, ↓reduceIte] at hd0 ⊢
  split_ifs at hd0 ⊢
  · exact absurd rfl hd0
  · rfl

private lemma oddLR23_5_tripleSpec (k : ℕ) (T : LRTemplate)
    (hT_def : T = stringTemplate (oddLR23_5 k)) (s0 : Fin T.nS) :
    TriplePeelSpec T (T.singSet s0) none (3 * k + 2) k := by
  have hw := oddLR23_5_wordSpec k
  have hw_deg_p : ∀ {i : ℕ} (hi : i < 9 * k + 7) {x : LRVertex T}, x ∈ T.pSet i →
      T.toGraph.degree x =
        ((oddLR23_5_sym k i).internalAt i (9 * k + 7)).toNat +
          (if 0 < i then 1 else 0) + (if i + 1 < 9 * k + 7 then 1 else 0) +
          (if i = 0 then 2 else if i = 6 * k + 3 ∨ i = 6 * k + 5 then 1 else 0) +
          (if i = 6 * k + 4 then 1 else 0) := by
    subst hT_def; intro i hi x hx; exact hw.degree_pSet hi hx
  have hw_deg_s : T.toGraph.degree (.inr s0) = 2 := by
    subst hT_def; exact hw.degree_sing s0
  obtain ⟨hP, hS, ha, hb, hintr, hk22, hsp⟩ :
      T.nP = 9 * k + 7 ∧ T.nS = 1 ∧ T.a = 6 * k + 3 ∧ T.b = 6 * k + 5 ∧
      (∀ i < 9 * k + 7, T.intr i = (oddLR23_5_sym k i).internalAt i (9 * k + 7)) ∧
      (∀ i j, T.k22 i j = false) ∧
      (∀ s i, i < 9 * k + 7 → T.sp s i = decide (i = 6 * k + 4)) := hT_def ▸ hw.params
  clear hT_def hw
  have hell : T.ell = 3 * k + 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨DIdx, hDIdx_def⟩ :
      ∃ DIdx, DIdx = (range (9 * k + 7)).filter (fun j ↦ oddLR23_5_sym k j = .d0) := ⟨_, rfl⟩
  have hmemD : ∀ j, j ∈ DIdx ↔
      ∃ m ≤ k, j = 3 * k + 1 - 3 * m ∨ j = 3 * k + 2 + 3 * m ∨ j = 9 * k + 6 - 3 * m := by
    intro j
    rw [hDIdx_def, mem_filter, mem_range, oddLR23_5_d0_iff]
    constructor
    · rintro ⟨hj, _, _, _, ⟨_, _, hm⟩ | ⟨_, _, hm⟩ | ⟨_, hm⟩⟩
      · exact ⟨(3 * k + 1 - j) / 3, by omega, Or.inl (by omega)⟩
      · exact ⟨(j - (3 * k + 2)) / 3, by omega, Or.inr (Or.inl (by omega))⟩
      · exact ⟨(9 * k + 6 - j) / 3, by omega, Or.inr (Or.inr (by omega))⟩
    · rintro ⟨m, hm, rfl | rfl | rfl⟩
      · exact ⟨by omega, by omega, by omega, by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩
      · exact ⟨by omega, by omega, by omega, by omega,
          Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
      · exact ⟨by omega, by omega, by omega, by omega, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
  have hD_eq : T.tripleD (T.singSet s0) (3 * k + 2) k 0 = T.singSet s0 ∪ DIdx.biUnion T.pSet := by
    ext x; simp only [LRTemplate.tripleD_eq_union, LRTemplate.c6_eq_union, hP, mem_union,
      mem_biUnion, mem_Icc,
      zero_le, true_and, hmemD]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨m, hm, hx1 | hx2 | hx3⟩
      · exact ⟨3 * k + 1 - 3 * m, ⟨m, hm, Or.inl rfl⟩, by convert hx1 using 2; omega⟩
      · exact ⟨3 * k + 2 + 3 * m, ⟨m, hm, Or.inr (Or.inl rfl)⟩, hx2⟩
      · exact ⟨9 * k + 6 - 3 * m, ⟨m, hm, Or.inr (Or.inr rfl)⟩, by convert hx3 using 2; omega⟩
    · rintro ⟨j, ⟨m, hm, rfl | rfl | rfl⟩, hxj⟩
      · exact ⟨m, hm, Or.inl (by convert hxj using 2; omega)⟩
      · exact ⟨m, hm, Or.inr (Or.inl hxj)⟩
      · exact ⟨m, hm, Or.inr (Or.inr (by convert hxj using 2; omega))⟩
  have hEIdx_eq : T.tripleEIdx none (3 * k + 2) k 0 0 =
      (range (9 * k + 7)).filter (fun j ↦ oddLR23_5_sym k j ≠ .d0) := by
    ext j; simp only [LRTemplate.tripleEIdx_eq_filter, hP, Nat.add_zero, mem_filter, mem_range]
    refine ⟨fun ⟨hj, _, _, hnj⟩ ↦ ⟨hj, fun hd0 ↦ ?_⟩, fun ⟨hj, hnd0⟩ ↦ ?_⟩
    · have hmj : j ∈ DIdx := by rw [hDIdx_def]; exact mem_filter.2 ⟨mem_range.2 hj, hd0⟩
      obtain ⟨m, hm, _⟩ := (hmemD j).1 hmj
      have := hnj m (Nat.zero_le m) hm; omega
    · have hnm : j ∉ DIdx := fun hm ↦ hnd0 (by rw [hDIdx_def] at hm; exact (mem_filter.1 hm).2)
      rw [hmemD] at hnm
      refine ⟨hj, by omega, by simp, fun m _ hm ↦ ?_⟩
      exact ⟨fun e ↦ hnm ⟨m, hm, Or.inl (by omega)⟩,
        fun e ↦ hnm ⟨m, hm, Or.inr (Or.inl e)⟩,
        fun e ↦ hnm ⟨m, hm, Or.inr (Or.inr e)⟩⟩
  refine
    { ha2 := by omega
      hab := by omega
      hb := by omega
      hc_eq := by omega
      hc_ge := by omega
      hell_gt := by omega
      k22_zero := hk22
      X_nonempty := singleton_nonempty _
      xp_ne_zero := by simp
      X_disj_pSet := fun i _ _ ↦ (T.pSet_disjoint_singSet i s0).symm
      xp_not_c6 := fun _ _ ↦ by simp
      X_zero_c6 := fun r hr ↦ by
        have hd1 : Disjoint (T.pSet (3 * k + 2 - 1 - r))
            (T.pSet (3 * k + 2 + r) ∪ T.pSet (T.nP - 1 - r)) :=
          disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
        have hd2 : Disjoint (T.pSet (3 * k + 2 + r)) (T.pSet (T.nP - 1 - r)) :=
          T.pSet_disjoint (by omega)
        have f : ∀ j, (j = 3 * k + 2 - 1 - r ∨ j = 3 * k + 2 + r ∨ j = T.nP - 1 - r) →
            classDeg T.toGraph (T.singSet s0) (T.pSet j) = some 0 ∧
            classDeg T.toGraph (T.pSet j) (T.singSet s0) = some 0 := by
          intro j hj
          have hj_lt : j < 9 * k + 7 := by omega
          have hsp0 : T.sp s0 j = false := by
            rw [hsp s0 j hj_lt]; exact decide_eq_false (by omega)
          have g := T.classDeg_pSet_singSet (by omega) (by omega) (i := j) (hP ▸ hj_lt) s0
          exact ⟨by simpa [hsp0] using g.2, by simpa [hsp0] using g.1⟩
        have h_s_c6 : classDeg T.toGraph (T.singSet s0) (T.c6 (3 * k + 2) (3 * k + 2) r) =
            some 0 := by
          simp only [LRTemplate.c6_eq_union]
          simpa using classDeg_union_right hd1 (f _ (Or.inl rfl)).1
            (classDeg_union_right hd2 (f _ (Or.inr (Or.inl rfl))).1
              (f _ (Or.inr (Or.inr rfl))).1)
        have h_c6_s : classDeg T.toGraph (T.c6 (3 * k + 2) (3 * k + 2) r) (T.singSet s0) =
            some 0 :=
          classDeg_union_left (f _ (Or.inl rfl)).2
            (classDeg_union_left (f _ (Or.inr (Or.inl rfl))).2 (f _ (Or.inr (Or.inr rfl))).2)
        exact ⟨h_s_c6, h_c6_s⟩
      X_self_zero := by
        rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left, degInto_singleton]; simp
      univ_eq0 := by
        rw [hD_eq, hDIdx_def, LRTemplate.tripleE_eq_biUnion, hEIdx_eq]
        ext x; simp only [mem_univ, true_iff, mem_union, mem_biUnion, mem_filter, mem_range]
        rcases x with ⟨i, β⟩ | s
        · have hi : i.1 < 9 * k + 7 := hP ▸ i.2
          by_cases hd0 : oddLR23_5_sym k i.1 = .d0
          · exact Or.inl (Or.inr ⟨i.1, ⟨hi, hd0⟩,
              by cases β <;> simp [LRTemplate.pSet_eq_dite, i.2, LRTemplate.pairSet_eq_pair]⟩)
          · exact Or.inr ⟨i.1, ⟨hi, hd0⟩,
              by cases β <;> simp [LRTemplate.pSet_eq_dite, i.2, LRTemplate.pairSet_eq_pair]⟩
        · left; left
          have hs_eq : s = s0 := Fin.ext (by have := s.2; have := s0.2; omega)
          subst hs_eq; simp [LRTemplate.singSet_eq_singleton]
      deg_D0 := fun x hx ↦ by
        rw [hD_eq, hDIdx_def] at hx; rcases mem_union.1 hx with hxs | hxD
        · rw [mem_singleton.1 hxs]; exact hw_deg_s
        · obtain ⟨j, hj, hxj⟩ := mem_biUnion.1 hxD
          obtain ⟨hj_lt, hsym⟩ := mem_filter.1 hj; rw [mem_range] at hj_lt
          obtain ⟨hn0, hnX, hns, _⟩ := (oddLR23_5_d0_iff k j).1 hsym
          rw [hw_deg_p hj_lt hxj, hsym]
          simp only [LRSymbol.internalAt_eq_cases]; rw [toNat_decide]
          split_ifs <;> omega
      deg_E0 := fun x hx ↦ by
        rw [LRTemplate.tripleE_eq_biUnion, hEIdx_eq] at hx; obtain ⟨j, hj, hxj⟩ := mem_biUnion.1 hx
        obtain ⟨hj_lt, hsym⟩ := mem_filter.1 hj; rw [mem_range] at hj_lt
        have hne_end : j ≠ 9 * k + 6 := fun e ↦ hsym (e ▸ (oddLR23_5_d0_iff k (9 * k + 6)).2
          ⟨by omega, by omega, by omega, Or.inr (Or.inr ⟨by omega, by simp⟩)⟩)
        rw [hw_deg_p hj_lt hxj]
        by_cases hj0 : j = 0
        · subst hj0; simp [oddLR23_5_sym_eq_ite, LRSymbol.internalAt_eq_cases]
        · by_cases hjX : j = 6 * k + 3 ∨ j = 6 * k + 5
          · have hsymX : oddLR23_5_sym k j = .X := by simp [oddLR23_5_sym_eq_ite, hj0, hjX]
            rw [hsymX]; simp only [LRSymbol.internalAt_eq_cases]
            rw [decide_eq_false (by omega), Bool.toNat_false]; split_ifs <;> omega
          · by_cases hjs : j = 6 * k + 4
            · have hsyms : oddLR23_5_sym k j = .d1_2 := by simp [oddLR23_5_sym_eq_ite, hjs]
              rw [hsyms]; simp only [LRSymbol.internalAt_eq_cases]
              rw [decide_eq_false (by omega), Bool.toNat_false]
              simp only [hjs, show 0 < 6 * k + 4 by omega,
                show 6 * k + 4 + 1 < 9 * k + 7 by omega, show ¬ (6 * k + 4 = 0) by omega,
                show ¬ (6 * k + 4 = 6 * k + 3 ∨ 6 * k + 4 = 6 * k + 5) by omega, ↓reduceIte]
            · rw [oddLR23_5_eq_d1 k j hj0 hjX hjs hsym]
              simp only [LRSymbol.internalAt_eq_cases, Bool.toNat_true]
              split_ifs <;> omega
      degInto_E0_D0 := fun x hx ↦ by
        rw [LRTemplate.tripleE_eq_biUnion, hEIdx_eq] at hx; obtain ⟨i, hi, hxi⟩ := mem_biUnion.1 hx
        obtain ⟨hi_lt, hsym⟩ := mem_filter.1 hi; rw [mem_range] at hi_lt
        rw [hD_eq, degInto_union ((disjoint_biUnion_right _ _ _).2 fun j _ ↦
          (T.pSet_disjoint_singSet j s0).symm)]
        have gs := (classDeg_eq_some_iff.1
          (T.classDeg_pSet_singSet (by omega) (by omega) (i := i) (hP ▸ hi_lt) s0).1).2 x hxi
        have h0_nD : 0 ∉ DIdx := by
          rw [hDIdx_def, mem_filter, oddLR23_5_d0_iff]; simp
        have ha_nD : T.a ∉ DIdx := by
          rw [ha, hDIdx_def, mem_filter, oddLR23_5_d0_iff]; simp
        have hb_nD : T.b ∉ DIdx := by
          rw [hb, hDIdx_def, mem_filter, oddLR23_5_d0_iff]; simp
        have hi_nD : i ∉ DIdx := fun hm ↦ hsym (by rw [hDIdx_def] at hm; exact (mem_filter.1 hm).2)
        rw [gs, hsp s0 i hi_lt, toNat_decide, degInto_biUnion_pSet_of_k22_zero T (by omega)
          (by omega) (by omega) hk22
          (fun j hj ↦ by rw [hDIdx_def] at hj; exact hP ▸ mem_range.1 (mem_filter.1 hj).1)
          h0_nD ha_nD hb_nD (hP ▸ hi_lt) hi_nD hxi]
        by_cases his : i = 6 * k + 4
        · subst his
          have hL' : 6 * k + 3 ∉ DIdx := ha ▸ ha_nD
          have hR' : 6 * k + 5 ∉ DIdx := hb ▸ hb_nD
          simp [hL', hR']
        · simp only [his, ↓reduceIte, Nat.zero_add]
          have hno_both : ¬ ((0 < i ∧ i - 1 ∈ DIdx) ∧ i + 1 ∈ DIdx) := by
            rintro ⟨⟨hi0, hL⟩, hR⟩
            rw [hDIdx_def, mem_filter, oddLR23_5_d0_iff] at hL hR
            rcases hL.2.2.2.2 with h1 | h1 | h1 <;> rcases hR.2.2.2.2 with h2 | h2 | h2 <;>
              omega
          have hcov : (0 < i ∧ i - 1 ∈ DIdx) ∨ i + 1 ∈ DIdx := by
            have mem_of : ∀ j < 9 * k + 7,
                ((1 ≤ j ∧ j ≤ 3 * k + 1 ∧ (3 * k + 1 - j) % 3 = 0) ∨
                 (3 * k + 2 ≤ j ∧ j ≤ 6 * k + 2 ∧ (j - (3 * k + 2)) % 3 = 0) ∨
                 (6 * k + 6 ≤ j ∧ (9 * k + 6 - j) % 3 = 0)) → j ∈ DIdx := fun j hj h ↦ by
              rw [hDIdx_def, mem_filter, mem_range, oddLR23_5_d0_iff]
              exact ⟨hj, by omega, by omega, by omega, h⟩
            by_cases hi0 : i = 0
            · subst hi0
              exact Or.inr (mem_of 1 (by omega) (Or.inl ⟨le_rfl, by omega, by omega⟩))
            · by_cases hle1 : i ≤ 3 * k + 1
              · have : (3 * k + 1 - i) % 3 = 0 ∨ (3 * k + 1 - i) % 3 = 1 ∨
                    (3 * k + 1 - i) % 3 = 2 := by omega
                rcases this with hr | hr | hr
                · exact absurd (mem_of i hi_lt (Or.inl ⟨by omega, hle1, hr⟩)) hi_nD
                · exact Or.inr (mem_of (i + 1) (by omega)
                    (Or.inl ⟨by omega, by omega, by omega⟩))
                · exact Or.inl ⟨by omega, mem_of (i - 1) (by omega)
                    (Or.inl ⟨by omega, by omega, by omega⟩)⟩
              · by_cases hle2 : i ≤ 6 * k + 2
                · have : (i - (3 * k + 2)) % 3 = 0 ∨ (i - (3 * k + 2)) % 3 = 1 ∨
                      (i - (3 * k + 2)) % 3 = 2 := by omega
                  rcases this with hr | hr | hr
                  · exact absurd (mem_of i hi_lt (Or.inr (Or.inl ⟨by omega, hle2, hr⟩))) hi_nD
                  · exact Or.inl ⟨by omega, mem_of (i - 1) (by omega)
                      (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩
                  · exact Or.inr (mem_of (i + 1) (by omega)
                      (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
                · by_cases hleX : i ≤ 6 * k + 5
                  · have : i = 6 * k + 3 ∨ i = 6 * k + 5 := by omega
                    rcases this with rfl | rfl
                    · exact Or.inl ⟨by omega, mem_of (6 * k + 2) (by omega)
                        (Or.inr (Or.inl ⟨by omega, le_rfl, by omega⟩))⟩
                    · exact Or.inr (mem_of (6 * k + 6) (by omega)
                        (Or.inr (Or.inr ⟨le_rfl, by omega⟩)))
                  · have : (9 * k + 6 - i) % 3 = 0 ∨ (9 * k + 6 - i) % 3 = 1 ∨
                        (9 * k + 6 - i) % 3 = 2 := by omega
                    rcases this with hr | hr | hr
                    · exact absurd (mem_of i hi_lt (Or.inr (Or.inr ⟨by omega, hr⟩))) hi_nD
                    · exact Or.inr (mem_of (i + 1) (by omega)
                        (Or.inr (Or.inr ⟨by omega, by omega⟩)))
                    · exact Or.inl ⟨by omega, mem_of (i - 1) (by omega)
                        (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩
          rcases hcov with hL | hR
          · have hR' : i + 1 ∉ DIdx := fun hR ↦ hno_both ⟨hL, hR⟩
            simp [hL, hR']
          · have hL' : ¬ (0 < i ∧ i - 1 ∈ DIdx) := fun hL ↦ hno_both ⟨hL, hR⟩
            simp [hL', hR]
      intr_c6_zero := by
        refine ⟨?_, ?_, ?_⟩
        · rw [hintr _ (by omega), (oddLR23_5_d0_iff k (3 * k + 2 - 1)).2
            ⟨by omega, by omega, by omega, Or.inl ⟨by omega, by omega, by simp⟩⟩]
          simp only [LRSymbol.internalAt_eq_cases]; exact decide_eq_false (by omega)
        · rw [hintr _ (by omega), (oddLR23_5_d0_iff k (3 * k + 2)).2
            ⟨by omega, by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega, by simp⟩)⟩]
          simp only [LRSymbol.internalAt_eq_cases]; exact decide_eq_false (by omega)
        · rw [hP, hintr _ (by omega), (oddLR23_5_d0_iff k (9 * k + 7 - 1)).2
            ⟨by omega, by omega, by omega, Or.inr (Or.inr ⟨by omega, by simp⟩)⟩]
          simp only [LRSymbol.internalAt_eq_cases]; exact decide_eq_true (by omega)
      intr_c6_mod := fun r hr1 hr2 ↦ by
        refine ⟨?_, ?_, ?_⟩
        · rw [hintr _ (by omega)]
          by_cases hr3 : r % 3 = 0
          · rw [(oddLR23_5_d0_iff k (3 * k + 2 - 1 - r)).2
              ⟨by omega, by omega, by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩]
            simp only [LRSymbol.internalAt_eq_cases]
            rw [decide_eq_false (by omega), decide_eq_false (by omega)]
          · have hnd : oddLR23_5_sym k (3 * k + 2 - 1 - r) = .d1 :=
              oddLR23_5_eq_d1 k _ (by omega) (by omega) (by omega) fun hd0 ↦ by
                rcases ((oddLR23_5_d0_iff k _).1 hd0).2.2.2 with ⟨_, _, hm⟩ | ⟨_, _, hm⟩ | ⟨_, hm⟩
                · rw [show 3 * k + 1 - (3 * k + 2 - 1 - r) = r by omega] at hm; exact hr3 hm
                · omega
                · omega
            rw [hnd, decide_eq_true hr3]; rfl
        · rw [hintr _ (by omega)]
          by_cases hr3 : r % 3 = 0
          · rw [(oddLR23_5_d0_iff k (3 * k + 2 + r)).2
              ⟨by omega, by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩]
            simp only [LRSymbol.internalAt_eq_cases]
            rw [decide_eq_false (by omega), decide_eq_false (by omega)]
          · have hnd : oddLR23_5_sym k (3 * k + 2 + r) = .d1 :=
              oddLR23_5_eq_d1 k _ (by omega) (by omega) (by omega) fun hd0 ↦ by
                rcases ((oddLR23_5_d0_iff k _).1 hd0).2.2.2 with ⟨_, _, hm⟩ | ⟨_, _, hm⟩ | ⟨_, hm⟩
                · omega
                · rw [show 3 * k + 2 + r - (3 * k + 2) = r by omega] at hm; exact hr3 hm
                · omega
            rw [hnd, decide_eq_true hr3]; rfl
        · rw [hP, hintr _ (by omega)]
          by_cases hr3 : r % 3 = 0
          · rw [(oddLR23_5_d0_iff k (9 * k + 7 - 1 - r)).2
              ⟨by omega, by omega, by omega, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩]
            simp only [LRSymbol.internalAt_eq_cases]
            rw [decide_eq_false (by omega), decide_eq_false (by omega)]
          · have hnd : oddLR23_5_sym k (9 * k + 7 - 1 - r) = .d1 :=
              oddLR23_5_eq_d1 k _ (by omega) (by omega) (by omega) fun hd0 ↦ by
                rcases ((oddLR23_5_d0_iff k _).1 hd0).2.2.2 with ⟨_, _, hm⟩ | ⟨_, _, hm⟩ | ⟨_, hm⟩
                · omega
                · omega
                · rw [show 9 * k + 6 - (9 * k + 7 - 1 - r) = r by omega] at hm; exact hr3 hm
            rw [hnd, decide_eq_true hr3]; rfl }

private lemma oddLR23_5_spec_aux (k : ℕ) (T : LRTemplate)
    (hT_def : T = stringTemplate (oddLR23_5 k)) :
    ValidLRString (oddLR23_5 k) ∧
    IsLongRefinement T.toGraph ∧
    degreeSet T.toGraph = {2, 3} := by
  have hw := oddLR23_5_wordSpec k
  have hval : ValidLRString (oddLR23_5 k) := hw.valid
  obtain ⟨hP, hS, ha, hb, hintr, hk22, hsp⟩ :
      T.nP = 9 * k + 7 ∧ T.nS = 1 ∧ T.a = 6 * k + 3 ∧ T.b = 6 * k + 5 ∧
      (∀ i < 9 * k + 7, T.intr i = (oddLR23_5_sym k i).internalAt i (9 * k + 7)) ∧
      (∀ i j, T.k22 i j = false) ∧
      (∀ s i, i < 9 * k + 7 → T.sp s i = decide (i = 6 * k + 4)) := hT_def ▸ hw.params
  let s0 : Fin T.nS := ⟨0, by omega⟩
  have hts : TriplePeelSpec T (T.singSet s0) none (3 * k + 2) k :=
    oddLR23_5_tripleSpec k T hT_def s0
  clear hT_def hw
  have hell : T.ell = 3 * k + 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨hdeg, hs_end, hπ_end⟩ := hts.peel_to_end
  have hEk_eq : T.tripleE none (3 * k + 2) k k (3 * k) =
      T.pSet (6 * k + 4) ∪ (T.pSet 0 ∪ T.c4 0) := by
    ext x
    simp only [LRTemplate.tripleE_eq_biUnion, LRTemplate.tripleEIdx_eq_filter,
      LRTemplate.c4_eq_union, Nat.sub_zero,
      Nat.add_zero, hP, ha, hb, mem_union, mem_biUnion, mem_filter, mem_range]
    constructor
    · rintro ⟨i, ⟨hi, hbound, _, hnj⟩, hxi⟩
      have hnk := hnj k le_rfl le_rfl
      have : i = 0 ∨ i = 6 * k + 3 ∨ i = 6 * k + 4 ∨ i = 6 * k + 5 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl hxi)
      · exact Or.inr (Or.inr (Or.inl hxi))
      · exact Or.inl hxi
      · exact Or.inr (Or.inr (Or.inr hxi))
    · rintro (hx | hx | hx | hx)
      · exact ⟨6 * k + 4, ⟨by omega, Or.inr ⟨by omega, by omega⟩, by simp,
          fun j _ _ ↦ ⟨by omega, by omega, by omega⟩⟩, hx⟩
      · exact ⟨0, ⟨by omega, Or.inl (by omega), by simp,
          fun j _ _ ↦ ⟨by omega, by omega, by omega⟩⟩, hx⟩
      · exact ⟨6 * k + 3, ⟨by omega, Or.inr ⟨by omega, by omega⟩, by simp,
          fun j _ _ ↦ ⟨by omega, by omega, by omega⟩⟩, hx⟩
      · exact ⟨6 * k + 5, ⟨by omega, Or.inr ⟨by omega, by omega⟩, by simp,
          fun j _ _ ↦ ⟨by omega, by omega, by omega⟩⟩, hx⟩
  have hd_split1 : Disjoint (T.pSet (6 * k + 4)) (T.pSet 0 ∪ T.c4 0) :=
    disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
      disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩
  have hEk_mem : T.tripleE none (3 * k + 2) k k (3 * k) ∈
      colorPartition T.toGraph (3 * k + 2) := by
    rw [hπ_end]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
  have hdA1 : classDeg T.toGraph (T.pSet (6 * k + 4)) (T.singSet s0) = some 1 := by
    have hsp1 : T.sp s0 (6 * k + 4) = true := by
      rw [hsp s0 _ (by omega)]; exact decide_eq_true rfl
    simpa [hsp1] using (T.classDeg_pSet_singSet (by omega) (by omega) (i := 6 * k + 4)
      (by omega) s0).1
  have hdB1 : classDeg T.toGraph (T.pSet 0 ∪ T.c4 0) (T.singSet s0) = some 0 := by
    have z0 : classDeg T.toGraph (T.pSet 0) (T.singSet s0) = some 0 := by
      have hs_0 : T.sp s0 0 = false := by
        rw [hsp s0 0 (by omega)]; exact decide_eq_false (by omega)
      simpa [hs_0] using
        (T.classDeg_pSet_singSet (by omega) (by omega) (i := 0) (by omega) s0).1
    have za : classDeg T.toGraph (T.pSet T.a) (T.singSet s0) = some 0 := by
      have hs_a : T.sp s0 T.a = false := by
        rw [ha, hsp s0 _ (by omega)]; exact decide_eq_false (by omega)
      simpa [hs_a] using (T.classDeg_pSet_singSet (by omega) (by omega) (i := T.a) (by omega) s0).1
    have zb : classDeg T.toGraph (T.pSet T.b) (T.singSet s0) = some 0 := by
      have hs_b : T.sp s0 T.b = false := by
        rw [hb, hsp s0 _ (by omega)]; exact decide_eq_false (by omega)
      simpa [hs_b] using (T.classDeg_pSet_singSet (by omega) (by omega) (i := T.b) (by omega) s0).1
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
  have hu0_Ek : u0 ∈ T.tripleE none (3 * k + 2) k k (3 * k) :=
    hEk_eq ▸ mem_union_right _ (mem_union_left _ hu0)
  have hEk_ne1 : T.c6 (3 * k + 2) (3 * k + 2) (3 * k) ≠
      T.tripleE none (3 * k + 2) k k (3 * k) :=
    fun e ↦ hu0_not_c6 (3 * k) le_rfl (e.symm ▸ hu0_Ek)
  have hEk_ne2 : T.singSet s0 ≠ T.tripleE none (3 * k + 2) k k (3 * k) :=
    fun e ↦ Finset.disjoint_left.1 (T.pSet_disjoint_singSet 0 s0) hu0 (e.symm ▸ hu0_Ek)
  have hEk_not : T.tripleE none (3 * k + 2) k k (3 * k) ∉
      (range (3 * k)).image (T.c6 (3 * k + 2) (3 * k + 2)) := by
    simp only [mem_image, mem_range, not_exists, not_and]
    exact fun r hr e ↦ hu0_not_c6 r (by omega) (e ▸ hu0_Ek)
  rw [hπ_end, erase_insert_of_ne hEk_ne1, erase_insert_of_ne hEk_ne2, erase_insert hEk_not] at hπ1
  have h0c4_mem : T.pSet 0 ∪ T.c4 0 ∈ colorPartition T.toGraph (3 * k + 2 + 1) := by
    rw [hπ1]; exact mem_insert_of_mem (mem_insert_self _ _)
  have hd0_c4 : Disjoint (T.pSet 0) (T.c4 0) :=
    disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
  have hd0_p : classDeg T.toGraph (T.pSet 0) (T.pSet (6 * k + 4)) = some 0 := by
    have g := T.classDeg_pSet_k22 (by omega) (by omega) (i := 0) (j := 6 * k + 4)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rwa [hk22, Bool.toNat_false, mul_zero] at g
  have hdc4_p : classDeg T.toGraph (T.c4 0) (T.pSet (6 * k + 4)) = some 1 :=
    classDeg_union_left
      (T.classDeg_pSet_consec (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)))
      (T.classDeg_pSet_consec (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)))
  have hc6_zero_p : ∀ r ≤ 3 * k,
      classDeg T.toGraph (T.c6 (3 * k + 2) (3 * k + 2) r) (T.pSet (6 * k + 4)) = some 0 :=
    fun r hr ↦ by
      have g1 := T.classDeg_pSet_k22 (by omega) (by omega) (i := 3 * k + 2 - 1 - r)
        (j := 6 * k + 4) (by omega) (by omega) (by omega) (by omega) (by omega)
      have g2 := T.classDeg_pSet_k22 (by omega) (by omega) (i := 3 * k + 2 + r)
        (j := 6 * k + 4) (by omega) (by omega) (by omega) (by omega) (by omega)
      have g3 := T.classDeg_pSet_k22 (by omega) (by omega) (i := T.nP - 1 - r)
        (j := 6 * k + 4) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [hk22, Bool.toNat_false, mul_zero] at g1 g2 g3
      exact classDeg_union_left g1 (classDeg_union_left g2 g3)
  obtain ⟨hs2, hπ2⟩ := hs1.next h0c4_mem rfl hd0_c4 hd0_p hdc4_p (by decide)
    (fun X hX hXne ↦ by
      rw [hπ1, mem_insert, mem_insert, mem_insert, mem_insert, mem_image] at hX
      rcases hX with rfl | rfl | rfl | rfl | ⟨r, hr, rfl⟩
      · exact isBalancedWrt_of_classDeg_some (T.classDeg_pSet_self (by omega) (by omega) (by omega))
      · exact absurd rfl hXne
      · exact isBalancedWrt_of_classDeg_some (hc6_zero_p (3 * k) le_rfl)
      · exact isBalancedWrt_of_classDeg_some
          (T.classDeg_pSet_singSet (by omega) (by omega) (i := 6 * k + 4) (by omega) s0).2
      · rw [mem_range] at hr
        exact isBalancedWrt_of_classDeg_some (hc6_zero_p r (by omega)))
  have hp_ne : T.pSet (6 * k + 4) ≠ T.pSet 0 ∪ T.c4 0 :=
    fun e ↦ Finset.disjoint_left.1 hd_split1 (e.symm ▸ mem_union_left _ hu0) (mem_union_left _ hu0)
  have h0c4_not : T.pSet 0 ∪ T.c4 0 ∉
      insert (T.c6 (3 * k + 2) (3 * k + 2) (3 * k))
        (insert (T.singSet s0) ((range (3 * k)).image (T.c6 (3 * k + 2) (3 * k + 2)))) := by
    simp only [mem_insert, mem_image, mem_range, not_or, not_exists, not_and]
    exact ⟨fun e ↦ hu0_not_c6 (3 * k) le_rfl (e ▸ mem_union_left _ hu0),
      fun e ↦ Finset.disjoint_left.1 (T.pSet_disjoint_singSet 0 s0) hu0
        (e.symm ▸ mem_union_left _ hu0),
      fun r hr e ↦ hu0_not_c6 r (by omega) (e ▸ mem_union_left _ hu0)⟩
  rw [hπ1, erase_insert_of_ne hp_ne, erase_insert h0c4_not] at hπ2
  refine ⟨hval, T.isLongRefinement_of_midpoint_t0 (by omega) (by omega) (by omega)
    (by omega) (by omega) (fun i _ j _ ↦ hk22 i j) ?_ ?_, hdeg⟩
  · have e1 : T.nP + T.nS - 1 - T.ell - 1 - min T.ell (T.a - T.ell - 1) = 3 * k + 2 + 1 + 1 := by
      omega
    have e2 : T.a - T.ell - 1 - min T.ell (T.a - T.ell - 1) = 0 := by omega
    have e3 : T.ell - min T.ell (T.a - T.ell - 1) = 0 := by omega
    rw [e1, e2, e3]; exact hs2
  · have e1 : T.nP + T.nS - 1 - T.ell - 1 - min T.ell (T.a - T.ell - 1) = 3 * k + 2 + 1 + 1 := by
      omega
    rw [e1, hπ2]
    have hsing1 : (univ : Finset (Fin T.nS)).image T.singSet = {T.singSet s0} := by
      ext S; simp only [mem_image, mem_univ, true_and, mem_singleton]
      refine ⟨fun ⟨s, hs⟩ ↦ hs ▸ congrArg T.singSet (Fin.ext (by have := s.2; dsimp [s0]; omega)),
        fun h ↦ ⟨s0, h.symm⟩⟩
    simp only [LRTemplate.c6FwdPart_eq_union]
    simp only [↓reduceIte, hsing1, Nat.sub_zero, Nat.add_zero]
    rw [show T.a - T.ell = 3 * k + 2 by omega,
      show min T.ell (3 * k + 2 - 1) = 3 * k + 1 by omega,
      show 3 * k + 2 - (3 * k + 1) = 1 by omega,
      hell, Icc_self, image_singleton, Nat.sub_self]
    have ht1f : ¬ ((0 : ℕ) = 1 ∧ 0 < T.nS) := by simp
    simp only [ht1f, ↓reduceDIte, union_empty]
    ext X
    simp only [mem_insert, mem_union, mem_image, mem_filter, mem_range, mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | ⟨r, hr, rfl⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨0, ⟨by omega, Or.inl (by omega)⟩, rfl⟩))
      · exact Or.inl (Or.inr rfl)
      · exact Or.inl (Or.inl (Or.inr ⟨6 * k + 4, ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩, rfl⟩))
      · exact Or.inr ⟨3 * k, by omega, rfl⟩
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inr ⟨r, by omega, rfl⟩
    · rintro (((rfl | ⟨i, ⟨hi, hcond⟩, rfl⟩) | rfl) | ⟨r, hr, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · have : i = 0 ∨ i = 6 * k + 4 := by omega
        rcases this with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · by_cases hrk : r = 3 * k
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hrk ▸ rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, by omega, rfl⟩))))

theorem oddLR23_5_spec (k : ℕ) :
    ValidLRString (oddLR23_5 k) ∧
    IsLongRefinement (stringGraph (oddLR23_5 k)) ∧
    degreeSet (stringGraph (oddLR23_5 k)) = {2, 3} :=
  oddLR23_5_spec_aux k (stringTemplate (oddLR23_5 k)) rfl

/-! ### Complete forward verification of all `11` `{2, 3}` string families and Observation 3.3 -/

theorem isEvenLR23String_spec {w : List LRSymbol} (hw : IsEvenLR23String w) :
    ValidLRString w ∧ IsLongRefinement (stringGraph w) ∧ degreeSet (stringGraph w) = {2, 3} := by
  rcases hw with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨evenLR23_1_valid, evenLR23_1_spec.1, evenLR23_1_spec.2⟩
  · exact evenLR23_2_spec k
  · exact evenLR23_3_spec k
  · exact evenLR23_4_spec k
  · exact evenLR23_5_spec k
  · exact evenLR23_6_spec k

theorem isOddLR23String_spec {w : List LRSymbol} (hw : IsOddLR23String w) :
    ValidLRString w ∧ IsLongRefinement (stringGraph w) ∧ degreeSet (stringGraph w) = {2, 3} := by
  rcases hw with rfl | rfl | ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨oddLR23_1_valid, oddLR23_1_spec.1, oddLR23_1_spec.2⟩
  · exact ⟨oddLR23_2_base_valid, oddLR23_2_base_spec.1, oddLR23_2_base_spec.2⟩
  · exact oddLR23_2_spec k
  · exact ⟨oddLR23_3_base_valid, oddLR23_3_base_spec.1, oddLR23_3_base_spec.2⟩
  · exact oddLR23_3_spec k
  · exact oddLR23_4_spec k
  · exact oddLR23_5_spec k

theorem isLR23String_spec {w : List LRSymbol} (hw : IsLR23String w) :
    ValidLRString w ∧ IsLongRefinement (stringGraph w) ∧ degreeSet (stringGraph w) = {2, 3} :=
  hw.elim isEvenLR23String_spec isOddLR23String_spec

instance instDecidableRelConeOverEven5 (k : ℕ) : DecidableRel (coneOverEven5 k).Adj :=
  instDecidableRelConeGraph _ _

/-- Every `coneOverEven5 k` is a long-refinement graph with `degreeSet = {3, 6k + 8}`. -/
theorem coneOverEven5_spec (k : ℕ) :
    IsLongRefinement (coneOverEven5 k) ∧ degreeSet (coneOverEven5 k) = {3, 6 * k + 8} := by
  obtain ⟨_, hLR, hdeg, hc2⟩ := evenLR23_5_spec_with_deg2_card k
  have hcone := coneGraph_isLongRefinement_of_degreeSet_two_three (stringGraph (evenLR23_5 k))
    hLR hdeg (by rw [hc2]; omega)
  simp only [coneOverEven5_eq_coneGraph] at hcone ⊢
  rw [hc2] at hcone
  exact ⟨hcone.1,
    (congrArg (@degreeSet _ _ (coneOverEven5 k)) (Subsingleton.elim _ _)).trans hcone.2⟩

/-- **Observation 3.3** (`main.tex:515-521`): there are infinitely many finite degree sets `S`
containing `3` that are realized as `degreeSet G` of a finite long-refinement graph `G`. -/
theorem obs_infinite_degreeSets_with_three :
    {S : Finset ℕ | 3 ∈ S ∧
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W) (_ : G.LocallyFinite),
        IsLongRefinement G ∧ degreeSet G = S}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ ({3, 6 * k + 8} : Finset ℕ)) (fun k₁ k₂ heq ↦ ?_) (fun k ↦ ?_)
  · dsimp only at heq
    have hm : 6 * k₁ + 8 ∈ ({3, 6 * k₂ + 8} : Finset ℕ) := by
      rw [← heq]; exact mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at hm
    omega
  · obtain ⟨hLR, hdeg⟩ := coneOverEven5_spec k
    exact ⟨mem_insert_self 3 _, Option (LRVertex (stringTemplate (evenLR23_5 k))),
      inferInstance, inferInstance, coneOverEven5 k, inferInstance, hLR, hdeg⟩

end Papers.arxiv_2510_20802
