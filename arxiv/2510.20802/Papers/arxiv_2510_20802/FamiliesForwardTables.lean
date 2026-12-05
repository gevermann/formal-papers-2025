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

public import Papers.arxiv_2510_20802.FamiliesForward

/-!
# Forward Long-Refinement Proofs for `{3, 4}` Infinite Families (Tables 1–3)

This module proves `IsLongRefinement` and `degreeSet = {3, 4}` for all `6` infinite `{3, 4}`
long-refinement families (`table1Col1`, `table1Col2`, `table2Col1`, `table2Col2`, `table3Col1`,
`table3Col2`, summarized in `isInfiniteDeg34Template_spec`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

private lemma mem_range'_iff (a : ℕ) : ∀ s n, a ∈ List.range' s n ↔ s ≤ a ∧ a < s + n
  | _, 0 => by simp
  | s, n + 1 => by rw [List.range'_succ, List.mem_cons, mem_range'_iff a (s + 1) n]; omega

private lemma deg34_col1_degrees (T : LRTemplate) (nP a b c L : ℕ)
    (ha2 : 2 ≤ a) (hab : a < b) (hbP : b < nP)
    (hc_add : c + (nP - 1 - b) = a)
    (hell_gt : L < nP - 1 - b) (hd_ge : L + 2 ≤ c - 1)
    (hTP : T.nP = nP) (hTS : T.nS = 1) (hTa : T.a = a) (hTb : T.b = b)
    (hTc : T.a - T.ell = c)
    (hk22_val : ∀ i < nP, ∀ j < nP,
      T.k22 i j = decide ((i = c - 1 ∧ j = nP - 1) ∨ (i = nP - 1 ∧ j = c - 1)))
    (hsp_val : ∀ (s : Fin T.nS) (i : ℕ), i < nP → T.sp s i = decide (i = c - 2 ∨ i = c))
    (hintr_val : ∀ i < nP, T.intr i =
      decide (i ≠ 0 ∧ i ≠ c - 2 ∧ i ≠ c - 1 ∧ i ≠ c ∧ i ≠ a ∧ i ≠ b ∧ i ≠ nP - 1)) :
    (∀ x ∈ T.pSet (c - 1) ∪ T.singSet ⟨0, by rw [hTS]; exact Nat.zero_lt_one⟩,
      T.toGraph.degree x = 4) ∧
    (∀ x ∈ T.remSet 1 0, T.toGraph.degree x = 3) := by
  let s0 : Fin T.nS := ⟨0, by rw [hTS]; exact Nat.zero_lt_one⟩
  have haT : 2 ≤ T.a := hTa.symm ▸ ha2
  have habT : T.a < T.b := by rw [hTa, hTb]; exact hab
  have hbT : T.b < T.nP := by rw [hTb, hTP]; exact hbP
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases mem_union.1 hx with h1 | h2
    · have hcm1 : c - 1 < T.nP := by rw [hTP]; omega
      obtain ⟨β, rfl⟩ := (T.mem_pSet_iff hcm1).1 h1
      rw [T.degree_pair haT habT hbT]
      have hk1 : (univ.filter (fun j : Fin T.nP ↦
          T.pairK22 ⟨c - 1, hcm1⟩ j = true)).card = 1 := by
        have hf : univ.filter (fun j : Fin T.nP ↦ T.pairK22 ⟨c - 1, hcm1⟩ j = true) =
            {⟨nP - 1, by rw [hTP]; omega⟩} :=
          eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, by
            have hj := hk22_val (c - 1) (by omega) (nP - 1) (by omega)
            simp only [LRTemplate.k22_eq_dite, hcm1, show nP -
              1 < T.nP by rw [hTP]; omega, and_self,
              ↓reduceDIte] at hj
            rw [hj]; simp⟩,
            fun j hj ↦ Fin.ext (by
              rw [mem_filter] at hj
              have hkv := hk22_val (c - 1) (by omega) j.1 (hTP ▸ j.2)
              simp only [LRTemplate.k22_eq_dite, hcm1, j.2, and_self, ↓reduceDIte] at hkv
              rw [hkv, decide_eq_true_eq] at hj
              dsimp; omega)⟩
        rw [hf, card_singleton]
      have hs0_c : (univ.filter (fun s : Fin T.nS ↦
          T.singPair s ⟨c - 1, hcm1⟩ = true)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro s _
        have h1s := hsp_val s (c - 1) (by omega)
        simp only [LRTemplate.sp_eq_dite, hcm1, ↓reduceDIte] at h1s
        rw [h1s, decide_eq_true_eq]; omega
      have hi0 : T.internalEdge ⟨c - 1, hcm1⟩ = false := by
        have h1i := hintr_val (c - 1) (by omega)
        simp only [LRTemplate.intr_eq_dite, hcm1, ↓reduceDIte] at h1i
        rw [h1i]; simp
      rw [hk1, hs0_c, hi0]
      simp only [Bool.toNat_false, hTP, hTa, hTb]
      split_ifs <;> omega
    · rw [mem_singleton.1 h2, T.degree_sing haT habT]
      have hse0 : (univ.filter (fun s' : Fin T.nS ↦ T.singEdge s0 s' = true)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro s' _
        have : s' = s0 := Fin.ext (by have := s'.2; dsimp [s0]; omega)
        subst this; simp [T.singEdge_irrefl]
      have hsp2 : (univ.filter (fun j : Fin T.nP ↦ T.singPair s0 j = true)).card = 2 := by
        have heq : univ.filter (fun j : Fin T.nP ↦ T.singPair s0 j = true) =
            {⟨c - 2, by rw [hTP]; omega⟩, ⟨c, by rw [hTP]; omega⟩} := by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          have h1s := hsp_val s0 j.1 (hTP ▸ j.2)
          simp only [LRTemplate.sp_eq_dite, j.2, ↓reduceDIte] at h1s
          rw [h1s, decide_eq_true_eq]
          exact ⟨fun h ↦ h.imp Fin.ext Fin.ext,
            fun h ↦ h.imp (congrArg Fin.val) (congrArg Fin.val)⟩
        rw [heq, card_pair (fun e ↦ by have := congrArg Fin.val e; simp at this; omega)]
      rw [hsp2, hse0]
  · simp only [LRTemplate.remSet_eq_biUnion, hTc, Nat.add_zero, mem_biUnion, mem_filter,
    mem_range] at hx
    obtain ⟨i, ⟨hi, hcond⟩, hxi⟩ := hx
    have hiP : i < nP := hTP ▸ hi
    have hne_cm1 : i ≠ c - 1 := by omega
    obtain ⟨β, rfl⟩ := (T.mem_pSet_iff hi).1 hxi
    rw [T.degree_pair haT habT hbT]
    have hk_c : (univ.filter (fun j : Fin T.nP ↦ T.pairK22 ⟨i, hi⟩ j = true)).card =
        if i = nP - 1 then 1 else 0 := by
      by_cases hie : i = nP - 1
      · simp only [hie, ↓reduceIte]
        have hf : univ.filter (fun j : Fin T.nP ↦ T.pairK22 ⟨nP - 1, hie ▸ hi⟩ j = true) =
            {⟨c - 1, by rw [hTP]; omega⟩} :=
          eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, by
            have hj := hk22_val (nP - 1) (by omega) (c - 1) (by omega)
            simp only [LRTemplate.k22_eq_dite, show nP - 1 < T.nP by rw [hTP]; omega,
              show c - 1 < T.nP by rw [hTP]; omega, and_self, ↓reduceDIte] at hj
            rw [hj]; simp⟩,
            fun j hj ↦ Fin.ext (by
              rw [mem_filter] at hj
              have hkv := hk22_val (nP - 1) (by omega) j.1 (hTP ▸ j.2)
              simp only [LRTemplate.k22_eq_dite, show nP - 1 < T.nP by rw [hTP]; omega,
                j.2, and_self, ↓reduceDIte] at hkv
              rw [hkv, decide_eq_true_eq] at hj
              dsimp; omega)⟩
        rw [hf, card_singleton]
      · simp only [hie, ↓reduceIte]; rw [card_eq_zero, filter_eq_empty_iff]; intro j _
        have hj := hk22_val i hiP j.1 (hTP ▸ j.2)
        simp only [LRTemplate.k22_eq_dite, hi, j.2, and_self, ↓reduceDIte] at hj
        rw [hj, decide_eq_true_eq]; omega
    have hs_c : (univ.filter (fun s : Fin T.nS ↦ T.singPair s ⟨i, hi⟩ = true)).card =
        if i = c - 2 ∨ i = c then 1 else 0 := by
      by_cases hsc : i = c - 2 ∨ i = c
      · simp only [hsc, ↓reduceIte]
        have hspi_t : T.singPair s0 ⟨i, hi⟩ = true := by
          have h1s := hsp_val s0 i hiP
          simp only [LRTemplate.sp_eq_dite, hi,
            ↓reduceDIte] at h1s; rw [h1s]; exact decide_eq_true hsc
        have hf : univ.filter (fun s : Fin T.nS ↦ T.singPair s ⟨i, hi⟩ = true) = {s0} :=
          eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hspi_t⟩,
            fun s _ ↦ Fin.ext (by have := s.2; dsimp [s0]; omega)⟩
        rw [hf, card_singleton]
      · simp only [hsc, ↓reduceIte]; rw [card_eq_zero, filter_eq_empty_iff]; intro s _
        have h1s := hsp_val s i hiP
        simp only [LRTemplate.sp_eq_dite, hi, ↓reduceDIte] at h1s; rw [h1s,
          decide_eq_true_eq]; exact hsc
    have hint_i : T.internalEdge ⟨i, hi⟩ =
        decide (i ≠ 0 ∧ i ≠ c - 2 ∧ i ≠ c - 1 ∧ i ≠ c ∧ i ≠ a ∧ i ≠ b ∧ i ≠ nP - 1) := by
      simpa [LRTemplate.intr_eq_dite, hi] using hintr_val i hiP
    rw [hk_c, hs_c, hint_i]
    simp only [hTP, hTa, hTb]
    by_cases hspec : i = 0 ∨ i = c - 2 ∨ i = c ∨ i = a ∨ i = b ∨ i = nP - 1
    · have hd_f : decide (i ≠ 0 ∧ i ≠ c - 2 ∧ i ≠ c - 1 ∧ i ≠ c ∧ i ≠ a ∧ i ≠ b ∧ i ≠ nP - 1) =
          false := decide_eq_false (by omega)
      rw [hd_f, Bool.toNat_false]
      split_ifs <;> omega
    · have hd_t : decide (i ≠ 0 ∧ i ≠ c - 2 ∧ i ≠ c - 1 ∧ i ≠ c ∧ i ≠ a ∧ i ≠ b ∧ i ≠ nP - 1) =
          true := decide_eq_true (by omega)
      rw [hd_t, Bool.toNat_true]
      split_ifs <;> omega

private lemma deg34_col1_peel (T : LRTemplate) (nP a b c L : ℕ)
    (ha2 : 2 ≤ a) (hab : a < b) (hbP : b < nP)
    (hc_add : c + (nP - 1 - b) = a)
    (hell_gt : L < nP - 1 - b) (hd_ge : L + 2 ≤ c - 1)
    (hTP : T.nP = nP) (hTS : T.nS = 1) (hTa : T.a = a) (hTb : T.b = b)
    (hTell : T.ell = nP - 1 - b) (hTc : T.a - T.ell = c)
    (hk22_val : ∀ i < nP, ∀ j < nP,
      T.k22 i j = decide ((i = c - 1 ∧ j = nP - 1) ∨ (i = nP - 1 ∧ j = c - 1)))
    (hsp_val : ∀ (s : Fin T.nS) (i : ℕ), i < nP → T.sp s i = decide (i = c - 2 ∨ i = c))
    (hintr_val : ∀ i < nP, T.intr i =
      decide (i ≠ 0 ∧ i ≠ c - 2 ∧ i ≠ c - 1 ∧ i ≠ c ∧ i ≠ a ∧ i ≠ b ∧ i ≠ nP - 1)) :
    degreeSet T.toGraph = {3, 4} ∧
    CRStepState T.toGraph (1 + 1 + L) (T.c6 (T.a - T.ell - 1) (T.a - T.ell) L)
      (T.remSet 1 (L + 1)) ∧
    colorPartition T.toGraph (1 + 1 + L) = T.peelPart 1 L := by
  have haT : 2 ≤ T.a := hTa.symm ▸ ha2
  have habT : T.a < T.b := by rw [hTa, hTb]; exact hab
  have hbT : T.b < T.nP := by rw [hTb, hTP]; exact hbP
  have hintr_t : ∀ i, 0 < i → i < nP - 1 → i ≠ c - 2 → i ≠ c - 1 → i ≠ c →
      i ≠ a → i ≠ b → T.intr i = true := fun i h0 hn hc2 hc1 hc0 ha' hb' ↦ by
    rw [hintr_val i (by omega)]
    exact decide_eq_true ⟨by omega, hc2, hc1, hc0, ha', hb', by omega⟩
  obtain ⟨hdegM, hdegR⟩ := deg34_col1_degrees T nP a b c L ha2 hab hbP hc_add hell_gt hd_ge
    hTP hTS hTa hTb hTc hk22_val hsp_val hintr_val
  obtain ⟨hd_set, hs2, hπ2⟩ := T.init_peel_t1 haT habT hbT hTS
    (by rw [hTell]; omega) (by rw [hTc]; omega) 4 3 (by decide)
    (by rw [hTc]; exact hdegM) hdegR
    (by simp only [hTc]
        rw [hintr_val (c - 1) (by omega), hsp_val _ (c - 1) (by omega),
          decide_eq_false (by simp), decide_eq_false (by omega)])
    (by simp only [hTc]
        rw [hsp_val _ (c - 2) (by omega), hsp_val _ c (by omega),
          decide_eq_true (Or.inl rfl), decide_eq_true (Or.inr rfl)])
    (by simp only [hTc, hTP]
        rw [hsp_val _ (nP - 1) (by omega), hsp_val _ c (by omega)]
        apply decide_eq_not_decide; omega)
    (by simp only [hTc, hTP]
        rw [hk22_val (c - 1) (by omega) (nP - 1) (by omega), hsp_val _ c (by omega),
          decide_eq_true (Or.inl ⟨rfl, rfl⟩), decide_eq_true (Or.inr rfl)])
    (fun j hj hne ↦ by
      simp only [hTc, hTP] at hj hne ⊢
      rw [hk22_val (c - 1) (by omega) j hj, decide_eq_false_iff_not]; omega)
    (fun j hj h1 h2 h3 _ ↦ by
      simp only [hTc, hTP] at hj h1 h2 h3
      rw [hsp_val _ j hj, decide_eq_false_iff_not]; omega)
  obtain ⟨hsL, hπL⟩ := T.peel_c6_chain haT habT hbT 1 L (Or.inr rfl)
    (by rw [hTc]; omega) (by rw [hTc]; omega) (by rw [hTell]; omega)
    (fun _ _ i hi j hj hn ↦ by
      rw [hTP] at hi; rw [hTc, hTP] at hj hn
      rw [hk22_val i hi j (by omega), decide_eq_false_iff_not]; omega)
    (fun m hm ↦ by
      refine Or.inr ⟨Or.inl rfl, ?_, ?_⟩
      · simp only [hTc]
        by_cases hm0 : m = 0
        · subst hm0; simp only [Nat.sub_zero, Nat.add_zero]
          rw [hintr_val (c - 1 - 1) (by omega), hintr_val c (by omega),
            decide_eq_false (by simp [show c - 1 - 1 = c - 2 by omega]),
            decide_eq_false (by simp)]
        · rw [hintr_t (c - 1 - 1 - m) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega),
            hintr_t (c + m) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega)]
      · simp only [hTc, hTP]
        by_cases hm0 : m = 0
        · subst hm0; simp only [Nat.sub_zero, Nat.add_zero]
          rw [hintr_val (nP - 1) (by omega), hintr_val c (by omega),
            decide_eq_false (by simp), decide_eq_false (by simp)]
        · rw [hintr_t (nP - 1 - m) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega),
            hintr_t (c + m) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega)])
    (fun s _ ↦ by
      refine ⟨by simp only [hTc]
                 rw [hsp_val s (c - 2) (by omega), hsp_val s c (by omega),
                   decide_eq_true (Or.inl rfl), decide_eq_true (Or.inr rfl)],
        by simp only [hTc, hTP]
           rw [hsp_val s (nP - 1) (by omega), hsp_val s c (by omega)]
           apply decide_eq_not_decide; omega,
        by simp only [hTc, hTP]
           rw [hk22_val (c - 1) (by omega) (nP - 1) (by omega), hsp_val s c (by omega),
             decide_eq_true (Or.inl ⟨rfl, rfl⟩), decide_eq_true (Or.inr rfl)],
        fun m hm1 hmL ↦ ⟨?_, ?_, ?_⟩⟩
      · simp only [hTc]; rw [hsp_val s (c - 2 - m) (by omega), decide_eq_false_iff_not]; omega
      · simp only [hTc]; rw [hsp_val s (c + m) (by omega), decide_eq_false_iff_not]; omega
      · simp only [hTP]; rw [hsp_val s (nP - 1 - m) (by omega), decide_eq_false_iff_not]; omega)
    hs2 hπ2
  rw [Finset.pair_comm] at hd_set
  exact ⟨hd_set, hsL, hπL⟩

private lemma deg34_col1_spec (T : LRTemplate) (nP a b c L : ℕ) (intrL : List ℕ)
    (hT : T = mkLRTemplate nP 1 a b intrL [(c - 1, nP - 1)] [(0, c - 2), (0, c)] [])
    (ha2 : 2 ≤ a) (hab : a < b) (hbP : b < nP)
    (hc_add : c + (nP - 1 - b) = a)
    (hell_gt : L < nP - 1 - b) (hd_ge : L + 2 ≤ c - 1)
    (hintrL : ∀ i < nP, i ∈ intrL ↔
      i ≠ 0 ∧ i ≠ c - 2 ∧ i ≠ c - 1 ∧ i ≠ c ∧ i ≠ a ∧ i ≠ b ∧ i ≠ nP - 1)
    (hcore : (b = a + 2 ∧ c - 1 = L + 2 ∧ nP - 1 - b = L + 1) ∨
      (b = a + 1 ∧ c - 1 = L + 4 ∧ nP - 1 - b = L + 1) ∨
      (b = a + 1 ∧ c - 1 = L + 2 ∧ nP - 1 - b = L + 2)) :
    IsLongRefinement T.toGraph ∧ degreeSet T.toGraph = {3, 4} := by
  have hTP : T.nP = nP := by rw [hT]; rfl
  have hTS : T.nS = 1 := by rw [hT]; rfl
  have hTa : T.a = a := by rw [hT]; rfl
  have hTb : T.b = b := by rw [hT]; rfl
  have hTell : T.ell = nP - 1 - b := by rw [hT]; rfl
  have hTc : T.a - T.ell = c := by rw [hTa, hTell]; omega
  have hk22_val : ∀ i < nP, ∀ j < nP,
      T.k22 i j = decide ((i = c - 1 ∧ j = nP - 1) ∨ (i = nP - 1 ∧ j = c - 1)) := by
    intro i hi j hj
    by_cases hcl : (i ≤ j + 1 ∧ j ≤ i + 1) ∨ (i = 0 ∧ (j = a ∨ j = b)) ∨
        (j = 0 ∧ (i = a ∨ i = b))
    · rw [T.k22_clean i j (by rwa [hTa, hTb])]
      symm; rw [decide_eq_false_iff_not]; omega
    · rw [hT, mkLRTemplate_k22 hi hj hcl]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, decide_eq_decide]
      tauto
  have hsp_val : ∀ (s : Fin T.nS) (i : ℕ), i < nP → T.sp s i = decide (i = c - 2 ∨ i = c) := by
    intro s i hi
    subst hT
    let s' : Fin 1 := ⟨s.1, s.2⟩
    have hs0' : s'.1 = 0 := by omega
    exact (mkLRTemplate_sp s' hi).trans
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, hs0', true_and])
  have hintr_val : ∀ i < nP, T.intr i =
      decide (i ≠ 0 ∧ i ≠ c - 2 ∧ i ≠ c - 1 ∧ i ≠ c ∧ i ≠ a ∧ i ≠ b ∧ i ≠ nP - 1) := by
    intro i hi
    rw [hT, mkLRTemplate_intr hi, decide_eq_decide]
    exact hintrL i hi
  clear hT hintrL
  have haT : 2 ≤ T.a := hTa.symm ▸ ha2
  have habT : T.a < T.b := by rw [hTa, hTb]; exact hab
  have hbT : T.b < T.nP := by rw [hTb, hTP]; exact hbP
  have hintr_t : ∀ i, 0 < i → i < nP - 1 → i ≠ c - 2 → i ≠ c - 1 → i ≠ c →
      i ≠ a → i ≠ b → T.intr i = true := fun i h0 hn hc2 hc1 hc0 ha' hb' ↦ by
    rw [hintr_val i (by omega)]
    exact decide_eq_true ⟨by omega, hc2, hc1, hc0, ha', hb', by omega⟩
  obtain ⟨hd_set, hsL, hπL⟩ := deg34_col1_peel T nP a b c L ha2 hab hbP hc_add hell_gt hd_ge
    hTP hTS hTa hTb hTell hTc hk22_val hsp_val hintr_val
  have hk22_other : ∀ i < T.nP, ∀ j < T.nP,
      ¬ ((1 : ℕ) = 1 ∧ ((i = T.a - T.ell - 1 ∧ j = T.nP - 1) ∨
        (i = T.nP - 1 ∧ j = T.a - T.ell - 1))) → T.k22 i j = false := fun i hi j hj hn ↦ by
    rw [hTc, hTP] at hn; rw [hTP] at hi hj
    rw [hk22_val i hi j hj, decide_eq_false_iff_not]; omega
  have hintr_L : ((1 : ℕ) = 0 ∧ L = 0 ∧ T.intr (T.a - T.ell - 1) = false ∧
      T.intr (T.a - T.ell) = false ∧ T.intr (T.nP - 1) = true) ∨
    (((1 : ℕ) = 1 ∨ 1 ≤ L) ∧ T.intr (T.a - T.ell - 1 - 1 - L) = T.intr (T.a - T.ell + L) ∧
      T.intr (T.nP - 1 - L) = T.intr (T.a - T.ell + L)) :=
    Or.inr ⟨Or.inl rfl,
      by simp only [hTc]
         by_cases hL0 : L = 0
         · subst hL0; simp only [Nat.sub_zero, Nat.add_zero]
           rw [hintr_val (c - 1 - 1) (by omega), hintr_val c (by omega),
             decide_eq_false (by simp [show c - 1 - 1 = c - 2 by omega]),
             decide_eq_false (by simp)]
         · rw [hintr_t (c - 1 - 1 - L) (by omega) (by omega) (by omega) (by omega)
               (by omega) (by omega) (by omega),
             hintr_t (c + L) (by omega) (by omega) (by omega) (by omega)
               (by omega) (by omega) (by omega)],
      by simp only [hTc, hTP]
         by_cases hL0 : L = 0
         · subst hL0; simp only [Nat.sub_zero, Nat.add_zero]
           rw [hintr_val (nP - 1) (by omega), hintr_val c (by omega),
             decide_eq_false (by simp), decide_eq_false (by simp)]
         · rw [hintr_t (nP - 1 - L) (by omega) (by omega) (by omega) (by omega)
               (by omega) (by omega) (by omega),
             hintr_t (c + L) (by omega) (by omega) (by omega) (by omega)
               (by omega) (by omega) (by omega)]⟩
  have h1_end : ∀ (s : Fin T.nS), (1 : ℕ) = 1 →
      T.intr (T.a - T.ell) = T.intr (T.nP - 1) ∧
      T.sp s (T.a - T.ell - 2) = T.sp s (T.a - T.ell) ∧
      T.sp s (T.nP - 1) = !T.sp s (T.a - T.ell) ∧
      T.k22 (T.a - T.ell - 1) (T.nP - 1) = T.sp s (T.a - T.ell) ∧
      (∀ i < T.nP, i ≠ T.a - T.ell - 2 → i ≠ T.a - T.ell - 1 → i ≠ T.a - T.ell →
        i ≠ T.nP - 1 → T.sp s i = false) := fun s _ ↦
    ⟨by simp only [hTc, hTP]
        rw [hintr_val c (by omega), hintr_val (nP - 1) (by omega),
          decide_eq_false (by simp), decide_eq_false (by simp)],
     by simp only [hTc]
        rw [hsp_val s (c - 2) (by omega), hsp_val s c (by omega),
          decide_eq_true (Or.inl rfl), decide_eq_true (Or.inr rfl)],
     by simp only [hTc, hTP]; rw [hsp_val s (nP - 1) (by omega), hsp_val s c (by omega)]
        apply decide_eq_not_decide; omega,
     by simp only [hTc, hTP]
        rw [hk22_val (c - 1) (by omega) (nP - 1) (by omega), hsp_val s c (by omega),
          decide_eq_true (Or.inl ⟨rfl, rfl⟩), decide_eq_true (Or.inr rfl)],
     fun i hi h1 h2 h3 h4 ↦ by
       simp only [hTc, hTP] at hi h1 h2 h3 h4
       rw [hsp_val s i hi, decide_eq_false_iff_not]; omega⟩
  refine ⟨?_, hd_set⟩
  rcases hcore with ⟨hb2, hd1, hl1⟩ | ⟨hb1, hd2, hl1⟩ | ⟨hb1, hd1, hl2⟩
  · exact T.finish_core1 haT (by rw [hTb, hTa]; exact hb2) hbT 1 L (Or.inr rfl) hTS
      (by rw [hTc]; exact hd1) (by rw [hTell]; exact hl1) hk22_other hintr_L h1_end hsL hπL
  · exact T.finish_core2 haT (by rw [hTb, hTa]; exact hb1) hbT 1 L (Or.inr rfl) hTS
      (by rw [hTc]; exact hd2) (by rw [hTell]; exact hl1)
      (by rw [hintr_val 0 (by omega), decide_eq_false (by simp)])
      (hintr_t 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      hk22_other hintr_L h1_end hsL hπL
  · exact T.finish_core3 haT (by rw [hTb, hTa]; exact hb1) hbT 1 L (Or.inr rfl) hTS
      (by rw [hTc]; exact hd1) (by rw [hTell]; exact hl2)
      (by rw [hTa, hintr_val a (by omega), decide_eq_false (by simp)])
      (by rw [hTb, hintr_val b hbP, decide_eq_false (by simp)])
      hk22_other hintr_L h1_end hsL hπL

private lemma deg34_col2_spec (T : LRTemplate) (nP a b c L : ℕ) (intrL : List ℕ)
    (hT : T = mkLRTemplate nP 1 a b intrL [] [(0, c - 1), (0, nP - 1)] [])
    (ha2 : 2 ≤ a) (hab : a < b) (hbP : b < nP)
    (hc_add : c + (nP - 1 - b) = a)
    (hell_gt : L < nP - 1 - b) (hd_ge : L + 2 ≤ c - 1)
    (hintrL : ∀ i < nP, i ∈ intrL ↔ i ≠ 0 ∧ i ≠ a ∧ i ≠ b)
    (hcore : (b = a + 2 ∧ c - 1 = L + 2 ∧ nP - 1 - b = L + 1) ∨
      (b = a + 1 ∧ c - 1 = L + 4 ∧ nP - 1 - b = L + 1) ∨
      (b = a + 1 ∧ c - 1 = L + 2 ∧ nP - 1 - b = L + 2)) :
    IsLongRefinement T.toGraph ∧ degreeSet T.toGraph = {3, 4} := by
  have hTP : T.nP = nP := by rw [hT]; rfl
  have hTS : T.nS = 1 := by rw [hT]; rfl
  have hTa : T.a = a := by rw [hT]; rfl
  have hTb : T.b = b := by rw [hT]; rfl
  have hTell : T.ell = nP - 1 - b := by rw [hT]; rfl
  have hTc : T.a - T.ell = c := by rw [hTa, hTell]; omega
  let s0 : Fin T.nS := ⟨0, by rw [hTS]; exact Nat.zero_lt_one⟩
  have hk22_val : ∀ i < nP, ∀ j < nP, T.k22 i j = false := by
    intro i hi j hj
    by_cases hcl : (i ≤ j + 1 ∧ j ≤ i + 1) ∨ (i = 0 ∧ (j = a ∨ j = b)) ∨
        (j = 0 ∧ (i = a ∨ i = b))
    · exact T.k22_clean i j (by rwa [hTa, hTb])
    · rw [hT, mkLRTemplate_k22 hi hj hcl]; simp
  have hsp_val : ∀ (s : Fin T.nS) (i : ℕ), i < nP → T.sp s i = decide (i = c - 1 ∨ i = nP - 1) := by
    intro s i hi
    subst hT
    let s' : Fin 1 := ⟨s.1, s.2⟩
    exact (mkLRTemplate_sp s' hi).trans (by simp)
  have hintr_val : ∀ i < nP, T.intr i = decide (i ≠ 0 ∧ i ≠ a ∧ i ≠ b) := by
    intro i hi
    rw [hT, mkLRTemplate_intr hi]; simp [hintrL i hi]
  clear hT hintrL
  have haT : 2 ≤ T.a := hTa.symm ▸ ha2
  have habT : T.a < T.b := by rw [hTa, hTb]; exact hab
  have hbT : T.b < T.nP := by rw [hTb, hTP]; exact hbP
  have hdegM : ∀ x ∈ T.pSet (c - 1) ∪ T.singSet s0, T.toGraph.degree x = 4 := by
    intro x hx
    rcases mem_union.1 hx with h1 | h2
    · have hcm1 : c - 1 < T.nP := by rw [hTP]; omega
      obtain ⟨β, rfl⟩ := (T.mem_pSet_iff hcm1).1 h1
      rw [T.degree_pair haT habT hbT]
      have hk0 : (univ.filter (fun j : Fin T.nP ↦
          T.pairK22 ⟨c - 1, hcm1⟩ j = true)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro j _
        have hj := hk22_val (c - 1) (by omega) j.1 (hTP ▸ j.2)
        simpa [LRTemplate.k22_eq_dite, hcm1, j.2] using hj
      have hs1_c : (univ.filter (fun s : Fin T.nS ↦
          T.singPair s ⟨c - 1, hcm1⟩ = true)).card = 1 := by
        have hspi_t : T.singPair s0 ⟨c - 1, hcm1⟩ = true := by
          have h1s := hsp_val s0 (c - 1) (by omega)
          simp only [LRTemplate.sp_eq_dite, hcm1, ↓reduceDIte] at h1s; rw [h1s]; simp
        have hf : univ.filter (fun s : Fin T.nS ↦ T.singPair s ⟨c - 1, hcm1⟩ = true) = {s0} :=
          eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hspi_t⟩,
            fun s _ ↦ Fin.ext (by have := s.2; dsimp [s0]; omega)⟩
        rw [hf, card_singleton]
      have hi1 : T.internalEdge ⟨c - 1, hcm1⟩ = true := by
        have h1i := hintr_val (c - 1) (by omega)
        simp only [LRTemplate.intr_eq_dite, hcm1, ↓reduceDIte] at h1i
        rw [h1i]; exact decide_eq_true ⟨by omega, by omega, by omega⟩
      rw [hk0, hs1_c, hi1]
      simp only [Bool.toNat_true, hTP, hTa, hTb]
      split_ifs <;> omega
    · rw [mem_singleton.1 h2, T.degree_sing haT habT]
      have hse0 : (univ.filter (fun s' : Fin T.nS ↦ T.singEdge s0 s' = true)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro s' _
        have : s' = s0 := Fin.ext (by have := s'.2; dsimp [s0]; omega)
        subst this; simp [T.singEdge_irrefl]
      have hsp2 : (univ.filter (fun j : Fin T.nP ↦ T.singPair s0 j = true)).card = 2 := by
        have heq : univ.filter (fun j : Fin T.nP ↦ T.singPair s0 j = true) =
            {⟨c - 1, by rw [hTP]; omega⟩, ⟨nP - 1, by rw [hTP]; omega⟩} := by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          have h1s := hsp_val s0 j.1 (hTP ▸ j.2)
          simp only [LRTemplate.sp_eq_dite, j.2, ↓reduceDIte] at h1s
          rw [h1s, decide_eq_true_eq]
          exact ⟨fun h ↦ h.imp Fin.ext Fin.ext,
            fun h ↦ h.imp (congrArg Fin.val) (congrArg Fin.val)⟩
        rw [heq, card_pair (fun e ↦ by have := congrArg Fin.val e; simp at this; omega)]
      rw [hsp2, hse0]
  have hdegR : ∀ x ∈ T.remSet 1 0, T.toGraph.degree x = 3 := by
    intro x hx
    simp only [LRTemplate.remSet_eq_biUnion, hTc, Nat.add_zero, mem_biUnion, mem_filter,
      mem_range] at hx
    obtain ⟨i, ⟨hi, hcond⟩, hxi⟩ := hx
    have hiP : i < nP := hTP ▸ hi
    have hne_cm1 : i ≠ c - 1 := by omega
    obtain ⟨β, rfl⟩ := (T.mem_pSet_iff hi).1 hxi
    rw [T.degree_pair haT habT hbT]
    have hk0 : (univ.filter (fun j : Fin T.nP ↦ T.pairK22 ⟨i, hi⟩ j = true)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro j _
      have hj := hk22_val i hiP j.1 (hTP ▸ j.2)
      simpa [LRTemplate.k22_eq_dite, hi, j.2] using hj
    have hs_c : (univ.filter (fun s : Fin T.nS ↦ T.singPair s ⟨i, hi⟩ = true)).card =
        if i = nP - 1 then 1 else 0 := by
      by_cases hie : i = nP - 1
      · simp only [hie, ↓reduceIte]
        have hi_end : nP - 1 < T.nP := hie ▸ hi
        have hspi_t : T.singPair s0 ⟨nP - 1, hi_end⟩ = true := by
          have h1s := hsp_val s0 (nP - 1) (by omega)
          simp only [LRTemplate.sp_eq_dite, hi_end, ↓reduceDIte] at h1s; rw [h1s]; simp
        have hf : univ.filter (fun s : Fin T.nS ↦ T.singPair s ⟨nP - 1, hi_end⟩ = true) = {s0} :=
          eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hspi_t⟩,
            fun s _ ↦ Fin.ext (by have := s.2; dsimp [s0]; omega)⟩
        rw [hf, card_singleton]
      · simp only [hie, ↓reduceIte]; rw [card_eq_zero, filter_eq_empty_iff]; intro s _
        have h1s := hsp_val s i hiP
        simp only [LRTemplate.sp_eq_dite, hi, ↓reduceDIte] at h1s; rw [h1s]; simp [hne_cm1, hie]
    have hint_i : T.internalEdge ⟨i, hi⟩ = decide (i ≠ 0 ∧ i ≠ a ∧ i ≠ b) := by
      simpa [LRTemplate.intr_eq_dite, hi] using hintr_val i hiP
    rw [hk0, hs_c, hint_i]
    simp only [hTP, hTa, hTb]
    by_cases hspec : i = 0 ∨ i = a ∨ i = b
    · have hd_f : decide (i ≠ 0 ∧ i ≠ a ∧ i ≠ b) = false := decide_eq_false (by omega)
      rw [hd_f, Bool.toNat_false]
      split_ifs <;> omega
    · have hd_t : decide (i ≠ 0 ∧ i ≠ a ∧ i ≠ b) = true := decide_eq_true (by omega)
      rw [hd_t, Bool.toNat_true]
      split_ifs <;> omega
  obtain ⟨hd_set, hs2, hπ2⟩ := T.init_peel_t1 haT habT hbT hTS
    (by rw [hTell]; omega) (by rw [hTc]; omega) 4 3 (by decide)
    (by rw [hTc]; exact hdegM) hdegR
    (by simp only [hTc]
        rw [hintr_val (c - 1) (by omega), hsp_val _ (c - 1) (by omega),
          decide_eq_true ⟨by omega, by omega, by omega⟩, decide_eq_true (Or.inl rfl)])
    (by simp only [hTc]
        rw [hsp_val _ (c - 2) (by omega), hsp_val _ c (by omega),
          decide_eq_false (by omega), decide_eq_false (by omega)])
    (by simp only [hTc, hTP]
        rw [hsp_val _ (nP - 1) (by omega), hsp_val _ c (by omega)]
        apply decide_eq_not_decide; omega)
    (by simp only [hTc, hTP]
        rw [hk22_val (c - 1) (by omega) (nP - 1) (by omega), hsp_val _ c (by omega)]
        exact (decide_eq_false (by omega)).symm)
    (fun j hj _ ↦ by rw [hTc]; exact hk22_val (c - 1) (by omega) j (hTP ▸ hj))
    (fun j hj _ h2 _ h4 ↦ by
      simp only [hTc, hTP] at hj h2 h4
      rw [hsp_val _ j hj, decide_eq_false_iff_not]; omega)
  obtain ⟨hsL, hπL⟩ := T.peel_c6_chain haT habT hbT 1 L (Or.inr rfl)
    (by rw [hTc]; omega) (by rw [hTc]; omega) (by rw [hTell]; omega)
    (fun _ _ i hi j hj _ ↦ by
      rw [hTP] at hi; rw [hTc, hTP] at hj; exact hk22_val i hi j (by omega))
    (fun m hm ↦ by
      refine Or.inr ⟨Or.inl rfl, ?_, ?_⟩
      · simp only [hTc]
        rw [hintr_val (c - 1 - 1 - m) (by omega), hintr_val (c + m) (by omega)]
        simp only [decide_eq_decide]; omega
      · simp only [hTc, hTP]
        rw [hintr_val (nP - 1 - m) (by omega), hintr_val (c + m) (by omega)]
        simp only [decide_eq_decide]; omega)
    (fun s _ ↦ by
      refine ⟨by simp only [hTc]
                 rw [hsp_val s (c - 2) (by omega), hsp_val s c (by omega)]
                 simp only [decide_eq_decide]; omega,
        by simp only [hTc, hTP]
           rw [hsp_val s (nP - 1) (by omega), hsp_val s c (by omega)]
           apply decide_eq_not_decide; omega,
        by simp only [hTc, hTP]
           rw [hk22_val (c - 1) (by omega) (nP - 1) (by omega), hsp_val s c (by omega)]
           exact (decide_eq_false (by omega)).symm,
        fun m hm1 hmL ↦ ⟨?_, ?_, ?_⟩⟩
      · simp only [hTc]; rw [hsp_val s (c - 2 - m) (by omega), decide_eq_false_iff_not]; omega
      · simp only [hTc]; rw [hsp_val s (c + m) (by omega), decide_eq_false_iff_not]; omega
      · simp only [hTP]; rw [hsp_val s (nP - 1 - m) (by omega), decide_eq_false_iff_not]; omega)
    hs2 hπ2
  rw [Finset.pair_comm] at hd_set
  have hk22_other : ∀ i < T.nP, ∀ j < T.nP,
      ¬ ((1 : ℕ) = 1 ∧ ((i = T.a - T.ell - 1 ∧ j = T.nP - 1) ∨
        (i = T.nP - 1 ∧ j = T.a - T.ell - 1))) → T.k22 i j = false :=
    fun i hi j hj _ ↦ hk22_val i (hTP ▸ hi) j (hTP ▸ hj)
  have hintr_L : ((1 : ℕ) = 0 ∧ L = 0 ∧ T.intr (T.a - T.ell - 1) = false ∧
      T.intr (T.a - T.ell) = false ∧ T.intr (T.nP - 1) = true) ∨
    (((1 : ℕ) = 1 ∨ 1 ≤ L) ∧ T.intr (T.a - T.ell - 1 - 1 - L) = T.intr (T.a - T.ell + L) ∧
      T.intr (T.nP - 1 - L) = T.intr (T.a - T.ell + L)) :=
    Or.inr ⟨Or.inl rfl,
      by simp only [hTc]
         rw [hintr_val (c - 1 - 1 - L) (by omega), hintr_val (c + L) (by omega), decide_eq_decide]
         omega,
      by simp only [hTc, hTP]
         rw [hintr_val (nP - 1 - L) (by omega), hintr_val (c + L) (by omega), decide_eq_decide]
         omega⟩
  have h1_end : ∀ (s : Fin T.nS), (1 : ℕ) = 1 →
      T.intr (T.a - T.ell) = T.intr (T.nP - 1) ∧
      T.sp s (T.a - T.ell - 2) = T.sp s (T.a - T.ell) ∧
      T.sp s (T.nP - 1) = !T.sp s (T.a - T.ell) ∧
      T.k22 (T.a - T.ell - 1) (T.nP - 1) = T.sp s (T.a - T.ell) ∧
      (∀ i < T.nP, i ≠ T.a - T.ell - 2 → i ≠ T.a - T.ell - 1 → i ≠ T.a - T.ell →
        i ≠ T.nP - 1 → T.sp s i = false) := fun s _ ↦
    ⟨by simp only [hTc, hTP]
        rw [hintr_val c (by omega), hintr_val (nP - 1) (by omega), decide_eq_decide]; omega,
     by simp only [hTc]
        rw [hsp_val s (c - 2) (by omega), hsp_val s c (by omega), decide_eq_decide]; omega,
     by simp only [hTc, hTP]; rw [hsp_val s (nP - 1) (by omega), hsp_val s c (by omega)]
        apply decide_eq_not_decide; omega,
     by simp only [hTc, hTP]
        rw [hk22_val (c - 1) (by omega) (nP - 1) (by omega), hsp_val s c (by omega)]
        exact (decide_eq_false (by omega)).symm,
     fun i hi _ h2 _ h4 ↦ by
       simp only [hTc, hTP] at hi h2 h4
       rw [hsp_val s i hi, decide_eq_false_iff_not]; omega⟩
  refine ⟨?_, hd_set⟩
  rcases hcore with ⟨hb2, hd1, hl1⟩ | ⟨hb1, hd2, hl1⟩ | ⟨hb1, hd1, hl2⟩
  · exact T.finish_core1 haT (by rw [hTb, hTa]; exact hb2) hbT 1 L (Or.inr rfl) hTS
      (by rw [hTc]; exact hd1) (by rw [hTell]; exact hl1) hk22_other hintr_L h1_end hsL hπL
  · exact T.finish_core2 haT (by rw [hTb, hTa]; exact hb1) hbT 1 L (Or.inr rfl) hTS
      (by rw [hTc]; exact hd2) (by rw [hTell]; exact hl1)
      (by rw [hintr_val 0 (by omega), decide_eq_false_iff_not]; omega)
      (by rw [hintr_val 1 (by omega), decide_eq_true_eq]; omega)
      hk22_other hintr_L h1_end hsL hπL
  · exact T.finish_core3 haT (by rw [hTb, hTa]; exact hb1) hbT 1 L (Or.inr rfl) hTS
      (by rw [hTc]; exact hd1) (by rw [hTell]; exact hl2)
      (by rw [hTa, hintr_val a (by omega), decide_eq_false_iff_not]; omega)
      (by rw [hTb, hintr_val b hbP, decide_eq_false_iff_not]; omega)
      hk22_other hintr_L h1_end hsL hπL

/-! ### Concrete `{3, 4}` infinite families (`table1Col1..table3Col2`) -/

theorem table1Col1_spec (k : ℕ) :
    IsLongRefinement (table1Col1 k).toGraph ∧ degreeSet (table1Col1 k).toGraph = {3, 4} :=
  deg34_col1_spec (table1Col1 k) (3 * (k + 1) + 6) (2 * (k + 1) + 3) (2 * (k + 1) + 4) (k + 3) k _
    rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun i hi ↦ by simp only [List.mem_append, mem_range'_iff]; omega)
    (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))

theorem table1Col2_spec :
    ∀ n : ℕ, IsLongRefinement (table1Col2 n).toGraph ∧ degreeSet (table1Col2 n).toGraph = {3, 4}
  | 0 => table1Col2_0_spec
  | k + 1 =>
    deg34_col2_spec (table1Col2 (k + 1)) (3 * (k + 1) + 6) (2 * (k + 1) + 3) (2 * (k + 1) + 4)
      (k + 3) k _ rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun i hi ↦ by simp only [List.mem_append, mem_range'_iff]; omega)
      (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))

theorem table2Col1_spec (k : ℕ) :
    IsLongRefinement (table2Col1 k).toGraph ∧ degreeSet (table2Col1 k).toGraph = {3, 4} :=
  deg34_col1_spec (table2Col1 k) (3 * (k + 1) + 5) (2 * (k + 1) + 2) (2 * (k + 1) + 4) (k + 3) k _
    rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun i hi ↦ by simp only [List.mem_append, List.mem_singleton, mem_range'_iff]; omega)
    (Or.inl ⟨by omega, by omega, by omega⟩)

theorem table2Col2_spec :
    ∀ l : ℕ, IsLongRefinement (table2Col2 l).toGraph ∧ degreeSet (table2Col2 l).toGraph = {3, 4}
  | 0 => table2Col2_0_spec
  | k + 1 =>
    deg34_col2_spec (table2Col2 (k + 1)) (3 * (k + 1) + 5) (2 * (k + 1) + 2) (2 * (k + 1) + 4)
      (k + 3) k _ rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun i hi ↦ by simp only [List.mem_append, List.mem_singleton, mem_range'_iff]; omega)
      (Or.inl ⟨by omega, by omega, by omega⟩)

theorem table3Col1_spec (k : ℕ) :
    IsLongRefinement (table3Col1 k).toGraph ∧ degreeSet (table3Col1 k).toGraph = {3, 4} :=
  deg34_col1_spec (table3Col1 k) (3 * (k + 1) + 6) (2 * (k + 1) + 4) (2 * (k + 1) + 5) (k + 5) k _
    rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun i hi ↦ by simp only [List.mem_append, mem_range'_iff]; omega)
    (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))

theorem table3Col2_spec :
    ∀ l : ℕ, IsLongRefinement (table3Col2 l).toGraph ∧ degreeSet (table3Col2 l).toGraph = {3, 4}
  | 0 => table3Col2_0_spec
  | k + 1 =>
    deg34_col2_spec (table3Col2 (k + 1)) (3 * (k + 1) + 6) (2 * (k + 1) + 4) (2 * (k + 1) + 5)
      (k + 5) k _ rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun i hi ↦ by simp only [List.mem_append, mem_range'_iff]; omega)
      (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))

/-- Every template in the `6` infinite `{3, 4}` families of Tables 1–3 is a long-refinement graph
with `degreeSet = {3, 4}`. -/
theorem isInfiniteDeg34Template_spec {T : LRTemplate} (hT : IsInfiniteDeg34Template T) :
    IsLongRefinement T.toGraph ∧ degreeSet T.toGraph = {3, 4} := by
  rcases hT with ⟨k, rfl⟩ | ⟨n, rfl⟩ | ⟨k, rfl⟩ | ⟨l, rfl⟩ | ⟨k, rfl⟩ | ⟨l, rfl⟩
  · exact table1Col1_spec k
  · exact table1Col2_spec n
  · exact table2Col1_spec k
  · exact table2Col2_spec l
  · exact table3Col1_spec k
  · exact table3Col2_spec l

end Papers.arxiv_2510_20802
