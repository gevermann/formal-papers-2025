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

public import Papers.arxiv_2510_20802.FamiliesForwardMidpoint

/-!
# Early `c6`-Peeling Cascade Engine for Group-A Infinite Families

This module proves the early initialization lemmas (`init_peel_t0`, `init_peel_t1`), the `c6`
peeling induction (`LRTemplate.peel_c6_chain`), and the three core endings (`finish_core1`,
`finish_core2`, `finish_core3`) under standard Lean axioms, certifying `IsLongRefinement` and
`degreeSet` uniformly for `evenLR23_2`, `evenLR23_3`, `evenLR23_4`, `oddLR23_2`, `oddLR23_3`,
`oddLR23_4`, `table1Col1`, `table1Col2`, `table2Col1`, `table2Col2`, `table3Col1`, and `table3Col2`.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

/-- Remaining pair-union block at step `m` of the single-class `c6`-peeling loop. -/
@[expose] def LRTemplate.remSet (T : LRTemplate) (t m : ℕ) : Finset (LRVertex T) :=
  let c := T.a - T.ell
  let d := c - t
  ((range T.nP).filter (fun i ↦ i + m < d ∨ (c + m ≤ i ∧ i + m < T.nP))).biUnion T.pSet

theorem LRTemplate.remSet_eq_biUnion (T : LRTemplate) (t m : ℕ) :
    T.remSet t m =
      let c := T.a - T.ell
      let d := c - t
      ((range T.nP).filter (fun i ↦ i + m < d ∨ (c + m ≤ i ∧ i + m < T.nP))).biUnion T.pSet := rfl

/-- Base peeled classes `(Iic m).image (c6 d c) ∪ M_t` (everything in `peelPart t m` except
`remSet t (m + 1)`). -/
@[expose] def LRTemplate.peelBase (T : LRTemplate) (t m : ℕ) :
    Finset (Finset (LRVertex T)) :=
  let c := T.a - T.ell
  let d := c - t
  (Iic m).image (T.c6 d c) ∪
    (if ht1 : t = 1 ∧ 0 < T.nS then {T.pSet (c - 1) ∪ T.singSet ⟨0, ht1.2⟩} else ∅)

/-- Partition at round `1 + t + m` (`0 ≤ m ≤ L`) during the single-class `c6`-peeling loop. -/
@[expose] def LRTemplate.peelPart (T : LRTemplate) (t m : ℕ) :
    Finset (Finset (LRVertex T)) :=
  insert (T.remSet t (m + 1)) (T.peelBase t m)

theorem LRTemplate.remSet_split (T : LRTemplate) (hab : T.a < T.b) (hb : T.b < T.nP)
    (t m : ℕ) (_ht : t = 0 ∨ t = 1) (hd_m : m < T.a - T.ell - t) (hl_m : m ≤ T.ell) :
    let c := T.a - T.ell
    let d := c - t
    T.remSet t m = T.c6 d c m ∪ T.remSet t (m + 1) ∧
      Disjoint (T.c6 d c m) (T.remSet t (m + 1)) := by
  intro c d
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  refine ⟨?_, ?_⟩
  · ext x
    simp only [LRTemplate.remSet, LRTemplate.c6_eq_union, mem_union, mem_biUnion, mem_filter,
      mem_range]
    constructor
    · rintro ⟨i, ⟨hi, hcond⟩, hx⟩
      by_cases h1 : i = d - 1 - m
      · exact Or.inl (Or.inl (h1 ▸ hx))
      · by_cases h2 : i = c + m
        · exact Or.inl (Or.inr (Or.inl (h2 ▸ hx)))
        · by_cases h3 : i = T.nP - 1 - m
          · exact Or.inl (Or.inr (Or.inr (h3 ▸ hx)))
          · exact Or.inr ⟨i, ⟨hi, by omega⟩, hx⟩
    · rintro ((hx | hx | hx) | ⟨i, ⟨hi, hcond⟩, hx⟩)
      · exact ⟨d - 1 - m, ⟨by omega, Or.inl (by omega)⟩, hx⟩
      · exact ⟨c + m, ⟨by omega, Or.inr ⟨le_rfl, by omega⟩⟩, hx⟩
      · exact ⟨T.nP - 1 - m, ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩, hx⟩
      · exact ⟨i, ⟨hi, by omega⟩, hx⟩
  · refine disjoint_left.2 fun x hx1 hx2 ↦ ?_
    simp only [LRTemplate.remSet, mem_biUnion, mem_filter, mem_range] at hx2
    obtain ⟨i, ⟨_, hcond⟩, hxi⟩ := hx2
    rcases mem_union.1 hx1 with hA | hBC
    · exact disjoint_left.1 (T.pSet_disjoint (i := d - 1 - m) (j := i) (by omega)) hA hxi
    · rcases mem_union.1 hBC with hB | hC
      · exact disjoint_left.1 (T.pSet_disjoint (i := c + m) (j := i) (by omega)) hB hxi
      · exact disjoint_left.1 (T.pSet_disjoint (i := T.nP - 1 - m) (j := i) (by omega)) hC hxi

theorem classDeg_biUnion_left {V ι : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {s : Finset ι} {f : ι → Finset V} {D : Finset V} {d : ℕ} (hs : s.Nonempty)
    (h : ∀ i ∈ s, classDeg G (f i) D = some d) :
    classDeg G (s.biUnion f) D = some d := by
  obtain ⟨i₀, hi₀⟩ := hs
  obtain ⟨hfi, _⟩ := classDeg_eq_some_iff.1 (h i₀ hi₀)
  refine classDeg_eq_some_iff.2 ⟨hfi.mono (subset_biUnion_of_mem f hi₀), fun u hu ↦ ?_⟩
  obtain ⟨i, hi, hui⟩ := mem_biUnion.1 hu
  exact (classDeg_eq_some_iff.1 (h i hi)).2 u hui

theorem LRTemplate.not_mem_peelBase_of_pSet_zero_subset (T : LRTemplate) (hab : T.a < T.b)
    (hb : T.b < T.nP) (t m : ℕ) (_ht : t = 0 ∨ t = 1) (hc : 1 + t ≤ T.a - T.ell)
    (hdm : m + 2 ≤ T.a - T.ell - t) (hm_le : m ≤ T.ell)
    {Y : Finset (LRVertex T)} (hY : T.pSet 0 ⊆ Y) :
    Y ∉ T.peelBase t m := by
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
  have hxY : x0 ∈ Y := hY hx0
  intro hm
  simp only [LRTemplate.peelBase, mem_union, mem_image, mem_Iic] at hm
  rcases hm with ⟨k, hk, he⟩ | hM
  · have hx_c6 : x0 ∈ T.c6 (T.a - T.ell - t) (T.a - T.ell) k := he ▸ hxY
    rcases mem_union.1 hx_c6 with h1 | h2
    · exact disjoint_left.1
        (T.pSet_disjoint (i := 0) (j := T.a - T.ell - t - 1 - k) (by omega)) hx0 h1
    · rcases mem_union.1 h2 with h2a | h2b
      · exact disjoint_left.1 (T.pSet_disjoint (i := 0) (j := T.a - T.ell + k) (by omega)) hx0 h2a
      · exact disjoint_left.1 (T.pSet_disjoint (i := 0) (j := T.nP - 1 - k) (by omega)) hx0 h2b
  · by_cases ht1 : t = 1 ∧ 0 < T.nS
    · simp only [ht1, and_self, ↓reduceDIte, mem_singleton] at hM
      rcases mem_union.1 (hM ▸ hxY) with h1 | h2
      · exact disjoint_left.1 (T.pSet_disjoint (i := 0) (j := T.a - T.ell - 1) (by omega)) hx0 h1
      · exact disjoint_left.1 (T.pSet_disjoint_singSet 0 _) hx0 h2
    · simp [ht1] at hM

theorem LRTemplate.not_mem_peelBase_of_pSet_subset (T : LRTemplate) (hab : T.a < T.b)
    (hb : T.b < T.nP) (t m j : ℕ) (_ht : t = 0 ∨ t = 1) (hc : 1 + t ≤ T.a - T.ell)
    (hdm : m + 1 ≤ T.a - T.ell - t) (hm_le : m ≤ T.ell) (hj : j < T.nP)
    (hj_sep : j < T.a - T.ell - t - 1 - m ∨ (T.a - T.ell + m < j ∧ j < T.nP - 1 - m))
    {Y : Finset (LRVertex T)} (hY : T.pSet j ⊆ Y) :
    Y ∉ T.peelBase t m := by
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨xj, hxj⟩ := T.pSet_nonempty hj
  have hxY : xj ∈ Y := hY hxj
  intro hm
  simp only [LRTemplate.peelBase, mem_union, mem_image, mem_Iic] at hm
  rcases hm with ⟨k, hk, he⟩ | hM
  · have hx_c6 : xj ∈ T.c6 (T.a - T.ell - t) (T.a - T.ell) k := he ▸ hxY
    rcases mem_union.1 hx_c6 with h1 | h2
    · exact disjoint_left.1
        (T.pSet_disjoint (i := j) (j := T.a - T.ell - t - 1 - k) (by omega)) hxj h1
    · rcases mem_union.1 h2 with h2a | h2b
      · exact disjoint_left.1 (T.pSet_disjoint (i := j) (j := T.a - T.ell + k) (by omega)) hxj h2a
      · exact disjoint_left.1 (T.pSet_disjoint (i := j) (j := T.nP - 1 - k) (by omega)) hxj h2b
  · by_cases ht1 : t = 1 ∧ 0 < T.nS
    · simp only [ht1, and_self, ↓reduceDIte, mem_singleton] at hM
      rcases mem_union.1 (hM ▸ hxY) with h1 | h2
      · exact disjoint_left.1 (T.pSet_disjoint (i := j) (j := T.a - T.ell - 1) (by omega)) hxj h1
      · exact disjoint_left.1 (T.pSet_disjoint_singSet j _) hxj h2
    · simp [ht1] at hM

/-- Degree of `P_j` into `c6 d c m` is `0` when `j` has distance `≥ 2` from all three pairs of
`c6 d c m` and `m + 2 ≤ d`, `m < ℓ`. -/
theorem LRTemplate.classDeg_pSet_c6_zero (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.a < T.b)
    (hb : T.b < T.nP) {d c m j : ℕ} (hdm : m + 2 ≤ d) (hm_lt : m < T.ell) (hdc : d ≤ c)
    (hc_le : c + T.ell ≤ T.a) (hj : j < T.nP)
    (hj_sep : (j + 1 < d - 1 - m ∨ d - 1 - m + 1 < j) ∧
      (j + 1 < c + m ∨ c + m + 1 < j) ∧
      (j + 1 < T.nP - 1 - m ∨ T.nP - 1 - m + 1 < j))
    (hk1 : T.k22 j (d - 1 - m) = false) (hk2 : T.k22 j (c + m) = false)
    (hk3 : T.k22 j (T.nP - 1 - m) = false) :
    classDeg T.toGraph (T.pSet j) (T.c6 d c m) = some 0 := by
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have g1 := T.classDeg_pSet_k22 ha hab (i := j) (j := d - 1 - m)
    hj (by omega) (by omega) (by omega) (by omega)
  have g2 := T.classDeg_pSet_k22 ha hab (i := j) (j := c + m)
    hj (by omega) (by omega) (by omega) (by omega)
  have g3 := T.classDeg_pSet_k22 ha hab (i := j) (j := T.nP - 1 - m)
    hj (by omega) (by omega) (by omega) (by omega)
  rw [hk1, Bool.toNat_false, mul_zero] at g1
  rw [hk2, Bool.toNat_false, mul_zero] at g2
  rw [hk3, Bool.toNat_false, mul_zero] at g3
  exact classDeg_union_right
    (disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩)
    g1 (classDeg_union_right (T.pSet_disjoint (by omega)) g2 g3)

/-- Consecutive `c6` classes (`|k - m| = 1`, `m + 2 ≤ d`, `m < ℓ`, `k < d`, `k ≤ ℓ`) have mutual
degree `1` when all `k22` entries between `c6 d c k` and `c6 d c m` vanish. -/
theorem LRTemplate.classDeg_c6_consec_one (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.a < T.b)
    (hb : T.b < T.nP) {d c k m : ℕ} (hdk : k < d) (hdm : m + 2 ≤ d)
    (hk_le : k ≤ T.ell) (hm_lt : m < T.ell) (hdc : d ≤ c) (hc_eq : c + T.ell = T.a)
    (hconsec : k + 1 = m ∨ m + 1 = k)
    (hk_zero : ∀ i < T.nP, (d < c → i ≠ c - 1) → ∀ j,
      (j = d - 1 - m ∨ j = c + m ∨ j = T.nP - 1 - m) → T.k22 i j = false) :
    classDeg T.toGraph (T.c6 d c k) (T.c6 d c m) = some 1 := by
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hd_m : Disjoint (T.pSet (d - 1 - m)) (T.pSet (c + m) ∪ T.pSet (T.nP - 1 - m)) :=
    disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
  have hcb_m : Disjoint (T.pSet (c + m)) (T.pSet (T.nP - 1 - m)) := T.pSet_disjoint (by omega)
  have h1 : classDeg T.toGraph (T.pSet (d - 1 - k)) (T.c6 d c m) = some (1 + (0 + 0)) := by
    refine classDeg_union_right hd_m
      (T.classDeg_pSet_consec ha hab (by omega) (by omega) (by omega))
      (classDeg_union_right hcb_m ?_ ?_)
    · have g := T.classDeg_pSet_k22 ha hab (i := d - 1 - k) (j := c + m)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rwa [hk_zero _ (by omega) (by omega) _ (Or.inr (Or.inl rfl)), Bool.toNat_false, mul_zero] at g
    · have g := T.classDeg_pSet_k22 ha hab (i := d - 1 - k) (j := T.nP - 1 - m)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rwa [hk_zero _ (by omega) (by omega) _ (Or.inr (Or.inr rfl)), Bool.toNat_false, mul_zero] at g
  have h2 : classDeg T.toGraph (T.pSet (c + k)) (T.c6 d c m) = some (0 + (1 + 0)) := by
    refine classDeg_union_right hd_m ?_
      (classDeg_union_right hcb_m
        (T.classDeg_pSet_consec ha hab (by omega) (by omega) (by omega)) ?_)
    · have g := T.classDeg_pSet_k22 ha hab (i := c + k) (j := d - 1 - m)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rwa [hk_zero _ (by omega) (by omega) _ (Or.inl rfl), Bool.toNat_false, mul_zero] at g
    · have g := T.classDeg_pSet_k22 ha hab (i := c + k) (j := T.nP - 1 - m)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rwa [hk_zero _ (by omega) (by omega) _ (Or.inr (Or.inr rfl)), Bool.toNat_false, mul_zero] at g
  have h3 : classDeg T.toGraph (T.pSet (T.nP - 1 - k)) (T.c6 d c m) = some (0 + (0 + 1)) := by
    refine classDeg_union_right hd_m ?_
      (classDeg_union_right hcb_m ?_
        (T.classDeg_pSet_consec ha hab (by omega) (by omega) (by omega)))
    · have g := T.classDeg_pSet_k22 ha hab (i := T.nP - 1 - k) (j := d - 1 - m)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rwa [hk_zero _ (by omega) (by omega) _ (Or.inl rfl), Bool.toNat_false, mul_zero] at g
    · have g := T.classDeg_pSet_k22 ha hab (i := T.nP - 1 - k) (j := c + m)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rwa [hk_zero _ (by omega) (by omega) _ (Or.inr (Or.inl rfl)), Bool.toNat_false, mul_zero] at g
  exact classDeg_union_left h1 (classDeg_union_left h2 h3)

/-- Self-balance of `c6 d c m` (`m + 2 ≤ d`, `m < ℓ`). -/
theorem LRTemplate.isBalancedWrt_c6_self (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.a < T.b)
    (hb : T.b < T.nP) (t m : ℕ) (_ht : t = 0 ∨ t = 1) (hc : 1 + t ≤ T.a - T.ell)
    (hdm : m + 2 ≤ T.a - T.ell - t) (hm_lt : m < T.ell)
    (hk_zero : ∀ i < T.nP, (t = 1 → i ≠ T.a - T.ell - 1) → ∀ j,
      (j = T.a - T.ell - t - 1 - m ∨ j = T.a - T.ell + m ∨ j = T.nP - 1 - m) →
      T.k22 i j = false)
    (hintr : (t = 0 ∧ m = 0 ∧ T.intr (T.a - T.ell - 1) = false ∧
        T.intr (T.a - T.ell) = false ∧ T.intr (T.nP - 1) = true) ∨
      ((t = 1 ∨ 1 ≤ m) ∧ T.intr (T.a - T.ell - t - 1 - m) = T.intr (T.a - T.ell + m) ∧
        T.intr (T.nP - 1 - m) = T.intr (T.a - T.ell + m))) :
    let c := T.a - T.ell
    let d := c - t
    IsBalancedWrt T.toGraph (T.c6 d c m) (T.c6 d c m) := by
  dsimp only []
  obtain ⟨c, hc_def⟩ : ∃ c, c = T.a - T.ell := ⟨_, rfl⟩
  obtain ⟨d, hd_def⟩ : ∃ d, d = c - t := ⟨_, rfl⟩
  rw [← hc_def, ← hd_def]
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hd_m : Disjoint (T.pSet (d - 1 - m)) (T.pSet (c + m) ∪ T.pSet (T.nP - 1 - m)) :=
    disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
  have hcb_m : Disjoint (T.pSet (c + m)) (T.pSet (T.nP - 1 - m)) := T.pSet_disjoint (by omega)
  rcases hintr with ⟨rfl, rfl, hi1, hi2, hi3⟩ | ⟨htm, hi1, hi2⟩
  · have hd_c : d = c := by omega
    rw [← hc_def] at hi1 hi2
    have hk0 : ∀ i < T.nP, ∀ j, (j = c - 1 ∨ j = c ∨ j = T.nP - 1) → T.k22 i j = false :=
      fun i hi j hj ↦ hk_zero i hi (by simp) j (by simpa [← hc_def] using hj)
    have h1 : classDeg T.toGraph (T.pSet (c - 1)) (T.c6 c c 0) = some (0 + (1 + 0)) := by
      simp only [LRTemplate.c6_eq_union, Nat.sub_zero, Nat.add_zero]
      have g1 : classDeg T.toGraph (T.pSet (c - 1)) (T.pSet (c - 1)) = some 0 := by
        simpa [hi1] using T.classDeg_pSet_self ha hab (i := c - 1) (by omega)
      have g2 := T.classDeg_pSet_consec ha hab (i := c - 1) (j := c) (by omega) (by omega)
        (Or.inl (by omega))
      have g3 : classDeg T.toGraph (T.pSet (c - 1)) (T.pSet (T.nP - 1)) = some 0 := by
        have g := T.classDeg_pSet_k22 ha hab (i := c - 1) (j := T.nP - 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rwa [hk0 _ (by omega) _ (Or.inr (Or.inr rfl)), Bool.toNat_false, mul_zero] at g
      exact classDeg_union_right (by simpa [hd_c] using hd_m) g1
        (classDeg_union_right (by simpa using hcb_m) g2 g3)
    have h2 : classDeg T.toGraph (T.pSet c) (T.c6 c c 0) = some (1 + (0 + 0)) := by
      simp only [LRTemplate.c6_eq_union, Nat.sub_zero, Nat.add_zero]
      have g1 := T.classDeg_pSet_consec ha hab (i := c) (j := c - 1) (by omega) (by omega)
        (Or.inr (by omega))
      have g2 : classDeg T.toGraph (T.pSet c) (T.pSet c) = some 0 := by
        simpa [hi2] using T.classDeg_pSet_self ha hab (i := c) (by omega)
      have g3 : classDeg T.toGraph (T.pSet c) (T.pSet (T.nP - 1)) = some 0 := by
        have g := T.classDeg_pSet_k22 ha hab (i := c) (j := T.nP - 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rwa [hk0 _ (by omega) _ (Or.inr (Or.inr rfl)), Bool.toNat_false, mul_zero] at g
      exact classDeg_union_right (by simpa [hd_c] using hd_m) g1
        (classDeg_union_right (by simpa using hcb_m) g2 g3)
    have h3 : classDeg T.toGraph (T.pSet (T.nP - 1)) (T.c6 c c 0) = some (0 + (0 + 1)) := by
      simp only [LRTemplate.c6_eq_union, Nat.sub_zero, Nat.add_zero]
      refine classDeg_union_right (by simpa [hd_c] using hd_m) ?_
        (classDeg_union_right (by simpa using hcb_m) ?_ ?_)
      · have g := T.classDeg_pSet_k22 ha hab (i := T.nP - 1) (j := c - 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rwa [hk0 _ (by omega) _ (Or.inl rfl), Bool.toNat_false, mul_zero] at g
      · have g := T.classDeg_pSet_k22 ha hab (i := T.nP - 1) (j := c)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rwa [hk0 _ (by omega) _ (Or.inr (Or.inl rfl)), Bool.toNat_false, mul_zero] at g
      · simpa [hi3] using T.classDeg_pSet_self ha hab (i := T.nP - 1) (by omega)
    rw [hd_c]
    exact isBalancedWrt_of_classDeg_some (classDeg_union_left h1 (classDeg_union_left h2 h3))
  · let v := (T.intr (c + m)).toNat
    rw [← hc_def, ← hd_def] at hi1
    rw [← hc_def] at hi2
    have hkm : ∀ i < T.nP, (t = 1 → i ≠ c - 1) → ∀ j,
        (j = d - 1 - m ∨ j = c + m ∨ j = T.nP - 1 - m) → T.k22 i j = false :=
      fun i hi hne j hj ↦ hk_zero i hi (by rwa [← hc_def]) j (by rwa [← hc_def, ← hd_def])
    have h1 : classDeg T.toGraph (T.pSet (d - 1 - m)) (T.c6 d c m) = some (v + (0 + 0)) := by
      refine classDeg_union_right hd_m ?_ (classDeg_union_right hcb_m ?_ ?_)
      · simpa [v, hi1] using T.classDeg_pSet_self ha hab (i := d - 1 - m) (by omega)
      · have g := T.classDeg_pSet_k22 ha hab (i := d - 1 - m) (j := c + m)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rwa [hkm _ (by omega) (by omega) _ (Or.inr (Or.inl rfl)), Bool.toNat_false, mul_zero] at g
      · have g := T.classDeg_pSet_k22 ha hab (i := d - 1 - m) (j := T.nP - 1 - m)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rwa [hkm _ (by omega) (by omega) _ (Or.inr (Or.inr rfl)), Bool.toNat_false, mul_zero] at g
    have h2 : classDeg T.toGraph (T.pSet (c + m)) (T.c6 d c m) = some (0 + (v + 0)) := by
      refine classDeg_union_right hd_m ?_ (classDeg_union_right hcb_m ?_ ?_)
      · have g := T.classDeg_pSet_k22 ha hab (i := c + m) (j := d - 1 - m)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rwa [hkm _ (by omega) (by omega) _ (Or.inl rfl), Bool.toNat_false, mul_zero] at g
      · exact T.classDeg_pSet_self ha hab (i := c + m) (by omega)
      · have g := T.classDeg_pSet_k22 ha hab (i := c + m) (j := T.nP - 1 - m)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rwa [hkm _ (by omega) (by omega) _ (Or.inr (Or.inr rfl)), Bool.toNat_false, mul_zero] at g
    have h3 : classDeg T.toGraph (T.pSet (T.nP - 1 - m)) (T.c6 d c m) = some (0 + (0 + v)) := by
      refine classDeg_union_right hd_m ?_ (classDeg_union_right hcb_m ?_ ?_)
      · have g := T.classDeg_pSet_k22 ha hab (i := T.nP - 1 - m) (j := d - 1 - m)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rwa [hkm _ (by omega) (by omega) _ (Or.inl rfl), Bool.toNat_false, mul_zero] at g
      · have g := T.classDeg_pSet_k22 ha hab (i := T.nP - 1 - m) (j := c + m)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rwa [hkm _ (by omega) (by omega) _ (Or.inr (Or.inl rfl)), Bool.toNat_false, mul_zero] at g
      · simpa [v, hi2] using T.classDeg_pSet_self ha hab (i := T.nP - 1 - m) (by omega)
    have h1' : classDeg T.toGraph (T.pSet (d - 1 - m)) (T.c6 d c m) = some v := by simpa using h1
    have h2' : classDeg T.toGraph (T.pSet (c + m)) (T.c6 d c m) = some v := by simpa using h2
    have h3' : classDeg T.toGraph (T.pSet (T.nP - 1 - m)) (T.c6 d c m) = some v := by
      simpa using h3
    exact isBalancedWrt_of_classDeg_some (classDeg_union_left h1' (classDeg_union_left h2' h3'))

/-- Every class `X ∈ peelBase T t m` (`c6 d c k` for `k ≤ m` and `M_t`) is balanced with respect to
`c6 d c m`. -/
theorem LRTemplate.isBalancedWrt_peelBase_c6 (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.a < T.b)
    (hb : T.b < T.nP) (t m : ℕ) (ht : t = 0 ∨ t = 1) (hc : 1 + t ≤ T.a - T.ell)
    (hdm : m + 2 ≤ T.a - T.ell - t) (hm_lt : m < T.ell)
    (hk22_m : ∀ i < T.nP, ∀ j,
      (j = T.a - T.ell - t - 1 - m ∨ j = T.a - T.ell + m ∨ j = T.nP - 1 - m) →
      ¬ (t = 1 ∧ i = T.a - T.ell - 1 ∧ j = T.nP - 1) → T.k22 i j = false)
    (hintr_m : (t = 0 ∧ m = 0 ∧ T.intr (T.a - T.ell - 1) = false ∧
        T.intr (T.a - T.ell) = false ∧ T.intr (T.nP - 1) = true) ∨
      ((t = 1 ∨ 1 ≤ m) ∧ T.intr (T.a - T.ell - t - 1 - m) = T.intr (T.a - T.ell + m) ∧
        T.intr (T.nP - 1 - m) = T.intr (T.a - T.ell + m)))
    (hM_m : ∀ (s0 : Fin T.nS), t = 1 →
      T.sp s0 (T.a - T.ell - 2) = T.sp s0 (T.a - T.ell) ∧
      T.sp s0 (T.nP - 1) = !T.sp s0 (T.a - T.ell) ∧
      T.k22 (T.a - T.ell - 1) (T.nP - 1) = T.sp s0 (T.a - T.ell) ∧
      (1 ≤ m → T.sp s0 (T.a - T.ell - 2 - m) = false ∧
        T.sp s0 (T.a - T.ell + m) = false ∧ T.sp s0 (T.nP - 1 - m) = false)) :
    let c := T.a - T.ell
    let d := c - t
    ∀ X ∈ T.peelBase t m, IsBalancedWrt T.toGraph X (T.c6 d c m) := by
  dsimp only []
  obtain ⟨c, hc_def⟩ : ∃ c, c = T.a - T.ell := ⟨_, rfl⟩
  obtain ⟨d, hd_def⟩ : ∃ d, d = c - t := ⟨_, rfl⟩
  rw [← hc_def, ← hd_def]
  intro X hX
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hk_noM : ∀ i < T.nP, i ≠ c - 1 ∨ 1 ≤ m → ∀ j,
      (j = d - 1 - m ∨ j = c + m ∨ j = T.nP - 1 - m) → T.k22 i j = false :=
    fun i hi hni j hj ↦ hk22_m i hi j (by rwa [← hc_def, ← hd_def]) (by omega)
  simp only [LRTemplate.peelBase, ← hc_def, ← hd_def, mem_union, mem_image, mem_Iic] at hX
  rcases hX with ⟨k, hk, rfl⟩ | hM
  · by_cases hkm : k = m
    · subst hkm
      simpa only [← hc_def, ← hd_def] using
        T.isBalancedWrt_c6_self ha hab hb t k ht hc (by omega) (by omega)
          (fun i hi hne j hj ↦ hk22_m i hi j hj (by omega)) hintr_m
    · by_cases hkm1 : k + 1 = m
      · exact isBalancedWrt_of_classDeg_some
          (T.classDeg_c6_consec_one ha hab hb (d := d) (c := c) (k := k) (m := m)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl hkm1)
            (fun i hi hne j hj ↦ hk22_m i hi j (by rwa [← hc_def, ← hd_def])
              (fun ⟨ht1, hi', _⟩ ↦ hne (by omega) (by omega))))
      · have hk2 : k + 2 ≤ m := by omega
        have z1 := T.classDeg_pSet_c6_zero ha hab hb (m := m) (d := d) (c := c)
          (j := d - 1 - k) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (hk_noM _ (by omega) (Or.inr (by omega)) _ (Or.inl rfl))
          (hk_noM _ (by omega) (Or.inr (by omega)) _ (Or.inr (Or.inl rfl)))
          (hk_noM _ (by omega) (Or.inr (by omega)) _ (Or.inr (Or.inr rfl)))
        have z2 := T.classDeg_pSet_c6_zero ha hab hb (m := m) (d := d) (c := c)
          (j := c + k) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (hk_noM _ (by omega) (Or.inr (by omega)) _ (Or.inl rfl))
          (hk_noM _ (by omega) (Or.inr (by omega)) _ (Or.inr (Or.inl rfl)))
          (hk_noM _ (by omega) (Or.inr (by omega)) _ (Or.inr (Or.inr rfl)))
        have z3 := T.classDeg_pSet_c6_zero ha hab hb (m := m) (d := d) (c := c)
          (j := T.nP - 1 - k) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (hk_noM _ (by omega) (Or.inr (by omega)) _ (Or.inl rfl))
          (hk_noM _ (by omega) (Or.inr (by omega)) _ (Or.inr (Or.inl rfl)))
          (hk_noM _ (by omega) (Or.inr (by omega)) _ (Or.inr (Or.inr rfl)))
        exact isBalancedWrt_of_classDeg_some (classDeg_union_left z1 (classDeg_union_left z2 z3))
  · by_cases ht1 : t = 1 ∧ 0 < T.nS
    · simp only [ht1, and_self, ↓reduceDIte, mem_singleton] at hM
      subst hM
      let s0 : Fin T.nS := ⟨0, ht1.2⟩
      obtain ⟨hsp_d, hsp_e, hk_e, hsp_m⟩ := hM_m s0 ht1.1
      rw [← hc_def] at hsp_d hsp_e hk_e
      have hd_m : Disjoint (T.pSet (d - 1 - m)) (T.pSet (c + m) ∪ T.pSet (T.nP - 1 - m)) :=
        disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
      have hcb_m : Disjoint (T.pSet (c + m)) (T.pSet (T.nP - 1 - m)) := T.pSet_disjoint (by omega)
      by_cases hm0 : m = 0
      · subst hm0; simp only [Nat.sub_zero, Nat.add_zero] at hd_m hcb_m ⊢
        have gP : classDeg T.toGraph (T.pSet (c - 1)) (T.c6 d c 0) =
            some (1 + (1 + 2 * (T.sp s0 c).toNat)) := by
          refine classDeg_union_right hd_m
            (T.classDeg_pSet_consec ha hab (by omega) (by omega) (Or.inr (by omega)))
            (classDeg_union_right hcb_m
              (T.classDeg_pSet_consec ha hab (by omega) (by omega) (Or.inl (by omega))) ?_)
          have g := T.classDeg_pSet_k22 ha hab (i := c - 1) (j := T.nP - 1)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          rwa [hk_e] at g
        have gS : classDeg T.toGraph (T.singSet s0) (T.c6 d c 0) =
            some (2 * (T.sp s0 c).toNat + (2 * (T.sp s0 c).toNat + 2 * (!T.sp s0 c).toNat)) := by
          refine classDeg_union_right hd_m ?_ (classDeg_union_right hcb_m
            (T.classDeg_pSet_singSet ha hab (by omega) s0).2 ?_)
          · rw [show d - 1 = c - 2 by omega]
            have h := (T.classDeg_pSet_singSet ha hab (i := c - 2) (by omega) s0).2
            rwa [hsp_d] at h
          · have h := (T.classDeg_pSet_singSet ha hab (i := T.nP - 1) (by omega) s0).2
            rwa [hsp_e] at h
        have heq_val : 1 + (1 + 2 * (T.sp s0 c).toNat) =
            2 * (T.sp s0 c).toNat + (2 * (T.sp s0 c).toNat + 2 * (!T.sp s0 c).toNat) := by
          cases T.sp s0 c <;> rfl
        rw [heq_val] at gP
        exact isBalancedWrt_of_classDeg_some (classDeg_union_left gP gS)
      · have hm1 : 1 ≤ m := by omega
        obtain ⟨s1, s2, s3⟩ := hsp_m hm1
        rw [← hc_def] at s1 s2
        have gP := T.classDeg_pSet_c6_zero ha hab hb (d := d) (c := c) (m := m)
          (j := c - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (hk_noM _ (by omega) (Or.inr hm1) _ (Or.inl rfl))
          (hk_noM _ (by omega) (Or.inr hm1) _ (Or.inr (Or.inl rfl)))
          (hk_noM _ (by omega) (Or.inr hm1) _ (Or.inr (Or.inr rfl)))
        have gS : classDeg T.toGraph (T.singSet s0) (T.c6 d c m) = some (0 + (0 + 0)) := by
          refine classDeg_union_right hd_m ?_ (classDeg_union_right hcb_m ?_ ?_)
          · rw [show d - 1 - m = c - 2 - m by omega]
            have h := (T.classDeg_pSet_singSet ha hab (i := c - 2 - m) (by omega) s0).2
            rwa [s1, Bool.toNat_false, mul_zero] at h
          · have h := (T.classDeg_pSet_singSet ha hab (i := c + m) (by omega) s0).2
            rwa [s2, Bool.toNat_false, mul_zero] at h
          · have h := (T.classDeg_pSet_singSet ha hab (i := T.nP - 1 - m) (by omega) s0).2
            rwa [s3, Bool.toNat_false, mul_zero] at h
        exact isBalancedWrt_of_classDeg_some (classDeg_union_left gP gS)
    · simp [ht1] at hM

/-- Every class `X ∈ peelBase T t L` has degree `0` into any core pair `P_j` at distance `≥ 2` from
all peeled pairs and `c - 1` (provided `j ∉ {a, b}` when `d - 1 - k = 0` — here `L + 2 ≤ d` so
`d - 1 - k ≥ 1` for all `k ≤ L`!). -/
theorem LRTemplate.classDeg_peelBase_pSet_zero (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.a < T.b)
    (hb : T.b < T.nP) (t L j : ℕ) (_ht : t = 0 ∨ t = 1) (hc : 1 + t ≤ T.a - T.ell)
    (hL_d : L + 2 ≤ T.a - T.ell - t) (hL_ell : L < T.ell) (hj : j < T.nP)
    (hj_sep : j + 1 < T.a - T.ell - t - 1 - L ∨
      (T.a - T.ell + L + 1 < j ∧ j + 1 < T.nP - 1 - L))
    (hk_j : ∀ i < T.nP, T.k22 i j = false)
    (hsp_j : ∀ s : Fin T.nS, T.sp s j = false) :
    ∀ X ∈ T.peelBase t L, classDeg T.toGraph X (T.pSet j) = some 0 := by
  obtain ⟨c, hc_def⟩ : ∃ c, c = T.a - T.ell := ⟨_, rfl⟩
  obtain ⟨d, hd_def⟩ : ∃ d, d = c - t := ⟨_, rfl⟩
  intro X hX
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  simp only [LRTemplate.peelBase, ← hc_def, ← hd_def, mem_union, mem_image, mem_Iic] at hX
  rcases hX with ⟨k, hk, rfl⟩ | hM
  · have g1 := T.classDeg_pSet_k22 ha hab (i := d - 1 - k) (j := j)
      (by omega) hj (by omega) (by omega) (by omega)
    have g2 := T.classDeg_pSet_k22 ha hab (i := c + k) (j := j)
      (by omega) hj (by omega) (by omega) (by omega)
    have g3 := T.classDeg_pSet_k22 ha hab (i := T.nP - 1 - k) (j := j)
      (by omega) hj (by omega) (by omega) (by omega)
    rw [hk_j _ (by omega), Bool.toNat_false, mul_zero] at g1
    rw [hk_j _ (by omega), Bool.toNat_false, mul_zero] at g2
    rw [hk_j _ (by omega), Bool.toNat_false, mul_zero] at g3
    exact classDeg_union_left g1 (classDeg_union_left g2 g3)
  · by_cases ht1 : t = 1 ∧ 0 < T.nS
    · simp only [ht1, and_self, ↓reduceDIte, mem_singleton] at hM
      subst hM
      let s0 : Fin T.nS := ⟨0, ht1.2⟩
      have g1 := T.classDeg_pSet_k22 ha hab (i := c - 1) (j := j)
        (by omega) hj (by omega) (by omega) (by omega)
      rw [hk_j _ (by omega), Bool.toNat_false, mul_zero] at g1
      have g2 := (T.classDeg_pSet_singSet ha hab hj s0).2
      rw [hsp_j s0, Bool.toNat_false, mul_zero] at g2
      exact classDeg_union_left g1 g2
    · simp [ht1] at hM

/-- **Group-A `c6`-Peeling Loop**: advances `L` rounds from `(1 + t)` to `(1 + t + L)`. -/
theorem LRTemplate.peel_c6_chain (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.a < T.b)
    (hb : T.b < T.nP) (t L : ℕ) (ht : t = 0 ∨ t = 1) (hc : 1 + t ≤ T.a - T.ell)
    (hL_d : L + 2 ≤ T.a - T.ell - t) (hL_ell : L < T.ell)
    (hk22_peel : ∀ m < L, ∀ i < T.nP, ∀ j,
      (j = T.a - T.ell - t - 1 - m ∨ j = T.a - T.ell + m ∨ j = T.nP - 1 - m) →
      ¬ (t = 1 ∧ i = T.a - T.ell - 1 ∧ j = T.nP - 1) → T.k22 i j = false)
    (hintr_peel : ∀ m < L,
      (t = 0 ∧ m = 0 ∧ T.intr (T.a - T.ell - 1) = false ∧
        T.intr (T.a - T.ell) = false ∧ T.intr (T.nP - 1) = true) ∨
      ((t = 1 ∨ 1 ≤ m) ∧ T.intr (T.a - T.ell - t - 1 - m) = T.intr (T.a - T.ell + m) ∧
        T.intr (T.nP - 1 - m) = T.intr (T.a - T.ell + m)))
    (hM_bal0 : ∀ (s0 : Fin T.nS), t = 1 →
      T.sp s0 (T.a - T.ell - 2) = T.sp s0 (T.a - T.ell) ∧
      T.sp s0 (T.nP - 1) = !T.sp s0 (T.a - T.ell) ∧
      T.k22 (T.a - T.ell - 1) (T.nP - 1) = T.sp s0 (T.a - T.ell) ∧
      (∀ m, 1 ≤ m → m < L →
        T.sp s0 (T.a - T.ell - 2 - m) = false ∧
        T.sp s0 (T.a - T.ell + m) = false ∧
        T.sp s0 (T.nP - 1 - m) = false)) :
    let c := T.a - T.ell
    let d := c - t
    CRStepState T.toGraph (1 + t) (T.c6 d c 0) (T.remSet t 1) →
    colorPartition T.toGraph (1 + t) = T.peelPart t 0 →
    CRStepState T.toGraph (1 + t + L) (T.c6 d c L) (T.remSet t (L + 1)) ∧
      colorPartition T.toGraph (1 + t + L) = T.peelPart t L := by
  dsimp only []
  obtain ⟨c, hc_def⟩ : ∃ c, c = T.a - T.ell := ⟨_, rfl⟩
  obtain ⟨d, hd_def⟩ : ∃ d, d = c - t := ⟨_, rfl⟩
  rw [← hc_def, ← hd_def]
  intro hstep0 hpart0
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  induction L with
  | zero => simpa using ⟨hstep0, hpart0⟩
  | succ m ih =>
    obtain ⟨hsm, hπm⟩ := ih (by omega) (by omega)
      (fun k hk ↦ hk22_peel k (by omega))
      (fun k hk ↦ hintr_peel k (by omega))
      (fun s0 ht1 ↦ ⟨(hM_bal0 s0 ht1).1, (hM_bal0 s0 ht1).2.1, (hM_bal0 s0 ht1).2.2.1,
        fun k hk1 hk2 ↦ (hM_bal0 s0 ht1).2.2.2 k hk1 (by omega)⟩)
    have hm_lt_L : m < m + 1 := Nat.lt_succ_self m
    have hk_noM : ∀ i < T.nP, i ≠ c - 1 ∨ 1 ≤ m → ∀ j,
        (j = d - 1 - m ∨ j = c + m ∨ j = T.nP - 1 - m) → T.k22 i j = false :=
      fun i hi hni j hj ↦ hk22_peel m hm_lt_L i hi j (by rwa [← hc_def, ← hd_def]) (by omega)
    have hrem_mem : T.remSet t (m + 1) ∈ colorPartition T.toGraph (1 + t + m) := by
      rw [hπm]; exact mem_insert_self _ _
    have hsp := T.remSet_split hab hb t (m + 1) ht (by omega) (by omega)
    simp only [← hc_def, ← hd_def] at hsp
    have hdA : classDeg T.toGraph (T.c6 d c (m + 1)) (T.c6 d c m) = some 1 :=
      T.classDeg_c6_consec_one ha hab hb (d := d) (c := c) (k := m + 1) (m := m)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr rfl)
        (fun i hi hne j hj ↦ hk22_peel m hm_lt_L i hi j (by rwa [← hc_def, ← hd_def])
          (fun ⟨ht1, hi', _⟩ ↦ hne (by omega) (by omega)))
    have hfilt_ne : ((range T.nP).filter (fun i ↦
        i + (m + 2) < d ∨ (c + (m + 2) ≤ i ∧ i + (m + 2) < T.nP))).Nonempty :=
      ⟨0, mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩⟩
    have hdB : classDeg T.toGraph (T.remSet t (m + 2)) (T.c6 d c m) = some 0 := by
      dsimp only [LRTemplate.remSet]
      rw [← hc_def, ← hd_def]
      apply classDeg_biUnion_left hfilt_ne
      intro j hj
      obtain ⟨hj_lt, hj_c⟩ := mem_filter.1 hj
      rw [mem_range] at hj_lt
      exact T.classDeg_pSet_c6_zero ha hab hb (d := d) (c := c) (m := m) (j := j)
        (by omega) (by omega) (by omega) (by omega) hj_lt (by omega)
        (hk_noM j hj_lt (Or.inl (by omega)) _ (Or.inl rfl))
        (hk_noM j hj_lt (Or.inl (by omega)) _ (Or.inr (Or.inl rfl)))
        (hk_noM j hj_lt (Or.inl (by omega)) _ (Or.inr (Or.inr rfl)))
    obtain ⟨hsn, hπn⟩ := hsm.next hrem_mem hsp.1 hsp.2 hdA hdB (by decide)
      (fun X hX hXne ↦ by
        rw [hπm, LRTemplate.peelPart, mem_insert] at hX
        rcases hX with rfl | hXb
        · exact absurd rfl hXne
        · simpa only [← hc_def, ← hd_def] using
            T.isBalancedWrt_peelBase_c6 ha hab hb t m ht hc (by omega) (by omega)
              (hk22_peel m hm_lt_L) (hintr_peel m hm_lt_L)
              (fun s0 ht1 ↦ ⟨(hM_bal0 s0 ht1).1, (hM_bal0 s0 ht1).2.1, (hM_bal0 s0 ht1).2.2.1,
                fun hm1 ↦ (hM_bal0 s0 ht1).2.2.2 m hm1 hm_lt_L⟩) X hXb)
    refine ⟨by simpa only [Nat.add_assoc, ← hc_def, ← hd_def] using hsn, ?_⟩
    rw [show 1 + t + (m + 1) = (1 + t + m) + 1 by omega, hπn, hπm]
    have hnot : T.remSet t (m + 1) ∉ T.peelBase t m :=
      T.not_mem_peelBase_of_pSet_zero_subset hab hb t m ht hc (by omega) (by omega)
        (subset_biUnion_of_mem T.pSet (mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩))
    rw [LRTemplate.peelPart, erase_insert hnot, insert_comm]
    congr 1; ext X
    simp only [LRTemplate.peelBase, ← hc_def, ← hd_def, mem_insert, mem_union, mem_image, mem_Iic]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩ | hM)
      · exact Or.inl ⟨m + 1, le_rfl, rfl⟩
      · exact Or.inl ⟨k, by omega, rfl⟩
      · exact Or.inr hM
    · rintro (⟨k, hk, rfl⟩ | hM)
      · by_cases hkm : k = m + 1
        · exact Or.inl (hkm ▸ rfl)
        · exact Or.inr (Or.inl ⟨k, by omega, rfl⟩)
      · exact Or.inr (Or.inr hM)

/-! ### Round-`1` / Round-`2` initialization (`init_peel_t0`, `init_peel_t1`) -/

/-- Round-`1` initialization for `t = 0` Group-A families (`evenLR23_2`, `evenLR23_3`,
`evenLR23_4`): proves `degreeSet = {2, 3}` and initializes `peel_c6_chain` at `r = 1`. -/
theorem LRTemplate.init_peel_t0 (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.a < T.b)
    (hb : T.b < T.nP) (hs0 : T.nS = 0) (hell1 : 1 ≤ T.ell) (hc2 : 2 ≤ T.a - T.ell)
    (hdeg2 : ∀ x ∈ T.c6 (T.a - T.ell) (T.a - T.ell) 0, T.toGraph.degree x = 2)
    (hdeg3 : ∀ x ∈ T.remSet 0 1, T.toGraph.degree x = 3) :
    let c := T.a - T.ell
    degreeSet T.toGraph = {2, 3} ∧
    CRStepState T.toGraph 1 (T.c6 c c 0) (T.remSet 0 1) ∧
    colorPartition T.toGraph 1 = T.peelPart 0 0 := by
  dsimp only []
  obtain ⟨c, hc_def⟩ : ∃ c, c = T.a - T.ell := ⟨_, rfl⟩
  rw [← hc_def]
  have h0P : 0 < T.nP := by omega
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have huniv_rem0 : (univ : Finset (LRVertex T)) = T.remSet 0 0 := by
    ext x
    simp only [mem_univ, true_iff, LRTemplate.remSet, Nat.sub_zero, Nat.add_zero, mem_biUnion,
      mem_filter, mem_range]
    rcases x with ⟨i, β⟩ | s
    · exact ⟨i.1, ⟨i.2, by have := i.2; omega⟩,
        by simp [LRTemplate.pSet_eq_dite, i.2, LRTemplate.pairSet_eq_pair]⟩
    · exfalso; have := s.2; omega
  have hsp0 := T.remSet_split hab hb 0 0 (Or.inl rfl) (by omega) (by omega)
  simp only [Nat.sub_zero, ← hc_def] at hsp0
  have huniv : (univ : Finset (LRVertex T)) = T.c6 c c 0 ∪ T.remSet 0 1 :=
    huniv_rem0.trans hsp0.1
  obtain ⟨u2, hu2⟩ := (T.pSet_nonempty (m := c - 1) (by omega)).mono
    (subset_union_left (s₂ := T.pSet c ∪ T.pSet (T.nP - 1)))
  have hsub3 : T.pSet 0 ⊆ T.remSet 0 1 :=
    subset_biUnion_of_mem T.pSet (mem_filter.2 ⟨mem_range.2 h0P, Or.inl (by omega)⟩)
  obtain ⟨u3, hu3⟩ := (T.pSet_nonempty (m := 0) h0P).mono hsub3
  have hdeg_set : degreeSet T.toGraph = {2, 3} := by
    ext k; simp only [mem_degreeSet, mem_insert, mem_singleton]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, ?_⟩
    · rcases mem_union.1 (huniv ▸ mem_univ x) with h2 | h3
      · exact Or.inl (hx.symm.trans (hdeg2 x (hc_def ▸ h2)))
      · exact Or.inr (hx.symm.trans (hdeg3 x h3))
    · rintro (rfl | rfl)
      · exact ⟨u2, hdeg2 u2 (hc_def ▸ hu2)⟩
      · exact ⟨u3, hdeg3 u3 hu3⟩
  have hU2 : univ.filter (fun v ↦ T.toGraph.degree v = 2) = T.c6 c c 0 := by
    ext x; simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hdeg2 x (hc_def ▸ hx)⟩
    rcases mem_union.1 (huniv ▸ mem_univ x) with h2 | h3
    · exact h2
    · have := hdeg3 x h3; omega
  have hU3 : univ.filter (fun v ↦ T.toGraph.degree v = 3) = T.remSet 0 1 := by
    ext x; simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hdeg3 x hx⟩
    rcases mem_union.1 (huniv ▸ mem_univ x) with h2 | h3
    · have := hdeg2 x (hc_def ▸ h2); omega
    · exact h3
  obtain ⟨hs1, hπ1⟩ := CRStepState.of_degreeSet hdeg_set (by decide)
  rw [hU2, hU3] at hs1 hπ1
  refine ⟨hdeg_set, hs1, ?_⟩
  rw [hπ1]
  ext X
  simp [LRTemplate.peelPart, LRTemplate.peelBase, ← hc_def, or_comm]

/-- Round-`1 → 2` initialization for `t = 1` Group-A families (`oddLR23_2..4` with `dM = 2,
dR = 3`, and `table1Col1..table3Col2` with `dM = 4, dR = 3`): simultaneously proves
`degreeSet = {dM, dR}` and advances to round `2` (`peelPart 1 0`). -/
theorem LRTemplate.init_peel_t1 (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.a < T.b)
    (hb : T.b < T.nP) (hs1 : T.nS = 1) (hell1 : 1 ≤ T.ell) (hc3 : 3 ≤ T.a - T.ell)
    (dM dR : ℕ) (hd_ne : dM ≠ dR) :
    let c := T.a - T.ell
    let d := c - 1
    let s0 : Fin T.nS := ⟨0, by omega⟩
    let M := T.pSet (c - 1) ∪ T.singSet s0
    (∀ x ∈ M, T.toGraph.degree x = dM) →
    (∀ x ∈ T.remSet 1 0, T.toGraph.degree x = dR) →
    T.intr (c - 1) = T.sp s0 (c - 1) →
    T.sp s0 (c - 2) = T.sp s0 c →
    T.sp s0 (T.nP - 1) = !T.sp s0 c →
    T.k22 (c - 1) (T.nP - 1) = T.sp s0 c →
    (∀ j < T.nP, j ≠ T.nP - 1 → T.k22 (c - 1) j = false) →
    (∀ j < T.nP, j ≠ c - 2 → j ≠ c - 1 → j ≠ c → j ≠ T.nP - 1 → T.sp s0 j = false) →
    degreeSet T.toGraph = {dM, dR} ∧
    CRStepState T.toGraph 2 (T.c6 d c 0) (T.remSet 1 1) ∧
    colorPartition T.toGraph 2 = T.peelPart 1 0 := by
  dsimp only []
  intro hdegM hdegR hintr_M hsp_d hsp_e hk_e hk_other hsp_other
  obtain ⟨c, hc_def⟩ : ∃ c, c = T.a - T.ell := ⟨_, rfl⟩
  obtain ⟨d, hd_def⟩ : ∃ d, d = c - 1 := ⟨_, rfl⟩
  rw [← hc_def, ← hd_def]
  let s0 : Fin T.nS := ⟨0, by omega⟩
  set M := T.pSet (c - 1) ∪ T.singSet s0
  simp only [← hc_def] at hdegM hintr_M hsp_d hsp_e hk_e hk_other hsp_other
  have h0P : 0 < T.nP := by omega
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have huniv : (univ : Finset (LRVertex T)) = M ∪ T.remSet 1 0 := by
    ext x
    dsimp only [M, LRTemplate.remSet]
    rw [← hc_def]
    simp only [mem_univ, true_iff, Nat.add_zero, mem_union, mem_biUnion, mem_filter, mem_range]
    rcases x with ⟨i, β⟩ | s
    · by_cases hic : i.1 = c - 1
      · left; left
        have hc_lt : c - 1 < T.nP := by omega
        have hi_eq : i = ⟨c - 1, hc_lt⟩ := Fin.ext hic
        subst hi_eq; cases β <;> simp [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair, hc_lt]
      · right
        exact ⟨i.1, ⟨i.2, by have := i.2; omega⟩,
          by simp [LRTemplate.pSet_eq_dite, i.2, LRTemplate.pairSet_eq_pair]⟩
    · left; right
      have hs_eq : s = s0 := Fin.ext (by have := s.2; dsimp [s0]; omega)
      subst hs_eq; simp [LRTemplate.singSet_eq_singleton]
  have hu0 : (Sum.inr s0 : LRVertex T) ∈ M :=
    mem_union_right _ (by simp [LRTemplate.singSet_eq_singleton])
  have hsub1 : T.pSet 0 ⊆ T.remSet 1 0 :=
    subset_biUnion_of_mem T.pSet (mem_filter.2 ⟨mem_range.2 h0P, Or.inl (by omega)⟩)
  obtain ⟨u1, hu1⟩ := (T.pSet_nonempty (m := 0) h0P).mono hsub1
  have hdeg_set : degreeSet T.toGraph = {dM, dR} := by
    ext k; simp only [mem_degreeSet, mem_insert, mem_singleton]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, ?_⟩
    · rcases mem_union.1 (huniv ▸ mem_univ x) with h0 | h1
      · exact Or.inl (hx.symm.trans (hdegM x h0))
      · exact Or.inr (hx.symm.trans (hdegR x h1))
    · rintro (rfl | rfl)
      · exact ⟨.inr s0, hdegM _ hu0⟩
      · exact ⟨u1, hdegR u1 hu1⟩
  have hU0 : univ.filter (fun v ↦ T.toGraph.degree v = dM) = M := by
    ext x; simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hdegM x hx⟩
    rcases mem_union.1 (huniv ▸ mem_univ x) with h0 | h1
    · exact h0
    · have := hdegR x h1; omega
  have hU1 : univ.filter (fun v ↦ T.toGraph.degree v = dR) = T.remSet 1 0 := by
    ext x; simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hdegR x hx⟩
    rcases mem_union.1 (huniv ▸ mem_univ x) with h0 | h1
    · have := hdegM x h0; omega
    · exact h1
  obtain ⟨hs_r1, hπ1⟩ := CRStepState.of_degreeSet hdeg_set hd_ne
  rw [hU0, hU1] at hs_r1 hπ1
  have hR_mem : T.remSet 1 0 ∈ colorPartition T.toGraph 1 := by
    rw [hπ1]; exact mem_insert_of_mem (mem_singleton_self _)
  have hsp0 := T.remSet_split hab hb 1 0 (Or.inr rfl) (by omega) (by omega)
  simp only [← hc_def, ← hd_def] at hsp0
  have hdisjM : Disjoint (T.pSet (c - 1)) (T.singSet s0) := T.pSet_disjoint_singSet _ _
  have hdA : classDeg T.toGraph (T.c6 d c 0) M = some (1 + (T.sp s0 c).toNat) := by
    simp only [LRTemplate.c6_eq_union, Nat.sub_zero, Nat.add_zero]
    have g1 : classDeg T.toGraph (T.pSet (d - 1)) M = some (1 + (T.sp s0 c).toNat) := by
      refine classDeg_union_right hdisjM
        (T.classDeg_pSet_consec ha hab (i := d - 1) (j := c - 1) (by omega) (by omega)
          (Or.inl (by omega))) ?_
      rw [show d - 1 = c - 2 by omega]
      have h := (T.classDeg_pSet_singSet ha hab (i := c - 2) (by omega) s0).1
      rwa [hsp_d] at h
    have g2 : classDeg T.toGraph (T.pSet c) M = some (1 + (T.sp s0 c).toNat) :=
      classDeg_union_right hdisjM
        (T.classDeg_pSet_consec ha hab (i := c) (j := c - 1) (by omega) (by omega)
          (Or.inr (by omega)))
        (T.classDeg_pSet_singSet ha hab (i := c) (by omega) s0).1
    have g3 : classDeg T.toGraph (T.pSet (T.nP - 1)) M =
        some (2 * (T.sp s0 c).toNat + (!T.sp s0 c).toNat) := by
      refine classDeg_union_right hdisjM ?_ ?_
      · have h := T.classDeg_pSet_k22 ha hab (i := T.nP - 1) (j := c - 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rwa [T.k22_symm, hk_e] at h
      · have h := (T.classDeg_pSet_singSet ha hab (i := T.nP - 1) (by omega) s0).1
        rwa [hsp_e] at h
    have heq3 : 2 * (T.sp s0 c).toNat + (!T.sp s0 c).toNat = 1 + (T.sp s0 c).toNat := by
      cases T.sp s0 c <;> rfl
    rw [heq3] at g3
    exact classDeg_union_left g1 (classDeg_union_left g2 g3)
  have hfilt_ne : ((range T.nP).filter (fun i ↦
      i + 1 < T.a - T.ell - 1 ∨ (T.a - T.ell + 1 ≤ i ∧ i + 1 < T.nP))).Nonempty :=
    ⟨0, mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩⟩
  have hdB : classDeg T.toGraph (T.remSet 1 1) M = some 0 := by
    apply classDeg_biUnion_left hfilt_ne
    intro j hj
    obtain ⟨hj_lt, hj_c⟩ := mem_filter.1 hj
    rw [mem_range] at hj_lt
    have g1 := T.classDeg_pSet_k22 ha hab (i := j) (j := c - 1)
      hj_lt (by omega) (by omega) (by omega) (by omega)
    rw [T.k22_symm, hk_other j hj_lt (by omega), Bool.toNat_false, mul_zero] at g1
    have g2 := (T.classDeg_pSet_singSet ha hab (i := j) hj_lt s0).1
    rw [hsp_other j hj_lt (by omega) (by omega) (by omega) (by omega), Bool.toNat_false] at g2
    exact classDeg_union_right hdisjM g1 g2
  have hbalM : IsBalancedWrt T.toGraph M M := by
    have g1 : classDeg T.toGraph (T.pSet (c - 1)) M =
        some ((T.intr (c - 1)).toNat + (T.sp s0 (c - 1)).toNat) :=
      classDeg_union_right hdisjM (T.classDeg_pSet_self ha hab (by omega))
        (T.classDeg_pSet_singSet ha hab (by omega) s0).1
    have g2 : classDeg T.toGraph (T.singSet s0) M =
        some (2 * (T.sp s0 (c - 1)).toNat + 0) :=
      classDeg_union_right hdisjM (T.classDeg_pSet_singSet ha hab (by omega) s0).2
        (by rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left, degInto_singleton]; simp)
    rw [hintr_M, show (T.sp s0 (c - 1)).toNat + (T.sp s0 (c - 1)).toNat =
      2 * (T.sp s0 (c - 1)).toNat by omega] at g1
    rw [Nat.add_zero] at g2
    exact isBalancedWrt_of_classDeg_some (classDeg_union_left g1 g2)
  obtain ⟨hs_r2, hπ2⟩ := hs_r1.next hR_mem hsp0.1 hsp0.2 hdA hdB (by omega) (fun X hX hXne ↦ by
    rw [hπ1, mem_insert, mem_singleton] at hX
    rcases hX with rfl | rfl
    · exact hbalM
    · exact absurd rfl hXne)
  refine ⟨hdeg_set, hs_r2, ?_⟩
  have hMR_ne : M ≠ T.remSet 1 0 := fun e ↦ by
    have hm : (.inr s0 : LRVertex T) ∈ T.remSet 1 0 := e ▸ hu0
    obtain ⟨j, hj, hmj⟩ := mem_biUnion.1 hm
    have hj_lt : j < T.nP := mem_range.1 (mem_filter.1 hj).1
    simp [LRTemplate.pSet_eq_dite, hj_lt, LRTemplate.pairSet_eq_pair] at hmj
  have ht1_cond : (1 : ℕ) = 1 ∧ 0 < T.nS := ⟨rfl, by omega⟩
  rw [hπ2, hπ1, erase_insert_of_ne hMR_ne, erase_singleton]
  ext X
  simp only [LRTemplate.peelPart, LRTemplate.peelBase, ← hc_def, ← hd_def, Iic_zero,
    image_singleton, ht1_cond, and_self, ↓reduceDIte, mem_insert, mem_union, mem_singleton, s0, M]
  tauto

/-! ### Core endings (`finish_core1`, `finish_core2`, `finish_core3`) bridging `1 + t + L →
  q - ℓ'` -/

private lemma finish_midpoint_dispatch (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.a < T.b)
    (hb : T.b < T.nP) (hell1 : 1 ≤ T.ell) (t : ℕ) (ht : t = 0 ∨ t = 1)
    (hc : 2 + t ≤ T.a - T.ell) (htS : T.nS = t)
    (hk22_other : ∀ i < T.nP, ∀ j < T.nP,
      ¬ (t = 1 ∧ ((i = T.a - T.ell - 1 ∧ j = T.nP - 1) ∨
        (i = T.nP - 1 ∧ j = T.a - T.ell - 1))) → T.k22 i j = false)
    (h1_end : ∀ (s0 : Fin T.nS), t = 1 →
      T.intr (T.a - T.ell) = T.intr (T.nP - 1) ∧
      T.sp s0 (T.nP - 1) = !T.sp s0 (T.a - T.ell) ∧
      T.k22 (T.a - T.ell - 1) (T.nP - 1) = T.sp s0 (T.a - T.ell) ∧
      (∀ i < T.nP, i ≠ T.a - T.ell - 2 → i ≠ T.a - T.ell - 1 → i ≠ T.a - T.ell →
        i ≠ T.nP - 1 → T.sp s0 i = false)) :
    let c := T.a - T.ell
    let d := c - t
    let lp := min T.ell (d - 1)
    let p := T.nP + T.nS - 1
    let q := p - T.ell - 1 - t
    CRStepState T.toGraph (q - lp) (T.pSet (d - 1 - lp)) (T.c4 (T.ell - lp)) →
    colorPartition T.toGraph (q - lp) = T.c6FwdPart t 0 →
    IsLongRefinement T.toGraph := by
  intro c d lp p q hstep hpart
  rcases ht with rfl | rfl
  · exact T.isLongRefinement_of_midpoint_t0 ha hab hb hell1 (by omega)
      (fun i hi j hj ↦ hk22_other i hi j hj (by simp)) hstep hpart
  · let s0 : Fin T.nS := ⟨0, by omega⟩
    obtain ⟨hi_e, hsp_e, hk_e, hsp_o⟩ := h1_end s0 rfl
    exact T.isLongRefinement_of_midpoint_t1 ha hab hb hell1 (by omega) htS
      hi_e hsp_e hk_e
      (fun i hi j hj hn ↦ hk22_other i hi j hj (fun ⟨_, h⟩ ↦ hn h))
      hsp_o hstep hpart

private lemma LRTemplate.classDeg_triple_c6_one (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.a < T.b)
    {d c L i₁ i₂ i₃ : ℕ}
    (hord : i₁ + 1 = d - 1 - L ∧ d - 1 - L < c + L ∧ c + L + 1 = i₂ ∧
      i₂ < i₃ ∧ i₃ + 1 = T.nP - 1 - L ∧ T.nP - 1 - L < T.nP)
    (h0ab : c + L ≠ T.a ∧ c + L ≠ T.b ∧ T.nP - 1 - L ≠ T.a ∧ T.nP - 1 - L ≠ T.b ∧
      d - 1 - L ≠ 0 ∧ c + L ≠ 0 ∧ T.nP - 1 - L ≠ 0)
    (hk22_f : ∀ u v, (u = i₁ ∨ u = i₂ ∨ u = i₃) →
      (v = d - 1 - L ∨ v = c + L ∨ v = T.nP - 1 - L) →
      ¬ (u ≤ v + 1 ∧ v ≤ u + 1) → T.k22 u v = false) :
    classDeg T.toGraph (T.pSet i₁ ∪ (T.pSet i₂ ∪ T.pSet i₃)) (T.c6 d c L) = some 1 := by
  have hd : Disjoint (T.pSet (d - 1 - L)) (T.pSet (c + L) ∪ T.pSet (T.nP - 1 - L)) :=
    disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
  have hcb : Disjoint (T.pSet (c + L)) (T.pSet (T.nP - 1 - L)) := T.pSet_disjoint (by omega)
  have z : ∀ u v, u < T.nP → v < T.nP → ¬ (u ≤ v + 1 ∧ v ≤ u + 1) →
      ¬ (u = 0 ∧ (v = T.a ∨ v = T.b)) → ¬ (v = 0 ∧ (u = T.a ∨ u = T.b)) →
      T.k22 u v = false → classDeg T.toGraph (T.pSet u) (T.pSet v) = some 0 :=
    fun u v hu hv h1 h2 h3 hk ↦ by
      have g := T.classDeg_pSet_k22 ha hab hu hv h1 h2 h3
      rwa [hk, Bool.toNat_false, mul_zero] at g
  have p1 : classDeg T.toGraph (T.pSet i₁) (T.c6 d c L) = some 1 := by
    simpa [LRTemplate.c6_eq_union] using classDeg_union_right hd
      (T.classDeg_pSet_consec ha hab (by omega) (by omega) (Or.inl hord.1))
      (classDeg_union_right hcb
        (z _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
          (hk22_f _ _ (Or.inl rfl) (Or.inr (Or.inl rfl)) (by omega)))
        (z _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
          (hk22_f _ _ (Or.inl rfl) (Or.inr (Or.inr rfl)) (by omega))))
  have p2 : classDeg T.toGraph (T.pSet i₂) (T.c6 d c L) = some 1 := by
    simpa [LRTemplate.c6_eq_union] using classDeg_union_right hd
      (z _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (hk22_f _ _ (Or.inr (Or.inl rfl)) (Or.inl rfl) (by omega)))
      (classDeg_union_right hcb
        (T.classDeg_pSet_consec ha hab (by omega) (by omega) (Or.inr hord.2.2.1))
        (z _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
          (hk22_f _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by omega))))
  have p3 : classDeg T.toGraph (T.pSet i₃) (T.c6 d c L) = some 1 := by
    simpa [LRTemplate.c6_eq_union] using classDeg_union_right hd
      (z _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (hk22_f _ _ (Or.inr (Or.inr rfl)) (Or.inl rfl) (by omega)))
      (classDeg_union_right hcb
        (z _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
          (hk22_f _ _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (by omega)))
        (T.classDeg_pSet_consec ha hab (by omega) (by omega) (Or.inl hord.2.2.2.2.1)))
  exact classDeg_union_left p1 (classDeg_union_left p2 p3)

private lemma LRTemplate.finish_core_step1 (T : LRTemplate) (ha : 2 ≤ T.a) (hab_lt : T.a < T.b)
    (hb : T.b < T.nP) (t L : ℕ) (ht : t = 0 ∨ t = 1)
    {c d : ℕ} (hc_def : c = T.a - T.ell) (hd_def : d = c - t)
    (hL_ell : L < T.ell) (hL_d : L + 2 ≤ d) (hc_ge : 2 + t ≤ c)
    (hk22_other : ∀ i < T.nP, ∀ j < T.nP,
      ¬ (t = 1 ∧ ((i = T.a - T.ell - 1 ∧ j = T.nP - 1) ∨
        (i = T.nP - 1 ∧ j = T.a - T.ell - 1))) → T.k22 i j = false)
    (hintr_L : (t = 0 ∧ L = 0 ∧ T.intr (T.a - T.ell - 1) = false ∧
        T.intr (T.a - T.ell) = false ∧ T.intr (T.nP - 1) = true) ∨
      ((t = 1 ∨ 1 ≤ L) ∧ T.intr (T.a - T.ell - t - 1 - L) = T.intr (T.a - T.ell + L) ∧
        T.intr (T.nP - 1 - L) = T.intr (T.a - T.ell + L)))
    (h1_end : ∀ (s0 : Fin T.nS), t = 1 →
      T.intr (T.a - T.ell) = T.intr (T.nP - 1) ∧
      T.sp s0 (T.a - T.ell - 2) = T.sp s0 (T.a - T.ell) ∧
      T.sp s0 (T.nP - 1) = !T.sp s0 (T.a - T.ell) ∧
      T.k22 (T.a - T.ell - 1) (T.nP - 1) = T.sp s0 (T.a - T.ell) ∧
      (∀ i < T.nP, i ≠ T.a - T.ell - 2 → i ≠ T.a - T.ell - 1 → i ≠ T.a - T.ell →
        i ≠ T.nP - 1 → T.sp s0 i = false))
    {A B : Finset (LRVertex T)} {dA dB : ℕ}
    (hsL : CRStepState T.toGraph (1 + t + L) (T.c6 d c L) (T.remSet t (L + 1)))
    (hπL : colorPartition T.toGraph (1 + t + L) = T.peelPart t L)
    (hrem_eq : T.remSet t (L + 1) = A ∪ B) (hdisj : Disjoint A B)
    (h0_sub : T.pSet 0 ⊆ A ∪ B)
    (hdA : classDeg T.toGraph A (T.c6 d c L) = some dA)
    (hdB : classDeg T.toGraph B (T.c6 d c L) = some dB) (hne : dA ≠ dB) :
    CRStepState T.toGraph (1 + t + L + 1) A B ∧
    colorPartition T.toGraph (1 + t + L + 1) = insert A (insert B (T.peelBase t L)) := by
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hrem_mem : T.remSet t (L + 1) ∈ colorPartition T.toGraph (1 + t + L) := by
    rw [hπL]; exact mem_insert_self _ _
  obtain ⟨hs1, hπ1⟩ := hsL.next hrem_mem hrem_eq hdisj hdA hdB hne fun X hX hXne ↦ by
    rw [hπL, LRTemplate.peelPart, mem_insert] at hX
    rcases hX with rfl | hXb
    · exact absurd rfl hXne
    · simpa only [← hc_def, ← hd_def] using
        T.isBalancedWrt_peelBase_c6 ha hab_lt hb t L ht (by omega) (by omega) hL_ell
          (fun i hi j hj hn ↦ hk22_other i hi j (by omega) (fun ⟨ht1, h⟩ ↦ hn ⟨ht1, by omega⟩))
          hintr_L
          (fun s0 ht1 ↦ by
            obtain ⟨_, s_d, s_e, k_e, s_o⟩ := h1_end s0 ht1
            exact ⟨s_d, s_e, k_e, fun hL1 ↦ ⟨s_o _ (by omega) (by omega) (by omega) (by omega)
              (by omega), s_o _ (by omega) (by omega) (by omega) (by omega) (by omega),
              s_o _ (by omega) (by omega) (by omega) (by omega) (by omega)⟩⟩) X hXb
  have hrem_not : T.remSet t (L + 1) ∉ T.peelBase t L :=
    T.not_mem_peelBase_of_pSet_zero_subset hab_lt hb t L ht (by omega) (by omega) (by omega)
      (hrem_eq ▸ h0_sub)
  rw [hπL, LRTemplate.peelPart, erase_insert hrem_not] at hπ1
  exact ⟨hs1, hπ1⟩

private lemma LRTemplate.singSet_if_empty_of_nS_eq (T : LRTemplate) {t : ℕ}
    (ht : t = 0 ∨ t = 1) (htS : T.nS = t) :
    (if t = 0 then (univ : Finset (Fin T.nS)).image T.singSet else ∅) = ∅ := by
  rcases ht with rfl | rfl
  · ext S; simp only [↓reduceIte, mem_image, mem_univ, true_and, notMem_empty, iff_false]
    rintro ⟨s, _⟩; have := s.2; omega
  · simp

private lemma LRTemplate.finish_core_dispatch (T : LRTemplate) (ha : 2 ≤ T.a) (hab_lt : T.a < T.b)
    (hb : T.b < T.nP) (hell1 : 1 ≤ T.ell) (t step : ℕ) (ht : t = 0 ∨ t = 1)
    (hc_ge : 2 + t ≤ T.a - T.ell) (htS : T.nS = t)
    {c d : ℕ} (hc_def : c = T.a - T.ell) (hd_def : d = c - t)
    (hk22_other : ∀ i < T.nP, ∀ j < T.nP,
      ¬ (t = 1 ∧ ((i = T.a - T.ell - 1 ∧ j = T.nP - 1) ∨
        (i = T.nP - 1 ∧ j = T.a - T.ell - 1))) → T.k22 i j = false)
    (h1_end : ∀ (s0 : Fin T.nS), t = 1 →
      T.intr (T.a - T.ell) = T.intr (T.nP - 1) ∧
      T.sp s0 (T.a - T.ell - 2) = T.sp s0 (T.a - T.ell) ∧
      T.sp s0 (T.nP - 1) = !T.sp s0 (T.a - T.ell) ∧
      T.k22 (T.a - T.ell - 1) (T.nP - 1) = T.sp s0 (T.a - T.ell) ∧
      (∀ i < T.nP, i ≠ T.a - T.ell - 2 → i ≠ T.a - T.ell - 1 → i ≠ T.a - T.ell →
        i ≠ T.nP - 1 → T.sp s0 i = false))
    {A B : Finset (LRVertex T)} {P : Finset (Finset (LRVertex T))}
    (hq_sub : T.nP + T.nS - 1 - T.ell - 1 - t - min T.ell (d - 1) = step)
    (hA : T.pSet (d - 1 - min T.ell (d - 1)) = A)
    (hB : T.c4 (T.ell - min T.ell (d - 1)) = B)
    (hstep : CRStepState T.toGraph step A B)
    (hπ : colorPartition T.toGraph step = P)
    (hP : P = T.c6FwdPart t 0) :
    IsLongRefinement T.toGraph :=
  finish_midpoint_dispatch T ha hab_lt hb hell1 t ht hc_ge htS hk22_other
    (fun s0 ht1 ↦ ⟨(h1_end s0 ht1).1, (h1_end s0 ht1).2.2.1, (h1_end s0 ht1).2.2.2.1,
      (h1_end s0 ht1).2.2.2.2⟩)
    (by rw [← hc_def, ← hd_def, hq_sub, hA, hB]; exact hstep)
    (by rw [← hc_def, ← hd_def, hq_sub, hπ]; exact hP)

private lemma LRTemplate.finish_core_setup (T : LRTemplate) (ha : 2 ≤ T.a) (hab_lt : T.a < T.b)
    (hb : T.b < T.nP) (t L : ℕ) (hd_lo : L + 2 ≤ T.a - T.ell - t) :
    ∃ c d, c = T.a - T.ell ∧ d = c - t ∧ T.b + T.ell = T.nP - 1 ∧ 2 + t ≤ c :=
  ⟨T.a - T.ell, T.a - T.ell - t, rfl, rfl, by simp only [LRTemplate.ell_eq_sub]; omega, by omega⟩

/-- **Core Ending 1** (`d = L + 2`, `ℓ = L + 1`, `b = a + 2`): covers `evenLR23_2`, `oddLR23_2`,
`table2Col1`, and `table2Col2` (`l ≥ 1`). -/
theorem LRTemplate.finish_core1 (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.b = T.a + 2)
    (hb : T.b < T.nP) (t L : ℕ) (ht : t = 0 ∨ t = 1) (htS : T.nS = t)
    (hd_eq : T.a - T.ell - t = L + 2) (hell_eq : T.ell = L + 1)
    (hk22_other : ∀ i < T.nP, ∀ j < T.nP,
      ¬ (t = 1 ∧ ((i = T.a - T.ell - 1 ∧ j = T.nP - 1) ∨
        (i = T.nP - 1 ∧ j = T.a - T.ell - 1))) → T.k22 i j = false)
    (hintr_L : (t = 0 ∧ L = 0 ∧ T.intr (T.a - T.ell - 1) = false ∧
        T.intr (T.a - T.ell) = false ∧ T.intr (T.nP - 1) = true) ∨
      ((t = 1 ∨ 1 ≤ L) ∧ T.intr (T.a - T.ell - t - 1 - L) = T.intr (T.a - T.ell + L) ∧
        T.intr (T.nP - 1 - L) = T.intr (T.a - T.ell + L)))
    (h1_end : ∀ (s0 : Fin T.nS), t = 1 →
      T.intr (T.a - T.ell) = T.intr (T.nP - 1) ∧
      T.sp s0 (T.a - T.ell - 2) = T.sp s0 (T.a - T.ell) ∧
      T.sp s0 (T.nP - 1) = !T.sp s0 (T.a - T.ell) ∧
      T.k22 (T.a - T.ell - 1) (T.nP - 1) = T.sp s0 (T.a - T.ell) ∧
      (∀ i < T.nP, i ≠ T.a - T.ell - 2 → i ≠ T.a - T.ell - 1 → i ≠ T.a - T.ell →
        i ≠ T.nP - 1 → T.sp s0 i = false))
    (hsL : CRStepState T.toGraph (1 + t + L) (T.c6 (T.a - T.ell - t) (T.a - T.ell) L)
      (T.remSet t (L + 1)))
    (hπL : colorPartition T.toGraph (1 + t + L) = T.peelPart t L) :
    IsLongRefinement T.toGraph := by
  have hab_lt : T.a < T.b := by omega
  obtain ⟨c, d, hc_def, hd_def, hbl, hc_ge⟩ := T.finish_core_setup ha hab_lt hb t L (by omega)
  rw [← hc_def, ← hd_def] at hsL
  have hrem_eq : T.remSet t (L + 1) = T.pSet (T.a + 1) ∪ (T.pSet 0 ∪ T.c4 0) := by
    ext x
    simp only [LRTemplate.remSet, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero, mem_union,
      mem_biUnion, mem_filter, mem_range]
    constructor
    · rintro ⟨i, ⟨hi, hcond⟩, hxi⟩
      have : i = 0 ∨ i = T.a ∨ i = T.a + 1 ∨ i = T.b := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl hxi)
      · exact Or.inr (Or.inr (Or.inl hxi))
      · exact Or.inl hxi
      · exact Or.inr (Or.inr (Or.inr hxi))
    · rintro (hx | hx | hx | hx)
      · exact ⟨T.a + 1, ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩, hx⟩
      · exact ⟨0, ⟨by omega, Or.inl (by omega)⟩, hx⟩
      · exact ⟨T.a, ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩, hx⟩
      · exact ⟨T.b, ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩, hx⟩
  have hdisj1 : Disjoint (T.pSet (T.a + 1)) (T.pSet 0 ∪ T.c4 0) :=
    disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
      disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩
  have hdA1 : classDeg T.toGraph (T.pSet (T.a + 1)) (T.c6 d c L) = some 0 :=
    T.classDeg_pSet_c6_zero ha hab_lt hb (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
      (hk22_other _ (by omega) _ (by omega) (by omega))
      (hk22_other _ (by omega) _ (by omega) (by omega))
      (hk22_other _ (by omega) _ (by omega) (by omega))
  have hdB1 : classDeg T.toGraph (T.pSet 0 ∪ T.c4 0) (T.c6 d c L) = some 1 := by
    rw [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
    exact T.classDeg_triple_c6_one ha hab_lt (by omega) (by omega)
      fun u v hu hv _ ↦ hk22_other u (by omega) v (by omega) (by omega)
  obtain ⟨hs1, hπ1⟩ := T.finish_core_step1 ha hab_lt hb t L ht hc_def hd_def (by omega) (by omega)
    hc_ge hk22_other hintr_L h1_end hsL hπL hrem_eq hdisj1
    (subset_union_left.trans subset_union_right) hdA1 hdB1 (by decide)
  have hB1_mem : T.pSet 0 ∪ T.c4 0 ∈ colorPartition T.toGraph (1 + t + L + 1) := by
    rw [hπ1]; exact mem_insert_of_mem (mem_insert_self _ _)
  have hdA2 : classDeg T.toGraph (T.pSet 0) (T.pSet (T.a + 1)) = some 0 := by
    have g := T.classDeg_pSet_k22 ha hab_lt (i := 0) (j := T.a + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rwa [hk22_other _ (by omega) _ (by omega) (by omega), Bool.toNat_false, mul_zero] at g
  have hdB2 : classDeg T.toGraph (T.c4 0) (T.pSet (T.a + 1)) = some 1 :=
    classDeg_union_left
      (T.classDeg_pSet_consec ha hab_lt (by omega) (by omega) (Or.inl rfl))
      (T.classDeg_pSet_consec ha hab_lt (by omega) (by omega) (Or.inr (by omega)))
  have hdisj2 : Disjoint (T.pSet 0) (T.c4 0) :=
    disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
  obtain ⟨hs2, hπ2⟩ := hs1.next hB1_mem rfl hdisj2 hdA2 hdB2 (by decide) (fun X hX hXne ↦ by
    rw [hπ1, mem_insert, mem_insert] at hX
    rcases hX with rfl | rfl | hXb
    · exact isBalancedWrt_of_classDeg_some (T.classDeg_pSet_self ha hab_lt (by omega))
    · exact absurd rfl hXne
    · exact isBalancedWrt_of_classDeg_some
        (T.classDeg_peelBase_pSet_zero ha hab_lt hb t L (T.a + 1) ht (by omega) (by omega)
          (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩)
          (fun i hi ↦ hk22_other i hi (T.a + 1) (by omega) (by omega))
          (fun s ↦ by
            rcases ht with rfl | rfl
            · exfalso; have := s.2; omega
            · have hs_eq : s = ⟨0, by omega⟩ := Fin.ext (by have := s.2; simp; omega)
              rw [hs_eq]
              exact (h1_end _ rfl).2.2.2.2 (T.a + 1) (by omega) (by omega) (by omega)
                (by omega) (by omega)) X hXb))
  have hpa1_ne : T.pSet (T.a + 1) ≠ T.pSet 0 ∪ T.c4 0 := fun e ↦ by
    obtain ⟨w, hw⟩ := T.pSet_nonempty (m := T.a + 1) (by omega)
    exact disjoint_left.1 hdisj1 hw (e ▸ hw)
  have hB1_not : T.pSet 0 ∪ T.c4 0 ∉ T.peelBase t L :=
    T.not_mem_peelBase_of_pSet_zero_subset hab_lt hb t L ht (by omega) (by omega) (by omega)
      subset_union_left
  rw [hπ1, erase_insert_of_ne hpa1_ne, erase_insert hB1_not] at hπ2
  have hlp_eq : min T.ell (d - 1) = L + 1 := by omega
  refine T.finish_core_dispatch ha hab_lt hb (by omega) t _ ht (by omega) htS hc_def hd_def
    hk22_other h1_end (by omega) (by congr 1; omega) (by congr 1; omega) hs2 hπ2 ?_
  simp only [LRTemplate.c6FwdPart_eq_union, LRTemplate.peelBase]
  rw [← hc_def, ← hd_def, T.singSet_if_empty_of_nS_eq ht htS, empty_union, Nat.sub_zero,
    Nat.add_zero, hlp_eq, show d - (L + 1) = 1 by omega, hell_eq, Icc_self, image_singleton,
    Nat.sub_self]
  ext X
  simp only [mem_insert, mem_union, mem_image, mem_filter, mem_range, mem_Iic, mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | ⟨k, hk, rfl⟩ | hM)
    · exact Or.inl (Or.inl (Or.inl ⟨0, ⟨by omega, Or.inl (by omega)⟩, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inl (Or.inl (Or.inl ⟨T.a + 1, ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩, rfl⟩))
    · exact Or.inl (Or.inr ⟨k, by omega, rfl⟩)
    · exact Or.inr hM
  · rintro (((⟨i, ⟨hi, hcond⟩, rfl⟩ | rfl) | ⟨k, hk, rfl⟩) | hM)
    · have : i = 0 ∨ i = T.a + 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, by omega, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hM)))

/-- **Core Ending 2** (`d = L + 4`, `ℓ = L + 1`, `b = a + 1`): covers `evenLR23_3`, `oddLR23_3`,
`table3Col1`, and `table3Col2` (`l ≥ 1`). -/
theorem LRTemplate.finish_core2 (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.b = T.a + 1)
    (hb : T.b < T.nP) (t L : ℕ) (ht : t = 0 ∨ t = 1) (htS : T.nS = t)
    (hd_eq : T.a - T.ell - t = L + 4) (hell_eq : T.ell = L + 1)
    (hintr0 : T.intr 0 = false) (hintr1 : T.intr 1 = true)
    (hk22_other : ∀ i < T.nP, ∀ j < T.nP,
      ¬ (t = 1 ∧ ((i = T.a - T.ell - 1 ∧ j = T.nP - 1) ∨
        (i = T.nP - 1 ∧ j = T.a - T.ell - 1))) → T.k22 i j = false)
    (hintr_L : (t = 0 ∧ L = 0 ∧ T.intr (T.a - T.ell - 1) = false ∧
        T.intr (T.a - T.ell) = false ∧ T.intr (T.nP - 1) = true) ∨
      ((t = 1 ∨ 1 ≤ L) ∧ T.intr (T.a - T.ell - t - 1 - L) = T.intr (T.a - T.ell + L) ∧
        T.intr (T.nP - 1 - L) = T.intr (T.a - T.ell + L)))
    (h1_end : ∀ (s0 : Fin T.nS), t = 1 →
      T.intr (T.a - T.ell) = T.intr (T.nP - 1) ∧
      T.sp s0 (T.a - T.ell - 2) = T.sp s0 (T.a - T.ell) ∧
      T.sp s0 (T.nP - 1) = !T.sp s0 (T.a - T.ell) ∧
      T.k22 (T.a - T.ell - 1) (T.nP - 1) = T.sp s0 (T.a - T.ell) ∧
      (∀ i < T.nP, i ≠ T.a - T.ell - 2 → i ≠ T.a - T.ell - 1 → i ≠ T.a - T.ell →
        i ≠ T.nP - 1 → T.sp s0 i = false))
    (hsL : CRStepState T.toGraph (1 + t + L) (T.c6 (T.a - T.ell - t) (T.a - T.ell) L)
      (T.remSet t (L + 1)))
    (hπL : colorPartition T.toGraph (1 + t + L) = T.peelPart t L) :
    IsLongRefinement T.toGraph := by
  have hab_lt : T.a < T.b := by omega
  obtain ⟨c, d, hc_def, hd_def, hbl, hc_ge⟩ := T.finish_core_setup ha hab_lt hb t L (by omega)
  rw [← hc_def, ← hd_def] at hsL
  have hrem_eq : T.remSet t (L + 1) = (T.pSet 0 ∪ T.pSet 1) ∪ (T.pSet 2 ∪ T.c4 0) := by
    ext x
    simp only [LRTemplate.remSet, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero, mem_union,
      mem_biUnion, mem_filter, mem_range]
    constructor
    · rintro ⟨i, ⟨hi, hcond⟩, hxi⟩
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = T.a ∨ i = T.b := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl hxi)
      · exact Or.inl (Or.inr hxi)
      · exact Or.inr (Or.inl hxi)
      · exact Or.inr (Or.inr (Or.inl hxi))
      · exact Or.inr (Or.inr (Or.inr hxi))
    · rintro ((hx | hx) | hx | hx | hx)
      · exact ⟨0, ⟨by omega, Or.inl (by omega)⟩, hx⟩
      · exact ⟨1, ⟨by omega, Or.inl (by omega)⟩, hx⟩
      · exact ⟨2, ⟨by omega, Or.inl (by omega)⟩, hx⟩
      · exact ⟨T.a, ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩, hx⟩
      · exact ⟨T.b, ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩, hx⟩
  have hdisj01 : Disjoint (T.pSet 0) (T.pSet 1) := T.pSet_disjoint (by omega)
  have hdisj2c4 : Disjoint (T.pSet 2) (T.c4 0) :=
    disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
  have hdisj1 : Disjoint (T.pSet 0 ∪ T.pSet 1) (T.pSet 2 ∪ T.c4 0) :=
    disjoint_union_left.2
      ⟨disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
          disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩,
       disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
          disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩⟩
  have hdA1 : classDeg T.toGraph (T.pSet 0 ∪ T.pSet 1) (T.c6 d c L) = some 0 :=
    classDeg_union_left
      (T.classDeg_pSet_c6_zero ha hab_lt hb (d := d) (c := c) (m := L) (j := 0)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hk22_other _ (by omega) _ (by omega) (by omega))
        (hk22_other _ (by omega) _ (by omega) (by omega))
        (hk22_other _ (by omega) _ (by omega) (by omega)))
      (T.classDeg_pSet_c6_zero ha hab_lt hb (d := d) (c := c) (m := L) (j := 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hk22_other _ (by omega) _ (by omega) (by omega))
        (hk22_other _ (by omega) _ (by omega) (by omega))
        (hk22_other _ (by omega) _ (by omega) (by omega)))
  have hdB1 : classDeg T.toGraph (T.pSet 2 ∪ T.c4 0) (T.c6 d c L) = some 1 := by
    rw [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
    exact T.classDeg_triple_c6_one ha hab_lt (by omega) (by omega)
      fun u v hu hv _ ↦ hk22_other u (by omega) v (by omega) (by omega)
  obtain ⟨hs1, hπ1⟩ := T.finish_core_step1 ha hab_lt hb t L ht hc_def hd_def (by omega) (by omega)
    hc_ge hk22_other hintr_L h1_end hsL hπL hrem_eq hdisj1
    (subset_union_left.trans subset_union_left) hdA1 hdB1 (by decide)
  have h01_mem : T.pSet 0 ∪ T.pSet 1 ∈ colorPartition T.toGraph (1 + t + L + 1) := by
    rw [hπ1]; exact mem_insert_self _ _
  have hd0_01 : classDeg T.toGraph (T.pSet 0) (T.pSet 0 ∪ T.pSet 1) = some (0 + 1) :=
    classDeg_union_right hdisj01
      (by simpa [hintr0] using T.classDeg_pSet_self ha hab_lt (i := 0) (by omega))
      (T.classDeg_pSet_consec ha hab_lt (by omega) (by omega) (Or.inl rfl))
  have hd1_01 : classDeg T.toGraph (T.pSet 1) (T.pSet 0 ∪ T.pSet 1) = some (1 + 1) :=
    classDeg_union_right hdisj01
      (T.classDeg_pSet_consec ha hab_lt (by omega) (by omega) (Or.inr rfl))
      (by simpa [hintr1] using T.classDeg_pSet_self ha hab_lt (i := 1) (by omega))
  have hsp_zero_01 : ∀ s : Fin T.nS, T.sp s 0 = false ∧ T.sp s 1 = false := fun s ↦ by
    rcases ht with rfl | rfl
    · exfalso; have := s.2; omega
    · have hs_eq : s = ⟨0, by omega⟩ := Fin.ext (by have := s.2; simp; omega)
      rw [hs_eq]
      exact ⟨(h1_end _ rfl).2.2.2.2 0 (by omega) (by omega) (by omega) (by omega) (by omega),
        (h1_end _ rfl).2.2.2.2 1 (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  obtain ⟨hs2, hπ2⟩ := hs1.next h01_mem rfl hdisj01 hd0_01 hd1_01 (by decide)
    (fun X hX hXne ↦ by
      rw [hπ1, mem_insert, mem_insert] at hX
      rcases hX with rfl | rfl | hXb
      · exact absurd rfl hXne
      · -- `P_2 ∪ c4 0` has degree `1` into `P_0 ∪ P_1`!
        have g2 : classDeg T.toGraph (T.pSet 2) (T.pSet 0 ∪ T.pSet 1) = some (0 + 1) := by
          refine classDeg_union_right hdisj01 ?_
            (T.classDeg_pSet_consec ha hab_lt (by omega) (by omega) (Or.inr rfl))
          have h := T.classDeg_pSet_k22 ha hab_lt (i := 2) (j := 0)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          rwa [hk22_other _ (by omega) _ (by omega) (by omega), Bool.toNat_false, mul_zero] at h
        have gc4 : classDeg T.toGraph (T.c4 0) (T.pSet 0 ∪ T.pSet 1) = some (1 + 0) := by
          refine classDeg_union_right hdisj01 (T.classDeg_P0_c4_zero ha hab_lt hb).2 ?_
          have h1 := T.classDeg_pSet_k22 ha hab_lt (i := T.a) (j := 1)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          have h2 := T.classDeg_pSet_k22 ha hab_lt (i := T.b) (j := 1)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [hk22_other _ (by omega) _ (by omega) (by omega), Bool.toNat_false, mul_zero] at h1
          rw [hk22_other _ (by omega) _ (by omega) (by omega), Bool.toNat_false, mul_zero] at h2
          exact classDeg_union_left h1 h2
        have g2' : classDeg T.toGraph (T.pSet 2) (T.pSet 0 ∪ T.pSet 1) = some 1 := by simpa using g2
        have gc4' : classDeg T.toGraph (T.c4 0) (T.pSet 0 ∪ T.pSet 1) = some 1 := by
          simpa using gc4
        exact isBalancedWrt_of_classDeg_some (classDeg_union_left g2' gc4')
      · have z0 := T.classDeg_peelBase_pSet_zero ha hab_lt hb t L 0 ht (by omega) (by omega)
          (by omega) (by omega) (Or.inl (by omega))
          (fun i hi ↦ hk22_other i hi 0 (by omega) (by omega))
          (fun s ↦ (hsp_zero_01 s).1) X hXb
        have z1 := T.classDeg_peelBase_pSet_zero ha hab_lt hb t L 1 ht (by omega) (by omega)
          (by omega) (by omega) (Or.inl (by omega))
          (fun i hi ↦ hk22_other i hi 1 (by omega) (by omega))
          (fun s ↦ (hsp_zero_01 s).2) X hXb
        exact isBalancedWrt_of_classDeg_some (classDeg_union_right hdisj01 z0 z1))
  have h01_ne_2c4 : T.pSet 0 ∪ T.pSet 1 ≠ T.pSet 2 ∪ T.c4 0 := fun e ↦ by
    obtain ⟨w, hw⟩ := T.pSet_nonempty (m := 0) (by omega)
    exact disjoint_left.1 hdisj1 (mem_union_left _ hw) (e ▸ mem_union_left _ hw)
  have h01_not : T.pSet 0 ∪ T.pSet 1 ∉ T.peelBase t L :=
    T.not_mem_peelBase_of_pSet_zero_subset hab_lt hb t L ht (by omega) (by omega) (by omega)
      subset_union_left
  rw [hπ1, erase_insert (by simp [h01_ne_2c4, h01_not])] at hπ2
  have h2c4_mem : T.pSet 2 ∪ T.c4 0 ∈ colorPartition T.toGraph (1 + t + L + 1 + 1) := by
    rw [hπ2]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
  have hd2_0 : classDeg T.toGraph (T.pSet 2) (T.pSet 0) = some 0 := by
    have h := T.classDeg_pSet_k22 ha hab_lt (i := 2) (j := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rwa [hk22_other _ (by omega) _ (by omega) (by omega), Bool.toNat_false, mul_zero] at h
  have hdc4_0 : classDeg T.toGraph (T.c4 0) (T.pSet 0) = some 1 :=
    (T.classDeg_P0_c4_zero ha hab_lt hb).2
  obtain ⟨hs3, hπ3⟩ := hs2.next h2c4_mem rfl hdisj2c4 hd2_0 hdc4_0 (by decide)
    (fun X hX hXne ↦ by
      rw [hπ2, mem_insert, mem_insert, mem_insert] at hX
      rcases hX with rfl | rfl | rfl | hXb
      · exact isBalancedWrt_of_classDeg_some (T.classDeg_pSet_self ha hab_lt (by omega))
      · exact T.isBalancedWrt_pSet_of_pos ha hab_lt le_rfl (by omega) (by omega)
      · exact absurd rfl hXne
      · exact isBalancedWrt_of_classDeg_some
          (T.classDeg_peelBase_pSet_zero ha hab_lt hb t L 0 ht (by omega) (by omega) (by omega)
            (by omega) (Or.inl (by omega))
            (fun i hi ↦ hk22_other i hi 0 (by omega) (by omega))
            (fun s ↦ (hsp_zero_01 s).1) X hXb))
  have h2c4_ne0 : T.pSet 2 ∪ T.c4 0 ≠ T.pSet 0 := fun e ↦ by
    obtain ⟨w, hw⟩ := T.pSet_nonempty (m := 0) (by omega)
    exact disjoint_left.1 hdisj1 (mem_union_left _ hw) (e.symm ▸ hw)
  have h2c4_ne1 : T.pSet 2 ∪ T.c4 0 ≠ T.pSet 1 := fun e ↦ by
    obtain ⟨w, hw⟩ := T.pSet_nonempty (m := 1) (by omega)
    exact disjoint_left.1 hdisj1 (mem_union_right _ hw) (e.symm ▸ hw)
  have h2c4_not : T.pSet 2 ∪ T.c4 0 ∉ T.peelBase t L :=
    T.not_mem_peelBase_of_pSet_subset hab_lt hb t L 2 ht (by omega) (by omega) (by omega)
      (by omega) (Or.inl (by omega)) subset_union_left
  rw [hπ2, erase_insert_of_ne h2c4_ne0.symm, erase_insert_of_ne h2c4_ne1.symm,
    erase_insert h2c4_not] at hπ3
  have hlp_eq : min T.ell (d - 1) = L + 1 := by omega
  refine T.finish_core_dispatch ha hab_lt hb (by omega) t _ ht (by omega) htS hc_def hd_def
    hk22_other h1_end (by omega) (by congr 1; omega) (by congr 1; omega) hs3 hπ3 ?_
  simp only [LRTemplate.c6FwdPart_eq_union, LRTemplate.peelBase]
  rw [← hc_def, ← hd_def, T.singSet_if_empty_of_nS_eq ht htS, empty_union, Nat.sub_zero,
    Nat.add_zero, hlp_eq, show d - (L + 1) = 3 by omega, hell_eq, Icc_self, image_singleton,
    Nat.sub_self]
  ext X
  simp only [mem_insert, mem_union, mem_image, mem_filter, mem_range, mem_Iic, mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl | ⟨k, hk, rfl⟩ | hM)
    · exact Or.inl (Or.inl (Or.inl ⟨2, ⟨by omega, Or.inl (by omega)⟩, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inl (Or.inl (Or.inl ⟨0, ⟨by omega, Or.inl (by omega)⟩, rfl⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨1, ⟨by omega, Or.inl (by omega)⟩, rfl⟩))
    · exact Or.inl (Or.inr ⟨k, by omega, rfl⟩)
    · exact Or.inr hM
  · rintro (((⟨i, ⟨hi, hcond⟩, rfl⟩ | rfl) | ⟨k, hk, rfl⟩) | hM)
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, by omega, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hM))))

/-- **Core Ending 3** (`d = L + 2`, `ℓ = L + 2`, `b = a + 1`): covers `evenLR23_4`, `oddLR23_4`
(`k ≥ 1`), `table1Col1`, and `table1Col2` (`n ≥ 1`). -/
theorem LRTemplate.finish_core3 (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.b = T.a + 1)
    (hb : T.b < T.nP) (t L : ℕ) (ht : t = 0 ∨ t = 1) (htS : T.nS = t)
    (hd_eq : T.a - T.ell - t = L + 2) (hell_eq : T.ell = L + 2)
    (hintra : T.intr T.a = false) (hintrb : T.intr T.b = false)
    (hk22_other : ∀ i < T.nP, ∀ j < T.nP,
      ¬ (t = 1 ∧ ((i = T.a - T.ell - 1 ∧ j = T.nP - 1) ∨
        (i = T.nP - 1 ∧ j = T.a - T.ell - 1))) → T.k22 i j = false)
    (hintr_L : (t = 0 ∧ L = 0 ∧ T.intr (T.a - T.ell - 1) = false ∧
        T.intr (T.a - T.ell) = false ∧ T.intr (T.nP - 1) = true) ∨
      ((t = 1 ∨ 1 ≤ L) ∧ T.intr (T.a - T.ell - t - 1 - L) = T.intr (T.a - T.ell + L) ∧
        T.intr (T.nP - 1 - L) = T.intr (T.a - T.ell + L)))
    (h1_end : ∀ (s0 : Fin T.nS), t = 1 →
      T.intr (T.a - T.ell) = T.intr (T.nP - 1) ∧
      T.sp s0 (T.a - T.ell - 2) = T.sp s0 (T.a - T.ell) ∧
      T.sp s0 (T.nP - 1) = !T.sp s0 (T.a - T.ell) ∧
      T.k22 (T.a - T.ell - 1) (T.nP - 1) = T.sp s0 (T.a - T.ell) ∧
      (∀ i < T.nP, i ≠ T.a - T.ell - 2 → i ≠ T.a - T.ell - 1 → i ≠ T.a - T.ell →
        i ≠ T.nP - 1 → T.sp s0 i = false))
    (hsL : CRStepState T.toGraph (1 + t + L) (T.c6 (T.a - T.ell - t) (T.a - T.ell) L)
      (T.remSet t (L + 1)))
    (hπL : colorPartition T.toGraph (1 + t + L) = T.peelPart t L) :
    IsLongRefinement T.toGraph := by
  have hab_lt : T.a < T.b := by omega
  obtain ⟨c, d, hc_def, hd_def, hbl, hc_ge⟩ := T.finish_core_setup ha hab_lt hb t L (by omega)
  rw [← hc_def, ← hd_def] at hsL
  have hrem_eq : T.remSet t (L + 1) = T.c4 0 ∪ (T.pSet 0 ∪ T.c4 1) := by
    ext x
    simp only [LRTemplate.remSet, LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero, mem_union,
      mem_biUnion, mem_filter, mem_range]
    constructor
    · rintro ⟨i, ⟨hi, hcond⟩, hxi⟩
      have : i = 0 ∨ i = T.a - 1 ∨ i = T.a ∨ i = T.b ∨ i = T.b + 1 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl hxi)
      · exact Or.inr (Or.inr (Or.inl hxi))
      · exact Or.inl (Or.inl hxi)
      · exact Or.inl (Or.inr hxi)
      · exact Or.inr (Or.inr (Or.inr hxi))
    · rintro ((hx | hx) | hx | hx | hx)
      · exact ⟨T.a, ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩, hx⟩
      · exact ⟨T.b, ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩, hx⟩
      · exact ⟨0, ⟨by omega, Or.inl (by omega)⟩, hx⟩
      · exact ⟨T.a - 1, ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩, hx⟩
      · exact ⟨T.b + 1, ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩, hx⟩
  have hdisj_c40 : Disjoint (T.pSet T.a) (T.pSet T.b) := T.pSet_disjoint (by omega)
  have hdisj1 : Disjoint (T.c4 0) (T.pSet 0 ∪ T.c4 1) :=
    disjoint_union_left.2
      ⟨disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
          disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩,
       disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
          disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩⟩
  have hdA1 : classDeg T.toGraph (T.c4 0) (T.c6 d c L) = some 0 :=
    classDeg_union_left
      (T.classDeg_pSet_c6_zero ha hab_lt hb (d := d) (c := c) (m := L) (j := T.a)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hk22_other _ (by omega) _ (by omega) (by omega))
        (hk22_other _ (by omega) _ (by omega) (by omega))
        (hk22_other _ (by omega) _ (by omega) (by omega)))
      (T.classDeg_pSet_c6_zero ha hab_lt hb (d := d) (c := c) (m := L) (j := T.b)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hk22_other _ (by omega) _ (by omega) (by omega))
        (hk22_other _ (by omega) _ (by omega) (by omega))
        (hk22_other _ (by omega) _ (by omega) (by omega)))
  have hdB1 : classDeg T.toGraph (T.pSet 0 ∪ T.c4 1) (T.c6 d c L) = some 1 := by
    rw [LRTemplate.c4_eq_union]
    exact T.classDeg_triple_c6_one ha hab_lt (by omega) (by omega)
      fun u v hu hv _ ↦ hk22_other u (by omega) v (by omega) (by omega)
  obtain ⟨hs1, hπ1⟩ := T.finish_core_step1 ha hab_lt hb t L ht hc_def hd_def (by omega) (by omega)
    hc_ge hk22_other hintr_L h1_end hsL hπL hrem_eq hdisj1
    (subset_union_left.trans subset_union_right) hdA1 hdB1 (by decide)
  have hB1_mem : T.pSet 0 ∪ T.c4 1 ∈ colorPartition T.toGraph (1 + t + L + 1) := by
    rw [hπ1]; exact mem_insert_of_mem (mem_insert_self _ _)
  have hdA2 : classDeg T.toGraph (T.pSet 0) (T.c4 0) = some 2 :=
    (T.classDeg_P0_c4_zero ha hab_lt hb).1
  have hdB2 : classDeg T.toGraph (T.c4 1) (T.c4 0) = some 1 := by
    have ga : classDeg T.toGraph (T.pSet (T.a - 1)) (T.c4 0) = some (1 + 0) := by
      refine classDeg_union_right hdisj_c40
        (T.classDeg_pSet_consec ha hab_lt (by omega) (by omega) (Or.inl (by omega))) ?_
      have h := T.classDeg_pSet_k22 ha hab_lt (i := T.a - 1) (j := T.b)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rwa [hk22_other _ (by omega) _ (by omega) (by omega), Bool.toNat_false, mul_zero] at h
    have gb : classDeg T.toGraph (T.pSet (T.b + 1)) (T.c4 0) = some (0 + 1) := by
      refine classDeg_union_right hdisj_c40 ?_
        (T.classDeg_pSet_consec ha hab_lt (by omega) (by omega) (Or.inr rfl))
      have h := T.classDeg_pSet_k22 ha hab_lt (i := T.b + 1) (j := T.a)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rwa [hk22_other _ (by omega) _ (by omega) (by omega), Bool.toNat_false, mul_zero] at h
    have ga' : classDeg T.toGraph (T.pSet (T.a - 1)) (T.c4 0) = some 1 := by simpa using ga
    have gb' : classDeg T.toGraph (T.pSet (T.b + 1)) (T.c4 0) = some 1 := by simpa using gb
    exact classDeg_union_left ga' gb'
  have hdisj2 : Disjoint (T.pSet 0) (T.c4 1) :=
    disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
  have hsp_zero_ab : ∀ s : Fin T.nS, T.sp s T.a = false ∧ T.sp s T.b = false := fun s ↦ by
    rcases ht with rfl | rfl
    · exfalso; have := s.2; omega
    · have hs_eq : s = ⟨0, by omega⟩ := Fin.ext (by have := s.2; simp; omega)
      rw [hs_eq]
      exact ⟨(h1_end _ rfl).2.2.2.2 T.a (by omega) (by omega) (by omega) (by omega) (by omega),
        (h1_end _ rfl).2.2.2.2 T.b (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  obtain ⟨hs2, hπ2⟩ := hs1.next hB1_mem rfl hdisj2 hdA2 hdB2 (by decide) (fun X hX hXne ↦ by
    rw [hπ1, mem_insert, mem_insert] at hX
    rcases hX with rfl | rfl | hXb
    · -- `c4 0 = P_a ∪ P_b` (`b = a + 1`, `intr a = intr b = false`) has self-degree `1`
      have ga : classDeg T.toGraph (T.pSet T.a) (T.c4 0) = some (0 + 1) :=
        classDeg_union_right hdisj_c40
          (by simpa [hintra] using T.classDeg_pSet_self ha hab_lt (i := T.a) (by omega))
          (T.classDeg_pSet_consec ha hab_lt (by omega) (by omega) (Or.inl hab.symm))
      have gb : classDeg T.toGraph (T.pSet T.b) (T.c4 0) = some (1 + 0) :=
        classDeg_union_right hdisj_c40
          (T.classDeg_pSet_consec ha hab_lt (by omega) (by omega) (Or.inr hab.symm))
          (by simpa [hintrb] using T.classDeg_pSet_self ha hab_lt (i := T.b) (by omega))
      have ga' : classDeg T.toGraph (T.pSet T.a) (T.c4 0) = some 1 := by simpa using ga
      have gb' : classDeg T.toGraph (T.pSet T.b) (T.c4 0) = some 1 := by simpa using gb
      exact isBalancedWrt_of_classDeg_some (classDeg_union_left ga' gb')
    · exact absurd rfl hXne
    · have za := T.classDeg_peelBase_pSet_zero ha hab_lt hb t L T.a ht (by omega) (by omega)
        (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩)
        (fun i hi ↦ hk22_other i hi T.a (by omega) (by omega))
        (fun s ↦ (hsp_zero_ab s).1) X hXb
      have zb := T.classDeg_peelBase_pSet_zero ha hab_lt hb t L T.b ht (by omega) (by omega)
        (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩)
        (fun i hi ↦ hk22_other i hi T.b (by omega) (by omega))
        (fun s ↦ (hsp_zero_ab s).2) X hXb
      exact isBalancedWrt_of_classDeg_some (classDeg_union_right hdisj_c40 za zb))
  have hc40_ne : T.c4 0 ≠ T.pSet 0 ∪ T.c4 1 := fun e ↦ by
    obtain ⟨w, hw⟩ := T.pSet_nonempty (m := T.a) (by omega)
    exact disjoint_left.1 hdisj1 (mem_union_left _ hw) (e ▸ mem_union_left _ hw)
  have hB1_not : T.pSet 0 ∪ T.c4 1 ∉ T.peelBase t L :=
    T.not_mem_peelBase_of_pSet_zero_subset hab_lt hb t L ht (by omega) (by omega) (by omega)
      subset_union_left
  rw [hπ1, erase_insert_of_ne hc40_ne, erase_insert hB1_not] at hπ2
  have hlp_eq : min T.ell (d - 1) = L + 1 := by omega
  refine T.finish_core_dispatch ha hab_lt hb (by omega) t _ ht (by omega) htS hc_def hd_def
    hk22_other h1_end (by omega) (by congr 1; omega) (by congr 1; omega) hs2 hπ2 ?_
  simp only [LRTemplate.c6FwdPart_eq_union, LRTemplate.peelBase]
  rw [← hc_def, ← hd_def, T.singSet_if_empty_of_nS_eq ht htS, empty_union, Nat.sub_zero,
    Nat.add_zero, hlp_eq, show d - (L + 1) = 1 by omega, hell_eq]
  ext X
  simp only [mem_insert, mem_union, mem_image, mem_filter, mem_range, mem_Icc, mem_Iic]
  constructor
  · rintro (rfl | rfl | rfl | ⟨k, hk, rfl⟩ | hM)
    · exact Or.inl (Or.inl (Or.inl ⟨0, ⟨by omega, Or.inl (by omega)⟩, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨L + 1, ⟨le_rfl, by omega⟩, by congr 1; omega⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨L + 2, ⟨by omega, le_rfl⟩, by simp⟩))
    · exact Or.inl (Or.inr ⟨k, by omega, rfl⟩)
    · exact Or.inr hM
  · rintro (((⟨i, ⟨hi, hcond⟩, rfl⟩ | ⟨i, ⟨hi1, hi2⟩, rfl⟩) | ⟨k, hk, rfl⟩) | hM)
    · have : i = 0 := by omega
      subst this; exact Or.inl rfl
    · have : i = L + 1 ∨ i = L + 2 := by omega
      rcases this with rfl | rfl
      · exact Or.inr (Or.inl (by congr 1; omega))
      · exact Or.inr (Or.inr (Or.inl (by simp)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, by omega, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hM)))

end Papers.arxiv_2510_20802
