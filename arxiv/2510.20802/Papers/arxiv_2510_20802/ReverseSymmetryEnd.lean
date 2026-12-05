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


public import Papers.arxiv_2510_20802.ReverseSymmetry
import Mathlib.Data.Finset.Interval

/-!
# Reverse-Engineering Long-Refinement Graphs: End of the First Symmetry

This module formalizes **Lemma 4.9** (`lem:first-symmetry-end`, `main.tex:727-736`) and
**Lemma 4.10** (`lem:end-neighbours`, `main.tex:750-758`) of Sandra Kiefer and T. Devini de Mel,
*A Classification of Long-Refinement Graphs for Colour Refinement* (`arXiv:2510.20802`), in
canonical `LRTemplate` coordinates under standard Lean axioms, establishing both the standard
`t ∈ {0, 1}` branches (`StandardEndData`) and the exceptional `c = 0, b = a + 2, n_P = 2a + 3`
branch (`ExceptionalEndData`).
-/

public section

namespace Papers.arxiv_2510_20802

open Finset PaperLib

/-- Outcome of **Lemma 4.9** (`lem:first-symmetry-end`, `main.tex:727-736`) and **Lemma 4.10**
(`lem:end-neighbours`, `main.tex:750-758`) in canonical `LRTemplate` coordinates (`t ∈ {0, 1}`
when `c = a - ℓ ≥ 1`). -/
structure StandardEndData (T : LRTemplate) (hT : ValidLRTemplate T) where
  /-- Case bit `t ∈ {0, 1}`. -/
  t : ℕ
  /-- `t = 0 ∨ t = 1`. -/
  ht : t = 0 ∨ t = 1
  /-- Index `c := a - ℓ` (`1 ≤ c`, and `2 ≤ c` when `t = 1`). -/
  c : ℕ
  /-- `c = T.a - T.ell`. -/
  hc_eq : c = T.a - T.ell
  /-- Index `d := c - t ≥ 1` (`P_d` is `T.pSet (d - 1)`). -/
  d : ℕ
  /-- `d = c - t`. -/
  hd_eq : d = c - t
  /-- `1 ≤ d`. -/
  hd_pos : 1 ≤ d
  /-- Quadruple threshold round `q := p - ℓ - 1 - t`. -/
  q : ℕ
  /-- `q = pairRound hT.isLR - T.ell - 1 - t`. -/
  hq_eq : q = pairRound hT.isLR - T.ell - 1 - t
  /-- `2 ≤ q`. -/
  hq_ge2 : 2 ≤ q
  /-- For `t = 1`, the distinguished singleton `s_q : Fin T.nS` in `C_q = P_{c-1} ∪ S_{s_q}`
  (`none` when `t = 0`). -/
  singQ : Option (Fin T.nS)
  /-- `singQ.isSome ↔ t = 1`. -/
  hsingQ : (t = 0 → singQ = none) ∧ (t = 1 → ∃ s, singQ = some s)
  /-- When `t = 0`: exact end-split equations (`k22 (c-1) (nP-1) = intr c`,
  `intr (nP-1) = !intr c`, and `IsSplitPair` at `q = p - ℓ - 1`). -/
  ht0_spec : t = 0 →
    IsSplitPair T.toGraph (pairRound hT.isLR - T.ell - 1) (T.pSet (c - 1)) (T.c4 T.ell) ∧
    T.k22 (c - 1) (T.nP - 1) = T.intr c ∧
    T.intr (T.nP - 1) = !T.intr c
  /-- When `t = 1` (`singQ = some s`): exact end-split equations (Layouts 1A and 1B) and
  Lemma 4.10 (`lem:end-neighbours`). -/
  ht1_spec : ∀ s, singQ = some s →
    t = 1 ∧
    IsSplitPair T.toGraph (pairRound hT.isLR - T.ell - 1) (T.pSet (c - 1)) (T.singSet s) ∧
    IsSplitPair T.toGraph q (T.pSet (d - 1)) (T.c4 T.ell) ∧
    colorPartition T.toGraph q =
      (univ.erase s).image T.singSet ∪ (Iic T.ell).image T.c4 ∪
        ((range T.nP).filter (fun i ↦ i < c - 1 ∨ (T.a < i ∧ i < T.b))).image T.pSet ∪
        {T.pSet (c - 1) ∪ T.singSet s} ∧
    T.k22 (c - 1) (T.nP - 1) = T.sp s c ∧
    T.sp s (T.nP - 1) = !T.sp s c ∧
    T.sp s (d - 1) = T.sp s c ∧
    T.intr c = T.intr (T.nP - 1) ∧
    classDeg T.toGraph (T.c6 d c 0) (T.pSet (c - 1) ∪ T.singSet s) =
      some (1 + (T.sp s c).toNat) ∧
    classDeg T.toGraph (T.pSet (c - 1) ∪ T.singSet s) (T.c6 d c 0) =
      some (2 * (1 + (T.sp s c).toNat)) ∧
    (∀ C ∈ colorPartition T.toGraph (q - 1),
      C ≠ T.pSet (c - 1) ∪ T.singSet s → C ≠ T.c6 d c 0 →
      (classDeg T.toGraph (T.pSet (c - 1) ∪ T.singSet s) C = some 0 ∧
        classDeg T.toGraph C (T.pSet (c - 1) ∪ T.singSet s) = some 0) ∨
      (classDeg T.toGraph (T.pSet (c - 1) ∪ T.singSet s) C = some C.card ∧
        classDeg T.toGraph C (T.pSet (c - 1) ∪ T.singSet s) = some 3))
  /-- Split pair at `q` is `{P_{d-1}, P_c ∪ P_{nP-1}}` and `C_{q-1} = P_{d-1} ∪ P_c ∪ P_{nP-1}`. -/
  split_q : IsSplitPair T.toGraph q (T.pSet (d - 1)) (T.c4 T.ell)
  /-- Exact partition `π^{q(t) - 1}` of Lemma 4.9 (`main.tex:730-735`). -/
  partition_q_pred :
    colorPartition T.toGraph (q - 1) =
      ((univ.filter (fun s : Fin T.nS ↦ singQ ≠ some s)).image T.singSet) ∪
      ((range T.ell).image T.c4) ∪
      {T.c6 d c 0} ∪
      (((range T.nP).filter (fun i ↦ i + 1 < d ∨ (T.a < i ∧ i < T.b))).image T.pSet) ∪
      (match singQ with | none => ∅ | some s => {T.pSet (c - 1) ∪ T.singSet s})

/-- Exceptional `c = 0` (`a = ℓ ≥ 2, b = a + 2, nP = 2a + 3`) outcome in Lemma 4.9, where
`C_{p - ℓ - 1} = P_0 ∪ P_{nP - 1}` splits by `{P_a ∪ P_b, P_{a + 1}}` and
`C_{p - ℓ - 2} = P_a ∪ P_{a + 1} ∪ P_b`. -/
structure ExceptionalEndData (T : LRTemplate) (hT : ValidLRTemplate T) : Prop where
  /-- `T.ell = T.a`. -/
  hell_eq : T.ell = T.a
  /-- `T.b = T.a + 2`. -/
  hb_eq : T.b = T.a + 2
  /-- `T.nP = 2 * T.a + 3`. -/
  hnP_eq : T.nP = 2 * T.a + 3
  /-- Split pair at `p - ℓ - 1` is `{P_a ∪ P_b, P_{a+1}}`. -/
  split_end : IsSplitPair T.toGraph (pairRound hT.isLR - T.ell - 1) (T.c4 0) (T.pSet (T.a + 1))
  /-- Exact `K_{2,2}` equations forcing the `±2` degree difference on `P_0 ∪ P_{nP - 1}`. -/
  hk22_end : T.k22 (T.nP - 1) T.a = T.k22 0 (T.a + 1) ∧
    T.k22 (T.nP - 1) T.b = T.k22 0 (T.a + 1) ∧
    T.k22 (T.a + 1) (T.nP - 1) = !T.k22 0 (T.a + 1)
  /-- Exact partition `π^{p - ℓ - 2}`. -/
  partition_end :
    colorPartition T.toGraph (pairRound hT.isLR - T.ell - 2) =
      univ.image T.singSet ∪ (Icc 1 T.ell).image T.c4 ∪ {T.c4 0 ∪ T.pSet (T.a + 1)}

/-- **Lemma 4.9** (`lem:first-symmetry-end`, `main.tex:727-736`) and **Lemma 4.10**
(`lem:end-neighbours`, `main.tex:750-758`) in canonical `LRTemplate` coordinates: always
`T.ell ≤ T.a` (`T.l42 = T.ell`), with `Nonempty (StandardEndData T hT)` whenever `T.ell < T.a`
(automatically when `T.b = T.a + 1`), and `ExceptionalEndData T hT` when `T.ell = T.a`. -/
theorem ValidLRTemplate.first_symmetry_end {T : LRTemplate} (hT : ValidLRTemplate T) :
    T.ell ≤ T.a ∧ T.l42 = T.ell ∧
    (Nonempty (StandardEndData T hT) ∨ ExceptionalEndData T hT) := by
  obtain ⟨hfs, hcross⟩ := hT.first_symmetry
  obtain ⟨hfn1, _⟩ := hT.first_symmetry_neighbours
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt; have hbd := hT.hb_dist
  have hcard_c4 : ∀ i ≤ T.l42, (T.c4 i).card = 4 := fun i hi ↦ by
    have : T.l42 ≤ T.ell ∧ T.l42 ≤ T.a := ⟨min_le_left _ _, min_le_right _ _⟩
    simp only [LRTemplate.c4_eq_union, LRTemplate.ell_eq_sub] at *
    rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
      T.card_pSet (by omega), T.card_pSet (by omega)]
  -- Helper: compute the difference of degrees of `P (a - l42)` and `P (b + l42)` into `C4 i`.
  have hdeg_into_c4 : ∀ i < T.l42,
      (i + 1 = T.l42 →
        classDeg T.toGraph (T.pSet (T.a - T.l42)) (T.c4 i) =
          some (1 + 2 * (T.k22 (T.a - i) (T.b + T.l42)).toNat) ∧
        classDeg T.toGraph (T.pSet (T.b + T.l42)) (T.c4 i) =
          some (1 + 2 * (T.k22 (T.a - i) (T.b + T.l42)).toNat)) ∧
      (i + 1 < T.l42 → ¬ (i = 0 ∧ T.a = T.l42) →
        classDeg T.toGraph (T.pSet (T.a - T.l42)) (T.c4 i) =
          some (4 * (T.k22 (T.a - T.l42) (T.a - i)).toNat) ∧
        classDeg T.toGraph (T.pSet (T.b + T.l42)) (T.c4 i) =
          some (4 * (T.k22 (T.b + T.l42) (T.a - i)).toNat)) := by
    intro i hi
    have : T.l42 ≤ T.ell ∧ T.l42 ≤ T.a := ⟨min_le_left _ _, min_le_right _ _⟩
    simp only [LRTemplate.ell_eq_sub] at this
    have hdi : Disjoint (T.pSet (T.a - i)) (T.pSet (T.b + i)) := T.pSet_disjoint (by omega)
    refine ⟨fun heq ↦ ?_, fun hlt hnot ↦ ?_⟩
    · have hk := hcross i hi
      refine ⟨?_, ?_⟩
      · rw [show T.b + T.l42 = T.b + i + 1 by omega, hk]
        exact classDeg_union_right hdi
          (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl (by omega)))
          (by
            have htmp := T.classDeg_pSet_k22 ha2 hab (i := T.a - T.l42) (j := T.b + i)
              (by omega) (by omega) (by omega) (by omega) (by omega)
            simpa [show T.a - T.l42 = T.a - i - 1 by omega] using htmp)
      · rw [add_comm 1, T.k22_symm (T.a - i)]
        exact classDeg_union_right hdi
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
          (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr (by omega)))
    · have hps := (hfn1 i hi).2.2.2.2.2.2.1
      have hka := hps (T.a - T.l42) (by omega) (by omega) (by omega) (by omega)
      have hkb := hps (T.b + T.l42) (by omega) (by omega) (by omega) (by omega)
      refine ⟨?_, ?_⟩
      · rw [show 4 * (T.k22 (T.a - T.l42) (T.a - i)).toNat =
          2 * (T.k22 (T.a - T.l42) (T.a - i)).toNat +
          2 * (T.k22 (T.a - T.l42) (T.b + i)).toNat by rw [hka]; omega]
        exact classDeg_union_right hdi
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
      · rw [show 4 * (T.k22 (T.b + T.l42) (T.a - i)).toNat =
          2 * (T.k22 (T.b + T.l42) (T.a - i)).toNat +
          2 * (T.k22 (T.b + T.l42) (T.b + i)).toNat by rw [hkb]; omega]
        exact classDeg_union_right hdi
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
  -- Step 1: Prove `T.ell ≤ T.a` (and if `T.ell = T.a`, construct `ExceptionalEndData T hT`).
  have hnot_lt : T.ell ≤ T.a := by
    by_contra hgt
    have hl_eq : T.l42 = T.a := min_eq_right (by simp only [LRTemplate.ell_eq_sub] at hgt; omega)
    have hbl : T.b + T.l42 + 1 < T.nP := by simp only [LRTemplate.ell_eq_sub] at hgt; omega
    obtain ⟨hge2, hsp_next, ⟨hr_lt, hCr⟩, hπr⟩ := hfs T.l42 le_rfl
    have hr_pos : 0 < pairRound hT.isLR - T.l42 - 1 := by omega
    have hsp_next' : IsSplitPair T.toGraph ((pairRound hT.isLR - T.l42 - 1) + 1)
        (T.pSet 0) (T.pSet (T.b + T.l42)) := by
      convert hsp_next using 2 <;> omega
    have h0_mem : T.c4 0 ∈ colorPartition T.toGraph (pairRound hT.isLR - T.l42 - 1) := by
      rw [hπr]; exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨0, mem_Iic.2 (by omega),
        rfl⟩))
    have hp_mem : T.pSet (T.b + T.l42 + 1) ∈
        colorPartition T.toGraph (pairRound hT.isLR - T.l42 - 1) := by
      rw [hπr]; exact mem_union_right _ (mem_image.2
        ⟨T.b + T.l42 + 1, mem_filter.2 ⟨mem_range.2 hbl, by omega⟩, rfl⟩)
    have d0a : classDeg T.toGraph (T.pSet 0) (T.c4 0) = some 2 :=
      (T.classDeg_P0_c4_zero ha2 hab hb).1
    have d0b : classDeg T.toGraph (T.pSet (T.b + T.l42)) (T.c4 0) =
        some (4 * (T.k22 (T.b + T.l42) T.a).toNat) := by
      have hkb := (hfn1 0 (by omega)).2.2.2.2.2.2.1 (T.b + T.l42) (by omega)
        (by omega) (by omega) (by omega)
      rw [Nat.sub_zero, Nat.add_zero] at hkb
      rw [show 4 * (T.k22 (T.b + T.l42) T.a).toNat =
        2 * (T.k22 (T.b + T.l42) T.a).toNat + 2 * (T.k22 (T.b +
          T.l42) T.b).toNat by rw [hkb]; omega]
      exact classDeg_union_right (T.pSet_disjoint (by omega))
        (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
        (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
    have dpa : classDeg T.toGraph (T.pSet 0) (T.pSet (T.b + T.l42 + 1)) =
        some (2 * (T.k22 0 (T.b + T.l42 + 1)).toNat) :=
      T.classDeg_pSet_k22 ha2 hab (by omega) hbl (by omega) (by omega) (by omega)
    have dpb : classDeg T.toGraph (T.pSet (T.b + T.l42)) (T.pSet (T.b + T.l42 + 1)) = some 1 :=
      T.classDeg_pSet_consec ha2 hab (by omega) hbl (Or.inl rfl)
    have hsr : T.pSet 0 ⊆ splitClass hT.isLR _ hr_lt ∧
        T.pSet (T.b + T.l42) ⊆ splitClass hT.isLR _ hr_lt := by
      rw [hCr]; simp only [LRTemplate.c4_eq_union]; rw [show T.a - T.l42 = 0 by omega]
      exact ⟨subset_union_left, subset_union_right⟩
    have hu1 := isUnbalancedWrt_of_subsets hsr.1 hsr.2 d0a d0b (by omega)
    have hu2 := isUnbalancedWrt_of_subsets hsr.1 hsr.2 dpa dpb (by omega)
    have hne : T.c4 0 ≠ T.pSet (T.b + T.l42 + 1) := fun e ↦ by
      have hc := congrArg Finset.card e
      rw [hcard_c4 0 (by omega), T.card_pSet hbl] at hc; omega
    have hsp := (isSplitPair_of_two_unbalanced hT.isLR hr_pos hr_lt h0_mem hp_mem hne hu1 hu2).1
    have heod := (equal_opposite_deg_diff hT.isLR hr_pos hr_lt hsp hsp_next' d0a dpa d0b dpb).1
    cases h1 : T.k22 (T.b + T.l42) T.a <;> cases h2 : T.k22 0 (T.b + T.l42 + 1) <;>
      simp [h1, h2] at heod
  have hl_eq : T.l42 = T.ell := min_eq_left hnot_lt
  refine ⟨hnot_lt, hl_eq, ?_⟩
  have hbl_end : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨hge2_end, hsp_cl, ⟨hr_lt, hCr⟩, hπr⟩ := hfs T.ell (hl_eq ▸ le_rfl)
  have hr_pos : 0 < pairRound hT.isLR - T.ell - 1 := by omega
  have hr_add : (pairRound hT.isLR - T.ell - 1) + 1 = pairRound hT.isLR - T.ell := by omega
  have hsp_cl' : IsSplitPair T.toGraph ((pairRound hT.isLR - T.ell - 1) + 1)
      (T.pSet (T.a - T.ell)) (T.pSet (T.nP - 1)) := by
    rw [hr_add, ← hbl_end]; exact hsp_cl
  have hsr : T.pSet (T.a - T.ell) ⊆ splitClass hT.isLR _ hr_lt ∧
      T.pSet (T.nP - 1) ⊆ splitClass hT.isLR _ hr_lt := by
    rw [hCr]; simp only [LRTemplate.c4_eq_union]; rw [hbl_end]; exact ⟨subset_union_left,
      subset_union_right⟩
  -- Helper: degree of `P (a - ell)` and `P (nP - 1)` into `c4 ell` itself.
  have hself_end : ∃ m : ℕ,
      classDeg T.toGraph (T.pSet (T.a - T.ell)) (T.c4 T.ell) =
        some ((T.intr (T.a - T.ell)).toNat + m) ∧
      classDeg T.toGraph (T.pSet (T.nP - 1)) (T.c4 T.ell) =
        some ((T.intr (T.nP - 1)).toNat + m) := by
    simp only [LRTemplate.c4_eq_union]; rw [hbl_end]
    have hdisj : Disjoint (T.pSet (T.a - T.ell)) (T.pSet (T.nP - 1)) := T.pSet_disjoint (by omega)
    by_cases hcon : T.a - T.ell + 1 = T.nP - 1
    · exact ⟨1, classDeg_union_right hdisj (T.classDeg_pSet_self ha2 hab (by omega))
          (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl hcon)),
        by rw [add_comm]
           exact classDeg_union_right hdisj
             (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr hcon))
             (T.classDeg_pSet_self ha2 hab (by omega))⟩
    · refine ⟨2 * (T.k22 (T.a - T.ell) (T.nP - 1)).toNat,
        classDeg_union_right hdisj (T.classDeg_pSet_self ha2 hab (by omega))
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega)
            (by simp only [LRTemplate.ell_eq_sub] at *; omega) (by omega)),
        by rw [add_comm, T.k22_symm]
           exact classDeg_union_right hdisj
             (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega)
               (by omega) (by simp only [LRTemplate.ell_eq_sub] at *; omega))
             (T.classDeg_pSet_self ha2 hab (by omega))⟩
  -- Case A: `T.ell = T.a` (exceptional branch `c = 0, b = a + 2, nP = 2a + 3`).
  by_cases heq_la : T.ell = T.a
  · right
    have hca : T.a - T.ell = 0 := by omega
    have h0_mem : T.c4 0 ∈ colorPartition T.toGraph (pairRound hT.isLR - T.ell - 1) := by
      rw [hπr]; exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨0, mem_Iic.2 (by omega),
        rfl⟩))
    have d0a : classDeg T.toGraph (T.pSet (T.a - T.ell)) (T.c4 0) = some 2 :=
      hca ▸ (T.classDeg_P0_c4_zero ha2 hab hb).1
    have hkb0 : T.k22 (T.nP - 1) T.a = T.k22 (T.nP - 1) T.b := by
      have h := (hfn1 0 (by omega)).2.2.2.2.2.2.1 (T.nP - 1) (by omega)
        (by simp only [LRTemplate.ell_eq_sub] at heq_la; omega) (by omega)
        (by simp only [LRTemplate.ell_eq_sub] at heq_la; omega)
      simpa using h
    have d0b : classDeg T.toGraph (T.pSet (T.nP - 1)) (T.c4 0) =
        some (4 * (T.k22 (T.nP - 1) T.a).toNat) := by
      simp only [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
      rw [show 4 * (T.k22 (T.nP - 1) T.a).toNat =
        2 * (T.k22 (T.nP - 1) T.a).toNat + 2 * (T.k22 (T.nP - 1) T.b).toNat by rw [hkb0]; omega]
      exact classDeg_union_right (T.pSet_disjoint (by omega))
        (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega)
          (by simp only [LRTemplate.ell_eq_sub] at heq_la; omega) (by omega) (by omega))
        (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega)
          (by simp only [LRTemplate.ell_eq_sub] at heq_la; omega) (by omega) (by omega))
    have hu0 := isUnbalancedWrt_of_subsets hsr.1 hsr.2 d0a d0b (by omega)
    have hlt2 : (pairRound hT.isLR - T.ell - 2) + 1 < Fintype.card (LRVertex T) := by omega
    have hidx2 : (pairRound hT.isLR - T.ell - 2) + 1 = pairRound hT.isLR - T.ell - 1 := by omega
    obtain ⟨_, _, A, B, hsp_e, hAm, hBm, _, _, _, _⟩ := splitClass_spec hT.isLR hlt2
    rw [hidx2] at hsp_e hAm hBm
    have hex := ((lem_work_backwards hT.isLR hT.hcard_gt1 hr_lt).2 hr_pos hsp_e).1
    obtain ⟨B', hB'm, hB'ne, hsp_0B'⟩ : ∃ B' ∈ colorPartition T.toGraph
        (pairRound hT.isLR - T.ell - 1), B' ≠ T.c4 0 ∧
        IsSplitPair T.toGraph (pairRound hT.isLR - T.ell - 1) (T.c4 0) B' := by
      rcases (hex (T.c4 0) h0_mem).1 hu0 with rfl | rfl
      · exact ⟨B, hBm, hsp_e.2.1.symm, hsp_e⟩
      · exact ⟨A, hAm, hsp_e.2.1, hsp_e.symm⟩
    have hdiff2 : ∀ d1 d2, classDeg T.toGraph (T.pSet (T.a - T.ell)) B' = some d1 →
        classDeg T.toGraph (T.pSet (T.nP - 1)) B' = some d2 →
        2 + d1 = 4 * (T.k22 (T.nP - 1) T.a).toNat + d2 := fun d1 d2 g1 g2 ↦
      (equal_opposite_deg_diff hT.isLR hr_pos hr_lt hsp_0B' hsp_cl' d0a g1 d0b g2).1
    have hB'_eq : T.b = T.a + 2 ∧ B' = T.pSet (T.a + 1) := by
      have hB'm' := hB'm; rw [hπr] at hB'm'
      simp only [mem_union, mem_image, mem_univ, true_and, mem_Iic, mem_filter, mem_range] at hB'm'
      rcases hB'm' with (⟨s, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨j, ⟨hj, hcond⟩, rfl⟩
      · have e := hdiff2 _ _ (T.classDeg_pSet_singSet ha2 hab (by omega) s).1
          (T.classDeg_pSet_singSet ha2 hab (by omega) s).1
        cases b1 : T.k22 (T.nP - 1) T.a <;> cases b2 : T.sp s (T.a - T.ell) <;>
          cases b3 : T.sp s (T.nP - 1) <;> simp [b1, b2, b3] at e
      · by_cases hi_top : i = T.ell
        · subst hi_top; obtain ⟨m, g1, g2⟩ := hself_end
          have e := hdiff2 _ _ g1 g2
          cases b1 : T.k22 (T.nP - 1) T.a <;> cases b2 : T.intr (T.a - T.ell) <;>
            cases b3 : T.intr (T.nP - 1) <;> simp [b1, b2, b3] at e <;> omega
        · by_cases hi_pred : i + 1 = T.ell
          · obtain ⟨g1, g2⟩ := (hdeg_into_c4 i (by omega)).1 (hl_eq ▸ hi_pred)
            rw [hl_eq] at g1 g2; rw [hbl_end] at g1 g2
            have e := hdiff2 _ _ g1 g2; omega
          · have hi0 : i ≠ 0 := fun e ↦ hB'ne (e ▸ rfl)
            obtain ⟨g1, g2⟩ := (hdeg_into_c4 i (by omega)).2 (by omega) (by simp [hi0])
            rw [hl_eq] at g1 g2; rw [hbl_end] at g2
            have e := hdiff2 _ _ g1 g2; omega
      · exact ⟨by omega, congrArg T.pSet (by omega)⟩
    rcases hB'_eq with ⟨hb2, rfl⟩
    have g1 : classDeg T.toGraph (T.pSet (T.a - T.ell)) (T.pSet (T.a + 1)) =
        some (2 * (T.k22 0 (T.a + 1)).toNat) := by
      rw [hca]
      exact T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega)
    have g2 : classDeg T.toGraph (T.pSet (T.nP - 1)) (T.pSet (T.a + 1)) =
        some (2 * (T.k22 (T.a + 1) (T.nP - 1)).toNat) := by
      rw [T.k22_symm (T.a + 1)]
      exact T.classDeg_pSet_k22 ha2 hab (by omega) (by omega)
        (by simp only [LRTemplate.ell_eq_sub] at heq_la; omega) (by omega) (by omega)
    have e := hdiff2 _ _ g1 g2
    have hke : T.k22 (T.nP - 1) T.a = T.k22 0 (T.a + 1) ∧
        T.k22 (T.a + 1) (T.nP - 1) = !T.k22 0 (T.a + 1) := by
      cases b1 : T.k22 (T.nP - 1) T.a <;> cases b2 : T.k22 0 (T.a + 1) <;>
        cases b3 : T.k22 (T.a + 1) (T.nP - 1) <;> simp [b1, b2, b3] at e ⊢
    obtain ⟨_, _, _, _, hπ2⟩ :=
      splitClass_eq_union_of_isSplitPair hT.isLR hlt2 (hidx2.symm ▸ hsp_0B')
    refine ⟨heq_la, hb2, by simp only [LRTemplate.ell_eq_sub] at heq_la; omega, hsp_0B',
      ⟨hke.1, hkb0.symm.trans hke.1, hke.2⟩, ?_⟩
    rw [Nat.add_sub_cancel, hidx2] at hπ2
    rw [hπ2, hπr]
    ext X; simp only [mem_insert, mem_erase, mem_union, mem_image, mem_univ, true_and,
      mem_Iic, mem_Icc, mem_filter, mem_range, mem_singleton]
    have hc0 : (T.c4 0).card = 4 := hcard_c4 0 (by omega)
    have hcm : (T.pSet (T.a + 1)).card = 2 := T.card_pSet (by omega)
    constructor
    · rintro (rfl | ⟨hnp1, hnc0, (⟨s, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨j, ⟨hj, hcond⟩, rfl⟩⟩)
      · exact Or.inr rfl
      · exact Or.inl (Or.inl ⟨s, rfl⟩)
      · have hi0 : i ≠ 0 := fun e ↦ hnc0 (e ▸ rfl)
        exact Or.inl (Or.inr ⟨i, ⟨by omega, hi⟩, rfl⟩)
      · exact absurd (congrArg T.pSet (show j = T.a + 1 by omega)) hnp1
    · rintro ((⟨s, rfl⟩ | ⟨i, ⟨hi1, hi2⟩, rfl⟩) | rfl)
      · right; refine ⟨fun e ↦ ?_, fun e ↦ ?_, Or.inl (Or.inl ⟨s, rfl⟩)⟩ <;>
          (have hc := congrArg Finset.card e; rw [T.card_singSet] at hc; omega)
      · right; refine ⟨fun e ↦ ?_, fun e ↦ ?_, Or.inl (Or.inr ⟨i, hi2, rfl⟩)⟩
        · have hc := congrArg Finset.card e; rw [hcard_c4 i (hl_eq.symm ▸ hi2), hcm] at hc; omega
        · obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a - i) (by omega)
          have hxm : x ∈ T.c4 0 := by rw [← e]; exact mem_union_left _ hx
          rcases mem_union.1 hxm with hxa | hxb
          · exact disjoint_left.1 (T.pSet_disjoint (i := T.a - i) (j := T.a) (by omega)) hx hxa
          · exact disjoint_left.1 (T.pSet_disjoint (i := T.a - i) (j := T.b) (by omega)) hx hxb
      · exact Or.inl rfl
  -- Case B: `T.ell < T.a` (standard branch `c := T.a - T.ell ≥ 1`, `t ∈ {0, 1}`).
  · left
    let c := T.a - T.ell
    have hc1 : 1 ≤ c := by omega
    have hcm1_mem : T.pSet (c - 1) ∈ colorPartition T.toGraph (pairRound hT.isLR - T.ell - 1) := by
      rw [hπr]; exact mem_union_right _ (mem_image.2
        ⟨c - 1, mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩, rfl⟩)
    have dc_a : classDeg T.toGraph (T.pSet c) (T.pSet (c - 1)) = some 1 :=
      T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr (by omega))
    have dc_b : classDeg T.toGraph (T.pSet (T.nP - 1)) (T.pSet (c - 1)) =
        some (2 * (T.k22 (c - 1) (T.nP - 1)).toNat) := by
      rw [T.k22_symm (c - 1)]
      exact T.classDeg_pSet_k22 ha2 hab (by omega) (by omega)
        (by simp only [c, LRTemplate.ell_eq_sub] at *; omega) (by dsimp [c] at *; omega)
        (by simp only [c, LRTemplate.ell_eq_sub] at *; omega)
    have hu_cm1 := isUnbalancedWrt_of_subsets hsr.1 hsr.2 dc_a dc_b (by omega)
    have hlt2 : (pairRound hT.isLR - T.ell - 2) + 1 < Fintype.card (LRVertex T) := by omega
    have hidx2 : (pairRound hT.isLR - T.ell - 2) + 1 = pairRound hT.isLR - T.ell - 1 := by omega
    obtain ⟨_, _, A, B, hsp_e, hAm, hBm, _, _, _, _⟩ := splitClass_spec hT.isLR hlt2
    rw [hidx2] at hsp_e hAm hBm
    have hex := ((lem_work_backwards hT.isLR hT.hcard_gt1 hr_lt).2 hr_pos hsp_e).1
    obtain ⟨B', hB'm, hB'ne, hsp_cB'⟩ : ∃ B' ∈ colorPartition T.toGraph
        (pairRound hT.isLR - T.ell - 1), B' ≠ T.pSet (c - 1) ∧
        IsSplitPair T.toGraph (pairRound hT.isLR - T.ell - 1) (T.pSet (c - 1)) B' := by
      rcases (hex (T.pSet (c - 1)) hcm1_mem).1 hu_cm1 with rfl | rfl
      · exact ⟨B, hBm, hsp_e.2.1.symm, hsp_e⟩
      · exact ⟨A, hAm, hsp_e.2.1, hsp_e.symm⟩
    have hdiff1 : ∀ d1 d2, classDeg T.toGraph (T.pSet c) B' = some d1 →
        classDeg T.toGraph (T.pSet (T.nP - 1)) B' = some d2 →
        1 + d1 = 2 * (T.k22 (c - 1) (T.nP - 1)).toNat + d2 := fun d1 d2 g1 g2 ↦
      (equal_opposite_deg_diff hT.isLR hr_pos hr_lt hsp_cB' hsp_cl' dc_a g1 dc_b g2).1
    have hB'_cls : B' = T.c4 T.ell ∨ ∃ s : Fin T.nS, B' = T.singSet s := by
      have hm := hB'm; rw [hπr] at hm
      simp only [mem_union, mem_image, mem_univ, true_and, mem_Iic, mem_filter, mem_range] at hm
      rcases hm with (⟨s, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨j, ⟨hj, hcond⟩, rfl⟩
      · exact Or.inr ⟨s, rfl⟩
      · by_cases hi_top : i = T.ell
        · exact Or.inl (hi_top ▸ rfl)
        · by_cases hi_pred : i + 1 = T.ell
          · obtain ⟨g1, g2⟩ := (hdeg_into_c4 i (by omega)).1 (hl_eq ▸ hi_pred)
            rw [hl_eq] at g1 g2; rw [hbl_end] at g1 g2; have e := hdiff1 _ _ g1 g2; omega
          · obtain ⟨g1, g2⟩ := (hdeg_into_c4 i (by omega)).2 (by omega) (by omega)
            rw [hl_eq] at g1 g2; rw [hbl_end] at g2; have e := hdiff1 _ _ g1 g2; omega
      · have hj_ne : j ≠ c - 1 := fun e ↦ hB'ne (e ▸ rfl)
        by_cases hmid0 : T.ell = 0 ∧ T.b = T.a + 2 ∧ j = T.a + 1
        · have g1 : classDeg T.toGraph (T.pSet c) (T.pSet j) = some 1 :=
            T.classDeg_pSet_consec ha2 hab (by omega) hj (Or.inl (by omega))
          have g2 : classDeg T.toGraph (T.pSet (T.nP - 1)) (T.pSet j) = some 1 :=
            T.classDeg_pSet_consec ha2 hab (by omega) hj
              (Or.inr (by simp only [LRTemplate.ell_eq_sub] at *; omega))
          have e := hdiff1 _ _ g1 g2; omega
        · by_cases h00 : T.ell = 0 ∧ j = 0
          · have g1 : classDeg T.toGraph (T.pSet c) (T.pSet j) = some 1 :=
              h00.2 ▸ T.classDeg_pSet_P0 ha2 hab hb (Or.inl (by dsimp [c]; omega))
            have g2 : classDeg T.toGraph (T.pSet (T.nP - 1)) (T.pSet j) = some 1 :=
              h00.2 ▸ T.classDeg_pSet_P0 ha2 hab hb (Or.inr (by
                simp only [LRTemplate.ell_eq_sub] at *; omega))
            have e := hdiff1 _ _ g1 g2; omega
          · have g1 := T.classDeg_pSet_k22 ha2 hab (i := c) (j := j) (by omega) hj
              (by omega) (by omega) (by omega)
            have g2 := T.classDeg_pSet_k22 ha2 hab (i := T.nP - 1) (j := j) (by omega) hj
              (by simp only [LRTemplate.ell_eq_sub] at *; omega) (by omega)
              (by simp only [LRTemplate.ell_eq_sub] at *; omega)
            have e := hdiff1 _ _ g1 g2; omega
    have hc4_disj : ∀ i j, i ≤ T.ell → j ≤ T.ell → T.c4 i = T.c4 j → i = j := by
      intro i j hi hj he
      by_contra hne
      obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a - i) (by omega)
      have hsub : x ∈ T.c4 j := he ▸ mem_union_left (T.pSet (T.b + i)) hx
      rcases mem_union.1 hsub with h1 | h2
      · exact disjoint_left.1 (T.pSet_disjoint (i := T.a - i) (j := T.a - j) (by omega)) hx h1
      · exact disjoint_left.1 (T.pSet_disjoint (i := T.a - i) (j := T.b + j) (by omega)) hx h2
    have hcard_c6 : ∀ d0 < c, (T.c6 (d0 + 1) c 0).card = 6 := fun d0 hd0 ↦ by
      simp only [LRTemplate.c6_eq_union, Nat.add_sub_cancel, Nat.sub_zero, Nat.add_zero]
      have hd1 : Disjoint (T.pSet c) (T.pSet (T.nP - 1)) := T.pSet_disjoint (by omega)
      have hd2 : Disjoint (T.pSet d0) (T.pSet c ∪ T.pSet (T.nP - 1)) :=
        disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
      rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1,
        T.card_pSet (by omega), T.card_pSet (by omega), T.card_pSet (by omega)]
    -- Subcase B0 (`t = 0`): `B' = T.c4 T.ell`.
    rcases hB'_cls with rfl | ⟨sq, rfl⟩
    · obtain ⟨m, g1, g2⟩ := hself_end
      have e := hdiff1 _ _ g1 g2
      have hke : T.k22 (c - 1) (T.nP - 1) = T.intr c ∧ T.intr (T.nP - 1) = !T.intr c := by
        dsimp only [c]
        (cases b1 : T.k22 (c - 1) (T.nP - 1) <;> cases b2 : T.intr (T.a - T.ell) <;>
          cases b3 : T.intr (T.nP - 1) <;> simp [b1, b2, b3] at e ⊢); omega
      let q := pairRound hT.isLR - T.ell - 1
      have hsp_q : IsSplitPair T.toGraph q (T.pSet (c - 1)) (T.c4 T.ell) := hsp_cB'
      exact ⟨{
        t := 0, ht := Or.inl rfl, c := c, hc_eq := rfl, d := c, hd_eq := rfl, hd_pos := hc1
        q := q, hq_eq := rfl, hq_ge2 := hge2_end, singQ := none
        hsingQ := ⟨fun _ ↦ rfl, fun h ↦ by omega⟩
        ht0_spec := fun _ ↦ ⟨hsp_cB', hke.1, hke.2⟩
        ht1_spec := fun _ h ↦ by cases h
        split_q := hsp_q
        partition_q_pred := by
          have hq_sub : q - 1 + 1 = q := by omega
          obtain ⟨_, _, _, _, hπq⟩ :=
            splitClass_eq_union_of_isSplitPair hT.isLR (by omega : (q - 1) + 1 < _)
              (hq_sub.symm ▸ hsp_q)
          rw [Nat.add_sub_cancel, hq_sub] at hπq
          have hc6_eq : T.pSet (c - 1) ∪ T.c4 T.ell = T.c6 c c 0 := by
            simp [LRTemplate.c6_eq_union, LRTemplate.c4_eq_union, hbl_end, c]
          change colorPartition T.toGraph (q - 1) =
            (univ.filter (fun s : Fin T.nS ↦ (none : Option (Fin T.nS)) ≠ some s)).image T.singSet ∪
              (range T.ell).image T.c4 ∪ {T.c6 c c 0} ∪
              ((range T.nP).filter (fun i ↦ i + 1 < c ∨ (T.a < i ∧ i < T.b))).image T.pSet ∪ ∅
          rw [hπq, hπr, hc6_eq]
          ext X; simp only [mem_insert, mem_erase, mem_union, mem_image, mem_filter,
            mem_univ, ne_eq, reduceCtorEq, not_false_eq_true, true_and, mem_range, mem_singleton,
            notMem_empty, or_false, mem_Iic]
          constructor
          · rintro (rfl | ⟨hnc4, hnp, (⟨s, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨j, ⟨hj, hcond⟩, rfl⟩⟩)
            · exact Or.inl (Or.inr rfl)
            · exact Or.inl (Or.inl (Or.inl ⟨s, rfl⟩))
            · have hilt : i < T.ell := by
                have hne : i ≠ T.ell := fun e ↦ hnc4 (e ▸ rfl); omega
              exact Or.inl (Or.inl (Or.inr ⟨i, hilt, rfl⟩))
            · have hjne : j ≠ c - 1 := fun e ↦ hnp (e ▸ rfl)
              exact Or.inr ⟨j, ⟨hj, by omega⟩, rfl⟩
          · rintro (((⟨s, rfl⟩ | ⟨i, hi, rfl⟩) | rfl) | ⟨j, ⟨hj, hcond⟩, rfl⟩)
            · right; refine ⟨fun e ↦ ?_, fun e ↦ ?_, Or.inl (Or.inl ⟨s, rfl⟩)⟩
              · have hc := congrArg Finset.card e
                rw [T.card_singSet, hcard_c4 T.ell (by omega)] at hc; omega
              · have hc := congrArg Finset.card e
                rw [T.card_singSet, T.card_pSet (by omega)] at hc; omega
            · right; refine ⟨fun e ↦ by have := hc4_disj i T.ell (by omega) le_rfl e; omega,
                fun e ↦ by
                  have hc := congrArg Finset.card e
                  rw [hcard_c4 i (by omega), T.card_pSet (by omega)] at hc; omega,
                Or.inl (Or.inr ⟨i, by omega, rfl⟩)⟩
            · exact Or.inl rfl
            · right; refine ⟨fun e ↦ by
                  have hc := congrArg Finset.card e
                  rw [T.card_pSet hj, hcard_c4 T.ell (by omega)] at hc; omega,
                fun e ↦ by have := T.pSet_inj hj (by omega) e; omega,
                Or.inr ⟨j, ⟨hj, by omega⟩, rfl⟩⟩ }⟩
    -- Subcase B1 (`t = 1`): `B' = T.singSet sq`.
    · have e1 := hdiff1 _ _ (T.classDeg_pSet_singSet ha2 hab (by omega) sq).1
        (T.classDeg_pSet_singSet ha2 hab (by omega) sq).1
      have hke1 : T.k22 (c - 1) (T.nP - 1) = T.sp sq c ∧ T.sp sq (T.nP - 1) = !T.sp sq c := by
        cases b1 : T.k22 (c - 1) (T.nP - 1) <;> cases b2 : T.sp sq c <;>
          cases b3 : T.sp sq (T.nP - 1) <;> simp [b1, b2, b3] at e1 ⊢
      let q := pairRound hT.isLR - T.ell - 2
      have hq_add : q + 1 = pairRound hT.isLR - T.ell - 1 := by omega
      have hq_lt : q + 1 < Fintype.card (LRVertex T) := by omega
      obtain ⟨_, _, _, hCq, hπq_raw⟩ :=
        splitClass_eq_union_of_isSplitPair hT.isLR hq_lt (hq_add.symm ▸ hsp_cB')
      let M1 := T.pSet (c - 1) ∪ T.singSet sq
      have hcard_M1 : M1.card = 3 := by
        dsimp [M1]; rw [card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
          T.card_pSet (by omega), T.card_singSet]
      have hπq : colorPartition T.toGraph q =
          (univ.erase sq).image T.singSet ∪ (Iic T.ell).image T.c4 ∪
            ((range T.nP).filter (fun i ↦ i < c - 1 ∨ (T.a < i ∧ i < T.b))).image T.pSet ∪
            {M1} := by
        rw [Nat.add_sub_cancel, hq_add] at hπq_raw
        rw [hπq_raw, hπr]
        ext X; simp only [mem_insert, mem_erase, mem_union, mem_image, mem_univ, true_and,
          and_true, mem_Iic, mem_filter, mem_range, mem_singleton, M1]
        constructor
        · rintro (rfl | ⟨hns, hnp, (⟨s, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨j, ⟨hj, hcond⟩, rfl⟩⟩)
          · exact Or.inr rfl
          · exact Or.inl (Or.inl (Or.inl ⟨s, fun e ↦ hns (e ▸ rfl), rfl⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩))
          · have hjne : j ≠ c - 1 := fun e ↦ hnp (e ▸ rfl)
            exact Or.inl (Or.inr ⟨j, ⟨hj, by omega⟩, rfl⟩)
        · rintro (((⟨s, hs, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨j, ⟨hj, hcond⟩, rfl⟩) | rfl)
          · right; refine ⟨fun e ↦ hs (T.singSet_inj e), fun e ↦ ?_, Or.inl (Or.inl ⟨s, rfl⟩)⟩
            have hc := congrArg Finset.card e
            rw [T.card_singSet, T.card_pSet (by omega)] at hc; omega
          · right; refine ⟨fun e ↦ ?_, fun e ↦ ?_, Or.inl (Or.inr ⟨i, hi, rfl⟩)⟩
            · have hc := congrArg Finset.card e
              rw [hcard_c4 i (hl_eq.symm ▸ hi), T.card_singSet] at hc; omega
            · have hc := congrArg Finset.card e
              rw [hcard_c4 i (hl_eq.symm ▸ hi), T.card_pSet (by omega)] at hc; omega
          · right; refine ⟨fun e ↦ ?_, fun e ↦ by have := T.pSet_inj hj (by omega) e; omega,
              Or.inr ⟨j, ⟨hj, by omega⟩, rfl⟩⟩
            have hc := congrArg Finset.card e
            rw [T.card_pSet hj, T.card_singSet] at hc; omega
          · exact Or.inl rfl
      have hq_ge2 : 2 ≤ q := by
        rw [hT.pairRound_eq] at *
        have hnS1 : 1 ≤ T.nS := Fin.pos sq
        simp only [LRTemplate.ell_eq_sub] at *; omega
      have hq_pos : 0 < q := by omega
      -- Balance of `c4 ell ∈ π^{q+1}` wrt `c4 ell ∈ π^q` gives `intr c = intr (nP - 1)`.
      have hc4l_q : T.c4 T.ell ∈ colorPartition T.toGraph q := by
        rw [hπq]; exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
          mem_image.2 ⟨T.ell, mem_Iic.2 le_rfl, rfl⟩
      have hc4l_q1 : T.c4 T.ell ∈ colorPartition T.toGraph (q + 1) := by
        rw [hq_add, hπr]; exact mem_union_left _ <| mem_union_right _ <|
          mem_image.2 ⟨T.ell, mem_Iic.2 le_rfl, rfl⟩
      have hintr_cl : T.intr c = T.intr (T.nP - 1) := by
        obtain ⟨m, g1, g2⟩ := hself_end
        have he := eq_of_isBalancedWrt_of_subsets (isBalancedWrt_of_mem_succ hc4l_q1 hc4l_q)
          (by simp only [LRTemplate.c4_eq_union]; exact subset_union_left)
          (by simp only [LRTemplate.c4_eq_union]; rw [hbl_end]; exact subset_union_right) g1 g2
        cases b1 : T.intr c <;> cases b2 : T.intr (T.nP - 1) <;> simp [b1, b2, c] at he ⊢
      -- Degrees of `P_{c-1}` and `S_{sq}` into `c4 ell`: `1 + 2*sp(sq, c)` vs `2`.
      have dm_c4p : classDeg T.toGraph (T.pSet (c - 1)) (T.c4 T.ell) =
          some (1 + 2 * (T.sp sq c).toNat) := by
        simp only [LRTemplate.c4_eq_union]; rw [hbl_end, ← hke1.1]
        exact classDeg_union_right (T.pSet_disjoint (by omega))
          (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl (by omega)))
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega)
            (by simp only [LRTemplate.ell_eq_sub] at *; omega) (by omega)
            (by simp only [LRTemplate.ell_eq_sub] at *; omega))
      have dm_c4s : classDeg T.toGraph (T.singSet sq) (T.c4 T.ell) = some 2 := by
        simp only [LRTemplate.c4_eq_union]; rw [hbl_end]
        have hsum : 2 * (T.sp sq c).toNat + 2 * (T.sp sq (T.nP - 1)).toNat = 2 := by
          rw [hke1.2]; cases T.sp sq c <;> rfl
        rw [← hsum]
        exact classDeg_union_right (T.pSet_disjoint (by omega))
          (T.classDeg_pSet_singSet ha2 hab (by omega) sq).2
          (T.classDeg_pSet_singSet ha2 hab (by omega) sq).2
      have hsq_sub : T.pSet (c - 1) ⊆ splitClass hT.isLR q hq_lt ∧
          T.singSet sq ⊆ splitClass hT.isLR q hq_lt := by
        have hCq' : splitClass hT.isLR q hq_lt = T.pSet (c - 1) ∪ T.singSet sq := by
          convert hCq using 2; omega
        rw [hCq']; exact ⟨subset_union_left, subset_union_right⟩
      have hu_c4l := isUnbalancedWrt_of_subsets hsq_sub.1 hsq_sub.2 dm_c4p dm_c4s (by omega)
      -- Prove `2 ≤ c`: if `c = 1`, `P_{c-1} = P_0`, then `C_q` is also unbalanced wrt `c4 0` with
      -- diff 2!
      have hc2 : 2 ≤ c := by
        by_contra hlt2
        have hce1 : c = 1 := by omega
        have hl_pos : 0 < T.ell := by omega
        have hc40_q : T.c4 0 ∈ colorPartition T.toGraph q := by
          rw [hπq]; exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
            mem_image.2 ⟨0, mem_Iic.2 (by omega), rfl⟩
        have d0p : classDeg T.toGraph (T.pSet (c - 1)) (T.c4 0) = some 2 := by
          rw [show c - 1 = 0 by omega]; exact (T.classDeg_P0_c4_zero ha2 hab hb).1
        have d0s : classDeg T.toGraph (T.singSet sq) (T.c4 0) = some (4 * (T.sp sq T.a).toNat) := by
          have hsp0 := (hfn1 0 (by omega)).2.2.2.2.2.1 sq
          simp only [Nat.sub_zero, Nat.add_zero] at hsp0
          simp only [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
          rw [show 4 * (T.sp sq T.a).toNat =
            2 * (T.sp sq T.a).toNat + 2 * (T.sp sq T.b).toNat by rw [hsp0]; omega]
          exact classDeg_union_right (T.pSet_disjoint (by omega))
            (T.classDeg_pSet_singSet ha2 hab (by omega) sq).2
            (T.classDeg_pSet_singSet ha2 hab (by omega) sq).2
        have hu_c40 := isUnbalancedWrt_of_subsets hsq_sub.1 hsq_sub.2 d0p d0s (by omega)
        have hne0l : T.c4 T.ell ≠ T.c4 0 := fun e ↦ by
          have := hc4_disj T.ell 0 le_rfl (by omega) e; omega
        have hsp_bad := (isSplitPair_of_two_unbalanced hT.isLR hq_pos hq_lt
          hc4l_q hc40_q hne0l hu_c4l hu_c40).1
        have heod := (equal_opposite_deg_diff hT.isLR hq_pos hq_lt hsp_bad
          (hq_add.symm ▸ hsp_cB') dm_c4p d0p dm_c4s d0s).1
        omega
      let d := c - 1
      have hd_mem : T.pSet (d - 1) ∈ colorPartition T.toGraph q := by
        rw [hπq]; exact mem_union_left _ <| mem_union_right _ <|
          mem_image.2 ⟨d - 1, mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩, rfl⟩
      have ddp : classDeg T.toGraph (T.pSet (c - 1)) (T.pSet (d - 1)) = some 1 :=
        T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr (by omega))
      have dds : classDeg T.toGraph (T.singSet sq) (T.pSet (d - 1)) =
          some (2 * (T.sp sq (d - 1)).toNat) :=
        (T.classDeg_pSet_singSet ha2 hab (by omega) sq).2
      have hu_d := isUnbalancedWrt_of_subsets hsq_sub.1 hsq_sub.2 ddp dds (by omega)
      have hned : T.pSet (d - 1) ≠ T.c4 T.ell := fun e ↦ by
        have hc := congrArg Finset.card e
        rw [T.card_pSet (by omega), hcard_c4 T.ell (by omega)] at hc; omega
      have hsp_q := (isSplitPair_of_two_unbalanced hT.isLR hq_pos hq_lt
        hd_mem hc4l_q hned hu_d hu_c4l).1
      have heod_q := (equal_opposite_deg_diff hT.isLR hq_pos hq_lt hsp_q
        (hq_add.symm ▸ hsp_cB') ddp dm_c4p dds dm_c4s).1
      have hsp_d_eq : T.sp sq (d - 1) = T.sp sq c := by
        cases b1 : T.sp sq (d - 1) <;> cases b2 : T.sp sq c <;> simp [b1, b2] at heod_q ⊢
      -- Compute `π^{q - 1}` and Lemma 4.10 (`lem:end-neighbours`).
      have hqm1_lt : (q - 1) + 1 < Fintype.card (LRVertex T) := by omega
      have hqm1_add : (q - 1) + 1 = q := by omega
      obtain ⟨_, _, _, _, hπqm1_raw⟩ :=
        splitClass_eq_union_of_isSplitPair hT.isLR hqm1_lt (hqm1_add.symm ▸ hsp_q)
      have hc6_eq : T.pSet (d - 1) ∪ T.c4 T.ell = T.c6 d c 0 := by
        simp [LRTemplate.c6_eq_union, LRTemplate.c4_eq_union, hbl_end, c]
      have hπqm1 : colorPartition T.toGraph (q - 1) =
          ((univ.filter (fun s : Fin T.nS ↦ some sq ≠ some s)).image T.singSet) ∪
          ((range T.ell).image T.c4) ∪ {T.c6 d c 0} ∪
          (((range T.nP).filter (fun i ↦ i + 1 < d ∨ (T.a < i ∧ i < T.b))).image T.pSet) ∪
          {M1} := by
        rw [Nat.add_sub_cancel, hqm1_add] at hπqm1_raw
        rw [hπqm1_raw, hπq, hc6_eq]
        ext X; simp only [mem_insert, mem_erase, mem_union, mem_image, mem_filter, mem_univ,
          Option.some.injEq, ne_eq, true_and, and_true, mem_range, mem_singleton, mem_Iic]
        constructor
        · rintro (rfl | ⟨hnc4, hnd, ((⟨s, hs, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨j, ⟨hj, hcond⟩, rfl⟩) | rfl⟩)
          · exact Or.inl (Or.inl (Or.inr rfl))
          · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨s, fun e ↦ hs e.symm, rfl⟩)))
          · have hilt : i < T.ell := by
              have : i ≠ T.ell := fun e ↦ hnc4 (e ▸ rfl); omega
            exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, hilt, rfl⟩)))
          · have : j ≠ d - 1 := fun e ↦ hnd (e ▸ rfl)
            exact Or.inl (Or.inr ⟨j, ⟨hj, by omega⟩, rfl⟩)
          · exact Or.inr rfl
        · rintro ((((⟨s, hs, rfl⟩ | ⟨i, hi, rfl⟩) | rfl) | ⟨j, ⟨hj, hcond⟩, rfl⟩) | rfl)
          · right; refine ⟨fun e ↦ ?_, fun e ↦ ?_,
              Or.inl (Or.inl (Or.inl ⟨s, fun e ↦ hs e.symm, rfl⟩))⟩
            · have hc := congrArg Finset.card e
              rw [T.card_singSet, hcard_c4 T.ell (by omega)] at hc; omega
            · have hc := congrArg Finset.card e
              rw [T.card_singSet, T.card_pSet (by omega)] at hc; omega
          · right; refine ⟨fun e ↦ by have := hc4_disj i T.ell (by omega) le_rfl e; omega,
              fun e ↦ by
                have hc := congrArg Finset.card e
                rw [hcard_c4 i (by omega), T.card_pSet (by omega)] at hc; omega,
              Or.inl (Or.inl (Or.inr ⟨i, by omega, rfl⟩))⟩
          · exact Or.inl rfl
          · right; refine ⟨fun e ↦ by
                have hc := congrArg Finset.card e
                rw [T.card_pSet hj, hcard_c4 T.ell (by omega)] at hc; omega,
              fun e ↦ by have := T.pSet_inj hj (by omega) e; omega,
              Or.inl (Or.inr ⟨j, ⟨hj, by omega⟩, rfl⟩)⟩
          · right; refine ⟨fun e ↦ ?_, fun e ↦ ?_, Or.inr rfl⟩
            · have hc := congrArg Finset.card e
              rw [hcard_M1, hcard_c4 T.ell (by omega)] at hc; omega
            · have hc := congrArg Finset.card e
              rw [hcard_M1, T.card_pSet (by omega)] at hc; omega
      -- Lemma 4.10 degrees between `M1` and `c6 d c 0`, and between `M1` and other `C ∈ π^{q-1}`.
      have hdisj_dc4 : Disjoint (T.pSet (d - 1)) (T.c4 T.ell) := by
        simp only [LRTemplate.c4_eq_union]; rw [hbl_end]
        exact disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
      have hd_M1_c6 : classDeg T.toGraph M1 (T.c6 d c 0) =
          some (2 * (1 + (T.sp sq c).toNat)) := by
        rw [← hc6_eq]
        apply classDeg_union_left
        · rw [show 2 * (1 + (T.sp sq c).toNat) = 1 + (1 + 2 * (T.sp sq c).toNat) by omega]
          exact classDeg_union_right hdisj_dc4 ddp dm_c4p
        · rw [show 2 * (1 + (T.sp sq c).toNat) = 2 * (T.sp sq (d - 1)).toNat + 2 by
            rw [hsp_d_eq]; omega]
          exact classDeg_union_right hdisj_dc4 dds dm_c4s
      have hd_c6_M1 : classDeg T.toGraph (T.c6 d c 0) M1 = some (1 + (T.sp sq c).toNat) := by
        have hdisj_M1 : Disjoint (T.pSet (c - 1)) (T.singSet sq) := T.pSet_disjoint_singSet _ _
        rw [← hc6_eq]
        apply classDeg_union_left
        · rw [← hsp_d_eq]
          exact classDeg_union_right hdisj_M1
            (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl (by omega)))
            (T.classDeg_pSet_singSet ha2 hab (by omega) sq).1
        · simp only [LRTemplate.c4_eq_union]; rw [hbl_end]
          apply classDeg_union_left
          · exact classDeg_union_right hdisj_M1
              (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr (by omega)))
              (T.classDeg_pSet_singSet ha2 hab (by omega) sq).1
          · have heq_sum : 2 * (T.k22 (c - 1) (T.nP - 1)).toNat +
                (T.sp sq (T.nP - 1)).toNat = 1 + (T.sp sq c).toNat := by
              rw [hke1.1, hke1.2]; cases T.sp sq c <;> rfl
            rw [← heq_sum, T.k22_symm (c - 1)]
            exact classDeg_union_right hdisj_M1
              (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega)
                (by simp only [LRTemplate.ell_eq_sub] at *; omega) (by omega)
                (by simp only [LRTemplate.ell_eq_sub] at *; omega))
              (T.classDeg_pSet_singSet ha2 hab (by omega) sq).1
      have hend_other : ∀ C ∈ colorPartition T.toGraph (q - 1), C ≠ M1 → C ≠ T.c6 d c 0 →
          (classDeg T.toGraph M1 C = some 0 ∧ classDeg T.toGraph C M1 = some 0) ∨
          (classDeg T.toGraph M1 C = some C.card ∧ classDeg T.toGraph C M1 = some 3) := by
        intro C hCm hnM hnc6
        have hM1_q : M1 ∈ colorPartition T.toGraph q := by
          rw [hπq]; exact mem_union_right _ (mem_singleton_self _)
        have hbalM : IsBalancedWrt T.toGraph M1 C :=
          isBalancedWrt_of_mem_succ (hqm1_add ▸ hM1_q) hCm
        have hdisjM : Disjoint (T.pSet (c - 1)) (T.singSet sq) := T.pSet_disjoint_singSet _ _
        rw [hπqm1] at hCm
        simp only [mem_union, mem_image, mem_filter, mem_univ, Option.some.injEq, ne_eq, true_and,
          mem_range, mem_singleton] at hCm
        rcases hCm with ((((⟨s, hs, rfl⟩ | ⟨i, hi, rfl⟩) | rfl) | ⟨j, ⟨hj, hcond⟩, rfl⟩) | rfl)
        · have gp := (T.classDeg_pSet_singSet ha2 hab (i := c - 1) (by omega) s).1
          have gs := T.classDeg_singSet_singSet ha2 hab sq s
          have he := eq_of_isBalancedWrt_of_subsets hbalM subset_union_left subset_union_right gp gs
          have hbe : T.sp s (c - 1) = T.singEdge sq s := by
            cases b1 : T.sp s (c - 1) <;> cases b2 : T.singEdge sq s <;> simp [b1, b2] at he ⊢
          have d1 : classDeg T.toGraph M1 (T.singSet s) = some (T.sp s (c - 1)).toNat :=
            classDeg_union_left gp (hbe.symm ▸ gs)
          have d2 : classDeg T.toGraph (T.singSet s) M1 = some (3 * (T.sp s (c - 1)).toNat) := by
            rw [show 3 * (T.sp s (c - 1)).toNat =
              2 * (T.sp s (c - 1)).toNat + (T.singEdge s sq).toNat by
              rw [T.singEdge_symm, ← hbe]; omega]
            exact classDeg_union_right hdisjM (T.classDeg_pSet_singSet ha2 hab (by omega) s).2
              (T.classDeg_singSet_singSet ha2 hab s sq)
          rw [T.card_singSet]; cases hb' : T.sp s (c - 1) <;> simp [d1, d2, hb']
        · obtain ⟨_, _, _, _, _, hspi, hpsi, _⟩ := hfn1 i (by omega)
          have hkp := hpsi (c - 1) (by omega) (by omega) (by omega) (by omega)
          have hks := hspi sq
          have hdi : Disjoint (T.pSet (T.a - i)) (T.pSet (T.b + i)) := T.pSet_disjoint (by omega)
          have gp : classDeg T.toGraph (T.pSet (c - 1)) (T.c4 i) =
              some (4 * (T.k22 (c - 1) (T.a - i)).toNat) := by
            rw [show 4 * (T.k22 (c - 1) (T.a - i)).toNat =
              2 * (T.k22 (c - 1) (T.a - i)).toNat + 2 * (T.k22 (c - 1) (T.b + i)).toNat by
              rw [hkp]; omega]
            exact classDeg_union_right hdi
              (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
              (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
          have gs : classDeg T.toGraph (T.singSet sq) (T.c4 i) =
              some (4 * (T.sp sq (T.a - i)).toNat) := by
            rw [show 4 * (T.sp sq (T.a - i)).toNat =
              2 * (T.sp sq (T.a - i)).toNat + 2 * (T.sp sq (T.b + i)).toNat by rw [hks]; omega]
            exact classDeg_union_right hdi
              (T.classDeg_pSet_singSet ha2 hab (by omega) sq).2
              (T.classDeg_pSet_singSet ha2 hab (by omega) sq).2
          have he := eq_of_isBalancedWrt_of_subsets hbalM subset_union_left subset_union_right gp gs
          have hbe : T.k22 (c - 1) (T.a - i) = T.sp sq (T.a - i) := by
            cases b1 : T.k22 (c - 1) (T.a - i) <;> cases b2 : T.sp sq (T.a - i) <;>
              simp [b1, b2] at he ⊢
          have d1 : classDeg T.toGraph M1 (T.c4 i) = some (4 * (T.sp sq (T.a - i)).toNat) :=
            classDeg_union_left (hbe ▸ gp) gs
          have d2 : classDeg T.toGraph (T.c4 i) M1 =
              some (3 * (T.sp sq (T.a - i)).toNat) := by
            apply classDeg_union_left
            · rw [show 3 * (T.sp sq (T.a - i)).toNat =
                2 * (T.k22 (T.a - i) (c - 1)).toNat + (T.sp sq (T.a - i)).toNat by
                rw [T.k22_symm, hbe]; omega]
              exact classDeg_union_right hdisjM
                (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
                (T.classDeg_pSet_singSet ha2 hab (by omega) sq).1
            · rw [show 3 * (T.sp sq (T.a - i)).toNat =
                2 * (T.k22 (T.b + i) (c - 1)).toNat + (T.sp sq (T.b + i)).toNat by
                rw [T.k22_symm, ← hkp, hbe, ← hks]; omega]
              exact classDeg_union_right hdisjM
                (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
                (T.classDeg_pSet_singSet ha2 hab (by omega) sq).1
          rw [hcard_c4 i (by omega)]; cases hb' : T.sp sq (T.a - i) <;> simp [d1, d2, hb']
        · exact absurd rfl hnc6
        · have gp := T.classDeg_pSet_k22 ha2 hab (i := c - 1) (j := j) (by omega) hj
            (by omega) (by omega) (by omega)
          have gs := (T.classDeg_pSet_singSet ha2 hab hj sq).2
          have he := eq_of_isBalancedWrt_of_subsets hbalM subset_union_left subset_union_right gp gs
          have hbe : T.k22 (c - 1) j = T.sp sq j := by
            cases b1 : T.k22 (c - 1) j <;> cases b2 : T.sp sq j <;> simp [b1, b2] at he ⊢
          have d1 : classDeg T.toGraph M1 (T.pSet j) = some (2 * (T.sp sq j).toNat) :=
            classDeg_union_left (hbe ▸ gp) gs
          have d2 : classDeg T.toGraph (T.pSet j) M1 = some (3 * (T.sp sq j).toNat) := by
            rw [show 3 * (T.sp sq j).toNat =
              2 * (T.k22 j (c - 1)).toNat + (T.sp sq j).toNat by rw [T.k22_symm, hbe]; omega]
            exact classDeg_union_right hdisjM
              (T.classDeg_pSet_k22 ha2 hab hj (by omega) (by omega) (by omega) (by omega))
              (T.classDeg_pSet_singSet ha2 hab hj sq).1
          rw [T.card_pSet hj]; cases hb' : T.sp sq j <;> simp [d1, d2, hb']
        · exact absurd rfl hnM
      exact ⟨{
        t := 1, ht := Or.inr rfl, c := c, hc_eq := rfl, d := d, hd_eq := rfl
        hd_pos := by omega, q := q, hq_eq := rfl, hq_ge2 := hq_ge2, singQ := some sq
        hsingQ := ⟨fun h ↦ by omega, fun _ ↦ ⟨sq, rfl⟩⟩
        ht0_spec := fun h ↦ by omega
        ht1_spec := fun s hs ↦ by
          obtain rfl := Option.some.inj hs
          exact ⟨rfl, hsp_cB', hsp_q, hπq, hke1.1, hke1.2, hsp_d_eq, hintr_cl,
            hd_c6_M1, hd_M1_c6, hend_other⟩
        split_q := hsp_q
        partition_q_pred := hπqm1 }⟩


end Papers.arxiv_2510_20802
