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

public import Papers.arxiv_2510_20802.ReverseSecondSymmetry
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Degree-One Bounds for Long-Refinement Graphs

This module proves that every finite long-refinement graph has at most one vertex of degree `1`,
and deduces by handshaking that no finite long-refinement graph has degree set `{1, 2m}` for any
`m : ℕ` (covering Theorem 6.3 (`thm:deg-12-or-14`) for `{1, 2}` and `{1, 4}` and Lemma 6.7
(`lem:deg-13-pair`) for `{1, 3}`).

## Main results

* `Papers.arxiv_2510_20802.card_degree_one_le_one`
* `Papers.arxiv_2510_20802.not_isLongRefinement_of_degreeSet_one_even`
* `Papers.arxiv_2510_20802.thm_deg_12_or_14`

## References

* Sandra Kiefer and T. Devini de Mel, *A Classification of Long-Refinement Graphs for Colour
  Refinement*, arXiv:2510.20802 (2025), Section 6.
-/

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

public section

/-- **Universal Degree-`1` Theorem**: Every finite long-refinement graph `G` has at most one vertex
of degree `1` (`|{v ∈ V | G.degree v = 1}| ≤ 1`). -/
theorem card_degree_one_le_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsLongRefinement G) :
    (univ.filter (fun v : V ↦ G.degree v = 1)).card ≤ 1 := by
  classical
  by_cases hcard : Fintype.card V ≤ 1
  · exact (card_le_univ _).trans hcard
  push Not at hcard
  have hn4 := card_ge_four_of_isLongRefinement hG hcard
  by_contra hgt
  have h1lt : 1 < (univ.filter (fun v : V ↦ G.degree v = 1)).card := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 h1lt
  have hdu : G.degree u = 1 := (mem_filter.1 hu).2
  have hdv : G.degree v = 1 := (mem_filter.1 hv).2
  obtain ⟨tu, htu⟩ := card_eq_one.1 hdu
  obtain ⟨tv, htv⟩ := card_eq_one.1 hdv
  have hadj_u : ∀ x, G.Adj u x ↔ x = tu := fun x ↦ by
    rw [← G.mem_neighborFinset, htu, mem_singleton]
  have hadj_v : ∀ x, G.Adj v x ↔ x = tv := fun x ↦ by
    rw [← G.mem_neighborFinset, htv, mem_singleton]
  have hnuv : ¬ G.Adj u v := by
    intro ha
    have htu_e : v = tu := (hadj_u v).1 ha
    have htv_e : u = tv := (hadj_v u).1 ha.symm
    have hclosed : ∀ {x y : V}, G.Walk x y → (x = u ∨ x = v) → (y = u ∨ y = v) := by
      intro x y p; induction p with
      | nil => exact id
      | @cons a b _ hab _ ih =>
        rintro (rfl | rfl)
        · exact ih (Or.inr (((hadj_u b).1 hab).trans htu_e.symm))
        · exact ih (Or.inl (((hadj_v b).1 hab).trans htv_e.symm))
    have hc : (univ \ ({u, v} : Finset V)).Nonempty :=
      card_pos.1 (by rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair huv]; omega)
    obtain ⟨w, hwm⟩ := hc
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hwm
    obtain ⟨p⟩ := (hG.connected hcard).preconnected u w
    exact (hclosed p (Or.inl rfl)).elim hwm.1 hwm.2
  have hex_sep : ∃ r : ℕ, crColor G r u ≠ crColor G r v :=
    ⟨Fintype.card V - 1, fun h ↦ huv (hG.refinementColoring_injective le_rfl h)⟩
  let r := Nat.find hex_sep
  have hr_spec : crColor G r u ≠ crColor G r v := Nat.find_spec hex_sep
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt
    rcases (by omega : r = 0 ∨ r = 1) with hr0 | hr1
    · have h0 := let : Nonempty V := ⟨u⟩; colorPartition_zero (G := G)
      have hu0 : u ∈ colorClass G 0 v := by
        have hm := colorClass_mem_colorPartition (G := G) 0 v
        rw [h0, mem_singleton] at hm; rw [hm]; exact mem_univ u
      exact hr_spec (hr0 ▸ mem_colorClass.1 hu0)
    · have h1 : v ∈ colorClass G 1 u := by
        rw [colorClass_one_eq_filter_degree]; exact mem_filter.2 ⟨mem_univ v, hdv.trans hdu.symm⟩
      exact hr_spec (hr1 ▸ (mem_colorClass.1 h1).symm)
  have hr_le : r ≤ Fintype.card V - 1 :=
    Nat.find_min' hex_sep fun h ↦ huv (hG.refinementColoring_injective le_rfl h)
  have hprev_eq : crColor G (r - 1) u = crColor G (r - 1) v := by
    have h := Nat.find_min hex_sep (show r - 1 < r by omega); push Not at h; exact h
  have hdeg_single : ∀ (x t : V), G.neighborFinset x = {t} → ∀ D : Finset V,
      degInto G D x = if t ∈ D then 1 else 0 := fun x t hxt D ↦ by
    change (G.neighborFinset x ∩ D).card = _
    rw [hxt]; by_cases ht : t ∈ D <;> simp [ht]
  -- `tu` and `tv` lie in distinct classes `Tu ≠ Tv` of `π^{r - 1}`.
  have htu_ne_tv : colorClass G (r - 1) tu ≠ colorClass G (r - 1) tv := by
    intro heq
    apply hr_spec
    rw [show r = (r - 1) + 1 by omega, crColor_succ_eq_iff]
    refine ⟨hprev_eq, fun D hD ↦ ?_⟩
    rw [hdeg_single u tu htu D, hdeg_single v tv htv D]
    have hiff : tu ∈ D ↔ tv ∈ D :=
      ⟨fun h ↦ by rw [← eq_colorClass_of_mem hD h, heq]; exact self_mem_colorClass _ tv,
       fun h ↦ by rw [← eq_colorClass_of_mem hD h, ← heq]; exact self_mem_colorClass _ tu⟩
    by_cases h1 : tu ∈ D
    · simp only [h1, hiff.1 h1, ↓reduceIte]
    · have h2 : tv ∉ D := fun h ↦ h1 (hiff.2 h)
      simp only [h1, h2, ↓reduceIte]
  -- If `r < |V| - 1`, `C_r` cannot intersect both `colorClass (r-1) tu` and `colorClass (r-1) tv`!
  have hr_last : r = Fintype.card V - 1 := by
    by_contra hne
    have hrm1_lt : (r - 1) + 1 < Fintype.card V := by omega
    have hr_lt : r + 1 < Fintype.card V := by omega
    obtain ⟨_, _, A, B, hsp_r, hAm, hBm, hdisj, hCAB, _, hπ1⟩ := splitClass_spec hG hrm1_lt
    have hr_sub : (r - 1) + 1 = r := by omega
    have hCrm1_eq : splitClass hG (r - 1) hrm1_lt = colorClass G (r - 1) u := by
      by_contra hneC
      have hcc_in : colorClass G (r - 1) u ∈ colorPartition G r := by
        rw [← hr_sub, hπ1]
        exact mem_insert_of_mem (mem_insert_of_mem
          (mem_erase.2 ⟨Ne.symm hneC, colorClass_mem_colorPartition _ u⟩))
      have hsame := eq_colorClass_of_mem hcc_in (self_mem_colorClass _ u)
      exact hr_spec (mem_colorClass.1 (hsame ▸ mem_colorClass.2 hprev_eq.symm)).symm
    rw [hr_sub] at hsp_r hAm hBm
    -- Every `x ∈ splitClass (r-1)` has degree `1`, and `A, B` attach into disjoint `π^{r-1}`
    -- classes!
    have hdeg1_C : ∀ x ∈ splitClass hG (r - 1) hrm1_lt, G.degree x = 1 := fun x hx ↦
      (degree_eq_of_mem_colorPartition (by omega) (splitClass_spec hG hrm1_lt).1 hx
        (hCrm1_eq ▸ self_mem_colorClass _ u)).trans hdu
    have hu_AB : u ∈ A ∪ B := hCAB ▸ hCrm1_eq ▸ self_mem_colorClass _ u
    have hv_AB : v ∈ A ∪ B := hCAB ▸ hCrm1_eq ▸ mem_colorClass.2 hprev_eq.symm
    have hnot_same : ∀ X ∈ ({A, B} : Finset _), ¬ (u ∈ X ∧ v ∈ X) := fun X hX ⟨h1, h2⟩ ↦ by
      have hm : X ∈ colorPartition G r := by
        simp only [mem_insert, mem_singleton] at hX; rcases hX with rfl | rfl <;> assumption
      exact hr_spec (mem_colorClass.1 (eq_colorClass_of_mem hm h2 ▸ h1))
    obtain ⟨A', B', hsp', huA, hvB, hA'm, hB'm, hsubAB⟩ :
        ∃ A' B', IsSplitPair G r A' B' ∧ u ∈ A' ∧ v ∈ B' ∧
          A' ∈ colorPartition G r ∧ B' ∈ colorPartition G r ∧
          A' ∪ B' = splitClass hG (r - 1) hrm1_lt := by
      rcases mem_union.1 hu_AB with h1 | h1 <;> rcases mem_union.1 hv_AB with h2 | h2
      · exact (hnot_same A (by simp) ⟨h1, h2⟩).elim
      · exact ⟨A, B, hsp_r, h1, h2, hAm, hBm, hCAB.symm⟩
      · exact ⟨B, A, hsp_r.symm, h1, h2, hBm, hAm, (union_comm B A).trans hCAB.symm⟩
      · exact (hnot_same B (by simp) ⟨h1, h2⟩).elim
    have hnbr_in : ∀ (X : Finset V) (x tx : V), X ∈ colorPartition G r →
        X ⊆ splitClass hG (r - 1) hrm1_lt → x ∈ X → G.neighborFinset x = {tx} →
        ∀ y ∈ X, ∀ z, G.Adj z y → z ∈ colorClass G (r - 1) tx := by
      intro X x tx hXm hXs hx htx y hy z hzy
      have hbal := isBalancedWrt_of_mem_succ (hr_sub.symm ▸ hXm)
        (colorClass_mem_colorPartition (r - 1) tx)
      obtain ⟨_, d, hd⟩ := isBalancedWrt_iff.1 hbal
      have hdx := hd x hx; rw [hdeg_single x tx htx] at hdx
      simp only [self_mem_colorClass, ↓reduceIte] at hdx
      obtain ⟨ty, hty⟩ := card_eq_one.1 (hdeg1_C y (hXs hy))
      have hdy := hd y hy; rw [hdeg_single y ty hty, ← hdx] at hdy
      have hty_in : ty ∈ colorClass G (r - 1) tx := by
        by_cases h : ty ∈ colorClass G (r - 1) tx
        · exact h
        · simp only [h, ↓reduceIte] at hdy; omega
      have hzty : z = ty := mem_singleton.1 (hty ▸ (G.mem_neighborFinset y z).2 hzy.symm)
      exact hzty ▸ hty_in
    -- `splitClass r ∈ π^r` is contained in a single class `D ∈ π^{r-1}`.
    have hCr_m := (splitClass_spec hG hr_lt).1
    obtain ⟨w, hw⟩ := mem_colorPartition_iff.1 hCr_m
    refine (?_ : ∃ D ∈ colorPartition G (r - 1), splitClass hG r hr_lt ⊆ D).elim
      fun D ⟨hDm, hCr_sub⟩ ↦ ?_
    · exact ⟨colorClass G (r - 1) w, colorClass_mem_colorPartition _ w,
        hw ▸ colorClass_subset_of_le (by omega) w⟩
    have hwb := (lem_work_backwards hG hcard hr_lt).2 (by omega) hsp'
    have hu_CrA := (hwb.1 A' hA'm).2 (Or.inl rfl)
    have hu_CrB := (hwb.1 B' hB'm).2 (Or.inr rfl)
    have hzero_bal : ∀ X : Finset V, (∀ z ∈ splitClass hG r hr_lt, ∀ y ∈ X, ¬ G.Adj z y) →
        IsBalancedWrt G (splitClass hG r hr_lt) X := fun X hno ↦
      isBalancedWrt_iff.2 ⟨nonempty_of_mem_colorPartition hCr_m, 0, fun z hz ↦ by
        change (G.neighborFinset z ∩ X).card = 0
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro y hy; obtain ⟨h1, h2⟩ := mem_inter.1 hy
        exact hno z hz y h2 ((G.mem_neighborFinset z y).1 h1)⟩
    by_cases hD_eq : D = colorClass G (r - 1) tu
    · refine not_isBalancedWrt_of_isUnbalancedWrt hu_CrB (hzero_bal B' fun z hz y hy hzy ↦ ?_)
      have hz1 : z ∈ colorClass G (r - 1) tu := hD_eq ▸ hCr_sub hz
      have hz2 : z ∈ colorClass G (r - 1) tv :=
        hnbr_in B' v tv hB'm (hsubAB ▸ subset_union_right) hvB htv y hy z hzy
      exact disjoint_left.1 (disjoint_of_mem_colorPartition (colorClass_mem_colorPartition _ tu)
        (colorClass_mem_colorPartition _ tv) htu_ne_tv) hz1 hz2
    · refine not_isBalancedWrt_of_isUnbalancedWrt hu_CrA (hzero_bal A' fun z hz y hy hzy ↦ ?_)
      have hz2 : z ∈ colorClass G (r - 1) tu :=
        hnbr_in A' u tu hA'm (hsubAB ▸ subset_union_left) huA htu y hy z hzy
      exact disjoint_left.1 (disjoint_of_mem_colorPartition hDm
        (colorClass_mem_colorPartition _ tu) hD_eq) (hCr_sub hz) hz2
  -- Finally, `r = |V| - 1` implies `u` lies in the last splitting pair `P_{nP - 1}`, whose degree
  -- is at least `2` by `ValidLRTemplate.degree_pair_ge_two`!
  obtain ⟨T, hT, e, hpT, hnpT, hmapP, _, _⟩ := exists_validLRTemplate hG hcard
  have hnp_pos : 0 < numPairs hG := hnpT ▸ hT.numPairs_eq.symm ▸ (by have := hT.hnP4; omega)
  let klast : Fin (numPairs hG) := ⟨numPairs hG - 1, by omega⟩
  have hidx_last : pairRound hG + klast.1 = r - 1 := by
    have := hnp_pos; simp only [klast, numPairs_eq_sub] at *; omega
  have hu_in_last : u ∈ tailPair hG klast := by
    obtain ⟨_, _, A, B, _, hAm, hBm, _, hCAB, _, hπ1⟩ :=
      splitClass_spec hG (i := pairRound hG + klast.1) (by omega)
    change tailPair hG klast = A ∪ B at hCAB
    by_contra hnu
    have hcc_in : colorClass G (r - 1) u ∈ colorPartition G r := by
      have heq_r : pairRound hG + klast.1 + 1 = r := by omega
      rw [← heq_r, hπ1]
      refine mem_insert_of_mem (mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_,
        hidx_last.symm ▸ colorClass_mem_colorPartition _ u⟩))
      have hu_sc : u ∈ splitClass hG (pairRound hG + klast.1) (by omega) :=
        e ▸ self_mem_colorClass _ u
      exact hnu hu_sc
    have hsame := eq_colorClass_of_mem hcc_in (self_mem_colorClass _ u)
    exact hr_spec (mem_colorClass.1 (hsame ▸ mem_colorClass.2 hprev_eq.symm)).symm
  have hmap_last := hmapP klast.1
  simp only [klast.2, ↓reduceDIte] at hmap_last
  rw [← hmap_last] at hu_in_last
  obtain ⟨x, hx, hxu⟩ := mem_map.1 hu_in_last
  have hklT : klast.1 < T.nP := hT.numPairs_eq ▸ hnpT.symm ▸ klast.2
  obtain ⟨β, rfl⟩ := (T.mem_pSet_iff hklT).1 hx
  have hge2 := hT.degree_pair_ge_two ⟨klast.1, hklT⟩ β
  have hdeg_iso : G.degree u = T.toGraph.degree (.inl (⟨klast.1, hklT⟩, β)) := by
    rw [← hxu]; exact e.degree_eq _
  omega

/-- No finite long-refinement graph has `degreeSet G = {1, 2 * m}` for any `m : ℕ`. -/
theorem not_isLongRefinement_of_degreeSet_one_even {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (m : ℕ) (hdeg : degreeSet G = {1, 2 * m}) :
    ¬ IsLongRefinement G := by
  classical
  intro hG
  have h1mem : (1 : ℕ) ∈ degreeSet G := hdeg ▸ mem_insert_self _ _
  obtain ⟨v₁, hv₁⟩ := mem_degreeSet.1 h1mem
  have hle1 := card_degree_one_le_one hG
  have heq1 : univ.filter (fun v : V ↦ G.degree v = 1) = {v₁} :=
    eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ v₁, hv₁⟩, fun u hu ↦ by
      by_contra hne
      have : 2 ≤ (univ.filter (fun v : V ↦ G.degree v = 1)).card := by
        rw [← card_pair hne]
        exact card_le_card fun x hx ↦ by
          rcases mem_insert.1 hx with rfl | hx'
          · exact hu
          · rw [mem_singleton.1 hx']; exact mem_filter.2 ⟨mem_univ v₁, hv₁⟩
      omega⟩
  have hodd_eq : univ.filter (fun v : V ↦ Odd (G.degree v)) = {v₁} := by
    rw [← heq1]; ext u; simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun hodd ↦ ?_, fun h1 ↦ h1 ▸ odd_one⟩
    have hmem : G.degree u ∈ ({1, 2 * m} : Finset ℕ) := hdeg ▸ mem_degreeSet.2 ⟨u, rfl⟩
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h1 | h2m
    · exact h1
    · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  have heven : Even (univ.filter (fun v : V ↦ Odd (G.degree v))).card := by
    convert G.even_card_odd_degree_vertices
  rw [hodd_eq, card_singleton] at heven
  exact Nat.not_even_one heven

/-- **Theorem 6.3** (`thm:deg-12-or-14`, `main.tex:1615-1617`): No finite long-refinement graph has
degree set `{1, 2}` or `{1, 4}`. -/
theorem thm_deg_12_or_14 {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (hdeg : degreeSet G = {1, 2} ∨ degreeSet G = {1, 4}) :
    ¬ IsLongRefinement G := by
  rcases hdeg with h12 | h14
  · exact not_isLongRefinement_of_degreeSet_one_even 1 (by simpa using h12)
  · exact not_isLongRefinement_of_degreeSet_one_even 2 (by simpa using h14)

end

end Papers.arxiv_2510_20802
