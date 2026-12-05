module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian M. Musson, "Catalan numbers and a
   conjecture on the maximum composition length of a Kac module", arXiv:2509.10868,
   https://arxiv.org/abs/2509.10868. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10868.WeightCapDiagrams
public import Papers.arxiv_2509_10868.BoundedCaps
public import Papers.arxiv_2509_10868.TallyAndMoves
public import Papers.arxiv_2509_10868.CatalanRecursion
public import Papers.arxiv_2509_10868.LocalExtrema

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Catalan Upper Bound for Matching Sets

This module completes the formalization of Subsection 2.3 (together with Equations `(1.5)`–`(1.6)`)
of Ian M. Musson, *Catalan numbers and a conjecture on the maximum composition length of a Kac
module* (`arXiv:2509.10868`).

## Source correspondence

* `Lemma 2.6`: `legalMove_of_mem_matchingSetAt`, `mem_matchingSetAt_of_legalMove`.
* `Corollary 2.7` (repaired): `mem_matchingSet_iff_legalMove_from_half`.
* `Theorem 2.8` & Eqs. `(1.5)`–`(1.6)`:
  `matchingSet_eq_union`, `disjoint_matchingSetHalf_matchingSetAt`,
  `pairwiseDisjoint_matchingSetAt`, `card_matchingSet_eq_sum`, `card_matchingSet_recursion`.
* `Lemma 2.9` (`\label{Lemmaz}`, repaired) & Catalan upper bound:
  `card_matchingSetStrictlyBounded_rightSplit_le`, `card_matchingSet_le_catalan`,
  `card_matchingSet_leftSplit_le`.
* `Example 2.10`: `leftSplitWeight_standardWeight`,
  `card_matchingSetStrictlyBounded_rightSplit_standardWeight`, `card_matchingSet_standardWeight`.
* `Example 2.11`: `example211Weight`, `example211_legalMoves_empty`,
  `example211_potentialMoves`, `example211_matchingSetHalf_supp_eq`,
  `example211_matchingSetHalf_card`, `example211_matchingSetAt_two_supp_eq`,
  `example211_matchingSetAt_two_card`, `example211_matchingSet_supp_eq`,
  `example211_matchingSet_card`.

## Formalization Notes

* `Corollary 2.7` (`FinalCat.tex`, lines 572–573): omits the trivial move `h = g ∈ ♭_{1/2} f`
  (corresponding to `i = 1/2`, `L_a^a h = h`) and the condition `i ∈ PM f`. The repaired theorem
  `mem_matchingSet_iff_legalMove_from_half` includes `g ∈ matchingSetHalf f hr` and
  `i ∈ potentialMoves f hr`.
* `Lemma 2.9` (`\label{Lemmaz}`, lines 589–591) and `Example 2.10` (lines 593–597): state
  `|♭ f_{R,i}| ≤ C_{i-1}` and `|♭ p_{R,i}| = C_{i-1}` using the unrestricted matching set on
  `(b, a_r]` rather than restricting to `(b, a_r)` and the strictly bounded matching set
  `♭^{<D} f_{R,i}` (`matchingSetStrictlyBounded`).
-/

public section

namespace Papers.arxiv_2509_10868

open Finset

/-! ### Private combinatorial and cap-swap helpers -/

private theorem swapCross_swapCross {g : WeightFn} {a b : ℤ} (hne : a ≠ b) (ha : g a = false)
    (hb : g b = true) : swapCross (swapCross g a b) b a = g := by
  ext x
  simp only [swapCross_apply]
  by_cases hxb : x = b <;> by_cases hxa : x = a <;> simp_all

private theorem exists_odd_index_of_cap (D : CapDiagram) {c : Cap} (hc : c ∈ D.caps) :
    ∃ i : ℕ, 1 ≤ i ∧ c.b = c.e + 1 - 2 * (i : ℤ) := by
  set S := D.caps.filter (fun d => c.b < d.b ∧ d.e < c.e)
  have hIoo : Finset.Ioo c.b c.e = S.image Cap.b ∪ S.image Cap.e := by
    ext x
    simp only [Finset.mem_Ioo, Finset.mem_union, Finset.mem_image, S, Finset.mem_filter]
    constructor
    · rintro ⟨hbx, hxe⟩
      obtain ⟨d, hd, hcov⟩ := D.interior_covered c hc x hbx hxe
      have hne : d ≠ c := by rintro rfl; omega
      have hdisj := Finset.disjoint_left.mp (D.disjoint_endpoints d hd c hc hne)
      have hdb_ne_b : d.b ≠ c.b := fun h =>
        hdisj (Cap.mem_endpoints.mpr (Or.inl rfl)) (Cap.mem_endpoints.mpr (Or.inl h))
      have hde_ne_e : d.e ≠ c.e := fun h =>
        hdisj (Cap.mem_endpoints.mpr (Or.inr rfl)) (Cap.mem_endpoints.mpr (Or.inr h))
      rcases hcov with rfl | rfl
      · refine Or.inl ⟨d, ⟨hd, hbx, ?_⟩, rfl⟩
        by_contra! hge
        exact D.noncrossing c hc d hd ⟨hbx, hxe, lt_of_le_of_ne hge hde_ne_e.symm⟩
      · refine Or.inr ⟨d, ⟨hd, ?_, hxe⟩, rfl⟩
        by_contra! hle
        exact D.noncrossing d hd c hc ⟨lt_of_le_of_ne hle hdb_ne_b, hbx, hxe⟩
    · rintro (⟨d, ⟨_, hb, he⟩, rfl⟩ | ⟨d, ⟨_, hb, he⟩, rfl⟩) <;>
        have := d.lt <;> omega
  have hdisj : Disjoint (S.image Cap.b) (S.image Cap.e) := by
    rw [Finset.disjoint_left]
    intro x hxb hxe
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hxb
    obtain ⟨c₂, hc₂, hc₂e⟩ := Finset.mem_image.mp hxe
    exact Finset.disjoint_left.mp D.disjoint_startSet_endSet
      (CapDiagram.mem_startSet.mpr ⟨c₁, (Finset.mem_filter.mp hc₁).1, rfl⟩)
      (CapDiagram.mem_endSet.mpr ⟨c₂, (Finset.mem_filter.mp hc₂).1, hc₂e⟩)
  have hb_card : (S.image Cap.b).card = S.card :=
    Finset.card_image_of_injOn (D.b_injOn.mono (Finset.filter_subset _ _))
  have he_card : (S.image Cap.e).card = S.card :=
    Finset.card_image_of_injOn (D.e_injOn.mono (Finset.filter_subset _ _))
  have hcard : (Finset.Ioo c.b c.e).card = 2 * S.card := by
    rw [hIoo, Finset.card_union_of_disjoint hdisj, hb_card, he_card, two_mul]
  rw [Int.card_Ioo] at hcard
  have hlt := c.lt
  exact ⟨S.card + 1, Nat.le_add_left 1 S.card, by omega⟩

private theorem cap_endpoints_parity_ne (D : CapDiagram) {c : Cap} (hc : c ∈ D.caps) :
    c.b % 2 ≠ c.e % 2 := by
  obtain ⟨i, _, hi⟩ := exists_odd_index_of_cap D hc
  omega

private theorem supp_subset_supportSet_of_mem_matchingSet {f : WeightFn}
    {g : WeightFn.OfRank f.atypicality} (hg : g ∈ matchingSet f) :
    f.supp ⊆ (capDiagramOfWeight g.1).supportSet := by
  set D := capDiagramOfWeight g.1
  let φ : Cap → ℤ := fun c => if f c.b = true then c.b else c.e
  have hmaps : Set.MapsTo φ (D.caps : Set Cap) ((D.supportSet ∩ f.supp : Finset ℤ) : Set ℤ) := by
    intro c hc
    rw [Finset.mem_coe] at hc ⊢
    have hmatch := CapDiagram.matches_iff.mp (mem_matchingSet.mp hg) c hc
    rw [Finset.mem_inter, CapDiagram.mem_supportSet, WeightFn.mem_supp]
    by_cases hfb : f c.b = true
    · exact ⟨⟨c, hc, Or.inl (by simp [φ, hfb])⟩, by simp [φ, hfb]⟩
    · have hfe : f c.e = true := by
        cases h1 : f c.b <;> cases h2 : f c.e <;> simp_all
      exact ⟨⟨c, hc, Or.inr (by simp [φ, hfb])⟩, by simp [φ, hfb, hfe]⟩
  have hinj : Set.InjOn φ (D.caps : Set Cap) := by
    intro c₁ hc₁ c₂ hc₂ heq
    rw [Finset.mem_coe] at hc₁ hc₂
    by_contra hne
    have hmem₁ : φ c₁ ∈ c₁.endpoints := by
      dsimp only [φ]; split_ifs <;> simp [Cap.mem_endpoints]
    have hmem₂ : φ c₂ ∈ c₂.endpoints := by
      dsimp only [φ]; split_ifs <;> simp [Cap.mem_endpoints]
    exact Finset.disjoint_left.mp (D.disjoint_endpoints c₁ hc₁ c₂ hc₂ hne) hmem₁ (heq ▸ hmem₂)
  have hle : D.caps.card ≤ (D.supportSet ∩ f.supp).card :=
    Finset.card_le_card_of_injOn φ hmaps hinj
  have hcard : D.caps.card = f.supp.card := by
    rw [card_caps_capDiagramOfWeight, g.2, WeightFn.atypicality_def]
  have hinter : D.supportSet ∩ f.supp = f.supp :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (hcard ▸ hle)
  exact hinter ▸ Finset.inter_subset_left

private theorem card_false_Ioo_le_true_of_cap {g : WeightFn} {c₀ : Cap}
    (hc₀ : c₀ ∈ (capDiagramOfWeight g).caps) {x : ℤ} (hx : x ≤ c₀.e) :
    ((Finset.Ioo c₀.b x).filter (fun y => g y = false)).card ≤
      ((Finset.Ioo c₀.b x).filter (fun y => g y = true)).card := by
  set D := capDiagramOfWeight g
  set S := D.caps.filter (fun c => c₀.b < c.b ∧ c.e < x)
  have hsub1 : (Finset.Ioo c₀.b x).filter (fun y => g y = false) ⊆ S.image Cap.e := by
    intro y hy
    rw [Finset.mem_filter, Finset.mem_Ioo] at hy
    have hy_not : y ∉ g.supp := by rw [WeightFn.mem_supp, hy.2]; decide
    obtain ⟨c, hc, hcb, rfl⟩ :=
      ((capDiagramOfWeight_end_minimal hc₀).2 y hy.1.1 (lt_of_lt_of_le hy.1.2 hx)).resolve_left
        hy_not
    exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hcb, hy.1.2⟩, rfl⟩
  have hsub2 : S.image Cap.b ⊆ (Finset.Ioo c₀.b x).filter (fun y => g y = true) := by
    intro z hz
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_filter] at hc
    have hsupp : c.b ∈ g.supp :=
      startSet_capDiagramOfWeight g ▸ CapDiagram.mem_startSet.mpr ⟨c, hc.1, rfl⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨hc.2.1, lt_trans c.lt hc.2.2⟩, WeightFn.mem_supp.mp hsupp⟩
  have he : (S.image Cap.e).card = S.card :=
    Finset.card_image_of_injOn (D.e_injOn.mono (Finset.filter_subset _ _))
  have hb : (S.image Cap.b).card = S.card :=
    Finset.card_image_of_injOn (D.b_injOn.mono (Finset.filter_subset _ _))
  exact le_trans (Finset.card_le_card hsub1) (by rw [he, ← hb]; exact Finset.card_le_card hsub2)

private theorem card_true_Ioo_le_false_of_lt {g : WeightFn} {b e' : ℤ}
    (hno : ∀ c ∈ (capDiagramOfWeight g).caps, b < c.b → c.b < e' → c.e < e') :
    ((Finset.Ioo b e').filter (fun y => g y = true)).card ≤
      ((Finset.Ioo b e').filter (fun y => g y = false)).card := by
  set D := capDiagramOfWeight g
  set T := D.caps.filter (fun c => b < c.b ∧ c.e < e')
  have hsub1 : (Finset.Ioo b e').filter (fun y => g y = true) ⊆ T.image Cap.b := by
    intro z hz
    rw [Finset.mem_filter, Finset.mem_Ioo] at hz
    have hz_st : z ∈ D.startSet := startSet_capDiagramOfWeight g ▸ WeightFn.mem_supp.mpr hz.2
    obtain ⟨c, hc, rfl⟩ := CapDiagram.mem_startSet.mp hz_st
    exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hz.1.1, hno c hc hz.1.1 hz.1.2⟩, rfl⟩
  have hsub2 : T.image Cap.e ⊆ (Finset.Ioo b e').filter (fun y => g y = false) := by
    intro y hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_filter] at hc
    have hnot : c.e ∉ g.supp := (capDiagramOfWeight_end_minimal hc.1).1.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨lt_trans hc.2.1 c.lt, hc.2.2⟩,
      Bool.eq_false_iff.mpr (mt WeightFn.mem_supp.mpr hnot)⟩
  have hb : (T.image Cap.b).card = T.card :=
    Finset.card_image_of_injOn (D.b_injOn.mono (Finset.filter_subset _ _))
  have he : (T.image Cap.e).card = T.card :=
    Finset.card_image_of_injOn (D.e_injOn.mono (Finset.filter_subset _ _))
  exact le_trans (Finset.card_le_card hsub1) (by rw [hb, ← he]; exact Finset.card_le_card hsub2)

private theorem isLegalMove_swapCross_of_cap {g : WeightFn} {b a : ℤ} (hba : b < a)
    (hc₀ : (⟨b, a, hba⟩ : Cap) ∈ (capDiagramOfWeight g).caps) :
    IsLegalMove (swapCross g a b) b a := by
  set D := capDiagramOfWeight g
  set c₀ : Cap := ⟨b, a, hba⟩
  have hh_b : swapCross g a b b = false := by simp [swapCross_apply, ne_of_lt hba]
  have hh_a : swapCross g a b a = true := by simp [swapCross_apply]
  have hagree : ∀ y ∈ Finset.Ioo b a, swapCross g a b y = g y := by
    intro y hy
    rw [Finset.mem_Ioo] at hy
    rw [swapCross_apply, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  have hno : ∀ c ∈ D.caps, b < c.b → c.b < a → c.e < a := by
    intro c hc hbc hca
    have hne : c ≠ c₀ := by rintro rfl; exact (ne_of_lt hbc) rfl
    have hdisj := Finset.disjoint_left.mp (D.disjoint_endpoints c hc c₀ hc₀ hne)
    have hce_ne : c.e ≠ a := fun h =>
      hdisj (Cap.mem_endpoints.mpr (Or.inr rfl)) (Cap.mem_endpoints.mpr (Or.inr h))
    by_contra! hge
    exact D.noncrossing c₀ hc₀ c hc ⟨hbc, hca, lt_of_le_of_ne hge hce_ne.symm⟩
  have hbal_g : IsBalanced g b a := (isBalanced_iff g b a).mpr
    (le_antisymm (card_true_Ioo_le_false_of_lt hno)
      (card_false_Ioo_le_true_of_cap (c₀ := c₀) hc₀ le_rfl))
  have hbal_h : IsBalanced (swapCross g a b) b a := by
    have h1 : (Finset.Ioo b a).filter (fun y => swapCross g a b y = true) =
        (Finset.Ioo b a).filter (fun y => g y = true) :=
      Finset.filter_congr fun y hy => by rw [hagree y hy]
    have h2 : (Finset.Ioo b a).filter (fun y => swapCross g a b y = false) =
        (Finset.Ioo b a).filter (fun y => g y = false) :=
      Finset.filter_congr fun y hy => by rw [hagree y hy]
    rw [isBalanced_iff, h1, h2]
    exact (isBalanced_iff g b a).mp hbal_g
  rw [isLegalMove_iff, isPotentialMove_iff]
  refine ⟨⟨hba, hh_b, hh_a, hbal_h⟩, fun x hx => ?_⟩
  have hsub : Finset.Ioo b x ⊆ Finset.Ioo b a := fun y hy =>
    Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioo.mp hy).1,
      lt_of_lt_of_le (Finset.mem_Ioo.mp hy).2 (Finset.mem_Ioc.mp hx).2⟩
  have h1 : (Finset.Ioo b x).filter (fun y => swapCross g a b y = false) =
      (Finset.Ioo b x).filter (fun y => g y = false) :=
    Finset.filter_congr fun y hy => by rw [hagree y (hsub hy)]
  have h2 : (Finset.Ioo b x).filter (fun y => swapCross g a b y = true) =
      (Finset.Ioo b x).filter (fun y => g y = true) :=
    Finset.filter_congr fun y hy => by rw [hagree y (hsub hy)]
  rw [h1, h2]
  exact card_false_Ioo_le_true_of_cap (c₀ := c₀) hc₀ (Finset.mem_Ioc.mp hx).2

private def mapCapToHalf (b a : ℤ) (c : Cap) : Cap :=
  if c.b = b ∧ c.e = a then ⟨a, a + 1, by omega⟩
  else if h : c.b < b ∧ c.e = a + 1 then ⟨c.b, b, h.1⟩
  else c

private def mapCapToAt (b a : ℤ) (hba : b < a) (c : Cap) : Cap :=
  if c.b = a ∧ c.e = a + 1 then ⟨b, a, hba⟩
  else if h : c.b < b ∧ c.e = b then ⟨c.b, a + 1, by omega⟩
  else c

private theorem endpoints_eq_map_swap {c d : Cap} {σ : ℤ ≃ ℤ}
    (h : (d.b = σ c.b ∧ d.e = σ c.e) ∨ (d.b = σ c.e ∧ d.e = σ c.b)) :
    d.endpoints = c.endpoints.map σ.toEmbedding := by
  ext x
  simp only [Cap.mem_endpoints, Finset.mem_map, Equiv.coe_toEmbedding]
  rcases h with ⟨hb, he⟩ | ⟨hb, he⟩
  · exact ⟨fun h => h.elim (fun h => ⟨c.b, Or.inl rfl, h ▸ hb.symm⟩)
        (fun h => ⟨c.e, Or.inr rfl, h ▸ he.symm⟩),
      fun ⟨y, hy, hyx⟩ => hy.elim (fun h => Or.inl (by rw [← hyx, h, ← hb]))
        (fun h => Or.inr (by rw [← hyx, h, ← he]))⟩
  · exact ⟨fun h => h.elim (fun h => ⟨c.e, Or.inr rfl, h ▸ hb.symm⟩)
        (fun h => ⟨c.b, Or.inl rfl, h ▸ he.symm⟩),
      fun ⟨y, hy, hyx⟩ => hy.elim (fun h => Or.inr (by rw [← hyx, h, ← he]))
        (fun h => Or.inl (by rw [← hyx, h, ← hb]))⟩

private theorem mem_endpoints_iff_swap {c d : Cap} {b a x : ℤ}
    (h : d.endpoints = c.endpoints.map (Equiv.swap b (a + 1)).toEmbedding) :
    x ∈ d.endpoints ↔ Equiv.swap b (a + 1) x ∈ c.endpoints := by
  rw [h, Finset.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx]; simpa using hy,
    fun hx => ⟨Equiv.swap b (a + 1) x, hx, by simp⟩⟩

private theorem classify_cap_at {D : CapDiagram} {b a : ℤ} (hba : b < a)
    (hc₀ : (⟨b, a, hba⟩ : Cap) ∈ D.caps) (hle : ∀ c ∈ D.caps, c.b ≤ a)
    {c : Cap} (hc : c ∈ D.caps) :
    (c.b = b ∧ c.e = a) ∨ (b < c.b ∧ c.e < a) ∨ (c.b < b ∧ c.e < b) ∨
      (c.b < b ∧ c.e = a + 1) ∨ (c.b < b ∧ a + 1 < c.e) := by
  by_cases heq : c = ⟨b, a, hba⟩
  · subst heq; exact Or.inl ⟨rfl, rfl⟩
  · have hdisj := Finset.disjoint_left.mp (D.disjoint_endpoints c hc ⟨b, a, hba⟩ hc₀ heq)
    have hbb : c.b ≠ b := fun h =>
      hdisj (Cap.mem_endpoints.mpr (Or.inl rfl)) (Cap.mem_endpoints.mpr (Or.inl h))
    have hba' : c.b ≠ a := fun h =>
      hdisj (Cap.mem_endpoints.mpr (Or.inl rfl)) (Cap.mem_endpoints.mpr (Or.inr h))
    have heb : c.e ≠ b := fun h =>
      hdisj (Cap.mem_endpoints.mpr (Or.inr rfl)) (Cap.mem_endpoints.mpr (Or.inl h))
    have hea : c.e ≠ a := fun h =>
      hdisj (Cap.mem_endpoints.mpr (Or.inr rfl)) (Cap.mem_endpoints.mpr (Or.inr h))
    have hca := hle c hc
    rcases lt_or_gt_of_ne hbb with hlt | hgt
    · have hnot : ¬ (b < c.e ∧ c.e < a) := fun h =>
        D.noncrossing c hc ⟨b, a, hba⟩ hc₀ ⟨hlt, h.1, h.2⟩
      omega
    · have hlt : c.b < a := lt_of_le_of_ne hca hba'
      have hnot : ¬ a < c.e := fun h =>
        D.noncrossing ⟨b, a, hba⟩ hc₀ c hc ⟨hgt, hlt, h⟩
      exact Or.inr (Or.inl ⟨hgt, by omega⟩)

private theorem no_gt_end_of_isLegalMove {h : WeightFn} {b a : ℤ}
    (hc₁ : (⟨a, a + 1, by omega⟩ : Cap) ∈ (capDiagramOfWeight h).caps)
    (_hle : ∀ c ∈ (capDiagramOfWeight h).caps, c.b ≤ a) (hleg : IsLegalMove h b a) :
    (∀ c ∈ (capDiagramOfWeight h).caps, b < c.b → c.b < a → c.e < a) ∧
      (∀ c ∈ (capDiagramOfWeight h).caps, c.b < b → ¬ (b < c.e ∧ c.e < a)) := by
  set D := capDiagramOfWeight h
  have hcase1 : ∀ c ∈ D.caps, b < c.b → c.b < a → c.e < a := by
    intro c hc hbc hca
    have hne : c ≠ ⟨a, a + 1, by omega⟩ := by
      intro heq; have := congrArg Cap.b heq; dsimp at this; omega
    have hdisj := Finset.disjoint_left.mp (D.disjoint_endpoints c hc _ hc₁ hne)
    have hea : c.e ≠ a := fun h' =>
      hdisj (Cap.mem_endpoints.mpr (Or.inr rfl)) (Cap.mem_endpoints.mpr (Or.inl h'))
    have hea1 : c.e ≠ a + 1 := fun h' =>
      hdisj (Cap.mem_endpoints.mpr (Or.inr rfl)) (Cap.mem_endpoints.mpr (Or.inr h'))
    by_contra! hge
    have h1 := ((isLegalMove_iff_tallyAt a h b a).mp hleg).2 c.b (Finset.mem_Ioc.mpr ⟨hbc, hca.le⟩)
    have h2 : 0 ≤ tallyAt a h (a - 1) - tallyAt a h c.b := by
      rw [tallyAt_sub_eq_cross_sub_dot a h hca]
      have hle_c := card_false_Ioo_le_true_of_cap hc (by omega : a ≤ c.e)
      omega
    have hcb_true : h c.b = true := WeightFn.mem_supp.mp
      (startSet_capDiagramOfWeight h ▸ CapDiagram.mem_startSet.mpr ⟨c, hc, rfl⟩)
    have hpred := tallyAt_pred a h c.b
    simp [hcb_true] at hpred
    have hbal := (isBalanced_iff_tallyAt a h (lt_trans hbc hca)).mp
      ((isPotentialMove_iff _ _ _).mp ((isLegalMove_iff h b a).mp hleg).1).2.2.2
    omega
  refine ⟨hcase1, fun c hc hcb ⟨hbe, hea⟩ => ?_⟩
  have hleg_x := ((isLegalMove_iff h b a).mp hleg).2 (c.e + 1)
    (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
  set T'' := D.caps.filter (fun d => b < d.b ∧ d.e < c.e)
  have hsub1 : (Finset.Ioo b (c.e + 1)).filter (fun w => h w = true) ⊆ T''.image Cap.b := by
    intro z hz
    rw [Finset.mem_filter, Finset.mem_Ioo] at hz
    have hz_st : z ∈ D.startSet := startSet_capDiagramOfWeight h ▸ WeightFn.mem_supp.mpr hz.2
    obtain ⟨d, hd, rfl⟩ := CapDiagram.mem_startSet.mp hz_st
    have hne : d ≠ c := by rintro rfl; omega
    have hdisj := Finset.disjoint_left.mp (D.disjoint_endpoints d hd c hc hne)
    have hde_ne : d.e ≠ c.e := fun h' =>
      hdisj (Cap.mem_endpoints.mpr (Or.inr rfl)) (Cap.mem_endpoints.mpr (Or.inr h'))
    have hdb_ne : d.b ≠ c.e := fun h' =>
      hdisj (Cap.mem_endpoints.mpr (Or.inl rfl)) (Cap.mem_endpoints.mpr (Or.inr h'))
    have hde_lt : d.e < c.e := by
      by_contra! hge
      exact D.noncrossing c hc d hd ⟨by omega, by omega, lt_of_le_of_ne hge hde_ne.symm⟩
    exact Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, hz.1.1, hde_lt⟩, rfl⟩
  have hsub2 : T''.image Cap.e ⊆ ((Finset.Ioo b (c.e + 1)).filter (fun w => h w = false)).erase
      c.e := by
    intro y hy
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_filter] at hd
    have hnot : d.e ∉ h.supp := (capDiagramOfWeight_end_minimal hd.1).1.1
    rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨ne_of_lt hd.2.2, ⟨lt_trans hd.2.1 d.lt, by omega⟩,
      Bool.eq_false_iff.mpr (mt WeightFn.mem_supp.mpr hnot)⟩
  have hb : (T''.image Cap.b).card = T''.card :=
    Finset.card_image_of_injOn (D.b_injOn.mono (Finset.filter_subset _ _))
  have he : (T''.image Cap.e).card = T''.card :=
    Finset.card_image_of_injOn (D.e_injOn.mono (Finset.filter_subset _ _))
  have hlt : ((Finset.Ioo b (c.e + 1)).filter (fun w => h w = true)).card ≤
      (((Finset.Ioo b (c.e + 1)).filter (fun w => h w = false)).erase c.e).card :=
    le_trans (Finset.card_le_card hsub1) (by rw [hb, ← he]; exact Finset.card_le_card hsub2)
  have hce_not : c.e ∉ h.supp := (capDiagramOfWeight_end_minimal hc).1.1
  have hce_mem : c.e ∈ (Finset.Ioo b (c.e + 1)).filter (fun w => h w = false) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hbe, by omega⟩,
      Bool.eq_false_iff.mpr (mt WeightFn.mem_supp.mpr hce_not)⟩
  rw [Finset.card_erase_of_mem hce_mem] at hlt
  have hpos : 0 < ((Finset.Ioo b (c.e + 1)).filter (fun w => h w = false)).card :=
    Finset.card_pos.mpr ⟨c.e, hce_mem⟩
  omega

private theorem classify_cap_half {h : WeightFn} {b a : ℤ} (hba : b < a)
    (hc₁ : (⟨a, a + 1, by omega⟩ : Cap) ∈ (capDiagramOfWeight h).caps)
    (hle : ∀ c ∈ (capDiagramOfWeight h).caps, c.b ≤ a) (hleg : IsLegalMove h b a)
    {c : Cap} (hc : c ∈ (capDiagramOfWeight h).caps) :
    (c.b = a ∧ c.e = a + 1) ∨ (b < c.b ∧ c.e < a) ∨ (c.b < b ∧ c.e < b) ∨
      (c.b < b ∧ c.e = b) ∨ (c.b < b ∧ a + 1 < c.e) := by
  set D := capDiagramOfWeight h
  have hno := no_gt_end_of_isLegalMove hc₁ hle hleg
  by_cases heq : c = ⟨a, a + 1, by omega⟩
  · subst heq; exact Or.inl ⟨rfl, rfl⟩
  · have hdisj := Finset.disjoint_left.mp (D.disjoint_endpoints c hc ⟨a, a + 1, by omega⟩ hc₁ heq)
    have hba' : c.b ≠ a := fun h' =>
      hdisj (Cap.mem_endpoints.mpr (Or.inl rfl)) (Cap.mem_endpoints.mpr (Or.inl h'))
    have hea : c.e ≠ a := fun h' =>
      hdisj (Cap.mem_endpoints.mpr (Or.inr rfl)) (Cap.mem_endpoints.mpr (Or.inl h'))
    have hea1 : c.e ≠ a + 1 := fun h' =>
      hdisj (Cap.mem_endpoints.mpr (Or.inr rfl)) (Cap.mem_endpoints.mpr (Or.inr h'))
    have hcb_ne_b : c.b ≠ b := fun h' => by
      have hmem : b ∈ h.supp :=
        startSet_capDiagramOfWeight h ▸ CapDiagram.mem_startSet.mpr ⟨c, hc, h'⟩
      have hhb := ((isPotentialMove_iff _ _ _).mp ((isLegalMove_iff h b a).mp hleg).1).2.1
      rw [WeightFn.mem_supp.mp hmem] at hhb; cases hhb
    have hca := hle c hc
    rcases lt_or_gt_of_ne hcb_ne_b with hlt | hgt
    · have hnot := hno.2 c hc hlt; omega
    · exact Or.inr (Or.inl ⟨hgt, hno.1 c hc hgt (by omega)⟩)

private theorem swapCapsToHalf_diagram {f : WeightFn} (hr : 0 < f.atypicality) {i : ℕ}
    {g : WeightFn.OfRank f.atypicality} (hg : g ∈ matchingSetAt f hr i) :
    (capDiagramOfWeight (swapCross g.1 (f.maxCross hr) (f.maxCross hr + 1 - 2 * (i : ℤ)))).Matches
        f ∧
      (⟨f.maxCross hr, f.maxCross hr + 1, by omega⟩ : Cap) ∈
        (capDiagramOfWeight
          (swapCross g.1 (f.maxCross hr) (f.maxCross hr + 1 - 2 * (i : ℤ)))).caps := by
  set a := f.maxCross hr
  set b := a + 1 - 2 * (i : ℤ)
  have hi : i ∈ potentialMoves f hr := mem_potentialMoves_of_mem_matchingSetAt hg
  have hm := (isPotentialMove_iff _ _ _).mp (mem_potentialMoves.mp hi)
  have hba : b < a := hm.1
  obtain ⟨hgm, c₀, hc₀, hc₀b, hc₀e⟩ := mem_matchingSetAt.mp hg
  have hc₀_eq : c₀ = ⟨b, a, hba⟩ := Cap.ext hc₀b hc₀e
  rw [hc₀_eq] at hc₀
  set D := capDiagramOfWeight g.1
  have hle : ∀ c ∈ D.caps, c.b ≤ a := fun c hc =>
    mem_supp_le_maxCross_of_mem_matchingSet hr hgm
      (startSet_capDiagramOfWeight g.1 ▸ CapDiagram.mem_startSet.mpr ⟨c, hc, rfl⟩)
  let φ := mapCapToHalf b a
  have hφ_cases : ∀ {c : Cap}, c ∈ D.caps →
      (c.b = b ∧ c.e = a ∧ φ c = ⟨a, a + 1, by omega⟩) ∨
      (b < c.b ∧ c.e < a ∧ φ c = c) ∨
      (c.b < b ∧ c.e < b ∧ φ c = c) ∨
      (∃ h1 : c.b < b, c.e = a + 1 ∧ φ c = ⟨c.b, b, h1⟩) ∨
      (c.b < b ∧ a + 1 < c.e ∧ φ c = c) := by
    intro c hc
    rcases classify_cap_at hba hc₀ hle hc with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2, by
        dsimp only [φ, mapCapToHalf]; split_ifs <;> first | rfl | (exfalso; omega)⟩
    · exact Or.inr (Or.inl ⟨h1, h2, by
        dsimp only [φ, mapCapToHalf]; split_ifs <;> first | rfl | (exfalso; omega)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, by
        dsimp only [φ, mapCapToHalf]; split_ifs <;> first | rfl | (exfalso; omega)⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, by
        dsimp only [φ, mapCapToHalf]; split_ifs <;> first | rfl | (exfalso; omega)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, by
        dsimp only [φ, mapCapToHalf]; split_ifs <;> first | rfl | (exfalso; omega)⟩)))
  let σ : ℤ ≃ ℤ := Equiv.swap b (a + 1)
  have hφ_ep : ∀ {c : Cap}, c ∈ D.caps → (φ c).endpoints = c.endpoints.map σ.toEmbedding := by
    intro c hc; refine endpoints_eq_map_swap ?_; have hlt := c.lt
    rcases hφ_cases hc with ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩ |
        ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩ <;> rw [heq]
    · refine Or.inr ⟨?_, ?_⟩ <;> dsimp only [σ]
      · rw [h2, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      · rw [h1, Equiv.swap_apply_left]
    · exact Or.inl ⟨(Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)).symm,
        (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)).symm⟩
    · exact Or.inl ⟨(Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)).symm,
        (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)).symm⟩
    · refine Or.inl ⟨by dsimp only; exact (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)).symm,
        ?_⟩
      dsimp only [σ]; rw [h2, Equiv.swap_apply_right]
    · exact Or.inl ⟨(Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)).symm,
        (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)).symm⟩
  have hdisj_ep : ∀ c₁ ∈ D.caps.image φ, ∀ c₂ ∈ D.caps.image φ,
      c₁ ≠ c₂ → Disjoint c₁.endpoints c₂.endpoints := by
    intro c₁' hc₁' c₂' hc₂' hne
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hc₁'
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hc₂'
    rw [hφ_ep hc₁, hφ_ep hc₂, Finset.disjoint_map]
    exact D.disjoint_endpoints c₁ hc₁ c₂ hc₂ (fun h => hne (congrArg φ h))
  have hnoncross : ∀ c₁ ∈ D.caps.image φ, ∀ c₂ ∈ D.caps.image φ,
      ¬ (c₁.b < c₂.b ∧ c₂.b < c₁.e ∧ c₁.e < c₂.e) := by
    intro c₁' hc₁' c₂' hc₂' ⟨h1, h2, h3⟩
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hc₁'
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hc₂'
    rcases hφ_cases hc₁ with ⟨_, _, heq1⟩ | ⟨_, _, heq1⟩ | ⟨_, _, heq1⟩ |
        ⟨_, _, heq1⟩ | ⟨_, _, heq1⟩ <;>
      rcases hφ_cases hc₂ with ⟨_, _, heq2⟩ | ⟨_, _, heq2⟩ | ⟨_, _, heq2⟩ |
          ⟨_, _, heq2⟩ | ⟨_, _, heq2⟩ <;>
      rw [heq1] at h1 h2 h3 <;> rw [heq2] at h1 h2 h3 <;> try dsimp only at h1 h2 h3
    all_goals first | omega | exact D.noncrossing c₁ hc₁ c₂ hc₂ ⟨by omega, by omega, by omega⟩
  have hcov : ∀ c' ∈ D.caps.image φ, ∀ x : ℤ, c'.b < x → x < c'.e →
      ∃ d' ∈ D.caps.image φ, x = d'.b ∨ x = d'.e := by
    intro c' hc' x hbx hxe
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    by_cases hxa : x = a
    · refine ⟨φ ⟨b, a, hba⟩, Finset.mem_image_of_mem _ hc₀, ?_⟩
      have h0 : φ ⟨b, a, hba⟩ = ⟨a, a + 1, by omega⟩ := by
        dsimp only [φ, mapCapToHalf]; split_ifs <;> first | rfl | (exfalso; omega)
      rw [h0, hxa]; exact Or.inl rfl
    · by_cases hxa1 : x = a + 1
      · refine ⟨φ ⟨b, a, hba⟩, Finset.mem_image_of_mem _ hc₀, ?_⟩
        have h0 : φ ⟨b, a, hba⟩ = ⟨a, a + 1, by omega⟩ := by
          dsimp only [φ, mapCapToHalf]; split_ifs <;> first | rfl | (exfalso; omega)
        rw [h0, hxa1]; exact Or.inr rfl
      · by_cases hxb : x = b
        · have hcx : c.b < a + 1 ∧ a + 1 < c.e := by
            rcases hφ_cases hc with ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ |
                ⟨_, _, heq⟩ | ⟨_, _, heq⟩ <;> rw [heq] at hbx hxe <;>
              (try dsimp only at hbx hxe) <;> exact ⟨by omega, by omega⟩
          obtain ⟨d, hd, hdx⟩ := D.interior_covered c hc (a + 1) hcx.1 hcx.2
          refine ⟨φ d, Finset.mem_image_of_mem _ hd, Cap.mem_endpoints.mp ?_⟩
          rw [mem_endpoints_iff_swap (hφ_ep hd), hxb, Equiv.swap_apply_left]
          exact Cap.mem_endpoints.mpr hdx
        · have hcx : c.b < x ∧ x < c.e := by
            rcases hφ_cases hc with ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ |
                ⟨_, _, heq⟩ | ⟨_, _, heq⟩ <;> rw [heq] at hbx hxe <;>
              (try dsimp only at hbx hxe) <;> exact ⟨by omega, by omega⟩
          obtain ⟨d, hd, hdx⟩ := D.interior_covered c hc x hcx.1 hcx.2
          refine ⟨φ d, Finset.mem_image_of_mem _ hd, Cap.mem_endpoints.mp ?_⟩
          rw [mem_endpoints_iff_swap (hφ_ep hd), Equiv.swap_apply_of_ne_of_ne hxb hxa1]
          exact Cap.mem_endpoints.mpr hdx
  let D' : CapDiagram :=
    { caps := D.caps.image φ
      disjoint_endpoints := hdisj_ep
      noncrossing := hnoncross
      interior_covered := hcov }
  have hD'_start : D'.startSet = (swapCross g.1 a b).supp := by
    ext x
    simp only [CapDiagram.mem_startSet, D', Finset.mem_image, supp_swapCross, Finset.mem_insert,
      Finset.mem_erase, ← startSet_capDiagramOfWeight g.1]
    constructor
    · rintro ⟨c', ⟨c, hc, rfl⟩, rfl⟩
      rcases hφ_cases hc with ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ |
          ⟨_, _, heq⟩ | ⟨_, _, heq⟩ <;> rw [heq] <;> try dsimp only
      · exact Or.inl rfl
      all_goals exact Or.inr ⟨by omega, ⟨c, hc, rfl⟩⟩
    · rintro (rfl | ⟨hxb, ⟨c, hc, rfl⟩⟩)
      · exact ⟨φ ⟨b, a, hba⟩, ⟨⟨b, a, hba⟩, hc₀, rfl⟩, by
          dsimp only [φ, mapCapToHalf]; split_ifs <;> first | rfl | (exfalso; omega)⟩
      · refine ⟨φ c, ⟨c, hc, rfl⟩, ?_⟩
        rcases hφ_cases hc with ⟨h1, _, _⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ |
            ⟨_, _, heq⟩ | ⟨_, _, heq⟩
        · exact absurd h1 hxb
        all_goals rw [heq]
  have hcap_eq : capDiagramOfWeight (swapCross g.1 a b) = D' := by
    rw [← WeightFn.ofFinset_supp (swapCross g.1 a b), ← hD'_start,
      capDiagramOfWeight_ofFinset_startSet]
  rw [hcap_eq]
  refine ⟨CapDiagram.matches_iff.mpr fun c' hc' => ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    have hcm := CapDiagram.matches_iff.mp (mem_matchingSet.mp hgm) c hc
    have hfa : f a = true := WeightFn.maxCross_eq_true f hr
    have hfa1 : f (a + 1) = false := by
      by_contra hne
      have := WeightFn.le_maxCross_of_mem_supp hr
        (WeightFn.mem_supp.mpr (Bool.eq_true_of_not_eq_false hne))
      omega
    have hfb : f b = false := hm.2.1
    rcases hφ_cases hc with ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ |
        ⟨_, hce, heq⟩ | ⟨_, _, heq⟩ <;> rw [heq] <;> try dsimp only
    · rw [hfa, hfa1]; decide
    · exact hcm
    · exact hcm
    · rw [hce, hfa1] at hcm; rwa [hfb]
    · exact hcm
  · exact Finset.mem_image.mpr ⟨⟨b, a, hba⟩, hc₀, by
      dsimp only [φ, mapCapToHalf]; simp [a]⟩

private theorem swapCapsToAt_diagram {f : WeightFn} (hr : 0 < f.atypicality) {i : ℕ}
    (hi : i ∈ potentialMoves f hr) {h : WeightFn.OfRank f.atypicality}
    (hh : h ∈ matchingSetHalf f hr)
    (hleg : IsLegalMove h.1 (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr)) :
    (capDiagramOfWeight
        (swapCross h.1 (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr))).Matches f ∧
      ∃ c ∈ (capDiagramOfWeight
          (swapCross h.1 (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr))).caps,
        c.b = f.maxCross hr + 1 - 2 * (i : ℤ) ∧ c.e = f.maxCross hr := by
  set a := f.maxCross hr
  set b := a + 1 - 2 * (i : ℤ)
  have hm := (isPotentialMove_iff _ _ _).mp (mem_potentialMoves.mp hi)
  have hba : b < a := hm.1
  obtain ⟨hhm, hc₁⟩ := mem_matchingSetHalf.mp hh
  change (⟨a, a + 1, by omega⟩ : Cap) ∈ (capDiagramOfWeight h.1).caps at hc₁
  set D' := capDiagramOfWeight h.1
  have hle : ∀ c ∈ D'.caps, c.b ≤ a := fun c hc =>
    mem_supp_le_maxCross_of_mem_matchingSet hr hhm
      (startSet_capDiagramOfWeight h.1 ▸ CapDiagram.mem_startSet.mpr ⟨c, hc, rfl⟩)
  have hno := no_gt_end_of_isLegalMove hc₁ hle hleg
  let ψ := mapCapToAt b a hba
  have hψ_cases : ∀ {c : Cap}, c ∈ D'.caps →
      (c.b = a ∧ c.e = a + 1 ∧ ψ c = ⟨b, a, hba⟩) ∨
      (b < c.b ∧ c.e < a ∧ ψ c = c) ∨
      (c.b < b ∧ c.e < b ∧ ψ c = c) ∨
      (∃ h1 : c.b < b, c.e = b ∧ ψ c = ⟨c.b, a + 1, by omega⟩) ∨
      (c.b < b ∧ a + 1 < c.e ∧ ψ c = c) := by
    intro c hc
    rcases classify_cap_half hba hc₁ hle hleg hc with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2, by
        dsimp only [ψ, mapCapToAt]; split_ifs <;> first | rfl | (exfalso; omega)⟩
    · exact Or.inr (Or.inl ⟨h1, h2, by
        dsimp only [ψ, mapCapToAt]; split_ifs <;> first | rfl | (exfalso; omega)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, by
        dsimp only [ψ, mapCapToAt]; split_ifs <;> first | rfl | (exfalso; omega)⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, by
        dsimp only [ψ, mapCapToAt]; split_ifs <;> first | rfl | (exfalso; omega)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, by
        dsimp only [ψ, mapCapToAt]; split_ifs <;> first | rfl | (exfalso; omega)⟩)))
  let σ : ℤ ≃ ℤ := Equiv.swap b (a + 1)
  have hψ_ep : ∀ {c : Cap}, c ∈ D'.caps → (ψ c).endpoints = c.endpoints.map σ.toEmbedding := by
    intro c hc; refine endpoints_eq_map_swap ?_; have hlt := c.lt
    rcases hψ_cases hc with ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩ |
        ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩ <;> rw [heq]
    · refine Or.inr ⟨?_, ?_⟩ <;> dsimp only [σ]
      · rw [h2, Equiv.swap_apply_right]
      · rw [h1, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    · exact Or.inl ⟨(Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)).symm,
        (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)).symm⟩
    · exact Or.inl ⟨(Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)).symm,
        (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)).symm⟩
    · refine Or.inl ⟨by dsimp only; exact (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)).symm,
        ?_⟩
      dsimp only [σ]; rw [h2, Equiv.swap_apply_left]
    · exact Or.inl ⟨(Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)).symm,
        (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)).symm⟩
  have hdisj_ep : ∀ c₁ ∈ D'.caps.image ψ, ∀ c₂ ∈ D'.caps.image ψ,
      c₁ ≠ c₂ → Disjoint c₁.endpoints c₂.endpoints := by
    intro c₁' hc₁' c₂' hc₂' hne
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hc₁'
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hc₂'
    rw [hψ_ep hc₁, hψ_ep hc₂, Finset.disjoint_map]
    exact D'.disjoint_endpoints c₁ hc₁ c₂ hc₂ (fun h' => hne (congrArg ψ h'))
  have hnoncross : ∀ c₁ ∈ D'.caps.image ψ, ∀ c₂ ∈ D'.caps.image ψ,
      ¬ (c₁.b < c₂.b ∧ c₂.b < c₁.e ∧ c₁.e < c₂.e) := by
    intro c₁' hc₁' c₂' hc₂' ⟨h1, h2, h3⟩
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hc₁'
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hc₂'
    rcases hψ_cases hc₁ with ⟨_, _, heq1⟩ | ⟨_, _, heq1⟩ | ⟨_, _, heq1⟩ |
        ⟨_, _, heq1⟩ | ⟨_, _, heq1⟩ <;>
      rcases hψ_cases hc₂ with ⟨_, _, heq2⟩ | ⟨_, _, heq2⟩ | ⟨_, _, heq2⟩ |
          ⟨_, _, heq2⟩ | ⟨_, _, heq2⟩ <;>
      rw [heq1] at h1 h2 h3 <;> rw [heq2] at h1 h2 h3 <;> try dsimp only at h1 h2 h3
    all_goals first | omega | exact D'.noncrossing c₁ hc₁ c₂ hc₂ ⟨by omega, by omega, by omega⟩
  have hioo_cov : ∀ x : ℤ, b < x → x < a → ∃ d ∈ D'.caps, x ∈ d.endpoints := by
    intro x hbx hxa
    by_cases hx_true : h.1 x = true
    · obtain ⟨d, hd, rfl⟩ := CapDiagram.mem_startSet.mp
        (startSet_capDiagramOfWeight h.1 ▸ WeightFn.mem_supp.mpr hx_true)
      exact ⟨d, hd, Cap.mem_endpoints.mpr (Or.inl rfl)⟩
    · set T := D'.caps.filter (fun d => b < d.b ∧ d.e < a)
      set Strue := (Finset.Ioo b a).filter (fun z => h.1 z = true)
      set Sfalse := (Finset.Ioo b a).filter (fun z => h.1 z = false)
      have htb : T.image Cap.b = Strue := by
        ext z; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ioo, T, Strue]
        constructor
        · rintro ⟨d, ⟨hd, hdb, hde⟩, rfl⟩
          exact ⟨⟨hdb, lt_trans d.lt hde⟩, WeightFn.mem_supp.mp
            (startSet_capDiagramOfWeight h.1 ▸ CapDiagram.mem_startSet.mpr ⟨d, hd, rfl⟩)⟩
        · rintro ⟨⟨hbz, hza⟩, hzt⟩
          obtain ⟨d, hd, rfl⟩ := CapDiagram.mem_startSet.mp
            (startSet_capDiagramOfWeight h.1 ▸ WeightFn.mem_supp.mpr hzt)
          exact ⟨d, ⟨hd, hbz, hno.1 d hd hbz hza⟩, rfl⟩
      have hte_sub : T.image Cap.e ⊆ Sfalse := by
        intro y hy
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
        rw [Finset.mem_filter] at hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨lt_trans hd.2.1 d.lt, hd.2.2⟩,
          Bool.eq_false_iff.mpr (mt WeightFn.mem_supp.mpr
            (capDiagramOfWeight_end_minimal hd.1).1.1)⟩
      have hbal : Strue.card = Sfalse.card := (isBalanced_iff h.1 b a).mp
        ((isPotentialMove_iff _ _ _).mp ((isLegalMove_iff h.1 b a).mp hleg).1).2.2.2
      have hte : T.image Cap.e = Sfalse := by
        refine Finset.eq_of_subset_of_card_le hte_sub ?_
        rw [Finset.card_image_of_injOn (D'.e_injOn.mono (Finset.filter_subset _ _)),
          ← Finset.card_image_of_injOn (D'.b_injOn.mono (Finset.filter_subset _ _)), htb, hbal]
      have hx_mem : x ∈ T.image Cap.e := hte.symm ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_Ioo.mpr ⟨hbx, hxa⟩, Bool.eq_false_iff.mpr hx_true⟩
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx_mem
      exact ⟨d, (Finset.mem_filter.mp hd).1, Cap.mem_endpoints.mpr (Or.inr rfl)⟩
  have hcov : ∀ c' ∈ D'.caps.image ψ, ∀ x : ℤ, c'.b < x → x < c'.e →
      ∃ d' ∈ D'.caps.image ψ, x = d'.b ∨ x = d'.e := by
    intro c' hc' x hbx hxe
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    by_cases hxb : x = b
    · refine ⟨ψ ⟨a, a + 1, by omega⟩, Finset.mem_image_of_mem _ hc₁, ?_⟩
      have h0 : ψ ⟨a, a + 1, by omega⟩ = ⟨b, a, hba⟩ := by
        dsimp only [ψ, mapCapToAt]; split_ifs <;> first | rfl | (exfalso; omega)
      rw [h0, hxb]; exact Or.inl rfl
    · by_cases hxa : x = a
      · refine ⟨ψ ⟨a, a + 1, by omega⟩, Finset.mem_image_of_mem _ hc₁, ?_⟩
        have h0 : ψ ⟨a, a + 1, by omega⟩ = ⟨b, a, hba⟩ := by
          dsimp only [ψ, mapCapToAt]; split_ifs <;> first | rfl | (exfalso; omega)
        rw [h0, hxa]; exact Or.inr rfl
      · by_cases hxa1 : x = a + 1
        · have hcx : c.b < b ∧ b < c.e := by
            rcases hψ_cases hc with ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ |
                ⟨_, _, heq⟩ | ⟨_, _, heq⟩ <;> rw [heq] at hbx hxe <;>
              (try dsimp only at hbx hxe) <;> exact ⟨by omega, by omega⟩
          obtain ⟨d, hd, hdx⟩ := D'.interior_covered c hc b hcx.1 hcx.2
          refine ⟨ψ d, Finset.mem_image_of_mem _ hd, Cap.mem_endpoints.mp ?_⟩
          rw [mem_endpoints_iff_swap (hψ_ep hd), hxa1, Equiv.swap_apply_right]
          exact Cap.mem_endpoints.mpr hdx
        · by_cases hmid : b < x ∧ x < a
          · obtain ⟨d, hd, hdx⟩ := hioo_cov x hmid.1 hmid.2
            refine ⟨ψ d, Finset.mem_image_of_mem _ hd, Cap.mem_endpoints.mp ?_⟩
            rw [mem_endpoints_iff_swap (hψ_ep hd), Equiv.swap_apply_of_ne_of_ne hxb hxa1]
            exact hdx
          · have hcx : c.b < x ∧ x < c.e := by
              rcases hψ_cases hc with ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ |
                  ⟨_, _, heq⟩ | ⟨_, _, heq⟩ <;> rw [heq] at hbx hxe <;>
                (try dsimp only at hbx hxe) <;> exact ⟨by omega, by omega⟩
            obtain ⟨d, hd, hdx⟩ := D'.interior_covered c hc x hcx.1 hcx.2
            refine ⟨ψ d, Finset.mem_image_of_mem _ hd, Cap.mem_endpoints.mp ?_⟩
            rw [mem_endpoints_iff_swap (hψ_ep hd), Equiv.swap_apply_of_ne_of_ne hxb hxa1]
            exact Cap.mem_endpoints.mpr hdx
  let D : CapDiagram :=
    { caps := D'.caps.image ψ
      disjoint_endpoints := hdisj_ep
      noncrossing := hnoncross
      interior_covered := hcov }
  have hD_start : D.startSet = (swapCross h.1 b a).supp := by
    ext x
    simp only [CapDiagram.mem_startSet, D, Finset.mem_image, supp_swapCross, Finset.mem_insert,
      Finset.mem_erase, ← startSet_capDiagramOfWeight h.1]
    constructor
    · rintro ⟨c', ⟨c, hc, rfl⟩, rfl⟩
      have := c.lt
      rcases hψ_cases hc with ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ |
          ⟨_, _, heq⟩ | ⟨_, _, heq⟩ <;> rw [heq] <;> try dsimp only
      · exact Or.inl rfl
      all_goals exact Or.inr ⟨by omega, ⟨c, hc, rfl⟩⟩
    · rintro (rfl | ⟨hxa, ⟨c, hc, rfl⟩⟩)
      · exact ⟨ψ ⟨a, a + 1, by omega⟩, ⟨⟨a, a + 1, by omega⟩, hc₁, rfl⟩, by
          dsimp only [ψ, mapCapToAt]; split_ifs <;> first | rfl | (exfalso; omega)⟩
      · refine ⟨ψ c, ⟨c, hc, rfl⟩, ?_⟩
        rcases hψ_cases hc with ⟨h1, _, _⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ |
            ⟨_, _, heq⟩ | ⟨_, _, heq⟩
        · exact absurd h1 hxa
        all_goals rw [heq]
  have hcap_eq : capDiagramOfWeight (swapCross h.1 b a) = D := by
    rw [← WeightFn.ofFinset_supp (swapCross h.1 b a), ← hD_start,
      capDiagramOfWeight_ofFinset_startSet]
  rw [hcap_eq]
  refine ⟨CapDiagram.matches_iff.mpr fun c' hc' => ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    have hcm := CapDiagram.matches_iff.mp (mem_matchingSet.mp hhm) c hc
    have hfa : f a = true := WeightFn.maxCross_eq_true f hr
    have hfa1 : f (a + 1) = false := by
      by_contra hne
      have := WeightFn.le_maxCross_of_mem_supp hr
        (WeightFn.mem_supp.mpr (Bool.eq_true_of_not_eq_false hne))
      omega
    have hfb : f b = false := hm.2.1
    rcases hψ_cases hc with ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ |
        ⟨_, hce, heq⟩ | ⟨_, _, heq⟩ <;> rw [heq] <;> try dsimp only
    · rw [hfb, hfa]; decide
    · exact hcm
    · exact hcm
    · rw [hce, hfb] at hcm; rwa [hfa1]
    · exact hcm
  · refine ⟨⟨b, a, hba⟩, Finset.mem_image.mpr ⟨⟨a, a + 1, by omega⟩, hc₁, ?_⟩, rfl, rfl⟩
    dsimp only [ψ, mapCapToAt]; split_ifs <;> first | rfl | (exfalso; omega)

/-! ### Legal-move characterization of `matchingSetAt` and `matchingSet` -/

/-- Any weight in `♭_i f` arises from a weight in `♭_{1/2} f` via a legal move from `b` to `a_r`. -/
theorem legalMove_of_mem_matchingSetAt (f : WeightFn) (hr : 0 < f.atypicality) {i : ℕ}
    {g : WeightFn.OfRank f.atypicality} (hg : g ∈ matchingSetAt f hr i) :
    let b := f.maxCross hr + 1 - 2 * (i : ℤ)
    let a := f.maxCross hr
    let h := swapCross g.1 a b
    ∃ hh : h.atypicality = f.atypicality,
      ⟨h, hh⟩ ∈ matchingSetHalf f hr ∧ IsLegalMove h b a ∧ swapCross h b a = g.1 := by
  dsimp only
  set a := f.maxCross hr
  set b := a + 1 - 2 * (i : ℤ)
  set h := swapCross g.1 a b
  have hi : i ∈ potentialMoves f hr := mem_potentialMoves_of_mem_matchingSetAt hg
  have hm := (isPotentialMove_iff _ _ _).mp (mem_potentialMoves.mp hi)
  obtain ⟨_, c₀, hc₀, hc₀b, hc₀e⟩ := mem_matchingSetAt.mp hg
  have hc₀_eq : c₀ = ⟨b, a, hm.1⟩ := Cap.ext hc₀b hc₀e
  rw [hc₀_eq] at hc₀
  have hb_supp : b ∈ g.1.supp :=
    startSet_capDiagramOfWeight g.1 ▸ CapDiagram.mem_startSet.mpr ⟨⟨b, a, hm.1⟩, hc₀, rfl⟩
  have ha_not : a ∉ g.1.supp := (capDiagramOfWeight_end_minimal hc₀).1.1
  have hgb : g.1 b = true := WeightFn.mem_supp.mp hb_supp
  have hga : g.1 a = false := Bool.eq_false_iff.mpr (mt WeightFn.mem_supp.mpr ha_not)
  have hh_atyp : h.atypicality = f.atypicality := (atypicality_swapCross hga hgb).trans g.2
  obtain ⟨hmatch, hcap⟩ := swapCapsToHalf_diagram hr hg
  refine ⟨hh_atyp, mem_matchingSetHalf.mpr ⟨mem_matchingSet.mpr hmatch, hcap⟩,
    isLegalMove_swapCross_of_cap hm.1 hc₀, swapCross_swapCross (ne_of_gt hm.1) hga hgb⟩

/-- Applying a legal move at `(b, a_r)` to a weight in `♭_{1/2} f` produces a weight in `♭_i f`. -/
theorem mem_matchingSetAt_of_legalMove (f : WeightFn) (hr : 0 < f.atypicality) {i : ℕ}
    (hi : i ∈ potentialMoves f hr) {h : WeightFn.OfRank f.atypicality}
    (hh : h ∈ matchingSetHalf f hr)
    (hleg : IsLegalMove h.1 (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr)) :
    ∃ hg : (swapCross h.1 (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr)).atypicality =
        f.atypicality,
      ⟨swapCross h.1 (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr), hg⟩ ∈
        matchingSetAt f hr i := by
  set a := f.maxCross hr
  set b := a + 1 - 2 * (i : ℤ)
  obtain ⟨_, hc₁⟩ := mem_matchingSetHalf.mp hh
  have ha_supp : a ∈ h.1.supp :=
    startSet_capDiagramOfWeight h.1 ▸
      CapDiagram.mem_startSet.mpr ⟨⟨a, a + 1, by omega⟩, hc₁, rfl⟩
  have hha : h.1 a = true := WeightFn.mem_supp.mp ha_supp
  have hhb : h.1 b = false :=
    ((isPotentialMove_iff _ _ _).mp ((isLegalMove_iff h.1 b a).mp hleg).1).2.1
  have hg_atyp : (swapCross h.1 b a).atypicality = f.atypicality :=
    (atypicality_swapCross hhb hha).trans h.2
  obtain ⟨hmatch, c, hc, hcb, hce⟩ := swapCapsToAt_diagram hr hi hh hleg
  exact ⟨hg_atyp, mem_matchingSetAt.mpr ⟨mem_matchingSet.mpr hmatch, c, hc, hcb, hce⟩⟩

/-- Every weight in `♭ f` either belongs to `♭_{1/2} f` or arises from a weight in `♭_{1/2} f`
by a legal move indexed by `PM f`. -/
theorem mem_matchingSet_iff_legalMove_from_half (f : WeightFn) (hr : 0 < f.atypicality)
    (g : WeightFn.OfRank f.atypicality) :
    g ∈ matchingSet f ↔
      g ∈ matchingSetHalf f hr ∨
        ∃ h ∈ matchingSetHalf f hr, ∃ i ∈ potentialMoves f hr,
          IsLegalMove h.1 (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr) ∧
            g.1 = swapCross h.1 (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr) := by
  constructor
  · intro hg
    set a := f.maxCross hr
    by_cases ha_mem : a ∈ g.1.supp
    · exact Or.inl ((mem_matchingSetHalf_iff_maxCross_mem_supp hg).mpr ha_mem)
    · right
      have ha_sup : a ∈ (capDiagramOfWeight g.1).supportSet :=
        supp_subset_supportSet_of_mem_matchingSet hg (f.maxCross_mem_supp hr)
      rcases CapDiagram.mem_supportSet.mp ha_sup with ⟨c₀, hc₀, hca | hca⟩
      · exfalso
        exact ha_mem (startSet_capDiagramOfWeight g.1 ▸
          CapDiagram.mem_startSet.mpr ⟨c₀, hc₀, hca.symm⟩)
      · obtain ⟨i, _, hib⟩ := exists_odd_index_of_cap (capDiagramOfWeight g.1) hc₀
        have hg_at : g ∈ matchingSetAt f hr i :=
          mem_matchingSetAt.mpr ⟨hg, c₀, hc₀, by omega, hca.symm⟩
        have hi : i ∈ potentialMoves f hr := mem_potentialMoves_of_mem_matchingSetAt hg_at
        obtain ⟨hh, hmem, hleg, hswap⟩ := legalMove_of_mem_matchingSetAt f hr hg_at
        exact ⟨⟨swapCross g.1 a (a + 1 - 2 * (i : ℤ)), hh⟩, hmem, i, hi, hleg, hswap.symm⟩
  · rintro (hg | ⟨h, hh, i, hi, hleg, heq⟩)
    · exact matchingSetHalf_subset_matchingSet f hr hg
    · obtain ⟨hg', hmem⟩ := mem_matchingSetAt_of_legalMove f hr hi hh hleg
      have hsub : g = ⟨swapCross h.1 (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr), hg'⟩ :=
        Subtype.ext heq
      rw [hsub]
      exact matchingSetAt_subset_matchingSet f hr i hmem

/-! ### Disjoint union decomposition, recursion, and Catalan upper bound -/

/-- The half-move matching set `♭_{1/2} f` is disjoint from every `♭_i f`. -/
theorem disjoint_matchingSetHalf_matchingSetAt (f : WeightFn) (hr : 0 < f.atypicality) (i : ℕ) :
    Disjoint (matchingSetHalf f hr) (matchingSetAt f hr i) := by
  rw [Finset.disjoint_left]
  intro g hg1 hg2
  obtain ⟨_, hc₁⟩ := mem_matchingSetHalf.mp hg1
  obtain ⟨_, c, hc, _, hce⟩ := mem_matchingSetAt.mp hg2
  have ha_supp : f.maxCross hr ∈ g.1.supp :=
    startSet_capDiagramOfWeight g.1 ▸
      CapDiagram.mem_startSet.mpr ⟨⟨f.maxCross hr, f.maxCross hr + 1, by omega⟩, hc₁, rfl⟩
  have ha_not : f.maxCross hr ∉ g.1.supp :=
    hce ▸ (capDiagramOfWeight_end_minimal hc).1.1
  exact ha_not ha_supp

/-- Distinct indices in `PM f` give disjoint sets `♭_i f`. -/
theorem pairwiseDisjoint_matchingSetAt (f : WeightFn) (hr : 0 < f.atypicality) :
    (potentialMoves f hr : Set ℕ).PairwiseDisjoint (matchingSetAt f hr) := by
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro g hgi hgj
  obtain ⟨_, c₁, hc₁, hc₁b, hc₁e⟩ := mem_matchingSetAt.mp hgi
  obtain ⟨_, c₂, hc₂, hc₂b, hc₂e⟩ := mem_matchingSetAt.mp hgj
  have hceq := (capDiagramOfWeight g.1).e_injOn hc₁ hc₂ (hc₁e.trans hc₂e.symm)
  have hbeq := congrArg Cap.b hceq
  omega

/-- `♭_{1/2} f` is disjoint from the indexed disjoint union of `♭_i f` over `i ∈ PM f`. -/
theorem disjoint_matchingSetHalf_disjiUnion (f : WeightFn) (hr : 0 < f.atypicality) :
    Disjoint (matchingSetHalf f hr)
      ((potentialMoves f hr).disjiUnion (matchingSetAt f hr)
        (pairwiseDisjoint_matchingSetAt f hr)) :=
  Finset.disjoint_right.mpr fun _ hg => by
    obtain ⟨i, _, hgi⟩ := Finset.mem_disjiUnion.mp hg
    exact Finset.disjoint_right.mp (disjoint_matchingSetHalf_matchingSetAt f hr i) hgi

/-- Decomposition of `♭ f` as the disjoint union of `♭_{1/2} f` and the sets `♭_i f`
over `i ∈ PM f`. -/
theorem matchingSet_eq_union (f : WeightFn) (hr : 0 < f.atypicality) :
    matchingSet f =
      (matchingSetHalf f hr).disjUnion
        ((potentialMoves f hr).disjiUnion (matchingSetAt f hr)
          (pairwiseDisjoint_matchingSetAt f hr))
        (disjoint_matchingSetHalf_disjiUnion f hr) := by
  ext g
  simp only [Finset.mem_disjUnion, Finset.mem_disjiUnion]
  constructor
  · intro hg
    by_cases ha_mem : f.maxCross hr ∈ g.1.supp
    · exact Or.inl ((mem_matchingSetHalf_iff_maxCross_mem_supp hg).mpr ha_mem)
    · right
      have ha_sup : f.maxCross hr ∈ (capDiagramOfWeight g.1).supportSet :=
        supp_subset_supportSet_of_mem_matchingSet hg (f.maxCross_mem_supp hr)
      rcases CapDiagram.mem_supportSet.mp ha_sup with ⟨c₀, hc₀, hca | hca⟩
      · exfalso
        exact ha_mem (startSet_capDiagramOfWeight g.1 ▸
          CapDiagram.mem_startSet.mpr ⟨c₀, hc₀, hca.symm⟩)
      · obtain ⟨i, _, hib⟩ := exists_odd_index_of_cap (capDiagramOfWeight g.1) hc₀
        have hg_at : g ∈ matchingSetAt f hr i :=
          mem_matchingSetAt.mpr ⟨hg, c₀, hc₀, by omega, hca.symm⟩
        exact ⟨i, mem_potentialMoves_of_mem_matchingSetAt hg_at, hg_at⟩
  · rintro (hg | ⟨i, _, hg⟩)
    · exact matchingSetHalf_subset_matchingSet f hr hg
    · exact matchingSetAt_subset_matchingSet f hr i hg

/-- Additive cardinality decomposition `|♭ f| = |♭_{1/2} f| + ∑_{i ∈ PM f} |♭_i f|`. -/
theorem card_matchingSet_eq_sum (f : WeightFn) (hr : 0 < f.atypicality) :
    (matchingSet f).card =
      (matchingSetHalf f hr).card + ∑ i ∈ potentialMoves f hr, (matchingSetAt f hr i).card := by
  rw [matchingSet_eq_union f hr, Finset.card_disjUnion, Finset.card_disjiUnion]

/-- Catalan-type recursion for `|♭ f|` in terms of `barWeight`, `leftSplitWeight`, and
`rightSplitWeight`. -/
theorem card_matchingSet_recursion (f : WeightFn) (hr : 0 < f.atypicality) :
    (matchingSet f).card =
      (matchingSet (barWeight f hr)).card +
        ∑ i ∈ potentialMoves f hr,
          (matchingSet (leftSplitWeight f (f.maxCross hr + 1 - 2 * (i : ℤ)))).card *
          (matchingSetStrictlyBounded
            (rightSplitWeight f (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr))
            (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr)).card := by
  rw [card_matchingSet_eq_sum f hr, card_matchingSetHalf_eq f hr]
  congr 1
  exact Finset.sum_congr rfl fun i hi => card_matchingSetAt_eq f hr hi

/-- The strictly bounded right-split matching set has cardinality at most `catalan (i - 1)`. -/
theorem card_matchingSetStrictlyBounded_rightSplit_le (f : WeightFn) (hr : 0 < f.atypicality)
    {i : ℕ} (hi : i ∈ potentialMoves f hr) :
    (matchingSetStrictlyBounded
      (rightSplitWeight f (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr))
      (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr)).card ≤ catalan (i - 1) := by
  set a := f.maxCross hr
  set b := a + 1 - 2 * (i : ℤ)
  set R := rightSplitWeight f b a
  have hR_atyp : R.atypicality = i - 1 := atypicality_rightSplitWeight hr hi
  have hi1 : 1 ≤ i := one_le_of_mem_potentialMoves hi
  have hba : a - b - 1 = 2 * ((i - 1 : ℕ) : ℤ) := by omega
  let S : Finset (WeightFn.OfRank (i - 1)) :=
    (matchingSetStrictlyBounded R b a).map
      ⟨fun g : WeightFn.OfRank R.atypicality =>
        (⟨g.1, g.2.trans hR_atyp⟩ : WeightFn.OfRank (i - 1)),
        fun g₁ g₂ heq => Subtype.ext (congrArg (fun x : WeightFn.OfRank (i - 1) => x.1) heq)⟩
  have hS_le : S.card ≤ catalan (i - 1) := by
    refine card_le_catalan_of_boundedStrictly hba S fun g hg => ?_
    rw [Finset.mem_map] at hg
    obtain ⟨g', hg', heq⟩ := hg
    have hst := (mem_matchingSetStrictlyBounded.mp hg').2
    rwa [← congrArg (fun x : WeightFn.OfRank (i - 1) => x.1) heq]
  rwa [Finset.card_map] at hS_le

private theorem catalan_succ_split (n : ℕ) :
    catalan (n + 2) =
      catalan (n + 1) + ∑ i ∈ Finset.Icc 1 (n + 1), catalan (n + 2 - i) * catalan (i - 1) := by
  have hc := catalan_succ_one_indexed (n + 1)
  have hins : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : n + 2 ∉ Finset.Icc 1 (n + 1) := by simp [Finset.mem_Icc]
  rw [hc, hins, Finset.sum_insert hnot]
  simp only [Nat.sub_self, catalan_zero, one_mul]
  congr 1

/-- Universal Catalan upper bound `|♭ f| ≤ catalan (#f + 1)`. -/
theorem card_matchingSet_le_catalan (f : WeightFn) :
    (matchingSet f).card ≤ catalan (f.atypicality + 1) := by
  suffices h : ∀ r : ℕ, ∀ f : WeightFn, f.atypicality = r →
      (matchingSet f).card ≤ catalan (r + 1) from h f.atypicality f rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro f hf
    by_cases hr : 0 < f.atypicality
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = n + 1 := ⟨r - 1, by omega⟩
      have hrec := card_matchingSet_recursion f hr
      have hbar_atyp : (barWeight f hr).atypicality = n := by
        rw [atypicality_barWeight, hf]; omega
      have hbar_le := ih n (by omega) (barWeight f hr) hbar_atyp
      have hsum_le :
          (∑ i ∈ potentialMoves f hr,
            (matchingSet (leftSplitWeight f (f.maxCross hr + 1 - 2 * (i : ℤ)))).card *
            (matchingSetStrictlyBounded
              (rightSplitWeight f (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr))
              (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr)).card) ≤
          ∑ i ∈ Finset.Icc 1 (n + 1), catalan (n + 2 - i) * catalan (i - 1) := by
        have hterm : ∀ i ∈ potentialMoves f hr,
            (matchingSet (leftSplitWeight f (f.maxCross hr + 1 - 2 * (i : ℤ)))).card *
            (matchingSetStrictlyBounded
              (rightSplitWeight f (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr))
              (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr)).card ≤
            catalan (n + 2 - i) * catalan (i - 1) := by
          intro i hi
          have hi1 := one_le_of_mem_potentialMoves hi
          have hir := le_atypicality_of_mem_potentialMoves hi
          have hL_atyp : (leftSplitWeight f (f.maxCross hr + 1 - 2 * (i : ℤ))).atypicality =
              n + 1 - i := by
            rw [atypicality_leftSplitWeight hr hi, hf]
          have hL_le := ih (n + 1 - i) (by omega)
            (leftSplitWeight f (f.maxCross hr + 1 - 2 * (i : ℤ))) hL_atyp
          have hL_le' :
              (matchingSet (leftSplitWeight f (f.maxCross hr + 1 - 2 * (i : ℤ)))).card ≤
                catalan (n + 2 - i) := by
            convert hL_le using 2; omega
          exact Nat.mul_le_mul hL_le' (card_matchingSetStrictlyBounded_rightSplit_le f hr hi)
        have hsub : potentialMoves f hr ⊆ Finset.Icc 1 (n + 1) := by
          rw [potentialMoves_def, hf]; exact Finset.filter_subset _ _
        exact le_trans (Finset.sum_le_sum hterm)
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _)
      have hcat := catalan_succ_split n
      rw [show n + 1 + 1 = n + 2 from rfl]
      omega
    · have hr0 : f.atypicality = 0 := Nat.eq_zero_of_not_pos hr
      have hr_eq : r = 0 := hf.symm.trans hr0
      subst hr_eq
      have hsing : matchingSet f = {⟨WeightFn.ofFinset ∅, by simp [hf]⟩} := by
        ext g
        simp only [mem_matchingSet, CapDiagram.matches_iff, Finset.mem_singleton]
        refine ⟨fun _ => ?_, fun _ c hc => ?_⟩
        · apply Subtype.ext; ext x
          have hemp : g.1.supp = ∅ :=
            Finset.card_eq_zero.mp ((WeightFn.atypicality_def g.1).symm.trans (g.2.trans hf))
          have hnot : x ∉ g.1.supp := hemp ▸ Finset.notMem_empty x
          change g.1 x = WeightFn.ofFinset ∅ x
          rw [WeightFn.ofFinset_apply, Bool.eq_false_iff.mpr (mt WeightFn.mem_supp.mpr hnot)]
          simp
        · have hcard : (capDiagramOfWeight g.1).caps.card = 0 := by
            rw [card_caps_capDiagramOfWeight, g.2, hf]
          rw [Finset.card_eq_zero.mp hcard] at hc
          simp at hc
      rw [hsing, Finset.card_singleton, zero_add, catalan_one]

/-- The left-split matching set has cardinality at most `catalan (#f + 1 - i)`. -/
theorem card_matchingSet_leftSplit_le (f : WeightFn) (hr : 0 < f.atypicality) {i : ℕ}
    (hi : i ∈ potentialMoves f hr) :
    (matchingSet (leftSplitWeight f (f.maxCross hr + 1 - 2 * (i : ℤ)))).card ≤
      catalan (f.atypicality + 1 - i) := by
  have hir := le_atypicality_of_mem_potentialMoves hi
  have h := card_matchingSet_le_catalan (leftSplitWeight f (f.maxCross hr + 1 - 2 * (i : ℤ)))
  have hatyp : (leftSplitWeight f (f.maxCross hr + 1 - 2 * (i : ℤ))).atypicality =
      f.atypicality - i := atypicality_leftSplitWeight hr hi
  have h1 : (leftSplitWeight f (f.maxCross hr + 1 - 2 * (i : ℤ))).atypicality + 1 =
      f.atypicality + 1 - i := by omega
  rwa [h1] at h

/-! ### Standard alternating weight (`Example 2.10`) -/

private theorem maxCross_standardWeight (r : ℕ)
    (hr : 0 < (WeightFn.standardWeight r).atypicality) :
    (WeightFn.standardWeight r).maxCross hr = 2 * (r : ℤ) := by
  rw [WeightFn.maxCross_eq_kthCross, WeightFn.kthCross_standardWeight]
  dsimp only
  rw [WeightFn.atypicality_standardWeight]
  have hrpos : 0 < r := by simpa using hr
  omega

private theorem barWeight_standardWeight (r : ℕ)
    (hr : 0 < (WeightFn.standardWeight (r + 1)).atypicality) :
    barWeight (WeightFn.standardWeight (r + 1)) hr = WeightFn.standardWeight r := by
  ext x
  rw [barWeight_apply, maxCross_standardWeight (r + 1) hr, Bool.eq_iff_iff]
  split_ifs with hx
  · subst hx
    simp only [false_iff, WeightFn.standardWeight_eq_true]
    rintro ⟨k, hk, heq⟩
    omega
  · simp only [WeightFn.standardWeight_eq_true]
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨k, ?_, rfl⟩
      by_contra hge
      have hkr : k = r := by omega
      subst hkr
      exact hx (by push_cast; ring)
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, by omega, rfl⟩

/-- Splitting the standard alternating weight `p = (2, 4, ..., 2r)` at `b = 2r + 1 - 2i` on the
left produces `standardWeight (r - i)`. -/
theorem leftSplitWeight_standardWeight (r : ℕ) (hr : 0 < (WeightFn.standardWeight r).atypicality)
    {i : ℕ} (hi : i ∈ potentialMoves (WeightFn.standardWeight r) hr) :
    leftSplitWeight (WeightFn.standardWeight r)
        ((WeightFn.standardWeight r).maxCross hr + 1 - 2 * (i : ℤ)) =
      WeightFn.standardWeight (r - i) := by
  have hir : i ≤ r := by
    have := le_atypicality_of_mem_potentialMoves hi
    rwa [WeightFn.atypicality_standardWeight] at this
  ext x
  rw [leftSplitWeight_apply, maxCross_standardWeight r hr, Bool.eq_iff_iff]
  split_ifs with hlt
  · simp only [WeightFn.standardWeight_eq_true]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, by omega, rfl⟩
  · simp only [false_iff, WeightFn.standardWeight_eq_true]
    rintro ⟨k, hk, rfl⟩; omega

/-- For the standard alternating weight `p = (2, 4, ..., 2r)`, the strictly bounded right-split
matching set has cardinality `catalan (i - 1)`. -/
theorem card_matchingSetStrictlyBounded_rightSplit_standardWeight (r : ℕ)
    (hr : 0 < (WeightFn.standardWeight r).atypicality) {i : ℕ}
    (hi : i ∈ potentialMoves (WeightFn.standardWeight r) hr) :
    (matchingSetStrictlyBounded
      (rightSplitWeight (WeightFn.standardWeight r)
        ((WeightFn.standardWeight r).maxCross hr + 1 - 2 * (i : ℤ))
        ((WeightFn.standardWeight r).maxCross hr))
      ((WeightFn.standardWeight r).maxCross hr + 1 - 2 * (i : ℤ))
      ((WeightFn.standardWeight r).maxCross hr)).card = catalan (i - 1) := by
  set p := WeightFn.standardWeight r
  set a := p.maxCross hr
  set b := a + 1 - 2 * (i : ℤ)
  set R := rightSplitWeight p b a
  have ha_eq : a = 2 * (r : ℤ) := maxCross_standardWeight r hr
  have hi1 : 1 ≤ i := one_le_of_mem_potentialMoves hi
  have hir : i ≤ r := by
    have := le_atypicality_of_mem_potentialMoves hi
    rwa [WeightFn.atypicality_standardWeight] at this
  have hR_atyp : R.atypicality = i - 1 := atypicality_rightSplitWeight hr hi
  have hmatches : ∀ D : CapDiagram, D.BoundedStrictly b a → D.Matches R := by
    intro D hstrict
    rw [CapDiagram.matches_iff]
    intro c hc
    have hbe := (CapDiagram.boundedStrictly_iff.mp hstrict) c hc
    have hlt := c.lt
    have hR_eval : ∀ x : ℤ, b < x → x < a → R x = decide (x % 2 = 0) := by
      intro x hbx hxa
      rw [rightSplitWeight_apply, ite_eq_left_iff.mpr (fun h => absurd ⟨hbx, hxa⟩ h),
        Bool.eq_iff_iff, decide_eq_true_eq, WeightFn.standardWeight_eq_true]
      exact ⟨fun ⟨_, _, hx⟩ => hx ▸ by omega,
        fun hmod => ⟨(x / 2 - 1).toNat, by omega, by omega⟩⟩
    rw [hR_eval c.b hbe.1 (lt_trans hlt hbe.2), hR_eval c.e (lt_trans hbe.1 hlt) hbe.2]
    have hpar := cap_endpoints_parity_ne D hc
    rcases Int.emod_two_eq_zero_or_one c.b with hb | hb <;>
      rcases Int.emod_two_eq_zero_or_one c.e with he | he <;>
      simp [hb, he] at hpar ⊢
  let e : {g // g ∈ matchingSetStrictlyBounded R b a} ≃
      {D : CapDiagram // D.caps.card = i - 1 ∧ D.BoundedStrictly b a} :=
    { toFun := fun g =>
        ⟨capDiagramOfWeight g.1.1, by rw [card_caps_capDiagramOfWeight, g.1.2, hR_atyp],
          (mem_matchingSetStrictlyBounded.mp g.2).2⟩
      invFun := fun D =>
        ⟨⟨WeightFn.ofFinset D.1.startSet, by
            rw [WeightFn.atypicality_ofFinset, D.1.card_startSet, D.2.1, hR_atyp]⟩,
          mem_matchingSetStrictlyBounded.mpr
            ⟨mem_matchingSet.mpr (by
              rw [capDiagramOfWeight_ofFinset_startSet]; exact hmatches D.1 D.2.2),
              by rw [capDiagramOfWeight_ofFinset_startSet]; exact D.2.2⟩⟩
      left_inv := fun g => by
        apply Subtype.ext; apply Subtype.ext; ext x; dsimp only
        rw [WeightFn.ofFinset_apply, startSet_capDiagramOfWeight, Bool.eq_iff_iff,
          decide_eq_true_eq, WeightFn.mem_supp]
      right_inv := fun D => by
        apply Subtype.ext; exact capDiagramOfWeight_ofFinset_startSet D.1 }
  have hba : a - b - 1 = 2 * ((i - 1 : ℕ) : ℤ) := by omega
  calc
    (matchingSetStrictlyBounded R b a).card
        = Fintype.card {g // g ∈ matchingSetStrictlyBounded R b a} := (Fintype.card_coe _).symm
    _ = Nat.card {g // g ∈ matchingSetStrictlyBounded R b a} := Nat.card_eq_fintype_card.symm
    _ = Nat.card {D : CapDiagram // D.caps.card = i - 1 ∧ D.BoundedStrictly b a} :=
        Nat.card_congr e
    _ = catalan (i - 1) := card_strictlyBoundedCapDiagram b a (i - 1) hba

/-- The standard alternating weight `p = (2, 4, ..., 2r)` achieves equality `|♭ p| = C_{r+1}`. -/
theorem card_matchingSet_standardWeight (r : ℕ) :
    (matchingSet (WeightFn.standardWeight r)).card = catalan (r + 1) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    cases r with
    | zero =>
      have hle := card_matchingSet_le_catalan (WeightFn.standardWeight 0)
      have hat0 : (WeightFn.standardWeight 0).atypicality + 1 = 1 := by
        rw [WeightFn.atypicality_standardWeight]
      rw [hat0, catalan_one] at hle
      have hpos : 0 < (matchingSet (WeightFn.standardWeight 0)).card :=
        Finset.card_pos.mpr ⟨⟨_, rfl⟩, self_mem_matchingSet _⟩
      rw [zero_add, catalan_one]
      omega
    | succ r =>
      have hr : 0 < (WeightFn.standardWeight (r + 1)).atypicality := by simp
      rw [card_matchingSet_recursion (WeightFn.standardWeight (r + 1)) hr,
        barWeight_standardWeight r hr, ih r (Nat.lt_succ_self r),
        potentialMoves_standardWeight (r + 1) hr]
      have hsum :
          (∑ i ∈ Finset.Icc 1 (r + 1),
            (matchingSet (leftSplitWeight (WeightFn.standardWeight (r + 1))
              ((WeightFn.standardWeight (r + 1)).maxCross hr + 1 - 2 * (i : ℤ)))).card *
            (matchingSetStrictlyBounded
              (rightSplitWeight (WeightFn.standardWeight (r + 1))
                ((WeightFn.standardWeight (r + 1)).maxCross hr + 1 - 2 * (i : ℤ))
                ((WeightFn.standardWeight (r + 1)).maxCross hr))
              ((WeightFn.standardWeight (r + 1)).maxCross hr + 1 - 2 * (i : ℤ))
              ((WeightFn.standardWeight (r + 1)).maxCross hr)).card) =
          ∑ i ∈ Finset.Icc 1 (r + 1), catalan (r + 2 - i) * catalan (i - 1) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_pm : i ∈ potentialMoves (WeightFn.standardWeight (r + 1)) hr := by
          rwa [potentialMoves_standardWeight (r + 1) hr]
        rw [leftSplitWeight_standardWeight (r + 1) hr hi_pm,
          card_matchingSetStrictlyBounded_rightSplit_standardWeight (r + 1) hr hi_pm]
        have hi_icc := Finset.mem_Icc.mp hi
        rw [ih (r + 1 - i) (by omega)]
        congr 2; omega
      rw [hsum, ← catalan_succ_split r]

/-! ### Worked example `f = (2, 3)` (`Example 2.11`) -/

/-- The weight function `f = (2, 3)` with `×` at positions `2` and `3`. -/
def example211Weight : WeightFn :=
  WeightFn.ofFinset {2, 3}

/-- Definitional characterization of `example211Weight`. -/
theorem example211Weight_def : example211Weight = WeightFn.ofFinset {2, 3} := by rfl

/-- Evaluation of `example211Weight` at an integer. -/
theorem example211Weight_apply (x : ℤ) :
    example211Weight x = decide (x ∈ ({2, 3} : Finset ℤ)) := by
  rw [example211Weight_def, WeightFn.ofFinset_apply]

/-- The degree of atypicality of `example211Weight` is `2`. -/
theorem example211_atypicality : example211Weight.atypicality = 2 := by
  rw [example211Weight_def, WeightFn.atypicality_ofFinset]; decide

/-- The rightmost `×`-coordinate of `example211Weight` is `3`. -/
theorem example211_maxCross (hr : 0 < example211Weight.atypicality) :
    example211Weight.maxCross hr = 3 := by
  have h := WeightFn.maxCross_eq_true example211Weight hr
  rw [example211Weight_apply] at h
  refine le_antisymm (by simp at h; omega) (WeightFn.le_maxCross_of_mem_supp hr ?_)
  rw [WeightFn.mem_supp, example211Weight_apply]; decide

/-- `example211Weight` admits no legal moves from `a_r = 3`. -/
theorem example211_legalMoves_empty (hr : 0 < example211Weight.atypicality) :
    legalMoves example211Weight hr = ∅ := by
  simp only [legalMoves_def, example211_atypicality, example211_maxCross hr, isLegalMove_iff,
    isPotentialMove_iff, isBalanced_iff, example211Weight_apply]
  decide

/-- The potential move set of `example211Weight` is `{2}`. -/
theorem example211_potentialMoves (hr : 0 < example211Weight.atypicality) :
    potentialMoves example211Weight hr = {2} := by
  simp only [potentialMoves_def, example211_atypicality, example211_maxCross hr,
    isPotentialMove_iff, isBalanced_iff, example211Weight_apply]
  decide

private def twoCapDiagram (c₁ c₂ : Cap) (hdisj : Disjoint c₁.endpoints c₂.endpoints)
    (hnc : ¬ (c₁.b < c₂.b ∧ c₂.b < c₁.e ∧ c₁.e < c₂.e) ∧
      ¬ (c₂.b < c₁.b ∧ c₁.b < c₂.e ∧ c₂.e < c₁.e))
    (hcov : (∀ x : ℤ, c₁.b < x → x < c₁.e → x = c₂.b ∨ x = c₂.e) ∧
      (∀ x : ℤ, c₂.b < x → x < c₂.e → x = c₁.b ∨ x = c₁.e)) : CapDiagram where
  caps := {c₁, c₂}
  disjoint_endpoints d₁ hd₁ d₂ hd₂ hne := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd₁ hd₂
    rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl <;>
      first | exact absurd rfl hne | exact hdisj | exact hdisj.symm
  noncrossing d₁ hd₁ d₂ hd₂ hcross := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd₁ hd₂
    rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl <;> omega
  interior_covered d hd x hbx hxe := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact ⟨c₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hcov.1 x hbx hxe⟩
    · exact ⟨c₁, Finset.mem_insert_self _ _, hcov.2 x hbx hxe⟩

private theorem capDiagramOfWeight_twoCapDisjoint (a b : ℤ) (hab : a + 1 < b) :
    capDiagramOfWeight (WeightFn.ofFinset {a, b}) =
      twoCapDiagram ⟨a, a + 1, by omega⟩ ⟨b, b + 1, by omega⟩
        (by rw [Finset.disjoint_left]; intro x hx₁ hx₂
            simp only [Cap.mem_endpoints] at hx₁ hx₂; omega)
        ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩ := by
  set D := twoCapDiagram ⟨a, a + 1, by omega⟩ ⟨b, b + 1, by omega⟩ _ _ _
  have hs : D.startSet = {a, b} := by
    ext x; simp [CapDiagram.mem_startSet, D, twoCapDiagram, eq_comm]
  conv_lhs => rw [← hs]; exact capDiagramOfWeight_ofFinset_startSet D

private theorem capDiagramOfWeight_twoCapNested (a : ℤ) :
    capDiagramOfWeight (WeightFn.ofFinset {a, a + 1}) =
      twoCapDiagram ⟨a, a + 3, by omega⟩ ⟨a + 1, a + 2, by omega⟩
        (by rw [Finset.disjoint_left]; intro x hx₁ hx₂
            simp only [Cap.mem_endpoints] at hx₁ hx₂; omega)
        ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩ := by
  set D := twoCapDiagram ⟨a, a + 3, by omega⟩ ⟨a + 1, a + 2, by omega⟩ _ _ _
  have hs : D.startSet = {a, a + 1} := by
    ext x; simp [CapDiagram.mem_startSet, D, twoCapDiagram, eq_comm]
  conv_lhs => rw [← hs]; exact capDiagramOfWeight_ofFinset_startSet D

private theorem pair_eq_pair_iff_of_lt {a b c d : ℤ} (hab : a < b) (hcd : c < d) :
    ({a, b} : Finset ℤ) = {c, d} ↔ a = c ∧ b = d := by
  rw [Finset.ext_iff]
  refine ⟨fun h => ?_, fun ⟨rfl, rfl⟩ _ => Iff.rfl⟩
  have ha := (h a).mp (by simp)
  have hb := (h b).mp (by simp)
  have hc := (h c).mpr (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  omega

private theorem matches_example211_iff_of_lt {a b : ℤ} (hab : a < b) :
    (capDiagramOfWeight (WeightFn.ofFinset {a, b})).Matches example211Weight ↔
      ({a, b} : Finset ℤ) ∈ ({{2, 3}, {1, 3}, {0, 1}} : Finset (Finset ℤ)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton,
    pair_eq_pair_iff_of_lt hab (by omega : (2 : ℤ) < 3),
    pair_eq_pair_iff_of_lt hab (by omega : (1 : ℤ) < 3),
    pair_eq_pair_iff_of_lt hab (by omega : (0 : ℤ) < 1)]
  by_cases hsucc : b = a + 1
  · subst hsucc
    rw [capDiagramOfWeight_twoCapNested, CapDiagram.matches_iff]
    simp only [twoCapDiagram, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, example211Weight_apply, ne_eq, decide_eq_decide]
    omega
  · rw [capDiagramOfWeight_twoCapDisjoint a b (by omega), CapDiagram.matches_iff]
    simp only [twoCapDiagram, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, example211Weight_apply, ne_eq, decide_eq_decide]
    omega

private theorem card_eq_card_image_supp {r : ℕ} (S : Finset (WeightFn.OfRank r)) :
    S.card = (S.image (fun g => g.1.supp)).card := by
  refine (Finset.card_image_of_injOn (f := fun g : WeightFn.OfRank r => g.1.supp) ?_).symm
  intro g₁ _ g₂ _ h
  dsimp only at h
  exact Subtype.ext (by rw [← g₁.1.ofFinset_supp, ← g₂.1.ofFinset_supp, h])

/-- The supports of elements of `♭ (2, 3)` are `{2, 3}`, `{1, 3}`, and `{0, 1}`. -/
theorem example211_matchingSet_supp_eq :
    (matchingSet example211Weight).image (fun g => g.1.supp) = {{2, 3}, {1, 3}, {0, 1}} := by
  ext s
  simp only [Finset.mem_image, mem_matchingSet]
  constructor
  · rintro ⟨g, hmatch, rfl⟩
    have hcard : g.1.supp.card = 2 := by
      rw [← WeightFn.atypicality_def, g.2, example211_atypicality]
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hcard
    have hpair : g.1.supp = {min a b, max a b} := by
      rw [heq]; rcases le_total a b with h | h
      · simp [min_eq_left h, max_eq_right h]
      · simp [min_eq_right h, max_eq_left h, Finset.pair_comm]
    have hg_eq : g.1 = WeightFn.ofFinset {min a b, max a b} := by
      rw [← hpair, WeightFn.ofFinset_supp]
    rw [hg_eq] at hmatch
    exact hpair ▸ (matches_example211_iff_of_lt (by omega : min a b < max a b)).mp hmatch
  · intro hs
    have hs_card : s.card = 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> decide
    refine ⟨⟨WeightFn.ofFinset s, by rw [WeightFn.atypicality_ofFinset, hs_card,
      example211_atypicality]⟩, ?_, WeightFn.supp_ofFinset s⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;>
      exact (matches_example211_iff_of_lt (by omega)).mpr (by decide)

/-- The matching set `♭ (2, 3)` has cardinality `3`. -/
theorem example211_matchingSet_card : (matchingSet example211Weight).card = 3 := by
  rw [card_eq_card_image_supp, example211_matchingSet_supp_eq]; decide

/-- The supports of elements of `♭_{1/2} (2, 3)` are `{2, 3}` and `{1, 3}`. -/
theorem example211_matchingSetHalf_supp_eq (hr : 0 < example211Weight.atypicality) :
    (matchingSetHalf example211Weight hr).image (fun g => g.1.supp) = {{2, 3}, {1, 3}} := by
  have hmax : example211Weight.maxCross hr = 3 := example211_maxCross hr
  ext s
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨g, hg, rfl⟩
    have hgm := (mem_matchingSetHalf.mp hg).1
    have h3 : (3 : ℤ) ∈ g.1.supp :=
      hmax ▸ (mem_matchingSetHalf_iff_maxCross_mem_supp hgm).mp hg
    have hs_mem : g.1.supp ∈ ({{2, 3}, {1, 3}, {0, 1}} : Finset (Finset ℤ)) := by
      rw [← example211_matchingSet_supp_eq]
      exact Finset.mem_image_of_mem _ hgm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem ⊢
    rcases hs_mem with heq | heq | heq
    · exact Or.inl heq
    · exact Or.inr heq
    · rw [heq] at h3; simp at h3
  · intro hs
    have hs_mem : s ∈ (matchingSet example211Weight).image (fun g => g.1.supp) := by
      rw [example211_matchingSet_supp_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
      rcases hs with rfl | rfl <;> simp
    obtain ⟨g, hgm, rfl⟩ := Finset.mem_image.mp hs_mem
    refine ⟨g, (mem_matchingSetHalf_iff_maxCross_mem_supp hgm).mpr ?_, rfl⟩
    rw [hmax]
    rcases Finset.mem_insert.mp hs with heq | heq
    · rw [heq]; decide
    · rw [Finset.mem_singleton.mp heq]; decide

/-- The half-move matching set `♭_{1/2} (2, 3)` has cardinality `2`. -/
theorem example211_matchingSetHalf_card (hr : 0 < example211Weight.atypicality) :
    (matchingSetHalf example211Weight hr).card = 2 := by
  rw [card_eq_card_image_supp, example211_matchingSetHalf_supp_eq hr]; decide

/-- The supports of elements of `♭_2 (2, 3)` consist solely of `{0, 1}`. -/
theorem example211_matchingSetAt_two_supp_eq (hr : 0 < example211Weight.atypicality) :
    (matchingSetAt example211Weight hr 2).image (fun g => g.1.supp) = {{0, 1}} := by
  have hmax : example211Weight.maxCross hr = 3 := example211_maxCross hr
  ext s
  simp only [Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨g, hg, rfl⟩
    have hgm := matchingSetAt_subset_matchingSet example211Weight hr 2 hg
    have hnot : g ∉ matchingSetHalf example211Weight hr :=
      Finset.disjoint_right.mp (disjoint_matchingSetHalf_matchingSetAt example211Weight hr 2) hg
    have h3 : (3 : ℤ) ∉ g.1.supp := by
      rwa [mem_matchingSetHalf_iff_maxCross_mem_supp hgm, hmax] at hnot
    have hs_mem : g.1.supp ∈ ({{2, 3}, {1, 3}, {0, 1}} : Finset (Finset ℤ)) := by
      rw [← example211_matchingSet_supp_eq]
      exact Finset.mem_image_of_mem _ hgm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
    rcases hs_mem with heq | heq | heq
    · exfalso; rw [heq] at h3; simp at h3
    · exfalso; rw [heq] at h3; simp at h3
    · exact heq
  · rintro rfl
    have hmem : ({0, 1} : Finset ℤ) ∈
        (matchingSet example211Weight).image (fun g => g.1.supp) := by
      rw [example211_matchingSet_supp_eq]; decide
    obtain ⟨g, hgm, hgsupp⟩ := Finset.mem_image.mp hmem
    have h01 : ({0, 1} : Finset ℤ) = {0, (0 : ℤ) + 1} := by decide
    have hg_eq : g.1 = WeightFn.ofFinset {0, (0 : ℤ) + 1} := by
      rw [← h01, ← hgsupp, WeightFn.ofFinset_supp]
    refine ⟨g, mem_matchingSetAt.mpr ⟨hgm, ⟨0, 3, by omega⟩, ?_, ?_, ?_⟩, hgsupp⟩
    · rw [hg_eq, capDiagramOfWeight_twoCapNested]
      simp [twoCapDiagram]
    · dsimp only; omega
    · dsimp only; exact hmax.symm

/-- The index-`2` matching set `♭_2 (2, 3)` has cardinality `1`. -/
theorem example211_matchingSetAt_two_card (hr : 0 < example211Weight.atypicality) :
    (matchingSetAt example211Weight hr 2).card = 1 := by
  rw [card_eq_card_image_supp, example211_matchingSetAt_two_supp_eq hr]; decide

end Papers.arxiv_2509_10868
