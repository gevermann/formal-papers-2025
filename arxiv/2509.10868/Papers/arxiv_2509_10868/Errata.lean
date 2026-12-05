module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian M. Musson, "Catalan numbers and a
   conjecture on the maximum composition length of a Kac module", arXiv:2509.10868,
   https://arxiv.org/abs/2509.10868. Original paper copyright (c) 2025 the author(s), licensed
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

/-!
# Counterexamples for Sharp Hypotheses in Cap-Diagram Recursion

This module collects formal counterexamples under standard Lean axioms showing the necessity of
the exact hypotheses used in the companion modules of this formalization of Ian M. Musson,
*Catalan numbers and a conjecture on the maximum composition length of a Kac module*
(`arXiv:2509.10868`).

## Main declarations

* `erratum1_potentialMoves_ne_source` and `erratum1_legalMoves_ne_source`: for `f = (1, 4, 5, 7)`,
  the 1-indexed move sets are `PM f = {1, 3, 4}` and `LM f = {1}`, while `{0, 2, 6}` and `{6}` are
  their images under the left-endpoint map `i ↦ a + 1 - 2i`.
* `rightSplitWeightSource`, `erratum2_source_rightSplit_atypicality_counterexample`, and
  `erratum2_unrestricted_lemma25_lemma29_counterexample`: for `f = (2, 4)` and `i = 2`, restricting
  the right-split weight to `(b, a_r]` gives atypicality `2 ≠ i - 1`, and even on `(b, a_r)` the
  unrestricted matching set `♭ f_{R,2}` has size `2 > C_1 = 1` and breaks the product count
  `|♭_2 f| = 1`.
* `erratum3_corollary27_rhs_not_subset_lhs` and `erratum3_corollary27_lhs_not_subset_rhs`:
  generating `♭ f` via legal moves from `♭_{1/2} f` requires both the `f(b) = ·` condition
  (witnessed by `f = (2, 3)`, `h = (1, 3)`) and the identity case `g ∈ ♭_{1/2} f` (witnessed by
  `f = (1)`).
* `erratum4_lemma213b_counterexample`: for every `r > 0`, `standardWeight r` satisfies
  `slopePos = ∅` and `(slopeNegSet).Nonempty` while having `r` potential moves, showing that the
  strict bound `|PM f| ≤ r - 1` requires the support-interval condition `(slopeNegOn).Nonempty`.
* `erratum5_example215_counterexample`: for `f = (2, 3, 5, 7)`, verifies `PM f = {1, 2, 4}`,
  that `0137 → 0134` (`M^7_4`) is neither a potential nor a legal move, and that `1347 → 0134`
  (`M^7_0`) is a legal move producing `(0, 1, 3, 4)`.
-/

public section

namespace Papers.arxiv_2509_10868

open Finset

/-! ### Private cap-diagram and cardinality helpers -/

private def oneCapDiagram (a : ℤ) : CapDiagram where
  caps := {⟨a, a + 1, by omega⟩}
  disjoint_endpoints c₁ hc₁ c₂ hc₂ hne := by
    rw [mem_singleton] at hc₁ hc₂; exact absurd (hc₁.trans hc₂.symm) hne
  noncrossing c₁ hc₁ c₂ hc₂ _ := by rw [mem_singleton] at hc₁ hc₂; subst hc₁; subst hc₂; omega
  interior_covered c hc _ h1 h2 := by rw [mem_singleton] at hc; subst hc; dsimp at h1 h2; omega

private theorem capDiagramOfWeight_singleton (a : ℤ) :
    capDiagramOfWeight (WeightFn.ofFinset {a}) = oneCapDiagram a := by
  have hs : (oneCapDiagram a).startSet = {a} := by
    ext x; simp [CapDiagram.mem_startSet, oneCapDiagram, eq_comm]
  conv_lhs => rw [← hs]; exact capDiagramOfWeight_ofFinset_startSet (oneCapDiagram a)

private theorem cap_b_mem_supp {w : WeightFn} {c : Cap}
    (hc : c ∈ (capDiagramOfWeight w).caps) : c.b ∈ w.supp :=
  startSet_capDiagramOfWeight w ▸ CapDiagram.mem_startSet.mpr ⟨c, hc, rfl⟩

private theorem cap_end_eq_succ {w : WeightFn} {c : Cap}
    (hc : c ∈ (capDiagramOfWeight w).caps) (hnot : c.b + 1 ∉ w.supp) : c.e = c.b + 1 := by
  by_contra hne
  have hgt : c.b + 1 < c.e := by have := c.lt; omega
  rcases (capDiagramOfWeight_end_minimal hc).2 (c.b + 1) (by omega) hgt with
    hx | ⟨c', _, hcb, hce⟩
  · exact hnot hx
  · have := c'.lt; omega

private theorem card_eq_card_image_supp {r : ℕ} (S : Finset (WeightFn.OfRank r)) :
    S.card = (S.image (fun g => g.1.supp)).card := by
  symm; refine Finset.card_image_of_injOn fun g₁ _ g₂ _ h =>
    Subtype.ext (by rw [← g₁.1.ofFinset_supp, ← g₂.1.ofFinset_supp, h])

/-! ### 1. Printed move coordinates vs. 1-indexed move sets -/

/-- Counterexample showing that for `(1, 4, 5, 7)`, the potential move index set is `{1, 3, 4}`
rather than `{0, 2, 6}`, while `{0, 2, 6}` is the image of left endpoints `a + 1 - 2i`. -/
theorem erratum1_potentialMoves_ne_source (hr : 0 < example23Weight.atypicality) :
    potentialMoves example23Weight hr ≠ {0, 2, 6} ∧
      potentialMoves example23Weight hr = {1, 3, 4} ∧
      (potentialMoves example23Weight hr).image
        (fun i : ℕ => example23Weight.maxCross hr + 1 - 2 * (i : ℤ)) = {0, 2, 6} := by
  rw [example23_potentialMoves hr, example23_maxCross hr]; exact ⟨by decide, rfl, by decide⟩

/-- Counterexample showing that for `(1, 4, 5, 7)`, the legal move index set is `{1}` rather
than `{6}`, while `{6}` is the image of the left endpoint `a + 1 - 2i`. -/
theorem erratum1_legalMoves_ne_source (hr : 0 < example23Weight.atypicality) :
    legalMoves example23Weight hr ≠ {6} ∧
      legalMoves example23Weight hr = {1} ∧
      (legalMoves example23Weight hr).image
        (fun i : ℕ => example23Weight.maxCross hr + 1 - 2 * (i : ℤ)) = {6} := by
  rw [example23_legalMoves hr, example23_maxCross hr]; exact ⟨by decide, rfl, by decide⟩

/-! ### 2. Right split weight interval `(b, a_r]` and unrestricted `♭ f_{R,i}` -/

/-- The literal right-split weight restricting `f⁻¹(×)` to the half-open interval `(b, a_r]`,
including the rightmost cross `a_r`. -/
noncomputable def rightSplitWeightSource
    (f : WeightFn) (hr : 0 < f.atypicality) (b : ℤ) : WeightFn :=
  WeightFn.ofFinset (f.supp.filter (fun x => b < x ∧ x ≤ f.maxCross hr))

/-- Definitional characterization of `rightSplitWeightSource`. -/
theorem rightSplitWeightSource_def (f : WeightFn) (hr : 0 < f.atypicality) (b : ℤ) :
    rightSplitWeightSource f hr b =
      WeightFn.ofFinset (f.supp.filter (fun x => b < x ∧ x ≤ f.maxCross hr)) := by rfl

/-- Evaluation of `rightSplitWeightSource` at an integer point. -/
@[simp]
theorem rightSplitWeightSource_apply (f : WeightFn) (hr : 0 < f.atypicality) (b x : ℤ) :
    rightSplitWeightSource f hr b x =
      if b < x ∧ x ≤ f.maxCross hr then f x else false := by
  rw [rightSplitWeightSource_def, WeightFn.ofFinset_apply]
  by_cases h : b < x ∧ x ≤ f.maxCross hr <;> cases hx : f x <;> simp [h, WeightFn.mem_supp, hx]

/-- Support of `rightSplitWeightSource`. -/
@[simp]
theorem supp_rightSplitWeightSource (f : WeightFn) (hr : 0 < f.atypicality) (b : ℤ) :
    (rightSplitWeightSource f hr b).supp =
      f.supp.filter (fun x => b < x ∧ x ≤ f.maxCross hr) := by
  rw [rightSplitWeightSource_def, WeightFn.supp_ofFinset]

private theorem twoFourWeight_maxCross (hr : 0 < twoFourWeight.atypicality) :
    twoFourWeight.maxCross hr = 4 := by
  have hsupp : twoFourWeight.supp = {2, 4} := by rw [twoFourWeight_def, WeightFn.supp_ofFinset]
  have hmem := twoFourWeight.maxCross_mem_supp hr
  have h4 : (4 : ℤ) ∈ twoFourWeight.supp := by rw [hsupp]; decide
  have hle := twoFourWeight.le_maxCross_of_mem_supp hr h4
  rw [hsupp, mem_insert, mem_singleton] at hmem; omega

private theorem mem_two_potentialMoves_twoFour (hr : 0 < twoFourWeight.atypicality) :
    2 ∈ potentialMoves twoFourWeight hr := by
  rw [mem_potentialMoves, isPotentialMove_iff, isBalanced_iff, twoFourWeight_maxCross hr,
    twoFourWeight_def]; simp only [WeightFn.ofFinset_apply]; decide

private theorem leftSplitWeight_twoFour_eq :
    leftSplitWeight twoFourWeight 1 = WeightFn.ofFinset ∅ := by
  rw [leftSplitWeight_def, twoFourWeight_def, WeightFn.supp_ofFinset]; congr 1

private theorem rightSplitWeight_twoFour_eq :
    rightSplitWeight twoFourWeight 1 4 = WeightFn.ofFinset {2} := by
  rw [rightSplitWeight_def, twoFourWeight_def, WeightFn.supp_ofFinset]; congr 1

/-- Counterexample showing that defining the right-split weight on `(b, a_r]` fails the
atypicality identity `#f_{R,i} = i - 1`: for `(2, 4)` and `i = 2` (`b = 1`),
`rightSplitWeightSource` has atypicality `2 ≠ 2 - 1`, whereas `rightSplitWeight` on `(1, 4)`
has atypicality `1`. -/
theorem erratum2_source_rightSplit_atypicality_counterexample
    (hr : 0 < twoFourWeight.atypicality) :
    twoFourWeight.maxCross hr = 4 ∧ 2 ∈ potentialMoves twoFourWeight hr ∧
      (rightSplitWeightSource twoFourWeight hr 1).atypicality = 2 ∧
      (rightSplitWeightSource twoFourWeight hr 1).atypicality ≠ 2 - 1 ∧
      (rightSplitWeight twoFourWeight 1 4).atypicality = 1 := by
  have hmax := twoFourWeight_maxCross hr
  have hsrc : (rightSplitWeightSource twoFourWeight hr 1).atypicality = 2 := by
    rw [rightSplitWeightSource_def, hmax, WeightFn.atypicality_ofFinset, twoFourWeight_def,
      WeightFn.supp_ofFinset]; decide
  have hrep : (rightSplitWeight twoFourWeight 1 4).atypicality = 1 := by
    rw [rightSplitWeight_twoFour_eq, WeightFn.atypicality_ofFinset]; decide
  exact ⟨hmax, mem_two_potentialMoves_twoFour hr, hsrc, by omega, hrep⟩

private theorem matches_singleton_two_iff (a : ℤ) :
    (capDiagramOfWeight (WeightFn.ofFinset {a})).Matches (WeightFn.ofFinset {2}) ↔
      a = 1 ∨ a = 2 := by
  rw [capDiagramOfWeight_singleton, CapDiagram.matches_iff]
  simp [oneCapDiagram, WeightFn.ofFinset_apply]; omega

private theorem image_supp_matchingSet_singleton_two :
    (matchingSet (WeightFn.ofFinset {2})).image (fun g => g.1.supp) = {{1}, {2}} := by
  have hrank2 : (WeightFn.ofFinset {2}).atypicality = 1 := by
    rw [WeightFn.atypicality_ofFinset]; decide
  ext s; simp only [mem_image, mem_matchingSet, mem_insert, mem_singleton]; constructor
  · rintro ⟨g, hmatch, rfl⟩
    obtain ⟨a, ha⟩ := card_eq_one.mp (by rw [← WeightFn.atypicality_def, g.2, hrank2])
    have hg_eq : g.1 = WeightFn.ofFinset {a} := by rw [← ha, WeightFn.ofFinset_supp]
    rw [hg_eq, matches_singleton_two_iff] at hmatch; rcases hmatch with rfl | rfl <;> simp [ha]
  · rintro (rfl | rfl)
    · exact ⟨⟨WeightFn.ofFinset {1}, by rw [WeightFn.atypicality_ofFinset, hrank2]; decide⟩,
        (matches_singleton_two_iff 1).mpr (Or.inl rfl), WeightFn.supp_ofFinset _⟩
    · exact ⟨⟨WeightFn.ofFinset {2}, rfl⟩,
        (matches_singleton_two_iff 2).mpr (Or.inr rfl), WeightFn.supp_ofFinset _⟩

private theorem card_matchingSet_empty : (matchingSet (WeightFn.ofFinset ∅)).card = 1 := by
  have hsing : matchingSet (WeightFn.ofFinset ∅) = {⟨WeightFn.ofFinset ∅, rfl⟩} := by
    ext g; simp only [mem_singleton]
    refine ⟨fun _ => Subtype.ext ?_, fun h => h ▸ self_mem_matchingSet _⟩
    rw [← g.1.ofFinset_supp]; congr 1
    rw [← card_eq_zero, ← WeightFn.atypicality_def, g.2, WeightFn.atypicality_ofFinset]; decide
  rw [hsing, card_singleton]

/-- Counterexample showing that even on the open interval `(b, a_r)`, the unrestricted matching
set `♭ f_{R,i}` fails both the Catalan bound `|♭ f_{R,i}| ≤ C_{i-1}` and the product formula
`|♭_i f| = |♭ f_{L,i}| · |♭ f_{R,i}|`: for `(2, 4)` and `i = 2`,
`|♭ (rightSplitWeight twoFourWeight 1 4)| = 2 > C_1 = 1` whereas
`|♭_2 twoFourWeight| = 1 ≠ 1 · 2`. -/
theorem erratum2_unrestricted_lemma25_lemma29_counterexample
    (hr : 0 < twoFourWeight.atypicality) :
    (matchingSet (rightSplitWeight twoFourWeight 1 4)).card = 2 ∧
      ¬ ((matchingSet (rightSplitWeight twoFourWeight 1 4)).card ≤ catalan (2 - 1)) ∧
      (matchingSetAt twoFourWeight hr 2).card = 1 ∧
      (matchingSet (leftSplitWeight twoFourWeight 1)).card *
        (matchingSet (rightSplitWeight twoFourWeight 1 4)).card = 2 ∧
      (matchingSetAt twoFourWeight hr 2).card ≠
        (matchingSet (leftSplitWeight twoFourWeight 1)).card *
          (matchingSet (rightSplitWeight twoFourWeight 1 4)).card := by
  have hcardR : (matchingSet (rightSplitWeight twoFourWeight 1 4)).card = 2 := by
    rw [rightSplitWeight_twoFour_eq, card_eq_card_image_supp,
      image_supp_matchingSet_singleton_two]; decide
  have hcardL : (matchingSet (leftSplitWeight twoFourWeight 1)).card = 1 := by
    rw [leftSplitWeight_twoFour_eq, card_matchingSet_empty]
  have hstrict_img : (matchingSetStrictlyBounded (WeightFn.ofFinset {2}) 1 4).image
      (fun g => g.1.supp) = {{2}} := by
    ext s; simp only [mem_image, mem_matchingSetStrictlyBounded, mem_singleton]; constructor
    · rintro ⟨g, ⟨hg_mem, hstrict⟩, rfl⟩
      have hsub := mem_image_of_mem (fun w : WeightFn.OfRank _ => w.1.supp) hg_mem
      rw [image_supp_matchingSet_singleton_two] at hsub
      rcases mem_insert.mp hsub with h1 | h2
      · exfalso; have hg1 : g.1 = WeightFn.ofFinset {1} := by rw [← h1, WeightFn.ofFinset_supp]
        rw [hg1, capDiagramOfWeight_singleton, CapDiagram.boundedStrictly_iff] at hstrict
        have hlt := (hstrict ⟨1, 2, by omega⟩ (by simp [oneCapDiagram])).1; dsimp at hlt; omega
      · exact mem_singleton.mp h2
    · rintro rfl
      refine ⟨⟨_, rfl⟩, ⟨self_mem_matchingSet _, ?_⟩, WeightFn.supp_ofFinset _⟩
      rw [capDiagramOfWeight_singleton, CapDiagram.boundedStrictly_iff]
      intro c hc; simp only [oneCapDiagram, mem_singleton] at hc; subst hc; dsimp; omega
  have hcard_strict :
      (matchingSetStrictlyBounded (rightSplitWeight twoFourWeight 1 4) 1 4).card = 1 := by
    rw [rightSplitWeight_twoFour_eq, card_eq_card_image_supp, hstrict_img]; decide
  have hcard_at : (matchingSetAt twoFourWeight hr 2).card = 1 := by
    have hrec := card_matchingSetAt_eq twoFourWeight hr (mem_two_potentialMoves_twoFour hr)
    rw [twoFourWeight_maxCross hr, show (4 : ℤ) + 1 - 2 * ((2 : ℕ) : ℤ) = 1 by norm_num] at hrec
    rw [hrec, hcardL, hcard_strict]
  have hcat1 : catalan (2 - 1) = 1 := by simp
  refine ⟨hcardR, by omega, hcard_at, by rw [hcardL, hcardR], ?_⟩
  rw [hcard_at, hcardL, hcardR]; omega

/-! ### 3. Omitted `f(b) = ·` and `i = 1/2` conditions in legal-move generation -/

/-- Counterexample showing that legal moves from `h ∈ matchingSetHalf f hr` can produce weights
outside `matchingSet f` when `f b = true`: for `f = (2, 3)`, `h = (1, 3)` is in
`matchingSetHalf f hr` and `g = swapCross h 2 3 = (1, 2)` is legal, yet `g ∉ matchingSet f`. -/
theorem erratum3_corollary27_rhs_not_subset_lhs :
    let f := WeightFn.ofFinset {2, 3}
    let h := WeightFn.ofFinset {1, 3}
    let g := WeightFn.ofFinset {1, 2}
    ∃ (hr : 0 < f.atypicality) (hh_rank : h.atypicality = f.atypicality)
      (hg_rank : g.atypicality = f.atypicality),
      (⟨h, hh_rank⟩ : WeightFn.OfRank f.atypicality) ∈ matchingSetHalf f hr ∧
        IsLegalMove h 2 3 ∧
        g = swapCross h 2 3 ∧
        (⟨g, hg_rank⟩ : WeightFn.OfRank f.atypicality) ∉ matchingSet f := by
  intro f h g
  have hr : 0 < f.atypicality := by rw [WeightFn.atypicality_ofFinset]; decide
  have hh_rank : h.atypicality = f.atypicality := by simp [h, f, WeightFn.atypicality_ofFinset]
  have hg_rank : g.atypicality = f.atypicality := by simp [g, f, WeightFn.atypicality_ofFinset]
  have hf_max : f.maxCross hr = 3 := by
    have hsupp : f.supp = {2, 3} := WeightFn.supp_ofFinset {2, 3}
    have hmem := f.maxCross_mem_supp hr
    have hle := WeightFn.le_maxCross_of_mem_supp hr (hsupp ▸ by decide : (3 : ℤ) ∈ f.supp)
    rw [hsupp, mem_insert, mem_singleton] at hmem; omega
  have hmatch_h_m : (⟨h, hh_rank⟩ : WeightFn.OfRank f.atypicality) ∈ matchingSet f := by
    rw [mem_matchingSet, CapDiagram.matches_iff]; intro c hc
    have hcb := cap_b_mem_supp hc
    simp only [h, WeightFn.supp_ofFinset, mem_insert, mem_singleton] at hcb
    have hce := cap_end_eq_succ hc
      (by rw [WeightFn.supp_ofFinset]; rcases hcb with h1 | h1 <;> simp [h1])
    rcases hcb with h1 | h1 <;> (rw [h1] at hce; simp [f, WeightFn.ofFinset_apply, h1, hce])
  have hmatch_h : (⟨h, hh_rank⟩ : WeightFn.OfRank f.atypicality) ∈ matchingSetHalf f hr := by
    rw [mem_matchingSetHalf_iff_maxCross_mem_supp hmatch_h_m, hf_max]; simp [h]
  have hleg : IsLegalMove h 2 3 := by
    rw [isLegalMove_iff, isPotentialMove_iff, isBalanced_iff]
    simp only [h, WeightFn.ofFinset_apply]; decide
  have hswap : g = swapCross h 2 3 := by
    rw [swapCross_def]; dsimp only [g, h]; rw [WeightFn.supp_ofFinset]; congr 1; decide
  have hnot_g : (⟨g, hg_rank⟩ : WeightFn.OfRank f.atypicality) ∉ matchingSet f := by
    rw [mem_matchingSet, CapDiagram.matches_iff]; intro hm_f
    have h2 : (2 : ℤ) ∈ (capDiagramOfWeight g).startSet := by
      rw [startSet_capDiagramOfWeight, WeightFn.supp_ofFinset]; decide
    obtain ⟨c, hc, hcb⟩ := CapDiagram.mem_startSet.mp h2
    have hce := cap_end_eq_succ hc (by rw [hcb, WeightFn.supp_ofFinset]; decide)
    have hne_f := hm_f c hc; rw [hce, hcb] at hne_f; simp [f, WeightFn.ofFinset_apply] at hne_f
  exact ⟨hr, hh_rank, hg_rank, hmatch_h, hleg, hswap, hnot_g⟩

/-- Counterexample showing that `matchingSet f` is not exhausted by non-identity legal moves
from `matchingSetHalf f hr` alone: for `f = (1)`, `f ∈ matchingSet f` is not of the form
`swapCross h.1 b a` for any `h ∈ matchingSetHalf f hr` and legal move `IsLegalMove h.1 b a`. -/
theorem erratum3_corollary27_lhs_not_subset_rhs :
    let f := WeightFn.ofFinset {1}
    ∃ hr : 0 < f.atypicality,
      (⟨f, rfl⟩ : WeightFn.OfRank f.atypicality) ∈ matchingSet f ∧
        ¬ ∃ h ∈ matchingSetHalf f hr, ∃ b a : ℤ, IsLegalMove h.1 b a ∧ f = swapCross h.1 b a := by
  intro f
  have hr : 0 < f.atypicality := by rw [WeightFn.atypicality_ofFinset]; decide
  have hf_max : f.maxCross hr = 1 := by
    have hmem := f.maxCross_mem_supp hr; rw [WeightFn.mem_supp, WeightFn.ofFinset_apply] at hmem
    simpa [mem_singleton] using hmem
  refine ⟨hr, self_mem_matchingSet f, ?_⟩
  rintro ⟨h, hh, b, a, hleg, hswap⟩
  have hh_max := (mem_matchingSetHalf_iff_maxCross_mem_supp (mem_matchingSetHalf.mp hh).1).mp hh
  rw [hf_max, WeightFn.mem_supp] at hh_max
  have hfb := ((isPotentialMove_iff _ _ _).mp ((isLegalMove_iff _ _ _).mp hleg).1).2.1
  have hb_mem : b ∈ f.supp := WeightFn.mem_supp.mpr (by rw [hswap, swapCross_apply]; simp)
  rw [WeightFn.supp_ofFinset, mem_singleton] at hb_mem
  rw [hb_mem, hh_max] at hfb; cases hfb

/-! ### 4. Global `slopeNegSet` vs. support-interval `slopeNegOn` -/

/-- Counterexample showing that `slopePos f hr = ∅ ∧ (slopeNegSet f hr).Nonempty` does not imply
`(potentialMoves f hr).card ≤ f.atypicality - 1`: for every `r > 0`, `WeightFn.standardWeight r`
satisfies `slopePos = ∅` and `(slopeNegSet).Nonempty`, yet has `r` potential moves. -/
theorem erratum4_lemma213b_counterexample (r : ℕ) (hr_pos : 0 < r) :
    let p := WeightFn.standardWeight r
    ∃ hr : 0 < p.atypicality,
      slopePos p hr = ∅ ∧
        (slopeNegSet p hr).Nonempty ∧
        (potentialMoves p hr).card = r ∧
        ¬ ((potentialMoves p hr).card ≤ p.atypicality - 1) := by
  intro p
  have hr : 0 < p.atypicality := by rw [WeightFn.atypicality_standardWeight]; exact hr_pos
  have hpos : slopePos p hr = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro b hb
    obtain ⟨h1, h2⟩ := mem_slopePos.mp hb
    obtain ⟨k₁, _, _⟩ := (WeightFn.standardWeight_eq_true r b).mp h1
    obtain ⟨k₂, _, _⟩ := (WeightFn.standardWeight_eq_true r (b + 1)).mp h2; omega
  have hcard := card_potentialMoves_standardWeight r hr
  have hat := WeightFn.atypicality_standardWeight r
  exact ⟨hr, hpos, slopeNegSet_nonempty p hr, hcard, by rw [hcard, hat]; omega⟩

/-! ### 5. Example 2.15 move-index notation and misattributed `0134` move -/

/-- Counterexample for `Example 2.15` (`f = (2, 3, 5, 7)`):
1. `PM f = {1, 2, 4}` (not `{0, 4, 6}`, which is the image of left endpoints `a + 1 - 2i`).
2. `0137 → 0134` (`M^7_4`) is neither a potential move nor a legal move (`(4, 7)` has zero `×`
   and two `·` in `0137`).
3. `1347 → 0134` (`M^7_0`) is a legal move producing `(0, 1, 3, 4)`. -/
theorem erratum5_example215_counterexample :
    let f := WeightFn.ofFinset {2, 3, 5, 7}
    ∃ hr : 0 < f.atypicality,
      potentialMoves f hr ≠ {0, 4, 6} ∧
        potentialMoves f hr = {1, 2, 4} ∧
        (potentialMoves f hr).image (fun i : ℕ => f.maxCross hr + 1 - 2 * (i : ℤ)) = {0, 4, 6} ∧
        ¬ IsPotentialMove (WeightFn.ofFinset {0, 1, 3, 7}) 4 7 ∧
        ¬ IsLegalMove (WeightFn.ofFinset {0, 1, 3, 7}) 4 7 ∧
        IsLegalMove (WeightFn.ofFinset {1, 3, 4, 7}) 0 7 ∧
        swapCross (WeightFn.ofFinset {1, 3, 4, 7}) 0 7 = WeightFn.ofFinset {0, 1, 3, 4} := by
  intro f
  have hat : f.atypicality = 4 := by rw [WeightFn.atypicality_ofFinset]; decide
  have hr : 0 < f.atypicality := by omega
  have hmax : f.maxCross hr = 7 := by
    have h := WeightFn.maxCross_eq_true f hr
    rw [WeightFn.ofFinset_apply] at h
    refine le_antisymm (by simp at h; omega) (WeightFn.le_maxCross_of_mem_supp hr ?_)
    rw [WeightFn.mem_supp, WeightFn.ofFinset_apply]; decide
  have hpm : potentialMoves f hr = {1, 2, 4} := by
    simp only [potentialMoves_def, hat, hmax, isPotentialMove_iff, isBalanced_iff]
    simp only [f, WeightFn.ofFinset_apply]
    decide
  have hnot_pm : ¬ IsPotentialMove (WeightFn.ofFinset {0, 1, 3, 7}) 4 7 := by
    rw [isPotentialMove_iff, isBalanced_iff]
    simp only [WeightFn.ofFinset_apply]; decide
  have hnot_lm : ¬ IsLegalMove (WeightFn.ofFinset {0, 1, 3, 7}) 4 7 := fun h =>
    hnot_pm ((isLegalMove_iff _ _ _).mp h).1
  have hleg : IsLegalMove (WeightFn.ofFinset {1, 3, 4, 7}) 0 7 := by
    rw [isLegalMove_iff, isPotentialMove_iff, isBalanced_iff]
    simp only [WeightFn.ofFinset_apply]; decide
  have hswap : swapCross (WeightFn.ofFinset {1, 3, 4, 7}) 0 7 = WeightFn.ofFinset {0, 1, 3, 4} := by
    rw [swapCross_def, WeightFn.supp_ofFinset]; congr 1
  refine ⟨hr, ?_, hpm, ?_, hnot_pm, hnot_lm, hleg, hswap⟩
  · rw [hpm]; decide
  · rw [hpm, hmax]; decide

end Papers.arxiv_2509_10868
