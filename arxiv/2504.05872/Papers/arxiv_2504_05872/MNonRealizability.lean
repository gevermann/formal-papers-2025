module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Janasz, Izabela Leśniak, "On free
   line arrangements with double, triple and quadruple points", arXiv:2504.05872,
   https://arxiv.org/abs/2504.05872. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05872.MDeletionBounds
public import Papers.arxiv_2504_05872.MObstructions

import Mathlib.Tactic.NormNum

/-!
# Real Non-Realizability of `M`-Line Weak Combinatorics in `arxiv-2504.05872`

Complete proof of Theorem `\label{classy}` (`source.tex:346-352`),
establishing under standard Lean axioms that none of the `9` weak-combinatorics tuples in
`nonRealizableMLineWeakCombinatorics` is realized by a real projective line arrangement with at
most quadruple intersection points.

## Main declarations

* `not_realizable_10_9_0_6`, `not_realizable_12_12_0_9`, `not_realizable_17_22_0_19`: simplicial
  triple-point obstructions (`n₂ = 3 + n₄`, `n₃ = 0`, `d ≥ 6`).
* `not_realizable_7_6_1_2`, `not_realizable_15_18_1_14`: one-line deletion Melchior sum
  obstructions (`n₃ = 1`).
* `not_realizable_9_9_1_4`: two-line deletion Melchior obstruction at the unique triple point.
* `not_realizable_11_13_0_7`: quadruple-point pair packing convexity obstruction.
* `theorem_classy`: Theorem `\label{classy}` —
  `weakCombinatorics 𝒜 ∉ nonRealizableMLineWeakCombinatorics`.

## Source correspondence

Corresponds to Theorem `\label{classy}` in `source.tex:346-352`
(`arXiv:2504.05872`, Section 4).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_05872

open scoped LinearAlgebra.Projectivization
open Projectivization (IsProjectiveLineArrangement pointMultiplicity concurrencyCount)

section FastNonRealizability

private lemma not_realizable_of_simplicial_no_triple
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜)
    (h6 : 6 ≤ 𝒜.card) (h24 : concurrencyCount 𝒜 2 = 3 + concurrencyCount 𝒜 4)
    (hn3 : concurrencyCount 𝒜 3 = 0) : False := by
  have hnp : IsNonPencil 𝒜 := isNonPencil_of_five_le_card h4 (by omega)
  have hsimp := (isSimplicialLineArrangement_iff_quadruple h𝒜 hnp h4).mpr h24
  have hle := four_le_n3_of_simplicial_quadruple h𝒜 hnp h4 h6 hsimp
  omega

/-- No real projective line arrangement with at most quadruple points has weak combinatorics
`(10; 9, 0, 6)`. -/
theorem not_realizable_10_9_0_6
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜)
    (hw : weakCombinatorics 𝒜 = (10, 9, 0, 6)) : False := by
  rw [weakCombinatorics_def] at hw
  have hd : 𝒜.card = 10 := congrArg Prod.fst hw
  have hn2 : concurrencyCount 𝒜 2 = 9 := congrArg (fun x ↦ x.2.1) hw
  have hn3 : concurrencyCount 𝒜 3 = 0 := congrArg (fun x ↦ x.2.2.1) hw
  have hn4 : concurrencyCount 𝒜 4 = 6 := congrArg (fun x ↦ x.2.2.2) hw
  exact not_realizable_of_simplicial_no_triple h𝒜 h4 (by omega) (by omega) hn3

/-- No real projective line arrangement with at most quadruple points has weak combinatorics
`(12; 12, 0, 9)`. -/
theorem not_realizable_12_12_0_9
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜)
    (hw : weakCombinatorics 𝒜 = (12, 12, 0, 9)) : False := by
  rw [weakCombinatorics_def] at hw
  have hd : 𝒜.card = 12 := congrArg Prod.fst hw
  have hn2 : concurrencyCount 𝒜 2 = 12 := congrArg (fun x ↦ x.2.1) hw
  have hn3 : concurrencyCount 𝒜 3 = 0 := congrArg (fun x ↦ x.2.2.1) hw
  have hn4 : concurrencyCount 𝒜 4 = 9 := congrArg (fun x ↦ x.2.2.2) hw
  exact not_realizable_of_simplicial_no_triple h𝒜 h4 (by omega) (by omega) hn3

/-- No real projective line arrangement with at most quadruple points has weak combinatorics
`(17; 22, 0, 19)`. -/
theorem not_realizable_17_22_0_19
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜)
    (hw : weakCombinatorics 𝒜 = (17, 22, 0, 19)) : False := by
  rw [weakCombinatorics_def] at hw
  have hd : 𝒜.card = 17 := congrArg Prod.fst hw
  have hn2 : concurrencyCount 𝒜 2 = 22 := congrArg (fun x ↦ x.2.1) hw
  have hn3 : concurrencyCount 𝒜 3 = 0 := congrArg (fun x ↦ x.2.2.1) hw
  have hn4 : concurrencyCount 𝒜 4 = 19 := congrArg (fun x ↦ x.2.2.2) hw
  exact not_realizable_of_simplicial_no_triple h𝒜 h4 (by omega) (by omega) hn3

private lemma sum_r4_lower_bound_of_n3_eq_one
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hn3 : concurrencyCount 𝒜 3 = 1) {a b : ℕ}
    (ha : ∀ L ∈ 𝒜, linePointCount 𝒜 L 3 = 1 → a ≤ linePointCount 𝒜 L 4)
    (hb : ∀ L ∈ 𝒜, linePointCount 𝒜 L 3 = 0 → b ≤ linePointCount 𝒜 L 4) :
    (𝒜.card - 3) * b + 3 * a ≤ 4 * concurrencyCount 𝒜 4 := by
  classical
  obtain ⟨Tp, hTp_mult, -, hTp_in, hTp_out⟩ := exists_unique_triple_point h𝒜 hn3
  let Tl := 𝒜.filter fun L ↦ Tp ∈ L
  have hTl_card : Tl.card = 3 := by rwa [← Projectivization.pointMultiplicity_def]
  have hsub : Tl ⊆ 𝒜 := Finset.filter_subset _ _
  have hsum4 : ∑ L ∈ 𝒜 \ Tl, linePointCount 𝒜 L 4 + ∑ L ∈ Tl, linePointCount 𝒜 L 4 =
      4 * concurrencyCount 𝒜 4 := by
    rw [Finset.sum_sdiff hsub, sum_linePointCount_eq]
  have hge_in : 3 * a ≤ ∑ L ∈ Tl, linePointCount 𝒜 L 4 := calc
    3 * a = ∑ _L ∈ Tl, a := by rw [Finset.sum_const, smul_eq_mul, hTl_card]
    _ ≤ ∑ L ∈ Tl, linePointCount 𝒜 L 4 := Finset.sum_le_sum fun L hL ↦
        ha L (Finset.mem_filter.mp hL).1
          (hTp_in L (Finset.mem_filter.mp hL).1 (Finset.mem_filter.mp hL).2)
  have hge_out : (𝒜.card - 3) * b ≤ ∑ L ∈ 𝒜 \ Tl, linePointCount 𝒜 L 4 := calc
    (𝒜.card - 3) * b = ∑ _L ∈ 𝒜 \ Tl, b := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hsub, hTl_card]
    _ ≤ ∑ L ∈ 𝒜 \ Tl, linePointCount 𝒜 L 4 := Finset.sum_le_sum fun L hL ↦ by
        have hL𝒜 := (Finset.mem_sdiff.mp hL).1
        have hnot : Tp ∉ L := fun h ↦ (Finset.mem_sdiff.mp hL).2 (Finset.mem_filter.mpr ⟨hL𝒜, h⟩)
        exact hb L hL𝒜 (hTp_out L hL𝒜 hnot)
  omega

/-- No real projective line arrangement with at most quadruple points has weak combinatorics
`(7; 6, 1, 2)`. -/
theorem not_realizable_7_6_1_2
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜)
    (hw : weakCombinatorics 𝒜 = (7, 6, 1, 2)) : False := by
  rw [weakCombinatorics_def] at hw
  have hd : 𝒜.card = 7 := congrArg Prod.fst hw
  have hn2 : concurrencyCount 𝒜 2 = 6 := congrArg (fun x ↦ x.2.1) hw
  have hn3 : concurrencyCount 𝒜 3 = 1 := congrArg (fun x ↦ x.2.2.1) hw
  have hn4 : concurrencyCount 𝒜 4 = 2 := congrArg (fun x ↦ x.2.2.2) hw
  have hlb := sum_r4_lower_bound_of_n3_eq_one h𝒜 hn3 (a := 1) (b := 2)
    (fun L hL hr3 ↦ by have := one_line_deletion_melchior_quadruple h𝒜 h4 (by omega) hL; omega)
    (fun L hL hr3 ↦ by have := one_line_deletion_melchior_quadruple h𝒜 h4 (by omega) hL; omega)
  omega

/-- No real projective line arrangement with at most quadruple points has weak combinatorics
`(15; 18, 1, 14)`. -/
theorem not_realizable_15_18_1_14
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜)
    (hw : weakCombinatorics 𝒜 = (15, 18, 1, 14)) : False := by
  rw [weakCombinatorics_def] at hw
  have hd : 𝒜.card = 15 := congrArg Prod.fst hw
  have hn2 : concurrencyCount 𝒜 2 = 18 := congrArg (fun x ↦ x.2.1) hw
  have hn3 : concurrencyCount 𝒜 3 = 1 := congrArg (fun x ↦ x.2.2.1) hw
  have hn4 : concurrencyCount 𝒜 4 = 14 := congrArg (fun x ↦ x.2.2.2) hw
  have hlb := sum_r4_lower_bound_of_n3_eq_one h𝒜 hn3 (a := 3) (b := 4)
    (fun L hL hr3 ↦ by have := one_line_deletion_melchior_quadruple h𝒜 h4 (by omega) hL; omega)
    (fun L hL hr3 ↦ by have := one_line_deletion_melchior_quadruple h𝒜 h4 (by omega) hL; omega)
  omega

/-- No real projective line arrangement with at most quadruple points has weak combinatorics
`(9; 9, 1, 4)`. -/
theorem not_realizable_9_9_1_4
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜)
    (hw : weakCombinatorics 𝒜 = (9, 9, 1, 4)) : False := by
  classical
  rw [weakCombinatorics_def] at hw
  have hd : 𝒜.card = 9 := congrArg Prod.fst hw
  have hn2 : concurrencyCount 𝒜 2 = 9 := congrArg (fun x ↦ x.2.1) hw
  have hn3 : concurrencyCount 𝒜 3 = 1 := congrArg (fun x ↦ x.2.2.1) hw
  have hn4 : concurrencyCount 𝒜 4 = 4 := congrArg (fun x ↦ x.2.2.2) hw
  obtain ⟨Tp, hTp_mult, -, hTp_in, hTp_out⟩ := exists_unique_triple_point h𝒜 hn3
  let Tl := 𝒜.filter fun L ↦ Tp ∈ L
  have hTl_card : Tl.card = 3 := by rwa [← Projectivization.pointMultiplicity_def]
  have hsub : Tl ⊆ 𝒜 := Finset.filter_subset _ _
  have hout_eq : ∀ L ∈ 𝒜 \ Tl, linePointCount 𝒜 L 4 = 2 := fun L hL ↦ by
    have hL𝒜 := (Finset.mem_sdiff.mp hL).1
    have hnot : Tp ∉ L := fun h ↦ (Finset.mem_sdiff.mp hL).2 (Finset.mem_filter.mpr ⟨hL𝒜, h⟩)
    have hr3 := hTp_out L hL𝒜 hnot
    have hdel := one_line_deletion_melchior_quadruple h𝒜 h4 (by omega) hL𝒜
    have hinc := line_incident_sum_quadruple h𝒜 h4 hL𝒜
    omega
  have hsum_out : ∑ L ∈ 𝒜 \ Tl, linePointCount 𝒜 L 4 = 12 := by
    rw [Finset.sum_congr rfl hout_eq, Finset.sum_const, smul_eq_mul,
      Finset.card_sdiff_of_subset hsub, hd, hTl_card]
  have hsum_in : ∑ L ∈ Tl, linePointCount 𝒜 L 4 = 4 := by
    have hsplit : ∑ L ∈ 𝒜 \ Tl, linePointCount 𝒜 L 4 + ∑ L ∈ Tl, linePointCount 𝒜 L 4 = 16 := by
      rw [Finset.sum_sdiff hsub, sum_linePointCount_eq, hn4]
    omega
  have eTl : Tl ≃ Fin 3 := Tl.equivFinOfCardEq hTl_card
  let L : Fin 3 → Projectivization.Subspace ℝ (Fin 3 → ℝ) := fun i ↦ (eTl.symm i).1
  have hsum3 : linePointCount 𝒜 (L 0) 4 + linePointCount 𝒜 (L 1) 4 +
      linePointCount 𝒜 (L 2) 4 = 4 := by
    have hsum_e : ∑ i : Fin 3, linePointCount 𝒜 (L i) 4 = 4 := by
      calc ∑ i : Fin 3, linePointCount 𝒜 (L i) 4
          = ∑ x : Tl, linePointCount 𝒜 x.1 4 :=
            Equiv.sum_comp eTl.symm fun x : Tl ↦ linePointCount 𝒜 x.1 4
        _ = ∑ x ∈ Tl, linePointCount 𝒜 x 4 :=
            Finset.sum_coe_sort Tl (fun x ↦ linePointCount 𝒜 x 4)
        _ = 4 := hsum_in
    rwa [Fin.sum_univ_three] at hsum_e
  have hpair : ∃ i j : Fin 3, i ≠ j ∧ linePointCount 𝒜 (L i) 4 + linePointCount 𝒜 (L j) 4 ≤ 2 := by
    by_contra h; push Not at h
    have h01 := h 0 1 (by decide)
    have h02 := h 0 2 (by decide)
    have h12 := h 1 2 (by decide)
    omega
  obtain ⟨i, j, hij, hle2⟩ := hpair
  have hLi : L i ∈ 𝒜 := (Finset.mem_filter.mp (eTl.symm i).2).1
  have hLj : L j ∈ 𝒜 := (Finset.mem_filter.mp (eTl.symm j).2).1
  have hpLi : Tp ∈ L i := (Finset.mem_filter.mp (eTl.symm i).2).2
  have hpLj : Tp ∈ L j := (Finset.mem_filter.mp (eTl.symm j).2).2
  have hne : L i ≠ L j := fun h ↦ hij (eTl.symm.injective (Subtype.ext h))
  have hr3i := hTp_in (L i) hLi hpLi
  have hr3j := hTp_in (L j) hLj hpLj
  have hdel2 := two_line_deletion_melchior_triple h𝒜 h4 (by omega) hLi hLj hne hpLi hpLj hTp_mult
  omega

/-- No real projective line arrangement has weak combinatorics `(11; 13, 0, 7)`. -/
theorem not_realizable_11_13_0_7
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hw : weakCombinatorics 𝒜 = (11, 13, 0, 7)) : False := by
  rw [weakCombinatorics_def] at hw
  have hd : 𝒜.card = 11 := congrArg Prod.fst hw
  have hn4 : concurrencyCount 𝒜 4 = 7 := congrArg (fun x ↦ x.2.2.2) hw
  have hsum4 : ∑ L ∈ 𝒜, linePointCount 𝒜 L 4 = 28 := by rw [sum_linePointCount_eq, hn4]
  have hch_le : ∑ L ∈ 𝒜, (linePointCount 𝒜 L 4).choose 2 ≤ 21 := by
    have h := sum_choose_two_linePointCount_four_le h𝒜; rw [hn4] at h; exact h
  have hsum_le := Finset.sum_le_sum fun L (_ : L ∈ 𝒜) ↦
    four_mul_le_two_mul_choose_two_add_six (linePointCount 𝒜 L 4)
  have hsum_lhs : ∑ L ∈ 𝒜, 4 * linePointCount 𝒜 L 4 = 112 := by rw [← Finset.mul_sum, hsum4]; rfl
  have hsum_rhs : ∑ L ∈ 𝒜, (2 * (linePointCount 𝒜 L 4).choose 2 + 6) =
      2 * (∑ L ∈ 𝒜, (linePointCount 𝒜 L 4).choose 2) + 66 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hd]; norm_num
  omega

/-- **Theorem `classy`** (`source.tex:346-352`): none of the `9`
weak-combinatorics tuples in `nonRealizableMLineWeakCombinatorics` is realized by a real projective
line arrangement with at most quadruple intersection points. -/
theorem theorem_classy
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜) :
    weakCombinatorics 𝒜 ∉ nonRealizableMLineWeakCombinatorics := by
  rw [nonRealizableMLineWeakCombinatorics_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro (h | h | h | h | h | h | h | h | h)
  · exact not_realizable_7_6_1_2 h𝒜 h4 h
  · exact not_realizable_9_9_1_4 h𝒜 h4 h
  · exact not_realizable_10_9_0_6 h𝒜 h4 h
  · exact not_realizable_11_10_3_6 h𝒜 h4 h
  · exact not_realizable_11_13_0_7 h𝒜 h
  · exact not_realizable_12_12_0_9 h𝒜 h4 h
  · exact not_realizable_13_15_1_10 h𝒜 h4 h
  · exact not_realizable_15_18_1_14 h𝒜 h4 h
  · exact not_realizable_17_22_0_19 h𝒜 h4 h

end FastNonRealizability

end Papers.arxiv_2504_05872
