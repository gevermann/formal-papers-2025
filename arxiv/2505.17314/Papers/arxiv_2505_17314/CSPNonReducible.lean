module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2505_17314.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 1.2 Non-Reducible Arity Bound and CSP Monomial Coefficient Growth

Proves the Boolean-function structural results supporting Section 1.2 and Section 4.2 of
`arXiv:2505.17314` under standard Lean axioms:

1. **Section 1.2 non-reducible arity bound (`article.tex:179–185`)**:
   - `IsNonReducible`, `section1_examples_nonReducible`,
     `nonReducible_arity_le_four_of_charDeg_le_two`: every non-reducible Boolean function of
     characteristic degree at most `2` has arity at most `4`.
2. **Concrete predicates & multilinear CSP characteristic polynomial**:
   - `nor2`, `or2`, `xor2`, `and3`.
   - `cspCharPoly`, `eval_cspCharPoly`, `isMultilinearIntPoly_cspCharPoly`,
     `cspCharPoly_eq_of_isMultilinearIntPoly`.
3. **Coefficient-growth counterexamples (`article.tex:935–936`)**:
   - `nae3_pair_coeff_unbounded` and `or2_singleton_coeff_unbounded`: duplicate-free `3-NAE` and
     `OR_2` instances whose quadratic and linear coefficients in every multilinear polynomial
     representation grow linearly in `n`.
-/

public section

namespace Papers.arxiv_2505_17314

open Finset PaperLib PaperLib.BooleanFunction

/-! ### 1. Section 1.2 Non-Reducible Boolean Functions and Arity-`≤ 4` Bound -/

/-- A Boolean function `f : (Fin r → Bool) → Bool` is *non-reducible* (`article.tex:179`) if it
depends on every coordinate `i : Fin r`. -/
def IsNonReducible {r : ℕ} (f : (Fin r → Bool) → Bool) : Prop :=
  ∀ i : Fin r, ∃ x : Fin r → Bool, f (Function.update x i (!x i)) ≠ f x

/-- All four Section 1.2 examples (`3-NAE`, `3-AllEqual`, `Sort_4`, `Select_3`;
`article.tex:180–185`) are non-reducible. -/
theorem section1_examples_nonReducible :
    IsNonReducible nae3 ∧ IsNonReducible allEqual3 ∧
    IsNonReducible sort4 ∧ IsNonReducible select3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact ⟨![false, false, false], by decide⟩
    · exact ⟨![false, false, false], by decide⟩
    · exact ⟨![false, false, false], by decide⟩
  · intro i; fin_cases i
    · exact ⟨![false, false, false], by decide⟩
    · exact ⟨![false, false, false], by decide⟩
    · exact ⟨![false, false, false], by decide⟩
  · intro i; fin_cases i
    · exact ⟨![false, false, false, true], by decide⟩
    · exact ⟨![false, false, false, false], by decide⟩
    · exact ⟨![false, false, false, false], by decide⟩
    · exact ⟨![true, false, false, false], by decide⟩
  · intro i; fin_cases i
    · exact ⟨![false, true, false], by decide⟩
    · exact ⟨![true, false, false], by decide⟩
    · exact ⟨![false, false, false], by decide⟩

private lemma sum_ordered_pairs_eq_powersetCard_two {r : ℕ} (S : Finset (Fin r))
    (f : Finset (Fin r) → ℤ) :
    (∑ p ∈ (S ×ˢ S).filter (fun p : Fin r × Fin r ↦ p.1 < p.2), f {p.1, p.2}) =
      ∑ U ∈ S.powersetCard 2, f U := by
  refine Finset.sum_nbij (fun p ↦ ({p.1, p.2} : Finset (Fin r))) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    obtain ⟨hpS, hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpS
    refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (ne_of_lt hlt)⟩
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact h1
    · rwa [Finset.mem_singleton.mp hx']
  · intro p hp q' hq' hEq
    dsimp only at hEq
    have hp_lt := (Finset.mem_filter.mp hp).2
    have hq_lt := (Finset.mem_filter.mp hq').2
    have hp1 : p.1 ∈ ({q'.1, q'.2} : Finset (Fin r)) := hEq ▸ Finset.mem_insert_self _ _
    have hp2 : p.2 ∈ ({q'.1, q'.2} : Finset (Fin r)) :=
      hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hp1 with h1 | h1 <;>
      rcases Finset.mem_insert.mp hp2 with h2 | h2
    · rw [h1, h2] at hp_lt; exact absurd hp_lt (lt_irrefl _)
    · exact Prod.ext h1 (Finset.mem_singleton.mp h2)
    · rw [Finset.mem_singleton.mp h1, h2] at hp_lt
      exact absurd (lt_trans hp_lt hq_lt) (lt_irrefl _)
    · rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2] at hp_lt
      exact absurd hp_lt (lt_irrefl _)
  · intro U hU
    obtain ⟨hUS, hU2⟩ := Finset.mem_powersetCard.mp hU
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hU2
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hUS (Finset.mem_insert_self _ _),
         hUS (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩, hlt⟩, rfl⟩
    · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hUS (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
         hUS (Finset.mem_insert_self _ _)⟩, hgt⟩, Finset.pair_comm y x⟩

private lemma eval_deg2_indicator {r : ℕ} {g : (Fin r → Bool) → Bool}
    (hdeg : charDeg g ≤ 2) (h0 : g (fun _ ↦ false) = false) (S : Finset (Fin r)) :
    boolToInt (g (fun i ↦ decide (i ∈ S))) =
      (∑ i ∈ S, charPolyCoeff g {i}) +
      ∑ p ∈ (S ×ˢ S).filter (fun p : Fin r × Fin r ↦ p.1 < p.2), charPolyCoeff g {p.1, p.2} := by
  have hev : boolToInt (g (fun i ↦ decide (i ∈ S))) =
      ∑ T ∈ S.powerset, charPolyCoeff g T := by
    rw [← eval_charPoly g, charPoly_eq_sum, map_sum]
    rw [← Finset.sum_subset (Finset.subset_univ S.powerset)]
    · refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hsub : T ⊆ S := Finset.mem_powerset.mp hT
      simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
      have hprod : (∏ i ∈ T, boolToInt (decide (i ∈ S))) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by simp [hsub hi]
      rw [hprod, mul_one]
    · intro T _ hnot
      have hnsub : ¬T ⊆ S := fun h ↦ hnot (Finset.mem_powerset.mpr h)
      obtain ⟨i, hiT, hiS⟩ := Finset.not_subset.mp hnsub
      simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
      rw [Finset.prod_eq_zero hiT (by simp [hiS]), mul_zero]
  rw [hev]
  have hfilter : ∑ T ∈ S.powerset, charPolyCoeff g T =
      ∑ T ∈ S.powerset.filter (fun T ↦ T.card ≤ 2), charPolyCoeff g T := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun T hT hnot ↦ ?_
    have hgt : 2 < T.card := by
      by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨hT, Nat.le_of_not_lt hle⟩)
    exact charPolyCoeff_eq_zero_of_lt_card (lt_of_le_of_lt hdeg hgt)
  rw [hfilter]
  have hpart : S.powerset.filter (fun T ↦ T.card ≤ 2) =
      (S.powersetCard 0 ∪ S.powersetCard 1) ∪ S.powersetCard 2 := by
    ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union,
      Finset.mem_powersetCard]
    by_cases hsub : T ⊆ S
    · simp only [hsub, true_and]; omega
    · simp only [hsub, false_and, or_self]
  rw [hpart, Finset.sum_union, Finset.sum_union]
  · have h0_sum : ∑ T ∈ S.powersetCard 0, charPolyCoeff g T = 0 := by
      rw [Finset.powersetCard_zero, Finset.sum_singleton, charPolyCoeff_empty, h0]; rfl
    have h1_sum : ∑ T ∈ S.powersetCard 1, charPolyCoeff g T = ∑ i ∈ S, charPolyCoeff g {i} := by
      rw [Finset.powersetCard_one, Finset.sum_map]; rfl
    rw [h0_sum, zero_add, h1_sum, ← sum_ordered_pairs_eq_powersetCard_two S (charPolyCoeff g)]
  · refine Finset.disjoint_left.mpr fun T h0' h1' ↦ ?_
    have := (Finset.mem_powersetCard.mp h0').2; have := (Finset.mem_powersetCard.mp h1').2; omega
  · refine Finset.disjoint_left.mpr fun T h01 h2 ↦ ?_
    have h2c := (Finset.mem_powersetCard.mp h2).2
    rcases Finset.mem_union.mp h01 with h0' | h1'
    · have := (Finset.mem_powersetCard.mp h0').2; omega
    · have := (Finset.mem_powersetCard.mp h1').2; omega

private lemma pair_ne_pair {α : Type*} [DecidableEq α] {x₁ y₁ x₂ y₂ : α}
    (h1 : ¬(x₁ = x₂ ∧ y₁ = y₂)) (h2 : ¬(x₁ = y₂ ∧ y₁ = x₂)) :
    ({x₁, y₁} : Finset α) ≠ {x₂, y₂} := fun heq ↦ by
  have hx1 : x₁ ∈ ({x₂, y₂} : Finset α) := heq ▸ Finset.mem_insert_self _ _
  have hy1 : y₁ ∈ ({x₂, y₂} : Finset α) :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hx2 : x₂ ∈ ({x₁, y₁} : Finset α) := heq.symm ▸ Finset.mem_insert_self _ _
  have hy2 : y₂ ∈ ({x₁, y₁} : Finset α) :=
    heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hy1 hx2 hy2
  rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl <;> tauto

private lemma deg2_eval3 {r : ℕ} {g : (Fin r → Bool) → Bool}
    (hdeg : charDeg g ≤ 2) (h0 : g (fun _ ↦ false) = false)
    {a b d : Fin r} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    0 ≤ charPolyCoeff g {a} + charPolyCoeff g {b} + charPolyCoeff g {d} +
        charPolyCoeff g {a, b} + charPolyCoeff g {a, d} + charPolyCoeff g {b, d} ∧
    charPolyCoeff g {a} + charPolyCoeff g {b} + charPolyCoeff g {d} +
        charPolyCoeff g {a, b} + charPolyCoeff g {a, d} + charPolyCoeff g {b, d} ≤ 1 := by
  let S : Finset (Fin r) := {a, b, d}
  have hbd' : 0 ≤ (∑ i ∈ S, charPolyCoeff g {i}) +
      ∑ p ∈ (S ×ˢ S).filter (fun p : Fin r × Fin r ↦ p.1 < p.2), charPolyCoeff g {p.1, p.2} ∧
      (∑ i ∈ S, charPolyCoeff g {i}) +
      ∑ p ∈ (S ×ˢ S).filter (fun p : Fin r × Fin r ↦ p.1 < p.2), charPolyCoeff g {p.1, p.2} ≤
        1 := by
    rw [← eval_deg2_indicator hdeg h0 S]
    exact ⟨boolToInt_nonneg _, boolToInt_le_one _⟩
  have hsum1 : ∑ i ∈ S, charPolyCoeff g {i} =
      charPolyCoeff g {a} + charPolyCoeff g {b} + charPolyCoeff g {d} := by
    dsimp only [S]; rw [Finset.sum_insert (by simp [hab, had]), Finset.sum_pair hbd]; ring
  have hpow2 : S.powersetCard 2 = {{a, b}, {a, d}, {b, d}} := by
    ext U; simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton, S]
    constructor
    · rintro ⟨hsub, hcard⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
      have hx := hsub (Finset.mem_insert_self x {y})
      have hy := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Finset.pair_comm _ _)
      · exact absurd rfl hxy
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (Finset.pair_comm _ _))
      · exact Or.inr (Or.inr (Finset.pair_comm _ _))
      · exact absurd rfl hxy
    · rintro (rfl | rfl | rfl)
      · exact ⟨fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
          Finset.card_pair hab⟩
      · exact ⟨fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
          Finset.card_pair had⟩
      · exact ⟨fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
          Finset.card_pair hbd⟩
  have hsum2 : (∑ p ∈ (S ×ˢ S).filter (fun p : Fin r × Fin r ↦ p.1 < p.2),
      charPolyCoeff g {p.1, p.2}) =
      charPolyCoeff g {a, b} + charPolyCoeff g {a, d} + charPolyCoeff g {b, d} := by
    rw [sum_ordered_pairs_eq_powersetCard_two S (charPolyCoeff g), hpow2]
    rw [Finset.sum_insert (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨pair_ne_pair (by tauto) (by tauto), pair_ne_pair (by tauto) (by tauto)⟩),
      Finset.sum_pair (pair_ne_pair (by tauto) (by tauto))]
    ring
  rw [hsum1, hsum2] at hbd'
  exact ⟨by linarith, by linarith⟩

private lemma deg2_eval4 {r : ℕ} {g : (Fin r → Bool) → Bool}
    (hdeg : charDeg g ≤ 2) (h0 : g (fun _ ↦ false) = false)
    {a b d e : Fin r} (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e)
    (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e) :
    0 ≤ charPolyCoeff g {a} + charPolyCoeff g {b} + charPolyCoeff g {d} + charPolyCoeff g {e} +
        charPolyCoeff g {a, b} + charPolyCoeff g {a, d} + charPolyCoeff g {a, e} +
        charPolyCoeff g {b, d} + charPolyCoeff g {b, e} + charPolyCoeff g {d, e} := by
  let S : Finset (Fin r) := {a, b, d, e}
  have hbd' : 0 ≤ (∑ i ∈ S, charPolyCoeff g {i}) +
      ∑ p ∈ (S ×ˢ S).filter (fun p : Fin r × Fin r ↦ p.1 < p.2), charPolyCoeff g {p.1, p.2} := by
    rw [← eval_deg2_indicator hdeg h0 S]; exact boolToInt_nonneg _
  have hsum1 : ∑ i ∈ S, charPolyCoeff g {i} =
      charPolyCoeff g {a} + charPolyCoeff g {b} + charPolyCoeff g {d} + charPolyCoeff g {e} := by
    dsimp only [S]
    rw [Finset.sum_insert (by simp [hab, had, hae]), Finset.sum_insert (by simp [hbd, hbe]),
      Finset.sum_pair hde]; ring
  have hpow2 : S.powersetCard 2 = {{a, b}, {a, d}, {a, e}, {b, d}, {b, e}, {d, e}} := by
    ext U; simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton, S]
    constructor
    · rintro ⟨hsub, hcard⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
      have hx := hsub (Finset.mem_insert_self x {y})
      have hy := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl (Finset.pair_comm _ _)
      · exact absurd rfl hxy
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inl (Finset.pair_comm _ _))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.pair_comm _ _))))
      · exact absurd rfl hxy
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inr (Or.inl (Finset.pair_comm _ _)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.pair_comm _ _)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.pair_comm _ _)))))
      · exact absurd rfl hxy
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
          Finset.card_pair hab⟩
      · exact ⟨fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
          Finset.card_pair had⟩
      · exact ⟨fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
          Finset.card_pair hae⟩
      · exact ⟨fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
          Finset.card_pair hbd⟩
      · exact ⟨fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
          Finset.card_pair hbe⟩
      · exact ⟨fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
          Finset.card_pair hde⟩
  have hsum2 : (∑ p ∈ (S ×ˢ S).filter (fun p : Fin r × Fin r ↦ p.1 < p.2),
      charPolyCoeff g {p.1, p.2}) =
      charPolyCoeff g {a, b} + charPolyCoeff g {a, d} + charPolyCoeff g {a, e} +
      charPolyCoeff g {b, d} + charPolyCoeff g {b, e} + charPolyCoeff g {d, e} := by
    rw [sum_ordered_pairs_eq_powersetCard_two S (charPolyCoeff g), hpow2]
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                              exact ⟨pair_ne_pair (by tauto) (by tauto),
                                pair_ne_pair (by tauto) (by tauto),
                                pair_ne_pair (by tauto) (by tauto),
                                pair_ne_pair (by tauto) (by tauto),
                                pair_ne_pair (by tauto) (by tauto)⟩),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                            exact ⟨pair_ne_pair (by tauto) (by tauto),
                              pair_ne_pair (by tauto) (by tauto),
                              pair_ne_pair (by tauto) (by tauto),
                              pair_ne_pair (by tauto) (by tauto)⟩),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                            exact ⟨pair_ne_pair (by tauto) (by tauto),
                              pair_ne_pair (by tauto) (by tauto),
                              pair_ne_pair (by tauto) (by tauto)⟩),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                            exact ⟨pair_ne_pair (by tauto) (by tauto),
                              pair_ne_pair (by tauto) (by tauto)⟩),
      Finset.sum_pair (pair_ne_pair (by tauto) (by tauto))]
    ring
  rw [hsum1, hsum2] at hbd'
  linarith

private lemma deg2_case_O0 {r : ℕ} {c : Fin r → ℤ} {q : Fin r → Fin r → ℤ} {O Z : Finset (Fin r)}
    (hO0 : O.card = 0) (hZ5 : 5 ≤ Z.card)
    (hcZ : ∀ i ∈ Z, c i = 0) (hOZ_mem : ∀ i : Fin r, i ∈ O ∨ i ∈ Z)
    (hhas_nbr : ∀ z : Fin r, c z = 0 → ∃ j : Fin r, j ≠ z ∧ q z j ≠ 0)
    (hq_ZZ : ∀ u ∈ Z, ∀ v ∈ Z, u ≠ v → 0 ≤ q u v ∧ q u v ≤ 1)
    (hZ_unique_edge : ∀ {u₁ v₁ u₂ v₂ : Fin r}, u₁ ∈ Z → v₁ ∈ Z → u₁ ≠ v₁ → q u₁ v₁ = 1 →
      u₂ ∈ Z → v₂ ∈ Z → u₂ ≠ v₂ → q u₂ v₂ = 1 → ({u₁, v₁} : Finset (Fin r)) = {u₂, v₂}) :
    False := by
  have hmemZ : ∀ x : Fin r, x ∈ Z := fun x ↦
    (hOZ_mem x).elim (fun h ↦ by have := Finset.card_pos.mpr ⟨x, h⟩; omega) id
  obtain ⟨u₁, hu1⟩ := Finset.card_pos.mp (by omega : 0 < Z.card)
  obtain ⟨v₁, hv1_ne, hq1_ne⟩ := hhas_nbr u₁ (hcZ u₁ hu1)
  have hv1 : v₁ ∈ Z := hmemZ v₁
  have hq1 : q u₁ v₁ = 1 := by have := hq_ZZ u₁ hu1 v₁ hv1 hv1_ne.symm; omega
  have hZrem : 0 < ((Z.erase u₁).erase v₁).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv1_ne, hv1⟩),
      Finset.card_erase_of_mem hu1]; omega
  obtain ⟨u₂, hu2_er⟩ := Finset.card_pos.mp hZrem
  have hu2_ne_v1 : u₂ ≠ v₁ := Finset.ne_of_mem_erase hu2_er
  have hu2_er1 := Finset.mem_of_mem_erase hu2_er
  have hu2_ne_u1 : u₂ ≠ u₁ := Finset.ne_of_mem_erase hu2_er1
  have hu2 : u₂ ∈ Z := Finset.mem_of_mem_erase hu2_er1
  obtain ⟨v₂, hv2_ne, hq2_ne⟩ := hhas_nbr u₂ (hcZ u₂ hu2)
  have hv2 : v₂ ∈ Z := hmemZ v₂
  have hq2 : q u₂ v₂ = 1 := by have := hq_ZZ u₂ hu2 v₂ hv2 hv2_ne.symm; omega
  have hEq := hZ_unique_edge hu1 hv1 hv1_ne.symm hq1 hu2 hv2 hv2_ne.symm hq2
  have hmem : u₂ ∈ ({u₁, v₁} : Finset (Fin r)) := hEq ▸ Finset.mem_insert_self u₂ {v₂}
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact hu2_ne_u1 rfl
  · exact hu2_ne_v1 rfl

private lemma deg2_case_O1 {r : ℕ} {c : Fin r → ℤ} {q : Fin r → Fin r → ℤ} {O Z : Finset (Fin r)}
    (hO1 : O.card = 1) (hZ4 : 4 ≤ Z.card)
    (hcZ : ∀ i ∈ Z, c i = 0) (hOZ_mem : ∀ i : Fin r, i ∈ O ∨ i ∈ Z)
    (hq_symm : ∀ i j, q i j = q j i)
    (hhas_nbr : ∀ z : Fin r, c z = 0 → ∃ j : Fin r, j ≠ z ∧ q z j ≠ 0)
    (hq_ZZ : ∀ u ∈ Z, ∀ v ∈ Z, u ≠ v → 0 ≤ q u v ∧ q u v ≤ 1)
    (hq_OZ : ∀ o ∈ O, ∀ z ∈ Z, -1 ≤ q o z ∧ q o z ≤ 0)
    (hZ_unique_edge : ∀ {u₁ v₁ u₂ v₂ : Fin r}, u₁ ∈ Z → v₁ ∈ Z → u₁ ≠ v₁ → q u₁ v₁ = 1 →
      u₂ ∈ Z → v₂ ∈ Z → u₂ ≠ v₂ → q u₂ v₂ = 1 → ({u₁, v₁} : Finset (Fin r)) = {u₂, v₂})
    (hO_two_Z : ∀ {o z₁ z₂ : Fin r}, o ∈ O → z₁ ∈ Z → z₂ ∈ Z → z₁ ≠ z₂ →
      q o z₁ = -1 → q o z₂ = -1 → q z₁ z₂ = 1) :
    False := by
  obtain ⟨o, hO_eq⟩ := Finset.card_eq_one.mp hO1
  have hoO : o ∈ O := hO_eq ▸ Finset.mem_singleton_self o
  by_cases hE : ∃ u ∈ Z, ∃ v ∈ Z, u ≠ v ∧ q u v = 1
  · obtain ⟨u, hu, v, hv, huv, hquv⟩ := hE
    have hZrem : 2 ≤ ((Z.erase u).erase v).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
        Finset.card_erase_of_mem hu]; omega
    obtain ⟨w₁, hw1_er⟩ := Finset.card_pos.mp (by omega : 0 < ((Z.erase u).erase v).card)
    obtain ⟨w₂, hw2_er⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hw1_er]; omega :
        0 < (((Z.erase u).erase v).erase w₁).card)
    have hw12 : w₂ ≠ w₁ := Finset.ne_of_mem_erase hw2_er
    have hw2_er0 := Finset.mem_of_mem_erase hw2_er
    have hw1Z : w₁ ∈ Z := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw1_er)
    have hw2Z : w₂ ∈ Z := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw2_er0)
    have hw_no_Z : ∀ w ∈ (Z.erase u).erase v, ∀ z ∈ Z, z ≠ w → q w z = 0 := fun w hw z hz hne ↦ by
      have hwZ : w ∈ Z := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
      have hb := hq_ZZ w hwZ z hz hne.symm
      by_contra hnz
      have hEq := hZ_unique_edge hu hv huv hquv hwZ hz hne.symm (by omega)
      have hmem : w ∈ ({u, v} : Finset (Fin r)) := hEq ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw) rfl
      · exact Finset.ne_of_mem_erase hw rfl
    have hqo_of : ∀ w ∈ (Z.erase u).erase v, q o w = -1 := fun w hw ↦ by
      have hwZ : w ∈ Z := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
      obtain ⟨j, hj_ne, hqj⟩ := hhas_nbr w (hcZ w hwZ)
      have hjO : j ∈ O := (hOZ_mem j).elim id fun hjZ ↦ absurd (hw_no_Z w hw j hjZ hj_ne) hqj
      have hjo : j = o := Finset.mem_singleton.mp (hO_eq ▸ hjO)
      rw [hjo, hq_symm] at hqj; have := hq_OZ o hoO w hwZ; omega
    have h12 := hO_two_Z hoO hw1Z hw2Z hw12.symm (hqo_of w₁ hw1_er) (hqo_of w₂ hw2_er0)
    have h0 := hw_no_Z w₁ hw1_er w₂ hw2Z hw12
    omega
  · push Not at hE
    obtain ⟨w₁, hw1⟩ := Finset.card_pos.mp (by omega : 0 < Z.card)
    obtain ⟨w₂, hw2_er⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hw1]; omega : 0 < (Z.erase w₁).card)
    have hw2 : w₂ ∈ Z := Finset.mem_of_mem_erase hw2_er
    have hw12 : w₂ ≠ w₁ := Finset.ne_of_mem_erase hw2_er
    have hqo : ∀ w ∈ Z, q o w = -1 := fun w hw ↦ by
      obtain ⟨j, hj_ne, hqj⟩ := hhas_nbr w (hcZ w hw)
      have hjO : j ∈ O := (hOZ_mem j).elim id fun hjZ ↦ by
        have hb := hq_ZZ w hw j hjZ hj_ne.symm
        exact absurd (by omega : q w j = 1) (hE w hw j hjZ hj_ne.symm)
      have hjo : j = o := Finset.mem_singleton.mp (hO_eq ▸ hjO)
      rw [hjo, hq_symm] at hqj; have := hq_OZ o hoO w hw; omega
    exact hE w₁ hw1 w₂ hw2 hw12.symm (hO_two_Z hoO hw1 hw2 hw12.symm (hqo w₁ hw1) (hqo w₂ hw2))

private lemma deg2_case_O2 {r : ℕ} {c : Fin r → ℤ} {q : Fin r → Fin r → ℤ} {O Z : Finset (Fin r)}
    (hO2 : O.card = 2) (hZ3 : 3 ≤ Z.card)
    (hcO : ∀ i ∈ O, c i = 1) (hcZ : ∀ i ∈ Z, c i = 0) (hOZ_mem : ∀ i : Fin r, i ∈ O ∨ i ∈ Z)
    (hq_symm : ∀ i j, q i j = q j i)
    (hev3 : ∀ {a b d : Fin r}, a ≠ b → a ≠ d → b ≠ d →
      0 ≤ c a + c b + c d + q a b + q a d + q b d ∧
      c a + c b + c d + q a b + q a d + q b d ≤ 1)
    (hhas_nbr : ∀ z : Fin r, c z = 0 → ∃ j : Fin r, j ≠ z ∧ q z j ≠ 0)
    (hq_ZZ : ∀ u ∈ Z, ∀ v ∈ Z, u ≠ v → 0 ≤ q u v ∧ q u v ≤ 1)
    (hq_OZ : ∀ o ∈ O, ∀ z ∈ Z, -1 ≤ q o z ∧ q o z ≤ 0)
    (hZ_unique_edge : ∀ {u₁ v₁ u₂ v₂ : Fin r}, u₁ ∈ Z → v₁ ∈ Z → u₁ ≠ v₁ → q u₁ v₁ = 1 →
      u₂ ∈ Z → v₂ ∈ Z → u₂ ≠ v₂ → q u₂ v₂ = 1 → ({u₁, v₁} : Finset (Fin r)) = {u₂, v₂})
    (hO_two_Z : ∀ {o z₁ z₂ : Fin r}, o ∈ O → z₁ ∈ Z → z₂ ∈ Z → z₁ ≠ z₂ →
      q o z₁ = -1 → q o z₂ = -1 → q z₁ z₂ = 1) :
    False := by
  obtain ⟨o₁, o₂, _, hO_eq⟩ := Finset.card_eq_two.mp hO2
  have ho1O : o₁ ∈ O := hO_eq ▸ Finset.mem_insert_self _ _
  have ho2O : o₂ ∈ O := hO_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  by_cases hE : ∃ u ∈ Z, ∃ v ∈ Z, u ≠ v ∧ q u v = 1
  · obtain ⟨u, hu, v, hv, huv, hquv⟩ := hE
    have hZrem : 0 < ((Z.erase u).erase v).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
        Finset.card_erase_of_mem hu]; omega
    obtain ⟨w, hw_er⟩ := Finset.card_pos.mp hZrem
    have hw_ne_v : w ≠ v := Finset.ne_of_mem_erase hw_er
    have hw_ne_u : w ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw_er)
    have hwZ : w ∈ Z := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw_er)
    have hw_no_Z : ∀ z ∈ Z, z ≠ w → q w z = 0 := fun z hz hne ↦ by
      have hb := hq_ZZ w hwZ z hz hne.symm
      by_contra hnz
      have hEq := hZ_unique_edge hu hv huv hquv hwZ hz hne.symm (by omega)
      have hmem : w ∈ ({u, v} : Finset (Fin r)) := hEq ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact hw_ne_u rfl
      · exact hw_ne_v rfl
    obtain ⟨oStar, hoStar_ne, hqo_ne⟩ := hhas_nbr w (hcZ w hwZ)
    have hoStarO : oStar ∈ O :=
      (hOZ_mem oStar).elim id fun hZ' ↦ absurd (hw_no_Z oStar hZ' hoStar_ne) hqo_ne
    have hqow : q oStar w = -1 := by
      rw [hq_symm] at hqo_ne; have := hq_OZ oStar hoStarO w hwZ; omega
    have hqou : q oStar u = 0 := by
      have hb := hq_OZ oStar hoStarO u hu
      by_contra hnz
      have h1 := hO_two_Z hoStarO hwZ hu hw_ne_u hqow (by omega)
      have h0 := hw_no_Z u hu hw_ne_u.symm; omega
    have hqov : q oStar v = 0 := by
      have hb := hq_OZ oStar hoStarO v hv
      by_contra hnz
      have h1 := hO_two_Z hoStarO hwZ hv hw_ne_v hqow (by omega)
      have h0 := hw_no_Z v hv hw_ne_v.symm; omega
    have co := hcO oStar hoStarO; have cu := hcZ u hu; have cv := hcZ v hv
    have hou : oStar ≠ u := fun e ↦ by subst e; omega
    have hov : oStar ≠ v := fun e ↦ by subst e; omega
    have h3 := (hev3 hou hov huv).2
    omega
  · push Not at hE
    have hdeg1 : ∀ o ∈ O, (Z.filter fun z ↦ q o z = -1).card ≤ 1 := fun o ho ↦ by
      refine Finset.card_le_one.mpr fun z₁ hz1 z₂ hz2 ↦ ?_
      by_contra hne
      obtain ⟨h1Z, hq1⟩ := Finset.mem_filter.mp hz1
      obtain ⟨h2Z, hq2⟩ := Finset.mem_filter.mp hz2
      exact hE z₁ h1Z z₂ h2Z hne (hO_two_Z ho h1Z h2Z hne hq1 hq2)
    have hcov : Z ⊆ (Z.filter fun z ↦ q o₁ z = -1) ∪ (Z.filter fun z ↦ q o₂ z = -1) := by
      intro z hz
      obtain ⟨j, hj_ne, hqj⟩ := hhas_nbr z (hcZ z hz)
      have hjO : j ∈ O := (hOZ_mem j).elim id fun hjZ ↦ by
        have hb := hq_ZZ z hz j hjZ hj_ne.symm
        exact absurd (by omega : q z j = 1) (hE z hz j hjZ hj_ne.symm)
      rw [hO_eq] at hjO
      simp only [Finset.mem_union, Finset.mem_filter, hz, true_and]
      rcases Finset.mem_insert.mp hjO with rfl | hj2
      · left; rw [hq_symm] at hqj; have := hq_OZ j ho1O z hz; omega
      · right; rw [Finset.mem_singleton.mp hj2] at hqj
        rw [hq_symm] at hqj; have := hq_OZ o₂ ho2O z hz; omega
    have hcard_le : Z.card ≤ 2 := by
      calc Z.card ≤ ((Z.filter fun z ↦ q o₁ z = -1) ∪ (Z.filter fun z ↦ q o₂ z = -1)).card :=
            Finset.card_le_card hcov
        _ ≤ (Z.filter fun z ↦ q o₁ z = -1).card + (Z.filter fun z ↦ q o₂ z = -1).card :=
            Finset.card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add (hdeg1 o₁ ho1O) (hdeg1 o₂ ho2O)
    omega

private lemma deg2_case_O3 {r : ℕ} {c : Fin r → ℤ} {q : Fin r → Fin r → ℤ} {O Z : Finset (Fin r)}
    (hO3 : O.card = 3) (hZ2 : 2 ≤ Z.card)
    (hcO : ∀ i ∈ O, c i = 1) (hcZ : ∀ i ∈ Z, c i = 0) (hOZ_mem : ∀ i : Fin r, i ∈ O ∨ i ∈ Z)
    (hq_symm : ∀ i j, q i j = q j i)
    (hev3 : ∀ {a b d : Fin r}, a ≠ b → a ≠ d → b ≠ d →
      0 ≤ c a + c b + c d + q a b + q a d + q b d ∧
      c a + c b + c d + q a b + q a d + q b d ≤ 1)
    (hev4 : ∀ {a b d e : Fin r}, a ≠ b → a ≠ d → a ≠ e → b ≠ d → b ≠ e → d ≠ e →
      0 ≤ c a + c b + c d + c e + q a b + q a d + q a e + q b d + q b e + q d e)
    (hhas_nbr : ∀ z : Fin r, c z = 0 → ∃ j : Fin r, j ≠ z ∧ q z j ≠ 0)
    (hq_ZZ : ∀ u ∈ Z, ∀ v ∈ Z, u ≠ v → 0 ≤ q u v ∧ q u v ≤ 1)
    (hq_OZ : ∀ o ∈ O, ∀ z ∈ Z, -1 ≤ q o z ∧ q o z ≤ 0)
    (hO_triple : ∀ {o₁ o₂ o₃ : Fin r}, o₁ ∈ O → o₂ ∈ O → o₃ ∈ O →
      o₁ ≠ o₂ → o₁ ≠ o₃ → o₂ ≠ o₃ → q o₁ o₂ = -1 ∧ q o₁ o₃ = -1 ∧ q o₂ o₃ = -1) :
    False := by
  obtain ⟨o₁, ho1⟩ := Finset.card_pos.mp (by omega : 0 < O.card)
  have hO2' : (O.erase o₁).card = 2 := by rw [Finset.card_erase_of_mem ho1, hO3]
  obtain ⟨o₂, o₃, ho23, hOer⟩ := Finset.card_eq_two.mp hO2'
  have ho2_er : o₂ ∈ O.erase o₁ := hOer ▸ Finset.mem_insert_self _ _
  have ho3_er : o₃ ∈ O.erase o₁ := hOer ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have ho12 : o₁ ≠ o₂ := (Finset.ne_of_mem_erase ho2_er).symm
  have ho13 : o₁ ≠ o₃ := (Finset.ne_of_mem_erase ho3_er).symm
  have ho2 : o₂ ∈ O := Finset.mem_of_mem_erase ho2_er
  have ho3 : o₃ ∈ O := Finset.mem_of_mem_erase ho3_er
  obtain ⟨q12, q13, q23⟩ := hO_triple ho1 ho2 ho3 ho12 ho13 ho23
  have hOZ_zero : ∀ z ∈ Z, q o₁ z = 0 ∧ q o₂ z = 0 ∧ q o₃ z = 0 := fun z hz ↦ by
    have c1 := hcO o₁ ho1; have c2 := hcO o₂ ho2; have c3 := hcO o₃ ho3; have cz := hcZ z hz
    have h1z : o₁ ≠ z := fun e ↦ by subst e; omega
    have h2z : o₂ ≠ z := fun e ↦ by subst e; omega
    have h3z : o₃ ≠ z := fun e ↦ by subst e; omega
    have hb1 := hq_OZ o₁ ho1 z hz; have hb2 := hq_OZ o₂ ho2 z hz; have hb3 := hq_OZ o₃ ho3 z hz
    have h4e := hev4 ho12 ho13 h1z ho23 h2z h3z
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < Z.card)
  obtain ⟨v, hv_ne, hqv_ne⟩ := hhas_nbr u (hcZ u hu)
  have hvZ : v ∈ Z := by
    rcases hOZ_mem v with hvO | hvZ
    · exfalso
      have hv_in : v = o₁ ∨ v = o₂ ∨ v = o₃ := by
        by_cases hv1 : v = o₁
        · exact Or.inl hv1
        · have : v ∈ O.erase o₁ := Finset.mem_erase.mpr ⟨hv1, hvO⟩
          rw [hOer] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          exact Or.inr this
      have h0s := hOZ_zero u hu
      rw [hq_symm] at hqv_ne
      rcases hv_in with rfl | rfl | rfl <;> omega
    · exact hvZ
  have hquv : q u v = 1 := by have := hq_ZZ u hu v hvZ hv_ne.symm; omega
  have c1 := hcO o₁ ho1; have cu := hcZ u hu; have cv := hcZ v hvZ
  have h1u : o₁ ≠ u := fun e ↦ by subst e; omega
  have h1v : o₁ ≠ v := fun e ↦ by subst e; omega
  have h3e := (hev3 h1u h1v hv_ne.symm).2
  have h0u := (hOZ_zero u hu).1; have h0v := (hOZ_zero v hvZ).1
  omega

/-- Section 1.2 arity bound (`article.tex:179`; Nisan–Szegedy / Williams): every non-reducible
Boolean function `f : (Fin r → Bool) → Bool` of characteristic degree at most `2` has arity
`r ≤ 4`. -/
theorem nonReducible_arity_le_four_of_charDeg_le_two {r : ℕ} {f : (Fin r → Bool) → Bool}
    (hdeg : charDeg f ≤ 2) (hnr : IsNonReducible f) : r ≤ 4 := by
  let g : (Fin r → Bool) → Bool := if f (fun _ ↦ false) then fun x ↦ !f x else f
  have hdeg_g : charDeg g ≤ 2 := by
    dsimp only [g]; split_ifs
    · rwa [charDeg_not]
    · exact hdeg
  have h0_g : g (fun _ ↦ false) = false := by
    dsimp only [g]; split_ifs with hf <;> simp [hf]
  have hnr_g : IsNonReducible g := fun i ↦ by
    obtain ⟨x, hx⟩ := hnr i
    refine ⟨x, ?_⟩
    dsimp only [g]; split_ifs
    · simpa using hx
    · exact hx
  let c (i : Fin r) : ℤ := charPolyCoeff g {i}
  let q (i j : Fin r) : ℤ := charPolyCoeff g {i, j}
  have hq_symm : ∀ i j, q i j = q j i := fun i j ↦ by simp [q, Finset.pair_comm]
  have hev_bd : ∀ S : Finset (Fin r),
      0 ≤ (∑ i ∈ S, c i) +
          ∑ p ∈ (S ×ˢ S).filter (fun p : Fin r × Fin r ↦ p.1 < p.2), q p.1 p.2 ∧
      (∑ i ∈ S, c i) +
          ∑ p ∈ (S ×ˢ S).filter (fun p : Fin r × Fin r ↦ p.1 < p.2), q p.1 p.2 ≤ 1 := fun S ↦ by
    rw [← eval_deg2_indicator hdeg_g h0_g S]
    exact ⟨boolToInt_nonneg _, boolToInt_le_one _⟩
  have hev1 : ∀ i : Fin r, 0 ≤ c i ∧ c i ≤ 1 := fun i ↦ by
    have h := hev_bd {i}
    have hf_empty : ((({i} : Finset (Fin r)) ×ˢ ({i} : Finset (Fin r))).filter
        fun p : Fin r × Fin r ↦ p.1 < p.2) = ∅ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro ⟨rfl, rfl⟩
      exact lt_irrefl _
    rw [Finset.sum_singleton, hf_empty, Finset.sum_empty, add_zero] at h
    exact h
  have hev2 : ∀ {i j : Fin r}, i ≠ j → 0 ≤ c i + c j + q i j ∧ c i + c j + q i j ≤ 1 := by
    intro i j hij
    have h := hev_bd {i, j}
    rw [Finset.sum_pair hij, sum_ordered_pairs_eq_powersetCard_two {i, j} (charPolyCoeff g)] at h
    have hp2 : ({i, j} : Finset (Fin r)).powersetCard 2 = {{i, j}} := by
      rw [← Finset.card_pair hij, Finset.powersetCard_self]
    simpa [hp2, q] using h
  have hev3 : ∀ {a b d : Fin r}, a ≠ b → a ≠ d → b ≠ d →
      0 ≤ c a + c b + c d + q a b + q a d + q b d ∧
      c a + c b + c d + q a b + q a d + q b d ≤ 1 :=
    fun hab had hbd ↦ deg2_eval3 hdeg_g h0_g hab had hbd
  have hev4 : ∀ {a b d e : Fin r}, a ≠ b → a ≠ d → a ≠ e → b ≠ d → b ≠ e → d ≠ e →
      0 ≤ c a + c b + c d + c e + q a b + q a d + q a e + q b d + q b e + q d e :=
    fun hab had hae hbd hbe hde ↦ deg2_eval4 hdeg_g h0_g hab had hae hbd hbe hde
  have hhas_nbr : ∀ z : Fin r, c z = 0 → ∃ j : Fin r, j ≠ z ∧ q z j ≠ 0 := by
    intro z hcz
    by_contra hno
    push Not at hno
    obtain ⟨x, hx⟩ := hnr_g z
    apply hx
    have hcoeff_z : ∀ T : Finset (Fin r), z ∈ T → charPolyCoeff g T = 0 := by
      intro T hzT
      rcases lt_trichotomy T.card 2 with hlt | heq | hgt
      · have hc1 : T.card = 1 := by
          have : 0 < T.card := Finset.card_pos.mpr ⟨z, hzT⟩; omega
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
        have hza : z = a := Finset.mem_singleton.mp hzT
        subst hza; exact hcz
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp heq
        rcases Finset.mem_insert.mp hzT with rfl | hz'
        · exact hno b hab.symm
        · have hzb : z = b := Finset.mem_singleton.mp hz'
          subst hzb; rw [Finset.pair_comm]; exact hno a hab
      · exact charPolyCoeff_eq_zero_of_lt_card (lt_of_le_of_lt hdeg_g hgt)
    apply boolToInt_inj
    rw [← eval_charPoly g, ← eval_charPoly g, charPoly_eq_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases hzT : z ∈ T
    · simp [hcoeff_z T hzT]
    · simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (fun (e : i = z) ↦ hzT (e ▸ hi))]
  let O : Finset (Fin r) := Finset.univ.filter fun i ↦ c i = 1
  let Z : Finset (Fin r) := Finset.univ.filter fun i ↦ c i = 0
  have hcO : ∀ i ∈ O, c i = 1 := fun _ hi ↦ (Finset.mem_filter.mp hi).2
  have hcZ : ∀ i ∈ Z, c i = 0 := fun _ hi ↦ (Finset.mem_filter.mp hi).2
  have hOZ_mem : ∀ i : Fin r, i ∈ O ∨ i ∈ Z := fun i ↦ by
    have := hev1 i
    by_cases h1 : c i = 1
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
  have hOZ_sum : O.card + Z.card = r := by
    have hdisj : Disjoint O Z := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      have e1 := hcO i h1; have e2 := hcZ i h2; omega
    have hunion : O ∪ Z = Finset.univ := Finset.eq_univ_of_forall fun i ↦
      Finset.mem_union.mpr (hOZ_mem i)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hq_ZZ : ∀ u ∈ Z, ∀ v ∈ Z, u ≠ v → 0 ≤ q u v ∧ q u v ≤ 1 := fun u hu v hv huv ↦ by
    have cu := hcZ u hu; have cv := hcZ v hv; have h2 := hev2 huv; omega
  have hq_OZ : ∀ o ∈ O, ∀ z ∈ Z, -1 ≤ q o z ∧ q o z ≤ 0 := fun o ho z hz ↦ by
    have co := hcO o ho; have cz := hcZ z hz
    have h2 := hev2 (show o ≠ z by intro e; subst e; omega); omega
  have hq_OO : ∀ o₁ ∈ O, ∀ o₂ ∈ O, o₁ ≠ o₂ → -2 ≤ q o₁ o₂ ∧ q o₁ o₂ ≤ -1 :=
    fun o₁ h1 o₂ h2 hne ↦ by
      have c1 := hcO o₁ h1; have c2 := hcO o₂ h2; have h2' := hev2 hne; omega
  have hZ_unique_edge : ∀ {u₁ v₁ u₂ v₂ : Fin r}, u₁ ∈ Z → v₁ ∈ Z → u₁ ≠ v₁ → q u₁ v₁ = 1 →
      u₂ ∈ Z → v₂ ∈ Z → u₂ ≠ v₂ → q u₂ v₂ = 1 →
      ({u₁, v₁} : Finset (Fin r)) = {u₂, v₂} := by
    intro u₁ v₁ u₂ v₂ hu1 hv1 h1 hq1 hu2 hv2 h2 hq2
    by_contra hne_pair
    have hb := (hev_bd Z).2
    have hZ0 : ∑ i ∈ Z, c i = 0 := Finset.sum_eq_zero fun i hi ↦ hcZ i hi
    rw [hZ0, zero_add] at hb
    let P := (Z ×ˢ Z).filter (fun p : Fin r × Fin r ↦ p.1 < p.2)
    let p₁ : Fin r × Fin r := if u₁ < v₁ then (u₁, v₁) else (v₁, u₁)
    let p₂ : Fin r × Fin r := if u₂ < v₂ then (u₂, v₂) else (v₂, u₂)
    have hp1_mem : p₁ ∈ P := by
      dsimp only [p₁, P]; split_ifs with hlt
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu1, hv1⟩, hlt⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv1, hu1⟩,
          lt_of_le_of_ne (not_lt.mp hlt) h1.symm⟩
    have hp2_mem : p₂ ∈ P := by
      dsimp only [p₂, P]; split_ifs with hlt
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu2, hv2⟩, hlt⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv2, hu2⟩,
          lt_of_le_of_ne (not_lt.mp hlt) h2.symm⟩
    have hp1_ne_p2 : p₁ ≠ p₂ := fun e ↦ hne_pair <| by
      dsimp only [p₁, p₂] at e; split_ifs at e <;> rcases Prod.mk.inj e with ⟨rfl, rfl⟩
      · rfl
      · exact Finset.pair_comm _ _
      · exact Finset.pair_comm _ _
      · rfl
    have hqp1 : q p₁.1 p₁.2 = 1 := by
      dsimp only [p₁]; split_ifs
      · exact hq1
      · rw [hq_symm]; exact hq1
    have hqp2 : q p₂.1 p₂.2 = 1 := by
      dsimp only [p₂]; split_ifs
      · exact hq2
      · rw [hq_symm]; exact hq2
    have hsub : ({p₁, p₂} : Finset (Fin r × Fin r)) ⊆ P := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hp1_mem
      · rwa [Finset.mem_singleton.mp hx']
    have hge2 : 2 ≤ ∑ p ∈ P, q p.1 p.2 := by
      calc (2 : ℤ) = q p₁.1 p₁.2 + q p₂.1 p₂.2 := by rw [hqp1, hqp2]; rfl
        _ = ∑ p ∈ ({p₁, p₂} : Finset (Fin r × Fin r)), q p.1 p.2 :=
            (Finset.sum_pair (f := fun p : Fin r × Fin r ↦ q p.1 p.2) hp1_ne_p2).symm
        _ ≤ ∑ p ∈ P, q p.1 p.2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ by
            obtain ⟨hpZ, hlt⟩ := Finset.mem_filter.mp hp
            obtain ⟨h1', h2'⟩ := Finset.mem_product.mp hpZ
            exact (hq_ZZ p.1 h1' p.2 h2' (ne_of_lt hlt)).1
    dsimp only [P] at hge2
    omega
  have hO_two_Z : ∀ {o z₁ z₂ : Fin r}, o ∈ O → z₁ ∈ Z → z₂ ∈ Z → z₁ ≠ z₂ →
      q o z₁ = -1 → q o z₂ = -1 → q z₁ z₂ = 1 := by
    intro o z₁ z₂ ho hz1 hz2 h12 hq1 hq2
    have co := hcO o ho; have cz1 := hcZ z₁ hz1; have cz2 := hcZ z₂ hz2
    have ho1 : o ≠ z₁ := fun e ↦ by subst e; omega
    have ho2 : o ≠ z₂ := fun e ↦ by subst e; omega
    have h3 := (hev3 ho1 ho2 h12).1
    have hzz := hq_ZZ z₁ hz1 z₂ hz2 h12
    omega
  have hO_triple : ∀ {o₁ o₂ o₃ : Fin r}, o₁ ∈ O → o₂ ∈ O → o₃ ∈ O →
      o₁ ≠ o₂ → o₁ ≠ o₃ → o₂ ≠ o₃ → q o₁ o₂ = -1 ∧ q o₁ o₃ = -1 ∧ q o₂ o₃ = -1 := by
    intro o₁ o₂ o₃ h1 h2 h3 h12 h13 h23
    have c1 := hcO o₁ h1; have c2 := hcO o₂ h2; have c3 := hcO o₃ h3
    have hb12 := hq_OO o₁ h1 o₂ h2 h12
    have hb13 := hq_OO o₁ h1 o₃ h3 h13
    have hb23 := hq_OO o₂ h2 o₃ h3 h23
    have h3e := (hev3 h12 h13 h23).1
    omega
  have hO_le3 : O.card ≤ 3 := by
    by_contra hgt
    obtain ⟨T, hTO, hT4⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ O.card)
    obtain ⟨a, haT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    let T1 := T.erase a
    have hT1 : T1.card = 3 := by rw [Finset.card_erase_of_mem haT, hT4]
    obtain ⟨b, hb1⟩ := Finset.card_pos.mp (by omega : 0 < T1.card)
    let T2 := T1.erase b
    have hT2 : T2.card = 2 := by rw [Finset.card_erase_of_mem hb1, hT1]
    obtain ⟨d, e, hde, hT2_eq⟩ := Finset.card_eq_two.mp hT2
    have hd2 : d ∈ T2 := hT2_eq ▸ Finset.mem_insert_self d {e}
    have he2 : e ∈ T2 := hT2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e)
    have haO : a ∈ O := hTO haT
    have hbO : b ∈ O := hTO (Finset.mem_of_mem_erase hb1)
    have hdO : d ∈ O := hTO (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd2))
    have heO : e ∈ O := hTO (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he2))
    have hab : a ≠ b := (Finset.ne_of_mem_erase hb1).symm
    have had : a ≠ d := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd2)).symm
    have hae : a ≠ e := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase he2)).symm
    have hbd : b ≠ d := (Finset.ne_of_mem_erase hd2).symm
    have hbe : b ≠ e := (Finset.ne_of_mem_erase he2).symm
    obtain ⟨qab, qad, qbd⟩ := hO_triple haO hbO hdO hab had hbd
    obtain ⟨_, qae, qbe⟩ := hO_triple haO hbO heO hab hae hbe
    obtain ⟨_, _, qde⟩ := hO_triple haO hdO heO had hae hde
    have ca := hcO a haO; have cb := hcO b hbO; have cd := hcO d hdO; have ce := hcO e heO
    have h4e := hev4 hab had hae hbd hbe hde
    omega
  by_contra hr5
  have hcases : O.card = 0 ∨ O.card = 1 ∨ O.card = 2 ∨ O.card = 3 := by omega
  rcases hcases with hO0 | hO1 | hO2 | hO3
  · exact deg2_case_O0 hO0 (by omega) hcZ hOZ_mem hhas_nbr hq_ZZ hZ_unique_edge
  · exact deg2_case_O1 hO1 (by omega) hcZ hOZ_mem hq_symm hhas_nbr hq_ZZ hq_OZ
      hZ_unique_edge hO_two_Z
  · exact deg2_case_O2 hO2 (by omega) hcO hcZ hOZ_mem hq_symm hev3 hhas_nbr hq_ZZ hq_OZ
      hZ_unique_edge hO_two_Z
  · exact deg2_case_O3 hO3 (by omega) hcO hcZ hOZ_mem hq_symm hev3 hev4 hhas_nbr hq_ZZ hq_OZ
      hO_triple

/-! ### 2. Concrete Predicates, Multilinear CSP Characteristic Polynomial, and Coefficient Growth -/

/-- Binary `NOR_2(x_0, x_1) = !(x_0 || x_1)` predicate (degree `2`, arity `2`). -/
@[expose] def nor2 (x : Fin 2 → Bool) : Bool :=
  !(x 0 || x 1)

/-- Boolean formula for `nor2 x`. -/
theorem nor2_eq (x : Fin 2 → Bool) : nor2 x = !(x 0 || x 1) := rfl

/-- Binary `OR_2(x_0, x_1) = x_0 || x_1` predicate (degree `2`, arity `2`). -/
@[expose] def or2 (x : Fin 2 → Bool) : Bool :=
  x 0 || x 1

/-- Binary `XOR_2(x_0, x_1) = x_0 ^^ x_1` predicate (degree `2`, arity `2`, `MaxCut(k)`). -/
@[expose] def xor2 (x : Fin 2 → Bool) : Bool :=
  x 0 ^^ x 1

/-- Ternary `AND_3(x_0, x_1, x_2) = x_0 && x_1 && x_2` predicate (degree `3`, arity `3`). -/
@[expose] def and3 (x : Fin 3 → Bool) : Bool :=
  x 0 && x 1 && x 2

/-- Multilinear characteristic polynomial `P_Φ^{\mathrm{ml}}` of a CSP instance `Φ`, obtained by
summing the multilinear characteristic polynomial of each constraint `a ↦ φ_c(a ∘ c.vars)`. -/
@[expose] noncomputable def cspCharPoly {F : ConstraintFamily} (Φ : CSPInstance F) :
    MvPolynomial (Fin Φ.n) ℤ :=
  (Φ.constraints.map fun c ↦
    charPoly (fun a : Fin Φ.n → Bool ↦ (F[c.predIdx]).pred (a ∘ c.vars))).sum

/-- Sum expansion of `cspCharPoly Φ`. -/
theorem cspCharPoly_eq {F : ConstraintFamily} (Φ : CSPInstance F) :
    cspCharPoly Φ =
      (Φ.constraints.map fun c ↦
        charPoly (fun a : Fin Φ.n → Bool ↦ (F[c.predIdx]).pred (a ∘ c.vars))).sum := rfl

/-- `cspCharPoly Φ` evaluates to `(Φ.eval a : ℤ)` on every Boolean assignment `a`. -/
theorem eval_cspCharPoly {F : ConstraintFamily} (Φ : CSPInstance F) (a : Fin Φ.n → Bool) :
    MvPolynomial.eval (fun u ↦ boolToInt (a u)) (cspCharPoly Φ) = (Φ.eval a : ℤ) := by
  rw [cspCharPoly, map_list_sum, List.map_map, CSPInstance.eval_cast_eq_sum]
  refine congrArg List.sum (List.map_congr_left fun c _ ↦ ?_)
  exact eval_charPoly (fun x : Fin Φ.n → Bool ↦ (F[c.predIdx]).pred (x ∘ c.vars)) a

private lemma coeff_list_sum_int {σ : Type*} (l : List (MvPolynomial σ ℤ)) (m : σ →₀ ℕ) :
    l.sum.coeff m = (l.map fun p ↦ p.coeff m).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

/-- `cspCharPoly Φ` is a multilinear integer polynomial. -/
theorem isMultilinearIntPoly_cspCharPoly {F : ConstraintFamily} (Φ : CSPInstance F) :
    IsMultilinearIntPoly (cspCharPoly Φ) := by
  dsimp only [cspCharPoly]
  have hlist : ∀ l : List (MvPolynomial (Fin Φ.n) ℤ),
      (∀ p ∈ l, IsMultilinearIntPoly p) → IsMultilinearIntPoly l.sum := by
    intro l hl
    induction l with
    | nil => exact IsMultilinearIntPoly.zero
    | cons hd tl ih =>
      rw [List.sum_cons]
      exact (hl hd List.mem_cons_self).add (ih fun p hp ↦ hl p (List.mem_cons_of_mem hd hp))
  refine hlist _ fun p hp ↦ ?_
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
  exact isMultilinearIntPoly_charPoly _

/-- `cspCharPoly Φ` is the unique multilinear integer polynomial agreeing with `Φ.eval` (and hence
with `Φ.poly`) on all Boolean assignments `{0, 1}^{Φ.n}`. -/
theorem cspCharPoly_eq_of_isMultilinearIntPoly {F : ConstraintFamily} (Φ : CSPInstance F)
    {P : MvPolynomial (Fin Φ.n) ℤ} (hml : IsMultilinearIntPoly P)
    (heval : ∀ a : Fin Φ.n → Bool,
      MvPolynomial.eval (fun u ↦ boolToInt (a u)) P = (Φ.eval a : ℤ)) :
    P = cspCharPoly Φ :=
  eq_of_isMultilinearIntPoly_of_eval_eq hml (isMultilinearIntPoly_cspCharPoly Φ) fun a ↦ by
    rw [heval a, eval_cspCharPoly Φ a]

/-- Monomial-coefficient growth witness for `3-NAE` (`article.tex:935–936`): for every `n ≥ 2`, on
the duplicate-free `3-NAE` instance containing all `n - 2` constraints `nae3(0, 1, w)` (`w ≥ 2`),
every multilinear integer polynomial `P` representing `Φ.eval` on `{0, 1}^n` (in particular
`cspCharPoly Φ`) has coefficient `-(n - 2 : ℤ)` on `X 0 * X 1` (growing linearly in `n`, not
bounded by a function of `|F|, k, h` alone). -/
theorem nae3_pair_coeff_unbounded (n : ℕ) (hn : 2 ≤ n) :
    let F : ConstraintFamily := [ConstraintPred.mk 3 nae3]
    let u0 : Fin n := ⟨0, by omega⟩
    let u1 : Fin n := ⟨1, by omega⟩
    let cs : List (CSPConstraint F n) :=
      ((List.finRange n).filter fun w ↦ decide (2 ≤ w.val)).map fun w ↦
        { predIdx := ⟨0, by decide⟩, vars := ![u0, u1, w] }
    let Φ : CSPInstance F := ⟨n, cs⟩
    Φ.constraints.Nodup ∧
    (∀ P : MvPolynomial (Fin n) ℤ, IsMultilinearIntPoly P →
      (∀ a : Fin n → Bool, MvPolynomial.eval (fun u ↦ boolToInt (a u)) P = (Φ.eval a : ℤ)) →
      P.coeff (Finsupp.indicator ({u0, u1} : Finset (Fin n)) (fun _ _ ↦ 1)) =
        -((n - 2 : ℕ) : ℤ)) := by
  intro F u0 u1 cs Φ
  have hu01 : u0 ≠ u1 := by simp [u0, u1, Fin.ext_iff]
  have hnd : cs.Nodup := by
    refine ((List.nodup_finRange n).filter _).map fun w₁ w₂ hEq ↦ ?_
    have hsig := congrArg (fun c : CSPConstraint F n ↦ (⟨c.predIdx, c.vars⟩ :
      Σ idx : Fin F.length, Fin (F[idx]).arity → Fin n)) hEq
    have hv : (![u0, u1, w₁] : Fin 3 → Fin n) = ![u0, u1, w₂] :=
      eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
    exact congrFun hv 2
  have hlen : ((List.finRange n).filter fun w ↦ decide (2 ≤ w.val)).length = n - 2 := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    have hset : ((List.finRange n).filter fun w ↦ decide (2 ≤ w.val)).toFinset =
        (Finset.univ.erase u0).erase u1 := by
      ext ⟨v, hv⟩
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        Finset.mem_erase, Finset.mem_univ, and_true, u0, u1, ne_eq, Fin.ext_iff]
      omega
    rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu01.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  refine ⟨hnd, fun P hml hev ↦ ?_⟩
  rw [cspCharPoly_eq_of_isMultilinearIntPoly Φ hml hev]
  let m01 : Fin n →₀ ℕ := Finsupp.indicator ({u0, u1} : Finset (Fin n)) (fun _ _ ↦ 1)
  have hper : ∀ w : Fin n, 2 ≤ w.val →
      (charPoly (fun a : Fin n → Bool ↦ nae3 (a ∘ ![u0, u1, w]))).coeff m01 = -1 := by
    intro w hw
    have hu0w : u0 ≠ w := by simp [u0, Fin.ext_iff]; omega
    have hu1w : u1 ≠ w := by simp [u1, Fin.ext_iff]; omega
    rw [charPoly_comp_eq, MvPolynomial.coeff_sum]
    have hcoeff : ∀ S : Finset (Fin 3),
        (MvPolynomial.C (charPolyCoeff nae3 S) *
          ∏ j ∈ S.image (![u0, u1, w] : Fin 3 → Fin n), MvPolynomial.X j).coeff m01 =
        if S.image (![u0, u1, w] : Fin 3 → Fin n) = {u0, u1} then charPolyCoeff nae3 S else 0 := by
      intro S
      rw [prod_X_eq_monomial_indicator, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial]
      have hiff : Finsupp.indicator (S.image (![u0, u1, w] : Fin 3 → Fin n)) (fun _ _ ↦ 1) = m01 ↔
          S.image (![u0, u1, w] : Fin 3 → Fin n) = {u0, u1} := by
        constructor
        · intro h; ext x
          have hx := DFunLike.congr_fun h x
          simp only [m01, Finsupp.indicator_apply] at hx
          split_ifs at hx <;> tauto
        · intro h; rw [h]
      exact if_congr hiff rfl rfl
    simp_rw [hcoeff]
    have huniq : ∀ S : Finset (Fin 3),
        S.image (![u0, u1, w] : Fin 3 → Fin n) = {u0, u1} ↔ S = {0, 1} := by
      intro S; constructor
      · intro h
        ext i; fin_cases i
        · refine iff_of_true ?_ (by decide)
          have : u0 ∈ S.image (![u0, u1, w] : Fin 3 → Fin n) := h ▸ Finset.mem_insert_self _ _
          obtain ⟨j, hj, hjEq⟩ := Finset.mem_image.mp this
          fin_cases j
          · exact hj
          · exact absurd hjEq.symm hu01
          · exact absurd hjEq.symm hu0w
        · refine iff_of_true ?_ (by decide)
          have : u1 ∈ S.image (![u0, u1, w] : Fin 3 → Fin n) :=
            h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          obtain ⟨j, hj, hjEq⟩ := Finset.mem_image.mp this
          fin_cases j
          · exact absurd hjEq hu01
          · exact hj
          · exact absurd hjEq.symm hu1w
        · refine iff_of_false (fun h2 ↦ ?_) (by decide)
          have : w ∈ ({u0, u1} : Finset (Fin n)) :=
            h ▸ Finset.mem_image.mpr ⟨2, h2, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h' | h'
          · exact hu0w h'.symm
          · exact hu1w h'.symm
      · rintro rfl; ext x; simp
    simp_rw [huniq]
    rw [Finset.sum_ite_eq' Finset.univ ({0, 1} : Finset (Fin 3))]
    simp only [Finset.mem_univ, ↓reduceIte]
    decide
  dsimp only [cspCharPoly, Φ, cs]
  rw [List.map_map, coeff_list_sum_int, List.map_map]
  have hmap : (((List.finRange n).filter fun w ↦ decide (2 ≤ w.val)).map fun w ↦
      (charPoly (fun a : Fin n → Bool ↦ nae3 (a ∘ ![u0, u1, w]))).coeff m01) =
      List.replicate ((List.finRange n).filter fun w ↦ decide (2 ≤ w.val)).length (-1 : ℤ) := by
    refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
    simp only [List.getElem_map, List.getElem_replicate]
    have hmem : ((List.finRange n).filter fun w ↦ decide (2 ≤ w.val))[i]'(by simpa using hi1) ∈
        (List.finRange n).filter fun w ↦ decide (2 ≤ w.val) := List.getElem_mem _
    exact hper _ (of_decide_eq_true (List.mem_filter.mp hmem).2)
  change ((((List.finRange n).filter fun w ↦ decide (2 ≤ w.val)).map fun w ↦
      (charPoly (fun a : Fin n → Bool ↦ nae3 (a ∘ ![u0, u1, w]))).coeff m01)).sum = _
  rw [hmap, List.sum_replicate, hlen, nsmul_eq_mul]; ring

/-- Linear-monomial coefficient growth witness for binary `OR_2` (`article.tex:935–936`): for every
`n ≥ 1`, on the duplicate-free `OR_2` instance containing all `n - 1` constraints `or2(0, w)`
(`w ≥ 1`), every multilinear integer polynomial `P` representing `Φ.eval` on `{0, 1}^n` (in
particular `cspCharPoly Φ`) has coefficient `(n - 1 : ℤ)` on `X 0`. -/
theorem or2_singleton_coeff_unbounded (n : ℕ) (hn : 1 ≤ n) :
    let F : ConstraintFamily := [ConstraintPred.mk 2 or2]
    let u0 : Fin n := ⟨0, by omega⟩
    let cs : List (CSPConstraint F n) :=
      ((List.finRange n).filter fun w ↦ decide (1 ≤ w.val)).map fun w ↦
        { predIdx := ⟨0, by decide⟩, vars := ![u0, w] }
    let Φ : CSPInstance F := ⟨n, cs⟩
    Φ.constraints.Nodup ∧
    (∀ P : MvPolynomial (Fin n) ℤ, IsMultilinearIntPoly P →
      (∀ a : Fin n → Bool, MvPolynomial.eval (fun u ↦ boolToInt (a u)) P = (Φ.eval a : ℤ)) →
      P.coeff (Finsupp.indicator ({u0} : Finset (Fin n)) (fun _ _ ↦ 1)) = ((n - 1 : ℕ) : ℤ)) := by
  intro F u0 cs Φ
  have hnd : cs.Nodup := by
    refine ((List.nodup_finRange n).filter _).map fun w₁ w₂ hEq ↦ ?_
    have hsig := congrArg (fun c : CSPConstraint F n ↦ (⟨c.predIdx, c.vars⟩ :
      Σ idx : Fin F.length, Fin (F[idx]).arity → Fin n)) hEq
    have hv : (![u0, w₁] : Fin 2 → Fin n) = ![u0, w₂] :=
      eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
    exact congrFun hv 1
  have hlen : ((List.finRange n).filter fun w ↦ decide (1 ≤ w.val)).length = n - 1 := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    have hset : ((List.finRange n).filter fun w ↦ decide (1 ≤ w.val)).toFinset =
        Finset.univ.erase u0 := by
      ext ⟨v, hv⟩
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        Finset.mem_erase, Finset.mem_univ, and_true, u0, ne_eq, Fin.ext_iff]; omega
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  refine ⟨hnd, fun P hml hev ↦ ?_⟩
  rw [cspCharPoly_eq_of_isMultilinearIntPoly Φ hml hev]
  let m0 : Fin n →₀ ℕ := Finsupp.indicator ({u0} : Finset (Fin n)) (fun _ _ ↦ 1)
  have hper : ∀ w : Fin n, 1 ≤ w.val →
      (charPoly (fun a : Fin n → Bool ↦ or2 (a ∘ ![u0, w]))).coeff m0 = 1 := by
    intro w hw
    have hu0w : u0 ≠ w := by simp [u0, Fin.ext_iff]; omega
    rw [charPoly_comp_eq, MvPolynomial.coeff_sum]
    have hcoeff : ∀ S : Finset (Fin 2),
        (MvPolynomial.C (charPolyCoeff or2 S) *
          ∏ j ∈ S.image (![u0, w] : Fin 2 → Fin n), MvPolynomial.X j).coeff m0 =
        if S.image (![u0, w] : Fin 2 → Fin n) = {u0} then charPolyCoeff or2 S else 0 := by
      intro S
      rw [prod_X_eq_monomial_indicator, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial]
      have hiff : Finsupp.indicator (S.image (![u0, w] : Fin 2 → Fin n)) (fun _ _ ↦ 1) = m0 ↔
          S.image (![u0, w] : Fin 2 → Fin n) = {u0} := by
        constructor
        · intro h; ext x; have hx := DFunLike.congr_fun h x
          simp only [m0, Finsupp.indicator_apply] at hx; split_ifs at hx <;> tauto
        · intro h; rw [h]
      exact if_congr hiff rfl rfl
    simp_rw [hcoeff]
    have huniq : ∀ S : Finset (Fin 2),
        S.image (![u0, w] : Fin 2 → Fin n) = {u0} ↔ S = {0} := by
      intro S; constructor
      · intro h; ext i; fin_cases i
        · refine iff_of_true ?_ (by decide)
          have : u0 ∈ S.image (![u0, w] : Fin 2 → Fin n) := h ▸ Finset.mem_singleton_self _
          obtain ⟨j, hj, hjEq⟩ := Finset.mem_image.mp this
          fin_cases j
          · exact hj
          · exact absurd hjEq.symm hu0w
        · refine iff_of_false (fun h1 ↦ ?_) (by decide)
          have : w ∈ ({u0} : Finset (Fin n)) := h ▸ Finset.mem_image.mpr ⟨1, h1, rfl⟩
          exact hu0w (Finset.mem_singleton.mp this).symm
      · rintro rfl; ext x; simp
    simp_rw [huniq]
    rw [Finset.sum_ite_eq' Finset.univ ({0} : Finset (Fin 2))]
    simp only [Finset.mem_univ, ↓reduceIte]
    decide
  dsimp only [cspCharPoly, Φ, cs]
  rw [List.map_map, coeff_list_sum_int, List.map_map]
  have hmap : (((List.finRange n).filter fun w ↦ decide (1 ≤ w.val)).map fun w ↦
      (charPoly (fun a : Fin n → Bool ↦ or2 (a ∘ ![u0, w]))).coeff m0) =
      List.replicate ((List.finRange n).filter fun w ↦ decide (1 ≤ w.val)).length (1 : ℤ) := by
    refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
    simp only [List.getElem_map, List.getElem_replicate]
    have hmem : ((List.finRange n).filter fun w ↦ decide (1 ≤ w.val))[i]'(by simpa using hi1) ∈
        (List.finRange n).filter fun w ↦ decide (1 ≤ w.val) := List.getElem_mem _
    exact hper _ (of_decide_eq_true (List.mem_filter.mp hmem).2)
  change ((((List.finRange n).filter fun w ↦ decide (1 ≤ w.val)).map fun w ↦
      (charPoly (fun a : Fin n → Bool ↦ or2 (a ∘ ![u0, w]))).coeff m0)).sum = _
  rw [hmap, List.sum_replicate, hlen, nsmul_eq_mul, mul_one]

end Papers.arxiv_2505_17314

end
