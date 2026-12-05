module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yorick Herrmann, Connor Hill, Merlin
   Phillips, Daniel Flores, Steven J. Miller, Steven Senger, "Constructions of Sequences of
   Alternating Sum and Difference Dominated Sets", arXiv:2509.00792,
   https://arxiv.org/abs/2509.00792. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00792.Basic

import Mathlib.Tactic.Ring

/-!
# Alternating Sum and Difference Dominated Sets: Non-Filling-In Method

This module formalizes Section 3 (`Non-Filling in Method`) of Herrmann, Hill, Phillips, Flores,
Miller, and Senger, *"Constructions of Sequences of Alternating Sum and Difference Dominated Sets"*
(`arXiv:2509.00792`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_00792.IsNonFillingIn`: the non-filling-in property on `A : ℕ → Finset ℤ`.
* `Papers.arxiv_2509_00792.upperSlice`: the upper slice `A.filter (fun a ↦ x ≤ a)` (`A^{≥ x}`).
* `Papers.arxiv_2509_00792.nfiA0`, `Papers.arxiv_2509_00792.nfiOdd`,
  `Papers.arxiv_2509_00792.nfiEven`, `Papers.arxiv_2509_00792.nfiSeq`: explicit alternating
  non-filling-in sequence with cardinality `+ 4` and diameter `+ 8` between consecutive MSTD terms.
* `Papers.arxiv_2509_00792.nfiGenOdd`, `Papers.arxiv_2509_00792.nfi_method2_theorem`,
  `Papers.arxiv_2509_00792.exists_suitable_m_nfi`,
  `Papers.arxiv_2509_00792.nfi_mdts_interpolation`: general non-filling-in construction and
  MDTS interpolation theorem.
* `Papers.arxiv_2509_00792.nfi_generalized_theorem`,
  `Papers.arxiv_2509_00792.slowNfiSeq`: generalized missing-sum condition and slowest-growing
  alternating sequence (`n = 7`, `m = 8`).

## Source correspondence

Corresponds to Section 3 (`Non-Filling in Method`, including Table 3.1, Theorem 3.1 /
`\label{NFIMethod2Theorem}`, and Remark 3.2) of `ConstructionsOfAlternatingSequences.tex`
(`arXiv:2509.00792`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Papers.arxiv_2509_00792

/-! ### Non-Filling-In Property, Upper Slices, and Growth Helpers -/

/-- A sequence `A : ℕ → Finset ℤ` satisfies the *non-filling-in* property if for all
`1 ≤ k < m`, any integer `x` between elements of `A k` (`min (A k) ≤ x ≤ max (A k)`) that is
absent from `A k` remains absent from `A m`. -/
def IsNonFillingIn (A : ℕ → Finset ℤ) : Prop :=
  ∀ k m : ℕ, 1 ≤ k → k < m → ∀ x : ℤ,
    (∃ a ∈ A k, a ≤ x) → (∃ b ∈ A k, x ≤ b) → x ∉ A k → x ∉ A m

/-- Definitional equality unfolding `IsNonFillingIn`. -/
theorem isNonFillingIn_def (A : ℕ → Finset ℤ) :
    IsNonFillingIn A = (∀ k m : ℕ, 1 ≤ k → k < m → ∀ x : ℤ,
      (∃ a ∈ A k, a ≤ x) → (∃ b ∈ A k, x ≤ b) → x ∉ A k → x ∉ A m) := rfl

/-- Logical characterization of `IsNonFillingIn`. -/
theorem isNonFillingIn_iff {A : ℕ → Finset ℤ} :
    IsNonFillingIn A ↔ ∀ k m : ℕ, 1 ≤ k → k < m → ∀ x : ℤ,
      (∃ a ∈ A k, a ≤ x) → (∃ b ∈ A k, x ≤ b) → x ∉ A k → x ∉ A m := Iff.rfl

/-- Interval formulation of `IsNonFillingIn` in terms of `min'` and `max'`. -/
theorem isNonFillingIn_iff_Icc {A : ℕ → Finset ℤ} :
    IsNonFillingIn A ↔ ∀ k m : ℕ, 1 ≤ k → k < m → ∀ (h : (A k).Nonempty) (x : ℤ),
      x ∈ Icc ((A k).min' h) ((A k).max' h) → x ∉ A k → x ∉ A m := by
  rw [isNonFillingIn_iff]; constructor
  · intro hNFI k m hk hkm h x hx hxk; rw [mem_Icc] at hx
    exact hNFI k m hk hkm x ⟨(A k).min' h, min'_mem (A k) h, hx.1⟩
      ⟨(A k).max' h, max'_mem (A k) h, hx.2⟩ hxk
  · intro hIcc k m hk hkm x ⟨a, ha, hax⟩ ⟨b, hb, hxb⟩ hxk
    exact hIcc k m hk hkm ⟨a, ha⟩ x
      (mem_Icc.mpr ⟨le_trans (min'_le (A k) a ha) hax, le_trans hxb (le_max' (A k) b hb)⟩) hxk

/-- Any monotone sequence (`k ≥ 1`) where each newly added element strictly exceeds all elements
of the preceding set satisfies `IsNonFillingIn`. -/
theorem isNonFillingIn_of_step_strict_above {A : ℕ → Finset ℤ}
    (hmono : ∀ i : ℕ, 1 ≤ i → A i ⊆ A (i + 1))
    (habove : ∀ i : ℕ, 1 ≤ i → ∀ y ∈ A (i + 1), y ∉ A i → ∀ b ∈ A i, b < y) :
    IsNonFillingIn A := by
  intro k m hk hkm x _ ⟨b, hb, _⟩ hxk hxm
  have hsub : ∀ j : ℕ, k ≤ j → A k ⊆ A j := fun j hkj ↦ by
    induction j, hkj using Nat.le_induction with
    | base => exact Subset.rfl
    | succ i hi ih => exact Subset.trans ih (hmono i (le_trans hk hi))
  have hlt : ∀ j : ℕ, k < j → x ∉ A j := fun j hkj ↦ by
    induction j with
    | zero => omega
    | succ i ih =>
      intro hxi; rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hkj) with rfl | hki
      · have := habove k hk x hxi hxk b hb; omega
      · have := habove i (le_trans hk (le_of_lt hki)) x hxi (ih hki) b
          (hsub i (le_of_lt hki) hb); omega
  exact hlt m hkm hxm

/-- Non-vacuity witness: a sequence that fills in `1 ∈ [0, 2]` fails `IsNonFillingIn`. -/
theorem not_isNonFillingIn_filling_witness :
    ¬ IsNonFillingIn (fun k : ℕ ↦ if k ≤ 1 then ({0, 2} : Finset ℤ) else {0, 1, 2}) := by
  intro h
  have h1 : (1 : ℤ) ∉ (if (1 : ℕ) ≤ 1 then ({0, 2} : Finset ℤ) else {0, 1, 2}) := by decide
  have h2 : (1 : ℤ) ∈ (if (2 : ℕ) ≤ 1 then ({0, 2} : Finset ℤ) else {0, 1, 2}) := by decide
  exact h 1 2 le_rfl (by omega) 1 ⟨0, by decide, by omega⟩ ⟨2, by decide, by omega⟩ h1 h2

/-- The upper slice `A^{≥ x} = {a ∈ A | x ≤ a}` of a finite set of integers `A`. -/
def upperSlice (A : Finset ℤ) (x : ℤ) : Finset ℤ := A.filter (fun a ↦ x ≤ a)

/-- Definitional equality unfolding `upperSlice`. -/
theorem upperSlice_def (A : Finset ℤ) (x : ℤ) :
    upperSlice A x = A.filter (fun a ↦ x ≤ a) := rfl

/-- Membership characterization for `upperSlice`. -/
@[simp, grind =]
theorem mem_upperSlice {A : Finset ℤ} {x a : ℤ} :
    a ∈ upperSlice A x ↔ a ∈ A ∧ x ≤ a := mem_filter
private lemma card_insert_add_of_lt {B : Finset ℤ} {x : ℤ} (hx : ∀ b ∈ B, b < x) :
    #((insert x B) + (insert x B)) =
      #(B + B) + #((B.image (fun b ↦ b + x)) \ (B + B)) + 1 := by
  have hunion : (insert x B) + (insert x B) =
      insert (2 * x) ((B + B) ∪ ((B.image (fun b ↦ b + x)) \ (B + B))) := by
    ext z; simp only [mem_insert, mem_add, mem_union, mem_sdiff, mem_image]; constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      rcases hu with hux | hu <;> rcases hv with hvx | hv
      · exact Or.inl (by rw [hux, hvx]; ring)
      · by_cases hmem : ∃ a ∈ B, ∃ b ∈ B, a + b = u + v <;>
          [exact Or.inr (Or.inl hmem); exact Or.inr (Or.inr ⟨⟨v, hv, by rw [hux]; ring⟩, hmem⟩)]
      · by_cases hmem : ∃ a ∈ B, ∃ b ∈ B, a + b = u + v <;>
          [exact Or.inr (Or.inl hmem); exact Or.inr (Or.inr ⟨⟨u, hu, by rw [hvx]⟩, hmem⟩)]
      · exact Or.inr (Or.inl ⟨u, hu, v, hv, rfl⟩)
    · rintro (rfl | ⟨a, ha, b, hb, rfl⟩ | ⟨⟨b, hb, rfl⟩, _⟩) <;>
        [exact ⟨x, Or.inl rfl, x, Or.inl rfl, by ring⟩;
         exact ⟨a, Or.inr ha, b, Or.inr hb, rfl⟩; exact ⟨b, Or.inr hb, x, Or.inl rfl, rfl⟩]
  have hnot : 2 * x ∉ (B + B) ∪ ((B.image (fun b ↦ b + x)) \ (B + B)) := by
    simp only [mem_union, mem_add, mem_sdiff, mem_image, not_or, not_and]; refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, b, hb, _⟩; have := hx a ha; have := hx b hb; omega
    · rintro ⟨b, hb, _⟩ _; have := hx b hb; omega
  rw [hunion, card_insert_of_notMem hnot, card_union_of_disjoint disjoint_sdiff_self_right]
private lemma card_insert_sub_of_lt {B : Finset ℤ} (hB : B.Nonempty) {x : ℤ}
    (hx : ∀ b ∈ B, b < x) :
    #((insert x B) - (insert x B)) =
      #(B - B) + 2 * #((B.image (fun b ↦ x - b)) \ (B - B)) := by
  have hunion : (insert x B) - (insert x B) = (B - B) ∪
      (((B.image (fun b ↦ x - b)) \ (B - B)) ∪ ((B.image (fun b ↦ b - x)) \ (B - B))) := by
    ext z; simp only [mem_sub, mem_insert, mem_union, mem_sdiff, mem_image]; constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      rcases hu with hux | hu <;> rcases hv with hvx | hv
      · obtain ⟨b₀, hb₀⟩ := hB; exact Or.inl ⟨b₀, hb₀, b₀, hb₀, by rw [hux, hvx]; ring⟩
      · by_cases hmem : ∃ a ∈ B, ∃ b ∈ B, a - b = u - v <;>
          [exact Or.inl hmem; exact Or.inr (Or.inl ⟨⟨v, hv, by rw [hux]⟩, hmem⟩)]
      · by_cases hmem : ∃ a ∈ B, ∃ b ∈ B, a - b = u - v <;>
          [exact Or.inl hmem; exact Or.inr (Or.inr ⟨⟨u, hu, by rw [hvx]⟩, hmem⟩)]
      · exact Or.inl ⟨u, hu, v, hv, rfl⟩
    · rintro (⟨a, ha, b, hb, rfl⟩ | ⟨⟨b, hb, rfl⟩, _⟩ | ⟨⟨b, hb, rfl⟩, _⟩) <;>
        [exact ⟨a, Or.inr ha, b, Or.inr hb, rfl⟩;
         exact ⟨x, Or.inl rfl, b, Or.inr hb, rfl⟩; exact ⟨b, Or.inr hb, x, Or.inl rfl, rfl⟩]
  have hdisj2 : Disjoint ((B.image (fun b ↦ x - b)) \ (B - B))
      ((B.image (fun b ↦ b - x)) \ (B - B)) := by
    rw [disjoint_left]; intro d hd1 hd2
    obtain ⟨b1, hb1, rfl⟩ := mem_image.mp (mem_sdiff.mp hd1).1
    obtain ⟨b2, hb2, _⟩ := mem_image.mp (mem_sdiff.mp hd2).1
    have := hx b1 hb1; have := hx b2 hb2; omega
  have himg : (B.image (fun b ↦ b - x)) \ (B - B) =
      ((B.image (fun b ↦ x - b)) \ (B - B)).image (- ·) := by
    ext d; simp only [mem_sdiff, mem_image, mem_sub]; constructor
    · rintro ⟨⟨b, hb, rfl⟩, hnot⟩
      exact ⟨x - b, ⟨⟨b, hb, rfl⟩, fun ⟨u, hu, v, hv, _⟩ ↦ hnot ⟨v, hv, u, hu, by omega⟩⟩,
        by ring⟩
    · rintro ⟨e, ⟨⟨b, hb, rfl⟩, hnot⟩, rfl⟩
      exact ⟨⟨b, hb, by ring⟩, fun ⟨u, hu, v, hv, _⟩ ↦ hnot ⟨v, hv, u, hu, by omega⟩⟩
  rw [hunion, card_union_of_disjoint
    (disjoint_union_right.mpr ⟨disjoint_sdiff_self_right, disjoint_sdiff_self_right⟩),
    card_union_of_disjoint hdisj2, himg, card_image_of_injective _ neg_injective]; omega
private lemma card_insert4_of_lt {S : Finset ℤ} {a b c d : ℤ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hS : ∀ y ∈ S, y < a) :
    #(insert a (insert b (insert c (insert d S)))) = #S + 4 := by
  have hd : d ∉ S := fun h ↦ by have := hS _ h; omega
  have hc : c ∉ insert d S := by
    simp only [mem_insert, not_or]; exact ⟨by omega, fun h ↦ by have := hS _ h; omega⟩
  have hb : b ∉ insert c (insert d S) := by
    simp only [mem_insert, not_or]; exact ⟨by omega, by omega, fun h ↦ by have := hS _ h; omega⟩
  have ha : a ∉ insert b (insert c (insert d S)) := by
    simp only [mem_insert, not_or]
    exact ⟨by omega, by omega, by omega, fun h ↦ by have := hS _ h; omega⟩
  rw [card_insert_of_notMem ha, card_insert_of_notMem hb,
    card_insert_of_notMem hc, card_insert_of_notMem hd]

/-! ### Concrete Alternating Non-Filling-In Sequence -/

/-- Base set `A_0 = {0, 1, 2, 5, 8, 9, 10}` of the concrete non-filling-in sequence. -/
def nfiA0 : Finset ℤ := {0, 1, 2, 5, 8, 9, 10}

/-- Definitional equality unfolding `nfiA0`. -/
theorem nfiA0_def : nfiA0 = {0, 1, 2, 5, 8, 9, 10} := rfl

/-- Odd-indexed terms `A_{2l-1} = A_0 ∪ (8 * [1, l] + {6, 7, 9, 10})` (`l ≥ 1`). -/
def nfiOdd (l : ℕ) : Finset ℤ := nfiA0 ∪ ((Icc (1 : ℤ) l).image (8 * ·) + {6, 7, 9, 10})

/-- Definitional equality unfolding `nfiOdd`. -/
theorem nfiOdd_def (l : ℕ) :
    nfiOdd l = nfiA0 ∪ ((Icc (1 : ℤ) l).image (8 * ·) + {6, 7, 9, 10}) := rfl

/-- Membership characterization for `nfiOdd l`. -/
theorem mem_nfiOdd {l : ℕ} {x : ℤ} :
    x ∈ nfiOdd l ↔ x ∈ nfiA0 ∨
      ∃ j : ℤ, 1 ≤ j ∧ j ≤ l ∧
        (x = 8 * j + 6 ∨ x = 8 * j + 7 ∨ x = 8 * j + 9 ∨ x = 8 * j + 10) := by
  rw [nfiOdd_def]; simp only [mem_union, mem_add, mem_image, mem_Icc, mem_insert, mem_singleton]
  constructor
  · rintro (hx | ⟨_, ⟨j, hj, rfl⟩, r, hr, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨j, hj.1, hj.2, by rcases hr with rfl | rfl | rfl | rfl <;> omega⟩
  · rintro (hx | ⟨j, hj1, hj2, hxr⟩)
    · exact Or.inl hx
    · refine Or.inr ?_; rcases hxr with rfl | rfl | rfl | rfl <;>
        [exact ⟨8 * j, ⟨j, ⟨hj1, hj2⟩, rfl⟩, 6, Or.inl rfl, rfl⟩;
         exact ⟨8 * j, ⟨j, ⟨hj1, hj2⟩, rfl⟩, 7, Or.inr (Or.inl rfl), rfl⟩;
         exact ⟨8 * j, ⟨j, ⟨hj1, hj2⟩, rfl⟩, 9, Or.inr (Or.inr (Or.inl rfl)), rfl⟩;
         exact ⟨8 * j, ⟨j, ⟨hj1, hj2⟩, rfl⟩, 10, Or.inr (Or.inr (Or.inr rfl)), rfl⟩]

/-- Step recurrence for `nfiOdd (l + 1)`. -/
theorem nfiOdd_succ (l : ℕ) :
    nfiOdd (l + 1) =
      insert (8 * (l : ℤ) + 14) (insert (8 * (l : ℤ) + 15)
        (insert (8 * (l : ℤ) + 17) (insert (8 * (l : ℤ) + 18) (nfiOdd l)))) := by
  ext x; simp only [mem_insert, mem_nfiOdd]; constructor
  · rintro (hx | ⟨j, hj1, hj2, hxr⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))
    · by_cases hj : j = (l : ℤ) + 1
      · subst hj; rcases hxr with rfl | rfl | rfl | rfl
        · exact Or.inl (by ring)
        · exact Or.inr (Or.inl (by ring))
        · exact Or.inr (Or.inr (Or.inl (by ring)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by ring))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj1, by omega, hxr⟩))))
  · rintro (rfl | rfl | rfl | rfl | hx | ⟨j, hj1, hj2, hxr⟩)
    · exact Or.inr ⟨(l : ℤ) + 1, by omega, by omega, Or.inl (by ring)⟩
    · exact Or.inr ⟨(l : ℤ) + 1, by omega, by omega, Or.inr (Or.inl (by ring))⟩
    · exact Or.inr ⟨(l : ℤ) + 1, by omega, by omega, Or.inr (Or.inr (Or.inl (by ring)))⟩
    · exact Or.inr ⟨(l : ℤ) + 1, by omega, by omega, Or.inr (Or.inr (Or.inr (by ring)))⟩
    · exact Or.inl hx
    · exact Or.inr ⟨j, hj1, by omega, hxr⟩

/-- Monotonicity of `nfiOdd` in the index `l`. -/
theorem nfiOdd_mono {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) : nfiOdd l₁ ⊆ nfiOdd l₂ := fun _ hx ↦ by
  rcases mem_nfiOdd.mp hx with hx0 | ⟨j, hj1, _, hxr⟩ <;>
    [exact mem_nfiOdd.mpr (Or.inl hx0); exact mem_nfiOdd.mpr (Or.inr ⟨j, hj1, by omega, hxr⟩)]

/-- Lower and upper bounds on elements of `nfiOdd l` for `l ≥ 1`. -/
theorem mem_nfiOdd_bounds {l : ℕ} (hl : 1 ≤ l) {x : ℤ} (hx : x ∈ nfiOdd l) :
    0 ≤ x ∧ x ≤ 8 * (l : ℤ) + 10 := by
  rcases mem_nfiOdd.mp hx with hx0 | ⟨j, hj1, hj2, hxr⟩
  · have hA0 : ∀ a ∈ ({0, 1, 2, 5, 8, 9, 10} : Finset ℤ), 0 ≤ a ∧ a ≤ 10 := by decide
    have := hA0 x hx0; omega
  · rcases hxr with rfl | rfl | rfl | rfl <;> omega

/-- `0` belongs to `nfiOdd l`. -/
theorem zero_mem_nfiOdd (l : ℕ) : (0 : ℤ) ∈ nfiOdd l :=
  mem_nfiOdd.mpr (Or.inl (by rw [nfiA0_def]; decide))

/-- The maximum element `8 * l + 10` belongs to `nfiOdd l` for `l ≥ 1`. -/
theorem max_mem_nfiOdd {l : ℕ} (hl : 1 ≤ l) : 8 * (l : ℤ) + 10 ∈ nfiOdd l :=
  mem_nfiOdd.mpr (Or.inr ⟨l, by omega, le_rfl, Or.inr (Or.inr (Or.inr rfl))⟩)

/-- Diameter of `nfiOdd l` for `l ≥ 1`. -/
theorem intDiam_nfiOdd {l : ℕ} (hl : 1 ≤ l) : intDiam (nfiOdd l) = 8 * (l : ℤ) + 10 := by
  have h := intDiam_eq_of_bounds (zero_mem_nfiOdd l) (max_mem_nfiOdd hl)
    (fun x hx ↦ (mem_nfiOdd_bounds hl hx).1) (fun x hx ↦ (mem_nfiOdd_bounds hl hx).2); omega
private lemma nfiOdd_one_eq : nfiOdd 1 = {0, 1, 2, 5, 8, 9, 10, 14, 15, 17, 18} := by
  rw [nfiOdd_succ, nfiOdd_def, nfiA0_def]; decide

/-- Cardinality of `nfiOdd l` for `l ≥ 1`. -/
theorem card_nfiOdd {l : ℕ} (hl : 1 ≤ l) : #(nfiOdd l) = 4 * l + 7 := by
  induction l, hl using Nat.le_induction with
  | base => rw [nfiOdd_one_eq]; decide
  | succ k hk ih =>
    rw [nfiOdd_succ, card_insert4_of_lt (by omega) (by omega) (by omega)
      (fun y hy ↦ by have := (mem_nfiOdd_bounds hk hy).2; omega), ih]; omega

/-- Exact cardinality step `#(A_{2l+1}) = #(A_{2l-1}) + 4` for `l ≥ 1`. -/
theorem nfiOdd_card_step {l : ℕ} (hl : 1 ≤ l) : #(nfiOdd (l + 1)) = #(nfiOdd l) + 4 := by
  rw [card_nfiOdd hl, card_nfiOdd (by omega)]; omega

/-- Exact diameter step `intDiam (A_{2l+1}) = intDiam (A_{2l-1}) + 8` for `l ≥ 1`. -/
theorem nfiOdd_intDiam_step {l : ℕ} (hl : 1 ≤ l) :
    intDiam (nfiOdd (l + 1)) = intDiam (nfiOdd l) + 8 := by
  rw [intDiam_nfiOdd hl, intDiam_nfiOdd (by omega)]; push_cast; ring
private lemma add_ne_21_of_mem_nfiOdd {l : ℕ} {x y : ℤ}
    (hx : x ∈ nfiOdd l) (hy : y ∈ nfiOdd l) : x + y ≠ 21 := by
  have hA0 : ∀ a ∈ ({0, 1, 2, 5, 8, 9, 10} : Finset ℤ),
      ∀ b ∈ ({0, 1, 2, 5, 8, 9, 10} : Finset ℤ), a + b ≠ 21 := by decide
  have hA0r : ∀ a ∈ ({0, 1, 2, 5, 8, 9, 10} : Finset ℤ),
      ∀ r ∈ ({6, 7, 9, 10} : Finset ℤ), 0 ≤ a ∧ a + r ≠ 13 ∧ a + r ≠ 5 := by decide
  rcases mem_nfiOdd.mp hx with hx0 | ⟨j1, hj1, _, hxr1⟩ <;>
    rcases mem_nfiOdd.mp hy with hy0 | ⟨j2, hj2, _, hxr2⟩
  · exact hA0 x hx0 y hy0
  · rcases hxr2 with rfl | rfl | rfl | rfl <;>
      [have := hA0r x hx0 6 (by decide); have := hA0r x hx0 7 (by decide);
       have := hA0r x hx0 9 (by decide); have := hA0r x hx0 10 (by decide)] <;> omega
  · rcases hxr1 with rfl | rfl | rfl | rfl <;>
      [have := hA0r y hy0 6 (by decide); have := hA0r y hy0 7 (by decide);
       have := hA0r y hy0 9 (by decide); have := hA0r y hy0 10 (by decide)] <;> omega
  · rcases hxr1 with rfl | rfl | rfl | rfl <;> rcases hxr2 with rfl | rfl | rfl | rfl <;> omega

/-- Exact sumset formula `A_{2l-1} + A_{2l-1} = [0, 16l + 20] \ {21}` for `l ≥ 1`. -/
theorem nfiOdd_add_nfiOdd {l : ℕ} (hl : 1 ≤ l) :
    nfiOdd l + nfiOdd l = (Icc 0 (16 * (l : ℤ) + 20)).erase 21 := by
  ext s; simp only [mem_add, mem_erase, mem_Icc]; constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    have bx := mem_nfiOdd_bounds hl hx; have by' := mem_nfiOdd_bounds hl hy
    exact ⟨add_ne_21_of_mem_nfiOdd hx hy, by omega, by omega⟩
  · rintro ⟨hs21, hs0, hsl⟩
    by_cases hs28 : s ≤ 28
    · have hsmall : ∀ t ∈ (Icc (0 : ℤ) 28).erase 21,
          ∃ a ∈ ({0, 1, 2, 5, 8, 9, 10, 14, 15, 17, 18} : Finset ℤ),
            t - a ∈ ({0, 1, 2, 5, 8, 9, 10, 14, 15, 17, 18} : Finset ℤ) := by decide
      obtain ⟨a, ha, hb⟩ := hsmall s (mem_erase.mpr ⟨hs21, mem_Icc.mpr ⟨hs0, hs28⟩⟩)
      rw [← nfiOdd_one_eq] at ha hb
      exact ⟨a, nfiOdd_mono hl ha, s - a, nfiOdd_mono hl hb, by ring⟩
    · obtain ⟨k, r, hkr, hr0, hr8⟩ : ∃ k r : ℤ, 8 * k + r = s - 13 ∧ 0 ≤ r ∧ r < 8 :=
        ⟨_, _, Int.mul_ediv_add_emod (s - 13) 8,
          Int.emod_nonneg (s - 13) (by omega), Int.emod_lt_of_pos (s - 13) (by omega)⟩
      set m : ℤ := min (k - 1) l; set n : ℤ := k - m
      have hm1 : 1 ≤ m := by omega
      have hm2 : m ≤ l := by omega
      have hn1 : 1 ≤ n := by omega
      have hn2 : n ≤ l := by omega
      have hpair : ∀ a b : ℤ, (a = 6 ∨ a = 7 ∨ a = 9 ∨ a = 10) →
          (b = 6 ∨ b = 7 ∨ b = 9 ∨ b = 10) → (8 * m + a) + (8 * n + b) = s →
          ∃ y ∈ nfiOdd l, ∃ z ∈ nfiOdd l, y + z = s := fun a b ha hb hab ↦
        ⟨8 * m + a, mem_nfiOdd.mpr (Or.inr ⟨m, hm1, hm2, by
            rcases ha with rfl | rfl | rfl | rfl <;> simp⟩),
          8 * n + b, mem_nfiOdd.mpr (Or.inr ⟨n, hn1, hn2, by
            rcases hb with rfl | rfl | rfl | rfl <;> simp⟩), hab⟩
      have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
      rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact hpair 7 6 (by omega) (by omega) (by omega) |
          exact hpair 7 7 (by omega) (by omega) (by omega) |
          exact hpair 9 6 (by omega) (by omega) (by omega) |
          exact hpair 9 7 (by omega) (by omega) (by omega) |
          exact hpair 10 7 (by omega) (by omega) (by omega) |
          exact hpair 9 9 (by omega) (by omega) (by omega) |
          exact hpair 10 9 (by omega) (by omega) (by omega) |
          exact hpair 10 10 (by omega) (by omega) (by omega)

/-- Sumset cardinality `#(A_{2l-1} + A_{2l-1}) = 16l + 20` for `l ≥ 1`. -/
theorem card_nfiOdd_add {l : ℕ} (hl : 1 ≤ l) : #(nfiOdd l + nfiOdd l) = 16 * l + 20 := by
  rw [nfiOdd_add_nfiOdd hl, card_erase_of_mem (mem_Icc.mpr ⟨by omega, by omega⟩)]
  have hcard : (#(Icc (0 : ℤ) (16 * (l : ℤ) + 20)) : ℤ) = 16 * (l : ℤ) + 21 := by
    rw [Int.card_Icc_of_le _ _ (by omega)]; ring
  omega
private lemma sub_ne_top_of_mem_nfiOdd {l : ℕ} (hl : 1 ≤ l) {x y : ℤ}
    (hx : x ∈ nfiOdd l) (hy : y ∈ nfiOdd l) : x - y ≠ 8 * (l : ℤ) + 3 := by
  intro hxy; have hy0 : 0 ≤ y := (mem_nfiOdd_bounds hl hy).1
  rcases mem_nfiOdd.mp hx with hx0 | ⟨j, hj1, hj2, hxr⟩
  · have hA0 : ∀ a ∈ ({0, 1, 2, 5, 8, 9, 10} : Finset ℤ), a ≤ 10 := by decide
    have := hA0 x hx0; omega
  · have hjl : j = l := by rcases hxr with rfl | rfl | rfl | rfl <;> omega
    subst hjl; rcases mem_nfiOdd.mp hy with hy0' | ⟨j', hj1', _, hyr'⟩
    · have hA0r : ∀ r ∈ ({6, 7, 9, 10} : Finset ℤ),
          ∀ b ∈ ({0, 1, 2, 5, 8, 9, 10} : Finset ℤ), r - b ≠ 3 := by decide
      rcases hxr with rfl | rfl | rfl | rfl <;>
        [have := hA0r 6 (by decide) y hy0'; have := hA0r 7 (by decide) y hy0';
         have := hA0r 9 (by decide) y hy0'; have := hA0r 10 (by decide) y hy0'] <;> omega
    · rcases hxr with rfl | rfl | rfl | rfl <;> rcases hyr' with rfl | rfl | rfl | rfl <;> omega
private lemma mem_nfiOdd_sub_nonneg {l : ℕ} (hl : 1 ≤ l) {d : ℤ}
    (hd0 : 0 ≤ d) (hdl : d ≤ 8 * (l : ℤ) + 10) (hd3 : d ≠ 8 * (l : ℤ) + 3) :
    d ∈ nfiOdd l - nfiOdd l := by
  by_cases hd10 : d ≤ 10
  · have hsmall : ∀ t ∈ Icc (0 : ℤ) 10,
        ∃ b ∈ ({0, 1, 2, 5, 8, 9, 10, 14, 15, 17, 18} : Finset ℤ),
          t + b ∈ ({0, 1, 2, 5, 8, 9, 10, 14, 15, 17, 18} : Finset ℤ) := by decide
    obtain ⟨b, hb, ha⟩ := hsmall d (mem_Icc.mpr ⟨hd0, hd10⟩); rw [← nfiOdd_one_eq] at ha hb
    exact mem_sub.mpr ⟨d + b, nfiOdd_mono hl ha, b, nfiOdd_mono hl hb, by ring⟩
  · obtain ⟨q, r, hqr, hr0, hr8⟩ : ∃ q r : ℤ, 8 * q + r = d - 4 ∧ 0 ≤ r ∧ r < 8 :=
      ⟨_, _, Int.mul_ediv_add_emod (d - 4) 8,
        Int.emod_nonneg (d - 4) (by omega), Int.emod_lt_of_pos (d - 4) (by omega)⟩
    rw [mem_sub]
    by_cases hr7 : r = 7
    · refine ⟨8 * (q + 2) + 9,
        mem_nfiOdd.mpr (Or.inr ⟨q + 2, by omega, by omega, Or.inr (Or.inr (Or.inl rfl))⟩),
        14, mem_nfiOdd.mpr (Or.inr ⟨1, le_rfl, by omega, Or.inl (by ring)⟩), by omega⟩
    · have hq1 : 1 ≤ q := by omega
      have hql : q ≤ l := by omega
      have hsub_pair : ∀ a b : ℤ, (a = 6 ∨ a = 7 ∨ a = 9 ∨ a = 10) →
          (b = 0 ∨ b = 1 ∨ b = 2) → (8 * q + a) - b = d →
          ∃ y ∈ nfiOdd l, ∃ z ∈ nfiOdd l, y - z = d := fun a b ha hb hab ↦
        ⟨8 * q + a, mem_nfiOdd.mpr (Or.inr ⟨q, hq1, hql, by
            rcases ha with rfl | rfl | rfl | rfl <;> simp⟩),
          b, mem_nfiOdd.mpr (Or.inl (by
            rw [nfiA0_def]; rcases hb with rfl | rfl | rfl <;> decide)), hab⟩
      have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
      rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact hsub_pair 6 2 (by omega) (by omega) (by omega) |
          exact hsub_pair 6 1 (by omega) (by omega) (by omega) |
          exact hsub_pair 6 0 (by omega) (by omega) (by omega) |
          exact hsub_pair 7 0 (by omega) (by omega) (by omega) |
          exact hsub_pair 9 1 (by omega) (by omega) (by omega) |
          exact hsub_pair 9 0 (by omega) (by omega) (by omega) |
          exact hsub_pair 10 0 (by omega) (by omega) (by omega)

/-- Exact difference-set formula
`A_{2l-1} - A_{2l-1} = [-(8l + 10), 8l + 10] \ {-(8l + 3), 8l + 3}` for `l ≥ 1`. -/
theorem nfiOdd_sub_nfiOdd {l : ℕ} (hl : 1 ≤ l) :
    nfiOdd l - nfiOdd l =
      ((Icc (-(8 * (l : ℤ) + 10)) (8 * (l : ℤ) + 10)).erase (-(8 * (l : ℤ) + 3))).erase
        (8 * (l : ℤ) + 3) := by
  ext d; simp only [mem_erase, mem_Icc]; constructor
  · intro hd; obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hd
    have bx := mem_nfiOdd_bounds hl hx; have by' := mem_nfiOdd_bounds hl hy
    exact ⟨sub_ne_top_of_mem_nfiOdd hl hx hy,
      fun hneg ↦ sub_ne_top_of_mem_nfiOdd hl hy hx (by omega), by omega, by omega⟩
  · rintro ⟨hdpos, hdneg, hdlo, hdhi⟩
    by_cases hd0 : 0 ≤ d
    · exact mem_nfiOdd_sub_nonneg hl hd0 hdhi hdpos
    · obtain ⟨x, hx, y, hy, hxy⟩ := mem_sub.mp
        (mem_nfiOdd_sub_nonneg hl (d := -d) (by omega) (by omega) (by omega))
      exact mem_sub.mpr ⟨y, hy, x, hx, by omega⟩

/-- Difference-set cardinality `#(A_{2l-1} - A_{2l-1}) = 16l + 19` for `l ≥ 1`. -/
theorem card_nfiOdd_sub {l : ℕ} (hl : 1 ≤ l) : #(nfiOdd l - nfiOdd l) = 16 * l + 19 := by
  rw [nfiOdd_sub_nfiOdd hl,
    card_erase_of_mem (mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩),
    card_erase_of_mem (mem_Icc.mpr ⟨by omega, by omega⟩)]
  have hcard : (#(Icc (-(8 * (l : ℤ) + 10)) (8 * (l : ℤ) + 10)) : ℤ) = 16 * (l : ℤ) + 21 := by
    rw [Int.card_Icc_of_le _ _ (by omega)]; ring
  omega

/-- Every odd-indexed set `A_{2l-1}` (`l ≥ 1`) in the concrete sequence is MSTD. -/
theorem isMSTD_nfiOdd {l : ℕ} (hl : 1 ≤ l) : IsMSTD (nfiOdd l) := by
  rw [isMSTD_iff, card_nfiOdd_add hl, card_nfiOdd_sub hl]; omega

/-- Upper slice `A_{2l-1}^{≥ 8l + 7} = {8l + 7, 8l + 9, 8l + 10}` for `l ≥ 1`. -/
theorem upperSlice_nfiOdd {l : ℕ} (hl : 1 ≤ l) :
    upperSlice (nfiOdd l) (8 * (l : ℤ) + 7) =
      {8 * (l : ℤ) + 7, 8 * (l : ℤ) + 9, 8 * (l : ℤ) + 10} := by
  ext a; simp only [mem_upperSlice, mem_insert, mem_singleton, mem_nfiOdd]; constructor
  · rintro ⟨ha0 | ⟨j, hj1, hj2, har⟩, hge⟩
    · have hA0 : ∀ b ∈ ({0, 1, 2, 5, 8, 9, 10} : Finset ℤ), b ≤ 10 := by decide
      have := hA0 a ha0; omega
    · have hjl : j = l := by rcases har with rfl | rfl | rfl | rfl <;> omega
      subst hjl; rcases har with rfl | rfl | rfl | rfl <;> omega
  · rintro (rfl | rfl | rfl) <;>
      [exact ⟨Or.inr ⟨l, by omega, le_rfl, Or.inr (Or.inl rfl)⟩, by omega⟩;
       exact ⟨Or.inr ⟨l, by omega, le_rfl, Or.inr (Or.inr (Or.inl rfl))⟩, by omega⟩;
       exact ⟨Or.inr ⟨l, by omega, le_rfl, Or.inr (Or.inr (Or.inr rfl))⟩, by omega⟩]

/-- Shifted image of `A_{2l-1}^{≥ 8l + 7}` under `+ (8l + 14)`:
`{16l + 21, 16l + 23, 16l + 24}` for `l ≥ 1`. -/
theorem upperSlice_nfiOdd_image {l : ℕ} (hl : 1 ≤ l) :
    (upperSlice (nfiOdd l) (8 * (l : ℤ) + 7)).image (fun a ↦ a + (8 * (l : ℤ) + 14)) =
      {16 * (l : ℤ) + 21, 16 * (l : ℤ) + 23, 16 * (l : ℤ) + 24} := by
  rw [upperSlice_nfiOdd hl]; ext z; simp only [mem_image, mem_insert, mem_singleton]; constructor
  · rintro ⟨a, rfl | rfl | rfl, rfl⟩ <;>
      [exact Or.inl (by ring); exact Or.inr (Or.inl (by ring)); exact Or.inr (Or.inr (by ring))]
  · rintro (rfl | rfl | rfl) <;>
      [exact ⟨8 * (l : ℤ) + 7, Or.inl rfl, by ring⟩;
       exact ⟨8 * (l : ℤ) + 9, Or.inr (Or.inl rfl), by ring⟩;
       exact ⟨8 * (l : ℤ) + 10, Or.inr (Or.inr rfl), by ring⟩]

/-- Even-indexed terms `A_{2l}` of the concrete non-filling-in sequence. -/
def nfiEven (l : ℕ) : Finset ℤ :=
  if l = 0 then nfiA0 else insert (8 * (l : ℤ) + 14) (nfiOdd l)

/-- Definitional equality unfolding `nfiEven`. -/
theorem nfiEven_def (l : ℕ) :
    nfiEven l = if l = 0 then nfiA0 else insert (8 * (l : ℤ) + 14) (nfiOdd l) := rfl

/-- Explicit form of `nfiEven l` for `l ≥ 1`. -/
theorem nfiEven_of_pos {l : ℕ} (hl : 1 ≤ l) :
    nfiEven l = insert (8 * (l : ℤ) + 14) (nfiOdd l) := by
  rw [nfiEven_def, ite_eq_right (by omega)]

/-- Sumset cardinality `#(A_{2l} + A_{2l}) = 16l + 24` for `l ≥ 1`. -/
theorem card_nfiEven_add {l : ℕ} (hl : 1 ≤ l) : #(nfiEven l + nfiEven l) = 16 * l + 24 := by
  rw [nfiEven_of_pos hl, card_insert_add_of_lt
    (fun b hb ↦ by have := (mem_nfiOdd_bounds hl hb).2; omega), card_nfiOdd_add hl]
  have hnew : ((nfiOdd l).image (fun b ↦ b + (8 * (l : ℤ) + 14))) \ (nfiOdd l + nfiOdd l) =
      {16 * (l : ℤ) + 21, 16 * (l : ℤ) + 23, 16 * (l : ℤ) + 24} := by
    rw [← upperSlice_nfiOdd_image hl, nfiOdd_add_nfiOdd hl]
    ext z; simp only [mem_sdiff, mem_image, mem_upperSlice, mem_erase, mem_Icc]; constructor
    · rintro ⟨⟨a, ha, rfl⟩, hnot⟩; have ba := mem_nfiOdd_bounds hl ha
      exact ⟨a, ⟨ha, by by_contra hlt'; exact hnot ⟨by omega, by omega, by omega⟩⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hge⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, fun ⟨_, _, hle⟩ ↦ by omega⟩
  rw [hnew, card_insert_of_notMem (by simp), card_insert_of_notMem (by simp), card_singleton]

/-- Difference-set cardinality `#(A_{2l} - A_{2l}) = 16l + 25` for `l ≥ 1`. -/
theorem card_nfiEven_sub {l : ℕ} (hl : 1 ≤ l) : #(nfiEven l - nfiEven l) = 16 * l + 25 := by
  rw [nfiEven_of_pos hl, card_insert_sub_of_lt ⟨0, zero_mem_nfiOdd l⟩
    (fun b hb ↦ by have := (mem_nfiOdd_bounds hl hb).2; omega), card_nfiOdd_sub hl]
  have hnew : ((nfiOdd l).image (fun b ↦ 8 * (l : ℤ) + 14 - b)) \ (nfiOdd l - nfiOdd l) =
      {8 * (l : ℤ) + 12, 8 * (l : ℤ) + 13, 8 * (l : ℤ) + 14} := by
    rw [nfiOdd_sub_nfiOdd hl]; ext z
    simp only [mem_sdiff, mem_image, mem_erase, mem_Icc, mem_insert, mem_singleton]; constructor
    · rintro ⟨⟨b, hb, rfl⟩, hnot⟩; have bb := mem_nfiOdd_bounds hl hb
      have hb_lt : b < 4 := by
        by_contra hge
        have hb11 : b = 11 := by
          by_contra hne11; exact hnot ⟨by omega, by omega, by omega, by omega⟩
        rw [hb11] at hb; rcases mem_nfiOdd.mp hb with hb0 | ⟨j, hj1, _, hbr⟩
        · exact absurd hb0 (by rw [nfiA0_def]; decide)
        · rcases hbr with h | h | h | h <;> omega
      rcases mem_nfiOdd.mp hb with hb0 | ⟨j, hj1, _, hbr⟩
      · rw [nfiA0_def] at hb0; simp only [mem_insert, mem_singleton] at hb0
        rcases hb0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (by ring))
        · exact Or.inr (Or.inl (by ring))
        · exact Or.inl (by ring)
        · omega
        · omega
        · omega
        · omega
      · rcases hbr with rfl | rfl | rfl | rfl <;> omega
    · rintro (rfl | rfl | rfl) <;>
        [exact ⟨⟨2, mem_nfiOdd.mpr (Or.inl (by rw [nfiA0_def]; decide)), by ring⟩,
          fun ⟨_, _, _, hle⟩ ↦ by omega⟩;
         exact ⟨⟨1, mem_nfiOdd.mpr (Or.inl (by rw [nfiA0_def]; decide)), by ring⟩,
          fun ⟨_, _, _, hle⟩ ↦ by omega⟩;
         exact ⟨⟨0, zero_mem_nfiOdd l, by ring⟩, fun ⟨_, _, _, hle⟩ ↦ by omega⟩]
  rw [hnew, card_insert_of_notMem (by simp), card_insert_of_notMem (by simp), card_singleton]

/-- Every even-indexed set `A_{2l}` (`l ≥ 1`) in the concrete sequence is MDTS. -/
theorem isMDTS_nfiEven {l : ℕ} (hl : 1 ≤ l) : IsMDTS (nfiEven l) := by
  rw [isMDTS_iff, card_nfiEven_add hl, card_nfiEven_sub hl]; omega
/-- The full concrete non-filling-in sequence `A_0, A_1, A_2, ...`. -/
def nfiSeq (n : ℕ) : Finset ℤ := if Even n then nfiEven (n / 2) else nfiOdd ((n + 1) / 2)
/-- Definitional equality unfolding `nfiSeq`. -/
theorem nfiSeq_def (n : ℕ) :
    nfiSeq n = if Even n then nfiEven (n / 2) else nfiOdd ((n + 1) / 2) := rfl
/-- Evaluation of `nfiSeq` at `0`. -/
@[simp] theorem nfiSeq_zero : nfiSeq 0 = nfiA0 := by
  rw [nfiSeq_def, ite_eq_left Even.zero, Nat.zero_div, nfiEven_def, ite_eq_left rfl]
/-- Evaluation of `nfiSeq` at even indices `2 * l`. -/
theorem nfiSeq_two_mul (l : ℕ) : nfiSeq (2 * l) = nfiEven l := by
  rw [nfiSeq_def, ite_eq_left (even_two_mul l), Nat.mul_div_right l (by omega)]
/-- Evaluation of `nfiSeq` at odd indices `2 * l + 1`. -/
theorem nfiSeq_two_mul_add_one (l : ℕ) : nfiSeq (2 * l + 1) = nfiOdd (l + 1) := by
  rw [nfiSeq_def, ite_eq_right (Nat.not_even_two_mul_add_one l)]; congr 1; omega
/-- Evaluation of `nfiSeq` at odd indices `2 * l - 1` (`l ≥ 1`). -/
theorem nfiSeq_two_mul_sub_one {l : ℕ} (hl : 1 ≤ l) : nfiSeq (2 * l - 1) = nfiOdd l := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  rw [show 2 * m.succ - 1 = 2 * m + 1 by omega]; exact nfiSeq_two_mul_add_one m
private lemma nfiSeq_step_bounds (i : ℕ) :
    nfiSeq i ⊆ nfiSeq (i + 1) ∧
      (1 ≤ i → ∀ y ∈ nfiSeq (i + 1), y ∉ nfiSeq i → ∀ b ∈ nfiSeq i, b < y) := by
  rcases Nat.even_or_odd' i with ⟨l, rfl | rfl⟩
  · rw [nfiSeq_two_mul, nfiSeq_two_mul_add_one]
    rcases l with _ | m
    · refine ⟨?_, fun h ↦ by omega⟩
      rw [nfiEven_def, ite_eq_left rfl, nfiOdd_one_eq, nfiA0_def]; decide
    · have hm : 1 ≤ m + 1 := by omega
      rw [nfiEven_of_pos hm, nfiOdd_succ (m + 1)]
      refine ⟨fun x hx ↦ ?_, fun _ y hy hy_not b hb ↦ ?_⟩
      · rcases mem_insert.mp hx with rfl | hx' <;>
          [exact mem_insert_self _ _;
           exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hx')))]
      · have hb_le : b ≤ 8 * ((m + 1 : ℕ) : ℤ) + 14 := by
          rcases mem_insert.mp hb with rfl | hb' <;>
            [exact le_rfl; (have := (mem_nfiOdd_bounds hm hb').2; omega)]
        simp only [mem_insert] at hy hy_not; push Not at hy_not
        rcases hy with rfl | rfl | rfl | rfl | hy' <;>
          first | exact absurd rfl hy_not.1 | exact absurd hy' hy_not.2 | omega
  · rw [nfiSeq_two_mul_add_one, show 2 * l + 1 + 1 = 2 * (l + 1) by omega, nfiSeq_two_mul,
      nfiEven_of_pos (by omega)]
    refine ⟨subset_insert _ _, fun _ y hy hy_not b hb ↦ ?_⟩
    rcases mem_insert.mp hy with rfl | hy' <;>
      [(have := (mem_nfiOdd_bounds (by omega : 1 ≤ l + 1) hb).2; omega); exact absurd hy' hy_not]

/-- Strict inclusion chain `A_0 ⊂ A_1 ⊂ A_2 ⊂ ...` for `nfiSeq`. -/
theorem nfiSeq_strict_chain (i : ℕ) : nfiSeq i ⊂ nfiSeq (i + 1) := by
  rw [ssubset_iff_of_subset (nfiSeq_step_bounds i).1]
  rcases Nat.even_or_odd' i with ⟨l, rfl | rfl⟩
  · rw [nfiSeq_two_mul, nfiSeq_two_mul_add_one]
    rcases l with _ | m
    · exact ⟨14, by rw [nfiOdd_one_eq]; decide,
        by rw [nfiEven_def, ite_eq_left rfl, nfiA0_def]; decide⟩
    · have hm : 1 ≤ m + 1 := by omega
      rw [nfiEven_of_pos hm, nfiOdd_succ (m + 1)]
      refine ⟨8 * ((m + 1 : ℕ) : ℤ) + 15, mem_insert_of_mem (mem_insert_self _ _), ?_⟩
      simp only [mem_insert, not_or]
      exact ⟨by omega, fun h ↦ by have := (mem_nfiOdd_bounds hm h).2; omega⟩
  · rw [nfiSeq_two_mul_add_one, show 2 * l + 1 + 1 = 2 * (l + 1) by omega, nfiSeq_two_mul,
      nfiEven_of_pos (by omega)]
    exact ⟨8 * ((l + 1 : ℕ) : ℤ) + 14, mem_insert_self _ _,
      fun h ↦ by have := (mem_nfiOdd_bounds (by omega : 1 ≤ l + 1) h).2; omega⟩

/-- The concrete sequence `nfiSeq` satisfies the non-filling-in property. -/
theorem isNonFillingIn_nfiSeq : IsNonFillingIn nfiSeq :=
  isNonFillingIn_of_step_strict_above
    (fun i _ ↦ (nfiSeq_step_bounds i).1) (fun i hi ↦ (nfiSeq_step_bounds i).2 hi)

/-- Exact diameter formula `intDiam (nfiSeq k) = 4 * k + 14` for `k ≥ 1`. -/
theorem intDiam_nfiSeq {k : ℕ} (hk : 1 ≤ k) : intDiam (nfiSeq k) = 4 * (k : ℤ) + 14 := by
  rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
  · have hl : 1 ≤ l := by omega
    rw [nfiSeq_two_mul, nfiEven_of_pos hl]
    have hlo : ∀ x ∈ insert (8 * (l : ℤ) + 14) (nfiOdd l), 0 ≤ x := fun x hx ↦ by
      rcases mem_insert.mp hx with rfl | hx' <;> [omega; exact (mem_nfiOdd_bounds hl hx').1]
    have hhi : ∀ x ∈ insert (8 * (l : ℤ) + 14) (nfiOdd l), x ≤ 8 * (l : ℤ) + 14 := fun x hx ↦ by
      rcases mem_insert.mp hx with rfl | hx' <;>
        [exact le_rfl; (have := (mem_nfiOdd_bounds hl hx').2; omega)]
    rw [intDiam_eq_of_bounds (mem_insert_of_mem (zero_mem_nfiOdd l)) (mem_insert_self _ _)
      hlo hhi]; push_cast; ring
  · rw [nfiSeq_two_mul_add_one, intDiam_nfiOdd (by omega)]; push_cast; ring

/-- Diameter increases by `4` at every step of `nfiSeq` for `k ≥ 1`. -/
theorem nfiSeq_intDiam_step {k : ℕ} (hk : 1 ≤ k) :
    intDiam (nfiSeq (k + 1)) = intDiam (nfiSeq k) + 4 := by
  rw [intDiam_nfiSeq hk, intDiam_nfiSeq (by omega)]; push_cast; ring
private lemma card_nfiEven {l : ℕ} (hl : 1 ≤ l) : #(nfiEven l) = 4 * l + 8 := by
  rw [nfiEven_of_pos hl, card_insert_of_notMem
    (fun h ↦ by have := (mem_nfiOdd_bounds hl h).2; omega), card_nfiOdd hl]
private lemma nfiSeq_odd_invariants {l : ℕ} (hl : 1 ≤ l) :
    #(nfiSeq (2 * l - 1) + nfiSeq (2 * l - 1)) = 16 * l + 20 ∧
      #(nfiSeq (2 * l - 1) - nfiSeq (2 * l - 1)) = 16 * l + 19 ∧
      #(nfiSeq (2 * l - 1)) = 4 * l + 7 ∧ intDiam (nfiSeq (2 * l - 1)) = 8 * (l : ℤ) + 10 := by
  rw [nfiSeq_two_mul_sub_one hl]
  exact ⟨card_nfiOdd_add hl, card_nfiOdd_sub hl, card_nfiOdd hl, intDiam_nfiOdd hl⟩
private lemma nfiSeq_even_invariants {l : ℕ} (hl : 1 ≤ l) :
    #(nfiSeq (2 * l) + nfiSeq (2 * l)) = 16 * l + 24 ∧
      #(nfiSeq (2 * l) - nfiSeq (2 * l)) = 16 * l + 25 ∧
      #(nfiSeq (2 * l)) = 4 * l + 8 ∧ intDiam (nfiSeq (2 * l)) = 8 * (l : ℤ) + 14 := by
  have hdiam := intDiam_nfiSeq (by omega : 1 ≤ 2 * l)
  rw [nfiSeq_two_mul l]; refine ⟨card_nfiEven_add hl, card_nfiEven_sub hl, card_nfiEven hl, ?_⟩
  rw [← nfiSeq_two_mul l, hdiam]; push_cast; ring

/-- Concrete invariants of `A_1`. -/
theorem nfiSeq_one_values : #(nfiSeq 1 + nfiSeq 1) = 36 ∧ #(nfiSeq 1 - nfiSeq 1) = 35 ∧
    #(nfiSeq 1) = 11 ∧ intDiam (nfiSeq 1) = 18 := by
  simpa using nfiSeq_odd_invariants (l := 1) le_rfl
/-- Concrete invariants of `A_2`. -/
theorem nfiSeq_two_values : #(nfiSeq 2 + nfiSeq 2) = 40 ∧ #(nfiSeq 2 - nfiSeq 2) = 41 ∧
    #(nfiSeq 2) = 12 ∧ intDiam (nfiSeq 2) = 22 := by
  simpa using nfiSeq_even_invariants (l := 1) le_rfl
/-- Concrete invariants of `A_3`. -/
theorem nfiSeq_three_values : #(nfiSeq 3 + nfiSeq 3) = 52 ∧ #(nfiSeq 3 - nfiSeq 3) = 51 ∧
    #(nfiSeq 3) = 15 ∧ intDiam (nfiSeq 3) = 26 := by
  simpa using nfiSeq_odd_invariants (l := 2) (by omega)
/-- Concrete invariants of `A_4`. -/
theorem nfiSeq_four_values : #(nfiSeq 4 + nfiSeq 4) = 56 ∧ #(nfiSeq 4 - nfiSeq 4) = 57 ∧
    #(nfiSeq 4) = 16 ∧ intDiam (nfiSeq 4) = 30 := by
  simpa using nfiSeq_even_invariants (l := 2) (by omega)
/-- Concrete invariants of `A_5`. -/
theorem nfiSeq_five_values : #(nfiSeq 5 + nfiSeq 5) = 68 ∧ #(nfiSeq 5 - nfiSeq 5) = 67 ∧
    #(nfiSeq 5) = 19 ∧ intDiam (nfiSeq 5) = 34 := by
  simpa using nfiSeq_odd_invariants (l := 3) (by omega)
/-- Concrete invariants of `A_6`. -/
theorem nfiSeq_six_values : #(nfiSeq 6 + nfiSeq 6) = 72 ∧ #(nfiSeq 6 - nfiSeq 6) = 73 ∧
    #(nfiSeq 6) = 20 ∧ intDiam (nfiSeq 6) = 38 := by
  simpa using nfiSeq_even_invariants (l := 3) (by omega)
/-- Concrete invariants of `A_7`. -/
theorem nfiSeq_seven_values : #(nfiSeq 7 + nfiSeq 7) = 84 ∧ #(nfiSeq 7 - nfiSeq 7) = 83 ∧
    #(nfiSeq 7) = 23 ∧ intDiam (nfiSeq 7) = 42 := by
  simpa using nfiSeq_odd_invariants (l := 4) (by omega)

/-! ### General Non-Filling-In Construction and MDTS Interpolation -/

/-- General odd-indexed non-filling-in sequence `A_{2k+1}` built from fringe sets `L, R ⊆ [0, n]`
and interval parameter `m ≥ n`. -/
def nfiGenOdd (L R : Finset ℤ) (n m : ℕ) : ℕ → Finset ℤ
  | 0 => L ∪ Icc (n : ℤ) m ∪ R.image (fun r ↦ (m : ℤ) + n - r)
  | k + 1 => nfiGenOdd L R n m k ∪ R.image (fun r ↦ (m : ℤ) + ((k + 2 : ℕ) : ℤ) * n - r)

/-- Definitional equality for `nfiGenOdd` at index `0`. -/
theorem nfiGenOdd_zero (L R : Finset ℤ) (n m : ℕ) :
    nfiGenOdd L R n m 0 = L ∪ Icc (n : ℤ) m ∪ R.image (fun r ↦ (m : ℤ) + n - r) := rfl

/-- Definitional equality for `nfiGenOdd` at index `k + 1`. -/
theorem nfiGenOdd_succ (L R : Finset ℤ) (n m k : ℕ) :
    nfiGenOdd L R n m (k + 1) =
      nfiGenOdd L R n m k ∪ R.image (fun r ↦ (m : ℤ) + ((k + 2 : ℕ) : ℤ) * n - r) := rfl
private lemma nfiGenOdd_mono {L R : Finset ℤ} {n m : ℕ} :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → nfiGenOdd L R n m k₁ ⊆ nfiGenOdd L R n m k₂ := by
  intro k₁ k₂ hk; induction k₂, hk using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j _ ih => exact Subset.trans ih subset_union_left
private lemma mem_nfiGenOdd_bounds {L R : Finset ℤ} {n m : ℕ}
    (hL : L ⊆ Icc 0 n) (hR : R ⊆ Icc 0 n) (hnm : n ≤ m) :
    ∀ (k : ℕ) {x : ℤ}, x ∈ nfiGenOdd L R n m k →
      0 ≤ x ∧ x ≤ (m : ℤ) + ((k + 1 : ℕ) : ℤ) * n := by
  intro k; induction k with
  | zero =>
    intro x hx; rw [nfiGenOdd_zero] at hx; simp only [mem_union, mem_Icc, mem_image] at hx
    rcases hx with (hx | ⟨h1, h2⟩) | ⟨r, hr, rfl⟩
    · have := mem_Icc.mp (hL hx); omega
    · omega
    · have := mem_Icc.mp (hR hr); omega
  | succ k ih =>
    intro x hx; rw [nfiGenOdd_succ] at hx
    have hkn : ((k + 2 : ℕ) : ℤ) * n = ((k + 1 : ℕ) : ℤ) * n + n := by push_cast; ring
    have hk2 : (0 : ℤ) ≤ ((k + 2 : ℕ) : ℤ) * n :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg n)
    rw [show (k + 1 + 1 : ℕ) = k + 2 by rfl]
    rcases mem_union.mp hx with hx | hx
    · have := ih hx; omega
    · obtain ⟨r, hr, rfl⟩ := mem_image.mp hx; have := mem_Icc.mp (hR hr); omega
private lemma zero_mem_nfiGenOdd {L R : Finset ℤ} {n m : ℕ} (h0L : (0 : ℤ) ∈ L) (k : ℕ) :
    (0 : ℤ) ∈ nfiGenOdd L R n m k :=
  nfiGenOdd_mono (Nat.zero_le k) (mem_union_left _ (mem_union_left _ h0L))
private lemma top_mem_nfiGenOdd {L R : Finset ℤ} {n m : ℕ} (h0R : (0 : ℤ) ∈ R) :
    ∀ k : ℕ, (m : ℤ) + ((k + 1 : ℕ) : ℤ) * n ∈ nfiGenOdd L R n m k
  | 0 => mem_union_right _ (mem_image.mpr ⟨0, h0R, by push_cast; ring⟩)
  | k + 1 => mem_union_right _ (mem_image.mpr ⟨0, h0R, by push_cast; ring⟩)
private lemma step_base_mem_nfiGenOdd {L R : Finset ℤ} {n m : ℕ}
    (hnm : n ≤ m) (hnR : (n : ℤ) ∈ R) :
    ∀ k : ℕ, (m : ℤ) + (k : ℤ) * n ∈ nfiGenOdd L R n m k
  | 0 => mem_union_left _ (mem_union_right _ (mem_Icc.mpr ⟨by omega, by ring_nf; exact le_rfl⟩))
  | k + 1 => mem_union_right _ (mem_image.mpr ⟨n, hnR, by push_cast; ring⟩)
private lemma intDiam_nfiGenOdd {L R : Finset ℤ} {n m : ℕ}
    (hL : L ⊆ Icc 0 n) (hR : R ⊆ Icc 0 n) (h0L : (0 : ℤ) ∈ L) (h0R : (0 : ℤ) ∈ R)
    (hnm : n ≤ m) (k : ℕ) :
    intDiam (nfiGenOdd L R n m k) = (m : ℤ) + ((k + 1 : ℕ) : ℤ) * n := by
  have h := intDiam_eq_of_bounds (zero_mem_nfiGenOdd h0L k) (top_mem_nfiGenOdd h0R k)
    (fun x hx ↦ (mem_nfiGenOdd_bounds hL hR hnm k hx).1)
    (fun x hx ↦ (mem_nfiGenOdd_bounds hL hR hnm k hx).2); omega
private lemma mem_nfiGenOdd_lt_n_imp {L R : Finset ℤ} {n m : ℕ}
    (hR : R ⊆ Icc 0 n) (hnm : n ≤ m) :
    ∀ (k : ℕ) {b : ℤ}, b ∈ nfiGenOdd L R n m k → b < n → b ∈ L := by
  intro k; induction k with
  | zero =>
    intro b hb hbn; rw [nfiGenOdd_zero] at hb; simp only [mem_union, mem_Icc, mem_image] at hb
    rcases hb with (hb | ⟨h1, _⟩) | ⟨r, hr, rfl⟩ <;>
      [exact hb; omega; (have := mem_Icc.mp (hR hr); omega)]
  | succ k ih =>
    intro b hb hbn; rw [nfiGenOdd_succ] at hb
    rcases mem_union.mp hb with hb | hb
    · exact ih hb hbn
    · obtain ⟨r, hr, rfl⟩ := mem_image.mp hb; rcases mem_Icc.mp (hR hr) with ⟨hr0, hrn⟩
      have hnm' : (n : ℤ) ≤ m := Int.ofNat_le.mpr hnm
      have hk2 : ((k + 2 : ℕ) : ℤ) * n = (k : ℤ) * n + 2 * n := by
        rw [Nat.cast_add, Nat.cast_ofNat]; ring
      have hkn0 : (0 : ℤ) ≤ (k : ℤ) * n :=
        Int.mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg n)
      omega
private lemma mem_nfiGenOdd_gt_prev_imp {L R : Finset ℤ} {n m : ℕ}
    (hL : L ⊆ Icc 0 n) (hR : R ⊆ Icc 0 n) (hnm : n ≤ m) (k : ℕ) {a : ℤ}
    (ha : a ∈ nfiGenOdd L R n m k) (hgt : (m : ℤ) + (k : ℤ) * n < a) :
    ∃ r ∈ R, a = (m : ℤ) + ((k + 1 : ℕ) : ℤ) * n - r := by
  cases k with
  | zero =>
    rw [nfiGenOdd_zero] at ha; simp only [mem_union, mem_Icc, mem_image] at ha
    rcases ha with (ha | ⟨_, h2⟩) | ⟨r, hr, rfl⟩
    · have := mem_Icc.mp (hL ha); omega
    · omega
    · exact ⟨r, hr, by push_cast; ring⟩
  | succ k =>
    rw [nfiGenOdd_succ] at ha
    have hkn : ((k + 2 : ℕ) : ℤ) * n = ((k + 1 : ℕ) : ℤ) * n + n := by push_cast; ring
    rcases mem_union.mp ha with ha | ha
    · have := (mem_nfiGenOdd_bounds hL hR hnm k ha).2; omega
    · obtain ⟨r, hr, rfl⟩ := mem_image.mp ha
      exact ⟨r, hr, by rw [show (k + 1 + 1 : ℕ) = k + 2 by rfl]⟩
private lemma not_mem_nfiGenOdd_sub {L R : Finset ℤ} {n m : ℕ}
    (hL : L ⊆ Icc 0 n) (hR : R ⊆ Icc 0 n) (hnm : n ≤ m) (k : ℕ) {t : ℤ}
    (htn : t ≤ (n : ℤ) - 1) (htLR : t ∉ L + R) :
    (m : ℤ) + ((k + 1 : ℕ) : ℤ) * n - t ∉ nfiGenOdd L R n m k - nfiGenOdd L R n m k := by
  intro hmem; obtain ⟨a, ha, b, hb, hab⟩ := mem_sub.mp hmem
  have hb0 : 0 ≤ b := (mem_nfiGenOdd_bounds hL hR hnm k hb).1
  have hkn : ((k + 1 : ℕ) : ℤ) * n = (k : ℤ) * n + n := by push_cast; ring
  obtain ⟨r, hr, rfl⟩ := mem_nfiGenOdd_gt_prev_imp hL hR hnm k ha (by omega)
  have hr0 : 0 ≤ r := (mem_Icc.mp (hR hr)).1
  exact htLR (mem_add.mpr ⟨b, mem_nfiGenOdd_lt_n_imp hR hnm k hb (by omega), r, hr, by omega⟩)
private lemma nfiGenOdd_add_tail {L R : Finset ℤ} {n m : ℕ}
    (h0R : (0 : ℤ) ∈ R) (hnR : (n : ℤ) ∈ R) (hn1 : 1 ≤ n) (hnm : n ≤ m)
    (hRR : Icc 0 ((n : ℤ) - 1) ⊆ R + R) (k : ℕ) :
    Icc (2 * (m : ℤ) + n) (2 * ((m : ℤ) + ((k + 1 : ℕ) : ℤ) * n)) ⊆
      nfiGenOdd L R n m k + nfiGenOdd L R n m k := by
  intro s hs; rw [mem_Icc] at hs
  by_cases hs0 : s = 2 * (m : ℤ) + n
  · subst hs0
    have hb1 := step_base_mem_nfiGenOdd (L := L) (m := m) (n := n) hnm hnR 0
    have hb2 := top_mem_nfiGenOdd (L := L) (m := m) (n := n) h0R 0
    simp only [Int.natCast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul] at hb1 hb2
    have hsum := add_mem_add (nfiGenOdd_mono (Nat.zero_le k) hb1)
      (nfiGenOdd_mono (Nat.zero_le k) hb2)
    convert hsum using 1; ring
  · obtain ⟨q, rem, hqrem, hrem0, hremn⟩ :
        ∃ q rem : ℤ, q * n + rem = s - (2 * (m : ℤ) + n + 1) ∧ 0 ≤ rem ∧ rem < n :=
      ⟨_, _, by rw [mul_comm]; exact Int.mul_ediv_add_emod _ _,
        Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    have hq0 : 0 ≤ q := by
      by_contra hlt
      have hmul : q * n ≤ (-1) * n :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg n)
      omega
    have hq_hi : q ≤ 2 * (k : ℤ) := by
      by_contra hgt
      have h2 : (2 * (k : ℤ) + 1) * (n : ℤ) ≤ q * n :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg n)
      have h2' : (2 * (k : ℤ) + 1) * (n : ℤ) = 2 * ((k : ℤ) * n) + n := by ring
      have hkn : ((k + 1 : ℕ) : ℤ) * n = (k : ℤ) * n + n := by push_cast; ring
      rw [hkn] at hs; rw [h2'] at h2; omega
    obtain ⟨r₁, hr₁, r₂, hr₂, hr12⟩ :=
      mem_add.mp (hRR (x := (n : ℤ) - 1 - rem) (mem_Icc.mpr ⟨by omega, by omega⟩))
    have hmem_step : ∀ (j : ℕ) (r : ℤ), j ≤ k → r ∈ R →
        (m : ℤ) + ((j + 1 : ℕ) : ℤ) * n - r ∈ nfiGenOdd L R n m k := by
      intro j r hj hr; refine nfiGenOdd_mono hj ?_
      cases j with
      | zero => exact mem_union_right _ (mem_image.mpr ⟨r, hr, by push_cast; ring⟩)
      | succ j' => exact mem_union_right _ (mem_image.mpr ⟨r, hr, by push_cast; ring⟩)
    rcases Int.even_or_odd' q with ⟨j, rfl | rfl⟩
    · obtain ⟨jn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
      have hmul2 : (2 * (jn : ℤ)) * n = 2 * ((jn : ℤ) * n) := by ring
      rw [hmul2] at hqrem
      refine mem_add.mpr ⟨_, hmem_step jn r₁ (by omega) hr₁,
        _, hmem_step jn r₂ (by omega) hr₂, ?_⟩
      calc ((m : ℤ) + ((jn + 1 : ℕ) : ℤ) * n - r₁) +
              ((m : ℤ) + ((jn + 1 : ℕ) : ℤ) * n - r₂)
          = 2 * (m : ℤ) + 2 * ((jn : ℤ) * n) + 2 * n - (r₁ + r₂) := by push_cast; ring
        _ = s := by rw [hr12]; omega
    · obtain ⟨jn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
      have hmul3 : (2 * (jn : ℤ) + 1) * n = 2 * ((jn : ℤ) * n) + n := by ring
      rw [hmul3] at hqrem
      refine mem_add.mpr ⟨_, hmem_step jn r₁ (by omega) hr₁,
        _, hmem_step (jn + 1) r₂ (by omega) hr₂, ?_⟩
      calc ((m : ℤ) + ((jn + 1 : ℕ) : ℤ) * n - r₁) +
              ((m : ℤ) + ((jn + 1 + 1 : ℕ) : ℤ) * n - r₂)
          = 2 * (m : ℤ) + 2 * ((jn : ℤ) * n) + 3 * n - (r₁ + r₂) := by push_cast; ring
        _ = s := by rw [hr12]; omega
private lemma nfiGenOdd_isMSTD_of_gap {L R : Finset ℤ} {n m : ℕ}
    (hL : L ⊆ Icc 0 n) (hR : R ⊆ Icc 0 n) (h0L : (0 : ℤ) ∈ L) (hnL : (n : ℤ) ∈ L)
    (h0R : (0 : ℤ) ∈ R) (hnR : (n : ℤ) ∈ R) (hn1 : 1 ≤ n) (hnm : n ≤ m)
    (hRR : Icc 0 ((n : ℤ) - 1) ⊆ R + R)
    (hgap : (Icc 0 ((n : ℤ) - 1) \ (L + L)).card +
      (Icc ((n : ℤ) + 1) (2 * (m : ℤ) + n - 1) \
        (nfiGenOdd L R n m 0 + nfiGenOdd L R n m 0)).card <
      2 * (Icc 0 ((n : ℤ) - 1) \ (L + R)).card)
    (k : ℕ) : IsMSTD (nfiGenOdd L R n m k) := by
  set A := nfiGenOdd L R n m k; set M : ℤ := (m : ℤ) + ((k + 1 : ℕ) : ℤ) * n
  have hc0 : (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) * n :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg n)
  have hadd_sub : A + A ⊆ Icc 0 (2 * M) := fun s hs ↦ by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hs
    have bx := mem_nfiGenOdd_bounds hL hR hnm k hx; have by' := mem_nfiGenOdd_bounds hL hR hnm k hy
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hsub_sub : A - A ⊆ Icc (-M) M := fun d hd ↦ by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hd
    have bx := mem_nfiGenOdd_bounds hL hR hnm k hx; have by' := mem_nfiGenOdd_bounds hL hR hnm k hy
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hmiss_add : Icc 0 (2 * M) \ (A + A) ⊆
      (Icc 0 ((n : ℤ) - 1) \ (L + L)) ∪
        (Icc ((n : ℤ) + 1) (2 * (m : ℤ) + n - 1) \
          (nfiGenOdd L R n m 0 + nfiGenOdd L R n m 0)) := by
    intro s hs; rw [mem_sdiff, mem_Icc] at hs; rcases hs with ⟨⟨hs0, hsM⟩, hsA⟩
    by_cases hsn : s ≤ n
    · by_cases hsn' : s = n
      · subst hsn'
        exact absurd (add_mem_add
          (nfiGenOdd_mono (Nat.zero_le k) (mem_union_left _ (mem_union_left _ h0L)))
          (nfiGenOdd_mono (Nat.zero_le k) (mem_union_left _ (mem_union_left _ hnL))))
          (by simpa using hsA)
      · refine mem_union_left _ (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hs0, by omega⟩, fun hLL ↦ hsA ?_⟩)
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hLL
        exact add_mem_add
          (nfiGenOdd_mono (Nat.zero_le k) (mem_union_left _ (mem_union_left _ ha)))
          (nfiGenOdd_mono (Nat.zero_le k) (mem_union_left _ (mem_union_left _ hb)))
    · by_cases hs2m : s ≤ 2 * (m : ℤ) + n - 1
      · refine mem_union_right _ (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, hs2m⟩, fun h0 ↦ hsA ?_⟩)
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp h0
        exact add_mem_add (nfiGenOdd_mono (Nat.zero_le k) ha) (nfiGenOdd_mono (Nat.zero_le k) hb)
      · exact absurd (nfiGenOdd_add_tail h0R hnR hn1 hnm hRR k
          (mem_Icc.mpr ⟨by omega, hsM⟩)) hsA
  have hadd_card : #(Icc 0 (2 * M)) ≤ #(A + A) +
      (Icc 0 ((n : ℤ) - 1) \ (L + L)).card +
      (Icc ((n : ℤ) + 1) (2 * (m : ℤ) + n - 1) \
        (nfiGenOdd L R n m 0 + nfiGenOdd L R n m 0)).card := by
    have h1 := card_sdiff_add_card_eq_card hadd_sub
    have h2 := le_trans (card_le_card hmiss_add) (card_union_le _ _); omega
  set S := Icc 0 ((n : ℤ) - 1) \ (L + R)
  have hpos_sub : S.image (fun t ↦ M - t) ⊆ Icc (-M) M \ (A - A) := fun d hd ↦ by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd; rw [mem_sdiff, mem_Icc] at ht
    exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      not_mem_nfiGenOdd_sub hL hR hnm k ht.1.2 ht.2⟩
  have hneg_sub : S.image (fun t ↦ -(M - t)) ⊆ Icc (-M) M \ (A - A) := fun d hd ↦ by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd; rw [mem_sdiff, mem_Icc] at ht
    refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, fun hmem ↦ ?_⟩
    obtain ⟨a, ha, b, hb, hab⟩ := mem_sub.mp hmem
    exact not_mem_nfiGenOdd_sub hL hR hnm k ht.1.2 ht.2
      (mem_sub.mpr ⟨b, hb, a, ha, by omega⟩)
  have hdisj_pn : Disjoint (S.image (fun t ↦ M - t)) (S.image (fun t ↦ -(M - t))) := by
    rw [disjoint_left]; intro d hd1 hd2
    obtain ⟨t1, ht1, rfl⟩ := mem_image.mp hd1; obtain ⟨t2, ht2, _⟩ := mem_image.mp hd2
    have := mem_Icc.mp (mem_sdiff.mp ht1).1; have := mem_Icc.mp (mem_sdiff.mp ht2).1; omega
  have hsub_card : #(A - A) + 2 * #S ≤ #(Icc 0 (2 * M)) := by
    have h1 : #(S.image (fun t ↦ M - t) ∪ S.image (fun t ↦ -(M - t))) ≤
        #(Icc (-M) M \ (A - A)) := card_le_card (union_subset hpos_sub hneg_sub)
    rw [card_union_of_disjoint hdisj_pn, card_image_of_injective _ (fun _ _ h ↦ by omega),
      card_image_of_injective _ (fun _ _ h ↦ by omega)] at h1
    have h2 := card_sdiff_add_card_eq_card hsub_sub
    have h3 : (#(Icc (-M) M) : ℤ) = 2 * M + 1 := by rw [Int.card_Icc_of_le _ _ (by omega)]; ring
    have h4 : (#(Icc 0 (2 * M)) : ℤ) = 2 * M + 1 := by
      rw [Int.card_Icc_of_le _ _ (by omega)]; ring
    omega
  rw [isMSTD_iff]; omega
private lemma zero_mem_of_Icc_sub_add {S : Finset ℤ} {n : ℕ} (hn1 : 1 ≤ n)
    (hS : S ⊆ Icc 0 n) (hSS : Icc 0 ((n : ℤ) - 1) ⊆ S + S) : (0 : ℤ) ∈ S := by
  obtain ⟨a, ha, b, hb, _⟩ := mem_add.mp (hSS (mem_Icc.mpr ⟨le_rfl, by omega⟩))
  have ha0 := (mem_Icc.mp (hS ha)).1; have hb0 := (mem_Icc.mp (hS hb)).1
  have ha_eq : a = 0 := by omega
  rwa [← ha_eq]
private lemma one_le_of_not_Icc_sub {n : ℕ} {T : Finset ℤ}
    (hnot : ¬ Icc 0 ((n : ℤ) - 1) ⊆ T) : 1 ≤ n := by
  by_contra hn0; obtain rfl : n = 0 := by omega
  exact hnot (fun x hx ↦ by rw [mem_Icc] at hx; omega)
private lemma nfiGenOdd_structural {L R : Finset ℤ} {n m : ℕ}
    (hL : L ⊆ Icc 0 n) (hR : R ⊆ Icc 0 n) (h0L : (0 : ℤ) ∈ L) (h0R : (0 : ℤ) ∈ R)
    (hn1 : 1 ≤ n) (hnm : n ≤ m) :
    (∀ k : ℕ, nfiGenOdd L R n m k ⊂ nfiGenOdd L R n m (k + 1)) ∧
      (∀ k : ℕ, intDiam (nfiGenOdd L R n m (k + 1)) = intDiam (nfiGenOdd L R n m k) + n) ∧
      IsNonFillingIn (fun k ↦ nfiGenOdd L R n m (k - 1)) := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · rw [nfiGenOdd_succ, ssubset_iff_of_subset subset_union_left]
    refine ⟨(m : ℤ) + ((k + 2 : ℕ) : ℤ) * n, mem_union_right _ (mem_image.mpr ⟨0, h0R, by ring⟩),
      fun hmem ↦ ?_⟩
    have := (mem_nfiGenOdd_bounds hL hR hnm k hmem).2
    have hkn : ((k + 2 : ℕ) : ℤ) * n = ((k + 1 : ℕ) : ℤ) * n + n := by push_cast; ring
    omega
  · rw [intDiam_nfiGenOdd hL hR h0L h0R hnm k, intDiam_nfiGenOdd hL hR h0L h0R hnm (k + 1)]
    push_cast; ring
  · apply isNonFillingIn_of_step_strict_above (fun i _ ↦ nfiGenOdd_mono (by omega))
    intro i hi y hy hy_not b hb
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [Nat.succ_eq_add_one] at hy hy_not hb
    rw [show j + 1 + 1 - 1 = j + 1 by omega] at hy
    rw [show j + 1 - 1 = j by omega] at hy_not hb
    have hb_le := (mem_nfiGenOdd_bounds hL hR hnm j hb).2
    rw [nfiGenOdd_succ] at hy
    rcases mem_union.mp hy with hy' | hy'
    · exact absurd hy' hy_not
    · obtain ⟨r, hr, rfl⟩ := mem_image.mp hy'
      have hrn := (mem_Icc.mp (hR hr)).2
      have hkn : ((j + 2 : ℕ) : ℤ) * n = ((j + 1 : ℕ) : ℤ) * n + n := by push_cast; ring
      by_cases hrn' : r = n
      · subst hrn'
        have heq : (m : ℤ) + ((j + 2 : ℕ) : ℤ) * n - n =
            (m : ℤ) + ((j + 1 : ℕ) : ℤ) * n := by omega
        rw [heq] at hy_not; exact absurd (top_mem_nfiGenOdd h0R j) hy_not
      · omega

/-- General non-filling-in MSTD construction theorem: given `L, R ⊆ [0, n]` with `n ∈ L, R`,
`[0, n - 1] ⊆ L + L`, `[0, n - 1] ⊆ R + R`, `[0, n - 1] ⊈ R + L`, and `m ≥ n` such that
`[n + 1, 2m + n - 1] \ ([n, m] + A_1)` has at most one element, `0 ∈ L, R` and `nfiGenOdd L R n m`
consists of MSTD sets with strict inclusions, diameter step `n`, and `IsNonFillingIn`. -/
theorem nfi_method2_theorem (L R : Finset ℤ) (n m : ℕ)
    (hL : L ⊆ Icc 0 n) (hR : R ⊆ Icc 0 n) (hnL : (n : ℤ) ∈ L) (hnR : (n : ℤ) ∈ R)
    (hLL : Icc 0 ((n : ℤ) - 1) ⊆ L + L) (hRR : Icc 0 ((n : ℤ) - 1) ⊆ R + R)
    (hRL : ¬ Icc 0 ((n : ℤ) - 1) ⊆ R + L) (hnm : n ≤ m)
    (hfill : (Icc ((n : ℤ) + 1) (2 * (m : ℤ) + n - 1) \
      (Icc (n : ℤ) m + nfiGenOdd L R n m 0)).card ≤ 1) :
    ((0 : ℤ) ∈ L ∧ (0 : ℤ) ∈ R) ∧
      (∀ k : ℕ, IsMSTD (nfiGenOdd L R n m k)) ∧
      (∀ k : ℕ, nfiGenOdd L R n m k ⊂ nfiGenOdd L R n m (k + 1)) ∧
      (∀ k : ℕ, intDiam (nfiGenOdd L R n m (k + 1)) = intDiam (nfiGenOdd L R n m k) + n) ∧
      IsNonFillingIn (fun k ↦ nfiGenOdd L R n m (k - 1)) := by
  have hn1 : 1 ≤ n := one_le_of_not_Icc_sub hRL
  have h0L : (0 : ℤ) ∈ L := zero_mem_of_Icc_sub_add hn1 hL hLL
  have h0R : (0 : ℤ) ∈ R := zero_mem_of_Icc_sub_add hn1 hR hRR
  have hgap : (Icc 0 ((n : ℤ) - 1) \ (L + L)).card +
      (Icc ((n : ℤ) + 1) (2 * (m : ℤ) + n - 1) \
        (nfiGenOdd L R n m 0 + nfiGenOdd L R n m 0)).card <
      2 * (Icc 0 ((n : ℤ) - 1) \ (L + R)).card := by
    have h1 : (Icc 0 ((n : ℤ) - 1) \ (L + L)).card = 0 :=
      card_eq_zero.mpr (sdiff_eq_empty_iff_subset.mpr hLL)
    have hsub_add : Icc (n : ℤ) m + nfiGenOdd L R n m 0 ⊆
        nfiGenOdd L R n m 0 + nfiGenOdd L R n m 0 := fun s hs ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hs
      exact add_mem_add (mem_union_left _ (mem_union_right _ ha)) hb
    have h2 : (Icc ((n : ℤ) + 1) (2 * (m : ℤ) + n - 1) \
        (nfiGenOdd L R n m 0 + nfiGenOdd L R n m 0)).card ≤ 1 :=
      le_trans (card_le_card (sdiff_subset_sdiff_right _ hsub_add)) hfill
    have h3 : 1 ≤ (Icc 0 ((n : ℤ) - 1) \ (L + R)).card := by
      by_contra hlt
      have h0 : (Icc 0 ((n : ℤ) - 1) \ (L + R)).card = 0 := by omega
      rw [card_eq_zero, sdiff_eq_empty_iff_subset] at h0
      apply hRL; intro x hx; obtain ⟨l, hl, r, hr, rfl⟩ := mem_add.mp (h0 hx)
      exact mem_add.mpr ⟨r, hr, l, hl, by ring⟩
    omega
  obtain ⟨hchain, hdiam, hnfi⟩ := nfiGenOdd_structural hL hR h0L h0R hn1 hnm
  exact ⟨⟨h0L, h0R⟩, nfiGenOdd_isMSTD_of_gap hL hR h0L hnL h0R hnR hn1 hnm hRR hgap,
    hchain, hdiam, hnfi⟩
private lemma suitable_m_of_two_mul_le {L R : Finset ℤ} {n m : ℕ}
    (h0L : (0 : ℤ) ∈ L) (hnL : (n : ℤ) ∈ L) (h0R : (0 : ℤ) ∈ R) (hnR : (n : ℤ) ∈ R)
    (h2nm : 2 * n ≤ m) :
    (Icc ((n : ℤ) + 1) (2 * (m : ℤ) + n - 1) \
      (Icc (n : ℤ) m + nfiGenOdd L R n m 0)).card ≤ 1 := by
  have hsub : Icc ((n : ℤ) + 1) (2 * (m : ℤ) + n - 1) ⊆
      Icc (n : ℤ) m + nfiGenOdd L R n m 0 := by
    intro s hs; rw [mem_Icc] at hs; have hnm : n ≤ m := by omega
    have h0A : (0 : ℤ) ∈ nfiGenOdd L R n m 0 := zero_mem_nfiGenOdd h0L 0
    have hnA : (n : ℤ) ∈ nfiGenOdd L R n m 0 := mem_union_left _ (mem_union_left _ hnL)
    have hmA : (m : ℤ) ∈ nfiGenOdd L R n m 0 := by
      simpa using step_base_mem_nfiGenOdd (L := L) hnm hnR 0
    have hmnA : (m : ℤ) + n ∈ nfiGenOdd L R n m 0 := by
      simpa using top_mem_nfiGenOdd (L := L) (m := m) (n := n) h0R 0
    by_cases h1 : s ≤ m
    · exact mem_add.mpr ⟨s, mem_Icc.mpr ⟨by omega, h1⟩, 0, h0A, by ring⟩
    · by_cases h2 : s ≤ (m : ℤ) + n
      · exact mem_add.mpr ⟨s - n, mem_Icc.mpr ⟨by omega, by omega⟩, n, hnA, by ring⟩
      · by_cases h3 : s ≤ 2 * (m : ℤ)
        · exact mem_add.mpr ⟨s - m, mem_Icc.mpr ⟨by omega, by omega⟩, m, hmA, by ring⟩
        · exact mem_add.mpr ⟨s - ((m : ℤ) + n), mem_Icc.mpr ⟨by omega, by omega⟩,
            (m : ℤ) + n, hmnA, by ring⟩
  rw [sdiff_eq_empty_iff_subset.mpr hsub, card_empty]; omega

/-- Existence of a suitable parameter `m ≥ n` (`m = 2 * n`) satisfying the sumset fill condition
in the non-filling-in construction. -/
theorem exists_suitable_m_nfi (L R : Finset ℤ) (n : ℕ)
    (hL : L ⊆ Icc 0 n) (hR : R ⊆ Icc 0 n) (hnL : (n : ℤ) ∈ L) (hnR : (n : ℤ) ∈ R)
    (hLL : Icc 0 ((n : ℤ) - 1) ⊆ L + L) (hRR : Icc 0 ((n : ℤ) - 1) ⊆ R + R) :
    ∃ m : ℕ, n ≤ m ∧
      (Icc ((n : ℤ) + 1) (2 * (m : ℤ) + n - 1) \
        (Icc (n : ℤ) m + nfiGenOdd L R n m 0)).card ≤ 1 := by
  refine ⟨2 * n, by omega, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · exact suitable_m_of_two_mul_le hnL hnL hnR hnR le_rfl
  · exact suitable_m_of_two_mul_le (zero_mem_of_Icc_sub_add hn1 hL hLL) hnL
      (zero_mem_of_Icc_sub_add hn1 hR hRR) hnR le_rfl

/-- General MDTS interpolation theorem: adjoining `x ∈ A_{2k+1} \ A_{2k-1}` below `max A_{2k+1}`
produces an MDTS set `insert x A_{2k-1}` strictly between `A_{2k-1}` and `A_{2k+1}` whenever new
differences outnumber new sums plus the prior sum-difference excess. -/
theorem nfi_mdts_interpolation (L R : Finset ℤ) (n m k : ℕ) (hk : 1 ≤ k)
    (hL : L ⊆ Icc 0 n) (hR : R ⊆ Icc 0 n) (h0R : (0 : ℤ) ∈ R) (hn1 : 1 ≤ n) (hnm : n ≤ m)
    (x : ℤ) (hx_mem : x ∈ nfiGenOdd L R n m k)
    (hx_not : x ∉ nfiGenOdd L R n m (k - 1))
    (hx_lt : x < (m : ℤ) + ((k + 1 : ℕ) : ℤ) * n)
    (hnew : #(nfiGenOdd L R n m (k - 1) + nfiGenOdd L R n m (k - 1)) +
      #(((nfiGenOdd L R n m (k - 1)).image (fun b ↦ b + x)) \
        (nfiGenOdd L R n m (k - 1) + nfiGenOdd L R n m (k - 1))) + 1 <
      #(nfiGenOdd L R n m (k - 1) - nfiGenOdd L R n m (k - 1)) +
      2 * #(((nfiGenOdd L R n m (k - 1)).image (fun b ↦ x - b)) \
        (nfiGenOdd L R n m (k - 1) - nfiGenOdd L R n m (k - 1)))) :
    nfiGenOdd L R n m (k - 1) ⊂ insert x (nfiGenOdd L R n m (k - 1)) ∧
      insert x (nfiGenOdd L R n m (k - 1)) ⊂ nfiGenOdd L R n m k ∧
      IsMDTS (insert x (nfiGenOdd L R n m (k - 1))) := by
  set B := nfiGenOdd L R n m (k - 1)
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hk0 : ((k - 1 + 1 : ℕ) : ℤ) * n = (k : ℤ) * n := by
    have : ((k - 1 + 1 : ℕ) : ℤ) = k := by omega
    rw [this]
  have hk2 : ((k - 1 + 2 : ℕ) : ℤ) * n = (k : ℤ) * n + n := by
    have : ((k - 1 + 2 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
    rw [this]; ring
  have hk1 : ((k + 1 : ℕ) : ℤ) * n = (k : ℤ) * n + n := by push_cast; ring
  have hb_lt : ∀ b ∈ B, b < x := by
    intro b hb
    have hb_le := (mem_nfiGenOdd_bounds hL hR hnm (k - 1) hb).2; rw [hk0] at hb_le
    have hx' : x ∈ nfiGenOdd L R n m (k - 1 + 1) := by rwa [hk_eq]
    rw [nfiGenOdd_succ] at hx'
    rcases mem_union.mp hx' with hxB | hxR
    · exact absurd hxB hx_not
    · obtain ⟨r, hr, rfl⟩ := mem_image.mp hxR
      have hrn := (mem_Icc.mp (hR hr)).2
      by_cases hrn' : r = n
      · subst hrn'
        have htop := top_mem_nfiGenOdd (L := L) (m := m) (n := n) h0R (k - 1)
        rw [hk0] at htop; rw [hk2] at hx_not
        have heq : (m : ℤ) + ((k : ℤ) * n + n) - n = (m : ℤ) + (k : ℤ) * n := by ring
        rw [heq] at hx_not; exact absurd htop hx_not
      · rw [hk2]; omega
  have hne : B.Nonempty := ⟨(m : ℤ) + ((k - 1 + 1 : ℕ) : ℤ) * n, top_mem_nfiGenOdd h0R (k - 1)⟩
  refine ⟨ssubset_insert hx_not, ?_, ?_⟩
  · rw [ssubset_iff_of_subset (insert_subset_iff.mpr ⟨hx_mem, nfiGenOdd_mono (by omega)⟩)]
    refine ⟨(m : ℤ) + ((k + 1 : ℕ) : ℤ) * n, top_mem_nfiGenOdd h0R k, fun hmem ↦ ?_⟩
    rcases mem_insert.mp hmem with heq | hB <;>
      [omega; (have := (mem_nfiGenOdd_bounds hL hR hnm (k - 1) hB).2; omega)]
  · rw [isMDTS_iff, card_insert_add_of_lt hb_lt, card_insert_sub_of_lt hne hb_lt]; exact hnew

/-! ### Generalized Missing-Sum Condition and Slowest-Growing Sequence -/

/-- Generalized non-filling-in MSTD theorem: replacing `[0, n - 1] ⊆ L + L` by
`#([0, n - 1] \ (L + L)) < 2 * #([0, n - 1] \ (L + R))` (with `0 ∈ L` and middle-sum coverage)
yields an MSTD sequence with strict inclusions, diameter step `n`, and `IsNonFillingIn`. -/
theorem nfi_generalized_theorem (L R : Finset ℤ) (n m : ℕ)
    (hL : L ⊆ Icc 0 n) (hR : R ⊆ Icc 0 n) (h0L : (0 : ℤ) ∈ L) (hnL : (n : ℤ) ∈ L)
    (hnR : (n : ℤ) ∈ R) (hRR : Icc 0 ((n : ℤ) - 1) ⊆ R + R)
    (hgen : (Icc 0 ((n : ℤ) - 1) \ (L + L)).card <
      2 * (Icc 0 ((n : ℤ) - 1) \ (L + R)).card)
    (hnm : n ≤ m)
    (hmid : Icc ((n : ℤ) + 1) (2 * (m : ℤ) + n - 1) ⊆
      nfiGenOdd L R n m 0 + nfiGenOdd L R n m 0) :
    (∀ k : ℕ, IsMSTD (nfiGenOdd L R n m k)) ∧
      (∀ k : ℕ, nfiGenOdd L R n m k ⊂ nfiGenOdd L R n m (k + 1)) ∧
      (∀ k : ℕ, intDiam (nfiGenOdd L R n m (k + 1)) = intDiam (nfiGenOdd L R n m k) + n) ∧
      IsNonFillingIn (fun k ↦ nfiGenOdd L R n m (k - 1)) := by
  have hn1 : 1 ≤ n := by
    by_contra hn0; obtain rfl : n = 0 := by omega
    have hempty : Icc (0 : ℤ) (-1) = ∅ := by decide
    simp only [Int.natCast_zero, zero_sub, hempty, empty_sdiff, card_empty] at hgen; omega
  have h0R : (0 : ℤ) ∈ R := zero_mem_of_Icc_sub_add hn1 hR hRR
  have hgap : (Icc 0 ((n : ℤ) - 1) \ (L + L)).card +
      (Icc ((n : ℤ) + 1) (2 * (m : ℤ) + n - 1) \
        (nfiGenOdd L R n m 0 + nfiGenOdd L R n m 0)).card <
      2 * (Icc 0 ((n : ℤ) - 1) \ (L + R)).card := by
    rw [sdiff_eq_empty_iff_subset.mpr hmid, card_empty]; omega
  obtain ⟨hchain, hdiam, hnfi⟩ := nfiGenOdd_structural hL hR h0L h0R hn1 hnm
  exact ⟨nfiGenOdd_isMSTD_of_gap hL hR h0L hnL h0R hnR hn1 hnm hRR hgap, hchain, hdiam, hnfi⟩

/-- Left fringe set `L = {0, 1, 3, 7}` for the slowest-growing non-filling-in sequence. -/
def slowL : Finset ℤ := {0, 1, 3, 7}
/-- Right fringe set `R = {0, 1, 2, 4, 7}` for the slowest-growing non-filling-in sequence. -/
def slowR : Finset ℤ := {0, 1, 2, 4, 7}
/-- Slowest-growing alternating non-filling-in sequence (`n = 7, m = 8`). -/
def slowNfiSeq (i : ℕ) : Finset ℤ :=
  if i = 0 then slowL
  else if Even i then
    insert (7 * ((i / 2 : ℕ) : ℤ) + 11)
      (insert (7 * ((i / 2 : ℕ) : ℤ) + 13) (nfiGenOdd slowL slowR 7 8 (i / 2 - 1)))
  else nfiGenOdd slowL slowR 7 8 ((i + 1) / 2 - 1)
/-- Definitional equality unfolding `slowNfiSeq`. -/
theorem slowNfiSeq_def (i : ℕ) :
    slowNfiSeq i =
      if i = 0 then slowL
      else if Even i then
        insert (7 * ((i / 2 : ℕ) : ℤ) + 11)
          (insert (7 * ((i / 2 : ℕ) : ℤ) + 13) (nfiGenOdd slowL slowR 7 8 (i / 2 - 1)))
      else nfiGenOdd slowL slowR 7 8 ((i + 1) / 2 - 1) := rfl
/-- Evaluation of `slowNfiSeq` at odd indices `2 * k - 1` (`k ≥ 1`). -/
theorem slowNfiSeq_two_mul_sub_one {k : ℕ} (hk : 1 ≤ k) :
    slowNfiSeq (2 * k - 1) = nfiGenOdd slowL slowR 7 8 (k - 1) := by
  have hodd : ¬ Even (2 * k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [show 2 * m.succ - 1 = 2 * m + 1 by omega]; exact Nat.not_even_two_mul_add_one m
  rw [slowNfiSeq_def, ite_eq_right (by omega), ite_eq_right hodd]; congr 1; omega
/-- Evaluation of `slowNfiSeq` at even indices `2 * k` (`k ≥ 1`). -/
theorem slowNfiSeq_two_mul {k : ℕ} (hk : 1 ≤ k) :
    slowNfiSeq (2 * k) =
      insert (7 * (k : ℤ) + 11)
        (insert (7 * (k : ℤ) + 13) (nfiGenOdd slowL slowR 7 8 (k - 1))) := by
  rw [slowNfiSeq_def, ite_eq_right (by omega), ite_eq_left (even_two_mul k),
    Nat.mul_div_right k (by omega)]
private lemma slowL_sub : slowL ⊆ Icc 0 (7 : ℕ) := by rw [slowL]; decide
private lemma slowR_sub : slowR ⊆ Icc 0 (7 : ℕ) := by rw [slowR]; decide
private lemma slowNfiOdd_zero_eq :
    nfiGenOdd slowL slowR 7 8 0 = {0, 1, 3, 7, 8, 11, 13, 14, 15} := by
  rw [nfiGenOdd_zero, slowL, slowR]; decide
private lemma slow_generalized_params :
    (∀ k : ℕ, IsMSTD (nfiGenOdd slowL slowR 7 8 k)) ∧
      (∀ k : ℕ, nfiGenOdd slowL slowR 7 8 k ⊂ nfiGenOdd slowL slowR 7 8 (k + 1)) ∧
      (∀ k : ℕ, intDiam (nfiGenOdd slowL slowR 7 8 (k + 1)) =
        intDiam (nfiGenOdd slowL slowR 7 8 k) + 7) := by
  have h0L : (0 : ℤ) ∈ slowL := by rw [slowL]; decide
  have h7L : ((7 : ℕ) : ℤ) ∈ slowL := by rw [slowL]; decide
  have h7R : ((7 : ℕ) : ℤ) ∈ slowR := by rw [slowR]; decide
  have hRR : Icc 0 (((7 : ℕ) : ℤ) - 1) ⊆ slowR + slowR := by
    intro d hd
    have hcov : ∀ t ∈ Icc (0 : ℤ) 6,
        ∃ a ∈ ({0, 1, 2, 4, 7} : Finset ℤ), t - a ∈ ({0, 1, 2, 4, 7} : Finset ℤ) := by decide
    obtain ⟨a, ha, hb⟩ := hcov d (by simpa using hd)
    rw [← slowR] at ha hb; exact mem_add.mpr ⟨a, ha, d - a, hb, by ring⟩
  have hgen : (Icc 0 (((7 : ℕ) : ℤ) - 1) \ (slowL + slowL)).card <
      2 * (Icc 0 (((7 : ℕ) : ℤ) - 1) \ (slowL + slowR)).card := by
    have h5 : (5 : ℤ) ∈ Icc 0 (((7 : ℕ) : ℤ) - 1) \ (slowL + slowL) := by
      rw [mem_sdiff]; refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, fun h ↦ ?_⟩
      obtain ⟨a, ha, b, hb, _⟩ := mem_add.mp h
      rw [slowL] at ha hb; simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> omega
    have h1 : (Icc 0 (((7 : ℕ) : ℤ) - 1) \ (slowL + slowL)).card ≤ 1 := by
      have hsub : Icc 0 (((7 : ℕ) : ℤ) - 1) \ (slowL + slowL) ⊆ {5} := by
        intro d hd; rw [mem_sdiff, mem_Icc] at hd
        have hcov : ∀ t ∈ (Icc (0 : ℤ) 6).erase 5,
            ∃ a ∈ ({0, 1, 3, 7} : Finset ℤ), t - a ∈ ({0, 1, 3, 7} : Finset ℤ) := by decide
        by_contra hne
        obtain ⟨a, ha, hb⟩ := hcov d
          (mem_erase.mpr ⟨by simpa using hne, mem_Icc.mpr ⟨hd.1.1, by omega⟩⟩)
        rw [← slowL] at ha hb; exact hd.2 (mem_add.mpr ⟨a, ha, d - a, hb, by ring⟩)
      simpa using card_le_card hsub
    have h2 : (6 : ℤ) ∈ Icc 0 (((7 : ℕ) : ℤ) - 1) \ (slowL + slowR) := by
      rw [mem_sdiff]; refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, fun h ↦ ?_⟩
      obtain ⟨a, ha, b, hb, _⟩ := mem_add.mp h
      rw [slowL] at ha; rw [slowR] at hb; simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl | rfl | rfl <;> omega
    have h2' := Finset.one_le_card.mpr ⟨6, h2⟩; omega
  have hmid : Icc (((7 : ℕ) : ℤ) + 1) (2 * ((8 : ℕ) : ℤ) + 7 - 1) ⊆
      nfiGenOdd slowL slowR 7 8 0 + nfiGenOdd slowL slowR 7 8 0 := by
    intro s hs
    have hcov : ∀ t ∈ Icc (8 : ℤ) 22,
        ∃ a ∈ ({0, 1, 3, 7, 8, 11, 13, 14, 15} : Finset ℤ),
          t - a ∈ ({0, 1, 3, 7, 8, 11, 13, 14, 15} : Finset ℤ) := by decide
    obtain ⟨a, ha, hb⟩ := hcov s (by simpa using hs)
    rw [← slowNfiOdd_zero_eq] at ha hb; exact mem_add.mpr ⟨a, ha, s - a, hb, by ring⟩
  have h := nfi_generalized_theorem slowL slowR 7 8 slowL_sub slowR_sub h0L h7L h7R hRR hgen
    (by omega) hmid
  exact ⟨h.1, h.2.1, fun k ↦ by simpa using h.2.2.1 k⟩
/-- Every odd-indexed set `slowNfiSeq (2 * k - 1)` (`k ≥ 1`) is MSTD. -/
theorem isMSTD_slowNfiSeq_odd {k : ℕ} (hk : 1 ≤ k) : IsMSTD (slowNfiSeq (2 * k - 1)) := by
  rw [slowNfiSeq_two_mul_sub_one hk]; exact slow_generalized_params.1 (k - 1)
private lemma slowNfiOdd_succ {k : ℕ} (hk : 1 ≤ k) :
    nfiGenOdd slowL slowR 7 8 k =
      insert (7 * (k : ℤ) + 11) (insert (7 * (k : ℤ) + 13)
        (insert (7 * (k : ℤ) + 14) (insert (7 * (k : ℤ) + 15)
          (nfiGenOdd slowL slowR 7 8 (k - 1))))) := by
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hk2 : ((k - 1 + 2 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
  nth_rw 1 [← hk1, nfiGenOdd_succ]
  have h0R : (0 : ℤ) ∈ slowR := by rw [slowR]; decide
  have htop : 7 * (k : ℤ) + 8 ∈ nfiGenOdd slowL slowR 7 8 (k - 1) := by
    have h := top_mem_nfiGenOdd (L := slowL) (m := 8) (n := 7) h0R (k - 1)
    have heq : ((8 : ℕ) : ℤ) + ((k - 1 + 1 : ℕ) : ℤ) * ((7 : ℕ) : ℤ) =
        7 * (k : ℤ) + 8 := by rw [hk1]; norm_num; ring
    rwa [heq] at h
  ext x; simp only [mem_union, mem_image, mem_insert]; constructor
  · rintro (hx | ⟨r, hr, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr hx)))
    · have hr' : r ∈ ({0, 1, 2, 4, 7} : Finset ℤ) := hr
      simp only [mem_insert, mem_singleton] at hr'; rw [hk2]
      rcases hr' with rfl | rfl | rfl | rfl | rfl <;>
        [exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num; ring))));
         exact Or.inr (Or.inr (Or.inl (by norm_num; ring)));
         exact Or.inr (Or.inl (by norm_num; ring));
         exact Or.inl (by norm_num; ring);
         (have heq7 : ((8 : ℕ) : ℤ) + ((k : ℤ) + 1) * ((7 : ℕ) : ℤ) - 7 =
              7 * (k : ℤ) + 8 := by norm_num; ring
          rw [heq7]; exact Or.inr (Or.inr (Or.inr (Or.inr htop))))]
  · rw [hk2]; rintro (rfl | rfl | rfl | rfl | hx) <;>
      [exact Or.inr ⟨4, by rw [slowR]; decide, by norm_num; ring⟩;
       exact Or.inr ⟨2, by rw [slowR]; decide, by norm_num; ring⟩;
       exact Or.inr ⟨1, by rw [slowR]; decide, by norm_num; ring⟩;
       exact Or.inr ⟨0, by rw [slowR]; decide, by norm_num; ring⟩; exact Or.inl hx]
/-- Cardinality of `slowNfiSeq (2 * k - 1)` is `4 * k + 5` for `k ≥ 1`. -/
theorem card_slowNfiSeq_odd {k : ℕ} (hk : 1 ≤ k) : #(slowNfiSeq (2 * k - 1)) = 4 * k + 5 := by
  rw [slowNfiSeq_two_mul_sub_one hk]
  induction k, hk using Nat.le_induction with
  | base => rw [Nat.sub_self, slowNfiOdd_zero_eq]; decide
  | succ j hj ih =>
    rw [Nat.add_sub_cancel, slowNfiOdd_succ hj]
    have hlt : ∀ y ∈ nfiGenOdd slowL slowR 7 8 (j - 1), y < 7 * (j : ℤ) + 11 := fun y hy ↦ by
      have := (mem_nfiGenOdd_bounds slowL_sub slowR_sub (by omega) (j - 1) hy).2
      rw [show ((j - 1 + 1 : ℕ) : ℤ) = j by omega] at this; omega
    rw [card_insert4_of_lt (by omega) (by omega) (by omega) hlt, ih]; omega
/-- Cardinality grows by `4` between consecutive MSTD terms of `slowNfiSeq`. -/
theorem slowNfiSeq_odd_card_step {k : ℕ} (hk : 1 ≤ k) :
    #(slowNfiSeq (2 * (k + 1) - 1)) = #(slowNfiSeq (2 * k - 1)) + 4 := by
  rw [card_slowNfiSeq_odd hk, card_slowNfiSeq_odd (by omega)]; omega
/-- Diameter grows by `7` between consecutive MSTD terms of `slowNfiSeq`. -/
theorem slowNfiSeq_odd_intDiam_step {k : ℕ} (hk : 1 ≤ k) :
    intDiam (slowNfiSeq (2 * (k + 1) - 1)) = intDiam (slowNfiSeq (2 * k - 1)) + 7 := by
  rw [slowNfiSeq_two_mul_sub_one hk, slowNfiSeq_two_mul_sub_one (by omega),
    show (k + 1 - 1 : ℕ) = k - 1 + 1 by omega]; exact slow_generalized_params.2.2 (k - 1)
private lemma slowNfiSeq_even_mem_props {k : ℕ} (hk : 1 ≤ k) {x : ℤ}
    (hx : x ∈ slowNfiSeq (2 * k)) :
    (0 ≤ x ∧ x ≤ 7 * (k : ℤ) + 13) ∧ (x ∈ slowL ∨ 7 ≤ x) ∧
      x ≠ 7 * (k : ℤ) + 10 ∧ x ≠ 7 * (k : ℤ) + 12 := by
  rw [slowNfiSeq_two_mul hk] at hx
  rcases mem_insert.mp hx with rfl | hx
  · exact ⟨⟨by omega, by omega⟩, Or.inr (by omega), by omega, by omega⟩
  · rcases mem_insert.mp hx with rfl | hx
    · exact ⟨⟨by omega, by omega⟩, Or.inr (by omega), by omega, by omega⟩
    · have bx := mem_nfiGenOdd_bounds slowL_sub slowR_sub (by omega) (k - 1) hx
      rw [show ((k - 1 + 1 : ℕ) : ℤ) = k by omega] at bx
      refine ⟨⟨bx.1, by omega⟩, ?_, by omega, by omega⟩
      by_cases h7 : x < 7 <;>
        [exact Or.inl (mem_nfiGenOdd_lt_n_imp slowR_sub (by omega) (k - 1) hx h7);
         exact Or.inr (by omega)]
private lemma slowNfiSeq_even_sub_mem {k : ℕ} (hk : 2 ≤ k) {d : ℤ}
    (hd0 : 0 ≤ d) (hdk : d ≤ 7 * (k : ℤ) + 13) (hd9 : d ≠ 7 * (k : ℤ) + 9) :
    d ∈ slowNfiSeq (2 * k) - slowNfiSeq (2 * k) := by
  have hk1 : 1 ≤ k := by omega
  have hB_sub : nfiGenOdd slowL slowR 7 8 (k - 1) ⊆ slowNfiSeq (2 * k) := by
    rw [slowNfiSeq_two_mul hk1]; exact Subset.trans (subset_insert _ _) (subset_insert _ _)
  have h0C : (0 : ℤ) ∈ slowNfiSeq (2 * k) :=
    hB_sub (zero_mem_nfiGenOdd (by rw [slowL]; decide) (k - 1))
  have h1C : (1 : ℤ) ∈ slowNfiSeq (2 * k) :=
    hB_sub (nfiGenOdd_mono (Nat.zero_le _) (mem_union_left _ (mem_union_left _
      (by rw [slowL]; decide))))
  have h3C : (3 : ℤ) ∈ slowNfiSeq (2 * k) :=
    hB_sub (nfiGenOdd_mono (Nat.zero_le _) (mem_union_left _ (mem_union_left _
      (by rw [slowL]; decide))))
  have h11C : 7 * (k : ℤ) + 11 ∈ slowNfiSeq (2 * k) := by
    rw [slowNfiSeq_two_mul hk1]; exact mem_insert_self _ _
  have h13C : 7 * (k : ℤ) + 13 ∈ slowNfiSeq (2 * k) := by
    rw [slowNfiSeq_two_mul hk1]; exact mem_insert_of_mem (mem_insert_self _ _)
  by_cases hd15 : d ≤ 15
  · have h1_eq : nfiGenOdd slowL slowR 7 8 1 =
        {0, 1, 3, 7, 8, 11, 13, 14, 15, 18, 20, 21, 22} := by
      rw [slowNfiOdd_succ le_rfl, Nat.sub_self, slowNfiOdd_zero_eq]; decide
    have hcov15 : ∀ t ∈ Icc (0 : ℤ) 15,
        ∃ b ∈ ({0, 1, 3, 7, 8, 11, 13, 14, 15, 18, 20, 21, 22} : Finset ℤ),
          t + b ∈ ({0, 1, 3, 7, 8, 11, 13, 14, 15, 18, 20, 21, 22} : Finset ℤ) := by decide
    obtain ⟨b, hb, ha⟩ := hcov15 d (mem_Icc.mpr ⟨hd0, hd15⟩); rw [← h1_eq] at ha hb
    exact mem_sub.mpr ⟨d + b, hB_sub (nfiGenOdd_mono (by omega) ha),
      b, hB_sub (nfiGenOdd_mono (by omega) hb), by ring⟩
  · by_cases htop : 7 * (k : ℤ) + 10 ≤ d
    · have hcases : d = 7 * (k : ℤ) + 10 ∨ d = 7 * (k : ℤ) + 11 ∨
          d = 7 * (k : ℤ) + 12 ∨ d = 7 * (k : ℤ) + 13 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact mem_sub.mpr ⟨7 * (k : ℤ) + 13, h13C, 3, h3C, by ring⟩
      · exact mem_sub.mpr ⟨7 * (k : ℤ) + 11, h11C, 0, h0C, by ring⟩
      · exact mem_sub.mpr ⟨7 * (k : ℤ) + 13, h13C, 1, h1C, by ring⟩
      · exact mem_sub.mpr ⟨7 * (k : ℤ) + 13, h13C, 0, h0C, by ring⟩
    · obtain ⟨j, r, hjr, hr0, hr7⟩ : ∃ j r : ℤ, 7 * j + r = d - 2 ∧ 0 ≤ r ∧ r < 7 :=
        ⟨_, _, Int.mul_ediv_add_emod (d - 2) 7,
          Int.emod_nonneg (d - 2) (by omega), Int.emod_lt_of_pos (d - 2) (by omega)⟩
      have hstep_mem : ∀ (t : ℕ) (u : ℤ), t ≤ k - 1 → u ∈ slowR →
          (8 : ℤ) + ((t + 1 : ℕ) : ℤ) * 7 - u ∈ slowNfiSeq (2 * k) := by
        intro t u ht hu; refine hB_sub (nfiGenOdd_mono ht ?_)
        cases t with
        | zero => exact mem_union_right _ (mem_image.mpr ⟨u, hu, by push_cast; ring⟩)
        | succ t' => exact mem_union_right _ (mem_image.mpr ⟨u, hu, by push_cast; ring⟩)
      have hdiff : ∀ (t : ℕ) (u v : ℤ), 1 ≤ t → t ≤ k → u ∈ slowR → v ∈ slowNfiSeq (2 * k) →
          (7 * (t : ℤ) + 8 - u) - v = d → d ∈ slowNfiSeq (2 * k) - slowNfiSeq (2 * k) := by
        intro t u v ht1 htk hu hv huv
        have hm := hstep_mem (t - 1) u (by omega) hu
        rw [show ((t - 1 + 1 : ℕ) : ℤ) = t by omega] at hm
        have hm' : 7 * (t : ℤ) + 8 - u ∈ slowNfiSeq (2 * k) := by convert hm using 1; ring
        exact mem_sub.mpr ⟨_, hm', v, hv, huv⟩
      have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
      rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨in_nat, hin⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (k : ℤ) - j)
        have hi_mem : 7 * (in_nat : ℤ) + 11 ∈ slowNfiSeq (2 * k) := by
          have hm := hstep_mem in_nat 4 (by omega) (by rw [slowR]; decide)
          convert hm using 1; push_cast; ring
        exact mem_sub.mpr ⟨7 * (k : ℤ) + 13, h13C, 7 * (in_nat : ℤ) + 11, hi_mem, by omega⟩
      · obtain ⟨jn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
        exact hdiff jn 4 1 (by omega) (by omega) (by rw [slowR]; decide) h1C (by omega)
      · obtain ⟨jn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
        exact hdiff jn 4 0 (by omega) (by omega) (by rw [slowR]; decide) h0C (by omega)
      · obtain ⟨jn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
        exact hdiff jn 2 1 (by omega) (by omega) (by rw [slowR]; decide) h1C (by omega)
      · obtain ⟨jn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
        exact hdiff jn 2 0 (by omega) (by omega) (by rw [slowR]; decide) h0C (by omega)
      · obtain ⟨jn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
        exact hdiff jn 1 0 (by omega) (by omega) (by rw [slowR]; decide) h0C (by omega)
      · obtain ⟨jn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
        exact hdiff jn 0 0 (by omega) (by omega) (by rw [slowR]; decide) h0C (by omega)

/-- Every even-indexed set `slowNfiSeq (2 * k)` (`k ≥ 1`) is MDTS. -/
theorem isMDTS_slowNfiSeq_even {k : ℕ} (hk : 1 ≤ k) : IsMDTS (slowNfiSeq (2 * k)) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have h2 : slowNfiSeq 2 = {0, 1, 3, 7, 8, 11, 13, 14, 15, 18, 20} := by
      rw [slowNfiSeq_two_mul le_rfl, slowNfiOdd_zero_eq]; decide
    have hadd_le : #(slowNfiSeq 2 + slowNfiSeq 2) ≤ 38 := by
      have hsub : slowNfiSeq 2 + slowNfiSeq 2 ⊆ (((Icc (0 : ℤ) 40).erase 5).erase 37).erase 39 := by
        intro s hs; obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hs
        rw [h2] at hx hy; simp only [mem_insert, mem_singleton] at hx hy
        simp only [mem_erase, mem_Icc]
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hle := card_le_card hsub
      have hcard : #((((Icc (0 : ℤ) 40).erase 5).erase 37).erase 39) = 38 := by decide
      omega
    have hsub_ge : 39 ≤ #(slowNfiSeq 2 - slowNfiSeq 2) := by
      have hcov : ∀ d ∈ ((Icc (-20 : ℤ) 20).erase (-16)).erase 16,
          ∃ b ∈ ({0, 1, 3, 7, 8, 11, 13, 14, 15, 18, 20} : Finset ℤ),
            d + b ∈ ({0, 1, 3, 7, 8, 11, 13, 14, 15, 18, 20} : Finset ℤ) := by decide
      have hsup : ((Icc (-20 : ℤ) 20).erase (-16)).erase 16 ⊆ slowNfiSeq 2 - slowNfiSeq 2 := by
        intro d hd; obtain ⟨b, hb, ha⟩ := hcov d hd; rw [← h2] at ha hb
        exact mem_sub.mpr ⟨d + b, ha, b, hb, by ring⟩
      have hle := card_le_card hsup
      have hcard : #(((Icc (-20 : ℤ) 20).erase (-16)).erase 16) = 39 := by decide
      omega
    rw [isMDTS_iff, show 2 * 1 = 2 by rfl]; omega
  · set C := slowNfiSeq (2 * k)
    have hadd_sub : C + C ⊆
        (((Icc 0 (14 * (k : ℤ) + 26)).erase 5).erase (14 * (k : ℤ) + 23)).erase
          (14 * (k : ℤ) + 25) := by
      intro s hs; obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hs
      obtain ⟨⟨hx0, hxk⟩, hxL, hx10, hx12⟩ := slowNfiSeq_even_mem_props hk hx
      obtain ⟨⟨hy0, hyk⟩, hyL, hy10, hy12⟩ := slowNfiSeq_even_mem_props hk hy
      simp only [mem_erase, mem_Icc]; refine ⟨by omega, by omega, ?_, by omega, by omega⟩
      rcases hxL with hxL | hx7 <;> rcases hyL with hyL | hy7
      · have h5 : (5 : ℤ) ∉ slowL + slowL := by rw [slowL]; decide
        intro hxy; exact h5 (hxy ▸ add_mem_add hxL hyL)
      · omega
      · omega
      · omega
    have hsub_sup :
        ((Icc (-(7 * (k : ℤ) + 13)) (7 * (k : ℤ) + 13)).erase (-(7 * (k : ℤ) + 9))).erase
          (7 * (k : ℤ) + 9) ⊆ C - C := by
      intro d hd; simp only [mem_erase, mem_Icc] at hd
      rcases hd with ⟨hdpos, hdneg, hdlo, hdhi⟩
      by_cases hd0 : 0 ≤ d
      · exact slowNfiSeq_even_sub_mem hk2 hd0 hdhi hdpos
      · obtain ⟨a, ha, b, hb, hab⟩ := mem_sub.mp
          (slowNfiSeq_even_sub_mem hk2 (d := -d) (by omega) (by omega) (by omega))
        exact mem_sub.mpr ⟨b, hb, a, ha, by omega⟩
    have hadd_le : #(C + C) ≤ 14 * k + 24 := by
      have hcard := card_le_card hadd_sub
      have h5 : (5 : ℤ) ∈ Icc 0 (14 * (k : ℤ) + 26) := mem_Icc.mpr ⟨by omega, by omega⟩
      have h23 : 14 * (k : ℤ) + 23 ∈ (Icc 0 (14 * (k : ℤ) + 26)).erase 5 :=
        mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩
      have h25 : 14 * (k : ℤ) + 25 ∈
          ((Icc 0 (14 * (k : ℤ) + 26)).erase 5).erase (14 * (k : ℤ) + 23) :=
        mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
      rw [card_erase_of_mem h25, card_erase_of_mem h23, card_erase_of_mem h5] at hcard
      have hIcc : (#(Icc (0 : ℤ) (14 * (k : ℤ) + 26)) : ℤ) = 14 * (k : ℤ) + 27 := by
        rw [Int.card_Icc_of_le _ _ (by omega)]; ring
      omega
    have hsub_ge : 14 * k + 25 ≤ #(C - C) := by
      have hcard := card_le_card hsub_sup
      have hneg : -(7 * (k : ℤ) + 9) ∈ Icc (-(7 * (k : ℤ) + 13)) (7 * (k : ℤ) + 13) :=
        mem_Icc.mpr ⟨by omega, by omega⟩
      have hpos : 7 * (k : ℤ) + 9 ∈
          (Icc (-(7 * (k : ℤ) + 13)) (7 * (k : ℤ) + 13)).erase (-(7 * (k : ℤ) + 9)) :=
        mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩
      rw [card_erase_of_mem hpos, card_erase_of_mem hneg] at hcard
      have hIcc : (#(Icc (-(7 * (k : ℤ) + 13)) (7 * (k : ℤ) + 13)) : ℤ) = 14 * (k : ℤ) + 27 := by
        rw [Int.card_Icc_of_le _ _ (by omega)]; ring
      omega
    rw [isMDTS_iff]; omega
private lemma slowNfiSeq_step_bounds (i : ℕ) :
    slowNfiSeq i ⊆ slowNfiSeq (i + 1) ∧
      (1 ≤ i → ∀ y ∈ slowNfiSeq (i + 1), y ∉ slowNfiSeq i → ∀ b ∈ slowNfiSeq i, b < y) := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · rcases k with _ | m
    · refine ⟨?_, fun h ↦ by omega⟩
      rw [show 2 * 0 + 1 = 2 * 1 - 1 by rfl, slowNfiSeq_two_mul_sub_one le_rfl, slowNfiSeq_def,
        ite_eq_left rfl, slowNfiOdd_zero_eq, slowL]; decide
    · have hm : 1 ≤ m + 1 := by omega
      rw [slowNfiSeq_two_mul hm, show 2 * (m + 1) + 1 = 2 * (m + 2) - 1 by omega,
        slowNfiSeq_two_mul_sub_one (by omega), show m + 2 - 1 = m + 1 by omega,
        slowNfiOdd_succ hm]
      refine ⟨fun x hx ↦ ?_, fun _ y hy hy_not b hb ↦ ?_⟩
      · rcases mem_insert.mp hx with rfl | hx
        · exact mem_insert_self _ _
        · rcases mem_insert.mp hx with rfl | hx
          · exact mem_insert_of_mem (mem_insert_self _ _)
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hx)))
      · have hb_le : b ≤ 7 * ((m + 1 : ℕ) : ℤ) + 13 := by
          rcases mem_insert.mp hb with rfl | hb
          · omega
          · rcases mem_insert.mp hb with rfl | hb
            · exact le_rfl
            · have := (mem_nfiGenOdd_bounds slowL_sub slowR_sub (by omega) m hb).2; omega
        simp only [mem_insert] at hy hy_not; push Not at hy_not
        rcases hy with rfl | rfl | rfl | rfl | hy
        · exact absurd rfl hy_not.1
        · exact absurd rfl hy_not.2.1
        · omega
        · omega
        · exact absurd hy hy_not.2.2
  · have hk : 1 ≤ k + 1 := by omega
    rw [show 2 * k + 1 = 2 * (k + 1) - 1 by omega, slowNfiSeq_two_mul_sub_one hk,
      show 2 * (k + 1) - 1 + 1 = 2 * (k + 1) by omega, slowNfiSeq_two_mul hk]
    refine ⟨Subset.trans (subset_insert _ _) (subset_insert _ _), fun _ y hy hy_not b hb ↦ ?_⟩
    have hb_le : b ≤ 7 * ((k + 1 : ℕ) : ℤ) + 8 := by
      have := (mem_nfiGenOdd_bounds slowL_sub slowR_sub (by omega) (k + 1 - 1) hb).2
      rw [show ((k + 1 - 1 + 1 : ℕ) : ℤ) = k + 1 by omega] at this; omega
    rcases mem_insert.mp hy with rfl | hy <;>
      [omega; (rcases mem_insert.mp hy with rfl | hy <;> [omega; exact absurd hy hy_not])]

/-- Strict inclusion chain `slowNfiSeq 0 ⊂ slowNfiSeq 1 ⊂ slowNfiSeq 2 ⊂ ...`. -/
theorem slowNfiSeq_strict_chain (i : ℕ) : slowNfiSeq i ⊂ slowNfiSeq (i + 1) := by
  rw [ssubset_iff_of_subset (slowNfiSeq_step_bounds i).1]
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · rcases k with _ | m
    · exact ⟨8, by rw [show 2 * 0 + 1 = 2 * 1 - 1 by rfl, slowNfiSeq_two_mul_sub_one le_rfl,
        slowNfiOdd_zero_eq]; decide, by rw [slowNfiSeq_def, ite_eq_left rfl, slowL]; decide⟩
    · have hm : 1 ≤ m + 1 := by omega
      rw [slowNfiSeq_two_mul hm, show 2 * (m + 1) + 1 = 2 * (m + 2) - 1 by omega,
        slowNfiSeq_two_mul_sub_one (by omega), show m + 2 - 1 = m + 1 by omega,
        slowNfiOdd_succ hm]
      refine ⟨7 * ((m + 1 : ℕ) : ℤ) + 14,
        mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), ?_⟩
      simp only [mem_insert, not_or]; refine ⟨by omega, by omega, fun h ↦ ?_⟩
      have := (mem_nfiGenOdd_bounds slowL_sub slowR_sub (by omega) m h).2; omega
  · have hk : 1 ≤ k + 1 := by omega
    rw [show 2 * k + 1 = 2 * (k + 1) - 1 by omega, slowNfiSeq_two_mul_sub_one hk,
      show 2 * (k + 1) - 1 + 1 = 2 * (k + 1) by omega, slowNfiSeq_two_mul hk]
    refine ⟨7 * ((k + 1 : ℕ) : ℤ) + 13, mem_insert_of_mem (mem_insert_self _ _), fun h ↦ ?_⟩
    have := (mem_nfiGenOdd_bounds slowL_sub slowR_sub (by omega) (k + 1 - 1) h).2
    rw [show ((k + 1 - 1 + 1 : ℕ) : ℤ) = k + 1 by omega] at this; omega

/-- The slowest-growing alternating sequence `slowNfiSeq` satisfies the non-filling-in property. -/
theorem isNonFillingIn_slowNfiSeq : IsNonFillingIn slowNfiSeq :=
  isNonFillingIn_of_step_strict_above
    (fun i _ ↦ (slowNfiSeq_step_bounds i).1) (fun i hi ↦ (slowNfiSeq_step_bounds i).2 hi)

end Papers.arxiv_2509_00792
