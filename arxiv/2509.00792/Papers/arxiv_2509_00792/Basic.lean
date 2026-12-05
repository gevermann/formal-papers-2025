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

public import PaperLib.Combinatorics.Additive.IntegerSumset.Affine

import Mathlib.Tactic.Ring

/-!
# Alternating Sum and Difference Dominated Sets: Foundations

This module establishes the foundational definitions, sumset/difference-set identities, and
classical benchmark examples from Section 1 of Herrmann, Hill, Phillips, Flores, Miller, and
Senger, *"Constructions of Sequences of Alternating Sum and Difference Dominated Sets"*
(`arXiv:2509.00792`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_00792.IsMSTD`: predicate `IsMSTD A` asserting `#(A - A) < #(A + A)` for
  `A : Finset ℤ` (More Sums Than Differences / sum-dominated).
* `Papers.arxiv_2509_00792.IsMDTS`: predicate `IsMDTS A` asserting `#(A + A) < #(A - A)` for
  `A : Finset ℤ` (More Differences Than Sums / difference-dominated).
* `Papers.arxiv_2509_00792.intDiam`: integer diameter `max A - min A` (defaulting to `0` on
  `∅`), with `@[simp, grind =] intDiam_of_nonempty` and monotonicity along inclusions.
* `Papers.arxiv_2509_00792.card_add_intDilation_add`,
  `Papers.arxiv_2509_00792.card_sub_intDilation_add`,
  `Papers.arxiv_2509_00792.isMSTD_intDilation_add`,
  `Papers.arxiv_2509_00792.isMDTS_intDilation_add`: invariance of sumset and difference-set
  cardinalities (and hence `IsMSTD`/`IsMDTS`) under integer dilations and translations
  `A.image (x * ·) + {y}` for `x ≠ 0`.
* `Papers.arxiv_2509_00792.Icc_sub_Icc_int`,
  `Papers.arxiv_2509_00792.Icc_one_add_Icc_one`,
  `Papers.arxiv_2509_00792.Icc_one_sub_Icc_one`: exact interval sumset and difference-set
  formulas `[1, k] + [1, k] = [2, 2k]` and `[1, k] - [1, k] = [1 - k, k - 1]`.
* `Papers.arxiv_2509_00792.sub_eq_image_add_of_reflectAt`,
  `Papers.arxiv_2509_00792.card_add_eq_card_sub_of_reflectAt`,
  `Papers.arxiv_2509_00792.card_add_eq_card_sub_Icc`: reflection symmetry `a - A = A`
  implies `#(A + A) = #(A - A)`.
* `Papers.arxiv_2509_00792.conwaySet`, `Papers.arxiv_2509_00792.maricaSet`,
  `Papers.arxiv_2509_00792.freimanPigarevSet`,
  `Papers.arxiv_2509_00792.conwaySymmetricCore`: verified classical MSTD examples and
  Conway's symmetric core.

## Source correspondence

Corresponds to Section 1 (`Introduction`) of `ConstructionsOfAlternatingSequences.tex`
(`arXiv:2509.00792`).
-/

@[expose] public section

open Finset PaperLib
open scoped Pointwise

namespace Papers.arxiv_2509_00792

/-! ### Core Predicates and Diameter -/

/-- A finite set of integers `A` is *More Sums Than Differences* (MSTD, or sum-dominated) if
`#(A - A) < #(A + A)`. -/
def IsMSTD (A : Finset ℤ) : Prop :=
  #(A - A) < #(A + A)

/-- Definitional equality unfolding `IsMSTD`. -/
theorem isMSTD_def (A : Finset ℤ) : IsMSTD A = (#(A - A) < #(A + A)) :=
  rfl

/-- Logical characterization of `IsMSTD`. -/
@[simp, grind =]
theorem isMSTD_iff {A : Finset ℤ} : IsMSTD A ↔ #(A - A) < #(A + A) :=
  Iff.rfl

/-- A finite set of integers `A` is *More Differences Than Sums* (MDTS, or difference-dominated) if
`#(A + A) < #(A - A)`. -/
def IsMDTS (A : Finset ℤ) : Prop :=
  #(A + A) < #(A - A)

/-- Definitional equality unfolding `IsMDTS`. -/
theorem isMDTS_def (A : Finset ℤ) : IsMDTS A = (#(A + A) < #(A - A)) :=
  rfl

/-- Logical characterization of `IsMDTS`. -/
@[simp, grind =]
theorem isMDTS_iff {A : Finset ℤ} : IsMDTS A ↔ #(A + A) < #(A - A) :=
  Iff.rfl

/-- An MSTD set is not MDTS. -/
theorem IsMSTD.not_isMDTS {A : Finset ℤ} (h : IsMSTD A) : ¬ IsMDTS A := by
  rw [isMSTD_iff, isMDTS_iff] at *
  omega

/-- An MDTS set is not MSTD. -/
theorem IsMDTS.not_isMSTD {A : Finset ℤ} (h : IsMDTS A) : ¬ IsMSTD A := by
  rw [isMSTD_iff, isMDTS_iff] at *
  omega

/-- The diameter `max A - min A` of a nonempty finite set of integers `A`, and `0` on `∅`. -/
def intDiam (A : Finset ℤ) : ℤ :=
  if hA : A.Nonempty then A.max' hA - A.min' hA else 0

/-- Definitional equality unfolding `intDiam`. -/
theorem intDiam_def (A : Finset ℤ) :
    intDiam A = if hA : A.Nonempty then A.max' hA - A.min' hA else 0 :=
  rfl

/-- On a nonempty finite set of integers `A`, `intDiam A = A.max' hA - A.min' hA`. -/
@[simp, grind =]
theorem intDiam_of_nonempty {A : Finset ℤ} (hA : A.Nonempty) :
    intDiam A = A.max' hA - A.min' hA :=
  dite_eq_left hA

/-- The integer diameter is always nonnegative. -/
theorem intDiam_nonneg (A : Finset ℤ) : 0 ≤ intDiam A := by
  rw [intDiam_def]
  split_ifs with hA
  · have hle : A.min' hA ≤ A.max' hA := min'_le A (A.max' hA) (max'_mem A hA)
    omega
  · exact le_rfl

/-- Computing `intDiam A` from explicit minimum and maximum values of `A`. -/
theorem intDiam_eq_of_min'_max' {A : Finset ℤ} (hA : A.Nonempty) {a b : ℤ}
    (hmin : A.min' hA = a) (hmax : A.max' hA = b) : intDiam A = b - a := by
  rw [intDiam_of_nonempty hA, hmin, hmax]

/-- If `a` is a lower bound and `b` is an upper bound for all elements of `A`, and both belong to
`A`, then `intDiam A = b - a`. -/
theorem intDiam_eq_of_bounds {A : Finset ℤ} {a b : ℤ} (ha : a ∈ A) (hb : b ∈ A)
    (hlo : ∀ x ∈ A, a ≤ x) (hhi : ∀ x ∈ A, x ≤ b) : intDiam A = b - a := by
  have hA : A.Nonempty := ⟨a, ha⟩
  have hmin : A.min' hA = a := le_antisymm (min'_le A a ha) (le_min' A hA a hlo)
  have hmax : A.max' hA = b := le_antisymm (max'_le A hA b hhi) (le_max' A b hb)
  exact intDiam_eq_of_min'_max' hA hmin hmax

/-- Diameter is monotone under inclusion of nonempty finite sets of integers. -/
theorem intDiam_le_of_subset {A B : Finset ℤ} (hA : A.Nonempty) (hAB : A ⊆ B) :
    intDiam A ≤ intDiam B := by
  have hB : B.Nonempty := hA.mono hAB
  rw [intDiam_of_nonempty hA, intDiam_of_nonempty hB]
  have hmin : B.min' hB ≤ A.min' hA := min'_le B (A.min' hA) (hAB (min'_mem A hA))
  have hmax : A.max' hA ≤ B.max' hB := le_max' B (A.max' hA) (hAB (max'_mem A hA))
  omega

/-- Representation of `A + A` as a filtered discrete interval when `A ⊆ [lo, hi]`. -/
theorem add_eq_filter_Icc {A : Finset ℤ} {lo hi : ℤ} (hA : A ⊆ Icc lo hi) :
    A + A = (Icc (2 * lo) (2 * hi)).filter (fun s ↦ ∃ a ∈ A, s - a ∈ A) := by
  ext s
  simp only [mem_add, mem_filter, mem_Icc]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    have ha' := mem_Icc.mp (hA ha)
    have hb' := mem_Icc.mp (hA hb)
    exact ⟨⟨by omega, by omega⟩, a, ha, by simpa using hb⟩
  · rintro ⟨_, a, ha, hsa⟩
    exact ⟨a, ha, s - a, hsa, by omega⟩

/-- Representation of `A - A` as a filtered discrete interval when `A ⊆ [lo, hi]`. -/
theorem sub_eq_filter_Icc {A : Finset ℤ} {lo hi : ℤ} (hA : A ⊆ Icc lo hi) :
    A - A = (Icc (lo - hi) (hi - lo)).filter (fun d ↦ ∃ a ∈ A, a - d ∈ A) := by
  ext d
  simp only [mem_sub, mem_filter, mem_Icc]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    have ha' := mem_Icc.mp (hA ha)
    have hb' := mem_Icc.mp (hA hb)
    exact ⟨⟨by omega, by omega⟩, a, ha, by simpa using hb⟩
  · rintro ⟨_, a, ha, had⟩
    exact ⟨a, ha, a - d, had, by omega⟩

/-! ### Dilation and Translation Invariance -/

/-- Membership in the integer dilation-translation `A.image (x * ·) + {y}`. -/
@[simp, grind =]
theorem mem_intDilation_add {x y z : ℤ} {A : Finset ℤ} :
    z ∈ A.image (x * ·) + ({y} : Finset ℤ) ↔ ∃ a ∈ A, x * a + y = z := by
  simp only [mem_add, mem_image, mem_singleton]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, rfl, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨x * a, ⟨a, ha, rfl⟩, y, rfl, rfl⟩

/-- The sumset of `A.image (x * ·) + {y}` is `(A + A).image (x * ·) + {2 * y}`. -/
theorem intDilation_add_self_add (x y : ℤ) (A : Finset ℤ) :
    (A.image (x * ·) + ({y} : Finset ℤ)) + (A.image (x * ·) + ({y} : Finset ℤ)) =
      (A + A).image (x * ·) + ({2 * y} : Finset ℤ) := by
  ext z
  simp only [mem_add, mem_image, mem_singleton]
  constructor
  · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, _, hy1, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, _, hy2, rfl⟩, rfl⟩
    refine ⟨x * (a + b), ⟨a + b, ⟨a, ha, b, hb, rfl⟩, rfl⟩, 2 * y, rfl, ?_⟩
    rw [hy1, hy2]
    ring
  · rintro ⟨_, ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩, _, hy3, rfl⟩
    refine ⟨x * a + y, ⟨x * a, ⟨a, ha, rfl⟩, y, rfl, rfl⟩,
      x * b + y, ⟨x * b, ⟨b, hb, rfl⟩, y, rfl, rfl⟩, ?_⟩
    rw [hy3]
    ring

/-- The difference set of `A.image (x * ·) + {y}` is `(A - A).image (x * ·)`. -/
theorem intDilation_add_self_sub (x y : ℤ) (A : Finset ℤ) :
    (A.image (x * ·) + ({y} : Finset ℤ)) - (A.image (x * ·) + ({y} : Finset ℤ)) =
      (A - A).image (x * ·) := by
  ext z
  simp only [mem_intDilation_add, mem_sub, mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨a - b, ⟨a, ha, b, hb, rfl⟩, ?_⟩
    ring
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    refine ⟨x * a + y, ⟨a, ha, rfl⟩, x * b + y, ⟨b, hb, rfl⟩, ?_⟩
    ring

/-- Nonzero integer dilations and translations preserve sumset cardinality. -/
theorem card_add_intDilation_add {x y : ℤ} (hx : x ≠ 0) (A : Finset ℤ) :
    #((A.image (x * ·) + ({y} : Finset ℤ)) + (A.image (x * ·) + ({y} : Finset ℤ))) =
      #(A + A) := by
  rw [intDilation_add_self_add]
  have h1 : #((A + A).image (x * ·) + ({2 * y} : Finset ℤ)) = #((A + A).image (x * ·)) := by
    have heq : (A + A).image (x * ·) + ({2 * y} : Finset ℤ) =
        ((A + A).image (x * ·)).image (· + 2 * y) := by
      ext z
      simp only [mem_add, mem_image, mem_singleton]
      constructor
      · rintro ⟨u, hu, _, rfl, rfl⟩
        exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, hu, 2 * y, rfl, rfl⟩
    rw [heq, card_image_of_injective _ (fun _ _ h ↦ by omega)]
  have h2 : #((A + A).image (x * ·)) = #(A + A) :=
    card_image_of_injective _ (mul_right_injective₀ hx)
  omega

/-- Nonzero integer dilations and translations preserve difference-set cardinality. -/
theorem card_sub_intDilation_add {x y : ℤ} (hx : x ≠ 0) (A : Finset ℤ) :
    #((A.image (x * ·) + ({y} : Finset ℤ)) - (A.image (x * ·) + ({y} : Finset ℤ))) =
      #(A - A) := by
  rw [intDilation_add_self_sub, card_image_of_injective _ (mul_right_injective₀ hx)]

/-- Nonzero integer dilations and translations preserve the MSTD property. -/
theorem isMSTD_intDilation_add {x y : ℤ} (hx : x ≠ 0) {A : Finset ℤ} :
    IsMSTD (A.image (x * ·) + ({y} : Finset ℤ)) ↔ IsMSTD A := by
  rw [isMSTD_iff, isMSTD_iff, card_add_intDilation_add hx A, card_sub_intDilation_add hx A]

/-- Nonzero integer dilations and translations preserve the MDTS property. -/
theorem isMDTS_intDilation_add {x y : ℤ} (hx : x ≠ 0) {A : Finset ℤ} :
    IsMDTS (A.image (x * ·) + ({y} : Finset ℤ)) ↔ IsMDTS A := by
  rw [isMDTS_iff, isMDTS_iff, card_add_intDilation_add hx A, card_sub_intDilation_add hx A]

/-- Any nonzero integer dilation-translation `A.image (x * ·) + {y}` is rationally affinely
equivalent to `A`. -/
theorem isAffineEquiv_intDilation_add {x y : ℤ} (hx : x ≠ 0) (A : Finset ℤ) :
    Finset.IsAffineEquiv A (A.image (x * ·) + ({y} : Finset ℤ)) := by
  rw [Finset.isAffineEquiv_iff]
  refine ⟨(x : ℚ), (y : ℚ), Int.cast_ne_zero.mpr hx, ?_⟩
  ext q
  simp only [mem_image, mem_intDilation_add]
  constructor
  · rintro ⟨z, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨a, ha, ?_⟩
    push_cast
    ring
  · rintro ⟨a, ha, rfl⟩
    refine ⟨x * a + y, ⟨a, ha, rfl⟩, ?_⟩
    push_cast
    ring

/-! ### Interval Sumsets, Difference Sets, and Reflection Symmetry -/

/-- Exact formula for the pointwise difference of two nonempty discrete intervals in `ℤ`. -/
theorem Icc_sub_Icc_int {a b c d : ℤ} (hab : a ≤ b) (hcd : c ≤ d) :
    Icc a b - Icc c d = Icc (a - d) (b - c) := by
  ext z
  simp only [mem_sub, mem_Icc]
  constructor
  · rintro ⟨x, ⟨hax, hxb⟩, y, ⟨hcy, hyd⟩, rfl⟩
    omega
  · rintro ⟨had, hbc⟩
    by_cases hbd : z ≤ b - d
    · exact ⟨z + d, ⟨by omega, by omega⟩, d, ⟨hcd, le_rfl⟩, by omega⟩
    · exact ⟨b, ⟨hab, le_rfl⟩, b - z, ⟨by omega, by omega⟩, by omega⟩

/-- For `k ≥ 1`, `[1, k] + [1, k] = [2, 2k]`. -/
theorem Icc_one_add_Icc_one {k : ℕ} (hk : 1 ≤ k) :
    Icc (1 : ℤ) k + Icc (1 : ℤ) k = Icc 2 (2 * (k : ℤ)) := by
  have hk' : (1 : ℤ) ≤ k := by omega
  rw [Finset.Icc_add_Icc_int hk' hk']
  congr 1; ring

/-- For `k ≥ 1`, `[1, k] - [1, k] = [1 - k, k - 1]`. -/
theorem Icc_one_sub_Icc_one {k : ℕ} (hk : 1 ≤ k) :
    Icc (1 : ℤ) k - Icc (1 : ℤ) k = Icc (1 - (k : ℤ)) ((k : ℤ) - 1) := by
  have hk' : (1 : ℤ) ≤ k := by omega
  rw [Icc_sub_Icc_int hk' hk']

/-- For `k ≥ 1`, `[1, k]` has equal numbers of sums and differences. -/
theorem card_add_eq_card_sub_Icc_one {k : ℕ} (hk : 1 ≤ k) :
    #(Icc (1 : ℤ) k + Icc (1 : ℤ) k) = #(Icc (1 : ℤ) k - Icc (1 : ℤ) k) := by
  rw [Icc_one_add_Icc_one hk, Icc_one_sub_Icc_one hk]
  have h1 : (2 : ℤ) ≤ 2 * (k : ℤ) + 1 := by omega
  have h2 : 1 - (k : ℤ) ≤ (k : ℤ) - 1 + 1 := by omega
  have hcast : (#(Icc (2 : ℤ) (2 * (k : ℤ))) : ℤ) =
      (#(Icc (1 - (k : ℤ)) ((k : ℤ) - 1)) : ℤ) := by
    rw [Int.card_Icc_of_le _ _ h1, Int.card_Icc_of_le _ _ h2]
    ring
  exact Nat.cast_injective hcast

/-- If `A` is symmetric about `a` (`reflectAt a A = A`), then `A - A` is the image of `A + A`
under `s ↦ s - a`. -/
theorem sub_eq_image_add_of_reflectAt {a : ℤ} {A : Finset ℤ} (h : Finset.reflectAt a A = A) :
    A - A = (A + A).image (fun s ↦ s - a) := by
  ext d
  simp only [mem_sub, mem_image, mem_add]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    have hy' : a - y ∈ A := by
      rw [← h, Finset.mem_reflectAt]
      simpa using hy
    exact ⟨x + (a - y), ⟨x, hx, a - y, hy', rfl⟩, by omega⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    have hy' : a - y ∈ A := by
      rw [← h, Finset.mem_reflectAt]
      simpa using hy
    exact ⟨x, hx, a - y, hy', by omega⟩

/-- If `A` is symmetric about `a` (`reflectAt a A = A`), then `A - A` is also the image of
`A + A` under `s ↦ a - s`. -/
theorem sub_eq_image_reflect_add_of_reflectAt {a : ℤ} {A : Finset ℤ}
    (h : Finset.reflectAt a A = A) :
    A - A = (A + A).image (fun s ↦ a - s) := by
  ext d
  simp only [mem_sub, mem_image, mem_add]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    have hx' : a - x ∈ A := by
      rw [← h, Finset.mem_reflectAt]
      simpa using hx
    exact ⟨(a - x) + y, ⟨a - x, hx', y, hy, rfl⟩, by omega⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    have hx' : a - x ∈ A := by
      rw [← h, Finset.mem_reflectAt]
      simpa using hx
    exact ⟨a - x, hx', y, hy, by omega⟩

/-- Any finite integer set symmetric about some `a : ℤ` (`reflectAt a A = A`) satisfies
`#(A + A) = #(A - A)`, and hence is neither MSTD nor MDTS. -/
theorem card_add_eq_card_sub_of_reflectAt {a : ℤ} {A : Finset ℤ}
    (h : Finset.reflectAt a A = A) : #(A + A) = #(A - A) := by
  rw [sub_eq_image_add_of_reflectAt h, card_image_of_injective _ (fun _ _ hxy ↦ by omega)]

/-- Every discrete interval `[a, b]` is symmetric about `a + b`. -/
theorem reflectAt_Icc_endpoints (a b : ℤ) :
    Finset.reflectAt (a + b) (Icc a b) = Icc a b := by
  ext x
  rw [Finset.mem_reflectAt, mem_Icc, mem_Icc]
  omega

/-- Every discrete interval `[a, b]` has equal numbers of sums and differences. -/
theorem card_add_eq_card_sub_Icc (a b : ℤ) :
    #(Icc a b + Icc a b) = #(Icc a b - Icc a b) :=
  card_add_eq_card_sub_of_reflectAt (reflectAt_Icc_endpoints a b)

/-! ### Classical Benchmark Examples -/

/-- Conway's MSTD set `{0, 2, 3, 4, 7, 11, 12, 14}` of cardinality `8` and diameter `14`. -/
def conwaySet : Finset ℤ :=
  {0, 2, 3, 4, 7, 11, 12, 14}

/-- Definitional equality unfolding `conwaySet`. -/
theorem conwaySet_def : conwaySet = {0, 2, 3, 4, 7, 11, 12, 14} :=
  rfl

/-- Cardinality of Conway's MSTD set. -/
@[simp]
theorem card_conwaySet : #conwaySet = 8 := by
  rw [conwaySet_def]
  decide

/-- Diameter of Conway's MSTD set. -/
@[simp]
theorem intDiam_conwaySet : intDiam conwaySet = 14 := by
  rw [conwaySet_def]
  decide

/-- Sumset cardinality of Conway's MSTD set. -/
@[simp]
theorem card_conwaySet_add : #(conwaySet + conwaySet) = 26 := by
  have hsub : conwaySet ⊆ Icc 0 14 := by
    rw [conwaySet_def]
    decide
  rw [add_eq_filter_Icc hsub, conwaySet_def]
  decide

/-- Difference-set cardinality of Conway's MSTD set. -/
@[simp]
theorem card_conwaySet_sub : #(conwaySet - conwaySet) = 25 := by
  have hsub : conwaySet ⊆ Icc 0 14 := by
    rw [conwaySet_def]
    decide
  rw [sub_eq_filter_Icc hsub, conwaySet_def]
  decide

/-- Conway's set is MSTD. -/
theorem isMSTD_conwaySet : IsMSTD conwaySet := by
  rw [isMSTD_iff, card_conwaySet_add, card_conwaySet_sub]
  omega

/-- Conway's symmetric core `{0, 2, 3, 7, 11, 12, 14}`, symmetric about `14`, from which adjoining
`4` produces `conwaySet`. -/
def conwaySymmetricCore : Finset ℤ :=
  {0, 2, 3, 7, 11, 12, 14}

/-- Definitional equality unfolding `conwaySymmetricCore`. -/
theorem conwaySymmetricCore_def : conwaySymmetricCore = {0, 2, 3, 7, 11, 12, 14} :=
  rfl

/-- Conway's symmetric core is symmetric about `14`. -/
theorem reflectAt_conwaySymmetricCore :
    Finset.reflectAt 14 conwaySymmetricCore = conwaySymmetricCore := by
  rw [conwaySymmetricCore_def]
  decide

/-- Conway's symmetric core has equal numbers of sums and differences. -/
theorem card_add_eq_card_sub_conwaySymmetricCore :
    #(conwaySymmetricCore + conwaySymmetricCore) =
      #(conwaySymmetricCore - conwaySymmetricCore) :=
  card_add_eq_card_sub_of_reflectAt reflectAt_conwaySymmetricCore

/-- Adjoining `4` to `conwaySymmetricCore` produces `conwaySet`. -/
theorem insert_four_conwaySymmetricCore :
    insert 4 conwaySymmetricCore = conwaySet := by
  rw [conwaySymmetricCore_def, conwaySet_def]
  decide

/-- Marica's MSTD set `{1, 2, 3, 5, 8, 9, 13, 15, 16}`. -/
def maricaSet : Finset ℤ :=
  {1, 2, 3, 5, 8, 9, 13, 15, 16}

/-- Definitional equality unfolding `maricaSet`. -/
theorem maricaSet_def : maricaSet = {1, 2, 3, 5, 8, 9, 13, 15, 16} :=
  rfl

/-- Cardinality of Marica's MSTD set. -/
@[simp]
theorem card_maricaSet : #maricaSet = 9 := by
  rw [maricaSet_def]
  decide

/-- Marica's set is MSTD. -/
theorem isMSTD_maricaSet : IsMSTD maricaSet := by
  have hsub : maricaSet ⊆ Icc 1 16 := by
    rw [maricaSet_def]
    decide
  rw [isMSTD_iff, add_eq_filter_Icc hsub, sub_eq_filter_Icc hsub, maricaSet_def]
  decide

/-- Freiman and Pigarev's 17-element MSTD set
`{0, 1, 2, 4, 5, 9, 12, 13, 14, 16, 17, 21, 24, 25, 26, 28, 29}`. -/
def freimanPigarevSet : Finset ℤ :=
  {0, 1, 2, 4, 5, 9, 12, 13, 14, 16, 17, 21, 24, 25, 26, 28, 29}

/-- Definitional equality unfolding `freimanPigarevSet`. -/
theorem freimanPigarevSet_def :
    freimanPigarevSet = {0, 1, 2, 4, 5, 9, 12, 13, 14, 16, 17, 21, 24, 25, 26, 28, 29} :=
  rfl

/-- Cardinality of Freiman and Pigarev's MSTD set. -/
@[simp]
theorem card_freimanPigarevSet : #freimanPigarevSet = 17 := by
  rw [freimanPigarevSet_def]
  decide

/-- Freiman and Pigarev's set is MSTD. -/
theorem isMSTD_freimanPigarevSet : IsMSTD freimanPigarevSet := by
  have hsub : freimanPigarevSet ⊆ Icc 0 29 := by
    rw [freimanPigarevSet_def]
    decide
  rw [isMSTD_iff, add_eq_filter_Icc hsub, sub_eq_filter_Icc hsub, freimanPigarevSet_def]
  decide

end Papers.arxiv_2509_00792
