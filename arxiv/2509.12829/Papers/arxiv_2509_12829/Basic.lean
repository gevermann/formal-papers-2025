module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yorick Herrmann, Connor Hill, Merlin
   Phillips, Daniel Flores, Steven J. Miller, Steven Senger, "Additional Constructions of
   Sequences of Alternating Sum and Difference Dominated Sets", arXiv:2509.12829 (v1),
   https://arxiv.org/abs/2509.12829v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.IntegerSumset.Affine

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Foundational Definitions and Invariance for Alternating Sum- and Difference-Dominated Sets

This module formalizes under standard Lean axioms the foundational definitions, invariance laws,
symmetry properties, historical benchmark examples, and sequence predicates from the opening
sections of Herrmann, Hill, Phillips, Flores, Miller, and Senger, *Additional Constructions of
Sequences of Alternating Sum and Difference Dominated Sets* (`arXiv:2509.12829v1`).

1. **Sum-dominated, difference-dominated, and balanced finite integer sets**:
   predicates `IsMSTD`, `IsMDTS`, and `IsSumDiffBalanced` on `Finset ℤ`, mutual exclusivity,
   nonemptiness of MSTD and MDTS sets, behavior on `∅` and singletons, and negation-closure of
   `A - A`.
2. **Dilation and translation invariance**:
   integer dilation `dilateSet x A` and integer affine maps `affineImage x y A = x · A + {y}`,
   invariance of `#A`, `#(A + A)`, `#(A - A)`, `IsMSTD`, `IsMDTS`, and `IsSumDiffBalanced` for
   `x ≠ 0`, together with specialization to pure translations `A + {y}`.
3. **Discrete intervals, symmetry, and arithmetic progressions**:
   interval difference set `Icc a b - Icc c d = Icc (a - d) (b - c)`, sum-difference balance of
   `[1, k]` and `{0, 1, 2}`, reflection symmetry `IsSymmetricAt aStar A` via `Finset.reflectAt`
   yielding `A + A = (A - A) + {aStar}` and `#(A + A) = #(A - A)`, and symmetry of non-trivial
   `k`-term arithmetic progressions `IsArithProg` at `min' + max'`.
4. **Classical MSTD benchmarks**:
   Conway's 8-element set `conwaySet` and its symmetric 7-element precursor `conwaySymmBase`,
   Marica's 9-element set `maricaSet`, and the 17-element Freiman–Pigarev set `freimanPigarevSet`.
5. **1-indexed alternating chains, non-filling-in constraint, diameter, and density**:
   strict containment alternating chains `IsAlternatingChain`, the non-filling-in property
   `IsNonFillingIn` with its outer-fringe sufficient condition `isNonFillingIn_of_step_outside_Icc`,
   and guarded integer diameter `setDiameter` and rational density `setDensity`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2509_12829`:

* `IsMSTD`, `isMSTD_def`, `isMSTD_iff`, `IsMDTS`, `isMDTS_def`, `isMDTS_iff`,
  `IsSumDiffBalanced`, `isSumDiffBalanced_def`, `isSumDiffBalanced_iff`, `not_isMSTD_empty`,
  `not_isMDTS_empty`, `isSumDiffBalanced_empty`, `isSumDiffBalanced_singleton`, `IsMSTD.nonempty`,
  `IsMDTS.nonempty`, `IsMSTD.not_isMDTS`, `IsMDTS.not_isMSTD`, `IsMSTD.not_isSumDiffBalanced`,
  `IsMDTS.not_isSumDiffBalanced`, `neg_mem_sub_self`, `zero_mem_sub_self`:
  MSTD, MDTS, and balanced set predicates and basic properties.
* `dilateSet`, `dilateSet_def`, `mem_dilateSet`, `mem_dilateSet_of_ne_zero`,
  `card_dilateSet_of_ne_zero`, `dilateSet_one`, `affineImage`, `affineImage_def`,
  `mem_affineImage`, `affineImage_eq_dilateSet_add_singleton`, `affineImage_one`,
  `card_affineImage`, `affineImage_add_affineImage`, `affineImage_sub_affineImage`,
  `card_add_self_affineImage`, `card_sub_self_affineImage`, `isMSTD_affineImage_iff`,
  `isMDTS_affineImage_iff`, `isSumDiffBalanced_affineImage_iff`, `card_add_self_add_singleton`,
  `card_sub_self_add_singleton`, `isMSTD_add_singleton_iff`, `isMDTS_add_singleton_iff`,
  `isSumDiffBalanced_add_singleton_iff`: dilation and translation invariance.
* `Icc_sub_Icc_int`, `Icc_one_add_self`, `Icc_one_sub_self`, `isSumDiffBalanced_Icc_one`,
  `zero_one_two_sumset_diffset`, `IsSymmetricAt`, `isSymmetricAt_def`, `isSymmetricAt_iff`,
  `IsSymmetricAt.mem_iff`, `isSymmetricAt_iff_forall_mem`, `IsSymmetricAt.union`,
  `IsSymmetricAt.sdiff`, `isSymmetricAt_pair`, `IsSymmetricAt.add_self_eq_sub_self_add_singleton`,
  `IsSymmetricAt.card_add_self_eq_card_sub_self`, `IsSymmetricAt.isSumDiffBalanced`, `IsArithProg`,
  `isArithProg_def`, `isArithProg_iff`, `IsArithProg.nonempty`,
  `IsArithProg.isSymmetricAt_min_add_max`, `IsArithProg.isSumDiffBalanced`:
  intervals, reflection symmetry, and arithmetic progressions.
* `conwaySet`, `conwaySet_nonempty`, `card_conwaySet`, `card_add_self_conwaySet`,
  `card_sub_self_conwaySet`, `isMSTD_conwaySet`, `conwaySymmBase`, `isSymmetricAt_conwaySymmBase`,
  `isSumDiffBalanced_conwaySymmBase`, `insert_four_conwaySymmBase`, `maricaSet`,
  `isMSTD_maricaSet`, `freimanPigarevSet`, `isMSTD_freimanPigarevSet`:
  Conway, Marica, and Freiman–Pigarev benchmarks.
* `IsAlternatingChain`, `isAlternatingChain_def`, `isAlternatingChain_iff`,
  `IsAlternatingChain.ssubset_step`, `IsAlternatingChain.ssubset_of_lt`,
  `IsAlternatingChain.subset_of_le`, `IsAlternatingChain.nonempty`, `IsAlternatingChain.isMSTD_one`,
  `IsAlternatingChain.isMSTD_two_mul_sub_one`, `IsAlternatingChain.isMSTD_two_mul_add_one`,
  `IsAlternatingChain.isMDTS_two_mul`, `IsNonFillingIn`, `isNonFillingIn_def`,
  `isNonFillingIn_iff`, `isNonFillingIn_of_step_outside_Icc`, `setDiameter`, `setDiameter_def`,
  `setDiameter_nonneg`, `setDiameter_pos_of_two_le_card`, `setDiameter_conwaySet`, `setDensity`,
  `setDensity_def`, `setDensity_pos_of_pos_setDiameter`, `setDensity_conwaySet`:
  alternating chain, non-filling-in, diameter, and density APIs.

## Source correspondence

Corresponds to `AdditionalConstructionsOfAlternatingSequences.tex`:

* Section 1 (Introduction, lines 82–93): `IsMSTD`, `IsMDTS`, `IsSumDiffBalanced`, `conwaySet`,
  `maricaSet`, `freimanPigarevSet`, `isMSTD_conwaySet`, `isMSTD_maricaSet`,
  `isMSTD_freimanPigarevSet`.
* Section 1 (lines 94–97): `dilateSet`, `affineImage`,
  `affineImage_eq_dilateSet_add_singleton`, `card_add_self_affineImage`,
  `card_sub_self_affineImage`, `isMSTD_affineImage_iff`, `isMDTS_affineImage_iff`,
  `isSumDiffBalanced_affineImage_iff`.
* Section 1 (lines 98–112): `Icc_sub_Icc_int`, `Icc_one_add_self`,
  `Icc_one_sub_self`, `isSumDiffBalanced_Icc_one`, `zero_one_two_sumset_diffset`,
  `IsSymmetricAt`, `IsSymmetricAt.card_add_self_eq_card_sub_self`,
  `IsArithProg.isSymmetricAt_min_add_max`, `conwaySymmBase`, `isSymmetricAt_conwaySymmBase`,
  `insert_four_conwaySymmBase`.
* Section 2 opening definitions (lines 164–166, 316): `IsAlternatingChain`, `IsNonFillingIn`,
  `isNonFillingIn_of_step_outside_Icc`, `setDiameter`, `setDensity`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open PaperLib PaperLib.Finset
open scoped Pointwise

namespace Papers.arxiv_2509_12829

/-! ### MSTD, MDTS, and Sum-Difference Balanced Sets -/

/-- A finite set of integers `A` is *More Sums Than Differences* (MSTD, or sum-dominated) if
`#(A - A) < #(A + A)`. -/
def IsMSTD (A : Finset ℤ) : Prop :=
  #(A - A) < #(A + A)

/-- Definitional unfolding of `IsMSTD`. -/
theorem isMSTD_def (A : Finset ℤ) : IsMSTD A = (#(A - A) < #(A + A)) :=
  rfl

/-- Characterization of `IsMSTD` in terms of sumset and difference-set cardinalities. -/
@[simp, grind =]
theorem isMSTD_iff {A : Finset ℤ} : IsMSTD A ↔ #(A - A) < #(A + A) :=
  Iff.rfl

/-- A finite set of integers `A` is *More Differences Than Sums* (MDTS, or difference-dominated) if
`#(A + A) < #(A - A)`. -/
def IsMDTS (A : Finset ℤ) : Prop :=
  #(A + A) < #(A - A)

/-- Definitional unfolding of `IsMDTS`. -/
theorem isMDTS_def (A : Finset ℤ) : IsMDTS A = (#(A + A) < #(A - A)) :=
  rfl

/-- Characterization of `IsMDTS` in terms of sumset and difference-set cardinalities. -/
@[simp, grind =]
theorem isMDTS_iff {A : Finset ℤ} : IsMDTS A ↔ #(A + A) < #(A - A) :=
  Iff.rfl

/-- A finite set of integers `A` is *sum-difference balanced* if `#(A + A) = #(A - A)`. -/
def IsSumDiffBalanced (A : Finset ℤ) : Prop :=
  #(A + A) = #(A - A)

/-- Definitional unfolding of `IsSumDiffBalanced`. -/
theorem isSumDiffBalanced_def (A : Finset ℤ) : IsSumDiffBalanced A = (#(A + A) = #(A - A)) :=
  rfl

/-- Characterization of `IsSumDiffBalanced` in terms of sumset and difference-set cardinalities. -/
@[simp, grind =]
theorem isSumDiffBalanced_iff {A : Finset ℤ} : IsSumDiffBalanced A ↔ #(A + A) = #(A - A) :=
  Iff.rfl

/-- The empty integer finset is not MSTD. -/
theorem not_isMSTD_empty : ¬ IsMSTD (∅ : Finset ℤ) := by
  simp

/-- The empty integer finset is not MDTS. -/
theorem not_isMDTS_empty : ¬ IsMDTS (∅ : Finset ℤ) := by
  simp

/-- The empty integer finset is sum-difference balanced. -/
theorem isSumDiffBalanced_empty : IsSumDiffBalanced (∅ : Finset ℤ) := by
  simp

/-- Every singleton integer finset is sum-difference balanced. -/
theorem isSumDiffBalanced_singleton (a : ℤ) : IsSumDiffBalanced ({a} : Finset ℤ) := by
  simp

/-- Every MSTD integer finset is nonempty. -/
theorem IsMSTD.nonempty {A : Finset ℤ} (h : IsMSTD A) : A.Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  subst hne
  exact not_isMSTD_empty h

/-- Every MDTS integer finset is nonempty. -/
theorem IsMDTS.nonempty {A : Finset ℤ} (h : IsMDTS A) : A.Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  subst hne
  exact not_isMDTS_empty h

/-- An MSTD set cannot also be MDTS. -/
theorem IsMSTD.not_isMDTS {A : Finset ℤ} (h : IsMSTD A) : ¬ IsMDTS A := by
  rw [isMSTD_iff] at h
  rw [isMDTS_iff]
  omega

/-- An MDTS set cannot also be MSTD. -/
theorem IsMDTS.not_isMSTD {A : Finset ℤ} (h : IsMDTS A) : ¬ IsMSTD A := by
  rw [isMDTS_iff] at h
  rw [isMSTD_iff]
  omega

/-- An MSTD set cannot be sum-difference balanced. -/
theorem IsMSTD.not_isSumDiffBalanced {A : Finset ℤ} (h : IsMSTD A) : ¬ IsSumDiffBalanced A := by
  rw [isMSTD_iff] at h
  rw [isSumDiffBalanced_iff]
  omega

/-- An MDTS set cannot be sum-difference balanced. -/
theorem IsMDTS.not_isSumDiffBalanced {A : Finset ℤ} (h : IsMDTS A) : ¬ IsSumDiffBalanced A := by
  rw [isMDTS_iff] at h
  rw [isSumDiffBalanced_iff]
  omega

/-- The difference set `A - A` is closed under negation. -/
theorem neg_mem_sub_self {A : Finset ℤ} {d : ℤ} : -d ∈ A - A ↔ d ∈ A - A := by
  simp only [mem_sub]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨b, hb, a, ha, by omega⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, a, ha, by omega⟩

/-- Zero belongs to `A - A` whenever `A` is nonempty. -/
theorem zero_mem_sub_self {A : Finset ℤ} (hA : A.Nonempty) : (0 : ℤ) ∈ A - A := by
  obtain ⟨a, ha⟩ := hA
  rw [← sub_self a]
  exact sub_mem_sub ha ha

/-! ### Dilation and Translation Invariance -/

/-- Integer dilation `x · A = {x * a | a ∈ A}` of a finite set `A : Finset ℤ`. -/
def dilateSet (x : ℤ) (A : Finset ℤ) : Finset ℤ :=
  A.image (fun a ↦ x * a)

/-- Definitional unfolding of `dilateSet`. -/
theorem dilateSet_def (x : ℤ) (A : Finset ℤ) :
    dilateSet x A = A.image (fun a ↦ x * a) :=
  rfl

/-- Membership characterization for `dilateSet x A`. -/
theorem mem_dilateSet {x z : ℤ} {A : Finset ℤ} :
    z ∈ dilateSet x A ↔ ∃ a ∈ A, x * a = z := by
  rw [dilateSet_def, mem_image]

/-- For `x ≠ 0`, `x * a` belongs to `dilateSet x A` if and only if `a ∈ A`. -/
@[simp]
theorem mem_dilateSet_of_ne_zero {x a : ℤ} (hx : x ≠ 0) {A : Finset ℤ} :
    x * a ∈ dilateSet x A ↔ a ∈ A := by
  rw [mem_dilateSet]
  constructor
  · rintro ⟨b, hb, hba⟩
    exact mul_left_cancel₀ hx hba ▸ hb
  · intro ha
    exact ⟨a, ha, rfl⟩

/-- Nonzero integer dilation preserves cardinality. -/
theorem card_dilateSet_of_ne_zero {x : ℤ} (hx : x ≠ 0) (A : Finset ℤ) :
    #(dilateSet x A) = #A :=
  card_image_of_injective A (mul_right_injective₀ hx)

/-- Dilation by `1` is the identity on `Finset ℤ`. -/
@[simp]
theorem dilateSet_one (A : Finset ℤ) : dilateSet 1 A = A := by
  ext z
  simp [mem_dilateSet]

/-- Integer affine image `{x * a + y | a ∈ A}` of a finite set `A : Finset ℤ`. -/
def affineImage (x y : ℤ) (A : Finset ℤ) : Finset ℤ :=
  A.image (fun a ↦ x * a + y)

/-- Definitional unfolding of `affineImage`. -/
theorem affineImage_def (x y : ℤ) (A : Finset ℤ) :
    affineImage x y A = A.image (fun a ↦ x * a + y) :=
  rfl

/-- Membership characterization for `affineImage x y A`. -/
theorem mem_affineImage {x y z : ℤ} {A : Finset ℤ} :
    z ∈ affineImage x y A ↔ ∃ a ∈ A, x * a + y = z := by
  rw [affineImage_def, mem_image]

/-- Decomposition of an affine image into dilation followed by translation:
`affineImage x y A = dilateSet x A + {y}`. -/
theorem affineImage_eq_dilateSet_add_singleton (x y : ℤ) (A : Finset ℤ) :
    affineImage x y A = dilateSet x A + {y} := by
  ext z
  simp only [mem_affineImage, mem_add, mem_dilateSet, mem_singleton]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨x * a, ⟨a, ha, rfl⟩, y, rfl, rfl⟩
  · rintro ⟨u, ⟨a, ha, rfl⟩, v, rfl, rfl⟩
    exact ⟨a, ha, rfl⟩

/-- Unit-scale `affineImage 1 y A` coincides with pointwise translation `A + {y}`. -/
@[simp]
theorem affineImage_one (y : ℤ) (A : Finset ℤ) : affineImage 1 y A = A + {y} := by
  rw [affineImage_eq_dilateSet_add_singleton, dilateSet_one]

/-- Nonzero affine transformation preserves cardinality. -/
theorem card_affineImage {x : ℤ} (hx : x ≠ 0) (y : ℤ) (A : Finset ℤ) :
    #(affineImage x y A) = #A := by
  refine card_image_of_injective A fun a b hab ↦ ?_
  exact mul_left_cancel₀ hx (add_right_cancel hab)

/-- Sumset of an affine image:
`affineImage x y A + affineImage x y A = affineImage x (2 * y) (A + A)`. -/
theorem affineImage_add_affineImage (x y : ℤ) (A : Finset ℤ) :
    affineImage x y A + affineImage x y A = affineImage x (2 * y) (A + A) := by
  ext z
  simp only [mem_add, mem_affineImage]
  constructor
  · rintro ⟨u, ⟨a, ha, rfl⟩, v, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by ring⟩
  · rintro ⟨s, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨x * a + y, ⟨a, ha, rfl⟩, x * b + y, ⟨b, hb, rfl⟩, by ring⟩

/-- Difference set of an affine image:
`affineImage x y A - affineImage x y A = dilateSet x (A - A)`. -/
theorem affineImage_sub_affineImage (x y : ℤ) (A : Finset ℤ) :
    affineImage x y A - affineImage x y A = dilateSet x (A - A) := by
  ext z
  simp only [mem_sub, mem_affineImage, mem_dilateSet]
  constructor
  · rintro ⟨u, ⟨a, ha, rfl⟩, v, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, by ring⟩
  · rintro ⟨d, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨x * a + y, ⟨a, ha, rfl⟩, x * b + y, ⟨b, hb, rfl⟩, by ring⟩

/-- Sumset cardinality is invariant under nonzero integer dilation and translation. -/
theorem card_add_self_affineImage {x : ℤ} (hx : x ≠ 0) (y : ℤ) (A : Finset ℤ) :
    #(affineImage x y A + affineImage x y A) = #(A + A) := by
  rw [affineImage_add_affineImage, card_affineImage hx]

/-- Difference-set cardinality is invariant under nonzero integer dilation and translation. -/
theorem card_sub_self_affineImage {x : ℤ} (hx : x ≠ 0) (y : ℤ) (A : Finset ℤ) :
    #(affineImage x y A - affineImage x y A) = #(A - A) := by
  rw [affineImage_sub_affineImage, card_dilateSet_of_ne_zero hx]

/-- `IsMSTD` is invariant under nonzero integer dilation and translation. -/
@[simp high]
theorem isMSTD_affineImage_iff {x : ℤ} (hx : x ≠ 0) {y : ℤ} {A : Finset ℤ} :
    IsMSTD (affineImage x y A) ↔ IsMSTD A := by
  rw [isMSTD_iff, isMSTD_iff, card_add_self_affineImage hx, card_sub_self_affineImage hx]

/-- `IsMDTS` is invariant under nonzero integer dilation and translation. -/
@[simp high]
theorem isMDTS_affineImage_iff {x : ℤ} (hx : x ≠ 0) {y : ℤ} {A : Finset ℤ} :
    IsMDTS (affineImage x y A) ↔ IsMDTS A := by
  rw [isMDTS_iff, isMDTS_iff, card_add_self_affineImage hx, card_sub_self_affineImage hx]

/-- `IsSumDiffBalanced` is invariant under nonzero integer dilation and translation. -/
@[simp high]
theorem isSumDiffBalanced_affineImage_iff {x : ℤ} (hx : x ≠ 0) {y : ℤ} {A : Finset ℤ} :
    IsSumDiffBalanced (affineImage x y A) ↔ IsSumDiffBalanced A := by
  rw [isSumDiffBalanced_iff, isSumDiffBalanced_iff, card_add_self_affineImage hx,
    card_sub_self_affineImage hx]

/-- Sumset cardinality is invariant under pure translation `A + {y}`. -/
theorem card_add_self_add_singleton (y : ℤ) (A : Finset ℤ) :
    #((A + {y}) + (A + {y})) = #(A + A) := by
  rw [← affineImage_one, card_add_self_affineImage one_ne_zero]

/-- Difference-set cardinality is invariant under pure translation `A + {y}`. -/
theorem card_sub_self_add_singleton (y : ℤ) (A : Finset ℤ) :
    #((A + {y}) - (A + {y})) = #(A - A) := by
  rw [← affineImage_one, card_sub_self_affineImage one_ne_zero]

/-- `IsMSTD` is invariant under pure translation `A + {y}`. -/
theorem isMSTD_add_singleton_iff {y : ℤ} {A : Finset ℤ} :
    IsMSTD (A + {y}) ↔ IsMSTD A := by
  rw [← affineImage_one, isMSTD_affineImage_iff one_ne_zero]

/-- `IsMDTS` is invariant under pure translation `A + {y}`. -/
theorem isMDTS_add_singleton_iff {y : ℤ} {A : Finset ℤ} :
    IsMDTS (A + {y}) ↔ IsMDTS A := by
  rw [← affineImage_one, isMDTS_affineImage_iff one_ne_zero]

/-- `IsSumDiffBalanced` is invariant under pure translation `A + {y}`. -/
theorem isSumDiffBalanced_add_singleton_iff {y : ℤ} {A : Finset ℤ} :
    IsSumDiffBalanced (A + {y}) ↔ IsSumDiffBalanced A := by
  rw [← affineImage_one, isSumDiffBalanced_affineImage_iff one_ne_zero]

/-! ### Discrete Intervals, Symmetry, and Arithmetic Progressions -/

/-- Exact formula for the pointwise difference set of two nonempty discrete intervals in `ℤ`. -/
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

/-- The sumset of `[1, k]` with itself equals `[2, 2 * k]` for `1 ≤ k`. -/
theorem Icc_one_add_self {k : ℤ} (hk : 1 ≤ k) :
    Icc (1 : ℤ) k + Icc 1 k = Icc 2 (2 * k) := by
  rw [Icc_add_Icc_int hk hk]
  congr 1
  ring

/-- The difference set of `[1, k]` with itself equals `[1 - k, k - 1]` for `1 ≤ k`. -/
theorem Icc_one_sub_self {k : ℤ} (hk : 1 ≤ k) :
    Icc (1 : ℤ) k - Icc 1 k = Icc (1 - k) (k - 1) :=
  Icc_sub_Icc_int hk hk

/-- Every nonempty integer interval `[1, k]` (`1 ≤ k`) is sum-difference balanced. -/
theorem isSumDiffBalanced_Icc_one {k : ℤ} (hk : 1 ≤ k) :
    IsSumDiffBalanced (Icc 1 k) := by
  rw [isSumDiffBalanced_iff]
  have hsum : (#(Icc (1 : ℤ) k + Icc 1 k) : ℤ) = 2 * k - 1 := by
    rw [Icc_one_add_self hk, Int.card_Icc_of_le _ _ (by omega)]
    ring
  have hdiff : (#(Icc (1 : ℤ) k - Icc 1 k) : ℤ) = 2 * k - 1 := by
    rw [Icc_one_sub_self hk, Int.card_Icc_of_le _ _ (by omega)]
    ring
  exact Int.ofNat.inj (hsum.trans hdiff.symm)

/-- Explicit sumset, difference set, and equal cardinalities `5` for `{0, 1, 2}`. -/
theorem zero_one_two_sumset_diffset :
    ({0, 1, 2} : Finset ℤ) + {0, 1, 2} = {0, 1, 2, 3, 4} ∧
      ({0, 1, 2} : Finset ℤ) - {0, 1, 2} = {-2, -1, 0, 1, 2} ∧
      #(({0, 1, 2} : Finset ℤ) + {0, 1, 2}) = 5 ∧
      #(({0, 1, 2} : Finset ℤ) - {0, 1, 2}) = 5 := by
  decide

/-- A finite set of integers `A` is *symmetric with respect to `aStar`* if `aStar - A = A`,
modeled via `Finset.reflectAt aStar A = A`. -/
def IsSymmetricAt (aStar : ℤ) (A : Finset ℤ) : Prop :=
  Finset.reflectAt aStar A = A

/-- Definitional unfolding of `IsSymmetricAt`. -/
theorem isSymmetricAt_def (aStar : ℤ) (A : Finset ℤ) :
    IsSymmetricAt aStar A = (Finset.reflectAt aStar A = A) :=
  rfl

/-- Characterization of `IsSymmetricAt` as fixed-point equality under `Finset.reflectAt`. -/
@[simp, grind =]
theorem isSymmetricAt_iff {aStar : ℤ} {A : Finset ℤ} :
    IsSymmetricAt aStar A ↔ Finset.reflectAt aStar A = A :=
  Iff.rfl

/-- Membership invariance under reflection at `aStar` for a symmetric finset `A`. -/
theorem IsSymmetricAt.mem_iff {aStar x : ℤ} {A : Finset ℤ} (h : IsSymmetricAt aStar A) :
    aStar - x ∈ A ↔ x ∈ A := by
  rw [isSymmetricAt_iff] at h
  rw [← Finset.mem_reflectAt, h]

/-- Elementwise characterization of `IsSymmetricAt aStar A`. -/
theorem isSymmetricAt_iff_forall_mem {aStar : ℤ} {A : Finset ℤ} :
    IsSymmetricAt aStar A ↔ ∀ x ∈ A, aStar - x ∈ A := by
  rw [isSymmetricAt_iff]
  constructor
  · intro h x hx
    have hx' : aStar - x ∈ Finset.reflectAt aStar A :=
      Finset.mem_reflectAt.mpr (by simpa using hx)
    rwa [h] at hx'
  · intro h
    ext x
    rw [Finset.mem_reflectAt]
    constructor
    · intro hx
      simpa using h (aStar - x) hx
    · intro hx
      exact h x hx

/-- The union of two finsets symmetric at `aStar` is symmetric at `aStar`. -/
theorem IsSymmetricAt.union {aStar : ℤ} {A B : Finset ℤ}
    (hA : IsSymmetricAt aStar A) (hB : IsSymmetricAt aStar B) :
    IsSymmetricAt aStar (A ∪ B) := by
  rw [isSymmetricAt_iff_forall_mem] at hA hB ⊢
  intro x hx
  rcases mem_union.mp hx with hxA | hxB
  · exact mem_union_left B (hA x hxA)
  · exact mem_union_right A (hB x hxB)

/-- The set difference of two finsets symmetric at `aStar` is symmetric at `aStar`. -/
theorem IsSymmetricAt.sdiff {aStar : ℤ} {A B : Finset ℤ}
    (hA : IsSymmetricAt aStar A) (hB : IsSymmetricAt aStar B) :
    IsSymmetricAt aStar (A \ B) := by
  rw [isSymmetricAt_iff_forall_mem] at hA hB ⊢
  intro x hx
  rw [mem_sdiff] at hx ⊢
  refine ⟨hA x hx.1, fun hbx ↦ hx.2 ?_⟩
  simpa using hB (aStar - x) hbx

/-- Any reflected pair `{x, aStar - x}` is symmetric with respect to `aStar`. -/
theorem isSymmetricAt_pair (x aStar : ℤ) : IsSymmetricAt aStar {x, aStar - x} := by
  rw [isSymmetricAt_iff_forall_mem]
  intro y hy
  simp only [mem_insert, mem_singleton] at hy ⊢
  rcases hy with rfl | rfl <;> omega

/-- If `A` is symmetric with respect to `aStar`, then `A + A = (A - A) + {aStar}`. -/
theorem IsSymmetricAt.add_self_eq_sub_self_add_singleton {aStar : ℤ} {A : Finset ℤ}
    (h : IsSymmetricAt aStar A) : A + A = (A - A) + {aStar} := by
  ext z
  simp only [mem_add, mem_sub, mem_singleton]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x - (aStar - y), ⟨x, hx, aStar - y, h.mem_iff.mpr hy, rfl⟩, aStar, rfl, by omega⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, w, hw, rfl⟩
    subst w
    exact ⟨x, hx, aStar - y, h.mem_iff.mpr hy, by omega⟩

/-- Any integer finset symmetric with respect to `aStar` has `#(A + A) = #(A - A)`. -/
theorem IsSymmetricAt.card_add_self_eq_card_sub_self {aStar : ℤ} {A : Finset ℤ}
    (h : IsSymmetricAt aStar A) : #(A + A) = #(A - A) := by
  rw [h.add_self_eq_sub_self_add_singleton, ← affineImage_one, card_affineImage one_ne_zero]

/-- Any integer finset symmetric with respect to `aStar` is sum-difference balanced. -/
theorem IsSymmetricAt.isSumDiffBalanced {aStar : ℤ} {A : Finset ℤ}
    (h : IsSymmetricAt aStar A) : IsSumDiffBalanced A :=
  isSumDiffBalanced_iff.mpr h.card_add_self_eq_card_sub_self

/-- A finite set `A : Finset ℤ` is a non-trivial finite arithmetic progression if it is the
image of `[1, k]` (`1 ≤ k`) under a nonzero integer affine map `a ↦ x * a + y` (`x ≠ 0`). -/
def IsArithProg (A : Finset ℤ) : Prop :=
  ∃ (x y : ℤ) (k : ℕ), 1 ≤ k ∧ x ≠ 0 ∧ A = affineImage x y (Icc 1 (k : ℤ))

/-- Definitional unfolding of `IsArithProg`. -/
theorem isArithProg_def (A : Finset ℤ) :
    IsArithProg A =
      (∃ (x y : ℤ) (k : ℕ), 1 ≤ k ∧ x ≠ 0 ∧ A = affineImage x y (Icc 1 (k : ℤ))) :=
  rfl

/-- Logical characterization of `IsArithProg`. -/
theorem isArithProg_iff {A : Finset ℤ} :
    IsArithProg A ↔
      ∃ (x y : ℤ) (k : ℕ), 1 ≤ k ∧ x ≠ 0 ∧ A = affineImage x y (Icc 1 (k : ℤ)) :=
  Iff.rfl

/-- Every non-trivial finite arithmetic progression is nonempty. -/
theorem IsArithProg.nonempty {A : Finset ℤ} (hA : IsArithProg A) : A.Nonempty := by
  obtain ⟨x, y, k, hk, _, rfl⟩ := hA
  exact ⟨x * 1 + y, mem_affineImage.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩⟩

/-- Every non-trivial finite arithmetic progression `A` is symmetric with respect to
`min A + max A`. -/
theorem IsArithProg.isSymmetricAt_min_add_max {A : Finset ℤ} (hA : IsArithProg A) :
    IsSymmetricAt (A.min' hA.nonempty + A.max' hA.nonempty) A := by
  have hne := hA.nonempty
  obtain ⟨x, y, k, hk, hx, hAeq⟩ := hA
  have hk_int : (1 : ℤ) ≤ (k : ℤ) := by omega
  have h1_mem : x * 1 + y ∈ A := by
    rw [hAeq, mem_affineImage]
    exact ⟨1, mem_Icc.mpr ⟨le_rfl, hk_int⟩, rfl⟩
  have hk_mem : x * (k : ℤ) + y ∈ A := by
    rw [hAeq, mem_affineImage]
    exact ⟨(k : ℤ), mem_Icc.mpr ⟨hk_int, le_rfl⟩, rfl⟩
  have hsum_endpoints : A.min' hne + A.max' hne = x * (1 + (k : ℤ)) + 2 * y := by
    rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
    · have hmin : A.min' hne = x * (k : ℤ) + y := by
        refine le_antisymm (min'_le A _ hk_mem) (le_min' A _ _ fun z hz ↦ ?_)
        rw [hAeq, mem_affineImage] at hz
        obtain ⟨j, hj, rfl⟩ := hz
        rw [mem_Icc] at hj
        nlinarith
      have hmax : A.max' hne = x * 1 + y := by
        refine le_antisymm (max'_le A _ _ fun z hz ↦ ?_) (le_max' A _ h1_mem)
        rw [hAeq, mem_affineImage] at hz
        obtain ⟨j, hj, rfl⟩ := hz
        rw [mem_Icc] at hj
        nlinarith
      rw [hmin, hmax]
      ring
    · have hmin : A.min' hne = x * 1 + y := by
        refine le_antisymm (min'_le A _ h1_mem) (le_min' A _ _ fun z hz ↦ ?_)
        rw [hAeq, mem_affineImage] at hz
        obtain ⟨j, hj, rfl⟩ := hz
        rw [mem_Icc] at hj
        nlinarith
      have hmax : A.max' hne = x * (k : ℤ) + y := by
        refine le_antisymm (max'_le A _ _ fun z hz ↦ ?_) (le_max' A _ hk_mem)
        rw [hAeq, mem_affineImage] at hz
        obtain ⟨j, hj, rfl⟩ := hz
        rw [mem_Icc] at hj
        nlinarith
      rw [hmin, hmax]
      ring
  rw [hsum_endpoints, isSymmetricAt_iff_forall_mem]
  intro z hz
  rw [hAeq, mem_affineImage] at hz ⊢
  obtain ⟨j, hj, rfl⟩ := hz
  rw [mem_Icc] at hj
  exact ⟨1 + (k : ℤ) - j, mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩

/-- Every non-trivial finite arithmetic progression is sum-difference balanced. -/
theorem IsArithProg.isSumDiffBalanced {A : Finset ℤ} (hA : IsArithProg A) :
    IsSumDiffBalanced A :=
  hA.isSymmetricAt_min_add_max.isSumDiffBalanced

/-! ### Early MSTD Benchmarks and Conway's Symmetric Precursor -/

/-- Conway's minimal 8-element MSTD set `{0, 2, 3, 4, 7, 11, 12, 14}`. -/
def conwaySet : Finset ℤ :=
  {0, 2, 3, 4, 7, 11, 12, 14}

/-- Conway's set is nonempty. -/
theorem conwaySet_nonempty : conwaySet.Nonempty :=
  ⟨0, by simp [conwaySet]⟩

/-- Conway's set has cardinality `8`. -/
theorem card_conwaySet : #conwaySet = 8 := by
  decide

/-- Conway's set has `26` distinct pairwise sums. -/
theorem card_add_self_conwaySet : #(conwaySet + conwaySet) = 26 := by
  let S : Finset ℤ := (((Icc (0 : ℤ) 28).erase 1).erase 20).erase 27
  have hsub : ∀ x ∈ conwaySet, ∀ y ∈ conwaySet,
      0 ≤ x + y ∧ x + y ≤ 28 ∧ x + y ≠ 1 ∧ x + y ≠ 20 ∧ x + y ≠ 27 := by decide
  have hsup₁ : ∀ z ∈ Icc (0 : ℤ) 14, z ≠ 1 → ∃ x ∈ conwaySet, z - x ∈ conwaySet := by decide
  have hsup₂ : ∀ z ∈ Icc (15 : ℤ) 28, z ≠ 20 → z ≠ 27 →
      ∃ x ∈ conwaySet, z - x ∈ conwaySet := by decide
  have heq : conwaySet + conwaySet = S := by
    ext z
    simp only [S, mem_add, mem_erase, mem_Icc]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      have h := hsub x hx y hy
      omega
    · rintro ⟨hz27, hz20, hz1, hz0, hz28⟩
      by_cases h14 : z ≤ 14
      · obtain ⟨x, hx, hzx⟩ := hsup₁ z (mem_Icc.mpr ⟨hz0, h14⟩) hz1
        exact ⟨x, hx, z - x, hzx, by omega⟩
      · obtain ⟨x, hx, hzx⟩ := hsup₂ z (mem_Icc.mpr ⟨by omega, hz28⟩) hz20 hz27
        exact ⟨x, hx, z - x, hzx, by omega⟩
  rw [heq]
  have hm27 : (27 : ℤ) ∈ ((Icc (0 : ℤ) 28).erase 1).erase 20 := by
    simp only [mem_erase, mem_Icc]; omega
  have hm20 : (20 : ℤ) ∈ (Icc (0 : ℤ) 28).erase 1 := by
    simp only [mem_erase, mem_Icc]; omega
  have hm1 : (1 : ℤ) ∈ Icc (0 : ℤ) 28 := mem_Icc.mpr ⟨by omega, by omega⟩
  have hc : (#(Icc (0 : ℤ) 28) : ℤ) = 29 := by
    rw [Int.card_Icc_of_le _ _ (by omega)]
    norm_num
  rw [card_erase_of_mem hm27, card_erase_of_mem hm20, card_erase_of_mem hm1]
  omega

/-- Conway's set has `25` distinct pairwise differences. -/
theorem card_sub_self_conwaySet : #(conwaySet - conwaySet) = 25 := by
  let D : Finset ℤ := ((((Icc (-14 : ℤ) 14).erase (-13)).erase (-6)).erase 6).erase 13
  have hsub : ∀ x ∈ conwaySet, ∀ y ∈ conwaySet,
      -14 ≤ x - y ∧ x - y ≤ 14 ∧
        x - y ≠ -13 ∧ x - y ≠ -6 ∧ x - y ≠ 6 ∧ x - y ≠ 13 := by decide
  have hsup_nn : ∀ z ∈ Icc (0 : ℤ) 14, z ≠ 6 → z ≠ 13 →
      ∃ x ∈ conwaySet, x - z ∈ conwaySet := by decide
  have heq : conwaySet - conwaySet = D := by
    ext z
    simp only [D, mem_erase, mem_Icc]
    constructor
    · intro hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hz
      have h := hsub x hx y hy
      omega
    · rintro ⟨hz13, hz6, hzn6, hzn13, hlo, hhi⟩
      by_cases hz0 : 0 ≤ z
      · obtain ⟨x, hx, hxz⟩ := hsup_nn z (mem_Icc.mpr ⟨hz0, hhi⟩) hz6 hz13
        exact mem_sub.mpr ⟨x, hx, x - z, hxz, by omega⟩
      · rw [← neg_mem_sub_self]
        obtain ⟨x, hx, hxz⟩ := hsup_nn (-z) (mem_Icc.mpr ⟨by omega, by omega⟩)
          (by omega) (by omega)
        exact mem_sub.mpr ⟨x, hx, x - (-z), hxz, by omega⟩
  rw [heq]
  have hm13 : (13 : ℤ) ∈ (((Icc (-14 : ℤ) 14).erase (-13)).erase (-6)).erase 6 := by
    simp only [mem_erase, mem_Icc]; omega
  have hm6 : (6 : ℤ) ∈ ((Icc (-14 : ℤ) 14).erase (-13)).erase (-6) := by
    simp only [mem_erase, mem_Icc]; omega
  have hmn6 : (-6 : ℤ) ∈ (Icc (-14 : ℤ) 14).erase (-13) := by
    simp only [mem_erase, mem_Icc]; omega
  have hmn13 : (-13 : ℤ) ∈ Icc (-14 : ℤ) 14 := mem_Icc.mpr ⟨by omega, by omega⟩
  have hc : (#(Icc (-14 : ℤ) 14) : ℤ) = 29 := by
    rw [Int.card_Icc_of_le _ _ (by omega)]
    norm_num
  rw [card_erase_of_mem hm13, card_erase_of_mem hm6, card_erase_of_mem hmn6,
    card_erase_of_mem hmn13]
  omega

/-- Conway's set `{0, 2, 3, 4, 7, 11, 12, 14}` is MSTD. -/
theorem isMSTD_conwaySet : IsMSTD conwaySet := by
  rw [isMSTD_iff, card_sub_self_conwaySet, card_add_self_conwaySet]
  omega

/-- The 7-element symmetric precursor `{0, 2, 3, 7, 11, 12, 14}` of Conway's set. -/
def conwaySymmBase : Finset ℤ :=
  {0, 2, 3, 7, 11, 12, 14}

/-- `conwaySymmBase` is symmetric with respect to `14`. -/
theorem isSymmetricAt_conwaySymmBase : IsSymmetricAt 14 conwaySymmBase :=
  isSymmetricAt_iff_forall_mem.mpr (by decide)

/-- `conwaySymmBase` is sum-difference balanced. -/
theorem isSumDiffBalanced_conwaySymmBase : IsSumDiffBalanced conwaySymmBase :=
  isSymmetricAt_conwaySymmBase.isSumDiffBalanced

/-- Adjoining `4` to `conwaySymmBase` yields `conwaySet`. -/
theorem insert_four_conwaySymmBase : insert 4 conwaySymmBase = conwaySet := by
  ext x
  simp only [conwaySymmBase, conwaySet, mem_insert, mem_singleton]
  omega

/-- Marica's 9-element MSTD set `{1, 2, 3, 5, 8, 9, 13, 15, 16}`. -/
def maricaSet : Finset ℤ :=
  {1, 2, 3, 5, 8, 9, 13, 15, 16}

/-- Marica's set `{1, 2, 3, 5, 8, 9, 13, 15, 16}` is MSTD. -/
theorem isMSTD_maricaSet : IsMSTD maricaSet := by
  rw [isMSTD_iff]
  have hsup₁ : ∀ z ∈ Icc (2 : ℤ) 17, ∃ x ∈ maricaSet, z - x ∈ maricaSet := by decide
  have hsup₂ : ∀ z ∈ Icc (18 : ℤ) 32, z ≠ 27 → ∃ x ∈ maricaSet, z - x ∈ maricaSet := by decide
  have hadd_sub : (Icc (2 : ℤ) 32).erase 27 ⊆ maricaSet + maricaSet := by
    intro z hz
    rw [mem_erase, mem_Icc] at hz
    by_cases h17 : z ≤ 17
    · obtain ⟨x, hx, hzx⟩ := hsup₁ z (mem_Icc.mpr ⟨hz.2.1, h17⟩)
      exact mem_add.mpr ⟨x, hx, z - x, hzx, by omega⟩
    · obtain ⟨x, hx, hzx⟩ := hsup₂ z (mem_Icc.mpr ⟨by omega, hz.2.2⟩) hz.1
      exact mem_add.mpr ⟨x, hx, z - x, hzx, by omega⟩
  have hbounds : ∀ x ∈ maricaSet, 1 ≤ x ∧ x ≤ 16 := by decide
  have hno9 : ∀ x ∈ maricaSet, x - 9 ∉ maricaSet := by decide
  have hsub_sub : maricaSet - maricaSet ⊆ ((Icc (-15 : ℤ) 15).erase (-9)).erase 9 := by
    intro d hd
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hd
    have hx' := hbounds x hx
    have hy' := hbounds y hy
    simp only [mem_erase, mem_Icc]
    refine ⟨fun h9 ↦ ?_, fun hn9 ↦ ?_, by omega, by omega⟩
    · have hy_eq : y = x - 9 := by omega
      exact hno9 x hx (hy_eq ▸ hy)
    · have hx_eq : x = y - 9 := by omega
      exact hno9 y hy (hx_eq ▸ hx)
  have hle_add := card_le_card hadd_sub
  have hle_sub := card_le_card hsub_sub
  have hm27 : (27 : ℤ) ∈ Icc (2 : ℤ) 32 := mem_Icc.mpr ⟨by omega, by omega⟩
  have hm9 : (9 : ℤ) ∈ (Icc (-15 : ℤ) 15).erase (-9) := by
    simp only [mem_erase, mem_Icc]; omega
  have hmn9 : (-9 : ℤ) ∈ Icc (-15 : ℤ) 15 := mem_Icc.mpr ⟨by omega, by omega⟩
  have hc_add : (#(Icc (2 : ℤ) 32) : ℤ) = 31 := by
    rw [Int.card_Icc_of_le _ _ (by omega)]
    norm_num
  have hc_sub : (#(Icc (-15 : ℤ) 15) : ℤ) = 31 := by
    rw [Int.card_Icc_of_le _ _ (by omega)]
    norm_num
  rw [card_erase_of_mem hm27] at hle_add
  rw [card_erase_of_mem hm9, card_erase_of_mem hmn9] at hle_sub
  omega

/-- The 17-element Freiman–Pigarev MSTD set
`{0, 1, 2, 4, 5, 9, 12, 13, 14, 16, 17, 21, 24, 25, 26, 28, 29}`. -/
def freimanPigarevSet : Finset ℤ :=
  {0, 1, 2, 4, 5, 9, 12, 13, 14, 16, 17, 21, 24, 25, 26, 28, 29}

private lemma freimanPigarevSet_add_self :
    freimanPigarevSet + freimanPigarevSet = Icc 0 58 := by
  let B₀ : Finset ℤ := {0, 1, 2, 4, 5, 9}
  let C₀ : Finset ℤ := {0, 1, 2, 4, 5}
  have hB₀_sub : B₀ + ({0} : Finset ℤ) ⊆ freimanPigarevSet := by decide
  have hB₁_sub : B₀ + ({12} : Finset ℤ) ⊆ freimanPigarevSet := by decide
  have hC₂_sub : C₀ + ({24} : Finset ℤ) ⊆ freimanPigarevSet := by decide
  have hBB : Icc (0 : ℤ) 11 ⊆ B₀ + B₀ := by decide
  have hBC : Icc (0 : ℤ) 11 ⊆ B₀ + C₀ := by decide
  have hCC : Icc (0 : ℤ) 10 ⊆ C₀ + C₀ := by decide
  have hbounds : ∀ x ∈ freimanPigarevSet, 0 ≤ x ∧ x ≤ 29 := by decide
  have hshift : ∀ {X Y : Finset ℤ} {a b z : ℤ},
      X + ({a} : Finset ℤ) ⊆ freimanPigarevSet →
      Y + ({b} : Finset ℤ) ⊆ freimanPigarevSet →
      z - (a + b) ∈ X + Y → z ∈ freimanPigarevSet + freimanPigarevSet := by
    intro X Y a b z hX hY hz
    obtain ⟨u, hu, v, hv, huv⟩ := mem_add.mp hz
    have heq : (u + a) + (v + b) = z := by omega
    exact heq ▸ add_mem_add (hX (add_mem_add hu (mem_singleton_self a)))
      (hY (add_mem_add hv (mem_singleton_self b)))
  apply Subset.antisymm
  · intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
    have hx' := hbounds x hx
    have hy' := hbounds y hy
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro z hz
    rw [mem_Icc] at hz
    by_cases h11 : z ≤ 11
    · exact hshift hB₀_sub hB₀_sub (hBB (mem_Icc.mpr ⟨by omega, by omega⟩))
    · by_cases h23 : z ≤ 23
      · exact hshift hB₀_sub hB₁_sub (hBB (mem_Icc.mpr ⟨by omega, by omega⟩))
      · by_cases h35 : z ≤ 35
        · exact hshift hB₁_sub hB₁_sub (hBB (mem_Icc.mpr ⟨by omega, by omega⟩))
        · by_cases h47 : z ≤ 47
          · exact hshift hB₁_sub hC₂_sub (hBC (mem_Icc.mpr ⟨by omega, by omega⟩))
          · exact hshift hC₂_sub hC₂_sub (hCC (mem_Icc.mpr ⟨by omega, by omega⟩))

/-- The Freiman–Pigarev set is MSTD. -/
theorem isMSTD_freimanPigarevSet : IsMSTD freimanPigarevSet := by
  rw [isMSTD_iff, freimanPigarevSet_add_self]
  have hbounds : ∀ x ∈ freimanPigarevSet, 0 ≤ x ∧ x ≤ 29 := by decide
  have hno6 : ∀ x ∈ freimanPigarevSet, x - 6 ∉ freimanPigarevSet := by decide
  have hsub : freimanPigarevSet - freimanPigarevSet ⊆ (Icc (-29 : ℤ) 29).erase 6 := by
    intro d hd
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hd
    have hx' := hbounds x hx
    have hy' := hbounds y hy
    refine mem_erase.mpr ⟨fun h6 ↦ ?_, mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hy_eq : y = x - 6 := by omega
    exact hno6 x hx (hy_eq ▸ hy)
  have hle := card_le_card hsub
  have h6_mem : (6 : ℤ) ∈ Icc (-29) 29 := mem_Icc.mpr ⟨by omega, by omega⟩
  rw [card_erase_of_mem h6_mem] at hle
  have hc_pos : (#(Icc (0 : ℤ) 58) : ℤ) = 59 := by
    rw [Int.card_Icc_of_le _ _ (by omega)]
    norm_num
  have hc_sym : (#(Icc (-29 : ℤ) 29) : ℤ) = 59 := by
    rw [Int.card_Icc_of_le _ _ (by omega)]
    norm_num
  omega

/-! ### 1-Indexed Alternating Chains, Non-Filling-In, Diameter, and Density -/

/-- A 1-indexed sequence `seq : ℕ → Finset ℤ` is an *alternating MSTD/MDTS chain* if
`seq i ⊂ seq (i + 1)` for every `i ≥ 1`, `seq (2 * r - 1)` is MSTD for every `r ≥ 1`, and
`seq (2 * r)` is MDTS for every `r ≥ 1`. -/
def IsAlternatingChain (seq : ℕ → Finset ℤ) : Prop :=
  (∀ i, 1 ≤ i → seq i ⊂ seq (i + 1)) ∧
    (∀ r, 1 ≤ r → IsMSTD (seq (2 * r - 1))) ∧
    (∀ r, 1 ≤ r → IsMDTS (seq (2 * r)))

/-- Definitional unfolding of `IsAlternatingChain`. -/
theorem isAlternatingChain_def (seq : ℕ → Finset ℤ) :
    IsAlternatingChain seq =
      ((∀ i, 1 ≤ i → seq i ⊂ seq (i + 1)) ∧
        (∀ r, 1 ≤ r → IsMSTD (seq (2 * r - 1))) ∧
        (∀ r, 1 ≤ r → IsMDTS (seq (2 * r)))) :=
  rfl

/-- Logical characterization of `IsAlternatingChain`. -/
theorem isAlternatingChain_iff {seq : ℕ → Finset ℤ} :
    IsAlternatingChain seq ↔
      (∀ i, 1 ≤ i → seq i ⊂ seq (i + 1)) ∧
        (∀ r, 1 ≤ r → IsMSTD (seq (2 * r - 1))) ∧
        (∀ r, 1 ≤ r → IsMDTS (seq (2 * r))) :=
  Iff.rfl

/-- One-step strict containment `seq i ⊂ seq (i + 1)` along an alternating chain (`1 ≤ i`). -/
theorem IsAlternatingChain.ssubset_step {seq : ℕ → Finset ℤ} (h : IsAlternatingChain seq)
    {i : ℕ} (hi : 1 ≤ i) : seq i ⊂ seq (i + 1) :=
  h.1 i hi

/-- Strict containment `seq i ⊂ seq j` for `1 ≤ i < j` along an alternating chain. -/
theorem IsAlternatingChain.ssubset_of_lt {seq : ℕ → Finset ℤ} (h : IsAlternatingChain seq)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : seq i ⊂ seq j := by
  induction j, hij using Nat.le_induction with
  | base => exact h.ssubset_step hi
  | succ k hik ih => exact ih.trans (h.ssubset_step (by omega))

/-- Monotonicity `seq i ⊆ seq j` for `1 ≤ i ≤ j` along an alternating chain. -/
theorem IsAlternatingChain.subset_of_le {seq : ℕ → Finset ℤ} (h : IsAlternatingChain seq)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : seq i ⊆ seq j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact Subset.rfl
  · exact (h.ssubset_of_lt hi hlt).subset

/-- The initial set `seq 1` of an alternating chain is MSTD. -/
theorem IsAlternatingChain.isMSTD_one {seq : ℕ → Finset ℤ} (h : IsAlternatingChain seq) :
    IsMSTD (seq 1) := by
  simpa using h.2.1 1 le_rfl

/-- Odd-indexed terms `seq (2 * r - 1)` (`1 ≤ r`) of an alternating chain are MSTD. -/
theorem IsAlternatingChain.isMSTD_two_mul_sub_one {seq : ℕ → Finset ℤ}
    (h : IsAlternatingChain seq) {r : ℕ} (hr : 1 ≤ r) : IsMSTD (seq (2 * r - 1)) :=
  h.2.1 r hr

/-- Odd-indexed terms `seq (2 * l + 1)` (`l : ℕ`) of an alternating chain are MSTD. -/
theorem IsAlternatingChain.isMSTD_two_mul_add_one {seq : ℕ → Finset ℤ}
    (h : IsAlternatingChain seq) (l : ℕ) : IsMSTD (seq (2 * l + 1)) := by
  have hr := h.2.1 (l + 1) (by omega)
  have heq : 2 * (l + 1) - 1 = 2 * l + 1 := by omega
  rwa [heq] at hr

/-- Even-indexed terms `seq (2 * l)` (`1 ≤ l`) of an alternating chain are MDTS. -/
theorem IsAlternatingChain.isMDTS_two_mul {seq : ℕ → Finset ℤ} (h : IsAlternatingChain seq)
    {l : ℕ} (hl : 1 ≤ l) : IsMDTS (seq (2 * l)) :=
  h.2.2 l hl

/-- Every term `seq i` (`1 ≤ i`) of an alternating chain is nonempty. -/
theorem IsAlternatingChain.nonempty {seq : ℕ → Finset ℤ} (h : IsAlternatingChain seq)
    {i : ℕ} (hi : 1 ≤ i) : (seq i).Nonempty :=
  h.isMSTD_one.nonempty.mono (h.subset_of_le le_rfl hi)

/-- A 1-indexed sequence `seq : ℕ → Finset ℤ` satisfies the *non-filling-in* constraint if any
integer `x ∈ [min(seq k), max(seq k)]` missing from `seq k` (`1 ≤ k`) remains absent from
`seq n` for all `n > k`. -/
def IsNonFillingIn (seq : ℕ → Finset ℤ) : Prop :=
  ∀ k, 1 ≤ k → ∀ (hne : (seq k).Nonempty) (x : ℤ),
    x ∈ Icc ((seq k).min' hne) ((seq k).max' hne) → x ∉ seq k → ∀ n, k < n → x ∉ seq n

/-- Definitional unfolding of `IsNonFillingIn`. -/
theorem isNonFillingIn_def (seq : ℕ → Finset ℤ) :
    IsNonFillingIn seq =
      (∀ k, 1 ≤ k → ∀ (hne : (seq k).Nonempty) (x : ℤ),
        x ∈ Icc ((seq k).min' hne) ((seq k).max' hne) → x ∉ seq k → ∀ n, k < n → x ∉ seq n) :=
  rfl

/-- Logical characterization of `IsNonFillingIn`. -/
theorem isNonFillingIn_iff {seq : ℕ → Finset ℤ} :
    IsNonFillingIn seq ↔
      ∀ k, 1 ≤ k → ∀ (hne : (seq k).Nonempty) (x : ℤ),
        x ∈ Icc ((seq k).min' hne) ((seq k).max' hne) → x ∉ seq k → ∀ n, k < n → x ∉ seq n :=
  Iff.rfl

private lemma subset_of_step_subset {seq : ℕ → Finset ℤ}
    (hsub : ∀ i, 1 ≤ i → seq i ⊆ seq (i + 1)) {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    seq k ⊆ seq m := by
  induction m, hkm using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j hkj ih => exact ih.trans (hsub j (by omega))

/-- Outer-fringe criterion for `IsNonFillingIn`: if `seq` is monotone for `i ≥ 1` and every newly
added element `x ∈ seq (i + 1) \ seq i` lies strictly outside `[min(seq i), max(seq i)]`, then
`seq` satisfies `IsNonFillingIn`. -/
theorem isNonFillingIn_of_step_outside_Icc {seq : ℕ → Finset ℤ}
    (hsub : ∀ i, 1 ≤ i → seq i ⊆ seq (i + 1))
    (hout : ∀ i, 1 ≤ i → ∀ (hne : (seq i).Nonempty) (x : ℤ),
      x ∈ seq (i + 1) \ seq i → x < (seq i).min' hne ∨ (seq i).max' hne < x) :
    IsNonFillingIn seq := by
  intro k hk hne x hxIcc hxk n hkn
  rw [mem_Icc] at hxIcc
  suffices hall : ∀ m, k ≤ m → x ∉ seq m from hall n (Nat.le_of_lt hkn)
  intro m hkm
  induction m, hkm using Nat.le_induction with
  | base => exact hxk
  | succ j hkj ih =>
    intro hx_succ
    have hsub_kj : seq k ⊆ seq j := subset_of_step_subset hsub hk hkj
    have hnej : (seq j).Nonempty := hne.mono hsub_kj
    have hmin_le : (seq j).min' hnej ≤ (seq k).min' hne :=
      min'_le (seq j) _ (hsub_kj (min'_mem (seq k) hne))
    have hmax_le : (seq k).max' hne ≤ (seq j).max' hnej :=
      le_max' (seq j) _ (hsub_kj (max'_mem (seq k) hne))
    have hout := hout j (by omega) hnej x (mem_sdiff.mpr ⟨hx_succ, ih⟩)
    omega

/-- Integer diameter `max A - min A` of a nonempty finite integer set `A`. -/
def setDiameter (A : Finset ℤ) (hA : A.Nonempty) : ℤ :=
  A.max' hA - A.min' hA

/-- Definitional unfolding of `setDiameter`. -/
theorem setDiameter_def (A : Finset ℤ) (hA : A.Nonempty) :
    setDiameter A hA = A.max' hA - A.min' hA :=
  rfl

/-- The diameter of any nonempty integer finset is nonnegative. -/
theorem setDiameter_nonneg (A : Finset ℤ) (hA : A.Nonempty) : 0 ≤ setDiameter A hA := by
  rw [setDiameter_def]
  exact sub_nonneg.mpr (min'_le A _ (max'_mem A hA))

/-- Any integer finset of cardinality at least `2` has strictly positive diameter. -/
theorem setDiameter_pos_of_two_le_card {A : Finset ℤ} (hA : A.Nonempty) (hc : 2 ≤ #A) :
    0 < setDiameter A hA := by
  rw [setDiameter_def]
  by_contra hle
  have hsub : A ⊆ {A.min' hA} := by
    intro x hx
    have hmin := min'_le A x hx
    have hmax := le_max' A x hx
    exact mem_singleton.mpr (by omega)
  have hcard := card_le_card hsub
  rw [card_singleton] at hcard
  omega

/-- Conway's set `{0, 2, 3, 4, 7, 11, 12, 14}` has diameter `14`. -/
theorem setDiameter_conwaySet (h : conwaySet.Nonempty := conwaySet_nonempty) :
    setDiameter conwaySet h = 14 := by
  rw [setDiameter_def]
  have hmin : conwaySet.min' h = 0 := by
    refine le_antisymm (min'_le _ 0 (by simp [conwaySet])) (le_min' _ _ _ fun x hx ↦ ?_)
    simp only [conwaySet, mem_insert, mem_singleton] at hx
    omega
  have hmax : conwaySet.max' h = 14 := by
    refine le_antisymm (max'_le _ _ _ fun x hx ↦ ?_) (le_max' _ 14 (by simp [conwaySet]))
    simp only [conwaySet, mem_insert, mem_singleton] at hx
    omega
  rw [hmin, hmax]
  norm_num

/-- Rational density `(#A : ℚ) / (setDiameter A hA : ℚ)` of a nonempty integer finset `A`. -/
def setDensity (A : Finset ℤ) (hA : A.Nonempty) : ℚ :=
  (#A : ℚ) / (setDiameter A hA : ℚ)

/-- Definitional unfolding of `setDensity`. -/
theorem setDensity_def (A : Finset ℤ) (hA : A.Nonempty) :
    setDensity A hA = (#A : ℚ) / (setDiameter A hA : ℚ) :=
  rfl

/-- Whenever `A` has strictly positive diameter, `setDensity A hA` is strictly positive. -/
theorem setDensity_pos_of_pos_setDiameter {A : Finset ℤ} (hA : A.Nonempty)
    (hd : 0 < setDiameter A hA) : 0 < setDensity A hA := by
  rw [setDensity_def]
  exact div_pos (Nat.cast_pos.mpr hA.card_pos) (Int.cast_pos.mpr hd)

/-- Conway's set has exact rational density `8 / 14 = 4 / 7`. -/
theorem setDensity_conwaySet (h : conwaySet.Nonempty := conwaySet_nonempty) :
    setDensity conwaySet h = 4 / 7 := by
  rw [setDensity_def, card_conwaySet, setDiameter_conwaySet h]
  norm_num

end Papers.arxiv_2509_12829
