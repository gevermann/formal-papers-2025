module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Osmin Ferrer, Kandy Ferrer, Jaffeth Cure,
   "Functions of bounded variation arising from a generalized two-normed space",
   arXiv:2504.19068 (v1), https://arxiv.org/abs/2504.19068v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.TwoNormedSpace.Examples

/-!
# Generalized Two-Normed Spaces, Slice Seminorms, and `(2, k)`-Completeness

This module formalizes Section 3 (Preliminaries) of Osmin Ferrer, Kandy Ferrer, and Jaffeth Cure,
*Functions of bounded variation arising from a generalized two-normed space* (`arXiv:2504.19068v1`),
under standard Lean axioms.

Given complex vector spaces `A` and `B` and a subset `W ⊆ A × B` whose horizontal and vertical
slices `W^b = {a ∈ A | (a, b) ∈ W}` and `W_a = {b ∈ B | (a, b) ∈ W}` are `ℂ`-vector subspaces,
Lewandowska's generalized two-norm `‖·, ·‖ : W → [0, ∞)` is separately `ℂ`-homogeneous and
separately subadditive along slice-compatible sums. Fixing `k : B` induces a canonical `ℂ`-seminorm
`sliceSeminorm k` on the left-slice subspace `W^k`. We also formalize `(2, k)`-bounded interval
mappings, symmetric relation domains `E = E⁻¹`, generalized symmetric two-norms and their canonical
embedding into `GeneralizedTwoNorm`, the bridges from Gähler `2`-normed spaces and complex
seminormed spaces, the reverse triangle inequality, and `k`-convergence, `k`-Cauchy sequences, and
generalized `(2, k)`-Banach completeness.

## Main declarations

* `Papers.arxiv_2504_19068.leftSliceSet`, `Papers.arxiv_2504_19068.rightSliceSet`,
  `Papers.arxiv_2504_19068.GeneralizedTwoNorm`,
  `Papers.arxiv_2504_19068.GeneralizedTwoNormSpace`: slice sets, Lewandowska generalized
  two-norms on slice-linear subsets `W ⊆ A × B`, and full-product generalized two-normed spaces.
* `Papers.arxiv_2504_19068.GeneralizedTwoNorm.eval`,
  `Papers.arxiv_2504_19068.GeneralizedTwoNorm.sliceNorm`,
  `Papers.arxiv_2504_19068.GeneralizedTwoNorm.sliceSeminorm`,
  `Papers.arxiv_2504_19068.GeneralizedTwoNorm.inf_leftSlice_le_add`: point evaluation, slice
  seminorm on `W^k`, bundled `Seminorm ℂ (N.leftSlice k)`, and the slice inclusion
  `W^k ⊓ W^l ≤ W^{k + l}`.
* `Papers.arxiv_2504_19068.complexPairTwoNormOn`,
  `Papers.arxiv_2504_19068.complexPairTwoNorm`,
  `Papers.arxiv_2504_19068.orthoPairSet`, `Papers.arxiv_2504_19068.orthoPairTwoNorm`:
  Euclidean-scalar generalized two-norm `(w, k) ↦ √(‖w₁‖² + ‖w₂‖²) ‖k‖` on `ℂ² × ℂ` (and any
  slice-closed `W ⊆ ℂ² × ℂ`) together with a genuine proper-subset benchmark on `orthoPairSet`.
* `Papers.arxiv_2504_19068.GeneralizedTwoNorm.IsTwoKBounded`: `(2, k)`-bounded mappings on
  `Set.Icc a b`.
* `Papers.arxiv_2504_19068.IsSymmetricRelSet`,
  `Papers.arxiv_2504_19068.isSymmetricRelSet_iff_swap_image_eq`,
  `Papers.arxiv_2504_19068.GeneralizedSymmetricTwoNorm`,
  `Papers.arxiv_2504_19068.GeneralizedSymmetricTwoNormSpace`,
  `Papers.arxiv_2504_19068.GeneralizedSymmetricTwoNorm.toGeneralizedTwoNorm`: symmetric relation
  domains `E = E⁻¹` and generalized symmetric two-norms.
* `Papers.arxiv_2504_19068.ofGahlerTwoNormedSpace`,
  `Papers.arxiv_2504_19068.ofGahlerTwoNormedSpace_euclideanSpace_fin_two_basis`,
  `Papers.arxiv_2504_19068.ofSeminormedSpaces`,
  `Papers.arxiv_2504_19068.ofSeminormedSpaceSelf`,
  `Papers.arxiv_2504_19068.GeneralizedTwoNorm.abs_eval_sub_eval_le`,
  `Papers.arxiv_2504_19068.GeneralizedTwoNorm.abs_sliceNorm_sub_sliceNorm_le`: canonical
  constructions from Gähler `2`-normed spaces and complex seminormed spaces, and the reverse
  triangle inequality.
* `Papers.arxiv_2504_19068.GeneralizedTwoNorm.IsTwoKTendsto`,
  `Papers.arxiv_2504_19068.GeneralizedTwoNorm.IsTwoKCauchySeq`,
  `Papers.arxiv_2504_19068.GeneralizedTwoNorm.IsGeneralizedTwoKBanach`,
  `Papers.arxiv_2504_19068.isGeneralizedTwoKBanach_ofSeminormedSpaces`,
  `Papers.arxiv_2504_19068.isGeneralizedTwoKBanach_complexPairTwoNorm`: `k`-convergence,
  `k`-Cauchy sequences, and generalized `(2, k)`-Banach completeness.

## Source correspondence

* `main.tex`, Section 3 (lines 108–221):
  - Definition (lines 109–128): `leftSliceSet`, `rightSliceSet`, `GeneralizedTwoNorm`,
    `GeneralizedTwoNormSpace`, `GeneralizedTwoNorm.eval`, `GeneralizedTwoNorm.sliceNorm`,
    `GeneralizedTwoNorm.sliceSeminorm`.
  - Example `\label{generaltwo-norma}` (lines 131–158): `complexPairTwoNormOn`,
    `complexPairTwoNorm`, plus proper-subset benchmark `orthoPairSet`, `orthoPairTwoNorm`.
  - Definition (lines 160–166): `GeneralizedTwoNorm.IsTwoKBounded`,
    `GeneralizedTwoNorm.isTwoKBounded_def`, `GeneralizedTwoNorm.isTwoKBounded_iff`.
  - Remark (lines 168–174) and Definition (lines 178–189): `IsSymmetricRelSet`,
    `isSymmetricRelSet_iff_swap_image_eq`, `GeneralizedSymmetricTwoNorm`,
    `GeneralizedSymmetricTwoNormSpace`, `GeneralizedSymmetricTwoNorm.toGeneralizedTwoNorm`.
  - Proposition `\label{simgen}` (lines 191–193): `ofGahlerTwoNormedSpace`,
    `ofGahlerTwoNormedSpace_euclideanSpace_fin_two_eval`,
    `ofGahlerTwoNormedSpace_euclideanSpace_fin_two_basis`.
  - Proposition `\label{seminormados}` (lines 196–201): `ofSeminormedSpaces`,
    `ofSeminormedSpaceSelf`.
  - Proposition `\label{consecuencia triangular}` (lines 205–208):
    `GeneralizedTwoNorm.abs_eval_sub_eval_le`, `GeneralizedTwoNorm.abs_sliceNorm_sub_sliceNorm_le`.
  - Definitions (lines 210–220): `GeneralizedTwoNorm.IsTwoKTendsto`,
    `GeneralizedTwoNorm.IsTwoKCauchySeq`, `GeneralizedTwoNorm.IsGeneralizedTwoKBanach`,
    `GeneralizedTwoNorm.IsTwoKTendsto.isTwoKCauchySeq`,
    `isGeneralizedTwoKBanach_ofSeminormedSpaces`, `isGeneralizedTwoKBanach_complexPairTwoNorm`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix

namespace Papers.arxiv_2504_19068

/-! ### Section 1: Lewandowska generalized two-norms and slice seminorms -/

/-- The left (first-coordinate) slice `W^b = {a ∈ A | (a, b) ∈ W}` of a binary relation
`W : Set (A × B)` at `b : B`. -/
def leftSliceSet {A B : Type*} (W : Set (A × B)) (b : B) : Set A :=
  {a : A | (a, b) ∈ W}

/-- Definitional unfolding of `leftSliceSet`. -/
theorem leftSliceSet_def {A B : Type*} (W : Set (A × B)) (b : B) :
    leftSliceSet W b = {a : A | (a, b) ∈ W} := rfl

/-- Membership in `leftSliceSet W b` is equivalent to `(a, b) ∈ W`. -/
@[simp, grind =]
theorem mem_leftSliceSet_iff {A B : Type*} {W : Set (A × B)} {a : A} {b : B} :
    a ∈ leftSliceSet W b ↔ (a, b) ∈ W := Iff.rfl

/-- The right (second-coordinate) slice `W_a = {b ∈ B | (a, b) ∈ W}` of a binary relation
`W : Set (A × B)` at `a : A`. -/
def rightSliceSet {A B : Type*} (W : Set (A × B)) (a : A) : Set B :=
  {b : B | (a, b) ∈ W}

/-- Definitional unfolding of `rightSliceSet`. -/
theorem rightSliceSet_def {A B : Type*} (W : Set (A × B)) (a : A) :
    rightSliceSet W a = {b : B | (a, b) ∈ W} := rfl

/-- Membership in `rightSliceSet W a` is equivalent to `(a, b) ∈ W`. -/
@[simp, grind =]
theorem mem_rightSliceSet_iff {A B : Type*} {W : Set (A × B)} {a : A} {b : B} :
    b ∈ rightSliceSet W a ↔ (a, b) ∈ W := Iff.rfl

/-- A **generalized two-norm** on a subset `W : Set (A × B)` of the product of two `ℂ`-vector
spaces `A` and `B` (Lewandowska, 1999, 2004): each left slice `W^b` is a `ℂ`-subspace of `A`, each
right slice `W_a` is a `ℂ`-subspace of `B`, and `toFun : W → ℝ` is nonnegative, separately
`ℂ`-homogeneous (`(G1)`), and separately subadditive (`(G2)`, `(G3)`). -/
structure GeneralizedTwoNorm {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (W : Set (A × B)) where
  /-- Left slice `W^b = {a ∈ A | (a, b) ∈ W}` as a `ℂ`-subspace of `A`. -/
  leftSlice : B → Submodule ℂ A
  /-- Membership in `leftSlice b` coincides with `(a, b) ∈ W`. -/
  mem_leftSlice_iff : ∀ (a : A) (b : B), a ∈ leftSlice b ↔ (a, b) ∈ W
  /-- Right slice `W_a = {b ∈ B | (a, b) ∈ W}` as a `ℂ`-subspace of `B`. -/
  rightSlice : A → Submodule ℂ B
  /-- Membership in `rightSlice a` coincides with `(a, b) ∈ W`. -/
  mem_rightSlice_iff : ∀ (a : A) (b : B), b ∈ rightSlice a ↔ (a, b) ∈ W
  /-- Underlying real-valued generalized two-norm map on `W`. -/
  toFun : W → ℝ
  /-- Nonnegativity `0 ≤ ‖a, b‖` on `W`. -/
  nonneg' : ∀ p : W, 0 ≤ toFun p
  /-- Right scalar homogeneity `(G1)`: `‖a, α • b‖ = ‖α‖ * ‖a, b‖` for `(a, b) ∈ W`. -/
  smul_right' : ∀ (α : ℂ) (a : A) (b : B) (hab : (a, b) ∈ W),
    toFun ⟨(a, α • b),
      (mem_rightSlice_iff a (α • b)).mp ((rightSlice a).smul_mem α
        ((mem_rightSlice_iff a b).mpr hab))⟩ = ‖α‖ * toFun ⟨(a, b), hab⟩
  /-- Left scalar homogeneity `(G1)`: `‖α • a, b‖ = ‖α‖ * ‖a, b‖` for `(a, b) ∈ W`. -/
  smul_left' : ∀ (α : ℂ) (a : A) (b : B) (hab : (a, b) ∈ W),
    toFun ⟨(α • a, b),
      (mem_leftSlice_iff (α • a) b).mp ((leftSlice b).smul_mem α
        ((mem_leftSlice_iff a b).mpr hab))⟩ = ‖α‖ * toFun ⟨(a, b), hab⟩
  /-- Right triangle inequality `(G2)`: `‖a, b + c‖ ≤ ‖a, b‖ + ‖a, c‖` for `(a, b), (a, c) ∈ W`. -/
  add_right_le' : ∀ (a : A) (b c : B) (hab : (a, b) ∈ W) (hac : (a, c) ∈ W),
    toFun ⟨(a, b + c),
      (mem_rightSlice_iff a (b + c)).mp ((rightSlice a).add_mem
        ((mem_rightSlice_iff a b).mpr hab) ((mem_rightSlice_iff a c).mpr hac))⟩ ≤
      toFun ⟨(a, b), hab⟩ + toFun ⟨(a, c), hac⟩
  /-- Left triangle inequality `(G3)`: `‖a + b, c‖ ≤ ‖a, c‖ + ‖b, c‖` for `(a, c), (b, c) ∈ W`. -/
  add_left_le' : ∀ (a b : A) (c : B) (hac : (a, c) ∈ W) (hbc : (b, c) ∈ W),
    toFun ⟨(a + b, c),
      (mem_leftSlice_iff (a + b) c).mp ((leftSlice c).add_mem
        ((mem_leftSlice_iff a c).mpr hac) ((mem_leftSlice_iff b c).mpr hbc))⟩ ≤
      toFun ⟨(a, c), hac⟩ + toFun ⟨(b, c), hbc⟩

/-- A full-product **generalized two-normed space** on `A × B`, i.e., a `GeneralizedTwoNorm` whose
domain `W` is all of `Set.univ : Set (A × B)`. -/
abbrev GeneralizedTwoNormSpace (A B : Type*) [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] :=
  GeneralizedTwoNorm (Set.univ : Set (A × B))

namespace GeneralizedTwoNorm

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {W : Set (A × B)}

/-- Two generalized two-norms on the same subset `W` are equal as soon as their underlying maps
`W → ℝ` agree, because `leftSlice` and `rightSlice` are uniquely determined by `W`. -/
@[ext]
theorem ext {N₁ N₂ : GeneralizedTwoNorm W} (h : ∀ p : W, N₁.toFun p = N₂.toFun p) :
    N₁ = N₂ := by
  have hL : N₁.leftSlice = N₂.leftSlice := by
    funext b
    ext a
    exact (N₁.mem_leftSlice_iff a b).trans (N₂.mem_leftSlice_iff a b).symm
  have hR : N₁.rightSlice = N₂.rightSlice := by
    funext a
    ext b
    exact (N₁.mem_rightSlice_iff a b).trans (N₂.mem_rightSlice_iff a b).symm
  have hF : N₁.toFun = N₂.toFun := funext h
  cases N₁
  cases N₂
  cases hL
  cases hR
  cases hF
  rfl

/-- The carrier set of `N.leftSlice b` is `leftSliceSet W b`. -/
@[simp]
theorem coe_leftSlice (N : GeneralizedTwoNorm W) (b : B) :
    (N.leftSlice b : Set A) = leftSliceSet W b := by
  ext a
  exact N.mem_leftSlice_iff a b

/-- The carrier set of `N.rightSlice a` is `rightSliceSet W a`. -/
@[simp]
theorem coe_rightSlice (N : GeneralizedTwoNorm W) (a : A) :
    (N.rightSlice a : Set B) = rightSliceSet W a := by
  ext b
  exact N.mem_rightSlice_iff a b

/-- For every `b : B`, `(0, b)` belongs to `W`. -/
theorem zero_mem_left (N : GeneralizedTwoNorm W) (b : B) : ((0 : A), b) ∈ W :=
  (N.mem_leftSlice_iff 0 b).mp (N.leftSlice b).zero_mem

/-- For every `a : A`, `(a, 0)` belongs to `W`. -/
theorem zero_mem_right (N : GeneralizedTwoNorm W) (a : A) : (a, (0 : B)) ∈ W :=
  (N.mem_rightSlice_iff a 0).mp (N.rightSlice a).zero_mem

/-- Every domain `W` admitting a `GeneralizedTwoNorm` is nonempty, witnessed by `(0, 0)`. -/
theorem nonempty_domain (N : GeneralizedTwoNorm W) : W.Nonempty :=
  ⟨(0, 0), N.zero_mem_left 0⟩

/-- Left scalar closure of `W`. -/
theorem smul_mem_left (N : GeneralizedTwoNorm W) (α : ℂ) {a : A} {b : B}
    (h : (a, b) ∈ W) : (α • a, b) ∈ W :=
  (N.mem_leftSlice_iff (α • a) b).mp ((N.leftSlice b).smul_mem α ((N.mem_leftSlice_iff a b).mpr h))

/-- Right scalar closure of `W`. -/
theorem smul_mem_right (N : GeneralizedTwoNorm W) (α : ℂ) {a : A} {b : B}
    (h : (a, b) ∈ W) : (a, α • b) ∈ W :=
  (N.mem_rightSlice_iff a (α • b)).mp
    ((N.rightSlice a).smul_mem α ((N.mem_rightSlice_iff a b).mpr h))

/-- Left additive closure of `W`. -/
theorem add_mem_left (N : GeneralizedTwoNorm W) {a₁ a₂ : A} {b : B}
    (h₁ : (a₁, b) ∈ W) (h₂ : (a₂, b) ∈ W) : (a₁ + a₂, b) ∈ W :=
  (N.mem_leftSlice_iff (a₁ + a₂) b).mp
    ((N.leftSlice b).add_mem ((N.mem_leftSlice_iff a₁ b).mpr h₁)
      ((N.mem_leftSlice_iff a₂ b).mpr h₂))

/-- Right additive closure of `W`. -/
theorem add_mem_right (N : GeneralizedTwoNorm W) {a : A} {b₁ b₂ : B}
    (h₁ : (a, b₁) ∈ W) (h₂ : (a, b₂) ∈ W) : (a, b₁ + b₂) ∈ W :=
  (N.mem_rightSlice_iff a (b₁ + b₂)).mp
    ((N.rightSlice a).add_mem ((N.mem_rightSlice_iff a b₁).mpr h₁)
      ((N.mem_rightSlice_iff a b₂).mpr h₂))

/-- Left negation closure of `W`. -/
theorem neg_mem_left (N : GeneralizedTwoNorm W) {a : A} {b : B}
    (h : (a, b) ∈ W) : (-a, b) ∈ W :=
  (N.mem_leftSlice_iff (-a) b).mp ((N.leftSlice b).neg_mem ((N.mem_leftSlice_iff a b).mpr h))

/-- Right negation closure of `W`. -/
theorem neg_mem_right (N : GeneralizedTwoNorm W) {a : A} {b : B}
    (h : (a, b) ∈ W) : (a, -b) ∈ W :=
  (N.mem_rightSlice_iff a (-b)).mp ((N.rightSlice a).neg_mem ((N.mem_rightSlice_iff a b).mpr h))

/-- Left subtraction closure of `W`. -/
theorem sub_mem_left (N : GeneralizedTwoNorm W) {a₁ a₂ : A} {b : B}
    (h₁ : (a₁, b) ∈ W) (h₂ : (a₂, b) ∈ W) : (a₁ - a₂, b) ∈ W :=
  (N.mem_leftSlice_iff (a₁ - a₂) b).mp
    ((N.leftSlice b).sub_mem ((N.mem_leftSlice_iff a₁ b).mpr h₁)
      ((N.mem_leftSlice_iff a₂ b).mpr h₂))

/-- Right subtraction closure of `W`. -/
theorem sub_mem_right (N : GeneralizedTwoNorm W) {a : A} {b₁ b₂ : B}
    (h₁ : (a, b₁) ∈ W) (h₂ : (a, b₂) ∈ W) : (a, b₁ - b₂) ∈ W :=
  (N.mem_rightSlice_iff a (b₁ - b₂)).mp
    ((N.rightSlice a).sub_mem ((N.mem_rightSlice_iff a b₁).mpr h₁)
      ((N.mem_rightSlice_iff a b₂).mpr h₂))

/-- Intersection of two left slices is contained in the left slice at the sum:
`W^k ⊓ W^l ≤ W^{k + l}`. -/
theorem inf_leftSlice_le_add (N : GeneralizedTwoNorm W) (k l : B) :
    N.leftSlice k ⊓ N.leftSlice l ≤ N.leftSlice (k + l) := by
  intro a ha
  exact (N.mem_leftSlice_iff a (k + l)).mpr
    (N.add_mem_right ((N.mem_leftSlice_iff a k).mp ha.1) ((N.mem_leftSlice_iff a l).mp ha.2))

/-- Pointwise evaluation `‖a, b‖` of a `GeneralizedTwoNorm` on `(a, b) ∈ W`. -/
def eval (N : GeneralizedTwoNorm W) (a : A) (b : B) (h : (a, b) ∈ W) : ℝ :=
  N.toFun ⟨(a, b), h⟩

/-- Definitional unfolding of `GeneralizedTwoNorm.eval`. -/
theorem eval_def (N : GeneralizedTwoNorm W) (a : A) (b : B) (h : (a, b) ∈ W) :
    N.eval a b h = N.toFun ⟨(a, b), h⟩ := rfl

/-- Nonnegativity of `GeneralizedTwoNorm.eval`. -/
theorem eval_nonneg (N : GeneralizedTwoNorm W) (a : A) (b : B) (h : (a, b) ∈ W) :
    0 ≤ N.eval a b h :=
  N.nonneg' ⟨(a, b), h⟩

/-- Left scalar homogeneity `‖α • a, b‖ = ‖α‖ * ‖a, b‖`. -/
theorem eval_smul_left (N : GeneralizedTwoNorm W) (α : ℂ) {a : A} {b : B}
    (hab : (a, b) ∈ W) (hα : (α • a, b) ∈ W := N.smul_mem_left α hab) :
    N.eval (α • a) b hα = ‖α‖ * N.eval a b hab :=
  N.smul_left' α a b hab

/-- Right scalar homogeneity `‖a, α • b‖ = ‖α‖ * ‖a, b‖`. -/
theorem eval_smul_right (N : GeneralizedTwoNorm W) (α : ℂ) {a : A} {b : B}
    (hab : (a, b) ∈ W) (hα : (a, α • b) ∈ W := N.smul_mem_right α hab) :
    N.eval a (α • b) hα = ‖α‖ * N.eval a b hab :=
  N.smul_right' α a b hab

/-- Vanishing of `eval` when the left argument is `0`. -/
@[simp, grind =]
theorem eval_zero_left (N : GeneralizedTwoNorm W) (b : B)
    (h : ((0 : A), b) ∈ W := N.zero_mem_left b) :
    N.eval 0 b h = 0 := by
  have hsmul := N.eval_smul_left (0 : ℂ) h (by simpa using h)
  simpa using hsmul

/-- Vanishing of `eval` when the right argument is `0`. -/
@[simp, grind =]
theorem eval_zero_right (N : GeneralizedTwoNorm W) (a : A)
    (h : (a, (0 : B)) ∈ W := N.zero_mem_right a) :
    N.eval a 0 h = 0 := by
  have hsmul := N.eval_smul_right (0 : ℂ) h (by simpa using h)
  simpa using hsmul

/-- Negation invariance in the left argument: `‖-a, b‖ = ‖a, b‖`. -/
theorem eval_neg_left (N : GeneralizedTwoNorm W) {a : A} {b : B}
    (hab : (a, b) ∈ W) (hneg : (-a, b) ∈ W := N.neg_mem_left hab) :
    N.eval (-a) b hneg = N.eval a b hab := by
  have hsmul := N.eval_smul_left (-1 : ℂ) hab (by simpa using hneg)
  simpa using hsmul

/-- Negation invariance in the right argument: `‖a, -b‖ = ‖a, b‖`. -/
theorem eval_neg_right (N : GeneralizedTwoNorm W) {a : A} {b : B}
    (hab : (a, b) ∈ W) (hneg : (a, -b) ∈ W := N.neg_mem_right hab) :
    N.eval a (-b) hneg = N.eval a b hab := by
  have hsmul := N.eval_smul_right (-1 : ℂ) hab (by simpa using hneg)
  simpa using hsmul

/-- Symmetry of subtraction in the left argument: `‖a₁ - a₂, b‖ = ‖a₂ - a₁, b‖`. -/
theorem eval_sub_rev_left (N : GeneralizedTwoNorm W) {a₁ a₂ : A} {b : B}
    (h₁₂ : (a₁ - a₂, b) ∈ W) (h₂₁ : (a₂ - a₁, b) ∈ W) :
    N.eval (a₁ - a₂) b h₁₂ = N.eval (a₂ - a₁) b h₂₁ := by
  have heq : a₁ - a₂ = -(a₂ - a₁) := (neg_sub a₂ a₁).symm
  have hneg : (-(a₂ - a₁), b) ∈ W := heq ▸ h₁₂
  have hcongr : N.eval (a₁ - a₂) b h₁₂ = N.eval (-(a₂ - a₁)) b hneg :=
    congrArg N.toFun (Subtype.ext (Prod.ext heq rfl))
  exact hcongr.trans (N.eval_neg_left h₂₁ hneg)

/-- Left subadditivity `‖a₁ + a₂, b‖ ≤ ‖a₁, b‖ + ‖a₂, b‖`. -/
theorem eval_add_left_le (N : GeneralizedTwoNorm W) {a₁ a₂ : A} {b : B}
    (h₁ : (a₁, b) ∈ W) (h₂ : (a₂, b) ∈ W)
    (h₁₂ : (a₁ + a₂, b) ∈ W := N.add_mem_left h₁ h₂) :
    N.eval (a₁ + a₂) b h₁₂ ≤ N.eval a₁ b h₁ + N.eval a₂ b h₂ :=
  N.add_left_le' a₁ a₂ b h₁ h₂

/-- Right subadditivity `‖a, b₁ + b₂‖ ≤ ‖a, b₁‖ + ‖a, b₂‖`. -/
theorem eval_add_right_le (N : GeneralizedTwoNorm W) {a : A} {b₁ b₂ : B}
    (h₁ : (a, b₁) ∈ W) (h₂ : (a, b₂) ∈ W)
    (h₁₂ : (a, b₁ + b₂) ∈ W := N.add_mem_right h₁ h₂) :
    N.eval a (b₁ + b₂) h₁₂ ≤ N.eval a b₁ h₁ + N.eval a b₂ h₂ :=
  N.add_right_le' a b₁ b₂ h₁ h₂

/-- Left subadditivity on differences: `‖a₁ - a₂, b‖ ≤ ‖a₁, b‖ + ‖a₂, b‖`. -/
theorem eval_sub_left_le (N : GeneralizedTwoNorm W) {a₁ a₂ : A} {b : B}
    (h₁ : (a₁, b) ∈ W) (h₂ : (a₂, b) ∈ W)
    (h₁₂ : (a₁ - a₂, b) ∈ W := N.sub_mem_left h₁ h₂) :
    N.eval (a₁ - a₂) b h₁₂ ≤ N.eval a₁ b h₁ + N.eval a₂ b h₂ := by
  have hneg : (-a₂, b) ∈ W := N.neg_mem_left h₂
  have hadd : (a₁ + -a₂, b) ∈ W := by simpa [sub_eq_add_neg] using h₁₂
  have hstep : N.eval (a₁ - a₂) b h₁₂ = N.eval (a₁ + -a₂) b hadd := by
    simp only [sub_eq_add_neg]
  rw [hstep, ← N.eval_neg_left h₂ hneg]
  exact N.eval_add_left_le h₁ hneg hadd

/-- The directional slice norm `x ↦ ‖x, k‖` on the `ℂ`-subspace `N.leftSlice k` (`W^k`). -/
def sliceNorm (N : GeneralizedTwoNorm W) (k : B) (x : N.leftSlice k) : ℝ :=
  N.eval x.1 k ((N.mem_leftSlice_iff x.1 k).mp x.2)

/-- Definitional unfolding of `sliceNorm`. -/
theorem sliceNorm_def (N : GeneralizedTwoNorm W) (k : B) (x : N.leftSlice k) :
    N.sliceNorm k x = N.eval x.1 k ((N.mem_leftSlice_iff x.1 k).mp x.2) := rfl

/-- Nonnegativity of `sliceNorm`. -/
theorem sliceNorm_nonneg (N : GeneralizedTwoNorm W) (k : B) (x : N.leftSlice k) :
    0 ≤ N.sliceNorm k x :=
  N.eval_nonneg x.1 k _

/-- `sliceNorm` vanishes at `0`. -/
@[simp, grind =]
theorem sliceNorm_zero (N : GeneralizedTwoNorm W) (k : B) :
    N.sliceNorm k 0 = 0 :=
  N.eval_zero_left k _

/-- `sliceNorm` is invariant under negation. -/
@[simp, grind =]
theorem sliceNorm_neg (N : GeneralizedTwoNorm W) (k : B) (x : N.leftSlice k) :
    N.sliceNorm k (-x) = N.sliceNorm k x :=
  N.eval_neg_left ((N.mem_leftSlice_iff x.1 k).mp x.2) _

/-- `sliceNorm` is `ℂ`-homogeneous: `sliceNorm k (α • x) = ‖α‖ * sliceNorm k x`. -/
@[simp, grind =]
theorem sliceNorm_smul (N : GeneralizedTwoNorm W) (k : B) (α : ℂ) (x : N.leftSlice k) :
    N.sliceNorm k (α • x) = ‖α‖ * N.sliceNorm k x :=
  N.eval_smul_left α ((N.mem_leftSlice_iff x.1 k).mp x.2) _

/-- Reversal of subtraction inside `sliceNorm`. -/
theorem sliceNorm_sub_rev (N : GeneralizedTwoNorm W) (k : B) (x y : N.leftSlice k) :
    N.sliceNorm k (x - y) = N.sliceNorm k (y - x) :=
  N.eval_sub_rev_left ((N.mem_leftSlice_iff (x - y).1 k).mp (x - y).2)
    ((N.mem_leftSlice_iff (y - x).1 k).mp (y - x).2)

/-- Triangle inequality for `sliceNorm`. -/
theorem sliceNorm_add_le (N : GeneralizedTwoNorm W) (k : B) (x y : N.leftSlice k) :
    N.sliceNorm k (x + y) ≤ N.sliceNorm k x + N.sliceNorm k y :=
  N.eval_add_left_le ((N.mem_leftSlice_iff x.1 k).mp x.2)
    ((N.mem_leftSlice_iff y.1 k).mp y.2) _

/-- Subadditivity of `sliceNorm` on differences:
`sliceNorm k (x - y) ≤ sliceNorm k x + sliceNorm k y`. -/
theorem sliceNorm_sub_le (N : GeneralizedTwoNorm W) (k : B) (x y : N.leftSlice k) :
    N.sliceNorm k (x - y) ≤ N.sliceNorm k x + N.sliceNorm k y :=
  N.eval_sub_left_le ((N.mem_leftSlice_iff x.1 k).mp x.2)
    ((N.mem_leftSlice_iff y.1 k).mp y.2) _

/-- Three-point triangle inequality for `sliceNorm`:
`sliceNorm k (x - z) ≤ sliceNorm k (x - y) + sliceNorm k (y - z)`. -/
theorem sliceNorm_sub_triangle (N : GeneralizedTwoNorm W) (k : B) (x y z : N.leftSlice k) :
    N.sliceNorm k (x - z) ≤ N.sliceNorm k (x - y) + N.sliceNorm k (y - z) := by
  simpa [sub_add_sub_cancel] using N.sliceNorm_add_le k (x - y) (y - z)

/-- For any vector `a ∈ W^k ⊓ W^l`, its `(k + l)`-slice norm is bounded by the sum of its `k`-slice
and `l`-slice norms. -/
theorem sliceNorm_inf_add_le (N : GeneralizedTwoNorm W) (k l : B) {a : A}
    (hk : a ∈ N.leftSlice k) (hl : a ∈ N.leftSlice l) :
    N.sliceNorm (k + l) ⟨a, N.inf_leftSlice_le_add k l ⟨hk, hl⟩⟩ ≤
      N.sliceNorm k ⟨a, hk⟩ + N.sliceNorm l ⟨a, hl⟩ :=
  N.eval_add_right_le ((N.mem_leftSlice_iff a k).mp hk) ((N.mem_leftSlice_iff a l).mp hl) _

/-- The directional slice norm bundled as a `ℂ`-`Seminorm` on `N.leftSlice k`. -/
def sliceSeminorm (N : GeneralizedTwoNorm W) (k : B) : Seminorm ℂ (N.leftSlice k) where
  toFun := N.sliceNorm k
  map_zero' := by exact N.sliceNorm_zero k
  add_le' x y := by exact N.sliceNorm_add_le k x y
  neg' x := by exact N.sliceNorm_neg k x
  smul' α x := by exact N.sliceNorm_smul k α x

/-- Definitional unfolding of `sliceSeminorm`. -/
theorem sliceSeminorm_def (N : GeneralizedTwoNorm W) (k : B) :
    (N.sliceSeminorm k : N.leftSlice k → ℝ) = N.sliceNorm k := rfl

/-- Evaluating `sliceSeminorm k` yields `sliceNorm k`. -/
@[simp, grind =]
theorem sliceSeminorm_apply (N : GeneralizedTwoNorm W) (k : B) (x : N.leftSlice k) :
    N.sliceSeminorm k x = N.sliceNorm k x := rfl

end GeneralizedTwoNorm

/-! ### Section 2: Concrete generalized two-norms on `ℂ² × ℂ` and proper-subset benchmark -/

private noncomputable def toEuclideanPair (w : ℂ × ℂ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![w.1, w.2]

private lemma norm_toEuclideanPair (w : ℂ × ℂ) :
    ‖toEuclideanPair w‖ = Real.sqrt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rfl

private lemma toEuclideanPair_smul (α : ℂ) (w : ℂ × ℂ) :
    toEuclideanPair (α • w) = α • toEuclideanPair w := by
  ext i
  fin_cases i <;> rfl

private lemma toEuclideanPair_add (w v : ℂ × ℂ) :
    toEuclideanPair (w + v) = toEuclideanPair w + toEuclideanPair v := by
  ext i
  fin_cases i <;> rfl

private lemma toEuclideanPair_sub (w v : ℂ × ℂ) :
    toEuclideanPair (w - v) = toEuclideanPair w - toEuclideanPair v := by
  ext i
  fin_cases i <;> rfl

/-- The Euclidean-scalar generalized two-norm `(w, k) ↦ √(‖w₁‖² + ‖w₂‖²) * ‖k‖` restricted to any
slice-linear subset `W : Set ((ℂ × ℂ) × ℂ)`. -/
noncomputable def complexPairTwoNormOn (W : Set ((ℂ × ℂ) × ℂ))
    (leftSlice : ℂ → Submodule ℂ (ℂ × ℂ))
    (mem_leftSlice_iff : ∀ (w : ℂ × ℂ) (k : ℂ), w ∈ leftSlice k ↔ (w, k) ∈ W)
    (rightSlice : ℂ × ℂ → Submodule ℂ ℂ)
    (mem_rightSlice_iff : ∀ (w : ℂ × ℂ) (k : ℂ), k ∈ rightSlice w ↔ (w, k) ∈ W) :
    GeneralizedTwoNorm W where
  leftSlice := leftSlice
  mem_leftSlice_iff := mem_leftSlice_iff
  rightSlice := rightSlice
  mem_rightSlice_iff := mem_rightSlice_iff
  toFun p := Real.sqrt (‖p.1.1.1‖ ^ 2 + ‖p.1.1.2‖ ^ 2) * ‖p.1.2‖
  nonneg' p := by positivity
  smul_right' α w k _ := by
    change Real.sqrt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) * ‖α • k‖ =
      ‖α‖ * (Real.sqrt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) * ‖k‖)
    rw [norm_smul]
    ring
  smul_left' α w k _ := by
    change Real.sqrt (‖(α • w).1‖ ^ 2 + ‖(α • w).2‖ ^ 2) * ‖k‖ =
      ‖α‖ * (Real.sqrt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) * ‖k‖)
    rw [← norm_toEuclideanPair, ← norm_toEuclideanPair, toEuclideanPair_smul, norm_smul, mul_assoc]
  add_right_le' w k l _ _ := by
    change Real.sqrt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) * ‖k + l‖ ≤
      Real.sqrt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) * ‖k‖ + Real.sqrt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) * ‖l‖
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le k l) (Real.sqrt_nonneg _)
  add_left_le' w v k _ _ := by
    change Real.sqrt (‖(w + v).1‖ ^ 2 + ‖(w + v).2‖ ^ 2) * ‖k‖ ≤
      Real.sqrt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) * ‖k‖ + Real.sqrt (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) * ‖k‖
    rw [← norm_toEuclideanPair, ← norm_toEuclideanPair, ← norm_toEuclideanPair,
      toEuclideanPair_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg k)

/-- Pointwise evaluation of `complexPairTwoNormOn`. -/
@[simp, grind =]
theorem complexPairTwoNormOn_eval (W : Set ((ℂ × ℂ) × ℂ))
    (leftSlice : ℂ → Submodule ℂ (ℂ × ℂ))
    (hleft : ∀ (w : ℂ × ℂ) (k : ℂ), w ∈ leftSlice k ↔ (w, k) ∈ W)
    (rightSlice : ℂ × ℂ → Submodule ℂ ℂ)
    (hright : ∀ (w : ℂ × ℂ) (k : ℂ), k ∈ rightSlice w ↔ (w, k) ∈ W)
    (w : ℂ × ℂ) (k : ℂ) (hwk : (w, k) ∈ W) :
    (complexPairTwoNormOn W leftSlice hleft rightSlice hright).eval w k hwk =
      Real.sqrt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) * ‖k‖ := rfl

/-- Slice norm of `complexPairTwoNormOn`. -/
@[simp, grind =]
theorem complexPairTwoNormOn_sliceNorm (W : Set ((ℂ × ℂ) × ℂ))
    (leftSlice : ℂ → Submodule ℂ (ℂ × ℂ))
    (hleft : ∀ (w : ℂ × ℂ) (k : ℂ), w ∈ leftSlice k ↔ (w, k) ∈ W)
    (rightSlice : ℂ × ℂ → Submodule ℂ ℂ)
    (hright : ∀ (w : ℂ × ℂ) (k : ℂ), k ∈ rightSlice w ↔ (w, k) ∈ W)
    (k : ℂ) (x : (complexPairTwoNormOn W leftSlice hleft rightSlice hright).leftSlice k) :
    (complexPairTwoNormOn W leftSlice hleft rightSlice hright).sliceNorm k x =
      Real.sqrt (‖x.1.1‖ ^ 2 + ‖x.1.2‖ ^ 2) * ‖k‖ := rfl

/-- The canonical generalized two-norm `(w, k) ↦ √(‖w₁‖² + ‖w₂‖²) * ‖k‖` on `ℂ² × ℂ`. -/
noncomputable def complexPairTwoNorm :
    GeneralizedTwoNorm (Set.univ : Set ((ℂ × ℂ) × ℂ)) :=
  complexPairTwoNormOn Set.univ (fun _ ↦ ⊤) (fun _ _ ↦ by simp) (fun _ ↦ ⊤) (fun _ _ ↦ by simp)

/-- Definitional unfolding of `complexPairTwoNorm`. -/
theorem complexPairTwoNorm_def :
    complexPairTwoNorm =
      complexPairTwoNormOn Set.univ (fun _ ↦ ⊤) (fun _ _ ↦ by simp)
        (fun _ ↦ ⊤) (fun _ _ ↦ by simp) := rfl

/-- Left slices of `complexPairTwoNorm` are the full space `⊤ : Submodule ℂ (ℂ × ℂ)`. -/
@[simp]
theorem complexPairTwoNorm_leftSlice (k : ℂ) :
    complexPairTwoNorm.leftSlice k = ⊤ := rfl

/-- Right slices of `complexPairTwoNorm` are the full space `⊤ : Submodule ℂ ℂ`. -/
@[simp]
theorem complexPairTwoNorm_rightSlice (w : ℂ × ℂ) :
    complexPairTwoNorm.rightSlice w = ⊤ := rfl

/-- Pointwise evaluation of `complexPairTwoNorm`. -/
@[simp, grind =]
theorem complexPairTwoNorm_eval (w : ℂ × ℂ) (k : ℂ)
    (h : (w, k) ∈ (Set.univ : Set ((ℂ × ℂ) × ℂ)) := trivial) :
    complexPairTwoNorm.eval w k h = Real.sqrt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) * ‖k‖ := rfl

/-- Slice norm evaluation of `complexPairTwoNorm`. -/
@[simp, grind =]
theorem complexPairTwoNorm_sliceNorm (k : ℂ) (x : complexPairTwoNorm.leftSlice k) :
    complexPairTwoNorm.sliceNorm k x = Real.sqrt (‖x.1.1‖ ^ 2 + ‖x.1.2‖ ^ 2) * ‖k‖ := rfl

/-- Proper bilinear-kernel subset `orthoPairSet = {(w, z) ∈ ℂ² × ℂ² | w₁ z₁ + w₂ z₂ = 0}` whose
horizontal and vertical slices are genuine proper `ℂ`-subspaces at nonzero vectors. -/
def orthoPairSet : Set ((ℂ × ℂ) × (ℂ × ℂ)) :=
  {p | p.1.1 * p.2.1 + p.1.2 * p.2.2 = 0}

/-- Definitional unfolding of `orthoPairSet`. -/
theorem orthoPairSet_def :
    orthoPairSet = {p : (ℂ × ℂ) × (ℂ × ℂ) | p.1.1 * p.2.1 + p.1.2 * p.2.2 = 0} := rfl

/-- Membership characterization for `orthoPairSet`. -/
@[simp, grind =]
theorem mem_orthoPairSet_iff {w z : ℂ × ℂ} :
    (w, z) ∈ orthoPairSet ↔ w.1 * z.1 + w.2 * z.2 = 0 := Iff.rfl

/-- `orthoPairSet` is a strict subset of `Set.univ` (witnessed by `((1, 0), (1, 0))`). -/
theorem orthoPairSet_ne_univ : orthoPairSet ≠ Set.univ := by
  intro h
  have hmem : (((1 : ℂ), (0 : ℂ)), ((1 : ℂ), (0 : ℂ))) ∈ orthoPairSet := by
    rw [h]
    trivial
  simp at hmem

/-- Left slice subspace `{w ∈ ℂ² | w₁ z₁ + w₂ z₂ = 0}` of `orthoPairSet` at `z : ℂ × ℂ`. -/
def orthoPairLeftSlice (z : ℂ × ℂ) : Submodule ℂ (ℂ × ℂ) where
  carrier := leftSliceSet orthoPairSet z
  zero_mem' := by simp
  add_mem' {w v} hw hv := by
    simp only [mem_leftSliceSet_iff, mem_orthoPairSet_iff, Prod.fst_add, Prod.snd_add] at hw hv ⊢
    linear_combination hw + hv
  smul_mem' α {w} hw := by
    simp only [mem_leftSliceSet_iff, mem_orthoPairSet_iff, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hw ⊢
    linear_combination α * hw

/-- Right slice subspace `{z ∈ ℂ² | w₁ z₁ + w₂ z₂ = 0}` of `orthoPairSet` at `w : ℂ × ℂ`. -/
def orthoPairRightSlice (w : ℂ × ℂ) : Submodule ℂ (ℂ × ℂ) where
  carrier := rightSliceSet orthoPairSet w
  zero_mem' := by simp
  add_mem' {z u} hz hu := by
    simp only [mem_rightSliceSet_iff, mem_orthoPairSet_iff, Prod.fst_add, Prod.snd_add] at hz hu ⊢
    linear_combination hz + hu
  smul_mem' α {z} hz := by
    simp only [mem_rightSliceSet_iff, mem_orthoPairSet_iff, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hz ⊢
    linear_combination α * hz

/-- Non-factored generalized two-norm `(w, z) ↦ ‖w₁‖ * ‖z₂‖ + ‖w₂‖ * ‖z₁‖` on the proper
slice-linear subset `orthoPairSet ⊂ ℂ² × ℂ²`. -/
noncomputable def orthoPairTwoNorm : GeneralizedTwoNorm orthoPairSet where
  leftSlice := orthoPairLeftSlice
  mem_leftSlice_iff _ _ := Iff.rfl
  rightSlice := orthoPairRightSlice
  mem_rightSlice_iff _ _ := Iff.rfl
  toFun p := ‖p.1.1.1‖ * ‖p.1.2.2‖ + ‖p.1.1.2‖ * ‖p.1.2.1‖
  nonneg' p := by positivity
  smul_right' α w z _ := by
    change ‖w.1‖ * ‖(α • z).2‖ + ‖w.2‖ * ‖(α • z).1‖ = ‖α‖ * (‖w.1‖ * ‖z.2‖ + ‖w.2‖ * ‖z.1‖)
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul]
    ring
  smul_left' α w z _ := by
    change ‖(α • w).1‖ * ‖z.2‖ + ‖(α • w).2‖ * ‖z.1‖ = ‖α‖ * (‖w.1‖ * ‖z.2‖ + ‖w.2‖ * ‖z.1‖)
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul]
    ring
  add_right_le' w z u _ _ := by
    change ‖w.1‖ * ‖z.2 + u.2‖ + ‖w.2‖ * ‖z.1 + u.1‖ ≤
      (‖w.1‖ * ‖z.2‖ + ‖w.2‖ * ‖z.1‖) + (‖w.1‖ * ‖u.2‖ + ‖w.2‖ * ‖u.1‖)
    have h1 : ‖w.1‖ * ‖z.2 + u.2‖ ≤ ‖w.1‖ * (‖z.2‖ + ‖u.2‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le z.2 u.2) (norm_nonneg w.1)
    have h2 : ‖w.2‖ * ‖z.1 + u.1‖ ≤ ‖w.2‖ * (‖z.1‖ + ‖u.1‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le z.1 u.1) (norm_nonneg w.2)
    linarith
  add_left_le' w v z _ _ := by
    change ‖w.1 + v.1‖ * ‖z.2‖ + ‖w.2 + v.2‖ * ‖z.1‖ ≤
      (‖w.1‖ * ‖z.2‖ + ‖w.2‖ * ‖z.1‖) + (‖v.1‖ * ‖z.2‖ + ‖v.2‖ * ‖z.1‖)
    have h1 : ‖w.1 + v.1‖ * ‖z.2‖ ≤ (‖w.1‖ + ‖v.1‖) * ‖z.2‖ :=
      mul_le_mul_of_nonneg_right (norm_add_le w.1 v.1) (norm_nonneg z.2)
    have h2 : ‖w.2 + v.2‖ * ‖z.1‖ ≤ (‖w.2‖ + ‖v.2‖) * ‖z.1‖ :=
      mul_le_mul_of_nonneg_right (norm_add_le w.2 v.2) (norm_nonneg z.1)
    linarith

/-- Pointwise evaluation of `orthoPairTwoNorm`. -/
@[simp, grind =]
theorem orthoPairTwoNorm_eval (w z : ℂ × ℂ) (hwz : (w, z) ∈ orthoPairSet) :
    orthoPairTwoNorm.eval w z hwz = ‖w.1‖ * ‖z.2‖ + ‖w.2‖ * ‖z.1‖ := rfl

/-- Slice norm evaluation of `orthoPairTwoNorm`. -/
@[simp, grind =]
theorem orthoPairTwoNorm_sliceNorm (z : ℂ × ℂ) (w : orthoPairTwoNorm.leftSlice z) :
    orthoPairTwoNorm.sliceNorm z w = ‖w.1.1‖ * ‖z.2‖ + ‖w.1.2‖ * ‖z.1‖ := rfl

/-- Nonzero benchmark evaluation of `orthoPairTwoNorm` on `((1, 0), (0, 1)) ∈ orthoPairSet`. -/
theorem orthoPairTwoNorm_eval_basis :
    orthoPairTwoNorm.eval (1, 0) (0, 1) (by simp) = 1 := by
  simp

/-! ### Section 3: `(2, k)`-bounded mappings on closed intervals -/

namespace GeneralizedTwoNorm

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {W : Set (A × B)}

/-- A mapping `g : Set.Icc a b → N.leftSlice k` is **`(2, k)`-bounded** if the set of directional
norms `{‖g(t), k‖ | t ∈ [a, b]}` is bounded above in `ℝ`. -/
def IsTwoKBounded (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ}
    (g : Set.Icc a b → N.leftSlice k) : Prop :=
  BddAbove (Set.range fun t : Set.Icc a b ↦ N.sliceNorm k (g t))

/-- Definitional unfolding of `IsTwoKBounded`. -/
theorem isTwoKBounded_def (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ}
    (g : Set.Icc a b → N.leftSlice k) :
    N.IsTwoKBounded k g = BddAbove (Set.range fun t : Set.Icc a b ↦ N.sliceNorm k (g t)) := rfl

/-- Explicit upper-bound characterization of `IsTwoKBounded`. -/
theorem isTwoKBounded_iff (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ}
    (g : Set.Icc a b → N.leftSlice k) :
    N.IsTwoKBounded k g ↔ ∃ C : ℝ, ∀ t : Set.Icc a b, N.sliceNorm k (g t) ≤ C := by
  rw [isTwoKBounded_def, bddAbove_def]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun t ↦ hC _ ⟨t, rfl⟩⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, by rintro _ ⟨t, rfl⟩; exact hC t⟩⟩

end GeneralizedTwoNorm

/-! ### Section 4: Symmetric relation sets and generalized symmetric two-norms -/

/-- A binary relation set `E : Set (A × A)` is symmetric (`E = E⁻¹`) when `(a, b) ∈ E` implies
`(b, a) ∈ E`. -/
def IsSymmetricRelSet {A : Type*} (E : Set (A × A)) : Prop :=
  ∀ ⦃a b : A⦄, (a, b) ∈ E → (b, a) ∈ E

/-- Definitional unfolding of `IsSymmetricRelSet`. -/
theorem isSymmetricRelSet_def {A : Type*} (E : Set (A × A)) :
    IsSymmetricRelSet E = (∀ ⦃a b : A⦄, (a, b) ∈ E → (b, a) ∈ E) := rfl

/-- `IsSymmetricRelSet E` holds if and only if `Prod.swap '' E = E` (`E = E⁻¹`). -/
theorem isSymmetricRelSet_iff_swap_image_eq {A : Type*} {E : Set (A × A)} :
    IsSymmetricRelSet E ↔ Prod.swap '' E = E := by
  constructor
  · intro h
    ext ⟨a, b⟩
    simp only [Set.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨x, y, hxy, rfl, rfl⟩
      exact h hxy
    · intro hab
      exact ⟨b, a, h hab, rfl, rfl⟩
  · intro heq a b hab
    rw [← heq]
    exact ⟨(a, b), hab, rfl⟩

/-- The full Cartesian square `Set.univ : Set (A × A)` is a symmetric relation set. -/
@[simp]
theorem isSymmetricRelSet_univ (A : Type*) :
    IsSymmetricRelSet (Set.univ : Set (A × A)) :=
  fun _ _ _ ↦ trivial

/-- A **generalized symmetric two-norm** on a symmetric subset `E : Set (A × A)` of a complex
vector space `A` (Lewandowska, 1999, 2004): `E = E⁻¹`, each right slice `E_a` is a `ℂ`-subspace of
`A`, and `toFun : E → ℝ` is nonnegative, symmetric (`(S1)`), `ℂ`-homogeneous in the second
argument (`(S2)`), and subadditive in the second argument (`(S3)`). -/
structure GeneralizedSymmetricTwoNorm {A : Type*} [AddCommGroup A] [Module ℂ A]
    (E : Set (A × A)) where
  /-- Symmetry `E = E⁻¹` of the domain `E`. -/
  symm_mem : ∀ ⦃a b : A⦄, (a, b) ∈ E → (b, a) ∈ E
  /-- Right slice `E_a = {b ∈ A | (a, b) ∈ E}` as a `ℂ`-subspace of `A`. -/
  rightSlice : A → Submodule ℂ A
  /-- Membership in `rightSlice a` coincides with `(a, b) ∈ E`. -/
  mem_rightSlice_iff : ∀ a b : A, b ∈ rightSlice a ↔ (a, b) ∈ E
  /-- Underlying nonnegative real-valued map on `E`. -/
  toFun : E → ℝ
  /-- Nonnegativity `0 ≤ ‖a, b‖` on `E`. -/
  nonneg' : ∀ p : E, 0 ≤ toFun p
  /-- Symmetry `(S1)`: `‖a, b‖ = ‖b, a‖` for `(a, b) ∈ E`. -/
  symm' : ∀ (a b : A) (hab : (a, b) ∈ E),
    toFun ⟨(a, b), hab⟩ = toFun ⟨(b, a), symm_mem hab⟩
  /-- Second-slot scalar homogeneity `(S2)`: `‖x, α • y‖ = ‖α‖ * ‖x, y‖` for `(x, y) ∈ E`. -/
  smul_right' : ∀ (α : ℂ) (x y : A) (hxy : (x, y) ∈ E),
    toFun ⟨(x, α • y),
      (mem_rightSlice_iff x (α • y)).mp ((rightSlice x).smul_mem α
        ((mem_rightSlice_iff x y).mpr hxy))⟩ = ‖α‖ * toFun ⟨(x, y), hxy⟩
  /-- Second-slot triangle inequality `(S3)`: `‖x, y + z‖ ≤ ‖x, y‖ + ‖x, z‖` for
  `(x, y), (x, z) ∈ E`. -/
  add_right_le' : ∀ (x y z : A) (hxy : (x, y) ∈ E) (hxz : (x, z) ∈ E),
    toFun ⟨(x, y + z),
      (mem_rightSlice_iff x (y + z)).mp ((rightSlice x).add_mem
        ((mem_rightSlice_iff x y).mpr hxy) ((mem_rightSlice_iff x z).mpr hxz))⟩ ≤
      toFun ⟨(x, y), hxy⟩ + toFun ⟨(x, z), hxz⟩

/-- A full-square **generalized symmetric two-normed space** on `A`, i.e., a
`GeneralizedSymmetricTwoNorm` on `Set.univ : Set (A × A)`. -/
abbrev GeneralizedSymmetricTwoNormSpace (A : Type*) [AddCommGroup A] [Module ℂ A] :=
  GeneralizedSymmetricTwoNorm (Set.univ : Set (A × A))

namespace GeneralizedSymmetricTwoNorm

variable {A : Type*} [AddCommGroup A] [Module ℂ A] {E : Set (A × A)}

/-- Two generalized symmetric two-norms on `E` are equal if and only if their underlying maps
`E → ℝ` agree. -/
@[ext]
theorem ext {S₁ S₂ : GeneralizedSymmetricTwoNorm E} (h : ∀ p : E, S₁.toFun p = S₂.toFun p) :
    S₁ = S₂ := by
  have hR : S₁.rightSlice = S₂.rightSlice := by
    funext a
    ext b
    exact (S₁.mem_rightSlice_iff a b).trans (S₂.mem_rightSlice_iff a b).symm
  have hF : S₁.toFun = S₂.toFun := funext h
  cases S₁
  cases S₂
  cases hR
  cases hF
  rfl

/-- The domain `E` of any `GeneralizedSymmetricTwoNorm E` satisfies `IsSymmetricRelSet E`. -/
theorem isSymmetricRelSet (S : GeneralizedSymmetricTwoNorm E) : IsSymmetricRelSet E :=
  S.symm_mem

/-- Pointwise evaluation `‖a, b‖` of a `GeneralizedSymmetricTwoNorm` on `(a, b) ∈ E`. -/
def eval (S : GeneralizedSymmetricTwoNorm E) (a b : A) (h : (a, b) ∈ E) : ℝ :=
  S.toFun ⟨(a, b), h⟩

/-- Definitional unfolding of `GeneralizedSymmetricTwoNorm.eval`. -/
theorem eval_def (S : GeneralizedSymmetricTwoNorm E) (a b : A) (h : (a, b) ∈ E) :
    S.eval a b h = S.toFun ⟨(a, b), h⟩ := rfl

/-- Nonnegativity of `GeneralizedSymmetricTwoNorm.eval`. -/
theorem eval_nonneg (S : GeneralizedSymmetricTwoNorm E) (a b : A) (h : (a, b) ∈ E) :
    0 ≤ S.eval a b h :=
  S.nonneg' ⟨(a, b), h⟩

/-- Symmetry `‖a, b‖ = ‖b, a‖` of `GeneralizedSymmetricTwoNorm.eval`. -/
theorem eval_symm (S : GeneralizedSymmetricTwoNorm E) {a b : A} (hab : (a, b) ∈ E)
    (hba : (b, a) ∈ E := S.symm_mem hab) :
    S.eval a b hab = S.eval b a hba :=
  S.symm' a b hab

/-- Every `GeneralizedSymmetricTwoNorm E` induces a `GeneralizedTwoNorm E` with `leftSlice =
rightSlice` (by symmetry of `E`) and identical underlying values. -/
def toGeneralizedTwoNorm (S : GeneralizedSymmetricTwoNorm E) : GeneralizedTwoNorm E where
  leftSlice := S.rightSlice
  mem_leftSlice_iff a b :=
    (S.mem_rightSlice_iff b a).trans ⟨fun hba ↦ S.symm_mem hba, fun hab ↦ S.symm_mem hab⟩
  rightSlice := S.rightSlice
  mem_rightSlice_iff := S.mem_rightSlice_iff
  toFun := S.toFun
  nonneg' := S.nonneg'
  smul_right' := S.smul_right'
  smul_left' α a b hab := by
    have hba : (b, a) ∈ E := S.symm_mem hab
    have hbα : (b, α • a) ∈ E :=
      (S.mem_rightSlice_iff b (α • a)).mp ((S.rightSlice b).smul_mem α
        ((S.mem_rightSlice_iff b a).mpr hba))
    have hαb : (α • a, b) ∈ E := S.symm_mem hbα
    calc
      S.toFun ⟨(α • a, b), hαb⟩ = S.toFun ⟨(b, α • a), hbα⟩ := S.symm' (α • a) b hαb
      _ = ‖α‖ * S.toFun ⟨(b, a), hba⟩ := S.smul_right' α b a hba
      _ = ‖α‖ * S.toFun ⟨(a, b), hab⟩ := by rw [S.symm' a b hab]
  add_right_le' := S.add_right_le'
  add_left_le' a b c hac hbc := by
    have hca : (c, a) ∈ E := S.symm_mem hac
    have hcb : (c, b) ∈ E := S.symm_mem hbc
    have hcab : (c, a + b) ∈ E :=
      (S.mem_rightSlice_iff c (a + b)).mp ((S.rightSlice c).add_mem
        ((S.mem_rightSlice_iff c a).mpr hca) ((S.mem_rightSlice_iff c b).mpr hcb))
    have habc : (a + b, c) ∈ E := S.symm_mem hcab
    calc
      S.toFun ⟨(a + b, c), habc⟩ = S.toFun ⟨(c, a + b), hcab⟩ := S.symm' (a + b) c habc
      _ ≤ S.toFun ⟨(c, a), hca⟩ + S.toFun ⟨(c, b), hcb⟩ := S.add_right_le' c a b hca hcb
      _ = S.toFun ⟨(a, c), hac⟩ + S.toFun ⟨(b, c), hbc⟩ := by
        rw [S.symm' a c hac, S.symm' b c hbc]

/-- Underlying function agreement for `toGeneralizedTwoNorm`. -/
@[simp, grind =]
theorem toGeneralizedTwoNorm_toFun (S : GeneralizedSymmetricTwoNorm E) (p : E) :
    S.toGeneralizedTwoNorm.toFun p = S.toFun p := rfl

/-- Pointwise evaluation agreement for `toGeneralizedTwoNorm`. -/
@[simp, grind =]
theorem toGeneralizedTwoNorm_eval (S : GeneralizedSymmetricTwoNorm E) (a b : A)
    (h : (a, b) ∈ E) :
    S.toGeneralizedTwoNorm.eval a b h = S.eval a b h := rfl

/-- Left slice of `S.toGeneralizedTwoNorm` equals `S.rightSlice`. -/
@[simp]
theorem toGeneralizedTwoNorm_leftSlice (S : GeneralizedSymmetricTwoNorm E) (b : A) :
    S.toGeneralizedTwoNorm.leftSlice b = S.rightSlice b := rfl

/-- Right slice of `S.toGeneralizedTwoNorm` equals `S.rightSlice`. -/
@[simp]
theorem toGeneralizedTwoNorm_rightSlice (S : GeneralizedSymmetricTwoNorm E) (a : A) :
    S.toGeneralizedTwoNorm.rightSlice a = S.rightSlice a := rfl

/-- Slice norm evaluation on `S.toGeneralizedTwoNorm`. -/
@[simp, grind =]
theorem toGeneralizedTwoNorm_sliceNorm (S : GeneralizedSymmetricTwoNorm E) (k : A)
    (x : S.toGeneralizedTwoNorm.leftSlice k) :
    S.toGeneralizedTwoNorm.sliceNorm k x =
      S.eval x.1 k ((S.toGeneralizedTwoNorm.mem_leftSlice_iff x.1 k).mp x.2) := rfl

end GeneralizedSymmetricTwoNorm

/-! ### Section 5: Gähler 2-normed spaces, seminormed spaces, and reverse triangle inequality -/

/-- Every linear `2`-normed space `(A, ‖·, ·‖)` over `ℂ` in Gähler's sense canonically defines a
full-square `GeneralizedSymmetricTwoNorm` on `Set.univ : Set (A × A)`. -/
noncomputable def ofGahlerTwoNormedSpace (A : Type*) [AddCommGroup A] [Module ℂ A]
    [PaperLib.NormedSpace.TwoNormedSpace ℂ A] :
    GeneralizedSymmetricTwoNorm (Set.univ : Set (A × A)) where
  symm_mem _ _ _ := trivial
  rightSlice _ := ⊤
  mem_rightSlice_iff _ _ := by simp
  toFun p := PaperLib.NormedSpace.twoNorm ℂ p.1.1 p.1.2
  nonneg' p := by exact PaperLib.NormedSpace.twoNorm_nonneg p.1.1 p.1.2
  symm' a b _ := by exact PaperLib.NormedSpace.twoNorm_comm a b
  smul_right' α x y _ := by exact PaperLib.NormedSpace.twoNorm_smul_right α x y
  add_right_le' x y z _ _ := by exact PaperLib.NormedSpace.twoNorm_add_right_le x y z

/-- Right slices of `ofGahlerTwoNormedSpace A` are `⊤`. -/
@[simp]
theorem ofGahlerTwoNormedSpace_rightSlice (A : Type*) [AddCommGroup A] [Module ℂ A]
    [PaperLib.NormedSpace.TwoNormedSpace ℂ A] (a : A) :
    (ofGahlerTwoNormedSpace A).rightSlice a = ⊤ := rfl

/-- Pointwise evaluation of `ofGahlerTwoNormedSpace A` equals
`PaperLib.NormedSpace.twoNorm ℂ`. -/
@[simp, grind =]
theorem ofGahlerTwoNormedSpace_eval (A : Type*) [AddCommGroup A] [Module ℂ A]
    [PaperLib.NormedSpace.TwoNormedSpace ℂ A] (x y : A)
    (h : (x, y) ∈ (Set.univ : Set (A × A)) := trivial) :
    (ofGahlerTwoNormedSpace A).eval x y h = PaperLib.NormedSpace.twoNorm ℂ x y := rfl

/-- Slice norm of `(ofGahlerTwoNormedSpace A).toGeneralizedTwoNorm` equals
`PaperLib.NormedSpace.twoNorm ℂ x.1 k`. -/
@[simp, grind =]
theorem ofGahlerTwoNormedSpace_sliceNorm (A : Type*) [AddCommGroup A] [Module ℂ A]
    [PaperLib.NormedSpace.TwoNormedSpace ℂ A] (k : A)
    (x : (ofGahlerTwoNormedSpace A).toGeneralizedTwoNorm.leftSlice k) :
    (ofGahlerTwoNormedSpace A).toGeneralizedTwoNorm.sliceNorm k x =
      PaperLib.NormedSpace.twoNorm ℂ x.1 k := rfl

/-- Explicit determinant evaluation of `ofGahlerTwoNormedSpace` on `EuclideanSpace ℂ (Fin 2)`. -/
theorem ofGahlerTwoNormedSpace_euclideanSpace_fin_two_eval
    (x y : EuclideanSpace ℂ (Fin 2)) :
    (ofGahlerTwoNormedSpace (EuclideanSpace ℂ (Fin 2))).eval x y trivial =
      ‖x 0 * y 1 - x 1 * y 0‖ :=
  PaperLib.NormedSpace.twoNorm_euclideanSpace_fin_two x y

/-- Nonzero evaluation witness for `ofGahlerTwoNormedSpace` on the standard orthonormal basis of
`EuclideanSpace ℂ (Fin 2)`. -/
theorem ofGahlerTwoNormedSpace_euclideanSpace_fin_two_basis :
    (ofGahlerTwoNormedSpace (EuclideanSpace ℂ (Fin 2))).eval
      (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![0, 1]) trivial = 1 := by
  rw [ofGahlerTwoNormedSpace_euclideanSpace_fin_two_eval]
  simp

/-- Two complex seminormed spaces `A` and `B` canonically induce a full-product
`GeneralizedTwoNorm` on `Set.univ : Set (A × B)` via `(a, b) ↦ ‖a‖ * ‖b‖`. -/
def ofSeminormedSpaces (A B : Type*) [SeminormedAddCommGroup A] [NormedSpace ℂ A]
    [SeminormedAddCommGroup B] [NormedSpace ℂ B] :
    GeneralizedTwoNorm (Set.univ : Set (A × B)) where
  leftSlice _ := ⊤
  mem_leftSlice_iff _ _ := by simp
  rightSlice _ := ⊤
  mem_rightSlice_iff _ _ := by simp
  toFun p := ‖p.1.1‖ * ‖p.1.2‖
  nonneg' p := by positivity
  smul_right' α a b _ := by
    change ‖a‖ * ‖α • b‖ = ‖α‖ * (‖a‖ * ‖b‖)
    rw [norm_smul]
    ring
  smul_left' α a b _ := by
    change ‖α • a‖ * ‖b‖ = ‖α‖ * (‖a‖ * ‖b‖)
    rw [norm_smul, mul_assoc]
  add_right_le' a b c _ _ := by
    change ‖a‖ * ‖b + c‖ ≤ ‖a‖ * ‖b‖ + ‖a‖ * ‖c‖
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le b c) (norm_nonneg a)
  add_left_le' a b c _ _ := by
    change ‖a + b‖ * ‖c‖ ≤ ‖a‖ * ‖c‖ + ‖b‖ * ‖c‖
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le a b) (norm_nonneg c)

/-- Left slices of `ofSeminormedSpaces A B` are `⊤`. -/
@[simp]
theorem ofSeminormedSpaces_leftSlice (A B : Type*) [SeminormedAddCommGroup A] [NormedSpace ℂ A]
    [SeminormedAddCommGroup B] [NormedSpace ℂ B] (b : B) :
    (ofSeminormedSpaces A B).leftSlice b = ⊤ := rfl

/-- Right slices of `ofSeminormedSpaces A B` are `⊤`. -/
@[simp]
theorem ofSeminormedSpaces_rightSlice (A B : Type*) [SeminormedAddCommGroup A] [NormedSpace ℂ A]
    [SeminormedAddCommGroup B] [NormedSpace ℂ B] (a : A) :
    (ofSeminormedSpaces A B).rightSlice a = ⊤ := rfl

/-- Pointwise evaluation of `ofSeminormedSpaces A B` equals `‖a‖ * ‖b‖`. -/
@[simp, grind =]
theorem ofSeminormedSpaces_eval (A B : Type*) [SeminormedAddCommGroup A] [NormedSpace ℂ A]
    [SeminormedAddCommGroup B] [NormedSpace ℂ B] (a : A) (b : B)
    (h : (a, b) ∈ (Set.univ : Set (A × B)) := trivial) :
    (ofSeminormedSpaces A B).eval a b h = ‖a‖ * ‖b‖ := rfl

/-- Slice norm of `ofSeminormedSpaces A B` equals `‖x.1‖ * ‖k‖`. -/
@[simp, grind =]
theorem ofSeminormedSpaces_sliceNorm (A B : Type*) [SeminormedAddCommGroup A] [NormedSpace ℂ A]
    [SeminormedAddCommGroup B] [NormedSpace ℂ B] (k : B)
    (x : (ofSeminormedSpaces A B).leftSlice k) :
    (ofSeminormedSpaces A B).sliceNorm k x = ‖x.1‖ * ‖k‖ := rfl

/-- A complex seminormed space `X` canonically induces a `GeneralizedSymmetricTwoNorm` on
`Set.univ : Set (X × X)` via `(x, y) ↦ ‖x‖ * ‖y‖`. -/
def ofSeminormedSpaceSelf (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℂ X] :
    GeneralizedSymmetricTwoNorm (Set.univ : Set (X × X)) where
  symm_mem _ _ _ := trivial
  rightSlice _ := ⊤
  mem_rightSlice_iff _ _ := by simp
  toFun p := ‖p.1.1‖ * ‖p.1.2‖
  nonneg' p := by positivity
  symm' x y _ := by exact mul_comm ‖x‖ ‖y‖
  smul_right' α x y _ := by
    change ‖x‖ * ‖α • y‖ = ‖α‖ * (‖x‖ * ‖y‖)
    rw [norm_smul]
    ring
  add_right_le' x y z _ _ := by
    change ‖x‖ * ‖y + z‖ ≤ ‖x‖ * ‖y‖ + ‖x‖ * ‖z‖
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le y z) (norm_nonneg x)

/-- Right slices of `ofSeminormedSpaceSelf X` are `⊤`. -/
@[simp]
theorem ofSeminormedSpaceSelf_rightSlice (X : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] (x : X) :
    (ofSeminormedSpaceSelf X).rightSlice x = ⊤ := rfl

/-- Pointwise evaluation of `ofSeminormedSpaceSelf X` equals `‖x‖ * ‖y‖`. -/
@[simp, grind =]
theorem ofSeminormedSpaceSelf_eval (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    (x y : X) (h : (x, y) ∈ (Set.univ : Set (X × X)) := trivial) :
    (ofSeminormedSpaceSelf X).eval x y h = ‖x‖ * ‖y‖ := rfl

/-- Viewing `ofSeminormedSpaceSelf X` as a `GeneralizedTwoNorm` recovers
`ofSeminormedSpaces X X`. -/
@[simp]
theorem ofSeminormedSpaceSelf_toGeneralizedTwoNorm (X : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] :
    (ofSeminormedSpaceSelf X).toGeneralizedTwoNorm = ofSeminormedSpaces X X := by
  ext p
  rfl

/-- Slice norm of `(ofSeminormedSpaceSelf X).toGeneralizedTwoNorm` equals `‖x.1‖ * ‖k‖`. -/
theorem ofSeminormedSpaceSelf_sliceNorm (X : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] (k : X)
    (x : (ofSeminormedSpaceSelf X).toGeneralizedTwoNorm.leftSlice k) :
    (ofSeminormedSpaceSelf X).toGeneralizedTwoNorm.sliceNorm k x = ‖x.1‖ * ‖k‖ := rfl

/-- Reverse triangle inequality in the left argument of a `GeneralizedTwoNorm`:
`|‖a, c‖ - ‖b, c‖| ≤ ‖a - b, c‖` for all `(a, c), (b, c) ∈ W`. -/
theorem GeneralizedTwoNorm.abs_eval_sub_eval_le {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] {W : Set (A × B)} (N : GeneralizedTwoNorm W)
    {a b : A} {c : B} (hac : (a, c) ∈ W) (hbc : (b, c) ∈ W)
    (habc : (a - b, c) ∈ W := N.sub_mem_left hac hbc) :
    |N.eval a c hac - N.eval b c hbc| ≤ N.eval (a - b) c habc := by
  rw [abs_sub_le_iff]
  constructor
  · have hadd : (a - b + b, c) ∈ W := by simpa [sub_add_cancel] using hac
    have hle := N.eval_add_left_le habc hbc hadd
    have heq : N.eval (a - b + b) c hadd = N.eval a c hac := by
      simp only [sub_add_cancel]
    linarith
  · have hbac : (b - a, c) ∈ W := N.sub_mem_left hbc hac
    have hadd : (b - a + a, c) ∈ W := by simpa [sub_add_cancel] using hbc
    have hle := N.eval_add_left_le hbac hac hadd
    have heq : N.eval (b - a + a) c hadd = N.eval b c hbc := by
      simp only [sub_add_cancel]
    have hrev := N.eval_sub_rev_left hbac habc
    linarith

/-- Slice-norm form of the reverse triangle inequality:
`|sliceNorm k x - sliceNorm k y| ≤ sliceNorm k (x - y)`. -/
theorem GeneralizedTwoNorm.abs_sliceNorm_sub_sliceNorm_le {A B : Type*} [AddCommGroup A]
    [Module ℂ A] [AddCommGroup B] [Module ℂ B] {W : Set (A × B)} (N : GeneralizedTwoNorm W)
    (k : B) (x y : N.leftSlice k) :
    |N.sliceNorm k x - N.sliceNorm k y| ≤ N.sliceNorm k (x - y) :=
  N.abs_eval_sub_eval_le ((N.mem_leftSlice_iff x.1 k).mp x.2)
    ((N.mem_leftSlice_iff y.1 k).mp y.2) _

/-! ### Section 6: `k`-convergence, `k`-Cauchy sequences, and generalized `(2, k)`-Banach spaces -/

namespace GeneralizedTwoNorm

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {W : Set (A × B)}

/-- Directional `k`-convergence of a sequence `u : ℕ → N.leftSlice k` to `a : N.leftSlice k`:
for every `ε > 0`, there exists `M : ℕ` such that `‖u n - a, k‖ < ε` for all `n > M`. -/
def IsTwoKTendsto (N : GeneralizedTwoNorm W) (k : B) (u : ℕ → N.leftSlice k)
    (a : N.leftSlice k) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, ∀ n > M, N.sliceNorm k (u n - a) < ε

/-- Definitional unfolding of `IsTwoKTendsto`. -/
theorem isTwoKTendsto_def (N : GeneralizedTwoNorm W) (k : B) (u : ℕ → N.leftSlice k)
    (a : N.leftSlice k) :
    N.IsTwoKTendsto k u a = (∀ ε > 0, ∃ M : ℕ, ∀ n > M, N.sliceNorm k (u n - a) < ε) := rfl

/-- `IsTwoKTendsto k u a` is equivalent to `Tendsto (fun n ↦ N.sliceNorm k (u n - a)) atTop (𝓝 0)`.
-/
theorem isTwoKTendsto_iff_tendsto (N : GeneralizedTwoNorm W) (k : B)
    (u : ℕ → N.leftSlice k) (a : N.leftSlice k) :
    N.IsTwoKTendsto k u a ↔
      Filter.Tendsto (fun n ↦ N.sliceNorm k (u n - a)) Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨M, hM⟩ := h ε hε
    refine ⟨M + 1, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (N.sliceNorm_nonneg k _)]
    exact hM n (by omega)
  · intro h ε hε
    obtain ⟨M, hM⟩ := h ε hε
    refine ⟨M, fun n hn ↦ ?_⟩
    have hdist := hM n (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (N.sliceNorm_nonneg k _)] at hdist

/-- A sequence `u : ℕ → N.leftSlice k` is **`k`-Cauchy** if for every `ε > 0`, there exists `M : ℕ`
such that `‖u m - u n, k‖ < ε` whenever `m > M` and `n > M`. -/
def IsTwoKCauchySeq (N : GeneralizedTwoNorm W) (k : B) (u : ℕ → N.leftSlice k) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, ∀ m > M, ∀ n > M, N.sliceNorm k (u m - u n) < ε

/-- Definitional unfolding of `IsTwoKCauchySeq`. -/
theorem isTwoKCauchySeq_def (N : GeneralizedTwoNorm W) (k : B) (u : ℕ → N.leftSlice k) :
    N.IsTwoKCauchySeq k u =
      (∀ ε > 0, ∃ M : ℕ, ∀ m > M, ∀ n > M, N.sliceNorm k (u m - u n) < ε) := rfl

/-- `(W, ‖·, ·‖)` is a **generalized `(2, k)`-Banach space** if every `k`-Cauchy sequence in
`N.leftSlice k` `k`-converges to an element of `N.leftSlice k`. -/
def IsGeneralizedTwoKBanach (N : GeneralizedTwoNorm W) (k : B) : Prop :=
  ∀ u : ℕ → N.leftSlice k, N.IsTwoKCauchySeq k u → ∃ a : N.leftSlice k, N.IsTwoKTendsto k u a

/-- Definitional unfolding of `IsGeneralizedTwoKBanach`. -/
theorem isGeneralizedTwoKBanach_def (N : GeneralizedTwoNorm W) (k : B) :
    N.IsGeneralizedTwoKBanach k =
      (∀ u : ℕ → N.leftSlice k, N.IsTwoKCauchySeq k u →
        ∃ a : N.leftSlice k, N.IsTwoKTendsto k u a) := rfl

/-- Constant sequences `k`-converge to their constant value. -/
theorem IsTwoKTendsto.const (N : GeneralizedTwoNorm W) (k : B) (a : N.leftSlice k) :
    N.IsTwoKTendsto k (fun _ ↦ a) a :=
  fun ε hε ↦ ⟨0, fun _ _ ↦ by simpa using hε⟩

/-- Every `k`-convergent sequence in `N.leftSlice k` is `k`-Cauchy. -/
theorem IsTwoKTendsto.isTwoKCauchySeq {N : GeneralizedTwoNorm W} {k : B}
    {u : ℕ → N.leftSlice k} {a : N.leftSlice k} (hu : N.IsTwoKTendsto k u a) :
    N.IsTwoKCauchySeq k u := by
  intro ε hε
  obtain ⟨M, hM⟩ := hu (ε / 2) (half_pos hε)
  refine ⟨M, fun m hm n hn ↦ ?_⟩
  have htri := N.sliceNorm_sub_triangle k (u m) a (u n)
  rw [N.sliceNorm_sub_rev k a (u n)] at htri
  linarith [hM m hm, hM n hn]

end GeneralizedTwoNorm

/-- If `A` is a complete complex seminormed space and `B` is any complex seminormed space, then
`ofSeminormedSpaces A B` is a generalized `(2, k)`-Banach space for every `k : B`. -/
theorem isGeneralizedTwoKBanach_ofSeminormedSpaces (A B : Type*)
    [SeminormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    [SeminormedAddCommGroup B] [NormedSpace ℂ B] (k : B) :
    (ofSeminormedSpaces A B).IsGeneralizedTwoKBanach k := by
  intro u hu
  by_cases hk : ‖k‖ = 0
  · refine ⟨0, fun ε hε ↦ ⟨0, fun n _ ↦ ?_⟩⟩
    rw [ofSeminormedSpaces_sliceNorm, hk, mul_zero]
    exact hε
  · have hk_pos : 0 < ‖k‖ := lt_of_le_of_ne (norm_nonneg k) (Ne.symm hk)
    let v : ℕ → A := fun n ↦ (u n).1
    have hcauchy : CauchySeq v := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨M, hM⟩ := hu (ε * ‖k‖) (mul_pos hε hk_pos)
      refine ⟨M + 1, fun m hm n hn ↦ ?_⟩
      have hmn := hM m (by omega) n (by omega)
      simp only [ofSeminormedSpaces_sliceNorm, AddSubgroupClass.coe_sub] at hmn
      rw [dist_eq_norm]
      exact lt_of_mul_lt_mul_right hmn (norm_nonneg k)
    obtain ⟨a₀, ha₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨⟨a₀, trivial⟩, ?_⟩
    rw [GeneralizedTwoNorm.isTwoKTendsto_iff_tendsto]
    have hnorm : Filter.Tendsto (fun n ↦ ‖v n - a₀‖ * ‖k‖) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp ha₀).mul_const ‖k‖
    exact hnorm

/-- The Euclidean-scalar generalized two-norm `complexPairTwoNorm` on `ℂ² × ℂ` is a generalized
`(2, k)`-Banach space for every `k : ℂ`. -/
theorem isGeneralizedTwoKBanach_complexPairTwoNorm (k : ℂ) :
    complexPairTwoNorm.IsGeneralizedTwoKBanach k := by
  intro u hu
  by_cases hk : k = 0
  · refine ⟨0, fun ε hε ↦ ⟨0, fun n _ ↦ ?_⟩⟩
    rw [complexPairTwoNorm_sliceNorm, hk, norm_zero, mul_zero]
    exact hε
  · have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
    let v : ℕ → EuclideanSpace ℂ (Fin 2) := fun n ↦ toEuclideanPair (u n).1
    have hcauchy : CauchySeq v := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨M, hM⟩ := hu (ε * ‖k‖) (mul_pos hε hk_pos)
      refine ⟨M + 1, fun m hm n hn ↦ ?_⟩
      have hmn := hM m (by omega) n (by omega)
      simp only [complexPairTwoNorm_sliceNorm, AddSubgroupClass.coe_sub,
        ← norm_toEuclideanPair, toEuclideanPair_sub] at hmn
      rw [dist_eq_norm]
      exact lt_of_mul_lt_mul_right hmn (norm_nonneg k)
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    let a₀ : ℂ × ℂ := (x₀ 0, x₀ 1)
    have ha₀_eq : toEuclideanPair a₀ = x₀ := by
      ext i
      fin_cases i <;> rfl
    refine ⟨⟨a₀, trivial⟩, ?_⟩
    rw [GeneralizedTwoNorm.isTwoKTendsto_iff_tendsto]
    have hnorm : Filter.Tendsto (fun n ↦ ‖v n - x₀‖ * ‖k‖) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hx₀).mul_const ‖k‖
    refine hnorm.congr fun n ↦ ?_
    simp only [complexPairTwoNorm_sliceNorm, AddSubgroupClass.coe_sub,
      ← norm_toEuclideanPair, toEuclideanPair_sub, ha₀_eq]
    rfl

end Papers.arxiv_2504_19068
