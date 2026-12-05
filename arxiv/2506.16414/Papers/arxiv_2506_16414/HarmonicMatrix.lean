module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Agustín Martínez, "On the
   Existence and Uniqueness of Symmetric Structures Generating Complete Ordered Pairs",
   arXiv:2506.16414, https://arxiv.org/abs/2506.16414. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Harmonic Matrices, Isomorphisms, and Small-Order Examples

Foundational definitions and properties of harmonic matrices, symmetric and dihedral harmonic
matrices, matrix isomorphism, small-order constructions (`n = 4` and `n = 6`), and the
nonexistence of harmonic matrices of order `n = 3`, formalized under standard Lean axioms.

## Main declarations

- `transitionLeft`, `transitionRight`, `IsHarmonicMatrix`, `transitionPair`,
  `isHarmonicMatrix_iff_bijective_transition`, `isHarmonicMatrix_iff_injective_transition`,
  `isHarmonicMatrix_iff_surjective_transition`, `isHarmonicMatrix_of_decidable`: consecutive
  horizontal transition indices, the harmonic matrix predicate, and finite-cardinality criteria.
- `IsSymmetricHarmonicMatrix`, `IsSymmetricHarmonicMatrix.toLatinSquare`,
  `IsSymmetricHarmonicMatrix.isLatinSquare`, `rowTransitionFinset`, `colTransitionFinset`,
  `IsSymmetricHarmonicMatrix.rowTransitionFinset_eq_colTransitionFinset`: symmetric harmonic
  matrices, bundled `LatinSquare` bridge, and equivalent row-column transition sets (P2).
- `IsDihedralHarmonicMatrix`, `IsDihedralHarmonicMatrix.isSymmetricHarmonicMatrix`,
  `IsDihedralHarmonicMatrix.apply_rev_both`, `IsDihedralHarmonicMatrix.gaussian_row_sum`,
  `IsDihedralHarmonicMatrix.gaussian_col_sum`,
  `IsDihedralHarmonicMatrix.eq_of_eq_on_half_cols`: full dihedral symmetry (P1), Gaussian
  complementary row/column sum identities, and half-matrix reconstruction.
- `MatrixIso`, `MatrixIso.equivalence`, `MatrixIso.toLatinSquareIsotopism`,
  `IsHarmonicMatrix.of_matrixIso`, `exists_matrixIso_rowZero_id_of_isSymmetricHarmonicMatrix`,
  `IsHarmonicMatrix.colZero_bijective`, `exists_matrixIso_rowZero_colZero_id_of_isHarmonicMatrix`:
  row-permutation and global-relabeling equivalence, `LatinSquare.Isotopism` bridge, invariance
  of harmonicity, and canonical row/column-`0` normalization.
- `rowEdgeFinset`, `pairwiseDisjoint_rowEdgeFinset`, `biUnion_rowEdgeFinset`: directed path
  decomposition of the off-diagonal pairs of `Fin n × Fin n` into `n` row transition sets.
- `harmonicFour`, `harmonicFourAlt`, `harmonicSix`, `isDihedralHarmonicMatrix_harmonicFour`,
  `matrixIso_harmonicFour_harmonicFourAlt`, `isDihedralHarmonicMatrix_harmonicSix`,
  `not_exists_isHarmonicMatrix_three`: explicit harmonic structures of orders `4` and `6` and
  a counterexample showing no harmonic matrix of order `3` exists.

## Source correspondence

Formalizes Section 1 (`arXiv:2506.16414v1`) and the symmetry/Gaussian-sum properties of
Section 3.1:
- Section 1 (`K_n` decomposition): `rowEdgeFinset`, `pairwiseDisjoint_rowEdgeFinset`,
  `biUnion_rowEdgeFinset`.
- Section 1.1, Definition 1: `transitionLeft`, `transitionRight`, `IsHarmonicMatrix`.
- Section 1.2: `harmonicFour`, `harmonicSix`, `isHarmonicMatrix_harmonicFour`,
  `isHarmonicMatrix_harmonicSix`.
- Section 1.3, Definition 2 & Example: `MatrixIso`, `harmonicFourAlt`,
  `matrixIso_harmonicFour_harmonicFourAlt`.
- Section 1.5, Theorem (unqualified `n ≥ 2` existence): refuted at `n = 3` by
  `not_exists_isHarmonicMatrix_three`.
- Section 1.7 (P1–P2) & Section 3.1: `IsSymmetricHarmonicMatrix`, `IsDihedralHarmonicMatrix`,
  `IsSymmetricHarmonicMatrix.rowTransitionFinset_eq_colTransitionFinset`,
  `IsDihedralHarmonicMatrix.gaussian_row_sum`, `IsDihedralHarmonicMatrix.eq_of_eq_on_half_cols`.

## Formalization Notes

- Section 1.5, Theorem (`main.tex`, lines 188–191,
  `arXiv:2506.16414v1`) states that a harmonic matrix of order `n` exists for all `n ≥ 2`
  (whereas the abstract, Section 1.6, and Section 2 restrict to even `n`). At `n = 3`, no
  harmonic matrix exists (`not_exists_isHarmonicMatrix_three`).
-/

@[expose] public section

namespace Papers.arxiv_2506_16414

open Matrix

/-! ### Consecutive transition indices and harmonic matrices -/

section HarmonicMatrix

/-- Left index `j` (embedded into `Fin n`) of a consecutive transition pair `(j, j + 1)`. -/
def transitionLeft {n : ℕ} (j : Fin (n - 1)) : Fin n :=
  ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩

/-- Right index `j + 1` (embedded into `Fin n`) of a consecutive transition pair `(j, j + 1)`. -/
def transitionRight {n : ℕ} (j : Fin (n - 1)) : Fin n :=
  ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩

/-- The underlying natural number of `transitionLeft j` is `j.val`. -/
@[simp]
lemma transitionLeft_val {n : ℕ} (j : Fin (n - 1)) : (transitionLeft j).val = j.val :=
  rfl

/-- The underlying natural number of `transitionRight j` is `j.val + 1`. -/
@[simp]
lemma transitionRight_val {n : ℕ} (j : Fin (n - 1)) : (transitionRight j).val = j.val + 1 :=
  rfl

/-- `transitionLeft j` is strictly less than `transitionRight j`. -/
lemma transitionLeft_lt_transitionRight {n : ℕ} (j : Fin (n - 1)) :
    transitionLeft j < transitionRight j :=
  Nat.lt_succ_self j.val

/-- `transitionLeft j` and `transitionRight j` are distinct indices in `Fin n`. -/
lemma transitionLeft_ne_transitionRight {n : ℕ} (j : Fin (n - 1)) :
    transitionLeft j ≠ transitionRight j :=
  (transitionLeft_lt_transitionRight j).ne

/-- A square `n × n` matrix `M` over `Fin n` is harmonic if every row of `M` is a bijection on
`Fin n` and every ordered pair `(a, b)` of distinct symbols occurs uniquely as a consecutive
horizontal transition `(M i j, M i (j + 1))`. -/
def IsHarmonicMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n)) : Prop :=
  (∀ i : Fin n, Function.Bijective (M i)) ∧
    ∀ a b : Fin n, a ≠ b →
      ∃! p : Fin n × Fin (n - 1),
        M p.1 (transitionLeft p.2) = a ∧ M p.1 (transitionRight p.2) = b

/-- Definitional unfolding of `IsHarmonicMatrix`. -/
lemma isHarmonicMatrix_def {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n)) :
    IsHarmonicMatrix M ↔
      (∀ i : Fin n, Function.Bijective (M i)) ∧
        ∀ a b : Fin n, a ≠ b →
          ∃! p : Fin n × Fin (n - 1),
            M p.1 (transitionLeft p.2) = a ∧ M p.1 (transitionRight p.2) = b :=
  Iff.rfl

/-- Characterization of `IsHarmonicMatrix` by row bijectivity and unique horizontal transitions. -/
@[simp, grind =]
lemma isHarmonicMatrix_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) (Fin n)} :
    IsHarmonicMatrix M ↔
      (∀ i : Fin n, Function.Bijective (M i)) ∧
        ∀ a b : Fin n, a ≠ b →
          ∃! p : Fin n × Fin (n - 1),
            M p.1 (transitionLeft p.2) = a ∧ M p.1 (transitionRight p.2) = b :=
  Iff.rfl

/-- Every row of a harmonic matrix is a bijection on `Fin n`. -/
theorem IsHarmonicMatrix.row_bijective {n : ℕ} {M : Matrix (Fin n) (Fin n) (Fin n)}
    (hM : IsHarmonicMatrix M) (i : Fin n) : Function.Bijective (M i) :=
  hM.1 i

/-- Every row of a harmonic matrix is injective. -/
theorem IsHarmonicMatrix.row_injective {n : ℕ} {M : Matrix (Fin n) (Fin n) (Fin n)}
    (hM : IsHarmonicMatrix M) (i : Fin n) : Function.Injective (M i) :=
  (hM.1 i).injective

/-- Every ordered pair of distinct symbols appears uniquely as a consecutive horizontal transition
in a harmonic matrix. -/
theorem IsHarmonicMatrix.transition_unique {n : ℕ} {M : Matrix (Fin n) (Fin n) (Fin n)}
    (hM : IsHarmonicMatrix M) {a b : Fin n} (hab : a ≠ b) :
    ∃! p : Fin n × Fin (n - 1),
      M p.1 (transitionLeft p.2) = a ∧ M p.1 (transitionRight p.2) = b :=
  hM.2 a b hab

/-- Given a matrix `M` whose rows are bijective, `transitionPair M hrow` sends each position
`(i, j) : Fin n × Fin (n - 1)` to the consecutive horizontal transition pair
`(M i j, M i (j + 1))` of distinct elements. -/
def transitionPair {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n))
    (hrow : ∀ i, Function.Bijective (M i)) (p : Fin n × Fin (n - 1)) :
    { ab : Fin n × Fin n // ab.1 ≠ ab.2 } :=
  ⟨(M p.1 (transitionLeft p.2), M p.1 (transitionRight p.2)),
    fun h ↦ transitionLeft_ne_transitionRight p.2 ((hrow p.1).injective h)⟩

/-- First coordinate of `transitionPair M hrow p`. -/
@[simp]
lemma transitionPair_fst {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n))
    (hrow : ∀ i, Function.Bijective (M i)) (p : Fin n × Fin (n - 1)) :
    (transitionPair M hrow p).1.1 = M p.1 (transitionLeft p.2) :=
  rfl

/-- Second coordinate of `transitionPair M hrow p`. -/
@[simp]
lemma transitionPair_snd {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n))
    (hrow : ∀ i, Function.Bijective (M i)) (p : Fin n × Fin (n - 1)) :
    (transitionPair M hrow p).1.2 = M p.1 (transitionRight p.2) :=
  rfl

private lemma card_ne_prod_fin (n : ℕ) :
    Fintype.card { ab : Fin n × Fin n // ab.1 ≠ ab.2 } = n * (n - 1) := by
  have hdiag : Fintype.card { ab : Fin n × Fin n // ab.1 = ab.2 } = n := by
    refine (Fintype.card_congr ?_).trans (Fintype.card_fin n)
    exact
      { toFun := fun ab ↦ ab.1.1
        invFun := fun i ↦ ⟨(i, i), rfl⟩
        left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by cases hij; rfl
        right_inv := fun _ ↦ rfl }
  rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, hdiag,
    Nat.mul_sub_left_distrib, mul_one]

private lemma card_transition_eq (n : ℕ) :
    Fintype.card (Fin n × Fin (n - 1)) =
      Fintype.card { ab : Fin n × Fin n // ab.1 ≠ ab.2 } := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_ne_prod_fin]

/-- A row-bijective matrix `M` is harmonic if and only if `transitionPair M hrow` is a
bijection onto ordered pairs of distinct elements of `Fin n`. -/
theorem isHarmonicMatrix_iff_bijective_transition {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n))
    (hrow : ∀ i, Function.Bijective (M i)) :
    IsHarmonicMatrix M ↔ Function.Bijective (transitionPair M hrow) := by
  rw [isHarmonicMatrix_iff, Function.bijective_iff_existsUnique]
  refine ⟨fun ⟨_, huniq⟩ ⟨⟨a, b⟩, hab⟩ ↦ ?_, fun hbij ↦ ⟨hrow, fun a b hab ↦ ?_⟩⟩
  · obtain ⟨p, hp, hpuniq⟩ := huniq a b hab
    exact ⟨p, Subtype.ext (Prod.ext hp.1 hp.2), fun q hq ↦
      hpuniq q ⟨congrArg Prod.fst (Subtype.ext_iff.mp hq),
        congrArg Prod.snd (Subtype.ext_iff.mp hq)⟩⟩
  · obtain ⟨p, hp, hpuniq⟩ := hbij ⟨(a, b), hab⟩
    exact ⟨p, ⟨congrArg Prod.fst (Subtype.ext_iff.mp hp),
        congrArg Prod.snd (Subtype.ext_iff.mp hp)⟩,
      fun q hq ↦ hpuniq q (Subtype.ext (Prod.ext hq.1 hq.2))⟩

/-- A row-bijective matrix `M` is harmonic if and only if `transitionPair M hrow` is
injective. -/
theorem isHarmonicMatrix_iff_injective_transition {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n))
    (hrow : ∀ i, Function.Bijective (M i)) :
    IsHarmonicMatrix M ↔ Function.Injective (transitionPair M hrow) := by
  rw [isHarmonicMatrix_iff_bijective_transition M hrow,
    Fintype.bijective_iff_injective_and_card]
  exact and_iff_left (card_transition_eq n)

/-- A row-bijective matrix `M` is harmonic if and only if `transitionPair M hrow` is
surjective. -/
theorem isHarmonicMatrix_iff_surjective_transition {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n))
    (hrow : ∀ i, Function.Bijective (M i)) :
    IsHarmonicMatrix M ↔ Function.Surjective (transitionPair M hrow) := by
  rw [isHarmonicMatrix_iff_bijective_transition M hrow,
    Fintype.bijective_iff_surjective_and_card]
  exact and_iff_left (card_transition_eq n)

end HarmonicMatrix

/-! ### Symmetric and dihedral harmonic matrices -/

section Symmetries

/-- A square `n × n` matrix `M` over `Fin n` is a symmetric harmonic matrix if it is harmonic
and equal to its own transpose (`Mᵀ = M`). -/
def IsSymmetricHarmonicMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n)) : Prop :=
  IsHarmonicMatrix M ∧ Mᵀ = M

/-- Definitional unfolding of `IsSymmetricHarmonicMatrix`. -/
lemma isSymmetricHarmonicMatrix_def {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n)) :
    IsSymmetricHarmonicMatrix M ↔ IsHarmonicMatrix M ∧ Mᵀ = M :=
  Iff.rfl

/-- Characterization of `IsSymmetricHarmonicMatrix` by harmonicity and transpose symmetry. -/
@[simp, grind =]
lemma isSymmetricHarmonicMatrix_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) (Fin n)} :
    IsSymmetricHarmonicMatrix M ↔ IsHarmonicMatrix M ∧ Mᵀ = M :=
  Iff.rfl

/-- A symmetric harmonic matrix is harmonic. -/
theorem IsSymmetricHarmonicMatrix.isHarmonicMatrix {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsSymmetricHarmonicMatrix M) :
    IsHarmonicMatrix M :=
  hM.1

/-- A symmetric harmonic matrix equals its transpose. -/
theorem IsSymmetricHarmonicMatrix.transpose_eq {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsSymmetricHarmonicMatrix M) :
    Mᵀ = M :=
  hM.2

/-- Entrywise transpose symmetry `M j i = M i j` for a symmetric harmonic matrix. -/
lemma IsSymmetricHarmonicMatrix.apply_symm {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsSymmetricHarmonicMatrix M) (i j : Fin n) :
    M j i = M i j :=
  congrFun (congrFun hM.2 i) j

/-- Every column of a symmetric harmonic matrix is a bijection on `Fin n`. -/
theorem IsSymmetricHarmonicMatrix.col_bijective {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsSymmetricHarmonicMatrix M) (j : Fin n) :
    Function.Bijective (fun i ↦ M i j) := by
  have hcol : (fun i ↦ M i j) = M j := funext fun i ↦ hM.apply_symm j i
  rw [hcol]
  exact hM.1.1 j

/-- Bundle a symmetric harmonic matrix as a `LatinSquare (Fin n)`. -/
def IsSymmetricHarmonicMatrix.toLatinSquare {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsSymmetricHarmonicMatrix M) :
    LatinSquare (Fin n) :=
  ⟨M, hM.1.1, hM.col_bijective⟩

/-- Definitional unfolding of `IsSymmetricHarmonicMatrix.toLatinSquare`. -/
lemma IsSymmetricHarmonicMatrix.toLatinSquare_def {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsSymmetricHarmonicMatrix M) :
    hM.toLatinSquare = ⟨M, hM.1.1, hM.col_bijective⟩ :=
  rfl

/-- Entrywise evaluation of `IsSymmetricHarmonicMatrix.toLatinSquare`. -/
@[simp, grind =]
lemma IsSymmetricHarmonicMatrix.toLatinSquare_apply {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsSymmetricHarmonicMatrix M) (i j : Fin n) :
    hM.toLatinSquare i j = M i j :=
  rfl

/-- Every symmetric harmonic matrix is a Latin square on `Fin n`. -/
theorem IsSymmetricHarmonicMatrix.isLatinSquare {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsSymmetricHarmonicMatrix M) :
    IsLatinSquare M :=
  ⟨hM.1.1, hM.col_bijective⟩

/-- The transpose of a symmetric harmonic matrix is harmonic. -/
theorem IsSymmetricHarmonicMatrix.transpose {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsSymmetricHarmonicMatrix M) :
    IsHarmonicMatrix Mᵀ := by
  rw [hM.2]
  exact hM.1

/-- Consecutive vertical transitions along columns of a symmetric harmonic matrix bijectively
cover all ordered pairs of distinct elements of `Fin n`. -/
theorem IsSymmetricHarmonicMatrix.col_transition_bijective {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsSymmetricHarmonicMatrix M) :
    Function.Bijective (transitionPair Mᵀ hM.isLatinSquare.2) :=
  (isHarmonicMatrix_iff_bijective_transition Mᵀ hM.isLatinSquare.2).mp hM.transpose

/-- Every ordered pair `(a, b)` of distinct elements occurs uniquely as a consecutive vertical
transition `(M j i, M (j + 1) i)` in a symmetric harmonic matrix. -/
theorem IsSymmetricHarmonicMatrix.col_transition_unique {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsSymmetricHarmonicMatrix M)
    {a b : Fin n} (hab : a ≠ b) :
    ∃! p : Fin n × Fin (n - 1),
      M (transitionLeft p.2) p.1 = a ∧ M (transitionRight p.2) p.1 = b :=
  hM.transpose.2 a b hab

/-- The finite set of all consecutive horizontal transition pairs `(M i j, M i (j + 1))`
in a matrix `M`. -/
def rowTransitionFinset {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n)) :
    Finset (Fin n × Fin n) :=
  Finset.univ.image fun p : Fin n × Fin (n - 1) ↦
    (M p.1 (transitionLeft p.2), M p.1 (transitionRight p.2))

/-- The finite set of all consecutive vertical transition pairs `(M j i, M (j + 1) i)`
in a matrix `M`. -/
def colTransitionFinset {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n)) :
    Finset (Fin n × Fin n) :=
  Finset.univ.image fun p : Fin n × Fin (n - 1) ↦
    (M (transitionLeft p.2) p.1, M (transitionRight p.2) p.1)

/-- In any symmetric harmonic matrix, the set of directed pairs generated by consecutively
traversing the rows equals the set generated by traversing the columns. -/
theorem IsSymmetricHarmonicMatrix.rowTransitionFinset_eq_colTransitionFinset {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsSymmetricHarmonicMatrix M) :
    rowTransitionFinset M = colTransitionFinset M := by
  ext ⟨a, b⟩
  simp only [rowTransitionFinset, colTransitionFinset, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨p, hp⟩
    rw [Prod.mk.injEq] at hp
    exact ⟨p, Prod.ext ((hM.apply_symm _ _).trans hp.1) ((hM.apply_symm _ _).trans hp.2)⟩
  · rintro ⟨p, hp⟩
    rw [Prod.mk.injEq] at hp
    exact ⟨p, Prod.ext ((hM.apply_symm _ _).symm.trans hp.1)
      ((hM.apply_symm _ _).symm.trans hp.2)⟩

/-- A square `n × n` matrix `M` over `Fin n` is a dihedral harmonic matrix if it is harmonic,
symmetric across the main diagonal (`Mᵀ = M`), symmetric across the secondary diagonal
(`M i j = M (Fin.rev j) (Fin.rev i)`), and anti-symmetric under horizontal reflection
(`M (Fin.rev i) j = Fin.rev (M i j)`). -/
def IsDihedralHarmonicMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n)) : Prop :=
  IsHarmonicMatrix M ∧
    Mᵀ = M ∧
    (∀ i j : Fin n, M i j = M (Fin.rev j) (Fin.rev i)) ∧
    (∀ i j : Fin n, M (Fin.rev i) j = Fin.rev (M i j))

/-- Definitional unfolding of `IsDihedralHarmonicMatrix`. -/
lemma isDihedralHarmonicMatrix_def {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n)) :
    IsDihedralHarmonicMatrix M ↔
      IsHarmonicMatrix M ∧
        Mᵀ = M ∧
        (∀ i j : Fin n, M i j = M (Fin.rev j) (Fin.rev i)) ∧
        (∀ i j : Fin n, M (Fin.rev i) j = Fin.rev (M i j)) :=
  Iff.rfl

/-- Characterization of `IsDihedralHarmonicMatrix`. -/
@[simp, grind =]
lemma isDihedralHarmonicMatrix_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) (Fin n)} :
    IsDihedralHarmonicMatrix M ↔
      IsHarmonicMatrix M ∧
        Mᵀ = M ∧
        (∀ i j : Fin n, M i j = M (Fin.rev j) (Fin.rev i)) ∧
        (∀ i j : Fin n, M (Fin.rev i) j = Fin.rev (M i j)) :=
  Iff.rfl

/-- A dihedral harmonic matrix is harmonic. -/
theorem IsDihedralHarmonicMatrix.isHarmonicMatrix {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsDihedralHarmonicMatrix M) :
    IsHarmonicMatrix M :=
  hM.1

/-- A dihedral harmonic matrix is a symmetric harmonic matrix. -/
theorem IsDihedralHarmonicMatrix.isSymmetricHarmonicMatrix {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsDihedralHarmonicMatrix M) :
    IsSymmetricHarmonicMatrix M :=
  ⟨hM.1, hM.2.1⟩

/-- Secondary-diagonal symmetry `M i j = M (Fin.rev j) (Fin.rev i)` of a dihedral harmonic
matrix. -/
lemma IsDihedralHarmonicMatrix.apply_rev_diag {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsDihedralHarmonicMatrix M) (i j : Fin n) :
    M i j = M (Fin.rev j) (Fin.rev i) :=
  hM.2.2.1 i j

/-- Horizontal-reflection anti-symmetry `M (Fin.rev i) j = Fin.rev (M i j)` of a dihedral
harmonic matrix. -/
lemma IsDihedralHarmonicMatrix.apply_rev_left {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsDihedralHarmonicMatrix M) (i j : Fin n) :
    M (Fin.rev i) j = Fin.rev (M i j) :=
  hM.2.2.2 i j

/-- Vertical-reflection anti-symmetry `M i (Fin.rev j) = Fin.rev (M i j)` of a dihedral
harmonic matrix. -/
lemma IsDihedralHarmonicMatrix.apply_rev_right {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsDihedralHarmonicMatrix M) (i j : Fin n) :
    M i (Fin.rev j) = Fin.rev (M i j) := by
  rw [hM.isSymmetricHarmonicMatrix.apply_symm (Fin.rev j) i, hM.apply_rev_left j i,
    hM.isSymmetricHarmonicMatrix.apply_symm i j]

/-- Central `180°` rotational symmetry `M (Fin.rev i) (Fin.rev j) = M i j` of a dihedral
harmonic matrix. -/
lemma IsDihedralHarmonicMatrix.apply_rev_both {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsDihedralHarmonicMatrix M) (i j : Fin n) :
    M (Fin.rev i) (Fin.rev j) = M i j := by
  rw [hM.apply_rev_left i (Fin.rev j), hM.apply_rev_right i j, Fin.rev_rev]

/-- Gaussian row-sum identity: in `1`-based indexing `(x.val + 1)`, symmetric entries across the
vertical midline of any row in a dihedral harmonic matrix sum to `n + 1`. -/
theorem IsDihedralHarmonicMatrix.gaussian_row_sum {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsDihedralHarmonicMatrix M) (i j : Fin n) :
    (M i j).val + 1 + ((M i (Fin.rev j)).val + 1) = n + 1 := by
  rw [hM.apply_rev_right i j, Fin.val_rev]
  have hlt : (M i j).val < n := (M i j).isLt
  omega

/-- Gaussian column-sum identity: in `1`-based indexing `(x.val + 1)`, symmetric entries across
the horizontal midline of any column in a dihedral harmonic matrix sum to `n + 1`. -/
theorem IsDihedralHarmonicMatrix.gaussian_col_sum {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsDihedralHarmonicMatrix M) (i j : Fin n) :
    (M i j).val + 1 + ((M (Fin.rev i) j).val + 1) = n + 1 := by
  rw [hM.apply_rev_left i j, Fin.val_rev]
  have hlt : (M i j).val < n := (M i j).isLt
  omega

/-- Half-matrix reconstruction: two dihedral harmonic matrices of order `n` that agree on the
left half `j.val < (n + 1) / 2` of every row are equal. -/
theorem IsDihedralHarmonicMatrix.eq_of_eq_on_half_cols {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) (Fin n)}
    (hM : IsDihedralHarmonicMatrix M) (hN : IsDihedralHarmonicMatrix N)
    (h : ∀ i j : Fin n, j.val < (n + 1) / 2 → M i j = N i j) : M = N := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hlt : j.val < (n + 1) / 2
  · exact h i j hlt
  · have hj : j.val < n := j.isLt
    have hrev_lt : (Fin.rev j).val < (n + 1) / 2 := by
      rw [Fin.val_rev]
      omega
    have hMrev : M i j = Fin.rev (M i (Fin.rev j)) := by
      rw [hM.apply_rev_right i j, Fin.rev_rev]
    have hNrev : N i j = Fin.rev (N i (Fin.rev j)) := by
      rw [hN.apply_rev_right i j, Fin.rev_rev]
    rw [hMrev, hNrev, h i (Fin.rev j) hrev_lt]

end Symmetries

/-! ### Matrix isomorphism and canonical normalization -/

section Isomorphism

/-- Two `n × n` matrices `M` and `N` over `Fin n` are isomorphic if `N` is obtained from `M`
by a global symbol relabeling `σ : Equiv.Perm (Fin n)` and a row permutation
`τ : Equiv.Perm (Fin n)`, i.e., `N (τ i) j = σ (M i j)` for all `i, j : Fin n`. -/
def MatrixIso {n : ℕ} (M N : Matrix (Fin n) (Fin n) (Fin n)) : Prop :=
  ∃ σ τ : Equiv.Perm (Fin n), ∀ i j : Fin n, N (τ i) j = σ (M i j)

/-- Definitional unfolding of `MatrixIso`. -/
lemma matrixIso_def {n : ℕ} (M N : Matrix (Fin n) (Fin n) (Fin n)) :
    MatrixIso M N ↔ ∃ σ τ : Equiv.Perm (Fin n), ∀ i j : Fin n, N (τ i) j = σ (M i j) :=
  Iff.rfl

/-- Characterization of `MatrixIso M N`. -/
@[simp, grind =]
lemma matrixIso_iff {n : ℕ} {M N : Matrix (Fin n) (Fin n) (Fin n)} :
    MatrixIso M N ↔ ∃ σ τ : Equiv.Perm (Fin n), ∀ i j : Fin n, N (τ i) j = σ (M i j) :=
  Iff.rfl

/-- Matrix isomorphism is reflexive. -/
theorem MatrixIso.refl {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n)) : MatrixIso M M :=
  ⟨Equiv.refl (Fin n), Equiv.refl (Fin n), fun _ _ ↦ rfl⟩

/-- Matrix isomorphism is symmetric. -/
theorem MatrixIso.symm {n : ℕ} {M N : Matrix (Fin n) (Fin n) (Fin n)}
    (h : MatrixIso M N) : MatrixIso N M := by
  obtain ⟨σ, τ, hmap⟩ := h
  refine ⟨σ.symm, τ.symm, fun i j ↦ ?_⟩
  rw [Equiv.eq_symm_apply, ← hmap (τ.symm i) j, Equiv.apply_symm_apply]

/-- Matrix isomorphism is transitive. -/
theorem MatrixIso.trans {n : ℕ} {M N K : Matrix (Fin n) (Fin n) (Fin n)}
    (h₁ : MatrixIso M N) (h₂ : MatrixIso N K) : MatrixIso M K := by
  obtain ⟨σ₁, τ₁, hmap₁⟩ := h₁
  obtain ⟨σ₂, τ₂, hmap₂⟩ := h₂
  refine ⟨σ₂ * σ₁, τ₂ * τ₁, fun i j ↦ ?_⟩
  simp only [Equiv.Perm.mul_apply, hmap₂, hmap₁]

/-- Matrix isomorphism `MatrixIso` forms an equivalence relation on `n × n` matrices. -/
theorem MatrixIso.equivalence (n : ℕ) : Equivalence (@MatrixIso n) :=
  ⟨MatrixIso.refl, @MatrixIso.symm n, @MatrixIso.trans n⟩

/-- A matrix isomorphism between two symmetric harmonic matrices induces a `LatinSquare.Isotopism`
between their bundled Latin squares. -/
def MatrixIso.toLatinSquareIsotopism {n : ℕ} {M N : Matrix (Fin n) (Fin n) (Fin n)}
    (hM : IsSymmetricHarmonicMatrix M) (hN : IsSymmetricHarmonicMatrix N)
    (σ τ : Equiv.Perm (Fin n)) (hmap : ∀ i j : Fin n, N (τ i) j = σ (M i j)) :
    LatinSquare.Isotopism hM.toLatinSquare hN.toLatinSquare where
  rowEquiv := τ
  colEquiv := Equiv.refl (Fin n)
  symEquiv := σ
  map_apply i j := (hmap i j).symm

/-- Harmonicity is invariant under matrix isomorphism. -/
theorem IsHarmonicMatrix.of_matrixIso {n : ℕ} {M N : Matrix (Fin n) (Fin n) (Fin n)}
    (hM : IsHarmonicMatrix M) (hiso : MatrixIso M N) : IsHarmonicMatrix N := by
  obtain ⟨σ, τ, hmap⟩ := hiso
  refine ⟨fun i ↦ ?_, fun a b hab ↦ ?_⟩
  · have hrow : N i = σ ∘ M (τ.symm i) := by
      funext j
      simpa using hmap (τ.symm i) j
    rw [hrow]
    exact σ.bijective.comp (hM.1 (τ.symm i))
  · have hab' : σ.symm a ≠ σ.symm b := fun h ↦ hab (σ.symm.injective h)
    obtain ⟨p, hp, hpuniq⟩ := hM.2 (σ.symm a) (σ.symm b) hab'
    refine ⟨(τ p.1, p.2), ⟨?_, ?_⟩, fun q hq ↦ ?_⟩
    · rw [hmap, hp.1, Equiv.apply_symm_apply]
    · rw [hmap, hp.2, Equiv.apply_symm_apply]
    · have hq' :
          M (τ.symm q.1) (transitionLeft q.2) = σ.symm a ∧
            M (τ.symm q.1) (transitionRight q.2) = σ.symm b := by
        refine ⟨?_, ?_⟩ <;> rw [Equiv.eq_symm_apply, ← hmap, Equiv.apply_symm_apply]
        · exact hq.1
        · exact hq.2
      have hqp : (τ.symm q.1, q.2) = p := hpuniq (τ.symm q.1, q.2) hq'
      obtain ⟨hq1, hq2⟩ := Prod.ext_iff.mp hqp
      exact Prod.ext ((Equiv.symm_apply_eq τ).mp hq1) hq2

/-- Every symmetric harmonic matrix of positive order `n` is isomorphic to a symmetric harmonic
matrix whose `0`-th row and `0`-th column are both the identity on `Fin n`. -/
theorem exists_matrixIso_rowZero_id_of_isSymmetricHarmonicMatrix {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsSymmetricHarmonicMatrix M) :
    ∃ N : Matrix (Fin n) (Fin n) (Fin n),
      IsSymmetricHarmonicMatrix N ∧
      MatrixIso M N ∧
      (∀ j : Fin n, N ⟨0, hn⟩ j = j) ∧
      (∀ i : Fin n, N i ⟨0, hn⟩ = i) := by
  let z : Fin n := ⟨0, hn⟩
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective (M z) (hM.1.1 z)
  let N : Matrix (Fin n) (Fin n) (Fin n) := fun i j ↦ σ.symm (M i j)
  have hiso : MatrixIso M N := ⟨σ.symm, Equiv.refl (Fin n), fun _ _ ↦ rfl⟩
  have hN_harm : IsHarmonicMatrix N := hM.isHarmonicMatrix.of_matrixIso hiso
  have hN_symm : Nᵀ = N := by
    funext i j
    change σ.symm (M j i) = σ.symm (M i j)
    rw [hM.apply_symm i j]
  have hrow0 : ∀ j : Fin n, N z j = j := fun j ↦ σ.symm_apply_apply j
  have hcol0 : ∀ i : Fin n, N i z = i := fun i ↦ by
    have hti : Nᵀ i z = N i z := congrFun (congrFun hN_symm i) z
    exact hti.symm.trans (hrow0 i)
  exact ⟨N, ⟨hN_harm, hN_symm⟩, hiso, hrow0, hcol0⟩

/-- In any harmonic matrix of positive order `n`, the `0`-th column `i ↦ M i 0` is a bijection on
`Fin n`. -/
theorem IsHarmonicMatrix.colZero_bijective {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsHarmonicMatrix M) :
    Function.Bijective (fun i : Fin n ↦ M i ⟨0, hn⟩) := by
  classical
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun b ↦ ?_, rfl⟩
  by_contra hnot
  push Not at hnot
  have hex : ∀ i : Fin n, ∃ j : Fin (n - 1), M i (transitionRight j) = b := by
    intro i
    obtain ⟨k, hk⟩ := (hM.1 i).surjective b
    have hk0 : k.val ≠ 0 := by
      intro h0
      have hkeq : k = ⟨0, hn⟩ := Fin.ext h0
      exact hnot i (hkeq ▸ hk)
    refine ⟨⟨k.val - 1, by omega⟩, ?_⟩
    have hreq : transitionRight ⟨k.val - 1, by omega⟩ = k := Fin.ext (by simp; omega)
    rw [hreq, hk]
  let jOf : Fin n → Fin (n - 1) := fun i ↦ Classical.choose (hex i)
  have hjOf : ∀ i : Fin n, M i (transitionRight (jOf i)) = b :=
    fun i ↦ Classical.choose_spec (hex i)
  let f : Fin n → { a : Fin n // a ≠ b } := fun i ↦
    ⟨M i (transitionLeft (jOf i)), fun heq ↦
      transitionLeft_ne_transitionRight (jOf i) (hM.row_injective i (heq.trans (hjOf i).symm))⟩
  have hinj : Function.Injective f := by
    intro i₁ i₂ h
    have ha : M i₁ (transitionLeft (jOf i₁)) = M i₂ (transitionLeft (jOf i₂)) :=
      congrArg Subtype.val h
    have huniq := (hM.2 (M i₁ (transitionLeft (jOf i₁))) b (f i₁).2).unique
      (y₁ := (i₁, jOf i₁)) (y₂ := (i₂, jOf i₂)) ⟨rfl, hjOf i₁⟩ ⟨ha.symm, hjOf i₂⟩
    exact congrArg Prod.fst huniq
  have hcard_ne : Fintype.card { a : Fin n // a ≠ b } = n - 1 := by
    have heq : Fintype.card { a : Fin n // a = b } = 1 := by
      refine (Fintype.card_congr ?_).trans Fintype.card_unit
      exact
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ ⟨b, rfl⟩
          left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext hx.symm
          right_inv := fun _ ↦ rfl }
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    exact congrArg (n - ·) heq
  have hle := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, hcard_ne] at hle
  omega

/-- Every harmonic matrix of positive order `n` is isomorphic to a harmonic matrix whose `0`-th
row and `0`-th column are both the identity on `Fin n`. -/
theorem exists_matrixIso_rowZero_colZero_id_of_isHarmonicMatrix {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsHarmonicMatrix M) :
    ∃ N : Matrix (Fin n) (Fin n) (Fin n),
      IsHarmonicMatrix N ∧
      MatrixIso M N ∧
      (∀ j : Fin n, N ⟨0, hn⟩ j = j) ∧
      (∀ i : Fin n, N i ⟨0, hn⟩ = i) := by
  let z : Fin n := ⟨0, hn⟩
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective (M z) (hM.1 z)
  let M₁ : Matrix (Fin n) (Fin n) (Fin n) := fun i j ↦ σ.symm (M i j)
  have hiso₁ : MatrixIso M M₁ := ⟨σ.symm, Equiv.refl (Fin n), fun _ _ ↦ rfl⟩
  have hM₁ : IsHarmonicMatrix M₁ := hM.of_matrixIso hiso₁
  have hM₁_row0 : ∀ j : Fin n, M₁ z j = j := fun j ↦ σ.symm_apply_apply j
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective (fun i ↦ M₁ i z) (hM₁.colZero_bijective hn)
  have hτz : τ z = z := hM₁_row0 z
  have hτsymmz : τ.symm z = z := (Equiv.symm_apply_eq τ).mpr hτz.symm
  let N : Matrix (Fin n) (Fin n) (Fin n) := fun i j ↦ M₁ (τ.symm i) j
  have hiso₂ : MatrixIso M₁ N := ⟨Equiv.refl (Fin n), τ, fun i j ↦ by simp [N]⟩
  have hN : IsHarmonicMatrix N := hM₁.of_matrixIso hiso₂
  have hN_row0 : ∀ j : Fin n, N z j = j := fun j ↦ by
    change M₁ (τ.symm z) j = j
    rw [hτsymmz, hM₁_row0 j]
  have hN_col0 : ∀ i : Fin n, N i z = i := fun i ↦ by
    change M₁ (τ.symm i) z = i
    exact τ.apply_symm_apply i
  exact ⟨N, hN, hiso₁.trans hiso₂, hN_row0, hN_col0⟩

end Isomorphism

/-! ### Small-order harmonic matrices and order-3 nonexistence -/

section Examples

/-- The canonical dihedral harmonic matrix of order `4` (`0`-indexed). -/
def harmonicFour : Matrix (Fin 4) (Fin 4) (Fin 4) :=
  ![![0, 1, 2, 3], ![1, 3, 0, 2], ![2, 0, 3, 1], ![3, 2, 1, 0]]

/-- An alternative harmonic matrix of order `4` (`0`-indexed) isomorphic to `harmonicFour`. -/
def harmonicFourAlt : Matrix (Fin 4) (Fin 4) (Fin 4) :=
  ![![0, 2, 3, 1], ![2, 1, 0, 3], ![3, 0, 1, 2], ![1, 3, 2, 0]]

/-- The canonical dihedral harmonic matrix of order `6` (`0`-indexed). -/
def harmonicSix : Matrix (Fin 6) (Fin 6) (Fin 6) :=
  ![![0, 1, 2, 3, 4, 5],
    ![1, 3, 0, 5, 2, 4],
    ![2, 0, 4, 1, 5, 3],
    ![3, 5, 1, 4, 0, 2],
    ![4, 2, 5, 0, 3, 1],
    ![5, 4, 3, 2, 1, 0]]

/-- Finite-cardinality criterion for `IsHarmonicMatrix`: a matrix whose rows are injective
and whose consecutive horizontal transitions are injective is harmonic. -/
theorem isHarmonicMatrix_of_decidable {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (Fin n))
    (hinj_row : ∀ i x y : Fin n, M i x = M i y → x = y)
    (hinj_trans : ∀ p q : Fin n × Fin (n - 1),
      M p.1 (transitionLeft p.2) = M q.1 (transitionLeft q.2) →
      M p.1 (transitionRight p.2) = M q.1 (transitionRight q.2) → p = q) :
    IsHarmonicMatrix M := by
  have hrow : ∀ i : Fin n, Function.Bijective (M i) :=
    fun i ↦ (Fintype.bijective_iff_injective_and_card (M i)).mpr
      ⟨fun x y h ↦ hinj_row i x y h, rfl⟩
  refine (isHarmonicMatrix_iff_injective_transition M hrow).mpr fun p q hpq ↦ ?_
  exact hinj_trans p q
    (congrArg Prod.fst (Subtype.ext_iff.mp hpq))
    (congrArg Prod.snd (Subtype.ext_iff.mp hpq))

/-- Directed transition edge set of row `i` in an `n × n` matrix `M`. -/
def rowEdgeFinset {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n)) (i : Fin n) :
    Finset (Fin n × Fin n) :=
  Finset.univ.image fun j : Fin (n - 1) ↦ (M i (transitionLeft j), M i (transitionRight j))

/-- In a harmonic matrix `M`, distinct rows have disjoint directed transition edge sets. -/
theorem pairwiseDisjoint_rowEdgeFinset {n : ℕ} {M : Matrix (Fin n) (Fin n) (Fin n)}
    (hM : IsHarmonicMatrix M) :
    Pairwise fun i₁ i₂ : Fin n ↦ Disjoint (rowEdgeFinset M i₁) (rowEdgeFinset M i₂) := by
  intro i₁ i₂ hne
  rw [Finset.disjoint_left]
  intro ⟨a, b⟩ h1 h2
  simp only [rowEdgeFinset, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
  obtain ⟨j₁, hj₁⟩ := h1
  obtain ⟨j₂, hj₂⟩ := h2
  rw [Prod.mk.injEq] at hj₁ hj₂
  have hab : a ≠ b := by
    rw [← hj₁.1, ← hj₁.2]
    exact fun h ↦ transitionLeft_ne_transitionRight j₁ (hM.row_injective i₁ h)
  have huniq := (hM.2 a b hab).unique (y₁ := (i₁, j₁)) (y₂ := (i₂, j₂)) hj₁ hj₂
  exact hne (congrArg Prod.fst huniq)

/-- In a harmonic matrix `M`, the union of the `n` row transition edge sets covers every ordered
pair `(a, b)` of distinct elements of `Fin n`. -/
theorem biUnion_rowEdgeFinset {n : ℕ} {M : Matrix (Fin n) (Fin n) (Fin n)}
    (hM : IsHarmonicMatrix M) :
    Finset.univ.biUnion (rowEdgeFinset M) =
      Finset.univ.filter (fun ab : Fin n × Fin n ↦ ab.1 ≠ ab.2) := by
  ext ⟨a, b⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, rowEdgeFinset, Finset.mem_image,
    true_and, Finset.mem_filter]
  constructor
  · rintro ⟨i, j, hj⟩
    rw [Prod.mk.injEq] at hj
    rw [← hj.1, ← hj.2]
    exact fun h ↦ transitionLeft_ne_transitionRight j (hM.row_injective i h)
  · intro hab
    obtain ⟨⟨i, j⟩, hij, _⟩ := hM.2 a b hab
    exact ⟨i, j, Prod.ext hij.1 hij.2⟩

/-- `harmonicFour` is a dihedral harmonic matrix. -/
theorem isDihedralHarmonicMatrix_harmonicFour : IsDihedralHarmonicMatrix harmonicFour := by
  refine ⟨isHarmonicMatrix_of_decidable harmonicFour (by decide) (by decide), ?_, ?_, ?_⟩
  · funext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl

/-- `harmonicFour` is a harmonic matrix. -/
theorem isHarmonicMatrix_harmonicFour : IsHarmonicMatrix harmonicFour :=
  isDihedralHarmonicMatrix_harmonicFour.isHarmonicMatrix

/-- `harmonicFour` and `harmonicFourAlt` are isomorphic via the symbol relabeling
`0 ↦ 0, 1 ↦ 2, 2 ↦ 3, 3 ↦ 1` and the identity row permutation. -/
theorem matrixIso_harmonicFour_harmonicFourAlt : MatrixIso harmonicFour harmonicFourAlt := by
  let f : Fin 4 → Fin 4 := ![0, 2, 3, 1]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun x y h ↦ by revert x y h; decide, rfl⟩
  refine ⟨Equiv.ofBijective f hbij, Equiv.refl (Fin 4), fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> rfl

/-- `harmonicFourAlt` is a harmonic matrix. -/
theorem isHarmonicMatrix_harmonicFourAlt : IsHarmonicMatrix harmonicFourAlt :=
  isHarmonicMatrix_harmonicFour.of_matrixIso matrixIso_harmonicFour_harmonicFourAlt

/-- `harmonicSix` is a dihedral harmonic matrix. -/
theorem isDihedralHarmonicMatrix_harmonicSix : IsDihedralHarmonicMatrix harmonicSix := by
  refine ⟨isHarmonicMatrix_of_decidable harmonicSix (by decide) (by decide), ?_, ?_, ?_⟩
  · funext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl

/-- `harmonicSix` is a harmonic matrix. -/
theorem isHarmonicMatrix_harmonicSix : IsHarmonicMatrix harmonicSix :=
  isDihedralHarmonicMatrix_harmonicSix.isHarmonicMatrix

private lemma no_normalized_three :
    ¬ ∃ r₁ r₂ : Fin 3 → Fin 3,
      Function.Injective r₁ ∧
      Function.Injective r₂ ∧
      ∀ p q : Fin 3 × Fin 2,
        (![fun j : Fin 3 ↦ j, r₁, r₂] p.1 (transitionLeft p.2) =
          ![fun j : Fin 3 ↦ j, r₁, r₂] q.1 (transitionLeft q.2) →
         ![fun j : Fin 3 ↦ j, r₁, r₂] p.1 (transitionRight p.2) =
          ![fun j : Fin 3 ↦ j, r₁, r₂] q.1 (transitionRight q.2) → p = q) := by
  decide

/-- There does not exist any harmonic matrix of order `3`. -/
theorem not_exists_isHarmonicMatrix_three :
    ¬ ∃ M : Matrix (Fin 3) (Fin 3) (Fin 3), IsHarmonicMatrix M := by
  rintro ⟨M, hM⟩
  let e : Equiv.Perm (Fin 3) := Equiv.ofBijective (M 0) (hM.1 0)
  let N : Matrix (Fin 3) (Fin 3) (Fin 3) := fun i j ↦ e.symm (M i j)
  have hN : IsHarmonicMatrix N :=
    hM.of_matrixIso ⟨e.symm, Equiv.refl (Fin 3), fun _ _ ↦ rfl⟩
  have hN0 : N 0 = fun j ↦ j := funext fun j ↦ e.symm_apply_apply j
  have hNeq : N = ![fun j : Fin 3 ↦ j, N 1, N 2] := by
    funext i j
    fin_cases i
    · exact congrFun hN0 j
    · rfl
    · rfl
  have hbij := (isHarmonicMatrix_iff_bijective_transition N hN.1).mp hN
  refine no_normalized_three ⟨N 1, N 2, hN.row_injective 1, hN.row_injective 2, fun p q h1 h2 ↦ ?_⟩
  apply hbij.injective
  refine Subtype.ext (Prod.ext ?_ ?_)
  · rw [transitionPair_fst, transitionPair_fst, hNeq]
    exact h1
  · rw [transitionPair_snd, transitionPair_snd, hNeq]
    exact h2

end Examples

end Papers.arxiv_2506_16414
