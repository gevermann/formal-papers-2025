module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang, "Spectral and Nilpotent
   Matrix Orderings: Comparison and Applications in Dynamic Systems", arXiv:2510.08579 (v1),
   https://arxiv.org/abs/2510.08579v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
public import TauCeti.LinearAlgebra.End.JordanChain.Partition

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Spectral and Nilpotent Ordering Foundations

This module develops the foundational definitions and order-theoretic infrastructure for the
Spectral and Nilpotent Ordering (SNO) of complex square matrices:

1. **Complex lexicographic order** (`lexLe`, `lexLt`): total linear order on `ℂ` comparing real
   parts first and imaginary parts on ties, together with additive preservation (`lexLe_add`),
   strict additive preservation, finite sums, negation, subtraction, and positive real scaling.
2. **Sorted and distinct eigenvalues** (`sortedEigenvalueList`, `sortedEigenvalues`,
   `distinctEigenvalues`): canonical descending `lexLe`-sorted eigenvalue lists and `Fin n`-indexed
   vectors extracted from `A.charpoly.roots` over `ℂ`, trace and determinant identities, similarity
   invariance, spectral abscissa identification at index `0`, uniqueness of descending eigenvalue
   enumerations, diagonal matrix specialization, and multiplicity block-expansion.
3. **Weak majorization and spectral ordering** (`WeakMajorizes`, `StrictWeakMajorizes`,
   `SpectralWeakLe`, `SpectralWeakLt`): partial-sum weak majorization on `Fin n → ℂ` under
   `lexLe`, strict weak majorization equivalences, preorder/partial-order properties, and
   spectral-abscissa monotonicity.
4. **Partition dominance order and matrix Jordan partitions** (`partitionSortedParts`,
   `partitionPartialSum`, `PartitionDominanceLe`, `PartitionDominanceLt`,
   `eigenJordanPartition`): dominance order on integer partitions via partial sums, equivalence
   with `Nat.Partition.Dominates` and `Nat.Partition.StrictlyDominates` on equal-sum partitions,
   and canonical Jordan block size partitions of `A : Matrix (Fin n) (Fin n) ℂ` at each scalar `μ`
   with kernel-dimension, rank, geometric-multiplicity, and Jordan-normal-form characterizations.
5. **Nilpotent orderings and SNO** (`jordanPartitionAt`, `NilpotentOrderLiteral`,
   `NilpotentLexLe`, `NilpotentLt`, `SNOLiteralLe`, `SNOLe`, `SNOLt`): comparison of Jordan
   block partitions across descending distinct eigenvalues, strict partial order structure of
   `NilpotentLt` and `SNOLt`, and preorder structure of `NilpotentLexLe` and `SNOLe` (similarity
   antisymmetry is proved in `Papers.arxiv_2510_08579.SNOSimilarity`).

## Main declarations

* `Papers.arxiv_2510_08579.lexLe`, `Papers.arxiv_2510_08579.lexLt`,
  `Papers.arxiv_2510_08579.lexLe_add`, `Papers.arxiv_2510_08579.lexLe_sum`.
* `Papers.arxiv_2510_08579.sortedEigenvalueList`,
  `Papers.arxiv_2510_08579.sortedEigenvalues`,
  `Papers.arxiv_2510_08579.distinctEigenvalues`,
  `Papers.arxiv_2510_08579.flatMap_replicate_rootMultiplicity_eq_sortedEigenvalueList`.
* `Papers.arxiv_2510_08579.WeakMajorizes`,
  `Papers.arxiv_2510_08579.StrictWeakMajorizes`,
  `Papers.arxiv_2510_08579.SpectralWeakLe`,
  `Papers.arxiv_2510_08579.SpectralWeakLt`.
* `Papers.arxiv_2510_08579.partitionSortedParts`,
  `Papers.arxiv_2510_08579.partitionPartialSum`,
  `Papers.arxiv_2510_08579.PartitionDominanceLe`,
  `Papers.arxiv_2510_08579.PartitionDominanceLt`,
  `Papers.arxiv_2510_08579.eigenJordanPartition`,
  `Papers.arxiv_2510_08579.sum_map_min_eigenJordanPartition`,
  `Papers.arxiv_2510_08579.card_eigenJordanPartition_parts_eq_geomMult`.
* `Papers.arxiv_2510_08579.jordanPartitionAt`,
  `Papers.arxiv_2510_08579.NilpotentOrderLiteral`,
  `Papers.arxiv_2510_08579.NilpotentLexLe`,
  `Papers.arxiv_2510_08579.NilpotentLt`,
  `Papers.arxiv_2510_08579.SNOLiteralLe`,
  `Papers.arxiv_2510_08579.SNOLe`,
  `Papers.arxiv_2510_08579.SNOLt`.

## Source correspondence

Corresponds to `OperatorCompare_SNO_v3.tex`:
* Section `\label{sec:Review Spectral and Nilpotent Ordering}`:
  * `\label{eq1: dom ordering}`: `partitionSortedParts`, `partitionPartialSum`,
    `PartitionDominanceLe`, `PartitionDominanceLt`, `partitionDominanceLe_iff_dominates`,
    `partitionDominanceLt_iff_strictlyDominates`.
  * `\label{eq: matrices setup}`: `eigenJordanPartition`,
    `eigenJordanPartition_parts_of_isSimilar_jordanNormalMatrix`,
    `card_eigenJordanPartition_parts_eq_geomMult`, `sum_map_min_eigenJordanPartition`.
  * `\label{def: SNO}`:
    `sortedEigenvalueList`, `sortedEigenvalues`, `distinctEigenvalues`,
    `flatMap_replicate_rootMultiplicity_eq_sortedEigenvalueList`, `WeakMajorizes`,
    `StrictWeakMajorizes`, `SpectralWeakLe`, `SpectralWeakLt`, `jordanPartitionAt`,
    `NilpotentOrderLiteral`, `NilpotentLexLe`, `NilpotentLt`, `SNOLiteralLe`, `SNOLe`, `SNOLt`.
* Section `\label{sec:Spctral Ordering via Generalized Gershgorin Theorem}`:
  * `\label{lma:sum keep lex order}`: `lexLe_add`.

## Formalization Notes

* Following `\label{eq1: dom ordering}`, prose states that strict dominance `p ⊲ q` between
  partitions of `m` and `n` requires strict inequality of all partial sums for every `j ≥ 1`. When
  `m = n` (the equal-multiplicity case used in `\label{def: SNO}`), partial sums agree for
  `j ≥ max m 1` (`not_forall_partitionPartialSum_lt_of_eq_sum`), so strict dominance is formalized
  in standard mathematical convention as `PartitionDominanceLe p q ∧ p.parts ≠ q.parts`
  (`PartitionDominanceLt`, equivalent to `q.StrictlyDominates p`).
* In `\label{def: SNO}`, the literal existential clause defining `≼_N` requires `m_k(X₁) ⊴ m_k(X₂)`
  at some index `k` with equality before `k`, which allows `m_k(X₁) = m_k(X₂)` while later
  eigenvalue partitions disagree (`not_nilpotentOrderLiteral_antisymm_isSimilar` in
  `Papers.arxiv_2510_08579.SNOSimilarity`), and `\label{eq3: def: SNO}` writes non-strict `≼_w`
  rather than `≺_w` before the equal-spectrum tie-breaker `\label{eq4: def: SNO}`
  (`not_snoLiteralLe_antisymm_isSimilar`). Both the literal relation (`NilpotentOrderLiteral`,
  `SNOLiteralLe`, used in the rank-certificate equivalence) and the transitive lexicographic
  preorder (`NilpotentLexLe`, `SNOLe`, reflexive closure of `NilpotentLt` and `SNOLt`) are
  provided.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2510_08579

/-! ### 1. Complex lexicographic order and additive preservation -/

/-- Non-strict lexicographic order on `ℂ`: `z ≤_lex w` holds when `z.re < w.re`, or `z.re = w.re`
and `z.im ≤ w.im`. -/
def lexLe (z w : ℂ) : Prop :=
  z.re < w.re ∨ (z.re = w.re ∧ z.im ≤ w.im)

/-- Strict lexicographic order on `ℂ`: `z <_lex w` holds when `z.re < w.re`, or `z.re = w.re` and
`z.im < w.im`. -/
def lexLt (z w : ℂ) : Prop :=
  z.re < w.re ∨ (z.re = w.re ∧ z.im < w.im)

/-- Definitional expansion of `lexLe`. -/
theorem lexLe_def (z w : ℂ) :
    lexLe z w = (z.re < w.re ∨ (z.re = w.re ∧ z.im ≤ w.im)) := by
  rfl

/-- Definitional expansion of `lexLt`. -/
theorem lexLt_def (z w : ℂ) :
    lexLt z w = (z.re < w.re ∨ (z.re = w.re ∧ z.im < w.im)) := by
  rfl

/-- Characterization of `lexLe` in terms of real and imaginary parts. -/
@[grind =]
theorem lexLe_iff {z w : ℂ} :
    lexLe z w ↔ z.re < w.re ∨ (z.re = w.re ∧ z.im ≤ w.im) :=
  Iff.rfl

/-- Characterization of `lexLt` in terms of real and imaginary parts. -/
@[grind =]
theorem lexLt_iff {z w : ℂ} :
    lexLt z w ↔ z.re < w.re ∨ (z.re = w.re ∧ z.im < w.im) :=
  Iff.rfl

/-- Strict lexicographic inequality is equivalent to non-strict inequality and inequality. -/
theorem lexLt_iff_lexLe_and_ne {z w : ℂ} :
    lexLt z w ↔ lexLe z w ∧ z ≠ w := by
  simp only [lexLt_iff, lexLe_iff, ne_eq, Complex.ext_iff]
  constructor
  · rintro (hre | ⟨hre, him⟩)
    · exact ⟨Or.inl hre, fun h ↦ hre.ne h.1⟩
    · exact ⟨Or.inr ⟨hre, him.le⟩, fun h ↦ him.ne h.2⟩
  · rintro ⟨hre | ⟨hre, him⟩, hne⟩
    · exact Or.inl hre
    · exact Or.inr ⟨hre, lt_of_le_of_ne him fun him_eq ↦ hne ⟨hre, him_eq⟩⟩

/-- Non-strict lexicographic inequality is equivalent to strict inequality or equality. -/
theorem lexLe_iff_lexLt_or_eq {z w : ℂ} :
    lexLe z w ↔ lexLt z w ∨ z = w := by
  simp only [lexLe_iff, lexLt_iff, Complex.ext_iff]
  constructor
  · rintro (hre | ⟨hre, him⟩)
    · exact Or.inl (Or.inl hre)
    · rcases lt_or_eq_of_le him with him_lt | him_eq
      · exact Or.inl (Or.inr ⟨hre, him_lt⟩)
      · exact Or.inr ⟨hre, him_eq⟩
  · rintro ((hre | ⟨hre, him⟩) | ⟨hre, him⟩)
    · exact Or.inl hre
    · exact Or.inr ⟨hre, him.le⟩
    · exact Or.inr ⟨hre, him.le⟩

/-- Reflexivity of `lexLe`. -/
@[simp]
theorem lexLe_refl (z : ℂ) : lexLe z z :=
  Or.inr ⟨rfl, le_rfl⟩

/-- Transitivity of `lexLe`. -/
theorem lexLe_trans {x y z : ℂ} (hxy : lexLe x y) (hyz : lexLe y z) : lexLe x z := by
  rcases hxy with hxy | ⟨hxre, hxim⟩ <;> rcases hyz with hyz | ⟨hyre, hyim⟩
  · exact Or.inl (hxy.trans hyz)
  · exact Or.inl (hyre ▸ hxy)
  · exact Or.inl (hxre.symm ▸ hyz)
  · exact Or.inr ⟨hxre.trans hyre, hxim.trans hyim⟩

/-- Antisymmetry of `lexLe`. -/
theorem lexLe_antisymm {z w : ℂ} (hzw : lexLe z w) (hwz : lexLe w z) : z = w := by
  rcases hzw with hzw | ⟨hre, him₁⟩ <;> rcases hwz with hwz | ⟨hre₂, him₂⟩
  · exact absurd (hzw.trans hwz) (lt_irrefl _)
  · exact absurd (hre₂ ▸ hzw) (lt_irrefl _)
  · exact absurd (hre ▸ hwz) (lt_irrefl _)
  · exact Complex.ext hre (le_antisymm him₁ him₂)

/-- Totality of `lexLe`. -/
theorem lexLe_total (z w : ℂ) : lexLe z w ∨ lexLe w z := by
  rcases lt_trichotomy z.re w.re with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_total z.im w.im with him | him
    · exact Or.inl (Or.inr ⟨heq, him⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, him⟩)
  · exact Or.inr (Or.inl hgt)

/-- Irreflexivity of `lexLt`. -/
@[simp]
theorem lexLt_irrefl (z : ℂ) : ¬ lexLt z z := by
  simp [lexLt_iff]

/-- Mixed strict/non-strict transitivity for `lexLt` followed by `lexLe`. -/
theorem lexLt_of_lexLt_of_lexLe {x y z : ℂ} (hxy : lexLt x y) (hyz : lexLe y z) :
    lexLt x z := by
  rcases hxy with hxy | ⟨hxre, hxim⟩ <;> rcases hyz with hyz | ⟨hyre, hyim⟩
  · exact Or.inl (hxy.trans hyz)
  · exact Or.inl (hyre ▸ hxy)
  · exact Or.inl (hxre.symm ▸ hyz)
  · exact Or.inr ⟨hxre.trans hyre, hxim.trans_le hyim⟩

/-- Mixed non-strict/strict transitivity for `lexLe` followed by `lexLt`. -/
theorem lexLt_of_lexLe_of_lexLt {x y z : ℂ} (hxy : lexLe x y) (hyz : lexLt y z) :
    lexLt x z := by
  rcases hxy with hxy | ⟨hxre, hxim⟩ <;> rcases hyz with hyz | ⟨hyre, hyim⟩
  · exact Or.inl (hxy.trans hyz)
  · exact Or.inl (hyre ▸ hxy)
  · exact Or.inl (hxre.symm ▸ hyz)
  · exact Or.inr ⟨hxre.trans hyre, hxim.trans_lt hyim⟩

/-- Transitivity of `lexLt`. -/
theorem lexLt_trans {x y z : ℂ} (hxy : lexLt x y) (hyz : lexLt y z) : lexLt x z :=
  lexLt_of_lexLt_of_lexLe hxy (lexLe_iff_lexLt_or_eq.mpr (Or.inl hyz))

/-- Asymmetry of `lexLt`. -/
theorem lexLt_asymm {z w : ℂ} (h : lexLt z w) : ¬ lexLt w z :=
  fun hwz ↦ lexLt_irrefl z (lexLt_trans h hwz)

/-- Negation of `lexLe` flips to `lexLt`. -/
theorem not_lexLe_iff {z w : ℂ} : ¬ lexLe z w ↔ lexLt w z := by
  constructor
  · intro h
    rcases lexLe_total z w with hzw | hwz
    · exact absurd hzw h
    · rcases lexLe_iff_lexLt_or_eq.mp hwz with hlt | rfl
      · exact hlt
      · exact absurd (lexLe_refl w) h
  · intro hwz hzw
    exact lexLt_irrefl w (lexLt_of_lexLt_of_lexLe hwz hzw)

/-- Negation of `lexLt` flips to `lexLe`. -/
theorem not_lexLt_iff {z w : ℂ} : ¬ lexLt z w ↔ lexLe w z := by
  rw [← not_lexLe_iff, not_not]

/-- `lexLe z w` implies `z.re ≤ w.re`. -/
theorem re_le_of_lexLe {z w : ℂ} (h : lexLe z w) : z.re ≤ w.re := by
  rcases h with hre | ⟨hre, _⟩
  · exact hre.le
  · exact hre.le

/-- Strict inequality of real parts implies `lexLt`. -/
theorem lexLt_of_re_lt {z w : ℂ} (h : z.re < w.re) : lexLt z w :=
  Or.inl h

/-- Strict inequality of real parts implies `lexLe`. -/
theorem lexLe_of_re_lt {z w : ℂ} (h : z.re < w.re) : lexLe z w :=
  Or.inl h

/-- `lexLe` on embedded real numbers agrees with the usual order on `ℝ`. -/
@[simp]
theorem lexLe_ofReal_iff {x y : ℝ} : lexLe (x : ℂ) (y : ℂ) ↔ x ≤ y := by
  simp [lexLe_iff, le_iff_lt_or_eq]

/-- `lexLt` on embedded real numbers agrees with the strict order on `ℝ`. -/
@[simp]
theorem lexLt_ofReal_iff {x y : ℝ} : lexLt (x : ℂ) (y : ℂ) ↔ x < y := by
  simp [lexLt_iff]

/-- Characterization of `lexLe 0 z` (lexicographically nonnegative complex numbers). -/
@[simp]
theorem lexLe_zero_iff {z : ℂ} :
    lexLe 0 z ↔ 0 < z.re ∨ (z.re = 0 ∧ 0 ≤ z.im) := by
  simp [lexLe_iff, eq_comm]

/-- **Additive preservation of the complex lexicographic order.** If `a₁ ≤_lex b₁` and
`a₂ ≤_lex b₂`, then `a₁ + a₂ ≤_lex b₁ + b₂`. -/
theorem lexLe_add {a₁ b₁ a₂ b₂ : ℂ} (h₁ : lexLe a₁ b₁) (h₂ : lexLe a₂ b₂) :
    lexLe (a₁ + a₂) (b₁ + b₂) := by
  rcases h₁ with hre₁ | ⟨hre₁, him₁⟩ <;> rcases h₂ with hre₂ | ⟨hre₂, him₂⟩
  · exact Or.inl (by simp only [Complex.add_re]; linarith)
  · exact Or.inl (by simp only [Complex.add_re]; linarith)
  · exact Or.inl (by simp only [Complex.add_re]; linarith)
  · exact Or.inr ⟨by simp only [Complex.add_re, hre₁, hre₂],
      by simp only [Complex.add_im]; linarith⟩

/-- Addition of a `lexLt` pair and a `lexLe` pair yields `lexLt`. -/
theorem lexLt_add_of_lexLt_of_lexLe {a₁ b₁ a₂ b₂ : ℂ}
    (h₁ : lexLt a₁ b₁) (h₂ : lexLe a₂ b₂) :
    lexLt (a₁ + a₂) (b₁ + b₂) := by
  rcases h₁ with hre₁ | ⟨hre₁, him₁⟩ <;> rcases h₂ with hre₂ | ⟨hre₂, him₂⟩
  · exact Or.inl (by simp only [Complex.add_re]; linarith)
  · exact Or.inl (by simp only [Complex.add_re]; linarith)
  · exact Or.inl (by simp only [Complex.add_re]; linarith)
  · exact Or.inr ⟨by simp only [Complex.add_re, hre₁, hre₂],
      by simp only [Complex.add_im]; linarith⟩

/-- Addition of a `lexLe` pair and a `lexLt` pair yields `lexLt`. -/
theorem lexLt_add_of_lexLe_of_lexLt {a₁ b₁ a₂ b₂ : ℂ}
    (h₁ : lexLe a₁ b₁) (h₂ : lexLt a₂ b₂) :
    lexLt (a₁ + a₂) (b₁ + b₂) := by
  rw [add_comm a₁ a₂, add_comm b₁ b₂]
  exact lexLt_add_of_lexLt_of_lexLe h₂ h₁

/-- Addition of two `lexLt` pairs yields `lexLt`. -/
theorem lexLt_add {a₁ b₁ a₂ b₂ : ℂ} (h₁ : lexLt a₁ b₁) (h₂ : lexLt a₂ b₂) :
    lexLt (a₁ + a₂) (b₁ + b₂) :=
  lexLt_add_of_lexLt_of_lexLe h₁ (lexLe_iff_lexLt_or_eq.mpr (Or.inl h₂))

/-- Finite sums preserve `lexLe` pointwise. -/
theorem lexLe_sum {ι : Type*} (s : Finset ι) {f g : ι → ℂ}
    (h : ∀ i ∈ s, lexLe (f i) (g i)) :
    lexLe (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact lexLe_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Negation reverses `lexLe`. -/
@[simp]
theorem lexLe_neg_iff {z w : ℂ} : lexLe (-z) (-w) ↔ lexLe w z := by
  simp only [lexLe_iff, Complex.neg_re, Complex.neg_im, neg_lt_neg_iff, neg_inj, neg_le_neg_iff]
  exact or_congr Iff.rfl (and_congr eq_comm Iff.rfl)

/-- Subtraction translation equivalence for `lexLe`. -/
theorem lexLe_sub_iff_add_lexLe {x y z : ℂ} : lexLe (x - y) z ↔ lexLe x (z + y) := by
  constructor
  · intro h
    have h' := lexLe_add h (lexLe_refl y)
    simpa [sub_add_cancel] using h'
  · intro h
    have h' := lexLe_add h (lexLe_refl (-y))
    simpa [sub_eq_add_neg, add_assoc] using h'

/-- Scaling by a positive real number preserves `lexLe`. -/
theorem lexLe_smul_pos {c : ℝ} (hc : 0 < c) {z w : ℂ} :
    lexLe (c • z) (c • w) ↔ lexLe z w := by
  simp only [lexLe_iff, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.mul_im, add_zero]
  rw [mul_lt_mul_iff_right₀ hc, mul_right_inj' hc.ne', mul_le_mul_iff_right₀ hc]

/-- Descending lexicographic relation `z ≥_lex w` (`lexLe w z`), used for sorting complex
multisets and finite sets in non-increasing lexicographic order. -/
abbrev lexGe (z w : ℂ) : Prop := lexLe w z

instance instIsTransLexGe : IsTrans ℂ lexGe where
  trans _ _ _ hxy hyz := lexLe_trans hyz hxy

instance instAntisymmLexGe : Std.Antisymm lexGe where
  antisymm _ _ hxy hyx := lexLe_antisymm hyx hxy

instance instTotalLexGe : Std.Total lexGe where
  total z w := lexLe_total w z

/-- Noncomputable decidability witness for `lexGe`, passed explicitly to `Multiset.sort` without
exposing a global instance on `ℂ`. -/
@[instance_reducible]
noncomputable def decRelLexGe : DecidableRel lexGe :=
  Classical.decRel lexGe

/-! ### 2. Sorted and distinct eigenvalues of complex matrices -/

/-- The list of eigenvalues of `A : Matrix (Fin n) (Fin n) ℂ` counted with algebraic multiplicity
and sorted in non-increasing lexicographic order (`lexGe`). -/
noncomputable def sortedEigenvalueList {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : List ℂ :=
  @Multiset.sort ℂ A.charpoly.roots lexGe decRelLexGe
    instIsTransLexGe instAntisymmLexGe instTotalLexGe

/-- Definitional expansion of `sortedEigenvalueList`. -/
theorem sortedEigenvalueList_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    sortedEigenvalueList A =
      @Multiset.sort ℂ A.charpoly.roots lexGe decRelLexGe
        instIsTransLexGe instAntisymmLexGe instTotalLexGe := by
  rfl

/-- `sortedEigenvalueList A` has length `n`. -/
@[simp]
theorem length_sortedEigenvalueList {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (sortedEigenvalueList A).length = n := by
  rw [sortedEigenvalueList, Multiset.length_sort,
    ← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits A.charpoly),
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- `sortedEigenvalueList A` is pairwise `lexGe`-ordered (non-increasing in `lexLe`). -/
theorem pairwise_lexGe_sortedEigenvalueList {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (sortedEigenvalueList A).Pairwise lexGe :=
  @Multiset.pairwise_sort ℂ A.charpoly.roots lexGe decRelLexGe
    instIsTransLexGe instAntisymmLexGe instTotalLexGe

/-- As a multiset, `sortedEigenvalueList A` equals `A.charpoly.roots`. -/
@[simp]
theorem coe_sortedEigenvalueList {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (sortedEigenvalueList A : Multiset ℂ) = A.charpoly.roots :=
  @Multiset.sort_eq ℂ A.charpoly.roots lexGe decRelLexGe
    instIsTransLexGe instAntisymmLexGe instTotalLexGe

/-- Similar complex matrices have identical `sortedEigenvalueList`. -/
theorem sortedEigenvalueList_eq_of_isSimilar {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : Matrix.IsSimilar A B) :
    sortedEigenvalueList A = sortedEigenvalueList B := by
  rw [sortedEigenvalueList, h.charpoly_eq]
  rfl

/-- The `i`-th eigenvalue (`i : Fin n`) of `A : Matrix (Fin n) (Fin n) ℂ` in descending
lexicographic order. -/
noncomputable def sortedEigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : ℂ :=
  (sortedEigenvalueList A)[i.1]'(by rw [length_sortedEigenvalueList]; exact i.2)

/-- Definitional expansion of `sortedEigenvalues`. -/
theorem sortedEigenvalues_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    sortedEigenvalues A =
      fun i : Fin n ↦
        (sortedEigenvalueList A)[i.1]'(by rw [length_sortedEigenvalueList]; exact i.2) := by
  rfl

/-- Evaluation of `sortedEigenvalues A` at index `i : Fin n`. -/
@[simp, grind =]
theorem sortedEigenvalues_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    sortedEigenvalues A i =
      (sortedEigenvalueList A)[i.1]'(by rw [length_sortedEigenvalueList]; exact i.2) := by
  rfl

/-- Complex matrices with identical characteristic polynomials have identical
`sortedEigenvalues`. -/
theorem sortedEigenvalues_eq_of_charpoly_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : A.charpoly = B.charpoly) :
    sortedEigenvalues A = sortedEigenvalues B := by
  ext i
  simp [sortedEigenvalueList_def, h]

/-- `sortedEigenvalues A` is non-increasing in `lexLe`: if `i ≤ j`, then
`sortedEigenvalues A j ≤_lex sortedEigenvalues A i`. -/
theorem sortedEigenvalues_antitone {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {i j : Fin n}
    (hij : i ≤ j) :
    lexLe (sortedEigenvalues A j) (sortedEigenvalues A i) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact lexLe_refl _
  · exact (pairwise_lexGe_sortedEigenvalueList A).rel_get_of_lt hlt

/-- Every `sortedEigenvalues A i` is a root of `A.charpoly`. -/
theorem sortedEigenvalues_mem_roots {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    sortedEigenvalues A i ∈ A.charpoly.roots := by
  rw [← coe_sortedEigenvalueList]
  exact Multiset.mem_coe.mpr (List.getElem_mem _)

/-- Every `sortedEigenvalues A i` lies in `spectrum ℂ A`. -/
theorem sortedEigenvalues_mem_spectrum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    sortedEigenvalues A i ∈ spectrum ℂ A := by
  rw [Matrix.mem_spectrum_iff_charpoly_eval_eq_zero]
  exact Polynomial.IsRoot.eq_zero
    (Polynomial.isRoot_of_mem_roots (sortedEigenvalues_mem_roots A i))

/-- The multiset mapped from `sortedEigenvalues A` equals `A.charpoly.roots`. -/
theorem map_sortedEigenvalues_eq_roots {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Finset.univ.val.map (sortedEigenvalues A) = A.charpoly.roots := by
  rw [← coe_sortedEigenvalueList]
  have hlen : (sortedEigenvalueList A).length = n := length_sortedEigenvalueList A
  have hofFn : (List.ofFn (sortedEigenvalues A) : Multiset ℂ) =
      (sortedEigenvalueList A : Multiset ℂ) := by
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp [sortedEigenvalues]
  rw [← hofFn, List.ofFn_eq_map]
  rfl

/-- If a descending `lexGe`-sorted list `l` of length `n` has multiset `A.charpoly.roots`, then
`l = sortedEigenvalueList A`. -/
theorem eq_sortedEigenvalueList_of_perm_roots {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (l : List ℂ) (hsort : l.Pairwise lexGe) (hcoe : (l : Multiset ℂ) = A.charpoly.roots) :
    l = sortedEigenvalueList A := by
  have hperm : l.Perm (sortedEigenvalueList A) :=
    Multiset.coe_eq_coe.mp (hcoe.trans (coe_sortedEigenvalueList A).symm)
  exact hperm.eq_of_pairwise' hsort (pairwise_lexGe_sortedEigenvalueList A)

/-- For `0 < n`, the real part of the top eigenvalue `sortedEigenvalues A ⟨0, hn⟩` equals the
spectral abscissa `A.spectralAbscissa`. -/
theorem sortedEigenvalues_zero_re_eq_spectralAbscissa {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (sortedEigenvalues A ⟨0, hn⟩).re = A.spectralAbscissa := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_antisymm ?_ ?_
  · have hz' : sortedEigenvalues A ⟨0, hn⟩ ∈ spectrum ℂ A.toComplex := by
      rw [Matrix.toComplex_complex A]
      exact sortedEigenvalues_mem_spectrum A ⟨0, hn⟩
    exact Matrix.re_le_spectralAbscissa hz'
  · obtain ⟨z, hz, hre⟩ := Matrix.exists_mem_spectrum_re_eq_spectralAbscissa A
    rw [Matrix.toComplex_complex A, Matrix.mem_spectrum_iff_charpoly_eval_eq_zero] at hz
    have hroot : z ∈ A.charpoly.roots :=
      (Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).mpr hz
    rw [← map_sortedEigenvalues_eq_roots A, Multiset.mem_map] at hroot
    obtain ⟨i, _, rfl⟩ := hroot
    rw [← hre]
    have : NeZero n := ⟨hn.ne'⟩
    exact re_le_of_lexLe (sortedEigenvalues_antitone A (Fin.zero_le i))

/-- The sorted list of distinct eigenvalues of `A : Matrix (Fin n) (Fin n) ℂ` in strictly
descending lexicographic order (`lexLt`). -/
noncomputable def distinctEigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : List ℂ :=
  @Multiset.sort ℂ A.charpoly.roots.toFinset.val lexGe decRelLexGe
    instIsTransLexGe instAntisymmLexGe instTotalLexGe

/-- Definitional expansion of `distinctEigenvalues`. -/
theorem distinctEigenvalues_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    distinctEigenvalues A =
      @Multiset.sort ℂ A.charpoly.roots.toFinset.val lexGe decRelLexGe
        instIsTransLexGe instAntisymmLexGe instTotalLexGe := by
  rfl

/-- `distinctEigenvalues A` is duplicate-free (`Nodup`). -/
theorem nodup_distinctEigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (distinctEigenvalues A).Nodup := by
  rw [distinctEigenvalues_def, ← Multiset.coe_nodup,
    @Multiset.sort_eq ℂ A.charpoly.roots.toFinset.val lexGe decRelLexGe
      instIsTransLexGe instAntisymmLexGe instTotalLexGe]
  exact Finset.nodup _

/-- `distinctEigenvalues A` is strictly decreasing in `lexLt`. -/
theorem pairwise_lexLt_distinctEigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (distinctEigenvalues A).Pairwise (fun a b ↦ lexLt b a) := by
  have hge : (distinctEigenvalues A).Pairwise (fun a b ↦ lexGe a b) :=
    @Multiset.pairwise_sort ℂ A.charpoly.roots.toFinset.val lexGe decRelLexGe
      instIsTransLexGe instAntisymmLexGe instTotalLexGe
  have hnd : (distinctEigenvalues A).Nodup := nodup_distinctEigenvalues A
  exact (hge.and hnd).imp fun {a b} ⟨hba, hab⟩ ↦
    lexLt_iff_lexLe_and_ne.mpr ⟨hba, Ne.symm hab⟩

/-- Membership in `distinctEigenvalues A` is equivalent to being a root of `A.charpoly`. -/
@[simp]
theorem mem_distinctEigenvalues_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    μ ∈ distinctEigenvalues A ↔ μ ∈ A.charpoly.roots := by
  rw [distinctEigenvalues_def, ← Multiset.mem_coe,
    @Multiset.sort_eq ℂ A.charpoly.roots.toFinset.val lexGe decRelLexGe
      instIsTransLexGe instAntisymmLexGe instTotalLexGe,
    Finset.mem_val, Multiset.mem_toFinset]

/-- Similar complex matrices have identical `distinctEigenvalues`. -/
theorem distinctEigenvalues_eq_of_isSimilar {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : Matrix.IsSimilar A B) :
    distinctEigenvalues A = distinctEigenvalues B := by
  rw [distinctEigenvalues_def, h.charpoly_eq]
  rfl

/-- Complex matrices with identical characteristic polynomials have identical
`distinctEigenvalues`. -/
theorem distinctEigenvalues_eq_of_charpoly_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : A.charpoly = B.charpoly) :
    distinctEigenvalues A = distinctEigenvalues B := by
  rw [distinctEigenvalues_def, distinctEigenvalues_def, h]

/-- Complex matrices with identical characteristic polynomial root multisets have identical
`distinctEigenvalues`. -/
theorem distinctEigenvalues_eq_of_roots_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : A.charpoly.roots = B.charpoly.roots) :
    distinctEigenvalues A = distinctEigenvalues B := by
  rw [distinctEigenvalues_def, distinctEigenvalues_def, h]

/-- If `l` is strictly decreasing in `lexLt` and has the exact same elements as
`A.charpoly.roots`, then `l = distinctEigenvalues A`. -/
theorem eq_distinctEigenvalues_of_pairwise_lexLt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (l : List ℂ) (hsort : l.Pairwise (fun a b ↦ lexLt b a))
    (hmem : ∀ μ, μ ∈ l ↔ μ ∈ A.charpoly.roots) :
    l = distinctEigenvalues A := by
  have hnd : l.Nodup :=
    hsort.imp fun {a b} (hab : lexLt b a) (h : a = b) ↦ by subst h; exact lexLt_irrefl _ hab
  have hcoe : (l : Multiset ℂ) = A.charpoly.roots.toFinset.val := by
    ext μ
    rw [Multiset.coe_count]
    by_cases hμ : μ ∈ l
    · have hμA : μ ∈ A.charpoly.roots := (hmem μ).mp hμ
      rw [List.count_eq_one_of_mem hnd hμ,
        Multiset.count_eq_one_of_mem (Finset.nodup _) (Multiset.mem_toFinset.mpr hμA)]
    · have hμA : μ ∉ A.charpoly.roots := fun h ↦ hμ ((hmem μ).mpr h)
      rw [List.count_eq_zero_of_not_mem hμ,
        Multiset.count_eq_zero_of_notMem (by simpa [Multiset.mem_toFinset] using hμA)]
  have hperm : l.Perm (distinctEigenvalues A) := by
    rw [← Multiset.coe_eq_coe, hcoe, distinctEigenvalues_def,
      @Multiset.sort_eq ℂ A.charpoly.roots.toFinset.val lexGe decRelLexGe
        instIsTransLexGe instAntisymmLexGe instTotalLexGe]
  exact hperm.eq_of_pairwise
    (fun a _ b _ hab hba ↦ False.elim (lexLt_asymm hab hba))
    hsort (pairwise_lexLt_distinctEigenvalues A)

/-- Expanding each distinct eigenvalue `μ` by its algebraic multiplicity
`A.charpoly.rootMultiplicity μ` recovers `sortedEigenvalueList A`. -/
theorem flatMap_replicate_rootMultiplicity_eq_sortedEigenvalueList {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (distinctEigenvalues A).flatMap (fun μ ↦ List.replicate (A.charpoly.rootMultiplicity μ) μ) =
      sortedEigenvalueList A := by
  apply eq_sortedEigenvalueList_of_perm_roots
  · rw [List.pairwise_flatMap]
    refine ⟨fun μ _ ↦ List.pairwise_replicate.mpr (Or.inr (lexLe_refl μ)), ?_⟩
    exact (pairwise_lexLt_distinctEigenvalues A).imp fun {μ₁ μ₂} hrel x hx y hy ↦ by
      rw [List.mem_replicate] at hx hy
      rw [hx.2, hy.2]
      exact (lexLt_iff_lexLe_and_ne.mp hrel).1
  · ext μ
    rw [Multiset.coe_count, List.count_flatMap]
    have hsum :
        ((distinctEigenvalues A).map
          (fun ν ↦ (List.replicate (A.charpoly.rootMultiplicity ν) ν).count μ)).sum =
        ∑ ν ∈ A.charpoly.roots.toFinset,
          if ν = μ then A.charpoly.rootMultiplicity μ else 0 := by
      have hperm : (distinctEigenvalues A).Perm A.charpoly.roots.toFinset.toList := by
        rw [← Multiset.coe_eq_coe, distinctEigenvalues_def,
          @Multiset.sort_eq ℂ A.charpoly.roots.toFinset.val lexGe decRelLexGe
            instIsTransLexGe instAntisymmLexGe instTotalLexGe,
          Finset.coe_toList]
      rw [(hperm.map _).sum_eq, Finset.sum_eq_multiset_sum, ← Finset.coe_toList,
        Multiset.map_coe, Multiset.sum_coe]
      refine congrArg List.sum (List.map_congr_left fun ν _ ↦ ?_)
      by_cases hν : ν = μ
      · subst hν; simp
      · simp [List.count_replicate, hν]
    simp only [Finset.sum_ite_eq', Multiset.mem_toFinset] at hsum
    change ((distinctEigenvalues A).map
      (fun ν ↦ (List.replicate (A.charpoly.rootMultiplicity ν) ν).count μ)).sum =
      Multiset.count μ A.charpoly.roots
    rw [hsum]
    by_cases hμ : μ ∈ A.charpoly.roots
    · simp [hμ, Polynomial.count_roots]
    · simp only [hμ, ↓reduceIte]
      exact (Multiset.count_eq_zero.mpr hμ).symm

/-! ### 3. Weak majorization and spectral ordering -/

/-- Weak majorization `u ≼_w v` between `Fin n → ℂ` vectors under the complex lexicographic order
`lexLe`: for every `k : Fin n`, the partial sum `∑ i ≤ k, u i` is `≤_lex` `∑ i ≤ k, v i`. -/
def WeakMajorizes {n : ℕ} (u v : Fin n → ℂ) : Prop :=
  ∀ k : Fin n,
    lexLe (∑ i ∈ Finset.univ.filter (· ≤ k), u i) (∑ i ∈ Finset.univ.filter (· ≤ k), v i)

/-- Strict weak majorization `u ≺_w v`: weak majorization `WeakMajorizes u v` with `u ≠ v`. -/
def StrictWeakMajorizes {n : ℕ} (u v : Fin n → ℂ) : Prop :=
  WeakMajorizes u v ∧ u ≠ v

/-- Definitional expansion of `WeakMajorizes`. -/
theorem weakMajorizes_def {n : ℕ} (u v : Fin n → ℂ) :
    WeakMajorizes u v =
      ∀ k : Fin n,
        lexLe (∑ i ∈ Finset.univ.filter (· ≤ k), u i)
          (∑ i ∈ Finset.univ.filter (· ≤ k), v i) := by
  rfl

/-- Characterization of `WeakMajorizes`. -/
@[grind =]
theorem weakMajorizes_iff {n : ℕ} {u v : Fin n → ℂ} :
    WeakMajorizes u v ↔
      ∀ k : Fin n,
        lexLe (∑ i ∈ Finset.univ.filter (· ≤ k), u i) (∑ i ∈ Finset.univ.filter (· ≤ k), v i) :=
  Iff.rfl

/-- Definitional expansion of `StrictWeakMajorizes`. -/
theorem strictWeakMajorizes_def {n : ℕ} (u v : Fin n → ℂ) :
    StrictWeakMajorizes u v = (WeakMajorizes u v ∧ u ≠ v) := by
  rfl

/-- Characterization of `StrictWeakMajorizes`. -/
@[grind =]
theorem strictWeakMajorizes_iff {n : ℕ} {u v : Fin n → ℂ} :
    StrictWeakMajorizes u v ↔ WeakMajorizes u v ∧ u ≠ v :=
  Iff.rfl

/-- `WeakMajorizes` is reflexive. -/
@[simp]
theorem weakMajorizes_refl {n : ℕ} (u : Fin n → ℂ) : WeakMajorizes u u :=
  fun _ ↦ lexLe_refl _

/-- `WeakMajorizes` is transitive. -/
theorem weakMajorizes_trans {n : ℕ} {u v w : Fin n → ℂ}
    (huv : WeakMajorizes u v) (hvw : WeakMajorizes v w) : WeakMajorizes u w :=
  fun k ↦ lexLe_trans (huv k) (hvw k)

/-- `WeakMajorizes` is antisymmetric on `Fin n → ℂ` by telescoping partial sums. -/
theorem weakMajorizes_antisymm {n : ℕ} {u v : Fin n → ℂ}
    (huv : WeakMajorizes u v) (hvu : WeakMajorizes v u) : u = v := by
  have hsum : ∀ m : ℕ, (hm : m < n) →
      ∑ i ∈ Finset.univ.filter (· ≤ (⟨m, hm⟩ : Fin n)), u i =
      ∑ i ∈ Finset.univ.filter (· ≤ (⟨m, hm⟩ : Fin n)), v i := fun m hm ↦
    lexLe_antisymm (huv ⟨m, hm⟩) (hvu ⟨m, hm⟩)
  ext ⟨m, hm⟩
  induction m with
  | zero =>
    have h0 := hsum 0 hm
    have hset : Finset.univ.filter (· ≤ (⟨0, hm⟩ : Fin n)) = {⟨0, hm⟩} := by
      ext x; simp [Fin.le_def, Fin.ext_iff]
    simpa [hset] using h0
  | succ m _ =>
    have h1 := hsum (m + 1) hm
    have h0 := hsum m (Nat.lt_of_succ_lt hm)
    have hsplit (f : Fin n → ℂ) :
        ∑ i ∈ Finset.univ.filter (· ≤ (⟨m + 1, hm⟩ : Fin n)), f i =
          (∑ i ∈ Finset.univ.filter (· ≤ (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin n)), f i) +
            f ⟨m + 1, hm⟩ := by
      have hsub : Finset.univ.filter (· ≤ (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin n)) ⊆
          Finset.univ.filter (· ≤ (⟨m + 1, hm⟩ : Fin n)) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hx ⊢
        omega
      rw [← Finset.sum_sdiff hsub, add_comm]
      congr 1
      have hsdiff :
          Finset.univ.filter (· ≤ (⟨m + 1, hm⟩ : Fin n)) \
            Finset.univ.filter (· ≤ (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin n)) = {⟨m + 1, hm⟩} := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
        omega
      rw [hsdiff, Finset.sum_singleton]
    rw [hsplit u, hsplit v, h0] at h1
    exact add_left_cancel h1

/-- `StrictWeakMajorizes u v` is equivalent to `WeakMajorizes u v` with at least one strict
partial-sum inequality. -/
theorem strictWeakMajorizes_iff_exists_lexLt {n : ℕ} {u v : Fin n → ℂ} :
    StrictWeakMajorizes u v ↔
      WeakMajorizes u v ∧
        ∃ k : Fin n,
          lexLt (∑ i ∈ Finset.univ.filter (· ≤ k), u i)
            (∑ i ∈ Finset.univ.filter (· ≤ k), v i) := by
  constructor
  · rintro ⟨hw, hne⟩
    refine ⟨hw, ?_⟩
    by_contra! hall
    apply hne
    refine weakMajorizes_antisymm hw fun k ↦ ?_
    exact not_lexLt_iff.mp (hall k)
  · rintro ⟨hw, k, hk⟩
    refine ⟨hw, fun heq ↦ ?_⟩
    subst heq
    exact lexLt_irrefl _ hk

/-- `StrictWeakMajorizes` is irreflexive. -/
@[simp]
theorem strictWeakMajorizes_irrefl {n : ℕ} (u : Fin n → ℂ) : ¬ StrictWeakMajorizes u u :=
  fun h ↦ h.2 rfl

/-- `StrictWeakMajorizes` is transitive. -/
theorem strictWeakMajorizes_trans {n : ℕ} {u v w : Fin n → ℂ}
    (huv : StrictWeakMajorizes u v) (hvw : StrictWeakMajorizes v w) :
    StrictWeakMajorizes u w :=
  ⟨weakMajorizes_trans huv.1 hvw.1, fun heq ↦ huv.2 (weakMajorizes_antisymm huv.1 (heq ▸ hvw.1))⟩

/-- Pointwise `lexLe` implies `WeakMajorizes`. -/
theorem weakMajorizes_of_forall_lexLe {n : ℕ} {u v : Fin n → ℂ}
    (h : ∀ i : Fin n, lexLe (u i) (v i)) :
    WeakMajorizes u v :=
  fun _ ↦ lexLe_sum _ fun i _ ↦ h i

/-- Pointwise `lexLe` with at least one strict `lexLt` implies `StrictWeakMajorizes`. -/
theorem strictWeakMajorizes_of_forall_lexLe_of_exists_lexLt {n : ℕ} {u v : Fin n → ℂ}
    (hle : ∀ i : Fin n, lexLe (u i) (v i)) (hlt : ∃ i : Fin n, lexLt (u i) (v i)) :
    StrictWeakMajorizes u v := by
  refine ⟨weakMajorizes_of_forall_lexLe hle, fun heq ↦ ?_⟩
  obtain ⟨i, hi⟩ := hlt
  rw [heq] at hi
  exact lexLt_irrefl _ hi

/-- Non-strict spectral weak majorization `A ≼_w B` between `n × n` complex matrices. -/
def SpectralWeakLe {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  WeakMajorizes (sortedEigenvalues A) (sortedEigenvalues B)

/-- Definitional expansion of `SpectralWeakLe`. -/
theorem spectralWeakLe_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    SpectralWeakLe A B = WeakMajorizes (sortedEigenvalues A) (sortedEigenvalues B) := by
  rfl

/-- Characterization of `SpectralWeakLe`. -/
@[grind =]
theorem spectralWeakLe_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} :
    SpectralWeakLe A B ↔ WeakMajorizes (sortedEigenvalues A) (sortedEigenvalues B) :=
  Iff.rfl

/-- Strict spectral weak majorization `A ≺_w B` between `n × n` complex matrices. -/
def SpectralWeakLt {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  StrictWeakMajorizes (sortedEigenvalues A) (sortedEigenvalues B)

/-- Definitional expansion of `SpectralWeakLt`. -/
theorem spectralWeakLt_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    SpectralWeakLt A B = StrictWeakMajorizes (sortedEigenvalues A) (sortedEigenvalues B) := by
  rfl

/-- Characterization of `SpectralWeakLt`. -/
@[grind =]
theorem spectralWeakLt_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} :
    SpectralWeakLt A B ↔ StrictWeakMajorizes (sortedEigenvalues A) (sortedEigenvalues B) :=
  Iff.rfl

/-- `SpectralWeakLe` is reflexive. -/
@[simp]
theorem spectralWeakLe_refl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : SpectralWeakLe A A :=
  weakMajorizes_refl _

/-- `SpectralWeakLe` is transitive. -/
theorem spectralWeakLe_trans {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℂ}
    (hAB : SpectralWeakLe A B) (hBC : SpectralWeakLe B C) : SpectralWeakLe A C :=
  weakMajorizes_trans hAB hBC

/-- `SpectralWeakLt` is irreflexive. -/
@[simp]
theorem spectralWeakLt_irrefl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ¬ SpectralWeakLt A A :=
  strictWeakMajorizes_irrefl _

/-- `SpectralWeakLt` is transitive. -/
theorem spectralWeakLt_trans {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℂ}
    (hAB : SpectralWeakLt A B) (hBC : SpectralWeakLt B C) : SpectralWeakLt A C :=
  strictWeakMajorizes_trans hAB hBC

/-- `SpectralWeakLe A B` implies `A.spectralAbscissa ≤ B.spectralAbscissa` for `0 < n`. -/
theorem spectralAbscissa_le_of_spectralWeakLe {n : ℕ} (hn : 0 < n)
    {A B : Matrix (Fin n) (Fin n) ℂ} (h : SpectralWeakLe A B) :
    A.spectralAbscissa ≤ B.spectralAbscissa := by
  rw [← sortedEigenvalues_zero_re_eq_spectralAbscissa hn A,
    ← sortedEigenvalues_zero_re_eq_spectralAbscissa hn B]
  have h0 := h ⟨0, hn⟩
  have hset (X : Matrix (Fin n) (Fin n) ℂ) :
      ∑ i ∈ Finset.univ.filter (· ≤ (⟨0, hn⟩ : Fin n)), sortedEigenvalues X i =
        sortedEigenvalues X ⟨0, hn⟩ := by
    have hs : Finset.univ.filter (· ≤ (⟨0, hn⟩ : Fin n)) = {⟨0, hn⟩} := by
      ext x; simp [Fin.le_def, Fin.ext_iff]
    rw [hs, Finset.sum_singleton]
  rw [hset A, hset B] at h0
  exact re_le_of_lexLe h0

/-- `SpectralWeakLe` is invariant under similarity on either argument. -/
theorem spectralWeakLe_congr_of_isSimilar {n : ℕ} {A₁ A₂ B₁ B₂ : Matrix (Fin n) (Fin n) ℂ}
    (hA : Matrix.IsSimilar A₁ A₂) (hB : Matrix.IsSimilar B₁ B₂) :
    SpectralWeakLe A₁ B₁ ↔ SpectralWeakLe A₂ B₂ := by
  have heqA : sortedEigenvalues A₁ = sortedEigenvalues A₂ := by
    ext i; simp [sortedEigenvalues, sortedEigenvalueList_eq_of_isSimilar hA]
  have heqB : sortedEigenvalues B₁ = sortedEigenvalues B₂ := by
    ext i; simp [sortedEigenvalues, sortedEigenvalueList_eq_of_isSimilar hB]
  simp only [SpectralWeakLe, heqA, heqB]

/-! ### 4. Partition dominance order and matrix Jordan partitions -/

/-- The decreasingly sorted parts of a partition `p : Nat.Partition m`. -/
def partitionSortedParts {m : ℕ} (p : Nat.Partition m) : List ℕ :=
  p.parts.sort (· ≥ ·)

/-- Definitional expansion of `partitionSortedParts`. -/
theorem partitionSortedParts_def {m : ℕ} (p : Nat.Partition m) :
    partitionSortedParts p = p.parts.sort (· ≥ ·) := by
  rfl

/-- As a multiset, `partitionSortedParts p` equals `p.parts`. -/
@[simp]
theorem coe_partitionSortedParts {m : ℕ} (p : Nat.Partition m) :
    (partitionSortedParts p : Multiset ℕ) = p.parts :=
  Multiset.sort_eq _ _

/-- `partitionSortedParts p` is sorted in non-increasing order (`· ≥ ·`). -/
theorem pairwise_partitionSortedParts {m : ℕ} (p : Nat.Partition m) :
    (partitionSortedParts p).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

/-- A non-increasing list `l` whose multiset is `p.parts` equals `partitionSortedParts p`. -/
theorem eq_partitionSortedParts_of_perm {m : ℕ} (p : Nat.Partition m) (l : List ℕ)
    (hsort : l.Pairwise (· ≥ ·)) (hcoe : (l : Multiset ℕ) = p.parts) :
    l = partitionSortedParts p := by
  have hperm : l.Perm (partitionSortedParts p) :=
    Multiset.coe_eq_coe.mp (hcoe.trans (coe_partitionSortedParts p).symm)
  exact hperm.eq_of_pairwise' hsort (pairwise_partitionSortedParts p)

/-- The `j`-th partial sum `∑_{i=1}^j p_i` of the decreasingly sorted parts of `p`, padding with
`0` beyond the length of `p`. -/
def partitionPartialSum {m : ℕ} (p : Nat.Partition m) (j : ℕ) : ℕ :=
  ((partitionSortedParts p).take j).sum

/-- Definitional expansion of `partitionPartialSum`. -/
theorem partitionPartialSum_def {m : ℕ} (p : Nat.Partition m) (j : ℕ) :
    partitionPartialSum p j = ((partitionSortedParts p).take j).sum := by
  rfl

/-- `partitionPartialSum p 0` equals `0`. -/
@[simp]
theorem partitionPartialSum_zero {m : ℕ} (p : Nat.Partition m) :
    partitionPartialSum p 0 = 0 := by
  simp [partitionPartialSum_def]

/-- `partitionPartialSum` depends only on `p.parts`. -/
theorem partitionPartialSum_eq_of_parts_eq {m₁ m₂ : ℕ} {p₁ : Nat.Partition m₁}
    {p₂ : Nat.Partition m₂} (hp : p₁.parts = p₂.parts) (j : ℕ) :
    partitionPartialSum p₁ j = partitionPartialSum p₂ j := by
  simp only [partitionPartialSum_def, partitionSortedParts_def, hp]

/-- Dominance order `p ⊴ q` between partitions `p : Nat.Partition m` and `q : Nat.Partition n`:
every partial sum of `p` is at most the corresponding partial sum of `q`. -/
def PartitionDominanceLe {m n : ℕ} (p : Nat.Partition m) (q : Nat.Partition n) : Prop :=
  ∀ j : ℕ, partitionPartialSum p j ≤ partitionPartialSum q j

/-- Definitional expansion of `PartitionDominanceLe`. -/
theorem partitionDominanceLe_def {m n : ℕ} (p : Nat.Partition m) (q : Nat.Partition n) :
    PartitionDominanceLe p q = ∀ j : ℕ, partitionPartialSum p j ≤ partitionPartialSum q j := by
  rfl

/-- Characterization of `PartitionDominanceLe`. -/
@[grind =]
theorem partitionDominanceLe_iff {m n : ℕ} {p : Nat.Partition m} {q : Nat.Partition n} :
    PartitionDominanceLe p q ↔ ∀ j : ℕ, partitionPartialSum p j ≤ partitionPartialSum q j :=
  Iff.rfl

/-- `PartitionDominanceLe` depends only on `.parts`. -/
theorem partitionDominanceLe_congr_of_parts_eq {m₁ m₂ n₁ n₂ : ℕ} {p₁ : Nat.Partition m₁}
    {p₂ : Nat.Partition m₂} {q₁ : Nat.Partition n₁} {q₂ : Nat.Partition n₂}
    (hp : p₁.parts = p₂.parts) (hq : q₁.parts = q₂.parts) :
    PartitionDominanceLe p₁ q₁ ↔ PartitionDominanceLe p₂ q₂ := by
  simp only [partitionDominanceLe_iff, partitionPartialSum_eq_of_parts_eq hp,
    partitionPartialSum_eq_of_parts_eq hq]

/-- Strict dominance order `p ⊲ q` between partitions `p : Nat.Partition m` and
`q : Nat.Partition n`: `PartitionDominanceLe p q` with `p.parts ≠ q.parts`. -/
def PartitionDominanceLt {m n : ℕ} (p : Nat.Partition m) (q : Nat.Partition n) : Prop :=
  PartitionDominanceLe p q ∧ p.parts ≠ q.parts

/-- Definitional expansion of `PartitionDominanceLt`. -/
theorem partitionDominanceLt_def {m n : ℕ} (p : Nat.Partition m) (q : Nat.Partition n) :
    PartitionDominanceLt p q = (PartitionDominanceLe p q ∧ p.parts ≠ q.parts) := by
  rfl

/-- Characterization of `PartitionDominanceLt`. -/
@[grind =]
theorem partitionDominanceLt_iff {m n : ℕ} {p : Nat.Partition m} {q : Nat.Partition n} :
    PartitionDominanceLt p q ↔ PartitionDominanceLe p q ∧ p.parts ≠ q.parts :=
  Iff.rfl

/-- On equal-sum partitions `p q : Nat.Partition n`, `PartitionDominanceLe p q` is equivalent to
`q.Dominates p`. -/
theorem partitionDominanceLe_iff_dominates {n : ℕ} (p q : Nat.Partition n) :
    PartitionDominanceLe p q ↔ q.Dominates p :=
  Nat.Partition.dominates_iff.symm

/-- On equal-sum partitions `p q : Nat.Partition n`, `PartitionDominanceLt p q` is equivalent to
`q.StrictlyDominates p`. -/
theorem partitionDominanceLt_iff_strictlyDominates {n : ℕ} (p q : Nat.Partition n) :
    PartitionDominanceLt p q ↔ q.StrictlyDominates p := by
  rw [PartitionDominanceLt, Nat.Partition.strictlyDominates_iff,
    partitionDominanceLe_iff_dominates, ne_comm]
  exact and_congr_right fun _ ↦ (not_congr Nat.Partition.ext_iff).symm

/-- For equal-sum partitions `p q : Nat.Partition n`, partial sums coincide for all `j ≥ n`,
refuting the unguarded claim that `p ⊲ q` implies strict inequality of partial sums for every
`j ≥ 1`. -/
theorem not_forall_partitionPartialSum_lt_of_eq_sum {n : ℕ} (p q : Nat.Partition n) :
    ¬ (∀ j ≥ 1, partitionPartialSum p j < partitionPartialSum q j) := by
  intro hall
  have hlen (ξ : Nat.Partition n) : (partitionSortedParts ξ).length ≤ max n 1 :=
    ((Multiset.length_sort _).trans_le ξ.card_parts_le).trans (le_max_left n 1)
  have h1 := hall (max n 1) (le_max_right n 1)
  simp only [partitionPartialSum, List.take_of_length_le (hlen p),
    List.take_of_length_le (hlen q)] at h1
  rw [partitionSortedParts, partitionSortedParts, ← Multiset.sum_coe, ← Multiset.sum_coe,
    Multiset.sort_eq, Multiset.sort_eq, p.parts_sum, q.parts_sum] at h1
  exact lt_irrefl n h1

private lemma maxGenEigenspace_mapsTo_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    Set.MapsTo (A.mulVecLin - algebraMap ℂ (Module.End ℂ (Fin n → ℂ)) μ)
      (Module.End.maxGenEigenspace A.mulVecLin μ)
      (Module.End.maxGenEigenspace A.mulVecLin μ) :=
  Module.End.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes A.mulVecLin μ) μ

private lemma maxGenEigenspace_isNilpotent_restrict {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    IsNilpotent ((A.mulVecLin - algebraMap ℂ (Module.End ℂ (Fin n → ℂ)) μ).restrict
      (maxGenEigenspace_mapsTo_sub A μ)) :=
  Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap A.mulVecLin μ
    (maxGenEigenspace_mapsTo_sub A μ)

private lemma finrank_maxGenEigenspace_eq_rootMultiplicity {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    Module.finrank ℂ (Module.End.maxGenEigenspace A.mulVecLin μ) =
      A.charpoly.rootMultiplicity μ := by
  rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_mulVecLin]

/-- The Jordan block size partition of `A : Matrix (Fin n) (Fin n) ℂ` at scalar `μ`, partitioning
the algebraic multiplicity `A.charpoly.rootMultiplicity μ`. -/
noncomputable def eigenJordanPartition {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    Nat.Partition (A.charpoly.rootMultiplicity μ) :=
  Equiv.cast (congrArg Nat.Partition (finrank_maxGenEigenspace_eq_rootMultiplicity A μ))
    (Module.End.jordanPartition _ (maxGenEigenspace_isNilpotent_restrict A μ))

private theorem eigenJordanPartition_parts_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    (eigenJordanPartition A μ).parts =
      (Module.End.jordanPartition _ (maxGenEigenspace_isNilpotent_restrict A μ)).parts :=
  TauCeti.parts_equivCast (finrank_maxGenEigenspace_eq_rootMultiplicity A μ) _

/-- Outside `A.charpoly.roots`, the Jordan block partition `eigenJordanPartition A μ` has no
parts (`0`). -/
theorem eigenJordanPartition_parts_eq_zero_of_notMem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {μ : ℂ} (hμ : μ ∉ A.charpoly.roots) :
    (eigenJordanPartition A μ).parts = 0 := by
  have hm : A.charpoly.rootMultiplicity μ = 0 := by
    rw [← Polynomial.count_roots]
    exact Multiset.count_eq_zero.mpr hμ
  have hsum : (eigenJordanPartition A μ).parts.sum = 0 :=
    (eigenJordanPartition A μ).parts_sum.trans hm
  rw [Multiset.sum_eq_zero_iff] at hsum
  exact Multiset.eq_zero_of_forall_notMem fun x hx ↦
    Nat.ne_of_gt ((eigenJordanPartition A μ).parts_pos hx) (hsum x hx)

private theorem mulVecLin_sub_scalar_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (μ : ℂ) (k : ℕ) :
    (A.mulVecLin - algebraMap ℂ (Module.End ℂ (Fin n → ℂ)) μ) ^ k =
      ((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ k).mulVecLin := by
  have h1 : A.mulVecLin - algebraMap ℂ (Module.End ℂ (Fin n → ℂ)) μ =
      (A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ).mulVecLin := by
    ext w i; simp [Algebra.algebraMap_eq_smul_one]
  rw [h1]
  induction k with
  | zero => ext w i; simp
  | succ k ih =>
    rw [pow_succ', pow_succ', ih]
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    simp [mul_apply_eq_comp, Matrix.mulVec_mulVec]

private theorem ker_sub_pow_le_maxGenEigenspace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (μ : ℂ) (k : ℕ) :
    LinearMap.ker (((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ k).mulVecLin) ≤
      Module.End.maxGenEigenspace A.mulVecLin μ := by
  intro v hv
  rw [LinearMap.mem_ker] at hv
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨k, ?_⟩
  have hsub := mulVecLin_sub_scalar_pow A μ k
  rw [Algebra.algebraMap_eq_smul_one] at hsub
  rw [hsub]
  exact hv

private theorem restrict_sub_pow_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (k : ℕ) (w : Module.End.maxGenEigenspace A.mulVecLin μ) :
    ((((A.mulVecLin - algebraMap ℂ (Module.End ℂ (Fin n → ℂ)) μ).restrict
      (maxGenEigenspace_mapsTo_sub A μ)) ^ k) w : Fin n → ℂ) =
      (((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ k).mulVecLin) (w : Fin n → ℂ) := by
  let f : Module.End ℂ (Module.End.maxGenEigenspace A.mulVecLin μ) :=
    (A.mulVecLin - algebraMap ℂ (Module.End ℂ (Fin n → ℂ)) μ).restrict
      (maxGenEigenspace_mapsTo_sub A μ)
  change ((f ^ k) w : Fin n → ℂ) = _
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have hstep : (f ((f ^ k) w) : Fin n → ℂ) =
        (A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ).mulVecLin
          ((f ^ k) w : Fin n → ℂ) := by
      ext i; simp [f, Algebra.algebraMap_eq_smul_one]
    rw [hstep, ih, pow_succ']
    ext i
    simp [Matrix.mulVec_mulVec]

/-- Kernel dimension formula for powers `(A - μ I) ^ k` in terms of `eigenJordanPartition A μ`:
`finrank ℂ (ker ((A - μ I) ^ k)) = ∑ p ∈ (eigenJordanPartition A μ).parts, min k p`. -/
theorem sum_map_min_eigenJordanPartition {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (k : ℕ) :
    ((eigenJordanPartition A μ).parts.map (min k)).sum =
      Module.finrank ℂ
        (LinearMap.ker (((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ k).mulVecLin)) := by
  rw [eigenJordanPartition_parts_eq, ← Module.End.finrank_ker_pow_eq_sum_jordanPartition]
  let W := Module.End.maxGenEigenspace A.mulVecLin μ
  let f : Module.End ℂ W :=
    (A.mulVecLin - algebraMap ℂ (Module.End ℂ (Fin n → ℂ)) μ).restrict
      (maxGenEigenspace_mapsTo_sub A μ)
  have hmap :
      (LinearMap.ker (f ^ k)).map W.subtype =
        LinearMap.ker (((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ k).mulVecLin) := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨x, hxW⟩, hfx, rfl⟩
      rw [← restrict_sub_pow_apply A μ k ⟨x, hxW⟩, hfx, Submodule.coe_zero]
    · intro hv
      have hvW : v ∈ W := ker_sub_pow_le_maxGenEigenspace A μ k (LinearMap.mem_ker.mpr hv)
      refine ⟨⟨v, hvW⟩, Subtype.ext ?_, rfl⟩
      rw [restrict_sub_pow_apply A μ k ⟨v, hvW⟩, hv, Submodule.coe_zero]
  rw [← hmap, Submodule.finrank_map_subtype_eq]

/-- The number of parts of `eigenJordanPartition A μ` equals the geometric multiplicity
`finrank ℂ (ker (A - μ I))`. -/
theorem card_eigenJordanPartition_parts_eq_geomMult {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (μ : ℂ) :
    (eigenJordanPartition A μ).parts.card =
      Module.finrank ℂ
        (LinearMap.ker ((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ).mulVecLin)) := by
  have h1 := sum_map_min_eigenJordanPartition A μ 1
  rw [pow_one] at h1
  rw [← h1]
  have hcard : (eigenJordanPartition A μ).parts.card =
      ((eigenJordanPartition A μ).parts.map (fun _ ↦ (1 : ℕ))).sum := by simp
  rw [hcard]
  congr 1
  refine Multiset.map_congr rfl fun p hp ↦ ?_
  have hp_pos : 0 < p := (eigenJordanPartition A μ).parts_pos hp
  omega

/-- If `A` is similar to `Matrix.jordanNormalMatrix r ν hsum` with positive block sizes, the
parts of `eigenJordanPartition A μ` are the sizes `r i` of blocks with eigenvalue `ν i = μ`. -/
theorem eigenJordanPartition_parts_of_isSimilar_jordanNormalMatrix {p n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {r : Fin p → ℕ} {ν : Fin p → ℂ} {hsum : ∑ i, r i = n}
    (hr : ∀ i, 0 < r i) (hsim : Matrix.IsSimilar A (Matrix.jordanNormalMatrix r ν hsum))
    (μ : ℂ) :
    (eigenJordanPartition A μ).parts =
      ((Finset.univ.filter (fun i : Fin p ↦ ν i = μ)).val.map r) := by
  classical
  let q : Nat.Partition
      (((Finset.univ.filter (fun i : Fin p ↦ ν i = μ)).val.map r).sum) :=
    Nat.Partition.ofSums _ ((Finset.univ.filter (fun i : Fin p ↦ ν i = μ)).val.map r) rfl
  have hq_parts : q.parts = (Finset.univ.filter (fun i : Fin p ↦ ν i = μ)).val.map r := by
    simp only [q, Nat.Partition.ofSums_parts, Multiset.filter_eq_self, Multiset.mem_map]
    rintro _ ⟨i, _, rfl⟩
    exact (hr i).ne'
  rw [← hq_parts]
  apply Nat.Partition.parts_eq_of_count_succ
  intro k
  have hker (m : ℕ) :
      ((eigenJordanPartition A μ).parts.map (min m)).sum =
        (((Finset.univ.filter (fun i : Fin p ↦ ν i = μ)).val.map r).map (min m)).sum := by
    rw [sum_map_min_eigenJordanPartition A μ m, hsim.finrank_ker_sub_pow_eq μ m,
      Matrix.finrank_ker_jordanNormalMatrix_sub_pow r ν hsum μ m, Finset.sum_filter,
      Multiset.map_map, Function.comp_def, ← Finset.sum_filter]
    rfl
  have hcol (m : ℕ) :
      ((eigenJordanPartition A μ).parts.filter (m < ·)).card =
        (q.parts.filter (m < ·)).card := by
    have hdiff {d : ℕ} (ξ : Nat.Partition d) :
        (ξ.parts.map (min (m + 1))).sum =
          (ξ.parts.map (min m)).sum + (ξ.parts.filter (m < ·)).card := by
      have hcard : (ξ.parts.filter (m < ·)).card =
          ((ξ.parts.filter (m < ·)).map (fun _ ↦ (1 : ℕ))).sum := by simp
      have hfilter :
          ((ξ.parts.filter (m < ·)).map (fun _ ↦ (1 : ℕ))).sum =
            (ξ.parts.map (fun x ↦ if m < x then 1 else 0)).sum := by
        induction ξ.parts using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          by_cases ha : m < a
          · rw [Multiset.filter_cons_of_pos s ha, Multiset.map_cons, Multiset.sum_cons, ih,
              Multiset.map_cons, Multiset.sum_cons]
            simp only [ha, ↓reduceIte]
          · rw [Multiset.filter_cons_of_neg s ha, ih, Multiset.map_cons, Multiset.sum_cons]
            simp only [ha, ↓reduceIte, zero_add]
      rw [hcard, hfilter, ← Multiset.sum_map_add]
      congr 1
      refine Multiset.map_congr rfl fun x _ ↦ ?_
      split_ifs <;> omega
    have h1 := hdiff (eigenJordanPartition A μ)
    have h2 := hdiff q
    rw [hker (m + 1), hker m, ← hq_parts] at h1
    exact Nat.add_left_cancel (h1.symm.trans h2)
  have hcount {d : ℕ} (ξ : Nat.Partition d) :
      ξ.parts.count (k + 1) =
        (ξ.parts.filter (k < ·)).card - (ξ.parts.filter (k + 1 < ·)).card := by
    have hsplit :
        ξ.parts.filter (k < ·) =
          ξ.parts.filter (k + 1 = ·) + ξ.parts.filter (k + 1 < ·) := by
      ext x
      simp only [Multiset.count_filter, Multiset.count_add]
      split_ifs <;> omega
    rw [hsplit, Multiset.card_add, Multiset.count_eq_card_filter_eq]
    omega
  rw [hcount (eigenJordanPartition A μ), hcount q, hcol k, hcol (k + 1)]

/-! ### 5. Nilpotent orderings and SNO -/

/-- The Jordan block size partition of `A` at its `k`-th descending distinct eigenvalue, padded
with the empty partition of `0` when `k ≥ (distinctEigenvalues A).length`. -/
noncomputable def jordanPartitionAt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    Σ m : ℕ, Nat.Partition m :=
  if hk : k < (distinctEigenvalues A).length then
    let μ := (distinctEigenvalues A)[k]'hk
    ⟨A.charpoly.rootMultiplicity μ, eigenJordanPartition A μ⟩
  else
    ⟨0, Nat.Partition.indiscrete 0⟩

/-- Definitional expansion of `jordanPartitionAt`. -/
theorem jordanPartitionAt_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    jordanPartitionAt A k =
      if hk : k < (distinctEigenvalues A).length then
        let μ := (distinctEigenvalues A)[k]'hk
        ⟨A.charpoly.rootMultiplicity μ, eigenJordanPartition A μ⟩
      else
        ⟨0, Nat.Partition.indiscrete 0⟩ := by
  rfl

/-- Evaluation of `jordanPartitionAt A k` when `k < (distinctEigenvalues A).length`. -/
@[simp]
theorem jordanPartitionAt_of_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {k : ℕ}
    (hk : k < (distinctEigenvalues A).length) :
    jordanPartitionAt A k =
      ⟨A.charpoly.rootMultiplicity ((distinctEigenvalues A)[k]'hk),
        eigenJordanPartition A ((distinctEigenvalues A)[k]'hk)⟩ := by
  simp only [jordanPartitionAt_def, hk, ↓reduceDIte]

/-- Evaluation of `jordanPartitionAt A k` when `¬ k < (distinctEigenvalues A).length`. -/
@[simp]
theorem jordanPartitionAt_of_not_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {k : ℕ}
    (hk : ¬ k < (distinctEigenvalues A).length) :
    jordanPartitionAt A k = ⟨0, Nat.Partition.indiscrete 0⟩ := by
  simp only [jordanPartitionAt_def, hk, ↓reduceDIte]

/-- Helper comparing two sigma-packaged partitions `(m₁, p₁)` and `(m₂, p₂)` by
`PartitionDominanceLe`, allowing `m₁ ≠ m₂`. -/
def SigmaPartitionDomLe (x y : Σ m : ℕ, Nat.Partition m) : Prop :=
  PartitionDominanceLe x.2 y.2

/-- Definitional expansion of `SigmaPartitionDomLe`. -/
theorem sigmaPartitionDomLe_def (x y : Σ m : ℕ, Nat.Partition m) :
    SigmaPartitionDomLe x y = PartitionDominanceLe x.2 y.2 := by
  rfl

/-- Characterization of `SigmaPartitionDomLe`. -/
@[grind =]
theorem sigmaPartitionDomLe_iff {x y : Σ m : ℕ, Nat.Partition m} :
    SigmaPartitionDomLe x y ↔ PartitionDominanceLe x.2 y.2 :=
  Iff.rfl

/-- Helper comparing two sigma-packaged partitions `(m₁, p₁)` and `(m₂, p₂)` by
`PartitionDominanceLt`, allowing `m₁ ≠ m₂`. -/
def SigmaPartitionDomLt (x y : Σ m : ℕ, Nat.Partition m) : Prop :=
  PartitionDominanceLt x.2 y.2

/-- Definitional expansion of `SigmaPartitionDomLt`. -/
theorem sigmaPartitionDomLt_def (x y : Σ m : ℕ, Nat.Partition m) :
    SigmaPartitionDomLt x y = PartitionDominanceLt x.2 y.2 := by
  rfl

/-- Characterization of `SigmaPartitionDomLt`. -/
@[grind =]
theorem sigmaPartitionDomLt_iff {x y : Σ m : ℕ, Nat.Partition m} :
    SigmaPartitionDomLt x y ↔ PartitionDominanceLt x.2 y.2 :=
  Iff.rfl

/-- The literal existential nilpotent ordering clause from `\label{def: SNO}`: there exists `k`
below `max (distinctEigenvalues A).length (distinctEigenvalues B).length` such that
`jordanPartitionAt A j = jordanPartitionAt B j` for all `j < k` and
`SigmaPartitionDomLe (jordanPartitionAt A k) (jordanPartitionAt B k)`. -/
def NilpotentOrderLiteral {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ k < max (distinctEigenvalues A).length (distinctEigenvalues B).length,
    (∀ j < k, jordanPartitionAt A j = jordanPartitionAt B j) ∧
      SigmaPartitionDomLe (jordanPartitionAt A k) (jordanPartitionAt B k)

/-- Definitional expansion of `NilpotentOrderLiteral`. -/
theorem nilpotentOrderLiteral_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    NilpotentOrderLiteral A B =
      ∃ k < max (distinctEigenvalues A).length (distinctEigenvalues B).length,
        (∀ j < k, jordanPartitionAt A j = jordanPartitionAt B j) ∧
          SigmaPartitionDomLe (jordanPartitionAt A k) (jordanPartitionAt B k) := by
  rfl

/-- Characterization of `NilpotentOrderLiteral`. -/
@[grind =]
theorem nilpotentOrderLiteral_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} :
    NilpotentOrderLiteral A B ↔
      ∃ k < max (distinctEigenvalues A).length (distinctEigenvalues B).length,
        (∀ j < k, jordanPartitionAt A j = jordanPartitionAt B j) ∧
          SigmaPartitionDomLe (jordanPartitionAt A k) (jordanPartitionAt B k) :=
  Iff.rfl

/-- Strict nilpotent ordering `A ≺_N B`: there exists `k` such that
`jordanPartitionAt A j = jordanPartitionAt B j` for all `j < k` and
`SigmaPartitionDomLt (jordanPartitionAt A k) (jordanPartitionAt B k)`. -/
def NilpotentLt {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ k : ℕ,
    (∀ j < k, jordanPartitionAt A j = jordanPartitionAt B j) ∧
      SigmaPartitionDomLt (jordanPartitionAt A k) (jordanPartitionAt B k)

/-- Definitional expansion of `NilpotentLt`. -/
theorem nilpotentLt_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    NilpotentLt A B =
      ∃ k : ℕ,
        (∀ j < k, jordanPartitionAt A j = jordanPartitionAt B j) ∧
          SigmaPartitionDomLt (jordanPartitionAt A k) (jordanPartitionAt B k) := by
  rfl

/-- Characterization of `NilpotentLt`. -/
@[grind =]
theorem nilpotentLt_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} :
    NilpotentLt A B ↔
      ∃ k : ℕ,
        (∀ j < k, jordanPartitionAt A j = jordanPartitionAt B j) ∧
          SigmaPartitionDomLt (jordanPartitionAt A k) (jordanPartitionAt B k) :=
  Iff.rfl

/-- Non-strict lexicographic nilpotent ordering `A ≼_N B` (reflexive closure of `NilpotentLt`):
either `∀ k, jordanPartitionAt A k = jordanPartitionAt B k` or `NilpotentLt A B`. -/
def NilpotentLexLe {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ k : ℕ, jordanPartitionAt A k = jordanPartitionAt B k) ∨ NilpotentLt A B

/-- Definitional expansion of `NilpotentLexLe`. -/
theorem nilpotentLexLe_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    NilpotentLexLe A B =
      ((∀ k : ℕ, jordanPartitionAt A k = jordanPartitionAt B k) ∨ NilpotentLt A B) := by
  rfl

/-- Characterization of `NilpotentLexLe`. -/
@[grind =]
theorem nilpotentLexLe_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} :
    NilpotentLexLe A B ↔
      (∀ k : ℕ, jordanPartitionAt A k = jordanPartitionAt B k) ∨ NilpotentLt A B :=
  Iff.rfl

/-- Literal SNO non-strict relation from `\label{eq3: def: SNO}`–`\label{eq4: def: SNO}`. -/
def SNOLiteralLe {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  SpectralWeakLe A B ∨ (sortedEigenvalues A = sortedEigenvalues B ∧ NilpotentOrderLiteral A B)

/-- Definitional expansion of `SNOLiteralLe`. -/
theorem snoLiteralLe_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    SNOLiteralLe A B =
      (SpectralWeakLe A B ∨
        (sortedEigenvalues A = sortedEigenvalues B ∧ NilpotentOrderLiteral A B)) := by
  rfl

/-- Characterization of `SNOLiteralLe`. -/
@[grind =]
theorem snoLiteralLe_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} :
    SNOLiteralLe A B ↔
      SpectralWeakLe A B ∨
        (sortedEigenvalues A = sortedEigenvalues B ∧ NilpotentOrderLiteral A B) :=
  Iff.rfl

/-- Strict Spectral and Nilpotent Ordering `A ≺_SN B`
(`\label{eq5: def: SNO}`–`\label{eq6: def: SNO}`):
either `SpectralWeakLt A B`, or `sortedEigenvalues A = sortedEigenvalues B ∧ NilpotentLt A B`. -/
def SNOLt {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  SpectralWeakLt A B ∨ (sortedEigenvalues A = sortedEigenvalues B ∧ NilpotentLt A B)

/-- Definitional expansion of `SNOLt`. -/
theorem snoLt_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    SNOLt A B =
      (SpectralWeakLt A B ∨ (sortedEigenvalues A = sortedEigenvalues B ∧ NilpotentLt A B)) := by
  rfl

/-- Characterization of `SNOLt`. -/
@[grind =]
theorem snoLt_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} :
    SNOLt A B ↔
      SpectralWeakLt A B ∨ (sortedEigenvalues A = sortedEigenvalues B ∧ NilpotentLt A B) :=
  Iff.rfl

/-- Non-strict Spectral and Nilpotent Ordering `A ≼_SN B`: either `SpectralWeakLt A B`, or
`sortedEigenvalues A = sortedEigenvalues B ∧ NilpotentLexLe A B`. -/
def SNOLe {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  SpectralWeakLt A B ∨ (sortedEigenvalues A = sortedEigenvalues B ∧ NilpotentLexLe A B)

/-- Definitional expansion of `SNOLe`. -/
theorem snoLe_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    SNOLe A B =
      (SpectralWeakLt A B ∨ (sortedEigenvalues A = sortedEigenvalues B ∧ NilpotentLexLe A B)) := by
  rfl

/-- Characterization of `SNOLe`. -/
@[grind =]
theorem snoLe_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} :
    SNOLe A B ↔
      SpectralWeakLt A B ∨ (sortedEigenvalues A = sortedEigenvalues B ∧ NilpotentLexLe A B) :=
  Iff.rfl

/-- Two partitions (possibly of different integers) mutually dominating in `PartitionDominanceLe`
have identical `parts` multisets. -/
theorem partitionDominanceLe_antisymm_parts {m₁ m₂ : ℕ}
    {p : Nat.Partition m₁} {q : Nat.Partition m₂}
    (hpq : PartitionDominanceLe p q) (hqp : PartitionDominanceLe q p) :
    p.parts = q.parts := by
  have htake (j : ℕ) :
      ((partitionSortedParts p).take j).sum = ((partitionSortedParts q).take j).sum :=
    le_antisymm (hpq j) (hqp j)
  have hgetD (i : ℕ) : (partitionSortedParts p).getD i 0 = (partitionSortedParts q).getD i 0 := by
    have hsplit (l : List ℕ) : (l.take (i + 1)).sum = (l.take i).sum + l.getD i 0 := by
      rw [List.take_add_one, List.sum_append]
      rcases hlt : l[i]? with _ | a <;> simp [List.getD_eq_getElem?_getD, hlt]
    have h1 := htake (i + 1)
    rw [hsplit (partitionSortedParts p), hsplit (partitionSortedParts q), htake i] at h1
    exact Nat.add_left_cancel h1
  have hle_len {a b : ℕ} (ξ : Nat.Partition a) (η : Nat.Partition b)
      (h : ∀ i, (partitionSortedParts ξ).getD i 0 = (partitionSortedParts η).getD i 0) :
      (partitionSortedParts ξ).length ≤ (partitionSortedParts η).length := by
    by_contra! hlt
    have h1 := h (partitionSortedParts η).length
    have h0 : (partitionSortedParts η).getD (partitionSortedParts η).length 0 = 0 := by simp
    have hpos : 0 < (partitionSortedParts ξ)[(partitionSortedParts η).length] :=
      ξ.parts_pos ((coe_partitionSortedParts ξ) ▸ Multiset.mem_coe.mpr (List.getElem_mem hlt))
    have hx : (partitionSortedParts ξ).getD (partitionSortedParts η).length 0 =
        (partitionSortedParts ξ)[(partitionSortedParts η).length] := by simp [hlt]
    omega
  rw [← coe_partitionSortedParts p, ← coe_partitionSortedParts q, List.ext_getElem (le_antisymm
    (hle_len p q hgetD) (hle_len q p fun i ↦ (hgetD i).symm)) fun i hi₁ hi₂ ↦ by
      simpa [List.getD_eq_getElem?_getD, hi₁, hi₂] using hgetD i]

/-- `NilpotentLt` is irreflexive. -/
@[simp]
theorem nilpotentLt_irrefl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ¬ NilpotentLt A A := by
  rintro ⟨k, _, _, hne⟩
  exact hne rfl

/-- `NilpotentLt` is transitive. -/
theorem nilpotentLt_trans {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℂ}
    (hAB : NilpotentLt A B) (hBC : NilpotentLt B C) : NilpotentLt A C := by
  obtain ⟨k₁, heq₁, hdom₁, hne₁⟩ := hAB
  obtain ⟨k₂, heq₂, hdom₂, hne₂⟩ := hBC
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · refine ⟨k₁, fun j hj ↦ (heq₁ j hj).trans (heq₂ j (hj.trans hlt)), ?_⟩
    rw [← heq₂ k₁ hlt]
    exact ⟨hdom₁, hne₁⟩
  · refine ⟨k₁, fun j hj ↦ (heq₁ j hj).trans (heq₂ j hj),
      fun i ↦ (hdom₁ i).trans (hdom₂ i), fun hparts ↦ hne₁ ?_⟩
    have hBA : PartitionDominanceLe (jordanPartitionAt B k₁).2 (jordanPartitionAt A k₁).2 := by
      refine (partitionDominanceLe_congr_of_parts_eq rfl hparts.symm).mp ?_
      exact hdom₂
    exact partitionDominanceLe_antisymm_parts hdom₁ hBA
  · refine ⟨k₂, fun j hj ↦ (heq₁ j (hj.trans hgt)).trans (heq₂ j hj), ?_⟩
    rw [heq₁ k₂ hgt]
    exact ⟨hdom₂, hne₂⟩

/-- `NilpotentLt` is asymmetric. -/
theorem nilpotentLt_asymm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hAB : NilpotentLt A B) : ¬ NilpotentLt B A :=
  fun hBA ↦ nilpotentLt_irrefl A (nilpotentLt_trans hAB hBA)

/-- `NilpotentLexLe` is reflexive. -/
@[simp]
theorem nilpotentLexLe_refl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : NilpotentLexLe A A :=
  Or.inl fun _ ↦ rfl

/-- `NilpotentLexLe` is transitive. -/
theorem nilpotentLexLe_trans {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℂ}
    (hAB : NilpotentLexLe A B) (hBC : NilpotentLexLe B C) : NilpotentLexLe A C := by
  rcases hAB with heq₁ | hlt₁ <;> rcases hBC with heq₂ | hlt₂
  · exact Or.inl fun k ↦ (heq₁ k).trans (heq₂ k)
  · rcases hlt₂ with ⟨k, heq, hdom⟩
    exact Or.inr ⟨k, fun j hj ↦ (heq₁ j).trans (heq j hj), heq₁ k ▸ hdom⟩
  · rcases hlt₁ with ⟨k, heq, hdom⟩
    exact Or.inr ⟨k, fun j hj ↦ (heq j hj).trans (heq₂ j), heq₂ k ▸ hdom⟩
  · exact Or.inr (nilpotentLt_trans hlt₁ hlt₂)

/-- `SNOLt` is irreflexive. -/
@[simp]
theorem snoLt_irrefl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ¬ SNOLt A A := by
  rintro (h | ⟨_, h⟩)
  · exact strictWeakMajorizes_irrefl _ h
  · exact nilpotentLt_irrefl _ h

/-- `SNOLt` is transitive. -/
theorem snoLt_trans {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℂ}
    (hAB : SNOLt A B) (hBC : SNOLt B C) : SNOLt A C := by
  rcases hAB with hs₁ | ⟨heq₁, hn₁⟩ <;> rcases hBC with hs₂ | ⟨heq₂, hn₂⟩
  · exact Or.inl (spectralWeakLt_trans hs₁ hs₂)
  · rw [SpectralWeakLt, heq₂] at hs₁; exact Or.inl hs₁
  · rw [SpectralWeakLt, ← heq₁] at hs₂; exact Or.inl hs₂
  · exact Or.inr ⟨heq₁.trans heq₂, nilpotentLt_trans hn₁ hn₂⟩

/-- `SNOLt` is asymmetric. -/
theorem snoLt_asymm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hAB : SNOLt A B) : ¬ SNOLt B A :=
  fun hBA ↦ snoLt_irrefl A (snoLt_trans hAB hBA)

/-- `SNOLe` is reflexive. -/
@[simp]
theorem snoLe_refl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : SNOLe A A :=
  Or.inr ⟨rfl, nilpotentLexLe_refl A⟩

/-- `SNOLe` is transitive. -/
theorem snoLe_trans {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℂ}
    (hAB : SNOLe A B) (hBC : SNOLe B C) : SNOLe A C := by
  rcases hAB with hs₁ | ⟨heq₁, hn₁⟩ <;> rcases hBC with hs₂ | ⟨heq₂, hn₂⟩
  · exact Or.inl (spectralWeakLt_trans hs₁ hs₂)
  · rw [SpectralWeakLt, heq₂] at hs₁; exact Or.inl hs₁
  · rw [SpectralWeakLt, ← heq₁] at hs₂; exact Or.inl hs₂
  · exact Or.inr ⟨heq₁.trans heq₂, nilpotentLexLe_trans hn₁ hn₂⟩

end Papers.arxiv_2510_08579

