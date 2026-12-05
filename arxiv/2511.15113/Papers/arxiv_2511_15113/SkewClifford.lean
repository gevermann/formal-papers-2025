module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Rubiano, "Smooth geometry of graded
   skew Clifford algebras", arXiv:2511.15113 (v1), https://arxiv.org/abs/2511.15113. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuantumGroup.QuantumAffineSpace.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.LinearAlgebra.FreeAlgebra
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.FreeAlgebra
import TauCeti.RingTheory.TwoSidedIdeal.Homogeneous

/-!
# Graded Clifford Algebras and Graded Skew Clifford Algebras

This module formalizes under standard Lean axioms the algebraic foundations of graded Clifford
algebras and graded skew Clifford algebras, the universal weighted-free-algebra presentation and
matrix-congruence functoriality of graded Clifford algebras, the two-variable symmetric matrix
pencil and its congruence diagonalization, and the bridge between skew-commutation parameter
matrices and `Matrix.IsMultAntisymmetric`.

## Main declarations

* `IsGradedCliffordAlgebra`, `GradedCliffordAlgebra`, `gradedCliffordGrading`, `cliffordX`,
  `cliffordY`, `GradedCliffordAlgebra.liftAlgHom`, `isGradedCliffordAlgebra_universal`:
  predicate characterizing graded Clifford algebras, canonical universal quotient of
  `FreeAlgebra k (Fin n ⊕ Fin n)` equipped with its descended `ℤ`-grading, universal property, and
  satisfaction of `IsGradedCliffordAlgebra` whenever all matrices are symmetric.
* `congruentMatrices`, `GradedCliffordAlgebra.congruenceAlgEquiv`,
  `linearIndependent_congruentMatrices_iff`: congruence action `P.1ᵀ * M l * P.1` of
  `GL_n(k)` inducing a `ℤ`-grade-preserving `k`-algebra isomorphism of universal graded Clifford
  algebras and preserving `k`-linear independence.
* `example210M`, `isSymm_example210M`, `linearIndependent_example210M`, `example210_rel_x1_sq`,
  `example210_x1_sq_ne_y1`, `example210Congruence`, `isDiag_congruentMatrices_example210`:
  the two-variable symmetric matrix pencil, its defining relations in `GradedCliffordAlgebra`,
  counterexample to `x_2^2 = y_2`, and explicit upper-unitriangular congruence diagonalization for
  every parameter `lam : k` in characteristic not `2`.
* `IsSkewParamMatrix`, `isSkewParamMatrix_iff_isMultAntisymmetric`, `IsMuSymmetric`,
  `muSymmetricSubmodule`, `IsNormalizingSequence`, `IsGradedSkewCliffordAlgebra`,
  `IsGradedCliffordAlgebra.toIsGradedSkewCliffordAlgebra`: multiplicatively antisymmetric parameter
  matrices `μ`, `μ`-symmetric matrices, normalizing sequences, graded skew Clifford algebras, and
  embedding of graded Clifford algebras at `μ = 1`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.15113v1`), Section 2.2:
* `\label{D1110}`: `IsGradedCliffordAlgebra`, `GradedCliffordAlgebra`, `gradedCliffordGrading`,
  `cliffordX`, `cliffordY`, `isGradedCliffordAlgebra_universal`, `congruentMatrices`,
  `GradedCliffordAlgebra.congruenceAlgEquiv`.
* `\label{E1111}`: `example210M`, `isSymm_example210M`, `linearIndependent_example210M`,
  `example210_rel_x0_sq`, `example210_rel_x1_sq`, `example210_x1_sq_ne_y1`,
  `example210_rel_anticomm`, `example210Congruence`, `isDiag_congruentMatrices_example210`.
* `\label{D1112}`: `IsSkewParamMatrix`, `isSkewParamMatrix_iff_isMultAntisymmetric`,
  `IsMuSymmetric`, `muSymmetricSubmodule`.
* `\label{D1114}`: `IsNormalizingSequence`, `IsGradedSkewCliffordAlgebra`,
  `IsGradedCliffordAlgebra.toIsGradedSkewCliffordAlgebra`.

## Formalization Notes

* In `\label{E1111}`, for $M_2 = \mathrm{diag}(0, 1)$, evaluating the defining relation
  $x_i x_j + x_j x_i = \sum_l (M_l)_{ij} y_l$ at $i = j = 2$ gives $2 x_2^2 = y_2$
  (`example210_rel_x1_sq`) rather than $x_2^2 = y_2$ (`example210_x1_sq_ne_y1`).
-/

public section

open scoped Matrix DirectSum

namespace Papers.arxiv_2511_15113

/-! ### 1. Graded Clifford Algebras, Universal Presentation, and Congruence Functoriality -/

section GradedClifford

/-- Predicate asserting that a `ℤ`-graded `k`-algebra `C` with chosen generators `x y : Fin n → C`
is a graded Clifford algebra associated to symmetric matrices
`M : Fin n → Matrix (Fin n) (Fin n) k`: each `M l` is symmetric, `x i` has degree `1`, `y l` has
degree `2` and is central in `C`, `x` and `y` generate `C` as a `k`-algebra, and
`x i * x j + x j * x i = ∑ l, M l i j • y l`. -/
structure IsGradedCliffordAlgebra (k : Type*) {C : Type*} [Field k] [Ring C] [Algebra k C]
    {n : ℕ} (M : Fin n → Matrix (Fin n) (Fin n) k) (𝒜 : ℤ → Submodule k C) [GradedAlgebra 𝒜]
    (x y : Fin n → C) : Prop where
  /-- Every defining matrix `M l` is symmetric. -/
  isSymm : ∀ l : Fin n, (M l).IsSymm
  /-- Every first-order generator `x i` is homogeneous of degree `1`. -/
  x_mem : ∀ i : Fin n, x i ∈ 𝒜 1
  /-- Every second-order generator `y l` is homogeneous of degree `2`. -/
  y_mem : ∀ l : Fin n, y l ∈ 𝒜 2
  /-- The generators `x` and `y` generate `C` as a `k`-algebra. -/
  adjoin_eq_top : Algebra.adjoin k (Set.range x ∪ Set.range y) = ⊤
  /-- Defining anticommutation relations `x i * x j + x j * x i = ∑ l, M l i j • y l`. -/
  anticomm_rel : ∀ i j : Fin n, x i * x j + x j * x i = ∑ l : Fin n, M l i j • y l
  /-- Every generator `y l` lies in the center of `C`. -/
  y_central : ∀ l : Fin n, y l ∈ Subalgebra.center k C

private def genWeight {n : ℕ} : Fin n ⊕ Fin n → ℤ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ 2)

private def wordWeight {n : ℕ} (w : FreeMonoid (Fin n ⊕ Fin n)) : ℤ :=
  (w.toList.map genWeight).sum

private lemma wordWeight_one {n : ℕ} : wordWeight (1 : FreeMonoid (Fin n ⊕ Fin n)) = 0 := by
  simp [wordWeight]

private lemma wordWeight_mul {n : ℕ} (u v : FreeMonoid (Fin n ⊕ Fin n)) :
    wordWeight (u * v) = wordWeight u + wordWeight v := by
  simp [wordWeight, List.sum_append]

private noncomputable def freeBasis (k : Type*) [CommRing k] (n : ℕ) :
    Module.Basis (FreeMonoid (Fin n ⊕ Fin n)) k (FreeAlgebra k (Fin n ⊕ Fin n)) :=
  FreeAlgebra.basisFreeMonoid k (Fin n ⊕ Fin n)

private lemma freeBasis_one (k : Type*) [CommRing k] (n : ℕ) :
    freeBasis k n 1 = 1 := by
  simp [freeBasis, TauCeti.basisFreeMonoid_apply]

private lemma freeBasis_mul (k : Type*) [CommRing k] (n : ℕ)
    (u v : FreeMonoid (Fin n ⊕ Fin n)) :
    freeBasis k n (u * v) = freeBasis k n u * freeBasis k n v := by
  simp [freeBasis, TauCeti.basisFreeMonoid_apply, List.prod_append]

private lemma freeBasis_of (k : Type*) [CommRing k] (n : ℕ) (g : Fin n ⊕ Fin n) :
    freeBasis k n (FreeMonoid.of g) = FreeAlgebra.ι k g := by
  simp [freeBasis, TauCeti.basisFreeMonoid_apply]

/-- Weighted homogeneous piece of degree `d : ℤ` in `FreeAlgebra k (Fin n ⊕ Fin n)`, assigning
degree `1` to `Sum.inl i` and degree `2` to `Sum.inr l`. -/
@[expose] noncomputable def freeCliffordPiece (k : Type*) [CommRing k] (n : ℕ) (d : ℤ) :
    Submodule k (FreeAlgebra k (Fin n ⊕ Fin n)) :=
  Submodule.span k
    (FreeAlgebra.basisFreeMonoid k (Fin n ⊕ Fin n) ''
      {w : FreeMonoid (Fin n ⊕ Fin n) |
        (w.toList.map (Sum.elim (fun _ ↦ (1 : ℤ)) (fun _ ↦ 2))).sum = d})

/-- Multiplicative `ℤ`-grading on `FreeAlgebra k (Fin n ⊕ Fin n)` assigning degree `1` to
`Sum.inl` generators and degree `2` to `Sum.inr` generators. -/
noncomputable instance instGradedMonoidFreeCliffordPiece (k : Type*) [CommRing k] (n : ℕ) :
    SetLike.GradedMonoid (freeCliffordPiece k n) where
  one_mem := by
    rw [← freeBasis_one k n]
    exact Submodule.subset_span ⟨1, wordWeight_one, rfl⟩
  mul_mem i j a b ha hb := by
    have hmul : a * b ∈ freeCliffordPiece k n i * freeCliffordPiece k n j :=
      Submodule.mul_mem_mul ha hb
    refine (?_ : freeCliffordPiece k n i * freeCliffordPiece k n j ≤
      freeCliffordPiece k n (i + j)) hmul
    rw [freeCliffordPiece, freeCliffordPiece, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    change freeBasis k n u * freeBasis k n v ∈ freeCliffordPiece k n (i + j)
    rw [← freeBasis_mul]
    exact Submodule.subset_span ⟨u * v, by
      change wordWeight (u * v) = i + j
      rw [wordWeight_mul]; exact congrArg₂ (· + ·) hu hv, rfl⟩

/-- Internal `ℤ`-graded `k`-algebra structure on `FreeAlgebra k (Fin n ⊕ Fin n)` with generators
in degrees `1` and `2`. -/
noncomputable instance instGradedAlgebraFreeCliffordPiece (k : Type*) [CommRing k] (n : ℕ) :
    GradedAlgebra (freeCliffordPiece k n) :=
  let hint : DirectSum.IsInternal (freeCliffordPiece k n) :=
    Module.Basis.isInternal_span_image_fiber
      (FreeAlgebra.basisFreeMonoid k (Fin n ⊕ Fin n))
      (fun w ↦ (w.toList.map (Sum.elim (fun _ ↦ (1 : ℤ)) (fun _ ↦ 2))).sum)
  hint.gradedAlgebra

private lemma inl_mem_freeCliffordPiece (k : Type*) [CommRing k] {n : ℕ} (i : Fin n) :
    FreeAlgebra.ι k (Sum.inl i : Fin n ⊕ Fin n) ∈ freeCliffordPiece k n 1 := by
  rw [← freeBasis_of]
  exact Submodule.subset_span ⟨FreeMonoid.of (Sum.inl i), by simp, rfl⟩

private lemma inr_mem_freeCliffordPiece (k : Type*) [CommRing k] {n : ℕ} (l : Fin n) :
    FreeAlgebra.ι k (Sum.inr l : Fin n ⊕ Fin n) ∈ freeCliffordPiece k n 2 := by
  rw [← freeBasis_of]
  exact Submodule.subset_span ⟨FreeMonoid.of (Sum.inr l), by simp, rfl⟩

/-- Defining relation set in `FreeAlgebra k (Fin n ⊕ Fin n)` for the graded Clifford algebra
associated to `M : Fin n → Matrix (Fin n) (Fin n) k`: anticommutation relations in degree `2` and
centrality relations for `y` in degrees `3` and `4`. -/
def cliffordRelSet (k : Type*) [CommRing k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) : Set (FreeAlgebra k (Fin n ⊕ Fin n)) :=
  { z | ∃ i j : Fin n,
      z = FreeAlgebra.ι k (Sum.inl i) * FreeAlgebra.ι k (Sum.inl j) +
          FreeAlgebra.ι k (Sum.inl j) * FreeAlgebra.ι k (Sum.inl i) -
          ∑ l : Fin n, M l i j • FreeAlgebra.ι k (Sum.inr l) } ∪
  { z | ∃ l i : Fin n,
      z = FreeAlgebra.ι k (Sum.inr l) * FreeAlgebra.ι k (Sum.inl i) -
          FreeAlgebra.ι k (Sum.inl i) * FreeAlgebra.ι k (Sum.inr l) } ∪
  { z | ∃ l m : Fin n,
      z = FreeAlgebra.ι k (Sum.inr l) * FreeAlgebra.ι k (Sum.inr m) -
          FreeAlgebra.ι k (Sum.inr m) * FreeAlgebra.ι k (Sum.inr l) }

/-- Two-sided ideal of `FreeAlgebra k (Fin n ⊕ Fin n)` generated by `cliffordRelSet k M`. -/
def cliffordTwoSidedIdeal (k : Type*) [CommRing k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) : TwoSidedIdeal (FreeAlgebra k (Fin n ⊕ Fin n)) :=
  TwoSidedIdeal.span (cliffordRelSet k M)

/-- The defining ideal of `GradedCliffordAlgebra` is homogeneous with respect to the weighted
`ℤ`-grading `freeCliffordPiece k n`. -/
theorem isHomogeneous_cliffordIdeal (k : Type*) [CommRing k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) :
    (cliffordTwoSidedIdeal k M).asIdeal.IsHomogeneous (freeCliffordPiece k n) := by
  refine TwoSidedIdeal.homogeneous_span (freeCliffordPiece k n) fun z hz ↦ ?_
  rcases hz with (⟨i, j, rfl⟩ | ⟨l, i, rfl⟩) | ⟨l, m, rfl⟩
  · have h11 : (1 : ℤ) + 1 = 2 := by norm_num
    refine ⟨2, sub_mem (add_mem ?_ ?_) ?_⟩
    · rw [← h11]
      exact SetLike.mul_mem_graded (inl_mem_freeCliffordPiece k i) (inl_mem_freeCliffordPiece k j)
    · rw [← h11]
      exact SetLike.mul_mem_graded (inl_mem_freeCliffordPiece k j) (inl_mem_freeCliffordPiece k i)
    · exact Submodule.sum_mem _ fun l _ ↦
        Submodule.smul_mem _ (M l i j) (inr_mem_freeCliffordPiece k l)
  · have h21 : (2 : ℤ) + 1 = 3 := by norm_num
    have h12 : (1 : ℤ) + 2 = 3 := by norm_num
    refine ⟨3, sub_mem ?_ ?_⟩
    · rw [← h21]
      exact SetLike.mul_mem_graded (inr_mem_freeCliffordPiece k l) (inl_mem_freeCliffordPiece k i)
    · rw [← h12]
      exact SetLike.mul_mem_graded (inl_mem_freeCliffordPiece k i) (inr_mem_freeCliffordPiece k l)
  · have h22 : (2 : ℤ) + 2 = 4 := by norm_num
    refine ⟨4, sub_mem ?_ ?_⟩
    · rw [← h22]
      exact SetLike.mul_mem_graded (inr_mem_freeCliffordPiece k l) (inr_mem_freeCliffordPiece k m)
    · rw [← h22]
      exact SetLike.mul_mem_graded (inr_mem_freeCliffordPiece k m) (inr_mem_freeCliffordPiece k l)

/-- Canonical universal graded Clifford algebra over a field `k` associated to a family of matrices
`M : Fin n → Matrix (Fin n) (Fin n) k`, constructed as the quotient of
`FreeAlgebra k (Fin n ⊕ Fin n)` by the two-sided ideal of anticommutation and centrality
relations. -/
abbrev GradedCliffordAlgebra (k : Type*) [Field k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) : Type _ :=
  FreeAlgebra k (Fin n ⊕ Fin n) ⧸ (cliffordTwoSidedIdeal k M).asIdeal

/-- Canonical surjective quotient `k`-algebra homomorphism from `FreeAlgebra k (Fin n ⊕ Fin n)`
onto `GradedCliffordAlgebra k M`. -/
noncomputable def GradedCliffordAlgebra.mkAlgHom (k : Type*) [Field k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) :
    FreeAlgebra k (Fin n ⊕ Fin n) →ₐ[k] GradedCliffordAlgebra k M :=
  Ideal.Quotient.mkₐ k (cliffordTwoSidedIdeal k M).asIdeal

/-- Descended `ℤ`-grading on `GradedCliffordAlgebra k M` placing `cliffordX` in degree `1` and
`cliffordY` in degree `2`. -/
noncomputable abbrev gradedCliffordGrading (k : Type*) [Field k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) : ℤ → Submodule k (GradedCliffordAlgebra k M) :=
  TauCeti.GradedAlgebra.quotientPiece (freeCliffordPiece k n) (cliffordTwoSidedIdeal k M).asIdeal

/-- Internal `ℤ`-graded `k`-algebra instance on `GradedCliffordAlgebra k M`. -/
noncomputable instance instGradedAlgebraGradedCliffordAlgebra (k : Type*) [Field k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) : GradedAlgebra (gradedCliffordGrading k M) :=
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (freeCliffordPiece k n)
    (cliffordTwoSidedIdeal k M).asIdeal (isHomogeneous_cliffordIdeal k M)

/-- Degree-one canonical generator `x_i` of `GradedCliffordAlgebra k M`. -/
noncomputable def cliffordX (k : Type*) [Field k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) (i : Fin n) : GradedCliffordAlgebra k M :=
  GradedCliffordAlgebra.mkAlgHom k M (FreeAlgebra.ι k (Sum.inl i))

/-- Degree-two central canonical generator `y_l` of `GradedCliffordAlgebra k M`. -/
noncomputable def cliffordY (k : Type*) [Field k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) (l : Fin n) : GradedCliffordAlgebra k M :=
  GradedCliffordAlgebra.mkAlgHom k M (FreeAlgebra.ι k (Sum.inr l))

@[simp, grind =]
theorem GradedCliffordAlgebra.mkAlgHom_ι_inl (k : Type*) [Field k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) (i : Fin n) :
    GradedCliffordAlgebra.mkAlgHom k M (FreeAlgebra.ι k (Sum.inl i)) = cliffordX k M i := by rfl

@[simp, grind =]
theorem GradedCliffordAlgebra.mkAlgHom_ι_inr (k : Type*) [Field k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) (l : Fin n) :
    GradedCliffordAlgebra.mkAlgHom k M (FreeAlgebra.ι k (Sum.inr l)) = cliffordY k M l := by rfl

/-- Surjectivity of `GradedCliffordAlgebra.mkAlgHom`. -/
theorem GradedCliffordAlgebra.mkAlgHom_surjective (k : Type*) [Field k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) :
    Function.Surjective (GradedCliffordAlgebra.mkAlgHom k M) :=
  Ideal.Quotient.mkₐ_surjective k (cliffordTwoSidedIdeal k M).asIdeal

private lemma mkAlgHom_eq_zero_of_mem_relSet {k : Type*} [Field k] {n : ℕ}
    {M : Fin n → Matrix (Fin n) (Fin n) k} {z : FreeAlgebra k (Fin n ⊕ Fin n)}
    (hz : z ∈ cliffordRelSet k M) :
    GradedCliffordAlgebra.mkAlgHom k M z = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span hz))

/-- Every canonical generator `cliffordX k M i` has degree `1` in `GradedCliffordAlgebra k M`. -/
theorem cliffordX_mem_grade_one (k : Type*) [Field k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) (i : Fin n) :
    cliffordX k M i ∈ gradedCliffordGrading k M 1 :=
  TauCeti.GradedAlgebra.mk_mem_quotientPiece (freeCliffordPiece k n)
    (cliffordTwoSidedIdeal k M).asIdeal (inl_mem_freeCliffordPiece k i)

/-- Every canonical generator `cliffordY k M l` has degree `2` in `GradedCliffordAlgebra k M`. -/
theorem cliffordY_mem_grade_two (k : Type*) [Field k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) (l : Fin n) :
    cliffordY k M l ∈ gradedCliffordGrading k M 2 :=
  TauCeti.GradedAlgebra.mk_mem_quotientPiece (freeCliffordPiece k n)
    (cliffordTwoSidedIdeal k M).asIdeal (inr_mem_freeCliffordPiece k l)

/-- Defining anticommutation relation in `GradedCliffordAlgebra k M`. -/
theorem cliffordX_anticomm (k : Type*) [Field k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    cliffordX k M i * cliffordX k M j + cliffordX k M j * cliffordX k M i =
      ∑ l : Fin n, M l i j • cliffordY k M l := by
  have h := mkAlgHom_eq_zero_of_mem_relSet (k := k) (M := M) (Or.inl (Or.inl ⟨i, j, rfl⟩))
  simp only [map_sub, map_add, map_mul, map_sum, map_smul, GradedCliffordAlgebra.mkAlgHom_ι_inl,
    GradedCliffordAlgebra.mkAlgHom_ι_inr] at h
  exact sub_eq_zero.mp h

/-- Commutation between `cliffordY` and `cliffordX` in `GradedCliffordAlgebra k M`. -/
theorem cliffordY_mul_cliffordX (k : Type*) [Field k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) (l i : Fin n) :
    cliffordY k M l * cliffordX k M i = cliffordX k M i * cliffordY k M l := by
  have h := mkAlgHom_eq_zero_of_mem_relSet (k := k) (M := M) (Or.inl (Or.inr ⟨l, i, rfl⟩))
  simp only [map_sub, map_mul, GradedCliffordAlgebra.mkAlgHom_ι_inl,
    GradedCliffordAlgebra.mkAlgHom_ι_inr] at h
  exact sub_eq_zero.mp h

/-- Pairwise commutation among `cliffordY` generators in `GradedCliffordAlgebra k M`. -/
theorem cliffordY_mul_cliffordY (k : Type*) [Field k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) (l m : Fin n) :
    cliffordY k M l * cliffordY k M m = cliffordY k M m * cliffordY k M l := by
  have h := mkAlgHom_eq_zero_of_mem_relSet (k := k) (M := M) (Or.inr ⟨l, m, rfl⟩)
  simp only [map_sub, map_mul, GradedCliffordAlgebra.mkAlgHom_ι_inr] at h
  exact sub_eq_zero.mp h

/-- The canonical generators `cliffordX` and `cliffordY` generate `GradedCliffordAlgebra k M` as a
`k`-algebra. -/
theorem clifford_adjoin_eq_top (k : Type*) [Field k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) :
    Algebra.adjoin k (Set.range (cliffordX k M) ∪ Set.range (cliffordY k M)) = ⊤ := by
  rw [eq_top_iff]
  rintro c -
  obtain ⟨w, rfl⟩ := GradedCliffordAlgebra.mkAlgHom_surjective k M c
  induction w using FreeAlgebra.induction with
  | grade0 r =>
    simpa only [AlgHom.commutes] using
      (Algebra.adjoin k (Set.range (cliffordX k M) ∪ Set.range (cliffordY k M))).algebraMap_mem r
  | grade1 g =>
    rcases g with i | l
    · exact Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)
  | mul a b ha hb =>
    simpa only [map_mul] using Subalgebra.mul_mem _ ha hb
  | add a b ha hb =>
    simpa only [map_add] using Subalgebra.add_mem _ ha hb

/-- Every `cliffordY k M l` belongs to the center of `GradedCliffordAlgebra k M`. -/
theorem cliffordY_mem_center (k : Type*) [Field k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) (l : Fin n) :
    cliffordY k M l ∈ Subalgebra.center k (GradedCliffordAlgebra k M) := by
  rw [Subalgebra.mem_center_iff]
  let Z : Subalgebra k (GradedCliffordAlgebra k M) :=
    { carrier := { a | a * cliffordY k M l = cliffordY k M l * a }
      mul_mem' := fun {a b} ha hb ↦ by
        change (a * b) * cliffordY k M l = cliffordY k M l * (a * b)
        rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
      one_mem' := by change 1 * _ = _ * 1; rw [one_mul, mul_one]
      add_mem' := fun {a b} ha hb ↦ by
        change (a + b) * _ = _ * (a + b)
        rw [add_mul, mul_add, ha, hb]
      zero_mem' := by change 0 * _ = _ * 0; rw [zero_mul, mul_zero]
      algebraMap_mem' := fun r ↦ Algebra.commutes r (cliffordY k M l) }
  have hle : (⊤ : Subalgebra k (GradedCliffordAlgebra k M)) ≤ Z := by
    rw [← clifford_adjoin_eq_top k M, Algebra.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨m, rfl⟩)
    · exact (cliffordY_mul_cliffordX k M l i).symm
    · exact (cliffordY_mul_cliffordY k M l m).symm
  intro a
  exact hle (by trivial : a ∈ (⊤ : Subalgebra k (GradedCliffordAlgebra k M)))

/-- Universal `GradedCliffordAlgebra k M` satisfies `IsGradedCliffordAlgebra` whenever every
matrix `M l` is symmetric. -/
theorem isGradedCliffordAlgebra_universal (k : Type*) [Field k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) (hSymm : ∀ l : Fin n, (M l).IsSymm) :
    IsGradedCliffordAlgebra k M (gradedCliffordGrading k M) (cliffordX k M) (cliffordY k M) where
  isSymm := hSymm
  x_mem := cliffordX_mem_grade_one k M
  y_mem := cliffordY_mem_grade_two k M
  adjoin_eq_top := clifford_adjoin_eq_top k M
  anticomm_rel := cliffordX_anticomm k M
  y_central := cliffordY_mem_center k M

private lemma freeLift_cliffordIdeal_eq_zero {k : Type*} [Field k] {n : ℕ}
    {M : Fin n → Matrix (Fin n) (Fin n) k} {A : Type*} [Ring A] [Algebra k A]
    (x y : Fin n → A)
    (hx : ∀ i j : Fin n, x i * x j + x j * x i = ∑ l : Fin n, M l i j • y l)
    (hyx : ∀ l i : Fin n, y l * x i = x i * y l)
    (hyy : ∀ l m : Fin n, y l * y m = y m * y l)
    (a : FreeAlgebra k (Fin n ⊕ Fin n)) (ha : a ∈ (cliffordTwoSidedIdeal k M).asIdeal) :
    FreeAlgebra.lift k (Sum.elim x y) a = 0 := by
  have ha' : a ∈ cliffordTwoSidedIdeal k M := TwoSidedIdeal.mem_asIdeal.mp ha
  clear ha
  induction ha' using TwoSidedIdeal.span_induction with
  | mem z hz =>
    rcases hz with (⟨i, j, rfl⟩ | ⟨l, i, rfl⟩) | ⟨l, m, rfl⟩
    · simp [hx i j]
    · simp [hyx l i]
    · simp [hyy l m]
  | zero => exact map_zero _
  | add _ _ _ _ hu hv => rw [map_add, hu, hv, add_zero]
  | neg _ _ hu => rw [map_neg, hu, neg_zero]
  | left_absorb _ _ _ hu => rw [map_mul, hu, mul_zero]
  | right_absorb _ _ _ hu => rw [map_mul, hu, zero_mul]

/-- Universal property of `GradedCliffordAlgebra k M`: any families `x y : Fin n → A` in a
`k`-algebra `A` satisfying the anticommutation relations and generatorwise commutation relations for
`y` induce a `k`-algebra homomorphism `GradedCliffordAlgebra k M →ₐ[k] A`. -/
noncomputable def GradedCliffordAlgebra.liftAlgHom {k : Type*} [Field k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) {A : Type*} [Ring A] [Algebra k A]
    (x y : Fin n → A)
    (hx : ∀ i j : Fin n, x i * x j + x j * x i = ∑ l : Fin n, M l i j • y l)
    (hyx : ∀ l i : Fin n, y l * x i = x i * y l)
    (hyy : ∀ l m : Fin n, y l * y m = y m * y l) :
    GradedCliffordAlgebra k M →ₐ[k] A :=
  Ideal.Quotient.liftₐ (cliffordTwoSidedIdeal k M).asIdeal
    (FreeAlgebra.lift k (Sum.elim x y)) (freeLift_cliffordIdeal_eq_zero x y hx hyx hyy)

@[simp, grind =]
theorem GradedCliffordAlgebra.liftAlgHom_cliffordX {k : Type*} [Field k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) {A : Type*} [Ring A] [Algebra k A]
    (x y : Fin n → A)
    (hx : ∀ i j : Fin n, x i * x j + x j * x i = ∑ l : Fin n, M l i j • y l)
    (hyx : ∀ l i : Fin n, y l * x i = x i * y l)
    (hyy : ∀ l m : Fin n, y l * y m = y m * y l) (i : Fin n) :
    GradedCliffordAlgebra.liftAlgHom M x y hx hyx hyy (cliffordX k M i) = x i := by
  have h : GradedCliffordAlgebra.liftAlgHom M x y hx hyx hyy
      (GradedCliffordAlgebra.mkAlgHom k M (FreeAlgebra.ι k (Sum.inl i))) =
      FreeAlgebra.lift k (Sum.elim x y) (FreeAlgebra.ι k (Sum.inl i)) :=
    Ideal.Quotient.lift_mk (cliffordTwoSidedIdeal k M).asIdeal _ _
  exact h.trans (by simp)

@[simp, grind =]
theorem GradedCliffordAlgebra.liftAlgHom_cliffordY {k : Type*} [Field k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) {A : Type*} [Ring A] [Algebra k A]
    (x y : Fin n → A)
    (hx : ∀ i j : Fin n, x i * x j + x j * x i = ∑ l : Fin n, M l i j • y l)
    (hyx : ∀ l i : Fin n, y l * x i = x i * y l)
    (hyy : ∀ l m : Fin n, y l * y m = y m * y l) (l : Fin n) :
    GradedCliffordAlgebra.liftAlgHom M x y hx hyx hyy (cliffordY k M l) = y l := by
  have h : GradedCliffordAlgebra.liftAlgHom M x y hx hyx hyy
      (GradedCliffordAlgebra.mkAlgHom k M (FreeAlgebra.ι k (Sum.inr l))) =
      FreeAlgebra.lift k (Sum.elim x y) (FreeAlgebra.ι k (Sum.inr l)) :=
    Ideal.Quotient.lift_mk (cliffordTwoSidedIdeal k M).asIdeal _ _
  exact h.trans (by simp)

/-- Two `k`-algebra homomorphisms out of `GradedCliffordAlgebra k M` are equal if they agree on all
`cliffordX` and `cliffordY` generators. -/
@[ext]
theorem GradedCliffordAlgebra.algHom_ext {k : Type*} [Field k] {n : ℕ}
    {M : Fin n → Matrix (Fin n) (Fin n) k} {A : Type*} [Ring A] [Algebra k A]
    {f g : GradedCliffordAlgebra k M →ₐ[k] A}
    (hx : ∀ i : Fin n, f (cliffordX k M i) = g (cliffordX k M i))
    (hy : ∀ l : Fin n, f (cliffordY k M l) = g (cliffordY k M l)) : f = g := by
  refine Ideal.Quotient.algHom_ext k (FreeAlgebra.hom_ext (funext fun s ↦ ?_))
  rcases s with i | l
  · exact hx i
  · exact hy l

/-- Congruence action of an invertible matrix `P : GL_n(k)` on a family of `n × n` matrices:
`(congruentMatrices P M l) = P.1ᵀ * M l * P.1`. -/
def congruentMatrices {k : Type*} [CommRing k] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) k) (M : Fin n → Matrix (Fin n) (Fin n) k)
    (l : Fin n) : Matrix (Fin n) (Fin n) k :=
  P.1ᵀ * M l * P.1

@[simp, grind =]
theorem congruentMatrices_apply {k : Type*} [CommRing k] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) k) (M : Fin n → Matrix (Fin n) (Fin n) k)
    (l i j : Fin n) :
    congruentMatrices P M l i j = ∑ r : Fin n, ∑ s : Fin n, P.1 r i * M l r s * P.1 s j := by
  simp only [congruentMatrices, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma congruentMatrices_inv {k : Type*} [CommRing k] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) k) (M : Fin n → Matrix (Fin n) (Fin n) k) :
    congruentMatrices P⁻¹ (congruentMatrices P M) = M := by
  have hQP : (P⁻¹).1ᵀ * P.1ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.transpose_one]
  have hPQ : P.1 * (P⁻¹).1 = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  funext l
  simp only [congruentMatrices]
  calc
    (P⁻¹).1ᵀ * (P.1ᵀ * M l * P.1) * (P⁻¹).1
        = ((P⁻¹).1ᵀ * P.1ᵀ) * M l * (P.1 * (P⁻¹).1) := by simp only [Matrix.mul_assoc]
    _ = M l := by rw [hQP, hPQ, Matrix.one_mul, Matrix.mul_one]

/-- Congruence by `P : GL_n(k)` preserves matrix symmetry. -/
theorem isSymm_congruentMatrices {k : Type*} [CommRing k] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) k) {M : Fin n → Matrix (Fin n) (Fin n) k}
    (hSymm : ∀ l : Fin n, (M l).IsSymm) (l : Fin n) :
    (congruentMatrices P M l).IsSymm := by
  rw [Matrix.IsSymm, congruentMatrices, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (hSymm l).eq, Matrix.mul_assoc]

/-- Congruence by `P : GL_n(k)` preserves `k`-linear independence of a matrix family. -/
theorem linearIndependent_congruentMatrices_iff {k : Type*} [CommRing k] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) k) (M : Fin n → Matrix (Fin n) (Fin n) k) :
    LinearIndependent k (congruentMatrices P M) ↔ LinearIndependent k M := by
  have haux : ∀ (Q : Matrix.GeneralLinearGroup (Fin n) k)
      (N : Fin n → Matrix (Fin n) (Fin n) k),
      LinearIndependent k N → LinearIndependent k (congruentMatrices Q N) := by
    intro Q N hN
    rw [Fintype.linearIndependent_iff] at hN ⊢
    intro c hc
    apply hN c
    have hsum : Q.1ᵀ * (∑ l : Fin n, c l • N l) * Q.1 = 0 := by
      rw [Matrix.mul_sum, Finset.sum_mul]
      simpa only [congruentMatrices, Matrix.mul_smul, Matrix.smul_mul] using hc
    have hQP : (Q⁻¹).1ᵀ * Q.1ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.transpose_one]
    have hPQ : Q.1 * (Q⁻¹).1 = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc
      ∑ l : Fin n, c l • N l
          = ((Q⁻¹).1ᵀ * Q.1ᵀ) * (∑ l : Fin n, c l • N l) * (Q.1 * (Q⁻¹).1) := by
            rw [hQP, hPQ, Matrix.one_mul, Matrix.mul_one]
      _ = (Q⁻¹).1ᵀ * (Q.1ᵀ * (∑ l : Fin n, c l • N l) * Q.1) * (Q⁻¹).1 := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hsum, Matrix.mul_zero, Matrix.zero_mul]
  refine ⟨fun h ↦ ?_, haux P M⟩
  have h' := haux P⁻¹ (congruentMatrices P M) h
  rwa [congruentMatrices_inv P M] at h'

private noncomputable def congruenceForwardHom {k : Type*} [Field k] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) k) (M : Fin n → Matrix (Fin n) (Fin n) k) :
    GradedCliffordAlgebra k (congruentMatrices P M) →ₐ[k] GradedCliffordAlgebra k M :=
  GradedCliffordAlgebra.liftAlgHom (congruentMatrices P M)
    (fun i ↦ ∑ r : Fin n, P.1 r i • cliffordX k M r)
    (cliffordY k M)
    (fun i j ↦ by
      have hterm : ∀ a b : Fin n,
          (∑ r : Fin n, P.1 r a • cliffordX k M r) * (∑ s : Fin n, P.1 s b • cliffordX k M s) =
            ∑ r : Fin n, ∑ s : Fin n,
              (P.1 r a * P.1 s b) • (cliffordX k M r * cliffordX k M s) := by
        intro a b
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [hterm i j, hterm j i]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun s r ↦ (P.1 s j * P.1 r i) • (cliffordX k M s * cliffordX k M r))]
      rw [← Finset.sum_add_distrib]
      have h1 :
          (∑ r : Fin n, ((∑ s : Fin n, (P.1 r i * P.1 s j) • (cliffordX k M r * cliffordX k M s)) +
              ∑ s : Fin n, (P.1 s j * P.1 r i) • (cliffordX k M s * cliffordX k M r))) =
            ∑ r : Fin n, ∑ s : Fin n,
              (P.1 r i * P.1 s j) •
                (cliffordX k M r * cliffordX k M s + cliffordX k M s * cliffordX k M r) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [mul_comm (P.1 s j) (P.1 r i), smul_add]
      rw [h1]
      simp_rw [cliffordX_anticomm, Finset.smul_sum, smul_smul]
      calc
        ∑ r : Fin n, ∑ s : Fin n, ∑ l : Fin n,
            (P.1 r i * P.1 s j * M l r s) • cliffordY k M l
            = ∑ r : Fin n, ∑ l : Fin n, ∑ s : Fin n,
                (P.1 r i * P.1 s j * M l r s) • cliffordY k M l := by
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
        _ = ∑ l : Fin n, ∑ r : Fin n, ∑ s : Fin n,
              (P.1 r i * P.1 s j * M l r s) • cliffordY k M l := Finset.sum_comm
        _ = ∑ l : Fin n, congruentMatrices P M l i j • cliffordY k M l := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [congruentMatrices_apply, Finset.sum_smul]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              congr 1
              ring)
    (fun l i ↦ by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_smul_comm, smul_mul_assoc, cliffordY_mul_cliffordX])
    (cliffordY_mul_cliffordY k M)

/-- Canonical `k`-algebra isomorphism
`GradedCliffordAlgebra k (congruentMatrices P M) ≃ₐ[k] GradedCliffordAlgebra k M` induced by an
invertible matrix `P : GL_n(k)`, sending `cliffordX i ↦ ∑ r, P.1 r i • cliffordX r` and
fixing `cliffordY l`. -/
noncomputable def GradedCliffordAlgebra.congruenceAlgEquiv {k : Type*} [Field k] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) k) (M : Fin n → Matrix (Fin n) (Fin n) k) :
    GradedCliffordAlgebra k (congruentMatrices P M) ≃ₐ[k] GradedCliffordAlgebra k M := by
  have heq := congruentMatrices_inv P M
  let invHom : GradedCliffordAlgebra k M →ₐ[k] GradedCliffordAlgebra k (congruentMatrices P M) :=
    GradedCliffordAlgebra.liftAlgHom M
      (fun r ↦ ∑ i : Fin n, (P⁻¹).1 i r • cliffordX k (congruentMatrices P M) i)
      (cliffordY k (congruentMatrices P M))
      (fun r s ↦ by
        have hrel := cliffordX_anticomm k (congruentMatrices P⁻¹ (congruentMatrices P M)) r s
        have hfwd := (congruenceForwardHom P⁻¹ (congruentMatrices P M)).congr_arg hrel
        simp only [map_add, map_mul, map_sum, map_smul, congruenceForwardHom,
          GradedCliffordAlgebra.liftAlgHom_cliffordX,
          GradedCliffordAlgebra.liftAlgHom_cliffordY] at hfwd
        simpa only [heq] using hfwd)
      (fun l r ↦ by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_smul_comm, smul_mul_assoc, cliffordY_mul_cliffordX])
      (cliffordY_mul_cliffordY k (congruentMatrices P M))
  refine AlgEquiv.ofAlgHom (congruenceForwardHom P M) invHom ?_ ?_
  · refine GradedCliffordAlgebra.algHom_ext (fun r ↦ ?_) (fun l ↦ ?_)
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, invHom, congruenceForwardHom,
        GradedCliffordAlgebra.liftAlgHom_cliffordX, map_sum, map_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hPQ : P.1 * (P⁻¹).1 = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc
        ∑ s : Fin n, ∑ i : Fin n, ((P⁻¹).1 i r * P.1 s i) • cliffordX k M s
            = ∑ s : Fin n, (∑ i : Fin n, P.1 s i * (P⁻¹).1 i r) • cliffordX k M s := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [← Finset.sum_smul]
              exact congrArg (· • _) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
        _ = ∑ s : Fin n, ((P.1 * (P⁻¹).1) s r) • cliffordX k M s := rfl
        _ = cliffordX k M r := by rw [hPQ]; simp [Matrix.one_apply]
    · simp [invHom, congruenceForwardHom]
  · refine GradedCliffordAlgebra.algHom_ext (fun i ↦ ?_) (fun l ↦ ?_)
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, invHom, congruenceForwardHom,
        GradedCliffordAlgebra.liftAlgHom_cliffordX, map_sum, map_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hQP : (P⁻¹).1 * P.1 = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      calc
        ∑ j : Fin n, ∑ r : Fin n, (P.1 r i * (P⁻¹).1 j r) • cliffordX k (congruentMatrices P M) j
            = ∑ j : Fin n, (∑ r : Fin n, (P⁻¹).1 j r * P.1 r i) •
                cliffordX k (congruentMatrices P M) j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Finset.sum_smul]
              exact congrArg (· • _) (Finset.sum_congr rfl fun r _ ↦ mul_comm _ _)
        _ = ∑ j : Fin n, (((P⁻¹).1 * P.1) j i) • cliffordX k (congruentMatrices P M) j := rfl
        _ = cliffordX k (congruentMatrices P M) i := by rw [hQP]; simp [Matrix.one_apply]
    · simp [invHom, congruenceForwardHom]

@[simp, grind =]
theorem GradedCliffordAlgebra.congruenceAlgEquiv_cliffordX {k : Type*} [Field k] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) k) (M : Fin n → Matrix (Fin n) (Fin n) k) (i : Fin n) :
    GradedCliffordAlgebra.congruenceAlgEquiv P M
        (cliffordX k (congruentMatrices P M) i) =
      ∑ r : Fin n, P.1 r i • cliffordX k M r := by
  change congruenceForwardHom P M (cliffordX k (congruentMatrices P M) i) = _
  exact GradedCliffordAlgebra.liftAlgHom_cliffordX _ _ _ _ _ _ i

@[simp, grind =]
theorem GradedCliffordAlgebra.congruenceAlgEquiv_cliffordY {k : Type*} [Field k] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) k) (M : Fin n → Matrix (Fin n) (Fin n) k) (l : Fin n) :
    GradedCliffordAlgebra.congruenceAlgEquiv P M
        (cliffordY k (congruentMatrices P M) l) =
      cliffordY k M l := by
  change congruenceForwardHom P M (cliffordY k (congruentMatrices P M) l) = _
  exact GradedCliffordAlgebra.liftAlgHom_cliffordY _ _ _ _ _ _ l

/-- `GradedCliffordAlgebra.congruenceAlgEquiv` preserves every homogeneous piece of the canonical
`ℤ`-grading. -/
theorem GradedCliffordAlgebra.congruenceAlgEquiv_mem_grade {k : Type*} [Field k] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) k) (M : Fin n → Matrix (Fin n) (Fin n) k)
    {d : ℤ} {a : GradedCliffordAlgebra k (congruentMatrices P M)}
    (ha : a ∈ gradedCliffordGrading k (congruentMatrices P M) d) :
    GradedCliffordAlgebra.congruenceAlgEquiv P M a ∈ gradedCliffordGrading k M d := by
  obtain ⟨u, hu, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff
    (freeCliffordPiece k n) (cliffordTwoSidedIdeal k (congruentMatrices P M)).asIdeal).mp ha
  refine Submodule.span_induction
    (p := fun u _ ↦ GradedCliffordAlgebra.congruenceAlgEquiv P M
      (Ideal.Quotient.mk (cliffordTwoSidedIdeal k (congruentMatrices P M)).asIdeal u) ∈
      gradedCliffordGrading k M d) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨w, rfl, rfl⟩
    change GradedCliffordAlgebra.congruenceAlgEquiv P M
      (GradedCliffordAlgebra.mkAlgHom k (congruentMatrices P M) (freeBasis k n w)) ∈ _
    rw [freeBasis, TauCeti.basisFreeMonoid_apply]
    suffices ∀ L : List (Fin n ⊕ Fin n),
        GradedCliffordAlgebra.congruenceAlgEquiv P M
          (GradedCliffordAlgebra.mkAlgHom k (congruentMatrices P M)
            (L.map (FreeAlgebra.ι k)).prod) ∈
          gradedCliffordGrading k M (L.map genWeight).sum from this w.toList
    intro L
    induction L with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil, map_one]
      exact SetLike.GradedOne.one_mem
    | cons g tl ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul]
      refine SetLike.mul_mem_graded ?_ ih
      rcases g with i | l
      · simp only [genWeight, Sum.elim_inl, GradedCliffordAlgebra.mkAlgHom_ι_inl,
          GradedCliffordAlgebra.congruenceAlgEquiv_cliffordX]
        exact Submodule.sum_mem _ fun r _ ↦
          Submodule.smul_mem _ _ (cliffordX_mem_grade_one k M r)
      · simp only [genWeight, Sum.elim_inr, GradedCliffordAlgebra.mkAlgHom_ι_inr,
          GradedCliffordAlgebra.congruenceAlgEquiv_cliffordY]
        exact cliffordY_mem_grade_two k M l
  · rw [map_zero, map_zero]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [map_add, map_add]
    exact add_mem hx hy
  · intro r x _ hx
    change GradedCliffordAlgebra.congruenceAlgEquiv P M
      (GradedCliffordAlgebra.mkAlgHom k (congruentMatrices P M) (r • x)) ∈ _
    rw [map_smul, map_smul]
    exact Submodule.smul_mem _ r hx

end GradedClifford

/-! ### 2. Two-Variable Symmetric Pencil and Congruence Diagonalization -/

section Example210

/-- The two-variable symmetric matrix family `M_1 = [[2, lam], [lam, 0]]`,
`M_2 = [[0, 0], [0, 1]]` over a ring `k`. -/
def example210M (k : Type*) [Ring k] (lam : k) : Fin 2 → Matrix (Fin 2) (Fin 2) k
  | 0 => Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 2
      | 0, 1 => lam
      | 1, 0 => lam
      | 1, 1 => 0
  | 1 => Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 0
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => 1

/-- Both matrices in `example210M k lam` are symmetric for every `lam : k`. -/
theorem isSymm_example210M (k : Type*) [Ring k] (lam : k) (l : Fin 2) :
    (example210M k lam l).IsSymm := by
  ext i j
  fin_cases l <;> fin_cases i <;> fin_cases j <;> rfl

/-- Over a field of characteristic not `2`, the two matrices `example210M k lam 0` and
`example210M k lam 1` are linearly independent for every `lam : k`. -/
theorem linearIndependent_example210M (k : Type*) [Field k] [NeZero (2 : k)] (lam : k) :
    LinearIndependent k (example210M k lam) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h00 := congr_arg (fun A : Matrix (Fin 2) (Fin 2) k ↦ A 0 0) hc
  have h11 := congr_arg (fun A : Matrix (Fin 2) (Fin 2) k ↦ A 1 1) hc
  simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
    example210M, Matrix.of_apply, smul_eq_mul, mul_zero, add_zero, mul_one, zero_add] at h00 h11
  have hc0 : c 0 = 0 := (mul_eq_zero.mp h00).resolve_right (NeZero.ne (2 : k))
  intro l
  fin_cases l
  · exact hc0
  · exact h11

/-- First diagonal relation `2 • x_0 ^ 2 = 2 • y_0` in
`GradedCliffordAlgebra k (example210M k lam)`. -/
theorem example210_rel_x0_sq (k : Type*) [Field k] (lam : k) :
    2 • cliffordX k (example210M k lam) 0 ^ 2 = 2 • cliffordY k (example210M k lam) 0 := by
  have h := cliffordX_anticomm k (example210M k lam) 0 0
  simp only [Fin.sum_univ_two, example210M, Matrix.of_apply, zero_smul, add_zero] at h
  rw [sq, two_nsmul, h, two_smul, two_nsmul]

/-- In characteristic not `2`, `x_0 ^ 2 = y_0` in
`GradedCliffordAlgebra k (example210M k lam)`. -/
theorem example210_x0_sq_eq_y0 (k : Type*) [Field k] [NeZero (2 : k)] (lam : k) :
    cliffordX k (example210M k lam) 0 ^ 2 = cliffordY k (example210M k lam) 0 := by
  have h := cliffordX_anticomm k (example210M k lam) 0 0
  simp only [Fin.sum_univ_two, example210M, Matrix.of_apply, zero_smul, add_zero] at h
  have hlhs : cliffordX k (example210M k lam) 0 * cliffordX k (example210M k lam) 0 +
      cliffordX k (example210M k lam) 0 * cliffordX k (example210M k lam) 0 =
      (2 : k) • cliffordX k (example210M k lam) 0 ^ 2 := by
    rw [sq, two_smul]
  rw [hlhs] at h
  have hinv := congrArg ((2 : k)⁻¹ • ·) h
  simpa only [inv_smul_smul₀ (NeZero.ne (2 : k))] using hinv

/-- Second diagonal relation `2 • x_1 ^ 2 = y_1` in
`GradedCliffordAlgebra k (example210M k lam)`. -/
theorem example210_rel_x1_sq (k : Type*) [Field k] (lam : k) :
    2 • cliffordX k (example210M k lam) 1 ^ 2 = cliffordY k (example210M k lam) 1 := by
  have h := cliffordX_anticomm k (example210M k lam) 1 1
  simp only [Fin.sum_univ_two, example210M, Matrix.of_apply, zero_smul, one_smul, zero_add] at h
  rwa [sq, two_nsmul]

/-- Counterexample to the printed identity `x_2^2 = y_2`: over every field `k` and for every
parameter `lam : k`, `x_1 ^ 2 ≠ y_1` in `GradedCliffordAlgebra k (example210M k lam)`. -/
theorem example210_x1_sq_ne_y1 (k : Type*) [Field k] (lam : k) :
    cliffordX k (example210M k lam) 1 ^ 2 ≠ cliffordY k (example210M k lam) 1 := by
  let ev : GradedCliffordAlgebra k (example210M k lam) →ₐ[k] k :=
    GradedCliffordAlgebra.liftAlgHom (example210M k lam)
      (fun i ↦ if i = 0 then 0 else 1)
      (fun l ↦ if l = 0 then 0 else 2)
      (fun i j ↦ by
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
            Fin.sum_univ_two, example210M, Matrix.of_apply, smul_eq_mul] <;> ring)
      (fun l i ↦ mul_comm _ _)
      (fun l m ↦ mul_comm _ _)
  intro hEq
  have hev := congrArg ev hEq
  simp only [ev, map_pow, GradedCliffordAlgebra.liftAlgHom_cliffordX,
    GradedCliffordAlgebra.liftAlgHom_cliffordY, Fin.isValue, one_ne_zero, ↓reduceIte,
    one_pow] at hev
  have h10 : (1 : k) = 0 := by
    have h2 : (1 : k) + 1 = 1 + 0 := by rw [← one_add_one_eq_two] at hev; simpa using hev.symm
    exact add_left_cancel h2
  exact one_ne_zero h10

/-- Off-diagonal anticommutation relation `x_0 * x_1 + x_1 * x_0 = lam • y_0` in
`GradedCliffordAlgebra k (example210M k lam)`. -/
theorem example210_rel_anticomm (k : Type*) [Field k] (lam : k) :
    cliffordX k (example210M k lam) 0 * cliffordX k (example210M k lam) 1 +
      cliffordX k (example210M k lam) 1 * cliffordX k (example210M k lam) 0 =
      lam • cliffordY k (example210M k lam) 0 := by
  have h := cliffordX_anticomm k (example210M k lam) 0 1
  simpa only [Fin.sum_univ_two, example210M, Matrix.of_apply, zero_smul, add_zero] using h

/-- Off-diagonal anticommutation relation `x_0 * x_1 + x_1 * x_0 = lam • x_0 ^ 2` in characteristic
not `2`. -/
theorem example210_rel_anticomm_sq (k : Type*) [Field k] [NeZero (2 : k)] (lam : k) :
    cliffordX k (example210M k lam) 0 * cliffordX k (example210M k lam) 1 +
      cliffordX k (example210M k lam) 1 * cliffordX k (example210M k lam) 0 =
      lam • cliffordX k (example210M k lam) 0 ^ 2 := by
  rw [example210_rel_anticomm, example210_x0_sq_eq_y0]

/-- Upper-unitriangular invertible matrix `[[1, -lam / 2], [0, 1]]` in `GL_2(k)`, used to
diagonalize `example210M k lam` by congruence when `2 ≠ 0`. -/
noncomputable def example210Congruence {k : Type*} [Field k] (lam : k) :
    Matrix.GeneralLinearGroup (Fin 2) k where
  val := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => -lam / 2
    | 1, 0 => 0
    | 1, 1 => 1
  inv := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => lam / 2
    | 1, 0 => 0
    | 1, 1 => 1
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte] <;>
      ring
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte] <;>
      ring

/-- Applying `example210Congruence lam` simultaneously diagonalizes both matrices of
`example210M k lam` and preserves their `k`-linear independence for every `lam : k`. -/
theorem isDiag_congruentMatrices_example210 {k : Type*} [Field k] [NeZero (2 : k)] (lam : k) :
    (∀ l : Fin 2, (congruentMatrices (example210Congruence lam) (example210M k lam) l).IsDiag) ∧
      LinearIndependent k (congruentMatrices (example210Congruence lam) (example210M k lam)) := by
  refine ⟨fun l i j hij ↦ ?_,
    (linearIndependent_congruentMatrices_iff (example210Congruence lam)
      (example210M k lam)).mpr (linearIndependent_example210M k lam)⟩
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  fin_cases l <;> fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | (simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, congruentMatrices_apply, Fin.sum_univ_two,
        example210Congruence, example210M, Matrix.of_apply]; field_simp [h2]; ring)

end Example210

/-! ### 3. `μ`-Symmetric Matrices, Normalizing Sequences, and Graded Skew Clifford Algebras -/

section SkewCliffordDefs

/-- Predicate stating that `μ : Matrix (Fin n) (Fin n) k` is a skew-commutation parameter matrix:
all entries are units, `μ i j * μ j i = 1` for `i ≠ j`, and `μ i i = 1` on the diagonal. -/
@[expose] def IsSkewParamMatrix {k : Type*} [CommRing k] {n : ℕ}
    (μ : Matrix (Fin n) (Fin n) k) : Prop :=
  (∀ i j : Fin n, IsUnit (μ i j)) ∧
    (∀ i j : Fin n, i ≠ j → μ i j * μ j i = 1) ∧
    (∀ i : Fin n, μ i i = 1)

/-- Definitional unfolding of `IsSkewParamMatrix`. -/
theorem isSkewParamMatrix_def {k : Type*} [CommRing k] {n : ℕ} (μ : Matrix (Fin n) (Fin n) k) :
    IsSkewParamMatrix μ =
      ((∀ i j : Fin n, IsUnit (μ i j)) ∧
        (∀ i j : Fin n, i ≠ j → μ i j * μ j i = 1) ∧
        (∀ i : Fin n, μ i i = 1)) := rfl

@[simp, grind =]
theorem isSkewParamMatrix_iff {k : Type*} [CommRing k] {n : ℕ} (μ : Matrix (Fin n) (Fin n) k) :
    IsSkewParamMatrix μ ↔
      (∀ i j : Fin n, IsUnit (μ i j)) ∧
        (∀ i j : Fin n, i ≠ j → μ i j * μ j i = 1) ∧
        (∀ i : Fin n, μ i i = 1) := Iff.rfl

/-- Every entry of a skew parameter matrix is a unit. -/
theorem IsSkewParamMatrix.isUnit {k : Type*} [CommRing k] {n : ℕ}
    {μ : Matrix (Fin n) (Fin n) k} (h : IsSkewParamMatrix μ) (i j : Fin n) :
    IsUnit (μ i j) := h.1 i j

/-- Diagonal entries of a skew parameter matrix equal `1`. -/
theorem IsSkewParamMatrix.diag_eq_one {k : Type*} [CommRing k] {n : ℕ}
    {μ : Matrix (Fin n) (Fin n) k} (h : IsSkewParamMatrix μ) (i : Fin n) :
    μ i i = 1 := h.2.2 i

/-- For all indices `i, j : Fin n` (both diagonal and off-diagonal), `μ i j * μ j i = 1`. -/
theorem IsSkewParamMatrix.mul_symm {k : Type*} [CommRing k] {n : ℕ}
    {μ : Matrix (Fin n) (Fin n) k} (h : IsSkewParamMatrix μ) (i j : Fin n) :
    μ i j * μ j i = 1 := by
  by_cases hij : i = j
  · subst hij; rw [h.diag_eq_one, mul_one]
  · exact h.2.1 i j hij

/-- Over a nontrivial commutative ring, every entry of a skew parameter matrix is nonzero. -/
theorem IsSkewParamMatrix.ne_zero {k : Type*} [CommRing k] [Nontrivial k] {n : ℕ}
    {μ : Matrix (Fin n) (Fin n) k} (h : IsSkewParamMatrix μ) (i j : Fin n) :
    μ i j ≠ 0 := (h.isUnit i j).ne_zero

/-- The all-ones matrix `fun _ _ ↦ 1` is a skew parameter matrix. -/
theorem isSkewParamMatrix_one {k : Type*} [CommRing k] {n : ℕ} :
    IsSkewParamMatrix (fun _ _ : Fin n ↦ (1 : k)) :=
  ⟨fun _ _ ↦ isUnit_one, fun _ _ _ ↦ mul_one 1, fun _ ↦ rfl⟩

/-- A matrix `M : Matrix (Fin n) (Fin n) k` is `μ`-symmetric if `M i j = μ i j * M j i` for all
`i, j : Fin n`. -/
@[expose] def IsMuSymmetric {k : Type*} [CommRing k] {n : ℕ}
    (μ M : Matrix (Fin n) (Fin n) k) : Prop :=
  ∀ i j : Fin n, M i j = μ i j * M j i

/-- Definitional unfolding of `IsMuSymmetric`. -/
theorem isMuSymmetric_def {k : Type*} [CommRing k] {n : ℕ} (μ M : Matrix (Fin n) (Fin n) k) :
    IsMuSymmetric μ M = (∀ i j : Fin n, M i j = μ i j * M j i) := rfl

@[simp, grind =]
theorem isMuSymmetric_iff {k : Type*} [CommRing k] {n : ℕ} (μ M : Matrix (Fin n) (Fin n) k) :
    IsMuSymmetric μ M ↔ ∀ i j : Fin n, M i j = μ i j * M j i := Iff.rfl

/-- The `k`-submodule `M^μ(n, k)` of `μ`-symmetric `n × n` matrices over `k`. -/
def muSymmetricSubmodule (k : Type*) [CommRing k] (n : ℕ)
    (μ : Matrix (Fin n) (Fin n) k) : Submodule k (Matrix (Fin n) (Fin n) k) where
  carrier := { M | IsMuSymmetric μ M }
  zero_mem' i j := by simp
  add_mem' {A B} hA hB i j := by
    simp only [Matrix.add_apply]
    rw [hA i j, hB i j, mul_add]
  smul_mem' r A hA i j := by
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [hA i j]
    ring

@[simp, grind =]
theorem mem_muSymmetricSubmodule_iff {k : Type*} [CommRing k] {n : ℕ}
    {μ M : Matrix (Fin n) (Fin n) k} :
    M ∈ muSymmetricSubmodule k n μ ↔ IsMuSymmetric μ M := by rfl

/-- Every diagonal matrix is `μ`-symmetric whenever `μ` has `1`s on its diagonal. -/
theorem isMuSymmetric_of_isDiag {k : Type*} [CommRing k] {n : ℕ}
    {μ M : Matrix (Fin n) (Fin n) k} (hμ : ∀ i : Fin n, μ i i = 1) (hM : M.IsDiag) :
    IsMuSymmetric μ M := by
  intro i j
  by_cases hij : i = j
  · subst hij; rw [hμ i, one_mul]
  · rw [hM hij, hM (Ne.symm hij), mul_zero]

/-- For the all-ones parameter matrix `fun _ _ ↦ 1`, `μ`-symmetry coincides with `Matrix.IsSymm`. -/
theorem isMuSymmetric_one_iff_isSymm {k : Type*} [CommRing k] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) k) :
    IsMuSymmetric (fun _ _ : Fin n ↦ (1 : k)) M ↔ M.IsSymm := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h i j ↦ ?_⟩
  · simpa only [Matrix.transpose_apply, one_mul] using h j i
  · rw [one_mul, ← h.apply i j]

/-- Predicate stating that `y' : Fin n → C` is a normalizing sequence in a ring `C`: for every
`m : Fin n` and `c : C`, `y' m` is normal modulo the two-sided ideal generated by `{y' j | j < m}`,
meaning there exist `d₁ d₂ : C` with `c * y' m - y' m * d₁` and `y' m * c - d₂ * y' m` in that
two-sided ideal. -/
@[expose] def IsNormalizingSequence (C : Type*) [Ring C] {n : ℕ} (y' : Fin n → C) : Prop :=
  ∀ (m : Fin n) (c : C), ∃ d₁ d₂ : C,
    c * y' m - y' m * d₁ ∈ TwoSidedIdeal.span (y' '' {j : Fin n | j < m}) ∧
      y' m * c - d₂ * y' m ∈ TwoSidedIdeal.span (y' '' {j : Fin n | j < m})

/-- Definitional unfolding of `IsNormalizingSequence`. -/
theorem isNormalizingSequence_def (C : Type*) [Ring C] {n : ℕ} (y' : Fin n → C) :
    IsNormalizingSequence C y' =
      ∀ (m : Fin n) (c : C), ∃ d₁ d₂ : C,
        c * y' m - y' m * d₁ ∈ TwoSidedIdeal.span (y' '' {j : Fin n | j < m}) ∧
          y' m * c - d₂ * y' m ∈ TwoSidedIdeal.span (y' '' {j : Fin n | j < m}) := rfl

/-- Any sequence of individually normal elements (`C * y' m = y' m * C` on both sides) is a
normalizing sequence. -/
theorem isNormalizingSequence_of_normal {C : Type*} [Ring C] {n : ℕ} {y' : Fin n → C}
    (hnorm : ∀ (m : Fin n) (c : C), ∃ d₁ d₂ : C, c * y' m = y' m * d₁ ∧ y' m * c = d₂ * y' m) :
    IsNormalizingSequence C y' := by
  intro m c
  obtain ⟨d₁, d₂, h₁, h₂⟩ := hnorm m c
  exact ⟨d₁, d₂, by rw [h₁, sub_self]; exact TwoSidedIdeal.zero_mem _,
    by rw [h₂, sub_self]; exact TwoSidedIdeal.zero_mem _⟩

/-- Every sequence of central elements in a `k`-algebra `C` is a normalizing sequence. -/
theorem isNormalizingSequence_of_mem_center {k C : Type*} [CommSemiring k] [Ring C] [Algebra k C]
    {n : ℕ} {y' : Fin n → C} (hcent : ∀ m : Fin n, y' m ∈ Subalgebra.center k C) :
    IsNormalizingSequence C y' :=
  isNormalizingSequence_of_normal fun m c ↦
    ⟨c, c, Subalgebra.mem_center_iff.mp (hcent m) c,
      (Subalgebra.mem_center_iff.mp (hcent m) c).symm⟩

/-- If a `k`-algebra `C` is generated by a set `S` and each `y' m` skew-commutes by a unit scalar
`q ∈ kˣ` with every generator `s ∈ S`, then `y'` is a normalizing sequence in `C`. -/
theorem isNormalizingSequence_of_skewCommute_generators {k C : Type*} [CommRing k] [Ring C]
    [Algebra k C] {n : ℕ} {S : Set C} (hS : Algebra.adjoin k S = ⊤) {y' : Fin n → C}
    (hskew : ∀ (m : Fin n), ∀ s ∈ S, ∃ q : kˣ, y' m * s = (q : k) • (s * y' m)) :
    IsNormalizingSequence C y' := by
  refine isNormalizingSequence_of_normal fun m ↦ ?_
  let U : Subalgebra k C :=
    { carrier := { c : C | ∃ d₁ d₂ : C, c * y' m = y' m * d₁ ∧ y' m * c = d₂ * y' m }
      mul_mem' := fun {a b} ⟨a₁, a₂, ha₁, ha₂⟩ ⟨b₁, b₂, hb₁, hb₂⟩ ↦
        ⟨a₁ * b₁, a₂ * b₂,
          by rw [mul_assoc, hb₁, ← mul_assoc, ha₁, mul_assoc],
          by rw [← mul_assoc, ha₂, mul_assoc, hb₂, ← mul_assoc]⟩
      one_mem' := ⟨1, 1, by rw [one_mul, mul_one], by rw [mul_one, one_mul]⟩
      add_mem' := fun {a b} ⟨a₁, a₂, ha₁, ha₂⟩ ⟨b₁, b₂, hb₁, hb₂⟩ ↦
        ⟨a₁ + b₁, a₂ + b₂,
          by rw [add_mul, mul_add, ha₁, hb₁],
          by rw [mul_add, add_mul, ha₂, hb₂]⟩
      zero_mem' := ⟨0, 0, by rw [zero_mul, mul_zero], by rw [mul_zero, zero_mul]⟩
      algebraMap_mem' := fun r ↦
        ⟨algebraMap k C r, algebraMap k C r,
          Algebra.commutes r (y' m), (Algebra.commutes r (y' m)).symm⟩ }
  have hle : (⊤ : Subalgebra k C) ≤ U := by
    rw [← hS, Algebra.adjoin_le_iff]
    intro s hs
    obtain ⟨q, hq⟩ := hskew m s hs
    refine ⟨(↑q⁻¹ : k) • s, (q : k) • s, ?_, ?_⟩
    · rw [mul_smul_comm]
      calc
        s * y' m = ((↑q⁻¹ : k) * (q : k)) • (s * y' m) := by simp
        _ = (↑q⁻¹ : k) • ((q : k) • (s * y' m)) := mul_smul _ _ _
        _ = (↑q⁻¹ : k) • (y' m * s) := by rw [hq]
    · rw [smul_mul_assoc, hq]
  intro c
  exact hle (by trivial : c ∈ (⊤ : Subalgebra k C))

/-- Predicate asserting that a `ℤ`-graded `k`-algebra `C` with generators `x y : Fin n → C` is a
graded skew Clifford algebra `C(μ, M_1, …, M_n)` associated to a skew parameter matrix `μ` and
`μ`-symmetric matrices `M_1, …, M_n`. -/
structure IsGradedSkewCliffordAlgebra (k : Type*) {C : Type*} [Field k] [Ring C] [Algebra k C]
    {n : ℕ} (μ : Matrix (Fin n) (Fin n) k) (M : Fin n → Matrix (Fin n) (Fin n) k)
    (𝒜 : ℤ → Submodule k C) [GradedAlgebra 𝒜] (x y : Fin n → C) : Prop where
  /-- `μ` is a skew-commutation parameter matrix. -/
  isSkewParam : IsSkewParamMatrix μ
  /-- Every matrix `M l` is `μ`-symmetric. -/
  isMuSymm : ∀ l : Fin n, IsMuSymmetric μ (M l)
  /-- Every first-order generator `x i` is homogeneous of degree `1`. -/
  x_mem : ∀ i : Fin n, x i ∈ 𝒜 1
  /-- Every second-order generator `y l` is homogeneous of degree `2`. -/
  y_mem : ∀ l : Fin n, y l ∈ 𝒜 2
  /-- The generators `x` and `y` generate `C` as a `k`-algebra. -/
  adjoin_eq_top : Algebra.adjoin k (Set.range x ∪ Set.range y) = ⊤
  /-- Defining skew-Clifford relations `x i * x j + μ i j • (x j * x i) = ∑ l, M l i j • y l`. -/
  skew_rel : ∀ i j : Fin n, x i * x j + μ i j • (x j * x i) = ∑ l : Fin n, M l i j • y l
  /-- Existence of a normalizing sequence `y'` spanning `∑_l k y_l`. -/
  exists_normalizing :
    ∃ y' : Fin n → C,
      IsNormalizingSequence C y' ∧
        Submodule.span k (Set.range y') = Submodule.span k (Set.range y)

/-- Equivalence between `IsSkewParamMatrix μ` and `PaperLib`'s `μ.IsMultAntisymmetric`. -/
theorem isSkewParamMatrix_iff_isMultAntisymmetric {k : Type*} [CommRing k] {n : ℕ}
    (μ : Matrix (Fin n) (Fin n) k) :
    IsSkewParamMatrix μ ↔ μ.IsMultAntisymmetric :=
  ⟨fun h ↦ ⟨h.diag_eq_one, h.mul_symm⟩, fun hq ↦ ⟨hq.isUnit, fun i j _ ↦ hq.mul_swap i j, hq.diag⟩⟩

/-- Every graded Clifford algebra is a graded skew Clifford algebra with `μ = fun _ _ ↦ 1`. -/
theorem IsGradedCliffordAlgebra.toIsGradedSkewCliffordAlgebra {k C : Type*} [Field k] [Ring C]
    [Algebra k C] {n : ℕ} {M : Fin n → Matrix (Fin n) (Fin n) k} {𝒜 : ℤ → Submodule k C}
    [GradedAlgebra 𝒜] {x y : Fin n → C} (h : IsGradedCliffordAlgebra k M 𝒜 x y) :
    IsGradedSkewCliffordAlgebra k (fun _ _ ↦ 1) M 𝒜 x y where
  isSkewParam := isSkewParamMatrix_one
  isMuSymm l := (isMuSymmetric_one_iff_isSymm (M l)).mpr (h.isSymm l)
  x_mem := h.x_mem
  y_mem := h.y_mem
  adjoin_eq_top := h.adjoin_eq_top
  skew_rel i j := by simpa only [one_smul] using h.anticomm_rel i j
  exists_normalizing := ⟨y, isNormalizingSequence_of_mem_center h.y_central, rfl⟩

end SkewCliffordDefs

end Papers.arxiv_2511_15113
