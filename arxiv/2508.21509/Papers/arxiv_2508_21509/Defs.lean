module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Rana, Sriparna Bandopadhyay,
   "Irreducible Combinatorially Symmetric Sign Patterns Requiring a Unique Inertia",
   arXiv:2508.21509, https://arxiv.org/abs/2508.21509. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Basic.Sign.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Core Definitions for Sign Patterns, Inertia, and Eigenvalue Frequency

This module establishes the foundational definitions and API lemmas for sign pattern matrices
`P : Matrix ι ι SignType`, their qualitative classes, complex-eigenvalue inertia and refined
inertia, eigenvalue frequency, consistency, and repeated-eigenvalue predicates.

## Main declarations

* **Qualitative classes and matrix properties**: `qualitativeClass`, `canonicalRealization`,
  `HasZeroDiag`, `IsCombinatoriallySymmetric`, `IsSymmetricPattern`, `IsIrreduciblePattern`,
  `IsIrreducibleTridiagonal`, `IsSignNonsingular`, `AllowsSingularity`.
* **Inertia, refined inertia, and eigenvalue frequency**: `complexEigs`, `eigPosCount`,
  `eigNegCount`, `eigZeroReCount`, `eigZeroCount`, `eigPureImagNonzeroCount`, `eigRealCount`,
  `eigNonrealCount`, `inertia`, `refinedInertia`, `eigenvalueFrequency`, `RequiresUniqueInertia`,
  `RequiresUniqueRefinedInertia`, `IsConsistent`, `AllowsRepeatedRealEig`,
  `AllowsRepeatedZeroReEig`, `AllowsRepeatedZeroEig`.

## Source correspondence

Corresponds to Section 1 (`Introduction`) of `arXiv:2508.21509`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_21509

open Matrix Polynomial

/-! ### 1. Qualitative Classes and Basic Sign-Pattern Predicates -/

section QualitativeClass

variable {ι : Type*}

/-- The qualitative class `Q(P)` of a sign pattern matrix `P : Matrix ι ι SignType`:
all real matrices whose entrywise signs match `P`. -/
def qualitativeClass (P : Matrix ι ι SignType) : Set (Matrix ι ι ℝ) :=
  {A | ∀ i j, SignType.sign (A i j) = P i j}

/-- Definitional characterization of membership in `qualitativeClass`. -/
@[simp]
theorem mem_qualitativeClass_iff {P : Matrix ι ι SignType} {A : Matrix ι ι ℝ} :
    A ∈ qualitativeClass P ↔ ∀ i j, SignType.sign (A i j) = P i j := by
  rfl

/-- The canonical `{1, -1, 0}` real matrix realization of a sign pattern `P`. -/
def canonicalRealization (P : Matrix ι ι SignType) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ (P i j : ℝ)

/-- Entrywise evaluation of `canonicalRealization`. -/
@[simp]
theorem canonicalRealization_apply (P : Matrix ι ι SignType) (i j : ι) :
    canonicalRealization P i j = (P i j : ℝ) := by
  rfl

/-- The canonical realization belongs to `qualitativeClass P`. -/
theorem canonicalRealization_mem (P : Matrix ι ι SignType) :
    canonicalRealization P ∈ qualitativeClass P := by
  intro i j
  rw [canonicalRealization_apply]
  rcases SignType.trichotomy (P i j) with h | h | h <;> rw [h] <;> simp

/-- Every sign pattern has a nonempty qualitative class. -/
theorem qualitativeClass_nonempty (P : Matrix ι ι SignType) :
    (qualitativeClass P).Nonempty :=
  ⟨canonicalRealization P, canonicalRealization_mem P⟩

/-- Real entries in a qualitative class are positive iff the pattern entry is `1`. -/
theorem pos_iff_of_mem_qualitativeClass {P : Matrix ι ι SignType} {A : Matrix ι ι ℝ}
    (hA : A ∈ qualitativeClass P) (i j : ι) :
    0 < A i j ↔ P i j = 1 := by
  rw [← hA i j, sign_eq_one_iff]

/-- Real entries in a qualitative class are negative iff the pattern entry is `-1`. -/
theorem neg_iff_of_mem_qualitativeClass {P : Matrix ι ι SignType} {A : Matrix ι ι ℝ}
    (hA : A ∈ qualitativeClass P) (i j : ι) :
    A i j < 0 ↔ P i j = -1 := by
  rw [← hA i j, sign_eq_neg_one_iff]

/-- Real entries in a qualitative class are zero iff the pattern entry is `0`. -/
theorem eq_zero_iff_of_mem_qualitativeClass {P : Matrix ι ι SignType} {A : Matrix ι ι ℝ}
    (hA : A ∈ qualitativeClass P) (i j : ι) :
    A i j = 0 ↔ P i j = 0 := by
  rw [← hA i j, sign_eq_zero_iff]

/-- Real entries in a qualitative class are nonzero iff the pattern entry is nonzero. -/
theorem ne_zero_iff_of_mem_qualitativeClass {P : Matrix ι ι SignType} {A : Matrix ι ι ℝ}
    (hA : A ∈ qualitativeClass P) (i j : ι) :
    A i j ≠ 0 ↔ P i j ≠ 0 := by
  rw [ne_eq, ne_eq, eq_zero_iff_of_mem_qualitativeClass hA]

/-- Entrywise representation `A i j = (P i j : ℝ) * |A i j|` for `A ∈ qualitativeClass P`. -/
theorem entry_eq_sign_mul_abs {P : Matrix ι ι SignType} {A : Matrix ι ι ℝ}
    (hA : A ∈ qualitativeClass P) (i j : ι) :
    A i j = (P i j : ℝ) * |A i j| := by
  rcases SignType.trichotomy (P i j) with h | h | h
  · have hneg : A i j < 0 := (neg_iff_of_mem_qualitativeClass hA i j).2 h
    rw [h, SignType.coe_neg_one, abs_of_neg hneg]
    ring
  · have hz : A i j = 0 := (eq_zero_iff_of_mem_qualitativeClass hA i j).2 h
    rw [h, hz, SignType.coe_zero, zero_mul]
  · have hpos : 0 < A i j := (pos_iff_of_mem_qualitativeClass hA i j).2 h
    rw [h, SignType.coe_one, abs_of_pos hpos, one_mul]

/-- The qualitative class of a sign pattern is convex in `Matrix ι ι ℝ`. -/
theorem convex_combination_mem_qualitativeClass {P : Matrix ι ι SignType} {A B : Matrix ι ι ℝ}
    (hA : A ∈ qualitativeClass P) (hB : B ∈ qualitativeClass P) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • A + t • B ∈ qualitativeClass P := by
  intro i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rcases SignType.trichotomy (P i j) with h | h | h
  · have ha : A i j < 0 := (neg_iff_of_mem_qualitativeClass hA i j).2 h
    have hb : B i j < 0 := (neg_iff_of_mem_qualitativeClass hB i j).2 h
    rw [h, sign_eq_neg_one_iff]
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · simpa using ha
    · have h1 : (1 - t) * A i j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht1) ha.le
      have h2 : t * B i j < 0 := mul_neg_of_pos_of_neg ht0' hb
      linarith
  · have ha : A i j = 0 := (eq_zero_iff_of_mem_qualitativeClass hA i j).2 h
    have hb : B i j = 0 := (eq_zero_iff_of_mem_qualitativeClass hB i j).2 h
    rw [h, ha, hb, mul_zero, mul_zero, add_zero, sign_zero]
  · have ha : 0 < A i j := (pos_iff_of_mem_qualitativeClass hA i j).2 h
    have hb : 0 < B i j := (pos_iff_of_mem_qualitativeClass hB i j).2 h
    rw [h, sign_eq_one_iff]
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · simpa using ha
    · have h1 : 0 ≤ (1 - t) * A i j := mul_nonneg (sub_nonneg.2 ht1) ha.le
      have h2 : 0 < t * B i j := mul_pos ht0' hb
      linarith

/-- Positive scaling preserves membership in `qualitativeClass P`. -/
theorem smul_mem_qualitativeClass {P : Matrix ι ι SignType} {A : Matrix ι ι ℝ}
    (hA : A ∈ qualitativeClass P) {c : ℝ} (hc : 0 < c) :
    c • A ∈ qualitativeClass P := by
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul, ← hA i j]
  rcases lt_trichotomy (A i j) 0 with h | h | h
  · rw [sign_neg (mul_neg_of_pos_of_neg hc h), sign_neg h]
  · rw [h, mul_zero, sign_zero]
  · rw [sign_pos (mul_pos hc h), sign_pos h]

/-- A sign pattern `P` has a zero diagonal if `P i i = 0` for all `i`. -/
def HasZeroDiag (P : Matrix ι ι SignType) : Prop :=
  ∀ i, P i i = 0

/-- Definitional characterization of `HasZeroDiag`. -/
@[simp]
theorem hasZeroDiag_iff {P : Matrix ι ι SignType} :
    HasZeroDiag P ↔ ∀ i, P i i = 0 := by
  rfl

/-- A sign pattern `P` is combinatorially symmetric if `P i j ≠ 0 ↔ P j i ≠ 0` for all `i, j`. -/
def IsCombinatoriallySymmetric (P : Matrix ι ι SignType) : Prop :=
  ∀ i j, P i j ≠ 0 ↔ P j i ≠ 0

/-- Definitional characterization of `IsCombinatoriallySymmetric`. -/
theorem isCombinatoriallySymmetric_iff {P : Matrix ι ι SignType} :
    IsCombinatoriallySymmetric P ↔ ∀ i j, P i j ≠ 0 ↔ P j i ≠ 0 := by
  rfl

/-- A sign pattern `P` is symmetric if `Pᵀ = P`. -/
def IsSymmetricPattern (P : Matrix ι ι SignType) : Prop :=
  Pᵀ = P

/-- Definitional characterization of `IsSymmetricPattern`. -/
@[simp]
theorem isSymmetricPattern_iff {P : Matrix ι ι SignType} :
    IsSymmetricPattern P ↔ ∀ i j, P j i = P i j := by
  constructor
  · intro h i j
    exact congrFun (congrFun h i) j
  · intro h
    ext i j
    exact h i j

/-- Every symmetric sign pattern is combinatorially symmetric. -/
theorem IsSymmetricPattern.isCombinatoriallySymmetric {P : Matrix ι ι SignType}
    (hP : IsSymmetricPattern P) : IsCombinatoriallySymmetric P := by
  intro i j
  rw [isSymmetricPattern_iff.1 hP j i]

/-- A sign pattern `P` is irreducible if its underlying directed graph is strongly connected
on a nonempty vertex set. -/
def IsIrreduciblePattern (P : Matrix ι ι SignType) : Prop :=
  Nonempty ι ∧ ∀ i j : ι, Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ P u v ≠ 0) i j

/-- Definitional characterization of `IsIrreduciblePattern`. -/
theorem isIrreduciblePattern_iff {P : Matrix ι ι SignType} :
    IsIrreduciblePattern P ↔
      Nonempty ι ∧ ∀ i j : ι, Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ P u v ≠ 0) i j := by
  rfl

/-- An `n × n` sign pattern is irreducible tridiagonal if it is tridiagonal (in the sense of
`Matrix.IsTridiagonal`) and every superdiagonal and subdiagonal entry is nonzero. -/
def IsIrreducibleTridiagonal {n : ℕ} (P : Matrix (Fin n) (Fin n) SignType) : Prop :=
  P.IsTridiagonal ∧
    ∀ (i : ℕ) (h : i + 1 < n),
      P ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩ ≠ 0 ∧ P ⟨i + 1, h⟩ ⟨i, Nat.lt_of_succ_lt h⟩ ≠ 0

/-- Definitional characterization of `IsIrreducibleTridiagonal`. -/
theorem isIrreducibleTridiagonal_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) SignType} :
    IsIrreducibleTridiagonal P ↔
      P.IsTridiagonal ∧
        ∀ (i : ℕ) (h : i + 1 < n),
          P ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩ ≠ 0 ∧
            P ⟨i + 1, h⟩ ⟨i, Nat.lt_of_succ_lt h⟩ ≠ 0 := by
  rfl

/-- Every irreducible tridiagonal sign pattern is combinatorially symmetric. -/
theorem IsIrreducibleTridiagonal.isCombinatoriallySymmetric {n : ℕ}
    {P : Matrix (Fin n) (Fin n) SignType} (hP : IsIrreducibleTridiagonal P) :
    IsCombinatoriallySymmetric P := by
  intro i j
  rcases hP with ⟨htri, hband⟩
  by_cases hij : i = j
  · subst hij; exact Iff.rfl
  · by_cases h1 : (i : ℕ) + 1 = j
    · have hj : (i : ℕ) + 1 < n := h1 ▸ j.isLt
      have hpair := hband i hj
      have hj_eq : (⟨(i : ℕ) + 1, hj⟩ : Fin n) = j := Fin.ext h1
      rw [hj_eq] at hpair
      exact iff_of_true hpair.1 hpair.2
    · by_cases h2 : (j : ℕ) + 1 = i
      · have hi : (j : ℕ) + 1 < n := h2 ▸ i.isLt
        have hpair := hband j hi
        have hi_eq : (⟨(j : ℕ) + 1, hi⟩ : Fin n) = i := Fin.ext h2
        rw [hi_eq] at hpair
        exact iff_of_true hpair.2 hpair.1
      · have hfar : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i := by omega
        have hfar' : (j : ℕ) + 1 < i ∨ (i : ℕ) + 1 < j := hfar.symm
        rw [htri i j hfar, htri j i hfar']

/-- A sign pattern `P` is sign nonsingular if every matrix in `Q(P)` has nonzero determinant. -/
def IsSignNonsingular [Fintype ι] (P : Matrix ι ι SignType) : Prop :=
  let _ := Classical.decEq ι
  ∀ A ∈ qualitativeClass P, A.det ≠ 0

/-- Definitional characterization of `IsSignNonsingular`. -/
theorem isSignNonsingular_iff [Fintype ι] [DecidableEq ι] {P : Matrix ι ι SignType} :
    IsSignNonsingular P ↔ ∀ A ∈ qualitativeClass P, A.det ≠ 0 := by
  unfold IsSignNonsingular
  convert Iff.rfl

/-- A sign pattern `P` allows singularity if some matrix in `Q(P)` has zero determinant. -/
def AllowsSingularity [Fintype ι] (P : Matrix ι ι SignType) : Prop :=
  let _ := Classical.decEq ι
  ∃ A ∈ qualitativeClass P, A.det = 0

/-- Definitional characterization of `AllowsSingularity`. -/
theorem allowsSingularity_iff [Fintype ι] [DecidableEq ι] {P : Matrix ι ι SignType} :
    AllowsSingularity P ↔ ∃ A ∈ qualitativeClass P, A.det = 0 := by
  unfold AllowsSingularity
  convert Iff.rfl

/-- A sign pattern allows singularity iff it is not sign nonsingular. -/
theorem allowsSingularity_iff_not_isSignNonsingular [Fintype ι] {P : Matrix ι ι SignType} :
    AllowsSingularity P ↔ ¬ IsSignNonsingular P := by
  classical
  rw [allowsSingularity_iff, isSignNonsingular_iff]
  push Not
  rfl

end QualitativeClass

/-! ### 2. Complex Eigenvalues, Inertia, Refined Inertia, and Consistency -/

section Inertia

variable {ι : Type*} [Fintype ι]

/-- The multiset of complex eigenvalues (counted with algebraic multiplicity) of a real square
matrix `A`, defined as the roots in `ℂ` of its characteristic polynomial. -/
noncomputable def complexEigs (A : Matrix ι ι ℝ) : Multiset ℂ :=
  let _ := Classical.decEq ι
  (A.charpoly.map (algebraMap ℝ ℂ)).roots

/-- Definitional formula for `complexEigs`. -/
theorem complexEigs_def [DecidableEq ι] (A : Matrix ι ι ℝ) :
    complexEigs A = (A.charpoly.map (algebraMap ℝ ℂ)).roots := by
  unfold complexEigs
  convert rfl

private theorem charpoly_map_complex_monic [DecidableEq ι] (A : Matrix ι ι ℝ) :
    (A.charpoly.map (algebraMap ℝ ℂ)).Monic :=
  (Matrix.charpoly_monic A).map (algebraMap ℝ ℂ)

private theorem charpoly_map_complex_natDegree [DecidableEq ι] (A : Matrix ι ι ℝ) :
    (A.charpoly.map (algebraMap ℝ ℂ)).natDegree = Fintype.card ι := by
  rw [(Matrix.charpoly_monic A).natDegree_map (algebraMap ℝ ℂ), Matrix.charpoly_natDegree_eq_dim]

/-- A real matrix `A` has `Fintype.card ι` complex eigenvalues counted with algebraic
multiplicity. -/
@[simp]
theorem card_complexEigs (A : Matrix ι ι ℝ) :
    (complexEigs A).card = Fintype.card ι := by
  classical
  rw [complexEigs_def]
  have hsplit : (A.charpoly.map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _
  rw [← Polynomial.Splits.natDegree_eq_card_roots hsplit, charpoly_map_complex_natDegree]

private lemma rootMultiplicity_map_conj (p : ℂ[X]) (z : ℂ) :
    (p.map (starRingEnd ℂ)).rootMultiplicity (starRingEnd ℂ z) = p.rootMultiplicity z := by
  by_cases hp : p = 0
  · subst hp; simp
  have hinvol : ∀ q : ℂ[X], (q.map (starRingEnd ℂ)).map (starRingEnd ℂ) = q := by
    intro q
    rw [Polynomial.map_map]
    have hcomp : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by
      ext w; exact Complex.conj_conj w
    rw [hcomp, Polynomial.map_id]
  have hp' : p.map (starRingEnd ℂ) ≠ 0 := by
    intro h
    have h0 := congrArg (Polynomial.map (starRingEnd ℂ)) h
    rw [hinvol, Polynomial.map_zero] at h0
    exact hp h0
  refine le_antisymm ?_ ?_
  · rw [Polynomial.le_rootMultiplicity_iff hp]
    obtain ⟨q, hq⟩ := Polynomial.pow_rootMultiplicity_dvd (p.map (starRingEnd ℂ)) (starRingEnd ℂ z)
    refine ⟨q.map (starRingEnd ℂ), ?_⟩
    have hback := congrArg (Polynomial.map (starRingEnd ℂ)) hq
    rw [hinvol] at hback
    simpa [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C] using hback
  · rw [Polynomial.le_rootMultiplicity_iff hp']
    obtain ⟨q, hq⟩ := Polynomial.pow_rootMultiplicity_dvd p z
    refine ⟨q.map (starRingEnd ℂ), ?_⟩
    have hfwd := congrArg (Polynomial.map (starRingEnd ℂ)) hq
    simpa [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C] using hfwd

/-- Complex conjugation preserves multiplicity in `complexEigs A` for any real matrix `A`. -/
theorem count_conj_complexEigs (A : Matrix ι ι ℝ) (z : ℂ) :
    (complexEigs A).count (starRingEnd ℂ z) = (complexEigs A).count z := by
  classical
  rw [complexEigs_def, Polynomial.count_roots, Polynomial.count_roots]
  have hmap : (A.charpoly.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) =
      A.charpoly.map (algebraMap ℝ ℂ) := by
    rw [Polynomial.map_map]
    congr 1
    ext x
    simp
  have h1 := rootMultiplicity_map_conj (A.charpoly.map (algebraMap ℝ ℂ)) z
  rw [hmap] at h1
  exact h1

/-- Equal characteristic polynomials yield equal complex eigenvalue multisets. -/
theorem complexEigs_eq_of_charpoly_eq [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (h : A.charpoly = B.charpoly) :
    complexEigs A = complexEigs B := by
  rw [complexEigs_def, complexEigs_def, h]

/-- Reindexing a matrix by an equivalence preserves `complexEigs`. -/
theorem complexEigs_reindex {κ : Type*} [Fintype κ] (e : ι ≃ κ) (A : Matrix ι ι ℝ) :
    complexEigs (Matrix.reindex e e A) = complexEigs A := by
  classical
  rw [complexEigs_def, complexEigs_def, Matrix.charpoly_reindex]

/-- Number of eigenvalues of `A` with strictly positive real part (`i_+(A)`). -/
noncomputable def eigPosCount (A : Matrix ι ι ℝ) : ℕ :=
  let _ := Classical.decPred fun z : ℂ ↦ 0 < z.re
  (complexEigs A).countP (fun z : ℂ ↦ 0 < z.re)

/-- Number of eigenvalues of `A` with strictly negative real part (`i_-(A)`). -/
noncomputable def eigNegCount (A : Matrix ι ι ℝ) : ℕ :=
  let _ := Classical.decPred fun z : ℂ ↦ z.re < 0
  (complexEigs A).countP (fun z : ℂ ↦ z.re < 0)

/-- Number of eigenvalues of `A` with zero real part (`i_0(A)`). -/
noncomputable def eigZeroReCount (A : Matrix ι ι ℝ) : ℕ :=
  let _ := Classical.decPred fun z : ℂ ↦ z.re = 0
  (complexEigs A).countP (fun z : ℂ ↦ z.re = 0)

/-- Number of zero eigenvalues of `A` (`i_z(A)`), counted with algebraic multiplicity. -/
noncomputable def eigZeroCount (A : Matrix ι ι ℝ) : ℕ :=
  let _ := Classical.decEq ℂ
  (complexEigs A).count 0

/-- Number of nonzero purely imaginary eigenvalues of `A` (`2 i_p(A)`). -/
noncomputable def eigPureImagNonzeroCount (A : Matrix ι ι ℝ) : ℕ :=
  let _ := Classical.decPred fun z : ℂ ↦ z.re = 0 ∧ z ≠ 0
  (complexEigs A).countP (fun z : ℂ ↦ z.re = 0 ∧ z ≠ 0)

/-- Number of real eigenvalues of `A`, counted with algebraic multiplicity. -/
noncomputable def eigRealCount (A : Matrix ι ι ℝ) : ℕ :=
  let _ := Classical.decPred fun z : ℂ ↦ z.im = 0
  (complexEigs A).countP (fun z : ℂ ↦ z.im = 0)

/-- Number of nonreal eigenvalues of `A`, counted with algebraic multiplicity. -/
noncomputable def eigNonrealCount (A : Matrix ι ι ℝ) : ℕ :=
  let _ := Classical.decPred fun z : ℂ ↦ z.im ≠ 0
  (complexEigs A).countP (fun z : ℂ ↦ z.im ≠ 0)

/-- Definitional formula for `eigPosCount`. -/
theorem eigPosCount_def (A : Matrix ι ι ℝ) [DecidablePred fun z : ℂ ↦ 0 < z.re] :
    eigPosCount A = (complexEigs A).countP (fun z : ℂ ↦ 0 < z.re) := by
  unfold eigPosCount; convert rfl

/-- Definitional formula for `eigNegCount`. -/
theorem eigNegCount_def (A : Matrix ι ι ℝ) [DecidablePred fun z : ℂ ↦ z.re < 0] :
    eigNegCount A = (complexEigs A).countP (fun z : ℂ ↦ z.re < 0) := by
  unfold eigNegCount; convert rfl

/-- Definitional formula for `eigZeroReCount`. -/
theorem eigZeroReCount_def (A : Matrix ι ι ℝ) [DecidablePred fun z : ℂ ↦ z.re = 0] :
    eigZeroReCount A = (complexEigs A).countP (fun z : ℂ ↦ z.re = 0) := by
  unfold eigZeroReCount; convert rfl

/-- Definitional formula for `eigZeroCount`. -/
theorem eigZeroCount_def (A : Matrix ι ι ℝ) :
    eigZeroCount A = (complexEigs A).count 0 := by
  unfold eigZeroCount; convert rfl

/-- Definitional formula for `eigPureImagNonzeroCount`. -/
theorem eigPureImagNonzeroCount_def (A : Matrix ι ι ℝ)
    [DecidablePred fun z : ℂ ↦ z.re = 0 ∧ z ≠ 0] :
    eigPureImagNonzeroCount A = (complexEigs A).countP (fun z : ℂ ↦ z.re = 0 ∧ z ≠ 0) := by
  unfold eigPureImagNonzeroCount; convert rfl

/-- Definitional formula for `eigRealCount`. -/
theorem eigRealCount_def (A : Matrix ι ι ℝ) [DecidablePred fun z : ℂ ↦ z.im = 0] :
    eigRealCount A = (complexEigs A).countP (fun z : ℂ ↦ z.im = 0) := by
  unfold eigRealCount; convert rfl

/-- Definitional formula for `eigNonrealCount`. -/
theorem eigNonrealCount_def (A : Matrix ι ι ℝ) [DecidablePred fun z : ℂ ↦ z.im ≠ 0] :
    eigNonrealCount A = (complexEigs A).countP (fun z : ℂ ↦ z.im ≠ 0) := by
  unfold eigNonrealCount; convert rfl

/-- The inertia counts satisfy `i_+(A) + i_-(A) + i_0(A) = n`. -/
theorem eigPosCount_add_eigNegCount_add_eigZeroReCount (A : Matrix ι ι ℝ) :
    eigPosCount A + eigNegCount A + eigZeroReCount A = Fintype.card ι := by
  classical
  rw [eigPosCount_def, eigNegCount_def, eigZeroReCount_def, ← card_complexEigs A]
  have h1 : (complexEigs A).countP (fun z : ℂ ↦ 0 < z.re) +
      (complexEigs A).countP (fun z : ℂ ↦ ¬ (0 < z.re)) = (complexEigs A).card := by
    rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter,
      ← Multiset.card_add, Multiset.filter_add_not]
  have h2 : (complexEigs A).filter (fun z : ℂ ↦ ¬ (0 < z.re)) =
      (complexEigs A).filter (fun z : ℂ ↦ z.re < 0) +
        (complexEigs A).filter (fun z : ℂ ↦ z.re = 0) := by
    have hsplit := (Multiset.filter_add_not (p := fun z : ℂ ↦ z.re < 0)
      ((complexEigs A).filter (fun z : ℂ ↦ ¬ (0 < z.re)))).symm
    rw [hsplit]
    congr 1
    · rw [Multiset.filter_filter]
      exact Multiset.filter_congr fun z _ ↦
        ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, not_lt_of_gt h⟩⟩
    · rw [Multiset.filter_filter]
      exact Multiset.filter_congr fun z _ ↦ by
        constructor
        · rintro ⟨h1', h2'⟩; linarith
        · intro h; exact ⟨by linarith, by linarith⟩
  have hcard2 := congrArg Multiset.card h2
  simp only [Multiset.card_add, ← Multiset.countP_eq_card_filter] at hcard2
  omega

/-- The zero-real-part eigenvalues decompose into zero and nonzero purely imaginary eigenvalues:
`i_z(A) + 2 i_p(A) = i_0(A)`. -/
theorem eigZeroCount_add_eigPureImagNonzeroCount (A : Matrix ι ι ℝ) :
    eigZeroCount A + eigPureImagNonzeroCount A = eigZeroReCount A := by
  classical
  rw [eigZeroCount_def, eigPureImagNonzeroCount_def, eigZeroReCount_def]
  have h0 : (complexEigs A).count 0 = (complexEigs A).countP (fun z : ℂ ↦ z.re = 0 ∧ z = 0) := by
    rw [Multiset.count_eq_card_filter_eq, Multiset.countP_eq_card_filter]
    congr 1
    exact Multiset.filter_congr fun z _ ↦ by
      constructor
      · intro hz; subst hz; simp
      · rintro ⟨-, hz⟩; exact hz.symm
  rw [h0, Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter,
    Multiset.countP_eq_card_filter, ← Multiset.card_add]
  congr 1
  have hsplit := (Multiset.filter_add_not (p := fun z : ℂ ↦ z = 0)
    ((complexEigs A).filter (fun z : ℂ ↦ z.re = 0))).symm
  rw [hsplit]
  congr 1 <;> rw [Multiset.filter_filter] <;>
    exact Multiset.filter_congr fun z _ ↦ by tauto

/-- Real and nonreal eigenvalue counts sum to `Fintype.card ι`. -/
theorem eigRealCount_add_eigNonrealCount (A : Matrix ι ι ℝ) :
    eigRealCount A + eigNonrealCount A = Fintype.card ι := by
  classical
  rw [eigRealCount_def, eigNonrealCount_def, ← card_complexEigs A,
    Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter,
    ← Multiset.card_add, Multiset.filter_add_not]

/-- The number of nonzero purely imaginary eigenvalues of a real matrix is even. -/
theorem even_eigPureImagNonzeroCount (A : Matrix ι ι ℝ) :
    Even (eigPureImagNonzeroCount A) := by
  classical
  rw [eigPureImagNonzeroCount_def]
  have hsplit : (complexEigs A).filter (fun z : ℂ ↦ z.re = 0 ∧ z ≠ 0) =
      (complexEigs A).filter (fun z : ℂ ↦ z.re = 0 ∧ 0 < z.im) +
        (complexEigs A).filter (fun z : ℂ ↦ z.re = 0 ∧ z.im < 0) := by
    have h := (Multiset.filter_add_not (p := fun z : ℂ ↦ 0 < z.im)
      ((complexEigs A).filter (fun z : ℂ ↦ z.re = 0 ∧ z ≠ 0))).symm
    rw [h]
    congr 1
    · rw [Multiset.filter_filter]
      exact Multiset.filter_congr fun z _ ↦ by
        constructor
        · rintro ⟨hi, hr, -⟩; exact ⟨hr, hi⟩
        · rintro ⟨hr, hi⟩
          exact ⟨hi, hr, fun hz ↦ by simp [hz] at hi⟩
    · rw [Multiset.filter_filter]
      exact Multiset.filter_congr fun z _ ↦ by
        constructor
        · rintro ⟨hni, hr, hnz⟩
          refine ⟨hr, lt_of_le_of_ne (le_of_not_gt hni) ?_⟩
          intro him
          exact hnz (Complex.ext hr him)
        · rintro ⟨hr, hi⟩
          exact ⟨not_lt_of_gt hi, hr, fun hz ↦ by simp [hz] at hi⟩
  have hbij : ((complexEigs A).filter (fun z : ℂ ↦ z.re = 0 ∧ 0 < z.im)).card =
      ((complexEigs A).filter (fun z : ℂ ↦ z.re = 0 ∧ z.im < 0)).card := by
    have hmap : ((complexEigs A).filter (fun z : ℂ ↦ z.re = 0 ∧ 0 < z.im)).map (starRingEnd ℂ) =
        (complexEigs A).filter (fun z : ℂ ↦ z.re = 0 ∧ z.im < 0) := by
      ext z
      have hconj : starRingEnd ℂ (starRingEnd ℂ z) = z := Complex.conj_conj z
      conv_lhs => rw [← hconj]
      rw [Multiset.count_map_eq_count' (starRingEnd ℂ) _ (starRingEnd ℂ).injective
        (starRingEnd ℂ z)]
      rw [Multiset.count_filter, Multiset.count_filter, count_conj_complexEigs]
      simp only [Complex.conj_re, Complex.conj_im, Left.neg_pos_iff]
    rw [← hmap, Multiset.card_map]
  rw [Multiset.countP_eq_card_filter, hsplit, Multiset.card_add, hbij]
  exact ⟨_, rfl⟩

/-- The inertia `In(A) = (i_+(A), i_-(A), i_0(A))` of a real square matrix `A`. -/
noncomputable def inertia (A : Matrix ι ι ℝ) : ℕ × ℕ × ℕ :=
  (eigPosCount A, eigNegCount A, eigZeroReCount A)

/-- Definitional formula for `inertia`. -/
theorem inertia_def (A : Matrix ι ι ℝ) :
    inertia A = (eigPosCount A, eigNegCount A, eigZeroReCount A) := by
  rfl

/-- The refined inertia `RIn(A) = (i_+(A), i_-(A), i_z(A), 2 i_p(A))` of a real square matrix
`A`. -/
noncomputable def refinedInertia (A : Matrix ι ι ℝ) : ℕ × ℕ × ℕ × ℕ :=
  (eigPosCount A, eigNegCount A, eigZeroCount A, eigPureImagNonzeroCount A)

/-- Definitional formula for `refinedInertia`. -/
theorem refinedInertia_def (A : Matrix ι ι ℝ) :
    refinedInertia A =
      (eigPosCount A, eigNegCount A, eigZeroCount A, eigPureImagNonzeroCount A) := by
  rfl

/-- The eigenvalue frequency `S_A = (k, n - k)` of a real square matrix `A`, where `k` is the
number of real eigenvalues and `n - k` is the number of nonreal eigenvalues. -/
noncomputable def eigenvalueFrequency (A : Matrix ι ι ℝ) : ℕ × ℕ :=
  (eigRealCount A, eigNonrealCount A)

/-- Definitional formula for `eigenvalueFrequency`. -/
theorem eigenvalueFrequency_def (A : Matrix ι ι ℝ) :
    eigenvalueFrequency A = (eigRealCount A, eigNonrealCount A) := by
  rfl

/-- Equal characteristic polynomials yield equal inertia. -/
theorem inertia_eq_of_charpoly_eq [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (h : A.charpoly = B.charpoly) :
    inertia A = inertia B := by
  have he := complexEigs_eq_of_charpoly_eq h
  simp only [inertia_def, eigPosCount_def, eigNegCount_def, eigZeroReCount_def, he]

/-- Equal characteristic polynomials yield equal refined inertia. -/
theorem refinedInertia_eq_of_charpoly_eq [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (h : A.charpoly = B.charpoly) :
    refinedInertia A = refinedInertia B := by
  have he := complexEigs_eq_of_charpoly_eq h
  simp only [refinedInertia_def, eigPosCount_def, eigNegCount_def, eigZeroCount_def,
    eigPureImagNonzeroCount_def, he]

/-- Equal characteristic polynomials yield equal eigenvalue frequency. -/
theorem eigenvalueFrequency_eq_of_charpoly_eq [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (h : A.charpoly = B.charpoly) :
    eigenvalueFrequency A = eigenvalueFrequency B := by
  have he := complexEigs_eq_of_charpoly_eq h
  simp only [eigenvalueFrequency_def, eigRealCount_def, eigNonrealCount_def, he]

/-- Reindexing a matrix by an equivalence preserves its inertia. -/
theorem inertia_reindex {κ : Type*} [Fintype κ] (e : ι ≃ κ) (A : Matrix ι ι ℝ) :
    inertia (Matrix.reindex e e A) = inertia A := by
  have he := complexEigs_reindex e A
  simp only [inertia_def, eigPosCount_def, eigNegCount_def, eigZeroReCount_def, he]

/-- A sign pattern `P` requires a unique inertia if every matrix in `Q(P)` has the same inertia. -/
def RequiresUniqueInertia (P : Matrix ι ι SignType) : Prop :=
  ∀ A ∈ qualitativeClass P, ∀ B ∈ qualitativeClass P, inertia A = inertia B

/-- Definitional characterization of `RequiresUniqueInertia`. -/
theorem requiresUniqueInertia_iff {P : Matrix ι ι SignType} :
    RequiresUniqueInertia P ↔
      ∀ A ∈ qualitativeClass P, ∀ B ∈ qualitativeClass P, inertia A = inertia B := by
  rfl

/-- A sign pattern `P` requires a unique refined inertia if every matrix in `Q(P)` has the same
refined inertia. -/
def RequiresUniqueRefinedInertia (P : Matrix ι ι SignType) : Prop :=
  ∀ A ∈ qualitativeClass P, ∀ B ∈ qualitativeClass P, refinedInertia A = refinedInertia B

/-- Definitional characterization of `RequiresUniqueRefinedInertia`. -/
theorem requiresUniqueRefinedInertia_iff {P : Matrix ι ι SignType} :
    RequiresUniqueRefinedInertia P ↔
      ∀ A ∈ qualitativeClass P, ∀ B ∈ qualitativeClass P, refinedInertia A = refinedInertia B := by
  rfl

/-- A sign pattern `P` is consistent (`k`-consistent for some `k`) if every matrix in `Q(P)` has
the same eigenvalue frequency. -/
def IsConsistent (P : Matrix ι ι SignType) : Prop :=
  ∀ A ∈ qualitativeClass P, ∀ B ∈ qualitativeClass P,
    eigenvalueFrequency A = eigenvalueFrequency B

/-- Definitional characterization of `IsConsistent`. -/
theorem isConsistent_iff {P : Matrix ι ι SignType} :
    IsConsistent P ↔
      ∀ A ∈ qualitativeClass P, ∀ B ∈ qualitativeClass P,
        eigenvalueFrequency A = eigenvalueFrequency B := by
  rfl

/-- `P` is consistent iff `eigRealCount` is constant on `qualitativeClass P`. -/
theorem isConsistent_iff_eigRealCount_const {P : Matrix ι ι SignType} :
    IsConsistent P ↔
      ∀ A ∈ qualitativeClass P, ∀ B ∈ qualitativeClass P, eigRealCount A = eigRealCount B := by
  constructor
  · intro h A hA B hB
    exact congrArg Prod.fst (h A hA B hB)
  · intro h A hA B hB
    have hr := h A hA B hB
    have hA' := eigRealCount_add_eigNonrealCount A
    have hB' := eigRealCount_add_eigNonrealCount B
    simp only [eigenvalueFrequency_def, Prod.mk.injEq]
    exact ⟨hr, by omega⟩

/-- A sign pattern `P` allows repeated real eigenvalues if some `A ∈ Q(P)` has a real eigenvalue
of algebraic multiplicity at least `2`. -/
def AllowsRepeatedRealEig (P : Matrix ι ι SignType) : Prop :=
  ∃ A ∈ qualitativeClass P, ∃ z : ℂ, z.im = 0 ∧ 2 ≤ (complexEigs A).count z

/-- Definitional characterization of `AllowsRepeatedRealEig`. -/
theorem allowsRepeatedRealEig_iff {P : Matrix ι ι SignType} :
    AllowsRepeatedRealEig P ↔
      ∃ A ∈ qualitativeClass P, ∃ z : ℂ, z.im = 0 ∧ 2 ≤ (complexEigs A).count z := by
  rfl

/-- A sign pattern `P` allows repeated eigenvalues with zero real part if some `A ∈ Q(P)` has
an eigenvalue with `re = 0` of algebraic multiplicity at least `2`. -/
def AllowsRepeatedZeroReEig (P : Matrix ι ι SignType) : Prop :=
  ∃ A ∈ qualitativeClass P, ∃ z : ℂ, z.re = 0 ∧ 2 ≤ (complexEigs A).count z

/-- Definitional characterization of `AllowsRepeatedZeroReEig`. -/
theorem allowsRepeatedZeroReEig_iff {P : Matrix ι ι SignType} :
    AllowsRepeatedZeroReEig P ↔
      ∃ A ∈ qualitativeClass P, ∃ z : ℂ, z.re = 0 ∧ 2 ≤ (complexEigs A).count z := by
  rfl

/-- A sign pattern `P` allows repeated zero eigenvalues if some `A ∈ Q(P)` has `0` as an
eigenvalue of algebraic multiplicity at least `2`. -/
def AllowsRepeatedZeroEig (P : Matrix ι ι SignType) : Prop :=
  ∃ A ∈ qualitativeClass P, 2 ≤ eigZeroCount A

/-- Definitional characterization of `AllowsRepeatedZeroEig`. -/
theorem allowsRepeatedZeroEig_iff {P : Matrix ι ι SignType} :
    AllowsRepeatedZeroEig P ↔ ∃ A ∈ qualitativeClass P, 2 ≤ eigZeroCount A := by
  rfl

end Inertia

end Papers.arxiv_2508_21509
