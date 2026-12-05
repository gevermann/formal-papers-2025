module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Kauers, Isaac Wood, "Exploring the
   Meta Flip Graph for Matrix Multiplication", arXiv:2510.19787,
   https://arxiv.org/abs/2510.19787. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Basic
public import PaperLib.LinearAlgebra.Matrix.BilinearScheme

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Ring

/-!
# Matrix Multiplication Schemes, Tensor Rank, and Upstream Bridges

This module introduces the core mathematical objects for Manuel Kauers and Isaac Wood,
*Exploring the Meta Flip Graph for Matrix Multiplication* (`arXiv:2510.19787`, Section 1),
bridging general ring-valued bilinear matrix multiplication schemes directly to the canonical
upstream carriers `Cslib.Tensor.mm` and `Cslib.Tensor.Rank` from
`CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic` as well as `Matrix.BilinearMulScheme`
from `PaperLib.LinearAlgebra.Matrix.BilinearScheme`.

## Main definitions

* `Papers.arxiv_2510_19787.Scheme`: a rank-`r` bilinear matrix multiplication scheme of format
  `(n, m, p)` over a coefficient ring `R`, given by factor matrices `left`, `right`, and `out`.
* `Papers.arxiv_2510_19787.Scheme.tensor`, `Scheme.eval`, `Scheme.IsValid`: the order-3 tensor
  realized by a scheme, its bilinear evaluation on matrices, and validity against
  `Cslib.Tensor.mm n m p`.
* `Papers.arxiv_2510_19787.ExactScheme`: a valid multiplication scheme of format `(n, m, p)` of
  arbitrary rank (vertices of the fixed-format flip graph).
* `Papers.arxiv_2510_19787.tensorRank`: the minimal tensor rank of `Cslib.Tensor.mm n m p`
  over a commutative semiring `R`.
* `Papers.arxiv_2510_19787.Scheme.standard`, `Scheme.strassen`: the standard schoolbook scheme
  of rank `n * m * p` and Strassen's rank-7 `(2, 2, 2)` scheme lifted from
  `Matrix.BilinearMulScheme.strassen`.

## Main results

* `Papers.arxiv_2510_19787.Scheme.isValid_iff_brent`: equivalence of scheme validity with the
  Brent trilinear tensor equations.
* `Papers.arxiv_2510_19787.Scheme.isValid_iff_eval_eq_mul`: equivalence of validity with exact
  matrix multiplication `S.eval A B = A * B` for all matrices `A`, `B`.
* `Papers.arxiv_2510_19787.rank_mm_iff_exists_valid_scheme`: `Cslib.Tensor.Rank r (mm n m p)`
  holds if and only if there exists a valid rank-`r` scheme of format `(n, m, p)`.
* `Papers.arxiv_2510_19787.tensorRank_le_of_valid`: the rank of any valid scheme upper-bounds
  the matrix multiplication tensor rank (`main.tex:64-65`).
* `Papers.arxiv_2510_19787.rank_mm_two_two_two`: Strassen's bound
  `Cslib.Tensor.Rank 7 (Cslib.Tensor.mm 2 2 2)` over every commutative ring (`main.tex:50-51`).
-/

public section

namespace Papers.arxiv_2510_19787

open Cslib

/-- A rank-`r` bilinear multiplication scheme for multiplying an `n × m` matrix with an `m × p`
matrix over a coefficient type `R`, represented by `r` triples of factor matrices `(Uₗ, Vₗ, Wₗ)`
(`main.tex:60-65`). -/
@[ext]
structure Scheme (R : Type*) (n m p r : ℕ) where
  /-- Left-factor matrices weighting entries of the `n × m` input matrix `A`. -/
  left : Fin r → Matrix (Fin n) (Fin m) R
  /-- Right-factor matrices weighting entries of the `m × p` input matrix `B`. -/
  right : Fin r → Matrix (Fin m) (Fin p) R
  /-- Output-factor matrices combining the `r` bilinear products into the `n × p` output `C`. -/
  out : Fin r → Matrix (Fin n) (Fin p) R

namespace Scheme

section Semiring

variable {R : Type*} [CommSemiring R] {n m p r : ℕ}

/-- The order-3 tensor realized by a bilinear multiplication scheme `S`, namely
`∑ l, S.left l ⊗ S.right l ⊗ S.out l`. -/
def tensor (S : Scheme R n m p r) :
    Tensor R (Fin n × Fin m) (Fin m × Fin p) (Fin n × Fin p) :=
  fun a b c ↦ ∑ l : Fin r, S.left l a.1 a.2 * S.right l b.1 b.2 * S.out l c.1 c.2

/-- Entry formula for the order-3 tensor realized by `S`. -/
theorem tensor_apply (S : Scheme R n m p r) (a : Fin n × Fin m) (b : Fin m × Fin p)
    (c : Fin n × Fin p) :
    S.tensor a b c = ∑ l : Fin r, S.left l a.1 a.2 * S.right l b.1 b.2 * S.out l c.1 c.2 := by
  rfl

/-- The `l`-th left scalar linear combination of entries of `A`. -/
def evalLeft (S : Scheme R n m p r) (A : Matrix (Fin n) (Fin m) R) (l : Fin r) : R :=
  ∑ i : Fin n, ∑ j : Fin m, S.left l i j * A i j

/-- Entry formula for `S.evalLeft A l`. -/
theorem evalLeft_apply (S : Scheme R n m p r) (A : Matrix (Fin n) (Fin m) R) (l : Fin r) :
    S.evalLeft A l = ∑ i : Fin n, ∑ j : Fin m, S.left l i j * A i j := by
  rfl

/-- The `l`-th right scalar linear combination of entries of `B`. -/
def evalRight (S : Scheme R n m p r) (B : Matrix (Fin m) (Fin p) R) (l : Fin r) : R :=
  ∑ j : Fin m, ∑ k : Fin p, S.right l j k * B j k

/-- Entry formula for `S.evalRight B l`. -/
theorem evalRight_apply (S : Scheme R n m p r) (B : Matrix (Fin m) (Fin p) R) (l : Fin r) :
    S.evalRight B l = ∑ j : Fin m, ∑ k : Fin p, S.right l j k * B j k := by
  rfl

/-- The `n × p` matrix produced by evaluating the bilinear scheme `S` on `A` and `B`. -/
def eval (S : Scheme R n m p r) (A : Matrix (Fin n) (Fin m) R) (B : Matrix (Fin m) (Fin p) R) :
    Matrix (Fin n) (Fin p) R :=
  Matrix.of fun i k ↦ ∑ l : Fin r, S.evalLeft A l * S.evalRight B l * S.out l i k

/-- Entry formula for `S.eval A B`. -/
theorem eval_apply (S : Scheme R n m p r) (A : Matrix (Fin n) (Fin m) R)
    (B : Matrix (Fin m) (Fin p) R) (i : Fin n) (k : Fin p) :
    S.eval A B i k = ∑ l : Fin r, S.evalLeft A l * S.evalRight B l * S.out l i k := by
  rfl

/-- Evaluation of `S` agrees with the bilinear map `Tensor.bil` of `S.tensor`. -/
theorem eval_eq_bil (S : Scheme R n m p r) (A : Matrix (Fin n) (Fin m) R)
    (B : Matrix (Fin m) (Fin p) R) (i : Fin n) (k : Fin p) :
    S.eval A B i k = S.tensor.bil (fun a ↦ A a.1 a.2) (fun b ↦ B b.1 b.2) (i, k) := by
  rw [eval_apply, Tensor.bil]
  simp only [tensor_apply, Fintype.sum_prod_type, evalLeft, evalRight]
  have h1 : ∀ l : Fin r,
      (∑ i₁ : Fin n, ∑ j₁ : Fin m, S.left l i₁ j₁ * A i₁ j₁) *
        (∑ j₂ : Fin m, ∑ k₂ : Fin p, S.right l j₂ k₂ * B j₂ k₂) * S.out l i k =
      ∑ i₁ : Fin n, ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ k₂ : Fin p,
        S.left l i₁ j₁ * S.right l j₂ k₂ * S.out l i k * A i₁ j₁ * B j₂ k₂ := by
    intro l
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]

/-- The tensor of `S` is a restriction of the unit tensor `Cslib.Tensor.unit r`. -/
theorem tensor_eq_restrict_unit (S : Scheme R n m p r) :
    S.tensor =
      Tensor.restrict
        (Matrix.of fun l a ↦ S.left l a.1 a.2)
        (Matrix.of fun l b ↦ S.right l b.1 b.2)
        (Matrix.of fun c l ↦ S.out l c.1 c.2)
        (Tensor.unit r) := by
  funext a b c
  rw [Tensor.restrict_unit, tensor_apply]
  rfl

/-- A scheme `S` is valid if its realized tensor equals the matrix multiplication tensor
`Cslib.Tensor.mm n m p` (`main.tex:60-65`). -/
def IsValid (S : Scheme R n m p r) : Prop :=
  S.tensor = Tensor.mm n m p

/-- Validity transfers between any two schemes with the same realized tensor. -/
theorem isValid_of_tensor_eq {r₁ r₂ : ℕ} {S₁ : Scheme R n m p r₁} {S₂ : Scheme R n m p r₂}
    (ht : S₁.tensor = S₂.tensor) (h : S₂.IsValid) : S₁.IsValid := by
  rw [IsValid, ht]
  exact h

/-- Validity of `S` is equivalent to the Brent Kronecker-delta trilinear equations. -/
theorem isValid_iff_brent (S : Scheme R n m p r) :
    S.IsValid ↔
      ∀ (i a : Fin n) (b c : Fin m) (j d : Fin p),
        (∑ l : Fin r, S.left l a b * S.right l c d * S.out l i j) =
          if a = i ∧ b = c ∧ d = j then 1 else 0 := by
  constructor
  · intro h i a b c j d
    have hval := congrFun (congrFun (congrFun h (a, b)) (c, d)) (i, j)
    simpa only [tensor_apply, Tensor.mm_apply] using hval
  · intro h
    funext ⟨a, b⟩ ⟨c, d⟩ ⟨i, j⟩
    simpa only [tensor_apply, Tensor.mm_apply] using h i a b c j d

/-- Validity of `S` is equivalent to computing exact matrix multiplication `S.eval A B = A * B`
for all `A` and `B`. -/
theorem isValid_iff_eval_eq_mul (S : Scheme R n m p r) :
    S.IsValid ↔
      ∀ (A : Matrix (Fin n) (Fin m) R) (B : Matrix (Fin m) (Fin p) R), S.eval A B = A * B := by
  constructor
  · intro h A B
    ext i k
    rw [eval_eq_bil, h, Tensor.bil_mm, Matrix.mul_apply]
  · intro h
    apply Tensor.ext_of_bil
    intro A B
    funext ⟨i, k⟩
    have hAB := congrFun (congrFun (h (Matrix.of fun x y ↦ A (x, y))
      (Matrix.of fun x y ↦ B (x, y))) i) k
    rw [eval_eq_bil] at hAB
    rw [Tensor.bil_mm]
    simpa only [Matrix.mul_apply, Matrix.of_apply] using hAB

/-- Any valid rank-`r` scheme certifies `Cslib.Tensor.Rank r (Cslib.Tensor.mm n m p)`. -/
theorem rank_of_isValid {S : Scheme R n m p r} (h : S.IsValid) :
    Tensor.Rank r (Tensor.mm n m p : Tensor R _ _ _) := by
  refine ⟨Matrix.of fun l a ↦ S.left l a.1 a.2,
    Matrix.of fun l b ↦ S.right l b.1 b.2,
    Matrix.of fun c l ↦ S.out l c.1 c.2, ?_⟩
  rw [← tensor_eq_restrict_unit, h]

/-- Base change of a scheme along a semiring homomorphism `φ : R →+* S'`. -/
@[expose, simps]
def map {S' : Type*} [CommSemiring S'] (φ : R →+* S') (S : Scheme R n m p r) :
    Scheme S' n m p r where
  left l := (S.left l).map φ
  right l := (S.right l).map φ
  out l := (S.out l).map φ

/-- Base change commutes with taking the realized tensor. -/
theorem tensor_map {S' : Type*} [CommSemiring S'] (φ : R →+* S') (S : Scheme R n m p r) :
    (S.map φ).tensor = Tensor.map φ S.tensor := by
  funext a b c
  simp only [tensor_apply, map_left, map_right, map_out, Matrix.map_apply, Tensor.map_apply,
    map_sum, map_mul]

/-- Base change along any semiring homomorphism preserves scheme validity (`main.tex:397-399`). -/
theorem isValid_map {S' : Type*} [CommSemiring S'] (φ : R →+* S') {S : Scheme R n m p r}
    (h : S.IsValid) : (S.map φ).IsValid := by
  rw [IsValid, tensor_map, h]
  funext a b c
  simp only [Tensor.map_apply, Tensor.mm_apply]
  split_ifs <;> simp

/-- Reindexing the `r` rank-1 terms of a scheme by an equivalence `σ : Fin r' ≃ Fin r`. -/
@[expose, simps]
def reindex {r' : ℕ} (σ : Fin r' ≃ Fin r) (S : Scheme R n m p r) : Scheme R n m p r' where
  left l := S.left (σ l)
  right l := S.right (σ l)
  out l := S.out (σ l)

/-- Reindexing the terms of a scheme leaves its tensor invariant. -/
theorem tensor_reindex {r' : ℕ} (σ : Fin r' ≃ Fin r) (S : Scheme R n m p r) :
    (S.reindex σ).tensor = S.tensor := by
  funext a b c
  simp only [tensor_apply, reindex_left, reindex_right, reindex_out]
  exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl

/-- Reindexing the terms of a valid scheme preserves validity. -/
theorem isValid_reindex {r' : ℕ} (σ : Fin r' ≃ Fin r) {S : Scheme R n m p r}
    (h : S.IsValid) : (S.reindex σ).IsValid := by
  rw [IsValid, tensor_reindex, h]

end Semiring

section Standard

/-- The standard schoolbook scheme for format `(n, m, p)` of rank `n * m * p`
(`main.tex:51-52`, `123`, `193`). -/
@[expose, simps]
def standard (R : Type*) [CommSemiring R] (n m p : ℕ) : Scheme R n m p (n * m * p) where
  left l :=
    let idx := Matrix.BilinearMulScheme.finProdEquiv n m p l
    Matrix.of fun i j ↦ if i = idx.1.1 ∧ j = idx.1.2 then 1 else 0
  right l :=
    let idx := Matrix.BilinearMulScheme.finProdEquiv n m p l
    Matrix.of fun j k ↦ if j = idx.1.2 ∧ k = idx.2 then 1 else 0
  out l :=
    let idx := Matrix.BilinearMulScheme.finProdEquiv n m p l
    Matrix.of fun i k ↦ if i = idx.1.1 ∧ k = idx.2 then 1 else 0

/-- The standard schoolbook scheme is valid over every commutative semiring. -/
theorem isValid_standard (R : Type*) [CommSemiring R] (n m p : ℕ) :
    (standard R n m p).IsValid := by
  rw [isValid_iff_brent]
  intro i a b c j d
  simp only [standard, Matrix.of_apply]
  have hsum := Equiv.sum_comp (Matrix.BilinearMulScheme.finProdEquiv n m p)
    fun idx : (Fin n × Fin m) × Fin p ↦
      (if a = idx.1.1 ∧ b = idx.1.2 then (1 : R) else 0) *
      (if c = idx.1.2 ∧ d = idx.2 then 1 else 0) *
      (if i = idx.1.1 ∧ j = idx.2 then 1 else 0)
  rw [hsum, Finset.sum_eq_single ((a, b), d)]
  · by_cases hai : a = i
    · subst hai
      by_cases hbc : b = c
      · subst hbc
        by_cases hdj : d = j
        · subst hdj; simp
        · simp [hdj, Ne.symm hdj]
      · simp [hbc, Ne.symm hbc]
    · simp [hai, Ne.symm hai]
  · intro idx _ hne
    by_cases h1 : a = idx.1.1 ∧ b = idx.1.2
    · have h2 : d ≠ idx.2 := by
        intro hd
        apply hne
        ext <;> simp [h1.1, h1.2, hd]
      simp [h2]
    · simp [h1]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

end Standard

section PaperLibBridge

/-- Convert an integer-weighted `Matrix.BilinearMulScheme` from
`PaperLib.LinearAlgebra.Matrix.BilinearScheme` into a `Scheme R n m p r` over any commutative
ring `R`. -/
@[expose, simps]
def ofBilinearMulScheme (R : Type*) [CommRing R] {n m p r : ℕ}
    (B : Matrix.BilinearMulScheme (Fin n) (Fin m) (Fin p) r) : Scheme R n m p r where
  left l := (B.leftWeight l).map (Int.castRingHom R)
  right l := (B.rightWeight l).map (Int.castRingHom R)
  out l := (B.outWeight l).map (Int.castRingHom R)

/-- Any `Matrix.BilinearMulScheme` satisfying `SatisfiesBrent` yields a valid `Scheme R n m p r`
over every commutative ring `R`. -/
theorem isValid_ofBilinearMulScheme_of_satisfiesBrent (R : Type*) [CommRing R] {n m p r : ℕ}
    {B : Matrix.BilinearMulScheme (Fin n) (Fin m) (Fin p) r} (hB : B.SatisfiesBrent) :
    (ofBilinearMulScheme R B).IsValid := by
  rw [isValid_iff_brent]
  intro i a b c j d
  have hb := hB i a b c j d
  have hcast := congrArg (Int.cast (R := R)) hb
  simp only [Int.cast_sum, Int.cast_mul, ofBilinearMulScheme_left, ofBilinearMulScheme_right,
    ofBilinearMulScheme_out, Matrix.map_apply, Int.coe_castRingHom] at hcast ⊢
  have hcomm :
      (∑ l : Fin r,
        (B.leftWeight l a b : R) * (B.rightWeight l c d : R) * (B.outWeight l i j : R)) =
      ∑ l : Fin r,
        (B.outWeight l i j : R) * (B.leftWeight l a b : R) * (B.rightWeight l c d : R) :=
    Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hcomm, hcast]
  split_ifs with h1 h2 h3
  · exact Int.cast_one
  · exact absurd ⟨h1.1.symm, h1.2.1, h1.2.2⟩ h2
  · exact absurd ⟨h3.1.symm, h3.2.1, h3.2.2⟩ h1
  · exact Int.cast_zero

/-- Strassen's rank-7 `(2, 2, 2)` multiplication scheme over an arbitrary commutative ring `R`,
lifted directly from `Matrix.BilinearMulScheme.strassen` (`main.tex:50-51`, `124`, `194`). -/
@[expose]
def strassen (R : Type*) [CommRing R] : Scheme R 2 2 2 7 :=
  ofBilinearMulScheme R Matrix.BilinearMulScheme.strassen

/-- Strassen's `(2, 2, 2)` scheme is valid over every commutative ring `R`. -/
theorem isValid_strassen (R : Type*) [CommRing R] : (strassen R).IsValid :=
  isValid_ofBilinearMulScheme_of_satisfiesBrent R Matrix.BilinearMulScheme.satisfiesBrent_strassen

end PaperLibBridge

end Scheme

/-- Exact characterization of `Cslib.Tensor.Rank` for matrix multiplication tensors:
`Cslib.Tensor.Rank r (Cslib.Tensor.mm n m p)` holds iff there exists a valid rank-`r` scheme. -/
theorem rank_mm_iff_exists_valid_scheme {R : Type*} [CommSemiring R] {n m p r : ℕ} :
    Tensor.Rank r (Tensor.mm n m p : Tensor R _ _ _) ↔ ∃ S : Scheme R n m p r, S.IsValid := by
  constructor
  · rintro ⟨α, β, γ, h⟩
    refine ⟨⟨fun l ↦ Matrix.of fun i j ↦ α l (i, j),
      fun l ↦ Matrix.of fun j k ↦ β l (j, k),
      fun l ↦ Matrix.of fun i k ↦ γ (i, k) l⟩, ?_⟩
    funext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
    have hval := congrFun (congrFun (congrFun h (a₁, a₂)) (b₁, b₂)) (c₁, c₂)
    rw [Tensor.restrict_unit] at hval
    simpa only [Scheme.tensor_apply, Matrix.of_apply] using hval
  · rintro ⟨S, hS⟩
    exact S.rank_of_isValid hS

/-- Strassen's rank-7 upper bound for `(2, 2, 2)` matrix multiplication over every commutative
ring `R` (`main.tex:50-51`). -/
theorem rank_mm_two_two_two (R : Type*) [CommRing R] :
    Tensor.Rank 7 (Tensor.mm 2 2 2 : Tensor R _ _ _) :=
  (Scheme.strassen R).rank_of_isValid (Scheme.isValid_strassen R)

/-- Base change of `Cslib.Tensor.Rank` for matrix multiplication along any semiring
homomorphism (`main.tex:397-399`). -/
theorem rank_mm_map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {n m p r : ℕ} (h : Tensor.Rank r (Tensor.mm n m p : Tensor R _ _ _)) :
    Tensor.Rank r (Tensor.mm n m p : Tensor S _ _ _) := by
  obtain ⟨E, hE⟩ := rank_mm_iff_exists_valid_scheme.mp h
  exact (E.map φ).rank_of_isValid (E.isValid_map φ hE)

/-- A valid matrix multiplication scheme of fixed format `(n, m, p)` and arbitrary rank `r`:
the vertices of the fixed-format flip graph (`main.tex:84-87`). -/
structure ExactScheme (R : Type*) [CommSemiring R] (n m p : ℕ) where
  /-- The number of scalar multiplications (rank of the scheme). -/
  rank : ℕ
  /-- The underlying bilinear scheme of rank `rank`. -/
  scheme : Scheme R n m p rank
  /-- Proof that the scheme realizes `Cslib.Tensor.mm n m p`. -/
  valid : scheme.IsValid

namespace ExactScheme

/-- The standard schoolbook exact scheme of format `(n, m, p)` and rank `n * m * p`. -/
@[expose]
def standard (R : Type*) [CommSemiring R] (n m p : ℕ) : ExactScheme R n m p where
  rank := n * m * p
  scheme := Scheme.standard R n m p
  valid := Scheme.isValid_standard R n m p

/-- Strassen's exact scheme of format `(2, 2, 2)` and rank `7`. -/
def strassen (R : Type*) [CommRing R] : ExactScheme R 2 2 2 where
  rank := 7
  scheme := Scheme.strassen R
  valid := Scheme.isValid_strassen R

/-- Base change of an exact scheme along a semiring homomorphism, preserving rank. -/
def map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) {n m p : ℕ}
    (E : ExactScheme R n m p) : ExactScheme S n m p where
  rank := E.rank
  scheme := E.scheme.map φ
  valid := E.scheme.isValid_map φ E.valid

@[simp]
theorem map_rank {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) {n m p : ℕ}
    (E : ExactScheme R n m p) : (E.map φ).rank = E.rank := by
  rfl

/-- Base change of an explicit `ExactScheme.mk` applies `Scheme.map` to its underlying scheme. -/
@[simp]
theorem map_mk {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) {n m p r : ℕ}
    (T : Scheme R n m p r) (hT : T.IsValid) :
    (⟨r, T, hT⟩ : ExactScheme R n m p).map φ = ⟨r, T.map φ, T.isValid_map φ hT⟩ := by
  rfl

/-- Extensionality for exact schemes of equal rank and equal underlying scheme. -/
theorem ext_of_scheme_eq {R : Type*} [CommSemiring R] {n m p r : ℕ}
    {S₁ S₂ : Scheme R n m p r} {h₁ : S₁.IsValid} {h₂ : S₂.IsValid} (h : S₁ = S₂) :
    (⟨r, S₁, h₁⟩ : ExactScheme R n m p) = ⟨r, S₂, h₂⟩ := by
  subst h
  rfl

/-- Base change of `ExactScheme.standard ℤ` along `Int.castRingHom R` equals
`ExactScheme.standard R`. -/
theorem map_intCast_standard (R : Type*) [CommRing R] (n m p : ℕ) :
    (ExactScheme.standard ℤ n m p).map (Int.castRingHom R) = ExactScheme.standard R n m p := by
  dsimp only [ExactScheme.standard, ExactScheme.map]
  refine ext_of_scheme_eq ?_
  ext l i j
  · simp only [Scheme.map_left, Scheme.standard, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  · simp only [Scheme.map_right, Scheme.standard, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  · simp only [Scheme.map_out, Scheme.standard, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp

/-- The standard schoolbook exact scheme has rank `n * m * p`. -/
@[simp]
theorem standard_rank (R : Type*) [CommSemiring R] (n m p : ℕ) :
    (standard R n m p).rank = n * m * p := by
  rfl

/-- Strassen's exact scheme has rank `7`. -/
@[simp]
theorem strassen_rank (R : Type*) [CommRing R] :
    (strassen R).rank = 7 := by
  rfl

/-- Every exact scheme certifies a `Cslib.Tensor.Rank` upper bound. -/
theorem rank_bound {R : Type*} [CommSemiring R] {n m p : ℕ} (E : ExactScheme R n m p) :
    Tensor.Rank E.rank (Tensor.mm n m p : Tensor R _ _ _) :=
  E.scheme.rank_of_isValid E.valid

end ExactScheme

/-- The minimal tensor rank of the `(n, m, p)` matrix multiplication tensor over `R`
(`main.tex:60-65`). -/
noncomputable def tensorRank (R : Type*) [CommSemiring R] (n m p : ℕ) : ℕ :=
  sInf { r : ℕ | Tensor.Rank r (Tensor.mm n m p : Tensor R _ _ _) }

/-- The set of achievable ranks of `Cslib.Tensor.mm n m p` is nonempty
(witnessed by `n * m * p`). -/
theorem rank_set_nonempty (R : Type*) [CommSemiring R] (n m p : ℕ) :
    { r : ℕ | Tensor.Rank r (Tensor.mm n m p : Tensor R _ _ _) }.Nonempty :=
  ⟨n * m * p, Tensor.rank_mm n m p⟩

/-- `tensorRank R n m p` is itself attained by a valid scheme. -/
theorem rank_tensorRank (R : Type*) [CommSemiring R] (n m p : ℕ) :
    Tensor.Rank (tensorRank R n m p) (Tensor.mm n m p : Tensor R _ _ _) :=
  Nat.sInf_mem (rank_set_nonempty R n m p)

/-- There exists an exact scheme achieving `tensorRank R n m p`. -/
theorem exists_exactScheme_tensorRank (R : Type*) [CommSemiring R] (n m p : ℕ) :
    ∃ E : ExactScheme R n m p, E.rank = tensorRank R n m p := by
  obtain ⟨S, hS⟩ := rank_mm_iff_exists_valid_scheme.mp (rank_tensorRank R n m p)
  exact ⟨⟨tensorRank R n m p, S, hS⟩, rfl⟩

/-- Any `Cslib.Tensor.Rank r` upper bound gives `tensorRank R n m p ≤ r`. -/
theorem tensorRank_le_of_rank {R : Type*} [CommSemiring R] {n m p r : ℕ}
    (h : Tensor.Rank r (Tensor.mm n m p : Tensor R _ _ _)) :
    tensorRank R n m p ≤ r :=
  Nat.sInf_le h

/-- The rank of any valid scheme is an upper bound for the tensor rank (`main.tex:64-65`). -/
theorem tensorRank_le_of_valid {R : Type*} [CommSemiring R] {n m p r : ℕ}
    {S : Scheme R n m p r} (h : S.IsValid) :
    tensorRank R n m p ≤ r :=
  tensorRank_le_of_rank (S.rank_of_isValid h)

/-- The rank of any `ExactScheme` upper-bounds `tensorRank R n m p`. -/
theorem tensorRank_le_exactScheme_rank {R : Type*} [CommSemiring R] {n m p : ℕ}
    (E : ExactScheme R n m p) :
    tensorRank R n m p ≤ E.rank :=
  tensorRank_le_of_valid E.valid

/-- Lower bound criterion for `tensorRank R n m p`. -/
theorem le_tensorRank_of_forall_rank {R : Type*} [CommSemiring R] {n m p k : ℕ}
    (h : ∀ r, Tensor.Rank r (Tensor.mm n m p : Tensor R _ _ _) → k ≤ r) :
    k ≤ tensorRank R n m p :=
  le_csInf (rank_set_nonempty R n m p) h

/-- The standard schoolbook bound `tensorRank R n m p ≤ n * m * p`. -/
theorem tensorRank_le_mul (R : Type*) [CommSemiring R] (n m p : ℕ) :
    tensorRank R n m p ≤ n * m * p :=
  tensorRank_le_of_rank (Tensor.rank_mm n m p)

/-- Strassen's bound `tensorRank R 2 2 2 ≤ 7` over every commutative ring `R` (`main.tex:50-51`). -/
theorem tensorRank_two_two_two_le (R : Type*) [CommRing R] :
    tensorRank R 2 2 2 ≤ 7 :=
  tensorRank_le_of_rank (rank_mm_two_two_two R)

/-- Base change along any semiring homomorphism cannot increase tensor rank (`main.tex:397-399`). -/
theorem tensorRank_map_le {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (n m p : ℕ) :
    tensorRank S n m p ≤ tensorRank R n m p :=
  tensorRank_le_of_rank (rank_mm_map φ (rank_tensorRank R n m p))

end Papers.arxiv_2510_19787
