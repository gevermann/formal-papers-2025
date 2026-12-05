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

public import Papers.arxiv_2510_19787.Defs

import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

/-!
# Symmetry and Trivial Base Cases of Matrix Multiplication Tensor Rank

This module establishes the full $S_3$ permutation symmetry of matrix multiplication schemes and
tensor rank (`main.tex:196-197`, `508-509`), together with the sharp exact rank formulas whenever
$\min(n, m, p) = 1$ (`main.tex:198-199`) over any nontrivial commutative ring `R`.

## Main definitions

* `Papers.arxiv_2510_19787.Scheme.transpose`: transposes a scheme from format `(n, m, p)` to
  `(p, m, n)`.
* `Papers.arxiv_2510_19787.Scheme.cyclicShift`: cyclically permutes a scheme from format
  `(n, m, p)` to `(m, p, n)`.
* `Papers.arxiv_2510_19787.ExactScheme.transpose`, `ExactScheme.cyclicShift`: the induced
  symmetries on bundled exact schemes.

## Main results

* `Papers.arxiv_2510_19787.tensorRank_swap_np`, `tensorRank_cyclic`, `tensorRank_swap_mp`,
  `tensorRank_swap_nm`: full $S_3$ invariance of `tensorRank R n m p`.
* `Papers.arxiv_2510_19787.rank_mm_one_left_ge`: sharp lower bound `m * p ≤ r` for
  `Cslib.Tensor.Rank r (Cslib.Tensor.mm 1 m p)` over any nontrivial commutative ring `R`, via
  left-invertibility of the flattening matrix and `StrongRankCondition`.
* `Papers.arxiv_2510_19787.tensorRank_of_min_eq_one`: exact formula
  `min n (min m p) = 1 → tensorRank R n m p = n * m * p` (`main.tex:198-199`).
-/

public section

namespace Papers.arxiv_2510_19787

open Cslib

namespace Scheme

section Symmetry

variable {R : Type*} {n m p r : ℕ}

/-- Transposing a `(n, m, p)` multiplication scheme produces a `(p, m, n)` scheme via
`(U, V, W) ↦ (Vᵀ, Uᵀ, Wᵀ)`. -/
@[expose, simps]
def transpose (S : Scheme R n m p r) : Scheme R p m n r where
  left l := (S.right l).transpose
  right l := (S.left l).transpose
  out l := (S.out l).transpose

/-- Transposing a scheme twice recovers the original scheme. -/
@[simp]
theorem transpose_transpose (S : Scheme R n m p r) : S.transpose.transpose = S := by
  ext l i j <;> rfl

/-- Cyclically shifting a `(n, m, p)` multiplication scheme produces a `(m, p, n)` scheme via
`(U, V, W) ↦ (V, Wᵀ, Uᵀ)`. -/
@[expose, simps]
def cyclicShift (S : Scheme R n m p r) : Scheme R m p n r where
  left l := S.right l
  right l := (S.out l).transpose
  out l := (S.left l).transpose

/-- Applying `cyclicShift` three times recovers the original scheme. -/
@[simp]
theorem cyclicShift_cyclicShift_cyclicShift (S : Scheme R n m p r) :
    S.cyclicShift.cyclicShift.cyclicShift = S := by
  ext l i j <;> rfl

variable [CommSemiring R]

/-- Transposing a valid `(n, m, p)` scheme yields a valid `(p, m, n)` scheme. -/
theorem isValid_transpose {S : Scheme R n m p r} (h : S.IsValid) : S.transpose.IsValid := by
  rw [isValid_iff_brent] at h ⊢
  intro i a b c j d
  have hb := h j d c b i a
  simp only [transpose_left, transpose_right, transpose_out, Matrix.transpose_apply]
  have hcomm :
      (∑ l : Fin r, S.right l b a * S.left l d c * S.out l j i) =
      ∑ l : Fin r, S.left l d c * S.right l b a * S.out l j i :=
    Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hcomm, hb]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd ⟨h1.2.2, h1.2.1.symm, h1.1⟩ h2
  · exact absurd ⟨h3.2.2, h3.2.1.symm, h3.1⟩ h1
  · rfl

/-- Cyclically shifting a valid `(n, m, p)` scheme yields a valid `(m, p, n)` scheme. -/
theorem isValid_cyclicShift {S : Scheme R n m p r} (h : S.IsValid) : S.cyclicShift.IsValid := by
  rw [isValid_iff_brent] at h ⊢
  intro i a b c j d
  have hb := h d j i a c b
  simp only [cyclicShift_left, cyclicShift_right, cyclicShift_out, Matrix.transpose_apply]
  have hcomm :
      (∑ l : Fin r, S.right l a b * S.out l d c * S.left l j i) =
      ∑ l : Fin r, S.left l j i * S.right l a b * S.out l d c :=
    Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hcomm, hb]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd ⟨h1.2.1.symm, h1.2.2, h1.1.symm⟩ h2
  · exact absurd ⟨h3.2.2.symm, h3.1.symm, h3.2.1⟩ h1
  · rfl

end Symmetry

end Scheme

namespace ExactScheme

variable {R : Type*} [CommSemiring R] {n m p : ℕ}

/-- Transposing an exact `(n, m, p)` scheme yields an exact `(p, m, n)` scheme of the same rank. -/
def transpose (E : ExactScheme R n m p) : ExactScheme R p m n where
  rank := E.rank
  scheme := E.scheme.transpose
  valid := E.scheme.isValid_transpose E.valid

@[simp]
theorem transpose_rank (E : ExactScheme R n m p) : E.transpose.rank = E.rank := by
  rfl

/-- Cyclically shifting an exact `(n, m, p)` scheme yields an exact `(m, p, n)` scheme of the same
rank. -/
def cyclicShift (E : ExactScheme R n m p) : ExactScheme R m p n where
  rank := E.rank
  scheme := E.scheme.cyclicShift
  valid := E.scheme.isValid_cyclicShift E.valid

@[simp]
theorem cyclicShift_rank (E : ExactScheme R n m p) : E.cyclicShift.rank = E.rank := by
  rfl

end ExactScheme

section S3Symmetry

variable {R : Type*} [CommSemiring R]

/-- Swapping outer dimensions `(n, m, p) ↔ (p, m, n)` preserves `Cslib.Tensor.Rank`
(`main.tex:196-197`). -/
theorem rank_mm_swap_np (n m p r : ℕ) :
    Tensor.Rank r (Tensor.mm n m p : Tensor R _ _ _) ↔
      Tensor.Rank r (Tensor.mm p m n : Tensor R _ _ _) := by
  simp only [rank_mm_iff_exists_valid_scheme]
  exact ⟨fun ⟨S, hS⟩ ↦ ⟨S.transpose, S.isValid_transpose hS⟩,
    fun ⟨S, hS⟩ ↦ ⟨S.transpose, S.isValid_transpose hS⟩⟩

/-- Cyclic permutation `(n, m, p) ↔ (m, p, n)` preserves `Cslib.Tensor.Rank`
(`main.tex:196-197`). -/
theorem rank_mm_cyclic (n m p r : ℕ) :
    Tensor.Rank r (Tensor.mm n m p : Tensor R _ _ _) ↔
      Tensor.Rank r (Tensor.mm m p n : Tensor R _ _ _) := by
  simp only [rank_mm_iff_exists_valid_scheme]
  exact ⟨fun ⟨S, hS⟩ ↦ ⟨S.cyclicShift, S.isValid_cyclicShift hS⟩,
    fun ⟨S, hS⟩ ↦ ⟨S.cyclicShift.cyclicShift,
      S.cyclicShift.isValid_cyclicShift (S.isValid_cyclicShift hS)⟩⟩

/-- Swapping inner and right dimensions `(n, m, p) ↔ (n, p, m)` preserves `Cslib.Tensor.Rank`. -/
theorem rank_mm_swap_mp (n m p r : ℕ) :
    Tensor.Rank r (Tensor.mm n m p : Tensor R _ _ _) ↔
      Tensor.Rank r (Tensor.mm n p m : Tensor R _ _ _) :=
  (rank_mm_cyclic n m p r).trans (rank_mm_swap_np m p n r)

/-- Swapping left and inner dimensions `(n, m, p) ↔ (m, n, p)` preserves `Cslib.Tensor.Rank`. -/
theorem rank_mm_swap_nm (n m p r : ℕ) :
    Tensor.Rank r (Tensor.mm n m p : Tensor R _ _ _) ↔
      Tensor.Rank r (Tensor.mm m n p : Tensor R _ _ _) :=
  (rank_mm_swap_np n m p r).trans
    ((rank_mm_swap_mp p m n r).trans (rank_mm_swap_np p n m r))

end S3Symmetry

section S3TensorRank

/-- `tensorRank` is invariant under swapping the first and third dimensions. -/
theorem tensorRank_swap_np (R : Type*) [CommSemiring R] (n m p : ℕ) :
    tensorRank R n m p = tensorRank R p m n :=
  le_antisymm
    (tensorRank_le_of_rank ((rank_mm_swap_np n m p _).mpr (rank_tensorRank R p m n)))
    (tensorRank_le_of_rank ((rank_mm_swap_np n m p _).mp (rank_tensorRank R n m p)))

/-- `tensorRank` is invariant under cyclic permutation of dimensions. -/
theorem tensorRank_cyclic (R : Type*) [CommSemiring R] (n m p : ℕ) :
    tensorRank R n m p = tensorRank R m p n :=
  le_antisymm
    (tensorRank_le_of_rank ((rank_mm_cyclic n m p _).mpr (rank_tensorRank R m p n)))
    (tensorRank_le_of_rank ((rank_mm_cyclic n m p _).mp (rank_tensorRank R n m p)))

/-- `tensorRank` is invariant under swapping the second and third dimensions. -/
theorem tensorRank_swap_mp (R : Type*) [CommSemiring R] (n m p : ℕ) :
    tensorRank R n m p = tensorRank R n p m :=
  le_antisymm
    (tensorRank_le_of_rank ((rank_mm_swap_mp n m p _).mpr (rank_tensorRank R n p m)))
    (tensorRank_le_of_rank ((rank_mm_swap_mp n m p _).mp (rank_tensorRank R n m p)))

/-- `tensorRank` is invariant under swapping the first and second dimensions. -/
theorem tensorRank_swap_nm (R : Type*) [CommSemiring R] (n m p : ℕ) :
    tensorRank R n m p = tensorRank R m n p :=
  le_antisymm
    (tensorRank_le_of_rank ((rank_mm_swap_nm n m p _).mpr (rank_tensorRank R m n p)))
    (tensorRank_le_of_rank ((rank_mm_swap_nm n m p _).mp (rank_tensorRank R n m p)))

/-- Format `(2, 2, 3)` has the same tensor rank as `(2, 3, 2)` (`main.tex:196-197`). -/
theorem tensorRank_223_eq_232 (R : Type*) [CommSemiring R] :
    tensorRank R 2 2 3 = tensorRank R 2 3 2 :=
  tensorRank_swap_mp R 2 2 3

/-- Format `(2, 2, 3)` has the same tensor rank as `(3, 2, 2)` (`main.tex:196-197`). -/
theorem tensorRank_223_eq_322 (R : Type*) [CommSemiring R] :
    tensorRank R 2 2 3 = tensorRank R 3 2 2 :=
  tensorRank_swap_np R 2 2 3

/-- Format `(3, 3, 2)` has the same tensor rank as `(2, 3, 3)` (`main.tex:508-509`). -/
theorem tensorRank_332_eq_233 (R : Type*) [CommSemiring R] :
    tensorRank R 3 3 2 = tensorRank R 2 3 3 :=
  tensorRank_swap_np R 3 3 2

end S3TensorRank

section BaseCases

/-- Any format with first dimension `0` has tensor rank `0`. -/
@[simp]
theorem tensorRank_zero_left (R : Type*) [CommSemiring R] (m p : ℕ) :
    tensorRank R 0 m p = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using tensorRank_le_mul R 0 m p)

/-- Any format with middle dimension `0` has tensor rank `0`. -/
@[simp]
theorem tensorRank_zero_mid (R : Type*) [CommSemiring R] (n p : ℕ) :
    tensorRank R n 0 p = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using tensorRank_le_mul R n 0 p)

/-- Any format with third dimension `0` has tensor rank `0`. -/
@[simp]
theorem tensorRank_zero_right (R : Type*) [CommSemiring R] (n m : ℕ) :
    tensorRank R n m 0 = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using tensorRank_le_mul R n m 0)

/-- Sharp lower bound for format `(1, m, p)` over any nontrivial commutative ring `R`:
no bilinear scheme of rank `< m * p` can multiply a `1 × m` matrix by an `m × p` matrix
(`main.tex:198-199`). -/
theorem rank_mm_one_left_ge {R : Type*} [CommRing R] [Nontrivial R] {m p r : ℕ}
    (h : Tensor.Rank r (Tensor.mm 1 m p : Tensor R _ _ _)) :
    m * p ≤ r := by
  obtain ⟨S, hS⟩ := rank_mm_iff_exists_valid_scheme.mp h
  rw [Scheme.isValid_iff_brent] at hS
  let L : Matrix (Fin m × Fin p) (Fin r) R :=
    Matrix.of fun x l ↦ S.left l 0 x.1 * S.out l 0 x.2
  let M : Matrix (Fin r) (Fin m × Fin p) R :=
    Matrix.of fun l y ↦ S.right l y.1 y.2
  have hLM : L * M = 1 := by
    ext ⟨j, k⟩ ⟨j', k'⟩
    simp only [L, M, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    have hb := hS 0 0 j j' k k'
    have hcomm :
        (∑ l : Fin r, S.left l 0 j * S.out l 0 k * S.right l j' k') =
        ∑ l : Fin r, S.left l 0 j * S.right l j' k' * S.out l 0 k :=
      Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hcomm, hb]
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd ⟨h1.2.1, h1.2.2.symm⟩ h2
    · exact absurd ⟨rfl, h3.1, h3.2.symm⟩ h1
    · rfl
  have hinj : Function.Injective (Matrix.mulVecLin M) := by
    intro v w hvw
    have h1 := congrArg (Matrix.mulVecLin L) hvw
    have hcomp : ∀ u, L.mulVecLin (M.mulVecLin u) = u := fun u ↦ by
      change Matrix.mulVec L (Matrix.mulVec M u) = u
      rw [Matrix.mulVec_mulVec, hLM, Matrix.one_mulVec]
    simpa only [hcomp] using h1
  have hcard := card_le_of_injective R (Matrix.mulVecLin M) hinj
  simpa only [Fintype.card_prod, Fintype.card_fin] using hcard

/-- Exact tensor rank for format `(1, m, p)` over any nontrivial commutative ring `R`
(`main.tex:198-199`). -/
theorem tensorRank_one_left (R : Type*) [CommRing R] [Nontrivial R] (m p : ℕ) :
    tensorRank R 1 m p = m * p := by
  apply le_antisymm
  · simpa only [one_mul] using tensorRank_le_mul R 1 m p
  · exact le_tensorRank_of_forall_rank fun r hr ↦ rank_mm_one_left_ge hr

/-- Exact tensor rank for format `(n, 1, p)` over any nontrivial commutative ring `R`
(`main.tex:198-199`). -/
theorem tensorRank_one_mid (R : Type*) [CommRing R] [Nontrivial R] (n p : ℕ) :
    tensorRank R n 1 p = n * p := by
  rw [tensorRank_swap_nm, tensorRank_one_left]

/-- Exact tensor rank for format `(n, m, 1)` over any nontrivial commutative ring `R`
(`main.tex:198-199`). -/
theorem tensorRank_one_right (R : Type*) [CommRing R] [Nontrivial R] (n m : ℕ) :
    tensorRank R n m 1 = n * m := by
  rw [tensorRank_swap_np, tensorRank_one_left, mul_comm]

/-- Formats `(n, m, p)` with `min(n, m, p) = 1` are trivial: their tensor rank over any nontrivial
commutative ring `R` equals `n * m * p` (`main.tex:198-199`). -/
theorem tensorRank_of_min_eq_one (R : Type*) [CommRing R] [Nontrivial R] {n m p : ℕ}
    (h : min n (min m p) = 1) :
    tensorRank R n m p = n * m * p := by
  rcases min_choice n (min m p) with hn | hmp
  · rw [hn] at h
    subst h
    simpa only [one_mul] using tensorRank_one_left R m p
  · rw [hmp] at h
    rcases min_choice m p with hm | hp
    · rw [hm] at h
      subst h
      simpa only [mul_one] using tensorRank_one_mid R n p
    · rw [hp] at h
      subst h
      simpa only [mul_one] using tensorRank_one_right R n m

end BaseCases

end Papers.arxiv_2510_19787
