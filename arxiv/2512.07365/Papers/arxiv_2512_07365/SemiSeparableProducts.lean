module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arieh Iserles,
   "On semi-separability and differentiation matrices", arXiv:2512.07365,
   https://arxiv.org/abs/2512.07365 (2025-12-08). Original paper copyright (c) 2025
   Arieh Iserles, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07365.SemiSeparable

import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Products of Finite and Infinite-Dimensional Semi-Separable Matrices

Formalizes the finite-dimensional and infinite-dimensional (`ℕ`-indexed) matrix product theorems
for semi-separable matrices from Section 3 and
Section 4 of Arieh Iserles, *On semi-separability and differentiation matrices*
(`arXiv:2512.07365v1`), showing that the product of a semi-separable matrix of rank `s` and a
semi-separable matrix of rank `r` is semi-separable of rank at most `r + s`, with explicit
compressed `(r + s)`-generators.

## Main declarations

- `Papers.arxiv_2512_07365.IsSemiSeparableRankLe.mul`,
  `Papers.arxiv_2512_07365.semiSeparableSetLe_mul_subset`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.mulFin`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.toMatrix_mulFin`,
  `Papers.arxiv_2512_07365.isOffDiagSemiseparable_mul`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.mulRankOneFin`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.toMatrix_mulRankOneFin`: finite-dimensional
  submatrix-rank, canonical off-diagonal semiseparable, and explicit generator product theorems
  (`s` times `r` gives `r + s`).
- `Papers.arxiv_2512_07365.infMatrixMul`, `Papers.arxiv_2512_07365.infMatrixMul_def`,
  `Papers.arxiv_2512_07365.infMatrixMul_apply`,
  `Papers.arxiv_2512_07365.InfMatrixMulSummable`,
  `Papers.arxiv_2512_07365.infMatrixMulSummable_def`,
  `Papers.arxiv_2512_07365.infMatrixMulSummable_iff`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.mulNat`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.infMatrixMulSummable_of_semiSeparableGen`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.toMatrix_mulNat`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.isSemiSeparableRankLe_infMatrixMul`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.isOffDiagSemiseparable_infMatrixMul`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.mulRankOneNat`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.infMatrixMulSummable_of_rankOne`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.toMatrix_mulRankOneNat`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.isSemiSeparableRankLe_infMatrixMul_rankOne`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.isOffDiagSemiseparable_infMatrixMul_rankOne`:
  infinite-dimensional (`ℕ`-indexed) semi-separable matrix products and compressed
  `(r + s)`-generators under unconditional tail summability.

## Source correspondence

- `\label{lemma:3.2}` and `\label{eq:3.2}`–`\label{eq:3.3}` (`SemiSeparability_paper.tex`,
  lines 350–394): `SemiSeparableGen.mulRankOneFin`, `SemiSeparableGen.toMatrix_mulRankOneFin`,
  `infMatrixMul`, `InfMatrixMulSummable`, `SemiSeparableGen.mulRankOneNat`,
  `SemiSeparableGen.infMatrixMulSummable_of_rankOne`, `SemiSeparableGen.toMatrix_mulRankOneNat`,
  `SemiSeparableGen.isSemiSeparableRankLe_infMatrixMul_rankOne`,
  `SemiSeparableGen.isOffDiagSemiseparable_infMatrixMul_rankOne`.
- `\label{thm:3.3}` (`SemiSeparability_paper.tex`, lines 396–422) and Section 4 (line 463):
  `IsSemiSeparableRankLe.mul`, `semiSeparableSetLe_mul_subset`, `SemiSeparableGen.mulFin`,
  `SemiSeparableGen.toMatrix_mulFin`, `isOffDiagSemiseparable_mul`, `SemiSeparableGen.mulNat`,
  `SemiSeparableGen.infMatrixMulSummable_of_semiSeparableGen`, `SemiSeparableGen.toMatrix_mulNat`,
  `SemiSeparableGen.isSemiSeparableRankLe_infMatrixMul`,
  `SemiSeparableGen.isOffDiagSemiseparable_infMatrixMul`.

## Formalization Notes

- In `\label{lemma:3.2}` (`SemiSeparability_paper.tex`, line 352), the prose states that
  $\mathcal{A}$ and $\mathcal{B}$ are skew-symmetric, whereas display `\label{eq:3.2}` and the
  explicit rank-2 generator formulas (lines 373–379, later invoked on general summands in the
  proof of `\label{thm:3.3}` at lines 402–418) hold without skew-symmetry; we formalize both
  `SemiSeparableGen.mulRankOneFin` and `SemiSeparableGen.mulRankOneNat` for general rank-1
  generators. In `\label{eq:3.3}` (line 369), $|\sum_{k=0}^\infty \mathbf{b}_k \mathbf{s}_k| <
  \infty$ is formalized via unconditional summability `Summable fun k : ℕ ↦ b k * s k` in `ℝ`.
-/

public section

namespace Papers.arxiv_2512_07365

open Matrix
open scoped Matrix Pointwise

/-! ### 1. Algebraic Grouping Helpers -/

section ProductAlgebraHelpers

private lemma sum_finset_mul_sum {I R : Type*} [CommSemiring R] {s r : ℕ} (S : Finset I)
    (a : Fin s → R) (b : Fin s → I → R) (p : Fin r → I → R) (q : Fin r → R) :
    ∑ u ∈ S, (∑ k : Fin s, a k * b k u) * (∑ ℓ : Fin r, p ℓ u * q ℓ) =
      ∑ k : Fin s, ∑ ℓ : Fin r, a k * q ℓ * (∑ u ∈ S, b k u * p ℓ u) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring

private lemma sum_fin_add_elim {I R : Type*} [CommSemiring R] {r s : ℕ}
    (U₁ : Fin r → I → R) (U₂ : Fin s → I → R) (V₁ : Fin r → I → R) (V₂ : Fin s → I → R)
    (m n : I) :
    ∑ i : Fin (r + s),
      (Sum.elim U₁ U₂ (finSumFinEquiv.symm i) m) *
        (Sum.elim V₁ V₂ (finSumFinEquiv.symm i) n) =
      (∑ ℓ : Fin r, U₁ ℓ m * V₁ ℓ n) + (∑ k : Fin s, U₂ k m * V₂ k n) := by
  rw [← (finSumFinEquiv (m := r) (n := s)).sum_comp, Fintype.sum_sum_type]
  simp

private lemma upper_five_split_identity {R : Type*} [CommRing R] {s r : ℕ}
    (a d b_n : Fin s → R) (f r₀ : R) (p_m q t : Fin r → R)
    (ep_m bp_m bp_n bs_n : Fin s → Fin r → R) :
    (∑ k : Fin s, ∑ ℓ : Fin r, d k * q ℓ * ep_m k ℓ) +
      f * (∑ ℓ : Fin r, p_m ℓ * q ℓ) +
      (∑ k : Fin s, ∑ ℓ : Fin r, a k * q ℓ * (bp_n k ℓ - bp_m k ℓ)) +
      (∑ k : Fin s, a k * b_n k) * r₀ +
      (∑ k : Fin s, ∑ ℓ : Fin r, a k * t ℓ * bs_n k ℓ) =
    (∑ ℓ : Fin r, ((∑ k : Fin s, d k * ep_m k ℓ) + f * p_m ℓ -
        (∑ k : Fin s, a k * bp_m k ℓ)) * q ℓ) +
      (∑ k : Fin s, a k * ((∑ ℓ : Fin r, q ℓ * bp_n k ℓ) + b_n k * r₀ +
        (∑ ℓ : Fin r, t ℓ * bs_n k ℓ))) := by
  simp only [sub_eq_add_neg, mul_add, add_mul, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun ℓ k ↦ d k * ep_m k ℓ * q ℓ),
    Finset.sum_comm (f := fun ℓ k ↦ a k * bp_m k ℓ * q ℓ)]
  simp only [mul_left_comm, mul_comm]
  abel

private lemma lower_five_split_identity {R : Type*} [CommRing R] {s r : ℕ}
    (a d e_n : Fin s → R) (f r₀ : R) (s_m q t : Fin r → R)
    (ep_n es_n es_m bs_m : Fin s → Fin r → R) :
    (∑ k : Fin s, ∑ ℓ : Fin r, d k * q ℓ * ep_n k ℓ) +
      (∑ k : Fin s, d k * e_n k) * r₀ +
      (∑ k : Fin s, ∑ ℓ : Fin r, d k * t ℓ * (es_m k ℓ - es_n k ℓ)) +
      f * (∑ ℓ : Fin r, s_m ℓ * t ℓ) +
      (∑ k : Fin s, ∑ ℓ : Fin r, a k * t ℓ * bs_m k ℓ) =
    (∑ ℓ : Fin r, ((∑ k : Fin s, d k * es_m k ℓ) + f * s_m ℓ +
        (∑ k : Fin s, a k * bs_m k ℓ)) * t ℓ) +
      (∑ k : Fin s, d k * ((∑ ℓ : Fin r, q ℓ * ep_n k ℓ) + e_n k * r₀ -
        (∑ ℓ : Fin r, t ℓ * es_n k ℓ))) := by
  simp only [sub_eq_add_neg, mul_add, add_mul, mul_neg, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun ℓ k ↦ d k * es_m k ℓ * t ℓ),
    Finset.sum_comm (f := fun ℓ k ↦ a k * bs_m k ℓ * t ℓ)]
  simp only [mul_left_comm, mul_comm]
  abel

end ProductAlgebraHelpers

/-! ### 2. Finite-Dimensional Products of Semi-Separable Matrices -/

section FiniteProducts

private lemma rank_submatrix_mul_le_of_lt {I K : Type*} [LinearOrder I] [Fintype I] [Field K]
    {s r m n : ℕ} {A B : Matrix I I K} (hA : IsSemiSeparableRankLe s A)
    (hB : IsSemiSeparableRankLe r B) (rows : Fin m → I) (cols : Fin n → I)
    (hlt : ∀ i j, rows i < cols j) :
    ((A * B).submatrix rows cols).rank ≤ r + s := by
  rcases m with _ | m
  · exact (Matrix.rank_le_card_height _).trans (by simp)
  rcases n with _ | n
  · exact (Matrix.rank_le_card_width _).trans (by simp)
  let M : I := Finset.univ.sup' Finset.univ_nonempty rows
  have hle : ∀ i, rows i ≤ M := fun i ↦ Finset.le_sup' rows (Finset.mem_univ i)
  have hMlt : ∀ j, M < cols j := fun j ↦
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hlt i j
  let A₁ : Matrix (Fin (m + 1)) {k : I // k ≤ M} K := A.submatrix rows Subtype.val
  let B₁ : Matrix {k : I // k ≤ M} (Fin (n + 1)) K := B.submatrix Subtype.val cols
  let A₂ : Matrix (Fin (m + 1)) {k : I // ¬ k ≤ M} K := A.submatrix rows Subtype.val
  let B₂ : Matrix {k : I // ¬ k ≤ M} (Fin (n + 1)) K := B.submatrix Subtype.val cols
  have hsplit : (A * B).submatrix rows cols = A₁ * B₁ + A₂ * B₂ := by
    ext i j
    simp only [submatrix_apply, Matrix.add_apply, Matrix.mul_apply, A₁, B₁, A₂, B₂]
    exact (Fintype.sum_subtype_add_sum_subtype (· ≤ M) fun k ↦ A (rows i) k * B k (cols j)).symm
  rw [hsplit]
  have hB₁ : B₁.rank ≤ r :=
    hB.rank_submatrix_le Subtype.val cols (Or.inl fun k j ↦ k.prop.trans_lt (hMlt j))
  have hA₂ : A₂.rank ≤ s :=
    hA.rank_submatrix_le rows Subtype.val
      (Or.inl fun i k ↦ (hle i).trans_lt (not_le.mp k.prop))
  exact (Matrix.rank_add_le _ _).trans
    (Nat.add_le_add ((Matrix.rank_mul_le_right A₁ B₁).trans hB₁)
      ((Matrix.rank_mul_le_left A₂ B₂).trans hA₂))

/-- On a finite linearly ordered index set over a field, if `A` has semi-separable submatrix rank
at most `s` and `B` has semi-separable submatrix rank at most `r`, then `A * B` has semi-separable
submatrix rank at most `r + s`. -/
theorem IsSemiSeparableRankLe.mul {I K : Type*} [LinearOrder I] [Fintype I] [Field K]
    {s r : ℕ} {A B : Matrix I I K} (hA : IsSemiSeparableRankLe s A)
    (hB : IsSemiSeparableRankLe r B) :
    IsSemiSeparableRankLe (r + s) (A * B) := by
  intro m n rows cols hsep
  rcases hsep with hlt | hgt
  · exact rank_submatrix_mul_le_of_lt hA hB rows cols hlt
  · have htr : ((A * B).submatrix rows cols).rank = ((Bᵀ * Aᵀ).submatrix cols rows).rank := by
      rw [← Matrix.rank_transpose ((A * B).submatrix rows cols)]
      congr 1
      ext i j
      simp [Matrix.mul_apply, mul_comm]
    rw [htr, Nat.add_comm]
    exact rank_submatrix_mul_le_of_lt hB.transpose hA.transpose cols rows fun j i ↦ hgt i j

/-- Pointwise set multiplication satisfies
$\mathbf{T}_{I, s} \cdot \mathbf{T}_{I, r} \subseteq \mathbf{T}_{I, r + s}$ on finite linearly
ordered index sets over a field. -/
theorem semiSeparableSetLe_mul_subset (I K : Type*) [LinearOrder I] [Fintype I] [Field K]
    (s r : ℕ) :
    semiSeparableSetLe I K s * semiSeparableSetLe I K r ⊆ semiSeparableSetLe I K (r + s) := by
  rintro _ ⟨A, hA, B, hB, rfl⟩
  exact hA.mul hB

private lemma sum_univ_split_diag {I α : Type*} [LinearOrder I] [Fintype I] [AddCommMonoid α]
    (n : I) (φ : I → α) :
    ∑ k : I, φ k =
      (∑ k ∈ Finset.univ.filter (· < n), φ k) + φ n +
      (∑ k ∈ Finset.univ.filter (n < ·), φ k) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ n)]
  congr 1
  · have hpart : Finset.univ.filter (· ≤ n) =
        Finset.univ.filter (· < n) ∪ {n} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, le_iff_lt_or_eq]
    rw [hpart, Finset.sum_union]
    · simp
    · simp
  · congr 1
    ext k
    simp [not_le]

private lemma sum_univ_split_of_lt {I α : Type*} [LinearOrder I] [Fintype I] [AddCommMonoid α]
    {x y : I} (hxy : x < y) (φ : I → α) :
    ∑ k : I, φ k =
      (∑ k ∈ Finset.univ.filter (· < x), φ k) + φ x +
      (∑ k ∈ Finset.univ.filter (fun k ↦ x < k ∧ k < y), φ k) + φ y +
      (∑ k ∈ Finset.univ.filter (y < ·), φ k) := by
  rw [sum_univ_split_diag y φ]
  have hsub : Finset.univ.filter (· < y) =
      (Finset.univ.filter (· < x) ∪ {x}) ∪
        Finset.univ.filter (fun k ↦ x < k ∧ k < y) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton]
    refine ⟨fun hky ↦ ?_, ?_⟩
    · rcases lt_trichotomy k x with hkx | rfl | hxk
      · exact Or.inl (Or.inl hkx)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨hxk, hky⟩
    · rintro ((hkx | rfl) | ⟨_, hky⟩)
      · exact hkx.trans hxy
      · exact hxy
      · exact hky
  have hdisj₁ : Disjoint (Finset.univ.filter (· < x) ∪ {x})
      (Finset.univ.filter (fun k ↦ x < k ∧ k < y)) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    rintro k (hkx | rfl) ⟨hxk, _⟩
    · exact hkx.not_gt hxk
    · exact hxk.false
  rw [hsub, Finset.sum_union hdisj₁, Finset.sum_union (by simp)]
  simp [add_assoc]

private lemma sum_filter_Ioo_eq_sub {I α : Type*} [LinearOrder I] [Fintype I] [AddCommGroup α]
    {x y : I} (hxy : x < y) (ψ : I → α) :
    ∑ k ∈ Finset.univ.filter (fun k ↦ x < k ∧ k < y), ψ k =
      (∑ k ∈ Finset.univ.filter (· < y), ψ k) -
      (∑ k ∈ Finset.univ.filter (· ≤ x), ψ k) := by
  have hpart : Finset.univ.filter (· < y) =
      Finset.univ.filter (· ≤ x) ∪ Finset.univ.filter (fun k ↦ x < k ∧ k < y) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun hky ↦ (le_or_gt k x).imp id (fun hxk ↦ ⟨hxk, hky⟩),
      fun h ↦ h.elim (fun hkx ↦ hkx.trans_lt hxy) And.right⟩
  have hdisj : Disjoint (Finset.univ.filter (· ≤ x))
      (Finset.univ.filter (fun k ↦ x < k ∧ k < y)) := by
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    exact hk₁.not_gt hk₂.1
  rw [hpart, Finset.sum_union hdisj, add_sub_cancel_left]

/-- Compressed `(r + s)`-generator for the product `G₁.toMatrix * G₂.toMatrix` of finite
semi-separable generators `G₁ : SemiSeparableGen I R s` and `G₂ : SemiSeparableGen I R r`,
grouping the `s * r` pairwise rank-2 products via `finSumFinEquiv` along shared left/right
factors. -/
def SemiSeparableGen.mulFin {I R : Type*} [LinearOrder I] [Fintype I] [CommRing R] {s r : ℕ}
    (G₁ : SemiSeparableGen I R s) (G₂ : SemiSeparableGen I R r) :
    SemiSeparableGen I R (r + s) where
  upperRow := Sum.elim
    (fun ℓ m ↦
      (∑ k : Fin s, G₁.lowerRow k m *
        (∑ u ∈ Finset.univ.filter (· < m), G₁.lowerCol k u * G₂.upperRow ℓ u)) +
      G₁.diag m * G₂.upperRow ℓ m -
      (∑ k : Fin s, G₁.upperRow k m *
        (∑ u ∈ Finset.univ.filter (· ≤ m), G₁.upperCol k u * G₂.upperRow ℓ u)))
    G₁.upperRow ∘ finSumFinEquiv.symm
  upperCol := Sum.elim
    G₂.upperCol
    (fun k n ↦
      (∑ ℓ : Fin r, G₂.upperCol ℓ n *
        (∑ u ∈ Finset.univ.filter (· < n), G₁.upperCol k u * G₂.upperRow ℓ u)) +
      G₁.upperCol k n * G₂.diag n +
      (∑ ℓ : Fin r, G₂.lowerCol ℓ n *
        (∑ u ∈ Finset.univ.filter (n < ·), G₁.upperCol k u * G₂.lowerRow ℓ u))) ∘
      finSumFinEquiv.symm
  diag := fun n ↦
    (∑ k : Fin s, ∑ ℓ : Fin r, G₁.lowerRow k n * G₂.upperCol ℓ n *
      (∑ u ∈ Finset.univ.filter (· < n), G₁.lowerCol k u * G₂.upperRow ℓ u)) +
    G₁.diag n * G₂.diag n +
    (∑ k : Fin s, ∑ ℓ : Fin r, G₁.upperRow k n * G₂.lowerCol ℓ n *
      (∑ u ∈ Finset.univ.filter (n < ·), G₁.upperCol k u * G₂.lowerRow ℓ u))
  lowerRow := Sum.elim
    (fun ℓ m ↦
      (∑ k : Fin s, G₁.lowerRow k m *
        (∑ u ∈ Finset.univ.filter (· < m), G₁.lowerCol k u * G₂.lowerRow ℓ u)) +
      G₁.diag m * G₂.lowerRow ℓ m +
      (∑ k : Fin s, G₁.upperRow k m *
        (∑ u ∈ Finset.univ.filter (m < ·), G₁.upperCol k u * G₂.lowerRow ℓ u)))
    G₁.lowerRow ∘ finSumFinEquiv.symm
  lowerCol := Sum.elim
    G₂.lowerCol
    (fun k n ↦
      (∑ ℓ : Fin r, G₂.upperCol ℓ n *
        (∑ u ∈ Finset.univ.filter (· < n), G₁.lowerCol k u * G₂.upperRow ℓ u)) +
      G₁.lowerCol k n * G₂.diag n -
      (∑ ℓ : Fin r, G₂.lowerCol ℓ n *
        (∑ u ∈ Finset.univ.filter (· ≤ n), G₁.lowerCol k u * G₂.lowerRow ℓ u))) ∘
      finSumFinEquiv.symm

/-- The matrix assembled from `G₁.mulFin G₂` equals `G₁.toMatrix * G₂.toMatrix` for all
`s, r : ℕ`. -/
theorem SemiSeparableGen.toMatrix_mulFin {I R : Type*} [LinearOrder I] [Fintype I] [CommRing R]
    {s r : ℕ} (G₁ : SemiSeparableGen I R s) (G₂ : SemiSeparableGen I R r) :
    (G₁.mulFin G₂).toMatrix = G₁.toMatrix * G₂.toMatrix := by
  ext m n
  rw [Matrix.mul_apply]
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · rw [SemiSeparableGen.toMatrix_apply_of_lt _ hmn, sum_univ_split_of_lt hmn]
    have h₁ : ∑ u ∈ Finset.univ.filter (· < m), G₁.toMatrix m u * G₂.toMatrix u n =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.lowerRow k m * G₂.upperCol ℓ n *
          (∑ u ∈ Finset.univ.filter (· < m), G₁.lowerCol k u * G₂.upperRow ℓ u) := by
      rw [← sum_finset_mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        have hum : u < m := (Finset.mem_filter.mp hu).2
        rw [G₁.toMatrix_apply_of_gt hum, G₂.toMatrix_apply_of_lt (hum.trans hmn)]
    have h₂ : ∑ u ∈ Finset.univ.filter (fun u ↦ m < u ∧ u < n),
          G₁.toMatrix m u * G₂.toMatrix u n =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.upperRow k m * G₂.upperCol ℓ n *
          ((∑ u ∈ Finset.univ.filter (· < n), G₁.upperCol k u * G₂.upperRow ℓ u) -
           (∑ u ∈ Finset.univ.filter (· ≤ m), G₁.upperCol k u * G₂.upperRow ℓ u)) := by
      simp_rw [← sum_filter_Ioo_eq_sub hmn]
      rw [← sum_finset_mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        obtain ⟨hmu, hun⟩ := (Finset.mem_filter.mp hu).2
        rw [G₁.toMatrix_apply_of_lt hmu, G₂.toMatrix_apply_of_lt hun]
    have h₃ : ∑ u ∈ Finset.univ.filter (n < ·), G₁.toMatrix m u * G₂.toMatrix u n =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.upperRow k m * G₂.lowerCol ℓ n *
          (∑ u ∈ Finset.univ.filter (n < ·), G₁.upperCol k u * G₂.lowerRow ℓ u) := by
      rw [← sum_finset_mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        have hnu : n < u := (Finset.mem_filter.mp hu).2
        rw [G₁.toMatrix_apply_of_lt (hmn.trans hnu), G₂.toMatrix_apply_of_gt hnu]
    rw [h₁, h₂, h₃, G₁.toMatrix_apply_diag, G₂.toMatrix_apply_of_lt hmn,
      G₁.toMatrix_apply_of_lt hmn, G₂.toMatrix_apply_diag, SemiSeparableGen.mulFin]
    exact (sum_fin_add_elim _ _ _ _ m n).trans
      (upper_five_split_identity _ _ _ _ _ _ _ _ _ _ _ _).symm
  · rw [SemiSeparableGen.toMatrix_apply_diag, sum_univ_split_diag m]
    have h₁ : ∑ u ∈ Finset.univ.filter (· < m), G₁.toMatrix m u * G₂.toMatrix u m =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.lowerRow k m * G₂.upperCol ℓ m *
          (∑ u ∈ Finset.univ.filter (· < m), G₁.lowerCol k u * G₂.upperRow ℓ u) := by
      rw [← sum_finset_mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        have hum : u < m := (Finset.mem_filter.mp hu).2
        rw [G₁.toMatrix_apply_of_gt hum, G₂.toMatrix_apply_of_lt hum]
    have h₃ : ∑ u ∈ Finset.univ.filter (m < ·), G₁.toMatrix m u * G₂.toMatrix u m =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.upperRow k m * G₂.lowerCol ℓ m *
          (∑ u ∈ Finset.univ.filter (m < ·), G₁.upperCol k u * G₂.lowerRow ℓ u) := by
      rw [← sum_finset_mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        have hmu : m < u := (Finset.mem_filter.mp hu).2
        rw [G₁.toMatrix_apply_of_lt hmu, G₂.toMatrix_apply_of_gt hmu]
    rw [h₁, h₃, G₁.toMatrix_apply_diag, G₂.toMatrix_apply_diag, SemiSeparableGen.mulFin]
  · rw [SemiSeparableGen.toMatrix_apply_of_gt _ hnm, sum_univ_split_of_lt hnm]
    have h₁ : ∑ u ∈ Finset.univ.filter (· < n), G₁.toMatrix m u * G₂.toMatrix u n =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.lowerRow k m * G₂.upperCol ℓ n *
          (∑ u ∈ Finset.univ.filter (· < n), G₁.lowerCol k u * G₂.upperRow ℓ u) := by
      rw [← sum_finset_mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        have hun : u < n := (Finset.mem_filter.mp hu).2
        rw [G₁.toMatrix_apply_of_gt (hun.trans hnm), G₂.toMatrix_apply_of_lt hun]
    have h₂ : ∑ u ∈ Finset.univ.filter (fun u ↦ n < u ∧ u < m),
          G₁.toMatrix m u * G₂.toMatrix u n =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.lowerRow k m * G₂.lowerCol ℓ n *
          ((∑ u ∈ Finset.univ.filter (· < m), G₁.lowerCol k u * G₂.lowerRow ℓ u) -
           (∑ u ∈ Finset.univ.filter (· ≤ n), G₁.lowerCol k u * G₂.lowerRow ℓ u)) := by
      simp_rw [← sum_filter_Ioo_eq_sub hnm]
      rw [← sum_finset_mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        obtain ⟨hnu, hum⟩ := (Finset.mem_filter.mp hu).2
        rw [G₁.toMatrix_apply_of_gt hum, G₂.toMatrix_apply_of_gt hnu]
    have h₃ : ∑ u ∈ Finset.univ.filter (m < ·), G₁.toMatrix m u * G₂.toMatrix u n =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.upperRow k m * G₂.lowerCol ℓ n *
          (∑ u ∈ Finset.univ.filter (m < ·), G₁.upperCol k u * G₂.lowerRow ℓ u) := by
      rw [← sum_finset_mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        have hmu : m < u := (Finset.mem_filter.mp hu).2
        rw [G₁.toMatrix_apply_of_lt hmu, G₂.toMatrix_apply_of_gt (hnm.trans hmu)]
    rw [h₁, h₂, h₃, G₁.toMatrix_apply_of_gt hnm, G₂.toMatrix_apply_diag,
      G₁.toMatrix_apply_diag, G₂.toMatrix_apply_of_gt hnm, SemiSeparableGen.mulFin]
    exact (sum_fin_add_elim _ _ _ _ m n).trans
      (lower_five_split_identity _ _ _ _ _ _ _ _ _ _ _ _).symm

/-- On a finite linearly ordered index set over a commutative ring, the product of an
off-diagonal semiseparable matrix of rank `s` and an off-diagonal semiseparable matrix of rank
`r` is off-diagonal semiseparable of rank `r + s`. -/
theorem isOffDiagSemiseparable_mul {I R : Type*} [LinearOrder I] [Fintype I] [CommRing R]
    {s r : ℕ} {A B : Matrix I I R} (hA : Matrix.IsOffDiagSemiseparable s A)
    (hB : Matrix.IsOffDiagSemiseparable r B) :
    Matrix.IsOffDiagSemiseparable (r + s) (A * B) := by
  obtain ⟨G₁, rfl⟩ := (exists_semiSeparableGen_iff_isOffDiagSemiseparable s A).mpr hA
  obtain ⟨G₂, rfl⟩ := (exists_semiSeparableGen_iff_isOffDiagSemiseparable r B).mpr hB
  rw [← G₁.toMatrix_mulFin G₂]
  exact (G₁.mulFin G₂).isOffDiagSemiseparable_toMatrix

/-- Explicit rank-2 semi-separable generator for the product of two rank-1 semi-separable
generators `G₁, G₂ : SemiSeparableGen I R 1` on a finite linearly ordered index set. -/
def SemiSeparableGen.mulRankOneFin {I R : Type*} [LinearOrder I] [Fintype I] [CommRing R]
    (G₁ G₂ : SemiSeparableGen I R 1) : SemiSeparableGen I R 2 where
  upperRow := ![
    fun m ↦
      G₁.lowerRow 0 m * (∑ k ∈ Finset.univ.filter (· < m), G₁.lowerCol 0 k * G₂.upperRow 0 k) +
      G₁.diag m * G₂.upperRow 0 m -
      G₁.upperRow 0 m * (∑ k ∈ Finset.univ.filter (· ≤ m), G₁.upperCol 0 k * G₂.upperRow 0 k),
    G₁.upperRow 0]
  upperCol := ![
    G₂.upperCol 0,
    fun n ↦
      G₂.upperCol 0 n * (∑ k ∈ Finset.univ.filter (· < n), G₁.upperCol 0 k * G₂.upperRow 0 k) +
      G₁.upperCol 0 n * G₂.diag n +
      G₂.lowerCol 0 n * (∑ k ∈ Finset.univ.filter (n < ·), G₁.upperCol 0 k * G₂.lowerRow 0 k)]
  diag := fun n ↦
    G₁.lowerRow 0 n * G₂.upperCol 0 n *
      (∑ k ∈ Finset.univ.filter (· < n), G₁.lowerCol 0 k * G₂.upperRow 0 k) +
    G₁.diag n * G₂.diag n +
    G₁.upperRow 0 n * G₂.lowerCol 0 n *
      (∑ k ∈ Finset.univ.filter (n < ·), G₁.upperCol 0 k * G₂.lowerRow 0 k)
  lowerRow := ![
    G₁.lowerRow 0,
    fun m ↦
      G₁.lowerRow 0 m * (∑ k ∈ Finset.univ.filter (· < m), G₁.lowerCol 0 k * G₂.lowerRow 0 k) +
      G₁.diag m * G₂.lowerRow 0 m +
      G₁.upperRow 0 m * (∑ k ∈ Finset.univ.filter (m < ·), G₁.upperCol 0 k * G₂.lowerRow 0 k)]
  lowerCol := ![
    fun n ↦
      G₂.upperCol 0 n * (∑ k ∈ Finset.univ.filter (· < n), G₁.lowerCol 0 k * G₂.upperRow 0 k) +
      G₁.lowerCol 0 n * G₂.diag n -
      G₂.lowerCol 0 n * (∑ k ∈ Finset.univ.filter (· ≤ n), G₁.lowerCol 0 k * G₂.lowerRow 0 k),
    G₂.lowerCol 0]

/-- The matrix assembled from `G₁.mulRankOneFin G₂` equals the matrix product
`G₁.toMatrix * G₂.toMatrix`. -/
theorem SemiSeparableGen.toMatrix_mulRankOneFin {I R : Type*} [LinearOrder I] [Fintype I]
    [CommRing R] (G₁ G₂ : SemiSeparableGen I R 1) :
    (G₁.mulRankOneFin G₂).toMatrix = G₁.toMatrix * G₂.toMatrix := by
  rw [← G₁.toMatrix_mulFin G₂]
  ext m n
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · rw [SemiSeparableGen.toMatrix_apply_of_lt _ hmn, SemiSeparableGen.toMatrix_apply_of_lt _ hmn,
      Fin.sum_univ_two, SemiSeparableGen.mulFin]
    dsimp only [Function.comp_apply]
    rw [sum_fin_add_elim]
    simp [SemiSeparableGen.mulRankOneFin]
  · simp [SemiSeparableGen.mulRankOneFin, SemiSeparableGen.mulFin]
  · rw [SemiSeparableGen.toMatrix_apply_of_gt _ hnm, SemiSeparableGen.toMatrix_apply_of_gt _ hnm,
      Fin.sum_univ_two, SemiSeparableGen.mulFin]
    dsimp only [Function.comp_apply]
    rw [sum_fin_add_elim]
    simp [SemiSeparableGen.mulRankOneFin, add_comm]

end FiniteProducts

/-! ### 3. Infinite-Dimensional (`ℕ`-Indexed) Products of Semi-Separable Matrices -/

section InfiniteProducts

/-- Entrywise infinite-dimensional product of `ℕ`-indexed real matrices, defined by
`(infMatrixMul A B) m n = ∑' k : ℕ, A m k * B k n` whenever `InfMatrixMulSummable A B` holds. -/
@[expose] noncomputable def infMatrixMul (A B : Matrix ℕ ℕ ℝ) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun m n ↦ ∑' k : ℕ, A m k * B k n

theorem infMatrixMul_def (A B : Matrix ℕ ℕ ℝ) :
    infMatrixMul A B = Matrix.of fun m n ↦ ∑' k : ℕ, A m k * B k n :=
  rfl

@[simp, grind =]
theorem infMatrixMul_apply (A B : Matrix ℕ ℕ ℝ) (m n : ℕ) :
    infMatrixMul A B m n = ∑' k : ℕ, A m k * B k n :=
  rfl

/-- Unconditional entrywise summability of the infinite-dimensional matrix product
`infMatrixMul A B`: for every `m, n : ℕ`, the series `k ↦ A m k * B k n` is summable in `ℝ`. -/
def InfMatrixMulSummable (A B : Matrix ℕ ℕ ℝ) : Prop :=
  ∀ m n : ℕ, Summable fun k : ℕ ↦ A m k * B k n

theorem infMatrixMulSummable_def (A B : Matrix ℕ ℕ ℝ) :
    InfMatrixMulSummable A B ↔ ∀ m n : ℕ, Summable fun k : ℕ ↦ A m k * B k n :=
  Iff.rfl

@[simp, grind =]
theorem infMatrixMulSummable_iff {A B : Matrix ℕ ℕ ℝ} :
    InfMatrixMulSummable A B ↔ ∀ m n : ℕ, Summable fun k : ℕ ↦ A m k * B k n :=
  Iff.rfl

private lemma sum_range_succ_split_of_lt {α : Type*} [AddCommMonoid α] {x y : ℕ} (hxy : x < y)
    (φ : ℕ → α) :
    ∑ k ∈ Finset.range (y + 1), φ k =
      (∑ k ∈ Finset.range x, φ k) + φ x +
      (∑ k ∈ Finset.Ico (x + 1) y, φ k) + φ y := by
  rw [Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico φ (Nat.succ_le_of_lt hxy),
    Finset.sum_range_succ]

private lemma sum_Ico_eq_sub_range {α : Type*} [AddCommGroup α] {x y : ℕ} (hxy : x < y)
    (ψ : ℕ → α) :
    ∑ k ∈ Finset.Ico (x + 1) y, ψ k =
      (∑ k ∈ Finset.range y, ψ k) - (∑ k ∈ Finset.range (x + 1), ψ k) := by
  rw [← Finset.sum_range_add_sum_Ico ψ (Nat.succ_le_of_lt hxy), add_sub_cancel_left]

private lemma tsum_tail_mul_sum {s r : ℕ} (N : ℕ)
    (a : Fin s → ℝ) (b : Fin s → ℕ → ℝ) (s_row : Fin r → ℕ → ℝ) (t : Fin r → ℝ)
    (h : ∀ (k : Fin s) (ℓ : Fin r), Summable fun n : ℕ ↦ b k n * s_row ℓ n) :
    (∑' j : ℕ, (∑ k : Fin s, a k * b k (j + N)) * (∑ ℓ : Fin r, s_row ℓ (j + N) * t ℓ)) =
      ∑ k : Fin s, ∑ ℓ : Fin r, a k * t ℓ * (∑' j : ℕ, b k (j + N) * s_row ℓ (j + N)) := by
  have hsum : ∀ (k : Fin s) (ℓ : Fin r),
      Summable fun j : ℕ ↦ a k * t ℓ * (b k (j + N) * s_row ℓ (j + N)) :=
    fun k ℓ ↦ ((summable_nat_add_iff N).mpr (h k ℓ)).mul_left (a k * t ℓ)
  have hcongr : (fun j : ℕ ↦ (∑ k : Fin s, a k * b k (j + N)) *
        (∑ ℓ : Fin r, s_row ℓ (j + N) * t ℓ)) =
      fun j : ℕ ↦ ∑ k : Fin s, ∑ ℓ : Fin r,
        a k * t ℓ * (b k (j + N) * s_row ℓ (j + N)) := by
    ext j
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [hcongr, Summable.tsum_finsetSum fun k _ ↦ summable_sum fun ℓ _ ↦ hsum k ℓ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Summable.tsum_finsetSum fun ℓ _ ↦ hsum k ℓ]
  exact Finset.sum_congr rfl fun ℓ _ ↦ tsum_mul_left

/-- Compressed `(r + s)`-generator for the infinite-dimensional product
`infMatrixMul G₁.toMatrix G₂.toMatrix` of `G₁ : SemiSeparableGen ℕ ℝ s` and
`G₂ : SemiSeparableGen ℕ ℝ r`, valid whenever `n ↦ G₁.upperCol k n * G₂.lowerRow ℓ n` is summable
for every `k` and `ℓ`. -/
noncomputable def SemiSeparableGen.mulNat {s r : ℕ}
    (G₁ : SemiSeparableGen ℕ ℝ s) (G₂ : SemiSeparableGen ℕ ℝ r) :
    SemiSeparableGen ℕ ℝ (r + s) where
  upperRow := Sum.elim
    (fun ℓ m ↦
      (∑ k : Fin s, G₁.lowerRow k m *
        (∑ u ∈ Finset.range m, G₁.lowerCol k u * G₂.upperRow ℓ u)) +
      G₁.diag m * G₂.upperRow ℓ m -
      (∑ k : Fin s, G₁.upperRow k m *
        (∑ u ∈ Finset.range (m + 1), G₁.upperCol k u * G₂.upperRow ℓ u)))
    G₁.upperRow ∘ finSumFinEquiv.symm
  upperCol := Sum.elim
    G₂.upperCol
    (fun k n ↦
      (∑ ℓ : Fin r, G₂.upperCol ℓ n *
        (∑ u ∈ Finset.range n, G₁.upperCol k u * G₂.upperRow ℓ u)) +
      G₁.upperCol k n * G₂.diag n +
      (∑ ℓ : Fin r, G₂.lowerCol ℓ n *
        (∑' j : ℕ, G₁.upperCol k (j + n + 1) * G₂.lowerRow ℓ (j + n + 1)))) ∘
      finSumFinEquiv.symm
  diag := fun n ↦
    (∑ k : Fin s, ∑ ℓ : Fin r, G₁.lowerRow k n * G₂.upperCol ℓ n *
      (∑ u ∈ Finset.range n, G₁.lowerCol k u * G₂.upperRow ℓ u)) +
    G₁.diag n * G₂.diag n +
    (∑ k : Fin s, ∑ ℓ : Fin r, G₁.upperRow k n * G₂.lowerCol ℓ n *
      (∑' j : ℕ, G₁.upperCol k (j + n + 1) * G₂.lowerRow ℓ (j + n + 1)))
  lowerRow := Sum.elim
    (fun ℓ m ↦
      (∑ k : Fin s, G₁.lowerRow k m *
        (∑ u ∈ Finset.range m, G₁.lowerCol k u * G₂.lowerRow ℓ u)) +
      G₁.diag m * G₂.lowerRow ℓ m +
      (∑ k : Fin s, G₁.upperRow k m *
        (∑' j : ℕ, G₁.upperCol k (j + m + 1) * G₂.lowerRow ℓ (j + m + 1))))
    G₁.lowerRow ∘ finSumFinEquiv.symm
  lowerCol := Sum.elim
    G₂.lowerCol
    (fun k n ↦
      (∑ ℓ : Fin r, G₂.upperCol ℓ n *
        (∑ u ∈ Finset.range n, G₁.lowerCol k u * G₂.upperRow ℓ u)) +
      G₁.lowerCol k n * G₂.diag n -
      (∑ ℓ : Fin r, G₂.lowerCol ℓ n *
        (∑ u ∈ Finset.range (n + 1), G₁.lowerCol k u * G₂.lowerRow ℓ u))) ∘
      finSumFinEquiv.symm

/-- Pairwise unconditional summability of `n ↦ G₁.upperCol k n * G₂.lowerRow ℓ n` implies
entrywise summability of `infMatrixMul G₁.toMatrix G₂.toMatrix`. -/
theorem SemiSeparableGen.infMatrixMulSummable_of_semiSeparableGen {s r : ℕ}
    {G₁ : SemiSeparableGen ℕ ℝ s} {G₂ : SemiSeparableGen ℕ ℝ r}
    (h : ∀ (k : Fin s) (ℓ : Fin r),
      Summable fun n : ℕ ↦ G₁.upperCol k n * G₂.lowerRow ℓ n) :
    InfMatrixMulSummable G₁.toMatrix G₂.toMatrix := by
  intro m n
  let N := max m n + 1
  rw [← summable_nat_add_iff N]
  have htail : (fun j : ℕ ↦ G₁.toMatrix m (j + N) * G₂.toMatrix (j + N) n) =
      fun j : ℕ ↦ ∑ k : Fin s, ∑ ℓ : Fin r,
        (G₁.upperRow k m * G₂.lowerCol ℓ n) *
          (G₁.upperCol k (j + N) * G₂.lowerRow ℓ (j + N)) := by
    ext j
    have hm : m < j + N := by omega
    have hn : n < j + N := by omega
    rw [G₁.toMatrix_apply_of_lt hm, G₂.toMatrix_apply_of_gt hn, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [htail]
  exact summable_sum fun k _ ↦ summable_sum fun ℓ _ ↦
    ((summable_nat_add_iff N).mpr (h k ℓ)).mul_left _

/-- Under pairwise unconditional summability of `n ↦ G₁.upperCol k n * G₂.lowerRow ℓ n`, the
matrix assembled from `G₁.mulNat G₂` equals `infMatrixMul G₁.toMatrix G₂.toMatrix`. -/
theorem SemiSeparableGen.toMatrix_mulNat {s r : ℕ}
    {G₁ : SemiSeparableGen ℕ ℝ s} {G₂ : SemiSeparableGen ℕ ℝ r}
    (h : ∀ (k : Fin s) (ℓ : Fin r),
      Summable fun n : ℕ ↦ G₁.upperCol k n * G₂.lowerRow ℓ n) :
    (G₁.mulNat G₂).toMatrix = infMatrixMul G₁.toMatrix G₂.toMatrix := by
  ext m n
  rw [infMatrixMul_apply]
  have hsum := G₁.infMatrixMulSummable_of_semiSeparableGen h m n
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · rw [SemiSeparableGen.toMatrix_apply_of_lt _ hmn, ← hsum.sum_add_tsum_nat_add (n + 1),
      sum_range_succ_split_of_lt hmn]
    have h₁ : ∑ u ∈ Finset.range m, G₁.toMatrix m u * G₂.toMatrix u n =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.lowerRow k m * G₂.upperCol ℓ n *
          (∑ u ∈ Finset.range m, G₁.lowerCol k u * G₂.upperRow ℓ u) := by
      rw [← sum_finset_mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        have hum : u < m := Finset.mem_range.mp hu
        rw [G₁.toMatrix_apply_of_gt hum, G₂.toMatrix_apply_of_lt (hum.trans hmn)]
    have h₂ : ∑ u ∈ Finset.Ico (m + 1) n, G₁.toMatrix m u * G₂.toMatrix u n =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.upperRow k m * G₂.upperCol ℓ n *
          ((∑ u ∈ Finset.range n, G₁.upperCol k u * G₂.upperRow ℓ u) -
           (∑ u ∈ Finset.range (m + 1), G₁.upperCol k u * G₂.upperRow ℓ u)) := by
      simp_rw [← sum_Ico_eq_sub_range hmn]
      rw [← sum_finset_mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        obtain ⟨hmu, hun⟩ := Finset.mem_Ico.mp hu
        rw [G₁.toMatrix_apply_of_lt (Nat.lt_of_succ_le hmu), G₂.toMatrix_apply_of_lt hun]
    have h₃ : (∑' j : ℕ, G₁.toMatrix m (j + (n + 1)) * G₂.toMatrix (j + (n + 1)) n) =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.upperRow k m * G₂.lowerCol ℓ n *
          (∑' j : ℕ, G₁.upperCol k (j + n + 1) * G₂.lowerRow ℓ (j + n + 1)) := by
      have heq := tsum_tail_mul_sum (n + 1) (fun k ↦ G₁.upperRow k m) G₁.upperCol
        G₂.lowerRow (fun ℓ ↦ G₂.lowerCol ℓ n) h
      simp_rw [← Nat.add_assoc] at heq
      refine (tsum_congr fun j ↦ ?_).trans heq
      have hnu : n < j + n + 1 := by omega
      have hj : j + (n + 1) = j + n + 1 := by omega
      rw [hj, G₁.toMatrix_apply_of_lt (hmn.trans hnu), G₂.toMatrix_apply_of_gt hnu]
    rw [h₁, h₂, h₃, G₁.toMatrix_apply_diag, G₂.toMatrix_apply_of_lt hmn,
      G₁.toMatrix_apply_of_lt hmn, G₂.toMatrix_apply_diag, SemiSeparableGen.mulNat]
    exact (sum_fin_add_elim _ _ _ _ m n).trans
      (upper_five_split_identity _ _ _ _ _ _ _ _ _ _ _ _).symm
  · rw [SemiSeparableGen.toMatrix_apply_diag, ← hsum.sum_add_tsum_nat_add (m + 1),
      Finset.sum_range_succ]
    have h₁ : ∑ u ∈ Finset.range m, G₁.toMatrix m u * G₂.toMatrix u m =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.lowerRow k m * G₂.upperCol ℓ m *
          (∑ u ∈ Finset.range m, G₁.lowerCol k u * G₂.upperRow ℓ u) := by
      rw [← sum_finset_mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        have hum : u < m := Finset.mem_range.mp hu
        rw [G₁.toMatrix_apply_of_gt hum, G₂.toMatrix_apply_of_lt hum]
    have h₃ : (∑' j : ℕ, G₁.toMatrix m (j + (m + 1)) * G₂.toMatrix (j + (m + 1)) m) =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.upperRow k m * G₂.lowerCol ℓ m *
          (∑' j : ℕ, G₁.upperCol k (j + m + 1) * G₂.lowerRow ℓ (j + m + 1)) := by
      have heq := tsum_tail_mul_sum (m + 1) (fun k ↦ G₁.upperRow k m) G₁.upperCol
        G₂.lowerRow (fun ℓ ↦ G₂.lowerCol ℓ m) h
      simp_rw [← Nat.add_assoc] at heq
      refine (tsum_congr fun j ↦ ?_).trans heq
      have hmu : m < j + m + 1 := by omega
      have hj : j + (m + 1) = j + m + 1 := by omega
      rw [hj, G₁.toMatrix_apply_of_lt hmu, G₂.toMatrix_apply_of_gt hmu]
    rw [h₁, h₃, G₁.toMatrix_apply_diag, G₂.toMatrix_apply_diag, SemiSeparableGen.mulNat]
  · rw [SemiSeparableGen.toMatrix_apply_of_gt _ hnm, ← hsum.sum_add_tsum_nat_add (m + 1),
      sum_range_succ_split_of_lt hnm]
    have h₁ : ∑ u ∈ Finset.range n, G₁.toMatrix m u * G₂.toMatrix u n =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.lowerRow k m * G₂.upperCol ℓ n *
          (∑ u ∈ Finset.range n, G₁.lowerCol k u * G₂.upperRow ℓ u) := by
      rw [← sum_finset_mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        have hun : u < n := Finset.mem_range.mp hu
        rw [G₁.toMatrix_apply_of_gt (hun.trans hnm), G₂.toMatrix_apply_of_lt hun]
    have h₂ : ∑ u ∈ Finset.Ico (n + 1) m, G₁.toMatrix m u * G₂.toMatrix u n =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.lowerRow k m * G₂.lowerCol ℓ n *
          ((∑ u ∈ Finset.range m, G₁.lowerCol k u * G₂.lowerRow ℓ u) -
           (∑ u ∈ Finset.range (n + 1), G₁.lowerCol k u * G₂.lowerRow ℓ u)) := by
      simp_rw [← sum_Ico_eq_sub_range hnm]
      rw [← sum_finset_mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        obtain ⟨hnu, hum⟩ := Finset.mem_Ico.mp hu
        rw [G₁.toMatrix_apply_of_gt hum, G₂.toMatrix_apply_of_gt (Nat.lt_of_succ_le hnu)]
    have h₃ : (∑' j : ℕ, G₁.toMatrix m (j + (m + 1)) * G₂.toMatrix (j + (m + 1)) n) =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.upperRow k m * G₂.lowerCol ℓ n *
          (∑' j : ℕ, G₁.upperCol k (j + m + 1) * G₂.lowerRow ℓ (j + m + 1)) := by
      have heq := tsum_tail_mul_sum (m + 1) (fun k ↦ G₁.upperRow k m) G₁.upperCol
        G₂.lowerRow (fun ℓ ↦ G₂.lowerCol ℓ n) h
      simp_rw [← Nat.add_assoc] at heq
      refine (tsum_congr fun j ↦ ?_).trans heq
      have hmu : m < j + m + 1 := by omega
      have hj : j + (m + 1) = j + m + 1 := by omega
      rw [hj, G₁.toMatrix_apply_of_lt hmu, G₂.toMatrix_apply_of_gt (hnm.trans hmu)]
    rw [h₁, h₂, h₃, G₁.toMatrix_apply_of_gt hnm, G₂.toMatrix_apply_diag,
      G₁.toMatrix_apply_diag, G₂.toMatrix_apply_of_gt hnm, SemiSeparableGen.mulNat]
    exact (sum_fin_add_elim _ _ _ _ m n).trans
      (lower_five_split_identity _ _ _ _ _ _ _ _ _ _ _ _).symm

/-- Under pairwise unconditional summability of `n ↦ G₁.upperCol k n * G₂.lowerRow ℓ n`, the
infinite-dimensional product `infMatrixMul G₁.toMatrix G₂.toMatrix` is semi-separable of submatrix
rank at most `r + s`. -/
theorem SemiSeparableGen.isSemiSeparableRankLe_infMatrixMul {s r : ℕ}
    {G₁ : SemiSeparableGen ℕ ℝ s} {G₂ : SemiSeparableGen ℕ ℝ r}
    (h : ∀ (k : Fin s) (ℓ : Fin r),
      Summable fun n : ℕ ↦ G₁.upperCol k n * G₂.lowerRow ℓ n) :
    IsSemiSeparableRankLe (r + s) (infMatrixMul G₁.toMatrix G₂.toMatrix) := by
  rw [← G₁.toMatrix_mulNat h]
  exact (G₁.mulNat G₂).isSemiSeparableRankLe_toMatrix

/-- Under pairwise unconditional summability of `n ↦ G₁.upperCol k n * G₂.lowerRow ℓ n`, the
infinite-dimensional product `infMatrixMul G₁.toMatrix G₂.toMatrix` is off-diagonal
semiseparable of rank `r + s`. -/
theorem SemiSeparableGen.isOffDiagSemiseparable_infMatrixMul {s r : ℕ}
    {G₁ : SemiSeparableGen ℕ ℝ s} {G₂ : SemiSeparableGen ℕ ℝ r}
    (h : ∀ (k : Fin s) (ℓ : Fin r),
      Summable fun n : ℕ ↦ G₁.upperCol k n * G₂.lowerRow ℓ n) :
    Matrix.IsOffDiagSemiseparable (r + s) (infMatrixMul G₁.toMatrix G₂.toMatrix) := by
  rw [← G₁.toMatrix_mulNat h]
  exact (G₁.mulNat G₂).isOffDiagSemiseparable_toMatrix

/-- Explicit rank-2 semi-separable generator for the infinite-dimensional product of two rank-1
generators `G₁, G₂ : SemiSeparableGen ℕ ℝ 1` under unconditional summability of
`k ↦ G₁.upperCol 0 k * G₂.lowerRow 0 k`. -/
noncomputable def SemiSeparableGen.mulRankOneNat
    (G₁ G₂ : SemiSeparableGen ℕ ℝ 1) : SemiSeparableGen ℕ ℝ 2 where
  upperRow := ![
    fun m ↦ G₁.lowerRow 0 m * (∑ k ∈ Finset.range m, G₁.lowerCol 0 k * G₂.upperRow 0 k) +
      G₁.diag m * G₂.upperRow 0 m -
      G₁.upperRow 0 m * (∑ k ∈ Finset.range (m + 1), G₁.upperCol 0 k * G₂.upperRow 0 k),
    G₁.upperRow 0]
  upperCol := ![
    G₂.upperCol 0,
    fun n ↦ G₂.upperCol 0 n * (∑ k ∈ Finset.range n, G₁.upperCol 0 k * G₂.upperRow 0 k) +
      G₁.upperCol 0 n * G₂.diag n +
      G₂.lowerCol 0 n * (∑' j : ℕ, G₁.upperCol 0 (j + n + 1) * G₂.lowerRow 0 (j + n + 1))]
  diag := fun n ↦
    G₁.lowerRow 0 n * G₂.upperCol 0 n *
      (∑ k ∈ Finset.range n, G₁.lowerCol 0 k * G₂.upperRow 0 k) +
    G₁.diag n * G₂.diag n +
    G₁.upperRow 0 n * G₂.lowerCol 0 n *
      (∑' j : ℕ, G₁.upperCol 0 (j + n + 1) * G₂.lowerRow 0 (j + n + 1))
  lowerRow := ![
    G₁.lowerRow 0,
    fun m ↦ G₁.lowerRow 0 m * (∑ k ∈ Finset.range m, G₁.lowerCol 0 k * G₂.lowerRow 0 k) +
      G₁.diag m * G₂.lowerRow 0 m +
      G₁.upperRow 0 m * (∑' j : ℕ, G₁.upperCol 0 (j + m + 1) * G₂.lowerRow 0 (j + m + 1))]
  lowerCol := ![
    fun n ↦ G₂.upperCol 0 n * (∑ k ∈ Finset.range n, G₁.lowerCol 0 k * G₂.upperRow 0 k) +
      G₁.lowerCol 0 n * G₂.diag n -
      G₂.lowerCol 0 n * (∑ k ∈ Finset.range (n + 1), G₁.lowerCol 0 k * G₂.lowerRow 0 k),
    G₂.lowerCol 0]

/-- Unconditional summability of `k ↦ G₁.upperCol 0 k * G₂.lowerRow 0 k` implies entrywise
summability of `infMatrixMul G₁.toMatrix G₂.toMatrix`. -/
theorem SemiSeparableGen.infMatrixMulSummable_of_rankOne
    {G₁ G₂ : SemiSeparableGen ℕ ℝ 1}
    (h : Summable fun k : ℕ ↦ G₁.upperCol 0 k * G₂.lowerRow 0 k) :
    InfMatrixMulSummable G₁.toMatrix G₂.toMatrix :=
  G₁.infMatrixMulSummable_of_semiSeparableGen fun k ℓ ↦ by
    simpa [Fin.eq_zero k, Fin.eq_zero ℓ] using h

/-- Under unconditional summability of `k ↦ G₁.upperCol 0 k * G₂.lowerRow 0 k`, the matrix
assembled from `G₁.mulRankOneNat G₂` equals `infMatrixMul G₁.toMatrix G₂.toMatrix`. -/
theorem SemiSeparableGen.toMatrix_mulRankOneNat
    {G₁ G₂ : SemiSeparableGen ℕ ℝ 1}
    (h : Summable fun k : ℕ ↦ G₁.upperCol 0 k * G₂.lowerRow 0 k) :
    (G₁.mulRankOneNat G₂).toMatrix = infMatrixMul G₁.toMatrix G₂.toMatrix := by
  rw [← G₁.toMatrix_mulNat fun k ℓ ↦ by simpa [Fin.eq_zero k, Fin.eq_zero ℓ] using h]
  ext m n
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · rw [SemiSeparableGen.toMatrix_apply_of_lt _ hmn, SemiSeparableGen.toMatrix_apply_of_lt _ hmn,
      Fin.sum_univ_two, SemiSeparableGen.mulNat]
    dsimp only [Function.comp_apply]
    rw [sum_fin_add_elim]
    simp [SemiSeparableGen.mulRankOneNat]
  · simp [SemiSeparableGen.mulRankOneNat, SemiSeparableGen.mulNat]
  · rw [SemiSeparableGen.toMatrix_apply_of_gt _ hnm, SemiSeparableGen.toMatrix_apply_of_gt _ hnm,
      Fin.sum_univ_two, SemiSeparableGen.mulNat]
    dsimp only [Function.comp_apply]
    rw [sum_fin_add_elim]
    simp [SemiSeparableGen.mulRankOneNat, add_comm]

/-- Under unconditional summability of `k ↦ G₁.upperCol 0 k * G₂.lowerRow 0 k`, the
infinite-dimensional product `infMatrixMul G₁.toMatrix G₂.toMatrix` is semi-separable of submatrix
rank at most `2`. -/
theorem SemiSeparableGen.isSemiSeparableRankLe_infMatrixMul_rankOne
    {G₁ G₂ : SemiSeparableGen ℕ ℝ 1}
    (h : Summable fun k : ℕ ↦ G₁.upperCol 0 k * G₂.lowerRow 0 k) :
    IsSemiSeparableRankLe 2 (infMatrixMul G₁.toMatrix G₂.toMatrix) := by
  rw [← G₁.toMatrix_mulRankOneNat h]
  exact (G₁.mulRankOneNat G₂).isSemiSeparableRankLe_toMatrix

/-- Under unconditional summability of `k ↦ G₁.upperCol 0 k * G₂.lowerRow 0 k`, the
infinite-dimensional product `infMatrixMul G₁.toMatrix G₂.toMatrix` is off-diagonal
semiseparable of rank `2`. -/
theorem SemiSeparableGen.isOffDiagSemiseparable_infMatrixMul_rankOne
    {G₁ G₂ : SemiSeparableGen ℕ ℝ 1}
    (h : Summable fun k : ℕ ↦ G₁.upperCol 0 k * G₂.lowerRow 0 k) :
    Matrix.IsOffDiagSemiseparable 2 (infMatrixMul G₁.toMatrix G₂.toMatrix) := by
  rw [← G₁.toMatrix_mulRankOneNat h]
  exact (G₁.mulRankOneNat G₂).isOffDiagSemiseparable_toMatrix

end InfiniteProducts

end Papers.arxiv_2512_07365
