module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oluyinka Lindblad, Ezra Guerrero, "Simple
   Eigenvalues and Non-vanishing Eigenvectors of the Anderson Model", arXiv:2512.00278 (v1),
   https://arxiv.org/abs/2512.00278v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2512_00278.Defs
public import Papers.arxiv_2512_00278.KatoRellich

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Analysis.InnerProductSpace.NormalOperator
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Shared Orthogonal and Permutation Symmetries

This module formalizes the symmetry results for one-parameter real-symmetric matrix pencils
$H_t(A, B) = A + t B$: simultaneous analytic diagonalization under a commuting orthogonal
matrix $O$, degeneracy of the spectrum when $O^2 \neq I$, existence of an analytic eigenvector
vanishing at a fixed standard basis coordinate when $O e_j = e_j$ ($O \neq I$), and badness of
pairs commuting with a nontrivial permutation matrix in odd dimension.

## Main declarations

- `Papers.arxiv_2512_00278.exists_analytic_simultaneous_eigenbasis_real`: existence of a
  globally real-analytic complex-orthonormal eigenbasis simultaneously diagonalizing $A + t B$
  and a commuting orthogonal matrix $O$.
- `Papers.arxiv_2512_00278.not_hasSimpleEigenvalues_of_commute_sq_ne_one`,
  `Papers.arxiv_2512_00278.isBadPair_of_commute_sq_ne_one`: failure of simple eigenvalues at
  every $t \in \mathbb{R}$ (and badness of $(A, B)$) when $O^2 \neq I$.
- `Papers.arxiv_2512_00278.exists_analytic_vanishing_eigenvector_of_commute_fix_basis`,
  `Papers.arxiv_2512_00278.not_hasNonvanishingEigenvectors_of_commute_fix_basis`,
  `Papers.arxiv_2512_00278.isBadPair_of_commute_fix_basis`: existence of an analytic
  eigenvector vanishing at $j$, failure of non-vanishing eigenvectors at every $t \in \mathbb{R}$,
  and badness of $(A, B)$ when $O \neq I$ and $O e_j = e_j$.
- `Papers.arxiv_2512_00278.isBadPair_of_commute_perm_of_odd`: badness of $(A, B)$ in odd
  dimension when $A$ and $B$ commute with a nontrivial permutation matrix.

## Source correspondence

- `Paper.tex` (`arXiv:2512.00278v1`):
  - Section 3, Lemma 3.1:
    `exists_analytic_simultaneous_eigenbasis_real`.
  - Section 3, Lemma 3.2:
    `not_hasSimpleEigenvalues_of_commute_sq_ne_one`, `isBadPair_of_commute_sq_ne_one`,
    `exists_analytic_vanishing_eigenvector_of_commute_fix_basis`,
    `not_hasNonvanishingEigenvectors_of_commute_fix_basis`, `isBadPair_of_commute_fix_basis`.
  - Section 3, Corollary 3.3:
    `isBadPair_of_commute_perm_of_odd`.

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology
open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2512_00278

/-! ### Helper Lemmas on Complexified Matrices and Involutions -/

private noncomputable abbrev toCMat {n : Type*} (M : Matrix n n ℝ) : Matrix n n ℂ :=
  M.map (algebraMap ℝ ℂ)

private lemma toCMat_mul {n : Type*} [Fintype n] (M N : Matrix n n ℝ) :
    toCMat (M * N) = toCMat M * toCMat N := by
  ext i j
  simp [toCMat, Matrix.mul_apply]

private lemma toCMat_one {n : Type*} [DecidableEq n] :
    toCMat (1 : Matrix n n ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [toCMat, Matrix.one_apply, h]

private lemma toCMat_sq {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    toCMat (M ^ 2) = (toCMat M) ^ 2 := by
  rw [sq, sq, toCMat_mul]

private lemma toCMat_conjTranspose {n : Type*} (M : Matrix n n ℝ) :
    (toCMat M)ᴴ = toCMat Mᵀ := by
  ext i j
  simp [toCMat]

private lemma toCMat_isHermitian {n : Type*} {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    (toCMat M).IsHermitian := by
  rw [Matrix.IsHermitian, toCMat_conjTranspose]
  simpa [Matrix.IsHermitian] using congrArg toCMat hM

private lemma toCMat_isSymmetric_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    (toCMat M).toEuclideanLin.IsSymmetric := by
  intro x y
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.star_mulVec]
  rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, (toCMat_isHermitian hM).eq, dotProduct_comm]

private lemma toCMat_orthogonal_conjTranspose_mul {n : Type*} [Fintype n] [DecidableEq n]
    {O : Matrix n n ℝ} (hO : O ∈ Matrix.orthogonalGroup n ℝ) :
    (toCMat O)ᴴ * toCMat O = 1 := by
  rw [toCMat_conjTranspose, ← toCMat_mul, (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hO, toCMat_one]

private lemma toCMat_orthogonal_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {O : Matrix n n ℝ} (hO : O ∈ Matrix.orthogonalGroup n ℝ) :
    toCMat O * (toCMat O)ᴴ = 1 := by
  rw [toCMat_conjTranspose, ← toCMat_mul, (Matrix.mem_orthogonalGroup_iff n ℝ).mp hO, toCMat_one]

private lemma toCMat_orthogonal_inner {n : Type*} [Fintype n] [DecidableEq n]
    {O : Matrix n n ℝ} (hO : O ∈ Matrix.orthogonalGroup n ℝ)
    (x y : EuclideanSpace ℂ n) :
    ⟪(toCMat O).toEuclideanLin x, (toCMat O).toEuclideanLin y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have h1 : ⟪(toCMat O).toEuclideanLin x, (toCMat O).toEuclideanLin y⟫_ℂ =
      ⟪x, ((toCMat O)ᴴ * toCMat O).toEuclideanLin y⟫_ℂ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.star_mulVec,
      ← Matrix.mulVec_mulVec]
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm]
  rw [h1, toCMat_orthogonal_conjTranspose_mul hO]
  simp

private lemma toCMat_orthogonal_norm {n : Type*} [Fintype n] [DecidableEq n]
    {O : Matrix n n ℝ} (hO : O ∈ Matrix.orthogonalGroup n ℝ) (x : EuclideanSpace ℂ n) :
    ‖(toCMat O).toEuclideanLin x‖ = ‖x‖ := by
  have h1 := toCMat_orthogonal_inner hO x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  norm_cast at h1
  nlinarith [norm_nonneg ((toCMat O).toEuclideanLin x), norm_nonneg x]

private lemma toCMat_orthogonal_isStarNormal {n : Type*} [Fintype n] [DecidableEq n]
    {O : Matrix n n ℝ} (hO : O ∈ Matrix.orthogonalGroup n ℝ) :
    IsStarNormal (toCMat O).toEuclideanLin := by
  have hstar : star (toCMat O).toEuclideanLin = ((toCMat O)ᴴ).toEuclideanLin := by
    ext1 x
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    suffices ∀ y : EuclideanSpace ℂ n,
        ⟪star (toCMat O).toEuclideanLin x, y⟫_ℂ = ⟪((toCMat O)ᴴ).toEuclideanLin x, y⟫_ℂ by
      rw [inner_sub_left, this, sub_self]
    intro y
    rw [LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_left]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.star_mulVec]
    rw [Matrix.conjTranspose_conjTranspose, dotProduct_comm, Matrix.dotProduct_mulVec,
      dotProduct_comm]
  refine ⟨?_⟩
  rw [Commute, SemiconjBy, hstar]
  ext x i
  have h1 := congrFun (congrArg (· *ᵥ x.ofLp) (toCMat_orthogonal_conjTranspose_mul hO)) i
  have h2 := congrFun (congrArg (· *ᵥ x.ofLp) (toCMat_orthogonal_mul_conjTranspose hO)) i
  simp only [mul_apply_eq_comp, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  exact h1.trans h2.symm

private lemma toCMat_eq_one_of_mulVec_basis {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {φ : n → EuclideanSpace ℂ n} (horth : Orthonormal ℂ φ)
    (hfix : ∀ k, toCMat M *ᵥ (φ k).ofLp = (φ k).ofLp) : M = 1 := by
  have hspan : Submodule.span ℂ (Set.range φ) = ⊤ := by
    have hcard : Module.finrank ℂ (Submodule.span ℂ (Set.range φ)) =
        Module.finrank ℂ (EuclideanSpace ℂ n) := by
      rw [finrank_span_eq_card horth.linearIndependent, finrank_euclideanSpace]
    exact Submodule.eq_top_of_finrank_eq hcard
  have hfix_all : ∀ x : EuclideanSpace ℂ n, toCMat M *ᵥ x.ofLp = x.ofLp := by
    intro x
    have hx : x ∈ Submodule.span ℂ (Set.range φ) := hspan ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
    have hx_ofLp : x.ofLp = ∑ k : n, c k • (φ k).ofLp := by
      ext i
      have hi := congrArg (fun z : EuclideanSpace ℂ n ↦ z.ofLp i) hc.symm
      simpa [Finset.sum_apply] using hi
    rw [hx_ofLp, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mulVec_smul, hfix k]
  ext i j
  have hij := congrFun (hfix_all (EuclideanSpace.single j (1 : ℂ))) i
  have hsingle : (EuclideanSpace.single j (1 : ℂ)).ofLp = Pi.single j (1 : ℂ) := by
    ext a; simp [EuclideanSpace.single, Pi.single_apply]
  rw [hsingle, Matrix.mulVec_single_one, Matrix.col_apply] at hij
  by_cases h : i = j
  · subst h
    have hi : ((toCMat M) i i).re = (1 : ℂ).re := by
      simpa [Pi.single_apply] using congrArg Complex.re hij
    simpa [toCMat] using hi
  · have hi : ((toCMat M) i j).re = (0 : ℂ).re := by
      simpa [Pi.single_apply, h] using congrArg Complex.re hij
    simpa [toCMat, h] using hi

private lemma exists_fixed_point_of_involution_odd {n : Type*} [Fintype n]
    (hodd : Odd (Fintype.card n)) {σ : Equiv.Perm n} (hσ2 : σ * σ = 1) :
    ∃ j : n, σ j = j := by
  classical
  by_contra hnone
  push Not at hnone
  have hinv : ∀ x : n, σ (σ x) = x := fun x ↦ by
    have h := DFunLike.congr_fun hσ2 x
    simpa [Equiv.Perm.mul_apply] using h
  let pair : n → Finset n := fun x ↦ {x, σ x}
  let s : Finset (Finset n) := Finset.univ.image pair
  have hpair_card : ∀ p ∈ s, p.card = 2 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
    exact Finset.card_pair (hnone x).symm
  have hdisj : (s : Set (Finset n)).PairwiseDisjoint id := by
    intro p₁ hp₁ p₂ hp₂ hne
    rcases Finset.mem_image.mp hp₁ with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨y, _, rfl⟩
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    apply hne
    dsimp only [pair] at hz₁ hz₂ ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
    rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h
    · rw [h]
    · rw [h, hinv y, Finset.pair_comm]
    · rw [← h, hinv x, Finset.pair_comm]
    · have hxy : x = y := σ.injective h
      rw [hxy]
  have hunion : s.biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨pair x, Finset.mem_image_of_mem _ (Finset.mem_univ x),
      Finset.mem_insert_self x {σ x}⟩
  have heven : Even (Fintype.card n) := by
    refine ⟨s.card, ?_⟩
    calc Fintype.card n = (Finset.univ : Finset n).card := (Finset.card_univ).symm
      _ = (s.biUnion id).card := by rw [hunion]
      _ = ∑ p ∈ s, p.card := Finset.card_biUnion hdisj
      _ = ∑ _p ∈ s, 2 := Finset.sum_congr rfl hpair_card
      _ = s.card * 2 := by simp
      _ = s.card + s.card := Nat.mul_two s.card
  exact (Nat.not_odd_iff_even.mpr heven) hodd

/-! ### Simultaneous Analytic Eigenbasis for Commuting Orthogonal Symmetries -/

/-- If `A` and `B` are real symmetric matrices and `O` is an orthogonal matrix commuting with
both `A` and `B`, then there exist globally real-analytic eigenvalues `lam k t` and a globally
real-analytic complex-orthonormal eigenbasis `φ k t` simultaneously diagonalizing the linear
pencil `A + t • B` and the symmetry `O`. -/
theorem exists_analytic_simultaneous_eigenbasis_real {n : Type*} [Fintype n] [DecidableEq n]
    {A B O : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hO : O ∈ Matrix.orthogonalGroup n ℝ) (hOA : O * A = A * O) (hOB : O * B = B * O) :
    ∃ (lam : n → ℝ → ℝ) (μ : n → ℂ) (φ : n → ℝ → EuclideanSpace ℂ n),
      (∀ k, AnalyticOnNhd ℝ (lam k) Set.univ) ∧
      (∀ k, AnalyticOnNhd ℝ (φ k) Set.univ) ∧
      (∀ t : ℝ, Orthonormal ℂ (fun k ↦ φ k t)) ∧
      (∀ (t : ℝ) (k : n),
        (A.map (algebraMap ℝ ℂ) + (t : ℂ) • B.map (algebraMap ℝ ℂ)) *ᵥ (φ k t).ofLp =
          (lam k t : ℂ) • (φ k t).ofLp) ∧
      (∀ (t : ℝ) (k : n), O.map (algebraMap ℝ ℂ) *ᵥ (φ k t).ofLp = μ k • (φ k t).ofLp) := by
  classical
  let T_O : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n := (toCMat O).toEuclideanLin
  let T_A : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n := (toCMat A).toEuclideanLin
  let T_B : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n := (toCMat B).toEuclideanLin
  have hnorm : IsStarNormal T_O := toCMat_orthogonal_isStarNormal hO
  obtain ⟨bO, μ₀, hbO⟩ :=
    LinearMap.exists_orthonormalBasis_apply_eq_smul_of_isStarNormal T_O finrank_euclideanSpace.symm
  let U : ℂ → Submodule ℂ (EuclideanSpace ℂ n) := fun z ↦ Module.End.eigenspace T_O z
  let S : Finset ℂ := Finset.univ.image μ₀
  have horth_U : ∀ {z₁ z₂ : ℂ}, z₁ ≠ z₂ → ∀ x ∈ U z₁, ∀ y ∈ U z₂, ⟪x, y⟫_ℂ = 0 := by
    intro z₁ z₂ hne x hx y hy
    by_cases hy0 : y = 0
    · rw [hy0, inner_zero_right]
    rw [Module.End.mem_eigenspace_iff] at hx hy
    have hinner := toCMat_orthogonal_inner hO x y
    change ⟪T_O x, T_O y⟫_ℂ = ⟪x, y⟫_ℂ at hinner
    rw [hx, hy, inner_smul_left, inner_smul_right] at hinner
    have hnorm_z₂ : ‖z₂‖ = 1 := by
      have hn := toCMat_orthogonal_norm hO y
      change ‖T_O y‖ = ‖y‖ at hn
      rw [hy, norm_smul] at hn
      exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hy0) (hn.trans (one_mul ‖y‖).symm)
    have hz₂_mul : star z₂ * z₂ = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_z₂]
      norm_num
    have hmul : (star z₁ * z₂) * ⟪x, y⟫_ℂ = 1 * ⟪x, y⟫_ℂ := by
      simpa [mul_assoc] using hinner
    have hmul' : (star z₁ * z₂ - 1) * ⟪x, y⟫_ℂ = 0 := by linear_combination hmul
    rcases mul_eq_zero.mp hmul' with h0 | h0
    · exfalso
      apply hne
      have h1 : star z₁ = star z₂ := by
        calc star z₁ = (star z₁ * z₂) * star z₂ := by
              rw [mul_assoc, mul_comm z₂ (star z₂), hz₂_mul, mul_one]
          _ = 1 * star z₂ := by rw [sub_eq_zero.mp h0]
          _ = star z₂ := one_mul _
      exact star_inj.mp h1
    · exact h0
  have hinv_A : ∀ (z : ℂ) (x : EuclideanSpace ℂ n), x ∈ U z → T_A x ∈ U z := by
    intro z x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have hcomm : T_O (T_A x) = T_A (T_O x) := by
      ext i
      have hOA_C : toCMat O * toCMat A = toCMat A * toCMat O := by
        rw [← toCMat_mul, hOA, toCMat_mul]
      have hvec := congrFun (congrArg (· *ᵥ x.ofLp) hOA_C) i
      simpa [T_O, T_A, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using hvec
    rw [hcomm, hx, map_smul]
  have hinv_B : ∀ (z : ℂ) (x : EuclideanSpace ℂ n), x ∈ U z → T_B x ∈ U z := by
    intro z x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have hcomm : T_O (T_B x) = T_B (T_O x) := by
      ext i
      have hOB_C : toCMat O * toCMat B = toCMat B * toCMat O := by
        rw [← toCMat_mul, hOB, toCMat_mul]
      have hvec := congrFun (congrArg (· *ᵥ x.ofLp) hOB_C) i
      simpa [T_O, T_B, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using hvec
    rw [hcomm, hx, map_smul]
  let bU : ∀ z : S, OrthonormalBasis (Fin (Module.finrank ℂ (U z.1))) ℂ (U z.1) :=
    fun z ↦ stdOrthonormalBasis ℂ (U z.1)
  let v₀ : (Σ z : S, Fin (Module.finrank ℂ (U z.1))) → EuclideanSpace ℂ n :=
    fun p ↦ (bU p.1 p.2 : EuclideanSpace ℂ n)
  have hv₀_orth : Orthonormal ℂ v₀ := by
    refine ⟨fun p ↦ ?_, fun p₁ p₂ hne ↦ ?_⟩
    · rw [Submodule.norm_coe]
      exact (bU p.1).orthonormal.1 p.2
    · by_cases hz : p₁.1 = p₂.1
      · rcases p₁ with ⟨z₁, j₁⟩
        rcases p₂ with ⟨z₂, j₂⟩
        dsimp only at hz
        subst hz
        exact (bU z₁).orthonormal.2 fun hj ↦ hne (congrArg _ hj)
      · exact horth_U (fun hval ↦ hz (Subtype.ext hval))
          (bU p₁.1 p₁.2).1 (bU p₁.1 p₁.2).2 (bU p₂.1 p₂.2).1 (bU p₂.1 p₂.2).2
  have hv₀_span : Submodule.span ℂ (Set.range v₀) = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    rw [← bO.sum_repr x]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    let zi : S := ⟨μ₀ i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have hbi_mem : bO i ∈ U zi.1 := Module.End.mem_eigenspace_iff.mpr (hbO i)
    have hbi_eq : bO i =
        ∑ j : Fin (Module.finrank ℂ (U zi.1)),
          ((bU zi).repr ⟨bO i, hbi_mem⟩).ofLp j • v₀ ⟨zi, j⟩ := by
      have hsub := congrArg Subtype.val ((bU zi).sum_repr ⟨bO i, hbi_mem⟩).symm
      simpa [v₀] using hsub
    rw [hbi_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨zi, j⟩, rfl⟩)
  let e : n ≃ Σ z : S, Fin (Module.finrank ℂ (U z.1)) :=
    Fintype.equivOfCardEq (by
      have hfin : Module.finrank ℂ (EuclideanSpace ℂ n) =
          Fintype.card (Σ z : S, Fin (Module.finrank ℂ (U z.1))) := by
        simpa using
          Module.finrank_eq_card_basis (Module.Basis.mk hv₀_orth.linearIndependent hv₀_span.ge)
      simpa [finrank_euclideanSpace] using hfin)
  have hsym_A : ∀ z : S, (T_A.restrict (hinv_A z.1)).IsSymmetric := fun z (x y : U z.1) ↦
    toCMat_isSymmetric_toEuclideanLin hA x.1 y.1
  have hsym_B : ∀ z : S, (T_B.restrict (hinv_B z.1)).IsSymmetric := fun z (x y : U z.1) ↦
    toCMat_isSymmetric_toEuclideanLin hB x.1 y.1
  choose lam_sub ψ_sub hlam_sub hψ_sub horth_sub heig_sub using fun z : S ↦
    exists_analytic_orthonormal_eigenbasis_subspace (hsym_A z) (hsym_B z)
  let emb : ∀ z : S, U z.1 →L[ℝ] EuclideanSpace ℂ n :=
    fun z ↦ (U z.1).subtypeL.restrictScalars ℝ
  refine ⟨fun k t ↦ lam_sub (e k).1 (e k).2 t,
    fun k ↦ (e k).1.1,
    fun k t ↦ (ψ_sub (e k).1 (e k).2 t : EuclideanSpace ℂ n),
    fun k ↦ hlam_sub (e k).1 (e k).2,
    fun k t _ ↦ ((emb (e k).1).analyticAt (ψ_sub (e k).1 (e k).2 t)).comp
      (hψ_sub (e k).1 (e k).2 t trivial),
    fun t ↦ ⟨fun k ↦ ?_, fun k₁ k₂ hne ↦ ?_⟩,
    fun t k ↦ ?_,
    fun t k ↦ ?_⟩
  · rw [Submodule.norm_coe]
    exact (horth_sub (e k).1 t).1 (e k).2
  · dsimp only
    by_cases hz : (e k₁).1 = (e k₂).1
    · rcases p1_def : e k₁ with ⟨z₁, j₁⟩
      rcases p2_def : e k₂ with ⟨z₂, j₂⟩
      rw [p1_def, p2_def] at hz
      dsimp only at hz
      subst hz
      exact (horth_sub z₁ t).2 fun hj ↦ by
        dsimp only at hj
        exact e.injective.ne hne (p1_def.trans (by rw [hj, ← p2_def]))
    · exact horth_U (fun hval ↦ hz (Subtype.ext hval))
        (ψ_sub (e k₁).1 (e k₁).2 t).1 (ψ_sub (e k₁).1 (e k₁).2 t).2
        (ψ_sub (e k₂).1 (e k₂).2 t).1 (ψ_sub (e k₂).1 (e k₂).2 t).2
  · dsimp only
    have hsub := congrArg Subtype.val (heig_sub (e k).1 t (e k).2)
    ext i
    have hi := congrArg (fun w : EuclideanSpace ℂ n ↦ w.ofLp i) hsub
    simpa [toCMat, T_A, T_B, Matrix.toLpLin_apply, Matrix.add_mulVec, Matrix.smul_mulVec] using hi
  · dsimp only
    have hmem : (ψ_sub (e k).1 (e k).2 t : EuclideanSpace ℂ n) ∈ U (e k).1.1 :=
      (ψ_sub (e k).1 (e k).2 t).2
    have heigO := Module.End.mem_eigenspace_iff.mp hmem
    ext i
    have hi := congrArg (fun w : EuclideanSpace ℂ n ↦ w.ofLp i) heigO
    simpa [toCMat, T_O, Matrix.toLpLin_apply] using hi

/-! ### Obstructions from Commuting Orthogonal Symmetries -/

/-- If real symmetric matrices `A` and `B` commute with an orthogonal matrix `O` satisfying
`O ^ 2 ≠ 1`, then `pencil A B t = A + t • B` fails to have simple eigenvalues at every `t : ℝ`. -/
theorem not_hasSimpleEigenvalues_of_commute_sq_ne_one {n : Type*} [Fintype n] [DecidableEq n]
    {A B O : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hO : O ∈ Matrix.orthogonalGroup n ℝ) (hOA : O * A = A * O) (hOB : O * B = B * O)
    (hO2 : O ^ 2 ≠ 1) (t : ℝ) :
    ¬ HasSimpleEigenvalues (pencil A B t) := by
  intro hsimp
  rw [hasSimpleEigenvalues_def] at hsimp
  obtain ⟨lam, μ, φ, _, _, horth, heigH, heigO⟩ :=
    exists_analytic_simultaneous_eigenbasis_real hA hB hO hOA hOB
  have hμ_im : ∀ k : n, (μ k).im = 0 := by
    intro k
    let v : EuclideanSpace ℂ n := φ k t
    let uRe : n → ℝ := fun i ↦ ((v.ofLp i).re)
    let uIm : n → ℝ := fun i ↦ ((v.ofLp i).im)
    have hv_ne : v ≠ 0 := (horth t).ne_zero k
    have heig_re : pencil A B t *ᵥ uRe = lam k t • uRe := by
      ext i
      have hi := congrArg Complex.re (congrFun (heigH t k) i)
      simpa [pencil_def, uRe, v, Matrix.mulVec, dotProduct, Matrix.add_apply,
        Matrix.smul_apply] using hi
    have heig_im : pencil A B t *ᵥ uIm = lam k t • uIm := by
      ext i
      have hi := congrArg Complex.im (congrFun (heigH t k) i)
      simpa [pencil_def, uIm, v, Matrix.mulVec, dotProduct, Matrix.add_apply,
        Matrix.smul_apply] using hi
    by_cases huRe : uRe = 0
    · have huIm : uIm ≠ 0 := by
        intro huIm0
        apply hv_ne
        ext i
        apply Complex.ext
        · exact congrFun huRe i
        · exact congrFun huIm0 i
      obtain ⟨j, hj⟩ := Function.ne_iff.mp huIm
      have hjO := congrArg Complex.re (congrFun (heigO t k) j)
      have hv_re : ∀ x, (v.ofLp x).re = 0 := fun x ↦ congrFun huRe x
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
        Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Pi.smul_apply, smul_eq_mul, v, hv_re, mul_zero, Finset.sum_const_zero,
        zero_sub, zero_eq_neg] at hjO
      exact (mul_eq_zero.mp hjO).resolve_right hj
    · obtain ⟨a, b, hab, hlin⟩ := hsimp (lam k t) uRe uIm heig_re heig_im
      have hb : b ≠ 0 := by
        intro hb0
        rcases hab with ha | hb'
        · rw [hb0, zero_smul, add_zero] at hlin
          exact huRe ((smul_eq_zero.mp hlin).resolve_left ha)
        · exact hb' hb0
      have huIm_eq : uIm = (-a / b) • uRe := by
        have h1 : b • uIm = (-a) • uRe := by
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_right hlin
        calc uIm = b⁻¹ • (b • uIm) := by rw [inv_smul_smul₀ hb]
          _ = b⁻¹ • ((-a) • uRe) := by rw [h1]
          _ = (-a / b) • uRe := by rw [smul_smul, div_eq_inv_mul]
      let c : ℂ := 1 + ((-a / b : ℝ) : ℂ) * Complex.I
      have hc : c ≠ 0 := by
        intro hc0
        have hcre : c.re = (0 : ℂ).re := congrArg Complex.re hc0
        simp [c] at hcre
      have hv_eq : v.ofLp = c • fun i ↦ (uRe i : ℂ) := by
        ext i
        apply Complex.ext
        · simp [c, uRe]
        · have him := congrFun huIm_eq i
          simp [c, uIm, him]
      have hOw : toCMat O *ᵥ (fun i ↦ (uRe i : ℂ)) = μ k • fun i ↦ (uRe i : ℂ) := by
        have hOcv : toCMat O *ᵥ (c • fun i ↦ (uRe i : ℂ)) =
            μ k • (c • fun i ↦ (uRe i : ℂ)) := by
          rw [← hv_eq]
          exact heigO t k
        rw [Matrix.mulVec_smul, smul_comm] at hOcv
        exact smul_right_injective (n → ℂ) hc hOcv
      obtain ⟨j, hj⟩ := Function.ne_iff.mp huRe
      have hjO := congrArg Complex.im (congrFun hOw j)
      simp only [toCMat, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
        Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        zero_mul, add_zero, zero_add, Finset.sum_const_zero, Pi.smul_apply,
        smul_eq_mul] at hjO
      exact (mul_eq_zero.mp hjO.symm).resolve_right hj
  have hμ_sq : ∀ k : n, μ k ^ 2 = 1 := by
    intro k
    have hnorm1 : ‖μ k‖ = 1 := by
      have h1 := toCMat_orthogonal_norm hO (φ k t)
      have h2 : (toCMat O).toEuclideanLin (φ k t) = μ k • φ k t := by
        ext i
        simpa [toCMat, Matrix.toLpLin_apply] using congrFun (heigO t k) i
      rw [h2, norm_smul, (horth t).1 k, mul_one] at h1
      exact h1
    have hre_sq : (μ k).re ^ 2 = 1 := by
      have habs : Complex.normSq (μ k) = 1 := by
        rw [Complex.normSq_eq_norm_sq, hnorm1, one_pow]
      rw [Complex.normSq_apply, hμ_im k] at habs
      nlinarith
    apply Complex.ext
    · rw [sq, Complex.mul_re, Complex.one_re, hμ_im k]
      linarith [hre_sq, sq (μ k).re]
    · rw [sq, Complex.mul_im, Complex.one_im, hμ_im k]
      ring
  have hO2_eq : O ^ 2 = 1 := by
    refine toCMat_eq_one_of_mulVec_basis (horth t) fun k ↦ ?_
    rw [toCMat_sq, sq, ← Matrix.mulVec_mulVec]
    have h1 : toCMat O *ᵥ (φ k t).ofLp = μ k • (φ k t).ofLp := heigO t k
    rw [h1, Matrix.mulVec_smul, h1, smul_smul, ← sq, hμ_sq k, one_smul]
  exact hO2 hO2_eq

/-- If real symmetric matrices `A` and `B` commute with an orthogonal matrix `O` satisfying
`O ^ 2 ≠ 1`, then `(A, B)` is a bad pair. -/
theorem isBadPair_of_commute_sq_ne_one {n : Type*} [Fintype n] [DecidableEq n]
    {A B O : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hO : O ∈ Matrix.orthogonalGroup n ℝ) (hOA : O * A = A * O) (hOB : O * B = B * O)
    (hO2 : O ^ 2 ≠ 1) :
    IsBadPair A B := by
  rw [isBadPair_def]
  simp only [← pencil_def]
  exact fun t ⟨hsimp, _⟩ ↦
    not_hasSimpleEigenvalues_of_commute_sq_ne_one hA hB hO hOA hOB hO2 t hsimp

/-- If real symmetric matrices `A` and `B` commute with an orthogonal matrix `O ≠ 1` that fixes
the `j`-th standard basis vector `Pi.single j 1`, then `A + t • B` admits a globally
real-analytic eigenvector `φ t` whose `j`-th coordinate vanishes for every `t : ℝ`. -/
theorem exists_analytic_vanishing_eigenvector_of_commute_fix_basis {n : Type*} [Fintype n]
    [DecidableEq n] {A B O : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hO : O ∈ Matrix.orthogonalGroup n ℝ) (hO1 : O ≠ 1) (hOA : O * A = A * O)
    (hOB : O * B = B * O) {j : n} (hOj : O *ᵥ Pi.single j 1 = Pi.single j 1) :
    ∃ (lam : ℝ → ℝ) (φ : ℝ → EuclideanSpace ℂ n),
      AnalyticOnNhd ℝ lam Set.univ ∧ AnalyticOnNhd ℝ φ Set.univ ∧
      (∀ t : ℝ, φ t ≠ 0) ∧
      (∀ t : ℝ, (A.map (algebraMap ℝ ℂ) + (t : ℂ) • B.map (algebraMap ℝ ℂ)) *ᵥ (φ t).ofLp =
        (lam t : ℂ) • (φ t).ofLp) ∧
      (∀ t : ℝ, (φ t).ofLp j = 0) := by
  obtain ⟨lam, μ, φ, hlam, hφ, horth, heigH, heigO⟩ :=
    exists_analytic_simultaneous_eigenbasis_real hA hB hO hOA hOB
  have hex_k : ∃ k₀ : n, μ k₀ ≠ 1 := by
    by_contra hall
    push Not at hall
    have hO_eq : O = 1 := toCMat_eq_one_of_mulVec_basis (horth 0) fun k ↦ by
      simpa [toCMat, hall k] using heigO 0 k
    exact hO1 hO_eq
  obtain ⟨k₀, hk₀⟩ := hex_k
  let ej : EuclideanSpace ℂ n := EuclideanSpace.single j (1 : ℂ)
  have hOej : (toCMat O).toEuclideanLin ej = ej := by
    ext i
    have hi := congrArg (algebraMap ℝ ℂ) (congrFun hOj i)
    have hsingle : ej.ofLp = Pi.single j (1 : ℂ) := by
      ext a; simp [ej, EuclideanSpace.single, Pi.single_apply]
    simp only [toCMat, Matrix.toLpLin_apply, hsingle, Matrix.mulVec_single_one] at hi ⊢
    by_cases h : i = j <;> simp_all
  refine ⟨lam k₀, φ k₀, hlam k₀, hφ k₀, fun t ↦ (horth t).ne_zero k₀, fun t ↦ heigH t k₀, ?_⟩
  intro t
  have hinner := toCMat_orthogonal_inner hO (φ k₀ t) ej
  have hOφ : (toCMat O).toEuclideanLin (φ k₀ t) = μ k₀ • φ k₀ t := by
    ext i
    simpa [toCMat, Matrix.toLpLin_apply] using congrFun (heigO t k₀) i
  rw [hOφ, hOej, inner_smul_left, ← Complex.star_def] at hinner
  have hmul : (star (μ k₀) - 1) * ⟪φ k₀ t, ej⟫_ℂ = 0 := by linear_combination hinner
  have hstar_ne : star (μ k₀) - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hk₀ (star_inj.mp (by simpa using h))
  have hinner0 : ⟪φ k₀ t, ej⟫_ℂ = 0 := (mul_eq_zero.mp hmul).resolve_left hstar_ne
  simpa [ej, EuclideanSpace.inner_single_right] using hinner0

/-- If real symmetric matrices `A` and `B` commute with an orthogonal matrix `O ≠ 1` that fixes
the `j`-th standard basis vector `Pi.single j 1`, then `pencil A B t = A + t • B` fails to have
non-vanishing eigenvectors at every `t : ℝ`. -/
theorem not_hasNonvanishingEigenvectors_of_commute_fix_basis {n : Type*} [Fintype n]
    [DecidableEq n] {A B O : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hO : O ∈ Matrix.orthogonalGroup n ℝ) (hO1 : O ≠ 1) (hOA : O * A = A * O)
    (hOB : O * B = B * O) {j : n} (hOj : O *ᵥ Pi.single j 1 = Pi.single j 1) (t : ℝ) :
    ¬ HasNonvanishingEigenvectors (pencil A B t) := by
  intro hnv
  rw [hasNonvanishingEigenvectors_def] at hnv
  obtain ⟨lam, φ, _, _, hne0, heig, hj0⟩ :=
    exists_analytic_vanishing_eigenvector_of_commute_fix_basis hA hB hO hO1 hOA hOB hOj
  let uRe : n → ℝ := fun i ↦ ((φ t).ofLp i).re
  let uIm : n → ℝ := fun i ↦ ((φ t).ofLp i).im
  have heig_re : pencil A B t *ᵥ uRe = lam t • uRe := by
    ext i
    have hi := congrArg Complex.re (congrFun (heig t) i)
    simpa [pencil_def, uRe, Matrix.mulVec, dotProduct, Matrix.add_apply,
      Matrix.smul_apply] using hi
  have heig_im : pencil A B t *ᵥ uIm = lam t • uIm := by
    ext i
    have hi := congrArg Complex.im (congrFun (heig t) i)
    simpa [pencil_def, uIm, Matrix.mulVec, dotProduct, Matrix.add_apply,
      Matrix.smul_apply] using hi
  have hj_re : uRe j = 0 := by simp [uRe, hj0 t]
  have hj_im : uIm j = 0 := by simp [uIm, hj0 t]
  by_cases huRe : uRe = 0
  · have huIm : uIm ≠ 0 := by
      intro huIm0
      apply hne0 t
      ext i
      apply Complex.ext
      · exact congrFun huRe i
      · exact congrFun huIm0 i
    exact hnv (lam t) uIm huIm heig_im j hj_im
  · exact hnv (lam t) uRe huRe heig_re j hj_re

/-- If real symmetric matrices `A` and `B` commute with an orthogonal matrix `O ≠ 1` that fixes
the `j`-th standard basis vector `Pi.single j 1`, then `(A, B)` is a bad pair. -/
theorem isBadPair_of_commute_fix_basis {n : Type*} [Fintype n] [DecidableEq n]
    {A B O : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hO : O ∈ Matrix.orthogonalGroup n ℝ) (hO1 : O ≠ 1) (hOA : O * A = A * O)
    (hOB : O * B = B * O) {j : n} (hOj : O *ᵥ Pi.single j 1 = Pi.single j 1) :
    IsBadPair A B := by
  rw [isBadPair_def]
  simp only [← pencil_def]
  exact fun t ⟨_, hnv⟩ ↦
    not_hasNonvanishingEigenvectors_of_commute_fix_basis hA hB hO hO1 hOA hOB hOj t hnv

/-! ### Permutation Symmetries in Odd Dimension -/

/-- If `Fintype.card n` is odd and real symmetric matrices `A` and `B` commute with the
permutation matrix `σ.permMatrix ℝ` of a nontrivial permutation `σ ≠ 1`, then `(A, B)` is a
bad pair. -/
theorem isBadPair_of_commute_perm_of_odd {n : Type*} [Fintype n] [DecidableEq n]
    (hodd : Odd (Fintype.card n)) {A B : Matrix n n ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {σ : Equiv.Perm n} (hσ1 : σ ≠ 1)
    (hσA : σ.permMatrix ℝ * A = A * σ.permMatrix ℝ)
    (hσB : σ.permMatrix ℝ * B = B * σ.permMatrix ℝ) :
    IsBadPair A B := by
  let O : Matrix n n ℝ := σ.permMatrix ℝ
  have hO : O ∈ Matrix.orthogonalGroup n ℝ := Matrix.permMatrix_mem_orthogonalGroup ℝ σ
  have perm_eq_one : ∀ τ : Equiv.Perm n, τ.permMatrix ℝ = 1 → τ = 1 := by
    intro τ hτ
    ext i
    have hii := congrFun (congrArg (· *ᵥ Pi.single i (1 : ℝ)) hτ) i
    rw [Matrix.permMatrix_mulVec, Matrix.one_mulVec] at hii
    simp only [Function.comp_apply, Pi.single_apply] at hii
    by_contra hne
    have hne' : ¬ τ i = i := hne
    simp [hne'] at hii
  have hO1 : O ≠ 1 := fun h ↦ hσ1 (perm_eq_one σ h)
  by_cases hO2 : O ^ 2 = 1
  · have hσ2 : σ * σ = 1 := by
      apply perm_eq_one
      rw [Matrix.permMatrix_mul, ← sq]
      exact hO2
    obtain ⟨j, hσj⟩ := exists_fixed_point_of_involution_odd hodd hσ2
    have hOj : O *ᵥ Pi.single j 1 = Pi.single j 1 := by
      ext i
      rw [Matrix.permMatrix_mulVec]
      simp only [Function.comp_apply, Pi.single_apply]
      by_cases hij : σ i = j
      · have hij' : j = i := by
          calc j = σ (σ i) := by rw [hij, hσj]
            _ = i := DFunLike.congr_fun hσ2 i
        simp [hij, hij']
      · have hij' : j ≠ i := fun h ↦ hij (h ▸ hσj)
        simp [hij, hij'.symm]
    exact isBadPair_of_commute_fix_basis hA hB hO hO1 hσA hσB hOj
  · exact isBadPair_of_commute_sq_ne_one hA hB hO hσA hσB hO2

end Papers.arxiv_2512_00278
