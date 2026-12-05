module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Calvetti, N. Hyvönen, V. Kolehmainen, E.
   Somersalo, "Spotlight Inversion by Orthogonal Projections", arXiv:2509.15512v2,
   https://arxiv.org/abs/2509.15512v2, DOI: https://doi.org/10.1137/25m1807150. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15512.LocalTomography

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Local Tomography: Concrete and Sharpness Witnesses

Concrete `Fin 2` local-tomography witnesses and over-truncation sharpness witness accompanying
`Papers.«arxiv-2509.15512».LocalTomography` for Section 4.2 (*Local tomography*, lines 802–892)
of:

> D. Calvetti, N. Hyvönen, V. Kolehmainen, and E. Somersalo,
> *Spotlight inversion by orthogonal projections*,
> `arXiv:2509.15512` (`ProjectionPaperRevision.tex`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2509.15512»` and rely strictly on standard Lean
axioms.

- `localTomography_ortho_fin_two_witness`: orthogonal `Fin 2` witness verifying exact agreement
  of `fullModelRoiMap`, `marginalizedRoiMap`, `projectedRoiMap`, and `naiveRoiMap` with zero
  relative error.
- `localTomography_nonortho_fin_two_witness`: non-orthogonal `Fin 2` witness showing positive
  relative error for `naiveRoiMap` while `projectedRoiMap` eliminates arbitrary nuisance clutter.
- `localTomography_overtruncation_sharpness_witness`: sharpness witness showing that
  over-truncating to `A₂.rank ≤ r` can zero out `projectedRoiMap` and yield relative error `1`.

## Source correspondence

- `ProjectionPaperRevision.tex` (Section 4.2, lines 802–892):
  - Lines 840–866 (Figure 4): `localTomography_ortho_fin_two_witness`,
    `localTomography_nonortho_fin_two_witness`.
  - Orthogonal-clutter rank sharpness (`A₂.rank ≤ r` vs. `r = A₂.rank`):
    `localTomography_overtruncation_sharpness_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2509_15512

open Real TauCeti.Probability
open scoped Matrix RealInnerProductSpace

/-! ### 1. Concrete Nontrivial Witnesses -/

section Witnesses

private lemma fin_two_partialSpotlightProj_swap_one :
    let u : OrthonormalBasis (Fin (Fintype.card (Fin 2))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).reindex (Equiv.swap 0 1)
    partialSpotlightProj u 1 = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] := by
  intro u
  rw [partialSpotlightProj_eq_sum_vecMulVec u 1]
  have hfilt : (Finset.univ.filter fun j : Fin (Fintype.card (Fin 2)) ↦ 1 ≤ j.1) = {1} := by
    ext j; fin_cases j <;> simp [Fin.ext_iff]
  have hu1_vec : u 1 = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    rw [show u 1 = ((EuclideanSpace.basisFun (Fin 2) ℝ).reindex
        (Equiv.swap (0 : Fin 2) 1)) (1 : Fin 2) from rfl,
      OrthonormalBasis.reindex_apply]
    simp
  have hu1 : (u 1).ofLp = ![1, 0] := by
    rw [hu1_vec]; ext i; fin_cases i <;> simp
  rw [hfilt, Finset.sum_singleton, hu1]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec]

private lemma inv_fin_one_const {a : ℝ} (ha : a ≠ 0) :
    (Matrix.of ![![a]] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = Matrix.of ![![a⁻¹]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, ha]

private lemma norm_fin_one (a : ℝ) :
    ‖(WithLp.toLp 2 ![a] : EuclideanSpace ℝ (Fin 1))‖ = |a| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma eval_fin_one_two (s : ℝ) (N : Matrix (Fin 1) (Fin 2) ℝ) (a b : ℝ) :
    (Matrix.of ![![s]] * N).toEuclideanLin (WithLp.toLp 2 ![a, b]) =
      WithLp.toLp 2 ![s * (N 0 0 * a + N 0 1 * b)] := by
  ext i; fin_cases i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_one, Matrix.of_apply, Fin.mk_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Orthogonal `Fin 2` local-tomography witness**: for `A₁ = !![1; 0]`, `A₂ = !![0; 1]`,
`σ = 1`, `ζ = 1`, `b = (2, 10)`, and SVD-aligned basis `u = (basisFun (Fin 2) ℝ).reindex
(Equiv.swap 0 1)` at `r = 1`, all four estimators equal `![1]` with zero relative error. -/
theorem localTomography_ortho_fin_two_witness :
    let A₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let A₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 10]
    let u : OrthonormalBasis (Fin (Fintype.card (Fin 2))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).reindex (Equiv.swap 0 1)
    let xRef : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    LinearMap.range A₁.toEuclideanLin ⟂ LinearMap.range A₂.toEuclideanLin ∧
      fullModelRoiMap A₁ A₂ 1 1 b = xRef ∧ marginalizedRoiMap A₁ A₂ 1 1 b = xRef ∧
      projectedRoiMap u 1 A₁ 1 1 b = xRef ∧ naiveRoiMap A₁ 1 1 b = xRef ∧
      relativeReconError (projectedRoiMap u 1 A₁ 1 1 b) (fullModelRoiMap A₁ A₂ 1 1 b) = 0 ∧
      relativeReconError (marginalizedRoiMap A₁ A₂ 1 1 b) (fullModelRoiMap A₁ A₂ 1 1 b) = 0 := by
  intro A₁ A₂ b u xRef
  have hortho : LinearMap.range A₁.toEuclideanLin ⟂ LinearMap.range A₂.toEuclideanLin := by
    rw [Submodule.isOrtho_iff_inner_eq]; rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [A₁, A₂, Matrix.toLpLin_apply, dotProduct]
  have hnaive : naiveRoiMap A₁ 1 1 b = xRef := by
    have hgram : A₁ᵀ * A₁ + ((1 : ℝ) ^ 2 / (1 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        Matrix.of ![![2]] := by
      ext i j; fin_cases i; fin_cases j; simp [A₁, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    rw [naiveRoiMap_def, isotropicMapEstimate_def, Matrix.tikhonovMatrix_def,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq, hgram,
      inv_fin_one_const two_ne_zero, show b = WithLp.toLp 2 ![2, 10] from rfl, eval_fin_one_two]
    ext i; fin_cases i; simp [xRef, A₁]
  have hfull : fullModelRoiMap A₁ A₂ 1 1 b = xRef :=
    (fullModelRoiMap_eq_naiveRoiMap_of_isOrtho hortho one_pos one_pos b).trans hnaive
  have hmarg : marginalizedRoiMap A₁ A₂ 1 1 b = xRef :=
    (fullModelRoiMap_eq_marginalizedRoiMap A₁ A₂ one_pos one_pos b).symm.trans hfull
  have hproj : projectedRoiMap u 1 A₁ 1 1 b = xRef := by
    have hP : partialSpotlightProj u 1 = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] :=
      fin_two_partialSpotlightProj_swap_one
    have hPA₁ : partialSpotlightProj u 1 * A₁ = A₁ := by
      rw [hP]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [A₁, Matrix.mul_apply, Fin.sum_univ_two]
    have hAT : A₁ᵀ * partialSpotlightProj u 1 = A₁ᵀ := by
      rw [hP]; ext i j; fin_cases i; fin_cases j <;>
        simp [A₁, Matrix.mul_apply, Fin.sum_univ_two]
    rw [projectedRoiMap_eq_normal, Matrix.mul_assoc A₁ᵀ, hPA₁, hAT, ← hnaive, naiveRoiMap_def,
      isotropicMapEstimate_def, Matrix.tikhonovMatrix_def,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq]
  refine ⟨hortho, hfull, hmarg, hproj, hnaive, ?_, ?_⟩
  · rw [hproj, hfull, relativeReconError_self]
  · rw [hmarg, hfull, relativeReconError_self]

/-- **Non-orthogonal `Fin 2` local-tomography witness**: for `A₁ = !![1; 1]`, `A₂ = !![0; 1]`,
`σ = 1`, `ζ = 1`, and `b = (2, 10)`, `fullModelRoiMap = marginalizedRoiMap = ![14 / 5]`,
`naiveRoiMap = ![4]` has strictly positive relative error `3 / 7 > 0`, while `projectedRoiMap`
eliminates arbitrary clutter `c` in coordinate `1` and returns `![1]`. -/
theorem localTomography_nonortho_fin_two_witness :
    let A₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let A₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 10]
    let u : OrthonormalBasis (Fin (Fintype.card (Fin 2))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).reindex (Equiv.swap 0 1)
    fullModelRoiMap A₁ A₂ 1 1 b = WithLp.toLp 2 ![14 / 5] ∧
      marginalizedRoiMap A₁ A₂ 1 1 b = WithLp.toLp 2 ![14 / 5] ∧
      naiveRoiMap A₁ 1 1 b = WithLp.toLp 2 ![4] ∧
      relativeReconError (naiveRoiMap A₁ 1 1 b) (fullModelRoiMap A₁ A₂ 1 1 b) = 3 / 7 ∧
      0 < relativeReconError (naiveRoiMap A₁ 1 1 b) (fullModelRoiMap A₁ A₂ 1 1 b) ∧
      projectedRoiMap u 1 A₁ 1 1 b = WithLp.toLp 2 ![1] ∧
      ∀ c : ℝ, projectedRoiMap u 1 A₁ 1 1 (WithLp.toLp 2 ![2, c]) = WithLp.toLp 2 ![1] := by
  intro A₁ A₂ b u
  have hgram : (Matrix.fromCols A₁ A₂)ᵀ * Matrix.fromCols A₁ A₂ +
      ((1 : ℝ) ^ 2 / (1 : ℝ) ^ 2) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      Matrix.fromBlocks (Matrix.of ![![3]]) (Matrix.of ![![1]])
        (Matrix.of ![![1]]) (Matrix.of ![![2]]) := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [A₁, A₂, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hinv : ((Matrix.fromCols A₁ A₂)ᵀ * Matrix.fromCols A₁ A₂ +
      ((1 : ℝ) ^ 2 / (1 : ℝ) ^ 2) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ))⁻¹ =
      Matrix.fromBlocks (Matrix.of ![![2 / 5]]) (Matrix.of ![![-(1 / 5)]])
        (Matrix.of ![![-(1 / 5)]]) (Matrix.of ![![3 / 5]]) := by
    rw [hgram]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1 <;> (ext i j; fin_cases i; fin_cases j; simp; norm_num)
  have hfull : fullModelRoiMap A₁ A₂ 1 1 b = WithLp.toLp 2 ![14 / 5] := by
    rw [fullModelRoiMap_def, isotropicMapEstimate_def, Matrix.tikhonovMatrix_def,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq, hinv]
    ext i; fin_cases i
    change ((Matrix.fromBlocks (Matrix.of ![![(2 / 5 : ℝ)]]) (Matrix.of ![![-(1 / 5)]])
        (Matrix.of ![![-(1 / 5)]]) (Matrix.of ![![(3 / 5 : ℝ)]]) *
        (Matrix.fromCols A₁ A₂)ᵀ).toEuclideanLin b).ofLp (Sum.inl 0) = (14 / 5 : ℝ)
    simp [b, A₁, A₂, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]; norm_num
  have hmarg : marginalizedRoiMap A₁ A₂ 1 1 b = WithLp.toLp 2 ![14 / 5] :=
    (fullModelRoiMap_eq_marginalizedRoiMap A₁ A₂ one_pos one_pos b).symm.trans hfull
  have hnaive : naiveRoiMap A₁ 1 1 b = WithLp.toLp 2 ![4] := by
    have hg1 : A₁ᵀ * A₁ + ((1 : ℝ) ^ 2 / (1 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        Matrix.of ![![3]] := by
      ext i j; fin_cases i; fin_cases j; simp [A₁, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    rw [naiveRoiMap_def, isotropicMapEstimate_def, Matrix.tikhonovMatrix_def,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq, hg1,
      inv_fin_one_const (by norm_num), show b = WithLp.toLp 2 ![2, 10] from rfl, eval_fin_one_two]
    ext i; fin_cases i; simp [A₁]; norm_num
  have herr :
      relativeReconError (naiveRoiMap A₁ 1 1 b) (fullModelRoiMap A₁ A₂ 1 1 b) = 3 / 7 := by
    rw [hnaive, hfull, relativeReconError_def]
    have hdiff : (WithLp.toLp 2 ![4] : EuclideanSpace ℝ (Fin 1)) - WithLp.toLp 2 ![14 / 5] =
        WithLp.toLp 2 ![6 / 5] := by ext i; fin_cases i; simp; norm_num
    rw [hdiff, norm_fin_one (6 / 5), norm_fin_one (14 / 5)]; norm_num
  have hproj_all : ∀ c : ℝ,
      projectedRoiMap u 1 A₁ 1 1 (WithLp.toLp 2 ![2, c]) = WithLp.toLp 2 ![1] := fun c ↦ by
    have hP : partialSpotlightProj u 1 = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] :=
      fin_two_partialSpotlightProj_swap_one
    have hg : A₁ᵀ * partialSpotlightProj u 1 * A₁ +
        ((1 : ℝ) ^ 2 / (1 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of ![![2]] := by
      rw [hP]; ext i j; fin_cases i; fin_cases j
      simp [A₁, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    rw [projectedRoiMap_eq_normal, hg, inv_fin_one_const two_ne_zero, eval_fin_one_two, hP]
    ext i; fin_cases i; simp [A₁, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨hfull, hmarg, hnaive, herr, by rw [herr]; norm_num, hproj_all 10, hproj_all⟩

/-- **Sharpness witness for truncation rank**: in `localTomography_ortho_fin_two_witness`,
`A₂.rank = 1`, yet over-truncating to `r = 2` (`A₂.rank ≤ r`) zeroes out
`partialSpotlightProj u 2`, giving `projectedRoiMap u 2 A₁ 1 1 b = 0 ≠ fullModelRoiMap` and
relative error `1`. -/
theorem localTomography_overtruncation_sharpness_witness :
    let A₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let A₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 10]
    let u : OrthonormalBasis (Fin (Fintype.card (Fin 2))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).reindex (Equiv.swap 0 1)
    A₂.rank ≤ 2 ∧ projectedRoiMap u 2 A₁ 1 1 b = 0 ∧
      projectedRoiMap u 2 A₁ 1 1 b ≠ fullModelRoiMap A₁ A₂ 1 1 b ∧
      relativeReconError (projectedRoiMap u 2 A₁ 1 1 b) (fullModelRoiMap A₁ A₂ 1 1 b) = 1 := by
  intro A₁ A₂ b u
  have hr : A₂.rank ≤ 2 := by simpa [Fintype.card_fin] using A₂.rank_le_card_height
  have hproj : projectedRoiMap u 2 A₁ 1 1 b = 0 := by
    rw [projectedRoiMap_def,
      partialSpotlightProj_of_card_le u (by simp [Fintype.card_fin]),
      Matrix.zero_mul, map_zero, LinearMap.zero_apply, isotropicMapEstimate_zero_rhs]
  have hfull : fullModelRoiMap A₁ A₂ 1 1 b = WithLp.toLp 2 ![1] :=
    localTomography_ortho_fin_two_witness.2.1
  have hne : projectedRoiMap u 2 A₁ 1 1 b ≠ fullModelRoiMap A₁ A₂ 1 1 b := by
    rw [hproj, hfull]; intro h0
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0; simp at hval
  have herr : relativeReconError (projectedRoiMap u 2 A₁ 1 1 b) (fullModelRoiMap A₁ A₂ 1 1 b) =
      1 := by
    rw [hproj, hfull, relativeReconError_def, zero_sub, norm_neg, norm_fin_one 1, abs_one,
      div_one]
  exact ⟨hr, hproj, hne, herr⟩

end Witnesses

end Papers.arxiv_2509_15512
