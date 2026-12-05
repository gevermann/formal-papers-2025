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

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2509_15512.ForwardSpotlight
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Partial SVD Spotlight Projection and Residual Expansion

Formalization of the rank-$r$ partial SVD orthogonal projectors, complete SVD left-singular basis
extension, tail residual expansion, and Frobenius norm identity from Section 3.3 of:

> D. Calvetti, N. Hyvönen, V. Kolehmainen, and E. Somersalo,
> *Spotlight inversion by orthogonal projections*,
> `arXiv:2509.15512` (`ProjectionPaperRevision.tex`).

For the Gaussian expected squared norms and clutter-to-noise ratio criteria $R_r$, see
`Papers.«arxiv-2509.15512».ClutterNoiseRatio`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2509.15512»`.

- **Rank-$r$ SVD partial projectors**:
  - `partialClutterProj`, `partialClutterProj_def`, `partialSpotlightProj`,
    `partialSpotlightProj_def`, `partialSpotlightProj_eq_orthogonal_starProjectionMatrix`:
    rank-$r$ partial clutter projector $P_r$ onto $\mathrm{span}\{u_0, \dots, u_{r-1}\}$ and
    complementary partial spotlight projector $P_r^\perp = I - P_r$.
  - `toEuclideanLin_partialClutterProj`, `toEuclideanLin_partialSpotlightProj`,
    `isHermitian_partialClutterProj`, `isHermitian_partialSpotlightProj`,
    `isIdempotentElem_partialClutterProj`, `isIdempotentElem_partialSpotlightProj`,
    `partialClutterProj_mul_partialSpotlightProj`, `partialSpotlightProj_mul_partialClutterProj`.
  - `partialClutterProj_toEuclideanLin_basis`, `partialSpotlightProj_toEuclideanLin_basis`,
    `partialClutterProj_toEuclideanLin_apply`, `partialSpotlightProj_toEuclideanLin_apply`,
    `partialClutterProj_zero`, `partialSpotlightProj_zero`, `partialClutterProj_of_card_le`,
    `partialSpotlightProj_of_card_le`, `partialClutterProj_eq_sum_vecMulVec`,
    `partialSpotlightProj_eq_sum_vecMulVec`, `trace_partialClutterProj`,
    `trace_partialSpotlightProj`.
- **Complete SVD basis extension, tail residual expansion, and Frobenius identity**:
  - `exists_complete_svd_orthonormalBasis`, `span_partial_eq_range_of_rank`,
    `partialSpotlightProj_mul_toEuclideanLin_eq_sum_tail`,
    `partialSpotlightProj_mul_eq_sum_vecMulVec`, `partialSpotlightProj_mul_eq_zero_of_rank_le`,
    `partialClutterProj_eq_clutterProj_of_rank`, `partialSpotlightProj_eq_spotlightProj_of_rank`,
    `partialSpotlight_forward_eq`, `frobenius_norm_sq_partialSpotlightProj_mul_sqrt`.

## Source correspondence

- `ProjectionPaperRevision.tex` (Section 3.3, lines 514–568):
  - Lines 518–539: `partialClutterProj`, `partialSpotlightProj`,
    `partialClutterProj_eq_sum_vecMulVec`, `partialSpotlightProj_eq_sum_vecMulVec`,
    `exists_complete_svd_orthonormalBasis`, `partialSpotlight_forward_eq`.
  - Lines 540–544 (`\label{PrA}`): `partialSpotlightProj_mul_toEuclideanLin_eq_sum_tail`,
    `partialSpotlightProj_mul_eq_sum_vecMulVec`, `partialSpotlightProj_mul_eq_zero_of_rank_le`.
  - Lines 544–568: `trace_partialSpotlightProj`,
    `frobenius_norm_sq_partialSpotlightProj_mul_sqrt` (see `ClutterNoiseRatio` for the
    Gaussian expected squared norms and clutter-to-noise ratio criteria $R_r$).
-/

@[expose] public section

namespace Papers.arxiv_2509_15512

open Matrix
open scoped Matrix MatrixOrder RealInnerProductSpace

/-! ### 1. Rank-`r` SVD Partial Projectors -/

section PartialProjectors
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Rank-`r` partial clutter projector `P_r` onto `span (u '' { j | j.1 < r })`. -/
noncomputable def partialClutterProj
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) (r : ℕ) :
    Matrix m m ℝ :=
  (Submodule.span ℝ (u '' { j : Fin (Fintype.card m) | j.1 < r })).starProjectionMatrix

/-- Definitional formula for `partialClutterProj`. -/
theorem partialClutterProj_def
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) (r : ℕ) :
    partialClutterProj u r =
      (Submodule.span ℝ
        (u '' { j : Fin (Fintype.card m) | j.1 < r })).starProjectionMatrix := rfl

/-- Complementary partial spotlight projector `P_r^⊥ = 1 - P_r`. -/
noncomputable def partialSpotlightProj
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) (r : ℕ) :
    Matrix m m ℝ :=
  1 - partialClutterProj u r

/-- Definitional formula for `partialSpotlightProj`. -/
theorem partialSpotlightProj_def
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) (r : ℕ) :
    partialSpotlightProj u r = 1 - partialClutterProj u r := rfl

/-- `partialSpotlightProj u r` projects onto `(span (u '' { j | j.1 < r }))ᗮ`. -/
theorem partialSpotlightProj_eq_orthogonal_starProjectionMatrix
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) (r : ℕ) :
    partialSpotlightProj u r =
      (Submodule.span ℝ
        (u '' { j : Fin (Fintype.card m) | j.1 < r }))ᗮ.starProjectionMatrix := by
  rw [partialSpotlightProj_def, partialClutterProj_def,
    Submodule.starProjectionMatrix_orthogonal]

/-- Applying `Matrix.toEuclideanLin` to `partialClutterProj u r` yields the orthogonal projection
onto `span (u '' { j | j.1 < r })`. -/
@[simp, grind =]
theorem toEuclideanLin_partialClutterProj
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) (r : ℕ) :
    (partialClutterProj u r).toEuclideanLin = (Submodule.span ℝ
      (u '' { j : Fin (Fintype.card m) | j.1 < r })).starProjection.toLinearMap := by
  rw [partialClutterProj_def, Submodule.toEuclideanLin_starProjectionMatrix]

/-- Applying `Matrix.toEuclideanLin` to `partialSpotlightProj u r` yields the orthogonal
projection onto `(span (u '' { j | j.1 < r }))ᗮ`. -/
@[simp, grind =]
theorem toEuclideanLin_partialSpotlightProj
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) (r : ℕ) :
    (partialSpotlightProj u r).toEuclideanLin = (Submodule.span ℝ
      (u '' { j : Fin (Fintype.card m) | j.1 < r }))ᗮ.starProjection.toLinearMap := by
  rw [partialSpotlightProj_eq_orthogonal_starProjectionMatrix,
    Submodule.toEuclideanLin_starProjectionMatrix]

/-- `partialClutterProj u r` is symmetric (Hermitian). -/
theorem isHermitian_partialClutterProj
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) (r : ℕ) :
    (partialClutterProj u r).IsHermitian := Submodule.isHermitian_starProjectionMatrix _

/-- `partialSpotlightProj u r` is symmetric (Hermitian). -/
theorem isHermitian_partialSpotlightProj
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) (r : ℕ) :
    (partialSpotlightProj u r).IsHermitian := by
  rw [partialSpotlightProj_eq_orthogonal_starProjectionMatrix]
  exact Submodule.isHermitian_starProjectionMatrix _

/-- `partialClutterProj u r` is idempotent. -/
theorem isIdempotentElem_partialClutterProj
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) (r : ℕ) :
    IsIdempotentElem (partialClutterProj u r) :=
  Submodule.isIdempotentElem_starProjectionMatrix _

/-- `partialSpotlightProj u r` is idempotent. -/
theorem isIdempotentElem_partialSpotlightProj
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) (r : ℕ) :
    IsIdempotentElem (partialSpotlightProj u r) := by
  rw [partialSpotlightProj_eq_orthogonal_starProjectionMatrix]
  exact Submodule.isIdempotentElem_starProjectionMatrix _

/-- `partialClutterProj u r` and `partialSpotlightProj u r` annihilate each other:
`P_r * P_r^⊥ = 0`. -/
@[simp, grind =]
theorem partialClutterProj_mul_partialSpotlightProj
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) (r : ℕ) :
    partialClutterProj u r * partialSpotlightProj u r = 0 := by
  rw [partialSpotlightProj_def, Matrix.mul_sub, Matrix.mul_one,
    (isIdempotentElem_partialClutterProj u r).eq, sub_self]

/-- `partialSpotlightProj u r` and `partialClutterProj u r` annihilate each other:
`P_r^⊥ * P_r = 0`. -/
@[simp, grind =]
theorem partialSpotlightProj_mul_partialClutterProj
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) (r : ℕ) :
    partialSpotlightProj u r * partialClutterProj u r = 0 := by
  rw [partialSpotlightProj_def, Matrix.sub_mul, Matrix.one_mul,
    (isIdempotentElem_partialClutterProj u r).eq, sub_self]

/-- Basis-vector action of `partialClutterProj u r`. -/
theorem partialClutterProj_toEuclideanLin_basis
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) (r : ℕ)
    (j : Fin (Fintype.card m)) :
    (partialClutterProj u r).toEuclideanLin (u j) = if j.1 < r then u j else 0 := by
  rw [toEuclideanLin_partialClutterProj, ContinuousLinearMap.coe_coe]
  split_ifs with hj
  · exact Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨j, hj, rfl⟩)
  · refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.zero_mem (Submodule.span ℝ (u '' { j : Fin (Fintype.card m) | j.1 < r })))
      fun y hy ↦ ?_
    rw [sub_zero]
    refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hy
    rcases hz with ⟨k, hk, rfl⟩
    have hne : j ≠ k := fun h ↦ hj (h ▸ hk)
    rw [orthonormal_iff_ite.mp u.orthonormal]; simp [hne]

/-- Basis-vector action of `partialSpotlightProj u r`. -/
theorem partialSpotlightProj_toEuclideanLin_basis
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) (r : ℕ)
    (j : Fin (Fintype.card m)) :
    (partialSpotlightProj u r).toEuclideanLin (u j) = if r ≤ j.1 then u j else 0 := by
  rw [partialSpotlightProj_def, map_sub, LinearMap.sub_apply, toLpLin_one,
    LinearMap.id_apply, partialClutterProj_toEuclideanLin_basis]
  split_ifs with h1 h2 <;> first | omega | exact sub_self _ | exact sub_zero _

/-- Vector expansion `(partialClutterProj u r).toEuclideanLin x = ∑_{j < r} ⟪u j, x⟫ u j`. -/
theorem partialClutterProj_toEuclideanLin_apply
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) (r : ℕ)
    (x : EuclideanSpace ℝ m) :
    (partialClutterProj u r).toEuclideanLin x =
      ∑ j : Fin (Fintype.card m) with j.1 < r, ⟪u j, x⟫ • u j := by
  conv_lhs => rw [← u.sum_repr' x]
  simp_rw [map_sum, map_smul, partialClutterProj_toEuclideanLin_basis, smul_ite, smul_zero,
    Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- Vector expansion `(partialSpotlightProj u r).toEuclideanLin x = ∑_{r ≤ j} ⟪u j, x⟫ u j`. -/
theorem partialSpotlightProj_toEuclideanLin_apply
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) (r : ℕ)
    (x : EuclideanSpace ℝ m) :
    (partialSpotlightProj u r).toEuclideanLin x =
      ∑ j : Fin (Fintype.card m) with r ≤ j.1, ⟪u j, x⟫ • u j := by
  conv_lhs => rw [← u.sum_repr' x]
  simp_rw [map_sum, map_smul, partialSpotlightProj_toEuclideanLin_basis, smul_ite, smul_zero,
    Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- At `r = 0`, `partialClutterProj u 0 = 0`. -/
@[simp, grind =]
theorem partialClutterProj_zero
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) :
    partialClutterProj u 0 = 0 := by
  apply toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
  rw [partialClutterProj_toEuclideanLin_apply, map_zero, LinearMap.zero_apply]; simp

/-- At `r = 0`, `partialSpotlightProj u 0 = 1`. -/
@[simp, grind =]
theorem partialSpotlightProj_zero
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) :
    partialSpotlightProj u 0 = 1 := by
  rw [partialSpotlightProj_def, partialClutterProj_zero, sub_zero]

/-- When `Fintype.card m ≤ r`, `partialClutterProj u r = 1`. -/
theorem partialClutterProj_of_card_le
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) {r : ℕ}
    (hr : Fintype.card m ≤ r) : partialClutterProj u r = 1 := by
  apply toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
  rw [partialClutterProj_toEuclideanLin_apply, toLpLin_one, LinearMap.id_apply]
  have hfilt :
      (Finset.univ.filter fun j : Fin (Fintype.card m) ↦ j.1 < r) = Finset.univ := by
    ext j; simp [lt_of_lt_of_le j.2 hr]
  rw [hfilt]; exact u.sum_repr' x

/-- When `Fintype.card m ≤ r`, `partialSpotlightProj u r = 0`. -/
theorem partialSpotlightProj_of_card_le
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) {r : ℕ}
    (hr : Fintype.card m ≤ r) : partialSpotlightProj u r = 0 := by
  rw [partialSpotlightProj_def, partialClutterProj_of_card_le u hr, sub_self]

omit [Fintype m] [DecidableEq m] in
private lemma toEuclideanLin_vecMulVec {n : Type*} [Fintype n] [DecidableEq n]
    (w : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) (x : EuclideanSpace ℝ n) :
    (Matrix.vecMulVec w.ofLp v.ofLp).toEuclideanLin x = ⟪v, x⟫ • w := by
  ext i
  have hinner : ⟪v, x⟫ = dotProduct v.ofLp x.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  simp only [toLpLin_apply, WithLp.ofLp_toLp, vecMulVec_mulVec, hinner, PiLp.smul_apply,
    Pi.smul_apply, smul_eq_mul, op_smul_eq_mul, mul_comm]

/-- Rank-one sum representation `P_r = ∑_{j < r} u_j u_jᵀ`. -/
theorem partialClutterProj_eq_sum_vecMulVec
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) (r : ℕ) :
    partialClutterProj u r =
      ∑ j : Fin (Fintype.card m) with j.1 < r, Matrix.vecMulVec (u j).ofLp (u j).ofLp := by
  apply toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
  rw [partialClutterProj_toEuclideanLin_apply, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ (toEuclideanLin_vecMulVec (u j) (u j) x).symm

/-- Rank-one sum representation `P_r^⊥ = ∑_{r ≤ j} u_j u_jᵀ`. -/
theorem partialSpotlightProj_eq_sum_vecMulVec
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) (r : ℕ) :
    partialSpotlightProj u r =
      ∑ j : Fin (Fintype.card m) with r ≤ j.1, Matrix.vecMulVec (u j).ofLp (u j).ofLp := by
  apply toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
  rw [partialSpotlightProj_toEuclideanLin_apply, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ (toEuclideanLin_vecMulVec (u j) (u j) x).symm

omit [DecidableEq m] in
private lemma trace_vecMulVec_ofLp (w v : EuclideanSpace ℝ m) :
    (Matrix.vecMulVec w.ofLp v.ofLp).trace = ⟪v, w⟫ := by
  rw [Matrix.trace, Matrix.diag_vecMulVec, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial]
  simp [dotProduct, Pi.mul_apply]

/-- For `r ≤ Fintype.card m`, `(partialClutterProj u r).trace = r`. -/
theorem trace_partialClutterProj
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) {r : ℕ}
    (hr : r ≤ Fintype.card m) : (partialClutterProj u r).trace = r := by
  rw [partialClutterProj_eq_sum_vecMulVec, trace_sum]
  have h1 : ∀ j : Fin (Fintype.card m),
      (Matrix.vecMulVec (u j).ofLp (u j).ofLp).trace = 1 := fun j ↦ by
    rw [trace_vecMulVec_ofLp, real_inner_self_eq_norm_sq, u.orthonormal.1 j, one_pow]
  have hbij : (Finset.univ.filter fun j : Fin (Fintype.card m) ↦ j.1 < r) =
      Finset.univ.image (Fin.castLE hr) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
  simp_rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, hbij,
    Finset.card_image_of_injective _ (Fin.castLE_injective hr), Finset.card_fin]

/-- For `r ≤ Fintype.card m`, `(partialSpotlightProj u r).trace = card m - r`. -/
theorem trace_partialSpotlightProj
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) {r : ℕ}
    (hr : r ≤ Fintype.card m) :
    (partialSpotlightProj u r).trace = (Fintype.card m : ℝ) - r := by
  rw [partialSpotlightProj_def, trace_sub, trace_one, trace_partialClutterProj u hr]

end PartialProjectors

/-! ### 2. Complete SVD Basis Extension, Tail Residual Expansion, and Frobenius Identity -/

section CompleteSVD
variable {m n₂ : Type*} [Fintype m] [Fintype n₂] [DecidableEq n₂]

/-- **Complete SVD left-singular orthonormal basis existence.** For any `A₂ : Matrix m n₂ ℝ`,
there exists an orthonormal basis `u` of `EuclideanSpace ℝ m` agreeing with
`A₂.toEuclideanLin.leftSingularVector` on all nonzero singular values. -/
theorem exists_complete_svd_orthonormalBasis (A₂ : Matrix m n₂ ℝ) :
    ∃ u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m),
      ∀ (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n₂))) (j : Fin (Fintype.card m)),
        (i : ℕ) = j → A₂.toEuclideanLin.singularValues i ≠ 0 →
          u j = A₂.toEuclideanLin.leftSingularVector i := by
  obtain ⟨w, hw⟩ := A₂.toEuclideanLin.exists_orthonormalBasis_apply_eq_leftSingularVector
  let e := finCongr (finrank_euclideanSpace (𝕜 := ℝ) (ι := m))
  refine ⟨w.reindex e, fun i j hij hσ ↦ ?_⟩
  have hj_lt : (j : ℕ) < Module.finrank ℝ (EuclideanSpace ℝ m) := by
    rw [finrank_euclideanSpace]; exact j.2
  have hsymm : e.symm j = ⟨j.1, hj_lt⟩ := by ext; simp [e]
  rw [OrthonormalBasis.reindex_apply, hsymm]; exact hw i ⟨j.1, hj_lt⟩ hij hσ

private lemma toEuclideanLin_rightSingularBasis_eq_smul_basis {A₂ : Matrix m n₂ ℝ}
    {u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)}
    (hu : ∀ (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n₂))) (j : Fin (Fintype.card m)),
      (i : ℕ) = j → A₂.toEuclideanLin.singularValues i ≠ 0 →
        u j = A₂.toEuclideanLin.leftSingularVector i)
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n₂))) :
    A₂.toEuclideanLin (A₂.toEuclideanLin.rightSingularBasis i) =
      if h : (i : ℕ) < Fintype.card m then
        (A₂.toEuclideanLin.singularValues i) • u ⟨i.1, h⟩
      else 0 := by
  rw [A₂.toEuclideanLin.apply_rightSingularBasis i]
  split_ifs with h
  · by_cases hσ : A₂.toEuclideanLin.singularValues i = 0
    · simp [hσ]
    · simp [hu i ⟨i.1, h⟩ rfl hσ]
  · have hge : Module.finrank ℝ (EuclideanSpace ℝ m) ≤ i.1 := by
      rw [finrank_euclideanSpace]; exact not_lt.mp h
    simp [A₂.toEuclideanLin.singularValues_of_finrank_le_right hge]

/-- At `r = A₂.rank`, `span (u '' { j | j.1 < A₂.rank }) = range A₂.toEuclideanLin`. -/
theorem span_partial_eq_range_of_rank (A₂ : Matrix m n₂ ℝ)
    {u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)}
    (hu : ∀ (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n₂))) (j : Fin (Fintype.card m)),
      (i : ℕ) = j → A₂.toEuclideanLin.singularValues i ≠ 0 →
        u j = A₂.toEuclideanLin.leftSingularVector i) :
    Submodule.span ℝ (u '' { j : Fin (Fintype.card m) | j.1 < A₂.rank }) =
      LinearMap.range A₂.toEuclideanLin := by
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
    have hj_lt : j.1 < A₂.rank := hj
    have hj_n₂ : j.1 < Module.finrank ℝ (EuclideanSpace ℝ n₂) := by
      rw [finrank_euclideanSpace]; exact hj_lt.trans_le A₂.rank_le_card_width
    have hσ : A₂.toEuclideanLin.singularValues j.1 ≠ 0 := fun h0 ↦ by
      have hge := A₂.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range.mp h0
      rw [← rank_eq_finrank_range_toEuclideanLin] at hge; omega
    rw [hu ⟨j.1, hj_n₂⟩ j rfl hσ, LinearMap.leftSingularVector_def]
    exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)
  · rw [← rank_eq_finrank_range_toEuclideanLin]
    have hle : A₂.rank ≤ Fintype.card m := A₂.rank_le_card_height
    have hset : (u '' { j : Fin (Fintype.card m) | j.1 < A₂.rank }) =
        Set.range (fun k : Fin A₂.rank ↦ u (Fin.castLE hle k)) := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨j, hj, hju⟩ ↦ ⟨⟨j.1, hj⟩, hju⟩,
        fun ⟨k, hk⟩ ↦ ⟨Fin.castLE hle k, k.2, hk⟩⟩
    rw [hset]
    have hli : LinearIndependent ℝ (fun k : Fin A₂.rank ↦ u (Fin.castLE hle k)) :=
      (u.orthonormal.comp _ (Fin.castLE_injective hle)).linearIndependent
    rw [finrank_span_eq_card hli, Fintype.card_fin]

section WithDecidableM
variable [DecidableEq m]

/-- **Tail SVD residual expansion (vector form)**: `P_r^⊥ A₂ x` retains modes `r ≤ j < card m`. -/
theorem partialSpotlightProj_mul_toEuclideanLin_eq_sum_tail (A₂ : Matrix m n₂ ℝ)
    {u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)}
    (hu : ∀ (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n₂))) (j : Fin (Fintype.card m)),
      (i : ℕ) = j → A₂.toEuclideanLin.singularValues i ≠ 0 →
        u j = A₂.toEuclideanLin.leftSingularVector i)
    (r : ℕ) (x : EuclideanSpace ℝ n₂) :
    let v := A₂.toEuclideanLin.rightSingularBasis.reindex
      (finCongr (finrank_euclideanSpace (𝕜 := ℝ) (ι := n₂)))
    (partialSpotlightProj u r * A₂).toEuclideanLin x =
      ∑ j : Fin (Fintype.card n₂) with r ≤ j.1,
        if h : j.1 < Fintype.card m then
          (A₂.toEuclideanLin.singularValues j.1) • ⟪v j, x⟫ • u ⟨j.1, h⟩
        else 0 := by
  intro v
  have hv_apply (j : Fin (Fintype.card n₂)) : A₂.toEuclideanLin (v j) =
      if h : j.1 < Fintype.card m then
        (A₂.toEuclideanLin.singularValues j.1) • u ⟨j.1, h⟩ else 0 := by
    dsimp [v]; rw [OrthonormalBasis.reindex_apply]
    have hval :
        ((finCongr (finrank_euclideanSpace (𝕜 := ℝ) (ι := n₂))).symm j : ℕ) = j.1 := by
      simp
    simpa [hval] using toEuclideanLin_rightSingularBasis_eq_smul_basis hu
      ((finCongr (finrank_euclideanSpace (𝕜 := ℝ) (ι := n₂))).symm j)
  rw [toLpLin_mul_same, LinearMap.comp_apply]
  conv_lhs => rw [← v.sum_repr' x]
  rw [map_sum, map_sum]
  have hterm (j : Fin (Fintype.card n₂)) :
      (partialSpotlightProj u r).toEuclideanLin (A₂.toEuclideanLin (⟪v j, x⟫ • v j)) =
        if r ≤ j.1 then if h : j.1 < Fintype.card m then
          (A₂.toEuclideanLin.singularValues j.1) • ⟪v j, x⟫ • u ⟨j.1, h⟩ else 0 else 0 := by
    rw [map_smul, map_smul, hv_apply]
    by_cases hjm : j.1 < Fintype.card m
    · simp only [hjm, ↓reduceDIte, map_smul, partialSpotlightProj_toEuclideanLin_basis]
      by_cases hrj : r ≤ j.1
      · simp only [hrj, ↓reduceIte]; exact smul_comm _ _ _
      · simp [hrj]
    · simp [hjm]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- **Tail SVD residual expansion (matrix rank-one sum form)**:
`P_r^⊥ A₂ = ∑_{r ≤ j, j < card m} σ_j u_j v_jᵀ`. -/
theorem partialSpotlightProj_mul_eq_sum_vecMulVec (A₂ : Matrix m n₂ ℝ)
    {u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)}
    (hu : ∀ (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n₂))) (j : Fin (Fintype.card m)),
      (i : ℕ) = j → A₂.toEuclideanLin.singularValues i ≠ 0 →
        u j = A₂.toEuclideanLin.leftSingularVector i)
    (r : ℕ) :
    let v := A₂.toEuclideanLin.rightSingularBasis.reindex
      (finCongr (finrank_euclideanSpace (𝕜 := ℝ) (ι := n₂)))
    partialSpotlightProj u r * A₂ =
      ∑ j : Fin (Fintype.card n₂) with r ≤ j.1,
        if h : j.1 < Fintype.card m then
          (A₂.toEuclideanLin.singularValues j.1) •
            Matrix.vecMulVec (u ⟨j.1, h⟩).ofLp (v j).ofLp
        else 0 := by
  intro v
  apply toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
  rw [partialSpotlightProj_mul_toEuclideanLin_eq_sum_tail A₂ hu r x, map_sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · rw [map_smul, LinearMap.smul_apply, toEuclideanLin_vecMulVec]
  · simp

/-- If `A₂.rank ≤ r`, then `partialSpotlightProj u r * A₂ = 0`. -/
theorem partialSpotlightProj_mul_eq_zero_of_rank_le (A₂ : Matrix m n₂ ℝ)
    {u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)}
    (hu : ∀ (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n₂))) (j : Fin (Fintype.card m)),
      (i : ℕ) = j → A₂.toEuclideanLin.singularValues i ≠ 0 →
        u j = A₂.toEuclideanLin.leftSingularVector i)
    {r : ℕ} (hr : A₂.rank ≤ r) : partialSpotlightProj u r * A₂ = 0 := by
  rw [partialSpotlightProj_mul_eq_sum_vecMulVec A₂ hu r]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hle : Module.finrank ℝ (LinearMap.range A₂.toEuclideanLin) ≤ j.1 := by
    rw [← rank_eq_finrank_range_toEuclideanLin]; exact hr.trans (Finset.mem_filter.mp hj).2
  have hσ : A₂.toEuclideanLin.singularValues j.1 = 0 :=
    A₂.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range.mpr hle
  split_ifs with h
  · rw [hσ, zero_smul]
  · rfl

/-- At `r = A₂.rank`, `partialClutterProj u A₂.rank = clutterProj A₂`. -/
theorem partialClutterProj_eq_clutterProj_of_rank (A₂ : Matrix m n₂ ℝ)
    {u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)}
    (hu : ∀ (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n₂))) (j : Fin (Fintype.card m)),
      (i : ℕ) = j → A₂.toEuclideanLin.singularValues i ≠ 0 →
        u j = A₂.toEuclideanLin.leftSingularVector i) :
    partialClutterProj u A₂.rank = clutterProj A₂ := by
  rw [partialClutterProj_def, clutterProj_def, span_partial_eq_range_of_rank A₂ hu]

/-- At `r = A₂.rank`, `partialSpotlightProj u A₂.rank = spotlightProj A₂`. -/
theorem partialSpotlightProj_eq_spotlightProj_of_rank (A₂ : Matrix m n₂ ℝ)
    {u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)}
    (hu : ∀ (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n₂))) (j : Fin (Fintype.card m)),
      (i : ℕ) = j → A₂.toEuclideanLin.singularValues i ≠ 0 →
        u j = A₂.toEuclideanLin.leftSingularVector i) :
    partialSpotlightProj u A₂.rank = spotlightProj A₂ := by
  rw [partialSpotlightProj_def, spotlightProj_eq_one_sub_clutterProj,
    partialClutterProj_eq_clutterProj_of_rank A₂ hu]

/-- **Partially projected forward model**:
`P_r^⊥ b = (P_r^⊥ A₁) x₁ + (P_r^⊥ A₂) x₂ + P_r^⊥ ε`. -/
theorem partialSpotlight_forward_eq {n₁ : Type*} [Fintype n₁] [DecidableEq n₁]
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) (r : ℕ)
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    {x₁ : EuclideanSpace ℝ n₁} {x₂ : EuclideanSpace ℝ n₂} {b ε : EuclideanSpace ℝ m}
    (hb : b = A₁.toEuclideanLin x₁ + A₂.toEuclideanLin x₂ + ε) :
    (partialSpotlightProj u r).toEuclideanLin b =
      (partialSpotlightProj u r * A₁).toEuclideanLin x₁ +
        (partialSpotlightProj u r * A₂).toEuclideanLin x₂ +
        (partialSpotlightProj u r).toEuclideanLin ε := by
  rw [hb, map_add, map_add, toLpLin_mul_same, toLpLin_mul_same, LinearMap.comp_apply,
    LinearMap.comp_apply]

section FrobeniusExpansion
open scoped Matrix.Norms.Frobenius

/-- **Exact Frobenius expansion of projected clutter**:
`‖(P_r^⊥ A₂) C₂₂^{1/2}‖_F^2 = ∑_{j ≥ r} σ_j^2 ‖C₂₂^{1/2} v_j‖^2`. -/
theorem frobenius_norm_sq_partialSpotlightProj_mul_sqrt (A₂ : Matrix m n₂ ℝ)
    {u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)}
    (hu : ∀ (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n₂))) (j : Fin (Fintype.card m)),
      (i : ℕ) = j → A₂.toEuclideanLin.singularValues i ≠ 0 →
        u j = A₂.toEuclideanLin.leftSingularVector i)
    (r : ℕ) (C₂₂ : Matrix n₂ n₂ ℝ) :
    let v := A₂.toEuclideanLin.rightSingularBasis.reindex
      (finCongr (finrank_euclideanSpace (𝕜 := ℝ) (ι := n₂)))
    ‖(partialSpotlightProj u r * A₂) * CFC.sqrt C₂₂‖ ^ 2 =
      ∑ j : Fin (Fintype.card n₂) with r ≤ j.1,
        (A₂.toEuclideanLin.singularValues j.1) ^ 2 *
          ‖(CFC.sqrt C₂₂).toEuclideanLin (v j)‖ ^ 2 := by
  intro v
  have hsqrt_symm : (CFC.sqrt C₂₂)ᵀ = CFC.sqrt C₂₂ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C₂₂)).isHermitian.eq
  have hprod : (partialSpotlightProj u r * A₂) * CFC.sqrt C₂₂ =
      ∑ j : Fin (Fintype.card n₂) with r ≤ j.1, if h : j.1 < Fintype.card m then
        (A₂.toEuclideanLin.singularValues j.1) •
          Matrix.vecMulVec (u ⟨j.1, h⟩).ofLp ((CFC.sqrt C₂₂).toEuclideanLin (v j)).ofLp
      else 0 := by
    rw [partialSpotlightProj_mul_eq_sum_vecMulVec A₂ hu r, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rw [Matrix.smul_mul, Matrix.vecMulVec_mul]; congr 2
      rw [← Matrix.mulVec_transpose, hsqrt_symm]; rfl
    · simp
  have hinner_rank1 (a₁ a₂ : EuclideanSpace ℝ m) (b₁ b₂ : EuclideanSpace ℝ n₂) :
      ⟪Matrix.vecMulVec a₁.ofLp b₁.ofLp, Matrix.vecMulVec a₂.ofLp b₂.ofLp⟫ =
        ⟪a₁, a₂⟫ * ⟪b₁, b₂⟫ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Matrix.vecMulVec_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← real_inner_self_eq_norm_sq, hprod, sum_inner]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [inner_sum]
  by_cases hjm : j.1 < Fintype.card m
  · rw [Finset.sum_eq_single j]
    · simp only [hjm, ↓reduceDIte]
      rw [Matrix.frobenius_inner_smul_left, real_inner_comm, Matrix.frobenius_inner_smul_left,
        real_inner_comm, hinner_rank1, real_inner_self_eq_norm_sq,
        u.orthonormal.1 ⟨j.1, hjm⟩, one_pow, one_mul, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]; ring
    · intro k _ hkj
      simp only [hjm, ↓reduceDIte]
      split_ifs with hkm
      · have hne : (⟨j.1, hjm⟩ : Fin (Fintype.card m)) ≠ ⟨k.1, hkm⟩ := fun h ↦
          hkj (Fin.ext (congrArg Fin.val h).symm)
        rw [Matrix.frobenius_inner_smul_left, real_inner_comm,
          Matrix.frobenius_inner_smul_left, real_inner_comm, hinner_rank1,
          orthonormal_iff_ite.mp u.orthonormal]
        simp [hne]
      · simp
    · exact fun hnot ↦ absurd hj hnot
  · have hge : Module.finrank ℝ (EuclideanSpace ℝ m) ≤ j.1 := by
      rw [finrank_euclideanSpace]; exact not_lt.mp hjm
    simp [hjm, A₂.toEuclideanLin.singularValues_of_finrank_le_right hge]

end FrobeniusExpansion
end WithDecidableM
end CompleteSVD

end Papers.arxiv_2509_15512
