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

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.OrthogonalProjectionMinor
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.EuclideanLin

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Forward Model Projection onto the Spotlight

Formalization of the linear-algebraic clutter and spotlight orthogonal projectors, forward
spotlight elimination, and Pythagorean residual splitting from Section 1 and Section 3.2 of:

> D. Calvetti, N. Hyvönen, V. Kolehmainen, and E. Somersalo,
> *Spotlight inversion by orthogonal projections*,
> `arXiv:2509.15512` (`ProjectionPaperRevision.tex`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2509.15512»`.

- **Clutter and spotlight orthogonal projections**:
  - `clutterProj`, `clutterProj_def`, `spotlightProj`, `spotlightProj_def`,
    `spotlightProj_eq_one_sub_clutterProj`, `clutterProj_eq_one_sub_spotlightProj`:
    canonical matrix representations of the orthogonal projectors
    $P : \mathbb{R}^m \to \mathcal{R}(A_2)$ and
    $P^\perp : \mathbb{R}^m \to \mathcal{R}(A_2)^\perp$.
  - `toEuclideanLin_clutterProj`, `toEuclideanLin_spotlightProj`,
    `clutterProj_mulVec`, `spotlightProj_mulVec`,
    `isHermitian_clutterProj`, `isHermitian_spotlightProj`,
    `isIdempotentElem_clutterProj`, `isIdempotentElem_spotlightProj`,
    `clutterProj_mul_spotlightProj`, `spotlightProj_mul_clutterProj`,
    `clutterProj_mul`, `spotlightProj_mul`,
    `clutterProj_toEuclideanLin_apply`, `spotlightProj_toEuclideanLin_apply`.
  - `clutterProj_eq_mul_pinv`, `spotlightProj_eq_one_sub_mul_pinv`,
    `clutterProj_eq_of_mulVec_injective`, `spotlightProj_eq_of_mulVec_injective`:
    general Moore–Penrose formulas and full-column-rank Gram-inverse formulas
    $P = A_2 (A_2^* A_2)^{-1} A_2^*$ and $P^\perp = I - A_2 (A_2^* A_2)^{-1} A_2^*$.
  - `orthogonal_range_toEuclideanLin`, `range_toEuclideanLin_spotlightProj`,
    `ker_toEuclideanLin_spotlightProj`, `le_finrank_orthogonal_range_toEuclideanLin`,
    `nontrivial_orthogonal_range_toEuclideanLin_of_card_lt`,
    `nontrivial_ker_conjTranspose_of_card_lt`:
    duality $\mathcal{R}(A_2)^\perp = \mathcal{N}(A_2^*)$ and nontriviality of the spotlight
    subspace whenever $m > n_2$.
- **Projected forward model and Pythagorean residual factorization**:
  - `fromCols_toEuclideanLin_sumEquivProd_symm`, `fromCols_toEuclideanLin_apply`,
    `spotlight_forward_eq`, `spotlight_forward_fromCols_eq`:
    elimination of nuisance parameters $b' = A_1' x_1 + \varepsilon'$.
  - `norm_sub_toEuclideanLin_sq_eq`, `norm_sub_fromCols_toEuclideanLin_sq_eq`:
    orthogonal residual norm factorization
    $\|b - A_1 x_1 - A_2 x_2\|^2 = \|b' - A_1' x_1\|^2 + \|b'' - A_2 x_2 - A_1'' x_1\|^2$.

## Source correspondence

- `ProjectionPaperRevision.tex`:
  - Section 1, lines 132–189 (`\label{original}`, `\label{projected}`):
    `clutterProj`, `spotlightProj`, `orthogonal_range_toEuclideanLin`,
    `nontrivial_ker_conjTranspose_of_card_lt`, `spotlight_forward_eq`,
    `spotlight_forward_fromCols_eq`.
  - Section 3.2, lines 408–414 (`\label{likelihood factor}`):
    `norm_sub_toEuclideanLin_sq_eq`, `norm_sub_fromCols_toEuclideanLin_sq_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2509_15512

open Matrix
open scoped Matrix ComplexOrder InnerProductSpace

section Projectors

variable {𝕜 m n₂ : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n₂] [DecidableEq n₂]

/-- The orthogonal projection matrix onto the range of the nuisance block `A₂`,
representing the clutter projector `P` onto `\mathrm{range}(A_2)`. -/
noncomputable def clutterProj (A₂ : Matrix m n₂ 𝕜) : Matrix m m 𝕜 :=
  (LinearMap.range A₂.toEuclideanLin).starProjectionMatrix

/-- Definitional formula for `clutterProj`. -/
theorem clutterProj_def (A₂ : Matrix m n₂ 𝕜) :
    clutterProj A₂ = (LinearMap.range A₂.toEuclideanLin).starProjectionMatrix := rfl

/-- The orthogonal projection matrix onto the orthogonal complement of the range of `A₂`,
representing the spotlight projector `P^\perp` onto `\mathrm{range}(A_2)^\perp`. -/
noncomputable def spotlightProj (A₂ : Matrix m n₂ 𝕜) : Matrix m m 𝕜 :=
  (LinearMap.range A₂.toEuclideanLin)ᗮ.starProjectionMatrix

/-- Definitional formula for `spotlightProj`. -/
theorem spotlightProj_def (A₂ : Matrix m n₂ 𝕜) :
    spotlightProj A₂ = (LinearMap.range A₂.toEuclideanLin)ᗮ.starProjectionMatrix := rfl

/-- The spotlight projector equals `1 - clutterProj A₂`. -/
theorem spotlightProj_eq_one_sub_clutterProj (A₂ : Matrix m n₂ 𝕜) :
    spotlightProj A₂ = 1 - clutterProj A₂ := by
  rw [spotlightProj_def, clutterProj_def, Submodule.starProjectionMatrix_orthogonal]

/-- The clutter projector equals `1 - spotlightProj A₂`. -/
theorem clutterProj_eq_one_sub_spotlightProj (A₂ : Matrix m n₂ 𝕜) :
    clutterProj A₂ = 1 - spotlightProj A₂ := by
  rw [spotlightProj_eq_one_sub_clutterProj, sub_sub_cancel]

/-- Applying `Matrix.toEuclideanLin` to `clutterProj A₂` gives the orthogonal projection onto the
range of `A₂.toEuclideanLin`. -/
@[simp, grind =]
theorem toEuclideanLin_clutterProj (A₂ : Matrix m n₂ 𝕜) :
    (clutterProj A₂).toEuclideanLin =
      (LinearMap.range A₂.toEuclideanLin).starProjection.toLinearMap := by
  rw [clutterProj_def, Submodule.toEuclideanLin_starProjectionMatrix]

/-- Applying `Matrix.toEuclideanLin` to `spotlightProj A₂` gives the orthogonal projection onto the
orthogonal complement of the range of `A₂.toEuclideanLin`. -/
@[simp, grind =]
theorem toEuclideanLin_spotlightProj (A₂ : Matrix m n₂ 𝕜) :
    (spotlightProj A₂).toEuclideanLin =
      (LinearMap.range A₂.toEuclideanLin)ᗮ.starProjection.toLinearMap := by
  rw [spotlightProj_def, Submodule.toEuclideanLin_starProjectionMatrix]

/-- Action of `clutterProj A₂` on coordinate vectors via `Matrix.mulVec`. -/
@[simp, grind =]
theorem clutterProj_mulVec (A₂ : Matrix m n₂ 𝕜) (v : m → 𝕜) :
    clutterProj A₂ *ᵥ v =
      ((LinearMap.range A₂.toEuclideanLin).starProjection (WithLp.toLp 2 v)).ofLp := by
  rw [clutterProj_def, Submodule.starProjectionMatrix_mulVec]

/-- Action of `spotlightProj A₂` on coordinate vectors via `Matrix.mulVec`. -/
@[simp, grind =]
theorem spotlightProj_mulVec (A₂ : Matrix m n₂ 𝕜) (v : m → 𝕜) :
    spotlightProj A₂ *ᵥ v =
      ((LinearMap.range A₂.toEuclideanLin)ᗮ.starProjection (WithLp.toLp 2 v)).ofLp := by
  rw [spotlightProj_def, Submodule.starProjectionMatrix_mulVec]

/-- The clutter projection matrix `clutterProj A₂` is Hermitian. -/
theorem isHermitian_clutterProj (A₂ : Matrix m n₂ 𝕜) : (clutterProj A₂).IsHermitian := by
  rw [clutterProj_def]
  exact Submodule.isHermitian_starProjectionMatrix _

/-- The spotlight projection matrix `spotlightProj A₂` is Hermitian. -/
theorem isHermitian_spotlightProj (A₂ : Matrix m n₂ 𝕜) : (spotlightProj A₂).IsHermitian := by
  rw [spotlightProj_def]
  exact Submodule.isHermitian_starProjectionMatrix _

/-- The clutter projection matrix `clutterProj A₂` is idempotent. -/
theorem isIdempotentElem_clutterProj (A₂ : Matrix m n₂ 𝕜) :
    IsIdempotentElem (clutterProj A₂) := by
  rw [clutterProj_def]
  exact Submodule.isIdempotentElem_starProjectionMatrix _

/-- The spotlight projection matrix `spotlightProj A₂` is idempotent. -/
theorem isIdempotentElem_spotlightProj (A₂ : Matrix m n₂ 𝕜) :
    IsIdempotentElem (spotlightProj A₂) := by
  rw [spotlightProj_def]
  exact Submodule.isIdempotentElem_starProjectionMatrix _

/-- The clutter and spotlight projectors annihilate each other: `P * P^\perp = 0`. -/
@[simp]
theorem clutterProj_mul_spotlightProj (A₂ : Matrix m n₂ 𝕜) :
    clutterProj A₂ * spotlightProj A₂ = 0 := by
  rw [spotlightProj_eq_one_sub_clutterProj, Matrix.mul_sub, Matrix.mul_one,
    (isIdempotentElem_clutterProj A₂).eq, sub_self]

/-- The spotlight and clutter projectors annihilate each other: `P^\perp * P = 0`. -/
@[simp]
theorem spotlightProj_mul_clutterProj (A₂ : Matrix m n₂ 𝕜) :
    spotlightProj A₂ * clutterProj A₂ = 0 := by
  rw [spotlightProj_eq_one_sub_clutterProj, Matrix.sub_mul, Matrix.one_mul,
    (isIdempotentElem_clutterProj A₂).eq, sub_self]

/-- The clutter projector fixes `A₂` on the left: `P * A₂ = A₂`. -/
@[simp, grind =]
theorem clutterProj_mul (A₂ : Matrix m n₂ 𝕜) : clutterProj A₂ * A₂ = A₂ := by
  apply toEuclideanLin.injective
  ext x
  have hmem : A₂.toEuclideanLin x ∈ LinearMap.range A₂.toEuclideanLin :=
    LinearMap.mem_range_self _ _
  simp [toLpLin_mul_same, Submodule.starProjection_eq_self_iff.mpr hmem]

/-- The spotlight projector annihilates the nuisance block `A₂`: `P^\perp * A₂ = 0`. -/
@[simp, grind =]
theorem spotlightProj_mul (A₂ : Matrix m n₂ 𝕜) : spotlightProj A₂ * A₂ = 0 := by
  rw [spotlightProj_eq_one_sub_clutterProj, Matrix.sub_mul, Matrix.one_mul, clutterProj_mul,
    sub_self]

/-- Pointwise action of `clutterProj A₂` on `A₂.toEuclideanLin y`. -/
theorem clutterProj_toEuclideanLin_apply (A₂ : Matrix m n₂ 𝕜) (y : EuclideanSpace 𝕜 n₂) :
    (clutterProj A₂).toEuclideanLin (A₂.toEuclideanLin y) = A₂.toEuclideanLin y := by
  rw [← LinearMap.comp_apply, ← toLpLin_mul_same, clutterProj_mul]

/-- Pointwise annihilation of `A₂.toEuclideanLin y` by `spotlightProj A₂`. -/
theorem spotlightProj_toEuclideanLin_apply (A₂ : Matrix m n₂ 𝕜) (y : EuclideanSpace 𝕜 n₂) :
    (spotlightProj A₂).toEuclideanLin (A₂.toEuclideanLin y) = 0 := by
  rw [← LinearMap.comp_apply, ← toLpLin_mul_same, spotlightProj_mul, map_zero, LinearMap.zero_apply]

/-- For an arbitrary rectangular matrix `A₂`, the clutter projector equals `A₂ * A₂.pinv`. -/
theorem clutterProj_eq_mul_pinv (A₂ : Matrix m n₂ 𝕜) :
    clutterProj A₂ = A₂ * A₂.pinv := by
  apply toEuclideanLin.injective
  have hsymm : (A₂ * A₂.pinv).toEuclideanLin.IsSymmetricProjection := by
    refine ⟨?_, isSymmetric_toEuclideanLin_iff.mpr (isHermitian_mul_pinv A₂)⟩
    rw [isIdempotentElem_iff]
    change (A₂ * A₂.pinv).toEuclideanLin ∘ₗ (A₂ * A₂.pinv).toEuclideanLin = _
    rw [← toLpLin_mul_same]
    exact congrArg toEuclideanLin
      (isReflexiveInverse_pinv A₂).isInnerInverse.isIdempotentElem_mul_left
  have hrange :
      LinearMap.range (A₂ * A₂.pinv).toEuclideanLin = LinearMap.range A₂.toEuclideanLin := by
    apply le_antisymm
    · rw [toLpLin_mul_same]
      exact LinearMap.range_comp_le_range _ _
    · rintro _ ⟨y, rfl⟩
      refine ⟨A₂.toEuclideanLin y, ?_⟩
      have hmul : (A₂ * A₂.pinv) * A₂ = A₂ := mul_pinv_mul_self A₂
      have hlin := congrArg toEuclideanLin hmul
      rw [toLpLin_mul_same] at hlin
      exact LinearMap.congr_fun hlin y
  obtain ⟨_, hp⟩ := LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hsymm
  rw [toEuclideanLin_clutterProj, hp]
  refine congrArg ContinuousLinearMap.toLinearMap
    (ContinuousLinearMap.IsStarProjection.ext
      isStarProjection_starProjection isStarProjection_starProjection ?_).symm
  rw [Submodule.range_starProjection, Submodule.range_starProjection, hrange]

/-- For an arbitrary rectangular matrix `A₂`, the spotlight projector equals `1 - A₂ * A₂.pinv`. -/
theorem spotlightProj_eq_one_sub_mul_pinv (A₂ : Matrix m n₂ 𝕜) :
    spotlightProj A₂ = 1 - A₂ * A₂.pinv := by
  rw [spotlightProj_eq_one_sub_clutterProj, clutterProj_eq_mul_pinv]

/-- If `A₂` has full column rank (`Function.Injective A₂.mulVec`), the clutter projector has
the normal-equation formula `A₂ * (A₂ᴴ * A₂)⁻¹ * A₂ᴴ`. -/
theorem clutterProj_eq_of_mulVec_injective {A₂ : Matrix m n₂ 𝕜}
    (hA₂ : Function.Injective A₂.mulVec) :
    clutterProj A₂ = A₂ * (A₂ᴴ * A₂)⁻¹ * A₂ᴴ := by
  rw [clutterProj_eq_mul_pinv, pinv_eq_of_mulVec_injective hA₂, Matrix.mul_assoc]

/-- If `A₂` has full column rank (`Function.Injective A₂.mulVec`), the spotlight projector has
the formula `1 - A₂ * (A₂ᴴ * A₂)⁻¹ * A₂ᴴ`. -/
theorem spotlightProj_eq_of_mulVec_injective {A₂ : Matrix m n₂ 𝕜}
    (hA₂ : Function.Injective A₂.mulVec) :
    spotlightProj A₂ = 1 - A₂ * (A₂ᴴ * A₂)⁻¹ * A₂ᴴ := by
  rw [spotlightProj_eq_one_sub_clutterProj, clutterProj_eq_of_mulVec_injective hA₂]

/-- Orthogonal complement duality `\mathrm{range}(A_2)^\perp = \ker(A_2^*)`. -/
theorem orthogonal_range_toEuclideanLin (A₂ : Matrix m n₂ 𝕜) :
    (LinearMap.range A₂.toEuclideanLin)ᗮ = LinearMap.ker A₂ᴴ.toEuclideanLin := by
  rw [LinearMap.orthogonal_range, toEuclideanLin_conjTranspose_eq_adjoint]

/-- The range of `(spotlightProj A₂).toEuclideanLin` is `\mathrm{range}(A_2)^\perp`. -/
theorem range_toEuclideanLin_spotlightProj (A₂ : Matrix m n₂ 𝕜) :
    LinearMap.range (spotlightProj A₂).toEuclideanLin = (LinearMap.range A₂.toEuclideanLin)ᗮ := by
  rw [toEuclideanLin_spotlightProj]
  exact Submodule.range_starProjection _

/-- The kernel of `(spotlightProj A₂).toEuclideanLin` is `\mathrm{range}(A_2)`. -/
theorem ker_toEuclideanLin_spotlightProj (A₂ : Matrix m n₂ 𝕜) :
    LinearMap.ker (spotlightProj A₂).toEuclideanLin = LinearMap.range A₂.toEuclideanLin := by
  rw [toEuclideanLin_spotlightProj]
  have hker := Submodule.ker_starProjection (LinearMap.range A₂.toEuclideanLin)ᗮ
  rw [Submodule.orthogonal_orthogonal] at hker
  exact hker

omit [DecidableEq m] in
/-- Dimension lower bound `card m - card n₂ ≤ finrank 𝕜 (range A₂.toEuclideanLin)ᗮ`. -/
theorem le_finrank_orthogonal_range_toEuclideanLin (A₂ : Matrix m n₂ 𝕜) :
    Fintype.card m - Fintype.card n₂ ≤
      Module.finrank 𝕜 (LinearMap.range A₂.toEuclideanLin)ᗮ := by
  classical
  have hsum := (LinearMap.range A₂.toEuclideanLin).finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace] at hsum
  have hle : Module.finrank 𝕜 (LinearMap.range A₂.toEuclideanLin) ≤ Fintype.card n₂ := by
    rw [← rank_eq_finrank_range_toEuclideanLin]
    exact A₂.rank_le_card_width
  omega

omit [DecidableEq m] in
/-- Whenever `Fintype.card n₂ < Fintype.card m`, the orthogonal complement
`\mathrm{range}(A_2)^\perp` is nontrivial. -/
theorem nontrivial_orthogonal_range_toEuclideanLin_of_card_lt (A₂ : Matrix m n₂ 𝕜)
    (hcard : Fintype.card n₂ < Fintype.card m) :
    Nontrivial (LinearMap.range A₂.toEuclideanLin)ᗮ := by
  have hle := le_finrank_orthogonal_range_toEuclideanLin A₂
  exact Module.nontrivial_of_finrank_pos (R := 𝕜) (by omega)

omit [DecidableEq n₂] in
/-- Whenever `Fintype.card n₂ < Fintype.card m`, the nullspace `\ker(A_2^*)` is nontrivial. -/
theorem nontrivial_ker_conjTranspose_of_card_lt (A₂ : Matrix m n₂ 𝕜)
    (hcard : Fintype.card n₂ < Fintype.card m) :
    Nontrivial (LinearMap.ker A₂ᴴ.toEuclideanLin) := by
  classical
  rw [← orthogonal_range_toEuclideanLin]
  exact nontrivial_orthogonal_range_toEuclideanLin_of_card_lt A₂ hcard

end Projectors

section ForwardAndFactorization

variable {𝕜 m n₁ n₂ : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]

omit [Fintype m] [DecidableEq m] in
/-- Action of a column-partitioned matrix `fromCols A₁ A₂` on the pair `(x₁, x₂)` via
`EuclideanSpace.sumEquivProd`. -/
theorem fromCols_toEuclideanLin_sumEquivProd_symm (A₁ : Matrix m n₁ 𝕜) (A₂ : Matrix m n₂ 𝕜)
    (x₁ : EuclideanSpace 𝕜 n₁) (x₂ : EuclideanSpace 𝕜 n₂) :
    (fromCols A₁ A₂).toEuclideanLin (EuclideanSpace.sumEquivProd.symm (x₁, x₂)) =
      A₁.toEuclideanLin x₁ + A₂.toEuclideanLin x₂ := by
  ext i
  have hmul : fromCols A₁ A₂ *ᵥ Sum.elim x₁.ofLp x₂.ofLp = A₁ *ᵥ x₁.ofLp + A₂ *ᵥ x₂.ofLp :=
    fromCols_mulVec_sumElim A₁ A₂ x₁.ofLp x₂.ofLp
  have hof : (EuclideanSpace.sumEquivProd.symm (x₁, x₂)).ofLp = Sum.elim x₁.ofLp x₂.ofLp := rfl
  simpa only [toLpLin_apply, WithLp.ofLp_toLp, hof, PiLp.add_apply, WithLp.ofLp_add,
    Pi.add_apply] using congrFun hmul i

omit [Fintype m] [DecidableEq m] in
/-- Blockwise expansion `(fromCols A₁ A₂).toEuclideanLin x = A₁.toEuclideanLin x₁ +
A₂.toEuclideanLin x₂`, where `(x₁, x₂) = EuclideanSpace.sumEquivProd x`. -/
theorem fromCols_toEuclideanLin_apply (A₁ : Matrix m n₁ 𝕜) (A₂ : Matrix m n₂ 𝕜)
    (x : EuclideanSpace 𝕜 (n₁ ⊕ n₂)) :
    (fromCols A₁ A₂).toEuclideanLin x =
      A₁.toEuclideanLin (EuclideanSpace.sumEquivProd x).1 +
        A₂.toEuclideanLin (EuclideanSpace.sumEquivProd x).2 := by
  have hx := fromCols_toEuclideanLin_sumEquivProd_symm A₁ A₂
    (EuclideanSpace.sumEquivProd x).1 (EuclideanSpace.sumEquivProd x).2
  rwa [Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply] at hx

/-- **Forward spotlight reduction** for a noisy partitioned linear model
`b = A₁ x₁ + A₂ x₂ + ε`: applying `spotlightProj A₂` annihilates the nuisance term `A₂ x₂`
and yields `b' = (spotlightProj A₂ * A₁) x₁ + ε'`. -/
theorem spotlight_forward_eq (A₁ : Matrix m n₁ 𝕜) (A₂ : Matrix m n₂ 𝕜)
    {x₁ : EuclideanSpace 𝕜 n₁} {x₂ : EuclideanSpace 𝕜 n₂}
    {b ε : EuclideanSpace 𝕜 m}
    (hb : b = A₁.toEuclideanLin x₁ + A₂.toEuclideanLin x₂ + ε) :
    (spotlightProj A₂).toEuclideanLin b =
      (spotlightProj A₂ * A₁).toEuclideanLin x₁ + (spotlightProj A₂).toEuclideanLin ε := by
  rw [hb, map_add, map_add, spotlightProj_toEuclideanLin_apply, add_zero, toLpLin_mul_same,
    LinearMap.comp_apply]

/-- **Forward spotlight reduction** for `A = fromCols A₁ A₂` with `b = A x + ε`. -/
theorem spotlight_forward_fromCols_eq (A₁ : Matrix m n₁ 𝕜) (A₂ : Matrix m n₂ 𝕜)
    {x : EuclideanSpace 𝕜 (n₁ ⊕ n₂)} {b ε : EuclideanSpace 𝕜 m}
    (hb : b = (fromCols A₁ A₂).toEuclideanLin x + ε) :
    (spotlightProj A₂).toEuclideanLin b =
      (spotlightProj A₂ * A₁).toEuclideanLin (EuclideanSpace.sumEquivProd x).1 +
        (spotlightProj A₂).toEuclideanLin ε := by
  rw [fromCols_toEuclideanLin_apply] at hb
  exact spotlight_forward_eq A₁ A₂ hb

/-- **Pythagorean residual norm factorization** relative to `\mathrm{range}(A_2)^\perp` and
`\mathrm{range}(A_2)`:
`‖b - A₁ x₁ - A₂ x₂‖² = ‖b' - A₁' x₁‖² + ‖b'' - A₂ x₂ - A₁'' x₁‖²`,
where `b' = P^\perp b`, `A₁' = P^\perp A₁`, `b'' = P b`, `A₁'' = P A₁`. -/
theorem norm_sub_toEuclideanLin_sq_eq (A₁ : Matrix m n₁ 𝕜) (A₂ : Matrix m n₂ 𝕜)
    (b : EuclideanSpace 𝕜 m) (x₁ : EuclideanSpace 𝕜 n₁) (x₂ : EuclideanSpace 𝕜 n₂) :
    ‖b - A₁.toEuclideanLin x₁ - A₂.toEuclideanLin x₂‖ ^ 2 =
      ‖(spotlightProj A₂).toEuclideanLin b - (spotlightProj A₂ * A₁).toEuclideanLin x₁‖ ^ 2 +
        ‖(clutterProj A₂).toEuclideanLin b - A₂.toEuclideanLin x₂ -
          (clutterProj A₂ * A₁).toEuclideanLin x₁‖ ^ 2 := by
  set R₂ := LinearMap.range A₂.toEuclideanLin
  set r := b - A₁.toEuclideanLin x₁ - A₂.toEuclideanLin x₂
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection r R₂
  have hr1 : R₂ᗮ.starProjection r =
      (spotlightProj A₂).toEuclideanLin b - (spotlightProj A₂ * A₁).toEuclideanLin x₁ := by
    have hspot1 : (spotlightProj A₂).toEuclideanLin b = R₂ᗮ.starProjection b := by
      simp [R₂]
    have hspot2 : (spotlightProj A₂ * A₁).toEuclideanLin x₁ =
        R₂ᗮ.starProjection (A₁.toEuclideanLin x₁) := by
      rw [toLpLin_mul_same, LinearMap.comp_apply]
      simp [R₂]
    have hspot3 : R₂ᗮ.starProjection (A₂.toEuclideanLin x₂) = 0 := by
      simpa [R₂] using spotlightProj_toEuclideanLin_apply A₂ x₂
    rw [hspot1, hspot2]
    dsimp only [r]
    rw [map_sub, map_sub, hspot3, sub_zero]
  have hr2 : R₂.starProjection r =
      (clutterProj A₂).toEuclideanLin b - A₂.toEuclideanLin x₂ -
        (clutterProj A₂ * A₁).toEuclideanLin x₁ := by
    have hclut1 : (clutterProj A₂).toEuclideanLin b = R₂.starProjection b := by
      simp [R₂]
    have hclut2 : (clutterProj A₂ * A₁).toEuclideanLin x₁ =
        R₂.starProjection (A₁.toEuclideanLin x₁) := by
      rw [toLpLin_mul_same, LinearMap.comp_apply]
      simp [R₂]
    have hclut3 : R₂.starProjection (A₂.toEuclideanLin x₂) = A₂.toEuclideanLin x₂ := by
      simpa [R₂] using clutterProj_toEuclideanLin_apply A₂ x₂
    rw [hclut1, hclut2]
    dsimp only [r]
    rw [map_sub, map_sub, hclut3]
    abel
  rw [hpyth, add_comm, hr1, hr2]

/-- **Pythagorean residual norm factorization** for `A = fromCols A₁ A₂`. -/
theorem norm_sub_fromCols_toEuclideanLin_sq_eq (A₁ : Matrix m n₁ 𝕜) (A₂ : Matrix m n₂ 𝕜)
    (b : EuclideanSpace 𝕜 m) (x : EuclideanSpace 𝕜 (n₁ ⊕ n₂)) :
    ‖b - (fromCols A₁ A₂).toEuclideanLin x‖ ^ 2 =
      ‖(spotlightProj A₂).toEuclideanLin b -
          (spotlightProj A₂ * A₁).toEuclideanLin (EuclideanSpace.sumEquivProd x).1‖ ^ 2 +
        ‖(clutterProj A₂).toEuclideanLin b -
          A₂.toEuclideanLin (EuclideanSpace.sumEquivProd x).2 -
          (clutterProj A₂ * A₁).toEuclideanLin (EuclideanSpace.sumEquivProd x).1‖ ^ 2 := by
  rw [fromCols_toEuclideanLin_apply, ← sub_sub]
  exact norm_sub_toEuclideanLin_sq_eq A₁ A₂ b _ _

end ForwardAndFactorization

end Papers.arxiv_2509_15512
