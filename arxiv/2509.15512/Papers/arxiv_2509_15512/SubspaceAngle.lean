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

public import Papers.arxiv_2509_15512.ForwardSpotlight
public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Subspace Cosine Angle and Spotlight Signal-Power Bounds

Formalization of the subspace cosine angle, orthogonal projection norm estimates, ideal
orthogonal preservation of the region-of-interest block, and columnwise Frobenius signal-power
lower bound from Section 3.4 of:

> D. Calvetti, N. Hyvönen, V. Kolehmainen, and E. Somersalo,
> *Spotlight inversion by orthogonal projections*,
> `arXiv:2509.15512` (`ProjectionPaperRevision.tex`, lines 605–664).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2509.15512»`.

- **Subspace cosine angle and projection estimates**: `subspaceCosAngle`,
  `subspaceCosAngle_def`, `subspaceCosAngle_comm`, `subspaceCosAngle_nonneg`,
  `subspaceCosAngle_le_one`, `subspaceCosAngle_bot_left`, `subspaceCosAngle_bot_right`,
  `abs_inner_le_subspaceCosAngle_mul`, `subspaceCosAngle_eq_zero_iff`,
  `norm_starProjection_le_subspaceCosAngle_mul`, `norm_starProjection_le_sqrt_one_sub_sq`,
  `sq_mul_norm_sq_le_norm_starProjection_orthogonal_sq`,
  `subspaceCosAngle_eq_norm_cosThetaMap`, `subspaceCosAngle_eq_principalCosines_zero`.
- **Orthogonal preservation and Frobenius signal-power lower bound**:
  `spotlightProj_mul_eq_self_iff_isOrtho`, `spotlightProj_mul_eq_self_of_isOrtho`,
  `sq_mul_frobenius_norm_sq_le_spotlightProj_mul`.

## Source correspondence

- `ProjectionPaperRevision.tex` (Section 3.4):
  - Lines 607–608: `spotlightProj_mul_eq_self_iff_isOrtho`,
    `spotlightProj_mul_eq_self_of_isOrtho`.
  - Lines 631–652: `subspaceCosAngle`, `norm_starProjection_le_subspaceCosAngle_mul`,
    `norm_starProjection_le_sqrt_one_sub_sq`,
    `sq_mul_norm_sq_le_norm_starProjection_orthogonal_sq`.
  - Lines 656–664: `sq_mul_frobenius_norm_sq_le_spotlightProj_mul`.
-/

@[expose] public section

namespace Papers.arxiv_2509_15512

open Matrix
open scoped Matrix InnerProductSpace RealInnerProductSpace

section SubspaceCosAngle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The largest cosine of the angle between two subspaces `U` and `V` of a real inner product
space: `sSup { r : ℝ | ∃ u ∈ U, ∃ v ∈ V, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ r = |⟪u, v⟫_ℝ| }`. -/
noncomputable def subspaceCosAngle (U V : Submodule ℝ E) : ℝ :=
  sSup { r : ℝ | ∃ u ∈ U, ∃ v ∈ V, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ r = |⟪u, v⟫_ℝ| }

/-- Definitional formula for `subspaceCosAngle`. -/
theorem subspaceCosAngle_def (U V : Submodule ℝ E) :
    subspaceCosAngle U V =
      sSup { r : ℝ | ∃ u ∈ U, ∃ v ∈ V, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ r = |⟪u, v⟫_ℝ| } := rfl

private lemma bddAbove_subspaceCosAngle_set (U V : Submodule ℝ E) :
    BddAbove { r : ℝ | ∃ u ∈ U, ∃ v ∈ V, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ r = |⟪u, v⟫_ℝ| } := by
  refine ⟨1, ?_⟩
  rintro r ⟨u, _, v, _, hu, hv, rfl⟩
  exact (abs_real_inner_le_norm u v).trans_eq (by rw [hu, hv, mul_one])

/-- The subspace cosine angle is symmetric in `U` and `V`. -/
theorem subspaceCosAngle_comm (U V : Submodule ℝ E) :
    subspaceCosAngle U V = subspaceCosAngle V U := by
  rw [subspaceCosAngle_def, subspaceCosAngle_def]; congr 1; ext r
  exact ⟨fun ⟨u, hu, v, hv, hnu, hnv, h⟩ ↦
      ⟨v, hv, u, hu, hnv, hnu, h.trans (by rw [real_inner_comm])⟩,
    fun ⟨v, hv, u, hu, hnv, hnu, h⟩ ↦
      ⟨u, hu, v, hv, hnu, hnv, h.trans (by rw [real_inner_comm])⟩⟩

/-- The subspace cosine angle is nonnegative. -/
theorem subspaceCosAngle_nonneg (U V : Submodule ℝ E) : 0 ≤ subspaceCosAngle U V :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, h⟩ ↦ h ▸ abs_nonneg _

/-- The subspace cosine angle is at most `1`. -/
theorem subspaceCosAngle_le_one (U V : Submodule ℝ E) : subspaceCosAngle U V ≤ 1 := by
  rw [subspaceCosAngle_def]
  refine Real.sSup_le ?_ zero_le_one
  rintro r ⟨u, _, v, _, hu, hv, rfl⟩
  exact (abs_real_inner_le_norm u v).trans_eq (by rw [hu, hv, mul_one])

@[simp, grind =]
theorem subspaceCosAngle_bot_left (V : Submodule ℝ E) :
    subspaceCosAngle (⊥ : Submodule ℝ E) V = 0 := by
  rw [subspaceCosAngle_def]
  have hempty :
      { r : ℝ | ∃ u ∈ (⊥ : Submodule ℝ E), ∃ v ∈ V,
        ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ r = |⟪u, v⟫_ℝ| } = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨u, hu, _, _, hnu, _, _⟩
    rw [(Submodule.mem_bot ℝ).mp hu, norm_zero] at hnu
    exact zero_ne_one hnu
  rw [hempty, Real.sSup_empty]

@[simp, grind =]
theorem subspaceCosAngle_bot_right (U : Submodule ℝ E) :
    subspaceCosAngle U (⊥ : Submodule ℝ E) = 0 := by
  rw [subspaceCosAngle_comm, subspaceCosAngle_bot_left]

/-- Inner-product bound in terms of `subspaceCosAngle`: for all `u ∈ U` and `v ∈ V`,
`|⟪u, v⟫_ℝ| ≤ subspaceCosAngle U V * ‖u‖ * ‖v‖`. -/
theorem abs_inner_le_subspaceCosAngle_mul {U V : Submodule ℝ E} {u v : E}
    (hu : u ∈ U) (hv : v ∈ V) : |⟪u, v⟫_ℝ| ≤ subspaceCosAngle U V * ‖u‖ * ‖v‖ := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  by_cases hv0 : v = 0
  · subst hv0; simp
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hle : |⟪‖u‖⁻¹ • u, ‖v‖⁻¹ • v⟫_ℝ| ≤ subspaceCosAngle U V :=
    le_csSup (bddAbove_subspaceCosAngle_set U V)
      ⟨‖u‖⁻¹ • u, U.smul_mem _ hu, ‖v‖⁻¹ • v, V.smul_mem _ hv,
        by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnu.ne'],
        by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnv.ne'], rfl⟩
  rw [inner_smul_left, inner_smul_right, conj_trivial, abs_mul, abs_mul, abs_inv, abs_inv,
    abs_norm, abs_norm, ← mul_assoc] at hle
  have hprod : 0 < ‖u‖ * ‖v‖ := mul_pos hnu hnv
  have hmul := mul_le_mul_of_nonneg_left hle hprod.le
  rw [← mul_assoc, ← mul_assoc, mul_comm ‖u‖ ‖v‖, mul_assoc ‖v‖, mul_inv_cancel₀ hnu.ne',
    mul_one, mul_inv_cancel₀ hnv.ne', one_mul] at hmul; linarith

/-- The subspace cosine angle vanishes if and only if `U` and `V` are orthogonal. -/
@[simp, grind =]
theorem subspaceCosAngle_eq_zero_iff (U V : Submodule ℝ E) :
    subspaceCosAngle U V = 0 ↔ U ⟂ V := by
  rw [Submodule.isOrtho_iff_inner_eq]
  refine ⟨fun h u hu v hv ↦ ?_, fun h ↦ le_antisymm ?_ (subspaceCosAngle_nonneg U V)⟩
  · have habs := abs_inner_le_subspaceCosAngle_mul hu hv
    rw [h, zero_mul, zero_mul] at habs; exact abs_nonpos_iff.mp habs
  · rw [subspaceCosAngle_def]
    refine Real.sSup_le ?_ le_rfl
    rintro r ⟨u, hu, v, hv, _, _, rfl⟩; rw [h u hu v hv, abs_zero]

/-- Orthogonal projection contraction onto `V`: every `u ∈ U` satisfies
`‖V.starProjection u‖ ≤ subspaceCosAngle U V * ‖u‖`. -/
theorem norm_starProjection_le_subspaceCosAngle_mul (U V : Submodule ℝ E)
    [V.HasOrthogonalProjection] {u : E} (hu : u ∈ U) :
    ‖V.starProjection u‖ ≤ subspaceCosAngle U V * ‖u‖ := by
  set w := V.starProjection u
  have hw : w ∈ V := V.starProjection_apply_mem u
  have hinner : ⟪u, w⟫_ℝ = ‖w‖ * ‖w‖ := by
    calc ⟪u, w⟫_ℝ = ⟪u, V.starProjection w⟫_ℝ := by
          rw [Submodule.starProjection_eq_self_iff.mpr hw]
      _ = ⟪w, w⟫_ℝ := (V.inner_starProjection_left_eq_right u w).symm
      _ = ‖w‖ * ‖w‖ := by rw [real_inner_self_eq_norm_sq, sq]
  have habs := abs_inner_le_subspaceCosAngle_mul hu hw
  rw [hinner, abs_of_nonneg (mul_nonneg (norm_nonneg w) (norm_nonneg w))] at habs
  rcases (norm_nonneg w).eq_or_lt with hw0 | hwpos
  · rw [← hw0]; exact mul_nonneg (subspaceCosAngle_nonneg U V) (norm_nonneg u)
  · exact le_of_mul_le_mul_right habs hwpos

/-- If `subspaceCosAngle U V ≤ √(1 - δ ^ 2)`, then projecting any `u ∈ U` onto `V` contracts its
norm by at least `√(1 - δ ^ 2)`. -/
theorem norm_starProjection_le_sqrt_one_sub_sq (U V : Submodule ℝ E)
    [V.HasOrthogonalProjection] {δ : ℝ} (hcos : subspaceCosAngle U V ≤ √(1 - δ ^ 2))
    {u : E} (hu : u ∈ U) : ‖V.starProjection u‖ ≤ √(1 - δ ^ 2) * ‖u‖ :=
  (norm_starProjection_le_subspaceCosAngle_mul U V hu).trans
    (mul_le_mul_of_nonneg_right hcos (norm_nonneg u))

/-- Signal-retention lower bound for the orthogonal complement projection: if `0 ≤ δ ≤ 1` and
`subspaceCosAngle U V ≤ √(1 - δ ^ 2)`, then every `u ∈ U` satisfies
`δ ^ 2 * ‖u‖ ^ 2 ≤ ‖Vᗮ.starProjection u‖ ^ 2`. -/
theorem sq_mul_norm_sq_le_norm_starProjection_orthogonal_sq (U V : Submodule ℝ E)
    [V.HasOrthogonalProjection] {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hcos : subspaceCosAngle U V ≤ √(1 - δ ^ 2)) {u : E} (hu : u ∈ U) :
    δ ^ 2 * ‖u‖ ^ 2 ≤ ‖Vᗮ.starProjection u‖ ^ 2 := by
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection u V
  have hproj := norm_starProjection_le_sqrt_one_sub_sq U V hcos hu
  have hsq : ‖V.starProjection u‖ ^ 2 ≤ (1 - δ ^ 2) * ‖u‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hproj 2
    rwa [mul_pow, Real.sq_sqrt (by nlinarith)] at hpow
  linarith

/-- Canonical bridge to `Submodule.cosThetaMap`: when both subspaces admit orthogonal projections,
`subspaceCosAngle U V` equals the operator norm `‖U.cosThetaMap V‖`. -/
theorem subspaceCosAngle_eq_norm_cosThetaMap (U V : Submodule ℝ E)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] :
    subspaceCosAngle U V = ‖U.cosThetaMap V‖ := by
  refine le_antisymm ?_ ?_
  · rw [subspaceCosAngle_def]
    refine Real.sSup_le ?_ (norm_nonneg _)
    rintro r ⟨u, hu, v, hv, hnu, hnv, rfl⟩
    have hinner : ⟪u, v⟫_ℝ = ⟪U.cosThetaMap V u, v⟫_ℝ := by
      calc ⟪u, v⟫_ℝ = ⟪U.starProjection u, V.starProjection v⟫_ℝ := by
            rw [Submodule.starProjection_eq_self_iff.mpr hu,
              Submodule.starProjection_eq_self_iff.mpr hv]
        _ = ⟪V.starProjection (U.starProjection u), v⟫_ℝ :=
            (V.inner_starProjection_left_eq_right _ _).symm
        _ = ⟪U.cosThetaMap V u, v⟫_ℝ := by rw [Submodule.cosThetaMap_apply]
    calc |⟪u, v⟫_ℝ| = |⟪U.cosThetaMap V u, v⟫_ℝ| := by rw [hinner]
      _ ≤ ‖U.cosThetaMap V u‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖U.cosThetaMap V‖ * ‖u‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right ((U.cosThetaMap V).le_opNorm u) (norm_nonneg v)
      _ = ‖U.cosThetaMap V‖ := by rw [hnu, hnv, mul_one, mul_one]
  · refine ContinuousLinearMap.opNorm_le_bound _ (subspaceCosAngle_nonneg U V) fun x ↦ ?_
    rw [Submodule.cosThetaMap_apply]
    exact (norm_starProjection_le_subspaceCosAngle_mul U V (U.starProjection_apply_mem x)).trans
      (mul_le_mul_of_nonneg_left (U.norm_starProjection_apply_le x)
        (subspaceCosAngle_nonneg U V))

/-- Canonical bridge to `Submodule.principalCosines`: in finite dimension,
`subspaceCosAngle U V` equals the leading principal cosine `U.principalCosines V 0`. -/
theorem subspaceCosAngle_eq_principalCosines_zero [FiniteDimensional ℝ E] (U V : Submodule ℝ E) :
    subspaceCosAngle U V = U.principalCosines V 0 := by
  rw [subspaceCosAngle_eq_norm_cosThetaMap, Submodule.principalCosines_def,
    ← ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
    ContinuousLinearMap.singularValue_zero, coe_nnNorm]

end SubspaceCosAngle

section OrthogonalPreservation

variable {𝕜 m n₁ n₂ : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]

/-- The spotlight projector preserves `A₁` (`spotlightProj A₂ * A₁ = A₁`) if and only if
`\mathrm{range}(A_1)` and `\mathrm{range}(A_2)` are orthogonal. -/
theorem spotlightProj_mul_eq_self_iff_isOrtho (A₁ : Matrix m n₁ 𝕜) (A₂ : Matrix m n₂ 𝕜) :
    spotlightProj A₂ * A₁ = A₁ ↔
      LinearMap.range A₁.toEuclideanLin ⟂ LinearMap.range A₂.toEuclideanLin := by
  rw [Submodule.isOrtho_iff_le]
  refine ⟨fun h y ⟨x, hx⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hlin := LinearMap.congr_fun (congrArg Matrix.toEuclideanLin h) x
    rw [toLpLin_mul_same, LinearMap.comp_apply, toEuclideanLin_spotlightProj] at hlin
    rw [← hx, ← hlin]
    exact (LinearMap.range A₂.toEuclideanLin)ᗮ.starProjection_apply_mem _
  · apply Matrix.toEuclideanLin.injective
    refine LinearMap.ext fun x ↦ ?_
    rw [toLpLin_mul_same, LinearMap.comp_apply, toEuclideanLin_spotlightProj]
    exact Submodule.starProjection_eq_self_iff.mpr (h (LinearMap.mem_range_self _ x))

/-- In the ideal orthogonal case `\mathrm{range}(A_1) \perp \mathrm{range}(A_2)`, the spotlight
projector leaves `A₁` unchanged: `spotlightProj A₂ * A₁ = A₁`. -/
theorem spotlightProj_mul_eq_self_of_isOrtho {A₁ : Matrix m n₁ 𝕜} {A₂ : Matrix m n₂ 𝕜}
    (hortho : LinearMap.range A₁.toEuclideanLin ⟂ LinearMap.range A₂.toEuclideanLin) :
    spotlightProj A₂ * A₁ = A₁ :=
  (spotlightProj_mul_eq_self_iff_isOrtho A₁ A₂).mpr hortho

end OrthogonalPreservation

section FrobeniusBound

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_sum_col_norm_sq {m k : Type*} [Fintype m] [Fintype k]
    (M : Matrix m k ℝ) : ‖M‖ ^ 2 = ∑ j : k, ‖WithLp.toLp 2 (fun i : m ↦ M i j)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]

variable {m n₁ n₂ k : Type*} [Fintype m] [DecidableEq m]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype k]

/-- Columnwise Frobenius signal-power lower bound under spotlight projection: if `0 ≤ δ ≤ 1` and
the cosine angle between `\mathrm{range}(A_1)` and `\mathrm{range}(A_2)` is at most
`√(1 - δ ^ 2)`, then `δ ^ 2 * ‖A₁ * B‖ ^ 2 ≤ ‖(spotlightProj A₂ * A₁) * B‖ ^ 2` for every
`B : Matrix n₁ k ℝ` (in the Frobenius norm). -/
theorem sq_mul_frobenius_norm_sq_le_spotlightProj_mul (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (B : Matrix n₁ k ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hcos : subspaceCosAngle (LinearMap.range A₁.toEuclideanLin)
      (LinearMap.range A₂.toEuclideanLin) ≤ √(1 - δ ^ 2)) :
    δ ^ 2 * ‖A₁ * B‖ ^ 2 ≤ ‖(spotlightProj A₂ * A₁) * B‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_col_norm_sq (A₁ * B),
    frobenius_norm_sq_eq_sum_col_norm_sq ((spotlightProj A₂ * A₁) * B), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let bj : EuclideanSpace ℝ n₁ := WithLp.toLp 2 (fun r ↦ B r j)
  have hcol1 : WithLp.toLp 2 (fun i : m ↦ (A₁ * B) i j) = A₁.toEuclideanLin bj := by
    ext i; simp [bj, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hcol2 : WithLp.toLp 2 (fun i : m ↦ ((spotlightProj A₂ * A₁) * B) i j) =
      (LinearMap.range A₂.toEuclideanLin)ᗮ.starProjection (A₁.toEuclideanLin bj) := by
    have h1 : WithLp.toLp 2 (fun i : m ↦ ((spotlightProj A₂ * A₁) * B) i j) =
        (spotlightProj A₂ * A₁).toEuclideanLin bj := by
      ext i; simp only [WithLp.ofLp_toLp, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, bj]
    rw [h1, toLpLin_mul_same, LinearMap.comp_apply, toEuclideanLin_spotlightProj]; rfl
  rw [hcol1, hcol2]
  exact sq_mul_norm_sq_le_norm_starProjection_orthogonal_sq
    (LinearMap.range A₁.toEuclideanLin) (LinearMap.range A₂.toEuclideanLin)
    hδ0 hδ1 hcos (LinearMap.mem_range_self _ bj)

end FrobeniusBound

end Papers.arxiv_2509_15512
