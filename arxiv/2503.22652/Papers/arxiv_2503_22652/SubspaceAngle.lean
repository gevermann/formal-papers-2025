module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Kodali, Kartick Ramakrishnan, Phani
   Motamarri, "Residual-based Chebyshev filtered subspace iteration for sparse Hermitian
   eigenvalue problems tolerant to inexact matrix-vector products", arXiv:2503.22652 (v5),
   https://arxiv.org/abs/2503.22652. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.22652/README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SubspaceAngle
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Principal Angles Between Column Subspaces and the Block Tangent Formula

This module connects `Submodule.maxPrincipalAngle` to orthonormal matrix bases and block-row
matrix factorizations used in the convergence analysis of ChFSI and R-ChFSI:

1. **Unitary invariance of principal angles**: `maxPrincipalAngle_map_linearIsometryEquiv` and
   `maxPrincipalAngle_map_unitary` proving
   $\angle(U \mathcal{X}, U \mathcal{Y}) = \angle(\mathcal{X}, \mathcal{Y})$ for any unitary matrix
   $U$.
2. **Orthonormal-basis projector and sine formulas**: `starProjection_range_toEuclideanLin`
   ($P_{\mathcal{R}(X)} = X X^\dagger$ when $X^\dagger X = I_n$) and
   `sin_maxPrincipalAngle_range_eq_l2OpNorm_conjTranspose_mul`
   ($\sin \angle(\mathcal{X}, \mathcal{Y}) = \|Y_\perp^\dagger X\| = \|X_\perp^\dagger Y\|$).
3. **Block-coordinate Zhu–Knyazev tangent and secant formulas**: `blockTopId`, `blockBotId`,
   `disjoint_range_blockBotId_iff_isUnit`, `rank_top_eq_iff_isUnit`, and
   `tan_maxPrincipalAngle_range_blockTopId` proving
   $\mathcal{E}_\perp \cap \mathcal{R}(X) = \{0\} \iff \mathrm{rank}(E^\dagger X) = n$ and
   $\tan \angle(\mathcal{R}(X), \mathcal{E}) = \|E_\perp^\dagger X (E^\dagger X)^{-1}\|$, together
   with unitary-basis specializations `tan_maxPrincipalAngle_range_unitary_cols` and
   `l2_opNorm_inv_topBlock_eq_inv_cos`.

## Main declarations

* `Papers.«arxiv-2503.22652».maxPrincipalAngle_map_linearIsometryEquiv`,
  `Papers.«arxiv-2503.22652».maxPrincipalAngle_map_unitary`.
* `Papers.«arxiv-2503.22652».starProjection_range_toEuclideanLin`,
  `Papers.«arxiv-2503.22652».sin_maxPrincipalAngle_range_eq_l2OpNorm_conjTranspose_mul`,
  `Papers.«arxiv-2503.22652».unitary_block_cols_props`.
* `Papers.«arxiv-2503.22652».blockTopId`, `Papers.«arxiv-2503.22652».blockBotId`,
  `Papers.«arxiv-2503.22652».disjoint_range_blockBotId_iff_isUnit`,
  `Papers.«arxiv-2503.22652».rank_top_eq_iff_isUnit`,
  `Papers.«arxiv-2503.22652».tan_maxPrincipalAngle_range_blockTopId`,
  `Papers.«arxiv-2503.22652».tan_maxPrincipalAngle_range_unitary_cols`,
  `Papers.«arxiv-2503.22652».l2_opNorm_inv_topBlock_eq_inv_cos`.

## Source correspondence

Formalizes Definition 2.1 (`def:angle`, Section 2.1.1) and the block tangent lemma (`lem:tantheta`,
Appendix A) from `arXiv:2503.22652v5`, together with the unitary invariance and secant-norm
identities used in Theorems 2.2 (`thm:accurateConv`) and 3.1 (`thm:apprxConv`) and Lemma A.4
(`lem:TwoNormBound`).
-/

@[expose] public section

noncomputable section

open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2503_22652

/-! ### Unitary invariance of `Submodule.maxPrincipalAngle` -/

section UnitaryInvariance

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

private lemma starProjection_apply_eq_of_mem_of_orthogonal (U : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] {v y : E} (hy : y ∈ U)
    (horth : ∀ w ∈ U, ⟪v - y, w⟫_𝕜 = 0) : U.starProjection v = y := by
  have hmem_U : U.starProjection v - y ∈ U := U.sub_mem (U.starProjection_apply_mem v) hy
  have hvy_orth : v - y ∈ Uᗮ := (U.mem_orthogonal (v - y)).2 fun w hw ↦
    inner_eq_zero_symm.mp (horth w hw)
  have hsub_orth : v - U.starProjection v ∈ Uᗮ := U.sub_starProjection_mem_orthogonal v
  have hmem_orth : U.starProjection v - y ∈ Uᗮ := by
    have hdiff : (v - y) - (v - U.starProjection v) = U.starProjection v - y := by abel
    rw [← hdiff]
    exact Uᗮ.sub_mem hvy_orth hsub_orth
  exact sub_eq_zero.mp (Submodule.disjoint_def.mp U.orthogonal_disjoint _ hmem_U hmem_orth)

private lemma maxPrincipalAngle_congr {U₁ U₂ V₁ V₂ : Submodule 𝕜 E}
    [U₁.HasOrthogonalProjection] [U₂.HasOrthogonalProjection]
    [V₁.HasOrthogonalProjection] [V₂.HasOrthogonalProjection]
    (hU : U₁ = U₂) (hV : V₁ = V₂) :
    U₁.maxPrincipalAngle V₁ = U₂.maxPrincipalAngle V₂ := by
  subst hU hV
  rfl

private lemma starProjection_map_linearIsometryEquiv (e : E ≃ₗᵢ[𝕜] F) (U : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] [(U.map e.toLinearEquiv.toLinearMap).HasOrthogonalProjection] :
    (U.map e.toLinearEquiv.toLinearMap).starProjection =
      e.toContinuousLinearEquiv.toContinuousLinearMap ∘L U.starProjection ∘L
        e.toContinuousLinearEquiv.symm.toContinuousLinearMap := by
  let Q : F →L[𝕜] F :=
    e.toContinuousLinearEquiv.toContinuousLinearMap ∘L U.starProjection ∘L
      e.toContinuousLinearEquiv.symm.toContinuousLinearMap
  have hQ_mem : ∀ x : F, Q x ∈ U.map e.toLinearEquiv.toLinearMap := fun x ↦
    ⟨U.starProjection (e.symm x), U.starProjection_apply_mem (e.symm x), rfl⟩
  have hQ_orth : ∀ (x : F) {y : F}, y ∈ U.map e.toLinearEquiv.toLinearMap →
      ⟪x - Q x, y⟫_𝕜 = 0 := by
    rintro x _ ⟨u, hu, rfl⟩
    have hx : x - Q x = e (e.symm x - U.starProjection (e.symm x)) := by
      simp [Q, map_sub]
    rw [hx]
    change ⟪e (e.symm x - U.starProjection (e.symm x)), e u⟫_𝕜 = 0
    rw [e.inner_map_map]
    exact U.inner_left_of_mem_orthogonal hu (U.sub_starProjection_mem_orthogonal (e.symm x))
  ext x
  exact starProjection_apply_eq_of_mem_of_orthogonal
    (U.map e.toLinearEquiv.toLinearMap) (hQ_mem x) fun y hy ↦ hQ_orth x hy

/-- Largest principal angle is invariant under any linear isometry equivalence `e : E ≃ₗᵢ[𝕜] F`. -/
theorem maxPrincipalAngle_map_linearIsometryEquiv (e : E ≃ₗᵢ[𝕜] F) (U V : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    [(U.map e.toLinearEquiv.toLinearMap).HasOrthogonalProjection]
    [(V.map e.toLinearEquiv.toLinearMap).HasOrthogonalProjection] :
    (U.map e.toLinearEquiv.toLinearMap).maxPrincipalAngle
      (V.map e.toLinearEquiv.toLinearMap) = U.maxPrincipalAngle V := by
  rw [Submodule.maxPrincipalAngle_def, Submodule.maxPrincipalAngle_def]
  congr 1
  rw [Submodule.projectionGap_def, Submodule.projectionGap_def]
  have hdiff : (U.map e.toLinearEquiv.toLinearMap).starProjection -
      (V.map e.toLinearEquiv.toLinearMap).starProjection =
      e.toContinuousLinearEquiv.toContinuousLinearMap ∘L (U.starProjection - V.starProjection) ∘L
        e.toContinuousLinearEquiv.symm.toContinuousLinearMap := by
    rw [starProjection_map_linearIsometryEquiv e U, starProjection_map_linearIsometryEquiv e V]
    ext x
    simp
  rw [hdiff]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    change ‖e ((U.starProjection - V.starProjection) (e.symm x))‖ ≤
      ‖U.starProjection - V.starProjection‖ * ‖x‖
    rw [e.norm_map]
    exact ((U.starProjection - V.starProjection).le_opNorm (e.symm x)).trans_eq
      (by rw [e.symm.norm_map])
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hx : ‖(U.starProjection - V.starProjection) x‖ =
        ‖(e.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          (U.starProjection - V.starProjection) ∘L
          e.toContinuousLinearEquiv.symm.toContinuousLinearMap) (e x)‖ := by
      change ‖(U.starProjection - V.starProjection) x‖ =
        ‖e ((U.starProjection - V.starProjection) (e.symm (e x)))‖
      rw [e.symm_apply_apply, e.norm_map]
    rw [hx]
    exact ((e.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (U.starProjection - V.starProjection) ∘L
      e.toContinuousLinearEquiv.symm.toContinuousLinearMap).le_opNorm (e x)).trans_eq
      (by rw [e.norm_map])

/-- Largest principal angle on `EuclideanSpace 𝕜 (Fin m)` is invariant under multiplication by
any unitary matrix `U_mat ∈ Matrix.unitaryGroup (Fin m) 𝕜`. -/
theorem maxPrincipalAngle_map_unitary {m : ℕ} {U_mat : Matrix (Fin m) (Fin m) 𝕜}
    (hU : U_mat ∈ Matrix.unitaryGroup (Fin m) 𝕜)
    (U V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin m))) :
    (U.map (Matrix.toEuclideanLin U_mat)).maxPrincipalAngle
      (V.map (Matrix.toEuclideanLin U_mat)) = U.maxPrincipalAngle V := by
  let e : EuclideanSpace 𝕜 (Fin m) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin m) :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨U_mat, hU⟩
  have hmap : ∀ W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin m)),
      W.map (Matrix.toEuclideanLin U_mat) = W.map e.toLinearEquiv.toLinearMap := fun W ↦ by
    congr 1
    ext x
    simp [e, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply]
  exact (maxPrincipalAngle_congr (hmap U) (hmap V)).trans
    (maxPrincipalAngle_map_linearIsometryEquiv e U V)

end UnitaryInvariance

/-! ### Orthonormal-basis projectors and `sin ∠(X, Y)` formula -/

section OrthonormalBases

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Orthogonal projector onto the column range of an isometric matrix `X` (`Xᴴ * X = 1`) is
`toEuclideanCLM (X * Xᴴ)`. -/
theorem starProjection_range_toEuclideanLin {m n : ℕ} {X : Matrix (Fin m) (Fin n) 𝕜}
    (hX : Xᴴ * X = 1) :
    (LinearMap.range (Matrix.toEuclideanLin X)).starProjection =
      Matrix.toEuclideanCLM (𝕜 := 𝕜) (X * Xᴴ) := by
  let P : EuclideanSpace 𝕜 (Fin m) →L[𝕜] EuclideanSpace 𝕜 (Fin m) :=
    Matrix.toEuclideanCLM (𝕜 := 𝕜) (X * Xᴴ)
  have hP_mem : ∀ v : EuclideanSpace 𝕜 (Fin m),
      P v ∈ LinearMap.range (Matrix.toEuclideanLin X) := fun v ↦ by
    refine ⟨Matrix.toEuclideanLin Xᴴ v, ?_⟩
    simp only [P, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_mulVec]
  have hP_orth : ∀ (v : EuclideanSpace 𝕜 (Fin m)) {w : EuclideanSpace 𝕜 (Fin m)},
      w ∈ LinearMap.range (Matrix.toEuclideanLin X) → ⟪v - P v, w⟫_𝕜 = 0 := by
    rintro v _ ⟨c, rfl⟩
    have hP_fix : P (Matrix.toEuclideanLin X c) = Matrix.toEuclideanLin X c := by
      simp only [P, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec_mulVec, Matrix.mul_assoc, hX, Matrix.mul_one]
    have hP_adj : P.adjoint = P := by
      rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    have h1 : ⟪P v, Matrix.toEuclideanLin X c⟫_𝕜 = ⟪v, P (Matrix.toEuclideanLin X c)⟫_𝕜 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hP_adj]
    rw [inner_sub_left, h1, hP_fix, sub_self]
  ext v : 1
  exact starProjection_apply_eq_of_mem_of_orthogonal
    (LinearMap.range (Matrix.toEuclideanLin X)) (hP_mem v) fun w hw ↦ hP_orth v hw

/-- An isometric matrix `X : Matrix (Fin m) (Fin n) 𝕜` (`Xᴴ * X = 1`) induces an injective
linear map `toEuclideanLin X` and has column-space dimension `n`. -/
theorem finrank_range_toEuclideanLin_eq_of_isometry {m n : ℕ} {X : Matrix (Fin m) (Fin n) 𝕜}
    (hX : Xᴴ * X = 1) :
    Module.finrank 𝕜 (LinearMap.range (Matrix.toEuclideanLin X)) = n := by
  have hinj : Function.Injective (Matrix.toEuclideanLin (𝕜 := 𝕜) X) := by
    intro u v huv
    have hmul : X *ᵥ u.ofLp = X *ᵥ v.ofLp := congrArg WithLp.ofLp huv
    have h1 : (Xᴴ * X) *ᵥ u.ofLp = (Xᴴ * X) *ᵥ v.ofLp := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmul]
    rw [hX, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    exact WithLp.ofLp_injective 2 h1
  rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]

/-- Left multiplication by an isometric matrix `Y_perp` (`Y_perpᴴ * Y_perp = 1`) preserves the
`ℓ₂` operator norm. -/
theorem l2_opNorm_isometry_mul {m k n : ℕ} {Y_perp : Matrix (Fin m) (Fin k) 𝕜}
    (hYp : Y_perpᴴ * Y_perp = 1) (M : Matrix (Fin k) (Fin n) 𝕜) :
    ‖Y_perp * M‖ = ‖M‖ := by
  have hsq : ‖Y_perp * M‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [pow_two, pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      ← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Y_perpᴴ Y_perp M, hYp, Matrix.one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Right multiplication by the conjugate transpose of an isometric matrix `X` (`Xᴴ * X = 1`)
preserves the `ℓ₂` operator norm. -/
theorem l2_opNorm_mul_conjTranspose_isometry {m n k : ℕ} {X : Matrix (Fin m) (Fin n) 𝕜}
    (hX : Xᴴ * X = 1) (N : Matrix (Fin k) (Fin n) 𝕜) :
    ‖N * Xᴴ‖ = ‖N‖ := by
  rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, l2_opNorm_isometry_mul hX Nᴴ,
    Matrix.l2_opNorm_conjTranspose]

/-- Orthonormal-basis sine formula: for subspaces `𝒳 = range X` and `𝒴 = range Y` with orthonormal
bases `X, Y : Matrix (Fin m) (Fin n) 𝕜` (`Xᴴ * X = 1`, `Yᴴ * Y = 1`) and orthonormal-complement
bases `X_perp, Y_perp : Matrix (Fin m) (Fin k) 𝕜` (`X_perpᴴ * X_perp = 1`, `Y_perpᴴ * Y_perp = 1`,
`X * Xᴴ + X_perp * X_perpᴴ = 1`, `Y * Yᴴ + Y_perp * Y_perpᴴ = 1`),
`sin ∠(𝒳, 𝒴) = ‖Y_perpᴴ * X‖ = ‖X_perpᴴ * Y‖`. -/
theorem sin_maxPrincipalAngle_range_eq_l2OpNorm_conjTranspose_mul {m n k : ℕ}
    {X Y : Matrix (Fin m) (Fin n) 𝕜} {X_perp Y_perp : Matrix (Fin m) (Fin k) 𝕜}
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1)
    (hXp : X_perpᴴ * X_perp = 1) (hYp : Y_perpᴴ * Y_perp = 1)
    (hX_comp : X * Xᴴ + X_perp * X_perpᴴ = 1) (hY_comp : Y * Yᴴ + Y_perp * Y_perpᴴ = 1) :
    Real.sin
        ((LinearMap.range (Matrix.toEuclideanLin X)).maxPrincipalAngle
          (LinearMap.range (Matrix.toEuclideanLin Y))) = ‖Y_perpᴴ * X‖ ∧
      Real.sin
        ((LinearMap.range (Matrix.toEuclideanLin X)).maxPrincipalAngle
          (LinearMap.range (Matrix.toEuclideanLin Y))) = ‖X_perpᴴ * Y‖ := by
  let UX : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin m)) := LinearMap.range (Matrix.toEuclideanLin X)
  let UY : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin m)) := LinearMap.range (Matrix.toEuclideanLin Y)
  have hdim : Module.finrank 𝕜 UX = Module.finrank 𝕜 UY := by
    rw [finrank_range_toEuclideanLin_eq_of_isometry hX,
      finrank_range_toEuclideanLin_eq_of_isometry hY]
  have hdir : ∀ {A B : Matrix (Fin m) (Fin n) 𝕜} {B_perp : Matrix (Fin m) (Fin k) 𝕜},
      Aᴴ * A = 1 → Bᴴ * B = 1 → B_perpᴴ * B_perp = 1 → B * Bᴴ + B_perp * B_perpᴴ = 1 →
      (LinearMap.range (Matrix.toEuclideanLin A)).directedProjectionGap
        (LinearMap.range (Matrix.toEuclideanLin B)) = ‖B_perpᴴ * A‖ := by
    intro A B B_perp hA hB hBp hB_comp
    rw [Submodule.directedProjectionGap_def, Submodule.starProjection_orthogonal',
      starProjection_range_toEuclideanLin hA, starProjection_range_toEuclideanLin hB]
    have hcomp_op : (1 : EuclideanSpace 𝕜 (Fin m) →L[𝕜] EuclideanSpace 𝕜 (Fin m)) -
        Matrix.toEuclideanCLM (𝕜 := 𝕜) (B * Bᴴ) =
        Matrix.toEuclideanCLM (𝕜 := 𝕜) (B_perp * B_perpᴴ) := by
      have h1 : (1 : EuclideanSpace 𝕜 (Fin m) →L[𝕜] EuclideanSpace 𝕜 (Fin m)) =
          Matrix.toEuclideanCLM (𝕜 := 𝕜) (1 : Matrix (Fin m) (Fin m) 𝕜) :=
        (map_one (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := 𝕜))).symm
      rw [h1, ← map_sub]
      congr 1
      exact sub_eq_of_eq_add (hB_comp.symm.trans (add_comm _ _))
    have hprod_op : Matrix.toEuclideanCLM (𝕜 := 𝕜) (B_perp * B_perpᴴ) ∘L
        Matrix.toEuclideanCLM (𝕜 := 𝕜) (A * Aᴴ) =
        Matrix.toEuclideanCLM (𝕜 := 𝕜) (B_perp * (B_perpᴴ * A) * Aᴴ) := by
      rw [← ContinuousLinearMap.mul_def, ← map_mul]
      congr 1
      simp only [Matrix.mul_assoc]
    rw [hcomp_op, hprod_op, Matrix.l2_opNorm_toEuclideanCLM,
      l2_opNorm_mul_conjTranspose_isometry hA, l2_opNorm_isometry_mul hBp]
  have h1 : Real.sin (UX.maxPrincipalAngle UY) = ‖Y_perpᴴ * X‖ := by
    rw [Submodule.sin_maxPrincipalAngle,
      Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq UX UY hdim]
    exact hdir hX hY hYp hY_comp
  have h2 : Real.sin (UX.maxPrincipalAngle UY) = ‖X_perpᴴ * Y‖ := by
    rw [Submodule.maxPrincipalAngle_comm, Submodule.sin_maxPrincipalAngle,
      Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq UY UX hdim.symm]
    exact hdir hY hX hXp hX_comp
  exact ⟨h1, h2⟩

/-- Partitioning a unitary matrix `U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜` into its first `n`
columns `U₁` and remaining `k` columns `U₂` yields orthonormal columns with
`U₁ * U₁ᴴ + U₂ * U₂ᴴ = 1` and `U₁ᴴ * U₂ = 0`. -/
theorem unitary_block_cols_props {n k : ℕ} {U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜}
    (hU : U ∈ Matrix.unitaryGroup (Fin (n + k)) 𝕜) :
    let U₁ : Matrix (Fin (n + k)) (Fin n) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
    let U₂ : Matrix (Fin (n + k)) (Fin k) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inr)
    U₁ᴴ * U₁ = 1 ∧ U₂ᴴ * U₂ = 1 ∧ U₁ᴴ * U₂ = 0 ∧ U₁ * U₁ᴴ + U₂ * U₂ᴴ = 1 := by
  dsimp only
  set U₁ : Matrix (Fin (n + k)) (Fin n) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
  set U₂ : Matrix (Fin (n + k)) (Fin k) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inr)
  have hUHU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  have hUUH : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hU
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    have hij : (U₁ᴴ * U₁) i j =
        (Uᴴ * U) (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) := by
      simp [U₁, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hij, hUHU]
    by_cases h : i = j
    · subst h; simp
    · have hne : finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin k) ≠
          finSumFinEquiv (Sum.inl j : Fin n ⊕ Fin k) :=
        fun heq ↦ h (Sum.inl.inj (finSumFinEquiv.injective heq))
      simp only [Matrix.one_apply, h, hne, ↓reduceIte]
  · ext i j
    have hij : (U₂ᴴ * U₂) i j =
        (Uᴴ * U) (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j)) := by
      simp [U₂, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hij, hUHU]
    by_cases h : i = j
    · subst h; simp
    · have hne : finSumFinEquiv (Sum.inr i : Fin n ⊕ Fin k) ≠
          finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin k) :=
        fun heq ↦ h (Sum.inr.inj (finSumFinEquiv.injective heq))
      simp only [Matrix.one_apply, h, hne, ↓reduceIte]
  · ext i j
    have hij : (U₁ᴴ * U₂) i j =
        (Uᴴ * U) (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) := by
      simp [U₁, U₂, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hne : finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin k) ≠
        finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin k) :=
      fun heq ↦ Sum.inl_ne_inr (finSumFinEquiv.injective heq)
    simp only [hij, hUHU, Matrix.one_apply, hne, ↓reduceIte, Matrix.zero_apply]
  · ext i j
    have hij : (U * Uᴴ) i j = (U₁ * U₁ᴴ + U₂ * U₂ᴴ) i j := by
      simp only [U₁, U₂, Matrix.mul_apply, Matrix.add_apply, Matrix.submatrix_apply, id_eq,
        Function.comp_apply, Matrix.conjTranspose_apply]
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    rw [← hij, hUUH]

end OrthonormalBases

/-! ### Block-coordinate Zhu–Knyazev tangent and secant formulas -/

section BlockTangent

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Standard top-block basis matrix `E = [I_n; 0] : Matrix (Fin (n + k)) (Fin n) 𝕜`. -/
def blockTopId (n k : ℕ) : Matrix (Fin (n + k)) (Fin n) 𝕜 :=
  (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) 𝕜) (0 : Matrix (Fin k) (Fin n) 𝕜)).submatrix
    finSumFinEquiv.symm id

/-- Definitional expansion of `blockTopId`. -/
theorem blockTopId_def (n k : ℕ) :
    blockTopId (𝕜 := 𝕜) n k =
      (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) 𝕜) (0 : Matrix (Fin k) (Fin n) 𝕜)).submatrix
        finSumFinEquiv.symm id := rfl

/-- Standard bottom-block basis matrix `E_perp = [0; I_k] : Matrix (Fin (n + k)) (Fin k) 𝕜`. -/
def blockBotId (n k : ℕ) : Matrix (Fin (n + k)) (Fin k) 𝕜 :=
  (Matrix.fromRows (0 : Matrix (Fin n) (Fin k) 𝕜) (1 : Matrix (Fin k) (Fin k) 𝕜)).submatrix
    finSumFinEquiv.symm id

/-- Definitional expansion of `blockBotId`. -/
theorem blockBotId_def (n k : ℕ) :
    blockBotId (𝕜 := 𝕜) n k =
      (Matrix.fromRows (0 : Matrix (Fin n) (Fin k) 𝕜) (1 : Matrix (Fin k) (Fin k) 𝕜)).submatrix
        finSumFinEquiv.symm id := rfl

private def sumEuclideanLIE (n k : ℕ) :
    EuclideanSpace 𝕜 (Fin n ⊕ Fin k) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin (n + k)) where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 (x.ofLp ∘ finSumFinEquiv.symm)
      invFun := fun y ↦ WithLp.toLp 2 (y.ofLp ∘ finSumFinEquiv)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun y ↦ by ext i; simp }
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Equiv.sum_comp finSumFinEquiv.symm fun i ↦ ‖x.ofLp i‖ ^ 2

private lemma range_submatrix_finSumFinEquiv_symm {n k p : ℕ}
    (M : Matrix (Fin n ⊕ Fin k) (Fin p) 𝕜) :
    LinearMap.range (Matrix.toEuclideanLin (M.submatrix finSumFinEquiv.symm id)) =
      (LinearMap.range (Matrix.toEuclideanLin M)).map
        (sumEuclideanLIE (𝕜 := 𝕜) n k).toLinearEquiv.toLinearMap := by
  ext y
  simp only [LinearMap.mem_range, Submodule.mem_map]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨Matrix.toEuclideanLin M c, ⟨c, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, rfl⟩

/-- Top `n × n` block `(blockTopId n k)ᴴ * X` agrees with the top `Fin n` rows of `X`. -/
@[simp, grind =]
theorem blockTopId_conjTranspose_mul {n k : ℕ} (X : Matrix (Fin (n + k)) (Fin n) 𝕜) :
    (blockTopId (𝕜 := 𝕜) n k)ᴴ * X = X.submatrix (finSumFinEquiv ∘ Sum.inl) id := by
  ext i j
  rw [blockTopId_def, Matrix.mul_apply]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp [Matrix.conjTranspose_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
    Matrix.one_apply]

/-- Bottom `k × n` block `(blockBotId n k)ᴴ * X` agrees with the bottom `Fin k` rows of `X`. -/
@[simp, grind =]
theorem blockBotId_conjTranspose_mul {n k : ℕ} (X : Matrix (Fin (n + k)) (Fin n) 𝕜) :
    (blockBotId (𝕜 := 𝕜) n k)ᴴ * X = X.submatrix (finSumFinEquiv ∘ Sum.inr) id := by
  ext i j
  rw [blockBotId_def, Matrix.mul_apply]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp [Matrix.conjTranspose_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
    Matrix.one_apply]

/-- Block-row decomposition of `X : Matrix (Fin (n + k)) (Fin n) 𝕜`. -/
theorem eq_fromRows_submatrix_finSumFinEquiv {n k : ℕ} (X : Matrix (Fin (n + k)) (Fin n) 𝕜) :
    X = (Matrix.fromRows ((blockTopId (𝕜 := 𝕜) n k)ᴴ * X)
      ((blockBotId (𝕜 := 𝕜) n k)ᴴ * X)).submatrix finSumFinEquiv.symm id := by
  ext i j
  rw [blockTopId_conjTranspose_mul, blockBotId_conjTranspose_mul]
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  cases s with
  | inl a => simp
  | inr b => simp

private lemma mulVec_submatrix_finSumFinEquiv_inl {n k p : ℕ}
    (A : Matrix (Fin n) (Fin p) 𝕜) (B : Matrix (Fin k) (Fin p) 𝕜)
    (v : Fin p → 𝕜) (a : Fin n) :
    ((Matrix.fromRows A B).submatrix finSumFinEquiv.symm id *ᵥ v)
      (finSumFinEquiv (Sum.inl a)) = (A *ᵥ v) a := by
  simp [Matrix.mulVec, dotProduct, Matrix.fromRows_apply_inl]

private lemma mulVec_submatrix_finSumFinEquiv_inr {n k p : ℕ}
    (A : Matrix (Fin n) (Fin p) 𝕜) (B : Matrix (Fin k) (Fin p) 𝕜)
    (v : Fin p → 𝕜) (b : Fin k) :
    ((Matrix.fromRows A B).submatrix finSumFinEquiv.symm id *ᵥ v)
      (finSumFinEquiv (Sum.inr b)) = (B *ᵥ v) b := by
  simp [Matrix.mulVec, dotProduct, Matrix.fromRows_apply_inr]

/-- If `IsUnit ((blockTopId n k)ᴴ * X)`, then `range E_perp` and `range X` have trivial
intersection (`Disjoint (range E_perp) (range X)`). -/
theorem disjoint_range_blockBotId_of_isUnit {n k : ℕ} {X : Matrix (Fin (n + k)) (Fin n) 𝕜}
    (hA : IsUnit ((blockTopId (𝕜 := 𝕜) n k)ᴴ * X)) :
    Disjoint (LinearMap.range (Matrix.toEuclideanLin (blockBotId (𝕜 := 𝕜) n k)))
      (LinearMap.range (Matrix.toEuclideanLin X)) := by
  let A : Matrix (Fin n) (Fin n) 𝕜 := (blockTopId (𝕜 := 𝕜) n k)ᴴ * X
  let B : Matrix (Fin k) (Fin n) 𝕜 := (blockBotId (𝕜 := 𝕜) n k)ᴴ * X
  have hX_eq : X = (Matrix.fromRows A B).submatrix finSumFinEquiv.symm id :=
    eq_fromRows_submatrix_finSumFinEquiv X
  rw [Submodule.disjoint_def]
  rintro z ⟨w, rfl⟩ ⟨c, hc⟩
  have htop : ∀ a : Fin n, (Matrix.toEuclideanLin X c).ofLp (finSumFinEquiv (Sum.inl a)) = 0 := by
    intro a
    rw [hc, blockBotId_def]
    change ((Matrix.fromRows (0 : Matrix (Fin n) (Fin k) 𝕜)
      (1 : Matrix (Fin k) (Fin k) 𝕜)).submatrix finSumFinEquiv.symm id *ᵥ w.ofLp)
      (finSumFinEquiv (Sum.inl a)) = 0
    rw [mulVec_submatrix_finSumFinEquiv_inl]
    simp
  have hAc : A *ᵥ c.ofLp = 0 := by
    ext a
    have ha := htop a
    rw [hX_eq] at ha
    change ((Matrix.fromRows A B).submatrix finSumFinEquiv.symm id *ᵥ c.ofLp)
      (finSumFinEquiv (Sum.inl a)) = 0 at ha
    rwa [mulVec_submatrix_finSumFinEquiv_inl] at ha
  have hc0 : c.ofLp = 0 :=
    (Matrix.mulVec_injective_iff_isUnit.mpr hA) (hAc.trans (Matrix.mulVec_zero _).symm)
  have hc_vec : c = 0 := WithLp.ofLp_injective 2 hc0
  rw [← hc, hc_vec, map_zero]

/-- For an `n`-dimensional column subspace (`Function.Injective (Matrix.toEuclideanLin X)`),
`range E_perp ⊓ range X = ⊥` is equivalent to `IsUnit (Eᴴ * X)`. -/
theorem disjoint_range_blockBotId_iff_isUnit {n k : ℕ} {X : Matrix (Fin (n + k)) (Fin n) 𝕜}
    (hX_inj : Function.Injective (Matrix.toEuclideanLin (𝕜 := 𝕜) X)) :
    Disjoint (LinearMap.range (Matrix.toEuclideanLin (blockBotId (𝕜 := 𝕜) n k)))
      (LinearMap.range (Matrix.toEuclideanLin X)) ↔
      IsUnit ((blockTopId (𝕜 := 𝕜) n k)ᴴ * X) := by
  refine ⟨fun hdisj ↦ ?_, disjoint_range_blockBotId_of_isUnit⟩
  let A : Matrix (Fin n) (Fin n) 𝕜 := (blockTopId (𝕜 := 𝕜) n k)ᴴ * X
  let B : Matrix (Fin k) (Fin n) 𝕜 := (blockBotId (𝕜 := 𝕜) n k)ᴴ * X
  have hX_eq : X = (Matrix.fromRows A B).submatrix finSumFinEquiv.symm id :=
    eq_fromRows_submatrix_finSumFinEquiv X
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let c : EuclideanSpace 𝕜 (Fin n) := WithLp.toLp 2 v
  let w : EuclideanSpace 𝕜 (Fin k) := WithLp.toLp 2 (B *ᵥ v)
  have hEq : Matrix.toEuclideanLin X c = Matrix.toEuclideanLin (blockBotId (𝕜 := 𝕜) n k) w := by
    ext i
    rw [hX_eq, blockBotId_def]
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    change ((Matrix.fromRows A B).submatrix finSumFinEquiv.symm id *ᵥ v) (finSumFinEquiv s) =
      ((Matrix.fromRows (0 : Matrix (Fin n) (Fin k) 𝕜)
        (1 : Matrix (Fin k) (Fin k) 𝕜)).submatrix finSumFinEquiv.symm id *ᵥ (B *ᵥ v))
        (finSumFinEquiv s)
    cases s with
    | inl a =>
      rw [mulVec_submatrix_finSumFinEquiv_inl, mulVec_submatrix_finSumFinEquiv_inl,
        Matrix.zero_mulVec]
      exact congr_fun hv0 a
    | inr b =>
      rw [mulVec_submatrix_finSumFinEquiv_inr, mulVec_submatrix_finSumFinEquiv_inr]
      simp
  have hmem : Matrix.toEuclideanLin X c ∈
      LinearMap.range (Matrix.toEuclideanLin (blockBotId (𝕜 := 𝕜) n k)) ⊓
        LinearMap.range (Matrix.toEuclideanLin X) :=
    ⟨⟨w, hEq.symm⟩, ⟨c, rfl⟩⟩
  rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at hmem
  have hc0 : c = 0 := hX_inj (hmem.trans (map_zero _).symm)
  exact hv_ne (congrArg WithLp.ofLp hc0)

/-- Full-rank characterization: `rank (Eᴴ * X) = n ↔ IsUnit (Eᴴ * X)`. -/
theorem rank_top_eq_iff_isUnit {n k : ℕ} (X : Matrix (Fin (n + k)) (Fin n) 𝕜) :
    ((blockTopId (𝕜 := 𝕜) n k)ᴴ * X).rank = n ↔
      IsUnit ((blockTopId (𝕜 := 𝕜) n k)ᴴ * X) := by
  let A : Matrix (Fin n) (Fin n) 𝕜 := (blockTopId (𝕜 := 𝕜) n k)ᴴ * X
  change A.rank = n ↔ IsUnit A
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
  constructor
  · intro hrank
    have htop : LinearMap.range (Matrix.toEuclideanLin (𝕜 := 𝕜) A) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hrank.trans (finrank_euclideanSpace_fin (𝕜 := 𝕜)).symm)
    have hsurj : Function.Surjective (Matrix.toEuclideanLin (𝕜 := 𝕜) A) :=
      LinearMap.range_eq_top.mp htop
    have hinj : Function.Injective (Matrix.toEuclideanLin (𝕜 := 𝕜) A) :=
      LinearMap.injective_iff_surjective.mpr hsurj
    refine Matrix.mulVec_injective_iff_isUnit.mp fun u v huv ↦ ?_
    have h1 : Matrix.toEuclideanLin (𝕜 := 𝕜) A (WithLp.toLp 2 u) =
        Matrix.toEuclideanLin (𝕜 := 𝕜) A (WithLp.toLp 2 v) := by
      ext i; exact congr_fun huv i
    exact congrArg WithLp.ofLp (hinj h1)
  · intro hA
    have hinj : Function.Injective (Matrix.toEuclideanLin (𝕜 := 𝕜) A) := fun u v huv ↦ by
      have hmul : A *ᵥ u.ofLp = A *ᵥ v.ofLp := congrArg WithLp.ofLp huv
      exact WithLp.ofLp_injective 2 (Matrix.mulVec_injective_iff_isUnit.mpr hA hmul)
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]

/-- When `IsUnit (Eᴴ * X)` (equivalently `E_perp ∩ range X = {0}` for `n`-dimensional `range X`),
the largest principal angle between `range X` and `range E` is strictly less than `π / 2` and
satisfies `tan ∠(range X, range E) = ‖(E_perpᴴ * X) * (Eᴴ * X)⁻¹‖`. -/
theorem tan_maxPrincipalAngle_range_blockTopId {n k : ℕ} {X : Matrix (Fin (n + k)) (Fin n) 𝕜}
    (hA : IsUnit ((blockTopId (𝕜 := 𝕜) n k)ᴴ * X)) :
    (LinearMap.range (Matrix.toEuclideanLin X)).maxPrincipalAngle
        (LinearMap.range (Matrix.toEuclideanLin (blockTopId (𝕜 := 𝕜) n k))) < Real.pi / 2 ∧
      Real.tan
          ((LinearMap.range (Matrix.toEuclideanLin X)).maxPrincipalAngle
            (LinearMap.range (Matrix.toEuclideanLin (blockTopId (𝕜 := 𝕜) n k)))) =
        ‖((blockBotId (𝕜 := 𝕜) n k)ᴴ * X) * ((blockTopId (𝕜 := 𝕜) n k)ᴴ * X)⁻¹‖ := by
  let U₀ : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n ⊕ Fin k)) :=
    LinearMap.range (Matrix.toEuclideanLin
      (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) 𝕜) (0 : Matrix (Fin k) (Fin n) 𝕜)))
  let V₀ : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n ⊕ Fin k)) :=
    LinearMap.range (Matrix.toEuclideanLin
      (Matrix.fromRows ((blockTopId (𝕜 := 𝕜) n k)ᴴ * X) ((blockBotId (𝕜 := 𝕜) n k)ᴴ * X)))
  have hX_eq : X = (Matrix.fromRows ((blockTopId (𝕜 := 𝕜) n k)ᴴ * X)
      ((blockBotId (𝕜 := 𝕜) n k)ᴴ * X)).submatrix finSumFinEquiv.symm id :=
    eq_fromRows_submatrix_finSumFinEquiv X
  have hE_eq : LinearMap.range (Matrix.toEuclideanLin (blockTopId (𝕜 := 𝕜) n k)) =
      U₀.map (sumEuclideanLIE (𝕜 := 𝕜) n k).toLinearEquiv.toLinearMap := by
    rw [blockTopId_def, range_submatrix_finSumFinEquiv_symm]
  have hX_range : LinearMap.range (Matrix.toEuclideanLin X) =
      V₀.map (sumEuclideanLIE (𝕜 := 𝕜) n k).toLinearEquiv.toLinearMap := by
    conv_lhs => rw [hX_eq]
    exact range_submatrix_finSumFinEquiv_symm _
  have hangle : (LinearMap.range (Matrix.toEuclideanLin X)).maxPrincipalAngle
      (LinearMap.range (Matrix.toEuclideanLin (blockTopId (𝕜 := 𝕜) n k))) =
      U₀.maxPrincipalAngle V₀ := by
    rw [Submodule.maxPrincipalAngle_comm]
    exact (maxPrincipalAngle_congr hE_eq hX_range).trans
      (maxPrincipalAngle_map_linearIsometryEquiv (sumEuclideanLIE (𝕜 := 𝕜) n k) U₀ V₀)
  rw [hangle]
  exact ⟨Matrix.maxPrincipalAngle_range_fromRows_lt_pi_div_two hA ((blockBotId (𝕜 := 𝕜) n k)ᴴ * X),
    Matrix.tan_maxPrincipalAngle_range_fromRows hA ((blockBotId (𝕜 := 𝕜) n k)ᴴ * X)⟩

/-- Unitary-basis Zhu–Knyazev tangent formula: if `U = [U₁, U₂] ∈ unitaryGroup (Fin (n + k)) 𝕜`
and `IsUnit (U₁ᴴ * X)`, then `∠(range X, range U₁) < π / 2` and
`tan ∠(range X, range U₁) = ‖(U₂ᴴ * X) * (U₁ᴴ * X)⁻¹‖`. -/
theorem tan_maxPrincipalAngle_range_unitary_cols {n k : ℕ}
    {U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜} (hU : U ∈ Matrix.unitaryGroup (Fin (n + k)) 𝕜)
    {X : Matrix (Fin (n + k)) (Fin n) 𝕜}
    (hZ₁ : IsUnit ((U.submatrix id (finSumFinEquiv ∘ Sum.inl))ᴴ * X)) :
    let U₁ : Matrix (Fin (n + k)) (Fin n) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
    let U₂ : Matrix (Fin (n + k)) (Fin k) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inr)
    (LinearMap.range (Matrix.toEuclideanLin X)).maxPrincipalAngle
        (LinearMap.range (Matrix.toEuclideanLin U₁)) < Real.pi / 2 ∧
      Real.tan
          ((LinearMap.range (Matrix.toEuclideanLin X)).maxPrincipalAngle
            (LinearMap.range (Matrix.toEuclideanLin U₁))) =
        ‖(U₂ᴴ * X) * (U₁ᴴ * X)⁻¹‖ := by
  dsimp only
  set U₁ : Matrix (Fin (n + k)) (Fin n) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
  set U₂ : Matrix (Fin (n + k)) (Fin k) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inr)
  have hUHU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hU
  have hUh_mem : Uᴴ ∈ Matrix.unitaryGroup (Fin (n + k)) 𝕜 := Unitary.star_mem hU
  have hU₁_map : Uᴴ * U₁ = blockTopId (𝕜 := 𝕜) n k := by
    ext i j
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    have hij : (Uᴴ * U₁) (finSumFinEquiv s) j =
        (Uᴴ * U) (finSumFinEquiv s) (finSumFinEquiv (Sum.inl j)) := by
      simp [U₁, Matrix.mul_apply]
    rw [hij, hUHU]
    cases s with
    | inl a =>
      by_cases h : a = j
      · subst h; simp [blockTopId_def]
      · have hne : finSumFinEquiv (Sum.inl a : Fin n ⊕ Fin k) ≠
            finSumFinEquiv (Sum.inl j : Fin n ⊕ Fin k) :=
          fun heq ↦ h (Sum.inl.inj (finSumFinEquiv.injective heq))
        simp only [Matrix.one_apply, hne, ↓reduceIte]
        simp [blockTopId_def, h]
    | inr b =>
      have hne : finSumFinEquiv (Sum.inr b : Fin n ⊕ Fin k) ≠
          finSumFinEquiv (Sum.inl j : Fin n ⊕ Fin k) :=
        fun heq ↦ Sum.inr_ne_inl (finSumFinEquiv.injective heq)
      simp only [Matrix.one_apply, hne, ↓reduceIte]
      simp [blockTopId_def]
  have htop_UX : (blockTopId (𝕜 := 𝕜) n k)ᴴ * (Uᴴ * X) = U₁ᴴ * X := by
    rw [← hU₁_map, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U Uᴴ X, hUU, Matrix.one_mul]
  have hbot_UX : (blockBotId (𝕜 := 𝕜) n k)ᴴ * (Uᴴ * X) = U₂ᴴ * X := by
    have hU₂_map : Uᴴ * U₂ = blockBotId (𝕜 := 𝕜) n k := by
      ext i j
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
      have hij : (Uᴴ * U₂) (finSumFinEquiv s) j =
          (Uᴴ * U) (finSumFinEquiv s) (finSumFinEquiv (Sum.inr j)) := by
        simp [U₂, Matrix.mul_apply]
      rw [hij, hUHU]
      cases s with
      | inl a =>
        have hne : finSumFinEquiv (Sum.inl a : Fin n ⊕ Fin k) ≠
            finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin k) :=
          fun heq ↦ Sum.inl_ne_inr (finSumFinEquiv.injective heq)
        simp only [Matrix.one_apply, hne, ↓reduceIte]
        simp [blockBotId_def]
      | inr b =>
        by_cases h : b = j
        · subst h; simp [blockBotId_def]
        · have hne : finSumFinEquiv (Sum.inr b : Fin n ⊕ Fin k) ≠
              finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin k) :=
            fun heq ↦ h (Sum.inr.inj (finSumFinEquiv.injective heq))
          simp only [Matrix.one_apply, hne, ↓reduceIte]
          simp [blockBotId_def, h]
    rw [← hU₂_map, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U Uᴴ X, hUU, Matrix.one_mul]
  have hrange_map : ∀ M : Matrix (Fin (n + k)) (Fin n) 𝕜,
      (LinearMap.range (Matrix.toEuclideanLin M)).map (Matrix.toEuclideanLin Uᴴ) =
        LinearMap.range (Matrix.toEuclideanLin (Uᴴ * M)) := fun M ↦ by
    ext z
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨c, by simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨Matrix.toEuclideanLin M c, ⟨c, rfl⟩,
        by simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]⟩
  have hangle_eq : (LinearMap.range (Matrix.toEuclideanLin X)).maxPrincipalAngle
      (LinearMap.range (Matrix.toEuclideanLin U₁)) =
      (LinearMap.range (Matrix.toEuclideanLin (Uᴴ * X))).maxPrincipalAngle
        (LinearMap.range (Matrix.toEuclideanLin (blockTopId (𝕜 := 𝕜) n k))) := by
    calc
      (LinearMap.range (Matrix.toEuclideanLin X)).maxPrincipalAngle
          (LinearMap.range (Matrix.toEuclideanLin U₁)) =
        ((LinearMap.range (Matrix.toEuclideanLin X)).map
          (Matrix.toEuclideanLin Uᴴ)).maxPrincipalAngle
          ((LinearMap.range (Matrix.toEuclideanLin U₁)).map (Matrix.toEuclideanLin Uᴴ)) :=
        (maxPrincipalAngle_map_unitary hUh_mem _ _).symm
      _ = (LinearMap.range (Matrix.toEuclideanLin (Uᴴ * X))).maxPrincipalAngle
            (LinearMap.range (Matrix.toEuclideanLin (blockTopId (𝕜 := 𝕜) n k))) :=
        maxPrincipalAngle_congr (hrange_map X) (by rw [hrange_map U₁, hU₁_map])
  rw [hangle_eq]
  have hres := tan_maxPrincipalAngle_range_blockTopId (htop_UX.symm ▸ hZ₁)
  rwa [htop_UX, hbot_UX] at hres

/-- Secant identity `‖(U₁ᴴ * X)⁻¹‖ = (Real.cos θ)⁻¹` when `1 ≤ n`, `X` has orthonormal columns
(`Xᴴ * X = 1`), `U = [U₁, U₂]` is unitary, and `IsUnit (U₁ᴴ * X)`. -/
theorem l2_opNorm_inv_topBlock_eq_inv_cos {n k : ℕ} (hn : 0 < n)
    {U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜} (hU : U ∈ Matrix.unitaryGroup (Fin (n + k)) 𝕜)
    {X : Matrix (Fin (n + k)) (Fin n) 𝕜} (hX : Xᴴ * X = 1)
    (hZ₁ : IsUnit ((U.submatrix id (finSumFinEquiv ∘ Sum.inl))ᴴ * X)) :
    let U₁ : Matrix (Fin (n + k)) (Fin n) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
    let θ : ℝ := (LinearMap.range (Matrix.toEuclideanLin X)).maxPrincipalAngle
      (LinearMap.range (Matrix.toEuclideanLin U₁))
    ‖(U₁ᴴ * X)⁻¹‖ = (Real.cos θ)⁻¹ := by
  dsimp only
  set U₁ : Matrix (Fin (n + k)) (Fin n) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
  set U₂ : Matrix (Fin (n + k)) (Fin k) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inr)
  set Z₁ : Matrix (Fin n) (Fin n) 𝕜 := U₁ᴴ * X
  set Z₂ : Matrix (Fin k) (Fin n) 𝕜 := U₂ᴴ * X
  set M : Matrix (Fin k) (Fin n) 𝕜 := Z₂ * Z₁⁻¹
  set θ : ℝ := (LinearMap.range (Matrix.toEuclideanLin X)).maxPrincipalAngle
    (LinearMap.range (Matrix.toEuclideanLin U₁))
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨_, _, _, hcomp⟩ := unitary_block_cols_props hU
  have hZ_sum : Z₁ᴴ * Z₁ + Z₂ᴴ * Z₂ = 1 := by
    calc
      Z₁ᴴ * Z₁ + Z₂ᴴ * Z₂ = Xᴴ * (U₁ * U₁ᴴ + U₂ * U₂ᴴ) * X := by
        simp only [Z₁, Z₂, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hcomp, Matrix.mul_one, hX]
  have hZ₁_det : IsUnit Z₁.det := (Matrix.isUnit_iff_isUnit_det Z₁).1 hZ₁
  have hZ₁H_det : IsUnit Z₁ᴴ.det := by rw [Matrix.det_conjTranspose]; exact hZ₁_det.star
  have hgram_inv : (Z₁⁻¹)ᴴ * Z₁⁻¹ = 1 + Mᴴ * M := by
    have h1 : (Z₁⁻¹)ᴴ * (Z₁ᴴ * Z₁ + Z₂ᴴ * Z₂) * Z₁⁻¹ = (Z₁⁻¹)ᴴ * 1 * Z₁⁻¹ := by rw [hZ_sum]
    rw [Matrix.mul_one] at h1
    have hleft : (Z₁⁻¹)ᴴ * (Z₁ᴴ * Z₁ + Z₂ᴴ * Z₂) * Z₁⁻¹ = 1 + Mᴴ * M := by
      rw [Matrix.mul_add, Matrix.add_mul]
      have ht1 : (Z₁⁻¹)ᴴ * (Z₁ᴴ * Z₁) * Z₁⁻¹ = 1 := by
        calc
          (Z₁⁻¹)ᴴ * (Z₁ᴴ * Z₁) * Z₁⁻¹ = ((Z₁ᴴ)⁻¹ * Z₁ᴴ) * (Z₁ * Z₁⁻¹) := by
            rw [← Matrix.conjTranspose_nonsing_inv]
            simp only [Matrix.mul_assoc]
          _ = 1 := by
            rw [Matrix.nonsing_inv_mul Z₁ᴴ hZ₁H_det, Matrix.mul_nonsing_inv Z₁ hZ₁_det,
              Matrix.one_mul]
      have ht2 : (Z₁⁻¹)ᴴ * (Z₂ᴴ * Z₂) * Z₁⁻¹ = Mᴴ * M := by
        simp only [M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [ht1, ht2]
    exact h1.symm.trans hleft
  have hnorm_gram : ‖1 + Mᴴ * M‖ = 1 + ‖M‖ ^ 2 := by
    refine le_antisymm ?_ ?_
    · exact (norm_add_le _ _).trans (by
        rw [Matrix.l2_opNorm_conjTranspose_mul_self, pow_two]
        linarith [Matrix.l2_opNorm_one_le (n := Fin n) (𝕜 := 𝕜)])
    · obtain ⟨v, hv, heig, _⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self M
      have h1v : (1 + Mᴴ * M).toEuclideanLin v = ((1 + ‖M‖ ^ 2 : ℝ) : 𝕜) • v := by
        rw [map_add (Matrix.toEuclideanLin (𝕜 := 𝕜)) 1 (Mᴴ * M), LinearMap.add_apply, heig,
          Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
        simp only [RCLike.ofReal_add, RCLike.ofReal_one, add_smul, one_smul]
      have hnorm_v : ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) (1 + Mᴴ * M) v‖ = 1 + ‖M‖ ^ 2 := by
        change ‖(1 + Mᴴ * M).toEuclideanLin v‖ = 1 + ‖M‖ ^ 2
        rw [h1v, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity), hv, mul_one]
      exact hnorm_v ▸ ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (1 + Mᴴ * M)).le_opNorm v).trans_eq
        (by rw [Matrix.l2_opNorm_toEuclideanCLM, hv, mul_one])
  obtain ⟨hθ_lt, htan⟩ := tan_maxPrincipalAngle_range_unitary_cols hU hZ₁
  have hθ_nonneg : 0 ≤ θ := Submodule.maxPrincipalAngle_nonneg _ _
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  have hsec_sq : 1 + ‖M‖ ^ 2 = (Real.cos θ)⁻¹ ^ 2 := by
    have htan_eq : ‖M‖ = Real.tan θ := htan.symm
    rw [htan_eq, Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos_pos.ne'),
      Real.cos_sq_add_sin_sq, one_div, inv_pow]
  have hsq : ‖Z₁⁻¹‖ ^ 2 = (Real.cos θ)⁻¹ ^ 2 := by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, hgram_inv, hnorm_gram, hsec_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr hcos_pos.le)).1 hsq

end BlockTangent

end Papers.arxiv_2503_22652
