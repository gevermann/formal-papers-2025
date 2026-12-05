module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Andrieu, J. M. Sanz-Serna, "On
   the unconventional Hug integrator", arXiv:2502.10199v2, https://arxiv.org/abs/2502.10199v2, DOI:
   https://doi.org/10.1093/imanum/drag027. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Level Manifolds, Jacobians, Orthogonal Projectors, and Hug Reflections

Formalization of Section 2.2 of Andrieu and Sanz-Serna ("On the unconventional Hug integrator",
`arXiv:2502.10199`): for a constraint map `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)`
on an open subdomain `U` where the Jacobian `J(x)` has full row rank (`vecMul` injective,
equivalently `fderiv ℝ f x` surjective / `J(x) * J(x)ᵀ` invertible), we define and study:

- `levelSet`: the level set `ℳ(η) = {y | f y = η}`;
- `jacobianMatrix`: the `m × n` Jacobian matrix `J(x)` representing `fderiv ℝ f x`;
- `tangentSubspace` (`𝒯(x)`) and `normalSubspace` (`𝒩(x)`) (`\eqref{eq:orthogonal}`);
- `jacobianPinv`: the Moore–Penrose inverse `J(x)⁺ = J(x)ᵀ (J(x) J(x)ᵀ)⁻¹` (`\eqref{eq:J+}`);
- `normalProj` (`N(x) = J(x)⁺ J(x)`) (`\eqref{eq:N}`) and `tangentProj` (`T(x) = I - N(x)`)
  (`\eqref{eq:T}`);
- `hugReflect` (`R(x) = I - 2 N(x)`), including the rank-1 hypersurface specialization
  (`\eqref{eq:R}`);
- Algebraic, orthogonality, range/kernel, determinant `det R(x) = (-1)^m`, and isometry properties;
- Openness of the full-row-rank locus for `C¹` constraint maps (`isOpen_hasFullRowRankAt`);
- Non-degenerate instantiation for the bivariate Gaussian `f(x) = -a x₁² - b x₂²` (`a, b > 0`) on
  `{0}ᶜ`.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2502_10199

section Definitions

variable {m n : ℕ}

/-- The level set `ℳ(η) = {y : EuclideanSpace ℝ (Fin n) | f y = η}` of `f` (`§2.2`). -/
def levelSet (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (η : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | f y = η}

theorem levelSet_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (η : EuclideanSpace ℝ (Fin m)) : levelSet f η = {y | f y = η} := rfl

@[simp, grind =]
theorem mem_levelSet_iff (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (η : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ levelSet f η ↔ f y = η := Iff.rfl

/-- Full row rank condition for the Jacobian of `f` at `x`: `fderiv ℝ f x` is surjective (matching
the open-subdomain full-rank assumption in `§2.2`). -/
def HasFullRowRankAt (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  Function.Surjective (fderiv ℝ f x)

theorem hasFullRowRankAt_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFullRowRankAt f x = Function.Surjective (fderiv ℝ f x) := rfl

@[simp, grind =]
theorem hasFullRowRankAt_iff (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFullRowRankAt f x ↔ Function.Surjective (fderiv ℝ f x) := Iff.rfl

/-- The `m × n` Jacobian matrix `J(x)` of `f` at `x` in the standard orthonormal bases
`(EuclideanSpace.basisFun _ ℝ).toBasis`. -/
def jacobianMatrix (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (fderiv ℝ f x).toLinearMap

theorem jacobianMatrix_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix f x = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (fderiv ℝ f x).toLinearMap := rfl

@[simp]
theorem toEuclideanLin_jacobianMatrix (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    (jacobianMatrix f x).toEuclideanLin = (fderiv ℝ f x).toLinearMap := by
  rw [jacobianMatrix_def, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_toMatrix _ _ _

@[grind =]
theorem toEuclideanLin_jacobianMatrix_apply
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) :
    (jacobianMatrix f x).toEuclideanLin v = fderiv ℝ f x v :=
  LinearMap.congr_fun (toEuclideanLin_jacobianMatrix f x) v

theorem jacobianMatrix_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    jacobianMatrix f x i j = fderiv ℝ f x (EuclideanSpace.single j 1) i := by
  have h := congrArg (fun u : EuclideanSpace ℝ (Fin m) ↦ u i)
    (toEuclideanLin_jacobianMatrix_apply f x (EuclideanSpace.single j 1))
  change ((jacobianMatrix f x) *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i = _ at h
  rw [← h]
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.single, PiLp.single_apply]

/-- The tangent subspace `𝒯(x) = {v ∈ ℝⁿ : J(x) v = 0}` (`\eqref{eq:orthogonal}`). -/
def tangentSubspace (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.ker (fderiv ℝ f x).toLinearMap

theorem tangentSubspace_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    tangentSubspace f x = LinearMap.ker (fderiv ℝ f x).toLinearMap := rfl

@[simp, grind =]
theorem mem_tangentSubspace_iff (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) :
    v ∈ tangentSubspace f x ↔ fderiv ℝ f x v = 0 := Iff.rfl

theorem mem_tangentSubspace_iff_mulVec (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) :
    v ∈ tangentSubspace f x ↔ (jacobianMatrix f x) *ᵥ v.ofLp = 0 := by
  rw [mem_tangentSubspace_iff, ← toEuclideanLin_jacobianMatrix_apply]
  change WithLp.toLp 2 ((jacobianMatrix f x) *ᵥ v.ofLp) = 0 ↔ _
  simp [WithLp.toLp_eq_zero]

/-- The normal subspace `𝒩(x) = 𝒯(x)ᗮ` (`§2.2`). -/
def normalSubspace (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (tangentSubspace f x)ᗮ

theorem normalSubspace_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    normalSubspace f x = (tangentSubspace f x)ᗮ := rfl

@[simp, grind =]
theorem mem_normalSubspace_iff (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x w : EuclideanSpace ℝ (Fin n)) :
    w ∈ normalSubspace f x ↔ ∀ v ∈ tangentSubspace f x, ⟪v, w⟫_ℝ = 0 :=
  Submodule.mem_orthogonal (tangentSubspace f x) w

/-- The `n × m` Moore–Penrose inverse `J(x)⁺` (`\eqref{eq:J+}`). -/
def jacobianPinv (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin m) ℝ :=
  (jacobianMatrix f x).pinv

theorem jacobianPinv_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianPinv f x = (jacobianMatrix f x).pinv := rfl

/-- The `n × n` normal orthogonal projector matrix `N(x) = J(x)⁺ J(x)` (`\eqref{eq:N}`). -/
def normalProjMatrix (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  jacobianPinv f x * jacobianMatrix f x

theorem normalProjMatrix_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    normalProjMatrix f x = jacobianPinv f x * jacobianMatrix f x := rfl

/-- The continuous linear normal projector `N(x) : ℝⁿ →L[ℝ] ℝⁿ` (`\eqref{eq:N}`). -/
def normalProj (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (normalProjMatrix f x)

theorem normalProj_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    normalProj f x = Matrix.toEuclideanCLM (𝕜 := ℝ) (normalProjMatrix f x) := rfl

/-- The `n × n` tangential orthogonal projector matrix `T(x) = I - N(x)` (`\eqref{eq:T}`). -/
def tangentProjMatrix (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  1 - normalProjMatrix f x

theorem tangentProjMatrix_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    tangentProjMatrix f x = 1 - normalProjMatrix f x := rfl

/-- The continuous linear tangential projector `T(x) = I - N(x) : ℝⁿ →L[ℝ] ℝⁿ` (`\eqref{eq:T}`). -/
def tangentProj (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - normalProj f x

theorem tangentProj_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    tangentProj f x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - normalProj f x := rfl

/-- The `n × n` Hug reflection matrix `R(x) = I - 2 N(x)` (`§2.2`). -/
def hugReflectMatrix (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (2 : ℝ) • normalProjMatrix f x

theorem hugReflectMatrix_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    hugReflectMatrix f x = 1 - (2 : ℝ) • normalProjMatrix f x := rfl

/-- The continuous linear Hug reflector `R(x) = I - 2 N(x) : ℝⁿ →L[ℝ] ℝⁿ` (`\eqref{eq:R}`). -/
def hugReflect (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - (2 : ℝ) • normalProj f x

theorem hugReflect_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    hugReflect f x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - (2 : ℝ) • normalProj f x := rfl

@[simp]
theorem toEuclideanCLM_tangentProjMatrix (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (tangentProjMatrix f x) = tangentProj f x := by
  rw [tangentProjMatrix_def, tangentProj_def, normalProj_def, map_sub, map_one]
  rfl

@[simp]
theorem toEuclideanCLM_hugReflectMatrix (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (hugReflectMatrix f x) = hugReflect f x := by
  rw [hugReflectMatrix_def, hugReflect_def, normalProj_def, map_sub, map_one, map_smul]
  rfl

@[simp]
theorem normalProj_add_tangentProj (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    normalProj f x + tangentProj f x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  rw [tangentProj_def, add_sub_cancel]

@[simp]
theorem tangentProj_add_normalProj (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    tangentProj f x + normalProj f x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  rw [add_comm, normalProj_add_tangentProj]

theorem tangentProj_apply_add_normalProj_apply
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x w : EuclideanSpace ℝ (Fin n)) :
    tangentProj f x w + normalProj f x w = w := by
  have h := DFunLike.congr_fun (tangentProj_add_normalProj f x) w
  simpa only [add_apply, ContinuousLinearMap.id_apply] using h

theorem hugReflect_eq_tangentProj_sub_normalProj
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    hugReflect f x = tangentProj f x - normalProj f x := by
  rw [hugReflect_def, tangentProj_def, two_smul]
  abel

theorem tangentProj_sub_normalProj_apply
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x w : EuclideanSpace ℝ (Fin n)) :
    (tangentProj f x - normalProj f x) w = tangentProj f x w - normalProj f x w := rfl

end Definitions

section FullRowRankAndAlgebra

variable {m n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {x : EuclideanSpace ℝ (Fin n)}

/-- Full row rank `HasFullRowRankAt f x` is equivalent to
`Function.Injective (jacobianMatrix f x).vecMul`. -/
theorem hasFullRowRankAt_iff_vecMul_injective :
    HasFullRowRankAt f x ↔ Function.Injective (jacobianMatrix f x).vecMul := by
  rw [hasFullRowRankAt_def]
  constructor
  · intro hsurj u₁ u₂ hu
    have hmul : ∀ v : EuclideanSpace ℝ (Fin n),
        dotProduct u₁ ((jacobianMatrix f x) *ᵥ v.ofLp) =
          dotProduct u₂ ((jacobianMatrix f x) *ᵥ v.ofLp) := by
      intro v
      have hu' := congrArg (fun g : Fin n → ℝ ↦ dotProduct g v.ofLp) hu
      simpa only [Matrix.dotProduct_mulVec] using hu'
    ext i
    obtain ⟨v, hv⟩ := hsurj (EuclideanSpace.single i 1)
    have hspec := hmul v
    have hv' : (jacobianMatrix f x) *ᵥ v.ofLp = (EuclideanSpace.single i (1 : ℝ)).ofLp := by
      have hlin := toEuclideanLin_jacobianMatrix_apply f x v
      rw [hv] at hlin
      exact congrArg WithLp.ofLp hlin
    rw [hv'] at hspec
    simpa [PiLp.single_apply, dotProduct] using hspec
  · intro hinj y
    have hrank : (jacobianMatrix f x).rank = Fintype.card (Fin m) :=
      (jacobianMatrix f x).rank_eq_card_iff_vecMul_injective.mpr hinj
    have hunit : IsUnit ((jacobianMatrix f x) * (jacobianMatrix f x)ᴴ) :=
      (isUnit_self_mul_conjTranspose_iff_rank_eq_card (jacobianMatrix f x)).mpr hrank
    have hdet : IsUnit ((jacobianMatrix f x) * (jacobianMatrix f x)ᴴ).det :=
      (isUnit_iff_isUnit_det _).mp hunit
    let u := (jacobianMatrix f x)ᴴ *ᵥ (((jacobianMatrix f x) * (jacobianMatrix f x)ᴴ)⁻¹ *ᵥ y.ofLp)
    refine ⟨WithLp.toLp 2 u, ?_⟩
    rw [← toEuclideanLin_jacobianMatrix_apply]
    apply WithLp.ofLp_injective 2
    change (jacobianMatrix f x) *ᵥ u = y.ofLp
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]

/-- Under `HasFullRowRankAt f x`, the Gram matrix `J(x) J(x)ᵀ` is invertible (`§2.2`). -/
theorem isUnit_jacobianMatrix_mul_transpose (hx : HasFullRowRankAt f x) :
    IsUnit (jacobianMatrix f x * (jacobianMatrix f x)ᵀ) := by
  have hinj := hasFullRowRankAt_iff_vecMul_injective.mp hx
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (isUnit_self_mul_conjTranspose_iff_vecMul_injective (jacobianMatrix f x)).mpr hinj

/-- Full row rank `HasFullRowRankAt f x` is equivalent to invertibility of `J(x) J(x)ᵀ`. -/
theorem hasFullRowRankAt_iff_isUnit_mul_transpose :
    HasFullRowRankAt f x ↔ IsUnit (jacobianMatrix f x * (jacobianMatrix f x)ᵀ) := by
  rw [hasFullRowRankAt_iff_vecMul_injective,
    ← isUnit_self_mul_conjTranspose_iff_vecMul_injective,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- The full-row-rank locus `{x | HasFullRowRankAt f x}` is open when `f` is `C¹` (`§2.2`). -/
theorem isOpen_hasFullRowRankAt (hf : ContDiff ℝ 1 f) :
    IsOpen {x | HasFullRowRankAt f x} := by
  have hcont_fderiv : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hcont_mat : Continuous (jacobianMatrix f) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hev : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        (fderiv ℝ f x (EuclideanSpace.single j 1)) i) := by
      have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
          fderiv ℝ f x (EuclideanSpace.single j 1)) :=
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m))
          (EuclideanSpace.single j 1)).continuous.comp hcont_fderiv
      exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp
        (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap).continuous).comp h1
    simpa only [jacobianMatrix_apply] using hev
  have hcont_det : Continuous (fun x ↦ (jacobianMatrix f x * (jacobianMatrix f x)ᵀ).det) :=
    Continuous.matrix_det (hcont_mat.matrix_mul hcont_mat.matrix_transpose)
  have heq : {x | HasFullRowRankAt f x} =
      (fun x ↦ (jacobianMatrix f x * (jacobianMatrix f x)ᵀ).det) ⁻¹' {0}ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff,
      hasFullRowRankAt_iff_isUnit_mul_transpose, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [heq]
  exact isOpen_compl_singleton.preimage hcont_det

/-- Closed-form Moore–Penrose inverse `J(x)⁺ = J(x)ᵀ (J(x) J(x)ᵀ)⁻¹` (`\eqref{eq:J+}`). -/
theorem jacobianPinv_eq_transpose_mul_inv (hx : HasFullRowRankAt f x) :
    jacobianPinv f x =
      (jacobianMatrix f x)ᵀ * (jacobianMatrix f x * (jacobianMatrix f x)ᵀ)⁻¹ := by
  have hinj := hasFullRowRankAt_iff_vecMul_injective.mp hx
  simpa only [jacobianPinv_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (jacobianMatrix f x).pinv_eq_of_vecMul_injective hinj

/-- Closed-form normal projector matrix `N(x) = J(x)ᵀ (J(x) J(x)ᵀ)⁻¹ J(x)` (`\eqref{eq:N}`). -/
theorem normalProjMatrix_eq_transpose_mul_inv_mul (hx : HasFullRowRankAt f x) :
    normalProjMatrix f x =
      (jacobianMatrix f x)ᵀ * (jacobianMatrix f x * (jacobianMatrix f x)ᵀ)⁻¹ *
        jacobianMatrix f x := by
  rw [normalProjMatrix_def, jacobianPinv_eq_transpose_mul_inv hx]

/-- Right-inverse property `J(x) J(x)⁺ = I` under full row rank. -/
theorem jacobianMatrix_mul_jacobianPinv (hx : HasFullRowRankAt f x) :
    jacobianMatrix f x * jacobianPinv f x = 1 := by
  have hdet : IsUnit (jacobianMatrix f x * (jacobianMatrix f x)ᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_jacobianMatrix_mul_transpose hx)
  rw [jacobianPinv_eq_transpose_mul_inv hx, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet]

/-- Right-inverse linear-map property `Df(x)(J(x)⁺ y) = y`. -/
theorem fderiv_toEuclideanLin_jacobianPinv (hx : HasFullRowRankAt f x)
    (y : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ f x ((jacobianPinv f x).toEuclideanLin y) = y := by
  rw [← toEuclideanLin_jacobianMatrix_apply, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same, jacobianMatrix_mul_jacobianPinv hx, Matrix.toLpLin_one,
    LinearMap.id_apply]

/-- `N(x)` is symmetric (`N(x)ᵀ = N(x)` and `N(x)† = N(x)`). -/
theorem isSymmetric_normalProjMatrix (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    (normalProjMatrix f x).IsHermitian :=
  (jacobianMatrix f x).isHermitian_pinv_mul

@[simp]
theorem transpose_normalProjMatrix (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    (normalProjMatrix f x)ᵀ = normalProjMatrix f x := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (isSymmetric_normalProjMatrix f x).eq

@[simp]
theorem adjoint_normalProj (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    (normalProj f x).adjoint = normalProj f x := by
  rw [normalProj_def, Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial,
    transpose_normalProjMatrix]

@[simp]
theorem adjoint_tangentProj (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    (tangentProj f x).adjoint = tangentProj f x := by
  rw [tangentProj_def, map_sub, ContinuousLinearMap.adjoint_id, adjoint_normalProj]

@[simp]
theorem adjoint_hugReflect (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    (hugReflect f x).adjoint = hugReflect f x := by
  rw [hugReflect_def, map_sub, ContinuousLinearMap.adjoint_id, map_smul, adjoint_normalProj]

theorem isSymmetric_normalProj (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    (normalProj f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric := by
  intro u v
  rw [ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.adjoint_inner_right, adjoint_normalProj]

theorem isSymmetric_tangentProj (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    (tangentProj f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric := by
  intro u v
  rw [ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.adjoint_inner_right, adjoint_tangentProj]

/-- Idempotency `N(x)² = N(x)` (`§2.2`). -/
@[simp]
theorem normalProjMatrix_mul_self (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    normalProjMatrix f x * normalProjMatrix f x = normalProjMatrix f x := by
  rw [normalProjMatrix_def, jacobianPinv_def]
  calc (jacobianMatrix f x).pinv * jacobianMatrix f x *
        ((jacobianMatrix f x).pinv * jacobianMatrix f x)
      = ((jacobianMatrix f x).pinv * jacobianMatrix f x * (jacobianMatrix f x).pinv) *
          jacobianMatrix f x := by simp only [Matrix.mul_assoc]
    _ = (jacobianMatrix f x).pinv * jacobianMatrix f x := by
          rw [Matrix.pinv_mul_self_mul_pinv]

@[simp]
theorem normalProj_comp_self (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    normalProj f x ∘L normalProj f x = normalProj f x := by
  ext v : 1
  rw [ContinuousLinearMap.comp_apply, normalProj_def, Matrix.toEuclideanCLM_apply,
    Matrix.toEuclideanCLM_apply]
  apply WithLp.ofLp_injective 2
  change normalProjMatrix f x *ᵥ (normalProjMatrix f x *ᵥ v.ofLp) = normalProjMatrix f x *ᵥ v.ofLp
  rw [Matrix.mulVec_mulVec, normalProjMatrix_mul_self]

@[simp]
theorem normalProj_apply_normalProj (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) :
    normalProj f x (normalProj f x v) = normalProj f x v :=
  DFunLike.congr_fun (normalProj_comp_self f x) v

/-- Idempotency `T(x)² = T(x)` (`§2.2`). -/
@[simp]
theorem tangentProj_comp_self (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    tangentProj f x ∘L tangentProj f x = tangentProj f x := by
  rw [tangentProj_def, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
    normalProj_comp_self]
  abel

@[simp]
theorem tangentProj_apply_tangentProj (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) :
    tangentProj f x (tangentProj f x v) = tangentProj f x v :=
  DFunLike.congr_fun (tangentProj_comp_self f x) v

/-- Orthogonality `N(x) T(x) = 0` (`§2.2`). -/
@[simp]
theorem normalProj_comp_tangentProj (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    normalProj f x ∘L tangentProj f x = 0 := by
  rw [tangentProj_def, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
    normalProj_comp_self, sub_self]

@[simp]
theorem tangentProj_comp_normalProj (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    tangentProj f x ∘L normalProj f x = 0 := by
  rw [tangentProj_def, ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
    normalProj_comp_self, sub_self]

@[simp]
theorem normalProj_apply_tangentProj (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) :
    normalProj f x (tangentProj f x v) = 0 :=
  DFunLike.congr_fun (normalProj_comp_tangentProj f x) v

@[simp]
theorem tangentProj_apply_normalProj (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) :
    tangentProj f x (normalProj f x v) = 0 :=
  DFunLike.congr_fun (tangentProj_comp_normalProj f x) v

theorem normalProj_mul_tangentProj_inner (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x u v : EuclideanSpace ℝ (Fin n)) :
    ⟪tangentProj f x u, normalProj f x v⟫_ℝ = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_tangentProj,
    tangentProj_apply_normalProj, inner_zero_right]

/-- Matrix forms `N(x) T(x) = 0` and `T(x) N(x) = 0` (`§2.2`). -/
@[simp]
theorem normalProjMatrix_mul_tangentProjMatrix
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    normalProjMatrix f x * tangentProjMatrix f x = 0 := by
  rw [tangentProjMatrix_def, Matrix.mul_sub, Matrix.mul_one, normalProjMatrix_mul_self, sub_self]

@[simp]
theorem tangentProjMatrix_mul_normalProjMatrix
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    tangentProjMatrix f x * normalProjMatrix f x = 0 := by
  rw [tangentProjMatrix_def, Matrix.sub_mul, Matrix.one_mul, normalProjMatrix_mul_self, sub_self]

@[simp]
theorem tangentProjMatrix_mul_self (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    tangentProjMatrix f x * tangentProjMatrix f x = tangentProjMatrix f x := by
  rw [tangentProjMatrix_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, normalProjMatrix_mul_self, Matrix.one_mul]
  abel

/-- `R(x)` is involutive: `R(x)² = I` and `T(x) - N(x)` is self-inverse (`§2.2` & `§5.3`). -/
@[simp]
theorem hugReflect_comp_self (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    hugReflect f x ∘L hugReflect f x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  rw [hugReflect_eq_tangentProj_sub_normalProj, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_sub,
    tangentProj_comp_self, tangentProj_comp_normalProj, normalProj_comp_tangentProj,
    normalProj_comp_self]
  simp only [sub_zero, zero_sub, sub_neg_eq_add, tangentProj_add_normalProj]

@[simp]
theorem hugReflect_apply_hugReflect (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) :
    hugReflect f x (hugReflect f x v) = v := by
  have h := DFunLike.congr_fun (hugReflect_comp_self f x) v
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h

@[simp]
theorem hugReflectMatrix_mul_self (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    hugReflectMatrix f x * hugReflectMatrix f x = 1 := by
  apply Matrix.toEuclideanCLM.injective
  rw [map_mul, map_one]
  change (Matrix.toEuclideanCLM (𝕜 := ℝ) (hugReflectMatrix f x)).comp
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (hugReflectMatrix f x)) =
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  rw [toEuclideanCLM_hugReflectMatrix, hugReflect_comp_self]

/-- `R(x)` preserves inner products and norms, hence is orthogonal / linear isometry equivalence. -/
theorem inner_hugReflect (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x u v : EuclideanSpace ℝ (Fin n)) :
    ⟪hugReflect f x u, hugReflect f x v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_hugReflect, hugReflect_apply_hugReflect]

theorem norm_hugReflect (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) :
    ‖hugReflect f x v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_hugReflect]

theorem isometry_hugReflect (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Isometry (hugReflect f x) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_hugReflect f x)

/-- `hugReflectEquiv f x : ℝⁿ ≃ₗᵢ[ℝ] ℝⁿ` packages `R(x)` as a linear isometry equivalence. -/
def hugReflectEquiv (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := hugReflect f x
  invFun := hugReflect f x
  map_add' := (hugReflect f x).map_add
  map_smul' := (hugReflect f x).map_smul
  left_inv := hugReflect_apply_hugReflect f x
  right_inv := hugReflect_apply_hugReflect f x
  norm_map' := norm_hugReflect f x

@[simp]
theorem hugReflectEquiv_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) :
    hugReflectEquiv f x v = hugReflect f x v := rfl

@[simp]
theorem hugReflectEquiv_symm (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    (hugReflectEquiv f x).symm = hugReflectEquiv f x := rfl

/-- `J(x) N(x) = J(x)` and `J(x) T(x) = 0`. -/
@[simp]
theorem jacobianMatrix_mul_normalProjMatrix
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix f x * normalProjMatrix f x = jacobianMatrix f x := by
  rw [normalProjMatrix_def, jacobianPinv_def, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]

@[simp]
theorem jacobianMatrix_mul_tangentProjMatrix
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix f x * tangentProjMatrix f x = 0 := by
  rw [tangentProjMatrix_def, Matrix.mul_sub, Matrix.mul_one, jacobianMatrix_mul_normalProjMatrix,
    sub_self]

@[simp]
theorem fderiv_normalProj_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ f x (normalProj f x v) = fderiv ℝ f x v := by
  rw [← toEuclideanLin_jacobianMatrix_apply, ← toEuclideanLin_jacobianMatrix_apply, normalProj_def,
    Matrix.toEuclideanCLM_apply, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    jacobianMatrix_mul_normalProjMatrix]

@[simp]
theorem fderiv_tangentProj_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ f x (tangentProj f x v) = 0 := by
  rw [tangentProj_def, sub_apply, ContinuousLinearMap.id_apply, map_sub,
    fderiv_normalProj_apply, sub_self]

/-- Characterization of `𝒯(x)` and `𝒩(x)` via `T(x)` and `N(x)` (`§2.2`). -/
theorem tangentProj_apply_mem_tangentSubspace
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) :
    tangentProj f x v ∈ tangentSubspace f x := by
  rw [mem_tangentSubspace_iff, fderiv_tangentProj_apply]

theorem normalProj_apply_mem_normalSubspace
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) :
    normalProj f x v ∈ normalSubspace f x := by
  rw [mem_normalSubspace_iff]
  intro u hu
  rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_normalProj]
  have hu0 : normalProj f x u = 0 := by
    have hmul : normalProjMatrix f x *ᵥ u.ofLp = 0 := by
      have hju : (jacobianMatrix f x) *ᵥ u.ofLp = 0 :=
        (mem_tangentSubspace_iff_mulVec f x u).mp hu
      rw [normalProjMatrix_def, ← Matrix.mulVec_mulVec, hju, Matrix.mulVec_zero]
    rw [normalProj_def, Matrix.toEuclideanCLM_apply]
    change WithLp.toLp 2 (normalProjMatrix f x *ᵥ u.ofLp) = 0
    rw [hmul]
    rfl
  rw [hu0, inner_zero_left]

theorem mem_tangentSubspace_iff_normalProj_eq_zero
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) :
    v ∈ tangentSubspace f x ↔ normalProj f x v = 0 := by
  constructor
  · intro hv
    have hmul : (jacobianMatrix f x) *ᵥ v.ofLp = 0 :=
      (mem_tangentSubspace_iff_mulVec f x v).mp hv
    rw [normalProj_def, Matrix.toEuclideanCLM_apply]
    change WithLp.toLp 2 (normalProjMatrix f x *ᵥ v.ofLp) = 0
    rw [normalProjMatrix_def, ← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
    rfl
  · intro hv
    rw [mem_tangentSubspace_iff, ← fderiv_normalProj_apply f x v, hv, map_zero]

theorem mem_tangentSubspace_iff_tangentProj_eq_self
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) :
    v ∈ tangentSubspace f x ↔ tangentProj f x v = v := by
  rw [mem_tangentSubspace_iff_normalProj_eq_zero, tangentProj_def,
    sub_apply, ContinuousLinearMap.id_apply, sub_eq_self]

theorem normalProj_eq_starProjection_normalSubspace
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    normalProj f x = (normalSubspace f x).starProjection := by
  ext v : 1
  have hmem : normalProj f x v ∈ normalSubspace f x := normalProj_apply_mem_normalSubspace f x v
  have hortho : v - normalProj f x v ∈ (normalSubspace f x)ᗮ := by
    rw [normalSubspace_def, Submodule.orthogonal_orthogonal]
    have hsub : v - normalProj f x v = tangentProj f x v := rfl
    rw [hsub]
    exact tangentProj_apply_mem_tangentSubspace f x v
  exact (Submodule.eq_starProjection_of_mem_orthogonal hmem hortho).symm

theorem tangentProj_eq_starProjection_tangentSubspace
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    tangentProj f x = (tangentSubspace f x).starProjection := by
  ext v : 1
  rw [tangentProj_def, sub_apply, ContinuousLinearMap.id_apply,
    normalProj_eq_starProjection_normalSubspace, normalSubspace_def,
    Submodule.starProjection_orthogonal_val, sub_sub_cancel]

theorem hugReflect_eq_reflection_tangentSubspace
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    (hugReflect f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      (tangentSubspace f x).reflection.toLinearMap := by
  ext v : 1
  change hugReflect f x v = (tangentSubspace f x).reflection v
  rw [Submodule.reflection_apply, ← tangentProj_eq_starProjection_tangentSubspace,
    hugReflect_eq_tangentProj_sub_normalProj]
  have h := tangentProj_apply_add_normalProj_apply f x v
  rw [sub_apply, two_smul]
  conv_rhs => rw [← h]
  rw [map_add, tangentProj_apply_tangentProj, tangentProj_apply_normalProj, add_zero]
  abel

/-- Determinant of the Hug reflector: `det R(x) = (-1)^m` under `HasFullRowRankAt f x`
(for `m = 1` this is `-1`, and for general `m` it is `(-1)^m`). -/
theorem det_hugReflect (hx : HasFullRowRankAt f x) :
    LinearMap.det (hugReflect f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      (-1 : ℝ) ^ m := by
  rw [hugReflect_eq_reflection_tangentSubspace, Submodule.det_reflection, ← normalSubspace_def]
  have hdim_sum := (tangentSubspace f x).finrank_add_finrank_orthogonal
  have hker_range := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ f x).toLinearMap
  have hrange : LinearMap.range (fderiv ℝ f x).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr hx
  rw [hrange, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hker_range
  rw [finrank_euclideanSpace_fin] at hdim_sum
  change Module.finrank ℝ (tangentSubspace f x) + Module.finrank ℝ (normalSubspace f x) = n
    at hdim_sum
  change m + Module.finrank ℝ (tangentSubspace f x) = n at hker_range
  congr 1
  exact Nat.add_left_cancel (hdim_sum.trans (by rw [add_comm]; exact hker_range.symm))

theorem det_hugReflectMatrix (hx : HasFullRowRankAt f x) :
    (hugReflectMatrix f x).det = (-1 : ℝ) ^ m := by
  have hcoe : (hugReflect f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      (hugReflectMatrix f x).toEuclideanLin := by
    rw [← toEuclideanCLM_hugReflectMatrix]
    exact Matrix.coe_toEuclideanCLM_eq_toEuclideanLin _
  rw [← LinearMap.det_toLpLin 2 (hugReflectMatrix f x), ← Matrix.toEuclideanLin, ← hcoe]
  exact det_hugReflect hx

theorem abs_det_hugReflect (hx : HasFullRowRankAt f x) :
    |LinearMap.det (hugReflect f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| =
      1 := by
  rw [det_hugReflect hx, abs_pow, abs_neg, abs_one, one_pow]

theorem mem_normalSubspace_iff_normalProj_eq_self
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x w : EuclideanSpace ℝ (Fin n)) :
    w ∈ normalSubspace f x ↔ normalProj f x w = w := by
  rw [normalProj_eq_starProjection_normalSubspace, Submodule.starProjection_eq_self_iff]

theorem normalSubspace_eq_range_jacobianPinv (hx : HasFullRowRankAt f x) :
    normalSubspace f x = LinearMap.range (jacobianPinv f x).toEuclideanLin := by
  ext w
  rw [mem_normalSubspace_iff_normalProj_eq_self]
  constructor
  · intro hw
    refine ⟨(jacobianMatrix f x).toEuclideanLin w, ?_⟩
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← normalProjMatrix_def,
      ← Matrix.toEuclideanCLM_apply, ← normalProj_def]
    exact hw
  · rintro ⟨u, rfl⟩
    rw [normalProj_def, Matrix.toEuclideanCLM_apply, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same, normalProjMatrix_def, Matrix.mul_assoc,
      jacobianMatrix_mul_jacobianPinv hx, Matrix.mul_one]

/-- When `m = 1` and `Df(x) ≠ 0`, `hugReflect` reduces to the rank-1 Householder formula
`\eqref{eq:R}`: `R(x) w = w - (2 / ‖∇f(x)‖²) ⟪∇f(x), w⟫ ∇f(x)`. -/
theorem hugReflect_eq_householder_of_finOne
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : HasFullRowRankAt f x)
    (g : EuclideanSpace ℝ (Fin n))
    (hg : ∀ w, (fderiv ℝ f x w) 0 = ⟪g, w⟫_ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    hugReflect f x w = w - ((2 / ‖g‖ ^ 2) * ⟪g, w⟫_ℝ) • g := by
  have hg_ne : g ≠ 0 := by
    intro hg0
    obtain ⟨v, hv⟩ := hx (EuclideanSpace.single 0 1)
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hv
    rw [hg v, hg0, inner_zero_left] at h0
    simp at h0
  have hker : tangentSubspace f x = (ℝ ∙ g)ᗮ := by
    ext v
    rw [mem_tangentSubspace_iff, Submodule.mem_orthogonal_singleton_iff_inner_left,
      real_inner_comm]
    constructor
    · intro hv
      rw [← hg v, hv]
      rfl
    · intro hv
      ext i
      fin_cases i
      change (fderiv ℝ f x v).ofLp 0 = 0
      rw [hg v, hv]
  have hnorm_sub : normalSubspace f x = ℝ ∙ g := by
    rw [normalSubspace_def, hker, Submodule.orthogonal_orthogonal]
  have hproj : normalProj f x w = (⟪g, w⟫_ℝ / ‖g‖ ^ 2) • g := by
    rw [normalProj_eq_starProjection_normalSubspace, hnorm_sub,
      Submodule.starProjection_singleton, div_eq_inv_mul, mul_comm]
    push_cast
    rfl
  rw [hugReflect_def, sub_apply, ContinuousLinearMap.id_apply, smul_apply, hproj, smul_smul]
  congr 2
  ring

end FullRowRankAndAlgebra

section BivariateGaussianExample

/-- Bivariate Gaussian log-density `f(x) = -a x₁² - b x₂²` (`Example 2`, `§3.4`). -/
def gaussianLogDensity (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ -(a * x 0 ^ 2 + b * x 1 ^ 2)

theorem gaussianLogDensity_def (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianLogDensity a b x = WithLp.toLp 2 fun _ : Fin 1 ↦ -(a * x 0 ^ 2 + b * x 1 ^ 2) := rfl

@[simp, grind =]
theorem gaussianLogDensity_apply (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    gaussianLogDensity a b x i = -(a * x 0 ^ 2 + b * x 1 ^ 2) := rfl

/-- Explicit Fréchet derivative of `gaussianLogDensity a b`. -/
theorem hasFDerivAt_gaussianLogDensity (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (gaussianLogDensity a b)
      ((ContinuousLinearMap.toSpanSingleton ℝ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))).comp
        ((-2 * a * x 0) • ContinuousLinearMap.proj (R := ℝ) 0 ∘L
            (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap +
         (-2 * b * x 1) • ContinuousLinearMap.proj (R := ℝ) 1 ∘L
            (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap)) x := by
  have hpi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(a * y 0 ^ 2 + b * y 1 ^ 2))
      ((-2 * a * x 0) • ContinuousLinearMap.proj (R := ℝ) 0 ∘L
          (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap +
       (-2 * b * x 1) • ContinuousLinearMap.proj (R := ℝ) 1 ∘L
          (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap) x := by
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
          (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap).hasFDerivAt
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
          (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap).hasFDerivAt
    have hsq0 := (h0.pow 2).const_mul a
    have hsq1 := (h1.pow 2).const_mul b
    convert (hsq0.add hsq1).neg using 1
    ext v
    simp [mul_assoc, mul_comm]
    ring
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.toSpanSingleton ℝ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
  have hL : HasFDerivAt L L (-(a * x 0 ^ 2 + b * x 1 ^ 2)) := L.hasFDerivAt
  have hcomp : HasFDerivAt (fun y ↦ L (-(a * y 0 ^ 2 + b * y 1 ^ 2)))
      (L.comp ((-2 * a * x 0) • ContinuousLinearMap.proj (R := ℝ) 0 ∘L
          (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap +
       (-2 * b * x 1) • ContinuousLinearMap.proj (R := ℝ) 1 ∘L
          (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap)) x := by
    simpa [Function.comp_def] using hL.comp x hpi
  have heq : (fun y ↦ L (-(a * y 0 ^ 2 + b * y 1 ^ 2))) = gaussianLogDensity a b := by
    ext y i
    fin_cases i
    simp [L, gaussianLogDensity]
  rw [heq] at hcomp
  exact hcomp

theorem fderiv_gaussianLogDensity_apply (a b : ℝ) (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (gaussianLogDensity a b) x v 0 = -2 * a * x 0 * v 0 - 2 * b * x 1 * v 1 := by
  have hder := (hasFDerivAt_gaussianLogDensity a b x).fderiv
  rw [hder]
  simp [sub_eq_add_neg]

/-- Non-degenerate intended-domain verification: for `a > 0`, `b > 0`, and `x ≠ 0`, the bivariate
Gaussian constraint `gaussianLogDensity a b` has full row rank (`§3.4`). -/
theorem hasFullRowRankAt_gaussianLogDensity {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasFullRowRankAt (gaussianLogDensity a b) x := by
  intro y
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hdenom : 4 * a ^ 2 * x 0 ^ 2 + 4 * b ^ 2 * x 1 ^ 2 ≠ 0 := by
    rcases hne with hx0 | hx1
    · have : 0 < 4 * a ^ 2 * x 0 ^ 2 := by positivity
      have : 0 ≤ 4 * b ^ 2 * x 1 ^ 2 := by positivity
      linarith
    · have : 0 ≤ 4 * a ^ 2 * x 0 ^ 2 := by positivity
      have : 0 < 4 * b ^ 2 * x 1 ^ 2 := by positivity
      linarith
  let c : ℝ := y 0 / (4 * a ^ 2 * x 0 ^ 2 + 4 * b ^ 2 * x 1 ^ 2)
  refine ⟨WithLp.toLp 2 ![(-2 * a * x 0) * c, (-2 * b * x 1) * c], ?_⟩
  ext i
  fin_cases i
  change (fderiv ℝ (gaussianLogDensity a b) x
    (WithLp.toLp 2 ![(-2 * a * x 0) * c, (-2 * b * x 1) * c])) 0 = y 0
  rw [fderiv_gaussianLogDensity_apply]
  have hx0' : (WithLp.toLp 2 ![(-2 * a * x 0) * c, (-2 * b * x 1) * c] :
      EuclideanSpace ℝ (Fin 2)) 0 = (-2 * a * x 0) * c := rfl
  have hx1' : (WithLp.toLp 2 ![(-2 * a * x 0) * c, (-2 * b * x 1) * c] :
      EuclideanSpace ℝ (Fin 2)) 1 = (-2 * b * x 1) * c := rfl
  rw [hx0', hx1']
  calc -2 * a * x 0 * (-2 * a * x 0 * c) - 2 * b * x 1 * (-2 * b * x 1 * c)
      = (4 * a ^ 2 * x 0 ^ 2 + 4 * b ^ 2 * x 1 ^ 2) * c := by ring
    _ = y 0 := mul_div_cancel₀ _ hdenom

end BivariateGaussianExample

end Papers.arxiv_2502_10199
