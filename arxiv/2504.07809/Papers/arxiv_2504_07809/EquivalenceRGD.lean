module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alban Bloor Riley, Marcus Webb, Michael L.
   Baker, "A Riemannian Gradient Descent Method for the Least Squares Inverse Eigenvalue
   Problem", arXiv:2504.07809, https://arxiv.org/abs/2504.07809v1, DOI:
   https://doi.org/10.1007/s10543-026-01113-z. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07809.GlobalConvergence
public import Papers.arxiv_2504_07809.RiemannianManifoldGD
public import Papers.arxiv_2504_07809.SmoothEigenvalue

/-!
# Equivalence of Lift and Projection with Riemannian Gradient Descent

Integrates the Lift and Projection algorithm (`LiftProjection`), induced Riemannian metrics on
immersed submanifolds (`RiemannianManifoldGD`), simple-eigenvalue Hadamard variations
(`SmoothEigenvalue`), and Loewner Hessian bounds (`GlobalConvergence`) to establish Theorems 1.1
and 1.2 and Corollary 4.2 of Bloor Riley, Webb, and Baker (`arXiv:2504.07809v1`).

## Main declarations

- `frobeniusSpaceEquiv`, `affineMatrixVec`, `affineMatrix_contDiff`,
  `affineMatrixVec_contDiff`, `fderiv_affineMatrixVec_apply`, `fderiv_affineMatrixVec_injective`:
  isometric Frobenius identification and smooth immersion property of `x ↦ A(x)`.
- `inducedMetric_affineMatrix_inner`, `adjoint_comp_fderiv_affineMatrix_apply`,
  `inducedGradientNormed_affineMatrix_eq_gramMatrix_inv`: pullback Riemannian metric
  `g^A(u, v) = uᵀ B v`, Gram operator `DA(x)* DA(x) = B`, and `∇_{g^A} F(x) = B⁻¹ ∇F(x)`.
- `inducedGradientNormed_objective_eq_gramMatrix_inv_algGrad`, `rgdStep_objective_eq_rgdLpStep`,
  `lpStep_eq_rgdStep`, `lpIterate_eq_rgdStep_optimalPerm`: Theorem 1.1,
  proving three-way equivalence of LP, RGD LP, and RGD on `(ℝ^ℓ, g^A)`.
- `objective_rgdLpStep_descent`, `reducedObjective_rgdLpStep_descent`,
  `objective_rgdLpStep_strict_descent`, `objective_doubled_step_descent`,
  `lpIterate_global_convergence`: Theorem 1.2 and
  Corollary 4.2 (`main.tex:503`) on `objective` and `reducedObjective`.

## Source correspondence

- Section 3.2 (`main.tex:397-415`), `\label{thrm. LP is RGD}`:
  `frobeniusSpaceEquiv`, `affineMatrixVec`, `affineMatrixVec_contDiff`,
  `fderiv_affineMatrixVec_injective`, `inducedMetric_affineMatrix_inner`,
  `adjoint_comp_fderiv_affineMatrix_apply`, `inducedGradientNormed_affineMatrix_eq_gramMatrix_inv`,
  `inducedGradientNormed_objective_eq_gramMatrix_inv_algGrad`, `rgdStep_objective_eq_rgdLpStep`,
  `lpStep_eq_rgdStep`, `lpIterate_eq_rgdStep_optimalPerm`.
- `\label{thrm. Global convergence of RGD LP}` (`main.tex:78-84`, `main.tex:485-501`):
  `objective_rgdLpStep_descent`, `reducedObjective_rgdLpStep_descent`,
  `objective_rgdLpStep_strict_descent`, `lpIterate_global_convergence`.
- Section 4 Corollary (`main.tex:503-517`): `objective_doubled_step_descent`.

## Formalization Notes

None.
-/

@[expose] public section
open Bundle
open scoped ContDiff Manifold Matrix Matrix.Norms.Frobenius InnerProductSpace Topology
noncomputable section

namespace Papers.arxiv_2504_07809

/-! ### Section 3.2: Immersion Property and Pullback Metric of `affineMatrix` -/

section AffineImmersion
variable {n ℓ : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ) (A : Fin ℓ → Matrix (Fin n) (Fin n) ℝ)

private def linearMatrixLinear :
    EuclideanSpace ℝ (Fin ℓ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun := linearMatrix A
  map_add' := linearMatrix_add A
  map_smul' c v := linearMatrix_smul A c v

private def linearMatrixCLM :
    EuclideanSpace ℝ (Fin ℓ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toLinearMap := linearMatrixLinear A
  cont := LinearMap.continuous_of_finiteDimensional (linearMatrixLinear A)

/-- The affine matrix parametrization `x ↦ A₀ + ∑ i, x_i • A_i` is `C^∞`. -/
theorem affineMatrix_contDiff : ContDiff ℝ ∞ (affineMatrix A₀ A) := by
  have heq : affineMatrix A₀ A = fun x ↦ A₀ + linearMatrixCLM A x :=
    funext fun x ↦ affineMatrix_eq_add_linearMatrix A₀ A x
  rw [heq]
  exact contDiff_const.add (linearMatrixCLM A).contDiff

/-- Linear equivalence identifying `Matrix (Fin n) (Fin n) ℝ` equipped with the Frobenius inner
product with `EuclideanSpace ℝ (Fin n × Fin n)`. -/
def frobeniusSpaceEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin n) where
  toFun X := WithLp.toLp 2 fun p : Fin n × Fin n ↦ X p.1 p.2
  invFun v := Matrix.of fun i j ↦ v (i, j)
  left_inv X := by ext i j; rfl
  right_inv v := by ext ⟨i, j⟩; rfl
  map_add' X Y := by ext ⟨i, j⟩; rfl
  map_smul' c X := by ext ⟨i, j⟩; rfl

@[simp, grind =] theorem frobeniusSpaceEquiv_apply (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n × Fin n) : frobeniusSpaceEquiv n X p = X p.1 p.2 := rfl

/-- `frobeniusSpaceEquiv n` preserves inner products (`⟪X, Y⟫_F = ⟪vec(X), vec(Y)⟫_ℝ`). -/
@[simp, grind =] theorem inner_frobeniusSpaceEquiv (n : ℕ)
    (X Y : Matrix (Fin n) (Fin n) ℝ) :
    ⟪frobeniusSpaceEquiv n X, frobeniusSpaceEquiv n Y⟫_ℝ = ⟪X, Y⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

/-- Affine matrix immersion `x ↦ frobeniusSpaceEquiv n (A(x))` into
`EuclideanSpace ℝ (Fin n × Fin n)`. -/
def affineMatrixVec (x : EuclideanSpace ℝ (Fin ℓ)) : EuclideanSpace ℝ (Fin n × Fin n) :=
  frobeniusSpaceEquiv n (affineMatrix A₀ A x)

theorem affineMatrixVec_def (x : EuclideanSpace ℝ (Fin ℓ)) :
    affineMatrixVec A₀ A x = frobeniusSpaceEquiv n (affineMatrix A₀ A x) := rfl

private def linearMatrixVecLinear :
    EuclideanSpace ℝ (Fin ℓ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
  (frobeniusSpaceEquiv n).toLinearMap.comp (linearMatrixLinear A)

private def linearMatrixVecCLM :
    EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n) where
  toLinearMap := linearMatrixVecLinear A
  cont := LinearMap.continuous_of_finiteDimensional (linearMatrixVecLinear A)

/-- The vectorized affine matrix map `affineMatrixVec A₀ A` is `C^∞`. -/
theorem affineMatrixVec_contDiff : ContDiff ℝ ∞ (affineMatrixVec A₀ A) := by
  have heq : affineMatrixVec A₀ A =
      fun x ↦ frobeniusSpaceEquiv n A₀ + linearMatrixVecCLM A x := by
    ext x ⟨i, j⟩
    simp [affineMatrixVec_def, linearMatrixVecCLM, linearMatrixVecLinear, linearMatrixLinear,
      affineMatrix_eq_add_linearMatrix]
  rw [heq]
  exact contDiff_const.add (linearMatrixVecCLM A).contDiff

/-- The Fréchet derivative of `affineMatrixVec A₀ A` at `x` in direction `v` is
`frobeniusSpaceEquiv n (linearMatrix A v)`. -/
@[simp, grind =] theorem fderiv_affineMatrixVec_apply (x v : EuclideanSpace ℝ (Fin ℓ)) :
    fderiv ℝ (affineMatrixVec A₀ A) x v = frobeniusSpaceEquiv n (linearMatrix A v) := by
  have heq : affineMatrixVec A₀ A =
      fun y ↦ frobeniusSpaceEquiv n A₀ + linearMatrixVecCLM A y := by
    ext y ⟨i, j⟩
    simp [affineMatrixVec_def, linearMatrixVecCLM, linearMatrixVecLinear, linearMatrixLinear,
      affineMatrix_eq_add_linearMatrix]
  have hfd : HasFDerivAt (affineMatrixVec A₀ A) (linearMatrixVecCLM A) x := by
    rw [heq]
    exact ((hasFDerivAt_const (frobeniusSpaceEquiv n A₀) x).add
      (linearMatrixVecCLM A).hasFDerivAt).congr_fderiv (zero_add (linearMatrixVecCLM A))
  rw [hfd.fderiv]; rfl

/-- When `A₁, ..., A_ℓ` are linearly independent over `ℝ`, `affineMatrixVec A₀ A` is an immersion:
its Fréchet derivative is injective at every `x`. -/
theorem fderiv_affineMatrixVec_injective {A : Fin ℓ → Matrix (Fin n) (Fin n) ℝ}
    (hli : LinearIndependent ℝ A) (x : EuclideanSpace ℝ (Fin ℓ)) :
    Function.Injective (fderiv ℝ (affineMatrixVec A₀ A) x) := by
  intro u v huv
  rw [fderiv_affineMatrixVec_apply, fderiv_affineMatrixVec_apply] at huv
  have hlin : linearMatrix A u = linearMatrix A v := (frobeniusSpaceEquiv n).injective huv
  have hsub : linearMatrix A (u - v) = 0 := by rw [linearMatrix_sub, hlin, sub_self]
  ext i
  have hcoord := Fintype.linearIndependent_iff.mp hli (fun j ↦ (u - v) j) hsub i
  simp only [PiLp.sub_apply, sub_eq_zero] at hcoord
  exact hcoord

/-- The Riemannian metric `g^A` induced on `ℝ^ℓ` by `affineMatrixVec A₀ A` from the Frobenius
inner product equals `⟪u, B v⟫_ℝ = uᵀ B v`. -/
theorem inducedMetric_affineMatrix_inner {A : Fin ℓ → Matrix (Fin n) (Fin n) ℝ}
    (hli : LinearIndependent ℝ A) (x : EuclideanSpace ℝ (Fin ℓ))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ)) x) :
    (inducedMetric
        ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n × Fin n))).ofLE (m := ∞) le_top)
        (affineMatrixVec A₀ A)
        (by simpa using (affineMatrixVec_contDiff A₀ A).contMDiff)
        (fun z ↦ by
          rw [mfderiv_eq_fderiv]; exact fderiv_affineMatrixVec_injective A₀ hli z)).inner
        x u v =
      ⟪NormedSpace.fromTangentSpace x u,
        (gramMatrix A).toEuclideanLin (NormedSpace.fromTangentSpace x v)⟫_ℝ := by
  rw [inducedMetric_inner, Bundle.ContMDiffRiemannianMetric.ofLE_inner]
  have hinner : ∀ (Y : EuclideanSpace ℝ (Fin n × Fin n))
      (p q : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n × Fin n)) Y),
      (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n × Fin n))).inner Y p q =
        ⟪NormedSpace.fromTangentSpace Y p, NormedSpace.fromTangentSpace Y q⟫_ℝ := fun _ _ _ ↦ rfl
  have hmfd : ∀ w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ)) x,
      NormedSpace.fromTangentSpace (affineMatrixVec A₀ A x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ))
          𝓘(ℝ, EuclideanSpace ℝ (Fin n × Fin n)) (affineMatrixVec A₀ A) x w) =
        fderiv ℝ (affineMatrixVec A₀ A) x (NormedSpace.fromTangentSpace x w) := fun w ↦ by
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [hinner, hmfd u, hmfd v, fderiv_affineMatrixVec_apply, fderiv_affineMatrixVec_apply,
    inner_frobeniusSpaceEquiv, inner_gramMatrix_eq_frobenius_inner]

/-- Normal-operator identity `DA(x)* DA(x) = B` on `EuclideanSpace ℝ (Fin ℓ)`. -/
@[grind =] theorem adjoint_comp_fderiv_affineMatrix_apply
    (x v : EuclideanSpace ℝ (Fin ℓ)) :
    ((fderiv ℝ (affineMatrixVec A₀ A) x).adjoint.comp (fderiv ℝ (affineMatrixVec A₀ A) x)) v =
      (gramMatrix A).toEuclideanLin v := by
  apply ext_inner_left ℝ; intro u
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    fderiv_affineMatrixVec_apply, fderiv_affineMatrixVec_apply,
    inner_frobeniusSpaceEquiv, inner_gramMatrix_eq_frobenius_inner]

/-- Pullback Riemannian gradient identity `∇_{g^A} F(x) = B⁻¹ ∇F(x)` for any function
`F : EuclideanSpace ℝ (Fin ℓ) → ℝ`. -/
theorem inducedGradientNormed_affineMatrix_eq_gramMatrix_inv
    {A : Fin ℓ → Matrix (Fin n) (Fin n) ℝ} (hli : LinearIndependent ℝ A)
    (F : EuclideanSpace ℝ (Fin ℓ) → ℝ) (x : EuclideanSpace ℝ (Fin ℓ)) :
    inducedGradientNormed (affineMatrixVec A₀ A) (affineMatrixVec_contDiff A₀ A)
        (fderiv_affineMatrixVec_injective A₀ hli) F x =
      (gramMatrix A)⁻¹.toEuclideanLin (gradient F x) := by
  have hadj := adjoint_comp_fderiv_inducedGradientNormed (affineMatrixVec A₀ A)
    (affineMatrixVec_contDiff A₀ A) (fderiv_affineMatrixVec_injective A₀ hli) F x
  rw [adjoint_comp_fderiv_affineMatrix_apply] at hadj
  have hmul := congrArg (gramMatrix A)⁻¹.toEuclideanLin hadj
  change (Matrix.toLpLin 2 2 (gramMatrix A)⁻¹ ∘ₗ Matrix.toLpLin 2 2 (gramMatrix A))
      (inducedGradientNormed (affineMatrixVec A₀ A) (affineMatrixVec_contDiff A₀ A)
        (fderiv_affineMatrixVec_injective A₀ hli) F x) =
    (gramMatrix A)⁻¹.toEuclideanLin (gradient F x) at hmul
  rw [← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul _ (isUnit_det_gramMatrix hli),
    Matrix.toLpLin_one, LinearMap.id_apply] at hmul
  exact hmul

end AffineImmersion

/-! ### Section 1 & Section 3.2: Theorem 1.1 (`LP = RGD LP = RGD`) -/

section Theorem11
variable {n ℓ : ℕ} {A₀ : Matrix (Fin n) (Fin n) ℝ} {A : Fin ℓ → Matrix (Fin n) (Fin n) ℝ}
  (hA₀ : A₀.IsHermitian) (hA : ∀ i, (A i).IsHermitian) {m : ℕ} (hmn : m ≤ n)
  (lamStar : Fin m → ℝ)

/-- At any point `x` where the `m` matched eigenvalues of `A(x)` are simple, the Riemannian
gradient `∇_{g^A} F(x, ρ)` equals `B⁻¹ (J_r(x)ᵀ r(x, ρ))`. -/
theorem inducedGradientNormed_objective_eq_gramMatrix_inv_algGrad
    (hli : LinearIndependent ℝ A) (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrderedEigenbasis (affineMatrix A₀ A x) (isHermitian_affineMatrix hA₀ hA x) ρ Q)
    (hsimp : ∀ i : Fin m,
      IsSimpleEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn i))) :
    inducedGradientNormed (affineMatrixVec A₀ A) (affineMatrixVec_contDiff A₀ A)
        (fderiv_affineMatrixVec_injective A₀ hli)
        (fun y ↦ objective hA₀ hA hmn lamStar y ρ) x =
      (gramMatrix A)⁻¹.toEuclideanLin
        (algGrad hA₀ hA hmn lamStar x ρ (firstCols hmn Q)) := by
  rw [inducedGradientNormed_affineMatrix_eq_gramMatrix_inv A₀ hli,
    gradient_objective_eq_algGrad hA₀ hA hmn lamStar x hQ hsimp]

/-- One step of Riemannian gradient descent `rgdStep` on `(ℝ^ℓ, g^A)` applied to `F(·, ρ)` agrees
with the gradient-formulated Lift and Projection update `rgdLpStep`. -/
theorem rgdStep_objective_eq_rgdLpStep
    (hli : LinearIndependent ℝ A) (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrderedEigenbasis (affineMatrix A₀ A x) (isHermitian_affineMatrix hA₀ hA x) ρ Q)
    (hsimp : ∀ i : Fin m,
      IsSimpleEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn i))) :
    rgdStep (affineMatrixVec A₀ A) (affineMatrixVec_contDiff A₀ A)
        (fderiv_affineMatrixVec_injective A₀ hli)
        (fun y ↦ objective hA₀ hA hmn lamStar y ρ) x =
      rgdLpStep hA₀ hA hmn lamStar x ρ (firstCols hmn Q) := by
  rw [rgdStep_def, inducedGradientNormed_objective_eq_gramMatrix_inv_algGrad
    hA₀ hA hmn lamStar hli x ρ hQ hsimp, rgdLpStep_def]

/-- **Theorem 1.1 (`\label{thrm. LP is RGD}`, one-step form)**: the Lift and Projection step
`projStep ∘ liftMatrix` equals the Riemannian gradient descent step `rgdStep` on `ℝ^ℓ` equipped
with the metric `g^A` induced by `affineMatrixVec A₀ A`. -/
theorem lpStep_eq_rgdStep
    (hli : LinearIndependent ℝ A) (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrderedEigenbasis (affineMatrix A₀ A x) (isHermitian_affineMatrix hA₀ hA x) ρ Q)
    (hsimp : ∀ i : Fin m,
      IsSimpleEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn i))) :
    projStep A₀ A
        (liftMatrix (isHermitian_affineMatrix hA₀ hA x) hmn lamStar ρ Q) =
      rgdStep (affineMatrixVec A₀ A) (affineMatrixVec_contDiff A₀ A)
        (fderiv_affineMatrixVec_injective A₀ hli)
        (fun y ↦ objective hA₀ hA hmn lamStar y ρ) x := by
  rw [projStep_liftMatrix_eq_rgdLpStep hA₀ hA hli hmn lamStar x ρ hQ,
    rgdStep_objective_eq_rgdLpStep hA₀ hA hmn lamStar hli x ρ hQ hsimp]

/-- **Theorem 1.1 (`\label{thrm. LP is RGD}`, iterate equivalence)**: along any trajectory where
the `m` matched eigenvalues of `A(x^k)` remain simple, the iterates of Lift and Projection
(`lpIterate`) coincide with both `rgdLpIterate` and Riemannian gradient descent updates `rgdStep`
with respect to the pullback metric `g^A`. -/
theorem lpIterate_eq_rgdStep_optimalPerm
    (hli : LinearIndependent ℝ A) (x₀ : EuclideanSpace ℝ (Fin ℓ)) (k : ℕ)
    (hsimp : ∀ i : Fin m,
      IsSimpleEig
        (isHermitian_affineMatrix hA₀ hA (lpIterate hA₀ hA hmn lamStar x₀ k))
        (optimalPerm hA₀ hA hmn lamStar
          (lpIterate hA₀ hA hmn lamStar x₀ k) (Fin.castLE hmn i))) :
    let xk := lpIterate hA₀ hA hmn lamStar x₀ k
    let ρk := optimalPerm hA₀ hA hmn lamStar xk
    lpIterate hA₀ hA hmn lamStar x₀ (k + 1) =
      rgdStep (affineMatrixVec A₀ A) (affineMatrixVec_contDiff A₀ A)
        (fderiv_affineMatrixVec_injective A₀ hli)
        (fun y ↦ objective hA₀ hA hmn lamStar y ρk) xk := by
  dsimp only
  set xk := lpIterate hA₀ hA hmn lamStar x₀ k
  set ρk := optimalPerm hA₀ hA hmn lamStar xk
  rw [lpIterate_succ]
  exact lpStep_eq_rgdStep hA₀ hA hmn lamStar hli xk ρk
    (isOrderedEigenbasis_orderedEigenbasis
      (affineMatrix A₀ A xk) (isHermitian_affineMatrix hA₀ hA xk) ρk)
    hsimp

end Theorem11

/-! ### Section 1 & Section 4: Theorem 1.2 and Corollary 4.2 on `objective` -/

section Theorem12
variable {n ℓ : ℕ} {A₀ : Matrix (Fin n) (Fin n) ℝ} {A : Fin ℓ → Matrix (Fin n) (Fin n) ℝ}
  (hA₀ : A₀.IsHermitian) (hA : ∀ i, (A i).IsHermitian) {m : ℕ} (hmn : m ≤ n)
  (lamStar : Fin m → ℝ)

private lemma hasDerivAt_objective_line_zero (x p : EuclideanSpace ℝ (Fin ℓ))
    (ρ : Equiv.Perm (Fin n)) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrderedEigenbasis (affineMatrix A₀ A x) (isHermitian_affineMatrix hA₀ hA x) ρ Q)
    (hsimp : ∀ i : Fin m,
      IsSimpleEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn i))) :
    HasDerivAt (fun t : ℝ ↦ objective hA₀ hA hmn lamStar (x + t • p) ρ)
      ⟪algGrad hA₀ hA hmn lamStar x ρ (firstCols hmn Q), p⟫_ℝ 0 := by
  set F : EuclideanSpace ℝ (Fin ℓ) → ℝ := fun y ↦ objective hA₀ hA hmn lamStar y ρ
  have hF_diff : DifferentiableAt ℝ F x := by
    have hsum_diff : ∀ i : Fin m, DifferentiableAt ℝ
        (fun y ↦ (1 / 2 : ℝ) *
          (orderedEig (isHermitian_affineMatrix hA₀ hA y) (ρ (Fin.castLE hmn i)) -
            lamStar i) ^ 2) x := fun i ↦ by
      have hq_eig := hQ.toEuclideanLin_colVec (Fin.castLE hmn i)
      have hq_norm : ⟪colVec Q (Fin.castLE hmn i), colVec Q (Fin.castLE hmn i)⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, (orthonormal_colVec hQ.1).1 (Fin.castLE hmn i), one_pow]
      have hf :=
        (hasFDerivAt_orderedEig_affineMatrix hA₀ hA x (hsimp i) hq_eig hq_norm).sub_const
          (lamStar i)
      have hsq : HasFDerivAt
          (fun y ↦ (1 / 2 : ℝ) *
            (orderedEig (isHermitian_affineMatrix hA₀ hA y) (ρ (Fin.castLE hmn i)) -
              lamStar i) ^ 2)
          ((1 / 2 : ℝ) •
            ((orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn i)) -
                lamStar i) •
              (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin ℓ))
                (WithLp.toLp 2 fun r : Fin ℓ ↦
                  ⟪colVec Q (Fin.castLE hmn i),
                    (A r).toEuclideanLin (colVec Q (Fin.castLE hmn i))⟫_ℝ)) +
            (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn i)) -
                lamStar i) •
              (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin ℓ))
                (WithLp.toLp 2 fun r : Fin ℓ ↦
                  ⟪colVec Q (Fin.castLE hmn i),
                    (A r).toEuclideanLin (colVec Q (Fin.castLE hmn i))⟫_ℝ)))) x := by
        convert (hf.mul hf).const_mul (1 / 2 : ℝ) using 1
        ext y; simp [sq]
      exact hsq.differentiableAt
    have heq : F = fun y ↦ ∑ i : Fin m, (1 / 2 : ℝ) *
        (orderedEig (isHermitian_affineMatrix hA₀ hA y) (ρ (Fin.castLE hmn i)) -
          lamStar i) ^ 2 :=
      funext fun y ↦ by dsimp only [F]; rw [objective_eq_half_sum_sq, Finset.mul_sum]
    rw [heq]
    exact DifferentiableAt.fun_sum fun i _ ↦ hsum_diff i
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • p) p 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add x
  have hx0 : x + (0 : ℝ) • p = x := by simp
  have hfd_x0 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • p) := by
    rw [hx0]; exact hF_diff.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ F (x + t • p)) (fderiv ℝ F x p) 0 := by
    have h := hfd_x0.comp_hasDerivAt 0 hline
    simpa [Function.comp_def] using h
  have hgrad_inner : fderiv ℝ F x p =
      ⟪algGrad hA₀ hA hmn lamStar x ρ (firstCols hmn Q), p⟫_ℝ := by
    rw [← gradient_objective_eq_algGrad hA₀ hA hmn lamStar x hQ hsimp,
      ← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  rwa [hgrad_inner] at hcomp

private lemma deriv_deriv_shift_zero (g : ℝ → ℝ) (t : ℝ) :
    deriv (deriv g) t = deriv (deriv (fun s : ℝ ↦ g (t + s))) 0 := by
  have h1 : ∀ u : ℝ, deriv g (t + u) = deriv (fun s : ℝ ↦ g (t + s)) u := fun u ↦ by
    rw [← deriv_comp_const_add g t u]
  have hfun : (fun u : ℝ ↦ deriv g (t + u)) = deriv (fun s : ℝ ↦ g (t + s)) := funext h1
  have h2 : deriv (deriv g) (t + 0) = deriv (fun u : ℝ ↦ deriv g (t + u)) 0 :=
    (deriv_comp_const_add (deriv g) t 0).symm
  simpa only [add_zero, hfun] using h2

private lemma inner_fullObjectiveHessian_self_eq_sum_erase
    (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin ℓ)) :
    ⟪v, (fullObjectiveHessian hA₀ hA hmn lamStar x ρ Q).toEuclideanLin v⟫_ℝ =
      ‖(jacobianMatrix A (firstCols hmn Q)).toEuclideanLin v‖ ^ 2 +
        2 * ∑ k : Fin m, residual hA₀ hA hmn lamStar x ρ k *
          ∑ t ∈ Finset.univ.erase (Fin.castLE hmn k),
            ⟪colVec Q t, (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ ^ 2 /
              (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
                orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ t)) := by
  set Jr := jacobianMatrix A (firstCols hmn Q)
  set r := residual hA₀ hA hmn lamStar x ρ
  set hAx := isHermitian_affineMatrix hA₀ hA x
  have hsplit : ⟪v, (fullObjectiveHessian hA₀ hA hmn lamStar x ρ Q).toEuclideanLin v⟫_ℝ =
      ⟪v, (Jrᵀ * Jr).toEuclideanLin v⟫_ℝ +
        ∑ a : Fin ℓ, v a * ∑ b : Fin ℓ,
          (2 * ∑ k : Fin m, r k *
            ∑ t ∈ Finset.univ.erase (Fin.castLE hmn k),
              (⟪colVec Q t, (A a).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ *
                ⟪colVec Q t, (A b).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ) /
              (orderedEig hAx (ρ (Fin.castLE hmn k)) - orderedEig hAx (ρ t))) * v b := by
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      fullObjectiveHessian_apply, RCLike.inner_apply, conj_trivial, add_mul,
      Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_comm (v a)]
  have hjr : ⟪v, (Jrᵀ * Jr).toEuclideanLin v⟫_ℝ = ‖Jr.toEuclideanLin v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.transpose_apply, RCLike.inner_apply, conj_trivial]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    conv_lhs => enter [2, a]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ by ring
  have hlin : ∀ (t : Fin n) (k : Fin m),
      ∑ a : Fin ℓ, v a * ⟪colVec Q t, (A a).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ =
        ⟪colVec Q t, (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ := by
    intro t k
    simp only [linearMatrix_def, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      inner_sum, real_inner_smul_right]
  rw [hsplit, hjr]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  calc ∑ a : Fin ℓ, ∑ b : Fin ℓ,
        v a * ((2 * (r k * ((⟪colVec Q t, (A a).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ *
          ⟪colVec Q t, (A b).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ) /
          (orderedEig hAx (ρ (Fin.castLE hmn k)) - orderedEig hAx (ρ t))))) * v b)
      = 2 * (r k * ((∑ a : Fin ℓ,
          v a * ⟪colVec Q t, (A a).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ) *
          (∑ b : Fin ℓ,
          v b * ⟪colVec Q t, (A b).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ)) /
          (orderedEig hAx (ρ (Fin.castLE hmn k)) - orderedEig hAx (ρ t))) := by
        simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    _ = 2 * (r k * (⟪colVec Q t,
          (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ ^ 2 /
          (orderedEig hAx (ρ (Fin.castLE hmn k)) - orderedEig hAx (ρ t)))) := by
        rw [hlin t k, ← sq]; ring

private lemma objective_segment_quad_bound (hlam : Monotone lamStar)
    (x p : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrderedEigenbasis (affineMatrix A₀ A x) (isHermitian_affineMatrix hA₀ hA x) ρ Q)
    (hcd : ContDiffOn ℝ 2
      (fun t : ℝ ↦ objective hA₀ hA hmn lamStar (x + t • p) ρ) (Set.Icc 0 1))
    (hsimp_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin m,
      IsSimpleEig (isHermitian_affineMatrix hA₀ hA (x + t • p)) (ρ (Fin.castLE hmn i)))
    (hopt_seg : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      IsOptimalPerm hA₀ hA hmn lamStar (x + t • p) ρ) :
    objective hA₀ hA hmn lamStar (x + p) ρ ≤
      objective hA₀ hA hmn lamStar x ρ +
        ⟪algGrad hA₀ hA hmn lamStar x ρ (firstCols hmn Q), p⟫_ℝ +
        (1 / 2 : ℝ) * ⟪p, (gramMatrix A).toEuclideanLin p⟫_ℝ := by
  set f : ℝ → ℝ := fun t ↦ objective hA₀ hA hmn lamStar (x + t • p) ρ
  have hsimp0 : ∀ i : Fin m,
      IsSimpleEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn i)) := by
    simpa using hsimp_seg 0 (Set.left_mem_Icc.mpr zero_le_one)
  have hd0 := hasDerivAt_objective_line_zero hA₀ hA hmn lamStar x p ρ hQ hsimp0
  have hsec_bound : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv f) t ≤ ⟪p, (gramMatrix A).toEuclideanLin p⟫_ℝ := by
    intro t ht
    set xt := x + t • p
    set hAxt := isHermitian_affineMatrix hA₀ hA xt
    set Qt := orderedEigenbasis (affineMatrix A₀ A xt) hAxt ρ
    have hQt := isOrderedEigenbasis_orderedEigenbasis (affineMatrix A₀ A xt) hAxt ρ
    have hshift : (fun s : ℝ ↦ f (t + s)) =
        fun s : ℝ ↦ objective hA₀ hA hmn lamStar (xt + s • p) ρ := by
      ext s; dsimp [f, xt]; congr 1; module
    rw [deriv_deriv_shift_zero f t, hshift,
      second_deriv_objective_line hA₀ hA hmn lamStar xt p hQt
        (hsimp_seg t (Set.Ioo_subset_Icc_self ht)),
      ← inner_fullObjectiveHessian_self_eq_sum_erase hA₀ hA hmn lamStar xt ρ Qt p]
    have hpsd := posSemidef_gramMatrix_sub_fullObjectiveHessian hA₀ hA hmn hlam
      (hopt_seg t ht) hQt
    have hnonneg := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (WithLp.ofLp p)
    have hdot : star (WithLp.ofLp p) ⬝ᵥ ((gramMatrix A) -
        fullObjectiveHessian hA₀ hA hmn lamStar xt ρ Qt) *ᵥ (WithLp.ofLp p) =
        ⟪p, (gramMatrix A).toEuclideanLin p⟫_ℝ -
          ⟪p, (fullObjectiveHessian hA₀ hA hmn lamStar xt ρ Qt).toEuclideanLin p⟫_ℝ := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
      congr 1 <;>
        simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]
    linarith
  have htay := taylor_two_le_of_second_deriv_le hcd hd0.differentiableAt hsec_bound
  have hf0 : f 0 = objective hA₀ hA hmn lamStar x ρ := by simp [f]
  have hf1 : f 1 = objective hA₀ hA hmn lamStar (x + p) ρ := by simp [f]
  rwa [hf0, hf1, hd0.deriv] at htay

/-- **Theorem 1.2 (`\label{thrm. Global convergence of RGD LP}`, fixed-permutation step)**:
along a `C^2` simple-eigenvalue step `x' = rgdLpStep ... x ρ (firstCols hmn Q)` on which `ρ`
remains optimal on `(0, 1)`, the objective satisfies
`F(x', ρ) ≤ F(x, ρ) - (1 / 2) ∇F(x, ρ)ᵀ B⁻¹ ∇F(x, ρ)`. -/
theorem objective_rgdLpStep_descent (hli : LinearIndependent ℝ A) (hlam : Monotone lamStar)
    (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrderedEigenbasis (affineMatrix A₀ A x) (isHermitian_affineMatrix hA₀ hA x) ρ Q)
    (hcd : ContDiffOn ℝ 2
      (fun t : ℝ ↦
        objective hA₀ hA hmn lamStar
          (x + t • (-(gramMatrix A)⁻¹.toEuclideanLin
            (algGrad hA₀ hA hmn lamStar x ρ (firstCols hmn Q)))) ρ)
      (Set.Icc 0 1))
    (hsimp_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin m,
      IsSimpleEig
        (isHermitian_affineMatrix hA₀ hA
          (x + t • (-(gramMatrix A)⁻¹.toEuclideanLin
            (algGrad hA₀ hA hmn lamStar x ρ (firstCols hmn Q)))))
        (ρ (Fin.castLE hmn i)))
    (hopt_seg : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      IsOptimalPerm hA₀ hA hmn lamStar
        (x + t • (-(gramMatrix A)⁻¹.toEuclideanLin
          (algGrad hA₀ hA hmn lamStar x ρ (firstCols hmn Q)))) ρ) :
    let x' := rgdLpStep hA₀ hA hmn lamStar x ρ (firstCols hmn Q)
    let g := algGrad hA₀ hA hmn lamStar x ρ (firstCols hmn Q)
    objective hA₀ hA hmn lamStar x' ρ ≤
      objective hA₀ hA hmn lamStar x ρ -
        (1 / 2 : ℝ) * ⟪g, (gramMatrix A)⁻¹.toEuclideanLin g⟫_ℝ := by
  dsimp only
  set g := algGrad hA₀ hA hmn lamStar x ρ (firstCols hmn Q)
  set p := -(gramMatrix A)⁻¹.toEuclideanLin g
  have hx' : rgdLpStep hA₀ hA hmn lamStar x ρ (firstCols hmn Q) = x + p := by
    rw [rgdLpStep_def, sub_eq_add_neg]
  rw [hx']
  have hquad := objective_segment_quad_bound hA₀ hA hmn lamStar hlam x p ρ hQ hcd hsimp_seg hopt_seg
  have hH : ((gramMatrix A) - (gramMatrix A)).PosSemidef := by
    rw [sub_self]; exact Matrix.PosSemidef.zero
  exact descent_of_quadratic_hessian_bound hli (fun y ↦ objective hA₀ hA hmn lamStar y ρ)
    x g p (gramMatrix A) hH rfl hquad

/-- **Theorem 1.2 (`\label{thrm. Global convergence of RGD LP}`, reduced-objective step)**:
when `ρ` is optimal at `x` and on the step segment `(0, 1)`, the permutation-reduced objective
`reducedObjective` satisfies
`F(x') ≤ F(x) - (1 / 2) ∇F(x)ᵀ B⁻¹ ∇F(x)`. -/
theorem reducedObjective_rgdLpStep_descent (hli : LinearIndependent ℝ A) (hlam : Monotone lamStar)
    (x : EuclideanSpace ℝ (Fin ℓ)) {ρ : Equiv.Perm (Fin n)}
    (hρ : IsOptimalPerm hA₀ hA hmn lamStar x ρ)
    {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrderedEigenbasis (affineMatrix A₀ A x) (isHermitian_affineMatrix hA₀ hA x) ρ Q)
    (hcd : ContDiffOn ℝ 2
      (fun t : ℝ ↦
        objective hA₀ hA hmn lamStar
          (x + t • (-(gramMatrix A)⁻¹.toEuclideanLin
            (algGrad hA₀ hA hmn lamStar x ρ (firstCols hmn Q)))) ρ)
      (Set.Icc 0 1))
    (hsimp_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin m,
      IsSimpleEig
        (isHermitian_affineMatrix hA₀ hA
          (x + t • (-(gramMatrix A)⁻¹.toEuclideanLin
            (algGrad hA₀ hA hmn lamStar x ρ (firstCols hmn Q)))))
        (ρ (Fin.castLE hmn i)))
    (hopt_seg : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      IsOptimalPerm hA₀ hA hmn lamStar
        (x + t • (-(gramMatrix A)⁻¹.toEuclideanLin
          (algGrad hA₀ hA hmn lamStar x ρ (firstCols hmn Q)))) ρ) :
    let x' := rgdLpStep hA₀ hA hmn lamStar x ρ (firstCols hmn Q)
    let g := algGrad hA₀ hA hmn lamStar x ρ (firstCols hmn Q)
    reducedObjective hA₀ hA hmn lamStar x' ≤
      reducedObjective hA₀ hA hmn lamStar x -
        (1 / 2 : ℝ) * ⟪g, (gramMatrix A)⁻¹.toEuclideanLin g⟫_ℝ := by
  dsimp only
  set x' := rgdLpStep hA₀ hA hmn lamStar x ρ (firstCols hmn Q)
  have h1 := reducedObjective_le_objective hA₀ hA hmn lamStar x' ρ
  have h2 := objective_rgdLpStep_descent hA₀ hA hmn lamStar hli hlam x ρ hQ hcd hsimp_seg hopt_seg
  rw [← hρ.objective_eq_reducedObjective]
  linarith

/-- Strict decrease `F(x', ρ) < F(x, ρ)` of the RGD LP step whenever `algGrad ≠ 0`. -/
theorem objective_rgdLpStep_strict_descent (hli : LinearIndependent ℝ A) (hlam : Monotone lamStar)
    (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrderedEigenbasis (affineMatrix A₀ A x) (isHermitian_affineMatrix hA₀ hA x) ρ Q)
    (hcd : ContDiffOn ℝ 2
      (fun t : ℝ ↦
        objective hA₀ hA hmn lamStar
          (x + t • (-(gramMatrix A)⁻¹.toEuclideanLin
            (algGrad hA₀ hA hmn lamStar x ρ (firstCols hmn Q)))) ρ)
      (Set.Icc 0 1))
    (hsimp_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin m,
      IsSimpleEig
        (isHermitian_affineMatrix hA₀ hA
          (x + t • (-(gramMatrix A)⁻¹.toEuclideanLin
            (algGrad hA₀ hA hmn lamStar x ρ (firstCols hmn Q)))))
        (ρ (Fin.castLE hmn i)))
    (hopt_seg : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      IsOptimalPerm hA₀ hA hmn lamStar
        (x + t • (-(gramMatrix A)⁻¹.toEuclideanLin
          (algGrad hA₀ hA hmn lamStar x ρ (firstCols hmn Q)))) ρ)
    (hg : algGrad hA₀ hA hmn lamStar x ρ (firstCols hmn Q) ≠ 0) :
    objective hA₀ hA hmn lamStar (rgdLpStep hA₀ hA hmn lamStar x ρ (firstCols hmn Q)) ρ <
      objective hA₀ hA hmn lamStar x ρ := by
  have hdesc :=
    objective_rgdLpStep_descent hA₀ hA hmn lamStar hli hlam x ρ hQ hcd hsimp_seg hopt_seg
  have hpos := inner_gramMatrix_inv_self_pos hli hg
  linarith

/-- **Corollary 4.2 (`main.tex:503`)**: the doubled Lift and Projection step
`x^{k+1} = x^k - 2 B⁻¹ ∇F(x^k)` is a descent step (`F(x^{k+1}, ρ) ≤ F(x^k, ρ)`). -/
theorem objective_doubled_step_descent (hli : LinearIndependent ℝ A) (hlam : Monotone lamStar)
    (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrderedEigenbasis (affineMatrix A₀ A x) (isHermitian_affineMatrix hA₀ hA x) ρ Q)
    (hcd : ContDiffOn ℝ 2
      (fun t : ℝ ↦
        objective hA₀ hA hmn lamStar
          (x + t • (-(2 : ℝ) • (gramMatrix A)⁻¹.toEuclideanLin
            (algGrad hA₀ hA hmn lamStar x ρ (firstCols hmn Q)))) ρ)
      (Set.Icc 0 1))
    (hsimp_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin m,
      IsSimpleEig
        (isHermitian_affineMatrix hA₀ hA
          (x + t • (-(2 : ℝ) • (gramMatrix A)⁻¹.toEuclideanLin
            (algGrad hA₀ hA hmn lamStar x ρ (firstCols hmn Q)))))
        (ρ (Fin.castLE hmn i)))
    (hopt_seg : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      IsOptimalPerm hA₀ hA hmn lamStar
        (x + t • (-(2 : ℝ) • (gramMatrix A)⁻¹.toEuclideanLin
          (algGrad hA₀ hA hmn lamStar x ρ (firstCols hmn Q)))) ρ) :
    let g := algGrad hA₀ hA hmn lamStar x ρ (firstCols hmn Q)
    let x' := x - (2 : ℝ) • (gramMatrix A)⁻¹.toEuclideanLin g
    objective hA₀ hA hmn lamStar x' ρ ≤ objective hA₀ hA hmn lamStar x ρ := by
  dsimp only
  set g := algGrad hA₀ hA hmn lamStar x ρ (firstCols hmn Q)
  set p := -(2 : ℝ) • (gramMatrix A)⁻¹.toEuclideanLin g
  have hx' : x - (2 : ℝ) • (gramMatrix A)⁻¹.toEuclideanLin g = x + p := by
    dsimp only [p]; rw [sub_eq_add_neg, neg_smul]
  rw [hx']
  have hquad := objective_segment_quad_bound hA₀ hA hmn lamStar hlam x p ρ hQ hcd hsimp_seg hopt_seg
  have hH : ((gramMatrix A) - (gramMatrix A)).PosSemidef := by
    rw [sub_self]; exact Matrix.PosSemidef.zero
  exact doubled_step_descent hli (fun y ↦ objective hA₀ hA hmn lamStar y ρ)
    x g p (gramMatrix A) hH rfl hquad

/-- **Theorem 1.2 (`\label{thrm. Global convergence of RGD LP}`, full iterative theorem)**:
along any Lift and Projection trajectory `x^k = lpIterate ... x₀ k` satisfying segment regularity
and permutation stability on `[x^k, x^{k+1}]`:
1. `F(x^{k+1}) ≤ F(x^k) - (1 / 2) ∇F(x^k)ᵀ B⁻¹ ∇F(x^k)` for all `k ≥ 0` (and hence all `k ≥ 1`);
2. `F(x^{k+1}) < F(x^k)` whenever `∇F(x^k) ≠ 0`;
3. `∑_{k < N} ∇F(x^k)ᵀ B⁻¹ ∇F(x^k) ≤ 2 F(x^0)` for every `N`; and
4. `∇F(x^k) → 0` as `k → ∞`. -/
theorem lpIterate_global_convergence (hli : LinearIndependent ℝ A) (hlam : Monotone lamStar)
    (x₀ : EuclideanSpace ℝ (Fin ℓ))
    (hcd : ∀ k : ℕ,
      let xk := lpIterate hA₀ hA hmn lamStar x₀ k
      let ρk := optimalPerm hA₀ hA hmn lamStar xk
      let Qk := orderedEigenbasis (affineMatrix A₀ A xk) (isHermitian_affineMatrix hA₀ hA xk) ρk
      ContDiffOn ℝ 2
        (fun t : ℝ ↦
          objective hA₀ hA hmn lamStar
            (xk + t • (-(gramMatrix A)⁻¹.toEuclideanLin
              (algGrad hA₀ hA hmn lamStar xk ρk (firstCols hmn Qk)))) ρk)
        (Set.Icc 0 1))
    (hsimp_seg : ∀ k : ℕ,
      let xk := lpIterate hA₀ hA hmn lamStar x₀ k
      let ρk := optimalPerm hA₀ hA hmn lamStar xk
      let Qk := orderedEigenbasis (affineMatrix A₀ A xk) (isHermitian_affineMatrix hA₀ hA xk) ρk
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin m,
        IsSimpleEig
          (isHermitian_affineMatrix hA₀ hA
            (xk + t • (-(gramMatrix A)⁻¹.toEuclideanLin
              (algGrad hA₀ hA hmn lamStar xk ρk (firstCols hmn Qk)))))
          (ρk (Fin.castLE hmn i)))
    (hopt_seg : ∀ k : ℕ,
      let xk := lpIterate hA₀ hA hmn lamStar x₀ k
      let ρk := optimalPerm hA₀ hA hmn lamStar xk
      let Qk := orderedEigenbasis (affineMatrix A₀ A xk) (isHermitian_affineMatrix hA₀ hA xk) ρk
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        IsOptimalPerm hA₀ hA hmn lamStar
          (xk + t • (-(gramMatrix A)⁻¹.toEuclideanLin
            (algGrad hA₀ hA hmn lamStar xk ρk (firstCols hmn Qk)))) ρk) :
    let x := lpIterate hA₀ hA hmn lamStar x₀
    let g := fun k : ℕ ↦
      let ρk := optimalPerm hA₀ hA hmn lamStar (x k)
      let Qk := orderedEigenbasis (affineMatrix A₀ A (x k))
        (isHermitian_affineMatrix hA₀ hA (x k)) ρk
      algGrad hA₀ hA hmn lamStar (x k) ρk (firstCols hmn Qk)
    (∀ k : ℕ,
      reducedObjective hA₀ hA hmn lamStar (x (k + 1)) ≤
        reducedObjective hA₀ hA hmn lamStar (x k) -
          (1 / 2 : ℝ) * ⟪g k, (gramMatrix A)⁻¹.toEuclideanLin (g k)⟫_ℝ) ∧
    (∀ k : ℕ, g k ≠ 0 →
      reducedObjective hA₀ hA hmn lamStar (x (k + 1)) <
        reducedObjective hA₀ hA hmn lamStar (x k)) ∧
    (∀ N : ℕ,
      ∑ k ∈ Finset.range N, ⟪g k, (gramMatrix A)⁻¹.toEuclideanLin (g k)⟫_ℝ ≤
        2 * reducedObjective hA₀ hA hmn lamStar x₀) ∧
    Filter.Tendsto g Filter.atTop (𝓝 0) := by
  dsimp only
  set x := lpIterate hA₀ hA hmn lamStar x₀
  set g := fun k : ℕ ↦
    let ρk := optimalPerm hA₀ hA hmn lamStar (x k)
    let Qk := orderedEigenbasis (affineMatrix A₀ A (x k))
      (isHermitian_affineMatrix hA₀ hA (x k)) ρk
    algGrad hA₀ hA hmn lamStar (x k) ρk (firstCols hmn Qk)
  have hdesc : ∀ k : ℕ,
      reducedObjective hA₀ hA hmn lamStar (x (k + 1)) ≤
        reducedObjective hA₀ hA hmn lamStar (x k) -
          (1 / 2 : ℝ) * ⟪g k, (gramMatrix A)⁻¹.toEuclideanLin (g k)⟫_ℝ := by
    intro k
    set ρk := optimalPerm hA₀ hA hmn lamStar (x k)
    set Qk := orderedEigenbasis (affineMatrix A₀ A (x k))
      (isHermitian_affineMatrix hA₀ hA (x k)) ρk
    have hstep : x (k + 1) = rgdLpStep hA₀ hA hmn lamStar (x k) ρk (firstCols hmn Qk) := by
      have heq := lpIterate_eq_rgdLpIterate hA₀ hA hli hmn lamStar x₀ (k + 1)
      rw [rgdLpIterate_succ, ← lpIterate_eq_rgdLpIterate hA₀ hA hli hmn lamStar x₀ k] at heq
      exact heq
    rw [hstep]
    exact reducedObjective_rgdLpStep_descent hA₀ hA hmn lamStar hli hlam (x k)
      (isOptimalPerm_optimalPerm hA₀ hA hmn lamStar (x k))
      (isOrderedEigenbasis_orderedEigenbasis (affineMatrix A₀ A (x k))
        (isHermitian_affineMatrix hA₀ hA (x k)) ρk)
      (hcd k) (hsimp_seg k) (hopt_seg k)
  refine ⟨hdesc, fun k hgk ↦ ?_,
    sum_gradient_gram_inv_le (fun k ↦ reducedObjective hA₀ hA hmn lamStar (x k)) g
      (fun k ↦ reducedObjective_nonneg hA₀ hA hmn lamStar (x k)) hdesc,
    tendsto_gradient_eq_zero_of_descent hli (fun k ↦ reducedObjective hA₀ hA hmn lamStar (x k)) g
      (fun k ↦ reducedObjective_nonneg hA₀ hA hmn lamStar (x k)) hdesc⟩
  have hpos := inner_gramMatrix_inv_self_pos hli hgk
  linarith [hdesc k]

end Theorem12

end Papers.arxiv_2504_07809
end
