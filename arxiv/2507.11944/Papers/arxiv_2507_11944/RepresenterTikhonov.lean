module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, Fei Lu, "Automatic reproducing
   kernel and regularization for learning convolution kernels", arXiv:2507.11944 (v1),
   https://arxiv.org/abs/2507.11944v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2507_11944.IntegralOperatorRKHS

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# Finite-Dimensional Representer Theorem and Tikhonov Regularization

Formalization of Section 2.3 of Li and Lu (`arXiv:2507.11944`) under standard Lean axioms:
automatic basis functions `autoBasis` (eq. (7)), their Gram matrix `autoGramMatrix` (eq. (8)),
orthogonal decomposition identities, the finite-dimensional representer theorem for both the
minimal-norm least squares estimator `minNormLSE` (Theorem 1(a), eq. (9)) and the Tikhonov
regularized estimator `tikhonovEstimator` (Theorem 1(b), eq. (10)), the projected-ridge
representation and small-regularization limit as `λ → 0⁺`, uniqueness of the function-space
minimizer even when the Gram matrix is singular (Remark 1), and comparison with sampled
reproducing-kernel basis functions (Remark 2, eqs. (11)–(12)).
-/

public section

namespace Papers.arxiv_2507_11944

open Filter MeasureTheory Topology
open scoped BigOperators InnerProductSpace MatrixOrder

/-! ### Private matrix and Euclidean linear algebra helpers -/

private lemma toEuclideanLin_apply_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) (p : ι) :
    (M.toEuclideanLin y) p = ∑ q : ι, M p q * y q := by
  change (Matrix.toLpLin 2 2 M y) p = ∑ q : ι, M p q * y q
  rw [Matrix.toLpLin_apply]
  rfl

private lemma inner_toEuclideanLin_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = ∑ p : ι, ∑ q : ι, x p * y q * M p q := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, toEuclideanLin_apply_coord, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ by ring

private lemma inner_toEuclideanLin_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (x y : EuclideanSpace ℝ ι) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, M.toEuclideanLin y⟫_ℝ := by
  rw [real_inner_comm, inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hsym : M q p = M p q := by
    have h := congrFun (congrFun hM.eq p) q
    simpa [Matrix.conjTranspose_apply] using h
  rw [hsym]; ring

private lemma posSemidef_of_inner_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hH : M.IsHermitian)
    (hnn : ∀ x : EuclideanSpace ℝ ι, 0 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ) :
    M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x ↦ ?_⟩
  have h := hnn (WithLp.toLp 2 x)
  rw [inner_toEuclideanLin_eq_sum] at h
  have hdot : star x ⬝ᵥ M.mulVec x = ∑ p : ι, ∑ q : ι, x p * x q * M p q := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hdot]; exact h

private lemma inner_toEuclideanLin_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (x : EuclideanSpace ℝ ι) :
    0 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 x.ofLp
  have hdot : star x.ofLp ⬝ᵥ M.mulVec x.ofLp = ⟪x, M.toEuclideanLin x⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_sum]
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  rwa [← hdot]

private lemma pinv_eq_hermitianPseudoInverse_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    M.pinv = M.hermitianPseudoInverse :=
  Matrix.eq_hermitianPseudoInverse_of_penrose hM
    (Matrix.mul_pinv_mul_self M) (Matrix.pinv_mul_self_mul_pinv M)
    (Matrix.isHermitian_mul_pinv M) (Matrix.isHermitian_pinv_mul M)

private lemma posDef_add_smul_one_of_posSemidef {ι : Type*} [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {α : ℝ} (hα : 0 < α) :
    (M + α • (1 : Matrix ι ι ℝ)).PosDef := by
  rw [add_comm]
  exact (Matrix.PosDef.one.smul hα).add_posSemidef hM

private lemma hermitianPseudoInverse_sq_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {α : ℝ} (hα : 0 < α) :
    (M ^ 2 + α • M).hermitianPseudoInverse =
      (M + α • (1 : Matrix ι ι ℝ))⁻¹ * M.hermitianPseudoInverse := by
  have hH : M.IsHermitian := hM.isHermitian
  have hPD : (M + α • (1 : Matrix ι ι ℝ)).PosDef := posDef_add_smul_one_of_posSemidef hM hα
  have hU : IsUnit (M + α • (1 : Matrix ι ι ℝ)) := hPD.isUnit
  have hinvL : (M + α • (1 : Matrix ι ι ℝ))⁻¹ * (M + α • (1 : Matrix ι ι ℝ)) = 1 :=
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hU)
  have hinvR : (M + α • (1 : Matrix ι ι ℝ)) * (M + α • (1 : Matrix ι ι ℝ))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hU)
  have hfac : M ^ 2 + α • M = M * (M + α • (1 : Matrix ι ι ℝ)) := by
    rw [sq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
  have hfac' : M ^ 2 + α • M = (M + α • (1 : Matrix ι ι ℝ)) * M := by
    rw [sq, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
  have hcomm_Mp : M * M.hermitianPseudoInverse = M.hermitianPseudoInverse * M :=
    (Matrix.commute_hermitianPseudoInverse M).eq
  have hcomm_Mp_add : M.hermitianPseudoInverse * (M + α • (1 : Matrix ι ι ℝ)) =
      (M + α • (1 : Matrix ι ι ℝ)) * M.hermitianPseudoInverse := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, hcomm_Mp]
  have hcomm_Mp_inv : M.hermitianPseudoInverse * (M + α • (1 : Matrix ι ι ℝ))⁻¹ =
      (M + α • (1 : Matrix ι ι ℝ))⁻¹ * M.hermitianPseudoInverse := by
    calc
      M.hermitianPseudoInverse * (M + α • 1)⁻¹
          = ((M + α • 1)⁻¹ * (M + α • 1)) * (M.hermitianPseudoInverse * (M + α • 1)⁻¹) := by
            rw [hinvL, Matrix.one_mul]
      _ = (M + α • 1)⁻¹ * ((M + α • 1) * M.hermitianPseudoInverse) * (M + α • 1)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (M + α • 1)⁻¹ * (M.hermitianPseudoInverse * (M + α • 1)) * (M + α • 1)⁻¹ := by
            rw [hcomm_Mp_add]
      _ = (M + α • 1)⁻¹ * M.hermitianPseudoInverse * ((M + α • 1) * (M + α • 1)⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = (M + α • 1)⁻¹ * M.hermitianPseudoInverse := by rw [hinvR, Matrix.mul_one]
  have hMH : (M ^ 2 + α • M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, sq, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_smul, star_trivial, hH.eq]
  have hMB : (M ^ 2 + α • M) * ((M + α • 1)⁻¹ * M.hermitianPseudoInverse) =
      M.hermitianRangeProj := by
    calc
      (M ^ 2 + α • M) * ((M + α • 1)⁻¹ * M.hermitianPseudoInverse)
          = M * ((M + α • 1) * (M + α • 1)⁻¹) * M.hermitianPseudoInverse := by
            rw [hfac]; simp only [Matrix.mul_assoc]
      _ = M.hermitianRangeProj := by rw [hinvR, Matrix.mul_one, Matrix.hermitianRangeProj_def]
  have hBM : ((M + α • 1)⁻¹ * M.hermitianPseudoInverse) * (M ^ 2 + α • M) =
      M.hermitianRangeProj := by
    calc
      ((M + α • 1)⁻¹ * M.hermitianPseudoInverse) * (M ^ 2 + α • M)
          = (M + α • 1)⁻¹ * (M.hermitianPseudoInverse * (M + α • 1)) * M := by
            rw [hfac']; simp only [Matrix.mul_assoc]
      _ = ((M + α • 1)⁻¹ * (M + α • 1)) * (M.hermitianPseudoInverse * M) := by
            rw [hcomm_Mp_add]; simp only [Matrix.mul_assoc]
      _ = M.hermitianRangeProj := by
            rw [hinvL, Matrix.one_mul, ← hcomm_Mp, Matrix.hermitianRangeProj_def]
  refine (Matrix.eq_hermitianPseudoInverse_of_penrose hMH ?_ ?_ ?_ ?_).symm
  · rw [hMB, hfac, ← Matrix.mul_assoc, Matrix.hermitianRangeProj_mul_eq hH]
  · calc
      ((M + α • 1)⁻¹ * M.hermitianPseudoInverse) * (M ^ 2 + α • M) *
          ((M + α • 1)⁻¹ * M.hermitianPseudoInverse)
          = M.hermitianRangeProj * ((M + α • 1)⁻¹ * M.hermitianPseudoInverse) := by rw [hBM]
      _ = M * (M.hermitianPseudoInverse * (M + α • 1)⁻¹) * M.hermitianPseudoInverse := by
            rw [Matrix.hermitianRangeProj_def]; simp only [Matrix.mul_assoc]
      _ = (M * M.hermitianPseudoInverse) * (M + α • 1)⁻¹ * M.hermitianPseudoInverse := by
            simp only [Matrix.mul_assoc]
      _ = (M.hermitianPseudoInverse * M) * ((M + α • 1)⁻¹ * M.hermitianPseudoInverse) := by
            rw [hcomm_Mp, Matrix.mul_assoc]
      _ = (M.hermitianPseudoInverse * M) * (M.hermitianPseudoInverse * (M + α • 1)⁻¹) := by
            rw [← hcomm_Mp_inv]
      _ = (M.hermitianPseudoInverse * M * M.hermitianPseudoInverse) * (M + α • 1)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (M + α • 1)⁻¹ * M.hermitianPseudoInverse := by
            rw [Matrix.hermitianPseudoInverse_mul_self_mul M, hcomm_Mp_inv]
  · rw [hMB]; exact Matrix.isHermitian_hermitianRangeProj M
  · rw [hBM]; exact Matrix.isHermitian_hermitianRangeProj M

private lemma hermitianPseudoInverse_sq_add_smul_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {α : ℝ} (hα : 0 < α) :
    (M ^ 2 + α • M).hermitianPseudoInverse * M =
      (M + α • (1 : Matrix ι ι ℝ))⁻¹ * M.hermitianRangeProj := by
  rw [hermitianPseudoInverse_sq_add_smul hM hα, Matrix.mul_assoc,
    ← (Matrix.commute_hermitianPseudoInverse M).eq, Matrix.hermitianRangeProj_def]

private lemma cfc_sqrt_hermitianPseudoInverse_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    (CFC.sqrt M).hermitianPseudoInverse * (CFC.sqrt M).hermitianPseudoInverse =
      M.hermitianPseudoInverse := by
  let S := CFC.sqrt M
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hS_h : S.IsHermitian := hS_psd.isHermitian
  have hSS : S * S = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have hcomm : S * S.hermitianPseudoInverse = S.hermitianPseudoInverse * S :=
    (Matrix.commute_hermitianPseudoInverse S).eq
  have hMS : M * (S.hermitianPseudoInverse * S.hermitianPseudoInverse) = S.hermitianRangeProj := by
    calc
      M * (S.hermitianPseudoInverse * S.hermitianPseudoInverse)
          = S * (S * S.hermitianPseudoInverse) * S.hermitianPseudoInverse := by
            rw [← hSS]; simp only [Matrix.mul_assoc]
      _ = S * (S.hermitianPseudoInverse * S) * S.hermitianPseudoInverse := by
            congr 2
      _ = (S * S.hermitianPseudoInverse * S) * S.hermitianPseudoInverse := by
            simp only [Matrix.mul_assoc]
      _ = S.hermitianRangeProj := by
            rw [Matrix.mul_hermitianPseudoInverse_mul hS_h, Matrix.hermitianRangeProj_def]
  have hSM : (S.hermitianPseudoInverse * S.hermitianPseudoInverse) * M = S.hermitianRangeProj := by
    calc
      (S.hermitianPseudoInverse * S.hermitianPseudoInverse) * M
          = S.hermitianPseudoInverse * (S.hermitianPseudoInverse * S) * S := by
            rw [← hSS]; simp only [Matrix.mul_assoc]
      _ = S.hermitianPseudoInverse * (S * S.hermitianPseudoInverse) * S := by
            congr 2; exact hcomm.symm
      _ = (S.hermitianPseudoInverse * S * S.hermitianPseudoInverse) * S := by
            simp only [Matrix.mul_assoc]
      _ = S.hermitianRangeProj := by
            rw [Matrix.hermitianPseudoInverse_mul_self_mul S, ← hcomm,
              Matrix.hermitianRangeProj_def]
  refine Matrix.eq_hermitianPseudoInverse_of_penrose hM.isHermitian ?_ ?_ ?_ ?_
  · rw [hMS, ← hSS, ← Matrix.mul_assoc, Matrix.hermitianRangeProj_mul_eq hS_h]
  · calc
      (S.hermitianPseudoInverse * S.hermitianPseudoInverse) * M *
          (S.hermitianPseudoInverse * S.hermitianPseudoInverse)
          = S.hermitianRangeProj * (S.hermitianPseudoInverse * S.hermitianPseudoInverse) := by
            rw [hSM]
      _ = (S.hermitianPseudoInverse * S * S.hermitianPseudoInverse) * S.hermitianPseudoInverse := by
            rw [Matrix.hermitianRangeProj_def, hcomm]; simp only [Matrix.mul_assoc]
      _ = S.hermitianPseudoInverse * S.hermitianPseudoInverse := by
            rw [Matrix.hermitianPseudoInverse_mul_self_mul S]
  · rw [hMS]; exact Matrix.isHermitian_hermitianRangeProj S
  · rw [hSM]; exact Matrix.isHermitian_hermitianRangeProj S

/-! ### 1. Automatic basis functions, Gram matrix, and orthogonal decomposition -/

variable {n₀ J : ℕ} [NeZero n₀] [NeZero J] {g : Fin n₀ → Fin J → ℝ → ℝ}
variable (hg : IsUniformlyBounded g) (hZ : 0 < normalizationConst g)

/-- The automatic basis function `ξ_{kj} = L_{Ḡ} g̃_{kj}` in `AutoRKHS`. -/
noncomputable def autoBasis (k : Fin n₀) (j : Fin J) : AutoRKHS hg hZ :=
  ofIntegralOp hg hZ (normalizedFeatureLp hg hZ k j)

/-- Definitional expansion of `autoBasis`. -/
theorem autoBasis_def (k : Fin n₀) (j : Fin J) :
    autoBasis hg hZ k j = ofIntegralOp hg hZ (normalizedFeatureLp hg hZ k j) := by rfl

/-- Integral representation of the automatic basis function:
`ξ_{kj}(s) = ∫_{[0,1]} Ḡ(s, s') g_{kj}(s') ds'` for `ρ`-a.e. `s`. -/
theorem autoBasis_ae_eq_integral (k : Fin n₀) (j : Fin J) :
    ∀ᵐ s ∂explorationMeasure g,
      (AutoRKHS.toLp hg hZ (autoBasis hg hZ k j) : ℝ → ℝ) s =
        ∫ s' in Set.Icc (0 : ℝ) 1, autoKernel g s s' * g k j s' := by
  rw [autoBasis_def, toLp_ofIntegralOp]
  filter_upwards [integralOp_ae_eq_integral hg hZ (normalizedFeatureLp hg hZ k j)] with s hs
  rw [hs]
  have hae : (fun s' ↦ (normalizedFeatureLp hg hZ k j : ℝ → ℝ) s' * autoKernel g s s') =ᵐ[
      explorationMeasure g] fun s' ↦ normalizedFeature g k j s' * autoKernel g s s' := by
    filter_upwards [normalizedFeatureLp_coeFn_ae hg hZ k j] with s' hs'
    rw [hs']
  rw [integral_congr_ae hae, integral_explorationMeasure_eq hg]
  refine setIntegral_congr_fun measurableSet_Icc fun s' _ ↦ ?_
  have hmul := normalizedFeature_mul_explorationDensity hZ k j s'
  calc
    explorationDensity g s' * (normalizedFeature g k j s' * autoKernel g s s')
        = autoKernel g s s' * (normalizedFeature g k j s' * explorationDensity g s') := by ring
    _ = autoKernel g s s' * g k j s' := by rw [hmul]

/-- Riesz representation of the forward operator in `AutoRKHS`:
`⟨ξ_{kj}, φ⟩_{H_{Ḡ}} = R_φ[u_k](x_j)`. -/
theorem inner_autoBasis_eq_forwardOp (k : Fin n₀) (j : Fin J) (φ : AutoRKHS hg hZ) :
    ⟪autoBasis hg hZ k j, φ⟫_ℝ = forwardOp g (AutoRKHS.toLp hg hZ φ : ℝ → ℝ) k j := by
  rw [real_inner_comm, autoBasis_def, inner_autoRKHS_ofIntegralOp,
    forwardOp_eq_inner_normalizedFeatureLp]

/-- Finite-dimensional subspace spanned by the automatic basis functions `{ξ_{kj}}`. -/
noncomputable def autoBasisSpan : Submodule ℝ (AutoRKHS hg hZ) :=
  Submodule.span ℝ (Set.range fun p : Fin n₀ × Fin J ↦ autoBasis hg hZ p.1 p.2)

/-- Definitional expansion of `autoBasisSpan`. -/
theorem autoBasisSpan_def :
    autoBasisSpan hg hZ =
      Submodule.span ℝ (Set.range fun p : Fin n₀ × Fin J ↦ autoBasis hg hZ p.1 p.2) := by rfl

/-- `autoBasisSpan` is finite-dimensional. -/
theorem finiteDimensional_autoBasisSpan : FiniteDimensional ℝ (autoBasisSpan hg hZ) := by
  rw [autoBasisSpan_def]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- `autoBasisSpan` admits an orthogonal projection. -/
theorem hasOrthogonalProjection_autoBasisSpan :
    (autoBasisSpan hg hZ).HasOrthogonalProjection := by
  have _ : FiniteDimensional ℝ (autoBasisSpan hg hZ) := finiteDimensional_autoBasisSpan hg hZ
  have _ : CompleteSpace (autoBasisSpan hg hZ) :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  infer_instance

/-- Continuous linear synthesis map `c ↦ ∑_{k,j} c_{kj} ξ_{kj}` from `ℝ^{n₀ J}` into `AutoRKHS`. -/
noncomputable def basisSynthesisMap :
    EuclideanSpace ℝ (Fin n₀ × Fin J) →L[ℝ] AutoRKHS hg hZ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ ∑ p : Fin n₀ × Fin J, c p • autoBasis hg hZ p.1 p.2
      map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul]
        rw [← Finset.smul_sum] }

/-- Evaluation of `basisSynthesisMap`. -/
@[simp] theorem basisSynthesisMap_apply (c : EuclideanSpace ℝ (Fin n₀ × Fin J)) :
    basisSynthesisMap hg hZ c = ∑ p : Fin n₀ × Fin J, c p • autoBasis hg hZ p.1 p.2 := by rfl

/-- The range of `basisSynthesisMap` equals `autoBasisSpan`. -/
theorem basisSynthesisMap_range_eq_autoBasisSpan :
    LinearMap.range (basisSynthesisMap hg hZ).toLinearMap = autoBasisSpan hg hZ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    change ∑ p : Fin n₀ × Fin J, c p • autoBasis hg hZ p.1 p.2 ∈ autoBasisSpan hg hZ
    rw [autoBasisSpan_def]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  · rw [autoBasisSpan_def, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    refine ⟨EuclideanSpace.single p (1 : ℝ), ?_⟩
    change ∑ q : Fin n₀ × Fin J,
      (EuclideanSpace.single p (1 : ℝ) q) • autoBasis hg hZ q.1 q.2 = autoBasis hg hZ p.1 p.2
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      simp [EuclideanSpace.single, hqp]
    · intro hp; exact absurd (Finset.mem_univ p) hp

omit [NeZero n₀] [NeZero J] in
/-- Observation vector `f ∈ ℝ^{n₀ J}` flattening `(f k j)_{k,j}`. -/
def obsVec (f : Fin n₀ → Fin J → ℝ) : EuclideanSpace ℝ (Fin n₀ × Fin J) :=
  WithLp.toLp 2 fun p : Fin n₀ × Fin J ↦ f p.1 p.2

omit [NeZero n₀] [NeZero J] in
/-- Evaluation of `obsVec`. -/
@[simp] theorem obsVec_apply (f : Fin n₀ → Fin J → ℝ) (p : Fin n₀ × Fin J) :
    obsVec f p = f p.1 p.2 := by rfl

/-- Gram matrix `Σ` of the automatic basis functions in `AutoRKHS`. -/
noncomputable def autoGramMatrix : Matrix (Fin n₀ × Fin J) (Fin n₀ × Fin J) ℝ :=
  Matrix.of fun p q ↦ ⟪autoBasis hg hZ p.1 p.2, autoBasis hg hZ q.1 q.2⟫_ℝ

/-- Entrywise evaluation of `autoGramMatrix`. -/
@[simp] theorem autoGramMatrix_apply (p q : Fin n₀ × Fin J) :
    autoGramMatrix hg hZ p q = ⟪autoBasis hg hZ p.1 p.2, autoBasis hg hZ q.1 q.2⟫_ℝ := by rfl

/-- Symmetry of the Gram matrix `Σ`. -/
theorem autoGramMatrix_isSymm : (autoGramMatrix hg hZ).IsSymm := by
  ext p q
  simp [Matrix.transpose_apply, real_inner_comm]

/-- Hermiticity of the real symmetric Gram matrix `Σ`. -/
theorem autoGramMatrix_isHermitian : (autoGramMatrix hg hZ).IsHermitian := by
  ext p q
  simp [Matrix.conjTranspose_apply, real_inner_comm]

/-- Inner product of two synthesized functions equals the Gram bilinear form. -/
theorem inner_basisSynthesisMap (c₁ c₂ : EuclideanSpace ℝ (Fin n₀ × Fin J)) :
    ⟪basisSynthesisMap hg hZ c₁, basisSynthesisMap hg hZ c₂⟫_ℝ =
      ⟪c₁, (autoGramMatrix hg hZ).toEuclideanLin c₂⟫_ℝ := by
  rw [basisSynthesisMap_apply, basisSynthesisMap_apply, sum_inner, inner_toEuclideanLin_eq_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, autoGramMatrix_apply]
  ring

/-- Squared RKHS norm of a synthesized function equals the Gram quadratic form. -/
theorem norm_sq_basisSynthesisMap (c : EuclideanSpace ℝ (Fin n₀ × Fin J)) :
    ‖basisSynthesisMap hg hZ c‖ ^ 2 = ⟪c, (autoGramMatrix hg hZ).toEuclideanLin c⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_basisSynthesisMap]

/-- Positive semidefiniteness of the Gram matrix `Σ`. -/
theorem autoGramMatrix_posSemidef : (autoGramMatrix hg hZ).PosSemidef :=
  posSemidef_of_inner_nonneg (autoGramMatrix_isHermitian hg hZ) fun c ↦ by
    rw [← norm_sq_basisSynthesisMap hg hZ c]; positivity

/-- Agreement between `Matrix.pinv` and `Matrix.hermitianPseudoInverse` on `autoGramMatrix`. -/
theorem autoGramMatrix_pinv_eq_hermitianPseudoInverse :
    (autoGramMatrix hg hZ).pinv = (autoGramMatrix hg hZ).hermitianPseudoInverse :=
  pinv_eq_hermitianPseudoInverse_of_isHermitian (autoGramMatrix_isHermitian hg hZ)

/-- Kernel equivalence: `∑ c_{kj} ξ_{kj} = 0` if and only if `Σ c = 0`. -/
theorem ker_basisSynthesisMap_eq_ker_autoGramMatrix (c : EuclideanSpace ℝ (Fin n₀ × Fin J)) :
    basisSynthesisMap hg hZ c = 0 ↔ (autoGramMatrix hg hZ).toEuclideanLin c = 0 := by
  constructor
  · intro hc
    ext p
    have hinner : ⟪autoBasis hg hZ p.1 p.2, basisSynthesisMap hg hZ c⟫_ℝ = 0 := by
      rw [hc, inner_zero_right]
    rw [basisSynthesisMap_apply, inner_sum] at hinner
    rw [toEuclideanLin_apply_coord, PiLp.zero_apply, ← hinner]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [real_inner_smul_right, autoGramMatrix_apply, mul_comm]
  · intro hc
    have hsq : ‖basisSynthesisMap hg hZ c‖ ^ 2 = 0 := by
      rw [norm_sq_basisSynthesisMap, hc, inner_zero_right]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Squared RKHS norm under orthogonal decomposition `φ = ∑ c_{kj} ξ_{kj} + ξ` with `ξ ⊥ H_0`. -/
theorem norm_sq_add_orthogonal (c : EuclideanSpace ℝ (Fin n₀ × Fin J)) {ξ : AutoRKHS hg hZ}
    (hξ : ξ ∈ (autoBasisSpan hg hZ)ᗮ) :
    ‖basisSynthesisMap hg hZ c + ξ‖ ^ 2 =
      ⟪c, (autoGramMatrix hg hZ).toEuclideanLin c⟫_ℝ + ‖ξ‖ ^ 2 := by
  have hmem : basisSynthesisMap hg hZ c ∈ autoBasisSpan hg hZ := by
    rw [← basisSynthesisMap_range_eq_autoBasisSpan hg hZ]; exact ⟨c, rfl⟩
  have horth : ⟪basisSynthesisMap hg hZ c, ξ⟫_ℝ = 0 := hξ _ hmem
  rw [norm_add_sq_real, horth, norm_sq_basisSynthesisMap]; ring

/-- Forward evaluation under orthogonal decomposition: `⟨ξ_p, π(c) + ξ⟩ = (Σ c)_p`. -/
theorem inner_autoBasis_add_orthogonal (c : EuclideanSpace ℝ (Fin n₀ × Fin J))
    {ξ : AutoRKHS hg hZ} (hξ : ξ ∈ (autoBasisSpan hg hZ)ᗮ) (p : Fin n₀ × Fin J) :
    ⟪autoBasis hg hZ p.1 p.2, basisSynthesisMap hg hZ c + ξ⟫_ℝ =
      ((autoGramMatrix hg hZ).toEuclideanLin c) p := by
  have hmem : autoBasis hg hZ p.1 p.2 ∈ autoBasisSpan hg hZ := by
    rw [autoBasisSpan_def]; exact Submodule.subset_span ⟨p, rfl⟩
  have h0 : ⟪autoBasis hg hZ p.1 p.2, ξ⟫_ℝ = 0 := hξ _ hmem
  rw [inner_add_right, h0, add_zero, basisSynthesisMap_apply, inner_sum,
    toEuclideanLin_apply_coord]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [real_inner_smul_right, autoGramMatrix_apply, mul_comm]

/-- Empirical loss under orthogonal decomposition:
`E_D(π(c) + ξ) = (1 / (n₀ J)) ‖Σ c - f‖₂²`. -/
theorem empiricalLoss_add_orthogonal (f : Fin n₀ → Fin J → ℝ)
    (c : EuclideanSpace ℝ (Fin n₀ × Fin J)) {ξ : AutoRKHS hg hZ}
    (hξ : ξ ∈ (autoBasisSpan hg hZ)ᗮ) :
    empiricalLoss g f (AutoRKHS.toLp hg hZ (basisSynthesisMap hg hZ c + ξ) : ℝ → ℝ) =
      (1 / ((n₀ : ℝ) * (J : ℝ))) * ‖(autoGramMatrix hg hZ).toEuclideanLin c - obsVec f‖ ^ 2 := by
  rw [empiricalLoss_def, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← inner_autoBasis_eq_forwardOp hg hZ k j (basisSynthesisMap hg hZ c + ξ),
    inner_autoBasis_add_orthogonal hg hZ c hξ (k, j)]
  simp [Real.norm_eq_abs, sq_abs]

/-- Tikhonov regularized loss `E_λ(φ) = E_D(φ) + λ ‖φ‖²_{H_{Ḡ}}` on `AutoRKHS`. -/
noncomputable def tikhonovLoss (f : Fin n₀ → Fin J → ℝ) (lam : ℝ) (φ : AutoRKHS hg hZ) : ℝ :=
  empiricalLoss g f (AutoRKHS.toLp hg hZ φ : ℝ → ℝ) + lam * ‖φ‖ ^ 2

/-- Definitional expansion of `tikhonovLoss`. -/
theorem tikhonovLoss_def (f : Fin n₀ → Fin J → ℝ) (lam : ℝ) (φ : AutoRKHS hg hZ) :
    tikhonovLoss hg hZ f lam φ =
      empiricalLoss g f (AutoRKHS.toLp hg hZ φ : ℝ → ℝ) + lam * ‖φ‖ ^ 2 := by rfl

/-- Tikhonov loss under orthogonal decomposition `φ = π(c) + ξ` with `ξ ⊥ H_0`. -/
theorem tikhonovLoss_add_orthogonal (f : Fin n₀ → Fin J → ℝ) (lam : ℝ)
    (c : EuclideanSpace ℝ (Fin n₀ × Fin J)) {ξ : AutoRKHS hg hZ}
    (hξ : ξ ∈ (autoBasisSpan hg hZ)ᗮ) :
    tikhonovLoss hg hZ f lam (basisSynthesisMap hg hZ c + ξ) =
      (1 / ((n₀ : ℝ) * (J : ℝ))) * ‖(autoGramMatrix hg hZ).toEuclideanLin c - obsVec f‖ ^ 2 +
        lam * ⟪c, (autoGramMatrix hg hZ).toEuclideanLin c⟫_ℝ + lam * ‖ξ‖ ^ 2 := by
  rw [tikhonovLoss_def, empiricalLoss_add_orthogonal hg hZ f c hξ,
    norm_sq_add_orthogonal hg hZ c hξ]
  ring

private lemma exists_orthogonal_decomp (φ : AutoRKHS hg hZ) :
    ∃ (c : EuclideanSpace ℝ (Fin n₀ × Fin J)) (ξ : AutoRKHS hg hZ),
      ξ ∈ (autoBasisSpan hg hZ)ᗮ ∧ φ = basisSynthesisMap hg hZ c + ξ := by
  let _ := hasOrthogonalProjection_autoBasisSpan hg hZ
  have hmem : (autoBasisSpan hg hZ).starProjection φ ∈
      LinearMap.range (basisSynthesisMap hg hZ).toLinearMap := by
    rw [basisSynthesisMap_range_eq_autoBasisSpan hg hZ]
    exact Submodule.starProjection_apply_mem (autoBasisSpan hg hZ) φ
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c, φ - (autoBasisSpan hg hZ).starProjection φ,
    Submodule.sub_starProjection_mem_orthogonal φ, ?_⟩
  change φ = (basisSynthesisMap hg hZ).toLinearMap c + (φ - (autoBasisSpan hg hZ).starProjection φ)
  rw [hc, add_sub_cancel]

private lemma pos_inv_nJ : (0 : ℝ) < 1 / ((n₀ : ℝ) * (J : ℝ)) := by
  have hn₀ : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n₀))
  have hJ : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne J))
  positivity

private lemma isLeastSquaresSol_iff_scaled_sq (f : Fin n₀ → Fin J → ℝ)
    (c : EuclideanSpace ℝ (Fin n₀ × Fin J)) :
    (autoGramMatrix hg hZ).IsLeastSquaresSol (obsVec f) c ↔
      ∀ c' : EuclideanSpace ℝ (Fin n₀ × Fin J),
        (1 / ((n₀ : ℝ) * (J : ℝ))) * ‖(autoGramMatrix hg hZ).toEuclideanLin c - obsVec f‖ ^ 2 ≤
          (1 / ((n₀ : ℝ) * (J : ℝ))) *
            ‖(autoGramMatrix hg hZ).toEuclideanLin c' - obsVec f‖ ^ 2 := by
  have hpos : (0 : ℝ) < 1 / ((n₀ : ℝ) * (J : ℝ)) := pos_inv_nJ
  rw [Matrix.isLeastSquaresSol_iff]
  constructor
  · intro hc c'
    have hsq : ‖(autoGramMatrix hg hZ).toEuclideanLin c - obsVec f‖ ^ 2 ≤
        ‖(autoGramMatrix hg hZ).toEuclideanLin c' - obsVec f‖ ^ 2 := by
      nlinarith [hc c', norm_nonneg ((autoGramMatrix hg hZ).toEuclideanLin c - obsVec f)]
    exact mul_le_mul_of_nonneg_left hsq hpos.le
  · intro hc c'
    have hsq : ‖(autoGramMatrix hg hZ).toEuclideanLin c - obsVec f‖ ^ 2 ≤
        ‖(autoGramMatrix hg hZ).toEuclideanLin c' - obsVec f‖ ^ 2 :=
      le_of_mul_le_mul_left (hc c') hpos
    nlinarith [norm_nonneg ((autoGramMatrix hg hZ).toEuclideanLin c - obsVec f),
      norm_nonneg ((autoGramMatrix hg hZ).toEuclideanLin c' - obsVec f)]

/-! ### 2. Finite-dimensional representer theorem -/

/-- Minimal 2-norm least-squares coefficient vector `c̃ = Σ⁺ f`. -/
noncomputable def minNormLSECoeff (f : Fin n₀ → Fin J → ℝ) :
    EuclideanSpace ℝ (Fin n₀ × Fin J) :=
  (autoGramMatrix hg hZ).hermitianPseudoInverse.toEuclideanLin (obsVec f)

/-- Definitional expansion of `minNormLSECoeff`. -/
theorem minNormLSECoeff_def (f : Fin n₀ → Fin J → ℝ) :
    minNormLSECoeff hg hZ f =
      (autoGramMatrix hg hZ).hermitianPseudoInverse.toEuclideanLin (obsVec f) := by rfl

/-- Minimal-norm least-squares estimator `φ̃ = ∑ c̃_{kj} ξ_{kj}` in `AutoRKHS`. -/
noncomputable def minNormLSE (f : Fin n₀ → Fin J → ℝ) : AutoRKHS hg hZ :=
  basisSynthesisMap hg hZ (minNormLSECoeff hg hZ f)

/-- Definitional expansion of `minNormLSE`. -/
theorem minNormLSE_def (f : Fin n₀ → Fin J → ℝ) :
    minNormLSE hg hZ f = basisSynthesisMap hg hZ (minNormLSECoeff hg hZ f) := by rfl

/-- Finite-dimensional representer theorem for the minimal-norm least-squares estimator:
(1) `minNormLSECoeff` is the unique minimal 2-norm minimizer of the Gram least-squares objective;
(2) `minNormLSE` minimizes the empirical loss over all of `AutoRKHS`;
(3) among all empirical-loss minimizers in `AutoRKHS`, `minNormLSE` is the unique minimizer of the
squared RKHS norm. -/
theorem finite_representer_lse (f : Fin n₀ → Fin J → ℝ) :
    ((∀ c : EuclideanSpace ℝ (Fin n₀ × Fin J),
        (1 / ((n₀ : ℝ) * (J : ℝ))) *
          ‖(autoGramMatrix hg hZ).toEuclideanLin (minNormLSECoeff hg hZ f) - obsVec f‖ ^ 2 ≤
          (1 / ((n₀ : ℝ) * (J : ℝ))) *
            ‖(autoGramMatrix hg hZ).toEuclideanLin c - obsVec f‖ ^ 2) ∧
      ∀ c : EuclideanSpace ℝ (Fin n₀ × Fin J),
        (∀ c' : EuclideanSpace ℝ (Fin n₀ × Fin J),
          (1 / ((n₀ : ℝ) * (J : ℝ))) *
            ‖(autoGramMatrix hg hZ).toEuclideanLin c - obsVec f‖ ^ 2 ≤
            (1 / ((n₀ : ℝ) * (J : ℝ))) *
              ‖(autoGramMatrix hg hZ).toEuclideanLin c' - obsVec f‖ ^ 2) →
        ‖minNormLSECoeff hg hZ f‖ ≤ ‖c‖ ∧
          (‖c‖ = ‖minNormLSECoeff hg hZ f‖ ↔ c = minNormLSECoeff hg hZ f)) ∧
    (∀ φ : AutoRKHS hg hZ,
      empiricalLoss g f (AutoRKHS.toLp hg hZ (minNormLSE hg hZ f) : ℝ → ℝ) ≤
        empiricalLoss g f (AutoRKHS.toLp hg hZ φ : ℝ → ℝ)) ∧
    (∀ ψ : AutoRKHS hg hZ,
      (∀ φ : AutoRKHS hg hZ,
        empiricalLoss g f (AutoRKHS.toLp hg hZ ψ : ℝ → ℝ) ≤
          empiricalLoss g f (AutoRKHS.toLp hg hZ φ : ℝ → ℝ)) →
      ‖minNormLSE hg hZ f‖ ^ 2 ≤ ‖ψ‖ ^ 2 ∧
        (‖ψ‖ ^ 2 = ‖minNormLSE hg hZ f‖ ^ 2 ↔ ψ = minNormLSE hg hZ f)) := by
  have hpinv : minNormLSECoeff hg hZ f = (autoGramMatrix hg hZ).pinv.toEuclideanLin (obsVec f) := by
    rw [minNormLSECoeff_def, autoGramMatrix_pinv_eq_hermitianPseudoInverse]
  have hls_min : (autoGramMatrix hg hZ).IsLeastSquaresSol (obsVec f) (minNormLSECoeff hg hZ f) := by
    rw [hpinv]; exact Matrix.isLeastSquaresSol_pinv (autoGramMatrix hg hZ) (obsVec f)
  have hmin_coeff := (isLeastSquaresSol_iff_scaled_sq hg hZ f (minNormLSECoeff hg hZ f)).mp hls_min
  have h0_orth : (0 : AutoRKHS hg hZ) ∈ (autoBasisSpan hg hZ)ᗮ := Submodule.zero_mem _
  have hloss_min :
      empiricalLoss g f (AutoRKHS.toLp hg hZ (minNormLSE hg hZ f) : ℝ → ℝ) =
        (1 / ((n₀ : ℝ) * (J : ℝ))) *
          ‖(autoGramMatrix hg hZ).toEuclideanLin (minNormLSECoeff hg hZ f) - obsVec f‖ ^ 2 := by
    simpa [minNormLSE_def] using
      empiricalLoss_add_orthogonal hg hZ f (minNormLSECoeff hg hZ f) h0_orth
  refine ⟨⟨hmin_coeff, fun c hc ↦ ?_⟩, fun φ ↦ ?_, fun ψ hψ ↦ ?_⟩
  · have hls : (autoGramMatrix hg hZ).IsLeastSquaresSol (obsVec f) c :=
      (isLeastSquaresSol_iff_scaled_sq hg hZ f c).mpr hc
    rw [hpinv]
    exact ⟨Matrix.norm_pinv_toEuclideanLin_le hls, Matrix.norm_eq_norm_pinv_iff_eq hls⟩
  · obtain ⟨c, ξ, hξ, rfl⟩ := exists_orthogonal_decomp hg hZ φ
    rw [hloss_min, empiricalLoss_add_orthogonal hg hZ f c hξ]
    exact hmin_coeff c
  · obtain ⟨c, ξ, hξ, rfl⟩ := exists_orthogonal_decomp hg hZ ψ
    have hc_min : ∀ c' : EuclideanSpace ℝ (Fin n₀ × Fin J),
        (1 / ((n₀ : ℝ) * (J : ℝ))) * ‖(autoGramMatrix hg hZ).toEuclideanLin c - obsVec f‖ ^ 2 ≤
          (1 / ((n₀ : ℝ) * (J : ℝ))) *
            ‖(autoGramMatrix hg hZ).toEuclideanLin c' - obsVec f‖ ^ 2 := by
      intro c'
      have hle := hψ (basisSynthesisMap hg hZ c')
      rw [empiricalLoss_add_orthogonal hg hZ f c hξ] at hle
      simpa using hle.trans_eq (by
        simpa using empiricalLoss_add_orthogonal hg hZ f c' h0_orth)
    have hls : (autoGramMatrix hg hZ).IsLeastSquaresSol (obsVec f) c :=
      (isLeastSquaresSol_iff_scaled_sq hg hZ f c).mpr hc_min
    have hG_eq : (autoGramMatrix hg hZ).toEuclideanLin c =
        (autoGramMatrix hg hZ).toEuclideanLin (minNormLSECoeff hg hZ f) := by
      rw [Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hls,
        Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hls_min]
    have hker : (autoGramMatrix hg hZ).toEuclideanLin (c - minNormLSECoeff hg hZ f) = 0 := by
      rw [map_sub, hG_eq, sub_self]
    have hπ_eq : basisSynthesisMap hg hZ c = minNormLSE hg hZ f := by
      rw [minNormLSE_def]
      have h0 := (ker_basisSynthesisMap_eq_ker_autoGramMatrix hg hZ _).mpr hker
      rwa [map_sub, sub_eq_zero] at h0
    have hnorm : ‖basisSynthesisMap hg hZ c + ξ‖ ^ 2 = ‖minNormLSE hg hZ f‖ ^ 2 + ‖ξ‖ ^ 2 := by
      rw [norm_sq_add_orthogonal hg hZ c hξ, ← norm_sq_basisSynthesisMap hg hZ c, hπ_eq]
    refine ⟨by linarith [sq_nonneg ‖ξ‖], ?_⟩
    rw [hnorm, hπ_eq]
    constructor
    · intro heq
      have hξ0 : ξ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
      rw [hξ0, add_zero]
    · intro heq
      have hξ0 : ξ = 0 := by
        have := congrArg (fun x ↦ x - minNormLSE hg hZ f) heq
        simpa using this
      simp [hξ0]

/-- Tikhonov regularized coefficient vector `ĉ_λ = (Σ² + n₀ J λ Σ)⁺ Σ f`. -/
noncomputable def tikhonovCoeff (f : Fin n₀ → Fin J → ℝ) (lam : ℝ) :
    EuclideanSpace ℝ (Fin n₀ × Fin J) :=
  (((autoGramMatrix hg hZ) ^ 2 +
      (((n₀ : ℝ) * (J : ℝ) * lam) • autoGramMatrix hg hZ)).hermitianPseudoInverse *
    autoGramMatrix hg hZ).toEuclideanLin (obsVec f)

/-- Definitional expansion of `tikhonovCoeff`. -/
theorem tikhonovCoeff_def (f : Fin n₀ → Fin J → ℝ) (lam : ℝ) :
    tikhonovCoeff hg hZ f lam =
      (((autoGramMatrix hg hZ) ^ 2 +
          (((n₀ : ℝ) * (J : ℝ) * lam) • autoGramMatrix hg hZ)).hermitianPseudoInverse *
        autoGramMatrix hg hZ).toEuclideanLin (obsVec f) := by rfl

/-- Tikhonov regularized estimator `φ̂_λ = ∑ ĉ_{λ,kj} ξ_{kj}` in `AutoRKHS`. -/
noncomputable def tikhonovEstimator (f : Fin n₀ → Fin J → ℝ) (lam : ℝ) : AutoRKHS hg hZ :=
  basisSynthesisMap hg hZ (tikhonovCoeff hg hZ f lam)

/-- Definitional expansion of `tikhonovEstimator`. -/
theorem tikhonovEstimator_def (f : Fin n₀ → Fin J → ℝ) (lam : ℝ) :
    tikhonovEstimator hg hZ f lam = basisSynthesisMap hg hZ (tikhonovCoeff hg hZ f lam) := by rfl

/-- Projected-ridge form of the Tikhonov coefficient vector for `λ > 0`:
`ĉ_λ = (Σ + n₀ J λ I)⁻¹ P_{range Σ} f`. -/
theorem tikhonovCoeff_eq_inv_proj (f : Fin n₀ → Fin J → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    tikhonovCoeff hg hZ f lam =
      (((autoGramMatrix hg hZ) + ((n₀ : ℝ) * (J : ℝ) * lam) • (1 : Matrix _ _ ℝ))⁻¹ *
        (autoGramMatrix hg hZ).hermitianRangeProj).toEuclideanLin (obsVec f) := by
  have hn₀ : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n₀))
  have hJ : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne J))
  have hα : 0 < (n₀ : ℝ) * (J : ℝ) * lam := by positivity
  rw [tikhonovCoeff_def,
    hermitianPseudoInverse_sq_add_smul_mul (autoGramMatrix_posSemidef hg hZ) hα]

private lemma tikhonovCoeff_normal_eq (f : Fin n₀ → Fin J → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ((1 / ((n₀ : ℝ) * (J : ℝ))) • (autoGramMatrix hg hZ) ^ 2 +
        lam • autoGramMatrix hg hZ).toEuclideanLin (tikhonovCoeff hg hZ f lam) =
      (1 / ((n₀ : ℝ) * (J : ℝ))) • (autoGramMatrix hg hZ).toEuclideanLin (obsVec f) := by
  have hn₀ : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n₀))
  have hJ : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne J))
  have hnJ_ne : (n₀ : ℝ) * (J : ℝ) ≠ 0 := by positivity
  have hα : 0 < (n₀ : ℝ) * (J : ℝ) * lam := by positivity
  let G := autoGramMatrix hg hZ
  have hPD : (G + ((n₀ : ℝ) * (J : ℝ) * lam) • (1 : Matrix _ _ ℝ)).PosDef :=
    posDef_add_smul_one_of_posSemidef (autoGramMatrix_posSemidef hg hZ) hα
  have hinvR : (G + ((n₀ : ℝ) * (J : ℝ) * lam) • (1 : Matrix _ _ ℝ)) *
      (G + ((n₀ : ℝ) * (J : ℝ) * lam) • (1 : Matrix _ _ ℝ))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hPD.isUnit)
  have hmat :
      ((1 / ((n₀ : ℝ) * (J : ℝ))) • G ^ 2 + lam • G) *
        ((G + ((n₀ : ℝ) * (J : ℝ) * lam) • 1)⁻¹ * G.hermitianRangeProj) =
      (1 / ((n₀ : ℝ) * (J : ℝ))) • G := by
    have hfac : (1 / ((n₀ : ℝ) * (J : ℝ))) • G ^ 2 + lam • G =
        (1 / ((n₀ : ℝ) * (J : ℝ))) • (G * (G + ((n₀ : ℝ) * (J : ℝ) * lam) • 1)) := by
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, ← sq, smul_add, smul_smul]
      congr 2
      field_simp [hnJ_ne]
    rw [hfac, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (G + _), hinvR, Matrix.one_mul,
      Matrix.mul_hermitianRangeProj_eq (autoGramMatrix_isHermitian hg hZ)]
  rw [tikhonovCoeff_eq_inv_proj hg hZ f hlam]
  change (((1 / ((n₀ : ℝ) * (J : ℝ))) • G ^ 2 + lam • G).toEuclideanLin ∘ₗ
      ((G + ((n₀ : ℝ) * (J : ℝ) * lam) • 1)⁻¹ * G.hermitianRangeProj).toEuclideanLin)
      (obsVec f) = (1 / ((n₀ : ℝ) * (J : ℝ))) • G.toEuclideanLin (obsVec f)
  rw [← Matrix.toLpLin_mul_same, hmat]
  simp [map_smul]

private lemma tikhonov_coeff_objective_diff (f : Fin n₀ → Fin J → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (c : EuclideanSpace ℝ (Fin n₀ × Fin J)) :
    let c_hat := tikhonovCoeff hg hZ f lam
    let G := autoGramMatrix hg hZ
    ((1 / ((n₀ : ℝ) * (J : ℝ))) * ‖G.toEuclideanLin c - obsVec f‖ ^ 2 +
        lam * ⟪c, G.toEuclideanLin c⟫_ℝ) -
      ((1 / ((n₀ : ℝ) * (J : ℝ))) * ‖G.toEuclideanLin c_hat - obsVec f‖ ^ 2 +
        lam * ⟪c_hat, G.toEuclideanLin c_hat⟫_ℝ) =
      (1 / ((n₀ : ℝ) * (J : ℝ))) * ‖G.toEuclideanLin (c - c_hat)‖ ^ 2 +
        lam * ⟪c - c_hat, G.toEuclideanLin (c - c_hat)⟫_ℝ := by
  intro c_hat G
  set δ := c - c_hat
  have hc : c = c_hat + δ := by simp [δ]
  have hsym : ∀ x y, ⟪G.toEuclideanLin x, y⟫_ℝ = ⟪x, G.toEuclideanLin y⟫_ℝ :=
    inner_toEuclideanLin_comm (autoGramMatrix_isHermitian hg hZ)
  have hnorm1 : ‖G.toEuclideanLin c - obsVec f‖ ^ 2 =
      ‖G.toEuclideanLin c_hat - obsVec f‖ ^ 2 +
        2 * ⟪G.toEuclideanLin δ, G.toEuclideanLin c_hat - obsVec f⟫_ℝ +
        ‖G.toEuclideanLin δ‖ ^ 2 := by
    rw [hc, map_add, add_sub_right_comm, norm_add_sq_real, real_inner_comm]
  have hquad : ⟪c, G.toEuclideanLin c⟫_ℝ =
      ⟪c_hat, G.toEuclideanLin c_hat⟫_ℝ + 2 * ⟪δ, G.toEuclideanLin c_hat⟫_ℝ +
        ⟪δ, G.toEuclideanLin δ⟫_ℝ := by
    rw [hc, map_add, inner_add_left, inner_add_right, inner_add_right,
      ← hsym c_hat δ, real_inner_comm (G.toEuclideanLin c_hat) δ]; ring
  have hcross :
      (1 / ((n₀ : ℝ) * (J : ℝ))) * ⟪G.toEuclideanLin δ, G.toEuclideanLin c_hat - obsVec f⟫_ℝ +
        lam * ⟪δ, G.toEuclideanLin c_hat⟫_ℝ = 0 := by
    have h1 : ⟪G.toEuclideanLin δ, G.toEuclideanLin c_hat - obsVec f⟫_ℝ =
        ⟪δ, (G ^ 2).toEuclideanLin c_hat - G.toEuclideanLin (obsVec f)⟫_ℝ := by
      rw [hsym, map_sub]
      congr 1
      have hsq : G.toEuclideanLin (G.toEuclideanLin c_hat) = (G ^ 2).toEuclideanLin c_hat := by
        rw [sq]
        exact (LinearMap.congr_fun (Matrix.toLpLin_mul_same 2 G G) c_hat).symm
      rw [hsq]
    rw [h1, ← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    have hnorm_eq := tikhonovCoeff_normal_eq hg hZ f hlam
    have hzero :
        (1 / ((n₀ : ℝ) * (J : ℝ))) • ((G ^ 2).toEuclideanLin c_hat - G.toEuclideanLin (obsVec f)) +
          lam • G.toEuclideanLin c_hat = 0 := by
      have hlin : ((1 / ((n₀ : ℝ) * (J : ℝ))) • G ^ 2 + lam • G).toEuclideanLin c_hat =
          (1 / ((n₀ : ℝ) * (J : ℝ))) • (G ^ 2).toEuclideanLin c_hat +
            lam • G.toEuclideanLin c_hat := by
        simp [map_add, map_smul]
      rw [smul_sub, sub_add_eq_add_sub, ← hlin]
      exact sub_eq_zero.mpr hnorm_eq
    rw [hzero, inner_zero_right]
  rw [hnorm1, hquad]
  linarith

/-- Finite-dimensional representer theorem for Tikhonov regularization (`λ > 0`):
(1) `tikhonovCoeff` minimizes the regularized Gram objective and solves its normal equation;
(2) `tikhonovEstimator` is the unique minimizer of `tikhonovLoss` over all of `AutoRKHS`. -/
theorem finite_representer_tikhonov (f : Fin n₀ → Fin J → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ((∀ c : EuclideanSpace ℝ (Fin n₀ × Fin J),
        (1 / ((n₀ : ℝ) * (J : ℝ))) *
            ‖(autoGramMatrix hg hZ).toEuclideanLin (tikhonovCoeff hg hZ f lam) - obsVec f‖ ^ 2 +
          lam * ⟪tikhonovCoeff hg hZ f lam,
            (autoGramMatrix hg hZ).toEuclideanLin (tikhonovCoeff hg hZ f lam)⟫_ℝ ≤
        (1 / ((n₀ : ℝ) * (J : ℝ))) *
            ‖(autoGramMatrix hg hZ).toEuclideanLin c - obsVec f‖ ^ 2 +
          lam * ⟪c, (autoGramMatrix hg hZ).toEuclideanLin c⟫_ℝ) ∧
      ((1 / ((n₀ : ℝ) * (J : ℝ))) • (autoGramMatrix hg hZ) ^ 2 +
          lam • autoGramMatrix hg hZ).toEuclideanLin (tikhonovCoeff hg hZ f lam) =
        (1 / ((n₀ : ℝ) * (J : ℝ))) • (autoGramMatrix hg hZ).toEuclideanLin (obsVec f)) ∧
    (∀ φ : AutoRKHS hg hZ,
      tikhonovLoss hg hZ f lam (tikhonovEstimator hg hZ f lam) ≤
        tikhonovLoss hg hZ f lam φ) ∧
    (∀ φ : AutoRKHS hg hZ,
      tikhonovLoss hg hZ f lam φ = tikhonovLoss hg hZ f lam (tikhonovEstimator hg hZ f lam) ↔
        φ = tikhonovEstimator hg hZ f lam) := by
  have hpos : (0 : ℝ) < 1 / ((n₀ : ℝ) * (J : ℝ)) := pos_inv_nJ
  have h0_orth : (0 : AutoRKHS hg hZ) ∈ (autoBasisSpan hg hZ)ᗮ := Submodule.zero_mem _
  have hmin_coeff : ∀ c : EuclideanSpace ℝ (Fin n₀ × Fin J),
      (1 / ((n₀ : ℝ) * (J : ℝ))) *
          ‖(autoGramMatrix hg hZ).toEuclideanLin (tikhonovCoeff hg hZ f lam) - obsVec f‖ ^ 2 +
        lam * ⟪tikhonovCoeff hg hZ f lam,
          (autoGramMatrix hg hZ).toEuclideanLin (tikhonovCoeff hg hZ f lam)⟫_ℝ ≤
      (1 / ((n₀ : ℝ) * (J : ℝ))) *
          ‖(autoGramMatrix hg hZ).toEuclideanLin c - obsVec f‖ ^ 2 +
        lam * ⟪c, (autoGramMatrix hg hZ).toEuclideanLin c⟫_ℝ := by
    intro c
    have hdiff := tikhonov_coeff_objective_diff hg hZ f hlam c
    have hnn1 : 0 ≤ (1 / ((n₀ : ℝ) * (J : ℝ))) *
        ‖(autoGramMatrix hg hZ).toEuclideanLin (c - tikhonovCoeff hg hZ f lam)‖ ^ 2 := by
      positivity
    have hnn2 : 0 ≤ lam * ⟪c - tikhonovCoeff hg hZ f lam,
        (autoGramMatrix hg hZ).toEuclideanLin (c - tikhonovCoeff hg hZ f lam)⟫_ℝ :=
      mul_nonneg hlam.le
        (inner_toEuclideanLin_nonneg_of_posSemidef (autoGramMatrix_posSemidef hg hZ) _)
    linarith
  have hloss_hat :
      tikhonovLoss hg hZ f lam (tikhonovEstimator hg hZ f lam) =
        (1 / ((n₀ : ℝ) * (J : ℝ))) *
            ‖(autoGramMatrix hg hZ).toEuclideanLin (tikhonovCoeff hg hZ f lam) - obsVec f‖ ^ 2 +
          lam * ⟪tikhonovCoeff hg hZ f lam,
            (autoGramMatrix hg hZ).toEuclideanLin (tikhonovCoeff hg hZ f lam)⟫_ℝ := by
    simpa [tikhonovEstimator_def] using
      tikhonovLoss_add_orthogonal hg hZ f lam (tikhonovCoeff hg hZ f lam) h0_orth
  refine ⟨⟨hmin_coeff, tikhonovCoeff_normal_eq hg hZ f hlam⟩, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · obtain ⟨c, ξ, hξ, rfl⟩ := exists_orthogonal_decomp hg hZ φ
    rw [hloss_hat, tikhonovLoss_add_orthogonal hg hZ f lam c hξ]
    have hnnξ : 0 ≤ lam * ‖ξ‖ ^ 2 := by positivity
    linarith [hmin_coeff c]
  · constructor
    · intro heq
      obtain ⟨c, ξ, hξ, rfl⟩ := exists_orthogonal_decomp hg hZ φ
      rw [tikhonovLoss_add_orthogonal hg hZ f lam c hξ, hloss_hat] at heq
      have hdiff := tikhonov_coeff_objective_diff hg hZ f hlam c
      have hsum : (1 / ((n₀ : ℝ) * (J : ℝ))) *
            ‖(autoGramMatrix hg hZ).toEuclideanLin (c - tikhonovCoeff hg hZ f lam)‖ ^ 2 +
          lam * ‖basisSynthesisMap hg hZ (c - tikhonovCoeff hg hZ f lam)‖ ^ 2 +
          lam * ‖ξ‖ ^ 2 = 0 := by
        rw [norm_sq_basisSynthesisMap]
        linarith
      have h1 : 0 ≤ (1 / ((n₀ : ℝ) * (J : ℝ))) *
          ‖(autoGramMatrix hg hZ).toEuclideanLin (c - tikhonovCoeff hg hZ f lam)‖ ^ 2 := by
        positivity
      have h2 : 0 ≤ lam * ‖basisSynthesisMap hg hZ (c - tikhonovCoeff hg hZ f lam)‖ ^ 2 := by
        positivity
      have h3 : 0 ≤ lam * ‖ξ‖ ^ 2 := by positivity
      have hπ0 : ‖basisSynthesisMap hg hZ (c - tikhonovCoeff hg hZ f lam)‖ ^ 2 = 0 := by
        nlinarith
      have hξ0 : ‖ξ‖ ^ 2 = 0 := by nlinarith
      have hπ_eq : basisSynthesisMap hg hZ c = tikhonovEstimator hg hZ f lam := by
        rw [tikhonovEstimator_def]
        have hsub : basisSynthesisMap hg hZ (c - tikhonovCoeff hg hZ f lam) = 0 :=
          norm_eq_zero.mp (sq_eq_zero_iff.mp hπ0)
        rwa [map_sub, sub_eq_zero] at hsub
      have hξ_eq : ξ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hξ0)
      rw [hπ_eq, hξ_eq, add_zero]
    · intro h; rw [h]

/-! ### 3. Nonsingular ridge specialization and small-regularization limit `λ → 0⁺` -/

/-- When `autoGramMatrix` is invertible and `λ > 0`, the Tikhonov coefficient vector coincides with
the standard ridge estimator `(Σ + n₀ J λ I)⁻¹ f`. -/
theorem tikhonovCoeff_of_isUnit (f : Fin n₀ → Fin J → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hunit : IsUnit (autoGramMatrix hg hZ)) :
    tikhonovCoeff hg hZ f lam =
      ((autoGramMatrix hg hZ) +
        ((n₀ : ℝ) * (J : ℝ) * lam) • (1 : Matrix _ _ ℝ))⁻¹.toEuclideanLin (obsVec f) := by
  rw [tikhonovCoeff_eq_inv_proj hg hZ f hlam]
  have h1 : 1 - (autoGramMatrix hg hZ) * (autoGramMatrix hg hZ).hermitianPseudoInverse = 0 :=
    Matrix.one_sub_mul_hermitianPseudoInverse_of_isUnit (autoGramMatrix_isHermitian hg hZ) hunit
  have hproj : (autoGramMatrix hg hZ).hermitianRangeProj = 1 := by
    rw [Matrix.hermitianRangeProj_def]
    exact (sub_eq_zero.mp h1).symm
  rw [hproj, Matrix.mul_one]

/-- As `λ → 0⁺`, the Tikhonov coefficient vector converges to the minimal-norm LSE coefficient
vector `Σ⁺ f`. -/
theorem tendsto_tikhonovCoeff_zero (f : Fin n₀ → Fin J → ℝ) :
    Tendsto (fun lam ↦ tikhonovCoeff hg hZ f lam)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (minNormLSECoeff hg hZ f)) := by
  let G := autoGramMatrix hg hZ
  let S := CFC.sqrt G
  have hG_psd : G.PosSemidef := autoGramMatrix_posSemidef hg hZ
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have hS_h : S.IsHermitian := hS_psd.isHermitian
  have hSS : S * S = G := CFC.sqrt_mul_sqrt_self G hG_psd.nonneg
  have hS_pinv : S.pinv = S.hermitianPseudoInverse :=
    pinv_eq_hermitianPseudoInverse_of_isHermitian hS_h
  have heq : ∀ lam : ℝ, 0 < lam →
      tikhonovCoeff hg hZ f lam =
        (S.tikhonovMatrix ((n₀ : ℝ) * (J : ℝ) * lam)).toEuclideanLin
          (S.hermitianPseudoInverse.toEuclideanLin (obsVec f)) := by
    intro lam hlam
    rw [tikhonovCoeff_eq_inv_proj hg hZ f hlam, Matrix.tikhonovMatrix_def, hS_h.eq, hSS]
    have hmat : (G + ((n₀ : ℝ) * (J : ℝ) * lam) • (1 : Matrix _ _ ℝ))⁻¹ * G.hermitianRangeProj =
        ((G + ((n₀ : ℝ) * (J : ℝ) * lam) • (1 : Matrix _ _ ℝ))⁻¹ * S) *
          S.hermitianPseudoInverse := by
      rw [Matrix.mul_assoc, ← Matrix.hermitianRangeProj_def S,
        Matrix.hermitianRangeProj_cfc_sqrt hG_psd]
    rw [hmat]
    exact LinearMap.congr_fun (Matrix.toLpLin_mul_same 2 _ _) (obsVec f)
  have hlim_S :
      Tendsto (fun μ : ℝ ↦ (S.tikhonovMatrix μ).toEuclideanLin
          (S.hermitianPseudoInverse.toEuclideanLin (obsVec f)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (S.pinv.toEuclideanLin (S.hermitianPseudoInverse.toEuclideanLin (obsVec f)))) :=
    Matrix.tendsto_tikhonovMatrix_toEuclideanLin_nhdsWithin_zero S
      (S.hermitianPseudoInverse.toEuclideanLin (obsVec f))
  have htarget : S.pinv.toEuclideanLin (S.hermitianPseudoInverse.toEuclideanLin (obsVec f)) =
      minNormLSECoeff hg hZ f := by
    rw [hS_pinv, minNormLSECoeff_def]
    change (S.hermitianPseudoInverse.toEuclideanLin ∘ₗ
        S.hermitianPseudoInverse.toEuclideanLin) (obsVec f) =
      G.hermitianPseudoInverse.toEuclideanLin (obsVec f)
    rw [← Matrix.toLpLin_mul_same, cfc_sqrt_hermitianPseudoInverse_mul_self hG_psd]
  rw [htarget] at hlim_S
  have hn₀ : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n₀))
  have hJ : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne J))
  have hscale : Tendsto (fun lam : ℝ ↦ (n₀ : ℝ) * (J : ℝ) * lam)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun lam : ℝ ↦ (n₀ : ℝ) * (J : ℝ) * lam) :=
        continuous_const.mul continuous_id
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      change 0 < (n₀ : ℝ) * (J : ℝ) * lam
      have hlam' : 0 < lam := hlam
      positivity
  refine (hlim_S.comp hscale).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact (heq lam hlam).symm

/-- As `λ → 0⁺`, the Tikhonov estimator converges in `AutoRKHS` to the minimal-norm LSE. -/
theorem tendsto_tikhonovEstimator_zero (f : Fin n₀ → Fin J → ℝ) :
    Tendsto (fun lam ↦ tikhonovEstimator hg hZ f lam)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (minNormLSE hg hZ f)) := by
  have hcont : Continuous (basisSynthesisMap hg hZ) := (basisSynthesisMap hg hZ).continuous
  change Tendsto (fun lam ↦ basisSynthesisMap hg hZ (tikhonovCoeff hg hZ f lam))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (basisSynthesisMap hg hZ (minNormLSECoeff hg hZ f)))
  exact (hcont.tendsto (minNormLSECoeff hg hZ f)).comp (tendsto_tikhonovCoeff_zero hg hZ f)

/-! ### 4. Uniqueness of the function-space minimizer under singular Gram matrices -/

/-- Characterization of all least-squares coefficient minimizers as `c̃ + ker Σ`, and uniqueness
of the corresponding synthesized function in `AutoRKHS`. -/
theorem remark_unique_function_minimizer_lse (f : Fin n₀ → Fin J → ℝ) :
    (∀ c : EuclideanSpace ℝ (Fin n₀ × Fin J),
      (∀ c' : EuclideanSpace ℝ (Fin n₀ × Fin J),
        (1 / ((n₀ : ℝ) * (J : ℝ))) * ‖(autoGramMatrix hg hZ).toEuclideanLin c - obsVec f‖ ^ 2 ≤
          (1 / ((n₀ : ℝ) * (J : ℝ))) *
            ‖(autoGramMatrix hg hZ).toEuclideanLin c' - obsVec f‖ ^ 2) ↔
      c - minNormLSECoeff hg hZ f ∈ LinearMap.ker (autoGramMatrix hg hZ).toEuclideanLin) ∧
    (∀ c₁ c₂ : EuclideanSpace ℝ (Fin n₀ × Fin J),
      (∀ c' : EuclideanSpace ℝ (Fin n₀ × Fin J),
        (1 / ((n₀ : ℝ) * (J : ℝ))) * ‖(autoGramMatrix hg hZ).toEuclideanLin c₁ - obsVec f‖ ^ 2 ≤
          (1 / ((n₀ : ℝ) * (J : ℝ))) *
            ‖(autoGramMatrix hg hZ).toEuclideanLin c' - obsVec f‖ ^ 2) →
      (∀ c' : EuclideanSpace ℝ (Fin n₀ × Fin J),
        (1 / ((n₀ : ℝ) * (J : ℝ))) * ‖(autoGramMatrix hg hZ).toEuclideanLin c₂ - obsVec f‖ ^ 2 ≤
          (1 / ((n₀ : ℝ) * (J : ℝ))) *
            ‖(autoGramMatrix hg hZ).toEuclideanLin c' - obsVec f‖ ^ 2) →
      basisSynthesisMap hg hZ c₁ = basisSynthesisMap hg hZ c₂ ∧
        basisSynthesisMap hg hZ c₁ = minNormLSE hg hZ f) := by
  have hpinv : minNormLSECoeff hg hZ f = (autoGramMatrix hg hZ).pinv.toEuclideanLin (obsVec f) := by
    rw [minNormLSECoeff_def, autoGramMatrix_pinv_eq_hermitianPseudoInverse]
  have hls_min : (autoGramMatrix hg hZ).IsLeastSquaresSol (obsVec f) (minNormLSECoeff hg hZ f) := by
    rw [hpinv]; exact Matrix.isLeastSquaresSol_pinv (autoGramMatrix hg hZ) (obsVec f)
  have hchar : ∀ c : EuclideanSpace ℝ (Fin n₀ × Fin J),
      (∀ c' : EuclideanSpace ℝ (Fin n₀ × Fin J),
        (1 / ((n₀ : ℝ) * (J : ℝ))) * ‖(autoGramMatrix hg hZ).toEuclideanLin c - obsVec f‖ ^ 2 ≤
          (1 / ((n₀ : ℝ) * (J : ℝ))) *
            ‖(autoGramMatrix hg hZ).toEuclideanLin c' - obsVec f‖ ^ 2) ↔
      c - minNormLSECoeff hg hZ f ∈ LinearMap.ker (autoGramMatrix hg hZ).toEuclideanLin := by
    intro c
    rw [← isLeastSquaresSol_iff_scaled_sq hg hZ f c,
      Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq,
      ← Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hls_min,
      LinearMap.mem_ker, map_sub, sub_eq_zero]
  refine ⟨hchar, fun c₁ c₂ hc₁ hc₂ ↦ ?_⟩
  have h1 : c₁ - minNormLSECoeff hg hZ f ∈ LinearMap.ker (autoGramMatrix hg hZ).toEuclideanLin :=
    (hchar c₁).mp hc₁
  have h2 : c₂ - minNormLSECoeff hg hZ f ∈ LinearMap.ker (autoGramMatrix hg hZ).toEuclideanLin :=
    (hchar c₂).mp hc₂
  have hπ1 : basisSynthesisMap hg hZ c₁ = minNormLSE hg hZ f := by
    rw [minNormLSE_def]
    have h0 := (ker_basisSynthesisMap_eq_ker_autoGramMatrix hg hZ _).mpr h1
    rwa [map_sub, sub_eq_zero] at h0
  have hπ2 : basisSynthesisMap hg hZ c₂ = minNormLSE hg hZ f := by
    rw [minNormLSE_def]
    have h0 := (ker_basisSynthesisMap_eq_ker_autoGramMatrix hg hZ _).mpr h2
    rwa [map_sub, sub_eq_zero] at h0
  exact ⟨hπ1.trans hπ2.symm, hπ1⟩

/-- For `λ > 0`, any two minimizers of the regularized Gram objective differ by an element of
`ker Σ` and synthesize the same function `tikhonovEstimator` in `AutoRKHS`. -/
theorem remark_unique_function_minimizer_tikhonov (f : Fin n₀ → Fin J → ℝ) {lam : ℝ}
    (hlam : 0 < lam) (c₁ c₂ : EuclideanSpace ℝ (Fin n₀ × Fin J))
    (hc₁ : ∀ c' : EuclideanSpace ℝ (Fin n₀ × Fin J),
      (1 / ((n₀ : ℝ) * (J : ℝ))) * ‖(autoGramMatrix hg hZ).toEuclideanLin c₁ - obsVec f‖ ^ 2 +
          lam * ⟪c₁, (autoGramMatrix hg hZ).toEuclideanLin c₁⟫_ℝ ≤
        (1 / ((n₀ : ℝ) * (J : ℝ))) * ‖(autoGramMatrix hg hZ).toEuclideanLin c' - obsVec f‖ ^ 2 +
          lam * ⟪c', (autoGramMatrix hg hZ).toEuclideanLin c'⟫_ℝ)
    (hc₂ : ∀ c' : EuclideanSpace ℝ (Fin n₀ × Fin J),
      (1 / ((n₀ : ℝ) * (J : ℝ))) * ‖(autoGramMatrix hg hZ).toEuclideanLin c₂ - obsVec f‖ ^ 2 +
          lam * ⟪c₂, (autoGramMatrix hg hZ).toEuclideanLin c₂⟫_ℝ ≤
        (1 / ((n₀ : ℝ) * (J : ℝ))) * ‖(autoGramMatrix hg hZ).toEuclideanLin c' - obsVec f‖ ^ 2 +
          lam * ⟪c', (autoGramMatrix hg hZ).toEuclideanLin c'⟫_ℝ) :
    c₁ - c₂ ∈ LinearMap.ker (autoGramMatrix hg hZ).toEuclideanLin ∧
      basisSynthesisMap hg hZ c₁ = basisSynthesisMap hg hZ c₂ ∧
      basisSynthesisMap hg hZ c₁ = tikhonovEstimator hg hZ f lam := by
  have hpos : (0 : ℝ) < 1 / ((n₀ : ℝ) * (J : ℝ)) := pos_inv_nJ
  have hmin_hat := (finite_representer_tikhonov hg hZ f hlam).1.1
  have hker_of_min : ∀ c : EuclideanSpace ℝ (Fin n₀ × Fin J),
      (∀ c' : EuclideanSpace ℝ (Fin n₀ × Fin J),
        (1 / ((n₀ : ℝ) * (J : ℝ))) * ‖(autoGramMatrix hg hZ).toEuclideanLin c - obsVec f‖ ^ 2 +
            lam * ⟪c, (autoGramMatrix hg hZ).toEuclideanLin c⟫_ℝ ≤
          (1 / ((n₀ : ℝ) * (J : ℝ))) * ‖(autoGramMatrix hg hZ).toEuclideanLin c' - obsVec f‖ ^ 2 +
            lam * ⟪c', (autoGramMatrix hg hZ).toEuclideanLin c'⟫_ℝ) →
      c - tikhonovCoeff hg hZ f lam ∈ LinearMap.ker (autoGramMatrix hg hZ).toEuclideanLin ∧
        basisSynthesisMap hg hZ c = tikhonovEstimator hg hZ f lam := by
    intro c hc
    have hle1 := hc (tikhonovCoeff hg hZ f lam)
    have hle2 := hmin_hat c
    have hdiff := tikhonov_coeff_objective_diff hg hZ f hlam c
    have hsum : (1 / ((n₀ : ℝ) * (J : ℝ))) *
          ‖(autoGramMatrix hg hZ).toEuclideanLin (c - tikhonovCoeff hg hZ f lam)‖ ^ 2 +
        lam * ‖basisSynthesisMap hg hZ (c - tikhonovCoeff hg hZ f lam)‖ ^ 2 = 0 := by
      rw [norm_sq_basisSynthesisMap]; linarith
    have h1 : 0 ≤ (1 / ((n₀ : ℝ) * (J : ℝ))) *
        ‖(autoGramMatrix hg hZ).toEuclideanLin (c - tikhonovCoeff hg hZ f lam)‖ ^ 2 := by
      positivity
    have h2 : 0 ≤ lam * ‖basisSynthesisMap hg hZ (c - tikhonovCoeff hg hZ f lam)‖ ^ 2 := by
      positivity
    have hπ0 : basisSynthesisMap hg hZ (c - tikhonovCoeff hg hZ f lam) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))
    have hker : (autoGramMatrix hg hZ).toEuclideanLin (c - tikhonovCoeff hg hZ f lam) = 0 :=
      (ker_basisSynthesisMap_eq_ker_autoGramMatrix hg hZ _).mp hπ0
    refine ⟨hker, ?_⟩
    rw [tikhonovEstimator_def]
    rwa [map_sub, sub_eq_zero] at hπ0
  obtain ⟨hk1, hπ1⟩ := hker_of_min c₁ hc₁
  obtain ⟨hk2, hπ2⟩ := hker_of_min c₂ hc₂
  have hsub : c₁ - c₂ = (c₁ - tikhonovCoeff hg hZ f lam) - (c₂ - tikhonovCoeff hg hZ f lam) := by
    abel
  refine ⟨?_, hπ1.trans hπ2.symm, hπ1⟩
  rw [hsub]
  exact Submodule.sub_mem _ hk1 hk2

/-! ### 5. Sampled reproducing-kernel basis functions -/

/-- Reproducing-kernel section `Ḡ(t, ·)` in `AutoRKHS` at a point `t ∈ [0, 1]`. -/
noncomputable def rkhsBasisFun (t : Set.Icc (0 : ℝ) 1) : AutoRKHS hg hZ :=
  let _ := autoRKHS_instRKHS hg hZ
  RKHS.kerFun (AutoRKHS hg hZ) t (1 : ℝ)

/-- Definitional expansion of `rkhsBasisFun`. -/
theorem rkhsBasisFun_def (t : Set.Icc (0 : ℝ) 1) :
    let _ := autoRKHS_instRKHS hg hZ
    rkhsBasisFun hg hZ t = RKHS.kerFun (AutoRKHS hg hZ) t (1 : ℝ) := by rfl

/-- Inner product of two reproducing-kernel sections equals `autoKernel` under continuity of `g`. -/
theorem inner_rkhsBasisFun (hcont : ∀ k j, ContinuousOn (g k j) (Set.Icc (0 : ℝ) 1))
    (t₁ t₂ : Set.Icc (0 : ℝ) 1) :
    ⟪rkhsBasisFun hg hZ t₁, rkhsBasisFun hg hZ t₂⟫_ℝ = autoKernel g t₁.1 t₂.1 := by
  let _ := autoRKHS_instRKHS hg hZ
  have h1 := RKHS.kernel_inner (H := AutoRKHS hg hZ) t₂ t₁ (1 : ℝ) (1 : ℝ)
  have h2 := autoRKHS_kernel_eq hg hZ hcont t₂ t₁
  rw [rkhsBasisFun_def, rkhsBasisFun_def]
  have h3 : ⟪RKHS.kerFun (AutoRKHS hg hZ) t₁ (1 : ℝ),
      RKHS.kerFun (AutoRKHS hg hZ) t₂ (1 : ℝ)⟫_ℝ =
      RKHS.kernel (AutoRKHS hg hZ) t₂ t₁ (1 : ℝ) := by
    rw [← h1]
    simp [RCLike.inner_apply, conj_trivial]
  rw [h3, h2, autoKernel_symm]

omit [NeZero n₀] [NeZero J] in
/-- Sampled reproducing-kernel Gram matrix `Ḡ_s(l, l') = Ḡ(s_l, s_{l'})`. -/
noncomputable def sampleKernelGramMatrix {n_s : ℕ} (g : Fin n₀ → Fin J → ℝ → ℝ)
    (s : Fin n_s → Set.Icc (0 : ℝ) 1) : Matrix (Fin n_s) (Fin n_s) ℝ :=
  Matrix.of fun l l' ↦ autoKernel g (s l).1 (s l').1

omit [NeZero n₀] [NeZero J] in
/-- Entrywise evaluation of `sampleKernelGramMatrix`. -/
@[simp] theorem sampleKernelGramMatrix_apply {n_s : ℕ} (g : Fin n₀ → Fin J → ℝ → ℝ)
    (s : Fin n_s → Set.Icc (0 : ℝ) 1) (l l' : Fin n_s) :
    sampleKernelGramMatrix g s l l' = autoKernel g (s l).1 (s l').1 := by rfl

/-- Sampled forward Gram matrix `A(l, l') = ⟨L_{Ḡ} Ḡ(s_l, ·), Ḡ(s_{l'}, ·)⟩_{L^2_ρ}`. -/
noncomputable def sampleForwardGramMatrix {n_s : ℕ} (s : Fin n_s → Set.Icc (0 : ℝ) 1) :
    Matrix (Fin n_s) (Fin n_s) ℝ :=
  Matrix.of fun l l' ↦
    ⟪integralOp hg hZ (AutoRKHS.toLp hg hZ (rkhsBasisFun hg hZ (s l))),
      AutoRKHS.toLp hg hZ (rkhsBasisFun hg hZ (s l'))⟫_ℝ

/-- Entrywise evaluation of `sampleForwardGramMatrix`. -/
@[simp] theorem sampleForwardGramMatrix_apply {n_s : ℕ} (s : Fin n_s → Set.Icc (0 : ℝ) 1)
    (l l' : Fin n_s) :
    sampleForwardGramMatrix hg hZ s l l' =
      ⟪integralOp hg hZ (AutoRKHS.toLp hg hZ (rkhsBasisFun hg hZ (s l))),
        AutoRKHS.toLp hg hZ (rkhsBasisFun hg hZ (s l'))⟫_ℝ := by rfl

/-- Sampled data vector `b(l) = ⟨φ^D, Ḡ(s_l, ·)⟩_{L^2_ρ}`. -/
noncomputable def sampleDataVec {n_s : ℕ} (f : Fin n₀ → Fin J → ℝ)
    (s : Fin n_s → Set.Icc (0 : ℝ) 1) : EuclideanSpace ℝ (Fin n_s) :=
  WithLp.toLp 2 fun l ↦
    ⟪rieszDataElement hg hZ f, AutoRKHS.toLp hg hZ (rkhsBasisFun hg hZ (s l))⟫_ℝ

/-- Entrywise evaluation of `sampleDataVec`. -/
@[simp] theorem sampleDataVec_apply {n_s : ℕ} (f : Fin n₀ → Fin J → ℝ)
    (s : Fin n_s → Set.Icc (0 : ℝ) 1) (l : Fin n_s) :
    sampleDataVec hg hZ f s l =
      ⟪rieszDataElement hg hZ f, AutoRKHS.toLp hg hZ (rkhsBasisFun hg hZ (s l))⟫_ℝ := by rfl

/-- Squared RKHS norm of a linear combination of sampled reproducing-kernel sections equals the
quadratic form of `sampleKernelGramMatrix`. -/
theorem norm_sq_sum_rkhsBasisFun {n_s : ℕ}
    (hcont : ∀ k j, ContinuousOn (g k j) (Set.Icc (0 : ℝ) 1))
    (s : Fin n_s → Set.Icc (0 : ℝ) 1) (a : EuclideanSpace ℝ (Fin n_s)) :
    ‖∑ l : Fin n_s, a l • rkhsBasisFun hg hZ (s l)‖ ^ 2 =
      ⟪a, (sampleKernelGramMatrix g s).toEuclideanLin a⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner, inner_toEuclideanLin_eq_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, inner_rkhsBasisFun hg hZ hcont,
    sampleKernelGramMatrix_apply]
  ring

/-- Symmetry and positive semidefiniteness of `sampleKernelGramMatrix`. -/
theorem sampleKernelGramMatrix_posSemidef {n_s : ℕ}
    (hg : IsUniformlyBounded g) (hZ : 0 < normalizationConst g)
    (hcont : ∀ k j, ContinuousOn (g k j) (Set.Icc (0 : ℝ) 1))
    (s : Fin n_s → Set.Icc (0 : ℝ) 1) :
    (sampleKernelGramMatrix g s).PosSemidef := by
  refine posSemidef_of_inner_nonneg ?_ fun a ↦ ?_
  · ext l l'
    simp [Matrix.conjTranspose_apply, autoKernel_symm]
  · rw [← norm_sq_sum_rkhsBasisFun hg hZ hcont s a]; positivity

/-- Quadratic-form identity for `sampleForwardGramMatrix`. -/
theorem inner_sampleForwardGramMatrix {n_s : ℕ} (s : Fin n_s → Set.Icc (0 : ℝ) 1)
    (a : EuclideanSpace ℝ (Fin n_s)) :
    ⟪integralOp hg hZ (AutoRKHS.toLp hg hZ (∑ l : Fin n_s, a l • rkhsBasisFun hg hZ (s l))),
        AutoRKHS.toLp hg hZ (∑ l : Fin n_s, a l • rkhsBasisFun hg hZ (s l))⟫_ℝ =
      ⟪a, (sampleForwardGramMatrix hg hZ s).toEuclideanLin a⟫_ℝ := by
  rw [map_sum, map_sum, sum_inner, inner_toEuclideanLin_eq_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right, sampleForwardGramMatrix_apply]
  ring

/-- Positive semidefiniteness of `sampleForwardGramMatrix`. -/
theorem sampleForwardGramMatrix_posSemidef {n_s : ℕ} (s : Fin n_s → Set.Icc (0 : ℝ) 1) :
    (sampleForwardGramMatrix hg hZ s).PosSemidef := by
  refine posSemidef_of_inner_nonneg ?_ fun a ↦ ?_
  · ext l l'
    simp only [Matrix.conjTranspose_apply, star_trivial, sampleForwardGramMatrix_apply]
    have hsym : ⟪integralOp hg hZ (AutoRKHS.toLp hg hZ (rkhsBasisFun hg hZ (s l'))),
        AutoRKHS.toLp hg hZ (rkhsBasisFun hg hZ (s l))⟫_ℝ =
        ⟪AutoRKHS.toLp hg hZ (rkhsBasisFun hg hZ (s l')),
          integralOp hg hZ (AutoRKHS.toLp hg hZ (rkhsBasisFun hg hZ (s l)))⟫_ℝ :=
      integralOp_isSymmetric hg hZ
        (AutoRKHS.toLp hg hZ (rkhsBasisFun hg hZ (s l')))
        (AutoRKHS.toLp hg hZ (rkhsBasisFun hg hZ (s l)))
    rw [hsym, real_inner_comm]
  · rw [← inner_sampleForwardGramMatrix hg hZ s a]
    exact integralOp_inner_nonneg hg hZ _

/-- Linear-form identity for `sampleDataVec`. -/
theorem inner_sampleDataVec {n_s : ℕ} (f : Fin n₀ → Fin J → ℝ)
    (s : Fin n_s → Set.Icc (0 : ℝ) 1) (a : EuclideanSpace ℝ (Fin n_s)) :
    ⟪rieszDataElement hg hZ f,
        AutoRKHS.toLp hg hZ (∑ l : Fin n_s, a l • rkhsBasisFun hg hZ (s l))⟫_ℝ =
      ⟪a, sampleDataVec hg hZ f s⟫_ℝ := by
  rw [map_sum, inner_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, real_inner_smul_right, RCLike.inner_apply, conj_trivial, sampleDataVec_apply,
    mul_comm]

/-- Quadratic expansion of the Tikhonov loss restricted to the span of sampled reproducing-kernel
sections. -/
theorem tikhonovLoss_sum_rkhsBasisFun {n_s : ℕ}
    (hcont : ∀ k j, ContinuousOn (g k j) (Set.Icc (0 : ℝ) 1))
    (f : Fin n₀ → Fin J → ℝ) (s : Fin n_s → Set.Icc (0 : ℝ) 1) (lam : ℝ)
    (a : EuclideanSpace ℝ (Fin n_s)) :
    tikhonovLoss hg hZ f lam (∑ l : Fin n_s, a l • rkhsBasisFun hg hZ (s l)) =
      ⟪a, (sampleForwardGramMatrix hg hZ s +
          lam • sampleKernelGramMatrix g s).toEuclideanLin a⟫_ℝ -
        2 * ⟪a, sampleDataVec hg hZ f s⟫_ℝ +
        (1 / ((n₀ : ℝ) * (J : ℝ))) * ∑ k : Fin n₀, ∑ j : Fin J, (f k j) ^ 2 := by
  rw [tikhonovLoss_def, empiricalLoss_eq_quadratic hg hZ f,
    inner_sampleForwardGramMatrix hg hZ s a, inner_sampleDataVec hg hZ f s a,
    norm_sq_sum_rkhsBasisFun hg hZ hcont s a]
  have hadd : ⟪a, (sampleForwardGramMatrix hg hZ s +
        lam • sampleKernelGramMatrix g s).toEuclideanLin a⟫_ℝ =
      ⟪a, (sampleForwardGramMatrix hg hZ s).toEuclideanLin a⟫_ℝ +
        lam * ⟪a, (sampleKernelGramMatrix g s).toEuclideanLin a⟫_ℝ := by
    simp [map_add, map_smul, inner_add_right, real_inner_smul_right]
  rw [hadd]; ring

/-- For `λ > 0`, the pseudoinverse solution `â_λ = (A + λ Ḡ_s)⁺ b` minimizes the Tikhonov loss
over all linear combinations of the sampled reproducing-kernel sections. -/
theorem isMin_tikhonovLoss_sum_rkhsBasisFun {n_s : ℕ}
    (hcont : ∀ k j, ContinuousOn (g k j) (Set.Icc (0 : ℝ) 1))
    (f : Fin n₀ → Fin J → ℝ) (s : Fin n_s → Set.Icc (0 : ℝ) 1) {lam : ℝ} (hlam : 0 < lam) :
    let Q := sampleForwardGramMatrix hg hZ s + lam • sampleKernelGramMatrix g s
    let a_hat := Q.hermitianPseudoInverse.toEuclideanLin (sampleDataVec hg hZ f s)
    ∀ a : EuclideanSpace ℝ (Fin n_s),
      tikhonovLoss hg hZ f lam (∑ l : Fin n_s, a_hat l • rkhsBasisFun hg hZ (s l)) ≤
        tikhonovLoss hg hZ f lam (∑ l : Fin n_s, a l • rkhsBasisFun hg hZ (s l)) := by
  intro Q a_hat a
  have hA_psd : (sampleForwardGramMatrix hg hZ s).PosSemidef :=
    sampleForwardGramMatrix_posSemidef hg hZ s
  have hG_psd : (sampleKernelGramMatrix g s).PosSemidef :=
    sampleKernelGramMatrix_posSemidef hg hZ hcont s
  have hQ_psd : Q.PosSemidef := hA_psd.add (hG_psd.smul hlam.le)
  have hQ_h : Q.IsHermitian := hQ_psd.isHermitian
  have hsym : ∀ x y, ⟪Q.toEuclideanLin x, y⟫_ℝ = ⟪x, Q.toEuclideanLin y⟫_ℝ :=
    inner_toEuclideanLin_comm hQ_h
  have hb_mem : sampleDataVec hg hZ f s ∈ LinearMap.range Q.toEuclideanLin := by
    have horth : (LinearMap.range Q.toEuclideanLin)ᗮ = LinearMap.ker Q.toEuclideanLin := by
      ext v
      simp only [Submodule.mem_orthogonal, LinearMap.mem_range, LinearMap.mem_ker]
      refine ⟨fun hv ↦ inner_self_eq_zero (𝕜 := ℝ) |>.mp ?_, fun hv _ ⟨u, hu⟩ ↦ ?_⟩
      · rw [← hsym (Q.toEuclideanLin v) v]; exact hv _ ⟨Q.toEuclideanLin v, rfl⟩
      · rw [← hu, hsym u v, hv, inner_zero_right]
    have _ : CompleteSpace (LinearMap.range Q.toEuclideanLin) :=
      (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
    rw [← Submodule.orthogonal_orthogonal (LinearMap.range Q.toEuclideanLin), horth]
    intro v hv
    have hQv : Q.toEuclideanLin v = 0 := hv
    have hq0 : ⟪v, (sampleForwardGramMatrix hg hZ s).toEuclideanLin v⟫_ℝ +
        lam * ⟪v, (sampleKernelGramMatrix g s).toEuclideanLin v⟫_ℝ = 0 := by
      have h0 : ⟪v, Q.toEuclideanLin v⟫_ℝ = 0 := by rw [hQv, inner_zero_right]
      simpa [Q, map_add, map_smul, inner_add_right, real_inner_smul_right] using h0
    have h1 : 0 ≤ ⟪v, (sampleForwardGramMatrix hg hZ s).toEuclideanLin v⟫_ℝ :=
      inner_toEuclideanLin_nonneg_of_posSemidef hA_psd v
    have h2 : 0 ≤ ⟪v, (sampleKernelGramMatrix g s).toEuclideanLin v⟫_ℝ :=
      inner_toEuclideanLin_nonneg_of_posSemidef hG_psd v
    have hG0 : ⟪v, (sampleKernelGramMatrix g s).toEuclideanLin v⟫_ℝ = 0 := by nlinarith
    have hsum0 : ∑ l : Fin n_s, v l • rkhsBasisFun hg hZ (s l) = 0 := by
      have hsq : ‖∑ l : Fin n_s, v l • rkhsBasisFun hg hZ (s l)‖ ^ 2 = 0 := by
        rw [norm_sq_sum_rkhsBasisFun hg hZ hcont s v, hG0]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rw [← inner_sampleDataVec hg hZ f s v, hsum0, map_zero, inner_zero_right]
  have hQa : Q.toEuclideanLin a_hat = sampleDataVec hg hZ f s := by
    have hproj := (Matrix.toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hQ_h
      (sampleDataVec hg hZ f s)).mpr hb_mem
    rw [Matrix.hermitianRangeProj_def] at hproj
    simpa [a_hat, Matrix.toLpLin_mul_same] using hproj
  rw [tikhonovLoss_sum_rkhsBasisFun hg hZ hcont f s lam a_hat,
    tikhonovLoss_sum_rkhsBasisFun hg hZ hcont f s lam a]
  set δ := a - a_hat
  have ha : a = a_hat + δ := by simp [δ]
  have hdiff : (⟪a, Q.toEuclideanLin a⟫_ℝ - 2 * ⟪a, sampleDataVec hg hZ f s⟫_ℝ) -
      (⟪a_hat, Q.toEuclideanLin a_hat⟫_ℝ - 2 * ⟪a_hat, sampleDataVec hg hZ f s⟫_ℝ) =
      ⟪δ, Q.toEuclideanLin δ⟫_ℝ := by
    rw [ha, map_add, inner_add_left, inner_add_right, inner_add_right, inner_add_left,
      ← hsym a_hat δ, real_inner_comm (Q.toEuclideanLin a_hat) δ, hQa,
      real_inner_comm (sampleDataVec hg hZ f s) δ]
    ring
  have hnn : 0 ≤ ⟪δ, Q.toEuclideanLin δ⟫_ℝ := inner_toEuclideanLin_nonneg_of_posSemidef hQ_psd δ
  linarith

end Papers.arxiv_2507_11944
