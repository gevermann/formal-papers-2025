module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykola Bordyuh, Djork-Arné Clevert, Marco
   Bertolini, "Exact Solutions to the Quantum Schrödinger Bridge Problem", arXiv:2509.25980
   (v1), https://arxiv.org/abs/2509.25980. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25980.BohmPotential
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Single-Gaussian Regularity, Bohm Potential, and Internal Potential Energy

Formalization under standard Lean axioms of the smoothness, integrability, score, log-Laplacian,
closed-form Bohm potential, and total internal potential energy of a nondegenerate multivariate
Gaussian distribution on `EuclideanSpace ℝ (Fin d)` (Section 2.3 and Appendix C of
`arXiv:2509.25980v1`):

1. **Single-Gaussian Regularity and Normalization**:
   Smoothness `contDiff_multivariateGaussianPDFReal`, global and pointwise differentiability
   `differentiable_multivariateGaussianPDFReal` and
   `differentiableAt_multivariateGaussianPDFReal`, Lebesgue integrability
   `integrable_multivariateGaussianPDFReal`, and unit normalization
   `integral_multivariateGaussianPDFReal_eq_one`.
2. **Quadratic-Form and Affine Differential Calculus**:
   Gradient `eucGrad_inner_toEuclideanLin`, divergence `eucDiv_toEuclideanLin_sub`, and Laplacian
   `eucLaplacian_inner_toEuclideanLin` on `EuclideanSpace ℝ (Fin d)`.
3. **Single-Gaussian Score, Bohm Potential, and Total Internal Potential Energy**:
   Score `logGrad_multivariateGaussianPDFReal`, gradient `eucGrad_multivariateGaussianPDFReal`,
   log-Laplacian `eucLaplacian_log_multivariateGaussianPDFReal`, closed-form potential
   `gaussianBohmPotential`, Bohm potential identity `bohmPotential_multivariateGaussianPDFReal`,
   and total internal potential energy `integral_gaussianBohmPotential_multivariateGaussian` and
   `integral_bohmPotential_multivariateGaussianPDFReal`.

## Main declarations

* `Papers.arxiv_2509_25980.contDiff_multivariateGaussianPDFReal`,
  `Papers.arxiv_2509_25980.differentiable_multivariateGaussianPDFReal`,
  `Papers.arxiv_2509_25980.differentiableAt_multivariateGaussianPDFReal`,
  `Papers.arxiv_2509_25980.integrable_multivariateGaussianPDFReal`,
  `Papers.arxiv_2509_25980.integral_multivariateGaussianPDFReal_eq_one`.
* `Papers.arxiv_2509_25980.eucGrad_inner_toEuclideanLin`,
  `Papers.arxiv_2509_25980.eucDiv_toEuclideanLin_sub`,
  `Papers.arxiv_2509_25980.eucLaplacian_inner_toEuclideanLin`.
* `Papers.arxiv_2509_25980.logGrad_multivariateGaussianPDFReal`,
  `Papers.arxiv_2509_25980.eucGrad_multivariateGaussianPDFReal`,
  `Papers.arxiv_2509_25980.eucLaplacian_log_multivariateGaussianPDFReal`,
  `Papers.arxiv_2509_25980.gaussianBohmPotential`,
  `Papers.arxiv_2509_25980.bohmPotential_multivariateGaussianPDFReal`,
  `Papers.arxiv_2509_25980.integral_gaussianBohmPotential_multivariateGaussian`,
  `Papers.arxiv_2509_25980.integral_bohmPotential_multivariateGaussianPDFReal`.

## Source correspondence

`main_text_arxiv.tex`:
* Section 2.3 & Appendix C,
  Equations (12)–(14):
  `contDiff_multivariateGaussianPDFReal`, `integrable_multivariateGaussianPDFReal`,
  `integral_multivariateGaussianPDFReal_eq_one`, `logGrad_multivariateGaussianPDFReal`,
  `eucGrad_multivariateGaussianPDFReal`, `eucLaplacian_log_multivariateGaussianPDFReal`,
  `gaussianBohmPotential`, `bohmPotential_multivariateGaussianPDFReal`,
  `integral_gaussianBohmPotential_multivariateGaussian`,
  `integral_bohmPotential_multivariateGaussianPDFReal`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2509_25980

variable {d : ℕ}

/-! ### 1. Single-Gaussian Regularity and Normalization -/

private lemma hasFDerivAt_proj (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) (EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)
  rwa [EuclideanSpace.coe_proj] at h

private lemma hasFDerivAt_toEuclideanLin (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ M.toEuclideanLin y)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M) x := by
  have h := (Matrix.toEuclideanCLM (𝕜 := ℝ) M).hasFDerivAt (x := x)
  have heq : ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) M) = fun y ↦ M.toEuclideanLin y :=
    funext fun y ↦ Matrix.toEuclideanCLM_apply M y
  rwa [heq] at h

private lemma inner_toEuclideanLin_symm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, A.toEuclideanLin v⟫ = ⟪A.toEuclideanLin u, v⟫ := by
  have hct : A.conjTranspose = A := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq]
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hct]

private lemma toEuclideanLin_mul_apply (A B : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    A.toEuclideanLin (B.toEuclideanLin v) = (A * B).toEuclideanLin v := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma isSymm_inv_of_posDef {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) : S⁻¹.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hS.isHermitian.inv

/-- Every multivariate Gaussian density `multivariateGaussianPDFReal μ S` is $C^\infty$ on
`EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_multivariateGaussianPDFReal (n : WithTop ℕ∞)
    (μ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    ContDiff ℝ n (multivariateGaussianPDFReal μ S) := by
  rw [multivariateGaussianPDFReal_def]
  have hsub : ContDiff ℝ n (fun y : EuclideanSpace ℝ (Fin d) ↦ y - μ) :=
    contDiff_id.sub contDiff_const
  have hL : ContDiff ℝ n (fun y : EuclideanSpace ℝ (Fin d) ↦ S⁻¹.toEuclideanLin (y - μ)) := by
    have hclm : (fun y : EuclideanSpace ℝ (Fin d) ↦ S⁻¹.toEuclideanLin (y - μ)) =
        fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (y - μ) :=
      funext fun y ↦ (Matrix.toEuclideanCLM_apply S⁻¹ (y - μ)).symm
    rw [hclm]; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹).contDiff.comp hsub
  exact contDiff_const.mul ((hsub.inner ℝ hL).neg.div_const 2).exp

/-- Differentiability of `multivariateGaussianPDFReal μ S`. -/
theorem differentiable_multivariateGaussianPDFReal (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) : Differentiable ℝ (multivariateGaussianPDFReal μ S) :=
  (contDiff_multivariateGaussianPDFReal 1 μ S).differentiable one_ne_zero

/-- Pointwise differentiability of `multivariateGaussianPDFReal μ S`. -/
theorem differentiableAt_multivariateGaussianPDFReal (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (multivariateGaussianPDFReal μ S) x :=
  (differentiable_multivariateGaussianPDFReal μ S).differentiableAt

/-- A nondegenerate multivariate Gaussian density is integrable with respect to Lebesgue
measure. -/
theorem integrable_multivariateGaussianPDFReal (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    Integrable (multivariateGaussianPDFReal μ S) volume := by
  refine ⟨(measurable_multivariateGaussianPDFReal μ S).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall (multivariateGaussianPDFReal_nonneg μ S))]
  have hpdf : (fun a ↦ ENNReal.ofReal (multivariateGaussianPDFReal μ S a)) =
      multivariateGaussianPDF μ S := (multivariateGaussianPDF_def μ S).symm
  rw [hpdf, ← Measure.restrict_univ (μ := volume), ← withDensity_apply _ MeasurableSet.univ,
    ← multivariateGaussian_eq_withDensity hS μ]
  exact measure_lt_top (multivariateGaussian μ S) Set.univ

private lemma integral_mul_multivariateGaussianPDFReal_eq (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, f x * multivariateGaussianPDFReal μ S x = ∫ x, f x ∂(multivariateGaussian μ S) := by
  rw [multivariateGaussian_eq_withDensity hS μ,
    integral_withDensity_eq_integral_toReal_smul (measurable_multivariateGaussianPDF μ S)
      (Filter.Eventually.of_forall fun x ↦ multivariateGaussianPDF_lt_top μ S x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [toReal_multivariateGaussianPDF, smul_eq_mul, mul_comm]

/-- The Lebesgue integral of a nondegenerate multivariate Gaussian density over
`EuclideanSpace ℝ (Fin d)` equals `1`. -/
theorem integral_multivariateGaussianPDFReal_eq_one (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    ∫ x, multivariateGaussianPDFReal μ S x = 1 := by
  have h := integral_mul_multivariateGaussianPDFReal_eq μ hS (fun _ ↦ 1)
  simpa [integral_const, probReal_univ] using h

/-! ### 2. Quadratic-Form and Affine Differential Calculus -/

/-- Gradient of a symmetric quadratic form $q(x) = \langle x - \mu, A (x - \mu) \rangle$ on
`EuclideanSpace ℝ (Fin d)`: $\nabla q(x) = 2 A (x - \mu)$. -/
theorem eucGrad_inner_toEuclideanLin {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (μ x : EuclideanSpace ℝ (Fin d)) :
    eucGrad (fun y ↦ ⟪y - μ, A.toEuclideanLin (y - μ)⟫) x =
      (2 : ℝ) • A.toEuclideanLin (x - μ) := by
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - μ)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x := (hasFDerivAt_id x).sub_const μ
  have hL : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ A.toEuclideanLin (y - μ))
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x :=
    (hasFDerivAt_toEuclideanLin A (x - μ)).comp x hsub
  have hinner := hsub.inner ℝ hL
  apply ext_inner_right ℝ; intro v
  rw [inner_eucGrad, hinner.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, Matrix.toEuclideanCLM_apply]
  rw [inner_toEuclideanLin_symm hA (x - μ) v, real_inner_comm (A.toEuclideanLin (x - μ)) v,
    inner_smul_left, RCLike.conj_to_real]
  ring

/-- Divergence of an affine linear vector field $x \mapsto M (x - \mu)$ on
`EuclideanSpace ℝ (Fin d)` equals $\mathrm{Tr}(M)$. -/
theorem eucDiv_toEuclideanLin_sub (M : Matrix (Fin d) (Fin d) ℝ)
    (μ x : EuclideanSpace ℝ (Fin d)) :
    eucDiv (fun y ↦ M.toEuclideanLin (y - μ)) x = M.trace := by
  rw [eucDiv_apply, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - μ)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x := (hasFDerivAt_id x).sub_const μ
  have hM : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ M.toEuclideanLin (y - μ))
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x :=
    (hasFDerivAt_toEuclideanLin M (x - μ)).comp x hsub
  have hL := (hasFDerivAt_proj i (M.toEuclideanLin (x - μ))).comp x hM
  rw [eucPartial_apply]
  change fderiv ℝ ((fun z : EuclideanSpace ℝ (Fin d) ↦ z i) ∘
    fun y ↦ M.toEuclideanLin (y - μ)) x (EuclideanSpace.single i 1) = M.diag i
  rw [hL.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, EuclideanSpace.coe_proj, Matrix.toEuclideanCLM_apply]
  simp [Matrix.toLpLin_apply, EuclideanSpace.single]

/-- Laplacian of a symmetric quadratic form $q(x) = \langle x - \mu, A (x - \mu) \rangle$ on
`EuclideanSpace ℝ (Fin d)`: $\Delta q(x) = 2\,\mathrm{Tr}(A)$. -/
theorem eucLaplacian_inner_toEuclideanLin {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (μ x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian (fun y ↦ ⟪y - μ, A.toEuclideanLin (y - μ)⟫) x = 2 * A.trace := by
  have hgrad : eucGrad (fun y ↦ ⟪y - μ, A.toEuclideanLin (y - μ)⟫) =
      fun y ↦ ((2 : ℝ) • A).toEuclideanLin (y - μ) := by
    ext y i; rw [eucGrad_inner_toEuclideanLin hA μ y, LinearEquiv.map_smul, LinearMap.smul_apply]
  rw [eucLaplacian_eq_eucDiv_eucGrad, hgrad, eucDiv_toEuclideanLin_sub, Matrix.trace_smul,
    smul_eq_mul]

/-! ### 3. Single-Gaussian Score, Bohm Potential, and Internal Potential Energy -/

private lemma multivariateGaussianPDFReal_apply (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussianPDFReal μ S y =
      (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪y - μ, S⁻¹.toEuclideanLin (y - μ)⟫ / 2) :=
  congrFun (multivariateGaussianPDFReal_def μ S) y

private lemma log_multivariateGaussianPDFReal_eq (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (y : EuclideanSpace ℝ (Fin d)) :
    Real.log (multivariateGaussianPDFReal μ S y) =
      Real.log ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) +
        ⟪y - μ, ((-1 / 2 : ℝ) • S⁻¹).toEuclideanLin (y - μ)⟫ := by
  have hdet : 0 < S.det := hS.det_pos
  have hconst_pos :
      0 < (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
    positivity
  rw [multivariateGaussianPDFReal_apply, Real.log_mul hconst_pos.ne' (Real.exp_pos _).ne',
    Real.log_exp, LinearEquiv.map_smul, LinearMap.smul_apply, inner_smul_right]
  ring

private lemma eucGrad_const_add (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucGrad (fun y ↦ c + f y) x = eucGrad f x := by
  simp [eucGrad_def, fderiv_const_add]

private lemma eucLaplacian_const_add (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian (fun y ↦ c + f y) x = eucLaplacian f x := by
  have h1 : ∀ i : Fin d, eucPartial i (fun y ↦ c + f y) = eucPartial i f := fun i ↦ by
    ext y; simp [eucPartial_apply, fderiv_const_add]
  simp [eucLaplacian_apply, eucHessian_apply, h1]

/-- Score of a nondegenerate multivariate Gaussian density:
$\nabla \log \mathcal{N}(x; \mu, \Sigma) = -\Sigma^{-1}(x - \mu)$. -/
theorem logGrad_multivariateGaussianPDFReal (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    logGrad (multivariateGaussianPDFReal μ S) x = -S⁻¹.toEuclideanLin (x - μ) := by
  have hlog : (fun y ↦ Real.log (multivariateGaussianPDFReal μ S y)) =
      fun y ↦
        Real.log ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) +
          ⟪y - μ, ((-1 / 2 : ℝ) • S⁻¹).toEuclideanLin (y - μ)⟫ :=
    funext fun y ↦ log_multivariateGaussianPDFReal_eq μ hS y
  have hsymm : ((-1 / 2 : ℝ) • S⁻¹).IsSymm := (isSymm_inv_of_posDef hS).smul (-1 / 2 : ℝ)
  rw [logGrad_apply, hlog, eucGrad_const_add, eucGrad_inner_toEuclideanLin hsymm μ x,
    LinearEquiv.map_smul, LinearMap.smul_apply, smul_smul]
  norm_num

/-- Gradient of a nondegenerate multivariate Gaussian density:
$\nabla \mathcal{N}(x; \mu, \Sigma) = -\mathcal{N}(x; \mu, \Sigma) \Sigma^{-1}(x - \mu)$. -/
theorem eucGrad_multivariateGaussianPDFReal (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    eucGrad (multivariateGaussianPDFReal μ S) x =
      -(multivariateGaussianPDFReal μ S x) • S⁻¹.toEuclideanLin (x - μ) := by
  have hpos : 0 < multivariateGaussianPDFReal μ S x :=
    multivariateGaussianPDFReal_pos hS.det_pos μ x
  have hdiff : DifferentiableAt ℝ (multivariateGaussianPDFReal μ S) x :=
    differentiableAt_multivariateGaussianPDFReal μ S x
  rw [← smul_logGrad_eq_eucGrad hpos hdiff, logGrad_multivariateGaussianPDFReal μ hS x,
    smul_neg, neg_smul]

/-- Log-Laplacian of a nondegenerate multivariate Gaussian density:
$\Delta \log \mathcal{N}(x; \mu, \Sigma) = -\mathrm{Tr}(\Sigma^{-1})$. -/
theorem eucLaplacian_log_multivariateGaussianPDFReal (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian (fun y ↦ Real.log (multivariateGaussianPDFReal μ S y)) x = -S⁻¹.trace := by
  have hlog : (fun y ↦ Real.log (multivariateGaussianPDFReal μ S y)) =
      fun y ↦
        Real.log ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) +
          ⟪y - μ, ((-1 / 2 : ℝ) • S⁻¹).toEuclideanLin (y - μ)⟫ :=
    funext fun y ↦ log_multivariateGaussianPDFReal_eq μ hS y
  have hsymm : ((-1 / 2 : ℝ) • S⁻¹).IsSymm := (isSymm_inv_of_posDef hS).smul (-1 / 2 : ℝ)
  rw [hlog, eucLaplacian_const_add, eucLaplacian_inner_toEuclideanLin hsymm μ x,
    Matrix.trace_smul, smul_eq_mul]
  ring

/-- Closed-form single-Gaussian Bohm potential
$Q(x) = \beta^2 \left[\mathrm{Tr}(\Sigma^{-1}) -
\frac{1}{2} \langle x - \mu, (\Sigma^{-1})^2 (x - \mu) \rangle\right]$. -/
def gaussianBohmPotential (β : ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  β ^ 2 * (S⁻¹.trace - (1 / 2) * ⟪x - μ, (S⁻¹ ^ 2).toEuclideanLin (x - μ)⟫)

/-- Definitional unfolding of `gaussianBohmPotential`. -/
theorem gaussianBohmPotential_def (β : ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    gaussianBohmPotential β μ S =
      fun x ↦ β ^ 2 * (S⁻¹.trace - (1 / 2) * ⟪x - μ, (S⁻¹ ^ 2).toEuclideanLin (x - μ)⟫) := by
  rfl

/-- Pointwise evaluation of `gaussianBohmPotential`. -/
@[simp, grind =]
theorem gaussianBohmPotential_apply (β : ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianBohmPotential β μ S x =
      β ^ 2 * (S⁻¹.trace - (1 / 2) * ⟪x - μ, (S⁻¹ ^ 2).toEuclideanLin (x - μ)⟫) := by
  rfl

/-- The Bohm potential of a nondegenerate multivariate Gaussian density equals
`gaussianBohmPotential`:
$Q(x) = \beta^2 \left[\mathrm{Tr}(\Sigma^{-1}) -
\frac{1}{2} \langle x - \mu, (\Sigma^{-1})^2 (x - \mu) \rangle\right]$. -/
theorem bohmPotential_multivariateGaussianPDFReal (β : ℝ) (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    bohmPotential β (multivariateGaussianPDFReal μ S) x = gaussianBohmPotential β μ S x := by
  have hnorm : ‖-S⁻¹.toEuclideanLin (x - μ)‖ ^ 2 =
      ⟪x - μ, (S⁻¹ ^ 2).toEuclideanLin (x - μ)⟫ := by
    rw [norm_neg, ← real_inner_self_eq_norm_sq,
      ← inner_toEuclideanLin_symm (isSymm_inv_of_posDef hS) (x - μ) (S⁻¹.toEuclideanLin (x - μ)),
      toEuclideanLin_mul_apply, ← sq]
  rw [bohmPotential_apply, gaussianBohmPotential_apply,
    eucLaplacian_log_multivariateGaussianPDFReal μ hS x,
    logGrad_multivariateGaussianPDFReal μ hS x, hnorm]
  ring

private lemma integrable_inner_toEuclideanLin_sub (μ : EuclideanSpace ℝ (Fin d))
    (S B : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x - μ, B.toEuclideanLin (x - μ)⟫)
      (multivariateGaussian μ S) := by
  set γ := multivariateGaussian μ S
  have hμ : MemLp id 2 γ := IsGaussian.memLp_two_id
  have hc : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x - μ) 2 γ := hμ.sub (memLp_const μ)
  have hsq : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - μ‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).1 hc
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) B
  refine (hsq.const_mul ‖L‖).mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  calc
    ‖⟪x - μ, B.toEuclideanLin (x - μ)⟫‖
      ≤ ‖x - μ‖ * ‖L (x - μ)‖ := by
        simpa [L, Matrix.toEuclideanCLM_apply] using
          norm_inner_le_norm (𝕜 := ℝ) (x - μ) (L (x - μ))
    _ ≤ ‖x - μ‖ * (‖L‖ * ‖x - μ‖) :=
        mul_le_mul_of_nonneg_left (L.le_opNorm (x - μ)) (norm_nonneg _)
    _ = ‖L‖ * ‖x - μ‖ ^ 2 := by ring

/-- Total internal potential energy of a nondegenerate multivariate Gaussian measure:
$\int Q(x)\,\mathrm{d}\mathcal{N}(\mu, \Sigma)(x) =
\frac{\beta^2}{2}\,\mathrm{Tr}(\Sigma^{-1})$. -/
theorem integral_gaussianBohmPotential_multivariateGaussian (β : ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    ∫ x, gaussianBohmPotential β μ S x ∂(multivariateGaussian μ S) =
      (β ^ 2 / 2) * S⁻¹.trace := by
  set γ := multivariateGaussian μ S
  have hμ : MemLp id 2 γ := IsGaussian.memLp_two_id
  have hquad_int :
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ⟪x - μ, (S⁻¹ ^ 2).toEuclideanLin (x - μ)⟫) γ :=
    integrable_inner_toEuclideanLin_sub μ S (S⁻¹ ^ 2)
  have hquad : ∫ x, ⟪x - μ, (S⁻¹ ^ 2).toEuclideanLin (x - μ)⟫ ∂γ = S⁻¹.trace := by
    have h1 :=
      TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix γ hμ (S⁻¹ ^ 2)
    rw [integral_id_multivariateGaussian, covMatrix_multivariateGaussian μ hS.posSemidef] at h1
    have hcomm :
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x - μ, (S⁻¹ ^ 2).toEuclideanLin (x - μ)⟫) =
          fun x ↦ ⟪(S⁻¹ ^ 2).toEuclideanLin (x - μ), x - μ⟫ :=
      funext fun _ ↦ real_inner_comm _ _
    have hmul : S⁻¹ ^ 2 * S = S⁻¹ := by
      rw [sq, mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),
        mul_one]
    rw [hcomm, h1, hmul]
  simp only [gaussianBohmPotential_apply]
  rw [integral_const_mul, integral_sub (integrable_const _) (hquad_int.const_mul (1 / 2 : ℝ)),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hquad]
  ring

/-- Total internal potential energy of a nondegenerate multivariate Gaussian density integrated
against Lebesgue measure:
$\int Q(x) \mathcal{N}(x; \mu, \Sigma)\,\mathrm{d}x =
\frac{\beta^2}{2}\,\mathrm{Tr}(\Sigma^{-1})$. -/
theorem integral_bohmPotential_multivariateGaussianPDFReal (β : ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    ∫ x, bohmPotential β (multivariateGaussianPDFReal μ S) x *
        multivariateGaussianPDFReal μ S x =
      (β ^ 2 / 2) * S⁻¹.trace := by
  rw [integral_mul_multivariateGaussianPDFReal_eq μ hS,
    ← integral_gaussianBohmPotential_multivariateGaussian β μ hS]
  exact integral_congr_ae
    (Filter.Eventually.of_forall fun x ↦ bohmPotential_multivariateGaussianPDFReal β μ hS x)

end Papers.arxiv_2509_25980
