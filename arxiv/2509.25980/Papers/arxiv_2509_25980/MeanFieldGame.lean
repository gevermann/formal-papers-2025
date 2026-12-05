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

public import Papers.arxiv_2509_25980.SingleGaussianBohm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Probability.Gaussian.AffineProduct
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Mean-Field Game Gaussian Quantum Lagrangian and Stochastic Population Dynamics

Formalization under standard Lean axioms of the Mean-Field Game (MFG) Gaussian variational Quantum
Schrödinger Bridge (QSB) Lagrangian, its continuous time-integral kinetic–potential reductions in
general and commuting/diagonal form, the discrete trajectory objective with obstacle penalty, and
the stochastic population update rule on `EuclideanSpace ℝ (Fin d)` (Section 5.4 and Appendix E of
`arXiv:2509.25980v1`):

1. **Gaussian Quantum Lagrangian**: affine drift and osmotic velocities, instantaneous kinetic and
   potential energies, Bohm-potential relation, and exact Gaussian and Lebesgue-density spatial
   kinetic–potential reductions.
2. **Commuting / Diagonal Special Case and Continuous Time-Integral Reductions**: diagonal kinetic
   energy, trace and symmetry identities, instantaneous diagonal reduction, and continuous
   time-integral boxed reductions over $[0, 1]$.
3. **Discrete MFG Trajectory Optimization**: finite-difference mean and covariance derivatives,
   discrete trajectory kinetic and potential energies, QSB loss, and obstacle-penalized total loss.
4. **Stochastic Population Update Map and Mean/Covariance Preservation**: covariance-scaled and
   isotropic update maps, whitening–recoloring sandwich identity, exact and isotropic covariance
   equations, iterated Gaussian first- and second-moment preservation, and exact product-measure
   pushforward and `HasLaw` distributional theorems.

## Main declarations

All declarations live in `namespace Papers.arxiv_2509_25980`:
* `gaussianAffineVelocity`, `osmoticVelocity_multivariateGaussianPDFReal`, `gaussianKineticEnergy`,
  `gaussianPotentialEnergy`, `gaussianPotentialEnergy_eq_two_mul_integral_gaussianBohmPotential`,
  `integral_norm_sq_gaussianAffineVelocity_multivariateGaussian`,
  `integral_norm_sq_gaussianAffineVelocity_multivariateGaussianPDFReal`,
  `integral_norm_sq_osmoticVelocity_multivariateGaussian`,
  `integral_norm_sq_osmoticVelocity_multivariateGaussianPDFReal`,
  `integral_qsbReduced_gaussian_eq_kinetic_sub_potential`,
  `integral_qsbReduced_gaussian_multivariateGaussianPDFReal_eq_kinetic_sub_potential`.
* `gaussianDiagonalKineticEnergy`, `gaussianDiagonalKineticEnergy_eq_trace_inv_mul`,
  `trace_mul_cov_mul_eq_of_eq_mul_inv`, `gaussianKineticEnergy_eq_gaussianDiagonalKineticEnergy`,
  `isSymm_mul_inv_of_commute`, `integral_qsbReduced_gaussian_diag_eq`,
  `intervalIntegral_qsbReduced_gaussian_eq`, `intervalIntegral_qsbReduced_gaussian_pdf_eq`,
  `intervalIntegral_qsbReduced_gaussian_diag_eq`,
  `intervalIntegral_qsbReduced_gaussian_diag_pdf_eq`.
* `discreteMeanDeriv`, `discreteCovDeriv`, `discreteTrajectoryKineticEnergy`,
  `discreteTrajectoryPotentialEnergy`, `discreteTrajectoryPotentialEnergy_eq_mul_sum`,
  `discreteTrajectoryQSBLoss`, `discreteTrajectoryQSBLoss_eq_sum`, `discreteTrajectoryTotalLoss`.
* `populationUpdateMap`, `populationUpdateMapIsotropic`, `sqrt_mul_inv_sqrt_cov_sandwich`,
  `populationUpdateMap_cov_eq`, `populationUpdateMapIsotropic_cov_eq`,
  `integral_populationUpdateMap_mean`, `integral_populationUpdateMap_second_moment`,
  `populationUpdateMap_map_prod_eq`, `populationUpdateMapIsotropic_map_prod_eq`,
  `hasLaw_populationUpdateMap`, `hasLaw_populationUpdateMapIsotropic`.

## Source correspondence

`main_text_arxiv.tex`: Section 5.4 (`\subsection{Mean Field Games,
Population Dynamics, and Quantum Lagrangian Minimization}`, lines 530–566) and Appendix E
(`\label{sec: mfg_gaussian}`, lines 1188–1279), including `\label{eq: kinetic_potential_mfg}`, and
`\label{eq:LQSB_general_diag}`.

## Formalization notes

None. In Equations (`\label{eq: population_update_mfg}`, line 548) and
(`\label{eq: population_update_mfg_app}`, line 1208), preserving target covariance
$\Sigma(t_{i+1})$ under standard normal increments $\mathrm{d}\mathbf{W} \sim \mathcal{N}(0, I)$
requires scaling the noise term by $\Sigma(t_{i+1})^{1/2}$; both the covariance-scaled
`populationUpdateMap` and the unscaled `populationUpdateMapIsotropic` are formalized below.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2509_25980

variable {d : ℕ}

/-! ### 1. Mean-Field Game Gaussian Quantum Lagrangian -/

private lemma inner_toEuclideanLin_symm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ (Fin d)) : ⟪u, A.toEuclideanLin v⟫ = ⟪A.toEuclideanLin u, v⟫ := by
  have hct : A.conjTranspose = A := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq]
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hct]
private lemma inner_toEuclideanLin_left (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) : ⟪u, A.toEuclideanLin v⟫ = ⟪Aᵀ.toEuclideanLin u, v⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
private lemma toEuclideanLin_mul_apply (A B : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    A.toEuclideanLin (B.toEuclideanLin v) = (A * B).toEuclideanLin v := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
private lemma isSymm_inv_of_posDef {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) : S⁻¹.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hS.isHermitian.inv
private lemma integral_mul_multivariateGaussianPDFReal_eq (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, f x * multivariateGaussianPDFReal μ S x = ∫ x, f x ∂(multivariateGaussian μ S) := by
  rw [multivariateGaussian_eq_withDensity hS μ,
    integral_withDensity_eq_integral_toReal_smul (measurable_multivariateGaussianPDF μ S)
      (Filter.Eventually.of_forall fun x ↦ multivariateGaussianPDF_lt_top μ S x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [toReal_multivariateGaussianPDF, smul_eq_mul, mul_comm]

/-- Affine drift velocity field $\mathbf{v}(x) = \dot{\mu} + \frac{1}{2} C (x - \mu)$ of an
evolving Gaussian population $\mathcal{N}(\mu(t), \Sigma(t))$. -/
def gaussianAffineVelocity (dotMu μ : EuclideanSpace ℝ (Fin d))
    (C : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  dotMu + (1 / 2 : ℝ) • C.toEuclideanLin (x - μ)
/-- Definitional unfolding of `gaussianAffineVelocity`. -/
theorem gaussianAffineVelocity_def (dotMu μ : EuclideanSpace ℝ (Fin d))
    (C : Matrix (Fin d) (Fin d) ℝ) : gaussianAffineVelocity dotMu μ C =
      fun x ↦ dotMu + (1 / 2 : ℝ) • C.toEuclideanLin (x - μ) := by rfl
/-- Pointwise evaluation of `gaussianAffineVelocity`. -/
@[simp, grind =]
theorem gaussianAffineVelocity_apply (dotMu μ : EuclideanSpace ℝ (Fin d))
    (C : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianAffineVelocity dotMu μ C x = dotMu + (1 / 2 : ℝ) • C.toEuclideanLin (x - μ) := by
  rfl

/-- Osmotic velocity $\mathbf{u}(x) = \beta \nabla \log \mathcal{N}(x; \mu, \Sigma) = -\beta
\Sigma^{-1}(x - \mu)$ of a nondegenerate Gaussian population. -/
theorem osmoticVelocity_multivariateGaussianPDFReal (β : ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    osmoticVelocity β (multivariateGaussianPDFReal μ Sig) x =
      -β • Sig⁻¹.toEuclideanLin (x - μ) := by
  rw [osmoticVelocity_apply, logGrad_multivariateGaussianPDFReal μ hSig x, smul_neg, neg_smul]

/-- Instantaneous Gaussian kinetic energy $K = \|\dot{\mu}\|^2 + \frac{1}{4}\,\mathrm{Tr}(C
\Sigma C)$. -/
def gaussianKineticEnergy (dotMu : EuclideanSpace ℝ (Fin d))
    (C Sig : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ‖dotMu‖ ^ 2 + (1 / 4 : ℝ) * (C * Sig * C).trace
/-- Definitional unfolding of `gaussianKineticEnergy`. -/
theorem gaussianKineticEnergy_def (dotMu : EuclideanSpace ℝ (Fin d))
    (C Sig : Matrix (Fin d) (Fin d) ℝ) :
    gaussianKineticEnergy dotMu C Sig = ‖dotMu‖ ^ 2 + (1 / 4 : ℝ) * (C * Sig * C).trace := by
  rfl
/-- Evaluation of `gaussianKineticEnergy`. -/
@[simp, grind =]
theorem gaussianKineticEnergy_apply (dotMu : EuclideanSpace ℝ (Fin d))
    (C Sig : Matrix (Fin d) (Fin d) ℝ) :
    gaussianKineticEnergy dotMu C Sig = ‖dotMu‖ ^ 2 + (1 / 4 : ℝ) * (C * Sig * C).trace := by
  rfl

/-- Instantaneous Gaussian osmotic potential energy $U = \beta^2\,\mathrm{Tr}(\Sigma^{-1})$. -/
def gaussianPotentialEnergy (β : ℝ) (Sig : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  β ^ 2 * Sig⁻¹.trace
/-- Definitional unfolding of `gaussianPotentialEnergy`. -/
theorem gaussianPotentialEnergy_def (β : ℝ) (Sig : Matrix (Fin d) (Fin d) ℝ) :
    gaussianPotentialEnergy β Sig = β ^ 2 * Sig⁻¹.trace := by rfl
/-- Evaluation of `gaussianPotentialEnergy`. -/
@[simp, grind =]
theorem gaussianPotentialEnergy_apply (β : ℝ) (Sig : Matrix (Fin d) (Fin d) ℝ) :
    gaussianPotentialEnergy β Sig = β ^ 2 * Sig⁻¹.trace := by rfl

/-- The Gaussian osmotic potential energy $U = \beta^2\,\mathrm{Tr}(\Sigma^{-1})$ equals twice
the expected single-Gaussian Bohm potential $\int Q(x)\,\mathrm{d}\mathcal{N}(\mu, \Sigma)(x)$. -/
theorem gaussianPotentialEnergy_eq_two_mul_integral_gaussianBohmPotential (β : ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef) :
    gaussianPotentialEnergy β Sig =
      2 * ∫ x, gaussianBohmPotential β μ Sig x ∂(multivariateGaussian μ Sig) := by
  rw [integral_gaussianBohmPotential_multivariateGaussian β μ hSig, gaussianPotentialEnergy_apply]
  ring

private lemma integrable_inner_toEuclideanLin_sub (μ : EuclideanSpace ℝ (Fin d))
    (S B : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun x ↦ ⟪x - μ, B.toEuclideanLin (x - μ)⟫) (multivariateGaussian μ S) := by
  set γ := multivariateGaussian μ S
  have hc : MemLp (fun x ↦ x - μ) 2 γ := IsGaussian.memLp_two_id.sub (memLp_const μ)
  have hsq : Integrable (fun x ↦ ‖x - μ‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).1 hc
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) B
  refine (hsq.const_mul ‖L‖).mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  calc
    ‖⟪x - μ, B.toEuclideanLin (x - μ)⟫‖ ≤ ‖x - μ‖ * ‖L (x - μ)‖ := by
      simpa [L, Matrix.toEuclideanCLM_apply] using norm_inner_le_norm (𝕜 := ℝ) (x - μ) (L (x - μ))
    _ ≤ ‖x - μ‖ * (‖L‖ * ‖x - μ‖) :=
      mul_le_mul_of_nonneg_left (L.le_opNorm (x - μ)) (norm_nonneg _)
    _ = ‖L‖ * ‖x - μ‖ ^ 2 := by ring
private lemma integral_inner_toEuclideanLin_sub_eq_trace (μ : EuclideanSpace ℝ (Fin d))
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosSemidef) (B : Matrix (Fin d) (Fin d) ℝ) :
    ∫ x, ⟪B.toEuclideanLin (x - μ), x - μ⟫ ∂(multivariateGaussian μ Sig) = (B * Sig).trace := by
  set γ := multivariateGaussian μ Sig
  have h1 := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix γ
    IsGaussian.memLp_two_id B
  rwa [integral_id_multivariateGaussian, covMatrix_multivariateGaussian μ hSig] at h1
private lemma integral_sub_mean_multivariateGaussian (μ : EuclideanSpace ℝ (Fin d))
    (Sig : Matrix (Fin d) (Fin d) ℝ) :
    ∫ x, (x - μ) ∂(multivariateGaussian μ Sig) = 0 := by
  set γ := multivariateGaussian μ Sig
  have hμ : MemLp id 2 γ := IsGaussian.memLp_two_id
  rw [integral_sub (f := fun x ↦ x) (hμ.integrable one_le_two) (integrable_const μ),
    integral_id_multivariateGaussian, integral_const, probReal_univ, one_smul, sub_self]
private lemma integrable_toEuclideanLin_sub (μ : EuclideanSpace ℝ (Fin d))
    (Sig M : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun x ↦ M.toEuclideanLin (x - μ)) (multivariateGaussian μ Sig) := by
  set γ := multivariateGaussian μ Sig
  have hc : MemLp (fun x ↦ x - μ) 2 γ := IsGaussian.memLp_two_id.sub (memLp_const μ)
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) M
  refine ((hc.integrable one_le_two).norm.const_mul ‖L‖).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simpa [L, Matrix.toEuclideanCLM_apply] using L.le_opNorm (x - μ)
private lemma integral_toEuclideanLin_sub_eq_zero (μ : EuclideanSpace ℝ (Fin d))
    (Sig M : Matrix (Fin d) (Fin d) ℝ) :
    ∫ x, M.toEuclideanLin (x - μ) ∂(multivariateGaussian μ Sig) = 0 := by
  set γ := multivariateGaussian μ Sig
  have hc : MemLp (fun x ↦ x - μ) 2 γ := IsGaussian.memLp_two_id.sub (memLp_const μ)
  apply ext_inner_left ℝ; intro u
  rw [← integral_inner (integrable_toEuclideanLin_sub μ Sig M) u, inner_zero_right]
  simp_rw [inner_toEuclideanLin_left M u]
  rw [integral_inner (hc.integrable one_le_two), integral_sub_mean_multivariateGaussian,
    inner_zero_right]
private lemma integrable_norm_sq_gaussianAffineVelocity (dotMu μ : EuclideanSpace ℝ (Fin d))
    (C Sig : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun x ↦ ‖gaussianAffineVelocity dotMu μ C x‖ ^ 2)
      (multivariateGaussian μ Sig) := by
  set γ := multivariateGaussian μ Sig
  have hc : MemLp (fun x ↦ x - μ) 2 γ := IsGaussian.memLp_two_id.sub (memLp_const μ)
  have hpt : (fun x ↦ ‖gaussianAffineVelocity dotMu μ C x‖ ^ 2) =
      fun x ↦ (‖dotMu‖ ^ 2 + ⟪Cᵀ.toEuclideanLin dotMu, x - μ⟫) +
        (1 / 4 : ℝ) * ⟪x - μ, (Cᵀ * C).toEuclideanLin (x - μ)⟫ := by
    ext x
    have h2 : ‖C.toEuclideanLin (x - μ)‖ ^ 2 = ⟪x - μ, (Cᵀ * C).toEuclideanLin (x - μ)⟫ := by
      rw [← real_inner_self_eq_norm_sq, ← toEuclideanLin_mul_apply,
        ← Matrix.conjTranspose_eq_transpose_of_trivial C,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    rw [gaussianAffineVelocity_apply, norm_add_sq_real, inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, inner_toEuclideanLin_left C dotMu (x - μ), h2]
    ring
  rw [hpt]
  exact ((integrable_const _).add ((hc.integrable one_le_two).const_inner _)).add
    ((integrable_inner_toEuclideanLin_sub μ Sig (Cᵀ * C)).const_mul (1 / 4 : ℝ))
private lemma integrable_norm_sq_osmoticVelocity_multivariateGaussianPDFReal (β : ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef) :
    Integrable (fun x ↦ ‖osmoticVelocity β (multivariateGaussianPDFReal μ Sig) x‖ ^ 2)
      (multivariateGaussian μ Sig) := by
  have hpt : (fun x ↦ ‖osmoticVelocity β (multivariateGaussianPDFReal μ Sig) x‖ ^ 2) =
      fun x ↦ β ^ 2 * ⟪x - μ, (Sig⁻¹ ^ 2).toEuclideanLin (x - μ)⟫ := by
    ext x
    rw [osmoticVelocity_multivariateGaussianPDFReal β μ hSig x, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, neg_sq, ← real_inner_self_eq_norm_sq,
      ← inner_toEuclideanLin_symm (isSymm_inv_of_posDef hSig), toEuclideanLin_mul_apply, ← sq]
  rw [hpt]; exact (integrable_inner_toEuclideanLin_sub μ Sig (Sig⁻¹ ^ 2)).const_mul (β ^ 2)

/-- Exact Gaussian expectation of the squared affine drift velocity norm: $\int
\|\mathbf{v}(x)\|^2\,\mathrm{d}\mathcal{N}(\mu, \Sigma)(x) = \|\dot{\mu}\|^2 +
\frac{1}{4}\,\mathrm{Tr}(C \Sigma C)$ for symmetric $C$ and positive-semidefinite $\Sigma$. -/
theorem integral_norm_sq_gaussianAffineVelocity_multivariateGaussian
    (dotMu μ : EuclideanSpace ℝ (Fin d)) {C Sig : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.IsSymm) (hSig : Sig.PosSemidef) :
    ∫ x, ‖gaussianAffineVelocity dotMu μ C x‖ ^ 2 ∂(multivariateGaussian μ Sig) =
      gaussianKineticEnergy dotMu C Sig := by
  set γ := multivariateGaussian μ Sig
  have hc : MemLp (fun x ↦ x - μ) 2 γ := IsGaussian.memLp_two_id.sub (memLp_const μ)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖gaussianAffineVelocity dotMu μ C x‖ ^ 2 =
        ‖dotMu‖ ^ 2 + ⟪C.toEuclideanLin dotMu, x - μ⟫ +
          (1 / 4 : ℝ) * ⟪(C * C).toEuclideanLin (x - μ), x - μ⟫ := fun x ↦ by
    rw [gaussianAffineVelocity_apply, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, inner_smul_right, ← inner_toEuclideanLin_symm hC dotMu (x - μ),
      ← real_inner_self_eq_norm_sq (C.toEuclideanLin (x - μ)),
      inner_toEuclideanLin_symm hC (C.toEuclideanLin (x - μ)) (x - μ), toEuclideanLin_mul_apply]
    ring
  have hlin_int : Integrable (fun x ↦ ⟪C.toEuclideanLin dotMu, x - μ⟫) γ :=
    (hc.integrable one_le_two).const_inner (C.toEuclideanLin dotMu)
  have hquad_int : Integrable (fun x ↦ ⟪(C * C).toEuclideanLin (x - μ), x - μ⟫) γ := by
    have hcomm : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪(C * C).toEuclideanLin (x - μ), x - μ⟫) =
        fun x ↦ ⟪x - μ, (C * C).toEuclideanLin (x - μ)⟫ := funext fun _ ↦ real_inner_comm _ _
    rw [hcomm]; exact integrable_inner_toEuclideanLin_sub μ Sig (C * C)
  have hlin_zero : ∫ x, ⟪C.toEuclideanLin dotMu, x - μ⟫ ∂γ = 0 := by
    rw [integral_inner (hc.integrable one_le_two), integral_sub_mean_multivariateGaussian,
      inner_zero_right]
  have hquad_val : ∫ x, ⟪(C * C).toEuclideanLin (x - μ), x - μ⟫ ∂γ = (C * Sig * C).trace := by
    rw [integral_inner_toEuclideanLin_sub_eq_trace μ hSig (C * C), Matrix.mul_assoc,
      Matrix.trace_mul_comm]
  simp_rw [hpt]
  rw [integral_add (f := fun x ↦ ‖dotMu‖ ^ 2 + ⟪C.toEuclideanLin dotMu, x - μ⟫)
      ((integrable_const _).add hlin_int) (hquad_int.const_mul (1 / 4 : ℝ)),
    integral_add (integrable_const _) hlin_int, integral_const, probReal_univ, smul_eq_mul,
    one_mul, hlin_zero, add_zero, integral_const_mul, hquad_val, gaussianKineticEnergy_apply]

/-- Lebesgue density integral of the squared affine drift velocity norm against
`multivariateGaussianPDFReal μ Sig`. -/
theorem integral_norm_sq_gaussianAffineVelocity_multivariateGaussianPDFReal
    (dotMu μ : EuclideanSpace ℝ (Fin d)) {C Sig : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.IsSymm) (hSig : Sig.PosDef) :
    ∫ x, ‖gaussianAffineVelocity dotMu μ C x‖ ^ 2 * multivariateGaussianPDFReal μ Sig x =
      gaussianKineticEnergy dotMu C Sig := by
  rw [integral_mul_multivariateGaussianPDFReal_eq μ hSig,
    integral_norm_sq_gaussianAffineVelocity_multivariateGaussian dotMu μ hC hSig.posSemidef]

/-- Exact Gaussian expectation of the squared osmotic velocity norm: $\int
\|\mathbf{u}(x)\|^2\,\mathrm{d}\mathcal{N}(\mu, \Sigma)(x) = \beta^2\,\mathrm{Tr}(\Sigma^{-1})$
for positive-definite $\Sigma$. -/
theorem integral_norm_sq_osmoticVelocity_multivariateGaussian (β : ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef) :
    ∫ x, ‖osmoticVelocity β (multivariateGaussianPDFReal μ Sig) x‖ ^ 2
        ∂(multivariateGaussian μ Sig) =
      gaussianPotentialEnergy β Sig := by
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖osmoticVelocity β (multivariateGaussianPDFReal μ Sig) x‖ ^ 2 =
        β ^ 2 * ⟪(Sig⁻¹ ^ 2).toEuclideanLin (x - μ), x - μ⟫ := fun x ↦ by
    rw [osmoticVelocity_multivariateGaussianPDFReal β μ hSig x, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, neg_sq, ← real_inner_self_eq_norm_sq,
      inner_toEuclideanLin_symm (isSymm_inv_of_posDef hSig), toEuclideanLin_mul_apply, ← sq]
  simp_rw [hpt]
  rw [integral_const_mul, integral_inner_toEuclideanLin_sub_eq_trace μ hSig.posSemidef (Sig⁻¹ ^ 2)]
  have hmul : Sig⁻¹ ^ 2 * Sig = Sig⁻¹ := by
    rw [sq, mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hSig.det_pos.ne'), mul_one]
  rw [hmul, gaussianPotentialEnergy_apply]

/-- Lebesgue density integral of the squared osmotic velocity norm against
`multivariateGaussianPDFReal μ Sig`. -/
theorem integral_norm_sq_osmoticVelocity_multivariateGaussianPDFReal (β : ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef) :
    ∫ x, ‖osmoticVelocity β (multivariateGaussianPDFReal μ Sig) x‖ ^ 2 *
        multivariateGaussianPDFReal μ Sig x =
      gaussianPotentialEnergy β Sig := by
  rw [integral_mul_multivariateGaussianPDFReal_eq μ hSig,
    integral_norm_sq_osmoticVelocity_multivariateGaussian β μ hSig]

/-- Kinetic–potential reduction of the spatial Quantum Schrödinger Bridge Lagrangian for a
Gaussian measure: $\int (\|\mathbf{v}(x)\|^2 - \|\mathbf{u}(x)\|^2)\,\mathrm{d}\mathcal{N}(\mu,
\Sigma)(x) = K - U = \|\dot{\mu}\|^2 + \frac{1}{4}\,\mathrm{Tr}(C \Sigma C) -
\beta^2\,\mathrm{Tr}(\Sigma^{-1})$. -/
theorem integral_qsbReduced_gaussian_eq_kinetic_sub_potential (β : ℝ)
    (dotMu μ : EuclideanSpace ℝ (Fin d)) {C Sig : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.IsSymm) (hSig : Sig.PosDef) :
    ∫ x, (‖gaussianAffineVelocity dotMu μ C x‖ ^ 2 -
          ‖osmoticVelocity β (multivariateGaussianPDFReal μ Sig) x‖ ^ 2)
        ∂(multivariateGaussian μ Sig) =
      gaussianKineticEnergy dotMu C Sig - gaussianPotentialEnergy β Sig := by
  rw [integral_sub (integrable_norm_sq_gaussianAffineVelocity dotMu μ C Sig)
      (integrable_norm_sq_osmoticVelocity_multivariateGaussianPDFReal β μ hSig),
    integral_norm_sq_gaussianAffineVelocity_multivariateGaussian dotMu μ hC hSig.posSemidef,
    integral_norm_sq_osmoticVelocity_multivariateGaussian β μ hSig]

/-- Lebesgue density form of the kinetic–potential reduction of the spatial Quantum Schrödinger
Bridge Lagrangian for a Gaussian density: $\int (\|\mathbf{v}(x)\|^2 - \|\mathbf{u}(x)\|^2)
\mathcal{N}(x; \mu, \Sigma)\,\mathrm{d}x = K - U$. -/
theorem integral_qsbReduced_gaussian_multivariateGaussianPDFReal_eq_kinetic_sub_potential (β : ℝ)
    (dotMu μ : EuclideanSpace ℝ (Fin d)) {C Sig : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.IsSymm) (hSig : Sig.PosDef) :
    ∫ x, (‖gaussianAffineVelocity dotMu μ C x‖ ^ 2 -
          ‖osmoticVelocity β (multivariateGaussianPDFReal μ Sig) x‖ ^ 2) *
        multivariateGaussianPDFReal μ Sig x =
      gaussianKineticEnergy dotMu C Sig - gaussianPotentialEnergy β Sig := by
  rw [integral_mul_multivariateGaussianPDFReal_eq μ hSig,
    integral_qsbReduced_gaussian_eq_kinetic_sub_potential β dotMu μ hC hSig]

/-! ### 2. Commuting / Diagonal Special Case and Continuous Time-Integral Reductions -/

/-- Instantaneous Gaussian kinetic energy in the irrotational / diagonal case $C = \dot{\Sigma}
\Sigma^{-1}$: $K_{\mathrm{diag}} = \|\dot{\mu}\|^2 +
\frac{1}{4}\,\mathrm{Tr}(\dot{\Sigma}\dot{\Sigma}\Sigma^{-1})$. -/
def gaussianDiagonalKineticEnergy (dotMu : EuclideanSpace ℝ (Fin d))
    (dotSig Sig : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ‖dotMu‖ ^ 2 + (1 / 4 : ℝ) * (dotSig * dotSig * Sig⁻¹).trace
/-- Definitional unfolding of `gaussianDiagonalKineticEnergy`. -/
theorem gaussianDiagonalKineticEnergy_def (dotMu : EuclideanSpace ℝ (Fin d))
    (dotSig Sig : Matrix (Fin d) (Fin d) ℝ) :
    gaussianDiagonalKineticEnergy dotMu dotSig Sig =
      ‖dotMu‖ ^ 2 + (1 / 4 : ℝ) * (dotSig * dotSig * Sig⁻¹).trace := by rfl
/-- Evaluation of `gaussianDiagonalKineticEnergy`. -/
@[simp, grind =]
theorem gaussianDiagonalKineticEnergy_apply (dotMu : EuclideanSpace ℝ (Fin d))
    (dotSig Sig : Matrix (Fin d) (Fin d) ℝ) :
    gaussianDiagonalKineticEnergy dotMu dotSig Sig =
      ‖dotMu‖ ^ 2 + (1 / 4 : ℝ) * (dotSig * dotSig * Sig⁻¹).trace := by rfl

/-- Cyclicity of trace equivalences for `gaussianDiagonalKineticEnergy`:
$\mathrm{Tr}(\dot{\Sigma}\dot{\Sigma}\Sigma^{-1}) =
\mathrm{Tr}(\Sigma^{-1}\dot{\Sigma}\dot{\Sigma})$. -/
theorem gaussianDiagonalKineticEnergy_eq_trace_inv_mul (dotMu : EuclideanSpace ℝ (Fin d))
    (dotSig Sig : Matrix (Fin d) (Fin d) ℝ) :
    gaussianDiagonalKineticEnergy dotMu dotSig Sig =
      ‖dotMu‖ ^ 2 + (1 / 4 : ℝ) * (Sig⁻¹ * dotSig * dotSig).trace := by
  rw [gaussianDiagonalKineticEnergy_apply, Matrix.trace_mul_cycle, Matrix.mul_assoc]

/-- When $C = \dot{\Sigma} \Sigma^{-1}$ and $\Sigma$ is invertible, $\mathrm{Tr}(C \Sigma C) =
\mathrm{Tr}(\dot{\Sigma}\dot{\Sigma}\Sigma^{-1})$. -/
theorem trace_mul_cov_mul_eq_of_eq_mul_inv {dotSig Sig : Matrix (Fin d) (Fin d) ℝ}
    (hSig : IsUnit Sig.det) :
    ((dotSig * Sig⁻¹) * Sig * (dotSig * Sig⁻¹)).trace = (dotSig * dotSig * Sig⁻¹).trace := by
  have h1 : (dotSig * Sig⁻¹) * Sig = dotSig := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSig, Matrix.mul_one]
  rw [h1, ← Matrix.mul_assoc]

/-- Reduction of `gaussianKineticEnergy` to `gaussianDiagonalKineticEnergy` when $C =
\dot{\Sigma} \Sigma^{-1}$ and $\Sigma$ is invertible. -/
theorem gaussianKineticEnergy_eq_gaussianDiagonalKineticEnergy
    (dotMu : EuclideanSpace ℝ (Fin d)) {dotSig Sig : Matrix (Fin d) (Fin d) ℝ}
    (hSig : IsUnit Sig.det) :
    gaussianKineticEnergy dotMu (dotSig * Sig⁻¹) Sig =
      gaussianDiagonalKineticEnergy dotMu dotSig Sig := by
  rw [gaussianKineticEnergy_apply, gaussianDiagonalKineticEnergy_apply,
    trace_mul_cov_mul_eq_of_eq_mul_inv hSig]

/-- When $\dot{\Sigma}$ and $\Sigma$ are symmetric and commute with $\Sigma^{-1}$ (in
particular when $\dot{\Sigma}$ and $\Sigma$ are diagonal), $C = \dot{\Sigma} \Sigma^{-1}$ is
symmetric. -/
theorem isSymm_mul_inv_of_commute {dotSig Sig : Matrix (Fin d) (Fin d) ℝ}
    (hdot : dotSig.IsSymm) (hSig : Sig.PosDef) (hcomm : Commute dotSig Sig⁻¹) :
    (dotSig * Sig⁻¹).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, hdot.eq, (isSymm_inv_of_posDef hSig).eq, ← hcomm.eq]

/-- In the commuting / diagonal case $C = \dot{\Sigma} \Sigma^{-1}$, the spatial Gaussian
Quantum Schrödinger Bridge Lagrangian equals $\|\dot{\mu}\|^2 +
\frac{1}{4}\,\mathrm{Tr}(\dot{\Sigma}\dot{\Sigma}\Sigma^{-1}) -
\beta^2\,\mathrm{Tr}(\Sigma^{-1})$. -/
theorem integral_qsbReduced_gaussian_diag_eq (β : ℝ)
    (dotMu μ : EuclideanSpace ℝ (Fin d)) {dotSig Sig : Matrix (Fin d) (Fin d) ℝ}
    (hdot : dotSig.IsSymm) (hSig : Sig.PosDef) (hcomm : Commute dotSig Sig⁻¹) :
    ∫ x, (‖gaussianAffineVelocity dotMu μ (dotSig * Sig⁻¹) x‖ ^ 2 -
          ‖osmoticVelocity β (multivariateGaussianPDFReal μ Sig) x‖ ^ 2)
        ∂(multivariateGaussian μ Sig) =
      gaussianDiagonalKineticEnergy dotMu dotSig Sig - gaussianPotentialEnergy β Sig := by
  rw [integral_qsbReduced_gaussian_eq_kinetic_sub_potential β dotMu μ
      (isSymm_mul_inv_of_commute hdot hSig hcomm) hSig,
    gaussianKineticEnergy_eq_gaussianDiagonalKineticEnergy dotMu
      (isUnit_iff_ne_zero.mpr hSig.det_pos.ne')]

/-- Continuous time-integral kinetic–potential reduction of the Quantum Schrödinger Bridge
Lagrangian for a Gaussian flow over $t \in [0, 1]$:
$\int_0^1 \int (\|\mathbf{v}(x, t)\|^2 - \|\mathbf{u}(x, t)\|^2)\,\mathrm{d}\mathcal{N}(\mu(t),
\Sigma(t))(x)\,\mathrm{d}t = \int_0^1 (K(t) - U(t))\,\mathrm{d}t$. -/
theorem intervalIntegral_qsbReduced_gaussian_eq (β : ℝ)
    (dotMu μ : ℝ → EuclideanSpace ℝ (Fin d)) (C Sig : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hC : ∀ t ∈ Set.Icc (0 : ℝ) 1, (C t).IsSymm)
    (hSig : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Sig t).PosDef) :
    ∫ t in (0 : ℝ)..1,
        (∫ x, (‖gaussianAffineVelocity (dotMu t) (μ t) (C t) x‖ ^ 2 -
              ‖osmoticVelocity β (multivariateGaussianPDFReal (μ t) (Sig t)) x‖ ^ 2)
            ∂(multivariateGaussian (μ t) (Sig t))) =
      ∫ t in (0 : ℝ)..1,
        (gaussianKineticEnergy (dotMu t) (C t) (Sig t) - gaussianPotentialEnergy β (Sig t)) := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  exact integral_qsbReduced_gaussian_eq_kinetic_sub_potential β (dotMu t) (μ t) (hC t ht)
    (hSig t ht)

/-- Lebesgue density form of the continuous time-integral kinetic–potential reduction of the
Quantum Schrödinger Bridge Lagrangian for a Gaussian flow over $t \in [0, 1]$:
$\int_0^1 \int (\|\mathbf{v}(x, t)\|^2 - \|\mathbf{u}(x, t)\|^2)\,p(x, t)\,\mathrm{d}x\,
\mathrm{d}t = \int_0^1 (K(t) - U(t))\,\mathrm{d}t$. -/
theorem intervalIntegral_qsbReduced_gaussian_pdf_eq (β : ℝ)
    (dotMu μ : ℝ → EuclideanSpace ℝ (Fin d)) (C Sig : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hC : ∀ t ∈ Set.Icc (0 : ℝ) 1, (C t).IsSymm)
    (hSig : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Sig t).PosDef) :
    ∫ t in (0 : ℝ)..1,
        (∫ x, (‖gaussianAffineVelocity (dotMu t) (μ t) (C t) x‖ ^ 2 -
              ‖osmoticVelocity β (multivariateGaussianPDFReal (μ t) (Sig t)) x‖ ^ 2) *
            multivariateGaussianPDFReal (μ t) (Sig t) x) =
      ∫ t in (0 : ℝ)..1,
        (gaussianKineticEnergy (dotMu t) (C t) (Sig t) - gaussianPotentialEnergy β (Sig t)) := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  exact integral_qsbReduced_gaussian_multivariateGaussianPDFReal_eq_kinetic_sub_potential β
    (dotMu t) (μ t) (hC t ht) (hSig t ht)

/-- Continuous time-integral kinetic–potential reduction in the commuting / diagonal case
$C(t) = \dot{\Sigma}(t)\Sigma(t)^{-1}$ over $t \in [0, 1]$:
$\int_0^1 \int (\|\mathbf{v}(x, t)\|^2 - \|\mathbf{u}(x, t)\|^2)\,\mathrm{d}\mathcal{N}(\mu(t),
\Sigma(t))(x)\,\mathrm{d}t = \int_0^1 (K_{\mathrm{diag}}(t) - U(t))\,\mathrm{d}t$. -/
theorem intervalIntegral_qsbReduced_gaussian_diag_eq (β : ℝ)
    (dotMu μ : ℝ → EuclideanSpace ℝ (Fin d)) (dotSig Sig : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hdot : ∀ t ∈ Set.Icc (0 : ℝ) 1, (dotSig t).IsSymm)
    (hSig : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Sig t).PosDef)
    (hcomm : ∀ t ∈ Set.Icc (0 : ℝ) 1, Commute (dotSig t) (Sig t)⁻¹) :
    ∫ t in (0 : ℝ)..1,
        (∫ x, (‖gaussianAffineVelocity (dotMu t) (μ t) (dotSig t * (Sig t)⁻¹) x‖ ^ 2 -
              ‖osmoticVelocity β (multivariateGaussianPDFReal (μ t) (Sig t)) x‖ ^ 2)
            ∂(multivariateGaussian (μ t) (Sig t))) =
      ∫ t in (0 : ℝ)..1,
        (gaussianDiagonalKineticEnergy (dotMu t) (dotSig t) (Sig t) -
          gaussianPotentialEnergy β (Sig t)) := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  exact integral_qsbReduced_gaussian_diag_eq β (dotMu t) (μ t) (hdot t ht) (hSig t ht)
    (hcomm t ht)

/-- Lebesgue density form of the continuous time-integral kinetic–potential reduction in the
commuting / diagonal case $C(t) = \dot{\Sigma}(t)\Sigma(t)^{-1}$ over $t \in [0, 1]$. -/
theorem intervalIntegral_qsbReduced_gaussian_diag_pdf_eq (β : ℝ)
    (dotMu μ : ℝ → EuclideanSpace ℝ (Fin d)) (dotSig Sig : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hdot : ∀ t ∈ Set.Icc (0 : ℝ) 1, (dotSig t).IsSymm)
    (hSig : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Sig t).PosDef)
    (hcomm : ∀ t ∈ Set.Icc (0 : ℝ) 1, Commute (dotSig t) (Sig t)⁻¹) :
    ∫ t in (0 : ℝ)..1,
        (∫ x, (‖gaussianAffineVelocity (dotMu t) (μ t) (dotSig t * (Sig t)⁻¹) x‖ ^ 2 -
              ‖osmoticVelocity β (multivariateGaussianPDFReal (μ t) (Sig t)) x‖ ^ 2) *
            multivariateGaussianPDFReal (μ t) (Sig t) x) =
      ∫ t in (0 : ℝ)..1,
        (gaussianDiagonalKineticEnergy (dotMu t) (dotSig t) (Sig t) -
          gaussianPotentialEnergy β (Sig t)) := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  rw [integral_mul_multivariateGaussianPDFReal_eq (μ t) (hSig t ht),
    integral_qsbReduced_gaussian_diag_eq β (dotMu t) (μ t) (hdot t ht) (hSig t ht) (hcomm t ht)]

/-! ### 3. Discrete MFG Trajectory Optimization -/

/-- Discrete finite-difference mean derivative $\dot{\mu}(t) = \frac{\mu(t+1) -
\mu(t)}{\mathrm{d}t}$. -/
def discreteMeanDeriv (dt : ℝ) (μ_curr μ_next : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  dt⁻¹ • (μ_next - μ_curr)
/-- Definitional unfolding of `discreteMeanDeriv`. -/
theorem discreteMeanDeriv_def (dt : ℝ) (μ_curr μ_next : EuclideanSpace ℝ (Fin d)) :
    discreteMeanDeriv dt μ_curr μ_next = dt⁻¹ • (μ_next - μ_curr) := by rfl
/-- Evaluation of `discreteMeanDeriv`. -/
@[simp, grind =]
theorem discreteMeanDeriv_apply (dt : ℝ) (μ_curr μ_next : EuclideanSpace ℝ (Fin d)) :
    discreteMeanDeriv dt μ_curr μ_next = dt⁻¹ • (μ_next - μ_curr) := by rfl

/-- Discrete finite-difference covariance derivative $\dot{\Sigma}(t) = \frac{\Sigma(t+1) -
\Sigma(t)}{\mathrm{d}t}$. -/
def discreteCovDeriv (dt : ℝ) (Sig_curr Sig_next : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  dt⁻¹ • (Sig_next - Sig_curr)
/-- Definitional unfolding of `discreteCovDeriv`. -/
theorem discreteCovDeriv_def (dt : ℝ) (Sig_curr Sig_next : Matrix (Fin d) (Fin d) ℝ) :
    discreteCovDeriv dt Sig_curr Sig_next = dt⁻¹ • (Sig_next - Sig_curr) := by rfl
/-- Evaluation of `discreteCovDeriv`. -/
@[simp, grind =]
theorem discreteCovDeriv_apply (dt : ℝ) (Sig_curr Sig_next : Matrix (Fin d) (Fin d) ℝ) :
    discreteCovDeriv dt Sig_curr Sig_next = dt⁻¹ • (Sig_next - Sig_curr) := by rfl

/-- Discrete trajectory kinetic energy $\mathcal{K} = \sum_{t} \left[\|\dot{\mu}(t)\|^2 +
\frac{1}{4}\,\mathrm{Tr}(\Sigma^{-1}(t)\dot{\Sigma}(t)\dot{\Sigma}(t))\right]$. -/
def discreteTrajectoryKineticEnergy {T : Type*} [Fintype T]
    (dotMu : T → EuclideanSpace ℝ (Fin d)) (dotSig Sig : T → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ t : T, gaussianDiagonalKineticEnergy (dotMu t) (dotSig t) (Sig t)
/-- Definitional unfolding of `discreteTrajectoryKineticEnergy`. -/
theorem discreteTrajectoryKineticEnergy_def {T : Type*} [Fintype T]
    (dotMu : T → EuclideanSpace ℝ (Fin d)) (dotSig Sig : T → Matrix (Fin d) (Fin d) ℝ) :
    discreteTrajectoryKineticEnergy dotMu dotSig Sig =
      ∑ t : T, gaussianDiagonalKineticEnergy (dotMu t) (dotSig t) (Sig t) := by rfl
/-- Evaluation of `discreteTrajectoryKineticEnergy`. -/
@[simp, grind =]
theorem discreteTrajectoryKineticEnergy_apply {T : Type*} [Fintype T]
    (dotMu : T → EuclideanSpace ℝ (Fin d)) (dotSig Sig : T → Matrix (Fin d) (Fin d) ℝ) :
    discreteTrajectoryKineticEnergy dotMu dotSig Sig =
      ∑ t : T, gaussianDiagonalKineticEnergy (dotMu t) (dotSig t) (Sig t) := by rfl

/-- Discrete trajectory potential energy $\mathcal{U} = \beta^2 \sum_{t}
\mathrm{Tr}(\Sigma^{-1}(t))$. -/
def discreteTrajectoryPotentialEnergy {T : Type*} [Fintype T] (β : ℝ)
    (Sig : T → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ t : T, gaussianPotentialEnergy β (Sig t)
/-- Definitional unfolding of `discreteTrajectoryPotentialEnergy`. -/
theorem discreteTrajectoryPotentialEnergy_def {T : Type*} [Fintype T] (β : ℝ)
    (Sig : T → Matrix (Fin d) (Fin d) ℝ) :
    discreteTrajectoryPotentialEnergy β Sig = ∑ t : T, gaussianPotentialEnergy β (Sig t) := by
  rfl
/-- Evaluation of `discreteTrajectoryPotentialEnergy`. -/
@[simp, grind =]
theorem discreteTrajectoryPotentialEnergy_apply {T : Type*} [Fintype T] (β : ℝ)
    (Sig : T → Matrix (Fin d) (Fin d) ℝ) :
    discreteTrajectoryPotentialEnergy β Sig = ∑ t : T, gaussianPotentialEnergy β (Sig t) := by
  rfl

/-- Factoring $\beta^2$ out of `discreteTrajectoryPotentialEnergy`: $\mathcal{U} = \beta^2
\sum_t \mathrm{Tr}(\Sigma^{-1}(t))$. -/
theorem discreteTrajectoryPotentialEnergy_eq_mul_sum {T : Type*} [Fintype T] (β : ℝ)
    (Sig : T → Matrix (Fin d) (Fin d) ℝ) :
    discreteTrajectoryPotentialEnergy β Sig = β ^ 2 * ∑ t : T, (Sig t)⁻¹.trace := by
  simp [discreteTrajectoryPotentialEnergy_apply, gaussianPotentialEnergy_apply, ← Finset.mul_sum]

/-- Discrete Quantum Schrödinger Bridge Lagrangian objective $\mathcal{L}_{\mathrm{QSB}} =
\mathcal{K} - \mathcal{U}$. -/
def discreteTrajectoryQSBLoss {T : Type*} [Fintype T] (β : ℝ)
    (dotMu : T → EuclideanSpace ℝ (Fin d)) (dotSig Sig : T → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  discreteTrajectoryKineticEnergy dotMu dotSig Sig - discreteTrajectoryPotentialEnergy β Sig
/-- Definitional unfolding of `discreteTrajectoryQSBLoss`. -/
theorem discreteTrajectoryQSBLoss_def {T : Type*} [Fintype T] (β : ℝ)
    (dotMu : T → EuclideanSpace ℝ (Fin d)) (dotSig Sig : T → Matrix (Fin d) (Fin d) ℝ) :
    discreteTrajectoryQSBLoss β dotMu dotSig Sig =
      discreteTrajectoryKineticEnergy dotMu dotSig Sig -
        discreteTrajectoryPotentialEnergy β Sig := by rfl
/-- Evaluation of `discreteTrajectoryQSBLoss`. -/
@[simp, grind =]
theorem discreteTrajectoryQSBLoss_apply {T : Type*} [Fintype T] (β : ℝ)
    (dotMu : T → EuclideanSpace ℝ (Fin d)) (dotSig Sig : T → Matrix (Fin d) (Fin d) ℝ) :
    discreteTrajectoryQSBLoss β dotMu dotSig Sig =
      discreteTrajectoryKineticEnergy dotMu dotSig Sig -
        discreteTrajectoryPotentialEnergy β Sig := by rfl

/-- Decomposition of `discreteTrajectoryQSBLoss` as the time sum of instantaneous $K(t_i) -
U(t_i)$ contributions. -/
theorem discreteTrajectoryQSBLoss_eq_sum {T : Type*} [Fintype T] (β : ℝ)
    (dotMu : T → EuclideanSpace ℝ (Fin d)) (dotSig Sig : T → Matrix (Fin d) (Fin d) ℝ) :
    discreteTrajectoryQSBLoss β dotMu dotSig Sig =
      ∑ t : T, (gaussianDiagonalKineticEnergy (dotMu t) (dotSig t) (Sig t) -
          gaussianPotentialEnergy β (Sig t)) := by
  rw [discreteTrajectoryQSBLoss_apply, discreteTrajectoryKineticEnergy_apply,
    discreteTrajectoryPotentialEnergy_apply, ← Finset.sum_sub_distrib]

/-- Total Mean-Field Game objective with obstacle penalty: $\mathcal{L}_{\mathrm{total}} =
\mathcal{L}_{\mathrm{QSB}} + \lambda_{\mathrm{obs}} \mathcal{L}_{\mathrm{obs}}$. -/
def discreteTrajectoryTotalLoss {T : Type*} [Fintype T] (β : ℝ)
    (dotMu : T → EuclideanSpace ℝ (Fin d)) (dotSig Sig : T → Matrix (Fin d) (Fin d) ℝ)
    (lambdaObs lossObs : ℝ) : ℝ :=
  discreteTrajectoryQSBLoss β dotMu dotSig Sig + lambdaObs * lossObs
/-- Definitional unfolding of `discreteTrajectoryTotalLoss`. -/
theorem discreteTrajectoryTotalLoss_def {T : Type*} [Fintype T] (β : ℝ)
    (dotMu : T → EuclideanSpace ℝ (Fin d)) (dotSig Sig : T → Matrix (Fin d) (Fin d) ℝ)
    (lambdaObs lossObs : ℝ) :
    discreteTrajectoryTotalLoss β dotMu dotSig Sig lambdaObs lossObs =
      discreteTrajectoryQSBLoss β dotMu dotSig Sig + lambdaObs * lossObs := by rfl
/-- Evaluation of `discreteTrajectoryTotalLoss`. -/
@[simp, grind =]
theorem discreteTrajectoryTotalLoss_apply {T : Type*} [Fintype T] (β : ℝ)
    (dotMu : T → EuclideanSpace ℝ (Fin d)) (dotSig Sig : T → Matrix (Fin d) (Fin d) ℝ)
    (lambdaObs lossObs : ℝ) :
    discreteTrajectoryTotalLoss β dotMu dotSig Sig lambdaObs lossObs =
      discreteTrajectoryQSBLoss β dotMu dotSig Sig + lambdaObs * lossObs := by rfl

/-! ### 4. Stochastic Population Update Map and Mean/Covariance Preservation -/

/-- Stochastic population update map with covariance-scaled noise: $T(x, w) = \mu_{i+1} +
\sqrt{1 - 2\beta}\,\Sigma_{i+1}^{1/2} \Sigma_i^{-1/2} (x - \mu_i) +
\sqrt{2\beta}\,\Sigma_{i+1}^{1/2} w$. -/
def populationUpdateMap (β : ℝ) (μ_curr μ_next : EuclideanSpace ℝ (Fin d))
    (Sig_curr Sig_next : Matrix (Fin d) (Fin d) ℝ)
    (x w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  μ_next + √(1 - 2 * β) • (CFC.sqrt Sig_next * (CFC.sqrt Sig_curr)⁻¹).toEuclideanLin (x - μ_curr) +
    √(2 * β) • (CFC.sqrt Sig_next).toEuclideanLin w
/-- Definitional unfolding of `populationUpdateMap`. -/
theorem populationUpdateMap_def (β : ℝ) (μ_curr μ_next : EuclideanSpace ℝ (Fin d))
    (Sig_curr Sig_next : Matrix (Fin d) (Fin d) ℝ) :
    populationUpdateMap β μ_curr μ_next Sig_curr Sig_next =
      fun x w ↦ μ_next +
        √(1 - 2 * β) • (CFC.sqrt Sig_next * (CFC.sqrt Sig_curr)⁻¹).toEuclideanLin (x - μ_curr) +
        √(2 * β) • (CFC.sqrt Sig_next).toEuclideanLin w := by rfl
/-- Pointwise evaluation of `populationUpdateMap`. -/
@[simp, grind =]
theorem populationUpdateMap_apply (β : ℝ) (μ_curr μ_next : EuclideanSpace ℝ (Fin d))
    (Sig_curr Sig_next : Matrix (Fin d) (Fin d) ℝ) (x w : EuclideanSpace ℝ (Fin d)) :
    populationUpdateMap β μ_curr μ_next Sig_curr Sig_next x w =
      μ_next +
        √(1 - 2 * β) • (CFC.sqrt Sig_next * (CFC.sqrt Sig_curr)⁻¹).toEuclideanLin (x - μ_curr) +
        √(2 * β) • (CFC.sqrt Sig_next).toEuclideanLin w := by rfl

/-- Stochastic population update map with unscaled isotropic noise increment:
$T_{\mathrm{iso}}(x, w) = \mu_{i+1} + \sqrt{1 - 2\beta}\,\Sigma_{i+1}^{1/2} \Sigma_i^{-1/2} (x
- \mu_i) + \sqrt{2\beta}\,w$. -/
def populationUpdateMapIsotropic (β : ℝ) (μ_curr μ_next : EuclideanSpace ℝ (Fin d))
    (Sig_curr Sig_next : Matrix (Fin d) (Fin d) ℝ)
    (x w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  μ_next + √(1 - 2 * β) • (CFC.sqrt Sig_next * (CFC.sqrt Sig_curr)⁻¹).toEuclideanLin (x - μ_curr) +
    √(2 * β) • w
/-- Definitional unfolding of `populationUpdateMapIsotropic`. -/
theorem populationUpdateMapIsotropic_def (β : ℝ) (μ_curr μ_next : EuclideanSpace ℝ (Fin d))
    (Sig_curr Sig_next : Matrix (Fin d) (Fin d) ℝ) :
    populationUpdateMapIsotropic β μ_curr μ_next Sig_curr Sig_next =
      fun x w ↦ μ_next +
        √(1 - 2 * β) • (CFC.sqrt Sig_next * (CFC.sqrt Sig_curr)⁻¹).toEuclideanLin (x - μ_curr) +
        √(2 * β) • w := by rfl
/-- Pointwise evaluation of `populationUpdateMapIsotropic`. -/
@[simp, grind =]
theorem populationUpdateMapIsotropic_apply (β : ℝ) (μ_curr μ_next : EuclideanSpace ℝ (Fin d))
    (Sig_curr Sig_next : Matrix (Fin d) (Fin d) ℝ) (x w : EuclideanSpace ℝ (Fin d)) :
    populationUpdateMapIsotropic β μ_curr μ_next Sig_curr Sig_next x w =
      μ_next +
        √(1 - 2 * β) • (CFC.sqrt Sig_next * (CFC.sqrt Sig_curr)⁻¹).toEuclideanLin (x - μ_curr) +
        √(2 * β) • w := by rfl

private lemma isSymm_cfc_sqrt (S : Matrix (Fin d) (Fin d) ℝ) : (CFC.sqrt S).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian
private lemma isSymm_inv_cfc_sqrt (S : Matrix (Fin d) (Fin d) ℝ) : ((CFC.sqrt S)⁻¹).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_cfc_sqrt S).eq]

/-- Whitening-recoloring sandwich identity: for positive-definite $\Sigma_i$ and
positive-semidefinite $\Sigma_{i+1}$, $(\Sigma_{i+1}^{1/2} \Sigma_i^{-1/2}) \Sigma_i
(\Sigma_{i+1}^{1/2} \Sigma_i^{-1/2})^\top = \Sigma_{i+1}$. -/
theorem sqrt_mul_inv_sqrt_cov_sandwich {Sig_curr Sig_next : Matrix (Fin d) (Fin d) ℝ}
    (hCurr : Sig_curr.PosDef) (hNext : Sig_next.PosSemidef) :
    (CFC.sqrt Sig_next * (CFC.sqrt Sig_curr)⁻¹) * Sig_curr *
        (CFC.sqrt Sig_next * (CFC.sqrt Sig_curr)⁻¹)ᵀ =
      Sig_next := by
  have hRR : CFC.sqrt Sig_curr * CFC.sqrt Sig_curr = Sig_curr :=
    CFC.sqrt_mul_sqrt_self Sig_curr hCurr.posSemidef.nonneg
  have hdetS : 0 < Sig_curr.det := hCurr.det_pos
  have hdetR : (CFC.sqrt Sig_curr).det = √Sig_curr.det := by
    simpa using hCurr.posSemidef.det_sqrt
  have hRunit : IsUnit (CFC.sqrt Sig_curr).det :=
    isUnit_iff_ne_zero.mpr (by rw [hdetR]; positivity)
  rw [Matrix.transpose_mul, (isSymm_cfc_sqrt Sig_next).eq, (isSymm_inv_cfc_sqrt Sig_curr).eq]
  calc
    CFC.sqrt Sig_next * (CFC.sqrt Sig_curr)⁻¹ * Sig_curr *
        ((CFC.sqrt Sig_curr)⁻¹ * CFC.sqrt Sig_next)
      = CFC.sqrt Sig_next * (((CFC.sqrt Sig_curr)⁻¹ * CFC.sqrt Sig_curr) *
            (CFC.sqrt Sig_curr * (CFC.sqrt Sig_curr)⁻¹)) *
          CFC.sqrt Sig_next := by
        nth_rw 2 [← hRR]; simp only [Matrix.mul_assoc]
    _ = CFC.sqrt Sig_next * CFC.sqrt Sig_next := by
        rw [Matrix.nonsing_inv_mul _ hRunit, Matrix.mul_nonsing_inv _ hRunit, Matrix.mul_one,
          Matrix.mul_one]
    _ = Sig_next := CFC.sqrt_mul_sqrt_self Sig_next hNext.nonneg

/-- Exact covariance preservation of `populationUpdateMap` for $0 \le \beta \le 1/2$: $(\sqrt{1
- 2\beta})^2 (\Sigma_{i+1}^{1/2} \Sigma_i^{-1/2}) \Sigma_i (\Sigma_{i+1}^{1/2}
\Sigma_i^{-1/2})^\top + (\sqrt{2\beta})^2 \Sigma_{i+1}^{1/2} (\Sigma_{i+1}^{1/2})^\top =
\Sigma_{i+1}$. -/
theorem populationUpdateMap_cov_eq {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2)
    {Sig_curr Sig_next : Matrix (Fin d) (Fin d) ℝ}
    (hCurr : Sig_curr.PosDef) (hNext : Sig_next.PosSemidef) :
    (√(1 - 2 * β)) ^ 2 •
        ((CFC.sqrt Sig_next * (CFC.sqrt Sig_curr)⁻¹) * Sig_curr *
          (CFC.sqrt Sig_next * (CFC.sqrt Sig_curr)⁻¹)ᵀ) +
      (√(2 * β)) ^ 2 • (CFC.sqrt Sig_next * (CFC.sqrt Sig_next)ᵀ) = Sig_next := by
  have h1 : 0 ≤ 1 - 2 * β := by linarith
  have h2 : 0 ≤ 2 * β := by linarith
  rw [Real.sq_sqrt h1, Real.sq_sqrt h2, sqrt_mul_inv_sqrt_cov_sandwich hCurr hNext,
    hNext.sqrt_mul_transpose_sqrt, ← add_smul]
  have hsum : 1 - 2 * β + 2 * β = 1 := by ring
  rw [hsum, one_smul]

/-- Covariance produced by the unscaled isotropic noise update `populationUpdateMapIsotropic`
for $0 \le \beta \le 1/2$: $(\sqrt{1 - 2\beta})^2 (\Sigma_{i+1}^{1/2} \Sigma_i^{-1/2}) \Sigma_i
(\Sigma_{i+1}^{1/2} \Sigma_i^{-1/2})^\top + (\sqrt{2\beta})^2 I = (1 - 2\beta)\Sigma_{i+1} +
2\beta I$. -/
theorem populationUpdateMapIsotropic_cov_eq {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2)
    {Sig_curr Sig_next : Matrix (Fin d) (Fin d) ℝ}
    (hCurr : Sig_curr.PosDef) (hNext : Sig_next.PosSemidef) :
    (√(1 - 2 * β)) ^ 2 •
        ((CFC.sqrt Sig_next * (CFC.sqrt Sig_curr)⁻¹) * Sig_curr *
          (CFC.sqrt Sig_next * (CFC.sqrt Sig_curr)⁻¹)ᵀ) +
      (√(2 * β)) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (1 - 2 * β) • Sig_next + (2 * β) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have h1 : 0 ≤ 1 - 2 * β := by linarith
  have h2 : 0 ≤ 2 * β := by linarith
  rw [Real.sq_sqrt h1, Real.sq_sqrt h2, sqrt_mul_inv_sqrt_cov_sandwich hCurr hNext]

/-- Iterated Gaussian expectation of `populationUpdateMap` preserves the target mean
$\mu_{i+1}$. -/
theorem integral_populationUpdateMap_mean (β : ℝ) (μ_curr μ_next : EuclideanSpace ℝ (Fin d))
    (Sig_curr Sig_next : Matrix (Fin d) (Fin d) ℝ) :
    ∫ w, (∫ x, populationUpdateMap β μ_curr μ_next Sig_curr Sig_next x w
          ∂(multivariateGaussian μ_curr Sig_curr))
        ∂(multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) =
      μ_next := by
  set γx := multivariateGaussian μ_curr Sig_curr
  set γw := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ)
  set A := CFC.sqrt Sig_next * (CFC.sqrt Sig_curr)⁻¹; set B := CFC.sqrt Sig_next
  have hAx_int : Integrable (fun x ↦ √(1 - 2 * β) • A.toEuclideanLin (x - μ_curr)) γx :=
    (integrable_toEuclideanLin_sub μ_curr Sig_curr A).smul √(1 - 2 * β)
  have hAx_zero : ∫ x, √(1 - 2 * β) • A.toEuclideanLin (x - μ_curr) ∂γx = 0 := by
    rw [integral_smul, integral_toEuclideanLin_sub_eq_zero, smul_zero]
  have hinter_x : ∀ w : EuclideanSpace ℝ (Fin d),
      ∫ x, populationUpdateMap β μ_curr μ_next Sig_curr Sig_next x w ∂γx =
        μ_next + √(2 * β) • B.toEuclideanLin w := fun w ↦ by
    simp only [populationUpdateMap_apply]
    have hre : (fun x : EuclideanSpace ℝ (Fin d) ↦
          μ_next + √(1 - 2 * β) • A.toEuclideanLin (x - μ_curr) +
            √(2 * β) • B.toEuclideanLin w) =
        fun x ↦ (μ_next + √(2 * β) • B.toEuclideanLin w) +
          √(1 - 2 * β) • A.toEuclideanLin (x - μ_curr) := by
      ext x i; simp [add_assoc, add_comm, add_left_comm]
    rw [hre, integral_add (integrable_const _) hAx_int,
      integral_const, probReal_univ, one_smul, hAx_zero, add_zero]
  simp_rw [hinter_x]
  have hBw_eq : (fun w : EuclideanSpace ℝ (Fin d) ↦ √(2 * β) • B.toEuclideanLin w) =
      fun w ↦ √(2 * β) • B.toEuclideanLin (w - 0) := by ext w i; simp
  have hBw_int : Integrable (fun w ↦ √(2 * β) • B.toEuclideanLin w) γw := by
    rw [hBw_eq]; exact (integrable_toEuclideanLin_sub 0 1 B).smul √(2 * β)
  have hBw_zero : ∫ w, √(2 * β) • B.toEuclideanLin w ∂γw = 0 := by
    rw [hBw_eq, integral_smul, integral_toEuclideanLin_sub_eq_zero, smul_zero]
  rw [integral_add (integrable_const _) hBw_int,
    integral_const, probReal_univ, one_smul, hBw_zero, add_zero]

private lemma integrable_inner_toEuclideanLin_sub_sq (μ : EuclideanSpace ℝ (Fin d))
    (Sig M : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ ⟪u, M.toEuclideanLin (x - μ)⟫ ^ 2) (multivariateGaussian μ Sig) := by
  set γ := multivariateGaussian μ Sig
  have hc : MemLp (fun x ↦ x - μ) 2 γ := IsGaussian.memLp_two_id.sub (memLp_const μ)
  have hlin_mem : MemLp (fun x ↦ ⟪Mᵀ.toEuclideanLin u, x - μ⟫) 2 γ :=
    (innerSL ℝ (Mᵀ.toEuclideanLin u)).comp_memLp' hc
  have hsq := hlin_mem.integrable_mul hlin_mem
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u, M.toEuclideanLin (x - μ)⟫ ^ 2) =
      ((fun x ↦ ⟪Mᵀ.toEuclideanLin u, x - μ⟫) * fun x ↦ ⟪Mᵀ.toEuclideanLin u, x - μ⟫) := by
    ext x; dsimp only [Pi.mul_apply]; rw [inner_toEuclideanLin_left M u (x - μ), sq]
  rwa [heq]
private lemma integral_inner_toEuclideanLin_sub_sq (μ : EuclideanSpace ℝ (Fin d))
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosSemidef)
    (M : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ⟪u, M.toEuclideanLin (x - μ)⟫ ^ 2 ∂(multivariateGaussian μ Sig) =
      ⟪u, (M * Sig * Mᵀ).toEuclideanLin u⟫ := by
  set γ := multivariateGaussian μ Sig
  have hμ : MemLp id 2 γ := IsGaussian.memLp_two_id
  have hcov := covariance_inner_matrix_multivariateGaussian μ hSig M M u u
  have hmean : ∫ z, ⟪u, M.toEuclideanLin z⟫ ∂γ = ⟪u, M.toEuclideanLin μ⟫ := by
    have hfn : (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪u, M.toEuclideanLin z⟫) =
        fun z ↦ ⟪Mᵀ.toEuclideanLin u, z⟫ := funext fun z ↦ inner_toEuclideanLin_left M u z
    rw [hfn, integral_inner (f := fun z ↦ z) (hμ.integrable one_le_two),
      integral_id_multivariateGaussian, ← congrFun hfn μ]
  rw [covariance, hmean] at hcov
  have hsub_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u, M.toEuclideanLin (x - μ)⟫ ^ 2) =
      fun x ↦ (⟪u, M.toEuclideanLin x⟫ - ⟪u, M.toEuclideanLin μ⟫) *
        (⟪u, M.toEuclideanLin x⟫ - ⟪u, M.toEuclideanLin μ⟫) := by
    ext x; rw [map_sub, inner_sub_right, sq]
  rw [hsub_eq, hcov]
  simp [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm,
    Matrix.mul_assoc]

/-- Iterated Gaussian expectation of the directional variance of `populationUpdateMap` about
$\mu_{i+1}$ recovers the exact target covariance quadratic form $\langle u, \Sigma_{i+1} u
\rangle$ for every $u \in \mathbb{R}^d$ and $0 \le \beta \le 1/2$. -/
theorem integral_populationUpdateMap_second_moment {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2)
    (μ_curr μ_next : EuclideanSpace ℝ (Fin d))
    {Sig_curr Sig_next : Matrix (Fin d) (Fin d) ℝ}
    (hCurr : Sig_curr.PosDef) (hNext : Sig_next.PosSemidef)
    (u : EuclideanSpace ℝ (Fin d)) :
    ∫ w, (∫ x, ⟪u, populationUpdateMap β μ_curr μ_next Sig_curr Sig_next x w - μ_next⟫ ^ 2
          ∂(multivariateGaussian μ_curr Sig_curr))
        ∂(multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) =
      ⟪u, Sig_next.toEuclideanLin u⟫ := by
  set γx := multivariateGaussian μ_curr Sig_curr
  set γw := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ)
  set A := CFC.sqrt Sig_next * (CFC.sqrt Sig_curr)⁻¹; set B := CFC.sqrt Sig_next
  have h1 : 0 ≤ 1 - 2 * β := by linarith
  have h2 : 0 ≤ 2 * β := by linarith
  have hAx_lin_int : Integrable (fun x ↦ ⟪u, A.toEuclideanLin (x - μ_curr)⟫) γx :=
    (integrable_toEuclideanLin_sub μ_curr Sig_curr A).const_inner u
  have hAx_lin_zero : ∫ x, ⟪u, A.toEuclideanLin (x - μ_curr)⟫ ∂γx = 0 := by
    rw [integral_inner (integrable_toEuclideanLin_sub μ_curr Sig_curr A) u,
      integral_toEuclideanLin_sub_eq_zero, inner_zero_right]
  have hAx_sq_int := integrable_inner_toEuclideanLin_sub_sq μ_curr Sig_curr A u
  have hAx_sq : ∫ x, ⟪u, A.toEuclideanLin (x - μ_curr)⟫ ^ 2 ∂γx =
      ⟪u, Sig_next.toEuclideanLin u⟫ := by
    rw [integral_inner_toEuclideanLin_sub_sq μ_curr hCurr.posSemidef A u,
      sqrt_mul_inv_sqrt_cov_sandwich hCurr hNext]
  have hinter_x : ∀ w : EuclideanSpace ℝ (Fin d),
      ∫ x, ⟪u, populationUpdateMap β μ_curr μ_next Sig_curr Sig_next x w - μ_next⟫ ^ 2 ∂γx =
        (1 - 2 * β) * ⟪u, Sig_next.toEuclideanLin u⟫ +
          (2 * β) * ⟪u, B.toEuclideanLin w⟫ ^ 2 := fun w ↦ by
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        ⟪u, populationUpdateMap β μ_curr μ_next Sig_curr Sig_next x w - μ_next⟫ ^ 2 =
          (1 - 2 * β) * ⟪u, A.toEuclideanLin (x - μ_curr)⟫ ^ 2 +
            (2 * √(1 - 2 * β) * √(2 * β) * ⟪u, B.toEuclideanLin w⟫) *
              ⟪u, A.toEuclideanLin (x - μ_curr)⟫ +
            (2 * β) * ⟪u, B.toEuclideanLin w⟫ ^ 2 := fun x ↦ by
      have hsub : populationUpdateMap β μ_curr μ_next Sig_curr Sig_next x w - μ_next =
          √(1 - 2 * β) • A.toEuclideanLin (x - μ_curr) +
            √(2 * β) • B.toEuclideanLin w := by rw [populationUpdateMap_apply]; abel
      rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
      calc
        (√(1 - 2 * β) * ⟪u, A.toEuclideanLin (x - μ_curr)⟫ +
            √(2 * β) * ⟪u, B.toEuclideanLin w⟫) ^ 2
          = (√(1 - 2 * β)) ^ 2 * ⟪u, A.toEuclideanLin (x - μ_curr)⟫ ^ 2 +
              (2 * √(1 - 2 * β) * √(2 * β) * ⟪u, B.toEuclideanLin w⟫) *
                ⟪u, A.toEuclideanLin (x - μ_curr)⟫ +
              (√(2 * β)) ^ 2 * ⟪u, B.toEuclideanLin w⟫ ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt h1, Real.sq_sqrt h2]
    simp_rw [hpt]
    rw [integral_add (f := fun x ↦ (1 - 2 * β) * ⟪u, A.toEuclideanLin (x - μ_curr)⟫ ^ 2 +
          (2 * √(1 - 2 * β) * √(2 * β) * ⟪u, B.toEuclideanLin w⟫) *
            ⟪u, A.toEuclideanLin (x - μ_curr)⟫)
        ((hAx_sq_int.const_mul _).add (hAx_lin_int.const_mul _))
        (integrable_const _),
      integral_add (hAx_sq_int.const_mul _) (hAx_lin_int.const_mul _),
      integral_const_mul, integral_const_mul, hAx_sq, hAx_lin_zero, mul_zero, add_zero,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  simp_rw [hinter_x]
  have hBw_fn : (fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪u, B.toEuclideanLin w⟫ ^ 2) =
      fun w ↦ ⟪u, B.toEuclideanLin (w - 0)⟫ ^ 2 := by ext w; simp
  have hBw_sq_int : Integrable (fun w ↦ ⟪u, B.toEuclideanLin w⟫ ^ 2) γw := by
    rw [hBw_fn]; exact integrable_inner_toEuclideanLin_sub_sq 0 1 B u
  have hBw_sq : ∫ w, ⟪u, B.toEuclideanLin w⟫ ^ 2 ∂γw = ⟪u, Sig_next.toEuclideanLin u⟫ := by
    rw [hBw_fn, integral_inner_toEuclideanLin_sub_sq 0 Matrix.PosSemidef.one B u,
      Matrix.mul_one, hNext.sqrt_mul_transpose_sqrt]
  rw [integral_add (integrable_const _) (hBw_sq_int.const_mul (2 * β)),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hBw_sq]
  ring

private lemma populationUpdateMap_affine_params {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2)
    (μ_curr μ_next : EuclideanSpace ℝ (Fin d))
    {Sig_curr Sig_next : Matrix (Fin d) (Fin d) ℝ}
    (hCurr : Sig_curr.PosDef) (hNext : Sig_next.PosSemidef) :
    ∃ (A B : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)),
      (∀ x w : EuclideanSpace ℝ (Fin d),
        populationUpdateMap β μ_curr μ_next Sig_curr Sig_next x w =
          b + A.toEuclideanLin x + B.toEuclideanLin w) ∧
      b + A.toEuclideanLin μ_curr + B.toEuclideanLin (0 : EuclideanSpace ℝ (Fin d)) = μ_next ∧
      A * Sig_curr * Aᵀ + B * (1 : Matrix (Fin d) (Fin d) ℝ) * Bᵀ = Sig_next := by
  let A : Matrix (Fin d) (Fin d) ℝ :=
    √(1 - 2 * β) • (CFC.sqrt Sig_next * (CFC.sqrt Sig_curr)⁻¹)
  let B : Matrix (Fin d) (Fin d) ℝ := √(2 * β) • CFC.sqrt Sig_next
  let b : EuclideanSpace ℝ (Fin d) := μ_next - A.toEuclideanLin μ_curr
  refine ⟨A, B, b, fun x w ↦ ?_, ?_, ?_⟩
  · simp only [populationUpdateMap_apply, b, A, B, map_smul, map_sub,
      LinearMap.smul_apply, smul_sub]
    abel
  · simp [b]
  · have hA : A * Sig_curr * Aᵀ =
        (√(1 - 2 * β)) ^ 2 •
          ((CFC.sqrt Sig_next * (CFC.sqrt Sig_curr)⁻¹) * Sig_curr *
            (CFC.sqrt Sig_next * (CFC.sqrt Sig_curr)⁻¹)ᵀ) := by
      simp [A, sq, smul_smul]
    have hB : B * (1 : Matrix (Fin d) (Fin d) ℝ) * Bᵀ =
        (√(2 * β)) ^ 2 • (CFC.sqrt Sig_next * (CFC.sqrt Sig_next)ᵀ) := by
      simp [B, sq, smul_smul]
    rw [hA, hB, populationUpdateMap_cov_eq hβ0 hβ1 hCurr hNext]

private lemma populationUpdateMapIsotropic_affine_params {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2)
    (μ_curr μ_next : EuclideanSpace ℝ (Fin d))
    {Sig_curr Sig_next : Matrix (Fin d) (Fin d) ℝ}
    (hCurr : Sig_curr.PosDef) (hNext : Sig_next.PosSemidef) :
    ∃ (A B : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)),
      (∀ x w : EuclideanSpace ℝ (Fin d),
        populationUpdateMapIsotropic β μ_curr μ_next Sig_curr Sig_next x w =
          b + A.toEuclideanLin x + B.toEuclideanLin w) ∧
      b + A.toEuclideanLin μ_curr + B.toEuclideanLin (0 : EuclideanSpace ℝ (Fin d)) = μ_next ∧
      A * Sig_curr * Aᵀ + B * (1 : Matrix (Fin d) (Fin d) ℝ) * Bᵀ =
        (1 - 2 * β) • Sig_next + (2 * β) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  let A : Matrix (Fin d) (Fin d) ℝ :=
    √(1 - 2 * β) • (CFC.sqrt Sig_next * (CFC.sqrt Sig_curr)⁻¹)
  let B : Matrix (Fin d) (Fin d) ℝ := √(2 * β) • (1 : Matrix (Fin d) (Fin d) ℝ)
  let b : EuclideanSpace ℝ (Fin d) := μ_next - A.toEuclideanLin μ_curr
  refine ⟨A, B, b, fun x w ↦ ?_, ?_, ?_⟩
  · have hBw : B.toEuclideanLin w = √(2 * β) • w := by simp [B]
    simp only [populationUpdateMapIsotropic_apply, b, A, hBw, map_smul, map_sub,
      LinearMap.smul_apply, smul_sub]
    abel
  · simp [b]
  · have hA : A * Sig_curr * Aᵀ =
        (√(1 - 2 * β)) ^ 2 •
          ((CFC.sqrt Sig_next * (CFC.sqrt Sig_curr)⁻¹) * Sig_curr *
            (CFC.sqrt Sig_next * (CFC.sqrt Sig_curr)⁻¹)ᵀ) := by
      simp [A, sq, smul_smul]
    have hB : B * (1 : Matrix (Fin d) (Fin d) ℝ) * Bᵀ =
        (√(2 * β)) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      simp [B, sq, smul_smul]
    rw [hA, hB, populationUpdateMapIsotropic_cov_eq hβ0 hβ1 hCurr hNext]

/-- Pushing the independent Gaussian product law $\mathcal{N}(\mu_i, \Sigma_i) \otimes
\mathcal{N}(0, I)$ forward under the covariance-scaled stochastic population update map
`populationUpdateMap` yields the exact target Gaussian law $\mathcal{N}(\mu_{i+1}, \Sigma_{i+1})$
for $0 \le \beta \le 1/2$. -/
theorem populationUpdateMap_map_prod_eq {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2)
    (μ_curr μ_next : EuclideanSpace ℝ (Fin d))
    {Sig_curr Sig_next : Matrix (Fin d) (Fin d) ℝ}
    (hCurr : Sig_curr.PosDef) (hNext : Sig_next.PosSemidef) :
    ((multivariateGaussian μ_curr Sig_curr).prod
        (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ))).map
      (fun p ↦ populationUpdateMap β μ_curr μ_next Sig_curr Sig_next p.1 p.2) =
      multivariateGaussian μ_next Sig_next := by
  obtain ⟨A, B, b, hfn, hmean, hcov⟩ :=
    populationUpdateMap_affine_params hβ0 hβ1 μ_curr μ_next hCurr hNext
  have h := multivariateGaussian_prod_map_affine μ_curr (0 : EuclideanSpace ℝ (Fin d))
    hCurr.posSemidef Matrix.PosSemidef.one A B b
  have hmap : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b + A.toEuclideanLin p.1 + B.toEuclideanLin p.2) =
      fun p ↦ populationUpdateMap β μ_curr μ_next Sig_curr Sig_next p.1 p.2 :=
    funext fun p ↦ (hfn p.1 p.2).symm
  rwa [hmap, hmean, hcov] at h

/-- Pushing the independent Gaussian product law $\mathcal{N}(\mu_i, \Sigma_i) \otimes
\mathcal{N}(0, I)$ forward under the unscaled isotropic population update map
`populationUpdateMapIsotropic` yields $\mathcal{N}(\mu_{i+1}, (1 - 2\beta)\Sigma_{i+1} +
2\beta I)$ for $0 \le \beta \le 1/2$. -/
theorem populationUpdateMapIsotropic_map_prod_eq {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2)
    (μ_curr μ_next : EuclideanSpace ℝ (Fin d))
    {Sig_curr Sig_next : Matrix (Fin d) (Fin d) ℝ}
    (hCurr : Sig_curr.PosDef) (hNext : Sig_next.PosSemidef) :
    ((multivariateGaussian μ_curr Sig_curr).prod
        (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ))).map
      (fun p ↦ populationUpdateMapIsotropic β μ_curr μ_next Sig_curr Sig_next p.1 p.2) =
      multivariateGaussian μ_next
        ((1 - 2 * β) • Sig_next + (2 * β) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  obtain ⟨A, B, b, hfn, hmean, hcov⟩ :=
    populationUpdateMapIsotropic_affine_params hβ0 hβ1 μ_curr μ_next hCurr hNext
  have h := multivariateGaussian_prod_map_affine μ_curr (0 : EuclideanSpace ℝ (Fin d))
    hCurr.posSemidef Matrix.PosSemidef.one A B b
  have hmap : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b + A.toEuclideanLin p.1 + B.toEuclideanLin p.2) =
      fun p ↦ populationUpdateMapIsotropic β μ_curr μ_next Sig_curr Sig_next p.1 p.2 :=
    funext fun p ↦ (hfn p.1 p.2).symm
  rwa [hmap, hmean, hcov] at h

/-- If $X \sim \mathcal{N}(\mu_i, \Sigma_i)$ and $W \sim \mathcal{N}(0, I)$ are independent
random vectors on a finite measure space, then the covariance-scaled stochastic population update
`populationUpdateMap β μ_curr μ_next Sig_curr Sig_next (X ω) (W ω)` has law
$\mathcal{N}(\mu_{i+1}, \Sigma_{i+1})$ for $0 \le \beta \le 1/2$. -/
theorem hasLaw_populationUpdateMap {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2)
    {μ_curr μ_next : EuclideanSpace ℝ (Fin d)}
    {Sig_curr Sig_next : Matrix (Fin d) (Fin d) ℝ}
    (hCurr : Sig_curr.PosDef) (hNext : Sig_next.PosSemidef)
    {X W : Ω → EuclideanSpace ℝ (Fin d)}
    (hXW : IndepFun X W P)
    (hX : HasLaw X (multivariateGaussian μ_curr Sig_curr) P)
    (hW : HasLaw W (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P) :
    HasLaw (fun ω ↦ populationUpdateMap β μ_curr μ_next Sig_curr Sig_next (X ω) (W ω))
      (multivariateGaussian μ_next Sig_next) P := by
  obtain ⟨A, B, b, hfn, hmean, hcov⟩ :=
    populationUpdateMap_affine_params hβ0 hβ1 μ_curr μ_next hCurr hNext
  have h := hXW.hasLaw_affine_add_multivariateGaussian
    hCurr.posSemidef Matrix.PosSemidef.one hX hW A B b
  have hrv : (fun ω ↦ b + A.toEuclideanLin (X ω) + B.toEuclideanLin (W ω)) =
      fun ω ↦ populationUpdateMap β μ_curr μ_next Sig_curr Sig_next (X ω) (W ω) :=
    funext fun ω ↦ (hfn (X ω) (W ω)).symm
  rwa [hrv, hmean, hcov] at h

/-- If $X \sim \mathcal{N}(\mu_i, \Sigma_i)$ and $W \sim \mathcal{N}(0, I)$ are independent
random vectors on a finite measure space, then the unscaled isotropic population update
`populationUpdateMapIsotropic β μ_curr μ_next Sig_curr Sig_next (X ω) (W ω)` has law
$\mathcal{N}(\mu_{i+1}, (1 - 2\beta)\Sigma_{i+1} + 2\beta I)$ for $0 \le \beta \le 1/2$. -/
theorem hasLaw_populationUpdateMapIsotropic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2)
    {μ_curr μ_next : EuclideanSpace ℝ (Fin d)}
    {Sig_curr Sig_next : Matrix (Fin d) (Fin d) ℝ}
    (hCurr : Sig_curr.PosDef) (hNext : Sig_next.PosSemidef)
    {X W : Ω → EuclideanSpace ℝ (Fin d)}
    (hXW : IndepFun X W P)
    (hX : HasLaw X (multivariateGaussian μ_curr Sig_curr) P)
    (hW : HasLaw W (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P) :
    HasLaw (fun ω ↦ populationUpdateMapIsotropic β μ_curr μ_next Sig_curr Sig_next (X ω) (W ω))
      (multivariateGaussian μ_next
        ((1 - 2 * β) • Sig_next + (2 * β) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  obtain ⟨A, B, b, hfn, hmean, hcov⟩ :=
    populationUpdateMapIsotropic_affine_params hβ0 hβ1 μ_curr μ_next hCurr hNext
  have h := hXW.hasLaw_affine_add_multivariateGaussian
    hCurr.posSemidef Matrix.PosSemidef.one hX hW A B b
  have hrv : (fun ω ↦ b + A.toEuclideanLin (X ω) + B.toEuclideanLin (W ω)) =
      fun ω ↦ populationUpdateMapIsotropic β μ_curr μ_next Sig_curr Sig_next (X ω) (W ω) :=
    funext fun ω ↦ (hfn (X ω) (W ω)).symm
  rwa [hrv, hmean, hcov] at h

end Papers.arxiv_2509_25980
