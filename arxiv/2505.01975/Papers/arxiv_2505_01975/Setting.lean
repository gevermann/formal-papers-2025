module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asmaa Eldesoukey, Mahmoud Abdelgalil,
   Tryphon T. Georgiou, "Collective steering: Tracer-informed dynamics", arXiv:2505.01975,
   https://arxiv.org/abs/2505.01975. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2505_01975.StateTransition
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Problem Setting, Gaussian Linear Flows, and Terminal Constraint Geometry

This module formalizes Section II ("Problem setting") of Eldesoukey, Abdelgalil, and Georgiou,
*Collective steering: Tracer-informed dynamics* (`arXiv:2505.01975`), together with the terminal
constraint-manifold tangent/normal geometry used across Sections III and IV. All results are
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2505.01975».linearFeedbackField`, `Papers.«arxiv-2505.01975».linearFlow`,
  `Papers.«arxiv-2505.01975».map_toEuclideanCLM_multivariateGaussian_zero`,
  `Papers.«arxiv-2505.01975».eq_mul_inv_of_tracer_constraint_sq`,
  `Papers.«arxiv-2505.01975».not_eq_inv_mul_of_tracer_constraint_sq_witness`,
  `Papers.«arxiv-2505.01975».expectedKineticEnergy`, `Papers.«arxiv-2505.01975».kineticEnergyCost`,
  `Papers.«arxiv-2505.01975».expectedKineticEnergy_eq_kineticEnergyCost`,
  `Papers.«arxiv-2505.01975».spatialJacobianMatrix`,
  `Papers.«arxiv-2505.01975».expectedAttentionCost`, `Papers.«arxiv-2505.01975».attentionCost`,
  `Papers.«arxiv-2505.01975».expectedAttentionCost_eq_attentionCost`:
  Gaussian measure pushforward under linear flows, tracer determination in the square limiting
  case $m = n$, and exact equivalence between the stochastic expectation forms and trace-integral
  forms of the kinetic energy and weighted attention costs.
* `Papers.«arxiv-2505.01975».terminalSurface`,
  `Papers.«arxiv-2505.01975».terminalTangentSubmodule`,
  `Papers.«arxiv-2505.01975».tangentConeAt_terminalSurface_eq`,
  `Papers.«arxiv-2505.01975».IsTerminalNormal`,
  `Papers.«arxiv-2505.01975».isTerminalNormal_iff_exists_symm_add_tracer`:
  the terminal constraint submanifold $\mathcal{S} \subseteq \mathrm{GL}(n)$, exact equality of its
  Bouligand and full tangent cones with the linearized tangent subspace via a Cayley curve, and
  Lagrange-multiplier characterization of its Frobenius normal space.

## Source correspondence

* Section II (`\label{sec:setting}`, lines 157–230 of `main.tex`):
  * Linear feedback dynamics and state-transition flow (`\eqref{eq:lineardyn}`,
    `\eqref{eq:linearflow}`, `\eqref{eq:state-transition}`): `linearFeedbackField`, `linearFlow`.
  * Pushforward law $X_t \sim \mathcal{N}_n(0, \Phi_t \Sigma_0 \Phi_t^\top)$ (line 177):
    `map_toEuclideanCLM_multivariateGaussian`, `map_toEuclideanCLM_multivariateGaussian_zero`.
  * Limiting square tracer determination $m = n$ (`\eqref{eq:Yt-constraint}`, line 203):
    `eq_mul_inv_of_tracer_constraint_sq`, `not_eq_inv_mul_of_tracer_constraint_sq_witness`.
  * Expected kinetic energy and trace cost (`\eqref{eq:cost-kinetic-energy-X}`,
    `\eqref{eq:cost-kinetic-energy-Phi}`, line 211): `integral_outerProd_multivariateGaussian_zero`,
    `expectedKineticEnergy`, `kineticEnergyCost`, `expectedKineticEnergy_eq_kineticEnergyCost`.
  * Weighted attention cost (`\eqref{eq:attention-cost-X}`, `\eqref{eq:attention-cost-Phi}`):
    `spatialJacobianMatrix`, `expectedAttentionCost`, `attentionCost`,
    `expectedAttentionCost_eq_attentionCost`.
* Sections III.A–III.B (`\eqref{eq:surfnecc}`, `\eqref{eq:surfnecc2}`, line 388):
  `terminalSurface`, `terminalTangentSubmodule`, `posTangentConeAt_terminalSurface_eq`,
  `tangentConeAt_terminalSurface_eq`, `IsTerminalNormal`,
  `isTerminalNormal_iff_exists_symm_add_tracer`.

## Formalization notes

* In Section II (`main.tex`, line 203 of `arXiv:2505.01975`), the motivating remark on the
  limiting square case $m = n$ writes $\Phi_t = Y_t^{-1} Y_0$ when solving the tracer constraint
  `\eqref{eq:Yt-constraint}` ($Y_t = \Phi_t Y_0$) for $\Phi_t$; right-multiplying
  $Y_t = \Phi_t Y_0$ by $Y_0^{-1}$ gives $\Phi_t = Y_t Y_0^{-1}$ instead. See
  `Papers.«arxiv-2505.01975».eq_mul_inv_of_tracer_constraint_sq` for the sharp identity and
  `Papers.«arxiv-2505.01975».not_eq_inv_mul_of_tracer_constraint_sq_witness` for a two-dimensional
  counterexample to $\Phi_1 = Y_1^{-1} Y_0$.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius MatrixOrder NNReal
  Papers.arxiv_2505_01975.Frobenius RealInnerProductSpace Topology

namespace Papers.arxiv_2505_01975

/-! ### Gaussian Measure Pushforward and Control Cost Functionals -/

section GaussianAndCosts

/-- The linear feedback vector field $u_t(x) = K_t x$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def linearFeedbackField {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (K t) x

/-- Definitional unfolding of `linearFeedbackField`. -/
theorem linearFeedbackField_def {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    linearFeedbackField K t x = Matrix.toEuclideanCLM (𝕜 := ℝ) (K t) x := rfl

@[simp, grind =]
theorem linearFeedbackField_apply {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    linearFeedbackField K t x = Matrix.toEuclideanCLM (𝕜 := ℝ) (K t) x := rfl

/-- The linear state-transition flow $X_t = \Phi_t x_0$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def linearFlow {n : ℕ} (Φ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (Φ t) x₀

/-- Definitional unfolding of `linearFlow`. -/
theorem linearFlow_def {n : ℕ} (Φ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    linearFlow Φ x₀ t = Matrix.toEuclideanCLM (𝕜 := ℝ) (Φ t) x₀ := rfl

@[simp, grind =]
theorem linearFlow_apply {n : ℕ} (Φ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    linearFlow Φ x₀ t = Matrix.toEuclideanCLM (𝕜 := ℝ) (Φ t) x₀ := rfl

/-- Along any state-transition pair `(K, Φ)`, every particle trajectory `t ↦ linearFlow Φ x₀ t`
starts at `x₀` and satisfies
`HasDerivWithinAt (linearFlow Φ x₀) (linearFeedbackField K t (linearFlow Φ x₀ t))`
at every differentiability point of `Φ` on `[0, 1]`. -/
theorem IsStateTransitionPair.hasDerivWithinAt_linearFlow {n : ℕ}
    {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hPair : IsStateTransitionPair K Φ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    linearFlow Φ x₀ 0 = x₀ ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        DifferentiableWithinAt ℝ Φ (Icc (0 : ℝ) 1) t →
          HasDerivWithinAt (linearFlow Φ x₀) (linearFeedbackField K t (linearFlow Φ x₀ t))
            (Icc (0 : ℝ) 1) t := by
  refine ⟨by simp [linearFlow, hPair.initial], fun t ht hd ↦ ?_⟩
  let evalLM : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun A ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A x₀
      map_add' := fun A B ↦ by simp
      map_smul' := fun c A ↦ by simp }
  let evalCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.mkContinuous evalLM (‖x₀‖) fun A ↦ by
      change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x₀‖ ≤ ‖x₀‖ * ‖A‖
      rw [mul_comm]
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x₀))).mp ?_
      rw [EuclideanSpace.norm_sq_eq, mul_pow,
        show ‖A‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 by
          rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_def]
          simp [Real.norm_eq_abs, pow_two],
        EuclideanSpace.norm_sq_eq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcoord : (Matrix.toEuclideanCLM (𝕜 := ℝ) A x₀) i = ∑ j : Fin n, A i j * x₀ j :=
        Matrix.toEuclideanCLM_apply_apply A x₀ i
      rw [hcoord, Real.norm_eq_abs, sq_abs]
      simpa only [Real.norm_eq_abs, sq_abs] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x₀ j)
  have hcomp := evalCLM.hasFDerivAt.comp_hasDerivWithinAt t (hPair.hasDerivWithinAt ht hd)
  refine hcomp.congr_deriv ?_
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (K t * Φ t) x₀ =
    Matrix.toEuclideanCLM (𝕜 := ℝ) (K t) (Matrix.toEuclideanCLM (𝕜 := ℝ) (Φ t) x₀)
  rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

/-- **Gaussian invariance under linear flows**: pushing forward $\mathcal{N}_n(\mu, S_0)$
along `Matrix.toEuclideanCLM Φ` yields $\mathcal{N}_n(\Phi \mu, \Phi S_0 \Phi^\top)$ for any
positive-semidefinite covariance $S_0$. -/
theorem map_toEuclideanCLM_multivariateGaussian {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef) (Φ : Matrix (Fin n) (Fin n) ℝ) :
    (multivariateGaussian μ S₀).map (Matrix.toEuclideanCLM (𝕜 := ℝ) Φ) =
      multivariateGaussian (Matrix.toEuclideanCLM (𝕜 := ℝ) Φ μ) (Φ * S₀ * Φᵀ) := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) Φ
  have hΦS : (Φ * S₀ * Φᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS₀.mul_mul_conjTranspose_same Φ
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [L.integral_id_map IsGaussian.integrable_id, integral_id_multivariateGaussian]
  · ext x y
    rw [covarianceBilin_map IsGaussian.memLp_two_id L x y,
      covarianceBilin_multivariateGaussian hS₀, covarianceBilin_multivariateGaussian hΦS]
    have hadj : L.adjoint = Matrix.toEuclideanCLM (𝕜 := ℝ) Φᵀ := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hadj]
    simp only [Matrix.ofLp_toEuclideanCLM]
    calc (Φᵀ *ᵥ x.ofLp) ⬝ᵥ (S₀ *ᵥ (Φᵀ *ᵥ y.ofLp))
      _ = Matrix.vecMul x.ofLp Φ ⬝ᵥ (S₀ *ᵥ (Φᵀ *ᵥ y.ofLp)) := by rw [Matrix.mulVec_transpose]
      _ = x.ofLp ⬝ᵥ (Φ *ᵥ (S₀ *ᵥ (Φᵀ *ᵥ y.ofLp))) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = x.ofLp ⬝ᵥ ((Φ * S₀ * Φᵀ) *ᵥ y.ofLp) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Centred Gaussian pushforward law: if $X_0 \sim \mathcal{N}_n(0, S_0)$ with
$S_0$ positive semidefinite, then $\Phi X_0 \sim \mathcal{N}_n(0, \Phi S_0 \Phi^\top)$. -/
theorem map_toEuclideanCLM_multivariateGaussian_zero {n : ℕ}
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef) (Φ : Matrix (Fin n) (Fin n) ℝ) :
    (multivariateGaussian 0 S₀).map (Matrix.toEuclideanCLM (𝕜 := ℝ) Φ) =
      multivariateGaussian 0 (Φ * S₀ * Φᵀ) := by
  simpa using map_toEuclideanCLM_multivariateGaussian 0 hS₀ Φ

/-- Second-moment identity $\mathbb{E}[X_0 X_0^\top] = S_0$ for
$X_0 \sim \mathcal{N}_n(0, S_0)$ with $S_0$ positive semidefinite. -/
theorem integral_outerProd_multivariateGaussian_zero {n : ℕ}
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef) :
    (fun i j ↦ ∫ x₀ : EuclideanSpace ℝ (Fin n), x₀ i * x₀ j ∂multivariateGaussian 0 S₀) = S₀ := by
  ext i j
  have hcov := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin n))) hS₀ i j
  have hmean_i : ∫ x₀ : EuclideanSpace ℝ (Fin n), x₀ i ∂multivariateGaussian 0 S₀ = 0 := by
    simp [TauCeti.Probability.integral_eval_multivariateGaussian 0 S₀ i]
  have hmean_j : ∫ x₀ : EuclideanSpace ℝ (Fin n), x₀ j ∂multivariateGaussian 0 S₀ = 0 := by
    simp [TauCeti.Probability.integral_eval_multivariateGaussian 0 S₀ j]
  rw [ProbabilityTheory.covariance, hmean_i, hmean_j] at hcov
  simpa only [sub_zero] using hcov

/-- Quadratic expectation identity $\mathbb{E}[\|A X_0\|^2] = \mathrm{tr}(A S_0 A^\top)$ for
$X_0 \sim \mathcal{N}_n(0, S_0)$ with $S_0$ positive semidefinite. -/
theorem integral_norm_sq_toEuclideanCLM_multivariateGaussian_zero {n : ℕ}
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef) (A : Matrix (Fin n) (Fin n) ℝ) :
    (∫ x₀ : EuclideanSpace ℝ (Fin n),
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x₀‖ ^ 2 ∂multivariateGaussian 0 S₀) =
        (A * S₀ * Aᵀ).trace := by
  have htr := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
    (multivariateGaussian 0 S₀) IsGaussian.memLp_two_id (Aᵀ * A)
  rw [integral_id_multivariateGaussian, TauCeti.Probability.covMatrix_multivariateGaussian 0 hS₀]
    at htr
  have hpt : ∀ x₀ : EuclideanSpace ℝ (Fin n),
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x₀‖ ^ 2 = ⟪(Aᵀ * A).toEuclideanLin x₀, x₀⟫_ℝ := by
    intro x₀
    rw [← real_inner_self_eq_norm_sq]
    have h1 : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A x₀, Matrix.toEuclideanCLM (𝕜 := ℝ) A x₀⟫_ℝ =
        ⟪x₀, Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * A) x₀⟫_ℝ := by
      have hadj : (Matrix.toEuclideanCLM (𝕜 := ℝ) A).adjoint =
          Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ := by
        rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [← ContinuousLinearMap.adjoint_inner_right, hadj, ← ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.mul_def, ← map_mul]
    rw [h1, real_inner_comm, Matrix.toEuclideanCLM_apply]
  calc (∫ x₀, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x₀‖ ^ 2 ∂multivariateGaussian 0 S₀)
    _ = ∫ x₀, ⟪(Aᵀ * A).toEuclideanLin (x₀ - 0), x₀ - 0⟫_ℝ ∂multivariateGaussian 0 S₀ := by
        refine integral_congr_ae (Eventually.of_forall fun x₀ ↦ ?_)
        simpa only [sub_zero] using hpt x₀
    _ = (Aᵀ * A * S₀).trace := htr
    _ = (A * S₀ * Aᵀ).trace := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm]

/-- Stochastic expectation form of the kinetic energy control cost:
$\frac{1}{2} \int_0^1 \mathbb{E}[\|u_t(X_t)\|^2]\,\mathrm{d}t$ with $u_t(x) = K_t x$,
$X_t = \Phi_t X_0$, and $X_0 \sim \mathcal{N}_n(0, S_0)$. -/
noncomputable def expectedKineticEnergy {n : ℕ} (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
    ∫ x₀ : EuclideanSpace ℝ (Fin n),
      ‖linearFeedbackField K t (linearFlow Φ x₀ t)‖ ^ 2 ∂multivariateGaussian 0 S₀

/-- Definitional unfolding of `expectedKineticEnergy`. -/
theorem expectedKineticEnergy_def {n : ℕ} (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    expectedKineticEnergy S₀ K Φ =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
        ∫ x₀ : EuclideanSpace ℝ (Fin n),
          ‖linearFeedbackField K t (linearFlow Φ x₀ t)‖ ^ 2 ∂multivariateGaussian 0 S₀ := rfl

/-- Matrix-trace form of the kinetic energy control cost:
$J_{\mathrm{KE}} =
  \frac{1}{2} \int_0^1 \mathrm{tr}(K_t \Phi_t S_0 \Phi_t^\top K_t^\top)\,\mathrm{d}t$. -/
noncomputable def kineticEnergyCost {n : ℕ} (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (K t * Φ t * S₀ * (Φ t)ᵀ * (K t)ᵀ).trace

/-- Definitional unfolding of `kineticEnergyCost`. -/
theorem kineticEnergyCost_def {n : ℕ} (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    kineticEnergyCost S₀ K Φ =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (K t * Φ t * S₀ * (Φ t)ᵀ * (K t)ᵀ).trace := rfl

/-- Exact equivalence between the stochastic expectation form and matrix-trace form of the kinetic
energy cost for any positive-semidefinite initial covariance $S_0$. -/
theorem expectedKineticEnergy_eq_kineticEnergyCost {n : ℕ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀.PosSemidef) (K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    expectedKineticEnergy S₀ K Φ = kineticEnergyCost S₀ K Φ := by
  rw [expectedKineticEnergy_def, kineticEnergyCost_def]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hmul : ∀ x₀, linearFeedbackField K t (linearFlow Φ x₀ t) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (K t * Φ t) x₀ := by
    intro x₀
    simp only [linearFeedbackField_apply, linearFlow_apply, map_mul,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  simp_rw [hmul, integral_norm_sq_toEuclideanCLM_multivariateGaussian_zero hS₀ (K t * Φ t),
    Matrix.transpose_mul, Matrix.mul_assoc]

/-- Spatial Jacobian matrix of a vector field on `EuclideanSpace ℝ (Fin n)` at `x`, represented in
the standard orthonormal basis via `(Matrix.toEuclideanCLM).symm (fderiv ℝ v x)`. -/
noncomputable def spatialJacobianMatrix {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (fderiv ℝ v x)

/-- Definitional unfolding of `spatialJacobianMatrix`. -/
theorem spatialJacobianMatrix_def {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    spatialJacobianMatrix v x =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (fderiv ℝ v x) := rfl

/-- For the linear feedback control law $u_t(x) = K_t x$, its spatial Jacobian matrix at every
state `x` equals $K_t$. -/
@[simp, grind =]
theorem spatialJacobianMatrix_linearFeedbackField {n : ℕ}
    (K : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spatialJacobianMatrix (linearFeedbackField K t) x = K t := by
  have hfn : linearFeedbackField K t = ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) (K t)) := rfl
  rw [spatialJacobianMatrix, hfn, ContinuousLinearMap.fderiv]
  exact StarAlgEquiv.symm_apply_apply _ _

/-- Stochastic expectation form of Brockett's weighted spatial attention functional:
$J_{\mathrm{A}} = \frac{1}{2} \int_0^1 \mathbb{E}[\|\nabla u_t(X_t)\|^2]\,\mathrm{d}t$. -/
noncomputable def expectedAttentionCost {n : ℕ} (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
    ∫ x₀ : EuclideanSpace ℝ (Fin n),
      ‖spatialJacobianMatrix (linearFeedbackField K t) (linearFlow Φ x₀ t)‖ ^ 2
        ∂multivariateGaussian 0 S₀

/-- Definitional unfolding of `expectedAttentionCost`. -/
theorem expectedAttentionCost_def {n : ℕ} (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    expectedAttentionCost S₀ K Φ =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
        ∫ x₀ : EuclideanSpace ℝ (Fin n),
          ‖spatialJacobianMatrix (linearFeedbackField K t) (linearFlow Φ x₀ t)‖ ^ 2
            ∂multivariateGaussian 0 S₀ := rfl

/-- Matrix-trace form of Brockett's weighted spatial attention functional:
$J_{\mathrm{A}} = \frac{1}{2} \int_0^1 \mathrm{tr}(K_t K_t^\top)\,\mathrm{d}t$. -/
noncomputable def attentionCost {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (K t * (K t)ᵀ).trace

/-- Definitional unfolding of `attentionCost`. -/
theorem attentionCost_def {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    attentionCost K = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (K t * (K t)ᵀ).trace := rfl

/-- Exact equivalence between the stochastic expectation form and matrix-trace form of the
attention cost: for linear feedback $u_t(x) = K_t x$, $J_{\mathrm{A}}$ depends only on $K_t$ and
equals $\frac{1}{2} \int_0^1 \mathrm{tr}(K_t K_t^\top)\,\mathrm{d}t$. -/
theorem expectedAttentionCost_eq_attentionCost {n : ℕ} (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    expectedAttentionCost S₀ K Φ = attentionCost K := by
  simp [expectedAttentionCost_def, attentionCost_def, frobenius_norm_sq_eq_trace_mul_transpose]

/-- Finiteness (interval integrability) of the kinetic energy integrand for any square-integrable
gain `K` and continuous `Φ` on `[0, 1]`. -/
theorem intervalIntegrable_kineticEnergy_integrand {n : ℕ} (S₀ : Matrix (Fin n) (Fin n) ℝ)
    {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hK : IsSquareIntegrableOn K)
    (hΦ : ContinuousOn Φ (Icc (0 : ℝ) 1)) :
    IntervalIntegrable (fun t ↦ (K t * Φ t * S₀ * (Φ t)ᵀ * (K t)ᵀ).trace) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  let traceLM : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := Matrix.trace
      map_add' := fun A B ↦ Matrix.trace_add A B
      map_smul' := fun c A ↦ Matrix.trace_smul c A }
  let traceCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous traceLM (Fintype.card (Fin n) : ℝ) fun A ↦ by
      simp only [traceLM, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag_apply]
      calc ‖∑ i : Fin n, A i i‖
        _ ≤ ∑ i : Fin n, ‖A i i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, ‖A‖ := Finset.sum_le_sum fun i _ ↦
            Matrix.norm_apply_le_frobenius_norm A i i
        _ = (Fintype.card (Fin n) : ℝ) * ‖A‖ := by simp
  have hC : ContinuousOn (fun t ↦ Φ t * S₀ * (Φ t)ᵀ) (Icc (0 : ℝ) 1) :=
    continuousOn_matrix_mul (continuousOn_matrix_mul hΦ continuousOn_const)
      ((matrixTransposeCLM (p := Fin n) (q := Fin n)).continuous.comp_continuousOn hΦ)
  have hKC : IsSquareIntegrableOn (fun t ↦ K t * (Φ t * S₀ * (Φ t)ᵀ)) :=
    hK.mul_continuousOn hC
  have hprod : IntegrableOn (fun t ↦ (K t * (Φ t * S₀ * (Φ t)ᵀ)) * (K t)ᵀ) (Icc (0 : ℝ) 1) := by
    have hnorm : IntegrableOn (fun t ↦ ‖K t * (Φ t * S₀ * (Φ t)ᵀ)‖ * ‖(K t)ᵀ‖) (Icc (0 : ℝ) 1) :=
      MemLp.integrable_mul hKC.norm hK.transpose.norm
    have hcont :=
      (isBoundedBilinearMap_matrix_mul (p := Fin n) (q := Fin n) (r := Fin n)).continuous
    refine hnorm.mono'
      (hcont.comp_aestronglyMeasurable₂ hKC.aestronglyMeasurable hK.transpose.aestronglyMeasurable)
      ?_
    exact Eventually.of_forall fun t ↦ Matrix.frobenius_norm_mul _ _
  have htr : IntegrableOn (fun t ↦ traceCLM ((K t * (Φ t * S₀ * (Φ t)ᵀ)) * (K t)ᵀ))
      (Icc (0 : ℝ) 1) := traceCLM.integrable_comp hprod
  exact htr.congr_fun (fun t _ ↦ by
    change traceLM ((K t * (Φ t * S₀ * (Φ t)ᵀ)) * (K t)ᵀ) =
      (K t * Φ t * S₀ * (Φ t)ᵀ * (K t)ᵀ).trace
    simp [traceLM, Matrix.mul_assoc]) measurableSet_Icc

/-- In the square limiting case $m = n$, when the initial tracer matrix $Y_0$ is invertible,
the tracer displacement constraint $Y_t = \Phi_t Y_0$ uniquely determines the state-transition
matrix as $\Phi_t = Y_t Y_0^{-1}$. -/
theorem eq_mul_inv_of_tracer_constraint_sq {n : ℕ}
    {Y₀ Y_t Φ_t : Matrix (Fin n) (Fin n) ℝ} (hY : Y_t = Φ_t * Y₀) (hY₀ : IsUnit Y₀) :
    Φ_t = Y_t * Y₀⁻¹ := by
  have hdet : IsUnit Y₀.det := (Matrix.isUnit_iff_isUnit_det Y₀).mp hY₀
  rw [hY, Matrix.mul_assoc, Matrix.mul_nonsing_inv Y₀ hdet, mul_one]

/-- Concrete two-dimensional state-transition and tracer witness showing that under all standing
regularity and invertibility hypotheses ($S_0 \in \mathrm{Sym}^+(2)$, $Y \in C^1([0, 1])$,
$Y_t \in \mathrm{GL}(2)$, $K \in L^2([0, 1])$, $\dot{\Phi}_t = K_t \Phi_t$ with $\Phi_0 = I$, and
$Y_t = \Phi_t Y_0$ on $[0, 1]$), the terminal state-transition matrix $\Phi_1$ need not equal
$Y_1^{-1} Y_0$. -/
theorem not_eq_inv_mul_of_tracer_constraint_sq_witness :
    ∃ (S₀ : Matrix (Fin 2) (Fin 2) ℝ) (K Φ Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      S₀ ∈ symPosDefSet 2 ∧ IsC1Curve Y ∧ (∀ t ∈ Icc (0 : ℝ) 1, IsUnit (Y t)) ∧
      IsSquareIntegrableOn K ∧ IsStateTransitionPair K Φ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Y t = Φ t * Y 0) ∧ Φ 1 ≠ (Y 1)⁻¹ * Y 0 := by
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ (1 + t)⁻¹ • 1
  let Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ (1 + t) • 1
  have hS₀ : S₀ ∈ symPosDefSet 2 := by
    rw [mem_symPosDefSet_iff_isSymm_and_dotProduct_pos]
    refine ⟨Matrix.isSymm_one, fun x hx ↦ ?_⟩
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h
      exact hx (funext (Fin.forall_fin_two.mpr h))
    simp only [S₀, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]
    rcases hne with h0 | h1
    · have hp : 0 < x 0 * x 0 := mul_self_pos.mpr h0
      nlinarith [mul_self_nonneg (x 1)]
    · have hp : 0 < x 1 * x 1 := mul_self_pos.mpr h1
      nlinarith [mul_self_nonneg (x 0)]
  have hΦ_c1 : IsC1Curve Φ :=
    ((contDiff_const.add contDiff_id).smul contDiff_const).contDiffOn
  have hΦ_unit : ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (Φ t) := by
    intro t ht
    have hpos : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    refine ⟨⟨Φ t, K t, ?_, ?_⟩, rfl⟩
    · dsimp only [Φ, K]
      rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, mul_inv_cancel₀ hpos, one_smul]
    · dsimp only [Φ, K]
      rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, inv_mul_cancel₀ hpos, one_smul]
  have hK_sq : IsSquareIntegrableOn K := by
    refine isSquareIntegrableOn_of_continuousOn ?_
    exact ((continuousOn_const.add continuousOn_id).inv₀
      (fun t ht ↦ by dsimp; linarith [ht.1])).smul continuousOn_const
  have hPair : IsStateTransitionPair K Φ := by
    refine ⟨hΦ_c1.absolutelyContinuousOnInterval, by simp [Φ], hΦ_unit, fun t ht ↦ imp_intro ?_⟩
    have hpos : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    have hd : HasDerivAt Φ ((0 + 1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).smul_const 1
    have hprod : K t * Φ t = (0 + 1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      dsimp only [K, Φ]
      rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, inv_mul_cancel₀ hpos, zero_add]
    rw [hprod]
    exact hd.hasDerivWithinAt
  have htr : ∀ t ∈ Icc (0 : ℝ) 1, Φ t = Φ t * Φ 0 := by
    intro t _
    simp [Φ]
  have hne : Φ 1 ≠ (Φ 1)⁻¹ * Φ 0 := by
    have hinv : (Φ 1)⁻¹ = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      refine Matrix.inv_eq_left_inv ?_
      dsimp only [Φ]
      rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul]
      have h2 : (2⁻¹ : ℝ) * (1 + 1) = 1 := by norm_num
      rw [h2, one_smul]
    have hΦ0 : Φ 0 = 1 := by
      dsimp only [Φ]
      rw [add_zero, one_smul]
    intro heq
    rw [hinv, hΦ0, mul_one] at heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    simp only [Φ, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] at h00
    norm_num at h00
  exact ⟨S₀, K, Φ, Φ, hS₀, hΦ_c1, hΦ_unit, hK_sq, hPair, htr, hne⟩

end GaussianAndCosts

/-! ### Terminal Constraint Surface $\mathcal{S}$ and Tangent/Normal Geometry -/

section TerminalSurfaceAndTransversality

/-- The terminal constraint surface
$\mathcal{S} := \{\Phi \in \mathrm{GL}(n) \mid \Phi S_0 \Phi^\top = S_1,\ \Phi Y_0 = Y_1\}$. -/
def terminalSurface {n m : ℕ} (S₀ S₁ : Matrix (Fin n) (Fin n) ℝ)
    (Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {Φ | IsUnit Φ ∧ Φ * S₀ * Φᵀ = S₁ ∧ Φ * Y₀ = Y₁}

/-- Definitional unfolding of `terminalSurface`. -/
theorem terminalSurface_def {n m : ℕ} (S₀ S₁ : Matrix (Fin n) (Fin n) ℝ)
    (Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ) :
    terminalSurface S₀ S₁ Y₀ Y₁ =
      {Φ : Matrix (Fin n) (Fin n) ℝ | IsUnit Φ ∧ Φ * S₀ * Φᵀ = S₁ ∧ Φ * Y₀ = Y₁} := rfl

@[simp, grind =]
theorem mem_terminalSurface_iff {n m : ℕ} {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ}
    {Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ} {Φ : Matrix (Fin n) (Fin n) ℝ} :
    Φ ∈ terminalSurface S₀ S₁ Y₀ Y₁ ↔ IsUnit Φ ∧ Φ * S₀ * Φᵀ = S₁ ∧ Φ * Y₀ = Y₁ := Iff.rfl

/-- If `terminalSurface S₀ S₁ Y₀ Y₁` is inhabited at `Φ₁` and `S₀` is positive definite, then `S₁`
is automatically positive definite. -/
theorem posDef_of_mem_terminalSurface {n m : ℕ} {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ}
    {Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ} {Φ₁ : Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀.PosDef) (hΦ₁ : Φ₁ ∈ terminalSurface S₀ S₁ Y₀ Y₁) : S₁.PosDef := by
  rw [← hΦ₁.2.1, Matrix.posDef_iff_dotProduct_mulVec]
  have hS₀_symm : S₀ᵀ = S₀ := (Matrix.isHermitian_iff_isSymm.mp hS₀.isHermitian).eq
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hS₀_symm, Matrix.mul_assoc]
  · have hΦ₁t_unit : IsUnit Φ₁ᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
      exact hΦ₁.1
    have hinj : Function.Injective (Φ₁ᵀ *ᵥ ·) := Matrix.mulVec_injective_iff_isUnit.mpr hΦ₁t_unit
    have hne : Φ₁ᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx (hinj (by simpa using h0))
    have hdot : star x ⬝ᵥ (Φ₁ * S₀ * Φ₁ᵀ) *ᵥ x = (Φ₁ᵀ *ᵥ x) ⬝ᵥ S₀ *ᵥ (Φ₁ᵀ *ᵥ x) := by
      simp only [star_trivial, ← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hdot]
    simpa only [star_trivial] using hS₀.dotProduct_mulVec_pos hne

/-- Linearized tangent subspace to `terminalSurface S₀ S₁ Y₀ Y₁` at `Φ₁`:
$\{V \in \mathbb{R}^{n \times n} \mid
  V S_0 \Phi_1^\top + \Phi_1 S_0 V^\top = 0 \land V Y_0 = 0\}$. -/
def terminalTangentSubmodule {n m : ℕ} (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (Y₀ : Matrix (Fin n) (Fin m) ℝ) (Φ₁ : Matrix (Fin n) (Fin n) ℝ) :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {V | V * S₀ * Φ₁ᵀ + Φ₁ * S₀ * Vᵀ = 0 ∧ V * Y₀ = 0}
  zero_mem' := by simp
  add_mem' {U V} hU hV := by
    refine ⟨?_, by rw [Matrix.add_mul, hU.2, hV.2, add_zero]⟩
    calc (U + V) * S₀ * Φ₁ᵀ + Φ₁ * S₀ * (U + V)ᵀ
      _ = (U * S₀ * Φ₁ᵀ + Φ₁ * S₀ * Uᵀ) + (V * S₀ * Φ₁ᵀ + Φ₁ * S₀ * Vᵀ) := by
          simp [Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add]; abel
      _ = 0 := by rw [hU.1, hV.1, add_zero]
  smul_mem' c {V} hV := by
    refine ⟨?_, by rw [Matrix.smul_mul, hV.2, smul_zero]⟩
    calc (c • V) * S₀ * Φ₁ᵀ + Φ₁ * S₀ * (c • V)ᵀ
      _ = c • (V * S₀ * Φ₁ᵀ + Φ₁ * S₀ * Vᵀ) := by
          simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add]
      _ = 0 := by rw [hV.1, smul_zero]

@[simp, grind =]
theorem mem_terminalTangentSubmodule_iff {n m : ℕ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    {Y₀ : Matrix (Fin n) (Fin m) ℝ} {Φ₁ V : Matrix (Fin n) (Fin n) ℝ} :
    V ∈ terminalTangentSubmodule S₀ Y₀ Φ₁ ↔
      V * S₀ * Φ₁ᵀ + Φ₁ * S₀ * Vᵀ = 0 ∧ V * Y₀ = 0 := Iff.rfl

/-- Inclusion of `tangentConeAt ℝ (terminalSurface S₀ S₁ Y₀ Y₁) Φ₁` in the linearized tangent
subspace at any `Φ₁ ∈ terminalSurface S₀ S₁ Y₀ Y₁` (requiring no definiteness on `S₀`). -/
theorem tangentConeAt_terminalSurface_subset {n m : ℕ} {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ}
    {Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ} {Φ₁ : Matrix (Fin n) (Fin n) ℝ}
    (hΦ₁ : Φ₁ ∈ terminalSurface S₀ S₁ Y₀ Y₁) :
    tangentConeAt ℝ (terminalSurface S₀ S₁ Y₀ Y₁) Φ₁ ⊆
      (terminalTangentSubmodule S₀ Y₀ Φ₁ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  intro V hV
  rcases exists_fun_of_mem_tangentConeAt hV with ⟨α, l, hl, c, d, hd₀, hds, hcd⟩
  rw [SetLike.mem_coe, mem_terminalTangentSubmodule_iff]
  have hY : Tendsto (fun k ↦ (c k • d k) * Y₀) l (𝓝 (V * Y₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun k ↦ ‖c k • d k - V‖ * ‖Y₀‖) (fun k ↦ ?_) ?_
    · rw [← Matrix.sub_mul]
      exact Matrix.frobenius_norm_mul (c k • d k - V) Y₀
    · simpa only [zero_mul] using (tendsto_iff_norm_sub_tendsto_zero.mp hcd).mul_const ‖Y₀‖
  have hY0 : ∀ᶠ k in l, (c k • d k) * Y₀ = 0 := by
    filter_upwards [hds] with k hk
    have hdY : d k * Y₀ = 0 := by
      have h1 := hk.2.2
      rw [Matrix.add_mul, hΦ₁.2.2] at h1
      exact add_eq_left.mp h1
    rw [Matrix.smul_mul, hdY, smul_zero]
  have hVY₀ : V * Y₀ = 0 :=
    tendsto_nhds_unique hY (tendsto_const_nhds.congr' (EventuallyEq.symm hY0))
  let L : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun X ↦ X * S₀ * Φ₁ᵀ + Φ₁ * S₀ * Xᵀ
  have hL_lim : Tendsto (fun k ↦ L (c k • d k)) l (𝓝 (L V)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun k ↦ ‖c k • d k - V‖ * ‖S₀ * Φ₁ᵀ‖ + ‖Φ₁ * S₀‖ * ‖c k • d k - V‖)
      (fun k ↦ ?_) ?_
    · have hsub : L (c k • d k) - L V =
          (c k • d k - V) * (S₀ * Φ₁ᵀ) + (Φ₁ * S₀) * (c k • d k - V)ᵀ := by
        simp only [L, Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub, Matrix.mul_assoc]
        abel
      rw [hsub]
      refine (norm_add_le _ _).trans (add_le_add (Matrix.frobenius_norm_mul _ _) ?_)
      simpa only [Matrix.frobenius_norm_transpose] using
        Matrix.frobenius_norm_mul (Φ₁ * S₀) (c k • d k - V)ᵀ
    · have hn := tendsto_iff_norm_sub_tendsto_zero.mp hcd
      simpa using (hn.mul_const ‖S₀ * Φ₁ᵀ‖).add (hn.const_mul ‖Φ₁ * S₀‖)
  have hquad_lim : Tendsto (fun k ↦ -((c k • d k) * S₀ * (d k)ᵀ)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun k ↦ ‖c k • d k‖ * ‖S₀‖ * ‖d k‖) (fun k ↦ ?_) ?_
    · rw [norm_neg]
      calc ‖(c k • d k) * S₀ * (d k)ᵀ‖
        _ ≤ ‖(c k • d k) * S₀‖ * ‖(d k)ᵀ‖ := Matrix.frobenius_norm_mul _ _
        _ = ‖(c k • d k) * S₀‖ * ‖d k‖ := by rw [Matrix.frobenius_norm_transpose]
        _ ≤ ‖c k • d k‖ * ‖S₀‖ * ‖d k‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
    · have hd_norm : Tendsto (fun k ↦ ‖d k‖) l (𝓝 0) := by
        simpa only [norm_zero] using hd₀.norm
      simpa only [mul_zero] using (hcd.norm.mul_const ‖S₀‖).mul hd_norm
  have hL_eq : (fun k ↦ L (c k • d k)) =ᶠ[l] fun k ↦ -((c k • d k) * S₀ * (d k)ᵀ) := by
    filter_upwards [hds] with k hk
    have hexp : d k * S₀ * Φ₁ᵀ + Φ₁ * S₀ * (d k)ᵀ + d k * S₀ * (d k)ᵀ = 0 := by
      have h1 := hk.2.1
      rw [Matrix.transpose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        hΦ₁.2.1] at h1
      have h2 : S₁ + (d k * S₀ * Φ₁ᵀ + Φ₁ * S₀ * (d k)ᵀ + d k * S₀ * (d k)ᵀ) = S₁ := by
        calc S₁ + (d k * S₀ * Φ₁ᵀ + Φ₁ * S₀ * (d k)ᵀ + d k * S₀ * (d k)ᵀ)
          _ = S₁ + Φ₁ * S₀ * (d k)ᵀ + (d k * S₀ * Φ₁ᵀ + d k * S₀ * (d k)ᵀ) := by abel
          _ = S₁ := h1
      exact add_eq_left.mp h2
    have hsm := congrArg (c k • ·) (eq_neg_of_add_eq_zero_left hexp)
    simpa only [L, smul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, smul_neg]
      using hsm
  exact ⟨tendsto_nhds_unique hL_lim (hquad_lim.congr' hL_eq.symm), hVY₀⟩

private lemma dotProduct_mulVec_eq_zero_of_skew {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Aᵀ = -A) (x : Fin n → ℝ) : x ⬝ᵥ A *ᵥ x = 0 := by
  have h1 : x ⬝ᵥ A *ᵥ x = -(x ⬝ᵥ A *ᵥ x) := by
    calc x ⬝ᵥ A *ᵥ x
      _ = Matrix.vecMul x A ⬝ᵥ x := Matrix.dotProduct_mulVec x A x
      _ = (Aᵀ *ᵥ x) ⬝ᵥ x := by rw [Matrix.mulVec_transpose]
      _ = (-A *ᵥ x) ⬝ᵥ x := by rw [hA]
      _ = -(A *ᵥ x ⬝ᵥ x) := by rw [Matrix.neg_mulVec, neg_dotProduct]
      _ = -(x ⬝ᵥ A *ᵥ x) := by rw [dotProduct_comm]
  linarith

private lemma isUnit_one_sub_smul_of_skew {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Aᵀ = -A) (c : ℝ) : IsUnit ((1 : Matrix (Fin n) (Fin n) ℝ) - c • A) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hsub : ((1 : Matrix (Fin n) (Fin n) ℝ) - c • A) *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hdot : (x - y) ⬝ᵥ (((1 : Matrix (Fin n) (Fin n) ℝ) - c • A) *ᵥ (x - y)) = 0 := by
    rw [hsub, dotProduct_zero]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_mulVec_eq_zero_of_skew hA (x - y), smul_zero, sub_zero,
    dotProduct_self_eq_zero] at hdot
  exact sub_eq_zero.mp hdot

/-- **Exact Bouligand tangent cone of the terminal constraint surface $\mathcal{S}$**:
for $S_0 \in \mathrm{Sym}^+(n)$ and $\Phi_1 \in \mathcal{S}$, `posTangentConeAt` at $\Phi_1$
equals the linearized tangent subspace `terminalTangentSubmodule S₀ Y₀ Φ₁` (proved by constructing
an explicit smooth Cayley curve on $\mathcal{S}$). -/
theorem posTangentConeAt_terminalSurface_eq {n m : ℕ} {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ}
    {Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ} {Φ₁ : Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀.PosDef) (hΦ₁ : Φ₁ ∈ terminalSurface S₀ S₁ Y₀ Y₁) :
    posTangentConeAt (terminalSurface S₀ S₁ Y₀ Y₁) Φ₁ =
      (terminalTangentSubmodule S₀ Y₀ Φ₁ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  refine Subset.antisymm ?_ fun V hV ↦ ?_
  · intro V hV
    rcases exists_fun_of_mem_tangentConeAt hV with ⟨α, l, hl, c, d, hd₀, hds, hcd⟩
    refine tangentConeAt_terminalSurface_subset hΦ₁
      (mem_tangentConeAt_of_seq l (fun k ↦ (c k : ℝ)) d hd₀ hds ?_)
    exact hcd
  · rw [SetLike.mem_coe, mem_terminalTangentSubmodule_iff] at hV
    obtain ⟨C_gl, hC_gl⟩ := Matrix.PosDef.exists_generalLinearGroup_mul_transpose_eq hS₀
    set C : Matrix (Fin n) (Fin n) ℝ := (C_gl : Matrix (Fin n) (Fin n) ℝ)
    have hC_sq : C * Cᵀ = S₀ := hC_gl
    have hC_unit : IsUnit C := C_gl.isUnit
    have hC_det : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hC_unit
    have hCt_det : IsUnit Cᵀ.det := by simpa using hC_det
    have hΦ₁_det : IsUnit Φ₁.det := (Matrix.isUnit_iff_isUnit_det _).mp hΦ₁.1
    have hΦ₁t_det : IsUnit Φ₁ᵀ.det := by simpa using hΦ₁_det
    set A : Matrix (Fin n) (Fin n) ℝ := C⁻¹ * Φ₁⁻¹ * V * C
    have hΦCACt : Φ₁ * C * A * Cᵀ * Φ₁ᵀ = V * S₀ * Φ₁ᵀ := by
      calc Φ₁ * C * (C⁻¹ * Φ₁⁻¹ * V * C) * Cᵀ * Φ₁ᵀ
        _ = (Φ₁ * (C * C⁻¹) * Φ₁⁻¹) * V * (C * Cᵀ) * Φ₁ᵀ := by simp [Matrix.mul_assoc]
        _ = V * S₀ * Φ₁ᵀ := by
            rw [Matrix.mul_nonsing_inv C hC_det, mul_one,
              Matrix.mul_nonsing_inv Φ₁ hΦ₁_det, one_mul, hC_sq]
    have hΦCAtCt : Φ₁ * C * Aᵀ * Cᵀ * Φ₁ᵀ = Φ₁ * S₀ * Vᵀ := by
      have htr := congrArg Matrix.transpose hΦCACt
      have hS₀_symm : S₀ᵀ = S₀ := (Matrix.isHermitian_iff_isSymm.mp hS₀.isHermitian).eq
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hS₀_symm, Matrix.mul_assoc]
        using htr
    have hA_skew : Aᵀ = -A := by
      have hsum : Φ₁ * C * (A + Aᵀ) * Cᵀ * Φ₁ᵀ = 0 := by
        calc Φ₁ * C * (A + Aᵀ) * Cᵀ * Φ₁ᵀ
          _ = Φ₁ * C * A * Cᵀ * Φ₁ᵀ + Φ₁ * C * Aᵀ * Cᵀ * Φ₁ᵀ := by
              simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = V * S₀ * Φ₁ᵀ + Φ₁ * S₀ * Vᵀ := by rw [hΦCACt, hΦCAtCt]
          _ = 0 := hV.1
      have hcancel : A + Aᵀ = 0 := by
        calc A + Aᵀ
          _ = (C⁻¹ * Φ₁⁻¹) * (Φ₁ * C * (A + Aᵀ) * Cᵀ * Φ₁ᵀ) * ((Φ₁ᵀ)⁻¹ * (Cᵀ)⁻¹) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Φ₁ᵀ (Φ₁ᵀ)⁻¹, Matrix.mul_nonsing_inv Φ₁ᵀ hΦ₁t_det, one_mul,
                Matrix.mul_nonsing_inv Cᵀ hCt_det, mul_one,
                ← Matrix.mul_assoc Φ₁⁻¹ Φ₁, Matrix.nonsing_inv_mul Φ₁ hΦ₁_det, one_mul,
                ← Matrix.mul_assoc C⁻¹ C, Matrix.nonsing_inv_mul C hC_det, one_mul]
          _ = 0 := by rw [hsum, Matrix.mul_zero, Matrix.zero_mul]
      exact eq_neg_of_add_eq_zero_right hcancel
    have hAY : A * (C⁻¹ * Y₀) = 0 := by
      calc C⁻¹ * Φ₁⁻¹ * V * C * (C⁻¹ * Y₀)
        _ = C⁻¹ * Φ₁⁻¹ * (V * ((C * C⁻¹) * Y₀)) := by simp [Matrix.mul_assoc]
        _ = 0 := by
            rw [Matrix.mul_nonsing_inv C hC_det, Matrix.one_mul, hV.2, Matrix.mul_zero]
    let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ ↦ 1 - (τ / 2) • A
    let P : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ ↦ 1 + (τ / 2) • A
    let U : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ ↦ P τ * (M τ)⁻¹
    let γ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ ↦ Φ₁ * C * U τ * C⁻¹
    have hM_unit : ∀ τ : ℝ, IsUnit (M τ) := fun τ ↦ isUnit_one_sub_smul_of_skew hA_skew (τ / 2)
    have hP_unit : ∀ τ : ℝ, IsUnit (P τ) := fun τ ↦ by
      have h : P τ = 1 - (-(τ / 2)) • A := by simp [P, sub_neg_eq_add]
      rw [h]; exact isUnit_one_sub_smul_of_skew hA_skew (-(τ / 2))
    have hPM_comm : ∀ τ : ℝ, P τ * M τ = M τ * P τ := fun τ ↦ by
      dsimp only [P, M]
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      abel
    have hPM_inv_comm : ∀ τ : ℝ, P τ * (M τ)⁻¹ = (M τ)⁻¹ * P τ := by
      intro τ
      have hdet : IsUnit (M τ).det := (Matrix.isUnit_iff_isUnit_det _).mp (hM_unit τ)
      calc P τ * (M τ)⁻¹
        _ = (M τ)⁻¹ * (M τ * P τ) * (M τ)⁻¹ := by
            rw [← Matrix.mul_assoc (M τ)⁻¹ (M τ), Matrix.nonsing_inv_mul (M τ) hdet, one_mul]
        _ = (M τ)⁻¹ * (P τ * M τ) * (M τ)⁻¹ := by rw [hPM_comm τ]
        _ = (M τ)⁻¹ * P τ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv (M τ) hdet, mul_one]
    have hU_orth : ∀ τ : ℝ, U τ * (U τ)ᵀ = 1 := by
      intro τ
      have hM_det : IsUnit (M τ).det := (Matrix.isUnit_iff_isUnit_det _).mp (hM_unit τ)
      have hP_det : IsUnit (P τ).det := (Matrix.isUnit_iff_isUnit_det _).mp (hP_unit τ)
      have hM_t : (M τ)ᵀ = P τ := by
        simp [M, P, Matrix.transpose_sub, Matrix.transpose_smul, hA_skew, sub_neg_eq_add]
      have hP_t : (P τ)ᵀ = M τ := by
        simp [M, P, Matrix.transpose_add, Matrix.transpose_smul, hA_skew, sub_eq_add_neg]
      have hU_t : (U τ)ᵀ = (P τ)⁻¹ * M τ := by
        simp only [U, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hM_t, hP_t]
      calc U τ * (U τ)ᵀ
        _ = ((M τ)⁻¹ * P τ) * ((P τ)⁻¹ * M τ) := by rw [hU_t]; dsimp [U]; rw [hPM_inv_comm τ]
        _ = (M τ)⁻¹ * (P τ * (P τ)⁻¹) * M τ := by simp [Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.mul_nonsing_inv (P τ) hP_det, mul_one, Matrix.nonsing_inv_mul (M τ) hM_det]
    have hγ_mem : ∀ τ : ℝ, γ τ ∈ terminalSurface S₀ S₁ Y₀ Y₁ := by
      intro τ
      have hU_unit : IsUnit (U τ) := isUnit_iff_exists_inv.mpr ⟨(U τ)ᵀ, hU_orth τ⟩
      have hunit : IsUnit (γ τ) :=
        ((hΦ₁.1.mul hC_unit).mul hU_unit).mul (Matrix.isUnit_nonsing_inv_iff.mpr hC_unit)
      have hcov : γ τ * S₀ * (γ τ)ᵀ = S₁ := by
        calc (Φ₁ * C * U τ * C⁻¹) * S₀ * (Φ₁ * C * U τ * C⁻¹)ᵀ
          _ = Φ₁ * C * U τ * (C⁻¹ * (C * Cᵀ) * (Cᵀ)⁻¹) * (U τ)ᵀ * Cᵀ * Φ₁ᵀ := by
              simp only [hC_sq, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
                Matrix.mul_assoc]
          _ = Φ₁ * C * (U τ * (U τ)ᵀ) * Cᵀ * Φ₁ᵀ := by
              rw [← Matrix.mul_assoc C⁻¹ C, Matrix.nonsing_inv_mul C hC_det, one_mul,
                Matrix.mul_nonsing_inv Cᵀ hCt_det, mul_one]
              simp only [Matrix.mul_assoc]
          _ = S₁ := by rw [hU_orth τ, mul_one, Matrix.mul_assoc Φ₁ C Cᵀ, hC_sq, hΦ₁.2.1]
      have hMY : M τ * (C⁻¹ * Y₀) = C⁻¹ * Y₀ := by
        simp [M, Matrix.sub_mul, Matrix.smul_mul, hAY]
      have hMinvY : (M τ)⁻¹ * (C⁻¹ * Y₀) = C⁻¹ * Y₀ := by
        have hM_det : IsUnit (M τ).det := (Matrix.isUnit_iff_isUnit_det _).mp (hM_unit τ)
        calc (M τ)⁻¹ * (C⁻¹ * Y₀)
          _ = (M τ)⁻¹ * (M τ * (C⁻¹ * Y₀)) := by rw [hMY]
          _ = C⁻¹ * Y₀ := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul (M τ) hM_det, Matrix.one_mul]
      have hUY : U τ * (C⁻¹ * Y₀) = C⁻¹ * Y₀ := by
        simp only [U, Matrix.mul_assoc, hMinvY]
        simp [P, Matrix.add_mul, Matrix.smul_mul, hAY]
      have htr : γ τ * Y₀ = Y₁ := by
        calc Φ₁ * C * U τ * C⁻¹ * Y₀
          _ = Φ₁ * C * (U τ * (C⁻¹ * Y₀)) := by simp [Matrix.mul_assoc]
          _ = Φ₁ * (C * C⁻¹) * Y₀ := by rw [hUY]; simp [Matrix.mul_assoc]
          _ = Y₁ := by rw [Matrix.mul_nonsing_inv C hC_det, mul_one, hΦ₁.2.2]
      exact ⟨hunit, hcov, htr⟩
    refine VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi (ξ := γ)
      (Eventually.of_forall hγ_mem) ?_
    have hM_cont : Continuous M :=
      continuous_const.sub ((continuous_id.div_const 2).smul continuous_const)
    have hM0 : M 0 = 1 := by simp [M]
    have hMinv_tend : Tendsto (fun τ : ℝ ↦ (M τ)⁻¹) (𝓝 0) (𝓝 1) := by
      have h1 := (continuousAt_matrix_inv (hM_unit 0)).tendsto.comp hM_cont.continuousAt
      simpa only [Function.comp_def, hM0, inv_one] using h1
    have hsec_cont : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ ↦ Φ₁ * C * (A * X) * C⁻¹) :=
      ((matrixMulCLM (p := Fin n) (q := Fin n) (r := Fin n)).flip C⁻¹).continuous.comp
        ((matrixMulCLM (p := Fin n) (q := Fin n) (r := Fin n) (Φ₁ * C)).continuous.comp
          (matrixMulCLM (p := Fin n) (q := Fin n) (r := Fin n) A).continuous)
    have hsec0 : Φ₁ * C * (A * 1) * C⁻¹ = V := by
      calc Φ₁ * C * (C⁻¹ * Φ₁⁻¹ * V * C * 1) * C⁻¹
        _ = (Φ₁ * (C * C⁻¹) * Φ₁⁻¹) * V * (C * C⁻¹) := by simp [Matrix.mul_assoc]
        _ = V := by
            simp only [Matrix.mul_nonsing_inv C hC_det, mul_one,
              Matrix.mul_nonsing_inv Φ₁ hΦ₁_det, one_mul]
    have htend0 : Tendsto (fun τ : ℝ ↦ Φ₁ * C * (A * (M τ)⁻¹) * C⁻¹) (𝓝[>] 0) (𝓝 V) := by
      rw [← hsec0]
      exact ((hsec_cont.tendsto 1).comp hMinv_tend).mono_left nhdsWithin_le_nhds
    refine htend0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    have hU_sub : U τ - 1 = τ • (A * (M τ)⁻¹) := by
      have hM_det : IsUnit (M τ).det := (Matrix.isUnit_iff_isUnit_det _).mp (hM_unit τ)
      have hPM_sub : P τ - M τ = τ • A := by
        dsimp only [P, M]
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      calc U τ - 1
        _ = P τ * (M τ)⁻¹ - M τ * (M τ)⁻¹ := by rw [Matrix.mul_nonsing_inv (M τ) hM_det]
        _ = (P τ - M τ) * (M τ)⁻¹ := (Matrix.sub_mul _ _ _).symm
        _ = τ • (A * (M τ)⁻¹) := by rw [hPM_sub, Matrix.smul_mul]
    have hγ_sub : γ τ - Φ₁ = τ • (Φ₁ * C * (A * (M τ)⁻¹) * C⁻¹) := by
      calc Φ₁ * C * U τ * C⁻¹ - Φ₁
        _ = Φ₁ * C * U τ * C⁻¹ - Φ₁ * C * 1 * C⁻¹ := by
            rw [mul_one, Matrix.mul_assoc Φ₁ C C⁻¹, Matrix.mul_nonsing_inv C hC_det, mul_one]
        _ = Φ₁ * C * (U τ - 1) * C⁻¹ := by simp [Matrix.mul_sub, Matrix.sub_mul]
        _ = τ • (Φ₁ * C * (A * (M τ)⁻¹) * C⁻¹) := by
            rw [hU_sub, Matrix.mul_smul, Matrix.smul_mul]
    rw [hγ_sub, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]

/-- **Exact full tangent cone of the terminal constraint surface $\mathcal{S}$**:
for $S_0 \in \mathrm{Sym}^+(n)$ and $\Phi_1 \in \mathcal{S}$, `tangentConeAt ℝ` at $\Phi_1$
equals `terminalTangentSubmodule S₀ Y₀ Φ₁`. -/
theorem tangentConeAt_terminalSurface_eq {n m : ℕ} {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ}
    {Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ} {Φ₁ : Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀.PosDef) (hΦ₁ : Φ₁ ∈ terminalSurface S₀ S₁ Y₀ Y₁) :
    tangentConeAt ℝ (terminalSurface S₀ S₁ Y₀ Y₁) Φ₁ =
      (terminalTangentSubmodule S₀ Y₀ Φ₁ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  refine Subset.antisymm (tangentConeAt_terminalSurface_subset hΦ₁) ?_
  rw [← posTangentConeAt_terminalSurface_eq hS₀ hΦ₁]
  intro V hV
  rcases exists_fun_of_mem_tangentConeAt hV with ⟨α, l, hl, c, d, hd₀, hds, hcd⟩
  exact mem_tangentConeAt_of_seq l (fun k ↦ (c k : ℝ)) d hd₀ hds hcd

/-- Terminal transversality condition $P_1 \perp T_{\Phi_1}\mathcal{S}$ with respect to the
Frobenius trace inner product: $\mathrm{tr}(P_1^\top V) = 0$ for every tangent vector
$V \in \mathrm{tangentConeAt}\,\mathbb{R}\,\mathcal{S}\,\Phi_1$. -/
def IsTerminalNormal {n m : ℕ} (S₀ S₁ : Matrix (Fin n) (Fin n) ℝ)
    (Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ) (Φ₁ P₁ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ V ∈ tangentConeAt ℝ (terminalSurface S₀ S₁ Y₀ Y₁) Φ₁, (P₁ᵀ * V).trace = 0

/-- Definitional unfolding of `IsTerminalNormal`. -/
theorem isTerminalNormal_def {n m : ℕ} (S₀ S₁ : Matrix (Fin n) (Fin n) ℝ)
    (Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ) (Φ₁ P₁ : Matrix (Fin n) (Fin n) ℝ) :
    IsTerminalNormal S₀ S₁ Y₀ Y₁ Φ₁ P₁ =
      (∀ V ∈ tangentConeAt ℝ (terminalSurface S₀ S₁ Y₀ Y₁) Φ₁, (P₁ᵀ * V).trace = 0) := rfl

@[simp, grind =]
theorem isTerminalNormal_iff {n m : ℕ} {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ}
    {Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ} {Φ₁ P₁ : Matrix (Fin n) (Fin n) ℝ} :
    IsTerminalNormal S₀ S₁ Y₀ Y₁ Φ₁ P₁ ↔
      ∀ V ∈ tangentConeAt ℝ (terminalSurface S₀ S₁ Y₀ Y₁) Φ₁, (P₁ᵀ * V).trace = 0 := Iff.rfl

/-- Equivalence of `IsTerminalNormal` with Frobenius inner-product orthogonality against the
tangent cone. -/
theorem isTerminalNormal_iff_inner_eq_zero {n m : ℕ} {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ}
    {Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ} {Φ₁ P₁ : Matrix (Fin n) (Fin n) ℝ} :
    IsTerminalNormal S₀ S₁ Y₀ Y₁ Φ₁ P₁ ↔
      ∀ V ∈ tangentConeAt ℝ (terminalSurface S₀ S₁ Y₀ Y₁) Φ₁, ⟪P₁, V⟫_ℝ = 0 := by
  simp_rw [isTerminalNormal_iff, frobenius_inner_real]

/-- Every matrix of the Lagrange-multiplier form `S * Φ₁ * S₀ + Γ * Y₀ᵀ` with symmetric `S`
satisfies `IsTerminalNormal` at any `Φ₁ ∈ terminalSurface S₀ S₁ Y₀ Y₁` (whenever `S₀` is
symmetric). -/
theorem isTerminalNormal_of_symm_add_tracer {n m : ℕ} {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ}
    {Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ} {Φ₁ S : Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀.IsSymm) (hΦ₁ : Φ₁ ∈ terminalSurface S₀ S₁ Y₀ Y₁)
    (hS : S.IsSymm) (Γ : Matrix (Fin n) (Fin m) ℝ) :
    IsTerminalNormal S₀ S₁ Y₀ Y₁ Φ₁ (S * Φ₁ * S₀ + Γ * Y₀ᵀ) := by
  intro V hV
  have hV_lin := tangentConeAt_terminalSurface_subset hΦ₁ hV
  rw [SetLike.mem_coe, mem_terminalTangentSubmodule_iff] at hV_lin
  have hskew : (V * S₀ * Φ₁ᵀ)ᵀ = -(V * S₀ * Φ₁ᵀ) := by
    have htr : (V * S₀ * Φ₁ᵀ)ᵀ = Φ₁ * S₀ * Vᵀ := by
      simp [Matrix.transpose_mul, hS₀.eq, Matrix.mul_assoc]
    rw [htr]
    exact eq_neg_of_add_eq_zero_right hV_lin.1
  have h1 : ((S * Φ₁ * S₀)ᵀ * V).trace = 0 := by
    calc ((S * Φ₁ * S₀)ᵀ * V).trace
      _ = (S₀ * Φ₁ᵀ * S * V).trace := by
          simp [Matrix.transpose_mul, hS₀.eq, hS.eq, Matrix.mul_assoc]
      _ = (S * (V * S₀ * Φ₁ᵀ)).trace := by
          rw [show S₀ * Φ₁ᵀ * S * V = (S₀ * Φ₁ᵀ) * (S * V) by simp [Matrix.mul_assoc],
            Matrix.trace_mul_comm]
          simp [Matrix.mul_assoc]
      _ = 0 := trace_mul_eq_zero_of_isSymm_of_skew hS hskew
  have h2 : ((Γ * Y₀ᵀ)ᵀ * V).trace = 0 := by
    calc ((Γ * Y₀ᵀ)ᵀ * V).trace
      _ = (Y₀ * Γᵀ * V).trace := by simp [Matrix.transpose_mul]
      _ = (Γᵀ * (V * Y₀)).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = 0 := by rw [hV_lin.2, Matrix.mul_zero, Matrix.trace_zero]
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add, h1, h2, add_zero]

/-- **Exact Lagrange-multiplier characterization of the terminal normal space**:
for $S_0 \in \mathrm{Sym}^+(n)$ and $\Phi_1 \in \mathcal{S}$, a costate terminal value $P_1$
satisfies $P_1 \perp T_{\Phi_1}\mathcal{S}$ if and only if $P_1 = S \Phi_1 S_0 + \Gamma Y_0^\top$
for some symmetric matrix $S \in \mathbb{R}^{n \times n}$ and multiplier
$\Gamma \in \mathbb{R}^{n \times m}$. -/
theorem isTerminalNormal_iff_exists_symm_add_tracer {n m : ℕ} {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ}
    {Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ} {Φ₁ P₁ : Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀.PosDef) (hΦ₁ : Φ₁ ∈ terminalSurface S₀ S₁ Y₀ Y₁) :
    IsTerminalNormal S₀ S₁ Y₀ Y₁ Φ₁ P₁ ↔
      ∃ (S : Matrix (Fin n) (Fin n) ℝ) (Γ : Matrix (Fin n) (Fin m) ℝ),
        S.IsSymm ∧ P₁ = S * Φ₁ * S₀ + Γ * Y₀ᵀ := by
  have hS₀_symm : S₀.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS₀.isHermitian
  constructor
  · intro hP₁
    classical
    rw [isTerminalNormal_iff, tangentConeAt_terminalSurface_eq hS₀ hΦ₁] at hP₁
    obtain ⟨C_gl, hC_gl⟩ := Matrix.PosDef.exists_generalLinearGroup_mul_transpose_eq hS₀
    set C : Matrix (Fin n) (Fin n) ℝ := (C_gl : Matrix (Fin n) (Fin n) ℝ)
    have hC_sq : C * Cᵀ = S₀ := hC_gl
    have hC_unit : IsUnit C := C_gl.isUnit
    have hC_det : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hC_unit
    have hCt_det : IsUnit Cᵀ.det := by simpa using hC_det
    have hΦ₁_det : IsUnit Φ₁.det := (Matrix.isUnit_iff_isUnit_det _).mp hΦ₁.1
    have hΦ₁t_det : IsUnit Φ₁ᵀ.det := by simpa using hΦ₁_det
    set z₀ : Matrix (Fin n) (Fin m) ℝ := C⁻¹ * Y₀
    have hCz₀ : C * z₀ = Y₀ := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv C hC_det, Matrix.one_mul]
    have hz₀_apply : ∀ v : EuclideanSpace ℝ (Fin m),
        (z₀.toEuclideanLin v).ofLp = z₀ *ᵥ v.ofLp := fun v ↦ by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) z₀ v
    let U : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range z₀.toEuclideanLin
    let P₀ : Matrix (Fin n) (Fin n) ℝ :=
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm U.starProjection
    have hP₀_clm : Matrix.toEuclideanCLM (𝕜 := ℝ) P₀ = U.starProjection :=
      StarAlgEquiv.apply_symm_apply _ _
    have hP₀_symm : P₀ᵀ = P₀ := by
      have hstar : star P₀ = P₀ := by
        dsimp [P₀]
        rw [← map_star, (isSelfAdjoint_starProjection U).star_eq]
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using hstar
    have hP₀_idem : P₀ * P₀ = P₀ := by
      dsimp [P₀]
      rw [← map_mul, U.isIdempotentElem_starProjection.eq]
    have hP₀_z₀ : P₀ * z₀ = z₀ := by
      ext i j
      let w : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single j 1)
      have hmem : z₀.toEuclideanLin w ∈ U := LinearMap.mem_range_self _ w
      have hfix : Matrix.toEuclideanCLM (𝕜 := ℝ) P₀ (z₀.toEuclideanLin w) =
          z₀.toEuclideanLin w := by
        rw [hP₀_clm, U.starProjection_eq_self_iff]
        exact hmem
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hfix
      rw [Matrix.ofLp_toEuclideanCLM, hz₀_apply, Matrix.mulVec_mulVec] at hcoord
      simpa only [w, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hcoord
    obtain ⟨L, hP₀_L⟩ : ∃ L : Matrix (Fin m) (Fin n) ℝ, P₀ = z₀ * L := by
      have hex : ∀ j : Fin n, ∃ u : EuclideanSpace ℝ (Fin m),
          z₀.toEuclideanLin u = U.starProjection (WithLp.toLp 2 (Pi.single j 1)) :=
        fun j ↦ U.range_starProjection.le ⟨_, rfl⟩
      choose u hu using hex
      refine ⟨Matrix.of fun k j ↦ (u j).ofLp k, Matrix.ext fun i j ↦ ?_⟩
      have hcol : Matrix.toEuclideanCLM (𝕜 := ℝ) P₀ (WithLp.toLp 2 (Pi.single j 1)) =
          z₀.toEuclideanLin (u j) := by rw [hP₀_clm, hu j]
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hcol
      rw [Matrix.ofLp_toEuclideanCLM, hz₀_apply] at hcoord
      rw [Matrix.mul_apply]
      simpa only [Matrix.of_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hcoord
    have hP₀_Lt : P₀ = Lᵀ * z₀ᵀ := by
      calc P₀
        _ = P₀ᵀ := hP₀_symm.symm
        _ = Lᵀ * z₀ᵀ := by rw [hP₀_L, Matrix.transpose_mul]
    set Q : Matrix (Fin n) (Fin n) ℝ := Cᵀ * Φ₁ᵀ * P₁ * (Cᵀ)⁻¹
    set P₀c : Matrix (Fin n) (Fin n) ℝ := 1 - P₀
    have hP₀c_symm : P₀cᵀ = P₀c := by simp [P₀c, Matrix.transpose_sub, hP₀_symm]
    have hP₀c_idem : P₀c * P₀c = P₀c := by
      simp only [P₀c, Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one, hP₀_idem]
      abel
    have hP₀c_z₀ : P₀c * z₀ = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hP₀_z₀, sub_self]
    set D : Matrix (Fin n) (Fin n) ℝ := Q - Qᵀ
    have hD_skew : Dᵀ = -D := by simp [D, Matrix.transpose_sub]
    set A : Matrix (Fin n) (Fin n) ℝ := P₀c * D * P₀c
    have hA_skew : Aᵀ = -A := by
      calc Aᵀ
        _ = P₀cᵀ * Dᵀ * P₀cᵀ := by simp [A, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = -A := by simp [A, hP₀c_symm, hD_skew]
    have hAz₀ : A * z₀ = 0 := by
      rw [Matrix.mul_assoc, hP₀c_z₀, Matrix.mul_zero]
    set V : Matrix (Fin n) (Fin n) ℝ := Φ₁ * C * A * C⁻¹
    have hV_mem : V ∈ terminalTangentSubmodule S₀ Y₀ Φ₁ := by
      rw [mem_terminalTangentSubmodule_iff]
      refine ⟨?_, ?_⟩
      · have h1 : V * S₀ * Φ₁ᵀ = Φ₁ * C * A * Cᵀ * Φ₁ᵀ := by
          calc (Φ₁ * C * A * C⁻¹) * S₀ * Φ₁ᵀ
            _ = Φ₁ * C * A * (C⁻¹ * C) * Cᵀ * Φ₁ᵀ := by simp [← hC_sq, Matrix.mul_assoc]
            _ = Φ₁ * C * A * Cᵀ * Φ₁ᵀ := by rw [Matrix.nonsing_inv_mul C hC_det, mul_one]
        have h2 : Φ₁ * S₀ * Vᵀ = Φ₁ * C * Aᵀ * Cᵀ * Φ₁ᵀ := by
          have htr := congrArg Matrix.transpose h1
          simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hS₀_symm.eq,
            Matrix.mul_assoc] using htr
        rw [h1, h2, hA_skew]
        simp
      · calc Φ₁ * C * A * C⁻¹ * Y₀
          _ = Φ₁ * C * (A * z₀) := by simp [z₀, Matrix.mul_assoc]
          _ = 0 := by rw [hAz₀, Matrix.mul_zero]
    have hQtA_trace : (Qᵀ * A).trace = 0 := by
      have hQt : Qᵀ = C⁻¹ * P₁ᵀ * Φ₁ * C := by
        simp [Q, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
      calc (Qᵀ * A).trace
        _ = (C⁻¹ * (P₁ᵀ * Φ₁ * C * A)).trace := by rw [hQt]; simp [Matrix.mul_assoc]
        _ = ((P₁ᵀ * Φ₁ * C * A) * C⁻¹).trace := Matrix.trace_mul_comm _ _
        _ = (P₁ᵀ * V).trace := by simp [V, Matrix.mul_assoc]
        _ = 0 := hP₁ V hV_mem
    have hA_zero : A = 0 := by
      have hP₀cA : P₀c * A = A := by
        calc P₀c * (P₀c * D * P₀c)
          _ = (P₀c * P₀c) * D * P₀c := by simp [Matrix.mul_assoc]
          _ = A := by rw [hP₀c_idem]
      have hAP₀c : A * P₀c = A := by
        calc (P₀c * D * P₀c) * P₀c
          _ = P₀c * D * (P₀c * P₀c) := by simp [Matrix.mul_assoc]
          _ = A := by rw [hP₀c_idem]
      have hQAt : (Q * A).trace = -(Qᵀ * A).trace := by
        calc (Q * A).trace
          _ = (Q * A)ᵀ.trace := (Matrix.trace_transpose (Q * A)).symm
          _ = (-A * Qᵀ).trace := by rw [Matrix.transpose_mul, hA_skew]
          _ = -(Qᵀ * A).trace := by rw [Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm]
      have hnorm : (Aᵀ * A).trace = 0 := by
        calc (Aᵀ * A).trace
          _ = (-(P₀c * D * P₀c) * A).trace := by rw [hA_skew]
          _ = -(((P₀c * D) * (P₀c * A)).trace) := by
              rw [Matrix.neg_mul, Matrix.trace_neg]; simp [Matrix.mul_assoc]
          _ = -(D * (A * P₀c)).trace := by
              rw [hP₀cA, Matrix.mul_assoc P₀c D A, Matrix.trace_mul_comm, Matrix.mul_assoc]
          _ = ((Qᵀ - Q) * A).trace := by
              rw [hAP₀c]
              simp [D, Matrix.sub_mul, Matrix.trace_sub]
          _ = (Qᵀ * A).trace - (Q * A).trace := by rw [Matrix.sub_mul, Matrix.trace_sub]
          _ = 0 := by rw [hQAt, hQtA_trace, neg_zero, sub_zero]
      have hsq : ‖A‖ ^ 2 = 0 := by rw [frobenius_norm_sq_eq_trace_transpose_mul, hnorm]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hD_decomp : D = P₀ * D + D * P₀ - P₀ * D * P₀ := by
      refine sub_eq_zero.mp ?_
      rw [← hA_zero]
      simp only [A, P₀c, Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one]
      abel
    set S_tilde : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (Q + Qᵀ + P₀ * D - D * P₀)
    set R_tilde : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • ((2 : ℝ) • D - P₀ * D)
    have hSt_symm : S_tilde.IsSymm := by
      rw [Matrix.IsSymm]
      simp only [S_tilde, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_add,
        Matrix.transpose_mul, Matrix.transpose_transpose, hP₀_symm, hD_skew,
        Matrix.neg_mul, Matrix.mul_neg]
      congr 1
      abel
    have hQ_eq : Q = S_tilde + R_tilde * P₀ := by
      have h2 : Q + Qᵀ + P₀ * D - D * P₀ + ((2 : ℝ) • D - P₀ * D) * P₀ = (2 : ℝ) • Q := by
        have hexp : ((2 : ℝ) • D - P₀ * D) * P₀ = D * P₀ + D * P₀ - P₀ * D * P₀ := by
          rw [Matrix.sub_mul, Matrix.smul_mul, two_smul]
        rw [hexp]
        calc Q + Qᵀ + P₀ * D - D * P₀ + (D * P₀ + D * P₀ - P₀ * D * P₀)
          _ = Q + Qᵀ + (P₀ * D + D * P₀ - P₀ * D * P₀) := by abel
          _ = Q + Qᵀ + D := by rw [← hD_decomp]
          _ = (2 : ℝ) • Q := by rw [two_smul]; simp only [D]; abel
      calc Q
        _ = (1 / 2 : ℝ) • ((2 : ℝ) • Q) := by
            rw [smul_smul, one_div_mul_cancel two_ne_zero, one_smul]
        _ = S_tilde + R_tilde * P₀ := by
            rw [← h2]
            simp only [S_tilde, R_tilde, Matrix.smul_mul, smul_add]
    set B : Matrix (Fin n) (Fin n) ℝ := C⁻¹ * Φ₁⁻¹
    have hBt : Bᵀ = (Φ₁ᵀ)⁻¹ * (Cᵀ)⁻¹ := by
      simp [B, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
    set S : Matrix (Fin n) (Fin n) ℝ := Bᵀ * S_tilde * B
    set Γ : Matrix (Fin n) (Fin m) ℝ := Bᵀ * R_tilde * Lᵀ
    have hS_symm : S.IsSymm := by
      rw [Matrix.IsSymm]
      simp [S, Matrix.transpose_mul, Matrix.transpose_transpose, hSt_symm.eq, Matrix.mul_assoc]
    have hP₁_Q : P₁ = Bᵀ * Q * Cᵀ := by
      calc P₁
        _ = ((Φ₁ᵀ)⁻¹ * Φ₁ᵀ) * P₁ * ((Cᵀ)⁻¹ * Cᵀ) := by
            rw [Matrix.nonsing_inv_mul Φ₁ᵀ hΦ₁t_det, one_mul,
              Matrix.nonsing_inv_mul Cᵀ hCt_det, mul_one]
        _ = ((Φ₁ᵀ)⁻¹ * ((Cᵀ)⁻¹ * Cᵀ) * Φ₁ᵀ) * P₁ * ((Cᵀ)⁻¹ * Cᵀ) := by
            simp only [Matrix.nonsing_inv_mul Cᵀ hCt_det, mul_one]
        _ = Bᵀ * Q * Cᵀ := by simp [hBt, Q, Matrix.mul_assoc]
    have hTerm1 : Bᵀ * S_tilde * Cᵀ = S * Φ₁ * S₀ := by
      calc Bᵀ * S_tilde * Cᵀ
        _ = Bᵀ * S_tilde * (C⁻¹ * C) * Cᵀ := by
            rw [Matrix.nonsing_inv_mul C hC_det, mul_one]
        _ = Bᵀ * S_tilde * (C⁻¹ * (Φ₁⁻¹ * Φ₁) * C) * Cᵀ := by
            rw [Matrix.nonsing_inv_mul Φ₁ hΦ₁_det, mul_one]
        _ = S * Φ₁ * S₀ := by simp [S, B, ← hC_sq, Matrix.mul_assoc]
    have hTerm2 : Bᵀ * (R_tilde * P₀) * Cᵀ = Γ * Y₀ᵀ := by
      have hzCt : z₀ᵀ * Cᵀ = Y₀ᵀ := by
        rw [← Matrix.transpose_mul, hCz₀]
      calc Bᵀ * (R_tilde * P₀) * Cᵀ
        _ = (Bᵀ * R_tilde * Lᵀ) * (z₀ᵀ * Cᵀ) := by
            rw [hP₀_Lt]; simp [Matrix.mul_assoc]
        _ = Γ * Y₀ᵀ := by rw [hzCt]
    refine ⟨S, Γ, hS_symm, ?_⟩
    rw [hP₁_Q, hQ_eq, Matrix.mul_add, Matrix.add_mul, hTerm1, hTerm2]
  · rintro ⟨S, Γ, hS, rfl⟩
    exact isTerminalNormal_of_symm_add_tracer hS₀_symm hΦ₁ hS Γ

end TerminalSurfaceAndTransversality

end Papers.arxiv_2505_01975
