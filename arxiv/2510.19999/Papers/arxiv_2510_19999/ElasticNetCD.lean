module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixiao Wang, Zishan Shao, Ting Jiang,
   Aditya Devarakonda, "Enhanced Cyclic Coordinate Descent Methods for Elastic Net Penalized
   Linear Models", arXiv:2510.19999 (v1), https://arxiv.org/abs/2510.19999. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import PaperLib.Statistics.HighDimensional.SparseRegression
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2510_19999.GLMFamily

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-!
# Elastic-Net Penalized GLM Objective, Coordinate Descent, and KKT Optimality

This module formalizes the canonical Generalized Linear Model (GLM) log-likelihood, elastic-net
penalized objective, coordinate-wise gradient and Hessian, soft-thresholded coordinate descent
surrogate minimization, deviance and null deviance nonnegativity, global convexity, and
Karush-Kuhn-Tucker (KKT) optimality conditions from Sections 3.1-3.3 and Appendix B.1 of
Wang, Shao, Jiang, and Devarakonda (`arXiv:2510.19999v1`), under standard Lean axioms.

## Main declarations

- **Linear Predictor, GLM Log-Likelihood, and Elastic-Net Objective**:
  - `Papers.arxiv_2510_19999.linearPredictor`, `Papers.arxiv_2510_19999.linearPredictor_update`,
    `Papers.arxiv_2510_19999.hasDerivAt_linearPredictor_update`: affine linear predictor
    $\eta = \beta_0 \mathbf{1}_n + X\beta$ and its single-coordinate update identity.
  - `Papers.arxiv_2510_19999.glmLogLik`, `Papers.arxiv_2510_19999.elasticNetPenalty`,
    `Papers.arxiv_2510_19999.elasticNetObj`: canonical-form GLM log-likelihood $\ell(\beta)$,
    elastic-net penalty $\lambda(\frac{1-\alpha}{2}\|\beta\|_2^2 + \alpha\|\beta\|_1)$, and
    scaled penalized negative log-likelihood objective $\mathcal{L}(\beta)$.
- **Coordinate-Wise Gradient and Hessian**:
  - `Papers.arxiv_2510_19999.coordGrad`, `Papers.arxiv_2510_19999.coordHess`: first and second
    partial derivatives $g_j$ and $h_j$ of the GLM log-likelihood with respect to $\beta_j$.
  - `Papers.arxiv_2510_19999.hasDerivAt_glmLogLik_update`,
    `Papers.arxiv_2510_19999.hasDerivAt_coordGrad_update`,
    `Papers.arxiv_2510_19999.coordHess_nonpos`: exact single-coordinate derivative formulas and
    nonpositivity of $h_j$ under nonnegative variance.
- **Soft-Thresholding Equivalence and Coordinate-Descent Surrogate Optimality**:
  - `Papers.arxiv_2510_19999.softThreshold_of_pos_of_lt_abs`,
    `Papers.arxiv_2510_19999.softThreshold_of_neg_of_lt_abs`,
    `Papers.arxiv_2510_19999.softThreshold_mul_of_nonneg`,
    `Papers.arxiv_2510_19999.softThreshold_div_of_pos`: piecewise branch characterizations and
    positive homogeneity of scalar soft thresholding.
  - `Papers.arxiv_2510_19999.quadL1_min_iff_eq_softThreshold`,
    `Papers.arxiv_2510_19999.cdCoordSurrogate`, `Papers.arxiv_2510_19999.cdCoordUpdate`,
    `Papers.arxiv_2510_19999.cdCoordSurrogate_min_iff_eq_cdCoordUpdate`,
    `Papers.arxiv_2510_19999.cdCoordUpdate_eq_softThreshold_shift`: unique global optimality of
    the soft-thresholded coordinate descent update for the second-order Taylor surrogate.
- **GLM Deviance, Null Deviance, Global Convexity, and KKT Optimality**:
  - `Papers.arxiv_2510_19999.glmSatLogLik`, `Papers.arxiv_2510_19999.glmDeviance`,
    `Papers.arxiv_2510_19999.glmNullLogLik`, `Papers.arxiv_2510_19999.glmNullDeviance`,
    `Papers.arxiv_2510_19999.glmDeviance_nonneg`,
    `Papers.arxiv_2510_19999.glmNullDeviance_nonneg`: saturated log-likelihood, deviance, null
    deviance, nonnegativity under convexity of the cumulant function, and logistic and Poisson
    specializations.
  - `Papers.arxiv_2510_19999.convexOn_univ_elasticNetObj`,
    `Papers.arxiv_2510_19999.IsElasticNetKKT`,
    `Papers.arxiv_2510_19999.isElasticNetKKT_zero_coord_iff`,
    `Papers.arxiv_2510_19999.isMinOn_elasticNetObj_of_isElasticNetKKT`,
    `Papers.arxiv_2510_19999.isElasticNetKKT_zero_of_ge_lambdaMax`,
    `Papers.arxiv_2510_19999.isElasticNetKKT_iff_forall_eq_cdCoordUpdate`: global convexity of
    the elastic-net GLM objective, KKT stationarity sufficiency for global optimality, zero-solution
    threshold condition, and equivalence with coordinate-descent fixed points.

## Source correspondence

Anchored to `arXiv:2510.19999v1`:

- Section 3.1, Equations (2)-(3) (`\label{formula:g_j_h_j}`, `text/preliminary.tex`):
  `linearPredictor`, `glmLogLik`, `coordGrad`, `coordHess`, `hasDerivAt_glmLogLik_update`,
  `hasDerivAt_coordGrad_update`, `coordHess_nonpos`.
- Section 3.2, Equations (4)-(7) (`\label{eq:cd}`, `text/preliminary.tex`) and Section 4.2,
  Equation (13) (`text/methodology.tex`):
  `elasticNetPenalty`, `elasticNetObj`, `softThreshold_of_pos_of_lt_abs`,
  `softThreshold_of_neg_of_lt_abs`, `softThreshold_mul_of_nonneg`, `softThreshold_div_of_pos`,
  `quadL1_min_iff_eq_softThreshold`, `cdCoordSurrogate`, `cdCoordUpdate`,
  `cdCoordSurrogate_min_iff_eq_cdCoordUpdate`, `cdCoordUpdate_eq_softThreshold_shift`.
- Section 3.3 (`\label{thm:kkt}`, `text/preliminary.tex`):
  `convexOn_univ_elasticNetObj`, `IsElasticNetKKT`, `isElasticNetKKT_zero_coord_iff`,
  `isMinOn_elasticNetObj_of_isElasticNetKKT`, `isElasticNetKKT_zero_of_ge_lambdaMax`,
  `isElasticNetKKT_iff_forall_eq_cdCoordUpdate`.
- Appendix B.1, Equations (54)-(59) and Algorithm 2 (`\label{alg:null-deviance}`,
  `text/appendix_algorithm.tex`):
  `glmSatLogLik`, `glmDeviance`, `glmNullLogLik`, `glmNullDeviance`, `glmDeviance_nonneg`,
  `glmNullDeviance_nonneg`, `bernoulliGLM_glmLogLik`, `poissonGLM_glmLogLik`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2510_19999

/-! ### Linear Predictor, GLM Log-Likelihood, and Elastic-Net Objective -/

section Objective

/-- Linear predictor `η_i = β₀ + (X *ᵥ β)_i` for design matrix `X`, intercept `β₀`, and
coefficient vector `β`. -/
noncomputable def linearPredictor {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β : Fin p → ℝ) : Fin n → ℝ :=
  fun i ↦ β₀ + (X *ᵥ β) i

/-- Definitional unfolding of `linearPredictor`. -/
theorem linearPredictor_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β : Fin p → ℝ) :
    linearPredictor X β₀ β = fun i ↦ β₀ + (X *ᵥ β) i :=
  rfl

/-- Coordinate evaluation of `linearPredictor`. -/
@[simp]
theorem linearPredictor_apply {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β : Fin p → ℝ) (i : Fin n) :
    linearPredictor X β₀ β i = β₀ + (X *ᵥ β) i :=
  rfl

/-- At `β = 0`, the linear predictor equals the constant vector `fun _ ↦ β₀`. -/
@[simp]
theorem linearPredictor_zero {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (β₀ : ℝ) :
    linearPredictor X β₀ 0 = fun _ ↦ β₀ := by
  ext i
  rw [linearPredictor_apply, Matrix.mulVec_zero, Pi.zero_apply, add_zero]

/-- Difference of linear predictors equals `X *ᵥ (β' - β)`. -/
theorem linearPredictor_sub {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β β' : Fin p → ℝ) (i : Fin n) :
    linearPredictor X β₀ β' i - linearPredictor X β₀ β i = (X *ᵥ (β' - β)) i := by
  rw [linearPredictor_apply, linearPredictor_apply, Matrix.mulVec_sub, Pi.sub_apply]
  ring

/-- Rank-one update identity for `linearPredictor` when modifying coordinate `j` of `β` to `t`. -/
theorem linearPredictor_update {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β : Fin p → ℝ) (j : Fin p) (t : ℝ) (i : Fin n) :
    linearPredictor X β₀ (Function.update β j t) i =
      linearPredictor X β₀ β i + (t - β j) * X i j := by
  rw [linearPredictor_apply, linearPredictor_apply, Matrix.mulVec_apply_eq_sum,
    Matrix.mulVec_apply_eq_sum]
  have h1 :
      (∑ k : Fin p, X i k * Function.update β j t k) =
        X i j * t + ∑ k ∈ Finset.univ.erase j, X i k * Function.update β j t k := by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ X i k * Function.update β j t k)
      (Finset.mem_univ j), Function.update_self]
  have h2 :
      (∑ k ∈ Finset.univ.erase j, X i k * Function.update β j t k) =
        ∑ k ∈ Finset.univ.erase j, X i k * β k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have h3 :
      (∑ k : Fin p, X i k * β k) =
        X i j * β j + ∑ k ∈ Finset.univ.erase j, X i k * β k := by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ X i k * β k) (Finset.mem_univ j)]
  rw [h1, h2, h3]
  ring

/-- Derivative of `t ↦ linearPredictor X β₀ (Function.update β j t) i` equals `X i j`. -/
theorem hasDerivAt_linearPredictor_update {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β : Fin p → ℝ) (j : Fin p) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s ↦ linearPredictor X β₀ (Function.update β j s) i) (X i j) t := by
  have hfn :
      (fun s ↦ linearPredictor X β₀ (Function.update β j s) i) =
        fun s ↦ linearPredictor X β₀ β i + (s - β j) * X i j :=
    funext fun s ↦ linearPredictor_update X β₀ β j s i
  rw [hfn]
  have h1 : HasDerivAt (fun s : ℝ ↦ s - β j) 1 t := (hasDerivAt_id t).sub_const (β j)
  have h2 : HasDerivAt (fun s : ℝ ↦ (s - β j) * X i j) (1 * X i j) t := h1.mul_const (X i j)
  have h3 := h2.const_add (linearPredictor X β₀ β i)
  rwa [one_mul] at h3

/-- Canonical-form GLM log-likelihood
`ℓ(β) = ∑ i, (y_i * θ_i - M.cumulant θ_i) / M.dispersion` where `θ_i = β₀ + (X *ᵥ β)_i`. -/
noncomputable def glmLogLik {n p : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β₀ : ℝ) (β : Fin p → ℝ) : ℝ :=
  ∑ i : Fin n, (y i * linearPredictor X β₀ β i - M.cumulant (linearPredictor X β₀ β i)) /
    M.dispersion

/-- Definitional unfolding of `glmLogLik`. -/
theorem glmLogLik_def {n p : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β₀ : ℝ) (β : Fin p → ℝ) :
    glmLogLik M X y β₀ β =
      ∑ i : Fin n, (y i * linearPredictor X β₀ β i - M.cumulant (linearPredictor X β₀ β i)) /
        M.dispersion :=
  rfl

/-- Elastic-net penalty `λ * ((1 - α) / 2 * ‖β‖₂² + α * ‖β‖₁)`. -/
noncomputable def elasticNetPenalty {p : ℕ} (lam α : ℝ) (β : Fin p → ℝ) : ℝ :=
  lam * ((1 - α) / 2 * (∑ j : Fin p, (β j) ^ 2) + α * (∑ j : Fin p, |β j|))

/-- Definitional unfolding of `elasticNetPenalty`. -/
theorem elasticNetPenalty_def {p : ℕ} (lam α : ℝ) (β : Fin p → ℝ) :
    elasticNetPenalty lam α β =
      lam * ((1 - α) / 2 * (∑ j : Fin p, (β j) ^ 2) + α * (∑ j : Fin p, |β j|)) :=
  rfl

/-- The elastic-net penalty at `β = 0` is zero. -/
@[simp]
theorem elasticNetPenalty_zero {p : ℕ} (lam α : ℝ) :
    elasticNetPenalty lam α (0 : Fin p → ℝ) = 0 := by
  rw [elasticNetPenalty_def]
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero, abs_zero, add_zero]

/-- The elastic-net penalty at `lam = 0` is zero. -/
@[simp]
theorem elasticNetPenalty_zero_lam {p : ℕ} (α : ℝ) (β : Fin p → ℝ) :
    elasticNetPenalty 0 α β = 0 := by
  rw [elasticNetPenalty_def, zero_mul]

/-- The elastic-net penalty is nonnegative when `0 ≤ lam`, `0 ≤ α`, and `α ≤ 1`. -/
theorem elasticNetPenalty_nonneg {p : ℕ} {lam α : ℝ} (hlam : 0 ≤ lam) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (β : Fin p → ℝ) :
    0 ≤ elasticNetPenalty lam α β := by
  rw [elasticNetPenalty_def]
  have h1 : 0 ≤ (1 - α) / 2 := by linarith
  have h2 : 0 ≤ ∑ j : Fin p, (β j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∑ j : Fin p, |β j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  positivity

/-- At `α = 1`, the elastic-net penalty reduces to the pure `ℓ₁` Lasso penalty `lam * ‖β‖₁`. -/
theorem elasticNetPenalty_lasso {p : ℕ} (lam : ℝ) (β : Fin p → ℝ) :
    elasticNetPenalty lam 1 β = lam * ∑ j : Fin p, |β j| := by
  rw [elasticNetPenalty_def]
  ring

/-- At `α = 0`, the elastic-net penalty reduces to the pure `ℓ₂` ridge penalty
`(lam / 2) * ‖β‖₂²`. -/
theorem elasticNetPenalty_ridge {p : ℕ} (lam : ℝ) (β : Fin p → ℝ) :
    elasticNetPenalty lam 0 β = (lam / 2) * ∑ j : Fin p, (β j) ^ 2 := by
  rw [elasticNetPenalty_def]
  ring

/-- Elastic-net penalized GLM objective
`L(β) = -(1 / n) * ℓ(β) + λ * ((1 - α) / 2 * ‖β‖₂² + α * ‖β‖₁)`. -/
noncomputable def elasticNetObj {n p : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β : Fin p → ℝ) : ℝ :=
  -(1 / (n : ℝ)) * glmLogLik M X y β₀ β + elasticNetPenalty lam α β

/-- Definitional unfolding of `elasticNetObj`. -/
theorem elasticNetObj_def {n p : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β : Fin p → ℝ) :
    elasticNetObj M X y lam α β₀ β =
      -(1 / (n : ℝ)) * glmLogLik M X y β₀ β + elasticNetPenalty lam α β :=
  rfl

end Objective

/-! ### Coordinate-Wise Gradient and Hessian -/

section CoordinateDerivatives

/-- First partial derivative `g_j = ∂ℓ / ∂β_j = ∑ i, (y_i - M.meanFn θ_i) / M.dispersion * X_{ij}`
of the canonical GLM log-likelihood with respect to coordinate `j`. -/
noncomputable def coordGrad {n p : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β₀ : ℝ) (β : Fin p → ℝ) (j : Fin p) : ℝ :=
  ∑ i : Fin n, (y i - M.meanFn (linearPredictor X β₀ β i)) / M.dispersion * X i j

/-- Definitional unfolding of `coordGrad`. -/
theorem coordGrad_def {n p : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β₀ : ℝ) (β : Fin p → ℝ) (j : Fin p) :
    coordGrad M X y β₀ β j =
      ∑ i : Fin n, (y i - M.meanFn (linearPredictor X β₀ β i)) / M.dispersion * X i j :=
  rfl

/-- Second partial derivative `h_j = ∂²ℓ / ∂β_j² = -∑ i, M.varFn θ_i / M.dispersion * X_{ij}²`
of the canonical GLM log-likelihood with respect to coordinate `j`. -/
noncomputable def coordHess {n p : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β : Fin p → ℝ) (j : Fin p) : ℝ :=
  -∑ i : Fin n, M.varFn (linearPredictor X β₀ β i) / M.dispersion * (X i j) ^ 2

/-- Definitional unfolding of `coordHess`. -/
theorem coordHess_def {n p : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β : Fin p → ℝ) (j : Fin p) :
    coordHess M X β₀ β j =
      -∑ i : Fin n, M.varFn (linearPredictor X β₀ β i) / M.dispersion * (X i j) ^ 2 :=
  rfl

/-- Differentiating `s ↦ glmLogLik M X y β₀ (Function.update β j s)` at `t` yields
`coordGrad M X y β₀ (Function.update β j t) j`. -/
theorem hasDerivAt_glmLogLik_update {n p : ℕ} {M : CanonicalGLM} (hM : M.IsTwiceDiff)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β₀ : ℝ) (β : Fin p → ℝ)
    (j : Fin p) (t : ℝ) :
    HasDerivAt (fun s ↦ glmLogLik M X y β₀ (Function.update β j s))
      (coordGrad M X y β₀ (Function.update β j t) j) t := by
  have hcum := ((CanonicalGLM.isTwiceDiff_iff M).mp hM).1
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt
        (fun s ↦ (y i * linearPredictor X β₀ (Function.update β j s) i -
          M.cumulant (linearPredictor X β₀ (Function.update β j s) i)) / M.dispersion)
        ((y i - M.meanFn (linearPredictor X β₀ (Function.update β j t) i)) /
          M.dispersion * X i j) t := by
    intro i _
    have hlin := hasDerivAt_linearPredictor_update X β₀ β j i t
    have hy : HasDerivAt (fun s ↦ y i * linearPredictor X β₀ (Function.update β j s) i)
        (y i * X i j) t := hlin.const_mul (y i)
    have hF : HasDerivAt (fun s ↦ M.cumulant (linearPredictor X β₀ (Function.update β j s) i))
        (M.meanFn (linearPredictor X β₀ (Function.update β j t) i) * X i j) t :=
      HasDerivAt.comp t (hcum (linearPredictor X β₀ (Function.update β j t) i)) hlin
    have hdiv := (hy.sub hF).div_const M.dispersion
    have hring :
        (y i * X i j - M.meanFn (linearPredictor X β₀ (Function.update β j t) i) * X i j) /
          M.dispersion =
        (y i - M.meanFn (linearPredictor X β₀ (Function.update β j t) i)) /
          M.dispersion * X i j := by
      ring
    rwa [hring] at hdiv
  have hsum := HasDerivAt.fun_sum hterm
  have hfn :
      (fun s ↦ glmLogLik M X y β₀ (Function.update β j s)) =
        fun s ↦ ∑ i : Fin n,
          (y i * linearPredictor X β₀ (Function.update β j s) i -
            M.cumulant (linearPredictor X β₀ (Function.update β j s) i)) / M.dispersion :=
    funext fun s ↦ glmLogLik_def M X y β₀ (Function.update β j s)
  rw [hfn, coordGrad_def]
  exact hsum

/-- Differentiating `s ↦ glmLogLik M X y β₀ (Function.update β j s)` at `t = β j` yields
`coordGrad M X y β₀ β j`. -/
theorem hasDerivAt_glmLogLik_update_self {n p : ℕ} {M : CanonicalGLM} (hM : M.IsTwiceDiff)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β₀ : ℝ) (β : Fin p → ℝ) (j : Fin p) :
    HasDerivAt (fun s ↦ glmLogLik M X y β₀ (Function.update β j s))
      (coordGrad M X y β₀ β j) (β j) := by
  have h := hasDerivAt_glmLogLik_update hM X y β₀ β j (β j)
  rwa [Function.update_eq_self] at h

/-- Differentiating `s ↦ coordGrad M X y β₀ (Function.update β j s) j` at `t` yields
`coordHess M X β₀ (Function.update β j t) j`. -/
theorem hasDerivAt_coordGrad_update {n p : ℕ} {M : CanonicalGLM} (hM : M.IsTwiceDiff)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β₀ : ℝ) (β : Fin p → ℝ)
    (j : Fin p) (t : ℝ) :
    HasDerivAt (fun s ↦ coordGrad M X y β₀ (Function.update β j s) j)
      (coordHess M X β₀ (Function.update β j t) j) t := by
  have hmean := ((CanonicalGLM.isTwiceDiff_iff M).mp hM).2.1
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt
        (fun s ↦ (y i - M.meanFn (linearPredictor X β₀ (Function.update β j s) i)) /
          M.dispersion * X i j)
        (-(M.varFn (linearPredictor X β₀ (Function.update β j t) i) /
          M.dispersion * (X i j) ^ 2)) t := by
    intro i _
    have hlin := hasDerivAt_linearPredictor_update X β₀ β j i t
    have hm : HasDerivAt (fun s ↦ M.meanFn (linearPredictor X β₀ (Function.update β j s) i))
        (M.varFn (linearPredictor X β₀ (Function.update β j t) i) * X i j) t :=
      HasDerivAt.comp t (hmean (linearPredictor X β₀ (Function.update β j t) i)) hlin
    have hsub : HasDerivAt
        (fun s ↦ y i - M.meanFn (linearPredictor X β₀ (Function.update β j s) i))
        (0 - M.varFn (linearPredictor X β₀ (Function.update β j t) i) * X i j) t :=
      (hasDerivAt_const t (y i)).sub hm
    have hmul := (hsub.div_const M.dispersion).mul_const (X i j)
    have hring :
        (0 - M.varFn (linearPredictor X β₀ (Function.update β j t) i) * X i j) /
          M.dispersion * X i j =
        -(M.varFn (linearPredictor X β₀ (Function.update β j t) i) /
          M.dispersion * (X i j) ^ 2) := by
      ring
    rwa [hring] at hmul
  have hsum := HasDerivAt.fun_sum hterm
  have hfn :
      (fun s ↦ coordGrad M X y β₀ (Function.update β j s) j) =
        fun s ↦ ∑ i : Fin n,
          (y i - M.meanFn (linearPredictor X β₀ (Function.update β j s) i)) /
            M.dispersion * X i j :=
    funext fun s ↦ coordGrad_def M X y β₀ (Function.update β j s) j
  rw [hfn, coordHess_def, ← Finset.sum_neg_distrib]
  exact hsum

/-- Differentiating `s ↦ coordGrad M X y β₀ (Function.update β j s) j` at `t = β j` yields
`coordHess M X β₀ β j`. -/
theorem hasDerivAt_coordGrad_update_self {n p : ℕ} {M : CanonicalGLM} (hM : M.IsTwiceDiff)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β₀ : ℝ) (β : Fin p → ℝ) (j : Fin p) :
    HasDerivAt (fun s ↦ coordGrad M X y β₀ (Function.update β j s) j)
      (coordHess M X β₀ β j) (β j) := by
  have h := hasDerivAt_coordGrad_update hM X y β₀ β j (β j)
  rwa [Function.update_eq_self] at h

/-- The coordinate-wise Hessian `coordHess M X β₀ β j` is nonpositive whenever the variance
function is nonnegative at each observation and `M.dispersion > 0`. -/
theorem coordHess_nonpos {n p : ℕ} {M : CanonicalGLM} (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β : Fin p → ℝ) (j : Fin p)
    (hvar : ∀ i : Fin n, 0 ≤ M.varFn (linearPredictor X β₀ β i))
    (hdisp : 0 < M.dispersion) :
    coordHess M X β₀ β j ≤ 0 := by
  rw [coordHess_def, neg_nonpos]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact mul_nonneg (div_nonneg (hvar i) hdisp.le) (sq_nonneg (X i j))

/-- Under `M.IsTwiceDiff` and global nonnegativity of `M.varFn`, `coordHess M X β₀ β j ≤ 0`. -/
theorem coordHess_nonpos_of_isTwiceDiff {n p : ℕ} {M : CanonicalGLM} (hM : M.IsTwiceDiff)
    (hvar : ∀ θ : ℝ, 0 ≤ M.varFn θ) (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β : Fin p → ℝ) (j : Fin p) :
    coordHess M X β₀ β j ≤ 0 :=
  coordHess_nonpos X β₀ β j (fun _ ↦ hvar _) ((CanonicalGLM.isTwiceDiff_iff M).mp hM).2.2

end CoordinateDerivatives

/-! ### Soft-Thresholding Properties and Coordinate-Descent Surrogate Optimality -/

section CoordinateSurrogate

/-- Positive active branch of scalar soft thresholding: for `0 ≤ γ`, `0 < z`, and `γ < |z|`,
`Real.softThreshold γ z = z - γ`. -/
theorem softThreshold_of_pos_of_lt_abs {γ z : ℝ} (hγ : 0 ≤ γ) (hz : 0 < z) (hlt : γ < |z|) :
    Real.softThreshold γ z = z - γ := by
  rw [abs_of_pos hz] at hlt
  exact Real.softThreshold_of_ge hγ hlt.le

/-- Negative active branch of scalar soft thresholding: for `0 ≤ γ`, `z < 0`, and `γ < |z|`,
`Real.softThreshold γ z = z + γ`. -/
theorem softThreshold_of_neg_of_lt_abs {γ z : ℝ} (hγ : 0 ≤ γ) (hz : z < 0) (hlt : γ < |z|) :
    Real.softThreshold γ z = z + γ := by
  rw [abs_of_neg hz] at hlt
  exact Real.softThreshold_of_le_neg hγ (by linarith)

/-- Three-branch piecewise formula for scalar soft thresholding when `0 ≤ γ`. -/
theorem softThreshold_eq_ite {γ z : ℝ} (hγ : 0 ≤ γ) :
    Real.softThreshold γ z = if γ < |z| then (if 0 < z then z - γ else z + γ) else 0 := by
  split_ifs with hlt hz
  · exact softThreshold_of_pos_of_lt_abs hγ hz hlt
  · have hne : z ≠ 0 := by
      intro hz0
      rw [hz0, abs_zero] at hlt
      linarith
    have hneg : z < 0 := lt_of_le_of_ne (not_lt.mp hz) hne
    exact softThreshold_of_neg_of_lt_abs hγ hneg hlt
  · exact Real.softThreshold_of_abs_le (not_lt.mp hlt)

private lemma max_mul_zero_of_nonneg {c : ℝ} (hc : 0 ≤ c) (a : ℝ) :
    max (c * a) 0 = c * max a 0 := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_left (mul_nonneg hc ha), max_eq_left ha]
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc ha), max_eq_right ha, mul_zero]

/-- Positive homogeneity of scalar soft thresholding: for `0 ≤ c`,
`Real.softThreshold (c * γ) (c * z) = c * Real.softThreshold γ z`. -/
theorem softThreshold_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (γ z : ℝ) :
    Real.softThreshold (c * γ) (c * z) = c * Real.softThreshold γ z := by
  rw [Real.softThreshold_def, Real.softThreshold_def]
  have h1 : c * z - c * γ = c * (z - γ) := by ring
  have h2 : -(c * z) - c * γ = c * (-z - γ) := by ring
  rw [h1, h2, max_mul_zero_of_nonneg hc, max_mul_zero_of_nonneg hc, ← mul_sub]

/-- Division scaling identity for scalar soft thresholding: for `0 < a`,
`Real.softThreshold γ z / a = Real.softThreshold (γ / a) (z / a)`. -/
theorem softThreshold_div_of_pos {a : ℝ} (ha : 0 < a) (γ z : ℝ) :
    Real.softThreshold γ z / a = Real.softThreshold (γ / a) (z / a) := by
  have hmul := softThreshold_mul_of_nonneg ha.le (γ / a) (z / a)
  rw [mul_div_cancel₀ γ ha.ne', mul_div_cancel₀ z ha.ne'] at hmul
  rw [hmul, mul_div_cancel_left₀ _ ha.ne']

/-- Quadratic strong-convexity gap for the weighted scalar `ℓ₁`-penalized quadratic
`u' ↦ (1 / 2) * a * u' ^ 2 - b * u' + γ * |u'|` around `û = Real.softThreshold γ b / a`
when `0 < a` and `0 ≤ γ`. -/
theorem quadL1_gap {a γ : ℝ} (ha : 0 < a) (hγ : 0 ≤ γ) (b u' : ℝ) :
    let uHat := Real.softThreshold γ b / a
    ((1 / 2) * a * uHat ^ 2 - b * uHat + γ * |uHat|) + (1 / 2) * a * (u' - uHat) ^ 2 ≤
      (1 / 2) * a * u' ^ 2 - b * u' + γ * |u'| := by
  intro uHat
  have huHat : uHat = Real.softThreshold (γ / a) (b / a) := softThreshold_div_of_pos ha γ b
  have hprox := Real.proximal_gap_softThreshold (div_nonneg hγ ha.le) (b / a) u'
  rw [← huHat] at hprox
  have hmul := mul_le_mul_of_nonneg_left hprox ha.le
  have hid1 :
      a * ((1 / 2) * (b / a - uHat) ^ 2 + (γ / a) * |uHat| + (1 / 2) * (u' - uHat) ^ 2) =
        ((1 / 2) * a * uHat ^ 2 - b * uHat + γ * |uHat|) + (1 / 2) * a * (u' - uHat) ^ 2 +
          b ^ 2 / (2 * a) := by
    have ha0 : a ≠ 0 := ha.ne'
    field_simp
    ring
  have hid2 :
      a * ((1 / 2) * (b / a - u') ^ 2 + (γ / a) * |u'|) =
        (1 / 2) * a * u' ^ 2 - b * u' + γ * |u'| + b ^ 2 / (2 * a) := by
    have ha0 : a ≠ 0 := ha.ne'
    field_simp
    ring
  rw [hid1, hid2] at hmul
  linarith

/-- Variational characterization of scaled soft thresholding: for `0 < a` and `0 ≤ γ`, `u` is a
global minimizer of `u' ↦ (1 / 2) * a * u' ^ 2 - b * u' + γ * |u'|` over `ℝ` if and only if
`u = Real.softThreshold γ b / a`. -/
theorem quadL1_min_iff_eq_softThreshold {a γ : ℝ} (ha : 0 < a) (hγ : 0 ≤ γ) (b u : ℝ) :
    (∀ u' : ℝ, (1 / 2) * a * u ^ 2 - b * u + γ * |u| ≤
      (1 / 2) * a * u' ^ 2 - b * u' + γ * |u'|) ↔
      u = Real.softThreshold γ b / a := by
  constructor
  · intro hmin
    have h1 := hmin (Real.softThreshold γ b / a)
    have h2 := quadL1_gap ha hγ b u
    have hsq : (u - Real.softThreshold γ b / a) ^ 2 ≤ 0 := by nlinarith
    have hzero : (u - Real.softThreshold γ b / a) ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  · rintro rfl u'
    have hgap := quadL1_gap ha hγ b u'
    have hsq : 0 ≤ (1 / 2) * a * (u' - Real.softThreshold γ b / a) ^ 2 := by positivity
    linarith

/-- Coordinate-wise second-order Taylor surrogate objective around `β` for coordinate `j`:
`-(1 / n) * (ℓ(β) + g_j * (u - β_j) + (1 / 2) * h_j * (u - β_j)²) +`
`λ * ((1 - α) / 2 * u² + α * |u|)`. -/
noncomputable def cdCoordSurrogate {n p : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β : Fin p → ℝ) (j : Fin p) (u : ℝ) : ℝ :=
  -(1 / (n : ℝ)) * (glmLogLik M X y β₀ β + coordGrad M X y β₀ β j * (u - β j) +
    (1 / 2) * coordHess M X β₀ β j * (u - β j) ^ 2) +
    lam * ((1 - α) / 2 * u ^ 2 + α * |u|)

/-- Definitional unfolding of `cdCoordSurrogate`. -/
theorem cdCoordSurrogate_def {n p : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β : Fin p → ℝ) (j : Fin p) (u : ℝ) :
    cdCoordSurrogate M X y lam α β₀ β j u =
      -(1 / (n : ℝ)) * (glmLogLik M X y β₀ β + coordGrad M X y β₀ β j * (u - β j) +
        (1 / 2) * coordHess M X β₀ β j * (u - β j) ^ 2) +
        lam * ((1 - α) / 2 * u ^ 2 + α * |u|) :=
  rfl

/-- Soft-thresholded coordinate descent update rule for coordinate `j`:
`S((1 / n) * g_j - (1 / n) * h_j * β_j, λ * α) / (-(1 / n) * h_j + λ * (1 - α))`. -/
noncomputable def cdCoordUpdate {n p : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β : Fin p → ℝ) (j : Fin p) : ℝ :=
  Real.softThreshold (lam * α)
    ((1 / (n : ℝ)) * coordGrad M X y β₀ β j - (1 / (n : ℝ)) * coordHess M X β₀ β j * β j) /
    (-(1 / (n : ℝ)) * coordHess M X β₀ β j + lam * (1 - α))

/-- Definitional unfolding of `cdCoordUpdate`. -/
theorem cdCoordUpdate_def {n p : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β : Fin p → ℝ) (j : Fin p) :
    cdCoordUpdate M X y lam α β₀ β j =
      Real.softThreshold (lam * α)
        ((1 / (n : ℝ)) * coordGrad M X y β₀ β j - (1 / (n : ℝ)) * coordHess M X β₀ β j * β j) /
        (-(1 / (n : ℝ)) * coordHess M X β₀ β j + lam * (1 - α)) :=
  rfl

/-- Quadratic-plus-`ℓ₁` normal-form expansion of `cdCoordSurrogate`. -/
theorem cdCoordSurrogate_eq_quadL1 {n p : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β : Fin p → ℝ) (j : Fin p) (u : ℝ) :
    cdCoordSurrogate M X y lam α β₀ β j u =
      (1 / 2) * (-(1 / (n : ℝ)) * coordHess M X β₀ β j + lam * (1 - α)) * u ^ 2 -
        ((1 / (n : ℝ)) * coordGrad M X y β₀ β j -
          (1 / (n : ℝ)) * coordHess M X β₀ β j * β j) * u +
        (lam * α) * |u| +
        (-(1 / (n : ℝ)) * (glmLogLik M X y β₀ β - coordGrad M X y β₀ β j * β j +
          (1 / 2) * coordHess M X β₀ β j * (β j) ^ 2)) := by
  rw [cdCoordSurrogate_def]
  ring

/-- Global optimality of the coordinate descent update: when the effective curvature denominator
`-(1 / n) * h_j + λ * (1 - α)` is strictly positive and `0 ≤ λ * α`, `u` globally minimizes
`cdCoordSurrogate M X y lam α β₀ β j` over `ℝ` if and only if
`u = cdCoordUpdate M X y lam α β₀ β j`. -/
theorem cdCoordSurrogate_min_iff_eq_cdCoordUpdate {n p : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ) (β : Fin p → ℝ)
    (j : Fin p) (u : ℝ)
    (hden : 0 < -(1 / (n : ℝ)) * coordHess M X β₀ β j + lam * (1 - α))
    (hγ : 0 ≤ lam * α) :
    (∀ u' : ℝ, cdCoordSurrogate M X y lam α β₀ β j u ≤
      cdCoordSurrogate M X y lam α β₀ β j u') ↔
      u = cdCoordUpdate M X y lam α β₀ β j := by
  have hiff :
      (∀ u' : ℝ, cdCoordSurrogate M X y lam α β₀ β j u ≤
        cdCoordSurrogate M X y lam α β₀ β j u') ↔
        ∀ u' : ℝ,
          (1 / 2) * (-(1 / (n : ℝ)) * coordHess M X β₀ β j + lam * (1 - α)) * u ^ 2 -
            ((1 / (n : ℝ)) * coordGrad M X y β₀ β j -
              (1 / (n : ℝ)) * coordHess M X β₀ β j * β j) * u +
            (lam * α) * |u| ≤
          (1 / 2) * (-(1 / (n : ℝ)) * coordHess M X β₀ β j + lam * (1 - α)) * u' ^ 2 -
            ((1 / (n : ℝ)) * coordGrad M X y β₀ β j -
              (1 / (n : ℝ)) * coordHess M X β₀ β j * β j) * u' +
            (lam * α) * |u'| := by
    refine forall_congr' fun u' ↦ ?_
    rw [cdCoordSurrogate_eq_quadL1, cdCoordSurrogate_eq_quadL1]
    exact add_le_add_iff_right _
  rw [hiff, quadL1_min_iff_eq_softThreshold hden hγ, cdCoordUpdate_def]

/-- Equivalent shifted-iterate form of `cdCoordUpdate`: when the denominator `den` is positive,
`cdCoordUpdate` equals `S(β_j + num / den, (λ * α) / den)` where
`num = (1 / n) * g_j - λ * (1 - α) * β_j`. -/
theorem cdCoordUpdate_eq_softThreshold_shift {n p : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ) (β : Fin p → ℝ)
    (j : Fin p) (hden : 0 < -(1 / (n : ℝ)) * coordHess M X β₀ β j + lam * (1 - α)) :
    let num := (1 / (n : ℝ)) * coordGrad M X y β₀ β j - lam * (1 - α) * β j
    let den := -(1 / (n : ℝ)) * coordHess M X β₀ β j + lam * (1 - α)
    cdCoordUpdate M X y lam α β₀ β j =
      Real.softThreshold ((lam * α) / den) (β j + num / den) := by
  intro num den
  rw [cdCoordUpdate_def, softThreshold_div_of_pos hden]
  congr 1
  have hden0 : den ≠ 0 := hden.ne'
  have hident :
      (1 / (n : ℝ)) * coordGrad M X y β₀ β j - (1 / (n : ℝ)) * coordHess M X β₀ β j * β j =
        β j * den + num := by
    dsimp only [num, den]
    ring
  rw [hident, add_div, mul_div_cancel_right₀ (β j) hden0]

/-- Strict positivity of the coordinate-descent denominator when `0 < lam` and `α < 1` under
nonnegative variance and positive dispersion. -/
theorem cdCoordDenom_pos_of_lt_one {n p : ℕ} {M : CanonicalGLM} (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β : Fin p → ℝ) (j : Fin p) {lam α : ℝ} (hlam : 0 < lam) (hα : α < 1)
    (hvar : ∀ i : Fin n, 0 ≤ M.varFn (linearPredictor X β₀ β i))
    (hdisp : 0 < M.dispersion) :
    0 < -(1 / (n : ℝ)) * coordHess M X β₀ β j + lam * (1 - α) := by
  have hh : coordHess M X β₀ β j ≤ 0 := coordHess_nonpos X β₀ β j hvar hdisp
  have hneg_inv : -(1 / (n : ℝ)) ≤ 0 := neg_nonpos.mpr (by positivity)
  have h1 : 0 ≤ -(1 / (n : ℝ)) * coordHess M X β₀ β j :=
    mul_nonneg_of_nonpos_of_nonpos hneg_inv hh
  have h2 : 0 < lam * (1 - α) := mul_pos hlam (sub_pos.mpr hα)
  linarith

/-- Strict positivity of the coordinate-descent denominator when `0 < n`, `0 ≤ lam`, `α ≤ 1`,
`0 < M.dispersion`, `0 < M.varFn` at all observations, and column `j` of `X` has a nonzero entry.
-/
theorem cdCoordDenom_pos_of_col_ne_zero {n p : ℕ} {M : CanonicalGLM} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin p) ℝ) (β₀ : ℝ) (β : Fin p → ℝ) (j : Fin p) {lam α : ℝ}
    (hlam : 0 ≤ lam) (hα : α ≤ 1)
    (hvar : ∀ i : Fin n, 0 < M.varFn (linearPredictor X β₀ β i))
    (hdisp : 0 < M.dispersion) {i₀ : Fin n} (hx : X i₀ j ≠ 0) :
    0 < -(1 / (n : ℝ)) * coordHess M X β₀ β j + lam * (1 - α) := by
  have hterm_pos :
      0 < M.varFn (linearPredictor X β₀ β i₀) / M.dispersion * (X i₀ j) ^ 2 :=
    mul_pos (div_pos (hvar i₀) hdisp) (sq_pos_of_ne_zero hx)
  have hsum_pos :
      0 < ∑ i : Fin n, M.varFn (linearPredictor X β₀ β i) / M.dispersion * (X i j) ^ 2 := by
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩
    exact mul_nonneg (div_nonneg (hvar i).le hdisp.le) (sq_nonneg (X i j))
  have hh_neg : coordHess M X β₀ β j < 0 := by
    rw [coordHess_def, neg_lt_zero]
    exact hsum_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hneg_inv : -(1 / (n : ℝ)) < 0 := neg_lt_zero.mpr (by positivity)
  have h1 : 0 < -(1 / (n : ℝ)) * coordHess M X β₀ β j :=
    mul_pos_of_neg_of_neg hneg_inv hh_neg
  have h2 : 0 ≤ lam * (1 - α) := mul_nonneg hlam (sub_nonneg.mpr hα)
  linarith

/-- For the Gaussian GLM `gaussianGLM σ` (`σ ≠ 0`), the second-order Taylor log-likelihood
expansion along coordinate `j` is exact, so `cdCoordSurrogate` differs from `elasticNetObj` along
`Function.update β j u` only by the penalty terms on coordinates `k ≠ j`. -/
theorem cdCoordSurrogate_gaussian_eq {n p : ℕ} (σ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β : Fin p → ℝ) (j : Fin p) (u : ℝ) :
    cdCoordSurrogate (gaussianGLM σ) X y lam α β₀ β j u =
      elasticNetObj (gaussianGLM σ) X y lam α β₀ (Function.update β j u) -
        lam * ((1 - α) / 2 * (∑ k ∈ Finset.univ.erase j, (β k) ^ 2) +
          α * (∑ k ∈ Finset.univ.erase j, |β k|)) := by
  have hll :
      glmLogLik (gaussianGLM σ) X y β₀ (Function.update β j u) =
        glmLogLik (gaussianGLM σ) X y β₀ β +
          coordGrad (gaussianGLM σ) X y β₀ β j * (u - β j) +
          (1 / 2) * coordHess (gaussianGLM σ) X β₀ β j * (u - β j) ^ 2 := by
    rw [glmLogLik_def, glmLogLik_def, coordGrad_def, coordHess_def]
    simp only [gaussianGLM_cumulant, gaussianGLM_meanFn, gaussianGLM_varFn,
      gaussianGLM_dispersion, linearPredictor_update]
    have hsum1 :
        (∑ i : Fin n, (y i - linearPredictor X β₀ β i) / σ ^ 2 * X i j) * (u - β j) =
          ∑ i : Fin n, (y i - linearPredictor X β₀ β i) * X i j * (u - β j) / σ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hsum2 :
        (1 / 2) * (-∑ i : Fin n, 1 / σ ^ 2 * (X i j) ^ 2) * (u - β j) ^ 2 =
          ∑ i : Fin n, (-(1 / 2) * (X i j) ^ 2 * (u - β j) ^ 2) / σ ^ 2 := by
      rw [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum1, hsum2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hl2 :
      (∑ k : Fin p, (Function.update β j u k) ^ 2) =
        u ^ 2 + ∑ k ∈ Finset.univ.erase j, (β k) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (Function.update β j u k) ^ 2)
        (Finset.mem_univ j), Function.update_self]
    refine congrArg (u ^ 2 + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hl1 :
      (∑ k : Fin p, |Function.update β j u k|) =
        |u| + ∑ k ∈ Finset.univ.erase j, |β k| := by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ |Function.update β j u k|)
        (Finset.mem_univ j), Function.update_self]
    refine congrArg (|u| + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [cdCoordSurrogate_def, elasticNetObj_def, elasticNetPenalty_def, hll, hl2, hl1]
  ring

end CoordinateSurrogate

/-! ### GLM Deviance, Null Deviance, and Log-Likelihood Specializations -/

section Deviance

/-- Saturated canonical GLM log-likelihood `ℓ_sat = ∑ i, (y_i * θ_sat_i - F(θ_sat_i)) / d(τ)`
evaluated at saturated natural parameters `θ_sat`. -/
noncomputable def glmSatLogLik {n : ℕ} (M : CanonicalGLM) (y θ_sat : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (y i * θ_sat i - M.cumulant (θ_sat i)) / M.dispersion

/-- Definitional unfolding of `glmSatLogLik`. -/
theorem glmSatLogLik_def {n : ℕ} (M : CanonicalGLM) (y θ_sat : Fin n → ℝ) :
    glmSatLogLik M y θ_sat =
      ∑ i : Fin n, (y i * θ_sat i - M.cumulant (θ_sat i)) / M.dispersion :=
  rfl

/-- GLM deviance `Deviance = -2 * (ℓ(β) - ℓ_sat)`. -/
noncomputable def glmDeviance {n p : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β₀ : ℝ) (β : Fin p → ℝ) (θ_sat : Fin n → ℝ) : ℝ :=
  -2 * (glmLogLik M X y β₀ β - glmSatLogLik M y θ_sat)

/-- Definitional unfolding of `glmDeviance`. -/
theorem glmDeviance_def {n p : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β₀ : ℝ) (β : Fin p → ℝ) (θ_sat : Fin n → ℝ) :
    glmDeviance M X y β₀ β θ_sat =
      -2 * (glmLogLik M X y β₀ β - glmSatLogLik M y θ_sat) :=
  rfl

/-- Null (intercept-only) canonical GLM log-likelihood
`ℓ_null = ∑ i, (y_i * θ₀ - F(θ₀)) / d(τ)` at intercept natural parameter `θ₀`. -/
noncomputable def glmNullLogLik {n : ℕ} (M : CanonicalGLM) (y : Fin n → ℝ) (θ₀ : ℝ) : ℝ :=
  ∑ i : Fin n, (y i * θ₀ - M.cumulant θ₀) / M.dispersion

/-- Definitional unfolding of `glmNullLogLik`. -/
theorem glmNullLogLik_def {n : ℕ} (M : CanonicalGLM) (y : Fin n → ℝ) (θ₀ : ℝ) :
    glmNullLogLik M y θ₀ = ∑ i : Fin n, (y i * θ₀ - M.cumulant θ₀) / M.dispersion :=
  rfl

/-- GLM null deviance `NullDeviance = -2 * (ℓ_null - ℓ_sat)`. -/
noncomputable def glmNullDeviance {n : ℕ} (M : CanonicalGLM) (y : Fin n → ℝ)
    (θ₀ : ℝ) (θ_sat : Fin n → ℝ) : ℝ :=
  -2 * (glmNullLogLik M y θ₀ - glmSatLogLik M y θ_sat)

/-- Definitional unfolding of `glmNullDeviance`. -/
theorem glmNullDeviance_def {n : ℕ} (M : CanonicalGLM) (y : Fin n → ℝ)
    (θ₀ : ℝ) (θ_sat : Fin n → ℝ) :
    glmNullDeviance M y θ₀ θ_sat =
      -2 * (glmNullLogLik M y θ₀ - glmSatLogLik M y θ_sat) :=
  rfl

/-- At `β = 0` and `β₀ = θ₀`, `glmDeviance` coincides with `glmNullDeviance`. -/
theorem glmDeviance_zero_eq_glmNullDeviance {n p : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (θ₀ : ℝ) (θ_sat : Fin n → ℝ) :
    glmDeviance M X y θ₀ 0 θ_sat = glmNullDeviance M y θ₀ θ_sat := by
  rw [glmDeviance_def, glmNullDeviance_def, glmLogLik_def, glmNullLogLik_def]
  simp only [linearPredictor_zero]

/-- Under `M.IsTwiceDiff` and `∀ θ, 0 ≤ M.varFn θ`, `M.cumulant` is globally convex on `ℝ`. -/
theorem convexOn_univ_cumulant_of_isTwiceDiff {M : CanonicalGLM} (hM : M.IsTwiceDiff)
    (hvar : ∀ θ : ℝ, 0 ≤ M.varFn θ) :
    ConvexOn ℝ Set.univ M.cumulant := by
  obtain ⟨hcum, hmean, _⟩ := (CanonicalGLM.isTwiceDiff_iff M).mp hM
  have hf' : Differentiable ℝ M.cumulant := fun θ ↦ (hcum θ).differentiableAt
  have hderiv : deriv M.cumulant = M.meanFn := funext fun θ ↦ (hcum θ).deriv
  have hf'' : Differentiable ℝ (deriv M.cumulant) := by
    rw [hderiv]
    exact fun θ ↦ (hmean θ).differentiableAt
  refine convexOn_univ_of_deriv2_nonneg hf' hf'' fun θ ↦ ?_
  change 0 ≤ deriv (deriv M.cumulant) θ
  rw [hderiv, (hmean θ).deriv]
  exact hvar θ

/-- First-order convexity inequality for `M.cumulant`: for all `x, y : ℝ`,
`M.meanFn x * (y - x) ≤ M.cumulant y - M.cumulant x`. -/
theorem cumulant_sub_ge_meanFn_mul {M : CanonicalGLM} (hM : M.IsTwiceDiff)
    (hvar : ∀ θ : ℝ, 0 ≤ M.varFn θ) (x y : ℝ) :
    M.meanFn x * (y - x) ≤ M.cumulant y - M.cumulant x := by
  have hcvx := convexOn_univ_cumulant_of_isTwiceDiff hM hvar
  have hcum := ((CanonicalGLM.isTwiceDiff_iff M).mp hM).1
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have h := hcvx.le_slope_of_hasDerivAt (Set.mem_univ x) (Set.mem_univ y) hxy (hcum x)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at h
    exact h
  · rw [sub_self, mul_zero, sub_self]
  · have h := hcvx.slope_le_of_hasDerivAt (Set.mem_univ y) (Set.mem_univ x) hyx (hcum x)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hyx)] at h
    linarith

/-- Nonnegativity of GLM deviance: when `M.IsTwiceDiff`, `∀ θ, 0 ≤ M.varFn θ`, and `θ_sat`
satisfies `M.meanFn (θ_sat i) = y i` for every observation `i`, `0 ≤ glmDeviance M X y β₀ β θ_sat`.
-/
theorem glmDeviance_nonneg {n p : ℕ} {M : CanonicalGLM} (hM : M.IsTwiceDiff)
    (hvar : ∀ θ : ℝ, 0 ≤ M.varFn θ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β₀ : ℝ) (β : Fin p → ℝ) (θ_sat : Fin n → ℝ)
    (hsat : ∀ i : Fin n, M.meanFn (θ_sat i) = y i) :
    0 ≤ glmDeviance M X y β₀ β θ_sat := by
  have hd : 0 < M.dispersion := ((CanonicalGLM.isTwiceDiff_iff M).mp hM).2.2
  rw [glmDeviance_def, glmLogLik_def, glmSatLogLik_def]
  have hle :
      (∑ i : Fin n,
          (y i * linearPredictor X β₀ β i - M.cumulant (linearPredictor X β₀ β i)) /
            M.dispersion) ≤
        ∑ i : Fin n, (y i * θ_sat i - M.cumulant (θ_sat i)) / M.dispersion := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine div_le_div_of_nonneg_right ?_ hd.le
    have hconv := cumulant_sub_ge_meanFn_mul hM hvar (θ_sat i) (linearPredictor X β₀ β i)
    rw [hsat i] at hconv
    linarith
  linarith

/-- Nonnegativity of GLM null deviance: when `M.IsTwiceDiff`, `∀ θ, 0 ≤ M.varFn θ`, and `θ_sat`
satisfies `M.meanFn (θ_sat i) = y i` for every observation `i`,
`0 ≤ glmNullDeviance M y θ₀ θ_sat` for every intercept natural parameter `θ₀`. -/
theorem glmNullDeviance_nonneg {n : ℕ} {M : CanonicalGLM} (hM : M.IsTwiceDiff)
    (hvar : ∀ θ : ℝ, 0 ≤ M.varFn θ) (y : Fin n → ℝ) (θ₀ : ℝ) (θ_sat : Fin n → ℝ)
    (hsat : ∀ i : Fin n, M.meanFn (θ_sat i) = y i) :
    0 ≤ glmNullDeviance M y θ₀ θ_sat := by
  have hd : 0 < M.dispersion := ((CanonicalGLM.isTwiceDiff_iff M).mp hM).2.2
  rw [glmNullDeviance_def, glmNullLogLik_def, glmSatLogLik_def]
  have hle :
      (∑ i : Fin n, (y i * θ₀ - M.cumulant θ₀) / M.dispersion) ≤
        ∑ i : Fin n, (y i * θ_sat i - M.cumulant (θ_sat i)) / M.dispersion := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine div_le_div_of_nonneg_right ?_ hd.le
    have hconv := cumulant_sub_ge_meanFn_mul hM hvar (θ_sat i) θ₀
    rw [hsat i] at hconv
    linarith
  linarith

/-- When `M.HasLink link meanDom` and the sample mean `yBar = (1 / n) * ∑ i, y i` lies in
`meanDom`, setting `θ₀ = link yBar` satisfies `M.meanFn θ₀ = yBar` and globally maximizes the
null log-likelihood `glmNullLogLik M y` over `ℝ`. -/
theorem glmNullLogLik_isMaxOn_link_mean {n : ℕ} {M : CanonicalGLM} (hM : M.IsTwiceDiff)
    (hvar : ∀ θ : ℝ, 0 ≤ M.varFn θ) (hn : 0 < n) {link : ℝ → ℝ} {meanDom : Set ℝ}
    (hlink : M.HasLink link meanDom) (y : Fin n → ℝ)
    (hy : (1 / (n : ℝ)) * ∑ i : Fin n, y i ∈ meanDom) :
    let θ₀ := link ((1 / (n : ℝ)) * ∑ i : Fin n, y i)
    M.meanFn θ₀ = (1 / (n : ℝ)) * ∑ i : Fin n, y i ∧
      ∀ θ : ℝ, glmNullLogLik M y θ ≤ glmNullLogLik M y θ₀ := by
  intro θ₀
  have hmean_eq : M.meanFn θ₀ = (1 / (n : ℝ)) * ∑ i : Fin n, y i :=
    ((CanonicalGLM.hasLink_iff M link meanDom).mp hlink).2 _ hy
  refine ⟨hmean_eq, fun θ ↦ ?_⟩
  have hd : 0 < M.dispersion := ((CanonicalGLM.isTwiceDiff_iff M).mp hM).2.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_y : ∑ i : Fin n, y i = (n : ℝ) * M.meanFn θ₀ := by
    rw [hmean_eq]
    field_simp
  rw [glmNullLogLik_def, glmNullLogLik_def]
  have hconv := cumulant_sub_ge_meanFn_mul hM hvar θ₀ θ
  have h1 :
      (∑ i : Fin n, (y i * θ - M.cumulant θ) / M.dispersion) =
        ((∑ i : Fin n, y i) * θ - (n : ℝ) * M.cumulant θ) / M.dispersion := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 :
      (∑ i : Fin n, (y i * θ₀ - M.cumulant θ₀) / M.dispersion) =
        ((∑ i : Fin n, y i) * θ₀ - (n : ℝ) * M.cumulant θ₀) / M.dispersion := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1, h2, hsum_y]
  refine div_le_div_of_nonneg_right ?_ hd.le
  nlinarith

/-- Logistic regression log-likelihood specialization: for `bernoulliGLM` and predicted
probabilities `p_i = Real.sigmoid (linearPredictor X β₀ β i)`,
`glmLogLik bernoulliGLM X y β₀ β = ∑ i, (y_i * Real.log (p_i) + (1 - y_i) * Real.log (1 - p_i))`.
-/
theorem bernoulliGLM_glmLogLik {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β₀ : ℝ) (β : Fin p → ℝ) :
    glmLogLik bernoulliGLM X y β₀ β =
      ∑ i : Fin n,
        (y i * Real.log (Real.sigmoid (linearPredictor X β₀ β i)) +
          (1 - y i) * Real.log (1 - Real.sigmoid (linearPredictor X β₀ β i))) := by
  rw [glmLogLik_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set θ := linearPredictor X β₀ β i
  rw [bernoulliGLM_cumulant, bernoulliGLM_dispersion, div_one]
  have hexp_pos : 0 < Real.exp θ := Real.exp_pos θ
  have hden_pos : 0 < 1 + Real.exp θ := by linarith
  have hsig : Real.sigmoid θ = Real.exp θ / (1 + Real.exp θ) := by
    rw [← bernoulliGLM_meanFn_eq_sigmoid, bernoulliGLM_meanFn]
  have h1msig : 1 - Real.sigmoid θ = 1 / (1 + Real.exp θ) := by
    rw [hsig]
    field_simp
    ring
  rw [h1msig, hsig, Real.log_div hexp_pos.ne' hden_pos.ne', Real.log_exp,
    Real.log_div one_ne_zero hden_pos.ne', Real.log_one, zero_sub]
  ring

/-- Poisson regression log-likelihood specialization (up to the `-∑ i, log (y_i!)` constant):
for `poissonGLM` and predicted means `μ_i = Real.exp (linearPredictor X β₀ β i)`,
`glmLogLik poissonGLM X y β₀ β = ∑ i, (y_i * Real.log (μ_i) - μ_i)`. -/
theorem poissonGLM_glmLogLik {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β₀ : ℝ) (β : Fin p → ℝ) :
    glmLogLik poissonGLM X y β₀ β =
      ∑ i : Fin n,
        (y i * Real.log (Real.exp (linearPredictor X β₀ β i)) -
          Real.exp (linearPredictor X β₀ β i)) := by
  rw [glmLogLik_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [poissonGLM_cumulant, poissonGLM_dispersion, div_one, Real.log_exp]

end Deviance

/-! ### Global Convexity and KKT Optimality Conditions -/

section ConvexityAndKKT

/-- Under `M.IsTwiceDiff` and `∀ θ, 0 ≤ M.varFn θ`, the negated GLM log-likelihood
`β ↦ -glmLogLik M X y β₀ β` is convex on `Set.univ`. -/
theorem convexOn_univ_neg_glmLogLik {n p : ℕ} {M : CanonicalGLM} (hM : M.IsTwiceDiff)
    (hvar : ∀ θ : ℝ, 0 ≤ M.varFn θ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β₀ : ℝ) :
    ConvexOn ℝ Set.univ (fun β : Fin p → ℝ ↦ -glmLogLik M X y β₀ β) := by
  have hcvx := convexOn_univ_cumulant_of_isTwiceDiff hM hvar
  have hd : 0 < M.dispersion := ((CanonicalGLM.isTwiceDiff_iff M).mp hM).2.2
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [glmLogLik_def, glmLogLik_def, glmLogLik_def]
  simp only [smul_eq_mul, ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlin :
      linearPredictor X β₀ (a • β₁ + b • β₂) i =
        a * linearPredictor X β₀ β₁ i + b * linearPredictor X β₀ β₂ i := by
    rw [linearPredictor_apply, linearPredictor_apply, linearPredictor_apply,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    calc
      β₀ + (a * (X *ᵥ β₁) i + b * (X *ᵥ β₂) i)
          = (a + b) * β₀ + (a * (X *ᵥ β₁) i + b * (X *ᵥ β₂) i) := by rw [hab, one_mul]
      _ = a * (β₀ + (X *ᵥ β₁) i) + b * (β₀ + (X *ᵥ β₂) i) := by ring
  have hcum_ineq := hcvx.2 (Set.mem_univ (linearPredictor X β₀ β₁ i))
    (Set.mem_univ (linearPredictor X β₀ β₂ i)) ha hb hab
  simp only [smul_eq_mul] at hcum_ineq
  rw [hlin]
  have hd0 : M.dispersion ≠ 0 := hd.ne'
  have hnum :
      -(y i * (a * linearPredictor X β₀ β₁ i + b * linearPredictor X β₀ β₂ i) -
          M.cumulant (a * linearPredictor X β₀ β₁ i + b * linearPredictor X β₀ β₂ i)) ≤
        -(y i * (a * linearPredictor X β₀ β₁ i + b * linearPredictor X β₀ β₂ i) -
          (a * M.cumulant (linearPredictor X β₀ β₁ i) +
            b * M.cumulant (linearPredictor X β₀ β₂ i))) := by
    linarith
  calc
    -((y i * (a * linearPredictor X β₀ β₁ i + b * linearPredictor X β₀ β₂ i) -
        M.cumulant (a * linearPredictor X β₀ β₁ i + b * linearPredictor X β₀ β₂ i)) /
        M.dispersion)
      = -(y i * (a * linearPredictor X β₀ β₁ i + b * linearPredictor X β₀ β₂ i) -
          M.cumulant (a * linearPredictor X β₀ β₁ i + b * linearPredictor X β₀ β₂ i)) /
          M.dispersion := by rw [neg_div]
    _ ≤ -(y i * (a * linearPredictor X β₀ β₁ i + b * linearPredictor X β₀ β₂ i) -
          (a * M.cumulant (linearPredictor X β₀ β₁ i) +
            b * M.cumulant (linearPredictor X β₀ β₂ i))) / M.dispersion :=
        div_le_div_of_nonneg_right hnum hd.le
    _ = a * -((y i * linearPredictor X β₀ β₁ i - M.cumulant (linearPredictor X β₀ β₁ i)) /
          M.dispersion) +
        b * -((y i * linearPredictor X β₀ β₂ i - M.cumulant (linearPredictor X β₀ β₂ i)) /
          M.dispersion) := by
        field_simp
        ring

/-- For `0 ≤ lam`, `0 ≤ α`, and `α ≤ 1`, the elastic-net penalty `elasticNetPenalty lam α`
is convex on `Set.univ`. -/
theorem convexOn_univ_elasticNetPenalty {p : ℕ} {lam α : ℝ} (hlam : 0 ≤ lam)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ConvexOn ℝ Set.univ (elasticNetPenalty lam α : (Fin p → ℝ) → ℝ) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  rw [elasticNetPenalty_def, elasticNetPenalty_def, elasticNetPenalty_def]
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hl2 :
      (∑ j : Fin p, (a * β₁ j + b * β₂ j) ^ 2) ≤
        a * (∑ j : Fin p, (β₁ j) ^ 2) + b * (∑ j : Fin p, (β₂ j) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsq : 0 ≤ a * b * (β₁ j - β₂ j) ^ 2 := by positivity
    calc
      (a * β₁ j + b * β₂ j) ^ 2
          ≤ (a * β₁ j + b * β₂ j) ^ 2 + a * b * (β₁ j - β₂ j) ^ 2 := by linarith
      _ = (a + b) * (a * (β₁ j) ^ 2 + b * (β₂ j) ^ 2) := by ring
      _ = a * (β₁ j) ^ 2 + b * (β₂ j) ^ 2 := by rw [hab, one_mul]
  have hl1 :
      (∑ j : Fin p, |a * β₁ j + b * β₂ j|) ≤
        a * (∑ j : Fin p, |β₁ j|) + b * (∑ j : Fin p, |β₂ j|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc
      |a * β₁ j + b * β₂ j|
          ≤ |a * β₁ j| + |b * β₂ j| := abs_add_le _ _
      _ = |a| * |β₁ j| + |b| * |β₂ j| := by rw [abs_mul, abs_mul]
      _ = a * |β₁ j| + b * |β₂ j| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
  have h1α : 0 ≤ (1 - α) / 2 := by linarith
  have hcomb :
      (1 - α) / 2 * (∑ j : Fin p, (a * β₁ j + b * β₂ j) ^ 2) +
          α * (∑ j : Fin p, |a * β₁ j + b * β₂ j|) ≤
        a * ((1 - α) / 2 * (∑ j : Fin p, (β₁ j) ^ 2) + α * (∑ j : Fin p, |β₁ j|)) +
          b * ((1 - α) / 2 * (∑ j : Fin p, (β₂ j) ^ 2) + α * (∑ j : Fin p, |β₂ j|)) := by
    calc
      (1 - α) / 2 * (∑ j : Fin p, (a * β₁ j + b * β₂ j) ^ 2) +
          α * (∑ j : Fin p, |a * β₁ j + b * β₂ j|)
        ≤ (1 - α) / 2 * (a * (∑ j : Fin p, (β₁ j) ^ 2) + b * (∑ j : Fin p, (β₂ j) ^ 2)) +
            α * (a * (∑ j : Fin p, |β₁ j|) + b * (∑ j : Fin p, |β₂ j|)) :=
          add_le_add (mul_le_mul_of_nonneg_left hl2 h1α) (mul_le_mul_of_nonneg_left hl1 hα0)
      _ = a * ((1 - α) / 2 * (∑ j : Fin p, (β₁ j) ^ 2) + α * (∑ j : Fin p, |β₁ j|)) +
            b * ((1 - α) / 2 * (∑ j : Fin p, (β₂ j) ^ 2) + α * (∑ j : Fin p, |β₂ j|)) := by
          ring
  calc
    lam * ((1 - α) / 2 * (∑ j : Fin p, (a * β₁ j + b * β₂ j) ^ 2) +
        α * (∑ j : Fin p, |a * β₁ j + b * β₂ j|))
      ≤ lam * (a * ((1 - α) / 2 * (∑ j : Fin p, (β₁ j) ^ 2) + α * (∑ j : Fin p, |β₁ j|)) +
          b * ((1 - α) / 2 * (∑ j : Fin p, (β₂ j) ^ 2) + α * (∑ j : Fin p, |β₂ j|))) :=
        mul_le_mul_of_nonneg_left hcomb hlam
    _ = a * (lam * ((1 - α) / 2 * (∑ j : Fin p, (β₁ j) ^ 2) + α * (∑ j : Fin p, |β₁ j|))) +
          b * (lam * ((1 - α) / 2 * (∑ j : Fin p, (β₂ j) ^ 2) + α * (∑ j : Fin p, |β₂ j|))) := by
        ring

/-- Global convexity of the elastic-net GLM objective `elasticNetObj M X y lam α β₀` on `Set.univ`
when `M.IsTwiceDiff`, `∀ θ, 0 ≤ M.varFn θ`, `0 < n`, `0 ≤ lam`, `0 ≤ α`, and `α ≤ 1`. -/
theorem convexOn_univ_elasticNetObj {n p : ℕ} {M : CanonicalGLM} (hM : M.IsTwiceDiff)
    (hvar : ∀ θ : ℝ, 0 ≤ M.varFn θ) (hn : 0 < n) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) {lam α : ℝ} (hlam : 0 ≤ lam) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (β₀ : ℝ) :
    ConvexOn ℝ Set.univ (elasticNetObj M X y lam α β₀) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hinv_nonneg : 0 ≤ 1 / (n : ℝ) := div_nonneg zero_le_one hn_pos.le
  have hloss :
      ConvexOn ℝ Set.univ (fun β : Fin p → ℝ ↦ -(1 / (n : ℝ)) * glmLogLik M X y β₀ β) := by
    have h1 := (convexOn_univ_neg_glmLogLik hM hvar X y β₀).smul hinv_nonneg
    refine h1.congr fun β _ ↦ ?_
    simp only [smul_eq_mul]
    ring
  have hpen := convexOn_univ_elasticNetPenalty (p := p) hlam hα0 hα1
  exact hloss.add hpen

/-- Coordinate-wise Karush-Kuhn-Tucker (KKT) stationarity condition for the elastic-net penalized
GLM objective `elasticNetObj M X y lam α β₀` at `β`: for every coordinate `j`, there exists an
`ℓ₁` subgradient `s ∈ [-1, 1]` satisfying `s * β j = |β j|` and
`-(1 / n) * g_j + λ * (1 - α) * β_j + λ * α * s = 0`. -/
def IsElasticNetKKT {n p : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β : Fin p → ℝ) : Prop :=
  ∀ j : Fin p, ∃ s : ℝ, |s| ≤ 1 ∧ s * β j = |β j| ∧
    -(1 / (n : ℝ)) * coordGrad M X y β₀ β j + lam * (1 - α) * β j + lam * α * s = 0

/-- Definitional unfolding of `IsElasticNetKKT`. -/
theorem isElasticNetKKT_def {n p : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β : Fin p → ℝ) :
    IsElasticNetKKT M X y lam α β₀ β =
      (∀ j : Fin p, ∃ s : ℝ, |s| ≤ 1 ∧ s * β j = |β j| ∧
        -(1 / (n : ℝ)) * coordGrad M X y β₀ β j + lam * (1 - α) * β j + lam * α * s = 0) :=
  rfl

/-- Logical characterization of `IsElasticNetKKT`. -/
theorem isElasticNetKKT_iff {n p : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β : Fin p → ℝ) :
    IsElasticNetKKT M X y lam α β₀ β ↔
      ∀ j : Fin p, ∃ s : ℝ, |s| ≤ 1 ∧ s * β j = |β j| ∧
        -(1 / (n : ℝ)) * coordGrad M X y β₀ β j + lam * (1 - α) * β j + lam * α * s = 0 :=
  Iff.rfl

/-- At a zero coordinate `β j = 0` with `0 ≤ lam * α`, the coordinate-wise KKT stationarity
condition holds if and only if `|(1 / n) * coordGrad M X y β₀ β j| ≤ lam * α`. -/
theorem isElasticNetKKT_zero_coord_iff {n p : ℕ} {M : CanonicalGLM}
    {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {lam α β₀ : ℝ}
    {β : Fin p → ℝ} {j : Fin p} (hγ : 0 ≤ lam * α) (hβj : β j = 0) :
    (∃ s : ℝ, |s| ≤ 1 ∧ s * β j = |β j| ∧
      -(1 / (n : ℝ)) * coordGrad M X y β₀ β j + lam * (1 - α) * β j + lam * α * s = 0) ↔
      |(1 / (n : ℝ)) * coordGrad M X y β₀ β j| ≤ lam * α := by
  rw [hβj]
  constructor
  · rintro ⟨s, hs1, _, heq⟩
    have hg : (1 / (n : ℝ)) * coordGrad M X y β₀ β j = (lam * α) * s := by linarith
    rw [hg, abs_mul, abs_of_nonneg hγ]
    calc
      lam * α * |s| ≤ lam * α * 1 := mul_le_mul_of_nonneg_left hs1 hγ
      _ = lam * α := mul_one _
  · intro hle
    rcases eq_or_lt_of_le hγ with hγ0 | hγ_pos
    · rw [← hγ0] at hle ⊢
      have hg0 : (1 / (n : ℝ)) * coordGrad M X y β₀ β j = 0 :=
        abs_nonpos_iff.mp hle
      refine ⟨0, by norm_num, by simp, ?_⟩
      linarith
    · refine ⟨((1 / (n : ℝ)) * coordGrad M X y β₀ β j) / (lam * α), ?_, by simp, ?_⟩
      · rw [abs_div, abs_of_pos hγ_pos]
        exact (div_le_one hγ_pos).mpr hle
      · have hcancel :
            lam * α * (((1 / (n : ℝ)) * coordGrad M X y β₀ β j) / (lam * α)) =
              (1 / (n : ℝ)) * coordGrad M X y β₀ β j :=
          mul_div_cancel₀ _ hγ_pos.ne'
        linarith

/-- At `β = 0` with `0 ≤ lam * α`, `IsElasticNetKKT` holds if and only if
`|(1 / n) * coordGrad M X y β₀ 0 j| ≤ lam * α` for every coordinate `j`. -/
theorem isElasticNetKKT_zero_iff {n p : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ) (hγ : 0 ≤ lam * α) :
    IsElasticNetKKT M X y lam α β₀ 0 ↔
      ∀ j : Fin p, |(1 / (n : ℝ)) * coordGrad M X y β₀ 0 j| ≤ lam * α := by
  rw [isElasticNetKKT_iff]
  exact forall_congr' fun j ↦ isElasticNetKKT_zero_coord_iff hγ rfl

/-- Zero-solution KKT threshold condition: at `β = 0`, KKT stationarity holds whenever
`|(1 / n) * coordGrad M X y β₀ 0 j| ≤ lam * α` for all `j : Fin p`. -/
theorem isElasticNetKKT_zero_of_ge_lambdaMax {n p : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (hmax : ∀ j : Fin p, |(1 / (n : ℝ)) * coordGrad M X y β₀ 0 j| ≤ lam * α) :
    IsElasticNetKKT M X y lam α β₀ 0 := by
  intro j
  have hγ : 0 ≤ lam * α := (abs_nonneg _).trans (hmax j)
  exact (isElasticNetKKT_zero_coord_iff hγ rfl).mpr (hmax j)

/-- Sufficiency of KKT stationarity for global optimality: under `M.IsTwiceDiff`,
`∀ θ, 0 ≤ M.varFn θ`, `0 ≤ lam`, `0 ≤ α`, and `α ≤ 1`, any `β` satisfying
`IsElasticNetKKT M X y lam α β₀ β` is a global minimizer of `elasticNetObj M X y lam α β₀` on
`Set.univ`. -/
theorem isMinOn_elasticNetObj_of_isElasticNetKKT {n p : ℕ} {M : CanonicalGLM}
    (hM : M.IsTwiceDiff) (hvar : ∀ θ : ℝ, 0 ≤ M.varFn θ)
    {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {lam α β₀ : ℝ}
    (hlam : 0 ≤ lam) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {β : Fin p → ℝ}
    (hkkt : IsElasticNetKKT M X y lam α β₀ β) :
    IsMinOn (elasticNetObj M X y lam α β₀) Set.univ β := by
  rw [isMinOn_univ_iff]
  intro β'
  have hd : 0 < M.dispersion := ((CanonicalGLM.isTwiceDiff_iff M).mp hM).2.2
  have hn_nonneg : 0 ≤ 1 / (n : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg n)
  choose s hs1 hsβ hstat using (isElasticNetKKT_iff M X y lam α β₀ β).mp hkkt
  have hll_diff :
      -(1 / (n : ℝ)) * glmLogLik M X y β₀ β' - (-(1 / (n : ℝ)) * glmLogLik M X y β₀ β) ≥
        -(1 / (n : ℝ)) * ∑ j : Fin p, coordGrad M X y β₀ β j * (β' j - β j) := by
    have hsum_i :
        glmLogLik M X y β₀ β' - glmLogLik M X y β₀ β ≤
          ∑ j : Fin p, coordGrad M X y β₀ β j * (β' j - β j) := by
      have hswap :
          (∑ j : Fin p, coordGrad M X y β₀ β j * (β' j - β j)) =
            ∑ i : Fin n,
              (y i - M.meanFn (linearPredictor X β₀ β i)) / M.dispersion *
                (linearPredictor X β₀ β' i - linearPredictor X β₀ β i) := by
        simp_rw [coordGrad_def, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [linearPredictor_sub, Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Pi.sub_apply]
        ring
      rw [hswap, glmLogLik_def, glmLogLik_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hconv := cumulant_sub_ge_meanFn_mul hM hvar
        (linearPredictor X β₀ β i) (linearPredictor X β₀ β' i)
      have hnum :
          (y i * linearPredictor X β₀ β' i - M.cumulant (linearPredictor X β₀ β' i)) -
            (y i * linearPredictor X β₀ β i - M.cumulant (linearPredictor X β₀ β i)) ≤
          (y i - M.meanFn (linearPredictor X β₀ β i)) *
            (linearPredictor X β₀ β' i - linearPredictor X β₀ β i) := by
        linarith
      calc
        (y i * linearPredictor X β₀ β' i - M.cumulant (linearPredictor X β₀ β' i)) /
            M.dispersion -
          (y i * linearPredictor X β₀ β i - M.cumulant (linearPredictor X β₀ β i)) /
            M.dispersion
          = ((y i * linearPredictor X β₀ β' i - M.cumulant (linearPredictor X β₀ β' i)) -
              (y i * linearPredictor X β₀ β i - M.cumulant (linearPredictor X β₀ β i))) /
              M.dispersion := by rw [← sub_div]
        _ ≤ ((y i - M.meanFn (linearPredictor X β₀ β i)) *
              (linearPredictor X β₀ β' i - linearPredictor X β₀ β i)) / M.dispersion :=
            div_le_div_of_nonneg_right hnum hd.le
        _ = (y i - M.meanFn (linearPredictor X β₀ β i)) / M.dispersion *
              (linearPredictor X β₀ β' i - linearPredictor X β₀ β i) := by ring
    have hmul := mul_le_mul_of_nonneg_left hsum_i hn_nonneg
    linarith
  have hpen_diff :
      elasticNetPenalty lam α β' - elasticNetPenalty lam α β ≥
        ∑ j : Fin p, (lam * (1 - α) * β j + lam * α * s j) * (β' j - β j) := by
    rw [elasticNetPenalty_def, elasticNetPenalty_def]
    have h1α : 0 ≤ lam * (1 - α) := mul_nonneg hlam (sub_nonneg.mpr hα1)
    have hγα : 0 ≤ lam * α := mul_nonneg hlam hα0
    have hl2_sum :
        lam * (1 - α) * ∑ j : Fin p, β j * (β' j - β j) ≤
          lam * ((1 - α) / 2 * ∑ j : Fin p, (β' j) ^ 2) -
            lam * ((1 - α) / 2 * ∑ j : Fin p, (β j) ^ 2) := by
      have hid :
          lam * ((1 - α) / 2 * ∑ j : Fin p, (β' j) ^ 2) -
              lam * ((1 - α) / 2 * ∑ j : Fin p, (β j) ^ 2) =
            lam * (1 - α) * ∑ j : Fin p, ((1 / 2) * (β' j) ^ 2 - (1 / 2) * (β j) ^ 2) := by
        rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hid]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) h1α
      nlinarith [sq_nonneg (β' j - β j)]
    have hl1_sum :
        lam * α * ∑ j : Fin p, s j * (β' j - β j) ≤
          lam * (α * ∑ j : Fin p, |β' j|) - lam * (α * ∑ j : Fin p, |β j|) := by
      have hid :
          lam * (α * ∑ j : Fin p, |β' j|) - lam * (α * ∑ j : Fin p, |β j|) =
            lam * α * ∑ j : Fin p, (|β' j| - |β j|) := by
        rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib]
        ring
      rw [hid]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hγα
      have hsβ' : s j * β' j ≤ |β' j| := by
        calc
          s j * β' j ≤ |s j * β' j| := le_abs_self _
          _ = |s j| * |β' j| := abs_mul (s j) (β' j)
          _ ≤ 1 * |β' j| := mul_le_mul_of_nonneg_right (hs1 j) (abs_nonneg (β' j))
          _ = |β' j| := one_mul _
      linarith [hsβ j]
    have hsplit :
        (∑ j : Fin p, (lam * (1 - α) * β j + lam * α * s j) * (β' j - β j)) =
          lam * (1 - α) * ∑ j : Fin p, β j * (β' j - β j) +
            lam * α * ∑ j : Fin p, s j * (β' j - β j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsplit]
    linarith
  have hzero_sum :
      -(1 / (n : ℝ)) * (∑ j : Fin p, coordGrad M X y β₀ β j * (β' j - β j)) +
        ∑ j : Fin p, (lam * (1 - α) * β j + lam * α * s j) * (β' j - β j) = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj :
        -(1 / (n : ℝ)) * (coordGrad M X y β₀ β j * (β' j - β j)) +
          (lam * (1 - α) * β j + lam * α * s j) * (β' j - β j) =
        (-(1 / (n : ℝ)) * coordGrad M X y β₀ β j + lam * (1 - α) * β j + lam * α * s j) *
          (β' j - β j) := by
      ring
    rw [hj, hstat j, zero_mul]
  rw [elasticNetObj_def, elasticNetObj_def]
  linarith

/-- Equivalence of KKT stationarity with coordinate-descent fixed points: when `0 ≤ lam * α` and
the coordinate-descent denominator `-(1 / n) * h_j + λ * (1 - α)` is strictly positive for all
`j`, `IsElasticNetKKT M X y lam α β₀ β` holds if and only if
`β j = cdCoordUpdate M X y lam α β₀ β j` for every `j`. -/
theorem isElasticNetKKT_iff_forall_eq_cdCoordUpdate {n p : ℕ} {M : CanonicalGLM}
    {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {lam α β₀ : ℝ} {β : Fin p → ℝ}
    (hγ : 0 ≤ lam * α)
    (hden : ∀ j : Fin p, 0 < -(1 / (n : ℝ)) * coordHess M X β₀ β j + lam * (1 - α)) :
    IsElasticNetKKT M X y lam α β₀ β ↔ ∀ j : Fin p, β j = cdCoordUpdate M X y lam α β₀ β j := by
  rw [isElasticNetKKT_iff]
  refine forall_congr' fun j ↦ ?_
  have hdj : 0 < -(1 / (n : ℝ)) * coordHess M X β₀ β j + lam * (1 - α) := hden j
  rw [cdCoordUpdate_def, eq_div_iff hdj.ne']
  set g := (1 / (n : ℝ)) * coordGrad M X y β₀ β j
  set h := (1 / (n : ℝ)) * coordHess M X β₀ β j
  set den := -h + lam * (1 - α)
  set z := g - h * β j
  set γ := lam * α
  have hden_eq : -(1 / (n : ℝ)) * coordHess M X β₀ β j + lam * (1 - α) = den := by
    dsimp only [den, h]
    ring
  rw [hden_eq] at hdj ⊢
  rcases lt_trichotomy (β j) 0 with hneg | hzero | hpos
  · constructor
    · rintro ⟨s, _, hsβ, hstat⟩
      rw [abs_of_neg hneg] at hsβ
      have hs_eq : s = -1 := by
        have hmul : (s + 1) * β j = 0 := by linarith
        exact add_eq_zero_iff_eq_neg.mp ((mul_eq_zero.mp hmul).resolve_right hneg.ne)
      rw [hs_eq] at hstat
      have hlin : β j * den = z + γ := by
        dsimp only [den, z, γ, g, h]
        linarith
      have hz_lt : z ≤ -γ := by
        have hprod : β j * den < 0 := mul_neg_of_neg_of_pos hneg hdj
        linarith
      rw [Real.softThreshold_of_le_neg hγ hz_lt, hlin]
    · intro heq
      have hst_neg : Real.softThreshold γ z < 0 := by
        rw [← heq]
        exact mul_neg_of_neg_of_pos hneg hdj
      have hz_lt : z < -γ := (Real.softThreshold_neg_iff hγ).mp hst_neg
      rw [Real.softThreshold_of_le_neg hγ hz_lt.le] at heq
      refine ⟨-1, by norm_num, ?_, ?_⟩
      · rw [abs_of_neg hneg]
        ring
      · dsimp only [den, z, γ, g, h] at heq
        linarith
  · rw [isElasticNetKKT_zero_coord_iff hγ hzero]
    have hz_eq : z = g := by
      dsimp only [z]
      rw [hzero, mul_zero, sub_zero]
    rw [hz_eq, hzero, zero_mul, eq_comm, Real.softThreshold_eq_zero_iff hγ]
  · constructor
    · rintro ⟨s, _, hsβ, hstat⟩
      rw [abs_of_pos hpos] at hsβ
      have hs_eq : s = 1 := by
        have hmul : (s - 1) * β j = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hpos.ne')
      rw [hs_eq] at hstat
      have hlin : β j * den = z - γ := by
        dsimp only [den, z, γ, g, h]
        linarith
      have hz_gt : γ ≤ z := by
        have hprod : 0 < β j * den := mul_pos hpos hdj
        linarith
      rw [Real.softThreshold_of_ge hγ hz_gt, hlin]
    · intro heq
      have hst_pos : 0 < Real.softThreshold γ z := by
        rw [← heq]
        exact mul_pos hpos hdj
      have hz_gt : γ < z := (Real.softThreshold_pos_iff hγ).mp hst_pos
      rw [Real.softThreshold_of_ge hγ hz_gt.le] at heq
      refine ⟨1, by norm_num, ?_, ?_⟩
      · rw [abs_of_pos hpos]
        ring
      · dsimp only [den, z, γ, g, h] at heq
        linarith

end ConvexityAndKKT

/-! ### Concrete Non-Vacuity Benchmark Witness -/

section BenchmarkWitness

/-- Concrete `2 × 2` identity design matrix for benchmark verification of KKT optimality,
coordinate-descent fixed-point stationarity, and deviance nonnegativity. -/
def benchDesign : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Definitional unfolding of `benchDesign`. -/
theorem benchDesign_def : benchDesign = (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Concrete response vector `y = (2, 0)` for the `2 × 2` Gaussian elastic-net benchmark. -/
def benchResponse : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0

/-- Definitional unfolding of `benchResponse`. -/
theorem benchResponse_def : benchResponse = fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 0 := rfl

/-- Concrete sparse elastic-net solution `β = (1 / 2, 0)` at `λ = 1`, `α = 1 / 2`, `β₀ = 0`. -/
noncomputable def benchBeta : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 / 2 else 0

/-- Definitional unfolding of `benchBeta`. -/
theorem benchBeta_def : benchBeta = fun j : Fin 2 ↦ if j = 0 then (1 / 2 : ℝ) else 0 := rfl

private lemma benchCoordGrad_zero :
    coordGrad (gaussianGLM 1) benchDesign benchResponse 0 benchBeta 0 = 3 / 2 := by
  rw [coordGrad_def, Fin.sum_univ_two]
  simp only [gaussianGLM_meanFn, gaussianGLM_dispersion, linearPredictor_apply,
    benchDesign_def, Matrix.one_mulVec, benchResponse_def, benchBeta_def, Matrix.one_apply]
  norm_num

private lemma benchCoordGrad_one :
    coordGrad (gaussianGLM 1) benchDesign benchResponse 0 benchBeta 1 = 0 := by
  rw [coordGrad_def, Fin.sum_univ_two]
  simp only [gaussianGLM_meanFn, gaussianGLM_dispersion, linearPredictor_apply,
    benchDesign_def, Matrix.one_mulVec, benchResponse_def, benchBeta_def, Matrix.one_apply]
  norm_num

/-- Concrete intended-domain witness verifying that for `gaussianGLM 1`, `benchDesign`,
`benchResponse`, `λ = 1`, `α = 1 / 2`, and `β₀ = 0`, the nontrivial sparse vector
`benchBeta = (1 / 2, 0)` satisfies `IsElasticNetKKT`, globally minimizes `elasticNetObj` on
`Set.univ`, is a fixed point of `cdCoordUpdate`, and has nonnegative deviance and null deviance. -/
theorem gaussianGLM_bench_optimality_witness :
    (gaussianGLM 1).IsTwiceDiff ∧
      (∀ θ : ℝ, 0 ≤ (gaussianGLM 1).varFn θ) ∧
      IsElasticNetKKT (gaussianGLM 1) benchDesign benchResponse 1 (1 / 2) 0 benchBeta ∧
      IsMinOn (elasticNetObj (gaussianGLM 1) benchDesign benchResponse 1 (1 / 2) 0)
        Set.univ benchBeta ∧
      (∀ j : Fin 2,
        benchBeta j = cdCoordUpdate (gaussianGLM 1) benchDesign benchResponse 1 (1 / 2) 0
          benchBeta j) ∧
      0 ≤ glmDeviance (gaussianGLM 1) benchDesign benchResponse 0 benchBeta benchResponse ∧
      0 ≤ glmNullDeviance (gaussianGLM 1) benchResponse 0 benchResponse := by
  have hM : (gaussianGLM 1).IsTwiceDiff := gaussianGLM_isTwiceDiff one_ne_zero
  have hvar : ∀ θ : ℝ, 0 ≤ (gaussianGLM 1).varFn θ := fun _ ↦ zero_le_one
  have hkkt : IsElasticNetKKT (gaussianGLM 1) benchDesign benchResponse 1 (1 / 2) 0 benchBeta := by
    rw [isElasticNetKKT_iff, Fin.forall_fin_two]
    refine ⟨⟨1, by norm_num, ?_, ?_⟩, ?_⟩
    · rw [benchBeta_def]
      norm_num
    · rw [benchCoordGrad_zero, benchBeta_def]
      norm_num
    · have hβ1 : benchBeta 1 = 0 := by
        rw [benchBeta_def]
        norm_num
      rw [isElasticNetKKT_zero_coord_iff (by norm_num) hβ1, benchCoordGrad_one]
      norm_num
  have hmin :
      IsMinOn (elasticNetObj (gaussianGLM 1) benchDesign benchResponse 1 (1 / 2) 0)
        Set.univ benchBeta :=
    isMinOn_elasticNetObj_of_isElasticNetKKT hM hvar (by norm_num) (by norm_num) (by norm_num) hkkt
  have hcd :
      ∀ j : Fin 2,
        benchBeta j = cdCoordUpdate (gaussianGLM 1) benchDesign benchResponse 1 (1 / 2) 0
          benchBeta j := by
    refine (isElasticNetKKT_iff_forall_eq_cdCoordUpdate (by norm_num) fun j ↦ ?_).mp hkkt
    exact cdCoordDenom_pos_of_lt_one benchDesign 0 benchBeta j (by norm_num) (by norm_num)
      (fun _ ↦ zero_le_one) (by simp only [gaussianGLM_dispersion]; norm_num)
  have hsat : ∀ i : Fin 2, (gaussianGLM 1).meanFn (benchResponse i) = benchResponse i :=
    fun _ ↦ rfl
  exact ⟨hM, hvar, hkkt, hmin, hcd,
    glmDeviance_nonneg hM hvar benchDesign benchResponse 0 benchBeta benchResponse hsat,
    glmNullDeviance_nonneg hM hvar benchResponse 0 benchResponse hsat⟩

end BenchmarkWitness

end Papers.arxiv_2510_19999
