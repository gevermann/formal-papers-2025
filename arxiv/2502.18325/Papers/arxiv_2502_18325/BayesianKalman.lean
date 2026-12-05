module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leszek Szczecinski, Jacob Benesty, Eduardo
   Vinicius Kuhn, "A Unified Bayesian Perspective for Conventional and Robust Adaptive Filters",
   arXiv:2502.18325 (v1), https://arxiv.org/abs/2502.18325v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18325.Defs
public import PaperLib.Probability.Filtering.KalmanRecursion

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Bayesian State-Space Inference and Approximate Kalman Filter Derivation

Formalizes Sections 2.1–2.3 of Szczecinski, Benesty, and Kuhn (`arXiv:2502.18325v1`):

1. **Gaussian Chapman–Kolmogorov prediction & unnormalized posterior**
   (`\eqref{y_t.Gaussian}`, `\eqref{integral.theta_t_1}`, `\eqref{theta.t_1.is.Gaussian}`,
   `\eqref{ov.matV}`, `\eqref{phi(theta_t)}`, `\eqref{mu_t.from.max}`–`\eqref{V_t.from.Hessian}`,
   `\eqref{w_t=argmax}`): exact marginalization of the linear-Gaussian random-walk transition
   density against the filtered Gaussian posterior, yielding $\overline{V}_t = V_{t-1} +
   \varepsilon I$, the factorized unnormalized posterior, exact Gaussian conjugacy under
   Gaussian observation noise, and the log-posterior objective.
2. **Quadratic surrogate completion of squares & unique optimality** (`\eqref{w_t=argmax.approx}`,
   `\eqref{w_t.update}`): exact quadratic remainder identity showing that the approximate Kalman
   filter weight update $w_t = w_{t-1} + \kappa_t \alpha_t e_t$ is the unique global maximizer of
   the quadratic surrogate objective whenever $\overline{V}_t \succ 0$ and $h_t > 0$.
3. **Precision inverse, covariance positivity & Kalman recursion equivalence**
   (`\eqref{V_t.update}`): Sherman–Morrison inversion of $\overline{V}_t^{-1} + h_t x_t x_t^\top$,
   strict positive definiteness of $V_t = \overline{V}_t (I - x_t \kappa_t^\top \alpha_t)$, and
   exact agreement with `ProbabilityTheory.kalmanFilterGain` and
   `ProbabilityTheory.kalmanMeasUpdateCov` for a single-row observation $H = x_t^\top$ with noise
   variance $R = h_t^{-1}$.
4. **Minorization–maximization ascent & iterative gain multiplier**
   (`\eqref{increase.objecfive.condition}`, `\eqref{minorization}`, `\eqref{minorization.equality}`,
   `\eqref{w_t.0}`–`\eqref{w_t.I+1}`): non-strict and strict ascent of the log-posterior objective
   under quadratic minorization, equivalence of the single-iteration update ($I = 0$) with the
   one-step AKF update, constancy under constant curvature $h$, and monotonicity across
   gain-multiplier iterations $i \mapsto i + 1$.

## Source correspondence

- `\label{Sec:Bayesian.inference}`, `\label{Sec:Gaussian.approximation}`:
  `predictedCovMatrix_posDef`, `gaussianTransition_integral_eq`, `unnormPosterior_eq_mul_gaussian`,
  `log_unnormPosterior_eq`, `unnormPosterior_gaussian_eq_const_mul_gaussian`.
- `\label{Sec:Approximate.Kalman}`: `quadSurrogateObj_sub_eq`,
  `quadSurrogateObj_le_akfWeightUpdate`, `quadSurrogateObj_eq_iff_eq_akfWeightUpdate`,
  `inv_precision_eq_akfCovUpdate`, `akfCovUpdate_posDef`, `kalmanFilterGain_oneRow_eq`,
  `kalmanMeasUpdateCov_oneRow_eq`.
- `\label{Sec:Approximate.Kalman}` (Section 2.3): `logPosteriorObj_ge_of_minorizes`,
  `logPosteriorObj_gt_of_minorizes`, `iterAKFWeight_one`, `iterAKFWeight_const`,
  `logPosteriorObj_iterAKFWeight_step`, `logPosteriorObj_iterAKFWeight_mono`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_18325

open Real MeasureTheory
open scoped RealInnerProductSpace

section LinearAlgebraHelpers

private lemma isSymm_toEuclideanLin_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫ = ⟪A.toEuclideanLin u, v⟫ := by
  have hadj : A.toEuclideanLin.adjoint = A.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq]
  rw [← LinearMap.adjoint_inner_left, hadj]

private lemma inner_toEuclideanLin_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (u v : EuclideanSpace ℝ ι) :
    ⟪u - v, A.toEuclideanLin (u - v)⟫ =
      ⟪u, A.toEuclideanLin u⟫ - 2 * ⟪u, A.toEuclideanLin v⟫ + ⟪v, A.toEuclideanLin v⟫ := by
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    isSymm_toEuclideanLin_inner hA v u, real_inner_comm (A.toEuclideanLin v) u]
  ring

private lemma inner_toEuclideanLin_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (u v : EuclideanSpace ℝ ι) :
    ⟪u + v, A.toEuclideanLin (u + v)⟫ =
      ⟪u, A.toEuclideanLin u⟫ + 2 * ⟪u, A.toEuclideanLin v⟫ + ⟪v, A.toEuclideanLin v⟫ := by
  rw [map_add, inner_add_left, inner_add_right, inner_add_right,
    isSymm_toEuclideanLin_inner hA v u, real_inner_comm (A.toEuclideanLin v) u]
  ring

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin u = A.toEuclideanLin (B.toEuclideanLin u) := by
  ext i
  simp [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : EuclideanSpace ℝ ι) :
    (1 : Matrix ι ι ℝ).toEuclideanLin u = u := by
  ext i
  simp

private lemma inv_toEuclideanLin_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (u : EuclideanSpace ℝ ι) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin u) = u := by
  rw [← toEuclideanLin_mul_apply,
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
    toEuclideanLin_one_apply]

private lemma toEuclideanLin_inv_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (u : EuclideanSpace ℝ ι) :
    A.toEuclideanLin (A⁻¹.toEuclideanLin u) = u := by
  rw [← toEuclideanLin_mul_apply,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
    toEuclideanLin_one_apply]

private lemma inner_toEuclideanLin_nonneg_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (u : EuclideanSpace ℝ ι) :
    0 ≤ ⟪u, A.toEuclideanLin u⟫ := by
  have hdot : 0 ≤ dotProduct (star u.ofLp) (A.mulVec u.ofLp) :=
    hA.posSemidef.dotProduct_mulVec_nonneg u.ofLp
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hdot

private lemma inner_toEuclideanLin_pos_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) :
    0 < ⟪u, A.toEuclideanLin u⟫ := by
  have hdot : 0 < dotProduct (star u.ofLp) (A.mulVec u.ofLp) :=
    hA.dotProduct_mulVec_pos (fun h ↦ hu (WithLp.ofLp_injective (p := 2) h))
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hdot

private lemma inner_toEuclideanLin_eq_zero_iff_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (u : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin u⟫ = 0 ↔ u = 0 := by
  constructor
  · intro h
    by_contra hu
    exact (inner_toEuclideanLin_pos_of_posDef hA hu).ne' h
  · rintro rfl
    simp

private lemma posDef_inv_add_smul_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V_bar : Matrix ι ι ℝ} (hV : V_bar.PosDef) {h_t : ℝ} (hh : 0 ≤ h_t)
    (x : EuclideanSpace ℝ ι) :
    (V_bar⁻¹ + h_t • Matrix.vecMulVec x.ofLp x.ofLp).PosDef := by
  have houter : (Matrix.vecMulVec x.ofLp x.ofLp).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star x.ofLp
  exact hV.inv.add_posSemidef (houter.smul hh)

private lemma inner_vecMulVec_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x u : EuclideanSpace ℝ ι) :
    ⟪u, (Matrix.vecMulVec x.ofLp x.ofLp).toEuclideanLin u⟫ = ⟪x, u⟫ ^ 2 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  have hmul : ∀ i : ι,
      ((Matrix.vecMulVec x.ofLp x.ofLp).toEuclideanLin u).ofLp i =
        ∑ j : ι, x.ofLp i * x.ofLp j * u.ofLp j := by
    intro i
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
  simp_rw [hmul]
  have hsum : (∑ i : ι, (∑ j : ι, x.ofLp i * x.ofLp j * u.ofLp j) * u.ofLp i) =
      (∑ i : ι, u.ofLp i * x.ofLp i) * (∑ j : ι, u.ofLp j * x.ofLp j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum, sq]

end LinearAlgebraHelpers

section ChapmanKolmogorovAndPosterior

/-- The predicted state covariance matrix $\overline{V}_t = V_{t-1} + \varepsilon I$
(`\eqref{ov.matV}`) is symmetric positive definite whenever $V_{t-1} \succ 0$ and
$\varepsilon > 0$. -/
theorem predictedCovMatrix_posDef {ι : Type*} [Finite ι] [DecidableEq ι]
    {V_prev : Matrix ι ι ℝ} (hV : V_prev.PosDef) {ε : ℝ} (hε : 0 < ε) :
    (predictedCovMatrix V_prev ε).PosDef := by
  cases nonempty_fintype ι
  exact hV.add_posSemidef ((Matrix.PosDef.one.smul hε).posSemidef)

/-- A nondegenerate multivariate Gaussian density integrates to $1$ over `EuclideanSpace ℝ ι`. -/
theorem integral_multivariateGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (m : EuclideanSpace ℝ ι) :
    ∫ x : EuclideanSpace ℝ ι, TauCeti.Probability.multivariateGaussianPDFReal m S x = 1 := by
  have hmeas : Measurable (TauCeti.Probability.multivariateGaussianPDFReal m S) :=
    TauCeti.Probability.measurable_multivariateGaussianPDFReal m S
  have hnonneg : 0 ≤ᵐ[volume] TauCeti.Probability.multivariateGaussianPDFReal m S :=
    Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S)
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnonneg hmeas.aestronglyMeasurable]
  have hdens := TauCeti.Probability.multivariateGaussian_eq_withDensity hS m
  have huniv :
      (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF m S)) Set.univ = 1 := by
    rw [← hdens]
    exact MeasureTheory.measure_univ
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, MeasureTheory.setLIntegral_univ]
    at huniv
  simp only [TauCeti.Probability.multivariateGaussianPDF_def] at huniv
  rw [huniv, ENNReal.toReal_one]

/-- **Gaussian Chapman–Kolmogorov prediction convolution** (`\eqref{integral.theta_t_1}`,
`\eqref{theta.t_1.is.Gaussian}`, `\eqref{ov.matV}`): marginalizing the Gaussian random-walk
transition density $\mathcal{N}(\theta_t; \theta_{t-1}, \varepsilon I)$ against the filtered
Gaussian posterior $\mathcal{N}(\theta_{t-1}; w_{t-1}, V_{t-1})$ yields the predicted Gaussian
density $\mathcal{N}(\theta_t; w_{t-1}, V_{t-1} + \varepsilon I)$. -/
theorem gaussianTransition_integral_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V_prev : Matrix ι ι ℝ} (hV : V_prev.PosDef) {ε : ℝ} (hε : 0 < ε)
    (w_prev θ : EuclideanSpace ℝ ι) :
    ∫ θ_prev : EuclideanSpace ℝ ι,
      gaussianTransitionPDFReal ε θ_prev θ *
        TauCeti.Probability.multivariateGaussianPDFReal w_prev V_prev θ_prev =
      TauCeti.Probability.multivariateGaussianPDFReal w_prev (predictedCovMatrix V_prev ε) θ := by
  set Q : Matrix ι ι ℝ := ε • (1 : Matrix ι ι ℝ)
  set V_bar : Matrix ι ι ℝ := predictedCovMatrix V_prev ε
  set P : Matrix ι ι ℝ := V_prev⁻¹ + Q⁻¹
  set S_post : Matrix ι ι ℝ := P⁻¹
  have hQ : Q.PosDef := Matrix.PosDef.one.smul hε
  have hVbar : V_bar.PosDef := predictedCovMatrix_posDef hV hε
  have hP : P.PosDef := hV.inv.add_posSemidef hQ.inv.posSemidef
  have hS_post : S_post.PosDef := hP.inv
  have hP_unit : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hQ_unit : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hV_unit : IsUnit V_prev.det := (Matrix.isUnit_iff_isUnit_det V_prev).mp hV.isUnit
  have hS_post_inv : S_post⁻¹ = P := Matrix.nonsing_inv_nonsing_inv P hP_unit
  have hVbar_inv : V_bar⁻¹ = Q⁻¹ - Q⁻¹ * P⁻¹ * Q⁻¹ := by
    apply Matrix.inv_eq_left_inv
    have hQVbar : Q⁻¹ * V_bar = (Q⁻¹ + V_prev⁻¹) * V_prev := by
      simp only [V_bar, predictedCovMatrix_def, Q, Matrix.mul_add, Matrix.add_mul]
      rw [Matrix.nonsing_inv_mul Q hQ_unit, Matrix.nonsing_inv_mul V_prev hV_unit]
    have hQV : Q⁻¹ + V_prev⁻¹ = P := add_comm _ _
    calc (Q⁻¹ - Q⁻¹ * P⁻¹ * Q⁻¹) * V_bar
        = Q⁻¹ * V_bar - Q⁻¹ * P⁻¹ * (Q⁻¹ * V_bar) := by
            rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = P * V_prev - Q⁻¹ * P⁻¹ * (P * V_prev) := by
            rw [hQVbar, hQV]
      _ = P * V_prev - Q⁻¹ * (P⁻¹ * P) * V_prev := by
            simp only [Matrix.mul_assoc]
      _ = (P - Q⁻¹) * V_prev := by
            rw [Matrix.nonsing_inv_mul P hP_unit, Matrix.mul_one, Matrix.sub_mul]
      _ = V_prev⁻¹ * V_prev := by
            have hPQ : P - Q⁻¹ = V_prev⁻¹ := add_sub_cancel_right _ _
            rw [hPQ]
      _ = 1 := Matrix.nonsing_inv_mul V_prev hV_unit
  have hdet_prod : Q.det * V_prev.det = V_bar.det * S_post.det := by
    have hmat : P * Q * V_prev = V_bar := by
      have hcomm : V_prev⁻¹ * Q = Q * V_prev⁻¹ := by
        simp [Q]
      calc P * Q * V_prev
          = (V_prev⁻¹ * Q) * V_prev + (Q⁻¹ * Q) * V_prev := by
              simp only [P, Matrix.add_mul]
        _ = Q * (V_prev⁻¹ * V_prev) + (Q⁻¹ * Q) * V_prev := by
              rw [hcomm, Matrix.mul_assoc Q V_prev⁻¹ V_prev]
        _ = Q + V_prev := by
              rw [Matrix.nonsing_inv_mul V_prev hV_unit, Matrix.nonsing_inv_mul Q hQ_unit,
                Matrix.mul_one, Matrix.one_mul]
        _ = V_bar := add_comm Q V_prev
    have hdet_mat := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_mul] at hdet_mat
    have hS_post_det : S_post.det = P.det⁻¹ := by
      simp [S_post, Matrix.det_nonsing_inv]
    rw [hS_post_det, ← hdet_mat]
    have hPne : P.det ≠ 0 := hP.det_pos.ne'
    field_simp [hPne]
  have hdet_rpow :
      Q.det ^ (-(1 : ℝ) / 2) * V_prev.det ^ (-(1 : ℝ) / 2) =
        V_bar.det ^ (-(1 : ℝ) / 2) * S_post.det ^ (-(1 : ℝ) / 2) := by
    rw [← Real.mul_rpow hQ.det_pos.le hV.det_pos.le,
      ← Real.mul_rpow hVbar.det_pos.le hS_post.det_pos.le, hdet_prod]
  let δ : EuclideanSpace ℝ ι := θ - w_prev
  let m₀ : EuclideanSpace ℝ ι := S_post.toEuclideanLin (Q⁻¹.toEuclideanLin δ)
  let μ : EuclideanSpace ℝ ι := w_prev + m₀
  have hquad (θ_prev : EuclideanSpace ℝ ι) :
      ⟪θ - θ_prev, Q⁻¹.toEuclideanLin (θ - θ_prev)⟫ +
        ⟪θ_prev - w_prev, V_prev⁻¹.toEuclideanLin (θ_prev - w_prev)⟫ =
      ⟪θ_prev - μ, S_post⁻¹.toEuclideanLin (θ_prev - μ)⟫ +
        ⟪θ - w_prev, V_bar⁻¹.toEuclideanLin (θ - w_prev)⟫ := by
    let u : EuclideanSpace ℝ ι := θ_prev - w_prev
    have hθu : θ - θ_prev = δ - u := by simp [δ, u]
    have hθμ : θ_prev - μ = u - m₀ := by simp [u, μ]; abel
    have hPm₀ : P.toEuclideanLin m₀ = Q⁻¹.toEuclideanLin δ :=
      toEuclideanLin_inv_toEuclideanLin hP (Q⁻¹.toEuclideanLin δ)
    have hm₀_quad : ⟪m₀, P.toEuclideanLin m₀⟫ =
        ⟪δ, (Q⁻¹ * P⁻¹ * Q⁻¹).toEuclideanLin δ⟫ := by
      calc ⟪m₀, P.toEuclideanLin m₀⟫
          = ⟪m₀, Q⁻¹.toEuclideanLin δ⟫ := by rw [hPm₀]
        _ = ⟪Q⁻¹.toEuclideanLin m₀, δ⟫ :=
              isSymm_toEuclideanLin_inner hQ.inv.isHermitian.isSymm m₀ δ
        _ = ⟪δ, Q⁻¹.toEuclideanLin m₀⟫ := real_inner_comm _ _
        _ = ⟪δ, (Q⁻¹ * P⁻¹ * Q⁻¹).toEuclideanLin δ⟫ := by
              simp only [m₀, S_post, ← toEuclideanLin_mul_apply, Matrix.mul_assoc]
    change ⟪θ - θ_prev, Q⁻¹.toEuclideanLin (θ - θ_prev)⟫ +
        ⟪u, V_prev⁻¹.toEuclideanLin u⟫ =
      ⟪θ_prev - μ, S_post⁻¹.toEuclideanLin (θ_prev - μ)⟫ +
        ⟪δ, V_bar⁻¹.toEuclideanLin δ⟫
    have hVbar_quad :
        ⟪δ, (Q⁻¹ - Q⁻¹ * P⁻¹ * Q⁻¹).toEuclideanLin δ⟫ =
          ⟪δ, Q⁻¹.toEuclideanLin δ⟫ - ⟪δ, (Q⁻¹ * P⁻¹ * Q⁻¹).toEuclideanLin δ⟫ := by
      simp only [map_sub, LinearMap.sub_apply, inner_sub_right]
    rw [hθu, hθμ, hS_post_inv, hVbar_inv,
      inner_toEuclideanLin_sub hQ.inv.isHermitian.isSymm δ u,
      inner_toEuclideanLin_sub hP.isHermitian.isSymm u m₀,
      hm₀_quad, hPm₀, hVbar_quad]
    have hPexpand : ⟪u, P.toEuclideanLin u⟫ =
        ⟪u, V_prev⁻¹.toEuclideanLin u⟫ + ⟪u, Q⁻¹.toEuclideanLin u⟫ := by
      simp [P, map_add, LinearMap.add_apply, inner_add_right]
    have huδ : ⟪u, Q⁻¹.toEuclideanLin δ⟫ = ⟪δ, Q⁻¹.toEuclideanLin u⟫ := by
      rw [isSymm_toEuclideanLin_inner hQ.inv.isHermitian.isSymm u δ, real_inner_comm]
    rw [hPexpand, huδ]
    ring
  have hpt (θ_prev : EuclideanSpace ℝ ι) :
      gaussianTransitionPDFReal ε θ_prev θ *
        TauCeti.Probability.multivariateGaussianPDFReal w_prev V_prev θ_prev =
      TauCeti.Probability.multivariateGaussianPDFReal w_prev V_bar θ *
        TauCeti.Probability.multivariateGaussianPDFReal μ S_post θ_prev := by
    simp only [gaussianTransitionPDFReal_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    calc ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * Q.det ^ (-(1 : ℝ) / 2) *
            exp (-⟪θ - θ_prev, Q⁻¹.toEuclideanLin (θ - θ_prev)⟫ / 2)) *
          ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * V_prev.det ^ (-(1 : ℝ) / 2) *
            exp (-⟪θ_prev - w_prev, V_prev⁻¹.toEuclideanLin (θ_prev - w_prev)⟫ / 2))
        = ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
            (Q.det ^ (-(1 : ℝ) / 2) * V_prev.det ^ (-(1 : ℝ) / 2))) *
          ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
            (exp (-⟪θ - θ_prev, Q⁻¹.toEuclideanLin (θ - θ_prev)⟫ / 2) *
              exp (-⟪θ_prev - w_prev, V_prev⁻¹.toEuclideanLin (θ_prev - w_prev)⟫ / 2))) := by
          ring
      _ = ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
            (Q.det ^ (-(1 : ℝ) / 2) * V_prev.det ^ (-(1 : ℝ) / 2))) *
          ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
            exp (-(⟪θ - θ_prev, Q⁻¹.toEuclideanLin (θ - θ_prev)⟫ +
              ⟪θ_prev - w_prev, V_prev⁻¹.toEuclideanLin (θ_prev - w_prev)⟫) / 2)) := by
          rw [← Real.exp_add]
          congr 3
          ring
      _ = ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
            (V_bar.det ^ (-(1 : ℝ) / 2) * S_post.det ^ (-(1 : ℝ) / 2))) *
          ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
            exp (-(⟪θ_prev - μ, S_post⁻¹.toEuclideanLin (θ_prev - μ)⟫ +
              ⟪θ - w_prev, V_bar⁻¹.toEuclideanLin (θ - w_prev)⟫) / 2)) := by
          rw [hdet_rpow, hquad]
      _ = ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * V_bar.det ^ (-(1 : ℝ) / 2) *
            exp (-⟪θ - w_prev, V_bar⁻¹.toEuclideanLin (θ - w_prev)⟫ / 2)) *
          ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S_post.det ^ (-(1 : ℝ) / 2) *
            exp (-⟪θ_prev - μ, S_post⁻¹.toEuclideanLin (θ_prev - μ)⟫ / 2)) := by
          have hexp :
              exp (-(⟪θ_prev - μ, S_post⁻¹.toEuclideanLin (θ_prev - μ)⟫ +
                ⟪θ - w_prev, V_bar⁻¹.toEuclideanLin (θ - w_prev)⟫) / 2) =
              exp (-⟪θ - w_prev, V_bar⁻¹.toEuclideanLin (θ - w_prev)⟫ / 2) *
                exp (-⟪θ_prev - μ, S_post⁻¹.toEuclideanLin (θ_prev - μ)⟫ / 2) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [hexp]
          ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul, integral_multivariateGaussianPDFReal hS_post μ, mul_one]

/-- **Unnormalized posterior factorization** (`\eqref{phi(theta_t)}`): under a positive-definite
prior covariance $V_{t-1}$ and transition variance $\varepsilon > 0$, the unnormalized posterior
$\phi(\theta_t \mid y_{1:t}) = f_{\eta_t}(y_t - x_t^\top \theta_t)\,
\mathcal{N}(\theta_t; w_{t-1}, V_{t-1} + \varepsilon I)$ equals the likelihood times the
Chapman–Kolmogorov predictive integral. -/
theorem unnormPosterior_eq_mul_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lik : ℝ → ℝ) (y : ℝ) (x w_prev : EuclideanSpace ℝ ι)
    {V_prev : Matrix ι ι ℝ} (hV : V_prev.PosDef) {ε : ℝ} (hε : 0 < ε)
    (θ : EuclideanSpace ℝ ι) :
    unnormPosterior lik y x w_prev (predictedCovMatrix V_prev ε) θ =
      lik (y - ⟪x, θ⟫) *
        ∫ θ_prev : EuclideanSpace ℝ ι,
          gaussianTransitionPDFReal ε θ_prev θ *
            TauCeti.Probability.multivariateGaussianPDFReal w_prev V_prev θ_prev := by
  rw [unnormPosterior_def, gaussianTransition_integral_eq hV hε w_prev θ]

/-- **Log-posterior objective identity** (`\eqref{w_t=argmax}`): for positive likelihood
$f_{\eta_t}(y_t - x_t^\top \theta) > 0$ and $\overline{V}_t \succ 0$,
$\log \phi(\theta \mid y_{1:t})$ differs from `logPosteriorObj (Real.log ∘ lik)` only by additive
Gaussian normalization constants independent of $\theta$. -/
theorem log_unnormPosterior_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lik : ℝ → ℝ} {y : ℝ} {x w_prev : EuclideanSpace ℝ ι} {V_bar : Matrix ι ι ℝ}
    (hV : V_bar.PosDef) {θ : EuclideanSpace ℝ ι} (hlik : 0 < lik (y - ⟪x, θ⟫)) :
    Real.log (unnormPosterior lik y x w_prev V_bar θ) =
      logPosteriorObj (fun e ↦ Real.log (lik e)) y x w_prev V_bar θ +
        (-(Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) +
        (-(1 : ℝ) / 2) * Real.log V_bar.det := by
  have hdet : 0 < V_bar.det := hV.det_pos
  have hgauss :
      0 < TauCeti.Probability.multivariateGaussianPDFReal w_prev V_bar θ :=
    TauCeti.Probability.multivariateGaussianPDFReal_pos hdet w_prev θ
  rw [unnormPosterior_def, Real.log_mul hlik.ne' hgauss.ne',
    TauCeti.Probability.multivariateGaussianPDFReal_def,
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow hdet, Real.log_exp, logPosteriorObj_def]
  ring

end ChapmanKolmogorovAndPosterior

section QuadraticSurrogateOptimality

/-- **Quadratic surrogate completion of squares** (`\eqref{w_t=argmax.approx}`,
`\eqref{w_t.update}`): for $\overline{V}_t \succ 0$ and $h_t > 0$, the quadratic surrogate
objective drops below its value at the approximate Kalman filter update
$w_t = w_{t-1} + \kappa_t \alpha_t e_t$ by the positive-definite quadratic form
$\frac{1}{2} \langle \theta - w_t,
(\overline{V}_t^{-1} + h_t x_t x_t^\top)(\theta - w_t)\rangle$. -/
theorem quadSurrogateObj_sub_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h_t C_q y : ℝ) (x w_prev : EuclideanSpace ℝ ι)
    {V_bar : Matrix ι ι ℝ} (hV : V_bar.PosDef) (hh : 0 < h_t)
    (θ : EuclideanSpace ℝ ι) :
    let κ := prelimKalmanGain V_bar x
    let s_t := predSecondMoment x κ
    let α_t := gainMultiplier h_t s_t
    let w_t := akfWeightUpdate w_prev κ α_t (predError y x w_prev)
    quadSurrogateObj h_t C_q y x w_prev V_bar w_t -
        quadSurrogateObj h_t C_q y x w_prev V_bar θ =
      (1 / 2) * ⟪θ - w_t,
        (V_bar⁻¹ + h_t • Matrix.vecMulVec x.ofLp x.ofLp).toEuclideanLin (θ - w_t)⟫ := by
  intro κ s_t α_t w_t
  have hs_nonneg : 0 ≤ s_t := inner_toEuclideanLin_nonneg_of_posDef hV x
  have hden : 1 + h_t * s_t ≠ 0 := by nlinarith
  have hVinv_κ : V_bar⁻¹.toEuclideanLin κ = x := inv_toEuclideanLin_toEuclideanLin hV x
  have hVinv_symm : V_bar⁻¹.IsSymm := hV.inv.isHermitian.isSymm
  let e_t : ℝ := predError y x w_prev
  let Δ : EuclideanSpace ℝ ι := θ - w_t
  have hθ_prev : θ - w_prev = Δ + (α_t * e_t) • κ := by
    simp only [Δ, w_t, akfWeightUpdate_def, e_t]
    abel
  have herr_wt : y - ⟪x, w_t⟫ = e_t * (1 - α_t * s_t) := by
    simp only [e_t, predError_def, w_t, akfWeightUpdate_def, s_t, predSecondMoment_def,
      inner_add_right, inner_smul_right]
    ring
  have herr_θ : y - ⟪x, θ⟫ = (y - ⟪x, w_t⟫) - ⟪x, Δ⟫ := by
    have hθ : θ = w_t + Δ := by simp [Δ]
    rw [hθ, inner_add_right]
    ring
  have hα_rel : h_t * (1 - α_t * s_t) = α_t := by
    simp only [α_t, gainMultiplier_def]
    field_simp [hden]
    ring
  have hquad_prior :
      ⟪θ - w_prev, V_bar⁻¹.toEuclideanLin (θ - w_prev)⟫ =
        ⟪w_t - w_prev, V_bar⁻¹.toEuclideanLin (w_t - w_prev)⟫ +
          2 * (α_t * e_t) * ⟪x, Δ⟫ + ⟪Δ, V_bar⁻¹.toEuclideanLin Δ⟫ := by
    rw [hθ_prev, inner_toEuclideanLin_add hVinv_symm Δ ((α_t * e_t) • κ)]
    have hwt_prev : w_t - w_prev = (α_t * e_t) • κ := by
      simp [w_t, akfWeightUpdate_def, e_t]
    rw [hwt_prev, map_smul, inner_smul_right, hVinv_κ, real_inner_comm Δ x]
    ring
  have hquad_rhs :
      ⟪Δ, (V_bar⁻¹ + h_t • Matrix.vecMulVec x.ofLp x.ofLp).toEuclideanLin Δ⟫ =
        ⟪Δ, V_bar⁻¹.toEuclideanLin Δ⟫ + h_t * ⟪x, Δ⟫ ^ 2 := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_smul_right, inner_vecMulVec_self]
  change quadSurrogateObj h_t C_q y x w_prev V_bar w_t -
      quadSurrogateObj h_t C_q y x w_prev V_bar θ =
    (1 / 2) * ⟪Δ, (V_bar⁻¹ + h_t • Matrix.vecMulVec x.ofLp x.ofLp).toEuclideanLin Δ⟫
  rw [quadSurrogateObj_def, quadSurrogateObj_def, quadMinorizer_def, quadMinorizer_def,
    herr_θ, hquad_prior, hquad_rhs, herr_wt]
  calc -(1 / 2) * h_t * (e_t * (1 - α_t * s_t)) ^ 2 + C_q -
        (1 / 2) * ⟪w_t - w_prev, V_bar⁻¹.toEuclideanLin (w_t - w_prev)⟫ -
      (-(1 / 2) * h_t * (e_t * (1 - α_t * s_t) - ⟪x, Δ⟫) ^ 2 + C_q -
        (1 / 2) * (⟪w_t - w_prev, V_bar⁻¹.toEuclideanLin (w_t - w_prev)⟫ +
          2 * (α_t * e_t) * ⟪x, Δ⟫ + ⟪Δ, V_bar⁻¹.toEuclideanLin Δ⟫))
      = (1 / 2) * (⟪Δ, V_bar⁻¹.toEuclideanLin Δ⟫ + h_t * ⟪x, Δ⟫ ^ 2) +
          (α_t - h_t * (1 - α_t * s_t)) * e_t * ⟪x, Δ⟫ := by ring
    _ = (1 / 2) * (⟪Δ, V_bar⁻¹.toEuclideanLin Δ⟫ + h_t * ⟪x, Δ⟫ ^ 2) := by
          rw [hα_rel, sub_self, zero_mul, zero_mul, add_zero]

/-- **Global optimality of the AKF weight update for the quadratic surrogate**
(`\eqref{w_t=argmax.approx}`, `\eqref{w_t.update}`): for $\overline{V}_t \succ 0$ and $h_t > 0$,
$w_t = w_{t-1} + \kappa_t \alpha_t e_t$ maximizes `quadSurrogateObj` over all
$\theta \in \mathbb{R}^M$. -/
theorem quadSurrogateObj_le_akfWeightUpdate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h_t C_q y : ℝ) (x w_prev : EuclideanSpace ℝ ι)
    {V_bar : Matrix ι ι ℝ} (hV : V_bar.PosDef) (hh : 0 < h_t)
    (θ : EuclideanSpace ℝ ι) :
    let κ := prelimKalmanGain V_bar x
    let s_t := predSecondMoment x κ
    let α_t := gainMultiplier h_t s_t
    let w_t := akfWeightUpdate w_prev κ α_t (predError y x w_prev)
    quadSurrogateObj h_t C_q y x w_prev V_bar θ ≤
      quadSurrogateObj h_t C_q y x w_prev V_bar w_t := by
  intro κ s_t α_t w_t
  have hsub := quadSurrogateObj_sub_eq h_t C_q y x w_prev hV hh θ
  have hP : (V_bar⁻¹ + h_t • Matrix.vecMulVec x.ofLp x.ofLp).PosDef :=
    posDef_inv_add_smul_vecMulVec hV hh.le x
  have hnonneg :
      0 ≤ (1 / 2) * ⟪θ - w_t,
        (V_bar⁻¹ + h_t • Matrix.vecMulVec x.ofLp x.ofLp).toEuclideanLin (θ - w_t)⟫ :=
    mul_nonneg (by norm_num) (inner_toEuclideanLin_nonneg_of_posDef hP (θ - w_t))
  linarith

/-- **Uniqueness of the quadratic surrogate maximizer** (`\eqref{w_t=argmax.approx}`,
`\eqref{w_t.update}`): equality holds in `quadSurrogateObj_le_akfWeightUpdate` if and only if
$\theta = w_{t-1} + \kappa_t \alpha_t e_t$. -/
theorem quadSurrogateObj_eq_iff_eq_akfWeightUpdate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h_t C_q y : ℝ) (x w_prev : EuclideanSpace ℝ ι)
    {V_bar : Matrix ι ι ℝ} (hV : V_bar.PosDef) (hh : 0 < h_t)
    (θ : EuclideanSpace ℝ ι) :
    let κ := prelimKalmanGain V_bar x
    let s_t := predSecondMoment x κ
    let α_t := gainMultiplier h_t s_t
    let w_t := akfWeightUpdate w_prev κ α_t (predError y x w_prev)
    quadSurrogateObj h_t C_q y x w_prev V_bar θ =
      quadSurrogateObj h_t C_q y x w_prev V_bar w_t ↔ θ = w_t := by
  intro κ s_t α_t w_t
  have hsub := quadSurrogateObj_sub_eq h_t C_q y x w_prev hV hh θ
  have hP : (V_bar⁻¹ + h_t • Matrix.vecMulVec x.ofLp x.ofLp).PosDef :=
    posDef_inv_add_smul_vecMulVec hV hh.le x
  constructor
  · intro heq
    have hq :
        ⟪θ - w_t,
          (V_bar⁻¹ + h_t • Matrix.vecMulVec x.ofLp x.ofLp).toEuclideanLin (θ - w_t)⟫ = 0 := by
      linarith
    exact sub_eq_zero.mp ((inner_toEuclideanLin_eq_zero_iff_of_posDef hP (θ - w_t)).mp hq)
  · rintro rfl
    rfl

end QuadraticSurrogateOptimality

section CovarianceUpdateAndKalmanEquivalence

/-- **Sherman–Morrison precision inverse identity** (`\eqref{V_t.update}`): for
$\overline{V}_t \succ 0$ and $h_t > 0$, the inverse Hessian
$(\overline{V}_t^{-1} + h_t x_t x_t^\top)^{-1}$ of the negative log-surrogate equals the
approximate Kalman filter covariance update
$V_t = \overline{V}_t (I - x_t \kappa_t^\top \alpha_t)$. -/
theorem inv_precision_eq_akfCovUpdate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V_bar : Matrix ι ι ℝ} (hV : V_bar.PosDef) {h_t : ℝ} (hh : 0 < h_t)
    (x : EuclideanSpace ℝ ι) :
    (V_bar⁻¹ + h_t • Matrix.vecMulVec x.ofLp x.ofLp)⁻¹ =
      akfCovUpdate V_bar x (prelimKalmanGain V_bar x)
        (gainMultiplier h_t (predSecondMoment x (prelimKalmanGain V_bar x))) := by
  set κ := prelimKalmanGain V_bar x
  set s_t := predSecondMoment x κ
  set α_t := gainMultiplier h_t s_t
  have hV_unit : IsUnit V_bar.det := (Matrix.isUnit_iff_isUnit_det V_bar).mp hV.isUnit
  have hVinv_unit : IsUnit V_bar⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hV.isUnit
  have hVii : V_bar⁻¹⁻¹ = V_bar := Matrix.nonsing_inv_nonsing_inv V_bar hV_unit
  have hs_nonneg : 0 ≤ s_t := inner_toEuclideanLin_nonneg_of_posDef hV x
  have hden : 1 + h_t * s_t ≠ 0 := by nlinarith
  have hdot : dotProduct x.ofLp (V_bar.mulVec x.ofLp) = s_t := by
    simp only [s_t, predSecondMoment_def, κ, prelimKalmanGain_def,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : (V_bar.toEuclideanLin x).ofLp i = V_bar.mulVec x.ofLp i := rfl
    rw [hmul, mul_comm]
  have hsm := Matrix.sherman_morrison_inv_add_smul_vecMulVec hVinv_unit h_t
    (u := x.ofLp) (v := x.ofLp) (by rw [hVii, hdot]; exact hden)
  rw [hsm, hVii, hdot]
  have hVx : V_bar.mulVec x.ofLp = κ.ofLp := rfl
  have hxV : Matrix.vecMul x.ofLp V_bar = κ.ofLp := by
    rw [← Matrix.mulVec_transpose, hV.isHermitian.isSymm.eq]
    rfl
  rw [hVx, hxV]
  have hmul_outer : V_bar * Matrix.vecMulVec x.ofLp κ.ofLp = Matrix.vecMulVec κ.ofLp κ.ofLp := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, κ, prelimKalmanGain_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [akfCovUpdate_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hmul_outer]
  rfl

/-- **Positive definiteness of the AKF posterior covariance** (`\eqref{V_t.update}`):
when $\overline{V}_t \succ 0$ and $h_t > 0$, $V_t = \overline{V}_t (I - x_t \kappa_t^\top \alpha_t)$
is symmetric positive definite. -/
theorem akfCovUpdate_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V_bar : Matrix ι ι ℝ} (hV : V_bar.PosDef) {h_t : ℝ} (hh : 0 < h_t)
    (x : EuclideanSpace ℝ ι) :
    (akfCovUpdate V_bar x (prelimKalmanGain V_bar x)
      (gainMultiplier h_t (predSecondMoment x (prelimKalmanGain V_bar x)))).PosDef := by
  rw [← inv_precision_eq_akfCovUpdate hV hh x]
  exact (posDef_inv_add_smul_vecMulVec hV hh.le x).inv

/-- **Exact Gaussian conjugacy of the unnormalized posterior** (`\eqref{y_t.Gaussian}`,
`\eqref{mu_t.from.max}`–`\eqref{V_t.from.Hessian}`): when the measurement noise is zero-mean
Gaussian $\mathcal{N}(0, v_\eta)$ with $v_\eta > 0$ and $\overline{V}_t \succ 0$, the
unnormalized posterior $\phi(\theta_t \mid y_{1:t})$ is a positive constant (independent of
$\theta_t$) times the multivariate Gaussian density $\mathcal{N}(\theta_t; w_t, V_t)$ whose mean
$w_t$ and covariance $V_t$ coincide with the AKF updates at precision $h_t = v_\eta^{-1}$. -/
theorem unnormPosterior_gaussian_eq_const_mul_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lik : ℝ → ℝ} {v_η : ℝ} (hv : 0 < v_η)
    (hlik : ∀ e, lik e =
      TauCeti.Probability.multivariateGaussianPDFReal 0 (v_η • (1 : Matrix Unit Unit ℝ))
        (WithLp.toLp 2 fun _ ↦ e))
    (y : ℝ) (x w_prev : EuclideanSpace ℝ ι) {V_bar : Matrix ι ι ℝ} (hV : V_bar.PosDef) :
    let h_t := v_η⁻¹
    let κ := prelimKalmanGain V_bar x
    let s_t := predSecondMoment x κ
    let α_t := gainMultiplier h_t s_t
    let w_t := akfWeightUpdate w_prev κ α_t (predError y x w_prev)
    let V_t := akfCovUpdate V_bar x κ α_t
    ∃ C : ℝ, 0 < C ∧ ∀ θ : EuclideanSpace ℝ ι,
      unnormPosterior lik y x w_prev V_bar θ =
        C * TauCeti.Probability.multivariateGaussianPDFReal w_t V_t θ := by
  intro h_t κ s_t α_t w_t V_t
  have hh : 0 < h_t := inv_pos.mpr hv
  have hVt : V_t.PosDef := akfCovUpdate_posDef hV hh x
  have hP : (V_bar⁻¹ + h_t • Matrix.vecMulVec x.ofLp x.ofLp).PosDef :=
    posDef_inv_add_smul_vecMulVec hV hh.le x
  have hVt_inv : V_t⁻¹ = V_bar⁻¹ + h_t • Matrix.vecMulVec x.ofLp x.ofLp := by
    have hinv := inv_precision_eq_akfCovUpdate hV hh x
    change (V_bar⁻¹ + h_t • Matrix.vecMulVec x.ofLp x.ofLp)⁻¹ = V_t at hinv
    rw [← hinv]
    exact Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit)
  have hlik_eval (e : ℝ) :
      lik e = (2 * π) ^ (-(1 : ℝ) / 2) * v_η ^ (-(1 : ℝ) / 2) * exp (-(1 / 2) * h_t * e ^ 2) := by
    have hdet1 : (v_η • (1 : Matrix Unit Unit ℝ)).det = v_η := by
      simp
    have hinv1 : (v_η • (1 : Matrix Unit Unit ℝ))⁻¹ = v_η⁻¹ • (1 : Matrix Unit Unit ℝ) := by
      apply Matrix.inv_eq_right_inv
      ext u v
      cases u; cases v
      simp [hv.ne']
    have hmul1 :
        (((v_η⁻¹ • (1 : Matrix Unit Unit ℝ)).toEuclideanLin)
          (WithLp.toLp 2 fun _ : Unit ↦ e)).ofLp () = v_η⁻¹ * e := by
      simp
    have hq1 :
        inner ℝ ((WithLp.toLp 2 fun _ : Unit ↦ e) - 0)
            (((v_η⁻¹ • (1 : Matrix Unit Unit ℝ)).toEuclideanLin)
              ((WithLp.toLp 2 fun _ : Unit ↦ e) - 0)) =
          h_t * e ^ 2 := by
      simp only [sub_zero, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fintype.univ_punit, Finset.sum_singleton, hmul1, h_t]
      ring
    rw [hlik]
    simp only [TauCeti.Probability.multivariateGaussianPDFReal_def]
    rw [hdet1, hinv1, hq1]
    simp only [Fintype.card_unit, Nat.cast_one]
    congr 2
    ring
  have hVbar_det : 0 < V_bar.det := hV.det_pos
  have hVt_det : 0 < V_t.det := hVt.det_pos
  have hdet_cancel : V_t.det ^ ((1 : ℝ) / 2) * V_t.det ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hVt_det]
    norm_num
  refine ⟨(2 * π) ^ (-(1 : ℝ) / 2) * v_η ^ (-(1 : ℝ) / 2) * V_bar.det ^ (-(1 : ℝ) / 2) *
      V_t.det ^ ((1 : ℝ) / 2) * exp (quadSurrogateObj h_t 0 y x w_prev V_bar w_t),
    by positivity, fun θ ↦ ?_⟩
  have hsub := quadSurrogateObj_sub_eq h_t 0 y x w_prev hV hh θ
  change quadSurrogateObj h_t 0 y x w_prev V_bar w_t -
      quadSurrogateObj h_t 0 y x w_prev V_bar θ =
    (1 / 2) * ⟪θ - w_t,
      (V_bar⁻¹ + h_t • Matrix.vecMulVec x.ofLp x.ofLp).toEuclideanLin (θ - w_t)⟫ at hsub
  rw [← hVt_inv] at hsub
  have hexp_eq :
      -(1 / 2) * h_t * (y - ⟪x, θ⟫) ^ 2 +
        (-⟪θ - w_prev, V_bar⁻¹.toEuclideanLin (θ - w_prev)⟫ / 2) =
      quadSurrogateObj h_t 0 y x w_prev V_bar w_t +
        (-⟪θ - w_t, V_t⁻¹.toEuclideanLin (θ - w_t)⟫ / 2) := by
    have hqθ :
        quadSurrogateObj h_t 0 y x w_prev V_bar θ =
          -(1 / 2) * h_t * (y - ⟪x, θ⟫) ^ 2 -
            (1 / 2) * ⟪θ - w_prev, V_bar⁻¹.toEuclideanLin (θ - w_prev)⟫ := by
      simp [quadSurrogateObj_def, quadMinorizer_def]
    linarith
  rw [unnormPosterior_def, hlik_eval, TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  calc ((2 * π) ^ (-(1 : ℝ) / 2) * v_η ^ (-(1 : ℝ) / 2) *
          exp (-(1 / 2) * h_t * (y - ⟪x, θ⟫) ^ 2)) *
        ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * V_bar.det ^ (-(1 : ℝ) / 2) *
          exp (-⟪θ - w_prev, V_bar⁻¹.toEuclideanLin (θ - w_prev)⟫ / 2))
      = ((2 * π) ^ (-(1 : ℝ) / 2) * v_η ^ (-(1 : ℝ) / 2) * V_bar.det ^ (-(1 : ℝ) / 2)) *
          ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
            exp (-(1 / 2) * h_t * (y - ⟪x, θ⟫) ^ 2 +
              (-⟪θ - w_prev, V_bar⁻¹.toEuclideanLin (θ - w_prev)⟫ / 2))) := by
          rw [Real.exp_add]
          ring
    _ = ((2 * π) ^ (-(1 : ℝ) / 2) * v_η ^ (-(1 : ℝ) / 2) * V_bar.det ^ (-(1 : ℝ) / 2) *
          (V_t.det ^ ((1 : ℝ) / 2) * V_t.det ^ (-(1 : ℝ) / 2))) *
          ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
            exp (quadSurrogateObj h_t 0 y x w_prev V_bar w_t +
              (-⟪θ - w_t, V_t⁻¹.toEuclideanLin (θ - w_t)⟫ / 2))) := by
          rw [hdet_cancel, mul_one, hexp_eq]
    _ = ((2 * π) ^ (-(1 : ℝ) / 2) * v_η ^ (-(1 : ℝ) / 2) * V_bar.det ^ (-(1 : ℝ) / 2) *
          V_t.det ^ ((1 : ℝ) / 2) * exp (quadSurrogateObj h_t 0 y x w_prev V_bar w_t)) *
          ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * V_t.det ^ (-(1 : ℝ) / 2) *
            exp (-⟪θ - w_t, V_t⁻¹.toEuclideanLin (θ - w_t)⟫ / 2)) := by
          rw [Real.exp_add]
          ring

/-- **Equivalence with the general Kalman gain** (`\eqref{partial.Kalman.gain.full}`,
`\eqref{a_t.definition}`): for the one-row observation matrix $H = x_t^\top$ (`Matrix Unit ι ℝ`)
and scalar noise variance $R = h_t^{-1} I_1$ (`Matrix Unit Unit ℝ`),
`ProbabilityTheory.kalmanFilterGain` equals $\alpha_t \kappa_t$. -/
theorem kalmanFilterGain_oneRow_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V_bar : Matrix ι ι ℝ} (hV : V_bar.PosDef) {h_t : ℝ} (hh : 0 < h_t)
    (x : EuclideanSpace ℝ ι) :
    let H : Matrix Unit ι ℝ := Matrix.of fun _ j ↦ x j
    let R : Matrix Unit Unit ℝ := Matrix.diagonal fun _ ↦ h_t⁻¹
    let κ := prelimKalmanGain V_bar x
    let α_t := gainMultiplier h_t (predSecondMoment x κ)
    ProbabilityTheory.kalmanFilterGain H R V_bar = Matrix.of fun i _ ↦ (α_t • κ) i := by
  intro H R κ α_t
  have hs_nonneg : 0 ≤ predSecondMoment x κ := inner_toEuclideanLin_nonneg_of_posDef hV x
  have hden : 1 + h_t * predSecondMoment x κ ≠ 0 := by nlinarith
  have hS : H * V_bar * H.transpose + R =
      Matrix.diagonal fun _ : Unit ↦ predSecondMoment x κ + h_t⁻¹ := by
    ext u v
    cases u; cases v
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      ↓reduceIte, H, R, Matrix.of_apply, predSecondMoment_def, κ, prelimKalmanGain_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsym : V_bar i j = V_bar j i := congrFun₂ hV.isHermitian.isSymm.eq j i
    rw [hsym]
    ring
  have hSinv : (H * V_bar * H.transpose + R)⁻¹ = Matrix.diagonal fun _ : Unit ↦ α_t := by
    rw [hS]
    apply Matrix.inv_eq_right_inv
    ext u v
    cases u; cases v
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ↓reduceIte, Matrix.one_apply_eq,
      Fintype.univ_punit, Finset.sum_singleton, α_t, gainMultiplier_def]
    field_simp [hh.ne', hden]
    ring
  rw [ProbabilityTheory.kalmanFilterGain_def, hSinv]
  ext i u
  cases u
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, ↓reduceIte,
    H, Matrix.of_apply, κ, Fintype.univ_punit, Finset.sum_singleton]
  have hrhs : (α_t • prelimKalmanGain V_bar x).ofLp i =
      α_t * ∑ j : ι, V_bar i j * x.ofLp j := by
    simp [prelimKalmanGain_apply]
  rw [hrhs, mul_comm]

/-- **Equivalence with the general Kalman measurement-update covariance** (`\eqref{V_t.update}`):
for the one-row observation matrix $H = x_t^\top$ (`Matrix Unit ι ℝ`) and noise variance
$R = h_t^{-1} I_1$, `ProbabilityTheory.kalmanMeasUpdateCov` equals `akfCovUpdate`. -/
theorem kalmanMeasUpdateCov_oneRow_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V_bar : Matrix ι ι ℝ} (hV : V_bar.PosDef) {h_t : ℝ} (hh : 0 < h_t)
    (x : EuclideanSpace ℝ ι) :
    let H : Matrix Unit ι ℝ := Matrix.of fun _ j ↦ x j
    let R : Matrix Unit Unit ℝ := Matrix.diagonal fun _ ↦ h_t⁻¹
    let κ := prelimKalmanGain V_bar x
    let α_t := gainMultiplier h_t (predSecondMoment x κ)
    ProbabilityTheory.kalmanMeasUpdateCov H R V_bar = akfCovUpdate V_bar x κ α_t := by
  intro H R κ α_t
  have hgain := kalmanFilterGain_oneRow_eq hV hh x
  change ProbabilityTheory.kalmanMeasUpdateCov H R V_bar = akfCovUpdate V_bar x κ α_t
  rw [ProbabilityTheory.kalmanMeasUpdateCov_eq_sub, akfCovUpdate_def, Matrix.mul_sub,
    Matrix.mul_one, hgain]
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Matrix.of_apply, H, κ, Fintype.univ_punit, Finset.sum_singleton]
  congr 1
  have hlhs :
      (gainMultiplier h_t (predSecondMoment x (prelimKalmanGain V_bar x)) •
        prelimKalmanGain V_bar x).ofLp i =
        α_t * ∑ m : ι, V_bar i m * x.ofLp m := by
    simp [α_t, κ, prelimKalmanGain_apply]
  simp only [hlhs, prelimKalmanGain_apply, smul_eq_mul, mul_assoc, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have hsym : V_bar m j = V_bar j m := congrFun₂ hV.isHermitian.isSymm.eq j m
  rw [hsym]
  ring

end CovarianceUpdateAndKalmanEquivalence

section MinorizationMaximizationAndIterations

/-- **Minorization–maximization ascent of the log-posterior objective**
(`\eqref{increase.objecfive.condition}`, `\eqref{minorization}`, `\eqref{minorization.equality}`):
if `quadMinorizer h_t C_q` globally minorizes $\ell$ with equality at
$e_t = y_t - x_t^\top w_{t-1}$, then the AKF update $w_t = w_{t-1} + \kappa_t \alpha_t e_t$ does not
decrease `logPosteriorObj`. -/
theorem logPosteriorObj_ge_of_minorizes {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℓ : ℝ → ℝ} {h_t C_q y : ℝ} {x w_prev : EuclideanSpace ℝ ι}
    {V_bar : Matrix ι ι ℝ} (hV : V_bar.PosDef) (hh : 0 < h_t)
    (hmin : ∀ e, quadMinorizer h_t C_q e ≤ ℓ e)
    (heq : quadMinorizer h_t C_q (predError y x w_prev) = ℓ (predError y x w_prev)) :
    let κ := prelimKalmanGain V_bar x
    let s_t := predSecondMoment x κ
    let α_t := gainMultiplier h_t s_t
    let w_t := akfWeightUpdate w_prev κ α_t (predError y x w_prev)
    logPosteriorObj ℓ y x w_prev V_bar w_prev ≤ logPosteriorObj ℓ y x w_prev V_bar w_t := by
  intro κ s_t α_t w_t
  have h1 : logPosteriorObj ℓ y x w_prev V_bar w_prev =
      quadSurrogateObj h_t C_q y x w_prev V_bar w_prev := by
    rw [logPosteriorObj_def, quadSurrogateObj_def, ← predError_def y x w_prev, heq]
  have h2 : quadSurrogateObj h_t C_q y x w_prev V_bar w_prev ≤
      quadSurrogateObj h_t C_q y x w_prev V_bar w_t :=
    quadSurrogateObj_le_akfWeightUpdate h_t C_q y x w_prev hV hh w_prev
  have h3 : quadSurrogateObj h_t C_q y x w_prev V_bar w_t ≤
      logPosteriorObj ℓ y x w_prev V_bar w_t := by
    rw [logPosteriorObj_def, quadSurrogateObj_def]
    exact sub_le_sub_right (hmin (y - ⟪x, w_t⟫)) _
  exact h1.le.trans (h2.trans h3)

/-- **Strict minorization–maximization ascent** (`\eqref{increase.objecfive.condition}`):
when $x_t \neq 0$ and $e_t = y_t - x_t^\top w_{t-1} \neq 0$, the update $w_t$ is distinct from
$w_{t-1}$ and strictly increases `logPosteriorObj`. -/
theorem logPosteriorObj_gt_of_minorizes {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℓ : ℝ → ℝ} {h_t C_q y : ℝ} {x w_prev : EuclideanSpace ℝ ι}
    {V_bar : Matrix ι ι ℝ} (hV : V_bar.PosDef) (hh : 0 < h_t)
    (hx : x ≠ 0) (he : predError y x w_prev ≠ 0)
    (hmin : ∀ e, quadMinorizer h_t C_q e ≤ ℓ e)
    (heq : quadMinorizer h_t C_q (predError y x w_prev) = ℓ (predError y x w_prev)) :
    let κ := prelimKalmanGain V_bar x
    let s_t := predSecondMoment x κ
    let α_t := gainMultiplier h_t s_t
    let w_t := akfWeightUpdate w_prev κ α_t (predError y x w_prev)
    logPosteriorObj ℓ y x w_prev V_bar w_prev < logPosteriorObj ℓ y x w_prev V_bar w_t := by
  intro κ s_t α_t w_t
  have hne : w_prev ≠ w_t := by
    intro hw
    have hsmul : (α_t * predError y x w_prev) • κ = 0 := by
      have : w_prev + (α_t * predError y x w_prev) • κ = w_prev + 0 := by
        simpa [w_t, akfWeightUpdate_def] using hw.symm
      exact add_left_cancel this
    have hs_nonneg : 0 ≤ s_t := inner_toEuclideanLin_nonneg_of_posDef hV x
    have hα : α_t ≠ 0 := div_ne_zero hh.ne' (by nlinarith)
    have hκ : κ = 0 := (smul_eq_zero.mp hsmul).resolve_left (mul_ne_zero hα he)
    have hx_zero : x = 0 := by
      rw [← inv_toEuclideanLin_toEuclideanLin hV x]
      change V_bar⁻¹.toEuclideanLin κ = 0
      rw [hκ, map_zero]
    exact hx hx_zero
  have h1 : logPosteriorObj ℓ y x w_prev V_bar w_prev =
      quadSurrogateObj h_t C_q y x w_prev V_bar w_prev := by
    rw [logPosteriorObj_def, quadSurrogateObj_def, ← predError_def y x w_prev, heq]
  have hle : quadSurrogateObj h_t C_q y x w_prev V_bar w_prev ≤
      quadSurrogateObj h_t C_q y x w_prev V_bar w_t :=
    quadSurrogateObj_le_akfWeightUpdate h_t C_q y x w_prev hV hh w_prev
  have hnot_eq : quadSurrogateObj h_t C_q y x w_prev V_bar w_prev ≠
      quadSurrogateObj h_t C_q y x w_prev V_bar w_t :=
    mt (quadSurrogateObj_eq_iff_eq_akfWeightUpdate h_t C_q y x w_prev hV hh w_prev).mp hne
  have h2 : quadSurrogateObj h_t C_q y x w_prev V_bar w_prev <
      quadSurrogateObj h_t C_q y x w_prev V_bar w_t :=
    lt_of_le_of_ne hle hnot_eq
  have h3 : quadSurrogateObj h_t C_q y x w_prev V_bar w_t ≤
      logPosteriorObj ℓ y x w_prev V_bar w_t := by
    rw [logPosteriorObj_def, quadSurrogateObj_def]
    exact sub_le_sub_right (hmin (y - ⟪x, w_t⟫)) _
  exact lt_of_lt_of_le (h1 ▸ h2) h3

/-- **Single-iteration equivalence ($I = 0$)** (`\eqref{w_t.0}`–`\eqref{w_t.I+1}`):
after $I = 0$ refinement steps, $w_{t, 1}$ coincides with the one-step AKF update
$w_{t-1} + \kappa_t \alpha_{t, 0} e_{t, 0}$. -/
theorem iterAKFWeight_one {ι : Type*} [Fintype ι] (h : ℝ → ℝ) (y : ℝ)
    (x w_prev κ : EuclideanSpace ℝ ι) (s_t : ℝ) :
    iterAKFWeight h y x w_prev κ s_t 1 =
      akfWeightUpdate w_prev κ (gainMultiplier (h (predError y x w_prev)) s_t)
        (predError y x w_prev) := rfl

/-- **Invariance under constant curvature** (`\eqref{w_t.update.iterations}`):
when the curvature function $h$ is constant (as in the Gaussian noise model $h(e) = v_\eta^{-1}$),
every iterative step $w_{t, i+1}$ equals the first-step update $w_{t, 1}$. -/
theorem iterAKFWeight_const {ι : Type*} [Fintype ι] {h : ℝ → ℝ}
    (hh_const : ∀ e₁ e₂, h e₁ = h e₂) (y : ℝ)
    (x w_prev κ : EuclideanSpace ℝ ι) (s_t : ℝ) (i : ℕ) :
    iterAKFWeight h y x w_prev κ s_t (i + 1) = iterAKFWeight h y x w_prev κ s_t 1 := by
  rw [iterAKFWeight_succ, iterAKFWeight_one,
    hh_const (predError y x (iterAKFWeight h y x w_prev κ s_t i)) (predError y x w_prev)]

/-- **One-step MM monotonicity of the iterative AKF recursion** (`\eqref{w_t.0}`–`\eqref{w_t.I+1}`):
if at every residual $e_0$ the tangent quadratic minorizer with curvature $h(e_0) > 0$ globally
minorizes $\ell$, then each iteration $w_{t, i} \mapsto w_{t, i+1}$ does not decrease
`logPosteriorObj`. -/
theorem logPosteriorObj_iterAKFWeight_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℓ h : ℝ → ℝ} {y : ℝ} {x w_prev : EuclideanSpace ℝ ι}
    {V_bar : Matrix ι ι ℝ} (hV : V_bar.PosDef) (hh_pos : ∀ e, 0 < h e)
    (hmin : ∀ e₀ e, quadMinorizer (h e₀) (ℓ e₀ + (1 / 2) * h e₀ * e₀ ^ 2) e ≤ ℓ e)
    (i : ℕ) :
    let κ := prelimKalmanGain V_bar x
    let s_t := predSecondMoment x κ
    logPosteriorObj ℓ y x w_prev V_bar (iterAKFWeight h y x w_prev κ s_t i) ≤
      logPosteriorObj ℓ y x w_prev V_bar (iterAKFWeight h y x w_prev κ s_t (i + 1)) := by
  intro κ s_t
  let w_i := iterAKFWeight h y x w_prev κ s_t i
  let e_i := predError y x w_i
  let h_i := h e_i
  let C_i := ℓ e_i + (1 / 2) * h_i * e_i ^ 2
  have h1 : logPosteriorObj ℓ y x w_prev V_bar w_i =
      quadSurrogateObj h_i C_i y x w_prev V_bar w_i := by
    rw [logPosteriorObj_def, quadSurrogateObj_def, quadMinorizer_def]
    have herr : y - ⟪x, w_i⟫ = e_i := rfl
    rw [herr]
    simp only [C_i]
    ring
  have h2 : quadSurrogateObj h_i C_i y x w_prev V_bar w_i ≤
      quadSurrogateObj h_i C_i y x w_prev V_bar (iterAKFWeight h y x w_prev κ s_t (i + 1)) := by
    rw [iterAKFWeight_succ]
    exact quadSurrogateObj_le_akfWeightUpdate h_i C_i y x w_prev hV (hh_pos e_i) w_i
  have h3 : quadSurrogateObj h_i C_i y x w_prev V_bar (iterAKFWeight h y x w_prev κ s_t (i + 1)) ≤
      logPosteriorObj ℓ y x w_prev V_bar (iterAKFWeight h y x w_prev κ s_t (i + 1)) := by
    rw [logPosteriorObj_def, quadSurrogateObj_def]
    exact sub_le_sub_right (hmin e_i (y - ⟪x, iterAKFWeight h y x w_prev κ s_t (i + 1)⟫)) _
  exact h1.le.trans (h2.trans h3)

/-- **Monotonicity of `logPosteriorObj` along the entire iterative AKF trajectory**
(`\eqref{w_t.0}`–`\eqref{w_t.I+1}`). -/
theorem logPosteriorObj_iterAKFWeight_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℓ h : ℝ → ℝ} {y : ℝ} {x w_prev : EuclideanSpace ℝ ι}
    {V_bar : Matrix ι ι ℝ} (hV : V_bar.PosDef) (hh_pos : ∀ e, 0 < h e)
    (hmin : ∀ e₀ e, quadMinorizer (h e₀) (ℓ e₀ + (1 / 2) * h e₀ * e₀ ^ 2) e ≤ ℓ e) :
    let κ := prelimKalmanGain V_bar x
    let s_t := predSecondMoment x κ
    Monotone fun i ↦ logPosteriorObj ℓ y x w_prev V_bar (iterAKFWeight h y x w_prev κ s_t i) :=
  monotone_nat_of_le_succ (logPosteriorObj_iterAKFWeight_step hV hh_pos hmin)

end MinorizationMaximizationAndIterations

end Papers.arxiv_2502_18325
