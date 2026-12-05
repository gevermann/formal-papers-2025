module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizamudheen V, Riyasudheen TK, Noufal
   Asharaf, Shefeeq T, "Modified Cubic B-spline Based Differential Quadrature Methods for
   Time-fractional Black-Scholes Equation", arXiv:2508.06780, https://arxiv.org/abs/2508.06780.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.CaputoL1
public import Papers.arxiv_2508_06780.ContinuousModel

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Numerical Error Norms, Convergence Orders, and Analytical Test Problems

Formalizes Section 4 (equations (4.1)–(4.6), Example 4.1, and Example 4.2) of Nizamudheen,
Riyasudheen, Asharaf, and Shefeeq (`arXiv:2508.06780`):

- Discrete $L_2$ and $L_\infty$ error norms (equations (4.1)–(4.2)) on uniform spatial grids of
  $M + 1$ nodes, together with nonnegativity, self-vanishing, definiteness, and supremum-norm
  characterizations.
- Empirical spatial and temporal orders of convergence $OC_s$ and $OC_\eta$ (equations (4.3)–(4.4))
  and exact recovery of the exponent $p$ for power-law error profiles $E(h) = C h^p$.
- Closed-form Caputo fractional derivative of $\eta \mapsto (\eta + 1)^2$ anchored at $0$.
- Analytical verification of Example 4.1 (homogeneous boundary conditions, equation (4.5)) and
  Example 4.2 (nonhomogeneous boundary conditions, equation (4.6)), showing that the exact
  solutions satisfy the boundary conditions, initial conditions, and the forward time-fractional
  Black–Scholes PDE `SatisfiesForwardTFBSE` for arbitrary and benchmark parameter sets.

All declarations are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Set

namespace Papers.arxiv_2508_06780

/-! ### Discrete Error Norms and Convergence Orders (Equations (4.1)–(4.4)) -/

/-- Discrete $L_2$ norm error on a uniform spatial grid with step size $h$ and $M + 1$ nodes
(equation (4.1)):
$$L_2 = \sqrt{h \sum_{j=0}^{M} \left|u_j - \tilde{u}_j\right|^2}.$$ -/
noncomputable def discreteL2Error (h : ℝ) {M : ℕ} (u uApprox : Fin (M + 1) → ℝ) : ℝ :=
  Real.sqrt (h * ∑ j : Fin (M + 1), |u j - uApprox j| ^ 2)

/-- Definitional unfolding of `discreteL2Error`. -/
theorem discreteL2Error_def (h : ℝ) {M : ℕ} :
    discreteL2Error h (M := M) =
      fun u uApprox ↦ Real.sqrt (h * ∑ j : Fin (M + 1), |u j - uApprox j| ^ 2) := by
  delta discreteL2Error
  rfl

/-- Evaluation formula for `discreteL2Error`. -/
@[simp, grind =] theorem discreteL2Error_apply (h : ℝ) {M : ℕ} (u uApprox : Fin (M + 1) → ℝ) :
    discreteL2Error h u uApprox =
      Real.sqrt (h * ∑ j : Fin (M + 1), |u j - uApprox j| ^ 2) := by
  delta discreteL2Error
  rfl

/-- Discrete $L_\infty$ (supremum) norm error on a grid of $M + 1$ nodes (equation (4.2)):
$$L_\infty = \max_{0 \leq j \leq M} \left|u_j - \tilde{u}_j\right|.$$ -/
noncomputable def discreteLInfError {M : ℕ} (u uApprox : Fin (M + 1) → ℝ) : ℝ :=
  ‖u - uApprox‖

/-- Definitional unfolding of `discreteLInfError`. -/
theorem discreteLInfError_def {M : ℕ} :
    discreteLInfError (M := M) = fun u uApprox ↦ ‖u - uApprox‖ := by
  delta discreteLInfError
  rfl

/-- Evaluation formula for `discreteLInfError`. -/
@[simp, grind =] theorem discreteLInfError_apply {M : ℕ} (u uApprox : Fin (M + 1) → ℝ) :
    discreteLInfError u uApprox = ‖u - uApprox‖ := by
  delta discreteLInfError
  rfl

/-- Spatial order of convergence $OC_s$ from errors $E_1, E_2$ at spatial mesh sizes $h_1, h_2$
(equation (4.3)):
$$OC_s = \frac{\log(E_1 / E_2)}{\log(h_1 / h_2)}.$$ -/
noncomputable def spatialOrderOfConvergence (E₁ E₂ h₁ h₂ : ℝ) : ℝ :=
  Real.log (E₁ / E₂) / Real.log (h₁ / h₂)

/-- Definitional unfolding of `spatialOrderOfConvergence`. -/
theorem spatialOrderOfConvergence_def :
    spatialOrderOfConvergence =
      fun E₁ E₂ h₁ h₂ ↦ Real.log (E₁ / E₂) / Real.log (h₁ / h₂) := by
  delta spatialOrderOfConvergence
  rfl

/-- Evaluation formula for `spatialOrderOfConvergence`. -/
@[simp, grind =] theorem spatialOrderOfConvergence_apply (E₁ E₂ h₁ h₂ : ℝ) :
    spatialOrderOfConvergence E₁ E₂ h₁ h₂ = Real.log (E₁ / E₂) / Real.log (h₁ / h₂) := by
  delta spatialOrderOfConvergence
  rfl

/-- Temporal order of convergence $OC_\eta$ from errors $E_1, E_2$ at time step sizes $k_1, k_2$
(equation (4.4)):
$$OC_\eta = \frac{\log(E_1 / E_2)}{\log(k_1 / k_2)}.$$ -/
noncomputable def temporalOrderOfConvergence (E₁ E₂ k₁ k₂ : ℝ) : ℝ :=
  Real.log (E₁ / E₂) / Real.log (k₁ / k₂)

/-- Definitional unfolding of `temporalOrderOfConvergence`. -/
theorem temporalOrderOfConvergence_def :
    temporalOrderOfConvergence =
      fun E₁ E₂ k₁ k₂ ↦ Real.log (E₁ / E₂) / Real.log (k₁ / k₂) := by
  delta temporalOrderOfConvergence
  rfl

/-- Evaluation formula for `temporalOrderOfConvergence`. -/
@[simp, grind =] theorem temporalOrderOfConvergence_apply (E₁ E₂ k₁ k₂ : ℝ) :
    temporalOrderOfConvergence E₁ E₂ k₁ k₂ = Real.log (E₁ / E₂) / Real.log (k₁ / k₂) := by
  delta temporalOrderOfConvergence
  rfl

/-- The discrete $L_2$ error is always nonnegative. -/
theorem discreteL2Error_nonneg (h : ℝ) {M : ℕ} (u uApprox : Fin (M + 1) → ℝ) :
    0 ≤ discreteL2Error h u uApprox :=
  Real.sqrt_nonneg _

/-- The discrete $L_2$ error between a grid vector and itself is zero. -/
theorem discreteL2Error_self (h : ℝ) {M : ℕ} (u : Fin (M + 1) → ℝ) :
    discreteL2Error h u u = 0 := by
  simp [discreteL2Error_apply]

/-- For positive spatial step size $h > 0$, the discrete $L_2$ error vanishes if and only if
$u = \tilde{u}$. -/
theorem discreteL2Error_eq_zero_iff {h : ℝ} (hh : 0 < h) {M : ℕ}
    (u uApprox : Fin (M + 1) → ℝ) :
    discreteL2Error h u uApprox = 0 ↔ u = uApprox := by
  rw [discreteL2Error_apply]
  have hsum_nn : 0 ≤ ∑ j : Fin (M + 1), |u j - uApprox j| ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  rw [Real.sqrt_eq_zero (mul_nonneg hh.le hsum_nn), mul_eq_zero, or_iff_right hh.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, abs_eq_zero, sub_eq_zero]
  exact funext_iff.symm

/-- The discrete $L_\infty$ error is always nonnegative. -/
theorem discreteLInfError_nonneg {M : ℕ} (u uApprox : Fin (M + 1) → ℝ) :
    0 ≤ discreteLInfError u uApprox :=
  norm_nonneg _

/-- The discrete $L_\infty$ error between a grid vector and itself is zero. -/
theorem discreteLInfError_self {M : ℕ} (u : Fin (M + 1) → ℝ) :
    discreteLInfError u u = 0 := by
  simp [discreteLInfError_apply]

/-- The discrete $L_\infty$ error equals the maximum pointwise absolute error
$\max_{0 \leq j \leq M} |u_j - \tilde{u}_j|$. -/
theorem discreteLInfError_eq_sup' {M : ℕ} (u uApprox : Fin (M + 1) → ℝ) :
    discreteLInfError u uApprox =
      Finset.sup' Finset.univ Finset.univ_nonempty (fun j ↦ |u j - uApprox j|) := by
  rw [discreteLInfError_apply]
  refine le_antisymm ?_ ?_
  · rw [Pi.norm_def]
    have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |u j - uApprox j|) :=
      le_trans (abs_nonneg _)
        (Finset.le_sup' (fun j ↦ |u j - uApprox j|) (Finset.mem_univ 0))
    have hle : (Finset.univ.sup fun b ↦ ‖(u - uApprox) b‖₊) ≤
        ⟨Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |u j - uApprox j|), hsup_nn⟩ := by
      refine Finset.sup_le fun j _ ↦ ?_
      exact Subtype.mk_le_mk.mpr
        (Finset.le_sup' (fun i ↦ |u i - uApprox i|) (Finset.mem_univ j))
    exact NNReal.coe_le_coe.mpr hle
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm (u - uApprox) j

/-- Exact recovery of the spatial convergence order $p$ from power-law errors $E_i = C h_i^p$
for $C > 0$, $h_1, h_2 > 0$, and $h_1 \neq h_2$. -/
theorem spatialOrderOfConvergence_pow {C h₁ h₂ p : ℝ}
    (hC : 0 < C) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hne : h₁ ≠ h₂) :
    spatialOrderOfConvergence (C * h₁ ^ p) (C * h₂ ^ p) h₁ h₂ = p := by
  rw [spatialOrderOfConvergence_apply, mul_div_mul_left _ _ hC.ne',
    ← Real.div_rpow hh₁.le hh₂.le, Real.log_rpow (div_pos hh₁ hh₂)]
  have hne_one : h₁ / h₂ ≠ 1 := (div_eq_one_iff_eq hh₂.ne').not.mpr hne
  have hlog_ne : Real.log (h₁ / h₂) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (div_pos hh₁ hh₂) hne_one
  exact mul_div_cancel_right₀ p hlog_ne

/-- Exact recovery of the temporal convergence order $p$ from power-law errors $E_i = C k_i^p$
for $C > 0$, $k_1, k_2 > 0$, and $k_1 \neq k_2$. -/
theorem temporalOrderOfConvergence_pow {C k₁ k₂ p : ℝ}
    (hC : 0 < C) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hne : k₁ ≠ k₂) :
    temporalOrderOfConvergence (C * k₁ ^ p) (C * k₂ ^ p) k₁ k₂ = p :=
  spatialOrderOfConvergence_pow hC hk₁ hk₂ hne

/-! ### Caputo Fractional Derivative of $(\eta + 1)^2$ -/

private lemma caputoDeriv_id_zero {α η : ℝ} (hα1 : α < 1) (hη : 0 < η) :
    caputoDeriv α 0 (fun t : ℝ ↦ t) η = η ^ (1 - α) / Real.Gamma (2 - α) := by
  have hpow := caputoDeriv_sub_rpow (α := α) (β := 1) (a := 0) (x := η) hα1 zero_lt_one hη
  have hcongr : (fun t : ℝ ↦ (t - 0) ^ (1 : ℝ)) = fun t : ℝ ↦ t := by
    ext t
    simp
  rw [hcongr] at hpow
  rw [div_eq_inv_mul]
  simpa [show (1 : ℝ) + 1 = 2 by ring, show (1 : ℝ) + 1 - α = 2 - α by ring,
    Real.Gamma_nat_eq_factorial 1] using hpow

private lemma caputoDeriv_const_mul_of_differentiable (α a c : ℝ) {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (x : ℝ) :
    caputoDeriv α a (fun t ↦ c * f t) x = c * caputoDeriv α a f x := by
  rw [caputoDeriv_def, caputoDeriv_def]
  have hd : (deriv fun t ↦ c * f t) = c • deriv f := by
    ext t
    exact deriv_const_mul c (hf t)
  rw [hd, riemannLiouvilleIntegral_const_smul, smul_eq_mul]

/-- Closed-form Caputo fractional derivative of $t \mapsto (t + 1)^2$ anchored at $0$: for
$\alpha < 1$ and $\eta > 0$,
$${}_0^C D_\eta^\alpha \bigl((\eta + 1)^2\bigr) =
\frac{2\eta^{2-\alpha}}{\Gamma(3-\alpha)} + \frac{2\eta^{1-\alpha}}{\Gamma(2-\alpha)}.$$ -/
theorem caputoDeriv_add_one_sq {α η : ℝ} (hα : α < 1) (hη : 0 < η) :
    caputoDeriv α 0 (fun t : ℝ ↦ (t + 1) ^ 2) η =
      2 * η ^ (2 - α) / Real.Gamma (3 - α) + 2 * η ^ (1 - α) / Real.Gamma (2 - α) := by
  have hd_add_one : (deriv fun t : ℝ ↦ (t + 1) ^ 2) =
      (deriv fun t : ℝ ↦ t ^ 2) + (2 : ℝ) • (deriv fun t : ℝ ↦ t) := by
    ext t
    have h1 : HasDerivAt (fun s : ℝ ↦ (s + 1) ^ 2) (2 * (t + 1)) t := by
      have hmul := ((hasDerivAt_id' t).add_const 1).mul ((hasDerivAt_id' t).add_const 1)
      have hmul' : HasDerivAt (fun s : ℝ ↦ (s + 1) ^ 2) (1 * (t + 1) + (t + 1) * 1) t :=
        hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp [Pi.mul_apply, sq])
      exact hmul'.congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      have hmul := (hasDerivAt_id' t).mul (hasDerivAt_id' t)
      have hmul' : HasDerivAt (fun s : ℝ ↦ s ^ 2) (1 * t + t * 1) t :=
        hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp [Pi.mul_apply, sq])
      exact hmul'.congr_deriv (by ring)
    have h3 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id' t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1.deriv, h2.deriv, h3.deriv]
    ring
  have hd_sq_cont : ContinuousOn (deriv fun t : ℝ ↦ t ^ 2) (Icc 0 η) := by
    have hfun : (deriv fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ 2 * t := by
      ext t
      have hmul := (hasDerivAt_id' t).mul (hasDerivAt_id' t)
      have hmul' : HasDerivAt (fun s : ℝ ↦ s ^ 2) (1 * t + t * 1) t :=
        hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp [Pi.mul_apply, sq])
      exact (hmul'.congr_deriv (by ring)).deriv
    rw [hfun]
    fun_prop
  have hd_id_cont : ContinuousOn ((2 : ℝ) • deriv fun t : ℝ ↦ t) (Icc 0 η) := by
    have hfun : ((2 : ℝ) • deriv fun t : ℝ ↦ t) = fun _ : ℝ ↦ (2 : ℝ) := by
      ext t
      simp
    rw [hfun]
    exact continuousOn_const
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  rw [caputoDeriv_def, hd_add_one,
    riemannLiouvilleIntegral_add (hd_sq_cont.riemannLiouvilleIntegrable h1α)
      (hd_id_cont.riemannLiouvilleIntegrable h1α),
    riemannLiouvilleIntegral_const_smul, smul_eq_mul, ← caputoDeriv_def, ← caputoDeriv_def,
    caputoDeriv_sq_zero hα hη, caputoDeriv_id_zero hα hη]
  ring

/-! ### Example 4.1 (Homogeneous Boundary Conditions, Equation (4.5)) -/

/-- Exact analytical solution for Example 4.1 (Section 4, equation (4.5)):
$$u(s, \eta) = (\eta + 1)^2 s^2 (1 - s).$$ -/
def ex1Exact (s η : ℝ) : ℝ :=
  (η + 1) ^ 2 * s ^ 2 * (1 - s)

/-- Definitional unfolding of `ex1Exact`. -/
theorem ex1Exact_def :
    ex1Exact = fun s η ↦ (η + 1) ^ 2 * s ^ 2 * (1 - s) := by
  delta ex1Exact
  rfl

/-- Evaluation formula for `ex1Exact`. -/
@[simp, grind =] theorem ex1Exact_apply (s η : ℝ) :
    ex1Exact s η = (η + 1) ^ 2 * s ^ 2 * (1 - s) := by
  delta ex1Exact
  rfl

/-- Manufactured source term $f(s, \eta)$ for Example 4.1 (Section 4, equation (4.5)):
$$f(s, \eta) = \left(\frac{2\eta^{2-\alpha}}{\Gamma(3-\alpha)} +
\frac{2\eta^{1-\alpha}}{\Gamma(2-\alpha)}\right) s^2(1 - s) -
(\eta + 1)^2\left[a(2 - 6s) + b(2s - 3s^2) - c s^2(1 - s)\right].$$ -/
noncomputable def ex1Source (α a b c s η : ℝ) : ℝ :=
  (2 * η ^ (2 - α) / Real.Gamma (3 - α) + 2 * η ^ (1 - α) / Real.Gamma (2 - α)) *
      (s ^ 2 * (1 - s)) -
    (η + 1) ^ 2 * (a * (2 - 6 * s) + b * (2 * s - 3 * s ^ 2) - c * (s ^ 2 * (1 - s)))

/-- Definitional unfolding of `ex1Source`. -/
theorem ex1Source_def :
    ex1Source = fun α a b c s η ↦
      (2 * η ^ (2 - α) / Real.Gamma (3 - α) + 2 * η ^ (1 - α) / Real.Gamma (2 - α)) *
          (s ^ 2 * (1 - s)) -
        (η + 1) ^ 2 * (a * (2 - 6 * s) + b * (2 * s - 3 * s ^ 2) - c * (s ^ 2 * (1 - s))) := by
  delta ex1Source
  rfl

/-- Evaluation formula for `ex1Source`. -/
@[simp, grind =] theorem ex1Source_apply (α a b c s η : ℝ) :
    ex1Source α a b c s η =
      (2 * η ^ (2 - α) / Real.Gamma (3 - α) + 2 * η ^ (1 - α) / Real.Gamma (2 - α)) *
          (s ^ 2 * (1 - s)) -
        (η + 1) ^ 2 * (a * (2 - 6 * s) + b * (2 * s - 3 * s ^ 2) - c * (s ^ 2 * (1 - s))) := by
  delta ex1Source
  rfl

/-- Standard risk-free interest rate $r = 0.05 = \frac{1}{20}$ for Example 4.1. -/
noncomputable def ex1R : ℝ := 1 / 20

/-- Definitional unfolding of `ex1R`. -/
@[simp, grind =] theorem ex1R_def : ex1R = 1 / 20 := by
  delta ex1R
  rfl

/-- Standard volatility $\sigma = 0.25 = \frac{1}{4}$ for Example 4.1. -/
noncomputable def ex1Sigma : ℝ := 1 / 4

/-- Definitional unfolding of `ex1Sigma`. -/
@[simp, grind =] theorem ex1Sigma_def : ex1Sigma = 1 / 4 := by
  delta ex1Sigma
  rfl

/-- Standard diffusion coefficient $a = \frac{1}{2}\sigma^2$ for Example 4.1. -/
noncomputable def ex1A : ℝ := (1 / 2) * ex1Sigma ^ 2

/-- Definitional unfolding of `ex1A`. -/
theorem ex1A_def : ex1A = (1 / 2) * ex1Sigma ^ 2 := by
  delta ex1A
  rfl

/-- Standard convection coefficient $b = r - a$ for Example 4.1. -/
noncomputable def ex1B : ℝ := ex1R - ex1A

/-- Definitional unfolding of `ex1B`. -/
theorem ex1B_def : ex1B = ex1R - ex1A := by
  delta ex1B
  rfl

/-- Standard reaction coefficient $c = r$ for Example 4.1. -/
noncomputable def ex1C : ℝ := ex1R

/-- Definitional unfolding of `ex1C`. -/
theorem ex1C_def : ex1C = ex1R := by
  delta ex1C
  rfl

/-- Standard maturity horizon $T = 1$ for Example 4.1. -/
def ex1T : ℝ := 1

/-- Definitional unfolding of `ex1T`. -/
@[simp, grind =] theorem ex1T_def : ex1T = 1 := by
  delta ex1T
  rfl

/-- Left Dirichlet boundary condition $u(0, \eta) = 0$ for Example 4.1 (equation (4.5)). -/
theorem ex1Exact_bc_left (η : ℝ) : ex1Exact 0 η = 0 := by
  simp [ex1Exact_apply]

/-- Right Dirichlet boundary condition $u(1, \eta) = 0$ for Example 4.1 (equation (4.5)). -/
theorem ex1Exact_bc_right (η : ℝ) : ex1Exact 1 η = 0 := by
  simp [ex1Exact_apply]

/-- Initial condition $u(s, 0) = s^2(1 - s)$ for Example 4.1 (equation (4.5)). -/
theorem ex1Exact_ic (s : ℝ) : ex1Exact s 0 = s ^ 2 * (1 - s) := by
  simp [ex1Exact_apply]

/-- For all $\alpha < 1$, $\eta > 0$, and arbitrary coefficients $(a, b, c, s)$, `ex1Exact` solves
the forward time-fractional Black–Scholes PDE (equation (4.5)) with source term `ex1Source`. -/
theorem ex1Exact_satisfies_forwardTFBSE {α a b c s η : ℝ} (hα : α < 1) (hη : 0 < η) :
    SatisfiesForwardTFBSE α a b c (ex1Source α a b c) ex1Exact s η := by
  rw [satisfiesForwardTFBSE_iff]
  have htime : caputoDeriv α 0 (ex1Exact s) η =
      (s ^ 2 * (1 - s)) *
        (2 * η ^ (2 - α) / Real.Gamma (3 - α) + 2 * η ^ (1 - α) / Real.Gamma (2 - α)) := by
    have hfun : ex1Exact s = fun t : ℝ ↦ (s ^ 2 * (1 - s)) * (t + 1) ^ 2 := by
      ext t
      simp only [ex1Exact_apply]
      ring
    rw [hfun, caputoDeriv_const_mul_of_differentiable α 0 _ (by fun_prop) η,
      caputoDeriv_add_one_sq hα hη]
  have hd1_fun : (deriv fun s' ↦ ex1Exact s' η) =
      fun s' : ℝ ↦ (η + 1) ^ 2 * (2 * s' - 3 * s' ^ 2) := by
    ext s'
    have h1 : HasDerivAt (fun x : ℝ ↦ (η + 1) ^ 2 * x ^ 2 * (1 - x))
        (((0 : ℝ) * s' ^ 2 + (η + 1) ^ 2 * (2 * s' ^ 1 * 1)) * (1 - s') +
          (η + 1) ^ 2 * s' ^ 2 * (0 - 1)) s' :=
      (((hasDerivAt_const s' ((η + 1) ^ 2)).mul ((hasDerivAt_id' s').pow 2)).mul
        ((hasDerivAt_const s' 1).sub (hasDerivAt_id' s')))
    simp only [ex1Exact_apply, h1.deriv]
    ring
  have hd1 : deriv (fun s' ↦ ex1Exact s' η) s = (η + 1) ^ 2 * (2 * s - 3 * s ^ 2) := by
    rw [hd1_fun]
  have hd2 : deriv (fun s' ↦ deriv (fun s'' ↦ ex1Exact s'' η) s') s =
      (η + 1) ^ 2 * (2 - 6 * s) := by
    rw [hd1_fun]
    have h2 : HasDerivAt (fun x : ℝ ↦ (η + 1) ^ 2 * (2 * x - 3 * x ^ 2))
        ((0 : ℝ) * (2 * s - 3 * s ^ 2) +
          (η + 1) ^ 2 * ((0 * s + 2 * 1) - (0 * s ^ 2 + 3 * (2 * s ^ 1 * 1)))) s :=
      ((hasDerivAt_const s ((η + 1) ^ 2)).mul
        (((hasDerivAt_const s 2).mul (hasDerivAt_id' s)).sub
          ((hasDerivAt_const s 3).mul ((hasDerivAt_id' s).pow 2))))
    rw [h2.deriv]
    ring
  rw [htime, hd1, hd2, ex1Exact_apply, ex1Source_apply]
  ring

/-- Verification of Example 4.1 (equation (4.5)) at the benchmark parameter values
`ex1A`, `ex1B`, `ex1C`. -/
theorem ex1Params_satisfies_forwardTFBSE {α s η : ℝ} (hα : α < 1) (hη : 0 < η) :
    SatisfiesForwardTFBSE α ex1A ex1B ex1C (ex1Source α ex1A ex1B ex1C) ex1Exact s η :=
  ex1Exact_satisfies_forwardTFBSE hα hη

/-! ### Example 4.2 (Nonhomogeneous Boundary Conditions, Equation (4.6)) -/

/-- Exact analytical solution for Example 4.2 (Section 4, equation (4.6)):
$$u(s, \eta) = (\eta + 1)^2 (s^3 + s^2 + 1).$$ -/
def ex2Exact (s η : ℝ) : ℝ :=
  (η + 1) ^ 2 * (s ^ 3 + s ^ 2 + 1)

/-- Definitional unfolding of `ex2Exact`. -/
theorem ex2Exact_def :
    ex2Exact = fun s η ↦ (η + 1) ^ 2 * (s ^ 3 + s ^ 2 + 1) := by
  delta ex2Exact
  rfl

/-- Evaluation formula for `ex2Exact`. -/
@[simp, grind =] theorem ex2Exact_apply (s η : ℝ) :
    ex2Exact s η = (η + 1) ^ 2 * (s ^ 3 + s ^ 2 + 1) := by
  delta ex2Exact
  rfl

/-- Manufactured source term $f(s, \eta)$ for Example 4.2 (Section 4, equation (4.6)):
$$f(s, \eta) = \left(\frac{2\eta^{2-\alpha}}{\Gamma(3-\alpha)} +
\frac{2\eta^{1-\alpha}}{\Gamma(2-\alpha)}\right)(s^3 + s^2 + 1) -
(\eta + 1)^2\left[a(6s + 2) + b(2s + 3s^2) - c(s^3 + s^2 + 1)\right].$$ -/
noncomputable def ex2Source (α a b c s η : ℝ) : ℝ :=
  (2 * η ^ (2 - α) / Real.Gamma (3 - α) + 2 * η ^ (1 - α) / Real.Gamma (2 - α)) *
      (s ^ 3 + s ^ 2 + 1) -
    (η + 1) ^ 2 * (a * (6 * s + 2) + b * (2 * s + 3 * s ^ 2) - c * (s ^ 3 + s ^ 2 + 1))

/-- Definitional unfolding of `ex2Source`. -/
theorem ex2Source_def :
    ex2Source = fun α a b c s η ↦
      (2 * η ^ (2 - α) / Real.Gamma (3 - α) + 2 * η ^ (1 - α) / Real.Gamma (2 - α)) *
          (s ^ 3 + s ^ 2 + 1) -
        (η + 1) ^ 2 * (a * (6 * s + 2) + b * (2 * s + 3 * s ^ 2) - c * (s ^ 3 + s ^ 2 + 1)) := by
  delta ex2Source
  rfl

/-- Evaluation formula for `ex2Source`. -/
@[simp, grind =] theorem ex2Source_apply (α a b c s η : ℝ) :
    ex2Source α a b c s η =
      (2 * η ^ (2 - α) / Real.Gamma (3 - α) + 2 * η ^ (1 - α) / Real.Gamma (2 - α)) *
          (s ^ 3 + s ^ 2 + 1) -
        (η + 1) ^ 2 * (a * (6 * s + 2) + b * (2 * s + 3 * s ^ 2) - c * (s ^ 3 + s ^ 2 + 1)) := by
  delta ex2Source
  rfl

/-- Standard risk-free interest rate $r = 0.5 = \frac{1}{2}$ for Example 4.2. -/
noncomputable def ex2R : ℝ := 1 / 2

/-- Definitional unfolding of `ex2R`. -/
@[simp, grind =] theorem ex2R_def : ex2R = 1 / 2 := by
  delta ex2R
  rfl

/-- Standard diffusion coefficient $a = 1$ for Example 4.2. -/
def ex2A : ℝ := 1

/-- Definitional unfolding of `ex2A`. -/
@[simp, grind =] theorem ex2A_def : ex2A = 1 := by
  delta ex2A
  rfl

/-- Standard convection coefficient $b = r - a$ for Example 4.2. -/
noncomputable def ex2B : ℝ := ex2R - ex2A

/-- Definitional unfolding of `ex2B`. -/
theorem ex2B_def : ex2B = ex2R - ex2A := by
  delta ex2B
  rfl

/-- Standard reaction coefficient $c = r$ for Example 4.2. -/
noncomputable def ex2C : ℝ := ex2R

/-- Definitional unfolding of `ex2C`. -/
theorem ex2C_def : ex2C = ex2R := by
  delta ex2C
  rfl

/-- Standard maturity horizon $T = 1$ for Example 4.2. -/
def ex2T : ℝ := 1

/-- Definitional unfolding of `ex2T`. -/
@[simp, grind =] theorem ex2T_def : ex2T = 1 := by
  delta ex2T
  rfl

/-- Left nonhomogeneous Dirichlet boundary condition $u(0, \eta) = (\eta + 1)^2$ for Example 4.2
(equation (4.6)). -/
theorem ex2Exact_bc_left (η : ℝ) : ex2Exact 0 η = (η + 1) ^ 2 := by
  simp [ex2Exact_apply]

/-- Right nonhomogeneous Dirichlet boundary condition $u(1, \eta) = 3(\eta + 1)^2$ for Example 4.2
(equation (4.6)). -/
theorem ex2Exact_bc_right (η : ℝ) : ex2Exact 1 η = 3 * (η + 1) ^ 2 := by
  simp only [ex2Exact_apply]
  ring

/-- Initial condition $u(s, 0) = s^3 + s^2 + 1$ for Example 4.2 (equation (4.6)). -/
theorem ex2Exact_ic (s : ℝ) : ex2Exact s 0 = s ^ 3 + s ^ 2 + 1 := by
  simp [ex2Exact_apply]

/-- For all $\alpha < 1$, $\eta > 0$, and arbitrary coefficients $(a, b, c, s)$, `ex2Exact` solves
the forward time-fractional Black–Scholes PDE (equation (4.6)) with source term `ex2Source`. -/
theorem ex2Exact_satisfies_forwardTFBSE {α a b c s η : ℝ} (hα : α < 1) (hη : 0 < η) :
    SatisfiesForwardTFBSE α a b c (ex2Source α a b c) ex2Exact s η := by
  rw [satisfiesForwardTFBSE_iff]
  have htime : caputoDeriv α 0 (ex2Exact s) η =
      (s ^ 3 + s ^ 2 + 1) *
        (2 * η ^ (2 - α) / Real.Gamma (3 - α) + 2 * η ^ (1 - α) / Real.Gamma (2 - α)) := by
    have hfun : ex2Exact s = fun t : ℝ ↦ (s ^ 3 + s ^ 2 + 1) * (t + 1) ^ 2 := by
      ext t
      simp only [ex2Exact_apply]
      ring
    rw [hfun, caputoDeriv_const_mul_of_differentiable α 0 _ (by fun_prop) η,
      caputoDeriv_add_one_sq hα hη]
  have hd1_fun : (deriv fun s' ↦ ex2Exact s' η) =
      fun s' : ℝ ↦ (η + 1) ^ 2 * (2 * s' + 3 * s' ^ 2) := by
    ext s'
    have h1 : HasDerivAt (fun x : ℝ ↦ (η + 1) ^ 2 * (x ^ 3 + x ^ 2 + 1))
        ((0 : ℝ) * (s' ^ 3 + s' ^ 2 + 1) +
          (η + 1) ^ 2 * ((3 * s' ^ 2 * 1 + 2 * s' ^ 1 * 1) + 0)) s' :=
      ((hasDerivAt_const s' ((η + 1) ^ 2)).mul
        ((((hasDerivAt_id' s').pow 3).add ((hasDerivAt_id' s').pow 2)).add
          (hasDerivAt_const s' 1)))
    simp only [ex2Exact_apply, h1.deriv]
    ring
  have hd1 : deriv (fun s' ↦ ex2Exact s' η) s = (η + 1) ^ 2 * (2 * s + 3 * s ^ 2) := by
    rw [hd1_fun]
  have hd2 : deriv (fun s' ↦ deriv (fun s'' ↦ ex2Exact s'' η) s') s =
      (η + 1) ^ 2 * (6 * s + 2) := by
    rw [hd1_fun]
    have h2 : HasDerivAt (fun x : ℝ ↦ (η + 1) ^ 2 * (2 * x + 3 * x ^ 2))
        ((0 : ℝ) * (2 * s + 3 * s ^ 2) +
          (η + 1) ^ 2 * ((0 * s + 2 * 1) + (0 * s ^ 2 + 3 * (2 * s ^ 1 * 1)))) s :=
      ((hasDerivAt_const s ((η + 1) ^ 2)).mul
        (((hasDerivAt_const s 2).mul (hasDerivAt_id' s)).add
          ((hasDerivAt_const s 3).mul ((hasDerivAt_id' s).pow 2))))
    rw [h2.deriv]
    ring
  rw [htime, hd1, hd2, ex2Exact_apply, ex2Source_apply]
  ring

/-- Verification of Example 4.2 (equation (4.6)) at the benchmark parameter values
`ex2A`, `ex2B`, `ex2C`. -/
theorem ex2Params_satisfies_forwardTFBSE {α s η : ℝ} (hα : α < 1) (hη : 0 < η) :
    SatisfiesForwardTFBSE α ex2A ex2B ex2C (ex2Source α ex2A ex2B ex2C) ex2Exact s η :=
  ex2Exact_satisfies_forwardTFBSE hα hη

end Papers.arxiv_2508_06780
