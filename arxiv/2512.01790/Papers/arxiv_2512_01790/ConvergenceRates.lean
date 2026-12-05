module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Luis Fredes, Eméric
   Gbaguidi, "An hybrid stochastic Newton algorithm for logistic regression", arXiv:2512.01790
   (v1), https://arxiv.org/abs/2512.01790. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01790.MartingaleRates

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Almost Sure Rates of Convergence for HSNA (Theorem 3.2)

This module formalizes Theorem 3.2 (`\label{hsna_th_rates}`) and its supporting Appendix B
expansions from Bernard Bercu, Luis Fredes, and Eméric Gbaguidi, *"An hybrid stochastic Newton
algorithm for logistic regression"* (`arXiv:2512.01790v1`):

1. **Gradient Taylor remainder and remainder sequence $\Delta_n$ (Appendix B, Equations (56),
   (60), (62), (76), and `\label{hsna_th_rates_eq7}`)**:
   - `LogisticRegressionModel.taylorGradRemainder`: $\delta_n = \nabla G(\widehat{\theta}_n) -
     \nabla^2 G(\theta)(\widehat{\theta}_n - \theta)$ with $\|\delta_n\| \le
     \frac{d_\Phi^3}{12\sqrt{3}}\|\widehat{\theta}_n - \theta\|^2$.
   - `LogisticRegressionModel.remainderDelta` and
     `LogisticRegressionModel.thetaHat_sub_eq_martingale_sub_delta`: exact identity
     $\widehat{\theta}_{n+1} - \theta = -\frac{1}{n+1} M_{n+1} - \Delta_n$ for $\alpha + \beta = 1$.
2. **Almost sure rates of convergence (`hsna_th_rates`, Theorem 3.2)**:
   for $\alpha \ge 0$, $\beta > 0$, and $\alpha + \beta < 2$ (in particular $\alpha + \beta = 1$ in
   `hsna_th_rates_unit_sum`), almost surely:
   - $\|\widehat{\theta}_n - \theta\|^2 = \mathcal{O}(\log n / n)$,
   - $\|\overline{S}_n - (\alpha + \beta)\nabla^2 G(\theta)\|^2 = \mathcal{O}(\log n / n)$,
   - $\|\overline{S}_n^{-1} - (\alpha + \beta)^{-1}(\nabla^2 G(\theta))^{-1}\|^2 =
     \mathcal{O}(\log n / n)$.
3. **Sharp remainder bound (`ae_rate_remainderDelta_sharp`, Appendix D, Equation (110))**:
   for $\alpha + \beta = 1$, $\|\Delta_n\| = \mathcal{O}(\log^2 n / n)$ a.s., feeding Theorems 3.3
   and 3.4.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2512_01790

/-! ### 1. Elementary Harmonic and Logarithmic Sum Bounds -/

section SumBounds

private lemma sum_Icc_inv_le_one_add_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, ((k : ℝ))⁻¹ ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hinv_le : (((m + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm1_pos hm_pos)
      rw [Real.log_div hm1_pos.ne' hm_pos.ne', inv_div] at h1
      have h2 : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = (((m + 1 : ℕ) : ℝ))⁻¹ := by
        push_cast
        field_simp [hm1_pos.ne']
        ring
      linarith
    linarith

private lemma sum_Icc_sqrt_log_div_le (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 2 n, Real.sqrt (Real.log (k : ℝ) / (k : ℝ)) ≤
      2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_gt1.le
  have hsum_inv_sqrt : ∑ k ∈ Finset.Icc 2 n, ((k : ℝ))⁻¹ ^ (1 / 2 : ℝ) ≤
      2 * Real.sqrt (n : ℝ) := by
    induction n, hn using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_ofNat]
      have h1 : ((2 : ℝ))⁻¹ ^ (1 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
      have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1_eq : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have hstep : (((m + 1 : ℕ) : ℝ))⁻¹ ^ (1 / 2 : ℝ) ≤
          2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) := by
        have hsqrt_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
        have hrpow : (((m + 1 : ℕ) : ℝ))⁻¹ ^ (1 / 2 : ℝ) = (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ := by
          rw [Real.inv_rpow hm1_pos.le, Real.sqrt_eq_rpow]
        rw [hrpow, inv_eq_one_div, div_le_iff₀ hsqrt_pos]
        have hsq_diff :
            (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
              (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
          have h1 : (Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 - (Real.sqrt (m : ℝ)) ^ 2 = 1 := by
            rw [Real.sq_sqrt hm1_pos.le, Real.sq_sqrt hm_pos.le, hm1_eq]
            ring
          linarith
        have hsum_le : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≤
            2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
          have : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (by linarith)
          linarith
        have hdiff_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ) := by
          have : Real.sqrt (m : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) :=
            Real.sqrt_lt_sqrt hm_pos.le (by linarith)
          linarith
        nlinarith
      have ih' := ih (by exact_mod_cast (by omega : 1 < m))
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m)))
      linarith
  calc ∑ k ∈ Finset.Icc 2 n, Real.sqrt (Real.log (k : ℝ) / (k : ℝ))
      ≤ ∑ k ∈ Finset.Icc 2 n, Real.sqrt (Real.log (n : ℝ)) * ((k : ℝ))⁻¹ ^ (1 / 2 : ℝ) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_bounds := Finset.mem_Icc.mp hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlog_k_nn : 0 ≤ Real.log (k : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
        have hlog_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log hk_pos (by exact_mod_cast hk_bounds.2)
        rw [div_eq_mul_inv, Real.sqrt_mul hlog_k_nn, ← Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlog_le) (Real.sqrt_nonneg _)
    _ = Real.sqrt (Real.log (n : ℝ)) * ∑ k ∈ Finset.Icc 2 n, ((k : ℝ))⁻¹ ^ (1 / 2 : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ Real.sqrt (Real.log (n : ℝ)) * (2 * Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_inv_sqrt (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n)]
        ring

/-- Lower bound $1/2 \le \log n$ for all integers $n \ge 2$. -/
lemma half_le_log_of_two_le (n : ℕ) (hn : 2 ≤ n) : 1 / 2 ≤ Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.le_log_iff_exp_le hn_pos]
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)] at h1
  have h2le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- Logarithmic harmonic bound $\sum_{k=2}^n \frac{\log k}{k} \le 3 \log^2 n$ for $n \ge 2$. -/
lemma sum_Icc_log_div_le_three_sq (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / (k : ℝ) ≤ 3 * (Real.log (n : ℝ)) ^ 2 := by
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hhalf := half_le_log_of_two_le n hn
  calc ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / (k : ℝ)
      ≤ ∑ k ∈ Finset.Icc 2 n, Real.log (n : ℝ) * ((k : ℝ))⁻¹ := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_bounds := Finset.mem_Icc.mp hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right
          (Real.log_le_log hk_pos (by exact_mod_cast hk_bounds.2)) (inv_nonneg.mpr hk_pos.le)
    _ = Real.log (n : ℝ) * ∑ k ∈ Finset.Icc 2 n, ((k : ℝ))⁻¹ := by rw [← Finset.mul_sum]
    _ ≤ Real.log (n : ℝ) * (∑ k ∈ Finset.Icc 1 n, ((k : ℝ))⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ hlog_n_pos.le
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc (by omega) le_rfl) (fun _ _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ Real.log (n : ℝ) * (1 + Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log n (by omega)) hlog_n_pos.le
    _ ≤ Real.log (n : ℝ) * (3 * Real.log (n : ℝ)) := by nlinarith
    _ = 3 * (Real.log (n : ℝ)) ^ 2 := by ring

private lemma log_sq_le_four_sqrt_mul_log (n : ℕ) (hn : 2 ≤ n) :
    (Real.log (n : ℝ)) ^ 2 ≤ 4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hsum_exp := Real.sum_le_exp_of_nonneg hlog_pos.le 4
  rw [Real.exp_log (by positivity)] at hsum_exp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one,
    div_one] at hsum_exp
  have h3fact : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  rw [h3fact] at hsum_exp
  have hcube_le : (Real.log (n : ℝ)) ^ 3 ≤ 16 * (n : ℝ) := by
    have hnn : 0 ≤ 1 + Real.log (n : ℝ) + (Real.log (n : ℝ)) ^ 2 / 2 := by positivity
    linarith [show (0 : ℝ) < (n : ℝ) by positivity]
  have hfourth_le : ((Real.log (n : ℝ)) ^ 2) ^ 2 ≤
      (4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) hlog_pos.le)]
    calc ((Real.log (n : ℝ)) ^ 2) ^ 2
        = (Real.log (n : ℝ)) ^ 3 * Real.log (n : ℝ) := by ring
      _ ≤ (16 * (n : ℝ)) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hcube_le hlog_pos.le
      _ = 4 ^ 2 * ((n : ℝ) * Real.log (n : ℝ)) := by ring
  have habs := sq_le_sq.mp hfourth_le
  rwa [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)] at habs

end SumBounds

/-! ### 2. Taylor Remainders, Sherman–Morrison Difference & Exact Martingale Expansion -/

namespace LogisticRegressionModel

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)

/-- Gradient Taylor remainder
$\delta(h) = \nabla G(h) - \nabla^2 G(\theta)(h - \theta)$
(`main.tex`, Appendix B, Equation (56),
`\label{hsna_th_rates_eq4}`). -/
def taylorGradRemainder (h : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  M.gradG h - (M.hessianG M.θ).toEuclideanLin (h - M.θ)

theorem taylorGradRemainder_def (h : EuclideanSpace ℝ (Fin d)) :
    M.taylorGradRemainder h = M.gradG h - (M.hessianG M.θ).toEuclideanLin (h - M.θ) := by rfl

lemma norm_taylorGradRemainder_le (h : EuclideanSpace ℝ (Fin d)) :
    ‖M.taylorGradRemainder h‖ ≤ (M.d_Φ ^ 3 / (12 * Real.sqrt 3)) * ‖h - M.θ‖ ^ 2 := by
  rw [taylorGradRemainder_def]
  exact M.norm_gradG_sub_hessianG_theta_le h

/-- Deterministic and second-order remainder $\Delta_n$ in the exact martingale decomposition
$\widehat{\theta}_{n+1} - \theta = -\frac{1}{n+1} M_{n+1} - \Delta_n$
(`main.tex`, Appendix B, `\label{hsna_th_rates_eq7}` and
Equation (62), `\label{hsna_th_rates_eq7b}`). -/
def remainderDelta (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  let sLimInv : Matrix (Fin d) (Fin d) ℝ := (α + β)⁻¹ • (M.hessianG M.θ)⁻¹
  (((n : ℝ) + 1)⁻¹) • ∑ k ∈ Finset.range (n + 1),
    ((avgSInv M α β θ₀ (k + 1) ω - avgSInv M α β θ₀ k ω).toEuclideanLin
        (stochGradZ M α β θ₀ k ω) +
      (avgSInv M α β θ₀ k ω - sLimInv).toEuclideanLin
        (M.gradG (thetaHat M α β θ₀ k ω)) +
      sLimInv.toEuclideanLin (M.taylorGradRemainder (thetaHat M α β θ₀ k ω)))

theorem remainderDelta_def (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    remainderDelta M α β θ₀ n ω =
      let sLimInv : Matrix (Fin d) (Fin d) ℝ := (α + β)⁻¹ • (M.hessianG M.θ)⁻¹
      (((n : ℝ) + 1)⁻¹) • ∑ k ∈ Finset.range (n + 1),
        ((avgSInv M α β θ₀ (k + 1) ω - avgSInv M α β θ₀ k ω).toEuclideanLin
            (stochGradZ M α β θ₀ k ω) +
          (avgSInv M α β θ₀ k ω - sLimInv).toEuclideanLin
            (M.gradG (thetaHat M α β θ₀ k ω)) +
          sLimInv.toEuclideanLin (M.taylorGradRemainder (thetaHat M α β θ₀ k ω))) := by
  rfl

/-- **One-step contraction and martingale-remainder decomposition** for any $\alpha + \beta > 0$:
$$\widehat{\theta}_{k+1} - \theta = \left(1 - \frac{(\alpha + \beta)^{-1}}{k+1}\right)
(\widehat{\theta}_k - \theta) - \frac{1}{k+1}(M_{k+1} - M_k) - \frac{1}{k+1}\Xi_k.$$ -/
theorem thetaHat_sub_step_identity (α β : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    let sLimInv : Matrix (Fin d) (Fin d) ℝ := (α + β)⁻¹ • (M.hessianG M.θ)⁻¹
    let xi : EuclideanSpace ℝ (Fin d) :=
      (avgSInv M α β θ₀ (k + 1) ω - avgSInv M α β θ₀ k ω).toEuclideanLin
          (stochGradZ M α β θ₀ k ω) +
        (avgSInv M α β θ₀ k ω - sLimInv).toEuclideanLin
          (M.gradG (thetaHat M α β θ₀ k ω)) +
        sLimInv.toEuclideanLin (M.taylorGradRemainder (thetaHat M α β θ₀ k ω))
    thetaHat M α β θ₀ (k + 1) ω - M.θ =
      (1 - (α + β)⁻¹ / ((k : ℝ) + 1)) • (thetaHat M α β θ₀ k ω - M.θ) -
        (((k : ℝ) + 1)⁻¹) • (martingaleM M α β θ₀ (k + 1) ω - martingaleM M α β θ₀ k ω) -
        (((k : ℝ) + 1)⁻¹) • xi := by
  intro sLimInv xi
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hcast_k1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hM_diff : martingaleM M α β θ₀ (k + 1) ω - martingaleM M α β θ₀ k ω =
      (avgSInv M α β θ₀ k ω).toEuclideanLin (martingaleEps M α β θ₀ k ω) := by
    simp [martingaleM_def, Finset.sum_range_succ]
  have hS_step : (matSInv M α β θ₀ (k + 1) ω).toEuclideanLin (stochGradZ M α β θ₀ k ω) =
      (((k : ℝ) + 1)⁻¹) •
        (avgSInv M α β θ₀ (k + 1) ω).toEuclideanLin (stochGradZ M α β θ₀ k ω) := by
    ext i
    simp [avgSInv_def, hcast_k1, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Finset.mul_sum, inv_mul_cancel_left₀ hk1_ne]
  have hH_inv : sLimInv * M.hessianG M.θ = (α + β)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    dsimp only [sLimInv]
    rw [Matrix.smul_mul, Matrix.nonsing_inv_mul (M.hessianG M.θ)
      (Ne.isUnit M.hessianG_θ_posDef.det_pos.ne')]
  have hH_lin : sLimInv.toEuclideanLin ((M.hessianG M.θ).toEuclideanLin
      (thetaHat M α β θ₀ k ω - M.θ)) =
      (α + β)⁻¹ • (thetaHat M α β θ₀ k ω - M.θ) := by
    ext i
    have h1 : (sLimInv * M.hessianG M.θ).toEuclideanLin (thetaHat M α β θ₀ k ω - M.θ) =
        sLimInv.toEuclideanLin ((M.hessianG M.θ).toEuclideanLin
          (thetaHat M α β θ₀ k ω - M.θ)) := by
      ext r; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [← h1, hH_inv]
    simp [Matrix.toEuclideanLin]
  rw [thetaHat_succ, hS_step, hM_diff]
  ext i
  dsimp only [xi, sLimInv, taylorGradRemainder]
  rw [martingaleEps_def]
  simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec,
    Matrix.mulVec_sub, Pi.sub_apply]
  have hi_h : ∀ v : EuclideanSpace ℝ (Fin d),
      ((((α + β)⁻¹ • (M.hessianG M.θ)⁻¹) *ᵥ M.hessianG M.θ *ᵥ v.ofLp) i) =
        (α + β)⁻¹ * v.ofLp i := fun v ↦ by
    rw [Matrix.mulVec_mulVec]
    change ((sLimInv * M.hessianG M.θ) *ᵥ v.ofLp) i = _
    rw [hH_inv, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp
  rw [hi_h (thetaHat M α β θ₀ k ω), hi_h M.θ]
  ring

/-- **Exact martingale-plus-remainder representation**
(`main.tex`, Appendix B, Equation (60),
`\label{hsna_th_rates_eq5}`): when $\alpha + \beta = 1$, for all $n \ge 0$,
$$\widehat{\theta}_{n+1} - \theta = -\frac{1}{n+1} M_{n+1} - \Delta_n.$$ -/
theorem thetaHat_sub_eq_martingale_sub_delta {α β : ℝ} (hab1 : α + β = 1)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    thetaHat M α β θ₀ (n + 1) ω - M.θ =
      -(((n : ℝ) + 1)⁻¹) • martingaleM M α β θ₀ (n + 1) ω -
        remainderDelta M α β θ₀ n ω := by
  have h1ab : (α + β)⁻¹ = (1 : ℝ) := by rw [hab1, inv_one]
  suffices hsum : ((n : ℝ) + 1) • (thetaHat M α β θ₀ (n + 1) ω - M.θ) =
      -martingaleM M α β θ₀ (n + 1) ω -
        ∑ k ∈ Finset.range (n + 1),
          ((avgSInv M α β θ₀ (k + 1) ω - avgSInv M α β θ₀ k ω).toEuclideanLin
              (stochGradZ M α β θ₀ k ω) +
            (avgSInv M α β θ₀ k ω - ((α + β)⁻¹ • (M.hessianG M.θ)⁻¹)).toEuclideanLin
              (M.gradG (thetaHat M α β θ₀ k ω)) +
            ((α + β)⁻¹ • (M.hessianG M.θ)⁻¹).toEuclideanLin
              (M.taylorGradRemainder (thetaHat M α β θ₀ k ω))) by
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    calc thetaHat M α β θ₀ (n + 1) ω - M.θ
        = (((n : ℝ) + 1)⁻¹) • (((n : ℝ) + 1) • (thetaHat M α β θ₀ (n + 1) ω - M.θ)) := by
          rw [smul_smul, inv_mul_cancel₀ hn1_ne, one_smul]
      _ = (((n : ℝ) + 1)⁻¹) • (-martingaleM M α β θ₀ (n + 1) ω -
            ∑ k ∈ Finset.range (n + 1),
              ((avgSInv M α β θ₀ (k + 1) ω - avgSInv M α β θ₀ k ω).toEuclideanLin
                  (stochGradZ M α β θ₀ k ω) +
                (avgSInv M α β θ₀ k ω - ((α + β)⁻¹ • (M.hessianG M.θ)⁻¹)).toEuclideanLin
                  (M.gradG (thetaHat M α β θ₀ k ω)) +
                ((α + β)⁻¹ • (M.hessianG M.θ)⁻¹).toEuclideanLin
                  (M.taylorGradRemainder (thetaHat M α β θ₀ k ω)))) := by rw [hsum]
      _ = -(((n : ℝ) + 1)⁻¹) • martingaleM M α β θ₀ (n + 1) ω - remainderDelta M α β θ₀ n ω := by
          simp only [remainderDelta, smul_sub, smul_neg, neg_smul]
  rw [h1ab]
  induction n with
  | zero =>
    have hstep := M.thetaHat_sub_step_identity α β θ₀ 0 ω
    dsimp only at hstep
    rw [h1ab] at hstep
    have hM0 : martingaleM M α β θ₀ 0 ω = 0 := by simp [martingaleM_def]
    rw [hM0, sub_zero] at hstep
    simp only [Nat.cast_zero, zero_add, one_div_one, sub_self, zero_smul, zero_sub,
      Finset.range_one, Finset.sum_singleton, one_smul, inv_one] at hstep ⊢
    exact hstep
  | succ m ih =>
    have hstep := M.thetaHat_sub_step_identity α β θ₀ (m + 1) ω
    dsimp only at hstep
    rw [h1ab] at hstep
    have hm2_ne : ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hcoeff : 1 - (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) =
        ((m : ℝ) + 1) / (((m + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      field_simp [hm2_ne]
      ring
    rw [hcoeff] at hstep
    have hmul : (((m + 1 : ℕ) : ℝ) + 1) • (thetaHat M α β θ₀ (m + 2) ω - M.θ) =
        ((m : ℝ) + 1) • (thetaHat M α β θ₀ (m + 1) ω - M.θ) -
          (martingaleM M α β θ₀ (m + 2) ω - martingaleM M α β θ₀ (m + 1) ω) -
          ((avgSInv M α β θ₀ (m + 2) ω - avgSInv M α β θ₀ (m + 1) ω).toEuclideanLin
              (stochGradZ M α β θ₀ (m + 1) ω) +
            (avgSInv M α β θ₀ (m + 1) ω - ((1 : ℝ) • (M.hessianG M.θ)⁻¹)).toEuclideanLin
              (M.gradG (thetaHat M α β θ₀ (m + 1) ω)) +
            ((1 : ℝ) • (M.hessianG M.θ)⁻¹).toEuclideanLin
              (M.taylorGradRemainder (thetaHat M α β θ₀ (m + 1) ω))) := by
      rw [hstep, smul_sub, smul_sub, smul_smul,
        mul_div_cancel₀ _ hm2_ne, smul_smul, mul_inv_cancel₀ hm2_ne, one_smul,
        smul_smul, mul_inv_cancel₀ hm2_ne, one_smul]
    rw [hmul, ih, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hvec : ∀ a S b c d : EuclideanSpace ℝ (Fin d),
        (-a - (S + b)) - (c - a) - d = -c - (S + b + d) := fun a S b c d ↦ by abel
    exact hvec _ _ _ _ _

/-- **Sherman–Morrison inverse-average increment identity**
(`main.tex`, Appendix B, Equation (76),
`\label{hsna_th_rates_eq9c}`): for all $k \ge 1$,
$$(\overline{S}_{k+1}^{-1} - \overline{S}_k^{-1})\Phi_{k+1} =
\frac{1}{1 + g_{k+1}}\left(\frac{1}{k} - g_{k+1}\right) \overline{S}_k^{-1}\Phi_{k+1}.$$ -/
lemma avgSInv_succ_sub_self_mul_Φ {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (θ₀ : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    (avgSInv M α β θ₀ (k + 1) ω - avgSInv M α β θ₀ k ω).toEuclideanLin (M.Φ (k + 1) ω) =
      ((1 / (1 + stepGainG M α β θ₀ k ω)) * (((k : ℝ))⁻¹ - stepGainG M α β θ₀ k ω)) •
        (avgSInv M α β θ₀ k ω).toEuclideanLin (M.Φ (k + 1) ω) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg_pos : 0 < 1 + stepGainG M α β θ₀ k ω :=
    one_add_shermanMorrisonGain_pos (matSInv_posDef M θ₀ hα hβ k ω)
      (stepWeightC_nonneg M θ₀ hα hβ k ω) (M.Φ (k + 1) ω)
  have hsm := shermanMorrisonInv_toEuclideanLin_self
    (matSInv M α β θ₀ k ω) (stepWeightC M α β θ₀ k ω) (M.Φ (k + 1) ω) hg_pos.ne'
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  ext i
  have hsm_i := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hsm
  rw [stepGainG_def] at hg_pos ⊢
  simp only [matSInv_succ, avgSInv_def, hcast, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.sub_mulVec, Matrix.smul_mulVec, WithLp.ofLp_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul] at hsm_i ⊢
  rw [hsm_i]
  field_simp [hk_ne, hg_pos.ne']
  ring

/-- **Stepwise bound on $(\overline{S}_{k+1}^{-1} - \overline{S}_k^{-1}) Z_{k+1}$**
(`main.tex`, Appendix B, Equations (77)–(79),
`\label{hsna_th_rates_eq10}`): if $\|\overline{S}_k^{-1}\| \le B$ for all $k$, then for $k \ge 1$,
$$\|(\overline{S}_{k+1}^{-1} - \overline{S}_k^{-1}) Z_{k+1}\| \le
\frac{2 (1 + (\alpha + \beta) d_\Phi^2 B) B d_\Phi}{k}.$$ -/
lemma norm_avgSInv_succ_sub_self_mul_stochGradZ_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (θ₀ : EuclideanSpace ℝ (Fin d)) {B : ℝ} (hB_nn : 0 ≤ B) {ω : Ω}
    (hB : ∀ m : ℕ, ‖avgSInv M α β θ₀ m ω‖ ≤ B) {k : ℕ} (hk : 1 ≤ k)
    (hφ : ‖M.Φ (k + 1) ω‖ ≤ M.d_Φ) :
    ‖(avgSInv M α β θ₀ (k + 1) ω - avgSInv M α β θ₀ k ω).toEuclideanLin
      (stochGradZ M α β θ₀ k ω)‖ ≤
      (2 * (1 + (α + β) * M.d_Φ ^ 2 * B) * B * M.d_Φ) * ((k : ℝ))⁻¹ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg_nn : 0 ≤ stepGainG M α β θ₀ k ω :=
    shermanMorrisonGain_nonneg (matSInv_posDef M θ₀ hα hβ k ω)
      (stepWeightC_nonneg M θ₀ hα hβ k ω) (M.Φ (k + 1) ω)
  have h1g : 1 ≤ 1 + stepGainG M α β θ₀ k ω := by linarith
  have hg_le : stepGainG M α β θ₀ k ω ≤ ((α + β) * M.d_Φ ^ 2 * B) * ((k : ℝ))⁻¹ := by
    rw [stepGainG_def, shermanMorrisonGain_def]
    have hS_eq : matSInv M α β θ₀ k ω = ((k : ℝ))⁻¹ • avgSInv M α β θ₀ k ω := by
      simp [avgSInv_def, smul_smul, inv_mul_cancel₀ hk_pos.ne']
    rw [hS_eq]
    have hlin_sm : (((k : ℝ))⁻¹ • avgSInv M α β θ₀ k ω).toEuclideanLin (M.Φ (k + 1) ω) =
        ((k : ℝ))⁻¹ • (avgSInv M α β θ₀ k ω).toEuclideanLin (M.Φ (k + 1) ω) := by
      ext r; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hlin_sm, real_inner_smul_right]
    have hcs : ⟪M.Φ (k + 1) ω, (avgSInv M α β θ₀ k ω).toEuclideanLin (M.Φ (k + 1) ω)⟫ ≤
        M.d_Φ ^ 2 * B := by
      have h1 := real_inner_le_norm (M.Φ (k + 1) ω)
        ((avgSInv M α β θ₀ k ω).toEuclideanLin (M.Φ (k + 1) ω))
      have hop : ‖(avgSInv M α β θ₀ k ω).toEuclideanLin (M.Φ (k + 1) ω)‖ ≤
          ‖avgSInv M α β θ₀ k ω‖ * ‖M.Φ (k + 1) ω‖ := by
        change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (avgSInv M α β θ₀ k ω) (M.Φ (k + 1) ω)‖ ≤ _
        exact ContinuousLinearMap.le_opNorm _ _
      calc ⟪M.Φ (k + 1) ω, (avgSInv M α β θ₀ k ω).toEuclideanLin (M.Φ (k + 1) ω)⟫
          ≤ ‖M.Φ (k + 1) ω‖ * (‖avgSInv M α β θ₀ k ω‖ * ‖M.Φ (k + 1) ω‖) :=
            h1.trans (mul_le_mul_of_nonneg_left hop (norm_nonneg _))
        _ ≤ M.d_Φ * (B * M.d_Φ) :=
            mul_le_mul hφ
              (mul_le_mul (hB k) hφ (norm_nonneg _) hB_nn)
              (by positivity) M.d_Φ_pos.le
        _ = M.d_Φ ^ 2 * B := by ring
    calc stepWeightC M α β θ₀ k ω *
          (((k : ℝ))⁻¹ *
            ⟪M.Φ (k + 1) ω, (avgSInv M α β θ₀ k ω).toEuclideanLin (M.Φ (k + 1) ω)⟫)
        ≤ (α + β) * (((k : ℝ))⁻¹ * (M.d_Φ ^ 2 * B)) :=
          mul_le_mul (stepWeightC_le_add M θ₀ hα hβ k ω)
            (mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hk_pos.le))
            (mul_nonneg (inv_nonneg.mpr hk_pos.le) (by
              have := shermanMorrisonGain_nonneg (matSInv_posDef M θ₀ hα hβ k ω)
                zero_le_one (M.Φ (k + 1) ω)
              rw [shermanMorrisonGain_def, one_mul, hS_eq, hlin_sm, real_inner_smul_right] at this
              exact nonneg_of_mul_nonneg_right this (inv_pos.mpr hk_pos)))
            (by linarith)
      _ = ((α + β) * M.d_Φ ^ 2 * B) * ((k : ℝ))⁻¹ := by ring
  have hZ_eq : (avgSInv M α β θ₀ (k + 1) ω - avgSInv M α β θ₀ k ω).toEuclideanLin
      (stochGradZ M α β θ₀ k ω) =
      (Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ (k + 1) ω⟫ - M.Y (k + 1) ω) •
        ((avgSInv M α β θ₀ (k + 1) ω - avgSInv M α β θ₀ k ω).toEuclideanLin (M.Φ (k + 1) ω)) := by
    rw [stochGradZ_def, map_smul]
  rw [hZ_eq, avgSInv_succ_sub_self_mul_Φ M hα hβ θ₀ hk ω, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hy := M.Y_mem_Icc k ω
  have habs_y : |Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ (k + 1) ω⟫ - M.Y (k + 1) ω| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [Real.sigmoid_pos ⟪thetaHat M α β θ₀ k ω, M.Φ (k + 1) ω⟫,
      Real.sigmoid_lt_one ⟪thetaHat M α β θ₀ k ω, M.Φ (k + 1) ω⟫, hy.1, hy.2]
  have habs_fac :
      |(1 / (1 + stepGainG M α β θ₀ k ω)) * (((k : ℝ))⁻¹ - stepGainG M α β θ₀ k ω)| ≤
        (1 + (α + β) * M.d_Φ ^ 2 * B) * ((k : ℝ))⁻¹ := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr (by linarith))]
    have hdiv1 : 1 / (1 + stepGainG M α β θ₀ k ω) ≤ 1 :=
      div_le_one_of_le₀ h1g (by linarith)
    have hdiff_abs : |((k : ℝ))⁻¹ - stepGainG M α β θ₀ k ω| ≤
        (1 + (α + β) * M.d_Φ ^ 2 * B) * ((k : ℝ))⁻¹ := by
      calc |((k : ℝ))⁻¹ - stepGainG M α β θ₀ k ω|
          ≤ |((k : ℝ))⁻¹| + |stepGainG M α β θ₀ k ω| := abs_sub _ _
        _ = ((k : ℝ))⁻¹ + stepGainG M α β θ₀ k ω := by
            rw [abs_of_pos (inv_pos.mpr hk_pos), abs_of_nonneg hg_nn]
        _ ≤ ((k : ℝ))⁻¹ + ((α + β) * M.d_Φ ^ 2 * B) * ((k : ℝ))⁻¹ :=
            add_le_add le_rfl hg_le
        _ = (1 + (α + β) * M.d_Φ ^ 2 * B) * ((k : ℝ))⁻¹ := by ring
    exact (mul_le_of_le_one_left (abs_nonneg _) hdiv1).trans hdiff_abs
  have hop_S : ‖(avgSInv M α β θ₀ k ω).toEuclideanLin (M.Φ (k + 1) ω)‖ ≤ B * M.d_Φ := by
    have hop : ‖(avgSInv M α β θ₀ k ω).toEuclideanLin (M.Φ (k + 1) ω)‖ ≤
        ‖avgSInv M α β θ₀ k ω‖ * ‖M.Φ (k + 1) ω‖ := by
      change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (avgSInv M α β θ₀ k ω) (M.Φ (k + 1) ω)‖ ≤ _
      exact ContinuousLinearMap.le_opNorm _ _
    exact hop.trans (mul_le_mul (hB k) hφ (norm_nonneg _) hB_nn)
  calc |Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ (k + 1) ω⟫ - M.Y (k + 1) ω| *
        (|(1 / (1 + stepGainG M α β θ₀ k ω)) * (((k : ℝ))⁻¹ - stepGainG M α β θ₀ k ω)| *
          ‖(avgSInv M α β θ₀ k ω).toEuclideanLin (M.Φ (k + 1) ω)‖)
      ≤ 2 * (((1 + (α + β) * M.d_Φ ^ 2 * B) * ((k : ℝ))⁻¹) * (B * M.d_Φ)) :=
        mul_le_mul habs_y (mul_le_mul habs_fac hop_S (norm_nonneg _) (by positivity))
          (by positivity) zero_le_two
    _ = (2 * (1 + (α + β) * M.d_Φ ^ 2 * B) * B * M.d_Φ) * ((k : ℝ))⁻¹ := by ring

/-! ### 3. Theorem 3.2: Almost Sure Rates of Convergence -/

private lemma inv_le_two_sqrt_log_div {k : ℕ} (hk : 3 ≤ k) :
    ((k : ℝ))⁻¹ ≤ 2 * Real.sqrt (Real.log (k : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt1
  have hlog_ge_half : 1 / 2 ≤ Real.log (k : ℝ) := half_le_log_of_two_le k (by omega)
  have hlog_le_k : Real.log (k : ℝ) ≤ (k : ℝ) :=
    (Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)
  have hdiv_le1 : Real.log (k : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hlog_le_k
  have hdiv_nn : 0 ≤ Real.log (k : ℝ) / (k : ℝ) := div_nonneg hlog_pos.le hk_pos.le
  have hdiv_le_sqrt : Real.log (k : ℝ) / (k : ℝ) ≤ Real.sqrt (Real.log (k : ℝ) / (k : ℝ)) := by
    have hsq : (Real.log (k : ℝ) / (k : ℝ)) ^ 2 ≤ (Real.sqrt (Real.log (k : ℝ) / (k : ℝ))) ^ 2 := by
      rw [Real.sq_sqrt hdiv_nn]
      nlinarith
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hdiv_nn, abs_of_nonneg (Real.sqrt_nonneg _)] at habs
  have hinv_le_div : ((k : ℝ))⁻¹ ≤ 2 * (Real.log (k : ℝ) / (k : ℝ)) := by
    rw [inv_eq_one_div, mul_div_assoc', div_le_div_iff₀ hk_pos hk_pos]
    nlinarith
  linarith

/-- Global Lipschitz bound $\|\nabla G(h)\| \le \frac{d_\Phi^2}{4}\|h - \theta\|$. -/
lemma norm_gradG_le_lipschitz (h : EuclideanSpace ℝ (Fin d)) :
    ‖M.gradG h‖ ≤ ((1 / 4 : ℝ) * M.d_Φ ^ 2) * ‖h - M.θ‖ := by
  have hdiff := M.gradG_sub_eq_integral M.θ h
  rw [M.gradG_theta_eq_zero, sub_zero] at hdiff
  rw [hdiff]
  have h1_4 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hbound : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ‖(M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ)‖ ≤
        ((1 / 4 : ℝ) * M.d_Φ ^ 2) * ‖h - M.θ‖ := fun s _ ↦ by
    have hop : ‖(M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ)‖ ≤
        ‖M.hessianG (M.θ + s • (h - M.θ))‖ * ‖h - M.θ‖ := by
      change ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (M.hessianG (M.θ + s • (h - M.θ))) (h - M.θ)‖ ≤ _
      exact ContinuousLinearMap.le_opNorm _ _
    have hH : ‖M.hessianG (M.θ + s • (h - M.θ))‖ ≤ (1 / 4 : ℝ) * M.d_Φ ^ 2 := by
      rw [hessianG_def]
      refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ ω, ‖logisticVar ⟪M.θ + s • (h - M.θ), M.Φ 1 ω⟫ • outerSelf (M.Φ 1 ω)‖ ∂M.μ
        ≤ ∫ _ : Ω, (1 / 4 : ℝ) * M.d_Φ ^ 2 ∂M.μ :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
            (by
              filter_upwards [M.norm_Φ_le] with ω hφ
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (logisticVar_nonneg _)]
              exact mul_le_mul (logisticVar_le_quarter _)
                ((norm_outerSelf_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hφ 2))
                (norm_nonneg _) h1_4)
        _ = (1 / 4 : ℝ) * M.d_Φ ^ 2 := by simp [integral_const]
    exact hop.trans (mul_le_mul_of_nonneg_right hH (norm_nonneg _))
  have hcont : Continuous
      (fun s : ℝ ↦ (M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun i ↦
      continuous_finsetSum Finset.univ fun j _ ↦
        ((Continuous.matrix_elem (M.continuous_hessianG_line M.θ h) i j).mul continuous_const))
  calc ‖∫ s in (0 : ℝ)..1,
          (M.hessianG (M.θ + s • (h - M.θ))).toEuclideanLin (h - M.θ)‖
      ≤ ∫ _ in (0 : ℝ)..1, ((1 / 4 : ℝ) * M.d_Φ ^ 2) * ‖h - M.θ‖ :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (Filter.Eventually.of_forall hbound) (continuous_const.intervalIntegrable 0 1)
    _ = ((1 / 4 : ℝ) * M.d_Φ ^ 2) * ‖h - M.θ‖ := by simp

/-- **Theorem 3.2 (`\label{hsna_th_rates_res1}`, Equation (13)): almost sure rate of convergence
for $\widehat{\theta}_n$**: for $\alpha \ge 0$, $\beta > 0$, and $\alpha + \beta < 2$,
$\|\widehat{\theta}_n - \theta\|^2 = \mathcal{O}\left(\frac{\log n}{n}\right)$ almost surely. -/
theorem ae_rate_thetaHat {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hab : α + β < 2)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂M.μ, ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 2,
      ‖thetaHat M α β θ₀ n ω - M.θ‖ ^ 2 ≤ C * (Real.log (n : ℝ) / (n : ℝ)) := by
  have hab_pos : 0 < α + β := by linarith
  have hd_nn : 0 ≤ M.d_Φ := M.d_Φ_pos.le
  let e₀ : ℝ := (α + β)⁻¹
  have he₀ : 1 / 2 < e₀ := by
    dsimp only [e₀]
    rw [one_div, inv_lt_inv₀ (by norm_num) hab_pos]
    exact hab
  let c : ℝ := (e₀ - 1 / 2) / 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  let e : ℝ := e₀ - c
  have he : 1 / 2 < e := by dsimp only [e, c]; linarith
  let sLimInv : Matrix (Fin d) (Fin d) ℝ := (α + β)⁻¹ • (M.hessianG M.θ)⁻¹
  let η₁ : ℝ := c / (2 * ((1 / 4 : ℝ) * M.d_Φ ^ 2 + 1))
  let η₂ : ℝ := c / (2 * ((‖sLimInv‖ + 1) * (M.d_Φ ^ 3 / (12 * Real.sqrt 3)) + 1))
  have hη₁_pos : 0 < η₁ := by dsimp only [η₁]; positivity
  have hη₂_pos : 0 < η₂ := by dsimp only [η₂]; positivity
  filter_upwards [M.ae_tendsto_thetaHat hα hβ θ₀, M.ae_tendsto_avgSInv hα hβ θ₀,
    ae_exists_norm_martingaleM_le_sqrt_mul_log M hα hβ θ₀, M.ae_norm_Φ_le] with
    ω hθ hSInv hM hφ_ae
  obtain ⟨E, hE_pos, hM_bound⟩ := hM
  obtain ⟨N_s, hN_s⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hSInv η₁ hη₁_pos)
  obtain ⟨N_t, hN_t⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hθ η₂ hη₂_pos)
  obtain ⟨N_1, hN_1⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hSInv 1 zero_lt_one)
  let B₀ : ℝ := max (Finset.sup' (Finset.range (N_1 + 1)) ⟨0, Finset.mem_range.mpr (by omega)⟩
    (fun k ↦ ‖avgSInv M α β θ₀ k ω‖)) (‖sLimInv‖ + 1)
  have hB₀_nn : 0 ≤ B₀ := le_trans (by positivity) (le_max_right _ _)
  have hSInv_bdd : ∀ k : ℕ, ‖avgSInv M α β θ₀ k ω‖ ≤ B₀ := fun k ↦ by
    by_cases hk : k ≤ N_1
    · exact (Finset.le_sup' (fun m ↦ ‖avgSInv M α β θ₀ m ω‖)
        (Finset.mem_range.mpr (by omega))).trans (le_max_left _ _)
    · push Not at hk
      have hd := hN_1 k hk.le
      rw [dist_eq_norm] at hd
      have htri : ‖avgSInv M α β θ₀ k ω‖ ≤
          ‖sLimInv‖ + ‖avgSInv M α β θ₀ k ω - sLimInv‖ := norm_le_insert' _ _
      linarith [le_max_right
        (Finset.sup' (Finset.range (N_1 + 1)) ⟨0, Finset.mem_range.mpr (by omega)⟩
          (fun m ↦ ‖avgSInv M α β θ₀ m ω‖)) (‖sLimInv‖ + 1)]
  let C_R : ℝ := 2 * (1 + (α + β) * M.d_Φ ^ 2 * B₀) * B₀ * M.d_Φ
  have hCR_nn : 0 ≤ C_R := by
    dsimp only [C_R]
    have hab_nn : 0 ≤ α + β := hab_pos.le
    positivity
  let A : ℝ := |e₀ - 1| * E + 2 * C_R + c * E
  have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
  let V : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦
    (thetaHat M α β θ₀ k ω - M.θ) + ((k : ℝ))⁻¹ • martingaleM M α β θ₀ k ω
  let N₀ : ℕ := max (max N_s N_t) (max 3 (Nat.ceil e₀))
  have hN₀_ge2 : 2 ≤ N₀ := by
    have : 3 ≤ N₀ := (le_max_left 3 (Nat.ceil e₀)).trans (le_max_right _ _)
    omega
  have hstep : ∀ n ≥ N₀,
      ‖V (n + 1)‖ ≤ (1 - e / ((n : ℝ) + 1)) * ‖V n‖ +
        (A / ((n : ℝ) + 1)) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
    intro n hn
    have hn_ge3 : 3 ≤ n := le_trans ((le_max_left 3 (Nat.ceil e₀)).trans (le_max_right _ _)) hn
    have hn_ceil : Nat.ceil e₀ ≤ n :=
      le_trans ((le_max_right 3 (Nat.ceil e₀)).trans (le_max_right _ _)) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hcast_n1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hdecomp := M.thetaHat_sub_step_identity α β θ₀ n ω
    dsimp only at hdecomp
    let xi : EuclideanSpace ℝ (Fin d) :=
      (avgSInv M α β θ₀ (n + 1) ω - avgSInv M α β θ₀ n ω).toEuclideanLin
          (stochGradZ M α β θ₀ n ω) +
        (avgSInv M α β θ₀ n ω - sLimInv).toEuclideanLin
          (M.gradG (thetaHat M α β θ₀ n ω)) +
        sLimInv.toEuclideanLin (M.taylorGradRemainder (thetaHat M α β θ₀ n ω))
    have hV_id : V (n + 1) =
        (1 - e₀ / ((n : ℝ) + 1)) • V n +
          ((e₀ - 1) / ((n : ℝ) * ((n : ℝ) + 1))) • martingaleM M α β θ₀ n ω -
          (((n : ℝ) + 1)⁻¹) • xi := by
      dsimp only [V]
      rw [hcast_n1, hdecomp]
      ext i
      simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      have hcoef : ((n : ℝ) + 1)⁻¹ - (1 - e₀ / ((n : ℝ) + 1)) * ((n : ℝ))⁻¹ =
          (e₀ - 1) / ((n : ℝ) * ((n : ℝ) + 1)) := by
        field_simp [hn_pos.ne', hn1_pos.ne']
        ring
      calc (1 - e₀ / ((n : ℝ) + 1)) * (thetaHat M α β θ₀ n ω - M.θ).ofLp i -
            ((n : ℝ) + 1)⁻¹ *
              ((martingaleM M α β θ₀ (n + 1) ω).ofLp i - (martingaleM M α β θ₀ n ω).ofLp i) -
            ((n : ℝ) + 1)⁻¹ * (xi.ofLp i) +
            ((n : ℝ) + 1)⁻¹ * (martingaleM M α β θ₀ (n + 1) ω).ofLp i
          = (1 - e₀ / ((n : ℝ) + 1)) *
              ((thetaHat M α β θ₀ n ω - M.θ).ofLp i +
                ((n : ℝ))⁻¹ * (martingaleM M α β θ₀ n ω).ofLp i) +
              (((n : ℝ) + 1)⁻¹ - (1 - e₀ / ((n : ℝ) + 1)) * ((n : ℝ))⁻¹) *
                (martingaleM M α β θ₀ n ω).ofLp i -
              ((n : ℝ) + 1)⁻¹ * (xi.ofLp i) := by ring
        _ = _ := by
            simp only [WithLp.ofLp_sub, Pi.sub_apply]
            rw [hcoef]
    have hcoeff_nn : 0 ≤ 1 - e₀ / ((n : ℝ) + 1) := by
      rw [sub_nonneg, div_le_one hn1_pos]
      have he₀_le : e₀ ≤ (n : ℝ) := (Nat.le_ceil e₀).trans (Nat.cast_le.mpr hn_ceil)
      linarith
    have hM_bound_n : ((n : ℝ))⁻¹ * ‖martingaleM M α β θ₀ n ω‖ ≤
        E * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
      have hb := hM_bound n (by omega)
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
      have hsq_eq : ((n : ℝ))⁻¹ * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) =
          Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
        rw [Real.sqrt_mul hn_pos.le, Real.sqrt_div hlog_nn]
        have hs_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        field_simp [hs_ne]
        rw [Real.sq_sqrt hn_pos.le]
      calc ((n : ℝ))⁻¹ * ‖martingaleM M α β θ₀ n ω‖
          ≤ ((n : ℝ))⁻¹ * (E * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hn_pos.le)
        _ = E * (((n : ℝ))⁻¹ * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by ring
        _ = E * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by rw [hsq_eq]
    have hθ_le_V : ‖thetaHat M α β θ₀ n ω - M.θ‖ ≤
        ‖V n‖ + E * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
      have hid : thetaHat M α β θ₀ n ω - M.θ =
          V n - ((n : ℝ))⁻¹ • martingaleM M α β θ₀ n ω := by
        dsimp only [V]
        abel
      rw [hid]
      have htri := norm_sub_le (V n) (((n : ℝ))⁻¹ • martingaleM M α β θ₀ n ω)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos)] at htri
      linarith
    have hd_nn : 0 ≤ M.d_Φ := M.d_Φ_pos.le
    have hxi_norm : ‖xi‖ ≤
        c * ‖V n‖ + (2 * C_R + c * E) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
      have h1 := norm_avgSInv_succ_sub_self_mul_stochGradZ_le M hα hβ.le θ₀ hB₀_nn hSInv_bdd
        (k := n) (by omega) (hφ_ae n)
      have hS_dist := hN_s n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
      rw [dist_eq_norm] at hS_dist
      have hθ_dist := hN_t n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
      rw [dist_eq_norm] at hθ_dist
      have hgrad_lip : ‖M.gradG (thetaHat M α β θ₀ n ω)‖ ≤
          ((1 / 4 : ℝ) * M.d_Φ ^ 2) * ‖thetaHat M α β θ₀ n ω - M.θ‖ :=
        M.norm_gradG_le_lipschitz _
      have hop2 : ‖(avgSInv M α β θ₀ n ω - sLimInv).toEuclideanLin
            (M.gradG (thetaHat M α β θ₀ n ω))‖ ≤
          (c / 2) * ‖thetaHat M α β θ₀ n ω - M.θ‖ := by
        have hop : ‖(avgSInv M α β θ₀ n ω - sLimInv).toEuclideanLin
              (M.gradG (thetaHat M α β θ₀ n ω))‖ ≤
            ‖avgSInv M α β θ₀ n ω - sLimInv‖ * ‖M.gradG (thetaHat M α β θ₀ n ω)‖ := by
          change ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
            (avgSInv M α β θ₀ n ω - sLimInv) (M.gradG (thetaHat M α β θ₀ n ω))‖ ≤ _
          exact ContinuousLinearMap.le_opNorm _ _
        have hη₁_mul : η₁ * ((1 / 4 : ℝ) * M.d_Φ ^ 2) ≤ c / 2 := by
          dsimp only [η₁]
          have hden_pos : 0 < (1 / 4 : ℝ) * M.d_Φ ^ 2 + 1 := by positivity
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
          nlinarith
        calc ‖(avgSInv M α β θ₀ n ω - sLimInv).toEuclideanLin
                (M.gradG (thetaHat M α β θ₀ n ω))‖
            ≤ ‖avgSInv M α β θ₀ n ω - sLimInv‖ *
                (((1 / 4 : ℝ) * M.d_Φ ^ 2) * ‖thetaHat M α β θ₀ n ω - M.θ‖) :=
              hop.trans (mul_le_mul_of_nonneg_left hgrad_lip (norm_nonneg _))
          _ ≤ η₁ * (((1 / 4 : ℝ) * M.d_Φ ^ 2) * ‖thetaHat M α β θ₀ n ω - M.θ‖) :=
              mul_le_mul_of_nonneg_right hS_dist.le (by positivity)
          _ = (η₁ * ((1 / 4 : ℝ) * M.d_Φ ^ 2)) * ‖thetaHat M α β θ₀ n ω - M.θ‖ := by ring
          _ ≤ (c / 2) * ‖thetaHat M α β θ₀ n ω - M.θ‖ :=
              mul_le_mul_of_nonneg_right hη₁_mul (norm_nonneg _)
      have hop3 : ‖sLimInv.toEuclideanLin
            (M.taylorGradRemainder (thetaHat M α β θ₀ n ω))‖ ≤
          (c / 2) * ‖thetaHat M α β θ₀ n ω - M.θ‖ := by
        have hop : ‖sLimInv.toEuclideanLin
              (M.taylorGradRemainder (thetaHat M α β θ₀ n ω))‖ ≤
            ‖sLimInv‖ * ‖M.taylorGradRemainder (thetaHat M α β θ₀ n ω)‖ := by
          change ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
            sLimInv (M.taylorGradRemainder (thetaHat M α β θ₀ n ω))‖ ≤ _
          exact ContinuousLinearMap.le_opNorm _ _
        have hrem := M.norm_taylorGradRemainder_le (thetaHat M α β θ₀ n ω)
        have hnn_k : 0 ≤ M.d_Φ ^ 3 / (12 * Real.sqrt 3) := by positivity
        have hη₂_mul : ‖sLimInv‖ * ((M.d_Φ ^ 3 / (12 * Real.sqrt 3)) * η₂) ≤ c / 2 := by
          dsimp only [η₂]
          have hden_pos : 0 <
              (‖sLimInv‖ + 1) * (M.d_Φ ^ 3 / (12 * Real.sqrt 3)) + 1 := by positivity
          rw [← mul_assoc, mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_two]
          nlinarith [norm_nonneg sLimInv]
        calc ‖sLimInv.toEuclideanLin (M.taylorGradRemainder (thetaHat M α β θ₀ n ω))‖
            ≤ ‖sLimInv‖ * ((M.d_Φ ^ 3 / (12 * Real.sqrt 3)) *
                ‖thetaHat M α β θ₀ n ω - M.θ‖ ^ 2) :=
              hop.trans (mul_le_mul_of_nonneg_left hrem (norm_nonneg _))
          _ = ‖sLimInv‖ * ((M.d_Φ ^ 3 / (12 * Real.sqrt 3)) *
                ‖thetaHat M α β θ₀ n ω - M.θ‖) * ‖thetaHat M α β θ₀ n ω - M.θ‖ := by ring
          _ ≤ (‖sLimInv‖ * ((M.d_Φ ^ 3 / (12 * Real.sqrt 3)) * η₂)) *
                ‖thetaHat M α β θ₀ n ω - M.θ‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hθ_dist.le hnn_k) (norm_nonneg _))
                (norm_nonneg _)
          _ ≤ (c / 2) * ‖thetaHat M α β θ₀ n ω - M.θ‖ :=
              mul_le_mul_of_nonneg_right hη₂_mul (norm_nonneg _)
      have htri1 := norm_add_le
        ((avgSInv M α β θ₀ (n + 1) ω - avgSInv M α β θ₀ n ω).toEuclideanLin
            (stochGradZ M α β θ₀ n ω) +
          (avgSInv M α β θ₀ n ω - sLimInv).toEuclideanLin
            (M.gradG (thetaHat M α β θ₀ n ω)))
        (sLimInv.toEuclideanLin (M.taylorGradRemainder (thetaHat M α β θ₀ n ω)))
      have htri2 := norm_add_le
        ((avgSInv M α β θ₀ (n + 1) ω - avgSInv M α β θ₀ n ω).toEuclideanLin
          (stochGradZ M α β θ₀ n ω))
        ((avgSInv M α β θ₀ n ω - sLimInv).toEuclideanLin
          (M.gradG (thetaHat M α β θ₀ n ω)))
      have hCR_sqrt : C_R * ((n : ℝ))⁻¹ ≤
          (2 * C_R) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
        calc C_R * ((n : ℝ))⁻¹
            ≤ C_R * (2 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) :=
              mul_le_mul_of_nonneg_left (inv_le_two_sqrt_log_div hn_ge3) hCR_nn
          _ = (2 * C_R) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by ring
      calc ‖xi‖
          ≤ C_R * ((n : ℝ))⁻¹ + c * ‖thetaHat M α β θ₀ n ω - M.θ‖ := by
            dsimp only [xi, C_R] at htri1 htri2 h1 ⊢
            linarith
        _ ≤ (2 * C_R) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
              c * (‖V n‖ + E * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) :=
            add_le_add hCR_sqrt (mul_le_mul_of_nonneg_left hθ_le_V hc_pos.le)
        _ = c * ‖V n‖ + (2 * C_R + c * E) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by ring
    have hM_cross : ‖((e₀ - 1) / ((n : ℝ) * ((n : ℝ) + 1))) • martingaleM M α β θ₀ n ω‖ ≤
        (|e₀ - 1| * E / ((n : ℝ) + 1)) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hn_pos hn1_pos)]
      calc |e₀ - 1| / ((n : ℝ) * ((n : ℝ) + 1)) * ‖martingaleM M α β θ₀ n ω‖
          = (|e₀ - 1| / ((n : ℝ) + 1)) * (((n : ℝ))⁻¹ * ‖martingaleM M α β θ₀ n ω‖) := by
            field_simp [hn_pos.ne', hn1_pos.ne']
        _ ≤ (|e₀ - 1| / ((n : ℝ) + 1)) * (E * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hM_bound_n (by positivity)
        _ = (|e₀ - 1| * E / ((n : ℝ) + 1)) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by ring
    rw [hV_id]
    have htri : ‖(1 - e₀ / ((n : ℝ) + 1)) • V n +
          ((e₀ - 1) / ((n : ℝ) * ((n : ℝ) + 1))) • martingaleM M α β θ₀ n ω -
          (((n : ℝ) + 1)⁻¹) • xi‖ ≤
        (1 - e₀ / ((n : ℝ) + 1)) * ‖V n‖ +
          ‖((e₀ - 1) / ((n : ℝ) * ((n : ℝ) + 1))) • martingaleM M α β θ₀ n ω‖ +
          ((n : ℝ) + 1)⁻¹ * ‖xi‖ := by
      have h1 : ‖(1 - e₀ / ((n : ℝ) + 1)) • V n‖ = (1 - e₀ / ((n : ℝ) + 1)) * ‖V n‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff_nn]
      have h2 : ‖(((n : ℝ) + 1)⁻¹) • xi‖ = ((n : ℝ) + 1)⁻¹ * ‖xi‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn1_pos)]
      rw [← h1, ← h2]
      exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    have hxi_div : ((n : ℝ) + 1)⁻¹ * ‖xi‖ ≤
        (c / ((n : ℝ) + 1)) * ‖V n‖ +
          ((2 * C_R + c * E) / ((n : ℝ) + 1)) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
      calc ((n : ℝ) + 1)⁻¹ * ‖xi‖
          ≤ ((n : ℝ) + 1)⁻¹ *
              (c * ‖V n‖ + (2 * C_R + c * E) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hxi_norm (inv_nonneg.mpr hn1_pos.le)
        _ = (c / ((n : ℝ) + 1)) * ‖V n‖ +
              ((2 * C_R + c * E) / ((n : ℝ) + 1)) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
            ring
    have he_split : (1 - e₀ / ((n : ℝ) + 1)) * ‖V n‖ + (c / ((n : ℝ) + 1)) * ‖V n‖ =
        (1 - e / ((n : ℝ) + 1)) * ‖V n‖ := by
      dsimp only [e]
      ring
    have hA_split :
        (|e₀ - 1| * E / ((n : ℝ) + 1)) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
          ((2 * C_R + c * E) / ((n : ℝ) + 1)) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) =
        (A / ((n : ℝ) + 1)) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
      dsimp only [A]
      ring
    linarith
  obtain ⟨C_V, hCV_pos, hV_rate⟩ :=
    cesaro_rate_sqrt_log_div (L := fun k ↦ ‖V k‖) he hA_nn hN₀_ge2 hstep
  refine ⟨(C_V + E) ^ 2, sq_pos_of_pos (by positivity), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hM_bound_n : ((n : ℝ))⁻¹ * ‖martingaleM M α β θ₀ n ω‖ ≤
      E * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
    have hb := hM_bound n hn
    have hsq_eq : ((n : ℝ))⁻¹ * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) =
        Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
      rw [Real.sqrt_mul hn_pos.le, Real.sqrt_div hlog_nn]
      have hs_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      field_simp [hs_ne]
      rw [Real.sq_sqrt hn_pos.le]
    calc ((n : ℝ))⁻¹ * ‖martingaleM M α β θ₀ n ω‖
        ≤ ((n : ℝ))⁻¹ * (E * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hn_pos.le)
      _ = E * (((n : ℝ))⁻¹ * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by ring
      _ = E * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by rw [hsq_eq]
  have hid : thetaHat M α β θ₀ n ω - M.θ =
      V n - ((n : ℝ))⁻¹ • martingaleM M α β θ₀ n ω := by
    dsimp only [V]
    abel
  have hnorm_θ : ‖thetaHat M α β θ₀ n ω - M.θ‖ ≤
      (C_V + E) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
    rw [hid]
    have htri := norm_sub_le (V n) (((n : ℝ))⁻¹ • martingaleM M α β θ₀ n ω)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos)] at htri
    have hVn := hV_rate n hn
    linarith
  calc ‖thetaHat M α β θ₀ n ω - M.θ‖ ^ 2
      ≤ ((C_V + E) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
          exact hnorm_θ)
    _ = (C_V + E) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn hn_pos.le)]

private lemma condExp_stepWeightC_outerSelf_ae_eq {α β : ℝ}
    (θ₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') | M.ℱ k] =ᵐ[M.μ]
      fun ω ↦ α • M.hessianG (thetaHat M α β θ₀ k ω) +
        β • (M.hessianG M.θ +
          ∫ ω', (Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ 1 ω'⟫ -
            Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) ^ 2 • outerSelf (M.Φ 1 ω') ∂M.μ) := by
  have hcont_outer :
      Continuous (outerSelf : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :=
    continuous_matrix fun i j ↦
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
        ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))
  have hA_int :
      Integrable (fun ω' ↦ stepWeightA M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω')) M.μ := by
    refine Integrable.of_bound
      ((continuous_logisticVar.comp_stronglyMeasurable
        (((stronglyAdapted_iterates M θ₀ α β).1 k |>.mono (M.ℱ.le k)).inner
          (M.stronglyMeasurable_Φ_ambient k))).smul
        (hcont_outer.comp_stronglyMeasurable
          (M.stronglyMeasurable_Φ_ambient k))).aestronglyMeasurable
      ((1 / 4 : ℝ) * M.d_Φ ^ 2) ?_
    filter_upwards [M.norm_Φ_le_at k] with ω' hφ
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (stepWeightA_nonneg M θ₀ k ω')]
    have houter : ‖outerSelf (M.Φ (k + 1) ω')‖ ≤ M.d_Φ ^ 2 :=
      (norm_outerSelf_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hφ 2)
    exact mul_le_mul (stepWeightA_le_quarter M θ₀ k ω') houter (norm_nonneg _) (by norm_num)
  have hB_int :
      Integrable (fun ω' ↦ stepWeightB M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω')) M.μ := by
    refine Integrable.of_bound
      (((((by fun_prop : Continuous Real.sigmoid).comp_stronglyMeasurable
        (((stronglyAdapted_iterates M θ₀ α β).1 k |>.mono (M.ℱ.le k)).inner
          (M.stronglyMeasurable_Φ_ambient k))).sub
        (M.stronglyMeasurable_Y_ambient k)).pow 2).smul
        (hcont_outer.comp_stronglyMeasurable
          (M.stronglyMeasurable_Φ_ambient k))).aestronglyMeasurable
      (4 * M.d_Φ ^ 2) ?_
    filter_upwards [M.norm_Φ_le_at k] with ω' hφ
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (stepWeightB_nonneg M θ₀ k ω')]
    have hy := M.Y_mem_Icc k ω'
    have habs : |Real.sigmoid ⟪thetaHat M α β θ₀ k ω', M.Φ (k + 1) ω'⟫ - M.Y (k + 1) ω'| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [Real.sigmoid_pos ⟪thetaHat M α β θ₀ k ω', M.Φ (k + 1) ω'⟫,
        Real.sigmoid_lt_one ⟪thetaHat M α β θ₀ k ω', M.Φ (k + 1) ω'⟫, hy.1, hy.2]
    have hsq : stepWeightB M α β θ₀ k ω' ≤ 4 := by
      rw [stepWeightB_def]
      rw [← sq_abs]
      have hnn := abs_nonneg
        (Real.sigmoid ⟪thetaHat M α β θ₀ k ω', M.Φ (k + 1) ω'⟫ - M.Y (k + 1) ω')
      exact (sq_le_sq' (by linarith) habs).trans (by norm_num)
    have houter : ‖outerSelf (M.Φ (k + 1) ω')‖ ≤ M.d_Φ ^ 2 :=
      (norm_outerSelf_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hφ 2)
    exact mul_le_mul hsq houter (norm_nonneg _) (by norm_num)
  have hdecomp : (fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω')) =
      (fun ω' ↦ α • (stepWeightA M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω'))) +
        (fun ω' ↦ β • (stepWeightB M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω'))) := by
    ext ω' i j
    simp only [Pi.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, stepWeightC_def]
    ring
  rw [hdecomp]
  filter_upwards [condExp_add (hA_int.smul α) (hB_int.smul β) (M.ℱ k),
    condExp_smul α (fun ω' ↦ stepWeightA M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω')) (M.ℱ k),
    condExp_smul β (fun ω' ↦ stepWeightB M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω')) (M.ℱ k),
    M.condExp_stepWeightA_outerSelf_ae_eq α β θ₀ k,
    M.condExp_stepWeightB_outerSelf_ae_eq α β θ₀ k] with ω hadd hsmA hsmB hceA hceB
  simp only [Pi.add_apply, Pi.smul_apply] at hadd hsmA hsmB
  exact (hadd.trans (congrArg₂ (· + ·) hsmA hsmB)).trans
    (congrArg₂ (· + ·) (congrArg (α • ·) hceA) (congrArg (β • ·) hceB))

/-- **Theorem 3.2 (`\label{hsna_th_rates_res2}`, Equation (14)): almost sure rate of convergence
for $\overline{S}_n$**: for $\alpha \ge 0$, $\beta > 0$, and $\alpha + \beta < 2$,
$\|\overline{S}_n - (\alpha + \beta)\nabla^2 G(\theta)\|^2 =
\mathcal{O}\left(\frac{\log n}{n}\right)$ almost surely. -/
theorem ae_rate_avgS {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hab : α + β < 2)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂M.μ, ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 2,
      ‖avgS M α β θ₀ n ω - (α + β) • M.hessianG M.θ‖ ^ 2 ≤
        C * (Real.log (n : ℝ) / (n : ℝ)) := by
  have hd_nn : 0 ≤ M.d_Φ := M.d_Φ_pos.le
  let sLim : Matrix (Fin d) (Fin d) ℝ := (α + β) • M.hessianG M.θ
  filter_upwards [M.ae_rate_thetaHat hα hβ hab θ₀,
    ae_exists_norm_martingaleT_le_sqrt_mul_log M hα hβ θ₀,
    ae_all_iff.mpr fun k ↦ M.condExp_stepWeightC_outerSelf_ae_eq θ₀ k] with ω hθ_rate hT_rate hceC
  obtain ⟨C_θ, hCθ_pos, hθ_bound⟩ := hθ_rate
  obtain ⟨E_T, hET_pos, hT_bound⟩ := hT_rate
  let K_drift : ℝ := α * (M.d_Φ ^ 3 / (6 * Real.sqrt 3)) + β * ((1 / 16 : ℝ) * M.d_Φ ^ 4)
  have hK_drift_nn : 0 ≤ K_drift := by dsimp only [K_drift]; positivity
  have hdrift_pt : ∀ k : ℕ,
      ‖M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') | M.ℱ k] ω - sLim‖ ≤
        K_drift * (‖thetaHat M α β θ₀ k ω - M.θ‖ + ‖thetaHat M α β θ₀ k ω - M.θ‖ ^ 2) := by
    intro k
    rw [hceC k]
    have hsplit : α • M.hessianG (thetaHat M α β θ₀ k ω) +
          β • (M.hessianG M.θ +
            ∫ ω', (Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ 1 ω'⟫ -
              Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) ^ 2 • outerSelf (M.Φ 1 ω') ∂M.μ) - sLim =
        α • (M.hessianG (thetaHat M α β θ₀ k ω) - M.hessianG M.θ) +
          β • ∫ ω', (Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ 1 ω'⟫ -
            Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) ^ 2 • outerSelf (M.Φ 1 ω') ∂M.μ := by
      dsimp only [sLim]
      rw [add_smul, smul_add, smul_sub]
      abel
    rw [hsplit]
    have h1 : ‖α • (M.hessianG (thetaHat M α β θ₀ k ω) - M.hessianG M.θ)‖ ≤
        α * (M.d_Φ ^ 3 / (6 * Real.sqrt 3)) * ‖thetaHat M α β θ₀ k ω - M.θ‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
      calc α * ‖M.hessianG (thetaHat M α β θ₀ k ω) - M.hessianG M.θ‖
          ≤ α * ((M.d_Φ ^ 3 / (6 * Real.sqrt 3)) * ‖thetaHat M α β θ₀ k ω - M.θ‖) :=
            mul_le_mul_of_nonneg_left (M.norm_hessianG_sub_le _ _) hα
        _ = α * (M.d_Φ ^ 3 / (6 * Real.sqrt 3)) * ‖thetaHat M α β θ₀ k ω - M.θ‖ := by ring
    have h2 : ‖β • ∫ ω', (Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ 1 ω'⟫ -
          Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) ^ 2 • outerSelf (M.Φ 1 ω') ∂M.μ‖ ≤
        β * ((1 / 16 : ℝ) * M.d_Φ ^ 4) * ‖thetaHat M α β θ₀ k ω - M.θ‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ]
      have hint_le : ‖∫ ω', (Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ 1 ω'⟫ -
            Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) ^ 2 • outerSelf (M.Φ 1 ω') ∂M.μ‖ ≤
          ((1 / 16 : ℝ) * M.d_Φ ^ 4) * ‖thetaHat M α β θ₀ k ω - M.θ‖ ^ 2 := by
        refine (norm_integral_le_integral_norm _).trans ?_
        have hpt : ∀ᵐ ω' ∂M.μ,
            ‖(Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ 1 ω'⟫ -
              Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) ^ 2 • outerSelf (M.Φ 1 ω')‖ ≤
            ((1 / 16 : ℝ) * M.d_Φ ^ 4) * ‖thetaHat M α β θ₀ k ω - M.θ‖ ^ 2 := by
          filter_upwards [M.norm_Φ_le] with ω' hφ
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hsig := abs_logisticLink_sub_le ⟪thetaHat M α β θ₀ k ω, M.Φ 1 ω'⟫
            ⟪M.θ, M.Φ 1 ω'⟫
          rw [logisticLink_def] at hsig
          rw [← inner_sub_left] at hsig
          have hinn : |⟪thetaHat M α β θ₀ k ω - M.θ, M.Φ 1 ω'⟫| ≤
              ‖thetaHat M α β θ₀ k ω - M.θ‖ * M.d_Φ :=
            (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left hφ (norm_nonneg _))
          have hsq_sig : (Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ 1 ω'⟫ -
                Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) ^ 2 ≤
              ((1 / 16 : ℝ) * M.d_Φ ^ 2) * ‖thetaHat M α β θ₀ k ω - M.θ‖ ^ 2 := by
            rw [← sq_abs]
            have hrhs_nn : 0 ≤ (1 / 4 : ℝ) * (‖thetaHat M α β θ₀ k ω - M.θ‖ * M.d_Φ) := by
              positivity
            calc |Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ 1 ω'⟫ -
                    Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫| ^ 2
                ≤ ((1 / 4 : ℝ) * (‖thetaHat M α β θ₀ k ω - M.θ‖ * M.d_Φ)) ^ 2 :=
                  sq_le_sq.mpr (by
                    rw [abs_abs, abs_of_nonneg hrhs_nn]
                    exact hsig.trans (mul_le_mul_of_nonneg_left hinn (by norm_num)))
              _ = ((1 / 16 : ℝ) * M.d_Φ ^ 2) * ‖thetaHat M α β θ₀ k ω - M.θ‖ ^ 2 := by ring
          have houter : ‖outerSelf (M.Φ 1 ω')‖ ≤ M.d_Φ ^ 2 :=
            (norm_outerSelf_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hφ 2)
          calc (Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ 1 ω'⟫ -
                  Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) ^ 2 * ‖outerSelf (M.Φ 1 ω')‖
              ≤ (((1 / 16 : ℝ) * M.d_Φ ^ 2) * ‖thetaHat M α β θ₀ k ω - M.θ‖ ^ 2) * M.d_Φ ^ 2 :=
                mul_le_mul hsq_sig houter (norm_nonneg _) (by positivity)
            _ = ((1 / 16 : ℝ) * M.d_Φ ^ 4) * ‖thetaHat M α β θ₀ k ω - M.θ‖ ^ 2 := by ring
        calc ∫ ω', ‖(Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ 1 ω'⟫ -
                Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) ^ 2 • outerSelf (M.Φ 1 ω')‖ ∂M.μ
            ≤ ∫ _ : Ω, ((1 / 16 : ℝ) * M.d_Φ ^ 4) * ‖thetaHat M α β θ₀ k ω - M.θ‖ ^ 2 ∂M.μ :=
              integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const _) hpt
          _ = ((1 / 16 : ℝ) * M.d_Φ ^ 4) * ‖thetaHat M α β θ₀ k ω - M.θ‖ ^ 2 := by
              simp [integral_const]
      calc β * ‖∫ ω', (Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ 1 ω'⟫ -
              Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) ^ 2 • outerSelf (M.Φ 1 ω') ∂M.μ‖
          ≤ β * (((1 / 16 : ℝ) * M.d_Φ ^ 4) * ‖thetaHat M α β θ₀ k ω - M.θ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hint_le hβ.le
        _ = β * ((1 / 16 : ℝ) * M.d_Φ ^ 4) * ‖thetaHat M α β θ₀ k ω - M.θ‖ ^ 2 := by ring
    have htri := norm_add_le
      (α • (M.hessianG (thetaHat M α β θ₀ k ω) - M.hessianG M.θ))
      (β • ∫ ω', (Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ 1 ω'⟫ -
        Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) ^ 2 • outerSelf (M.Φ 1 ω') ∂M.μ)
    have hc1 : 0 ≤ α * (M.d_Φ ^ 3 / (6 * Real.sqrt 3)) := by positivity
    have hc2 : 0 ≤ β * ((1 / 16 : ℝ) * M.d_Φ ^ 4) := by positivity
    calc ‖α • (M.hessianG (thetaHat M α β θ₀ k ω) - M.hessianG M.θ) +
            β • ∫ ω', (Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ 1 ω'⟫ -
              Real.sigmoid ⟪M.θ, M.Φ 1 ω'⟫) ^ 2 • outerSelf (M.Φ 1 ω') ∂M.μ‖
        ≤ α * (M.d_Φ ^ 3 / (6 * Real.sqrt 3)) * ‖thetaHat M α β θ₀ k ω - M.θ‖ +
            β * ((1 / 16 : ℝ) * M.d_Φ ^ 4) * ‖thetaHat M α β θ₀ k ω - M.θ‖ ^ 2 :=
          htri.trans (add_le_add h1 h2)
      _ ≤ K_drift * (‖thetaHat M α β θ₀ k ω - M.θ‖ + ‖thetaHat M α β θ₀ k ω - M.θ‖ ^ 2) := by
          dsimp only [K_drift]
          nlinarith [norm_nonneg (thetaHat M α β θ₀ k ω - M.θ),
            sq_nonneg ‖thetaHat M α β θ₀ k ω - M.θ‖]
  have hdrift_k2 : ∀ k ≥ 2,
      ‖M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') | M.ℱ k] ω - sLim‖ ≤
        K_drift * (Real.sqrt C_θ + C_θ) * Real.sqrt (Real.log (k : ℝ) / (k : ℝ)) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt1
    have hlog_le_k : Real.log (k : ℝ) ≤ (k : ℝ) :=
      (Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)
    have hdiv_nn : 0 ≤ Real.log (k : ℝ) / (k : ℝ) := div_nonneg hlog_pos.le hk_pos.le
    have hdiv_le1 : Real.log (k : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hlog_le_k
    have hdiv_le_sqrt : Real.log (k : ℝ) / (k : ℝ) ≤ Real.sqrt (Real.log (k : ℝ) / (k : ℝ)) := by
      have hsq : (Real.log (k : ℝ) / (k : ℝ)) ^ 2 ≤
          (Real.sqrt (Real.log (k : ℝ) / (k : ℝ))) ^ 2 := by
        rw [Real.sq_sqrt hdiv_nn]
        nlinarith
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg hdiv_nn, abs_of_nonneg (Real.sqrt_nonneg _)] at habs
    have hsq_le := hθ_bound k hk
    have hlin_le : ‖thetaHat M α β θ₀ k ω - M.θ‖ ≤
        Real.sqrt C_θ * Real.sqrt (Real.log (k : ℝ) / (k : ℝ)) := by
      have hsq : ‖thetaHat M α β θ₀ k ω - M.θ‖ ^ 2 ≤
          (Real.sqrt C_θ * Real.sqrt (Real.log (k : ℝ) / (k : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hCθ_pos.le, Real.sq_sqrt hdiv_nn]
        exact hsq_le
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs
    have hsq_le' : ‖thetaHat M α β θ₀ k ω - M.θ‖ ^ 2 ≤
        C_θ * Real.sqrt (Real.log (k : ℝ) / (k : ℝ)) :=
      hsq_le.trans (mul_le_mul_of_nonneg_left hdiv_le_sqrt hCθ_pos.le)
    calc ‖M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') | M.ℱ k] ω - sLim‖
        ≤ K_drift * (‖thetaHat M α β θ₀ k ω - M.θ‖ + ‖thetaHat M α β θ₀ k ω - M.θ‖ ^ 2) :=
          hdrift_pt k
      _ ≤ K_drift * (Real.sqrt C_θ * Real.sqrt (Real.log (k : ℝ) / (k : ℝ)) +
            C_θ * Real.sqrt (Real.log (k : ℝ) / (k : ℝ))) :=
          mul_le_mul_of_nonneg_left (add_le_add hlin_le hsq_le') hK_drift_nn
      _ = K_drift * (Real.sqrt C_θ + C_θ) * Real.sqrt (Real.log (k : ℝ) / (k : ℝ)) := by ring
  let C_init0 : ℝ := ‖matS M α β θ₀ 0 ω‖ +
    ‖M.μ[fun ω' ↦ stepWeightC M α β θ₀ 0 ω' • outerSelf (M.Φ 1 ω') | M.ℱ 0] ω - sLim‖ +
    ‖M.μ[fun ω' ↦ stepWeightC M α β θ₀ 1 ω' • outerSelf (M.Φ 2 ω') | M.ℱ 1] ω - sLim‖
  let C_S : ℝ := C_init0 + E_T + 2 * (K_drift * (Real.sqrt C_θ + C_θ))
  have hCS_pos : 0 < C_S := by
    have : 0 ≤ C_init0 := by dsimp only [C_init0]; positivity
    dsimp only [C_S]
    positivity
  refine ⟨C_S ^ 2, sq_pos_of_pos hCS_pos, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hlog_ge_half : 1 / 2 ≤ Real.log (n : ℝ) := half_le_log_of_two_le n hn
  have hmat_id : matS M α β θ₀ n ω - (n : ℝ) • sLim =
      matS M α β θ₀ 0 ω + martingaleT M α β θ₀ n ω +
        ∑ k ∈ Finset.range n,
          (M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') | M.ℱ k] ω -
            sLim) := by
    have hS_sum : ∀ m : ℕ, matS M α β θ₀ m ω =
        matS M α β θ₀ 0 ω + ∑ k ∈ Finset.range m,
          stepWeightC M α β θ₀ k ω • outerSelf (M.Φ (k + 1) ω) := fun m ↦ by
      induction m with
      | zero => simp
      | succ j ih => rw [matS_succ, Finset.sum_range_succ, ih, add_assoc]
    have hnslim : (n : ℝ) • sLim = ∑ _ ∈ Finset.range n, sLim := by
      rw [Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
    rw [hS_sum n, hnslim, martingaleT_def]
    calc matS M α β θ₀ 0 ω +
          ∑ k ∈ Finset.range n, stepWeightC M α β θ₀ k ω • outerSelf (M.Φ (k + 1) ω) -
          ∑ _ ∈ Finset.range n, sLim
        = matS M α β θ₀ 0 ω +
            ∑ k ∈ Finset.range n,
              (stepWeightC M α β θ₀ k ω • outerSelf (M.Φ (k + 1) ω) - sLim) := by
          rw [add_sub_assoc, ← Finset.sum_sub_distrib]
      _ = matS M α β θ₀ 0 ω +
            ∑ k ∈ Finset.range n,
              ((stepWeightC M α β θ₀ k ω • outerSelf (M.Φ (k + 1) ω) -
                  M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') | M.ℱ k] ω) +
                (M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') | M.ℱ k] ω -
                  sLim)) := by
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          abel
      _ = matS M α β θ₀ 0 ω +
            ∑ k ∈ Finset.range n,
              (stepWeightC M α β θ₀ k ω • outerSelf (M.Φ (k + 1) ω) -
                M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') | M.ℱ k] ω) +
            ∑ k ∈ Finset.range n,
              (M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') | M.ℱ k] ω -
                sLim) := by
          rw [Finset.sum_add_distrib, add_assoc]
  have hsum_drift :
      ‖∑ k ∈ Finset.range n,
          (M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') | M.ℱ k] ω -
            sLim)‖ ≤
        ‖M.μ[fun ω' ↦ stepWeightC M α β θ₀ 0 ω' • outerSelf (M.Φ 1 ω') | M.ℱ 0] ω - sLim‖ +
          ‖M.μ[fun ω' ↦ stepWeightC M α β θ₀ 1 ω' • outerSelf (M.Φ 2 ω') | M.ℱ 1] ω - sLim‖ +
          2 * (K_drift * (Real.sqrt C_θ + C_θ)) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    have hsplit_range : Finset.range n = insert 0 (insert 1 (Finset.Icc 2 (n - 1))) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit_range, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have htri1 :
        ‖(M.μ[fun ω' ↦ stepWeightC M α β θ₀ 0 ω' • outerSelf (M.Φ 1 ω') | M.ℱ 0] ω - sLim) +
          ((M.μ[fun ω' ↦ stepWeightC M α β θ₀ 1 ω' • outerSelf (M.Φ 2 ω') | M.ℱ 1] ω - sLim) +
            ∑ k ∈ Finset.Icc 2 (n - 1),
              (M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') | M.ℱ k] ω -
                sLim))‖ ≤
          ‖M.μ[fun ω' ↦ stepWeightC M α β θ₀ 0 ω' • outerSelf (M.Φ 1 ω') | M.ℱ 0] ω - sLim‖ +
            ‖M.μ[fun ω' ↦ stepWeightC M α β θ₀ 1 ω' • outerSelf (M.Φ 2 ω') | M.ℱ 1] ω - sLim‖ +
            ‖∑ k ∈ Finset.Icc 2 (n - 1),
              (M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') | M.ℱ k] ω -
                sLim)‖ :=
      (norm_add_le _ _).trans
        ((add_le_add_right (norm_add_le _ _) _).trans_eq (add_assoc _ _ _).symm)
    have htail :
        ‖∑ k ∈ Finset.Icc 2 (n - 1),
            (M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') | M.ℱ k] ω -
              sLim)‖ ≤
          2 * (K_drift * (Real.sqrt C_θ + C_θ)) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      calc ‖∑ k ∈ Finset.Icc 2 (n - 1),
              (M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') | M.ℱ k] ω -
                sLim)‖
          ≤ ∑ k ∈ Finset.Icc 2 (n - 1),
              ‖M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') | M.ℱ k] ω -
                sLim‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 2 (n - 1),
              (K_drift * (Real.sqrt C_θ + C_θ)) * Real.sqrt (Real.log (k : ℝ) / (k : ℝ)) :=
            Finset.sum_le_sum fun k hk ↦ hdrift_k2 k (Finset.mem_Icc.mp hk).1
        _ ≤ ∑ k ∈ Finset.Icc 2 n,
              (K_drift * (Real.sqrt C_θ + C_θ)) * Real.sqrt (Real.log (k : ℝ) / (k : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc le_rfl (by omega)) (fun _ _ _ ↦ by positivity)
        _ = (K_drift * (Real.sqrt C_θ + C_θ)) *
              ∑ k ∈ Finset.Icc 2 n, Real.sqrt (Real.log (k : ℝ) / (k : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ (K_drift * (Real.sqrt C_θ + C_θ)) * (2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_Icc_sqrt_log_div_le n hn) (by positivity)
        _ = 2 * (K_drift * (Real.sqrt C_θ + C_θ)) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
            ring
    exact htri1.trans (add_le_add_right htail _)
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [← Real.sqrt_one]
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hmat_norm : ‖matS M α β θ₀ n ω - (n : ℝ) • sLim‖ ≤
      C_S * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [hmat_id]
    have htri : ‖(matS M α β θ₀ 0 ω + martingaleT M α β θ₀ n ω) +
          ∑ k ∈ Finset.range n,
            (M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') | M.ℱ k] ω -
              sLim)‖ ≤
        (‖matS M α β θ₀ 0 ω‖ + ‖martingaleT M α β θ₀ n ω‖) +
          ‖∑ k ∈ Finset.range n,
            (M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') | M.ℱ k] ω -
              sLim)‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    have hT := hT_bound n hn
    have hC0_nn : 0 ≤ C_init0 := by dsimp only [C_init0]; positivity
    have hstep1 : ‖matS M α β θ₀ 0 ω + martingaleT M α β θ₀ n ω +
          ∑ k ∈ Finset.range n,
            (M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') | M.ℱ k] ω -
              sLim)‖ ≤
        C_init0 + E_T * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) +
          2 * (K_drift * (Real.sqrt C_θ + C_θ)) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      have hcomb := add_le_add (add_le_add_left hT ‖matS M α β θ₀ 0 ω‖) hsum_drift
      dsimp only [C_init0]
      linarith [htri, hcomb]
    calc ‖matS M α β θ₀ 0 ω + martingaleT M α β θ₀ n ω + _‖
        ≤ C_init0 + E_T * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) +
            2 * (K_drift * (Real.sqrt C_θ + C_θ)) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
          hstep1
      _ ≤ C_init0 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) +
            E_T * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) +
            2 * (K_drift * (Real.sqrt C_θ + C_θ)) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
          nlinarith
      _ = C_S * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
          dsimp only [C_S]
          ring
  have havg_eq : avgS M α β θ₀ n ω - sLim =
      ((n : ℝ))⁻¹ • (matS M α β θ₀ n ω - (n : ℝ) • sLim) := by
    simp [avgS_def, smul_sub, smul_smul, inv_mul_cancel₀ hn_pos.ne']
  have havg_norm : ‖avgS M α β θ₀ n ω - sLim‖ ≤ C_S * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
    rw [havg_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos)]
    have hsq_eq : ((n : ℝ))⁻¹ * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) =
        Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
      rw [Real.sqrt_mul hn_pos.le, Real.sqrt_div hlog_pos.le]
      have hs_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      field_simp [hs_ne]
      rw [Real.sq_sqrt hn_pos.le]
    calc ((n : ℝ))⁻¹ * ‖matS M α β θ₀ n ω - (n : ℝ) • sLim‖
        ≤ ((n : ℝ))⁻¹ * (C_S * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hmat_norm (inv_nonneg.mpr hn_pos.le)
      _ = C_S * (((n : ℝ))⁻¹ * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by ring
      _ = C_S * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by rw [hsq_eq]
  calc ‖avgS M α β θ₀ n ω - sLim‖ ^ 2
      ≤ (C_S * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
          exact havg_norm)
    _ = C_S ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_pos.le hn_pos.le)]

private lemma norm_inv_sub_inv_sq_le {A AInv B BInv : Matrix (Fin d) (Fin d) ℝ} {B₀ : ℝ}
    (hA : AInv * A = 1) (hB : B * BInv = 1) (hAInv : ‖AInv‖ ≤ B₀) :
    ‖AInv - BInv‖ ^ 2 ≤ (B₀ * ‖BInv‖) ^ 2 * ‖A - B‖ ^ 2 := by
  have hres : AInv - BInv = AInv * (B - A) * BInv := by
    symm
    calc AInv * (B - A) * BInv
        = AInv * (B * BInv) - (AInv * A) * BInv := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = AInv - BInv := by rw [hB, hA, Matrix.mul_one, Matrix.one_mul]
  have hnorm_res : ‖AInv - BInv‖ ≤ (B₀ * ‖BInv‖) * ‖A - B‖ := by
    rw [hres]
    calc ‖AInv * (B - A) * BInv‖
        ≤ ‖AInv * (B - A)‖ * ‖BInv‖ := norm_mul_le _ _
      _ ≤ (‖AInv‖ * ‖B - A‖) * ‖BInv‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = (‖AInv‖ * ‖A - B‖) * ‖BInv‖ := by rw [norm_sub_rev]
      _ ≤ (B₀ * ‖A - B‖) * ‖BInv‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hAInv (norm_nonneg _)) (norm_nonneg _)
      _ = (B₀ * ‖BInv‖) * ‖A - B‖ := by ring
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_res 2).trans_eq (by ring)

/-- Almost sure uniform operator-norm bound $\sup_{k \ge 0} \|\overline{S}_k^{-1}\| < \infty$. -/
lemma exists_bound_avgSInv {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂M.μ, ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ k : ℕ, ‖avgSInv M α β θ₀ k ω‖ ≤ B₀ := by
  filter_upwards [M.ae_tendsto_avgSInv hα hβ θ₀] with ω hSInv
  let limM := ((α + β)⁻¹ • (M.hessianG M.θ)⁻¹)
  obtain ⟨N_1, hN_1⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hSInv 1 zero_lt_one)
  let B₀ : ℝ := max (Finset.sup' (Finset.range (N_1 + 1)) ⟨0, Finset.mem_range.mpr (by omega)⟩
    (fun k ↦ ‖avgSInv M α β θ₀ k ω‖)) (‖limM‖ + 1)
  refine ⟨B₀, le_trans (by positivity) (le_max_right _ _), fun k ↦ ?_⟩
  by_cases hk : k ≤ N_1
  · exact (Finset.le_sup' (fun m ↦ ‖avgSInv M α β θ₀ m ω‖)
      (Finset.mem_range.mpr (by omega))).trans (le_max_left _ _)
  · push Not at hk
    have hd := hN_1 k hk.le
    rw [dist_eq_norm] at hd
    have htri : ‖avgSInv M α β θ₀ k ω‖ ≤
        ‖limM‖ + ‖avgSInv M α β θ₀ k ω - limM‖ := norm_le_insert' _ _
    linarith [le_max_right
      (Finset.sup' (Finset.range (N_1 + 1)) ⟨0, Finset.mem_range.mpr (by omega)⟩
        (fun m ↦ ‖avgSInv M α β θ₀ m ω‖)) (‖limM‖ + 1)]

/-- **Theorem 3.2 (`\label{hsna_th_rates_res3}`, Equation (15)): almost sure rate of convergence
for $\overline{S}_n^{-1}$**: for $\alpha \ge 0$, $\beta > 0$, and $\alpha + \beta < 2$,
$\|\overline{S}_n^{-1} - (\alpha + \beta)^{-1}(\nabla^2 G(\theta))^{-1}\|^2 =
\mathcal{O}\left(\frac{\log n}{n}\right)$ almost surely. -/
theorem ae_rate_avgSInv {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hab : α + β < 2)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂M.μ, ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 2,
      ‖avgSInv M α β θ₀ n ω - ((α + β)⁻¹ • (M.hessianG M.θ)⁻¹)‖ ^ 2 ≤
        C * (Real.log (n : ℝ) / (n : ℝ)) := by
  have hab_pos : 0 < α + β := by linarith
  have hsLim_mul :
      ((α + β) • M.hessianG M.θ) * ((α + β)⁻¹ • (M.hessianG M.θ)⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hab_pos.ne', one_smul,
      Matrix.mul_nonsing_inv (M.hessianG M.θ) (Ne.isUnit M.hessianG_θ_posDef.det_pos.ne')]
  filter_upwards [M.ae_rate_avgS hα hβ hab θ₀, M.exists_bound_avgSInv hα hβ θ₀] with
    ω hS_rate hB_ex
  obtain ⟨C_S, hCS_pos, hS_bound⟩ := hS_rate
  obtain ⟨B₀, hB₀_nn, hSInv_bdd⟩ := hB_ex
  let K : ℝ := (B₀ * ‖(α + β)⁻¹ • (M.hessianG M.θ)⁻¹‖) ^ 2 + 1
  refine ⟨K * C_S, mul_pos (by positivity) hCS_pos, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hleft : avgSInv M α β θ₀ n ω * avgS M α β θ₀ n ω = 1 := by
    simp only [avgS_def, avgSInv_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [inv_mul_cancel₀ hn_pos.ne', one_smul]
    exact matSInv_mul_matS M θ₀ hα hβ.le n ω
  have hsq := norm_inv_sub_inv_sq_le hleft hsLim_mul (hSInv_bdd n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) hn_pos.le
  calc ‖avgSInv M α β θ₀ n ω - ((α + β)⁻¹ • (M.hessianG M.θ)⁻¹)‖ ^ 2
      ≤ (B₀ * ‖(α + β)⁻¹ • (M.hessianG M.θ)⁻¹‖) ^ 2 * (C_S * (Real.log (n : ℝ) / (n : ℝ))) :=
        hsq.trans (mul_le_mul_of_nonneg_left (hS_bound n hn) (sq_nonneg _))
    _ ≤ K * (C_S * (Real.log (n : ℝ) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (by positivity)
    _ = K * C_S * (Real.log (n : ℝ) / (n : ℝ)) := by ring

/-- **Theorem 3.2 (`\label{hsna_th_rates}`, Equations (13)–(15)): combined almost sure
convergence rates for HSNA**: for $\alpha \ge 0$, $\beta > 0$, and $\alpha + \beta < 2$,
almost surely
$$\|\widehat{\theta}_n - \theta\|^2 = \mathcal{O}\left(\frac{\log n}{n}\right), \quad
\|\overline{S}_n - (\alpha + \beta)\nabla^2 G(\theta)\|^2 =
\mathcal{O}\left(\frac{\log n}{n}\right), \quad
\|\overline{S}_n^{-1} - (\alpha + \beta)^{-1}(\nabla^2 G(\theta))^{-1}\|^2 =
\mathcal{O}\left(\frac{\log n}{n}\right).$$ -/
theorem hsna_th_rates {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hab : α + β < 2)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂M.μ, ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 2,
      ‖thetaHat M α β θ₀ n ω - M.θ‖ ^ 2 ≤ C * (Real.log (n : ℝ) / (n : ℝ)) ∧
      ‖avgS M α β θ₀ n ω - (α + β) • M.hessianG M.θ‖ ^ 2 ≤ C * (Real.log (n : ℝ) / (n : ℝ)) ∧
      ‖avgSInv M α β θ₀ n ω - ((α + β)⁻¹ • (M.hessianG M.θ)⁻¹)‖ ^ 2 ≤
        C * (Real.log (n : ℝ) / (n : ℝ)) := by
  filter_upwards [M.ae_rate_thetaHat hα hβ hab θ₀, M.ae_rate_avgS hα hβ hab θ₀,
    M.ae_rate_avgSInv hα hβ hab θ₀] with ω h1 h2 h3
  obtain ⟨C₁, hC₁, hb1⟩ := h1
  obtain ⟨C₂, hC₂, hb2⟩ := h2
  obtain ⟨C₃, hC₃, hb3⟩ := h3
  refine ⟨max (max C₁ C₂) C₃, lt_of_lt_of_le hC₁ ((le_max_left _ _).trans (le_max_left _ _)),
    fun n hn ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Nat.cast_nonneg n)
  exact ⟨(hb1 n hn).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) hlog_nn),
    (hb2 n hn).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) hlog_nn),
    (hb3 n hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_nn)⟩

/-- Specialization of Theorem 3.2 to the unit step-scale regime $\alpha + \beta = 1$
used in Theorems 3.3 and 3.4. -/
theorem hsna_th_rates_unit_sum {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hab1 : α + β = 1)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂M.μ, ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 2,
      ‖thetaHat M α β θ₀ n ω - M.θ‖ ^ 2 ≤ C * (Real.log (n : ℝ) / (n : ℝ)) ∧
      ‖avgS M α β θ₀ n ω - M.hessianG M.θ‖ ^ 2 ≤ C * (Real.log (n : ℝ) / (n : ℝ)) ∧
      ‖avgSInv M α β θ₀ n ω - (M.hessianG M.θ)⁻¹‖ ^ 2 ≤ C * (Real.log (n : ℝ) / (n : ℝ)) := by
  have hab2 : α + β < 2 := by linarith
  filter_upwards [M.hsna_th_rates hα hβ hab2 θ₀] with ω ⟨C, hC, hb⟩
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  have h := hb n hn
  rw [hab1, one_smul, inv_one, one_smul] at h
  exact h

end LogisticRegressionModel

end Papers.arxiv_2512_01790

end

