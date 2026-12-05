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

public import Papers.arxiv_2512_01790.ConvergenceRates

/-!
# Polylogarithmic Remainder Rates for HSNA (Appendix C & Appendix D)

This module establishes the sharp almost sure remainder rate for the Hybrid Stochastic Newton
Algorithm (HSNA) of Bernard Bercu, Luis Fredes, and Eméric Gbaguidi,
*"An hybrid stochastic Newton algorithm for logistic regression"* (`arXiv:2512.01790v1`):

1. **Polylogarithmic decay bounds (`PolylogDecay`)**:
   $(\log n)^3 \le 48\sqrt{n}$ (`log_cube_le_fortyEight_sqrt`), yielding
   $(\log n)^2 / \sqrt{n} \to 0$ (`tendsto_log_sq_div_sqrt_atTop`) and
   $(\log n)^{3/2} / \sqrt{n} \to 0$ (`tendsto_log_rpow_three_halves_div_sqrt_atTop`).
2. **Sharp remainder bound (`ae_rate_remainderDelta_sharp`, Appendix D, Equation (110))**:
   when $\alpha \ge 0$, $\beta > 0$, and $\alpha + \beta = 1$,
   $$\|\Delta_n\| = \mathcal{O}\left(\frac{\log^2 n}{n}\right) \qquad \text{a.s.}$$
3. **Negligibility at $\sqrt{n}$-scale (`ae_tendsto_sqrt_mul_remainderDelta_zero`, Appendix C,
   Equation (103))**:
   $\sqrt{n + 1} \|\Delta_n\| \to 0$ almost surely.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory Set Topology
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2512_01790

/-! ### 1. Polylogarithmic Decay vs. $\sqrt{n}$ -/

section PolylogDecay

lemma log_cube_le_fortyEight_sqrt (n : ℕ) (hn : 1 ≤ n) :
    (Real.log (n : ℝ)) ^ 3 ≤ 48 * Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hx_nn : 0 ≤ Real.log (n : ℝ) / 2 := by linarith
  have hsum_exp := Real.sum_le_exp_of_nonneg hx_nn 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one,
    div_one] at hsum_exp
  have h3fact : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  rw [h3fact] at hsum_exp
  have hexp_eq : Real.exp (Real.log (n : ℝ) / 2) = Real.sqrt (n : ℝ) := by
    rw [Real.exp_half, Real.exp_log hn_pos]
  rw [hexp_eq] at hsum_exp
  have hnn : 0 ≤ 1 + Real.log (n : ℝ) / 2 + (Real.log (n : ℝ) / 2) ^ 2 / 2 := by positivity
  linarith

lemma tendsto_log_sq_div_sqrt_atTop :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ (48 : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun n _ ↦ by positivity⟩)
    (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩) hlim
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hcube := log_cube_le_fortyEight_sqrt n (by omega)
  rw [div_le_div_iff₀ hsqrt_pos hlog_pos]
  calc (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ)
      = (Real.log (n : ℝ)) ^ 3 := by ring
    _ ≤ 48 * Real.sqrt (n : ℝ) := hcube

lemma tendsto_log_rpow_three_halves_div_sqrt_atTop :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ Real.sqrt 96 / Real.sqrt (Real.log (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun n hn ↦ by
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    exact div_nonneg (Real.rpow_nonneg hlog_nn _) (Real.sqrt_nonneg _)⟩)
    (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩) hlim
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_log_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hcube := log_cube_le_fortyEight_sqrt n (by omega)
  have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hsqrt_n_pos
    have h2 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      rw [Real.log_sqrt hn_pos.le]
      ring
    linarith
  have hsq : ((Real.log (n : ℝ)) ^ (3 / 2 : ℝ) / Real.sqrt (n : ℝ)) ^ 2 ≤
      (Real.sqrt 96 / Real.sqrt (Real.log (n : ℝ))) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hlog_pos.le,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 96), ← Real.rpow_natCast,
      ← Real.rpow_mul hlog_pos.le]
    norm_num
    rw [div_le_div_iff₀ hn_pos hlog_pos]
    calc (Real.log (n : ℝ)) ^ 3 * Real.log (n : ℝ)
        ≤ (48 * Real.sqrt (n : ℝ)) * (2 * Real.sqrt (n : ℝ)) :=
          mul_le_mul hcube hlog_le hlog_pos.le (by positivity)
      _ = 96 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = 96 * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (div_nonneg (Real.rpow_nonneg hlog_pos.le _) hsqrt_n_pos.le),
    abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hsqrt_log_pos.le)] at habs

end PolylogDecay

/-! ### 2. Sharp Remainder Rate $\Delta_n = \mathcal{O}(\log^2 n / n)$ -/

namespace LogisticRegressionModel

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)

/-- **Sharp almost sure bound on the remainder $\Delta_n$**
(`main.tex`, Appendix D, Equation (110),
`\label{hsna_th_qsl_eq6}`):
for $\alpha \ge 0$, $\beta > 0$, and $\alpha + \beta = 1$,
$$\|\Delta_n\| = \mathcal{O}\left(\frac{\log^2 n}{n}\right) \qquad \text{a.s.}$$ -/
theorem ae_rate_remainderDelta_sharp {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hab1 : α + β = 1)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂M.μ, ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 2,
      ‖remainderDelta M α β θ₀ n ω‖ ≤ C * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := by
  have hd_nn : 0 ≤ M.d_Φ := M.d_Φ_pos.le
  let sLimInv : Matrix (Fin d) (Fin d) ℝ := (α + β)⁻¹ • (M.hessianG M.θ)⁻¹
  filter_upwards [M.hsna_th_rates_unit_sum hα hβ hab1 θ₀,
    M.exists_bound_avgSInv hα hβ θ₀, M.ae_norm_Φ_le] with ω hrates hB_ex hφ_ae
  obtain ⟨C_r, hCr_pos, hrb⟩ := hrates
  obtain ⟨B₀, hB₀_nn, hSInv_bdd⟩ := hB_ex
  let term : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦
    (avgSInv M α β θ₀ (k + 1) ω - avgSInv M α β θ₀ k ω).toEuclideanLin
        (stochGradZ M α β θ₀ k ω) +
      (avgSInv M α β θ₀ k ω - sLimInv).toEuclideanLin
        (M.gradG (thetaHat M α β θ₀ k ω)) +
      sLimInv.toEuclideanLin (M.taylorGradRemainder (thetaHat M α β θ₀ k ω))
  let K_term : ℝ :=
    4 * (1 + (α + β) * M.d_Φ ^ 2 * B₀) * B₀ * M.d_Φ +
      (M.d_Φ ^ 2 / 4) * C_r +
      ‖sLimInv‖ * (M.d_Φ ^ 3 / (12 * Real.sqrt 3)) * C_r
  have hK_nn : 0 ≤ K_term := by dsimp only [K_term]; positivity
  have hterm_k2 : ∀ k ≥ 2, ‖term k‖ ≤ K_term * (Real.log (k : ℝ) / (k : ℝ)) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt1
    have hhalf := half_le_log_of_two_le k hk
    have hinv_le : ((k : ℝ))⁻¹ ≤ 2 * (Real.log (k : ℝ) / (k : ℝ)) := by
      rw [div_eq_mul_inv]
      nlinarith [inv_nonneg.mpr hk_pos.le]
    have ht1 :
        ‖(avgSInv M α β θ₀ (k + 1) ω - avgSInv M α β θ₀ k ω).toEuclideanLin
          (stochGradZ M α β θ₀ k ω)‖ ≤
          (4 * (1 + (α + β) * M.d_Φ ^ 2 * B₀) * B₀ * M.d_Φ) *
            (Real.log (k : ℝ) / (k : ℝ)) := by
      calc ‖(avgSInv M α β θ₀ (k + 1) ω - avgSInv M α β θ₀ k ω).toEuclideanLin
              (stochGradZ M α β θ₀ k ω)‖
          ≤ (2 * (1 + (α + β) * M.d_Φ ^ 2 * B₀) * B₀ * M.d_Φ) * ((k : ℝ))⁻¹ :=
            M.norm_avgSInv_succ_sub_self_mul_stochGradZ_le hα hβ.le θ₀ hB₀_nn hSInv_bdd
              (by omega) (hφ_ae k)
        _ ≤ (2 * (1 + (α + β) * M.d_Φ ^ 2 * B₀) * B₀ * M.d_Φ) *
              (2 * (Real.log (k : ℝ) / (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = (4 * (1 + (α + β) * M.d_Φ ^ 2 * B₀) * B₀ * M.d_Φ) *
              (Real.log (k : ℝ) / (k : ℝ)) := by ring
    obtain ⟨hθ_sq, _, hSInv_sq⟩ := hrb k hk
    have hSInv_eq : avgSInv M α β θ₀ k ω - sLimInv =
        avgSInv M α β θ₀ k ω - (M.hessianG M.θ)⁻¹ := by
      simp [sLimInv, hab1]
    rw [← hSInv_eq] at hSInv_sq
    have hdiv_nn : 0 ≤ Real.log (k : ℝ) / (k : ℝ) := div_nonneg hlog_pos.le hk_pos.le
    have hprod_norm :
        ‖avgSInv M α β θ₀ k ω - sLimInv‖ * ‖thetaHat M α β θ₀ k ω - M.θ‖ ≤
          C_r * (Real.log (k : ℝ) / (k : ℝ)) := by
      have hsq : (‖avgSInv M α β θ₀ k ω - sLimInv‖ * ‖thetaHat M α β θ₀ k ω - M.θ‖) ^ 2 ≤
          (C_r * (Real.log (k : ℝ) / (k : ℝ))) ^ 2 := by
        rw [mul_pow, mul_pow]
        calc ‖avgSInv M α β θ₀ k ω - sLimInv‖ ^ 2 * ‖thetaHat M α β θ₀ k ω - M.θ‖ ^ 2
            ≤ (C_r * (Real.log (k : ℝ) / (k : ℝ))) * (C_r * (Real.log (k : ℝ) / (k : ℝ))) :=
              mul_le_mul hSInv_sq hθ_sq (sq_nonneg _) (by positivity)
          _ = C_r ^ 2 * (Real.log (k : ℝ) / (k : ℝ)) ^ 2 := by ring
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        abs_of_nonneg (by positivity)] at habs
    have ht2 :
        ‖(avgSInv M α β θ₀ k ω - sLimInv).toEuclideanLin (M.gradG (thetaHat M α β θ₀ k ω))‖ ≤
          ((M.d_Φ ^ 2 / 4) * C_r) * (Real.log (k : ℝ) / (k : ℝ)) := by
      have hop :
          ‖(avgSInv M α β θ₀ k ω - sLimInv).toEuclideanLin (M.gradG (thetaHat M α β θ₀ k ω))‖ ≤
            ‖avgSInv M α β θ₀ k ω - sLimInv‖ * ‖M.gradG (thetaHat M α β θ₀ k ω)‖ := by
        change ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
          (avgSInv M α β θ₀ k ω - sLimInv) (M.gradG (thetaHat M α β θ₀ k ω))‖ ≤ _
        exact ContinuousLinearMap.le_opNorm _ _
      calc ‖(avgSInv M α β θ₀ k ω - sLimInv).toEuclideanLin (M.gradG (thetaHat M α β θ₀ k ω))‖
          ≤ ‖avgSInv M α β θ₀ k ω - sLimInv‖ * ‖M.gradG (thetaHat M α β θ₀ k ω)‖ := hop
        _ ≤ ‖avgSInv M α β θ₀ k ω - sLimInv‖ *
              (1 / 4 * M.d_Φ ^ 2 * ‖thetaHat M α β θ₀ k ω - M.θ‖) :=
            mul_le_mul_of_nonneg_left (M.norm_gradG_le_lipschitz _) (norm_nonneg _)
        _ = (M.d_Φ ^ 2 / 4) *
              (‖avgSInv M α β θ₀ k ω - sLimInv‖ * ‖thetaHat M α β θ₀ k ω - M.θ‖) := by ring
        _ ≤ (M.d_Φ ^ 2 / 4) * (C_r * (Real.log (k : ℝ) / (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hprod_norm (by positivity)
        _ = ((M.d_Φ ^ 2 / 4) * C_r) * (Real.log (k : ℝ) / (k : ℝ)) := by ring
    have ht3 :
        ‖sLimInv.toEuclideanLin (M.taylorGradRemainder (thetaHat M α β θ₀ k ω))‖ ≤
          (‖sLimInv‖ * (M.d_Φ ^ 3 / (12 * Real.sqrt 3)) * C_r) *
            (Real.log (k : ℝ) / (k : ℝ)) := by
      have hop :
          ‖sLimInv.toEuclideanLin (M.taylorGradRemainder (thetaHat M α β θ₀ k ω))‖ ≤
            ‖sLimInv‖ * ‖M.taylorGradRemainder (thetaHat M α β θ₀ k ω)‖ := by
        change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) sLimInv
          (M.taylorGradRemainder (thetaHat M α β θ₀ k ω))‖ ≤ _
        exact ContinuousLinearMap.le_opNorm _ _
      calc ‖sLimInv.toEuclideanLin (M.taylorGradRemainder (thetaHat M α β θ₀ k ω))‖
          ≤ ‖sLimInv‖ * ‖M.taylorGradRemainder (thetaHat M α β θ₀ k ω)‖ := hop
        _ ≤ ‖sLimInv‖ * ((M.d_Φ ^ 3 / (12 * Real.sqrt 3)) * ‖thetaHat M α β θ₀ k ω - M.θ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (M.norm_taylorGradRemainder_le _) (norm_nonneg _)
        _ ≤ ‖sLimInv‖ * ((M.d_Φ ^ 3 / (12 * Real.sqrt 3)) *
              (C_r * (Real.log (k : ℝ) / (k : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hθ_sq (by positivity)) (norm_nonneg _)
        _ = (‖sLimInv‖ * (M.d_Φ ^ 3 / (12 * Real.sqrt 3)) * C_r) *
              (Real.log (k : ℝ) / (k : ℝ)) := by ring
    have htri : ‖term k‖ ≤
        ‖(avgSInv M α β θ₀ (k + 1) ω - avgSInv M α β θ₀ k ω).toEuclideanLin
          (stochGradZ M α β θ₀ k ω)‖ +
        ‖(avgSInv M α β θ₀ k ω - sLimInv).toEuclideanLin
          (M.gradG (thetaHat M α β θ₀ k ω))‖ +
        ‖sLimInv.toEuclideanLin (M.taylorGradRemainder (thetaHat M α β θ₀ k ω))‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    dsimp only [term, K_term]
    linarith [htri, ht1, ht2, ht3]
  let C_init : ℝ := ‖term 0‖ + ‖term 1‖
  let C_Δ : ℝ := 4 * C_init + 3 * K_term + 1
  have hCΔ_pos : 0 < C_Δ := by
    have : 0 ≤ C_init := by dsimp only [C_init]; positivity
    dsimp only [C_Δ]
    positivity
  refine ⟨C_Δ, hCΔ_pos, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hhalf := half_le_log_of_two_le n hn
  have h1_le_log_sq : (1 : ℝ) ≤ 4 * (Real.log (n : ℝ)) ^ 2 := by nlinarith
  have hsplit : Finset.range (n + 1) = insert 0 (insert 1 (Finset.Icc 2 n)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hsum_le : ‖∑ k ∈ Finset.range (n + 1), term k‖ ≤ C_Δ * (Real.log (n : ℝ)) ^ 2 := by
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have htri : ‖term 0 + (term 1 + ∑ k ∈ Finset.Icc 2 n, term k)‖ ≤
        ‖term 0‖ + ‖term 1‖ + ‖∑ k ∈ Finset.Icc 2 n, term k‖ :=
      (norm_add_le _ _).trans
        ((add_le_add_right (norm_add_le _ _) _).trans_eq (add_assoc _ _ _).symm)
    have htail : ‖∑ k ∈ Finset.Icc 2 n, term k‖ ≤ 3 * K_term * (Real.log (n : ℝ)) ^ 2 := by
      calc ‖∑ k ∈ Finset.Icc 2 n, term k‖
          ≤ ∑ k ∈ Finset.Icc 2 n, ‖term k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 2 n, K_term * (Real.log (k : ℝ) / (k : ℝ)) :=
            Finset.sum_le_sum fun k hk ↦ hterm_k2 k (Finset.mem_Icc.mp hk).1
        _ = K_term * ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / (k : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ K_term * (3 * (Real.log (n : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_Icc_log_div_le_three_sq n hn) hK_nn
        _ = 3 * K_term * (Real.log (n : ℝ)) ^ 2 := by ring
    have hC0_nn : 0 ≤ C_init := by dsimp only [C_init]; positivity
    calc ‖term 0 + (term 1 + ∑ k ∈ Finset.Icc 2 n, term k)‖
        ≤ C_init + 3 * K_term * (Real.log (n : ℝ)) ^ 2 := by
          dsimp only [C_init]; linarith [htri, htail]
      _ ≤ C_init * (4 * (Real.log (n : ℝ)) ^ 2) + 3 * K_term * (Real.log (n : ℝ)) ^ 2 := by
          nlinarith
      _ ≤ C_Δ * (Real.log (n : ℝ)) ^ 2 := by
          dsimp only [C_Δ]
          nlinarith [sq_nonneg (Real.log (n : ℝ))]
  have hrem_eq : remainderDelta M α β θ₀ n ω =
      (((n : ℝ) + 1)⁻¹) • ∑ k ∈ Finset.range (n + 1), term k :=
    M.remainderDelta_def α β θ₀ n ω
  rw [hrem_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn1_pos)]
  have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ ((n : ℝ))⁻¹ :=
    inv_anti₀ hn_pos (by linarith)
  calc ((n : ℝ) + 1)⁻¹ * ‖∑ k ∈ Finset.range (n + 1), term k‖
      ≤ ((n : ℝ))⁻¹ * (C_Δ * (Real.log (n : ℝ)) ^ 2) :=
        mul_le_mul hinv_le hsum_le (norm_nonneg _) (inv_nonneg.mpr hn_pos.le)
    _ = C_Δ * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := by ring

/-- **Negligibility of $\sqrt{n + 1} \Delta_n$**
(`main.tex`, Appendix C, Equation (103),
`\label{hsna_th_clt_eq7}`):
for $\alpha \ge 0$, $\beta > 0$, and $\alpha + \beta = 1$,
$\lim_{n \to \infty} \sqrt{n + 1} \|\Delta_n\| = 0$ almost surely. -/
theorem ae_tendsto_sqrt_mul_remainderDelta_zero {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hab1 : α + β = 1) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂M.μ, Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1) * ‖remainderDelta M α β θ₀ n ω‖)
      atTop (𝓝 0) := by
  filter_upwards [M.ae_rate_remainderDelta_sharp hα hβ hab1 θ₀] with ω ⟨C, hC_pos, hΔ⟩
  have hlim : Tendsto (fun n : ℕ ↦ (C * Real.sqrt 2) *
      ((Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_log_sq_div_sqrt_atTop.const_mul (C * Real.sqrt 2)
  refine squeeze_zero' (eventually_atTop.mpr ⟨0, fun n _ ↦ by positivity⟩)
    (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩) hlim
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hn1_le : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n + 1 ≤ 2 * n))
  calc Real.sqrt ((n : ℝ) + 1) * ‖remainderDelta M α β θ₀ n ω‖
      ≤ (Real.sqrt 2 * Real.sqrt (n : ℝ)) * (C * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))) :=
        mul_le_mul hn1_le (hΔ n hn) (norm_nonneg _) (by positivity)
    _ = (C * Real.sqrt 2) * ((Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ)) := by
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        field_simp [hsqrt_pos.ne']
        nlinarith [hsq]

end LogisticRegressionModel

end Papers.arxiv_2512_01790

end
