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

public import Papers.arxiv_2512_01790.MartingaleQSL

/-!
# Quadratic Strong Law for HSNA (Section 3, Theorem 3.4 & Appendix D)

This module formalizes Theorem 3.4 (`\label{hsna_th_qsl}`) and Appendix D
(`\label{app_hsna_th_qsl}`)
of Bernard Bercu, Luis Fredes, and Eméric Gbaguidi, *"An hybrid stochastic Newton algorithm for
logistic regression"* (`arXiv:2512.01790v1`):

1. **Theorem 3.4 — parameter quadratic strong law (`hsna_th_qsl_param`, Equation (18),
   `\label{hsna_th_qsl_res1}`)**:
   under Assumptions 2.1 and 2.2, for $\alpha \ge 0$, $\beta > 0$ with $\alpha + \beta = 1$,
   $$\lim_{n\to\infty} \frac{1}{\log n}\sum_{k=1}^n (\widehat{\theta}_k - \theta)
   (\widehat{\theta}_k - \theta)^T = (\nabla^2 G(\theta))^{-1} \qquad \text{a.s.}$$
2. **Theorem 3.4 — excess-risk quadratic strong law (`hsna_th_qsl_risk`, Equation (19),
   `\label{hsna_th_qsl_res2}`)**:
   $$\lim_{n\to\infty} \frac{1}{\log n}\sum_{k=1}^n \big(G(\widehat{\theta}_k) - G(\theta)\big) =
   \frac{d}{2} \qquad \text{a.s.}$$
3. **Combined Theorem 3.4 (`hsna_th_qsl`)**.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2512_01790

namespace LogisticRegressionModel

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)

/-- **Theorem 3.4 — Quadratic strong law for the parameter sequence**
(`main.tex`, Section 3, Equation (18), `\label{hsna_th_qsl_res1}`):
under Assumptions 2.1 and 2.2, for $\alpha \ge 0$, $\beta > 0$ with $\alpha + \beta = 1$,
$$\lim_{n\to\infty} \frac{1}{\log n}\sum_{k=1}^n (\widehat{\theta}_k - \theta)
(\widehat{\theta}_k - \theta)^T = (\nabla^2 G(\theta))^{-1} \qquad \text{a.s.}$$ -/
theorem hsna_th_qsl_param {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hab1 : α + β = 1)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂M.μ, Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ •
      ∑ k ∈ Finset.Icc 1 n, outerSelf (thetaHat M α β θ₀ k ω - M.θ))
      atTop (𝓝 (M.hessianG M.θ)⁻¹) := by
  filter_upwards [M.ae_tendsto_inv_log_mul_sum_martingaleM_outer hα hβ hab1 θ₀,
    ae_exists_norm_martingaleM_le_sqrt_mul_log M hα hβ θ₀,
    M.ae_rate_remainderDelta_sharp hα hβ hab1 θ₀] with ω hM_qsl ⟨E, hE_pos, hM_bnd⟩
      ⟨C_Δ, hCΔ_pos, hΔ_bnd⟩
  suffices hpi : Tendsto (fun n : ℕ ↦ fun r s ↦
      ((Real.log (n : ℝ))⁻¹ •
        ∑ k ∈ Finset.Icc 1 n, outerSelf (thetaHat M α β θ₀ k ω - M.θ)) r s)
      atTop (𝓝 (fun r s ↦ (M.hessianG M.θ)⁻¹ r s)) from
    (continuous_matrix fun r s ↦
      (continuous_apply s).comp (continuous_apply r)).continuousAt.tendsto.comp hpi
  rw [tendsto_pi_nhds]
  intro r
  rw [tendsto_pi_nhds]
  intro s
  have hM_entry : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ *
      ∑ j ∈ Finset.range n,
        ((martingaleM M α β θ₀ (j + 1) ω).ofLp r *
         (martingaleM M α β θ₀ (j + 1) ω).ofLp s) / ((j : ℝ) + 1) ^ 2)
      atTop (𝓝 ((M.hessianG M.θ)⁻¹ r s)) := by
    have h1 := ((continuous_apply s : Continuous fun row : Fin d → ℝ ↦ row s).comp
      (continuous_apply r : Continuous fun A : Fin d → Fin d → ℝ ↦ A r)).continuousAt.tendsto.comp
      hM_qsl
    refine h1.congr fun n ↦ ?_
    change (Real.log (n : ℝ))⁻¹ *
        (∑ k ∈ Finset.Icc 1 n, ((k : ℝ) ^ 2)⁻¹ • outerSelf (martingaleM M α β θ₀ k ω)) r s =
      (Real.log (n : ℝ))⁻¹ * ∑ j ∈ Finset.range n,
        ((martingaleM M α β θ₀ (j + 1) ω).ofLp r *
         (martingaleM M α β θ₀ (j + 1) ω).ofLp s) / ((j : ℝ) + 1) ^ 2
    simp only [Matrix.sum_apply, Matrix.smul_apply, outerSelf_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_bij (s := Finset.Icc 1 n) (t := Finset.range n)
      (fun (k : ℕ) (_ : k ∈ Finset.Icc 1 n) ↦ k - 1)
      (fun k hk ↦ by
        obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
        exact Finset.mem_range.mpr (by omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp hk₁
        obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp hk₂
        omega)
      (fun j hj ↦ by
        have hjn := Finset.mem_range.mp hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun k hk ↦ ?_)
    obtain ⟨hk1_ge, hkn⟩ := Finset.mem_Icc.mp hk
    have hk1 : (k - 1 : ℕ) + 1 = k := by omega
    have hk1_real : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by exact_mod_cast hk1
    rw [hk1, hk1_real, div_eq_inv_mul]
  let rem : ℕ → ℝ := fun j ↦
    ((martingaleM M α β θ₀ (j + 1) ω).ofLp r * (remainderDelta M α β θ₀ j ω).ofLp s +
     (remainderDelta M α β θ₀ j ω).ofLp r * (martingaleM M α β θ₀ (j + 1) ω).ofLp s) /
      ((j : ℝ) + 1) +
    (remainderDelta M α β θ₀ j ω).ofLp r * (remainderDelta M α β θ₀ j ω).ofLp s
  have hrem_sum : Summable rem := by
    let C_rem : ℝ := 1600000 * E * C_Δ + 8000000 * C_Δ ^ 2
    refine Summable.of_norm_bounded_eventually
      (summable_one_div_add_one_mul_log_sq.mul_left C_rem)
      (Nat.cofinite_eq_atTop ▸ eventually_atTop.mpr ⟨2, fun j hj ↦ ?_⟩)
    rw [Real.norm_eq_abs]
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hj2_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
    have hj1_ge1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith
    have hlog_j_nn : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg hj_ge1
    have hlog_j1_ge_half : (1 / 2 : ℝ) ≤ Real.log ((j : ℝ) + 1) := by
      have h1 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
        rw [Real.log_inv] at h
        linarith
      have hj2 : (2 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr hj
      exact h1.trans (Real.log_le_log (by norm_num) (by linarith))
    have hlog_mono : Real.log (j : ℝ) ≤ Real.log ((j : ℝ) + 1) :=
      Real.log_le_log hj_pos (by linarith)
    have hMb := hM_bnd (j + 1) (by omega)
    have hΔb := hΔ_bnd j hj
    have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hMb
    have hcross_term :
        |((martingaleM M α β θ₀ (j + 1) ω).ofLp r * (remainderDelta M α β θ₀ j ω).ofLp s +
          (remainderDelta M α β θ₀ j ω).ofLp r * (martingaleM M α β θ₀ (j + 1) ω).ofLp s) /
          ((j : ℝ) + 1)| ≤
          (8000 * E * C_Δ) * (((j + 1 : ℕ) : ℝ) ^ (6 / 5 : ℝ))⁻¹ := by
      rw [abs_div, abs_of_pos hj1_pos, div_le_iff₀ hj1_pos]
      have h1 : |(martingaleM M α β θ₀ (j + 1) ω).ofLp r * (remainderDelta M α β θ₀ j ω).ofLp s +
          (remainderDelta M α β θ₀ j ω).ofLp r * (martingaleM M α β θ₀ (j + 1) ω).ofLp s| ≤
          2 * (‖martingaleM M α β θ₀ (j + 1) ω‖ * ‖remainderDelta M α β θ₀ j ω‖) := by
        calc _ ≤ |(martingaleM M α β θ₀ (j + 1) ω).ofLp r * (remainderDelta M α β θ₀ j ω).ofLp s| +
                |(remainderDelta M α β θ₀ j ω).ofLp r * (martingaleM M α β θ₀ (j + 1) ω).ofLp s| :=
              abs_add_le _ _
          _ = |(martingaleM M α β θ₀ (j + 1) ω).ofLp r| * |(remainderDelta M α β θ₀ j ω).ofLp s| +
                |(remainderDelta M α β θ₀ j ω).ofLp r| *
                  |(martingaleM M α β θ₀ (j + 1) ω).ofLp s| :=
              by rw [abs_mul, abs_mul]
          _ ≤ ‖martingaleM M α β θ₀ (j + 1) ω‖ * ‖remainderDelta M α β θ₀ j ω‖ +
                ‖remainderDelta M α β θ₀ j ω‖ * ‖martingaleM M α β θ₀ (j + 1) ω‖ := by
              rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
              exact add_le_add
                (mul_le_mul (PiLp.norm_apply_le _ r) (PiLp.norm_apply_le _ s)
                  (norm_nonneg _) (norm_nonneg _))
                (mul_le_mul (PiLp.norm_apply_le _ r) (PiLp.norm_apply_le _ s)
                  (norm_nonneg _) (norm_nonneg _))
          _ = 2 * (‖martingaleM M α β θ₀ (j + 1) ω‖ * ‖remainderDelta M α β θ₀ j ω‖) := by ring
      have hsqrt_le : Real.sqrt (((j : ℝ) + 1) * Real.log ((j : ℝ) + 1)) ≤
          2 * (Real.sqrt ((j : ℝ) + 1) * Real.log ((j : ℝ) + 1)) := by
        rw [Real.sqrt_mul hj1_pos.le]
        calc Real.sqrt ((j : ℝ) + 1) * Real.sqrt (Real.log ((j : ℝ) + 1))
            ≤ Real.sqrt ((j : ℝ) + 1) * (2 * Real.log ((j : ℝ) + 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
              calc Real.sqrt (Real.log ((j : ℝ) + 1))
                  ≤ Real.sqrt ((2 * Real.log ((j : ℝ) + 1)) ^ 2) :=
                    Real.sqrt_le_sqrt (by nlinarith)
                _ = 2 * Real.log ((j : ℝ) + 1) := Real.sqrt_sq (by linarith)
          _ = 2 * (Real.sqrt ((j : ℝ) + 1) * Real.log ((j : ℝ) + 1)) := by ring
      have hprod_le : ‖martingaleM M α β θ₀ (j + 1) ω‖ * ‖remainderDelta M α β θ₀ j ω‖ ≤
          (2 * E * Real.sqrt ((j : ℝ) + 1) * Real.log ((j : ℝ) + 1)) *
            (C_Δ * ((Real.log ((j : ℝ) + 1)) ^ 2 / (j : ℝ))) :=
        mul_le_mul
          (hMb.trans (by nlinarith [hE_pos.le]))
          (hΔb.trans (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ hlog_j_nn hlog_mono 2) hj_pos.le)
            hCΔ_pos.le))
          (norm_nonneg _) (by positivity)
      have hcube := log_cube_le_thousand_rpow hj1_ge1
      have hrpow_id : (((j + 1 : ℕ) : ℝ) ^ (6 / 5 : ℝ))⁻¹ * ((j : ℝ) + 1) =
          ((j : ℝ) + 1) ^ (-(1 / 5 : ℝ)) := by
        calc (((j + 1 : ℕ) : ℝ) ^ (6 / 5 : ℝ))⁻¹ * ((j : ℝ) + 1)
            = ((j : ℝ) + 1) ^ (-(6 / 5 : ℝ)) * ((j : ℝ) + 1) ^ (1 : ℝ) := by
              rw [hcast, ← Real.rpow_neg hj1_pos.le, Real.rpow_one]
          _ = ((j : ℝ) + 1) ^ (-(6 / 5 : ℝ) + 1) := (Real.rpow_add hj1_pos _ _).symm
          _ = ((j : ℝ) + 1) ^ (-(1 / 5 : ℝ)) := by congr 1; norm_num
      rw [mul_assoc (8000 * E * C_Δ), hrpow_id]
      have hrpow_prod : ((j : ℝ) + 1) ^ (3 / 10 : ℝ) * Real.sqrt ((j : ℝ) + 1) =
          ((j : ℝ) + 1) ^ (4 / 5 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hj1_pos]
        congr 1; norm_num
      have hrpow_j : ((j : ℝ) + 1) ^ (4 / 5 : ℝ) ≤
          2 * ((j : ℝ) * ((j : ℝ) + 1) ^ (-(1 / 5 : ℝ))) := by
        have hstep : ((j : ℝ) + 1) ^ (4 / 5 : ℝ) =
            ((j : ℝ) + 1) * ((j : ℝ) + 1) ^ (-(1 / 5 : ℝ)) := by
          calc ((j : ℝ) + 1) ^ (4 / 5 : ℝ)
              = ((j : ℝ) + 1) ^ ((1 : ℝ) + -(1 / 5 : ℝ)) := by congr 1; norm_num
            _ = ((j : ℝ) + 1) ^ (1 : ℝ) * ((j : ℝ) + 1) ^ (-(1 / 5 : ℝ)) :=
                Real.rpow_add hj1_pos _ _
            _ = ((j : ℝ) + 1) * ((j : ℝ) + 1) ^ (-(1 / 5 : ℝ)) := by rw [Real.rpow_one]
        rw [hstep]
        have hj1_le_2j : (j : ℝ) + 1 ≤ 2 * (j : ℝ) := by linarith
        have hrpow_pos : 0 < ((j : ℝ) + 1) ^ (-(1 / 5 : ℝ)) := Real.rpow_pos_of_pos hj1_pos _
        calc ((j : ℝ) + 1) * ((j : ℝ) + 1) ^ (-(1 / 5 : ℝ))
            ≤ (2 * (j : ℝ)) * ((j : ℝ) + 1) ^ (-(1 / 5 : ℝ)) :=
              mul_le_mul_of_nonneg_right hj1_le_2j hrpow_pos.le
          _ = 2 * ((j : ℝ) * ((j : ℝ) + 1) ^ (-(1 / 5 : ℝ))) := by ring
      calc _ ≤ 2 * ((2 * E * Real.sqrt ((j : ℝ) + 1) * Real.log ((j : ℝ) + 1)) *
                (C_Δ * ((Real.log ((j : ℝ) + 1)) ^ 2 / (j : ℝ)))) :=
              h1.trans (mul_le_mul_of_nonneg_left hprod_le zero_le_two)
        _ = 4 * E * C_Δ * (Real.log ((j : ℝ) + 1) ^ 3 * Real.sqrt ((j : ℝ) + 1)) / (j : ℝ) := by
              ring
        _ ≤ 4 * E * C_Δ * ((1000 * ((j : ℝ) + 1) ^ (3 / 10 : ℝ)) * Real.sqrt ((j : ℝ) + 1)) /
              (j : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ hj_pos.le
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hcube (Real.sqrt_nonneg _)) (by positivity)
        _ = 4000 * E * C_Δ * (((j : ℝ) + 1) ^ (4 / 5 : ℝ) / (j : ℝ)) := by
              rw [mul_assoc 1000, hrpow_prod]; ring
        _ ≤ 4000 * E * C_Δ *
              ((2 * ((j : ℝ) * ((j : ℝ) + 1) ^ (-(1 / 5 : ℝ)))) / (j : ℝ)) := by
              refine mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hrpow_j hj_pos.le) (by positivity)
        _ = (8000 * E * C_Δ) * ((j : ℝ) + 1) ^ (-(1 / 5 : ℝ)) := by
              field_simp [hj_pos.ne']
              ring
    have hquad_term :
        |(remainderDelta M α β θ₀ j ω).ofLp r * (remainderDelta M α β θ₀ j ω).ofLp s| ≤
          (10000 * C_Δ ^ 2) * ((j : ℝ) ^ (8 / 5 : ℝ))⁻¹ := by
      rw [abs_mul]
      have hsq : |(remainderDelta M α β θ₀ j ω).ofLp r| *
          |(remainderDelta M α β θ₀ j ω).ofLp s| ≤ ‖remainderDelta M α β θ₀ j ω‖ ^ 2 := by
        rw [sq, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
        exact mul_le_mul (PiLp.norm_apply_le _ r) (PiLp.norm_apply_le _ s)
          (norm_nonneg _) (norm_nonneg _)
      have h4 := log_four_le_ten_thousand_rpow hj_ge1
      have hrpow_id : (j : ℝ) ^ (2 / 5 : ℝ) / (j : ℝ) ^ 2 = ((j : ℝ) ^ (8 / 5 : ℝ))⁻¹ := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast (j : ℝ) 2, ← Real.rpow_neg hj_pos.le,
          ← Real.rpow_add hj_pos, ← Real.rpow_neg hj_pos.le]
        congr 1; norm_num
      calc |(remainderDelta M α β θ₀ j ω).ofLp r| * |(remainderDelta M α β θ₀ j ω).ofLp s|
          ≤ ‖remainderDelta M α β θ₀ j ω‖ ^ 2 := hsq
        _ ≤ (C_Δ * ((Real.log (j : ℝ)) ^ 2 / (j : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hΔb 2
        _ = C_Δ ^ 2 * ((Real.log (j : ℝ)) ^ 4 / (j : ℝ) ^ 2) := by ring
        _ ≤ C_Δ ^ 2 * ((10000 * (j : ℝ) ^ (2 / 5 : ℝ)) / (j : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right h4 (sq_nonneg _)) (sq_nonneg _)
        _ = (10000 * C_Δ ^ 2) * ((j : ℝ) ^ (2 / 5 : ℝ) / (j : ℝ) ^ 2) := by ring
        _ = (10000 * C_Δ ^ 2) * ((j : ℝ) ^ (8 / 5 : ℝ))⁻¹ := by rw [hrpow_id]
    have hlog_j2_pos : 0 < Real.log ((j : ℝ) + 2) := Real.log_pos (by linarith)
    have hden_pos : 0 < ((j : ℝ) + 1) * (Real.log ((j : ℝ) + 2)) ^ 2 := by positivity
    have hlog_j2_sq : (Real.log ((j : ℝ) + 2)) ^ 2 ≤ 200 * ((j : ℝ) + 1) ^ (1 / 5 : ℝ) := by
      have h10 := log_le_ten_rpow_one_tenth hj2_pos
      have hpow2 : (Real.log ((j : ℝ) + 2)) ^ 2 ≤ (10 * ((j : ℝ) + 2) ^ (1 / 10 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlog_j2_pos.le h10 2
      have hrpow_sq : (((j : ℝ) + 2) ^ (1 / 10 : ℝ)) ^ 2 = ((j : ℝ) + 2) ^ (1 / 5 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hj2_pos.le]
        norm_num
      have h2_le : ((j : ℝ) + 2) ^ (1 / 5 : ℝ) ≤ 2 * ((j : ℝ) + 1) ^ (1 / 5 : ℝ) := by
        have hle : ((j : ℝ) + 2) ^ (1 / 5 : ℝ) ≤ (2 * ((j : ℝ) + 1)) ^ (1 / 5 : ℝ) :=
          Real.rpow_le_rpow hj2_pos.le (by linarith) (by norm_num)
        rw [Real.mul_rpow zero_le_two hj1_pos.le] at hle
        have h2_15 : (2 : ℝ) ^ (1 / 5 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (1 / 5 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        nlinarith [Real.rpow_nonneg hj1_pos.le (1 / 5 : ℝ)]
      calc (Real.log ((j : ℝ) + 2)) ^ 2
          ≤ (10 * ((j : ℝ) + 2) ^ (1 / 10 : ℝ)) ^ 2 := hpow2
        _ = 100 * (((j : ℝ) + 2) ^ (1 / 10 : ℝ)) ^ 2 := by ring
        _ = 100 * ((j : ℝ) + 2) ^ (1 / 5 : ℝ) := by rw [hrpow_sq]
        _ ≤ 100 * (2 * ((j : ℝ) + 1) ^ (1 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_left h2_le (by norm_num)
        _ = 200 * ((j : ℝ) + 1) ^ (1 / 5 : ℝ) := by ring
    have hcomp1 : (((j + 1 : ℕ) : ℝ) ^ (6 / 5 : ℝ))⁻¹ ≤
        200 * (((j : ℝ) + 1) * (Real.log ((j : ℝ) + 2)) ^ 2)⁻¹ := by
      rw [hcast, ← div_eq_mul_inv, inv_le_comm₀ (Real.rpow_pos_of_pos hj1_pos _) (by positivity),
        inv_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 200)]
      have hrpow_65 : ((j : ℝ) + 1) ^ (6 / 5 : ℝ) =
          ((j : ℝ) + 1) * ((j : ℝ) + 1) ^ (1 / 5 : ℝ) := by
        calc ((j : ℝ) + 1) ^ (6 / 5 : ℝ)
            = ((j : ℝ) + 1) ^ ((1 : ℝ) + 1 / 5) := by congr 1; norm_num
          _ = ((j : ℝ) + 1) ^ (1 : ℝ) * ((j : ℝ) + 1) ^ (1 / 5 : ℝ) :=
              Real.rpow_add hj1_pos _ _
          _ = ((j : ℝ) + 1) * ((j : ℝ) + 1) ^ (1 / 5 : ℝ) := by rw [Real.rpow_one]
      rw [hrpow_65]
      calc ((j : ℝ) + 1) * (Real.log ((j : ℝ) + 2)) ^ 2
          ≤ ((j : ℝ) + 1) * (200 * ((j : ℝ) + 1) ^ (1 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_j2_sq hj1_pos.le
        _ = ((j : ℝ) + 1) * ((j : ℝ) + 1) ^ (1 / 5 : ℝ) * 200 := by ring
    have hcomp2 : ((j : ℝ) ^ (8 / 5 : ℝ))⁻¹ ≤
        800 * (((j : ℝ) + 1) * (Real.log ((j : ℝ) + 2)) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, inv_le_comm₀ (Real.rpow_pos_of_pos hj_pos _) (by positivity),
        inv_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 800)]
      have hj1_le_2j : (j : ℝ) + 1 ≤ 2 * (j : ℝ) := by linarith
      have hj1_15 : ((j : ℝ) + 1) ^ (1 / 5 : ℝ) ≤ 2 * (j : ℝ) ^ (1 / 5 : ℝ) := by
        have hle : ((j : ℝ) + 1) ^ (1 / 5 : ℝ) ≤ (2 * (j : ℝ)) ^ (1 / 5 : ℝ) :=
          Real.rpow_le_rpow hj1_pos.le hj1_le_2j (by norm_num)
        rw [Real.mul_rpow zero_le_two hj_pos.le] at hle
        have h2_15 : (2 : ℝ) ^ (1 / 5 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (1 / 5 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        nlinarith [Real.rpow_nonneg hj_pos.le (1 / 5 : ℝ)]
      have hj_pow : (j : ℝ) * (j : ℝ) ^ (1 / 5 : ℝ) ≤ (j : ℝ) ^ (8 / 5 : ℝ) := by
        calc (j : ℝ) * (j : ℝ) ^ (1 / 5 : ℝ)
            = (j : ℝ) ^ (1 : ℝ) * (j : ℝ) ^ (1 / 5 : ℝ) := by rw [Real.rpow_one]
          _ = (j : ℝ) ^ ((1 : ℝ) + 1 / 5) := (Real.rpow_add hj_pos _ _).symm
          _ ≤ (j : ℝ) ^ (8 / 5 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hj_ge1 (by norm_num)
      calc ((j : ℝ) + 1) * (Real.log ((j : ℝ) + 2)) ^ 2
          ≤ (2 * (j : ℝ)) * (200 * (2 * (j : ℝ) ^ (1 / 5 : ℝ))) :=
            mul_le_mul hj1_le_2j (hlog_j2_sq.trans (by linarith)) (sq_nonneg _) (by positivity)
        _ = 800 * ((j : ℝ) * (j : ℝ) ^ (1 / 5 : ℝ)) := by ring
        _ ≤ (j : ℝ) ^ (8 / 5 : ℝ) * 800 := by
            nlinarith [hj_pow]
    dsimp only [rem, C_rem]
    calc |((martingaleM M α β θ₀ (j + 1) ω).ofLp r * (remainderDelta M α β θ₀ j ω).ofLp s +
            (remainderDelta M α β θ₀ j ω).ofLp r * (martingaleM M α β θ₀ (j + 1) ω).ofLp s) /
            ((j : ℝ) + 1) +
          (remainderDelta M α β θ₀ j ω).ofLp r * (remainderDelta M α β θ₀ j ω).ofLp s|
        ≤ |((martingaleM M α β θ₀ (j + 1) ω).ofLp r * (remainderDelta M α β θ₀ j ω).ofLp s +
            (remainderDelta M α β θ₀ j ω).ofLp r * (martingaleM M α β θ₀ (j + 1) ω).ofLp s) /
            ((j : ℝ) + 1)| +
          |(remainderDelta M α β θ₀ j ω).ofLp r * (remainderDelta M α β θ₀ j ω).ofLp s| :=
          abs_add_le _ _
      _ ≤ (8000 * E * C_Δ) * (((j + 1 : ℕ) : ℝ) ^ (6 / 5 : ℝ))⁻¹ +
            (10000 * C_Δ ^ 2) * ((j : ℝ) ^ (8 / 5 : ℝ))⁻¹ :=
          add_le_add hcross_term hquad_term
      _ ≤ (8000 * E * C_Δ) *
            (200 * (((j : ℝ) + 1) * (Real.log ((j : ℝ) + 2)) ^ 2)⁻¹) +
          (10000 * C_Δ ^ 2) *
            (800 * (((j : ℝ) + 1) * (Real.log ((j : ℝ) + 2)) ^ 2)⁻¹) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hcomp1 (by positivity))
            (mul_le_mul_of_nonneg_left hcomp2 (by positivity))
      _ = (1600000 * E * C_Δ + 8000000 * C_Δ ^ 2) *
            (((j : ℝ) + 1) * (Real.log ((j : ℝ) + 2)) ^ 2)⁻¹ := by ring
  have hrem_lim : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, rem j)
      atTop (𝓝 0) := by
    have hlog_inv : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [zero_mul] using hlog_inv.mul (HasSum.tendsto_sum_nat hrem_sum.hasSum)
  have hcomb := hM_entry.add hrem_lim
  rw [add_zero] at hcomb
  refine hcomb.congr fun n ↦ ?_
  simp only [Matrix.smul_apply, Matrix.sum_apply, outerSelf_apply, smul_eq_mul, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  symm
  refine Finset.sum_bij (s := Finset.Icc 1 n) (t := Finset.range n)
    (fun (k : ℕ) (_ : k ∈ Finset.Icc 1 n) ↦ k - 1)
    (fun k hk ↦ by
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
      exact Finset.mem_range.mpr (by omega))
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp hk₁
      obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp hk₂
      omega)
    (fun j hj ↦ by
      have hjn := Finset.mem_range.mp hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun k hk ↦ ?_)
  obtain ⟨hk1_ge, hkn⟩ := Finset.mem_Icc.mp hk
  have hk1 : (k - 1 : ℕ) + 1 = k := by omega
  have hk1_real : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by exact_mod_cast hk1
  rw [hk1]
  have hdecomp := M.thetaHat_sub_eq_martingale_sub_delta hab1 θ₀ (k - 1) ω
  rw [hk1, hk1_real] at hdecomp
  have hr_eq : (thetaHat M α β θ₀ k ω - M.θ).ofLp r =
      -((k : ℝ))⁻¹ * (martingaleM M α β θ₀ k ω).ofLp r -
        (remainderDelta M α β θ₀ (k - 1) ω).ofLp r := by
    rw [hdecomp]
    simp
  have hs_eq : (thetaHat M α β θ₀ k ω - M.θ).ofLp s =
      -((k : ℝ))⁻¹ * (martingaleM M α β θ₀ k ω).ofLp s -
        (remainderDelta M α β θ₀ (k - 1) ω).ofLp s := by
    rw [hdecomp]
    simp
  dsimp only [rem]
  rw [hk1_real, hk1, hr_eq, hs_eq]
  ring

/-- **Theorem 3.4 — Quadratic strong law for the excess risk**
(`main.tex`, Section 3, Equation (19), `\label{hsna_th_qsl_res2}`):
under Assumptions 2.1 and 2.2, for $\alpha \ge 0$, $\beta > 0$ with $\alpha + \beta = 1$,
$$\lim_{n\to\infty} \frac{1}{\log n}\sum_{k=1}^n \big(G(\widehat{\theta}_k) - G(\theta)\big) =
\frac{d}{2} \qquad \text{a.s.}$$ -/
theorem hsna_th_qsl_risk {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hab1 : α + β = 1)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂M.μ, Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ *
      ∑ k ∈ Finset.Icc 1 n, (M.riskG (thetaHat M α β θ₀ k ω) - M.riskG M.θ))
      atTop (𝓝 ((d : ℝ) / 2)) := by
  filter_upwards [M.hsna_th_qsl_param hα hβ hab1 θ₀,
    M.hsna_th_rates_unit_sum hα hβ hab1 θ₀] with ω hqsl_param ⟨C, hC_pos, hrb⟩
  let qTerm : ℕ → ℝ := fun k ↦
    (1 / 2 : ℝ) * ⟪thetaHat M α β θ₀ k ω - M.θ,
      (M.hessianG M.θ).toEuclideanLin (thetaHat M α β θ₀ k ω - M.θ)⟫
  let rTerm : ℕ → ℝ := fun k ↦
    (M.riskG (thetaHat M α β θ₀ k ω) - M.riskG M.θ) - qTerm k
  have hq_lim : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ * ∑ k ∈ Finset.Icc 1 n, qTerm k)
      atTop (𝓝 ((d : ℝ) / 2)) := by
    have hsum_lim : Tendsto (fun n : ℕ ↦
        (1 / 2 : ℝ) * ∑ r : Fin d, ∑ s : Fin d, M.hessianG M.θ r s *
          (((Real.log (n : ℝ))⁻¹ •
            ∑ k ∈ Finset.Icc 1 n, outerSelf (thetaHat M α β θ₀ k ω - M.θ)) r s))
        atTop (𝓝 ((1 / 2 : ℝ) * ∑ r : Fin d, ∑ s : Fin d,
          M.hessianG M.θ r s * ((M.hessianG M.θ)⁻¹ r s))) := by
      refine tendsto_const_nhds.mul (tendsto_finset_sum_real Finset.univ fun r _ ↦
        tendsto_finset_sum_real Finset.univ fun s _ ↦ tendsto_const_nhds.mul ?_)
      exact ((continuous_apply s : Continuous fun row : Fin d → ℝ ↦ row s).comp
        (continuous_apply r : Continuous fun A : Fin d → Fin d → ℝ ↦ A r)).continuousAt.tendsto.comp
        hqsl_param
    have htarget : (1 / 2 : ℝ) * ∑ r : Fin d, ∑ s : Fin d,
        M.hessianG M.θ r s * ((M.hessianG M.θ)⁻¹ r s) = (d : ℝ) / 2 := by
      have hH_symm : (M.hessianG M.θ)ᵀ = M.hessianG M.θ := by
        simpa using M.hessianG_θ_posDef.1.eq
      have hSInv_symm : ((M.hessianG M.θ)⁻¹)ᵀ = (M.hessianG M.θ)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, hH_symm]
      have hid : M.hessianG M.θ * (M.hessianG M.θ)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv (M.hessianG M.θ) (Ne.isUnit M.hessianG_θ_posDef.det_pos.ne')
      have hdiag : ∀ r : Fin d,
          ∑ s : Fin d, M.hessianG M.θ r s * ((M.hessianG M.θ)⁻¹ r s) = 1 := fun r ↦ by
        have h1 : (M.hessianG M.θ * (M.hessianG M.θ)⁻¹) r r = 1 := by simp [hid]
        simp only [Matrix.mul_apply] at h1
        convert h1 using 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hs : (M.hessianG M.θ)⁻¹ r s = (M.hessianG M.θ)⁻¹ s r := by
          simpa using congrFun (congrFun hSInv_symm s) r
        rw [hs]
      simp only [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    rw [htarget] at hsum_lim
    refine hsum_lim.congr fun n ↦ ?_
    calc (1 / 2 : ℝ) * ∑ r : Fin d, ∑ s : Fin d, M.hessianG M.θ r s *
          (((Real.log (n : ℝ))⁻¹ •
            ∑ k ∈ Finset.Icc 1 n, outerSelf (thetaHat M α β θ₀ k ω - M.θ)) r s)
        = ∑ r : Fin d, ∑ s : Fin d, ∑ k ∈ Finset.Icc 1 n,
            (1 / 2 : ℝ) * (Real.log (n : ℝ))⁻¹ * M.hessianG M.θ r s *
              ((thetaHat M α β θ₀ k ω - M.θ).ofLp r *
                (thetaHat M α β θ₀ k ω - M.θ).ofLp s) := by
          simp only [Matrix.smul_apply, Matrix.sum_apply, outerSelf_apply, smul_eq_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
            Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ r : Fin d, ∑ k ∈ Finset.Icc 1 n, ∑ s : Fin d,
            (1 / 2 : ℝ) * (Real.log (n : ℝ))⁻¹ * M.hessianG M.θ r s *
              ((thetaHat M α β θ₀ k ω - M.θ).ofLp r *
                (thetaHat M α β θ₀ k ω - M.θ).ofLp s) := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
      _ = ∑ k ∈ Finset.Icc 1 n, ∑ r : Fin d, ∑ s : Fin d,
            (1 / 2 : ℝ) * (Real.log (n : ℝ))⁻¹ * M.hessianG M.θ r s *
              ((thetaHat M α β θ₀ k ω - M.θ).ofLp r *
                (thetaHat M α β θ₀ k ω - M.θ).ofLp s) := Finset.sum_comm
      _ = (Real.log (n : ℝ))⁻¹ * ∑ k ∈ Finset.Icc 1 n, qTerm k := by
          simp only [qTerm, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial,
            Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦
            Finset.sum_congr rfl fun s _ ↦ by ring
  have hr_sum : Summable rTerm := by
    refine Summable.of_norm_bounded_eventually
      (summable_one_div_add_one_mul_log_sq.mul_left
        ((M.d_Φ ^ 3 / (36 * Real.sqrt 3)) * (320000 * C ^ (3 / 2 : ℝ))))
      (Nat.cofinite_eq_atTop ▸ eventually_atTop.mpr ⟨2, fun k hk ↦ ?_⟩)
    rw [Real.norm_eq_abs]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    have hdiv_nn : 0 ≤ Real.log (k : ℝ) / (k : ℝ) := div_nonneg hlog_pos.le hk_pos.le
    have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) := by
      have h1 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
        rw [Real.log_inv] at h
        linarith
      exact h1.trans (Real.log_le_log (by norm_num) hk_ge2)
    have hlog4_sqrt : (Real.log (k : ℝ)) ^ 4 ≤ 10000 * Real.sqrt (k : ℝ) := by
      have h10 := log_le_ten_rpow_one_tenth hk_pos
      have hpow4 : (Real.log (k : ℝ)) ^ 4 ≤ (10 * (k : ℝ) ^ (1 / 10 : ℝ)) ^ 4 :=
        pow_le_pow_left₀ hlog_pos.le h10 4
      have hrpow_le : ((k : ℝ) ^ (1 / 10 : ℝ)) ^ 4 ≤ Real.sqrt (k : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le, Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
      calc (Real.log (k : ℝ)) ^ 4
          ≤ (10 * (k : ℝ) ^ (1 / 10 : ℝ)) ^ 4 := hpow4
        _ = 10000 * ((k : ℝ) ^ (1 / 10 : ℝ)) ^ 4 := by ring
        _ ≤ 10000 * Real.sqrt (k : ℝ) :=
            mul_le_mul_of_nonneg_left hrpow_le (by norm_num)
    have hlog_k2_le : Real.log ((k : ℝ) + 2) ≤ 2 * Real.log (k : ℝ) := by
      have h1 : Real.log ((k : ℝ) + 2) ≤ Real.log (2 * (k : ℝ)) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul two_ne_zero hk_pos.ne'] at h1
      have h2 : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hk_ge2
      linarith
    have hlog_k2_pos : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith)
    have hden_pos : 0 < ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2)) ^ 2 := by positivity
    have hden_le : ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2)) ^ 2 ≤
        8 * (k : ℝ) * (Real.log (k : ℝ)) ^ 2 := by
      have hsq : (Real.log ((k : ℝ) + 2)) ^ 2 ≤ (2 * Real.log (k : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlog_k2_pos.le hlog_k2_le 2
      nlinarith [sq_nonneg (Real.log (k : ℝ))]
    have hnorm_cube : ‖thetaHat M α β θ₀ k ω - M.θ‖ ^ 3 ≤
        320000 * C ^ (3 / 2 : ℝ) * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2)) ^ 2)⁻¹ := by
      have hrpow_eq : (‖thetaHat M α β θ₀ k ω - M.θ‖ ^ 2) ^ (3 / 2 : ℝ) =
          ‖thetaHat M α β θ₀ k ω - M.θ‖ ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        norm_num
      rw [← hrpow_eq]
      calc (‖thetaHat M α β θ₀ k ω - M.θ‖ ^ 2) ^ (3 / 2 : ℝ)
          ≤ (C * (Real.log (k : ℝ) / (k : ℝ))) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (sq_nonneg _) (hrb k hk).1 (by norm_num)
        _ = C ^ (3 / 2 : ℝ) * ((Real.log (k : ℝ)) ^ (3 / 2 : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ)) := by
            rw [Real.mul_rpow hC_pos.le hdiv_nn, Real.div_rpow hlog_pos.le hk_pos.le]
        _ ≤ C ^ (3 / 2 : ℝ) *
              (320000 * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2)) ^ 2)⁻¹) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hC_pos.le _)
            have hden_k : (k : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ) * Real.sqrt (k : ℝ) := by
              rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk_pos,
                Real.rpow_one, ← Real.sqrt_eq_rpow]
            rw [hden_k, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hden_pos]
            have hlog32_le : (Real.log (k : ℝ)) ^ (3 / 2 : ℝ) ≤ 4 * (Real.log (k : ℝ)) ^ 2 := by
              have h1 : (Real.log (k : ℝ)) ^ (3 / 2 : ℝ) ≤
                  (2 * Real.log (k : ℝ)) ^ (3 / 2 : ℝ) :=
                Real.rpow_le_rpow hlog_pos.le (by linarith) (by norm_num)
              have h2 : (2 * Real.log (k : ℝ)) ^ (3 / 2 : ℝ) ≤ (2 * Real.log (k : ℝ)) ^ 2 := by
                rw [← Real.rpow_natCast]
                exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
              linarith [show (2 * Real.log (k : ℝ)) ^ 2 = 4 * (Real.log (k : ℝ)) ^ 2 by ring]
            calc (Real.log (k : ℝ)) ^ (3 / 2 : ℝ) *
                  (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2)) ^ 2)
                ≤ (4 * (Real.log (k : ℝ)) ^ 2) * (8 * (k : ℝ) * (Real.log (k : ℝ)) ^ 2) :=
                  mul_le_mul hlog32_le hden_le hden_pos.le (by positivity)
              _ = 32 * (k : ℝ) * (Real.log (k : ℝ)) ^ 4 := by ring
              _ ≤ 32 * (k : ℝ) * (10000 * Real.sqrt (k : ℝ)) :=
                  mul_le_mul_of_nonneg_left hlog4_sqrt (by positivity)
              _ = 320000 * ((k : ℝ) * Real.sqrt (k : ℝ)) := by ring
        _ = 320000 * C ^ (3 / 2 : ℝ) *
              (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2)) ^ 2)⁻¹ := by ring
    have hd_nn : 0 ≤ M.d_Φ := M.d_Φ_pos.le
    calc |rTerm k|
        ≤ (M.d_Φ ^ 3 / (36 * Real.sqrt 3)) * ‖thetaHat M α β θ₀ k ω - M.θ‖ ^ 3 :=
          M.abs_riskG_sub_quadratic_le _
      _ ≤ (M.d_Φ ^ 3 / (36 * Real.sqrt 3)) *
            (320000 * C ^ (3 / 2 : ℝ) * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2)) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hnorm_cube (by positivity)
      _ = ((M.d_Φ ^ 3 / (36 * Real.sqrt 3)) * (320000 * C ^ (3 / 2 : ℝ))) *
            (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2)) ^ 2)⁻¹ := by ring
  have hr_lim : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ * ∑ k ∈ Finset.Icc 1 n, rTerm k)
      atTop (𝓝 0) := by
    have hlog_inv : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hpartial : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, rTerm k) atTop
        (𝓝 (∑' k : ℕ, rTerm k - rTerm 0)) := by
      have h1 :=
        ((tendsto_add_atTop_iff_nat 1).mpr (HasSum.tendsto_sum_nat hr_sum.hasSum)).sub_const
          (rTerm 0)
      refine h1.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      dsimp only
      rw [hrange, Finset.sum_insert (by simp)]
      ring
    simpa only [zero_mul] using hlog_inv.mul hpartial
  have hcomb := hq_lim.add hr_lim
  rw [add_zero] at hcomb
  refine hcomb.congr fun n ↦ ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [qTerm, rTerm]; ring

/-- **Theorem 3.4 (`\label{hsna_th_qsl}`, Equations (18)–(19)): combined quadratic strong law
for HSNA**: under Assumptions 2.1 and 2.2, for $\alpha \ge 0$, $\beta > 0$ with
$\alpha + \beta = 1$, almost surely
$$\lim_{n\to\infty} \frac{1}{\log n}\sum_{k=1}^n (\widehat{\theta}_k - \theta)
(\widehat{\theta}_k - \theta)^T = (\nabla^2 G(\theta))^{-1} \quad\text{and}\quad
\lim_{n\to\infty} \frac{1}{\log n}\sum_{k=1}^n \big(G(\widehat{\theta}_k) - G(\theta)\big) =
\frac{d}{2}.$$ -/
theorem hsna_th_qsl {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hab1 : α + β = 1)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂M.μ,
      Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ •
        ∑ k ∈ Finset.Icc 1 n, outerSelf (thetaHat M α β θ₀ k ω - M.θ))
        atTop (𝓝 (M.hessianG M.θ)⁻¹) ∧
      Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ *
        ∑ k ∈ Finset.Icc 1 n, (M.riskG (thetaHat M α β θ₀ k ω) - M.riskG M.θ))
        atTop (𝓝 ((d : ℝ) / 2)) := by
  filter_upwards [M.hsna_th_qsl_param hα hβ hab1 θ₀, M.hsna_th_qsl_risk hα hβ hab1 θ₀]
    with ω h1 h2
  exact ⟨h1, h2⟩

end LogisticRegressionModel

end Papers.arxiv_2512_01790

end
