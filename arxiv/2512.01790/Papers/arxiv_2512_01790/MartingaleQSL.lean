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

public import Papers.arxiv_2512_01790.MartingaleQSLPrep

/-!
# Quadratic Strong Law for the Innovation Martingale $M_n$ (Appendix D, Equation (109))

This module formalizes Appendix D, Equation (109) (`\label{hsna_th_qsl_eq5}`) of Bernard Bercu,
Luis Fredes, and Eméric Gbaguidi, *"An hybrid stochastic Newton algorithm for logistic
regression"* (`arXiv:2512.01790v1`):

- **`ae_tendsto_inv_log_mul_sum_martingaleM_outer`**: when $\alpha \ge 0$, $\beta > 0$, and
  $\alpha + \beta = 1$,
  $$\lim_{n\to\infty} \frac{1}{\log n} \sum_{k=1}^n \frac{1}{k^2} M_k M_k^T =
  (\nabla^2 G(\theta))^{-1} \qquad \text{a.s.}$$
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2512_01790

namespace LogisticRegressionModel

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)

/-- **Quadratic strong law for the innovation martingale $M_n$**
(`main.tex`, Appendix D, Equation (109), `\label{hsna_th_qsl_eq5}`):
when $\alpha \ge 0$, $\beta > 0$, and $\alpha + \beta = 1$,
$$\lim_{n\to\infty} \frac{1}{\log n} \sum_{k=1}^n \frac{1}{k^2} M_k M_k^T =
(\nabla^2 G(\theta))^{-1} \qquad \text{a.s.}$$ -/
theorem ae_tendsto_inv_log_mul_sum_martingaleM_outer {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hab1 : α + β = 1) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂M.μ, Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ •
      ∑ k ∈ Finset.Icc 1 n, (((k : ℝ) ^ 2)⁻¹ • outerSelf (martingaleM M α β θ₀ k ω)))
      atTop (𝓝 (M.hessianG M.θ)⁻¹) := by
  have hall_L : ∀ r s : Fin d, ∀ᵐ ω ∂M.μ, ∀ L : ℕ,
      (∀ᶠ n : ℕ in atTop, |(truncMartingaleM M α β θ₀ L n ω).ofLp r| ≤
        8 * (4 * ((L + 1 : ℝ)) * M.d_Φ) *
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ) + 2))) ∧
      (∀ᶠ n : ℕ in atTop, |(truncMartingaleM M α β θ₀ L n ω).ofLp s| ≤
        8 * (4 * ((L + 1 : ℝ)) * M.d_Φ) *
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ) + 2))) ∧
      Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1))⁻¹ *
        ∑ j ∈ Finset.range n,
          ((truncMartingaleM M α β θ₀ L j ω).ofLp r *
            ((truncAvgSInv M α β θ₀ L j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)).ofLp s +
           (truncMartingaleM M α β θ₀ L j ω).ofLp s *
            ((truncAvgSInv M α β θ₀ L j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)).ofLp r) /
            ((j : ℝ) + 1)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1))⁻¹ *
        ∑ j ∈ Finset.range n,
          (((truncAvgSInv M α β θ₀ L j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)).ofLp r *
           ((truncAvgSInv M α β θ₀ L j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)).ofLp s -
           ∑ p : Fin d, ∑ q : Fin d,
             truncAvgSInv M α β θ₀ L j ω r p * epsCondCovKernel M (thetaHat M α β θ₀ j ω) p q *
               truncAvgSInv M α β θ₀ L j ω s q) /
            ((j : ℝ) + 1)) atTop (𝓝 0) := fun r s ↦
    ae_all_iff.mpr fun L ↦ M.truncMartingaleM_entry_kronecker α β θ₀ L r s
  have hall_entries : ∀ᵐ ω ∂M.μ, ∀ r s : Fin d, ∀ L : ℕ,
      (∀ᶠ n : ℕ in atTop, |(truncMartingaleM M α β θ₀ L n ω).ofLp r| ≤
        8 * (4 * ((L + 1 : ℝ)) * M.d_Φ) *
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ) + 2))) ∧
      (∀ᶠ n : ℕ in atTop, |(truncMartingaleM M α β θ₀ L n ω).ofLp s| ≤
        8 * (4 * ((L + 1 : ℝ)) * M.d_Φ) *
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ) + 2))) ∧
      Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1))⁻¹ *
        ∑ j ∈ Finset.range n,
          ((truncMartingaleM M α β θ₀ L j ω).ofLp r *
            ((truncAvgSInv M α β θ₀ L j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)).ofLp s +
           (truncMartingaleM M α β θ₀ L j ω).ofLp s *
            ((truncAvgSInv M α β θ₀ L j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)).ofLp r) /
            ((j : ℝ) + 1)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1))⁻¹ *
        ∑ j ∈ Finset.range n,
          (((truncAvgSInv M α β θ₀ L j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)).ofLp r *
           ((truncAvgSInv M α β θ₀ L j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)).ofLp s -
           ∑ p : Fin d, ∑ q : Fin d,
             truncAvgSInv M α β θ₀ L j ω r p * epsCondCovKernel M (thetaHat M α β θ₀ j ω) p q *
               truncAvgSInv M α β θ₀ L j ω s q) /
            ((j : ℝ) + 1)) atTop (𝓝 0) :=
    ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun s ↦ hall_L r s
  have hSInv_lim := M.ae_tendsto_avgSInv hα hβ θ₀
  rw [hab1, inv_one, one_smul] at hSInv_lim
  filter_upwards [M.exists_bound_avgSInv hα hβ θ₀, hSInv_lim,
    M.ae_tendsto_thetaHat hα hβ θ₀, hall_entries] with ω ⟨B₀, hB₀_nn, hSInv_bdd⟩ hSInv hθ hall
  suffices hpi : Tendsto (fun n : ℕ ↦ fun r s ↦
      ((Real.log (n : ℝ))⁻¹ •
        ∑ k ∈ Finset.Icc 1 n, (((k : ℝ) ^ 2)⁻¹ • outerSelf (martingaleM M α β θ₀ k ω))) r s)
      atTop (𝓝 (fun r s ↦ (M.hessianG M.θ)⁻¹ r s)) from
    (continuous_matrix fun r s ↦
      (continuous_apply s).comp (continuous_apply r)).continuousAt.tendsto.comp hpi
  rw [tendsto_pi_nhds]
  intro r
  rw [tendsto_pi_nhds]
  intro s
  let L : ℕ := Nat.ceil B₀
  have hW_eq : ∀ k : ℕ, truncAvgSInv M α β θ₀ L k ω = avgSInv M α β θ₀ k ω := fun k ↦ by
    rw [truncAvgSInv_def]
    have hle : ‖avgSInv M α β θ₀ k ω‖ ≤ (L + 1 : ℝ) :=
      (hSInv_bdd k).trans ((Nat.le_ceil B₀).trans (by linarith))
    simp [hle]
  have hML_eq : ∀ n : ℕ, truncMartingaleM M α β θ₀ L n ω = martingaleM M α β θ₀ n ω := fun n ↦ by
    rw [truncMartingaleM_def, martingaleM_def]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [hW_eq k]
  obtain ⟨hXl, hYl, hcross_lim, hquad_lim⟩ := hall r s L
  simp only [hW_eq, hML_eq] at hXl hYl hcross_lim hquad_lim
  have hd_pos : 0 < M.d_Φ := M.d_Φ_pos
  let b : ℝ := 4 * ((L + 1 : ℝ)) * M.d_Φ
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  -- Product bound |a_n| ≤ C₀ * n * log(log n + 2) for all n ≥ 1
  let a : ℕ → ℝ := fun n ↦
    (martingaleM M α β θ₀ n ω).ofLp r * (martingaleM M α β θ₀ n ω).ofLp s
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hXl.and hYl)
  let N₁ : ℕ := max N₀ 2
  let C_init : ℝ := Finset.sup' (Finset.range (N₁ + 1)) ⟨0, Finset.mem_range.mpr (by omega)⟩
    (fun k ↦ |a k|)
  let C₀ : ℝ := max (C_init / Real.log 2) ((8 * b) ^ 2) + 1
  have hC₀_pos : 0 < C₀ := by
    have h1 : 0 ≤ C_init :=
      (abs_nonneg (a 0)).trans (Finset.le_sup' (fun k ↦ |a k|) (Finset.mem_range.mpr (by omega)))
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [C₀]
    positivity
  have ha_bound : ∀ n ≥ 1, |a n| ≤ C₀ * ((n : ℝ) * Real.log (Real.log (n : ℝ) + 2)) := by
    intro n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hlog_ge : Real.log 2 ≤ Real.log (Real.log (n : ℝ) + 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_pos : 0 < Real.log (Real.log (n : ℝ) + 2) := lt_of_lt_of_le hlog2_pos hlog_ge
    by_cases hn_lt : n ≤ N₁
    · have ha_le : |a n| ≤ C_init :=
        Finset.le_sup' (fun k ↦ |a k|) (Finset.mem_range.mpr (by omega))
      have h1 : C_init ≤ (C_init / Real.log 2) * Real.log (Real.log (n : ℝ) + 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
        exact mul_le_mul_of_nonneg_left hlog_ge
          ((abs_nonneg (a 0)).trans (Finset.le_sup' (fun k ↦ |a k|)
            (Finset.mem_range.mpr (by omega))))
      have h2 : C_init ≤ C₀ * Real.log (Real.log (n : ℝ) + 2) := by
        have hC_ge : C_init / Real.log 2 ≤ C₀ := by
          dsimp only [C₀]; linarith [le_max_left (C_init / Real.log 2) ((8 * b) ^ 2)]
        exact h1.trans (mul_le_mul_of_nonneg_right hC_ge hlog_pos.le)
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      calc |a n| ≤ C_init := ha_le
        _ ≤ C₀ * Real.log (Real.log (n : ℝ) + 2) := h2
        _ ≤ C₀ * ((n : ℝ) * Real.log (Real.log (n : ℝ) + 2)) := by
            nlinarith [mul_pos hC₀_pos hlog_pos]
    · push Not at hn_lt
      obtain ⟨hxr, hys⟩ := hN₀ n (le_trans (le_max_left N₀ 2) hn_lt.le)
      dsimp only [a]
      rw [abs_mul]
      calc |(martingaleM M α β θ₀ n ω).ofLp r| * |(martingaleM M α β θ₀ n ω).ofLp s|
          ≤ (8 * b * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ) + 2))) *
              (8 * b * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ) + 2))) :=
            mul_le_mul hxr hys (abs_nonneg _) (by positivity)
        _ = (8 * b) ^ 2 *
              (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ) + 2)) *
               Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ) + 2))) := by ring
        _ = (8 * b) ^ 2 * ((n : ℝ) * Real.log (Real.log (n : ℝ) + 2)) := by
            rw [Real.mul_self_sqrt (by positivity)]
        _ ≤ C₀ * ((n : ℝ) * Real.log (Real.log (n : ℝ) + 2)) := by
            have hC_ge : (8 * b) ^ 2 ≤ C₀ := by
              dsimp only [C₀]; linarith [le_max_right (C_init / Real.log 2) ((8 * b) ^ 2)]
            exact mul_le_mul_of_nonneg_right hC_ge (by positivity)
  -- Term 1: (log n)⁻¹ * ∑_{j<n} a_{j+1} / ((j+1)^2 (j+2)) → 0
  have hterm1_sum : Summable (fun j : ℕ ↦ a (j + 1) / (((j : ℝ) + 1) ^ 2 * ((j : ℝ) + 2))) := by
    refine Summable.of_norm_bounded
      (summable_one_div_add_one_mul_log_sq.mul_left (48 * C₀)) fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity :
      0 < ((j : ℝ) + 1) ^ 2 * ((j : ℝ) + 2))]
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hj2_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hlog_le : Real.log (Real.log ((j : ℝ) + 1) + 2) ≤ 3 * Real.sqrt ((j : ℝ) + 1) := by
      have hlog_j1_nn : 0 ≤ Real.log ((j : ℝ) + 1) := Real.log_nonneg (by linarith)
      have h1 : Real.log (Real.log ((j : ℝ) + 1) + 2) ≤ Real.log ((j : ℝ) + 1) + 1 :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hsqrt_pos : 0 < Real.sqrt ((j : ℝ) + 1) := Real.sqrt_pos.mpr hj1_pos
      have h2 := Real.log_le_sub_one_of_pos hsqrt_pos
      have h3 : Real.log ((j : ℝ) + 1) = 2 * Real.log (Real.sqrt ((j : ℝ) + 1)) := by
        rw [Real.log_sqrt hj1_pos.le]
        ring
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((j : ℝ) + 1) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt ((j : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
      linarith
    have hlog2_sq : (Real.log ((j : ℝ) + 2)) ^ 2 ≤ 16 * Real.sqrt ((j : ℝ) + 2) := by
      have hq_pos : 0 < ((j : ℝ) + 2) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hj2_pos _
      have h1 : Real.log ((j : ℝ) + 2) = 4 * Real.log (((j : ℝ) + 2) ^ (1 / 4 : ℝ)) := by
        rw [Real.log_rpow hj2_pos]
        ring
      have h2 : Real.log (((j : ℝ) + 2) ^ (1 / 4 : ℝ)) ≤ ((j : ℝ) + 2) ^ (1 / 4 : ℝ) :=
        (Real.log_le_sub_one_of_pos hq_pos).trans (by linarith)
      have h3 : 0 ≤ Real.log ((j : ℝ) + 2) := Real.log_nonneg (by linarith)
      have h4 : Real.log ((j : ℝ) + 2) ≤ 4 * ((j : ℝ) + 2) ^ (1 / 4 : ℝ) := by linarith
      calc (Real.log ((j : ℝ) + 2)) ^ 2
          ≤ (4 * ((j : ℝ) + 2) ^ (1 / 4 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ h3 h4 2
        _ = 16 * (((j : ℝ) + 2) ^ (1 / 4 : ℝ) * ((j : ℝ) + 2) ^ (1 / 4 : ℝ)) := by ring
        _ = 16 * ((j : ℝ) + 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hj2_pos]
            norm_num
        _ = 16 * Real.sqrt ((j : ℝ) + 2) := by rw [← Real.sqrt_eq_rpow]
    have ha_j := ha_bound (j + 1) (by omega)
    have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [hcast] at ha_j
    have hlog_j2_pos : 0 < Real.log ((j : ℝ) + 2) := Real.log_pos (by linarith)
    have hden_pos : 0 < ((j : ℝ) + 1) * (Real.log ((j : ℝ) + 2)) ^ 2 := by positivity
    rw [div_le_iff₀ (by positivity), ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    have hsqrt_le : Real.sqrt ((j : ℝ) + 1) ≤ Real.sqrt ((j : ℝ) + 2) :=
      Real.sqrt_le_sqrt (by linarith)
    have hprod_le : Real.log (Real.log ((j : ℝ) + 1) + 2) * (Real.log ((j : ℝ) + 2)) ^ 2 ≤
        48 * ((j : ℝ) + 2) := by
      calc Real.log (Real.log ((j : ℝ) + 1) + 2) * (Real.log ((j : ℝ) + 2)) ^ 2
          ≤ (3 * Real.sqrt ((j : ℝ) + 1)) * (16 * Real.sqrt ((j : ℝ) + 2)) :=
            mul_le_mul hlog_le hlog2_sq (sq_nonneg _) (by positivity)
        _ ≤ (3 * Real.sqrt ((j : ℝ) + 2)) * (16 * Real.sqrt ((j : ℝ) + 2)) := by
            nlinarith [Real.sqrt_nonneg ((j : ℝ) + 2)]
        _ = 48 * (Real.sqrt ((j : ℝ) + 2) * Real.sqrt ((j : ℝ) + 2)) := by ring
        _ = 48 * ((j : ℝ) + 2) := by rw [Real.mul_self_sqrt hj2_pos.le]
    calc |a (j + 1)| * (((j : ℝ) + 1) * (Real.log ((j : ℝ) + 2)) ^ 2)
        ≤ (C₀ * (((j : ℝ) + 1) * Real.log (Real.log ((j : ℝ) + 1) + 2))) *
            (((j : ℝ) + 1) * (Real.log ((j : ℝ) + 2)) ^ 2) :=
          mul_le_mul_of_nonneg_right ha_j hden_pos.le
      _ = C₀ * ((j : ℝ) + 1) ^ 2 *
            (Real.log (Real.log ((j : ℝ) + 1) + 2) * (Real.log ((j : ℝ) + 2)) ^ 2) := by ring
      _ ≤ C₀ * ((j : ℝ) + 1) ^ 2 * (48 * ((j : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = 48 * C₀ * (((j : ℝ) + 1) ^ 2 * ((j : ℝ) + 2)) := by ring
  have hterm1_lim : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ *
      ∑ j ∈ Finset.range n, a (j + 1) / (((j : ℝ) + 1) ^ 2 * ((j : ℝ) + 2)))
      atTop (𝓝 0) := by
    have hlog_inv : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [zero_mul] using hlog_inv.mul (HasSum.tendsto_sum_nat hterm1_sum.hasSum)
  -- Term 3: (log n)⁻¹ * (a_n / (n + 1)) → 0
  have hterm3_lim : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ * (a n / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ C₀ * (Real.log (Real.log (n : ℝ) + 2) / Real.log (n : ℝ)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_log_log_add_two_div_log_atTop.const_mul C₀
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (eventually_atTop.mpr ⟨0, fun _ _ ↦ norm_nonneg _⟩)
      (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩) hlim)
    rw [Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_pos (inv_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))),
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hn_le : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    calc (Real.log (n : ℝ))⁻¹ * (|a n| / ((n : ℝ) + 1))
        ≤ (Real.log (n : ℝ))⁻¹ *
            ((C₀ * ((n : ℝ) * Real.log (Real.log (n : ℝ) + 2))) / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (ha_bound n (by omega)) (by positivity))
            (inv_nonneg.mpr hlog_pos.le)
      _ ≤ (Real.log (n : ℝ))⁻¹ *
            ((C₀ * (((n : ℝ) + 1) * Real.log (Real.log (n : ℝ) + 2))) / ((n : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity))
            (inv_nonneg.mpr hlog_pos.le)
          have : 0 ≤ Real.log (Real.log (n : ℝ) + 2) := Real.log_nonneg (by linarith)
          nlinarith
      _ = C₀ * (Real.log (Real.log (n : ℝ) + 2) / Real.log (n : ℝ)) := by
          field_simp [hlog_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]
  -- Term 2a & 2b: rescale from (log(n+1))⁻¹ to (log n)⁻¹
  have hcross_log_lim : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ *
      ∑ j ∈ Finset.range n,
        ((martingaleM M α β θ₀ j ω).ofLp r *
          ((avgSInv M α β θ₀ j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)).ofLp s +
         (martingaleM M α β θ₀ j ω).ofLp s *
          ((avgSInv M α β θ₀ j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)).ofLp r) /
          ((j : ℝ) + 1)) atTop (𝓝 0) := by
    have hprod := tendsto_log_add_one_div_log_atTop.mul hcross_lim
    rw [one_mul] at hprod
    refine hprod.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    have hlog1_ne : Real.log ((n : ℝ) + 1) ≠ 0 := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact (Real.log_pos (by linarith)).ne'
    dsimp only
    field_simp [hlog1_ne]
  have hquad_log_lim : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ *
      ∑ j ∈ Finset.range n,
        (((avgSInv M α β θ₀ j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)).ofLp r *
         ((avgSInv M α β θ₀ j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)).ofLp s -
         ∑ p : Fin d, ∑ q : Fin d,
           avgSInv M α β θ₀ j ω r p * epsCondCovKernel M (thetaHat M α β θ₀ j ω) p q *
             avgSInv M α β θ₀ j ω s q) / ((j : ℝ) + 1)) atTop (𝓝 0) := by
    have hprod := tendsto_log_add_one_div_log_atTop.mul hquad_lim
    rw [one_mul] at hprod
    refine hprod.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    have hlog1_ne : Real.log ((n : ℝ) + 1) ≠ 0 := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact (Real.log_pos (by linarith)).ne'
    dsimp only
    field_simp [hlog1_ne]
  -- Term 2c: harmonic-logarithmic Cesàro limit of conditional covariance
  have hcov_seq_lim : Tendsto (fun j : ℕ ↦ ∑ p : Fin d, ∑ q : Fin d,
      avgSInv M α β θ₀ j ω r p * epsCondCovKernel M (thetaHat M α β θ₀ j ω) p q *
        avgSInv M α β θ₀ j ω s q)
      atTop (𝓝 ((M.hessianG M.θ)⁻¹ r s)) := by
    have hsum_lim : Tendsto (fun j : ℕ ↦ ∑ p : Fin d, ∑ q : Fin d,
        avgSInv M α β θ₀ j ω r p * epsCondCovKernel M (thetaHat M α β θ₀ j ω) p q *
          avgSInv M α β θ₀ j ω s q)
        atTop (𝓝 (∑ p : Fin d, ∑ q : Fin d,
          (M.hessianG M.θ)⁻¹ r p * epsCondCovKernel M M.θ p q * (M.hessianG M.θ)⁻¹ s q)) := by
      refine tendsto_finset_sum_real Finset.univ fun p _ ↦
        tendsto_finset_sum_real Finset.univ fun q _ ↦ ?_
      have h1 : Tendsto (fun j : ℕ ↦ avgSInv M α β θ₀ j ω r p) atTop
          (𝓝 ((M.hessianG M.θ)⁻¹ r p)) :=
        ((continuous_apply p : Continuous fun row : Fin d → ℝ ↦ row p).comp
          (continuous_apply r : Continuous fun A : Fin d → Fin d → ℝ ↦ A r)).continuousAt.tendsto
            |>.comp hSInv
      have h2 : Tendsto (fun j : ℕ ↦ epsCondCovKernel M (thetaHat M α β θ₀ j ω) p q) atTop
          (𝓝 (epsCondCovKernel M M.θ p q)) :=
        (continuous_epsCondCovKernel M p q).continuousAt.tendsto.comp hθ
      have h3 : Tendsto (fun j : ℕ ↦ avgSInv M α β θ₀ j ω s q) atTop
          (𝓝 ((M.hessianG M.θ)⁻¹ s q)) :=
        ((continuous_apply q : Continuous fun row : Fin d → ℝ ↦ row q).comp
          (continuous_apply s : Continuous fun A : Fin d → Fin d → ℝ ↦ A s)).continuousAt.tendsto
            |>.comp hSInv
      exact (h1.mul h2).mul h3
    convert hsum_lim using 2
    have hH_symm : (M.hessianG M.θ)ᵀ = M.hessianG M.θ := by
      simpa using M.hessianG_θ_posDef.1.eq
    have hSInv_symm : ((M.hessianG M.θ)⁻¹)ᵀ = (M.hessianG M.θ)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hH_symm]
    have hid : (M.hessianG M.θ)⁻¹ * M.hessianG M.θ * (M.hessianG M.θ)⁻¹ = (M.hessianG M.θ)⁻¹ := by
      rw [Matrix.nonsing_inv_mul (M.hessianG M.θ) (Ne.isUnit M.hessianG_θ_posDef.det_pos.ne'),
        Matrix.one_mul]
    calc (M.hessianG M.θ)⁻¹ r s
        = ((M.hessianG M.θ)⁻¹ * M.hessianG M.θ * (M.hessianG M.θ)⁻¹) r s := by rw [hid]
      _ = ∑ p : Fin d, ∑ q : Fin d,
            (M.hessianG M.θ)⁻¹ r p * M.hessianG M.θ p q * ((M.hessianG M.θ)⁻¹)ᵀ s q := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
      _ = ∑ p : Fin d, ∑ q : Fin d,
            (M.hessianG M.θ)⁻¹ r p * epsCondCovKernel M M.θ p q * (M.hessianG M.θ)⁻¹ s q := by
          simp only [hSInv_symm, epsCondCovKernel_theta_eq]
  have hterm2c_lim := tendsto_inv_log_mul_sum_harmonic_weighted hcov_seq_lim
  -- Assemble via Abel summation
  have htot_lim : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ *
      ∑ j ∈ Finset.range n, a (j + 1) / ((j : ℝ) + 1) ^ 2)
      atTop (𝓝 ((M.hessianG M.θ)⁻¹ r s)) := by
    have hcomb :=
      hterm1_lim.add ((hcross_log_lim.add (hquad_log_lim.add hterm2c_lim)).sub hterm3_lim)
    rw [zero_add, zero_add, zero_add, sub_zero] at hcomb
    refine hcomb.congr fun n ↦ ?_
    have hdiff_sum :
        (∑ j ∈ Finset.range n,
          ((martingaleM M α β θ₀ j ω).ofLp r *
            ((avgSInv M α β θ₀ j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)).ofLp s +
           (martingaleM M α β θ₀ j ω).ofLp s *
            ((avgSInv M α β θ₀ j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)).ofLp r) /
            ((j : ℝ) + 1)) +
        ((∑ j ∈ Finset.range n,
          (((avgSInv M α β θ₀ j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)).ofLp r *
           ((avgSInv M α β θ₀ j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)).ofLp s -
           ∑ p : Fin d, ∑ q : Fin d,
             avgSInv M α β θ₀ j ω r p * epsCondCovKernel M (thetaHat M α β θ₀ j ω) p q *
               avgSInv M α β θ₀ j ω s q) / ((j : ℝ) + 1)) +
         ∑ j ∈ Finset.range n,
          (∑ p : Fin d, ∑ q : Fin d,
            avgSInv M α β θ₀ j ω r p * epsCondCovKernel M (thetaHat M α β θ₀ j ω) p q *
              avgSInv M α β θ₀ j ω s q) / ((j : ℝ) + 1)) =
        ∑ j ∈ Finset.range n, (a (j + 1) - a j) / ((j : ℝ) + 1) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdiff_a : a (j + 1) - a j =
          ((martingaleM M α β θ₀ j ω).ofLp r *
            ((avgSInv M α β θ₀ j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)).ofLp s +
           (martingaleM M α β θ₀ j ω).ofLp s *
            ((avgSInv M α β θ₀ j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)).ofLp r) +
          (((avgSInv M α β θ₀ j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)).ofLp r *
           ((avgSInv M α β θ₀ j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)).ofLp s -
           ∑ p : Fin d, ∑ q : Fin d,
             avgSInv M α β θ₀ j ω r p * epsCondCovKernel M (thetaHat M α β θ₀ j ω) p q *
               avgSInv M α β θ₀ j ω s q) +
          ∑ p : Fin d, ∑ q : Fin d,
            avgSInv M α β θ₀ j ω r p * epsCondCovKernel M (thetaHat M α β θ₀ j ω) p q *
              avgSInv M α β θ₀ j ω s q := by
        simp only [a, martingaleM_def, Finset.sum_range_succ, WithLp.ofLp_add, Pi.add_apply]
        ring
      rw [hdiff_a, add_div, add_div]
      ring
    rw [abel_sq_weight_identity a (by simp [a, martingaleM_def]) n, mul_sub, mul_add,
      ← mul_add, ← mul_add, hdiff_sum]
    ring
  refine htot_lim.congr fun n ↦ ?_
  simp only [Matrix.smul_apply, Matrix.sum_apply, outerSelf_apply, smul_eq_mul]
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
  rw [hk1, hk1_real, div_eq_inv_mul]

end LogisticRegressionModel

end Papers.arxiv_2512_01790

end
