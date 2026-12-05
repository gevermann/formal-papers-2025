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

public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import Papers.arxiv_2512_01790.AlmostSureRiskDrift

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.Probability.StrongLaw

/-!
# Almost Sure Convergence of the Hybrid Stochastic Newton Algorithm (Theorem 3.1)

This module formalizes Theorem 3.1 (`\label{hsna_th_convps}`) and Appendix A of Bernard Bercu,
Luis Fredes, and Eméric Gbaguidi, *"An hybrid stochastic Newton algorithm for logistic
regression"* (`arXiv:2512.01790v1`):

1. `LogisticRegressionModel.ae_tendsto_thetaHat`: $\widehat{\theta}_n \to \theta$ almost surely
   (`\label{hsna_th_convps_res1}`).
2. `LogisticRegressionModel.ae_tendsto_avgH` & `LogisticRegressionModel.ae_tendsto_avgSigma`:
   $\overline{H}_n \to \nabla^2 G(\theta)$ a.s. and $\overline{\Sigma}_n \to \nabla^2 G(\theta)$
   a.s. (`\label{hsna_th_convps_res2}`).
3. `LogisticRegressionModel.ae_tendsto_avgS` & `LogisticRegressionModel.ae_tendsto_avgSInv`:
   $\overline{S}_n \to (\alpha+\beta)\nabla^2 G(\theta)$ a.s. and
   $\overline{S}_n^{-1} \to (\alpha+\beta)^{-1}(\nabla^2 G(\theta))^{-1}$ a.s.
   (`\label{hsna_th_convps_res3}`, Equation (12)).
4. `LogisticRegressionModel.hsna_th_convps`: combined statement of Theorem 3.1.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2512_01790

namespace LogisticRegressionModel

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)

/-- **Theorem 3.1 (`\label{hsna_th_convps_res1}`): almost sure parameter convergence**:
for $\alpha \ge 0$, $\beta > 0$, and any initial point $\theta_0 \in \mathbb{R}^d$,
$\widehat{\theta}_n \to \theta$ almost surely as $n \to \infty$. -/
theorem ae_tendsto_thetaHat {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂M.μ, Tendsto (fun n ↦ thetaHat M α β θ₀ n ω) atTop (𝓝 M.θ) := by
  let T : ℕ → Ω → ℝ := fun n ω ↦ M.riskG (thetaHat M α β θ₀ n ω) - M.riskG M.θ
  let B : ℕ → Ω → ℝ := fun n ω ↦ max (driftB M α β θ₀ n ω) 0
  let A : ℕ → Ω → ℝ := fun n ω ↦ max (driftA M α β θ₀ n ω) 0
  have hT_adapt : StronglyAdapted M.ℱ T := fun n ↦
    (M.continuous_riskG.comp_stronglyMeasurable
      ((stronglyAdapted_iterates M θ₀ α β).1 n)).sub stronglyMeasurable_const
  have hB_adapt : StronglyAdapted M.ℱ B := fun n ↦ by
    have hsm_grad : StronglyMeasurable[M.ℱ n] (fun ω ↦ M.gradG (thetaHat M α β θ₀ n ω)) :=
      M.continuous_gradG.comp_stronglyMeasurable ((stronglyAdapted_iterates M θ₀ α β).1 n)
    have hsm_SInv : StronglyMeasurable[M.ℱ n] (matSInv M α β θ₀ n) :=
      (stronglyAdapted_iterates M θ₀ α β).2.2.1 n
    have hsm_vec : StronglyMeasurable[M.ℱ n]
        (fun ω ↦ (matSInv M α β θ₀ n ω).toEuclideanLin
          (M.gradG (thetaHat M α β θ₀ n ω))) := by
      have heq : (fun ω ↦ (matSInv M α β θ₀ n ω).toEuclideanLin
          (M.gradG (thetaHat M α β θ₀ n ω))) =
          fun ω ↦ ∑ i : Fin d, (∑ j : Fin d, matSInv M α β θ₀ n ω i j *
            (M.gradG (thetaHat M α β θ₀ n ω)).ofLp j) •
              (EuclideanSpace.single i (1 : ℝ)) := by
        ext ω k
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Pi.single_apply]
      rw [heq]
      refine Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d)) fun i _ ↦ ?_
      have hsum_j : StronglyMeasurable[M.ℱ n]
          (fun ω ↦ ∑ j : Fin d, matSInv M α β θ₀ n ω i j *
            (M.gradG (thetaHat M α β θ₀ n ω)).ofLp j) := by
        refine Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d)) fun j _ ↦ ?_
        have hS_i : StronglyMeasurable[M.ℱ n] (fun ω ↦ matSInv M α β θ₀ n ω i) :=
          (continuous_apply i : Continuous fun A : Fin d → Fin d → ℝ ↦ A i).comp_stronglyMeasurable
            (hsm_SInv : StronglyMeasurable[M.ℱ n]
              (fun ω ↦ (matSInv M α β θ₀ n ω : Fin d → Fin d → ℝ)))
        have hS_ij : StronglyMeasurable[M.ℱ n] (fun ω ↦ matSInv M α β θ₀ n ω i j) :=
          (continuous_apply j : Continuous fun r : Fin d → ℝ ↦ r j).comp_stronglyMeasurable hS_i
        have hg_j : StronglyMeasurable[M.ℱ n]
            (fun ω ↦ (M.gradG (thetaHat M α β θ₀ n ω)).ofLp j) :=
          ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable hsm_grad
        exact hS_ij.mul hg_j
      exact hsum_j.smul stronglyMeasurable_const
    exact (continuous_id.max continuous_const).comp_stronglyMeasurable (hsm_grad.inner hsm_vec)
  have hA_adapt : StronglyAdapted M.ℱ A := fun n ↦ by
    have hce_sm : StronglyMeasurable[M.ℱ n]
        (M.μ[fun ω' ↦ stepWeightC M α β θ₀ n ω' / (1 + stepGainG M α β θ₀ n ω') *
          ‖(matSInv M α β θ₀ n ω').toEuclideanLin (M.Φ (n + 1) ω')‖ ^ 2 | M.ℱ n]) :=
      stronglyMeasurable_condExp
    exact (continuous_id.max continuous_const).comp_stronglyMeasurable
      (stronglyMeasurable_const.mul hce_sm)
  have hT_int : ∀ n, Integrable (T n) M.μ := fun n ↦
    M.integrable_riskG_thetaHat_sub hα hβ.le θ₀ n
  have hB_nn_eq : ∀ n ω, B n ω = driftB M α β θ₀ n ω := fun n ω ↦ by
    dsimp only [B]
    rw [driftB_def]
    have hq := (matSInv_posDef M θ₀ hα hβ.le n ω).posSemidef.re_dotProduct_nonneg
      (M.gradG (thetaHat M α β θ₀ n ω)).ofLp
    have hnn : 0 ≤ ⟪M.gradG (thetaHat M α β θ₀ n ω),
        (matSInv M α β θ₀ n ω).toEuclideanLin (M.gradG (thetaHat M α β θ₀ n ω))⟫ := by
      simpa only [RCLike.re_to_real, star_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using hq
    exact max_eq_left hnn
  have hB_int : ∀ n, Integrable (B n) M.μ := fun n ↦ by
    refine Integrable.of_bound ((hB_adapt n).mono (M.ℱ.le n)).aestronglyMeasurable
      (4 * M.d_Φ ^ 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), hB_nn_eq n ω, driftB_def]
    have hop : ‖(matSInv M α β θ₀ n ω).toEuclideanLin (M.gradG (thetaHat M α β θ₀ n ω))‖ ≤
        ‖matSInv M α β θ₀ n ω‖ * ‖M.gradG (thetaHat M α β θ₀ n ω)‖ := by
      change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matSInv M α β θ₀ n ω)
        (M.gradG (thetaHat M α β θ₀ n ω))‖ ≤ _
      exact ContinuousLinearMap.le_opNorm _ _
    calc ⟪M.gradG (thetaHat M α β θ₀ n ω),
          (matSInv M α β θ₀ n ω).toEuclideanLin (M.gradG (thetaHat M α β θ₀ n ω))⟫
        ≤ ‖M.gradG (thetaHat M α β θ₀ n ω)‖ *
            ‖(matSInv M α β θ₀ n ω).toEuclideanLin (M.gradG (thetaHat M α β θ₀ n ω))‖ :=
          real_inner_le_norm _ _
      _ ≤ (2 * M.d_Φ) * (1 * (2 * M.d_Φ)) :=
          mul_le_mul (M.norm_gradG_le _)
            (hop.trans (mul_le_mul (norm_matSInv_le_one M θ₀ hα hβ.le n ω) (M.norm_gradG_le _)
              (norm_nonneg _) zero_le_one))
            (norm_nonneg _) (mul_nonneg zero_le_two M.d_Φ_pos.le)
      _ = 4 * M.d_Φ ^ 2 := by ring
  have hA_int : ∀ n, Integrable (A n) M.μ := fun n ↦
    (integrable_condExp.const_mul _).sup (integrable_const 0)
  have hdrift : ∀ n, M.μ[T (n + 1) | M.ℱ n] ≤ᵐ[M.μ] fun ω ↦ T n ω - B n ω + A n ω := fun n ↦ by
    filter_upwards [M.condExp_risk_drift_ae hα hβ θ₀ n] with ω hω
    rw [hB_nn_eq n ω]
    have hA_le : driftA M α β θ₀ n ω ≤ A n ω := le_max_left _ 0
    dsimp only [T] at hω ⊢
    linarith
  have hA_nn_ae : ∀ᵐ ω ∂M.μ, ∀ n : ℕ, 0 ≤ driftA M α β θ₀ n ω := by
    rw [ae_all_iff]
    intro n
    have hce_nn := condExp_nonneg (m := M.ℱ n) (μ := M.μ)
      (f := fun ω ↦ stepWeightC M α β θ₀ n ω / (1 + stepGainG M α β θ₀ n ω) *
        ‖(matSInv M α β θ₀ n ω).toEuclideanLin (M.Φ (n + 1) ω)‖ ^ 2)
      (.of_forall fun ω ↦ by
        have hg_nn : 0 ≤ stepGainG M α β θ₀ n ω := by
          rw [stepGainG_def]
          have hq := (matSInv_posDef M θ₀ hα hβ.le n ω).posSemidef.re_dotProduct_nonneg
            (M.Φ (n + 1) ω).ofLp
          have hq' : 0 ≤ ⟪M.Φ (n + 1) ω,
              (matSInv M α β θ₀ n ω).toEuclideanLin (M.Φ (n + 1) ω)⟫ := by
            simpa only [RCLike.re_to_real, star_trivial, Matrix.toEuclideanLin,
              Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
              dotProduct, mul_comm] using hq
          exact mul_nonneg (stepWeightC_nonneg M θ₀ hα hβ.le n ω) hq'
        exact mul_nonneg (div_nonneg (stepWeightC_nonneg M θ₀ hα hβ.le n ω) (by linarith))
          (sq_nonneg _))
    filter_upwards [hce_nn] with ω hω
    exact mul_nonneg (by positivity) hω
  have hA_sum : ∀ᵐ ω ∂M.μ, Summable (fun n ↦ A n ω) := by
    filter_upwards [M.ae_summable_driftA hα hβ θ₀, hA_nn_ae] with ω hω hnn
    exact hω.of_nonneg_of_le (fun _ ↦ le_max_right _ 0) fun n ↦ by
      dsimp only [A]
      exact max_le le_rfl (hnn n)
  have h_rs : IsAlmostSupermartingale T 0 B A M.ℱ M.μ := by
    refine isAlmostSupermartingale_iff.mpr
      ⟨hT_adapt, stronglyAdapted_zero ℝ M.ℱ, hB_adapt, hA_adapt, hT_int,
      fun _ ↦ .of_forall fun ω ↦ sub_nonneg.mpr (M.riskG_theta_le _),
      fun _ ↦ EventuallyLE.rfl,
      fun _ ↦ .of_forall fun _ ↦ le_max_right _ 0,
      fun _ ↦ .of_forall fun _ ↦ le_max_right _ 0, fun n ↦ ?_⟩
    filter_upwards [hdrift n] with ω hω
    simpa using hω
  have hrs := h_rs.ae_summable_and_exists_tendsto
    (.of_forall fun _ ↦ summable_zero) hA_sum
  obtain ⟨c_grad, hc_grad_pos, hc_grad_bound⟩ := M.exists_gradG_coercive_const
  filter_upwards [hrs.2, hrs.1, ae_trace_matS_le M θ₀ hα hβ.le] with
    ω ⟨c_lim, _, hc_lim⟩ hB_sum htrace
  have hliminf_zero : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ‖M.gradG (thetaHat M α β θ₀ n ω)‖ < ε := by
    intro ε hε N
    by_contra! hge
    let a₀ : ℝ := ((d : ℝ) + (α + β) * M.d_Φ ^ 2 * (N : ℝ) + 1) / ε ^ 2
    let b₀ : ℝ := ((α + β) * M.d_Φ ^ 2 + 1) / ε ^ 2
    have hdiv := not_summable_of_one_le_linear_mul
      (a := a₀) (b := b₀) (by dsimp only [a₀]; positivity) (by dsimp only [b₀]; positivity)
      (u := fun n ↦ B (n + N) ω)
      (fun _ ↦ le_max_right _ 0)
      (fun n ↦ by
        have hBn := hB_nn_eq (n + N) ω
        rw [hBn]
        have hS_pd := matS_posDef M θ₀ hα hβ.le (n + N) ω
        have hS_mul := matS_mul_matSInv M θ₀ hα hβ.le (n + N) ω
        have htr := inner_matInv_ge_div_trace hS_pd hS_mul (M.gradG (thetaHat M α β θ₀ (n + N) ω))
        have htr_le : (matS M α β θ₀ (n + N) ω).trace ≤
            (d : ℝ) + (α + β) * M.d_Φ ^ 2 * ((n + N : ℕ) : ℝ) :=
          htrace (n + N)
        have hgrad_sq : ε ^ 2 ≤ ‖M.gradG (thetaHat M α β θ₀ (n + N) ω)‖ ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_pos hε, abs_of_nonneg (norm_nonneg _)]
            exact hge (n + N) (Nat.le_add_left N n))
        have hB_nn : 0 ≤ ⟪M.gradG (thetaHat M α β θ₀ (n + N) ω),
            (matSInv M α β θ₀ (n + N) ω).toEuclideanLin
              (M.gradG (thetaHat M α β θ₀ (n + N) ω))⟫ := by
          change 0 ≤ driftB M α β θ₀ (n + N) ω
          rw [← hBn]
          exact le_max_right _ 0
        have htr_pos : 0 < (matS M α β θ₀ (n + N) ω).trace := by
          by_contra! hle
          have hsq_le0 : ε ^ 2 ≤ 0 :=
            hgrad_sq.trans (htr.trans (mul_nonpos_of_nonpos_of_nonneg hle hB_nn))
          linarith [sq_pos_of_pos hε]
        have hB_lb : ε ^ 2 / (matS M α β θ₀ (n + N) ω).trace ≤ driftB M α β θ₀ (n + N) ω := by
          rw [div_le_iff₀ htr_pos, mul_comm]
          exact hgrad_sq.trans htr
        have hden_le : (matS M α β θ₀ (n + N) ω).trace ≤
            ((d : ℝ) + (α + β) * M.d_Φ ^ 2 * (N : ℝ) + 1) +
              ((α + β) * M.d_Φ ^ 2 + 1) * (n : ℝ) := by
          have hcast : ((n + N : ℕ) : ℝ) = (n : ℝ) + (N : ℝ) := by push_cast; ring
          rw [hcast] at htr_le
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
        have h1 : 1 ≤ (a₀ + b₀ * (n : ℝ)) * (ε ^ 2 / (matS M α β θ₀ (n + N) ω).trace) := by
          have hprod : (a₀ + b₀ * (n : ℝ)) * ε ^ 2 =
              ((d : ℝ) + (α + β) * M.d_Φ ^ 2 * (N : ℝ) + 1) +
                ((α + β) * M.d_Φ ^ 2 + 1) * (n : ℝ) := by
            dsimp only [a₀, b₀]
            field_simp [hε.ne']
          rw [mul_div_assoc', hprod, one_le_div htr_pos]
          exact hden_le
        exact h1.trans (mul_le_mul_of_nonneg_left hB_lb (by positivity)))
    exact hdiv ((summable_nat_add_iff N).mpr hB_sum)
  have hc_lim_eq : c_lim = 0 := by
    by_contra hne
    have hc_pos : 0 < c_lim := lt_of_le_of_ne
      (ge_of_tendsto' hc_lim fun n ↦ sub_nonneg.mpr (M.riskG_theta_le _)) (Ne.symm hne)
    obtain ⟨δ, hδ_pos, hδ_cont⟩ := Metric.continuousAt_iff.mp
      M.continuous_riskG.continuousAt (c_lim / 2) (half_pos hc_pos)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hc_lim (c_lim / 2) (half_pos hc_pos)
    let ε_g : ℝ := c_grad * min (1 / 2) (δ / 2)
    obtain ⟨n, hn_ge, hn_grad⟩ := hliminf_zero ε_g (by positivity) N₁
    have hcoerc := (hc_grad_bound (thetaHat M α β θ₀ n ω)).trans_lt hn_grad
    have hmin_lt : min 1 ‖thetaHat M α β θ₀ n ω - M.θ‖ < min (1 / 2) (δ / 2) :=
      lt_of_mul_lt_mul_left hcoerc hc_grad_pos.le
    have hθ_dist : dist (thetaHat M α β θ₀ n ω) M.θ < δ := by
      rw [dist_eq_norm]
      by_cases hle1 : ‖thetaHat M α β θ₀ n ω - M.θ‖ ≤ 1
      · rw [min_eq_right hle1] at hmin_lt
        exact hmin_lt.trans_le ((min_le_right _ _).trans (by linarith))
      · rw [min_eq_left (le_of_not_ge hle1)] at hmin_lt
        linarith [min_le_left (1 / 2 : ℝ) (δ / 2)]
    have hrisk_lt := hδ_cont hθ_dist
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (M.riskG_theta_le _))] at hrisk_lt
    have hlim_close := hN₁ n hn_ge
    rw [Real.dist_eq, abs_lt] at hlim_close
    dsimp only [T] at hlim_close
    linarith
  rw [hc_lim_eq] at hc_lim
  exact M.tendsto_of_tendsto_riskG_sub hc_lim

/-- **Theorem 3.1 (`\label{hsna_th_convps_res2}`, part 1): almost sure convergence of
$\overline{H}_n$**: $\overline{H}_n \to \nabla^2 G(\theta)$ almost surely. -/
theorem ae_tendsto_avgH {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂M.μ, Tendsto (fun n ↦ avgH M α β θ₀ n ω) atTop (𝓝 (M.hessianG M.θ)) := by
  let U : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun k ω ↦
    logisticVar ⟪M.θ, M.Φ (k + 1) ω⟫ • outerSelf (M.Φ (k + 1) ω)
  have hcont_outer : Continuous
      (outerSelf : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :=
    continuous_matrix fun i j ↦
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
        ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))
  have hU_meas : ∀ k : ℕ, Measurable (U k) := fun k ↦
    (continuous_logisticVar.measurable.comp
      ((continuous_const.inner continuous_id :
        Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪M.θ, v⟫).measurable.comp
        (M.measurable_Φ_ambient k))).smul
      (hcont_outer.measurable.comp (M.measurable_Φ_ambient k))
  have hU_int : Integrable (U 0) M.μ := by
    simpa only [U, zero_add] using M.integrable_hessianG_integrand M.θ
  have hU_indep : Pairwise (Function.onFun (· ⟂ᵢ[M.μ] ·) U) := fun i j hij ↦ by
    let g : EuclideanSpace ℝ (Fin d) × ℝ → Matrix (Fin d) (Fin d) ℝ :=
      fun p ↦ logisticVar ⟪M.θ, p.1⟫ • outerSelf p.1
    have hg_meas : Measurable g :=
      (continuous_logisticVar.measurable.comp
        ((continuous_const.inner continuous_id :
          Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪M.θ, v⟫).measurable.comp
          measurable_fst)).smul
        (hcont_outer.measurable.comp measurable_fst)
    exact (M.pairwise_indep_pair hij).comp hg_meas hg_meas
  have hU_ident : ∀ k : ℕ, IdentDistrib (U k) (U 0) M.μ M.μ := fun k ↦ by
    let g : EuclideanSpace ℝ (Fin d) × ℝ → Matrix (Fin d) (Fin d) ℝ :=
      fun p ↦ logisticVar ⟪M.θ, p.1⟫ • outerSelf p.1
    have hg_meas : Measurable g :=
      (continuous_logisticVar.measurable.comp
        ((continuous_const.inner continuous_id :
          Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪M.θ, v⟫).measurable.comp
          measurable_fst)).smul
        (hcont_outer.measurable.comp measurable_fst)
    exact (M.identDistrib_pair k).comp hg_meas
  have hslln := ProbabilityTheory.strong_law_ae U hU_int hU_indep hU_ident
  have hU_exp : M.μ[U 0] = M.hessianG M.θ := by
    simp only [U, zero_add, hessianG_def]
  rw [hU_exp] at hslln
  filter_upwards [hslln, M.ae_tendsto_thetaHat hα hβ θ₀, M.ae_norm_Φ_le] with ω hlln hθ hφ_ae
  have hcesaro := Real.tendsto_inv_mul_sum_Icc_mul_zero_of_tendsto_zero_of_bdd
    (d := fun k ↦ if k = 0 then 0 else ‖thetaHat M α β θ₀ (k - 1) ω - M.θ‖)
    (z := fun _ ↦ (1 : ℝ))
    (by
      rw [← tendsto_add_atTop_iff_nat 1]
      simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] using tendsto_iff_norm_sub_tendsto_zero.mp hθ)
    ⟨1, fun _ ↦ by norm_num⟩
  simp only [mul_one] at hcesaro
  have hrem_zero : Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n,
        (stepWeightA M α β θ₀ (k - 1) ω - logisticVar ⟪M.θ, M.Φ k ω⟫) •
          outerSelf (M.Φ k ω))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using hcesaro.const_mul (M.d_Φ ^ 3 / (6 * Real.sqrt 3)))
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos)]
      calc (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.Icc 1 n,
              (stepWeightA M α β θ₀ (k - 1) ω - logisticVar ⟪M.θ, M.Φ k ω⟫) •
                outerSelf (M.Φ k ω)‖
          ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
              ‖(stepWeightA M α β θ₀ (k - 1) ω - logisticVar ⟪M.θ, M.Φ k ω⟫) •
                outerSelf (M.Φ k ω)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
              ((M.d_Φ ^ 3 / (6 * Real.sqrt 3)) *
                (if k = 0 then 0 else ‖thetaHat M α β θ₀ (k - 1) ω - M.θ‖)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_)
              (inv_nonneg.mpr hn_pos.le)
            have hk_ne : k ≠ 0 := by
              have := (Finset.mem_Icc.mp hk).1; omega
            rw [ite_eq_right hk_ne, norm_smul, Real.norm_eq_abs]
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
            simp only [stepWeightA_def]
            have hlv := abs_logisticVar_sub_le
              ⟪thetaHat M α β θ₀ j ω, M.Φ (j + 1) ω⟫ ⟪M.θ, M.Φ (j + 1) ω⟫
            rw [← inner_sub_left] at hlv
            have hcs : |⟪thetaHat M α β θ₀ j ω - M.θ, M.Φ (j + 1) ω⟫| ≤
                ‖thetaHat M α β θ₀ j ω - M.θ‖ * M.d_Φ :=
              (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (hφ_ae j) (norm_nonneg _))
            have houter : ‖outerSelf (M.Φ (j + 1) ω)‖ ≤ M.d_Φ ^ 2 :=
              (norm_outerSelf_le _).trans (pow_le_pow_left₀ (norm_nonneg _) (hφ_ae j) 2)
            calc |logisticVar ⟪thetaHat M α β θ₀ j ω, M.Φ (j + 1) ω⟫ -
                    logisticVar ⟪M.θ, M.Φ (j + 1) ω⟫| * ‖outerSelf (M.Φ (j + 1) ω)‖
                ≤ ((1 / (6 * Real.sqrt 3)) *
                    (‖thetaHat M α β θ₀ j ω - M.θ‖ * M.d_Φ)) * M.d_Φ ^ 2 :=
                  mul_le_mul (hlv.trans (mul_le_mul_of_nonneg_left hcs (by positivity)))
                    houter (norm_nonneg _)
                    (mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _) M.d_Φ_pos.le))
              _ = (M.d_Φ ^ 3 / (6 * Real.sqrt 3)) * ‖thetaHat M α β θ₀ j ω - M.θ‖ := by ring
        _ = (M.d_Φ ^ 3 / (6 * Real.sqrt 3)) * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
              (if k = 0 then 0 else ‖thetaHat M α β θ₀ (k - 1) ω - M.θ‖)) := by
            rw [← Finset.mul_sum]; ring
  have hcomb := hlln.add hrem_zero
  rw [add_zero] at hcomb
  refine hcomb.congr fun n ↦ ?_
  have hH_sum : (∑ j ∈ Finset.range n, U j ω) +
      ∑ k ∈ Finset.Icc 1 n,
        (stepWeightA M α β θ₀ (k - 1) ω - logisticVar ⟪M.θ, M.Φ k ω⟫) •
          outerSelf (M.Φ k ω) =
      (hsnaSeq M α β θ₀ n ω).matH := by
    induction n with
    | zero => simp [hsnaSeq_zero, hsnaInit_def]
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega),
        ← add_assoc, add_right_comm (∑ j ∈ Finset.range m, U j ω), ih]
      simp only [hsnaSeq_succ, hsnaStep_def, U, stepWeightA_def, logisticVar_def,
        thetaHat_def, Nat.add_sub_cancel]
      module
  simp only [avgH_def, ← smul_add, hH_sum]

/-- **Theorem 3.1 (`\label{hsna_th_convps_res2}`, part 2): almost sure convergence of
$\overline{\Sigma}_n$**: $\overline{\Sigma}_n \to \nabla^2 G(\theta)$ almost surely. -/
theorem ae_tendsto_avgSigma {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂M.μ, Tendsto (fun n ↦ avgSigma M α β θ₀ n ω) atTop (𝓝 (M.hessianG M.θ)) := by
  let V : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun k ω ↦
    (Real.sigmoid ⟪M.θ, M.Φ (k + 1) ω⟫ - M.Y (k + 1) ω) ^ 2 • outerSelf (M.Φ (k + 1) ω)
  have hcont_outer : Continuous
      (outerSelf : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :=
    continuous_matrix fun i j ↦
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
        ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))
  have hV_int : Integrable (V 0) M.μ := by
    have h1 : StronglyMeasurable (fun ω ↦ ⟪M.θ, M.Φ 1 ω⟫) :=
      stronglyMeasurable_const.inner (M.stronglyMeasurable_Φ_ambient 0)
    have h2 : StronglyMeasurable (fun ω ↦ Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫) :=
      (by fun_prop : Continuous Real.sigmoid).comp_stronglyMeasurable h1
    refine Integrable.of_bound
      (((h2.sub (M.stronglyMeasurable_Y_ambient 0)).pow 2).smul
        (hcont_outer.comp_stronglyMeasurable
          (M.stronglyMeasurable_Φ_ambient 0))).aestronglyMeasurable
      (4 * M.d_Φ ^ 2) ?_
    filter_upwards [M.norm_Φ_le] with ω hω
    dsimp only [V, zero_add]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hy := M.Y_mem_Icc 0 ω
    have habs : |Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫ - M.Y 1 ω| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [Real.sigmoid_pos ⟪M.θ, M.Φ 1 ω⟫,
        Real.sigmoid_lt_one ⟪M.θ, M.Φ 1 ω⟫, hy.1, hy.2]
    have hsq : (Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫ - M.Y 1 ω) ^ 2 ≤ 4 := by
      rw [← sq_abs]
      exact (sq_le_sq' (by linarith [abs_nonneg (Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫ - M.Y 1 ω)])
        habs).trans (by norm_num)
    exact mul_le_mul hsq
      ((norm_outerSelf_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))
      (norm_nonneg _) zero_le_four
  let g : EuclideanSpace ℝ (Fin d) × ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun p ↦ (Real.sigmoid ⟪M.θ, p.1⟫ - p.2) ^ 2 • outerSelf p.1
  have hg_meas : Measurable g :=
    ((((by fun_prop : Continuous Real.sigmoid).measurable.comp
      ((continuous_const.inner continuous_id :
        Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪M.θ, v⟫).measurable.comp
        measurable_fst)).sub measurable_snd).pow_const 2).smul
      (hcont_outer.measurable.comp measurable_fst)
  have hV_indep : Pairwise (Function.onFun (· ⟂ᵢ[M.μ] ·) V) := fun i j hij ↦
    (M.pairwise_indep_pair hij).comp hg_meas hg_meas
  have hV_ident : ∀ k : ℕ, IdentDistrib (V k) (V 0) M.μ M.μ := fun k ↦
    (M.identDistrib_pair k).comp hg_meas
  have hslln := ProbabilityTheory.strong_law_ae V hV_int hV_indep hV_ident
  have hV_exp : M.μ[V 0] = M.hessianG M.θ := by
    rw [← M.sigmaMatrix_eq_hessianG_theta]
    rfl
  rw [hV_exp] at hslln
  filter_upwards [hslln, M.ae_tendsto_thetaHat hα hβ θ₀, M.ae_norm_Φ_le] with ω hlln hθ hφ_ae
  have hcesaro := Real.tendsto_inv_mul_sum_Icc_mul_zero_of_tendsto_zero_of_bdd
    (d := fun k ↦ if k = 0 then 0 else ‖thetaHat M α β θ₀ (k - 1) ω - M.θ‖)
    (z := fun _ ↦ (1 : ℝ))
    (by
      rw [← tendsto_add_atTop_iff_nat 1]
      simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] using tendsto_iff_norm_sub_tendsto_zero.mp hθ)
    ⟨1, fun _ ↦ by norm_num⟩
  simp only [mul_one] at hcesaro
  have hrem_zero : Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n,
        (stepWeightB M α β θ₀ (k - 1) ω -
          (Real.sigmoid ⟪M.θ, M.Φ k ω⟫ - M.Y k ω) ^ 2) • outerSelf (M.Φ k ω))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using hcesaro.const_mul (M.d_Φ ^ 3))
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos)]
      calc (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.Icc 1 n,
              (stepWeightB M α β θ₀ (k - 1) ω -
                (Real.sigmoid ⟪M.θ, M.Φ k ω⟫ - M.Y k ω) ^ 2) • outerSelf (M.Φ k ω)‖
          ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
              ‖(stepWeightB M α β θ₀ (k - 1) ω -
                (Real.sigmoid ⟪M.θ, M.Φ k ω⟫ - M.Y k ω) ^ 2) • outerSelf (M.Φ k ω)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
              (M.d_Φ ^ 3 * (if k = 0 then 0 else ‖thetaHat M α β θ₀ (k - 1) ω - M.θ‖)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_)
              (inv_nonneg.mpr hn_pos.le)
            have hk_ne : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
            rw [ite_eq_right hk_ne, norm_smul, Real.norm_eq_abs]
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
            simp only [Nat.succ_sub_succ_eq_sub, tsub_zero, stepWeightB_def]
            have hdiff_fac :
                (Real.sigmoid ⟪thetaHat M α β θ₀ j ω, M.Φ (j + 1) ω⟫ - M.Y (j + 1) ω) ^ 2 -
                  (Real.sigmoid ⟪M.θ, M.Φ (j + 1) ω⟫ - M.Y (j + 1) ω) ^ 2 =
                (Real.sigmoid ⟪thetaHat M α β θ₀ j ω, M.Φ (j + 1) ω⟫ -
                  Real.sigmoid ⟪M.θ, M.Φ (j + 1) ω⟫) *
                  ((Real.sigmoid ⟪thetaHat M α β θ₀ j ω, M.Φ (j + 1) ω⟫ - M.Y (j + 1) ω) +
                    (Real.sigmoid ⟪M.θ, M.Φ (j + 1) ω⟫ - M.Y (j + 1) ω)) := by ring
            have hsig_lip : |Real.sigmoid ⟪thetaHat M α β θ₀ j ω, M.Φ (j + 1) ω⟫ -
                Real.sigmoid ⟪M.θ, M.Φ (j + 1) ω⟫| ≤
                (1 / 4 : ℝ) * (‖thetaHat M α β θ₀ j ω - M.θ‖ * M.d_Φ) := by
              have h1 := abs_logisticLink_sub_le
                ⟪thetaHat M α β θ₀ j ω, M.Φ (j + 1) ω⟫ ⟪M.θ, M.Φ (j + 1) ω⟫
              rw [← inner_sub_left] at h1
              exact h1.trans (mul_le_mul_of_nonneg_left
                ((abs_real_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_left (hφ_ae j) (norm_nonneg _))) (by norm_num))
            have hy := M.Y_mem_Icc j ω
            have hsum_abs : |(Real.sigmoid ⟪thetaHat M α β θ₀ j ω, M.Φ (j + 1) ω⟫ - M.Y (j + 1) ω) +
                (Real.sigmoid ⟪M.θ, M.Φ (j + 1) ω⟫ - M.Y (j + 1) ω)| ≤ 4 := by
              rw [abs_le]
              constructor <;> linarith [Real.sigmoid_pos ⟪thetaHat M α β θ₀ j ω, M.Φ (j + 1) ω⟫,
                Real.sigmoid_lt_one ⟪thetaHat M α β θ₀ j ω, M.Φ (j + 1) ω⟫,
                Real.sigmoid_pos ⟪M.θ, M.Φ (j + 1) ω⟫,
                Real.sigmoid_lt_one ⟪M.θ, M.Φ (j + 1) ω⟫, hy.1, hy.2]
            have houter : ‖outerSelf (M.Φ (j + 1) ω)‖ ≤ M.d_Φ ^ 2 :=
              (norm_outerSelf_le _).trans (pow_le_pow_left₀ (norm_nonneg _) (hφ_ae j) 2)
            rw [hdiff_fac, abs_mul]
            have hnn1 : 0 ≤ (1 / 4 : ℝ) * (‖thetaHat M α β θ₀ j ω - M.θ‖ * M.d_Φ) :=
              mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) M.d_Φ_pos.le)
            calc |Real.sigmoid ⟪thetaHat M α β θ₀ j ω, M.Φ (j + 1) ω⟫ -
                    Real.sigmoid ⟪M.θ, M.Φ (j + 1) ω⟫| *
                  |(Real.sigmoid ⟪thetaHat M α β θ₀ j ω, M.Φ (j + 1) ω⟫ - M.Y (j + 1) ω) +
                    (Real.sigmoid ⟪M.θ, M.Φ (j + 1) ω⟫ - M.Y (j + 1) ω)| *
                  ‖outerSelf (M.Φ (j + 1) ω)‖
                ≤ (((1 / 4 : ℝ) * (‖thetaHat M α β θ₀ j ω - M.θ‖ * M.d_Φ)) * 4) * M.d_Φ ^ 2 :=
                  mul_le_mul (mul_le_mul hsig_lip hsum_abs (abs_nonneg _) hnn1)
                    houter (norm_nonneg _) (mul_nonneg hnn1 (by norm_num))
              _ = M.d_Φ ^ 3 * ‖thetaHat M α β θ₀ j ω - M.θ‖ := by ring
        _ = M.d_Φ ^ 3 * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
              (if k = 0 then 0 else ‖thetaHat M α β θ₀ (k - 1) ω - M.θ‖)) := by
            rw [← Finset.mul_sum]; ring
  have hcomb := hlln.add hrem_zero
  rw [add_zero] at hcomb
  refine hcomb.congr fun n ↦ ?_
  have hSig_sum : (∑ j ∈ Finset.range n, V j ω) +
      ∑ k ∈ Finset.Icc 1 n,
        (stepWeightB M α β θ₀ (k - 1) ω -
          (Real.sigmoid ⟪M.θ, M.Φ k ω⟫ - M.Y k ω) ^ 2) • outerSelf (M.Φ k ω) =
      (hsnaSeq M α β θ₀ n ω).matSigma := by
    induction n with
    | zero => simp [hsnaSeq_zero, hsnaInit_def]
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega),
        ← add_assoc, add_right_comm (∑ j ∈ Finset.range m, V j ω), ih]
      simp only [hsnaSeq_succ, hsnaStep_def, V, stepWeightB_def, thetaHat_def, Nat.add_sub_cancel]
      module
  simp only [avgSigma_def, ← smul_add, hSig_sum]

/-- **Theorem 3.1 (`\label{hsna_th_convps_res3}`, part 1): almost sure convergence of
$\overline{S}_n$**: $\overline{S}_n \to (\alpha + \beta)\nabla^2 G(\theta)$ almost surely. -/
theorem ae_tendsto_avgS {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂M.μ, Tendsto (fun n ↦ avgS M α β θ₀ n ω) atTop (𝓝 ((α + β) • M.hessianG M.θ)) := by
  filter_upwards [M.ae_tendsto_avgH hα hβ θ₀, M.ae_tendsto_avgSigma hα hβ θ₀] with ω hH hSig
  have h1 := (hH.const_smul α).add (hSig.const_smul β)
  rw [← add_smul] at h1
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) atTop (𝓝 0) := by
    simpa only [zero_smul] using hinv.smul_const (1 : Matrix (Fin d) (Fin d) ℝ)
  have hcomb := h1.add h0
  rw [add_zero] at hcomb
  have hmatS_decomp : ∀ k : ℕ,
      matS M α β θ₀ k ω =
        1 + α • (hsnaSeq M α β θ₀ k ω).matH + β • (hsnaSeq M α β θ₀ k ω).matSigma := by
    intro k
    induction k with
    | zero => simp [matS_def, hsnaSeq_zero, hsnaInit_def]
    | succ j ih =>
      simp only [hsnaSeq_succ, hsnaStep_def, matS_def] at ih ⊢
      rw [ih]
      module
  refine hcomb.congr fun n ↦ ?_
  simp only [avgS_def, avgH_def, avgSigma_def, hmatS_decomp]
  module

/-- **Theorem 3.1 (`\label{hsna_th_convps_res3}`, Equation (12)): almost sure convergence of
$\overline{S}_n^{-1}$**:
$\overline{S}_n^{-1} \to (\alpha + \beta)^{-1} (\nabla^2 G(\theta))^{-1}$ almost surely. -/
theorem ae_tendsto_avgSInv {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂M.μ, Tendsto (fun n ↦ avgSInv M α β θ₀ n ω) atTop
      (𝓝 ((α + β)⁻¹ • (M.hessianG M.θ)⁻¹)) := by
  have hab_pos : 0 < α + β := by linarith
  have hS_pd : ((α + β) • M.hessianG M.θ).PosDef := M.hessianG_θ_posDef.smul hab_pos
  filter_upwards [M.ae_tendsto_avgS hα hβ θ₀] with ω hS
  have hinv_lim := hS_pd.tendsto_inv hS
  have heq_target : ((α + β) • M.hessianG M.θ)⁻¹ = (α + β)⁻¹ • (M.hessianG M.θ)⁻¹ := by
    refine Matrix.inv_eq_right_inv (A := (α + β) • M.hessianG M.θ) ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hab_pos.ne', one_smul,
      Matrix.mul_nonsing_inv (M.hessianG M.θ) (Ne.isUnit M.hessianG_θ_posDef.det_pos.ne')]
  rw [heq_target] at hinv_lim
  refine hinv_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : avgS M α β θ₀ n ω * avgSInv M α β θ₀ n ω = 1 := by
    simp only [avgS_def, avgSInv_def, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, matS_mul_matSInv M θ₀ hα hβ.le n ω]
    have h1 : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn_ne
    rw [h1, one_smul]
  exact Matrix.inv_eq_right_inv hmul

/-- **Theorem 3.1 (Complete Almost Sure Convergence Theorem)**
(`main.tex`, Section 3, Theorem 3.1, `\label{hsna_th_convps}`):
under Assumptions 2.1 and 2.2, for any $\alpha \ge 0$, $\beta > 0$, and $\theta_0 \in \mathbb{R}^d$,
almost surely:
1. $\widehat{\theta}_n \to \theta$,
2. $\overline{H}_n \to \nabla^2 G(\theta)$ and $\overline{\Sigma}_n \to \nabla^2 G(\theta)$,
3. $\overline{S}_n \to (\alpha + \beta)\nabla^2 G(\theta)$ and
   $\overline{S}_n^{-1} \to (\alpha + \beta)^{-1}(\nabla^2 G(\theta))^{-1}$. -/
theorem hsna_th_convps {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂M.μ,
      Tendsto (fun n ↦ thetaHat M α β θ₀ n ω) atTop (𝓝 M.θ) ∧
      Tendsto (fun n ↦ avgH M α β θ₀ n ω) atTop (𝓝 (M.hessianG M.θ)) ∧
      Tendsto (fun n ↦ avgSigma M α β θ₀ n ω) atTop (𝓝 (M.hessianG M.θ)) ∧
      Tendsto (fun n ↦ avgS M α β θ₀ n ω) atTop (𝓝 ((α + β) • M.hessianG M.θ)) ∧
      Tendsto (fun n ↦ avgSInv M α β θ₀ n ω) atTop
        (𝓝 ((α + β)⁻¹ • (M.hessianG M.θ)⁻¹)) := by
  filter_upwards [M.ae_tendsto_thetaHat hα hβ θ₀, M.ae_tendsto_avgH hα hβ θ₀,
    M.ae_tendsto_avgSigma hα hβ θ₀, M.ae_tendsto_avgS hα hβ θ₀,
    M.ae_tendsto_avgSInv hα hβ θ₀] with ω h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

end LogisticRegressionModel

end Papers.arxiv_2512_01790

end
