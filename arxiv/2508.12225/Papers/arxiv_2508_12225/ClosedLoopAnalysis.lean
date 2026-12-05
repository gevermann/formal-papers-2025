module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad T. Shahab, "Adaptive Control with Set-Point Tracking and Linear-like Closed-loop Behavior",
arXiv:2508.12225 (v1), https://arxiv.org/abs/2508.12225v1. Original paper copyright (c) 2025 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2508_12225.ClosedLoopDynamics

import PaperLib.Optimization.Control.DiscreteLyapunov.Kreisselmeier
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Large-Regressor Closed-Loop Analysis (Proposition 2)

This module formalizes Section IV and its Appendix proof from Mohamad T. Shahab, *"Adaptive Control
with Set-Point Tracking and Linear-like Closed-loop Behavior"* (`arXiv:2508.12225v1`):

1. **Cauchy–Schwarz perturbation and parameter-variation bounds (`sum_norm_perturbationMatrix_le`,
   `sum_norm_closedLoopAuxMatrix_sub_le`)**: the cumulative perturbation norm bound
   `\eqref{delta_3}` and cumulative closed-loop matrix variation bound `\eqref{Ak_2}` on intervals
   where $\|\psi(j)\|^2 \ge \mu$.
2. **Small-relative-disturbance exponential decay (`good_interval_decay`)**: on any subinterval
   $[k_i, k_{i+1})$ where $\|\psi(j)\|^2 \ge \mu$ and
   $|\overline{w}(j)|^2 / \|\psi(j)\|^2 < \mathfrak{v}$, Kreisselmeier's LTV stability theorem
   (`Dynamics.kreisselmeier_discreteTransition_bound`) yields
   $\|\psi(t)\| \le \overline{\gamma} \lambda^{t - \tau} \|\psi(\tau)\|$ (`\eqref{case2_prop}`).
3. **Proposition 2 (`prop_2_large_regressor_bound`)**:
   combining the small-disturbance regime $S_{\mathsf{good}}$ and the disturbance-dominated regime
   $S_{\mathsf{bad}}$ on any interval $[\underline{t}, \overline{t}] \subset [t_0, \infty)$ where
   $\|\psi(t)\|^2 \ge \mu$ for all $t \in [\underline{t}, \overline{t})$ gives
   $\|\psi(t)\| \le c \lambda^{t - \underline{t}} \|\psi(\underline{t})\| +
   \sum_{j=\underline{t}}^{t-1} c \lambda^{t - j - 1} |\overline{w}(j)|$.

## Main declarations

- `Papers.arxiv_2508_12225.sum_norm_perturbationMatrix_le`.
- `Papers.arxiv_2508_12225.sum_norm_closedLoopAuxMatrix_sub_le`.
- `Papers.arxiv_2508_12225.prop_2_large_regressor_bound`.

## Source correspondence

- `cdc25_pp_arxiv_v1.tex` (`arXiv:2508.12225v1`):
  - Section IV (`\label{lemma_main}`, lines 1070–1112):
    `prop_2_large_regressor_bound`.
  - Appendix (`\label{delta_3}`, lines 1572–1944):
    `sum_norm_perturbationMatrix_le`, `sum_norm_closedLoopAuxMatrix_sub_le`,
    `good_interval_decay`, `prop_2_large_regressor_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2508_12225

/-! ### 1. Cauchy–Schwarz Cumulative Perturbation and Matrix-Variation Bounds -/

section CumulativeBounds

private lemma norm_pos_of_sq_ge {d : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : μ ≤ ‖v‖ ^ 2) : 0 < ‖v‖ := by
  have hsq : 0 < ‖v‖ ^ 2 := hμ.trans_le hv
  by_contra hle
  push Not at hle
  have h0 : ‖v‖ = 0 := le_antisymm hle (norm_nonneg _)
  rw [h0, sq, mul_zero] at hsq
  exact lt_irrefl 0 hsq

private lemma sum_abs_div_le_sqrt_mul_sqrt (e w_norm : ℤ → ℝ) {τ t : ℤ} (hτt : τ ≤ t)
    (hw : ∀ j ∈ Finset.Ico τ t, 0 < w_norm j) :
    ∑ j ∈ Finset.Ico τ t, |e (j + 1)| / w_norm j ≤
      (∑ j ∈ Finset.Ico τ t, e (j + 1) ^ 2 / w_norm j ^ 2) ^ ((1 : ℝ) / 2) *
        ((t - τ : ℤ) : ℝ) ^ ((1 : ℝ) / 2) := by
  set s := Finset.Ico τ t
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun j ↦ |e (j + 1)| / w_norm j) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
  have hcard : (s.card : ℝ) = ((t - τ : ℤ) : ℝ) := by
    have hc : s.card = (t - τ).toNat := by simp [s]
    rw [hc]
    exact_mod_cast (show ((t - τ).toNat : ℤ) = t - τ by omega)
  have hsq_eq : (∑ j ∈ s, (|e (j + 1)| / w_norm j) ^ 2) =
      ∑ j ∈ s, e (j + 1) ^ 2 / w_norm j ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_pow, sq_abs]
  rw [hcard, hsq_eq] at hcs
  have hsum_nonneg : 0 ≤ ∑ j ∈ s, |e (j + 1)| / w_norm j :=
    Finset.sum_nonneg fun j hj ↦ div_nonneg (abs_nonneg _) (hw j hj).le
  have hsq_nonneg : 0 ≤ ∑ j ∈ s, e (j + 1) ^ 2 / w_norm j ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hsq_nonneg]
  exact (Real.sqrt_sq hsum_nonneg).symm.trans_le (Real.sqrt_le_sqrt hcs)

/-- Cumulative perturbation matrix bound: when $\|\psi(j)\|^2 \ge \mu > 0$ on
$[\underline{t}, \overline{t})$, for all $\overline{t} \ge t \ge \tau \ge \underline{t}$,
$\sum_{j=\tau}^{t-1} \|\Xi(j)\| \le
\left(\sum_{j=\tau}^{t-1} \frac{e(j+1)^2}{\|\psi(j)\|^2}\right)^{1/2} (t - \tau)^{1/2}$. -/
theorem sum_norm_perturbationMatrix_le {d : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (eNext : ℤ → ℝ) (ψ : ℤ → EuclideanSpace ℝ (Fin d))
    {t_low t_high τ t : ℤ}
    (hlarge : ∀ j ∈ Finset.Ico t_low t_high, μ ≤ ‖ψ j‖ ^ 2)
    (hτ : t_low ≤ τ) (hτt : τ ≤ t) (ht : t ≤ t_high) :
    ∑ j ∈ Finset.Ico τ t, ‖perturbationMatrix (eNext (j + 1)) (ψ j)‖ ≤
      (∑ j ∈ Finset.Ico τ t, eNext (j + 1) ^ 2 / ‖ψ j‖ ^ 2) ^ ((1 : ℝ) / 2) *
        ((t - τ : ℤ) : ℝ) ^ ((1 : ℝ) / 2) := by
  have hw_pos : ∀ j ∈ Finset.Ico τ t, 0 < ‖ψ j‖ := fun j hj ↦
    norm_pos_of_sq_ge hμ (hlarge j (Finset.mem_Ico.mpr
      ⟨hτ.trans (Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2.trans_le ht⟩))
  have hterm : ∑ j ∈ Finset.Ico τ t, ‖perturbationMatrix (eNext (j + 1)) (ψ j)‖ ≤
      ∑ j ∈ Finset.Ico τ t, |eNext (j + 1)| / ‖ψ j‖ := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    exact norm_perturbationMatrix_le (eNext (j + 1)) (norm_ne_zero_iff.mp (hw_pos j hj).ne')
  exact hterm.trans (sum_abs_div_le_sqrt_mul_sqrt eNext (fun j ↦ ‖ψ j‖) hτt hw_pos)

/-- Cumulative closed-loop matrix variation bound: when $\|\psi(j)\|^2 \ge \mu > 0$ on
$[\underline{t}, \overline{t})$, for all $\overline{t} \ge t \ge \tau \ge \underline{t}$,
$\sum_{j=\tau}^{t-1} \|\mathcal{A}_{\hat{\theta}(j+1)} - \mathcal{A}_{\hat{\theta}(j)}\| \le
(1 + \overline{K}) \left(\sum_{j=\tau}^{t-1} \frac{e(j+1)^2}{\|\psi(j)\|^2}\right)^{1/2}
(t - \tau)^{1/2}$. -/
theorem sum_norm_closedLoopAuxMatrix_sub_le {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    {hNe : S.Nonempty} {hComp : IsCompact S} {hConv : Convex ℝ S}
    {aStar : Fin (2 * n + 1) → ℝ} {μ r : ℝ} (hμ : 0 < μ) {t₀ : ℤ}
    {θ : EuclideanSpace ℝ (Fin (2 * n))}
    {θ₀ : EuclideanSpace ℝ (Fin (2 * n + 1))} (hθ₀ : θ₀ ∈ auxParamSet n S)
    {y u w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hcl : IsClosedLoopTrajectory n S hNe hComp hConv aStar μ r t₀ θ θ₀ y u w θHat)
    {K_bar : ℝ} (hK_pos : 0 < K_bar)
    (hK : ∀ θ₁ ∈ auxParamSet n S, ∀ θ₂ ∈ auxParamSet n S,
      ‖closedLoopAuxMatrix n aStar θ₁ - closedLoopAuxMatrix n aStar θ₂‖ ≤
        (1 + K_bar) * ‖θ₁ - θ₂‖)
    {t_low t_high τ t : ℤ} (ht_low : t₀ ≤ t_low)
    (hlarge : ∀ j ∈ Finset.Ico t_low t_high, μ ≤ ‖regressorVec n r y u j‖ ^ 2)
    (hτ : t_low ≤ τ) (hτt : τ ≤ t) (ht : t ≤ t_high) :
    ∑ j ∈ Finset.Ico τ t,
      ‖closedLoopAuxMatrix n aStar (θHat (j + 1)) - closedLoopAuxMatrix n aStar (θHat j)‖ ≤
        (1 + K_bar) *
          (∑ j ∈ Finset.Ico τ t,
            predictionError (trackingError r y (j + 1)) (regressorVec n r y u j) (θHat j) ^ 2 /
              ‖regressorVec n r y u j‖ ^ 2) ^ ((1 : ℝ) / 2) *
          ((t - τ : ℤ) : ℝ) ^ ((1 : ℝ) / 2) := by
  let ψ := regressorVec n r y u
  let eNext := fun k : ℤ ↦ predictionError (trackingError r y k) (ψ (k - 1)) (θHat (k - 1))
  have hw_pos : ∀ j ∈ Finset.Ico τ t, 0 < ‖ψ j‖ := fun j hj ↦
    norm_pos_of_sq_ge hμ (hlarge j (Finset.mem_Ico.mpr
      ⟨hτ.trans (Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2.trans_le ht⟩))
  have h1K : 0 ≤ 1 + K_bar := by linarith
  have hterm : ∑ j ∈ Finset.Ico τ t,
      ‖closedLoopAuxMatrix n aStar (θHat (j + 1)) - closedLoopAuxMatrix n aStar (θHat j)‖ ≤
      (1 + K_bar) * ∑ j ∈ Finset.Ico τ t, |eNext (j + 1)| / ‖ψ j‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_mem : j ∈ Finset.Ico t_low t_high :=
      Finset.mem_Ico.mpr ⟨hτ.trans (Finset.mem_Ico.mp hj).1,
        (Finset.mem_Ico.mp hj).2.trans_le ht⟩
    have hj_t₀ : t₀ ≤ j := ht_low.trans (Finset.mem_Ico.mp hj_mem).1
    have hθj : θHat j ∈ auxParamSet n S := hcl.θHat_mem_auxParamSet hθ₀ hj_t₀
    have hθj1 : θHat (j + 1) ∈ auxParamSet n S :=
      hcl.θHat_mem_auxParamSet hθ₀ (by omega)
    have hlip := hK (θHat (j + 1)) hθj1 (θHat j) hθj
    have hest := estimator_step_norm_le_of_le_norm_sq (hNe.image _)
      (isCompact_auxParamSet hComp) (convex_auxParamSet hConv) hμ
      (trackingError r y (j + 1)) (ψ j) (θHat j) hθj (hlarge j hj_mem)
    have hcl_u := (isClosedLoopTrajectory_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hcl
    have hstep_eq : θHat (j + 1) =
        estimatorStep (liftParam n '' S) (hNe.image _) (isCompact_auxParamSet hComp)
          (convex_auxParamSet hConv) μ (trackingError r y (j + 1)) (ψ j) (θHat j) :=
      hcl_u.2.2.1 j hj_t₀
    rw [← hstep_eq] at hest
    have heq_e : predictionError (trackingError r y (j + 1)) (ψ j) (θHat j) = eNext (j + 1) := by
      dsimp [eNext]
      have hsub : j + 1 - 1 = j := by omega
      rw [hsub]
    rw [heq_e] at hest
    exact hlip.trans (mul_le_mul_of_nonneg_left hest h1K)
  calc ∑ j ∈ Finset.Ico τ t,
        ‖closedLoopAuxMatrix n aStar (θHat (j + 1)) - closedLoopAuxMatrix n aStar (θHat j)‖
      ≤ (1 + K_bar) * ∑ j ∈ Finset.Ico τ t, |eNext (j + 1)| / ‖ψ j‖ := hterm
    _ ≤ (1 + K_bar) *
          ((∑ j ∈ Finset.Ico τ t, eNext (j + 1) ^ 2 / ‖ψ j‖ ^ 2) ^ ((1 : ℝ) / 2) *
            ((t - τ : ℤ) : ℝ) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left
          (sum_abs_div_le_sqrt_mul_sqrt eNext (fun j ↦ ‖ψ j‖) hτt hw_pos) h1K
    _ = (1 + K_bar) *
          (∑ j ∈ Finset.Ico τ t,
            predictionError (trackingError r y (j + 1)) (regressorVec n r y u j) (θHat j) ^ 2 /
              ‖regressorVec n r y u j‖ ^ 2) ^ ((1 : ℝ) / 2) *
          ((t - τ : ℤ) : ℝ) ^ ((1 : ℝ) / 2) := by
        simp only [eNext, add_sub_cancel_right]
        ring

end CumulativeBounds

/-! ### 2. Small-Relative-Disturbance Exponential Decay and Proposition 2 -/

section Proposition2

private noncomputable def kreisselmeierStepCount (c_bar lam₁ lam : ℝ) : ℕ :=
  Nat.floor (Real.log c_bar / (Real.log lam - Real.log lam₁)) + 1

private noncomputable def smallDisturbanceThresh (c_bar K_bar lam₁ lam : ℝ) : ℝ :=
  let N := kreisselmeierStepCount c_bar lam₁ lam
  ((lam / c_bar ^ ((N : ℝ)⁻¹) - lam₁) / (4 * c_bar * ((N : ℝ) * (1 + K_bar) + 1))) ^ 2

private lemma kreisselmeierStepCount_pos (c_bar lam₁ lam : ℝ) :
    0 < kreisselmeierStepCount c_bar lam₁ lam :=
  Nat.succ_pos _

private lemma rpow_inv_stepCount_mul_lt {c_bar lam₁ lam : ℝ}
    (hc : 1 < c_bar) (hlam₁_pos : 0 < lam₁) (hlam₁_lt : lam₁ < lam) :
    c_bar ^ ((kreisselmeierStepCount c_bar lam₁ lam : ℝ)⁻¹) * lam₁ < lam := by
  let N := kreisselmeierStepCount c_bar lam₁ lam
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast kreisselmeierStepCount_pos c_bar lam₁ lam
  have hlogc_pos : 0 < Real.log c_bar := Real.log_pos hc
  have hlog_diff_pos : 0 < Real.log lam - Real.log lam₁ :=
    sub_pos.mpr (Real.log_lt_log hlam₁_pos hlam₁_lt)
  have hfloor : Real.log c_bar / (Real.log lam - Real.log lam₁) < (N : ℝ) := by
    dsimp [N, kreisselmeierStepCount]
    push_cast
    exact Nat.lt_floor_add_one _
  have hmul : Real.log c_bar < (N : ℝ) * (Real.log lam - Real.log lam₁) :=
    (div_lt_iff₀ hlog_diff_pos).mp hfloor
  have hdiv : (N : ℝ)⁻¹ * Real.log c_bar < Real.log lam - Real.log lam₁ := by
    rw [inv_mul_eq_div, div_lt_iff₀' hN_pos]
    exact hmul
  have hlog_sum : Real.log (c_bar ^ ((N : ℝ)⁻¹) * lam₁) < Real.log lam := by
    have hc_pos : 0 < c_bar := zero_lt_one.trans hc
    rw [Real.log_mul (Real.rpow_pos_of_pos hc_pos _).ne' hlam₁_pos.ne',
      Real.log_rpow hc_pos]
    linarith
  exact (Real.log_lt_log_iff
    (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hc) _) hlam₁_pos)
    (hlam₁_pos.trans hlam₁_lt)).mp hlog_sum

private lemma smallDisturbanceThresh_pos {c_bar K_bar lam₁ lam : ℝ}
    (hc : 1 < c_bar) (hK : 0 < K_bar) (hlam₁_pos : 0 < lam₁) (hlam₁_lt : lam₁ < lam) :
    0 < smallDisturbanceThresh c_bar K_bar lam₁ lam := by
  let N := kreisselmeierStepCount c_bar lam₁ lam
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast kreisselmeierStepCount_pos c_bar lam₁ lam
  have hcr_pos : 0 < c_bar ^ ((N : ℝ)⁻¹) :=
    Real.rpow_pos_of_pos (zero_lt_one.trans hc) _
  have hnum_pos : 0 < lam / c_bar ^ ((N : ℝ)⁻¹) - lam₁ :=
    sub_pos.mpr ((lt_div_iff₀ hcr_pos).mpr
      (by simpa [mul_comm] using rpow_inv_stepCount_mul_lt hc hlam₁_pos hlam₁_lt))
  have hden_pos : 0 < 4 * c_bar * ((N : ℝ) * (1 + K_bar) + 1) := by positivity
  dsimp [smallDisturbanceThresh]
  exact sq_pos_of_pos (div_pos hnum_pos hden_pos)

private lemma kreisselmeier_rate_cond {c_bar K_bar lam₁ lam : ℝ}
    (hc : 1 < c_bar) (hK : 0 < K_bar) (hlam₁_pos : 0 < lam₁) (hlam₁_lt : lam₁ < lam) :
    let N := kreisselmeierStepCount c_bar lam₁ lam
    let v := smallDisturbanceThresh c_bar K_bar lam₁ lam
    (1 + K_bar) * Real.sqrt (8 * v) + Real.sqrt (8 * v) / (N : ℝ) <
      (lam / c_bar ^ ((N : ℝ)⁻¹) - lam₁) / ((N : ℝ) * c_bar) := by
  intro N v
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast kreisselmeierStepCount_pos c_bar lam₁ lam
  have hcr_pos : 0 < c_bar ^ ((N : ℝ)⁻¹) :=
    Real.rpow_pos_of_pos (zero_lt_one.trans hc) _
  have hnum_pos : 0 < lam / c_bar ^ ((N : ℝ)⁻¹) - lam₁ :=
    sub_pos.mpr ((lt_div_iff₀ hcr_pos).mpr
      (by simpa [mul_comm] using rpow_inv_stepCount_mul_lt hc hlam₁_pos hlam₁_lt))
  have hden_pos : 0 < 4 * c_bar * ((N : ℝ) * (1 + K_bar) + 1) := by positivity
  have hfrac_nonneg :
      0 ≤ (lam / c_bar ^ ((N : ℝ)⁻¹) - lam₁) / (4 * c_bar * ((N : ℝ) * (1 + K_bar) + 1)) :=
    div_nonneg hnum_pos.le hden_pos.le
  have hsqrt8v : Real.sqrt (8 * v) =
      Real.sqrt 8 *
        ((lam / c_bar ^ ((N : ℝ)⁻¹) - lam₁) / (4 * c_bar * ((N : ℝ) * (1 + K_bar) + 1))) := by
    dsimp [v, smallDisturbanceThresh]
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hfrac_nonneg]
  have hsqrt8_lt : Real.sqrt 8 < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hNc_pos : 0 < (N : ℝ) * c_bar := by positivity
  rw [lt_div_iff₀ hNc_pos]
  calc ((1 + K_bar) * Real.sqrt (8 * v) + Real.sqrt (8 * v) / (N : ℝ)) * ((N : ℝ) * c_bar)
      = c_bar * ((N : ℝ) * (1 + K_bar) + 1) * Real.sqrt (8 * v) := by
        field_simp [hN_pos.ne']
    _ = (Real.sqrt 8 / 4) * (lam / c_bar ^ ((N : ℝ)⁻¹) - lam₁) := by
        rw [hsqrt8v]
        field_simp [hden_pos.ne']
    _ < 1 * (lam / c_bar ^ ((N : ℝ)⁻¹) - lam₁) :=
        mul_lt_mul_of_pos_right ((div_lt_one (by norm_num)).mpr hsqrt8_lt) hnum_pos
    _ = lam / c_bar ^ ((N : ℝ)⁻¹) - lam₁ := one_mul _

private lemma sqrt_lyapunov_sum_mul_dt_le {s_bar v : ℝ} (hs : 0 ≤ s_bar) (hv : 0 ≤ v)
    {t τ : ℤ} (hτt : τ ≤ t) {S_sum : ℝ}
    (hS_le : S_sum ≤ 4 * s_bar ^ 2 + 8 * v * ((t - τ : ℤ) : ℝ)) :
    S_sum ^ ((1 : ℝ) / 2) * ((t - τ : ℤ) : ℝ) ^ ((1 : ℝ) / 2) ≤
      2 * s_bar * ((t - τ : ℤ) : ℝ) ^ ((1 : ℝ) / 2) +
        Real.sqrt (8 * v) * ((t - τ : ℤ) : ℝ) := by
  have hdt_nonneg : (0 : ℝ) ≤ ((t - τ : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ t - τ by omega)
  have h1 : Real.sqrt S_sum ≤ Real.sqrt (4 * s_bar ^ 2 + 8 * v * ((t - τ : ℤ) : ℝ)) :=
    Real.sqrt_le_sqrt hS_le
  have h2 : Real.sqrt (4 * s_bar ^ 2 + 8 * v * ((t - τ : ℤ) : ℝ)) ≤
      Real.sqrt (4 * s_bar ^ 2) + Real.sqrt (8 * v * ((t - τ : ℤ) : ℝ)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [add_pow_two, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hprod : 0 ≤ 2 * Real.sqrt (4 * s_bar ^ 2) * Real.sqrt (8 * v * ((t - τ : ℤ) : ℝ)) := by
      positivity
    linarith
  have h3 : Real.sqrt (4 * s_bar ^ 2) = 2 * s_bar := by
    rw [show 4 * s_bar ^ 2 = (2 * s_bar) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have h4 : Real.sqrt (8 * v * ((t - τ : ℤ) : ℝ)) =
      Real.sqrt (8 * v) * Real.sqrt ((t - τ : ℤ) : ℝ) :=
    Real.sqrt_mul (by linarith) _
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  calc Real.sqrt S_sum * Real.sqrt ((t - τ : ℤ) : ℝ)
      ≤ (2 * s_bar + Real.sqrt (8 * v) * Real.sqrt ((t - τ : ℤ) : ℝ)) *
          Real.sqrt ((t - τ : ℤ) : ℝ) :=
        mul_le_mul_of_nonneg_right (h1.trans (h2.trans (by rw [h3, h4]))) (Real.sqrt_nonneg _)
    _ = 2 * s_bar * Real.sqrt ((t - τ : ℤ) : ℝ) +
          Real.sqrt (8 * v) * (Real.sqrt ((t - τ : ℤ) : ℝ) * Real.sqrt ((t - τ : ℤ) : ℝ)) := by
        ring
    _ = 2 * s_bar * Real.sqrt ((t - τ : ℤ) : ℝ) + Real.sqrt (8 * v) * ((t - τ : ℤ) : ℝ) := by
        rw [Real.mul_self_sqrt hdt_nonneg]

private lemma good_interval_decay {n : ℕ} (hn : 0 < n)
    {S : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    {hNe : S.Nonempty} {hComp : IsCompact S} {hConv : Convex ℝ S}
    {aStar : Fin (2 * n + 1) → ℝ} {μ r : ℝ} (hμ : 0 < μ) {t₀ : ℤ}
    {θ : EuclideanSpace ℝ (Fin (2 * n))} (hθ : θ ∈ S)
    {θ₀ : EuclideanSpace ℝ (Fin (2 * n + 1))} (hθ₀ : θ₀ ∈ auxParamSet n S)
    {y u w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hcl : IsPlantClosedLoopTrajectory n S hNe hComp hConv aStar μ r t₀ θ θ₀ y u w θHat)
    {lam₁ lam s_bar K_bar c_bar : ℝ}
    (hlam₁_pos : 0 < lam₁) (hlam₁_lt : lam₁ < lam) (hlam_lt : lam < 1)
    (hs_pos : 0 < s_bar)
    (hs : ∀ θ₁ ∈ auxParamSet n S, ∀ θ₂ ∈ auxParamSet n S, ‖θ₁ - θ₂‖ ≤ s_bar)
    (hK_pos : 0 < K_bar)
    (hK : ∀ θ₁ ∈ auxParamSet n S, ∀ θ₂ ∈ auxParamSet n S,
      ‖closedLoopAuxMatrix n aStar θ₁ - closedLoopAuxMatrix n aStar θ₂‖ ≤
        (1 + K_bar) * ‖θ₁ - θ₂‖)
    (hc_gt : 1 < c_bar)
    (hc : ∀ θstar ∈ auxParamSet n S, ∀ k : ℕ,
      ‖closedLoopAuxMatrix n aStar θstar ^ k‖ ≤ c_bar * lam₁ ^ k)
    {k_start k_end : ℤ} (hk_start : t₀ ≤ k_start) (hk_le : k_start ≤ k_end)
    (hlarge : ∀ j ∈ Finset.Ico k_start k_end, μ ≤ ‖regressorVec n r y u j‖ ^ 2)
    (hgood : ∀ j ∈ Finset.Ico k_start k_end,
      diffDisturbance w j ^ 2 / ‖regressorVec n r y u j‖ ^ 2 <
        smallDisturbanceThresh c_bar K_bar lam₁ lam)
    {τ t : ℤ} (hτ : k_start ≤ τ) (hτt : τ ≤ t) (ht : t ≤ k_end) :
    ‖regressorVec n r y u t‖ ≤
      max 1 (Dynamics.kreisselmeierGainBound lam₁ c_bar 0 (2 * s_bar * (1 + K_bar))
        ((1 + K_bar) * Real.sqrt (8 * smallDisturbanceThresh c_bar K_bar lam₁ lam))
        0 (2 * s_bar) (Real.sqrt (8 * smallDisturbanceThresh c_bar K_bar lam₁ lam))
        lam (kreisselmeierStepCount c_bar lam₁ lam)) *
        lam ^ (t - τ) * ‖regressorVec n r y u τ‖ := by
  let γ_bar := max 1 (Dynamics.kreisselmeierGainBound lam₁ c_bar 0 (2 * s_bar * (1 + K_bar))
    ((1 + K_bar) * Real.sqrt (8 * smallDisturbanceThresh c_bar K_bar lam₁ lam))
    0 (2 * s_bar) (Real.sqrt (8 * smallDisturbanceThresh c_bar K_bar lam₁ lam))
    lam (kreisselmeierStepCount c_bar lam₁ lam))
  by_cases hkeq : k_start = k_end
  · have hτeq : τ = t := by omega
    subst hτeq
    simp only [sub_self, zpow_zero, mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 _)
  · have hk_lt : k_start < k_end := lt_of_le_of_ne hk_le hkeq
    have hcl_u := (isPlantClosedLoopTrajectory_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hcl
    have hcl_c := hcl.to_isClosedLoopTrajectory
    let ψ := regressorVec n r y u
    let eNext := fun k : ℤ ↦ predictionError (trackingError r y k) (ψ (k - 1)) (θHat (k - 1))
    let N := kreisselmeierStepCount c_bar lam₁ lam
    let v := smallDisturbanceThresh c_bar K_bar lam₁ lam
    have hv_pos : 0 < v := smallDisturbanceThresh_pos hc_gt hK_pos hlam₁_pos hlam₁_lt
    let α₁ : ℝ := 2 * s_bar * (1 + K_bar)
    let α₂ : ℝ := (1 + K_bar) * Real.sqrt (8 * v)
    let β₁ : ℝ := 2 * s_bar
    let β₂ : ℝ := Real.sqrt (8 * v)
    let A_ext : ℤ → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ := fun k ↦
      if k < k_start then closedLoopAuxMatrix n aStar (θHat k_start)
      else if k < k_end then closedLoopAuxMatrix n aStar (θHat k)
      else closedLoopAuxMatrix n aStar (θHat (k_end - 1))
    let Δ_ext : ℤ → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ := fun k ↦
      if k_start ≤ k ∧ k < k_end then perturbationMatrix (eNext (k + 1)) (ψ k) else 0
    have hA_mem : ∀ k : ℤ, ∃ θstar ∈ auxParamSet n S,
        A_ext k = closedLoopAuxMatrix n aStar θstar := by
      intro k
      dsimp only [A_ext]
      by_cases h1 : k < k_start
      · simp only [h1, ↓reduceIte]
        exact ⟨θHat k_start, hcl_c.θHat_mem_auxParamSet hθ₀ hk_start, rfl⟩
      · simp only [h1, ↓reduceIte]
        by_cases h2 : k < k_end
        · simp only [h2, ↓reduceIte]
          exact ⟨θHat k, hcl_c.θHat_mem_auxParamSet hθ₀ (by omega), rfl⟩
        · simp only [h2, ↓reduceIte]
          exact ⟨θHat (k_end - 1), hcl_c.θHat_mem_auxParamSet hθ₀ (by omega), rfl⟩
    have hA_pow : ∀ k ≥ k_start, ∀ m : ℕ, ‖A_ext k ^ m‖ ≤ c_bar * lam₁ ^ m := by
      intro k _ m
      obtain ⟨θstar, hθstar, hEq⟩ := hA_mem k
      rw [hEq]
      exact hc θstar hθstar m
    have hE_sum_bound : ∀ t' τ' : ℤ, k_start ≤ τ' → τ' ≤ t' → t' ≤ k_end →
        ∑ j ∈ Finset.Ico τ' t', eNext (j + 1) ^ 2 / ‖ψ j‖ ^ 2 ≤
          4 * s_bar ^ 2 + 8 * v * ((t' - τ' : ℤ) : ℝ) := by
      intro t' τ' hτ'_lo hτ't' ht'_hi
      have hlyap := estimator_large_regressor_lyapunov_bound (hNe.image _)
        (isCompact_auxParamSet hComp) (convex_auxParamSet hConv)
        (⟨θ, hθ, rfl⟩ : liftParam n θ ∈ auxParamSet n S) hμ t₀
        (trackingError r y) (diffDisturbance w) ψ θHat
        (fun j _ ↦ auxOutput_eq_inner_regressor hn hcl_u.1 r j)
        (fun j hj ↦ hcl_u.2.2.1 j hj)
        hk_start hlarge hτ'_lo hτ't' ht'_hi
      have hdiff_le : ‖paramError (θHat τ') (liftParam n θ)‖ ^ 2 ≤ s_bar ^ 2 := by
        have hn_le := hs (θHat τ') (hcl_c.θHat_mem_auxParamSet hθ₀ (hk_start.trans hτ'_lo))
          (liftParam n θ) ⟨θ, hθ, rfl⟩
        exact pow_le_pow_left₀ (norm_nonneg _) hn_le 2
      have hsum_split : (∑ j ∈ Finset.Ico τ' t',
          (-(1 / 4 : ℝ) *
              (predictionError (trackingError r y (j + 1)) (ψ j) (θHat j) ^ 2 / ‖ψ j‖ ^ 2) +
            2 * diffDisturbance w j ^ 2 / ‖ψ j‖ ^ 2)) =
          -(1 / 4 : ℝ) * (∑ j ∈ Finset.Ico τ' t', eNext (j + 1) ^ 2 / ‖ψ j‖ ^ 2) +
            2 * (∑ j ∈ Finset.Ico τ' t', diffDisturbance w j ^ 2 / ‖ψ j‖ ^ 2) := by
        have h1 : (∑ j ∈ Finset.Ico τ' t',
            (-(1 / 4 : ℝ) *
              (predictionError (trackingError r y (j + 1)) (ψ j) (θHat j) ^ 2 / ‖ψ j‖ ^ 2))) =
            -(1 / 4 : ℝ) * ∑ j ∈ Finset.Ico τ' t', eNext (j + 1) ^ 2 / ‖ψ j‖ ^ 2 := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [eNext]
          have hsub : j + 1 - 1 = j := by omega
          rw [hsub]
        have h2 : (∑ j ∈ Finset.Ico τ' t', 2 * diffDisturbance w j ^ 2 / ‖ψ j‖ ^ 2) =
            2 * ∑ j ∈ Finset.Ico τ' t', diffDisturbance w j ^ 2 / ‖ψ j‖ ^ 2 := by
          simp_rw [mul_div_assoc]
          rw [← Finset.mul_sum]
        rw [Finset.sum_add_distrib, h1, h2]
      have hw_sum : ∑ j ∈ Finset.Ico τ' t', diffDisturbance w j ^ 2 / ‖ψ j‖ ^ 2 ≤
          v * ((t' - τ' : ℤ) : ℝ) := by
        calc ∑ j ∈ Finset.Ico τ' t', diffDisturbance w j ^ 2 / ‖ψ j‖ ^ 2
            ≤ ∑ _j ∈ Finset.Ico τ' t', v := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj_mem : j ∈ Finset.Ico k_start k_end :=
                Finset.mem_Ico.mpr ⟨hτ'_lo.trans (Finset.mem_Ico.mp hj).1,
                  (Finset.mem_Ico.mp hj).2.trans_le ht'_hi⟩
              exact (hgood j hj_mem).le
          _ = v * ((t' - τ' : ℤ) : ℝ) := by
              have hc : (Finset.Ico τ' t').card = (t' - τ').toNat := by simp
              rw [Finset.sum_const, nsmul_eq_mul, hc, mul_comm]
              congr 1
              exact_mod_cast (show ((t' - τ').toNat : ℤ) = t' - τ' by omega)
      rw [hsum_split] at hlyap
      have h0 : (0 : ℝ) ≤ ‖paramError (θHat t') (liftParam n θ)‖ ^ 2 := sq_nonneg _
      linarith
    have hA_var_on : ∀ t' τ' : ℤ, k_start ≤ τ' → τ' ≤ t' → t' ≤ k_end →
        ∑ k ∈ Finset.Ico τ' t', ‖A_ext (k + 1) - A_ext k‖ ≤
          α₁ * ((t' - τ' : ℤ) : ℝ) ^ ((1 : ℝ) / 2) + α₂ * ((t' - τ' : ℤ) : ℝ) := by
      intro t' τ' hτ'_lo hτ't' ht'_hi
      have hterm : ∑ k ∈ Finset.Ico τ' t', ‖A_ext (k + 1) - A_ext k‖ ≤
          ∑ k ∈ Finset.Ico τ' t',
            ‖closedLoopAuxMatrix n aStar (θHat (k + 1)) -
              closedLoopAuxMatrix n aStar (θHat k)‖ := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_lo : k_start ≤ k := hτ'_lo.trans (Finset.mem_Ico.mp hk).1
        have hk_hi : k < k_end := (Finset.mem_Ico.mp hk).2.trans_le ht'_hi
        have hnot1 : ¬ k < k_start := by omega
        have hnot2 : ¬ k + 1 < k_start := by omega
        have hAk : A_ext k = closedLoopAuxMatrix n aStar (θHat k) := by
          dsimp only [A_ext]
          simp only [hnot1, hk_hi, ↓reduceIte]
        by_cases hk1 : k + 1 < k_end
        · have hAk1 : A_ext (k + 1) = closedLoopAuxMatrix n aStar (θHat (k + 1)) := by
            dsimp only [A_ext]
            simp only [hnot2, hk1, ↓reduceIte]
          rw [hAk1, hAk]
        · have heq_k : k = k_end - 1 := by omega
          have hAk1 : A_ext (k + 1) = closedLoopAuxMatrix n aStar (θHat (k_end - 1)) := by
            dsimp only [A_ext]
            simp only [hnot2, hk1, ↓reduceIte]
          rw [hAk1, hAk, heq_k, sub_self, norm_zero]
          exact norm_nonneg _
      have hcs := sum_norm_closedLoopAuxMatrix_sub_le hμ hθ₀ hcl_c hK_pos hK hk_start hlarge
        hτ'_lo hτ't' ht'_hi
      have hE := hE_sum_bound t' τ' hτ'_lo hτ't' ht'_hi
      have hE' : (∑ j ∈ Finset.Ico τ' t',
          predictionError (trackingError r y (j + 1)) (ψ j) (θHat j) ^ 2 / ‖ψ j‖ ^ 2) ≤
          4 * s_bar ^ 2 + 8 * v * ((t' - τ' : ℤ) : ℝ) := by
        have hsum_eq : (∑ j ∈ Finset.Ico τ' t',
            predictionError (trackingError r y (j + 1)) (ψ j) (θHat j) ^ 2 / ‖ψ j‖ ^ 2) =
            ∑ j ∈ Finset.Ico τ' t', eNext (j + 1) ^ 2 / ‖ψ j‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [eNext]
          have hsub : j + 1 - 1 = j := by omega
          rw [hsub]
        rw [hsum_eq]
        exact hE
      have hsqrt := sqrt_lyapunov_sum_mul_dt_le hs_pos.le hv_pos.le hτ't' hE'
      calc ∑ k ∈ Finset.Ico τ' t', ‖A_ext (k + 1) - A_ext k‖
          ≤ (1 + K_bar) *
              ((∑ j ∈ Finset.Ico τ' t',
                predictionError (trackingError r y (j + 1)) (ψ j) (θHat j) ^ 2 / ‖ψ j‖ ^ 2) ^
                  ((1 : ℝ) / 2) *
                ((t' - τ' : ℤ) : ℝ) ^ ((1 : ℝ) / 2)) := by
            simpa [mul_assoc] using hterm.trans hcs
        _ ≤ (1 + K_bar) *
              (2 * s_bar * ((t' - τ' : ℤ) : ℝ) ^ ((1 : ℝ) / 2) +
                Real.sqrt (8 * v) * ((t' - τ' : ℤ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt (by linarith)
        _ = α₁ * ((t' - τ' : ℤ) : ℝ) ^ ((1 : ℝ) / 2) + α₂ * ((t' - τ' : ℤ) : ℝ) := by
            dsimp [α₁, α₂]
            ring
    have hA_var : ∀ t' τ' : ℤ, k_start ≤ τ' → τ' < t' →
        ∑ k ∈ Finset.Ico τ' t', ‖A_ext (k + 1) - A_ext k‖ ≤
          0 + α₁ * ((t' - τ' : ℤ) : ℝ) ^ ((1 : ℝ) / 2) + α₂ * ((t' - τ' : ℤ) : ℝ) := by
      intro t' τ' hτ'_lo hτ't'
      rw [zero_add]
      by_cases ht'_hi : t' ≤ k_end
      · exact hA_var_on t' τ' hτ'_lo hτ't'.le ht'_hi
      · push Not at ht'_hi
        by_cases hτ'_ge : k_end ≤ τ'
        · have hzero : ∑ k ∈ Finset.Ico τ' t', ‖A_ext (k + 1) - A_ext k‖ = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hk_lo := (Finset.mem_Ico.mp hk).1
            have hk1 : ¬ k < k_start := by omega
            have hk2 : ¬ k < k_end := by omega
            have hk3 : ¬ k + 1 < k_start := by omega
            have hk4 : ¬ k + 1 < k_end := by omega
            dsimp only [A_ext]
            simp only [hk1, hk2, hk3, hk4, ↓reduceIte, sub_self, norm_zero]
          rw [hzero]
          have hdt : (0 : ℝ) ≤ ((t' - τ' : ℤ) : ℝ) := by
            exact_mod_cast (show (0 : ℤ) ≤ t' - τ' by omega)
          exact add_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hdt _))
            (mul_nonneg (by positivity) hdt)
        · push Not at hτ'_ge
          have hIco_u : Finset.Ico τ' t' = Finset.Ico τ' k_end ∪ Finset.Ico k_end t' :=
            (Finset.Ico_union_Ico_eq_Ico hτ'_ge.le ht'_hi.le).symm
          have hIco_d : Disjoint (Finset.Ico τ' k_end) (Finset.Ico k_end t') :=
            Finset.Ico_disjoint_Ico_consecutive τ' k_end t'
          rw [hIco_u, Finset.sum_union hIco_d]
          have htail : ∑ k ∈ Finset.Ico k_end t', ‖A_ext (k + 1) - A_ext k‖ = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hk_lo := (Finset.mem_Ico.mp hk).1
            have hk1 : ¬ k < k_start := by omega
            have hk2 : ¬ k < k_end := by omega
            have hk3 : ¬ k + 1 < k_start := by omega
            have hk4 : ¬ k + 1 < k_end := by omega
            dsimp only [A_ext]
            simp only [hk1, hk2, hk3, hk4, ↓reduceIte, sub_self, norm_zero]
          rw [htail, add_zero]
          have hdt_le : ((k_end - τ' : ℤ) : ℝ) ≤ ((t' - τ' : ℤ) : ℝ) := by
            exact_mod_cast (show k_end - τ' ≤ t' - τ' by omega)
          have hdt0 : (0 : ℝ) ≤ ((k_end - τ' : ℤ) : ℝ) := by
            exact_mod_cast (show (0 : ℤ) ≤ k_end - τ' by omega)
          calc ∑ k ∈ Finset.Ico τ' k_end, ‖A_ext (k + 1) - A_ext k‖
              ≤ α₁ * ((k_end - τ' : ℤ) : ℝ) ^ ((1 : ℝ) / 2) +
                  α₂ * ((k_end - τ' : ℤ) : ℝ) := hA_var_on k_end τ' hτ'_lo hτ'_ge.le le_rfl
            _ ≤ α₁ * ((t' - τ' : ℤ) : ℝ) ^ ((1 : ℝ) / 2) + α₂ * ((t' - τ' : ℤ) : ℝ) := by
                gcongr
    have hΔ_sum_on : ∀ t' τ' : ℤ, k_start ≤ τ' → τ' ≤ t' → t' ≤ k_end →
        ∑ k ∈ Finset.Ico τ' t', ‖Δ_ext k‖ ≤
          β₁ * ((t' - τ' : ℤ) : ℝ) ^ ((1 : ℝ) / 2) + β₂ * ((t' - τ' : ℤ) : ℝ) := by
      intro t' τ' hτ'_lo hτ't' ht'_hi
      have hterm : ∑ k ∈ Finset.Ico τ' t', ‖Δ_ext k‖ =
          ∑ k ∈ Finset.Ico τ' t', ‖perturbationMatrix (eNext (k + 1)) (ψ k)‖ := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_lo : k_start ≤ k := hτ'_lo.trans (Finset.mem_Ico.mp hk).1
        have hk_hi : k < k_end := (Finset.mem_Ico.mp hk).2.trans_le ht'_hi
        dsimp only [Δ_ext]
        simp only [hk_lo, hk_hi, and_self, ↓reduceIte]
      rw [hterm]
      have hcs := sum_norm_perturbationMatrix_le hμ eNext ψ hlarge hτ'_lo hτ't' ht'_hi
      have hE := hE_sum_bound t' τ' hτ'_lo hτ't' ht'_hi
      exact hcs.trans (sqrt_lyapunov_sum_mul_dt_le hs_pos.le hv_pos.le hτ't' hE)
    have hΔ_sum : ∀ t' τ' : ℤ, k_start ≤ τ' → τ' < t' →
        ∑ k ∈ Finset.Ico τ' t', ‖Δ_ext k‖ ≤
          0 + β₁ * ((t' - τ' : ℤ) : ℝ) ^ ((1 : ℝ) / 2) + β₂ * ((t' - τ' : ℤ) : ℝ) := by
      intro t' τ' hτ'_lo hτ't'
      rw [zero_add]
      by_cases ht'_hi : t' ≤ k_end
      · exact hΔ_sum_on t' τ' hτ'_lo hτ't'.le ht'_hi
      · push Not at ht'_hi
        by_cases hτ'_ge : k_end ≤ τ'
        · have hzero : ∑ k ∈ Finset.Ico τ' t', ‖Δ_ext k‖ = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hk_lo := (Finset.mem_Ico.mp hk).1
            have hnot : ¬ (k_start ≤ k ∧ k < k_end) := by omega
            dsimp only [Δ_ext]
            simp only [hnot, ↓reduceIte, norm_zero]
          rw [hzero]
          have hdt : (0 : ℝ) ≤ ((t' - τ' : ℤ) : ℝ) := by
            exact_mod_cast (show (0 : ℤ) ≤ t' - τ' by omega)
          exact add_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hdt _))
            (mul_nonneg (by positivity) hdt)
        · push Not at hτ'_ge
          have hIco_u : Finset.Ico τ' t' = Finset.Ico τ' k_end ∪ Finset.Ico k_end t' :=
            (Finset.Ico_union_Ico_eq_Ico hτ'_ge.le ht'_hi.le).symm
          have hIco_d : Disjoint (Finset.Ico τ' k_end) (Finset.Ico k_end t') :=
            Finset.Ico_disjoint_Ico_consecutive τ' k_end t'
          rw [hIco_u, Finset.sum_union hIco_d]
          have htail : ∑ k ∈ Finset.Ico k_end t', ‖Δ_ext k‖ = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hk_lo := (Finset.mem_Ico.mp hk).1
            have hnot : ¬ (k_start ≤ k ∧ k < k_end) := by omega
            dsimp only [Δ_ext]
            simp only [hnot, ↓reduceIte, norm_zero]
          rw [htail, add_zero]
          have hdt_le : ((k_end - τ' : ℤ) : ℝ) ≤ ((t' - τ' : ℤ) : ℝ) := by
            exact_mod_cast (show k_end - τ' ≤ t' - τ' by omega)
          have hdt0 : (0 : ℝ) ≤ ((k_end - τ' : ℤ) : ℝ) := by
            exact_mod_cast (show (0 : ℤ) ≤ k_end - τ' by omega)
          calc ∑ k ∈ Finset.Ico τ' k_end, ‖Δ_ext k‖
              ≤ β₁ * ((k_end - τ' : ℤ) : ℝ) ^ ((1 : ℝ) / 2) +
                  β₂ * ((k_end - τ' : ℤ) : ℝ) := hΔ_sum_on k_end τ' hτ'_lo hτ'_ge.le le_rfl
            _ ≤ β₁ * ((t' - τ' : ℤ) : ℝ) ^ ((1 : ℝ) / 2) + β₂ * ((t' - τ' : ℤ) : ℝ) := by
                gcongr
    have hkreiss := Dynamics.kreisselmeier_discreteTransition_bound A_ext Δ_ext k_start
      ⟨hlam₁_pos, hlam₁_lt.trans hlam_lt⟩ hc_gt
      le_rfl (by positivity) (by positivity)
      le_rfl (by positivity) (by positivity)
      hA_pow hA_var hΔ_sum ⟨hlam₁_lt, hlam_lt⟩ (kreisselmeierStepCount_pos c_bar lam₁ lam)
      (kreisselmeier_rate_cond hc_gt hK_pos hlam₁_pos hlam₁_lt)
      hτ hτt
    have htraj : (ψ t).ofLp =
        Dynamics.discreteTransition (fun k ↦ A_ext k + Δ_ext k) t τ *ᵥ (ψ τ).ofLp := by
      have hrec : ∀ m : ℕ, τ + (m : ℤ) ≤ k_end →
          (ψ (τ + m)).ofLp =
            Dynamics.discreteTransition (fun k ↦ A_ext k + Δ_ext k) (τ + m) τ *ᵥ (ψ τ).ofLp := by
        intro m
        induction m with
        | zero =>
          intro _
          simp
        | succ m ih =>
          intro hm_hi
          have hm_le : τ ≤ τ + (m : ℤ) := by omega
          have hm_lt : τ + (m : ℤ) < k_end := by omega
          have hm_ge : k_start ≤ τ + (m : ℤ) := by omega
          have hnot1 : ¬ τ + (m : ℤ) < k_start := by omega
          have heq_succ : τ + ((m + 1 : ℕ) : ℤ) = (τ + (m : ℤ)) + 1 := by omega
          rw [heq_succ, Dynamics.discreteTransition_succ _ hm_le, ← Matrix.mulVec_mulVec,
            ← ih (by omega), Matrix.add_mulVec]
          have hAk : A_ext (τ + (m : ℤ)) = closedLoopAuxMatrix n aStar (θHat (τ + (m : ℤ))) := by
            dsimp only [A_ext]
            simp only [hnot1, hm_lt, ↓reduceIte]
          have hΔk : Δ_ext (τ + (m : ℤ)) =
              perturbationMatrix (eNext ((τ + (m : ℤ)) + 1)) (ψ (τ + (m : ℤ))) := by
            dsimp only [Δ_ext]
            simp only [hm_ge, hm_lt, and_self, ↓reduceIte]
          have hψ_ne : ψ (τ + (m : ℤ)) ≠ 0 := by
            have hsq := hlarge (τ + (m : ℤ)) (Finset.mem_Ico.mpr ⟨hm_ge, hm_lt⟩)
            exact norm_ne_zero_iff.mp (norm_pos_of_sq_ge hμ hsq).ne'
          rw [hAk, hΔk, perturbationMatrix_mulVec _ hψ_ne]
          have heq_e : eNext ((τ + (m : ℤ)) + 1) =
              predictionError (trackingError r y ((τ + (m : ℤ)) + 1))
                (ψ (τ + (m : ℤ))) (θHat (τ + (m : ℤ))) := by
            dsimp [eNext]
            have hsub : (τ + (m : ℤ)) + 1 - 1 = τ + (m : ℤ) := by omega
            rw [hsub]
          rw [heq_e]
          exact closedLoopPsi_succ_eq_add_single hcl_c (hk_start.trans hm_ge)
      have ht_eq : t = τ + ((t - τ).toNat : ℤ) := by omega
      rw [ht_eq]
      exact hrec (t - τ).toNat (by omega)
    have hnorm_traj : ‖ψ t‖ ≤
        ‖Dynamics.discreteTransition (fun k ↦ A_ext k + Δ_ext k) t τ‖ * ‖ψ τ‖ := by
      have hvec_eq : ψ t = WithLp.toLp 2
          (Dynamics.discreteTransition (fun k ↦ A_ext k + Δ_ext k) t τ *ᵥ (ψ τ).ofLp) := by
        ext i
        exact congr_fun htraj i
      rw [hvec_eq, Matrix.cstar_norm_def,
        ← Matrix.toEuclideanCLM_toLp
          (Dynamics.discreteTransition (fun k ↦ A_ext k + Δ_ext k) t τ) (ψ τ).ofLp]
      exact ContinuousLinearMap.le_opNorm
        (Matrix.toEuclideanCLM (n := Fin (2 * n + 1)) (𝕜 := ℝ)
          (Dynamics.discreteTransition (fun k ↦ A_ext k + Δ_ext k) t τ)) (ψ τ)
    calc ‖ψ t‖
        ≤ ‖Dynamics.discreteTransition (fun k ↦ A_ext k + Δ_ext k) t τ‖ * ‖ψ τ‖ := hnorm_traj
      _ ≤ (Dynamics.kreisselmeierGainBound lam₁ c_bar 0 α₁ α₂ 0 β₁ β₂ lam N * lam ^ (t - τ)) *
            ‖ψ τ‖ :=
          mul_le_mul_of_nonneg_right hkreiss (norm_nonneg _)
      _ ≤ γ_bar * lam ^ (t - τ) * ‖ψ τ‖ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) _)
              (zpow_nonneg (hlam₁_pos.trans hlam₁_lt).le _))
            (norm_nonneg _)

/-- Large-regressor closed-loop bound: when `S` is admissible with nonzero static gain and
$\mathbf{A}^*(z^{-1})$ has root radius $\underline{\lambda}$, for every
$\lambda \in (\underline{\lambda}, 1)$ there exists a constant $c > 0$ depending only on
$(n, \mathcal{S}, \mathbf{A}^*, \lambda)$ such that for every bi-infinite closed-loop trajectory
and every interval $[\underline{t}, \overline{t}] \subset [t_0, \infty)$ satisfying
$\|\psi(t)\|^2 \ge \mu$ for all $t \in [\underline{t}, \overline{t})$,
$$\|\psi(t)\| \le c \lambda^{t - \underline{t}} \|\psi(\underline{t})\| +
\sum_{j=\underline{t}}^{t-1} c \lambda^{t - j - 1} |\overline{w}(j)|,
\quad t \in [\underline{t}, \overline{t}].$$ -/
theorem prop_2_large_regressor_bound {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (hS₁ : IsAdmissibleParamSet n S) (hS₂ : HasNonzeroStaticGain n S)
    {aStar : Fin (2 * n + 1) → ℝ}
    {lam : ℝ} (hlam_gt : underlineLambda n aStar < lam) (hlam_lt : lam < 1) :
    ∃ c > 0, ∀ (t₀ : ℤ)
      (θ : EuclideanSpace ℝ (Fin (2 * n))) (hθ : θ ∈ S)
      (θ₀ : EuclideanSpace ℝ (Fin (2 * n + 1))), θ₀ ∈ auxParamSet n S →
      ∀ (μ : ℝ), 0 < μ → ∀ (r : ℝ)
      (y u w : ℤ → ℝ) (θHat : ℤ → EuclideanSpace ℝ (Fin (2 * n + 1))),
      IsPlantClosedLoopTrajectory n S ⟨θ, hθ⟩ hS₁.2.1 hS₁.1 aStar μ r t₀ θ θ₀ y u w θHat →
      ∀ (t_low t_high : ℤ), t₀ ≤ t_low →
      (∀ j ∈ Finset.Ico t_low t_high, μ ≤ ‖regressorVec n r y u j‖ ^ 2) →
      ∀ t : ℤ, t_low ≤ t → t ≤ t_high →
      ‖regressorVec n r y u t‖ ≤
        c * lam ^ (t - t_low) * ‖regressorVec n r y u t_low‖ +
          ∑ j ∈ Finset.Ico t_low t, c * lam ^ (t - j - 1) * |diffDisturbance w j| := by
  classical
  let lam₁ : ℝ := (underlineLambda n aStar + lam) / 2
  have hlam₁_gt : underlineLambda n aStar < lam₁ := by dsimp [lam₁]; linarith
  have hlam₁_lt : lam₁ < lam := by dsimp [lam₁]; linarith
  have hlam₁_lt_one : lam₁ < 1 := hlam₁_lt.trans hlam_lt
  have hlam₁_pos : 0 < lam₁ := (underlineLambda_nonneg n aStar).trans_lt hlam₁_gt
  have hlam_pos : 0 < lam := hlam₁_pos.trans hlam₁_lt
  obtain ⟨alpha_bar, halpha_pos, halpha⟩ := exists_closedLoopAuxNormBound hS₁ hS₂ aStar
  obtain ⟨s_bar, hs_pos, hs⟩ := exists_auxParamDiam hS₁.2.1
  obtain ⟨K_bar, hK_pos, hK⟩ := exists_closedLoopAuxLipBound hS₁ hS₂ aStar
  obtain ⟨c_bar, hc_gt, hc⟩ := exists_uniform_frozen_pow_bound hS₁ hS₂ hlam₁_gt hlam₁_lt_one
  let N := kreisselmeierStepCount c_bar lam₁ lam
  let v := smallDisturbanceThresh c_bar K_bar lam₁ lam
  have hv_pos : 0 < v := smallDisturbanceThresh_pos hc_gt hK_pos hlam₁_pos hlam₁_lt
  let γ_bar := max 1 (Dynamics.kreisselmeierGainBound lam₁ c_bar 0 (2 * s_bar * (1 + K_bar))
    ((1 + K_bar) * Real.sqrt (8 * v)) 0 (2 * s_bar) (Real.sqrt (8 * v)) lam N)
  let c : ℝ := γ_bar * ((alpha_bar + s_bar) / Real.sqrt v + 1)
  have hc_pos : 0 < c := by
    have hγ_pos : 0 < γ_bar := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hsqrt_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
    have hfac : 0 < (alpha_bar + s_bar) / Real.sqrt v + 1 := by positivity
    exact mul_pos hγ_pos hfac
  have hγ_le_c : γ_bar ≤ c := by
    have hγ_pos : 0 < γ_bar := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hsqrt_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
    have hfac : 1 ≤ (alpha_bar + s_bar) / Real.sqrt v + 1 :=
      le_add_of_nonneg_left (by positivity)
    exact le_mul_of_one_le_right hγ_pos.le hfac
  refine ⟨c, hc_pos, fun t₀ θ hθ θ₀ hθ₀ μ hμ r y u w θHat hcl t_low t_high ht_low hlarge
      t ht_lo ht_hi ↦ ?_⟩
  have hn : 0 < n := pos_of_nonempty_of_hasNonzeroStaticGain ⟨θ, hθ⟩ hS₂
  let ψ := regressorVec n r y u
  by_cases hteq : t = t_low
  · subst hteq
    simp only [sub_self, zpow_zero, mul_one, Finset.Ico_self, Finset.sum_empty, add_zero]
    exact le_mul_of_one_le_left (norm_nonneg _) ((le_max_left 1 _).trans hγ_le_c)
  · have ht_gt : t_low < t := lt_of_le_of_ne ht_lo (Ne.symm hteq)
    let D : ℕ := (t - t_low).toNat
    have hD_eq : t_low + (D : ℤ) = t := by dsimp [D]; omega
    let P : ℕ → Prop := fun m ↦
      ∀ j ∈ Finset.Ico (t_low + (m : ℤ)) t, diffDisturbance w j ^ 2 / ‖ψ j‖ ^ 2 < v
    have hexP : ∃ m : ℕ, P m := by
      refine ⟨D, fun j hj ↦ ?_⟩
      rw [hD_eq, Finset.Ico_self] at hj
      exact absurd hj (Finset.notMem_empty j)
    let m_star := Nat.find hexP
    have hm_star_P : P m_star := Nat.find_spec hexP
    have hm_star_le : m_star ≤ D := Nat.find_le (fun j hj ↦ by
      rw [hD_eq, Finset.Ico_self] at hj
      exact absurd hj (Finset.notMem_empty j))
    let k_star : ℤ := t_low + (m_star : ℤ)
    have hk_star_lo : t_low ≤ k_star := by dsimp [k_star]; omega
    have hk_star_hi : k_star ≤ t := by dsimp [k_star]; omega
    have hgood_tail := good_interval_decay hn hμ hθ hθ₀ hcl hlam₁_pos hlam₁_lt hlam_lt hs_pos hs
      hK_pos hK hc_gt hc (ht_low.trans hk_star_lo) hk_star_hi
      (fun j hj ↦ hlarge j (Finset.mem_Ico.mpr
        ⟨hk_star_lo.trans (Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2.trans_le ht_hi⟩))
      hm_star_P le_rfl hk_star_hi le_rfl
    have hsum_nonneg :
        0 ≤ ∑ j ∈ Finset.Ico t_low t, c * lam ^ (t - j - 1) * |diffDisturbance w j| :=
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg hc_pos.le (zpow_nonneg hlam_pos.le _)) (abs_nonneg _)
    by_cases hm0 : m_star = 0
    · have hk_eq : k_star = t_low := by dsimp [k_star]; omega
      rw [hk_eq] at hgood_tail
      calc ‖ψ t‖
          ≤ γ_bar * lam ^ (t - t_low) * ‖ψ t_low‖ := hgood_tail
        _ ≤ c * lam ^ (t - t_low) * ‖ψ t_low‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hγ_le_c (zpow_nonneg hlam_pos.le _)) (norm_nonneg _)
        _ ≤ c * lam ^ (t - t_low) * ‖ψ t_low‖ +
              ∑ j ∈ Finset.Ico t_low t, c * lam ^ (t - j - 1) * |diffDisturbance w j| :=
            le_add_of_nonneg_right hsum_nonneg
    · have hm_pos : 0 < m_star := Nat.pos_of_ne_zero hm0
      have hnot_prev : ¬ P (m_star - 1) := Nat.find_min hexP (Nat.sub_lt hm_pos zero_lt_one)
      let j₀ : ℤ := k_star - 1
      have hj₀_eq : t_low + ((m_star - 1 : ℕ) : ℤ) = j₀ := by dsimp [j₀, k_star]; omega
      have hj₀_bad : v ≤ diffDisturbance w j₀ ^ 2 / ‖ψ j₀‖ ^ 2 := by
        by_contra hlt_v
        push Not at hlt_v
        apply hnot_prev
        intro j hj
        rw [hj₀_eq, Finset.mem_Ico] at hj
        rcases eq_or_lt_of_le hj.1 with rfl | hgt
        · exact hlt_v
        · exact hm_star_P j (Finset.mem_Ico.mpr ⟨by dsimp [k_star, j₀] at hgt ⊢; omega, hj.2⟩)
      have hj₀_mem : j₀ ∈ Finset.Ico t_low t :=
        Finset.mem_Ico.mpr ⟨by dsimp [j₀, k_star]; omega, by dsimp [j₀, k_star]; omega⟩
      have hj₀_large : μ ≤ ‖ψ j₀‖ ^ 2 :=
        hlarge j₀ (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj₀_mem).1,
          (Finset.mem_Ico.mp hj₀_mem).2.trans_le ht_hi⟩)
      have hψj₀_pos : 0 < ‖ψ j₀‖ := norm_pos_of_sq_ge hμ hj₀_large
      have hbad_bd : ‖ψ j₀‖ ≤ (1 / Real.sqrt v) * |diffDisturbance w j₀| := by
        have hsqrt_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
        have hmul : v * ‖ψ j₀‖ ^ 2 ≤ diffDisturbance w j₀ ^ 2 :=
          (le_div_iff₀ (sq_pos_of_pos hψj₀_pos)).mp hj₀_bad
        have hsq_le : (Real.sqrt v * ‖ψ j₀‖) ^ 2 ≤ |diffDisturbance w j₀| ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hv_pos.le, sq_abs]
          exact hmul
        have h1 : Real.sqrt v * ‖ψ j₀‖ ≤ |diffDisturbance w j₀| := by
          have hs1 := Real.sqrt_le_sqrt hsq_le
          rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (abs_nonneg _)] at hs1
          exact hs1
        rw [one_div, inv_mul_eq_div, le_div_iff₀' hsqrt_pos]
        exact h1
      have hcrude := norm_regressorVec_succ_le hn hθ hθ₀ hcl halpha hs
        (ht_low.trans (Finset.mem_Ico.mp hj₀_mem).1)
      have hj₀_succ : j₀ + 1 = k_star := by dsimp [j₀]; omega
      rw [hj₀_succ] at hcrude
      have hk_star_bd : ‖ψ k_star‖ ≤
          ((alpha_bar + s_bar) / Real.sqrt v + 1) * |diffDisturbance w j₀| := by
        calc ‖ψ k_star‖
            ≤ (alpha_bar + s_bar) * ‖ψ j₀‖ + |diffDisturbance w j₀| := hcrude
          _ ≤ (alpha_bar + s_bar) * ((1 / Real.sqrt v) * |diffDisturbance w j₀|) +
                |diffDisturbance w j₀| := by
              gcongr
          _ = ((alpha_bar + s_bar) / Real.sqrt v + 1) * |diffDisturbance w j₀| := by ring
      have hexp_eq : t - k_star = t - j₀ - 1 := by dsimp [j₀]; omega
      have ht_bd : ‖ψ t‖ ≤ c * lam ^ (t - j₀ - 1) * |diffDisturbance w j₀| := by
        calc ‖ψ t‖
            ≤ γ_bar * lam ^ (t - k_star) * ‖ψ k_star‖ := hgood_tail
          _ ≤ γ_bar * lam ^ (t - k_star) *
                (((alpha_bar + s_bar) / Real.sqrt v + 1) * |diffDisturbance w j₀|) :=
              mul_le_mul_of_nonneg_left hk_star_bd
                (mul_nonneg (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).le
                  (zpow_nonneg hlam_pos.le _))
          _ = c * lam ^ (t - j₀ - 1) * |diffDisturbance w j₀| := by
              dsimp [c]
              rw [hexp_eq]
              ring
      have hsingle := Finset.single_le_sum
        (f := fun j ↦ c * lam ^ (t - j - 1) * |diffDisturbance w j|)
        (fun j _ ↦ mul_nonneg (mul_nonneg hc_pos.le (zpow_nonneg hlam_pos.le _)) (abs_nonneg _))
        hj₀_mem
      have hterm0_nonneg : 0 ≤ c * lam ^ (t - t_low) * ‖ψ t_low‖ :=
        mul_nonneg (mul_nonneg hc_pos.le (zpow_nonneg hlam_pos.le _)) (norm_nonneg _)
      linarith

end Proposition2

end Papers.arxiv_2508_12225
