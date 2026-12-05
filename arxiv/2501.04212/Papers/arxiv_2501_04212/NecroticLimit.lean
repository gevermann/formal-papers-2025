module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junde Wu, Hao Xu, Yuehong Zhuang, "Analysis
   of a nonlinear free boundary problem modeling the radial growth of two-layer tumors",
   arXiv:2501.04212, https://arxiv.org/abs/2501.04212v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04212.AuxStationary

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Convergence of the Two-Layer Steady State to the Necrotic Limit (Theorem 4.3)

Formalizes the quiescent-core gradient/profile uniform bound `quiescentProfile_sub_ge_bound`, the
exact identification of `(1.1)` stationary solutions `(σ_{s,h}, ρ_{s,h}, R_{s,h})` with the
auxiliary shooting family `(4.3)` at `K_h = Φ_h(ρ_{s,h}) / ρ_{s,h}`, non-vacuity of the small-`‖h‖`
regime (`exists_conditionA1_quiescentNorm_lt`), the strict sandwich `R_s(K) < R_{s,h} < R_nec`,
and Theorem 4.3 (`\label{thm4.3}`, `main.tex` L1859–1908) proving `R_{s,h} → R_nec`,
`ρ_{s,h} → ρ_nec`, uniform convergence `σ_{s,h} → σ_nec` on `[0, T]`, and pointwise convergence on
`[0, +∞)` as `‖h‖ → 0⁺` for `arXiv:2501.04212v1`.

## Source correspondence

- `main.tex`, Section 4 (`\label{thm4.3}`, lines 1859–1908).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff NNReal Interval

namespace Papers.arxiv_2501_04212

/-! ### 1. Uniform Quiescent-Core Bound and Auxiliary Identification -/

private lemma hat_lt_bar_of_star' {f g : ℝ → ℝ} {σ₀ σHat σTilde σBar ν : ℝ}
    (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σHat σTilde ν) (h_star : criticalNutrient f g σ₀ σHat < σBar) :
    σ₀ < σHat ∧ σHat < σTilde ∧ σHat < σBar ∧ σ₀ < σBar :=
  have h0Hat := hA3.sigma0_lt_sigmaQ
  have hHatTilde := hA3.sigmaQ_lt_sigmaTilde
  have hHatBar := hHatTilde.trans ((sigmaTilde_lt_criticalNutrient hf hA2 h0Hat hHatTilde).trans
    h_star)
  ⟨h0Hat, hHatTilde, hHatBar, h0Hat.trans hHatBar⟩

/-- Uniform quiescent-core estimate on `[0, ρ]`: under `(A1)`, `σ₀ < σ_Q`, and `0 < ρ`,
`σ_Q - (ρ² / 6) h(σ_Q) ≤ V(r, ρ) ≤ σ_Q` for all `r ∈ [0, ρ]`. -/
theorem quiescentProfile_sub_ge_bound {f h : ℝ → ℝ} {σ₀ σQ ρ r : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) (hr : r ∈ Icc 0 ρ) :
    σQ - (ρ ^ 2 / 6) * h σQ ≤ quiescentProfile h σ₀ σQ ρ r ∧
      quiescentProfile h σ₀ σQ ρ r ≤ σQ := by
  refine ⟨?_, quiescentProfile_le_sigmaQ hA1 hQ hρ r hr⟩
  set V := quiescentProfile h σ₀ σQ ρ
  have hc2 := contDiff_two_quiescentProfile hA1 hQ hρ
  have hderiv_le : ∀ s ∈ Icc r ρ, deriv V s ≤ (1 / 3 : ℝ) * h σQ * s := fun s hs ↦ by
    rcases eq_or_lt_of_le (hr.1.trans hs.1) with h0 | hs_pos
    · rw [← h0, deriv_quiescentProfile_zero hA1 hρ, mul_zero]
    · rw [deriv_quiescentProfile_eq_integral hA1 hQ hρ s ⟨hs_pos, hs.2⟩]
      have hc1 : ContinuousOn (fun t ↦ t ^ 2 * h (V t)) (Icc 0 s) :=
        (continuousOn_id.pow 2).mul (hA1.contDiffOn_h.continuousOn.comp
          (hc2.continuous.continuousOn) fun t ht ↦
            (quiescentProfile_gt_sigma0 hA1 hQ hρ t ⟨ht.1, ht.2.trans hs.2⟩).le)
      have hc2' : ContinuousOn (fun t : ℝ ↦ t ^ 2 * h σQ) (Icc 0 s) := by fun_prop
      have hm := intervalIntegral.integral_mono_on (μ := volume) hs_pos.le
        (hc1.intervalIntegrable_of_Icc (μ := volume) hs_pos.le)
        (hc2'.intervalIntegrable_of_Icc (μ := volume) hs_pos.le)
        fun t ht ↦ mul_le_mul_of_nonneg_left (hA1.strictMonoOn_h.monotoneOn
          (quiescentProfile_gt_sigma0 hA1 hQ hρ t ⟨ht.1, ht.2.trans hs.2⟩).le hQ.le
          (quiescentProfile_le_sigmaQ hA1 hQ hρ t ⟨ht.1, ht.2.trans hs.2⟩)) (sq_nonneg t)
      rw [intervalIntegral.integral_mul_const, integral_pow] at hm
      norm_num at hm
      calc (1 / s ^ 2) * ∫ t in (0 : ℝ)..s, t ^ 2 * h (V t)
          ≤ (1 / s ^ 2) * (s ^ 3 / 3 * h σQ) := mul_le_mul_of_nonneg_left hm (by positivity)
        _ = (1 / 3 : ℝ) * h σQ * s := by field_simp [hs_pos.ne']
  have hftc : V ρ - V r = ∫ s in r..ρ, deriv V s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := V) (f' := deriv V)
      (fun s _ ↦ (hc2.differentiable two_ne_zero s).hasDerivAt)
      ((hc2.continuous_deriv (by norm_num)).intervalIntegrable r ρ)).symm
  have hm_int : ∫ s in r..ρ, deriv V s ≤ ∫ s in r..ρ, (1 / 3 : ℝ) * h σQ * s :=
    intervalIntegral.integral_mono_on (μ := volume) hr.2
      ((hc2.continuous_deriv (by norm_num)).intervalIntegrable r ρ)
      ((by fun_prop : Continuous fun s : ℝ ↦ (1 / 3 : ℝ) * h σQ * s).intervalIntegrable r ρ)
      hderiv_le
  have heval : ∫ s in r..ρ, (1 / 3 : ℝ) * h σQ * s =
      ((1 / 6 : ℝ) * h σQ) * (ρ ^ 2 - r ^ 2) := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have hr2_le : ρ ^ 2 - r ^ 2 ≤ ρ ^ 2 := by nlinarith [sq_nonneg r]
  have hdiff_le : V ρ - V r ≤ (ρ ^ 2 / 6) * h σQ := by
    calc V ρ - V r = ∫ s in r..ρ, deriv V s := hftc
      _ ≤ ((1 / 6 : ℝ) * h σQ) * (ρ ^ 2 - r ^ 2) := hm_int.trans_eq heval
      _ ≤ ((1 / 6 : ℝ) * h σQ) * ρ ^ 2 :=
          mul_le_mul_of_nonneg_left hr2_le (mul_nonneg (by norm_num) (hA1.h_pos hQ).le)
      _ = (ρ ^ 2 / 6) * h σQ := by ring
  have hVρ : V ρ = σQ := quiescentProfile_at_rho hA1 hQ hρ
  rw [hVρ] at hdiff_le
  linarith

/-- Identification of the two-layer stationary solution `(σ_{s,h}, ρ_{s,h}, R_{s,h})` of `(1.1)`
with the auxiliary stationary family at `K_h = Φ_h(ρ_{s,h}) / ρ_{s,h}`:
- `0 < K_h < (1 / 3) ‖h‖ ≤ (1 / 3) f(σ̂)`;
- `R_{s,h} = auxStationaryRadius f g σ₀ σ̂ σ̄ ν K_h` and
  `ρ_{s,h} = auxStationaryCoreRadius ... K_h`;
- `σ_{s,h}(r) = auxStationaryProfile ... K_h r` for all `r > ρ_{s,h}`. -/
theorem stationarySolution_eq_auxStationary {f h g : ℝ → ℝ} {σ₀ σHat σTilde σBar ν : ℝ}
    (hA1 : ConditionA1 f h σ₀ σHat) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σHat σTilde ν) (h_star : criticalNutrient f g σ₀ σHat < σBar) :
    let Rs := stationaryRadius f h g σ₀ σHat σBar ν
    let ρs := twoLayerCoreRadius f h σ₀ σHat σBar Rs
    let Kh := quiescentFlux h σ₀ σHat ρs / ρs
    0 < ρs ∧ ρs < Rs ∧ criticalRadius f σ₀ σHat σBar < Rs ∧
      0 < Kh ∧ Kh < (1 / 3 : ℝ) * quiescentNorm h σ₀ σHat ∧ Kh < (1 / 3 : ℝ) * f σHat ∧
      Rs = auxStationaryRadius f g σ₀ σHat σBar ν Kh ∧
      ρs = auxStationaryCoreRadius f g σ₀ σHat σBar ν Kh ∧
      EqOn (twoLayerProfile f h σ₀ σHat ρs)
        (auxStationaryProfile f g σ₀ σHat σBar ν Kh) (Ioi ρs) := by
  dsimp only
  obtain ⟨h0Hat, _, hHatBar, hBar0⟩ :=
    hat_lt_bar_of_star' hA1.isConsumptionRate_f hA2 hA3 h_star
  obtain ⟨hRc_lt, hF_eq, h2sol, _, _⟩ := (thm2_5 hA1 hA2 hA3 hBar0).1 h_star
  set Rs := stationaryRadius f h g σ₀ σHat σBar ν
  set ρs := twoLayerCoreRadius f h σ₀ σHat σBar Rs
  set Kh := quiescentFlux h σ₀ σHat ρs / ρs
  have hρ_pos : 0 < ρs := twoLayerCoreRadius_pos_of_gt hA1 h0Hat hHatBar hRc_lt
  have hρ_lt : ρs < Rs := twoLayerCoreRadius_lt_self hA1 h0Hat hHatBar hRc_lt.le
  have hKh_pos : 0 < Kh := div_pos (quiescentFlux_pos hA1 h0Hat hρ_pos) hρ_pos
  have hKh_norm : Kh < (1 / 3 : ℝ) * quiescentNorm h σ₀ σHat := by
    rw [quiescentNorm_eq_at_right hA1 h0Hat.le, div_lt_iff₀ hρ_pos]
    exact quiescentFlux_lt hA1 h0Hat hρ_pos
  have hKh_f : Kh < (1 / 3 : ℝ) * f σHat := by
    have hnorm_le : quiescentNorm h σ₀ σHat ≤ f σHat := by
      rw [quiescentNorm_eq_at_right hA1 h0Hat.le]
      exact hA1.h_le_f_at_Q
    linarith
  have hKh_mul : Kh * ρs = quiescentFlux h σ₀ σHat ρs := div_mul_cancel₀ _ hρ_pos.ne'
  have hR_shoot : auxRadius f σ₀ σHat σBar ρs Kh = Rs := by
    rw [auxRadius_def, hKh_mul, ← twoLayerRadius_def]
    exact (twoLayerRadius_twoLayerCoreRadius hA1 h0Hat hHatBar hRc_lt.le).2
  have hF2 : twoLayerGrowthFunc f h g σ₀ σHat σBar ν Rs = 0 := by
    rwa [← tumorGrowthFunc_of_gt hRc_lt]
  have haux_F : auxGrowthFunc f g σ₀ σHat σBar ν Rs Kh = 0 := by
    have hρ_eq_aux : auxCoreRadius f σ₀ σHat σBar Rs Kh = ρs := by
      rw [← hR_shoot]
      exact auxCoreRadius_auxRadius hA1.isConsumptionRate_f h0Hat hHatBar hKh_pos.le hKh_f
        hρ_pos.le
    have hint_eq :
        ∫ r in ρs..Rs, g (auxProfile f σ₀ σHat ρs Kh r) * r ^ 2 =
          ∫ r in ρs..Rs, g (twoLayerProfile f h σ₀ σHat ρs r) * r ^ 2 := by
      rw [intervalIntegral.integral_of_le hρ_lt.le, intervalIntegral.integral_of_le hρ_lt.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      rw [twoLayerProfile_of_gt f h σ₀ σHat hr.1, proliferatingProfile_def, auxProfile_def,
        hKh_mul]
    rw [auxGrowthFunc_def, hρ_eq_aux, hint_eq, ← twoLayerGrowthFunc_def]
    exact hF2
  have hRs_eq : Rs = auxStationaryRadius f g σ₀ σHat σBar ν Kh :=
    eq_auxStationaryRadius_of_eq hA1.isConsumptionRate_f hA2 hA3 h_star hKh_pos.le hKh_f
      hRc_lt.le haux_F
  have hρs_eq : ρs = auxStationaryCoreRadius f g σ₀ σHat σBar ν Kh := by
    rw [auxStationaryCoreRadius_def, ← hRs_eq, ← hR_shoot]
    exact (auxCoreRadius_auxRadius hA1.isConsumptionRate_f h0Hat hHatBar hKh_pos.le hKh_f
      hρ_pos.le).symm
  refine ⟨hρ_pos, hρ_lt, hRc_lt, hKh_pos, hKh_norm, hKh_f, hRs_eq, hρs_eq, fun r hr ↦ ?_⟩
  have hgt_aux : auxStationaryCoreRadius f g σ₀ σHat σBar ν Kh < r := hρs_eq ▸ hr
  rw [twoLayerProfile_of_gt f h σ₀ σHat hr, proliferatingProfile_def,
    auxStationaryProfile_def, ite_eq_right hgt_aux.not_ge, auxProfile_def, ← hρs_eq, hKh_mul]

/-- Non-vacuity of the `‖h‖ → 0⁺` limit in Theorem 4.3: for any `IsConsumptionRate f σ₀`,
`σ₀ < σ̂`, and `δ > 0`, there exists a quiescent consumption rate `h` satisfying `ConditionA1` with
`quiescentNorm h σ₀ σ̂ < δ`. -/
theorem exists_conditionA1_quiescentNorm_lt {f : ℝ → ℝ} {σ₀ σHat δ : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hδ : 0 < δ) :
    ∃ h : ℝ → ℝ, ConditionA1 f h σ₀ σHat ∧ quiescentNorm h σ₀ σHat < δ := by
  set ε : ℝ := min (1 / 2) (δ / (2 * (f σHat + 1)))
  have hf_pos := hf.pos h0Hat
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le : ε ≤ 1 / 2 := min_le_left _ _
  have hε_lt : ε * f σHat < δ := by
    have h1 : ε ≤ δ / (2 * (f σHat + 1)) := min_le_right _ _
    calc ε * f σHat ≤ (δ / (2 * (f σHat + 1))) * f σHat :=
          mul_le_mul_of_nonneg_right h1 hf_pos.le
      _ < (δ / (2 * (f σHat + 1))) * (2 * (f σHat + 1)) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = δ := div_mul_cancel₀ δ (by positivity)
  let h : ℝ → ℝ := fun s ↦ ε * f s
  obtain ⟨Mf, hMf0, hMf⟩ := hf.bdd_deriv
  have hA1 : ConditionA1 f h σ₀ σHat :=
    { contDiffOn_f := hf.contDiffOn
      contDiffOn_h := contDiffOn_const.mul hf.contDiffOn
      strictMonoOn_f := hf.strictMonoOn
      strictMonoOn_h := fun _ hx _ hy hxy ↦
        mul_lt_mul_of_pos_left (hf.strictMonoOn hx hy hxy) hε_pos
      bdd_deriv_f := ⟨Mf, hMf0, hMf⟩
      bdd_deriv_h := ⟨ε * Mf, mul_nonneg hε_pos.le hMf0, fun s hs ↦ by
        have hd_f : HasDerivWithinAt f (derivWithin f (Ici σ₀) s) (Ici σ₀) s :=
          (hf.contDiffOn.differentiableOn one_ne_zero s hs).hasDerivWithinAt
        have hd_h : HasDerivWithinAt h (ε * derivWithin f (Ici σ₀) s) (Ici σ₀) s :=
          hd_f.const_mul ε
        rw [hd_h.derivWithin (uniqueDiffOn_Ici σ₀ s hs), abs_mul, abs_of_pos hε_pos]
        exact mul_le_mul_of_nonneg_left (hMf s hs) hε_pos.le⟩
      f_at_zero_level := hf.at_zero_level
      h_at_zero_level := by simp [h, hf.at_zero_level]
      h_le_f_at_Q := by
        dsimp [h]; nlinarith [hf_pos] }
  refine ⟨h, hA1, ?_⟩
  rw [quiescentNorm_eq_at_right hA1 h0Hat.le]
  exact hε_lt

/-! ### 2. Sandwich Estimate and Theorem 4.3 -/

/-- Monotone sandwich from `(4.20)` in Theorem 4.3 proof (`main.tex` L1894–1898):
for every `(1 / 3) ‖h‖ ≤ K < (1 / 3) f(σ̂)`, `R_s(K) < R_{s,h} < R_nec`. -/
theorem stationaryRadius_sandwich {f h g : ℝ → ℝ} {σ₀ σHat σTilde σBar ν K : ℝ}
    (hA1 : ConditionA1 f h σ₀ σHat) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σHat σTilde ν) (h_star : criticalNutrient f g σ₀ σHat < σBar)
    (hK_ge : (1 / 3 : ℝ) * quiescentNorm h σ₀ σHat ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat) :
    auxStationaryRadius f g σ₀ σHat σBar ν K < stationaryRadius f h g σ₀ σHat σBar ν ∧
      stationaryRadius f h g σ₀ σHat σBar ν <
        necroticStationaryRadius f g σ₀ σHat σBar ν := by
  have hf := hA1.isConsumptionRate_f
  obtain ⟨_, _, _, hKh_pos, hKh_lt_norm, hKh_lt_f, hRs_eq, _, _⟩ :=
    stationarySolution_eq_auxStationary hA1 hA2 hA3 h_star
  set Kh := quiescentFlux h σ₀ σHat
    (twoLayerCoreRadius f h σ₀ σHat σBar (stationaryRadius f h g σ₀ σHat σBar ν)) /
    twoLayerCoreRadius f h σ₀ σHat σBar (stationaryRadius f h g σ₀ σHat σBar ν)
  have hanti := strictAntiOn_auxStationaryRadius hf hA2 hA3 h_star
  have hf_pos := hf.pos hA3.sigma0_lt_sigmaQ
  have h0_mem : (0 : ℝ) ∈ Ico 0 ((1 / 3 : ℝ) * f σHat) := ⟨le_rfl, by positivity⟩
  have hKh_mem : Kh ∈ Ico 0 ((1 / 3 : ℝ) * f σHat) := ⟨hKh_pos.le, hKh_lt_f⟩
  have hK_mem : K ∈ Ico 0 ((1 / 3 : ℝ) * f σHat) := ⟨hKh_pos.le.trans (hKh_lt_norm.le.trans hK_ge),
    hK_lt⟩
  rw [hRs_eq, necroticStationaryRadius_def]
  exact ⟨hanti hKh_mem hK_mem (hKh_lt_norm.trans_le hK_ge), hanti h0_mem hKh_mem hKh_pos⟩

/-- Theorem 4.3 (`\label{thm4.3}`, `main.tex` L1859–1908):
under `(A1)`–`(A3)` and `σ^* < σ̄`, with `f, g, σ₀, σ̂, σ̃, σ̄, ν` fixed, as `‖h‖ → 0⁺` across all
`h` satisfying `ConditionA1 f h σ₀ σ̂` (non-vacuously inhabited by
`exists_conditionA1_quiescentNorm_lt`):
1. `R_{s,h} → R_nec`;
2. `ρ_{s,h} → ρ_nec`;
3. `σ_{s,h} → σ_nec` uniformly on `[0, T]` for every `T : ℝ`, and pointwise on `[0, +∞)`. -/
theorem thm4_3 {f g : ℝ → ℝ} {σ₀ σHat σTilde σBar ν : ℝ} (hf : IsConsumptionRate f σ₀)
    (hA2 : ConditionA2 g σ₀ σTilde) (hA3 : ConditionA3 g σ₀ σHat σTilde ν)
    (h_star : criticalNutrient f g σ₀ σHat < σBar) :
    (∀ ε > 0, ∃ δ > 0, ∀ h : ℝ → ℝ, ConditionA1 f h σ₀ σHat → quiescentNorm h σ₀ σHat < δ →
      |stationaryRadius f h g σ₀ σHat σBar ν -
          necroticStationaryRadius f g σ₀ σHat σBar ν| < ε ∧
        |twoLayerCoreRadius f h σ₀ σHat σBar (stationaryRadius f h g σ₀ σHat σBar ν) -
          necroticStationaryCoreRadius f g σ₀ σHat σBar ν| < ε) ∧
    (∀ T ε : ℝ, 0 < ε → ∃ δ > 0, ∀ h : ℝ → ℝ, ConditionA1 f h σ₀ σHat →
      quiescentNorm h σ₀ σHat < δ →
      ∀ r ∈ Icc 0 T,
        |twoLayerProfile f h σ₀ σHat
            (twoLayerCoreRadius f h σ₀ σHat σBar (stationaryRadius f h g σ₀ σHat σBar ν)) r -
          necroticStationaryProfile f g σ₀ σHat σBar ν r| < ε) ∧
    (∀ r ≥ (0 : ℝ), ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ → ℝ, ConditionA1 f h σ₀ σHat →
      quiescentNorm h σ₀ σHat < δ →
      |twoLayerProfile f h σ₀ σHat
          (twoLayerCoreRadius f h σ₀ σHat σBar (stationaryRadius f h g σ₀ σHat σBar ν)) r -
        necroticStationaryProfile f g σ₀ σHat σBar ν r| < ε) := by
  have h0Hat := hA3.sigma0_lt_sigmaQ
  obtain ⟨hρ_nec, hρ_lt_R, _, _, _⟩ := necroticStationary_existsUnique hf hA2 hA3 h_star
  set R_nec := necroticStationaryRadius f g σ₀ σHat σBar ν
  set ρ_nec := necroticStationaryCoreRadius f g σ₀ σHat σBar ν
  have hR_nec_pos : 0 < R_nec := hρ_nec.trans hρ_lt_R
  have h_unif_Rρ : ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ → ℝ, ConditionA1 f h σ₀ σHat →
      quiescentNorm h σ₀ σHat < δ →
      |stationaryRadius f h g σ₀ σHat σBar ν - R_nec| < ε ∧
        |twoLayerCoreRadius f h σ₀ σHat σBar (stationaryRadius f h g σ₀ σHat σBar ν) -
          ρ_nec| < ε := by
    intro ε hε
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (tendsto_auxStationaryRadius_K_zero hf hA2 hA3 h_star) ε hε
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (tendsto_auxStationaryCoreRadius_K_zero hf hA2 hA3 h_star) ε hε
    refine ⟨3 * min δ₁ δ₂, by positivity, fun h hA1 hnorm ↦ ?_⟩
    obtain ⟨_, _, _, hKh_pos, hKh_lt_norm, _, hRs_eq, hρs_eq, _⟩ :=
      stationarySolution_eq_auxStationary hA1 hA2 hA3 h_star
    set Rs := stationaryRadius f h g σ₀ σHat σBar ν
    set ρs := twoLayerCoreRadius f h σ₀ σHat σBar Rs
    set Kh := quiescentFlux h σ₀ σHat ρs / ρs
    have hKh_lt_d : Kh < min δ₁ δ₂ := by linarith
    have hKh_dist1 : dist Kh 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hKh_pos]
      exact hKh_lt_d.trans_le (min_le_left _ _)
    have hKh_dist2 : dist Kh 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hKh_pos]
      exact hKh_lt_d.trans_le (min_le_right _ _)
    have h1 := hb₁ hKh_pos hKh_dist1
    have h2 := hb₂ hKh_pos hKh_dist2
    rw [Real.dist_eq] at h1 h2
    exact ⟨hRs_eq ▸ h1, hρs_eq ▸ h2⟩
  have h_unif_prof : ∀ T ε : ℝ, 0 < ε → ∃ δ > 0, ∀ h : ℝ → ℝ, ConditionA1 f h σ₀ σHat →
      quiescentNorm h σ₀ σHat < δ →
      ∀ r ∈ Icc 0 T,
        |twoLayerProfile f h σ₀ σHat
            (twoLayerCoreRadius f h σ₀ σHat σBar (stationaryRadius f h g σ₀ σHat σBar ν)) r -
          necroticStationaryProfile f g σ₀ σHat σBar ν r| < ε := by
    intro T ε hε
    obtain ⟨δ₀, hδ₀, hclose⟩ := shellIVP_piecewise_close_uniform (T := T) (σHat := σHat)
      hf hρ_nec hε
    obtain ⟨δR, hδR, hRρ_close⟩ := h_unif_Rρ (min (ρ_nec / 2) δ₀)
      (lt_min (half_pos hρ_nec) hδ₀)
    have hf_pos := hf.pos h0Hat
    set R_cap : ℝ := R_nec + ρ_nec / 2 + 1
    have hR_cap_pos : 0 < R_cap := by positivity
    set δ_core : ℝ := (3 * ε) / (R_cap ^ 2 + 1)
    set δ_slope : ℝ := (3 * δ₀) / (R_cap + 1)
    set δ := min δR (min δ_core δ_slope)
    refine ⟨δ, lt_min hδR (lt_min (by positivity) (by positivity)), fun h hA1 hnorm r hr ↦ ?_⟩
    have hnorm_δR : quiescentNorm h σ₀ σHat < δR := hnorm.trans_le (min_le_left _ _)
    have hnorm_core : quiescentNorm h σ₀ σHat < δ_core :=
      hnorm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hnorm_slope : quiescentNorm h σ₀ σHat < δ_slope :=
      hnorm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨hRs_close, hρs_close⟩ := hRρ_close h hA1 hnorm_δR
    set Rs := stationaryRadius f h g σ₀ σHat σBar ν
    set ρs := twoLayerCoreRadius f h σ₀ σHat σBar Rs
    set Kh := quiescentFlux h σ₀ σHat ρs / ρs
    obtain ⟨hρs_pos, hρs_lt, _, hKh_pos, hKh_lt_norm, _, _, _, _⟩ :=
      stationarySolution_eq_auxStationary hA1 hA2 hA3 h_star
    have hρs_lt_cap : ρs < R_cap := by
      have h1 : |ρs - ρ_nec| < ρ_nec / 2 := hρs_close.trans_le (min_le_left _ _)
      have h2 := (abs_lt.mp h1).2
      dsimp [R_cap]; linarith [hρ_lt_R]
    have hρs_close_0 : |ρs - ρ_nec| < δ₀ := hρs_close.trans_le (min_le_right _ _)
    have hS0 : 0 ≤ Kh * ρs := mul_nonneg hKh_pos.le hρs_pos.le
    have hS_lt : Kh * ρs < δ₀ := by
      calc Kh * ρs < ((1 / 3 : ℝ) * quiescentNorm h σ₀ σHat) * ρs :=
            mul_lt_mul_of_pos_right hKh_lt_norm hρs_pos
        _ ≤ ((1 / 3 : ℝ) * δ_slope) * R_cap := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hnorm_slope.le (by norm_num))
              hρs_lt_cap.le hρs_pos.le (by positivity)
        _ < δ₀ := by
            dsimp [δ_slope]
            rw [show (1 / 3 : ℝ) * (3 * δ₀ / (R_cap + 1)) * R_cap =
                δ₀ * (R_cap / (R_cap + 1)) by ring]
            exact mul_lt_of_lt_one_right hδ₀ ((div_lt_one (by linarith)).mpr (lt_add_one R_cap))
    have hw_close : ∀ s ∈ Icc 0 ρs, |quiescentProfile h σ₀ σHat ρs s - σHat| < ε / 2 := by
      intro s hs
      obtain ⟨hlo, hhi⟩ := quiescentProfile_sub_ge_bound hA1 h0Hat hρs_pos hs
      rw [abs_of_nonpos (sub_nonpos.mpr hhi), neg_sub]
      calc σHat - quiescentProfile h σ₀ σHat ρs s
          ≤ (ρs ^ 2 / 6) * h σHat := by linarith
        _ = (ρs ^ 2 / 6) * quiescentNorm h σ₀ σHat := by
            rw [quiescentNorm_eq_at_right hA1 h0Hat.le]
        _ < (R_cap ^ 2 / 6) * δ_core := by
            have hnorm_nn : 0 ≤ quiescentNorm h σ₀ σHat := by
              rw [quiescentNorm_eq_at_right hA1 h0Hat.le]
              exact (hA1.h_pos h0Hat).le
            refine mul_lt_mul' (div_le_div_of_nonneg_right
                (pow_le_pow_left₀ hρs_pos.le hρs_lt_cap.le 2) (by norm_num))
              hnorm_core hnorm_nn (by positivity)
        _ < ε / 2 := by
            dsimp [δ_core]
            rw [show R_cap ^ 2 / 6 * (3 * ε / (R_cap ^ 2 + 1)) =
                (ε / 2) * (R_cap ^ 2 / (R_cap ^ 2 + 1)) by ring]
            exact mul_lt_of_lt_one_right (half_pos hε)
              ((div_lt_one (by positivity)).mpr (lt_add_one _))
    rw [twoLayerProfile_def, proliferatingProfile_def, necroticStationaryProfile_def,
      necroticLayerProfile_def]
    have hKh_mul : Kh * ρs = quiescentFlux h σ₀ σHat ρs := div_mul_cancel₀ _ hρs_pos.ne'
    rw [← hKh_mul]
    exact hclose hρs_close_0 hS0 hS_lt hw_close r hr
  refine ⟨h_unif_Rρ, h_unif_prof, fun r hr ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hclose⟩ := h_unif_prof r ε hε
  exact ⟨δ, hδ, fun h hA1 hnorm ↦ hclose h hA1 hnorm r ⟨hr, le_rfl⟩⟩

end Papers.arxiv_2501_04212
