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

public import Papers.arxiv_2501_04212.QuiescentFlux
public import Papers.arxiv_2501_04212.AuxShooting

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc

/-! # Proliferating Shell Profile `𝒱(r, ρ)`, Lemma 2.2, and Elliptic Profile Classification

Formalizes `(2.5)` and Lemma 2.2, the composite two-layer profile `Σ(r, ρ)`,
the three-regime classification of `IsEllipticNutrientProfile` (with `(3.1)` counterexample), and
`IsTwoLayerStationarySol` / `IsNecroticStationarySol` characterizations (`arXiv:2501.04212v1`). -/

public section
open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2501_04212
/-! ### 1. Proliferating Cauchy Profile `𝒱(r, ρ)` and Lemma 2.2 -/
/-- Global radial solution `r ↦ 𝒱(r, ρ)` of the proliferating Cauchy problem `(2.5)`. -/
noncomputable def proliferatingProfile (f h : ℝ → ℝ) (σ₀ σQ ρ r : ℝ) : ℝ :=
  shellIVP f σ₀ σQ ρ (quiescentFlux h σ₀ σQ ρ) r
/-- Definitional unfolding of `proliferatingProfile`. -/
theorem proliferatingProfile_def (f h : ℝ → ℝ) (σ₀ σQ ρ r : ℝ) :
    proliferatingProfile f h σ₀ σQ ρ r = shellIVP f σ₀ σQ ρ (quiescentFlux h σ₀ σQ ρ) r := by rfl
private lemma quiescentFlux_nonneg {f h : ℝ → ℝ} {σ₀ σQ : ℝ} (hA1 : ConditionA1 f h σ₀ σQ)
    (hQ : σ₀ < σQ) (ρ : ℝ) : 0 ≤ quiescentFlux h σ₀ σQ ρ :=
  (le_or_gt ρ 0).elim (fun hle ↦ (quiescentFlux_of_nonpos hle).ge)
    fun hgt ↦ (quiescentFlux_pos hA1 hQ hgt).le
private lemma sq_mul_quiescentFlux_eq_integral {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 ≤ ρ) : ρ ^ 2 * quiescentFlux h σ₀ σQ ρ =
      ∫ s in (0 : ℝ)..ρ, s ^ 2 * h (quiescentProfile h σ₀ σQ ρ s) :=
  (eq_or_lt_of_le hρ).elim (fun h0 ↦ by simp [← h0]) fun hpos ↦ by
    rw [quiescentFlux_eq_integral hA1 hQ hpos]; field_simp [hpos.ne']
/-- At `ρ = 0`, `proliferatingProfile` coincides with `shellSolZero`. -/
@[simp] theorem proliferatingProfile_zero (f h : ℝ → ℝ) (σ₀ σQ : ℝ) :
    proliferatingProfile f h σ₀ σQ 0 = shellSolZero f σ₀ σQ :=
  funext fun r ↦ shellIVP_of_nonpos f σ₀ σQ le_rfl (quiescentFlux h σ₀ σQ 0) r
/-- `C²` regularity of `proliferatingProfile` on `[ρ, +∞)`. -/
theorem contDiffOn_proliferatingProfile {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ} (hA1 : ConditionA1 f h σ₀ σQ)
    (hρ : 0 ≤ ρ) : ContDiffOn ℝ 2 (proliferatingProfile f h σ₀ σQ ρ) (Ici ρ) :=
  contDiffOn_shellIVP_Ici hA1.isConsumptionRate_f σQ hρ (quiescentFlux h σ₀ σQ ρ)
/-- Initial value `𝒱(ρ, ρ) = σ_Q` for `0 ≤ ρ`. -/
@[simp] theorem proliferatingProfile_at_rho {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hρ : 0 ≤ ρ) : proliferatingProfile f h σ₀ σQ ρ ρ = σQ :=
  shellIVP_at_rho hA1.isConsumptionRate_f σQ hρ (quiescentFlux h σ₀ σQ ρ)
/-- Lower bound `σ_Q ≤ 𝒱(r, ρ)` for `r ≥ ρ`. -/
theorem proliferatingProfile_ge_sigmaQ {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ} (hA1 : ConditionA1 f h σ₀ σQ)
    (hQ : σ₀ < σQ) (hρ : 0 ≤ ρ) : ∀ r ∈ Ici ρ, σQ ≤ proliferatingProfile f h σ₀ σQ ρ r :=
  shellIVP_ge_sigmaHat hA1.isConsumptionRate_f hQ.le hρ (quiescentFlux_nonneg hA1 hQ ρ)
/-- Global existence and uniqueness for `(2.5)` on `[ρ, b)`. -/
theorem lem2_2_existsUnique {f h : ℝ → ℝ} {σ₀ σQ ρ b : ℝ} (hA1 : ConditionA1 f h σ₀ σQ)
    (hQ : σ₀ < σQ) (hρ : 0 ≤ ρ) (hb : ρ < b) :
    IsProliferatingIVP f σ₀ σQ ρ (quiescentFlux h σ₀ σQ ρ) b (proliferatingProfile f h σ₀ σQ ρ) ∧
      ∀ v : ℝ → ℝ, IsProliferatingIVP f σ₀ σQ ρ (quiescentFlux h σ₀ σQ ρ) b v →
        EqOn v (proliferatingProfile f h σ₀ σQ ρ) (Ico ρ b) :=
  ⟨shellIVP_isProliferatingIVP hA1.isConsumptionRate_f hQ.le hρ (quiescentFlux_nonneg hA1 hQ ρ)
      (fun h0 ↦ h0 ▸ quiescentFlux_zero h σ₀ σQ) hb,
    fun _ hv ↦ eqOn_shellIVP_of_isProliferatingIVP hA1.isConsumptionRate_f hρ
      (fun h0 ↦ h0 ▸ quiescentFlux_zero h σ₀ σQ) hv⟩
/-- Strict positivity `𝒱_r(r, ρ) > 0` for `r > ρ`. -/
theorem deriv_proliferatingProfile_pos {f h : ℝ → ℝ} {σ₀ σQ ρ r : ℝ} (hA1 : ConditionA1 f h σ₀ σQ)
    (hQ : σ₀ < σQ) (hρ : 0 ≤ ρ) (hr : ρ < r) : 0 < deriv (proliferatingProfile f h σ₀ σQ ρ) r :=
  deriv_shellIVP_pos hA1.isConsumptionRate_f hQ hρ (quiescentFlux_nonneg hA1 hQ ρ) hr
/-- Lemma 2.2(i): strict radial increase on `[ρ, +∞)` and blowup to `+∞`. -/
theorem lem2_2_i {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ} (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ)
    (hρ : 0 ≤ ρ) : StrictMonoOn (proliferatingProfile f h σ₀ σQ ρ) (Ici ρ) ∧
      Tendsto (proliferatingProfile f h σ₀ σQ ρ) atTop atTop :=
  ⟨strictMonoOn_shellIVP_r hA1.isConsumptionRate_f hQ hρ (quiescentFlux_nonneg hA1 hQ ρ),
    tendsto_shellIVP_atTop hA1.isConsumptionRate_f hQ hρ (quiescentFlux_nonneg hA1 hQ ρ)⟩
/-- Strict lower bound `σ_Q < 𝒱(r, ρ)` for `r > ρ`. -/
theorem proliferatingProfile_gt_sigmaQ {f h : ℝ → ℝ} {σ₀ σQ ρ r : ℝ} (hA1 : ConditionA1 f h σ₀ σQ)
    (hQ : σ₀ < σQ) (hρ : 0 ≤ ρ) (hr : ρ < r) : σQ < proliferatingProfile f h σ₀ σQ ρ r := by
  simpa [proliferatingProfile_at_rho hA1 hρ] using (lem2_2_i hA1 hQ hρ).1 self_mem_Ici hr.le hr
/-- Quantitative convexity estimate `(ρ³ / r³) (f(σ_Q) - h(σ_Q)) ≤ 𝒱_{rr} - 𝒱_r / r` (`r > ρ`). -/
theorem proliferatingProfile_deriv2_sub_div_ge {f h : ℝ → ℝ} {σ₀ σQ ρ r : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 ≤ ρ) (hr : ρ < r) :
    (ρ ^ 3 / r ^ 3) * (f σQ - h σQ) ≤ deriv (deriv (proliferatingProfile f h σ₀ σQ ρ)) r -
        deriv (proliferatingProfile f h σ₀ σQ ρ) r / r := by
  unfold proliferatingProfile; have hge := shellIVP_deriv2_sub_div_ge hA1.isConsumptionRate_f
    hQ hρ (quiescentFlux_nonneg hA1 hQ ρ) hr
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · simpa using hge
  · have hflux : 3 * quiescentFlux h σ₀ σQ ρ / ρ ≤ h σQ :=
      (div_le_iff₀ hρ_pos).mpr (by linarith [quiescentFlux_lt hA1 hQ hρ_pos])
    have := hρ_pos.trans hr
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hge
/-- Lemma 2.2(ii): `𝒱_{rr}(r, ρ) > 0` and strict convexity on `[ρ, +∞)`. -/
theorem lem2_2_ii {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ} (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ)
    (hρ : 0 ≤ ρ) : (∀ r ∈ Ici ρ,
        0 < derivWithin (derivWithin (proliferatingProfile f h σ₀ σQ ρ) (Ici ρ)) (Ici ρ) r) ∧
      StrictConvexOn ℝ (Ici ρ) (proliferatingProfile f h σ₀ σQ ρ) := by
  have hS_lt : (ρ = 0 ∧ quiescentFlux h σ₀ σQ ρ = 0) ∨
      (0 < ρ ∧ quiescentFlux h σ₀ σQ ρ < (1 / 3 : ℝ) * f σQ * ρ) :=
    (eq_or_lt_of_le hρ).imp (fun (h0 : 0 = ρ) ↦ ⟨h0.symm, h0 ▸ quiescentFlux_zero h σ₀ σQ⟩)
      fun hpos ↦ ⟨hpos, (quiescentFlux_lt hA1 hQ hpos).trans_le (by nlinarith [hA1.h_le_f_at_Q])⟩
  have hS_ub : quiescentFlux h σ₀ σQ ρ ≤ (1 / 3 : ℝ) * f σQ * ρ :=
    hS_lt.elim (fun ⟨h0, _⟩ ↦ by simp [h0]) fun ⟨_, hlt⟩ ↦ hlt.le
  exact ⟨fun r hr ↦ deriv2_shellIVP_pos hA1.isConsumptionRate_f hQ hρ
      (quiescentFlux_nonneg hA1 hQ ρ) hS_lt hr,
    strictConvexOn_shellIVP hA1.isConsumptionRate_f hQ hρ (quiescentFlux_nonneg hA1 hQ ρ) hS_ub⟩
/-- Flux identity `(\ref{Vr})`: `r² 𝒱_r(r, ρ) = ∫₀^ρ s² h(V) ds + ∫_ρ^r s² f(𝒱) ds` (`r > ρ`). -/
theorem proliferatingProfile_sq_deriv_eq {f h : ℝ → ℝ} {σ₀ σQ ρ r : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 ≤ ρ) (hr : ρ < r) :
    r ^ 2 * deriv (proliferatingProfile f h σ₀ σQ ρ) r =
      (∫ s in (0 : ℝ)..ρ, s ^ 2 * h (quiescentProfile h σ₀ σQ ρ s)) +
        ∫ s in ρ..r, s ^ 2 * f (proliferatingProfile f h σ₀ σQ ρ s) :=
  (shellIVP_sq_deriv_eq hA1.isConsumptionRate_f hQ.le hρ (quiescentFlux_nonneg hA1 hQ ρ) hr).trans
    (congrArg (· + _) (sq_mul_quiescentFlux_eq_integral hA1 hQ hρ))
/-- Strict interface flux inequality `ρ₂² Φ(ρ₂) < ρ₁² Φ(ρ₁) + ∫_{ρ₁}^{ρ₂} s² f(𝒱(s, ρ₁)) ds`. -/
theorem proliferatingProfile_flux_lt {f h : ℝ → ℝ} {σ₀ σQ ρ₁ ρ₂ : ℝ} (hA1 : ConditionA1 f h σ₀ σQ)
    (hQ : σ₀ < σQ) (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ < ρ₂) : ρ₂ ^ 2 * quiescentFlux h σ₀ σQ ρ₂ <
      ρ₁ ^ 2 * quiescentFlux h σ₀ σQ ρ₁ +
        ∫ s in ρ₁..ρ₂, s ^ 2 * f (proliferatingProfile f h σ₀ σQ ρ₁ s) := by
  have hc_h {τ : ℝ} (hτ : 0 < τ) :
      ContinuousOn (fun s ↦ s ^ 2 * h (quiescentProfile h σ₀ σQ τ s)) (Icc 0 τ) :=
    (continuousOn_pow 2).mul (hA1.contDiffOn_h.continuousOn.comp
      (contDiffOn_two_quiescentProfile hA1 hQ hτ).continuousOn
      fun s hs ↦ (quiescentProfile_gt_sigma0 hA1 hQ hτ s hs).le)
  have hρ₂ : 0 < ρ₂ := hρ₁.trans_lt hρ₁₂; have hc_h2 := hc_h hρ₂
  rw [sq_mul_quiescentFlux_eq_integral hA1 hQ hρ₂.le, sq_mul_quiescentFlux_eq_integral hA1 hQ hρ₁,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((hc_h2.mono (Icc_subset_Icc_right hρ₁₂.le)).intervalIntegrable_of_Icc (μ := volume) hρ₁)
      ((hc_h2.mono (Icc_subset_Icc_left hρ₁)).intervalIntegrable_of_Icc (μ := volume) hρ₁₂.le)]
  have hcore : (∫ s in (0 : ℝ)..ρ₁, s ^ 2 * h (quiescentProfile h σ₀ σQ ρ₂ s)) ≤
      ∫ s in (0 : ℝ)..ρ₁, s ^ 2 * h (quiescentProfile h σ₀ σQ ρ₁ s) :=
    (eq_or_lt_of_le hρ₁).elim (fun h0 ↦ by simp [← h0]) fun h₁ ↦
      intervalIntegral.integral_mono_on h₁.le
        ((hc_h2.mono (Icc_subset_Icc_right hρ₁₂.le)).intervalIntegrable_of_Icc h₁.le)
        ((hc_h h₁).intervalIntegrable_of_Icc h₁.le) fun s hs ↦ mul_le_mul_of_nonneg_left
          (hA1.strictMonoOn_h.monotoneOn
            (quiescentProfile_gt_sigma0 hA1 hQ hρ₂ s ⟨hs.1, hs.2.trans hρ₁₂.le⟩).le
            (quiescentProfile_gt_sigma0 hA1 hQ h₁ s hs).le (strictAntiOn_quiescentProfile_rho
              hA1 hQ hs.1 ⟨hs.2, h₁⟩ ⟨hs.2.trans hρ₁₂.le, hρ₂⟩ hρ₁₂).le) (sq_nonneg s)
  have hc_f1 : ContinuousOn (fun s ↦ s ^ 2 * f (proliferatingProfile f h σ₀ σQ ρ₁ s))
      (Icc ρ₁ ρ₂) := (continuousOn_pow 2).mul (hA1.contDiffOn_f.continuousOn.comp
    ((contDiffOn_proliferatingProfile hA1 hρ₁).continuousOn.mono Icc_subset_Ici_self)
    fun s hs ↦ hQ.le.trans (proliferatingProfile_ge_sigmaQ hA1 hQ hρ₁ s hs.1))
  have hlt : ∀ s ∈ Ioc ρ₁ ρ₂, 0 < s ^ 2 * f (proliferatingProfile f h σ₀ σQ ρ₁ s) -
      s ^ 2 * h (quiescentProfile h σ₀ σQ ρ₂ s) := fun s hs ↦ by
    rw [← mul_sub]; exact mul_pos (sq_pos_of_pos (hρ₁.trans_lt hs.1)) (sub_pos.mpr
      ((hA1.strictMonoOn_h.monotoneOn
        (quiescentProfile_gt_sigma0 hA1 hQ hρ₂ s ⟨hρ₁.trans hs.1.le, hs.2⟩).le hQ.le
        (quiescentProfile_le_sigmaQ hA1 hQ hρ₂ s ⟨hρ₁.trans hs.1.le, hs.2⟩)).trans_lt
        (hA1.h_le_f_at_Q.trans_lt (hA1.strictMonoOn_f hQ.le
          (hQ.le.trans (proliferatingProfile_gt_sigmaQ hA1 hQ hρ₁ hs.1).le)
          (proliferatingProfile_gt_sigmaQ hA1 hQ hρ₁ hs.1)))))
  have hpos := intervalIntegral.integral_pos hρ₁₂
    (hc_f1.fun_sub (hc_h2.mono (Icc_subset_Icc_left hρ₁))) (fun s hs ↦ (hlt s hs).le)
    ⟨ρ₂, right_mem_Icc.mpr hρ₁₂.le, hlt ρ₂ (right_mem_Ioc.mpr hρ₁₂)⟩
  rw [intervalIntegral.integral_sub (hc_f1.intervalIntegrable_of_Icc hρ₁₂.le)
    ((hc_h2.mono (Icc_subset_Icc_left hρ₁)).intervalIntegrable_of_Icc hρ₁₂.le)] at hpos; linarith
/-- Endpoint comparison `𝒱(ρ₂, ρ₂) < 𝒱(ρ₂, ρ₁)` for `0 ≤ ρ₁ < ρ₂`. -/
theorem proliferatingProfile_lt_at_right {f h : ℝ → ℝ} {σ₀ σQ ρ₁ ρ₂ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ < ρ₂) :
    proliferatingProfile f h σ₀ σQ ρ₂ ρ₂ < proliferatingProfile f h σ₀ σQ ρ₁ ρ₂ :=
  (proliferatingProfile_at_rho hA1 (hρ₁.trans hρ₁₂.le)).symm ▸
    proliferatingProfile_gt_sigmaQ hA1 hQ hρ₁ hρ₁₂
/-- Lemma 2.2(iii): strict decrease of `𝒱(r, ·)` and `𝒱_r(r, ·)` in `ρ`. -/
theorem lem2_2_iii {f h : ℝ → ℝ} {σ₀ σQ ρ₁ ρ₂ r : ℝ} (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ)
    (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (hr : ρ₂ < r) :
    proliferatingProfile f h σ₀ σQ ρ₂ r < proliferatingProfile f h σ₀ σQ ρ₁ r ∧
      deriv (proliferatingProfile f h σ₀ σQ ρ₂) r < deriv (proliferatingProfile f h σ₀ σQ ρ₁) r :=
  shellIVP_strictAnti_of_flux_gt hA1.isConsumptionRate_f hQ.le hρ₁
    (quiescentFlux_nonneg hA1 hQ ρ₁) hρ₁₂ (quiescentFlux_nonneg hA1 hQ ρ₂)
    (proliferatingProfile_flux_lt hA1 hQ hρ₁ hρ₁₂) r hr
/-- At any fixed `r`, `ρ ↦ 𝒱(r, ρ)` is strictly decreasing on `[0, r]`. -/
theorem strictAntiOn_proliferatingProfile_rho {f h : ℝ → ℝ} {σ₀ σQ r : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) :
    StrictAntiOn (fun ρ ↦ proliferatingProfile f h σ₀ σQ ρ r) (Icc 0 r) := fun _ hρ₁ _ hρ₂ h12 ↦
  (eq_or_lt_of_le hρ₂.2).elim (fun h0 ↦ h0 ▸ proliferatingProfile_lt_at_right hA1 hQ hρ₁.1 h12)
    fun hr ↦ (lem2_2_iii hA1 hQ hρ₁.1 h12 hr).1
/-! ### 2. Composite Two-Layer Profile `Σ(r, ρ)` and `C¹` Interface Matching -/
/-- Composite two-layer nutrient profile `Σ(r, ρ)` (`main.tex` L790). -/
noncomputable def twoLayerProfile (f h : ℝ → ℝ) (σ₀ σQ ρ r : ℝ) : ℝ :=
  if r ≤ ρ then quiescentProfile h σ₀ σQ ρ r else proliferatingProfile f h σ₀ σQ ρ r
/-- Definitional unfolding of `twoLayerProfile`. -/
theorem twoLayerProfile_def (f h : ℝ → ℝ) (σ₀ σQ ρ r : ℝ) : twoLayerProfile f h σ₀ σQ ρ r =
    if r ≤ ρ then quiescentProfile h σ₀ σQ ρ r else proliferatingProfile f h σ₀ σQ ρ r := by rfl
/-- Core branch `Σ(r, ρ) = V(r, ρ)` for `r ≤ ρ`. -/
theorem twoLayerProfile_of_le (f h : ℝ → ℝ) (σ₀ σQ : ℝ) {ρ r : ℝ} (hr : r ≤ ρ) :
    twoLayerProfile f h σ₀ σQ ρ r = quiescentProfile h σ₀ σQ ρ r := ite_eq_left hr
/-- Shell branch `Σ(r, ρ) = 𝒱(r, ρ)` for `ρ < r`. -/
theorem twoLayerProfile_of_gt (f h : ℝ → ℝ) (σ₀ σQ : ℝ) {ρ r : ℝ} (hr : ρ < r) :
    twoLayerProfile f h σ₀ σQ ρ r = proliferatingProfile f h σ₀ σQ ρ r := ite_eq_right hr.not_ge
/-- Interface value `Σ(ρ, ρ) = σ_Q` for `0 < ρ`. -/
@[simp] theorem twoLayerProfile_at_rho {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ} (hA1 : ConditionA1 f h σ₀ σQ)
    (hQ : σ₀ < σQ) (hρ : 0 < ρ) : twoLayerProfile f h σ₀ σQ ρ ρ = σQ :=
  (twoLayerProfile_of_le f h σ₀ σQ le_rfl).trans (quiescentProfile_at_rho hA1 hQ hρ)
private lemma piecewise_shellIVP_c1 {f u₁ : ℝ → ℝ} {σ₀ σHat ρ S R : ℝ}
    (hf : IsConsumptionRate f σ₀) (hρ : 0 < ρ) (hR : ρ < R) (hc₁ : ContDiff ℝ 2 u₁)
    (huρ : u₁ ρ = σHat) (hdρ : deriv u₁ ρ = S) :
    ContDiffOn ℝ 1 (fun r ↦ if r ≤ ρ then u₁ r else shellIVP f σ₀ σHat ρ S r) (Icc 0 R) ∧
      ∀ r ∈ Icc 0 R, HasDerivWithinAt (fun r ↦ if r ≤ ρ then u₁ r else shellIVP f σ₀ σHat ρ S r)
        (if r ≤ ρ then deriv u₁ r else deriv (shellIVP f σ₀ σHat ρ S) r) (Icc 0 R) r := by
  set u₂ := shellIVP f σ₀ σHat ρ S; set u := fun r ↦ if r ≤ ρ then u₁ r else u₂ r
  set u' := fun r ↦ if r ≤ ρ then deriv u₁ r else deriv u₂ r
  have hfn : u₂ = shellFlow f σ₀ σHat ρ S := funext fun x ↦ shellIVP_of_pos f σ₀ σHat hρ S x
  have hval : u₁ ρ = u₂ ρ := huρ.trans (shellIVP_at_rho hf σHat hρ.le S).symm
  have hderiv : deriv u₁ ρ = deriv u₂ ρ := by rw [hdρ, hfn,
    ← shellFlowVec_snd_eq_deriv hf σHat hρ hρ S, shellFlowVec_snd_at_rho f σ₀ σHat hρ S]
  have hd₁ : ∀ r ∈ Icc 0 ρ, HasDerivWithinAt u₁ (deriv u₁ r) (Icc 0 ρ) r :=
    fun r _ ↦ (hc₁.differentiable (by decide) r).hasDerivAt.hasDerivWithinAt
  have hd₂ : ∀ r ∈ Icc ρ R, HasDerivWithinAt u₂ (deriv u₂ r) (Icc ρ R) r := fun r hr ↦ hfn ▸
    (hasDerivAt_shellFlow hf σHat hρ (hρ.trans_le hr.1) S
      ).differentiableAt.hasDerivAt.hasDerivWithinAt
  have hc₂ : ContinuousOn (deriv u₂) (Icc ρ R) := hfn ▸ (continuous_snd.comp_continuousOn
    ((continuousOn_shellFlowVec_Ioi hf σHat hρ S).mono fun _ (hx : _ ∈ Icc ρ R) ↦
      hρ.trans_le hx.1)).congr fun _ hr ↦
      (shellFlowVec_snd_eq_deriv hf σHat hρ (hρ.trans_le hr.1) S).symm
  have hu₁ : EqOn u u₁ (Icc 0 ρ) := fun _ hr ↦ ite_eq_left hr.2
  have hu'₁ : EqOn u' (deriv u₁) (Icc 0 ρ) := fun _ hr ↦ ite_eq_left hr.2
  have hu₂ : EqOn u u₂ (Icc ρ R) := fun _ hr ↦ (eq_or_lt_of_le hr.1).elim
    (fun h ↦ h ▸ (ite_eq_left le_rfl).trans hval) fun h ↦ ite_eq_right h.not_ge
  have hu'₂ : EqOn u' (deriv u₂) (Icc ρ R) := fun _ hr ↦ (eq_or_lt_of_le hr.1).elim
    (fun h ↦ h ▸ (ite_eq_left le_rfl).trans hderiv) fun h ↦ ite_eq_right h.not_ge
  have hd : ∀ r ∈ Icc 0 R, HasDerivWithinAt u (u' r) (Icc 0 R) r := fun r hr ↦ by
    rcases lt_trichotomy r ρ with hlt | rfl | hgt
    · exact (hu'₁ ⟨hr.1, hlt.le⟩).symm ▸ ((hd₁ r ⟨hr.1, hlt.le⟩).congr hu₁
        (hu₁ ⟨hr.1, hlt.le⟩)).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio ρ, isOpen_Iio, hlt, fun _ hx ↦ ⟨hx.2.1, hx.1.le⟩⟩)
    · exact (hu'₁ ⟨hρ.le, le_rfl⟩).symm ▸ (Icc_union_Icc_eq_Icc hρ.le hR.le ▸
        ((hd₁ r ⟨hρ.le, le_rfl⟩).congr hu₁ (hu₁ ⟨hρ.le, le_rfl⟩)).union
          (hderiv ▸ (hd₂ r ⟨le_rfl, hR.le⟩).congr hu₂ (hu₂ ⟨le_rfl, hR.le⟩)))
    · exact (hu'₂ ⟨hgt.le, hr.2⟩).symm ▸ ((hd₂ r ⟨hgt.le, hr.2⟩).congr hu₂
        (hu₂ ⟨hgt.le, hr.2⟩)).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Ioi ρ, isOpen_Ioi, hgt, fun _ hx ↦ ⟨hx.1.le, hx.2.2⟩⟩)
  exact ⟨(contDiffOn_succ_iff_derivWithin (n := 0) (uniqueDiffOn_Icc (hρ.trans hR))).mpr
    ⟨fun r hr ↦ (hd r hr).differentiableWithinAt, fun h ↦ by simp at h, contDiffOn_zero.mpr
      ((Icc_union_Icc_eq_Icc hρ.le hR.le ▸
        ((hc₁.continuous_deriv (by decide)).continuousOn.congr hu'₁).union_of_isClosed
          (hc₂.congr hu'₂) isClosed_Icc isClosed_Icc).congr fun r hr ↦
            (hd r hr).derivWithin (uniqueDiffOn_Icc (hρ.trans hR) r hr))⟩, hd⟩
/-- Global `C¹([0, R])` regularity of `twoLayerProfile` across `r = ρ`. -/
theorem contDiffOn_one_twoLayerProfile {f h : ℝ → ℝ} {σ₀ σQ ρ R : ℝ} (hA1 : ConditionA1 f h σ₀ σQ)
    (hQ : σ₀ < σQ) (hρ : 0 < ρ) (hR : ρ < R) :
    ContDiffOn ℝ 1 (twoLayerProfile f h σ₀ σQ ρ) (Icc 0 R) :=
  (piecewise_shellIVP_c1 hA1.isConsumptionRate_f hρ hR (contDiff_two_quiescentProfile hA1 hQ hρ)
    (quiescentProfile_at_rho hA1 hQ hρ) (by rw [quiescentFlux_def, ite_eq_left hρ])).1
/-- `C²` regularity of `twoLayerProfile` on `(0, ρ)`. -/
theorem contDiffOn_core_twoLayerProfile {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ} (hA1 : ConditionA1 f h σ₀ σQ)
    (hQ : σ₀ < σQ) (hρ : 0 < ρ) : ContDiffOn ℝ 2 (twoLayerProfile f h σ₀ σQ ρ) (Ioo 0 ρ) :=
  (contDiff_two_quiescentProfile hA1 hQ hρ).contDiffOn.congr
    fun _ hr ↦ twoLayerProfile_of_le f h σ₀ σQ hr.2.le
/-- `C²` regularity of `twoLayerProfile` on `(ρ, R)`. -/
theorem contDiffOn_shell_twoLayerProfile {f h : ℝ → ℝ} {σ₀ σQ ρ R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hρ : 0 < ρ) :
    ContDiffOn ℝ 2 (twoLayerProfile f h σ₀ σQ ρ) (Ioo ρ R) :=
  ((contDiffOn_proliferatingProfile hA1 hρ.le).mono
    (Ioo_subset_Ioi_self.trans Ioi_subset_Ici_self)).congr fun _ hr ↦
      twoLayerProfile_of_gt f h σ₀ σQ hr.1
/-- Strict radial monotonicity of `twoLayerProfile` on `[0, R]`. -/
theorem strictMonoOn_twoLayerProfile {f h : ℝ → ℝ} {σ₀ σQ ρ R : ℝ} (hA1 : ConditionA1 f h σ₀ σQ)
    (hQ : σ₀ < σQ) (hρ : 0 < ρ) : StrictMonoOn (twoLayerProfile f h σ₀ σQ ρ) (Icc 0 R) :=
  fun r₁ hr₁ r₂ hr₂ h12 ↦ (le_or_gt r₂ ρ).elim
    (fun h₂ ↦ twoLayerProfile_of_le f h σ₀ σQ (h12.le.trans h₂) ▸
      twoLayerProfile_of_le f h σ₀ σQ h₂ ▸
      strictMonoOn_quiescentProfile_r hA1 hQ hρ ⟨hr₁.1, h12.le.trans h₂⟩ ⟨hr₂.1, h₂⟩ h12)
    fun h₂ ↦ twoLayerProfile_of_gt f h σ₀ σQ h₂ ▸ (le_or_gt r₁ ρ).elim
      (fun h₁ ↦ (twoLayerProfile_of_le f h σ₀ σQ h₁).symm ▸
        (quiescentProfile_le_sigmaQ hA1 hQ hρ r₁ ⟨hr₁.1, h₁⟩).trans_lt
          (proliferatingProfile_gt_sigmaQ hA1 hQ hρ.le h₂))
      fun h₁ ↦ (twoLayerProfile_of_gt f h σ₀ σQ h₁).symm ▸
        (lem2_2_i hA1 hQ hρ.le).1 h₁.le h₂.le h12
/-- Quiescent-phase sublevel characterization `Σ(r, ρ) ≤ σ_Q ↔ r ≤ ρ` on `[0, R]`. -/
theorem twoLayerProfile_le_sigmaQ_iff {f h : ℝ → ℝ} {σ₀ σQ ρ R : ℝ} (hA1 : ConditionA1 f h σ₀ σQ)
    (hQ : σ₀ < σQ) (hρ : 0 < ρ) (hR : ρ < R) :
    ∀ r ∈ Icc 0 R, twoLayerProfile f h σ₀ σQ ρ r ≤ σQ ↔ r ≤ ρ := fun r hr ↦ by
  simpa [twoLayerProfile_at_rho hA1 hQ hρ] using
    (strictMonoOn_twoLayerProfile hA1 hQ hρ).le_iff_le hr ⟨hρ.le, hR.le⟩
/-- Proliferating-phase superlevel characterization `σ_Q < Σ(r, ρ) ↔ ρ < r` on `[0, R]`. -/
theorem sigmaQ_lt_twoLayerProfile_iff {f h : ℝ → ℝ} {σ₀ σQ ρ R : ℝ} (hA1 : ConditionA1 f h σ₀ σQ)
    (hQ : σ₀ < σQ) (hρ : 0 < ρ) (hR : ρ < R) :
    ∀ r ∈ Icc 0 R, σQ < twoLayerProfile f h σ₀ σQ ρ r ↔ ρ < r := fun r hr ↦ by
  simpa [twoLayerProfile_at_rho hA1 hQ hρ] using
    (strictMonoOn_twoLayerProfile hA1 hQ hρ).lt_iff_lt ⟨hρ.le, hR.le⟩ hr
private lemma intervalIntegrable_sq_twoPhaseConsumption {f h w : ℝ → ℝ} {σ₀ σQ R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hR : 0 ≤ R) (hw_cont : ContinuousOn w (Icc 0 R))
    (hw_ge : ∀ s ∈ Icc 0 R, σ₀ ≤ w s) {a b : ℝ} (ha : a ∈ Icc 0 R) (hb : b ∈ Icc 0 R) :
    IntervalIntegrable (fun s ↦ s ^ 2 * twoPhaseConsumption f h σQ (w s)) volume a b := by
  let we : ℝ → ℝ := fun s ↦ w (projIcc 0 R hR s)
  have hwe : Continuous we := hw_cont.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.prop _
  have hfc : Continuous (fun s ↦ s ^ 2 * fExt f σ₀ (we s)) :=
    (continuous_pow 2).mul ((contDiff_fExt hA1.isConsumptionRate_f).continuous.comp hwe)
  have hhc : Continuous (fun s ↦ s ^ 2 * hExt h σ₀ (we s)) :=
    (continuous_pow 2).mul ((hExt_continuous hA1).comp hwe)
  let Fe s := if we s ≤ σQ then s ^ 2 * hExt h σ₀ (we s) else s ^ 2 * fExt f σ₀ (we s)
  have hFm : Measurable Fe := Measurable.ite (measurableSet_Iic.preimage hwe.measurable)
    hhc.measurable hfc.measurable
  refine (((hhc.abs.add hfc.abs).intervalIntegrable a b).mono_fun' hFm.aestronglyMeasurable
    (Eventually.of_forall fun s ↦ ?_)).congr fun s hs ↦ ?_
  · dsimp [Fe]; split_ifs <;>
      [exact le_add_of_nonneg_right (abs_nonneg _); exact le_add_of_nonneg_left (abs_nonneg _)]
  · have hm : s ∈ Icc 0 R := uIcc_subset_Icc ha hb (uIoc_subset_uIcc hs)
    dsimp [Fe]; rw [(by simp [we, projIcc_of_mem hR hm] : we s = w s),
      fExt_eq_of_ge (hw_ge s hm), hExt_eq_h (hw_ge s hm)]; split_ifs with hle
    · rw [twoPhaseConsumption_of_le f h hle]
    · rw [twoPhaseConsumption_of_gt f h (not_le.mp hle)]
private lemma twoPhase_flux_split {f h w u₁ u₂ : ℝ → ℝ} {σ₀ σQ ρ r R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hρ : 0 < ρ) (hr_gt : ρ < r) (hrR : r ≤ R)
    (hw_c : ContinuousOn w (Icc 0 R)) (hw_ge : ∀ s ∈ Icc 0 R, σ₀ ≤ w s)
    (hle : ∀ s ∈ Ioc 0 ρ, w s ≤ σQ ∧ w s = u₁ s) (hgt : ∀ s ∈ Ioc ρ r, σQ < w s ∧ w s = u₂ s) :
    (∫ s in (0 : ℝ)..r, s ^ 2 * twoPhaseConsumption f h σQ (w s)) =
      (∫ s in (0 : ℝ)..ρ, s ^ 2 * h (u₁ s)) + ∫ s in ρ..r, s ^ 2 * f (u₂ s) := by
  have hR0 : 0 ≤ R := (hρ.trans hr_gt).le.trans hrR
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sq_twoPhaseConsumption hA1 hR0 hw_c hw_ge ⟨le_rfl, hR0⟩
      ⟨hρ.le, hr_gt.le.trans hrR⟩)
    (intervalIntegrable_sq_twoPhaseConsumption hA1 hR0 hw_c hw_ge
      ⟨hρ.le, hr_gt.le.trans hrR⟩ ⟨(hρ.trans hr_gt).le, hrR⟩)]
  congr 1
  · rw [intervalIntegral.integral_of_le hρ.le, intervalIntegral.integral_of_le hρ.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ congrArg (s ^ 2 * ·)
      ((twoPhaseConsumption_of_le f h (hle s hs).1).trans (congrArg h (hle s hs).2))
  · rw [intervalIntegral.integral_of_le hr_gt.le, intervalIntegral.integral_of_le hr_gt.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ congrArg (s ^ 2 * ·)
      ((twoPhaseConsumption_of_gt f h (hgt s hs).1).trans (congrArg f (hgt s hs).2))
/-- If `twoLayerProfile f h σ₀ σQ ρ R = σBar` (`0 < ρ < R`), `twoLayerProfile` solves `(1.1)`. -/
theorem twoLayerProfile_isEllipticNutrientProfile {f h : ℝ → ℝ} {σ₀ σQ σBar ρ R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) (hR : ρ < R)
    (hBar : twoLayerProfile f h σ₀ σQ ρ R = σBar) :
    IsEllipticNutrientProfile f h σ₀ σQ σBar R (twoLayerProfile f h σ₀ σQ ρ) := by
  obtain ⟨hc1, hd⟩ : ContDiffOn ℝ 1 (twoLayerProfile f h σ₀ σQ ρ) (Icc 0 R) ∧ ∀ r ∈ Icc 0 R,
      HasDerivWithinAt (twoLayerProfile f h σ₀ σQ ρ) (if r ≤ ρ then
        deriv (quiescentProfile h σ₀ σQ ρ) r else deriv (proliferatingProfile f h σ₀ σQ ρ) r)
        (Icc 0 R) r := piecewise_shellIVP_c1 hA1.isConsumptionRate_f hρ hR
    (contDiff_two_quiescentProfile hA1 hQ hρ) (quiescentProfile_at_rho hA1 hQ hρ)
    (by rw [quiescentFlux_def, ite_eq_left hρ])
  have hge : ∀ r ∈ Icc 0 R, σ₀ ≤ twoLayerProfile f h σ₀ σQ ρ r := fun r hr ↦
    (twoLayerProfile_of_le f h σ₀ σQ hρ.le ▸
      (quiescentProfile_gt_sigma0 hA1 hQ hρ 0 (left_mem_Icc.mpr hρ.le)).le).trans
      ((strictMonoOn_twoLayerProfile hA1 hQ hρ).monotoneOn
        (left_mem_Icc.mpr (hρ.trans hR).le) hr hr.1)
  have hd0 : HasDerivWithinAt (twoLayerProfile f h σ₀ σQ ρ) 0 (Icc 0 R) 0 := by
    simpa [ite_eq_left hρ.le, deriv_quiescentProfile_zero hA1 hρ] using
      hd 0 (left_mem_Icc.mpr (hρ.trans hR).le)
  refine ⟨hc1, hge, hd0, hBar, fun r hr ↦ ?_⟩
  rw [(hd r (Ioc_subset_Icc_self hr)).derivWithin
    (uniqueDiffOn_Icc (hρ.trans hR) r (Ioc_subset_Icc_self hr))]
  by_cases hr_le : r ≤ ρ
  · have hmul : r ^ 2 * ((1 / r ^ 2) *
        ∫ s in (0 : ℝ)..r, s ^ 2 * h (quiescentProfile h σ₀ σQ ρ s)) =
        ∫ s in (0 : ℝ)..r, s ^ 2 * h (quiescentProfile h σ₀ σQ ρ s) := by field_simp [hr.1.ne']
    rw [ite_eq_left hr_le, deriv_quiescentProfile_eq_integral hA1 hQ hρ r ⟨hr.1, hr_le⟩, hmul,
      intervalIntegral.integral_of_le hr.1.le, intervalIntegral.integral_of_le hr.1.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [twoPhaseConsumption_of_le f h ((twoLayerProfile_le_sigmaQ_iff hA1 hQ hρ hR s
        ⟨hs.1.le, hs.2.trans hr.2⟩).mpr (hs.2.trans hr_le)),
        twoLayerProfile_of_le f h σ₀ σQ (hs.2.trans hr_le)]
  · push Not at hr_le; rw [ite_eq_right hr_le.not_ge, proliferatingProfile_sq_deriv_eq hA1 hQ
      hρ.le hr_le, twoPhase_flux_split hA1 hρ hr_le hr.2 hc1.continuousOn hge
        (fun s hs ↦ ⟨(twoLayerProfile_le_sigmaQ_iff hA1 hQ hρ hR s
          ⟨hs.1.le, hs.2.trans hR.le⟩).mpr hs.2, twoLayerProfile_of_le f h σ₀ σQ hs.2⟩)
        (fun s hs ↦ ⟨(sigmaQ_lt_twoLayerProfile_iff hA1 hQ hρ hR s
          ⟨(hρ.trans hs.1).le, hs.2.trans hr.2⟩).mpr hs.1,
          twoLayerProfile_of_gt f h σ₀ σQ hs.1⟩)]

/-! ### 3. Existence, Uniqueness, and Trichotomy of `IsEllipticNutrientProfile` -/
private lemma conditionA1_self {k : ℝ → ℝ} {σ₀ : ℝ} (hk : IsConsumptionRate k σ₀) (σTarget : ℝ) :
    ConditionA1 k k σ₀ σTarget := ⟨hk.contDiffOn, hk.contDiffOn, hk.strictMonoOn, hk.strictMonoOn,
  hk.bdd_deriv, hk.bdd_deriv, hk.at_zero_level, hk.at_zero_level, le_rfl⟩
/-- Congruence of `IsEllipticNutrientProfile` under `EqOn` on `[0, R]`. -/
theorem IsEllipticNutrientProfile.congr {f h w₁ w₂ : ℝ → ℝ} {σ₀ σQ σBar R : ℝ} (hR : 0 ≤ R)
    (hw₁ : IsEllipticNutrientProfile f h σ₀ σQ σBar R w₁) (heq : EqOn w₂ w₁ (Icc 0 R)) :
    IsEllipticNutrientProfile f h σ₀ σQ σBar R w₂ :=
  ⟨hw₁.contDiffOn_one.congr heq, fun r hr ↦ heq hr ▸ hw₁.ge_sigma0 r hr,
    hw₁.derivWithin_zero.congr heq (heq (left_mem_Icc.mpr hR)),
    (heq (right_mem_Icc.mpr hR)).trans hw₁.at_R, fun r hr ↦ by
      rw [derivWithin_congr heq (heq (Ioc_subset_Icc_self hr)), hw₁.flux_eq r hr]
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hr.1.le] at hs; rw [heq ⟨hs.1, hs.2.trans hr.2⟩]⟩
private lemma contDiffOn_two_and_ode_of_flux_eq {k w : ℝ → ℝ} {σ₀ a b R C : ℝ} (ha0 : 0 ≤ a)
    (hab : a < b) (hbR : b ≤ R) (hw_c1 : ContDiffOn ℝ 1 w (Icc 0 R))
    (hw_ge : ∀ s ∈ Icc a b, σ₀ ≤ w s) (hk : ContDiffOn ℝ 1 k (Ici σ₀)) (hflux : ∀ r ∈ Ioc a b,
      r ^ 2 * derivWithin w (Icc 0 R) r = C + ∫ s in a..r, s ^ 2 * k (w s)) :
    ContDiffOn ℝ 2 w (Ioc a b) ∧ ∀ r ∈ Ioo a b, radialLaplacian w r = k (w r) := by
  let ge : ℝ → ℝ := fun s ↦ (projIcc a b hab.le s) ^ 2 * k (w (projIcc a b hab.le s))
  have hge : Continuous ge := ((continuous_subtype_val.comp continuous_projIcc).pow 2).mul
    (hk.continuousOn.comp_continuous ((hw_c1.continuousOn.mono (Icc_subset_Icc ha0 hbR)
      ).comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.prop _)
      fun _ ↦ hw_ge _ (Subtype.prop _))
  let P : ℝ → ℝ := fun r ↦ C + ∫ s in a..r, ge s
  have hPd : ∀ r : ℝ, HasDerivAt P (ge r) r := fun r ↦
    (intervalIntegral.integral_hasStrictDerivAt_right (hge.intervalIntegrable a r)
      (hge.stronglyMeasurableAtFilter volume (𝓝 r)) hge.continuousAt).hasDerivAt.const_add C
  have hPc1 : ContDiff ℝ 1 P := contDiff_one_iff_deriv.mpr
    ⟨fun r ↦ (hPd r).differentiableAt, hge.congr fun r ↦ (hPd r).deriv.symm⟩
  have hP_eq : ∀ r ∈ Icc a b, P r = C + ∫ s in a..r, s ^ 2 * k (w s) := fun r hr ↦
    congrArg (C + ·) (intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hr.1] at hs; simp [ge, projIcc_of_mem hab.le ⟨hs.1, hs.2.trans hr.2⟩])
  have hdw_eq : ∀ r ∈ Ioc a b, derivWithin w (Ioc a b) r = (1 / r ^ 2) * P r := fun r hr ↦ by
    rw [(((hw_c1.differentiableOn one_ne_zero r ⟨ha0.trans hr.1.le, hr.2.trans hbR⟩
      ).hasDerivWithinAt).mono (fun x (hx : x ∈ Ioc a b) ↦ ⟨ha0.trans hx.1.le, hx.2.trans hbR⟩)
      ).derivWithin (uniqueDiffOn_Ioc a b r hr), hP_eq r (Ioc_subset_Icc_self hr), ← hflux r hr]
    field_simp [(ha0.trans_lt hr.1).ne']
  have hc2 : ContDiffOn ℝ 2 w (Ioc a b) :=
    (contDiffOn_succ_iff_derivWithin (n := 1) (uniqueDiffOn_Ioc a b)).mpr
      ⟨(hw_c1.differentiableOn one_ne_zero).mono fun _ hx ↦ ⟨ha0.trans hx.1.le, hx.2.trans hbR⟩,
        fun h ↦ by simp at h, ((contDiffOn_const.div (contDiffOn_id.pow 2) fun (_ : ℝ)
          (hx : _ ∈ Ioc a b) ↦ pow_ne_zero 2 (ha0.trans_lt hx.1).ne').mul hPc1.contDiffOn
            ).congr hdw_eq⟩
  refine ⟨hc2, fun r hr ↦ ?_⟩; have hr_pos : 0 < r := ha0.trans_lt hr.1
  have hd_eq := (hasDerivAt_sq_mul_deriv_of_contDiffOn isOpen_Ioo hr hr_pos.ne'
    (hc2.mono Ioo_subset_Ioc_self)).unique ((hPd r).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun x hx ↦ by dsimp only; rw [
        ← derivWithin_of_mem_nhds (Icc_mem_nhds (ha0.trans_lt hx.1) (hx.2.trans_le hbR)),
        hflux x (Ioo_subset_Ioc_self hx), hP_eq x (Ioo_subset_Icc_self hx)]))
  simp only [ge, projIcc_of_mem hab.le (Ioo_subset_Icc_self hr)] at hd_eq
  exact mul_left_cancel₀ (pow_ne_zero 2 hr_pos.ne') hd_eq
private lemma isQuiescentBVP_of_flux_rate {f h k w : ℝ → ℝ} {σ₀ σQ σBar σTarget b R : ℝ}
    (hb : 0 < b) (hbR : b ≤ R) (hk : ContDiffOn ℝ 1 k (Ici σ₀))
    (hw : IsEllipticNutrientProfile f h σ₀ σQ σBar R w) (hwb : w b = σTarget)
    (hrate : ∀ s ∈ Ioc 0 b, twoPhaseConsumption f h σQ (w s) = k (w s)) :
    IsQuiescentBVP k σ₀ σTarget b w := by
  obtain ⟨hc2, hode⟩ := contDiffOn_two_and_ode_of_flux_eq le_rfl hb hbR hw.contDiffOn_one
    (fun s hs ↦ hw.ge_sigma0 s ⟨hs.1, hs.2.trans hbR⟩) hk fun r hr ↦ by
      rw [zero_add, hw.flux_eq r ⟨hr.1, hr.2.trans hbR⟩,
        intervalIntegral.integral_of_le hr.1.le, intervalIntegral.integral_of_le hr.1.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        congrArg (s ^ 2 * ·) (hrate s ⟨hs.1, hs.2.trans hr.2⟩)
  exact ⟨hw.contDiffOn_one.continuousOn.mono (Icc_subset_Icc_right hbR), hc2, fun s hs ↦
    hw.ge_sigma0 s ⟨hs.1, hs.2.trans hbR⟩, hw.derivWithin_zero.mono (Icc_subset_Icc_right hbR),
    hwb, hode⟩
private lemma monotoneOn_of_isEllipticNutrientProfile {f h w : ℝ → ℝ} {σ₀ σQ σBar R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hw : IsEllipticNutrientProfile f h σ₀ σQ σBar R w) :
    MonotoneOn w (Icc 0 R) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 R) hw.contDiffOn_one.continuousOn
    (fun r hr ↦ ?_) fun r hr ↦ ?_
  · rw [interior_Icc] at hr; exact ((hw.contDiffOn_one.differentiableOn one_ne_zero r
      (Ioo_subset_Icc_self hr)).differentiableAt (Icc_mem_nhds hr.1 hr.2)).differentiableWithinAt
  · rw [interior_Icc] at hr; rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..r, s ^ 2 * twoPhaseConsumption f h σQ (w s) :=
      intervalIntegral.integral_nonneg (μ := volume) hr.1.le fun s hs ↦
        mul_nonneg (sq_nonneg s) <| by
          have h0 := hw.ge_sigma0 s ⟨hs.1, hs.2.trans hr.2.le⟩
          exact (le_or_gt (w s) σQ).elim (fun hle ↦ twoPhaseConsumption_of_le f h hle ▸
            hA1.h_nonneg h0) fun hgt ↦ twoPhaseConsumption_of_gt f h hgt ▸ hA1.f_nonneg h0
    nlinarith [sq_pos_of_pos hr.1, hw.flux_eq r ⟨hr.1, hr.2.le⟩, hnn]
/-- Any elliptic nutrient profile `w` with `σ₀ < σ_Q` and `σ₀ < σ̄` satisfies `σ₀ < w(r)`. -/
theorem ellipticNutrientProfile_gt_sigma0 {f h w : ℝ → ℝ} {σ₀ σQ σBar R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hBar : σ₀ < σBar) (hR : 0 < R)
    (hw : IsEllipticNutrientProfile f h σ₀ σQ σBar R w) : ∀ r ∈ Icc 0 R, σ₀ < w r := by
  have hmono := monotoneOn_of_isEllipticNutrientProfile hA1 hw
  suffices h0 : σ₀ < w 0 from
    fun r hr ↦ lt_of_lt_of_le h0 (hmono (left_mem_Icc.mpr hR.le) hr hr.1)
  by_contra hle; push Not at hle; set m := min σQ σBar; have hm0 : σ₀ < m := lt_min hQ hBar
  obtain ⟨b, hb_mem, hwb⟩ := intermediate_value_Icc hR.le hw.contDiffOn_one.continuousOn
    ⟨hle.trans hm0.le, hw.at_R.symm ▸ min_le_right _ _⟩
  have hb_pos : 0 < b := lt_of_le_of_ne hb_mem.1 fun heq ↦ by linarith [heq ▸ hwb]
  have heq := eqOn_quiescentProfile_of_isQuiescentBVP (conditionA1_self hA1.isConsumptionRate_h m)
    hm0 hb_pos (isQuiescentBVP_of_flux_rate hb_pos hb_mem.2 hA1.contDiffOn_h hw hwb fun s hs ↦
      twoPhaseConsumption_of_le f h ((hmono ⟨hs.1.le, hs.2.trans hb_mem.2⟩ hb_mem hs.2).trans_eq
        hwb |>.trans (min_le_left _ _)))
  linarith [heq (left_mem_Icc.mpr hb_pos.le), quiescentProfile_gt_sigma0
    (conditionA1_self hA1.isConsumptionRate_h m) hm0 hb_pos 0 (left_mem_Icc.mpr hb_pos.le)]
/-- Any elliptic nutrient profile `w` with `σ₀ < σ_Q` and `σ₀ < σ̄` is strictly increasing. -/
theorem strictMonoOn_of_isEllipticNutrientProfile {f h w : ℝ → ℝ} {σ₀ σQ σBar R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hBar : σ₀ < σBar) (hR : 0 < R)
    (hw : IsEllipticNutrientProfile f h σ₀ σQ σBar R w) : StrictMonoOn w (Icc 0 R) := by
  have hmono := monotoneOn_of_isEllipticNutrientProfile hA1 hw
  have hgt0 := ellipticNutrientProfile_gt_sigma0 hA1 hQ hBar hR hw 0 (left_mem_Icc.mpr hR.le)
  have hc_pos : 0 < min (f (w 0)) (h (w 0)) := lt_min (hA1.f_pos hgt0) (hA1.h_pos hgt0)
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 R) hw.contDiffOn_one.continuousOn fun r hr ↦ ?_
  rw [interior_Icc] at hr; rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
  have hc_cont : ContinuousOn (fun s : ℝ ↦ s ^ 2 * min (f (w 0)) (h (w 0))) (Icc 0 r) := by
    fun_prop
  have hc_pos_int := intervalIntegral.integral_pos hr.1 hc_cont
    (fun s _ ↦ mul_nonneg (sq_nonneg s) hc_pos.le)
    ⟨r, right_mem_Icc.mpr hr.1.le, mul_pos (sq_pos_of_pos hr.1) hc_pos⟩
  have hm := intervalIntegral.integral_mono_on hr.1.le (hc_cont.intervalIntegrable_of_Icc hr.1.le)
    (intervalIntegrable_sq_twoPhaseConsumption hA1 hR.le hw.contDiffOn_one.continuousOn
      hw.ge_sigma0 (left_mem_Icc.mpr hR.le) ⟨hr.1.le, hr.2.le⟩) fun s hs ↦ by
      have hw0s := hmono (left_mem_Icc.mpr hR.le) ⟨hs.1, hs.2.trans hr.2.le⟩ hs.1
      exact mul_le_mul_of_nonneg_left ((le_or_gt (w s) σQ).elim
        (fun hle ↦ (twoPhaseConsumption_of_le f h hle).symm ▸ (min_le_right _ _).trans
          (hA1.strictMonoOn_h.monotoneOn hgt0.le (hgt0.le.trans hw0s) hw0s))
        fun hgt ↦ (twoPhaseConsumption_of_gt f h hgt).symm ▸ (min_le_left _ _).trans
          (hA1.strictMonoOn_f.monotoneOn hgt0.le (hgt0.le.trans hw0s) hw0s)) (sq_nonneg s)
  nlinarith [sq_pos_of_pos hr.1, hw.flux_eq r ⟨hr.1, hr.2.le⟩]
private lemma quiescentProfile_isElliptic_of_rate {f h k : ℝ → ℝ} {σ₀ σQ σBar R : ℝ}
    (hA1k : ConditionA1 k k σ₀ σBar) (hBar : σ₀ < σBar) (hR : 0 < R)
    (hrate : ∀ s ∈ Ioc 0 R, twoPhaseConsumption f h σQ (quiescentProfile k σ₀ σBar R s) =
      k (quiescentProfile k σ₀ σBar R s)) :
    IsEllipticNutrientProfile f h σ₀ σQ σBar R (quiescentProfile k σ₀ σBar R) := by
  have hbvp := quiescentProfile_isQuiescentBVP hA1k hBar hR
  refine ⟨(contDiff_two_quiescentProfile hA1k hBar hR).contDiffOn.of_le one_le_two,
    hbvp.ge_sigma0, hbvp.derivWithin_zero, hbvp.at_rho, fun r hr ↦ ?_⟩
  rw [(((contDiff_two_quiescentProfile hA1k hBar hR).differentiable (by decide) r
    ).hasDerivAt.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hR r (Ioc_subset_Icc_self hr)),
    deriv_quiescentProfile_eq_integral hA1k hBar hR r hr, (by field_simp [hr.1.ne'] :
      r ^ 2 * ((1 / r ^ 2) * ∫ s in (0 : ℝ)..r, s ^ 2 * k (quiescentProfile k σ₀ σBar R s)) =
        ∫ s in (0 : ℝ)..r, s ^ 2 * k (quiescentProfile k σ₀ σBar R s)),
    intervalIntegral.integral_of_le hr.1.le, intervalIntegral.integral_of_le hr.1.le]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
    congrArg (s ^ 2 * ·) (hrate s ⟨hs.1, hs.2.trans hr.2⟩).symm
private lemma derivWithin_rho_eq_quiescentFlux {f h w : ℝ → ℝ} {σ₀ σQ ρ R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) (hR : ρ < R)
    (hc1 : ContDiffOn ℝ 1 w (Icc 0 R)) (heq : EqOn w (quiescentProfile h σ₀ σQ ρ) (Icc 0 ρ)) :
    derivWithin w (Icc 0 R) ρ = quiescentFlux h σ₀ σQ ρ := by
  have hud := uniqueDiffOn_Icc hρ ρ (right_mem_Icc.mpr hρ.le)
  rw [← (((hc1.differentiableOn one_ne_zero ρ ⟨hρ.le, hR.le⟩).hasDerivWithinAt).mono
      (Icc_subset_Icc_right hR.le)).derivWithin hud,
    derivWithin_congr heq (heq (right_mem_Icc.mpr hρ.le)),
    (((contDiff_two_quiescentProfile hA1 hQ hρ).differentiable (by decide) ρ
      ).hasDerivAt.hasDerivWithinAt).derivWithin hud, quiescentFlux_def, ite_eq_left hρ]
private lemma eqOn_shellIVP_Icc_of_ode {f w : ℝ → ℝ} {σ₀ σHat ρ S R : ℝ}
    (hf : IsConsumptionRate f σ₀) (hρ : 0 < ρ) (hR : ρ < R) (hc1 : ContDiffOn ℝ 1 w (Icc 0 R))
    (hc2 : ContDiffOn ℝ 2 w (Ioo ρ R)) (hge : ∀ s ∈ Ico ρ R, σ₀ ≤ w s) (hwρ : w ρ = σHat)
    (hdwρ : derivWithin w (Icc 0 R) ρ = S) (hode : ∀ r ∈ Ioo ρ R, radialLaplacian w r = f (w r)) :
    EqOn w (shellIVP f σ₀ σHat ρ S) (Icc ρ R) :=
  (eqOn_shellIVP_of_isProliferatingIVP hf hρ.le (fun h0 ↦ absurd h0 hρ.ne')
    ⟨hR, hc1.continuousOn.mono fun _ hs ↦ ⟨hρ.le.trans hs.1, hs.2.le⟩, hc2, hge, hwρ, hdwρ ▸
      ((hc1.differentiableOn one_ne_zero ρ ⟨hρ.le, hR.le⟩).hasDerivWithinAt).mono
        fun _ hs ↦ ⟨hρ.le.trans hs.1, hs.2.le⟩, hode⟩).of_subset_closure
    (hc1.continuousOn.mono (Icc_subset_Icc_left hρ.le))
    ((contDiffOn_shellIVP_Ici hf σHat hρ.le S).continuousOn.mono Icc_subset_Ici_self)
    Ico_subset_Icc_self (closure_Ico hR.ne ▸ Subset.rfl)
private lemma eqOn_twoLayer_of_parts {f h w : ℝ → ℝ} {σ₀ σQ ρ R : ℝ}
    (hc : EqOn w (quiescentProfile h σ₀ σQ ρ) (Icc 0 ρ))
    (hs : EqOn w (proliferatingProfile f h σ₀ σQ ρ) (Icc ρ R)) :
    EqOn w (twoLayerProfile f h σ₀ σQ ρ) (Icc 0 R) := fun r hr ↦ (le_or_gt r ρ).elim
  (fun hle ↦ (hc ⟨hr.1, hle⟩).trans (twoLayerProfile_of_le f h σ₀ σQ hle).symm)
  fun hgt ↦ (hs ⟨hgt.le, hr.2⟩).trans (twoLayerProfile_of_gt f h σ₀ σQ hgt).symm
/-- Existence in the quiescent one-layer regime (`σ₀ < σ̄ ≤ σ_Q`). -/
theorem quiescentProfile_isEllipticNutrientProfile_of_le {f h : ℝ → ℝ} {σ₀ σQ σBar R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hBar : σ₀ < σBar) (hle : σBar ≤ σQ) (hR : 0 < R) :
    IsEllipticNutrientProfile f h σ₀ σQ σBar R (quiescentProfile h σ₀ σBar R) :=
  have hA1h := conditionA1_self hA1.isConsumptionRate_h σBar
  quiescentProfile_isElliptic_of_rate hA1h hBar hR fun s hs ↦ twoPhaseConsumption_of_le f h
    ((quiescentProfile_le_sigmaQ hA1h hBar hR s (Ioc_subset_Icc_self hs)).trans hle)
/-- Existence in the proliferating one-layer regime (`σ_Q < σ̄`, `σ_Q ≤ V_f(0)`). -/
theorem quiescentProfile_f_isEllipticNutrientProfile {f h : ℝ → ℝ} {σ₀ σQ σBar R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar) (hR : 0 < R)
    (h0 : σQ ≤ quiescentProfile f σ₀ σBar R 0) :
    IsEllipticNutrientProfile f h σ₀ σQ σBar R (quiescentProfile f σ₀ σBar R) :=
  have hA1f := conditionA1_self hA1.isConsumptionRate_f σBar
  quiescentProfile_isElliptic_of_rate hA1f (hQ.trans hQBar) hR fun _ hs ↦
    twoPhaseConsumption_of_gt f h (h0.trans_lt (strictMonoOn_quiescentProfile_r hA1f
      (hQ.trans hQBar) hR (left_mem_Icc.mpr hR.le) (Ioc_subset_Icc_self hs) hs.1))
/-- Complete three-way uniqueness and classification theorem for `IsEllipticNutrientProfile`. -/
theorem eqOn_of_isEllipticNutrientProfile {f h w : ℝ → ℝ} {σ₀ σQ σBar R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hBar : σ₀ < σBar) (hR : 0 < R)
    (hw : IsEllipticNutrientProfile f h σ₀ σQ σBar R w) :
    (σBar ≤ σQ → EqOn w (quiescentProfile h σ₀ σBar R) (Icc 0 R) ∧
        ∀ r ∈ Icc 0 R, σ₀ < w r ∧ w r ≤ σQ) ∧
      (σQ < σBar → σQ ≤ w 0 → EqOn w (quiescentProfile f σ₀ σBar R) (Icc 0 R) ∧
        ∀ r ∈ Ioc 0 R, σQ < w r) ∧
      (σQ < σBar → w 0 < σQ → (∃! ρ, ρ ∈ Ioo 0 R ∧ w ρ = σQ) ∧
        ∀ ρ ∈ Ioo 0 R, w ρ = σQ → EqOn w (twoLayerProfile f h σ₀ σQ ρ) (Icc 0 R) ∧
          twoLayerProfile f h σ₀ σQ ρ R = σBar) := by
  have hgt0 := ellipticNutrientProfile_gt_sigma0 hA1 hQ hBar hR hw
  have hsmono := strictMonoOn_of_isEllipticNutrientProfile hA1 hQ hBar hR hw
  refine ⟨fun hle ↦ ?_, fun _ h0 ↦ ?_, fun hQBar h0 ↦ ?_⟩
  · have hle_Q : ∀ r ∈ Icc 0 R, w r ≤ σQ := fun r hr ↦
      (hsmono.monotoneOn hr (right_mem_Icc.mpr hR.le) hr.2).trans_eq hw.at_R |>.trans hle
    exact ⟨eqOn_quiescentProfile_of_isQuiescentBVP (conditionA1_self hA1.isConsumptionRate_h σBar)
      hBar hR (isQuiescentBVP_of_flux_rate hR le_rfl hA1.contDiffOn_h hw hw.at_R
        fun s hs ↦ twoPhaseConsumption_of_le f h (hle_Q s (Ioc_subset_Icc_self hs))),
      fun r hr ↦ ⟨hgt0 r hr, hle_Q r hr⟩⟩
  · have hgt_Q : ∀ r ∈ Ioc 0 R, σQ < w r := fun r hr ↦
      h0.trans_lt (hsmono (left_mem_Icc.mpr hR.le) (Ioc_subset_Icc_self hr) hr.1)
    exact ⟨eqOn_quiescentProfile_of_isQuiescentBVP (conditionA1_self hA1.isConsumptionRate_f σBar)
      hBar hR (isQuiescentBVP_of_flux_rate hR le_rfl hA1.contDiffOn_f hw hw.at_R
        fun s hs ↦ twoPhaseConsumption_of_gt f h (hgt_Q s hs)), hgt_Q⟩
  · obtain ⟨ρ₀, hρ₀_mem, hρ₀_eq⟩ := intermediate_value_Icc hR.le hw.contDiffOn_one.continuousOn
      ⟨h0.le, hw.at_R.symm ▸ hQBar.le⟩
    have hρ₀_pos : 0 < ρ₀ := lt_of_le_of_ne hρ₀_mem.1 fun heq ↦ by linarith [heq ▸ hρ₀_eq]
    have hρ₀_lt : ρ₀ < R := lt_of_le_of_ne hρ₀_mem.2 fun heq ↦ by linarith [heq ▸ hρ₀_eq, hw.at_R]
    refine ⟨⟨ρ₀, ⟨⟨hρ₀_pos, hρ₀_lt⟩, hρ₀_eq⟩, fun ρ₁ ⟨hρ₁_mem, hρ₁_eq⟩ ↦
        hsmono.injOn (Ioo_subset_Icc_self hρ₁_mem) hρ₀_mem (hρ₁_eq.trans hρ₀_eq.symm)⟩,
      fun ρ hρ_mem hwρ ↦ ?_⟩
    have hle_core : ∀ s ∈ Icc 0 ρ, w s ≤ σQ := fun s hs ↦ (hsmono.monotoneOn
      ⟨hs.1, hs.2.trans hρ_mem.2.le⟩ (Ioo_subset_Icc_self hρ_mem) hs.2).trans_eq hwρ
    have hgt_shell : ∀ s ∈ Ioc ρ R, σQ < w s := fun s hs ↦
      hwρ ▸ hsmono (Ioo_subset_Icc_self hρ_mem) ⟨(hρ_mem.1.trans hs.1).le, hs.2⟩ hs.1
    have heq_core := eqOn_quiescentProfile_of_isQuiescentBVP hA1 hQ hρ_mem.1
      (isQuiescentBVP_of_flux_rate hρ_mem.1 hρ_mem.2.le hA1.contDiffOn_h hw hwρ
        fun s hs ↦ twoPhaseConsumption_of_le f h (hle_core s (Ioc_subset_Icc_self hs)))
    obtain ⟨hc2_shell, hode_shell⟩ := contDiffOn_two_and_ode_of_flux_eq hρ_mem.1.le hρ_mem.2
      le_rfl hw.contDiffOn_one (fun s hs ↦ hw.ge_sigma0 s ⟨hρ_mem.1.le.trans hs.1, hs.2⟩)
      hA1.contDiffOn_f fun r hr ↦ (hw.flux_eq r ⟨hρ_mem.1.trans hr.1, hr.2⟩).trans
        (twoPhase_flux_split hA1 hρ_mem.1 hr.1 hr.2 hw.contDiffOn_one.continuousOn hw.ge_sigma0
          (fun s hs ↦ ⟨hle_core s (Ioc_subset_Icc_self hs), rfl⟩)
          fun s hs ↦ ⟨hgt_shell s ⟨hs.1, hs.2.trans hr.2⟩, rfl⟩)
    have heq_two := eqOn_twoLayer_of_parts heq_core (eqOn_shellIVP_Icc_of_ode
      hA1.isConsumptionRate_f hρ_mem.1 hρ_mem.2 hw.contDiffOn_one
      (hc2_shell.mono Ioo_subset_Ioc_self)
      (fun s hs ↦ hw.ge_sigma0 s ⟨hρ_mem.1.le.trans hs.1, hs.2.le⟩) hwρ
      (derivWithin_rho_eq_quiescentFlux hA1 hQ hρ_mem.1 hρ_mem.2 hw.contDiffOn_one heq_core)
      hode_shell)
    exact ⟨heq_two, (heq_two (right_mem_Icc.mpr hR.le)).symm.trans hw.at_R⟩
/-- Full characterization of `IsEllipticNutrientProfile` when `σ₀ < σ̄ ≤ σ_Q`. -/
theorem isEllipticNutrientProfile_iff_of_le {f h w : ℝ → ℝ} {σ₀ σQ σBar R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hBar : σ₀ < σBar) (hle : σBar ≤ σQ)
    (hR : 0 < R) : IsEllipticNutrientProfile f h σ₀ σQ σBar R w ↔
      EqOn w (quiescentProfile h σ₀ σBar R) (Icc 0 R) :=
  ⟨fun hw ↦ ((eqOn_of_isEllipticNutrientProfile hA1 hQ hBar hR hw).1 hle).1,
    fun heq ↦ (quiescentProfile_isEllipticNutrientProfile_of_le hA1 hBar hle hR).congr hR.le heq⟩
/-- Counterexample for equation `(3.1)` in Theorem 3.1 (`arXiv:2501.04212v1`, L1391–1401). -/
theorem errata_thm3_1_eq3_1_counterexample :
    let f := linearConsumption 1 0; let h := linearConsumption (1 / 2) 0
    let g := linearProliferation 1 2; let w := quiescentProfile h 0 1 1
    ConditionA1 f h 0 1 ∧ ConditionA2 g 0 2 ∧ ConditionA3 g 0 1 2 2 ∧
      (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ IsEllipticNutrientProfile f h 0 1 1 1 w ∧
      (∀ w' : ℝ → ℝ, IsEllipticNutrientProfile f h 0 1 1 1 w' → EqOn w' w (Icc 0 1)) ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, radialLaplacian w r = h (w r) ∧ radialLaplacian w r ≠ f (w r) := by
  obtain ⟨hA1, hA2, hA3⟩ := exists_linear_prototype_conditions
  have hode := (quiescentProfile_isQuiescentBVP hA1 zero_lt_one zero_lt_one).ode
  refine ⟨hA1, hA2, hA3, zero_lt_one, le_rfl,
    quiescentProfile_isEllipticNutrientProfile_of_le hA1 zero_lt_one le_rfl zero_lt_one,
    fun _ ↦ (isEllipticNutrientProfile_iff_of_le hA1 zero_lt_one zero_lt_one le_rfl
      zero_lt_one).mp, fun r hr ↦ ⟨hode r hr, ?_⟩⟩
  rw [hode r hr, linearConsumption_apply, linearConsumption_apply]
  linarith [quiescentProfile_gt_sigma0 hA1 zero_lt_one zero_lt_one r (Ioo_subset_Icc_self hr)]
/-! ### 4. Characterizations of `IsTwoLayerStationarySol` and `IsNecroticStationarySol` -/
private lemma radialLaplacian_congr_of_isOpen (u₁ u₂ : ℝ → ℝ) {s : Set ℝ} {r : ℝ} (hs : IsOpen s)
    (hr : r ∈ s) (heq : EqOn u₁ u₂ s) : radialLaplacian u₁ r = radialLaplacian u₂ r := by
  have hev : u₁ =ᶠ[𝓝 r] u₂ := Filter.eventually_of_mem (hs.mem_nhds hr) fun _ hx ↦ heq hx
  rw [radialLaplacian_def, radialLaplacian_def, hev.deriv.eq_of_nhds, hev.deriv.deriv_eq]
private lemma vol_congr {g u₁ u₂ : ℝ → ℝ} {ρ R : ℝ} (hR : ρ ≤ R) (heq : EqOn u₁ u₂ (Ioc ρ R)) :
    ∫ r in ρ..R, g (u₁ r) * r ^ 2 = ∫ r in ρ..R, g (u₂ r) * r ^ 2 := by
  rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦
    congrArg (· * r ^ 2) (congrArg g (heq hr))
/-- Congruence of `IsTwoLayerStationarySol` under `EqOn` on `[0, R]`. -/
theorem IsTwoLayerStationarySol.congr {f h g σ₁ σ₂ : ℝ → ℝ} {σ₀ σQ σBar ν ρ R : ℝ}
    (h₁ : IsTwoLayerStationarySol f h g σ₀ σQ σBar ν σ₁ ρ R) (heq : EqOn σ₂ σ₁ (Icc 0 R)) :
    IsTwoLayerStationarySol f h g σ₀ σQ σBar ν σ₂ ρ R :=
  have hc := heq.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right h₁.rho_lt_R.le))
  have hs := heq.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left h₁.rho_pos.le))
  have hR0 := (h₁.rho_pos.trans h₁.rho_lt_R).le
  ⟨h₁.rho_pos, h₁.rho_lt_R, h₁.contDiffOn_one.congr heq, h₁.contDiffOn_core.congr hc,
    h₁.contDiffOn_shell.congr hs, fun r hr ↦ heq hr ▸ h₁.ge_sigma0 r hr,
    h₁.derivWithin_zero.congr heq (heq ⟨le_rfl, hR0⟩),
    (heq ⟨h₁.rho_pos.le, h₁.rho_lt_R.le⟩).trans h₁.at_rho,
    fun r hr ↦ heq ⟨hr.1, hr.2.trans h₁.rho_lt_R.le⟩ ▸ h₁.le_sigmaQ_core r hr, fun r hr ↦
      heq ⟨(h₁.rho_pos.trans hr.1).le, hr.2⟩ ▸ h₁.gt_sigmaQ_shell r hr, (heq ⟨hR0, le_rfl⟩).trans
      h₁.at_R, fun r hr ↦ (radialLaplacian_congr_of_isOpen σ₂ σ₁ isOpen_Ioo hr hc).trans
      ((h₁.ode_core r hr).trans (congrArg h (heq ⟨hr.1.le, hr.2.le.trans h₁.rho_lt_R.le⟩).symm)),
    fun r hr ↦ (radialLaplacian_congr_of_isOpen σ₂ σ₁ isOpen_Ioo hr hs).trans
      ((h₁.ode_shell r hr).trans (congrArg f (heq ⟨(h₁.rho_pos.trans hr.1).le, hr.2.le⟩).symm)),
    (congrArg (· - _) (vol_congr h₁.rho_lt_R.le fun _ hr ↦
      heq ⟨(h₁.rho_pos.trans hr.1).le, hr.2⟩)).trans h₁.volume_balance⟩
private lemma mk_piecewise_twoLayerSol {f h g u₁ : ℝ → ℝ} {σ₀ σHat σBar ν ρ S R : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ < σHat) (hρ : 0 < ρ) (hR : ρ < R) (hS0 : 0 ≤ S)
    (hc₁ : ContDiff ℝ 2 u₁) (hge₁ : ∀ r ∈ Icc 0 ρ, σ₀ ≤ u₁ r) (hle₁ : ∀ r ∈ Icc 0 ρ, u₁ r ≤ σHat)
    (hd0 : deriv u₁ 0 = 0) (huρ : u₁ ρ = σHat) (hdρ : deriv u₁ ρ = S)
    (hode₁ : ∀ r ∈ Ioo 0 ρ, radialLaplacian u₁ r = h (u₁ r))
    (hBar : shellIVP f σ₀ σHat ρ S R = σBar)
    (hvol : (∫ r in ρ..R, g (if r ≤ ρ then u₁ r else shellIVP f σ₀ σHat ρ S r) * r ^ 2) -
      ν / 3 * ρ ^ 3 = 0) : IsTwoLayerStationarySol f h g σ₀ σHat σBar ν
        (fun r ↦ if r ≤ ρ then u₁ r else shellIVP f σ₀ σHat ρ S r) ρ R := by
  let u := fun r ↦ if r ≤ ρ then u₁ r else shellIVP f σ₀ σHat ρ S r
  obtain ⟨hc1, hd⟩ := piecewise_shellIVP_c1 hf hρ hR hc₁ huρ hdρ
  have huc : EqOn u u₁ (Ioo 0 ρ) := fun _ hx ↦ ite_eq_left hx.2.le
  have hus : EqOn u (shellIVP f σ₀ σHat ρ S) (Ioo ρ R) := fun _ hx ↦ ite_eq_right hx.1.not_ge
  exact ⟨hρ, hR, hc1, hc₁.contDiffOn.congr huc, ((contDiffOn_shellIVP_Ici hf σHat hρ.le S).mono
      (Ioo_subset_Ioi_self.trans Ioi_subset_Ici_self)).congr hus,
    fun r hr ↦ (le_or_gt r ρ).elim (fun hle ↦ (ite_eq_left hle).symm ▸ hge₁ r ⟨hr.1, hle⟩)
      fun hgt ↦ (ite_eq_right hgt.not_ge).symm ▸
        hHat.le.trans (shellIVP_ge_sigmaHat hf hHat.le hρ.le hS0 r hgt.le),
    by simpa [ite_eq_left hρ.le, hd0] using hd 0 (left_mem_Icc.mpr (hρ.trans hR).le),
    (ite_eq_left le_rfl).trans huρ, fun r hr ↦ (ite_eq_left hr.2).symm ▸ hle₁ r hr,
    fun r hr ↦ by rw [ite_eq_right hr.1.not_ge]; simpa [shellIVP_at_rho hf σHat hρ.le S] using
      strictMonoOn_shellIVP_r hf hHat hρ.le hS0 self_mem_Ici hr.1.le hr.1,
    (ite_eq_right hR.not_ge).trans hBar,
    fun r hr ↦ (radialLaplacian_congr_of_isOpen u u₁ isOpen_Ioo hr huc).trans
      ((hode₁ r hr).trans (congrArg h (huc hr).symm)),
    fun r hr ↦ (radialLaplacian_congr_of_isOpen u _ isOpen_Ioo hr hus).trans
      (((shellIVP_isProliferatingIVP hf hHat.le hρ.le hS0 (fun h0 ↦ absurd h0 hρ.ne') hR).ode
        r hr).trans (congrArg f (hus hr).symm)), hvol⟩
private lemma sq_derivWithin_sub_eq_integral_of_ode {σ q : ℝ → ℝ} {a b R : ℝ} (ha0 : 0 ≤ a)
    (hab : a < b) (hbR : b ≤ R) (hc1 : ContDiffOn ℝ 1 σ (Icc 0 R))
    (hc2 : ContDiffOn ℝ 2 σ (Ioo a b)) (hq_cont : ContinuousOn q (Icc a b))
    (hode : ∀ r ∈ Ioo a b, radialLaplacian σ r = q r) :
    ∀ r ∈ Icc a b, r ^ 2 * derivWithin σ (Icc 0 R) r - a ^ 2 * derivWithin σ (Icc 0 R) a =
      ∫ s in a..r, s ^ 2 * q s := fun r hr ↦
  (eq_or_lt_of_le hr.1).elim (fun h0 ↦ by simp [← h0]) fun har ↦ by
    have hψ_cont : ContinuousOn (fun s ↦ s ^ 2 * derivWithin σ (Icc 0 R) s) (Icc a r) :=
      (continuousOn_pow 2).mul ((hc1.continuousOn_derivWithin
        (uniqueDiffOn_Icc (ha0.trans_lt (hab.trans_le hbR))) le_rfl).mono
        fun _ hx ↦ ⟨ha0.trans hx.1, (hx.2.trans hr.2).trans hbR⟩)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le har.le hψ_cont
      (fun s hs ↦ (hode s ⟨hs.1, hs.2.trans_le hr.2⟩ ▸ hasDerivAt_sq_mul_deriv_of_contDiffOn
        isOpen_Ioo ⟨hs.1, hs.2.trans_le hr.2⟩ (ha0.trans_lt hs.1).ne' hc2).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun x hx ↦ congrArg (x ^ 2 * ·)
          (derivWithin_of_mem_nhds (Icc_mem_nhds (ha0.trans_lt hx.1)
            (hx.2.trans_le (hr.2.trans hbR))))))
      (((continuousOn_pow 2).mul (hq_cont.mono (Icc_subset_Icc_right hr.2))
        ).intervalIntegrable_of_Icc har.le)).symm
/-- Characterization of `IsTwoLayerStationarySol` (`(2.1)`). -/
theorem isTwoLayerStationarySol_iff {f h g : ℝ → ℝ} {σ₀ σQ σBar ν : ℝ} {σ : ℝ → ℝ} {ρ R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) :
    IsTwoLayerStationarySol f h g σ₀ σQ σBar ν σ ρ R ↔
      0 < ρ ∧ ρ < R ∧ EqOn σ (twoLayerProfile f h σ₀ σQ ρ) (Icc 0 R) ∧
        proliferatingProfile f h σ₀ σQ ρ R = σBar ∧
        (∫ r in ρ..R, g (twoLayerProfile f h σ₀ σQ ρ r) * r ^ 2) - ν / 3 * ρ ^ 3 = 0 := by
  refine ⟨fun hsol ↦ ?_, fun ⟨hρ, hR, heq, hBar, hvol⟩ ↦ (mk_piecewise_twoLayerSol
    hA1.isConsumptionRate_f hQ hρ hR (quiescentFlux_nonneg hA1 hQ ρ)
    (contDiff_two_quiescentProfile hA1 hQ hρ)
    (fun r hr ↦ (quiescentProfile_gt_sigma0 hA1 hQ hρ r hr).le)
    (quiescentProfile_le_sigmaQ hA1 hQ hρ) (deriv_quiescentProfile_zero hA1 hρ)
    (quiescentProfile_at_rho hA1 hQ hρ) (by rw [quiescentFlux_def, ite_eq_left hρ])
    (quiescentProfile_isQuiescentBVP hA1 hQ hρ).ode hBar hvol).congr heq⟩
  have hfc := sq_derivWithin_sub_eq_integral_of_ode (q := fun s ↦ h (σ s)) le_rfl hsol.rho_pos
    hsol.rho_lt_R.le hsol.contDiffOn_one hsol.contDiffOn_core (hA1.contDiffOn_h.continuousOn.comp
      (hsol.contDiffOn_one.continuousOn.mono (Icc_subset_Icc_right hsol.rho_lt_R.le))
      fun s hs ↦ hsol.ge_sigma0 s ⟨hs.1, hs.2.trans hsol.rho_lt_R.le⟩) hsol.ode_core
  obtain ⟨hc2_core, _⟩ := contDiffOn_two_and_ode_of_flux_eq (C := 0) le_rfl hsol.rho_pos
    hsol.rho_lt_R.le hsol.contDiffOn_one
    (fun s hs ↦ hsol.ge_sigma0 s ⟨hs.1, hs.2.trans hsol.rho_lt_R.le⟩) hA1.contDiffOn_h
    fun r hr ↦ by rw [zero_add]; simpa [zero_pow two_ne_zero] using hfc r (Ioc_subset_Icc_self hr)
  have heq_core := eqOn_quiescentProfile_of_isQuiescentBVP hA1 hQ hsol.rho_pos
    ⟨hsol.contDiffOn_one.continuousOn.mono (Icc_subset_Icc_right hsol.rho_lt_R.le), hc2_core,
      fun s hs ↦ hsol.ge_sigma0 s ⟨hs.1, hs.2.trans hsol.rho_lt_R.le⟩,
      hsol.derivWithin_zero.mono (Icc_subset_Icc_right hsol.rho_lt_R.le), hsol.at_rho,
      hsol.ode_core⟩
  have heq_shell := eqOn_shellIVP_Icc_of_ode hA1.isConsumptionRate_f hsol.rho_pos hsol.rho_lt_R
    hsol.contDiffOn_one hsol.contDiffOn_shell
    (fun s hs ↦ hsol.ge_sigma0 s ⟨hsol.rho_pos.le.trans hs.1, hs.2.le⟩) hsol.at_rho
    (derivWithin_rho_eq_quiescentFlux hA1 hQ hsol.rho_pos hsol.rho_lt_R hsol.contDiffOn_one
      heq_core) hsol.ode_shell
  have heq_two := eqOn_twoLayer_of_parts heq_core heq_shell
  exact ⟨hsol.rho_pos, hsol.rho_lt_R, heq_two,
    (heq_shell (right_mem_Icc.mpr hsol.rho_lt_R.le)).symm.trans hsol.at_R,
    (congrArg (· - _) (vol_congr hsol.rho_lt_R.le
      fun _ hr ↦ (heq_two ⟨(hsol.rho_pos.trans hr.1).le, hr.2⟩).symm)).trans hsol.volume_balance⟩
/-- Canonical radial nutrient profile for a necrotic-core tumor (`h ≡ 0` in `(4.1)`). -/
noncomputable def necroticLayerProfile (f : ℝ → ℝ) (σ₀ σHat ρ r : ℝ) : ℝ :=
  if r ≤ ρ then σHat else shellIVP f σ₀ σHat ρ 0 r
/-- Definitional unfolding of `necroticLayerProfile`. -/
theorem necroticLayerProfile_def (f : ℝ → ℝ) (σ₀ σHat ρ r : ℝ) :
    necroticLayerProfile f σ₀ σHat ρ r =
      if r ≤ ρ then σHat else shellIVP f σ₀ σHat ρ 0 r := by rfl
/-- Global `C¹([0, R])` regularity of `necroticLayerProfile` across `r = ρ`. -/
theorem contDiffOn_one_necroticLayerProfile {f : ℝ → ℝ} {σ₀ σHat ρ R : ℝ}
    (hf : IsConsumptionRate f σ₀) (hρ : 0 < ρ) (hR : ρ < R) :
    ContDiffOn ℝ 1 (necroticLayerProfile f σ₀ σHat ρ) (Icc 0 R) :=
  (piecewise_shellIVP_c1 hf hρ hR contDiff_const rfl (deriv_const ρ σHat)).1
/-- Characterization of `IsNecroticStationarySol` (`(4.1)` stationary). -/
theorem isNecroticStationarySol_iff {f g : ℝ → ℝ} {σ₀ σHat σBar ν : ℝ} {σ : ℝ → ℝ} {ρ R : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ < σHat) :
    IsNecroticStationarySol f g σ₀ σHat σBar ν σ ρ R ↔
      0 < ρ ∧ ρ < R ∧ (∀ r ∈ Icc 0 ρ, σ r = σHat) ∧
        EqOn σ (shellIVP f σ₀ σHat ρ 0) (Icc ρ R) ∧ shellIVP f σ₀ σHat ρ 0 R = σBar ∧
        (∫ r in ρ..R, g (shellIVP f σ₀ σHat ρ 0 r) * r ^ 2) - ν / 3 * ρ ^ 3 = 0 := by
  refine ⟨fun hsol ↦ ?_, fun ⟨hρ, hR, hcore, hshell, hBar, hvol⟩ ↦ ?_⟩
  · have hψ : ∀ r ∈ Icc 0 ρ, r ^ 2 * derivWithin σ (Icc 0 R) r = 0 := fun r hr ↦ by
      simpa only [zero_pow two_ne_zero, zero_mul, sub_zero, mul_zero,
        intervalIntegral.integral_zero] using sq_derivWithin_sub_eq_integral_of_ode le_rfl
          hsol.rho_pos hsol.rho_lt_R.le hsol.contDiffOn_one hsol.contDiffOn_core
          continuousOn_const hsol.ode_core r hr
    have hcore_const : ∀ r ∈ Icc 0 ρ, σ r = σHat := fun r hr ↦
      (eq_or_lt_of_le hr.2).elim (fun h0 ↦ h0 ▸ hsol.at_rho) fun hlt ↦ by
        obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope σ hlt
          (hsol.contDiffOn_one.continuousOn.mono (Icc_subset_Icc hr.1 hsol.rho_lt_R.le))
          ((hsol.contDiffOn_core.differentiableOn two_ne_zero).mono
            fun _ hx ↦ ⟨hr.1.trans_lt hx.1, hx.2⟩)
        have h0 := hψ c ⟨(hr.1.trans_lt hc.1).le, hc.2.le⟩
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds (hr.1.trans_lt hc.1)
          (hc.2.trans hsol.rho_lt_R))] at h0
        rw [(mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 (hr.1.trans_lt hc.1).ne'), eq_comm,
          div_eq_zero_iff] at hslope
        linarith [hslope.resolve_right (sub_pos.mpr hlt).ne', hsol.at_rho]
    have heq_shell := eqOn_shellIVP_Icc_of_ode hf hsol.rho_pos hsol.rho_lt_R hsol.contDiffOn_one
      hsol.contDiffOn_shell (fun x hx ↦ hsol.ge_sigma0 x ⟨hsol.rho_pos.le.trans hx.1, hx.2.le⟩)
      hsol.at_rho ((mul_eq_zero.mp (hψ ρ ⟨hsol.rho_pos.le, le_rfl⟩)).resolve_left
        (pow_ne_zero 2 hsol.rho_pos.ne')) hsol.ode_shell
    exact ⟨hsol.rho_pos, hsol.rho_lt_R, hcore_const, heq_shell,
      (heq_shell (right_mem_Icc.mpr hsol.rho_lt_R.le)).symm.trans hsol.at_R,
      (congrArg (· - _) (vol_congr hsol.rho_lt_R.le
        fun _ hr ↦ (heq_shell (Ioc_subset_Icc_self hr)).symm)).trans hsol.volume_balance⟩
  · have hvol' : (∫ r in ρ..R, g (if r ≤ ρ then σHat else shellIVP f σ₀ σHat ρ 0 r) * r ^ 2) -
        ν / 3 * ρ ^ 3 = 0 := by rwa [vol_congr hR.le fun _ hr ↦ ite_eq_right hr.1.not_ge]
    exact (mk_piecewise_twoLayerSol hf hHat hρ hR le_rfl contDiff_const (fun _ _ ↦ hHat.le)
      (fun _ _ ↦ le_rfl) (deriv_const 0 σHat) rfl (deriv_const ρ σHat)
      (fun r _ ↦ radialLaplacian_const σHat r) hBar hvol').congr fun r hr ↦ (le_or_gt r ρ).elim
        (fun hle ↦ (hcore r ⟨hr.1, hle⟩).trans (ite_eq_left hle).symm)
        fun hgt ↦ (hshell ⟨hgt.le, hr.2⟩).trans (ite_eq_right hgt.not_ge).symm

end Papers.arxiv_2501_04212
