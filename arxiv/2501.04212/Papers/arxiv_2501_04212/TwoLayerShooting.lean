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

public import Papers.arxiv_2501_04212.ProliferatingShell
public import Papers.arxiv_2501_04212.ShootingVariation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Two-Layer Shooting Maps and Lemma 2.3

Formalizes the two-layer shooting maps (`twoLayerRadius`, `twoLayerCoreRadius`, `twoLayerEta`,
`twoLayerScaledProfile`), `C¹` / monotonicity / `R`-variation properties, and Lemma 2.3
(`\label{lem2.3}`, `(2.7)`–`(2.9)`) for `arXiv:2501.04212v1`.

## Source correspondence

- `main.tex`, Section 2 (`(2.7)`–`(2.9)`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2501_04212

/-! ### 1. Two-Layer Shooting Maps and Basic Identities -/

/-- Two-layer outer shooting radius `R(ρ) = shootRadius f σ₀ σ_Q σ̄ ρ Φ(ρ)`. -/
noncomputable def twoLayerRadius (f h : ℝ → ℝ) (σ₀ σQ σBar ρ : ℝ) : ℝ :=
  shootRadius f σ₀ σQ σBar ρ (quiescentFlux h σ₀ σQ ρ)

theorem twoLayerRadius_def (f h : ℝ → ℝ) (σ₀ σQ σBar ρ : ℝ) :
    twoLayerRadius f h σ₀ σQ σBar ρ =
      shootRadius f σ₀ σQ σBar ρ (quiescentFlux h σ₀ σQ ρ) := by rfl

/-- Two-layer quiescent core radius `ρ(R)` for `R ≥ R_c`. -/
noncomputable def twoLayerCoreRadius (f h : ℝ → ℝ) (σ₀ σQ σBar R : ℝ) : ℝ :=
  shootCoreRadius f σ₀ σQ σBar (quiescentFlux h σ₀ σQ) R

theorem twoLayerCoreRadius_def (f h : ℝ → ℝ) (σ₀ σQ σBar R : ℝ) :
    twoLayerCoreRadius f h σ₀ σQ σBar R =
      shootCoreRadius f σ₀ σQ σBar (quiescentFlux h σ₀ σQ) R := by rfl

/-- Two-layer core-to-outer radius ratio `η(R) = ρ(R) / R`. -/
noncomputable def twoLayerEta (f h : ℝ → ℝ) (σ₀ σQ σBar R : ℝ) : ℝ :=
  shootEta f σ₀ σQ σBar (quiescentFlux h σ₀ σQ) R

theorem twoLayerEta_def (f h : ℝ → ℝ) (σ₀ σQ σBar R : ℝ) :
    twoLayerEta f h σ₀ σQ σBar R = shootEta f σ₀ σQ σBar (quiescentFlux h σ₀ σQ) R := by rfl

/-- Rescaled proliferating profile `U(s, η(R), R)` on `[η(R), 1]`. -/
noncomputable def twoLayerScaledProfile (f h : ℝ → ℝ) (σ₀ σQ σBar R s : ℝ) : ℝ :=
  shootScaledProfile f σ₀ σQ σBar (quiescentFlux h σ₀ σQ) R s

theorem twoLayerScaledProfile_def (f h : ℝ → ℝ) (σ₀ σQ σBar R s : ℝ) :
    twoLayerScaledProfile f h σ₀ σQ σBar R s =
      shootScaledProfile f σ₀ σQ σBar (quiescentFlux h σ₀ σQ) R s := by rfl

theorem quiescentFlux_nonneg_of {f h : ℝ → ℝ} {σ₀ σQ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    0 ≤ quiescentFlux h σ₀ σQ ρ :=
  (eq_or_lt_of_le hρ).elim (fun h0 ↦ h0 ▸ (quiescentFlux_zero h σ₀ σQ).ge)
    fun hpos ↦ (quiescentFlux_pos hA1 hQ hpos).le

private lemma quiescentFlux_sq_deriv_le {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) :
    deriv (fun τ ↦ τ ^ 2 * quiescentFlux h σ₀ σQ τ) ρ ≤ ρ ^ 2 * f σQ := by
  have hd : HasDerivAt (fun τ ↦ τ ^ 2 * quiescentFlux h σ₀ σQ τ)
      (ρ ^ 2 * (h σQ + quiescentFluxPsi h σ₀ σQ ρ)) ρ := by
    have hm := (hasDerivAt_pow 2 ρ).mul (hasDerivAt_quiescentFlux hA1 hQ hρ)
    convert hm using 1; field_simp [hρ.ne']; ring
  rw [hd.deriv]
  exact mul_le_mul_of_nonneg_left ((add_le_of_nonpos_right
    (quiescentFluxPsi_nonpos hA1 hQ hρ)).trans hA1.h_le_f_at_Q) (sq_nonneg ρ)

/-- Bundled shooting, `C¹`, monotonicity, and `R`-variation properties for two-layer shooting. -/
theorem twoLayer_shooting_props {f h : ℝ → ℝ} {σ₀ σQ σBar : ℝ} (hA1 : ConditionA1 f h σ₀ σQ)
    (hQ : σ₀ < σQ) (hQBar : σQ < σBar) :
    let Rc := criticalRadius f σ₀ σQ σBar
    StrictMonoOn (twoLayerRadius f h σ₀ σQ σBar) (Ici 0) ∧
    ContDiffOn ℝ 1 (twoLayerCoreRadius f h σ₀ σQ σBar) (Ioi Rc) ∧
    ContDiffOn ℝ 1 (twoLayerEta f h σ₀ σQ σBar) (Ioi Rc) ∧
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ twoLayerScaledProfile f h σ₀ σQ σBar p.1 p.2)
      (Ioi Rc ×ˢ Ioi 0) ∧
    (∀ R > Rc, HasDerivAt (twoLayerEta f h σ₀ σQ σBar)
        (deriv (twoLayerEta f h σ₀ σQ σBar) R) R ∧
      0 < deriv (twoLayerEta f h σ₀ σQ σBar) R) ∧
    StrictMonoOn (twoLayerEta f h σ₀ σQ σBar) (Ici Rc) ∧
    (∀ R > Rc, ∀ s ∈ Ioo (twoLayerEta f h σ₀ σQ σBar R) 1,
      deriv (fun R' ↦ twoLayerScaledProfile f h σ₀ σQ σBar R' s) R < 0) :=
  deriv_shootEta_pos_and_deriv_shootScaledProfile_neg hA1.isConsumptionRate_f hQ hQBar
    (quiescentFlux_nonneg_of hA1 hQ) (continuousOn_quiescentFlux hA1 hQ)
    (contDiffOn_one_quiescentFlux hA1 hQ) (fun _ hρ ↦ (deriv_quiescentFlux_pos hA1 hQ hρ).le)
    fun _ hρ ↦ quiescentFlux_sq_deriv_le hA1 hQ hρ

theorem strictMonoOn_twoLayerRadius {f h : ℝ → ℝ} {σ₀ σQ σBar : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar) :
    StrictMonoOn (twoLayerRadius f h σ₀ σQ σBar) (Ici 0) :=
  (twoLayer_shooting_props hA1 hQ hQBar).1

theorem continuousOn_twoLayerRadius {f h : ℝ → ℝ} {σ₀ σQ σBar : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar) :
    ContinuousOn (twoLayerRadius f h σ₀ σQ σBar) (Ici 0) :=
  continuousOn_shootRadius_Ici hA1.isConsumptionRate_f hQ hQBar
    (quiescentFlux_nonneg_of hA1 hQ) (continuousOn_quiescentFlux hA1 hQ)

theorem tendsto_twoLayerRadius_zero {f h : ℝ → ℝ} {σ₀ σQ σBar : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar) :
    Tendsto (twoLayerRadius f h σ₀ σQ σBar) (𝓝[>] 0) (𝓝 (criticalRadius f σ₀ σQ σBar)) :=
  tendsto_shootRadius_zero hA1.isConsumptionRate_f hQ hQBar
    (eventually_of_mem self_mem_nhdsWithin fun _ hρ ↦ (quiescentFlux_pos hA1 hQ hρ).le)
    (by
      have hc : Continuous fun ρ ↦ ρ * quiescentFlux h σ₀ σQ ρ :=
        continuous_id.mul (continuous_quiescentFlux hA1 hQ)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)

theorem twoLayerRadius_twoLayerCoreRadius {f h : ℝ → ℝ} {σ₀ σQ σBar R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar)
    (hR : criticalRadius f σ₀ σQ σBar ≤ R) :
    0 ≤ twoLayerCoreRadius f h σ₀ σQ σBar R ∧
      twoLayerRadius f h σ₀ σQ σBar (twoLayerCoreRadius f h σ₀ σQ σBar R) = R :=
  shootRadius_shootCoreRadius hA1.isConsumptionRate_f hQ hQBar
    (quiescentFlux_nonneg_of hA1 hQ) (continuousOn_quiescentFlux hA1 hQ)
    (strictMonoOn_twoLayerRadius hA1 hQ hQBar) hR

theorem twoLayerCoreRadius_twoLayerRadius {f h : ℝ → ℝ} {σ₀ σQ σBar ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar) (hρ : 0 ≤ ρ) :
    twoLayerCoreRadius f h σ₀ σQ σBar (twoLayerRadius f h σ₀ σQ σBar ρ) = ρ :=
  shootCoreRadius_shootRadius hA1.isConsumptionRate_f hQ hQBar
    (quiescentFlux_nonneg_of hA1 hQ) (continuousOn_quiescentFlux hA1 hQ)
    (strictMonoOn_twoLayerRadius hA1 hQ hQBar) hρ

theorem twoLayerCoreRadius_at_criticalRadius {f h : ℝ → ℝ} (σ₀ σQ σBar : ℝ) :
    twoLayerCoreRadius f h σ₀ σQ σBar (criticalRadius f σ₀ σQ σBar) = 0 :=
  shootCoreRadius_at_criticalRadius

theorem twoLayerCoreRadius_pos_of_gt {f h : ℝ → ℝ} {σ₀ σQ σBar R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar)
    (hR : criticalRadius f σ₀ σQ σBar < R) : 0 < twoLayerCoreRadius f h σ₀ σQ σBar R :=
  shootCoreRadius_pos_of_gt hA1.isConsumptionRate_f hQ hQBar
    (quiescentFlux_nonneg_of hA1 hQ) (continuousOn_quiescentFlux hA1 hQ)
    (strictMonoOn_twoLayerRadius hA1 hQ hQBar) hR

theorem twoLayerCoreRadius_lt_self {f h : ℝ → ℝ} {σ₀ σQ σBar R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar)
    (hR : criticalRadius f σ₀ σQ σBar ≤ R) : twoLayerCoreRadius f h σ₀ σQ σBar R < R :=
  shootCoreRadius_lt_self hA1.isConsumptionRate_f hQ hQBar
    (quiescentFlux_nonneg_of hA1 hQ) (continuousOn_quiescentFlux hA1 hQ)
    (strictMonoOn_twoLayerRadius hA1 hQ hQBar) hR

theorem strictMonoOn_twoLayerCoreRadius {f h : ℝ → ℝ} {σ₀ σQ σBar : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar) :
    StrictMonoOn (twoLayerCoreRadius f h σ₀ σQ σBar) (Ici (criticalRadius f σ₀ σQ σBar)) :=
  strictMonoOn_shootCoreRadius hA1.isConsumptionRate_f hQ hQBar
    (quiescentFlux_nonneg_of hA1 hQ) (continuousOn_quiescentFlux hA1 hQ)
    (strictMonoOn_twoLayerRadius hA1 hQ hQBar)

theorem continuousOn_twoLayerCoreRadius {f h : ℝ → ℝ} {σ₀ σQ σBar : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar) :
    ContinuousOn (twoLayerCoreRadius f h σ₀ σQ σBar) (Ici (criticalRadius f σ₀ σQ σBar)) :=
  continuousOn_shootCoreRadius hA1.isConsumptionRate_f hQ hQBar
    (quiescentFlux_nonneg_of hA1 hQ) (continuousOn_quiescentFlux hA1 hQ)
    (strictMonoOn_twoLayerRadius hA1 hQ hQBar)

theorem contDiffOn_twoLayerCoreRadius {f h : ℝ → ℝ} {σ₀ σQ σBar : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar) :
    ContDiffOn ℝ 1 (twoLayerCoreRadius f h σ₀ σQ σBar) (Ioi (criticalRadius f σ₀ σQ σBar)) :=
  (twoLayer_shooting_props hA1 hQ hQBar).2.1

theorem twoLayerEta_at_criticalRadius {f h : ℝ → ℝ} (σ₀ σQ σBar : ℝ) :
    twoLayerEta f h σ₀ σQ σBar (criticalRadius f σ₀ σQ σBar) = 0 :=
  shootEta_at_criticalRadius

theorem twoLayerEta_mem_Ioo {f h : ℝ → ℝ} {σ₀ σQ σBar R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar)
    (hR : criticalRadius f σ₀ σQ σBar < R) : twoLayerEta f h σ₀ σQ σBar R ∈ Ioo (0 : ℝ) 1 :=
  shootEta_mem_Ioo hA1.isConsumptionRate_f hQ hQBar
    (quiescentFlux_nonneg_of hA1 hQ) (continuousOn_quiescentFlux hA1 hQ)
    (strictMonoOn_twoLayerRadius hA1 hQ hQBar) hR

theorem contDiffOn_twoLayerEta {f h : ℝ → ℝ} {σ₀ σQ σBar : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar) :
    ContDiffOn ℝ 1 (twoLayerEta f h σ₀ σQ σBar) (Ioi (criticalRadius f σ₀ σQ σBar)) :=
  (twoLayer_shooting_props hA1 hQ hQBar).2.2.1

theorem deriv_twoLayerEta_pos {f h : ℝ → ℝ} {σ₀ σQ σBar R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar)
    (hR : criticalRadius f σ₀ σQ σBar < R) : 0 < deriv (twoLayerEta f h σ₀ σQ σBar) R :=
  ((twoLayer_shooting_props hA1 hQ hQBar).2.2.2.2.1 R hR).2

theorem strictMonoOn_twoLayerEta {f h : ℝ → ℝ} {σ₀ σQ σBar : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar) :
    StrictMonoOn (twoLayerEta f h σ₀ σQ σBar) (Ici (criticalRadius f σ₀ σQ σBar)) :=
  (twoLayer_shooting_props hA1 hQ hQBar).2.2.2.2.2.1

theorem continuousOn_twoLayerEta {f h : ℝ → ℝ} {σ₀ σQ σBar : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar) :
    ContinuousOn (twoLayerEta f h σ₀ σQ σBar) (Ici (criticalRadius f σ₀ σQ σBar)) :=
  ((continuousOn_twoLayerCoreRadius hA1 hQ hQBar).div continuousOn_id fun R hR ↦
    ((criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar).trans_le hR).ne').congr fun R _ ↦ by
      change shootEta f σ₀ σQ σBar (quiescentFlux h σ₀ σQ) R =
        shootCoreRadius f σ₀ σQ σBar (quiescentFlux h σ₀ σQ) R / R
      rw [shootEta_def]

theorem tendsto_twoLayerEta_atTop {f h : ℝ → ℝ} {σ₀ σQ σBar : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar) :
    Tendsto (twoLayerEta f h σ₀ σQ σBar) atTop (𝓝 1) :=
  tendsto_shootEta_atTop hA1.isConsumptionRate_f hQ hQBar
    (quiescentFlux_nonneg_of hA1 hQ) (continuousOn_quiescentFlux hA1 hQ)
    (strictMonoOn_twoLayerRadius hA1 hQ hQBar)

theorem twoLayerScaledProfile_eq_proliferating (f h : ℝ → ℝ) (σ₀ σQ σBar R s : ℝ) :
    twoLayerScaledProfile f h σ₀ σQ σBar R s =
      proliferatingProfile f h σ₀ σQ (twoLayerCoreRadius f h σ₀ σQ σBar R) (s * R) := by
  rw [twoLayerScaledProfile_def, shootScaledProfile_def, proliferatingProfile_def,
    twoLayerCoreRadius_def]

theorem twoLayerRadius_zero_eq {f h : ℝ → ℝ} (σ₀ σQ σBar : ℝ) :
    twoLayerRadius f h σ₀ σQ σBar 0 = criticalRadius f σ₀ σQ σBar := by
  rw [twoLayerRadius_def, shootRadius_zero]

theorem twoLayerEta_mul_radius {f h : ℝ → ℝ} {σ₀ σQ σBar R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar)
    (hR : criticalRadius f σ₀ σQ σBar ≤ R) :
    twoLayerEta f h σ₀ σQ σBar R * R = twoLayerCoreRadius f h σ₀ σQ σBar R := by
  have hR_pos := (criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar).trans_le hR
  rw [twoLayerEta_def, shootEta_def, ← twoLayerCoreRadius_def, div_mul_cancel₀ _ hR_pos.ne']

theorem twoLayerScaledProfile_ge_sigmaQ {f h : ℝ → ℝ} {σ₀ σQ σBar R s : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar)
    (hR : criticalRadius f σ₀ σQ σBar ≤ R) (hs : twoLayerEta f h σ₀ σQ σBar R ≤ s) :
    σQ ≤ twoLayerScaledProfile f h σ₀ σQ σBar R s := by
  have hR_pos := (criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar).trans_le hR
  rw [twoLayerScaledProfile_eq_proliferating]
  refine proliferatingProfile_ge_sigmaQ hA1 hQ
    (twoLayerRadius_twoLayerCoreRadius hA1 hQ hQBar hR).1 (s * R) ?_
  rw [← twoLayerEta_mul_radius hA1 hQ hQBar hR]
  exact mul_le_mul_of_nonneg_right hs hR_pos.le

theorem twoLayerScaledProfile_at_eta {f h : ℝ → ℝ} {σ₀ σQ σBar R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar)
    (hR : criticalRadius f σ₀ σQ σBar ≤ R) :
    twoLayerScaledProfile f h σ₀ σQ σBar R (twoLayerEta f h σ₀ σQ σBar R) = σQ := by
  rw [twoLayerScaledProfile_eq_proliferating, twoLayerEta_mul_radius hA1 hQ hQBar hR,
    proliferatingProfile_at_rho hA1 (twoLayerRadius_twoLayerCoreRadius hA1 hQ hQBar hR).1]

theorem twoLayerScaledProfile_at_one {f h : ℝ → ℝ} {σ₀ σQ σBar R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar)
    (hR : criticalRadius f σ₀ σQ σBar ≤ R) :
    twoLayerScaledProfile f h σ₀ σQ σBar R 1 = σBar := by
  rw [twoLayerScaledProfile_eq_proliferating, one_mul, proliferatingProfile_def]
  have hEq := (twoLayerRadius_twoLayerCoreRadius hA1 hQ hQBar hR).2
  rw [twoLayerRadius_def] at hEq
  simpa [hEq] using shellIVP_shootRadius hA1.isConsumptionRate_f hQ hQBar
    (twoLayerRadius_twoLayerCoreRadius hA1 hQ hQBar hR).1
    (quiescentFlux_nonneg_of hA1 hQ _ (twoLayerRadius_twoLayerCoreRadius hA1 hQ hQBar hR).1)

theorem twoLayerEta_lt_one_of_le {f h : ℝ → ℝ} {σ₀ σQ σBar R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar)
    (hR : criticalRadius f σ₀ σQ σBar ≤ R) : twoLayerEta f h σ₀ σQ σBar R < 1 :=
  (eq_or_lt_of_le hR).elim (fun h ↦ h ▸ (twoLayerEta_at_criticalRadius σ₀ σQ σBar).symm ▸ one_pos)
    fun h ↦ (twoLayerEta_mem_Ioo hA1 hQ hQBar h).2

theorem twoLayerEta_nonneg {f h : ℝ → ℝ} {σ₀ σQ σBar R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar)
    (hR : criticalRadius f σ₀ σQ σBar ≤ R) : 0 ≤ twoLayerEta f h σ₀ σQ σBar R := by
  rw [twoLayerEta_def, shootEta_def, ← twoLayerCoreRadius_def]
  exact div_nonneg (twoLayerRadius_twoLayerCoreRadius hA1 hQ hQBar hR).1
    ((criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar).trans_le hR).le

/-! ### 2. Rescaled Two-Layer BVP and Lemma 2.3 -/

private lemma rescaled_deriv_identities {v : ℝ → ℝ} {ρ R η s : ℝ} (hR : 0 < R)
    (hv : ContDiffOn ℝ 2 v (Ici ρ)) (hηR : η * R = ρ) (hs : η < s) :
    let u := fun x ↦ v (x * R)
    HasDerivAt u (R * deriv v (s * R)) s ∧
      HasDerivAt (deriv u) (R ^ 2 * deriv (deriv v) (s * R)) s := by
  intro u
  have hsr : ρ < s * R := by rw [← hηR]; exact mul_lt_mul_of_pos_right hs hR
  have hd1 : ∀ x, η < x → HasDerivAt u (R * deriv v (x * R)) x := fun x hx ↦ by
    have hxr : ρ < x * R := by rw [← hηR]; exact mul_lt_mul_of_pos_right hx hR
    exact (((hv.differentiableOn two_ne_zero (x * R) hxr.le).differentiableAt
      (Ici_mem_nhds hxr)).hasDerivAt.comp x ((hasDerivAt_id x).mul_const R)).congr_deriv (by ring)
  have h_ev : deriv u =ᶠ[𝓝 s] fun x ↦ R * deriv v (x * R) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hs) fun x hx ↦ (hd1 x hx).deriv
  have heq : derivWithin v (Ici ρ) =ᶠ[𝓝 (s * R)] deriv v :=
    Filter.eventually_of_mem (Ioi_mem_nhds hsr) fun _ hy ↦ derivWithin_of_mem_nhds (Ici_mem_nhds hy)
  have hdv2 := (((hv.derivWithin (uniqueDiffOn_Ici ρ) (m := 1) le_rfl).differentiableOn
    one_ne_zero (s * R) hsr.le).differentiableAt (Ici_mem_nhds hsr)).hasDerivAt
  have hdv2' := (hdv2.congr_of_eventuallyEq heq.symm).congr_deriv (by rw [heq.deriv_eq])
  exact ⟨hd1 s hs,
    (((hdv2'.comp s ((hasDerivAt_id s).mul_const R)).const_mul R).congr_of_eventuallyEq
      h_ev).congr_deriv (by ring)⟩

/-- Existence and uniqueness for the rescaled two-layer boundary value problem `(2.7)`. -/
theorem lem2_3_existsUnique {f h : ℝ → ℝ} {σ₀ σQ σBar R : ℝ} (hA1 : ConditionA1 f h σ₀ σQ)
    (hQ : σ₀ < σQ) (hQBar : σQ < σBar) (hR : criticalRadius f σ₀ σQ σBar ≤ R) :
    IsScaledTwoLayerBVP f (quiescentFlux h σ₀ σQ) σ₀ σQ σBar R
        (twoLayerScaledProfile f h σ₀ σQ σBar R) (twoLayerEta f h σ₀ σQ σBar R) ∧
      ∀ (u : ℝ → ℝ) (η : ℝ), IsScaledTwoLayerBVP f (quiescentFlux h σ₀ σQ) σ₀ σQ σBar R u η →
        η = twoLayerEta f h σ₀ σQ σBar R ∧
          EqOn u (twoLayerScaledProfile f h σ₀ σQ σBar R) (Icc η 1) := by
  have hR_pos := (criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar).trans_le hR
  set ρ₀ := twoLayerCoreRadius f h σ₀ σQ σBar R; set η₀ := twoLayerEta f h σ₀ σQ σBar R
  set u₀ := twoLayerScaledProfile f h σ₀ σQ σBar R
  have hu₀_eq : u₀ = fun s ↦ proliferatingProfile f h σ₀ σQ ρ₀ (s * R) :=
    funext fun s ↦ twoLayerScaledProfile_eq_proliferating f h σ₀ σQ σBar R s
  obtain ⟨hρ₀0, _⟩ := twoLayerRadius_twoLayerCoreRadius hA1 hQ hQBar hR
  have hη₀_nn := twoLayerEta_nonneg hA1 hQ hQBar hR
  have hη₀_lt := twoLayerEta_lt_one_of_le hA1 hQ hQBar hR
  have hη₀R := twoLayerEta_mul_radius hA1 hQ hQBar hR
  have hprof := contDiffOn_proliferatingProfile hA1 hρ₀0
  have hmaps0 : MapsTo (fun s ↦ s * R) (Icc η₀ 1) (Ici ρ₀) := fun s hs ↦ by
    dsimp [ρ₀]; rw [← hη₀R]; exact mul_le_mul_of_nonneg_right hs.1 hR_pos.le
  have hderiv_eta : HasDerivWithinAt u₀ (R * quiescentFlux h σ₀ σQ (η₀ * R)) (Icc η₀ 1) η₀ := by
    have hivp := (lem2_2_existsUnique hA1 hQ hρ₀0 (b := R + 1)
      (by linarith [twoLayerCoreRadius_lt_self hA1 hQ hQBar hR])).1.derivWithin_rho
    have hcomp := hivp.comp_of_eq η₀ ((hasDerivWithinAt_id η₀ (Icc η₀ 1)).mul_const R)
      (fun s hs ↦ ⟨hmaps0 hs, by change s * R < R + 1; nlinarith [hs.2, hR_pos]⟩)
      (by simpa using hη₀R.symm)
    rw [hu₀_eq]; exact hcomp.congr_deriv (by rw [one_mul, hη₀R, mul_comm])
  refine ⟨⟨hη₀_nn, hη₀_lt,
    hu₀_eq ▸ hprof.continuousOn.comp (continuousOn_id.mul continuousOn_const) hmaps0,
    hu₀_eq ▸ hprof.comp (contDiffOn_id.mul contDiffOn_const) (fun _ hs ↦ hmaps0 ⟨hs.1.le, hs.2⟩),
    fun _ hs ↦ hQ.le.trans (twoLayerScaledProfile_ge_sigmaQ hA1 hQ hQBar hR hs.1),
    twoLayerScaledProfile_at_eta hA1 hQ hQBar hR, hderiv_eta,
    twoLayerScaledProfile_at_one hA1 hQ hQBar hR, fun s hs ↦ ?_⟩, fun u η hu ↦ ?_⟩
  · have hs_pos : 0 < s := hη₀_nn.trans_lt hs.1
    have hsr : ρ₀ < s * R := by dsimp [ρ₀]; rw [← hη₀R]; exact mul_lt_mul_of_pos_right hs.1 hR_pos
    obtain ⟨hda1, hda2⟩ := rescaled_deriv_identities hR_pos hprof hη₀R hs.1
    have hode := (lem2_2_existsUnique hA1 hQ hρ₀0 (by nlinarith : ρ₀ < s * R + 1)).1.ode (s * R)
      ⟨hsr, lt_add_one _⟩
    rw [radialLaplacian_def] at hode ⊢; rw [hu₀_eq, hda1.deriv, hda2.deriv]
    calc R ^ 2 * deriv (deriv (proliferatingProfile f h σ₀ σQ ρ₀)) (s * R) +
          2 / s * (R * deriv (proliferatingProfile f h σ₀ σQ ρ₀) (s * R))
        = R ^ 2 * (deriv (deriv (proliferatingProfile f h σ₀ σQ ρ₀)) (s * R) +
            2 / (s * R) * deriv (proliferatingProfile f h σ₀ σQ ρ₀) (s * R)) := by
          field_simp [hs_pos.ne', hR_pos.ne']
      _ = R ^ 2 * f (proliferatingProfile f h σ₀ σQ ρ₀ (s * R)) := by rw [hode]
  · set ρ := η * R; set v : ℝ → ℝ := fun r ↦ u (r / R)
    have hρ0 : 0 ≤ ρ := mul_nonneg hu.eta_nonneg hR_pos.le
    have hρR : ρ < R := by nlinarith [hu.eta_lt_one]
    have hmaps_cc : MapsTo (fun r ↦ r / R) (Icc ρ R) (Icc η 1) := fun _ hr ↦
      ⟨(le_div_iff₀ hR_pos).mpr hr.1, (div_le_one hR_pos).mpr hr.2⟩
    have hv_ivp : IsProliferatingIVP f σ₀ σQ ρ (quiescentFlux h σ₀ σQ ρ) R v := by
      have hd_v : HasDerivWithinAt v (quiescentFlux h σ₀ σQ ρ) (Ico ρ R) ρ := by
        have hcomp := hu.derivWithin_eta.comp_of_eq ρ
          ((hasDerivWithinAt_id ρ (Ico ρ R)).div_const R)
          (fun _ hr ↦ hmaps_cc ⟨hr.1, hr.2.le⟩) (by dsimp [ρ]; field_simp [hR_pos.ne'])
        have hdiv : R * quiescentFlux h σ₀ σQ (η * R) * (1 / R) = quiescentFlux h σ₀ σQ ρ := by
          dsimp [ρ]; field_simp [hR_pos.ne']
        rwa [hdiv] at hcomp
      refine ⟨hρR, hu.continuousOn.comp (continuousOn_id.div_const R)
          fun _ hr ↦ hmaps_cc ⟨hr.1, hr.2.le⟩,
        hu.contDiffOn_Ioc.comp (contDiffOn_id.div_const R) fun _ hr ↦
          ⟨(lt_div_iff₀ hR_pos).mpr hr.1, (div_le_one hR_pos).mpr hr.2.le⟩,
        fun _ hr ↦ hu.ge_sigma0 _ (hmaps_cc ⟨hr.1, hr.2.le⟩),
        by dsimp [v, ρ]; rw [mul_div_cancel_right₀ _ hR_pos.ne', hu.at_eta], hd_v, fun r hr ↦ ?_⟩
      have hs_mem : r / R ∈ Ioo η 1 := ⟨(lt_div_iff₀ hR_pos).mpr hr.1, (div_lt_one hR_pos).mpr hr.2⟩
      have hu_c2 := hu.contDiffOn_Ioc.mono Ioo_subset_Ioc_self
      have hda1 : HasDerivAt v (deriv u (r / R) / R) r :=
        ((hasDerivAt_of_contDiffOn_isOpen isOpen_Ioo hu_c2 hs_mem).comp r
          ((hasDerivAt_id r).div_const R)).congr_deriv (by simp [div_eq_mul_inv])
      have hev : deriv v =ᶠ[𝓝 r] fun x ↦ deriv u (x / R) / R :=
        Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun x hx ↦
          (((hasDerivAt_of_contDiffOn_isOpen isOpen_Ioo hu_c2
            ⟨(lt_div_iff₀ hR_pos).mpr hx.1, (div_lt_one hR_pos).mpr hx.2⟩).comp x
            ((hasDerivAt_id x).div_const R)).congr_deriv (by simp [div_eq_mul_inv])).deriv
      have hda2 : HasDerivAt (deriv v) (deriv (deriv u) (r / R) / R ^ 2) r :=
        (((hasDerivAt_deriv_of_contDiffOn_isOpen isOpen_Ioo hu_c2 hs_mem).comp r
          ((hasDerivAt_id r).div_const R)).div_const R |>.congr_of_eventuallyEq hev).congr_deriv
          (by ring)
      have hode := hu.ode (r / R) hs_mem
      rw [radialLaplacian_def] at hode ⊢; rw [hda1.deriv, hda2.deriv]
      calc deriv (deriv u) (r / R) / R ^ 2 + 2 / r * (deriv u (r / R) / R)
          = (deriv (deriv u) (r / R) + 2 / (r / R) * deriv u (r / R)) / R ^ 2 := by
            field_simp [hR_pos.ne', (hρ0.trans_lt hr.1).ne']
        _ = f (v r) := by rw [hode]; field_simp [hR_pos.ne']; rfl
    have heq_v : EqOn v (proliferatingProfile f h σ₀ σQ ρ) (Icc ρ R) :=
      ((lem2_2_existsUnique hA1 hQ hρ0 hρR).2 v hv_ivp).of_subset_closure
        (hu.continuousOn.comp (continuousOn_id.div_const R) hmaps_cc)
        ((contDiffOn_proliferatingProfile hA1 hρ0).continuousOn.mono Icc_subset_Ici_self)
        Ico_subset_Icc_self (closure_Ico hρR.ne ▸ Subset.rfl)
    have hshoot_eq : twoLayerRadius f h σ₀ σQ σBar ρ = R := by
      rw [twoLayerRadius_def]; refine (eq_shootRadius_of_eq hA1.isConsumptionRate_f hQ hQBar hρ0
        (quiescentFlux_nonneg_of hA1 hQ ρ hρ0) hρR.le ?_).symm
      rw [← proliferatingProfile_def, ← heq_v (right_mem_Icc.mpr hρR.le)]
      dsimp [v]; rw [div_self hR_pos.ne', hu.at_one]
    have hρ_eq : ρ = ρ₀ := by
      change ρ = twoLayerCoreRadius f h σ₀ σQ σBar R
      rw [← hshoot_eq]; exact (twoLayerCoreRadius_twoLayerRadius hA1 hQ hQBar hρ0).symm
    have hη_eq : η = η₀ := by
      change η = twoLayerEta f h σ₀ σQ σBar R
      rw [twoLayerEta_def, shootEta_def, ← twoLayerCoreRadius_def]
      change η = ρ₀ / R
      rw [← hρ_eq]; dsimp [ρ]; field_simp [hR_pos.ne']
    refine ⟨hη_eq, fun s hs ↦ ?_⟩; rw [hu₀_eq]
    have hsr : s * R ∈ Icc ρ R := by
      have hs' : s * R ∈ Icc ρ₀ R := by
        dsimp [ρ₀]; rw [← hη₀R]
        exact ⟨mul_le_mul_of_nonneg_right (hη_eq ▸ hs.1 : η₀ ≤ s) hR_pos.le,
          mul_le_of_le_one_left hR_pos.le hs.2⟩
      rwa [hρ_eq]
    simpa [v, mul_div_cancel_right₀ _ hR_pos.ne', hρ_eq] using heq_v hsr

private lemma tendsto_twoLayerScaledProfile_Rc_right {f h : ℝ → ℝ} {σ₀ σQ σBar s : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar) (hs0 : 0 < s)
    (hs1 : s ≤ 1) :
    Tendsto (fun R ↦ twoLayerScaledProfile f h σ₀ σQ σBar R s)
      (𝓝[>] (criticalRadius f σ₀ σQ σBar))
      (𝓝 (twoLayerScaledProfile f h σ₀ σQ σBar (criticalRadius f σ₀ σQ σBar) s)) := by
  set Rc := criticalRadius f σ₀ σQ σBar
  have hRc_pos := criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar
  have hρ_lim : Tendsto (twoLayerCoreRadius f h σ₀ σQ σBar) (𝓝[>] Rc) (𝓝 0) := by
    have h1 := ((continuousOn_twoLayerCoreRadius hA1 hQ hQBar Rc self_mem_Ici).mono
      Ioi_subset_Ici_self).tendsto
    rwa [twoLayerCoreRadius_at_criticalRadius] at h1
  have hη_lim : Tendsto (twoLayerEta f h σ₀ σQ σBar) (𝓝[>] Rc) (𝓝 0) := by
    have h1 := ((continuousOn_twoLayerEta hA1 hQ hQBar Rc self_mem_Ici).mono
      Ioi_subset_Ici_self).tendsto
    rwa [twoLayerEta_at_criticalRadius] at h1
  set M := (1 / 3 : ℝ) * h σQ + 1
  have hM : 0 < M := by dsimp [M]; linarith [hA1.h_pos hQ]
  obtain ⟨C, _, hbound⟩ := shellIVP_sub_shellSolZero_le_mul_sq hA1.isConsumptionRate_f hQ.le
    (show 0 ≤ Rc + 1 by linarith) hM.le
  rw [twoLayerScaledProfile_eq_proliferating, twoLayerCoreRadius_at_criticalRadius,
    proliferatingProfile_zero]
  set v₀ := shellSolZero f σ₀ σQ
  have hv₀_tend : Tendsto (fun R ↦ v₀ (s * R)) (𝓝[>] Rc) (𝓝 (v₀ (s * Rc))) :=
    ((continuousOn_shellSolZero hA1.isConsumptionRate_f σQ) (s * Rc)
      (mul_nonneg hs0.le hRc_pos.le)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_of_mem self_mem_nhdsWithin fun _ hR ↦
          mul_nonneg hs0.le (hRc_pos.trans hR).le))
  have h_diff : Tendsto (fun R ↦ twoLayerScaledProfile f h σ₀ σQ σBar R s - v₀ (s * R))
      (𝓝[>] Rc) (𝓝 0) := by
    have h_zero : Tendsto (fun R ↦ C * (twoLayerCoreRadius f h σ₀ σQ σBar R) ^ 2)
        (𝓝[>] Rc) (𝓝 0) := by
      have hc : Continuous (fun ρ : ℝ ↦ C * ρ ^ 2) := continuous_const.mul (continuous_pow 2)
      simpa [Function.comp_def] using (hc.tendsto 0).comp hρ_lim
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_zero)
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by linarith : Rc < Rc + 1)),
      hρ_lim (gt_mem_nhds one_pos), hη_lim (gt_mem_nhds hs0)] with R hR hR1 hρ1 hη_lt
    have hR_pos := hRc_pos.trans hR
    have hρ_pos := twoLayerCoreRadius_pos_of_gt hA1 hQ hQBar hR
    have hsr_ge : twoLayerCoreRadius f h σ₀ σQ σBar R ≤ s * R := by
      rw [← twoLayerEta_mul_radius hA1 hQ hQBar hR.le]
      exact mul_le_mul_of_nonneg_right hη_lt.le hR_pos.le
    rw [Real.norm_eq_abs, twoLayerScaledProfile_eq_proliferating, proliferatingProfile_def]
    exact hbound (twoLayerCoreRadius f h σ₀ σQ σBar R) ⟨hρ_pos.le, hρ1.le⟩
      (quiescentFlux h σ₀ σQ (twoLayerCoreRadius f h σ₀ σQ σBar R))
      ⟨(quiescentFlux_pos hA1 hQ hρ_pos).le,
        by have := (quiescentFlux_lt hA1 hQ hρ_pos).le; dsimp [M]; nlinarith⟩
      (s * R) ⟨hsr_ge, (mul_le_of_le_one_left hR_pos.le hs1).trans (hR1.le.trans (le_max_left _ _))⟩
  simpa using h_diff.add hv₀_tend

/-- Lemma 2.3(i): `U(·, η(R), R)` is strictly increasing on `[η(R), 1]`,
`∂_R U(s, η(R), R) < 0` on `(η(R), 1)` for `R > R_c`, and `R ↦ U(s, η(R), R)` is strictly
decreasing on `[R₁, R₂]` (`R_c ≤ R₁ < R₂`) for every `s ∈ [η(R₂), 1)`. -/
theorem lem2_3_i {f h : ℝ → ℝ} {σ₀ σQ σBar : ℝ} (hA1 : ConditionA1 f h σ₀ σQ)
    (hQ : σ₀ < σQ) (hQBar : σQ < σBar) :
    (∀ R ≥ criticalRadius f σ₀ σQ σBar,
      StrictMonoOn (twoLayerScaledProfile f h σ₀ σQ σBar R)
        (Icc (twoLayerEta f h σ₀ σQ σBar R) 1)) ∧
    (∀ R > criticalRadius f σ₀ σQ σBar, ∀ s ∈ Ioo (twoLayerEta f h σ₀ σQ σBar R) 1,
      deriv (fun R' ↦ twoLayerScaledProfile f h σ₀ σQ σBar R' s) R < 0) ∧
    (∀ R₁ R₂ s, criticalRadius f σ₀ σQ σBar ≤ R₁ → R₁ < R₂ →
      s ∈ Ico (twoLayerEta f h σ₀ σQ σBar R₂) 1 →
      twoLayerScaledProfile f h σ₀ σQ σBar R₂ s <
        twoLayerScaledProfile f h σ₀ σQ σBar R₁ s) := by
  set Rc := criticalRadius f σ₀ σQ σBar
  have hRc_pos := criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar
  have hmono_s : ∀ R ≥ Rc, StrictMonoOn (twoLayerScaledProfile f h σ₀ σQ σBar R)
      (Icc (twoLayerEta f h σ₀ σQ σBar R) 1) := fun R hR s₁ hs₁ s₂ hs₂ h12 ↦ by
    have hR_pos := hRc_pos.trans_le hR
    have hηR := twoLayerEta_mul_radius hA1 hQ hQBar hR
    rw [twoLayerScaledProfile_eq_proliferating, twoLayerScaledProfile_eq_proliferating]
    refine (lem2_2_i hA1 hQ (twoLayerRadius_twoLayerCoreRadius hA1 hQ hQBar hR).1).1 ?_ ?_
      (mul_lt_mul_of_pos_right h12 hR_pos)
    · change twoLayerCoreRadius f h σ₀ σQ σBar R ≤ s₁ * R; rw [← hηR]
      exact mul_le_mul_of_nonneg_right hs₁.1 hR_pos.le
    · change twoLayerCoreRadius f h σ₀ σQ σBar R ≤ s₂ * R; rw [← hηR]
      exact mul_le_mul_of_nonneg_right hs₂.1 hR_pos.le
  have hderiv_neg := (twoLayer_shooting_props hA1 hQ hQBar).2.2.2.2.2.2
  have hanti_pos : ∀ R₁ R₂ s, Rc < R₁ → R₁ < R₂ → s ∈ Ico (twoLayerEta f h σ₀ σQ σBar R₂) 1 →
      twoLayerScaledProfile f h σ₀ σQ σBar R₂ s < twoLayerScaledProfile f h σ₀ σQ σBar R₁ s := by
    intro R₁ R₂ s hR₁ h12 hs
    have hs_pos : 0 < s := (twoLayerEta_mem_Ioo hA1 hQ hQBar (hR₁.trans h12)).1.trans_le hs.1
    have hc1 := ((twoLayer_shooting_props hA1 hQ hQBar).2.2.2.1.comp
      (contDiffOn_id.prodMk contDiffOn_const) fun _ hR' ↦ ⟨hR', hs_pos⟩).mono
      fun _ (hx : _ ∈ Icc R₁ R₂) ↦ hR₁.trans_le hx.1
    refine strictAntiOn_of_deriv_neg (convex_Icc R₁ R₂) hc1.continuousOn (fun R' hR' ↦ ?_)
      (left_mem_Icc.mpr h12.le) (right_mem_Icc.mpr h12.le) h12
    rw [interior_Icc] at hR'
    exact hderiv_neg R' (hR₁.trans hR'.1) s ⟨(strictMonoOn_twoLayerEta hA1 hQ hQBar
      (hR₁.trans hR'.1).le (hR₁.trans h12).le hR'.2).trans_le hs.1, hs.2⟩
  refine ⟨hmono_s, hderiv_neg, fun R₁ R₂ s hR₁ h12 hs ↦ ?_⟩
  rcases eq_or_lt_of_le hR₁ with rfl | hR₁_gt
  · have hs_pos : 0 < s := (twoLayerEta_mem_Ioo hA1 hQ hQBar h12).1.trans_le hs.1
    set Rm := (Rc + R₂) / 2
    have hRm_gt : Rc < Rm := by dsimp [Rm]; linarith
    have hRm_lt : Rm < R₂ := by dsimp [Rm]; linarith
    have hη_Rm := strictMonoOn_twoLayerEta hA1 hQ hQBar hRm_gt.le h12.le hRm_lt
    have hle_Rc := ContinuousWithinAt.closure_le (s := Ioo Rc Rm) (x := Rc)
      (by rw [closure_Ioo hRm_gt.ne]; exact left_mem_Icc.mpr hRm_gt.le)
      continuousWithinAt_const ((continuousWithinAt_Ioi_iff_Ici.mp
        (tendsto_twoLayerScaledProfile_Rc_right hA1 hQ hQBar hs_pos hs.2.le)).mono
          fun _ hx ↦ hx.1.le)
      fun R' hR' ↦ (hanti_pos R' Rm s hR'.1 hR'.2 ⟨hη_Rm.le.trans hs.1, hs.2⟩).le
    exact (hanti_pos Rm R₂ s hRm_gt hRm_lt hs).trans_le hle_Rc
  · exact hanti_pos R₁ R₂ s hR₁_gt h12 hs

/-- Lemma 2.3(ii): `U(·, η(R), R)` is strictly convex on `[η(R), 1]`,
with `U_{ss} > 0` on `[η(R), 1]` and `U_{ss}(s, η(R), R) ≥ (1 / s) U_s(s, η(R), R) > 0`
for `s ∈ (η(R), 1]`. -/
theorem lem2_3_ii {f h : ℝ → ℝ} {σ₀ σQ σBar R : ℝ} (hA1 : ConditionA1 f h σ₀ σQ)
    (hQ : σ₀ < σQ) (hQBar : σQ < σBar) (hR : criticalRadius f σ₀ σQ σBar ≤ R) :
    StrictConvexOn ℝ (Icc (twoLayerEta f h σ₀ σQ σBar R) 1)
        (twoLayerScaledProfile f h σ₀ σQ σBar R) ∧
      (∀ s ∈ Icc (twoLayerEta f h σ₀ σQ σBar R) 1,
        0 < derivWithin (derivWithin (twoLayerScaledProfile f h σ₀ σQ σBar R)
          (Icc (twoLayerEta f h σ₀ σQ σBar R) 1))
          (Icc (twoLayerEta f h σ₀ σQ σBar R) 1) s) ∧
      (∀ s ∈ Ioc (twoLayerEta f h σ₀ σQ σBar R) 1,
        0 < (1 / s) * deriv (twoLayerScaledProfile f h σ₀ σQ σBar R) s ∧
          (1 / s) * deriv (twoLayerScaledProfile f h σ₀ σQ σBar R) s ≤
            deriv (deriv (twoLayerScaledProfile f h σ₀ σQ σBar R)) s) := by
  have hR_pos := (criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar).trans_le hR
  set ρ := twoLayerCoreRadius f h σ₀ σQ σBar R; set η := twoLayerEta f h σ₀ σQ σBar R
  set u := twoLayerScaledProfile f h σ₀ σQ σBar R
  have hu_eq : u = fun s ↦ proliferatingProfile f h σ₀ σQ ρ (s * R) :=
    funext fun s ↦ twoLayerScaledProfile_eq_proliferating f h σ₀ σQ σBar R s
  have hρ0 := (twoLayerRadius_twoLayerCoreRadius hA1 hQ hQBar hR).1
  have hηR := twoLayerEta_mul_radius hA1 hQ hQBar hR
  have hη_lt := twoLayerEta_lt_one_of_le hA1 hQ hQBar hR
  obtain ⟨hd2_pos, hconv⟩ := lem2_2_ii hA1 hQ hρ0
  have hmaps : MapsTo (fun s ↦ s * R) (Icc η 1) (Ici ρ) := fun _ hs ↦ by
    dsimp only [ρ]; rw [← hηR]; exact mul_le_mul_of_nonneg_right hs.1 hR_pos.le
  have hstrict_conv : StrictConvexOn ℝ (Icc η 1) u := ⟨convex_Icc η 1, fun s₁ hs₁ s₂ hs₂ hne
      a b ha hb hab ↦ by
    rw [hu_eq]; dsimp only
    simpa [smul_eq_mul, mul_add, add_mul, mul_assoc, mul_left_comm] using
      hconv.2 (hmaps hs₁) (hmaps hs₂) (fun heq ↦ hne (mul_right_cancel₀ hR_pos.ne' heq))
        ha hb hab⟩
  have hd_eq : EqOn (derivWithin u (Icc η 1))
      (fun s ↦ R * derivWithin (proliferatingProfile f h σ₀ σQ ρ) (Ici ρ) (s * R)) (Icc η 1) :=
    fun s hs ↦ by
      have hd_v := ((contDiffOn_proliferatingProfile hA1 hρ0).differentiableOn two_ne_zero
        (s * R) (hmaps hs)).hasDerivWithinAt
      have hcomp := (hd_v.comp s ((hasDerivWithinAt_id s (Icc η 1)).mul_const R) hmaps).congr_deriv
        (by change derivWithin (proliferatingProfile f h σ₀ σQ ρ) (Ici ρ) (s * R) * (1 * R) =
          R * derivWithin (proliferatingProfile f h σ₀ σQ ρ) (Ici ρ) (s * R); ring)
      have hcomp' : HasDerivWithinAt u
          (R * derivWithin (proliferatingProfile f h σ₀ σQ ρ) (Ici ρ) (s * R)) (Icc η 1) s := by
        rw [hu_eq]; simpa only [Function.comp_def, id_eq] using hcomp
      exact hcomp'.derivWithin (uniqueDiffOn_Icc hη_lt s hs)
  have hd2_Icc : ∀ s ∈ Icc η 1, 0 < derivWithin (derivWithin u (Icc η 1)) (Icc η 1) s :=
    fun s hs ↦ by
      have hd_v2 := (((contDiffOn_proliferatingProfile hA1 hρ0).derivWithin (uniqueDiffOn_Ici ρ)
        (m := 1) le_rfl).differentiableOn one_ne_zero (s * R) (hmaps hs)).hasDerivWithinAt
      have hcomp := ((hd_v2.comp s ((hasDerivWithinAt_id s (Icc η 1)).mul_const R) hmaps).const_mul
        R).congr (fun _ hy ↦ hd_eq hy) (hd_eq hs) |>.congr_deriv (by
          change R * (derivWithin (derivWithin (proliferatingProfile f h σ₀ σQ ρ) (Ici ρ)) (Ici ρ)
            (s * R) * (1 * R)) = R ^ 2 * derivWithin (derivWithin
            (proliferatingProfile f h σ₀ σQ ρ) (Ici ρ)) (Ici ρ) (s * R); ring)
      rw [hcomp.derivWithin (uniqueDiffOn_Icc hη_lt s hs)]
      exact mul_pos (sq_pos_of_pos hR_pos) (hd2_pos (s * R) (hmaps hs))
  refine ⟨hstrict_conv, hd2_Icc, fun s hs ↦ ?_⟩
  have hs_pos : 0 < s := (twoLayerEta_nonneg hA1 hQ hQBar hR).trans_lt hs.1
  have hsr : ρ < s * R := by dsimp [ρ]; rw [← hηR]; exact mul_lt_mul_of_pos_right hs.1 hR_pos
  obtain ⟨hdv1, hdv2⟩ := rescaled_deriv_identities hR_pos
    (contDiffOn_proliferatingProfile hA1 hρ0) hηR hs.1
  rw [hu_eq, hdv1.deriv, hdv2.deriv]
  have hgap := proliferatingProfile_deriv2_sub_div_ge hA1 hQ hρ0 hsr
  have hnonneg_gap : 0 ≤ (ρ ^ 3 / (s * R) ^ 3) * (f σQ - h σQ) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hA1.h_le_f_at_Q)
  have hdiv_le : deriv (proliferatingProfile f h σ₀ σQ ρ) (s * R) / (s * R) ≤
      deriv (deriv (proliferatingProfile f h σ₀ σQ ρ)) (s * R) := by linarith
  refine ⟨mul_pos (one_div_pos.mpr hs_pos)
      (mul_pos hR_pos (deriv_proliferatingProfile_pos hA1 hQ hρ0 hsr)), ?_⟩
  calc (1 / s) * (R * deriv (proliferatingProfile f h σ₀ σQ ρ) (s * R))
      = R ^ 2 * (deriv (proliferatingProfile f h σ₀ σQ ρ) (s * R) / (s * R)) := by
        field_simp [hs_pos.ne', hR_pos.ne']
    _ ≤ R ^ 2 * deriv (deriv (proliferatingProfile f h σ₀ σQ ρ)) (s * R) :=
        mul_le_mul_of_nonneg_left hdiv_le (sq_nonneg R)

/-- Lemma 2.3(iii): `η` is continuous and strictly increasing on `[R_c, +∞)`,
`η(R_c) = 0`, and `lim_{R → +∞} η(R) = 1`. -/
theorem lem2_3_iii {f h : ℝ → ℝ} {σ₀ σQ σBar : ℝ} (hA1 : ConditionA1 f h σ₀ σQ)
    (hQ : σ₀ < σQ) (hQBar : σQ < σBar) :
    ContinuousOn (twoLayerEta f h σ₀ σQ σBar) (Ici (criticalRadius f σ₀ σQ σBar)) ∧
      StrictMonoOn (twoLayerEta f h σ₀ σQ σBar) (Ici (criticalRadius f σ₀ σQ σBar)) ∧
      twoLayerEta f h σ₀ σQ σBar (criticalRadius f σ₀ σQ σBar) = 0 ∧
      Tendsto (twoLayerEta f h σ₀ σQ σBar) atTop (𝓝 1) :=
  ⟨continuousOn_twoLayerEta hA1 hQ hQBar, strictMonoOn_twoLayerEta hA1 hQ hQBar,
    twoLayerEta_at_criticalRadius σ₀ σQ σBar, tendsto_twoLayerEta_atTop hA1 hQ hQBar⟩

end Papers.arxiv_2501_04212
