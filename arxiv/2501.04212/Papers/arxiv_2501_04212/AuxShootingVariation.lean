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

public import Papers.arxiv_2501_04212.StationarySolutions

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Auxiliary Shooting Regularity, `R`-Variation, and Erratum 4

Formalizes `auxScaledProfile`, the unified `R`-variation at fixed `K ∈ [0, f(σ̂) / 3)` (`(4.17)`),
joint continuity and `C¹` implicit-function regularity of `auxCoreRadius`, `auxEta`, and
`auxScaledProfile` in `(R, K)` on `(R_c, +∞) × [0, f(σ̂) / 3)` (repairing `(4.8)`), and Erratum 4
(`errata_eq4_8_counterexample`) for `arXiv:2501.04212v1`.

## Source correspondence

- `main.tex`, Section 4 (`(4.8)`, `(4.17)`).

## Formalization Notes

- `(4.8)` asserts `∂ρ/∂R > 0` and `∂ρ/∂K > 0` for `R ≥ R_c`, `0 ≤ K < f(σ̂)/3`. At `R = R_c`,
  `ρ(R_c, K) = 0` identically in `K`, so `∂ρ/∂K(R_c, K) = 0`, and `ρ(R, K) / (R - R_c) → +∞` as
  `R → R_c⁺` (`not_differentiableWithinAt_auxCoreRadius_criticalRadius`). Both strict
  positivities hold on `R > R_c`, `0 ≤ K < f(σ̂)/3`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff NNReal Interval

namespace Papers.arxiv_2501_04212

/-! ### 1. Auxiliary Scaled Profile and Fixed-`K` Shooting Properties -/

/-- Rescaled auxiliary proliferating profile `𝒰(s, R, K) = σ(s R, ρ(R, K), K)`. -/
noncomputable def auxScaledProfile (f : ℝ → ℝ) (σ₀ σHat σBar R K s : ℝ) : ℝ :=
  shootScaledProfile f σ₀ σHat σBar (fun ρ ↦ K * ρ) R s

/-- Definitional unfolding of `auxScaledProfile`. -/
theorem auxScaledProfile_def (f : ℝ → ℝ) (σ₀ σHat σBar R K s : ℝ) :
    auxScaledProfile f σ₀ σHat σBar R K s =
      shootScaledProfile f σ₀ σHat σBar (fun ρ ↦ K * ρ) R s := by rfl

theorem auxScaledProfile_eq_auxProfile (f : ℝ → ℝ) (σ₀ σHat σBar R K s : ℝ) :
    auxScaledProfile f σ₀ σHat σBar R K s =
      auxProfile f σ₀ σHat (auxCoreRadius f σ₀ σHat σBar R K) K (s * R) := by
  rw [auxScaledProfile_def, shootScaledProfile_def, auxProfile_def, auxCoreRadius_def]

/-- Fixed-`K` shooting, `C¹`, monotonicity, and `R`-variation package (`(4.17)`). -/
theorem aux_R_variation {f : ℝ → ℝ} {σ₀ σHat σBar K : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat) :
    let Rc := criticalRadius f σ₀ σHat σBar
    StrictMonoOn (fun ρ ↦ auxRadius f σ₀ σHat σBar ρ K) (Ici 0) ∧
    ContDiffOn ℝ 1 (fun R ↦ auxCoreRadius f σ₀ σHat σBar R K) (Ioi Rc) ∧
    ContDiffOn ℝ 1 (fun R ↦ auxEta f σ₀ σHat σBar R K) (Ioi Rc) ∧
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ auxScaledProfile f σ₀ σHat σBar p.1 K p.2)
      (Ioi Rc ×ˢ Ioi 0) ∧
    (∀ R > Rc, HasDerivAt (fun R' ↦ auxEta f σ₀ σHat σBar R' K)
        (deriv (fun R' ↦ auxEta f σ₀ σHat σBar R' K) R) R ∧
      0 < deriv (fun R' ↦ auxEta f σ₀ σHat σBar R' K) R) ∧
    StrictMonoOn (fun R ↦ auxEta f σ₀ σHat σBar R K) (Ici Rc) ∧
    (∀ R > Rc, ∀ s ∈ Ioo (auxEta f σ₀ σHat σBar R K) 1,
      deriv (fun R' ↦ auxScaledProfile f σ₀ σHat σBar R' K s) R < 0) := by
  dsimp only
  simp_rw [auxRadius_def, auxCoreRadius_def, auxEta_def, auxScaledProfile_def]
  exact deriv_shootEta_pos_and_deriv_shootScaledProfile_neg hf h0Hat hHatBar
    (fun _ hρ ↦ mul_nonneg hK0 hρ) ((continuous_const.mul continuous_id).continuousOn)
    ((contDiff_const.mul contDiff_id).contDiffOn)
    (fun ρ _ ↦ by
      have hd : HasDerivAt (fun τ : ℝ ↦ K * τ) K ρ := by
        simpa using (hasDerivAt_id' ρ).const_mul K
      rw [hd.deriv]; exact hK0)
    (fun ρ _ ↦ by
      have hd : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 * (K * τ)) (3 * K * ρ ^ 2) ρ := by
        convert (hasDerivAt_pow 2 ρ).mul (by simpa using (hasDerivAt_id' ρ).const_mul K) using 1
        ring
      rw [hd.deriv]; nlinarith [sq_nonneg ρ, hK_lt])

theorem auxRadius_auxCoreRadius {f : ℝ → ℝ} {σ₀ σHat σBar R K : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat)
    (hR : criticalRadius f σ₀ σHat σBar ≤ R) :
    0 ≤ auxCoreRadius f σ₀ σHat σBar R K ∧
      auxRadius f σ₀ σHat σBar (auxCoreRadius f σ₀ σHat σBar R K) K = R := by
  have hmono := (aux_R_variation hf h0Hat hHatBar hK0 hK_lt).1
  simp_rw [auxRadius_def] at hmono ⊢
  rw [auxCoreRadius_def]
  exact shootRadius_shootCoreRadius hf h0Hat hHatBar (fun _ hρ ↦ mul_nonneg hK0 hρ)
    ((continuous_const.mul continuous_id).continuousOn) hmono hR

theorem auxCoreRadius_auxRadius {f : ℝ → ℝ} {σ₀ σHat σBar ρ K : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat) (hρ : 0 ≤ ρ) :
    auxCoreRadius f σ₀ σHat σBar (auxRadius f σ₀ σHat σBar ρ K) K = ρ := by
  have hmono := (aux_R_variation hf h0Hat hHatBar hK0 hK_lt).1
  simp_rw [auxRadius_def] at hmono ⊢
  rw [auxCoreRadius_def]
  exact shootCoreRadius_shootRadius hf h0Hat hHatBar (fun _ hτ ↦ mul_nonneg hK0 hτ)
    ((continuous_const.mul continuous_id).continuousOn) hmono hρ

theorem auxCoreRadius_pos_of_gt {f : ℝ → ℝ} {σ₀ σHat σBar R K : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat)
    (hR : criticalRadius f σ₀ σHat σBar < R) : 0 < auxCoreRadius f σ₀ σHat σBar R K := by
  have hmono := (aux_R_variation hf h0Hat hHatBar hK0 hK_lt).1
  simp_rw [auxRadius_def] at hmono
  rw [auxCoreRadius_def]
  exact shootCoreRadius_pos_of_gt hf h0Hat hHatBar (fun _ hρ ↦ mul_nonneg hK0 hρ)
    ((continuous_const.mul continuous_id).continuousOn) hmono hR

theorem auxCoreRadius_lt_self {f : ℝ → ℝ} {σ₀ σHat σBar R K : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat)
    (hR : criticalRadius f σ₀ σHat σBar ≤ R) : auxCoreRadius f σ₀ σHat σBar R K < R := by
  have hmono := (aux_R_variation hf h0Hat hHatBar hK0 hK_lt).1
  simp_rw [auxRadius_def] at hmono
  rw [auxCoreRadius_def]
  exact shootCoreRadius_lt_self hf h0Hat hHatBar (fun _ hρ ↦ mul_nonneg hK0 hρ)
    ((continuous_const.mul continuous_id).continuousOn) hmono hR

theorem continuousOn_auxCoreRadius_R {f : ℝ → ℝ} {σ₀ σHat σBar K : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat) :
    ContinuousOn (fun R ↦ auxCoreRadius f σ₀ σHat σBar R K)
      (Ici (criticalRadius f σ₀ σHat σBar)) := by
  have hmono := (aux_R_variation hf h0Hat hHatBar hK0 hK_lt).1
  simp_rw [auxRadius_def] at hmono
  simp_rw [auxCoreRadius_def]
  exact continuousOn_shootCoreRadius hf h0Hat hHatBar (fun _ hρ ↦ mul_nonneg hK0 hρ)
    ((continuous_const.mul continuous_id).continuousOn) hmono

theorem auxEta_mem_Ioo {f : ℝ → ℝ} {σ₀ σHat σBar R K : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat)
    (hR : criticalRadius f σ₀ σHat σBar < R) : auxEta f σ₀ σHat σBar R K ∈ Ioo (0 : ℝ) 1 := by
  have hmono := (aux_R_variation hf h0Hat hHatBar hK0 hK_lt).1
  simp_rw [auxRadius_def] at hmono
  rw [auxEta_def]
  exact shootEta_mem_Ioo hf h0Hat hHatBar (fun _ hρ ↦ mul_nonneg hK0 hρ)
    ((continuous_const.mul continuous_id).continuousOn) hmono hR

theorem auxEta_nonneg {f : ℝ → ℝ} {σ₀ σHat σBar R K : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat)
    (hR : criticalRadius f σ₀ σHat σBar ≤ R) : 0 ≤ auxEta f σ₀ σHat σBar R K := by
  rw [auxEta_def, shootEta_def, ← auxCoreRadius_def]
  exact div_nonneg (auxRadius_auxCoreRadius hf h0Hat hHatBar hK0 hK_lt hR).1
    ((criticalRadius_pos hf h0Hat hHatBar).trans_le hR).le

theorem auxEta_lt_one_of_le {f : ℝ → ℝ} {σ₀ σHat σBar R K : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat)
    (hR : criticalRadius f σ₀ σHat σBar ≤ R) : auxEta f σ₀ σHat σBar R K < 1 :=
  (eq_or_lt_of_le hR).elim
    (fun h ↦ by rw [← h, auxEta_def, shootEta_at_criticalRadius]; exact one_pos)
    fun h ↦ (auxEta_mem_Ioo hf h0Hat hHatBar hK0 hK_lt h).2

theorem auxEta_mul_radius {f : ℝ → ℝ} {σ₀ σHat σBar R K : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hR : criticalRadius f σ₀ σHat σBar ≤ R) :
    auxEta f σ₀ σHat σBar R K * R = auxCoreRadius f σ₀ σHat σBar R K := by
  have hR_pos := (criticalRadius_pos hf h0Hat hHatBar).trans_le hR
  rw [auxEta_def, shootEta_def, ← auxCoreRadius_def, div_mul_cancel₀ _ hR_pos.ne']

theorem auxCoreRadius_at_criticalRadius (f : ℝ → ℝ) (σ₀ σHat σBar K : ℝ) :
    auxCoreRadius f σ₀ σHat σBar (criticalRadius f σ₀ σHat σBar) K = 0 := by
  rw [auxCoreRadius_def, shootCoreRadius_at_criticalRadius]

theorem auxEta_at_criticalRadius (f : ℝ → ℝ) (σ₀ σHat σBar K : ℝ) :
    auxEta f σ₀ σHat σBar (criticalRadius f σ₀ σHat σBar) K = 0 := by
  rw [auxEta_def, shootEta_at_criticalRadius]

theorem continuousOn_auxEta_R {f : ℝ → ℝ} {σ₀ σHat σBar K : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat) :
    ContinuousOn (fun R ↦ auxEta f σ₀ σHat σBar R K) (Ici (criticalRadius f σ₀ σHat σBar)) :=
  ((continuousOn_auxCoreRadius_R hf h0Hat hHatBar hK0 hK_lt).div continuousOn_id fun R hR ↦
    ((criticalRadius_pos hf h0Hat hHatBar).trans_le hR).ne').congr fun R _ ↦ by
      simp only [Pi.div_apply, id_eq]
      rw [auxEta_def, shootEta_def, ← auxCoreRadius_def]

theorem auxScaledProfile_at_eta {f : ℝ → ℝ} {σ₀ σHat σBar R K : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat)
    (hR : criticalRadius f σ₀ σHat σBar ≤ R) :
    auxScaledProfile f σ₀ σHat σBar R K (auxEta f σ₀ σHat σBar R K) = σHat := by
  rw [auxScaledProfile_eq_auxProfile, auxEta_mul_radius hf h0Hat hHatBar hR, auxProfile_def]
  exact shellIVP_at_rho hf σHat (auxRadius_auxCoreRadius hf h0Hat hHatBar hK0 hK_lt hR).1 _

theorem auxScaledProfile_at_one {f : ℝ → ℝ} {σ₀ σHat σBar R K : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat)
    (hR : criticalRadius f σ₀ σHat σBar ≤ R) :
    auxScaledProfile f σ₀ σHat σBar R K 1 = σBar := by
  rw [auxScaledProfile_eq_auxProfile, one_mul, auxProfile_def]
  obtain ⟨hρ0, hReq⟩ := auxRadius_auxCoreRadius hf h0Hat hHatBar hK0 hK_lt hR
  rw [auxRadius_def] at hReq
  simpa [hReq] using shellIVP_shootRadius hf h0Hat hHatBar hρ0 (mul_nonneg hK0 hρ0)

theorem auxScaledProfile_ge_sigmaHat {f : ℝ → ℝ} {σ₀ σHat σBar R K s : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat)
    (hR : criticalRadius f σ₀ σHat σBar ≤ R) (hs : auxEta f σ₀ σHat σBar R K ≤ s) :
    σHat ≤ auxScaledProfile f σ₀ σHat σBar R K s := by
  have hR_pos := (criticalRadius_pos hf h0Hat hHatBar).trans_le hR
  rw [auxScaledProfile_eq_auxProfile, auxProfile_def]
  obtain ⟨hρ0, _⟩ := auxRadius_auxCoreRadius hf h0Hat hHatBar hK0 hK_lt hR
  refine shellIVP_ge_sigmaHat hf h0Hat.le hρ0 (mul_nonneg hK0 hρ0) (s * R) ?_
  rw [← auxEta_mul_radius hf h0Hat hHatBar hR (K := K)]
  exact mul_le_mul_of_nonneg_right hs hR_pos.le

theorem strictMonoOn_auxScaledProfile_s {f : ℝ → ℝ} {σ₀ σHat σBar R K : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat)
    (hR : criticalRadius f σ₀ σHat σBar ≤ R) :
    StrictMonoOn (auxScaledProfile f σ₀ σHat σBar R K) (Icc (auxEta f σ₀ σHat σBar R K) 1) := by
  intro s₁ hs₁ s₂ hs₂ h12
  have hR_pos := (criticalRadius_pos hf h0Hat hHatBar).trans_le hR
  have hηR := auxEta_mul_radius hf h0Hat hHatBar hR (K := K)
  obtain ⟨hρ0, _⟩ := auxRadius_auxCoreRadius hf h0Hat hHatBar hK0 hK_lt hR
  rw [auxScaledProfile_eq_auxProfile, auxScaledProfile_eq_auxProfile,
    auxProfile_def, auxProfile_def]
  exact strictMonoOn_shellIVP_r hf h0Hat hρ0 (mul_nonneg hK0 hρ0)
    (hηR ▸ mul_le_mul_of_nonneg_right hs₁.1 hR_pos.le)
    (hηR ▸ mul_le_mul_of_nonneg_right hs₂.1 hR_pos.le) (mul_lt_mul_of_pos_right h12 hR_pos)

/-! ### 2. Erratum 4: Breakdown of `(4.8)` at `R = R_c` -/

private lemma shellSolZero_ge_quad {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat : ℝ) {r : ℝ} (hHat : σ₀ < σHat) (hr : 0 ≤ r) :
    σHat + f σHat / 6 * r ^ 2 ≤ shellSolZero f σ₀ σHat r := by
  rw [shellSolZero_eq_integral hf σHat hr]
  have hm := intervalIntegral.integral_mono_on (μ := volume) hr
    ((by fun_prop : ContinuousOn (fun α : ℝ ↦ (f σHat / 3) * α) (Icc 0 r)
      ).intervalIntegrable_of_Icc (μ := volume) hr)
    (((continuousOn_zeroVolterraRHS_shellSolZero hf σHat).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) hr) fun α hα ↦ by
      rw [zeroVolterraRHS_def]
      have hc_u : ContinuousOn
          (fun u : ℝ ↦ u ^ 2 * fExt f σ₀ (shellSolZero f σ₀ σHat (α * u))) (Icc 0 1) :=
        (continuousOn_pow 2).mul ((contDiff_fExt hf).continuous.comp_continuousOn
          ((continuousOn_shellSolZero hf σHat).comp
            (continuous_const.mul continuous_id).continuousOn fun u hu ↦ mul_nonneg hα.1 hu.1))
      have hin := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        ((by fun_prop : ContinuousOn (fun u : ℝ ↦ u ^ 2 * f σHat) (Icc 0 1)
          ).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        (hc_u.intervalIntegrable_of_Icc (μ := volume) zero_le_one) fun u hu ↦ by
          have hge := shellSolZero_ge_sigmaHat hf hHat.le (mul_nonneg hα.1 hu.1)
          rw [fExt_eq_of_ge (hHat.le.trans hge)]
          exact mul_le_mul_of_nonneg_left
            (hf.strictMonoOn.monotoneOn hHat.le (hHat.le.trans hge) hge) (sq_nonneg u)
      rw [intervalIntegral.integral_mul_const, integral_pow] at hin; norm_num at hin
      calc (f σHat / 3) * α = α * (f σHat / 3) := by ring
        _ ≤ α * _ := mul_le_mul_of_nonneg_left (by linarith) hα.1
  have heval : ∫ α in (0 : ℝ)..r, (f σHat / 3) * α = f σHat / 6 * r ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  linarith

/-- Linear-prototype parameter witness: `σ^* < shellSolZero (linearConsumption 1 0) 0 1 8` for
`f(σ) = σ`, `g(σ) = σ - 2`, `σ₀ = 0`, `σ̂ = 1`, `σ̃ = 2`. -/
theorem linear_eight_gt_criticalNutrient :
    criticalNutrient (linearConsumption 1 0) (linearProliferation 1 2) 0 1 <
      shellSolZero (linearConsumption 1 0) 0 1 8 := by
  let f := linearConsumption 1 0; let g := linearProliferation 1 2
  let σBar := shellSolZero f 0 1 8
  have hf : IsConsumptionRate f 0 :=
    (conditionA1_linear (lam1 := 1) (lam2 := 1 / 2) (σ₀ := 0) (σQ := 1)
      (by norm_num) (by norm_num) (by norm_num)).isConsumptionRate_f
  have hA2 : ConditionA2 g 0 2 := conditionA2_linear (by norm_num) (by norm_num)
  have hQBar : (1 : ℝ) < σBar := by
    have hq := shellSolZero_ge_quad hf 1 zero_lt_one (by norm_num : (0 : ℝ) ≤ 8)
    simp only [f, linearConsumption_apply, sub_zero, one_mul] at hq
    dsimp [σBar]; linarith
  have hRc_eq : criticalRadius f 0 1 σBar = 8 :=
    (eq_criticalRadius_of_eq hf zero_lt_one hQBar (by norm_num : (0 : ℝ) ≤ 8) rfl).symm
  rw [← criticalGrowthFunc_pos_iff hf hA2 zero_lt_one one_lt_two hQBar, criticalGrowthFunc_def]
  have hc_int : ContinuousOn (fun s ↦ g (criticalScaledProfile f 0 1 σBar s) * s ^ 2)
      (Icc 0 1) := by
    have hcs : ContinuousOn (criticalScaledProfile f 0 1 σBar) (Icc 0 1) :=
      ((continuousOn_shellSolZero hf 1).comp
        (by fun_prop : Continuous (fun s : ℝ ↦ s * criticalRadius f 0 1 σBar)).continuousOn
        fun s (hs : s ∈ Icc (0 : ℝ) 1) ↦ mul_nonneg hs.1
          (criticalRadius_pos hf zero_lt_one hQBar).le).congr
        fun s _ ↦ by rw [Function.comp_apply, criticalScaledProfile_def]
    exact (hA2.contDiffOn_g.continuousOn.comp hcs fun s hs ↦ by
      rw [criticalScaledProfile_def]
      exact zero_le_one.trans (shellSolZero_ge_sigmaHat hf zero_le_one
        (mul_nonneg hs.1 (criticalRadius_pos hf zero_lt_one hQBar).le))).mul
      (continuousOn_id.pow 2)
  have h_add := intervalIntegral.integral_add_adjacent_intervals
    ((hc_int.mono (Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc
      (μ := volume) (by norm_num : (0 : ℝ) ≤ 1 / 2))
    ((hc_int.mono (Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc
      (μ := volume) (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have h_lo : -(1 / 24 : ℝ) ≤ ∫ s in (0 : ℝ)..(1 / 2),
      g (criticalScaledProfile f 0 1 σBar s) * s ^ 2 := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      ((by fun_prop : ContinuousOn (fun s : ℝ ↦ (-1 : ℝ) * s ^ 2) (Icc 0 (1 / 2))
        ).intervalIntegrable_of_Icc (μ := volume) (by norm_num))
      ((hc_int.mono (Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc
        (μ := volume) (by norm_num)) fun s hs ↦ by
        have hge := shellSolZero_ge_sigmaHat hf zero_le_one
          (mul_nonneg hs.1 (criticalRadius_pos hf zero_lt_one hQBar).le)
        rw [criticalScaledProfile_def]; dsimp only [g]
        have hg1 : (-1 : ℝ) ≤ linearProliferation 1 2
            (shellSolZero f 0 1 (s * criticalRadius f 0 1 σBar)) := by
          rw [linearProliferation_apply]; linarith
        exact mul_le_mul_of_nonneg_right hg1 (sq_nonneg s)
    rw [intervalIntegral.integral_const_mul, integral_pow] at hm; norm_num at hm; linarith
  have h_hi : (7 / 24 : ℝ) ≤ ∫ s in (1 / 2 : ℝ)..1,
      g (criticalScaledProfile f 0 1 σBar s) * s ^ 2 := by
    have h4 : (3 : ℝ) ≤ shellSolZero f 0 1 4 := by
      have hq := shellSolZero_ge_quad hf 1 zero_lt_one (by norm_num : (0 : ℝ) ≤ 4)
      simp only [f, linearConsumption_apply, sub_zero, one_mul] at hq
      linarith
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      ((by fun_prop : ContinuousOn (fun s : ℝ ↦ (1 : ℝ) * s ^ 2) (Icc (1 / 2) 1)
        ).intervalIntegrable_of_Icc (μ := volume) (by norm_num))
      ((hc_int.mono (Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc
        (μ := volume) (by norm_num)) fun s hs ↦ by
        have hs8 : 4 ≤ s * criticalRadius f 0 1 σBar := by rw [hRc_eq]; linarith [hs.1]
        have hmono := (strictMonoOn_shellSolZero hf zero_lt_one).monotoneOn
          (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 4)) (mem_Ici.mpr (by linarith [hs8])) hs8
        rw [criticalScaledProfile_def]; dsimp only [g]
        have hg1 : (1 : ℝ) ≤ linearProliferation 1 2
            (shellSolZero f 0 1 (s * criticalRadius f 0 1 σBar)) := by
          rw [linearProliferation_apply]; linarith
        exact mul_le_mul_of_nonneg_right hg1 (sq_nonneg s)
    rw [intervalIntegral.integral_const_mul, integral_pow] at hm; norm_num at hm; linarith
  linarith

/-- At `R = R_c`, `ρ(R_c, K) = 0` identically in `K`, so `∂ρ/∂K(R_c, K) = 0`. -/
theorem deriv_auxCoreRadius_K_at_criticalRadius (f : ℝ → ℝ) (σ₀ σHat σBar K : ℝ) :
    HasDerivAt (fun K' ↦ auxCoreRadius f σ₀ σHat σBar (criticalRadius f σ₀ σHat σBar) K') 0 K ∧
      deriv (fun K' ↦ auxCoreRadius f σ₀ σHat σBar (criticalRadius f σ₀ σHat σBar) K') K = 0 := by
  have heq : (fun K' ↦ auxCoreRadius f σ₀ σHat σBar (criticalRadius f σ₀ σHat σBar) K') =
      fun _ ↦ 0 := funext fun _ ↦ by rw [auxCoreRadius_def, shootCoreRadius_at_criticalRadius]
  rw [heq]; exact ⟨hasDerivAt_const K 0, deriv_const K 0⟩

/-- Right difference quotient blowup at `R = R_c`: `(ρ(R, K) - ρ(R_c, K)) / (R - R_c) → +∞`
as `R → R_c⁺`, so `R ↦ ρ(R, K)` is not right-differentiable at `R = R_c`. -/
theorem tendsto_auxCoreRadius_slope_criticalRadius {f : ℝ → ℝ} {σ₀ σHat σBar K : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat) :
    let Rc := criticalRadius f σ₀ σHat σBar
    Tendsto (fun R ↦ (auxCoreRadius f σ₀ σHat σBar R K -
      auxCoreRadius f σ₀ σHat σBar Rc K) / (R - Rc)) (𝓝[>] Rc) atTop := by
  set Rc := criticalRadius f σ₀ σHat σBar
  have hRc_pos := criticalRadius_pos hf h0Hat hHatBar
  set M := (1 / 3 : ℝ) * f σHat + 1; have hM : 0 ≤ M := by have := hf.pos h0Hat; positivity
  obtain ⟨C, hC, hbound⟩ := shellIVP_sub_shellSolZero_le_mul_sq hf h0Hat.le
    (show 0 ≤ Rc + 1 by linarith) hM
  set v₀ := shellSolZero f σ₀ σHat
  have hv₀_cont := (contDiffOn_shellSolZero_Ioi hf σHat).continuousOn_deriv_of_isOpen
    isOpen_Ioi one_le_two
  obtain ⟨m, hm, hm_min⟩ := isCompact_Icc.exists_isMinOn (s := Icc Rc (Rc + 1))
    ⟨Rc, left_mem_Icc.mpr (by linarith)⟩ (hv₀_cont.mono fun _ h ↦ hRc_pos.trans_le h.1)
  set c₀ := deriv v₀ m
  have hc₀ : 0 < c₀ := deriv_shellSolZero_pos hf h0Hat (hRc_pos.trans_le hm.1)
  have hρ_lim : Tendsto (fun R ↦ auxCoreRadius f σ₀ σHat σBar R K) (𝓝[>] Rc) (𝓝 0) := by
    have h1 := ((continuousOn_auxCoreRadius_R hf h0Hat hHatBar hK0 hK_lt Rc self_mem_Ici).mono
      Ioi_subset_Ici_self).tendsto
    rwa [auxCoreRadius_def, shootCoreRadius_at_criticalRadius] at h1
  have hdiv_top : Tendsto (fun R ↦ (c₀ / C) / auxCoreRadius f σ₀ σHat σBar R K)
      (𝓝[>] Rc) atTop :=
    Tendsto.const_mul_atTop (div_pos hc₀ hC)
      (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hρ_lim, eventually_of_mem self_mem_nhdsWithin fun R hR ↦
          auxCoreRadius_pos_of_gt hf h0Hat hHatBar hK0 hK_lt hR⟩))
  refine tendsto_atTop_mono' _ ?_ hdiv_top
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (lt_add_one Rc)),
    hρ_lim (gt_mem_nhds one_pos)] with R hR hR1 hρ1
  set ρ := auxCoreRadius f σ₀ σHat σBar R K
  have hρ_pos := auxCoreRadius_pos_of_gt hf h0Hat hHatBar hK0 hK_lt hR
  have hρR := auxCoreRadius_lt_self hf h0Hat hHatBar hK0 hK_lt hR.le
  have hS : K * ρ ∈ Icc (0 : ℝ) (M * ρ) :=
    ⟨mul_nonneg hK0 hρ_pos.le, mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) hρ_pos.le⟩
  have h_diff := hbound ρ ⟨hρ_pos.le, hρ1.le⟩ (K * ρ) hS R
    ⟨hρR.le, hR1.le.trans (le_max_left _ _)⟩
  have hv_R : shellIVP f σ₀ σHat ρ (K * ρ) R = σBar := by
    have hEq := (auxRadius_auxCoreRadius hf h0Hat hHatBar hK0 hK_lt hR.le).2
    rw [auxRadius_def] at hEq
    simpa [hEq] using shellIVP_shootRadius hf h0Hat hHatBar hρ_pos.le (mul_nonneg hK0 hρ_pos.le)
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope v₀ hR
    ((continuousOn_shellSolZero hf σHat).mono fun _ hx ↦ hRc_pos.le.trans hx.1)
    (((contDiffOn_shellSolZero_Ioi hf σHat).differentiableOn two_ne_zero).mono fun _ hx ↦
      hRc_pos.trans hx.1)
  have hv_Rc : v₀ Rc = σBar := shellSolZero_criticalRadius hf h0Hat hHatBar
  have hc₀_le : c₀ ≤ (v₀ R - v₀ Rc) / (R - Rc) :=
    hslope ▸ hm_min ⟨hξ.1.le, hξ.2.le.trans hR1.le⟩
  have hv₀_gap : c₀ * (R - Rc) ≤ v₀ R - v₀ Rc := (le_div_iff₀ (sub_pos.mpr hR)).mp hc₀_le
  have hv_gap : v₀ R - v₀ Rc ≤ C * ρ ^ 2 := by
    rw [hv_R, ← hv_Rc, abs_sub_comm] at h_diff
    exact (le_abs_self _).trans h_diff
  have hquad : c₀ * (R - Rc) ≤ C * ρ ^ 2 := hv₀_gap.trans hv_gap
  have h_final : (c₀ / C) / ρ ≤ ρ / (R - Rc) := by
    rw [div_le_div_iff₀ hρ_pos (sub_pos.mpr hR)]
    rw [div_mul_eq_mul_div, div_le_iff₀ hC]; nlinarith
  change (c₀ / C) / ρ ≤ (ρ - auxCoreRadius f σ₀ σHat σBar Rc K) / (R - Rc)
  rwa [auxCoreRadius_at_criticalRadius, sub_zero]

theorem not_differentiableWithinAt_auxCoreRadius_criticalRadius {f : ℝ → ℝ}
    {σ₀ σHat σBar K : ℝ} (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat)
    (hHatBar : σHat < σBar) (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat) :
    let Rc := criticalRadius f σ₀ σHat σBar
    ¬ DifferentiableWithinAt ℝ (fun R ↦ auxCoreRadius f σ₀ σHat σBar R K) (Ici Rc) Rc := by
  intro Rc hd
  have h_slope : Tendsto (fun R ↦ (auxCoreRadius f σ₀ σHat σBar R K -
      auxCoreRadius f σ₀ σHat σBar Rc K) / (R - Rc))
      (𝓝[>] Rc) (𝓝 (derivWithin (fun R ↦ auxCoreRadius f σ₀ σHat σBar R K) (Ici Rc) Rc)) := by
    refine ((hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt).mono_left
      (nhdsWithin_mono Rc (show Ioi Rc ⊆ Ici Rc \ {Rc} from
        fun _ hx ↦ ⟨le_of_lt hx, ne_of_gt hx⟩))).congr' ?_
    filter_upwards with R; simp [slope_def_field]
  exact not_tendsto_atTop_of_tendsto_nhds h_slope
    (tendsto_auxCoreRadius_slope_criticalRadius hf h0Hat hHatBar hK0 hK_lt)

/-- Concrete non-vacuous counterexample for Erratum 4 (`(4.8)` at `R = R_c`) under `(A1)`–`(A3)`
and `σ^* < σ̄`. -/
theorem errata_eq4_8_counterexample :
    let f := linearConsumption 1 0; let h := linearConsumption (1 / 2) 0
    let g := linearProliferation 1 2; let σ₀ : ℝ := 0; let σHat : ℝ := 1
    let σTilde : ℝ := 2; let ν : ℝ := 1; let σBar := shellSolZero f σ₀ σHat 8
    let Rc := criticalRadius f σ₀ σHat σBar
    ConditionA1 f h σ₀ σHat ∧ ConditionA2 g σ₀ σTilde ∧ ConditionA3 g σ₀ σHat σTilde ν ∧
      criticalNutrient f g σ₀ σHat < σBar ∧
      ∀ K ∈ Ico (0 : ℝ) ((1 / 3 : ℝ) * f σHat),
        deriv (fun K' ↦ auxCoreRadius f σ₀ σHat σBar Rc K') K = 0 ∧
        ¬ DifferentiableWithinAt ℝ (fun R ↦ auxCoreRadius f σ₀ σHat σBar R K) (Ici Rc) Rc := by
  dsimp only
  let f := linearConsumption 1 0; let h := linearConsumption (1 / 2) 0
  let g := linearProliferation 1 2; let σBar := shellSolZero f 0 1 8
  have hA1 : ConditionA1 f h 0 1 := conditionA1_linear (by norm_num) (by norm_num) (by norm_num)
  have hA2 : ConditionA2 g 0 2 := conditionA2_linear (by norm_num) (by norm_num)
  have hA3 : ConditionA3 g 0 1 2 1 :=
    conditionA3_linear (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_star : criticalNutrient f g 0 1 < σBar := linear_eight_gt_criticalNutrient
  have hBar0 : (1 : ℝ) < σBar :=
    one_lt_two.trans ((sigmaTilde_lt_criticalNutrient hA1.isConsumptionRate_f hA2 zero_lt_one
      one_lt_two).trans h_star)
  refine ⟨hA1, hA2, hA3, h_star, fun K hK ↦ ⟨(deriv_auxCoreRadius_K_at_criticalRadius f 0 1 σBar
    K).2, not_differentiableWithinAt_auxCoreRadius_criticalRadius hA1.isConsumptionRate_f
      zero_lt_one hBar0 hK.1 hK.2⟩⟩

/-! ### 3. Joint `(R, K)` Continuity, `C¹` Regularity, and `(4.8)` Repair on `R > R_c` -/

/-- Joint continuity of `(R, K) ↦ auxCoreRadius f σ₀ σHat σBar R K` on
`(R_c, +∞) × [0, (1/3) f(σ̂))`. -/
theorem continuousOn_auxCoreRadius_prod {f : ℝ → ℝ} {σ₀ σHat σBar : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar) :
    ContinuousOn (fun p : ℝ × ℝ ↦ auxCoreRadius f σ₀ σHat σBar p.1 p.2)
      (Ioi (criticalRadius f σ₀ σHat σBar) ×ˢ Ico 0 ((1 / 3 : ℝ) * f σHat)) := by
  intro ⟨R₀, K₀⟩ ⟨hR₀, hK₀⟩
  dsimp only at hR₀ hK₀
  set ρ₀ := auxCoreRadius f σ₀ σHat σBar R₀ K₀
  have hρ₀_pos := auxCoreRadius_pos_of_gt hf h0Hat hHatBar hK₀.1 hK₀.2 hR₀
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  set ε' := min (ε / 2) (ρ₀ / 2); have hε' : 0 < ε' := lt_min (half_pos hε) (half_pos hρ₀_pos)
  set ρ₁ := ρ₀ - ε'; set ρ₂ := ρ₀ + ε'
  have hρ₁_pos : 0 < ρ₁ := by dsimp [ρ₁, ε']; linarith [min_le_right (ε / 2) (ρ₀ / 2)]
  have hReq₀ := (auxRadius_auxCoreRadius hf h0Hat hHatBar hK₀.1 hK₀.2 hR₀.le).2
  have hR_mono₀ := (aux_R_variation hf h0Hat hHatBar hK₀.1 hK₀.2).1
  have hlow : auxRadius f σ₀ σHat σBar ρ₁ K₀ < R₀ := by
    rw [← hReq₀]; exact hR_mono₀ hρ₁_pos.le hρ₀_pos.le (sub_lt_self _ hε')
  have hhigh : R₀ < auxRadius f σ₀ σHat σBar ρ₂ K₀ := by
    rw [← hReq₀]
    exact hR_mono₀ hρ₀_pos.le (add_nonneg hρ₀_pos.le hε'.le) (lt_add_of_pos_right _ hε')
  have hc_rad : ∀ ρ > 0, ContinuousWithinAt (fun K ↦ auxRadius f σ₀ σHat σBar ρ K) (Ici 0) K₀ :=
    fun ρ hρ ↦ by
      have hc0 : ContinuousOn (fun K : ℝ ↦ shootRadius f σ₀ σHat σBar ρ (K * ρ)) (Ici 0) :=
        (continuousOn_shootRadius hf h0Hat hHatBar).comp
          (continuousOn_const.prodMk (continuousOn_id.mul continuousOn_const))
          fun K (hK : 0 ≤ K) ↦ show (ρ, K * ρ) ∈ Ioi 0 ×ˢ Ici 0 from ⟨hρ, mul_nonneg hK hρ.le⟩
      exact (hc0 K₀ hK₀.1).congr (fun _ _ ↦ by rw [auxRadius_def]) (by rw [auxRadius_def])
  set γ := (min (R₀ - auxRadius f σ₀ σHat σBar ρ₁ K₀) (auxRadius f σ₀ σHat σBar ρ₂ K₀ - R₀)) / 3
  have hγ : 0 < γ := by positivity
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hc_rad ρ₁ hρ₁_pos) γ hγ
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hc_rad ρ₂ (hρ₀_pos.trans
    (by dsimp [ρ₂]; linarith))) γ hγ
  refine ⟨min γ (min δ₁ δ₂), lt_min hγ (lt_min hδ₁ hδ₂), fun ⟨R, K⟩ ⟨hR, hK⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq] at hdist
  have hKR : dist K K₀ < min δ₁ δ₂ :=
    ((le_max_right _ _).trans_lt hdist).trans_le (min_le_right _ _)
  have hRR : dist R R₀ < γ := (le_max_left _ _).trans_lt hdist |>.trans_le (min_le_left _ _)
  have h1 := hb₁ hK.1 (hKR.trans_le (min_le_left _ _))
  have h2 := hb₂ hK.1 (hKR.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at h1 h2 hRR
  have hγ1 : γ ≤ (R₀ - auxRadius f σ₀ σHat σBar ρ₁ K₀) / 3 :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
  have hγ2 : γ ≤ (auxRadius f σ₀ σHat σBar ρ₂ K₀ - R₀) / 3 :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  have hlow_K : auxRadius f σ₀ σHat σBar ρ₁ K < R := by
    linarith [(abs_lt.mp h1).2, (abs_lt.mp hRR).1]
  have hhigh_K : R < auxRadius f σ₀ σHat σBar ρ₂ K := by
    linarith [(abs_lt.mp h2).1, (abs_lt.mp hRR).2]
  have hmono := (aux_R_variation hf h0Hat hHatBar hK.1 hK.2).1
  obtain ⟨hρ_nn, hReq⟩ := auxRadius_auxCoreRadius hf h0Hat hHatBar hK.1 hK.2 hR.le
  have hρ_lo : ρ₁ < auxCoreRadius f σ₀ σHat σBar R K := by
    by_contra hle; push Not at hle
    linarith [hmono.monotoneOn hρ_nn hρ₁_pos.le hle, hReq]
  have hρ_hi : auxCoreRadius f σ₀ σHat σBar R K < ρ₂ := by
    by_contra hle; push Not at hle
    linarith [hmono.monotoneOn (hρ₀_pos.le.trans (by dsimp [ρ₂]; linarith)) hρ_nn hle, hReq]
  rw [Real.dist_eq, abs_lt]
  refine ⟨by dsimp [ρ₁, ε'] at hρ_lo; linarith [min_le_left (ε / 2) (ρ₀ / 2)],
    by dsimp [ρ₂, ε'] at hρ_hi; linarith [min_le_left (ε / 2) (ρ₀ / 2)]⟩

/-- Local `C¹` implicit extension of `(R, K) ↦ auxCoreRadius f σ₀ σHat σBar R K` at any
`(R₀, K₀) ∈ (R_c, +∞) × [0, (1/3) f(σ̂))`. -/
theorem exists_contDiffAt_auxCoreRadius_eq {f : ℝ → ℝ} {σ₀ σHat σBar R₀ K₀ : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hR₀ : criticalRadius f σ₀ σHat σBar < R₀) (hK₀ : K₀ ∈ Ico 0 ((1 / 3 : ℝ) * f σHat)) :
    ∃ φ : ℝ × ℝ → ℝ, ContDiffAt ℝ 1 φ (R₀, K₀) ∧
      ∀ᶠ p in 𝓝[Ioi (criticalRadius f σ₀ σHat σBar) ×ˢ Ici 0] (R₀, K₀),
        auxCoreRadius f σ₀ σHat σBar p.1 p.2 = φ p := by
  set Rc := criticalRadius f σ₀ σHat σBar
  set ρ₀ := auxCoreRadius f σ₀ σHat σBar R₀ K₀
  have hρ₀_pos := auxCoreRadius_pos_of_gt hf h0Hat hHatBar hK₀.1 hK₀.2 hR₀
  have hS₀ : 0 ≤ K₀ * ρ₀ := mul_nonneg hK₀.1 hρ₀_pos.le
  obtain ⟨g₀, hg₀_c1, hg₀_eq⟩ := exists_contDiffAt_shootRadius_eq hf h0Hat hHatBar hρ₀_pos hS₀
  let G : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ g₀ (q.2, q.1.2 * q.2) - q.1.1
  have hG_c1 : ContDiffAt ℝ 1 G ((R₀, K₀), ρ₀) :=
    (hg₀_c1.comp ((R₀, K₀), ρ₀)
      (contDiff_snd.prodMk (contDiff_fst.snd.mul contDiff_snd)).contDiffAt).sub
      contDiff_fst.fst.contDiffAt
  have hR_comp_c1 : ContDiffOn ℝ 1 (fun ρ ↦ auxRadius f σ₀ σHat σBar ρ K₀) (Ioi 0) := by
    simpa [auxRadius_def] using contDiffOn_shootRadius_comp hf h0Hat hHatBar
      (fun _ hρ ↦ mul_nonneg hK₀.1 (le_of_lt hρ)) ((contDiff_const.mul contDiff_id).contDiffOn)
  have hρ_comp_c1 := (aux_R_variation hf h0Hat hHatBar hK₀.1 hK₀.2).2.1
  have h_id_ev : (fun R ↦ auxRadius f σ₀ σHat σBar (auxCoreRadius f σ₀ σHat σBar R K₀) K₀)
      =ᶠ[𝓝 R₀] id := Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hR₀) fun R hR ↦
    (auxRadius_auxCoreRadius hf h0Hat hHatBar hK₀.1 hK₀.2 (le_of_lt hR)).2
  have hchain : deriv (fun ρ ↦ auxRadius f σ₀ σHat σBar ρ K₀) ρ₀ *
      deriv (fun R ↦ auxCoreRadius f σ₀ σHat σBar R K₀) R₀ = 1 := by
    have h1 := ((hR_comp_c1.contDiffAt (isOpen_Ioi.mem_nhds hρ₀_pos)).differentiableAt
      one_ne_zero).hasDerivAt
    have h2 := ((hρ_comp_c1.contDiffAt (isOpen_Ioi.mem_nhds hR₀)).differentiableAt
      one_ne_zero).hasDerivAt
    have hcomp := h1.comp R₀ h2
    change HasDerivAt (fun R ↦ auxRadius f σ₀ σHat σBar (auxCoreRadius f σ₀ σHat σBar R K₀) K₀)
      _ R₀ at hcomp
    exact hcomp.unique ((hasDerivAt_id R₀).congr_of_eventuallyEq h_id_ev)
  set c := deriv (fun ρ ↦ auxRadius f σ₀ σHat σBar ρ K₀) ρ₀
  have hc_ne : c ≠ 0 := left_ne_zero_of_mul_eq_one hchain
  have hG_inv :
      (fderiv ℝ G ((R₀, K₀), ρ₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    have h_ev : (fun ρ ↦ G ((R₀, K₀), ρ)) =ᶠ[𝓝 ρ₀]
        fun ρ ↦ auxRadius f σ₀ σHat σBar ρ K₀ - R₀ := by
      have h_tend : Tendsto (fun ρ ↦ (ρ, K₀ * ρ)) (𝓝 ρ₀) (𝓝[Ioi 0 ×ˢ Ici 0] (ρ₀, K₀ * ρ₀)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (continuousAt_id.prodMk (continuousAt_const.mul continuousAt_id))
          (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hρ₀_pos)
            fun ρ hρ ↦ ⟨hρ, mul_nonneg hK₀.1 hρ.le⟩)
      exact (h_tend.eventually hg₀_eq).mono fun ρ hρ ↦ by
        dsimp [G]; rw [← hρ, ← auxRadius_def]
    have h_slice : HasDerivAt (fun ρ ↦ G ((R₀, K₀), ρ)) c ρ₀ :=
      (((hR_comp_c1.contDiffAt (isOpen_Ioi.mem_nhds hρ₀_pos)).differentiableAt
        one_ne_zero).hasDerivAt.sub_const R₀).congr_of_eventuallyEq h_ev
    have h_fderiv := (hG_c1.differentiableAt one_ne_zero).hasFDerivAt.comp ρ₀
      ((hasFDerivAt_const (R₀, K₀) ρ₀).prodMk (hasFDerivAt_id ρ₀))
    have h_eq : (fderiv ℝ G ((R₀, K₀), ρ₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) =
        c • ContinuousLinearMap.id ℝ ℝ := by
      have h1 := h_fderiv.unique h_slice.hasFDerivAt; apply ContinuousLinearMap.ext; intro x
      simpa [c, smul_eq_mul, mul_comm] using congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L x) h1
    rw [h_eq]; refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_ <;>
      (apply ContinuousLinearMap.ext; intro x; simp [hc_ne])
  refine ⟨_, hG_c1.contDiffAt_implicitFunction one_ne_zero hG_inv, ?_⟩
  have h_sub_nhds : Ioi Rc ×ˢ Ico 0 ((1 / 3 : ℝ) * f σHat) ∈ 𝓝[Ioi Rc ×ˢ Ici 0] (R₀, K₀) :=
    nhdsWithin_mono _ (fun _ h ↦ h) <| mem_nhdsWithin.mpr
      ⟨univ ×ˢ Iio ((1 / 3 : ℝ) * f σHat), isOpen_univ.prod isOpen_Iio, ⟨trivial, hK₀.2⟩,
        fun ⟨_, _⟩ ⟨⟨_, hK_lt⟩, hR_gt, hK0⟩ ↦ ⟨hR_gt, hK0, hK_lt⟩⟩
  have h_tend_prod : Tendsto (fun p : ℝ × ℝ ↦ (p, auxCoreRadius f σ₀ σHat σBar p.1 p.2))
      (𝓝[Ioi Rc ×ˢ Ico 0 ((1 / 3 : ℝ) * f σHat)] (R₀, K₀)) (𝓝 ((R₀, K₀), ρ₀)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
      (continuousOn_auxCoreRadius_prod hf h0Hat hHatBar (R₀, K₀) ⟨hR₀, hK₀⟩).tendsto
  have h_map_ev : Tendsto (fun p : ℝ × ℝ ↦ (auxCoreRadius f σ₀ σHat σBar p.1 p.2,
      p.2 * auxCoreRadius f σ₀ σHat σBar p.1 p.2))
      (𝓝[Ioi Rc ×ˢ Ico 0 ((1 / 3 : ℝ) * f σHat)] (R₀, K₀)) (𝓝[Ioi 0 ×ˢ Ici 0] (ρ₀, K₀ * ρ₀)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc1 := (continuousOn_auxCoreRadius_prod hf h0Hat hHatBar (R₀, K₀) ⟨hR₀, hK₀⟩)
      have hc2 : ContinuousWithinAt (fun p : ℝ × ℝ ↦ p.2 * auxCoreRadius f σ₀ σHat σBar p.1 p.2)
          (Ioi Rc ×ˢ Ico 0 ((1 / 3 : ℝ) * f σHat)) (R₀, K₀) := continuousWithinAt_snd.mul hc1
      exact hc1.tendsto.prodMk_nhds (by simpa using hc2.tendsto)
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact ⟨auxCoreRadius_pos_of_gt hf h0Hat hHatBar hp.2.1 hp.2.2 hp.1,
        mul_nonneg hp.2.1 (auxCoreRadius_pos_of_gt hf h0Hat hHatBar hp.2.1 hp.2.2 hp.1).le⟩
  have h_base : ∀ᶠ p in 𝓝[Ioi Rc ×ˢ Ico 0 ((1 / 3 : ℝ) * f σHat)] (R₀, K₀),
      auxCoreRadius f σ₀ σHat σBar p.1 p.2 = hG_c1.implicitFunction one_ne_zero hG_inv p := by
    filter_upwards [h_tend_prod.eventually (hG_c1.eventually_apply_eq_iff_implicitFunction
      one_ne_zero hG_inv), h_map_ev.eventually hg₀_eq, self_mem_nhdsWithin] with p hp hgp hpmem
    refine (hp.mp ?_).symm
    have h0_eq : g₀ (ρ₀, K₀ * ρ₀) - R₀ = 0 := by
      have h0_self := (hg₀_eq.self_of_nhdsWithin ⟨hρ₀_pos, hS₀⟩).symm
      rw [h0_self, ← auxRadius_def,
        (auxRadius_auxCoreRadius hf h0Hat hHatBar hK₀.1 hK₀.2 hR₀.le).2, sub_self]
    dsimp [G]; rw [← hgp, ← auxRadius_def,
      (auxRadius_auxCoreRadius hf h0Hat hHatBar hpmem.2.1 hpmem.2.2 hpmem.1.le).2, sub_self, h0_eq]
  have h_sub_ev : ∀ᶠ p in 𝓝[Ioi Rc ×ˢ Ici 0] (R₀, K₀),
      p ∈ Ioi Rc ×ˢ Ico 0 ((1 / 3 : ℝ) * f σHat) := h_sub_nhds
  rw [eventually_nhdsWithin_iff] at h_base h_sub_ev ⊢
  filter_upwards [h_base, h_sub_ev] with p hp hpm hps
  exact hp (hpm hps)

theorem continuousOn_auxEta_prod {f : ℝ → ℝ} {σ₀ σHat σBar : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar) :
    ContinuousOn (fun p : ℝ × ℝ ↦ auxEta f σ₀ σHat σBar p.1 p.2)
      (Ioi (criticalRadius f σ₀ σHat σBar) ×ˢ Ico 0 ((1 / 3 : ℝ) * f σHat)) :=
  ((continuousOn_auxCoreRadius_prod hf h0Hat hHatBar).div continuousOn_fst fun p hp ↦
    ((criticalRadius_pos hf h0Hat hHatBar).trans hp.1).ne').congr fun p _ ↦ by
      simp only [Pi.div_apply]
      rw [auxEta_def, shootEta_def, ← auxCoreRadius_def]

theorem contDiffOn_auxCoreRadius_prod {f : ℝ → ℝ} {σ₀ σHat σBar : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ auxCoreRadius f σ₀ σHat σBar p.1 p.2)
      (Ioi (criticalRadius f σ₀ σHat σBar) ×ˢ Ico 0 ((1 / 3 : ℝ) * f σHat)) := by
  intro p hp; rcases p with ⟨R₀, K₀⟩; obtain ⟨hR₀, hK₀⟩ := hp
  obtain ⟨φ, hφ_c1, hφ_eq⟩ := exists_contDiffAt_auxCoreRadius_eq hf h0Hat hHatBar hR₀ hK₀
  have h_sub : (Ioi (criticalRadius f σ₀ σHat σBar) ×ˢ Ico 0 ((1 / 3 : ℝ) * f σHat)) ⊆
      (Ioi (criticalRadius f σ₀ σHat σBar) ×ˢ Ici 0) := fun _ h ↦ ⟨h.1, h.2.1⟩
  exact hφ_c1.contDiffWithinAt.congr_of_eventuallyEq
    (hφ_eq.filter_mono (nhdsWithin_mono _ h_sub)) (hφ_eq.self_of_nhdsWithin ⟨hR₀, hK₀.1⟩)

theorem contDiffOn_auxEta_prod {f : ℝ → ℝ} {σ₀ σHat σBar : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ auxEta f σ₀ σHat σBar p.1 p.2)
      (Ioi (criticalRadius f σ₀ σHat σBar) ×ˢ Ico 0 ((1 / 3 : ℝ) * f σHat)) :=
  ((contDiffOn_auxCoreRadius_prod hf h0Hat hHatBar).div contDiffOn_fst fun p hp ↦
    ((criticalRadius_pos hf h0Hat hHatBar).trans hp.1).ne').congr fun p _ ↦ by
      simp only [Pi.div_apply]
      rw [auxEta_def, shootEta_def, ← auxCoreRadius_def]

theorem contDiffOn_auxScaledProfile_prod {f : ℝ → ℝ} {σ₀ σHat σBar : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ auxScaledProfile f σ₀ σHat σBar p.1 p.2.1 p.2.2)
      (Ioi (criticalRadius f σ₀ σHat σBar) ×ˢ Ico 0 ((1 / 3 : ℝ) * f σHat) ×ˢ Ioi 0) := by
  let S₀ := Ioi (criticalRadius f σ₀ σHat σBar) ×ˢ Ico 0 ((1 / 3 : ℝ) * f σHat) ×ˢ Ioi (0 : ℝ)
  have hρ₀ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ auxCoreRadius f σ₀ σHat σBar p.1 p.2.1) S₀ :=
    (contDiffOn_auxCoreRadius_prod (σBar := σBar) hf h0Hat hHatBar).comp
      (contDiffOn_fst.prodMk contDiffOn_snd.fst) fun (_ : ℝ × ℝ × ℝ) h ↦ ⟨h.1, h.2.1⟩
  have hmap : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦
      (σHat, auxCoreRadius f σ₀ σHat σBar p.1 p.2.1,
        p.2.1 * auxCoreRadius f σ₀ σHat σBar p.1 p.2.1, p.2.2 * p.1)) S₀ :=
    contDiffOn_const.prodMk (hρ₀.prodMk ((contDiffOn_snd.fst.mul hρ₀).prodMk
      (contDiffOn_snd.snd.mul contDiffOn_fst)))
  have h_comp := (contDiffOn_shellFlow_params hf).comp hmap fun (p : ℝ × ℝ × ℝ) hp ↦
    ⟨mem_univ _, auxCoreRadius_pos_of_gt hf h0Hat hHatBar hp.2.1.1 hp.2.1.2 hp.1, mem_univ _,
      mul_pos hp.2.2 ((criticalRadius_pos hf h0Hat hHatBar).trans hp.1)⟩
  refine h_comp.congr fun p hp ↦ ?_
  dsimp only [Function.comp_def]
  rw [auxScaledProfile_def, shootScaledProfile_def, ← auxCoreRadius_def,
    shellIVP_of_pos f σ₀ σHat (auxCoreRadius_pos_of_gt hf h0Hat hHatBar hp.2.1.1 hp.2.1.2 hp.1)]

private lemma hasDerivAt_integral_fixed_param {G : ℝ → ℝ → ℝ} {x₀ a b δ : ℝ}
    (hab : a ≤ b) (hδ : 0 < δ)
    (hG : ContDiffOn ℝ 1 G.uncurry (Ioo (x₀ - δ) (x₀ + δ) ×ˢ Ioo (a - δ) (b + δ))) :
    HasDerivAt (fun x ↦ ∫ t in a..b, G x t) (∫ t in a..b, deriv (fun x ↦ G x t) x₀) x₀ := by
  have hsub : ∀ p ∈ Icc a b ×ˢ Icc (x₀ - δ / 2) (x₀ + δ / 2),
      (p.2, p.1) ∈ Ioo (x₀ - δ) (x₀ + δ) ×ˢ Ioo (a - δ) (b + δ) := fun p hp ↦
    ⟨⟨by linarith [hp.2.1, hδ], by linarith [hp.2.2, hδ]⟩,
     ⟨by linarith [hp.1.1, hδ], by linarith [hp.1.2, hδ]⟩⟩
  have hFt : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ G τ p.1) p.2)
      (Icc a b ×ˢ Icc (x₀ - δ / 2) (x₀ + δ / 2)) := by
    refine ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
      ((hG.continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_Ioo) le_rfl).comp
        (continuousOn_snd.prodMk continuousOn_fst) hsub)).congr fun p hp ↦ ?_
    have hd := (hG.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hsub p hp))
      ).differentiableAt one_ne_zero
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using (hd.hasFDerivAt.comp p.2
      ((hasFDerivAt_id p.2).prodMk (hasFDerivAt_const p.1 p.2))).hasDerivAt.deriv
  simpa using intervalIntegral.hasDerivAt_integral_lower_of_continuousOn
    (F := fun s x ↦ G x s) (Ft := fun s x ↦ deriv (fun τ ↦ G τ s) x) (b := b) (half_pos hδ)
    (hG.continuousOn.comp (continuousOn_snd.prodMk continuousOn_fst) hsub) hFt
    (fun s hs τ hτ ↦ by
      have hd := (((hG.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        (hsub (s, τ) ⟨hs, hτ⟩))).differentiableAt one_ne_zero).hasFDerivAt.comp τ
        ((hasFDerivAt_id τ).prodMk (hasFDerivAt_const s τ))).hasDerivAt
      have hd' : HasDerivAt (fun x ↦ G x s)
          ((fderiv ℝ G.uncurry (τ, s) ∘L ((ContinuousLinearMap.id ℝ ℝ).prod 0)) 1) τ := hd
      exact hd'.differentiableAt.hasDerivAt)
    ⟨hab, le_rfl⟩ (Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, hab⟩) (hasDerivAt_const x₀ a)

private lemma continuousOn_partial_S_flowVec {f : ℝ → ℝ} {σ₀ σHat ρ : ℝ}
    (hf : IsConsumptionRate f σ₀) (hρ : 0 < ρ) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ shellFlowVec f σ₀ σHat ρ q.1 q.2) (univ ×ˢ Ioi 0) :=
  (contDiffOn_shellFlowVec hf).comp (contDiffOn_const.prodMk (contDiffOn_const.prodMk
    (contDiffOn_fst.prodMk contDiffOn_snd))) fun _ hp ↦ ⟨mem_univ _, hρ, mem_univ _, hp.2⟩

private lemma deriv_shellFlow_S_pos {f : ℝ → ℝ} {σ₀ σHat ρ S₀ r₀ : ℝ}
    (hf : IsConsumptionRate f σ₀) (hρ : 0 < ρ) (hr₀ : ρ < r₀) :
    0 < deriv (fun S ↦ shellFlow f σ₀ σHat ρ S r₀) S₀ := by
  have hV_c1 := continuousOn_partial_S_flowVec (σHat := σHat) hf hρ
  have hV1_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (shellFlowVec f σ₀ σHat ρ q.1 q.2).1)
      (univ ×ˢ Ioi 0) := contDiff_fst.comp_contDiffOn hV_c1
  have hV2_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (shellFlowVec f σ₀ σHat ρ q.1 q.2).2)
      (univ ×ˢ Ioi 0) := contDiff_snd.comp_contDiffOn hV_c1
  let w : ℝ → ℝ := fun r ↦ deriv (fun S ↦ (shellFlowVec f σ₀ σHat ρ S r).1) S₀
  let q : ℝ → ℝ := fun r ↦ deriv (fun S ↦ (shellFlowVec f σ₀ σHat ρ S r).2) S₀
  have hq_cont : ContinuousOn q (Ioi 0) := by
    refine ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
      ((hV2_c1.continuousOn_fderiv_of_isOpen (isOpen_univ.prod isOpen_Ioi) le_rfl).comp
        ((continuousOn_const (c := S₀)).prodMk continuousOn_id)
        fun r hr ↦ ⟨mem_univ _, hr⟩)).congr fun r hr ↦ ?_
    have hd := (hV2_c1.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds
      (show (S₀, r) ∈ univ ×ˢ Ioi (0 : ℝ) from ⟨trivial, hr⟩))).differentiableAt one_ne_zero
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using (hd.hasFDerivAt.comp S₀
      ((hasFDerivAt_id S₀).prodMk (hasFDerivAt_const r S₀))).hasDerivAt.deriv
  have hw_cont : ContinuousOn w (Ioi 0) := by
    refine ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
      ((hV1_c1.continuousOn_fderiv_of_isOpen (isOpen_univ.prod isOpen_Ioi) le_rfl).comp
        ((continuousOn_const (c := S₀)).prodMk continuousOn_id)
        fun r hr ↦ ⟨mem_univ _, hr⟩)).congr fun r hr ↦ ?_
    have hd := (hV1_c1.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds
      (show (S₀, r) ∈ univ ×ˢ Ioi (0 : ℝ) from ⟨trivial, hr⟩))).differentiableAt one_ne_zero
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using (hd.hasFDerivAt.comp S₀
      ((hasFDerivAt_id S₀).prodMk (hasFDerivAt_const r S₀))).hasDerivAt.deriv
  set δ := ρ / 2; have hδ : 0 < δ := half_pos hρ
  have hsub : ∀ b, Ioo (ρ - δ) (b + δ) ⊆ Ioi 0 := fun _ _ h ↦
    show 0 < _ by dsimp [δ] at h; linarith [h.1, hρ]
  have hV_int : ∀ S r, ρ ≤ r →
      (shellFlowVec f σ₀ σHat ρ S r).1 = σHat + ∫ s in ρ..r, (shellFlowVec f σ₀ σHat ρ S s).2 ∧
      r ^ 2 * (shellFlowVec f σ₀ σHat ρ S r).2 =
        ρ ^ 2 * S + ∫ s in ρ..r, s ^ 2 * fExt f σ₀ (shellFlowVec f σ₀ σHat ρ S s).1 :=
    fun S r hr ↦ by
      have hmin := hρ.trans_le hr
      have hc2 : ContinuousOn (fun s ↦ (shellFlowVec f σ₀ σHat ρ S s).2) (uIcc ρ r) :=
        (continuousOn_shellFlowVec_Ioi hf σHat hρ S).snd.mono fun s hs ↦ by
          rw [uIcc_of_le hr] at hs; exact hρ.trans_le hs.1
      have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ by
        rw [uIcc_of_le hr] at hs
        exact hasDerivAt_shellFlow hf σHat hρ (hρ.trans_le hs.1) S) hc2.intervalIntegrable
      have hc_g : ContinuousOn (fun s ↦ s ^ 2 * fExt f σ₀ (shellFlowVec f σ₀ σHat ρ S s).1)
          (uIcc ρ r) := (continuousOn_pow 2).fun_mul
        ((contDiff_fExt hf).continuous.comp_continuousOn
          ((continuousOn_shellFlow_Ioi hf σHat hρ S).mono fun s hs ↦ by
            rw [uIcc_of_le hr] at hs; exact hρ.trans_le hs.1))
      have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ by
        rw [uIcc_of_le hr] at hs; have hs0 := hρ.trans_le hs.1
        have h2 : HasDerivAt (fun x ↦ (shellFlowVec f σ₀ σHat ρ S x).2)
            (fExt f σ₀ (shellFlowVec f σ₀ σHat ρ S s).1 -
              (2 / s) * (shellFlowVec f σ₀ σHat ρ S s).2) s := by
          simpa [Function.comp_def, shellVec_def] using (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
            (p := shellFlowVec f σ₀ σHat ρ S s)).comp_hasDerivAt s
            (hasDerivAt_shellFlowVec hf σHat hρ hs0 S)
        convert (hasDerivAt_pow 2 s).mul h2 using 1; field_simp [hs0.ne']; ring)
        hc_g.intervalIntegrable
      have h_at1 := shellFlow_at_rho f σ₀ σHat hρ S
      simp only [Pi.mul_apply, shellFlowVec_snd_at_rho f σ₀ σHat hρ S] at hftc2
      simp only [shellFlow_def] at h_at1 hftc1; exact ⟨by linarith, by linarith⟩
  have hw_int : ∀ r ≥ ρ, w r = ∫ s in ρ..r, q s := fun r hr ↦ by
    have hfd := (hasDerivAt_integral_fixed_param (G := fun S s ↦
      (shellFlowVec f σ₀ σHat ρ S s).2) (x₀ := S₀) hr hδ (hV2_c1.mono (prod_mono (subset_univ _)
      (hsub r)))).const_add σHat
    have h1_pre := (((hV1_c1.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds
      (show (S₀, r) ∈ _ from ⟨trivial, hρ.trans_le hr⟩))).differentiableAt one_ne_zero
      ).hasFDerivAt.comp S₀ ((hasFDerivAt_id S₀).prodMk (hasFDerivAt_const r S₀))).hasDerivAt
    have h1 : HasDerivAt (fun S ↦ (shellFlowVec f σ₀ σHat ρ S r).1) (w r) S₀ :=
      (show HasDerivAt (fun S ↦ (shellFlowVec f σ₀ σHat ρ S r).1) _ S₀ from
        h1_pre).differentiableAt.hasDerivAt
    have heq := h1.unique (hfd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun S ↦ (hV_int S r hr).1))
    exact heq
  have hq_int : ∀ r ≥ ρ, r ^ 2 * q r = ρ ^ 2 +
      ∫ s in ρ..r, s ^ 2 * deriv (fExt f σ₀) (shellFlowVec f σ₀ σHat ρ S₀ s).1 * w s :=
    fun r hr ↦ by
      let G : ℝ → ℝ → ℝ := fun S s ↦ s ^ 2 * fExt f σ₀ (shellFlowVec f σ₀ σHat ρ S s).1
      have hG_c1 : ContDiffOn ℝ 1 G.uncurry (Ioo (S₀ - δ) (S₀ + δ) ×ˢ Ioo (ρ - δ) (r + δ)) :=
        (contDiffOn_snd.pow 2).mul ((contDiff_fExt hf).comp_contDiffOn
          (hV1_c1.mono (prod_mono (subset_univ _) (hsub r))))
      have hlin : HasDerivAt (fun S : ℝ ↦ ρ ^ 2 * S) (ρ ^ 2) S₀ := by
        simpa using (hasDerivAt_id S₀).const_mul (ρ ^ 2)
      have hsum := hlin.add (hasDerivAt_integral_fixed_param hr hδ hG_c1)
      have h1 := ((((hV2_c1.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds
        (show (S₀, r) ∈ _ from ⟨trivial, hρ.trans_le hr⟩))).differentiableAt one_ne_zero
        ).hasFDerivAt.comp S₀ ((hasFDerivAt_id S₀).prodMk (hasFDerivAt_const r S₀))
        ).hasDerivAt.differentiableAt.hasDerivAt).const_mul (r ^ 2)
      have heq := h1.unique (hsum.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun S ↦ (hV_int S r hr).2))
      have hint_eq : ∫ s in ρ..r, deriv (fun S ↦ G S s) S₀ =
          ∫ s in ρ..r, s ^ 2 * deriv (fExt f σ₀) (shellFlowVec f σ₀ σHat ρ S₀ s).1 * w s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          have hs0 := hρ.trans_le (uIcc_of_le hr ▸ hs).1
          have hds := ((((hV1_c1.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds
            (show (S₀, s) ∈ _ from ⟨trivial, hs0⟩))).differentiableAt one_ne_zero
            ).hasFDerivAt.comp S₀ ((hasFDerivAt_id S₀).prodMk (hasFDerivAt_const s S₀))
            ).hasDerivAt).differentiableAt.hasDerivAt
          have hGd : HasDerivAt (fun S ↦ G S s)
              (s ^ 2 * (deriv (fExt f σ₀) (shellFlowVec f σ₀ σHat ρ S₀ s).1 * w s)) S₀ :=
            ((hasDerivAt_fExt hf _).differentiableAt.hasDerivAt.comp S₀ hds).const_mul _
          rw [hGd.deriv]; ring
      change r ^ 2 * q r = ρ ^ 2 + ∫ s in ρ..r, deriv (fun S ↦ G S s) S₀ at heq
      rw [hint_eq] at heq; exact heq
  have hq_rho : 0 < q ρ := by
    have h1 := hq_int ρ le_rfl; rw [intervalIntegral.integral_same, add_zero] at h1
    nlinarith [sq_pos_of_pos hρ]
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp
    (hq_cont.continuousAt (isOpen_Ioi.mem_nhds hρ)) (q ρ / 2) (half_pos hq_rho)
  have h_start : ∃ ε' > 0, ∀ r ∈ Ioc ρ (min r₀ (ρ + ε')), 0 < w r := by
    refine ⟨ε / 2, half_pos hε, fun r hr ↦ ?_⟩
    have hq_pos : ∀ s ∈ Icc ρ r, 0 < q s := fun s hs ↦ by
      have hd : dist s ρ < ε := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2, hr.2, min_le_right r₀ (ρ + ε / 2)]
      linarith [(abs_lt.mp (Real.dist_eq (q s) (q ρ) ▸ hball hd)).1]
    rw [hw_int r hr.1.le]
    exact intervalIntegral.integral_pos hr.1 (hq_cont.mono fun s hs ↦ hρ.trans_le hs.1)
      (fun s hs ↦ (hq_pos s ⟨hs.1.le, hs.2⟩).le)
      ⟨(ρ + r) / 2, ⟨by linarith [hr.1], by linarith [hr.1]⟩,
        hq_pos _ ⟨by linarith [hr.1], by linarith [hr.1]⟩⟩
  have h_da : ∀ t ∈ Ioo ρ r₀, HasDerivAt w (q t) t := fun t ht ↦
    ((intervalIntegral.integral_hasDerivAt_right ((hq_cont.mono fun x (hx : x ∈ Icc ρ t) ↦
      hρ.trans_le hx.1).intervalIntegrable_of_Icc ht.1.le) (hq_cont.stronglyMeasurableAtFilter
      isOpen_Ioi t (hρ.trans ht.1)) (hq_cont.continuousAt (isOpen_Ioi.mem_nhds (hρ.trans ht.1)))
      )).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun s hs ↦ hw_int s hs.le)
  have h_step : ∀ t ∈ Ioo ρ r₀, (∀ s ∈ Ioo ρ t, 0 < w s) → 0 ≤ q t := fun t ht hpos ↦ by
    have hint_nn : 0 ≤ ∫ s in ρ..t, s ^ 2 * deriv (fExt f σ₀)
        (shellFlowVec f σ₀ σHat ρ S₀ s).1 * w s :=
      intervalIntegral.integral_nonneg ht.1.le fun s hs ↦
        mul_nonneg (mul_nonneg (sq_nonneg s) (deriv_fExt_nonneg hf _)) (by
          rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
          · rw [hw_int ρ le_rfl, intervalIntegral.integral_same]
          · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
            · exact ContinuousWithinAt.closure_le
                (by rw [closure_Ioo ht.1.ne]; exact right_mem_Icc.mpr ht.1.le)
                continuousWithinAt_const
                (hw_cont.continuousAt (isOpen_Ioi.mem_nhds (hρ.trans ht.1))).continuousWithinAt
                fun u hu ↦ (hpos u hu).le
            · exact (hpos s ⟨hs_gt, hs_lt⟩).le)
    have : 0 < t ^ 2 * q t := by rw [hq_int t ht.1.le]; linarith [sq_pos_of_pos hρ]
    nlinarith [sq_pos_of_pos (hρ.trans ht.1)]
  have hall : ∀ t ∈ Ioc ρ r₀, 0 < w t := by
    obtain ⟨ε', hε', h_near⟩ := h_start; intro t ht; by_contra hle; push Not at hle
    set m := min r₀ (ρ + ε' / 2); have hm_gt : ρ < m := lt_min hr₀ (by linarith)
    have hm_le : m ≤ min r₀ (ρ + ε') := min_le_min le_rfl (by linarith)
    have hmt : m ≤ t := by
      by_contra hlt; push Not at hlt; linarith [h_near t ⟨ht.1, hlt.le.trans hm_le⟩]
    let Sset : Set ℝ := {s ∈ Icc m r₀ | w s ≤ 0}
    have hS_closed : IsClosed Sset := ((hw_cont.mono fun s (hs : s ∈ Icc m r₀) ↦
      hρ.trans_le (hm_gt.le.trans hs.1)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    have hS_bdd : BddBelow Sset := ⟨m, fun _ h ↦ h.1.1⟩
    set s₁ := sInf Sset
    have hs₁_mem : s₁ ∈ Sset := hS_closed.csInf_mem ⟨t, ⟨hmt, ht.2⟩, hle⟩ hS_bdd
    have hs₁_gt : m < s₁ := lt_of_le_of_ne hs₁_mem.1.1 fun h0 ↦ by
      linarith [h_near m ⟨hm_gt, hm_le⟩, h0 ▸ hs₁_mem.2]
    have hmono : MonotoneOn w (Icc m s₁) := monotoneOn_of_deriv_nonneg (convex_Icc m s₁)
      (hw_cont.mono fun s (hs : s ∈ Icc m s₁) ↦ hρ.trans_le (hm_gt.le.trans hs.1))
      (fun x hx ↦ (h_da x ⟨hm_gt.trans (interior_Icc (a := m) (b := s₁) ▸ hx).1,
        (interior_Icc (a := m) (b := s₁) ▸ hx).2.trans_le hs₁_mem.1.2⟩
        ).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(h_da x ⟨hm_gt.trans hx.1, hx.2.trans_le hs₁_mem.1.2⟩).deriv]
        refine h_step x ⟨hm_gt.trans hx.1, hx.2.trans_le hs₁_mem.1.2⟩ fun s hs ↦ ?_
        by_contra hs_le; push Not at hs_le; rcases le_or_gt m s with hms | hsm
        · exact absurd (csInf_le hS_bdd ⟨⟨hms, hs.2.le.trans (hx.2.le.trans hs₁_mem.1.2)⟩, hs_le⟩)
            (not_le.mpr (hs.2.trans hx.2))
        · linarith [h_near s ⟨hs.1, hsm.le.trans hm_le⟩]
    linarith [h_near m ⟨hm_gt, hm_le⟩, hmono (left_mem_Icc.mpr hs₁_gt.le)
      (right_mem_Icc.mpr hs₁_gt.le) hs₁_gt.le, hs₁_mem.2]
  exact hall r₀ ⟨hr₀, le_rfl⟩

private lemma hasDerivAt_prod_curve {F : ℝ × ℝ → ℝ} {γ₁ γ₂ : ℝ → ℝ} {t₀ x₀ y₀ v₁ v₂ : ℝ}
    (hF : HasFDerivAt F (fderiv ℝ F (x₀, y₀)) (x₀, y₀))
    (hγ₁0 : γ₁ t₀ = x₀) (hγ₂0 : γ₂ t₀ = y₀)
    (hγ₁ : HasDerivAt γ₁ v₁ t₀) (hγ₂ : HasDerivAt γ₂ v₂ t₀) :
    HasDerivAt (fun t ↦ F (γ₁ t, γ₂ t))
      (v₁ * deriv (fun x ↦ F (x, y₀)) x₀ + v₂ * deriv (fun y ↦ F (x₀, y)) y₀) t₀ := by
  subst hγ₁0; subst hγ₂0
  have hchain : HasDerivAt (fun t ↦ F (γ₁ t, γ₂ t))
      (fderiv ℝ F (γ₁ t₀, γ₂ t₀) (v₁, v₂)) t₀ := by
    have h0 := (hF.comp t₀ (hγ₁.hasFDerivAt.prodMk hγ₂.hasFDerivAt)).hasDerivAt
    refine h0.congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul, one_smul]
  have hp1 : deriv (fun x ↦ F (x, γ₂ t₀)) (γ₁ t₀) = fderiv ℝ F (γ₁ t₀, γ₂ t₀) (1, 0) := by
    have h0 := (hF.comp (γ₁ t₀) ((hasFDerivAt_id (γ₁ t₀)).prodMk
      (hasFDerivAt_const (γ₂ t₀) (γ₁ t₀)))).hasDerivAt.deriv
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using h0
  have hp2 : deriv (fun y ↦ F (γ₁ t₀, y)) (γ₂ t₀) = fderiv ℝ F (γ₁ t₀, γ₂ t₀) (0, 1) := by
    have h0 := (hF.comp (γ₂ t₀) ((hasFDerivAt_const (γ₁ t₀) (γ₂ t₀)).prodMk
      (hasFDerivAt_id (γ₂ t₀)))).hasDerivAt.deriv
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using h0
  have hvec : (v₁, v₂) = v₁ • ((1 : ℝ), (0 : ℝ)) + v₂ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hp1, ← hp2] at hchain
  exact hchain

/-- Repaired `(4.8)`: for `R > R_c` and `K ∈ [0, f(σ̂) / 3)`, `ρ(·, K)` is `C¹` with `∂_R ρ > 0`,
and `ρ(R, ·)` is right-differentiable at `K = 0` (`HasDerivWithinAt` on `[0, +∞)`) and `C¹` at
`K > 0` (`HasDerivAt`) with strict positivity `∂_K ρ > 0`. -/
theorem auxCoreRadius_deriv_R_and_K_pos {f : ℝ → ℝ} {σ₀ σHat σBar R₀ K₀ : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hR₀ : criticalRadius f σ₀ σHat σBar < R₀) (hK₀ : K₀ ∈ Ico 0 ((1 / 3 : ℝ) * f σHat)) :
    HasDerivAt (fun R ↦ auxCoreRadius f σ₀ σHat σBar R K₀)
      (deriv (fun R ↦ auxCoreRadius f σ₀ σHat σBar R K₀) R₀) R₀ ∧
    0 < deriv (fun R ↦ auxCoreRadius f σ₀ σHat σBar R K₀) R₀ ∧
    HasDerivWithinAt (fun K ↦ auxCoreRadius f σ₀ σHat σBar R₀ K)
      (derivWithin (fun K ↦ auxCoreRadius f σ₀ σHat σBar R₀ K) (Ici 0) K₀) (Ici 0) K₀ ∧
    0 < derivWithin (fun K ↦ auxCoreRadius f σ₀ σHat σBar R₀ K) (Ici 0) K₀ ∧
    (0 < K₀ →
      HasDerivAt (fun K ↦ auxCoreRadius f σ₀ σHat σBar R₀ K)
        (deriv (fun K ↦ auxCoreRadius f σ₀ σHat σBar R₀ K) K₀) K₀ ∧
      0 < deriv (fun K ↦ auxCoreRadius f σ₀ σHat σBar R₀ K) K₀) := by
  set Rc := criticalRadius f σ₀ σHat σBar
  have hR₀_pos := (criticalRadius_pos hf h0Hat hHatBar).trans hR₀
  have hη₀_pos := (auxEta_mem_Ioo hf h0Hat hHatBar hK₀.1 hK₀.2 hR₀).1
  obtain ⟨hη_da, hη_dpos⟩ := (aux_R_variation hf h0Hat hHatBar hK₀.1 hK₀.2).2.2.2.2.1 R₀ hR₀
  have hρ_ev_R : (fun R ↦ auxCoreRadius f σ₀ σHat σBar R K₀) =ᶠ[𝓝 R₀]
      fun R ↦ auxEta f σ₀ σHat σBar R K₀ * R :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hR₀) fun R hR ↦
      (auxEta_mul_radius hf h0Hat hHatBar (le_of_lt hR)).symm
  have hρ_da_R := (hη_da.mul (hasDerivAt_id R₀)).congr_of_eventuallyEq hρ_ev_R
  have hρ_R_pos : 0 < deriv (fun R ↦ auxCoreRadius f σ₀ σHat σBar R K₀) R₀ := by
    rw [hρ_da_R.deriv]; simp only [id_eq, mul_one]; nlinarith
  have hρ_da_R' : HasDerivAt (fun R ↦ auxCoreRadius f σ₀ σHat σBar R K₀)
      (deriv (fun R ↦ auxCoreRadius f σ₀ σHat σBar R K₀) R₀) R₀ :=
    hρ_da_R.congr_deriv hρ_da_R.deriv.symm
  set ρ₀ := auxCoreRadius f σ₀ σHat σBar R₀ K₀
  have hρ₀_pos := auxCoreRadius_pos_of_gt hf h0Hat hHatBar hK₀.1 hK₀.2 hR₀
  have hS₀ : 0 ≤ K₀ * ρ₀ := mul_nonneg hK₀.1 hρ₀_pos.le
  obtain ⟨φ, hφ_c1, hφ_eq⟩ := exists_contDiffAt_auxCoreRadius_eq hf h0Hat hHatBar hR₀ hK₀
  obtain ⟨g₀, hg₀_c1, hg₀_eq⟩ := exists_contDiffAt_shootRadius_eq hf h0Hat hHatBar hρ₀_pos hS₀
  have hφ_K_da : HasDerivAt (fun K ↦ φ (R₀, K)) (deriv (fun K ↦ φ (R₀, K)) K₀) K₀ :=
    ((((hφ_c1.differentiableAt one_ne_zero).hasFDerivAt.comp K₀
      ((hasFDerivAt_const R₀ K₀).prodMk (hasFDerivAt_id K₀))).hasDerivAt
      ).differentiableAt).hasDerivAt
  have h_tend_K : Tendsto (fun K ↦ (R₀, K)) (𝓝[Ici 0] K₀) (𝓝[Ioi Rc ×ˢ Ici 0] (R₀, K₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuousAt_const.prodMk continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun K hK ↦ ⟨hR₀, hK⟩)
  have hφ_ev_K : (fun K ↦ auxCoreRadius f σ₀ σHat σBar R₀ K) =ᶠ[𝓝[Ici 0] K₀]
      fun K ↦ φ (R₀, K) := h_tend_K.eventually hφ_eq
  have hρ_dw_K : HasDerivWithinAt (fun K ↦ auxCoreRadius f σ₀ σHat σBar R₀ K)
      (deriv (fun K ↦ φ (R₀, K)) K₀) (Ici 0) K₀ :=
    (hφ_K_da.hasDerivWithinAt).congr_of_eventuallyEq hφ_ev_K
      (hφ_eq.self_of_nhdsWithin ⟨hR₀, hK₀.1⟩)
  set b := deriv (fun K ↦ φ (R₀, K)) K₀
  have hb_eq : derivWithin (fun K ↦ auxCoreRadius f σ₀ σHat σBar R₀ K) (Ici 0) K₀ = b :=
    hρ_dw_K.derivWithin (uniqueDiffOn_Ici 0 K₀ hK₀.1)
  set g₁ := deriv (fun ρ ↦ g₀ (ρ, K₀ * ρ₀)) ρ₀
  set g₂ := deriv (fun S ↦ g₀ (ρ₀, S)) (K₀ * ρ₀)
  have hg_fderiv := (hg₀_c1.differentiableAt one_ne_zero).hasFDerivAt
  have hg₁_da : HasDerivAt (fun ρ ↦ g₀ (ρ, K₀ * ρ₀)) g₁ ρ₀ :=
    ((hg_fderiv.comp ρ₀ ((hasFDerivAt_id ρ₀).prodMk
      (hasFDerivAt_const (K₀ * ρ₀) ρ₀))).hasDerivAt).differentiableAt.hasDerivAt
  have hg₂_da : HasDerivAt (fun S ↦ g₀ (ρ₀, S)) g₂ (K₀ * ρ₀) :=
    ((hg_fderiv.comp (K₀ * ρ₀) ((hasFDerivAt_const ρ₀ (K₀ * ρ₀)).prodMk
      (hasFDerivAt_id (K₀ * ρ₀)))).hasDerivAt).differentiableAt.hasDerivAt
  have hg₀_eq_self : g₀ (ρ₀, K₀ * ρ₀) = R₀ := by
    have h0 := (hg₀_eq.self_of_nhdsWithin ⟨hρ₀_pos, hS₀⟩).symm
    rw [h0, ← auxRadius_def]
    exact (auxRadius_auxCoreRadius hf h0Hat hHatBar hK₀.1 hK₀.2 hR₀.le).2
  have hg₂_neg : g₂ < 0 := by
    have hR_gt_ρ : ρ₀ < R₀ := auxCoreRadius_lt_self hf h0Hat hHatBar hK₀.1 hK₀.2 hR₀.le
    have h_fder : HasDerivAt (fun S ↦ shellFlow f σ₀ σHat ρ₀ S (g₀ (ρ₀, S)))
        (deriv (fun S ↦ shellFlow f σ₀ σHat ρ₀ S R₀) (K₀ * ρ₀) +
          g₂ * deriv (shellIVP f σ₀ σHat ρ₀ (K₀ * ρ₀)) R₀) (K₀ * ρ₀) := by
      let H : ℝ × ℝ → ℝ := fun q ↦ shellFlow f σ₀ σHat ρ₀ q.1 q.2
      have hH_on : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ shellFlowVec f σ₀ σHat ρ₀ q.1 q.2)
          (univ ×ˢ Ioi 0) :=
        (contDiffOn_shellFlowVec hf).comp (contDiffOn_const.prodMk (contDiffOn_const.prodMk
          (contDiffOn_fst.prodMk contDiffOn_snd))) fun (_ : ℝ × ℝ) hp ↦
            ⟨mem_univ _, hρ₀_pos, mem_univ _, hp.2⟩
      have hH_c1 : ContDiffAt ℝ 1 H (K₀ * ρ₀, R₀) :=
        (contDiff_fst.comp_contDiffOn hH_on).contDiffAt
          ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hR₀_pos⟩)
      have h_curve := hasDerivAt_prod_curve (t₀ := K₀ * ρ₀) (γ₁ := id)
        ((hH_c1.differentiableAt one_ne_zero).hasFDerivAt)
        rfl hg₀_eq_self (hasDerivAt_id' (K₀ * ρ₀)) hg₂_da
      have h_r_eq : deriv (fun r ↦ H (K₀ * ρ₀, r)) R₀ =
          deriv (shellIVP f σ₀ σHat ρ₀ (K₀ * ρ₀)) R₀ :=
        Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hR₀_pos)
          fun r _ ↦ (shellIVP_of_pos f σ₀ σHat hρ₀_pos (K₀ * ρ₀) r).symm)
      simpa [H, one_mul, h_r_eq] using h_curve
    have h_ev_S : (fun S ↦ shellFlow f σ₀ σHat ρ₀ S (g₀ (ρ₀, S))) =ᶠ[𝓝[Ici 0] (K₀ * ρ₀)]
        fun _ ↦ σBar := by
      have h_map : Tendsto (fun S : ℝ ↦ (ρ₀, S)) (𝓝[Ici 0] (K₀ * ρ₀))
          (𝓝[Ioi 0 ×ˢ Ici 0] (ρ₀, K₀ * ρ₀)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuousAt_const.prodMk continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds)
          (Filter.eventually_of_mem self_mem_nhdsWithin fun S hS ↦ ⟨hρ₀_pos, hS⟩)
      filter_upwards [h_map.eventually hg₀_eq, self_mem_nhdsWithin] with S hS_eq hS_nn
      rw [← hS_eq, ← shellIVP_of_pos f σ₀ σHat hρ₀_pos]
      exact shellIVP_shootRadius hf h0Hat hHatBar hρ₀_pos.le hS_nn
    have h_at : σBar = shellFlow f σ₀ σHat ρ₀ (K₀ * ρ₀) (g₀ (ρ₀, K₀ * ρ₀)) := by
      rw [← hg₀_eq.self_of_nhdsWithin ⟨hρ₀_pos, hS₀⟩, ← shellIVP_of_pos f σ₀ σHat hρ₀_pos]
      exact (shellIVP_shootRadius hf h0Hat hHatBar hρ₀_pos.le hS₀).symm
    have h1 := ((hasDerivAt_const (K₀ * ρ₀) σBar).hasDerivWithinAt (s := Ici 0)).derivWithin
      (uniqueDiffOn_Ici 0 (K₀ * ρ₀) hS₀)
    have h2 := ((h_fder.hasDerivWithinAt).congr_of_eventuallyEq h_ev_S.symm h_at).derivWithin
      (uniqueDiffOn_Ici 0 (K₀ * ρ₀) hS₀)
    have h_zero : 0 = deriv (fun S ↦ shellFlow f σ₀ σHat ρ₀ S R₀) (K₀ * ρ₀) +
        g₂ * deriv (shellIVP f σ₀ σHat ρ₀ (K₀ * ρ₀)) R₀ := h1.symm.trans h2
    have h_S_pos := deriv_shellFlow_S_pos (S₀ := K₀ * ρ₀) (σHat := σHat) hf hρ₀_pos hR_gt_ρ
    have h_r_pos := deriv_shellIVP_pos hf h0Hat hρ₀_pos.le hS₀ hR_gt_ρ
    nlinarith
  have hc_pos : 0 < g₁ + K₀ * g₂ := by
    have hR_comp_c1 : ContDiffOn ℝ 1 (fun ρ ↦ auxRadius f σ₀ σHat σBar ρ K₀) (Ioi 0) := by
      simpa [auxRadius_def] using contDiffOn_shootRadius_comp hf h0Hat hHatBar
        (fun _ hρ ↦ mul_nonneg hK₀.1 (le_of_lt hρ)) ((contDiff_const.mul contDiff_id).contDiffOn)
    have h_id_ev : (fun R ↦ auxRadius f σ₀ σHat σBar (auxCoreRadius f σ₀ σHat σBar R K₀) K₀)
        =ᶠ[𝓝 R₀] id := Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hR₀) fun R hR ↦
      (auxRadius_auxCoreRadius hf h0Hat hHatBar hK₀.1 hK₀.2 (le_of_lt hR)).2
    have hchain : deriv (fun ρ ↦ auxRadius f σ₀ σHat σBar ρ K₀) ρ₀ *
        deriv (fun R ↦ auxCoreRadius f σ₀ σHat σBar R K₀) R₀ = 1 := by
      have h1 := ((hR_comp_c1.contDiffAt (isOpen_Ioi.mem_nhds hρ₀_pos)).differentiableAt
        one_ne_zero).hasDerivAt
      have h2 := ((aux_R_variation hf h0Hat hHatBar hK₀.1 hK₀.2).2.1.contDiffAt
        (isOpen_Ioi.mem_nhds hR₀)).differentiableAt one_ne_zero |>.hasDerivAt
      have hc := h1.comp R₀ h2
      change HasDerivAt (fun R ↦ auxRadius f σ₀ σHat σBar (auxCoreRadius f σ₀ σHat σBar R K₀) K₀)
        _ R₀ at hc
      exact hc.unique ((hasDerivAt_id R₀).congr_of_eventuallyEq h_id_ev)
    have hc_pos' : 0 < deriv (fun ρ ↦ auxRadius f σ₀ σHat σBar ρ K₀) ρ₀ := by
      nlinarith
    have h_ev_ρ : (fun ρ ↦ auxRadius f σ₀ σHat σBar ρ K₀) =ᶠ[𝓝 ρ₀] fun ρ ↦ g₀ (ρ, K₀ * ρ) := by
      have h_tend : Tendsto (fun ρ ↦ (ρ, K₀ * ρ)) (𝓝 ρ₀) (𝓝[Ioi 0 ×ˢ Ici 0] (ρ₀, K₀ * ρ₀)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (continuousAt_id.prodMk (continuousAt_const.mul continuousAt_id))
          (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hρ₀_pos)
            fun ρ hρ ↦ ⟨hρ, mul_nonneg hK₀.1 hρ.le⟩)
      exact (h_tend.eventually hg₀_eq).mono fun ρ hρ ↦ by
        dsimp only; rw [auxRadius_def, hρ]
    have h_comp_g : HasDerivAt (fun ρ ↦ g₀ (ρ, K₀ * ρ)) (1 * g₁ + K₀ * g₂) ρ₀ :=
      hasDerivAt_prod_curve hg_fderiv rfl rfl (hasDerivAt_id' ρ₀)
        (by simpa using (hasDerivAt_id' ρ₀).const_mul K₀)
    have h_eq' := (h_comp_g.congr_of_eventuallyEq h_ev_ρ).deriv
    linarith
  have hb_rel : (g₁ + K₀ * g₂) * b = -ρ₀ * g₂ := by
    have hφ_self : φ (R₀, K₀) = ρ₀ := (hφ_eq.self_of_nhdsWithin ⟨hR₀, hK₀.1⟩).symm
    have h_prod : HasDerivAt (fun K ↦ K * φ (R₀, K)) (1 * ρ₀ + K₀ * b) K₀ := by
      simpa [hφ_self, b] using (hasDerivAt_id' K₀).fun_mul hφ_K_da
    have h_comp_K : HasDerivAt (fun K ↦ g₀ (φ (R₀, K), K * φ (R₀, K)))
        (b * g₁ + (ρ₀ + K₀ * b) * g₂) K₀ := by
      simpa [one_mul] using hasDerivAt_prod_curve hg_fderiv hφ_self
        (by rw [hφ_self]) hφ_K_da h_prod
    have h_ev_id : (fun K ↦ g₀ (φ (R₀, K), K * φ (R₀, K))) =ᶠ[𝓝[Ici 0] K₀] fun _ ↦ R₀ := by
      have h_sub_K : Ico 0 ((1 / 3 : ℝ) * f σHat) ∈ 𝓝[Ici 0] K₀ :=
        nhdsWithin_mono _ (fun _ h ↦ h) <| mem_nhdsWithin.mpr
          ⟨Iio ((1 / 3 : ℝ) * f σHat), isOpen_Iio, hK₀.2, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
      have h_map_g : Tendsto (fun K ↦ (auxCoreRadius f σ₀ σHat σBar R₀ K,
          K * auxCoreRadius f σ₀ σHat σBar R₀ K)) (𝓝[Ici 0] K₀)
          (𝓝[Ioi 0 ×ˢ Ici 0] (ρ₀, K₀ * ρ₀)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc_pair : ContinuousWithinAt
              (fun K ↦ auxCoreRadius f σ₀ σHat σBar R₀ K) (Ici 0) K₀ :=
            hρ_dw_K.continuousWithinAt
          have hc_mul : ContinuousWithinAt
              (fun K ↦ K * auxCoreRadius f σ₀ σHat σBar R₀ K) (Ici 0) K₀ :=
            continuousWithinAt_id.mul hc_pair
          exact hc_pair.tendsto.prodMk_nhds hc_mul.tendsto
        · filter_upwards [h_sub_K] with K hK
          have hp := auxCoreRadius_pos_of_gt hf h0Hat hHatBar hK.1 hK.2 hR₀
          exact ⟨hp, mul_nonneg hK.1 hp.le⟩
      filter_upwards [h_sub_K, hφ_ev_K, h_map_g.eventually hg₀_eq] with K hK hφK hgK
      rw [← hφK, ← hgK, ← auxRadius_def,
        (auxRadius_auxCoreRadius hf h0Hat hHatBar hK.1 hK.2 hR₀.le).2]
    have h_at : R₀ = g₀ (φ (R₀, K₀), K₀ * φ (R₀, K₀)) := by rw [hφ_self, hg₀_eq_self]
    have h1 := ((hasDerivAt_const K₀ R₀).hasDerivWithinAt (s := Ici 0)).derivWithin
      (uniqueDiffOn_Ici 0 K₀ hK₀.1)
    have h2 := ((h_comp_K.hasDerivWithinAt).congr_of_eventuallyEq h_ev_id.symm h_at).derivWithin
      (uniqueDiffOn_Ici 0 K₀ hK₀.1)
    have h_zero : 0 = b * g₁ + (ρ₀ + K₀ * b) * g₂ := h1.symm.trans h2
    linarith
  have hb_pos : 0 < b := by nlinarith
  refine ⟨hρ_da_R', hρ_R_pos, hb_eq ▸ hρ_dw_K, hb_eq ▸ hb_pos, fun hK₀_pos ↦ ?_⟩
  have h_nhds : Ici (0 : ℝ) ∈ 𝓝 K₀ := Ici_mem_nhds hK₀_pos
  have hρ_da_K : HasDerivAt (fun K ↦ auxCoreRadius f σ₀ σHat σBar R₀ K) b K₀ :=
    (hρ_dw_K.hasDerivAt h_nhds)
  exact ⟨hρ_da_K.congr_deriv hρ_da_K.deriv.symm, by rwa [hρ_da_K.deriv]⟩

end Papers.arxiv_2501_04212
