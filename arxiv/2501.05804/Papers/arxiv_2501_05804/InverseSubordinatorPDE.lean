module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniela Di Donato,
"Hamilton-Jacobi equations involving a Caputo time-fractional derivative",
arXiv:2501.05804 (v1), https://arxiv.org/abs/2501.05804.
Original paper copyright (c) 2025 Daniela Di Donato, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2501.05804/README.md.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Papers.arxiv_2501_05804.InverseSubordinatorTail

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
import TauCeti.Analysis.Normed.Group.CompactSupport

/-!
# Distributional Caputo PDE and Boundary Trace of `inverseStableDensity` (`Proposition 2.2`)

This module completes Section 2.2 (`Proposition 2.2`, `\label{Prop2.2}`) of `arXiv:2501.05804v1`
for the inverse `β`-stable density `ℰ_β(r, t) = inverseStableDensity β r t` (`0 < β < 1`, `t > 0`),
building on the Laplace identities, scaling, and tail decay in `InverseSubordinatorTail.lean`:

* **Riemann–Liouville kernel identity and boundary trace**:
  `stableSubDensity_one_bounded`, `stableSubDensity_time_eq_mul_inverseStableDensity`,
  `integrableOn_stableSubDensity_time`, `setIntegral_stableSubDensity_time_oi`,
  `hasDerivAt_integral_mul_inverseStableDensity`,
  `riemannLiouvilleIntegrable_deriv_integral_mul_inverseStableDensity`,
  `caputoDeriv_integral_mul_inverseStableDensity`,
  `riemannLiouvilleIntegral_stableSubDensity_eq_inverseStableDensity`, and
  `tendsto_inverseStableDensity_nhdsWithin_zero`
  (`ℰ_β(r, t) → t ^ (-β) / Real.Gamma (1 - β)` as `r → 0⁺`).
* **Full distributional weak Caputo PDE (`Proposition 2.2`)**:
  `weak_caputo_pde_inverseStableDensity` (all `φ ∈ C_c^1(ℝ)`),
  `weak_caputo_pde_inverseStableDensity_testFunction` (all `φ : 𝓓^{n}(⊤, ℝ)` with `1 ≤ n`),
  `weak_caputo_pde_inverseStableDensity_tendsto_ibp` (explicit
  `-∂_r ℰ_β - (t ^ (-β) / Γ(1 - β)) δ_0` principal-value boundary decomposition), and
  `weak_caputo_pde_inverseStableDensity_interior` (interior `TestFunction` form on `(0, ∞)`).

## Formalization notes

* In `main.tex` line 265 (`\label{Prop2.2}`), the Dirac boundary coefficient is written
  `t ^ β / Γ(1 - β)` instead of `t ^ (-β) / Γ(1 - β)`. This module establishes the sharp
  boundary trace `t ^ (-β) / Γ(1 - β)` and the distributional weak PDE; `Errata.lean` gives the
  corresponding Laplace and Riemann–Liouville counterexamples for `t ^ β`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff Distributions ENNReal Interval NNReal

namespace Papers.arxiv_2501_05804

/-! ### Part 3: Riemann–Liouville kernel identity and boundary trace -/

section KernelAndBoundaryTrace

/-- Uniform global upper bound on the unit-time `β`-stable subordinator density
`stableSubDensity (2 * β) 1` for `0 < β < 1`. -/
theorem stableSubDensity_one_bounded {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ M > 0, ∀ x : ℝ, stableSubDensity (2 * β) 1 x ≤ M := by
  obtain ⟨C, hC0, hC⟩ := stableSubDensity_one_decay hβ0 hβ1
  have hcont : ContinuousOn (stableSubDensity (2 * β) 1) (Icc 0 1) :=
    (continuous_stableSubDensity (2 * β) 1).continuousOn
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  let M : ℝ := max (max C M₀) 1
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x ↦ ?_⟩
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [stableSubDensity_of_nonpos_right (by linarith) (by linarith) 1 hx0]
    exact le_trans zero_le_one (le_max_right _ _)
  · rcases le_or_gt x 1 with hx1 | hx1
    · have hmem : stableSubDensity (2 * β) 1 x ∈ stableSubDensity (2 * β) 1 '' Icc 0 1 :=
        ⟨x, ⟨hx0.le, hx1⟩, rfl⟩
      exact (hM₀ hmem).trans ((le_max_right C M₀).trans (le_max_left _ _))
    · have hpow : x ^ (-1 - β) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by linarith)
      have hbd := (hC x hx1.le).trans (mul_le_of_le_one_right hC0.le hpow)
      exact hbd.trans ((le_max_left C M₀).trans (le_max_left _ _))

/-- Exact identity relating `stableSubDensity (2 * β) r τ` and `inverseStableDensity β r τ` for
`0 < β < 1`, `0 < r`, and `0 < τ`:
`stableSubDensity (2 * β) r τ = (β * r / τ) * inverseStableDensity β r τ`. -/
theorem stableSubDensity_time_eq_mul_inverseStableDensity {β r τ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hr : 0 < r) (hτ : 0 < τ) :
    stableSubDensity (2 * β) r τ = (β * r / τ) * inverseStableDensity β r τ := by
  rw [stableSubDensity_scale (by linarith) (by linarith) hr τ,
    inverseStableDensity_of_pos hr hτ]
  have hexp : -(2 / (2 * β)) = -1 / β := by field_simp [hβ0.ne']
  have hrpow : r * r ^ (-1 - 1 / β) = r ^ (-1 / β) := by
    conv_lhs => arg 1; rw [← Real.rpow_one r]
    rw [← Real.rpow_add hr]
    congr 1
    ring
  rw [hexp]
  calc
    r ^ (-1 / β) * stableSubDensity (2 * β) 1 (τ * r ^ (-1 / β)) =
        (β / τ * (τ / β)) * ((r * r ^ (-1 - 1 / β)) *
          stableSubDensity (2 * β) 1 (τ * r ^ (-1 / β))) := by
      rw [hrpow]; field_simp [hβ0.ne', hτ.ne']
    _ = (β * r / τ) * ((τ / β) * r ^ (-1 - 1 / β) *
          stableSubDensity (2 * β) 1 (τ * r ^ (-1 / β))) := by ring

/-- Integrability of `r ↦ stableSubDensity (2 * β) r τ` on `(0, ∞)` for `0 < β < 1` and
`0 < τ`. -/
theorem integrableOn_stableSubDensity_time {β τ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hτ : 0 < τ) :
    IntegrableOn (fun r : ℝ ↦ stableSubDensity (2 * β) r τ) (Ioi 0) volume := by
  have hint := (integrableOn_rpow_mul_inverseStableDensity hβ0 hβ1 hτ one_pos).const_mul (β / τ)
  refine IntegrableOn.congr_fun hint (fun r hr ↦ ?_) measurableSet_Ioi
  rw [Real.rpow_one, stableSubDensity_time_eq_mul_inverseStableDensity hβ0 hβ1 (mem_Ioi.mp hr) hτ]
  ring

/-- Total `r`-integral of `stableSubDensity (2 * β) r τ` over `(0, ∞)`:
`∫ r in Ioi 0, stableSubDensity (2 * β) r τ = τ ^ (β - 1) / Real.Gamma β`. -/
theorem setIntegral_stableSubDensity_time_oi {β τ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hτ : 0 < τ) :
    (∫ r in Ioi (0 : ℝ), stableSubDensity (2 * β) r τ) = τ ^ (β - 1) / Real.Gamma β := by
  have heq : EqOn (fun r : ℝ ↦ stableSubDensity (2 * β) r τ)
      (fun r : ℝ ↦ (β / τ) * (r * inverseStableDensity β r τ)) (Ioi 0) := by
    intro r hr
    dsimp only
    rw [stableSubDensity_time_eq_mul_inverseStableDensity hβ0 hβ1 (mem_Ioi.mp hr) hτ]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_id_mul_inverseStableDensity hβ0 hβ1 hτ, inverseStableMomentConst_one]
  have hΓ : Real.Gamma (β + 1) = β * Real.Gamma β := Real.Gamma_add_one hβ0.ne'
  have hτpow : τ ^ β * τ⁻¹ = τ ^ (β - 1) := by
    rw [← Real.rpow_neg_one τ, ← Real.rpow_add hτ, sub_eq_add_neg]
  rw [hΓ]
  calc
    (β / τ) * ((1 / (β * Real.Gamma β)) * τ ^ β) =
        (τ ^ β * τ⁻¹) / Real.Gamma β := by
      have hG : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ0).ne'
      field_simp [hβ0.ne', hτ.ne', hG]
    _ = τ ^ (β - 1) / Real.Gamma β := by rw [hτpow]

private theorem integrableOn_sub_rpow_Ioo {β t : ℝ} (hβ1 : β < 1) (ht : 0 < t) :
    IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (-β)) (Ioo 0 t) volume := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hG1β : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos h1β
  have hrl := riemannLiouvilleIntegral_sub_rpow (a := (0 : ℝ)) h1β (by norm_num : (-1 : ℝ) < 0) ht
  rw [riemannLiouvilleIntegral_def] at hrl
  simp only [sub_zero, Real.rpow_zero, smul_eq_mul, mul_one, zero_add, Real.Gamma_one,
    show (1 - β) - 1 = -β by ring] at hrl
  have hval : (∫ τ in Ioo (0 : ℝ) t, (t - τ) ^ (-β)) = t ^ (1 - β) / (1 - β) := by
    have hmul : ∫ τ in Ioo (0 : ℝ) t, (t - τ) ^ (-β) =
        Real.Gamma (1 - β) *
          ∫ τ in Ioo (0 : ℝ) t, ((t - τ) ^ (-β) / Real.Gamma (1 - β)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
      field_simp [hG1β.ne']
    rw [hmul, hrl, show (1 - β) + 0 + 1 = (1 - β) + 1 by ring,
      show (1 - β) + 0 = 1 - β by ring, Real.Gamma_add_one h1β.ne']
    field_simp [h1β.ne', hG1β.ne']
  have hne : (∫ τ in Ioo (0 : ℝ) t, (t - τ) ^ (-β)) ≠ 0 := by
    rw [hval]
    exact (div_pos (Real.rpow_pos_of_pos ht _) h1β).ne'
  by_contra hnot
  exact hne (integral_undef hnot)

private theorem norm_le_of_deriv_le_Ioi {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {M : ℝ}
    (hM : ∀ r ∈ Ioi (0 : ℝ), |deriv φ r| ≤ M) {r : ℝ} (hr : 0 < r) :
    |φ r| ≤ |φ 1| + M + M * r := by
  have hdiff : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ φ x := fun x _ ↦
    (hφ.differentiable one_ne_zero).differentiableAt
  have hbd : ∀ x ∈ Ioi (0 : ℝ), ‖deriv φ x‖ ≤ M := fun x hx ↦ by
    simpa [Real.norm_eq_abs] using hM x hx
  have hmvt := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le hdiff hbd
    (mem_Ioi.mpr one_pos) (mem_Ioi.mpr hr)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1 one_pos)
  have hr_bd : |r - 1| ≤ r + 1 := (abs_sub _ _).trans (by rw [abs_of_pos hr, abs_one])
  have hmul : M * |r - 1| ≤ M * (r + 1) := mul_le_mul_of_nonneg_left hr_bd hM0
  have htri : |φ r| - |φ 1| ≤ |φ r - φ 1| := abs_sub_abs_le_abs_sub _ _
  linarith

private theorem integrableOn_mul_inverseStableDensity_of_deriv_bd {β t M : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (ht : 0 < t) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hM : ∀ r ∈ Ioi (0 : ℝ), |deriv φ r| ≤ M) :
    IntegrableOn (fun r : ℝ ↦ φ r * inverseStableDensity β r t) (Ioi 0) volume := by
  have hdom : IntegrableOn (fun r : ℝ ↦ (|φ 1| + M) * inverseStableDensity β r t +
      M * (r * inverseStableDensity β r t)) (Ioi 0) volume := by
    have h1 := (integrableOn_inverseStableDensity hβ0 hβ1 ht).const_mul (|φ 1| + M)
    have h2_int := integrableOn_rpow_mul_inverseStableDensity hβ0 hβ1 ht one_pos
    have h2 : IntegrableOn (fun r : ℝ ↦ M * (r * inverseStableDensity β r t)) (Ioi 0) volume :=
      IntegrableOn.congr_fun (h2_int.const_mul M)
        (fun r _ ↦ by simp only [Real.rpow_one]) measurableSet_Ioi
    exact h1.add h2
  refine hdom.mono' ?_ ?_
  · exact (hφ.continuous).aestronglyMeasurable.mul
      (measurable_inverseStableDensity β t).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr_pos : 0 < r := mem_Ioi.mp hr
    have hℰ : 0 ≤ inverseStableDensity β r t := inverseStableDensity_nonneg hβ0 r t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hℰ]
    calc
      |φ r| * inverseStableDensity β r t ≤ (|φ 1| + M + M * r) * inverseStableDensity β r t :=
        mul_le_mul_of_nonneg_right (norm_le_of_deriv_le_Ioi hφ hM hr_pos) hℰ
      _ = (|φ 1| + M) * inverseStableDensity β r t + M * (r * inverseStableDensity β r t) := by ring

/-- Parametric time derivative and integrability for `τ ↦ ∫ r in Ioi 0, φ r * ℰ_β(r, τ)` when
`φ : ℝ → ℝ` is `C^1` with uniformly bounded derivative on `(0, ∞)`. This applies equally to
compactly supported test functions `φ ∈ C_c^1(ℝ)` and to exponential modes `φ(r) = exp (-n * r)`. -/
theorem hasDerivAt_integral_mul_inverseStableDensity {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {M : ℝ} (hM : ∀ r ∈ Ioi (0 : ℝ), |deriv φ r| ≤ M) :
    IntegrableOn (fun r : ℝ ↦ φ r * inverseStableDensity β r t) (Ioi 0) volume ∧
      IntegrableOn (fun r : ℝ ↦ deriv φ r * stableSubDensity (2 * β) r t) (Ioi 0) volume ∧
      HasDerivAt (fun τ : ℝ ↦ ∫ r in Ioi (0 : ℝ), φ r * inverseStableDensity β r τ)
        (∫ r in Ioi (0 : ℝ), deriv φ r * stableSubDensity (2 * β) r t) t := by
  have hint_phi := integrableOn_mul_inverseStableDensity_of_deriv_bd hβ0 hβ1 ht hφ hM
  have hint_deriv :
      IntegrableOn (fun r : ℝ ↦ deriv φ r * stableSubDensity (2 * β) r t) (Ioi 0) volume := by
    refine ((integrableOn_stableSubDensity_time hβ0 hβ1 ht).const_mul M).mono' ?_ ?_
    · have hc_d : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
      have hc_sd : ContinuousOn (fun r : ℝ ↦ stableSubDensity (2 * β) r t) (Ioi 0) := by
        have h1 : ContinuousOn (fun r : ℝ ↦ (β * r / t) * inverseStableDensity β r t) (Ioi 0) :=
          (((continuousOn_const.mul continuousOn_id).div_const t).mul
            (inverseStableDensity_contDiffOn_Ioi ht).continuousOn)
        refine h1.congr fun r hr ↦ ?_
        exact stableSubDensity_time_eq_mul_inverseStableDensity hβ0 hβ1 (mem_Ioi.mp hr) ht
      exact hc_d.aestronglyMeasurable.mul (hc_sd.aestronglyMeasurable measurableSet_Ioi)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hsd : 0 ≤ stableSubDensity (2 * β) r t := stableSubDensity_nonneg (2 * β) r t
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsd]
      exact mul_le_mul_of_nonneg_right (hM r hr) hsd
  have hα0 : 0 < 2 * β := by linarith
  have hα2 : 2 * β < 2 := by linarith
  let F : ℝ → ℝ → ℝ := fun τ u ↦ φ (τ ^ β * u ^ (-β)) * stableSubDensity (2 * β) 1 u
  let F' : ℝ → ℝ → ℝ := fun τ u ↦
    deriv φ (τ ^ β * u ^ (-β)) * (β * τ ^ (β - 1) * u ^ (-β)) * stableSubDensity (2 * β) 1 u
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hS : Ioo (t / 2) (2 * t) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1 one_pos)
  have hF_meas : ∀ τ : ℝ, Measurable (F τ) := fun τ ↦
    (hφ.continuous.measurable.comp (measurable_const.mul (measurable_id.pow_const (-β)))).mul
      (measurable_stableSubDensity (2 * β) 1)
  have hF'_meas : Measurable (F' t) := by
    have hc_d : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
    have hm_arg : Measurable (fun u : ℝ ↦ t ^ β * u ^ (-β)) :=
      measurable_const.mul (measurable_id.pow_const (-β))
    have hm1 : Measurable (fun u : ℝ ↦ deriv φ (t ^ β * u ^ (-β))) :=
      hc_d.measurable.comp hm_arg
    have hm2 : Measurable (fun u : ℝ ↦ β * t ^ (β - 1) * u ^ (-β)) :=
      measurable_const.mul (measurable_id.pow_const (-β))
    exact (hm1.mul hm2).mul (measurable_stableSubDensity (2 * β) 1)
  have hF_int : Integrable (F t) μ := by
    have hdom : Integrable (fun u : ℝ ↦
        (|φ 1| + M) * stableSubDensity (2 * β) 1 u +
          (M * t ^ β) * (u ^ (-β) * stableSubDensity (2 * β) 1 u)) μ :=
      ((integrableOn_stableSubDensity (2 * β) 1).const_mul (|φ 1| + M)).add
        ((integrableOn_rpow_neg_mul_stableSubDensity hα0 hα2 one_pos hβ0).const_mul (M * t ^ β))
    refine hdom.mono' (hF_meas t).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := mem_Ioi.mp hu
    have hr_pos : 0 < t ^ β * u ^ (-β) :=
      mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hu_pos _)
    have hsd : 0 ≤ stableSubDensity (2 * β) 1 u := stableSubDensity_nonneg (2 * β) 1 u
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsd]
    calc
      |φ (t ^ β * u ^ (-β))| * stableSubDensity (2 * β) 1 u ≤
          (|φ 1| + M + M * (t ^ β * u ^ (-β))) * stableSubDensity (2 * β) 1 u :=
        mul_le_mul_of_nonneg_right (norm_le_of_deriv_le_Ioi hφ hM hr_pos) hsd
      _ = (|φ 1| + M) * stableSubDensity (2 * β) 1 u +
            (M * t ^ β) * (u ^ (-β) * stableSubDensity (2 * β) 1 u) := by ring
  let B : ℝ → ℝ := fun u ↦
    (M * β * (t / 2) ^ (β - 1)) * (u ^ (-β) * stableSubDensity (2 * β) 1 u)
  have hB_int : Integrable B μ :=
    (integrableOn_rpow_neg_mul_stableSubDensity hα0 hα2 one_pos hβ0).const_mul _
  have hbound : ∀ᵐ u ∂μ, ∀ τ ∈ Ioo (t / 2) (2 * t), ‖F' τ u‖ ≤ B u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu τ hτ
    have hu_pos : 0 < u := mem_Ioi.mp hu
    have hτ_pos : 0 < τ := lt_trans (by positivity) hτ.1
    have hr_pos : 0 < τ ^ β * u ^ (-β) :=
      mul_pos (Real.rpow_pos_of_pos hτ_pos _) (Real.rpow_pos_of_pos hu_pos _)
    have hpow_le : τ ^ (β - 1) ≤ (t / 2) ^ (β - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hτ.1.le (by linarith)
    have hsd : 0 ≤ stableSubDensity (2 * β) 1 u := stableSubDensity_nonneg (2 * β) 1 u
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hsd,
      abs_of_nonneg (mul_nonneg (mul_nonneg hβ0.le (Real.rpow_nonneg hτ_pos.le _))
        (Real.rpow_nonneg hu_pos.le _))]
    calc
      |deriv φ (τ ^ β * u ^ (-β))| * (β * τ ^ (β - 1) * u ^ (-β)) *
          stableSubDensity (2 * β) 1 u ≤
          M * (β * (t / 2) ^ (β - 1) * u ^ (-β)) * stableSubDensity (2 * β) 1 u := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (hM _ hr_pos) ?_
          (by positivity) hM0) hsd
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hβ0.le)
          (Real.rpow_nonneg hu_pos.le _)
      _ = B u := by dsimp [B]; ring
  have hdiff : ∀ᵐ u ∂μ, ∀ τ ∈ Ioo (t / 2) (2 * t), HasDerivAt (F · u) (F' τ u) τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu τ hτ
    have hτ_pos : 0 < τ := lt_trans (by positivity) hτ.1
    have hd_r : HasDerivAt (fun s : ℝ ↦ s ^ β * u ^ (-β)) (β * τ ^ (β - 1) * u ^ (-β)) τ :=
      ((Real.hasDerivAt_rpow_const (Or.inl hτ_pos.ne')).mul_const (u ^ (-β))).congr_deriv
        (by ring)
    have hφ_d : HasDerivAt φ (deriv φ (τ ^ β * u ^ (-β))) (τ ^ β * u ^ (-β)) :=
      ((hφ.differentiable one_ne_zero).differentiableAt).hasDerivAt
    exact (hφ_d.comp τ hd_r).mul_const (stableSubDensity (2 * β) 1 u)
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hS
    (Eventually.of_forall fun τ ↦ (hF_meas τ).aestronglyMeasurable) hF_int
    hF'_meas.aestronglyMeasurable hbound hB_int hdiff
  have hev_eq : (fun τ : ℝ ↦ ∫ u in Ioi (0 : ℝ), F τ u) =ᶠ[𝓝 t]
      fun τ : ℝ ↦ ∫ r in Ioi (0 : ℝ), φ r * inverseStableDensity β r τ := by
    filter_upwards [hS] with τ hτ
    have hτ_pos : 0 < τ := lt_trans (by positivity) hτ.1
    exact (setIntegral_mul_inverseStableDensity hβ0 hτ_pos φ).symm
  have hderiv_val :
      (∫ u in Ioi (0 : ℝ), F' t u) =
        ∫ r in Ioi (0 : ℝ), deriv φ r * stableSubDensity (2 * β) r t := by
    have hcov := setIntegral_mul_inverseStableDensity hβ0 ht
      (fun r : ℝ ↦ deriv φ r * (β * r / t))
    have hlhs :
        (∫ r in Ioi (0 : ℝ), (deriv φ r * (β * r / t)) * inverseStableDensity β r t) =
          ∫ r in Ioi (0 : ℝ), deriv φ r * stableSubDensity (2 * β) r t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      rw [stableSubDensity_time_eq_mul_inverseStableDensity hβ0 hβ1 (mem_Ioi.mp hr) ht]
      ring
    have hrhs :
        (∫ u in Ioi (0 : ℝ), (deriv φ (t ^ β * u ^ (-β)) * (β * (t ^ β * u ^ (-β)) / t)) *
            stableSubDensity (2 * β) 1 u) =
          ∫ u in Ioi (0 : ℝ), F' t u := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have ht_pow : t ^ β / t = t ^ (β - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one t, ← Real.rpow_add ht, sub_eq_add_neg]
      dsimp only [F']
      have heq : β * (t ^ β * u ^ (-β)) / t = β * t ^ (β - 1) * u ^ (-β) := by
        calc
          β * (t ^ β * u ^ (-β)) / t = β * (t ^ β / t) * u ^ (-β) := by ring
          _ = β * t ^ (β - 1) * u ^ (-β) := by rw [ht_pow]
      rw [heq]
    rw [← hlhs, hcov, hrhs]
  refine ⟨hint_phi, hint_deriv, ?_⟩
  rw [← hderiv_val]
  exact hderiv.congr_of_eventuallyEq hev_eq.symm

/-- Genuine Riemann–Liouville integrability of `deriv (fun τ ↦ ∫ r in Ioi 0, φ r * ℰ_β(r, τ))`
on `(0, t]` whenever `φ : ℝ → ℝ` is `C^1` with uniformly bounded derivative on `(0, ∞)`. -/
theorem riemannLiouvilleIntegrable_deriv_integral_mul_inverseStableDensity {β t : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (ht : 0 < t) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {M : ℝ}
    (hM : ∀ r ∈ Ioi (0 : ℝ), |deriv φ r| ≤ M) :
    RiemannLiouvilleIntegrable (1 - β) 0
      (deriv fun τ : ℝ ↦ ∫ r in Ioi (0 : ℝ), φ r * inverseStableDensity β r τ) t := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hG1β : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos h1β
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  let F : ℝ → ℝ := fun τ ↦ ∫ r in Ioi (0 : ℝ), φ r * inverseStableDensity β r τ
  have hm_deriv : AEStronglyMeasurable
      (fun τ : ℝ ↦ ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • deriv F τ)
      (volume.restrict (Ioo 0 t)) := by
    have hm1 : Measurable (fun τ : ℝ ↦ (t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) :=
      ((measurable_const.sub measurable_id).pow_const _).div_const _
    exact (hm1.mul (measurable_deriv F)).aestronglyMeasurable
  have hint_rpow : RiemannLiouvilleIntegrable (1 - β) 0 (fun τ : ℝ ↦ τ ^ (β - 1)) t := by
    rw [riemannLiouvilleIntegrable_iff]
    have hval :
        (∫ τ in Ioo (0 : ℝ) t, ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • τ ^ (β - 1)) =
          Real.Gamma β := by
      have hrl := riemannLiouvilleIntegral_sub_rpow (a := (0 : ℝ)) h1β (by linarith : -1 < β - 1) ht
      rw [riemannLiouvilleIntegral_def] at hrl
      simpa [show 1 - β + (β - 1) + 1 = 1 by ring, show 1 - β + (β - 1) = 0 by ring] using hrl
    have hne : (∫ τ in Ioo (0 : ℝ) t,
        ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • τ ^ (β - 1)) ≠ 0 := by
      rw [hval]; exact hGβ.ne'
    by_contra hnot
    exact hne (integral_undef hnot)
  have hint_dom := hint_rpow.smul (|M| / Real.Gamma β)
  rw [riemannLiouvilleIntegrable_iff] at hint_dom ⊢
  refine hint_dom.mono' hm_deriv ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  have hd := (hasDerivAt_integral_mul_inverseStableDensity hβ0 hβ1 hτ.1 hφ hM).2.2.deriv
  have hint_sd := (hasDerivAt_integral_mul_inverseStableDensity hβ0 hβ1 hτ.1 hφ hM).2.1
  have hbd : |deriv F τ| ≤ (|M| / Real.Gamma β) * τ ^ (β - 1) := by
    rw [hd]
    calc
      |∫ r in Ioi (0 : ℝ), deriv φ r * stableSubDensity (2 * β) r τ| ≤
          ∫ r in Ioi (0 : ℝ), ‖deriv φ r * stableSubDensity (2 * β) r τ‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ r in Ioi (0 : ℝ), |M| * stableSubDensity (2 * β) r τ := by
        refine setIntegral_mono_on hint_sd.norm
          ((integrableOn_stableSubDensity_time hβ0 hβ1 hτ.1).const_mul |M|)
          measurableSet_Ioi fun r hr ↦ ?_
        have hsd : 0 ≤ stableSubDensity (2 * β) r τ := stableSubDensity_nonneg (2 * β) r τ
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsd]
        exact mul_le_mul_of_nonneg_right ((hM r hr).trans (le_abs_self M)) hsd
      _ = |M| * (τ ^ (β - 1) / Real.Gamma β) := by
        rw [integral_const_mul, setIntegral_stableSubDensity_time_oi hβ0 hβ1 hτ.1]
      _ = (|M| / Real.Gamma β) * τ ^ (β - 1) := by ring
  have hker_nn : 0 ≤ (t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β) :=
    div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _) hG1β.le
  rw [smul_eq_mul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hker_nn]
  exact mul_le_mul_of_nonneg_left hbd hker_nn

private theorem integrable_prod_rlKernel_mul_stableSubDensity {β t : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (ht : 0 < t) :
    Integrable (fun p : ℝ × ℝ ↦
      ((t - p.1) ^ (-β) / Real.Gamma (1 - β)) * stableSubDensity (2 * β) p.2 p.1)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioi 0))) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hG1β : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos h1β
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  have hae_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦
        ((t - p.1) ^ (-β) / Real.Gamma (1 - β)) * stableSubDensity (2 * β) p.2 p.1)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioi 0))) := by
    rw [Measure.prod_restrict]
    let g : ℝ × ℝ → ℝ := fun p ↦
      ((t - p.1) ^ (-β) / Real.Gamma (1 - β)) *
        (p.2 ^ (-1 / β) * stableSubDensity (2 * β) 1 (p.1 * p.2 ^ (-1 / β)))
    have hcont : ContinuousOn g ((Ioo 0 t) ×ˢ (Ioi 0)) := by
      refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.div ?_ continuousOn_const fun _ _ ↦ hG1β.ne'
        refine ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_fst) fun p hp ↦ ?_
        exact Or.inl (sub_pos.mpr hp.1.2).ne'
      · refine ContinuousOn.mul ?_ ?_
        · refine ContinuousOn.rpow_const continuousOn_snd fun p hp ↦ Or.inl hp.2.ne'
        · refine (continuous_stableSubDensity (2 * β) 1).comp_continuousOn ?_
          exact continuousOn_fst.mul
            (ContinuousOn.rpow_const continuousOn_snd fun p hp ↦ Or.inl hp.2.ne')
    refine (hcont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioi)).congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)] with p hp
    dsimp only [g]
    rw [stableSubDensity_scale (by linarith) (by linarith) hp.2 p.1]
    have hexp : -(2 / (2 * β)) = -1 / β := by field_simp [hβ0.ne']
    rw [hexp]
  rw [integrable_prod_iff hae_meas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    exact (integrableOn_stableSubDensity_time hβ0 hβ1 hτ.1).const_mul _
  · have heq : EqOn
        (fun τ : ℝ ↦ ∫ r in Ioi (0 : ℝ),
          ‖((t - τ) ^ (-β) / Real.Gamma (1 - β)) * stableSubDensity (2 * β) r τ‖)
        (fun τ : ℝ ↦ ((t - τ) ^ (-β) / Real.Gamma (1 - β)) * (τ ^ (β - 1) / Real.Gamma β))
        (Ioo 0 t) := by
      intro τ hτ
      dsimp only
      have hker_nn : 0 ≤ (t - τ) ^ (-β) / Real.Gamma (1 - β) :=
        div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _) hG1β.le
      have hcongr : (∫ r in Ioi (0 : ℝ),
            ‖((t - τ) ^ (-β) / Real.Gamma (1 - β)) * stableSubDensity (2 * β) r τ‖) =
          ∫ r in Ioi (0 : ℝ),
            ((t - τ) ^ (-β) / Real.Gamma (1 - β)) * stableSubDensity (2 * β) r τ := by
        refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
        rw [Real.norm_of_nonneg (mul_nonneg hker_nn (stableSubDensity_nonneg (2 * β) r τ))]
      rw [hcongr, integral_const_mul, setIntegral_stableSubDensity_time_oi hβ0 hβ1 hτ.1]
    have hint_outer : IntegrableOn
        (fun τ : ℝ ↦ ((t - τ) ^ (-β) / Real.Gamma (1 - β)) * (τ ^ (β - 1) / Real.Gamma β))
        (Ioo 0 t) volume := by
      have hval :
          (∫ τ in Ioo (0 : ℝ) t,
              ((t - τ) ^ (-β) / Real.Gamma (1 - β)) * (τ ^ (β - 1) / Real.Gamma β)) = 1 := by
        have hrl := riemannLiouvilleIntegral_sub_rpow (a := (0 : ℝ)) h1β (by linarith : -1 < β - 1)
          ht
        rw [riemannLiouvilleIntegral_def] at hrl
        simp only [sub_zero, show (1 - β) + (β - 1) = 0 by ring, show (β - 1) + 1 = β by ring,
          zero_add, Real.rpow_zero, Real.Gamma_one, div_one, mul_one,
          show (1 - β) - 1 = -β by ring] at hrl
        have hrew :
            (∫ τ in Ioo (0 : ℝ) t,
                ((t - τ) ^ (-β) / Real.Gamma (1 - β)) * (τ ^ (β - 1) / Real.Gamma β)) =
              (Real.Gamma β)⁻¹ *
                ∫ τ in Ioo (0 : ℝ) t, ((t - τ) ^ (-β) / Real.Gamma (1 - β)) • τ ^ (β - 1) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
          rw [smul_eq_mul]; ring
        rw [hrew, hrl, inv_mul_cancel₀ hGβ.ne']
      have hne :
          (∫ τ in Ioo (0 : ℝ) t,
              ((t - τ) ^ (-β) / Real.Gamma (1 - β)) * (τ ^ (β - 1) / Real.Gamma β)) ≠ 0 := by
        rw [hval]; exact one_ne_zero
      by_contra hnot
      exact hne (integral_undef hnot)
    exact IntegrableOn.congr_fun hint_outer (fun τ hτ ↦ (heq hτ).symm) measurableSet_Ioo

/-- Fubini swap identity for the Caputo derivative of `τ ↦ ∫ r in Ioi 0, φ r * ℰ_β(r, τ)`:
`caputoDeriv β 0 (fun τ ↦ ∫ r in Ioi 0, φ r * ℰ_β(r, τ)) t =
  ∫ r in Ioi 0, deriv φ r * riemannLiouvilleIntegral (1 - β) 0 (stableSubDensity (2 * β) r) t`
for every `C^1` function `φ` with uniformly bounded derivative on `(0, ∞)`. -/
theorem caputoDeriv_integral_mul_inverseStableDensity {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {M : ℝ}
    (hM : ∀ r ∈ Ioi (0 : ℝ), |deriv φ r| ≤ M) :
    caputoDeriv β 0 (fun τ : ℝ ↦ ∫ r in Ioi (0 : ℝ), φ r * inverseStableDensity β r τ) t =
      ∫ r in Ioi (0 : ℝ),
        deriv φ r * riemannLiouvilleIntegral (1 - β) 0 (stableSubDensity (2 * β) r) t := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hG1β : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos h1β
  have hderiv_eq : EqOn
      (deriv fun τ : ℝ ↦ ∫ r in Ioi (0 : ℝ), φ r * inverseStableDensity β r τ)
      (fun τ : ℝ ↦ ∫ r in Ioi (0 : ℝ), deriv φ r * stableSubDensity (2 * β) r τ)
      (Ioo 0 t) := fun τ hτ ↦
    (hasDerivAt_integral_mul_inverseStableDensity hβ0 hβ1 hτ.1 hφ hM).2.2.deriv
  rw [caputoDeriv_def, riemannLiouvilleIntegral_congr hderiv_eq, riemannLiouvilleIntegral_def]
  have heq_sub :
      (∫ τ in Ioo (0 : ℝ) t, ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) •
          ∫ r in Ioi (0 : ℝ), deriv φ r * stableSubDensity (2 * β) r τ) =
        ∫ τ in Ioo (0 : ℝ) t, ∫ r in Ioi (0 : ℝ),
          ((t - τ) ^ (-β) / Real.Gamma (1 - β)) * (deriv φ r * stableSubDensity (2 * β) r τ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    rw [smul_eq_mul, ← integral_const_mul, show (1 - β) - 1 = -β by ring]
  have hprod_int : Integrable
      (fun p : ℝ × ℝ ↦
        ((t - p.1) ^ (-β) / Real.Gamma (1 - β)) * (deriv φ p.2 * stableSubDensity (2 * β) p.2 p.1))
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioi 0))) := by
    have hbase := (integrable_prod_rlKernel_mul_stableSubDensity hβ0 hβ1 ht).const_mul M
    have hm_d : Measurable (fun p : ℝ × ℝ ↦ deriv φ p.2) :=
      (hφ.continuous_deriv le_rfl).measurable.comp measurable_snd
    have hm_all : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦
          ((t - p.1) ^ (-β) / Real.Gamma (1 - β)) *
            (deriv φ p.2 * stableSubDensity (2 * β) p.2 p.1))
        ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioi 0))) := by
      have hm1 := (integrable_prod_rlKernel_mul_stableSubDensity hβ0 hβ1 ht).1
      have hm_eq :
          (fun p : ℝ × ℝ ↦
            ((t - p.1) ^ (-β) / Real.Gamma (1 - β)) *
              (deriv φ p.2 * stableSubDensity (2 * β) p.2 p.1)) =
          fun p : ℝ × ℝ ↦
            deriv φ p.2 * (((t - p.1) ^ (-β) / Real.Gamma (1 - β)) *
              stableSubDensity (2 * β) p.2 p.1) := by
        ext p; ring
      rw [hm_eq]
      exact hm_d.aestronglyMeasurable.mul hm1
    refine hbase.mono' hm_all ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)] with p hp
    have hker_nn : 0 ≤ (t - p.1) ^ (-β) / Real.Gamma (1 - β) :=
      div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hp.1.2.le) _) hG1β.le
    have hsd : 0 ≤ stableSubDensity (2 * β) p.2 p.1 := stableSubDensity_nonneg (2 * β) p.2 p.1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hker_nn, abs_of_nonneg hsd]
    calc
      ((t - p.1) ^ (-β) / Real.Gamma (1 - β)) * (|deriv φ p.2| * stableSubDensity (2 * β) p.2 p.1) ≤
          ((t - p.1) ^ (-β) / Real.Gamma (1 - β)) * (M * stableSubDensity (2 * β) p.2 p.1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM p.2 hp.2) hsd) hker_nn
      _ = M * (((t - p.1) ^ (-β) / Real.Gamma (1 - β)) * stableSubDensity (2 * β) p.2 p.1) := by
        ring
  rw [heq_sub, MeasureTheory.integral_integral_swap hprod_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  rw [smul_eq_mul, show (1 - β) - 1 = -β by ring]
  ring

private theorem continuousOn_riemannLiouvilleIntegral_stableSubDensity {β t : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (ht : 0 < t) :
    ContinuousOn (fun r : ℝ ↦ riemannLiouvilleIntegral (1 - β) 0 (stableSubDensity (2 * β) r) t)
      (Ioi 0) := by
  obtain ⟨M, _, hM⟩ := stableSubDensity_one_bounded hβ0 hβ1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hG1β : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos h1β
  intro r₀ hr₀
  have hr₀_pos : 0 < r₀ := mem_Ioi.mp hr₀
  rw [continuousWithinAt_iff_continuousAt (Ioi_mem_nhds hr₀_pos)]
  let K : ℝ → ℝ → ℝ := fun r τ ↦
    ((t - τ) ^ (-β) / Real.Gamma (1 - β)) * stableSubDensity (2 * β) r τ
  let b : ℝ → ℝ := fun τ ↦ (((r₀ / 2) ^ (-1 / β) * M) / Real.Gamma (1 - β)) * (t - τ) ^ (-β)
  have hS : Ioo (r₀ / 2) (2 * r₀) ∈ 𝓝 r₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ r in 𝓝 r₀,
      AEStronglyMeasurable (K r) (volume.restrict (Ioo 0 t)) := by
    filter_upwards [hS] with r _
    have hcont : ContinuousOn (K r) (Ioo 0 t) := by
      refine ContinuousOn.mul ?_ (continuous_stableSubDensity (2 * β) r).continuousOn
      refine ContinuousOn.div ?_ continuousOn_const fun _ _ ↦ hG1β.ne'
      exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun τ hτ ↦
        Or.inl (sub_pos.mpr hτ.2).ne'
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have h_bound : ∀ᶠ r in 𝓝 r₀, ∀ᵐ τ ∂(volume.restrict (Ioo 0 t)), ‖K r τ‖ ≤ b τ := by
    filter_upwards [hS] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hr_pos : 0 < r := lt_trans (half_pos hr₀_pos) hr.1
    have hker_nn : 0 ≤ (t - τ) ^ (-β) / Real.Gamma (1 - β) :=
      div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _) hG1β.le
    have hsd_le : stableSubDensity (2 * β) r τ ≤ (r₀ / 2) ^ (-1 / β) * M := by
      rw [stableSubDensity_scale (by linarith) (by linarith) hr_pos τ]
      have hexp : -(2 / (2 * β)) = -1 / β := by field_simp [hβ0.ne']
      rw [hexp]
      have hpow : r ^ (-1 / β) ≤ (r₀ / 2) ^ (-1 / β) :=
        Real.rpow_le_rpow_of_nonpos (half_pos hr₀_pos) hr.1.le
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) hβ0.le)
      exact mul_le_mul hpow (hM _) (stableSubDensity_nonneg (2 * β) 1 _)
        (Real.rpow_nonneg (half_pos hr₀_pos).le _)
    rw [Real.norm_of_nonneg (mul_nonneg hker_nn (stableSubDensity_nonneg (2 * β) r τ))]
    calc
      ((t - τ) ^ (-β) / Real.Gamma (1 - β)) * stableSubDensity (2 * β) r τ ≤
          ((t - τ) ^ (-β) / Real.Gamma (1 - β)) * ((r₀ / 2) ^ (-1 / β) * M) :=
        mul_le_mul_of_nonneg_left hsd_le hker_nn
      _ = b τ := by dsimp [b]; ring
  have hb_int : Integrable b (volume.restrict (Ioo 0 t)) :=
    (integrableOn_sub_rpow_Ioo hβ1 ht).const_mul _
  have hcont_at : ∀ᵐ τ ∂(volume.restrict (Ioo 0 t)), ContinuousAt (fun r : ℝ ↦ K r τ) r₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ _
    have heq_near : (fun r : ℝ ↦ K r τ) =ᶠ[𝓝 r₀] fun r : ℝ ↦
        ((t - τ) ^ (-β) / Real.Gamma (1 - β)) *
          (r ^ (-1 / β) * stableSubDensity (2 * β) 1 (τ * r ^ (-1 / β))) := by
      filter_upwards [Ioi_mem_nhds hr₀_pos] with r hr
      dsimp only [K]
      rw [stableSubDensity_scale (by linarith) (by linarith) hr τ]
      have hexp : -(2 / (2 * β)) = -1 / β := by field_simp [hβ0.ne']
      rw [hexp]
    refine ContinuousAt.congr ?_ heq_near.symm
    refine ContinuousAt.mul continuousAt_const ?_
    refine (continuousAt_id.rpow_const (Or.inl hr₀_pos.ne')).mul ?_
    exact (continuous_stableSubDensity (2 * β) 1).continuousAt.comp
      (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hr₀_pos.ne')))
  have hc := MeasureTheory.continuousAt_of_dominated hF_meas h_bound hb_int hcont_at
  refine hc.congr (Eventually.of_forall fun r ↦ ?_)
  dsimp only
  rw [riemannLiouvilleIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  rw [smul_eq_mul, show (1 - β) - 1 = -β by ring]

/-- Pointwise Riemann–Liouville identity for `inverseStableDensity`: for all `0 < β < 1`,
`0 < r`, and `0 < t`,
`riemannLiouvilleIntegral (1 - β) 0 (stableSubDensity (2 * β) r) t = inverseStableDensity β r t`.
Proof: Fubini exchanges the Caputo derivative of `∫ r, exp(-n r) ℰ_β(r, τ)` with the Laplace
transform of `K r t = I_{(0,t]}^{1-β} (stableSubDensity (2 * β) r) t`, equating every integer
Laplace transform (`n : ℕ`) with that of `ℰ_β(·, t)`, whence `TauCeti` Laplace uniqueness and
continuity on `(0, ∞)` yield pointwise equality. -/
theorem riemannLiouvilleIntegral_stableSubDensity_eq_inverseStableDensity {β r t : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hr : 0 < r) (ht : 0 < t) :
    riemannLiouvilleIntegral (1 - β) 0 (stableSubDensity (2 * β) r) t =
      inverseStableDensity β r t := by
  let K : ℝ → ℝ := fun s ↦ riemannLiouvilleIntegral (1 - β) 0 (stableSubDensity (2 * β) s) t
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  have hK_nn : ∀ s : ℝ, 0 ≤ K s := fun s ↦
    riemannLiouvilleIntegral_nonneg h1β fun τ _ ↦ stableSubDensity_nonneg (2 * β) s τ
  have hK_cont : ContinuousOn K (Ioi 0) :=
    continuousOn_riemannLiouvilleIntegral_stableSubDensity hβ0 hβ1 ht
  have hK_int_and_mass :
      IntegrableOn K (Ioi 0) volume ∧ ∫ s in Ioi (0 : ℝ), K s = 1 := by
    have hprod := integrable_prod_rlKernel_mul_stableSubDensity hβ0 hβ1 ht
    let F_prod : ℝ → ℝ → ℝ := fun τ s ↦
      ((t - τ) ^ (-β) / Real.Gamma (1 - β)) * stableSubDensity (2 * β) s τ
    have hprod_u : Integrable (Function.uncurry F_prod)
        ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioi 0))) := hprod
    have hswap := MeasureTheory.integral_integral_swap hprod_u
    have hlhs :
        (∫ τ in Ioo (0 : ℝ) t, ∫ s in Ioi (0 : ℝ),
            ((t - τ) ^ (-β) / Real.Gamma (1 - β)) * stableSubDensity (2 * β) s τ) = 1 := by
      have heq : EqOn
          (fun τ : ℝ ↦ ∫ s in Ioi (0 : ℝ),
            ((t - τ) ^ (-β) / Real.Gamma (1 - β)) * stableSubDensity (2 * β) s τ)
          (fun τ : ℝ ↦ ((t - τ) ^ (-β) / Real.Gamma (1 - β)) * (τ ^ (β - 1) / Real.Gamma β))
          (Ioo 0 t) := fun τ hτ ↦ by
        dsimp only
        rw [integral_const_mul, setIntegral_stableSubDensity_time_oi hβ0 hβ1 hτ.1]
      rw [setIntegral_congr_fun measurableSet_Ioo heq]
      have hrl := riemannLiouvilleIntegral_sub_rpow (a := (0 : ℝ)) h1β (by linarith : -1 < β - 1) ht
      rw [riemannLiouvilleIntegral_def] at hrl
      simp only [sub_zero, show (1 - β) + (β - 1) = 0 by ring, show (β - 1) + 1 = β by ring,
        zero_add, Real.rpow_zero, Real.Gamma_one, div_one, mul_one,
        show (1 - β) - 1 = -β by ring] at hrl
      have hrew :
          (∫ τ in Ioo (0 : ℝ) t,
              ((t - τ) ^ (-β) / Real.Gamma (1 - β)) * (τ ^ (β - 1) / Real.Gamma β)) =
            (Real.Gamma β)⁻¹ *
              ∫ τ in Ioo (0 : ℝ) t, ((t - τ) ^ (-β) / Real.Gamma (1 - β)) • τ ^ (β - 1) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
        rw [smul_eq_mul]; ring
      rw [hrew, hrl, inv_mul_cancel₀ hGβ.ne']
    have hrhs_ae : Integrable (fun s : ℝ ↦
        ∫ τ in Ioo (0 : ℝ) t,
          ((t - τ) ^ (-β) / Real.Gamma (1 - β)) * stableSubDensity (2 * β) s τ)
        (volume.restrict (Ioi 0)) := hprod_u.integral_prod_right
    have hcongr_K : EqOn (fun s : ℝ ↦
        ∫ τ in Ioo (0 : ℝ) t,
          ((t - τ) ^ (-β) / Real.Gamma (1 - β)) * stableSubDensity (2 * β) s τ) K (Ioi 0) := by
      intro s _
      dsimp only [K]
      rw [riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
      rw [smul_eq_mul, show (1 - β) - 1 = -β by ring]
    have hK_int := IntegrableOn.congr_fun hrhs_ae (fun s hs ↦ hcongr_K hs) measurableSet_Ioi
    have hK_val : ∫ s in Ioi (0 : ℝ), K s = 1 := by
      rw [← setIntegral_congr_fun measurableSet_Ioi hcongr_K]
      change ∫ s in Ioi (0 : ℝ), ∫ τ in Ioo (0 : ℝ) t, F_prod τ s = 1
      rw [← hswap]
      exact hlhs
    exact ⟨hK_int, hK_val⟩
  have hK_meas : AEStronglyMeasurable K (volume.restrict (Ioi 0)) := hK_int_and_mass.1.1
  let μ₁_base : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun s ↦ ENNReal.ofReal (K s)
  let μ₂_base : Measure ℝ :=
    (volume.restrict (Ioi 0)).withDensity fun s ↦ ENNReal.ofReal (inverseStableDensity β s t)
  have hμ₁_univ : μ₁_base univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have h1 := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hK_nn) hK_meas
    rw [hK_int_and_mass.2] at h1
    have hfin : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (K s)) ≠ ⊤ := by
      by_contra htop
      rw [htop, ENNReal.toReal_top] at h1
      norm_num at h1
    exact (ENNReal.toReal_eq_toReal_iff' hfin ENNReal.one_ne_top).mp
      (h1.symm.trans ENNReal.toReal_one.symm)
  have hμ₂_univ : μ₂_base univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have h1 := integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun s ↦ inverseStableDensity_nonneg hβ0 s t)
      (measurable_inverseStableDensity β t).aestronglyMeasurable (μ := volume.restrict (Ioi 0))
    rw [setIntegral_inverseStableDensity_Ioi hβ0 hβ1 ht] at h1
    have hfin : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (inverseStableDensity β s t)) ≠ ⊤ := by
      by_contra htop
      rw [htop, ENNReal.toReal_top] at h1
      norm_num at h1
    exact (ENNReal.toReal_eq_toReal_iff' hfin ENNReal.one_ne_top).mp
      (h1.symm.trans ENNReal.toReal_one.symm)
  have : IsFiniteMeasure μ₁_base := ⟨by rw [hμ₁_univ]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure μ₂_base := ⟨by rw [hμ₂_univ]; exact ENNReal.one_lt_top⟩
  let μ₁ : Measure ℝ≥0 := μ₁_base.map Real.toNNReal
  let μ₂ : Measure ℝ≥0 := μ₂_base.map Real.toNNReal
  have hlap : ∀ n : ℕ, TauCeti.laplaceTransform μ₁ n = TauCeti.laplaceTransform μ₂ n := by
    intro n
    rw [TauCeti.laplaceTransform_apply, TauCeti.laplaceTransform_apply]
    have hlhs_int :
        (∫ x : ℝ≥0, Real.exp (-((n : ℝ) * (x : ℝ))) ∂μ₁) =
          ∫ s in Ioi (0 : ℝ), Real.exp (-((n : ℝ) * s)) * K s := by
      have hc : Continuous (fun x : ℝ≥0 ↦ Real.exp (-((n : ℝ) * (x : ℝ)))) := by fun_prop
      rw [integral_map continuous_real_toNNReal.aemeasurable hc.aestronglyMeasurable,
        TauCeti.Probability.integral_withDensity_ofReal hK_meas.aemeasurable (ae_of_all _ hK_nn)]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [Real.coe_toNNReal s (mem_Ioi.mp hs).le, smul_eq_mul, mul_comm]
    have hrhs_int :
        (∫ x : ℝ≥0, Real.exp (-((n : ℝ) * (x : ℝ))) ∂μ₂) =
          ∫ s in Ioi (0 : ℝ), Real.exp (-((n : ℝ) * s)) * inverseStableDensity β s t := by
      have hc : Continuous (fun x : ℝ≥0 ↦ Real.exp (-((n : ℝ) * (x : ℝ)))) := by fun_prop
      rw [integral_map continuous_real_toNNReal.aemeasurable hc.aestronglyMeasurable,
        TauCeti.Probability.integral_withDensity_ofReal
          (measurable_inverseStableDensity β t).aemeasurable
          (ae_of_all _ fun s ↦ inverseStableDensity_nonneg hβ0 s t)]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [Real.coe_toNNReal s (mem_Ioi.mp hs).le, smul_eq_mul, mul_comm]
    rw [hlhs_int, hrhs_int]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [CharP.cast_eq_zero, zero_mul, neg_zero, Real.exp_zero, one_mul]
      rw [hK_int_and_mass.2, setIntegral_inverseStableDensity_Ioi hβ0 hβ1 ht]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      let φ : ℝ → ℝ := fun s ↦ Real.exp (-((n : ℝ) * s))
      have hφ : ContDiff ℝ 1 φ := by
        dsimp [φ]
        exact (contDiff_const.mul contDiff_id).neg.exp
      have hφ_deriv : ∀ s : ℝ, deriv φ s = -(n : ℝ) * Real.exp (-((n : ℝ) * s)) := by
        intro s
        have hd : HasDerivAt φ (-(n : ℝ) * Real.exp (-((n : ℝ) * s))) s := by
          have h1 : HasDerivAt (fun w : ℝ ↦ -((n : ℝ) * w)) (-(n : ℝ)) s :=
            ((hasDerivAt_id' s).const_mul (n : ℝ)).neg.congr_deriv (by ring)
          simpa [φ, mul_comm] using h1.exp
        exact hd.deriv
      have hM : ∀ s ∈ Ioi (0 : ℝ), |deriv φ s| ≤ (n : ℝ) := by
        intro s hs
        rw [hφ_deriv s, abs_mul, abs_neg, abs_of_nonneg hn_pos.le,
          abs_of_pos (Real.exp_pos _)]
        refine mul_le_of_le_one_right hn_pos.le (Real.exp_le_one_iff.mpr ?_)
        nlinarith [hn_pos.le, (mem_Ioi.mp hs).le]
      have hcap1 := caputoDeriv_integral_mul_inverseStableDensity hβ0 hβ1 ht hφ hM
      have hcap2 := weak_caputo_pde_inverseStableDensity_laplace hβ0 hβ1 ht hn_pos.le
      have heq_int :
          -(n : ℝ) * ∫ s in Ioi (0 : ℝ), Real.exp (-((n : ℝ) * s)) * K s =
            -(n : ℝ) *
              ∫ s in Ioi (0 : ℝ), Real.exp (-((n : ℝ) * s)) * inverseStableDensity β s t := by
        have hl :
            (∫ s in Ioi (0 : ℝ), deriv φ s * K s) =
              -(n : ℝ) * ∫ s in Ioi (0 : ℝ), Real.exp (-((n : ℝ) * s)) * K s := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
          rw [hφ_deriv s]; ring
        have hr2 :
            (∫ s in Ioi (0 : ℝ), (-(n : ℝ) * Real.exp (-((n : ℝ) * s))) *
                inverseStableDensity β s t) =
              -(n : ℝ) *
                ∫ s in Ioi (0 : ℝ), Real.exp (-((n : ℝ) * s)) * inverseStableDensity β s t := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
          ring
        linarith
      exact mul_left_cancel₀ (neg_ne_zero.mpr hn_pos.ne') heq_int
  have hμ_eq : μ₁ = μ₂ := TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq hlap
  have hI : ∀ a b : ℝ, 0 < a → a < b →
      ∫ s in Ioo a b, K s = ∫ s in Ioo a b, inverseStableDensity β s t := by
    intro a b ha hab
    let a₀ : ℝ≥0 := ⟨a, ha.le⟩
    let b₀ : ℝ≥0 := ⟨b, (ha.trans hab).le⟩
    let S : Set ℝ≥0 := Ioo a₀ b₀
    have hS_meas : MeasurableSet S := measurableSet_Ioo
    have hpre : Real.toNNReal ⁻¹' S ∩ Ioi 0 = Ioo a b := by
      ext s
      simp only [S, mem_inter_iff, mem_preimage, mem_Ioo]
      constructor
      · rintro ⟨⟨h1, h2⟩, hs⟩
        have h1' : (a₀ : ℝ) < (s.toNNReal : ℝ) := NNReal.coe_lt_coe.mpr h1
        have h2' : (s.toNNReal : ℝ) < (b₀ : ℝ) := NNReal.coe_lt_coe.mpr h2
        rw [Real.coe_toNNReal s (mem_Ioi.mp hs).le] at h1' h2'
        exact ⟨h1', h2'⟩
      · rintro ⟨h1, h2⟩
        have hs : 0 < s := ha.trans h1
        have h1' : (a₀ : ℝ) < (s.toNNReal : ℝ) := by rw [Real.coe_toNNReal s hs.le]; exact h1
        have h2' : (s.toNNReal : ℝ) < (b₀ : ℝ) := by rw [Real.coe_toNNReal s hs.le]; exact h2
        exact ⟨⟨NNReal.coe_lt_coe.mp h1', NNReal.coe_lt_coe.mp h2'⟩, hs⟩
    have hsub_ab : Ioo a b ⊆ Ioi (0 : ℝ) := fun s hs ↦ ha.trans hs.1
    have hμ₁_S : μ₁ S = ENNReal.ofReal (∫ s in Ioo a b, K s) := by
      rw [Measure.map_apply continuous_real_toNNReal.measurable hS_meas,
        withDensity_apply _ (continuous_real_toNNReal.measurable hS_meas),
        Measure.restrict_restrict (continuous_real_toNNReal.measurable hS_meas), hpre]
      exact (ofReal_integral_eq_lintegral_ofReal
        (hK_int_and_mass.1.mono_set hsub_ab) (ae_of_all _ hK_nn)).symm
    have hμ₂_S : μ₂ S = ENNReal.ofReal (∫ s in Ioo a b, inverseStableDensity β s t) := by
      rw [Measure.map_apply continuous_real_toNNReal.measurable hS_meas,
        withDensity_apply _ (continuous_real_toNNReal.measurable hS_meas),
        Measure.restrict_restrict (continuous_real_toNNReal.measurable hS_meas), hpre]
      exact (ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_inverseStableDensity hβ0 hβ1 ht).mono_set hsub_ab)
        (ae_of_all _ fun s ↦ inverseStableDensity_nonneg hβ0 s t)).symm
    have hofReal : ENNReal.ofReal (∫ s in Ioo a b, K s) =
        ENNReal.ofReal (∫ s in Ioo a b, inverseStableDensity β s t) := by
      rw [← hμ₁_S, ← hμ₂_S, hμ_eq]
    exact (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg measurableSet_Ioo fun s _ ↦ hK_nn s)
      (setIntegral_nonneg measurableSet_Ioo fun s _ ↦
        inverseStableDensity_nonneg hβ0 s t)).mp hofReal
  have hcont_ℰ : ContinuousOn (fun s : ℝ ↦ inverseStableDensity β s t) (Ioi 0) :=
    (inverseStableDensity_contDiffOn_Ioi ht).continuousOn
  exact eqOn_Ioi_of_continuousOn_of_forall_setIntegral_Ioo_eq hK_cont hcont_ℰ hI hr

/-- Exact boundary trace of `inverseStableDensity β · t` at `0⁺`:
for `0 < β < 1` and `t > 0`, `inverseStableDensity β r t → t ^ (-β) / Real.Gamma (1 - β)` as
`r → 0⁺`. (In particular, `inverseStableDensity β · t` has positive right-hand limit at `0`,
which explains why `1 / E_t` is not integrable.) -/
theorem tendsto_inverseStableDensity_nhdsWithin_zero {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) :
    Tendsto (fun r : ℝ ↦ inverseStableDensity β r t) (𝓝[>] (0 : ℝ))
      (𝓝 (t ^ (-β) / Real.Gamma (1 - β))) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hG1β : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos h1β
  obtain ⟨C, hC0, hC⟩ := stableSubDensity_one_decay hβ0 hβ1
  obtain ⟨M₁, _, hM₁⟩ := stableSubDensity_one_bounded hβ0 hβ1
  have hpow_int_all : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (-β)) (Ioo 0 t) volume :=
    integrableOn_sub_rpow_Ioo hβ1 ht
  have h_eq : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      inverseStableDensity β r t - t ^ (-β) / Real.Gamma (1 - β) =
        (1 / Real.Gamma (1 - β)) *
            (∫ τ in Ioo (0 : ℝ) t, ((t - τ) ^ (-β) - t ^ (-β)) * stableSubDensity (2 * β) r τ) -
          (t ^ (-β) / Real.Gamma (1 - β)) *
            (∫ τ in Ici t, stableSubDensity (2 * β) r τ) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr_pos : 0 < r := mem_Ioi.mp hr
    rw [← riemannLiouvilleIntegral_stableSubDensity_eq_inverseStableDensity hβ0 hβ1 hr_pos ht,
      riemannLiouvilleIntegral_def]
    have htot_sd : ∫ τ in Ioi (0 : ℝ), stableSubDensity (2 * β) r τ = 1 :=
      setIntegral_stableSubDensity_Ioi (by linarith) (by linarith) hr_pos
    have hint_sd : IntegrableOn (fun τ : ℝ ↦ stableSubDensity (2 * β) r τ) (Ioi 0) volume :=
      integrableOn_stableSubDensity (2 * β) r
    have hint_oo : IntegrableOn (fun τ : ℝ ↦ stableSubDensity (2 * β) r τ) (Ioo 0 t) volume :=
      hint_sd.mono_set Ioo_subset_Ioi_self
    have hint_ci : IntegrableOn (fun τ : ℝ ↦ stableSubDensity (2 * β) r τ) (Ici t) volume :=
      hint_sd.mono_set (Ici_subset_Ioi.mpr ht)
    have hsplit_sd : (∫ τ in Ioo (0 : ℝ) t, stableSubDensity (2 * β) r τ) +
        (∫ τ in Ici t, stableSubDensity (2 * β) r τ) = 1 := by
      have hdisj : Disjoint (Ioo (0 : ℝ) t) (Ici t) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2
      have hunion : Ioo (0 : ℝ) t ∪ Ici t = Ioi (0 : ℝ) := Set.Ioo_union_Ici_eq_Ioi ht
      rw [← setIntegral_union hdisj measurableSet_Ici hint_oo hint_ci, hunion, htot_sd]
    have hsd_bd : ∀ τ : ℝ, stableSubDensity (2 * β) r τ ≤ r ^ (-1 / β) * M₁ := fun τ ↦ by
      rw [stableSubDensity_scale (by linarith) (by linarith) hr_pos τ]
      have hexp : -(2 / (2 * β)) = -1 / β := by field_simp [hβ0.ne']
      rw [hexp]
      exact mul_le_mul_of_nonneg_left (hM₁ _) (Real.rpow_nonneg hr_pos.le _)
    have hint_rl : IntegrableOn
        (fun τ : ℝ ↦ (t - τ) ^ (-β) * stableSubDensity (2 * β) r τ) (Ioo 0 t) volume := by
      refine (hpow_int_all.const_mul (r ^ (-1 / β) * M₁)).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
        refine ContinuousOn.mul ?_ (continuous_stableSubDensity (2 * β) r).continuousOn
        exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun τ hτ ↦
          Or.inl (sub_pos.mpr hτ.2).ne'
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _)
          (stableSubDensity_nonneg (2 * β) r τ)), mul_comm (r ^ (-1 / β) * M₁)]
        exact mul_le_mul_of_nonneg_left (hsd_bd τ) (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _)
    have hK_rew : (∫ τ in Ioo (0 : ℝ) t,
          ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • stableSubDensity (2 * β) r τ) =
        (1 / Real.Gamma (1 - β)) *
          ∫ τ in Ioo (0 : ℝ) t, (t - τ) ^ (-β) * stableSubDensity (2 * β) r τ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
      rw [smul_eq_mul, show (1 - β) - 1 = -β by ring]
      ring
    have hdiff_rew : (∫ τ in Ioo (0 : ℝ) t,
          ((t - τ) ^ (-β) - t ^ (-β)) * stableSubDensity (2 * β) r τ) =
        (∫ τ in Ioo (0 : ℝ) t, (t - τ) ^ (-β) * stableSubDensity (2 * β) r τ) -
          t ^ (-β) * ∫ τ in Ioo (0 : ℝ) t, stableSubDensity (2 * β) r τ := by
      have heq_fn : (fun τ : ℝ ↦ ((t - τ) ^ (-β) - t ^ (-β)) * stableSubDensity (2 * β) r τ) =
          fun τ : ℝ ↦ (t - τ) ^ (-β) * stableSubDensity (2 * β) r τ -
            t ^ (-β) * stableSubDensity (2 * β) r τ := by
        ext τ; ring
      rw [heq_fn, integral_sub hint_rl (hint_oo.const_mul _), integral_const_mul]
    have h1 : (∫ τ in Ioo (0 : ℝ) t, stableSubDensity (2 * β) r τ) =
        1 - ∫ τ in Ici t, stableSubDensity (2 * β) r τ := by linarith
    have hdiff_solve : (∫ τ in Ioo (0 : ℝ) t, (t - τ) ^ (-β) * stableSubDensity (2 * β) r τ) =
        (∫ τ in Ioo (0 : ℝ) t, ((t - τ) ^ (-β) - t ^ (-β)) * stableSubDensity (2 * β) r τ) +
          t ^ (-β) * (1 - ∫ τ in Ici t, stableSubDensity (2 * β) r τ) := by
      rw [hdiff_rew, h1]
      ring
    rw [hK_rew, hdiff_solve]
    ring
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hcont_t : ContinuousAt (fun τ : ℝ ↦ (t - τ) ^ (-β)) 0 := by
    refine ContinuousAt.rpow_const (continuousAt_const.sub continuousAt_id) ?_
    exact Or.inl (by simpa using ht.ne')
  have hbound_0 : ∀ᶠ τ : ℝ in 𝓝 0, |(t - τ) ^ (-β) - t ^ (-β)| < ε * Real.Gamma (1 - β) / 4 := by
    have hlim : Tendsto (fun τ : ℝ ↦ |(t - τ) ^ (-β) - t ^ (-β)|) (𝓝 0) (𝓝 0) := by
      simpa [sub_self] using ((hcont_t.sub (continuousAt_const (y := t ^ (-β)))).norm).tendsto
    exact hlim.eventually (gt_mem_nhds (by positivity))
  rw [Metric.eventually_nhds_iff] at hbound_0
  obtain ⟨δ₀, hδ₀, hδ_mem⟩ := hbound_0
  let δ : ℝ := min (δ₀ / 2) (t / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hδ₀) (half_pos ht)
  have hδt : δ < t := (min_le_right _ _).trans_lt (half_lt_self ht)
  have hδ_lt : ∀ τ ∈ Ioo (0 : ℝ) δ, |(t - τ) ^ (-β) - t ^ (-β)| ≤ ε * Real.Gamma (1 - β) / 4 := by
    intro τ hτ
    refine (hδ_mem ?_).le
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]
    exact hτ.2.trans_le ((min_le_left _ _).trans (half_lt_self hδ₀).le)
  have hpow_int_co : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (-β)) (Ico δ t) volume :=
    hpow_int_all.mono_set (Set.Ico_subset_Ioo_left hδ0)
  let M_mid : ℝ := (C * δ ^ (-1 - β) / Real.Gamma (1 - β)) *
    ∫ τ in Ico δ t, |(t - τ) ^ (-β) - t ^ (-β)|
  let M_tail : ℝ := (t ^ (-β) / Real.Gamma (1 - β)) * (C * t ^ (-β) / β)
  have hM_mid_nn : 0 ≤ M_mid := by
    refine mul_nonneg (div_nonneg (mul_nonneg hC0.le (Real.rpow_nonneg hδ0.le _)) hG1β.le) ?_
    exact setIntegral_nonneg measurableSet_Ico fun _ _ ↦ abs_nonneg _
  have hM_tail_nn : 0 ≤ M_tail :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg ht.le _) hG1β.le)
      (div_nonneg (mul_nonneg hC0.le (Real.rpow_nonneg ht.le _)) hβ0.le)
  let r_cut : ℝ := min (δ ^ β) (min (t ^ β) (ε / (4 * (M_mid + M_tail + 1))))
  have hr_cut_pos : 0 < r_cut :=
    lt_min (Real.rpow_pos_of_pos hδ0 _) (lt_min (Real.rpow_pos_of_pos ht _) (by positivity))
  filter_upwards [h_eq, Ioo_mem_nhdsGT hr_cut_pos] with r hr_eq hr_cut
  have hr0 : 0 < r := hr_cut.1
  have hr_le_δ : r ≤ δ ^ β := hr_cut.2.le.trans (min_le_left _ _)
  have hr_le_t : r ≤ t ^ β := hr_cut.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_le_eps : r ≤ ε / (4 * (M_mid + M_tail + 1)) :=
    hr_cut.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr_decay_pt : ∀ {a : ℝ}, 0 < a → r ≤ a ^ β → ∀ τ : ℝ, a ≤ τ →
      stableSubDensity (2 * β) r τ ≤ C * τ ^ (-1 - β) * r := by
    intro a ha hr_a τ hτ
    have hpow_ge1 : 1 ≤ τ * r ^ (-1 / β) := by
      have ha1 : 1 ≤ a * r ^ (-1 / β) := by
        have h1 := Real.rpow_le_rpow hr0.le hr_a (div_nonneg one_pos.le hβ0.le)
        rw [← Real.rpow_mul ha.le, mul_one_div_cancel hβ0.ne', Real.rpow_one] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hr0.le (-1 / β))
        have hmul : r ^ (1 / β) * r ^ (-1 / β) = 1 := by
          rw [← Real.rpow_add hr0, show (1 / β + -1 / β : ℝ) = 0 by ring, Real.rpow_zero]
        rwa [hmul] at h2
      exact ha1.trans (mul_le_mul_of_nonneg_right hτ (Real.rpow_nonneg hr0.le _))
    rw [stableSubDensity_scale (by linarith) (by linarith) hr0 τ]
    have hexp : -(2 / (2 * β)) = -1 / β := by field_simp [hβ0.ne']
    rw [hexp]
    have h1 := mul_le_mul_of_nonneg_left (hC _ hpow_ge1) (Real.rpow_nonneg hr0.le (-1 / β))
    have h2 : r ^ (-1 / β) * (C * (τ * r ^ (-1 / β)) ^ (-1 - β)) =
        C * τ ^ (-1 - β) * r := by
      rw [Real.mul_rpow (ha.trans_le hτ).le (Real.rpow_nonneg hr0.le _),
        ← Real.rpow_mul hr0.le]
      have hexp1 : (-1 / β) * (-1 - β) = 1 / β + 1 := by field_simp [hβ0.ne']; ring
      rw [hexp1]
      have hr_cancel : r ^ (-1 / β) * r ^ (1 / β + 1) = r := by
        rw [← Real.rpow_add hr0, show (-1 / β) + (1 / β + 1) = 1 by ring, Real.rpow_one]
      calc
        r ^ (-1 / β) * (C * (τ ^ (-1 - β) * r ^ (1 / β + 1))) =
            C * τ ^ (-1 - β) * (r ^ (-1 / β) * r ^ (1 / β + 1)) := by ring
        _ = C * τ ^ (-1 - β) * r := by rw [hr_cancel]
    exact h1.trans_eq h2
  have hr_decay : ∀ {a : ℝ}, 0 < a → r ≤ a ^ β → ∀ τ : ℝ, a ≤ τ →
      stableSubDensity (2 * β) r τ ≤ C * a ^ (-1 - β) * r := fun ha hr_a τ hτ ↦
    (hr_decay_pt ha hr_a τ hτ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hτ (by linarith)) hC0.le) hr0.le)
  have hint_ci : IntegrableOn (fun τ : ℝ ↦ stableSubDensity (2 * β) r τ) (Ici t) volume :=
    (integrableOn_stableSubDensity (2 * β) r).mono_set (Ici_subset_Ioi.mpr ht)
  have htail_bd : (t ^ (-β) / Real.Gamma (1 - β)) *
      |∫ τ in Ici t, stableSubDensity (2 * β) r τ| ≤ ε / 4 := by
    have hint_rpow_tail : IntegrableOn (fun τ : ℝ ↦ τ ^ (-1 - β)) (Ioi t) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith : -1 - β < -1) ht
    have hle_tail : ∫ τ in Ici t, stableSubDensity (2 * β) r τ ≤ (C * t ^ (-β) / β) * r := by
      have hset_eq : ∫ τ in Ici t, stableSubDensity (2 * β) r τ =
          ∫ τ in Ioi t, stableSubDensity (2 * β) r τ :=
        setIntegral_congr_set Ioi_ae_eq_Ici.symm
      rw [hset_eq]
      calc
        ∫ τ in Ioi t, stableSubDensity (2 * β) r τ ≤
            ∫ τ in Ioi t, (C * r) * τ ^ (-1 - β) := by
          refine setIntegral_mono_on (hint_ci.mono_set Ioi_subset_Ici_self)
            (hint_rpow_tail.const_mul _) measurableSet_Ioi fun τ hτ ↦ ?_
          exact (hr_decay_pt ht hr_le_t τ (mem_Ioi.mp hτ).le).trans_eq (by ring)
        _ = (C * t ^ (-β) / β) * r := by
          rw [integral_const_mul, _root_.integral_Ioi_rpow_of_lt (by linarith : -1 - β < -1) ht,
            show (-1 - β) + 1 = -β by ring]
          ring
    have hnn_int : 0 ≤ ∫ τ in Ici t, stableSubDensity (2 * β) r τ :=
      setIntegral_nonneg measurableSet_Ici fun τ _ ↦ stableSubDensity_nonneg (2 * β) r τ
    rw [abs_of_nonneg hnn_int]
    calc
      (t ^ (-β) / Real.Gamma (1 - β)) * ∫ τ in Ici t, stableSubDensity (2 * β) r τ ≤
          (t ^ (-β) / Real.Gamma (1 - β)) * ((C * t ^ (-β) / β) * r) :=
        mul_le_mul_of_nonneg_left hle_tail (div_nonneg (Real.rpow_nonneg ht.le _) hG1β.le)
      _ = M_tail * r := by dsimp [M_tail]; ring
      _ ≤ (M_mid + M_tail + 1) * r := mul_le_mul_of_nonneg_right (by linarith) hr0.le
      _ ≤ (M_mid + M_tail + 1) * (ε / (4 * (M_mid + M_tail + 1))) :=
        mul_le_mul_of_nonneg_left hr_le_eps (by linarith)
      _ = ε / 4 := by
        have hpos : M_mid + M_tail + 1 ≠ 0 := by linarith
        field_simp [hpos]
  have hint_diff : IntegrableOn
      (fun τ : ℝ ↦ ((t - τ) ^ (-β) - t ^ (-β)) * stableSubDensity (2 * β) r τ) (Ioo 0 t)
      volume := by
    have hsub2 : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (-β) - t ^ (-β)) (Ioo 0 t) volume :=
      hpow_int_all.sub (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    refine (hsub2.norm.const_mul |r ^ (-1 / β) * M₁|).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      refine ContinuousOn.mul ?_ (continuous_stableSubDensity (2 * β) r).continuousOn
      refine (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun τ hτ ↦
        Or.inl (sub_pos.mpr (mem_Ioo.mp hτ).2).ne').sub continuousOn_const
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ _
      have hsd : 0 ≤ stableSubDensity (2 * β) r τ := stableSubDensity_nonneg (2 * β) r τ
      have hsd_bd : stableSubDensity (2 * β) r τ ≤ r ^ (-1 / β) * M₁ := by
        rw [stableSubDensity_scale (by linarith) (by linarith) hr0 τ]
        have hexp : -(2 / (2 * β)) = -1 / β := by field_simp [hβ0.ne']
        rw [hexp]
        exact mul_le_mul_of_nonneg_left (hM₁ _) (Real.rpow_nonneg hr0.le _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsd, mul_comm |r ^ (-1 / β) * M₁|]
      exact mul_le_mul_of_nonneg_left (hsd_bd.trans (le_abs_self _)) (abs_nonneg _)
  have hint_diff_1 : IntegrableOn
      (fun τ : ℝ ↦ ((t - τ) ^ (-β) - t ^ (-β)) * stableSubDensity (2 * β) r τ) (Ioo 0 δ)
      volume := hint_diff.mono_set (Ioo_subset_Ioo_right hδt.le)
  have hint_diff_2 : IntegrableOn
      (fun τ : ℝ ↦ ((t - τ) ^ (-β) - t ^ (-β)) * stableSubDensity (2 * β) r τ) (Ico δ t)
      volume := hint_diff.mono_set fun τ hτ ↦ ⟨lt_of_lt_of_le hδ0 hτ.1, hτ.2⟩
  have hsplit_main :
      ∫ τ in Ioo (0 : ℝ) t, ((t - τ) ^ (-β) - t ^ (-β)) * stableSubDensity (2 * β) r τ =
        (∫ τ in Ioo (0 : ℝ) δ, ((t - τ) ^ (-β) - t ^ (-β)) * stableSubDensity (2 * β) r τ) +
          (∫ τ in Ico δ t, ((t - τ) ^ (-β) - t ^ (-β)) * stableSubDensity (2 * β) r τ) := by
    have hdisj : Disjoint (Ioo (0 : ℝ) δ) (Ico δ t) := by
      rw [Set.disjoint_left]; intro τ h1 h2; linarith [h1.2, h2.1]
    have hunion : Ioo (0 : ℝ) δ ∪ Ico δ t = Ioo (0 : ℝ) t := by
      ext τ
      simp only [mem_union, mem_Ioo, mem_Ico]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans hδt⟩
        · exact ⟨lt_of_lt_of_le hδ0 h1, h2⟩
      · rintro ⟨h1, h2⟩
        rcases lt_or_ge τ δ with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h, h2⟩
    rw [← setIntegral_union hdisj measurableSet_Ico hint_diff_1 hint_diff_2, hunion]
  have hbd_1 : (1 / Real.Gamma (1 - β)) *
      |∫ τ in Ioo (0 : ℝ) δ, ((t - τ) ^ (-β) - t ^ (-β)) * stableSubDensity (2 * β) r τ| ≤
      ε / 4 := by
    have htot1 : ∫ τ in Ioo (0 : ℝ) δ, stableSubDensity (2 * β) r τ ≤ 1 := by
      have htot_sd : ∫ τ in Ioi (0 : ℝ), stableSubDensity (2 * β) r τ = 1 :=
        setIntegral_stableSubDensity_Ioi (by linarith) (by linarith) hr0
      rw [← htot_sd]
      exact setIntegral_mono_set (integrableOn_stableSubDensity (2 * β) r)
        (ae_of_all _ fun τ ↦ stableSubDensity_nonneg (2 * β) r τ)
        (Ioo_subset_Ioi_self.eventuallySubset)
    calc
      (1 / Real.Gamma (1 - β)) *
          |∫ τ in Ioo (0 : ℝ) δ, ((t - τ) ^ (-β) - t ^ (-β)) * stableSubDensity (2 * β) r τ| ≤
          (1 / Real.Gamma (1 - β)) *
            ∫ τ in Ioo (0 : ℝ) δ,
              ‖((t - τ) ^ (-β) - t ^ (-β)) * stableSubDensity (2 * β) r τ‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ (1 / Real.Gamma (1 - β)) *
            ∫ τ in Ioo (0 : ℝ) δ, (ε * Real.Gamma (1 - β) / 4) * stableSubDensity (2 * β) r τ := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hint_diff_1.norm
          (((integrableOn_stableSubDensity (2 * β) r).mono_set Ioo_subset_Ioi_self).const_mul _)
          measurableSet_Ioo fun τ hτ ↦ ?_) (by positivity)
        have hsd : 0 ≤ stableSubDensity (2 * β) r τ := stableSubDensity_nonneg (2 * β) r τ
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsd]
        exact mul_le_mul_of_nonneg_right (hδ_lt τ hτ) hsd
      _ = (ε / 4) * ∫ τ in Ioo (0 : ℝ) δ, stableSubDensity (2 * β) r τ := by
        rw [integral_const_mul]; field_simp [hG1β.ne']
      _ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left htot1 (by positivity)
      _ = ε / 4 := mul_one _
  have hbd_2 : (1 / Real.Gamma (1 - β)) *
      |∫ τ in Ico δ t, ((t - τ) ^ (-β) - t ^ (-β)) * stableSubDensity (2 * β) r τ| ≤
      ε / 4 := by
    calc
      (1 / Real.Gamma (1 - β)) *
          |∫ τ in Ico δ t, ((t - τ) ^ (-β) - t ^ (-β)) * stableSubDensity (2 * β) r τ| ≤
          (1 / Real.Gamma (1 - β)) *
            ∫ τ in Ico δ t,
              ‖((t - τ) ^ (-β) - t ^ (-β)) * stableSubDensity (2 * β) r τ‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ (1 / Real.Gamma (1 - β)) *
            ∫ τ in Ico δ t, (C * δ ^ (-1 - β) * r) * |(t - τ) ^ (-β) - t ^ (-β)| := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hint_diff_2.norm
          ((hpow_int_co.sub (integrableOn_const (hs := measure_Ico_lt_top.ne))).norm.const_mul _)
          measurableSet_Ico fun τ hτ ↦ ?_) (by positivity)
        have hsd : 0 ≤ stableSubDensity (2 * β) r τ := stableSubDensity_nonneg (2 * β) r τ
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsd, mul_comm (C * δ ^ (-1 - β) * r)]
        exact mul_le_mul_of_nonneg_left (hr_decay hδ0 hr_le_δ τ hτ.1) (abs_nonneg _)
      _ = M_mid * r := by
        rw [integral_const_mul]
        dsimp [M_mid]; ring
      _ ≤ (M_mid + M_tail + 1) * r := mul_le_mul_of_nonneg_right (by linarith) hr0.le
      _ ≤ (M_mid + M_tail + 1) * (ε / (4 * (M_mid + M_tail + 1))) :=
        mul_le_mul_of_nonneg_left hr_le_eps (by linarith)
      _ = ε / 4 := by
        have hpos : M_mid + M_tail + 1 ≠ 0 := by linarith
        field_simp [hpos]
  rw [Real.dist_eq, hr_eq]
  calc
    |(1 / Real.Gamma (1 - β)) *
          (∫ τ in Ioo (0 : ℝ) t, ((t - τ) ^ (-β) - t ^ (-β)) * stableSubDensity (2 * β) r τ) -
        (t ^ (-β) / Real.Gamma (1 - β)) * (∫ τ in Ici t, stableSubDensity (2 * β) r τ)| ≤
        |(1 / Real.Gamma (1 - β)) *
            ∫ τ in Ioo (0 : ℝ) t, ((t - τ) ^ (-β) - t ^ (-β)) * stableSubDensity (2 * β) r τ| +
          |(t ^ (-β) / Real.Gamma (1 - β)) * ∫ τ in Ici t, stableSubDensity (2 * β) r τ| :=
      abs_sub _ _
    _ = (1 / Real.Gamma (1 - β)) *
          |∫ τ in Ioo (0 : ℝ) t, ((t - τ) ^ (-β) - t ^ (-β)) * stableSubDensity (2 * β) r τ| +
        (t ^ (-β) / Real.Gamma (1 - β)) * |∫ τ in Ici t, stableSubDensity (2 * β) r τ| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / Real.Gamma (1 - β)),
        abs_of_nonneg (div_nonneg (Real.rpow_nonneg ht.le _) hG1β.le)]
    _ ≤ (1 / Real.Gamma (1 - β)) *
          (|∫ τ in Ioo (0 : ℝ) δ, ((t - τ) ^ (-β) - t ^ (-β)) * stableSubDensity (2 * β) r τ| +
            |∫ τ in Ico δ t, ((t - τ) ^ (-β) - t ^ (-β)) * stableSubDensity (2 * β) r τ|) +
          (t ^ (-β) / Real.Gamma (1 - β)) * |∫ τ in Ici t, stableSubDensity (2 * β) r τ| := by
      gcongr
      rw [hsplit_main]
      exact abs_add_le _ _
    _ = (1 / Real.Gamma (1 - β)) *
            |∫ τ in Ioo (0 : ℝ) δ, ((t - τ) ^ (-β) - t ^ (-β)) * stableSubDensity (2 * β) r τ| +
          (1 / Real.Gamma (1 - β)) *
            |∫ τ in Ico δ t, ((t - τ) ^ (-β) - t ^ (-β)) * stableSubDensity (2 * β) r τ| +
          (t ^ (-β) / Real.Gamma (1 - β)) * |∫ τ in Ici t, stableSubDensity (2 * β) r τ| := by
      ring
    _ ≤ ε / 4 + ε / 4 + ε / 4 := by gcongr
    _ < ε := by linarith

end KernelAndBoundaryTrace

/-! ### Part 4: Full distributional weak Caputo PDE (`Proposition 2.2`) -/

section WeakFractionalPDE

private theorem exists_compactSupport_deriv_bound {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ_supp : HasCompactSupport φ) :
    (∃ R > 0, ∀ r : ℝ, R ≤ r → φ r = 0 ∧ deriv φ r = 0) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Ioi (0 : ℝ), |deriv φ r| ≤ M) := by
  obtain ⟨R, hR0, hR⟩ := hφ_supp.exists_pos_le_norm_notMem_tsupport
  have hvan_norm : ∀ r : ℝ, R ≤ |r| → φ r = 0 ∧ deriv φ r = 0 := by
    intro r hr
    have hnot : r ∉ tsupport φ := hR r (by simpa [Real.norm_eq_abs] using hr)
    have hφ0 : φ r = 0 := image_eq_zero_of_notMem_tsupport hnot
    have hev : φ =ᶠ[𝓝 r] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with s hs
      exact image_eq_zero_of_notMem_tsupport hs
    exact ⟨hφ0, (hev.deriv_eq).trans (by simp)⟩
  have hvan : ∀ r : ℝ, R ≤ r → φ r = 0 ∧ deriv φ r = 0 := fun r hr ↦
    hvan_norm r (hr.trans (le_abs_self r))
  have hcont_abs : ContinuousOn (fun r : ℝ ↦ |deriv φ r|) (Icc (-R) R) :=
    (hφ.continuous_deriv le_rfl).abs.continuousOn
  have hne_icc : (Icc (-R) R).Nonempty := ⟨0, ⟨by linarith, by linarith⟩⟩
  obtain ⟨r₀, hr₀_mem, hr₀_max⟩ := isCompact_Icc.exists_isMaxOn hne_icc hcont_abs
  let M : ℝ := |deriv φ r₀|
  refine ⟨⟨R, hR0, hvan⟩, ⟨M, abs_nonneg _, fun r _ ↦ ?_⟩⟩
  by_cases hmem : r ∈ Icc (-R) R
  · exact hr₀_max hmem
  · have hr_ge : R ≤ |r| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hmem
      rcases hmem with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact h.le
    rw [(hvan_norm r hr_ge).2, abs_zero]
    exact abs_nonneg _

/-- **Proposition 2.2** (`\label{Prop2.2}`, full weak Caputo PDE against `C_c^1(ℝ)`):
for any `0 < β < 1`, `t > 0`, and `φ : ℝ → ℝ` of class `C^1` with compact support,
`caputoDeriv β 0 (fun τ ↦ ∫ r in Ioi 0, φ r * inverseStableDensity β r τ) t =
  ∫ r in Ioi 0, deriv φ r * inverseStableDensity β r t`. -/
theorem weak_caputo_pde_inverseStableDensity {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    caputoDeriv β 0 (fun τ : ℝ ↦ ∫ r in Ioi (0 : ℝ), φ r * inverseStableDensity β r τ) t =
      ∫ r in Ioi (0 : ℝ), deriv φ r * inverseStableDensity β r t := by
  obtain ⟨_, M, _, hM⟩ := exists_compactSupport_deriv_bound hφ hφ_supp
  rw [caputoDeriv_integral_mul_inverseStableDensity hβ0 hβ1 ht hφ hM]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [riemannLiouvilleIntegral_stableSubDensity_eq_inverseStableDensity hβ0 hβ1 (mem_Ioi.mp hr) ht]

/-- **Proposition 2.2** (`\label{Prop2.2}`, full `TestFunction` distribution form on `ℝ`):
for any `n : ℕ∞` with `1 ≤ n`, any test function `φ : 𝓓^{n}(⊤, ℝ)`, `0 < β < 1`, and `t > 0`,
`caputoDeriv β 0 (fun τ ↦ ∫ r in Ioi 0, φ r * inverseStableDensity β r τ) t =
  ∫ r in Ioi 0, deriv φ r * inverseStableDensity β r t`. -/
theorem weak_caputo_pde_inverseStableDensity_testFunction {n : ℕ∞} (hn : 1 ≤ n) {β t : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) (φ : 𝓓^{n}(⊤, ℝ)) :
    caputoDeriv β 0 (fun τ : ℝ ↦ ∫ r in Ioi (0 : ℝ), φ r * inverseStableDensity β r τ) t =
      ∫ r in Ioi (0 : ℝ), deriv φ r * inverseStableDensity β r t :=
  weak_caputo_pde_inverseStableDensity hβ0 hβ1 ht (φ.contDiff.of_le (by exact_mod_cast hn))
    φ.hasCompactSupport

/-- **Proposition 2.2** (`\label{Prop2.2}`, explicit `-∂_r ℰ_β - (t^{-β} / Γ(1 - β)) δ_0`
principal-value integration-by-parts decomposition): for every `0 < β < 1`, `t > 0`, and
`φ : ℝ → ℝ` of class `C^1` with compact support,
`(∫ r in Ioi ε, φ r * (-deriv (fun s ↦ inverseStableDensity β s t) r)) -
    (t ^ (-β) / Real.Gamma (1 - β)) * φ 0`
converges as `ε → 0⁺` to
`caputoDeriv β 0 (fun τ ↦ ∫ r in Ioi 0, φ r * inverseStableDensity β r τ) t`. -/
theorem weak_caputo_pde_inverseStableDensity_tendsto_ibp {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ ↦
        (∫ r in Ioi ε, φ r * (-deriv (fun s : ℝ ↦ inverseStableDensity β s t) r)) -
          (t ^ (-β) / Real.Gamma (1 - β)) * φ 0)
      (𝓝[>] (0 : ℝ))
      (𝓝 (caputoDeriv β 0
        (fun τ : ℝ ↦ ∫ r in Ioi (0 : ℝ), φ r * inverseStableDensity β r τ) t)) := by
  rw [weak_caputo_pde_inverseStableDensity hβ0 hβ1 ht hφ hφ_supp]
  obtain ⟨⟨R, hR0, hR⟩, M, _, hM⟩ := exists_compactSupport_deriv_bound hφ hφ_supp
  let v : ℝ → ℝ := fun r ↦ inverseStableDensity β r t
  have hv_smooth : ContDiffOn ℝ ∞ v (Ioi 0) :=
    inverseStableDensity_contDiffOn_Ioi ht
  have hv_deriv_cont : ContinuousOn (deriv v) (Ioi 0) := by
    have hc_within : ContinuousOn (derivWithin v (Ioi 0)) (Ioi 0) :=
      (hv_smooth.of_le (by simp)).continuousOn_derivWithin isOpen_Ioi.uniqueDiffOn le_rfl
    refine hc_within.congr fun r hr ↦ ?_
    exact (derivWithin_of_isOpen isOpen_Ioi hr).symm
  have hdecomp : ∀ ε ∈ Ioo (0 : ℝ) R,
      (∫ r in Ioi ε, φ r * (-deriv v r)) - (t ^ (-β) / Real.Gamma (1 - β)) * φ 0 =
        (∫ r in Ioi ε, deriv φ r * v r) +
          (φ ε * v ε - (t ^ (-β) / Real.Gamma (1 - β)) * φ 0) := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hεR : ε ≤ R := hε.2.le
    have hsub_icc : Icc ε R ⊆ Ioi 0 := fun r hr ↦ lt_of_lt_of_le hε0 hr.1
    have hu : ∀ r ∈ [[ε, R]], HasDerivAt φ (deriv φ r) r := fun r _ ↦
      ((hφ.differentiable one_ne_zero).differentiableAt).hasDerivAt
    have hv : ∀ r ∈ [[ε, R]], HasDerivAt v (deriv v r) r := by
      intro r hr
      rw [Set.uIcc_of_le hεR] at hr
      have hr_pos : r ∈ Ioi (0 : ℝ) := hsub_icc hr
      exact (((hv_smooth.of_le (by simp)).differentiableOn one_ne_zero r hr_pos).differentiableAt
        (isOpen_Ioi.mem_nhds hr_pos)).hasDerivAt
    have hu'_int : IntervalIntegrable (deriv φ) volume ε R :=
      (hφ.continuous_deriv le_rfl).intervalIntegrable ε R
    have hv'_int : IntervalIntegrable (deriv v) volume ε R := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hεR]
      exact (hv_deriv_cont.mono hsub_icc).integrableOn_Icc
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have hR0_val : φ R = 0 := (hR R le_rfl).1
    have hv'_split : ∫ r in Ioi ε, φ r * (-deriv v r) = ∫ r in ε..R, φ r * (-deriv v r) := by
      have hint_ioc : IntegrableOn (fun r : ℝ ↦ φ r * (-deriv v r)) (Ioc ε R) volume := by
        have hcont_on : ContinuousOn (fun r : ℝ ↦ φ r * (-deriv v r)) (Icc ε R) :=
          hφ.continuous.continuousOn.mul (hv_deriv_cont.mono hsub_icc).neg
        exact hcont_on.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hint_ioi : IntegrableOn (fun r : ℝ ↦ φ r * (-deriv v r)) (Ioi R) volume := by
        refine IntegrableOn.congr_fun (integrableOn_zero (μ := volume) (s := Ioi R))
          (fun r hr ↦ ?_) measurableSet_Ioi
        simp [(hR r (mem_Ioi.mp hr).le).1]
      have hzero_ioi : ∫ r in Ioi R, φ r * (-deriv v r) = 0 := by
        rw [setIntegral_eq_zero_of_forall_eq_zero]
        intro r hr
        simp [(hR r (mem_Ioi.mp hr).le).1]
      rw [← Ioc_union_Ioi_eq_Ioi hεR,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_ioc hint_ioi, hzero_ioi,
        add_zero, intervalIntegral.integral_of_le hεR]
    have hφ'_split : ∫ r in Ioi ε, deriv φ r * v r = ∫ r in ε..R, deriv φ r * v r := by
      have hint_ioc : IntegrableOn (fun r : ℝ ↦ deriv φ r * v r) (Ioc ε R) volume := by
        have hcont_on : ContinuousOn (fun r : ℝ ↦ deriv φ r * v r) (Icc ε R) :=
          (hφ.continuous_deriv le_rfl).continuousOn.mul (hv_smooth.continuousOn.mono hsub_icc)
        exact hcont_on.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hint_ioi : IntegrableOn (fun r : ℝ ↦ deriv φ r * v r) (Ioi R) volume := by
        refine IntegrableOn.congr_fun (integrableOn_zero (μ := volume) (s := Ioi R))
          (fun r hr ↦ ?_) measurableSet_Ioi
        simp [(hR r (mem_Ioi.mp hr).le).2]
      have hzero_ioi : ∫ r in Ioi R, deriv φ r * v r = 0 := by
        rw [setIntegral_eq_zero_of_forall_eq_zero]
        intro r hr
        simp [(hR r (mem_Ioi.mp hr).le).2]
      rw [← Ioc_union_Ioi_eq_Ioi hεR,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_ioc hint_ioi, hzero_ioi,
        add_zero, intervalIntegral.integral_of_le hεR]
    rw [hv'_split, hφ'_split]
    have hneg_pull : ∫ r in ε..R, φ r * (-deriv v r) = -∫ r in ε..R, φ r * deriv v r := by
      simp_rw [mul_neg, intervalIntegral.integral_neg]
    rw [hneg_pull, hibp, hR0_val, zero_mul, zero_sub]
    ring
  have hint_deriv : IntegrableOn (fun r : ℝ ↦ deriv φ r * v r) (Ioi 0) volume := by
    refine ((integrableOn_inverseStableDensity hβ0 hβ1 ht).const_mul M).mono' ?_ ?_
    · exact ((hφ.continuous_deriv le_rfl).aestronglyMeasurable.mul
        (measurable_inverseStableDensity β t).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hv_nn : 0 ≤ v r := inverseStableDensity_nonneg hβ0 r t
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hv_nn]
      exact mul_le_mul_of_nonneg_right (hM r hr) hv_nn
  have htend_first :
      Tendsto (fun ε : ℝ ↦ ∫ r in Ioi ε, deriv φ r * v r) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ r in Ioi (0 : ℝ), deriv φ r * v r)) := by
    let F : ℝ → ℝ → ℝ := fun ε r ↦ (Ioi ε).indicator (fun r ↦ deriv φ r * v r) r
    have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        AEStronglyMeasurable (F ε) (volume.restrict (Ioi 0)) :=
      Eventually.of_forall fun ε ↦ hint_deriv.1.indicator measurableSet_Ioi
    have h_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ r ∂(volume.restrict (Ioi 0)),
        ‖F ε r‖ ≤ ‖deriv φ r * v r‖ :=
      Eventually.of_forall fun ε ↦ ae_of_all _ fun r ↦ norm_indicator_le_norm_self _ r
    have h_lim : ∀ᵐ r ∂(volume.restrict (Ioi 0)),
        Tendsto (fun ε : ℝ ↦ F ε r) (𝓝[>] (0 : ℝ)) (𝓝 (deriv φ r * v r)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (mem_Ioi.mp hr)] with ε hε
      simp [F, hε.2]
    have htend := tendsto_integral_filter_of_dominated_convergence
      (fun r : ℝ ↦ ‖deriv φ r * v r‖) hF_meas h_bound hint_deriv.norm h_lim
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right (mem_Ioi.mp hε).le]
  have htend_second :
      Tendsto (fun ε : ℝ ↦ φ ε * v ε - (t ^ (-β) / Real.Gamma (1 - β)) * φ 0)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hφ_lim : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 (φ 0)) :=
      hφ.continuous.continuousWithinAt.tendsto
    have hv_lim : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (t ^ (-β) / Real.Gamma (1 - β))) :=
      tendsto_inverseStableDensity_nhdsWithin_zero hβ0 hβ1 ht
    have hmul := (hφ_lim.mul hv_lim).sub_const ((t ^ (-β) / Real.Gamma (1 - β)) * φ 0)
    simpa [mul_comm (φ 0), sub_self] using hmul
  have hsum := htend_first.add htend_second
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR0] with ε hε
  exact (hdecomp ε hε).symm

/-- **Proposition 2.2** (`\label{Prop2.2}`, interior `TestFunction` form on `(0, ∞)`):
for any `n : ℕ∞` with `1 ≤ n`, any `φ : 𝓓^{n}(⟨Ioi 0, isOpen_Ioi⟩, ℝ)`, `0 < β < 1`, and `t > 0`,
the Dirac term at `0` vanishes identically and
`caputoDeriv β 0 (fun τ ↦ ∫ r in Ioi 0, φ r * inverseStableDensity β r τ) t =
  ∫ r in Ioi 0, φ r * (-deriv (fun s ↦ inverseStableDensity β s t) r)`. -/
theorem weak_caputo_pde_inverseStableDensity_interior {n : ℕ∞} (hn : 1 ≤ n) {β t : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) (φ : 𝓓^{n}(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) :
    caputoDeriv β 0 (fun τ : ℝ ↦ ∫ r in Ioi (0 : ℝ), φ r * inverseStableDensity β r τ) t =
      ∫ r in Ioi (0 : ℝ), φ r * (-deriv (fun s : ℝ ↦ inverseStableDensity β s t) r) := by
  have hφ_c1 : ContDiff ℝ 1 φ := φ.contDiff.of_le (by exact_mod_cast hn)
  have hnot0 : (0 : ℝ) ∉ tsupport φ := fun h ↦ absurd (φ.tsupport_subset h) (by simp)
  have hφ0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport hnot0
  have hnhds : (tsupport φ)ᶜ ∈ 𝓝 (0 : ℝ) := (isClosed_tsupport φ).isOpen_compl.mem_nhds hnot0
  rw [Metric.mem_nhds_iff] at hnhds
  obtain ⟨δ, hδ0, hδ⟩ := hnhds
  have hvan : ∀ r : ℝ, r < δ → φ r = 0 := by
    intro r hr
    by_cases hr0 : |r| < δ
    · exact image_eq_zero_of_notMem_tsupport (hδ (by simpa [Real.dist_eq] using hr0))
    · have hr_neg : r ≤ -δ := by
        rw [not_lt, le_abs'] at hr0
        rcases hr0 with h | h <;> linarith
      have hnot_mem : r ∉ Ioi (0 : ℝ) := by simp; linarith
      have hnot_supp : r ∉ tsupport φ := fun h ↦ hnot_mem (φ.tsupport_subset h)
      exact image_eq_zero_of_notMem_tsupport hnot_supp
  have htend_ibp := weak_caputo_pde_inverseStableDensity_tendsto_ibp hβ0 hβ1 ht hφ_c1
    φ.hasCompactSupport
  have htend_const :
      Tendsto (fun ε : ℝ ↦
          (∫ r in Ioi ε, φ r * (-deriv (fun s : ℝ ↦ inverseStableDensity β s t) r)) -
            (t ^ (-β) / Real.Gamma (1 - β)) * φ 0)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ r in Ioi (0 : ℝ), φ r * (-deriv (fun s : ℝ ↦ inverseStableDensity β s t) r))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ0] with ε hε
    rw [hφ0, mul_zero, sub_zero]
    have heq_on : EqOn (fun r : ℝ ↦ (Ioi ε).indicator
        (fun r : ℝ ↦ φ r * (-deriv (fun s : ℝ ↦ inverseStableDensity β s t) r)) r)
        (fun r : ℝ ↦ φ r * (-deriv (fun s : ℝ ↦ inverseStableDensity β s t) r)) (Ioi 0) := by
      intro r _
      dsimp only
      by_cases hrε : ε < r
      · rw [Set.indicator_of_mem (mem_Ioi.mpr hrε)]
      · have hr_lt : r < δ := (not_lt.mp hrε).trans_lt hε.2
        rw [Set.indicator_of_notMem (mem_Ioi.not.mpr hrε), hvan r hr_lt, zero_mul]
    rw [← setIntegral_congr_fun measurableSet_Ioi heq_on,
      setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hε.1.le]
  exact tendsto_nhds_unique htend_ibp htend_const

end WeakFractionalPDE

end Papers.arxiv_2501_05804
