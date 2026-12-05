module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Balitactac, C. Rodriguez, "Inclined flow
   of a second-gradient incompressible fluid with pressure-dependent viscosity",
   arXiv:2507.01986 (v1), https://arxiv.org/abs/2507.01986v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Basic
public import Papers.arxiv_2507_01986.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.Order.Field

/-!
# Thin-Layer Asymptotic Limits and Velocity Ordering

Pointwise thin-layer limits as the dimensionless internal length scale `\lambda \to 0` for the
second-gradient pressure `\pi(\sigma) \to \pi_c(\sigma)` and constant-viscosity velocity
`u_{\gamma = 0}(\sigma) \to u_{c, \gamma = 0}(\sigma)`, together with the strict pointwise
ordering `u_{\gamma = 0}(\sigma) < u_{c, \gamma = 0}(\sigma)` on `(0, 1)`.

## Main declarations

* Pressure boundary-layer limit: `tendsto_nondimPressure_boundaryLayer_zero`,
  `tendsto_nondimPressure_boundaryLayer_zero_nhdsGT`, `tendsto_nondimPressure`,
  `tendsto_nondimPressure_nhdsGT`.
* Velocity boundary-layer limit: `tendsto_cosh_sech_zero`, `tendsto_cosh_sech_zero_nhdsGT`,
  `tendsto_nondimConstViscVelocity`, `tendsto_nondimConstViscVelocity_nhdsGT`.
* Qualitative velocity ordering: `nondimConstViscVelocity_lt_classical`.

## Source correspondence

`main.tex` (`arXiv:2507.01986v1`):
- `\label{eq:lim1}`: `tendsto_nondimPressure_boundaryLayer_zero`, `tendsto_nondimPressure`.
- `\label{eq:lim2}`: `tendsto_cosh_sech_zero`, `tendsto_nondimConstViscVelocity`.
- Section 3 qualitative comparison: `nondimConstViscVelocity_lt_classical`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_01986

/-! ### 1. Pointwise Thin-Layer Limits (`\lambda \to 0`) -/

private noncomputable def pressureBoundaryLayer (lam α σ : ℝ) : ℝ :=
  (lam * Real.cos α) / (2 * Real.sinh (1 / lam)) *
    ((1 - Real.exp (-1 / lam)) * Real.exp (σ / lam) +
      (1 - Real.exp (1 / lam)) * Real.exp (-σ / lam))

private lemma nondimPressure_sub_classical (lam α π₁ σ : ℝ) :
    nondimPressure lam α π₁ σ - nondimClassicalPressure α π₁ σ =
      pressureBoundaryLayer lam α σ := by
  rw [nondimPressure_def, nondimClassicalPressure_def, pressureBoundaryLayer]
  ring

private lemma pressureBoundaryLayer_neg (lam α σ : ℝ) :
    pressureBoundaryLayer (-lam) α σ = pressureBoundaryLayer lam α σ := by
  dsimp only [pressureBoundaryLayer]
  have h1 : (1 : ℝ) / (-lam) = -(1 / lam) := by ring
  have h2 : (-1 : ℝ) / (-lam) = 1 / lam := by ring
  have h3 : σ / (-lam) = -(σ / lam) := by ring
  have h4 : -σ / (-lam) = σ / lam := by ring
  rw [h1, h2, h3, h4, Real.sinh_neg]
  field_simp
  ring

private lemma pressureBoundaryLayer_eq_exp_ratio {lam : ℝ} (hlam : 0 < lam) (α σ : ℝ) :
    pressureBoundaryLayer lam α σ =
      lam * Real.cos α *
        ((Real.exp ((σ - 1) / lam) - Real.exp ((σ - 2) / lam) +
          Real.exp (-(σ + 1) / lam) - Real.exp (-σ / lam)) /
          (1 - Real.exp (-2 / lam))) := by
  dsimp only [pressureBoundaryLayer]
  have hsinh : 2 * Real.sinh (1 / lam) = Real.exp (1 / lam) - Real.exp (-1 / lam) := by
    rw [Real.sinh_eq]
    have hneg : -(1 / lam) = -1 / lam := by ring
    rw [hneg]
    ring
  have hden_ne : Real.exp (1 / lam) - Real.exp (-1 / lam) ≠ 0 := by
    apply sub_ne_zero.mpr
    apply ne_of_gt
    apply Real.exp_lt_exp.mpr
    have hpos : 0 < 1 / lam := one_div_pos.mpr hlam
    linarith [show -1 / lam = -(1 / lam) by ring]
  have hexp_ne : Real.exp (-1 / lam) ≠ 0 := Real.exp_ne_zero _
  have hden_mul : (Real.exp (1 / lam) - Real.exp (-1 / lam)) * Real.exp (-1 / lam) =
      1 - Real.exp (-2 / lam) := by
    rw [sub_mul, ← Real.exp_add, ← Real.exp_add]
    have e1 : 1 / lam + -1 / lam = 0 := by ring
    have e2 : -1 / lam + -1 / lam = -2 / lam := by ring
    rw [e1, e2, Real.exp_zero]
  have hnum_mul : ((1 - Real.exp (-1 / lam)) * Real.exp (σ / lam) +
      (1 - Real.exp (1 / lam)) * Real.exp (-σ / lam)) * Real.exp (-1 / lam) =
      Real.exp ((σ - 1) / lam) - Real.exp ((σ - 2) / lam) +
        Real.exp (-(σ + 1) / lam) - Real.exp (-σ / lam) := by
    have e1 : σ / lam + -1 / lam = (σ - 1) / lam := by ring
    have e2 : -1 / lam + (σ / lam + -1 / lam) = (σ - 2) / lam := by ring
    have e3 : -σ / lam + -1 / lam = -(σ + 1) / lam := by ring
    have e4 : 1 / lam + (-σ / lam + -1 / lam) = -σ / lam := by ring
    calc
      ((1 - Real.exp (-1 / lam)) * Real.exp (σ / lam) +
          (1 - Real.exp (1 / lam)) * Real.exp (-σ / lam)) * Real.exp (-1 / lam)
        = Real.exp (σ / lam) * Real.exp (-1 / lam) -
            Real.exp (-1 / lam) * (Real.exp (σ / lam) * Real.exp (-1 / lam)) +
            Real.exp (-σ / lam) * Real.exp (-1 / lam) -
            Real.exp (1 / lam) * (Real.exp (-σ / lam) * Real.exp (-1 / lam)) := by ring
      _ = Real.exp ((σ - 1) / lam) - Real.exp ((σ - 2) / lam) +
            Real.exp (-(σ + 1) / lam) - Real.exp (-σ / lam) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          · congr 1
            · congr 1
              · rw [e1]
              · rw [e2]
            · rw [e3]
          · rw [e4]
  have hden2_ne : 1 - Real.exp (-2 / lam) ≠ 0 := by
    rw [← hden_mul]
    exact mul_ne_zero hden_ne hexp_ne
  rw [hsinh, ← hden_mul, ← hnum_mul]
  field_simp [hden_ne, hexp_ne]

private lemma tendsto_exp_const_div_nhdsGT_zero {c : ℝ} (hc : c < 0) :
    Filter.Tendsto (fun lam : ℝ ↦ Real.exp (c / lam)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h1 : Filter.Tendsto (fun lam : ℝ ↦ c * lam⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg hc tendsto_inv_nhdsGT_zero
  have h2 : (fun lam : ℝ ↦ Real.exp (c / lam)) = fun lam : ℝ ↦ Real.exp (c * lam⁻¹) := by
    ext lam
    rw [div_eq_mul_inv]
  rw [h2]
  exact Real.tendsto_exp_atBot.comp h1

private lemma tendsto_pressureBoundaryLayer_nhdsGT (α : ℝ) {σ : ℝ}
    (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun lam ↦ pressureBoundaryLayer lam α σ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hev : (fun lam ↦ pressureBoundaryLayer lam α σ) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun lam ↦ lam * Real.cos α *
        ((Real.exp ((σ - 1) / lam) - Real.exp ((σ - 2) / lam) +
          Real.exp (-(σ + 1) / lam) - Real.exp (-σ / lam)) /
          (1 - Real.exp (-2 / lam))) :=
    eventually_nhdsWithin_of_forall fun lam hlam ↦ pressureBoundaryLayer_eq_exp_ratio hlam α σ
  rw [Filter.tendsto_congr' hev]
  have hlim_lam0 : Filter.Tendsto (fun lam : ℝ ↦ lam * Real.cos α) (nhds 0) (nhds 0) := by
    have h0 : Filter.Tendsto (fun lam : ℝ ↦ lam * Real.cos α)
        (nhds 0) (nhds (0 * Real.cos α)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rwa [zero_mul] at h0
  have hlim_lam : Filter.Tendsto (fun lam : ℝ ↦ lam * Real.cos α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    hlim_lam0.mono_left nhdsWithin_le_nhds
  have hlim_den : Filter.Tendsto (fun lam : ℝ ↦ 1 - Real.exp (-2 / lam))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_exp_const_div_nhdsGT_zero (by norm_num))
  have hlim_e2 : Filter.Tendsto (fun lam : ℝ ↦ Real.exp ((σ - 2) / lam))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_exp_const_div_nhdsGT_zero (by linarith [hσ.2])
  have hlim_e3 : Filter.Tendsto (fun lam : ℝ ↦ Real.exp (-(σ + 1) / lam))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_exp_const_div_nhdsGT_zero (by linarith [hσ.1])
  have hlim_num : ∃ L : ℝ, Filter.Tendsto
      (fun lam : ℝ ↦ Real.exp ((σ - 1) / lam) - Real.exp ((σ - 2) / lam) +
        Real.exp (-(σ + 1) / lam) - Real.exp (-σ / lam))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
    rcases eq_or_lt_of_le hσ.1 with rfl | hσ0
    · refine ⟨-1, ?_⟩
      have h1 : Filter.Tendsto (fun lam : ℝ ↦ Real.exp (((0 : ℝ) - 1) / lam))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        tendsto_exp_const_div_nhdsGT_zero (by norm_num)
      simp only [neg_zero, zero_div, Real.exp_zero]
      simpa using ((h1.sub hlim_e2).add hlim_e3).sub tendsto_const_nhds
    · rcases eq_or_lt_of_le hσ.2 with rfl | hσ1
      · refine ⟨1, ?_⟩
        have h4 : Filter.Tendsto (fun lam : ℝ ↦ Real.exp (-(1 : ℝ) / lam))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
          tendsto_exp_const_div_nhdsGT_zero (by norm_num)
        simp only [sub_self, zero_div, Real.exp_zero]
        simpa using ((tendsto_const_nhds.sub hlim_e2).add hlim_e3).sub h4
      · refine ⟨0, ?_⟩
        have h1 : Filter.Tendsto (fun lam : ℝ ↦ Real.exp ((σ - 1) / lam))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
          tendsto_exp_const_div_nhdsGT_zero (by linarith)
        have h4 : Filter.Tendsto (fun lam : ℝ ↦ Real.exp (-σ / lam))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
          tendsto_exp_const_div_nhdsGT_zero (by linarith)
        simpa using ((h1.sub hlim_e2).add hlim_e3).sub h4
  rcases hlim_num with ⟨L, hL⟩
  have hfrac : Filter.Tendsto
      (fun lam : ℝ ↦ (Real.exp ((σ - 1) / lam) - Real.exp ((σ - 2) / lam) +
        Real.exp (-(σ + 1) / lam) - Real.exp (-σ / lam)) /
        (1 - Real.exp (-2 / lam)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (L / 1)) :=
    hL.div hlim_den one_ne_zero
  simpa using hlim_lam.mul hfrac

private lemma tendsto_nhdsWithin_compl_zero_of_even {f : ℝ → ℝ} {L : ℝ}
    (heven : ∀ lam : ℝ, f (-lam) = f lam)
    (hpos : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) :
    Filter.Tendsto f (nhdsWithin 0 ({0}ᶜ)) (nhds L) := by
  have hneg_map : Filter.Tendsto (fun lam : ℝ ↦ -lam)
      (nhdsWithin 0 (Set.Iio 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun lam hlam ↦ neg_pos.mpr hlam
  have hneg : Filter.Tendsto f (nhdsWithin 0 (Set.Iio 0)) (nhds L) := by
    have hcomp := hpos.comp hneg_map
    simpa only [Function.comp_def, heven] using hcomp
  have hcompl : ({0}ᶜ : Set ℝ) = Set.Iio 0 ∪ Set.Ioi 0 := by
    ext x
    exact ⟨fun hx ↦ lt_or_gt_of_ne hx, fun hx ↦ hx.elim ne_of_lt ne_of_gt⟩
  rw [hcompl, nhdsWithin_union]
  exact hneg.sup hpos

/-- Right-hand pointwise vanishing of the pressure boundary-layer correction as `\lambda \to 0^+`
for `\sigma \in [0, 1]`. -/
theorem tendsto_nondimPressure_boundaryLayer_zero_nhdsGT (α π₁ : ℝ) {σ : ℝ}
    (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun lam ↦ nondimPressure lam α π₁ σ - nondimClassicalPressure α π₁ σ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  simp_rw [nondimPressure_sub_classical]
  exact tendsto_pressureBoundaryLayer_nhdsGT α hσ

/-- Pointwise vanishing of the pressure boundary-layer correction as `\lambda \to 0`
(`\lambda \neq 0`) for `\sigma \in [0, 1]`. -/
theorem tendsto_nondimPressure_boundaryLayer_zero (α π₁ : ℝ) {σ : ℝ}
    (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun lam ↦ nondimPressure lam α π₁ σ - nondimClassicalPressure α π₁ σ)
      (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
  simp_rw [nondimPressure_sub_classical]
  exact tendsto_nhdsWithin_compl_zero_of_even (fun lam ↦ pressureBoundaryLayer_neg lam α σ)
    (tendsto_pressureBoundaryLayer_nhdsGT α hσ)

/-- Right-hand pointwise convergence `\pi(\sigma) \to \pi_c(\sigma)` as `\lambda \to 0^+` for
`\sigma \in [0, 1]`. -/
theorem tendsto_nondimPressure_nhdsGT (α π₁ : ℝ) {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun lam ↦ nondimPressure lam α π₁ σ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (nondimClassicalPressure α π₁ σ)) := by
  have h := (tendsto_nondimPressure_boundaryLayer_zero_nhdsGT α π₁ hσ).add
    (tendsto_const_nhds (x := nondimClassicalPressure α π₁ σ))
  simpa using h

/-- Pointwise convergence `\pi(\sigma) \to \pi_c(\sigma)` as `\lambda \to 0` (`\lambda \neq 0`)
for `\sigma \in [0, 1]`. -/
theorem tendsto_nondimPressure (α π₁ : ℝ) {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun lam ↦ nondimPressure lam α π₁ σ)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (nondimClassicalPressure α π₁ σ)) := by
  have h := (tendsto_nondimPressure_boundaryLayer_zero α π₁ hσ).add
    (tendsto_const_nhds (x := nondimClassicalPressure α π₁ σ))
  simpa using h

/-- Pointwise vanishing `\lambda^2 \cosh((1 - 2\sigma)/(2\lambda))\mathrm{sech}(1/(2\lambda))
\to 0` as `\lambda \to 0` (`\lambda \neq 0`) for `\sigma \in [0, 1]`. -/
theorem tendsto_cosh_sech_zero {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto
      (fun lam ↦ lam ^ 2 * Real.cosh ((1 - 2 * σ) / (2 * lam)) *
        (Real.cosh (1 / (2 * lam)))⁻¹)
      (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
  have habs_le : |1 - 2 * σ| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hσ.1, hσ.2]
  have hlower : ∀ lam : ℝ,
      0 ≤ lam ^ 2 * Real.cosh ((1 - 2 * σ) / (2 * lam)) * (Real.cosh (1 / (2 * lam)))⁻¹ := by
    intro lam
    exact mul_nonneg (mul_nonneg (sq_nonneg lam) (le_of_lt (Real.cosh_pos _)))
      (inv_nonneg.mpr (le_of_lt (Real.cosh_pos _)))
  have hupper : ∀ lam : ℝ,
      lam ^ 2 * Real.cosh ((1 - 2 * σ) / (2 * lam)) * (Real.cosh (1 / (2 * lam)))⁻¹ ≤
        lam ^ 2 := by
    intro lam
    have hcosh_le : Real.cosh ((1 - 2 * σ) / (2 * lam)) ≤ Real.cosh (1 / (2 * lam)) := by
      rw [Real.cosh_le_cosh, abs_div, abs_div, abs_one]
      exact div_le_div_of_nonneg_right habs_le (abs_nonneg _)
    have hratio_le : Real.cosh ((1 - 2 * σ) / (2 * lam)) * (Real.cosh (1 / (2 * lam)))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (Real.cosh_pos _)).mpr hcosh_le
    calc
      lam ^ 2 * Real.cosh ((1 - 2 * σ) / (2 * lam)) * (Real.cosh (1 / (2 * lam)))⁻¹
        = lam ^ 2 * (Real.cosh ((1 - 2 * σ) / (2 * lam)) * (Real.cosh (1 / (2 * lam)))⁻¹) := by
          ring
      _ ≤ lam ^ 2 * 1 := mul_le_mul_of_nonneg_left hratio_le (sq_nonneg lam)
      _ = lam ^ 2 := mul_one _
  have hsq : Filter.Tendsto (fun lam : ℝ ↦ lam ^ 2) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq
    (Filter.Eventually.of_forall hlower) (Filter.Eventually.of_forall hupper)

/-- Right-hand pointwise vanishing `\lambda^2 \cosh((1 - 2\sigma)/(2\lambda))
\mathrm{sech}(1/(2\lambda)) \to 0` as `\lambda \to 0^+` for `\sigma \in [0, 1]`. -/
theorem tendsto_cosh_sech_zero_nhdsGT {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto
      (fun lam ↦ lam ^ 2 * Real.cosh ((1 - 2 * σ) / (2 * lam)) *
        (Real.cosh (1 / (2 * lam)))⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  (tendsto_cosh_sech_zero hσ).mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)

/-- Pointwise convergence `u_{\gamma = 0}(\sigma) \to u_{c, \gamma = 0}(\sigma)` as
`\lambda \to 0` (`\lambda \neq 0`) for `\sigma \in [0, 1]`. -/
theorem tendsto_nondimConstViscVelocity (α : ℝ) {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun lam ↦ nondimConstViscVelocity lam α σ)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (nondimClassicalConstViscVelocity α σ)) := by
  have heq : (fun lam ↦ nondimConstViscVelocity lam α σ) =
      fun lam ↦ Real.sin α * (σ - σ ^ 2 / 2 -
        (lam ^ 2 - lam ^ 2 * Real.cosh ((1 - 2 * σ) / (2 * lam)) *
          (Real.cosh (1 / (2 * lam)))⁻¹)) := by
    ext lam
    rw [nondimConstViscVelocity_def]
    ring
  rw [heq, nondimClassicalConstViscVelocity_def]
  have hsq : Filter.Tendsto (fun lam : ℝ ↦ lam ^ 2) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hlim : Filter.Tendsto
      (fun lam : ℝ ↦ Real.sin α * (σ - σ ^ 2 / 2 -
        (lam ^ 2 - lam ^ 2 * Real.cosh ((1 - 2 * σ) / (2 * lam)) *
          (Real.cosh (1 / (2 * lam)))⁻¹)))
      (nhdsWithin 0 ({0}ᶜ))
      (nhds (Real.sin α * (σ - σ ^ 2 / 2 - (0 - 0)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (hsq.sub (tendsto_cosh_sech_zero hσ)))
  simpa using hlim

/-- Right-hand pointwise convergence `u_{\gamma = 0}(\sigma) \to u_{c, \gamma = 0}(\sigma)` as
`\lambda \to 0^+` for `\sigma \in [0, 1]`. -/
theorem tendsto_nondimConstViscVelocity_nhdsGT (α : ℝ) {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun lam ↦ nondimConstViscVelocity lam α σ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (nondimClassicalConstViscVelocity α σ)) :=
  (tendsto_nondimConstViscVelocity α hσ).mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)

/-! ### 2. Strict Pointwise Ordering (`u_{\gamma = 0} < u_{c, \gamma = 0}`) -/

/-- For `\lambda > 0` and `\sin\alpha > 0`, the constant-viscosity second-gradient velocity
`u_{\gamma = 0}(\sigma)` sits strictly below the classical Nusselt velocity
`u_{c, \gamma = 0}(\sigma)` at every interior point `\sigma \in (0, 1)`. -/
theorem nondimConstViscVelocity_lt_classical {lam α σ : ℝ}
    (hlam : 0 < lam) (hsin : 0 < Real.sin α) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) :
    nondimConstViscVelocity lam α σ < nondimClassicalConstViscVelocity α σ := by
  rw [nondimConstViscVelocity_def, nondimClassicalConstViscVelocity_def]
  have habs_lt : |1 - 2 * σ| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [hσ.1, hσ.2]
  have h2lam : 0 < 2 * lam := by linarith
  have hcosh_lt : Real.cosh ((1 - 2 * σ) / (2 * lam)) < Real.cosh (1 / (2 * lam)) := by
    rw [Real.cosh_lt_cosh, abs_div, abs_div, abs_one, abs_of_pos h2lam]
    exact div_lt_div_of_pos_right habs_lt h2lam
  have hratio_lt : Real.cosh ((1 - 2 * σ) / (2 * lam)) * (Real.cosh (1 / (2 * lam)))⁻¹ < 1 := by
    rw [← div_eq_mul_inv]
    exact (div_lt_one (Real.cosh_pos _)).mpr hcosh_lt
  have hcorr_pos : 0 < lam ^ 2 *
      (1 - Real.cosh ((1 - 2 * σ) / (2 * lam)) * (Real.cosh (1 / (2 * lam)))⁻¹) :=
    mul_pos (sq_pos_of_pos hlam) (sub_pos.mpr hratio_lt)
  exact mul_lt_mul_of_pos_left (sub_lt_self _ hcorr_pos) hsin

end Papers.arxiv_2507_01986
