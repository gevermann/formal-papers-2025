/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Ikehata, "Local energy decay for 2-D
   wave equations with variable coefficients", arXiv:2509.13640,
   https://arxiv.org/abs/2509.13640, DOI: https://doi.org/10.1016/j.jmaa.2026.130554. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13640.Basic
public import Papers.arxiv_2509_13640.Multipliers
public import Mathlib.Analysis.Asymptotics.Defs

import Papers.arxiv_2509_13640.NewtonianEstimates
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Local Energy Decay Rates for 2-D Variable-Speed Waves (`arXiv:2509.13640`, §§1, 3–5)

This module proves the cross-term and radial-term Morawetz bounds (Lemmas 3.2 and 3.3), the
localized energy decay `E_{u,R}(t) = O(t⁻¹ √(log t))` under `(K-2)` (Theorem 1.1), the
generalized algebraic decay `E_{u,R}(t) = O(t^{γ₀ - 1} √(log t))` under `(K-4)` (Theorem 4.1),
and the Lipschitz-perturbation decay `E_{u,R}(t) = O(t^{η₀ - 1} √(log t))` under `(K-5)`
(Theorem 5.1), all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_13640.ineq_3_1`: Morawetz inequality `\eqref{3-1}` under `(K-2)`.
- `Papers.arxiv_2509_13640.lemma3_2_cross_term`: `L²`-growth cross-term bound (Lemma 3.2).
- `Papers.arxiv_2509_13640.lemma3_3_radial_term_explicit`,
  `Papers.arxiv_2509_13640.lemma3_3_radial_term`: far-field radial-term bound (Lemma 3.3).
- `Papers.arxiv_2509_13640.ineq_4_1`, `Papers.arxiv_2509_13640.ineq_5_1`: Gronwall-type
  differential inequalities `\eqref{4-1}` and `\eqref{5-1}`.
- `Papers.arxiv_2509_13640.theorem1_1_explicit`,
  `Papers.arxiv_2509_13640.theorem1_1_local_energy_decay`: Theorem 1.1.
- `Papers.arxiv_2509_13640.theorem4_1_explicit`,
  `Papers.arxiv_2509_13640.theorem4_1_local_energy_decay`: Theorem 4.1.
- `Papers.arxiv_2509_13640.theorem5_1_explicit`,
  `Papers.arxiv_2509_13640.theorem5_1_local_energy_decay`: Theorem 5.1.

## Source correspondence

`2025-local_decay.tex`, Section 1,
Section 3 (`\eqref{3-1}`), Section 4 (`\label{theorem2}`,
`\eqref{4-1}`–`\eqref{4-3}`), and Section 5 (`\label{theorem3}`, `\eqref{5-1}`).

## Formalization Notes

None in Sections 3–5 beyond the Section 2 `psi` and Lemma N10 errata handled in
`Papers.arxiv_2509_13640.Multipliers` and `Papers.arxiv_2509_13640.NewtonianEstimates`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_13640

open Filter InnerProductSpace MeasureTheory Metric Set Topology VariableWave
open scoped ContDiff Gradient RealInnerProductSpace

section Helpers

private lemma abs_mul_norm_grad_le_energyDensity {K u v : E2 → ℝ} {c : ℝ} (hc : 0 < c)
    {x : E2} (hKx : c ≤ K x) :
    |v x| * ‖∇ u x‖ ≤ (1 / Real.sqrt c) * energyDensity K u v x := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsc_ne : Real.sqrt c ≠ 0 := hsc.ne'
  have hsq : 0 ≤ (|v x| - Real.sqrt c * ‖∇ u x‖) ^ 2 := sq_nonneg _
  have hKsq : (Real.sqrt c * ‖∇ u x‖) ^ 2 = c * ‖∇ u x‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc.le]
  have ham : 2 * (Real.sqrt c * (|v x| * ‖∇ u x‖)) ≤ v x ^ 2 + c * ‖∇ u x‖ ^ 2 := by
    nlinarith [sq_abs (v x)]
  have hKc : c * ‖∇ u x‖ ^ 2 ≤ K x * ‖∇ u x‖ ^ 2 := mul_le_mul_of_nonneg_right hKx (sq_nonneg _)
  have hmul : Real.sqrt c * (|v x| * ‖∇ u x‖) ≤ energyDensity K u v x := by
    rw [energyDensity_def]; linarith
  calc |v x| * ‖∇ u x‖
      = (1 / Real.sqrt c) * (Real.sqrt c * (|v x| * ‖∇ u x‖)) := by field_simp
    _ ≤ (1 / Real.sqrt c) * energyDensity K u v x :=
        mul_le_mul_of_nonneg_left hmul (by positivity)

private lemma sphere_ae_eq_Ioi_norm' (R : ℝ) :
    {x : E2 | R < ‖x‖} =ᵐ[volume] {x : E2 | R ≤ ‖x‖} := by
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · refine measure_mono_null (fun x hx ↦ ?_) (Measure.addHaar_sphere volume 0 R)
    have hx' : R < ‖x‖ ∧ ¬ (R ≤ ‖x‖) := hx; linarith
  · refine measure_mono_null (fun x hx ↦ ?_) (Measure.addHaar_sphere volume 0 R)
    have hx' : R ≤ ‖x‖ ∧ ¬ (R < ‖x‖) := hx
    rw [mem_sphere_zero_iff_norm]; exact le_antisymm (not_lt.mp hx'.2) hx'.1

private lemma continuous_psi (k₀ t : ℝ) : Continuous (psi k₀ t) := by
  rw [show psi k₀ t = weightProfile ∘ fun x : E2 ↦ Real.sqrt k₀ * t - ‖x‖
    from funext fun x ↦ psi_def k₀ t x]
  exact contDiff_weightProfile.continuous.comp (continuous_const.sub continuous_norm)

private lemma integrable_psi_mul_energyDensity {K u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ}
    {k_m k₀ L t : ℝ} (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hinit : HasInitialData L u₀ u₁)
    (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u) (ht : 0 ≤ t) :
    Integrable (fun x ↦ psi k₀ t x * energyDensity K (u t) (timeDeriv u t) x) := by
  have hu := hcauchy.toSolution.contDiff
  have hK_cd : ContDiff ℝ 1 K := (isBC1_iff K).mp hbc |>.1
  have hu_cd : ContDiff ℝ 1 (u t) := (contDiff_slice hu t).of_le one_le_two
  have hv_cd : ContDiff ℝ 1 (timeDeriv u t) :=
    contDiff_slice (contDiff_uncurry_timeDeriv (n := 1) hu) t
  have he_cont : Continuous (fun x ↦ energyDensity K (u t) (timeDeriv u t) x) := by
    rw [show (fun x ↦ energyDensity K (u t) (timeDeriv u t) x) =
        fun x ↦ (1 / 2 : ℝ) * (timeDeriv u t x ^ 2 + K x * ‖∇ (u t) x‖ ^ 2)
      from funext fun x ↦ energyDensity_def K (u t) (timeDeriv u t) x]
    exact continuous_const.mul ((hv_cd.continuous.pow 2).add
      (hK_cd.continuous.mul ((hu_cd.continuous_gradient one_ne_zero).norm.pow 2)))
  exact ((continuous_psi k₀ t).mul he_cont).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 (L + supWaveSpeed K * t)) fun x hx ↦
        support_energyDensity_subset hbc hK1 hinit hcauchy ht
          (Function.mem_support.mpr (right_ne_zero_of_mul hx)))

private lemma integrable_timeDeriv_mul_inner_grad {K u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ}
    {k_m L t : ℝ} (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hinit : HasInitialData L u₀ u₁)
    (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u) (ht : 0 ≤ t) :
    Integrable (fun x ↦ |timeDeriv u t x * ⟪x, ∇ (u t) x⟫_ℝ|) := by
  have hu := hcauchy.toSolution.contDiff
  have hu_cd : ContDiff ℝ 1 (u t) := (contDiff_slice hu t).of_le one_le_two
  have hv_cd : ContDiff ℝ 1 (timeDeriv u t) :=
    contDiff_slice (contDiff_uncurry_timeDeriv (n := 1) hu) t
  have hcont : Continuous (fun x ↦ |timeDeriv u t x * ⟪x, ∇ (u t) x⟫_ℝ|) :=
    (hv_cd.continuous.mul (continuous_id.inner (hu_cd.continuous_gradient one_ne_zero))).abs
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (L + supWaveSpeed K * t)) fun x hx ↦
      support_timeDeriv_subset hbc hK1 hinit hcauchy ht
        (Function.mem_support.mpr fun h0 ↦ hx (by simp [h0])))

end Helpers

section Section3Estimates

/-- Equation `\eqref{3-1}`: Morawetz inequality under radial monotonicity `(K-2)`. -/
theorem ineq_3_1 {K u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ} {k_m L : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hK2 : HasK2 K)
    (hinit : HasInitialData L u₀ u₁) (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u)
    {t : ℝ} (ht : 0 ≤ t) :
    t * totalEnergy K u t ≤
      morawetzJ0 u₀ u₁ - ((1 / 2 : ℝ) * ∫ x, timeDeriv u t x * u t x) -
        ∫ x, timeDeriv u t x * ⟪x, ∇ (u t) x⟫_ℝ := by
  have hmor := lemma2_1_morawetz hbc hK1 hinit hcauchy ht
  have hint_nonpos :
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ∫ x, ⟪x, ∇ K x⟫_ℝ * ‖∇ (u s) x‖ ^ 2 ≤ 0 := by
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, -(∫ x, ⟪x, ∇ K x⟫_ℝ * ‖∇ (u s) x‖ ^ 2) :=
      intervalIntegral.integral_nonneg ht fun s _ ↦ neg_nonneg.mpr <| integral_nonpos fun x ↦
        mul_nonpos_of_nonpos_of_nonneg ((hasK2_iff K).mp hK2 x) (sq_nonneg _)
    rw [intervalIntegral.integral_neg] at hnn; linarith
  have hrearr : t * totalEnergy K u t =
      morawetzJ0 u₀ u₁ +
        ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ∫ x, ⟪x, ∇ K x⟫_ℝ * ‖∇ (u s) x‖ ^ 2) -
        ((1 / 2 : ℝ) * ∫ x, timeDeriv u t x * u t x) -
        ∫ x, timeDeriv u t x * ⟪x, ∇ (u t) x⟫_ℝ := by
    calc t * totalEnergy K u t
        = ((t * totalEnergy K u t + ((1 / 2 : ℝ) * ∫ x, timeDeriv u t x * u t x)) +
            ∫ x, timeDeriv u t x * ⟪x, ∇ (u t) x⟫_ℝ) -
            ((1 / 2 : ℝ) * ∫ x, timeDeriv u t x * u t x) -
            ∫ x, timeDeriv u t x * ⟪x, ∇ (u t) x⟫_ℝ := by ring
      _ = morawetzJ0 u₀ u₁ +
            ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ∫ x, ⟪x, ∇ K x⟫_ℝ * ‖∇ (u s) x‖ ^ 2) -
            ((1 / 2 : ℝ) * ∫ x, timeDeriv u t x * u t x) -
            ∫ x, timeDeriv u t x * ⟪x, ∇ (u t) x⟫_ℝ := by rw [hmor]
  rw [hrearr]; linarith [hint_nonpos]

/-- **Lemma 3.2** — `L²`-growth bound on the Morawetz cross term
`∫ |∂ₜ u(t, x) u(t, x)| dx` for `t ≥ T₀ > 1`, with constants `T₀, C₃` independent of
`u₀, u₁, u`. -/
theorem lemma3_2_cross_term {K : E2 → ℝ} {k_m L : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hL : 0 < L) :
    ∃ T₀ C₃ : ℝ, 1 < T₀ ∧ 0 < C₃ ∧
      ∀ {u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ},
        HasInitialData L u₀ u₁ → IsClassicalWaveCauchy K u₀ u₁ u →
          ∀ t, T₀ ≤ t →
            ∫ x, |timeDeriv u t x * u t x| ≤
              C₃ * Real.sqrt (totalEnergy K u 0) *
                (l2Norm u₀ + linfNorm u₁ + l1Norm u₁) * Real.sqrt (Real.log t) := by
  obtain ⟨T₀', C₁, C₂, _, hC₁, hC₂, hprop⟩ := prop2_7_l2_growth hbc hK1 hL
  refine ⟨max (Real.exp 1) T₀', Real.sqrt 2 * max C₁ C₂,
    lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) (le_max_left _ _), by positivity, ?_⟩
  intro u₀ u₁ u hinit hcauchy t ht
  have he_le_t : Real.exp 1 ≤ t := (le_max_left _ _).trans ht
  have ht_nn : 0 ≤ t := (Real.exp_pos 1).le.trans he_le_t
  have hsqrt_log_ge1 : 1 ≤ Real.sqrt (Real.log t) :=
    Real.one_le_sqrt.mpr (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he_le_t)
  have hu := hcauchy.toSolution.contDiff
  have hu_cd : ContDiff ℝ 1 (u t) := (contDiff_slice hu t).of_le one_le_two
  have hv_cd : ContDiff ℝ 1 (timeDeriv u t) :=
    contDiff_slice (contDiff_uncurry_timeDeriv (n := 1) hu) t
  have hcs := integral_abs_mul_le_l2Norm
    (integrable_sq_of_continuous_support_subset hv_cd.continuous
      (support_timeDeriv_subset hbc hK1 hinit hcauchy ht_nn))
    (integrable_sq_of_continuous_support_subset hu_cd.continuous
      (support_u_subset hbc hK1 hinit hcauchy ht_nn))
    hv_cd.continuous.aestronglyMeasurable hu_cd.continuous.aestronglyMeasurable
  have hv_l2 := l2Norm_timeDeriv_le_sqrt_two_energy hbc hK1 hinit hcauchy ht_nn
  have hu_l2 := hprop hinit hcauchy t ((le_max_right _ _).trans ht)
  have hE0_nn : 0 ≤ totalEnergy K u 0 := totalEnergy_nonneg hK1.nonneg u 0
  have hu0_nn : 0 ≤ l2Norm u₀ := l2Norm_nonneg u₀
  have hu1_inf_nn : 0 ≤ linfNorm u₁ :=
    linfNorm_nonneg (bddAbove_abs_of_continuous_support_subset
      ((hasInitialData_iff L u₀ u₁).mp hinit).2.2.1.continuous
      ((hasInitialData_iff L u₀ u₁).mp hinit).2.2.2.2)
  have hu1_l1_nn : 0 ≤ l1Norm u₁ := l1Norm_nonneg u₁
  have hC_max : 0 ≤ max C₁ C₂ := le_trans hC₁.le (le_max_left _ _)
  have hu_bound : l2Norm (u t) ≤
      max C₁ C₂ * (l2Norm u₀ + linfNorm u₁ + l1Norm u₁) * Real.sqrt (Real.log t) := by
    have h1 : C₁ * (l2Norm u₀ + linfNorm u₁) ≤
        max C₁ C₂ * (l2Norm u₀ + linfNorm u₁) * Real.sqrt (Real.log t) :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hu0_nn hu1_inf_nn)).trans
        (le_mul_of_one_le_right (by positivity) hsqrt_log_ge1)
    have h2 : C₂ * Real.sqrt (Real.log t) * l1Norm u₁ ≤
        max C₁ C₂ * l1Norm u₁ * Real.sqrt (Real.log t) := by
      have : C₂ * l1Norm u₁ * Real.sqrt (Real.log t) ≤
          max C₁ C₂ * l1Norm u₁ * Real.sqrt (Real.log t) := by gcongr; exact le_max_right _ _
      linarith
    nlinarith
  calc ∫ x, |timeDeriv u t x * u t x| ≤ l2Norm (timeDeriv u t) * l2Norm (u t) := hcs
    _ ≤ Real.sqrt (2 * totalEnergy K u 0) *
          (max C₁ C₂ * (l2Norm u₀ + linfNorm u₁ + l1Norm u₁) * Real.sqrt (Real.log t)) :=
        mul_le_mul hv_l2 hu_bound (l2Norm_nonneg _) (Real.sqrt_nonneg _)
    _ = (Real.sqrt 2 * max C₁ C₂) * Real.sqrt (totalEnergy K u 0) *
          (l2Norm u₀ + linfNorm u₁ + l1Norm u₁) * Real.sqrt (Real.log t) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- **Lemma 3.3** with explicit constant `C_{r₀} = 1 + r₀`: far-field bound
for the radial Morawetz cross term `∫ |∂ₜ u(t, x) ⟨x, ∇ u(t, x)⟩| dx`. -/
theorem lemma3_3_radial_term_explicit {K : E2 → ℝ} {k_m k₀ r₀ L : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hK3 : HasK3 K k₀ r₀)
    {u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ}
    (hinit : HasInitialData L u₀ u₁) (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u)
    {R t : ℝ} (hR : r₀ < R) (ht : R / Real.sqrt k₀ < t) :
    ∫ x, |timeDeriv u t x * ⟪x, ∇ (u t) x⟫_ℝ| ≤
      (R / Real.sqrt k_m) * localEnergy K u R t +
        (((1 + r₀) / Real.sqrt k_m) * ∫ x, (1 + ‖x‖) * energyDensity K u₀ u₁ x) +
        t * ∫ x in {x : E2 | R ≤ ‖x‖}, energyDensity K (u t) (timeDeriv u t) x := by
  have hk_pos : 0 < k_m := (hasK1_iff K k_m).mp hK1 |>.1
  have hr₀_pos : 0 < r₀ := (hasK3_iff K k₀ r₀).mp hK3 |>.1
  have hk₀_pos : 0 < k₀ := hK1.k0_pos hK3
  have hsk₀_pos : 0 < Real.sqrt k₀ := Real.sqrt_pos.mpr hk₀_pos
  have hsk_pos : 0 < Real.sqrt k_m := Real.sqrt_pos.mpr hk_pos
  have hR_lt_cone : R < Real.sqrt k₀ * t := ((div_lt_iff₀ hsk₀_pos).mp ht).trans_eq (mul_comm t _)
  have ht_nn : 0 ≤ t := (lt_trans (div_pos (lt_trans hr₀_pos hR) hsk₀_pos) ht).le
  let f : E2 → ℝ := fun x ↦ |timeDeriv u t x * ⟪x, ∇ (u t) x⟫_ℝ|
  let e : E2 → ℝ := fun x ↦ energyDensity K (u t) (timeDeriv u t) x
  have hint_f : Integrable f := integrable_timeDeriv_mul_inner_grad hbc hK1 hinit hcauchy ht_nn
  have hint_e : Integrable e := integrable_energyDensity hbc hK1 hinit hcauchy ht_nn
  have hint_psi : Integrable (fun x ↦ psi k₀ t x * e x) :=
    integrable_psi_mul_energyDensity hbc hK1 hinit hcauchy ht_nn
  let S₁ : Set E2 := closedBall (0 : E2) R
  let S₂ : Set E2 := {x : E2 | R < ‖x‖ ∧ ‖x‖ < Real.sqrt k₀ * t}
  let S₃ : Set E2 := {x : E2 | Real.sqrt k₀ * t ≤ ‖x‖}
  let S_gt : Set E2 := {x : E2 | R < ‖x‖}
  have hS₁_meas : MeasurableSet S₁ := measurableSet_closedBall
  have hS₂_meas : MeasurableSet S₂ :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const)
  have hS₃_meas : MeasurableSet S₃ := measurableSet_le measurable_const continuous_norm.measurable
  have hSgt_meas : MeasurableSet S_gt :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have hdisj₁ : Disjoint S₁ S_gt := Set.disjoint_left.mpr fun _ hx1 hx2 ↦
    (mem_ofPred_eq.mp hx2).not_ge (mem_closedBall_zero_iff.mp hx1)
  have hdisj₂₃ : Disjoint S₂ S₃ := Set.disjoint_left.mpr fun _ hx2 hx3 ↦
    (mem_ofPred_eq.mp hx2).2.not_ge (mem_ofPred_eq.mp hx3)
  have hunion₁ : S₁ ∪ S_gt = univ := by ext x; simp [S₁, S_gt, le_or_gt]
  have hunion₂₃ : S₂ ∪ S₃ = S_gt := by
    ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, S₂, S₃, S_gt]
    refine ⟨?_, fun hx ↦ lt_or_ge ‖x‖ (Real.sqrt k₀ * t) |>.imp (⟨hx, ·⟩) id⟩
    rintro (hx | hx)
    · exact hx.1
    · exact lt_of_lt_of_le hR_lt_cone hx
  have hsplit_f : ∫ x, f x = (∫ x in S₁, f x) + (∫ x in S₂, f x) + ∫ x in S₃, f x := by
    rw [← setIntegral_univ (f := f), ← hunion₁,
      setIntegral_union hdisj₁ hSgt_meas hint_f.integrableOn hint_f.integrableOn,
      ← hunion₂₃, setIntegral_union hdisj₂₃ hS₃_meas hint_f.integrableOn hint_f.integrableOn]
    ring
  have hsplit_e : (∫ x in S₂, e x) + ∫ x in S₃, e x = ∫ x in {x : E2 | R ≤ ‖x‖}, e x := by
    rw [← setIntegral_union hdisj₂₃ hS₃_meas hint_e.integrableOn hint_e.integrableOn, hunion₂₃,
      setIntegral_congr_set (sphere_ae_eq_Ioi_norm' R)]
  have hpt_base : ∀ x, f x ≤ ‖x‖ * (|timeDeriv u t x| * ‖∇ (u t) x‖) := fun x ↦ by
    dsimp only [f]; rw [abs_mul]
    calc |timeDeriv u t x| * |⟪x, ∇ (u t) x⟫_ℝ|
        ≤ |timeDeriv u t x| * (‖x‖ * ‖∇ (u t) x‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x (∇ (u t) x)) (abs_nonneg _)
      _ = ‖x‖ * (|timeDeriv u t x| * ‖∇ (u t) x‖) := by ring
  have hI₁ : ∫ x in S₁, f x ≤ (R / Real.sqrt k_m) * localEnergy K u R t := by
    rw [localEnergy_def, ← integral_const_mul]
    refine setIntegral_mono_on hint_f.integrableOn (hint_e.const_mul _).integrableOn
      hS₁_meas fun x hx ↦ ?_
    have hstep := abs_mul_norm_grad_le_energyDensity hk_pos ((hasK1_iff K k_m).mp hK1 |>.2 x)
      (u := u t) (v := timeDeriv u t)
    calc f x ≤ ‖x‖ * (|timeDeriv u t x| * ‖∇ (u t) x‖) := hpt_base x
      _ ≤ R * ((1 / Real.sqrt k_m) * e x) :=
          mul_le_mul (mem_closedBall_zero_iff.mp hx) hstep (by positivity)
            (lt_trans hr₀_pos hR).le
      _ = (R / Real.sqrt k_m) * e x := by ring
  have hpt_ext : ∀ x, r₀ < ‖x‖ →
      Real.sqrt k₀ * (|timeDeriv u t x| * ‖∇ (u t) x‖) ≤ e x := fun x hx ↦ by
    have hstep := abs_mul_norm_grad_le_energyDensity hk₀_pos
      (le_of_eq ((hasK3_iff K k₀ r₀).mp hK3 |>.2 x hx).symm) (u := u t) (v := timeDeriv u t)
    have hsc_ne : Real.sqrt k₀ ≠ 0 := hsk₀_pos.ne'
    calc Real.sqrt k₀ * (|timeDeriv u t x| * ‖∇ (u t) x‖)
        ≤ Real.sqrt k₀ * ((1 / Real.sqrt k₀) * e x) := mul_le_mul_of_nonneg_left hstep hsk₀_pos.le
      _ = e x := by field_simp
  have hI₂ : ∫ x in S₂, f x ≤ t * ∫ x in S₂, e x := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_f.integrableOn (hint_e.const_mul _).integrableOn
      hS₂_meas fun x hx ↦ ?_
    have hx' : R < ‖x‖ ∧ ‖x‖ < Real.sqrt k₀ * t := hx
    calc f x ≤ ‖x‖ * (|timeDeriv u t x| * ‖∇ (u t) x‖) := hpt_base x
      _ ≤ (Real.sqrt k₀ * t) * (|timeDeriv u t x| * ‖∇ (u t) x‖) :=
          mul_le_mul_of_nonneg_right hx'.2.le (by positivity)
      _ = t * (Real.sqrt k₀ * (|timeDeriv u t x| * ‖∇ (u t) x‖)) := by ring
      _ ≤ t * e x := mul_le_mul_of_nonneg_left (hpt_ext x (lt_trans hR hx'.1)) ht_nn
  have hI₃ : ∫ x in S₃, f x ≤
      ((1 / Real.sqrt k_m) * ∫ x in S₃, psi k₀ t x * e x) + t * ∫ x in S₃, e x := by
    have hadd : ∫ x in S₃, (1 / Real.sqrt k_m) * (psi k₀ t x * e x) + t * e x =
        ((1 / Real.sqrt k_m) * ∫ x in S₃, psi k₀ t x * e x) + t * ∫ x in S₃, e x := by
      rw [integral_add ((hint_psi.integrableOn (s := S₃)).const_mul _)
          ((hint_e.integrableOn (s := S₃)).const_mul _),
        integral_const_mul, integral_const_mul]
    rw [← hadd]
    refine setIntegral_mono_on hint_f.integrableOn
      (((hint_psi.const_mul _).add (hint_e.const_mul _)).integrableOn) hS₃_meas fun x hx ↦ ?_
    have hx_cone : Real.sqrt k₀ * t ≤ ‖x‖ := hx
    have hkm_step := abs_mul_norm_grad_le_energyDensity hk_pos ((hasK1_iff K k_m).mp hK1 |>.2 x)
      (u := u t) (v := timeDeriv u t)
    have hpsi_ge : ‖x‖ - Real.sqrt k₀ * t ≤ psi k₀ t x := by rw [psi_of_le hx_cone]; linarith
    have hterm1 : (‖x‖ - Real.sqrt k₀ * t) * (|timeDeriv u t x| * ‖∇ (u t) x‖) ≤
        (1 / Real.sqrt k_m) * (psi k₀ t x * e x) :=
      (mul_le_mul hpsi_ge hkm_step (by positivity) (psi_pos k₀ t x).le).trans_eq (by ring)
    have hterm2 : (Real.sqrt k₀ * t) * (|timeDeriv u t x| * ‖∇ (u t) x‖) ≤ t * e x :=
      (by ring : (Real.sqrt k₀ * t) * (|timeDeriv u t x| * ‖∇ (u t) x‖) =
        t * (Real.sqrt k₀ * (|timeDeriv u t x| * ‖∇ (u t) x‖))).trans_le
        (mul_le_mul_of_nonneg_left (hpt_ext x ((lt_trans hR hR_lt_cone).trans_le hx_cone)) ht_nn)
    calc f x ≤ ‖x‖ * (|timeDeriv u t x| * ‖∇ (u t) x‖) := hpt_base x
      _ = (‖x‖ - Real.sqrt k₀ * t) * (|timeDeriv u t x| * ‖∇ (u t) x‖) +
            (Real.sqrt k₀ * t) * (|timeDeriv u t x| * ‖∇ (u t) x‖) := by ring
      _ ≤ (1 / Real.sqrt k_m) * (psi k₀ t x * e x) + t * e x := add_le_add hterm1 hterm2
  have hpsi_le_r₀ : ∫ x in S₃, psi k₀ t x * e x ≤
      ∫ x in {x : E2 | r₀ ≤ ‖x‖}, psi k₀ t x * e x :=
    setIntegral_mono_set hint_psi.integrableOn
      (ae_of_all _ fun x ↦ mul_nonneg (psi_pos k₀ t x).le (energyDensity_nonneg (hK1.nonneg x)))
      (Eventually.of_forall fun x (hx : Real.sqrt k₀ * t ≤ ‖x‖) ↦
        ((lt_trans hR hR_lt_cone).trans_le hx).le)
  have hpsi_bound : (1 / Real.sqrt k_m) * ∫ x in S₃, psi k₀ t x * e x ≤
      ((1 + r₀) / Real.sqrt k_m) * ∫ x, (1 + ‖x‖) * energyDensity K u₀ u₁ x :=
    (mul_le_mul_of_nonneg_left
      (hpsi_le_r₀.trans (lemma2_6_weighted_energy_explicit hbc hK1 hK3 hinit hcauchy ht_nn))
      (by positivity : 0 ≤ 1 / Real.sqrt k_m)).trans_eq (by ring)
  have hsplit_et : (t * ∫ x in S₂, e x) + t * ∫ x in S₃, e x =
      t * ∫ x in {x : E2 | R ≤ ‖x‖}, e x := by rw [← mul_add, hsplit_e]
  dsimp only [f, e] at hsplit_f hsplit_et hI₁ hI₂ hI₃ hpsi_bound
  linarith [hsplit_f, hsplit_et, hI₁, hI₂, hI₃, hpsi_bound]

/-- **Lemma 3.3** — existential constant `C_{r₀} > 0` independent of
`L, u₀, u₁, u, R, t`. -/
theorem lemma3_3_radial_term {K : E2 → ℝ} {k_m k₀ r₀ : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hK3 : HasK3 K k₀ r₀) :
    ∃ C_r0 > 0, ∀ {L : ℝ} {u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ},
      HasInitialData L u₀ u₁ → IsClassicalWaveCauchy K u₀ u₁ u →
        ∀ {R t : ℝ}, r₀ < R → R / Real.sqrt k₀ < t →
          ∫ x, |timeDeriv u t x * ⟪x, ∇ (u t) x⟫_ℝ| ≤
            (R / Real.sqrt k_m) * localEnergy K u R t +
              ((C_r0 / Real.sqrt k_m) * ∫ x, (1 + ‖x‖) * energyDensity K u₀ u₁ x) +
              t * ∫ x in {x : E2 | R ≤ ‖x‖}, energyDensity K (u t) (timeDeriv u t) x :=
  ⟨1 + r₀, by linarith [(hasK3_iff K k₀ r₀).mp hK3 |>.1],
    fun {_ _ _ _} hinit hcauchy {_ _} hR ht ↦
      lemma3_3_radial_term_explicit hbc hK1 hK3 hinit hcauchy hR ht⟩

end Section3Estimates

section GeneralizedAndDecayTheorems

/-- Equation `\eqref{4-1}`: fundamental local energy integral inequality under `(K-4)`. -/
theorem ineq_4_1 {K : E2 → ℝ} {k_m k₀ r₀ γ₀ L : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hK3 : HasK3 K k₀ r₀) (hK4 : HasK4 K γ₀)
    {u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ}
    (hinit : HasInitialData L u₀ u₁) (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u)
    {R : ℝ} (hR : r₀ < R) :
    ∃ T₁ B₀ B₁ : ℝ,
      Real.exp 1 ≤ T₁ ∧ R / Real.sqrt k_m + 1 ≤ T₁ ∧ R / Real.sqrt k₀ < T₁ ∧
      0 ≤ B₀ ∧ 0 ≤ B₁ ∧
      ∀ t, T₁ ≤ t →
        (t - R / Real.sqrt k_m) * localEnergy K u R t ≤
          B₀ + B₁ * Real.sqrt (Real.log t) + γ₀ * ∫ s in (0 : ℝ)..t, localEnergy K u R s := by
  have hk_pos : 0 < k_m := (hasK1_iff K k_m).mp hK1 |>.1
  have hr₀_pos : 0 < r₀ := (hasK3_iff K k₀ r₀).mp hK3 |>.1
  have hk₀_pos : 0 < k₀ := hK1.k0_pos hK3
  have hL_pos : 0 < L := (hasInitialData_iff L u₀ u₁).mp hinit |>.1
  obtain ⟨T₀, C₃, _, hC₃, h32⟩ := lemma3_2_cross_term hbc hK1 hL_pos
  let T₁ : ℝ :=
    max T₀ (max (Real.exp 1) (max (R / Real.sqrt k_m + 1) (R / Real.sqrt k₀ + 1)))
  let B₀ : ℝ := max (morawetzJ0 u₀ u₁ +
    ((1 + r₀) / Real.sqrt k_m) * ∫ x, (1 + ‖x‖) * energyDensity K u₀ u₁ x) 0
  let B₁ : ℝ := C₃ * Real.sqrt (totalEnergy K u 0) * (l2Norm u₀ + linfNorm u₁ + l1Norm u₁)
  have hB₁_nn : 0 ≤ B₁ := by
    have ⟨_, _, hu₁_cd, _, hsupp_u1⟩ := (hasInitialData_iff L u₀ u₁).mp hinit
    have h1 := l2Norm_nonneg u₀
    have h2 := linfNorm_nonneg
      (bddAbove_abs_of_continuous_support_subset hu₁_cd.continuous hsupp_u1)
    have h3 := l1Norm_nonneg u₁
    positivity
  refine ⟨T₁, B₀, B₁, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    lt_of_lt_of_le (lt_add_one _)
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    le_max_right _ _, hB₁_nn, ?_⟩
  intro t ht
  have he_le : Real.exp 1 ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have hcone_lt : R / Real.sqrt k₀ < t := lt_of_lt_of_le (lt_add_one _)
    (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ht)
  have ht_nn : 0 ≤ t := (Real.exp_pos 1).le.trans he_le
  have hmor := lemma2_1_morawetz hbc hK1 hinit hcauchy ht_nn
  have hsplit := totalEnergy_eq_localEnergy_add_exterior hbc hK1 hinit hcauchy R ht_nn
  have h32_t := h32 hinit hcauchy t ((le_max_left _ _).trans ht)
  have h33_t := lemma3_3_radial_term_explicit hbc hK1 hK3 hinit hcauchy hR hcone_lt
  have hcross_abs : -((1 / 2 : ℝ) * ∫ x, timeDeriv u t x * u t x) ≤
      B₁ * Real.sqrt (Real.log t) := by
    have hnorm : |∫ x, timeDeriv u t x * u t x| ≤ ∫ x, |timeDeriv u t x * u t x| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x ↦ timeDeriv u t x * u t x)
    have hhalf : -((1 / 2 : ℝ) * ∫ x, timeDeriv u t x * u t x) ≤
        (1 / 2 : ℝ) * ∫ x, |timeDeriv u t x * u t x| := by
      have := neg_le_abs (∫ x, timeDeriv u t x * u t x); linarith
    have hint_nn : 0 ≤ ∫ x, |timeDeriv u t x * u t x| := integral_nonneg fun _ ↦ abs_nonneg _
    linarith [h32_t]
  have hrad_abs : -∫ x, timeDeriv u t x * ⟪x, ∇ (u t) x⟫_ℝ ≤
      (R / Real.sqrt k_m) * localEnergy K u R t +
        (((1 + r₀) / Real.sqrt k_m) * ∫ x, (1 + ‖x‖) * energyDensity K u₀ u₁ x) +
        t * ∫ x in {x : E2 | R ≤ ‖x‖}, energyDensity K (u t) (timeDeriv u t) x := by
    have hnorm : |∫ x, timeDeriv u t x * ⟪x, ∇ (u t) x⟫_ℝ| ≤
        ∫ x, |timeDeriv u t x * ⟪x, ∇ (u t) x⟫_ℝ| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x ↦ timeDeriv u t x * ⟪x, ∇ (u t) x⟫_ℝ)
    have := neg_le_abs (∫ x, timeDeriv u t x * ⟪x, ∇ (u t) x⟫_ℝ); linarith [h33_t]
  have hK4_int : (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ∫ x, ⟪x, ∇ K x⟫_ℝ * ‖∇ (u s) x‖ ^ 2 ≤
      γ₀ * ∫ s in (0 : ℝ)..t, localEnergy K u R s := by
    have hK_cd : ContDiff ℝ 1 K := (isBC1_iff K).mp hbc |>.1
    have hu := hcauchy.toSolution.contDiff
    have hgrad1 := contDiff_uncurry_gradient (n := 1) hu
    have hc0 : 0 < supWaveSpeed K := supWaveSpeed_pos hK1 hbc
    let R_s : ℝ := L + supWaveSpeed K * t
    have hcont_left : ContinuousOn (fun s ↦ ∫ x, ⟪x, ∇ K x⟫_ℝ * ‖∇ (u s) x‖ ^ 2) (Icc 0 t) := by
      have hcont_unc : Continuous (Function.uncurry fun s x ↦ ⟪x, ∇ K x⟫_ℝ * ‖∇ (u s) x‖ ^ 2) :=
        ((continuous_snd : Continuous (Prod.snd : ℝ × E2 → E2)).inner
          ((hK_cd.continuous_gradient one_ne_zero).comp continuous_snd)).mul
          (hgrad1.continuous.norm.pow 2)
      rw [show (fun s ↦ ∫ x, ⟪x, ∇ K x⟫_ℝ * ‖∇ (u s) x‖ ^ 2) =
          fun s ↦ ∫ x in univ, ⟪x, ∇ K x⟫_ℝ * ‖∇ (u s) x‖ ^ 2
        from funext fun _ ↦ setIntegral_univ.symm]
      obtain ⟨M, hM⟩ := ((isCompact_Icc (a := 0) (b := t)).prod
        (isCompact_closedBall (0 : E2) R_s)).exists_bound_of_continuousOn hcont_unc.continuousOn
      let bound : E2 → ℝ := (closedBall (0 : E2) R_s).indicator (fun _ ↦ max M 0)
      refine continuousOn_of_dominated (bound := bound)
        (fun _ _ ↦ (hcont_unc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun s hs ↦ Filter.Eventually.of_forall fun x ↦ ?_)
        ((integrable_indicator_iff measurableSet_closedBall).mpr
          (integrableOn_const (hs := measure_closedBall_lt_top.ne))).restrict
        (Filter.Eventually.of_forall fun _ ↦
          (hcont_unc.comp (continuous_id.prodMk continuous_const)).continuousOn)
      by_cases hx : x ∈ closedBall (0 : E2) R_s
      · simpa [bound, hx] using (hM (s, x) ⟨hs, hx⟩).trans (le_max_left M 0)
      · have h0 : ∇ (u s) x = 0 := Function.notMem_support.mp fun h ↦
          hx ((support_gradient_subset hbc hK1 hinit hcauchy hs.1).trans
            (closedBall_subset_closedBall (by nlinarith [hc0, hs.2])) h)
        simp [bound, hx, h0]
    have hpt_s : ∀ s ∈ Icc 0 t,
        (1 / 2 : ℝ) * ∫ x, ⟪x, ∇ K x⟫_ℝ * ‖∇ (u s) x‖ ^ 2 ≤ γ₀ * localEnergy K u R s := by
      intro s hs
      have hint_L : Integrable (fun x ↦ ⟪x, ∇ K x⟫_ℝ * ‖∇ (u s) x‖ ^ 2) :=
        ((continuous_id.inner (hK_cd.continuous_gradient one_ne_zero)).mul
          (((contDiff_slice hu s).of_le one_le_two).continuous_gradient
            one_ne_zero |>.norm.pow 2)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact
            (isCompact_closedBall 0 (L + supWaveSpeed K * s)) fun x hx ↦
              support_gradient_subset hbc hK1 hinit hcauchy hs.1
                (Function.mem_support.mpr fun h0 ↦ hx (by simp [h0])))
      have hball_eq : ∫ x, ⟪x, ∇ K x⟫_ℝ * ‖∇ (u s) x‖ ^ 2 =
          ∫ x in closedBall (0 : E2) R, ⟪x, ∇ K x⟫_ℝ * ‖∇ (u s) x‖ ^ 2 := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
        rw [mem_closedBall_zero_iff, not_le] at hx
        rw [hK3.gradient_eq_zero (lt_trans hR hx), inner_zero_right, zero_mul]
      have hint_e_ball : IntegrableOn
          (fun x ↦ 2 * γ₀ * energyDensity K (u s) (timeDeriv u s) x) (closedBall (0 : E2) R) :=
        ((integrable_energyDensity hbc hK1 hinit hcauchy hs.1).const_mul (2 * γ₀)).integrableOn
      have hmono := setIntegral_mono_on hint_L.integrableOn hint_e_ball measurableSet_closedBall
        fun x _ ↦ by
          have h1 : ⟪x, ∇ K x⟫_ℝ * ‖∇ (u s) x‖ ^ 2 ≤ γ₀ * K x * ‖∇ (u s) x‖ ^ 2 := by
            have := mul_le_mul_of_nonneg_right ((hasK4_iff K γ₀).mp hK4 |>.2.2 x)
              (sq_nonneg (‖∇ (u s) x‖)); linarith
          have h2 : γ₀ * K x * ‖∇ (u s) x‖ ^ 2 ≤
              2 * γ₀ * energyDensity K (u s) (timeDeriv u s) x := by
            rw [energyDensity_def]
            have := mul_nonneg ((hasK4_iff K γ₀).mp hK4 |>.1) (sq_nonneg (timeDeriv u s x))
            linarith
          exact h1.trans h2
      rw [hball_eq]; rw [integral_const_mul, ← localEnergy_def] at hmono; linarith
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht_nn
      ((continuousOn_const.mul hcont_left).intervalIntegrable_of_Icc ht_nn)
      (((localEnergy_continuous hK_cd.continuous hu R).continuousOn.const_mul
        γ₀).intervalIntegrable_of_Icc ht_nn) hpt_s
  have hB₀_le : morawetzJ0 u₀ u₁ +
      ((1 + r₀) / Real.sqrt k_m) * ∫ x, (1 + ‖x‖) * energyDensity K u₀ u₁ x ≤ B₀ :=
    le_max_left _ _
  have hsplit_t : t * totalEnergy K u t = t * localEnergy K u R t +
      t * ∫ x in {x : E2 | R ≤ ‖x‖}, energyDensity K (u t) (timeDeriv u t) x := by
    rw [hsplit]; ring
  have hmor_rearr : t * localEnergy K u R t =
      morawetzJ0 u₀ u₁ +
        ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ∫ x, ⟪x, ∇ K x⟫_ℝ * ‖∇ (u s) x‖ ^ 2) -
        ((1 / 2 : ℝ) * ∫ x, timeDeriv u t x * u t x) -
        (∫ x, timeDeriv u t x * ⟪x, ∇ (u t) x⟫_ℝ) -
        t * ∫ x in {x : E2 | R ≤ ‖x‖}, energyDensity K (u t) (timeDeriv u t) x := by
    calc t * localEnergy K u R t
        = ((t * localEnergy K u R t +
            t * ∫ x in {x : E2 | R ≤ ‖x‖}, energyDensity K (u t) (timeDeriv u t) x) +
            ((1 / 2 : ℝ) * ∫ x, timeDeriv u t x * u t x) +
            ∫ x, timeDeriv u t x * ⟪x, ∇ (u t) x⟫_ℝ) -
            ((1 / 2 : ℝ) * ∫ x, timeDeriv u t x * u t x) -
            (∫ x, timeDeriv u t x * ⟪x, ∇ (u t) x⟫_ℝ) -
            t * ∫ x in {x : E2 | R ≤ ‖x‖}, energyDensity K (u t) (timeDeriv u t) x := by ring
      _ = _ := by rw [← hsplit_t, hmor]
  rw [sub_mul, hmor_rearr]
  linarith [hcross_abs, hrad_abs, hK4_int, hB₀_le]

/-- Equation `\eqref{5-1}`: local energy integral inequality under the Lipschitz gradient
condition `(K-5)`. -/
theorem ineq_5_1 {K : E2 → ℝ} {k_m k₀ r₀ L : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hK3 : HasK3 K k₀ r₀) (hK5 : HasK5 K k_m r₀)
    {u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ}
    (hinit : HasInitialData L u₀ u₁) (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u)
    {R : ℝ} (hR : r₀ < R) :
    ∃ T₁ B₀ B₁ : ℝ,
      Real.exp 1 ≤ T₁ ∧ R / Real.sqrt k_m + 1 ≤ T₁ ∧ R / Real.sqrt k₀ < T₁ ∧
      0 ≤ B₀ ∧ 0 ≤ B₁ ∧
      ∀ t, T₁ ≤ t →
        (t - R / Real.sqrt k_m) * localEnergy K u R t ≤
          B₀ + B₁ * Real.sqrt (Real.log t) +
            eta0 K k_m r₀ * ∫ s in (0 : ℝ)..t, localEnergy K u R s :=
  ineq_4_1 hbc hK1 hK3 (hasK4_of_hasK5 hK1 hK3 hK5) hinit hcauchy hR

/-- **Theorem 1.1**, explicit constants:
`E_{u,R}(t) ≤ C t⁻¹ √(log t)` for `t ≥ T > 1`. -/
theorem theorem1_1_explicit {K : E2 → ℝ} {k_m k₀ r₀ L : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hK2 : HasK2 K) (hK3 : HasK3 K k₀ r₀)
    {u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ}
    (hinit : HasInitialData L u₀ u₁) (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u)
    {R : ℝ} (hR : r₀ < R) :
    ∃ T C : ℝ, 1 < T ∧ 0 < C ∧
      ∀ t, T ≤ t → localEnergy K u R t ≤ C * (t⁻¹ * Real.sqrt (Real.log t)) := by
  obtain ⟨T₁, B₀, B₁, he_le, _, _, hB₀, hB₁, hineq⟩ :=
    ineq_4_1 hbc hK1 hK3 (hasK4_of_hasK2 hK2) hinit hcauchy hR
  let a : ℝ := R / Real.sqrt k_m
  refine ⟨max T₁ (2 * a), max (2 * (B₀ + B₁)) 1,
    lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) (he_le.trans (le_max_left _ _)),
    lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro t ht
  have hT₁_le : T₁ ≤ t := (le_max_left _ _).trans ht
  have h2a_le : 2 * a ≤ t := (le_max_right _ _).trans ht
  have he_t : Real.exp 1 ≤ t := he_le.trans hT₁_le
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) he_t
  have hsqrt_log_ge1 : 1 ≤ Real.sqrt (Real.log t) :=
    Real.one_le_sqrt.mpr (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he_t)
  have h41 := hineq t hT₁_le
  rw [zero_mul, add_zero] at h41
  have hlhs : (t / 2) * localEnergy K u R t ≤ (t - a) * localEnergy K u R t :=
    mul_le_mul_of_nonneg_right (by linarith) (localEnergy_nonneg hK1.nonneg u R t)
  have hrhs : B₀ + B₁ * Real.sqrt (Real.log t) ≤ (B₀ + B₁) * Real.sqrt (Real.log t) := by
    linarith [le_mul_of_one_le_right hB₀ hsqrt_log_ge1]
  have hstep : (t / 2) * localEnergy K u R t ≤ (B₀ + B₁) * Real.sqrt (Real.log t) :=
    hlhs.trans (h41.trans hrhs)
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have hmul : localEnergy K u R t ≤ (2 * (B₀ + B₁)) * (t⁻¹ * Real.sqrt (Real.log t)) := by
    have h2 := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ 2 * t⁻¹)
    have hid1 : (2 * t⁻¹) * ((t / 2) * localEnergy K u R t) = localEnergy K u R t := by field_simp
    have hid2 : (2 * t⁻¹) * ((B₀ + B₁) * Real.sqrt (Real.log t)) =
        (2 * (B₀ + B₁)) * (t⁻¹ * Real.sqrt (Real.log t)) := by ring
    linarith
  exact hmul.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- **Theorem 1.1**, Big-O asymptotic decay:
`E_{u,R}(t) = O(t⁻¹ √(log t))` as `t → ∞`. -/
theorem theorem1_1_local_energy_decay {K : E2 → ℝ} {k_m k₀ r₀ L : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hK2 : HasK2 K) (hK3 : HasK3 K k₀ r₀)
    {u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ}
    (hinit : HasInitialData L u₀ u₁) (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u)
    {R : ℝ} (hR : r₀ < R) :
    (fun t ↦ localEnergy K u R t) =O[atTop] (fun t ↦ t⁻¹ * Real.sqrt (Real.log t)) := by
  obtain ⟨T, C, hT, _, hbound⟩ := theorem1_1_explicit hbc hK1 hK2 hK3 hinit hcauchy hR
  refine Asymptotics.IsBigO.of_bound C (eventually_atTop.mpr ⟨T, fun t ht ↦ ?_⟩)
  have ht_pos : 0 < t := lt_of_lt_of_le (lt_trans zero_lt_one hT) ht
  rw [Real.norm_of_nonneg (localEnergy_nonneg hK1.nonneg u R t),
    Real.norm_of_nonneg (by positivity)]
  exact hbound t ht

private lemma gronwall_rpow_decay {E : ℝ → ℝ} {a γ₀ T₁ B₀ B₁ : ℝ}
    (hE_cont : Continuous E) (hE_nn : ∀ s, 0 ≤ E s)
    (hγ₀_pos : 0 < γ₀) (hγ₀_lt : γ₀ < 1)
    (he_le : Real.exp 1 ≤ T₁) (ha1_le : a + 1 ≤ T₁)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hineq : ∀ t, T₁ ≤ t →
      (t - a) * E t ≤ B₀ + B₁ * Real.sqrt (Real.log t) + γ₀ * ∫ s in (0 : ℝ)..t, E s) :
    ∃ T C : ℝ, 1 < T ∧ 0 < C ∧
      ∀ t, T ≤ t → E t ≤ C * (t ^ (γ₀ - 1) * Real.sqrt (Real.log t)) := by
  let t₀ : ℝ := max T₁ (2 * a)
  have ht₀_ge_T₁ : T₁ ≤ t₀ := le_max_left _ _
  have ht₀_ge_2a : 2 * a ≤ t₀ := le_max_right _ _
  have he_le_t₀ : Real.exp 1 ≤ t₀ := he_le.trans ht₀_ge_T₁
  have ha1_le_t₀ : a + 1 ≤ t₀ := ha1_le.trans ht₀_ge_T₁
  have ht₀_gt1 : 1 < t₀ := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) he_le_t₀
  have ht₀_sub_a_ge1 : 1 ≤ t₀ - a := by linarith
  have ht₀_sub_a_pos : 0 < t₀ - a := by linarith
  let I : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, E r
  let w : ℝ → ℝ := fun s ↦ (s - a) ^ (-γ₀) * I s
  have hI_deriv : ∀ s : ℝ, HasDerivAt I (E s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hE_cont.intervalIntegrable 0 s)
      hE_cont.stronglyMeasurable.stronglyMeasurableAtFilter hE_cont.continuousAt
  have hI_cont : Continuous I := continuous_iff_continuousAt.mpr fun s ↦ (hI_deriv s).continuousAt
  let C' : ℝ := (B₀ + B₁) + γ₀ * w t₀ + (B₀ + B₁) * (t₀ - a) ^ (-γ₀)
  let C : ℝ := max (C' * (2 : ℝ) ^ (1 - γ₀)) 1
  have hw_t₀_nn : 0 ≤ w t₀ := mul_nonneg (Real.rpow_nonneg ht₀_sub_a_pos.le _)
    (intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ hE_nn s)
  have hC'_nn : 0 ≤ C' := by positivity
  refine ⟨t₀, C, ht₀_gt1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro t ht
  have hT₁_le_t : T₁ ≤ t := ht₀_ge_T₁.trans ht
  have he_le_t : Real.exp 1 ≤ t := he_le_t₀.trans ht
  have ht_pos : 0 < t := lt_trans zero_lt_one (lt_of_lt_of_le ht₀_gt1 ht)
  have hsub_a_ge1 : 1 ≤ t - a := by linarith [ht₀_sub_a_ge1]
  have hsub_a_pos : 0 < t - a := by linarith
  have hsqrt_log_ge1 : 1 ≤ Real.sqrt (Real.log t) :=
    Real.one_le_sqrt.mpr (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he_le_t)
  have hsqrt_log_nn : 0 ≤ Real.sqrt (Real.log t) := Real.sqrt_nonneg _
  have hw_deriv : ∀ s ∈ Icc t₀ t,
      HasDerivAt w ((-γ₀ * (s - a) ^ (-γ₀ - 1)) * I s + (s - a) ^ (-γ₀) * E s) s := fun s hs ↦ by
    have hsa : 0 < s - a := by linarith [hs.1, ht₀_sub_a_pos]
    exact ((((hasDerivAt_id s).sub_const a).rpow_const (Or.inl hsa.ne')).congr_deriv
      (by simp)).mul (hI_deriv s)
  have hw_deriv_le : ∀ s ∈ Icc t₀ t,
      (-γ₀ * (s - a) ^ (-γ₀ - 1)) * I s + (s - a) ^ (-γ₀) * E s ≤
        (B₀ + B₁ * Real.sqrt (Real.log t)) * (s - a) ^ (-γ₀ - 1) := fun s hs ↦ by
    have hsa : 0 < s - a := by linarith [hs.1, ht₀_sub_a_pos]
    have hs_pos : 0 < s := lt_trans zero_lt_one (lt_of_lt_of_le ht₀_gt1 hs.1)
    have hpow_eq : (s - a) ^ (-γ₀) = (s - a) ^ (-γ₀ - 1) * (s - a) := by
      calc (s - a) ^ (-γ₀) = (s - a) ^ ((-γ₀ - 1) + 1) := by ring_nf
        _ = (s - a) ^ (-γ₀ - 1) * (s - a) := by rw [Real.rpow_add hsa (-γ₀ - 1) 1, Real.rpow_one]
    have hlhs_eq : (-γ₀ * (s - a) ^ (-γ₀ - 1)) * I s + (s - a) ^ (-γ₀) * E s =
        (s - a) ^ (-γ₀ - 1) * ((s - a) * E s - γ₀ * I s) := by rw [hpow_eq]; ring
    have h41_s : (s - a) * E s - γ₀ * I s ≤ B₀ + B₁ * Real.sqrt (Real.log t) := by
      have h41 := hineq s (ht₀_ge_T₁.trans hs.1)
      have hB₁_mono := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (Real.log_le_log hs_pos hs.2)) hB₁
      change (s - a) * E s ≤ B₀ + B₁ * Real.sqrt (Real.log s) + γ₀ * I s at h41
      linarith
    rw [hlhs_eq]
    exact (mul_le_mul_of_nonneg_left h41_s (Real.rpow_nonneg hsa.le _)).trans_eq (by ring)
  have hsub_cont : ContinuousOn (fun s : ℝ ↦ s - a) (Icc t₀ t) :=
    (continuous_sub_right a).continuousOn
  have hp1_cont : ContinuousOn (fun s ↦ (s - a) ^ (-γ₀ - 1)) (Icc t₀ t) :=
    hsub_cont.rpow_const fun s hs ↦ Or.inl (by linarith [hs.1, ht₀_sub_a_pos])
  have hw'_cont : ContinuousOn
      (fun s ↦ (-γ₀ * (s - a) ^ (-γ₀ - 1)) * I s + (s - a) ^ (-γ₀) * E s) (Icc t₀ t) :=
    ((continuousOn_const.mul hp1_cont).mul hI_cont.continuousOn).add
      ((hsub_cont.rpow_const fun s hs ↦ Or.inl (by linarith [hs.1, ht₀_sub_a_pos])).mul
        hE_cont.continuousOn)
  have hw_int_le : w t - w t₀ ≤
      (B₀ + B₁ * Real.sqrt (Real.log t)) * ∫ s in t₀..t, (s - a) ^ (-γ₀ - 1) := by
    have hw_ftc : w t - w t₀ =
        ∫ s in t₀..t, ((-γ₀ * (s - a) ^ (-γ₀ - 1)) * I s + (s - a) ^ (-γ₀) * E s) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hw_deriv s (Set.uIcc_of_le ht ▸ hs))
        (hw'_cont.intervalIntegrable_of_Icc ht)).symm
    rw [hw_ftc, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht (hw'_cont.intervalIntegrable_of_Icc ht)
      ((continuousOn_const.mul hp1_cont).intervalIntegrable_of_Icc ht) hw_deriv_le
  have hint_pow : ∫ s in t₀..t, (s - a) ^ (-γ₀ - 1) ≤ γ₀⁻¹ * (t₀ - a) ^ (-γ₀) := by
    let G : ℝ → ℝ := fun s ↦ (-γ₀)⁻¹ * (s - a) ^ (-γ₀)
    have hG : ∀ s ∈ Set.uIcc t₀ t, HasDerivAt G ((s - a) ^ (-γ₀ - 1)) s := fun s hs ↦ by
      rw [Set.uIcc_of_le ht] at hs
      have hsa : 0 < s - a := by linarith [hs.1, ht₀_sub_a_pos]
      have hpow : HasDerivAt (fun r ↦ (r - a) ^ (-γ₀)) (-γ₀ * (s - a) ^ (-γ₀ - 1)) s :=
        (((hasDerivAt_id s).sub_const a).rpow_const (Or.inl hsa.ne')).congr_deriv (by simp)
      have hγne : γ₀ ≠ 0 := hγ₀_pos.ne'
      exact (hpow.const_mul ((-γ₀)⁻¹)).congr_deriv (by field_simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hp1_cont.intervalIntegrable_of_Icc ht),
      show G t - G t₀ = γ₀⁻¹ * ((t₀ - a) ^ (-γ₀) - (t - a) ^ (-γ₀)) by dsimp only [G]; ring]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg hsub_a_pos.le _))
      (inv_nonneg.mpr hγ₀_pos.le)
  have hwt_bound :
      w t ≤ w t₀ + (B₀ + B₁ * Real.sqrt (Real.log t)) * (γ₀⁻¹ * (t₀ - a) ^ (-γ₀)) := by
    have h1 := mul_le_mul_of_nonneg_left hint_pow
      (by positivity : 0 ≤ B₀ + B₁ * Real.sqrt (Real.log t))
    linarith
  have hI_bound : I t ≤ (t - a) ^ γ₀ * w t₀ +
      (B₀ + B₁ * Real.sqrt (Real.log t)) * (γ₀⁻¹ * (t₀ - a) ^ (-γ₀) * (t - a) ^ γ₀) := by
    have hpow_mul : (t - a) ^ γ₀ * w t = I t := by
      dsimp only [w]
      rw [← mul_assoc, ← Real.rpow_add hsub_a_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    linarith [mul_le_mul_of_nonneg_left hwt_bound (Real.rpow_nonneg hsub_a_pos.le γ₀)]
  have h41_t := hineq t hT₁_le_t
  have hγ_inv : γ₀ * ((B₀ + B₁ * Real.sqrt (Real.log t)) *
      (γ₀⁻¹ * (t₀ - a) ^ (-γ₀) * (t - a) ^ γ₀)) =
      (B₀ + B₁ * Real.sqrt (Real.log t)) * (t₀ - a) ^ (-γ₀) * (t - a) ^ γ₀ := by
    have hγne : γ₀ ≠ 0 := hγ₀_pos.ne'; field_simp
  have hmul_sub : (t - a) * E t ≤ (B₀ + B₁ * Real.sqrt (Real.log t)) + γ₀ * w t₀ * (t - a) ^ γ₀ +
      (B₀ + B₁ * Real.sqrt (Real.log t)) * (t₀ - a) ^ (-γ₀) * (t - a) ^ γ₀ := by
    have h1 := mul_le_mul_of_nonneg_left hI_bound hγ₀_pos.le
    rw [mul_add, hγ_inv] at h1
    change (t - a) * E t ≤ B₀ + B₁ * Real.sqrt (Real.log t) + γ₀ * I t at h41_t
    linarith
  have hBB : B₀ + B₁ * Real.sqrt (Real.log t) ≤ (B₀ + B₁) * Real.sqrt (Real.log t) := by
    linarith [le_mul_of_one_le_right hB₀ hsqrt_log_ge1]
  have hsub_inv_le : (t - a)⁻¹ ≤ (t - a) ^ (γ₀ - 1) := by
    rw [← Real.rpow_neg_one (t - a)]
    exact Real.rpow_le_rpow_of_exponent_le hsub_a_ge1 (by linarith)
  have hsub_mul_inv : (t - a) ^ γ₀ * (t - a)⁻¹ = (t - a) ^ (γ₀ - 1) := by
    rw [← Real.rpow_neg_one (t - a), ← Real.rpow_add hsub_a_pos]; ring_nf
  have hEt_sub : E t ≤ C' * (t - a) ^ (γ₀ - 1) * Real.sqrt (Real.log t) := by
    have h1 : E t = (t - a)⁻¹ * ((t - a) * E t) := by
      have hne : t - a ≠ 0 := hsub_a_pos.ne'; field_simp
    have hmid : γ₀ * w t₀ * (t - a) ^ γ₀ ≤ γ₀ * w t₀ * (t - a) ^ γ₀ * Real.sqrt (Real.log t) :=
      le_mul_of_one_le_right (mul_nonneg (mul_nonneg hγ₀_pos.le hw_t₀_nn)
        (Real.rpow_nonneg hsub_a_pos.le _)) hsqrt_log_ge1
    have hlast : (B₀ + B₁ * Real.sqrt (Real.log t)) * (t₀ - a) ^ (-γ₀) * (t - a) ^ γ₀ ≤
        (B₀ + B₁) * (t₀ - a) ^ (-γ₀) * (t - a) ^ γ₀ * Real.sqrt (Real.log t) := by
      have h' := mul_le_mul_of_nonneg_right hBB
        (mul_nonneg (Real.rpow_nonneg ht₀_sub_a_pos.le (-γ₀)) (Real.rpow_nonneg hsub_a_pos.le γ₀))
      linarith
    have hcomb : (t - a) * E t ≤ ((B₀ + B₁) + γ₀ * w t₀ * (t - a) ^ γ₀ +
        (B₀ + B₁) * (t₀ - a) ^ (-γ₀) * (t - a) ^ γ₀) * Real.sqrt (Real.log t) := by
      linarith [hmul_sub, hBB, hmid, hlast]
    have h2 := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hsub_a_pos.le)
    have h3 : (t - a)⁻¹ * (((B₀ + B₁) + γ₀ * w t₀ * (t - a) ^ γ₀ +
          (B₀ + B₁) * (t₀ - a) ^ (-γ₀) * (t - a) ^ γ₀) * Real.sqrt (Real.log t)) =
        ((B₀ + B₁) * (t - a)⁻¹ + γ₀ * w t₀ * ((t - a) ^ γ₀ * (t - a)⁻¹) +
          (B₀ + B₁) * (t₀ - a) ^ (-γ₀) * ((t - a) ^ γ₀ * (t - a)⁻¹)) *
          Real.sqrt (Real.log t) := by ring
    rw [h3, hsub_mul_inv] at h2
    have h4 : ((B₀ + B₁) * (t - a)⁻¹ + γ₀ * w t₀ * (t - a) ^ (γ₀ - 1) +
          (B₀ + B₁) * (t₀ - a) ^ (-γ₀) * (t - a) ^ (γ₀ - 1)) * Real.sqrt (Real.log t) ≤
        C' * (t - a) ^ (γ₀ - 1) * Real.sqrt (Real.log t) := by
      refine mul_le_mul_of_nonneg_right ?_ hsqrt_log_nn
      have hB_inv := mul_le_mul_of_nonneg_left hsub_inv_le (add_nonneg hB₀ hB₁)
      have hC'_eq : C' * (t - a) ^ (γ₀ - 1) = (B₀ + B₁) * (t - a) ^ (γ₀ - 1) +
          γ₀ * w t₀ * (t - a) ^ (γ₀ - 1) +
          (B₀ + B₁) * (t₀ - a) ^ (-γ₀) * (t - a) ^ (γ₀ - 1) := by dsimp only [C']; ring
      linarith
    exact h1.symm ▸ (h2.trans h4)
  have hhalf_pow : (t - a) ^ (γ₀ - 1) ≤ (2 : ℝ) ^ (1 - γ₀) * t ^ (γ₀ - 1) := by
    have h2a_t : 2 * a ≤ t := ht₀_ge_2a.trans ht
    have h1 : (t - a) ^ (γ₀ - 1) ≤ (t / 2) ^ (γ₀ - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    refine h1.trans_eq ?_
    rw [div_eq_mul_inv, Real.mul_rpow ht_pos.le (by norm_num),
      Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  have hstep1 : E t ≤ (C' * (2 : ℝ) ^ (1 - γ₀)) * (t ^ (γ₀ - 1) * Real.sqrt (Real.log t)) := by
    linarith [hEt_sub, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf_pow hC'_nn)
      hsqrt_log_nn]
  exact hstep1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (mul_nonneg (Real.rpow_nonneg ht_pos.le _) hsqrt_log_nn))

/-- **Theorem 4.1**, explicit constants:
`E_{u,R}(t) ≤ C t^{γ₀ - 1} √(log t)` for `t ≥ T > 1` under `(K-4)`. -/
theorem theorem4_1_explicit {K : E2 → ℝ} {k_m k₀ r₀ γ₀ L : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hK3 : HasK3 K k₀ r₀) (hK4 : HasK4 K γ₀)
    {u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ}
    (hinit : HasInitialData L u₀ u₁) (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u)
    {R : ℝ} (hR : r₀ < R) :
    ∃ T C : ℝ, 1 < T ∧ 0 < C ∧
      ∀ t, T ≤ t → localEnergy K u R t ≤ C * (t ^ (γ₀ - 1) * Real.sqrt (Real.log t)) := by
  obtain ⟨hγ₀_nn, hγ₀_lt, hK4_grad⟩ := (hasK4_iff K γ₀).mp hK4
  rcases eq_or_lt_of_le hγ₀_nn with rfl | hγ₀_pos
  · have hK2 : HasK2 K := (hasK2_iff K).mpr fun x ↦ by simpa using hK4_grad x
    obtain ⟨T, C, hT, hC, hbd⟩ := theorem1_1_explicit hbc hK1 hK2 hK3 hinit hcauchy hR
    exact ⟨T, C, hT, hC, fun t ht ↦ by simpa [Real.rpow_neg_one] using hbd t ht⟩
  obtain ⟨T₁, B₀, B₁, he_le, ha1_le, _, hB₀, hB₁, hineq⟩ :=
    ineq_4_1 hbc hK1 hK3 hK4 hinit hcauchy hR
  exact gronwall_rpow_decay
    (localEnergy_continuous ((isBC1_iff K).mp hbc).1.continuous hcauchy.toSolution.contDiff R)
    (fun s ↦ localEnergy_nonneg hK1.nonneg u R s) hγ₀_pos hγ₀_lt he_le ha1_le hB₀ hB₁ hineq

/-- **Theorem 4.1**, Big-O asymptotic decay:
`E_{u,R}(t) = O(t^{γ₀ - 1} √(log t))` as `t → ∞` under `(K-4)`. -/
theorem theorem4_1_local_energy_decay {K : E2 → ℝ} {k_m k₀ r₀ γ₀ L : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hK3 : HasK3 K k₀ r₀) (hK4 : HasK4 K γ₀)
    {u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ}
    (hinit : HasInitialData L u₀ u₁) (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u)
    {R : ℝ} (hR : r₀ < R) :
    (fun t ↦ localEnergy K u R t) =O[atTop] (fun t ↦ t ^ (γ₀ - 1) * Real.sqrt (Real.log t)) := by
  obtain ⟨T, C, hT, _, hbound⟩ := theorem4_1_explicit hbc hK1 hK3 hK4 hinit hcauchy hR
  refine Asymptotics.IsBigO.of_bound C (eventually_atTop.mpr ⟨T, fun t ht ↦ ?_⟩)
  have ht_pos : 0 < t := lt_of_lt_of_le (lt_trans zero_lt_one hT) ht
  rw [Real.norm_of_nonneg (localEnergy_nonneg hK1.nonneg u R t),
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.sqrt_nonneg _))]
  exact hbound t ht

/-- **Theorem 5.1**, explicit constants:
`E_{u,R}(t) ≤ C t^{η₀ - 1} √(log t)` for `t ≥ T > 1` under `(K-5)`. -/
theorem theorem5_1_explicit {K : E2 → ℝ} {k_m k₀ r₀ L : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hK3 : HasK3 K k₀ r₀) (hK5 : HasK5 K k_m r₀)
    {u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ}
    (hinit : HasInitialData L u₀ u₁) (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u)
    {R : ℝ} (hR : r₀ < R) :
    ∃ T C : ℝ, 1 < T ∧ 0 < C ∧
      ∀ t, T ≤ t →
        localEnergy K u R t ≤ C * (t ^ (eta0 K k_m r₀ - 1) * Real.sqrt (Real.log t)) :=
  theorem4_1_explicit hbc hK1 hK3 (hasK4_of_hasK5 hK1 hK3 hK5) hinit hcauchy hR

/-- **Theorem 5.1**, Big-O asymptotic decay:
`E_{u,R}(t) = O(t^{η₀ - 1} √(log t))` as `t → ∞` under `(K-5)`. -/
theorem theorem5_1_local_energy_decay {K : E2 → ℝ} {k_m k₀ r₀ L : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hK3 : HasK3 K k₀ r₀) (hK5 : HasK5 K k_m r₀)
    {u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ}
    (hinit : HasInitialData L u₀ u₁) (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u)
    {R : ℝ} (hR : r₀ < R) :
    (fun t ↦ localEnergy K u R t) =O[atTop]
      (fun t ↦ t ^ (eta0 K k_m r₀ - 1) * Real.sqrt (Real.log t)) :=
  theorem4_1_local_energy_decay hbc hK1 hK3 (hasK4_of_hasK5 hK1 hK3 hK5) hinit hcauchy hR

end GeneralizedAndDecayTheorems

end Papers.arxiv_2509_13640

end
