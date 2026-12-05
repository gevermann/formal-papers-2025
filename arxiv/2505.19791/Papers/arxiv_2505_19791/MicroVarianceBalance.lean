/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ioannis Markou, "Opinion dynamics for an increasing population of agents. A symmetric continuous
agent model.", arXiv:2505.19791 (2025-05-26), https://arxiv.org/abs/2505.19791. Original paper
copyright (c) 2025 Ioannis Markou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2505_19791/README.md. -/

public import Papers.arxiv_2505_19791.MicroMomentsBalance

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Measurable First-Moment Asymptotics and Microscopic Variance Balance

`Corollary 1` formulas and asymptotics together with microscopic
second-moment, dissipation integrability, and variance integral balance laws for bounded
measurable boundary data `X(t, N_t)` (without `ContinuousOn X`) for `arXiv:2505.19791`.

## Main declarations

* `Papers.arxiv_2505_19791.continuousOn_microMomentOne`,
  `Papers.arxiv_2505_19791.microMomentOne_eq_add_inv_smul_integral`,
  `Papers.arxiv_2505_19791.microMomentOne_eq_add_inv_smul_integral_deriv`,
  `Papers.arxiv_2505_19791.microMomentOne_eq_exp_integral`,
  `Papers.arxiv_2505_19791.microMomentOne_eq_sub_integral_deriv`,
  `Papers.arxiv_2505_19791.norm_microMomentOne_sub_add_eq`,
  `Papers.arxiv_2505_19791.hasC1Asymptotic_iff_tendsto_microMomentOne_sub`,
  `Papers.arxiv_2505_19791.tendsto_microMomentOne_of_bddAbove`: `\eqref{eq: m_1Sol1}`--
  `\eqref{eq: m_1Finite}` without continuity on `X`.
* `Papers.arxiv_2505_19791.integrableOn_Ioc_microDissipation`,
  `Papers.arxiv_2505_19791.microMomentTwo_balance`,
  `Papers.arxiv_2505_19791.microVariance_balance`,
  `Papers.arxiv_2505_19791.microVariance_sub_balance`,
  `Papers.arxiv_2505_19791.intervalIntegrable_rate_mul_avgBoundaryDistSq`: measurable dissipation
  integrability and microscopic second-moment / variance integral balance laws.

## Source correspondence

* Section 4 (`\label{corollary: m_1}`, `\eqref{eq: m_1Sol1}`--`\eqref{eq: m_1Finite}`):
  `microMomentOne_eq_*`, `norm_microMomentOne_sub_add_eq*`,
  `tendsto_microMomentOne_sub_inv_smul_integral_deriv_zero`,
  `hasC1Asymptotic_iff_tendsto_microMomentOne_sub`, `tendsto_microMomentOne_of_bddAbove*`.
* Section 5:
  `integrableOn_Ioc_microDissipation`, `microMomentTwo_balance`, `microVariance_balance`,
  `microVariance_sub_balance`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2505_19791

section FirstMomentAsymptotics

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {x₀ : ℝ → EuclideanSpace ℝ (Fin d)} {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ}
  {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}

private lemma continuousOn_primitive_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {T : ℝ} (hg : IntegrableOn g (Ioc 0 T)) :
    ContinuousOn (fun u ↦ ∫ τ in (0 : ℝ)..u, g τ) (Icc 0 T) := by
  let g_ind : ℝ → E := (Ioc 0 T).indicator g
  have hg_ind : Integrable g_ind volume := (integrable_indicator_iff measurableSet_Ioc).2 hg
  have hc : Continuous (fun u : ℝ ↦ ∫ τ in (0 : ℝ)..u, g_ind τ) :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hg_ind.intervalIntegrable) 0
  refine hc.continuousOn.congr fun u hu ↦ ?_
  dsimp only
  rw [intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_of_le hu.1]
  exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦
    (Set.indicator_of_mem (⟨hτ.1, hτ.2.trans hu.2⟩ : τ ∈ Ioc 0 T) g).symm

private lemma fderiv_snd_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (τ : ℝ) (y dy : E) (dt : ℝ) :
    fderiv ℝ (fun p : ℝ × E ↦ p.2) (τ, y) (dt, dy) = dy := by
  rw [(hasFDerivAt_snd (𝕜 := ℝ)).fderiv]; rfl

/-- Continuity of `microMomentOne N x` on `[0, T]` without continuity assumptions on `X`. -/
theorem continuousOn_microMomentOne
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) (hT : 0 ≤ T) :
    ContinuousOn (microMomentOne N x) (Icc 0 T) := by
  obtain ⟨hbdy_int, _, hdiff⟩ := integral_movingBoundary_eq_sub_and_int
    (G := fun _ (y : EuclideanSpace ℝ (Fin d)) ↦ y) contDiff_snd hN hψ hx (right_mem_Icc.2 hT)
  have hprim := continuousOn_primitive_on_Icc hbdy_int
  have hinv : ContinuousOn (fun u ↦ (N u)⁻¹) (Icc 0 T) :=
    (hN.continuousOn.mono Icc_subset_Ici_self).inv₀ fun u hu ↦ (hN.pos hu.1).ne'
  refine (hinv.smul ((continuousOn_const (c := ∫ s in (0 : ℝ)..N 0, x 0 s)).add
    hprim)).congr fun u hu ↦ ?_
  have hcongr : ∫ τ in (0 : ℝ)..u, ((b τ (N τ) * N τ) • X τ (N τ) +
      ∫ s in (0 : ℝ)..N τ, fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.2) (τ, x τ s)
        (1, consensusKernelField ψ N x τ s)) =
      ∫ τ in (0 : ℝ)..u, (b τ (N τ) * N τ) • X τ (N τ) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hu.1] at hτ
    have heq : ∫ s in (0 : ℝ)..N τ,
        fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.2) (τ, x τ s)
          (1, consensusKernelField ψ N x τ s) =
        ∫ s in (0 : ℝ)..N τ, consensusKernelField ψ N x τ s :=
      intervalIntegral.integral_congr fun s _ ↦ fderiv_snd_apply τ (x τ s) _ 1
    rw [heq, integral_consensusKernelField_eq_zero hN hψ hx ⟨hτ.1, hτ.2.trans hu.2⟩, add_zero]
  have hsub := hdiff u hu
  change (∫ s in (0 : ℝ)..N u, x u s) - ∫ s in (0 : ℝ)..N 0, x 0 s =
    ∫ τ in (0 : ℝ)..u, ((b τ (N τ) * N τ) • X τ (N τ) +
      ∫ s in (0 : ℝ)..N τ, fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.2) (τ, x τ s)
        (1, consensusKernelField ψ N x τ s)) at hsub
  rw [hcongr] at hsub
  have heq : (∫ s in (0 : ℝ)..N u, x u s) =
      (∫ s in (0 : ℝ)..N 0, x 0 s) + ∫ τ in (0 : ℝ)..u, (b τ (N τ) * N τ) • X τ (N τ) :=
    eq_add_of_sub_eq' hsub
  change microMomentOne N x u =
    (N u)⁻¹ • ((∫ s in (0 : ℝ)..N 0, x 0 s) + ∫ τ in (0 : ℝ)..u, (b τ (N τ) * N τ) • X τ (N τ))
  rw [← heq, microMomentOne_def]

/-- Global continuity of `microMomentOne N x` on `[0, ∞)` without continuity on `X`. -/
theorem continuousOn_microMomentOne_of_global
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x) :
    ContinuousOn (microMomentOne N x) (Ici 0) := fun t ht ↦
  (continuousOn_microMomentOne hN hψ (hx (t + 1) (by linarith [show (0 : ℝ) ≤ t from ht]))
    (by linarith [show (0 : ℝ) ≤ t from ht]) t
    ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin <| mem_nhdsWithin.2
      ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun _ hu ↦ ⟨hu.2, hu.1.le⟩⟩

/-- Semi-explicit formula `\eqref{eq: m_1Sol1}` (growth-rate form) on `[0, T]` without continuity
on `X`. -/
theorem microMomentOne_eq_add_inv_smul_integral
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    microMomentOne N x t = (N 0 / N t) • microMomentOne N x 0 +
      (N t)⁻¹ • ∫ s in (0 : ℝ)..t, (b s (N s) * N s) • X s (N s) := by
  have hmb := integral_movingBoundary_eq_sub (G := fun _ (y : EuclideanSpace ℝ (Fin d)) ↦ y)
    contDiff_snd hN hψ hx ht
  have hcongr : ∫ τ in (0 : ℝ)..t, ((b τ (N τ) * N τ) • X τ (N τ) +
      ∫ s in (0 : ℝ)..N τ, fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.2) (τ, x τ s)
        (1, consensusKernelField ψ N x τ s)) =
      ∫ τ in (0 : ℝ)..t, (b τ (N τ) * N τ) • X τ (N τ) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.1] at hτ
    have heq : ∫ s in (0 : ℝ)..N τ,
        fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.2) (τ, x τ s)
          (1, consensusKernelField ψ N x τ s) =
        ∫ s in (0 : ℝ)..N τ, consensusKernelField ψ N x τ s :=
      intervalIntegral.integral_congr fun s _ ↦ fderiv_snd_apply τ (x τ s) _ 1
    rw [heq, integral_consensusKernelField_eq_zero hN hψ hx ⟨hτ.1, hτ.2.trans ht.2⟩, add_zero]
  change (∫ s in (0 : ℝ)..N t, x t s) - ∫ s in (0 : ℝ)..N 0, x 0 s =
    ∫ τ in (0 : ℝ)..t, ((b τ (N τ) * N τ) • X τ (N τ) +
      ∫ s in (0 : ℝ)..N τ, fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.2) (τ, x τ s)
        (1, consensusKernelField ψ N x τ s)) at hmb
  rw [hcongr] at hmb
  have hscaled := congrArg ((N t)⁻¹ • ·) hmb
  rw [smul_sub, ← microMomentOne_def] at hscaled
  have h0 : (N t)⁻¹ • ∫ s in (0 : ℝ)..N 0, x 0 s = (N 0 / N t) • microMomentOne N x 0 := by
    rw [microMomentOne_def, smul_smul]; congr 1; field_simp [(hN.pos le_rfl).ne']
  rw [h0] at hscaled; exact eq_add_of_sub_eq' hscaled

/-- Semi-explicit formula `\eqref{eq: m_1Sol1}` (`deriv N` form) on `[0, T]` without continuity
on `X`. -/
theorem microMomentOne_eq_add_inv_smul_integral_deriv
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    microMomentOne N x t = (N 0 / N t) • microMomentOne N x 0 +
      (N t)⁻¹ • ∫ s in (0 : ℝ)..t, deriv N s • X s (N s) := by
  rw [microMomentOne_eq_add_inv_smul_integral hN hψ hx ht]; congr 2
  refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le ht.1]
  filter_upwards [volume.ae_ne 0] with s hsne hs
  rw [(hN.hasDerivAt (lt_of_le_of_ne hs.1.le hsne.symm)).deriv]

/-- Exponential integrating-factor form of `\eqref{eq: m_1Sol1}` on `[0, T]` without continuity
on `X`. -/
theorem microMomentOne_eq_exp_integral
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    microMomentOne N x t = Real.exp (-∫ s in (0 : ℝ)..t, b s (N s)) • microMomentOne N x 0 +
      ∫ s in (0 : ℝ)..t, (b s (N s) * Real.exp (-∫ r in s..t, b r (N r))) • X s (N s) := by
  rw [microMomentOne_eq_add_inv_smul_integral hN hψ hx ht,
    show N 0 / N t = Real.exp (-∫ s in (0 : ℝ)..t, b s (N s)) by
      rw [← inv_div, hN.div_eq_exp_integral le_rfl ht.1, Real.exp_neg],
    ← intervalIntegral.integral_smul]
  congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  have hst : N s / N t = Real.exp (-∫ r in s..t, b r (N r)) := by
    rw [← inv_div, hN.div_eq_exp_integral hs.1 ht.1, Real.exp_neg]
  rw [smul_smul, ← hst]; congr 1; field_simp [(hN.pos ht.1).ne']

/-- Global `[0, ∞)` semi-explicit formula (`deriv N` form) for `t ≥ 0` without continuity on `X`. -/
theorem microMomentOne_eq_add_inv_smul_integral_deriv_of_global
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x) {t : ℝ} (ht : 0 ≤ t) :
    microMomentOne N x t = (N 0 / N t) • microMomentOne N x 0 +
      (N t)⁻¹ • ∫ s in (0 : ℝ)..t, deriv N s • X s (N s) :=
  microMomentOne_eq_add_inv_smul_integral_deriv hN hψ (hx (t + 1) (by linarith)) ⟨ht, by linarith⟩

/-- Global `[0, ∞)` semi-explicit formula (growth-rate form) for `t ≥ 0` without continuity on
`X`. -/
theorem microMomentOne_eq_add_inv_smul_integral_of_global
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x) {t : ℝ} (ht : 0 ≤ t) :
    microMomentOne N x t = (N 0 / N t) • microMomentOne N x 0 +
      (N t)⁻¹ • ∫ s in (0 : ℝ)..t, (b s (N s) * N s) • X s (N s) :=
  microMomentOne_eq_add_inv_smul_integral hN hψ (hx (t + 1) (by linarith)) ⟨ht, by linarith⟩

/-- Integration-by-parts formula `\eqref{eq: m_1Sol2}` on `[0, T]` when `t ↦ X t (N t)` is
differentiable on `[0, T]` with interval-integrable derivative `X'`. -/
theorem microMomentOne_eq_sub_integral_deriv
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) {X' : ℝ → EuclideanSpace ℝ (Fin d)}
    (hX_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun τ ↦ X τ (N τ)) (X' s) (Icc 0 T) s)
    (hX'_int : IntervalIntegrable X' volume 0 T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    microMomentOne N x t = (N 0 / N t) • (microMomentOne N x 0 - X 0 (N 0)) + X t (N t) -
      (N t)⁻¹ • ∫ s in (0 : ℝ)..t, N s • deriv (fun τ ↦ X τ (N τ)) s := by
  have hm1 := microMomentOne_eq_add_inv_smul_integral hN hψ hx ht
  have hw_cont : ContinuousOn N (Icc 0 t) := hN.continuousOn.mono Icc_subset_Ici_self
  have hw_deriv : ∀ s ∈ Icc 0 t, HasDerivWithinAt N (b s (N s) * N s) (Icc 0 t) s := fun s hs ↦ by
    rw [hasPopulationGrowth_iff] at hN; exact (hN.2.2.2 s hs.1).mono Icc_subset_Ici_self
  have hw'_cont : ContinuousOn (fun s ↦ b s (N s) * N s) (Icc 0 t) :=
    (hN.continuousOn_rate.mul hN.continuousOn).mono Icc_subset_Ici_self
  have hv'_int : IntervalIntegrable X' volume 0 t :=
    hX'_int.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
                         exact Icc_subset_Icc_right ht.2)
  have hv_int_on : IntegrableOn X' (Ioc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).1 hv'_int
  have hA : ∀ r ∈ Icc 0 t, X r (N r) - X 0 (N 0) = ∫ s in (0 : ℝ)..r, X' s := fun r hr ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
      (fun s hs ↦ (hX_deriv s ⟨hs.1, hs.2.trans (hr.2.trans ht.2)⟩).continuousWithinAt.mono
        (Icc_subset_Icc_right (hr.2.trans ht.2)))
      (fun s hs ↦ (hX_deriv s ⟨hs.1.le, hs.2.le.trans (hr.2.trans ht.2)⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le (hr.2.trans ht.2))))
      (hv'_int.mono_set (by rw [uIcc_of_le hr.1, uIcc_of_le ht.1]
                            exact Icc_subset_Icc_right hr.2))).symm
  have hibp := intervalIntegral_smul_add_deriv_eq_sub ht.1 hw_cont hw_deriv hw'_cont hv_int_on hA
  have h1_int : IntervalIntegrable (fun s ↦ (b s (N s) * N s) • X s (N s)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
      (integral_movingBoundary_eq_sub_and_int (G := fun _ (y : EuclideanSpace ℝ (Fin d)) ↦ y)
        contDiff_snd hN hψ hx ht).1
  have h2_int : IntervalIntegrable (fun s ↦ N s • X' s) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    obtain ⟨MN, hMN⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
    refine (hv_int_on.norm.const_mul MN).mono'
      (((hw_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).smul
        hv_int_on.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hMN s (Ioc_subset_Icc_self hs)) (norm_nonneg _)
  rw [intervalIntegral.integral_add h1_int h2_int] at hibp
  have hderiv_congr : ∫ s in (0 : ℝ)..t, N s • X' s =
      ∫ s in (0 : ℝ)..t, N s • deriv (fun τ ↦ X τ (N τ)) s := by
    refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le ht.1]
    filter_upwards [volume.ae_ne t] with s hsne hs
    have hs_oo : s ∈ Ioo 0 T := ⟨hs.1, (lt_of_le_of_ne hs.2 hsne).trans_le ht.2⟩
    rw [((hX_deriv s (Ioo_subset_Icc_self hs_oo)).hasDerivAt
      (Icc_mem_nhds hs_oo.1 hs_oo.2)).deriv]
  rw [hm1, show ∫ s in (0 : ℝ)..t, (b s (N s) * N s) • X s (N s) =
      N t • X t (N t) - N 0 • X 0 (N 0) - ∫ s in (0 : ℝ)..t, N s • X' s by rw [hibp]; abel,
    hderiv_congr, smul_sub, smul_sub, inv_smul_smul₀ (hN.pos ht.1).ne', smul_smul, inv_mul_eq_div]
  module

/-- Identity `\eqref{eq: C2}` on `[0, T]`. -/
theorem norm_microMomentOne_sub_add_eq
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) {X' : ℝ → EuclideanSpace ℝ (Fin d)}
    (hX_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun τ ↦ X τ (N τ)) (X' s) (Icc 0 T) s)
    (hX'_int : IntervalIntegrable X' volume 0 T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖microMomentOne N x t - X t (N t) +
        (N t)⁻¹ • ∫ s in (0 : ℝ)..t, N s • deriv (fun τ ↦ X τ (N τ)) s‖ =
      ‖microMomentOne N x 0 - X 0 (N 0)‖ * (N 0 / N t) := by
  rw [show microMomentOne N x t - X t (N t) +
      (N t)⁻¹ • ∫ s in (0 : ℝ)..t, N s • deriv (fun τ ↦ X τ (N τ)) s =
      (N 0 / N t) • (microMomentOne N x 0 - X 0 (N 0)) by
        rw [microMomentOne_eq_sub_integral_deriv hN hψ hx hX_deriv hX'_int ht]; abel,
    norm_smul, Real.norm_of_nonneg (div_nonneg hN.zero_pos.le (hN.pos ht.1).le), mul_comm]

/-- Global `[0, ∞)` version of `\eqref{eq: C2}` for all `t ≥ 0`. -/
theorem norm_microMomentOne_sub_add_eq_of_global
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    {X' : ℝ → EuclideanSpace ℝ (Fin d)}
    (hX_deriv : ∀ s ≥ (0 : ℝ), HasDerivWithinAt (fun τ ↦ X τ (N τ)) (X' s) (Ici 0) s)
    (hX'_loc : LocallyIntegrableOn X' (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    ‖microMomentOne N x t - X t (N t) +
        (N t)⁻¹ • ∫ s in (0 : ℝ)..t, N s • deriv (fun τ ↦ X τ (N τ)) s‖ =
      ‖microMomentOne N x 0 - X 0 (N 0)‖ * (N 0 / N t) :=
  norm_microMomentOne_sub_add_eq hN hψ (hx (t + 1) (by linarith))
    (fun s hs ↦ (hX_deriv s hs.1).mono Icc_subset_Ici_self)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
      ((hX'_loc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
        Ioc_subset_Icc_self)) ⟨ht, by linarith⟩

/-- Infinite-population asymptotic `\eqref{eq: C1}` without continuity on `X`: when `N_∞ = ∞`,
`m₁(t) - (N_t)⁻¹ • ∫_0^t deriv N s • X(s, N_s) ds → 0` as `t → ∞`. -/
theorem tendsto_microMomentOne_sub_inv_smul_integral_deriv_zero
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hN_inf : Tendsto N atTop atTop)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x) :
    Tendsto (fun t ↦ microMomentOne N x t -
      (N t)⁻¹ • ∫ s in (0 : ℝ)..t, deriv N s • X s (N s)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t ↦ (N 0 / N t) • microMomentOne N x 0) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop hN_inf).smul_const (microMomentOne N x 0)
  refine hlim.congr' ?_; filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [microMomentOne_eq_add_inv_smul_integral_deriv_of_global hN hψ hx ht, add_sub_cancel_right]

/-- Equivalence `\eqref{eq: C1}` without continuity on `X`: when `N_∞ = ∞`, `(C1)` holds iff
`m₁(t) - X(t, N_t) → 0`. -/
theorem hasC1Asymptotic_iff_tendsto_microMomentOne_sub
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hN_inf : Tendsto N atTop atTop)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x) :
    HasC1Asymptotic N X ↔ Tendsto (fun t ↦ microMomentOne N x t - X t (N t)) atTop (𝓝 0) := by
  rw [hasC1Asymptotic_iff]
  have hdiff := tendsto_microMomentOne_sub_inv_smul_integral_deriv_zero hN hψ hN_inf hx
  exact ⟨fun hc1 ↦ by simpa using hdiff.add hc1, fun hm1 ↦ by simpa using hm1.sub hdiff⟩

/-- Integrability of `s ↦ (b s (N s) * N s) • X s (N s)` on `(0, ∞)` when `N_∞ < ∞`,
`τ ↦ X τ (N τ)` is measurable, and `X` is bounded. -/
theorem integrableOn_rate_smul_boundary_of_bddAbove
    (hN : HasPopulationGrowth b N) (hbdd : BddAbove (N '' Ici 0))
    (hX_meas : Measurable (fun τ ↦ X τ (N τ))) {X_B : ℝ}
    (hX_bdd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ X_B) :
    IntegrableOn (fun s ↦ (b s (N s) * N s) • X s (N s)) (Ioi 0) := by
  have hb_int : IntegrableOn (fun s ↦ b s (N s)) (Ioi 0) := by
    rwa [← integrableOn_Ici_iff_integrableOn_Ioi, ← hN.bddAbove_iff_integrableOn]
  set N_inf : ℝ := sSup (N '' Ici 0)
  have hN_inf_nn : 0 ≤ N_inf := (hN.pos le_rfl).le.trans (le_csSup hbdd ⟨0, mem_Ici.2 le_rfl, rfl⟩)
  have hN_cl_c : Continuous (fun s ↦ N (max s 0)) :=
    hN.continuousOn.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ 0
  have hb_cl_c : Continuous (fun s ↦ b (max s 0) (N (max s 0))) :=
    hN.continuousOn_rate.comp_continuous (continuous_id.max continuous_const)
      fun _ ↦ le_max_right _ 0
  have h_ae : (fun s ↦ (b s (N s) * N s) • X s (N s)) =ᵐ[volume.restrict (Ioi 0)]
      fun s ↦ (b (max s 0) (N (max s 0)) * N (max s 0)) • X s (N s) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦ by simp [max_eq_left hs.le]
  have h_sm : AEStronglyMeasurable (fun s ↦ (b s (N s) * N s) • X s (N s))
      (volume.restrict (Ioi 0)) :=
    ((hb_cl_c.mul hN_cl_c).measurable.smul hX_meas).aestronglyMeasurable.congr h_ae.symm
  refine (hb_int.const_mul (N_inf * max X_B 0)).mono' h_sm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hN.rate_nonneg hs.le) (hN.pos hs.le).le)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨s, hs.le, rfl⟩)
    (hN.rate_nonneg hs.le)) ((hX_bdd s hs.le).trans (le_max_left _ _)) (norm_nonneg _)
    (mul_nonneg (hN.rate_nonneg hs.le) hN_inf_nn)).trans_eq (by ring)

/-- Finite-population asymptotic `\eqref{eq: m_1Finite}` (under explicit integrability). -/
theorem tendsto_microMomentOne_of_bddAbove_of_integrableOn
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    (hbdd : BddAbove (N '' Ici 0))
    (hint : IntegrableOn (fun s ↦ (b s (N s) * N s) • X s (N s)) (Ioi 0)) :
    Tendsto (microMomentOne N x) atTop
      (𝓝 ((N 0 / sSup (N '' Ici 0)) • microMomentOne N x 0 +
        (sSup (N '' Ici 0))⁻¹ • ∫ s in Ioi (0 : ℝ), (b s (N s) * N s) • X s (N s))) := by
  set N_inf : ℝ := sSup (N '' Ici 0)
  have hN_inf_pos : 0 < N_inf := hN.zero_pos.trans_le (le_csSup hbdd ⟨0, mem_Ici.2 le_rfl, rfl⟩)
  have hN_lim : Tendsto N atTop (𝓝 N_inf) := hN.tendsto_limit_of_bddAbove hbdd
  refine ((((tendsto_const_nhds (x := N 0)).div hN_lim hN_inf_pos.ne').smul_const
    (microMomentOne N x 0)).add ((hN_lim.inv₀ hN_inf_pos.ne').smul
      (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id))).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (microMomentOne_eq_add_inv_smul_integral_of_global hN hψ hx ht).symm

/-- Finite-population asymptotic `\eqref{eq: m_1Finite}` under bounded `X(t, N_t)`, without
continuity assumptions on `X`. -/
theorem tendsto_microMomentOne_of_bddAbove
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    (hbdd : BddAbove (N '' Ici 0)) {X_B : ℝ}
    (hX_bdd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ X_B) :
    Tendsto (microMomentOne N x) atTop
      (𝓝 ((N 0 / sSup (N '' Ici 0)) • microMomentOne N x 0 +
        (sSup (N '' Ici 0))⁻¹ • ∫ s in Ioi (0 : ℝ), (b s (N s) * N s) • X s (N s))) := by
  have hx_m : Measurable (Function.uncurry x) :=
    ((isClassicalConsensusSolution_iff _ _ _ _ _ _).1 (hx 1 zero_lt_one)).1
  have hN_cl_c : Continuous (fun s ↦ N (max s 0)) :=
    hN.continuousOn.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ 0
  have hb_cl_c : Continuous (fun s ↦ b (max s 0) (N (max s 0))) :=
    hN.continuousOn_rate.comp_continuous (continuous_id.max continuous_const)
      fun _ ↦ le_max_right _ 0
  have hg_meas : Measurable (fun s ↦ (b (max s 0) (N (max s 0)) * N (max s 0)) •
      x s (N (max s 0))) :=
    (hb_cl_c.mul hN_cl_c).measurable.smul (hx_m.comp (measurable_id.prodMk hN_cl_c.measurable))
  have hg_ae : (fun s ↦ (b s (N s) * N s) • X s (N s)) =ᵐ[volume.restrict (Ioi 0)]
      fun s ↦ (b (max s 0) (N (max s 0)) * N (max s 0)) • x s (N (max s 0)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦ by
      have hx_s := ((isClassicalConsensusSolution_iff _ _ _ _ _ _).1
        (hx (s + 1) (by linarith))).2.2.2.1 s ⟨hs.le, by linarith⟩
      simp [max_eq_left hs.le, hx_s]
  have hb_int : IntegrableOn (fun s ↦ b s (N s)) (Ioi 0) := by
    rwa [← integrableOn_Ici_iff_integrableOn_Ioi, ← hN.bddAbove_iff_integrableOn]
  set N_inf : ℝ := sSup (N '' Ici 0)
  have hN_inf_nn : 0 ≤ N_inf := (hN.pos le_rfl).le.trans (le_csSup hbdd ⟨0, mem_Ici.2 le_rfl, rfl⟩)
  have hint : IntegrableOn (fun s ↦ (b s (N s) * N s) • X s (N s)) (Ioi 0) := by
    refine (hb_int.const_mul (N_inf * max X_B 0)).mono'
      (hg_meas.aestronglyMeasurable.congr hg_ae.symm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hN.rate_nonneg hs.le) (hN.pos hs.le).le)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨s, hs.le, rfl⟩)
      (hN.rate_nonneg hs.le)) ((hX_bdd s hs.le).trans (le_max_left _ _)) (norm_nonneg _)
      (mul_nonneg (hN.rate_nonneg hs.le) hN_inf_nn)).trans_eq (by ring)
  exact tendsto_microMomentOne_of_bddAbove_of_integrableOn hN hψ hx hbdd hint

end FirstMomentAsymptotics

section MicroVarianceBalance

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {x₀ : ℝ → EuclideanSpace ℝ (Fin d)} {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ}
  {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}

private lemma fderiv_snd_norm_sq_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (τ : ℝ) (y dy : E) (dt : ℝ) :
    fderiv ℝ (fun p : ℝ × E ↦ ‖p.2‖ ^ 2) (τ, y) (dt, dy) = 2 * ⟪y, dy⟫ := by
  have hd := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := E) (p := (τ, y))).norm_sq
  rw [hd.fderiv]
  simp [two_smul]; ring

/-- Integrability of `microDissipation ψ N x` on `(0, t]` for any classical consensus solution on
`[0, T]` without continuity on `X`. -/
theorem integrableOn_Ioc_microDissipation
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntegrableOn (microDissipation ψ N x) (Ioc 0 t) volume := by
  obtain ⟨_, hfld_int, _⟩ := integral_movingBoundary_eq_sub_and_int
    (G := fun _ (y : EuclideanSpace ℝ (Fin d)) ↦ ‖y‖ ^ 2) (contDiff_snd.norm_sq ℝ) hN hψ hx ht
  have hinv_c : ContinuousOn (fun τ ↦ -(N τ)⁻¹) (Icc 0 t) :=
    ((hN.continuousOn.mono Icc_subset_Ici_self).inv₀ fun τ hτ ↦ (hN.pos hτ.1).ne').neg
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hinv_c
  refine (hfld_int.bdd_mul ((hinv_c.mono Ioc_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioc) (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦
      hM τ (Ioc_subset_Icc_self hτ))).congr ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ ?_)
  have hτT : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
  have hfe : ∫ s in (0 : ℝ)..N τ, fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖p.2‖ ^ 2)
      (τ, x τ s) (1, consensusKernelField ψ N x τ s) =
      2 * ∫ s in (0 : ℝ)..N τ, ⟪x τ s, consensusKernelField ψ N x τ s⟫ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ fderiv_snd_norm_sq_apply τ (x τ s) _ 1
  change -(N τ)⁻¹ * ∫ s in (0 : ℝ)..N τ,
      fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖p.2‖ ^ 2) (τ, x τ s)
        (1, consensusKernelField ψ N x τ s) =
    microDissipation ψ N x τ
  rw [hfe, show 2 * ∫ s in (0 : ℝ)..N τ, ⟪x τ s, consensusKernelField ψ N x τ s⟫ =
      2 * (N τ * ((N τ)⁻¹ * ∫ s in (0 : ℝ)..N τ, ⟪x τ s, consensusKernelField ψ N x τ s⟫)) by
        field_simp [(hN.pos hτT.1).ne'],
    inv_mul_integral_inner_consensusKernelField hN hψ hx hτT]
  field_simp [(hN.pos hτT.1).ne']

/-- Interval integrability of `microDissipation ψ N x` on `0..t` for `t ∈ Icc 0 T`. -/
theorem intervalIntegrable_microDissipation
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (microDissipation ψ N x) volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
    (integrableOn_Ioc_microDissipation hN hψ hx ht)

/-- Second-moment integral balance law on `[0, T]` without continuity on `X`. -/
theorem microMomentTwo_balance
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    N t * microMomentTwo N x t - N 0 * microMomentTwo N x 0 =
      ∫ τ in (0 : ℝ)..t, ((b τ (N τ) * N τ) * ‖X τ (N τ)‖ ^ 2 -
        N τ * microDissipation ψ N x τ) := by
  have hmb := integral_movingBoundary_eq_sub
    (G := fun _ (y : EuclideanSpace ℝ (Fin d)) ↦ ‖y‖ ^ 2) (contDiff_snd.norm_sq ℝ) hN hψ hx ht
  change (∫ s in (0 : ℝ)..N t, ‖x t s‖ ^ 2) - ∫ s in (0 : ℝ)..N 0, ‖x 0 s‖ ^ 2 =
    ∫ τ in (0 : ℝ)..t, ((b τ (N τ) * N τ) • ‖X τ (N τ)‖ ^ 2 +
      ∫ s in (0 : ℝ)..N τ, fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖p.2‖ ^ 2) (τ, x τ s)
        (1, consensusKernelField ψ N x τ s)) at hmb
  have hlhs1 : (∫ s in (0 : ℝ)..N t, ‖x t s‖ ^ 2) = N t * microMomentTwo N x t := by
    rw [microMomentTwo_def, ← mul_assoc, mul_inv_cancel₀ (hN.pos ht.1).ne', one_mul]
  have hlhs0 : (∫ s in (0 : ℝ)..N 0, ‖x 0 s‖ ^ 2) = N 0 * microMomentTwo N x 0 := by
    rw [microMomentTwo_def, ← mul_assoc, mul_inv_cancel₀ hN.zero_pos.ne', one_mul]
  rw [hlhs1, hlhs0] at hmb
  refine hmb.trans (intervalIntegral.integral_congr fun τ hτ ↦ ?_)
  rw [uIcc_of_le ht.1] at hτ
  have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
  have hfe : ∫ s in (0 : ℝ)..N τ, fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖p.2‖ ^ 2)
      (τ, x τ s) (1, consensusKernelField ψ N x τ s) =
      2 * ∫ s in (0 : ℝ)..N τ, ⟪x τ s, consensusKernelField ψ N x τ s⟫ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ fderiv_snd_norm_sq_apply τ (x τ s) _ 1
  rw [smul_eq_mul, hfe,
    show 2 * ∫ s in (0 : ℝ)..N τ, ⟪x τ s, consensusKernelField ψ N x τ s⟫ =
      2 * (N τ * ((N τ)⁻¹ * ∫ s in (0 : ℝ)..N τ, ⟪x τ s, consensusKernelField ψ N x τ s⟫)) by
        field_simp [(hN.pos hτT.1).ne'],
    inv_mul_integral_inner_consensusKernelField hN hψ hx hτT]
  ring

private lemma integrableOn_rate_mul_norm_sq_X
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun τ ↦ (b τ (N τ) * N τ) * ‖X τ (N τ)‖ ^ 2) (Ioc 0 t) volume :=
  (integral_movingBoundary_eq_sub_and_int
    (G := fun _ (y : EuclideanSpace ℝ (Fin d)) ↦ ‖y‖ ^ 2) (contDiff_snd.norm_sq ℝ) hN hψ hx ht).1

private lemma integrableOn_rate_smul_X
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun τ ↦ (b τ (N τ) * N τ) • X τ (N τ)) (Ioc 0 t) volume :=
  (integral_movingBoundary_eq_sub_and_int
    (G := fun _ (y : EuclideanSpace ℝ (Fin d)) ↦ y) contDiff_snd hN hψ hx ht).1

/-- Microscopic variance integral balance law for `N t * V(x_t)` on `[0, T]` without continuity
assumptions on `X`. -/
theorem microVariance_balance
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    N t * microVariance N x t - N 0 * microVariance N x 0 =
      ∫ τ in (0 : ℝ)..t, ((b τ (N τ) * N τ) * microAvgBoundaryDistSq N X x τ -
        N τ * microDissipation ψ N x τ) := by
  let M₁ (τ : ℝ) := microMomentOne N x τ
  let u (τ : ℝ) := N τ • M₁ τ
  let H (τ : ℝ) := (b τ (N τ) * N τ) • X τ (N τ)
  have hH_int : IntegrableOn H (Ioc 0 t) := integrableOn_rate_smul_X hN hψ hx ht
  have hu_eq (τ : ℝ) (hτ : τ ∈ Icc 0 t) : u τ - u 0 = ∫ r in (0 : ℝ)..τ, H r := by
    have hm1 := microMomentOne_eq_add_inv_smul_integral hN hψ hx ⟨hτ.1, hτ.2.trans ht.2⟩
    have hsm := congrArg (N τ • ·) hm1
    rw [smul_add, smul_inv_smul₀ (hN.pos hτ.1).ne', smul_smul,
      mul_div_cancel₀ _ (hN.pos hτ.1).ne'] at hsm
    exact sub_eq_iff_eq_add'.2 hsm
  have hnorm_sq (τ : ℝ) (hτ : τ ∈ Icc 0 t) :
      ‖u τ‖ ^ 2 - ‖u 0‖ ^ 2 = ∫ r in (0 : ℝ)..τ, 2 * ⟪u r, H r⟫ := by
    rw [intervalIntegral.integral_const_mul]
    exact norm_sq_sub_eq_two_mul_integral_inner hτ.1
      (hH_int.mono_set (Ioc_subset_Ioc_right hτ.2))
      fun r hr ↦ hu_eq r ⟨hr.1, hr.2.trans hτ.2⟩
  have hu_cont : ContinuousOn u (Icc 0 t) :=
    (hN.continuousOn.mono Icc_subset_Ici_self).smul
      ((continuousOn_microMomentOne hN hψ hx (ht.1.trans ht.2)).mono (Icc_subset_Icc_right ht.2))
  have hg_int : IntegrableOn (fun r ↦ 2 * ⟪u r, H r⟫) (Ioc 0 t) := by
    obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
    refine (hH_int.norm.const_mul (2 * Mu)).mono' ?_ ?_
    · exact ((continuous_const.mul
        (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)))).comp_aestronglyMeasurable
        (((hu_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).prodMk
          hH_int.aestronglyMeasurable))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hMu r (Ioc_subset_Icc_self hr)) (norm_nonneg _))) zero_le_two
  have hw_cont : ContinuousOn (fun r ↦ (N r)⁻¹) (Icc 0 t) :=
    (hN.continuousOn.mono Icc_subset_Ici_self).inv₀ fun r hr ↦ (hN.pos hr.1).ne'
  have hw_deriv : ∀ r ∈ Icc 0 t,
      HasDerivWithinAt (fun τ ↦ (N τ)⁻¹) (-(b r (N r) * N r) / N r ^ 2) (Icc 0 t) r := by
    intro r hr
    exact HasDerivWithinAt.inv ((hN.hasDerivWithinAt r hr.1).mono Icc_subset_Ici_self)
      (hN.pos hr.1).ne'
  have hw'_cont : ContinuousOn (fun r ↦ -(b r (N r) * N r) / N r ^ 2) (Icc 0 t) :=
    ((hN.continuousOn_rate.mul hN.continuousOn).neg.mono Icc_subset_Ici_self).div
      ((hN.continuousOn.mono Icc_subset_Ici_self).pow 2)
      fun r hr ↦ pow_ne_zero 2 (hN.pos hr.1).ne'
  have hibp := intervalIntegral_mul_add_deriv_eq_sub ht.1 hw_cont hw_deriv hw'_cont hg_int hnorm_sq
  have hm2 := microMomentTwo_balance hN hψ hx ht
  have hlhs_w (r : ℝ) (hr : r ∈ Icc 0 t) : (N r)⁻¹ * ‖u r‖ ^ 2 = N r * ‖M₁ r‖ ^ 2 := by
    rw [show u r = N r • M₁ r from rfl, norm_smul, Real.norm_of_nonneg (hN.pos hr.1).le, mul_pow]
    field_simp [(hN.pos hr.1).ne']
  have hrhs_congr :
      ∫ r in (0 : ℝ)..t, ((-(b r (N r) * N r) / N r ^ 2) * ‖u r‖ ^ 2 +
          (N r)⁻¹ * (2 * ⟪u r, H r⟫)) =
        ∫ r in (0 : ℝ)..t, (-((b r (N r) * N r) * ‖M₁ r‖ ^ 2) +
          2 * ⟪M₁ r, (b r (N r) * N r) • X r (N r)⟫) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le ht.1] at hr
    rw [show u r = N r • M₁ r from rfl, norm_smul, Real.norm_of_nonneg (hN.pos hr.1).le, mul_pow,
      inner_smul_left, starRingEnd_apply, star_trivial]
    dsimp only [H]; field_simp [(hN.pos hr.1).ne']
  have hm1_sq_int : IntervalIntegrable (fun r ↦ (b r (N r) * N r) * ‖M₁ r‖ ^ 2) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    have hN_int : IntegrableOn (fun r ↦ b r (N r) * N r) (Ioc 0 t) :=
      ((hN.continuousOn_rate.mul hN.continuousOn).mono
        Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hM1_c : ContinuousOn M₁ (Icc 0 t) :=
      (continuousOn_microMomentOne hN hψ hx (ht.1.trans ht.2)).mono (Icc_subset_Icc_right ht.2)
    obtain ⟨MM, hMM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hM1_c.norm.pow 2)
    exact hN_int.mul_bdd ((hM1_c.norm.pow 2).mono Ioc_subset_Icc_self |>.aestronglyMeasurable
      measurableSet_Ioc) (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
        hMM r (Ioc_subset_Icc_self hr))
  have hinner_int : IntervalIntegrable
      (fun r ↦ 2 * ⟪M₁ r, (b r (N r) * N r) • X r (N r)⟫) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    have heq : (fun r ↦ 2 * ⟪M₁ r, (b r (N r) * N r) • X r (N r)⟫) =
        fun r ↦ (N r)⁻¹ * (2 * ⟪u r, H r⟫) := by
      ext r; by_cases hNr : N r = 0
      · simp [u, H, hNr]
      · dsimp only [u, H]; rw [inner_smul_left, starRingEnd_apply, star_trivial]; field_simp [hNr]
    rw [heq]; obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
    exact hg_int.bdd_mul ((hw_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ hMw r (Ioc_subset_Icc_self hr))
  have hX2_int :
      IntervalIntegrable (fun r ↦ (b r (N r) * N r) * ‖X r (N r)‖ ^ 2) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
      (integrableOn_rate_mul_norm_sq_X hN hψ hx ht)
  have hcomb_int : IntervalIntegrable
      (fun r ↦ -((b r (N r) * N r) * ‖M₁ r‖ ^ 2) +
        2 * ⟪M₁ r, (b r (N r) * N r) • X r (N r)⟫) volume 0 t :=
    hm1_sq_int.neg.add hinner_int
  have hdiff_eq :
      (∫ r in (0 : ℝ)..t, (b r (N r) * N r) * microAvgBoundaryDistSq N X x r) =
        (∫ r in (0 : ℝ)..t, (b r (N r) * N r) * ‖X r (N r)‖ ^ 2) -
          ∫ r in (0 : ℝ)..t, (-((b r (N r) * N r) * ‖M₁ r‖ ^ 2) +
            2 * ⟪M₁ r, (b r (N r) * N r) • X r (N r)⟫) := by
    rw [← intervalIntegral.integral_sub hX2_int hcomb_int]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    dsimp only [M₁]; rw [microAvgBoundaryDistSq_def, norm_sub_sq_real, inner_smul_right]; ring
  have hND_int : IntervalIntegrable (fun τ ↦ N τ * microDissipation ψ N x τ) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    obtain ⟨MN, hMN⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hN.continuousOn.mono Icc_subset_Ici_self : ContinuousOn N (Icc 0 t))
    exact (integrableOn_Ioc_microDissipation hN hψ hx ht).bdd_mul
      ((hN.continuousOn.mono (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable
        measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ hMN r (Ioc_subset_Icc_self hr))
  have hBM1_int : IntervalIntegrable
      (fun τ ↦ (b τ (N τ) * N τ) * microAvgBoundaryDistSq N X x τ) volume 0 t := by
    refine (hX2_int.sub hcomb_int).congr fun r _ ↦ ?_
    dsimp only [M₁]; rw [microAvgBoundaryDistSq_def, norm_sub_sq_real, inner_smul_right]; ring
  rw [hlhs_w t (right_mem_Icc.2 ht.1), hlhs_w 0 (left_mem_Icc.2 ht.1), hrhs_congr] at hibp
  rw [intervalIntegral.integral_sub hX2_int hND_int] at hm2
  rw [intervalIntegral.integral_sub hBM1_int hND_int]
  rw [microVariance_eq_momentTwo_sub_norm_sq_of_sol hN hx ht,
    microVariance_eq_momentTwo_sub_norm_sq_of_sol hN hx (left_mem_Icc.2 (ht.1.trans ht.2))]
  change N t * (microMomentTwo N x t - ‖M₁ t‖ ^ 2) - N 0 * (microMomentTwo N x 0 - ‖M₁ 0‖ ^ 2) = _
  linarith [hm2, hibp, hdiff_eq]

/-- Measurability and `IntervalIntegrable` helper for `b * microAvgBoundaryDistSq` on `[0, T]`. -/
theorem intervalIntegrable_rate_mul_avgBoundaryDistSq
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun τ ↦ b τ (N τ) * microAvgBoundaryDistSq N X x τ) volume 0 t := by
  have hx_m : Measurable (Function.uncurry x) :=
    ((isClassicalConsensusSolution_iff _ _ _ _ _ _).1 hx).1
  obtain ⟨M₀, _, hM⟩ := hx.norm_le_bound
  have hM1_c := continuousOn_microMomentOne hN hψ hx (ht.1.trans ht.2)
  have hN_cl_c : Continuous (fun τ ↦ N (max τ 0)) :=
    hN.continuousOn.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ 0
  have hb_cl_c : Continuous (fun τ ↦ b (max τ 0) (N (max τ 0))) :=
    hN.continuousOn_rate.comp_continuous (continuous_id.max continuous_const)
      fun _ ↦ le_max_right _ 0
  have hmin_c : Continuous (fun τ : ℝ ↦ min (max τ 0) T) :=
    (continuous_id.max continuous_const).min continuous_const
  have hm1_m : Measurable (fun τ ↦ ‖microMomentOne N x (min (max τ 0) T) -
      x (min (max τ 0) T) (N (max τ 0))‖ ^ 2) :=
    (((hM1_c.comp_continuous hmin_c fun τ ↦ ⟨le_min (le_max_right _ 0) (ht.1.trans ht.2),
      min_le_right _ _⟩).measurable.sub
      (hx_m.comp (hmin_c.measurable.prodMk hN_cl_c.measurable))).norm).pow_const 2
  have hb_int : IntegrableOn (fun τ ↦ b τ (N τ)) (Ioc 0 t) :=
    (hN.continuousOn_rate.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsub : Ioc 0 t ⊆ Icc 0 T := fun _ h ↦ ⟨h.1.le, h.2.trans ht.2⟩
  have hae : (fun τ ↦ b τ (N τ) * microAvgBoundaryDistSq N X x τ) =ᵐ[volume.restrict (Ioc 0 t)]
      fun τ ↦ b (max τ 0) (N (max τ 0)) *
        ‖microMomentOne N x (min (max τ 0) T) - x (min (max τ 0) T) (N (max τ 0))‖ ^ 2 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ by
      have hτT := hsub hτ
      have hxτ := ((isClassicalConsensusSolution_iff _ _ _ _ _ _).1 hx).2.2.2.1 τ hτT
      simp [microAvgBoundaryDistSq_def, max_eq_left hτT.1, min_eq_left hτT.2, hxτ]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  refine (hb_int.const_mul ((2 * M₀) ^ 2)).mono'
    (((hb_cl_c.measurable.mul hm1_m).aestronglyMeasurable).congr hae.symm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  have hτT := hsub hτ; have hNt := hN.pos hτT.1
  rw [Real.norm_of_nonneg (mul_nonneg (hN.rate_nonneg hτT.1)
    (le_trans (sq_nonneg _) (microAvgBoundaryDistSq_def N X x τ).ge)), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (hN.rate_nonneg hτT.1)
  rw [microAvgBoundaryDistSq_def]
  have hm1n : ‖microMomentOne N x τ‖ ≤ M₀ := by
    rw [microMomentOne_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hNt.le),
      inv_mul_le_iff₀ hNt]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      rw [uIoc_of_le hNt.le] at hs; exact hM hτT ⟨hs.1.le, hs.2⟩).trans_eq
      (by rw [sub_zero, abs_of_nonneg hNt.le, mul_comm])
  have hXn : ‖X τ (N τ)‖ ≤ M₀ := by
    rw [← ((isClassicalConsensusSolution_iff _ _ _ _ _ _).1 hx).2.2.2.1 τ hτT]
    exact hM hτT ⟨hNt.le, le_rfl⟩
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2

private lemma integrableOn_microVariance_balance_rhs
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun τ ↦ (b τ (N τ) * N τ) * microAvgBoundaryDistSq N X x τ -
      N τ * microDissipation ψ N x τ) (Ioc 0 t) volume := by
  obtain ⟨MN, hMN⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hN.continuousOn.mono Icc_subset_Ici_self : ContinuousOn N (Icc 0 T))
  have hN_bdd : ∀ τ ∈ Ioc 0 t, ‖N τ‖ ≤ MN := fun τ hτ ↦ hMN τ ⟨hτ.1.le, hτ.2.trans ht.2⟩
  have hN_am : AEStronglyMeasurable N (volume.restrict (Ioc 0 t)) :=
    (hN.continuousOn.mono (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable
      measurableSet_Ioc
  have hbm1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).1
    (intervalIntegrable_rate_mul_avgBoundaryDistSq hN hψ hx ht)
  have hbm1_N : IntegrableOn (fun τ ↦ (b τ (N τ) * N τ) * microAvgBoundaryDistSq N X x τ)
      (Ioc 0 t) :=
    (hbm1.bdd_mul hN_am (ae_restrict_of_forall_mem measurableSet_Ioc hN_bdd)).congr
      (ae_of_all _ fun τ ↦ by ring)
  have hND : IntegrableOn (fun τ ↦ N τ * microDissipation ψ N x τ) (Ioc 0 t) :=
    (integrableOn_Ioc_microDissipation hN hψ hx ht).bdd_mul hN_am
      (ae_restrict_of_forall_mem measurableSet_Ioc hN_bdd)
  exact hbm1_N.sub hND

/-- Continuity of `microVariance N x` on `[0, T]` without continuity on `X`. -/
theorem continuousOn_microVariance
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) (hT : 0 ≤ T) :
    ContinuousOn (microVariance N x) (Icc 0 T) := by
  have hg_int := integrableOn_microVariance_balance_rhs hN hψ hx (right_mem_Icc.2 hT)
  have hprim := continuousOn_primitive_on_Icc hg_int
  have hinv : ContinuousOn (fun τ ↦ (N τ)⁻¹) (Icc 0 T) :=
    (hN.continuousOn.mono Icc_subset_Ici_self).inv₀ fun τ hτ ↦ (hN.pos hτ.1).ne'
  refine (hinv.mul ((continuousOn_const (c := N 0 * microVariance N x 0)).add
    hprim)).congr fun τ hτ ↦ ?_
  have heq : N τ * microVariance N x τ = N 0 * microVariance N x 0 +
      ∫ r in (0 : ℝ)..τ, ((b r (N r) * N r) * microAvgBoundaryDistSq N X x r -
        N r * microDissipation ψ N x r) := eq_add_of_sub_eq' (microVariance_balance hN hψ hx hτ)
  change microVariance N x τ = (N τ)⁻¹ * (N 0 * microVariance N x 0 +
      ∫ r in (0 : ℝ)..τ, ((b r (N r) * N r) * microAvgBoundaryDistSq N X x r -
        N r * microDissipation ψ N x r))
  rw [← heq, ← mul_assoc, inv_mul_cancel₀ (hN.pos hτ.1).ne', one_mul]

/-- Global continuity of `microVariance N x` on `[0, ∞)` without continuity on `X`. -/
theorem continuousOn_microVariance_of_global
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x) :
    ContinuousOn (microVariance N x) (Ici 0) := fun t ht ↦
  (continuousOn_microVariance hN hψ (hx (t + 1) (by linarith [show (0 : ℝ) ≤ t from ht]))
    (by linarith [show (0 : ℝ) ≤ t from ht]) t
    ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin <| mem_nhdsWithin.2
      ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun _ hu ↦ ⟨hu.2, hu.1.le⟩⟩

/-- Microscopic variance integral balance law `V(x_{t₂}) - V(x_{t₁})` on `[t₁, t₂] ⊆ [0, T]`
without continuity on `X`. -/
theorem microVariance_sub_balance
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T)
    (ht₂ : t₂ ∈ Icc 0 T) (h12 : t₁ ≤ t₂) :
    microVariance N x t₂ - microVariance N x t₁ =
      ∫ τ in t₁..t₂, (-b τ (N τ) * microVariance N x τ +
        b τ (N τ) * microAvgBoundaryDistSq N X x τ - microDissipation ψ N x τ) := by
  let g (τ : ℝ) : ℝ := (b τ (N τ) * N τ) * microAvgBoundaryDistSq N X x τ -
    N τ * microDissipation ψ N x τ
  have hg_all : IntegrableOn g (Ioc 0 t₂) :=
    integrableOn_microVariance_balance_rhs hN hψ hx ht₂
  have hg_int : IntegrableOn g (Ioc t₁ t₂) := hg_all.mono_set (Ioc_subset_Ioc_left ht₁.1)
  have hA (r : ℝ) (hr : r ∈ Icc t₁ t₂) :
      N r * microVariance N x r - N t₁ * microVariance N x t₁ = ∫ τ in t₁..r, g τ := by
    have hrT : r ∈ Icc 0 T := ⟨ht₁.1.trans hr.1, hr.2.trans ht₂.2⟩
    have hb1 := microVariance_balance hN hψ hx ht₁
    have hbr := microVariance_balance hN hψ hx hrT
    have hg0r : IntervalIntegrable g volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hrT.1).2
        (hg_all.mono_set (Ioc_subset_Ioc_right hr.2))
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg0r.mono_set (by rw [uIcc_of_le ht₁.1, uIcc_of_le hrT.1]; exact Icc_subset_Icc_right hr.1))
      (hg0r.mono_set (by rw [uIcc_of_le hr.1, uIcc_of_le hrT.1]; exact Icc_subset_Icc_left ht₁.1))
    dsimp only [g] at hadd ⊢; linarith
  have hw_cont : ContinuousOn (fun τ ↦ (N τ)⁻¹) (Icc t₁ t₂) :=
    (hN.continuousOn.mono fun _ (h : _ ∈ Icc t₁ t₂) ↦ ht₁.1.trans h.1).inv₀ fun τ hτ ↦
      (hN.pos (ht₁.1.trans hτ.1)).ne'
  have hw_deriv : ∀ τ ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun r ↦ (N r)⁻¹) (-(b τ (N τ) * N τ) / N τ ^ 2) (Icc t₁ t₂) τ :=
    fun τ hτ ↦ HasDerivWithinAt.inv
      ((hN.hasDerivWithinAt τ (ht₁.1.trans hτ.1)).mono fun _ (h : _ ∈ Icc t₁ t₂) ↦ ht₁.1.trans h.1)
      (hN.pos (ht₁.1.trans hτ.1)).ne'
  have hw'_cont : ContinuousOn (fun τ ↦ -(b τ (N τ) * N τ) / N τ ^ 2) (Icc t₁ t₂) :=
    ((hN.continuousOn_rate.mul hN.continuousOn).neg.mono fun _ (h : _ ∈ Icc t₁ t₂) ↦
      ht₁.1.trans h.1).div
      ((hN.continuousOn.mono fun _ (h : _ ∈ Icc t₁ t₂) ↦ ht₁.1.trans h.1).pow 2)
      fun τ hτ ↦ pow_ne_zero 2 (hN.pos (ht₁.1.trans hτ.1)).ne'
  have hibp := intervalIntegral_mul_add_deriv_eq_sub h12 hw_cont hw_deriv hw'_cont hg_int hA
  rw [← mul_assoc, inv_mul_cancel₀ (hN.pos ht₂.1).ne', one_mul,
    ← mul_assoc, inv_mul_cancel₀ (hN.pos ht₁.1).ne', one_mul] at hibp
  rw [hibp]; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le h12] at hτ
  have hNτ := (hN.pos (ht₁.1.trans hτ.1)).ne'; dsimp only [g]; field_simp [hNτ]; ring

end MicroVarianceBalance

end Papers.arxiv_2505_19791
