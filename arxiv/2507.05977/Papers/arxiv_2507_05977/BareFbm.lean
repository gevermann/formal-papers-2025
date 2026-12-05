module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baruch Meerson, Pavel V. Sasorov,
   "Fractional Brownian Motion with Negative Hurst Exponent", arXiv:2507.05977 (v1),
   https://arxiv.org/abs/2507.05977. Original paper copyright (c) 2025-2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_05977.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Bare Extended Fractional Brownian Motion and Riemann--Liouville Representation

This module formalizes Section 2.1 (`\label{bare}`, "Bare process") of Meerson and Sasorov
(`arXiv:2507.05977v1`) for Hurst exponent `-1 / 2 < H < 0`:

1. Ultraviolet divergence `\kappa(\tau) = D |\tau|^{2H} \to +\infty` as `\tau \to 0`
   (`\tau \neq 0`).
2. Mixed double integration of the extended fGn kernel `c(\tau_1 - \tau_2)` over disjoint past
   intervals `[a_1, t_1]` and `[a_2, t_2]` together with vanishing of boundary terms at `-\infty`
   (Eq. (7), `\label{kappa0}`).
3. Exact evaluation of the Riemann--Liouville fractional white-noise overlap integral on
   `(-\infty, \min(t_1, t_2)]` and recovery of `bareFbmAutocorr D H t_1 t_2` via `a_H^2`
   (Eqs. (8)–(9), `\label{altdef}`, `\label{aH}`).

## Main declarations

* `tendsto_bareFbmKernel_nhdsNE_zero`: ultraviolet divergence at `\tau = 0`.
* `integral_integral_mixed_deriv_abs_rpow`, `tendsto_abs_sub_rpow_atBot`: mixed double integration
  and vanishing boundary terms at `-\infty` (Eq. (7), `\label{kappa0}`).
* `riemannLiouville_kernel_integral`, `riemannLiouville_autocorr_eq_bareFbmAutocorr`:
  Riemann--Liouville white-noise integral representation (Eqs. (8)–(9), `\label{altdef}`,
  `\label{aH}`).

## Source correspondence

* `MS_JSTAT_revision2.tex` (`arXiv:2507.05977v1`): Section 2.1
  (`\label{bare}`, Eqs. (7)–(9)).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_05977

open Filter MeasureTheory Real Topology
open scoped Interval

private lemma tendsto_rpow_nhdsGT_zero_atTop {p : ℝ} (hp : p < 0) :
    Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) atTop := by
  have hpos : Tendsto (fun x : ℝ ↦ x ^ (-p)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (-p)) 0 :=
        continuousAt_rpow_const 0 (-p) (Or.inr (by linarith))
      have h0 : (0 : ℝ) ^ (-p) = 0 := Real.zero_rpow (by linarith)
      simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact Real.rpow_pos_of_pos hx _
  refine (tendsto_inv_nhdsGT_zero.comp hpos).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  simp only [Function.comp_apply]
  rw [Real.rpow_neg hx.le, inv_inv]

/-- Ultraviolet divergence of the bare extended fBm autocorrelation kernel
`\kappa(\tau) = D |\tau|^{2H}` as `\tau \to 0` (`\tau \neq 0`) for `D > 0` and `H < 0`
(Section 2.1, `\label{bare}`). -/
theorem tendsto_bareFbmKernel_nhdsNE_zero {D H : ℝ} (hD : 0 < D) (hH : H < 0) :
    Tendsto (bareFbmKernel D H) (𝓝[≠] 0) atTop := by
  have hpow : Tendsto (fun τ : ℝ ↦ |τ| ^ (2 * H)) (𝓝[≠] 0) atTop :=
    (tendsto_rpow_nhdsGT_zero_atTop (by linarith : 2 * H < 0)).comp tendsto_abs_nhdsNE_zero
  simpa [bareFbmKernel_def] using Tendsto.const_mul_atTop hD hpow

/-- Mixed double integral of the extended fGn autocorrelation kernel
`c(\tau_1 - \tau_2) / D = -2 H (2 H - 1) |\tau_1 - \tau_2|^{2H - 2}` over disjoint intervals
`[a_1, t_1]` and `[a_2, t_2]` (`a_1 < t_1 < a_2 < t_2`) (Eq. (7), `\label{kappa0}`). -/
theorem integral_integral_mixed_deriv_abs_rpow {a₁ t₁ a₂ t₂ H : ℝ}
    (ha₁ : a₁ < t₁) (ht₁a₂ : t₁ < a₂) (ha₂ : a₂ < t₂) :
    ∫ τ₁ in a₁..t₁, ∫ τ₂ in a₂..t₂, (-2 * H * (2 * H - 1) * |τ₁ - τ₂| ^ (2 * H - 2)) =
      |t₁ - t₂| ^ (2 * H) - |t₁ - a₂| ^ (2 * H) - |a₁ - t₂| ^ (2 * H) + |a₁ - a₂| ^ (2 * H) := by
  have hinner (τ₁ : ℝ) (hτ₁ : τ₁ ∈ Set.uIcc a₁ t₁) :
      ∫ τ₂ in a₂..t₂, (-2 * H * (2 * H - 1) * |τ₁ - τ₂| ^ (2 * H - 2)) =
        (-2 * H * (t₂ - τ₁) ^ (2 * H - 1)) - (-2 * H * (a₂ - τ₁) ^ (2 * H - 1)) := by
    rw [Set.uIcc_of_le ha₁.le] at hτ₁
    have hcongr : Set.EqOn
        (fun τ₂ : ℝ ↦ -2 * H * (2 * H - 1) * |τ₁ - τ₂| ^ (2 * H - 2))
        (fun τ₂ : ℝ ↦ -2 * H * (2 * H - 1) * (τ₂ - τ₁) ^ (2 * H - 2))
        (Set.uIcc a₂ t₂) := by
      intro τ₂ hτ₂; dsimp only; rw [Set.uIcc_of_le ha₂.le] at hτ₂
      have hlt : τ₁ < τ₂ := lt_of_le_of_lt hτ₁.2 (lt_of_lt_of_le ht₁a₂ hτ₂.1)
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    rw [intervalIntegral.integral_congr hcongr]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ₂ : ℝ ↦ -2 * H * (τ₂ - τ₁) ^ (2 * H - 1)) ?_ ?_
    · intro τ₂ hτ₂; rw [Set.uIcc_of_le ha₂.le] at hτ₂
      have hpos : 0 < τ₂ - τ₁ := sub_pos.mpr (lt_of_le_of_lt hτ₁.2 (lt_of_lt_of_le ht₁a₂ hτ₂.1))
      have hd1 : HasDerivAt (fun x : ℝ ↦ x - τ₁) 1 τ₂ := (hasDerivAt_id τ₂).sub_const τ₁
      refine ((hd1.rpow_const (p := 2 * H - 1) (Or.inl hpos.ne')).const_mul (-2 * H)).congr_deriv ?_
      rw [show 2 * H - 1 - 1 = 2 * H - 2 by ring]; ring
    · refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le ha₂.le]
      refine continuousOn_const.mul (ContinuousOn.rpow_const
        (continuous_id.sub continuous_const).continuousOn fun τ₂ hτ₂ ↦ Or.inl ?_)
      exact (sub_pos.mpr (lt_of_le_of_lt hτ₁.2 (lt_of_lt_of_le ht₁a₂ hτ₂.1))).ne'
  have houter (x : ℝ) (hx : t₁ < x) :
      ∫ τ₁ in a₁..t₁, (-2 * H * (x - τ₁) ^ (2 * H - 1)) =
        |t₁ - x| ^ (2 * H) - |a₁ - x| ^ (2 * H) := by
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ₁ : ℝ ↦ (x - τ₁) ^ (2 * H))
      (f' := fun τ₁ : ℝ ↦ -2 * H * (x - τ₁) ^ (2 * H - 1)) (a := a₁) (b := t₁) ?_ ?_
    · rw [hval, abs_of_neg (sub_neg.mpr hx), neg_sub,
        abs_of_neg (sub_neg.mpr (ha₁.trans hx)), neg_sub]
    · intro τ₁ hτ₁; rw [Set.uIcc_of_le ha₁.le] at hτ₁
      have hpos : 0 < x - τ₁ := sub_pos.mpr (lt_of_le_of_lt hτ₁.2 hx)
      have hd1 : HasDerivAt (fun u : ℝ ↦ x - u) (-1) τ₁ := (hasDerivAt_id τ₁).const_sub x
      exact (hd1.rpow_const (p := 2 * H) (Or.inl hpos.ne')).congr_deriv (by ring)
    · refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le ha₁.le]
      refine continuousOn_const.mul (ContinuousOn.rpow_const
        (continuous_const.sub continuous_id).continuousOn fun τ₁ hτ₁ ↦ Or.inl ?_)
      exact (sub_pos.mpr (lt_of_le_of_lt hτ₁.2 hx)).ne'
  have hint_t₂ :
      IntervalIntegrable (fun τ₁ : ℝ ↦ -2 * H * (t₂ - τ₁) ^ (2 * H - 1)) volume a₁ t₁ := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le ha₁.le]
    refine continuousOn_const.mul (ContinuousOn.rpow_const
      (continuous_const.sub continuous_id).continuousOn fun τ₁ hτ₁ ↦ Or.inl ?_)
    exact (sub_pos.mpr (lt_of_le_of_lt hτ₁.2 (ht₁a₂.trans ha₂))).ne'
  have hint_a₂ :
      IntervalIntegrable (fun τ₁ : ℝ ↦ -2 * H * (a₂ - τ₁) ^ (2 * H - 1)) volume a₁ t₁ := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le ha₁.le]
    refine continuousOn_const.mul (ContinuousOn.rpow_const
      (continuous_const.sub continuous_id).continuousOn fun τ₁ hτ₁ ↦ Or.inl ?_)
    exact (sub_pos.mpr (lt_of_le_of_lt hτ₁.2 ht₁a₂)).ne'
  rw [intervalIntegral.integral_congr hinner,
    intervalIntegral.integral_sub hint_t₂ hint_a₂,
    houter t₂ (ht₁a₂.trans ha₂), houter a₂ ht₁a₂]
  ring

/-- Vanishing of each boundary term `|x - a|^{2H} \to 0` as `a \to -\infty` for `H < 0`
(Eq. (7), `\label{kappa0}`). -/
theorem tendsto_abs_sub_rpow_atBot {H : ℝ} (hH : H < 0) (x : ℝ) :
    Tendsto (fun a : ℝ ↦ |x - a| ^ (2 * H)) atBot (𝓝 0) := by
  have hsub : Tendsto (fun a : ℝ ↦ x - a) atBot atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_left atBot x tendsto_neg_atBot_atTop
  have habs : Tendsto (fun a : ℝ ↦ |x - a|) atBot atTop := tendsto_abs_atTop_atTop.comp hsub
  have hinv : Tendsto (fun y : ℝ ↦ y ^ (2 * H)) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun z : ℝ ↦ z ^ (-(2 * H))) 0 :=
      continuousAt_rpow_const 0 (-(2 * H)) (Or.inr (by linarith))
    have h0 : (0 : ℝ) ^ (-(2 * H)) = 0 := Real.zero_rpow (by linarith)
    have ht0 : Tendsto (fun z : ℝ ↦ z ^ (-(2 * H))) (𝓝[>] 0) (𝓝 0) := by
      simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine (ht0.comp tendsto_inv_atTop_nhdsGT_zero).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    simp only [Function.comp_apply]
    rw [Real.inv_rpow hy.le, ← Real.rpow_neg hy.le, neg_neg]
  exact hinv.comp habs

private lemma riemannLiouville_kernel_integral_of_lt {H t₁ t₂ : ℝ}
    (hH₁ : -1 / 2 < H) (hH₀ : H < 0) (hlt : t₁ < t₂) :
    ∫ s in Set.Iic (min t₁ t₂), (t₁ - s) ^ (H - 1 / 2) * (t₂ - s) ^ (H - 1 / 2) =
      (2 : ℝ) ^ (-2 * H - 1) * Real.Gamma (-H) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi *
        |t₁ - t₂| ^ (2 * H) := by
  set δ : ℝ := t₂ - t₁
  have hδ : 0 < δ := sub_pos.mpr hlt
  rw [min_eq_left hlt.le, show |t₁ - t₂| = δ by rw [abs_of_neg (sub_neg.mpr hlt), neg_sub],
    integral_Iic_eq_integral_Iio]
  have hsub1 :
      ∫ s in Set.Iio t₁, (t₁ - s) ^ (H - 1 / 2) * (t₂ - s) ^ (H - 1 / 2) =
        ∫ u in Set.Ioi (0 : ℝ), u ^ (H - 1 / 2) * (δ + u) ^ (H - 1 / 2) := by
    have hmp : MeasurePreserving (fun s : ℝ ↦ t₁ - s) volume volume :=
      Measure.measurePreserving_sub_left volume t₁
    have h := hmp.setIntegral_preimage_emb (Homeomorph.subLeft t₁).measurableEmbedding
      (fun u : ℝ ↦ u ^ (H - 1 / 2) * (δ + u) ^ (H - 1 / 2)) (Set.Ioi (0 : ℝ))
    have himg : (fun s : ℝ ↦ t₁ - s) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio t₁ := by ext s; simp
    rw [himg] at h
    refine Eq.trans ?_ h
    refine setIntegral_congr_fun measurableSet_Iio fun s _ ↦ ?_
    rw [show δ + (t₁ - s) = t₂ - s by dsimp only [δ]; ring]
  have hscale :
      ∫ u in Set.Ioi (0 : ℝ), u ^ (H - 1 / 2) * (δ + u) ^ (H - 1 / 2) =
        δ ^ (2 * H) * ∫ x in Set.Ioi (0 : ℝ), x ^ (H - 1 / 2) * (1 + x) ^ (H - 1 / 2) := by
    have hcomp := integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ u ^ (H - 1 / 2) * (δ + u) ^ (H - 1 / 2)) 0 hδ
    rw [mul_zero, smul_eq_mul] at hcomp
    have hcongr : Set.EqOn
        (fun x : ℝ ↦ (δ * x) ^ (H - 1 / 2) * (δ + δ * x) ^ (H - 1 / 2))
        (fun x : ℝ ↦ δ ^ (2 * H - 1) * (x ^ (H - 1 / 2) * (1 + x) ^ (H - 1 / 2)))
        (Set.Ioi (0 : ℝ)) := by
      intro x hx; dsimp only; have hx_pos : 0 < x := hx
      rw [show δ + δ * x = δ * (1 + x) by ring,
        Real.mul_rpow hδ.le hx_pos.le, Real.mul_rpow hδ.le (by linarith)]
      have hp : δ ^ (H - 1 / 2) * δ ^ (H - 1 / 2) = δ ^ (2 * H - 1) := by
        rw [← Real.rpow_add hδ]; ring_nf
      calc δ ^ (H - 1 / 2) * x ^ (H - 1 / 2) * (δ ^ (H - 1 / 2) * (1 + x) ^ (H - 1 / 2))
          = (δ ^ (H - 1 / 2) * δ ^ (H - 1 / 2)) * (x ^ (H - 1 / 2) * (1 + x) ^ (H - 1 / 2)) := by
              ring
        _ = δ ^ (2 * H - 1) * (x ^ (H - 1 / 2) * (1 + x) ^ (H - 1 / 2)) := by rw [hp]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul] at hcomp
    have hmul := congrArg (δ * ·) hcomp
    rw [← mul_assoc] at hmul
    rw [← mul_assoc δ δ⁻¹, mul_inv_cancel₀ hδ.ne', one_mul] at hmul
    have hpow2H : δ * δ ^ (2 * H - 1) = δ ^ (2 * H) := by
      rw [← Real.rpow_one_add' hδ.le (by linarith : (1 : ℝ) + (2 * H - 1) ≠ 0)]; ring_nf
    rw [hpow2H] at hmul; exact hmul.symm
  have hbeta :
      ∫ x in Set.Ioi (0 : ℝ), x ^ (H - 1 / 2) * (1 + x) ^ (H - 1 / 2) =
        ProbabilityTheory.beta (H + 1 / 2) (-2 * H) := by
    have h := TauCeti.integral_rpow_mul_one_add_rpow (by linarith : 0 < H + 1 / 2)
      (by linarith : 0 < -2 * H)
    rwa [show H + 1 / 2 - 1 = H - 1 / 2 by ring,
      show -(H + 1 / 2 + -2 * H) = H - 1 / 2 by ring] at h
  have hdup : Real.Gamma (-H) * Real.Gamma (1 / 2 - H) =
      Real.Gamma (-2 * H) * (2 : ℝ) ^ (2 * H + 1) * Real.sqrt Real.pi := by
    have h := Real.Gamma_mul_Gamma_add_half (-H)
    rwa [show -H + 1 / 2 = 1 / 2 - H by ring, show 2 * (-H) = -2 * H by ring,
      show 1 - -2 * H = 2 * H + 1 by ring] at h
  have hG1_ne : Real.Gamma (1 / 2 - H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h2pow_ne : (2 : ℝ) ^ (2 * H + 1) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have h2inv : ((2 : ℝ) ^ (2 * H + 1))⁻¹ = (2 : ℝ) ^ (-2 * H - 1) := by
    rw [← Real.rpow_neg zero_le_two]; ring_nf
  have hbeta_val : ProbabilityTheory.beta (H + 1 / 2) (-2 * H) =
      (2 : ℝ) ^ (-2 * H - 1) * Real.Gamma (-H) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi := by
    rw [ProbabilityTheory.beta, show H + 1 / 2 + -2 * H = 1 / 2 - H by ring]
    have hG2H : Real.Gamma (-2 * H) =
        (2 : ℝ) ^ (-2 * H - 1) * Real.Gamma (-H) * Real.Gamma (1 / 2 - H) / Real.sqrt Real.pi := by
      rw [← h2inv]; field_simp [h2pow_ne, hsqrt_ne] at hdup ⊢; linarith
    rw [hG2H]; field_simp [hG1_ne, hsqrt_ne]
    exact mul_div_cancel_right₀ _ (by rw [show (1 - H * 2) / 2 = 1 / 2 - H by ring]; exact hG1_ne)
  rw [hsub1, hscale, hbeta, hbeta_val]; ring

/-- Overlap integral of the Riemann--Liouville power-law kernel on `(-\infty, \min(t_1, t_2)]`
for `-1 / 2 < H < 0` and `t_1 \neq t_2` (Eq. (8), `\label{altdef}`). -/
theorem riemannLiouville_kernel_integral {H t₁ t₂ : ℝ}
    (hH₁ : -1 / 2 < H) (hH₀ : H < 0) (ht : t₁ ≠ t₂) :
    ∫ s in Set.Iic (min t₁ t₂), (t₁ - s) ^ (H - 1 / 2) * (t₂ - s) ^ (H - 1 / 2) =
      (2 : ℝ) ^ (-2 * H - 1) * Real.Gamma (-H) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi *
        |t₁ - t₂| ^ (2 * H) := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact riemannLiouville_kernel_integral_of_lt hH₁ hH₀ hlt
  · exact (ht rfl).elim
  · have hsymm :
        (∫ s in Set.Iic (min t₁ t₂), (t₁ - s) ^ (H - 1 / 2) * (t₂ - s) ^ (H - 1 / 2)) =
          ∫ s in Set.Iic (min t₂ t₁), (t₂ - s) ^ (H - 1 / 2) * (t₁ - s) ^ (H - 1 / 2) := by
      rw [min_comm]; exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ mul_comm _ _
    rw [hsymm, riemannLiouville_kernel_integral_of_lt hH₁ hH₀ hgt, abs_sub_comm]

/-- Equivalence between the Riemann--Liouville white-noise autocorrelation
`a_H^2 \int_{-\infty}^{\min(t_1, t_2)} (t_1 - s)^{H - 1/2} (t_2 - s)^{H - 1/2}\,ds` and
`bareFbmAutocorr D H t_1 t_2` for `-1 / 2 < H < 0`, `0 \le D`, and `t_1 \neq t_2`
(Eqs. (8)–(9), `\label{altdef}`, `\label{aH}`). -/
theorem riemannLiouville_autocorr_eq_bareFbmAutocorr {D H t₁ t₂ : ℝ}
    (hD : 0 ≤ D) (hH₁ : -1 / 2 < H) (hH₀ : H < 0) (ht : t₁ ≠ t₂) :
    (riemannLiouvilleCoeff D H) ^ 2 *
        ∫ s in Set.Iic (min t₁ t₂), (t₁ - s) ^ (H - 1 / 2) * (t₂ - s) ^ (H - 1 / 2) =
      bareFbmAutocorr D H t₁ t₂ := by
  rw [riemannLiouvilleCoeff_sq hD hH₁ hH₀, riemannLiouville_kernel_integral hH₁ hH₀ ht,
    bareFbmAutocorr_apply]
  have h2_prod : (2 : ℝ) ^ (2 * H + 1) * (2 : ℝ) ^ (-2 * H - 1) = 1 := by
    rw [← Real.rpow_add zero_lt_two, show 2 * H + 1 + (-2 * H - 1) = 0 by ring, Real.rpow_zero]
  have hG1_ne : Real.Gamma (-H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2_ne : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  calc Real.sqrt Real.pi * D * (2 : ℝ) ^ (2 * H + 1) /
        (Real.Gamma (-H) * Real.Gamma (H + 1 / 2)) *
        ((2 : ℝ) ^ (-2 * H - 1) * Real.Gamma (-H) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi *
          |t₁ - t₂| ^ (2 * H))
      = D * ((2 : ℝ) ^ (2 * H + 1) * (2 : ℝ) ^ (-2 * H - 1)) *
          (Real.Gamma (-H) / Real.Gamma (-H)) *
          (Real.Gamma (H + 1 / 2) / Real.Gamma (H + 1 / 2)) *
          (Real.sqrt Real.pi / Real.sqrt Real.pi) * |t₁ - t₂| ^ (2 * H) := by ring
    _ = D * 1 * 1 * 1 * 1 * |t₁ - t₂| ^ (2 * H) := by
          rw [h2_prod, div_self hG1_ne, div_self hG2_ne, div_self hpi_ne]
    _ = D * |t₁ - t₂| ^ (2 * H) := by ring

end Papers.arxiv_2507_05977

end
