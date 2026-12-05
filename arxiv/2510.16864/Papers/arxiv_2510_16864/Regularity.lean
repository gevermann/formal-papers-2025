/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Szilard Csaba Laszlo, "Solving nonconvex optimization problems via a second order dynamical
system with unbounded damping", arXiv:2510.16864 (v1), https://arxiv.org/abs/2510.16864v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2510_16864.Lyapunov

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Asymptotic Regularity and Energy Dissipation of Strong Global Solutions

Formalization of `Theorem \ref{abstr}` (Section 4) of Szilárd Csaba László,
*Solving nonconvex optimization problems via a second order dynamical system with unbounded damping*
(`arXiv:2510.16864`).

## Main declarations

* `Papers.arxiv_2510_16864.IsStrongGlobalSolution.asymptotic_regularity`:
  `Theorem \ref{abstr}` establishing:
  1. `(1 / √(t ^ 3)) • x'' ∈ L²([t₀, ∞), H)` and `(1 / √t) • x' ∈ L²([t₀, ∞), H)`;
  2. existence of a finite limit `lim_{t → +∞} g(x(t))`;
  3. `(1 / t ^ 2) • x''(t) → 0` and `(1 / t) • x'(t) → 0` as `t → +∞`;
  4. `ODE.omegaLimitSet x ⊆ criticalPoints g`.

## Source correspondence

* `correctednewsys.tex`, Section 4:
  - `Theorem \ref{abstr}` (lines 389–507): `IsStrongGlobalSolution.asymptotic_regularity`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_16864

section AsymptoticRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Asymptotic regularity and dissipation theorem (`Theorem \ref{abstr}`)**:
for an `L`-smooth function `g : H → ℝ` bounded from below on a finite-dimensional real Hilbert
space `H` and any strong global solution `x` on `[t₀, ∞)` (`t₀ > 0`, `λ > 0`, `γ > 0`):
1. `t ↦ (1 / √(t ^ 3)) • x''(t)` and `t ↦ (1 / √t) • x'(t)` belong to `L²([t₀, ∞), H)`;
2. `lim_{t → +∞} g(x(t))` exists and is finite;
3. `lim_{t → +∞} (1 / t ^ 2) • x''(t) = 0` and `lim_{t → +∞} (1 / t) • x'(t) = 0`;
4. `ODE.omegaLimitSet x ⊆ criticalPoints g`. -/
theorem IsStrongGlobalSolution.asymptotic_regularity
    {L : ℝ} {g : H → ℝ} {grad : H → H} (hg : TauCeti.HasLipschitzGrad L g grad)
    (hbdd_g : BddBelow (range g))
    {t₀ lam gamma : ℝ} (ht₀ : 0 < t₀) (hlam : 0 < lam) (hgamma : 0 < gamma)
    {u₀ v₀ : H} {x : ℝ → H} (hx : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x) :
    MemLp (fun t ↦ (1 / Real.sqrt (t ^ 3)) • deriv (deriv x) t) 2 (volume.restrict (Ici t₀)) ∧
      MemLp (fun t ↦ (1 / Real.sqrt t) • deriv x t) 2 (volume.restrict (Ici t₀)) ∧
      (∃ g_inf : ℝ, Tendsto (fun t ↦ g (x t)) atTop (𝓝 g_inf)) ∧
      Tendsto (fun t ↦ (1 / t ^ 2) • deriv (deriv x) t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ (1 / t) • deriv x t) atTop (𝓝 0) ∧
      ODE.omegaLimitSet x ⊆ criticalPoints g := by
  obtain ⟨beta, hbeta⟩ := exists_validBeta hg.nonneg hlam hgamma
  obtain ⟨ht₀₁, h1_lt_t₁, hw_pos, hA_le, hcA_pos, hB_le, hcB_pos⟩ :=
    lyapunov_coeff_bounds hg.nonneg ht₀ hlam hgamma hbeta
  set t₁ : ℝ := lyapunovStartTime t₀ beta
  let E : ℝ → ℝ := fun s ↦
    g (trajU beta x s) +
      (1 / 2 : ℝ) * ((beta * gamma + lam) / s ^ 2 - beta * lam / s ^ 4) * ‖deriv x s‖ ^ 2
  have hE_ac : IsLocallyAbsContOn t₀ E := ac_lyapunovEnergy hg ht₀ hx
  obtain ⟨m_g, hm_g⟩ := hbdd_g
  have hE_bdd_t₁ : ∀ t ≥ t₁, m_g ≤ E t := fun t ht ↦ by
    have h1 : m_g ≤ g (trajU beta x t) := hm_g ⟨trajU beta x t, rfl⟩
    have h2 : 0 ≤ (1 / 2 : ℝ) * ((beta * gamma + lam) / t ^ 2 - beta * lam / t ^ 4) *
        ‖deriv x t‖ ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (hw_pos t ht).le) (sq_nonneg _)
    dsimp [E]; linarith
  set cA : ℝ := beta * lam - L * beta ^ 3 / 2
  set cB : ℝ := gamma - 3 * L * beta / 2
  have hf_comb_cont : ContinuousOn
      (fun s ↦ cA / s ^ 3 * ‖deriv (deriv x) s‖ ^ 2 + cB / s * ‖deriv x s‖ ^ 2) (Ici t₀) := by
    have hs_ne : ∀ s ∈ Ici t₀, s ≠ 0 := fun s hs ↦ (ht₀.trans_le hs).ne'
    have h1 : ContinuousOn (fun s : ℝ ↦ cA / s ^ 3) (Ici t₀) :=
      continuousOn_const.div (continuousOn_id.pow 3) fun s hs ↦ pow_ne_zero 3 (hs_ne s hs)
    have h2 : ContinuousOn (fun s : ℝ ↦ cB / s) (Ici t₀) :=
      continuousOn_const.div continuousOn_id hs_ne
    exact (h1.mul (hx.absCont_secondDeriv.continuousOn.norm.pow 2)).add
      (h2.mul (hx.absCont_deriv.continuousOn.norm.pow 2))
  have hint_bound : ∀ T ≥ t₁,
      ∫ s in t₁..T, (cA / s ^ 3 * ‖deriv (deriv x) s‖ ^ 2 + cB / s * ‖deriv x s‖ ^ 2) ≤
        E t₁ - m_g := fun T hT ↦ by
    have hEacT := hE_ac t₁ T ht₀₁.le hT
    have hae : ∀ᵐ s ∂volume.restrict (Icc t₁ T),
        deriv E s ≤ -(cA / s ^ 3 * ‖deriv (deriv x) s‖ ^ 2 + cB / s * ‖deriv x s‖ ^ 2) := by
      refine (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_
      have h1 := lyapunovEnergy_deriv_le hg ht₀ hbeta.1 hx (ht₀₁.trans_le hs.1)
      have h2 := mul_le_mul_of_nonneg_right (hA_le s hs.1) (sq_nonneg ‖deriv (deriv x) s‖)
      have h3 := mul_le_mul_of_nonneg_right (hB_le s hs.1) (sq_nonneg ‖deriv x s‖)
      dsimp [E] at h1 ⊢
      linarith
    have hint := intervalIntegral.integral_mono_ae_restrict hT hEacT.intervalIntegrable_deriv
      ((hf_comb_cont.mono
        (by rw [uIcc_of_le hT]; exact fun s hs ↦ ht₀₁.le.trans hs.1)).neg.intervalIntegrable) hae
    rw [hEacT.integral_deriv_eq_sub] at hint
    change E T - E t₁ ≤
      ∫ u in t₁..T, -(cA / u ^ 3 * ‖deriv (deriv x) u‖ ^ 2 + cB / u * ‖deriv x u‖ ^ 2) at hint
    rw [intervalIntegral.integral_neg] at hint
    linarith [hE_bdd_t₁ T hT]
  have hddx_int : IntegrableOn (fun s ↦ (1 / s ^ 3) * ‖deriv (deriv x) s‖ ^ 2) (Ici t₀) := by
    have hcont : ContinuousOn (fun s ↦ (1 / s ^ 3) * ‖deriv (deriv x) s‖ ^ 2) (Ici t₀) :=
      (continuousOn_const.div (continuousOn_id.pow 3) fun s hs ↦
        pow_ne_zero 3 (ht₀.trans_le hs).ne').mul (hx.absCont_secondDeriv.continuousOn.norm.pow 2)
    have hscaled :
        IntegrableOn (fun s ↦ cA * ((1 / s ^ 3) * ‖deriv (deriv x) s‖ ^ 2)) (Ici t₀) := by
      refine integrableOn_of_continuousOn_bdd_intervalIntegral (M := E t₁ - m_g) ht₀₁.le
        (continuousOn_const.mul hcont |>.congr (fun _ _ ↦ rfl))
        (fun s hs ↦ by have := ht₀.trans_le (ht₀₁.le.trans hs); positivity)
        (fun T hT ↦ ?_)
      refine (intervalIntegral.integral_mono_on hT
        ((continuousOn_const.mul hcont).mono
          (by rw [uIcc_of_le hT]; exact fun s hs ↦ ht₀₁.le.trans hs.1)).intervalIntegrable
        (hf_comb_cont.mono
          (by rw [uIcc_of_le hT]; exact fun s hs ↦ ht₀₁.le.trans hs.1)).intervalIntegrable
        fun s hs ↦ ?_).trans (hint_bound T hT)
      have hs_pos : 0 < s := ht₀.trans_le (ht₀₁.le.trans hs.1)
      have hnn : 0 ≤ cB / s * ‖deriv x s‖ ^ 2 := by positivity
      change cA * (1 / s ^ 3 * ‖deriv (deriv x) s‖ ^ 2) ≤
        cA / s ^ 3 * ‖deriv (deriv x) s‖ ^ 2 + cB / s * ‖deriv x s‖ ^ 2
      linarith [show cA * ((1 / s ^ 3) * ‖deriv (deriv x) s‖ ^ 2) =
        cA / s ^ 3 * ‖deriv (deriv x) s‖ ^ 2 by ring]
    simpa [IntegrableOn, inv_mul_cancel_left₀ hcA_pos.ne'] using hscaled.const_mul cA⁻¹
  have hdx_int : IntegrableOn (fun s ↦ (1 / s) * ‖deriv x s‖ ^ 2) (Ici t₀) := by
    have hcont : ContinuousOn (fun s ↦ (1 / s) * ‖deriv x s‖ ^ 2) (Ici t₀) :=
      (continuousOn_const.div continuousOn_id fun s hs ↦ (ht₀.trans_le hs).ne').mul
        (hx.absCont_deriv.continuousOn.norm.pow 2)
    have hscaled : IntegrableOn (fun s ↦ cB * ((1 / s) * ‖deriv x s‖ ^ 2)) (Ici t₀) := by
      refine integrableOn_of_continuousOn_bdd_intervalIntegral (M := E t₁ - m_g) ht₀₁.le
        (continuousOn_const.mul hcont |>.congr (fun _ _ ↦ rfl))
        (fun s hs ↦ by have := ht₀.trans_le (ht₀₁.le.trans hs); positivity)
        (fun T hT ↦ ?_)
      refine (intervalIntegral.integral_mono_on hT
        ((continuousOn_const.mul hcont).mono
          (by rw [uIcc_of_le hT]; exact fun s hs ↦ ht₀₁.le.trans hs.1)).intervalIntegrable
        (hf_comb_cont.mono
          (by rw [uIcc_of_le hT]; exact fun s hs ↦ ht₀₁.le.trans hs.1)).intervalIntegrable
        fun s hs ↦ ?_).trans (hint_bound T hT)
      have hs_pos : 0 < s := ht₀.trans_le (ht₀₁.le.trans hs.1)
      have hnn : 0 ≤ cA / s ^ 3 * ‖deriv (deriv x) s‖ ^ 2 := by positivity
      change cB * (1 / s * ‖deriv x s‖ ^ 2) ≤
        cA / s ^ 3 * ‖deriv (deriv x) s‖ ^ 2 + cB / s * ‖deriv x s‖ ^ 2
      linarith [show cB * ((1 / s) * ‖deriv x s‖ ^ 2) = cB / s * ‖deriv x s‖ ^ 2 by ring]
    simpa [IntegrableOn, inv_mul_cancel_left₀ hcB_pos.ne'] using hscaled.const_mul cB⁻¹
  have hmemLp_ddx : MemLp (fun t ↦ (1 / Real.sqrt (t ^ 3)) • deriv (deriv x) t) 2
      (volume.restrict (Ici t₀)) := by
    have hmeas : AEStronglyMeasurable
        (fun t ↦ (1 / Real.sqrt (t ^ 3)) • deriv (deriv x) t) (volume.restrict (Ici t₀)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ici
      exact (continuousOn_const.div ((continuousOn_id.pow 3).sqrt) fun t ht ↦
        (Real.sqrt_pos.2 (pow_pos (ht₀.trans_le ht) 3)).ne').smul
        hx.absCont_secondDeriv.continuousOn
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    refine hddx_int.congr_fun ?_ measurableSet_Ici
    intro t ht
    dsimp only
    have ht_pos : 0 < t := ht₀.trans_le ht
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div, one_div, inv_pow,
      Real.sq_sqrt (by positivity)]
  have hmemLp_dx : MemLp (fun t ↦ (1 / Real.sqrt t) • deriv x t) 2
      (volume.restrict (Ici t₀)) := by
    have hmeas : AEStronglyMeasurable
        (fun t ↦ (1 / Real.sqrt t) • deriv x t) (volume.restrict (Ici t₀)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ici
      exact (continuousOn_const.div continuousOn_id.sqrt fun t ht ↦
        (Real.sqrt_pos.2 (ht₀.trans_le ht)).ne').smul hx.absCont_deriv.continuousOn
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    refine hdx_int.congr_fun ?_ measurableSet_Ici
    intro t ht
    dsimp only
    have ht_pos : 0 < t := ht₀.trans_le ht
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div, one_div, inv_pow,
      Real.sq_sqrt ht_pos.le]
  have hE_lim : ∃ E_inf : ℝ, Tendsto E atTop (𝓝 E_inf) := by
    refine ODE.exists_tendsto_of_ae_deriv_le_integrableOn (G := fun _ ↦ 0)
      (hE_ac.mono_start ht₀₁.le) ⟨m_g, by rintro _ ⟨t, ht, rfl⟩; exact hE_bdd_t₁ t ht⟩
      (integrable_zero _ _ _) ?_
    refine (ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ ?_
    have ht_pos : 0 < t := ht₀.trans_le (ht₀₁.le.trans ht)
    have h1 := lyapunovEnergy_deriv_le hg ht₀ hbeta.1 hx (ht₀₁.trans_le ht)
    have h2 := mul_nonpos_of_nonpos_of_nonneg
      ((hA_le t ht).trans (neg_nonpos.2 (div_nonneg hcA_pos.le (by positivity))))
      (sq_nonneg ‖deriv (deriv x) t‖)
    have h3 := mul_nonpos_of_nonpos_of_nonneg
      ((hB_le t ht).trans (neg_nonpos.2 (div_nonneg hcB_pos.le ht_pos.le)))
      (sq_nonneg ‖deriv x t‖)
    dsimp [E] at h1 ⊢
    linarith
  have hdx_div_t_zero : Tendsto (fun t ↦ (1 / t) • deriv x t) atTop (𝓝 0) := by
    let F1 : ℝ → ℝ := fun t ↦ (1 / t ^ 2) * ‖deriv x t‖ ^ 2
    let G1 : ℝ → ℝ := fun t ↦ (1 / t ^ 3) * ‖deriv (deriv x) t‖ ^ 2 + (1 / t) * ‖deriv x t‖ ^ 2
    have hF1_ac : IsLocallyAbsContOn t₁ F1 := fun a b ha hab ↦ by
      have ha_pos : 0 < a := zero_lt_one.trans_le (h1_lt_t₁.le.trans ha)
      have hs_ne : ∀ s ∈ uIcc a b, s ^ 2 ≠ 0 := fun s hs ↦
        pow_ne_zero 2 (ha_pos.trans_le (uIcc_of_le hab ▸ hs).1).ne'
      have hid_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ s) a b :=
        (LipschitzWith.id.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
      have hp2_ac := hid_ac.comp_of_contDiffAt (φ := fun r : ℝ ↦ r ^ 2)
        fun _ _ ↦ (contDiff_id.pow 2).contDiffAt
      have hw1_ac :=
        ((LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval).div
        hp2_ac hs_ne
      have hnsq_ac := (hx.absCont_deriv a b (ht₀₁.le.trans ha) hab).comp_of_contDiffAt
        (φ := fun v : H ↦ ‖v‖ ^ 2) fun _ _ ↦ (contDiff_norm_sq ℝ).contDiffAt
      exact hw1_ac.smul hnsq_ac
    have hF1_int : IntegrableOn F1 (Ici t₁) := by
      refine (hdx_int.mono_set (Ici_subset_Ici.2 ht₀₁.le)).mono' ?_ ?_
      · exact ContinuousOn.aestronglyMeasurable
          ((continuousOn_const.div (continuousOn_id.pow 2) fun s hs ↦
            pow_ne_zero 2 (zero_lt_one.trans_le (h1_lt_t₁.le.trans hs)).ne').mul
            ((hx.absCont_deriv.continuousOn.mono (Ici_subset_Ici.2 ht₀₁.le)).norm.pow 2))
          measurableSet_Ici
      · refine (ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ ?_
        have ht1 : 1 ≤ t := h1_lt_t₁.le.trans ht
        rw [Real.norm_of_nonneg (by dsimp [F1]; positivity)]
        dsimp [F1]
        have hle : 1 / t ^ 2 ≤ 1 / t := one_div_le_one_div_of_le (zero_lt_one.trans_le ht1)
          (by nlinarith)
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    have hG1_int : IntegrableOn G1 (Ici t₁) :=
      (hddx_int.add hdx_int).mono_set (Ici_subset_Ici.2 ht₀₁.le)
    have hF1_deriv : ∀ᵐ t ∂volume.restrict (Ici t₁), deriv F1 t ≤ G1 t := by
      refine (ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ ?_
      have ht_gt : t₀ < t := ht₀₁.trans_le ht
      have ht_pos : 0 < t := ht₀.trans ht_gt
      have ⟨_, hd_dx⟩ := hx.hasDerivAt_and_deriv ht_gt
      have hw : HasDerivAt (fun s : ℝ ↦ 1 / s ^ 2) (-(2 / t ^ 3)) t := by
        have h0 := (hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht_pos.ne')
        exact (h0.congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ one_div (s ^ 2))).congr_deriv
          (by field_simp [ht_pos.ne']; ring)
      have hnsq : HasDerivAt (fun s ↦ ‖deriv x s‖ ^ 2) (2 * ⟪deriv (deriv x) t, deriv x t⟫) t := by
        refine ((hd_dx.inner ℝ hd_dx).congr_of_eventuallyEq (Eventually.of_forall fun s ↦
          (real_inner_self_eq_norm_sq _).symm)).congr_deriv ?_
        rw [real_inner_comm (deriv x t) (deriv (deriv x) t)]; ring
      rw [(hw.fun_mul hnsq).deriv]
      have hcs : 2 * (1 / t ^ 2) * ⟪deriv (deriv x) t, deriv x t⟫ ≤
          (1 / t ^ 3) * ‖deriv (deriv x) t‖ ^ 2 + (1 / t) * ‖deriv x t‖ ^ 2 := by
        have h1 := real_inner_le_norm (deriv (deriv x) t) (deriv x t)
        have hsq : 0 ≤ ((1 / t) * ‖deriv (deriv x) t‖ - ‖deriv x t‖) ^ 2 := sq_nonneg _
        have hmul := mul_nonneg (one_div_pos.2 ht_pos).le hsq
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (1 / t ^ 2) by positivity)
        have hexp : (1 / t) * ((1 / t) * ‖deriv (deriv x) t‖ - ‖deriv x t‖) ^ 2 =
            (1 / t ^ 3) * ‖deriv (deriv x) t‖ ^ 2 + (1 / t) * ‖deriv x t‖ ^ 2 -
              2 * (1 / t ^ 2) * (‖deriv (deriv x) t‖ * ‖deriv x t‖) := by
          field_simp [ht_pos.ne']; ring
        linarith
      have hneg : -(2 / t ^ 3) * ‖deriv x t‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) (sq_nonneg _)
      dsimp [G1]; linarith
    have hF1_lim := ODE.tendsto_zero_of_memLp_ae_deriv_le_memLp le_rfl ENNReal.one_ne_top le_rfl
      hF1_ac (fun t ht ↦ by have := h1_lt_t₁.le.trans ht; dsimp [F1]; positivity)
      (memLp_one_iff_integrable.2 hF1_int) (memLp_one_iff_integrable.2 hG1_int) hF1_deriv
    refine tendsto_zero_of_norm_sq_tendsto_zero (hF1_lim.congr' ?_)
    filter_upwards [eventually_ge_atTop t₁] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le (h1_lt_t₁.le.trans ht)
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)]
    dsimp [F1]; ring
  have hddx_div_t2_zero : Tendsto (fun t ↦ (1 / t ^ 2) • deriv (deriv x) t) atTop (𝓝 0) := by
    let F2 : ℝ → ℝ := fun t ↦ (1 / t ^ 4) * ‖deriv (deriv x) t‖ ^ 2
    let G2 : ℝ → ℝ := fun t ↦
      (2 * gamma / lam + 3 * gamma / lam + L / lam) * ((1 / t ^ 3) * ‖deriv (deriv x) t‖ ^ 2) +
        (3 * gamma / lam + L / lam) * ((1 / t) * ‖deriv x t‖ ^ 2)
    have hF2_ac : IsLocallyAbsContOn t₁ F2 := fun a b ha hab ↦ by
      have ha_pos : 0 < a := zero_lt_one.trans_le (h1_lt_t₁.le.trans ha)
      have hs_ne : ∀ s ∈ uIcc a b, s ^ 4 ≠ 0 := fun s hs ↦
        pow_ne_zero 4 (ha_pos.trans_le (uIcc_of_le hab ▸ hs).1).ne'
      have hid_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ s) a b :=
        (LipschitzWith.id.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
      have hp4_ac := hid_ac.comp_of_contDiffAt (φ := fun r : ℝ ↦ r ^ 4)
        fun _ _ ↦ (contDiff_id.pow 4).contDiffAt
      have hw4_ac :=
        ((LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval).div
        hp4_ac hs_ne
      have hnsq_ac := (hx.absCont_secondDeriv a b (ht₀₁.le.trans ha) hab).comp_of_contDiffAt
        (φ := fun v : H ↦ ‖v‖ ^ 2) fun _ _ ↦ (contDiff_norm_sq ℝ).contDiffAt
      exact hw4_ac.smul hnsq_ac
    have hF2_int : IntegrableOn F2 (Ici t₁) := by
      refine (hddx_int.mono_set (Ici_subset_Ici.2 ht₀₁.le)).mono' ?_ ?_
      · exact ContinuousOn.aestronglyMeasurable
          ((continuousOn_const.div (continuousOn_id.pow 4) fun s hs ↦
            pow_ne_zero 4 (zero_lt_one.trans_le (h1_lt_t₁.le.trans hs)).ne').mul
            ((hx.absCont_secondDeriv.continuousOn.mono (Ici_subset_Ici.2 ht₀₁.le)).norm.pow 2))
          measurableSet_Ici
      · refine (ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ ?_
        have ht1 : 1 ≤ t := h1_lt_t₁.le.trans ht
        rw [Real.norm_of_nonneg (by dsimp [F2]; positivity)]
        dsimp [F2]
        have hle : 1 / t ^ 4 ≤ 1 / t ^ 3 := one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ ht1 (by decide))
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    have hG2_int : IntegrableOn G2 (Ici t₁) :=
      (((hddx_int.mono_set (Ici_subset_Ici.2 ht₀₁.le)).const_mul _).add
        ((hdx_int.mono_set (Ici_subset_Ici.2 ht₀₁.le)).const_mul _))
    have hF2_deriv : ∀ᵐ t ∂volume.restrict (Ici t₁), deriv F2 t ≤ G2 t := by
      have h3rd := ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.2 ht₀₁.le)
        (hx.ae_norm_thirdDeriv_le hg ht₀ hlam hgamma)
      have hddx_diff : ∀ᵐ t ∂volume.restrict (Ici t₁), DifferentiableAt ℝ (deriv (deriv x)) t := by
        rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
        have hS_eq : (⋃ N : ℕ, Ioo t₁ (t₁ + ((N : ℝ) + 1))) = Ioi t₁ := by
          ext t
          simp only [mem_iUnion, mem_Ioo, mem_Ioi]
          refine ⟨fun ⟨_, h1, _⟩ ↦ h1, fun ht ↦ ?_⟩
          obtain ⟨N, hN⟩ := exists_nat_gt (t - t₁)
          exact ⟨N, ht, by linarith⟩
        rw [← hS_eq, ae_restrict_iUnion_iff]
        intro N
        let b : ℝ := t₁ + ((N : ℝ) + 1)
        have hlt : t₁ < b := by dsimp [b]; linarith [show (0 : ℝ) < (N : ℝ) + 1 by positivity]
        rw [ae_restrict_iff' measurableSet_Ioo]
        exact (hx.absCont_secondDeriv t₁ b ht₀₁.le
          hlt.le).boundedVariationOn.ae_differentiableAt_of_mem_uIcc.mono
          fun t ht hmem ↦ ht (by rw [uIcc_of_le hlt.le]; exact Ioo_subset_Icc_self hmem)
      filter_upwards [h3rd, hddx_diff, ae_restrict_mem measurableSet_Ici] with t h3le hd_ddx ht
      have ht1 : 1 ≤ t := h1_lt_t₁.le.trans ht
      have ht_pos : 0 < t := zero_lt_one.trans_le ht1
      have hw : HasDerivAt (fun s : ℝ ↦ 1 / s ^ 4) (-(4 / t ^ 5)) t := by
        have h0 := (hasDerivAt_pow 4 t).inv (pow_ne_zero 4 ht_pos.ne')
        exact (h0.congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ one_div (s ^ 4))).congr_deriv
          (by field_simp [ht_pos.ne']; ring)
      have hnsq : HasDerivAt (fun s ↦ ‖deriv (deriv x) s‖ ^ 2)
          (2 * ⟪deriv (deriv (deriv x)) t, deriv (deriv x) t⟫) t := by
        refine ((hd_ddx.hasDerivAt.inner ℝ hd_ddx.hasDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ (real_inner_self_eq_norm_sq _).symm)).congr_deriv ?_
        rw [real_inner_comm (deriv (deriv x) t) (deriv (deriv (deriv x)) t)]; ring
      rw [(hw.fun_mul hnsq).deriv]
      have hcs : ⟪deriv (deriv (deriv x)) t, deriv (deriv x) t⟫ ≤
          ‖deriv (deriv (deriv x)) t‖ * ‖deriv (deriv x) t‖ := real_inner_le_norm _ _
      have hstep1 : (1 / t ^ 4) * (2 * ⟪deriv (deriv (deriv x)) t, deriv (deriv x) t⟫) ≤
          (2 / t ^ 4) * ((3 * gamma / lam + L * t ^ 2 / lam) * ‖deriv x t‖ +
            (gamma / lam * t + 2 / t) * ‖deriv (deriv x) t‖) * ‖deriv (deriv x) t‖ := by
        have h1 := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2 / t ^ 4 by positivity)
        have h2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h3le (show 0 ≤ 2 / t ^ 4 by positivity))
          (norm_nonneg (deriv (deriv x) t))
        linarith [show (1 / t ^ 4) * (2 * ⟪deriv (deriv (deriv x)) t, deriv (deriv x) t⟫) =
          (2 / t ^ 4) * ⟪deriv (deriv (deriv x)) t, deriv (deriv x) t⟫ by ring]
      have ham1 : 2 * ‖deriv x t‖ * ‖deriv (deriv x) t‖ ≤
          ‖deriv x t‖ ^ 2 + ‖deriv (deriv x) t‖ ^ 2 := by
        nlinarith [sq_nonneg (‖deriv x t‖ - ‖deriv (deriv x) t‖)]
      have ham2 : (2 / t ^ 2) * ‖deriv x t‖ * ‖deriv (deriv x) t‖ ≤
          (1 / t) * ‖deriv x t‖ ^ 2 + (1 / t ^ 3) * ‖deriv (deriv x) t‖ ^ 2 := by
        have hsq : 0 ≤ ((1 / t) * ‖deriv (deriv x) t‖ - ‖deriv x t‖) ^ 2 := sq_nonneg _
        have hmul := mul_nonneg (one_div_pos.2 ht_pos).le hsq
        have hexp : (1 / t) * ((1 / t) * ‖deriv (deriv x) t‖ - ‖deriv x t‖) ^ 2 =
            (1 / t ^ 3) * ‖deriv (deriv x) t‖ ^ 2 + (1 / t) * ‖deriv x t‖ ^ 2 -
              (2 / t ^ 2) * ‖deriv x t‖ * ‖deriv (deriv x) t‖ := by
          field_simp [ht_pos.ne']; ring
        linarith
      have h_t4_le_t : 1 / t ^ 4 ≤ 1 / t := one_div_le_one_div_of_le ht_pos
        (by simpa using pow_le_pow_right₀ ht1 (show 1 ≤ 4 by decide))
      have h_t4_le_t3 : 1 / t ^ 4 ≤ 1 / t ^ 3 := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ ht1 (by decide))
      have hsplit :
          -(4 / t ^ 5) * ‖deriv (deriv x) t‖ ^ 2 +
            (2 / t ^ 4) * ((3 * gamma / lam + L * t ^ 2 / lam) * ‖deriv x t‖ +
              (gamma / lam * t + 2 / t) * ‖deriv (deriv x) t‖) * ‖deriv (deriv x) t‖ =
          (2 * gamma / lam) * ((1 / t ^ 3) * ‖deriv (deriv x) t‖ ^ 2) +
            (3 * gamma / lam) * ((1 / t ^ 4) * (2 * ‖deriv x t‖ * ‖deriv (deriv x) t‖)) +
            (L / lam) * ((2 / t ^ 2) * ‖deriv x t‖ * ‖deriv (deriv x) t‖) := by
        field_simp [ht_pos.ne', hlam.ne']; ring
      have hb1 : (3 * gamma / lam) * ((1 / t ^ 4) * (2 * ‖deriv x t‖ * ‖deriv (deriv x) t‖)) ≤
          (3 * gamma / lam) * ((1 / t) * ‖deriv x t‖ ^ 2 +
            (1 / t ^ 3) * ‖deriv (deriv x) t‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc (1 / t ^ 4) * (2 * ‖deriv x t‖ * ‖deriv (deriv x) t‖)
            ≤ (1 / t ^ 4) * (‖deriv x t‖ ^ 2 + ‖deriv (deriv x) t‖ ^ 2) :=
              mul_le_mul_of_nonneg_left ham1 (by positivity)
          _ = (1 / t ^ 4) * ‖deriv x t‖ ^ 2 + (1 / t ^ 4) * ‖deriv (deriv x) t‖ ^ 2 := by ring
          _ ≤ (1 / t) * ‖deriv x t‖ ^ 2 + (1 / t ^ 3) * ‖deriv (deriv x) t‖ ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_right h_t4_le_t (sq_nonneg _))
                (mul_le_mul_of_nonneg_right h_t4_le_t3 (sq_nonneg _))
      have hb2 : (L / lam) * ((2 / t ^ 2) * ‖deriv x t‖ * ‖deriv (deriv x) t‖) ≤
          (L / lam) * ((1 / t) * ‖deriv x t‖ ^ 2 + (1 / t ^ 3) * ‖deriv (deriv x) t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left ham2 (div_nonneg hg.nonneg hlam.le)
      dsimp [G2]
      linarith
    have hF2_lim := ODE.tendsto_zero_of_memLp_ae_deriv_le_memLp le_rfl ENNReal.one_ne_top le_rfl
      hF2_ac (fun t ht ↦ by have := h1_lt_t₁.le.trans ht; dsimp [F2]; positivity)
      (memLp_one_iff_integrable.2 hF2_int) (memLp_one_iff_integrable.2 hG2_int) hF2_deriv
    refine tendsto_zero_of_norm_sq_tendsto_zero (hF2_lim.congr' ?_)
    filter_upwards [eventually_ge_atTop t₁] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le (h1_lt_t₁.le.trans ht)
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)]
    dsimp [F2]; ring
  have hgrad_x_zero : Tendsto (fun t ↦ grad (x t)) atTop (𝓝 0) := by
    have h1 := hddx_div_t2_zero.const_smul (-lam)
    have h2 := hdx_div_t_zero.const_smul (-gamma)
    have hsum := h1.add h2
    rw [smul_zero, smul_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have heq := hx.eq_on_Ici hg ht₀ t ht
    rw [gradient_eq_of_hasLipschitzGrad hg] at heq
    rw [smul_smul, smul_smul, show -lam * (1 / t ^ 2) = -(lam / t ^ 2) by ring,
      show -gamma * (1 / t) = -(gamma / t) by ring, neg_smul, neg_smul]
    apply eq_of_sub_eq_zero
    calc -((lam / t ^ 2) • deriv (deriv x) t) + -((gamma / t) • deriv x t) - grad (x t)
        = -((lam / t ^ 2) • deriv (deriv x) t + (gamma / t) • deriv x t + grad (x t)) := by abel
      _ = 0 := by rw [heq, neg_zero]
  obtain ⟨E_inf, hE_tendsto⟩ := hE_lim
  have hquad_zero : Tendsto
      (fun s ↦ (1 / 2 : ℝ) * ((beta * gamma + lam) / s ^ 2 - beta * lam / s ^ 4) *
        ‖deriv x s‖ ^ 2) atTop (𝓝 0) := by
    have hnorm_sq : Tendsto (fun s ↦ ‖(1 / s) • deriv x s‖ ^ 2) atTop (𝓝 0) := by
      have hc : Continuous fun a : H ↦ ‖a‖ ^ 2 := continuous_norm.pow 2
      have h0 : (0 : ℝ) = ‖(0 : H)‖ ^ 2 := by simp
      rw [h0]
      exact (hc.tendsto (0 : H)).comp hdx_div_t_zero
    have hcoef_lim : Tendsto
        (fun s : ℝ ↦ (1 / 2 : ℝ) * ((beta * gamma + lam) - beta * lam * (1 / s ^ 2)))
        atTop (𝓝 ((1 / 2 : ℝ) * ((beta * gamma + lam) - beta * lam * 0))) := by
      have hinv2 : Tendsto (fun s : ℝ ↦ 1 / s ^ 2) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))).congr
          fun s ↦ (one_div (s ^ 2)).symm
      exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv2))
    have hprod := hcoef_lim.mul hnorm_sq
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)]
    field_simp [hs.ne']
  have hgu_lim : Tendsto (fun s ↦ g (trajU beta x s)) atTop (𝓝 E_inf) := by
    have hsub := hE_tendsto.sub hquad_zero
    rw [sub_zero] at hsub
    exact hsub.congr fun s ↦ by dsimp [E]; ring
  have hg_diff_zero : Tendsto (fun s ↦ g (trajU beta x s) - g (x s)) atTop (𝓝 0) := by
    have hbt_zero : Tendsto (fun s ↦ (beta / s) • deriv x s) atTop (𝓝 0) := by
      have hsmul := hdx_div_t_zero.const_smul beta
      rw [smul_zero] at hsmul
      exact hsmul.congr fun s ↦ by rw [smul_smul, mul_one_div]
    have hnorm_bt : Tendsto (fun s ↦ ‖(beta / s) • deriv x s‖) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ‖(0 : H)‖ := by simp
      rw [h0]
      exact (continuous_norm.tendsto (0 : H)).comp hbt_zero
    have hnorm_grad : Tendsto (fun s ↦ ‖grad (x s)‖) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ‖(0 : H)‖ := by simp
      rw [h0]
      exact (continuous_norm.tendsto (0 : H)).comp hgrad_x_zero
    have hrhs_zero : Tendsto
        (fun s ↦ ‖grad (x s)‖ * ‖(beta / s) • deriv x s‖ +
          (L / 2) * ‖(beta / s) • deriv x s‖ ^ 2) atTop (𝓝 0) := by
      have h1 := hnorm_grad.mul hnorm_bt
      have h2 := (tendsto_const_nhds (x := L / 2)).mul (hnorm_bt.pow 2)
      simpa using h1.add h2
    refine squeeze_zero_norm (fun s ↦ ?_) hrhs_zero
    rw [Real.norm_eq_abs]
    have hsand := hg.abs_sub_sub_inner_le (x s) (trajU beta x s)
    have hdiff_u : trajU beta x s - x s = (beta / s) • deriv x s := by
      rw [trajU_def, add_sub_cancel_right]
    rw [hdiff_u] at hsand
    have hcs := abs_real_inner_le_norm (grad (x s)) ((beta / s) • deriv x s)
    have habs_tri : |g (trajU beta x s) - g (x s)| ≤
        |g (trajU beta x s) - g (x s) - ⟪grad (x s), (beta / s) • deriv x s⟫| +
          |⟪grad (x s), (beta / s) • deriv x s⟫| := by
      simpa using abs_add_le
        (g (trajU beta x s) - g (x s) - ⟪grad (x s), (beta / s) • deriv x s⟫)
        ⟪grad (x s), (beta / s) • deriv x s⟫
    linarith
  have hgx_lim : Tendsto (fun s ↦ g (x s)) atTop (𝓝 E_inf) := by
    have h := hgu_lim.sub hg_diff_zero
    rw [sub_zero] at h
    exact h.congr fun s ↦ sub_sub_cancel _ _
  have homega_crit : ODE.omegaLimitSet x ⊆ criticalPoints g := by
    intro xBar hxBar
    obtain ⟨t_seq, ht_seq, hx_seq⟩ := ODE.mem_omegaLimitSet_iff_exists_seq.1 hxBar
    rw [mem_criticalPoints_iff, gradient_eq_of_hasLipschitzGrad hg]
    have hgrad_lim1 : Tendsto (fun k ↦ grad (x (t_seq k))) atTop (𝓝 (grad xBar)) :=
      (hg.continuous_grad.tendsto xBar).comp hx_seq
    have hgrad_lim2 : Tendsto (fun k ↦ grad (x (t_seq k))) atTop (𝓝 0) :=
      hgrad_x_zero.comp ht_seq
    exact tendsto_nhds_unique hgrad_lim1 hgrad_lim2
  exact ⟨hmemLp_ddx, hmemLp_dx, ⟨E_inf, hgx_lim⟩, hddx_div_t2_zero, hdx_div_t_zero, homega_crit⟩

end AsymptoticRegularity

end Papers.arxiv_2510_16864

end
