module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantan Choudhury, Nicolas Loizou,
   "Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems", arXiv:2510.22421,
   https://arxiv.org/abs/2510.22421v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22421/README.md.
-/

public import Papers.arxiv_2510_22421.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2510_22421.SegmentIntegral
import Papers.arxiv_2510_22421.TechLemmas
import TauCeti.Analysis.ODE.Gronwall

/-!
# Proposition 3.1: Gradient/Operator Norm Bounds Without Segment Maximum (`arXiv:2510.22421`)

Formalizes Proposition 3.1 (`\label{prop:equiv_formulation}`, Eqs. `\eqref{eq:alpha=1}` and
`\eqref{eq:alpha(0,1)}`) from Sayantan Choudhury and Nicolas Loizou, *Extragradient Method for
$(L_0, L_1)$-Lipschitz Root-finding Problems* (`arXiv:2510.22421`).

## Main declarations

- `Papers.arxiv_2510_22421.IsAlphaSymL0L1.norm_sub_le_exp`: `\eqref{eq:alpha=1}` for `α = 1`,
  `‖F x - F y‖ ≤ (L₀ + L₁ ‖F x‖) * exp (L₁ ‖x - y‖) * ‖x - y‖`.
- `Papers.arxiv_2510_22421.IsAlphaSymL0L1.norm_sub_le_exp_right`: symmetric version with `‖F y‖`.
- `Papers.arxiv_2510_22421.IsAlphaSymL0L1.norm_sub_le_alpha`: `\eqref{eq:alpha(0,1)}` for
  `α ∈ (0, 1)`.

## Source correspondence

- Proposition 3.1, Eq. `\eqref{eq:alpha=1}`:
  `IsAlphaSymL0L1.norm_sub_le_exp`, `IsAlphaSymL0L1.norm_sub_le_exp_right`.
- Proposition 3.1, Eq. `\eqref{eq:alpha(0,1)}`:
  `IsAlphaSymL0L1.norm_sub_le_alpha`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2510_22421

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

section Proposition31

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma rpow_add_rpow_le_two_rpow_one_sub {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    a ^ α + b ^ α ≤ (2 : ℝ) ^ (1 - α) * (a + b) ^ α := by
  have h := rpow_add_rpow_le_two_mul_of_lt (a := a ^ α) (b := b ^ α)
    (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _) one_pos ((one_le_div hα0).mpr hα1)
  have h1 : ((a ^ α) ^ (1 : ℝ) + (b ^ α) ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) = a ^ α + b ^ α := by
    simp
  have h2 : ((a ^ α) ^ (1 / α) + (b ^ α) ^ (1 / α)) ^ (1 / (1 / α)) = (a + b) ^ α := by
    rw [← Real.rpow_mul ha, ← Real.rpow_mul hb, mul_one_div_cancel hα0.ne', Real.rpow_one,
      Real.rpow_one, one_div_div, div_one]
  rw [h1, h2, one_div_one, one_div_div, div_one] at h
  exact h

/-- Proposition 3.1 (`\label{prop:equiv_formulation}`, Eq. `\eqref{eq:alpha=1}`): for any
`1`-symmetric `(L₀, L₁)`-Lipschitz operator `F : E → E`,
`‖F x - F y‖ ≤ (L₀ + L₁ * ‖F x‖) * Real.exp (L₁ * ‖x - y‖) * ‖x - y‖` for all `x, y : E`. -/
theorem IsAlphaSymL0L1.norm_sub_le_exp {L₀ L₁ : ℝ} {F : E → E} (hF : IsAlphaSymL0L1 1 L₀ L₁ F)
    (x y : E) :
    ‖F x - F y‖ ≤ (L₀ + L₁ * ‖F x‖) * Real.exp (L₁ * ‖x - y‖) * ‖x - y‖ := by
  have hL₀ : 0 ≤ L₀ := hF.L₀_nonneg
  have hL₁ : 0 ≤ L₁ := hF.L₁_nonneg
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hint := (isAlphaSymL0L1_iff_integral hF.continuousOn_segment).mp hF |>.2.2.2.2
  let pt : ℝ → E := fun θ ↦ θ • y + (1 - θ) • x
  have hpt0 : pt 0 = x := by simp [pt]
  have hpt1 : pt 1 = y := by simp [pt]
  have hcont_line : ContinuousOn (fun θ : ℝ ↦ ‖F (pt θ)‖) (Icc 0 1) :=
    (hF.continuousOn_segment y x).norm
  have hint_full : IntervalIntegrable (fun u : ℝ ↦ ‖F (pt u)‖) volume 0 1 :=
    hcont_line.intervalIntegrable_of_Icc zero_le_one
  let H : ℝ → ℝ := fun θ ↦ L₀ * θ + L₁ * ∫ u in (0 : ℝ)..θ, ‖F (pt u)‖
  have hH_cont : ContinuousOn H (Icc (0 : ℝ) 1) := by
    refine (continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul ?_)
    have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (a := (0 : ℝ)) (b := 1) (f := fun u : ℝ ↦ ‖F (pt u)‖)
      (by simpa only [uIcc_of_le zero_le_one] using hcont_line.integrableOn_Icc)
    simpa only [uIcc_of_le zero_le_one] using hc
  have hF_le_H : ∀ θ ∈ Icc (0 : ℝ) 1, ‖F (pt θ) - F x‖ ≤ H θ * ‖x - y‖ := fun θ hθ ↦ by
    rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
    · simp [H, hpt0]
    · have hseg := hint (pt θ) x
      have hseg_eq : ∀ τ : ℝ, τ • pt θ + (1 - τ) • x = pt (τ * θ) := fun τ ↦ by
        simp only [pt]; module
      have hdiff_eq : pt θ - x = θ • (y - x) := by simp only [pt]; module
      simp_rw [hseg_eq, Real.rpow_one] at hseg
      rw [hdiff_eq, norm_smul, Real.norm_of_nonneg hθ_pos.le, norm_sub_rev y x] at hseg
      have hch : ∫ τ in (0 : ℝ)..1, ‖F (pt (τ * θ))‖ =
          θ⁻¹ * ∫ u in (0 : ℝ)..θ, ‖F (pt u)‖ := by
        have h1 := intervalIntegral.integral_comp_mul_right (fun u ↦ ‖F (pt u)‖)
          hθ_pos.ne' (a := (0 : ℝ)) (b := 1)
        simpa [zero_mul, one_mul, smul_eq_mul, mul_comm θ⁻¹] using h1
      rw [hch] at hseg
      refine hseg.trans_eq ?_
      dsimp only [H]
      field_simp [hθ_pos.ne']
  have hgron_H : ∀ θ ∈ Icc (0 : ℝ) 1,
      H θ ≤ (L₀ + L₁ * ‖F x‖) + (L₁ * ‖x - y‖) * ∫ u in (0 : ℝ)..θ, H u := by
    intro θ hθ
    have hsub : uIcc (0 : ℝ) θ ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le hθ.1, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right hθ.2
    have hmono : ∫ u in (0 : ℝ)..θ, ‖F (pt u)‖ ≤
        ∫ u in (0 : ℝ)..θ, (‖F x‖ + H u * ‖x - y‖) := by
      refine intervalIntegral.integral_mono_on hθ.1 (hint_full.mono_set hsub)
        (intervalIntegrable_const.add ((hH_cont.mono
          (Icc_subset_Icc_right hθ.2)).intervalIntegrable_of_Icc hθ.1 |>.mul_const _))
        fun u hu ↦ ?_
      have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hθ.2⟩
      calc ‖F (pt u)‖ = ‖(F (pt u) - F x) + F x‖ := by abel_nf
        _ ≤ ‖F (pt u) - F x‖ + ‖F x‖ := norm_add_le _ _
        _ ≤ H u * ‖x - y‖ + ‖F x‖ := by linarith [hF_le_H u hu01]
        _ = ‖F x‖ + H u * ‖x - y‖ := by ring
    have hsum_int : ∫ u in (0 : ℝ)..θ, (‖F x‖ + H u * ‖x - y‖) =
        ‖F x‖ * θ + (∫ u in (0 : ℝ)..θ, H u) * ‖x - y‖ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (((hH_cont.mono (Icc_subset_Icc_right hθ.2)).intervalIntegrable_of_Icc hθ.1).mul_const _),
        intervalIntegral.integral_const, intervalIntegral.integral_mul_const]
      simp [smul_eq_mul, mul_comm]
    dsimp only [H]
    rw [hsum_int] at hmono
    have hLθ : L₀ * θ ≤ L₀ := mul_le_of_le_one_right hL₀ hθ.2
    have hFθ : L₁ * (‖F x‖ * θ) ≤ L₁ * ‖F x‖ := by
      have : ‖F x‖ * θ ≤ ‖F x‖ := mul_le_of_le_one_right (norm_nonneg _) hθ.2
      exact mul_le_mul_of_nonneg_left this hL₁
    nlinarith [hmono, hL₁]
  have hH1 := TauCeti.le_mul_exp_of_le_add_mul_integral hH_cont (by positivity) hgron_H 1
    (right_mem_Icc.mpr zero_le_one)
  simp only [sub_zero, mul_one] at hH1
  have hFx_Fy := hF_le_H 1 (right_mem_Icc.mpr zero_le_one)
  rw [hpt1, norm_sub_rev] at hFx_Fy
  exact hFx_Fy.trans (mul_le_mul_of_nonneg_right hH1 (norm_nonneg _))

/-- Symmetric version of Proposition 3.1 (`α = 1`) with `‖F y‖` on the right-hand side. -/
theorem IsAlphaSymL0L1.norm_sub_le_exp_right {L₀ L₁ : ℝ} {F : E → E}
    (hF : IsAlphaSymL0L1 1 L₀ L₁ F) (x y : E) :
    ‖F x - F y‖ ≤ (L₀ + L₁ * ‖F y‖) * Real.exp (L₁ * ‖x - y‖) * ‖x - y‖ := by
  simpa only [norm_sub_rev] using hF.norm_sub_le_exp y x

/-- Helper for Proposition 3.1 (`α ∈ (0, 1)`): if `w : [0, 1] → ℝ` is continuous, positive,
monotone increasing, and `w(t) - w(s) ≤ A * ∫_s^t w(u) ^ α du` for `0 ≤ s ≤ t ≤ 1`, then
`w(1) ^ (1 - α) ≤ w(0) ^ (1 - α) + (1 - α) * A`. -/
private lemma rpow_one_sub_le_of_sub_le_integral_rpow {w : ℝ → ℝ} {α A : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hA : 0 ≤ A)
    (hw_cont : ContinuousOn w (Icc 0 1)) (hw_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < w t)
    (hw_mono : MonotoneOn w (Icc 0 1))
    (hinc : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      w t - w s ≤ A * ∫ u in s..t, w u ^ α) :
    w 1 ^ (1 - α) ≤ w 0 ^ (1 - α) + (1 - α) * A := by
  have h1a : 0 < 1 - α := sub_pos.mpr hα1
  have hw01 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t := fun t ht ↦ (hw_pos t ht).le
  have heps : ∀ ε > 0, w 1 ^ (1 - α) ≤ w 0 ^ (1 - α) + (1 - α) * A * (1 + ε) := by
    intro ε hε
    have hw_min : ∀ t ∈ Icc (0 : ℝ) 1, w 0 ≤ w t := fun t ht ↦
      hw_mono (left_mem_Icc.mpr zero_le_one) ht ht.1
    have hw0_pos : 0 < w 0 := hw_pos 0 (left_mem_Icc.mpr zero_le_one)
    have hcont_pow : ContinuousAt (fun d : ℝ ↦ (1 + d / w 0) ^ α) 0 := by
      have hne : (1 : ℝ) + 0 / w 0 ≠ 0 := by norm_num
      have hinner : ContinuousAt (fun d : ℝ ↦ 1 + d / w 0) 0 :=
        continuousAt_const.add (continuousAt_id.div_const (w 0))
      exact ContinuousAt.comp (f := fun d : ℝ ↦ 1 + d / w 0) (g := fun t : ℝ ↦ t ^ α)
        (Real.continuousAt_rpow_const ((1 : ℝ) + 0 / w 0) α (Or.inl hne)) hinner
    obtain ⟨η, hη_pos, hη_bound⟩ := Metric.tendsto_nhds_nhds.mp hcont_pow.tendsto ε hε
    have hpow_eta : (1 + (η / 2) / w 0) ^ α < 1 + ε := by
      have h0 : (1 + (0 : ℝ) / w 0) ^ α = 1 := by simp
      have hd := hη_bound (x := η / 2) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hη_pos)]
        linarith)
      rw [h0, Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).2]
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous hw_cont
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (η / 2) (half_pos hη_pos)
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
    have hM_pos : 0 < M := by
      by_contra h0
      have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
      rw [hM0, Nat.cast_zero] at hM
      linarith [div_pos one_pos hδ_pos]
    have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have hinv_lt : (1 : ℝ) / M < δ := by
      rw [div_lt_iff₀ hM_real]
      rw [div_lt_iff₀ hδ_pos] at hM
      linarith
    let t : ℕ → ℝ := fun i ↦ (i : ℝ) / M
    have ht_mem : ∀ i ≤ M, t i ∈ Icc (0 : ℝ) 1 := fun i hi ↦
      ⟨div_nonneg (Nat.cast_nonneg _) hM_real.le,
        div_le_one_of_le₀ (by exact_mod_cast hi) hM_real.le⟩
    have hstep : ∀ i < M,
        w (t (i + 1)) ^ (1 - α) - w (t i) ^ (1 - α) ≤
          (1 - α) * A * (1 + ε) / M := by
      intro i hi
      have hti : t i ∈ Icc (0 : ℝ) 1 := ht_mem i hi.le
      have hti1 : t (i + 1) ∈ Icc (0 : ℝ) 1 := ht_mem (i + 1) (Nat.succ_le_of_lt hi)
      have hle_t : t i ≤ t (i + 1) := by
        dsimp only [t]; rw [Nat.cast_succ]
        exact div_le_div_of_nonneg_right (by linarith) hM_real.le
      have hlen : t (i + 1) - t i = 1 / (M : ℝ) := by
        dsimp only [t]; rw [Nat.cast_succ]; ring
      have hw_diff_pos : w (t i) ≤ w (t (i + 1)) := hw_mono hti hti1 hle_t
      have hw_ti_pos : 0 < w (t i) := hw_pos (t i) hti
      have hw_ti1_pos : 0 < w (t (i + 1)) := hw_pos (t (i + 1)) hti1
      have hconc : w (t (i + 1)) ^ (1 - α) - w (t i) ^ (1 - α) ≤
          (1 - α) * w (t i) ^ (-α) * (w (t (i + 1)) - w (t i)) := by
        have hratio : (w (t (i + 1)) / w (t i)) ^ (1 - α) - 1 ≤
            (1 - α) * (w (t (i + 1)) / w (t i) - 1) := by
          have hconj : (1 / (1 - α)).HolderConjugate (1 / α) := by
            rw [Real.holderConjugate_iff]
            refine ⟨by rw [one_lt_div h1a]; linarith, ?_⟩
            field_simp [hα0.ne', h1a.ne']
            ring
          have hy := Real.young_inequality ((w (t (i + 1)) / w (t i)) ^ (1 - α)) 1 hconj
          have hbase_nn : 0 ≤ w (t (i + 1)) / w (t i) := by positivity
          have hy' : (w (t (i + 1)) / w (t i)) ^ (1 - α) ≤
              (w (t (i + 1)) / w (t i)) * (1 - α) + α := by
            have h1 : |((w (t (i + 1)) / w (t i)) ^ (1 - α))| ^ (1 / (1 - α)) =
                w (t (i + 1)) / w (t i) := by
              rw [abs_of_nonneg (Real.rpow_nonneg hbase_nn _), ← Real.rpow_mul hbase_nn,
                mul_one_div_cancel h1a.ne', Real.rpow_one]
            rw [mul_one, h1] at hy
            simpa [abs_of_nonneg zero_le_one, Real.one_rpow, div_eq_inv_mul, one_div, inv_inv,
              mul_comm] using hy
          linarith
        have hmul := mul_le_mul_of_nonneg_left hratio (Real.rpow_pos_of_pos hw_ti_pos (1 - α)).le
        have hlhs_rew : w (t i) ^ (1 - α) * ((w (t (i + 1)) / w (t i)) ^ (1 - α) - 1) =
            w (t (i + 1)) ^ (1 - α) - w (t i) ^ (1 - α) := by
          rw [mul_sub, mul_one, Real.div_rpow hw_ti1_pos.le hw_ti_pos.le,
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos hw_ti_pos (1 - α)).ne']
        have hrhs_rew : w (t i) ^ (1 - α) * ((1 - α) * (w (t (i + 1)) / w (t i) - 1)) =
            (1 - α) * w (t i) ^ (-α) * (w (t (i + 1)) - w (t i)) := by
          have hsplit : w (t i) ^ (1 - α) * (w (t i))⁻¹ = w (t i) ^ (-α) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hw_ti_pos]
            congr 1; ring
          calc w (t i) ^ (1 - α) * ((1 - α) * (w (t (i + 1)) / w (t i) - 1))
              = (1 - α) * (w (t i) ^ (1 - α) * (w (t i))⁻¹) * (w (t (i + 1)) - w (t i)) := by
                  field_simp [hw_ti_pos.ne']
            _ = (1 - α) * w (t i) ^ (-α) * (w (t (i + 1)) - w (t i)) := by rw [hsplit]
        rwa [hlhs_rew, hrhs_rew] at hmul
      have hw_inc : w (t (i + 1)) - w (t i) ≤ A * (1 / (M : ℝ)) * w (t (i + 1)) ^ α := by
        have hi0 := hinc (t i) (t (i + 1)) hti.1 hle_t hti1.2
        have hint_sub : IntervalIntegrable (fun u ↦ w u ^ α) volume (t i) (t (i + 1)) :=
          ((hw_cont.mono (Icc_subset_Icc hti.1 hti1.2)).rpow_const
            fun u _ ↦ Or.inr hα0.le).intervalIntegrable_of_Icc hle_t
        have hmono_u := intervalIntegral.integral_mono_on hle_t hint_sub intervalIntegrable_const
          fun u hu ↦ Real.rpow_le_rpow (hw01 u ⟨hti.1.trans hu.1, hu.2.trans hti1.2⟩)
            (hw_mono ⟨hti.1.trans hu.1, hu.2.trans hti1.2⟩ hti1 hu.2) hα0.le
        rw [intervalIntegral.integral_const, hlen, smul_eq_mul] at hmono_u
        refine hi0.trans (mul_le_mul_of_nonneg_left hmono_u hA |>.trans_eq ?_)
        ring
      have hdist : dist (t (i + 1)) (t i) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith), hlen]
        exact hinv_lt
      have huc_step := hδ (t (i + 1)) hti1 (t i) hti hdist
      rw [Real.dist_eq, abs_of_nonneg (by linarith)] at huc_step
      have hratio_le : (w (t (i + 1)) / w (t i)) ^ α ≤ 1 + ε := by
        have hw_ratio : w (t (i + 1)) / w (t i) ≤ 1 + (η / 2) / w 0 := by
          have h1 : (w (t (i + 1)) - w (t i)) / w (t i) ≤ (η / 2) / w 0 :=
            div_le_div₀ (by linarith) huc_step.le hw0_pos (hw_min (t i) hti)
          rw [sub_div, div_self hw_ti_pos.ne'] at h1
          linarith
        exact (Real.rpow_le_rpow (by positivity) hw_ratio hα0.le).trans hpow_eta.le
      have hw_rpow_ratio : w (t i) ^ (-α) * w (t (i + 1)) ^ α = (w (t (i + 1)) / w (t i)) ^ α := by
        rw [Real.div_rpow hw_ti1_pos.le hw_ti_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hw_ti_pos.le, mul_comm]
      calc w (t (i + 1)) ^ (1 - α) - w (t i) ^ (1 - α)
          ≤ (1 - α) * w (t i) ^ (-α) * (w (t (i + 1)) - w (t i)) := hconc
        _ ≤ (1 - α) * w (t i) ^ (-α) * (A * (1 / (M : ℝ)) * w (t (i + 1)) ^ α) := by
            gcongr
        _ = (1 - α) * A / M * (w (t i) ^ (-α) * w (t (i + 1)) ^ α) := by ring
        _ = (1 - α) * A / M * (w (t (i + 1)) / w (t i)) ^ α := by rw [hw_rpow_ratio]
        _ ≤ (1 - α) * A / M * (1 + ε) := by
            gcongr
        _ = (1 - α) * A * (1 + ε) / M := by ring
    have hsum := Finset.sum_le_sum fun i hi ↦ hstep i (Finset.mem_range.mp hi)
    have htel : ∑ i ∈ Finset.range M, (w (t (i + 1)) ^ (1 - α) - w (t i) ^ (1 - α)) =
        w (t M) ^ (1 - α) - w (t 0) ^ (1 - α) :=
      Finset.sum_range_sub (fun i ↦ w (t i) ^ (1 - α)) M
    have ht0 : t 0 = 0 := by simp [t]
    have htM : t M = 1 := by simp [t, hM_real.ne']
    rw [htel, ht0, htM, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ hM_real.ne'] at hsum
    linarith
  by_cases hA0 : A = 0
  · subst hA0
    have h1 := heps 1 one_pos
    simpa using h1
  · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    by_contra hlt
    push Not at hlt
    set diff := w 1 ^ (1 - α) - (w 0 ^ (1 - α) + (1 - α) * A)
    have hdiff_pos : 0 < diff := sub_pos.mpr hlt
    have hbad := heps (diff / (2 * ((1 - α) * A))) (div_pos hdiff_pos (by positivity))
    have hmul : (1 - α) * A * (1 + diff / (2 * ((1 - α) * A))) =
        (1 - α) * A + diff / 2 := by
      have hpos : (1 - α) * A ≠ 0 := (mul_pos h1a hA_pos).ne'
      field_simp
    rw [hmul] at hbad
    linarith

/-- Proposition 3.1 (`\label{prop:equiv_formulation}`, Eq. `\eqref{eq:alpha(0,1)}`): for any
`α`-symmetric `(L₀, L₁)`-Lipschitz operator `F : E → E` with `α ∈ (0, 1)`,
`‖F x - F y‖ ≤ (propK0 α L₀ + propK1 α L₁ * ‖F x‖ ^ α +`
`propK2 α L₁ * ‖x - y‖ ^ (α / (1 - α))) * ‖x - y‖`. -/
theorem IsAlphaSymL0L1.norm_sub_le_alpha {α L₀ L₁ : ℝ} {F : E → E}
    (hF : IsAlphaSymL0L1 α L₀ L₁ F) (hα1 : α < 1) (x y : E) :
    ‖F x - F y‖ ≤
      (propK0 α L₀ + propK1 α L₁ * ‖F x‖ ^ α +
        propK2 α L₁ * ‖x - y‖ ^ (α / (1 - α))) * ‖x - y‖ := by
  have hα0 : 0 < α := hF.alpha_pos
  have hL₀ : 0 ≤ L₀ := hF.L₀_nonneg
  have hL₁ : 0 ≤ L₁ := hF.L₁_nonneg
  have h1a : 0 < 1 - α := sub_pos.mpr hα1
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  by_cases hL₁0 : L₁ = 0
  · subst hL₁0
    have hbound := (isAlphaSymL0L1_iff_integral hF.continuousOn_segment).mp hF |>.2.2.2.2 x y
    simp only [zero_mul, add_zero] at hbound
    refine hbound.trans ?_
    rw [propK1_zero, propK2_zero hα1, zero_mul, zero_mul, add_zero, add_zero, propK0_def]
    have hge1 : 1 ≤ (2 : ℝ) ^ (α ^ 2 / (1 - α)) + 1 := by
      linarith [Real.rpow_pos_of_pos two_pos (α ^ 2 / (1 - α))]
    have hL0_le : L₀ ≤ L₀ * ((2 : ℝ) ^ (α ^ 2 / (1 - α)) + 1) := le_mul_of_one_le_right hL₀ hge1
    exact mul_le_mul_of_nonneg_right hL0_le (norm_nonneg _)
  have hL₁_pos : 0 < L₁ := lt_of_le_of_ne hL₁ (Ne.symm hL₁0)
  have hint := (isAlphaSymL0L1_iff_integral hF.continuousOn_segment).mp hF |>.2.2.2.2
  let pt : ℝ → E := fun θ ↦ θ • y + (1 - θ) • x
  have hpt0 : pt 0 = x := by simp [pt]
  have hpt1 : pt 1 = y := by simp [pt]
  let c : ℝ := (L₀ / L₁) ^ (1 / α)
  have hc_nn : 0 ≤ c := Real.rpow_nonneg (div_nonneg hL₀ hL₁_pos.le) _
  have hc_pow : c ^ α = L₀ / L₁ := by
    dsimp only [c]
    rw [← Real.rpow_mul (div_nonneg hL₀ hL₁_pos.le), one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hint_full : IntervalIntegrable (fun u : ℝ ↦ ‖F (pt u)‖ ^ α) volume 0 1 := by
    have hc_seg := (hF.continuousOn_segment y x).norm
    exact (hc_seg.rpow_const fun _ _ ↦ Or.inr hα0.le).intervalIntegrable_of_Icc zero_le_one
  have hF_seg_diff : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      ‖F (pt t) - F (pt s)‖ ≤ (L₀ * (t - s) + L₁ * ∫ u in s..t, ‖F (pt u)‖ ^ α) * ‖x - y‖ := by
    intro s t hs hst ht
    rcases eq_or_lt_of_le hst with rfl | hst_lt
    · simp
    · have hseg := hint (pt t) (pt s)
      have hseg_eq : ∀ τ : ℝ, τ • pt t + (1 - τ) • pt s = pt (s + τ * (t - s)) := fun τ ↦ by
        simp only [pt]; module
      have hdiff_eq : pt t - pt s = (t - s) • (y - x) := by simp only [pt]; module
      simp_rw [hseg_eq] at hseg
      rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (by linarith), norm_sub_rev y x] at hseg
      have hch : ∫ τ in (0 : ℝ)..1, ‖F (pt (s + τ * (t - s)))‖ ^ α =
          (t - s)⁻¹ * ∫ u in s..t, ‖F (pt u)‖ ^ α := by
        have hlen_ne : t - s ≠ 0 := by linarith
        have h1 := intervalIntegral.integral_comp_mul_right
          (fun v ↦ ‖F (pt (s + v))‖ ^ α) hlen_ne (a := (0 : ℝ)) (b := 1)
        have h2 := intervalIntegral.integral_comp_add_left (fun u ↦ ‖F (pt u)‖ ^ α) s
          (a := (0 : ℝ)) (b := t - s)
        simp only [zero_mul, one_mul, add_zero, add_sub_cancel, smul_eq_mul] at h1 h2
        calc ∫ τ in (0 : ℝ)..1, ‖F (pt (s + τ * (t - s)))‖ ^ α
            = (t - s)⁻¹ * ∫ v in (0 : ℝ)..(t - s), ‖F (pt (s + v))‖ ^ α := h1
          _ = (t - s)⁻¹ * ∫ u in s..t, ‖F (pt u)‖ ^ α := by rw [h2]
      rw [hch] at hseg
      refine hseg.trans_eq ?_
      field_simp [(by linarith : t - s ≠ 0)]
  have hdelta : ∀ δ : ℝ, 0 < δ →
      ‖F x - F y‖ ≤
        (propK0 α L₀ + propK1 α L₁ * (c + δ + ‖F x‖) ^ α - propK1 α L₁ * (c ^ α) +
          propK2 α L₁ * ‖x - y‖ ^ (α / (1 - α))) * ‖x - y‖ := by
    intro δ hδ
    let w : ℝ → ℝ := fun θ ↦
      (c + δ) + ‖F x‖ + (L₀ * θ + L₁ * ∫ u in (0 : ℝ)..θ, ‖F (pt u)‖ ^ α) * ‖x - y‖
    have hw_cont : ContinuousOn w (Icc (0 : ℝ) 1) := by
      refine continuousOn_const.add ((continuousOn_const.mul continuousOn_id |>.add
        (continuousOn_const.mul ?_)).mul continuousOn_const)
      have hc_int : IntegrableOn (fun u : ℝ ↦ ‖F (pt u)‖ ^ α) (Icc (0 : ℝ) 1) volume :=
        ((hF.continuousOn_segment y x).norm.rpow_const fun _ _ ↦ Or.inr hα0.le).integrableOn_Icc
      have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (a := (0 : ℝ)) (b := 1) (f := fun u : ℝ ↦ ‖F (pt u)‖ ^ α)
        (by simpa only [uIcc_of_le zero_le_one] using hc_int)
      simpa only [uIcc_of_le zero_le_one] using hc
    have hw_pos : ∀ θ ∈ Icc (0 : ℝ) 1, 0 < w θ := fun θ hθ ↦ by
      have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..θ, ‖F (pt u)‖ ^ α :=
        intervalIntegral.integral_nonneg hθ.1 fun u _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      dsimp only [w]
      have : 0 ≤ ‖F x‖ := norm_nonneg _
      have : 0 ≤ (L₀ * θ + L₁ * ∫ u in (0 : ℝ)..θ, ‖F (pt u)‖ ^ α) * ‖x - y‖ := by
        refine mul_nonneg (add_nonneg (mul_nonneg hL₀ hθ.1) (mul_nonneg hL₁ hint_nn))
          (norm_nonneg _)
      linarith
    have hw_mono : MonotoneOn w (Icc (0 : ℝ) 1) := by
      intro s hs t ht hst
      have hsub : uIcc s t ⊆ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le hst, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hs.1 ht.2
      have hsub0s : uIcc (0 : ℝ) s ⊆ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le hs.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hs.2
      have hsub0t : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint_full.mono_set hsub0s) (hint_full.mono_set hsub)
      have hint_st : 0 ≤ ∫ u in s..t, ‖F (pt u)‖ ^ α :=
        intervalIntegral.integral_nonneg hst fun u _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      dsimp only [w]
      have hdiff : (L₀ * t + L₁ * ∫ u in (0 : ℝ)..t, ‖F (pt u)‖ ^ α) -
          (L₀ * s + L₁ * ∫ u in (0 : ℝ)..s, ‖F (pt u)‖ ^ α) =
          L₀ * (t - s) + L₁ * ∫ u in s..t, ‖F (pt u)‖ ^ α := by
        rw [← hadd]; ring
      have hge0 : 0 ≤ (L₀ * (t - s) + L₁ * ∫ u in s..t, ‖F (pt u)‖ ^ α) * ‖x - y‖ :=
        mul_nonneg (add_nonneg (mul_nonneg hL₀ (sub_nonneg.mpr hst)) (mul_nonneg hL₁ hint_st))
          (norm_nonneg _)
      nlinarith [hdiff, hge0]
    have hF_plus_c_le_w : ∀ u ∈ Icc (0 : ℝ) 1, c + ‖F (pt u)‖ ≤ w u := fun u hu ↦ by
      have hfu := hF_seg_diff 0 u le_rfl hu.1 hu.2
      rw [hpt0, sub_zero] at hfu
      have htri : ‖F (pt u)‖ ≤ ‖F (pt u) - F x‖ + ‖F x‖ := by
        simpa using norm_add_le (F (pt u) - F x) (F x)
      dsimp only [w]
      linarith
    have hinc : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
        w t - w s ≤ (L₁ * 2 ^ (1 - α) * ‖x - y‖) * ∫ u in s..t, w u ^ α := by
      intro s t hs hst ht
      have hsub : uIcc s t ⊆ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le hst, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hs ht
      have hsub0s : uIcc (0 : ℝ) s ⊆ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le hs, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right (hst.trans ht)
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint_full.mono_set hsub0s) (hint_full.mono_set hsub)
      have hw_diff : w t - w s = (L₀ * (t - s) + L₁ * ∫ u in s..t, ‖F (pt u)‖ ^ α) * ‖x - y‖ := by
        dsimp only [w]; rw [← hadd]; ring
      have hlen_eq : L₀ * (t - s) = ∫ _ in s..t, L₀ := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      have hw_int : IntervalIntegrable (fun u ↦ w u ^ α) volume s t := by
        have hwc := (hw_cont.mono (Icc_subset_Icc hs ht)).rpow_const fun u hu ↦
          Or.inr hα0.le
        exact hwc.intervalIntegrable_of_Icc hst
      have hcomb_int : IntervalIntegrable (fun u ↦ L₀ + L₁ * ‖F (pt u)‖ ^ α) volume s t :=
        intervalIntegrable_const.add ((hint_full.mono_set hsub).const_mul _)
      have hpt_bound : ∀ u ∈ Icc s t,
          L₀ + L₁ * ‖F (pt u)‖ ^ α ≤ L₁ * 2 ^ (1 - α) * w u ^ α := fun u hu ↦ by
        have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hs.trans hu.1, hu.2.trans ht⟩
        have h1 := rpow_add_rpow_le_two_rpow_one_sub hc_nn (norm_nonneg (F (pt u))) hα0 hα1.le
        have h2 : (c + ‖F (pt u)‖) ^ α ≤ w u ^ α :=
          Real.rpow_le_rpow (add_nonneg hc_nn (norm_nonneg _)) (hF_plus_c_le_w u hu01) hα0.le
        calc L₀ + L₁ * ‖F (pt u)‖ ^ α = L₁ * (c ^ α + ‖F (pt u)‖ ^ α) := by
              rw [hc_pow, mul_add, mul_div_cancel₀ _ hL₁_pos.ne']
          _ ≤ L₁ * (2 ^ (1 - α) * (c + ‖F (pt u)‖) ^ α) :=
              mul_le_mul_of_nonneg_left h1 hL₁
          _ ≤ L₁ * (2 ^ (1 - α) * w u ^ α) := by
              gcongr
          _ = L₁ * 2 ^ (1 - α) * w u ^ α := by ring
      have hmono := intervalIntegral.integral_mono_on hst hcomb_int (hw_int.const_mul _) hpt_bound
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((hint_full.mono_set hsub).const_mul _),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, mul_comm (t - s) L₀] at hmono
      rw [hw_diff]
      exact (mul_le_mul_of_nonneg_right hmono (norm_nonneg _)).trans_eq (by ring)
    have hrpow := rpow_one_sub_le_of_sub_le_integral_rpow hα0 hα1 (by positivity) hw_cont hw_pos
      hw_mono hinc
    have hw0_eq : w 0 = c + δ + ‖F x‖ := by simp [w]
    rw [hw0_eq] at hrpow
    set r : ℝ := α / (1 - α)
    have hr_pos : 0 < r := div_pos hα0 h1a
    have hw1_pow_α : w 1 ^ α ≤
        ((c + δ + ‖F x‖) ^ (1 - α) + (1 - α) * (L₁ * 2 ^ (1 - α) * ‖x - y‖)) ^ r := by
      have hw1_nn : 0 ≤ w 1 ^ (1 - α) :=
        Real.rpow_nonneg (hw_pos 1 (right_mem_Icc.mpr zero_le_one)).le _
      have hpow := Real.rpow_le_rpow hw1_nn hrpow hr_pos.le
      have hlhs : (w 1 ^ (1 - α)) ^ r = w 1 ^ α := by
        rw [← Real.rpow_mul (hw_pos 1 (right_mem_Icc.mpr zero_le_one)).le]
        congr 1; dsimp only [r]; field_simp [h1a.ne']
      rwa [hlhs] at hpow
    have hsplit_r : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        (a + b) ^ r ≤ (2 : ℝ) ^ (α ^ 2 / (1 - α)) * (a ^ r + b ^ r) := fun a b ha hb ↦ by
      have hcase : (a + b) ^ r ≤ max 1 ((2 : ℝ) ^ (r - 1)) * (a ^ r + b ^ r) := by
        rcases le_or_gt r 1 with hr1 | hr1
        · have hsub := rpow_add_rpow_le_of_lt (a := a ^ r) (b := b ^ r)
            (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _) one_pos (one_le_div hr_pos |>.mpr hr1)
          have h1 : ((a ^ r) ^ (1 : ℝ) + (b ^ r) ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) = a ^ r + b ^ r := by
            simp
          have h2 : ((a ^ r) ^ (1 / r) + (b ^ r) ^ (1 / r)) ^ (1 / (1 / r)) = (a + b) ^ r := by
            rw [← Real.rpow_mul ha, ← Real.rpow_mul hb, mul_one_div_cancel hr_pos.ne',
              Real.rpow_one, Real.rpow_one, one_div_div, div_one]
          rw [h1, h2] at hsub
          exact hsub.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
        · have hsub := rpow_add_rpow_le_two_mul_of_lt (a := a ^ r) (b := b ^ r)
            (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _) (by positivity : 0 < 1 / r)
            (by rw [div_le_one hr_pos]; exact hr1.le)
          have h1 : ((a ^ r) ^ (1 / r) + (b ^ r) ^ (1 / r)) ^ (1 / (1 / r)) = (a + b) ^ r := by
            rw [← Real.rpow_mul ha, ← Real.rpow_mul hb, mul_one_div_cancel hr_pos.ne',
              Real.rpow_one, Real.rpow_one, one_div_div, div_one]
          have h2 : ((a ^ r) ^ (1 : ℝ) + (b ^ r) ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) = a ^ r + b ^ r := by
            simp
          rw [h1, h2, one_div_div, one_div_one, div_one] at hsub
          exact hsub.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      have hmax_le : max 1 ((2 : ℝ) ^ (r - 1)) ≤ (2 : ℝ) ^ (α ^ 2 / (1 - α)) := by
        refine max_le (Real.one_le_rpow one_le_two (by positivity)) ?_
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        dsimp only [r]
        rw [div_sub_one h1a.ne']
        refine div_le_div_of_nonneg_right ?_ h1a.le
        nlinarith [sq_nonneg (1 - α)]
      exact hcase.trans (mul_le_mul_of_nonneg_right hmax_le (by positivity))
    have hsplit_applied := hsplit_r ((c + δ + ‖F x‖) ^ (1 - α))
      ((1 - α) * (L₁ * 2 ^ (1 - α) * ‖x - y‖))
      (Real.rpow_nonneg (by positivity) _) (by positivity)
    have term1_eq : ((c + δ + ‖F x‖) ^ (1 - α)) ^ r = (c + δ + ‖F x‖) ^ α := by
      rw [← Real.rpow_mul (by positivity)]
      congr 1; dsimp only [r]; field_simp [h1a.ne']
    have term2_eq : ((1 - α) * (L₁ * 2 ^ (1 - α) * ‖x - y‖)) ^ r =
        (1 - α) ^ (α / (1 - α)) * 2 ^ α * L₁ ^ (α / (1 - α)) * ‖x - y‖ ^ (α / (1 - α)) := by
      have hmul_nn : 0 ≤ L₁ * (2 : ℝ) ^ (1 - α) := mul_nonneg hL₁ (by positivity)
      rw [Real.mul_rpow h1a.le (mul_nonneg hmul_nn (norm_nonneg _)),
        Real.mul_rpow hmul_nn (norm_nonneg _), Real.mul_rpow hL₁ (by positivity),
        ← Real.rpow_mul two_pos.le]
      have hexp : (1 - α) * r = α := by dsimp only [r]; field_simp [h1a.ne']
      rw [hexp]
      dsimp only [r]
      ring
    rw [term1_eq, term2_eq] at hsplit_applied
    have hw1_α_le := hw1_pow_α.trans hsplit_applied
    have hFxy_w1 : ‖F x - F y‖ ≤ (L₀ + L₁ * w 1 ^ α) * ‖x - y‖ := by
      have hb := hint x y
      refine hb.trans ?_
      have hmono_int : ∫ θ in (0 : ℝ)..1, ‖F (θ • x + (1 - θ) • y)‖ ^ α ≤
          ∫ _ in (0 : ℝ)..1, w 1 ^ α := by
        have hcont_xy : IntervalIntegrable
            (fun θ : ℝ ↦ ‖F (θ • x + (1 - θ) • y)‖ ^ α) volume 0 1 :=
          hF.intervalIntegrable_line x y
        refine intervalIntegral.integral_mono_on zero_le_one hcont_xy intervalIntegrable_const
          fun θ hθ ↦ ?_
        have hθ_pt : θ • x + (1 - θ) • y = pt (1 - θ) := by simp only [pt]; module
        have h1θ_mem : 1 - θ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
        rw [hθ_pt]
        have hle_w : ‖F (pt (1 - θ))‖ ≤ w 1 := by
          calc ‖F (pt (1 - θ))‖ ≤ c + ‖F (pt (1 - θ))‖ := le_add_of_nonneg_left hc_nn
            _ ≤ w (1 - θ) := hF_plus_c_le_w (1 - θ) h1θ_mem
            _ ≤ w 1 := hw_mono h1θ_mem (right_mem_Icc.mpr zero_le_one) h1θ_mem.2
        exact Real.rpow_le_rpow (norm_nonneg _) hle_w hα0.le
      rw [intervalIntegral.integral_const, sub_zero, one_smul] at hmono_int
      gcongr
    refine hFxy_w1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h3pow : (2 : ℝ) ^ α ≤ 3 ^ α := Real.rpow_le_rpow two_pos.le (by norm_num) hα0.le
    have hL₁_combine : L₁ * ((2 : ℝ) ^ (α ^ 2 / (1 - α)) *
        ((1 - α) ^ (α / (1 - α)) * 2 ^ α * L₁ ^ (α / (1 - α)) * ‖x - y‖ ^ (α / (1 - α)))) ≤
        propK2 α L₁ * ‖x - y‖ ^ (α / (1 - α)) := by
      have hL₁_pow : L₁ * L₁ ^ (α / (1 - α)) = L₁ ^ (1 / (1 - α)) := by
        calc L₁ * L₁ ^ (α / (1 - α))
            = L₁ ^ (1 : ℝ) * L₁ ^ (α / (1 - α)) := by rw [Real.rpow_one]
          _ = L₁ ^ (1 + α / (1 - α)) := (Real.rpow_add hL₁_pos _ _).symm
          _ = L₁ ^ (1 / (1 - α)) := by congr 1; field_simp [h1a.ne']; ring
      calc L₁ * ((2 : ℝ) ^ (α ^ 2 / (1 - α)) *
              ((1 - α) ^ (α / (1 - α)) * 2 ^ α * L₁ ^ (α / (1 - α)) * ‖x - y‖ ^ (α / (1 - α))))
          = (L₁ * L₁ ^ (α / (1 - α))) * (2 : ℝ) ^ (α ^ 2 / (1 - α)) * 2 ^ α *
              (1 - α) ^ (α / (1 - α)) * ‖x - y‖ ^ (α / (1 - α)) := by ring
        _ = L₁ ^ (1 / (1 - α)) * (2 : ℝ) ^ (α ^ 2 / (1 - α)) * 2 ^ α *
              (1 - α) ^ (α / (1 - α)) * ‖x - y‖ ^ (α / (1 - α)) := by rw [hL₁_pow]
        _ ≤ L₁ ^ (1 / (1 - α)) * (2 : ℝ) ^ (α ^ 2 / (1 - α)) * 3 ^ α *
              (1 - α) ^ (α / (1 - α)) * ‖x - y‖ ^ (α / (1 - α)) := by gcongr
        _ = propK2 α L₁ * ‖x - y‖ ^ (α / (1 - α)) := by rw [propK2_def]
    calc L₀ + L₁ * w 1 ^ α
        ≤ L₀ + L₁ * ((2 : ℝ) ^ (α ^ 2 / (1 - α)) * ((c + δ + ‖F x‖) ^ α +
            (1 - α) ^ (α / (1 - α)) * 2 ^ α * L₁ ^ (α / (1 - α)) * ‖x - y‖ ^ (α / (1 - α)))) := by
          gcongr
      _ = L₀ + propK1 α L₁ * (c + δ + ‖F x‖) ^ α +
            L₁ * ((2 : ℝ) ^ (α ^ 2 / (1 - α)) *
              ((1 - α) ^ (α / (1 - α)) * 2 ^ α * L₁ ^ (α / (1 - α)) *
                ‖x - y‖ ^ (α / (1 - α)))) := by
          rw [propK1_def]; ring
      _ ≤ L₀ + propK1 α L₁ * (c + δ + ‖F x‖) ^ α + propK2 α L₁ * ‖x - y‖ ^ (α / (1 - α)) := by
          gcongr
      _ = propK0 α L₀ + propK1 α L₁ * (c + δ + ‖F x‖) ^ α - propK1 α L₁ * c ^ α +
            propK2 α L₁ * ‖x - y‖ ^ (α / (1 - α)) := by
          rw [propK0_def, propK1_def, hc_pow]
          field_simp [hL₁_pos.ne']
          ring
  have hsubadd : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → (u + v) ^ α ≤ u ^ α + v ^ α := fun u v hu hv ↦ by
    have h := rpow_add_rpow_le_of_lt (a := u ^ α) (b := v ^ α)
      (Real.rpow_nonneg hu _) (Real.rpow_nonneg hv _) one_pos (one_le_div hα0 |>.mpr hα1.le)
    have h1 : ((u ^ α) ^ (1 / α) + (v ^ α) ^ (1 / α)) ^ (1 / (1 / α)) = (u + v) ^ α := by
      rw [← Real.rpow_mul hu, ← Real.rpow_mul hv, mul_one_div_cancel hα0.ne', Real.rpow_one,
        Real.rpow_one, one_div_div, div_one]
    have h2 : ((u ^ α) ^ (1 : ℝ) + (v ^ α) ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) = u ^ α + v ^ α := by
      simp
    rwa [h1, h2] at h
  have hdelta_clean : ∀ δ > 0,
      ‖F x - F y‖ ≤
        (propK0 α L₀ + propK1 α L₁ * ‖F x‖ ^ α +
          propK2 α L₁ * ‖x - y‖ ^ (α / (1 - α))) * ‖x - y‖ +
          propK1 α L₁ * ‖x - y‖ * δ ^ α := fun δ hδ ↦ by
    have h1 : (c + δ + ‖F x‖) ^ α ≤ c ^ α + (‖F x‖ ^ α + δ ^ α) := by
      calc (c + δ + ‖F x‖) ^ α = (c + (‖F x‖ + δ)) ^ α := by ring_nf
        _ ≤ c ^ α + (‖F x‖ + δ) ^ α := hsubadd c (‖F x‖ + δ) hc_nn (by positivity)
        _ ≤ c ^ α + (‖F x‖ ^ α + δ ^ α) :=
            add_le_add_right (hsubadd ‖F x‖ δ (norm_nonneg _) hδ.le) _
    have hK1_nn : 0 ≤ propK1 α L₁ := propK1_nonneg hL₁
    have h2 := hdelta δ hδ
    calc ‖F x - F y‖
        ≤ (propK0 α L₀ + propK1 α L₁ * (c + δ + ‖F x‖) ^ α - propK1 α L₁ * c ^ α +
            propK2 α L₁ * ‖x - y‖ ^ (α / (1 - α))) * ‖x - y‖ := h2
      _ ≤ (propK0 α L₀ + propK1 α L₁ * (c ^ α + (‖F x‖ ^ α + δ ^ α)) - propK1 α L₁ * c ^ α +
            propK2 α L₁ * ‖x - y‖ ^ (α / (1 - α))) * ‖x - y‖ := by gcongr
      _ = (propK0 α L₀ + propK1 α L₁ * ‖F x‖ ^ α +
            propK2 α L₁ * ‖x - y‖ ^ (α / (1 - α))) * ‖x - y‖ +
            propK1 α L₁ * ‖x - y‖ * δ ^ α := by ring
  have hK1_pos : 0 < propK1 α L₁ := by
    rw [propK1_def]; positivity
  by_contra hlt
  push Not at hlt
  set diff := ‖F x - F y‖ - (propK0 α L₀ + propK1 α L₁ * ‖F x‖ ^ α +
    propK2 α L₁ * ‖x - y‖ ^ (α / (1 - α))) * ‖x - y‖
  have hdiff_pos : 0 < diff := sub_pos.mpr hlt
  set δ := (diff / (2 * (propK1 α L₁ * ‖x - y‖))) ^ (1 / α)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hdiff_pos (by positivity)) _
  have hbad := hdelta_clean δ hδ_pos
  have hδ_pow : δ ^ α = diff / (2 * (propK1 α L₁ * ‖x - y‖)) := by
    dsimp only [δ]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
  rw [hδ_pow] at hbad
  have hcancel : propK1 α L₁ * ‖x - y‖ * (diff / (2 * (propK1 α L₁ * ‖x - y‖))) = diff / 2 := by
    have hpos : propK1 α L₁ * ‖x - y‖ ≠ 0 := (mul_pos hK1_pos hxy_pos).ne'
    field_simp
  rw [hcancel] at hbad
  linarith

end Proposition31

end Papers.arxiv_2510_22421
