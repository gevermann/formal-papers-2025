module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elías Moreno, J. J. Serrano-Pérez, F.
   Torres-Ruiz, "Consistency of Bayes factors for linear models", arXiv:2505.11705 (v1),
   https://arxiv.org/abs/2505.11705, DOI: https://doi.org/10.1007/s13398-024-01685-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2505_11705.DeterministicLaplace
public import Papers.arxiv_2505_11705.BoundariesAndPosterior

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv


/-!
# Proportional-Regime Deterministic Asymptotics: Shared Helpers, `FS`, and `IPH`

Shared proportional-regime Laplace/kernel helpers and deterministic asymptotic limits (zero or
$+\infty$, including $O(p_k^{-1/4})$ boundary drift at $r = 2$) for `bayesFactorFS` and
`bayesFactorIPH`, proved under standard Lean axioms for `arXiv:2505.11705v1` (Theorem 2
`\label{asymptoticb1}`, Section 6 `\label{conc}`, Appendix A.3 `\label{secA3}`).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti
open scoped Topology

namespace Papers.arxiv_2505_11705

/-! ### Section 1: Shared Analytic Helpers -/

section AnalyticHelpers

/-- Antitonicity of `g ↦ gPriorKernel n p b g` on `[u₀, ∞)` for `0 < b` and `0 ≤ u₀` whenever
`(n - p - 1) - (n - 1) * b - p * b * u₀ ≤ 0`. -/
theorem gPriorKernel_antitoneOn_of_le {n p : ℕ} {b u₀ : ℝ} (hb : 0 < b) (hu₀ : 0 ≤ u₀)
    (hcrit : ((n : ℝ) - (p : ℝ) - 1) - ((n : ℝ) - 1) * b - (p : ℝ) * b * u₀ ≤ 0) :
    AntitoneOn (gPriorKernel n p b) (Ici u₀) := by
  let α : ℝ := ((n : ℝ) - (p : ℝ) - 1) / 2
  let β : ℝ := ((n : ℝ) - 1) / 2
  let f : ℝ → ℝ := fun g ↦ (1 + g) ^ α / (1 + g * b) ^ β
  have hf_eq : gPriorKernel n p b = f := funext (gPriorKernel_def n p b)
  have hcont : ContinuousOn f (Ici u₀) :=
    ContinuousOn.div
      (ContinuousOn.rpow_const (by fun_prop) fun g hg ↦
        Or.inl (by linarith only [hu₀, mem_Ici.mp hg]))
      (ContinuousOn.rpow_const (by fun_prop) fun g hg ↦
        Or.inl (by nlinarith [mem_Ici.mp hg]))
      fun g hg ↦ (Real.rpow_pos_of_pos (by nlinarith [mem_Ici.mp hg]) _).ne'
  rw [hf_eq]
  refine antitoneOn_of_deriv_nonpos (convex_Ici u₀) hcont ?_ ?_
  · rw [interior_Ici]
    refine DifferentiableOn.div
      (DifferentiableOn.rpow_const (by fun_prop)
        fun g hg ↦ Or.inl (ne_of_gt (by linarith only [hu₀, mem_Ioi.mp hg])))
      (DifferentiableOn.rpow_const (by fun_prop)
        fun g hg ↦ Or.inl (ne_of_gt (by nlinarith [mem_Ioi.mp hg])))
      fun g hg ↦ (Real.rpow_pos_of_pos (by nlinarith [mem_Ioi.mp hg]) _).ne'
  · rw [interior_Ici]
    intro g hg
    have hg_gt : u₀ < g := mem_Ioi.mp hg
    have hg0 : 0 < 1 + g := by linarith
    have hgb0 : 0 < 1 + g * b := by nlinarith
    have hd1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ α) (α * (1 + g) ^ (α - 1)) g := by
      have hd := (((hasDerivAt_id' g).const_add (1 : ℝ)).rpow_const
        (p := α) (Or.inl hg0.ne'))
      simpa using hd
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 + t * b) ^ β)
        (β * b * (1 + g * b) ^ (β - 1)) g := by
      have hd := (((((hasDerivAt_id' g).mul_const b).const_add (1 : ℝ)).rpow_const
        (p := β) (Or.inl hgb0.ne')))
      refine hd.congr_deriv ?_; ring
    have hd : HasDerivAt f
        (((α * (1 + g) ^ (α - 1)) * (1 + g * b) ^ β -
          (1 + g) ^ α * (β * b * (1 + g * b) ^ (β - 1))) /
          ((1 + g * b) ^ β) ^ 2) g :=
      hd1.div hd2 (Real.rpow_pos_of_pos hgb0 _).ne'
    rw [hd.deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hnum_eq : (α * (1 + g) ^ (α - 1)) * (1 + g * b) ^ β -
        (1 + g) ^ α * (β * b * (1 + g * b) ^ (β - 1)) =
        (1 / 2 : ℝ) * (1 + g) ^ (α - 1) * (1 + g * b) ^ (β - 1) *
          (((n : ℝ) - (p : ℝ) - 1) - ((n : ℝ) - 1) * b - (p : ℝ) * b * g) := by
      have h1g_pow : (1 + g) ^ α = (1 + g) ^ (α - 1) * (1 + g) := by
        conv_lhs => rw [show α = (α - 1) + 1 by ring]
        rw [Real.rpow_add hg0, Real.rpow_one]
      have h1gb_pow : (1 + g * b) ^ β = (1 + g * b) ^ (β - 1) * (1 + g * b) := by
        conv_lhs => rw [show β = (β - 1) + 1 by ring]
        rw [Real.rpow_add hgb0, Real.rpow_one]
      rw [h1g_pow, h1gb_pow]
      dsimp only [α, β]; ring
    rw [hnum_eq]
    have hcoeff_nn : 0 ≤ (1 / 2 : ℝ) * (1 + g) ^ (α - 1) * (1 + g * b) ^ (β - 1) := by positivity
    have hlin : ((n : ℝ) - (p : ℝ) - 1) - ((n : ℝ) - 1) * b - (p : ℝ) * b * g ≤ 0 := by
      have hp_nn : 0 ≤ (p : ℝ) * b := mul_nonneg (Nat.cast_nonneg p) hb.le
      nlinarith [mul_le_mul_of_nonneg_left hg_gt.le hp_nn]
    exact mul_nonpos_of_nonneg_of_nonpos hcoeff_nn hlin

/-- Sharp upper bound `trueBoundaryBayarri r < (r - 1) / r` for all `1 < r`. -/
theorem trueBoundaryBayarri_lt_sub_one_div {r : ℝ} (hr : 1 < r) :
    trueBoundaryBayarri r < (r - 1) / r := by
  let f : ℝ → ℝ := fun x ↦ (1 - x) * Real.log (1 - x) + Real.log (1 + x)
  have hf_cont : ContinuousOn f (Ico 0 1) := by
    refine ContinuousOn.add (ContinuousOn.mul (by fun_prop)
      (ContinuousOn.log (by fun_prop) fun x hx ↦ ne_of_gt (by linarith only [hx.2])))
      (ContinuousOn.log (by fun_prop) fun x hx ↦ ne_of_gt (by linarith only [hx.1]))
  have hf_mono : StrictMonoOn f (Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) hf_cont fun t ht ↦ ?_
    rw [interior_Ico] at ht
    have ⟨ht0, ht1⟩ : 0 < t ∧ t < 1 := ht
    have h1mt : 0 < 1 - t := by linarith
    have h1pt : 0 < 1 + t := by linarith
    have hd1 : HasDerivAt (fun x : ℝ ↦ (1 - x) * Real.log (1 - x))
        ((-1) * Real.log (1 - t) + (1 - t) * (-1 / (1 - t))) t := by
      have hd_sub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
      have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((1 - t)⁻¹ * (-1)) t :=
        (Real.hasDerivAt_log h1mt.ne').comp t hd_sub
      refine (hd_sub.mul hd_log).congr_deriv ?_; ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      have hd_add : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := by
        simpa using (hasDerivAt_id' t).const_add (1 : ℝ)
      have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) ((1 + t)⁻¹ * 1) t :=
        (Real.hasDerivAt_log h1pt.ne').comp t hd_add
      refine hd_log.congr_deriv ?_; ring
    have hd : HasDerivAt f (-Real.log (1 - t) - 1 + 1 / (1 + t)) t := by
      refine (hd1.add hd2).congr_deriv ?_
      field_simp [h1mt.ne', h1pt.ne']; ring
    rw [hd.deriv]
    have hlog : Real.log (1 - t) < -t := by
      have h := Real.log_lt_sub_one_of_pos h1mt (by linarith : 1 - t ≠ 1)
      linarith
    have hdiv : 1 / (1 + t) > 1 - t := by
      rw [gt_iff_lt, lt_div_iff₀ h1pt]; nlinarith [sq_pos_of_pos ht0]
    linarith
  have hrpos : 0 < r := by linarith
  let x : ℝ := (r - 1) / r
  have ⟨hx0, hx1⟩ : 0 < x ∧ x < 1 :=
    ⟨div_pos (by linarith) hrpos, (div_lt_one hrpos).mpr (by linarith)⟩
  have hfx : 0 < f x := by
    have hf0 : f 0 = 0 := by dsimp [f]; simp
    rw [← hf0]
    exact hf_mono ⟨le_rfl, zero_lt_one⟩ ⟨hx0.le, hx1⟩ hx0
  have h1mx : 1 - x = 1 / r := by dsimp [x]; field_simp [hrpos.ne']; ring
  have h1px : 1 + x = (2 * r - 1) / r := by dsimp [x]; field_simp [hrpos.ne']; ring
  have hlog_pos : 0 < (1 / r) * Real.log (1 / r) + Real.log ((2 * r - 1) / r) := by
    simpa only [f, h1mx, h1px] using hfx
  rw [Real.log_div one_ne_zero hrpos.ne', Real.log_one, zero_sub] at hlog_pos
  have hexp : 1 < ((2 * r - 1) / r) * r ^ (-1 / r) := by
    have hpos_rhs : 0 < ((2 * r - 1) / r) * r ^ (-1 / r) :=
      mul_pos (div_pos (by linarith) hrpos) (Real.rpow_pos_of_pos hrpos _)
    rw [← Real.log_pos_iff hpos_rhs.le, Real.log_mul (div_pos (by linarith) hrpos).ne'
      (Real.rpow_pos_of_pos hrpos _).ne', Real.log_rpow hrpos]
    have hrew : 1 / r * (-Real.log r) = (-1 / r) * Real.log r := by ring
    linarith only [hlog_pos, hrew]
  have hrpow : r ^ (1 + 1 / r) < 2 * r - 1 := by
    have hmul := mul_lt_mul_of_pos_right hexp (Real.rpow_pos_of_pos hrpos (1 / r))
    rw [one_mul, mul_assoc, ← Real.rpow_add hrpos,
      show (-1 / r + 1 / r : ℝ) = 0 by ring, Real.rpow_zero, mul_one] at hmul
    have hmul2 := mul_lt_mul_of_pos_right hmul hrpos
    rw [div_mul_cancel₀ _ hrpos.ne'] at hmul2
    conv_lhs at hmul2 => rhs; rw [← Real.rpow_one r]
    rw [← Real.rpow_add hrpos, add_comm (1 / r) 1] at hmul2
    exact hmul2
  have hr2 : r ^ 2 < (2 * r - 1) * r ^ x := by
    have hmul := mul_lt_mul_of_pos_right hrpow (Real.rpow_pos_of_pos hrpos x)
    rw [← Real.rpow_add hrpos, show (1 + 1 / r) + x = 2 by
      dsimp [x]; field_simp [hrpos.ne']; ring] at hmul
    simpa [Real.rpow_two] using hmul
  have hden : 0 < r ^ x - 1 := sub_pos.mpr (Real.one_lt_rpow hr hx0)
  rw [trueBoundaryBayarri_def]
  conv_rhs => rw [show (r - 1) / r = (2 - 1 / r) - 1 by field_simp [hrpos.ne']; ring]
  change (r - 1) ^ 2 / (r * (r ^ x - 1)) - 1 < 2 - 1 / r - 1
  rw [sub_lt_sub_iff_right, div_lt_iff₀ (mul_pos hrpos hden)]
  nlinarith [hr2, show (r * (r ^ x - 1)) * (2 - 1 / r) = (2 * r - 1) * (r ^ x - 1) by
    field_simp [hrpos.ne']]

/-- If `f k > 0` eventually, `p_k → ∞`, and `(p_k)⁻¹ * log (f k) → L < 0`, then `f k → 0`. -/
theorem tendsto_zero_of_inv_mul_log_tendsto {pSeq : ℕ → ℕ} {f : ℕ → ℝ} {L : ℝ}
    (hp_top : Tendsto pSeq atTop atTop) (hf_pos : ∀ᶠ k in atTop, 0 < f k)
    (hlim : Tendsto (fun k ↦ (pSeq k : ℝ)⁻¹ * Real.log (f k)) atTop (𝓝 L)) (hL : L < 0) :
    Tendsto f atTop (𝓝 0) := by
  have hexp_lim : Tendsto (fun k ↦ Real.exp ((L / 2) * (pSeq k : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_natCast_atTop_atTop.comp hp_top).const_mul_atTop_of_neg
      (by linarith))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
    (hf_pos.mono fun _ h ↦ h.le) ?_
  filter_upwards [hf_pos, hp_top.eventually (eventually_ge_atTop 1),
    hlim.eventually (Iic_mem_nhds (by linarith : L < L / 2))] with k hk_pos hpk hle
  have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : Real.log (f k) ≤ (L / 2) * (pSeq k : ℝ) := by
    have := mul_le_mul_of_nonneg_left hle hp_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul, mul_comm (pSeq k : ℝ)] at this
  exact (Real.exp_log hk_pos).symm.trans_le (Real.exp_le_exp.mpr hlog)

/-- If `f k > 0` eventually, `p_k → ∞`, and `(p_k)⁻¹ * log (f k) → L > 0`, then `f k → ∞`. -/
theorem tendsto_atTop_of_inv_mul_log_tendsto {pSeq : ℕ → ℕ} {f : ℕ → ℝ} {L : ℝ}
    (hp_top : Tendsto pSeq atTop atTop) (hf_pos : ∀ᶠ k in atTop, 0 < f k)
    (hlim : Tendsto (fun k ↦ (pSeq k : ℝ)⁻¹ * Real.log (f k)) atTop (𝓝 L)) (hL : 0 < L) :
    Tendsto f atTop atTop := by
  have hexp_lim : Tendsto (fun k ↦ Real.exp ((L / 2) * (pSeq k : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop.comp hp_top).const_mul_atTop
      (by linarith))
  refine tendsto_atTop_mono' atTop ?_ hexp_lim
  filter_upwards [hf_pos, hp_top.eventually (eventually_ge_atTop 1),
    hlim.eventually (Ici_mem_nhds (by linarith : L / 2 < L))] with k hk_pos hpk hge
  have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : (L / 2) * (pSeq k : ℝ) ≤ Real.log (f k) := by
    have := mul_le_mul_of_nonneg_left hge hp_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul, mul_comm (pSeq k : ℝ)] at this
  exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hk_pos)

lemma tendsto_inv_mul_log_natCast {pSeq : ℕ → ℕ} (hp_top : Tendsto pSeq atTop atTop) :
    Tendsto (fun k ↦ (pSeq k : ℝ)⁻¹ * Real.log (pSeq k : ℝ)) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun k ↦ 2 / Real.sqrt (pSeq k : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hp_top))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt ?_ ?_
  · filter_upwards [hp_top.eventually (eventually_ge_atTop 1)] with k hk
    exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hk))
  · filter_upwards [hp_top.eventually (eventually_ge_atTop 1)] with k hk
    have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq_pos : 0 < Real.sqrt (pSeq k : ℝ) := Real.sqrt_pos.mpr hp_pos
    have hlog : Real.log (pSeq k : ℝ) ≤ 2 * Real.sqrt (pSeq k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos hsq_pos
      have h2 : Real.log (pSeq k : ℝ) = 2 * Real.log (Real.sqrt (pSeq k : ℝ)) := by
        conv_lhs => rw [← Real.sq_sqrt hp_pos.le, Real.log_pow]
        norm_num
      linarith only [h1, h2]
    calc (pSeq k : ℝ)⁻¹ * Real.log (pSeq k : ℝ)
        ≤ (pSeq k : ℝ)⁻¹ * (2 * Real.sqrt (pSeq k : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 2 / Real.sqrt (pSeq k : ℝ) := by
          conv_lhs => lhs; rw [← Real.sq_sqrt hp_pos.le]
          field_simp [hsq_pos.ne']

lemma tendsto_inv_mul_log_kernel_ratio {nSeq pSeq : ℕ → ℕ} {A x y : ℕ → ℝ}
    {r A₀ x₀ y₀ : ℝ} (hp_top : Tendsto pSeq atTop atTop) (hr : 1 < r)
    (hnp : Tendsto (fun k ↦ (nSeq k : ℝ) / (pSeq k : ℝ)) atTop (𝓝 r))
    (hA_pos : ∀ᶠ k in atTop, 0 < A k)
    (hA_log : Tendsto (fun k ↦ (pSeq k : ℝ)⁻¹ * Real.log (A k)) atTop (𝓝 A₀))
    (hx : Tendsto x atTop (𝓝 x₀)) (hx₀ : 0 < x₀)
    (hy : Tendsto y atTop (𝓝 y₀)) (hy₀ : 0 < y₀) :
    Tendsto (fun k ↦ (pSeq k : ℝ)⁻¹ *
        Real.log (A k * (x k ^ (((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / 2) /
          y k ^ (((nSeq k : ℝ) - 1) / 2))))
      atTop (𝓝 (A₀ + ((r - 1) * Real.log x₀ - r * Real.log y₀) / 2)) := by
  have hinvp : Tendsto (fun k ↦ (pSeq k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hp_top)
  have hc1 : Tendsto (fun k ↦ ((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / (2 * (pSeq k : ℝ)))
      atTop (𝓝 ((r - 1) / 2)) := by
    have hrew : (fun k ↦ ((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / (2 * (pSeq k : ℝ))) =ᶠ[atTop]
        (fun k ↦ ((nSeq k : ℝ) / (pSeq k : ℝ) - 1 - (pSeq k : ℝ)⁻¹) / 2) := by
      filter_upwards [hp_top.eventually (eventually_ge_atTop 1)] with k hpk
      have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
      field_simp [hp_pos.ne']
    have hlim : Tendsto (fun k ↦ ((nSeq k : ℝ) / (pSeq k : ℝ) - 1 - (pSeq k : ℝ)⁻¹) / 2)
        atTop (𝓝 ((r - 1 - 0) / 2)) := ((hnp.sub tendsto_const_nhds).sub hinvp).div_const 2
    rw [sub_zero] at hlim; exact hlim.congr' hrew.symm
  have hc2 : Tendsto (fun k ↦ ((nSeq k : ℝ) - 1) / (2 * (pSeq k : ℝ))) atTop (𝓝 (r / 2)) := by
    have hrew : (fun k ↦ ((nSeq k : ℝ) - 1) / (2 * (pSeq k : ℝ))) =ᶠ[atTop]
        (fun k ↦ ((nSeq k : ℝ) / (pSeq k : ℝ) - (pSeq k : ℝ)⁻¹) / 2) := by
      filter_upwards [hp_top.eventually (eventually_ge_atTop 1)] with k hpk
      have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
      field_simp [hp_pos.ne']
    have hlim : Tendsto (fun k ↦ ((nSeq k : ℝ) / (pSeq k : ℝ) - (pSeq k : ℝ)⁻¹) / 2)
        atTop (𝓝 ((r - 0) / 2)) := (hnp.sub hinvp).div_const 2
    rw [sub_zero] at hlim; exact hlim.congr' hrew.symm
  have hcomb := hA_log.add ((hc1.mul ((Real.continuousAt_log hx₀.ne').tendsto.comp hx)).sub
    (hc2.mul ((Real.continuousAt_log hy₀.ne').tendsto.comp hy)))
  rw [show (r - 1) / 2 * Real.log x₀ - r / 2 * Real.log y₀ =
      ((r - 1) * Real.log x₀ - r * Real.log y₀) / 2 by ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hp_top.eventually (eventually_ge_atTop 1), hA_pos,
    hx.eventually (Ioi_mem_nhds hx₀), hy.eventually (Ioi_mem_nhds hy₀),
    hnp.eventually (Ioi_mem_nhds hr)] with k hpk hAk hxk hyk _
  have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hxp_pos : 0 < x k ^ (((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hxk _
  have hyp_pos : 0 < y k ^ (((nSeq k : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hyk _
  dsimp only [Function.comp_apply]
  rw [Real.log_mul hAk.ne' (div_pos hxp_pos hyp_pos).ne',
    Real.log_div hxp_pos.ne' hyp_pos.ne', Real.log_rpow hxk, Real.log_rpow hyk]
  field_simp [hp_pos.ne']

lemma tendsto_inv_mul_log_kernel_ratio_one {nSeq pSeq : ℕ → ℕ} {x y : ℕ → ℝ}
    {r x₀ y₀ : ℝ} (hp_top : Tendsto pSeq atTop atTop) (hr : 1 < r)
    (hnp : Tendsto (fun k ↦ (nSeq k : ℝ) / (pSeq k : ℝ)) atTop (𝓝 r))
    (hx : Tendsto x atTop (𝓝 x₀)) (hx₀ : 0 < x₀)
    (hy : Tendsto y atTop (𝓝 y₀)) (hy₀ : 0 < y₀) :
    Tendsto (fun k ↦ (pSeq k : ℝ)⁻¹ *
        Real.log (x k ^ (((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / 2) /
          y k ^ (((nSeq k : ℝ) - 1) / 2)))
      atTop (𝓝 (((r - 1) * Real.log x₀ - r * Real.log y₀) / 2)) := by
  have h := tendsto_inv_mul_log_kernel_ratio (A := fun _ ↦ 1) (A₀ := 0) hp_top hr hnp
    (Eventually.of_forall fun _ ↦ zero_lt_one)
    (by simp only [Real.log_one, mul_zero]; exact tendsto_const_nhds) hx hx₀ hy hy₀
  simpa only [one_mul, zero_add] using h

lemma tendsto_div_add_const {nSeq pSeq : ℕ → ℕ} {r a c₁ c₂ : ℝ}
    (hp_top : Tendsto pSeq atTop atTop)
    (hnp : Tendsto (fun k ↦ (nSeq k : ℝ) / (pSeq k : ℝ)) atTop (𝓝 r)) :
    Tendsto (fun k ↦ (a * (nSeq k : ℝ) + c₁) / ((pSeq k : ℝ) + c₂)) atTop (𝓝 (a * r)) := by
  have hinvp : Tendsto (fun k ↦ (pSeq k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hp_top)
  have hrew : (fun k ↦ (a * (nSeq k : ℝ) + c₁) / ((pSeq k : ℝ) + c₂)) =ᶠ[atTop]
      (fun k ↦ (a * ((nSeq k : ℝ) / (pSeq k : ℝ)) + c₁ * (pSeq k : ℝ)⁻¹) /
        (1 + c₂ * (pSeq k : ℝ)⁻¹)) := by
    filter_upwards [hp_top.eventually (eventually_ge_atTop 1)] with k hpk
    have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
    field_simp [hp_pos.ne']
  have hlim : Tendsto (fun k ↦ (a * ((nSeq k : ℝ) / (pSeq k : ℝ)) + c₁ * (pSeq k : ℝ)⁻¹) /
      (1 + c₂ * (pSeq k : ℝ)⁻¹)) atTop (𝓝 ((a * r + c₁ * 0) / (1 + c₂ * 0))) :=
    ((tendsto_const_nhds.mul hnp).add (tendsto_const_nhds.mul hinvp)).div
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hinvp)) (by norm_num)
  rw [mul_zero, mul_zero, add_zero, add_zero, div_one] at hlim
  exact hlim.congr' hrew.symm

private lemma eventually_p_le_n {nSeq pSeq : ℕ → ℕ} {r : ℝ}
    (hp_top : Tendsto pSeq atTop atTop) (hr : 1 < r)
    (hnp : Tendsto (fun k ↦ (nSeq k : ℝ) / (pSeq k : ℝ)) atTop (𝓝 r)) :
    ∀ᶠ k in atTop, pSeq k ≤ nSeq k := by
  filter_upwards [hp_top.eventually (eventually_ge_atTop 1),
    hnp.eventually (Ioi_mem_nhds hr)] with k hpk hnk
  have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := (lt_div_iff₀ hp_pos).mp hnk
  rw [one_mul] at h1
  exact (Nat.cast_le (α := ℝ)).mp h1.le

lemma eventually_p_add_one_le_n {nSeq pSeq : ℕ → ℕ} {r : ℝ}
    (hp_top : Tendsto pSeq atTop atTop) (hr : 1 < r)
    (hnp : Tendsto (fun k ↦ (nSeq k : ℝ) / (pSeq k : ℝ)) atTop (𝓝 r)) :
    ∀ᶠ k in atTop, (pSeq k : ℝ) + 1 ≤ (nSeq k : ℝ) := by
  filter_upwards [hp_top.eventually (eventually_ge_atTop 1),
    (tendsto_natCast_atTop_atTop.comp hp_top).eventually (eventually_ge_atTop (2 / (r - 1))),
    hnp.eventually (Ioi_mem_nhds (by linarith : (1 + r) / 2 < r))] with k hpk hp_min hnk
  dsimp only [Function.comp_apply] at hp_min
  have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := (lt_div_iff₀ hp_pos).mp hnk
  have h2 : 1 ≤ ((r - 1) / 2) * (pSeq k : ℝ) := by
    have h' := mul_le_mul_of_nonneg_right hp_min (by positivity : 0 ≤ (r - 1) / 2)
    have heq : 2 / (r - 1) * ((r - 1) / 2) = 1 := by field_simp [(by linarith : r - 1 ≠ 0)]
    linarith only [h', heq]
  linarith only [h1, h2]

lemma eventually_gPriorKernel_antitone_crit {nSeq pSeq : ℕ → ℕ} {bSeq uSeq : ℕ → ℝ}
    {r b₀ u₀ : ℝ} (hp_top : Tendsto pSeq atTop atTop)
    (hnp : Tendsto (fun k ↦ (nSeq k : ℝ) / (pSeq k : ℝ)) atTop (𝓝 r))
    (hb : Tendsto bSeq atTop (𝓝 b₀)) (hu : Tendsto uSeq atTop (𝓝 u₀))
    (hcrit_lim : (r - 1) - r * b₀ - b₀ * u₀ < 0) :
    ∀ᶠ k in atTop, ((nSeq k : ℝ) - (pSeq k : ℝ) - 1) -
      ((nSeq k : ℝ) - 1) * bSeq k - (pSeq k : ℝ) * bSeq k * uSeq k ≤ 0 := by
  have hinvp : Tendsto (fun k ↦ (pSeq k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hp_top)
  have hrew : (fun k ↦ (((nSeq k : ℝ) - (pSeq k : ℝ) - 1) -
      ((nSeq k : ℝ) - 1) * bSeq k - (pSeq k : ℝ) * bSeq k * uSeq k) / (pSeq k : ℝ)) =ᶠ[atTop]
      (fun k ↦ ((nSeq k : ℝ) / (pSeq k : ℝ) - 1 - (pSeq k : ℝ)⁻¹) -
        ((nSeq k : ℝ) / (pSeq k : ℝ) - (pSeq k : ℝ)⁻¹) * bSeq k - bSeq k * uSeq k) := by
    filter_upwards [hp_top.eventually (eventually_ge_atTop 1)] with k hpk
    have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
    field_simp [hp_pos.ne']
  have hlim : Tendsto (fun k ↦ ((nSeq k : ℝ) / (pSeq k : ℝ) - 1 - (pSeq k : ℝ)⁻¹) -
      ((nSeq k : ℝ) / (pSeq k : ℝ) - (pSeq k : ℝ)⁻¹) * bSeq k - bSeq k * uSeq k) atTop
      (𝓝 ((r - 1) - r * b₀ - b₀ * u₀)) := by
    simpa only [sub_zero] using (((hnp.sub tendsto_const_nhds).sub hinvp).sub
      ((hnp.sub hinvp).mul hb)).sub (hb.mul hu)
  filter_upwards [hp_top.eventually (eventually_ge_atTop 1),
    (hlim.congr' hrew.symm).eventually (Iic_mem_nhds hcrit_lim)] with k hpk hk
  have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
  exact (div_nonpos_iff.mp hk).elim (fun h ↦ absurd h.2 (not_le_of_gt hp_pos)) (fun h ↦ h.1)

lemma abs_log_one_add_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.log (1 + x) - Real.log (1 + y)| ≤ |x - y| := by
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm (Real.log (1 + x)), abs_sub_comm x y]
    exact this hy hx (le_of_not_ge hxy)
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy1 (by linarith))),
    abs_of_nonneg (sub_nonneg.mpr hxy), ← Real.log_div hx1.ne' hy1.ne']
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx1 hy1)
  have hdiv : (1 + x) / (1 + y) - 1 = (x - y) / (1 + y) := by field_simp [hy1.ne']; ring
  exact hlog.trans (hdiv ▸ div_le_self (sub_nonneg.mpr hxy) (by linarith))

end AnalyticHelpers

/-! ### Section 2: `bayesFactorFS` and `bayesFactorIPH` Proportional Limits -/

section FSAndIPH

/-- Proportional-regime limit `bayesFactorFS (n_k) (p_k) (b_k) → 0` whenever `p_k → ∞`,
`n_k / p_k → r > 1`, and `b_k ≥ c₀ > 0` eventually. -/
theorem tendsto_bayesFactorFS_proportional {nSeq pSeq : ℕ → ℕ} {bSeq : ℕ → ℝ} {r c₀ : ℝ}
    (hp_top : Tendsto pSeq atTop atTop) (hr : 1 < r) (hc₀ : 0 < c₀)
    (hnp : Tendsto (fun k ↦ (nSeq k : ℝ) / (pSeq k : ℝ)) atTop (𝓝 r))
    (hb : ∀ᶠ k in atTop, c₀ ≤ bSeq k) :
    Tendsto (fun k ↦ bayesFactorFS (nSeq k) (pSeq k) (bSeq k)) atTop (𝓝 0) := by
  let c₁ : ℝ := min c₀ 1
  have hc₁0 : 0 < c₁ := lt_min hc₀ one_pos
  have hc₁1 : c₁ ≤ 1 := min_le_right c₀ 1
  have hnp1 : ∀ᶠ k in atTop, 1 ≤ nSeq k ∧ 1 ≤ pSeq k ∧ (nSeq k : ℝ) ≤ 2 * r * (pSeq k : ℝ) := by
    filter_upwards [hp_top.eventually (eventually_ge_atTop 1),
      hnp.eventually (Ioo_mem_nhds hr (by linarith : r < 2 * r))] with k hpk hnk
    have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_gt : (pSeq k : ℝ) < (nSeq k : ℝ) := by
      have h1 := (lt_div_iff₀ hp_pos).mp hnk.1
      linarith
    have hp_le : pSeq k ≤ nSeq k := Nat.cast_le.mp hn_gt.le
    have hn1 : 1 ≤ nSeq k := le_trans hpk hp_le
    exact ⟨hn1, hpk, (div_le_iff₀ hp_pos).mp hnk.2.le⟩
  have hbound : ∀ᶠ k in atTop,
      bayesFactorFS (nSeq k) (pSeq k) (bSeq k) ≤ Real.exp (-(pSeq k : ℝ)) := by
    have hn_ge_p : ∀ᶠ k in atTop, pSeq k ≤ nSeq k := by
      filter_upwards [hp_top.eventually (eventually_ge_atTop 1),
        hnp.eventually (Ioi_mem_nhds hr)] with k hpk hk
      have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (pSeq k : ℝ) ≤ (nSeq k : ℝ) := by
        have := (lt_div_iff₀ hp_pos).mp hk
        linarith
      exact Nat.cast_le.mp h1
    have hlog_top : Tendsto (fun k ↦ Real.log (1 + (nSeq k : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 1
        (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono' atTop hn_ge_p hp_top)))
    filter_upwards [hb, hnp1, hlog_top.eventually_ge_atTop (2 * r * Real.log c₁⁻¹ + 2)] with
      k hbk ⟨hn1, hp1, hn_le⟩ hlogn
    have hb_ge : c₁ ≤ bSeq k := (min_le_left c₀ 1).trans hbk
    have hanti := bayesFactorFS_anti_b (p := pSeq k) hn1 hc₁0 hb_ge
    have hn_pos : (0 : ℝ) < (nSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1nc : 0 < 1 + (nSeq k : ℝ) * c₁ := by positivity
    have h1n : 0 < 1 + (nSeq k : ℝ) := by positivity
    have hratio : (1 + (nSeq k : ℝ)) / (1 + (nSeq k : ℝ) * c₁) ≤ c₁⁻¹ := by
      rw [div_le_iff₀ h1nc]
      have hdiff : c₁⁻¹ * (1 + (nSeq k : ℝ) * c₁) - (1 + (nSeq k : ℝ)) = c₁⁻¹ * (1 - c₁) := by
        field_simp [hc₁0.ne']; ring
      have hnn : 0 ≤ c₁⁻¹ * (1 - c₁) := mul_nonneg (inv_nonneg.mpr hc₁0.le) (sub_nonneg.mpr hc₁1)
      linarith only [hdiff, hnn]
    have hexp_nn : 0 ≤ ((nSeq k : ℝ) - 1) / 2 := by linarith [(Nat.one_le_cast (α := ℝ)).mpr hn1]
    have hfs_eq : bayesFactorFS (nSeq k) (pSeq k) c₁ =
        (1 + (nSeq k : ℝ)) ^ (-((pSeq k : ℝ) / 2)) *
          ((1 + (nSeq k : ℝ)) / (1 + (nSeq k : ℝ) * c₁)) ^ (((nSeq k : ℝ) - 1) / 2) := by
      rw [bayesFactorFS_def, Real.div_rpow h1n.le h1nc.le, ← mul_div_assoc, ← Real.rpow_add h1n]
      congr 2; ring
    have hpow_le : (1 + (nSeq k : ℝ)) ^ (-((pSeq k : ℝ) / 2)) *
        ((1 + (nSeq k : ℝ)) / (1 + (nSeq k : ℝ) * c₁)) ^ (((nSeq k : ℝ) - 1) / 2) ≤
        Real.exp (-((pSeq k : ℝ) / 2) * Real.log (1 + (nSeq k : ℝ)) +
          (((nSeq k : ℝ) - 1) / 2) * Real.log c₁⁻¹) := by
      rw [Real.exp_add, Real.rpow_def_of_pos h1n, mul_comm (Real.log (1 + (nSeq k : ℝ)))]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      refine (Real.rpow_le_rpow (by positivity) hratio hexp_nn).trans_eq ?_
      rw [Real.rpow_def_of_pos (inv_pos.mpr hc₁0), mul_comm]
    have hlogc_nn : 0 ≤ Real.log c₁⁻¹ := Real.log_nonneg ((one_le_inv₀ hc₁0).mpr hc₁1)
    have hexp_le : -((pSeq k : ℝ) / 2) * Real.log (1 + (nSeq k : ℝ)) +
        (((nSeq k : ℝ) - 1) / 2) * Real.log c₁⁻¹ ≤ -(pSeq k : ℝ) := by
      have h1 : (((nSeq k : ℝ) - 1) / 2) * Real.log c₁⁻¹ ≤ r * (pSeq k : ℝ) * Real.log c₁⁻¹ := by
        nlinarith
      have h2 : (pSeq k : ℝ) * (r * Real.log c₁⁻¹ + 1) ≤
          (pSeq k : ℝ) / 2 * Real.log (1 + (nSeq k : ℝ)) := by nlinarith
      linarith
    exact hanti.trans (hfs_eq ▸ (hpow_le.trans (Real.exp_le_exp.mpr hexp_le)))
  have hexp_zero : Tendsto (fun k ↦ Real.exp (-(pSeq k : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atBot_iff.mpr (tendsto_natCast_atTop_atTop.comp hp_top))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero ?_ hbound
  filter_upwards [hb, hnp1] with k hbk ⟨_, _, _⟩
  exact (bayesFactorFS_pos (lt_of_lt_of_le hc₀ hbk)).le

/-- Exact scaled log limit of `bayesFactorIPH (n_k) (p_k) (b_k)` as `p_k → ∞`, `n_k / p_k → r > 1`,
and `b_k → b₀ > 0`. -/
theorem tendsto_inv_mul_log_bayesFactorIPH_proportional {nSeq pSeq : ℕ → ℕ} {bSeq : ℕ → ℝ}
    {r b₀ : ℝ} (hp_top : Tendsto pSeq atTop atTop) (hr : 1 < r) (hb₀ : 0 < b₀)
    (hnp : Tendsto (fun k ↦ (nSeq k : ℝ) / (pSeq k : ℝ)) atTop (𝓝 r))
    (hb : Tendsto bSeq atTop (𝓝 b₀)) :
    Tendsto (fun k ↦ (pSeq k : ℝ)⁻¹ * Real.log (bayesFactorIPH (nSeq k) (pSeq k) (bSeq k)))
      atTop (𝓝 (((r - 1) * Real.log (1 + 2 * r) - r * Real.log (1 + 2 * r * b₀)) / 2)) := by
  let g : ℕ → ℝ := fun k ↦ 2 * (nSeq k : ℝ) / ((pSeq k : ℝ) + 1)
  have hg_lim : Tendsto g atTop (𝓝 (2 * r)) := by
    simpa [g] using tendsto_div_add_const (a := 2) (c₁ := 0) (c₂ := 1) hp_top hnp
  exact (tendsto_inv_mul_log_kernel_ratio_one (x := fun k ↦ 1 + g k)
    (y := fun k ↦ 1 + g k * bSeq k) hp_top hr hnp (tendsto_const_nhds.add hg_lim) (by linarith)
    (tendsto_const_nhds.add (hg_lim.mul hb)) (by nlinarith)).congr fun k ↦ by
      rw [bayesFactorIPH_def]

/-- Proportional limit `bayesFactorIPH (n_k) (p_k) (b_k) → 0` when `0 ≤ δ < boundaryIPH r` and
`b_k → (r - 1) / (r * (1 + δ))`. -/
theorem tendsto_bayesFactorIPH_proportional_zero {nSeq pSeq : ℕ → ℕ} {bSeq : ℕ → ℝ}
    {r δ : ℝ} (hp_top : Tendsto pSeq atTop atTop) (hr : 1 < r) (hδ0 : 0 ≤ δ)
    (hδ : δ < boundaryIPH r) (hnp : Tendsto (fun k ↦ (nSeq k : ℝ) / (pSeq k : ℝ)) atTop (𝓝 r))
    (hb : Tendsto bSeq atTop (𝓝 ((r - 1) / (r * (1 + δ))))) :
    Tendsto (fun k ↦ bayesFactorIPH (nSeq k) (pSeq k) (bSeq k)) atTop (𝓝 0) := by
  let b₀ : ℝ := (r - 1) / (r * (1 + δ))
  let bStar : ℝ := (r - 1) / (r * (1 + boundaryIPH r))
  have hb₀ : 0 < b₀ := div_pos (by linarith) (mul_pos (by linarith) (by linarith))
  have hStar_pos : 0 < boundaryIPH r := boundaryIPH_pos hr
  have hb_lt : bStar < b₀ := div_lt_div_of_pos_left (by linarith)
    (mul_pos (by linarith) (by linarith)) (by nlinarith)
  have hmem : (r, boundaryIPH r) ∈ paperInconsistencySetIPH :=
    (mem_paperInconsistencySetIPH_iff_le_boundaryIPH _).mpr ⟨hr, hStar_pos.le, le_rfl⟩
  rw [mem_paperInconsistencySetIPH_iff] at hmem
  have h1Star : 0 < 1 + 2 * r * bStar := by positivity
  have h1b₀ : 0 < 1 + 2 * r * b₀ := by positivity
  have hStar_le : (r - 1) * Real.log (1 + 2 * r) - r * Real.log (1 + 2 * r * bStar) ≤ 0 := by
    have hlog := Real.log_le_log (by positivity) hmem.2.2
    rw [Real.log_one, Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne'
      (Real.rpow_pos_of_pos (by positivity) _).ne', Real.log_rpow (by positivity),
      Real.log_rpow (by positivity),
      show 1 + 2 * (r - 1) / (1 + boundaryIPH r) = 1 + 2 * r * bStar by
        dsimp [bStar]; field_simp [(by linarith : r ≠ 0), (by linarith : 1 + boundaryIPH r ≠ 0)]]
      at hlog
    linarith
  have hL_neg : ((r - 1) * Real.log (1 + 2 * r) - r * Real.log (1 + 2 * r * b₀)) / 2 < 0 := by
    have hlog_lt : Real.log (1 + 2 * r * bStar) < Real.log (1 + 2 * r * b₀) :=
      Real.log_lt_log h1Star (by nlinarith)
    nlinarith
  have hpos : ∀ᶠ k in atTop, 0 < bayesFactorIPH (nSeq k) (pSeq k) (bSeq k) :=
    (hb.eventually (Ioi_mem_nhds hb₀)).mono fun k hbk ↦ bayesFactorIPH_pos hbk
  exact tendsto_zero_of_inv_mul_log_tendsto hp_top hpos
    (tendsto_inv_mul_log_bayesFactorIPH_proportional hp_top hr hb₀ hnp hb) hL_neg

/-- Proportional divergence `bayesFactorIPH (n_k) (p_k) (b_k) → ∞` when `boundaryIPH r < δ` and
`b_k → (r - 1) / (r * (1 + δ))`. -/
theorem tendsto_bayesFactorIPH_proportional_atTop {nSeq pSeq : ℕ → ℕ} {bSeq : ℕ → ℝ}
    {r δ : ℝ} (hp_top : Tendsto pSeq atTop atTop) (hr : 1 < r)
    (hδ : boundaryIPH r < δ) (hnp : Tendsto (fun k ↦ (nSeq k : ℝ) / (pSeq k : ℝ)) atTop (𝓝 r))
    (hb : Tendsto bSeq atTop (𝓝 ((r - 1) / (r * (1 + δ))))) :
    Tendsto (fun k ↦ bayesFactorIPH (nSeq k) (pSeq k) (bSeq k)) atTop atTop := by
  let b₀ : ℝ := (r - 1) / (r * (1 + δ))
  have hδ0 : 0 ≤ δ := (boundaryIPH_pos hr).le.trans hδ.le
  have hb₀ : 0 < b₀ := div_pos (by linarith) (mul_pos (by linarith) (by linarith))
  have hnot : (r, δ) ∉ paperInconsistencySetIPH := fun h ↦ by
    rw [mem_paperInconsistencySetIPH_iff_le_boundaryIPH] at h; linarith [h.2.2]
  rw [mem_paperInconsistencySetIPH_iff] at hnot
  push Not at hnot
  have hgt1 : 1 < (1 + 2 * r) ^ (r - 1) * (1 + 2 * (r - 1) / (1 + δ)) ^ (-r) := hnot hr hδ0
  have hlog : 0 < (r - 1) * Real.log (1 + 2 * r) - r * Real.log (1 + 2 * r * b₀) := by
    have h1 := Real.log_lt_log zero_lt_one hgt1
    rw [Real.log_one, Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne'
      (Real.rpow_pos_of_pos (by positivity) _).ne', Real.log_rpow (by positivity),
      Real.log_rpow (by positivity),
      show 1 + 2 * (r - 1) / (1 + δ) = 1 + 2 * r * b₀ by
        dsimp [b₀]; field_simp [(by linarith : r ≠ 0), (by linarith : 1 + δ ≠ 0)]] at h1
    linarith
  have hpos : ∀ᶠ k in atTop, 0 < bayesFactorIPH (nSeq k) (pSeq k) (bSeq k) :=
    (hb.eventually (Ioi_mem_nhds hb₀)).mono fun k hbk ↦ bayesFactorIPH_pos hbk
  exact tendsto_atTop_of_inv_mul_log_tendsto hp_top hpos
    (tendsto_inv_mul_log_bayesFactorIPH_proportional hp_top hr hb₀ hnp hb) (by linarith)

private lemma iph_drift_r2_constants :
    let bStar : ℝ := (Real.sqrt 5 - 1) / 4
    1 + 4 * bStar = Real.sqrt 5 ∧ 0 < 1 + boundaryIPH 2 ∧
      (2 * (1 + boundaryIPH 2))⁻¹ = bStar ∧ 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 ∧
      0 < bStar ∧ bStar < 1 / 2 ∧ Real.log (Real.sqrt 5) = Real.log 5 / 2 := by
  intro bStar
  have h1Star : 0 < 1 + boundaryIPH 2 := by linarith [boundaryIPH_pos (by norm_num : (1 : ℝ) < 2)]
  have hbnd2 : 1 + boundaryIPH 2 = 2 / (Real.sqrt 5 - 1) := by
    rw [boundaryIPH_def, add_sub_cancel, show (1 + 2 * (2 : ℝ)) = 5 by norm_num,
      show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    ring
  have hsqrt5 : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsqrt5_ub : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨by dsimp [bStar]; ring, h1Star, ?_, hsqrt5, hsqrt5_ub,
    by dsimp [bStar]; linarith only [hsqrt5], by dsimp [bStar]; linarith only [hsqrt5_ub],
    by rw [Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]; ring⟩
  rw [hbnd2, show 2 * (2 / (Real.sqrt 5 - 1)) = 4 / (Real.sqrt 5 - 1) by ring, inv_div]

private lemma tendsto_p_rpow_neg_quarter {pSeq : ℕ → ℕ} (hp_top : Tendsto pSeq atTop atTop) :
    Tendsto (fun k ↦ (pSeq k : ℝ) ^ (-1 / 4 : ℝ)) atTop (𝓝 0) :=
  ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    (tendsto_natCast_atTop_atTop.comp hp_top)).congr fun k ↦ by simp [neg_div]

private lemma tendsto_p_rpow_three_quarters {pSeq : ℕ → ℕ} (hp_top : Tendsto pSeq atTop atTop) :
    Tendsto (fun k ↦ (pSeq k : ℝ) ^ (3 / 4 : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
    (tendsto_natCast_atTop_atTop.comp hp_top)

/-- Boundary-drift divergence at `r = 2`: along `n_k = 2 * p_k` and
`b_k = (2 * (1 + boundaryIPH 2 + s * p_k ^ (-1/4)))⁻¹` (`0 < s`), `bayesFactorIPH → ∞`. -/
theorem tendsto_bayesFactorIPH_drift_atTop {pSeq : ℕ → ℕ} {s : ℝ}
    (hp_top : Tendsto pSeq atTop atTop) (hs : 0 < s) :
    Tendsto (fun k ↦ bayesFactorIPH (2 * pSeq k) (pSeq k)
        ((2 * (1 + boundaryIPH 2 + s * (pSeq k : ℝ) ^ (-1 / 4 : ℝ)))⁻¹))
      atTop atTop := by
  set bStar : ℝ := (Real.sqrt 5 - 1) / 4
  obtain ⟨hbStar_eq, h1Star, hbStar_val, hsqrt5, _, hbStar_pos, _, hlog_sqrt5⟩ :=
    iph_drift_r2_constants
  have hsqrt5_pos : 0 < Real.sqrt 5 := by linarith only [hsqrt5]
  let b_hi : ℕ → ℝ := fun k ↦ (2 * (1 + boundaryIPH 2 + s * (pSeq k : ℝ) ^ (-1 / 4 : ℝ)))⁻¹
  have hp_rpow := tendsto_p_rpow_neg_quarter hp_top
  have hp34 := tendsto_p_rpow_three_quarters hp_top
  set c : ℝ := 2 * bStar * s / (Real.sqrt 5 * (1 + boundaryIPH 2 + 1))
  have hc_pos : 0 < c := by positivity
  have hev : ∀ᶠ k in atTop,
      Real.exp (c * (pSeq k : ℝ) ^ (3 / 4 : ℝ) - (Real.log 5 / 4 + 1)) ≤
        bayesFactorIPH (2 * pSeq k) (pSeq k) (b_hi k) := by
    filter_upwards [hp_top.eventually (eventually_ge_atTop 4),
      hp_rpow.eventually (Iio_mem_nhds (by positivity : 0 < 1 / s))] with k hpk hs_lt
    have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp4 : (4 : ℝ) ≤ (pSeq k : ℝ) := by exact_mod_cast hpk
    have hp_rpow_pos : 0 < (pSeq k : ℝ) ^ (-1 / 4 : ℝ) := Real.rpow_pos_of_pos hp_pos _
    have hs_ub : s * (pSeq k : ℝ) ^ (-1 / 4 : ℝ) < 1 := by
      simpa [mul_inv_cancel₀ hs.ne'] using mul_lt_mul_of_pos_left hs_lt hs
    have hs_nn : 0 < s * (pSeq k : ℝ) ^ (-1 / 4 : ℝ) := mul_pos hs hp_rpow_pos
    have hden_pos : 0 < 1 + boundaryIPH 2 + s * (pSeq k : ℝ) ^ (-1 / 4 : ℝ) :=
      add_pos h1Star hs_nn
    have hbi_pos : 0 < b_hi k := by dsimp [b_hi]; positivity
    have hbi_diff : bStar - b_hi k =
        bStar * (s * (pSeq k : ℝ) ^ (-1 / 4 : ℝ)) /
          (1 + boundaryIPH 2 + s * (pSeq k : ℝ) ^ (-1 / 4 : ℝ)) := by
      dsimp [b_hi, bStar]; rw [← hbStar_val]; field_simp [h1Star.ne', hden_pos.ne']; ring
    have hbi_diff_lb : bStar * s / (1 + boundaryIPH 2 + 1) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ) ≤
        bStar - b_hi k := by
      rw [hbi_diff, div_mul_eq_mul_div, mul_assoc]
      exact div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith only [hs_ub])
    have h4p_le : 2 * ((2 * pSeq k : ℕ) : ℝ) / ((pSeq k : ℝ) + 1) ≤ 4 := by
      push_cast; rw [div_le_iff₀ (by positivity)]; linarith only [hp_pos]
    have hlog_num : Real.log 5 - 1 / ((pSeq k : ℝ) + 1) ≤
        Real.log (1 + 2 * ((2 * pSeq k : ℕ) : ℝ) / ((pSeq k : ℝ) + 1)) := by
      have hp1_ne : (pSeq k : ℝ) + 1 ≠ 0 := by positivity
      have h5p1 : 0 < 5 * (pSeq k : ℝ) + 1 := by positivity
      have h4p_eq : 1 + 2 * ((2 * pSeq k : ℕ) : ℝ) / ((pSeq k : ℝ) + 1) =
          (5 * (pSeq k : ℝ) + 1) / ((pSeq k : ℝ) + 1) := by
        push_cast; field_simp [hp1_ne]; ring
      rw [h4p_eq, sub_le_iff_le_add, ← sub_le_iff_le_add',
        ← Real.log_div (by norm_num) (div_pos h5p1 (by positivity)).ne']
      have hrat : 5 / ((5 * (pSeq k : ℝ) + 1) / ((pSeq k : ℝ) + 1)) - 1 =
          4 / (5 * (pSeq k : ℝ) + 1) := by
        rw [div_div_eq_mul_div, div_sub_one h5p1.ne']; ring
      have hbd1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 5)
        (div_pos h5p1 (by positivity : (0 : ℝ) < (pSeq k : ℝ) + 1)))
      rw [hrat] at hbd1
      refine hbd1.trans ?_; rw [div_le_div_iff₀ h5p1 (by positivity)]; linarith only [hp4]
    have hlog_den : Real.log (1 + 2 * ((2 * pSeq k : ℕ) : ℝ) / ((pSeq k : ℝ) + 1) * b_hi k) ≤
        Real.log (Real.sqrt 5) - 4 * (bStar - b_hi k) / Real.sqrt 5 := by
      have h1 : 1 + 2 * ((2 * pSeq k : ℕ) : ℝ) / ((pSeq k : ℝ) + 1) * b_hi k ≤ 1 + 4 * b_hi k :=
        by nlinarith [h4p_le, hbi_pos]
      have h3 : Real.log ((1 + 4 * b_hi k) / Real.sqrt 5) ≤ (1 + 4 * b_hi k) / Real.sqrt 5 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) hsqrt5_pos.ne'] at h3
      have h4 : (1 + 4 * b_hi k) / Real.sqrt 5 - 1 = -(4 * (bStar - b_hi k) / Real.sqrt 5) := by
        rw [← hbStar_eq]; field_simp [hsqrt5_pos.ne']; ring
      linarith only [Real.log_le_log (by positivity) h1, h3, h4]
    have hbf_pos : 0 < bayesFactorIPH (2 * pSeq k) (pSeq k) (b_hi k) := bayesFactorIPH_pos hbi_pos
    rw [← Real.exp_log hbf_pos, Real.exp_le_exp, bayesFactorIPH_def,
      Real.log_div (Real.rpow_pos_of_pos (by positivity) _).ne'
        (Real.rpow_pos_of_pos (by positivity) _).ne',
      Real.log_rpow (by positivity), Real.log_rpow (by positivity)]
    have hexp1 : 0 ≤ (((2 * pSeq k : ℕ) : ℝ) - (pSeq k : ℝ) - 1) / 2 := by
      push_cast; linarith only [hp4]
    have hexp2 : 0 ≤ (((2 * pSeq k : ℕ) : ℝ) - 1) / 2 := by push_cast; linarith only [hp4]
    have hcomb1 := mul_le_mul_of_nonneg_left hlog_num hexp1
    have hcomb2 := mul_le_mul_of_nonneg_left hlog_den hexp2
    rw [hlog_sqrt5] at hcomb2
    have hterm1 : (((2 * pSeq k : ℕ) : ℝ) - (pSeq k : ℝ) - 1) / 2 * (1 / ((pSeq k : ℝ) + 1)) ≤
        1 / 2 := by
      push_cast; rw [div_mul_div_comm, div_le_iff₀ (by positivity)]; nlinarith only [hp4]
    have hterm2 : c * (pSeq k : ℝ) ^ (3 / 4 : ℝ) ≤
        (((2 * pSeq k : ℕ) : ℝ) - 1) / 2 * (4 * (bStar - b_hi k) / Real.sqrt 5) := by
      have hp_split : (pSeq k : ℝ) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ) = (pSeq k : ℝ) ^ (3 / 4 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one (pSeq k : ℝ)]
        rw [← Real.rpow_add hp_pos]; norm_num
      have h2p : (pSeq k : ℝ) / 2 ≤ (((2 * pSeq k : ℕ) : ℝ) - 1) / 2 := by
        push_cast; linarith only [hp4]
      have hmul1 : (pSeq k : ℝ) / 2 *
          (4 * (bStar * s / (1 + boundaryIPH 2 + 1) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ)) /
            Real.sqrt 5) ≤
          (((2 * pSeq k : ℕ) : ℝ) - 1) / 2 * (4 * (bStar - b_hi k) / Real.sqrt 5) :=
        mul_le_mul h2p (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hbi_diff_lb (by norm_num : (0 : ℝ) ≤ 4)) hsqrt5_pos.le)
          (by positivity) hexp2
      refine le_trans ?_ hmul1
      rw [← hp_split]
      have hden2 : (1 + boundaryIPH 2 + 1 : ℝ) ≠ 0 := by linarith only [h1Star]
      exact (show c * ((pSeq k : ℝ) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ)) =
        (pSeq k : ℝ) / 2 * (4 * (bStar * s / (1 + boundaryIPH 2 + 1) *
          (pSeq k : ℝ) ^ (-1 / 4 : ℝ)) / Real.sqrt 5) by
        dsimp [c]; field_simp [hsqrt5_pos.ne', hden2]; ring).le
    have hlog5_eq : (((2 * pSeq k : ℕ) : ℝ) - (pSeq k : ℝ) - 1) / 2 * Real.log 5 -
        (((2 * pSeq k : ℕ) : ℝ) - 1) / 2 * (Real.log 5 / 2) = -(Real.log 5 / 4) := by
      push_cast; ring
    linarith only [hcomb1, hcomb2, hterm1, hterm2, hlog5_eq]
  exact tendsto_atTop_mono' atTop hev
    (Real.tendsto_exp_atTop.comp ((hp34.const_mul_atTop hc_pos).atTop_add tendsto_const_nhds))

/-- Boundary-drift decay to `0` at `r = 2`: along `n_k = 2 * p_k` and
`b_k = (2 * (1 + boundaryIPH 2 - s * p_k ^ (-1/4)))⁻¹` (`0 < s`), `bayesFactorIPH → 0`. -/
theorem tendsto_bayesFactorIPH_drift_zero {pSeq : ℕ → ℕ} {s : ℝ}
    (hp_top : Tendsto pSeq atTop atTop) (hs : 0 < s) :
    Tendsto (fun k ↦ bayesFactorIPH (2 * pSeq k) (pSeq k)
        ((2 * (1 + boundaryIPH 2 - s * (pSeq k : ℝ) ^ (-1 / 4 : ℝ)))⁻¹))
      atTop (𝓝 0) := by
  set bStar : ℝ := (Real.sqrt 5 - 1) / 4
  obtain ⟨hbStar_eq, h1Star, hbStar_val, hsqrt5, hsqrt5_ub, hbStar_pos, hbStar_lt, hlog_sqrt5⟩ :=
    iph_drift_r2_constants
  have hsqrt5_pos : 0 < Real.sqrt 5 := by linarith only [hsqrt5]
  let b_lo : ℕ → ℝ := fun k ↦ (2 * (1 + boundaryIPH 2 - s * (pSeq k : ℝ) ^ (-1 / 4 : ℝ)))⁻¹
  have hp_rpow := tendsto_p_rpow_neg_quarter hp_top
  have hp34 := tendsto_p_rpow_three_quarters hp_top
  set c : ℝ := (7 / 12 : ℝ) * (bStar * s / (1 + boundaryIPH 2))
  have hc_pos : 0 < c := by positivity
  have hev_pos : ∀ᶠ k in atTop, 0 < b_lo k := by
    filter_upwards [hp_rpow.eventually (Iio_mem_nhds (by positivity :
        0 < (1 + boundaryIPH 2) / (2 * s)))] with k hk
    have hlt : s * (pSeq k : ℝ) ^ (-1 / 4 : ℝ) < (1 + boundaryIPH 2) / 2 := by
      linarith only [(lt_div_iff₀ (by positivity : 0 < 2 * s)).mp hk]
    have hden0 : 0 < 1 + boundaryIPH 2 - s * (pSeq k : ℝ) ^ (-1 / 4 : ℝ) := by
      linarith only [h1Star, hlt]
    dsimp [b_lo]; positivity
  have hev_le : ∀ᶠ k in atTop,
      bayesFactorIPH (2 * pSeq k) (pSeq k) (b_lo k) ≤
        Real.exp (-(c * (pSeq k : ℝ) ^ (3 / 4 : ℝ) - 4)) := by
    filter_upwards [hp_top.eventually (eventually_ge_atTop 4),
      hp_rpow.eventually (Iio_mem_nhds (by positivity : 0 < (1 + boundaryIPH 2) / (2 * s)))]
      with k hpk hs_lt
    have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp4 : (4 : ℝ) ≤ (pSeq k : ℝ) := by exact_mod_cast hpk
    have hp_rpow_pos : 0 < (pSeq k : ℝ) ^ (-1 / 4 : ℝ) := Real.rpow_pos_of_pos hp_pos _
    have hs_ub : s * (pSeq k : ℝ) ^ (-1 / 4 : ℝ) < (1 + boundaryIPH 2) / 2 := by
      linarith only [(lt_div_iff₀ (by positivity : 0 < 2 * s)).mp hs_lt]
    have hden_pos : 0 < 1 + boundaryIPH 2 - s * (pSeq k : ℝ) ^ (-1 / 4 : ℝ) := by
      linarith only [h1Star, hs_ub]
    have hlo_pos : 0 < b_lo k := by dsimp [b_lo]; positivity
    have hlo_ub : b_lo k ≤ 2 * bStar := by
      rw [show 2 * bStar = (1 + boundaryIPH 2)⁻¹ by
        dsimp [bStar]; rw [← hbStar_val]; field_simp [h1Star.ne']]
      exact inv_anti₀ h1Star (by linarith only [hs_ub])
    have hlo_diff : b_lo k - bStar =
        bStar * (s * (pSeq k : ℝ) ^ (-1 / 4 : ℝ)) /
          (1 + boundaryIPH 2 - s * (pSeq k : ℝ) ^ (-1 / 4 : ℝ)) := by
      rw [eq_div_iff hden_pos.ne']
      dsimp [b_lo, bStar]; rw [← hbStar_val, mul_inv, mul_inv]
      have hDD := mul_inv_cancel₀ hden_pos.ne'
      have hSS := mul_inv_cancel₀ h1Star.ne'
      linear_combination (1 / 2 : ℝ) * hDD - (1 / 2 : ℝ) * hSS
    have hlo_diff_lb : bStar * s / (1 + boundaryIPH 2) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ) ≤
        b_lo k - bStar := by
      rw [hlo_diff, div_mul_eq_mul_div, mul_assoc]
      have hs_rpow : 0 < s * (pSeq k : ℝ) ^ (-1 / 4 : ℝ) := mul_pos hs hp_rpow_pos
      exact div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith only [hs_rpow])
    have h4p_le : 2 * ((2 * pSeq k : ℕ) : ℝ) / ((pSeq k : ℝ) + 1) ≤ 4 := by
      push_cast; rw [div_le_iff₀ (by positivity)]; linarith only [hp_pos]
    have hlog_num : Real.log (1 + 2 * ((2 * pSeq k : ℕ) : ℝ) / ((pSeq k : ℝ) + 1)) ≤
        Real.log 5 :=
      Real.log_le_log (by positivity) (by nlinarith [h4p_le])
    have hlog_shift : 4 * (b_lo k - bStar) / (2 * Real.sqrt 5) ≤
        Real.log (1 + 4 * b_lo k) - Real.log (Real.sqrt 5) := by
      have hdiv : (1 + 4 * b_lo k) / Real.sqrt 5 = 1 + 4 * (b_lo k - bStar) / Real.sqrt 5 := by
        rw [← hbStar_eq]; field_simp [hsqrt5_pos.ne']; ring
      rw [← Real.log_div (by positivity) hsqrt5_pos.ne', hdiv]
      set u : ℝ := 4 * (b_lo k - bStar) / Real.sqrt 5
      have hu_nn : 0 ≤ u := by dsimp [u]; rw [hlo_diff]; positivity
      have hu_ub : u ≤ 1 := by
        have hb4 : 4 * (b_lo k - bStar) ≤ 4 * bStar := by linarith only [hlo_ub]
        dsimp [u, bStar] at *; rw [div_le_one hsqrt5_pos]; linarith only [hb4, hbStar_eq]
      have hlog_u : u / (1 + u) ≤ Real.log (1 + u) := by
        rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
        · simp [← hu0]
        · have hinv := Real.log_lt_sub_one_of_pos
            (inv_pos.mpr (by linarith only [hu_pos] : 0 < 1 + u))
            (by rw [inv_ne_one]; linarith only [hu_pos])
          rw [Real.log_inv] at hinv
          have heq : 1 - (1 + u)⁻¹ = u / (1 + u) := by
            field_simp [(by linarith only [hu_pos] : 1 + u ≠ 0)]; ring
          linarith only [hinv, heq]
      calc 4 * (b_lo k - bStar) / (2 * Real.sqrt 5)
          = u / 2 := by dsimp [u]; ring
        _ ≤ u / (1 + u) :=
            div_le_div_of_nonneg_left hu_nn (by positivity) (by linarith only [hu_ub])
        _ ≤ Real.log (1 + u) := hlog_u
    have hlog_den_tail : -(4 * b_lo k / ((pSeq k : ℝ) + 1)) ≤
        Real.log (1 + 2 * ((2 * pSeq k : ℕ) : ℝ) / ((pSeq k : ℝ) + 1) * b_lo k) -
          Real.log (1 + 4 * b_lo k) := by
      have ha_ge : 1 ≤ 1 + 2 * ((2 * pSeq k : ℕ) : ℝ) / ((pSeq k : ℝ) + 1) * b_lo k := by
        have : 0 ≤ 2 * ((2 * pSeq k : ℕ) : ℝ) / ((pSeq k : ℝ) + 1) * b_lo k := by positivity
        linarith
      have h1 := Real.log_le_sub_one_of_pos
        (div_pos (by positivity : 0 < 1 + 4 * b_lo k) (zero_lt_one.trans_le ha_ge))
      rw [Real.log_div (by positivity) (by positivity)] at h1
      have hgap : (1 + 4 * b_lo k) / (1 + 2 * ((2 * pSeq k : ℕ) : ℝ) / ((pSeq k : ℝ) + 1) *
          b_lo k) - 1 ≤ 4 * b_lo k / ((pSeq k : ℝ) + 1) := by
        have hdiff : (1 + 4 * b_lo k) -
            (1 + 2 * ((2 * pSeq k : ℕ) : ℝ) / ((pSeq k : ℝ) + 1) * b_lo k) =
            4 * b_lo k / ((pSeq k : ℝ) + 1) := by
          push_cast; field_simp [(by positivity : (pSeq k : ℝ) + 1 ≠ 0)]; ring
        rw [div_sub_one (by linarith), hdiff]
        exact div_le_self (by positivity) ha_ge
      linarith only [h1, hgap]
    have hbf_pos : 0 < bayesFactorIPH (2 * pSeq k) (pSeq k) (b_lo k) := bayesFactorIPH_pos hlo_pos
    rw [← Real.exp_log hbf_pos, Real.exp_le_exp, bayesFactorIPH_def,
      Real.log_div (Real.rpow_pos_of_pos (by positivity) _).ne'
        (Real.rpow_pos_of_pos (by positivity) _).ne',
      Real.log_rpow (by positivity), Real.log_rpow (by positivity)]
    have hexp1 : 0 ≤ (((2 * pSeq k : ℕ) : ℝ) - (pSeq k : ℝ) - 1) / 2 := by
      push_cast; linarith only [hp4]
    have hexp2 : 0 ≤ (((2 * pSeq k : ℕ) : ℝ) - 1) / 2 := by push_cast; linarith only [hp4]
    have hcomb1 := mul_le_mul_of_nonneg_left hlog_num hexp1
    have hden_lb : Real.log 5 / 2 + 4 * (b_lo k - bStar) / (2 * Real.sqrt 5) -
        4 * b_lo k / ((pSeq k : ℝ) + 1) ≤
        Real.log (1 + 2 * ((2 * pSeq k : ℕ) : ℝ) / ((pSeq k : ℝ) + 1) * b_lo k) := by
      linarith only [hlog_shift, hlog_den_tail, hlog_sqrt5]
    have hcomb2 := mul_le_mul_of_nonneg_left hden_lb hexp2
    have hterm_tail : (((2 * pSeq k : ℕ) : ℝ) - 1) / 2 * (4 * b_lo k / ((pSeq k : ℝ) + 1)) ≤ 4 := by
      push_cast
      have h4 : 4 * b_lo k ≤ 4 := by
        change b_lo k ≤ 2 * ((Real.sqrt 5 - 1) / 4) at hlo_ub
        linarith only [hlo_ub, hbStar_lt]
      have hfrac : (2 * (pSeq k : ℝ) - 1) / (2 * ((pSeq k : ℝ) + 1)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith only [hp_pos]
      calc (2 * (pSeq k : ℝ) - 1) / 2 * (4 * b_lo k / ((pSeq k : ℝ) + 1))
          = ((2 * (pSeq k : ℝ) - 1) / (2 * ((pSeq k : ℝ) + 1))) * (4 * b_lo k) := by
            field_simp [(by positivity : (pSeq k : ℝ) + 1 ≠ 0)]
        _ ≤ 1 * 4 := mul_le_mul hfrac h4 (by positivity) zero_le_one
        _ = 4 := one_mul 4
    have hterm_main : c * (pSeq k : ℝ) ^ (3 / 4 : ℝ) ≤
        (((2 * pSeq k : ℕ) : ℝ) - 1) / 2 * (4 * (b_lo k - bStar) / (2 * Real.sqrt 5)) := by
      have hp_split : (pSeq k : ℝ) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ) = (pSeq k : ℝ) ^ (3 / 4 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one (pSeq k : ℝ)]
        rw [← Real.rpow_add hp_pos]; norm_num
      have h2p : (7 / 12 : ℝ) * (pSeq k : ℝ) ≤
          ((((2 * pSeq k : ℕ) : ℝ) - 1) / 2) * (2 / Real.sqrt 5) := by
        push_cast; rw [mul_div_assoc', le_div_iff₀ hsqrt5_pos]; nlinarith only [hp4, hsqrt5_ub]
      calc c * (pSeq k : ℝ) ^ (3 / 4 : ℝ)
          = (7 / 12 : ℝ) * (pSeq k : ℝ) *
              (bStar * s / (1 + boundaryIPH 2) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ)) := by
            rw [← hp_split]; dsimp [c]; ring
        _ ≤ ((((2 * pSeq k : ℕ) : ℝ) - 1) / 2 * (2 / Real.sqrt 5)) * (b_lo k - bStar) :=
            mul_le_mul h2p hlo_diff_lb (by positivity) (by positivity)
        _ = (((2 * pSeq k : ℕ) : ℝ) - 1) / 2 * (4 * (b_lo k - bStar) / (2 * Real.sqrt 5)) := by
            ring
    have hlog5_eq : (((2 * pSeq k : ℕ) : ℝ) - (pSeq k : ℝ) - 1) / 2 * Real.log 5 -
        (((2 * pSeq k : ℕ) : ℝ) - 1) / 2 * (Real.log 5 / 2) = -(Real.log 5 / 4) := by
      push_cast; ring
    have hlog5_nn : 0 ≤ Real.log 5 / 4 := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
    linarith only [hcomb1, hcomb2, hterm_tail, hterm_main, hlog5_eq, hlog5_nn]
  have hexp_zero :
      Tendsto (fun k ↦ Real.exp (-(c * (pSeq k : ℝ) ^ (3 / 4 : ℝ) - 4))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atBot_iff.mpr ((hp34.const_mul_atTop hc_pos).atTop_add tendsto_const_nhds))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
    (hev_pos.mono fun k h ↦ (bayesFactorIPH_pos h).le) hev_le

end FSAndIPH


end Papers.arxiv_2505_11705

end
