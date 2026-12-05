module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander D. Kolesnik, "A diffusion model
   of surface soil pollution based on planar finite-velocity stochastic motion with random
   lifetime", arXiv:2511.08116, https://arxiv.org/abs/2511.08116v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08116.PBMHypergeometric

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Auxiliary Unit-Interval Laplace Integral for Prudnikov–Brychkov–Marichev Formula 2.3.7.3

This module sets up the normalized Laplace–radical integral
`lightUnitIntegral k α z = ∫ u in Ioi 1, u ^ (α - 1) * exp (-z * u) * (u ^ 2 - 1) ^ ((k - 1) / 2)`
and its closed-form expression `lightUnitClosed k α z`, proves parametric differentiation in `z`,
and establishes the Mellin–Gamma remainder expansion on `Ioi 1`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Real Nat Interval

namespace Papers.arxiv_2511_08116

/-! ### Exponential Taylor remainder and Mellin–Gamma identity -/

private noncomputable def expNegRemainder (N : ℕ) (y : ℝ) : ℝ :=
  Real.exp (-y) - ∑ m ∈ Finset.range (N + 1), (-y) ^ m / m.factorial

private lemma measurable_expNegRemainder (N : ℕ) : Measurable (expNegRemainder N) := by
  unfold expNegRemainder
  fun_prop

private lemma hasDerivAt_expNegRemainder_zero (y : ℝ) :
    HasDerivAt (expNegRemainder 0) (-Real.exp (-y)) y := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-y)) y := by
    convert (hasDerivAt_id' y).neg.exp using 1
    simp
  have h2 : expNegRemainder 0 = fun s : ℝ ↦ Real.exp (-s) - 1 := by
    ext s; simp [expNegRemainder]
  rw [h2]
  exact h1.sub_const (1 : ℝ)

private lemma hasDerivAt_expNegRemainder_succ (N : ℕ) (y : ℝ) :
    HasDerivAt (expNegRemainder (N + 1)) (-expNegRemainder N y) y := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-y)) y := by
    convert (hasDerivAt_id' y).neg.exp using 1
    simp
  have hsum : HasDerivAt (fun s : ℝ ↦ ∑ m ∈ Finset.range (N + 2), (-s) ^ m / m.factorial)
      (-∑ m ∈ Finset.range (N + 1), (-y) ^ m / m.factorial) y := by
    have hfun : (fun s : ℝ ↦ ∑ m ∈ Finset.range (N + 2), (-s) ^ m / m.factorial) =
        fun s : ℝ ↦ (∑ m ∈ Finset.range (N + 1), (-s) ^ (m + 1) / (m + 1).factorial) + 1 := by
      ext s; rw [Finset.sum_range_succ']; simp
    rw [hfun]
    have h0 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 y := hasDerivAt_const y (1 : ℝ)
    have hrest : HasDerivAt
        (fun s : ℝ ↦ ∑ m ∈ Finset.range (N + 1), (-s) ^ (m + 1) / (m + 1).factorial)
        (-∑ m ∈ Finset.range (N + 1), (-y) ^ m / m.factorial) y := by
      have hterm : ∀ m ∈ Finset.range (N + 1),
          HasDerivAt (fun s : ℝ ↦ (-s) ^ (m + 1) / (m + 1).factorial)
            (-((-y) ^ m / m.factorial)) y := by
        intro m _
        have hp : HasDerivAt (fun s : ℝ ↦ (-s) ^ (m + 1))
            ((m + 1 : ℕ) * (-y) ^ m * (-1)) y :=
          ((hasDerivAt_id' y).neg).pow (m + 1)
        refine (hp.div_const ((m + 1).factorial : ℝ)).congr_deriv ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hm_ne : (m.factorial : ℝ) ≠ 0 := by positivity
        have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hm_ne, hm1_ne]
      simpa [Finset.sum_neg_distrib] using HasDerivAt.fun_sum hterm
    simpa using hrest.fun_add h0
  refine (h1.sub hsum).congr_deriv ?_
  dsimp only [expNegRemainder]
  ring

private lemma norm_expNegRemainder_le (N : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ‖expNegRemainder N y‖ ≤ y ^ (N + 1) / (N + 1).factorial := by
  induction N generalizing y with
  | zero =>
    have h0 : expNegRemainder 0 0 = 0 := by simp [expNegRemainder]
    have hb : ∀ s ∈ Icc (0 : ℝ) y, ‖-Real.exp (-s)‖ ≤ 1 := fun s hs ↦ by
      rw [norm_neg, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith [hs.1])
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hasDerivAt_expNegRemainder_zero s).hasDerivWithinAt) hb
      (convex_Icc 0 y) (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy)
    simpa [h0, abs_of_nonneg hy] using hm
  | succ N ih =>
    have h0 : expNegRemainder (N + 1) 0 = 0 := by
      simp [expNegRemainder, Finset.sum_range_succ']
    have hcont : Continuous fun s : ℝ ↦ -expNegRemainder N s :=
      (by unfold expNegRemainder; fun_prop : Continuous (expNegRemainder N)).neg
    have hftc : (∫ s in (0 : ℝ)..y, -expNegRemainder N s) = expNegRemainder (N + 1) y := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_expNegRemainder_succ N s) (hcont.intervalIntegrable 0 y),
        h0, sub_zero]
    have hbound_int : Continuous fun s : ℝ ↦ s ^ (N + 1) / ((N + 1).factorial : ℝ) := by
      fun_prop
    have hle : ‖∫ s in (0 : ℝ)..y, -expNegRemainder N s‖ ≤
        ∫ s in (0 : ℝ)..y, s ^ (N + 1) / ((N + 1).factorial : ℝ) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hy ?_ (hbound_int.intervalIntegrable 0 y)
      filter_upwards with s hs
      rw [norm_neg]
      exact ih hs.1.le
    rw [hftc] at hle
    refine hle.trans_eq ?_
    rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero (N + 1)),
      sub_zero, Nat.factorial_succ (N + 1), Nat.cast_mul, div_div]
    push_cast
    ring

private lemma norm_expNegRemainder_le_prev (N : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ‖expNegRemainder N y‖ ≤ 2 * (y ^ N / N.factorial) := by
  rcases N with _ | M
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    calc ‖expNegRemainder 0 y‖ ≤ Real.exp (-y) + 1 := by
          dsimp only [expNegRemainder]
          simpa using norm_sub_le (Real.exp (-y)) 1
      _ ≤ 1 + 1 := by linarith [Real.exp_le_one_iff.mpr (by linarith : -y ≤ 0)]
      _ = 2 := by norm_num
  · calc ‖expNegRemainder (M + 1) y‖
        ≤ ‖expNegRemainder M y‖ + ‖(-y) ^ (M + 1) / (M + 1).factorial‖ := by
          have hsub : expNegRemainder (M + 1) y =
              expNegRemainder M y - (-y) ^ (M + 1) / (M + 1).factorial := by
            dsimp only [expNegRemainder]; rw [Finset.sum_range_succ]; ring
          rw [hsub]; exact norm_sub_le _ _
      _ ≤ y ^ (M + 1) / (M + 1).factorial + y ^ (M + 1) / (M + 1).factorial := by
          have h1 := norm_expNegRemainder_le M hy
          have h2 : ‖(-y) ^ (M + 1) / (M + 1).factorial‖ = y ^ (M + 1) / (M + 1).factorial := by
            rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonneg hy,
              abs_of_pos (by positivity : (0 : ℝ) < (M + 1).factorial)]
          linarith
      _ = 2 * (y ^ (M + 1) / (M + 1).factorial) := by ring

private lemma integrableOn_rpow_mul_expNegRemainder (m : ℕ) {alpha : ℝ}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) :
    IntegrableOn (fun v : ℝ ↦ v ^ (alpha - 2 - (m : ℝ)) * expNegRemainder m v) (Ioi (0 : ℝ)) := by
  have hmeas : Measurable fun v : ℝ ↦ v ^ (alpha - 2 - (m : ℝ)) * expNegRemainder m v :=
    Measurable.mul (by fun_prop) (measurable_expNegRemainder m)
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hpow : IntegrableOn (fun v : ℝ ↦ (1 / (m + 1).factorial : ℝ) * v ^ (alpha - 1))
        (Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    refine hpow.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hv.1 _)]
    have hrem := norm_expNegRemainder_le m hv.1.le
    have hpow_eq : v ^ (alpha - 2 - (m : ℝ)) * (v ^ (m + 1) / (m + 1).factorial) =
        (1 / (m + 1).factorial : ℝ) * v ^ (alpha - 1) := by
      rw [← Real.rpow_natCast v (m + 1), div_eq_mul_inv, ← mul_assoc, ← Real.rpow_add hv.1]
      push_cast; ring_nf
    calc v ^ (alpha - 2 - (m : ℝ)) * ‖expNegRemainder m v‖
        ≤ v ^ (alpha - 2 - (m : ℝ)) * (v ^ (m + 1) / (m + 1).factorial) :=
          mul_le_mul_of_nonneg_left hrem (Real.rpow_pos_of_pos hv.1 _).le
      _ = (1 / (m + 1).factorial : ℝ) * v ^ (alpha - 1) := hpow_eq
  · have hpow : IntegrableOn (fun v : ℝ ↦ (2 / m.factorial : ℝ) * v ^ (alpha - 2)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : alpha - 2 < -1) zero_lt_one).const_mul _
    refine hpow.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 1 < v)
    have hv_pos : 0 < v := zero_lt_one.trans hv
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hv_pos _)]
    have hrem := norm_expNegRemainder_le_prev m hv_pos.le
    have hpow_eq : v ^ (alpha - 2 - (m : ℝ)) * (2 * (v ^ m / m.factorial)) =
        (2 / m.factorial : ℝ) * v ^ (alpha - 2) := by
      rw [← Real.rpow_natCast v m, div_eq_mul_inv, ← mul_assoc, ← mul_assoc,
        mul_comm _ (2 : ℝ), mul_assoc (2 : ℝ), ← Real.rpow_add hv_pos]
      ring_nf
    calc v ^ (alpha - 2 - (m : ℝ)) * ‖expNegRemainder m v‖
        ≤ v ^ (alpha - 2 - (m : ℝ)) * (2 * (v ^ m / m.factorial)) :=
          mul_le_mul_of_nonneg_left hrem (Real.rpow_pos_of_pos hv_pos _).le
      _ = (2 / m.factorial : ℝ) * v ^ (alpha - 2) := hpow_eq

private lemma integral_Ioi_zero_of_hasDerivAt_of_tendsto {f f' : ℝ → ℝ}
    (hbot : Tendsto f (𝓝[>] 0) (𝓝 0)) (htop : Tendsto f atTop (𝓝 0))
    (hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f' x) x) (hf' : IntegrableOn f' (Ioi 0)) :
    ∫ x in Ioi (0 : ℝ), f' x = 0 := by
  let g : ℝ → ℝ := fun x ↦ if 0 < x then f x else 0
  have hg_cont : ContinuousWithinAt g (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    have hg0 : g 0 = 0 := by simp [g]
    rw [ContinuousWithinAt, hg0]
    refine hbot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp [g, hx]
  have hg_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (f' x) x := by
    intro x (hx : 0 < x)
    refine (hderiv x hx).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y (hy : 0 < y)
    simp [g, hy]
  have hg_top : Tendsto g atTop (𝓝 0) := by
    refine htop.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
    simp [g, hx]
  simpa [g] using integral_Ioi_of_hasDerivAt_of_tendsto hg_cont hg_deriv hf' hg_top

private lemma integral_rpow_mul_expNegRemainder (m : ℕ) {alpha : ℝ}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) :
    (∫ v in Ioi (0 : ℝ), v ^ (alpha - 2 - (m : ℝ)) * expNegRemainder m v) =
      Real.Gamma (alpha - 1 - (m : ℝ)) := by
  induction m with
  | zero =>
    let g : ℝ → ℝ := fun v ↦ v ^ (alpha - 1) * expNegRemainder 0 v
    let g' : ℝ → ℝ := fun v ↦
      (alpha - 1) * (v ^ (alpha - 2) * expNegRemainder 0 v) - v ^ (alpha - 1) * Real.exp (-v)
    have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt g (g' v) v := fun v (hv : 0 < v) ↦ by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ (alpha - 1)) ((alpha - 1) * v ^ (alpha - 1 - 1)) v := by
        convert (hasDerivAt_id' v).rpow_const (Or.inl hv.ne') using 1; ring
      refine (hp.mul (hasDerivAt_expNegRemainder_zero v)).congr_deriv ?_
      dsimp only [g']; rw [show alpha - 1 - 1 = alpha - 2 by ring]; ring
    have hbot : Tendsto g (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim : Tendsto (fun v : ℝ ↦ v ^ alpha) (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun v : ℝ ↦ v ^ alpha) (𝓝 0) (𝓝 ((0 : ℝ) ^ alpha)) :=
          (Real.continuous_rpow_const halpha0.le).continuousAt
        rw [Real.zero_rpow halpha0.ne'] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
      dsimp only [g]
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hv _)]
      calc v ^ (alpha - 1) * ‖expNegRemainder 0 v‖
          ≤ v ^ (alpha - 1) * (v ^ 1 / (1 : ℕ).factorial) :=
            mul_le_mul_of_nonneg_left (norm_expNegRemainder_le 0 hv.le)
              (Real.rpow_pos_of_pos hv _).le
        _ = v ^ alpha := by
            simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
            calc v ^ (alpha - 1) * v = v ^ (alpha - 1) * v ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = v ^ ((alpha - 1) + 1) := (Real.rpow_add hv _ _).symm
              _ = v ^ alpha := by ring_nf
    have htop : Tendsto g atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim : Tendsto (fun v : ℝ ↦ 2 * v ^ (alpha - 1)) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < -(alpha - 1))).const_mul 2
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with v (hv : 0 < v)
      dsimp only [g]
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hv _)]
      have hrem : ‖expNegRemainder 0 v‖ ≤ 2 := by simpa using norm_expNegRemainder_le_prev 0 hv.le
      nlinarith [Real.rpow_pos_of_pos hv (alpha - 1)]
    have h1_int : IntegrableOn (fun v : ℝ ↦ (alpha - 1) * (v ^ (alpha - 2) * expNegRemainder 0 v))
        (Ioi 0) :=
      ((integrableOn_rpow_mul_expNegRemainder 0 halpha0 halpha1).congr_fun
        (fun v _ ↦ by simp) measurableSet_Ioi).const_mul (alpha - 1)
    have h2_int : IntegrableOn (fun v : ℝ ↦ v ^ (alpha - 1) * Real.exp (-v)) (Ioi 0) := by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := alpha - 1) (b := 1)
        (by linarith) one_pos one_pos
      exact h.congr_fun (fun v _ ↦ by simp [Real.rpow_one]) measurableSet_Ioi
    have h0 := integral_Ioi_zero_of_hasDerivAt_of_tendsto hbot htop hderiv (h1_int.sub h2_int)
    dsimp only [g'] at h0
    rw [integral_sub h1_int h2_int, integral_const_mul] at h0
    have hgamma : (∫ v in Ioi (0 : ℝ), v ^ (alpha - 1) * Real.exp (-v)) = Real.Gamma alpha := by
      simpa using Real.integral_rpow_mul_exp_neg_mul_Ioi halpha0 one_pos
    rw [hgamma] at h0
    have hga : Real.Gamma alpha = (alpha - 1) * Real.Gamma (alpha - 1) := by
      conv_lhs => rw [show alpha = (alpha - 1) + 1 by ring]
      exact Real.Gamma_add_one (by linarith)
    rw [hga] at h0
    have ha1_ne : alpha - 1 ≠ 0 := by linarith
    simp only [Nat.cast_zero, sub_zero]
    exact mul_left_cancel₀ ha1_ne (by linarith)
  | succ m ih =>
    let g : ℝ → ℝ := fun v ↦ v ^ (alpha - 2 - (m : ℝ)) * expNegRemainder (m + 1) v
    let g' : ℝ → ℝ := fun v ↦
      (alpha - 2 - (m : ℝ)) * (v ^ (alpha - 2 - ((m + 1 : ℕ) : ℝ)) * expNegRemainder (m + 1) v) -
        v ^ (alpha - 2 - (m : ℝ)) * expNegRemainder m v
    have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt g (g' v) v := fun v (hv : 0 < v) ↦ by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ (alpha - 2 - (m : ℝ)))
          ((alpha - 2 - (m : ℝ)) * v ^ (alpha - 2 - (m : ℝ) - 1)) v := by
        convert (hasDerivAt_id' v).rpow_const (Or.inl hv.ne') using 1; ring
      refine (hp.mul (hasDerivAt_expNegRemainder_succ m v)).congr_deriv ?_
      dsimp only [g']
      have hexp : alpha - 2 - (m : ℝ) - 1 = alpha - 2 - ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hexp]; ring
    have hbot : Tendsto g (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim : Tendsto (fun v : ℝ ↦ (1 / (m + 2).factorial : ℝ) * v ^ alpha)
          (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun v : ℝ ↦ v ^ alpha) (𝓝 0) (𝓝 ((0 : ℝ) ^ alpha)) :=
          (Real.continuous_rpow_const halpha0.le).continuousAt
        rw [Real.zero_rpow halpha0.ne'] at h0
        simpa using (h0.mono_left nhdsWithin_le_nhds).const_mul (1 / (m + 2).factorial : ℝ)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
      dsimp only [g]
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hv _)]
      have hpow_eq : v ^ (alpha - 2 - (m : ℝ)) * (v ^ (m + 2) / (m + 2).factorial) =
          (1 / (m + 2).factorial : ℝ) * v ^ alpha := by
        rw [← Real.rpow_natCast v (m + 2), div_eq_mul_inv, ← mul_assoc, ← Real.rpow_add hv]
        push_cast; ring_nf
      calc v ^ (alpha - 2 - (m : ℝ)) * ‖expNegRemainder (m + 1) v‖
          ≤ v ^ (alpha - 2 - (m : ℝ)) * (v ^ (m + 2) / (m + 2).factorial) :=
            mul_le_mul_of_nonneg_left (norm_expNegRemainder_le (m + 1) hv.le)
              (Real.rpow_pos_of_pos hv _).le
        _ = (1 / (m + 2).factorial : ℝ) * v ^ alpha := hpow_eq
    have htop : Tendsto g atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim : Tendsto (fun v : ℝ ↦ (2 / (m + 1).factorial : ℝ) * v ^ (alpha - 1))
          atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < -(alpha - 1))).const_mul
          (2 / (m + 1).factorial : ℝ)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with v (hv : 0 < v)
      dsimp only [g]
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hv _)]
      have hpow_eq : v ^ (alpha - 2 - (m : ℝ)) * (2 * (v ^ (m + 1) / (m + 1).factorial)) =
          (2 / (m + 1).factorial : ℝ) * v ^ (alpha - 1) := by
        rw [← Real.rpow_natCast v (m + 1), div_eq_mul_inv, ← mul_assoc, ← mul_assoc,
          mul_comm _ (2 : ℝ), mul_assoc (2 : ℝ), ← Real.rpow_add hv]
        push_cast; ring_nf
      calc v ^ (alpha - 2 - (m : ℝ)) * ‖expNegRemainder (m + 1) v‖
          ≤ v ^ (alpha - 2 - (m : ℝ)) * (2 * (v ^ (m + 1) / (m + 1).factorial)) :=
            mul_le_mul_of_nonneg_left (norm_expNegRemainder_le_prev (m + 1) hv.le)
              (Real.rpow_pos_of_pos hv _).le
        _ = (2 / (m + 1).factorial : ℝ) * v ^ (alpha - 1) := hpow_eq
    have h1_int : IntegrableOn
        (fun v : ℝ ↦ (alpha - 2 - (m : ℝ)) *
          (v ^ (alpha - 2 - ((m + 1 : ℕ) : ℝ)) * expNegRemainder (m + 1) v)) (Ioi 0) :=
      (integrableOn_rpow_mul_expNegRemainder (m + 1) halpha0 halpha1).const_mul _
    have h2_int := integrableOn_rpow_mul_expNegRemainder m halpha0 halpha1
    have h0 := integral_Ioi_zero_of_hasDerivAt_of_tendsto hbot htop hderiv (h1_int.sub h2_int)
    dsimp only [g'] at h0
    rw [integral_sub h1_int h2_int, integral_const_mul, ih] at h0
    have hga : Real.Gamma (alpha - 1 - (m : ℝ)) =
        (alpha - 2 - (m : ℝ)) * Real.Gamma (alpha - 1 - ((m + 1 : ℕ) : ℝ)) := by
      conv_lhs =>
        rw [show alpha - 1 - (m : ℝ) = (alpha - 1 - ((m + 1 : ℕ) : ℝ)) + 1 by push_cast; ring]
      rw [Real.Gamma_add_one (by push_cast; linarith)]
      push_cast; ring
    rw [hga] at h0
    have ha2_ne : alpha - 2 - (m : ℝ) ≠ 0 := by linarith
    exact mul_left_cancel₀ ha2_ne (by linarith)

/-! ### Auxiliary unit integral `lightUnitIntegral` and closed form `lightUnitClosed` -/

/-- The normalized unit-lower-limit Laplace-radical integral
`∫ u in Ioi 1, u ^ (alpha - 1) * Real.exp (-z * u) * (u ^ 2 - 1) ^ ((k - 1) / 2)`. -/
noncomputable def lightUnitIntegral (k : ℕ) (alpha z : ℝ) : ℝ :=
  ∫ u in Ioi (1 : ℝ), u ^ (alpha - 1) * Real.exp (-z * u) * (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2)

lemma lightUnitIntegral_def (k : ℕ) (alpha z : ℝ) :
    lightUnitIntegral k alpha z =
      ∫ u in Ioi (1 : ℝ),
        u ^ (alpha - 1) * Real.exp (-z * u) * (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2) := rfl

/-- The closed-form Beta–${}_1F_2$ hypergeometric expression matching `lightUnitIntegral k alpha z`
for `0 < alpha`, `0 < z`, and `alpha ∉ ℤ`. -/
noncomputable def lightUnitClosed (k : ℕ) (alpha z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (
    ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((alpha + (k : ℝ) - 1) / 2)) *
      generalizedHypergeometric1F2 (alpha / 2) (1 / 2) ((alpha + (k : ℝ) + 1) / 2) (z ^ 2 / 4) -
    z * ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((alpha + (k : ℝ)) / 2)) *
      generalizedHypergeometric1F2 ((1 + alpha) / 2) (3 / 2) ((alpha + (k : ℝ)) / 2 + 1)
        (z ^ 2 / 4) +
    2 * z ^ (1 - alpha - (k : ℝ)) * Real.Gamma (alpha + (k : ℝ) - 1) *
      generalizedHypergeometric1F2 (-(((k : ℝ) - 1) / 2))
        (-((alpha + (k : ℝ) - 2) / 2)) (-((alpha + (k : ℝ) - 3) / 2)) (z ^ 2 / 4))

lemma lightUnitClosed_def (k : ℕ) (alpha z : ℝ) :
    lightUnitClosed k alpha z =
      (1 / 2 : ℝ) * (
        ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((alpha + (k : ℝ) - 1) / 2)) *
          generalizedHypergeometric1F2 (alpha / 2) (1 / 2) ((alpha + (k : ℝ) + 1) / 2)
            (z ^ 2 / 4) -
        z * ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((alpha + (k : ℝ)) / 2)) *
          generalizedHypergeometric1F2 ((1 + alpha) / 2) (3 / 2) ((alpha + (k : ℝ)) / 2 + 1)
            (z ^ 2 / 4) +
        2 * z ^ (1 - alpha - (k : ℝ)) * Real.Gamma (alpha + (k : ℝ) - 1) *
          generalizedHypergeometric1F2 (-(((k : ℝ) - 1) / 2))
            (-((alpha + (k : ℝ) - 2) / 2)) (-((alpha + (k : ℝ) - 3) / 2)) (z ^ 2 / 4)) := rfl

lemma integrableOn_lightUnit (k : ℕ) {alpha z : ℝ} (halpha : 0 < alpha) (hz : 0 < z) :
    IntegrableOn
      (fun u : ℝ ↦ u ^ (alpha - 1) * Real.exp (-z * u) * (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2))
      (Ioi (1 : ℝ)) := by
  have hsplit : Ioi (1 : ℝ) = Ioc 1 2 ∪ Ioi 2 := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have heq : EqOn
        (fun u : ℝ ↦ u ^ (alpha - 1) * Real.exp (-z * u) * (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2))
        (fun u : ℝ ↦ u ^ (alpha - 1) * Real.exp (-z * u) * (u + 1) ^ (((k : ℝ) - 1) / 2) *
          (u - 1) ^ (((k : ℝ) - 1) / 2)) (Ioc 1 2) := by
      intro u hu
      dsimp only
      have hu1 : 0 < u - 1 := sub_pos.mpr hu.1
      have hu2 : 0 < u + 1 := by linarith [hu.1]
      rw [show u ^ 2 - 1 = (u - 1) * (u + 1) by ring, Real.mul_rpow hu1.le hu2.le]
      ring
    have hpow_int : IntervalIntegrable (fun u : ℝ ↦ (u - 1) ^ (((k : ℝ) - 1) / 2)) volume 1 2 := by
      have hexp : (-1 : ℝ) < ((k : ℝ) - 1) / 2 := by
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
      convert (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hexp).comp_sub_right 1
        using 1 <;> norm_num
    have hcont : ContinuousOn
        (fun u : ℝ ↦ u ^ (alpha - 1) * Real.exp (-z * u) * (u + 1) ^ (((k : ℝ) - 1) / 2))
        (uIcc 1 2) := by
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      refine ((ContinuousOn.rpow_const continuousOn_id
          fun u hu ↦ Or.inl (show u ≠ 0 by linarith [hu.1])).mul
        (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-z * u)).continuousOn).mul ?_
      exact ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl (by linarith [hu.1])
    exact (hpow_int.continuousOn_mul hcont).1.congr_fun heq.symm measurableSet_Ioc
  · have hgamma : IntegrableOn (fun u : ℝ ↦ u ^ (alpha + (k : ℝ)) * Real.exp (-z * u)) (Ioi 0) := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := alpha + (k : ℝ)) (b := z)
        (by linarith) one_pos hz
      exact h.congr_fun (fun u _ ↦ by simp [Real.rpow_one]) measurableSet_Ioi
    refine (hgamma.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 2))).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 2 < u)
    have hu_pos : 0 < u := by linarith
    have hu2_pos : 0 < u ^ 2 - 1 := by nlinarith
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hrad : (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2) ≤ u ^ (k : ℝ) := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [Nat.cast_zero, zero_sub, Real.rpow_zero]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by norm_num)
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
        calc (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2)
            ≤ (u ^ 2) ^ (((k : ℝ) - 1) / 2) :=
              Real.rpow_le_rpow hu2_pos.le (by linarith) (by linarith)
          _ = u ^ ((k : ℝ) - 1) := by
              rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le]; congr 1; ring
          _ ≤ u ^ (k : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have ha_le : u ^ (alpha - 1) ≤ u ^ alpha :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc u ^ (alpha - 1) * Real.exp (-z * u) * (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2)
        ≤ u ^ (alpha - 1) * Real.exp (-z * u) * u ^ (k : ℝ) := by gcongr
      _ = (u ^ (alpha - 1) * u ^ (k : ℝ)) * Real.exp (-z * u) := by ring
      _ ≤ (u ^ alpha * u ^ (k : ℝ)) * Real.exp (-z * u) := by gcongr
      _ = u ^ (alpha + (k : ℝ)) * Real.exp (-z * u) := by rw [← Real.rpow_add hu_pos]

lemma hasDerivAt_lightUnitIntegral (k : ℕ) {alpha z : ℝ} (halpha : 0 < alpha) (hz : 0 < z) :
    HasDerivAt (lightUnitIntegral k alpha) (-lightUnitIntegral k (alpha + 1) z) z := by
  have hz2 : 0 < z / 2 := half_pos hz
  let F : ℝ → ℝ → ℝ := fun y u ↦
    u ^ (alpha - 1) * Real.exp (-y * u) * (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2)
  let F' : ℝ → ℝ → ℝ := fun y u ↦
    -(u ^ ((alpha + 1) - 1) * Real.exp (-y * u) * (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2))
  let bound : ℝ → ℝ := fun u ↦
    u ^ ((alpha + 1) - 1) * Real.exp (-(z / 2) * u) * (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (1 : ℝ))) (s := Ioi (z / 2)) (F := F) (F' := F') (bound := bound)
    (Ioi_mem_nhds (half_lt_self hz))
    (Eventually.of_forall fun y ↦ Measurable.aestronglyMeasurable (by fun_prop))
    (integrableOn_lightUnit k halpha hz)
    (Measurable.aestronglyMeasurable (by fun_prop))
    (?_)
    (integrableOn_lightUnit k (by linarith) hz2)
    (?_)).2
  · refine hd.congr_deriv ?_
    dsimp only [F', lightUnitIntegral]; rw [integral_neg]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u) y (hy : z / 2 < y)
    have hu_pos : 0 < u := by linarith
    have hu2 : 0 < u ^ 2 - 1 := by nlinarith
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    have hexp : Real.exp (-y * u) ≤ Real.exp (-(z / 2) * u) :=
      Real.exp_le_exp.mpr (by nlinarith)
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u) y _
    have hu_pos : 0 < u := by linarith
    dsimp only [F, F']
    have h1 : HasDerivAt (fun y : ℝ ↦ -y * u) (-u) y :=
      ((hasDerivAt_id' y).neg.mul_const u).congr_deriv (by ring)
    refine (((h1.exp).const_mul (u ^ (alpha - 1))).mul_const _).congr_deriv ?_
    have hupow : u ^ (alpha - 1) * u = u ^ ((alpha + 1) - 1) := by
      calc u ^ (alpha - 1) * u = u ^ (alpha - 1) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = u ^ ((alpha - 1) + 1) := (Real.rpow_add hu_pos _ _).symm
        _ = u ^ ((alpha + 1) - 1) := by ring_nf
    calc u ^ (alpha - 1) * (Real.exp (-y * u) * -u) * (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2)
        = -((u ^ (alpha - 1) * u) * Real.exp (-y * u) *
            (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2)) := by ring
      _ = -(u ^ ((alpha + 1) - 1) * Real.exp (-y * u) * (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2)) := by
          rw [hupow]

private lemma hasSum_expNegRemainder_series (N : ℕ) (y : ℝ) :
    HasSum (fun r : ℕ ↦ (-y) ^ (N + 1 + r) / (N + 1 + r).factorial) (expNegRemainder N y) := by
  have hs := (hasSum_nat_add_iff' (N + 1)).mpr (real_hasSum_exp (-y))
  simpa [expNegRemainder, add_comm] using hs

private lemma integrableOn_finset_sum_Ioi {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) (Ioi (1 : ℝ))) :
    IntegrableOn (fun u : ℝ ↦ ∑ i ∈ s, f i u) (Ioi (1 : ℝ)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun u : ℝ ↦ ∑ i ∈ insert a s, f i u) = fun u : ℝ ↦ f a u + ∑ i ∈ s, f i u :=
      funext fun u ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_Ioi {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) (Ioi (1 : ℝ))) :
    (∫ u in Ioi (1 : ℝ), ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in Ioi (1 : ℝ), f i u := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun u : ℝ ↦ ∑ i ∈ insert a s, f i u) = fun u : ℝ ↦ f a u + ∑ i ∈ s, f i u :=
      funext fun u ↦ Finset.sum_insert ha
    have ha_int := hf a (Finset.mem_insert_self a s)
    have hs_int := integrableOn_finset_sum_Ioi s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [hfun, integral_add ha_int hs_int, Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private noncomputable def unitExpPolyTerm (alpha z : ℝ) (n m : ℕ) (u : ℝ) : ℝ :=
  ((-z) ^ m / m.factorial) * u ^ (alpha + (m : ℝ) - 2 - 2 * (n : ℝ))

private lemma integrableOn_Ioi_rpow_mul_expNegRemainder_mul {alpha z : ℝ}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) (hz : 0 < z) (n : ℕ) :
    IntegrableOn
      (fun u : ℝ ↦ u ^ (alpha - 2 - 2 * (n : ℝ)) * expNegRemainder (2 * n) (z * u))
      (Ioi (0 : ℝ)) := by
  have himg : (fun v : ℝ ↦ z⁻¹ * v) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u; simp only [mem_image, mem_Ioi]; constructor
    · rintro ⟨v, hv, rfl⟩; positivity
    · intro hu; refine ⟨z * u, mul_pos hz hu, inv_mul_cancel_left₀ hz.ne' u⟩
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun v _ ↦ ((hasDerivAt_id' v).const_mul z⁻¹).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ (inv_ne_zero hz.ne') h)]
  have hcongr : EqOn
      (fun v : ℝ ↦ |z⁻¹ * 1| •
        ((z⁻¹ * v) ^ (alpha - 2 - 2 * (n : ℝ)) * expNegRemainder (2 * n) (z * (z⁻¹ * v))))
      (fun v : ℝ ↦ (z⁻¹ * (z⁻¹) ^ (alpha - 2 - 2 * (n : ℝ))) *
        (v ^ (alpha - 2 - 2 * (n : ℝ)) * expNegRemainder (2 * n) v)) (Ioi 0) := by
    intro v (hv : 0 < v)
    beta_reduce
    rw [mul_one, abs_of_pos (inv_pos.mpr hz), smul_eq_mul,
      Real.mul_rpow (inv_nonneg.mpr hz.le) hv.le, mul_inv_cancel_left₀ hz.ne']
    ring
  have hbase : IntegrableOn
      (fun v : ℝ ↦ v ^ (alpha - 2 - 2 * (n : ℝ)) * expNegRemainder (2 * n) v) (Ioi 0) := by
    have h := integrableOn_rpow_mul_expNegRemainder (2 * n) halpha0 halpha1
    have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
    simpa only [hcast] using h
  have hmul : IntegrableOn
      (fun v : ℝ ↦ (z⁻¹ * (z⁻¹) ^ (alpha - 2 - 2 * (n : ℝ))) *
        (v ^ (alpha - 2 - 2 * (n : ℝ)) * expNegRemainder (2 * n) v)) (Ioi 0) :=
    hbase.const_mul _
  exact hmul.congr_fun hcongr.symm measurableSet_Ioi

private lemma integral_Ioi_zero_rpow_mul_expNegRemainder_mul {alpha z : ℝ}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) (hz : 0 < z) (n : ℕ) :
    (∫ u in Ioi (0 : ℝ),
      u ^ (alpha - 2 - 2 * (n : ℝ)) * expNegRemainder (2 * n) (z * u)) =
      z ^ (2 * (n : ℝ) + 1 - alpha) * Real.Gamma (alpha - 1 - 2 * (n : ℝ)) := by
  have himg : (fun v : ℝ ↦ z⁻¹ * v) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u; simp only [mem_image, mem_Ioi]; constructor
    · rintro ⟨v, hv, rfl⟩; positivity
    · intro hu; refine ⟨z * u, mul_pos hz hu, inv_mul_cancel_left₀ hz.ne' u⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun v _ ↦ ((hasDerivAt_id' v).const_mul z⁻¹).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ (inv_ne_zero hz.ne') h)]
  have hcongr : (∫ v in Ioi (0 : ℝ), |z⁻¹ * 1| •
      ((z⁻¹ * v) ^ (alpha - 2 - 2 * (n : ℝ)) * expNegRemainder (2 * n) (z * (z⁻¹ * v)))) =
      z ^ (2 * (n : ℝ) + 1 - alpha) *
        ∫ v in Ioi (0 : ℝ), v ^ (alpha - 2 - 2 * (n : ℝ)) * expNegRemainder (2 * n) v := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
    rw [mul_one, abs_of_pos (inv_pos.mpr hz), smul_eq_mul,
      Real.mul_rpow (inv_nonneg.mpr hz.le) hv.le, mul_inv_cancel_left₀ hz.ne',
      Real.inv_rpow hz.le, ← Real.rpow_neg hz.le]
    have hzpow : z⁻¹ * z ^ (-(alpha - 2 - 2 * (n : ℝ))) = z ^ (2 * (n : ℝ) + 1 - alpha) := by
      calc z⁻¹ * z ^ (-(alpha - 2 - 2 * (n : ℝ)))
          = z ^ (-1 : ℝ) * z ^ (-(alpha - 2 - 2 * (n : ℝ))) := by rw [Real.rpow_neg_one]
        _ = z ^ (-1 + -(alpha - 2 - 2 * (n : ℝ))) := (Real.rpow_add hz _ _).symm
        _ = z ^ (2 * (n : ℝ) + 1 - alpha) := by ring_nf
    calc z⁻¹ * (z ^ (-(alpha - 2 - 2 * (n : ℝ))) * v ^ (alpha - 2 - 2 * (n : ℝ)) *
            expNegRemainder (2 * n) v)
        = (z⁻¹ * z ^ (-(alpha - 2 - 2 * (n : ℝ)))) *
            (v ^ (alpha - 2 - 2 * (n : ℝ)) * expNegRemainder (2 * n) v) := by ring
      _ = z ^ (2 * (n : ℝ) + 1 - alpha) *
            (v ^ (alpha - 2 - 2 * (n : ℝ)) * expNegRemainder (2 * n) v) := by rw [hzpow]
  rw [hcongr]
  have hgamma := integral_rpow_mul_expNegRemainder (2 * n) halpha0 halpha1
  have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  rw [hcast] at hgamma
  rw [hgamma]

private lemma summable_exp_shift (z : ℝ) (N : ℕ) :
    Summable fun r : ℕ ↦ z ^ (N + r) / (N + r).factorial := by
  have hs := ((hasSum_nat_add_iff' N).mpr (real_hasSum_exp z)).summable
  simpa [add_comm] using hs

private lemma integral_Ioc_zero_one_rpow_mul_expNegRemainder_mul {alpha z : ℝ}
    (halpha0 : 0 < alpha) (hz : 0 < z) (n : ℕ) :
    (∫ u in Ioc (0 : ℝ) 1,
      u ^ (alpha - 2 - 2 * (n : ℝ)) * expNegRemainder (2 * n) (z * u)) =
      -∑' r : ℕ,
        ((-z) ^ (2 * n + 1 + r) / (2 * n + 1 + r).factorial) /
          (2 * (n : ℝ) + 1 - alpha - ((2 * n + 1 + r : ℕ) : ℝ)) := by
  let T : ℕ → ℝ → ℝ := fun r u ↦
    ((-z) ^ (2 * n + 1 + r) / (2 * n + 1 + r).factorial) * u ^ (alpha + (r : ℝ) - 1)
  have hT_int : ∀ r : ℕ, IntegrableOn (T r) (Ioc (0 : ℝ) 1) := fun r ↦ by
    dsimp only [T]
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (intervalIntegral.intervalIntegrable_rpow'
      (by linarith [show (0 : ℝ) ≤ (r : ℝ) from Nat.cast_nonneg r])).const_mul _
  have hT_norm : ∀ r : ℕ,
      (∫ u in Ioc (0 : ℝ) 1, ‖T r u‖) ≤
        (z ^ (2 * n + 1 + r) / (2 * n + 1 + r).factorial) / alpha := by
    intro r
    have hle : (∫ u in Ioc (0 : ℝ) 1, ‖T r u‖) ≤
        ∫ u in Ioc (0 : ℝ) 1,
          (z ^ (2 * n + 1 + r) / (2 * n + 1 + r).factorial) * u ^ (alpha - 1) := by
      refine setIntegral_mono_on (hT_int r).norm
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _))
        measurableSet_Ioc ?_
      intro u hu
      dsimp only [T]
      rw [norm_mul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_pos hz,
        abs_of_pos (by positivity : (0 : ℝ) < (2 * n + 1 + r).factorial),
        Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu.1 _)]
      have hrpow_le : u ^ (alpha + (r : ℝ) - 1) ≤ u ^ (alpha - 1) := by
        rw [Real.rpow_def_of_pos hu.1, Real.rpow_def_of_pos hu.1]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log u ≤ 0 := Real.log_nonpos hu.1.le hu.2
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        nlinarith
      exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    refine hle.trans_eq ?_
    have hsub : alpha - 1 + 1 = alpha := by ring
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith)), hsub, Real.zero_rpow halpha0.ne', Real.one_rpow]
    ring
  have hT_sum : Summable fun r : ℕ ↦ ∫ u in Ioc (0 : ℝ) 1, ‖T r u‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hT_norm ?_
    exact (summable_exp_shift z (2 * n + 1)).div_const alpha
  have hswap := integral_tsum_of_summable_integral_norm hT_int hT_sum
  have hcongr : (∫ u in Ioc (0 : ℝ) 1,
      u ^ (alpha - 2 - 2 * (n : ℝ)) * expNegRemainder (2 * n) (z * u)) =
      ∫ u in Ioc (0 : ℝ) 1, ∑' r : ℕ, T r u := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hs := (hasSum_expNegRemainder_series (2 * n) (z * u)).mul_left
      (u ^ (alpha - 2 - 2 * (n : ℝ)))
    rw [← hs.tsum_eq]
    refine tsum_congr fun r ↦ ?_
    dsimp only [T]
    rw [show -(z * u) = -z * u by ring, mul_pow, ← Real.rpow_natCast u (2 * n + 1 + r)]
    calc u ^ (alpha - 2 - 2 * (n : ℝ)) *
            ((-z) ^ (2 * n + 1 + r) * u ^ ((2 * n + 1 + r : ℕ) : ℝ) / (2 * n + 1 + r).factorial)
        = ((-z) ^ (2 * n + 1 + r) / (2 * n + 1 + r).factorial) *
            (u ^ (alpha - 2 - 2 * (n : ℝ)) * u ^ ((2 * n + 1 + r : ℕ) : ℝ)) := by ring
      _ = ((-z) ^ (2 * n + 1 + r) / (2 * n + 1 + r).factorial) * u ^ (alpha + (r : ℝ) - 1) := by
          rw [← Real.rpow_add hu.1]; push_cast; ring_nf
  rw [hcongr, ← hswap, ← tsum_neg]
  refine tsum_congr fun r ↦ ?_
  dsimp only [T]
  have hpos_r : (-1 : ℝ) < alpha + (r : ℝ) - 1 := by
    linarith [show (0 : ℝ) ≤ (r : ℝ) from Nat.cast_nonneg r]
  have hden1 : alpha + (r : ℝ) - 1 + 1 = alpha + (r : ℝ) := by ring
  have hden2 : 2 * (n : ℝ) + 1 - alpha - ((2 * n + 1 + r : ℕ) : ℝ) = -(alpha + (r : ℝ)) := by
    push_cast; ring
  have ha_ne : alpha + (r : ℝ) ≠ 0 := by positivity
  rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl hpos_r), hden1, hden2, Real.zero_rpow ha_ne, Real.one_rpow]
  field_simp [ha_ne]
  ring

private lemma summable_unitExp_shift {alpha z : ℝ} (halpha0 : 0 < alpha) (hz : 0 < z) (N : ℕ) :
    Summable fun r : ℕ ↦
      ((-z) ^ (N + r) / (N + r).factorial) /
        ((N : ℝ) - alpha - ((N + r : ℕ) : ℝ)) := by
  rw [← summable_nat_add_iff 1]
  have hbase : Summable fun m : ℕ ↦ z ^ (N + (m + 1)) / (N + (m + 1)).factorial :=
    (summable_exp_shift z N).comp_injective fun a b (h : a + 1 = b + 1) ↦ Nat.succ.inj h
  refine Summable.of_norm_bounded hbase fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_div, abs_pow, abs_neg, abs_of_pos hz,
    abs_of_pos (by positivity : (0 : ℝ) < (N + (m + 1)).factorial)]
  have hden_ge : (1 : ℝ) ≤ |(N : ℝ) - alpha - ((N + (m + 1) : ℕ) : ℝ)| := by
    have heq : (N : ℝ) - alpha - ((N + (m + 1) : ℕ) : ℝ) =
        -(alpha + ((m + 1 : ℕ) : ℝ)) := by push_cast; ring
    rw [heq, abs_neg, abs_of_pos (by positivity)]
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    linarith
  have hnum_nn : 0 ≤ z ^ (N + (m + 1)) / ((N + (m + 1)).factorial : ℝ) := by positivity
  exact div_le_self hnum_nn hden_ge

private lemma sum_add_tsum_unitExp {alpha z : ℝ} (halpha0 : 0 < alpha) (hz : 0 < z) (n : ℕ) :
    (∑ m ∈ Finset.range (2 * n + 1),
        ((-z) ^ m / m.factorial) / (2 * (n : ℝ) + 1 - alpha - (m : ℝ))) +
      ∑' r : ℕ,
        ((-z) ^ (2 * n + 1 + r) / (2 * n + 1 + r).factorial) /
          (2 * (n : ℝ) + 1 - alpha - ((2 * n + 1 + r : ℕ) : ℝ)) =
      ∑' m : ℕ, ((-z) ^ m / m.factorial) / (2 * (n : ℝ) + 1 - alpha - (m : ℝ)) := by
  have hsum_all : Summable fun m : ℕ ↦
      ((-z) ^ m / m.factorial) / (2 * (n : ℝ) + 1 - alpha - (m : ℝ)) := by
    rw [← summable_nat_add_iff (2 * n + 1)]
    refine (summable_unitExp_shift halpha0 hz (2 * n + 1)).congr fun r ↦ ?_
    rw [Nat.add_comm r (2 * n + 1)]
    congr 1
    push_cast
    ring
  have heq := hsum_all.sum_add_tsum_nat_add (2 * n + 1)
  have hshift :
      (∑' r : ℕ,
        ((-z) ^ (r + (2 * n + 1)) / (r + (2 * n + 1)).factorial) /
          (2 * (n : ℝ) + 1 - alpha - ((r + (2 * n + 1) : ℕ) : ℝ))) =
      ∑' r : ℕ,
        ((-z) ^ (2 * n + 1 + r) / (2 * n + 1 + r).factorial) /
          (2 * (n : ℝ) + 1 - alpha - ((2 * n + 1 + r : ℕ) : ℝ)) := by
    refine tsum_congr fun r ↦ ?_
    rw [Nat.add_comm r (2 * n + 1)]
  rw [hshift] at heq
  exact heq

lemma integral_Ioi_one_rpow_mul_exp_neg_of_unit {alpha z : ℝ}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) (hz : 0 < z) (n : ℕ) :
    (∫ u in Ioi (1 : ℝ), u ^ (alpha - 2 - 2 * (n : ℝ)) * Real.exp (-z * u)) =
      z ^ (2 * (n : ℝ) + 1 - alpha) * Real.Gamma (alpha - 1 - 2 * (n : ℝ)) +
        ∑' m : ℕ, ((-z) ^ m / m.factorial) / (2 * (n : ℝ) + 1 - alpha - (m : ℝ)) := by
  have hsplit : EqOn
      (fun u : ℝ ↦ u ^ (alpha - 2 - 2 * (n : ℝ)) * Real.exp (-z * u))
      (fun u : ℝ ↦ (∑ m ∈ Finset.range (2 * n + 1), unitExpPolyTerm alpha z n m u) +
        u ^ (alpha - 2 - 2 * (n : ℝ)) * expNegRemainder (2 * n) (z * u)) (Ioi (1 : ℝ)) := by
    intro u (hu : 1 < u)
    have hu_pos : 0 < u := zero_lt_one.trans hu
    dsimp only [expNegRemainder, unitExpPolyTerm]
    have hsum : (∑ m ∈ Finset.range (2 * n + 1),
        ((-z) ^ m / m.factorial) * u ^ (alpha + (m : ℝ) - 2 - 2 * (n : ℝ))) =
        ∑ m ∈ Finset.range (2 * n + 1),
          u ^ (alpha - 2 - 2 * (n : ℝ)) * ((-(z * u)) ^ m / m.factorial) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [show -(z * u) = -z * u by ring, mul_pow, ← Real.rpow_natCast u m]
      calc ((-z) ^ m / m.factorial) * u ^ (alpha + (m : ℝ) - 2 - 2 * (n : ℝ))
          = ((-z) ^ m / m.factorial) * (u ^ (alpha - 2 - 2 * (n : ℝ)) * u ^ (m : ℝ)) := by
              rw [← Real.rpow_add hu_pos]; congr 2; ring
        _ = u ^ (alpha - 2 - 2 * (n : ℝ)) * ((-z) ^ m * u ^ (m : ℝ) / m.factorial) := by ring
    rw [mul_sub, Finset.mul_sum, hsum, neg_mul]
    abel
  have hterm_int : ∀ m ∈ Finset.range (2 * n + 1),
      IntegrableOn (unitExpPolyTerm alpha z n m) (Ioi 1) := by
    intro m hm
    have hm_le : (m : ℝ) ≤ 2 * (n : ℝ) := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); exact_mod_cast this
    exact (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
  have hrem_Ioi0 := integrableOn_Ioi_rpow_mul_expNegRemainder_mul halpha0 halpha1 hz n
  have hrem_Ioi1 : IntegrableOn
      (fun u : ℝ ↦ u ^ (alpha - 2 - 2 * (n : ℝ)) * expNegRemainder (2 * n) (z * u))
      (Ioi 1) := hrem_Ioi0.mono_set (Ioi_subset_Ioi zero_le_one)
  have hsum_int : IntegrableOn
      (fun u : ℝ ↦ ∑ m ∈ Finset.range (2 * n + 1), unitExpPolyTerm alpha z n m u) (Ioi 1) :=
    integrableOn_finset_sum_Ioi (Finset.range (2 * n + 1)) hterm_int
  have hsum_eq : (∫ u in Ioi (1 : ℝ),
      ∑ m ∈ Finset.range (2 * n + 1), unitExpPolyTerm alpha z n m u) =
      ∑ m ∈ Finset.range (2 * n + 1), ∫ u in Ioi (1 : ℝ), unitExpPolyTerm alpha z n m u :=
    integral_finset_sum_Ioi (Finset.range (2 * n + 1)) hterm_int
  have hfin_eval : (∑ m ∈ Finset.range (2 * n + 1),
      ∫ u in Ioi (1 : ℝ), unitExpPolyTerm alpha z n m u) =
      ∑ m ∈ Finset.range (2 * n + 1),
        ((-z) ^ m / m.factorial) / (2 * (n : ℝ) + 1 - alpha - (m : ℝ)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    dsimp only [unitExpPolyTerm]
    have hm_le : (m : ℝ) ≤ 2 * (n : ℝ) := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); exact_mod_cast this
    have hden : alpha + (m : ℝ) - 2 - 2 * (n : ℝ) + 1 =
        -(2 * (n : ℝ) + 1 - alpha - (m : ℝ)) := by ring
    have hne : 2 * (n : ℝ) + 1 - alpha - (m : ℝ) ≠ 0 := by linarith
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow, hden]
    field_simp [hne]
  have hrem_split : (∫ u in Ioi (1 : ℝ),
      u ^ (alpha - 2 - 2 * (n : ℝ)) * expNegRemainder (2 * n) (z * u)) =
      (∫ u in Ioi (0 : ℝ), u ^ (alpha - 2 - 2 * (n : ℝ)) * expNegRemainder (2 * n) (z * u)) -
        (∫ u in Ioc (0 : ℝ) 1,
          u ^ (alpha - 2 - 2 * (n : ℝ)) * expNegRemainder (2 * n) (z * u)) := by
    have h01 : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hadd := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hrem_Ioi0.mono_set Ioc_subset_Ioi_self) hrem_Ioi1
    rw [← h01] at hadd; linarith
  calc (∫ u in Ioi (1 : ℝ), u ^ (alpha - 2 - 2 * (n : ℝ)) * Real.exp (-z * u))
      = ∫ u in Ioi (1 : ℝ),
          ((∑ m ∈ Finset.range (2 * n + 1), unitExpPolyTerm alpha z n m u) +
            u ^ (alpha - 2 - 2 * (n : ℝ)) * expNegRemainder (2 * n) (z * u)) :=
        setIntegral_congr_fun measurableSet_Ioi hsplit
    _ = (∑ m ∈ Finset.range (2 * n + 1), ∫ u in Ioi (1 : ℝ), unitExpPolyTerm alpha z n m u) +
          ∫ u in Ioi (1 : ℝ), u ^ (alpha - 2 - 2 * (n : ℝ)) * expNegRemainder (2 * n) (z * u) := by
        rw [integral_add hsum_int hrem_Ioi1, hsum_eq]
    _ = z ^ (2 * (n : ℝ) + 1 - alpha) * Real.Gamma (alpha - 1 - 2 * (n : ℝ)) +
          ∑' m : ℕ, ((-z) ^ m / m.factorial) / (2 * (n : ℝ) + 1 - alpha - (m : ℝ)) := by
        rw [hfin_eval, hrem_split,
          integral_Ioi_zero_rpow_mul_expNegRemainder_mul halpha0 halpha1 hz n,
          integral_Ioc_zero_one_rpow_mul_expNegRemainder_mul halpha0 hz n]
        linarith [sum_add_tsum_unitExp halpha0 hz n]

end Papers.arxiv_2511_08116
