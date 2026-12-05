module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Offer Kopelevitch, "The Ginibre Ensemble
   Conditioned on an Overcrowding Event", arXiv:2511.12654, https://arxiv.org/abs/2511.12654.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12654.BulkRegionsKernel
public import Papers.arxiv_2511_12654.SetDistribution

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Diagonal Interior Kernel Bound and Off-Diagonal Counterexample

This module formalizes the Section 4 diagonal interior kernel bound and off-diagonal phase
counterexample for Offer Kopelevitch, *The Ginibre Ensemble Conditioned on an Overcrowding Event*
(`arXiv:2511.12654`):

1. `inner_kernel_diag_diff_le`: the true `O(log N)` diagonal (`z = w`) interior kernel
   perturbation bound via `g_maximum` and single-step Poisson telescoping at `k = 0`.
   `Ω(√N)` witness at `(r, -r)` (`r = √(1 - c) < R`) refuting the off-diagonal `O(log N)` step
   in `GinibreOvercrowdingRMTA2.tex` (lines 601–602 and 719).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open MeasureTheory Set
open scoped BigOperators ENNReal Pointwise Real Topology

namespace Papers.arxiv_2511_12654

public section

private lemma ceil_add_le_nat_diag {x : ℝ} {k N : ℕ} (h : Nat.ceil x + k ≤ N) : x ≤ (N : ℝ) :=
  (Nat.le_ceil x).trans (Nat.cast_le.mpr (by omega))

private lemma one_le_log_of_ge3_diag {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log (N : ℝ) := by
  have h3 : Real.exp 1 ≤ (N : ℝ) := by
    have := Real.exp_one_lt_d9
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h3

private lemma typicalPartitionVec_eq_zero_of_gt_loc {N m : ℕ} {M : ℝ} (v : PartitionVec N m)
    (hv : (∑ k : Fin m, v.1 k : ℝ) ≤ M * Real.log (N : ℝ))
    {j : Fin m} (hj : Nat.floor (M * Real.log (N : ℝ)) < j.1) :
    v.1 j = 0 := by
  by_contra hne
  have hvj : 1 ≤ v.1 j := Nat.one_le_iff_ne_zero.mpr hne
  set B : ℕ := Nat.floor (M * Real.log (N : ℝ))
  have hB : B + 1 ≤ m := by have := j.2; omega
  set sB : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i.1 < B + 1)
  have hsB_card : sB.card = B + 1 := by
    have him : Finset.univ.image (fun k : Fin (B + 1) ↦ (⟨k.1, by omega⟩ : Fin m)) = sB := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, sB]
      exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.2, fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩⟩
    rw [← him, Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (Fin.mk.inj h)),
      Finset.card_fin]
  have hsum_ge : B + 1 ≤ ∑ k : Fin m, v.1 k := by
    calc B + 1 = ∑ _i ∈ sB, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hsB_card]
      _ ≤ ∑ i ∈ sB, v.1 i := Finset.sum_le_sum fun i hi ↦
          hvj.trans (v.2.1 (Fin.le_def.mpr (by have := (Finset.mem_filter.mp hi).2; omega)))
      _ ≤ ∑ k : Fin m, v.1 k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
  have hsum_ge' : ((B + 1 : ℕ) : ℝ) ≤ ∑ k : Fin m, (v.1 k : ℝ) := by exact_mod_cast hsum_ge
  have hlt : M * Real.log (N : ℝ) < ((B + 1 : ℕ) : ℝ) := by
    dsimp [B]; push_cast; exact Nat.lt_floor_add_one _
  linarith [hsum_ge'.trans hv]

private lemma quad_le_sub_one_sub_log {t : ℝ} (ht0 : 0 < t) (ht2 : t ≤ 2) :
    (t - 1) ^ 2 / 4 ≤ t - 1 - Real.log t := by
  let f : ℝ → ℝ := fun s ↦ s - 1 - Real.log s - (s - 1) ^ 2 / 4
  have hf_deriv : ∀ s : ℝ, 0 < s → HasDerivAt f ((s - 1) * (2 - s) / (2 * s)) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x - 1 - Real.log x) (1 - s⁻¹) s :=
      ((hasDerivAt_id' s).sub_const 1).sub (Real.hasDerivAt_log hs.ne')
    have h2 : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2 / 4) ((s - 1) / 2) s := by
      have hp := ((hasDerivAt_id' s).sub_const 1).pow 2
      convert hp.div_const 4 using 1; norm_num; ring
    refine (h1.sub h2).congr_deriv ?_
    field_simp [hs.ne']
  rcases le_or_gt t 1 with ht1 | ht1
  · have hanti : AntitoneOn f (Ioc (0 : ℝ) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
      · exact ContinuousOn.sub ((continuousOn_id.sub continuousOn_const).sub
          (Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt hx.1)) (by fun_prop)
      · intro s hs
        rw [interior_Ioc] at hs
        exact (hf_deriv s hs.1).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Ioc] at hs
        rw [(hf_deriv s hs.1).deriv]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) (by linarith [hs.2]))
          (by linarith [hs.1])
    have h0 : f 1 ≤ f t := hanti ⟨ht0, ht1⟩ ⟨zero_lt_one, le_rfl⟩ ht1
    dsimp [f] at h0
    simp only [sub_self, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div] at h0
    linarith
  · have hmono : MonotoneOn f (Icc (1 : ℝ) 2) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 1 2) ?_ ?_ ?_
      · exact ContinuousOn.sub ((continuousOn_id.sub continuousOn_const).sub
          (Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt (zero_lt_one.trans_le hx.1)))
          (by fun_prop)
      · intro s hs
        rw [interior_Icc] at hs
        exact (hf_deriv s (zero_lt_one.trans hs.1)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hf_deriv s (zero_lt_one.trans hs.1)).deriv]
        exact div_nonneg
          (mul_nonneg (by linarith [hs.1]) (by linarith [hs.2])) (by linarith [hs.1])
    have h0 : f 1 ≤ f t := hmono ⟨le_rfl, by norm_num⟩ ⟨ht1.le, ht2⟩ ht1.le
    dsimp [f] at h0
    simp only [sub_self, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div] at h0
    linarith

private lemma stirling_inv_factorial_le (r : ℕ) (hr : 1 ≤ r) :
    (r : ℝ) ^ r * Real.exp (-(r : ℝ)) / (r.factorial : ℝ) ≤
      1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hgam := Real.sqrt_two_pi_mul_rpow_lt_Gamma hr_pos
  have hfac : (r.factorial : ℝ) = (r : ℝ) * Real.Gamma (r : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hr_pos.ne']
  have hrpow : (r : ℝ) ^ ((r : ℝ) - 1 / 2) * (r : ℝ) = (r : ℝ) ^ r * Real.sqrt (r : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (r : ℝ) r, ← Real.rpow_add hr_pos]
    conv_lhs => arg 2; rw [← Real.rpow_one (r : ℝ)]
    rw [← Real.rpow_add hr_pos]; congr 1; ring
  have hstirl : Real.sqrt (2 * Real.pi) * Real.sqrt (r : ℝ) *
      ((r : ℝ) ^ r * Real.exp (-(r : ℝ))) ≤ (r.factorial : ℝ) := by
    rw [hfac]
    calc Real.sqrt (2 * Real.pi) * Real.sqrt (r : ℝ) * ((r : ℝ) ^ r * Real.exp (-(r : ℝ)))
        = Real.sqrt (2 * Real.pi) * ((r : ℝ) ^ r * Real.sqrt (r : ℝ)) *
            Real.exp (-(r : ℝ)) := by ring
      _ = (r : ℝ) * (Real.sqrt (2 * Real.pi) * (r : ℝ) ^ ((r : ℝ) - 1 / 2) *
            Real.exp (-(r : ℝ))) := by rw [← hrpow]; ring
      _ ≤ (r : ℝ) * Real.Gamma (r : ℝ) := by gcongr
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  rw [div_le_div_iff₀ hfac_pos (by positivity), one_mul]
  linarith

private lemma one_step_poisson_diff_le (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |x ^ (r + 1) / ((r + 1).factorial : ℝ) - x ^ r / (r.factorial : ℝ)| * Real.exp (-x) ≤
      8 / ((r : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp only [pow_one, pow_zero, Nat.factorial_zero, Nat.factorial_one, Nat.cast_zero,
      Nat.cast_one, zero_add, div_one]
    have h1 : |x - 1| ≤ Real.exp x :=
      (abs_le.mpr ⟨by linarith, by linarith⟩).trans (Real.add_one_le_exp x)
    calc |x - 1| * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ 8 := by norm_num
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [zero_pow (by omega), zero_pow (by omega)]
    simp only [zero_div, sub_self, abs_zero, zero_mul]
    positivity
  have hr_pos' : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hfac_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hrew :
      |x ^ (r + 1) / ((r + 1).factorial : ℝ) - x ^ r / (r.factorial : ℝ)| * Real.exp (-x) =
      (x ^ r / (r.factorial : ℝ) * Real.exp (-x) * |x - ((r : ℝ) + 1)|) / ((r : ℝ) + 1) := by
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, show ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 by
      push_cast; ring]
    rw [show x ^ r * x / (((r : ℝ) + 1) * (r.factorial : ℝ)) - x ^ r / (r.factorial : ℝ) =
        (x ^ r / (r.factorial : ℝ) * (x - ((r : ℝ) + 1))) / ((r : ℝ) + 1) by
      field_simp [hfac_ne, hr1_pos.ne']]
    rw [abs_div, abs_of_pos hr1_pos, abs_mul,
      abs_of_nonneg (div_nonneg (pow_nonneg hx_pos.le r) (Nat.cast_nonneg _))]
    ring
  have hterm1 : x ^ r / (r.factorial : ℝ) * Real.exp (-x) ≤ 1 := by
    calc x ^ r / (r.factorial : ℝ) * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp x hx r) (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have htri : |x - ((r : ℝ) + 1)| ≤ |x - (r : ℝ)| + 1 := by
    rw [show x - ((r : ℝ) + 1) = (x - (r : ℝ)) + (-1) by ring]
    exact (abs_add_le _ _).trans_eq (by simp)
  set t : ℝ := x / (r : ℝ)
  have ht_pos : 0 < t := div_pos hx_pos hr_pos'
  have hx_eq : x = (r : ℝ) * t := by dsimp [t]; field_simp [hr_pos'.ne']
  have hpow_exp : x ^ r * Real.exp (-x) =
      ((r : ℝ) ^ r * Real.exp (-(r : ℝ))) * Real.exp (-(r : ℝ) * (t - 1 - Real.log t)) := by
    have hxt : x ^ r = (r : ℝ) ^ r * Real.exp ((r : ℝ) * Real.log t) := by
      rw [hx_eq, mul_pow, ← Real.rpow_natCast t r, Real.rpow_def_of_pos ht_pos,
        mul_comm (Real.log t)]
    rw [hxt, hx_eq, show -((r : ℝ) * t) = -(r : ℝ) + -(r : ℝ) * (t - 1) by ring, Real.exp_add]
    calc ((r : ℝ) ^ r * Real.exp ((r : ℝ) * Real.log t)) *
          (Real.exp (-(r : ℝ)) * Real.exp (-(r : ℝ) * (t - 1)))
        = ((r : ℝ) ^ r * Real.exp (-(r : ℝ))) *
            (Real.exp ((r : ℝ) * Real.log t) * Real.exp (-(r : ℝ) * (t - 1))) := by ring
      _ = ((r : ℝ) ^ r * Real.exp (-(r : ℝ))) * Real.exp (-(r : ℝ) * (t - 1 - Real.log t)) := by
          rw [← Real.exp_add]; congr 2; ring
  have hdiff_abs : |x - (r : ℝ)| = (r : ℝ) * |t - 1| := by
    rw [hx_eq, show (r : ℝ) * t - (r : ℝ) = (r : ℝ) * (t - 1) by ring, abs_mul,
      abs_of_pos hr_pos']
  have h2pi : 1 ≤ Real.sqrt (2 * Real.pi) := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  have hsqrt_div : (r : ℝ) / Real.sqrt (r : ℝ) = Real.sqrt (r : ℝ) := by
    rw [div_eq_iff (Real.sqrt_pos.mpr hr_pos').ne', Real.mul_self_sqrt hr_pos'.le]
  have hprod_le : x ^ r / (r.factorial : ℝ) * Real.exp (-x) * |x - (r : ℝ)| ≤
      (1 / Real.sqrt (2 * Real.pi)) *
        (Real.sqrt (r : ℝ) * |t - 1| * Real.exp (-(r : ℝ) * (t - 1 - Real.log t))) := by
    calc x ^ r / (r.factorial : ℝ) * Real.exp (-x) * |x - (r : ℝ)|
        = ((r : ℝ) ^ r * Real.exp (-(r : ℝ)) / (r.factorial : ℝ)) *
            ((r : ℝ) * |t - 1| * Real.exp (-(r : ℝ) * (t - 1 - Real.log t))) := by
          rw [div_mul_eq_mul_div, hpow_exp, hdiff_abs]; ring
      _ ≤ (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (r : ℝ))) *
            ((r : ℝ) * |t - 1| * Real.exp (-(r : ℝ) * (t - 1 - Real.log t))) :=
          mul_le_mul_of_nonneg_right (stirling_inv_factorial_le r hr_pos) (by positivity)
      _ = (1 / Real.sqrt (2 * Real.pi)) *
            ((r : ℝ) / Real.sqrt (r : ℝ) * |t - 1| *
              Real.exp (-(r : ℝ) * (t - 1 - Real.log t))) := by ring
      _ = _ := by rw [hsqrt_div]
  have hcore_le :
      Real.sqrt (r : ℝ) * |t - 1| * Real.exp (-(r : ℝ) * (t - 1 - Real.log t)) ≤ 4 := by
    rcases le_or_gt t 2 with ht2 | ht2
    · set y : ℝ := Real.sqrt (r : ℝ) * |t - 1|
      have hy_nn : 0 ≤ y := by positivity
      have hy_exp : y ^ 2 / 4 ≤ (r : ℝ) * (t - 1 - Real.log t) := by
        have hsq : y ^ 2 / 4 = (r : ℝ) * ((t - 1) ^ 2 / 4) := by
          dsimp [y]; rw [mul_pow, Real.sq_sqrt hr_pos'.le, sq_abs]; ring
        rw [hsq]
        exact mul_le_mul_of_nonneg_left (quad_le_sub_one_sub_log ht_pos ht2) hr_pos'.le
      have hy_le : y ≤ Real.exp (y ^ 2 / 4) := by
        have hsq0 : 0 ≤ (y - 2) ^ 2 := sq_nonneg _
        linarith [Real.add_one_le_exp (y ^ 2 / 4)]
      calc y * Real.exp (-(r : ℝ) * (t - 1 - Real.log t))
          ≤ Real.exp (y ^ 2 / 4) * Real.exp (-(y ^ 2 / 4)) :=
            mul_le_mul hy_le (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _)
              (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ 4 := by norm_num
    · have hlog2 : Real.log 2 ≤ 3 / 4 := le_trans Real.log_two_lt_d9.le (by norm_num)
      have hlog_div : Real.log (t / 2) ≤ t / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
      have hlog_t : Real.log t = Real.log 2 + Real.log (t / 2) := by
        rw [← Real.log_mul two_ne_zero (by linarith : t / 2 ≠ 0), mul_div_cancel₀ t two_ne_zero]
      have hψ : (t - 1) / 4 ≤ t - 1 - Real.log t := by linarith
      set u : ℝ := (r : ℝ) * (t - 1)
      have hu_nn : 0 ≤ u := mul_nonneg hr_pos'.le (by linarith)
      have hr_sqrt_le : Real.sqrt (r : ℝ) ≤ (r : ℝ) := by
        have h1r : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr_pos
        exact Real.sqrt_le_iff.mpr ⟨hr_pos'.le, by nlinarith⟩
      have hy_le_u : Real.sqrt (r : ℝ) * |t - 1| ≤ u := by
        rw [abs_of_pos (by linarith : 0 < t - 1)]
        exact mul_le_mul_of_nonneg_right hr_sqrt_le (by linarith)
      have hu_exp : u / 4 ≤ Real.exp (u / 4) := by linarith [Real.add_one_le_exp (u / 4)]
      calc Real.sqrt (r : ℝ) * |t - 1| * Real.exp (-(r : ℝ) * (t - 1 - Real.log t))
          ≤ u * Real.exp (-u / 4) := by
            refine mul_le_mul hy_le_u (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hu_nn
            have hmul := mul_le_mul_of_nonneg_left hψ hr_pos'.le
            dsimp [u]; linarith
        _ = 4 * (u / 4 * Real.exp (-u / 4)) := by ring
        _ ≤ 4 * (Real.exp (u / 4) * Real.exp (-u / 4)) := by gcongr
        _ = 4 := by
            rw [← Real.exp_add, show u / 4 + -u / 4 = 0 by ring, Real.exp_zero, mul_one]
  have hmain : x ^ r / (r.factorial : ℝ) * Real.exp (-x) * |x - (r : ℝ)| ≤ 7 := by
    calc x ^ r / (r.factorial : ℝ) * Real.exp (-x) * |x - (r : ℝ)|
        ≤ (1 / Real.sqrt (2 * Real.pi)) * 4 :=
          hprod_le.trans (mul_le_mul_of_nonneg_left hcore_le (by positivity))
      _ ≤ 1 * 4 := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr h2pi) zero_le_four
      _ ≤ 7 := by norm_num
  have hnum : x ^ r / (r.factorial : ℝ) * Real.exp (-x) * |x - ((r : ℝ) + 1)| ≤ 8 := by
    calc x ^ r / (r.factorial : ℝ) * Real.exp (-x) * |x - ((r : ℝ) + 1)|
        ≤ x ^ r / (r.factorial : ℝ) * Real.exp (-x) * (|x - (r : ℝ)| + 1) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = x ^ r / (r.factorial : ℝ) * Real.exp (-x) * |x - (r : ℝ)| +
            x ^ r / (r.factorial : ℝ) * Real.exp (-x) := by ring
      _ ≤ 7 + 1 := add_le_add hmain hterm1
      _ = 8 := by norm_num
  rw [hrew]
  exact div_le_div_of_nonneg_right hnum hr1_pos.le

private lemma innerSubsetKernel_sub_eq_sum {N m : ℕ} (hm : m ≤ N) (R : ℝ)
    (v : PartitionVec N m) {z w : ℂ} (hz : ‖z‖ < R) (hw : ‖w‖ < R) :
    ginibreInnerSubsetKernel N R ((subsetToPartitionVec hm).symm v).1 z w -
      ginibreInnerSubsetKernel N R (groundSubset hm).1 z w =
      ∑ i : Fin m,
        (ginibreInnerMode N (N - m + i.1) R z *
            starRingEnd ℂ (ginibreInnerMode N (N - m + i.1) R w) -
          ginibreInnerMode N (N - m + i.1 - v.1 i) R z *
            starRingEnd ℂ (ginibreInnerMode N (N - m + i.1 - v.1 i) R w)) := by
  let T : ℕ → ℂ := fun j ↦ ginibreInnerMode N j R z * starRingEnd ℂ (ginibreInnerMode N j R w)
  let S := (subsetToPartitionVec hm).symm v
  let J₀ := groundSubset hm
  have hS_split : (∑ j ∈ Finset.univ \ S.1, T j.1) + ∑ j ∈ S.1, T j.1 = ∑ j : Fin N, T j.1 :=
    Finset.sum_sdiff (Finset.subset_univ S.1)
  have hJ_split : (∑ j ∈ Finset.univ \ J₀.1, T j.1) + ∑ j ∈ J₀.1, T j.1 =
      ∑ j : Fin N, T j.1 :=
    Finset.sum_sdiff (Finset.subset_univ J₀.1)
  have hS_sum : ∑ j ∈ S.1, T j.1 = ∑ i : Fin m, T (N - m + i.1 - v.1 i) := by
    dsimp [S]
    rw [subsetToPartitionVec_symm_apply_val,
      Finset.sum_image (f := fun j : Fin N ↦ T j.1)
        (fun a _ b _ h ↦ (partitionVecEmb hm v).injective h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partitionVecEmb_apply_val]
  have hJ_sum : ∑ j ∈ J₀.1, T j.1 = ∑ i : Fin m, T (N - m + i.1) := by
    dsimp [J₀]
    rw [groundSubset_def, subsetToPartitionVec_symm_apply_val,
      Finset.sum_image (f := fun j : Fin N ↦ T j.1)
        (fun a _ b _ h ↦ (partitionVecEmb hm (groundPartitionVec N m)).injective h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partitionVecEmb_apply_val, groundPartitionVec_apply_val, Nat.sub_zero]
  rw [ginibreInnerSubsetKernel_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hz, hw⟩ h),
    ginibreInnerSubsetKernel_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hz, hw⟩ h)]
  change (∑ j ∈ Finset.univ \ S.1, T j.1) - (∑ j ∈ Finset.univ \ J₀.1, T j.1) = _
  rw [eq_sub_of_add_eq hS_split, eq_sub_of_add_eq hJ_split, sub_sub_sub_cancel_left, hJ_sum,
    hS_sum, ← Finset.sum_sub_distrib]

private lemma log_le_four_sqrt_sqrt {N : ℕ} (hN : 1 ≤ N) :
    Real.log (N : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set r : ℝ := Real.sqrt (Real.sqrt (N : ℝ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hN_pos)
  have hr4 : r ^ 4 = (N : ℝ) := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (N : ℝ)) ^ 2 := by dsimp [r]; rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = (N : ℝ) := Real.sq_sqrt hN_pos.le
  rw [← hr4, Real.log_pow]
  have hlog : Real.log r ≤ r := by linarith [Real.log_le_sub_one_of_pos hr_pos]
  push_cast; linarith

private lemma inner_mode_sq_sub_eq_basis {N : ℕ} (hN : 0 < N) {R : ℝ} (hR : 0 < R)
    (j₁ j₂ : ℕ) (z : ℂ) :
    ‖(ginibreInnerMode N j₁ R z * starRingEnd ℂ (ginibreInnerMode N j₁ R z)) -
        (ginibreInnerMode N j₂ R z * starRingEnd ℂ (ginibreInnerMode N j₂ R z))‖ ≤
      ‖ginibreBasis N j₁ z * starRingEnd ℂ (ginibreBasis N j₁ z) -
          ginibreBasis N j₂ z * starRingEnd ℂ (ginibreBasis N j₂ z)‖ +
        (Real.regularizedUpperGamma ((j₁ : ℝ) + 1) ((N : ℝ) * R ^ 2) /
            (1 - Real.regularizedUpperGamma ((j₁ : ℝ) + 1) ((N : ℝ) * R ^ 2))) *
          ((N : ℝ) / Real.pi) +
        (Real.regularizedUpperGamma ((j₂ : ℝ) + 1) ((N : ℝ) * R ^ 2) /
            (1 - Real.regularizedUpperGamma ((j₂ : ℝ) + 1) ((N : ℝ) * R ^ 2))) *
          ((N : ℝ) / Real.pi) := by
  have herr : ∀ j : ℕ,
      ‖ginibreInnerMode N j R z * starRingEnd ℂ (ginibreInnerMode N j R z) -
          ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j z)‖ ≤
        (Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) /
            (1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))) *
          ((N : ℝ) / Real.pi) := by
    intro j
    have hQ_lt : Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) < 1 :=
      Real.regularizedUpperGamma_lt_one (by positivity) (by positivity)
    have h1Q_pos : 0 < 1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) := by
      linarith
    have hQ_nn : 0 ≤ Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) :=
      Real.regularizedUpperGamma_nonneg _ _
    have heq :
        ginibreInnerMode N j R z * starRingEnd ℂ (ginibreInnerMode N j R z) -
          ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j z) =
        Complex.ofReal (Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) /
            (1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))) *
          (ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j z)) := by
      rw [ginibreInnerMode_eq_smul_ginibreBasis hN j hR, map_mul, Complex.conj_ofReal]
      have hsq :
          Complex.ofReal (Real.sqrt (1 - Real.regularizedUpperGamma ((j : ℝ) + 1)
              ((N : ℝ) * R ^ 2)))⁻¹ *
            Complex.ofReal (Real.sqrt (1 - Real.regularizedUpperGamma ((j : ℝ) + 1)
              ((N : ℝ) * R ^ 2)))⁻¹ =
          Complex.ofReal (1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt h1Q_pos.le]
      have hsub1 :
          (1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ - 1 =
          Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) /
            (1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2)) := by
        field_simp [h1Q_pos.ne']; ring
      calc (Complex.ofReal _ * ginibreBasis N j z) *
            (Complex.ofReal _ * starRingEnd ℂ (ginibreBasis N j z)) -
            ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j z)
          = (Complex.ofReal _ * Complex.ofReal _ - 1) *
              (ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j z)) := by ring
        _ = _ := by rw [hsq, ← Complex.ofReal_one, ← Complex.ofReal_sub, hsub1]
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hQ_nn h1Q_pos.le),
      norm_mul, starRingEnd_apply, norm_star, ← sq]
    have hB : ‖ginibreBasis N j z‖ ^ 2 ≤ (N : ℝ) / Real.pi := by
      have h1 := norm_ginibreBasis_le N j z
      calc ‖ginibreBasis N j z‖ ^ 2 ≤ (Real.sqrt ((N : ℝ) / Real.pi)) ^ 2 := by gcongr
        _ = (N : ℝ) / Real.pi := Real.sq_sqrt (by positivity)
    exact mul_le_mul_of_nonneg_left hB (div_nonneg hQ_nn h1Q_pos.le)
  let A₁ := ginibreInnerMode N j₁ R z * starRingEnd ℂ (ginibreInnerMode N j₁ R z)
  let A₂ := ginibreInnerMode N j₂ R z * starRingEnd ℂ (ginibreInnerMode N j₂ R z)
  let B₁ := ginibreBasis N j₁ z * starRingEnd ℂ (ginibreBasis N j₁ z)
  let B₂ := ginibreBasis N j₂ z * starRingEnd ℂ (ginibreBasis N j₂ z)
  have hdecomp : A₁ - A₂ = (B₁ - B₂) + (A₁ - B₁) + (-(A₂ - B₂)) := by ring
  calc ‖A₁ - A₂‖ = ‖(B₁ - B₂) + (A₁ - B₁) + (-(A₂ - B₂))‖ := by rw [hdecomp]
    _ ≤ ‖B₁ - B₂‖ + ‖A₁ - B₁‖ + ‖-(A₂ - B₂)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = ‖B₁ - B₂‖ + ‖A₁ - B₁‖ + ‖A₂ - B₂‖ := by rw [norm_neg]
    _ ≤ _ := add_le_add (add_le_add le_rfl (herr j₁)) (herr j₂)

private lemma basis_diag_diff_eq_gKernelDiff {N l_k n_k : ℕ} (hn_le : n_k ≤ l_k)
    {z : ℂ} (hz : z ≠ 0) :
    ‖ginibreBasis N l_k z * starRingEnd ℂ (ginibreBasis N l_k z) -
        ginibreBasis N (l_k - n_k) z * starRingEnd ℂ (ginibreBasis N (l_k - n_k) z)‖ =
      ((N : ℝ) / Real.pi) *
        |(N : ℝ) ^ (l_k - n_k) * gKernelDiff N l_k n_k (‖z‖ ^ 2) (‖z‖ ^ 2)| := by
  have hs : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hB : ∀ j : ℕ, ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j z) =
      Complex.ofReal (‖ginibreBasis N j z‖ ^ 2) := fun j ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hB l_k, hB (l_k - n_k), ← Complex.ofReal_sub, Complex.norm_real,
    norm_sq_ginibreBasis, norm_sq_ginibreBasis]
  have hrpow1 : (‖z‖ ^ 2 * ‖z‖ ^ 2) ^ (((l_k : ℝ) - (n_k : ℝ)) / 2) =
      (‖z‖ ^ 2) ^ (l_k - n_k) := by
    rw [← sq, ← Real.rpow_natCast (‖z‖ ^ 2) 2, ← Real.rpow_mul hs.le, Nat.cast_ofNat,
      show 2 * (((l_k : ℝ) - (n_k : ℝ)) / 2) = ((l_k - n_k : ℕ) : ℝ) by
        rw [Nat.cast_sub hn_le]; ring,
      Real.rpow_natCast]
  have hrpow2 : (‖z‖ ^ 2 * ‖z‖ ^ 2) ^ ((n_k : ℝ) / 2) = (‖z‖ ^ 2) ^ n_k := by
    rw [← sq, ← Real.rpow_natCast (‖z‖ ^ 2) 2, ← Real.rpow_mul hs.le, Nat.cast_ofNat,
      show 2 * ((n_k : ℝ) / 2) = (n_k : ℝ) by ring, Real.rpow_natCast]
  have hgam1 : Real.Gamma ((l_k : ℝ) - (n_k : ℝ) + 1) = ((l_k - n_k).factorial : ℝ) := by
    rw [← Nat.cast_sub hn_le, Real.Gamma_nat_eq_factorial]
  have hgam2 : Real.Gamma ((l_k : ℝ) + 1) = (l_k.factorial : ℝ) := Real.Gamma_nat_eq_factorial l_k
  have hg_eq : (N : ℝ) ^ (l_k - n_k) * gKernelDiff N l_k n_k (‖z‖ ^ 2) (‖z‖ ^ 2) =
      (((N : ℝ) * ‖z‖ ^ 2) ^ (l_k - n_k) / ((l_k - n_k).factorial : ℝ) -
        ((N : ℝ) * ‖z‖ ^ 2) ^ l_k / (l_k.factorial : ℝ)) * Real.exp (-(N : ℝ) * ‖z‖ ^ 2) := by
    have hpow : (N : ℝ) ^ (l_k - n_k) * (N : ℝ) ^ n_k = (N : ℝ) ^ l_k := by
      rw [← pow_add, Nat.sub_add_cancel hn_le]
    have hpow_z : (‖z‖ ^ 2) ^ (l_k - n_k) * (‖z‖ ^ 2) ^ n_k = (‖z‖ ^ 2) ^ l_k := by
      rw [← pow_add, Nat.sub_add_cancel hn_le]
    rw [gKernelDiff_apply, hrpow1, hrpow2, hgam1, hgam2,
      show -(N : ℝ) / 2 * (‖z‖ ^ 2 + ‖z‖ ^ 2) = -(N : ℝ) * ‖z‖ ^ 2 by ring,
      mul_pow, mul_pow, ← hpow, ← hpow_z]
    ring
  rw [hg_eq, Real.norm_eq_abs, abs_sub_comm]
  have hdiff_eq :
      (N : ℝ) / Real.pi * (((N : ℝ) * ‖z‖ ^ 2) ^ (l_k - n_k) / ((l_k - n_k).factorial : ℝ) *
        Real.exp (-(N : ℝ) * ‖z‖ ^ 2)) -
      (N : ℝ) / Real.pi * (((N : ℝ) * ‖z‖ ^ 2) ^ l_k / (l_k.factorial : ℝ) *
        Real.exp (-(N : ℝ) * ‖z‖ ^ 2)) =
      ((N : ℝ) / Real.pi) *
        ((((N : ℝ) * ‖z‖ ^ 2) ^ (l_k - n_k) / ((l_k - n_k).factorial : ℝ) -
          ((N : ℝ) * ‖z‖ ^ 2) ^ l_k / (l_k.factorial : ℝ)) * Real.exp (-(N : ℝ) * ‖z‖ ^ 2)) := by
    ring
  rw [hdiff_eq, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg N) Real.pi_nonneg)]

/-- True diagonal interior kernel bound (`GinibreOvercrowdingRMTA2.tex`, Section 4):
for `0 < R < 1`, `1 - R^2 < c < 1`, `M > 0`, and every typical partition `v ∈ ℬ_N`,
`‖K_inner^J(z, z) - K_inner^{J_0}(z, z)‖ ≤ C log N` uniformly for `‖z‖ < R`. -/
theorem inner_kernel_diag_diff_le {R c M : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hc0 : 1 - R ^ 2 < c) (hc1 : c < 1) (hM : 0 < M) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (hm : overcrowdingCount c N ≤ N),
      ∀ v ∈ typicalPartitionSet N (overcrowdingCount c N) M, ∀ z : ℂ, ‖z‖ < R →
        ‖ginibreInnerSubsetKernel N R ((subsetToPartitionVec hm).symm v).1 z z -
          ginibreInnerSubsetKernel N R (groundSubset hm).1 z z‖ ≤ C * Real.log (N : ℝ) := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hc_pos : 0 < c := by nlinarith
  have hmin_pos : 0 < min c (1 - c) := lt_min hc_pos h1c
  obtain ⟨A_q, hA_q, ε_q, hε_q, N_q, hdecay⟩ :=
    regularizedUpperGamma_inner_decay hR0 hR1 hc0 hc1 M hM.le
  obtain ⟨C_g, hC_g, N_g, hg_max⟩ := g_maximum hc_pos hc1 hM
  let d₀ : ℝ := min c (1 - c)
  let N_halfQ : ℕ := Nat.ceil (Real.log (2 * A_q) / ε_q) + 1
  let N_exp : ℕ := Nat.ceil (Real.log (2 / (ε_q / 2) ^ 2) / (ε_q / 2)) + 1
  let N_lin : ℕ := Nat.ceil (4 / d₀) + Nat.ceil ((4 * M / d₀) ^ 2) + 3
  let N_glog : ℕ := Nat.ceil (((4 * C_g * M) ^ 2 / (1 - c)) ^ 2) + 1
  let C₀ : ℝ := 16 * M / (Real.pi * (1 - c))
  let C₁ : ℝ := 2 * M / (Real.pi * (1 - c))
  let C₂ : ℝ := (M + 1) * (4 * A_q / Real.pi)
  refine ⟨C₀ + C₁ + C₂ + 1, by positivity,
    max (max N_q N_g) (max (max N_halfQ N_exp) (max N_lin N_glog)), fun N hN ↦ ?_⟩
  have hN_q : N_q ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN_g : N_g ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN_halfQ : N_halfQ ≤ N :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hN_exp : N_exp ≤ N :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hN_lin : N_lin ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN_glog : N_glog ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN3 : 3 ≤ N := by dsimp [N_lin] at hN_lin; omega
  have hN_pos_nat : 0 < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := one_le_log_of_ge3_diag hN3
  have hMlog_le : M * Real.log (N : ℝ) ≤ (d₀ / 2) * (N : ℝ) := by
    have hlog_sqrt : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hN_pos)
      have h2 : Real.log (Real.sqrt (N : ℝ)) = (1 / 2) * Real.log (N : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.log_rpow hN_pos]
      linarith [Real.sqrt_pos.mpr hN_pos]
    have hN_lin' : Nat.ceil (4 / d₀) + Nat.ceil ((4 * M / d₀) ^ 2) + 3 ≤ N := hN_lin
    have hN_sq : (4 * M / d₀) ^ 2 ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    have hsqrt_ge : 4 * M / d₀ ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le hN_sq
    have hd₀_pos : 0 < d₀ := hmin_pos
    have h2M : (d₀ / 2) * (4 * M / d₀) = 2 * M := by field_simp [hd₀_pos.ne']; ring
    calc M * Real.log (N : ℝ) ≤ M * (2 * Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_sqrt hM.le
      _ = (2 * M) * Real.sqrt (N : ℝ) := by ring
      _ = (d₀ / 2) * (4 * M / d₀) * Real.sqrt (N : ℝ) := by rw [h2M]
      _ ≤ (d₀ / 2) * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := by gcongr
      _ = (d₀ / 2) * (N : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hN_pos.le]
  have hd0_ge2 : 2 ≤ (d₀ / 2) * (N : ℝ) := by
    have hN_lin' : Nat.ceil (4 / d₀) + Nat.ceil ((4 * M / d₀) ^ 2) + 3 ≤ N := hN_lin
    have h1 : 4 / d₀ ≤ (N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    linarith [((div_le_iff₀ hmin_pos).mp h1).trans_eq (mul_comm _ _)]
  have hMlog_c : M * Real.log (N : ℝ) + 2 ≤ c * (N : ℝ) := by
    have : d₀ ≤ c := min_le_left _ _; nlinarith
  have hMlog_1c : M * Real.log (N : ℝ) + 2 ≤ (1 - c) * (N : ℝ) := by
    have : d₀ ≤ 1 - c := min_le_right _ _; nlinarith
  have h1c_half : ((1 - c) / 2) * (N : ℝ) ≤ (1 - c) * (N : ℝ) - M * Real.log (N : ℝ) := by
    have : d₀ ≤ 1 - c := min_le_right _ _; nlinarith
  have hQ_half : A_q * Real.exp (-ε_q * (N : ℝ)) ≤ 1 / 2 := by
    have hlog : Real.log (2 * A_q) ≤ ε_q * (N : ℝ) :=
      ((div_le_iff₀ hε_q).mp
        (ceil_add_le_nat_diag (by dsimp [N_halfQ] at hN_halfQ; omega))).trans_eq (mul_comm _ _)
    have h2A : 2 * A_q ≤ Real.exp (ε_q * (N : ℝ)) :=
      (Real.log_le_iff_le_exp (by positivity)).mp hlog
    rw [show Real.exp (-ε_q * (N : ℝ)) = (Real.exp (ε_q * (N : ℝ)))⁻¹ by
      rw [← Real.exp_neg]; congr 1; ring]
    have hexp_ne : Real.exp (ε_q * (N : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
    calc A_q * (Real.exp (ε_q * (N : ℝ)))⁻¹
        = (1 / 2) * (2 * A_q) * (Real.exp (ε_q * (N : ℝ)))⁻¹ := by ring
      _ ≤ (1 / 2) * Real.exp (ε_q * (N : ℝ)) * (Real.exp (ε_q * (N : ℝ)))⁻¹ := by gcongr
      _ = 1 / 2 := by rw [mul_assoc, mul_inv_cancel₀ hexp_ne, mul_one]
  have hN_exp_le1 : (N : ℝ) * Real.exp (-ε_q * (N : ℝ)) ≤ 1 := by
    have hpow := pow_mul_exp_neg_le_factorial_mul_exp_half hε_q 2 N
    simp only [Nat.factorial_two, Nat.cast_ofNat] at hpow
    have hlog : Real.log (2 / (ε_q / 2) ^ 2) ≤ (ε_q / 2) * (N : ℝ) :=
      ((div_le_iff₀ (half_pos hε_q)).mp
        (ceil_add_le_nat_diag (by dsimp [N_exp] at hN_exp; omega))).trans_eq (mul_comm _ _)
    have h2e : 2 / (ε_q / 2) ^ 2 ≤ Real.exp ((ε_q / 2) * (N : ℝ)) :=
      (Real.log_le_iff_le_exp (by positivity)).mp hlog
    have hexp_ne : Real.exp ((ε_q / 2) * (N : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
    have hN2_le1 : (N : ℝ) ^ 2 * Real.exp (-ε_q * (N : ℝ)) ≤ 1 := by
      calc (N : ℝ) ^ 2 * Real.exp (-ε_q * (N : ℝ))
          ≤ (2 / (ε_q / 2) ^ 2) * Real.exp (-(ε_q / 2) * (N : ℝ)) := hpow
        _ = (2 / (ε_q / 2) ^ 2) * (Real.exp ((ε_q / 2) * (N : ℝ)))⁻¹ := by
            rw [← Real.exp_neg]; congr 2; ring
        _ ≤ Real.exp ((ε_q / 2) * (N : ℝ)) * (Real.exp ((ε_q / 2) * (N : ℝ)))⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hexp_ne
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN_pos_nat
    calc (N : ℝ) * Real.exp (-ε_q * (N : ℝ)) ≤ (N : ℝ) ^ 2 * Real.exp (-ε_q * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hN1 (by norm_num)) (Real.exp_nonneg _)
      _ ≤ 1 := hN2_le1
  suffices hcore : ∀ (m : ℕ), m = overcrowdingCount c N → ∀ (hm : m ≤ N),
      ∀ v ∈ typicalPartitionSet N m M, ∀ z : ℂ, ‖z‖ < R →
        ‖ginibreInnerSubsetKernel N R ((subsetToPartitionVec hm).symm v).1 z z -
          ginibreInnerSubsetKernel N R (groundSubset hm).1 z z‖ ≤
          (C₀ + C₁ + C₂ + 1) * Real.log (N : ℝ) from
    fun hm v hv z hz ↦ hcore (overcrowdingCount c N) rfl hm v hv z hz
  intro m hm_eq hm v hv z hz
  have hm_fl : (m : ℝ) ≤ c * (N : ℝ) := by
    rw [hm_eq, overcrowdingCount_def]; exact Nat.floor_le (by positivity)
  have hm_gt : c * (N : ℝ) - 1 < (m : ℝ) := by
    rw [hm_eq, overcrowdingCount_def]; exact Nat.sub_one_lt_floor _
  have hfl_eq : m = Nat.floor (c * (N : ℝ)) := hm_eq.trans (overcrowdingCount_def c N)
  have hK_lt_m : Nat.floor (M * Real.log (N : ℝ)) < m := by
    have h1 : (Nat.floor (M * Real.log (N : ℝ)) : ℝ) ≤ M * Real.log (N : ℝ) :=
      Nat.floor_le (by positivity)
    exact Nat.cast_lt (α := ℝ).mp (by linarith)
  have hm_pos : 0 < m := by omega
  have hNm_ge : (1 - c) * (N : ℝ) ≤ ((N - m : ℕ) : ℝ) := by rw [Nat.cast_sub hm]; linarith
  have hv_sum : (∑ i : Fin m, v.1 i : ℝ) ≤ M * Real.log (N : ℝ) :=
    mem_typicalPartitionSet_iff.mp hv
  have hv_le_floor : ∀ i : Fin m, v.1 i ≤ Nat.floor (M * Real.log (N : ℝ)) := fun i ↦ by
    refine Nat.le_floor ?_
    have hle : (v.1 i : ℝ) ≤ ∑ j : Fin m, (v.1 j : ℝ) :=
      Finset.single_le_sum (f := fun j : Fin m ↦ (v.1 j : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
        (Finset.mem_univ i)
    exact hle.trans (by simpa only [Nat.cast_sum] using hv_sum)
  rcases eq_or_ne z 0 with rfl | hz_ne
  · rw [innerSubsetKernel_sub_eq_sum hm R v hz hz]
    have hzero : ∀ i : Fin m,
        (ginibreInnerMode N (N - m + i.1) R 0 *
            starRingEnd ℂ (ginibreInnerMode N (N - m + i.1) R 0) -
          ginibreInnerMode N (N - m + i.1 - v.1 i) R 0 *
            starRingEnd ℂ (ginibreInnerMode N (N - m + i.1 - v.1 i) R 0)) = 0 := by
      intro i
      have hvi_lt : v.1 i < N - m := Nat.cast_lt (α := ℝ).mp (by
        have h1 : (v.1 i : ℝ) ≤ M * Real.log (N : ℝ) :=
          (Nat.cast_le.mpr (hv_le_floor i)).trans (Nat.floor_le (by positivity))
        linarith)
      have hpos1 : 0 < N - m + i.1 := by omega
      have hpos2 : 0 < N - m + i.1 - v.1 i := by omega
      have hmode0 : ∀ j : ℕ, 0 < j → ginibreInnerMode N j R 0 = 0 := fun j hj ↦ by
        rw [ginibreInnerMode_def, zero_pow hj.ne', mul_zero, zero_mul]
      rw [hmode0 _ hpos1, hmode0 _ hpos2]; ring
    simp_rw [hzero, Finset.sum_const_zero, norm_zero]
    positivity
  have hQ_err_bd : ∀ j ≤ N - m + Nat.floor (M * Real.log (N : ℝ)),
      (Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) /
          (1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))) *
        ((N : ℝ) / Real.pi) ≤ 2 * A_q / Real.pi := fun j hj ↦ by
    have hQ_le : Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) ≤
        A_q * Real.exp (-ε_q * (N : ℝ)) := by
      have hj' : j ≤ N - overcrowdingCount c N + Nat.floor (M * Real.log (N : ℝ)) := by
        rw [← hm_eq]; exact hj
      exact_mod_cast hdecay N hN_q j hj'
    have hQ_nn : 0 ≤ Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) :=
      Real.regularizedUpperGamma_nonneg _ _
    have h1Q : 1 / 2 ≤ 1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) := by
      linarith
    calc (Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) /
            (1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))) *
          ((N : ℝ) / Real.pi)
        ≤ (Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) / (1 / 2)) *
            ((N : ℝ) / Real.pi) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left hQ_nn (by norm_num) h1Q) (by positivity)
      _ ≤ ((A_q * Real.exp (-ε_q * (N : ℝ))) / (1 / 2)) * ((N : ℝ) / Real.pi) := by gcongr
      _ = (2 * A_q / Real.pi) * ((N : ℝ) * Real.exp (-ε_q * (N : ℝ))) := by ring
      _ ≤ (2 * A_q / Real.pi) * 1 := mul_le_mul_of_nonneg_left hN_exp_le1 (by positivity)
      _ = 2 * A_q / Real.pi := mul_one _
  let filt : Finset (Fin m) :=
    Finset.univ.filter (fun i : Fin m ↦ i.1 ≤ Nat.floor (M * Real.log (N : ℝ)))
  have hfilt_sum :
      ginibreInnerSubsetKernel N R ((subsetToPartitionVec hm).symm v).1 z z -
        ginibreInnerSubsetKernel N R (groundSubset hm).1 z z =
      ∑ i ∈ filt,
        (ginibreInnerMode N (N - m + i.1) R z *
            starRingEnd ℂ (ginibreInnerMode N (N - m + i.1) R z) -
          ginibreInnerMode N (N - m + i.1 - v.1 i) R z *
            starRingEnd ℂ (ginibreInnerMode N (N - m + i.1 - v.1 i) R z)) := by
    rw [innerSubsetKernel_sub_eq_sum hm R v hz hz,
      ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun i : Fin m ↦ i.1 ≤ Nat.floor (M * Real.log (N : ℝ)))]
    have hvan : ∑ i ∈ Finset.univ.filter
        (fun i : Fin m ↦ ¬(i.1 ≤ Nat.floor (M * Real.log (N : ℝ)))),
        (ginibreInnerMode N (N - m + i.1) R z *
            starRingEnd ℂ (ginibreInnerMode N (N - m + i.1) R z) -
          ginibreInnerMode N (N - m + i.1 - v.1 i) R z *
            starRingEnd ℂ (ginibreInnerMode N (N - m + i.1 - v.1 i) R z)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [typicalPartitionVec_eq_zero_of_gt_loc v hv_sum
          (not_le.mp (Finset.mem_filter.mp hi).2), Nat.sub_zero, sub_self]
    rw [hvan, add_zero]
  have hfilt_card : (filt.card : ℝ) ≤ M * Real.log (N : ℝ) + 1 := by
    set B : ℕ := Nat.floor (M * Real.log (N : ℝ))
    have hcard : filt.card ≤ B + 1 := by
      have him : Finset.univ.image (fun k : Fin (B + 1) ↦ (⟨k.1, by omega⟩ : Fin m)) = filt := by
        ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, filt]
        exact ⟨fun ⟨k, hk⟩ ↦ by subst hk; exact Nat.lt_succ_iff.mp k.2,
          fun hi ↦ ⟨⟨i.1, Nat.lt_succ_of_le hi⟩, Fin.ext rfl⟩⟩
      rw [← him, Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (Fin.mk.inj h)),
        Finset.card_fin]
    have hfl : (B : ℝ) ≤ M * Real.log (N : ℝ) := Nat.floor_le (by positivity)
    have hcard' : (filt.card : ℝ) ≤ ((B + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    rw [Nat.cast_add, Nat.cast_one] at hcard'
    linarith
  have hterm_basis0 :
      ‖ginibreBasis N (N - m) z * starRingEnd ℂ (ginibreBasis N (N - m) z) -
        ginibreBasis N (N - m - v.1 ⟨0, hm_pos⟩) z *
          starRingEnd ℂ (ginibreBasis N (N - m - v.1 ⟨0, hm_pos⟩) z)‖ ≤
      C₀ * Real.log (N : ℝ) := by
    set n₀ : ℕ := v.1 ⟨0, hm_pos⟩
    have hn₀_le_fl : n₀ ≤ Nat.floor (M * Real.log (N : ℝ)) := hv_le_floor ⟨0, hm_pos⟩
    have hn₀_le_M : (n₀ : ℝ) ≤ M * Real.log (N : ℝ) :=
      (Nat.cast_le.mpr hn₀_le_fl).trans (Nat.floor_le (by positivity))
    have hn₀_le_Nm : n₀ ≤ N - m := Nat.cast_le (α := ℝ).mp (by linarith)
    set B : ℕ → ℂ := fun j ↦ ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j z)
    have htel : B (N - m) - B (N - m - n₀) =
        ∑ i ∈ Finset.range n₀, (B (N - m - n₀ + i + 1) - B (N - m - n₀ + i)) := by
      have h := Finset.sum_range_sub (fun i ↦ B (N - m - n₀ + i)) n₀
      rw [Nat.sub_add_cancel hn₀_le_Nm, Nat.add_zero] at h
      exact h.symm
    have hstep : ∀ i ∈ Finset.range n₀,
        ‖B (N - m - n₀ + i + 1) - B (N - m - n₀ + i)‖ ≤ 16 / (Real.pi * (1 - c)) := by
      intro i _
      set r : ℕ := N - m - n₀ + i
      have hB_eq : ∀ j : ℕ, B j = Complex.ofReal (‖ginibreBasis N j z‖ ^ 2) := fun j ↦ by
        dsimp [B]; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hB_eq (r + 1), hB_eq r, ← Complex.ofReal_sub, Complex.norm_real,
        norm_sq_ginibreBasis, norm_sq_ginibreBasis, ← mul_sub, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg N) Real.pi_nonneg),
        ← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |((N : ℝ) * ‖z‖ ^ 2) ^ (r + 1) / ((r + 1).factorial : ℝ) -
            ((N : ℝ) * ‖z‖ ^ 2) ^ r / (r.factorial : ℝ)| * Real.exp (-(N : ℝ) * ‖z‖ ^ 2) ≤
          8 / ((r : ℝ) + 1) := by
        rw [neg_mul]
        exact one_step_poisson_diff_le r (by positivity)
      have hr_ge : ((1 - c) / 2) * (N : ℝ) ≤ (r : ℝ) + 1 := by
        have hcast : ((N - m - n₀ : ℕ) : ℝ) = ((N - m : ℕ) : ℝ) - (n₀ : ℝ) :=
          Nat.cast_sub hn₀_le_Nm
        have hcast_r : (r : ℝ) = ((N - m - n₀ : ℕ) : ℝ) + (i : ℝ) := by
          dsimp [r]; rw [Nat.cast_add]
        linarith [Nat.cast_nonneg (α := ℝ) i]
      calc ((N : ℝ) / Real.pi) * _
          ≤ ((N : ℝ) / Real.pi) * (8 / ((r : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ ((N : ℝ) / Real.pi) * (8 / (((1 - c) / 2) * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by norm_num) (by positivity) hr_ge) (by positivity)
        _ = 16 / (Real.pi * (1 - c)) := by field_simp [hN_pos.ne', h1c.ne', Real.pi_ne_zero]; ring
    calc ‖B (N - m) - B (N - m - n₀)‖
        = ‖∑ i ∈ Finset.range n₀, (B (N - m - n₀ + i + 1) - B (N - m - n₀ + i))‖ := by rw [htel]
      _ ≤ ∑ i ∈ Finset.range n₀, ‖B (N - m - n₀ + i + 1) - B (N - m - n₀ + i)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range n₀, 16 / (Real.pi * (1 - c)) := Finset.sum_le_sum hstep
      _ = (n₀ : ℝ) * (16 / (Real.pi * (1 - c))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (M * Real.log (N : ℝ)) * (16 / (Real.pi * (1 - c))) :=
          mul_le_mul_of_nonneg_right hn₀_le_M (by positivity)
      _ = C₀ * Real.log (N : ℝ) := by dsimp [C₀]; ring
  have hterm_basis_pos : ∀ i ∈ filt, 1 ≤ i.1 →
      ‖ginibreBasis N (N - m + i.1) z * starRingEnd ℂ (ginibreBasis N (N - m + i.1) z) -
        ginibreBasis N (N - m + i.1 - v.1 i) z *
          starRingEnd ℂ (ginibreBasis N (N - m + i.1 - v.1 i) z)‖ ≤
      (2 / (Real.pi * (1 - c))) * (v.1 i : ℝ) := by
    intro i hi hi1
    have hi_le : i.1 ≤ Nat.floor (M * Real.log (N : ℝ)) := (Finset.mem_filter.mp hi).2
    have hni_le : v.1 i ≤ Nat.floor (M * Real.log (N : ℝ)) := hv_le_floor i
    have hni_le_Nm : v.1 i ≤ N - m := by
      have h1 : (v.1 i : ℝ) ≤ M * Real.log (N : ℝ) :=
        (Nat.cast_le.mpr hni_le).trans (Nat.floor_le (by positivity))
      exact Nat.cast_le (α := ℝ).mp (by linarith)
    have hni_le_lk : v.1 i ≤ N - m + i.1 := hni_le_Nm.trans (Nat.le_add_right _ _)
    rw [basis_diag_diff_eq_gKernelDiff hni_le_lk hz_ne]
    have hg := hg_max N hN_g i.1 (Finset.mem_Icc.mpr ⟨hi1, hi_le⟩) (v.1 i) hni_le
      (sq_pos_of_pos (norm_pos_iff.mpr hz_ne)) (sq_pos_of_pos (norm_pos_iff.mpr hz_ne))
    let l_k : ℕ := N - m + i.1
    have hlk_eq : N - Nat.floor (c * (N : ℝ)) + i.1 = l_k := by
      dsimp [l_k]; rw [congrArg (N - ·) hfl_eq.symm]
    rw [hlk_eq] at hg
    have hsmall : C_g * (v.1 i : ℝ) / Real.sqrt (l_k : ℝ) ≤ 1 := by
      have hN_glog' : (((4 * C_g * M) ^ 2 / (1 - c)) ^ 2 : ℝ) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (by dsimp [N_glog] at hN_glog; omega))
      have hrt : (4 * C_g * M) ^ 2 / (1 - c) ≤ Real.sqrt (N : ℝ) :=
        Real.le_sqrt_of_sq_le hN_glog'
      have hsq_bd : (C_g * (v.1 i : ℝ)) ^ 2 ≤ (l_k : ℝ) := by
        have hvi_log : (v.1 i : ℝ) ≤ M * Real.log (N : ℝ) :=
          (Nat.cast_le.mpr hni_le).trans (Nat.floor_le (by positivity))
        calc (C_g * (v.1 i : ℝ)) ^ 2 ≤ (C_g * (M * (4 * Real.sqrt (Real.sqrt (N : ℝ))))) ^ 2 := by
              gcongr; exact hvi_log.trans (mul_le_mul_of_nonneg_left
                (log_le_four_sqrt_sqrt hN_pos_nat) hM.le)
          _ = (4 * C_g * M) ^ 2 * Real.sqrt (N : ℝ) := by
              rw [mul_pow, mul_pow, mul_pow, mul_pow,
                Real.sq_sqrt (Real.sqrt_nonneg _)]; ring
          _ ≤ ((1 - c) * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) := by
              gcongr; exact (div_le_iff₀ h1c).mp hrt |>.trans_eq (mul_comm _ _)
          _ = (1 - c) * (N : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hN_pos.le]
          _ ≤ (l_k : ℝ) := by
              dsimp [l_k]; rw [Nat.cast_add]; linarith [Nat.cast_nonneg (α := ℝ) i.1]
      have hle_sqrt : C_g * (v.1 i : ℝ) ≤ Real.sqrt (l_k : ℝ) :=
        Real.le_sqrt_of_sq_le hsq_bd
      exact (div_le_one (Real.sqrt_pos.mpr (by dsimp [l_k]; positivity))).mpr hle_sqrt
    calc ((N : ℝ) / Real.pi) *
          |(N : ℝ) ^ (l_k - v.1 i) *
            gKernelDiff N l_k (v.1 i) (‖z‖ ^ 2) (‖z‖ ^ 2)|
        ≤ ((N : ℝ) / Real.pi) *
            ((v.1 i : ℝ) / ((N : ℝ) * (1 - c)) *
              (1 + C_g * (v.1 i : ℝ) / Real.sqrt (l_k : ℝ))) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ ≤ ((N : ℝ) / Real.pi) * ((v.1 i : ℝ) / ((N : ℝ) * (1 - c)) * (1 + 1)) := by
          gcongr
      _ = (2 / (Real.pi * (1 - c))) * (v.1 i : ℝ) := by
          field_simp [hN_pos.ne', h1c.ne', Real.pi_ne_zero]; ring
  have hterm_all : ∀ i ∈ filt,
      ‖ginibreInnerMode N (N - m + i.1) R z *
          starRingEnd ℂ (ginibreInnerMode N (N - m + i.1) R z) -
        ginibreInnerMode N (N - m + i.1 - v.1 i) R z *
          starRingEnd ℂ (ginibreInnerMode N (N - m + i.1 - v.1 i) R z)‖ ≤
      (if i.1 = 0 then C₀ * Real.log (N : ℝ) else (2 / (Real.pi * (1 - c))) * (v.1 i : ℝ)) +
        4 * A_q / Real.pi := by
    intro i hi
    have hi_le : i.1 ≤ Nat.floor (M * Real.log (N : ℝ)) := (Finset.mem_filter.mp hi).2
    have hq1 : N - m + i.1 ≤ N - m + Nat.floor (M * Real.log (N : ℝ)) := by omega
    have hq2 : N - m + i.1 - v.1 i ≤ N - m + Nat.floor (M * Real.log (N : ℝ)) := by omega
    have hmode := (inner_mode_sq_sub_eq_basis hN_pos_nat hR0 (N - m + i.1)
      (N - m + i.1 - v.1 i) z).trans (add_le_add
      (add_le_add le_rfl (hQ_err_bd _ hq1)) (hQ_err_bd _ hq2))
    refine hmode.trans ?_
    have halg : 2 * A_q / Real.pi + 2 * A_q / Real.pi = 4 * A_q / Real.pi := by ring
    rw [add_assoc, halg]
    refine add_le_add ?_ le_rfl
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, hm_pos⟩ := Fin.ext hi0
      subst hi_eq
      simp only [Nat.add_zero, ↓reduceIte]
      exact hterm_basis0
    · have hi1 : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.mpr hi0
      simp only [hi0, ↓reduceIte]
      exact hterm_basis_pos i hi hi1
  rw [hfilt_sum]
  calc ‖∑ i ∈ filt, _‖ ≤ ∑ i ∈ filt, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ filt, ((if i.1 = 0 then C₀ * Real.log (N : ℝ)
          else (2 / (Real.pi * (1 - c))) * (v.1 i : ℝ)) + 4 * A_q / Real.pi) :=
        Finset.sum_le_sum hterm_all
    _ = (∑ i ∈ filt, if i.1 = 0 then C₀ * Real.log (N : ℝ)
          else (2 / (Real.pi * (1 - c))) * (v.1 i : ℝ)) +
          (filt.card : ℝ) * (4 * A_q / Real.pi) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C₀ * Real.log (N : ℝ) + (2 / (Real.pi * (1 - c))) * (∑ i : Fin m, (v.1 i : ℝ))) +
          ((M * Real.log (N : ℝ) + 1) * (4 * A_q / Real.pi)) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_right hfilt_card (by positivity))
        have hsum_split :
            (∑ i ∈ filt, if i.1 = 0 then C₀ * Real.log (N : ℝ)
              else (2 / (Real.pi * (1 - c))) * (v.1 i : ℝ)) ≤
            (∑ i ∈ filt, if i.1 = 0 then C₀ * Real.log (N : ℝ) else 0) +
              ∑ i ∈ filt, (2 / (Real.pi * (1 - c))) * (v.1 i : ℝ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs <;> linarith [show 0 ≤ (2 / (Real.pi * (1 - c))) * (v.1 i : ℝ) by positivity]
        have hzero_sum : (∑ i ∈ filt, if i.1 = 0 then C₀ * Real.log (N : ℝ) else 0) ≤
            C₀ * Real.log (N : ℝ) := by
          calc ∑ i ∈ filt, (if i.1 = 0 then C₀ * Real.log (N : ℝ) else 0)
              ≤ ∑ i : Fin m, (if i.1 = 0 then C₀ * Real.log (N : ℝ) else 0) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ by
                  split_ifs <;> positivity
            _ = C₀ * Real.log (N : ℝ) := by
                rw [Finset.sum_eq_single ⟨0, hm_pos⟩]
                · simp
                · intro i _ hi
                  have hne : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
                  simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
        have hpos_sum : ∑ i ∈ filt, (2 / (Real.pi * (1 - c))) * (v.1 i : ℝ) ≤
            (2 / (Real.pi * (1 - c))) * ∑ i : Fin m, (v.1 i : ℝ) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
              Nat.cast_nonneg _)
            (by positivity)
        exact hsum_split.trans (add_le_add hzero_sum hpos_sum)
    _ ≤ (C₀ * Real.log (N : ℝ) + (2 / (Real.pi * (1 - c))) * (M * Real.log (N : ℝ))) +
          (((M + 1) * Real.log (N : ℝ)) * (4 * A_q / Real.pi)) := by
        have h1 : M * Real.log (N : ℝ) + 1 ≤ (M + 1) * Real.log (N : ℝ) := by nlinarith
        have h2 : ∑ i : Fin m, (v.1 i : ℝ) ≤ M * Real.log (N : ℝ) := by
          simpa only [Nat.cast_sum] using hv_sum
        gcongr
    _ = (C₀ + C₁ + C₂) * Real.log (N : ℝ) := by dsimp [C₀, C₁, C₂]; ring
    _ ≤ (C₀ + C₁ + C₂ + 1) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Explicit `Ω(√N)` off-diagonal counterexample showing that the unnumbered step at
`GinibreOvercrowdingRMTA2.tex` lines 601–602 and 719 fails when `w = -z`: for `r = √(1 - c) < R`
and the single-step typical partition `v = (1, 0, ..., 0)`, the omitted phase factor `(-1)^j`
prevents cancellation, making `‖K_inner^J(r, -r) - K_inner^{J_0}(r, -r)‖` grow at least like
`c₀ √N`. -/
theorem off_diagonal_inner_kernel_counterexample {R c M : ℝ} (hR0 : 0 < R) (_hR1 : R < 1)
    (hc0 : 1 - R ^ 2 < c) (hc1 : c < 1) (hM : 0 < M) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∃ c₀ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (hm : overcrowdingCount c N ≤ N),
        ∃ v ∈ typicalPartitionSet N (overcrowdingCount c N) M,
          c₀ * Real.sqrt (N : ℝ) ≤
            ‖ginibreInnerSubsetKernel N R ((subsetToPartitionVec hm).symm v).1
                (r : ℂ) (-r : ℂ) -
              ginibreInnerSubsetKernel N R (groundSubset hm).1
                (r : ℂ) (-r : ℂ)‖ := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hc_pos : 0 < c := by nlinarith
  set r : ℝ := Real.sqrt (1 - c)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h1c
  have hr_lt : r < R := Real.sqrt_lt' hR0 |>.mpr (by linarith)
  have hr_sq : r ^ 2 = 1 - c := Real.sq_sqrt h1c.le
  let c₀ : ℝ := Real.exp (-2) / (Real.pi * Real.sqrt (2 * Real.pi))
  let N₁ : ℕ := max (Nat.ceil (1 / (1 - c)) + 1) (Nat.ceil (1 / c) + 1)
  let N₂ : ℕ := Nat.ceil (Real.exp (1 / M)) + 2
  refine ⟨r, hr_pos, hr_lt, c₀, by positivity, max N₁ N₂, fun N hN ↦ ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : N₂ ≤ N := (le_max_right _ _).trans hN
  have hN_pos_nat : 0 < N := by dsimp [N₂] at hN2; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have h1cN : 1 ≤ (1 - c) * (N : ℝ) :=
    ((div_le_iff₀ h1c).mp (ceil_add_le_nat_diag (k := 1)
      (by dsimp [N₁] at hN1; exact (le_max_left _ _).trans hN1))).trans_eq (mul_comm _ _)
  have hcN : 1 ≤ c * (N : ℝ) :=
    ((div_le_iff₀ hc_pos).mp (ceil_add_le_nat_diag (k := 1)
      (by dsimp [N₁] at hN1; exact (le_max_right _ _).trans hN1))).trans_eq (mul_comm _ _)
  have hMlog : 1 ≤ M * Real.log (N : ℝ) := by
    have h1 : Real.exp (1 / M) ≤ (N : ℝ) :=
      ceil_add_le_nat_diag (by dsimp [N₂] at hN2; omega)
    have h2 : 1 / M ≤ Real.log (N : ℝ) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (1 / M)) h1
    exact ((div_le_iff₀ hM).mp h2).trans_eq (mul_comm _ _)
  suffices hcore : ∀ (m : ℕ), m = overcrowdingCount c N → ∀ (hm : m ≤ N),
      ∃ v ∈ typicalPartitionSet N m M,
        c₀ * Real.sqrt (N : ℝ) ≤
          ‖ginibreInnerSubsetKernel N R ((subsetToPartitionVec hm).symm v).1
              (r : ℂ) (-r : ℂ) -
            ginibreInnerSubsetKernel N R (groundSubset hm).1
              (r : ℂ) (-r : ℂ)‖ from
    fun hm ↦ hcore (overcrowdingCount c N) rfl hm
  intro m hm_eq hm
  have hm_fl : (m : ℝ) ≤ c * (N : ℝ) := by
    rw [hm_eq, overcrowdingCount_def]; exact Nat.floor_le (by positivity)
  have hm_gt : c * (N : ℝ) - 1 < (m : ℝ) := by
    rw [hm_eq, overcrowdingCount_def]; exact Nat.sub_one_lt_floor _
  have hm_pos : 0 < m := by
    rw [hm_eq, overcrowdingCount_def]; exact Nat.floor_pos.mpr hcN
  have hNm_ge1 : 1 ≤ N - m :=
    Nat.cast_le (α := ℝ).mp (by rw [Nat.cast_sub hm, Nat.cast_one]; linarith)
  let v : PartitionVec N m :=
    ⟨fun i ↦ if i.1 = 0 then 1 else 0,
      fun i j hij ↦ by dsimp; split_ifs <;> omega,
      fun i ↦ by dsimp; split_ifs <;> omega⟩
  have hv_sum : ∑ i : Fin m, v.1 i = 1 := by
    rw [Finset.sum_eq_single ⟨0, hm_pos⟩]
    · simp [v]
    · intro i _ hi
      have hne : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [v, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hv_typ : v ∈ typicalPartitionSet N m M :=
    mem_typicalPartitionSet_iff.mpr (by rw [← Nat.cast_sum, hv_sum, Nat.cast_one]; exact hMlog)
  refine ⟨v, hv_typ, ?_⟩
  have hnorm_neg : ‖(-r : ℂ)‖ < R := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt
  have hnorm_pos : ‖(r : ℂ)‖ < R := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt
  rw [innerSubsetKernel_sub_eq_sum hm R v hnorm_pos hnorm_neg]
  have hdiff_single :
      (∑ i : Fin m,
        (ginibreInnerMode N (N - m + i.1) R (r : ℂ) *
            starRingEnd ℂ (ginibreInnerMode N (N - m + i.1) R (-r : ℂ)) -
          ginibreInnerMode N (N - m + i.1 - v.1 i) R (r : ℂ) *
            starRingEnd ℂ (ginibreInnerMode N (N - m + i.1 - v.1 i) R (-r : ℂ)))) =
      (ginibreInnerMode N (N - m) R (r : ℂ) *
          starRingEnd ℂ (ginibreInnerMode N (N - m) R (-r : ℂ)) -
        ginibreInnerMode N (N - m - 1) R (r : ℂ) *
          starRingEnd ℂ (ginibreInnerMode N (N - m - 1) R (-r : ℂ))) := by
    rw [Finset.sum_eq_single ⟨0, hm_pos⟩]
    · simp [v]
    · intro i _ hi
      have hne : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [v, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdiff_single]
  have hmode_eval : ∀ j : ℕ,
      ginibreInnerMode N j R (r : ℂ) * starRingEnd ℂ (ginibreInnerMode N j R (-r : ℂ)) =
        (-1 : ℂ) ^ j * Complex.ofReal
          ((1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ *
            ‖ginibreBasis N j (r : ℂ)‖ ^ 2) := fun j ↦ by
    have h1Q_pos : 0 < 1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) :=
      sub_pos.mpr (Real.regularizedUpperGamma_lt_one (by positivity) (by positivity))
    have hB_neg : ginibreBasis N j (-r : ℂ) = (-1 : ℂ) ^ j * ginibreBasis N j (r : ℂ) := by
      rw [ginibreBasis_def, ginibreBasis_def]
      have hneg : (-r : ℂ) ^ j = (-1 : ℂ) ^ j * (r : ℂ) ^ j := by
        rw [show (-r : ℂ) = (-1 : ℂ) * (r : ℂ) by ring, mul_pow]
      have hnsq : Complex.normSq (-r : ℂ) = Complex.normSq (r : ℂ) := by
        rw [show (-r : ℂ) = -(r : ℂ) by ring, Complex.normSq_neg]
      rw [hneg, hnsq]; ring
    rw [ginibreInnerMode_eq_smul_ginibreBasis hN_pos_nat j hR0,
      ginibreInnerMode_eq_smul_ginibreBasis hN_pos_nat j hR0, hB_neg, map_mul, map_mul,
      map_pow, map_neg, map_one, Complex.conj_ofReal]
    have hsq :
        Complex.ofReal (Real.sqrt (1 - Real.regularizedUpperGamma ((j : ℝ) + 1)
            ((N : ℝ) * R ^ 2)))⁻¹ *
          Complex.ofReal (Real.sqrt (1 - Real.regularizedUpperGamma ((j : ℝ) + 1)
            ((N : ℝ) * R ^ 2)))⁻¹ =
        Complex.ofReal (1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt h1Q_pos.le]
    have hBB : ginibreBasis N j (r : ℂ) * starRingEnd ℂ (ginibreBasis N j (r : ℂ)) =
        Complex.ofReal (‖ginibreBasis N j (r : ℂ)‖ ^ 2) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc (Complex.ofReal _ * ginibreBasis N j (r : ℂ)) *
          (Complex.ofReal _ * ((-1 : ℂ) ^ j * starRingEnd ℂ (ginibreBasis N j (r : ℂ))))
        = (-1 : ℂ) ^ j * ((Complex.ofReal _ * Complex.ofReal _) *
            (ginibreBasis N j (r : ℂ) * starRingEnd ℂ (ginibreBasis N j (r : ℂ)))) := by ring
      _ = (-1 : ℂ) ^ j * Complex.ofReal
            ((1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ *
              ‖ginibreBasis N j (r : ℂ)‖ ^ 2) := by rw [hsq, hBB, Complex.ofReal_mul]
  set k : ℕ := N - m
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hNm_ge1).symm
  set a : ℝ := (1 - Real.regularizedUpperGamma ((k : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ *
    ‖ginibreBasis N k (r : ℂ)‖ ^ 2
  set b : ℝ := (1 - Real.regularizedUpperGamma (((k - 1 : ℕ) : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ *
    ‖ginibreBasis N (k - 1) (r : ℂ)‖ ^ 2
  have ha_nn : 0 ≤ a := mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr
    (Real.regularizedUpperGamma_le_one _ _))) (sq_nonneg _)
  have hb_nn : 0 ≤ b := mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr
    (Real.regularizedUpperGamma_le_one _ _))) (sq_nonneg _)
  have hnorm_sum :
      ‖ginibreInnerMode N k R (r : ℂ) * starRingEnd ℂ (ginibreInnerMode N k R (-r : ℂ)) -
        ginibreInnerMode N (k - 1) R (r : ℂ) *
          starRingEnd ℂ (ginibreInnerMode N (k - 1) R (-r : ℂ))‖ = a + b := by
    rw [hmode_eval k, hmode_eval (k - 1)]
    conv_lhs => arg 1; arg 1; arg 1; rw [hk_eq, pow_succ']
    rw [show (-1 : ℂ) * (-1 : ℂ) ^ (k - 1) * Complex.ofReal a -
          (-1 : ℂ) ^ (k - 1) * Complex.ofReal b =
        -((-1 : ℂ) ^ (k - 1)) * Complex.ofReal (a + b) by rw [Complex.ofReal_add]; ring,
      norm_mul, norm_neg, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (add_nonneg ha_nn hb_nn)]
  have h1Q_le1 : 1 - Real.regularizedUpperGamma ((k : ℝ) + 1) ((N : ℝ) * R ^ 2) ≤ 1 := by
    linarith [Real.regularizedUpperGamma_nonneg ((k : ℝ) + 1) ((N : ℝ) * R ^ 2)]
  have h1Q_pos : 0 < 1 - Real.regularizedUpperGamma ((k : ℝ) + 1) ((N : ℝ) * R ^ 2) :=
    sub_pos.mpr (Real.regularizedUpperGamma_lt_one (by positivity) (by positivity))
  have ha_ge : ‖ginibreBasis N k (r : ℂ)‖ ^ 2 ≤ a := by
    dsimp [a]
    exact (le_mul_of_one_le_left (sq_nonneg _) ((one_le_inv₀ h1Q_pos).mpr h1Q_le1))
  have hbasis_ge : c₀ * Real.sqrt (N : ℝ) ≤ ‖ginibreBasis N k (r : ℂ)‖ ^ 2 := by
    set x : ℝ := (N : ℝ) * (1 - c)
    have hx_ge1 : 1 ≤ x := by dsimp [x]; linarith
    have hx_le_k : x ≤ (k : ℝ) := by dsimp [x, k]; rw [Nat.cast_sub hm]; linarith
    have hk_lt_x1 : (k : ℝ) < x + 1 := by dsimp [x, k]; rw [Nat.cast_sub hm]; linarith
    have hk_le_N : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N m)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hNm_ge1
    have hgamma_ub : (k.factorial : ℝ) ≤
        Real.sqrt (2 * Real.pi) * Real.sqrt (N : ℝ) * ((k : ℝ) ^ k * Real.exp (-(k : ℝ))) *
          Real.exp 1 := by
      have hgam := Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hk_pos
      have hfac : (k.factorial : ℝ) = (k : ℝ) * Real.Gamma (k : ℝ) := by
        rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hk_pos.ne']
      have hrpow : (k : ℝ) ^ ((k : ℝ) - 1 / 2) * (k : ℝ) = (k : ℝ) ^ k * Real.sqrt (k : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (k : ℝ) k, ← Real.rpow_add hk_pos]
        conv_lhs => arg 2; rw [← Real.rpow_one (k : ℝ)]
        rw [← Real.rpow_add hk_pos]; congr 1; ring
      have hexp1 : Real.exp (1 / (12 * (k : ℝ))) ≤ Real.exp 1 := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hNm_ge1
        exact Real.exp_le_exp.mpr ((div_le_one (by positivity)).mpr (by linarith))
      have hsqrt_k : Real.sqrt (k : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hk_le_N
      rw [hfac]
      calc (k : ℝ) * Real.Gamma (k : ℝ)
          ≤ (k : ℝ) * (Real.sqrt (2 * Real.pi) * (k : ℝ) ^ ((k : ℝ) - 1 / 2) *
              Real.exp (-(k : ℝ)) * Real.exp (1 / (12 * (k : ℝ)))) := by gcongr
        _ = Real.sqrt (2 * Real.pi) * ((k : ℝ) ^ ((k : ℝ) - 1 / 2) * (k : ℝ)) *
              Real.exp (-(k : ℝ)) * Real.exp (1 / (12 * (k : ℝ))) := by ring
        _ = Real.sqrt (2 * Real.pi) * Real.sqrt (k : ℝ) * ((k : ℝ) ^ k * Real.exp (-(k : ℝ))) *
              Real.exp (1 / (12 * (k : ℝ))) := by rw [hrpow]; ring
        _ ≤ Real.sqrt (2 * Real.pi) * Real.sqrt (N : ℝ) * ((k : ℝ) ^ k * Real.exp (-(k : ℝ))) *
              Real.exp 1 := by gcongr
    have hpow_lb : Real.exp (-1) * ((k : ℝ) ^ k * Real.exp (-(k : ℝ))) ≤ x ^ k * Real.exp (-x) := by
      have hlog : (k : ℝ) * Real.log ((k : ℝ) / x) ≤ (k : ℝ) * ((k : ℝ) - x) / x := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos (zero_lt_one.trans_le hx_ge1))
        calc (k : ℝ) * Real.log ((k : ℝ) / x) ≤ (k : ℝ) * ((k : ℝ) / x - 1) :=
              mul_le_mul_of_nonneg_left h1 hk_pos.le
          _ = (k : ℝ) * ((k : ℝ) - x) / x := by field_simp [(zero_lt_one.trans_le hx_ge1).ne']
      have hdiff_ge : -1 ≤ -((k : ℝ) * Real.log ((k : ℝ) / x)) + ((k : ℝ) - x) := by
        have hsq : ((k : ℝ) - x) ^ 2 ≤ x := by nlinarith
        have h2 : ((k : ℝ) - x) - (k : ℝ) * ((k : ℝ) - x) / x = -((k : ℝ) - x) ^ 2 / x := by
          field_simp [(zero_lt_one.trans_le hx_ge1).ne']; ring
        have h3 : -1 ≤ -((k : ℝ) - x) ^ 2 / x := by
          rw [neg_div, neg_le_neg_iff, div_le_one (zero_lt_one.trans_le hx_ge1)]; exact hsq
        linarith
      have hexp_ge : Real.exp (-1) ≤ (x / (k : ℝ)) ^ k * Real.exp ((k : ℝ) - x) := by
        have hlog_eq : -((k : ℝ) * Real.log ((k : ℝ) / x)) = (k : ℝ) * Real.log (x / (k : ℝ)) := by
          rw [Real.log_div hk_pos.ne' (zero_lt_one.trans_le hx_ge1).ne',
            Real.log_div (zero_lt_one.trans_le hx_ge1).ne' hk_pos.ne']
          ring
        have he := Real.exp_le_exp.mpr (hlog_eq ▸ hdiff_ge)
        rw [Real.exp_add, mul_comm (k : ℝ),
          ← Real.rpow_def_of_pos (div_pos (zero_lt_one.trans_le hx_ge1) hk_pos),
          Real.rpow_natCast] at he
        exact he
      calc Real.exp (-1) * ((k : ℝ) ^ k * Real.exp (-(k : ℝ)))
          ≤ ((x / (k : ℝ)) ^ k * Real.exp ((k : ℝ) - x)) * ((k : ℝ) ^ k * Real.exp (-(k : ℝ))) :=
            mul_le_mul_of_nonneg_right hexp_ge (by positivity)
        _ = ((x / (k : ℝ)) * (k : ℝ)) ^ k * (Real.exp ((k : ℝ) - x) * Real.exp (-(k : ℝ))) := by
            rw [mul_pow]; ring
        _ = x ^ k * Real.exp (-x) := by
            rw [div_mul_cancel₀ _ hk_pos.ne', ← Real.exp_add, show (k : ℝ) - x + -(k : ℝ) = -x by
              ring]
    have hratio_lb : Real.exp (-2) / (Real.sqrt (2 * Real.pi) * Real.sqrt (N : ℝ)) ≤
        x ^ k / (k.factorial : ℝ) * Real.exp (-x) := by
      have hden_pos : 0 < Real.sqrt (2 * Real.pi) * Real.sqrt (N : ℝ) := by positivity
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      rw [div_mul_eq_mul_div, le_div_iff₀ hfac_pos, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
      calc Real.exp (-2) * (k.factorial : ℝ)
          ≤ Real.exp (-2) * (Real.sqrt (2 * Real.pi) * Real.sqrt (N : ℝ) *
              ((k : ℝ) ^ k * Real.exp (-(k : ℝ))) * Real.exp 1) := by gcongr
        _ = (Real.exp (-1) * ((k : ℝ) ^ k * Real.exp (-(k : ℝ)))) *
              (Real.sqrt (2 * Real.pi) * Real.sqrt (N : ℝ)) := by
            have hexp : Real.exp (-2 : ℝ) * Real.exp 1 = Real.exp (-1 : ℝ) := by
              rw [← Real.exp_add]; norm_num
            calc Real.exp (-2) * (Real.sqrt (2 * Real.pi) * Real.sqrt (N : ℝ) *
                    ((k : ℝ) ^ k * Real.exp (-(k : ℝ))) * Real.exp 1)
                = ((Real.exp (-2) * Real.exp 1) * ((k : ℝ) ^ k * Real.exp (-(k : ℝ)))) *
                    (Real.sqrt (2 * Real.pi) * Real.sqrt (N : ℝ)) := by ring
              _ = _ := by rw [hexp]
        _ ≤ (x ^ k * Real.exp (-x)) * (Real.sqrt (2 * Real.pi) * Real.sqrt (N : ℝ)) := by gcongr
    rw [norm_sq_ginibreBasis, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hr_sq,
      show -(N : ℝ) * (1 - c) = -x by dsimp [x]; ring,
      show (N : ℝ) * (1 - c) = x from rfl]
    calc c₀ * Real.sqrt (N : ℝ)
        = ((N : ℝ) / Real.pi) *
            (Real.exp (-2) / (Real.sqrt (2 * Real.pi) * Real.sqrt (N : ℝ))) := by
          dsimp [c₀]
          have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
            Real.mul_self_sqrt hN_pos.le
          rw [div_mul_eq_mul_div, div_mul_div_comm,
            div_eq_div_iff (by positivity) (by positivity)]
          calc Real.exp (-2) * Real.sqrt (N : ℝ) *
                (Real.pi * (Real.sqrt (2 * Real.pi) * Real.sqrt (N : ℝ)))
              = (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) *
                  (Real.pi * Real.exp (-2) * Real.sqrt (2 * Real.pi)) := by ring
            _ = (N : ℝ) * Real.exp (-2) * (Real.pi * Real.sqrt (2 * Real.pi)) := by
                  rw [hsq]; ring
      _ ≤ ((N : ℝ) / Real.pi) * (x ^ k / (k.factorial : ℝ) * Real.exp (-x)) :=
          mul_le_mul_of_nonneg_left hratio_lb (by positivity)
  linarith

/-- Negation of the claimed uniform off-diagonal `O(log N)` interior kernel bound in
`GinibreOvercrowdingRMTA2.tex` lines 601–602 and 719 of `arXiv:2511.12654`. -/
theorem not_off_diagonal_inner_kernel_O_log {R c M : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hc0 : 1 - R ^ 2 < c) (hc1 : c < 1) (hM : 0 < M) :
    ¬ ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (hm : overcrowdingCount c N ≤ N),
      ∀ v ∈ typicalPartitionSet N (overcrowdingCount c N) M,
        ∀ z w : ℂ, ‖z‖ < R → ‖w‖ < R →
          ‖ginibreInnerSubsetKernel N R ((subsetToPartitionVec hm).symm v).1 z w -
            ginibreInnerSubsetKernel N R (groundSubset hm).1 z w‖ ≤ C * Real.log (N : ℝ) := by
  rintro ⟨C, hC, N₁, hbd⟩
  obtain ⟨r, hr_pos, hr_lt, c₀, hc₀, N₂, hce⟩ :=
    off_diagonal_inner_kernel_counterexample hR0 hR1 hc0 hc1 hM
  set N : ℕ := max N₁ (max N₂ (Nat.ceil ((4 * C / c₀ + 1) ^ 4) + 1))
  have hN1 : N₁ ≤ N := le_max_left _ _
  have hN2 : N₂ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hN3 : Nat.ceil ((4 * C / c₀ + 1) ^ 4) + 1 ≤ N :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hN_pos : 0 < N := by omega
  have hm : overcrowdingCount c N ≤ N := overcrowdingCount_le_of_le_one hc1.le N
  obtain ⟨v, hv, hge⟩ := hce N hN2 hm
  have hnorm_pos : ‖(r : ℂ)‖ < R := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt
  have hnorm_neg : ‖(-r : ℂ)‖ < R := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt
  have hle := hbd N hN1 hm v hv (r : ℂ) (-r : ℂ) hnorm_pos hnorm_neg
  have hlog_lt : C * Real.log (N : ℝ) < c₀ * Real.sqrt (N : ℝ) := by
    set q : ℝ := Real.sqrt (Real.sqrt (N : ℝ))
    have hq_pos : 0 < q := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN_pos))
    have hq4 : q ^ 4 = (N : ℝ) := by
      calc q ^ 4 = (q ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (N : ℝ)) ^ 2 := by dsimp [q]; rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        _ = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
    have hq_gt : 4 * C / c₀ < q := by
      have h1 : (4 * C / c₀ + 1) ^ 4 ≤ (N : ℝ) := ceil_add_le_nat_diag hN3
      have hlt : q < 4 * C / c₀ + 1 → False := fun h ↦ by
        have hp : q ^ 4 < (4 * C / c₀ + 1) ^ 4 :=
          pow_lt_pow_left₀ h hq_pos.le (by norm_num)
        linarith
      by_contra hle_q
      exact hlt (by linarith [not_lt.mp hle_q])
    calc C * Real.log (N : ℝ) ≤ C * (4 * q) :=
          mul_le_mul_of_nonneg_left (log_le_four_sqrt_sqrt hN_pos) hC.le
      _ = c₀ * (4 * C / c₀) * q := by field_simp [hc₀.ne']
      _ < c₀ * q * q := by gcongr
      _ = c₀ * Real.sqrt (N : ℝ) := by
          rw [mul_assoc]; congr 1; dsimp [q]; exact Real.mul_self_sqrt (Real.sqrt_nonneg _)
  linarith

end

end Papers.arxiv_2511_12654
