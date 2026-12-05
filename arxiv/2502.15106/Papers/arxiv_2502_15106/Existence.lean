/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2502_15106.Defs
public import Papers.arxiv_2502_15106.ExampleA

import PaperLib.MeasureTheory.Measure.ConcentrationCompactness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2502_15106.ConcentrationExclusion
import Papers.arxiv_2502_15106.Nonlinearity
import Papers.arxiv_2502_15106.QuadraticAndInfimum
import Papers.arxiv_2502_15106.SobolevTools
import Papers.arxiv_2502_15106.VariationalCritical

/-!
# Higher-Order Boussinesq System: Existence of Ground-State Traveling Waves

Proof of Theorem 1.1 (`\label{exist}`, lines 356–361 and 764–836 of
`5-KdV-existence-numerics-R2.tex`, `arXiv:2502.15106`) establishing strong compactness up to
spatial translations of minimizing sequences for the Nehari infimum `S(ω)` in
`X = H²(ℝ) × H²(ℝ)`, existence of weak traveling-wave solutions, and nonemptiness of the
ground-state set `G_ω`.

## Main declarations

* `Papers.arxiv_2502_15106.theorem_1_1_existence`: Theorem 1.1, extracting a
  subsequence `(u_{ψ(k)})_k`, spatial shifts `(y_k)_k ⊂ ℝ`, and a ground-state weak
  traveling-wave solution `u₀ ∈ G_ω` such that `translateEnergy (y k) (u (ψ k)) → u₀` in `X`.
* `Papers.arxiv_2502_15106.nonempty_groundStateSet`: nonemptiness of `groundStateSet` under
  assumptions (a)–(c) and `|ω| < omegaMax`.

## Source correspondence

* `5-KdV-existence-numerics-R2.tex` (`arXiv:2502.15106`):
  * Theorem 1.1 (`\label{exist}`, lines 356–361; proof lines 764–832):
    `theorem_1_1_existence`.
  * Ground-state set (`\label{ground}`, lines 833–836): `nonempty_groundStateSet`.

## Formalization Notes

None in this module (in lines 803–805 of the proof of Theorem 1.1, applying Fatou's lemma to
`∂_x² u_n` gives the reverse inequality on bounded balls; weak lower semicontinuity of `I_ω`
combined with strong convergence of the nonlinearities `K` and `N` yields `I_ω(u_{n_k}) → I_ω(u₀)`
and hence strong convergence in `X`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2502_15106

/-! ### Helper Bounds for Set Integrals of `H ∘ jet1` and Tail Decay -/

private lemma rpow_add_one_nonneg {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) :
    x ^ (q + 1) = x ^ q * x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [Real.zero_rpow (by linarith), mul_zero]
  · rw [Real.rpow_add hxpos, Real.rpow_one]

private lemma rpow_add_two_nonneg {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) :
    x ^ (q + 2) = x ^ q * x ^ 2 := by
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [Real.zero_rpow (by linarith), zero_pow (by norm_num), mul_zero]
  · rw [Real.rpow_add hxpos, Real.rpow_two]

private lemma integrable_norm_jet1_mul_aux (u v : EnergySpace) :
    Integrable (fun x ↦ ‖jet1 u x‖ * ‖jet1 v x‖) volume := by
  have hu : MemLp (fun x ↦ ‖jet1 u x‖) 2 volume :=
    (memLp_two_iff_integrable_sq (aestronglyMeasurable_jet1 u).norm).mpr (integrable_norm_sq_jet1 u)
  have hv : MemLp (fun x ↦ ‖jet1 v x‖) 2 volume :=
    (memLp_two_iff_integrable_sq (aestronglyMeasurable_jet1 v).norm).mpr (integrable_norm_sq_jet1 v)
  refine (L2.integrable_inner (𝕜 := ℝ) (μ := volume) (hu.toLp _) (hv.toLp _)).congr ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  simp only [RCLike.inner_apply, conj_trivial, hx, hy, mul_comm]

private lemma integrable_H_jet1_aux {H : R4 → ℝ} {q₁ q₂ M₀ : ℝ}
    (hH : ContDiff ℝ 1 H) (hH0 : H 0 = 0) (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hM₀ : 0 < M₀)
    (hH' : ∀ w : R4, ‖fderiv ℝ H w‖ ≤ M₀ * (‖w‖ ^ (q₁ + 1) + ‖w‖ ^ (q₂ + 1)))
    (u : EnergySpace) :
    Integrable (fun x ↦ H (jet1 u x)) volume := by
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq₁₂
  have hmeas : AEStronglyMeasurable (fun x ↦ H (jet1 u x)) volume :=
    (hH.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_jet1 u))
  have hdom : Integrable (fun x ↦ M₀ * (‖jet1 u x‖ ^ (q₂ + 2) + ‖jet1 u x‖ ^ (q₁ + 2))) volume :=
    ((integrable_norm_jet1_rpow hq₂.le u).add (integrable_norm_jet1_rpow hq₁.le u)).const_mul M₀
  refine hdom.mono' hmeas ?_
  filter_upwards with x
  have hbd : ∀ y ∈ closedBall (0 : R4) ‖jet1 u x‖,
      ‖fderiv ℝ H y‖ ≤ M₀ * (‖jet1 u x‖ ^ (q₁ + 1) + ‖jet1 u x‖ ^ (q₂ + 1)) := fun y hy ↦ by
    have hy' : ‖y‖ ≤ ‖jet1 u x‖ := by simpa only [mem_closedBall, dist_zero_right] using hy
    exact (hH' y).trans (mul_le_mul_of_nonneg_left
      (add_le_add (Real.rpow_le_rpow (norm_nonneg y) hy' (by linarith))
        (Real.rpow_le_rpow (norm_nonneg y) hy' (by linarith))) hM₀.le)
  have hmvt := (convex_closedBall (0 : R4) ‖jet1 u x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ hH.differentiable one_ne_zero y) hbd
    (mem_closedBall_self (norm_nonneg _))
    (by simpa only [mem_closedBall, dist_zero_right] using le_rfl)
  rw [hH0, sub_zero, sub_zero] at hmvt
  refine hmvt.trans ?_
  rw [rpow_add_one_nonneg (norm_nonneg _) hq₁, rpow_add_one_nonneg (norm_nonneg _) hq₂,
    rpow_add_two_nonneg (norm_nonneg _) hq₁, rpow_add_two_nonneg (norm_nonneg _) hq₂]
  have hcalc : M₀ * (‖jet1 u x‖ ^ q₁ * ‖jet1 u x‖ + ‖jet1 u x‖ ^ q₂ * ‖jet1 u x‖) * ‖jet1 u x‖ =
      M₀ * (‖jet1 u x‖ ^ q₂ * ‖jet1 u x‖ ^ 2 + ‖jet1 u x‖ ^ q₁ * ‖jet1 u x‖ ^ 2) := by ring
  exact le_of_eq hcalc

private lemma setIntegral_abs_H_jet1_compl_le {H : R4 → ℝ} {q₁ q₂ M₀ C_inf M : ℝ}
    (hH : ContDiff ℝ 1 H) (hH0 : H 0 = 0) (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hM₀ : 0 < M₀)
    (hH' : ∀ w : R4, ‖fderiv ℝ H w‖ ≤ M₀ * (‖w‖ ^ (q₁ + 1) + ‖w‖ ^ (q₂ + 1)))
    (hC_inf : 0 < C_inf) (hjet_inf : ∀ w : EnergySpace, ∀ᵐ x ∂volume, ‖jet1 w x‖ ≤ C_inf * ‖w‖)
    (hM : 0 ≤ M) {u : EnergySpace} (hu : ‖u‖ ≤ M) (R : ℝ) :
    |∫ x in (closedBall (0 : ℝ) R)ᶜ, H (jet1 u x)| ≤
      M₀ * ((C_inf * M) ^ q₁ + (C_inf * M) ^ q₂) *
        ∫ x in (closedBall (0 : ℝ) R)ᶜ, sigmaDensity u x := by
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq₁₂
  set B := C_inf * M
  have hB : 0 ≤ B := mul_nonneg hC_inf.le hM
  set L := M₀ * (B ^ q₁ + B ^ q₂)
  have hL : 0 ≤ L := mul_nonneg hM₀.le (add_nonneg (Real.rpow_nonneg hB _) (Real.rpow_nonneg hB _))
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint_dom : IntegrableOn (fun x ↦ L * sigmaDensity u x) (closedBall (0 : ℝ) R)ᶜ volume :=
    ((integrable_sigmaDensity u).const_mul L).integrableOn
  have hle : ∫ x in (closedBall (0 : ℝ) R)ᶜ, ‖H (jet1 u x)‖ ≤
      ∫ x in (closedBall (0 : ℝ) R)ᶜ, L * sigmaDensity u x := by
    refine setIntegral_mono_ae_restrict
      (integrable_H_jet1_aux hH hH0 hq₁ hq₁₂ hM₀ hH' u).norm.integrableOn hint_dom ?_
    filter_upwards [ae_restrict_of_ae (hjet_inf u)] with x hu_inf
    have hxB : ‖jet1 u x‖ ≤ B :=
      hu_inf.trans (mul_le_mul_of_nonneg_left hu hC_inf.le)
    have hbd : ∀ y ∈ closedBall (0 : R4) ‖jet1 u x‖,
        ‖fderiv ℝ H y‖ ≤ L * ‖jet1 u x‖ := fun y hy ↦ by
      have hy' : ‖y‖ ≤ ‖jet1 u x‖ := by simpa only [mem_closedBall, dist_zero_right] using hy
      have hyB : ‖y‖ ≤ B := hy'.trans hxB
      refine (hH' y).trans ?_
      rw [rpow_add_one_nonneg (norm_nonneg y) hq₁, rpow_add_one_nonneg (norm_nonneg y) hq₂]
      calc M₀ * (‖y‖ ^ q₁ * ‖y‖ + ‖y‖ ^ q₂ * ‖y‖) = M₀ * (‖y‖ ^ q₁ + ‖y‖ ^ q₂) * ‖y‖ := by ring
        _ ≤ L * ‖jet1 u x‖ := mul_le_mul (mul_le_mul_of_nonneg_left
            (add_le_add (Real.rpow_le_rpow (norm_nonneg y) hyB hq₁.le)
              (Real.rpow_le_rpow (norm_nonneg y) hyB hq₂.le)) hM₀.le) hy' (norm_nonneg y) hL
    have hmvt := (convex_closedBall (0 : R4) ‖jet1 u x‖).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hH.differentiable one_ne_zero y) hbd
      (mem_closedBall_self (norm_nonneg _))
      (by simpa only [mem_closedBall, dist_zero_right] using le_rfl)
    rw [hH0, sub_zero, sub_zero] at hmvt
    calc ‖H (jet1 u x)‖ ≤ L * ‖jet1 u x‖ * ‖jet1 u x‖ := hmvt
      _ = L * ‖jet1 u x‖ ^ 2 := by ring
      _ ≤ L * sigmaDensity u x := mul_le_mul_of_nonneg_left (by
          rw [norm_sq_jet1, sigmaDensity_def]
          nlinarith [sq_nonneg (h2SecondDerivL u.fst x), sq_nonneg (h2SecondDerivL u.snd x)]) hL
  refine hle.trans ?_
  rw [integral_const_mul]

private lemma setIntegral_norm_jet1_mul_le_closedBall (a b : EnergySpace) (R : ℝ) :
    ∫ x in closedBall (0 : ℝ) R, ‖jet1 a x‖ * ‖jet1 b x‖ ≤
      (‖a‖ + 1) * Real.sqrt (∫ x in closedBall (0 : ℝ) R, ‖jet1 b x‖ ^ 2) := by
  set B := ∫ x in closedBall (0 : ℝ) R, ‖jet1 b x‖ ^ 2
  have hB_nn : 0 ≤ B := setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ sq_nonneg _
  have hA_le : ∫ x in closedBall (0 : ℝ) R, ‖jet1 a x‖ ^ 2 ≤ (‖a‖ + 1) ^ 2 := by
    have h1 : ∫ x in closedBall (0 : ℝ) R, ‖jet1 a x‖ ^ 2 ≤ ∫ x, ‖jet1 a x‖ ^ 2 :=
      setIntegral_le_integral (integrable_norm_sq_jet1 a)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have h2 : ∫ x, ‖jet1 a x‖ ^ 2 ≤ ‖a‖ ^ 2 := integral_norm_sq_jet1_le a
    nlinarith [norm_nonneg a]
  rcases hB_nn.eq_or_lt with hB0 | hBpos
  · have hae_sq : (fun x ↦ ‖jet1 b x‖ ^ 2) =ᵐ[volume.restrict (closedBall (0 : ℝ) R)] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (integrable_norm_sq_jet1 b).integrableOn).mp hB0.symm
    have hzero : ∫ x in closedBall (0 : ℝ) R, ‖jet1 a x‖ * ‖jet1 b x‖ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae_sq] with x hx
      have hb0 : ‖jet1 b x‖ = 0 := sq_eq_zero_iff.mp hx
      simp [hb0]
    rw [hzero, ← hB0, Real.sqrt_zero, mul_zero]
  · set s := Real.sqrt B
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hBpos
    have hs_sq : s ^ 2 = B := Real.sq_sqrt hB_nn
    set t := s / (‖a‖ + 1)
    have ht_pos : 0 < t := div_pos hs_pos (by positivity)
    have hpt : ∀ x : ℝ,
        2 * (‖jet1 a x‖ * ‖jet1 b x‖) ≤ t * ‖jet1 a x‖ ^ 2 + t⁻¹ * ‖jet1 b x‖ ^ 2 := fun x ↦ by
      have hsq : 0 ≤ (Real.sqrt t * ‖jet1 a x‖ - Real.sqrt t⁻¹ * ‖jet1 b x‖) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
      have h2 : Real.sqrt t⁻¹ ^ 2 = t⁻¹ := Real.sq_sqrt (inv_nonneg.mpr ht_pos.le)
      have h3 : Real.sqrt t * Real.sqrt t⁻¹ = 1 := by
        rw [← Real.sqrt_mul ht_pos.le, mul_inv_cancel₀ ht_pos.ne', Real.sqrt_one]
      have hexp : (Real.sqrt t * ‖jet1 a x‖ - Real.sqrt t⁻¹ * ‖jet1 b x‖) ^ 2 =
          Real.sqrt t ^ 2 * ‖jet1 a x‖ ^ 2 -
            2 * (Real.sqrt t * Real.sqrt t⁻¹) * (‖jet1 a x‖ * ‖jet1 b x‖) +
            Real.sqrt t⁻¹ ^ 2 * ‖jet1 b x‖ ^ 2 := by ring
      rw [hexp, h1, h2, h3] at hsq
      linarith
    have hint_lhs : IntegrableOn (fun x ↦ 2 * (‖jet1 a x‖ * ‖jet1 b x‖))
        (closedBall (0 : ℝ) R) volume :=
      ((integrable_norm_jet1_mul_aux a b).const_mul 2).integrableOn
    have hint_rhs : IntegrableOn (fun x ↦ t * ‖jet1 a x‖ ^ 2 + t⁻¹ * ‖jet1 b x‖ ^ 2)
        (closedBall (0 : ℝ) R) volume :=
      (((integrable_norm_sq_jet1 a).const_mul t).add
        ((integrable_norm_sq_jet1 b).const_mul t⁻¹)).integrableOn
    have hint_le : 2 * ∫ x in closedBall (0 : ℝ) R, ‖jet1 a x‖ * ‖jet1 b x‖ ≤
        t * (∫ x in closedBall (0 : ℝ) R, ‖jet1 a x‖ ^ 2) +
          t⁻¹ * (∫ x in closedBall (0 : ℝ) R, ‖jet1 b x‖ ^ 2) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (((integrable_norm_sq_jet1 a).const_mul t).integrableOn)
          (((integrable_norm_sq_jet1 b).const_mul t⁻¹).integrableOn)]
      exact setIntegral_mono_on hint_lhs hint_rhs measurableSet_closedBall fun x _ ↦ hpt x
    have hmul1 : t * (∫ x in closedBall (0 : ℝ) R, ‖jet1 a x‖ ^ 2) ≤ (‖a‖ + 1) * s := by
      calc t * (∫ x in closedBall (0 : ℝ) R, ‖jet1 a x‖ ^ 2)
          ≤ t * (‖a‖ + 1) ^ 2 := mul_le_mul_of_nonneg_left hA_le ht_pos.le
        _ = (‖a‖ + 1) * s := by
          dsimp only [t]; field_simp [show (‖a‖ + 1 : ℝ) ≠ 0 by positivity]
    have hmul2 : t⁻¹ * B = (‖a‖ + 1) * s := by
      rw [← hs_sq]; dsimp only [t]; field_simp [hs_pos.ne', show (‖a‖ + 1 : ℝ) ≠ 0 by positivity]
    linarith

private lemma setIntegral_abs_H_jet1_sub_closedBall_le {H : R4 → ℝ} {q₁ q₂ M₀ C_inf M : ℝ}
    (hH : ContDiff ℝ 1 H) (hH0 : H 0 = 0) (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hM₀ : 0 < M₀)
    (hH' : ∀ w : R4, ‖fderiv ℝ H w‖ ≤ M₀ * (‖w‖ ^ (q₁ + 1) + ‖w‖ ^ (q₂ + 1)))
    (hC_inf : 0 < C_inf) (hjet_inf : ∀ w : EnergySpace, ∀ᵐ x ∂volume, ‖jet1 w x‖ ≤ C_inf * ‖w‖)
    (hM : 0 ≤ M) {u v : EnergySpace} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) (R : ℝ) :
    |(∫ x in closedBall (0 : ℝ) R, H (jet1 u x)) - ∫ x in closedBall (0 : ℝ) R, H (jet1 v x)| ≤
      M₀ * ((C_inf * M) ^ q₁ + (C_inf * M) ^ q₂) * (2 * (M + 1)) *
        Real.sqrt (∫ x in closedBall (0 : ℝ) R, ‖jet1 (u - v) x‖ ^ 2) := by
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq₁₂
  set B := C_inf * M
  have hB : 0 ≤ B := mul_nonneg hC_inf.le hM
  set L := M₀ * (B ^ q₁ + B ^ q₂)
  have hL : 0 ≤ L := mul_nonneg hM₀.le (add_nonneg (Real.rpow_nonneg hB _) (Real.rpow_nonneg hB _))
  rw [← integral_sub (integrable_H_jet1_aux hH hH0 hq₁ hq₁₂ hM₀ hH' u).integrableOn
    (integrable_H_jet1_aux hH hH0 hq₁ hq₁₂ hM₀ hH' v).integrableOn, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint_dom : IntegrableOn
      (fun x ↦ L * (‖jet1 u x‖ * ‖jet1 (u - v) x‖ + ‖jet1 v x‖ * ‖jet1 (u - v) x‖))
      (closedBall (0 : ℝ) R) volume :=
    (((integrable_norm_jet1_mul_aux u (u - v)).add
      (integrable_norm_jet1_mul_aux v (u - v))).const_mul L).integrableOn
  have hle : ∫ x in closedBall (0 : ℝ) R, ‖H (jet1 u x) - H (jet1 v x)‖ ≤
      ∫ x in closedBall (0 : ℝ) R,
        L * (‖jet1 u x‖ * ‖jet1 (u - v) x‖ + ‖jet1 v x‖ * ‖jet1 (u - v) x‖) := by
    refine setIntegral_mono_ae_restrict
      ((integrable_H_jet1_aux hH hH0 hq₁ hq₁₂ hM₀ hH' u).sub
        (integrable_H_jet1_aux hH hH0 hq₁ hq₁₂ hM₀ hH' v)).norm.integrableOn hint_dom ?_
    filter_upwards [ae_restrict_of_ae (hjet_inf u),
      ae_restrict_of_ae (hjet_inf v),
      ae_restrict_of_ae (jet1_sub_ae u v)] with x hu_inf hv_inf hsub
    set r := max ‖jet1 u x‖ ‖jet1 v x‖
    have hrB : r ≤ B := max_le
      (hu_inf.trans (mul_le_mul_of_nonneg_left hu hC_inf.le))
      (hv_inf.trans (mul_le_mul_of_nonneg_left hv hC_inf.le))
    have hbd : ∀ y ∈ closedBall (0 : R4) r,
        ‖fderiv ℝ H y‖ ≤ L * (‖jet1 u x‖ + ‖jet1 v x‖) := fun y hy ↦ by
      have hyr : ‖y‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hy
      have hyB : ‖y‖ ≤ B := hyr.trans hrB
      have hysum : ‖y‖ ≤ ‖jet1 u x‖ + ‖jet1 v x‖ := hyr.trans (max_le
        (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))
      refine (hH' y).trans ?_
      rw [rpow_add_one_nonneg (norm_nonneg y) hq₁, rpow_add_one_nonneg (norm_nonneg y) hq₂]
      calc M₀ * (‖y‖ ^ q₁ * ‖y‖ + ‖y‖ ^ q₂ * ‖y‖) = M₀ * (‖y‖ ^ q₁ + ‖y‖ ^ q₂) * ‖y‖ := by ring
        _ ≤ L * (‖jet1 u x‖ + ‖jet1 v x‖) := mul_le_mul (mul_le_mul_of_nonneg_left
            (add_le_add (Real.rpow_le_rpow (norm_nonneg y) hyB hq₁.le)
              (Real.rpow_le_rpow (norm_nonneg y) hyB hq₂.le)) hM₀.le) hysum (norm_nonneg y) hL
    have hmvt := (convex_closedBall (0 : R4) r).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hH.differentiable one_ne_zero y) hbd
      (by simpa only [mem_closedBall, dist_zero_right] using le_max_right _ _)
      (by simpa only [mem_closedBall, dist_zero_right] using le_max_left _ _)
    rw [← hsub] at hmvt
    exact hmvt.trans_eq (by ring)
  refine hle.trans ?_
  rw [integral_const_mul, integral_add (integrable_norm_jet1_mul_aux u (u - v)).integrableOn
    (integrable_norm_jet1_mul_aux v (u - v)).integrableOn]
  have hsum : (∫ x in closedBall (0 : ℝ) R, ‖jet1 u x‖ * ‖jet1 (u - v) x‖) +
      ∫ x in closedBall (0 : ℝ) R, ‖jet1 v x‖ * ‖jet1 (u - v) x‖ ≤
      2 * (M + 1) * Real.sqrt (∫ x in closedBall (0 : ℝ) R, ‖jet1 (u - v) x‖ ^ 2) := by
    have h1 := setIntegral_norm_jet1_mul_le_closedBall u (u - v) R
    have h2 := setIntegral_norm_jet1_mul_le_closedBall v (u - v) R
    nlinarith [Real.sqrt_nonneg (∫ x in closedBall (0 : ℝ) R, ‖jet1 (u - v) x‖ ^ 2)]
  calc L * ((∫ x in closedBall (0 : ℝ) R, ‖jet1 u x‖ * ‖jet1 (u - v) x‖) +
        ∫ x in closedBall (0 : ℝ) R, ‖jet1 v x‖ * ‖jet1 (u - v) x‖)
      ≤ L * (2 * (M + 1) * Real.sqrt (∫ x in closedBall (0 : ℝ) R, ‖jet1 (u - v) x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum hL
    _ = L * (2 * (M + 1)) * Real.sqrt (∫ x in closedBall (0 : ℝ) R, ‖jet1 (u - v) x‖ ^ 2) := by
        ring

private lemma tendsto_setIntegral_sigmaDensity_compl (u : EnergySpace) :
    Tendsto (fun R : ℝ ↦ ∫ x in (closedBall (0 : ℝ) R)ᶜ, sigmaDensity u x) atTop (𝓝 0) := by
  have hint := integrable_sigmaDensity u
  have hball : Tendsto (fun n : ℕ ↦ ∫ x in closedBall (0 : ℝ) (n : ℝ), sigmaDensity u x)
      atTop (𝓝 (∫ x, sigmaDensity u x)) := by
    have hmono : Monotone (fun n : ℕ ↦ closedBall (0 : ℝ) (n : ℝ)) := fun n m hnm ↦
      closedBall_subset_closedBall (Nat.cast_le.mpr hnm)
    have hunion : (⋃ n : ℕ, closedBall (0 : ℝ) (n : ℝ)) = univ := iUnion_closedBall_nat 0
    simpa only [hunion, Measure.restrict_univ] using tendsto_setIntegral_of_monotone
      (fun _ ↦ measurableSet_closedBall) hmono (hunion ▸ hint.integrableOn)
  have hcompl_nat : Tendsto
      (fun n : ℕ ↦ ∫ x in (closedBall (0 : ℝ) (n : ℝ))ᶜ, sigmaDensity u x) atTop (𝓝 0) := by
    have hsub := tendsto_const_nhds (x := ∫ x, sigmaDensity u x) |>.sub hball
    rw [sub_self] at hsub
    refine hsub.congr fun n ↦ ?_
    have hadd := integral_add_compl (s := closedBall (0 : ℝ) (n : ℝ)) measurableSet_closedBall hint
    linarith
  refine tendsto_order.2 ⟨fun a ha ↦ eventually_atTop.2 ⟨0, fun R _ ↦
    ha.trans_le (setIntegral_nonneg measurableSet_closedBall.compl fun _ _ ↦
      sigmaDensity_nonneg u _)⟩, fun b hb ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hcompl_nat.eventually (Iio_mem_nhds hb))
  refine eventually_atTop.2 ⟨(N : ℝ), fun R hR ↦ ?_⟩
  have hsub : (closedBall (0 : ℝ) R)ᶜ ⊆ (closedBall (0 : ℝ) (N : ℝ))ᶜ :=
    compl_subset_compl.mpr (closedBall_subset_closedBall hR)
  have hle : ∫ x in (closedBall (0 : ℝ) R)ᶜ, sigmaDensity u x ≤
      ∫ x in (closedBall (0 : ℝ) (N : ℝ))ᶜ, sigmaDensity u x :=
    setIntegral_mono_set hint.integrableOn
      (Eventually.of_forall (sigmaDensity_nonneg u)) (Eventually.of_forall hsub)
  exact hle.trans_lt (hN N le_rfl)

private lemma tendsto_potential_of_weak_and_tight {H : R4 → ℝ} {q₁ q₂ M₀ M : ℝ}
    (hH : ContDiff ℝ 1 H) (hH0 : H 0 = 0) (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hM₀ : 0 < M₀)
    (hH' : ∀ w : R4, ‖fderiv ℝ H w‖ ≤ M₀ * (‖w‖ ^ (q₁ + 1) + ‖w‖ ^ (q₂ + 1)))
    (hM : 0 ≤ M) {w : ℕ → EnergySpace} {u₀ : EnergySpace}
    (hw_bdd : ∀ m, ‖w m‖ ≤ M) (hu₀_bdd : ‖u₀‖ ≤ M)
    (hw_weak : Tendsto (fun m ↦ toWeakSpace ℝ EnergySpace (w m)) atTop
      (𝓝 (toWeakSpace ℝ EnergySpace u₀)))
    (htight : ∀ η > 0, ∃ R > 0, ∀ m : ℕ,
      ∫ x in (closedBall (0 : ℝ) R)ᶜ, sigmaDensity (w m) x ≤ η) :
    Tendsto (fun m ↦ ∫ x, H (jet1 (w m) x)) atTop (𝓝 (∫ x, H (jet1 u₀ x))) := by
  obtain ⟨C_inf, hC_inf, hjet_inf⟩ := exists_jet1_linfty_const
  rw [Metric.tendsto_atTop]
  intro ε hε
  set B := C_inf * M
  have hB : 0 ≤ B := mul_nonneg hC_inf.le hM
  set L := M₀ * (B ^ q₁ + B ^ q₂)
  have hL : 0 ≤ L := mul_nonneg hM₀.le (add_nonneg (Real.rpow_nonneg hB _) (Real.rpow_nonneg hB _))
  set η := (ε / 4) / (L + 1)
  have hη : 0 < η := div_pos (by linarith) (by linarith)
  obtain ⟨R₁, hR₁, htail_w⟩ := htight η hη
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1
    ((tendsto_setIntegral_sigmaDensity_compl u₀).eventually (Iic_mem_nhds hη))
  set R := max R₁ (max R₂ 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  have hR_ge₁ : R₁ ≤ R := le_max_left _ _
  have hR_ge₂ : R₂ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have htail_u₀ : ∫ x in (closedBall (0 : ℝ) R)ᶜ, sigmaDensity u₀ x ≤ η := by
    have hsub : (closedBall (0 : ℝ) R)ᶜ ⊆ (closedBall (0 : ℝ) R₂)ᶜ :=
      compl_subset_compl.mpr (closedBall_subset_closedBall hR_ge₂)
    exact (setIntegral_mono_set (integrable_sigmaDensity u₀).integrableOn
      (Eventually.of_forall (sigmaDensity_nonneg u₀)) (Eventually.of_forall hsub)).trans
      (hR₂ R₂ le_rfl)
  have htail_w_R : ∀ m : ℕ,
      ∫ x in (closedBall (0 : ℝ) R)ᶜ, sigmaDensity (w m) x ≤ η := fun m ↦ by
    have hsub : (closedBall (0 : ℝ) R)ᶜ ⊆ (closedBall (0 : ℝ) R₁)ᶜ :=
      compl_subset_compl.mpr (closedBall_subset_closedBall hR_ge₁)
    exact (setIntegral_mono_set (integrable_sigmaDensity (w m)).integrableOn
      (Eventually.of_forall (sigmaDensity_nonneg (w m))) (Eventually.of_forall hsub)).trans
      (htail_w m)
  set K_ball := L * (2 * (M + 1))
  have hKb : 0 ≤ K_ball := mul_nonneg hL (by linarith)
  set δ := ((ε / 4) / (K_ball + 1)) ^ 2
  have hδ : 0 < δ := sq_pos_of_pos (div_pos (by linarith) (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_setIntegral_jet1_sub_of_tendsto_weak hw_weak R hR_pos).eventually (Iio_mem_nhds hδ))
  refine ⟨N, fun m hm ↦ ?_⟩
  have hrel := hN m hm
  rw [Real.dist_eq]
  have hsplit_w : ∫ x, H (jet1 (w m) x) =
      (∫ x in closedBall (0 : ℝ) R, H (jet1 (w m) x)) +
        ∫ x in (closedBall (0 : ℝ) R)ᶜ, H (jet1 (w m) x) :=
    (integral_add_compl measurableSet_closedBall
      (integrable_H_jet1_aux hH hH0 hq₁ hq₁₂ hM₀ hH' (w m))).symm
  have hsplit_u : ∫ x, H (jet1 u₀ x) =
      (∫ x in closedBall (0 : ℝ) R, H (jet1 u₀ x)) +
        ∫ x in (closedBall (0 : ℝ) R)ᶜ, H (jet1 u₀ x) :=
    (integral_add_compl measurableSet_closedBall
      (integrable_H_jet1_aux hH hH0 hq₁ hq₁₂ hM₀ hH' u₀)).symm
  have hball_diff : |(∫ x in closedBall (0 : ℝ) R, H (jet1 (w m) x)) -
      ∫ x in closedBall (0 : ℝ) R, H (jet1 u₀ x)| ≤ ε / 4 := by
    have h1 := setIntegral_abs_H_jet1_sub_closedBall_le hH hH0 hq₁ hq₁₂ hM₀ hH' hC_inf hjet_inf hM
      (hw_bdd m) hu₀_bdd R
    have hsqrt : Real.sqrt (∫ x in closedBall (0 : ℝ) R, ‖jet1 (w m - u₀) x‖ ^ 2) ≤
        (ε / 4) / (K_ball + 1) := by
      have hsq : ∫ x in closedBall (0 : ℝ) R, ‖jet1 (w m - u₀) x‖ ^ 2 ≤
          ((ε / 4) / (K_ball + 1)) ^ 2 := hrel.le
      calc Real.sqrt (∫ x in closedBall (0 : ℝ) R, ‖jet1 (w m - u₀) x‖ ^ 2)
          ≤ Real.sqrt (((ε / 4) / (K_ball + 1)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (ε / 4) / (K_ball + 1) := Real.sqrt_sq (div_nonneg (by linarith) (by linarith))
    have h2 : K_ball * Real.sqrt (∫ x in closedBall (0 : ℝ) R, ‖jet1 (w m - u₀) x‖ ^ 2) ≤
        K_ball * ((ε / 4) / (K_ball + 1)) := mul_le_mul_of_nonneg_left hsqrt hKb
    have h3 : K_ball * ((ε / 4) / (K_ball + 1)) ≤ ε / 4 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    exact h1.trans (h2.trans h3)
  have hcompl_w : |∫ x in (closedBall (0 : ℝ) R)ᶜ, H (jet1 (w m) x)| ≤ ε / 4 := by
    have h1 := setIntegral_abs_H_jet1_compl_le hH hH0 hq₁ hq₁₂ hM₀ hH' hC_inf hjet_inf hM
      (hw_bdd m) R
    have h2 : L * ∫ x in (closedBall (0 : ℝ) R)ᶜ, sigmaDensity (w m) x ≤ L * η :=
      mul_le_mul_of_nonneg_left (htail_w_R m) hL
    have h3 : L * η ≤ ε / 4 := by
      dsimp only [η]; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    exact h1.trans (h2.trans h3)
  have hcompl_u : |∫ x in (closedBall (0 : ℝ) R)ᶜ, H (jet1 u₀ x)| ≤ ε / 4 := by
    have h1 := setIntegral_abs_H_jet1_compl_le hH hH0 hq₁ hq₁₂ hM₀ hH' hC_inf hjet_inf hM
      hu₀_bdd R
    have h2 : L * ∫ x in (closedBall (0 : ℝ) R)ᶜ, sigmaDensity u₀ x ≤ L * η :=
      mul_le_mul_of_nonneg_left htail_u₀ hL
    have h3 : L * η ≤ ε / 4 := by
      dsimp only [η]; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    exact h1.trans (h2.trans h3)
  rw [hsplit_w, hsplit_u]
  have habs_eq : ((∫ x in closedBall (0 : ℝ) R, H (jet1 (w m) x)) +
      ∫ x in (closedBall (0 : ℝ) R)ᶜ, H (jet1 (w m) x)) -
      ((∫ x in closedBall (0 : ℝ) R, H (jet1 u₀ x)) +
        ∫ x in (closedBall (0 : ℝ) R)ᶜ, H (jet1 u₀ x)) =
      ((∫ x in closedBall (0 : ℝ) R, H (jet1 (w m) x)) -
        ∫ x in closedBall (0 : ℝ) R, H (jet1 u₀ x)) +
      ((∫ x in (closedBall (0 : ℝ) R)ᶜ, H (jet1 (w m) x)) -
        ∫ x in (closedBall (0 : ℝ) R)ᶜ, H (jet1 u₀ x)) := by ring
  rw [habs_eq]
  have htri1 := abs_add_le
    ((∫ x in closedBall (0 : ℝ) R, H (jet1 (w m) x)) -
      ∫ x in closedBall (0 : ℝ) R, H (jet1 u₀ x))
    ((∫ x in (closedBall (0 : ℝ) R)ᶜ, H (jet1 (w m) x)) -
      ∫ x in (closedBall (0 : ℝ) R)ᶜ, H (jet1 u₀ x))
  have htri2 := abs_sub
    (∫ x in (closedBall (0 : ℝ) R)ᶜ, H (jet1 (w m) x))
    (∫ x in (closedBall (0 : ℝ) R)ᶜ, H (jet1 u₀ x))
  linarith

/-! ### Theorem 1.1: Existence of Ground-State Traveling Waves -/

/-- **Theorem 1.1 (`\label{exist}`, lines 356–361 and 764–832)**: given `|ω| < omegaMax`,
assumptions (a)–(c), and any minimizing sequence `(u_n)_n` for `S(ω)`, there exist a strictly
increasing subsequence `ψ : ℕ → ℕ`, spatial shifts `y : ℕ → ℝ`, and a ground-state weak
traveling-wave solution `u₀ ∈ G_ω` such that `translateEnergy (y k) (u (ψ k)) → u₀` in `X`. -/
theorem theorem_1_1_existence
    {a b c a₂ b₂ c₂ ω : ℝ} {F : R4 → ℝ} {p q₁ q₂ C : ℝ}
    (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    (hFc : ∃ u : EnergySpace, 0 < K F u)
    {u : ℕ → EnergySpace} (hmin : IsMinimizingSeq a b c a₂ b₂ c₂ ω F u) :
    ∃ (ψ : ℕ → ℕ) (y : ℕ → ℝ) (u₀ : EnergySpace),
      StrictMono ψ ∧
      u₀ ∈ groundStateSet a b c a₂ b₂ c₂ ω F ∧
      IsWeakTravelingWave a b c a₂ b₂ c₂ ω F u₀ ∧
      Tendsto (fun k ↦ translateEnergy (y k) (u (ψ k))) atTop (𝓝 u₀) := by
  have hp2 : (0 : ℝ) < p + 2 := by linarith
  have hcp : (0 : ℝ) < p / (2 * (p + 2)) := by positivity
  set M₁ := coercivityConstM1 a b c a₂ b₂ c₂ ω
  have hM₁ : 0 < M₁ := coercivityConstM1_pos hb hb₂ hω
  obtain ⟨hu_mem, hJ_lim⟩ := (isMinimizingSeq_def _ _ _ _ _ _ _ _ _).mp hmin
  obtain ⟨M', hM'_pos, hbdd⟩ := (lemma_2_6_bdd_Iω hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hmin).2
  obtain ⟨L, φ₁, hL_pos, hφ₁, hI_lim₁⟩ :=
    lemma_2_6_exists_subseq_Iω_tendsto hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hmin
  let ν : ℕ → Measure ℝ := fun k ↦ energyMeasure a b c a₂ b₂ c₂ ω (u (φ₁ k))
  have hν_fin : ∀ k, IsFiniteMeasure (ν k) := fun k ↦
    isFiniteMeasure_energyMeasure a b c a₂ b₂ c₂ ω (u (φ₁ k))
  have hν_mass : Tendsto (fun k ↦ (ν k univ).toReal) atTop (𝓝 L) :=
    hI_lim₁.congr fun k ↦ (energyMeasure_univ_toReal hb hb₂ hω (u (φ₁ k))).symm
  obtain ⟨φ₂, hφ₂, htrich⟩ :=
    lions_concentration_compactness_trichotomy hν_fin hL_pos hν_mass
  have hφ₁₂ : StrictMono (φ₁ ∘ φ₂) := hφ₁.comp hφ₂
  have hcomp : ∃ x : ℕ → ℝ, ∀ γ > 0, ∃ R > 0, ∀ k : ℕ,
      (ν (φ₂ k) univ).toReal - γ ≤ (ν (φ₂ k) (closedBall (x k) R)).toReal := by
    rcases htrich with hcomp | hvan | hdich
    · exact hcomp
    · exfalso
      exact lemma_2_7_no_vanishing hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hmin hφ₁₂ hvan
    · exfalso
      exact lemma_2_9_no_dichotomy hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hmin hφ₁₂
        hL_pos ((hI_lim₁.comp hφ₂.tendsto_atTop).congr fun _ ↦ rfl) hdich
  obtain ⟨x, hcomp⟩ := hcomp
  let w_seq : ℕ → EnergySpace := fun k ↦ translateEnergy (x k) (u (φ₁ (φ₂ k)))
  have hw_seq_bdd : ∀ k, ‖w_seq k‖ ≤ M' := fun k ↦ by
    dsimp only [w_seq]
    rw [norm_translateEnergy]
    exact hbdd (φ₁ (φ₂ k))
  obtain ⟨u₀, φ₃, hφ₃, hw_weak⟩ := exists_subseq_tendsto_weak_energySpace hw_seq_bdd
  let ψ : ℕ → ℕ := (φ₁ ∘ φ₂) ∘ φ₃
  have hψ : StrictMono ψ := hφ₁₂.comp hφ₃
  let y : ℕ → ℝ := fun m ↦ x (φ₃ m)
  let w : ℕ → EnergySpace := fun m ↦ translateEnergy (y m) (u (ψ m))
  have hI_w : Tendsto (fun m ↦ Iω a b c a₂ b₂ c₂ ω (w m)) atTop (𝓝 L) :=
    (hI_lim₁.comp (hφ₂.comp hφ₃).tendsto_atTop).congr fun m ↦ by
      dsimp only [w, ψ, y, Function.comp_apply]
      rw [Iω_translateEnergy]
  have hJ_w : Tendsto (fun m ↦ Jω a b c a₂ b₂ c₂ ω F (w m)) atTop (𝓝 (Sω a b c a₂ b₂ c₂ ω F)) :=
    (hJ_lim.comp hψ.tendsto_atTop).congr fun m ↦
      (Jω_translateEnergy a b c a₂ b₂ c₂ ω F (y m) (u (ψ m))).symm
  have hP_w : ∀ m, Pω a b c a₂ b₂ c₂ ω F (w m) = 0 := fun m ↦ by
    rw [Pω_translateEnergy]
    exact (mem_constraintManifold_iff _ _ _ _ _ _ _ _ _).mp (hu_mem (ψ m)).1
  have hN_w : Tendsto (fun m ↦ N F (w m)) atTop (𝓝 L) :=
    hI_w.congr fun m ↦ by
      have hm := hP_w m
      rw [Pω_def] at hm
      linarith
  have hIu₀_le_L : Iω a b c a₂ b₂ c₂ ω u₀ ≤ L :=
    Iω_le_liminf_of_tendsto_weak (fun z ↦ (lemma_2_3_i hb hb₂ hω z).1) hw_weak hI_w
  set B_norm := max M' (Real.sqrt (L / M₁) + 1)
  have hB_pos : 0 < B_norm := lt_of_lt_of_le hM'_pos (le_max_left _ _)
  have hw_B : ∀ m, ‖w m‖ ≤ B_norm := fun m ↦ (hw_seq_bdd (φ₃ m)).trans (le_max_left _ _)
  have hu₀_B : ‖u₀‖ ≤ B_norm := by
    have hcoerc : M₁ * ‖u₀‖ ^ 2 ≤ Iω a b c a₂ b₂ c₂ ω u₀ :=
      (lemma_2_3_i hb hb₂ hω u₀).2.1
    have hsq : ‖u₀‖ ^ 2 ≤ L / M₁ := (le_div_iff₀' hM₁).mpr (hcoerc.trans hIu₀_le_L)
    have hrt : ‖u₀‖ ≤ Real.sqrt (L / M₁) :=
      Real.sqrt_sq (norm_nonneg u₀) ▸ Real.sqrt_le_sqrt hsq
    exact (by linarith : ‖u₀‖ ≤ Real.sqrt (L / M₁) + 1).trans (le_max_right _ _)
  have htight : ∀ η > 0, ∃ R > 0, ∀ m : ℕ,
      ∫ x in (closedBall (0 : ℝ) R)ᶜ, sigmaDensity (w m) x ≤ η := by
    intro η hη
    set γ := M₁ * η
    have hγ : 0 < γ := mul_pos hM₁ hη
    obtain ⟨R, hR, hcap⟩ := hcomp γ hγ
    refine ⟨R, hR, fun m ↦ ?_⟩
    have huniv : (ν (φ₂ (φ₃ m)) univ).toReal = Iω a b c a₂ b₂ c₂ ω (w m) := by
      dsimp only [ν, w, ψ, y, Function.comp_apply]
      rw [energyMeasure_univ_toReal hb hb₂ hω, Iω_translateEnergy]
    have hball : (ν (φ₂ (φ₃ m)) (closedBall (y m) R)).toReal =
        ∫ x in closedBall (0 : ℝ) R, rhoDensity a b c a₂ b₂ c₂ ω (w m) x := by
      dsimp only [ν, w, ψ, y, Function.comp_apply]
      rw [energyMeasure_apply_toReal hb hb₂ hω _ measurableSet_closedBall,
        setIntegral_rhoDensity_translateEnergy_closedBall]
    have hcap_m := hcap (φ₃ m)
    rw [huniv, hball] at hcap_m
    have hsplit := integral_add_compl (s := closedBall (0 : ℝ) R) measurableSet_closedBall
      (integrable_rhoDensity a b c a₂ b₂ c₂ ω (w m))
    rw [← Iω_eq_integral_rhoDensity] at hsplit
    have hcompl_rho : ∫ x in (closedBall (0 : ℝ) R)ᶜ, rhoDensity a b c a₂ b₂ c₂ ω (w m) x ≤ γ := by
      linarith
    have hcompl_sig : M₁ * ∫ x in (closedBall (0 : ℝ) R)ᶜ, sigmaDensity (w m) x ≤
        ∫ x in (closedBall (0 : ℝ) R)ᶜ, rhoDensity a b c a₂ b₂ c₂ ω (w m) x := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on ((integrable_sigmaDensity (w m)).const_mul M₁).integrableOn
        (integrable_rhoDensity a b c a₂ b₂ c₂ ω (w m)).integrableOn measurableSet_closedBall.compl
        fun x _ ↦ rhoDensity_ge_M1_mul_sigmaDensity hb.le hb₂.le (w m) x
    have hmul_le : M₁ * ∫ x in (closedBall (0 : ℝ) R)ᶜ, sigmaDensity (w m) x ≤ M₁ * η :=
      hcompl_sig.trans hcompl_rho
    exact le_of_mul_le_mul_left hmul_le hM₁
  have hf0 := fderiv_zero_eq_zero_of_assumptions hF hp hFa hq₁ hq₁₂ hC hFb
  have hK_lim : Tendsto (fun m ↦ K F (w m)) atTop (𝓝 (K F u₀)) := by
    have heq : ∀ z : EnergySpace, K F z = ∫ x, F (jet1 z x) := K_def F
    simp_rw [heq]
    exact tendsto_potential_of_weak_and_tight (hF.of_le (by norm_num)) hF0 hq₁ hq₁₂ hC
      (norm_fderiv_le_of_hessian_bound hF hf0 hq₁ hq₁₂ hC hFb)
      hB_pos.le hw_B hu₀_B hw_weak htight
  have hN_lim : Tendsto (fun m ↦ N F (w m)) atTop (𝓝 (N F u₀)) := by
    have heq : ∀ z : EnergySpace, N F z = ∫ x, radialDeriv F (jet1 z x) := N_def F
    simp_rw [heq]
    exact tendsto_potential_of_weak_and_tight (contDiff_one_radialDeriv hF) (radialDeriv_zero F)
      hq₁ hq₁₂ (by linarith : 0 < 2 * C)
      (norm_fderiv_radialDeriv_le_of_hessian_bound hF hf0 hq₁ hq₁₂ hC hFb)
      hB_pos.le hw_B hu₀_B hw_weak htight
  have hNu₀_eq : N F u₀ = L := tendsto_nhds_unique hN_lim hN_w
  have hu₀_ne : u₀ ≠ 0 := by
    rintro rfl
    rw [N_zero] at hNu₀_eq
    linarith
  have hPu₀_le : Pω a b c a₂ b₂ c₂ ω F u₀ ≤ 0 := by
    rw [Pω_def, hNu₀_eq]
    linarith
  have hJp_w : Tendsto (fun m ↦ Jωp a b c a₂ b₂ c₂ ω F p (w m)) atTop
      (𝓝 (p / (2 * (p + 2)) * L + (1 / (p + 2)) * L - K F u₀)) := by
    have hsplit : ∀ m, Jωp a b c a₂ b₂ c₂ ω F p (w m) =
        p / (2 * (p + 2)) * Iω a b c a₂ b₂ c₂ ω (w m) +
          (1 / (p + 2)) * N F (w m) - K F (w m) := fun m ↦
      Jωp_eq_split hp2.ne' a b c a₂ b₂ c₂ ω F (w m)
    simp_rw [hsplit]
    exact ((hI_w.const_mul _).add (hN_w.const_mul _)).sub hK_lim
  have hS_eq : Sω a b c a₂ b₂ c₂ ω F = p / (2 * (p + 2)) * L + (1 / (p + 2)) * L - K F u₀ :=
    tendsto_nhds_unique
      (hJ_w.congr fun m ↦ (Jωp_eq_Jω_of_Pω_eq_zero (hP_w m)).symm) hJp_w
  have hS_le_Jp : Sω a b c a₂ b₂ c₂ ω F ≤
      p / (2 * (p + 2)) * Iω a b c a₂ b₂ c₂ ω u₀ + (1 / (p + 2)) * L - K F u₀ := by
    have h1 := Sω_le_Jωp_of_Pω_le_zero hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hu₀_ne hPu₀_le
    rw [Jωp_eq_split hp2.ne', hNu₀_eq] at h1
    exact h1
  have hL_le_Iu₀ : L ≤ Iω a b c a₂ b₂ c₂ ω u₀ := by
    have hmul : p / (2 * (p + 2)) * L ≤ p / (2 * (p + 2)) * Iω a b c a₂ b₂ c₂ ω u₀ := by linarith
    exact le_of_mul_le_mul_left hmul hcp
  have hIu₀_eq : Iω a b c a₂ b₂ c₂ ω u₀ = L := le_antisymm hIu₀_le_L hL_le_Iu₀
  have hPu₀_eq : Pω a b c a₂ b₂ c₂ ω F u₀ = 0 := by
    rw [Pω_def, hIu₀_eq, hNu₀_eq, sub_self]
  have hJu₀_eq : Jω a b c a₂ b₂ c₂ ω F u₀ = Sω a b c a₂ b₂ c₂ ω F := by
    rw [← Jωp_eq_Jω_of_Pω_eq_zero (p := p) hPu₀_eq, Jωp_eq_split hp2.ne', hIu₀_eq, hNu₀_eq, hS_eq]
  have hu₀_ground : u₀ ∈ groundStateSet a b c a₂ b₂ c₂ ω F :=
    (mem_groundStateSet_iff _ _ _ _ _ _ _ _ _).mpr ⟨hu₀_ne, hJu₀_eq, hPu₀_eq⟩
  have hu₀_weak : IsWeakTravelingWave a b c a₂ b₂ c₂ ω F u₀ :=
    (theorem_2_5_minimizer_isWeakTravelingWave hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hFc
      hPu₀_eq hJu₀_eq).2
  have hI_diff : Tendsto (fun m ↦ Iω a b c a₂ b₂ c₂ ω (w m - u₀)) atTop (𝓝 0) := by
    have hsub : ∀ m, Iω a b c a₂ b₂ c₂ ω (w m - u₀) =
        Iω a b c a₂ b₂ c₂ ω (w m) - 2 * Bω a b c a₂ b₂ c₂ ω (w m) u₀ +
          Iω a b c a₂ b₂ c₂ ω u₀ := fun m ↦ Iω_sub a b c a₂ b₂ c₂ ω (w m) u₀
    simp_rw [hsub]
    have hB_lim := (tendsto_Bω_of_tendsto_weak a b c a₂ b₂ c₂ ω hw_weak u₀).const_mul 2
    rw [Bω_self, hIu₀_eq] at hB_lim
    have htot := (hI_w.sub hB_lim).add (tendsto_const_nhds (x := Iω a b c a₂ b₂ c₂ ω u₀))
    rw [hIu₀_eq, show L - 2 * L + L = 0 by ring] at htot
    exact htot.congr fun m ↦ by
      dsimp only [w, w_seq, ψ, y, Function.comp_apply]
      rw [hIu₀_eq]
  have hstrong : Tendsto w atTop (𝓝 u₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_lim : Tendsto (fun m ↦ ‖w m - u₀‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun m ↦ (le_div_iff₀' hM₁).mpr (lemma_2_3_i hb hb₂ hω (w m - u₀)).2.1)
        (by simpa only [zero_div] using hI_diff.div_const M₁)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) ?_
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq_lim.sqrt
  exact ⟨ψ, y, u₀, hψ, hu₀_ground, hu₀_weak, hstrong⟩

/-- **Nonemptiness of `groundStateSet`** (`\label{ground}`, lines 833–836): for every
`0 < |ω| < omegaMax`, the ground-state set `G_ω` is nonempty under assumptions (a)–(c). -/
theorem nonempty_groundStateSet
    {a b c a₂ b₂ c₂ ω : ℝ} {F : R4 → ℝ} {p q₁ q₂ C : ℝ}
    (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    (hFc : ∃ u : EnergySpace, 0 < K F u) :
    (groundStateSet a b c a₂ b₂ c₂ ω F).Nonempty := by
  obtain ⟨u, hmin⟩ := exists_isMinimizingSeq hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hFc
  obtain ⟨_, _, u₀, _, hu₀, _, _⟩ :=
    theorem_1_1_existence hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hFc hmin
  exact ⟨u₀, hu₀⟩

/-- Unconditional joint non-vacuity witness for Theorem 1.1, Theorem 2.5,
and Lemmas 2.3–2.9: on the concrete admissible parameters `a = -2`, `b = 2`, `c = -2`,
`a₂ = 20`, `b₂ = 5`, `c₂ = 20`, `ω = 4 / 5` and Example (a) potential `F = F_exA 1 2`, all
standing and local hypotheses hold simultaneously, a minimizing sequence exists, and
`groundStateSet` contains a nontrivial weak traveling-wave solution. -/
theorem theorem_1_1_nonvacuity_witness :
    let a : ℝ := -2
    let b : ℝ := 2
    let c : ℝ := -2
    let a₂ : ℝ := 20
    let b₂ : ℝ := 5
    let c₂ : ℝ := 20
    let ω : ℝ := 4 / 5
    let F : R4 → ℝ := F_exA 1 2
    0 < b ∧ 0 < b₂ ∧ 0 < |ω| ∧ |ω| < omegaMax a b c a₂ b₂ c₂ ∧
      ContDiff ℝ 2 F ∧ F 0 = 0 ∧
      (∃ u : ℕ → EnergySpace, IsMinimizingSeq a b c a₂ b₂ c₂ ω F u) ∧
      (∃ u₀ : EnergySpace, u₀ ∈ groundStateSet a b c a₂ b₂ c₂ ω F ∧
        IsWeakTravelingWave a b c a₂ b₂ c₂ ω F u₀) := by
  intro a b c a₂ b₂ c₂ ω F
  have hb : 0 < b := by norm_num [b]
  have hb₂ : 0 < b₂ := by norm_num [b₂]
  have hω0 : 0 < |ω| := by norm_num [ω]
  have hω : |ω| < omegaMax a b c a₂ b₂ c₂ := by norm_num [a, b, c, a₂, b₂, c₂, ω, omegaMax_def]
  obtain ⟨hF, hF0, hC, hFa, hFb, hFc⟩ :=
    F_exA_satisfies_assumptions (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨u, hmin⟩ :=
    exists_isMinimizingSeq hb hb₂ hω hF hF0 one_pos hFa one_pos (by norm_num) hC hFb hFc
  obtain ⟨_, _, u₀, _, hu₀, hu₀_weak, _⟩ :=
    theorem_1_1_existence hb hb₂ hω hF hF0 one_pos hFa one_pos (by norm_num) hC hFb hFc hmin
  exact ⟨hb, hb₂, hω0, hω, hF, hF0, ⟨u, hmin⟩, ⟨u₀, hu₀, hu₀_weak⟩⟩

end Papers.arxiv_2502_15106
