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

public import Papers.arxiv_2511_12654.TemmeAsymptotics
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
public import PaperLib.Combinatorics.Partition.LogAsymptotic

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Incomplete Gamma Function, Error Function, and Partition Bounds

This module formalizes Appendix A (Incomplete Gamma Function) and Appendix B (The Partition
Function) of Offer Kopelevitch, *The Ginibre Ensemble Conditioned on an Overcrowding Event*
(`arXiv:2511.12654`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). The full uniform Temme `erfc` expansion (Lemma `Q
representation`) lives in `TemmeCoefficients` and `TemmeAsymptotics` (re-exported here).

## Main declarations

* `Papers.arxiv_2511_12654.incomplete_gamma_recursion`: recurrence
  `Γ(a + 1, s) = a * Γ(a, s) + s ^ a * exp (-s)` for `0 < a`, `0 ≤ s`.
* `Papers.arxiv_2511_12654.upperIncompleteGamma_isBigO_exp_neg_half`: exponential tail bound
  `Γ(a, z) = O(exp (-z / 2))` as `z → ∞` for fixed `0 < a`.
* `Papers.arxiv_2511_12654.erfc_asymptotics`, `Papers.arxiv_2511_12654.erfc_neg_eq`:
  two-term asymptotic expansion and reflection identity for `TauCeti.Real.erfc`.
* `Papers.arxiv_2511_12654.incomplete_gamma_upper_asymp`,
  `Papers.arxiv_2511_12654.incomplete_gamma_upper_asymp_Icc`,
  `Papers.arxiv_2511_12654.incomplete_gamma_lower_asymp`:
  uniform Laplace-type asymptotic approximations for `Q(a, λ a)` (`λ > 1`) and
  `1 - Q(a, λ a)` (`0 < λ < 1`).
* `Papers.arxiv_2511_12654.incomplete_gamma_lower_asymp_sign_counterexample`:
  pointwise and asymptotic counterexamples refuting the literal `λ - 1` denominator sign in
  `GinibreOvercrowdingRMTA2.tex`, line 971 (Lemma A.5 Part 2).
* `Papers.arxiv_2511_12654.series_rep_of_incomplete`,
  `Papers.arxiv_2511_12654.incomplete_gamma_monotone`:
  finite Erlang tail series and strict monotonicity in integer order `n ≥ 1`.
* `Papers.arxiv_2511_12654.partition_function_bound`:
  subexponential upper bound `p(n) ≤ k ^ n` for any `k > 1` and sufficiently large `n`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped BigOperators Topology Interval

namespace Papers.arxiv_2511_12654

/-! ### Appendix A: Incomplete Gamma Function and Error Function Asymptotics -/

/-- Recurrence relation `Γ(a + 1, s) = a * Γ(a, s) + s ^ a * exp (-s)` for `0 < a` and `0 ≤ s`. -/
theorem incomplete_gamma_recursion {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    Real.upperIncompleteGamma (a + 1) s =
      a * Real.upperIncompleteGamma a s + s ^ a * Real.exp (-s) :=
  Real.upperIncompleteGamma_add_one ha hs

private lemma rpow_mul_exp_neg_le_exp_neg_half {a x : ℝ} (hx1 : 1 ≤ x)
    (hx2 : (4 * |a - 1|) ^ 2 ≤ x) :
    x ^ (a - 1) * Real.exp (-x) ≤ Real.exp (-x / 2) := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.2 hx_pos
  have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
    have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    have h2 : Real.log (Real.sqrt x) = (1 / 2) * Real.log x := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow hx_pos]
    linarith
  have hsqrt_ge : 4 * |a - 1| ≤ Real.sqrt x :=
    Real.le_sqrt_of_sq_le hx2
  have hmul_le : (a - 1) * Real.log x ≤ x / 2 := by
    calc (a - 1) * Real.log x
        ≤ |a - 1| * Real.log x :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_nonneg hx1)
      _ ≤ |a - 1| * (2 * Real.sqrt x) :=
          mul_le_mul_of_nonneg_left hlog_le (abs_nonneg _)
      _ = (1 / 2) * (4 * |a - 1|) * Real.sqrt x := by ring
      _ ≤ (1 / 2) * Real.sqrt x * Real.sqrt x := by
          gcongr
      _ = x / 2 := by
          rw [mul_assoc, Real.mul_self_sqrt hx_pos.le]; ring
  calc x ^ (a - 1) * Real.exp (-x)
      = Real.exp ((a - 1) * Real.log x) * Real.exp (-x) := by
        rw [Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x) (a - 1)]
    _ = Real.exp ((a - 1) * Real.log x + -x) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-x / 2) := Real.exp_le_exp.2 (by linarith)

/-- Exponential tail decay `Γ(a, z) = O(exp (-z / 2))` as `z → ∞` for any fixed `a > 0`. -/
theorem upperIncompleteGamma_isBigO_exp_neg_half {a : ℝ} (_ha : 0 < a) :
    (fun z : ℝ ↦ Real.upperIncompleteGamma a z) =O[atTop] fun z : ℝ ↦ Real.exp (-z / 2) := by
  let Z₀ : ℝ := max 1 ((4 * |a - 1|) ^ 2)
  refine Asymptotics.isBigO_iff.2 ⟨2, ?_⟩
  filter_upwards [eventually_ge_atTop Z₀] with z hz
  have hz1 : 1 ≤ z := (le_max_left _ _).trans hz
  have hz2 : (4 * |a - 1|) ^ 2 ≤ z := (le_max_right _ _).trans hz
  have hz_pos : 0 < z := zero_lt_one.trans_le hz1
  rw [Real.norm_of_nonneg (Real.upperIncompleteGamma_nonneg a z),
    Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.upperIncompleteGamma_eq_integral hz_pos.le]
  have hint_half : IntegrableOn (fun x : ℝ ↦ Real.exp (-x / 2)) (Ioi z) := by
    have h := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := 1) (c := 1 / 2) (a := z)
      zero_lt_one (by norm_num) hz_pos.le
    have hfun : (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * t))) =
        fun x : ℝ ↦ Real.exp (-x / 2) := by
      ext x; simp only [sub_self, Real.rpow_zero, one_mul]; congr 1; ring
    exact hfun ▸ h
  have hmono :
      ∫ x in Ioi z, x ^ (a - 1) * Real.exp (-x) ≤ ∫ x in Ioi z, Real.exp (-x / 2) := by
    refine setIntegral_mono_on (Real.integrableOn_rpow_mul_exp_neg_Ioi hz_pos)
      hint_half measurableSet_Ioi fun x (hx : z < x) ↦ ?_
    exact rpow_mul_exp_neg_le_exp_neg_half (hz1.trans hx.le) (hz2.trans hx.le)
  have heval : ∫ x in Ioi z, Real.exp (-x / 2) = 2 * Real.exp (-z / 2) := by
    have h := Real.integral_Ioi_rpow_mul_exp_neg_mul (s := 1) (c := 1 / 2) (a := z)
      (by norm_num) hz_pos.le
    simp only [sub_self, Real.rpow_zero, one_mul, Real.upperIncompleteGamma_one_left
      (by positivity : 0 ≤ (1 / 2 : ℝ) * z)] at h
    have hfun : (fun x : ℝ ↦ Real.exp (-x / 2)) = fun t : ℝ ↦ Real.exp (-((1 / 2 : ℝ) * t)) := by
      ext x; congr 1; ring
    rw [hfun, h, show -((1 / 2 : ℝ) * z) = -z / 2 by ring]
    norm_num
  linarith

/-- Two-term asymptotic expansion of `TauCeti.Real.erfc` as `y → ∞`. -/
theorem erfc_asymptotics :
    (fun y : ℝ ↦
      TauCeti.Real.erfc y -
        Real.exp (-y ^ 2) / Real.sqrt Real.pi * (1 / y - 1 / (2 * y ^ 3))) =O[atTop]
      fun y : ℝ ↦ Real.exp (-y ^ 2) / y ^ 5 := by
  refine (TauCeti.Real.isBigO_erfc_sub_erfcAsympSum 2).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hy_ne : y ≠ 0 := hy.ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  simp only [TauCeti.Real.erfcAsympSum_def, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, pow_zero, pow_one, mul_zero,
    TauCeti.Real.erfcAsympCoeff_zero, TauCeti.Real.erfcAsympCoeff_succ]
  norm_num
  field_simp [hy_ne, hpi_ne]
  ring

/-- Reflection identity `erfc (-y) = 2 - erfc y` for all `y : ℝ`. -/
theorem erfc_neg_eq (y : ℝ) : TauCeti.Real.erfc (-y) = 2 - TauCeti.Real.erfc y :=
  TauCeti.Real.erfc_neg y

/-! ### Laplace-Type Asymptotics for `Q(a, λ a)` and `1 - Q(a, λ a)` -/

private lemma upperIncompleteGamma_mul_eq_integral {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    Real.upperIncompleteGamma a (lam * a) =
      (lam * a) ^ a * Real.exp (-(lam * a)) *
        ∫ u in Ioi (0 : ℝ), (1 + u) ^ (a - 1) * Real.exp (-(lam * a * u)) := by
  have hc : 0 < lam * a := mul_pos hlam ha
  rw [Real.upperIncompleteGamma_eq_integral hc.le]
  have hscale :
      ∫ x in Ioi (lam * a), x ^ (a - 1) * Real.exp (-x) =
        (lam * a) * ∫ t in Ioi (1 : ℝ),
          ((lam * a) * t) ^ (a - 1) * Real.exp (-((lam * a) * t)) := by
    have h := integral_comp_mul_left_Ioi (fun x : ℝ ↦ x ^ (a - 1) * Real.exp (-x)) (1 : ℝ) hc
    rw [mul_one, smul_eq_mul] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [hscale]
  have hshift :
      ∫ t in Ioi (1 : ℝ), ((lam * a) * t) ^ (a - 1) * Real.exp (-((lam * a) * t)) =
        ∫ u in Ioi (0 : ℝ),
          ((lam * a) * (u + 1)) ^ (a - 1) * Real.exp (-((lam * a) * (u + 1))) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    have hind :
        (Ioi (0 : ℝ)).indicator
          (fun u : ℝ ↦ ((lam * a) * (u + 1)) ^ (a - 1) * Real.exp (-((lam * a) * (u + 1)))) =
        fun u : ℝ ↦
          ((Ioi (1 : ℝ)).indicator
            (fun t : ℝ ↦ ((lam * a) * t) ^ (a - 1) * Real.exp (-((lam * a) * t)))) (u + 1) := by
      ext u
      by_cases hu : (0 : ℝ) < u
      · rw [indicator_of_mem (mem_Ioi.2 hu),
          indicator_of_mem (mem_Ioi.2 (by linarith : (1 : ℝ) < u + 1))]
      · push Not at hu
        have hnot1 : u + 1 ∉ Ioi (1 : ℝ) := by simp only [mem_Ioi, not_lt]; linarith
        rw [indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from not_lt.2 hu),
          indicator_of_notMem hnot1]
    rw [hind, integral_add_right_eq_self _ 1]
  rw [hshift, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : (0 : ℝ) < u) ↦ ?_
  have hu1 : 0 < 1 + u := by linarith
  have hrpow : (lam * a) * (lam * a) ^ (a - 1) = (lam * a) ^ a := by
    rw [← Real.rpow_one_add' hc.le (by linarith : (1 : ℝ) + (a - 1) ≠ 0),
      show (1 : ℝ) + (a - 1) = a by ring]
  calc (lam * a) * (((lam * a) * (u + 1)) ^ (a - 1) * Real.exp (-((lam * a) * (u + 1))))
      = ((lam * a) * (lam * a) ^ (a - 1)) * Real.exp (-(lam * a)) *
          ((1 + u) ^ (a - 1) * Real.exp (-(lam * a * u))) := by
        rw [add_comm u 1, Real.mul_rpow hc.le hu1.le,
          show -((lam * a) * (1 + u)) = -(lam * a) + -(lam * a * u) by ring, Real.exp_add]
        ring
    _ = (lam * a) ^ a * Real.exp (-(lam * a)) *
          ((1 + u) ^ (a - 1) * Real.exp (-(lam * a * u))) := by rw [hrpow]

private lemma prefactor_div_stirling_eq {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    (lam * a) ^ a * Real.exp (-(lam * a)) /
        (Real.sqrt (2 * Real.pi) * a ^ (a - 1 / 2) * Real.exp (-a)) =
      Real.exp (-a * (lam - 1 - Real.log lam)) * Real.sqrt a / Real.sqrt (2 * Real.pi) := by
  have ha_ne : a ≠ 0 := ha.ne'
  have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hexp_ne : Real.exp (-a) ≠ 0 := (Real.exp_pos _).ne'
  have hpow_ne : a ^ (a - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  rw [Real.mul_rpow hlam.le ha.le,
    show a - 1 / 2 = a + (-1 / 2 : ℝ) by ring,
    Real.rpow_add ha,
    show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos hlam, mul_comm (Real.log lam) a]
  field_simp [ha_ne, hpi_ne, hexp_ne, hpow_ne, (Real.sqrt_pos.2 ha).ne']
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private lemma upper_tail_ibp_bound {a lam : ℝ} (ha : 1 ≤ a) (hlam : 1 < lam) :
    let β := a * (lam - 1)
    let I := ∫ u in Ioi (0 : ℝ), (1 + u) ^ (a - 1) * Real.exp (-(lam * a * u))
    0 ≤ 1 / β - I ∧ 1 / β - I ≤ (1 / β) * (1 / β + a / β ^ 2) := by
  intro β I
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  have hβ : 0 < β := mul_pos ha_pos (sub_pos.2 hlam)
  let h : ℝ → ℝ := fun u ↦ (1 + u) ^ (a - 1) * Real.exp (-a * u)
  let dh : ℝ → ℝ := fun u ↦ -(1 + a * u) * (1 + u) ^ (a - 2) * Real.exp (-a * u)
  have hh_le_one : ∀ u : ℝ, 0 ≤ u → 0 ≤ h u ∧ h u ≤ 1 := fun u hu ↦ by
    have hu1 : 0 < 1 + u := by linarith
    refine ⟨mul_nonneg (Real.rpow_nonneg hu1.le _) (Real.exp_nonneg _), ?_⟩
    have hlog : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos hu1]
    calc (1 + u) ^ (a - 1) * Real.exp (-a * u)
        = Real.exp ((a - 1) * Real.log (1 + u)) * Real.exp (-a * u) := by
          rw [Real.rpow_def_of_pos hu1, mul_comm (Real.log (1 + u)) (a - 1)]
      _ = Real.exp ((a - 1) * Real.log (1 + u) - a * u) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp 0 := Real.exp_le_exp.2 (by nlinarith)
      _ = 1 := Real.exp_zero
  have hdh_bound : ∀ u : ℝ, 0 ≤ u → 0 ≤ -dh u ∧ -dh u ≤ 1 + a * u := fun u hu ↦ by
    have hu1 : 0 < 1 + u := by linarith
    have heq : -dh u = ((1 + a * u) / (1 + u)) * h u := by
      dsimp [dh, h]
      rw [show a - 1 = (a - 2) + 1 by ring, Real.rpow_add hu1, Real.rpow_one]
      field_simp [hu1.ne']
    rw [heq]
    have hfrac_nonneg : 0 ≤ (1 + a * u) / (1 + u) := by positivity
    have hfrac_le : (1 + a * u) / (1 + u) ≤ 1 + a * u :=
      div_le_self (by positivity) (by linarith)
    refine ⟨mul_nonneg hfrac_nonneg (hh_le_one u hu).1, ?_⟩
    calc ((1 + a * u) / (1 + u)) * h u
        ≤ (1 + a * u) * 1 :=
          mul_le_mul hfrac_le (hh_le_one u hu).2 (hh_le_one u hu).1 (by positivity)
      _ = 1 + a * u := mul_one _
  have hint_exp0 : IntegrableOn (fun u : ℝ ↦ Real.exp (-β * u)) (Ioi 0) := by
    simpa [neg_mul] using
      Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := 1) (c := β) (a := 0)
        zero_lt_one hβ le_rfl
  have hint_exp1 : IntegrableOn (fun u : ℝ ↦ u * Real.exp (-β * u)) (Ioi 0) := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, neg_mul] using
      Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := 2) (c := β) (a := 0)
        zero_lt_two hβ le_rfl
  have hint_h : IntegrableOn (fun u : ℝ ↦ Real.exp (-β * u) * h u) (Ioi 0) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ Real.exp (-β * u) * h u) (Ioi 0) :=
      (by fun_prop : ContinuousOn (fun u : ℝ ↦ Real.exp (-β * u)) (Ioi 0)).mul
        ((ContinuousOn.rpow_const (by fun_prop : ContinuousOn (fun u : ℝ ↦ 1 + u) (Ioi 0))
          fun u hu ↦ Or.inl (by linarith [mem_Ioi.1 hu] : 1 + u ≠ 0)).mul (by fun_prop))
    refine hint_exp0.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hh_le_one u hu.le).1)]
    exact (mul_le_mul_of_nonneg_left (hh_le_one u hu.le).2 (Real.exp_nonneg (-β * u))).trans_eq
      (mul_one _)
  have hint_dh : IntegrableOn (fun u : ℝ ↦ Real.exp (-β * u) * (-dh u)) (Ioi 0) := by
    refine (hint_exp0.add (hint_exp1.const_mul a)).mono' ?_ ?_
    · refine (ContinuousOn.mul (by fun_prop) (ContinuousOn.neg ?_)).aestronglyMeasurable
        measurableSet_Ioi
      refine ((by fun_prop : ContinuousOn (fun u : ℝ ↦ -(1 + a * u)) (Ioi 0)).mul
        (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦
          Or.inl (by linarith [mem_Ioi.1 hu] : 1 + u ≠ 0))).mul (by fun_prop)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hdh_bound u hu.le).1)]
      calc Real.exp (-β * u) * (-dh u)
          ≤ Real.exp (-β * u) * (1 + a * u) :=
            mul_le_mul_of_nonneg_left (hdh_bound u hu.le).2 (Real.exp_nonneg _)
        _ = Real.exp (-β * u) + a * (u * Real.exp (-β * u)) := by ring
  let F : ℝ → ℝ := fun u ↦ -(1 / β) * Real.exp (-β * u) * h u
  have hderiv : ∀ u ∈ Ici (0 : ℝ),
      HasDerivAt F (Real.exp (-β * u) * h u + (1 / β) * (Real.exp (-β * u) * (-dh u))) u := by
    intro u (hu : 0 ≤ u)
    have hu1 : 1 + u ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun t : ℝ ↦ -(1 / β) * Real.exp (-β * t))
        (Real.exp (-β * u)) u := by
      have hd := (((hasDerivAt_id u).const_mul (-β)).exp).const_mul (-(1 / β))
      refine hd.congr_deriv ?_
      dsimp; field_simp [hβ.ne']
    have hd2 : HasDerivAt h (dh u) u := by
      have hr : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (a - 1))
          (1 * (a - 1) * (1 + u) ^ (a - 1 - 1)) u :=
        ((hasDerivAt_id' u).const_add 1).rpow_const (Or.inl hu1)
      have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t)) (-a * Real.exp (-a * u)) u :=
        (((hasDerivAt_id u).const_mul (-a)).exp).congr_deriv (by dsimp; ring)
      refine (hr.mul he).congr_deriv ?_
      dsimp [h, dh]
      rw [show a - 1 - 1 = a - 2 by ring,
        show a - 1 = (a - 2) + 1 by ring, Real.rpow_add (by linarith : 0 < 1 + u), Real.rpow_one]
      ring
    refine (hd1.mul hd2).congr_deriv ?_
    ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun u : ℝ ↦ (1 / β) * Real.exp (-β * u)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ ↦ -β * u) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hβ)
      simpa using (Real.tendsto_exp_atBot.comp h0).const_mul (1 / β)
    refine squeeze_zero_norm' ?_ hexp0
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (one_div_pos.2 hβ),
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (hh_le_one u hu).1]
    exact (mul_le_mul_of_nonneg_left (hh_le_one u hu).2
      (mul_nonneg (one_div_nonneg.2 hβ.le) (Real.exp_nonneg _))).trans_eq (mul_one _)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (hint_h.add (hint_dh.const_mul (1 / β))) htend
  rw [integral_add hint_h (hint_dh.const_mul (1 / β)), integral_const_mul] at hftc
  have hF0 : F 0 = -(1 / β) := by simp [F, h]
  rw [hF0, zero_sub, neg_neg] at hftc
  have hI_eq : I = ∫ u in Ioi (0 : ℝ), Real.exp (-β * u) * h u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp [h, β]
    rw [show -(lam * a * u) = -(a * (lam - 1)) * u + -a * u by ring, Real.exp_add]
    ring
  rw [hI_eq]
  have hrem_nonneg : 0 ≤ ∫ u in Ioi (0 : ℝ), Real.exp (-β * u) * (-dh u) :=
    setIntegral_nonneg measurableSet_Ioi fun u hu ↦
      mul_nonneg (Real.exp_nonneg _) (hdh_bound u (mem_Ioi.1 hu).le).1
  have hrem_le :
      ∫ u in Ioi (0 : ℝ), Real.exp (-β * u) * (-dh u) ≤ 1 / β + a / β ^ 2 := by
    have hmono :
        ∫ u in Ioi (0 : ℝ), Real.exp (-β * u) * (-dh u) ≤
          ∫ u in Ioi (0 : ℝ), (Real.exp (-β * u) + a * (u * Real.exp (-β * u))) := by
      refine setIntegral_mono_on hint_dh (hint_exp0.add (hint_exp1.const_mul a))
        measurableSet_Ioi fun u hu ↦ ?_
      calc Real.exp (-β * u) * (-dh u)
          ≤ Real.exp (-β * u) * (1 + a * u) :=
            mul_le_mul_of_nonneg_left (hdh_bound u (mem_Ioi.1 hu).le).2 (Real.exp_nonneg _)
        _ = Real.exp (-β * u) + a * (u * Real.exp (-β * u)) := by ring
    rw [integral_add hint_exp0 (hint_exp1.const_mul a), integral_const_mul] at hmono
    have he0 : ∫ u in Ioi (0 : ℝ), Real.exp (-β * u) = 1 / β := by
      have h0 := Real.integral_Ioi_zero_rpow_mul_exp_neg_mul zero_lt_one hβ
      simpa [Real.Gamma_one, Real.rpow_neg_one] using h0
    have he1 : ∫ u in Ioi (0 : ℝ), u * Real.exp (-β * u) = 1 / β ^ 2 := by
      have h1 := Real.integral_Ioi_zero_rpow_mul_exp_neg_mul zero_lt_two hβ
      have hG2 : Real.Gamma 2 = 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, one_mul,
          Real.Gamma_one]
      have hpow : β ^ (-(2 : ℝ)) = 1 / β ^ 2 := by
        rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hβ.le,
          Real.rpow_natCast, one_div]
      simpa [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, neg_mul, hG2, hpow] using h1
    rw [he0, he1] at hmono
    exact hmono.trans_eq (by ring)
  have hsub_eq :
      1 / β - ∫ u in Ioi (0 : ℝ), Real.exp (-β * u) * h u =
        (1 / β) * ∫ u in Ioi (0 : ℝ), Real.exp (-β * u) * (-dh u) := by
    conv_lhs => rw [← hftc]
    ring
  rw [hsub_eq]
  exact ⟨mul_nonneg (one_div_nonneg.2 hβ.le) hrem_nonneg,
    mul_le_mul_of_nonneg_left hrem_le (one_div_nonneg.2 hβ.le)⟩

/-- Quantitative uniform asymptotic bound for `Q(a, λ a)` in the upper tail `λ > 1`. -/
theorem incomplete_gamma_upper_asymp {Λ : ℝ} (_hΛ : 1 < Λ) :
    ∃ C > 0, ∃ A₀ ≥ (1 : ℝ), ∀ {a lam : ℝ}, A₀ ≤ a → 1 < lam → lam ≤ Λ →
      1 ≤ (lam - 1) * Real.sqrt a →
      |Real.regularizedUpperGamma a (lam * a) -
        Real.exp (-a * (lam - 1 - Real.log lam)) /
          (Real.sqrt (2 * Real.pi) * (lam - 1) * Real.sqrt a)| ≤
        C * (Real.exp (-a * (lam - 1 - Real.log lam)) /
          (Real.sqrt (2 * Real.pi) * (lam - 1) * Real.sqrt a)) *
          (1 / a + 1 / (a * (lam - 1) ^ 2)) := by
  refine ⟨2, by norm_num, 1, le_rfl, fun {a lam} ha hlam _ _ ↦ ?_⟩
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hsub : 0 < lam - 1 := sub_pos.2 hlam
  have hβ : 0 < a * (lam - 1) := mul_pos ha_pos hsub
  let S : ℝ := Real.sqrt (2 * Real.pi) * a ^ (a - 1 / 2) * Real.exp (-a)
  have hS_pos : 0 < S := by positivity
  have hG_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha_pos
  have hS_lt_G : S < Real.Gamma a := Real.sqrt_two_pi_mul_rpow_lt_Gamma ha_pos
  have hG_lt_S : Real.Gamma a < S * Real.exp (1 / (12 * a)) :=
    Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp ha_pos
  let rG : ℝ := S / Real.Gamma a
  have hrG_lt_one : rG < 1 := (div_lt_one hG_pos).2 hS_lt_G
  have hrG_gt : 1 - 1 / (12 * a) < rG := by
    have h1 : Real.exp (-(1 / (12 * a))) < rG := by
      rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos _) hG_pos]
      linarith
    linarith [Real.add_one_le_exp (-(1 / (12 * a)))]
  obtain ⟨hibp0, hibp1⟩ := upper_tail_ibp_bound ha hlam
  let β : ℝ := a * (lam - 1)
  let I : ℝ := ∫ u in Ioi (0 : ℝ), (1 + u) ^ (a - 1) * Real.exp (-(lam * a * u))
  let ε₁ : ℝ := 1 - β * I
  let η : ℝ := 1 / a + 1 / (a * (lam - 1) ^ 2)
  have hη_pos : 0 < η := by positivity
  have hε₁_nonneg : 0 ≤ ε₁ := by
    dsimp [ε₁]
    have h := mul_nonneg hβ.le hibp0
    rw [mul_sub, mul_one_div_cancel hβ.ne'] at h
    exact h
  have hε₁_le_one : ε₁ ≤ 1 := by
    have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun u (hu : (0 : ℝ) < u) ↦
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_nonneg _)
    dsimp [ε₁]
    nlinarith
  have hε₁_le : ε₁ ≤ (3 / 2) * η := by
    have h1 : ε₁ ≤ 1 / (a * (lam - 1)) + a / (a * (lam - 1)) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hibp1 hβ.le
      rw [mul_sub, mul_one_div_cancel hβ.ne', ← mul_assoc, mul_one_div_cancel hβ.ne', one_mul] at h
      exact h
    have h2 :
        1 / (a * (lam - 1)) + a / (a * (lam - 1)) ^ 2 =
          1 / (a * (lam - 1)) + 1 / (a * (lam - 1) ^ 2) := by
      field_simp [ha_pos.ne', hsub.ne']
    have h3 : 1 / (a * (lam - 1)) ≤ (1 / 2) * (1 / a + 1 / (a * (lam - 1) ^ 2)) := by
      rw [div_le_iff₀ (mul_pos ha_pos hsub)]
      have hsq : 0 ≤ (lam - 2) ^ 2 := sq_nonneg _
      have halg : (1 / 2) * (1 / a + 1 / (a * (lam - 1) ^ 2)) * (a * (lam - 1)) =
          ((lam - 1) ^ 2 + 1) / (2 * (lam - 1)) := by
        field_simp [ha_pos.ne', hsub.ne']
      rw [halg, one_le_div (by positivity)]
      nlinarith
    rw [h2] at h1
    have ha_inv_nn : 0 ≤ 1 / a := by positivity
    change ε₁ ≤ (3 / 2) * (1 / a + 1 / (a * (lam - 1) ^ 2))
    linarith
  let M : ℝ :=
    Real.exp (-a * (lam - 1 - Real.log lam)) /
      (Real.sqrt (2 * Real.pi) * (lam - 1) * Real.sqrt a)
  have hM_pos : 0 < M := by positivity
  have hQ_eq : Real.regularizedUpperGamma a (lam * a) = M * (rG * (1 - ε₁)) := by
    rw [Real.regularizedUpperGamma_of_pos_left ha_pos,
      upperIncompleteGamma_mul_eq_integral ha_pos hlam_pos]
    have hI_eq : I = (1 - ε₁) / β := by
      dsimp [ε₁]; rw [sub_sub_cancel, mul_div_cancel_left₀ _ hβ.ne']
    rw [show (∫ u in Ioi (0 : ℝ), (1 + u) ^ (a - 1) * Real.exp (-(lam * a * u))) = I from rfl,
      hI_eq, show (lam * a) ^ a * Real.exp (-(lam * a)) * ((1 - ε₁) / β) / Real.Gamma a =
        ((lam * a) ^ a * Real.exp (-(lam * a)) / S) * rG * ((1 - ε₁) / β) by
          dsimp [rG]; field_simp [hS_pos.ne', hG_pos.ne'],
      prefactor_div_stirling_eq ha_pos hlam_pos]
    dsimp [M, β]
    have hsqrt : Real.sqrt a / a = 1 / Real.sqrt a := by
      rw [div_eq_div_iff ha_pos.ne' (Real.sqrt_pos.2 ha_pos).ne', one_mul,
        Real.mul_self_sqrt ha_pos.le]
    calc Real.exp (-a * (lam - 1 - Real.log lam)) * Real.sqrt a / Real.sqrt (2 * Real.pi) * rG *
          ((1 - ε₁) / (a * (lam - 1)))
        = (Real.exp (-a * (lam - 1 - Real.log lam)) / (Real.sqrt (2 * Real.pi) * (lam - 1))) *
            (Real.sqrt a / a) * (rG * (1 - ε₁)) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ = (Real.exp (-a * (lam - 1 - Real.log lam)) / (Real.sqrt (2 * Real.pi) * (lam - 1))) *
            (1 / Real.sqrt a) * (rG * (1 - ε₁)) := by rw [hsqrt]
      _ = Real.exp (-a * (lam - 1 - Real.log lam)) /
            (Real.sqrt (2 * Real.pi) * (lam - 1) * Real.sqrt a) * (rG * (1 - ε₁)) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hQ_eq, show M * (rG * (1 - ε₁)) - M = M * (rG * (1 - ε₁) - 1) by ring,
    abs_mul, abs_of_pos hM_pos]
  have hfac : |rG * (1 - ε₁) - 1| ≤ 2 * η := by
    have hε₂ : 0 ≤ 1 - rG := by linarith
    have hε₂_le : 1 - rG ≤ 1 / (12 * a) := by linarith
    have hid : rG * (1 - ε₁) - 1 = -(ε₁ + (1 - rG)) + ε₁ * (1 - rG) := by ring
    have hup : rG * (1 - ε₁) - 1 ≤ 0 := by nlinarith
    have hlo : -(2 * η) ≤ rG * (1 - ε₁) - 1 := by
      have ha_le_η : 1 / (12 * a) ≤ (1 / 2) * η := by
        dsimp [η]
        have hpos2 : 0 < 1 / (a * (lam - 1) ^ 2) := by positivity
        have hle1 : 1 / (12 * a) ≤ 1 / (2 * a) := by gcongr; norm_num
        linarith [show 1 / (2 * a) = (1 / 2) * (1 / a) by ring]
      nlinarith [mul_nonneg hε₁_nonneg hε₂]
    rw [abs_le]
    constructor <;> linarith
  calc M * |rG * (1 - ε₁) - 1|
      ≤ M * (2 * η) := mul_le_mul_of_nonneg_left hfac hM_pos.le
    _ = 2 * M * η := by ring

/-- Uniform upper-tail asymptotic bound for `Q(a, λ a)` on compact intervals `λ ∈ [1 + δ, Λ]`. -/
theorem incomplete_gamma_upper_asymp_Icc {δ Λ : ℝ} (hδ : 0 < δ) (hΛ : 1 + δ ≤ Λ) :
    ∃ C > 0, ∃ A₀ ≥ (1 : ℝ), ∀ {a lam : ℝ}, A₀ ≤ a → lam ∈ Icc (1 + δ) Λ →
      |Real.regularizedUpperGamma a (lam * a) -
        Real.exp (-a * (lam - 1 - Real.log lam)) /
          (Real.sqrt (2 * Real.pi) * (lam - 1) * Real.sqrt a)| ≤
        C * (Real.exp (-a * (lam - 1 - Real.log lam)) /
          (Real.sqrt (2 * Real.pi) * (lam - 1) * Real.sqrt a)) *
          (1 / a + 1 / (a * (lam - 1) ^ 2)) := by
  obtain ⟨C, hC, A₀, hA₀, hmain⟩ :=
    incomplete_gamma_upper_asymp (lt_of_lt_of_le (by linarith) hΛ)
  refine ⟨C, hC, max A₀ (1 / δ ^ 2), le_trans hA₀ (le_max_left _ _), fun {a lam} ha hlam ↦ ?_⟩
  have ha1 : A₀ ≤ a := (le_max_left _ _).trans ha
  have ha2 : 1 / δ ^ 2 ≤ a := (le_max_right _ _).trans ha
  have h1 : 1 < lam := by linarith [hlam.1]
  have hprod : 1 ≤ (lam - 1) * Real.sqrt a := by
    have hsqrt : 1 / δ ≤ Real.sqrt a := by
      have hsq : 1 / δ = Real.sqrt (1 / δ ^ 2) := by
        rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]; ring
      rw [hsq]
      exact Real.sqrt_le_sqrt ha2
    calc (1 : ℝ) = δ * (1 / δ) := (mul_one_div_cancel hδ.ne').symm
      _ ≤ (lam - 1) * Real.sqrt a := by
          gcongr
          linarith [hlam.1]
  exact hmain ha1 h1 hlam.2 hprod

private lemma lowerIncompleteGamma_mul_eq_integral {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    TauCeti.lowerIncompleteGamma a (lam * a) =
      (lam * a) ^ a * Real.exp (-(lam * a)) *
        ∫ u in (0 : ℝ)..1, (1 - u) ^ (a - 1) * Real.exp (lam * a * u) := by
  have hc : 0 < lam * a := mul_pos hlam ha
  rw [TauCeti.lowerIncompleteGamma_eq_integral hc.le]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun x : ℝ ↦ x ^ (a - 1) * Real.exp (-x)) hc.ne' (a := 0) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul] at hcomp
  have hrev := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ ((lam * a) * t) ^ (a - 1) * Real.exp (-((lam * a) * t))) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_self, sub_zero] at hrev
  have hchange :
      ∫ x in (0 : ℝ)..(lam * a), x ^ (a - 1) * Real.exp (-x) =
        (lam * a) * ∫ u in (0 : ℝ)..1,
          ((lam * a) * (1 - u)) ^ (a - 1) * Real.exp (-((lam * a) * (1 - u))) := by
    rw [hrev, hcomp, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [hchange, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with u hu
  rw [uIoc_of_le zero_le_one] at hu
  have hu1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
  have hrpow : (lam * a) * (lam * a) ^ (a - 1) = (lam * a) ^ a := by
    rw [← Real.rpow_one_add' hc.le (by linarith : (1 : ℝ) + (a - 1) ≠ 0),
      show (1 : ℝ) + (a - 1) = a by ring]
  calc (lam * a) * (((lam * a) * (1 - u)) ^ (a - 1) * Real.exp (-((lam * a) * (1 - u))))
      = ((lam * a) * (lam * a) ^ (a - 1)) * Real.exp (-(lam * a)) *
          ((1 - u) ^ (a - 1) * Real.exp (lam * a * u)) := by
        rw [Real.mul_rpow hc.le hu1,
          show -((lam * a) * (1 - u)) = -(lam * a) + lam * a * u by ring, Real.exp_add]
        ring
    _ = (lam * a) ^ a * Real.exp (-(lam * a)) *
          ((1 - u) ^ (a - 1) * Real.exp (lam * a * u)) := by rw [hrpow]

private lemma lower_tail_ibp_bound {a lam : ℝ} (ha : 2 ≤ a) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    let β := a * (1 - lam)
    let I := ∫ u in (0 : ℝ)..1, (1 - u) ^ (a - 1) * Real.exp (lam * a * u)
    |I - 1 / β| ≤ (8 / β) * (1 / β + a / β ^ 2) := by
  intro β I
  have ha_pos : 0 < a := by linarith
  have hβ : 0 < β := mul_pos ha_pos (sub_pos.2 hlam1)
  let g : ℝ → ℝ := fun u ↦ (1 - u) ^ (a - 1) * Real.exp (a * u)
  let dg : ℝ → ℝ := fun u ↦ (1 - a * u) * (1 - u) ^ (a - 2) * Real.exp (a * u)
  have hkern_le : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (1 - u) ^ (a - 2) * Real.exp (a * u) ∧
      (1 - u) ^ (a - 2) * Real.exp (a * u) ≤ 8 := fun u hu ↦ by
    have h1u_nn : 0 ≤ 1 - u := sub_nonneg.2 hu.2
    refine ⟨mul_nonneg (Real.rpow_nonneg h1u_nn _) (Real.exp_nonneg _), ?_⟩
    have h1u_exp : 1 - u ≤ Real.exp (-u) := by
      linarith [Real.add_one_le_exp (-u)]
    calc (1 - u) ^ (a - 2) * Real.exp (a * u)
        ≤ (Real.exp (-u)) ^ (a - 2) * Real.exp (a * u) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h1u_nn h1u_exp (by linarith))
            (Real.exp_nonneg _)
      _ = Real.exp (2 * u) := by
          rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp 2 := Real.exp_le_exp.2 (by linarith [hu.2])
      _ ≤ 8 := by
          have h := Real.exp_one_lt_d9
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          nlinarith [Real.exp_pos 1]
  have hdg_le : ∀ u ∈ Icc (0 : ℝ) 1, |dg u| ≤ 8 * (1 + a * u) := fun u hu ↦ by
    dsimp [dg]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.2 hu.2) _)]
    have habs : |1 - a * u| ≤ 1 + a * u := by
      rw [abs_le]; constructor <;> nlinarith [hu.1]
    calc |1 - a * u| * (1 - u) ^ (a - 2) * Real.exp (a * u)
        = |1 - a * u| * ((1 - u) ^ (a - 2) * Real.exp (a * u)) := by ring
      _ ≤ (1 + a * u) * 8 :=
          mul_le_mul habs (hkern_le u hu).2 (hkern_le u hu).1
            (add_nonneg zero_le_one (mul_nonneg ha_pos.le hu.1))
      _ = 8 * (1 + a * u) := by ring
  have hF_deriv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -(1 / β) * Real.exp (-β * t)) (Real.exp (-β * u)) u := fun u _ ↦ by
    refine ((((hasDerivAt_id u).const_mul (-β)).exp).const_mul (-(1 / β))).congr_deriv ?_
    dsimp; field_simp [hβ.ne']
  have hg_deriv : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt g (dg u) u := fun u hu ↦ by
    rw [uIcc_of_le zero_le_one] at hu
    have hr : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (a - 1))
        ((-1) * (a - 1) * (1 - u) ^ (a - 1 - 1)) u :=
      HasDerivAt.rpow_const (p := a - 1) ((hasDerivAt_id u).const_sub 1) (Or.inr (by linarith))
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp (a * t)) (a * Real.exp (a * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul a).exp
    refine (hr.mul he).congr_deriv ?_
    dsimp [g, dg]
    have hrpow1 : (1 - u) ^ (a - 1) = (1 - u) * (1 - u) ^ (a - 2) := by
      rcases hu.2.eq_or_lt with rfl | hlt
      · rw [sub_self, Real.zero_rpow (by linarith : a - 1 ≠ 0), zero_mul]
      · rw [show a - 1 = 1 + (a - 2) by ring, Real.rpow_add (sub_pos.2 hlt), Real.rpow_one]
    rw [show a - 1 - 1 = a - 2 by ring, hrpow1]
    ring
  have hint_F' : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-β * u)) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-β * u)).intervalIntegrable 0 1
  have hint_g' : IntervalIntegrable dg volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact ((by fun_prop : Continuous fun u : ℝ ↦ 1 - a * u).mul
      ((continuous_const.sub continuous_id).rpow_const fun u ↦
        Or.inr (by linarith : (0 : ℝ) ≤ a - 2))).mul (by fun_prop)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hF_deriv hg_deriv hint_F' hint_g'
  have hg0 : g 0 = 1 := by simp [g]
  have hg1 : g 1 = 0 := by
    dsimp [g]
    rw [sub_self, Real.zero_rpow (by linarith : a - 1 ≠ 0), zero_mul]
  rw [hg0, hg1] at hibp
  have hibp' :
      ∫ x in (0 : ℝ)..1, Real.exp (-β * x) * g x =
        -(1 / β) * Real.exp (-β * 1) * 0 - -(1 / β) * Real.exp (-β * 0) * 1 -
          ∫ x in (0 : ℝ)..1, -(1 / β) * Real.exp (-β * x) * dg x := by
    linarith [hibp]
  have hI_eq : I = ∫ u in (0 : ℝ)..1, Real.exp (-β * u) * g u := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp [g, β]
    rw [show lam * a * u = -(a * (1 - lam)) * u + a * u by ring, Real.exp_add]
    ring
  rw [hI_eq, hibp']
  have hdiff :
      (-(1 / β) * Real.exp (-β * 1) * 0 - -(1 / β) * Real.exp (-β * 0) * 1 -
          ∫ x in (0 : ℝ)..1, -(1 / β) * Real.exp (-β * x) * dg x) - 1 / β =
        (1 / β) * ∫ x in (0 : ℝ)..1, Real.exp (-β * x) * dg x := by
    have hmul :
        ∫ x in (0 : ℝ)..1, -(1 / β) * Real.exp (-β * x) * dg x =
          -(1 / β) * ∫ x in (0 : ℝ)..1, Real.exp (-β * x) * dg x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hmul]
    simp only [mul_zero, Real.exp_zero, mul_one, sub_neg_eq_add]
    ring
  rw [hdiff, abs_mul, abs_of_pos (one_div_pos.2 hβ)]
  have hint_prod : IntervalIntegrable (fun x : ℝ ↦ Real.exp (-β * x) * dg x) volume 0 1 :=
    hint_g'.continuousOn_mul (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-β * x)).continuousOn
  have hnorm_le :
      |∫ x in (0 : ℝ)..1, Real.exp (-β * x) * dg x| ≤
        ∫ x in (0 : ℝ)..1, 8 * (Real.exp (-β * x) + a * (x * Real.exp (-β * x))) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one hint_prod.norm
      (Continuous.intervalIntegrable (by fun_prop) 0 1) fun x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-β * x) * |dg x|
        ≤ Real.exp (-β * x) * (8 * (1 + a * x)) :=
          mul_le_mul_of_nonneg_left (hdg_le x hx) (Real.exp_nonneg _)
      _ = 8 * (Real.exp (-β * x) + a * (x * Real.exp (-β * x))) := by ring
  have hIoc_le_Ioi :
      ∫ x in (0 : ℝ)..1, 8 * (Real.exp (-β * x) + a * (x * Real.exp (-β * x))) ≤
        8 * (1 / β + a / β ^ 2) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hint0 : IntegrableOn (fun x : ℝ ↦ Real.exp (-β * x)) (Ioi 0) := by
      simpa [neg_mul] using
        Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := 1) (c := β) (a := 0)
          zero_lt_one hβ le_rfl
    have hint1 : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-β * x)) (Ioi 0) := by
      have h := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := 2) (c := β) (a := 0)
        zero_lt_two hβ le_rfl
      simpa [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, neg_mul] using h
    have hint_tot :
        IntegrableOn (fun x : ℝ ↦ 8 * (Real.exp (-β * x) + a * (x * Real.exp (-β * x)))) (Ioi 0) :=
      (hint0.add (hint1.const_mul a)).const_mul 8
    have hset :
        ∫ x in Ioc (0 : ℝ) 1, 8 * (Real.exp (-β * x) + a * (x * Real.exp (-β * x))) ≤
          ∫ x in Ioi (0 : ℝ), 8 * (Real.exp (-β * x) + a * (x * Real.exp (-β * x))) :=
      setIntegral_mono_set hint_tot
        ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) ↦
          mul_nonneg (by norm_num) (add_nonneg (Real.exp_nonneg _)
            (mul_nonneg ha_pos.le (mul_nonneg hx.le (Real.exp_nonneg _)))))
        (Filter.Eventually.of_forall fun _ (hx : _ ∈ Ioc (0 : ℝ) 1) ↦ hx.1)
    have he0 : ∫ u in Ioi (0 : ℝ), Real.exp (-β * u) = 1 / β := by
      have h0 := Real.integral_Ioi_zero_rpow_mul_exp_neg_mul zero_lt_one hβ
      simpa [Real.Gamma_one, Real.rpow_neg_one] using h0
    have he1 : ∫ u in Ioi (0 : ℝ), u * Real.exp (-β * u) = 1 / β ^ 2 := by
      have h1 := Real.integral_Ioi_zero_rpow_mul_exp_neg_mul zero_lt_two hβ
      have hG2 : Real.Gamma 2 = 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, one_mul,
          Real.Gamma_one]
      have hpow : β ^ (-(2 : ℝ)) = 1 / β ^ 2 := by
        rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hβ.le,
          Real.rpow_natCast, one_div]
      simpa [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, neg_mul, hG2, hpow] using h1
    have hrhs :
        ∫ x in Ioi (0 : ℝ), 8 * (Real.exp (-β * x) + a * (x * Real.exp (-β * x))) =
          8 * (1 / β + a / β ^ 2) := by
      rw [integral_const_mul, integral_add hint0 (hint1.const_mul a), integral_const_mul, he0, he1]
      ring
    exact hset.trans_eq hrhs
  exact (mul_le_mul_of_nonneg_left (hnorm_le.trans hIoc_le_Ioi) (one_div_nonneg.2 hβ.le)).trans_eq
    (by ring)

/-- Quantitative uniform asymptotic bound for `1 - Q(a, λ a)` in the lower tail `0 < λ < 1`. -/
theorem incomplete_gamma_lower_asymp {δ : ℝ} (_hδ0 : 0 < δ) (_hδ1 : δ < 1) :
    ∃ C > 0, ∃ A₀ ≥ (1 : ℝ), ∀ {a lam : ℝ}, A₀ ≤ a → lam ∈ Ioo 0 1 →
      δ ≤ lam → 1 ≤ (1 - lam) * Real.sqrt a →
      |(1 - Real.regularizedUpperGamma a (lam * a)) -
        Real.exp (-a * (lam - 1 - Real.log lam)) /
          (Real.sqrt (2 * Real.pi) * (1 - lam) * Real.sqrt a)| ≤
        C * (Real.exp (-a * (lam - 1 - Real.log lam)) /
          (Real.sqrt (2 * Real.pi) * (1 - lam) * Real.sqrt a)) *
          (1 / a + 1 / (a * (1 - lam) ^ 2)) := by
  refine ⟨13, by norm_num, 2, by norm_num, fun {a lam} ha hlam _ hprod ↦ ?_⟩
  have ha_pos : 0 < a := by linarith
  have hsub : 0 < 1 - lam := sub_pos.2 hlam.2
  have hβ : 0 < a * (1 - lam) := mul_pos ha_pos hsub
  let S : ℝ := Real.sqrt (2 * Real.pi) * a ^ (a - 1 / 2) * Real.exp (-a)
  have hS_pos : 0 < S := by positivity
  have hG_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha_pos
  have hS_lt_G : S < Real.Gamma a := Real.sqrt_two_pi_mul_rpow_lt_Gamma ha_pos
  have hG_lt_S : Real.Gamma a < S * Real.exp (1 / (12 * a)) :=
    Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp ha_pos
  let rG : ℝ := S / Real.Gamma a
  have hrG_lt_one : rG < 1 := (div_lt_one hG_pos).2 hS_lt_G
  have hrG_gt : 1 - 1 / (12 * a) < rG := by
    have h1 : Real.exp (-(1 / (12 * a))) < rG := by
      rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos _) hG_pos]
      linarith
    linarith [Real.add_one_le_exp (-(1 / (12 * a)))]
  have hibp := lower_tail_ibp_bound ha hlam.1 hlam.2
  let β : ℝ := a * (1 - lam)
  let I : ℝ := ∫ u in (0 : ℝ)..1, (1 - u) ^ (a - 1) * Real.exp (lam * a * u)
  let ε₁ : ℝ := β * I - 1
  let η : ℝ := 1 / a + 1 / (a * (1 - lam) ^ 2)
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 3 / 2 := by
    have h1 : 1 / a ≤ 1 / 2 := by
      rw [div_le_div_iff₀ ha_pos zero_lt_two]; linarith
    have h2 : 1 / (a * (1 - lam) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hsq : 1 ≤ ((1 - lam) * Real.sqrt a) ^ 2 := by nlinarith
      rw [mul_pow, Real.sq_sqrt ha_pos.le] at hsq
      linarith
    dsimp [η]; linarith
  have hε₁_abs : |ε₁| ≤ 12 * η := by
    have h1 : |ε₁| ≤ 8 * (1 / (a * (1 - lam)) + a / (a * (1 - lam)) ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hibp hβ.le
      have hβ' : 0 < β := hβ
      have hlhs : β * |I - 1 / β| = |ε₁| := by
        conv_lhs => arg 1; rw [← abs_of_pos hβ']
        rw [← abs_mul, mul_sub, mul_one_div_cancel hβ'.ne']
      have hrhs : β * ((8 / β) * (1 / β + a / β ^ 2)) =
          8 * (1 / (a * (1 - lam)) + a / (a * (1 - lam)) ^ 2) := by
        dsimp [β]; field_simp [ha_pos.ne', hsub.ne']
      linarith
    have h2 :
        1 / (a * (1 - lam)) + a / (a * (1 - lam)) ^ 2 =
          1 / (a * (1 - lam)) + 1 / (a * (1 - lam) ^ 2) := by
      field_simp [ha_pos.ne', hsub.ne']
    have h3 : 1 / (a * (1 - lam)) ≤ (1 / 2) * (1 / a + 1 / (a * (1 - lam) ^ 2)) := by
      rw [div_le_iff₀ (mul_pos ha_pos hsub)]
      have hsq : 0 ≤ (lam) ^ 2 := sq_nonneg _
      have halg : (1 / 2) * (1 / a + 1 / (a * (1 - lam) ^ 2)) * (a * (1 - lam)) =
          ((1 - lam) ^ 2 + 1) / (2 * (1 - lam)) := by
        field_simp [ha_pos.ne', hsub.ne']
      rw [halg, one_le_div (by positivity)]
      nlinarith
    rw [h2] at h1
    have ha_inv_nn : 0 ≤ 1 / a := by positivity
    change |ε₁| ≤ 12 * (1 / a + 1 / (a * (1 - lam) ^ 2))
    linarith
  let M : ℝ :=
    Real.exp (-a * (lam - 1 - Real.log lam)) /
      (Real.sqrt (2 * Real.pi) * (1 - lam) * Real.sqrt a)
  have hM_pos : 0 < M := by positivity
  have hP_eq : 1 - Real.regularizedUpperGamma a (lam * a) = M * (rG * (1 + ε₁)) := by
    rw [Real.regularizedUpperGamma_eq_one_sub ha_pos, sub_sub_cancel,
      TauCeti.regularizedGamma_eq_div, lowerIncompleteGamma_mul_eq_integral ha_pos hlam.1]
    have hI_eq : I = (1 + ε₁) / β := by
      dsimp [ε₁]; rw [add_sub_cancel, mul_div_cancel_left₀ _ hβ.ne']
    rw [show (∫ u in (0 : ℝ)..1, (1 - u) ^ (a - 1) * Real.exp (lam * a * u)) = I from rfl,
      hI_eq, show (lam * a) ^ a * Real.exp (-(lam * a)) * ((1 + ε₁) / β) / Real.Gamma a =
        ((lam * a) ^ a * Real.exp (-(lam * a)) / S) * rG * ((1 + ε₁) / β) by
          dsimp [rG]; field_simp [hS_pos.ne', hG_pos.ne'],
      prefactor_div_stirling_eq ha_pos hlam.1]
    dsimp [M, β]
    have hsqrt : Real.sqrt a / a = 1 / Real.sqrt a := by
      rw [div_eq_div_iff ha_pos.ne' (Real.sqrt_pos.2 ha_pos).ne', one_mul,
        Real.mul_self_sqrt ha_pos.le]
    calc Real.exp (-a * (lam - 1 - Real.log lam)) * Real.sqrt a / Real.sqrt (2 * Real.pi) * rG *
          ((1 + ε₁) / (a * (1 - lam)))
        = (Real.exp (-a * (lam - 1 - Real.log lam)) / (Real.sqrt (2 * Real.pi) * (1 - lam))) *
            (Real.sqrt a / a) * (rG * (1 + ε₁)) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ = (Real.exp (-a * (lam - 1 - Real.log lam)) / (Real.sqrt (2 * Real.pi) * (1 - lam))) *
            (1 / Real.sqrt a) * (rG * (1 + ε₁)) := by rw [hsqrt]
      _ = Real.exp (-a * (lam - 1 - Real.log lam)) /
            (Real.sqrt (2 * Real.pi) * (1 - lam) * Real.sqrt a) * (rG * (1 + ε₁)) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hP_eq, show M * (rG * (1 + ε₁)) - M = M * (rG * (1 + ε₁) - 1) by ring,
    abs_mul, abs_of_pos hM_pos]
  have hfac : |rG * (1 + ε₁) - 1| ≤ 13 * η := by
    have hε₂ : 0 ≤ 1 - rG := by linarith
    have hε₂_le : 1 - rG ≤ 1 / (12 * a) := by linarith
    have hε₂_le_η : 1 - rG ≤ (1 / 12) * η := by
      dsimp [η]
      have hpos2 : 0 < 1 / (a * (1 - lam) ^ 2) := by positivity
      linarith [show 1 / (12 * a) = (1 / 12) * (1 / a) by ring]
    have hid : rG * (1 + ε₁) - 1 = ε₁ - (1 - rG) - ε₁ * (1 - rG) := by ring
    have habs_prod : |ε₁ * (1 - rG)| ≤ (3 / 4) * η := by
      rw [abs_mul, abs_of_nonneg hε₂]
      calc |ε₁| * (1 - rG)
          ≤ (12 * η) * (1 / 24) :=
            mul_le_mul hε₁_abs (hε₂_le.trans (by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)) hε₂ (by positivity)
        _ = (1 / 2) * η := by ring
        _ ≤ (3 / 4) * η := by linarith
    rw [hid]
    calc |ε₁ - (1 - rG) - ε₁ * (1 - rG)|
        ≤ |ε₁ - (1 - rG)| + |ε₁ * (1 - rG)| := abs_sub _ _
      _ ≤ (|ε₁| + |1 - rG|) + |ε₁ * (1 - rG)| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ 12 * η + (1 / 12) * η + (3 / 4) * η := by
          rw [abs_of_nonneg hε₂]; linarith
      _ ≤ 13 * η := by linarith
  calc M * |rG * (1 + ε₁) - 1|
      ≤ M * (13 * η) := mul_le_mul_of_nonneg_left hfac hM_pos.le
    _ = 13 * M * η := by ring

/-- Pointwise and asymptotic counterexamples refuting the literal `λ - 1` denominator sign
written in `GinibreOvercrowdingRMTA2.tex`, line 971 (Lemma A.5, Part 2):
for all `λ ∈ (0, 1)` and `a > 0`, `Q(a, λa) < 1 < 1 - exp (-a(λ-1-log λ)) / (√(2π)(λ-1)√a)`,
and at `λ = 1 / 2` the asymptotic bound with `λ - 1` fails as `a → ∞`. -/
theorem incomplete_gamma_lower_asymp_sign_counterexample :
    (∀ {lam a : ℝ}, lam ∈ Ioo 0 1 → 0 < a →
      Real.regularizedUpperGamma a (lam * a) < 1 ∧
      1 < 1 - Real.exp (-a * (lam - 1 - Real.log lam)) /
        (Real.sqrt (2 * Real.pi) * (lam - 1) * Real.sqrt a)) ∧
    ¬ ∃ C > 0, ∃ A₀ ≥ (1 : ℝ), ∀ {a : ℝ}, A₀ ≤ a →
      |Real.regularizedUpperGamma a ((1 / 2) * a) -
        (1 - Real.exp (-a * ((1 / 2 : ℝ) - 1 - Real.log (1 / 2))) /
          (Real.sqrt (2 * Real.pi) * ((1 / 2 : ℝ) - 1) * Real.sqrt a))| ≤
        C * (Real.exp (-a * ((1 / 2 : ℝ) - 1 - Real.log (1 / 2))) /
          (Real.sqrt (2 * Real.pi) * |(1 / 2 : ℝ) - 1| * Real.sqrt a)) *
          (1 / a + 1 / (a * ((1 / 2 : ℝ) - 1) ^ 2)) := by
  refine ⟨fun {lam a} hlam ha ↦ ?_, ?_⟩
  · refine ⟨Real.regularizedUpperGamma_lt_one ha (mul_pos hlam.1 ha), ?_⟩
    have hneg : Real.sqrt (2 * Real.pi) * (lam - 1) * Real.sqrt a < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by positivity))
        (sub_neg.mpr hlam.2)) (Real.sqrt_pos.mpr ha)
    have hdiv : Real.exp (-a * (lam - 1 - Real.log lam)) /
        (Real.sqrt (2 * Real.pi) * (lam - 1) * Real.sqrt a) < 0 :=
      div_neg_of_pos_of_neg (Real.exp_pos _) hneg
    linarith
  · rintro ⟨C, hC, A₀, hA₀, hbd⟩
    let a : ℝ := max A₀ (5 * C + 1)
    have ha_A₀ : A₀ ≤ a := le_max_left _ _
    have ha_C : 5 * C + 1 ≤ a := le_max_right _ _
    have ha_pos : 0 < a := lt_of_lt_of_le (by linarith) ha_C
    have ha_gt : 5 * C < a := by linarith
    have h := hbd ha_A₀
    let E : ℝ := Real.exp (-a * ((1 / 2 : ℝ) - 1 - Real.log (1 / 2))) /
      (Real.sqrt (2 * Real.pi) * (1 / 2 : ℝ) * Real.sqrt a)
    have hE_pos : 0 < E := by positivity
    have hden_neg :
        Real.exp (-a * ((1 / 2 : ℝ) - 1 - Real.log (1 / 2))) /
          (Real.sqrt (2 * Real.pi) * ((1 / 2 : ℝ) - 1) * Real.sqrt a) = -E := by
      dsimp [E]; ring
    have hden_abs : |(1 / 2 : ℝ) - 1| = (1 / 2 : ℝ) := by norm_num
    have hQ_lt : Real.regularizedUpperGamma a ((1 / 2) * a) < 1 :=
      Real.regularizedUpperGamma_lt_one ha_pos (by positivity)
    have hlhs :
        E < |Real.regularizedUpperGamma a ((1 / 2) * a) -
          (1 - Real.exp (-a * ((1 / 2 : ℝ) - 1 - Real.log (1 / 2))) /
            (Real.sqrt (2 * Real.pi) * ((1 / 2 : ℝ) - 1) * Real.sqrt a))| := by
      rw [hden_neg, show Real.regularizedUpperGamma a ((1 / 2) * a) - (1 - -E) =
        -((1 - Real.regularizedUpperGamma a ((1 / 2) * a)) + E) by ring, abs_neg,
        abs_of_pos (by linarith)]
      linarith
    have hrhs_eq :
        C * (Real.exp (-a * ((1 / 2 : ℝ) - 1 - Real.log (1 / 2))) /
          (Real.sqrt (2 * Real.pi) * |(1 / 2 : ℝ) - 1| * Real.sqrt a)) *
          (1 / a + 1 / (a * ((1 / 2 : ℝ) - 1) ^ 2)) = E * (5 * C / a) := by
      rw [hden_abs]; dsimp [E]; field_simp [ha_pos.ne']; ring
    have h5C_lt : 5 * C / a < 1 := (div_lt_one ha_pos).mpr ha_gt
    have hrhs_lt : E * (5 * C / a) < E := by nlinarith
    linarith [h.trans_eq hrhs_eq]

/-! ### Integer-Order Erlang Series and Strict Monotonicity -/

/-- Finite Erlang tail series representation `Q(n, z) = exp (-z) * ∑_{k=0}^{n-1} z^k / k!`
for `n ≥ 1` and `z > 0`. -/
theorem series_rep_of_incomplete {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : 0 < z) :
    Real.regularizedUpperGamma n z =
      Real.exp (-z) * ∑ k ∈ Finset.range n, z ^ k / (k.factorial : ℝ) :=
  Real.regularizedUpperGamma_natCast (by omega) hz.le

/-- Strict monotonicity of `Q(n, z)` in integer order `n ≥ 1` for `z > 0`:
`Q(n, z) < Q(n + 1, z)`. -/
theorem incomplete_gamma_monotone {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : 0 < z) :
    Real.regularizedUpperGamma n z < Real.regularizedUpperGamma ((n + 1 : ℕ) : ℝ) z := by
  rw [series_rep_of_incomplete hn hz, series_rep_of_incomplete (by omega : 1 ≤ n + 1) hz,
    Finset.sum_range_succ, mul_add]
  have hterm : 0 < Real.exp (-z) * (z ^ n / (n.factorial : ℝ)) := by positivity
  linarith

/-! ### Appendix B: Subexponential Upper Bound for the Partition Function -/

/-- For any `k > 1`, the integer partition function satisfies `p(n) ≤ k ^ n` for all
sufficiently large `n : ℕ`. -/
theorem partition_function_bound {k : ℝ} (hk : 1 < k) :
    ∀ᶠ n : ℕ in atTop, (Fintype.card (Nat.Partition n) : ℝ) ≤ k ^ n := by
  have hk_pos : 0 < k := zero_lt_one.trans hk
  have hlog_pos : 0 < Real.log k := Real.log_pos hk
  let C : ℝ := Real.pi * Real.sqrt (2 / 3) / Real.log k
  have hC_nn : 0 ≤ C := by positivity
  refine eventually_atTop.2 ⟨Nat.ceil (C ^ 2) + 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hC_sq : C ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil (C ^ 2)).trans (by exact_mod_cast (by omega : Nat.ceil (C ^ 2) ≤ n))
  have hC_le : C ≤ Real.sqrt n := Real.le_sqrt_of_sq_le hC_sq
  have hexp_le : Real.pi * Real.sqrt (2 * (n : ℝ) / 3) ≤ (n : ℝ) * Real.log k := by
    have hsqrt_mul : Real.sqrt (2 * (n : ℝ) / 3) = Real.sqrt (2 / 3) * Real.sqrt n := by
      rw [show 2 * (n : ℝ) / 3 = (2 / 3) * (n : ℝ) by ring, Real.sqrt_mul (by norm_num)]
    rw [hsqrt_mul]
    have h1 : Real.pi * Real.sqrt (2 / 3) ≤ Real.sqrt n * Real.log k := by
      have h := (div_le_iff₀ hlog_pos).1 hC_le
      simpa [C] using h
    calc Real.pi * (Real.sqrt (2 / 3) * Real.sqrt n)
        = (Real.pi * Real.sqrt (2 / 3)) * Real.sqrt n := by ring
      _ ≤ (Real.sqrt n * Real.log k) * Real.sqrt n :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = (Real.sqrt n * Real.sqrt n) * Real.log k := by ring
      _ = (n : ℝ) * Real.log k := by rw [Real.mul_self_sqrt hn_pos.le]
  calc (Fintype.card (Nat.Partition n) : ℝ)
      ≤ Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) :=
        Nat.Partition.card_partition_le_exp n
    _ ≤ Real.exp ((n : ℝ) * Real.log k) := Real.exp_le_exp.2 hexp_le
    _ = (Real.exp (Real.log k)) ^ n := Real.exp_nat_mul (Real.log k) n
    _ = k ^ n := by rw [Real.exp_log hk_pos]

end Papers.arxiv_2511_12654

end

end
