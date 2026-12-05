module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuli Chen, Junyong Eom, Gen Nakamura, Goro
   Nishimura, "Direct inversion scheme of time-domain fluorescence diffuse optical tomography by
   asymptotic analysis of peak time", arXiv:2502.01037, https://arxiv.org/abs/2502.01037.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01037.ForwardModel

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-Lifetime Lévy Asymptotic Integral

This module formalizes the Laplace/Lévy saddle-point integral asymptotic for `asymptoticResponse`
from Chen, Eom, Nakamura, and Nishimura (`arXiv:2502.01037`, CC BY 4.0) under standard Lean
axioms, together with exact counterexamples identifying the sharp remainder order and upper-limit
separation condition.

## Main declarations

- `Papers.«arxiv-2502.01037».integral_asymptoticResponse_eq_setIntegral_Ioo`: equality of the
  interval integral on `0..t` and the open-interval set integral on `Set.Ioo 0 t`.
- `Papers.«arxiv-2502.01037».integrableOn_Ioi_asymptoticResponse`: half-line integrability of
  `asymptoticResponse`.
- `Papers.«arxiv-2502.01037».integral_Ioi_asymptoticResponse_asymp`: sharp half-line saddle-point
  asymptotic with remainder `O(λ^{-1/2} exp (-2 λ √k) f(λ / √k))`.
- `Papers.«arxiv-2502.01037».integral_asymptoticResponse_asymp`: sharp finite-horizon asymptotic on
  `0..t` under the separation condition `(1 + δ) λ / √k ≤ t`, with constants depending only on
  `(v, D, μa, β, δ)`.
- `Papers.«arxiv-2502.01037».integral_asymptoticResponse_counterexample_rem_order`: counterexample
  showing the second-order convexity remainder has exact order `Θ(λ^{-1/2} ...)` and exceeds
  `C λ^{-3/2} exp (-2 λ √k) f(λ / √k)`.
- `Papers.«arxiv-2502.01037».integral_asymptoticResponse_counterexample_tight_t`: counterexample
  showing `t = λ / √k + 1` misses at least `1 / 4` of the main term, falsifying both
  `O(λ^{-3/2} ...)` and `O(λ^{-1/2} ...)` without separation above the saddle.

## Source correspondence (`arXiv.tex`)

- Section 2.2 (Lemma 2.5 `\label{integralest}`, `\eqref{integralbehavior}`, lines 524–539):
  `integral_asymptoticResponse_eq_setIntegral_Ioo`, `integrableOn_Ioi_asymptoticResponse`,
  `integral_Ioi_asymptoticResponse_asymp`, `integral_asymptoticResponse_asymp`, and the two
  counterexamples.

## Formalization notes

- Remainder order in `\eqref{integralbehavior}`: the second-order Taylor remainder of
  `(x_{c3} / (x_{c3} + β v D s))^2` around the saddle `s₀ = λ / √k` scales as
  `Θ(λ^{-2}) (s - s₀)^2`, whose Lévy-weighted second moment scales as `Θ(λ)` relative to the
  main term, yielding `Θ(λ^{-1/2} exp (-2 λ √k) f(λ / √k))` rather than `O(λ^{-3/2} ...)`.
- Upper integration limit in Lemma 2.5: assuming only `t > λ k^{-1/2}` permits `t = λ k^{-1/2} + 1`,
  which truncates within `O(λ^{-1/2})` standard deviations of the saddle and loses a positive
  constant fraction of the main term; imposing `(1 + δ) λ k^{-1/2} ≤ t` with `δ > 0` makes the
  tail exponentially small in `λ`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2502_01037

private lemma norm_sub_sq_eq_sum_lli (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]

private lemma levy_exponent_sub_saddle {k lam s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    k * s + lam ^ 2 / s - 2 * lam * Real.sqrt k = k * (s - lam / Real.sqrt k) ^ 2 / s := by
  set p := Real.sqrt k; have hp : 0 < p := Real.sqrt_pos.mpr hk
  have hksq : k = p ^ 2 := (Real.sq_sqrt hk.le).symm
  rw [hksq]; field_simp [hs.ne', hp.ne']; ring

private lemma exp_neg_le_factorial_div {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.exp (-x) ≤ (Nat.factorial n : ℝ) / x ^ n := by
  rw [Real.exp_neg]
  exact (inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp x hx.le n)).trans_eq
    (by field_simp)

private lemma integrableOn_rpow_mul_levy_exp {k lam p : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    IntegrableOn (fun s : ℝ ↦ s ^ p * Real.exp (-(k * s + lam ^ 2 / s))) (Set.Ioi 0) := by
  let N : ℕ := ⌈|p|⌉₊
  have hp_lo : 0 ≤ p + (N : ℝ) := by linarith [neg_le_abs p, Nat.le_ceil |p|]
  have hp_hi : p ≤ (N : ℝ) := (le_abs_self p).trans (Nat.le_ceil |p|)
  let M : ℝ := max ((Nat.factorial N : ℝ) / lam ^ (2 * N))
    ((Nat.factorial N : ℝ) / (k / 2) ^ N)
  have hM : 0 ≤ M := by positivity
  have hmeas : Measurable (fun s : ℝ ↦ s ^ p * Real.exp (-(k * s + lam ^ 2 / s))) :=
    (measurable_id.pow_const p).mul (Real.measurable_exp.comp
      ((measurable_id.const_mul k).add (measurable_const.div measurable_id)).neg)
  refine ((integrableOn_exp_mul_Ioi (by linarith : -(k / 2) < 0) 0).const_mul M).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  have hrpow_nn : 0 ≤ s ^ p := Real.rpow_nonneg hs.le p
  rw [Real.norm_of_nonneg (mul_nonneg hrpow_nn (Real.exp_pos _).le),
    show Real.exp (-(k * s + lam ^ 2 / s)) =
      Real.exp (-lam ^ 2 / s) * Real.exp (-(k / 2) * s) * Real.exp (-(k / 2) * s) by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]
  by_cases hs1 : s ≤ 1
  · have hpow1 : s ^ (p + (N : ℝ)) ≤ 1 := Real.rpow_le_one hs.le hs1 hp_lo
    have hexp_lam : Real.exp (-lam ^ 2 / s) ≤
        (Nat.factorial N : ℝ) * s ^ N / lam ^ (2 * N) := by
      rw [show -lam ^ 2 / s = -(lam ^ 2 / s) by ring]
      exact (exp_neg_le_factorial_div (div_pos (sq_pos_of_pos hlam) hs) N).trans_eq
        (by rw [div_pow, ← pow_mul, mul_comm 2 N, div_div_eq_mul_div])
    have hsN : s ^ p * s ^ N = s ^ (p + (N : ℝ)) := by
      rw [← Real.rpow_natCast s N, ← Real.rpow_add hs]
    have hbd1 : s ^ p * Real.exp (-lam ^ 2 / s) ≤ M := by
      calc s ^ p * Real.exp (-lam ^ 2 / s)
          ≤ s ^ p * ((Nat.factorial N : ℝ) * s ^ N / lam ^ (2 * N)) :=
            mul_le_mul_of_nonneg_left hexp_lam hrpow_nn
        _ = ((Nat.factorial N : ℝ) / lam ^ (2 * N)) * s ^ (p + (N : ℝ)) := by rw [← hsN]; ring
        _ ≤ ((Nat.factorial N : ℝ) / lam ^ (2 * N)) * 1 :=
            mul_le_mul_of_nonneg_left hpow1 (by positivity)
        _ ≤ M := by rw [mul_one]; exact le_max_left _ _
    have hexp_k : Real.exp (-(k / 2) * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc s ^ p * (Real.exp (-lam ^ 2 / s) * Real.exp (-(k / 2) * s) * Real.exp (-(k / 2) * s))
        = (s ^ p * Real.exp (-lam ^ 2 / s)) * Real.exp (-(k / 2) * s) * Real.exp (-(k / 2) * s) :=
          by ring
      _ ≤ M * 1 * Real.exp (-(k / 2) * s) := by gcongr
      _ = M * Real.exp (-(k / 2) * s) := by ring
  · have hsp : s ^ p ≤ s ^ N := by
      rw [← Real.rpow_natCast s N]; exact Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hs1) hp_hi
    have hexp_k : Real.exp (-(k / 2) * s) ≤
        (Nat.factorial N : ℝ) / ((k / 2) ^ N * s ^ N) := by
      rw [show -(k / 2) * s = -((k / 2) * s) by ring]
      exact (exp_neg_le_factorial_div (mul_pos (by positivity : 0 < k / 2) hs) N).trans_eq
        (by rw [mul_pow])
    have hexp_lam : Real.exp (-lam ^ 2 / s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_div, neg_nonpos]; positivity)
    have hbd2 : s ^ p * Real.exp (-(k / 2) * s) ≤ M := by
      calc s ^ p * Real.exp (-(k / 2) * s)
          ≤ s ^ N * ((Nat.factorial N : ℝ) / ((k / 2) ^ N * s ^ N)) :=
            mul_le_mul hsp hexp_k (Real.exp_pos _).le (by positivity)
        _ = (Nat.factorial N : ℝ) / (k / 2) ^ N := by field_simp [hs.ne']
        _ ≤ M := le_max_right _ _
    calc s ^ p * (Real.exp (-lam ^ 2 / s) * Real.exp (-(k / 2) * s) * Real.exp (-(k / 2) * s))
        = Real.exp (-lam ^ 2 / s) * (s ^ p * Real.exp (-(k / 2) * s)) *
            Real.exp (-(k / 2) * s) := by ring
      _ ≤ 1 * M * Real.exp (-(k / 2) * s) := by gcongr
      _ = M * Real.exp (-(k / 2) * s) := by ring

private lemma integrableOn_poly_levy_exp {k lam : ℝ} (s₀ : ℝ) (hk : 0 < k) (hlam : 0 < lam) :
    IntegrableOn
      (fun s : ℝ ↦ (s - s₀) * s ^ (-(3 / 2 : ℝ)) * Real.exp (-(k * s + lam ^ 2 / s)))
      (Set.Ioi 0) := by
  refine ((integrableOn_rpow_mul_levy_exp (p := -(1 / 2 : ℝ)) hk hlam).sub
    ((integrableOn_rpow_mul_levy_exp (p := -(3 / 2 : ℝ)) hk hlam).const_mul s₀)).congr_fun
    (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
  simp only [Pi.sub_apply]
  have hs1 : s * s ^ (-(3 / 2 : ℝ)) = s ^ (-(1 / 2 : ℝ)) := by
    rw [show s * s ^ (-(3 / 2 : ℝ)) = s ^ (1 : ℝ) * s ^ (-(3 / 2 : ℝ)) by simp,
      ← Real.rpow_add hs]; norm_num
  rw [sub_mul, hs1]; ring

private lemma integrableOn_sq_levy_exp {k lam : ℝ} (s₀ : ℝ) (hk : 0 < k) (hlam : 0 < lam) :
    IntegrableOn
      (fun s : ℝ ↦ (s - s₀) ^ 2 * s ^ (-(3 / 2 : ℝ)) * Real.exp (-(k * s + lam ^ 2 / s)))
      (Set.Ioi 0) := by
  refine (((integrableOn_rpow_mul_levy_exp (p := 1 / 2) hk hlam).sub
    ((integrableOn_rpow_mul_levy_exp (p := -(1 / 2 : ℝ)) hk hlam).const_mul (2 * s₀))).add
    ((integrableOn_rpow_mul_levy_exp (p := -(3 / 2 : ℝ)) hk hlam).const_mul (s₀ ^ 2))).congr_fun
    (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
  simp only [Pi.add_apply, Pi.sub_apply]
  have hsp2 : s ^ 2 * s ^ (-(3 / 2 : ℝ)) = s ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs]; norm_num
  have hsp1 : s * s ^ (-(3 / 2 : ℝ)) = s ^ (-(1 / 2 : ℝ)) := by
    rw [show s * s ^ (-(3 / 2 : ℝ)) = s ^ (1 : ℝ) * s ^ (-(3 / 2 : ℝ)) by simp,
      ← Real.rpow_add hs]; norm_num
  rw [← hsp2, ← hsp1]; ring

private lemma robinAsympFactor_taylor_id {h a s₀ s : ℝ} (hhs₀ : h + a * s₀ ≠ 0)
    (hhs : h + a * s ≠ 0) :
    (h / (h + a * s)) ^ 2 - (h / (h + a * s₀)) ^ 2 -
        (-2 * a * h ^ 2 / (h + a * s₀) ^ 3) * (s - s₀) =
      a ^ 2 * h ^ 2 * (s - s₀) ^ 2 * (3 * h + a * s₀ + 2 * a * s) /
        ((h + a * s) ^ 2 * (h + a * s₀) ^ 3) := by
  field_simp [hhs₀, hhs]; ring

private lemma robinAsympFactor_rem_nonneg {h a s₀ s : ℝ} (hh : 0 < h) (ha : 0 < a)
    (hs₀ : 0 < s₀) (hs : 0 < s) :
    0 ≤ (h / (h + a * s)) ^ 2 - (h / (h + a * s₀)) ^ 2 -
      (-2 * a * h ^ 2 / (h + a * s₀) ^ 3) * (s - s₀) := by
  rw [robinAsympFactor_taylor_id (by positivity) (by positivity)]; positivity

private lemma robinAsympFactor_rem_le_of_ge_half {h a s₀ s : ℝ} (hh : 0 < h) (ha : 0 < a)
    (hs₀ : 0 < s₀) (hs : s₀ / 2 ≤ s) :
    (h / (h + a * s)) ^ 2 - (h / (h + a * s₀)) ^ 2 -
        (-2 * a * h ^ 2 / (h + a * s₀) ^ 3) * (s - s₀) ≤
      (h / (h + a * s₀)) ^ 2 * (8 / s₀ ^ 2) * (s - s₀) ^ 2 := by
  have h1 : 0 < h + a * s₀ := by positivity
  have hs_pos : 0 < s := by linarith
  have h2 : 0 < h + a * s := by positivity
  rw [robinAsympFactor_taylor_id h1.ne' h2.ne',
    show a ^ 2 * h ^ 2 * (s - s₀) ^ 2 * (3 * h + a * s₀ + 2 * a * s) /
        ((h + a * s) ^ 2 * (h + a * s₀) ^ 3) =
      (h / (h + a * s₀)) ^ 2 *
        (2 * a ^ 2 / ((h + a * s) * (h + a * s₀)) + a ^ 2 / (h + a * s) ^ 2) *
        (s - s₀) ^ 2 by field_simp [h1.ne', h2.ne']; ring]
  have has0 : a * s₀ ≤ h + a * s₀ := by linarith
  have has : a * s₀ / 2 ≤ h + a * s := by nlinarith
  have has0_nn : 0 ≤ a * s₀ := by positivity
  have has_nn : 0 ≤ a * s₀ / 2 := by positivity
  have h2_nn : 0 ≤ h + a * s := le_trans has_nn has
  have ht1 : 2 * a ^ 2 / ((h + a * s) * (h + a * s₀)) ≤ 4 / s₀ ^ 2 :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul has has0 has0_nn h2_nn)).trans_eq
      (by field_simp [ha.ne', hs₀.ne']; ring)
  have ht2 : a ^ 2 / (h + a * s) ^ 2 ≤ 4 / s₀ ^ 2 :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (sq_le_sq' (by linarith) has)).trans_eq (by field_simp [ha.ne', hs₀.ne']; ring)
  have hsum_le : 2 * a ^ 2 / ((h + a * s) * (h + a * s₀)) + a ^ 2 / (h + a * s) ^ 2 ≤
      8 / s₀ ^ 2 := (add_le_add ht1 ht2).trans_eq (by ring)
  gcongr

private lemma robinAsympFactor_rem_le_of_lt_half {h a s₀ s : ℝ} (hh : 0 < h) (ha : 0 < a)
    (hs₀ : 0 < s₀) (hs0 : 0 < s) (hs : s < s₀ / 2) :
    (h / (h + a * s)) ^ 2 - (h / (h + a * s₀)) ^ 2 -
        (-2 * a * h ^ 2 / (h + a * s₀) ^ 3) * (s - s₀) ≤
      (h / (h + a * s₀)) ^ 2 * ((9 / 4 : ℝ) * (s₀ / s) ^ 2) := by
  have h1 : 0 < h + a * s₀ := by positivity
  have h2 : 0 < h + a * s := by positivity
  have htan : 0 ≤ (h / (h + a * s₀)) ^ 2 + (-2 * a * h ^ 2 / (h + a * s₀) ^ 3) * (s - s₀) := by
    have hdiff : 0 ≤ s₀ - s := by linarith
    rw [show (h / (h + a * s₀)) ^ 2 + (-2 * a * h ^ 2 / (h + a * s₀) ^ 3) * (s - s₀) =
      (h / (h + a * s₀)) ^ 2 + 2 * a * h ^ 2 / (h + a * s₀) ^ 3 * (s₀ - s) by ring]
    positivity
  have hratio_nn : 0 ≤ h / (h + a * s) := by positivity
  have hratio : h / (h + a * s) ≤ (h / (h + a * s₀)) * ((3 / 2 : ℝ) * (s₀ / s)) := by
    rw [show (h / (h + a * s₀)) * ((3 / 2 : ℝ) * (s₀ / s)) =
        (3 * h * s₀) / (2 * s * (h + a * s₀)) by field_simp [h1.ne', hs0.ne'],
      div_le_div_iff₀ h2 (by positivity)]
    nlinarith [mul_pos hh (show 0 < s₀ - 2 * s by linarith),
      mul_pos (by positivity : 0 < a * s) hs₀]
  have hsq : (h / (h + a * s)) ^ 2 ≤ ((h / (h + a * s₀)) * ((3 / 2 : ℝ) * (s₀ / s))) ^ 2 :=
    sq_le_sq' (by linarith) hratio
  exact (by linarith : (h / (h + a * s)) ^ 2 - (h / (h + a * s₀)) ^ 2 -
    (-2 * a * h ^ 2 / (h + a * s₀) ^ 3) * (s - s₀) ≤ (h / (h + a * s)) ^ 2).trans
    (hsq.trans_eq (by ring))

private lemma mainTerm_eq_pref_mul_integral_Ioi {v D μa β c : ℝ} (hv : 0 < v) (hD : 0 < D)
    (hμa : 0 < μa) {xd xs xc : EuclideanSpace ℝ (Fin 3)} (hxd : xd ∈ boundaryPlane)
    (hxs : xs ∈ boundaryPlane) (hxc : xc ∈ upperHalfSpace) :
    let k := absorptionRate v μa
    let lam := distParam v D xd xs xc
    let s₀ := lam / Real.sqrt k
    k ^ (-(3 / 4 : ℝ)) * Real.sqrt (Real.pi * lam) * Real.exp (-2 * lam * Real.sqrt k) *
        asymptoticAmplitude v D β c xd xs xc s₀ =
      (asymptoticPrefactor v D c xd xs xc * (xc 2 / (xc 2 + β * v * D * s₀)) ^ 2) *
        ∫ s in Set.Ioi 0, s ^ (-(3 / 2 : ℝ)) * Real.exp (-(k * s + lam ^ 2 / s)) := by
  intro k lam s₀
  have hk : 0 < k := absorptionRate_pos hv hμa
  have hlam : 0 < lam := distParam_pos hv hD hxd hxs hxc
  rw [integral_Ioi_levy_laplace hk hlam, asymptoticAmplitude_def]
  have hrpow_s₀ : s₀ ^ (-(3 / 2 : ℝ)) = lam ^ (-(3 / 2 : ℝ)) * k ^ (3 / 4 : ℝ) := by
    dsimp [s₀]
    rw [Real.div_rpow hlam.le (Real.sqrt_nonneg k), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hk.le, show (1 / 2 : ℝ) * -(3 / 2 : ℝ) = -(3 / 4 : ℝ) by norm_num,
      div_eq_mul_inv, ← Real.rpow_neg hk.le, neg_neg]
  have hrpow_lam : Real.sqrt (Real.pi * lam) * lam ^ (-(3 / 2 : ℝ)) =
      Real.sqrt Real.pi / lam := by
    rw [Real.sqrt_mul Real.pi_pos.le, mul_assoc, Real.sqrt_eq_rpow lam, ← Real.rpow_add hlam,
      show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv]
  have hrpow_k : k ^ (-(3 / 4 : ℝ)) * k ^ (3 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add hk, neg_add_cancel, Real.rpow_zero]
  rw [hrpow_s₀]
  calc k ^ (-(3 / 4 : ℝ)) * Real.sqrt (Real.pi * lam) * Real.exp (-2 * lam * Real.sqrt k) *
        (asymptoticPrefactor v D c xd xs xc * (lam ^ (-(3 / 2 : ℝ)) * k ^ (3 / 4 : ℝ)) *
          (xc 2 / (xc 2 + β * v * D * s₀)) ^ 2)
      = (asymptoticPrefactor v D c xd xs xc * (xc 2 / (xc 2 + β * v * D * s₀)) ^ 2) *
          ((k ^ (-(3 / 4 : ℝ)) * k ^ (3 / 4 : ℝ)) *
            (Real.sqrt (Real.pi * lam) * lam ^ (-(3 / 2 : ℝ))) *
            Real.exp (-2 * lam * Real.sqrt k)) := by ring
    _ = _ := by rw [hrpow_k, one_mul, hrpow_lam]

/-- Equality of the interval integral of `asymptoticResponse` over `0..t` and its open-interval
set integral over `Set.Ioo 0 t` for `0 ≤ t`. -/
theorem integral_asymptoticResponse_eq_setIntegral_Ioo (v D μa β c : ℝ)
    (xd xs xc : EuclideanSpace ℝ (Fin 3)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, asymptoticResponse v D μa β c xd xs xc s) =
      ∫ s in Set.Ioo 0 t, asymptoticResponse v D μa β c xd xs xc s := by
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]

/-- Half-line integrability of `asymptoticResponse` on `Set.Ioi 0` for positive physical
parameters, boundary source/detector positions, and interior target. -/
theorem integrableOn_Ioi_asymptoticResponse {v D μa β : ℝ} (hv : 0 < v) (hD : 0 < D)
    (hμa : 0 < μa) (hβ : 0 ≤ β) (c : ℝ) {xd xs xc : EuclideanSpace ℝ (Fin 3)}
    (hxd : xd ∈ boundaryPlane) (hxs : xs ∈ boundaryPlane) (hxc : xc ∈ upperHalfSpace) :
    IntegrableOn (asymptoticResponse v D μa β c xd xs xc) (Set.Ioi 0) := by
  set k := absorptionRate v μa
  set lam := distParam v D xd xs xc
  set C₀ := asymptoticPrefactor v D c xd xs xc
  have hk : 0 < k := absorptionRate_pos hv hμa
  have hlam : 0 < lam := distParam_pos hv hD hxd hxs hxc
  have hh : 0 < xc 2 := (mem_upperHalfSpace_iff xc).mp hxc
  have hmeas : Measurable (asymptoticResponse v D μa β c xd xs xc) := by
    rw [show asymptoticResponse v D μa β c xd xs xc = fun s : ℝ ↦
        C₀ * (s ^ (-(3 / 2 : ℝ)) * Real.exp (-(k * s + lam ^ 2 / s))) *
          (xc 2 / (xc 2 + β * v * D * s)) ^ 2 by
      ext s; rw [asymptoticResponse_eq_exp_mul_amplitude, asymptoticAmplitude_def]; ring]
    exact (measurable_const.mul ((measurable_id.pow_const _).mul (Real.measurable_exp.comp
      ((measurable_id.const_mul k).add (measurable_const.div measurable_id)).neg))).mul
      ((measurable_const.div (measurable_const.add (measurable_id.const_mul _))).pow_const 2)
  refine ((integrableOn_rpow_mul_levy_exp (p := -(3 / 2 : ℝ)) hk hlam).const_mul |C₀|).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  rw [asymptoticResponse_eq_exp_mul_amplitude, asymptoticAmplitude_def]
  have hR_le : (xc 2 / (xc 2 + β * v * D * s)) ^ 2 ≤ 1 := by
    have hden : 0 < xc 2 + β * v * D * s := by positivity
    have hle1 : xc 2 / (xc 2 + β * v * D * s) ≤ 1 := (div_le_one hden).mpr
      (by nlinarith [mul_nonneg (mul_nonneg hβ hv.le) (mul_nonneg hD.le hs.le)])
    exact (sq_le_one_iff_abs_le_one _).mpr (by rw [abs_of_nonneg (by positivity)]; exact hle1)
  have hrpow_nn : 0 ≤ s ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hs.le _
  calc ‖Real.exp (-(k * s + lam ^ 2 / s)) * (C₀ * s ^ (-(3 / 2 : ℝ)) *
          (xc 2 / (xc 2 + β * v * D * s)) ^ 2)‖
      = |C₀ * (s ^ (-(3 / 2 : ℝ)) * Real.exp (-(k * s + lam ^ 2 / s))) *
          (xc 2 / (xc 2 + β * v * D * s)) ^ 2| := by rw [Real.norm_eq_abs]; ring_nf
    _ = |C₀| * (s ^ (-(3 / 2 : ℝ)) * Real.exp (-(k * s + lam ^ 2 / s))) *
          (xc 2 / (xc 2 + β * v * D * s)) ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hrpow_nn (Real.exp_pos _).le),
          abs_of_nonneg (sq_nonneg (xc 2 / (xc 2 + β * v * D * s)))]
    _ ≤ |C₀| * (s ^ (-(3 / 2 : ℝ)) * Real.exp (-(k * s + lam ^ 2 / s))) * 1 :=
        mul_le_mul_of_nonneg_left hR_le (by positivity)
    _ = |C₀| * (s ^ (-(3 / 2 : ℝ)) * Real.exp (-(k * s + lam ^ 2 / s))) := mul_one _

private lemma integral_Ioi_asymptoticResponse_sub_main_eq {v D μa β c : ℝ} (hv : 0 < v)
    (hD : 0 < D) (hμa : 0 < μa) (hβ : 0 ≤ β) {xd xs xc : EuclideanSpace ℝ (Fin 3)}
    (hxd : xd ∈ boundaryPlane) (hxs : xs ∈ boundaryPlane) (hxc : xc ∈ upperHalfSpace) :
    let k := absorptionRate v μa
    let lam := distParam v D xd xs xc
    let s₀ := lam / Real.sqrt k
    let C₀ := asymptoticPrefactor v D c xd xs xc
    let h := xc 2
    let a := β * v * D
    (∫ s in Set.Ioi 0, asymptoticResponse v D μa β c xd xs xc s) -
        k ^ (-(3 / 4 : ℝ)) * Real.sqrt (Real.pi * lam) * Real.exp (-2 * lam * Real.sqrt k) *
          asymptoticAmplitude v D β c xd xs xc s₀ =
      ∫ s in Set.Ioi 0,
        C₀ * ((h / (h + a * s)) ^ 2 - (h / (h + a * s₀)) ^ 2 -
            (-2 * a * h ^ 2 / (h + a * s₀) ^ 3) * (s - s₀)) *
          (s ^ (-(3 / 2 : ℝ)) * Real.exp (-(k * s + lam ^ 2 / s))) := by
  intro k lam s₀ C₀ h a
  have hk : 0 < k := absorptionRate_pos hv hμa
  have hlam : 0 < lam := distParam_pos hv hD hxd hxs hxc
  let g : ℝ → ℝ := fun s ↦ s ^ (-(3 / 2 : ℝ)) * Real.exp (-(k * s + lam ^ 2 / s))
  let R₀ : ℝ := (h / (h + a * s₀)) ^ 2
  let R'₀ : ℝ := -2 * a * h ^ 2 / (h + a * s₀) ^ 3
  have hint_ua : IntegrableOn (asymptoticResponse v D μa β c xd xs xc) (Set.Ioi 0) :=
    integrableOn_Ioi_asymptoticResponse hv hD hμa hβ c hxd hxs hxc
  have hint_g : IntegrableOn g (Set.Ioi 0) := integrableOn_rpow_mul_levy_exp hk hlam
  have hint_lin : IntegrableOn (fun s ↦ C₀ * R'₀ * ((s - s₀) * g s)) (Set.Ioi 0) :=
    (integrableOn_poly_levy_exp s₀ hk hlam).congr_fun
      (fun s _ ↦ by dsimp [g]; ring) measurableSet_Ioi |>.const_mul (C₀ * R'₀)
  have hmain_eq : k ^ (-(3 / 4 : ℝ)) * Real.sqrt (Real.pi * lam) *
        Real.exp (-2 * lam * Real.sqrt k) * asymptoticAmplitude v D β c xd xs xc s₀ =
      ∫ s in Set.Ioi 0, (C₀ * R₀) * g s := by
    rw [integral_const_mul]; exact mainTerm_eq_pref_mul_integral_Ioi hv hD hμa hxd hxs hxc
  have hlin_zero : (∫ s in Set.Ioi 0, C₀ * R'₀ * ((s - s₀) * g s)) = 0 := by
    rw [integral_const_mul]
    have hz := integral_Ioi_levy_laplace_centered_first hk hlam
    rw [show (∫ s in Set.Ioi 0, (s - s₀) * g s) = 0 from by
      simpa only [g, s₀, mul_assoc] using hz, mul_zero]
  have hsub_int : (∫ s in Set.Ioi 0, asymptoticResponse v D μa β c xd xs xc s) -
      ∫ s in Set.Ioi 0, ((C₀ * R₀) * g s + C₀ * R'₀ * ((s - s₀) * g s)) =
      ∫ s in Set.Ioi 0,
        (asymptoticResponse v D μa β c xd xs xc s -
          ((C₀ * R₀) * g s + C₀ * R'₀ * ((s - s₀) * g s))) :=
    (integral_sub hint_ua ((hint_g.const_mul (C₀ * R₀)).add hint_lin)).symm
  rw [hmain_eq,
    show (∫ s in Set.Ioi 0, asymptoticResponse v D μa β c xd xs xc s) -
          ∫ s in Set.Ioi 0, (C₀ * R₀) * g s =
        (∫ s in Set.Ioi 0, asymptoticResponse v D μa β c xd xs xc s) -
          ∫ s in Set.Ioi 0, ((C₀ * R₀) * g s + C₀ * R'₀ * ((s - s₀) * g s)) by
        rw [integral_add (hint_g.const_mul (C₀ * R₀)) hint_lin, hlin_zero, add_zero],
    hsub_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [asymptoticResponse_eq_exp_mul_amplitude, asymptoticAmplitude_def]
  dsimp [g, R₀, R'₀, C₀, h, a, s₀, k, lam]; ring

/-- Sharp half-line saddle-point asymptotic for `asymptoticResponse`:
`∫_0^∞ u_m^a(s) ds = k^{-3/4} (π λ)^{1/2} exp (-2 λ √k) f(λ / √k)` up to remainder
`O(λ^{-1/2} exp (-2 λ √k) f(λ / √k))`, with uniform constants `(C, Λ₀)` depending only on
`(v, D, μa)`. -/
theorem integral_Ioi_asymptoticResponse_asymp {v D μa β : ℝ} (hv : 0 < v) (hD : 0 < D)
    (hμa : 0 < μa) (hβ : 0 < β) :
    ∃ (C : ℝ) (Λ₀ : ℝ), 0 < C ∧ 0 < Λ₀ ∧
      ∀ (c : ℝ) (xd xs xc : EuclideanSpace ℝ (Fin 3)),
        0 < c → xd ∈ boundaryPlane → xs ∈ boundaryPlane → xc ∈ upperHalfSpace →
        Λ₀ ≤ distParam v D xd xs xc →
        |(∫ s in Set.Ioi 0, asymptoticResponse v D μa β c xd xs xc s) -
            (absorptionRate v μa) ^ (-(3 / 4 : ℝ)) *
              Real.sqrt (Real.pi * distParam v D xd xs xc) *
              Real.exp (-2 * distParam v D xd xs xc * Real.sqrt (absorptionRate v μa)) *
              asymptoticAmplitude v D β c xd xs xc
                (distParam v D xd xs xc / Real.sqrt (absorptionRate v μa))| ≤
          C * (distParam v D xd xs xc) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-2 * distParam v D xd xs xc * Real.sqrt (absorptionRate v μa)) *
            asymptoticAmplitude v D β c xd xs xc
              (distParam v D xd xs xc / Real.sqrt (absorptionRate v μa)) := by
  set k := absorptionRate v μa
  have hk : 0 < k := absorptionRate_pos hv hμa
  let C : ℝ := 4 * Real.sqrt Real.pi * k ^ (-(5 / 4 : ℝ)) + 6912 * k ^ (-(5 / 2 : ℝ))
  refine ⟨C, 1, by dsimp [C]; positivity, zero_lt_one, ?_⟩
  intro c xd xs xc hc hxd hxs hxc hlam1
  set lam := distParam v D xd xs xc
  set s₀ := lam / Real.sqrt k
  set C₀ := asymptoticPrefactor v D c xd xs xc
  set h := xc 2
  set a := β * v * D
  have hlam : 0 < lam := by linarith
  have hs₀ : 0 < s₀ := div_pos hlam (Real.sqrt_pos.mpr hk)
  have hC₀ : 0 < C₀ := asymptoticPrefactor_pos hv hD hc hxd hxs hxc
  have hh : 0 < h := (mem_upperHalfSpace_iff xc).mp hxc
  have ha : 0 < a := by dsimp [a]; positivity
  let R₀ : ℝ := (h / (h + a * s₀)) ^ 2
  let R'₀ : ℝ := -2 * a * h ^ 2 / (h + a * s₀) ^ 3
  let g : ℝ → ℝ := fun s ↦ s ^ (-(3 / 2 : ℝ)) * Real.exp (-(k * s + lam ^ 2 / s))
  let E : ℝ → ℝ := fun s ↦ (h / (h + a * s)) ^ 2 - R₀ - R'₀ * (s - s₀)
  let Frem : ℝ → ℝ := fun s ↦ C₀ * E s * g s
  have hint_ua : IntegrableOn (asymptoticResponse v D μa β c xd xs xc) (Set.Ioi 0) :=
    integrableOn_Ioi_asymptoticResponse hv hD hμa hβ.le c hxd hxs hxc
  have hint_g : IntegrableOn g (Set.Ioi 0) := integrableOn_rpow_mul_levy_exp hk hlam
  have hint_lin : IntegrableOn (fun s ↦ C₀ * R'₀ * ((s - s₀) * g s)) (Set.Ioi 0) :=
    (integrableOn_poly_levy_exp s₀ hk hlam).congr_fun
      (fun s _ ↦ by dsimp [g]; ring) measurableSet_Ioi |>.const_mul (C₀ * R'₀)
  have hint_rem : IntegrableOn Frem (Set.Ioi 0) := by
    refine ((hint_ua.sub (hint_g.const_mul (C₀ * R₀))).sub hint_lin).congr_fun
      (fun s _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    rw [asymptoticResponse_eq_exp_mul_amplitude, asymptoticAmplitude_def]
    dsimp [Frem, E, R₀, R'₀, g, C₀, h, a, s₀, k, lam]; ring
  have hrem_nn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ Frem s := fun s hs ↦ by
    have hE := robinAsympFactor_rem_nonneg hh ha hs₀ hs
    have hg : 0 ≤ g s := mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le
    dsimp [Frem]; positivity
  have hsplit : (∫ s in Set.Ioi 0, Frem s) =
      (∫ s in Set.Ioo 0 (s₀ / 2), Frem s) + ∫ s in Set.Ioi (s₀ / 2), Frem s := by
    rw [(Set.Ioc_union_Ioi_eq_Ioi (by positivity : 0 ≤ s₀ / 2)).symm,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_rem.mono_set Set.Ioc_subset_Ioi_self)
        (hint_rem.mono_set (Set.Ioi_subset_Ioi (by positivity))),
      integral_Ioc_eq_integral_Ioo]
  have hf_rel : C₀ * R₀ =
      asymptoticAmplitude v D β c xd xs xc s₀ * s₀ ^ (3 / 2 : ℝ) := by
    rw [asymptoticAmplitude_def]
    dsimp [C₀, R₀, h, a]
    have hpow : s₀ ^ (-(3 / 2 : ℝ)) * s₀ ^ (3 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hs₀, neg_add_cancel, Real.rpow_zero]
    calc C₀ * (xc 2 / (xc 2 + β * v * D * s₀)) ^ 2
        = C₀ * (s₀ ^ (-(3 / 2 : ℝ)) * s₀ ^ (3 / 2 : ℝ)) *
            (xc 2 / (xc 2 + β * v * D * s₀)) ^ 2 := by rw [hpow, mul_one]
      _ = _ := by ring
  have h_right : ∫ s in Set.Ioi (s₀ / 2), Frem s ≤
      (4 * Real.sqrt Real.pi * k ^ (-(5 / 4 : ℝ))) * lam ^ (-(1 / 2 : ℝ)) *
        Real.exp (-2 * lam * Real.sqrt k) * asymptoticAmplitude v D β c xd xs xc s₀ := by
    let maj : ℝ → ℝ := fun s ↦
      (C₀ * R₀ * (8 / s₀ ^ 2)) * ((s - s₀) ^ 2 * s ^ (-(3 / 2 : ℝ)) *
        Real.exp (-(k * s + lam ^ 2 / s)))
    have hint_maj : IntegrableOn maj (Set.Ioi 0) :=
      (integrableOn_sq_levy_exp s₀ hk hlam).const_mul (C₀ * R₀ * (8 / s₀ ^ 2))
    have hpt : ∫ s in Set.Ioi (s₀ / 2), Frem s ≤ ∫ s in Set.Ioi (s₀ / 2), maj s := by
      refine setIntegral_mono_on (hint_rem.mono_set (Set.Ioi_subset_Ioi (by positivity)))
        (hint_maj.mono_set (Set.Ioi_subset_Ioi (by positivity))) measurableSet_Ioi fun s hs ↦ ?_
      have hs_pos : 0 < s := lt_trans (by positivity : 0 < s₀ / 2) hs
      have hE := robinAsympFactor_rem_le_of_ge_half hh ha hs₀ (le_of_lt hs)
      have hg : 0 ≤ g s := mul_nonneg (Real.rpow_nonneg hs_pos.le _) (Real.exp_pos _).le
      dsimp [Frem, maj, g]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hC₀.le) hg).trans_eq (by ring)
    have hfull : ∫ s in Set.Ioi (s₀ / 2), maj s ≤ ∫ s in Set.Ioi 0, maj s := by
      refine setIntegral_mono_set hint_maj (ae_restrict_of_forall_mem measurableSet_Ioi
        fun s hs ↦ ?_) (Set.Ioi_subset_Ioi (by positivity)).eventuallySubset
      dsimp [maj]; have : 0 ≤ s ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hs.le _; positivity
    have heval : ∫ s in Set.Ioi 0, maj s =
        (4 * Real.sqrt Real.pi * k ^ (-(5 / 4 : ℝ))) * lam ^ (-(1 / 2 : ℝ)) *
          Real.exp (-2 * lam * Real.sqrt k) * asymptoticAmplitude v D β c xd xs xc s₀ := by
      dsimp [maj]
      rw [integral_const_mul, integral_Ioi_levy_laplace_centered_second hk hlam, hf_rel]
      have hpow_s₀ : s₀ ^ (3 / 2 : ℝ) / s₀ ^ 2 = lam ^ (-(1 / 2 : ℝ)) * k ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast s₀ 2, ← Real.rpow_sub hs₀,
          show (3 / 2 : ℝ) - (2 : ℕ) = -(1 / 2 : ℝ) by norm_num]
        dsimp [s₀]
        rw [Real.div_rpow hlam.le (Real.sqrt_nonneg k), Real.sqrt_eq_rpow,
          ← Real.rpow_mul hk.le, show (1 / 2 : ℝ) * -(1 / 2 : ℝ) = -(1 / 4 : ℝ) by norm_num,
          div_eq_mul_inv, ← Real.rpow_neg hk.le, neg_neg]
      have hpow_k : k ^ (1 / 4 : ℝ) * k ^ (-(3 / 2 : ℝ)) = k ^ (-(5 / 4 : ℝ)) := by
        rw [← Real.rpow_add hk]; norm_num
      calc asymptoticAmplitude v D β c xd xs xc s₀ * s₀ ^ (3 / 2 : ℝ) * (8 / s₀ ^ 2) *
            ((Real.sqrt Real.pi / 2) * k ^ (-(3 / 2 : ℝ)) * Real.exp (-2 * lam * Real.sqrt k))
          = (4 * Real.sqrt Real.pi) * (s₀ ^ (3 / 2 : ℝ) / s₀ ^ 2) * k ^ (-(3 / 2 : ℝ)) *
              Real.exp (-2 * lam * Real.sqrt k) * asymptoticAmplitude v D β c xd xs xc s₀ := by
              ring
        _ = (4 * Real.sqrt Real.pi) * lam ^ (-(1 / 2 : ℝ)) *
              (k ^ (1 / 4 : ℝ) * k ^ (-(3 / 2 : ℝ))) * Real.exp (-2 * lam * Real.sqrt k) *
              asymptoticAmplitude v D β c xd xs xc s₀ := by rw [hpow_s₀]; ring
        _ = _ := by rw [hpow_k]; ring
    exact hpt.trans (hfull.trans_eq heval)
  have h_left : ∫ s in Set.Ioo 0 (s₀ / 2), Frem s ≤
      (6912 * k ^ (-(5 / 2 : ℝ))) * lam ^ (-(1 / 2 : ℝ)) *
        Real.exp (-2 * lam * Real.sqrt k) * asymptoticAmplitude v D β c xd xs xc s₀ := by
    let B : ℝ := C₀ * R₀ * (9 / 4 : ℝ) * 6144 * s₀ ^ (5 / 2 : ℝ) * lam ^ (-8 : ℝ) *
      Real.exp (-2 * lam * Real.sqrt k)
    have hpt_bd : ∀ s ∈ Set.Ioo (0 : ℝ) (s₀ / 2), ‖Frem s‖ ≤ B := by
      intro s hs
      have hs_pos : 0 < s := hs.1
      rw [Real.norm_of_nonneg (hrem_nn s hs_pos)]
      have hE := robinAsympFactor_rem_le_of_lt_half hh ha hs₀ hs_pos hs.2
      have hdiff_sq : s₀ ^ 2 / 4 ≤ (s - s₀) ^ 2 := by nlinarith [hs.1, hs.2]
      have hexp_arg : lam ^ 2 / (4 * s) ≤ k * (s - s₀) ^ 2 / s := by
        have hks₀ : k * s₀ ^ 2 = lam ^ 2 := by
          dsimp [s₀]; rw [div_pow, Real.sq_sqrt hk.le]; field_simp [hk.ne']
        rw [div_le_div_iff₀ (by positivity) hs_pos]; nlinarith [mul_pos hk hs_pos]
      have hexp_eq : Real.exp (-(k * s + lam ^ 2 / s)) =
          Real.exp (-2 * lam * Real.sqrt k) * Real.exp (-(k * (s - s₀) ^ 2 / s)) := by
        rw [← Real.exp_add]; congr 1
        have hsub := levy_exponent_sub_saddle (lam := lam) hk hs_pos
        dsimp [s₀] at hsub ⊢; linarith
      have hexp_bd : Real.exp (-(k * (s - s₀) ^ 2 / s)) ≤ 6144 * s ^ 4 / lam ^ 8 := by
        calc Real.exp (-(k * (s - s₀) ^ 2 / s))
            ≤ Real.exp (-(lam ^ 2 / (4 * s))) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ (Nat.factorial 4 : ℝ) / (lam ^ 2 / (4 * s)) ^ 4 :=
              exp_neg_le_factorial_div (by positivity) 4
          _ = 6144 * s ^ 4 / lam ^ 8 := by
              rw [show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial], div_pow, ← pow_mul]
              field_simp [hs_pos.ne', hlam.ne']; ring
      have hpow_s : s ^ 2 * s ^ (-(3 / 2 : ℝ)) = s ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs_pos]; norm_num
      have hs_half : s ^ (1 / 2 : ℝ) ≤ s₀ ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hs_pos.le (by linarith [hs.2]) (by norm_num)
      have hs₀_52 : s₀ ^ 2 * s₀ ^ (1 / 2 : ℝ) = s₀ ^ (5 / 2 : ℝ) := by
        rw [← Real.rpow_natCast s₀ 2, ← Real.rpow_add hs₀]; norm_num
      have hlam_rpow : (lam ^ 8)⁻¹ = lam ^ (-8 : ℝ) := by
        rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlam.le, Real.rpow_natCast]
      have hrpow_nn : 0 ≤ s ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hs_pos.le _
      have hR_nn : 0 ≤ R₀ * ((9 / 4 : ℝ) * (s₀ / s) ^ 2) := by positivity
      dsimp [Frem, g, B]
      calc C₀ * E s * (s ^ (-(3 / 2 : ℝ)) * Real.exp (-(k * s + lam ^ 2 / s)))
          ≤ C₀ * (R₀ * ((9 / 4 : ℝ) * (s₀ / s) ^ 2)) *
              (s ^ (-(3 / 2 : ℝ)) *
                (Real.exp (-2 * lam * Real.sqrt k) * (6144 * s ^ 4 / lam ^ 8))) := by
            rw [hexp_eq]; gcongr
        _ = C₀ * R₀ * (9 / 4 : ℝ) * 6144 * (s₀ ^ 2 * (s ^ 2 * s ^ (-(3 / 2 : ℝ)))) *
              (lam ^ 8)⁻¹ * Real.exp (-2 * lam * Real.sqrt k) := by
            field_simp [hs_pos.ne', hlam.ne']
        _ ≤ B := by
            dsimp [B]; rw [hpow_s, ← hs₀_52, ← hlam_rpow]; gcongr
    have hnorm_le := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (s := Set.Ioo 0 (s₀ / 2)) (measure_Ioo_lt_top (μ := volume)) hpt_bd
    rw [Real.volume_real_Ioo_of_le (by positivity), sub_zero,
      Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun s hs ↦ hrem_nn s hs.1)]
      at hnorm_le
    have hs₀_72 : s₀ ^ (3 / 2 : ℝ) * (s₀ ^ (5 / 2 : ℝ) * (s₀ / 2)) =
        (1 / 2 : ℝ) * (lam ^ (5 : ℝ) * k ^ (-(5 / 2 : ℝ))) := by
      have h1 : s₀ ^ (3 / 2 : ℝ) * (s₀ ^ (5 / 2 : ℝ) * s₀) = s₀ ^ (5 : ℝ) := by
        conv_lhs => arg 2; arg 2; rw [← Real.rpow_one s₀]
        rw [← Real.rpow_add hs₀, ← Real.rpow_add hs₀]; norm_num
      have h2 : s₀ ^ (5 : ℝ) = lam ^ (5 : ℝ) * k ^ (-(5 / 2 : ℝ)) := by
        dsimp [s₀]
        rw [Real.div_rpow hlam.le (Real.sqrt_nonneg k), Real.sqrt_eq_rpow,
          ← Real.rpow_mul hk.le, show (1 / 2 : ℝ) * (5 : ℝ) = 5 / 2 by norm_num,
          div_eq_mul_inv, ← Real.rpow_neg hk.le]
      calc s₀ ^ (3 / 2 : ℝ) * (s₀ ^ (5 / 2 : ℝ) * (s₀ / 2))
          = (1 / 2 : ℝ) * (s₀ ^ (3 / 2 : ℝ) * (s₀ ^ (5 / 2 : ℝ) * s₀)) := by ring
        _ = (1 / 2 : ℝ) * (lam ^ (5 : ℝ) * k ^ (-(5 / 2 : ℝ))) := by rw [h1, h2]
    have hlam_pow : lam ^ (5 : ℝ) * lam ^ (-8 : ℝ) ≤ lam ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hlam, show (5 : ℝ) + -8 = -3 by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le hlam1 (by norm_num)
    have ha_pos := asymptoticAmplitude_pos hv hD hβ.le hc hs₀ hxd hxs hxc
    calc ∫ s in Set.Ioo 0 (s₀ / 2), Frem s
        ≤ B * (s₀ / 2) := hnorm_le
      _ = 6912 * k ^ (-(5 / 2 : ℝ)) * (lam ^ (5 : ℝ) * lam ^ (-8 : ℝ)) *
            Real.exp (-2 * lam * Real.sqrt k) * asymptoticAmplitude v D β c xd xs xc s₀ := by
          dsimp [B]; rw [hf_rel]
          calc asymptoticAmplitude v D β c xd xs xc s₀ * s₀ ^ (3 / 2 : ℝ) * (9 / 4 : ℝ) * 6144 *
                s₀ ^ (5 / 2 : ℝ) * lam ^ (-8 : ℝ) * Real.exp (-2 * lam * Real.sqrt k) * (s₀ / 2)
              = 13824 * (s₀ ^ (3 / 2 : ℝ) * (s₀ ^ (5 / 2 : ℝ) * (s₀ / 2))) * lam ^ (-8 : ℝ) *
                  Real.exp (-2 * lam * Real.sqrt k) * asymptoticAmplitude v D β c xd xs xc s₀ := by
                  ring
            _ = _ := by rw [hs₀_72]; ring
      _ ≤ (6912 * k ^ (-(5 / 2 : ℝ))) * lam ^ (-(1 / 2 : ℝ)) *
            Real.exp (-2 * lam * Real.sqrt k) * asymptoticAmplitude v D β c xd xs xc s₀ := by
          gcongr
  rw [integral_Ioi_asymptoticResponse_sub_main_eq hv hD hμa hβ.le hxd hxs hxc,
    abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun s hs ↦ hrem_nn s hs), hsplit]
  dsimp [C]; linarith [h_left, h_right]

private lemma integral_Ioi_tail_asymptoticResponse_le {v D μa β c δ t : ℝ} (hv : 0 < v)
    (hD : 0 < D) (hμa : 0 < μa) (hβ : 0 < β) (hc : 0 < c) (hδ : 0 < δ)
    {xd xs xc : EuclideanSpace ℝ (Fin 3)} (hxd : xd ∈ boundaryPlane) (hxs : xs ∈ boundaryPlane)
    (hxc : xc ∈ upperHalfSpace)
    (ht : (1 + δ) * (distParam v D xd xs xc / Real.sqrt (absorptionRate v μa)) ≤ t) :
    let k := absorptionRate v μa
    let lam := distParam v D xd xs xc
    let s₀ := lam / Real.sqrt k
    ∫ s in Set.Ioi t, asymptoticResponse v D μa β c xd xs xc s ≤
      asymptoticAmplitude v D β c xd xs xc s₀ * Real.exp (-2 * lam * Real.sqrt k) *
        (Real.exp (-((Real.sqrt k * δ ^ 2 / (1 + δ)) * lam)) / (k * δ / (1 + δ))) := by
  intro k lam s₀
  have hk : 0 < k := absorptionRate_pos hv hμa
  have hlam : 0 < lam := distParam_pos hv hD hxd hxs hxc
  have hs₀ : 0 < s₀ := div_pos hlam (Real.sqrt_pos.mpr hk)
  have ht_gt : s₀ < t := by nlinarith
  have ht_pos : 0 < t := lt_trans hs₀ ht_gt
  have hh : 0 < xc 2 := (mem_upperHalfSpace_iff xc).mp hxc
  let γ : ℝ := k * δ / (1 + δ)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  let M₀ : ℝ := asymptoticAmplitude v D β c xd xs xc s₀ *
    Real.exp (-2 * lam * Real.sqrt k + γ * s₀)
  have hint_ua : IntegrableOn (asymptoticResponse v D μa β c xd xs xc) (Set.Ioi t) :=
    (integrableOn_Ioi_asymptoticResponse hv hD hμa hβ.le c hxd hxs hxc).mono_set
      (Set.Ioi_subset_Ioi ht_pos.le)
  have hint_maj : IntegrableOn (fun s : ℝ ↦ M₀ * Real.exp (-γ * s)) (Set.Ioi t) :=
    (integrableOn_exp_mul_Ioi (by linarith : -γ < 0) t).const_mul M₀
  have hpt : ∫ s in Set.Ioi t, asymptoticResponse v D μa β c xd xs xc s ≤
      ∫ s in Set.Ioi t, M₀ * Real.exp (-γ * s) := by
    refine setIntegral_mono_on hint_ua hint_maj measurableSet_Ioi fun s (hs : t < s) ↦ ?_
    have hs_pos : 0 < s := lt_trans ht_pos hs
    have hs₀_le : s₀ ≤ s := le_of_lt (lt_trans ht_gt hs)
    have hf_le : asymptoticAmplitude v D β c xd xs xc s ≤
        asymptoticAmplitude v D β c xd xs xc s₀ := by
      rw [asymptoticAmplitude_def, asymptoticAmplitude_def]
      have hC₀ : 0 < asymptoticPrefactor v D c xd xs xc :=
        asymptoticPrefactor_pos hv hD hc hxd hxs hxc
      have hpow_le : s ^ (-(3 / 2 : ℝ)) ≤ s₀ ^ (-(3 / 2 : ℝ)) := by
        rw [Real.rpow_neg hs_pos.le, Real.rpow_neg hs₀.le]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hs₀.le hs₀_le (by norm_num))
      have hden1 : 0 < xc 2 + β * v * D * s₀ := by positivity
      have hden2 : 0 < xc 2 + β * v * D * s := by positivity
      have hβvd : 0 ≤ β * v * D := by positivity
      have hrat_nn1 : 0 ≤ xc 2 / (xc 2 + β * v * D * s) := by positivity
      have hrat_nn2 : 0 ≤ xc 2 / (xc 2 + β * v * D * s₀) := by positivity
      have hrat_le : (xc 2 / (xc 2 + β * v * D * s)) ^ 2 ≤
          (xc 2 / (xc 2 + β * v * D * s₀)) ^ 2 :=
        sq_le_sq' (by linarith) (div_le_div_of_nonneg_left hh.le hden1 (by nlinarith))
      have hrpow_nn : 0 ≤ s ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hs_pos.le _
      gcongr
    have hexp_le : Real.exp (-(k * s + lam ^ 2 / s)) ≤
        Real.exp (-2 * lam * Real.sqrt k + γ * s₀) * Real.exp (-γ * s) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hsub := levy_exponent_sub_saddle (lam := lam) hk hs_pos
      dsimp [s₀] at hsub ⊢
      have hratio_s : δ / (1 + δ) ≤ (s - s₀) / s := by
        rw [div_le_div_iff₀ (by positivity) hs_pos]; nlinarith
      have hquad : γ * (s - s₀) ≤ k * (s - s₀) ^ 2 / s := by
        have hdiff_nn : 0 ≤ s - s₀ := sub_nonneg.mpr hs₀_le
        calc γ * (s - s₀) = k * (δ / (1 + δ)) * (s - s₀) := by dsimp [γ]; ring
          _ ≤ k * ((s - s₀) / s) * (s - s₀) := by gcongr
          _ = k * (s - s₀) ^ 2 / s := by ring
      linarith
    rw [asymptoticResponse_eq_exp_mul_amplitude]
    calc Real.exp (-(k * s + lam ^ 2 / s)) * asymptoticAmplitude v D β c xd xs xc s
        ≤ (Real.exp (-2 * lam * Real.sqrt k + γ * s₀) * Real.exp (-γ * s)) *
            asymptoticAmplitude v D β c xd xs xc s₀ :=
          mul_le_mul hexp_le hf_le
            (asymptoticAmplitude_pos hv hD hβ.le hc hs_pos hxd hxs hxc).le
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = M₀ * Real.exp (-γ * s) := by dsimp [M₀]; ring
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -γ < 0) t] at hpt
  have hexp_t : Real.exp (-2 * lam * Real.sqrt k + γ * s₀) * (-Real.exp (-γ * t) / -γ) ≤
      Real.exp (-2 * lam * Real.sqrt k) *
        (Real.exp (-((Real.sqrt k * δ ^ 2 / (1 + δ)) * lam)) / γ) := by
    rw [neg_div_neg_eq, ← mul_div_assoc, ← Real.exp_add,
      show Real.exp (-2 * lam * Real.sqrt k) *
          (Real.exp (-((Real.sqrt k * δ ^ 2 / (1 + δ)) * lam)) / γ) =
        Real.exp (-2 * lam * Real.sqrt k + -((Real.sqrt k * δ ^ 2 / (1 + δ)) * lam)) / γ by
          rw [Real.exp_add]; ring]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hγ.le
    have hγ_s₀ : γ * (δ * s₀) = (Real.sqrt k * δ ^ 2 / (1 + δ)) * lam := by
      dsimp [γ, s₀]
      field_simp [(Real.sqrt_pos.mpr hk).ne', (show 1 + δ ≠ 0 by positivity)]
      simp [Real.sq_sqrt hk.le]
    have hmul : γ * (δ * s₀) ≤ γ * (t - s₀) :=
      mul_le_mul_of_nonneg_left (by linarith) hγ.le
    linarith
  have ha_nn : 0 ≤ asymptoticAmplitude v D β c xd xs xc s₀ :=
    (asymptoticAmplitude_pos hv hD hβ.le hc hs₀ hxd hxs hxc).le
  calc ∫ s in Set.Ioi t, asymptoticResponse v D μa β c xd xs xc s
      ≤ M₀ * (-Real.exp (-γ * t) / -γ) := hpt
    _ = asymptoticAmplitude v D β c xd xs xc s₀ *
          (Real.exp (-2 * lam * Real.sqrt k + γ * s₀) * (-Real.exp (-γ * t) / -γ)) := by
        dsimp [M₀]; ring
    _ ≤ asymptoticAmplitude v D β c xd xs xc s₀ *
          (Real.exp (-2 * lam * Real.sqrt k) *
            (Real.exp (-((Real.sqrt k * δ ^ 2 / (1 + δ)) * lam)) / γ)) :=
        mul_le_mul_of_nonneg_left hexp_t ha_nn
    _ = _ := by ring

/-- Sharp finite-horizon Lemma 2.5 (`\label{integralest}`, `\eqref{integralbehavior}`): for
`v, D, μa, β, δ > 0`, `c > 0`, boundary source/detector positions `x_d, x_s`, interior target
`x_c`, and `(1 + δ) λ / √k ≤ t`, `∫_0^t u_m^a(s) ds` equals
`k^{-3/4} (π λ)^{1/2} exp (-2 λ √k) f(λ / √k) + O(λ^{-1/2} exp (-2 λ √k) f(λ / √k))`
for `λ ≥ Λ₀`, with constants `(C, Λ₀)` depending only on `(v, D, μa, β, δ)`. -/
theorem integral_asymptoticResponse_asymp {v D μa β δ : ℝ} (hv : 0 < v) (hD : 0 < D)
    (hμa : 0 < μa) (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ (C : ℝ) (Λ₀ : ℝ), 0 < C ∧ 0 < Λ₀ ∧
      ∀ (c : ℝ) (xd xs xc : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
        0 < c → xd ∈ boundaryPlane → xs ∈ boundaryPlane → xc ∈ upperHalfSpace →
        (1 + δ) * (distParam v D xd xs xc / Real.sqrt (absorptionRate v μa)) ≤ t →
        Λ₀ ≤ distParam v D xd xs xc →
        |(∫ s in (0 : ℝ)..t, asymptoticResponse v D μa β c xd xs xc s) -
            (absorptionRate v μa) ^ (-(3 / 4 : ℝ)) *
              Real.sqrt (Real.pi * distParam v D xd xs xc) *
              Real.exp (-2 * distParam v D xd xs xc * Real.sqrt (absorptionRate v μa)) *
              asymptoticAmplitude v D β c xd xs xc
                (distParam v D xd xs xc / Real.sqrt (absorptionRate v μa))| ≤
          C * (distParam v D xd xs xc) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-2 * distParam v D xd xs xc * Real.sqrt (absorptionRate v μa)) *
            asymptoticAmplitude v D β c xd xs xc
              (distParam v D xd xs xc / Real.sqrt (absorptionRate v μa)) := by
  obtain ⟨C_Ioi, Λ₁, hC_Ioi, hΛ₁, hIoi⟩ := integral_Ioi_asymptoticResponse_asymp hv hD hμa hβ
  set k := absorptionRate v μa
  have hk : 0 < k := absorptionRate_pos hv hμa
  let γ : ℝ := k * δ / (1 + δ)
  let C_tail : ℝ := (1 + δ) / (Real.sqrt k * δ ^ 2 * γ)
  refine ⟨C_Ioi + C_tail, max 1 Λ₁, by dsimp [C_tail, γ]; positivity, by positivity, ?_⟩
  intro c xd xs xc t hc hxd hxs hxc ht hΛ
  set lam := distParam v D xd xs xc
  set s₀ := lam / Real.sqrt k
  have hlam1 : 1 ≤ lam := le_trans (le_max_left _ _) hΛ
  have hlam : 0 < lam := by linarith
  have hs₀ : 0 < s₀ := div_pos hlam (Real.sqrt_pos.mpr hk)
  have ht_pos : 0 < t := by nlinarith
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi
    (integrableOn_Ioi_asymptoticResponse hv hD hμa hβ.le c hxd hxs hxc) ht_pos.le
  have htail := integral_Ioi_tail_asymptoticResponse_le hv hD hμa hβ hc hδ hxd hxs hxc ht
  dsimp only at htail
  have htail_nn : 0 ≤ ∫ s in Set.Ioi t, asymptoticResponse v D μa β c xd xs xc s :=
    setIntegral_nonneg measurableSet_Ioi fun s hs ↦
      (asymptoticResponse_pos hv hD hβ.le hc (lt_trans ht_pos hs) hxd hxs hxc).le
  have hexp_tail : Real.exp (-((Real.sqrt k * δ ^ 2 / (1 + δ)) * lam)) / γ ≤
      C_tail * lam ^ (-(1 / 2 : ℝ)) := by
    have h1 := exp_neg_le_factorial_div
      (by positivity : 0 < (Real.sqrt k * δ ^ 2 / (1 + δ)) * lam) 1
    rw [show (Nat.factorial 1 : ℝ) = 1 by norm_num [Nat.factorial], pow_one] at h1
    have h2 : 1 / ((Real.sqrt k * δ ^ 2 / (1 + δ)) * lam) / γ = C_tail * lam⁻¹ := by
      dsimp [C_tail]
      field_simp [(Real.sqrt_pos.mpr hk).ne', hδ.ne', (show 1 + δ ≠ 0 by positivity),
        hlam.ne', (show γ ≠ 0 by dsimp [γ]; positivity)]
    have h3 : lam⁻¹ ≤ lam ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hlam1 (by norm_num)
    calc Real.exp (-((Real.sqrt k * δ ^ 2 / (1 + δ)) * lam)) / γ
        ≤ (1 / ((Real.sqrt k * δ ^ 2 / (1 + δ)) * lam)) / γ :=
          div_le_div_of_nonneg_right h1 (by dsimp [γ]; positivity)
      _ = C_tail * lam⁻¹ := h2
      _ ≤ C_tail * lam ^ (-(1 / 2 : ℝ)) := by gcongr
  have htail_bd : ∫ s in Set.Ioi t, asymptoticResponse v D μa β c xd xs xc s ≤
      C_tail * lam ^ (-(1 / 2 : ℝ)) * Real.exp (-2 * lam * Real.sqrt k) *
        asymptoticAmplitude v D β c xd xs xc s₀ := by
    have ha_nn : 0 ≤ asymptoticAmplitude v D β c xd xs xc s₀ :=
      (asymptoticAmplitude_pos hv hD hβ.le hc hs₀ hxd hxs hxc).le
    calc ∫ s in Set.Ioi t, asymptoticResponse v D μa β c xd xs xc s
        ≤ asymptoticAmplitude v D β c xd xs xc s₀ * Real.exp (-2 * lam * Real.sqrt k) *
            (Real.exp (-((Real.sqrt k * δ ^ 2 / (1 + δ)) * lam)) / γ) := htail
      _ ≤ asymptoticAmplitude v D β c xd xs xc s₀ * Real.exp (-2 * lam * Real.sqrt k) *
            (C_tail * lam ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_tail (by positivity)
      _ = _ := by ring
  have hmain_bd := hIoi c xd xs xc hc hxd hxs hxc (le_trans (le_max_right _ _) hΛ)
  set M := k ^ (-(3 / 4 : ℝ)) * Real.sqrt (Real.pi * lam) *
    Real.exp (-2 * lam * Real.sqrt k) * asymptoticAmplitude v D β c xd xs xc s₀
  calc |(∫ s in (0 : ℝ)..t, asymptoticResponse v D μa β c xd xs xc s) - M|
      = |((∫ s in Set.Ioi 0, asymptoticResponse v D μa β c xd xs xc s) - M) -
          (∫ s in Set.Ioi t, asymptoticResponse v D μa β c xd xs xc s)| := by
        rw [← hsplit]; ring_nf
    _ ≤ |(∫ s in Set.Ioi 0, asymptoticResponse v D μa β c xd xs xc s) - M| +
          (∫ s in Set.Ioi t, asymptoticResponse v D μa β c xd xs xc s) :=
        (abs_sub _ _).trans_eq (by rw [abs_of_nonneg htail_nn])
    _ ≤ (C_Ioi + C_tail) * lam ^ (-(1 / 2 : ℝ)) * Real.exp (-2 * lam * Real.sqrt k) *
          asymptoticAmplitude v D β c xd xs xc s₀ := by
        linarith [hmain_bd, htail_bd]

/-- Counterexample 1 to the unguarded remainder order in Lemma 2.5 (`\eqref{integralbehavior}`):
with `v = D = μa = β = c = 1` (`k = 1`), `x_d = x_s = (0, 0, 0)`, `x_c = (0, 0, λ)`, and
`t = 2 λ > λ k^{-1/2}`, the second-order Taylor remainder of `(x_{c3} / (x_{c3} + s))^2` around
`s₀ = λ` is positive and produces an exact `Θ(λ^{-1/2} exp (-2 λ) f(λ))` error, strictly
exceeding `C λ^{-3/2} exp (-2 λ) f(λ)` for large `λ`. -/
theorem integral_asymptoticResponse_counterexample_rem_order :
    ∀ C Λ₀ : ℝ, ∃ (xd xs xc : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      xd ∈ boundaryPlane ∧ xs ∈ boundaryPlane ∧ xc ∈ upperHalfSpace ∧
      distParam 1 1 xd xs xc * (absorptionRate 1 1) ^ (-(1 / 2 : ℝ)) < t ∧
      Λ₀ ≤ distParam 1 1 xd xs xc ∧
      C * (distParam 1 1 xd xs xc) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-2 * distParam 1 1 xd xs xc * Real.sqrt (absorptionRate 1 1)) *
          asymptoticAmplitude 1 1 1 1 xd xs xc
            (distParam 1 1 xd xs xc / Real.sqrt (absorptionRate 1 1)) <
        |(∫ s in (0 : ℝ)..t, asymptoticResponse 1 1 1 1 1 xd xs xc s) -
          (absorptionRate 1 1) ^ (-(3 / 4 : ℝ)) *
            Real.sqrt (Real.pi * distParam 1 1 xd xs xc) *
            Real.exp (-2 * distParam 1 1 xd xs xc * Real.sqrt (absorptionRate 1 1)) *
            asymptoticAmplitude 1 1 1 1 xd xs xc
              (distParam 1 1 xd xs xc / Real.sqrt (absorptionRate 1 1))| := by
  intro C Λ₀
  let lam : ℝ := max (max Λ₀ 4) (4608 ^ 2 + 1152 * |C| + 1)
  let xd : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
  let xs : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
  let xc : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, lam]
  have hlam4 : 4 ≤ lam := le_trans (le_max_right _ _) (le_max_left _ _)
  have hlam : 0 < lam := by linarith
  have hxd : xd ∈ boundaryPlane := by rw [mem_boundaryPlane_iff]; simp [xd]
  have hxs : xs ∈ boundaryPlane := by rw [mem_boundaryPlane_iff]; simp [xs]
  have hxc : xc ∈ upperHalfSpace := by rw [mem_upperHalfSpace_iff]; simpa [xc] using hlam
  have hk1 : absorptionRate 1 1 = 1 := by rw [absorptionRate_def]; norm_num
  have hlam_eq : distParam 1 1 xd xs xc = lam := by
    have hsum : (xd 0 - xc 0) ^ 2 + (xd 1 - xc 1) ^ 2 + (xd 2 - xc 2) ^ 2 = lam ^ 2 := by
      simp [xd, xc]
    rw [distParam_def, norm_sub_sq_eq_sum_lli, hsum,
      show (lam ^ 2 + lam ^ 2) / (2 * 1 * 1) = lam ^ 2 by ring, Real.sqrt_sq hlam.le]
  refine ⟨xd, xs, xc, 2 * lam, hxd, hxs, hxc, ?_, ?_, ?_⟩
  · rw [hlam_eq, hk1]; norm_num; linarith
  · rw [hlam_eq]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  rw [hlam_eq, hk1, Real.sqrt_one, div_one, mul_one,
    show (1 : ℝ) ^ (-(3 / 4 : ℝ)) = 1 by norm_num, one_mul]
  let C₀ : ℝ := asymptoticPrefactor 1 1 1 xd xs xc
  have hC₀ : 0 < C₀ := asymptoticPrefactor_pos one_pos one_pos one_pos hxd hxs hxc
  let R₀ : ℝ := (lam / (lam + 1 * lam)) ^ 2
  let R'₀ : ℝ := -2 * 1 * lam ^ 2 / (lam + 1 * lam) ^ 3
  let g : ℝ → ℝ := fun s ↦ s ^ (-(3 / 2 : ℝ)) * Real.exp (-(1 * s + lam ^ 2 / s))
  let E : ℝ → ℝ := fun s ↦ (lam / (lam + 1 * s)) ^ 2 - R₀ - R'₀ * (s - lam)
  let Frem : ℝ → ℝ := fun s ↦ C₀ * E s * g s
  have hint_ua : IntegrableOn (asymptoticResponse 1 1 1 1 1 xd xs xc) (Set.Ioi 0) :=
    integrableOn_Ioi_asymptoticResponse one_pos one_pos one_pos zero_le_one 1 hxd hxs hxc
  have hint_rem : IntegrableOn Frem (Set.Ioi 0) := by
    have hg_int : IntegrableOn g (Set.Ioi 0) :=
      integrableOn_rpow_mul_levy_exp (p := -(3 / 2 : ℝ)) one_pos hlam
    refine (((hint_ua.sub (hg_int.const_mul (C₀ * R₀))).sub
      ((integrableOn_poly_levy_exp lam one_pos hlam).congr_fun
        (fun s _ ↦ by dsimp [g]) measurableSet_Ioi |>.const_mul (C₀ * R'₀)))).congr_fun
      (fun s _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    rw [asymptoticResponse_eq_exp_mul_amplitude, asymptoticAmplitude_def, hlam_eq, hk1]
    have hxc2 : xc 2 = lam := by simp [xc]
    dsimp [Frem, E, R₀, R'₀, g, C₀]; rw [hxc2]; ring
  have hrem_nn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ Frem s := fun s hs ↦ by
    have hE := robinAsympFactor_rem_nonneg hlam one_pos hlam hs
    have hg : 0 ≤ g s := mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le
    dsimp [Frem]; positivity
  let A : ℝ := lam + Real.sqrt lam / 2
  let B : ℝ := lam + Real.sqrt lam
  have hsq_le_lam : Real.sqrt lam ≤ lam := by rw [Real.sqrt_le_left hlam.le]; nlinarith
  have hsub_ioc : Set.Ioc A B ⊆ Set.Ioi 0 := fun _ hs ↦
    lt_trans (by dsimp [A]; positivity) hs.1
  have hf_eq : asymptoticAmplitude 1 1 1 1 xd xs xc lam =
      C₀ * lam ^ (-(3 / 2 : ℝ)) * (1 / 4) := by
    rw [asymptoticAmplitude_def]
    have hxc2 : xc 2 = lam := by simp [xc]
    dsimp [C₀]; rw [hxc2, show (lam / (lam + 1 * 1 * 1 * lam)) ^ 2 = 1 / 4 by
      field_simp [hlam.ne']; ring]
  have h_lower : (1 / 288 : ℝ) * lam ^ (-(1 / 2 : ℝ)) * Real.exp (-2 * lam) *
      asymptoticAmplitude 1 1 1 1 xd xs xc lam ≤ ∫ s in Set.Ioi 0, Frem s := by
    let m : ℝ := C₀ * (1 / (48 * lam)) * ((1 / 4) * lam ^ (-(3 / 2 : ℝ)) *
      Real.exp (-2 * lam) * (1 / 3))
    have hpt : ∀ s ∈ Set.Ioc A B, m ≤ Frem s := by
      intro s hs
      have hsr_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
      have hs_lo : lam < s := by have h1 : lam + Real.sqrt lam / 2 < s := hs.1; linarith
      have hs_hi : s ≤ 2 * lam := by have h2 : s ≤ lam + Real.sqrt lam := hs.2; linarith
      have hs_pos : 0 < s := lt_trans hlam hs_lo
      have hE_ge : 1 / (48 * lam) ≤ E s := by
        dsimp [E, R₀, R'₀]
        rw [robinAsympFactor_taylor_id (by positivity) (by positivity)]
        have hdiff_ge : lam / 4 ≤ (s - lam) ^ 2 := by
          have : Real.sqrt lam / 2 ≤ s - lam := by
            have h1 : lam + Real.sqrt lam / 2 < s := hs.1; linarith
          have h1 := sq_le_sq' (by linarith) this
          rw [div_pow, Real.sq_sqrt hlam.le] at h1; linarith
        have hnum : lam ^ 2 * (lam / 4) * (6 * lam) ≤
            1 ^ 2 * lam ^ 2 * (s - lam) ^ 2 * (3 * lam + 1 * lam + 2 * 1 * s) :=
          mul_le_mul (by nlinarith) (by linarith) (by positivity) (by positivity)
        have hden : (lam + 1 * s) ^ 2 * (lam + 1 * lam) ^ 3 ≤ 72 * lam ^ 5 := by
          have h1 : (lam + 1 * s) ^ 2 ≤ (3 * lam) ^ 2 := sq_le_sq' (by linarith) (by linarith)
          rw [show (lam + 1 * lam) ^ 3 = 8 * lam ^ 3 by ring]; nlinarith [pow_pos hlam 3]
        exact (show 1 / (48 * lam) = (lam ^ 2 * (lam / 4) * (6 * lam)) / (72 * lam ^ 5) by
          field_simp [hlam.ne']; ring).trans_le
          (div_le_div₀ (by positivity) hnum (by positivity) hden)
      have hlam_rpow_nn : 0 ≤ lam ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hlam.le _
      have hg_ge : (1 / 4) * lam ^ (-(3 / 2 : ℝ)) * Real.exp (-2 * lam) * (1 / 3) ≤ g s := by
        have hpow_ge : (1 / 4 : ℝ) * lam ^ (-(3 / 2 : ℝ)) ≤ s ^ (-(3 / 2 : ℝ)) := by
          have h2s : (2 * lam) ^ (-(3 / 2 : ℝ)) ≤ s ^ (-(3 / 2 : ℝ)) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_neg hs_pos.le]
            exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hs_pos.le hs_hi (by norm_num))
          have h2_bd : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [Real.rpow_neg zero_le_two, one_div, inv_le_inv₀ (by norm_num) (by positivity)]
            have hsq2 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul zero_le_two]
              norm_num
            nlinarith [Real.rpow_nonneg zero_le_two (3 / 2 : ℝ)]
          calc (1 / 4 : ℝ) * lam ^ (-(3 / 2 : ℝ))
              ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) * lam ^ (-(3 / 2 : ℝ)) := by gcongr
            _ = (2 * lam) ^ (-(3 / 2 : ℝ)) := (Real.mul_rpow zero_le_two hlam.le).symm
            _ ≤ s ^ (-(3 / 2 : ℝ)) := h2s
        have hexp_eq : Real.exp (-(1 * s + lam ^ 2 / s)) =
            Real.exp (-2 * lam) * Real.exp (-((s - lam) ^ 2 / s)) := by
          rw [← Real.exp_add]; congr 1
          have hsub := levy_exponent_sub_saddle (lam := lam) one_pos hs_pos
          rw [Real.sqrt_one, div_one, mul_one, one_mul, one_mul] at hsub; linarith
        have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp (-((s - lam) ^ 2 / s)) := by
          have harg : -1 ≤ -((s - lam) ^ 2 / s) := by
            rw [neg_le_neg_iff, div_le_one hs_pos]
            have h1 : s - lam ≤ Real.sqrt lam := by
              have h2 : s ≤ lam + Real.sqrt lam := hs.2; linarith
            have hsq := sq_le_sq' (by linarith) h1
            rw [Real.sq_sqrt hlam.le] at hsq; linarith
          have he1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
            rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]
            linarith [Real.exp_one_lt_d9]
          exact he1.trans (Real.exp_le_exp.mpr harg)
        dsimp [g]; rw [hexp_eq]
        calc (1 / 4) * lam ^ (-(3 / 2 : ℝ)) * Real.exp (-2 * lam) * (1 / 3)
            = ((1 / 4) * lam ^ (-(3 / 2 : ℝ))) * (Real.exp (-2 * lam) * (1 / 3)) := by ring
          _ ≤ s ^ (-(3 / 2 : ℝ)) * (Real.exp (-2 * lam) * Real.exp (-((s - lam) ^ 2 / s))) :=
              mul_le_mul hpow_ge (mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos _).le)
                (by positivity) (by positivity)
      have h13_nn : 0 ≤ (1 / 4 : ℝ) * lam ^ (-(3 / 2 : ℝ)) * Real.exp (-2 * lam) * (1 / 3) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hlam_rpow_nn) (Real.exp_pos _).le)
          (by positivity)
      dsimp [Frem, m]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hE_ge hC₀.le) hg_ge h13_nn
        (mul_nonneg hC₀.le (le_trans (by positivity) hE_ge))
    have hint_ioc := MeasureTheory.setIntegral_ge_of_const_le_real measurableSet_Ioc
      measure_Ioc_lt_top.ne hpt (hint_rem.mono_set hsub_ioc)
    rw [Real.volume_real_Ioc_of_le (by dsimp [A, B]; linarith [Real.sqrt_pos.mpr hlam])] at hint_ioc
    have hmono := MeasureTheory.setIntegral_mono_set hint_rem
      (ae_restrict_of_forall_mem measurableSet_Ioi hrem_nn) hsub_ioc.eventuallySubset
    have hprod_eq : m * (B - A) = (1 / 288 : ℝ) * lam ^ (-(1 / 2 : ℝ)) *
        Real.exp (-2 * lam) * asymptoticAmplitude 1 1 1 1 xd xs xc lam := by
      have hlam_hlf : Real.sqrt lam / lam = lam ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hlam]; norm_num
      rw [show B - A = Real.sqrt lam / 2 by dsimp [A, B]; ring, hf_eq]
      dsimp [m]
      calc C₀ * (1 / (48 * lam)) * ((1 / 4) * lam ^ (-(3 / 2 : ℝ)) *
            Real.exp (-2 * lam) * (1 / 3)) * (Real.sqrt lam / 2)
          = (1 / 288 : ℝ) * (Real.sqrt lam / lam) * Real.exp (-2 * lam) *
              (C₀ * lam ^ (-(3 / 2 : ℝ)) * (1 / 4)) := by field_simp [hlam.ne']; ring
        _ = _ := by rw [hlam_hlf]
    exact hprod_eq.symm.trans_le (hint_ioc.trans hmono)
  have htail_le : ∫ s in Set.Ioi (2 * lam), asymptoticResponse 1 1 1 1 1 xd xs xc s ≤
      (4 / lam) * Real.exp (-2 * lam) * asymptoticAmplitude 1 1 1 1 xd xs xc lam := by
    have h1 := integral_Ioi_tail_asymptoticResponse_le (v := 1) (D := 1) (μa := 1) (β := 1)
      (c := 1) (δ := 1) (t := 2 * lam) one_pos one_pos one_pos one_pos one_pos one_pos
      hxd hxs hxc (by rw [hlam_eq, hk1]; norm_num)
    dsimp only at h1; rw [hlam_eq, hk1, Real.sqrt_one, div_one, mul_one] at h1
    have hexp : Real.exp (-((1 * 1 ^ 2 / (1 + 1)) * lam)) / (1 * 1 / (1 + 1)) ≤ 4 / lam := by
      rw [show (1 * 1 ^ 2 / (1 + 1)) * lam = lam / 2 by ring,
        show (1 * 1 / (1 + 1) : ℝ) = 1 / 2 by norm_num]
      have h2 := exp_neg_le_factorial_div (by positivity : 0 < lam / 2) 1
      rw [show (Nat.factorial 1 : ℝ) = 1 by norm_num [Nat.factorial], pow_one] at h2
      exact (div_le_div_of_nonneg_right h2 (by norm_num)).trans_eq
        (by field_simp [hlam.ne']; ring)
    have ha_nn : 0 ≤ asymptoticAmplitude 1 1 1 1 xd xs xc lam :=
      (asymptoticAmplitude_pos one_pos one_pos zero_le_one one_pos hlam hxd hxs hxc).le
    exact h1.trans ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by ring))
  have hsplit_2lam := intervalIntegral.integral_Ioi_sub_Ioi hint_ua
    (by linarith : (0 : ℝ) ≤ 2 * lam)
  have hsub_Ioi : (∫ s in Set.Ioi 0, asymptoticResponse 1 1 1 1 1 xd xs xc s) -
      Real.sqrt (Real.pi * lam) * Real.exp (-2 * lam) *
        asymptoticAmplitude 1 1 1 1 xd xs xc lam = ∫ s in Set.Ioi 0, Frem s := by
    have h0 := integral_Ioi_asymptoticResponse_sub_main_eq one_pos one_pos one_pos zero_le_one
      (c := 1) hxd hxs hxc
    dsimp only at h0
    rw [hlam_eq, hk1, Real.sqrt_one, div_one, mul_one,
      show (1 : ℝ) ^ (-(3 / 4 : ℝ)) = 1 by norm_num, one_mul] at h0
    have hxc2 : xc 2 = lam := by simp [xc]
    rw [hxc2] at h0
    refine h0.trans (setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_)
    dsimp [Frem, E, R₀, R'₀, g, C₀]; ring
  have h4608 : 4608 ≤ Real.sqrt lam := by
    rw [Real.le_sqrt (by norm_num) hlam.le]
    have hbig : 4608 ^ 2 + 1152 * |C| + 1 ≤ lam := le_max_right _ _
    nlinarith [abs_nonneg C]
  have h4_bd : 4 / lam ≤ (1 / 1152 : ℝ) * lam ^ (-(1 / 2 : ℝ)) := by
    have hlam_hlf : lam ^ (-(1 / 2 : ℝ)) = (Real.sqrt lam)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hlam.le]
    have hsr_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
    rw [hlam_hlf, show 4 / lam = 4 / (Real.sqrt lam * Real.sqrt lam) by
      rw [Real.mul_self_sqrt hlam.le], div_le_iff₀ (by positivity)]
    calc 4 = 1 / 1152 * 4608 := by norm_num
      _ ≤ 1 / 1152 * Real.sqrt lam := by gcongr
      _ = 1 / 1152 * (Real.sqrt lam)⁻¹ * (Real.sqrt lam * Real.sqrt lam) := by
          field_simp [hsr_pos.ne']
  have hC_bd : C * lam ^ (-(3 / 2 : ℝ)) < (1 / 1152 : ℝ) * lam ^ (-(1 / 2 : ℝ)) := by
    rw [show lam ^ (-(3 / 2 : ℝ)) = lam⁻¹ * lam ^ (-(1 / 2 : ℝ)) by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hlam]; norm_num, ← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ (Real.rpow_pos_of_pos hlam _)
    have hbig : 4608 ^ 2 + 1152 * |C| + 1 ≤ lam := le_max_right _ _
    have hC_lt : C < (1 / 1152 : ℝ) * lam := by linarith [le_abs_self C]
    exact (mul_lt_mul_of_pos_right hC_lt (inv_pos.mpr hlam)).trans_eq (by field_simp [hlam.ne'])
  have ha_pos : 0 < asymptoticAmplitude 1 1 1 1 xd xs xc lam :=
    asymptoticAmplitude_pos one_pos one_pos zero_le_one one_pos hlam hxd hxs hxc
  have h4_mul : (4 / lam) * Real.exp (-2 * lam) * asymptoticAmplitude 1 1 1 1 xd xs xc lam ≤
      (1 / 1152 : ℝ) * lam ^ (-(1 / 2 : ℝ)) * Real.exp (-2 * lam) *
        asymptoticAmplitude 1 1 1 1 xd xs xc lam := by gcongr
  set T := lam ^ (-(1 / 2 : ℝ)) * Real.exp (-2 * lam) * asymptoticAmplitude 1 1 1 1 xd xs xc lam
  have hT_nn : 0 ≤ T := by dsimp [T]; positivity
  have h_low' : (1 / 288 : ℝ) * T ≤ ∫ s in Set.Ioi 0, Frem s :=
    h_lower.trans_eq' (by dsimp [T]; ring)
  have htail' : ∫ s in Set.Ioi (2 * lam), asymptoticResponse 1 1 1 1 1 xd xs xc s ≤
      (1 / 1152 : ℝ) * T := (htail_le.trans h4_mul).trans_eq (by dsimp [T]; ring)
  have hcomb : (1 / 1152 : ℝ) * T ≤
      (∫ s in (0 : ℝ)..(2 * lam), asymptoticResponse 1 1 1 1 1 xd xs xc s) -
        Real.sqrt (Real.pi * lam) * Real.exp (-2 * lam) *
          asymptoticAmplitude 1 1 1 1 xd xs xc lam := by
    rw [show (∫ s in (0 : ℝ)..(2 * lam), asymptoticResponse 1 1 1 1 1 xd xs xc s) -
          Real.sqrt (Real.pi * lam) * Real.exp (-2 * lam) *
            asymptoticAmplitude 1 1 1 1 xd xs xc lam =
        (∫ s in Set.Ioi 0, Frem s) -
          ∫ s in Set.Ioi (2 * lam), asymptoticResponse 1 1 1 1 1 xd xs xc s by
      rw [← hsplit_2lam, ← hsub_Ioi]; ring]
    exact (by nlinarith : (1 / 1152 : ℝ) * T ≤ (1 / 288 : ℝ) * T - (1 / 1152 : ℝ) * T).trans
      (sub_le_sub h_low' htail')
  have hstrict : C * lam ^ (-(3 / 2 : ℝ)) * Real.exp (-2 * lam) *
        asymptoticAmplitude 1 1 1 1 xd xs xc lam < (1 / 1152 : ℝ) * T := by
    dsimp [T]
    exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hC_bd (Real.exp_pos _))
      ha_pos).trans_eq (by ring)
  exact (lt_of_lt_of_le hstrict hcomb).trans_le (le_abs_self _)

/-- Counterexample 2 to the unguarded upper limit `t > λ k^{-1/2}` in Lemma 2.5
(`\eqref{integralbehavior}`): taking `v = D = μa = β = c = 1` (`k = 1`), `x_d = x_s = (0, 0, 0)`,
`x_c = (0, 0, λ)`, and `t = λ + 1 > λ k^{-1/2}` truncates within `O(λ^{-1/2})` standard deviations
of the saddle `s₀ = λ`, so the truncated integral misses at least `1 / 4` of the main term,
falsifying both `O(λ^{-3/2} ...)` and `O(λ^{-1/2} ...)` without separation above the saddle. -/
theorem integral_asymptoticResponse_counterexample_tight_t :
    ∀ C Λ₀ : ℝ, ∃ (xd xs xc : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      xd ∈ boundaryPlane ∧ xs ∈ boundaryPlane ∧ xc ∈ upperHalfSpace ∧
      distParam 1 1 xd xs xc * (absorptionRate 1 1) ^ (-(1 / 2 : ℝ)) < t ∧
      Λ₀ ≤ distParam 1 1 xd xs xc ∧
      (1 / 4 : ℝ) * ((absorptionRate 1 1) ^ (-(3 / 4 : ℝ)) *
          Real.sqrt (Real.pi * distParam 1 1 xd xs xc) *
          Real.exp (-2 * distParam 1 1 xd xs xc * Real.sqrt (absorptionRate 1 1)) *
          asymptoticAmplitude 1 1 1 1 xd xs xc
            (distParam 1 1 xd xs xc / Real.sqrt (absorptionRate 1 1))) ≤
        |(∫ s in (0 : ℝ)..t, asymptoticResponse 1 1 1 1 1 xd xs xc s) -
          (absorptionRate 1 1) ^ (-(3 / 4 : ℝ)) *
            Real.sqrt (Real.pi * distParam 1 1 xd xs xc) *
            Real.exp (-2 * distParam 1 1 xd xs xc * Real.sqrt (absorptionRate 1 1)) *
            asymptoticAmplitude 1 1 1 1 xd xs xc
              (distParam 1 1 xd xs xc / Real.sqrt (absorptionRate 1 1))| ∧
      C * (distParam 1 1 xd xs xc) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-2 * distParam 1 1 xd xs xc * Real.sqrt (absorptionRate 1 1)) *
          asymptoticAmplitude 1 1 1 1 xd xs xc
            (distParam 1 1 xd xs xc / Real.sqrt (absorptionRate 1 1)) <
        |(∫ s in (0 : ℝ)..t, asymptoticResponse 1 1 1 1 1 xd xs xc s) -
          (absorptionRate 1 1) ^ (-(3 / 4 : ℝ)) *
            Real.sqrt (Real.pi * distParam 1 1 xd xs xc) *
            Real.exp (-2 * distParam 1 1 xd xs xc * Real.sqrt (absorptionRate 1 1)) *
            asymptoticAmplitude 1 1 1 1 xd xs xc
              (distParam 1 1 xd xs xc / Real.sqrt (absorptionRate 1 1))| := by
  intro C Λ₀
  obtain ⟨C_Ioi, Λ₁, _, hΛ₁, hIoi⟩ :=
    integral_Ioi_asymptoticResponse_asymp (v := 1) (D := 1) (μa := 1) (β := 1)
      one_pos one_pos one_pos one_pos
  let lam : ℝ := max (max Λ₀ (max Λ₁ 10000)) (max (12 * C_Ioi) (4 * |C| + 1))
  let xd : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
  let xs : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
  let xc : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, lam]
  have hlam_10k : 10000 ≤ lam :=
    le_trans (le_trans (le_max_right Λ₁ 10000) (le_max_right Λ₀ _)) (le_max_left _ _)
  have hlam : 0 < lam := by linarith
  have hxd : xd ∈ boundaryPlane := by rw [mem_boundaryPlane_iff]; simp [xd]
  have hxs : xs ∈ boundaryPlane := by rw [mem_boundaryPlane_iff]; simp [xs]
  have hxc : xc ∈ upperHalfSpace := by rw [mem_upperHalfSpace_iff]; simpa [xc] using hlam
  have hk1 : absorptionRate 1 1 = 1 := by rw [absorptionRate_def]; norm_num
  have hlam_eq : distParam 1 1 xd xs xc = lam := by
    have hsum : (xd 0 - xc 0) ^ 2 + (xd 1 - xc 1) ^ 2 + (xd 2 - xc 2) ^ 2 = lam ^ 2 := by
      simp [xd, xc]
    rw [distParam_def, norm_sub_sq_eq_sum_lli, hsum,
      show (lam ^ 2 + lam ^ 2) / (2 * 1 * 1) = lam ^ 2 by ring, Real.sqrt_sq hlam.le]
  refine ⟨xd, xs, xc, lam + 1, hxd, hxs, hxc, ?_, ?_, ?_⟩
  · rw [hlam_eq, hk1]; norm_num
  · rw [hlam_eq]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  rw [hlam_eq, hk1, Real.sqrt_one, div_one, mul_one,
    show (1 : ℝ) ^ (-(3 / 4 : ℝ)) = 1 by norm_num, one_mul]
  let M : ℝ := Real.sqrt (Real.pi * lam) * Real.exp (-2 * lam) *
    asymptoticAmplitude 1 1 1 1 xd xs xc lam
  have hsr_pi_gt : (3 / 2 : ℝ) < Real.sqrt Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]; linarith [Real.pi_gt_three]
  have hsr_pi_lt : Real.sqrt Real.pi < 2 := by
    rw [Real.sqrt_lt' two_pos]; linarith [Real.pi_lt_four]
  have hIoi_hi : ∫ s in Set.Ioi 0, asymptoticResponse 1 1 1 1 1 xd xs xc s ≤
      (1 + 1 / 12 : ℝ) * M := by
    have hlam_ge_Λ₁ : Λ₁ ≤ distParam 1 1 xd xs xc := by
      rw [hlam_eq]
      exact le_trans (le_trans (le_max_left Λ₁ 10000) (le_max_right Λ₀ _)) (le_max_left _ _)
    have h0 := hIoi 1 xd xs xc one_pos hxd hxs hxc hlam_ge_Λ₁
    rw [hlam_eq, hk1, Real.sqrt_one, div_one, mul_one,
      show (1 : ℝ) ^ (-(3 / 4 : ℝ)) = 1 by norm_num, one_mul] at h0
    have hC_le : C_Ioi * lam ^ (-(1 / 2 : ℝ)) ≤ (1 / 12 : ℝ) * Real.sqrt (Real.pi * lam) := by
      have hlam_hlf : lam ^ (-(1 / 2 : ℝ)) = (Real.sqrt lam)⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hlam.le]
      have h12C : 12 * C_Ioi ≤ lam := le_trans (le_max_left _ _) (le_max_right _ _)
      have hsr_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
      have h1_le_sr : 1 ≤ Real.sqrt lam := by rw [Real.le_sqrt zero_le_one hlam.le]; linarith
      rw [hlam_hlf, Real.sqrt_mul Real.pi_pos.le, mul_inv_le_iff₀ hsr_pos]
      have hmul_sr : C_Ioi ≤
          (1 / 12 : ℝ) * (Real.sqrt Real.pi * (Real.sqrt lam * Real.sqrt lam)) := by
        rw [Real.mul_self_sqrt hlam.le]; nlinarith
      linarith [show (1 / 12 : ℝ) * (Real.sqrt Real.pi * (Real.sqrt lam * Real.sqrt lam)) =
        (1 / 12 : ℝ) * (Real.sqrt Real.pi * Real.sqrt lam) * Real.sqrt lam by ring]
    have ha_nn : 0 ≤ asymptoticAmplitude 1 1 1 1 xd xs xc lam :=
      (asymptoticAmplitude_pos one_pos one_pos zero_le_one one_pos hlam hxd hxs hxc).le
    have herr : C_Ioi * lam ^ (-(1 / 2 : ℝ)) * Real.exp (-2 * lam) *
          asymptoticAmplitude 1 1 1 1 xd xs xc lam ≤ (1 / 12 : ℝ) * M := by
      dsimp [M]
      rw [show (1 / 12 : ℝ) * (Real.sqrt (Real.pi * lam) * Real.exp (-2 * lam) *
            asymptoticAmplitude 1 1 1 1 xd xs xc lam) =
          ((1 / 12 : ℝ) * Real.sqrt (Real.pi * lam)) * Real.exp (-2 * lam) *
            asymptoticAmplitude 1 1 1 1 xd xs xc lam by ring]
      gcongr
    linarith [(le_abs_self _).trans h0]
  have hsr_100 : 100 ≤ Real.sqrt lam := by rw [Real.le_sqrt (by norm_num) hlam.le]; linarith
  have hsr_pos : 0 < Real.sqrt lam := by positivity
  let A : ℝ := lam + 1
  let B : ℝ := lam + 2 * Real.sqrt lam
  have hB_le : B ≤ (51 / 50 : ℝ) * lam := by
    dsimp [B]
    have : 100 * Real.sqrt lam ≤ Real.sqrt lam * Real.sqrt lam :=
      mul_le_mul_of_nonneg_right hsr_100 hsr_pos.le
    rw [Real.mul_self_sqrt hlam.le] at this; linarith
  have htail_lo : (1 / 3 : ℝ) * M ≤
      ∫ s in Set.Ioi (lam + 1), asymptoticResponse 1 1 1 1 1 xd xs xc s := by
    have hint_ua : IntegrableOn (asymptoticResponse 1 1 1 1 1 xd xs xc) (Set.Ioi (lam + 1)) :=
      (integrableOn_Ioi_asymptoticResponse one_pos one_pos one_pos zero_le_one 1
        hxd hxs hxc).mono_set (Set.Ioi_subset_Ioi (by linarith))
    have hsub_ioc : Set.Ioc A B ⊆ Set.Ioi (lam + 1) := fun s hs ↦ hs.1
    have hmono := MeasureTheory.setIntegral_mono_set hint_ua
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
        (asymptoticResponse_pos one_pos one_pos zero_le_one one_pos
          (by linarith [show lam + 1 < s from hs]) hxd hxs hxc).le) hsub_ioc.eventuallySubset
    let C₀ : ℝ := asymptoticPrefactor 1 1 1 xd xs xc
    have hC₀ : 0 < C₀ := asymptoticPrefactor_pos one_pos one_pos one_pos hxd hxs hxc
    let K : ℝ := C₀ * ((9 / 10 : ℝ) * lam ^ (-(3 / 2 : ℝ))) *
      ((9 / 10 : ℝ) * (1 / 4)) * Real.exp (-2 * lam)
    have hpt : ∀ s ∈ Set.Ioc A B,
        K * Real.exp (-((s - lam) / Real.sqrt lam) ^ 2) ≤
          asymptoticResponse 1 1 1 1 1 xd xs xc s := by
      intro s hs
      have hs_gt : lam + 1 < s := hs.1
      have hs_pos : 0 < s := by linarith
      have hs_le : s ≤ (51 / 50 : ℝ) * lam := le_trans hs.2 hB_le
      have hlam_rpow_nn : 0 ≤ lam ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hlam.le _
      have hpow_ge : (9 / 10 : ℝ) * lam ^ (-(3 / 2 : ℝ)) ≤ s ^ (-(3 / 2 : ℝ)) := by
        have h1 : ((51 / 50 : ℝ) * lam) ^ (-(3 / 2 : ℝ)) ≤ s ^ (-(3 / 2 : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg hs_pos.le]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hs_pos.le hs_le (by norm_num))
        have h2 : (9 / 10 : ℝ) ≤ (51 / 50 : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [Real.rpow_neg (by norm_num)]
          have hsq : ((51 / 50 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (51 / 50 : ℝ) ^ 3 := by
            rw [← Real.rpow_natCast ((51 / 50 : ℝ) ^ (3 / 2 : ℝ)) 2,
              ← Real.rpow_mul (by norm_num)]
            norm_num
          have hinv : (9 / 10 : ℝ)⁻¹ = 10 / 9 := by norm_num
          exact le_inv_of_le_inv₀ (by positivity)
            (by nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 51 / 50) (3 / 2 : ℝ),
              show (51 / 50 : ℝ) ^ 3 < (10 / 9 : ℝ) ^ 2 by norm_num])
        calc (9 / 10 : ℝ) * lam ^ (-(3 / 2 : ℝ))
            ≤ (51 / 50 : ℝ) ^ (-(3 / 2 : ℝ)) * lam ^ (-(3 / 2 : ℝ)) := by gcongr
          _ = ((51 / 50 : ℝ) * lam) ^ (-(3 / 2 : ℝ)) := (Real.mul_rpow (by norm_num) hlam.le).symm
          _ ≤ s ^ (-(3 / 2 : ℝ)) := h1
      have hR_ge : (9 / 10 : ℝ) * (1 / 4) ≤ (xc 2 / (xc 2 + 1 * 1 * 1 * s)) ^ 2 := by
        have hxc2 : xc 2 = lam := by simp [xc]
        rw [hxc2]
        have h1 : lam / (lam + (51 / 50 : ℝ) * lam) ≤ lam / (lam + 1 * 1 * 1 * s) :=
          div_le_div_of_nonneg_left hlam.le (by positivity) (by linarith)
        have h2 := sq_le_sq'
          (by linarith [show 0 ≤ lam / (lam + (51 / 50 : ℝ) * lam) by positivity]) h1
        rw [show (lam / (lam + (51 / 50 : ℝ) * lam)) ^ 2 = 2500 / 10201 by
          field_simp [hlam.ne']; ring] at h2
        linarith [show (9 / 10 : ℝ) * (1 / 4) ≤ 2500 / 10201 by norm_num]
      have hexp_ge : Real.exp (-2 * lam) * Real.exp (-((s - lam) / Real.sqrt lam) ^ 2) ≤
          Real.exp (-(1 * s + lam ^ 2 / s)) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hsub := levy_exponent_sub_saddle (lam := lam) one_pos hs_pos
        rw [Real.sqrt_one, div_one, mul_one, one_mul, one_mul] at hsub
        have hdiv : (s - lam) ^ 2 / s ≤ ((s - lam) / Real.sqrt lam) ^ 2 := by
          rw [div_pow, Real.sq_sqrt hlam.le]
          exact div_le_div_of_nonneg_left (sq_nonneg _) hlam (by linarith)
        linarith
      rw [asymptoticResponse_eq_exp_mul_amplitude, asymptoticAmplitude_def, hlam_eq, hk1]
      dsimp [K, C₀]
      calc asymptoticPrefactor 1 1 1 xd xs xc * ((9 / 10) * lam ^ (-(3 / 2 : ℝ))) *
            ((9 / 10) * (1 / 4)) * Real.exp (-2 * lam) *
            Real.exp (-((s - lam) / Real.sqrt lam) ^ 2)
          = (Real.exp (-2 * lam) * Real.exp (-((s - lam) / Real.sqrt lam) ^ 2)) *
              (asymptoticPrefactor 1 1 1 xd xs xc * ((9 / 10) * lam ^ (-(3 / 2 : ℝ))) *
                ((9 / 10) * (1 / 4))) := by ring
        _ ≤ Real.exp (-(1 * s + lam ^ 2 / s)) *
              (asymptoticPrefactor 1 1 1 xd xs xc * s ^ (-(3 / 2 : ℝ)) *
                (xc 2 / (xc 2 + 1 * 1 * 1 * s)) ^ 2) :=
            mul_le_mul hexp_ge (by gcongr) (by positivity) (Real.exp_pos _).le
    have hIoc_ge := setIntegral_mono_on
      (Continuous.integrableOn_Ioc (by fun_prop)) (hint_ua.mono_set hsub_ioc) measurableSet_Ioc hpt
    rw [← intervalIntegral.integral_of_le (by dsimp [A, B]; linarith)] at hIoc_ge
    have hsubst : (∫ s in A..B, K * Real.exp (-((s - lam) / Real.sqrt lam) ^ 2)) =
        K * Real.sqrt lam * ∫ u in (1 / Real.sqrt lam)..2, Real.exp (-u ^ 2) := by
      rw [intervalIntegral.integral_const_mul]
      have hcomp := intervalIntegral.integral_comp_add_mul
        (f := fun s : ℝ ↦ Real.exp (-((s - lam) / Real.sqrt lam) ^ 2)) hsr_pos.ne' lam
        (a := 1 / Real.sqrt lam) (b := 2)
      rw [show lam + Real.sqrt lam * (1 / Real.sqrt lam) = A by
            dsimp [A]; field_simp [hsr_pos.ne'],
        show lam + Real.sqrt lam * 2 = B by dsimp [B]; ring, smul_eq_mul] at hcomp
      have hcongr : (∫ x in (1 / Real.sqrt lam)..2,
            Real.exp (-((lam + Real.sqrt lam * x - lam) / Real.sqrt lam) ^ 2)) =
          ∫ u in (1 / Real.sqrt lam)..2, Real.exp (-u ^ 2) :=
        intervalIntegral.integral_congr fun u _ ↦ by
          congr 2; field_simp [hsr_pos.ne']; ring
      rw [hcongr] at hcomp
      calc K * ∫ s in A..B, Real.exp (-((s - lam) / Real.sqrt lam) ^ 2)
          = K * Real.sqrt lam *
              ((Real.sqrt lam)⁻¹ * ∫ s in A..B, Real.exp (-((s - lam) / Real.sqrt lam) ^ 2)) := by
              field_simp [hsr_pos.ne']
        _ = K * Real.sqrt lam * ∫ u in (1 / Real.sqrt lam)..2, Real.exp (-u ^ 2) := by rw [← hcomp]
    have hgauss_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-u ^ 2)) (Set.Ioi 0) :=
      (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn.congr_fun
        (fun u _ ↦ by ring_nf) measurableSet_Ioi
    have hgauss_split : (∫ u in (1 / Real.sqrt lam)..2, Real.exp (-u ^ 2)) =
        (∫ u in Set.Ioi 0, Real.exp (-u ^ 2)) -
          (∫ u in (0 : ℝ)..(1 / Real.sqrt lam), Real.exp (-u ^ 2)) -
          (∫ u in Set.Ioi 2, Real.exp (-u ^ 2)) := by
      have h1 := intervalIntegral.integral_Ioi_sub_Ioi hgauss_int (by positivity : (0 : ℝ) ≤ 2)
      have hcont : Continuous (fun u : ℝ ↦ Real.exp (-u ^ 2)) := by fun_prop
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) 0 (1 / Real.sqrt lam))
        (hcont.intervalIntegrable (μ := volume) (1 / Real.sqrt lam) 2)
      linarith
    have hhead_le : (∫ u in (0 : ℝ)..(1 / Real.sqrt lam), Real.exp (-u ^ 2)) ≤ 1 / 100 := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      have hnorm := MeasureTheory.norm_setIntegral_le_of_norm_le_const
        (s := Set.Ioc 0 (1 / Real.sqrt lam)) (measure_Ioc_lt_top (μ := volume)) fun u _ ↦
        (Real.norm_of_nonneg (Real.exp_pos (-u ^ 2)).le).trans_le
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))
      rw [Real.volume_real_Ioc_of_le (by positivity), sub_zero, one_mul,
        Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ (Real.exp_pos _).le)]
        at hnorm
      exact hnorm.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) hsr_100)
    have htail_gauss : (∫ u in Set.Ioi 2, Real.exp (-u ^ 2)) ≤ 1 / 64 := by
      rw [TauCeti.Real.integral_Ioi_exp_neg_sq 2]
      have herfc := TauCeti.Real.neg_one_pow_mul_erfc_sub_erfcAsympSum_pos 1 two_pos
      rw [pow_one, neg_one_mul, neg_sub, sub_pos, show TauCeti.Real.erfcAsympSum 1 2 =
        Real.exp (-2 ^ 2) / (Real.sqrt Real.pi * 2) by simp [TauCeti.Real.erfcAsympSum_def]]
        at herfc
      have hmul := mul_lt_mul_of_pos_left herfc (by positivity : 0 < Real.sqrt Real.pi / 2)
      rw [show Real.sqrt Real.pi / 2 * (Real.exp (-2 ^ 2) / (Real.sqrt Real.pi * 2)) =
        Real.exp (-4) / 4 by field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; norm_num; ring]
        at hmul
      have he4 : Real.exp (-4 : ℝ) ≤ 1 / 16 := by
        rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (by positivity)]
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h2 : (2 : ℝ) ^ 4 ≤ Real.exp (4 : ℝ) := by
          calc (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ zero_le_two h1 4
            _ = Real.exp (4 * 1) := by rw [← Real.exp_nat_mul]; norm_num
            _ = Real.exp 4 := by ring_nf
        linarith [show (16 : ℝ) ≤ (2 : ℝ) ^ 4 by norm_num]
      linarith
    have hgauss_lb : (4 / 9 : ℝ) * Real.sqrt Real.pi ≤
        ∫ u in (1 / Real.sqrt lam)..2, Real.exp (-u ^ 2) := by
      have hg0 : ∫ u in Set.Ioi 0, Real.exp (-u ^ 2) = Real.sqrt Real.pi / 2 := by
        simpa using integral_gaussian_Ioi (1 : ℝ)
      rw [hgauss_split, hg0]; linarith
    have hK_prod : (1 / 3 : ℝ) * M ≤
        K * Real.sqrt lam * ((4 / 9 : ℝ) * Real.sqrt Real.pi) := by
      have hf_eq : asymptoticAmplitude 1 1 1 1 xd xs xc lam =
          C₀ * lam ^ (-(3 / 2 : ℝ)) * (1 / 4) := by
        rw [asymptoticAmplitude_def]
        have hxc2 : xc 2 = lam := by simp [xc]
        dsimp [C₀]; rw [hxc2, show (lam / (lam + 1 * 1 * 1 * lam)) ^ 2 = 1 / 4 by
          field_simp [hlam.ne']; ring]
      dsimp [M, K]; rw [hf_eq, Real.sqrt_mul Real.pi_pos.le]
      have hterm_nn : 0 ≤ C₀ * lam ^ (-(3 / 2 : ℝ)) * (1 / 4) *
          (Real.sqrt Real.pi * Real.sqrt lam * Real.exp (-2 * lam)) := by positivity
      calc (1 / 3 : ℝ) * ((Real.sqrt Real.pi * Real.sqrt lam) * Real.exp (-2 * lam) *
              (C₀ * lam ^ (-(3 / 2 : ℝ)) * (1 / 4)))
          = (1 / 3 : ℝ) * (C₀ * lam ^ (-(3 / 2 : ℝ)) * (1 / 4) *
              (Real.sqrt Real.pi * Real.sqrt lam * Real.exp (-2 * lam))) := by ring
        _ ≤ (9 / 25 : ℝ) * (C₀ * lam ^ (-(3 / 2 : ℝ)) * (1 / 4) *
              (Real.sqrt Real.pi * Real.sqrt lam * Real.exp (-2 * lam))) :=
            mul_le_mul_of_nonneg_right (by norm_num) hterm_nn
        _ = _ := by ring
    exact hK_prod.trans ((mul_le_mul_of_nonneg_left hgauss_lb (by dsimp [K]; positivity)).trans
      (hsubst ▸ hIoc_ge.trans hmono))
  have hsplit_t := intervalIntegral.integral_Ioi_sub_Ioi
    (integrableOn_Ioi_asymptoticResponse one_pos one_pos one_pos zero_le_one 1
      (v := 1) (D := 1) (μa := 1) (β := 1) hxd hxs hxc) (by linarith : (0 : ℝ) ≤ lam + 1)
  have habs_gap : (1 / 4 : ℝ) * M ≤
      |(∫ s in (0 : ℝ)..(lam + 1), asymptoticResponse 1 1 1 1 1 xd xs xc s) - M| := by
    rw [abs_sub_comm]
    exact (by linarith [hIoi_hi, htail_lo, hsplit_t] : (1 / 4 : ℝ) * M ≤
      M - ∫ s in (0 : ℝ)..(lam + 1), asymptoticResponse 1 1 1 1 1 xd xs xc s).trans
      (le_abs_self _)
  refine ⟨habs_gap, ?_⟩
  have hC_lt : C * lam ^ (-(1 / 2 : ℝ)) * Real.exp (-2 * lam) *
      asymptoticAmplitude 1 1 1 1 xd xs xc lam < (1 / 4 : ℝ) * M := by
    have hlam_hlf : lam ^ (-(1 / 2 : ℝ)) = (Real.sqrt lam)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hlam.le]
    have h4C : 4 * |C| + 1 ≤ lam := le_trans (le_max_right _ _) (le_max_right _ _)
    have hC_step : C * (Real.sqrt lam)⁻¹ < (1 / 4 : ℝ) * Real.sqrt (Real.pi * lam) := by
      rw [Real.sqrt_mul Real.pi_pos.le]
      have hC1 : C * (Real.sqrt lam)⁻¹ < (1 / 4 : ℝ) * Real.sqrt lam := by
        calc C * (Real.sqrt lam)⁻¹ < ((1 / 4 : ℝ) * lam) * (Real.sqrt lam)⁻¹ :=
              mul_lt_mul_of_pos_right (by linarith [le_abs_self C]) (inv_pos.mpr hsr_pos)
          _ = (1 / 4 : ℝ) * (Real.sqrt lam * Real.sqrt lam) * (Real.sqrt lam)⁻¹ := by
              rw [Real.mul_self_sqrt hlam.le]
          _ = (1 / 4 : ℝ) * Real.sqrt lam := by field_simp [hsr_pos.ne']
      nlinarith
    dsimp [M]; rw [hlam_hlf]
    have ha_pos := asymptoticAmplitude_pos one_pos one_pos zero_le_one one_pos hlam hxd hxs hxc
    calc C * (Real.sqrt lam)⁻¹ * Real.exp (-2 * lam) *
          asymptoticAmplitude 1 1 1 1 xd xs xc lam
        < ((1 / 4 : ℝ) * Real.sqrt (Real.pi * lam)) * Real.exp (-2 * lam) *
            asymptoticAmplitude 1 1 1 1 xd xs xc lam := by gcongr
      _ = _ := by ring
  exact lt_of_lt_of_le hC_lt habs_gap

end Papers.arxiv_2502_01037
