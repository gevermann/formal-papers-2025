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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Lifetime Asymptotics for Time-Domain FDOT

This module formalizes Lemma 2.1 of the small-lifetime (`ℓ ≪ 1`) asymptotic analysis of the
time-domain fluorescence diffuse optical tomography (FDOT) forward model from Chen, Eom, Nakamura,
and Nishimura (`arXiv:2502.01037`, CC BY 4.0), in Lean with standard Lean axioms. Proposition 2.4,
Definition 2.2, and Theorem 2.3 live in downstream modules.

## Main declarations

- Lemma 2.1 (`\eqref{1st_asym_um}`): `Papers.«arxiv-2502.01037».zeroLifetimeResponse_asymp`,
  bounded-horizontal corollary
  `Papers.«arxiv-2502.01037».zeroLifetimeResponse_asymp_of_horiz_bound`,
  and exact counterexamples
  `Papers.«arxiv-2502.01037».zeroLifetimeResponse_asymp_counterexample_fixed_depth`
  and `Papers.«arxiv-2502.01037».zeroLifetimeResponse_asymp_counterexample_quad_time`.

## Source correspondence (`arXiv.tex`)

- Section 2.1 (`\eqref{uma_constr}`, `\eqref{1st_asym_um}`, Lemma 2.1):
  `zeroLifetimeResponse_asymp`, `zeroLifetimeResponse_asymp_of_horiz_bound`,
  `zeroLifetimeResponse_asymp_counterexample_fixed_depth`, and
  `zeroLifetimeResponse_asymp_counterexample_quad_time`. Proposition 2.4, Definition 2.2, and
  Theorem 2.3 live in downstream modules.

## Formalization notes

- Lemma 2.1 (`\eqref{1st_asym_um}`): `\eqref{uma_constr}` constrains only
  `|‖x_d - x_c‖² - ‖x_s - x_c‖²| ≤ C t`, not `t` itself relative to `λ` or `x_{c3}`; fixing
  `(x_{c3}, t)` or taking `t = λ²` falsifies the `O(u_m^a(t) λ⁻¹)` remainder. The sharp theorem
  requires `t ≥ t_min > 0`, `C_lo λ ≤ t ≤ C_hi λ`, and `x_{c3} ≥ ε₀ λ`. (Proposition 2.4 and
  Definition 2.2 errata live in downstream modules.)
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2502_01037

private lemma norm_sub_sq_eq_sum_local (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]

private lemma ne_of_boundary_of_upperHalfSpace_local {x xc : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ boundaryPlane) (hxc : xc ∈ upperHalfSpace) : x ≠ xc := fun h ↦ by
  rw [mem_boundaryPlane_iff] at hx; rw [mem_upperHalfSpace_iff] at hxc; rw [h] at hx; linarith

private lemma measurable_levy_conv_local (a b t : ℝ) :
    Measurable (fun s : ℝ ↦ ((t - s) * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-a / (t - s) - b / s)) :=
  (((measurable_const.sub measurable_id).mul measurable_id).pow_const _).mul
    (Real.measurable_exp.comp ((measurable_const.div (measurable_const.sub measurable_id)).sub
      (measurable_const.div measurable_id)))

private lemma integrableOn_levy_conv_local {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ ((t - s) * s) ^ (-(3 / 2 : ℝ)) *
      Real.exp (-a / (t - s) - b / s)) (Set.Ioo 0 t) := by
  let M : ℝ := 4 * t / (a ^ 2 * b ^ 2)
  refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M)).mono'
    (measurable_levy_conv_local a b t).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have h1 : 0 < t - s := sub_pos.mpr hs.2
  have h2 : 0 < s := hs.1
  have hprod : 0 < (t - s) * s := mul_pos h1 h2
  have hexp_bound : ∀ {c u : ℝ}, 0 < c → 0 < u → Real.exp (-c / u) ≤ 2 * u ^ 2 / c ^ 2 := by
    intro c u hc hu
    have hpow : (c / u) ^ 2 / 2 ≤ Real.exp (c / u) := by
      have h := Real.pow_div_factorial_le_exp (c / u) (by positivity) 2
      simpa [Nat.factorial] using h
    rw [show -c / u = -(c / u) by ring, Real.exp_neg]
    exact (inv_anti₀ (by positivity) hpow).trans_eq (by field_simp [hc.ne', hu.ne'])
  have hrpow_nn : 0 ≤ ((t - s) * s) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hprod.le _
  rw [Real.norm_of_nonneg (mul_nonneg hrpow_nn (Real.exp_pos _).le)]
  have hexp1 : Real.exp (-a / (t - s) - b / s) ≤
      (2 * (t - s) ^ 2 / a ^ 2) * (2 * s ^ 2 / b ^ 2) := by
    rw [sub_eq_add_neg, Real.exp_add]
    refine mul_le_mul (hexp_bound ha h1) ?_ (Real.exp_pos _).le (by positivity)
    rw [← neg_div]
    exact hexp_bound hb h2
  have hrpow_sq : ((t - s) * s) ^ (-(3 / 2 : ℝ)) * ((t - s) ^ 2 * s ^ 2) =
      Real.sqrt ((t - s) * s) := by
    rw [show (t - s) ^ 2 * s ^ 2 = ((t - s) * s) ^ (2 : ℝ) by norm_cast; ring,
      ← Real.rpow_add hprod, show -(3 / 2 : ℝ) + 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have hsqrt_le : Real.sqrt ((t - s) * s) ≤ t := by
    rw [Real.sqrt_le_left ht.le]; nlinarith
  calc ((t - s) * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-a / (t - s) - b / s)
      ≤ ((t - s) * s) ^ (-(3 / 2 : ℝ)) * ((2 * (t - s) ^ 2 / a ^ 2) * (2 * s ^ 2 / b ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp1 hrpow_nn
    _ = 4 / (a ^ 2 * b ^ 2) * (((t - s) * s) ^ (-(3 / 2 : ℝ)) * ((t - s) ^ 2 * s ^ 2)) := by ring
    _ = 4 / (a ^ 2 * b ^ 2) * Real.sqrt ((t - s) * s) := by rw [hrpow_sq]
    _ ≤ M := by
        dsimp [M]; rw [show 4 * t / (a ^ 2 * b ^ 2) = 4 / (a ^ 2 * b ^ 2) * t by ring]
        exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)

private lemma robinKernelPrefactor_mul_erfcTerm_local {v D β h t : ℝ} (hv : 0 < v) (hD : 0 < D)
    (hβ : 0 < β) (hh : 0 < h) (ht : 0 < t) :
    β * Real.sqrt (Real.pi * v * D * t) * Real.exp ((robinKernelArg v D β h t) ^ 2) *
        (Real.exp (-(robinKernelArg v D β h t) ^ 2) /
          (Real.sqrt Real.pi * robinKernelArg v D β h t)) =
      2 * β * v * D * t / (h + 2 * β * v * D * t) := by
  set ξ := robinKernelArg v D β h t; have hden : 0 < h + 2 * β * v * D * t := by positivity
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hvdt : 0 < Real.sqrt (v * D * t) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt : Real.sqrt (Real.pi * v * D * t) = Real.sqrt Real.pi * Real.sqrt (v * D * t) := by
    rw [show Real.pi * v * D * t = Real.pi * (v * D * t) by ring]
    exact Real.sqrt_mul Real.pi_pos.le _
  have hsqrt4 : Real.sqrt (4 * v * D * t) = 2 * Real.sqrt (v * D * t) := by
    rw [show 4 * v * D * t = 2 ^ 2 * (v * D * t) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]
  have hexp : Real.exp (ξ ^ 2) * Real.exp (-ξ ^ 2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [show β * Real.sqrt (Real.pi * v * D * t) * Real.exp (ξ ^ 2) * (Real.exp (-ξ ^ 2) /
        (Real.sqrt Real.pi * ξ)) = β * (Real.sqrt Real.pi * Real.sqrt (v * D * t)) *
        (Real.exp (ξ ^ 2) * Real.exp (-ξ ^ 2)) / (Real.sqrt Real.pi * ξ) by rw [hsqrt]; ring,
    hexp, mul_one, show ξ = (h + 2 * β * v * D * t) / (2 * Real.sqrt (v * D * t)) by
      dsimp [ξ]; rw [robinKernelArg_def, hsqrt4]]
  field_simp [hπ.ne', hvdt.ne', hden.ne']; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ v * D * t)]

/-! ### Lemma 2.1: asymptotic behavior of the zero-lifetime response `u_m` -/

private lemma integral_Ioo_levy_conv_div_robin_lt {v D β h a b t : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hβ : 0 < β) (hh : 0 < h) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    ∫ s in Set.Ioo 0 t, ((t - s) * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-a / (t - s) - b / s) *
        (h / (h + 2 * β * v * D * (t - s))) * (h / (h + 2 * β * v * D * s)) ≤
      (h / (h + β * v * D * t)) ^ 2 *
        ((∫ s in Set.Ioo 0 t, ((t - s) * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-a / (t - s) - b / s)) +
          (β * v * D / h) ^ 2 *
            (∫ s in Set.Ioo 0 t, (t - 2 * s) ^ 2 * ((t - s) * s) ^ (-(3 / 2 : ℝ)) *
              Real.exp (-a / (t - s) - b / s))) := by
  let g1 : ℝ → ℝ := fun s ↦ ((t - s) * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-a / (t - s) - b / s)
  let m : ℝ := h + β * v * D * t
  have hm : 0 < m := by positivity
  let lhsF : ℝ → ℝ := fun s ↦ g1 s * (h / (h + 2 * β * v * D * (t - s))) *
    (h / (h + 2 * β * v * D * s))
  have hint1 : IntegrableOn g1 (Set.Ioo 0 t) := integrableOn_levy_conv_local ha hb ht
  have hmeas_lhs : Measurable lhsF := by
    have hK : Measurable (fun τ : ℝ ↦ h / (h + 2 * β * v * D * τ)) :=
      measurable_const.div (measurable_const.add (measurable_id.const_mul _))
    exact ((measurable_levy_conv_local a b t).mul
      (hK.comp (measurable_const.sub measurable_id))).mul hK
  have hint_lhs : IntegrableOn lhsF (Set.Ioo 0 t) := by
    refine hint1.mono' hmeas_lhs.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hs0 : 0 < s := hs.1
    have hk1 : h / (h + 2 * β * v * D * (t - s)) ≤ 1 := (div_le_one (by positivity)).mpr
      (by linarith [mul_pos (by positivity : 0 < 2 * β * v * D) hts])
    have hk2 : h / (h + 2 * β * v * D * s) ≤ 1 := (div_le_one (by positivity)).mpr
      (by linarith [mul_pos (by positivity : 0 < 2 * β * v * D) hs0])
    have hg1 : 0 ≤ g1 s := mul_nonneg (Real.rpow_nonneg (mul_pos hts hs0).le _) (Real.exp_pos _).le
    have h1 : 0 ≤ h / (h + 2 * β * v * D * (t - s)) := by positivity
    have h2 : 0 ≤ h / (h + 2 * β * v * D * s) := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hg1 h1) h2)]
    nlinarith [mul_le_mul hk1 hk2 h2 zero_le_one]
  have hint_sq : IntegrableOn (fun s ↦ (t - 2 * s) ^ 2 * g1 s) (Set.Ioo 0 t) := by
    have hmeas : Measurable (fun s ↦ (t - 2 * s) ^ 2 * g1 s) :=
      ((measurable_const.sub (measurable_id.const_mul 2)).pow_const 2).mul
        (measurable_levy_conv_local a b t)
    refine (hint1.const_mul (t ^ 2)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hg1 : 0 ≤ g1 s := mul_nonneg (Real.rpow_nonneg
      (mul_nonneg (sub_nonneg.mpr hs.2.le) hs.1.le) _) (Real.exp_pos _).le
    have hbd : (t - 2 * s) ^ 2 ≤ t ^ 2 := by nlinarith [hs.1, hs.2]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hg1)]
    exact mul_le_mul_of_nonneg_right hbd hg1
  have hrhs_int : IntegrableOn (fun s ↦ (h / m) ^ 2 *
      (g1 s + (β * v * D / h) ^ 2 * ((t - 2 * s) ^ 2 * g1 s))) (Set.Ioo 0 t) :=
    (hint1.add (hint_sq.const_mul _)).const_mul _
  refine (setIntegral_mono_on hint_lhs hrhs_int measurableSet_Ioo fun s hs ↦ ?_).trans_eq ?_
  · have h1d : 0 < h + 2 * β * v * D * (t - s) := by
      have : 0 < t - s := sub_pos.mpr hs.2; positivity
    have h2d : 0 < h + 2 * β * v * D * s := by
      have : 0 < s := hs.1; positivity
    have hprod_ge : h ^ 2 ≤ (h + 2 * β * v * D * (t - s)) * (h + 2 * β * v * D * s) := by
      nlinarith [mul_pos (by positivity : 0 < 2 * β * v * D) (sub_pos.mpr hs.2),
        mul_pos (by positivity : 0 < 2 * β * v * D) hs.1]
    have hden_eq : (h + 2 * β * v * D * (t - s)) * (h + 2 * β * v * D * s) =
        m ^ 2 - (β * v * D) ^ 2 * (t - 2 * s) ^ 2 := by dsimp [m]; ring
    have hdiff_id : (h / (h + 2 * β * v * D * (t - s))) * (h / (h + 2 * β * v * D * s)) -
        (h / m) ^ 2 = (h / m) ^ 2 * ((β * v * D) ^ 2 * (t - 2 * s) ^ 2 /
          ((h + 2 * β * v * D * (t - s)) * (h + 2 * β * v * D * s))) := by
      have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm.ne'
      have h12 : (h + 2 * β * v * D * (t - s)) * (h + 2 * β * v * D * s) ≠ 0 :=
        (mul_pos h1d h2d).ne'
      field_simp [hm2, h12]; rw [hden_eq]; ring
    have hfrac_le : (β * v * D) ^ 2 * (t - 2 * s) ^ 2 /
        ((h + 2 * β * v * D * (t - s)) * (h + 2 * β * v * D * s)) ≤
        (β * v * D / h) ^ 2 * (t - 2 * s) ^ 2 := by
      rw [show (β * v * D / h) ^ 2 * (t - 2 * s) ^ 2 = (β * v * D) ^ 2 * (t - 2 * s) ^ 2 / h ^ 2
        by ring]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos hh 2) hprod_ge
    have hg1 : 0 ≤ g1 s := mul_nonneg (Real.rpow_nonneg
      (mul_nonneg (sub_nonneg.mpr hs.2.le) hs.1.le) _) (Real.exp_pos _).le
    have hpt_le : (h / (h + 2 * β * v * D * (t - s))) * (h / (h + 2 * β * v * D * s)) ≤
        (h / m) ^ 2 * (1 + (β * v * D / h) ^ 2 * (t - 2 * s) ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hfrac_le (sq_nonneg (h / m))]
    dsimp [lhsF]
    calc g1 s * (h / (h + 2 * β * v * D * (t - s))) * (h / (h + 2 * β * v * D * s))
        = ((h / (h + 2 * β * v * D * (t - s))) * (h / (h + 2 * β * v * D * s))) * g1 s := by ring
      _ ≤ (h / m) ^ 2 * (1 + (β * v * D / h) ^ 2 * (t - 2 * s) ^ 2) * g1 s :=
          mul_le_mul_of_nonneg_right hpt_le hg1
      _ = (h / m) ^ 2 * (g1 s + (β * v * D / h) ^ 2 * ((t - 2 * s) ^ 2 * g1 s)) := by ring
  · have heq_int : (∫ s in Set.Ioo 0 t, (t - 2 * s) ^ 2 * g1 s) =
        ∫ s in Set.Ioo 0 t, (t - 2 * s) ^ 2 * ((t - s) * s) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-a / (t - s) - b / s) :=
      setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by dsimp [g1]; ring
    rw [integral_const_mul, integral_add hint1 (hint_sq.const_mul _), integral_const_mul,
      heq_int]

private lemma robinKernel_prod_gt {v D β h t s : ℝ} (hv : 0 < v) (hD : 0 < D) (hβ : 0 < β)
    (hh : 0 < h) (hs0 : 0 < s) (hst : s < t) :
    (h / (h + β * v * D * t)) ^ 2 <
      robinKernelFactor v D β h (t - s) * robinKernelFactor v D β h s := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have h1 := robinKernelFactor_gt hv hD hβ hh hts
  have h2 := robinKernelFactor_gt hv hD hβ hh hs0
  have hden1 : 0 < h + 2 * β * v * D * (t - s) := by positivity
  have hden2 : 0 < h + 2 * β * v * D * s := by positivity
  have hmul : (h / (h + 2 * β * v * D * (t - s))) * (h / (h + 2 * β * v * D * s)) <
      robinKernelFactor v D β h (t - s) * robinKernelFactor v D β h s :=
    mul_lt_mul' h1.le h2 (by positivity) (robinKernelFactor_pos hv hD hβ hh hts)
  have hden_le : (h + 2 * β * v * D * (t - s)) * (h + 2 * β * v * D * s) ≤
      (h + β * v * D * t) ^ 2 := by nlinarith [sq_nonneg (β * v * D * (t - 2 * s))]
  have hsq : (h / (h + β * v * D * t)) ^ 2 ≤
      (h / (h + 2 * β * v * D * (t - s))) * (h / (h + 2 * β * v * D * s)) := by
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_left (sq_nonneg h) (mul_pos hden1 hden2) hden_le
  exact lt_of_le_of_lt hsq hmul

private lemma asymptoticPrefactor_mul_exp_eq {v D μa β c t : ℝ} (hv : 0 < v) (hD : 0 < D)
    (ht : 0 < t) {xd xs xc : EuclideanSpace ℝ (Fin 3)} (hxd : xd ∈ boundaryPlane)
    (hxs : xs ∈ boundaryPlane) (hxc : xc ∈ upperHalfSpace) :
    let a := ‖xd - xc‖ ^ 2 / (4 * v * D); let b := ‖xs - xc‖ ^ 2 / (4 * v * D)
    (c * Real.exp (-(v * μa * t)) / (16 * Real.pi ^ 3 * D ^ 2 * v)) *
        (Real.sqrt Real.pi * (1 / Real.sqrt a + 1 / Real.sqrt b) * t ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(Real.sqrt a + Real.sqrt b) ^ 2 / t)) *
        (xc 2 / (xc 2 + β * v * D * t)) ^ 2 =
      asymptoticResponse v D μa β c xd xs xc t *
        Real.exp ((‖xd - xc‖ - ‖xs - xc‖) ^ 2 / (4 * v * D * t)) := by
  intro a b
  have h1 := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_boundary_of_upperHalfSpace_local hxd hxc))
  have h2 := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_boundary_of_upperHalfSpace_local hxs hxc))
  have ha_sq : Real.sqrt a = ‖xd - xc‖ / (2 * Real.sqrt (v * D)) := by
    dsimp [a]; rw [show 4 * v * D = (2 * Real.sqrt (v * D)) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq h1.le, Real.sqrt_sq (by positivity)]
  have hb_sq : Real.sqrt b = ‖xs - xc‖ / (2 * Real.sqrt (v * D)) := by
    dsimp [b]; rw [show 4 * v * D = (2 * Real.sqrt (v * D)) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq h2.le, Real.sqrt_sq (by positivity)]
  have hexp_eq : -(Real.sqrt a + Real.sqrt b) ^ 2 / t =
      -(distParam v D xd xs xc) ^ 2 / t + (‖xd - xc‖ - ‖xs - xc‖) ^ 2 / (4 * v * D * t) := by
    rw [ha_sq, hb_sq, distParam_sq hv hD]
    have hsvd : Real.sqrt (v * D) ^ 2 = v * D := Real.sq_sqrt (by positivity)
    have hr := (Real.sqrt_pos.mpr (by positivity : 0 < v * D)).ne'
    field_simp [hr, hv.ne', hD.ne', ht.ne']
    rw [hsvd]; ring
  have hsqrtπ : Real.pi ^ (5 / 2 : ℝ) = Real.pi ^ 2 * Real.sqrt Real.pi := by
    rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_two, ← Real.sqrt_eq_rpow]
  have hsqrtv : v ^ (1 / 2 : ℝ) = Real.sqrt v := (Real.sqrt_eq_rpow v).symm
  have hsqrtD : D ^ (3 / 2 : ℝ) = D * Real.sqrt D := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hD, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [asymptoticResponse_def, asymptoticPrefactor_def, absorptionRate_def, hexp_eq, Real.exp_add,
    ha_sq, hb_sq, hsqrtπ, hsqrtv, hsqrtD, Real.sqrt_mul hv.le]
  have hπne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hvne : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have hDne : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hinv : 1 / (‖xd - xc‖ / (2 * (Real.sqrt v * Real.sqrt D))) +
        1 / (‖xs - xc‖ / (2 * (Real.sqrt v * Real.sqrt D))) =
      2 * (Real.sqrt v * Real.sqrt D) * (‖xd - xc‖⁻¹ + ‖xs - xc‖⁻¹) := by
    field_simp [h1.ne', h2.ne', hvne, hDne]
  rw [hinv]
  have hpref_eq : c * Real.sqrt Real.pi * Real.sqrt v * Real.sqrt D /
        (8 * Real.pi ^ 3 * D ^ 2 * v) =
      c / (8 * (Real.pi ^ 2 * Real.sqrt Real.pi) * Real.sqrt v * (D * Real.sqrt D)) := by
    have h1s : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have h2s : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
    have h3s : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
    rw [div_eq_div_iff (by positivity) (by positivity)]
    calc c * Real.sqrt Real.pi * Real.sqrt v * Real.sqrt D *
          (8 * (Real.pi ^ 2 * Real.sqrt Real.pi) * Real.sqrt v * (D * Real.sqrt D))
        = c * 8 * Real.pi ^ 2 * D * (Real.sqrt Real.pi ^ 2) * (Real.sqrt v ^ 2) *
            (Real.sqrt D ^ 2) := by ring
      _ = c * 8 * Real.pi ^ 2 * D * Real.pi * v * D := by rw [h1s, h2s, h3s]
      _ = c * (8 * Real.pi ^ 3 * D ^ 2 * v) := by ring
  calc c * Real.exp (-(v * μa * t)) / (16 * Real.pi ^ 3 * D ^ 2 * v) *
        (Real.sqrt Real.pi * (2 * (Real.sqrt v * Real.sqrt D) * (‖xd - xc‖⁻¹ + ‖xs - xc‖⁻¹)) *
          t ^ (-(3 / 2 : ℝ)) * (Real.exp (-(distParam v D xd xs xc) ^ 2 / t) *
            Real.exp ((‖xd - xc‖ - ‖xs - xc‖) ^ 2 / (4 * v * D * t)))) *
        (xc 2 / (xc 2 + β * v * D * t)) ^ 2
      = (c * Real.sqrt Real.pi * Real.sqrt v * Real.sqrt D / (8 * Real.pi ^ 3 * D ^ 2 * v)) *
          (‖xd - xc‖⁻¹ + ‖xs - xc‖⁻¹) * Real.exp (-(v * μa * t)) * t ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(distParam v D xd xs xc) ^ 2 / t) * (xc 2 / (xc 2 + β * v * D * t)) ^ 2 *
          Real.exp ((‖xd - xc‖ - ‖xs - xc‖) ^ 2 / (4 * v * D * t)) := by ring
    _ = _ := by rw [hpref_eq]

/-- Sharp quantitative Lemma 2.1 (`\eqref{1st_asym_um}`): for `‖x_d - x_c‖, ‖x_s - x_c‖`
comparable with `x_{c3} ≥ ε₀ λ`, `|‖x_d - x_c‖² - ‖x_s - x_c‖²| ≤ C t`, and `t` bounded on both
sides relative to `λ` (`C_lo λ ≤ t ≤ C_hi λ` and `t ≥ t_min`), the relative error
`(u_m - u_m^a) / u_m^a` is `O(λ⁻¹)`. -/
theorem zeroLifetimeResponse_asymp {v D μa β c C C_lo C_hi t_min ε₀ : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hβ : 0 < β) (hc : 0 < c) (hC : 0 ≤ C) (hC_lo : 0 < C_lo)
    (hC_hi : 0 < C_hi) (_ht_min : 0 < t_min) (hε₀ : 0 < ε₀) :
    ∃ (C₁ : ℝ) (Λ₀ : ℝ), 0 < C₁ ∧ 0 < Λ₀ ∧
      ∀ (xd xs xc : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
        xd ∈ boundaryPlane → xs ∈ boundaryPlane → xc ∈ upperHalfSpace →
        t_min ≤ t → C_lo * distParam v D xd xs xc ≤ t → t ≤ C_hi * distParam v D xd xs xc →
        |‖xd - xc‖ ^ 2 - ‖xs - xc‖ ^ 2| ≤ C * t →
        ε₀ * distParam v D xd xs xc ≤ xc 2 →
        Λ₀ ≤ distParam v D xd xs xc →
        |zeroLifetimeResponse v D μa β c xd xs xc t -
            asymptoticResponse v D μa β c xd xs xc t| ≤
          C₁ * asymptoticResponse v D μa β c xd xs xc t / distParam v D xd xs xc := by
  let eB : ℝ := Real.exp (C ^ 2 * C_hi / (16 * v * D * ε₀ ^ 2))
  let K_rob : ℝ := 2 / (β * ε₀) + 1 / (β ^ 2 * ε₀ ^ 2)
  let K_var : ℝ := 2 * (β * v * D / ε₀) ^ 2 * (C_hi ^ 3 * (v * D) / ε₀ ^ 2 +
    C_hi ^ 2 * (C * C_hi / (4 * ε₀ ^ 2)) ^ 2)
  let K_rem : ℝ := K_rob + K_var * (1 + K_rob)
  let K_exp : ℝ := 2 * eB * (C ^ 2 * C_hi / (16 * v * D * ε₀ ^ 2))
  let C₁ : ℝ := (1 + K_rem) * K_exp + K_rem
  let Λ₀ : ℝ := max 1 (C ^ 2 * C_hi / (16 * v * D * ε₀ ^ 2))
  refine ⟨C₁, Λ₀, ?_, ?_, ?_⟩
  · have hKr : 0 < K_rem := by dsimp [K_rem, K_rob, K_var]; positivity
    dsimp [C₁]; positivity
  · dsimp [Λ₀]; positivity
  intro xd xs xc t hxd hxs hxc _ ht_lo ht_hi hdiff hdepth hΛ
  set lam := distParam v D xd xs xc; set h := xc 2
  have hlam1 : 1 ≤ lam := le_trans (le_max_left _ _) hΛ
  have hlam_pos : 0 < lam := by linarith
  have ht_pos : 0 < t := lt_of_lt_of_le (mul_pos hC_lo hlam_pos) ht_lo
  have hxc_pos : 0 < h := (mem_upperHalfSpace_iff xc).mp hxc
  have hxd_pos : 0 < ‖xd - xc‖ := norm_pos_iff.mpr
    (sub_ne_zero.mpr (ne_of_boundary_of_upperHalfSpace_local hxd hxc))
  have hxs_pos : 0 < ‖xs - xc‖ := norm_pos_iff.mpr
    (sub_ne_zero.mpr (ne_of_boundary_of_upperHalfSpace_local hxs hxc))
  have hsum_bd : 2 * ε₀ * lam ≤ ‖xd - xc‖ + ‖xs - xc‖ := by
    have hx1 : h ^ 2 ≤ ‖xd - xc‖ ^ 2 := by
      rw [norm_sub_sq_eq_sum_local, (mem_boundaryPlane_iff xd).mp hxd]
      nlinarith [sq_nonneg (xd 0 - xc 0), sq_nonneg (xd 1 - xc 1)]
    have hx2 : h ^ 2 ≤ ‖xs - xc‖ ^ 2 := by
      rw [norm_sub_sq_eq_sum_local, (mem_boundaryPlane_iff xs).mp hxs]
      nlinarith [sq_nonneg (xs 0 - xc 0), sq_nonneg (xs 1 - xc 1)]
    have h1 := (abs_le_of_sq_le_sq' hx1 hxd_pos.le).2
    have h2 := (abs_le_of_sq_le_sq' hx2 hxs_pos.le).2
    linarith
  let a := ‖xd - xc‖ ^ 2 / (4 * v * D); let b := ‖xs - xc‖ ^ 2 / (4 * v * D)
  have ha : 0 < a := div_pos (sq_pos_of_pos hxd_pos) (by positivity)
  have hb : 0 < b := div_pos (sq_pos_of_pos hxs_pos) (by positivity)
  have ha_s : Real.sqrt a = ‖xd - xc‖ / (2 * Real.sqrt (v * D)) := by
    dsimp [a]; rw [show 4 * v * D = (2 * Real.sqrt (v * D)) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq hxd_pos.le, Real.sqrt_sq (by positivity)]
  have hb_s : Real.sqrt b = ‖xs - xc‖ / (2 * Real.sqrt (v * D)) := by
    dsimp [b]; rw [show 4 * v * D = (2 * Real.sqrt (v * D)) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq hxs_pos.le, Real.sqrt_sq (by positivity)]
  have hsq_diff : |‖xd - xc‖ - ‖xs - xc‖| ≤ C * t / (2 * ε₀ * lam) := by
    have habs_eq : |‖xd - xc‖ ^ 2 - ‖xs - xc‖ ^ 2| =
        |‖xd - xc‖ - ‖xs - xc‖| * (‖xd - xc‖ + ‖xs - xc‖) := by
      rw [sq_sub_sq, abs_mul, abs_of_pos (by linarith), mul_comm]
    rw [habs_eq] at hdiff
    calc |‖xd - xc‖ - ‖xs - xc‖| = |‖xd - xc‖ - ‖xs - xc‖| * (‖xd - xc‖ + ‖xs - xc‖) /
          (‖xd - xc‖ + ‖xs - xc‖) := by field_simp [(by linarith : 0 < ‖xd - xc‖ + ‖xs - xc‖).ne']
      _ ≤ C * t / (2 * ε₀ * lam) := div_le_div₀ (by positivity) hdiff (by positivity) hsum_bd
  have hratio_bd : |(Real.sqrt a - Real.sqrt b) / (Real.sqrt a + Real.sqrt b)| ≤
      C * C_hi / (4 * ε₀ ^ 2 * lam) := by
    rw [ha_s, hb_s, show (‖xd - xc‖ / (2 * Real.sqrt (v * D)) -
        ‖xs - xc‖ / (2 * Real.sqrt (v * D))) /
      (‖xd - xc‖ / (2 * Real.sqrt (v * D)) + ‖xs - xc‖ / (2 * Real.sqrt (v * D))) =
      (‖xd - xc‖ - ‖xs - xc‖) / (‖xd - xc‖ + ‖xs - xc‖) by
        field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < v * D)).ne'], abs_div,
      abs_of_pos (by linarith : 0 < ‖xd - xc‖ + ‖xs - xc‖)]
    calc |‖xd - xc‖ - ‖xs - xc‖| / (‖xd - xc‖ + ‖xs - xc‖) ≤
          (C * t / (2 * ε₀ * lam)) / (2 * ε₀ * lam) :=
          div_le_div₀ (by positivity) hsq_diff (by positivity) hsum_bd
      _ ≤ (C * (C_hi * lam) / (2 * ε₀ * lam)) / (2 * ε₀ * lam) := by
          gcongr
      _ = C * C_hi / (4 * ε₀ ^ 2 * lam) := by field_simp [hlam_pos.ne']; ring
  have hab_sum_ge : ε₀ * lam / Real.sqrt (v * D) ≤ Real.sqrt a + Real.sqrt b := by
    rw [ha_s, hb_s, ← add_div]
    exact (div_le_div_of_nonneg_right hsum_bd (by positivity)).trans_eq' (by ring)
  set pref := c * Real.exp (-(v * μa * t)) / (16 * Real.pi ^ 3 * D ^ 2 * v)
  have hpref_pos : 0 < pref := by positivity
  set g1 : ℝ → ℝ := fun s ↦ ((t - s) * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-a / (t - s) - b / s)
  set K2 : ℝ → ℝ := fun s ↦ robinKernelFactor v D β h (t - s) * robinKernelFactor v D β h s
  set K2_lb : ℝ := (h / (h + β * v * D * t)) ^ 2
  have hK2_lb_pos : 0 < K2_lb := by positivity
  have hxc2 : 0 < h := (mem_upperHalfSpace_iff xc).mp hxc
  have hu_meas : Measurable (fun s ↦ g1 s * K2 s) := by
    have hK_meas : Measurable (fun τ : ℝ ↦ robinKernelFactor v D β h τ) := by
      simp only [robinKernelFactor_def, robinKernelArg_def]
      let harg : Measurable (fun τ : ℝ ↦ (h + 2 * β * v * D * τ) / Real.sqrt (4 * v * D * τ)) :=
        (measurable_const.add (measurable_id.const_mul _)).div
          (Real.continuous_sqrt.measurable.comp (measurable_id.const_mul _))
      exact measurable_const.sub (((measurable_const.mul (Real.continuous_sqrt.measurable.comp
        (measurable_id.const_mul _))).mul (Real.measurable_exp.comp (harg.pow_const 2))).mul
        (TauCeti.Real.continuous_erfc.measurable.comp harg))
    exact (measurable_levy_conv_local a b t).mul
      ((hK_meas.comp (measurable_const.sub measurable_id)).mul hK_meas)
  have hint_g1 : IntegrableOn g1 (Set.Ioo 0 t) := integrableOn_levy_conv_local ha hb ht_pos
  have hint_um : IntegrableOn (fun s ↦ g1 s * K2 s) (Set.Ioo 0 t) := by
    refine hint_g1.mono' hu_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hk1 := robinKernelFactor_lt_one hv hD hβ h (sub_pos.mpr hs.2)
    have hk2 := robinKernelFactor_lt_one hv hD hβ h hs.1
    have hk2p := robinKernelFactor_pos hv hD hβ hxc2 hs.1
    have hg1 : 0 ≤ g1 s := mul_nonneg (Real.rpow_nonneg
      (mul_nonneg (sub_nonneg.mpr hs.2.le) hs.1.le) _) (Real.exp_pos _).le
    have hK2p : 0 < K2 s := mul_pos (robinKernelFactor_pos hv hD hβ hxc2 (sub_pos.mpr hs.2)) hk2p
    rw [Real.norm_of_nonneg (mul_nonneg hg1 hK2p.le)]
    exact mul_le_of_le_one_right hg1 ((mul_le_mul hk1.le hk2.le hk2p.le zero_le_one).trans_eq
      (mul_one 1))
  have hI1_pos : 0 < ∫ s in Set.Ioo 0 t, g1 s := by
    rw [integral_Ioo_levy_conv ha hb ht_pos]; positivity
  have hum_eq : zeroLifetimeResponse v D μa β c xd xs xc t =
      pref * ∫ s in Set.Ioo 0 t, g1 s * K2 s := by
    rw [zeroLifetimeResponse_def]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hpow : -‖xd - xc‖ ^ 2 / (4 * v * D * (t - s)) + -‖xs - xc‖ ^ 2 / (4 * v * D * s) =
        -a / (t - s) - b / s := by
      dsimp [a, b]; field_simp [hv.ne', hD.ne', (sub_pos.mpr hs.2).ne', hs.1.ne']; ring
    dsimp [g1, K2, h]
    rw [mul_assoc (((t - s) * s) ^ (-(3 / 2 : ℝ))), ← Real.exp_add, hpow, mul_assoc]
  have hum_lo : pref * K2_lb * ∫ s in Set.Ioo 0 t, g1 s ≤
      zeroLifetimeResponse v D μa β c xd xs xc t := by
    rw [hum_eq, mul_assoc, ← integral_const_mul]
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (hint_g1.const_mul _) hint_um
      measurableSet_Ioo fun s hs ↦ ?_) hpref_pos.le
    have hg1 : 0 ≤ g1 s := mul_nonneg (Real.rpow_nonneg
      (mul_nonneg (sub_nonneg.mpr hs.2.le) hs.1.le) _) (Real.exp_pos _).le
    simpa only [mul_comm K2_lb] using
      mul_le_mul_of_nonneg_left (robinKernel_prod_gt hv hD hβ hxc2 hs.1 hs.2).le hg1
  have hum_hi : zeroLifetimeResponse v D μa β c xd xs xc t ≤
      pref * K2_lb * (1 + (β * h)⁻¹) ^ 2 *
        ((∫ s in Set.Ioo 0 t, g1 s) +
          (β * v * D / h) ^ 2 * ∫ s in Set.Ioo 0 t, (t - 2 * s) ^ 2 * g1 s) := by
    let g_up : ℝ → ℝ := fun s ↦ g1 s * (h / (h + 2 * β * v * D * (t - s))) *
      (h / (h + 2 * β * v * D * s))
    have hint_up : IntegrableOn g_up (Set.Ioo 0 t) := by
      refine hint_g1.mono' (Measurable.aestronglyMeasurable ?_) ?_
      · have hK : Measurable (fun τ : ℝ ↦ h / (h + 2 * β * v * D * τ)) :=
          measurable_const.div (measurable_const.add (measurable_id.const_mul _))
        exact ((measurable_levy_conv_local a b t).mul
          (hK.comp (measurable_const.sub measurable_id))).mul hK
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hts : 0 < t - s := sub_pos.mpr hs.2
        have hs0 : 0 < s := hs.1
        have h1d : 0 ≤ h / (h + 2 * β * v * D * (t - s)) := by positivity
        have h2d : 0 ≤ h / (h + 2 * β * v * D * s) := by positivity
        have hk1 : h / (h + 2 * β * v * D * (t - s)) ≤ 1 := (div_le_one (by positivity)).mpr
          (by linarith only [mul_pos (by positivity : 0 < 2 * β * v * D) hts])
        have hk2 : h / (h + 2 * β * v * D * s) ≤ 1 := (div_le_one (by positivity)).mpr
          (by linarith only [mul_pos (by positivity : 0 < 2 * β * v * D) hs0])
        have hg1 : 0 ≤ g1 s := mul_nonneg (Real.rpow_nonneg (mul_pos hts hs0).le _)
          (Real.exp_pos _).le
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hg1 h1d) h2d)]
        nlinarith only [hg1, h1d, h2d, mul_le_mul hk1 hk2 h2d zero_le_one]
    have hpt : ∫ s in Set.Ioo 0 t, g1 s * K2 s ≤
        (1 + (β * h)⁻¹) ^ 2 * ∫ s in Set.Ioo 0 t, g_up s := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_um (hint_up.const_mul _) measurableSet_Ioo fun s hs ↦ ?_
      have hg1 : 0 ≤ g1 s := mul_nonneg (Real.rpow_nonneg
        (mul_nonneg (sub_nonneg.mpr hs.2.le) hs.1.le) _) (Real.exp_pos _).le
      have hk1 := robinKernelFactor_lt_one_add_inv_mul hv hD hβ hxc2 (sub_pos.mpr hs.2)
      have hk2 := robinKernelFactor_lt_one_add_inv_mul hv hD hβ hxc2 hs.1
      have h2p := robinKernelFactor_pos hv hD hβ hxc2 hs.1
      have hmul_k := mul_le_mul hk1.le hk2.le h2p.le
        ((robinKernelFactor_pos hv hD hβ hxc2 (sub_pos.mpr hs.2)).le.trans hk1.le)
      dsimp [K2, g_up]
      have halg : (1 + (β * h)⁻¹) * (h / (h + 2 * β * v * D * (t - s))) *
          ((1 + (β * h)⁻¹) * (h / (h + 2 * β * v * D * s))) =
          (1 + (β * h)⁻¹) ^ 2 *
            ((h / (h + 2 * β * v * D * (t - s))) * (h / (h + 2 * β * v * D * s))) := by ring
      have hKprod := mul_le_mul_of_nonneg_right (hmul_k.trans_eq halg) hg1
      calc g1 s * (robinKernelFactor v D β h (t - s) * robinKernelFactor v D β h s)
          = (robinKernelFactor v D β h (t - s) * robinKernelFactor v D β h s) * g1 s := by ring
        _ ≤ (1 + (β * h)⁻¹) ^ 2 *
            ((h / (h + 2 * β * v * D * (t - s))) * (h / (h + 2 * β * v * D * s))) * g1 s :=
            hKprod
        _ = (1 + (β * h)⁻¹) ^ 2 *
            (g1 s * (h / (h + 2 * β * v * D * (t - s))) * (h / (h + 2 * β * v * D * s))) := by ring
    have hconv_up := integral_Ioo_levy_conv_div_robin_lt hv hD hβ hxc2 ha hb ht_pos
    rw [show (∫ s in Set.Ioo 0 t, (t - 2 * s) ^ 2 * ((t - s) * s) ^ (-(3 / 2 : ℝ)) *
        Real.exp (-a / (t - s) - b / s)) = ∫ s in Set.Ioo 0 t, (t - 2 * s) ^ 2 * g1 s from
        setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by dsimp [g1]; ring] at hconv_up
    change ∫ s in Set.Ioo 0 t, g_up s ≤ K2_lb * ((∫ s in Set.Ioo 0 t, g1 s) +
      (β * v * D / h) ^ 2 * ∫ s in Set.Ioo 0 t, (t - 2 * s) ^ 2 * g1 s) at hconv_up
    rw [hum_eq]
    calc pref * ∫ s in Set.Ioo 0 t, g1 s * K2 s
        ≤ pref * ((1 + (β * h)⁻¹) ^ 2 * ∫ s in Set.Ioo 0 t, g_up s) :=
          mul_le_mul_of_nonneg_left hpt hpref_pos.le
      _ ≤ pref * ((1 + (β * h)⁻¹) ^ 2 * (K2_lb * ((∫ s in Set.Ioo 0 t, g1 s) +
            (β * v * D / h) ^ 2 * ∫ s in Set.Ioo 0 t, (t - 2 * s) ^ 2 * g1 s))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hconv_up (by positivity))
            hpref_pos.le
      _ = pref * K2_lb * (1 + (β * h)⁻¹) ^ 2 * ((∫ s in Set.Ioo 0 t, g1 s) +
            (β * v * D / h) ^ 2 * ∫ s in Set.Ioo 0 t, (t - 2 * s) ^ 2 * g1 s) := by ring
  set U0 : ℝ := pref * K2_lb * ∫ s in Set.Ioo 0 t, g1 s
  have hU0_pos : 0 < U0 := by positivity
  have hU0_eq : U0 = asymptoticResponse v D μa β c xd xs xc t *
      Real.exp ((‖xd - xc‖ - ‖xs - xc‖) ^ 2 / (4 * v * D * t)) := by
    dsimp [U0, pref, K2_lb, g1, h]; rw [integral_Ioo_levy_conv ha hb ht_pos, mul_right_comm]
    exact asymptoticPrefactor_mul_exp_eq (μa := μa) (β := β) (c := c) hv hD ht_pos hxd hxs hxc
  have hbh_ge : β * ε₀ * lam ≤ β * h :=
    (mul_assoc β ε₀ lam).symm ▸ mul_le_mul_of_nonneg_left hdepth hβ.le
  have hlam_sq : lam ≤ lam ^ 2 := by nlinarith only [hlam_pos, hlam1]
  have hrob_err : (1 + (β * h)⁻¹) ^ 2 - 1 ≤ K_rob / lam := by
    have hbh : (β * h)⁻¹ ≤ 1 / (β * ε₀) / lam := by
      rw [inv_eq_one_div, div_div, one_div_le_one_div (by positivity) (by positivity)]
      exact hbh_ge
    have hbh2 : (β * h)⁻¹ ^ 2 ≤ (1 / (β ^ 2 * ε₀ ^ 2)) / lam := by
      have h1 : (β * h)⁻¹ ^ 2 ≤ (1 / (β * ε₀ * lam)) ^ 2 := by
        gcongr
        rw [inv_eq_one_div, one_div_le_one_div (by positivity) (by positivity)]
        exact hbh_ge
      have h2 : (1 / (β * ε₀ * lam)) ^ 2 = 1 / (β ^ 2 * ε₀ ^ 2) / lam ^ 2 := by ring
      have h3 : 1 / (β ^ 2 * ε₀ ^ 2) / lam ^ 2 ≤ 1 / (β ^ 2 * ε₀ ^ 2) / lam :=
        div_le_div_of_nonneg_left (by positivity) hlam_pos hlam_sq
      exact h1.trans (h2.symm ▸ h3)
    calc (1 + (β * h)⁻¹) ^ 2 - 1 = 2 * (β * h)⁻¹ + (β * h)⁻¹ ^ 2 := by ring
      _ ≤ 2 * (1 / (β * ε₀) / lam) + (1 / (β ^ 2 * ε₀ ^ 2)) / lam :=
          add_le_add (mul_le_mul_of_nonneg_left hbh zero_le_two) hbh2
      _ = K_rob / lam := by dsimp [K_rob]; ring
  have hvar_err : (β * v * D / h) ^ 2 *
      (2 * t ^ 3 / (Real.sqrt a + Real.sqrt b) ^ 2 +
        2 * ((Real.sqrt a - Real.sqrt b) / (Real.sqrt a + Real.sqrt b)) ^ 2 * t ^ 2) ≤
      K_var / lam := by
    have hbh : (β * v * D / h) ^ 2 ≤ (β * v * D / ε₀) ^ 2 / lam ^ 2 := by
      rw [div_pow, div_pow, div_div, show (ε₀ ^ 2 * lam ^ 2) = (ε₀ * lam) ^ 2 by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hdepth 2)
    have hsum2 : 2 * t ^ 3 / (Real.sqrt a + Real.sqrt b) ^ 2 ≤
        2 * C_hi ^ 3 * (v * D) / ε₀ ^ 2 * lam := by
      have hden_ge : ε₀ ^ 2 * lam ^ 2 / (v * D) ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
        calc ε₀ ^ 2 * lam ^ 2 / (v * D) = (ε₀ * lam / Real.sqrt (v * D)) ^ 2 := by
              rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
          _ ≤ (Real.sqrt a + Real.sqrt b) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hab_sum_ge 2
      calc 2 * t ^ 3 / (Real.sqrt a + Real.sqrt b) ^ 2 ≤
            2 * (C_hi * lam) ^ 3 / (ε₀ ^ 2 * lam ^ 2 / (v * D)) :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) hden_ge
        _ = 2 * C_hi ^ 3 * (v * D) / ε₀ ^ 2 * lam := by
            field_simp [hlam_pos.ne', hv.ne', hD.ne']
    have hrat2 : 2 * ((Real.sqrt a - Real.sqrt b) / (Real.sqrt a + Real.sqrt b)) ^ 2 * t ^ 2 ≤
        2 * C_hi ^ 2 * (C * C_hi / (4 * ε₀ ^ 2)) ^ 2 := by
      have hsq : ((Real.sqrt a - Real.sqrt b) / (Real.sqrt a + Real.sqrt b)) ^ 2 ≤
          (C * C_hi / (4 * ε₀ ^ 2 * lam)) ^ 2 := by
        rw [← sq_abs ((Real.sqrt a - Real.sqrt b) / (Real.sqrt a + Real.sqrt b))]
        exact pow_le_pow_left₀ (abs_nonneg _) hratio_bd 2
      calc 2 * ((Real.sqrt a - Real.sqrt b) / (Real.sqrt a + Real.sqrt b)) ^ 2 * t ^ 2 ≤
            2 * (C * C_hi / (4 * ε₀ ^ 2 * lam)) ^ 2 * (C_hi * lam) ^ 2 := by
            gcongr
        _ = 2 * C_hi ^ 2 * (C * C_hi / (4 * ε₀ ^ 2)) ^ 2 := by
            field_simp [hlam_pos.ne']
    calc (β * v * D / h) ^ 2 * (2 * t ^ 3 / (Real.sqrt a + Real.sqrt b) ^ 2 +
          2 * ((Real.sqrt a - Real.sqrt b) / (Real.sqrt a + Real.sqrt b)) ^ 2 * t ^ 2) ≤
          ((β * v * D / ε₀) ^ 2 / lam ^ 2) * (2 * C_hi ^ 3 * (v * D) / ε₀ ^ 2 * lam +
            2 * C_hi ^ 2 * (C * C_hi / (4 * ε₀ ^ 2)) ^ 2 * lam) := by
          refine mul_le_mul hbh (add_le_add hsum2 ?_) (by positivity) (by positivity)
          exact hrat2.trans (le_mul_of_one_le_right (by positivity) hlam1)
      _ = K_var / lam := by dsimp [K_var]; field_simp [hlam_pos.ne']
  have hconv_mom := integral_Ioo_levy_conv_sq_le ha hb ht_pos
  rw [show (∫ s in Set.Ioo 0 t, (t - 2 * s) ^ 2 * ((t - s) * s) ^ (-(3 / 2 : ℝ)) *
      Real.exp (-a / (t - s) - b / s)) = ∫ s in Set.Ioo 0 t, (t - 2 * s) ^ 2 * g1 s from
      setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by dsimp [g1]; ring] at hconv_mom
  have hum_hi_U0 : zeroLifetimeResponse v D μa β c xd xs xc t ≤ U0 * (1 + K_rem / lam) := by
    have hvar_int : (β * v * D / h) ^ 2 * ∫ s in Set.Ioo 0 t, (t - 2 * s) ^ 2 * g1 s ≤
        (K_var / lam) * ∫ s in Set.Ioo 0 t, g1 s := by
      calc (β * v * D / h) ^ 2 * ∫ s in Set.Ioo 0 t, (t - 2 * s) ^ 2 * g1 s ≤
            (β * v * D / h) ^ 2 * ((2 * t ^ 3 / (Real.sqrt a + Real.sqrt b) ^ 2 +
              2 * ((Real.sqrt a - Real.sqrt b) / (Real.sqrt a + Real.sqrt b)) ^ 2 * t ^ 2) *
                ∫ s in Set.Ioo 0 t, g1 s) := mul_le_mul_of_nonneg_left hconv_mom (by positivity)
        _ ≤ (K_var / lam) * ∫ s in Set.Ioo 0 t, g1 s := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hvar_err hI1_pos.le
    have hprod_le : (1 + (β * h)⁻¹) ^ 2 * (1 + K_var / lam) ≤ 1 + K_rem / lam := by
      have hk1 : (1 + (β * h)⁻¹) ^ 2 ≤ 1 + K_rob / lam := by linarith only [hrob_err]
      have hk2 : (1 + K_rob / lam) * (1 + K_var / lam) =
          1 + (K_rob + K_var) / lam + (K_rob * K_var) / lam ^ 2 := by ring
      have h2 : (K_rob * K_var) / lam ^ 2 ≤ (K_rob * K_var) / lam :=
        div_le_div_of_nonneg_left (by positivity) hlam_pos hlam_sq
      calc (1 + (β * h)⁻¹) ^ 2 * (1 + K_var / lam) ≤ (1 + K_rob / lam) * (1 + K_var / lam) :=
            mul_le_mul_of_nonneg_right hk1 (by positivity)
        _ ≤ 1 + (K_rob + K_var * (1 + K_rob)) / lam := by
            rw [hk2]; linarith only [h2, show (K_rob + K_var * (1 + K_rob)) / lam =
              (K_rob + K_var) / lam + (K_rob * K_var) / lam by ring]
        _ = 1 + K_rem / lam := rfl
    have hsum_le : (∫ s in Set.Ioo 0 t, g1 s) +
        (β * v * D / h) ^ 2 * ∫ s in Set.Ioo 0 t, (t - 2 * s) ^ 2 * g1 s ≤
        (1 + K_var / lam) * ∫ s in Set.Ioo 0 t, g1 s := by
      linarith only [hvar_int]
    calc zeroLifetimeResponse v D μa β c xd xs xc t ≤
          pref * K2_lb * (1 + (β * h)⁻¹) ^ 2 *
            ((1 + K_var / lam) * ∫ s in Set.Ioo 0 t, g1 s) :=
          hum_hi.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      _ = U0 * ((1 + (β * h)⁻¹) ^ 2 * (1 + K_var / lam)) := by dsimp [U0]; ring
      _ ≤ U0 * (1 + K_rem / lam) := mul_le_mul_of_nonneg_left hprod_le hU0_pos.le
  set arg := (‖xd - xc‖ - ‖xs - xc‖) ^ 2 / (4 * v * D * t)
  have harg_nn : 0 ≤ arg := by positivity
  have harg_bd : arg ≤ C ^ 2 * C_hi / (16 * v * D * ε₀ ^ 2 * lam) := by
    have hsq : (‖xd - xc‖ - ‖xs - xc‖) ^ 2 ≤ (C * t / (2 * ε₀ * lam)) ^ 2 := by
      rw [← sq_abs (‖xd - xc‖ - ‖xs - xc‖)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsq_diff 2
    calc (‖xd - xc‖ - ‖xs - xc‖) ^ 2 / (4 * v * D * t) ≤
          (C * t / (2 * ε₀ * lam)) ^ 2 / (4 * v * D * t) :=
          div_le_div_of_nonneg_right hsq (by positivity)
      _ = C ^ 2 * t / (16 * v * D * ε₀ ^ 2 * lam ^ 2) := by
          field_simp [ht_pos.ne', hv.ne', hD.ne', hlam_pos.ne']; ring
      _ ≤ C ^ 2 * (C_hi * lam) / (16 * v * D * ε₀ ^ 2 * lam ^ 2) := by gcongr
      _ = C ^ 2 * C_hi / (16 * v * D * ε₀ ^ 2 * lam) := by
          field_simp [hlam_pos.ne']
  have harg_le_B0 : arg ≤ C ^ 2 * C_hi / (16 * v * D * ε₀ ^ 2) := by
    refine harg_bd.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    exact (le_mul_of_one_le_right (by positivity) hlam1).trans_eq (by ring)
  have hexp_bound : Real.exp arg - 1 ≤ K_exp / lam := by
    have hexp_le : Real.exp arg - 1 ≤ 2 * eB * arg := by
      have hmvt : Real.exp arg - 1 ≤ arg * Real.exp arg := by
        have h1 : 1 - arg ≤ Real.exp (-arg) := by linarith [Real.add_one_le_exp (-arg)]
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos arg).le
        rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos arg).ne'] at h2
        linarith
      have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg_le_B0) harg_nn
      have hpos : 0 ≤ arg * Real.exp (C ^ 2 * C_hi / (16 * v * D * ε₀ ^ 2)) := by positivity
      exact hmvt.trans ((hm.trans (le_mul_of_one_le_left hpos one_le_two)).trans_eq (by ring))
    calc Real.exp arg - 1 ≤ 2 * eB * arg := hexp_le
      _ ≤ 2 * eB * (C ^ 2 * C_hi / (16 * v * D * ε₀ ^ 2 * lam)) :=
          mul_le_mul_of_nonneg_left harg_bd (by positivity)
      _ = K_exp / lam := by dsimp [K_exp]; ring
  set Ua := asymptoticResponse v D μa β c xd xs xc t
  have hUa_pos : 0 < Ua := asymptoticResponse_pos hv hD hβ.le hc ht_pos hxd hxs hxc
  have hUa_le_U0 : Ua ≤ U0 := by
    rw [hU0_eq]; exact le_mul_of_one_le_right hUa_pos.le (Real.one_le_exp harg_nn)
  have hU0_sub_Ua : U0 - Ua ≤ Ua * (K_exp / lam) := by
    rw [hU0_eq, show Ua * Real.exp arg - Ua = Ua * (Real.exp arg - 1) by ring]
    exact mul_le_mul_of_nonneg_left hexp_bound hUa_pos.le
  have hum_ge_Ua : Ua ≤ zeroLifetimeResponse v D μa β c xd xs xc t := hUa_le_U0.trans hum_lo
  have hum_le_Ua : zeroLifetimeResponse v D μa β c xd xs xc t ≤ Ua * (1 + C₁ / lam) := by
    have hU0_le : U0 ≤ Ua * (1 + K_exp / lam) := by linarith only [hU0_sub_Ua]
    calc zeroLifetimeResponse v D μa β c xd xs xc t ≤ U0 * (1 + K_rem / lam) := hum_hi_U0
      _ ≤ Ua * (1 + K_exp / lam) * (1 + K_rem / lam) :=
          mul_le_mul_of_nonneg_right hU0_le (by positivity)
      _ = Ua * ((1 + K_exp / lam) * (1 + K_rem / lam)) := by ring
      _ ≤ Ua * (1 + C₁ / lam) := by
          refine mul_le_mul_of_nonneg_left ?_ hUa_pos.le
          have h2 : (K_exp * K_rem) / lam ^ 2 ≤ (K_exp * K_rem) / lam :=
            div_le_div_of_nonneg_left (by positivity) hlam_pos hlam_sq
          rw [show (1 + K_exp / lam) * (1 + K_rem / lam) =
            1 + (K_exp + K_rem) / lam + (K_exp * K_rem) / lam ^ 2 by ring]
          dsimp [C₁]
          linarith only [h2, show ((1 + K_rem) * K_exp + K_rem) / lam =
            (K_exp + K_rem) / lam + (K_exp * K_rem) / lam by ring]
  rw [abs_of_nonneg (sub_nonneg.mpr hum_ge_Ua)]
  linarith only [hum_le_Ua, show Ua * (1 + C₁ / lam) - Ua = C₁ * Ua / lam by ring]

/-- Bounded-horizontal corollary of Lemma 2.1: whenever the target has bounded horizontal offset
from the source/detector pair (`‖x_d - x_c‖_h, ‖x_s - x_c‖_h ≤ R`) and `t ≥ C_lo λ`, `t ≤ C_hi λ`,
the depth condition `x_{c3} ≥ ε₀ λ` holds automatically for large `λ`, yielding
`u_m(t) = u_m^a(t) + O(u_m^a(t) λ⁻¹)`. -/
theorem zeroLifetimeResponse_asymp_of_horiz_bound {v D μa β c C C_lo C_hi R : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hβ : 0 < β) (hc : 0 < c) (hC : 0 ≤ C) (hC_lo : 0 < C_lo)
    (hC_hi : 0 < C_hi) (_hR : 0 ≤ R) :
    ∃ (C₁ : ℝ) (Λ₀ : ℝ), 0 < C₁ ∧ 0 < Λ₀ ∧
      ∀ (xd xs xc : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
        xd ∈ boundaryPlane → xs ∈ boundaryPlane → xc ∈ upperHalfSpace →
        (xd 0 - xc 0) ^ 2 + (xd 1 - xc 1) ^ 2 + (xs 0 - xc 0) ^ 2 + (xs 1 - xc 1) ^ 2 ≤ R ^ 2 →
        C_lo * distParam v D xd xs xc ≤ t → t ≤ C_hi * distParam v D xd xs xc →
        |‖xd - xc‖ ^ 2 - ‖xs - xc‖ ^ 2| ≤ C * t →
        Λ₀ ≤ distParam v D xd xs xc →
        |zeroLifetimeResponse v D μa β c xd xs xc t -
            asymptoticResponse v D μa β c xd xs xc t| ≤
          C₁ * asymptoticResponse v D μa β c xd xs xc t / distParam v D xd xs xc := by
  let ε₀ : ℝ := Real.sqrt (v * D) / 2
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨C₁, Λ₁, hC₁, hΛ₁, hmain⟩ := zeroLifetimeResponse_asymp hv hD hβ hc hC hC_lo hC_hi
    (t_min := C_lo) hC_lo hε₀
  let Λ₀ : ℝ := max 1 (max Λ₁ (Real.sqrt (R ^ 2 / (3 * v * D / 2)) + 1))
  refine ⟨C₁, Λ₀, hC₁, by positivity, ?_⟩
  intro xd xs xc t hxd hxs hxc hhoriz ht_lo ht_hi hdiff hΛ
  set lam := distParam v D xd xs xc
  have hlam1 : 1 ≤ lam := le_trans (le_max_left _ _) hΛ
  have hlam_R : R ^ 2 / 2 ≤ 3 / 4 * (v * D) * lam ^ 2 := by
    have h1 : Real.sqrt (R ^ 2 / (3 * v * D / 2)) ≤ lam := by
      have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hΛ; linarith
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (R ^ 2 / (3 * v * D / 2))]) h1
    rw [Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)] at hsq; linarith
  have hdepth_sq : (ε₀ * lam) ^ 2 ≤ (xc 2) ^ 2 := by
    have heq := mul_distParam_sq_sub_xc_two_sq hv hD hxd hxs xc
    rw [mul_pow, show ε₀ ^ 2 = (v * D) / 4 by
      dsimp [ε₀]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring]
    linarith
  have hdepth : ε₀ * lam ≤ xc 2 := by
    have hxc0 : 0 ≤ xc 2 := ((mem_upperHalfSpace_iff xc).mp hxc).le
    exact (abs_le_of_sq_le_sq' hdepth_sq hxc0).2
  exact hmain xd xs xc t hxd hxs hxc (by nlinarith) ht_lo ht_hi hdiff hdepth
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hΛ)

private lemma robinKernelFactor_gt_three {h s : ℝ} (hh : 0 < h) (hs : 0 < s) :
    1 - (2 * s / (h + 2 * s)) *
      (1 - 2 * s / (h + 2 * s) ^ 2 + 12 * s ^ 2 / (h + 2 * s) ^ 4) <
      robinKernelFactor 1 1 1 h s := by
  set ξ := robinKernelArg 1 1 1 h s
  have hξ_pos : 0 < ξ := robinKernelArg_pos one_pos one_pos one_pos hh hs
  have h3 := TauCeti.Real.neg_one_pow_mul_erfc_sub_erfcAsympSum_pos 3 hξ_pos
  rw [show (-1 : ℝ) ^ 3 = -1 by norm_num, neg_one_mul, neg_sub, sub_pos] at h3
  have hc1 : TauCeti.Real.erfcAsympCoeff 1 = 1 / 2 := by
    rw [TauCeti.Real.erfcAsympCoeff_succ, TauCeti.Real.erfcAsympCoeff_zero]; norm_num
  have hc2 : TauCeti.Real.erfcAsympCoeff 2 = 3 / 4 := by
    rw [TauCeti.Real.erfcAsympCoeff_succ, hc1]; norm_num
  have hsum3 : TauCeti.Real.erfcAsympSum 3 ξ = Real.exp (-ξ ^ 2) / (Real.sqrt Real.pi * ξ) *
      (1 - 1 / (2 * ξ ^ 2) + 3 / (4 * ξ ^ 4)) := by
    rw [TauCeti.Real.erfcAsympSum_succ, TauCeti.Real.erfcAsympSum_succ,
      TauCeti.Real.erfcAsympSum_succ, TauCeti.Real.erfcAsympSum_zero, zero_add]
    simp only [pow_zero, pow_one, TauCeti.Real.erfcAsympCoeff_zero, mul_zero, mul_one, hc1, hc2]
    ring
  rw [hsum3] at h3
  have hpref : 0 < 1 * Real.sqrt (Real.pi * 1 * 1 * s) * Real.exp (ξ ^ 2) := by positivity
  have hmul := mul_lt_mul_of_pos_left h3 hpref
  have hξ_sq : ξ ^ 2 = (h + 2 * s) ^ 2 / (4 * s) := by
    dsimp [ξ]; rw [robinKernelArg_def, div_pow, Real.sq_sqrt (by positivity)]; ring
  have hden : h + 2 * s ≠ 0 := by positivity
  have hterm : 1 * Real.sqrt (Real.pi * 1 * 1 * s) * Real.exp (ξ ^ 2) *
        (Real.exp (-ξ ^ 2) / (Real.sqrt Real.pi * ξ) *
          (1 - 1 / (2 * ξ ^ 2) + 3 / (4 * ξ ^ 4))) =
      2 * s / (h + 2 * s) *
        (1 - 2 * s / (h + 2 * s) ^ 2 + 12 * s ^ 2 / (h + 2 * s) ^ 4) := by
    have hpre := robinKernelPrefactor_mul_erfcTerm_local one_pos one_pos one_pos hh hs
    rw [← mul_assoc]; dsimp [ξ] at hpre ⊢
    calc 1 * Real.sqrt (Real.pi * 1 * 1 * s) * Real.exp (robinKernelArg 1 1 1 h s ^ 2) *
          (Real.exp (-(robinKernelArg 1 1 1 h s ^ 2)) /
            (Real.sqrt Real.pi * robinKernelArg 1 1 1 h s)) *
          (1 - 1 / (2 * robinKernelArg 1 1 1 h s ^ 2) + 3 / (4 * robinKernelArg 1 1 1 h s ^ 4))
        = (2 * 1 * 1 * 1 * s / (h + 2 * 1 * 1 * 1 * s)) *
          (1 - 1 / (2 * ξ ^ 2) + 3 / (4 * ξ ^ 4)) := by rw [hpre]
      _ = 2 * s / (h + 2 * s) *
          (1 - 2 * s / (h + 2 * s) ^ 2 + 12 * s ^ 2 / (h + 2 * s) ^ 4) := by
          rw [hξ_sq, show ξ ^ 4 = (ξ ^ 2) ^ 2 by ring, hξ_sq]; field_simp [hden, hs.ne']; ring
  rw [hterm] at hmul; rw [robinKernelFactor_def]; linarith

private lemma symmetric_response_lower_bound {xd xs xc : EuclideanSpace ℝ (Fin 3)} {t c_lo eps : ℝ}
    (hxd : xd ∈ boundaryPlane) (hxs : xs ∈ boundaryPlane) (hxc : xc ∈ upperHalfSpace)
    (ht : 0 < t) (hsym : ‖xd - xc‖ = ‖xs - xc‖) (_hclo : 0 < c_lo) (_heps : 0 < eps)
    {A B : ℝ} (hA0 : 0 < A) (_hAB : A < B) (hBt : B < t)
    (hK_ge : ∀ s ∈ Set.Icc A B,
      c_lo * (xc 2 / (xc 2 + t)) ^ 2 ≤
        robinKernelFactor 1 1 1 (xc 2) (t - s) * robinKernelFactor 1 1 1 (xc 2) s)
    (hmass : eps * (∫ s in Set.Ioo 0 t,
        ((t - s) * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-(‖xd - xc‖ ^ 2 / 4) / (t - s) -
          (‖xs - xc‖ ^ 2 / 4) / s)) ≤
      (c_lo - 1) * ∫ s in Set.Icc A B,
        ((t - s) * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-(‖xd - xc‖ ^ 2 / 4) / (t - s) -
          (‖xs - xc‖ ^ 2 / 4) / s)) :
    (1 + eps) * asymptoticResponse 1 1 1 1 1 xd xs xc t ≤
      zeroLifetimeResponse 1 1 1 1 1 xd xs xc t := by
  let a := ‖xd - xc‖ ^ 2 / 4; let b := ‖xs - xc‖ ^ 2 / 4
  have ha : 0 < a := div_pos (sq_pos_of_pos (norm_pos_iff.mpr
    (sub_ne_zero.mpr (ne_of_boundary_of_upperHalfSpace_local hxd hxc)))) (by norm_num)
  have hb : 0 < b := div_pos (sq_pos_of_pos (norm_pos_iff.mpr
    (sub_ne_zero.mpr (ne_of_boundary_of_upperHalfSpace_local hxs hxc)))) (by norm_num)
  have hxc_pos : 0 < xc 2 := (mem_upperHalfSpace_iff xc).mp hxc
  let g1 : ℝ → ℝ := fun s ↦ ((t - s) * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-a / (t - s) - b / s)
  let K2 : ℝ → ℝ := fun s ↦ robinKernelFactor 1 1 1 (xc 2) (t - s) *
    robinKernelFactor 1 1 1 (xc 2) s
  let K2_lb : ℝ := (xc 2 / (xc 2 + t)) ^ 2
  have hK2_lb_pos : 0 < K2_lb := by positivity
  have hint_g1 : IntegrableOn g1 (Set.Ioo 0 t) := integrableOn_levy_conv_local ha hb ht
  have hu_meas : Measurable (fun s ↦ g1 s * K2 s) := by
    have hK_meas : Measurable (fun τ : ℝ ↦ robinKernelFactor 1 1 1 (xc 2) τ) := by
      simp only [robinKernelFactor_def, robinKernelArg_def]
      let harg : Measurable (fun τ : ℝ ↦
          (xc 2 + 2 * 1 * 1 * 1 * τ) / Real.sqrt (4 * 1 * 1 * τ)) :=
        (measurable_const.add (measurable_id.const_mul _)).div
          (Real.continuous_sqrt.measurable.comp (measurable_id.const_mul _))
      exact measurable_const.sub (((measurable_const.mul (Real.continuous_sqrt.measurable.comp
        (measurable_id.const_mul _))).mul (Real.measurable_exp.comp (harg.pow_const 2))).mul
        (TauCeti.Real.continuous_erfc.measurable.comp harg))
    exact (measurable_levy_conv_local a b t).mul
      ((hK_meas.comp (measurable_const.sub measurable_id)).mul hK_meas)
  have hint_um : IntegrableOn (fun s ↦ g1 s * K2 s) (Set.Ioo 0 t) := by
    refine hint_g1.mono' hu_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hk1 := robinKernelFactor_lt_one one_pos one_pos one_pos (xc 2) (sub_pos.mpr hs.2)
    have hk2 := robinKernelFactor_lt_one one_pos one_pos one_pos (xc 2) hs.1
    have hk2p := robinKernelFactor_pos one_pos one_pos one_pos hxc_pos hs.1
    have hg1 : 0 ≤ g1 s := mul_nonneg (Real.rpow_nonneg
      (mul_nonneg (sub_nonneg.mpr hs.2.le) hs.1.le) _) (Real.exp_pos _).le
    have hK2p : 0 < K2 s := mul_pos (robinKernelFactor_pos one_pos one_pos one_pos hxc_pos
      (sub_pos.mpr hs.2)) hk2p
    rw [Real.norm_of_nonneg (mul_nonneg hg1 hK2p.le)]
    exact mul_le_of_le_one_right hg1 ((mul_le_mul hk1.le hk2.le hk2p.le zero_le_one).trans_eq
      (mul_one 1))
  let W : ℝ → ℝ := fun s ↦ K2_lb * g1 s +
    Set.indicator (Set.Icc A B) (fun s ↦ (c_lo - 1) * K2_lb * g1 s) s
  have hint_W : IntegrableOn W (Set.Ioo 0 t) :=
    (hint_g1.const_mul _).add ((hint_g1.const_mul _).indicator measurableSet_Icc)
  have hpt : ∫ s in Set.Ioo 0 t, W s ≤ ∫ s in Set.Ioo 0 t, g1 s * K2 s := by
    refine setIntegral_mono_on hint_W hint_um measurableSet_Ioo fun s hs ↦ ?_
    have hg1 : 0 ≤ g1 s := mul_nonneg (Real.rpow_nonneg
      (mul_nonneg (sub_nonneg.mpr hs.2.le) hs.1.le) _) (Real.exp_pos _).le
    have hbase := robinKernel_prod_gt one_pos one_pos one_pos hxc_pos hs.1 hs.2
    simp only [one_mul] at hbase
    by_cases hsAB : s ∈ Set.Icc A B
    · have hKs := hK_ge s hsAB
      dsimp [W]; rw [Set.indicator_of_mem hsAB]
      have hW_eq : K2_lb * g1 s + (c_lo - 1) * K2_lb * g1 s = (c_lo * K2_lb) * g1 s := by ring
      rw [hW_eq, mul_comm (g1 s) (K2 s)]
      exact mul_le_mul_of_nonneg_right (by simpa [K2_lb, K2] using hKs) hg1
    · dsimp [W]; rw [Set.indicator_of_notMem hsAB, add_zero, mul_comm (g1 s) (K2 s)]
      exact mul_le_mul_of_nonneg_right (by simpa [K2_lb, K2] using hbase.le) hg1
  have hW_eq : (∫ s in Set.Ioo 0 t, W s) = K2_lb * (∫ s in Set.Ioo 0 t, g1 s) +
      (c_lo - 1) * K2_lb * (∫ s in Set.Icc A B, g1 s) := by
    have hsub : Set.Icc A B ⊆ Set.Ioo 0 t := fun s hs ↦ ⟨hA0.trans_le hs.1, hs.2.trans_lt hBt⟩
    dsimp [W]
    rw [integral_add (hint_g1.const_mul _) ((hint_g1.const_mul _).indicator measurableSet_Icc),
      integral_const_mul, setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_self_of_subset_right hsub, integral_const_mul]
  have hI_lo : (1 + eps) * K2_lb * (∫ s in Set.Ioo 0 t, g1 s) ≤
      ∫ s in Set.Ioo 0 t, g1 s * K2 s := by
    have hmass' : eps * (∫ s in Set.Ioo 0 t, g1 s) ≤ (c_lo - 1) * (∫ s in Set.Icc A B, g1 s) := by
      simpa [g1, a, b] using hmass
    calc (1 + eps) * K2_lb * (∫ s in Set.Ioo 0 t, g1 s)
        = K2_lb * (∫ s in Set.Ioo 0 t, g1 s) + K2_lb * (eps * (∫ s in Set.Ioo 0 t, g1 s)) := by ring
      _ ≤ K2_lb * (∫ s in Set.Ioo 0 t, g1 s) +
            K2_lb * ((c_lo - 1) * (∫ s in Set.Icc A B, g1 s)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hmass' hK2_lb_pos.le)
      _ = ∫ s in Set.Ioo 0 t, W s := by rw [hW_eq]; ring
      _ ≤ ∫ s in Set.Ioo 0 t, g1 s * K2 s := hpt
  let pref := 1 * Real.exp (-(1 * 1 * t)) / (16 * Real.pi ^ 3 * 1 ^ 2 * 1)
  have hpref_pos : 0 < pref := by positivity
  have hUa_eq : asymptoticResponse 1 1 1 1 1 xd xs xc t =
      pref * K2_lb * ∫ s in Set.Ioo 0 t, g1 s := by
    have hpre := asymptoticPrefactor_mul_exp_eq (v := 1) (D := 1) (μa := 1) (β := 1) (c := 1)
      one_pos one_pos ht hxd hxs hxc
    dsimp only at hpre
    rw [hsym, sub_self, zero_pow two_ne_zero, zero_div, Real.exp_zero] at hpre
    simp only [mul_one] at hpre
    rw [← hpre]
    dsimp [g1]
    rw [integral_Ioo_levy_conv ha hb ht]
    dsimp [pref, K2_lb, a, b]; rw [hsym]; simp only [one_mul, mul_one]; ring
  have hum_eq : zeroLifetimeResponse 1 1 1 1 1 xd xs xc t =
      pref * ∫ s in Set.Ioo 0 t, g1 s * K2 s := by
    rw [zeroLifetimeResponse_def]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hpow : -‖xd - xc‖ ^ 2 / (4 * 1 * 1 * (t - s)) + -‖xs - xc‖ ^ 2 / (4 * 1 * 1 * s) =
        -a / (t - s) - b / s := by
      dsimp [a, b]; field_simp [(sub_pos.mpr hs.2).ne', hs.1.ne']; ring
    dsimp [g1, K2]
    rw [mul_assoc (((t - s) * s) ^ (-(3 / 2 : ℝ))), ← Real.exp_add, hpow, mul_assoc]
  rw [hUa_eq, hum_eq]; nlinarith [mul_le_mul_of_nonneg_left hI_lo hpref_pos.le]

/-- Counterexample 1 to the unguarded statement of Lemma 2.1 (`\eqref{1st_asym_um}`):
keeping depth `x_{c3} = 1` and `t = 10` fixed while taking `x_d = x_s = (L, 0, 0)` sends `λ → ∞`
with `\eqref{uma_constr}` satisfied identically (`0 ≤ C * t`), yet `u_m(10) ≥ (3 / 2) u_m^a(10)`,
so `|u_m - u_m^a| / (u_m^a / λ) → ∞`. -/
theorem zeroLifetimeResponse_asymp_counterexample_fixed_depth :
    ∀ C₁ Λ₀ : ℝ, ∃ (xd xs xc : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      xd ∈ boundaryPlane ∧ xs ∈ boundaryPlane ∧ xc ∈ upperHalfSpace ∧
      0 < t ∧ |‖xd - xc‖ ^ 2 - ‖xs - xc‖ ^ 2| ≤ 1 * t ∧
      Λ₀ ≤ distParam 1 1 xd xs xc ∧
      C₁ * asymptoticResponse 1 1 1 1 1 xd xs xc t / distParam 1 1 xd xs xc <
        |zeroLifetimeResponse 1 1 1 1 1 xd xs xc t -
          asymptoticResponse 1 1 1 1 1 xd xs xc t| := by
  intro C₁ Λ₀
  let L : ℝ := max (max Λ₀ (3 * C₁)) 200 + 200
  let xd : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![L, 0, 0]
  let xs : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![L, 0, 0]
  let xc : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hxd : xd ∈ boundaryPlane := by rw [mem_boundaryPlane_iff]; rfl
  have hxs : xs ∈ boundaryPlane := by rw [mem_boundaryPlane_iff]; rfl
  have hxc : xc ∈ upperHalfSpace := by rw [mem_upperHalfSpace_iff]; exact zero_lt_one
  have hL : 400 ≤ L := by dsimp [L]; linarith [le_max_right (max Λ₀ (3 * C₁)) 200]
  have hlam : L < distParam 1 1 xd xs xc := by
    have hsq : L ^ 2 < (distParam 1 1 xd xs xc) ^ 2 := by
      rw [distParam_sq one_pos one_pos, norm_sub_sq_eq_sum_local]
      have h0 : xd 0 - xc 0 = L := sub_zero L
      have h1 : xd 1 - xc 1 = 0 := sub_zero 0
      have h2 : xd 2 - xc 2 = -1 := zero_sub 1
      rw [h0, h1, h2]; nlinarith
    nlinarith [distParam_nonneg 1 1 xd xs xc]
  refine ⟨xd, xs, xc, (10 : ℝ), hxd, hxs, hxc, by norm_num, ?_, ?_, ?_⟩
  · simp only [xd, xs, sub_self, abs_zero]; norm_num
  · have : Λ₀ ≤ L := by
      dsimp [L]; linarith [le_trans (le_max_left Λ₀ (3 * C₁)) (le_max_left (max Λ₀ (3 * C₁)) 200)]
    linarith
  set lam := distParam 1 1 xd xs xc
  have hlam_pos : 0 < lam := by linarith
  have hC1_le : C₁ / lam < 1 / 2 := by
    have h3C : 3 * C₁ ≤ L := by
      dsimp [L]; linarith [le_trans (le_max_right Λ₀ (3 * C₁)) (le_max_left (max Λ₀ (3 * C₁)) 200)]
    rw [div_lt_iff₀ hlam_pos]; linarith
  have hK_ge : ∀ s ∈ Set.Icc (9 / 2 : ℝ) (11 / 2),
      (121 / 80 : ℝ) * (xc 2 / (xc 2 + 10)) ^ 2 ≤
        robinKernelFactor 1 1 1 (xc 2) (10 - s) * robinKernelFactor 1 1 1 (xc 2) s := by
    intro s hs
    have hxc2 : xc 2 = 1 := by simp [xc]
    rw [hxc2]
    have hks : ∀ u ∈ Set.Icc (9 / 2 : ℝ) (11 / 2),
        (11 / 96 : ℝ) ≤ robinKernelFactor 1 1 1 1 u := by
      intro u hu
      have hk := robinKernelFactor_gt_three (h := 1) (s := u) one_pos (by linarith [hu.1])
      have hden_lo : (10 : ℝ) ≤ 1 + 2 * u := by linarith [hu.1]
      have hden_hi : 1 + 2 * u ≤ 12 := by linarith [hu.2]
      have hu2 : 81 / 4 ≤ u ^ 2 := by nlinarith [hu.1]
      have hsub1 : (1 / 12 : ℝ) ≤ 1 / (1 + 2 * u) :=
        one_div_le_one_div_of_le (by positivity) hden_hi
      have hsub2 : 1 - 6 * u / (1 + 2 * u) ^ 2 ≥ 2 / 3 := by
        have : 6 * u / (1 + 2 * u) ^ 2 ≤ 33 / 100 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith [hu.1, hu.2]
        linarith
      have hsub3 : 4 * u ^ 2 / (1 + 2 * u) ^ 3 ≥ 3 / 64 := by
        rw [ge_iff_le, le_div_iff₀ (by positivity)]
        have : (1 + 2 * u) ^ 3 ≤ 1728 :=
          (pow_le_pow_left₀ (by positivity) hden_hi 3).trans_eq (by norm_num)
        nlinarith
      have halg : 1 - 2 * u / (1 + 2 * u) *
          (1 - 2 * u / (1 + 2 * u) ^ 2 + 12 * u ^ 2 / (1 + 2 * u) ^ 4) =
          1 / (1 + 2 * u) + (4 * u ^ 2 / (1 + 2 * u) ^ 3) * (1 - 6 * u / (1 + 2 * u) ^ 2) := by
        have hne : 1 + 2 * u ≠ 0 := by positivity
        field_simp [hne]; ring
      have hprod : (3 / 64 : ℝ) * (2 / 3) ≤
          (4 * u ^ 2 / (1 + 2 * u) ^ 3) * (1 - 6 * u / (1 + 2 * u) ^ 2) :=
        mul_le_mul hsub3 hsub2 (by norm_num) (by positivity)
      linarith
    have h1 := hks (10 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h2 := hks s hs
    have h1nn : 0 ≤ robinKernelFactor 1 1 1 1 (10 - s) := by linarith
    have hmul := mul_le_mul h1 h2 (by norm_num) h1nn
    have hnum : (121 / 80 : ℝ) * (1 / (1 + 10)) ^ 2 ≤ (11 / 96 : ℝ) * (11 / 96) := by norm_num
    exact hnum.trans hmul
  let a := ‖xd - xc‖ ^ 2 / 4
  have ha_ge : 40000 ≤ a := by
    dsimp [a]; rw [norm_sub_sq_eq_sum_local]
    simp only [xd, xc, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, sub_zero]; nlinarith
  have ha_pos : 0 < a := by linarith
  let g : ℝ → ℝ :=
    fun s ↦ ((10 - s) * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-a / (10 - s) - a / s)
  have hmass : (1 / 2 : ℝ) * (∫ s in Set.Ioo (0 : ℝ) 10, g s) ≤
      (121 / 80 - 1 : ℝ) * ∫ s in Set.Icc (9 / 2 : ℝ) (11 / 2), g s := by
    have hint_g : IntegrableOn g (Set.Ioo 0 10) :=
      integrableOn_levy_conv_local ha_pos ha_pos (by norm_num)
    have hint_c : IntegrableOn g (Set.Icc (9 / 2) (11 / 2)) :=
      hint_g.mono_set (fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hint_diff : IntegrableOn g (Set.Ioo 0 10 \ Set.Icc (9 / 2) (11 / 2)) :=
      hint_g.mono_set Set.sdiff_subset
    have hsplit : ∫ s in Set.Ioo (0 : ℝ) 10, g s =
        (∫ s in Set.Icc (9 / 2 : ℝ) (11 / 2), g s) +
          ∫ s in (Set.Ioo 0 10 \ Set.Icc (9 / 2) (11 / 2)), g s := by
      have hsub : Set.Icc (9 / 2 : ℝ) (11 / 2) ⊆ Set.Ioo 0 10 :=
        fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [← setIntegral_union (disjoint_sdiff_self_right) (measurableSet_Ioo.diff measurableSet_Icc)
        hint_c hint_diff, Set.union_sdiff_cancel hsub]
    have hcen : (1 / 1000 : ℝ) * Real.exp (-1000 * a / 2499) ≤
        ∫ s in Set.Icc (9 / 2 : ℝ) (11 / 2), g s := by
      have hconst : ∀ s ∈ Set.Icc (49 / 10 : ℝ) (51 / 10),
          (1 / 125 : ℝ) * Real.exp (-1000 * a / 2499) ≤ g s := by
        intro s hs
        have hprod_ge : (2499 / 100 : ℝ) ≤ (10 - s) * s := by nlinarith [hs.1, hs.2]
        have hprod_pos : 0 < (10 - s) * s := by linarith
        have hprod_le : (10 - s) * s ≤ 25 := by nlinarith [sq_nonneg (s - 5)]
        have hpow_ge : (1 / 125 : ℝ) ≤ ((10 - s) * s) ^ (-(3 / 2 : ℝ)) := by
          have h25 : (1 / 125 : ℝ) = (25 : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [Real.rpow_neg (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num,
              ← Real.rpow_natCast 5 2, ← Real.rpow_mul (by norm_num)]; norm_num
          rw [h25, Real.rpow_neg hprod_pos.le, Real.rpow_neg (by norm_num)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hprod_pos.le hprod_le (by norm_num))
        have hexp_ge : Real.exp (-1000 * a / 2499) ≤ Real.exp (-a / (10 - s) - a / s) := by
          apply Real.exp_le_exp.mpr
          have h1 : 0 < 10 - s := by linarith [hs.2]
          have h2 : 0 < s := by linarith [hs.1]
          rw [show -a / (10 - s) - a / s = -10 * a / ((10 - s) * s) by
            field_simp [h1.ne', h2.ne']; ring, div_le_div_iff₀ (by norm_num) (mul_pos h1 h2)]
          nlinarith
        exact mul_le_mul hpow_ge hexp_ge (by positivity) (by positivity)
      have hioc : Set.Ioc (49 / 10 : ℝ) (51 / 10) ⊆ Set.Icc (9 / 2) (11 / 2) :=
        fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hge1 := MeasureTheory.setIntegral_ge_of_const_le_real measurableSet_Ioc
        measure_Ioc_lt_top.ne (fun s hs ↦ hconst s ⟨hs.1.le, hs.2⟩) (hint_c.mono_set hioc)
      rw [Real.volume_real_Ioc_of_le (by norm_num)] at hge1
      have hge2 := MeasureTheory.setIntegral_mono_set hint_c (ae_restrict_of_forall_mem
        measurableSet_Icc fun s hs ↦ mul_nonneg (Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _)
          (Real.exp_pos _).le) hioc.eventuallySubset
      have hnum : (1 / 1000 : ℝ) ≤ (1 / 125) * (51 / 10 - 49 / 10) := by norm_num
      have hleft : (1 / 1000 : ℝ) * Real.exp (-1000 * a / 2499) ≤
          (1 / 125) * Real.exp (-1000 * a / 2499) * (51 / 10 - 49 / 10) := by
        nlinarith [Real.exp_pos (-1000 * a / 2499)]
      exact hleft.trans (hge1.trans hge2)
    have hout : ∫ s in (Set.Ioo 0 10 \ Set.Icc (9 / 2) (11 / 2)), g s ≤
        (1 / 1000 : ℝ) * ∫ s in Set.Icc (9 / 2 : ℝ) (11 / 2), g s := by
      have hout_bound : ∀ s ∈ Set.Ioo (0 : ℝ) 10 \ Set.Icc (9 / 2) (11 / 2),
          g s ≤ Real.exp (-40 * a / 99 + 1) * (((10 - s) * s) ^ (-(3 / 2 : ℝ)) *
            Real.exp (-1 / (10 - s) - 1 / s)) := by
        intro s ⟨hs_ioo, hs_not⟩
        have h1 : 0 < 10 - s := by linarith [hs_ioo.2]
        have h2 : 0 < s := hs_ioo.1
        have houtside : (10 - s) * s ≤ 99 / 4 := by
          rw [Set.mem_Icc, not_and_or] at hs_not
          rcases hs_not with hlt | hgt
          · have : s ≤ 9 / 2 := le_of_not_ge hlt; nlinarith
          · have : 11 / 2 ≤ s := le_of_not_ge hgt; nlinarith
        have hexp_split : -a / (10 - s) - a / s =
            -(a - 1) * (10 / ((10 - s) * s)) + (-1 / (10 - s) - 1 / s) := by
          field_simp [h1.ne', h2.ne']; ring
        have ha1 : 0 ≤ a - 1 := by linarith
        have hterm1 : -(a - 1) * (10 / ((10 - s) * s)) ≤ -(a - 1) * (40 / 99) := by
          have : 40 / 99 ≤ 10 / ((10 - s) * s) := by
            rw [div_le_div_iff₀ (by norm_num) (mul_pos h1 h2)]; linarith
          nlinarith
        have hterm2 : -(a - 1) * (40 / 99) ≤ -40 * a / 99 + 1 := by linarith
        dsimp [g]
        calc ((10 - s) * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-a / (10 - s) - a / s)
            = Real.exp (-(a - 1) * (10 / ((10 - s) * s))) *
                (((10 - s) * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-1 / (10 - s) - 1 / s)) := by
                rw [hexp_split, Real.exp_add]; ring
          _ ≤ Real.exp (-40 * a / 99 + 1) *
                (((10 - s) * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-1 / (10 - s) - 1 / s)) :=
                mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hterm1.trans hterm2))
                  (mul_nonneg (Real.rpow_nonneg (mul_pos h1 h2).le _) (Real.exp_pos _).le)
      let g0 : ℝ → ℝ :=
        fun s ↦ ((10 - s) * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-1 / (10 - s) - 1 / s)
      have hint_g0 : IntegrableOn g0 (Set.Ioo 0 10) :=
        integrableOn_levy_conv_local one_pos one_pos (by norm_num)
      have hint_g0_diff : IntegrableOn (fun s ↦ Real.exp (-40 * a / 99 + 1) * g0 s)
          (Set.Ioo 0 10 \ Set.Icc (9 / 2) (11 / 2)) :=
        (hint_g0.mono_set Set.sdiff_subset).const_mul _
      have hout1 : ∫ s in (Set.Ioo 0 10 \ Set.Icc (9 / 2) (11 / 2)), g s ≤
          Real.exp (-40 * a / 99 + 1) * ∫ s in Set.Ioo (0 : ℝ) 10, g0 s := by
        have hmono := setIntegral_mono_on hint_diff hint_g0_diff
          (measurableSet_Ioo.diff measurableSet_Icc) hout_bound
        rw [integral_const_mul] at hmono
        have hsub : ∫ s in (Set.Ioo 0 10 \ Set.Icc (9 / 2) (11 / 2)), g0 s ≤
            ∫ s in Set.Ioo (0 : ℝ) 10, g0 s :=
          MeasureTheory.setIntegral_mono_set hint_g0 (ae_restrict_of_forall_mem measurableSet_Ioo
            fun s hs ↦ mul_nonneg (Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _)
              (Real.exp_pos _).le) Set.sdiff_subset.eventuallySubset
        nlinarith [Real.exp_pos (-40 * a / 99 + 1)]
      have hg0_val : ∫ s in Set.Ioo (0 : ℝ) 10, g0 s ≤ 1 := by
        dsimp [g0]; rw [integral_Ioo_levy_conv one_pos one_pos (by norm_num)]
        have hpi : Real.sqrt Real.pi < 2 := by
          rw [Real.sqrt_lt' two_pos]; linarith [Real.pi_lt_four]
        have h10 : (10 : ℝ) ^ (-(3 / 2 : ℝ)) < 1 / 10 := by
          rw [Real.rpow_neg (by norm_num), show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
            Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
          have : (3 : ℝ) < Real.sqrt 10 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
          rw [inv_lt_iff_one_lt_mul₀ (by positivity)]; linarith
        have hexp : Real.exp (-(Real.sqrt 1 + Real.sqrt 1) ^ 2 / 10) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by norm_num)
        simp only [Real.sqrt_one, div_one]
        have hmul1 : Real.sqrt Real.pi * (1 + 1) * (10 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 * 2 * (1 / 10) :=
          mul_le_mul (by linarith [Real.sqrt_pos.mpr Real.pi_pos]) h10.le (by positivity)
            (by norm_num)
        calc Real.sqrt Real.pi * (1 + 1) * (10 : ℝ) ^ (-(3 / 2 : ℝ)) *
              Real.exp (-(1 + 1) ^ 2 / 10)
            ≤ (2 * 2 * (1 / 10)) * 1 := by
              refine mul_le_mul hmul1 (by simpa using hexp) (Real.exp_pos _).le (by norm_num)
          _ ≤ 1 := by norm_num
      have hexp_ratio : Real.exp (-40 * a / 99 + 1) ≤
          (1 / 1000000 : ℝ) * Real.exp (-1000 * a / 2499) := by
        have hdiff_exp : -40 * a / 99 + 1 ≤ -1000 * a / 2499 - 20 := by linarith
        have h20 : Real.exp (-20 : ℝ) ≤ 1 / 1000000 := by
          rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (by positivity)]
          have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h2 : (2 : ℝ) ^ 20 ≤ Real.exp (20 : ℝ) := by
            calc (2 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) h1 20
              _ = Real.exp (20 * 1) := by rw [← Real.exp_nat_mul]; norm_num
              _ = Real.exp 20 := by ring_nf
          nlinarith [show (1000000 : ℝ) ≤ (2 : ℝ) ^ 20 by norm_num]
        calc Real.exp (-40 * a / 99 + 1) ≤ Real.exp (-1000 * a / 2499 - 20) :=
              Real.exp_le_exp.mpr hdiff_exp
          _ = Real.exp (-20) * Real.exp (-1000 * a / 2499) := by
              rw [sub_eq_add_neg, Real.exp_add]; ring
          _ ≤ (1 / 1000000 : ℝ) * Real.exp (-1000 * a / 2499) :=
              mul_le_mul_of_nonneg_right h20 (Real.exp_pos _).le
      nlinarith [mul_le_mul_of_nonneg_left hg0_val (Real.exp_pos (-40 * a / 99 + 1)).le]
    have hcen_nn : 0 ≤ ∫ s in Set.Icc (9 / 2 : ℝ) (11 / 2), g s :=
      setIntegral_nonneg measurableSet_Icc fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _) (Real.exp_pos _).le
    rw [hsplit]
    linarith [mul_le_mul_of_nonneg_left hout (by norm_num : (0 : ℝ) ≤ 1 / 2), hcen_nn]
  have hum_ge := symmetric_response_lower_bound hxd hxs hxc (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hK_ge hmass
  set Ua := asymptoticResponse 1 1 1 1 1 xd xs xc 10
  have hUa_pos : 0 < Ua := asymptoticResponse_pos one_pos one_pos zero_le_one one_pos (by norm_num)
    hxd hxs hxc
  have hC1_lt : C₁ * Ua / lam < (1 / 2 : ℝ) * Ua := by
    rw [mul_comm C₁ Ua, mul_div_assoc, mul_comm (1 / 2 : ℝ) Ua]
    exact mul_lt_mul_of_pos_left hC1_le hUa_pos
  have habs : (1 / 2 : ℝ) * Ua ≤ |zeroLifetimeResponse 1 1 1 1 1 xd xs xc 10 - Ua| :=
    (le_abs_self _).trans' (by linarith)
  linarith

/-- Counterexample 2 to the unguarded statement of Lemma 2.1 (`\eqref{1st_asym_um}`):
taking symmetric targets with `x_c = (0, 0, λ)` (`x_{c3} = λ`) and `t = λ²` satisfies
`\eqref{uma_constr}` identically (`0 ≤ C t`) and `x_{c3} ∼ √(v D) λ`, yet
`u_m(λ²) / u_m^a(λ²) - 1` remains bounded away from `0` as `λ → ∞` because `g₁(s)` has `O(1)`
mass on `s ∈ [t / 10, t / 4]`, where `K(t - s) K(s)` exceeds `(h / (h + t))²` by a uniform
constant factor. -/
theorem zeroLifetimeResponse_asymp_counterexample_quad_time :
    ∀ C₁ Λ₀ : ℝ, ∃ (xd xs xc : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      xd ∈ boundaryPlane ∧ xs ∈ boundaryPlane ∧ xc ∈ upperHalfSpace ∧
      0 < t ∧ |‖xd - xc‖ ^ 2 - ‖xs - xc‖ ^ 2| ≤ 1 * t ∧
      Λ₀ ≤ distParam 1 1 xd xs xc ∧
      C₁ * asymptoticResponse 1 1 1 1 1 xd xs xc t / distParam 1 1 xd xs xc <
        |zeroLifetimeResponse 1 1 1 1 1 xd xs xc t -
          asymptoticResponse 1 1 1 1 1 xd xs xc t| := by
  intro C₁ Λ₀
  let L : ℝ := max (max Λ₀ (2000 * C₁)) 200 + 200
  let xd : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
  let xs : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
  let xc : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, L]
  have hxd : xd ∈ boundaryPlane := by rw [mem_boundaryPlane_iff]; rfl
  have hxs : xs ∈ boundaryPlane := by rw [mem_boundaryPlane_iff]; rfl
  have hxc : xc ∈ upperHalfSpace := by
    rw [mem_upperHalfSpace_iff]
    change 0 < L
    dsimp [L]; linarith [le_max_right (max Λ₀ (2000 * C₁)) 200]
  have hL : 400 ≤ L := by dsimp [L]; linarith [le_max_right (max Λ₀ (2000 * C₁)) 200]
  have hLpos : 0 < L := by linarith
  have hlam : distParam 1 1 xd xs xc = L := by
    rw [distParam_def, norm_sub_sq_eq_sum_local]
    have h0 : xd 0 - xc 0 = 0 := sub_zero 0
    have h1 : xd 1 - xc 1 = 0 := sub_zero 0
    have h2 : xd 2 - xc 2 = -L := zero_sub L
    rw [h0, h1, h2]
    rw [show (0 ^ 2 + 0 ^ 2 + (-L) ^ 2 + (0 ^ 2 + 0 ^ 2 + (-L) ^ 2)) / (2 * 1 * 1) = L ^ 2 by ring,
      Real.sqrt_sq hLpos.le]
  refine ⟨xd, xs, xc, L ^ 2, hxd, hxs, hxc, by positivity, ?_, ?_, ?_⟩
  · simp only [xd, xs, sub_self, abs_zero]; positivity
  · rw [hlam]; dsimp [L]
    linarith [le_trans (le_max_left Λ₀ (2000 * C₁)) (le_max_left (max Λ₀ (2000 * C₁)) 200)]
  rw [hlam]
  have hC1_le : C₁ / L < 1 / 1000 := by
    have h2000C : 2000 * C₁ ≤ L := by
      dsimp [L]
      linarith [le_trans (le_max_right Λ₀ (2000 * C₁)) (le_max_left (max Λ₀ (2000 * C₁)) 200)]
    rw [div_lt_iff₀ hLpos]; linarith
  have hK_ge : ∀ s ∈ Set.Icc (L ^ 2 / 10 : ℝ) (L ^ 2 / 4),
      (5 / 4 : ℝ) * (xc 2 / (xc 2 + L ^ 2)) ^ 2 ≤
        robinKernelFactor 1 1 1 (xc 2) (L ^ 2 - s) * robinKernelFactor 1 1 1 (xc 2) s := by
    intro s hs
    have hxc2 : xc 2 = L := by simp [xc]
    rw [hxc2]
    have hs_pos : 0 < s := by nlinarith [hs.1]
    have hts_pos : 0 < L ^ 2 - s := by nlinarith [hs.2]
    have h1 := robinKernelFactor_gt one_pos one_pos one_pos hLpos hts_pos
    have h2 := robinKernelFactor_gt one_pos one_pos one_pos hLpos hs_pos
    simp only [mul_one] at h1 h2
    have hden1 : 0 < L + 2 * (L ^ 2 - s) := by positivity
    have hden2 : 0 < L + 2 * s := by positivity
    have hmul := mul_lt_mul' h1.le h2 (by positivity)
      (robinKernelFactor_pos one_pos one_pos one_pos hLpos hts_pos)
    have hden_le : (L + 2 * (L ^ 2 - s)) * (L + 2 * s) ≤ (4 / 5 : ℝ) * (L + L ^ 2) ^ 2 := by
      have hs_lo : L ^ 2 / 10 ≤ s := hs.1
      have hs_hi : s ≤ L ^ 2 / 4 := hs.2
      have h4s : 4 * s * (L ^ 2 - s) ≤ (3 / 4 : ℝ) * L ^ 4 := by
        nlinarith [sq_nonneg (s - L ^ 2 / 4)]
      have hL3 : 2 * L ^ 3 ≤ (1 / 20 : ℝ) * L ^ 4 := by nlinarith [pow_pos hLpos 3]
      nlinarith [sq_nonneg L]
    have hle : (5 / 4 : ℝ) * (L / (L + L ^ 2)) ^ 2 ≤
        (L / (L + 2 * (L ^ 2 - s))) * (L / (L + 2 * s)) := by
      rw [div_pow, div_mul_div_comm, div_mul_div_comm,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg L]
    exact hle.trans hmul.le
  let t : ℝ := L ^ 2
  have ht_pos : 0 < t := by dsimp [t]; positivity
  let a : ℝ := ‖xd - xc‖ ^ 2 / 4
  have ha_eq : a = L ^ 2 / 4 := by
    dsimp [a]; rw [norm_sub_sq_eq_sum_local]; simp [xd, xc]
  have ha_pos : 0 < a := by rw [ha_eq]; positivity
  let g : ℝ → ℝ := fun s ↦ ((t - s) * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-a / (t - s) - a / s)
  have hmass : (1 / 1000 : ℝ) * (∫ s in Set.Ioo (0 : ℝ) t, g s) ≤
      (5 / 4 - 1 : ℝ) * ∫ s in Set.Icc (t / 10 : ℝ) (t / 4), g s := by
    have hint_g : IntegrableOn g (Set.Ioo 0 t) :=
      integrableOn_levy_conv_local ha_pos ha_pos ht_pos
    have hsub_ioo : Set.Icc (t / 10 : ℝ) (t / 4) ⊆ Set.Ioo 0 t :=
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hint_c : IntegrableOn g (Set.Icc (t / 10) (t / 4)) := hint_g.mono_set hsub_ioo
    have htot_le : ∫ s in Set.Ioo (0 : ℝ) t, g s ≤ 4 / t ^ 2 := by
      dsimp [g]; rw [integral_Ioo_levy_conv ha_pos ha_pos ht_pos, ha_eq]
      have hst : Real.sqrt (L ^ 2 / 4) = L / 2 := by
        rw [show L ^ 2 / 4 = (L / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
      have hrt : t ^ (-(3 / 2 : ℝ)) = 1 / (L ^ 3) := by
        dsimp [t]; rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast L 2,
          ← Real.rpow_mul (by linarith)]; norm_num
      have hpi : Real.sqrt Real.pi < 2 := by
        rw [Real.sqrt_lt' two_pos]; linarith [Real.pi_lt_four]
      have hexp : Real.exp (-(Real.sqrt (L ^ 2 / 4) + Real.sqrt (L ^ 2 / 4)) ^ 2 / t) ≤
          1 / 2 := by
        rw [hst, show -(L / 2 + L / 2) ^ 2 / t = -1 by
            dsimp [t]; field_simp [hLpos.ne']; ring,
          Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos 1) two_pos]
        linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [hst, hrt]
      have h1 : Real.sqrt Real.pi * (1 / (L / 2) + 1 / (L / 2)) * (1 / L ^ 3) ≤
          2 * (4 / L) * (1 / L ^ 3) := by
        have hsum : 1 / (L / 2) + 1 / (L / 2) = 4 / L := by
          field_simp [hLpos.ne']; ring
        rw [hsum]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi.le (by positivity))
          (by positivity)
      calc Real.sqrt Real.pi * (1 / (L / 2) + 1 / (L / 2)) * (1 / L ^ 3) *
            Real.exp (-(L / 2 + L / 2) ^ 2 / t)
          ≤ 2 * (4 / L) * (1 / L ^ 3) * (1 / 2) :=
            mul_le_mul h1 (by simpa [hst] using hexp) (Real.exp_pos _).le (by positivity)
        _ = 4 / t ^ 2 := by dsimp [t]; field_simp [hLpos.ne']
    have hconst : ∀ s ∈ Set.Icc (t / 5 : ℝ) (t / 4), (3 / 2 : ℝ) / t ^ 3 ≤ g s := by
      intro s hs
      have hprod_le : (t - s) * s ≤ 3 / 16 * t ^ 2 := by
        nlinarith [hs.1, hs.2, sq_nonneg (s - t / 4)]
      have hprod_pos : 0 < (t - s) * s := mul_pos (by linarith [hs.2]) (by linarith [hs.1])
      have hpow_ge : (8 : ℝ) / t ^ 3 ≤ ((t - s) * s) ^ (-(3 / 2 : ℝ)) := by
        have h14 : ((1 / 4 : ℝ) * t ^ 2) ^ (-(3 / 2 : ℝ)) = 8 / t ^ 3 := by
          rw [Real.rpow_neg (by positivity), show (1 / 4 : ℝ) * t ^ 2 = (t / 2) ^ 2 by ring,
            ← Real.rpow_natCast (t / 2) 2, ← Real.rpow_mul (by positivity)]
          norm_num; field_simp; ring
        rw [← h14, Real.rpow_neg hprod_pos.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hprod_pos.le
          (by nlinarith [ht_pos]) (by norm_num))
      have hexp_ge : 3 / 16 ≤ Real.exp (-a / (t - s) - a / s) := by
        have hprod_ge : (4 / 25 : ℝ) * t ^ 2 ≤ (t - s) * s := by nlinarith [hs.1, hs.2]
        have h1 : 0 < t - s := by linarith [hs.2]
        have h2 : 0 < s := by linarith [hs.1]
        have harg : -(25 / 16 : ℝ) ≤ -a / (t - s) - a / s := by
          have ht_eq : t = L ^ 2 := rfl
          rw [show -a / (t - s) - a / s = -(t ^ 2 / (4 * ((t - s) * s))) by
            rw [ha_eq, ← ht_eq]; field_simp [h1.ne', h2.ne']; ring, neg_le_neg_iff,
            div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        have hexp_16 : (3 / 16 : ℝ) ≤ Real.exp (-(25 / 16 : ℝ)) := by
          have h1d : Real.exp (1 : ℝ) < 272 / 100 :=
            lt_trans Real.exp_one_lt_d9 (by norm_num)
          have he5_tight : Real.exp 5 < 151 := by
            have hpow5 : Real.exp 5 = (Real.exp 1) ^ 5 := by
              rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            rw [hpow5]
            have : (Real.exp 1) ^ 5 < (272 / 100 : ℝ) ^ 5 :=
              pow_lt_pow_left₀ h1d (Real.exp_pos 1).le (by norm_num : 5 ≠ 0)
            linarith [show (272 / 100 : ℝ) ^ 5 < 151 by norm_num]
          have hpow3 : Real.exp (5 / 3 : ℝ) ^ 3 = Real.exp 5 := by
            rw [← Real.exp_nat_mul]; norm_num
          have hexp53 : Real.exp (5 / 3 : ℝ) ≤ 16 / 3 := by
            nlinarith [pow_pos (Real.exp_pos (5 / 3 : ℝ)) 2]
          have hle_exp : Real.exp (25 / 16 : ℝ) ≤ 16 / 3 :=
            (Real.exp_le_exp.mpr (by norm_num : (25 / 16 : ℝ) ≤ 5 / 3)).trans hexp53
          rw [Real.exp_neg, le_inv_comm₀ (by positivity) (Real.exp_pos _)]
          linarith
        exact hexp_16.trans (Real.exp_le_exp.mpr harg)
      dsimp [g]
      exact (show (3 / 2 : ℝ) / t ^ 3 = (8 / t ^ 3) * (3 / 16) by ring).trans_le
        (mul_le_mul hpow_ge hexp_ge (by norm_num) (by positivity))
    have hioc : Set.Ioc (t / 5 : ℝ) (t / 4) ⊆ Set.Icc (t / 10) (t / 4) :=
      fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
    have hge1 := MeasureTheory.setIntegral_ge_of_const_le_real measurableSet_Ioc
      measure_Ioc_lt_top.ne (fun s hs ↦ hconst s ⟨hs.1.le, hs.2⟩) (hint_c.mono_set hioc)
    rw [Real.volume_real_Ioc_of_le (by linarith), show t / 4 - t / 5 = t / 20 by ring] at hge1
    have hge2 := MeasureTheory.setIntegral_mono_set hint_c (ae_restrict_of_forall_mem
      measurableSet_Icc fun s hs ↦ mul_nonneg (Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _)
        (Real.exp_pos _).le) hioc.eventuallySubset
    have hlo_int : (3 / 40 : ℝ) / t ^ 2 ≤ ∫ s in Set.Icc (t / 10 : ℝ) (t / 4), g s := by
      have : (t / 20) * ((3 / 2 : ℝ) / t ^ 3) = (3 / 40 : ℝ) / t ^ 2 := by
        field_simp [ht_pos.ne']; ring
      linarith
    have hcmp : (1 / 1000 : ℝ) * (4 / t ^ 2) ≤ (5 / 4 - 1 : ℝ) * ((3 / 40 : ℝ) / t ^ 2) := by
      have hdiv : (1 / 1000 : ℝ) * 4 ≤ (5 / 4 - 1 : ℝ) * (3 / 40) := by norm_num
      have : (0 : ℝ) ≤ (t ^ 2)⁻¹ := by positivity
      simpa only [div_eq_mul_inv, mul_assoc] using mul_le_mul_of_nonneg_right hdiv this
    exact (mul_le_mul_of_nonneg_left htot_le (by norm_num)).trans
      (hcmp.trans (mul_le_mul_of_nonneg_left hlo_int (by norm_num)))
  have hum_ge := symmetric_response_lower_bound hxd hxs hxc ht_pos rfl (by norm_num)
    (by norm_num) (by positivity) (by nlinarith) (by nlinarith) hK_ge hmass
  set Ua := asymptoticResponse 1 1 1 1 1 xd xs xc t
  have hUa_pos : 0 < Ua := asymptoticResponse_pos one_pos one_pos zero_le_one one_pos ht_pos
    hxd hxs hxc
  have hC1_lt : C₁ * Ua / L < (1 / 1000 : ℝ) * Ua := by
    rw [mul_comm C₁ Ua, mul_div_assoc, mul_comm (1 / 1000 : ℝ) Ua]
    exact mul_lt_mul_of_pos_left hC1_le hUa_pos
  have habs : (1 / 1000 : ℝ) * Ua ≤ |zeroLifetimeResponse 1 1 1 1 1 xd xs xc t - Ua| :=
    (le_abs_self _).trans' (by linarith)
  linarith

end Papers.arxiv_2502_01037
